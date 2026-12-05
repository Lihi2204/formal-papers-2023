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

public import Papers.arxiv_2309_07479.AccessStructures
public import Papers.arxiv_2309_07479.SecretSharing
public import Papers.arxiv_2309_07479.IndependentSequenceLemmas
public import Papers.arxiv_2309_07479.Section4LemmasK3

/-!
# Section 4 Key Lemma (`lemma_4_4`) for all `3 ≤ k`

Formalizes Lemma 4.4 (`\label{lemma3}`, `main.tex:465-598`) of Younjin Kim, Jihye Kwon, and
Hyang-Sook Lee (`arXiv:2309.07479v1`) for all `3 ≤ k`, delegating `k = 3` to
`lemma_4_4_k_eq_three` (`Section4LemmasK3.lean`) and handling all `4 ≤ k` via Padró–Sáez's
Independent Sequence Method (`independentSequence_bound`). (At `k = 2`, Lemma 4.4 fails; see
`not_lemma_4_4` in `Counterexamples.lean`.)
-/

public section

open Finset

namespace Papers.arxiv_2309_07479

open SecretSharing (AccessStructure)

section Helpers44

private def idxRange (n lo hi : ℕ) : Finset (Fin n) :=
  univ.filter fun r : Fin n ↦ lo ≤ r.val ∧ r.val ≤ hi

private lemma mem_idxRange {n lo hi : ℕ} {r : Fin n} :
    r ∈ idxRange n lo hi ↔ lo ≤ r.val ∧ r.val ≤ hi := by
  simp [idxRange]

private lemma card_idxRange {n lo hi : ℕ} (hhi : hi < n) :
    (idxRange n lo hi).card = hi + 1 - lo := by
  rw [← Nat.card_Icc lo hi]
  refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
  · intro r hr
    rw [mem_idxRange] at hr
    exact mem_Icc.mpr hr
  · intro r₁ _ r₂ _ hEq
    exact Fin.ext hEq
  · intro m hm
    obtain ⟨hm_lo, hm_hi⟩ := mem_Icc.mp hm
    refine ⟨⟨m, by omega⟩, mem_idxRange.mpr ⟨hm_lo, hm_hi⟩, rfl⟩

private lemma forall_image_of_subtype_inj {P : Type*} [DecidableEq P]
    {n m : ℕ} {pred : Fin n → Prop} (a : Fin n → P) {Q : Finset P → Prop}
    (h : ∀ (idx : Fin m → {r : Fin n // pred r}), Function.Injective idx →
      Q (univ.image (fun t ↦ a (idx t).1)))
    {S : Finset (Fin n)} (hSc : S.card = m) (hS : ∀ r ∈ S, pred r) :
    Q (S.image a) := by
  classical
  let Ssub : Finset {r : Fin n // pred r} := S.attach.image fun x ↦ ⟨x.1, hS x.1 x.2⟩
  have hSsub_card : Ssub.card = m := by
    have hinj : Function.Injective
        (fun x : S ↦ (⟨x.1, hS x.1 x.2⟩ : {r : Fin n // pred r})) :=
      fun x y hxy ↦ Subtype.ext (congrArg (fun z : {r : Fin n // pred r} ↦ z.1) hxy)
    rw [card_image_of_injective _ hinj, card_attach, hSc]
  let e : Fin m ≃ Ssub := (Fintype.equivFinOfCardEq (by simpa using hSsub_card)).symm
  let idx : Fin m → {r : Fin n // pred r} := fun t ↦ (e t).1
  have hidx_inj : Function.Injective idx := fun x y hxy ↦ e.injective (Subtype.ext hxy)
  have himg : univ.image (fun t ↦ a (idx t).1) = S.image a := by
    ext x
    simp only [mem_image, mem_univ, true_and, idx]
    constructor
    · rintro ⟨t, rfl⟩
      have hm : (e t).1 ∈ Ssub := (e t).2
      rw [mem_image] at hm
      obtain ⟨⟨y, hyS⟩, _, hy⟩ := hm
      exact ⟨y, hyS, by rw [← hy]⟩
    · rintro ⟨r, hrS, rfl⟩
      have hm : (⟨r, hS r hrS⟩ : {r : Fin n // pred r}) ∈ Ssub :=
        mem_image.mpr ⟨⟨r, hrS⟩, mem_attach _ _, rfl⟩
      exact ⟨e.symm ⟨_, hm⟩, by simp⟩
  simpa [himg] using h idx hidx_inj

end Helpers44

section Lemma44

variable {P : Type*} [Fintype P] [DecidableEq P]

private lemma lemma_4_4_pair_mem_of_k_ge_four {k : ℕ} (hk4 : 4 ≤ k) {Γ : AccessStructure P}
    (hHom : IsKHomogeneous k Γ) (hk_not : k ∉ omegaSet (k + 1) Γ)
    (hrate : ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ)
    {a : Fin (k + 1) → P} (ha : Function.Injective a) {b : P} (hb : ∀ i : Fin (k + 1), a i ≠ b)
    (hw : wCount (univ.image a) Γ = k + 1)
    (h49 : ∀ (idx : Fin (k - 3) → {j : Fin (k + 1) // 2 ≤ j.val}),
      Function.Injective idx →
      ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ univ.image (fun t ↦ a (idx t).1)) ∈ Γ)
    (h410 : ∀ (idx : Fin (k - 3) → {j : Fin (k + 1) // j.val < k - 1}),
      Function.Injective idx →
      ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪ univ.image (fun t ↦ a (idx t).1)) ∈ Γ)
    {Q : Finset (Fin (k + 1))} (hQ_sub : ∀ r ∈ Q, 2 ≤ r.val) (hQ_card : Q.card = k - 2) :
    insert b ((insert ⟨0, by omega⟩ Q).image a) ∈ Γ ∧
      insert b ((insert ⟨1, by omega⟩ Q).image a) ∈ Γ := by
  have himg_k1 : (univ.image a).card = k + 1 := by rw [card_image_of_injective _ ha, card_fin]
  have hall_a : ∀ S : Finset (Fin (k + 1)), S.card = k → S.image a ∈ Γ := fun S hSc ↦
    (hHom.wCount_eq_succ_iff himg_k1).mp hw (S.image a) (image_subset_image (subset_univ _))
      (by rw [card_image_of_injective _ ha, hSc])
  have h49_set : ∀ S : Finset (Fin (k + 1)), S.card = k - 3 → (∀ r ∈ S, 2 ≤ r.val) →
      ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ S.image a) ∈ Γ := fun S hSc hS2 ↦
    forall_image_of_subtype_inj (Q := fun T ↦ ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ T) ∈ Γ)
      a h49 hSc hS2
  have h410_set : ∀ S : Finset (Fin (k + 1)), S.card = k - 3 → (∀ r ∈ S, r.val < k - 1) →
      ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪ S.image a) ∈ Γ := fun S hSc hS_lt ↦
    forall_image_of_subtype_inj (Q := fun T ↦ ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪ T) ∈ Γ)
      a h410 hSc hS_lt
  let eQ : Fin (k - 2) ≃ Q := (Fintype.equivFinOfCardEq (by simpa using hQ_card)).symm
  let q : Fin (k - 2) → Fin (k + 1) := fun s ↦ (eQ s).1
  have hq_inj : Function.Injective q := fun s₁ s₂ h ↦ eQ.injective (Subtype.ext h)
  have hq_mem : ∀ s : Fin (k - 2), q s ∈ Q := fun s ↦ (eQ s).2
  have hq_ge2 : ∀ s : Fin (k - 2), 2 ≤ (q s).val := fun s ↦ hQ_sub (q s) (hq_mem s)
  have hq_img : univ.image q = Q := by
    ext r
    simp only [mem_image, mem_univ, true_and, q]
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ hq_mem s, fun hrQ ↦ ⟨eQ.symm ⟨r, hrQ⟩, by simp⟩⟩
  let allGe2 : Finset (Fin (k + 1)) := idxRange (k + 1) 2 k
  have hQ_sub_ge2 : Q ⊆ allGe2 := fun r hr ↦ mem_idxRange.mpr ⟨hQ_sub r hr, by omega⟩
  have hdiff_card : (allGe2 \ Q).card = 1 := by
    rw [card_sdiff_of_subset hQ_sub_ge2,
      card_idxRange (n := k + 1) (lo := 2) (hi := k) (by omega), hQ_card]
    omega
  obtain ⟨q_last, hq_last⟩ := card_eq_one.mp hdiff_card
  have hql_mem : q_last ∈ allGe2 \ Q := hq_last ▸ mem_singleton_self q_last
  have hql_ge2 : 2 ≤ q_last.val := (mem_idxRange.mp (mem_sdiff.mp hql_mem).1).1
  have hql_notQ : q_last ∉ Q := (mem_sdiff.mp hql_mem).2
  have hql_ne : ∀ s : Fin (k - 2), q s ≠ q_last := fun s hs ↦ hql_notQ (hs ▸ hq_mem s)
  have h_either : insert b ((insert ⟨0, by omega⟩ Q).image a) ∈ Γ ∨
      insert b ((insert ⟨1, by omega⟩ Q).image a) ∈ Γ := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hn0, hn1⟩
    let B : Fin k → Finset P := fun i ↦
      if i.val = 0 then {a (q ⟨k - 3, by omega⟩)}
      else if i.val ≤ k - 3 then
        {b} ∪ (idxRange (k - 2) (k - 2 - i.val) (k - 3)).image (fun s ↦ a (q s))
      else if i.val = k - 2 then {b} ∪ Q.image a
      else insert b ((insert ⟨1, by omega⟩ Q).image a)
    let A : Finset P :=
      {a ⟨0, by omega⟩, a ⟨1, by omega⟩, a q_last} ∪
        (idxRange (k - 2) 1 (k - 4)).image (fun s ↦ a (q s))
    let X : Fin k → Finset P := fun i ↦
      if i.val ≤ k - 4 then
        {a ⟨0, by omega⟩, a ⟨1, by omega⟩, a q_last} ∪
          (idxRange (k - 2) 1 (k - 4 - i.val)).image (fun s ↦ a (q s))
      else if i.val = k - 3 then {a ⟨0, by omega⟩, a ⟨1, by omega⟩}
      else if i.val = k - 2 then {a q_last}
      else {a ⟨0, by omega⟩}
    have haq_inj : Function.Injective (fun s : Fin (k - 2) ↦ a (q s)) := ha.comp hq_inj
    have hA_card : A.card = k - 1 := by
      have h01l : ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, a q_last} : Finset P).card = 3 := by
        rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]
          rintro (h | h)
          · have := congrArg Fin.val (ha h); dsimp at this; omega
          · have := congrArg Fin.val (ha h); dsimp at this; omega),
          card_pair (fun h ↦ by have := congrArg Fin.val (ha h); dsimp at this; omega)]
      have hdisj : Disjoint ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, a q_last} : Finset P)
          ((idxRange (k - 2) 1 (k - 4)).image (fun s ↦ a (q s))) := by
        rw [disjoint_left]
        intro x hx hximg
        obtain ⟨s, _, rfl⟩ := mem_image.mp hximg
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with h0 | h1 | hl
        · have h1' := congrArg Fin.val (ha h0); have h2' := hq_ge2 s; dsimp at h1'; omega
        · have h1' := congrArg Fin.val (ha h1); have h2' := hq_ge2 s; dsimp at h1'; omega
        · exact hql_ne s (ha hl)
      rw [card_union_of_disjoint hdisj, h01l, card_image_of_injective _ haq_inj]
      have hc := card_idxRange (n := k - 2) (lo := 1) (hi := k - 4) (by omega)
      omega
    have hA_not : A ∉ Γ := hHom.card_lt_notMem (by omega)
    have hB0_ne : (B ⟨0, by omega⟩).Nonempty := by
      simp only [B, ↓reduceIte]
      exact singleton_nonempty _
    have hB_strict : StrictMono B := by
      intro i j hij
      have hij' : i.val < j.val := hij
      have hsub : B i ⊆ B j := by
        intro x hx
        by_cases hi0 : i.val = 0
        · dsimp only [B] at hx
          rw [ite_eq_left hi0, mem_singleton] at hx
          subst hx
          by_cases hj3 : j.val ≤ k - 3
          · dsimp only [B]
            rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_left hj3]
            exact mem_union_right _ (mem_image_of_mem _
              (mem_idxRange.mpr ⟨by dsimp; omega, le_rfl⟩))
          · by_cases hj2 : j.val = k - 2
            · dsimp only [B]
              rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right hj3, ite_eq_left hj2]
              exact mem_union_right _ (mem_image_of_mem _ (hq_mem _))
            · dsimp only [B]
              rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right hj3, ite_eq_right hj2]
              exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (hq_mem _)))
        · by_cases hi3 : i.val ≤ k - 3
          · dsimp only [B] at hx
            rw [ite_eq_right hi0, ite_eq_left hi3] at hx
            simp only [mem_union, mem_singleton, mem_image, mem_idxRange] at hx
            by_cases hj3 : j.val ≤ k - 3
            · dsimp only [B]
              rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_left hj3]
              simp only [mem_union, mem_singleton, mem_image, mem_idxRange]
              rcases hx with rfl | ⟨s, ⟨hlo, hhi⟩, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨s, ⟨by omega, hhi⟩, rfl⟩
            · by_cases hj2 : j.val = k - 2
              · dsimp only [B]
                rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right hj3, ite_eq_left hj2]
                rcases hx with rfl | ⟨s, _, rfl⟩
                · exact mem_union_left _ (mem_singleton_self _)
                · exact mem_union_right _ (mem_image_of_mem _ (hq_mem s))
              · dsimp only [B]
                rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right hj3, ite_eq_right hj2]
                rcases hx with rfl | ⟨s, _, rfl⟩
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (hq_mem s)))
          · have hi2 : i.val = k - 2 := by omega
            have hj1 : j.val = k - 1 := by omega
            dsimp only [B] at hx ⊢
            rw [ite_eq_right hi0, ite_eq_right hi3, ite_eq_left hi2] at hx
            rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right (by omega : ¬ j.val ≤ k - 3),
              ite_eq_right (by omega : j.val ≠ k - 2)]
            simp only [mem_union, mem_singleton, mem_insert, mem_image] at hx ⊢
            rcases hx with rfl | ⟨r, hrQ, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨r, Or.inr hrQ, rfl⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩
      by_cases hj3 : j.val ≤ k - 3
      · have hmem : b ∈ B j := by
          dsimp only [B]
          rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_left hj3]
          exact mem_union_left _ (mem_singleton_self _)
        by_cases hi0 : i.val = 0
        · rw [← hEq] at hmem
          dsimp only [B] at hmem
          rw [ite_eq_left hi0, mem_singleton] at hmem
          exact hb _ hmem.symm
        · have hmem2 : a (q ⟨k - 2 - j.val, by omega⟩) ∈ B j := by
            dsimp only [B]
            rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_left hj3]
            exact mem_union_right _ (mem_image_of_mem _
              (mem_idxRange.mpr ⟨le_rfl, by dsimp; omega⟩))
          rw [← hEq] at hmem2
          dsimp only [B] at hmem2
          rw [ite_eq_right hi0, ite_eq_left (by omega : i.val ≤ k - 3)] at hmem2
          simp only [mem_union, mem_singleton, mem_image, mem_idxRange] at hmem2
          rcases hmem2 with hbe | ⟨s, ⟨hlo, _⟩, hs⟩
          · exact hb _ hbe
          · have := congrArg Fin.val (haq_inj hs); dsimp at this; omega
      · by_cases hj2 : j.val = k - 2
        · have hmem : a (q ⟨0, by omega⟩) ∈ B j := by
            dsimp only [B]
            rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right hj3, ite_eq_left hj2]
            exact mem_union_right _ (mem_image_of_mem _ (hq_mem ⟨0, by omega⟩))
          rw [← hEq] at hmem
          by_cases hi0 : i.val = 0
          · dsimp only [B] at hmem
            rw [ite_eq_left hi0, mem_singleton] at hmem
            have := congrArg Fin.val (haq_inj hmem); dsimp at this; omega
          · have hi3 : i.val ≤ k - 3 := by omega
            dsimp only [B] at hmem
            rw [ite_eq_right hi0, ite_eq_left hi3] at hmem
            simp only [mem_union, mem_singleton, mem_image, mem_idxRange] at hmem
            rcases hmem with hbe | ⟨s, ⟨hlo, _⟩, hs⟩
            · exact hb _ hbe
            · have := congrArg Fin.val (haq_inj hs); dsimp at this; omega
        · have hmem : a ⟨1, by omega⟩ ∈ B j := by
            dsimp only [B]
            rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right hj3, ite_eq_right hj2]
            exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_self _ _))
          rw [← hEq] at hmem
          by_cases hi0 : i.val = 0
          · dsimp only [B] at hmem
            rw [ite_eq_left hi0, mem_singleton] at hmem
            have h1' := congrArg Fin.val (ha hmem); have h2' := hq_ge2 ⟨k - 3, by omega⟩
            dsimp at h1'; omega
          · by_cases hi3 : i.val ≤ k - 3
            · dsimp only [B] at hmem
              rw [ite_eq_right hi0, ite_eq_left hi3] at hmem
              simp only [mem_union, mem_singleton, mem_image] at hmem
              rcases hmem with hbe | ⟨s, _, hs⟩
              · exact hb _ hbe
              · have h1' := congrArg Fin.val (ha hs); have h2' := hq_ge2 s
                dsimp at h1'; omega
            · have hi2 : i.val = k - 2 := by omega
              dsimp only [B] at hmem
              rw [ite_eq_right hi0, ite_eq_right hi3, ite_eq_left hi2] at hmem
              simp only [mem_union, mem_singleton, mem_image] at hmem
              rcases hmem with hbe | ⟨r, hrQ, hr⟩
              · exact hb _ hbe
              · have h1' := congrArg Fin.val (ha hr); have h2' := hQ_sub r hrQ
                dsimp at h1'; omega
    have hBlast_sub : B ⟨k - 1, by omega⟩ ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro huniv
      have hmem : a ⟨0, by omega⟩ ∈ B ⟨k - 1, by omega⟩ := huniv ▸ mem_univ _
      simp only [B, show (⟨k - 1, by omega⟩ : Fin k).val ≠ 0 by dsimp; omega, ↓reduceIte,
        show ¬ (⟨k - 1, by omega⟩ : Fin k).val ≤ k - 3 by dsimp; omega,
        show (⟨k - 1, by omega⟩ : Fin k).val ≠ k - 2 by dsimp; omega, mem_insert,
        mem_image] at hmem
      rcases hmem with hbe | ⟨r, hr, hreq⟩
      · exact hb _ hbe
      · rcases hr with rfl | hrQ
        · have := congrArg Fin.val (ha hreq); dsimp at this; omega
        · have h1' := congrArg Fin.val (ha hreq); have h2' := hQ_sub r hrQ
          dsimp at h1'; omega
    have hBlast_not : B ⟨k - 1, by omega⟩ ∉ Γ := by
      simp only [B, show (⟨k - 1, by omega⟩ : Fin k).val ≠ 0 by dsimp; omega, ↓reduceIte,
        show ¬ (⟨k - 1, by omega⟩ : Fin k).val ≤ k - 3 by dsimp; omega,
        show (⟨k - 1, by omega⟩ : Fin k).val ≠ k - 2 by dsimp; omega]
      exact hn1
    have hX_sub : ∀ i : Fin k, X i ⊆ A := by
      intro i x hx
      by_cases hi4 : i.val ≤ k - 4
      · simp only [X, hi4, ↓reduceIte, mem_union, mem_insert, mem_singleton, mem_image,
          mem_idxRange] at hx
        simp only [A, mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
        rcases hx with h | ⟨s, ⟨hlo, hhi⟩, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨s, ⟨hlo, by omega⟩, rfl⟩
      · by_cases hi3 : i.val = k - 3
        · dsimp only [X] at hx
          rw [ite_eq_right hi4, ite_eq_left hi3, mem_insert, mem_singleton] at hx
          simp only [A, mem_union, mem_insert, mem_singleton]
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
        · by_cases hi2 : i.val = k - 2
          · dsimp only [X] at hx
            rw [ite_eq_right hi4, ite_eq_right hi3, ite_eq_left hi2, mem_singleton] at hx
            subst hx; simp [A]
          · dsimp only [X] at hx
            rw [ite_eq_right hi4, ite_eq_right hi3, ite_eq_right hi2, mem_singleton] at hx
            subst hx; simp [A]
    have hcurr : ∀ i : Fin k, B i ∪ X i ∈ Γ := by
      intro i
      by_cases hi0 : i.val = 0
      · have hi4 : i.val ≤ k - 4 := by omega
        let S : Finset (Fin (k + 1)) :=
          insert ⟨0, by omega⟩
            (insert ⟨1, by omega⟩ (insert q_last (Q.erase (q ⟨0, by omega⟩))))
        have hS_card : S.card = k := by
          have hnql : q_last ∉ Q.erase (q ⟨0, by omega⟩) :=
            fun h ↦ hql_notQ (mem_of_mem_erase h)
          have hn1' : (⟨1, by omega⟩ : Fin (k + 1)) ∉
              insert q_last (Q.erase (q ⟨0, by omega⟩)) := by
            simp only [mem_insert]
            rintro (h | h)
            · have := congrArg Fin.val h; dsimp at this; omega
            · have := hQ_sub _ (mem_of_mem_erase h); dsimp at this; omega
          have hn0' : (⟨0, by omega⟩ : Fin (k + 1)) ∉
              insert ⟨1, by omega⟩ (insert q_last (Q.erase (q ⟨0, by omega⟩))) := by
            simp only [mem_insert]
            rintro (h | h | h)
            · have := congrArg Fin.val h; dsimp at this; omega
            · have := congrArg Fin.val h; dsimp at this; omega
            · have := hQ_sub _ (mem_of_mem_erase h); dsimp at this; omega
          rw [card_insert_of_notMem hn0', card_insert_of_notMem hn1',
            card_insert_of_notMem hnql, card_erase_of_mem (hq_mem ⟨0, by omega⟩), hQ_card]
          omega
        have hEq : B i ∪ X i = S.image a := by
          dsimp only [B, X, S]
          rw [ite_eq_left hi0, ite_eq_left hi4, hi0, Nat.sub_zero,
            image_insert, image_insert, image_insert]
          ext x
          simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
          constructor
          · rintro (rfl | (rfl | rfl | rfl) | ⟨s, ⟨hlo, hhi⟩, rfl⟩)
            · refine Or.inr (Or.inr (Or.inr
                ⟨q ⟨k - 3, by omega⟩, mem_erase.mpr ⟨?_, hq_mem _⟩, rfl⟩))
              intro hs
              have := congrArg Fin.val (hq_inj hs); dsimp at this; omega
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · refine Or.inr (Or.inr (Or.inr ⟨q s, mem_erase.mpr ⟨?_, hq_mem s⟩, rfl⟩))
              intro hs
              have := congrArg Fin.val (hq_inj hs); dsimp at this; omega
          · rintro (rfl | rfl | rfl | ⟨r, hrQ, rfl⟩)
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
            · obtain ⟨hr_ne, hr_mem⟩ := mem_erase.mp hrQ
              rw [← hq_img] at hr_mem
              obtain ⟨s, _, rfl⟩ := mem_image.mp hr_mem
              have hs0 : s.val ≠ 0 := fun h ↦ hr_ne (congrArg q (Fin.ext h))
              by_cases hs3 : s.val = k - 3
              · rw [show s = ⟨k - 3, by omega⟩ from Fin.ext hs3]
                exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨s, ⟨by omega, by omega⟩, rfl⟩)
        rw [hEq]
        exact hall_a S hS_card
      · by_cases hi4 : i.val ≤ k - 4
        · have hi3 : i.val ≤ k - 3 := by omega
          let idxS : Finset (Fin (k - 2)) :=
            idxRange (k - 2) 1 (k - 4 - i.val) ∪ idxRange (k - 2) (k - 2 - i.val) (k - 3)
          have hdisj : Disjoint (idxRange (k - 2) 1 (k - 4 - i.val))
              (idxRange (k - 2) (k - 2 - i.val) (k - 3)) := by
            rw [disjoint_left]; intro s hs1 hs2; rw [mem_idxRange] at hs1 hs2; omega
          have hidxS_card : idxS.card = k - 4 := by
            rw [card_union_of_disjoint hdisj,
              card_idxRange (n := k - 2) (lo := 1) (hi := k - 4 - i.val) (by omega),
              card_idxRange (n := k - 2) (lo := k - 2 - i.val) (hi := k - 3) (by omega)]
            omega
          let S : Finset (Fin (k + 1)) := insert q_last (idxS.image q)
          have hS_card : S.card = k - 3 := by
            rw [card_insert_of_notMem (fun h ↦ by
                obtain ⟨s, _, hs⟩ := mem_image.mp h
                exact hql_ne s hs),
              card_image_of_injective _ hq_inj, hidxS_card]
            omega
          have hS_ge2 : ∀ r ∈ S, 2 ≤ r.val := by
            intro r hr
            rcases mem_insert.mp hr with rfl | hr'
            · exact hql_ge2
            · obtain ⟨s, _, rfl⟩ := mem_image.mp hr'
              exact hq_ge2 s
          have hEq : B i ∪ X i = {a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ S.image a := by
            dsimp only [B, X, S, idxS]
            rw [ite_eq_right hi0, ite_eq_left hi3, ite_eq_left hi4, image_insert, image_union,
              image_union, Finset.image_image, Finset.image_image,
              show (a ∘ q) = fun s ↦ a (q s) from rfl]
            ext x
            simp only [mem_union, mem_insert, mem_singleton]
            constructor
            · rintro ((rfl | h) | ((rfl | rfl | rfl) | h))
              · exact Or.inl (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl h))
            · rintro ((rfl | rfl | rfl) | (rfl | h | h))
              · exact Or.inr (Or.inl (Or.inl rfl))
              · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
              · exact Or.inr (Or.inr h)
              · exact Or.inl (Or.inr h)
          rw [hEq]
          exact h49_set S hS_card hS_ge2
        · by_cases hi3 : i.val = k - 3
          · let idxS : Finset (Fin (k - 2)) := idxRange (k - 2) 1 (k - 3)
            have hidxS_card : idxS.card = k - 3 := by
              rw [card_idxRange (n := k - 2) (lo := 1) (hi := k - 3) (by omega)]
              omega
            let S : Finset (Fin (k + 1)) := idxS.image q
            have hS_card : S.card = k - 3 := by
              rw [card_image_of_injective _ hq_inj, hidxS_card]
            have hS_ge2 : ∀ r ∈ S, 2 ≤ r.val := by
              intro r hr
              obtain ⟨s, _, rfl⟩ := mem_image.mp hr
              exact hq_ge2 s
            have hEq : B i ∪ X i = {a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ S.image a := by
              dsimp only [B, X, S, idxS]
              rw [ite_eq_right hi0, ite_eq_left (by omega : i.val ≤ k - 3), ite_eq_right hi4,
                ite_eq_left hi3, hi3, show k - 2 - (k - 3) = 1 by omega, Finset.image_image,
                show (a ∘ q) = fun s ↦ a (q s) from rfl]
              ext x
              simp only [mem_union, mem_insert, mem_singleton]
              constructor
              · rintro ((rfl | h) | (rfl | rfl))
                · exact Or.inl (Or.inr (Or.inr rfl))
                · exact Or.inr h
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr (Or.inl rfl))
              · rintro ((rfl | rfl | rfl) | h)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr h)
            rw [hEq]
            exact h49_set S hS_card hS_ge2
          · by_cases hi2 : i.val = k - 2
            · let S : Finset (Fin (k + 1)) := idxRange (k + 1) 2 (k - 2)
              have hS_card : S.card = k - 3 := by
                rw [card_idxRange (n := k + 1) (lo := 2) (hi := k - 2) (by omega)]
                omega
              have hS_lt : ∀ r ∈ S, r.val < k - 1 := fun r hr ↦ by
                have := (mem_idxRange.mp hr).2; omega
              have h_allGe2 : insert q_last Q = allGe2 := by
                refine eq_of_subset_of_card_le
                  (insert_subset (mem_idxRange.mpr ⟨hql_ge2, by omega⟩) hQ_sub_ge2) ?_
                rw [card_insert_of_notMem hql_notQ, hQ_card,
                  card_idxRange (n := k + 1) (lo := 2) (hi := k) (by omega)]
                omega
              have hEq : B i ∪ X i = {a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪ S.image a := by
                dsimp only [B, X]
                rw [ite_eq_right hi0, ite_eq_right (by omega : ¬ i.val ≤ k - 3), ite_eq_left hi2,
                  ite_eq_right hi4, ite_eq_right hi3, ite_eq_left hi2]
                have h_img_eq : ({b} ∪ Q.image a) ∪ {a q_last} =
                    insert b ((insert q_last Q).image a) := by
                  rw [image_insert]
                  ext x
                  simp only [mem_union, mem_insert, mem_singleton]
                  constructor
                  · rintro ((rfl | h) | rfl)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr h)
                    · exact Or.inr (Or.inl rfl)
                  · rintro (rfl | rfl | h)
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inr rfl
                    · exact Or.inl (Or.inr h)
                rw [h_img_eq, h_allGe2]
                ext x
                simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange, allGe2, S]
                constructor
                · rintro (rfl | ⟨r, ⟨hlo, hhi⟩, rfl⟩)
                  · exact Or.inl (Or.inr (Or.inr rfl))
                  · by_cases hr1 : r.val = k - 1
                    · rw [show r = ⟨k - 1, by omega⟩ from Fin.ext hr1]
                      exact Or.inl (Or.inl rfl)
                    · by_cases hr2 : r.val = k
                      · rw [show r = ⟨k, by omega⟩ from Fin.ext hr2]
                        exact Or.inl (Or.inr (Or.inl rfl))
                      · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
                · rintro ((rfl | rfl | rfl) | ⟨r, ⟨hlo, hhi⟩, rfl⟩)
                  · exact Or.inr ⟨⟨k - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
                  · exact Or.inr ⟨⟨k, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
              rw [hEq]
              exact h410_set S hS_card hS_lt
            · let S : Finset (Fin (k + 1)) := Q.erase (q ⟨0, by omega⟩)
              have hS_card : S.card = k - 3 := by
                rw [card_erase_of_mem (hq_mem ⟨0, by omega⟩), hQ_card]
                omega
              have hS_ge2 : ∀ r ∈ S, 2 ≤ r.val := fun r hr ↦ hQ_sub r (mem_of_mem_erase hr)
              have hsub : {a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ S.image a ⊆ B i ∪ X i := by
                dsimp only [B, X]
                rw [ite_eq_right hi0, ite_eq_right (by omega : ¬ i.val ≤ k - 3), ite_eq_right hi2,
                  ite_eq_right hi4, ite_eq_right hi3, ite_eq_right hi2]
                intro x hx
                simp only [mem_union, mem_insert, mem_singleton, mem_image, S] at hx ⊢
                rcases hx with (rfl | rfl | rfl) | ⟨r, hr, rfl⟩
                · exact Or.inr rfl
                · exact Or.inl (Or.inr ⟨⟨1, by omega⟩, Or.inl rfl, rfl⟩)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr ⟨r, Or.inr (mem_of_mem_erase hr), rfl⟩)
              exact Γ.mono hsub (h49_set S hS_card hS_ge2)
    have hprev : ∀ i : Fin k,
        if i.val = 0 then X i ∉ Γ else B ⟨i.val - 1, by omega⟩ ∪ X i ∉ Γ := by
      intro i
      split_ifs with h0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0]
        have hX0 : X ⟨0, by omega⟩ = A := by
          simp only [X, show (⟨0, by omega⟩ : Fin k).val ≤ k - 4 by dsimp; omega, ↓reduceIte,
            A, Nat.sub_zero]
        rwa [hX0]
      · by_cases hi4 : i.val ≤ k - 4
        · apply hHom.card_lt_notMem
          have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ i.val := by
            by_cases hi1 : i.val = 1
            · dsimp only [B]
              rw [ite_eq_left (by omega : i.val - 1 = 0), card_singleton]
              omega
            · dsimp only [B]
              rw [ite_eq_right (by omega : i.val - 1 ≠ 0),
                ite_eq_left (by omega : i.val - 1 ≤ k - 3)]
              refine (card_union_le _ _).trans ?_
              rw [card_singleton, card_image_of_injective _ haq_inj,
                card_idxRange (n := k - 2) (lo := k - 2 - (i.val - 1)) (hi := k - 3)
                  (by omega)]
              omega
          have hX_le : (X i).card ≤ k - 1 - i.val := by
            simp only [X, hi4, ↓reduceIte]
            refine (card_union_le _ _).trans ?_
            have h3_le : ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, a q_last} : Finset P).card ≤ 3 :=
              card_le_three
            rw [card_image_of_injective _ haq_inj,
              card_idxRange (n := k - 2) (lo := 1) (hi := k - 4 - i.val) (by omega)]
            omega
          exact (card_union_le _ _).trans_lt (by omega)
        · by_cases hi3 : i.val = k - 3
          · apply hHom.card_lt_notMem
            have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ k - 3 := by
              by_cases hk4' : k = 4
              · subst hk4'
                dsimp only [B]
                rw [ite_eq_left (by omega : i.val - 1 = 0), card_singleton]
              · dsimp only [B]
                rw [ite_eq_right (by omega : i.val - 1 ≠ 0),
                  ite_eq_left (by omega : i.val - 1 ≤ k - 3)]
                refine (card_union_le _ _).trans ?_
                rw [card_singleton, card_image_of_injective _ haq_inj,
                  card_idxRange (n := k - 2) (lo := k - 2 - (i.val - 1)) (hi := k - 3)
                    (by omega)]
                omega
            have hX_le : (X i).card ≤ 2 := by
              dsimp only [X]
              rw [ite_eq_right hi4, ite_eq_left hi3]
              exact card_le_two
            exact (card_union_le _ _).trans_lt (by omega)
          · by_cases hi2 : i.val = k - 2
            · apply hHom.card_lt_notMem
              have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ k - 2 := by
                dsimp only [B]
                rw [ite_eq_right (by omega : i.val - 1 ≠ 0),
                  ite_eq_left (by omega : i.val - 1 ≤ k - 3)]
                refine (card_union_le _ _).trans ?_
                rw [card_singleton, card_image_of_injective _ haq_inj,
                  card_idxRange (n := k - 2) (lo := k - 2 - (i.val - 1)) (hi := k - 3)
                    (by omega)]
                omega
              have hX_le : (X i).card = 1 := by
                dsimp only [X]
                rw [ite_eq_right hi4, ite_eq_right hi3, ite_eq_left hi2, card_singleton]
              exact (card_union_le _ _).trans_lt (by omega)
            · have him1 : i.val - 1 = k - 2 := by omega
              have hEq : B ⟨i.val - 1, by omega⟩ ∪ X i =
                  insert b ((insert ⟨0, by omega⟩ Q).image a) := by
                dsimp only [B, X]
                rw [ite_eq_right (by omega : i.val - 1 ≠ 0),
                  ite_eq_right (by omega : ¬ i.val - 1 ≤ k - 3),
                  ite_eq_left him1, ite_eq_right hi4, ite_eq_right hi3, ite_eq_right hi2,
                  image_insert]
                ext x
                simp only [mem_union, mem_insert, mem_singleton]
                constructor
                · rintro ((rfl | h) | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr h)
                  · exact Or.inr (Or.inl rfl)
                · rintro (rfl | rfl | h)
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr rfl
                  · exact Or.inl (Or.inr h)
              rw [hEq]
              exact hn0
    let seq : IndependentSequence Γ k :=
      { m_pos := by omega
        B := B
        X := X
        A := A
        B_zero_nonempty := hB0_ne
        B_strictMono := hB_strict
        B_last_ssubset := hBlast_sub
        B_last_notMem := hBlast_not
        X_subset := hX_sub
        curr_union_mem := hcurr
        prev_union_notMem := hprev }
    have hrate_le := (independentSequence_bound seq).2 hA_not
    have hA_card_eq : (seq.A.card : ℝ) = (k : ℝ) - 1 := by
      change (A.card : ℝ) = (k : ℝ) - 1
      rw [hA_card, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hA_card_eq] at hrate_le
    linarith
  let TIdx : Finset (Fin (k + 1)) := insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ Q)
  let T : Finset P := insert b (TIdx.image a)
  have hT_card : T.card = k + 1 := by
    have hn1 : (⟨1, by omega⟩ : Fin (k + 1)) ∉ Q := fun h ↦ by
      have := hQ_sub _ h; dsimp at this; omega
    have hn0 : (⟨0, by omega⟩ : Fin (k + 1)) ∉ insert ⟨1, by omega⟩ Q := by
      simp only [mem_insert]
      rintro (h | h)
      · have := congrArg Fin.val h; dsimp at this; omega
      · have := hQ_sub _ h; dsimp at this; omega
    have hbT : b ∉ TIdx.image a := fun h ↦ by
      obtain ⟨r, _, hr⟩ := mem_image.mp h
      exact hb r hr
    rw [card_insert_of_notMem hbT, card_image_of_injective _ ha,
      card_insert_of_notMem hn0, card_insert_of_notMem hn1, hQ_card]
    omega
  have hw_k : k ≤ wCount T Γ := by
    classical
    let G₀ : Finset P := TIdx.image a
    let Gs : Fin (k - 2) → Finset P := fun s ↦
      {a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ (Q.erase (q s)).image a
    let G_last : Finset P :=
      if insert b ((insert ⟨0, by omega⟩ Q).image a) ∈ Γ then
        insert b ((insert ⟨0, by omega⟩ Q).image a)
      else insert b ((insert ⟨1, by omega⟩ Q).image a)
    have hG₀_sub : G₀ ⊆ T := subset_insert _ _
    have hG₀_card : G₀.card = k := by
      have hn1 : (⟨1, by omega⟩ : Fin (k + 1)) ∉ Q := fun h ↦ by
        have := hQ_sub _ h; dsimp at this; omega
      have hn0 : (⟨0, by omega⟩ : Fin (k + 1)) ∉ insert ⟨1, by omega⟩ Q := by
        simp only [mem_insert]
        rintro (h | h)
        · have := congrArg Fin.val h; dsimp at this; omega
        · have := hQ_sub _ h; dsimp at this; omega
      rw [card_image_of_injective _ ha, card_insert_of_notMem hn0, card_insert_of_notMem hn1,
        hQ_card]
      omega
    have hG₀_mem : G₀ ∈ Γ := hall_a TIdx (by rw [← card_image_of_injective TIdx ha]; exact hG₀_card)
    have hGs_sub : ∀ s : Fin (k - 2), Gs s ⊆ T := by
      intro s x hx
      simp only [Gs, mem_union, mem_insert, mem_singleton, mem_image] at hx
      simp only [T, TIdx, mem_insert, mem_image]
      rcases hx with (rfl | rfl | rfl) | ⟨r, hr, rfl⟩
      · exact Or.inr ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨⟨1, by omega⟩, Or.inr (Or.inl rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r, Or.inr (Or.inr (mem_of_mem_erase hr)), rfl⟩
    have hGs_card : ∀ s : Fin (k - 2), (Gs s).card = k := by
      intro s
      have hdisj : Disjoint ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} : Finset P)
          ((Q.erase (q s)).image a) := by
        rw [disjoint_left]
        intro x hx hximg
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hximg
        have hrQ := mem_of_mem_erase hr
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with h0 | h1 | hb'
        · have h1' := congrArg Fin.val (ha h0); have h2' := hQ_sub r hrQ; dsimp at h1'; omega
        · have h1' := congrArg Fin.val (ha h1); have h2' := hQ_sub r hrQ; dsimp at h1'; omega
        · exact hb r hb'
      have h3 : ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} : Finset P).card = 3 := by
        rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]
          rintro (h | h)
          · have := congrArg Fin.val (ha h); dsimp at this; omega
          · exact hb _ h), card_pair (hb _)]
      rw [card_union_of_disjoint hdisj, h3, card_image_of_injective _ ha,
        card_erase_of_mem (hq_mem s), hQ_card]
      omega
    have hGs_mem : ∀ s : Fin (k - 2), Gs s ∈ Γ := fun s ↦
      h49_set (Q.erase (q s)) (by rw [card_erase_of_mem (hq_mem s), hQ_card]; omega)
        (fun r hr ↦ hQ_sub r (mem_of_mem_erase hr))
    have hGlast_sub : G_last ⊆ T := by
      dsimp only [G_last]
      split_ifs <;> intro x hx
      · simp only [mem_insert, mem_image] at hx
        rcases hx with rfl | ⟨r, hr, rfl⟩
        · exact mem_insert_self _ _
        · rcases hr with rfl | hrQ
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_self _ _))
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (mem_insert_of_mem hrQ)))
      · simp only [mem_insert, mem_image] at hx
        rcases hx with rfl | ⟨r, hr, rfl⟩
        · exact mem_insert_self _ _
        · rcases hr with rfl | hrQ
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (mem_insert_self _ _)))
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (mem_insert_of_mem hrQ)))
    have hGlast_card : G_last.card = k := by
      dsimp only [G_last]
      split_ifs
      · rw [card_insert_of_notMem (fun h ↦ by
          obtain ⟨r, _, hr⟩ := mem_image.mp h; exact hb r hr),
          card_image_of_injective _ ha,
          card_insert_of_notMem (fun h ↦ by have := hQ_sub _ h; dsimp at this; omega), hQ_card]
        omega
      · rw [card_insert_of_notMem (fun h ↦ by
          obtain ⟨r, _, hr⟩ := mem_image.mp h; exact hb r hr),
          card_image_of_injective _ ha,
          card_insert_of_notMem (fun h ↦ by have := hQ_sub _ h; dsimp at this; omega), hQ_card]
        omega
    have hGlast_mem : G_last ∈ Γ := by
      dsimp only [G_last]
      split_ifs with h0
      · exact h0
      · exact h_either.resolve_left h0
    have hb_not_G₀ : b ∉ G₀ := fun h ↦ by
      obtain ⟨r, _, hr⟩ := mem_image.mp h; exact hb r hr
    have hb_Gs : ∀ s : Fin (k - 2), b ∈ Gs s := fun s ↦ by simp [Gs]
    have hb_Glast : b ∈ G_last := by
      dsimp only [G_last]
      split_ifs <;> exact mem_insert_self _ _
    have hGlast_not_both : ¬ (a ⟨0, by omega⟩ ∈ G_last ∧ a ⟨1, by omega⟩ ∈ G_last) := by
      dsimp only [G_last]
      split_ifs
      · rintro ⟨_, h1⟩
        simp only [mem_insert, mem_image] at h1
        rcases h1 with h1b | ⟨r, hr, hr1⟩
        · exact hb _ h1b
        · rcases hr with h0 | hrQ
          · have := congrArg Fin.val (h0.symm.trans (ha hr1)); dsimp at this; omega
          · have h1' := congrArg Fin.val (ha hr1); have h2' := hQ_sub r hrQ
            dsimp at h1'; omega
      · rintro ⟨h0, _⟩
        simp only [mem_insert, mem_image] at h0
        rcases h0 with h0b | ⟨r, hr, hr0⟩
        · exact hb _ h0b
        · rcases hr with h1 | hrQ
          · have := congrArg Fin.val (h1.symm.trans (ha hr0)); dsimp at this; omega
          · have h1' := congrArg Fin.val (ha hr0); have h2' := hQ_sub r hrQ
            dsimp at h1'; omega
    have hGs_inj : Function.Injective Gs := by
      intro s t hst
      by_contra hne
      have hmem : a (q s) ∈ Gs t := by
        simp only [Gs, mem_union, mem_image, mem_erase]
        exact Or.inr ⟨q s, ⟨fun h ↦ hne (hq_inj h), hq_mem s⟩, rfl⟩
      rw [← hst] at hmem
      simp only [Gs, mem_union, mem_insert, mem_singleton, mem_image, mem_erase] at hmem
      rcases hmem with (h0 | h1 | hb') | ⟨r, ⟨hr_ne, _⟩, hr⟩
      · have h1' := congrArg Fin.val (ha h0); have h2' := hq_ge2 s; dsimp at h1'; omega
      · have h1' := congrArg Fin.val (ha h1); have h2' := hq_ge2 s; dsimp at h1'; omega
      · exact hb (q s) hb'
      · exact hr_ne (ha hr)
    have hG₀_notin : G₀ ∉ insert G_last (univ.image Gs) := by
      simp only [mem_insert, mem_image, mem_univ, true_and]
      rintro (hEq | ⟨s, hEq⟩)
      · exact hb_not_G₀ (hEq ▸ hb_Glast)
      · exact hb_not_G₀ (hEq ▸ hb_Gs s)
    have hGlast_notin : G_last ∉ univ.image Gs := by
      simp only [mem_image, mem_univ, true_and]
      rintro ⟨s, hs⟩
      exact hGlast_not_both ⟨hs ▸ by simp [Gs], hs ▸ by simp [Gs]⟩
    let coll : Finset (Finset P) := insert G₀ (insert G_last (univ.image Gs))
    have hcoll_card : coll.card = k := by
      rw [card_insert_of_notMem hG₀_notin, card_insert_of_notMem hGlast_notin,
        card_image_of_injective _ hGs_inj, card_fin]
      omega
    have hcoll_sub : coll ⊆ Γ.minimalAuthorized.filter (· ⊆ T) := by
      intro E hE
      rcases mem_insert.mp hE with rfl | hE'
      · exact mem_filter.mpr
          ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq hG₀_card).mpr hG₀_mem, hG₀_sub⟩
      · rcases mem_insert.mp hE' with rfl | hE''
        · exact mem_filter.mpr
            ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq hGlast_card).mpr hGlast_mem, hGlast_sub⟩
        · obtain ⟨s, _, rfl⟩ := mem_image.mp hE''
          exact mem_filter.mpr
            ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq (hGs_card s)).mpr (hGs_mem s), hGs_sub s⟩
    rw [wCount_def, ← hcoll_card]
    exact card_le_card hcoll_sub
  have hw_le : wCount T Γ ≤ k + 1 := hHom.wCount_le_succ hT_card
  have hw_ne : wCount T Γ ≠ k := fun hw ↦ hk_not (mem_omegaSet_iff.mpr ⟨T, hT_card, hw⟩)
  have hall_T := (hHom.wCount_eq_succ_iff hT_card).mp (by omega)
  refine ⟨hall_T _ ?_ ?_, hall_T _ ?_ ?_⟩
  · intro x hx
    simp only [mem_insert, mem_image] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩
    · exact mem_insert_self _ _
    · rcases hr with rfl | hrQ
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_self _ _))
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (mem_insert_of_mem hrQ)))
  · rw [card_insert_of_notMem (fun h ↦ by
        obtain ⟨r, _, hr⟩ := mem_image.mp h; exact hb r hr),
      card_image_of_injective _ ha,
      card_insert_of_notMem (fun h ↦ by have := hQ_sub _ h; dsimp at this; omega), hQ_card]
    omega
  · intro x hx
    simp only [mem_insert, mem_image] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩
    · exact mem_insert_self _ _
    · rcases hr with rfl | hrQ
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (mem_insert_self _ _)))
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (mem_insert_of_mem hrQ)))
  · rw [card_insert_of_notMem (fun h ↦ by
        obtain ⟨r, _, hr⟩ := mem_image.mp h; exact hb r hr),
      card_image_of_injective _ ha,
      card_insert_of_notMem (fun h ↦ by have := hQ_sub _ h; dsimp at this; omega), hQ_card]
    omega

/-- **Lemma 4.4 (`\label{lemma3}`, `main.tex:465-598`)** for all `3 ≤ k`:
if `Γ` is `k`-homogeneous with `k ∉ omegaSet (k + 1) Γ` and `(k - 1) / k < optimalInfoRate Γ`,
`a : Fin (k + 1) → P` is injective, `b ∉ range a`, `wCount (univ.image a) Γ = k + 1`, and the
boundary `k`-sets `(4.9)` and `(4.10)` belong to `Γ`, then `induce Γ (insert b (univ.image a))` is
`(k, k + 2)`-threshold. (At `k = 2`, Lemma 4.4 fails; see `not_lemma_4_4` in
`Counterexamples.lean`.) -/
theorem lemma_4_4 {k : ℕ} (hk : 3 ≤ k) {Γ : AccessStructure P} (hHom : IsKHomogeneous k Γ)
    (hk_not : k ∉ omegaSet (k + 1) Γ)
    (hrate : ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ)
    {a : Fin (k + 1) → P} (ha : Function.Injective a) {b : P} (hb : ∀ i : Fin (k + 1), a i ≠ b)
    (hw : wCount (univ.image a) Γ = k + 1)
    (h49 : ∀ (idx : Fin (k - 3) → {j : Fin (k + 1) // 2 ≤ j.val}),
      Function.Injective idx →
      ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ univ.image (fun t ↦ a (idx t).1)) ∈ Γ)
    (h410 : ∀ (idx : Fin (k - 3) → {j : Fin (k + 1) // j.val < k - 1}),
      Function.Injective idx →
      ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪ univ.image (fun t ↦ a (idx t).1)) ∈ Γ) :
    induce Γ (insert b (univ.image a)) = AccessStructure.threshold _ k := by
  by_cases hk3 : k = 3
  · subst hk3
    have hrate3 : (2 : ℝ) / 3 < optimalInfoRate Γ := by norm_num at hrate; exact hrate
    have h01b : ({a 0, a 1, b} : Finset P) ∈ Γ := by
      let emptyIdx : Fin (3 - 3) → {j : Fin 4 // 2 ≤ j.val} := fun t ↦ t.elim0
      have h := h49 emptyIdx fun t ↦ t.elim0
      have hempty : (univ.image (fun t ↦ a (emptyIdx t).1) : Finset P) = ∅ := by
        simp [Finset.univ_eq_empty]
      simpa [hempty] using h
    have h23b : ({a 2, a 3, b} : Finset P) ∈ Γ := by
      let emptyIdx : Fin (3 - 3) → {j : Fin 4 // j.val < 2} := fun t ↦ t.elim0
      have h := h410 emptyIdx fun t ↦ t.elim0
      have hempty : (univ.image (fun t ↦ a (emptyIdx t).1) : Finset P) = ∅ := by
        simp [Finset.univ_eq_empty]
      simpa [hempty] using h
    exact lemma_4_4_k_eq_three hHom hk_not hrate3 ha hb hw h01b h23b
  · have hk4 : 4 ≤ k := by omega
    have himg_k1 : (univ.image a).card = k + 1 := by rw [card_image_of_injective _ ha, card_fin]
    have hall_a : ∀ E ⊆ univ.image a, E.card = k → E ∈ Γ :=
      (hHom.wCount_eq_succ_iff himg_k1).mp hw
    have h49_set : ∀ S : Finset (Fin (k + 1)), S.card = k - 3 → (∀ r ∈ S, 2 ≤ r.val) →
        ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ S.image a) ∈ Γ := fun S hSc hS2 ↦
      forall_image_of_subtype_inj (Q := fun T ↦ ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ T) ∈ Γ)
        a h49 hSc hS2
    have h410_set : ∀ S : Finset (Fin (k + 1)), S.card = k - 3 → (∀ r ∈ S, r.val < k - 1) →
        ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪ S.image a) ∈ Γ := fun S hSc hS_lt ↦
      forall_image_of_subtype_inj
        (Q := fun T ↦ ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪ T) ∈ Γ)
        a h410 hSc hS_lt
    rw [induce_eq_threshold_iff hHom]
    intro E hES hEk
    by_cases hbE : b ∈ E
    · have hErb_sub : E.erase b ⊆ univ.image a := fun x hx ↦
        (mem_insert.mp (hES (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
      have hErb_card : (E.erase b).card = k - 1 := by rw [card_erase_of_mem hbE, hEk]
      classical
      let I : Finset (Fin (k + 1)) := univ.filter fun r ↦ a r ∈ E.erase b
      have hI_img : I.image a = E.erase b := by
        ext x
        simp only [I, mem_image, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ?_⟩
        obtain ⟨r, _, hrx⟩ := mem_image.mp (hErb_sub hx)
        exact ⟨r, hrx ▸ hx, hrx⟩
      have hI_card : I.card = k - 1 := by
        rw [← card_image_of_injective I ha, hI_img, hErb_card]
      have hE_eq : E = insert b (I.image a) := by rw [hI_img, insert_erase hbE]
      by_cases h0 : (⟨0, by omega⟩ : Fin (k + 1)) ∈ I <;>
        by_cases h1 : (⟨1, by omega⟩ : Fin (k + 1)) ∈ I
      · let Q : Finset (Fin (k + 1)) := (I.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩
        have h1_er : (⟨1, by omega⟩ : Fin (k + 1)) ∈ I.erase ⟨0, by omega⟩ :=
          mem_erase.mpr ⟨by simp [Fin.ext_iff], h1⟩
        have hQ_card : Q.card = k - 3 := by
          rw [card_erase_of_mem h1_er, card_erase_of_mem h0, hI_card]
          omega
        have hQ_ge2 : ∀ r ∈ Q, 2 ≤ r.val := fun r hr ↦ by
          have hr1 : r ≠ ⟨1, by omega⟩ := (mem_erase.mp hr).1
          have hr0 : r ≠ ⟨0, by omega⟩ := (mem_erase.mp (mem_of_mem_erase hr)).1
          have hv0 : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have hv1 : r.val ≠ 1 := fun h ↦ hr1 (Fin.ext h)
          omega
        have hEq : insert b (I.image a) = {a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪ Q.image a := by
          ext x
          simp only [Q, mem_union, mem_insert, mem_singleton, mem_image, mem_erase]
          constructor
          · rintro (rfl | ⟨r, hrI, rfl⟩)
            · exact Or.inl (Or.inr (Or.inr rfl))
            · by_cases hr0 : r = ⟨0, by omega⟩
              · subst hr0; exact Or.inl (Or.inl rfl)
              · by_cases hr1 : r = ⟨1, by omega⟩
                · subst hr1; exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inr ⟨r, ⟨hr1, hr0, hrI⟩, rfl⟩
          · rintro ((rfl | rfl | rfl) | ⟨r, ⟨_, _, hrI⟩, rfl⟩)
            · exact Or.inr ⟨⟨0, by omega⟩, h0, rfl⟩
            · exact Or.inr ⟨⟨1, by omega⟩, h1, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨r, hrI, rfl⟩
        rw [hE_eq, hEq]
        exact h49_set Q hQ_card hQ_ge2
      · let Q : Finset (Fin (k + 1)) := I.erase ⟨0, by omega⟩
        have hQ_card : Q.card = k - 2 := by rw [card_erase_of_mem h0, hI_card]; omega
        have hQ_ge2 : ∀ r ∈ Q, 2 ≤ r.val := fun r hr ↦ by
          have hr0 : r ≠ ⟨0, by omega⟩ := (mem_erase.mp hr).1
          have hr1 : r ≠ ⟨1, by omega⟩ := fun h ↦ h1 (h ▸ mem_of_mem_erase hr)
          have hv0 : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have hv1 : r.val ≠ 1 := fun h ↦ hr1 (Fin.ext h)
          omega
        have hI_eq : insert ⟨0, by omega⟩ Q = I := insert_erase h0
        rw [hE_eq, ← hI_eq]
        exact (lemma_4_4_pair_mem_of_k_ge_four hk4 hHom hk_not hrate ha hb hw h49 h410
          hQ_ge2 hQ_card).1
      · let Q : Finset (Fin (k + 1)) := I.erase ⟨1, by omega⟩
        have hQ_card : Q.card = k - 2 := by rw [card_erase_of_mem h1, hI_card]; omega
        have hQ_ge2 : ∀ r ∈ Q, 2 ≤ r.val := fun r hr ↦ by
          have hr1 : r ≠ ⟨1, by omega⟩ := (mem_erase.mp hr).1
          have hr0 : r ≠ ⟨0, by omega⟩ := fun h ↦ h0 (h ▸ mem_of_mem_erase hr)
          have hv0 : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have hv1 : r.val ≠ 1 := fun h ↦ hr1 (Fin.ext h)
          omega
        have hI_eq : insert ⟨1, by omega⟩ Q = I := insert_erase h1
        rw [hE_eq, ← hI_eq]
        exact (lemma_4_4_pair_mem_of_k_ge_four hk4 hHom hk_not hrate ha hb hw h49 h410
          hQ_ge2 hQ_card).2
      · have hI_eq : I = idxRange (k + 1) 2 k := by
          refine eq_of_subset_of_card_le (fun r hr ↦ mem_idxRange.mpr ?_) ?_
          · have hr0 : r.val ≠ 0 := fun h ↦ h0 ((Fin.ext h : r = ⟨0, by omega⟩) ▸ hr)
            have hr1 : r.val ≠ 1 := fun h ↦ h1 ((Fin.ext h : r = ⟨1, by omega⟩) ▸ hr)
            omega
          · rw [card_idxRange (n := k + 1) (lo := 2) (hi := k) (by omega), hI_card]
            omega
        let S : Finset (Fin (k + 1)) := idxRange (k + 1) 2 (k - 2)
        have hS_card : S.card = k - 3 := by
          rw [card_idxRange (n := k + 1) (lo := 2) (hi := k - 2) (by omega)]
          omega
        have hS_lt : ∀ r ∈ S, r.val < k - 1 := fun r hr ↦ by
          have := (mem_idxRange.mp hr).2; omega
        have hEq : insert b (I.image a) =
            {a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪ S.image a := by
          rw [hI_eq]
          ext x
          simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange, S]
          constructor
          · rintro (rfl | ⟨r, ⟨hlo, hhi⟩, rfl⟩)
            · exact Or.inl (Or.inr (Or.inr rfl))
            · by_cases hr1 : r.val = k - 1
              · rw [show r = ⟨k - 1, by omega⟩ from Fin.ext hr1]
                exact Or.inl (Or.inl rfl)
              · by_cases hr2 : r.val = k
                · rw [show r = ⟨k, by omega⟩ from Fin.ext hr2]
                  exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
          · rintro ((rfl | rfl | rfl) | ⟨r, ⟨hlo, hhi⟩, rfl⟩)
            · exact Or.inr ⟨⟨k - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
            · exact Or.inr ⟨⟨k, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
        rw [hE_eq, hEq]
        exact h410_set S hS_card hS_lt
    · exact hall_a E (fun x hx ↦ (mem_insert.mp (hES hx)).resolve_left fun h ↦ hbE (h ▸ hx)) hEk

end Lemma44

section NonVacuity44

private lemma fin_threshold_forall_isEssential44 {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ p : Fin n, (AccessStructure.threshold (Fin n) k).IsEssential p := by
  intro p
  rw [isEssential_iff_exists_minimalAuthorized]
  have hcard_er : k - 1 ≤ ((Finset.univ : Finset (Fin n)).erase p).card := by
    rw [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hcard_er
  have hpS : p ∉ S := fun hp ↦ (mem_erase.mp (hSsub hp)).1 rfl
  refine ⟨insert p S, ?_, mem_insert_self p S⟩
  rw [minimalAuthorized_threshold, mem_powersetCard]
  exact ⟨subset_univ _, by rw [card_insert_of_notMem hpS, hScard]; omega⟩

private lemma fin_threshold_omegaSet44 {k n : ℕ} (hk1n : k + 1 ≤ n) :
    omegaSet (k + 1) (AccessStructure.threshold (Fin n) k) = {k + 1} := by
  have hHom := threshold_isKHomogeneous (P := Fin n) k
  ext r
  rw [mem_omegaSet_iff, mem_singleton]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact (hHom.wCount_eq_succ_iff hQ).mpr fun E _ hEk ↦
      AccessStructure.mem_threshold.mpr (by omega)
  · rintro rfl
    obtain ⟨Q, _, hQ⟩ := exists_subset_card_eq (by simpa using hk1n :
      k + 1 ≤ (Finset.univ : Finset (Fin n)).card)
    refine ⟨Q, hQ, (hHom.wCount_eq_succ_iff hQ).mpr fun E _ hEk ↦
      AccessStructure.mem_threshold.mpr (by omega)⟩

-- Non-vacuity check for `lemma_4_4` at `k = 4` on `Fin 6`.
example :
    let Γ := AccessStructure.threshold (Fin 6) 4
    induce Γ (insert (5 : Fin 6)
      (univ.image fun i : Fin 5 ↦ (⟨i.val, by omega⟩ : Fin 6))) =
        AccessStructure.threshold _ 4 := by
  let Γ := AccessStructure.threshold (Fin 6) 4
  have hHom : IsKHomogeneous 4 Γ := threshold_isKHomogeneous 4
  have hConn : ∀ p : Fin 6, Γ.IsEssential p :=
    fin_threshold_forall_isEssential44 (by decide) (by decide)
  have h4 : 4 ∉ omegaSet 5 Γ := by rw [fin_threshold_omegaSet44 (by decide)]; decide
  have hId : IsIdeal Γ := threshold_isIdeal (by decide) (Fin 6) (by decide)
  have hrate : ((4 : ℝ) - 1) / (4 : ℝ) < optimalInfoRate Γ := by
    rw [hId.optimalInfoRate_eq_one hConn]
    norm_num
  let a : Fin 5 → Fin 6 := fun i ↦ ⟨i.val, by omega⟩
  have ha : Function.Injective a := fun i j hij ↦ by simpa [a, Fin.ext_iff] using hij
  have hw : wCount (univ.image a) Γ = 5 := by
    refine (hHom.wCount_eq_succ_iff (by rw [card_image_of_injective _ ha, card_fin])).mpr ?_
    intro E _ hE4
    exact AccessStructure.mem_threshold.mpr (by omega)
  refine lemma_4_4 (by decide) hHom h4 hrate ha (fun i ↦ by fin_cases i <;> decide) hw ?_ ?_
  · intro idx hidx
    rw [AccessStructure.mem_threshold]
    have hdisj : Disjoint ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, (5 : Fin 6)} : Finset (Fin 6))
        (univ.image fun t ↦ a (idx t).1) := by
      rw [disjoint_left]
      intro x hx hximg
      obtain ⟨t, _, rfl⟩ := mem_image.mp hximg
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h0 | h1 | h5
      · have hval := congrArg Fin.val (ha h0)
        have hge := (idx t).2
        dsimp at hval
        omega
      · have hval := congrArg Fin.val (ha h1)
        have hge := (idx t).2
        dsimp at hval
        omega
      · have hval := congrArg Fin.val h5
        have hlt := (idx t).1.isLt
        dsimp [a] at hval
        omega
    have hcard1 : ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, (5 : Fin 6)} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton]
        rintro (h | h)
        · have hval := congrArg Fin.val (ha h); dsimp at hval; omega
        · have hval := congrArg Fin.val h; dsimp [a] at hval; omega),
        card_pair (by
          intro h; have hval := congrArg Fin.val h; dsimp [a] at hval; omega)]
    have hcard2 : (univ.image fun t ↦ a (idx t).1).card = 1 := by
      rw [card_image_of_injective _ (fun s t h ↦ hidx (Subtype.ext (ha h))),
        card_univ, Fintype.card_fin]
    have htot := card_union_of_disjoint hdisj
    rw [hcard1, hcard2] at htot
    omega
  · intro idx hidx
    rw [AccessStructure.mem_threshold]
    have hdisj : Disjoint ({a ⟨4 - 1, by omega⟩, a ⟨4, by omega⟩, (5 : Fin 6)} : Finset (Fin 6))
        (univ.image fun t ↦ a (idx t).1) := by
      rw [disjoint_left]
      intro x hx hximg
      obtain ⟨t, _, rfl⟩ := mem_image.mp hximg
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h3 | h4' | h5
      · have hval := congrArg Fin.val (ha h3)
        have hge := (idx t).2
        dsimp at hval
        omega
      · have hval := congrArg Fin.val (ha h4')
        have hge := (idx t).2
        dsimp at hval
        omega
      · have hval := congrArg Fin.val h5
        have hlt := (idx t).1.isLt
        dsimp [a] at hval
        omega
    have hcard1 :
        ({a ⟨4 - 1, by omega⟩, a ⟨4, by omega⟩, (5 : Fin 6)} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton]
        rintro (h | h)
        · have hval := congrArg Fin.val (ha h); dsimp at hval; omega
        · have hval := congrArg Fin.val h; dsimp [a] at hval; omega),
        card_pair (by
          intro h; have hval := congrArg Fin.val h; dsimp [a] at hval; omega)]
    have hcard2 : (univ.image fun t ↦ a (idx t).1).card = 1 := by
      rw [card_image_of_injective _ (fun s t h ↦ hidx (Subtype.ext (ha h))),
        card_univ, Fintype.card_fin]
    have htot := card_union_of_disjoint hdisj
    rw [hcard1, hcard2] at htot
    omega

end NonVacuity44

end Papers.arxiv_2309_07479
