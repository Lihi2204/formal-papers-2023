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
# Section 4 Key Lemmas (`lemma_4_1` and `lemma_4_3`) for all `3 ≤ k`

Formalizes Lemmas 4.1 (`\label{lemma1}`, `main.tex:311-326`) and 4.3 (`\label{lemma2}`,
`main.tex:408-424`) of Younjin Kim, Jihye Kwon, and Hyang-Sook Lee (`arXiv:2309.07479v1`) for
all `3 ≤ k` (both statements fail at `k = 2`, as refuted in `Counterexamples.lean`):

* `lemma_4_1`: For `3 ≤ k`, proves Lemma 4.1 via the $w \le k - 1$ counting reduction and
  Padró–Sáez's Independent Sequence Method (`independentSequence_bound`).
* `lemma_4_3`: For `3 ≤ k`, delegates `k = 3` to `lemma_4_3_k_eq_three` (`Section4LemmasK3.lean`)
  and handles all `4 ≤ k` via `independentSequence_bound`.
-/

public section

open Finset

namespace Papers.arxiv_2309_07479

open SecretSharing (AccessStructure)

section Helpers43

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

end Helpers43

section Lemmas41And43

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **Lemma 4.1 (`\label{lemma1}`, `main.tex:311-326`)** for all `3 ≤ k`:
if `Γ` is `k`-homogeneous with `k ∉ Ω(k + 1, Γ)` and `(k - 1) / k < ρ*(Γ)`, `u : Fin (k + 1) → P`
is injective, `v ∉ range u`, and `{u 0, u 1} ∪ image (u ∘ idx) ∈ Γ` for every injective
`(k - 2)`-tuple `idx` in `{2, ..., k}`, then either `wCount (univ.image u) Γ = k + 1` or
`insert v ((univ.filter fun r ↦ 2 ≤ r.val).image u) ∉ Γ`. (At `k = 2`, Lemma 4.1 fails; see
`not_lemma_4_1` in `Counterexamples.lean`.) -/
theorem lemma_4_1 {k : ℕ} (hk : 3 ≤ k) {Γ : AccessStructure P} (hHom : IsKHomogeneous k Γ)
    (hk_not : k ∉ omegaSet (k + 1) Γ)
    (hrate : ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ)
    {u : Fin (k + 1) → P} (hu : Function.Injective u) {v : P}
    (hv : ∀ r : Fin (k + 1), u r ≠ v)
    (h01u : ∀ (idx : Fin (k - 2) → {r : Fin (k + 1) // 2 ≤ r.val}),
      Function.Injective idx →
      ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ univ.image (fun t ↦ u (idx t).1)) ∈ Γ) :
    wCount (univ.image u) Γ = k + 1 ∨
      insert v ((univ.filter fun r : Fin (k + 1) ↦ 2 ≤ r.val).image u) ∉ Γ := by
  classical
  by_cases hw : wCount (univ.image u) Γ = k + 1
  · exact Or.inl hw
  · refine Or.inr fun hT ↦ ?_
    have hfilt_eq : (univ.filter fun r : Fin (k + 1) ↦ 2 ≤ r.val) = idxRange (k + 1) 2 k := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_idxRange]; omega
    rw [hfilt_eq] at hT
    have h01_set : ∀ S : Finset (Fin (k + 1)), S.card = k - 2 → (∀ r ∈ S, 2 ≤ r.val) →
        ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S.image u) ∈ Γ := fun S hSc hS2 ↦
      forall_image_of_subtype_inj (Q := fun T ↦ ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ T) ∈ Γ)
        u h01u hSc hS2
    let tailIdx : Finset (Fin (k + 1)) := idxRange (k + 1) 2 k
    let cands : Finset (Finset P) :=
      (tailIdx.powersetCard (k - 2)).image fun S ↦
        {u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S.image u
    have hcands_sub : cands ⊆ Γ.minimalAuthorized.filter (· ⊆ univ.image u) := by
      intro M hM
      obtain ⟨S, hS_pow, rfl⟩ := mem_image.mp hM
      obtain ⟨hS_sub, hS_card⟩ := mem_powersetCard.mp hS_pow
      have hS2 : ∀ r ∈ S, 2 ≤ r.val := fun r hr ↦ (mem_idxRange.mp (hS_sub hr)).1
      have hdisj : Disjoint ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} : Finset P) (S.image u) := by
        rw [disjoint_left]
        intro x hx hximg
        obtain ⟨r, hrS, rfl⟩ := mem_image.mp hximg
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hr0 | hr1
        · have h1 := congrArg Fin.val (hu hr0); have h2 := hS2 r hrS; dsimp at h1; omega
        · have h1 := congrArg Fin.val (hu hr1); have h2 := hS2 r hrS; dsimp at h1; omega
      have hM_card : ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S.image u).card = k := by
        rw [card_union_of_disjoint hdisj,
          card_pair (fun h ↦ by have := congrArg Fin.val (hu h); dsimp at this; omega),
          card_image_of_injective _ hu, hS_card]
        omega
      have hM_mem : ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S.image u) ∈ Γ :=
        h01_set S hS_card hS2
      refine mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq hM_card).mpr hM_mem, ?_⟩
      intro x hx
      simp only [mem_union, mem_insert, mem_singleton, mem_image] at hx
      rcases hx with (rfl | rfl) | ⟨r, _, rfl⟩ <;> exact mem_image_of_mem _ (mem_univ _)
    have hcands_card : cands.card = k - 1 := by
      have hinj : Set.InjOn (fun S : Finset (Fin (k + 1)) ↦
            {u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S.image u)
          ↑(tailIdx.powersetCard (k - 2)) := by
        intro S₁ hS₁ S₂ hS₂ hEq
        dsimp only at hEq
        have hS₁2 : ∀ r ∈ S₁, 2 ≤ r.val :=
          fun r hr ↦ (mem_idxRange.mp ((mem_powersetCard.mp hS₁).1 hr)).1
        have hS₂2 : ∀ r ∈ S₂, 2 ≤ r.val :=
          fun r hr ↦ (mem_idxRange.mp ((mem_powersetCard.mp hS₂).1 hr)).1
        ext r
        constructor
        · intro hr₁
          have hmem : u r ∈ {u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S₂.image u := by
            rw [← hEq]
            exact mem_union_right _ (mem_image_of_mem _ hr₁)
          simp only [mem_union, mem_insert, mem_singleton, mem_image] at hmem
          rcases hmem with (hr0 | hr1) | ⟨s, hs₂, hsr⟩
          · have h1 := congrArg Fin.val (hu hr0); have h2 := hS₁2 r hr₁; dsimp at h1; omega
          · have h1 := congrArg Fin.val (hu hr1); have h2 := hS₁2 r hr₁; dsimp at h1; omega
          · exact (hu hsr) ▸ hs₂
        · intro hr₂
          have hmem : u r ∈ {u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S₁.image u := by
            rw [hEq]
            exact mem_union_right _ (mem_image_of_mem _ hr₂)
          simp only [mem_union, mem_insert, mem_singleton, mem_image] at hmem
          rcases hmem with (hr0 | hr1) | ⟨s, hs₁, hsr⟩
          · have h1 := congrArg Fin.val (hu hr0); have h2 := hS₂2 r hr₂; dsimp at h1; omega
          · have h1 := congrArg Fin.val (hu hr1); have h2 := hS₂2 r hr₂; dsimp at h1; omega
          · exact (hu hsr) ▸ hs₁
      rw [card_image_of_injOn hinj, card_powersetCard,
        card_idxRange (n := k + 1) (lo := 2) (hi := k) (by omega)]
      have hch : Nat.choose (k + 1 - 2) (k - 2) = Nat.choose (k - 1) 1 := by
        rw [show k + 1 - 2 = k - 1 by omega, ← Nat.choose_symm (by omega : k - 2 ≤ k - 1),
          show k - 1 - (k - 2) = 1 by omega]
      rw [hch, Nat.choose_one_right]
    have himg_k1 : (univ.image u).card = k + 1 := by rw [card_image_of_injective _ hu, card_fin]
    have hw_le : wCount (univ.image u) Γ ≤ k := by
      have := hHom.wCount_le_succ himg_k1; omega
    have hw_ne : wCount (univ.image u) Γ ≠ k := fun hwk ↦
      hk_not (mem_omegaSet_iff.mpr ⟨univ.image u, himg_k1, hwk⟩)
    have hcands_eq : Γ.minimalAuthorized.filter (· ⊆ univ.image u) = cands := by
      refine (eq_of_subset_of_card_le hcands_sub ?_).symm
      rw [hcands_card, ← wCount_def]
      omega
    have hnot_miss : ∀ (r₀ : Fin (k + 1)), r₀.val < 2 →
        ({u r₀} ∪ tailIdx.image u) ∉ Γ := by
      intro r₀ hr₀ hmem
      have hdisj : Disjoint ({u r₀} : Finset P) (tailIdx.image u) := by
        rw [disjoint_left]
        intro x hx hximg
        rw [mem_singleton.mp hx] at hximg
        obtain ⟨r, hr, hrr⟩ := mem_image.mp hximg
        have := congrArg Fin.val (hu hrr); have := (mem_idxRange.mp hr).1; omega
      have hE_card : ({u r₀} ∪ tailIdx.image u).card = k := by
        rw [card_union_of_disjoint hdisj, card_singleton, card_image_of_injective _ hu,
          card_idxRange (n := k + 1) (lo := 2) (hi := k) (by omega)]
        omega
      have hE_filt : ({u r₀} ∪ tailIdx.image u) ∈
          Γ.minimalAuthorized.filter (· ⊆ univ.image u) := by
        refine mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq hE_card).mpr hmem, ?_⟩
        intro x hx
        simp only [mem_union, mem_singleton, mem_image] at hx
        rcases hx with rfl | ⟨r, _, rfl⟩ <;> exact mem_image_of_mem _ (mem_univ _)
      rw [hcands_eq] at hE_filt
      obtain ⟨S, _, hS_eq⟩ := mem_image.mp hE_filt
      let r₁ : Fin (k + 1) := if r₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hr₁_ne : r₁ ≠ r₀ := fun h ↦ by
        rcases Nat.eq_zero_or_pos r₀.val with hz | hp
        · have := congrArg Fin.val h; simp [r₁, hz] at this
        · have := congrArg Fin.val h; simp [r₁, hp.ne'] at this; omega
      have hr₁_lt : r₁.val < 2 := by by_cases h0 : r₀.val = 0 <;> simp [r₁, h0]
      have hu1_in : u r₁ ∈ {u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S.image u := by
        by_cases h0 : r₀.val = 0
        · simp [r₁, h0]
        · have : r₁ = ⟨0, by omega⟩ := by simp [r₁, h0]
          simp [this]
      rw [hS_eq] at hu1_in
      simp only [mem_union, mem_singleton, mem_image] at hu1_in
      rcases hu1_in with hEq | ⟨r, hr, hEq⟩
      · exact hr₁_ne (hu hEq)
      · have := congrArg Fin.val (hu hEq); have := (mem_idxRange.mp hr).1; omega
    have h0M_not := hnot_miss ⟨0, by omega⟩ (by dsimp; omega)
    have h1M_not := hnot_miss ⟨1, by omega⟩ (by dsimp; omega)
    let C₁ : Finset P := {u ⟨0, by omega⟩, v} ∪ (idxRange (k + 1) 2 (k - 1)).image u
    by_cases hC₁ : C₁ ∈ Γ
    · let B : Fin k → Finset P := fun i ↦
        if i.val ≤ k - 2 then (idxRange (k + 1) 2 (i.val + 2)).image u
        else {u ⟨1, by omega⟩} ∪ tailIdx.image u
      let A : Finset P := {u ⟨0, by omega⟩, v} ∪ (idxRange (k + 1) 3 (k - 1)).image u
      let X : Fin k → Finset P := fun i ↦
        if i.val ≤ k - 3 then
          {u ⟨0, by omega⟩, v} ∪ (idxRange (k + 1) (i.val + 3) (k - 1)).image u
        else if i.val = k - 2 then {v}
        else {u ⟨0, by omega⟩}
      have hA_card : A.card = k - 1 := by
        have hdisj : Disjoint ({u ⟨0, by omega⟩, v} : Finset P)
            ((idxRange (k + 1) 3 (k - 1)).image u) := by
          rw [disjoint_left]
          intro x hx hximg
          obtain ⟨r, hr, rfl⟩ := mem_image.mp hximg
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with hr0 | hrv
          · have h1 := congrArg Fin.val (hu hr0); have h2 := (mem_idxRange.mp hr).1
            dsimp at h1; omega
          · exact hv r hrv
        rw [card_union_of_disjoint hdisj, card_pair (hv _), card_image_of_injective _ hu,
          card_idxRange (n := k + 1) (lo := 3) (hi := k - 1) (by omega)]
        omega
      have hA_not : A ∉ Γ := hHom.card_lt_notMem (by omega)
      have hB0_ne : (B ⟨0, by omega⟩).Nonempty := by
        simp only [B, show (⟨0, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega, ↓reduceIte]
        exact ⟨u ⟨2, by omega⟩, mem_image.mpr ⟨⟨2, by omega⟩,
          mem_idxRange.mpr ⟨le_rfl, by dsimp; omega⟩, rfl⟩⟩
      have hB_strict : StrictMono B := by
        intro i j hij
        have hij' : i.val < j.val := hij
        have hsub : B i ⊆ B j := by
          intro x hx
          by_cases hi : i.val ≤ k - 2 <;> by_cases hj : j.val ≤ k - 2
          · simp only [B, hi, ↓reduceIte, hj, mem_image, mem_idxRange] at hx ⊢
            obtain ⟨r, ⟨hlo, hhi⟩, rfl⟩ := hx
            exact ⟨r, ⟨hlo, by omega⟩, rfl⟩
          · simp only [B, hi, ↓reduceIte, mem_image, mem_idxRange] at hx
            simp only [B, hj, ↓reduceIte, mem_union, mem_image, mem_idxRange, tailIdx]
            obtain ⟨r, ⟨hlo, hhi⟩, rfl⟩ := hx
            exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
          · omega
          · omega
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩
        by_cases hj : j.val ≤ k - 2
        · have hi : i.val ≤ k - 2 := by omega
          have hmem : u ⟨j.val + 2, by omega⟩ ∈ B j := by
            simp only [B, hj, ↓reduceIte, mem_image, mem_idxRange]
            exact ⟨⟨j.val + 2, by omega⟩, ⟨by dsimp; omega, le_rfl⟩, rfl⟩
          rw [← hEq] at hmem
          simp only [B, hi, ↓reduceIte, mem_image, mem_idxRange] at hmem
          obtain ⟨r, ⟨_, hhi⟩, hr⟩ := hmem
          have := congrArg Fin.val (hu hr); dsimp at this; omega
        · have hi : i.val ≤ k - 2 := by omega
          have hmem : u ⟨1, by omega⟩ ∈ B j := by
            dsimp only [B]
            rw [ite_eq_right (by omega : ¬ j.val ≤ k - 2)]
            exact mem_union_left _ (mem_singleton_self _)
          rw [← hEq] at hmem
          simp only [B, hi, ↓reduceIte, mem_image, mem_idxRange] at hmem
          obtain ⟨r, ⟨hlo, _⟩, hr⟩ := hmem
          have := congrArg Fin.val (hu hr); dsimp at this; omega
      have hBlast_sub : B ⟨k - 1, by omega⟩ ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro huniv
        have hmem : v ∈ B ⟨k - 1, by omega⟩ := huniv ▸ mem_univ v
        simp only [B, show ¬ (⟨k - 1, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega, ↓reduceIte,
          mem_union, mem_singleton, mem_image] at hmem
        rcases hmem with hv1 | ⟨r, _, hrv⟩
        · exact hv _ hv1.symm
        · exact hv r hrv
      have hBlast_not : B ⟨k - 1, by omega⟩ ∉ Γ := by
        simp only [B, show ¬ (⟨k - 1, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega, ↓reduceIte]
        exact h1M_not
      have hX_sub : ∀ i : Fin k, X i ⊆ A := by
        intro i x hx
        by_cases hi3 : i.val ≤ k - 3
        · simp only [X, hi3, ↓reduceIte, mem_union, mem_insert, mem_singleton, mem_image,
            mem_idxRange] at hx
          simp only [A, mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
          rcases hx with h | ⟨r, ⟨hlo, hhi⟩, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨r, ⟨by omega, hhi⟩, rfl⟩
        · by_cases hi2 : i.val = k - 2
          · dsimp only [X] at hx
            rw [ite_eq_right hi3, ite_eq_left hi2, mem_singleton] at hx
            subst hx; simp [A]
          · dsimp only [X] at hx
            rw [ite_eq_right hi3, ite_eq_right hi2, mem_singleton] at hx
            subst hx; simp [A]
      have hcurr : ∀ i : Fin k, B i ∪ X i ∈ Γ := by
        intro i
        by_cases hi3 : i.val ≤ k - 3
        · have hi2 : i.val ≤ k - 2 := by omega
          have hEq : B i ∪ X i = C₁ := by
            simp only [B, hi2, ↓reduceIte, X, hi3, C₁]
            ext x
            simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
            constructor
            · rintro (⟨r, ⟨hlo, hhi⟩, rfl⟩ | (rfl | rfl) | ⟨r, ⟨hlo, hhi⟩, rfl⟩)
              · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr ⟨r, ⟨by omega, hhi⟩, rfl⟩
            · rintro ((rfl | rfl) | ⟨r, ⟨hlo, hhi⟩, rfl⟩)
              · exact Or.inr (Or.inl (Or.inl rfl))
              · exact Or.inr (Or.inl (Or.inr rfl))
              · by_cases hrle : r.val ≤ i.val + 2
                · exact Or.inl ⟨r, ⟨hlo, hrle⟩, rfl⟩
                · exact Or.inr (Or.inr ⟨r, ⟨by omega, hhi⟩, rfl⟩)
          rw [hEq]
          exact hC₁
        · by_cases hi2 : i.val = k - 2
          · have hEq : B i ∪ X i = insert v (tailIdx.image u) := by
              dsimp only [B, X, tailIdx]
              rw [ite_eq_left (by omega : i.val ≤ k - 2), ite_eq_right hi3, ite_eq_left hi2,
                show i.val + 2 = k by omega, union_comm, insert_eq]
            rw [hEq]
            exact hT
          · have hsub : ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪
                (idxRange (k + 1) 2 (k - 1)).image u) ⊆ B i ∪ X i := by
              dsimp only [B, X, tailIdx]
              rw [ite_eq_right (by omega : ¬ i.val ≤ k - 2), ite_eq_right hi3, ite_eq_right hi2]
              intro x hx
              simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange] at hx ⊢
              rcases hx with (rfl | rfl) | ⟨r, ⟨hlo, hhi⟩, rfl⟩
              · exact Or.inr rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩)
            exact Γ.mono hsub (h01_set (idxRange (k + 1) 2 (k - 1))
              (by rw [card_idxRange (n := k + 1) (lo := 2) (hi := k - 1) (by omega)]
                  omega)
              (fun r hr ↦ (mem_idxRange.mp hr).1))
      have hprev : ∀ i : Fin k,
          if i.val = 0 then X i ∉ Γ else B ⟨i.val - 1, by omega⟩ ∪ X i ∉ Γ := by
        intro i
        split_ifs with h0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi0]
          have hX0 : X ⟨0, by omega⟩ = A := by
            simp only [X, show (⟨0, by omega⟩ : Fin k).val ≤ k - 3 by dsimp; omega, ↓reduceIte,
              A, Nat.zero_add]
          rwa [hX0]
        · by_cases hi3 : i.val ≤ k - 3
          · apply hHom.card_lt_notMem
            have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ i.val := by
              simp only [B, show (⟨i.val - 1, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega,
                ↓reduceIte]
              rw [card_image_of_injective _ hu,
                card_idxRange (n := k + 1) (lo := 2) (hi := i.val - 1 + 2)
                  (by omega)]
              omega
            have hX_le : (X i).card ≤ k - 1 - i.val := by
              simp only [X, hi3, ↓reduceIte]
              refine (card_union_le _ _).trans ?_
              rw [card_pair (hv _), card_image_of_injective _ hu,
                card_idxRange (n := k + 1) (lo := i.val + 3) (hi := k - 1)
                  (by omega)]
              omega
            exact (card_union_le _ _).trans_lt (by omega)
          · by_cases hi2 : i.val = k - 2
            · apply hHom.card_lt_notMem
              have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ k - 2 := by
                simp only [B, show (⟨i.val - 1, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega,
                  ↓reduceIte]
                rw [card_image_of_injective _ hu,
                  card_idxRange (n := k + 1) (lo := 2) (hi := i.val - 1 + 2)
                    (by omega)]
                omega
              have hX_le : (X i).card = 1 := by
                dsimp only [X]
                rw [ite_eq_right hi3, ite_eq_left hi2, card_singleton]
              exact (card_union_le _ _).trans_lt (by omega)
            · have him1 : (⟨i.val - 1, by omega⟩ : Fin k).val ≤ k - 2 := by dsimp; omega
              have him1' : (⟨i.val - 1, by omega⟩ : Fin k).val + 2 = k := by dsimp; omega
              have hEq : B ⟨i.val - 1, by omega⟩ ∪ X i =
                  {u ⟨0, by omega⟩} ∪ tailIdx.image u := by
                dsimp only [B, X, tailIdx]
                rw [ite_eq_left him1, him1', ite_eq_right hi3, ite_eq_right hi2]
                exact union_comm _ _
              rw [hEq]
              exact h0M_not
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
    · let B : Fin k → Finset P := fun i ↦
        if i.val ≤ k - 2 then {u ⟨0, by omega⟩} ∪ (idxRange (k + 1) 2 (i.val + 1)).image u
        else C₁
      let A : Finset P := {u ⟨1, by omega⟩, u ⟨k, by omega⟩} ∪ (idxRange (k + 1) 2 (k - 2)).image u
      let X : Fin k → Finset P := fun i ↦
        if i.val ≤ k - 3 then
          {u ⟨1, by omega⟩, u ⟨k, by omega⟩} ∪ (idxRange (k + 1) (i.val + 2) (k - 2)).image u
        else if i.val = k - 2 then {u ⟨1, by omega⟩}
        else {u ⟨k, by omega⟩}
      have hA_card : A.card = k - 1 := by
        have hdisj : Disjoint ({u ⟨1, by omega⟩, u ⟨k, by omega⟩} : Finset P)
            ((idxRange (k + 1) 2 (k - 2)).image u) := by
          rw [disjoint_left]
          intro x hx hximg
          obtain ⟨r, hr, rfl⟩ := mem_image.mp hximg
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with hr1 | hrk
          · have h1 := congrArg Fin.val (hu hr1); have h2 := (mem_idxRange.mp hr).1
            dsimp at h1; omega
          · have h1 := congrArg Fin.val (hu hrk); have h2 := (mem_idxRange.mp hr).2
            dsimp at h1; omega
        rw [card_union_of_disjoint hdisj,
          card_pair (fun h ↦ by have := congrArg Fin.val (hu h); dsimp at this; omega),
          card_image_of_injective _ hu,
          card_idxRange (n := k + 1) (lo := 2) (hi := k - 2) (by omega)]
        omega
      have hA_not : A ∉ Γ := hHom.card_lt_notMem (by omega)
      have hB0_ne : (B ⟨0, by omega⟩).Nonempty := by
        simp only [B, show (⟨0, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega, ↓reduceIte]
        exact ⟨u ⟨0, by omega⟩, mem_union_left _ (mem_singleton_self _)⟩
      have hB_strict : StrictMono B := by
        intro i j hij
        have hij' : i.val < j.val := hij
        have hsub : B i ⊆ B j := by
          intro x hx
          by_cases hi : i.val ≤ k - 2 <;> by_cases hj : j.val ≤ k - 2
          · simp only [B, hi, ↓reduceIte, hj, mem_union, mem_image, mem_idxRange] at hx ⊢
            rcases hx with hx0 | ⟨r, ⟨hlo, hhi⟩, rfl⟩
            · exact Or.inl hx0
            · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
          · simp only [B, hi, ↓reduceIte, mem_union, mem_singleton, mem_image, mem_idxRange] at hx
            simp only [B, hj, ↓reduceIte, C₁, mem_union, mem_insert, mem_singleton, mem_image,
              mem_idxRange]
            rcases hx with rfl | ⟨r, ⟨hlo, hhi⟩, rfl⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
          · omega
          · omega
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩
        by_cases hj : j.val ≤ k - 2
        · have hi : i.val ≤ k - 2 := by omega
          have hmem : u ⟨j.val + 1, by omega⟩ ∈ B j := by
            simp only [B, hj, ↓reduceIte, mem_union, mem_image, mem_idxRange]
            exact Or.inr ⟨⟨j.val + 1, by omega⟩, ⟨by dsimp; omega, le_rfl⟩, rfl⟩
          rw [← hEq] at hmem
          simp only [B, hi, ↓reduceIte, mem_union, mem_singleton, mem_image, mem_idxRange] at hmem
          rcases hmem with h0 | ⟨r, ⟨_, hhi⟩, hr⟩
          · have := congrArg Fin.val (hu h0); dsimp at this; omega
          · have := congrArg Fin.val (hu hr); dsimp at this; omega
        · have hi : i.val ≤ k - 2 := by omega
          have hmem : v ∈ B j := by
            dsimp only [B, C₁]
            rw [ite_eq_right hj]
            exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
          rw [← hEq] at hmem
          simp only [B, hi, ↓reduceIte, mem_union, mem_singleton, mem_image] at hmem
          rcases hmem with hv0 | ⟨r, _, hrv⟩
          · exact hv _ hv0.symm
          · exact hv r hrv
      have hBlast_sub : B ⟨k - 1, by omega⟩ ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro huniv
        have hmem : u ⟨1, by omega⟩ ∈ B ⟨k - 1, by omega⟩ := huniv ▸ mem_univ _
        simp only [B, show ¬ (⟨k - 1, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega, ↓reduceIte,
          C₁, mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange] at hmem
        rcases hmem with (h10 | h1v) | ⟨r, ⟨hlo, _⟩, hr1⟩
        · have := congrArg Fin.val (hu h10); dsimp at this; omega
        · exact hv _ h1v
        · have := congrArg Fin.val (hu hr1); dsimp at this; omega
      have hBlast_not : B ⟨k - 1, by omega⟩ ∉ Γ := by
        simp only [B, show ¬ (⟨k - 1, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega, ↓reduceIte]
        exact hC₁
      have hX_sub : ∀ i : Fin k, X i ⊆ A := by
        intro i x hx
        by_cases hi3 : i.val ≤ k - 3
        · simp only [X, hi3, ↓reduceIte, mem_union, mem_insert, mem_singleton, mem_image,
            mem_idxRange] at hx
          simp only [A, mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
          rcases hx with h | ⟨r, ⟨hlo, hhi⟩, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨r, ⟨by omega, hhi⟩, rfl⟩
        · by_cases hi2 : i.val = k - 2
          · dsimp only [X] at hx
            rw [ite_eq_right hi3, ite_eq_left hi2, mem_singleton] at hx
            subst hx; simp [A]
          · dsimp only [X] at hx
            rw [ite_eq_right hi3, ite_eq_right hi2, mem_singleton] at hx
            subst hx; simp [A]
      have hcurr : ∀ i : Fin k, B i ∪ X i ∈ Γ := by
        intro i
        by_cases hi3 : i.val ≤ k - 3
        · have hi2 : i.val ≤ k - 2 := by omega
          let S : Finset (Fin (k + 1)) :=
            insert ⟨k, by omega⟩
              (idxRange (k + 1) 2 (i.val + 1) ∪ idxRange (k + 1) (i.val + 2) (k - 2))
          have hdisj : Disjoint (idxRange (k + 1) 2 (i.val + 1))
              (idxRange (k + 1) (i.val + 2) (k - 2)) := by
            rw [disjoint_left]; intro r hr1 hr2
            rw [mem_idxRange] at hr1 hr2; omega
          have hS_card : S.card = k - 2 := by
            rw [card_insert_of_notMem (by simp [mem_idxRange]; omega),
              card_union_of_disjoint hdisj,
              card_idxRange (n := k + 1) (lo := 2) (hi := i.val + 1) (by omega),
              card_idxRange (n := k + 1) (lo := i.val + 2) (hi := k - 2) (by omega)]
            omega
          have hS2 : ∀ r ∈ S, 2 ≤ r.val := fun r hr ↦ by
            rcases mem_insert.mp hr with rfl | hr'
            · dsimp; omega
            · rcases mem_union.mp hr' with hr1 | hr2
              · exact (mem_idxRange.mp hr1).1
              · have := (mem_idxRange.mp hr2).1; omega
          have hEq : B i ∪ X i = {u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S.image u := by
            dsimp only [B, X, S]
            rw [ite_eq_left hi2, ite_eq_left hi3, image_insert, image_union]
            ext x
            simp only [mem_union, mem_insert, mem_singleton]
            constructor
            · rintro ((h0 | h1) | ((h2 | hk') | h3))
              · exact Or.inl (Or.inl h0)
              · exact Or.inr (Or.inr (Or.inl h1))
              · exact Or.inl (Or.inr h2)
              · exact Or.inr (Or.inl hk')
              · exact Or.inr (Or.inr (Or.inr h3))
            · rintro ((h0 | h2) | (hk' | (h1 | h3)))
              · exact Or.inl (Or.inl h0)
              · exact Or.inr (Or.inl (Or.inl h2))
              · exact Or.inr (Or.inl (Or.inr hk'))
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (Or.inr h3)
          rw [hEq]
          exact h01_set S hS_card hS2
        · by_cases hi2 : i.val = k - 2
          · let S : Finset (Fin (k + 1)) := idxRange (k + 1) 2 (k - 1)
            have hS_card : S.card = k - 2 := by
              rw [card_idxRange (n := k + 1) (lo := 2) (hi := k - 1) (by omega)]
              omega
            have hS2 : ∀ r ∈ S, 2 ≤ r.val := fun r hr ↦ (mem_idxRange.mp hr).1
            have hEq : B i ∪ X i = {u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪ S.image u := by
              dsimp only [B, X, S]
              rw [ite_eq_left (by omega : i.val ≤ k - 2), ite_eq_right hi3, ite_eq_left hi2,
                show i.val + 1 = k - 1 by omega]
              ext x
              simp only [mem_union, mem_insert, mem_singleton]
              constructor
              · rintro ((h0 | h1) | h2)
                · exact Or.inl (Or.inl h0)
                · exact Or.inr h1
                · exact Or.inl (Or.inr h2)
              · rintro ((h0 | h2) | h1)
                · exact Or.inl (Or.inl h0)
                · exact Or.inr h2
                · exact Or.inl (Or.inr h1)
            rw [hEq]
            exact h01_set S hS_card hS2
          · have hsub : insert v (tailIdx.image u) ⊆ B i ∪ X i := by
              dsimp only [B, X, C₁, tailIdx]
              rw [ite_eq_right (by omega : ¬ i.val ≤ k - 2), ite_eq_right hi3, ite_eq_right hi2]
              intro x hx
              simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange] at hx ⊢
              rcases hx with rfl | ⟨r, ⟨hlo, hhi⟩, rfl⟩
              · exact Or.inl (Or.inl (Or.inr rfl))
              · by_cases hrk : r.val = k
                · rw [show r = ⟨k, by omega⟩ from Fin.ext hrk]; exact Or.inr rfl
                · exact Or.inl (Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩)
            exact Γ.mono hsub hT
      have hprev : ∀ i : Fin k,
          if i.val = 0 then X i ∉ Γ else B ⟨i.val - 1, by omega⟩ ∪ X i ∉ Γ := by
        intro i
        split_ifs with h0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi0]
          have hX0 : X ⟨0, by omega⟩ = A := by
            simp only [X, show (⟨0, by omega⟩ : Fin k).val ≤ k - 3 by dsimp; omega, ↓reduceIte,
              A, Nat.zero_add]
          rwa [hX0]
        · by_cases hi3 : i.val ≤ k - 3
          · apply hHom.card_lt_notMem
            have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ i.val := by
              simp only [B, show (⟨i.val - 1, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega,
                ↓reduceIte]
              refine (card_union_le _ _).trans ?_
              rw [card_singleton, card_image_of_injective _ hu,
                card_idxRange (n := k + 1) (lo := 2) (hi := i.val - 1 + 1)
                  (by omega)]
              omega
            have hX_le : (X i).card ≤ k - 1 - i.val := by
              simp only [X, hi3, ↓reduceIte]
              refine (card_union_le _ _).trans ?_
              rw [card_pair (fun h ↦ by have := congrArg Fin.val (hu h); dsimp at this; omega),
                card_image_of_injective _ hu,
                card_idxRange (n := k + 1) (lo := i.val + 2) (hi := k - 2)
                  (by omega)]
              omega
            exact (card_union_le _ _).trans_lt (by omega)
          · by_cases hi2 : i.val = k - 2
            · apply hHom.card_lt_notMem
              have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ k - 2 := by
                simp only [B, show (⟨i.val - 1, by omega⟩ : Fin k).val ≤ k - 2 by dsimp; omega,
                  ↓reduceIte]
                refine (card_union_le _ _).trans ?_
                rw [card_singleton, card_image_of_injective _ hu,
                  card_idxRange (n := k + 1) (lo := 2) (hi := i.val - 1 + 1)
                    (by omega)]
                omega
              have hX_le : (X i).card = 1 := by
                dsimp only [X]
                rw [ite_eq_right hi3, ite_eq_left hi2, card_singleton]
              exact (card_union_le _ _).trans_lt (by omega)
            · have him1 : (⟨i.val - 1, by omega⟩ : Fin k).val ≤ k - 2 := by dsimp; omega
              have him1' : (⟨i.val - 1, by omega⟩ : Fin k).val + 1 = k - 1 := by dsimp; omega
              have hEq : B ⟨i.val - 1, by omega⟩ ∪ X i =
                  {u ⟨0, by omega⟩} ∪ tailIdx.image u := by
                dsimp only [B, X, tailIdx]
                rw [ite_eq_left him1, him1', ite_eq_right hi3, ite_eq_right hi2]
                ext x
                simp only [mem_union, mem_singleton, mem_image, mem_idxRange]
                constructor
                · rintro ((rfl | ⟨r, ⟨hlo, hhi⟩, rfl⟩) | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
                  · exact Or.inr ⟨⟨k, by omega⟩, ⟨by dsimp; omega, le_rfl⟩, rfl⟩
                · rintro (rfl | ⟨r, ⟨hlo, hhi⟩, rfl⟩)
                  · exact Or.inl (Or.inl rfl)
                  · by_cases hrk : r.val = k
                    · rw [show r = ⟨k, by omega⟩ from Fin.ext hrk]; exact Or.inr rfl
                    · exact Or.inl (Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩)
              rw [hEq]
              exact h0M_not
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

/-- **Lemma 4.3 (`\label{lemma2}`, `main.tex:408-424`)** for all `3 ≤ k`:
if `Γ` is `k`-homogeneous with `(k - 1) / k < optimalInfoRate Γ`, `a : Fin (k + 1) → P` is
injective, `b₁ ≠ b₂` are disjoint from `range a`, `wCount (univ.image a) Γ = k + 1`, and
`{a 0, b₁, b₂} ∪ {a (idx t) | t}` belongs to `Γ` for every injective `(k - 3)`-tuple `idx` in
`{1, ..., k}`, then there exists an injective `(k - 1)`-tuple `idx : Fin (k - 1) → Fin (k + 1)`
such that `{b₁} ∪ image (a ∘ idx) ∈ Γ` or `{b₂} ∪ image (a ∘ idx) ∈ Γ`. (At `k = 2`, Lemma 4.3
fails; see `not_lemma_4_3` in `Counterexamples.lean`.) -/
theorem lemma_4_3 {k : ℕ} (hk : 3 ≤ k) {Γ : AccessStructure P} (hHom : IsKHomogeneous k Γ)
    (hrate : ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ)
    {a : Fin (k + 1) → P} (ha : Function.Injective a) {b₁ b₂ : P}
    (hb₁ : ∀ i : Fin (k + 1), a i ≠ b₁) (hb₂ : ∀ i : Fin (k + 1), a i ≠ b₂) (hb₁₂ : b₁ ≠ b₂)
    (hw : wCount (univ.image a) Γ = k + 1)
    (h0b : ∀ (idx : Fin (k - 3) → {r : Fin (k + 1) // 1 ≤ r.val}),
      Function.Injective idx →
      ({a ⟨0, by omega⟩, b₁, b₂} ∪ univ.image (fun t ↦ a (idx t).1)) ∈ Γ) :
    ∃ (idx : Fin (k - 1) → Fin (k + 1)),
      Function.Injective idx ∧
      (insert b₁ (univ.image (fun t ↦ a (idx t))) ∈ Γ ∨
        insert b₂ (univ.image (fun t ↦ a (idx t))) ∈ Γ) := by
  by_cases hk3 : k = 3
  · subst hk3
    have h0b3 : ({a 0, b₁, b₂} : Finset P) ∈ Γ := by
      let emptyIdx : Fin (3 - 3) → {r : Fin 4 // 1 ≤ r.val} := fun t ↦ t.elim0
      have h := h0b emptyIdx fun t ↦ t.elim0
      have hempty : (univ.image (fun t ↦ a (emptyIdx t).1) : Finset P) = ∅ := by
        simp [Finset.univ_eq_empty]
      simpa [hempty] using h
    have hrate3 : (2 : ℝ) / 3 < optimalInfoRate Γ := by norm_num at hrate; exact hrate
    obtain ⟨i, j, hij, hmem⟩ := lemma_4_3_k_eq_three hHom hrate3 ha hb₁ hb₂ hb₁₂ hw h0b3
    let idx : Fin (3 - 1) → Fin 4 := fun t ↦ if t = 0 then i else j
    have hidx_inj : Function.Injective idx := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact absurd (by simpa [idx] using hxy) hij
      · exact absurd (by simpa [idx] using hxy.symm) hij
      · rfl
    have himg : univ.image (fun t ↦ a (idx t)) = ({a i, a j} : Finset P) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, idx]
      constructor
      · rintro ⟨t, rfl⟩; fin_cases t <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    refine ⟨idx, hidx_inj, ?_⟩
    rw [himg]
    exact hmem.imp (fun h ↦ by rwa [insert_comm b₁ (a i), pair_comm b₁ (a j)])
      (fun h ↦ by rwa [insert_comm b₂ (a i), pair_comm b₂ (a j)])
  · have hk4 : 4 ≤ k := by omega
    by_contra hno
    push Not at hno
    have hno_set : ∀ S : Finset (Fin (k + 1)), S.card = k - 1 →
        insert b₁ (S.image a) ∉ Γ ∧ insert b₂ (S.image a) ∉ Γ := by
      intro S hSc
      let e : Fin (k - 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hSc)).symm
      let idx : Fin (k - 1) → Fin (k + 1) := fun t ↦ (e t).1
      have hidx_inj : Function.Injective idx := fun x y hxy ↦ e.injective (Subtype.ext hxy)
      have himg : univ.image (fun t ↦ a (idx t)) = S.image a := by
        ext x
        simp only [mem_image, mem_univ, true_and, idx]
        refine ⟨fun ⟨t, ht⟩ ↦ ⟨(e t).1, (e t).2, ht⟩, fun ⟨r, hrS, hrx⟩ ↦ ?_⟩
        exact ⟨e.symm ⟨r, hrS⟩, by simp [hrx]⟩
      have hres := hno idx hidx_inj
      rwa [himg] at hres
    have himg_k1 : (univ.image a).card = k + 1 := by rw [card_image_of_injective _ ha, card_fin]
    have hall_a : ∀ S : Finset (Fin (k + 1)), S.card = k → S.image a ∈ Γ := fun S hSc ↦
      (hHom.wCount_eq_succ_iff himg_k1).mp hw (S.image a) (image_subset_image (subset_univ _))
        (by rw [card_image_of_injective _ ha, hSc])
    have h0b_set : ∀ S : Finset (Fin (k + 1)), S.card = k - 3 → (∀ r ∈ S, 1 ≤ r.val) →
        ({a ⟨0, by omega⟩, b₁, b₂} ∪ S.image a) ∈ Γ := fun S hSc hSpos ↦
      forall_image_of_subtype_inj (Q := fun T ↦ ({a ⟨0, by omega⟩, b₁, b₂} ∪ T) ∈ Γ)
        a h0b hSc hSpos
    let AIdx : Finset (Fin (k + 1)) := idxRange (k + 1) 1 (k - 3)
    let A : Finset P := {b₁, b₂} ∪ AIdx.image a
    let B : Fin k → Finset P := fun i ↦
      if i.val ≤ k - 3 then {a ⟨0, by omega⟩} ∪ (idxRange (k + 1) (k - i.val) (k - 1)).image a
      else if i.val = k - 2 then
        {a ⟨0, by omega⟩, b₁} ∪ (idxRange (k + 1) 3 (k - 1)).image a
      else {a ⟨0, by omega⟩, b₁, a ⟨k, by omega⟩} ∪ (idxRange (k + 1) 3 (k - 1)).image a
    let X : Fin k → Finset P := fun i ↦
      if i.val ≤ k - 3 then {b₁, b₂} ∪ (idxRange (k + 1) 1 (k - 3 - i.val)).image a
      else if i.val = k - 2 then {b₂}
      else {a ⟨1, by omega⟩}
    have hA_card : A.card = k - 1 := by
      have hdisj1 : Disjoint ({b₁, b₂} : Finset P) (AIdx.image a) := by
        rw [disjoint_left]
        intro x hx hximg
        obtain ⟨r, _, rfl⟩ := mem_image.mp hximg
        simp only [mem_insert, mem_singleton] at hx
        exact hx.elim (hb₁ r) (hb₂ r)
      have hc : AIdx.card = k - 3 := by
        dsimp only [AIdx]
        rw [card_idxRange (n := k + 1) (lo := 1) (hi := k - 3) (by omega)]
        omega
      rw [card_union_of_disjoint hdisj1, card_pair hb₁₂, card_image_of_injective _ ha, hc]
      omega
    have hA_not : A ∉ Γ := hHom.card_lt_notMem (by omega)
    have hB0_ne : (B ⟨0, by omega⟩).Nonempty := by
      simp only [B, show (⟨0, by omega⟩ : Fin k).val ≤ k - 3 by dsimp; omega, ↓reduceIte]
      exact ⟨a ⟨0, by omega⟩, mem_union_left _ (mem_singleton_self _)⟩
    have hB_strict : StrictMono B := by
      intro i j hij
      have hij' : i.val < j.val := hij
      have hsub : B i ⊆ B j := by
        intro x hx
        by_cases hi : i.val ≤ k - 3 <;> by_cases hj : j.val ≤ k - 3
        · simp only [B, hi, ↓reduceIte] at hx
          simp only [B, hj, ↓reduceIte, mem_union, mem_image, mem_idxRange] at hx ⊢
          rcases hx with hx0 | ⟨r, ⟨hlo, hhi⟩, rfl⟩
          · exact Or.inl hx0
          · exact Or.inr ⟨r, ⟨by omega, hhi⟩, rfl⟩
        · have hj' : j.val = k - 2 ∨ j.val = k - 1 := by omega
          dsimp only [B] at hx
          rw [ite_eq_left hi] at hx
          simp only [mem_union, mem_singleton, mem_image, mem_idxRange] at hx
          rcases hj' with hj2 | hj1
          · dsimp only [B]
            rw [ite_eq_right hj, ite_eq_left hj2]
            simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
            rcases hx with rfl | ⟨r, ⟨hlo, hhi⟩, rfl⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨r, ⟨by omega, hhi⟩, rfl⟩
          · dsimp only [B]
            rw [ite_eq_right hj, ite_eq_right (by omega : j.val ≠ k - 2)]
            simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
            rcases hx with rfl | ⟨r, ⟨hlo, hhi⟩, rfl⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨r, ⟨by omega, hhi⟩, rfl⟩
        · omega
        · have hi2 : i.val = k - 2 := by omega
          have hj1 : j.val = k - 1 := by omega
          dsimp only [B] at hx
          rw [ite_eq_right hi, ite_eq_left hi2] at hx
          simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange] at hx
          dsimp only [B]
          rw [ite_eq_right hj, ite_eq_right (by omega : j.val ≠ k - 2)]
          simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
          rcases hx with (rfl | rfl) | ⟨r, hr, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr ⟨r, hr, rfl⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩
      by_cases hj : j.val ≤ k - 3
      · have hi : i.val ≤ k - 3 := by omega
        have hmem : a ⟨k - j.val, by omega⟩ ∈ B j := by
          simp only [B, hj, ↓reduceIte, mem_union, mem_image, mem_idxRange]
          exact Or.inr ⟨⟨k - j.val, by omega⟩, ⟨le_rfl, by dsimp; omega⟩, rfl⟩
        rw [← hEq] at hmem
        simp only [B, hi, ↓reduceIte, mem_union, mem_singleton, mem_image, mem_idxRange] at hmem
        rcases hmem with h0 | ⟨r, ⟨hlo, _⟩, hr⟩
        · have := congrArg Fin.val (ha h0); dsimp at this; omega
        · have := congrArg Fin.val (ha hr); dsimp at this; omega
      · by_cases hj2 : j.val = k - 2
        · have hmem : b₁ ∈ B j := by
            dsimp only [B]
            rw [ite_eq_right hj, ite_eq_left hj2]
            exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
          rw [← hEq] at hmem
          have hi : i.val ≤ k - 3 := by omega
          dsimp only [B] at hmem
          rw [ite_eq_left hi] at hmem
          simp only [mem_union, mem_singleton, mem_image] at hmem
          rcases hmem with h0 | ⟨r, _, hr⟩
          · exact hb₁ _ h0.symm
          · exact hb₁ r hr
        · have hi' : i.val ≤ k - 3 ∨ i.val = k - 2 := by omega
          have hmem : a ⟨k, by omega⟩ ∈ B j := by
            dsimp only [B]
            rw [ite_eq_right hj, ite_eq_right hj2]
            exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          rw [← hEq] at hmem
          rcases hi' with hi | hi2
          · dsimp only [B] at hmem
            rw [ite_eq_left hi] at hmem
            simp only [mem_union, mem_singleton, mem_image, mem_idxRange] at hmem
            rcases hmem with h0 | ⟨r, ⟨_, hhi⟩, hr⟩
            · have := congrArg Fin.val (ha h0); dsimp at this; omega
            · have := congrArg Fin.val (ha hr); dsimp at this; omega
          · dsimp only [B] at hmem
            rw [ite_eq_right (by omega : ¬ i.val ≤ k - 3), ite_eq_left hi2] at hmem
            simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange] at hmem
            rcases hmem with (h0 | h1) | ⟨r, ⟨_, hhi⟩, hr⟩
            · have := congrArg Fin.val (ha h0); dsimp at this; omega
            · exact hb₁ _ h1
            · have := congrArg Fin.val (ha hr); dsimp at this; omega
    have hBlast_sub : B ⟨k - 1, by omega⟩ ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro huniv
      have hmem : b₂ ∈ B ⟨k - 1, by omega⟩ := huniv ▸ mem_univ b₂
      dsimp only [B] at hmem
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hmem
      simp only [mem_union, mem_insert, mem_singleton, mem_image] at hmem
      rcases hmem with (h0 | h1 | hk') | ⟨r, _, hr⟩
      · exact hb₂ _ h0.symm
      · exact hb₁₂ h1.symm
      · exact hb₂ _ hk'.symm
      · exact hb₂ r hr
    have hBlast_not : B ⟨k - 1, by omega⟩ ∉ Γ := by
      let S : Finset (Fin (k + 1)) :=
        insert ⟨0, by omega⟩ (insert ⟨k, by omega⟩ (idxRange (k + 1) 3 (k - 1)))
      have hS_card : S.card = k - 1 := by
        rw [card_insert_of_notMem (by simp [mem_idxRange, Fin.ext_iff]; omega),
          card_insert_of_notMem (by simp [mem_idxRange]; omega),
          card_idxRange (n := k + 1) (lo := 3) (hi := k - 1) (by omega)]
        omega
      have hBeq : B ⟨k - 1, by omega⟩ = insert b₁ (S.image a) := by
        dsimp only [B, S]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          image_insert, image_insert]
        ext x
        simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ((h0 | h1 | hk') | himg)
          · exact Or.inr (Or.inl h0)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl hk'))
          · exact Or.inr (Or.inr (Or.inr himg))
        · rintro (h1 | h0 | hk' | himg)
          · exact Or.inl (Or.inr (Or.inl h1))
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr (Or.inr hk'))
          · exact Or.inr himg
      rw [hBeq]
      exact (hno_set S hS_card).1
    have hX_sub : ∀ i : Fin k, X i ⊆ A := by
      intro i x hx
      by_cases hi : i.val ≤ k - 3
      · simp only [X, hi, ↓reduceIte, mem_union, mem_insert, mem_singleton, mem_image,
          mem_idxRange] at hx
        simp only [A, AIdx, mem_union, mem_insert, mem_singleton, mem_image, mem_idxRange]
        rcases hx with h | ⟨r, ⟨hlo, hhi⟩, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, ⟨hlo, by omega⟩, rfl⟩
      · by_cases hi2 : i.val = k - 2
        · dsimp only [X] at hx
          rw [ite_eq_right hi, ite_eq_left hi2, mem_singleton] at hx
          subst hx; simp [A]
        · dsimp only [X] at hx
          rw [ite_eq_right hi, ite_eq_right hi2, mem_singleton] at hx
          subst hx
          simp only [A, AIdx, mem_union, mem_image, mem_idxRange]
          exact Or.inr ⟨⟨1, by omega⟩, ⟨le_rfl, by dsimp; omega⟩, rfl⟩
    have hcurr : ∀ i : Fin k, B i ∪ X i ∈ Γ := by
      intro i
      by_cases hi : i.val ≤ k - 3
      · let S : Finset (Fin (k + 1)) :=
          idxRange (k + 1) 1 (k - 3 - i.val) ∪ idxRange (k + 1) (k - i.val) (k - 1)
        have hSdisj : Disjoint (idxRange (k + 1) 1 (k - 3 - i.val))
            (idxRange (k + 1) (k - i.val) (k - 1)) := by
          rw [disjoint_left]; intro r hr1 hr2; rw [mem_idxRange] at hr1 hr2; omega
        have hS_card : S.card = k - 3 := by
          rw [card_union_of_disjoint hSdisj,
            card_idxRange (n := k + 1) (lo := 1) (hi := k - 3 - i.val) (by omega),
            card_idxRange (n := k + 1) (lo := k - i.val) (hi := k - 1) (by omega)]
          omega
        have hS_pos : ∀ r ∈ S, 1 ≤ r.val := by
          intro r hr
          rcases mem_union.mp hr with hr1 | hr2 <;> rw [mem_idxRange] at *
          · exact hr1.1
          · omega
        have hEq : B i ∪ X i = {a ⟨0, by omega⟩, b₁, b₂} ∪ S.image a := by
          dsimp only [B, X, S]
          rw [ite_eq_left hi, ite_eq_left hi, image_union]
          ext x
          simp only [mem_union, mem_insert, mem_singleton]
          constructor
          · rintro ((h0 | himg2) | ((hb1 | hb2) | himg1))
            · exact Or.inl (Or.inl h0)
            · exact Or.inr (Or.inr himg2)
            · exact Or.inl (Or.inr (Or.inl hb1))
            · exact Or.inl (Or.inr (Or.inr hb2))
            · exact Or.inr (Or.inl himg1)
          · rintro ((h0 | hb1 | hb2) | (himg1 | himg2))
            · exact Or.inl (Or.inl h0)
            · exact Or.inr (Or.inl (Or.inl hb1))
            · exact Or.inr (Or.inl (Or.inr hb2))
            · exact Or.inr (Or.inr himg1)
            · exact Or.inl (Or.inr himg2)
        rw [hEq]
        exact h0b_set S hS_card hS_pos
      · by_cases hi2 : i.val = k - 2
        · let S : Finset (Fin (k + 1)) := idxRange (k + 1) 3 (k - 1)
          have hS_card : S.card = k - 3 := by
            rw [card_idxRange (n := k + 1) (lo := 3) (hi := k - 1) (by omega)]
            omega
          have hS_pos : ∀ r ∈ S, 1 ≤ r.val := fun r hr ↦ by
            have := (mem_idxRange.mp hr).1; omega
          have hEq : B i ∪ X i = {a ⟨0, by omega⟩, b₁, b₂} ∪ S.image a := by
            dsimp only [B, X, S]
            rw [ite_eq_right hi, ite_eq_left hi2, ite_eq_right hi, ite_eq_left hi2]
            ext x
            simp only [mem_union, mem_insert, mem_singleton]
            constructor
            · rintro (((h0 | hb1) | himg) | hb2)
              · exact Or.inl (Or.inl h0)
              · exact Or.inl (Or.inr (Or.inl hb1))
              · exact Or.inr himg
              · exact Or.inl (Or.inr (Or.inr hb2))
            · rintro ((h0 | hb1 | hb2) | himg)
              · exact Or.inl (Or.inl (Or.inl h0))
              · exact Or.inl (Or.inl (Or.inr hb1))
              · exact Or.inr hb2
              · exact Or.inl (Or.inr himg)
          rw [hEq]
          exact h0b_set S hS_card hS_pos
        · let S : Finset (Fin (k + 1)) :=
            insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
              (insert ⟨k, by omega⟩ (idxRange (k + 1) 3 (k - 1))))
          have hS_card : S.card = k := by
            rw [card_insert_of_notMem (by simp [mem_idxRange, Fin.ext_iff]; omega),
              card_insert_of_notMem (by simp [mem_idxRange, Fin.ext_iff]; omega),
              card_insert_of_notMem (by simp [mem_idxRange]; omega),
              card_idxRange (n := k + 1) (lo := 3) (hi := k - 1) (by omega)]
            omega
          have hsub : S.image a ⊆ B i ∪ X i := by
            dsimp only [B, X, S]
            rw [ite_eq_right hi, ite_eq_right hi2, ite_eq_right hi, ite_eq_right hi2,
              image_insert, image_insert, image_insert]
            intro x hx
            simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
            rcases hx with h0 | h1 | hk' | himg
            · exact Or.inl (Or.inl (Or.inl h0))
            · exact Or.inr h1
            · exact Or.inl (Or.inl (Or.inr (Or.inr hk')))
            · exact Or.inl (Or.inr himg)
          exact Γ.mono hsub (hall_a S hS_card)
    have hprev : ∀ i : Fin k,
        if i.val = 0 then X i ∉ Γ else B ⟨i.val - 1, by omega⟩ ∪ X i ∉ Γ := by
      intro i
      split_ifs with h0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0]
        have hX0 : X ⟨0, by omega⟩ = A := by
          simp only [X, show (⟨0, by omega⟩ : Fin k).val ≤ k - 3 by dsimp; omega, ↓reduceIte,
            A, AIdx, Nat.sub_zero]
        rwa [hX0]
      · by_cases hi : i.val ≤ k - 3
        · apply hHom.card_lt_notMem
          have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ i.val := by
            simp only [B, show (⟨i.val - 1, by omega⟩ : Fin k).val ≤ k - 3 by dsimp; omega,
              ↓reduceIte]
            refine (card_union_le _ _).trans ?_
            rw [card_singleton, card_image_of_injective _ ha,
              card_idxRange (n := k + 1) (lo := k - (i.val - 1)) (hi := k - 1)
                (by omega)]
            omega
          have hX_le : (X i).card ≤ k - 1 - i.val := by
            simp only [X, hi, ↓reduceIte]
            refine (card_union_le _ _).trans ?_
            rw [card_pair hb₁₂, card_image_of_injective _ ha,
              card_idxRange (n := k + 1) (lo := 1) (hi := k - 3 - i.val) (by omega)]
            omega
          exact (card_union_le _ _).trans_lt (by omega)
        · by_cases hi2 : i.val = k - 2
          · apply hHom.card_lt_notMem
            have hB_le : (B ⟨i.val - 1, by omega⟩).card ≤ k - 2 := by
              simp only [B, show (⟨i.val - 1, by omega⟩ : Fin k).val ≤ k - 3 by dsimp; omega,
                ↓reduceIte]
              refine (card_union_le _ _).trans ?_
              rw [card_singleton, card_image_of_injective _ ha,
                card_idxRange (n := k + 1) (lo := k - (i.val - 1)) (hi := k - 1)
                  (by omega)]
              omega
            have hX_le : (X i).card = 1 := by
              dsimp only [X]
              rw [ite_eq_right hi, ite_eq_left hi2, card_singleton]
            exact (card_union_le _ _).trans_lt (by omega)
          · have him1 : (⟨i.val - 1, by omega⟩ : Fin k).val = k - 2 := by dsimp; omega
            let S : Finset (Fin (k + 1)) :=
              insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (idxRange (k + 1) 3 (k - 1)))
            have hS_card : S.card = k - 1 := by
              rw [card_insert_of_notMem (by simp [mem_idxRange, Fin.ext_iff]),
                card_insert_of_notMem (by simp [mem_idxRange]),
                card_idxRange (n := k + 1) (lo := 3) (hi := k - 1) (by omega)]
              omega
            have hEq : B ⟨i.val - 1, by omega⟩ ∪ X i = insert b₁ (S.image a) := by
              dsimp only [B, X, S]
              rw [ite_eq_right (by omega), ite_eq_left him1, ite_eq_right hi,
                ite_eq_right hi2, image_insert, image_insert]
              ext x
              simp only [mem_union, mem_insert, mem_singleton]
              constructor
              · rintro (((h0 | hb1) | himg) | h1)
                · exact Or.inr (Or.inl h0)
                · exact Or.inl hb1
                · exact Or.inr (Or.inr (Or.inr himg))
                · exact Or.inr (Or.inr (Or.inl h1))
              · rintro (hb1 | h0 | h1 | himg)
                · exact Or.inl (Or.inl (Or.inr hb1))
                · exact Or.inl (Or.inl (Or.inl h0))
                · exact Or.inr h1
                · exact Or.inl (Or.inr himg)
            rw [hEq]
            exact (hno_set S hS_card).1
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

end Lemmas41And43

section NonVacuity43

private lemma fin_threshold_forall_isEssential43 {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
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

private lemma fin_threshold_omegaSet43 {k n : ℕ} (hk1n : k + 1 ≤ n) :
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

-- Non-vacuity check for `lemma_4_1` at `k = 3` on `Fin 5`.
example :
    let Γ := AccessStructure.threshold (Fin 5) 3
    wCount (univ.image fun i : Fin 4 ↦ (⟨i.val, by omega⟩ : Fin 5)) Γ = 4 ∨
      insert (4 : Fin 5)
        ((univ.filter fun r : Fin 4 ↦ 2 ≤ r.val).image
          fun i ↦ (⟨i.val, by omega⟩ : Fin 5)) ∉ Γ := by
  let Γ := AccessStructure.threshold (Fin 5) 3
  have hHom : IsKHomogeneous 3 Γ := threshold_isKHomogeneous 3
  have hConn : ∀ p : Fin 5, Γ.IsEssential p :=
    fin_threshold_forall_isEssential43 (by decide) (by decide)
  have h3 : 3 ∉ omegaSet 4 Γ := by rw [fin_threshold_omegaSet43 (by decide)]; decide
  have hId : IsIdeal Γ := threshold_isIdeal (by decide) (Fin 5) (by decide)
  have hrate : ((3 : ℝ) - 1) / (3 : ℝ) < optimalInfoRate Γ := by
    rw [hId.optimalInfoRate_eq_one hConn]; norm_num
  let u : Fin 4 → Fin 5 := fun i ↦ ⟨i.val, by omega⟩
  have hu : Function.Injective u := fun i j hij ↦ by simpa [u, Fin.ext_iff] using hij
  refine lemma_4_1 (by decide) hHom h3 hrate hu (fun i ↦ by fin_cases i <;> decide)
    fun idx _ ↦ ?_
  rw [AccessStructure.mem_threshold]
  have hdisj : Disjoint ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} : Finset (Fin 5))
      (univ.image fun t ↦ u (idx t).1) := by
    rw [disjoint_left]
    intro x hx hximg
    obtain ⟨t, _, rfl⟩ := mem_image.mp hximg
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h0 | h1
    · have hval := congrArg Fin.val (hu h0)
      have hge := (idx t).2
      dsimp at hval
      omega
    · have hval := congrArg Fin.val (hu h1)
      have hge := (idx t).2
      dsimp at hval
      omega
  have hcard2 : (univ.image fun t ↦ u (idx t).1).card = 1 := by
    rw [card_image_of_injective _ (fun s t _ ↦ Fin.ext (by omega)),
      card_univ, Fintype.card_fin]
  have hcard1 : ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} : Finset (Fin 5)).card = 2 :=
    card_pair (fun h ↦ by have hval := congrArg Fin.val (hu h); dsimp at hval; omega)
  have htot := card_union_of_disjoint hdisj
  rw [hcard1, hcard2] at htot
  omega

-- Non-vacuity check for `lemma_4_3` at `k = 4` on `Fin 7`.
example :
    ∃ (idx : Fin 3 → Fin 5),
      Function.Injective idx ∧
      (insert (5 : Fin 7) (univ.image fun t ↦ (⟨(idx t).val, by omega⟩ : Fin 7)) ∈
          AccessStructure.threshold (Fin 7) 4 ∨
        insert (6 : Fin 7) (univ.image fun t ↦ (⟨(idx t).val, by omega⟩ : Fin 7)) ∈
          AccessStructure.threshold (Fin 7) 4) := by
  let Γ := AccessStructure.threshold (Fin 7) 4
  have hHom : IsKHomogeneous 4 Γ := threshold_isKHomogeneous 4
  have hConn : ∀ p : Fin 7, Γ.IsEssential p :=
    fin_threshold_forall_isEssential43 (by decide) (by decide)
  have hId : IsIdeal Γ := threshold_isIdeal (by decide) (Fin 7) (by decide)
  have hrate : ((4 : ℝ) - 1) / (4 : ℝ) < optimalInfoRate Γ := by
    rw [hId.optimalInfoRate_eq_one hConn]
    norm_num
  let a : Fin 5 → Fin 7 := fun i ↦ ⟨i.val, by omega⟩
  have ha : Function.Injective a := fun i j hij ↦ by simpa [a, Fin.ext_iff] using hij
  have hw : wCount (univ.image a) Γ = 5 := by
    refine (hHom.wCount_eq_succ_iff (by rw [card_image_of_injective _ ha, card_fin])).mpr ?_
    intro E _ hE4
    exact AccessStructure.mem_threshold.mpr (by omega)
  refine lemma_4_3 (by decide) hHom hrate ha (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide) hw fun idx hidx ↦ ?_
  rw [AccessStructure.mem_threshold]
  have hdisj : Disjoint ({a ⟨0, by omega⟩, (5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))
      (univ.image fun t ↦ a (idx t).1) := by
    rw [disjoint_left]
    intro x hx hximg
    obtain ⟨t, _, rfl⟩ := mem_image.mp hximg
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h0 | h5 | h6
    · have hval := congrArg Fin.val (ha h0)
      have hge := (idx t).2
      dsimp at hval
      omega
    · have hval := congrArg Fin.val h5
      have hlt := (idx t).1.isLt
      dsimp [a] at hval
      omega
    · have hval := congrArg Fin.val h6
      have hlt := (idx t).1.isLt
      dsimp [a] at hval
      omega
  have hcard1 : ({a ⟨0, by omega⟩, (5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7)).card = 3 := by
    rw [card_insert_of_notMem (by
      simp only [mem_insert, mem_singleton]
      rintro (h | h) <;> have hval := congrArg Fin.val h <;> dsimp [a] at hval <;> omega),
      card_pair (by decide)]
  have hcard2 : (univ.image fun t ↦ a (idx t).1).card = 1 := by
    rw [card_image_of_injective _ (fun s t h ↦ hidx (Subtype.ext (ha h))),
      card_univ, Fintype.card_fin]
  have htot := card_union_of_disjoint hdisj
  rw [hcard1, hcard2] at htot
  omega

end NonVacuity43

end Papers.arxiv_2309_07479
