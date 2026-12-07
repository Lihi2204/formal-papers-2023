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

public import Papers.arxiv_2311_01640.ElemSymRange

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Bracket-Sequence Construction and Fixed-Start Distinguished Forest Enumeration

Formalization of internal block-start offsets, the bracket-and-factor sequence
`(a_0, ..., a_{s-1})`, and the exact cardinality and signed-sum identities for $A$-distinguished
ordered chain forests with prescribed block-start positions from Section 2 of Danai Deligeorgaki,
Daniel McGinnis, and Andrés R. Vindas-Meléndez, *"Ehrhart Bounds for Panhandle and Paving Matroids
through Enumeration of Chain Forests"* (`arXiv:2311.01640v3`), proved under standard Lean axioms.

## Main declarations

- `internalBlockStarts`, `card_internalBlockStarts`, `internalBlockStarts_subset_Icc`,
  `gamma_eq_card_filter_internalBlockStarts`, `hasLeaderAtPos_iff_mem_internalBlockStarts`.
- `BracketEntry`, `bracketSeq`, `blockStartsOfFactors`, `aDistForestsWithStarts`.
- `card_aDistinguished_with_blockStarts`, `card_neg_factors_eq_sub_distinguishedBlockCount`,
  `sum_sign_aDistinguished_with_blockStarts`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- Lines 780–836 (Claim inside `\label{prop:i-interpretation}` and bracket-sequence construction):
  `internalBlockStarts`, `BracketEntry`, `bracketSeq`, `blockStartsOfFactors`,
  `aDistForestsWithStarts`, `card_aDistinguished_with_blockStarts`,
  `card_neg_factors_eq_sub_distinguishedBlockCount`, `sum_sign_aDistinguished_with_blockStarts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-! ### Internal block-start offsets and the bracket-and-factor sequence -/

/-- Set of internal cumulative block-length offsets `u_r = ∑_{j=1}^r |B_j|` (`1 ≤ r ≤ |F| - 1`)
of a block list `F`, so blocks start at 1-indexed positions `1` and `u + 1` (`u` in this set),
and internal blocks end at 1-indexed trailer positions `u`. -/
def internalBlockStarts (F : List (List ℕ)) : Finset ℕ :=
  (Finset.Icc 1 (F.length - 1)).image fun r ↦ ((F.take r).map List.length).sum

/-- Definitional unfolding of `internalBlockStarts`. -/
theorem internalBlockStarts_def (F : List (List ℕ)) :
    internalBlockStarts F =
      (Finset.Icc 1 (F.length - 1)).image fun r ↦ ((F.take r).map List.length).sum := by rfl

/-- Entry of the length-`s` bracket-and-integer sequence `(a_0, ..., a_{s-1})` associated to a
factor set `S`: either a left bracket starting a new block, or an integer factor `e_u ∈ S`. -/
inductive BracketEntry : Type
  | leftBracket : BracketEntry
  | factor (e : ℤ) : BracketEntry
  deriving DecidableEq, Repr

/-- The length-`s` sequence `(a_0, a_1, ..., a_{s-1})` associated to `(s, i, S)`: `a_0` is a left
bracket, and for `1 ≤ u ≤ s - 1`, `a_u` is `BracketEntry.factor ((s : ℤ) - i - u)` when
`(s : ℤ) - i - u ∈ S` and `BracketEntry.leftBracket` otherwise. -/
def bracketSeq (s i : ℕ) (S : Finset ℤ) : List BracketEntry :=
  (List.range s).map fun u : ℕ ↦
    if u = 0 then BracketEntry.leftBracket
    else if ((s : ℤ) - i - (u : ℤ)) ∈ S then BracketEntry.factor ((s : ℤ) - i - (u : ℤ))
    else BracketEntry.leftBracket

/-- Definitional unfolding of `bracketSeq`. -/
theorem bracketSeq_def (s i : ℕ) (S : Finset ℤ) :
    bracketSeq s i S =
      (List.range s).map fun u : ℕ ↦
        if u = 0 then BracketEntry.leftBracket
        else if ((s : ℤ) - i - (u : ℤ)) ∈ S then BracketEntry.factor ((s : ℤ) - i - (u : ℤ))
        else BracketEntry.leftBracket := by rfl

@[simp]
theorem length_bracketSeq (s i : ℕ) (S : Finset ℤ) :
    (bracketSeq s i S).length = s := by simp [bracketSeq_def]

/-- Internal block-start offsets `U = {u ∈ [1, s - 1] | (s : ℤ) - i - u ∉ S}` determined by a
factor set `S ⊆ [-i + 1, s - 1 - i]`. -/
def blockStartsOfFactors (s i : ℕ) (S : Finset ℤ) : Finset ℕ :=
  Finset.filter (fun u : ℕ ↦ ((s : ℤ) - i - (u : ℤ)) ∉ S) (Finset.Icc 1 (s - 1))

/-- Definitional unfolding of `blockStartsOfFactors`. -/
theorem blockStartsOfFactors_def (s i : ℕ) (S : Finset ℤ) :
    blockStartsOfFactors s i S =
      Finset.filter (fun u : ℕ ↦ ((s : ℤ) - i - (u : ℤ)) ∉ S) (Finset.Icc 1 (s - 1)) := by rfl

@[simp, grind =]
theorem mem_blockStartsOfFactors_iff {s i u : ℕ} {S : Finset ℤ} :
    u ∈ blockStartsOfFactors s i S ↔
      u ∈ Finset.Icc 1 (s - 1) ∧ ((s : ℤ) - i - (u : ℤ)) ∉ S := by
  rw [blockStartsOfFactors_def, Finset.mem_filter]

/-- For `1 ≤ u < s`, the `u`-th entry of `bracketSeq s i S` is a left bracket if and only if
`u ∈ blockStartsOfFactors s i S`. -/
theorem getElem_bracketSeq_eq_leftBracket_iff {s i u : ℕ} {S : Finset ℤ}
    (hu0 : 1 ≤ u) (hus : u < s) :
    (bracketSeq s i S)[u]'(by simpa using hus) = BracketEntry.leftBracket ↔
      u ∈ blockStartsOfFactors s i S := by
  have hne : u ≠ 0 := by omega
  have hget : (bracketSeq s i S)[u]'(by simpa using hus) =
      if ((s : ℤ) - i - (u : ℤ)) ∈ S then BracketEntry.factor ((s : ℤ) - i - (u : ℤ))
      else BracketEntry.leftBracket := by
    change ((List.range s).map (fun u : ℕ ↦
      if u = 0 then BracketEntry.leftBracket
      else if ((s : ℤ) - i - (u : ℤ)) ∈ S then BracketEntry.factor ((s : ℤ) - i - (u : ℤ))
      else BracketEntry.leftBracket))[u]'(by simpa using hus) = _
    rw [List.getElem_map, List.getElem_range]; simp [hne]
  rw [hget, mem_blockStartsOfFactors_iff, Finset.mem_Icc]
  split_ifs with hmem
  · simp [hmem]
  · exact ⟨fun _ ↦ ⟨⟨hu0, by omega⟩, hmem⟩, fun _ ↦ rfl⟩

/-- Finite set of `A`-distinguished ordered chain forests of `[s]` whose internal block-start
offsets equal `U`. -/
def aDistForestsWithStarts (s : ℕ) (A U : Finset ℕ) : Finset (List (List ℕ)) :=
  (allForests s).filter fun F ↦ IsADistinguished s F A ∧ internalBlockStarts F = U

/-- Definitional unfolding of `aDistForestsWithStarts`. -/
theorem aDistForestsWithStarts_def (s : ℕ) (A U : Finset ℕ) :
    aDistForestsWithStarts s A U =
      (allForests s).filter fun F ↦ IsADistinguished s F A ∧ internalBlockStarts F = U := by rfl

@[simp, grind =]
theorem mem_aDistForestsWithStarts_iff {s : ℕ} {A U : Finset ℕ} {F : List (List ℕ)} :
    F ∈ aDistForestsWithStarts s A U ↔
      IsADistinguished s F A ∧ internalBlockStarts F = U := by
  rw [aDistForestsWithStarts_def, Finset.mem_filter, mem_allForests_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((isADistinguished_iff s F A).mp h.1).1, h⟩⟩

/-! ### Prefix-sum laws, `gamma`, and `HasLeaderAtPos` -/

private lemma prefixLenSum_strictMono {F : List (List ℕ)} (hF : ∀ B ∈ F, B ≠ []) :
    ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ ≤ F.length →
      ((F.take r₁).map List.length).sum < ((F.take r₂).map List.length).sum := by
  induction F with
  | nil => intro _ _ _ h2; simp at h2; omega
  | cons B rest ih =>
    intro r₁ r₂ hr₁₂ hr₂
    have hB : 0 < B.length := List.length_pos_of_ne_nil (hF B List.mem_cons_self)
    cases r₂ with
    | zero => omega
    | succ r₂' =>
      simp only [List.length_cons] at hr₂
      cases r₁ with
      | zero => simp [List.take_succ_cons]; omega
      | succ r₁' =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        have := ih (fun C hC ↦ hF C (List.mem_cons_of_mem _ hC))
          (r₁ := r₁') (r₂ := r₂') (by omega) (by omega); omega

private lemma prefixLenSum_injOn {F : List (List ℕ)} (hF : ∀ B ∈ F, B ≠ []) :
    Set.InjOn (fun r ↦ ((F.take r).map List.length).sum) (Finset.Icc 1 (F.length - 1)) := by
  intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.coe_Icc, Set.mem_Icc] at hr₁ hr₂
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · exact absurd heq (ne_of_lt (prefixLenSum_strictMono hF h (by omega)))
  · rfl
  · exact absurd heq.symm (ne_of_lt (prefixLenSum_strictMono hF h (by omega)))

/-- Cardinality of `internalBlockStarts F` for nonempty blocks. -/
theorem card_internalBlockStarts {F : List (List ℕ)} (hF : ∀ B ∈ F, B ≠ []) :
    (internalBlockStarts F).card = F.length - 1 := by
  rw [internalBlockStarts_def, Finset.card_image_of_injOn (prefixLenSum_injOn hF), Nat.card_Icc]
  omega

/-- Internal block-start offsets of nonempty blocks lie in `[1, F.flatten.length - 1]`. -/
theorem internalBlockStarts_subset_Icc {F : List (List ℕ)} (hF : ∀ B ∈ F, B ≠ []) :
    internalBlockStarts F ⊆ Finset.Icc 1 (F.flatten.length - 1) := by
  intro u hu; rcases Finset.mem_image.mp (internalBlockStarts_def F ▸ hu) with ⟨r, hr, rfl⟩
  rw [Finset.mem_Icc] at hr ⊢
  have h0 : 0 < ((F.take r).map List.length).sum := by
    simpa using prefixLenSum_strictMono hF (r₁ := 0) (r₂ := r) (by omega) (by omega)
  have htop : ((F.take r).map List.length).sum < F.flatten.length := by
    simpa [List.take_length, ← List.length_flatten] using
      prefixLenSum_strictMono hF (r₁ := r) (r₂ := F.length) (by omega) le_rfl
  omega

@[simp] theorem internalBlockStarts_nil : internalBlockStarts [] = ∅ := by
  simp [internalBlockStarts_def]

@[simp] theorem internalBlockStarts_singleton (B : List ℕ) :
    internalBlockStarts [B] = ∅ := by simp [internalBlockStarts_def]

/-- Cons recurrence for `internalBlockStarts` when the tail is nonempty. -/
theorem internalBlockStarts_cons_of_ne_nil (B : List ℕ) {G : List (List ℕ)} (hG : G ≠ []) :
    internalBlockStarts (B :: G) =
      insert B.length ((internalBlockStarts G).image (B.length + ·)) := by
  have hGlen : 1 ≤ G.length := List.length_pos_of_ne_nil hG
  ext u; simp only [internalBlockStarts_def, List.length_cons, Nat.add_sub_cancel,
    Finset.mem_image, Finset.mem_Icc, Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; rcases r with _ | _ | r''
    · omega
    · exact Or.inl (by simp)
    · exact Or.inr ⟨((G.take (r'' + 1)).map List.length).sum,
        ⟨r'' + 1, ⟨by omega, by omega⟩, rfl⟩, by simp [List.take_succ_cons]⟩
  · rintro (rfl | ⟨_, ⟨r', ⟨hr1, hr2⟩, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨le_rfl, hGlen⟩, by simp⟩
    · exact ⟨r' + 1, ⟨by omega, by omega⟩, by simp [List.take_succ_cons]⟩

private lemma internalBlockStarts_append {F₁ F₂ : List (List ℕ)} (h₁ : F₁ ≠ []) (h₂ : F₂ ≠ []) :
    internalBlockStarts (F₁ ++ F₂) =
      internalBlockStarts F₁ ∪
        insert F₁.flatten.length ((internalBlockStarts F₂).image (F₁.flatten.length + ·)) := by
  induction F₁ with
  | nil => exact absurd rfl h₁
  | cons B rest ih =>
    cases rest with
    | nil => simpa using internalBlockStarts_cons_of_ne_nil B h₂
    | cons B' rest' =>
      have hrest : B' :: rest' ≠ [] := List.cons_ne_nil _ _
      rw [List.cons_append, internalBlockStarts_cons_of_ne_nil B (by simp), ih hrest,
        internalBlockStarts_cons_of_ne_nil B hrest]
      ext u; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, List.flatten_cons,
        List.length_append]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨w, hw | hw | ⟨z, hz, rfl⟩, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
        · subst hw; exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨z, hz, by omega⟩)
      · rintro ((rfl | ⟨w, hw, rfl⟩) | (rfl | ⟨z, hz, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr ⟨w, Or.inl hw, rfl⟩
        · exact Or.inr ⟨B'.length + rest'.flatten.length, Or.inr (Or.inl rfl), by omega⟩
        · exact Or.inr ⟨B'.length + rest'.flatten.length + z, Or.inr (Or.inr ⟨z, hz, rfl⟩),
            by omega⟩

private lemma internalBlockStarts_reverse {G : List (List ℕ)} :
    internalBlockStarts G.reverse = (internalBlockStarts G).image (G.flatten.length - ·) := by
  ext u; simp only [internalBlockStarts_def, List.length_reverse, Finset.mem_image, Finset.mem_Icc]
  have hsum_drop : ∀ r ≤ G.length, ((G.reverse.take r).map List.length).sum =
      G.flatten.length - ((G.take (G.length - r)).map List.length).sum := fun r _ ↦ by
    rw [List.take_reverse, List.map_reverse, List.sum_reverse]
    have htot : G.flatten.length = ((G.take (G.length - r)).map List.length).sum +
        ((G.drop (G.length - r)).map List.length).sum := by
      conv_lhs => rw [List.length_flatten, ← List.take_append_drop (G.length - r) G,
        List.map_append, List.sum_append]
    omega
  refine ⟨fun ⟨r, ⟨hr1, hr2⟩, heq⟩ ↦ ⟨((G.take (G.length - r)).map List.length).sum,
      ⟨G.length - r, ⟨by omega, by omega⟩, rfl⟩, heq ▸ (hsum_drop r (by omega)).symm⟩,
    fun ⟨_, ⟨r, ⟨hr1, hr2⟩, rfl⟩, heq⟩ ↦ ⟨G.length - r, ⟨by omega, by omega⟩,
      by rw [hsum_drop (G.length - r) (by omega), show G.length - (G.length - r) = r by omega];
         exact heq⟩⟩

/-- Expresses `gamma F l` in terms of internal block-start offsets strictly exceeding `l`. -/
theorem gamma_eq_card_filter_internalBlockStarts {F : List (List ℕ)}
    (hF : ∀ B ∈ F, B ≠ []) {l : ℕ} (hl : l < F.flatten.length) :
    gamma F l = ((internalBlockStarts F).filter (l < ·)).card + 1 := by
  have hFpos : 1 ≤ F.length := by cases F with | nil => simp at hl | cons _ _ => simp
  rw [gamma_eq_card_filter_Icc]
  have hIcc : Finset.Icc 1 F.length = insert F.length (Finset.Icc 1 (F.length - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : F.length ∉ Finset.Icc 1 (F.length - 1) := by rw [Finset.mem_Icc]; omega
  have hlast : l < ((F.take F.length).map List.length).sum := by
    simpa [List.take_length, ← List.length_flatten] using hl
  rw [hIcc, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hlast h),
    Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_of_mem_filter _ h)),
    internalBlockStarts_def, Finset.filter_image, Finset.card_image_of_injOn
      ((prefixLenSum_injOn hF).mono fun _ h ↦ Finset.mem_of_mem_filter _ h)]

/-- Characterizes `HasLeaderAtPos F k m l` via membership `l + 1 ∈ internalBlockStarts F`. -/
theorem hasLeaderAtPos_iff_mem_internalBlockStarts {F : List (List ℕ)} {k m l : ℕ}
    (hF : ∀ B ∈ F, B ≠ []) (hlen : F.length = k) (hgamma : gamma F l = m)
    (hm : 2 ≤ m) (hmk : m ≤ k) (hl : l < F.flatten.length) :
    HasLeaderAtPos F k m l ↔ l + 1 ∈ internalBlockStarts F := by
  rw [hasLeaderAtPos_iff, internalBlockStarts_def]
  refine ⟨fun ⟨_, _, hsum⟩ ↦ Finset.mem_image.mpr ⟨k - m + 1, Finset.mem_Icc.mpr ⟨by omega,
      by omega⟩, hsum⟩, fun hmem ↦ ⟨hm, hmk, ?_⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨r, hr, hrsum⟩; rw [Finset.mem_Icc] at hr
  have hcg := gamma_eq_card_filter_internalBlockStarts hF hl
  rw [hgamma, internalBlockStarts_def, Finset.filter_image, Finset.card_image_of_injOn
    ((prefixLenSum_injOn hF).mono fun _ h ↦ Finset.mem_of_mem_filter _ h)] at hcg
  have hfilt : (Finset.Icc 1 (F.length - 1)).filter
      (fun j ↦ l < ((F.take j).map List.length).sum) = Finset.Icc r (F.length - 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨by_contra fun _ ↦ by
        have := prefixLenSum_strictMono hF (r₁ := j) (r₂ := r) (by omega) (by omega); omega,
      hj.2⟩, fun ⟨hrj, hj2⟩ ↦ ⟨⟨by omega, hj2⟩, ?_⟩⟩
    rcases eq_or_lt_of_le hrj with rfl | hlt_rj
    · omega
    · have := prefixLenSum_strictMono hF hlt_rj (by omega); omega
  rw [hfilt, Nat.card_Icc] at hcg; simpa [show r = k - m + 1 by omega] using hrsum

/-! ### Constructive enumeration of zero-weight forests with strictly increasing leaders -/

private def nodupLists : ℕ → Finset ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | d + 1, Y => Y.biUnion fun y ↦ (nodupLists d (Y.erase y)).image (y :: ·)

private lemma mem_nodupLists_iff {d : ℕ} {Y : Finset ℕ} {l : List ℕ} :
    l ∈ nodupLists d Y ↔ l.length = d ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ Y := by
  induction d generalizing Y l with
  | zero =>
    simp only [nodupLists, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h], by simp [h]⟩, fun h ↦ h.1⟩
  | succ d ih =>
    simp only [nodupLists, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, tl, htl, rfl⟩; rcases ih.mp htl with ⟨hlen, hnd, hsub⟩
      refine ⟨by simp [hlen], List.nodup_cons.mpr
        ⟨fun hm ↦ (Finset.mem_erase.mp (hsub y hm)).1 rfl, hnd⟩, fun x hx ↦
        (List.mem_cons.mp hx).elim (· ▸ hy) fun h ↦ Finset.mem_of_mem_erase (hsub x h)⟩
    · rintro ⟨hlen, hnd, hsub⟩; cases l with
      | nil => simp at hlen
      | cons y tl =>
        rw [List.nodup_cons] at hnd
        exact ⟨y, hsub y List.mem_cons_self, tl, ih.mpr ⟨by simpa using hlen, hnd.2,
          fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun hxy ↦ hnd.1 (hxy ▸ hx), hsub x (List.mem_cons_of_mem _ hx)⟩⟩, rfl⟩

private lemma card_nodupLists (d : ℕ) (Y : Finset ℕ) :
    (nodupLists d Y).card = ∏ j ∈ Finset.range d, (Y.card - j) := by
  induction d generalizing Y with
  | zero => simp [nodupLists]
  | succ d ih =>
    rw [nodupLists, Finset.card_biUnion]
    · have hcongr : ∀ y ∈ Y, ((nodupLists d (Y.erase y)).image (y :: ·)).card =
          ∏ j ∈ Finset.range d, (Y.card - 1 - j) := fun y hy ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih,
          Finset.card_erase_of_mem hy]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, Finset.prod_range_succ',
        Nat.sub_zero, mul_comm]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by omega
    · intro y₁ _ y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private def IsNatForestOn (X : Finset ℕ) (G : List (List ℕ)) : Prop :=
  (∀ B ∈ G, B ≠ []) ∧ G.flatten.Nodup ∧ (∀ x, x ∈ G.flatten ↔ x ∈ X) ∧
    (∀ B ∈ G, blockWeight B = 0) ∧ (G.map leader).Pairwise (· < ·)

private lemma isNatForestOn_leader_head_eq_min {X : Finset ℕ} {B : List ℕ} {G' : List (List ℕ)}
    (hX : X.Nonempty) (hG : IsNatForestOn X (B :: G')) : leader B = X.min' hX := by
  rcases hG with ⟨hne, -, hcov, hwt, hinc⟩
  have hBne : B ≠ [] := hne B List.mem_cons_self
  refine le_antisymm (Finset.le_min' X hX _ fun x hx ↦ ?_) (Finset.min'_le X _ ((hcov _).mp
    (List.mem_flatten.mpr ⟨B, List.mem_cons_self, leader_mem hBne⟩)))
  rcases List.mem_append.mp ((hcov x).mpr hx) with hxB | hxG'
  · exact (blockWeight_eq_zero_iff_forall_le hBne).mp (hwt B List.mem_cons_self) x hxB
  · rcases List.mem_flatten.mp hxG' with ⟨C, hC, hxC⟩
    have hlt := (List.pairwise_cons.mp hinc).1 _ (List.mem_map_of_mem hC)
    have hle := (blockWeight_eq_zero_iff_forall_le
      (hne C (List.mem_cons_of_mem _ hC))).mp (hwt C (List.mem_cons_of_mem _ hC)) x hxC
    omega

private lemma isNatForestOn_length_flatten {X : Finset ℕ} {G : List (List ℕ)}
    (hG : IsNatForestOn X G) : G.flatten.length = X.card := by
  have hto : G.flatten.toFinset = X := by ext x; simp [hG.2.2.1]
  rw [← hto, List.toFinset_card_of_nodup hG.2.1]

private lemma card_sdiff_erase_toFinset {X : Finset ℕ} {m₀ : ℕ} {tl : List ℕ}
    (hm₀ : m₀ ∈ X) (hnd : tl.Nodup) (hsub : ∀ x ∈ tl, x ∈ X.erase m₀) :
    ((X.erase m₀) \ tl.toFinset).card = X.card - 1 - tl.length := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (fun x hx ↦ hsub x (List.mem_toFinset.mp hx)),
    Finset.card_erase_of_mem hm₀, List.toFinset_card_of_nodup hnd]

private lemma shiftStarts_props {n k : ℕ} {V : Finset ℕ} (hV : V.Nonempty)
    (hVsub : V ⊆ Finset.Icc 1 (n - 1)) (hVcard : V.card = k + 1) :
    let b := V.min' hV; let V' := (V.erase b).image (· - b)
    (1 ≤ b ∧ b < n) ∧ V'.card = k ∧ V' ⊆ Finset.Icc 1 (n - b - 1) ∧
      insert b (V'.image (b + ·)) = V := by
  let b := V.min' hV; let V' := (V.erase b).image (· - b)
  have hb_mem : b ∈ V := Finset.min'_mem V hV
  have hb_bounds : 1 ≤ b ∧ b ≤ n - 1 := Finset.mem_Icc.mp (hVsub hb_mem)
  have hinj : Set.InjOn (· - b) (V.erase b) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_erase] at hv₁ hv₂; dsimp only at heq
    have := Finset.min'_le V v₁ hv₁.2; have := Finset.min'_le V v₂ hv₂.2; omega
  refine ⟨⟨hb_bounds.1, by omega⟩,
    by rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hb_mem]; omega, ?_, ?_⟩
  · intro u' hu'; rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩; rw [Finset.mem_erase] at hv
    have hbv : b < v := lt_of_le_of_ne (Finset.min'_le V v hv.2) (Ne.symm hv.1)
    have hvmax : v ≤ n - 1 := (Finset.mem_Icc.mp (hVsub hv.2)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · ext u; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    refine ⟨?_, fun hu ↦ if hub : u = b then Or.inl hub
      else Or.inr ⟨u - b, ⟨u, ⟨hub, hu⟩, rfl⟩, Nat.add_sub_of_le (Finset.min'_le V u hu)⟩⟩
    rintro (rfl | ⟨_, ⟨v, ⟨_, hv⟩, rfl⟩, rfl⟩)
    · exact hb_mem
    · simpa [Nat.add_sub_of_le (Finset.min'_le V v hv)] using hv

private def genNatForests : ℕ → Finset ℕ → Finset ℕ → Finset (List (List ℕ))
  | 0, X, _ =>
      if hX : X.Nonempty then
        (nodupLists (X.card - 1) (X.erase (X.min' hX))).image fun tl ↦ [X.min' hX :: tl]
      else {[]}
  | k + 1, X, V =>
      if hX : X.Nonempty then
        if hV : V.Nonempty then
          let m₀ := X.min' hX; let b := V.min' hV
          (nodupLists (b - 1) (X.erase m₀)).biUnion fun tl ↦
            (genNatForests k ((X.erase m₀) \ tl.toFinset)
              ((V.erase b).image (· - b))).image fun G' ↦ (m₀ :: tl) :: G'
        else ∅
      else ∅

private lemma isNatForestOn_cons_iff {X : Finset ℕ} (hX : X.Nonempty)
    {a : ℕ} {tl : List ℕ} {G' : List (List ℕ)} :
    IsNatForestOn X ((a :: tl) :: G') ↔
      a = X.min' hX ∧ tl.Nodup ∧ (∀ x ∈ tl, x ∈ X.erase a) ∧
        IsNatForestOn ((X.erase a) \ tl.toFinset) G' := by
  let m₀ := X.min' hX; have hm₀ : m₀ ∈ X := Finset.min'_mem X hX
  constructor
  · intro hnat
    have ha : a = m₀ := by simpa using isNatForestOn_leader_head_eq_min hX hnat
    subst ha
    have hnd_all := List.nodup_append.mp (List.flatten_cons ▸ hnat.2.1)
    have hnd_B := List.nodup_cons.mp hnd_all.1
    refine ⟨rfl, hnd_B.2, fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxm ↦ hnd_B.1 (hxm ▸ hx),
        (hnat.2.2.1 x).mp (List.mem_append_left _ (List.mem_cons_of_mem _ hx))⟩,
      fun C hC ↦ hnat.1 C (List.mem_cons_of_mem _ hC), hnd_all.2.1, fun x ↦ ?_,
      fun C hC ↦ hnat.2.2.2.1 C (List.mem_cons_of_mem _ hC),
      (List.pairwise_cons.mp hnat.2.2.2.2).2⟩
    rw [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]
    refine ⟨fun hxG' ↦ ⟨⟨fun hxm ↦ hnd_all.2.2 m₀ List.mem_cons_self x hxG' hxm.symm,
        (hnat.2.2.1 x).mp (List.mem_append_right _ hxG')⟩,
        fun hxtl ↦ hnd_all.2.2 x (List.mem_cons_of_mem _ hxtl) x hxG' rfl⟩,
      fun ⟨⟨hxm, hxX⟩, hxtl⟩ ↦ (List.mem_append.mp ((hnat.2.2.1 x).mpr hxX)).elim
        (fun hxB ↦ (List.mem_cons.mp hxB).elim (fun h ↦ absurd h hxm) (fun h ↦ absurd h hxtl)) id⟩
  · rintro ⟨rfl, htl_nd, htl_sub, hG'⟩
    refine ⟨fun B hB ↦ (List.mem_cons.mp hB).elim (· ▸ List.cons_ne_nil _ _) (hG'.1 B), ?_, ?_,
      fun B hB ↦ (List.mem_cons.mp hB).elim (fun h ↦ h ▸ by
        rw [blockWeight_eq_zero_iff_forall_le (List.cons_ne_nil _ _), leader_cons]
        exact fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ le_rfl)
          fun h' ↦ Finset.min'_le X x (Finset.mem_of_mem_erase (htl_sub x h'))) (hG'.2.2.2.1 B),
      ?_⟩
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ (Finset.mem_erase.mp (htl_sub m₀ hm)).1 rfl, htl_nd⟩,
        hG'.2.1, fun x hx1 y hy2 hxy ↦ ?_⟩
      subst hxy; have hx' := (hG'.2.2.1 x).mp hy2
      rw [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset] at hx'
      exact (List.mem_cons.mp hx1).elim (fun h ↦ hx'.1.1 h) hx'.2
    · intro x; rw [List.flatten_cons, List.mem_append, List.mem_cons, hG'.2.2.1,
        Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]
      refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (· ▸ hm₀) fun h'' ↦ Finset.mem_of_mem_erase
          (htl_sub x h'')) (fun h' ↦ h'.1.2), fun hxX ↦ if hxm : x = m₀ then Or.inl (Or.inl hxm)
        else if hxtl : x ∈ tl then Or.inl (Or.inr hxtl) else Or.inr ⟨⟨hxm, hxX⟩, hxtl⟩⟩
    · rw [List.map_cons, List.pairwise_cons, leader_cons]
      refine ⟨fun l hl ↦ ?_, hG'.2.2.2.2⟩
      rcases List.mem_map.mp hl with ⟨C, hC, rfl⟩
      have hmemC := (hG'.2.2.1 _).mp (List.mem_flatten.mpr ⟨C, hC, leader_mem (hG'.1 C hC)⟩)
      rw [Finset.mem_sdiff, Finset.mem_erase] at hmemC
      exact lt_of_le_of_ne (Finset.min'_le X _ hmemC.1.2) (Ne.symm hmemC.1.1)

private lemma mem_genNatForests_iff {k : ℕ} {X V : Finset ℕ}
    (hVsub : V ⊆ Finset.Icc 1 (X.card - 1)) (hVcard : V.card = k) {G : List (List ℕ)} :
    G ∈ genNatForests k X V ↔ IsNatForestOn X G ∧ internalBlockStarts G = V := by
  induction k generalizing X V G with
  | zero =>
    rcases Finset.card_eq_zero.mp hVcard with rfl
    by_cases hX : X.Nonempty
    · simp only [genNatForests, hX, dite_true, Finset.mem_image, mem_nodupLists_iff]
      let m₀ := X.min' hX; have hm₀ : m₀ ∈ X := Finset.min'_mem X hX
      refine ⟨fun ⟨tl, ⟨hlen, hnd, hsub⟩, heq⟩ ↦ heq ▸ ?_, fun ⟨hnat, hstarts⟩ ↦ ?_⟩
      · have hsdiff : (X.erase m₀) \ tl.toFinset = ∅ := by
          rw [← Finset.card_eq_zero, card_sdiff_erase_toFinset hm₀ hnd hsub, hlen]; omega
        refine ⟨(isNatForestOn_cons_iff hX).mpr ⟨rfl, hnd, hsub, ?_⟩, by simp⟩
        rw [hsdiff]; exact ⟨by simp, by simp, by simp, by simp, by simp⟩
      · cases G with
        | nil => rcases hX with ⟨x, hx⟩; exact absurd ((hnat.2.2.1 x).mpr hx) (by simp)
        | cons B G' => cases G' with
          | cons B₂ rest =>
            have hmem : B.length ∈ internalBlockStarts (B :: B₂ :: rest) := by
              rw [internalBlockStarts_cons_of_ne_nil B (List.cons_ne_nil _ _)]
              exact Finset.mem_insert_self _ _
            exact absurd (hstarts ▸ hmem) (Finset.notMem_empty _)
          | nil => cases B with
            | nil => exact absurd rfl (hnat.1 [] List.mem_cons_self)
            | cons a tl =>
              rcases (isNatForestOn_cons_iff hX).mp hnat with ⟨rfl, hnd, hsub, _⟩
              have := isNatForestOn_length_flatten hnat; simp at this
              exact ⟨tl, ⟨by omega, hnd, hsub⟩, rfl⟩
    · rcases Finset.not_nonempty_iff_eq_empty.mp hX with rfl
      simp only [genNatForests, hX, dite_false, Finset.mem_singleton]
      refine ⟨fun h ↦ h ▸ ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, by simp⟩,
        fun ⟨hnat, _⟩ ↦ ?_⟩
      cases G with
      | nil => rfl
      | cons B _ =>
        exact absurd ((hnat.2.2.1 (leader B)).mp
          (List.mem_append_left _ (leader_mem (hnat.1 B List.mem_cons_self))))
          (Finset.notMem_empty _)
  | succ k ih =>
    have hV : V.Nonempty := Finset.card_pos.mp (by omega)
    rcases shiftStarts_props hV hVsub hVcard with ⟨⟨hb1, hb_lt⟩, hV'_card, hV'_sub, hV_recon⟩
    have hX : X.Nonempty := Finset.card_pos.mp (by omega)
    let m₀ := X.min' hX; let b := V.min' hV; let V' := (V.erase b).image (· - b)
    have hm₀ : m₀ ∈ X := Finset.min'_mem X hX
    simp only [genNatForests, hX, hV, dite_true, Finset.mem_biUnion, Finset.mem_image,
      mem_nodupLists_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨tl, ⟨htl_len, htl_nd, htl_sub⟩, G', hG'mem, rfl⟩
      have hX'_card : ((X.erase m₀) \ tl.toFinset).card = X.card - b := by
        rw [card_sdiff_erase_toFinset hm₀ htl_nd htl_sub, htl_len]; omega
      rcases (ih (hX'_card ▸ hV'_sub) hV'_card).mp hG'mem with ⟨hG'nat, hG'starts⟩
      have hG'_ne : G' ≠ [] := fun hnil ↦ by
        rcases Finset.card_pos.mp (by omega : 0 < ((X.erase m₀) \ tl.toFinset).card) with ⟨z, hz⟩
        exact absurd ((hG'nat.2.2.1 z).mpr hz) (by simp [hnil])
      exact ⟨(isNatForestOn_cons_iff hX).mpr ⟨rfl, htl_nd, htl_sub, hG'nat⟩, by
        rw [internalBlockStarts_cons_of_ne_nil (m₀ :: tl) hG'_ne, List.length_cons,
          show tl.length + 1 = b by omega, hG'starts, hV_recon]⟩
    · rintro ⟨hnat, hstarts⟩
      cases G with
      | nil => rcases hX with ⟨x, hx⟩; exact absurd ((hnat.2.2.1 x).mpr hx) (by simp)
      | cons B G' =>
        have hG'_ne : G' ≠ [] := fun hnil ↦ hV.ne_empty (by simpa [hnil] using hstarts.symm)
        cases B with
        | nil => exact absurd rfl (hnat.1 [] List.mem_cons_self)
        | cons a tl =>
          rcases (isNatForestOn_cons_iff hX).mp hnat with ⟨rfl, hnd_B, htl_sub, hG'nat⟩
          rw [internalBlockStarts_cons_of_ne_nil (m₀ :: tl) hG'_ne] at hstarts
          have hBlen_eq : (m₀ :: tl).length = b := le_antisymm
            (Finset.le_min' V hV _ fun v hv ↦ (Finset.mem_insert.mp (hstarts ▸ hv)).elim
              (fun heq ↦ heq.ge) fun himg ↦ by
                rcases Finset.mem_image.mp himg with ⟨_, _, rfl⟩; omega)
            (Finset.min'_le V _ (hstarts ▸ Finset.mem_insert_self _ _))
          have htl_len : tl.length = b - 1 := by rw [List.length_cons] at hBlen_eq; omega
          have hX'_card : ((X.erase m₀) \ tl.toFinset).card = X.card - b := by
            rw [card_sdiff_erase_toFinset hm₀ hnd_B htl_sub, htl_len]; omega
          have hG'starts : internalBlockStarts G' = V' := by
            rw [hBlen_eq] at hstarts; ext w
            simp only [V', ← hstarts, Finset.mem_image, Finset.mem_erase, Finset.mem_insert]
            refine ⟨fun hw ↦ ⟨b + w, ⟨by
                have := (Finset.mem_Icc.mp (internalBlockStarts_subset_Icc hG'nat.1 hw)).1; omega,
              Or.inr ⟨w, hw, rfl⟩⟩, by omega⟩, fun ⟨v, ⟨hvb, h⟩, heq⟩ ↦ h.elim
              (fun hv ↦ absurd hv hvb) fun ⟨w', hw', hv⟩ ↦ by subst hv; simpa [← heq] using hw'⟩
          exact ⟨tl, ⟨htl_len, hnd_B, htl_sub⟩, G',
            (ih (hX'_card ▸ hV'_sub) hV'_card).mpr ⟨hG'nat, hG'starts⟩, rfl⟩

private lemma card_genNatForests {k : ℕ} {X V : Finset ℕ}
    (hVsub : V ⊆ Finset.Icc 1 (X.card - 1)) (hVcard : V.card = k) :
    (genNatForests k X V).card = ∏ u ∈ Finset.Icc 1 (X.card - 1) \ V, (X.card - u) := by
  induction k generalizing X V with
  | zero =>
    rcases Finset.card_eq_zero.mp hVcard with rfl
    by_cases hX : X.Nonempty
    · simp only [genNatForests, hX, dite_true, Finset.sdiff_empty]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj (List.cons.inj h).1).2),
        card_nodupLists, Finset.card_erase_of_mem (Finset.min'_mem X hX)]
      exact Finset.prod_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun u hu ↦ ⟨u - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hu; omega),
          by rw [Finset.mem_Icc] at hu; omega⟩) (fun _ _ ↦ by omega)
    · rcases Finset.not_nonempty_iff_eq_empty.mp hX with rfl; simp [genNatForests]
  | succ k ih =>
    have hV : V.Nonempty := Finset.card_pos.mp (by omega)
    rcases shiftStarts_props hV hVsub hVcard with ⟨⟨hb1, hb_lt⟩, hV'_card, hV'_sub, -⟩
    have hX : X.Nonempty := Finset.card_pos.mp (by omega)
    let m₀ := X.min' hX; let b := V.min' hV; let V' := (V.erase b).image (· - b)
    have hm₀ : m₀ ∈ X := Finset.min'_mem X hX; have hb_mem : b ∈ V := Finset.min'_mem V hV
    simp only [genNatForests, hX, hV, dite_true]
    rw [Finset.card_biUnion]
    · have hinner : ∀ tl ∈ nodupLists (b - 1) (X.erase m₀),
          ((genNatForests k ((X.erase m₀) \ tl.toFinset) V').image
            fun G' ↦ (m₀ :: tl) :: G').card =
            ∏ u' ∈ Finset.Icc 1 (X.card - b - 1) \ V', (X.card - b - u') := by
        intro tl htl; rcases mem_nodupLists_iff.mp htl with ⟨htl_len, htl_nd, htl_sub⟩
        have hX'_card : ((X.erase m₀) \ tl.toFinset).card = X.card - b := by
          rw [card_sdiff_erase_toFinset hm₀ htl_nd htl_sub, htl_len]; omega
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
          ih (hX'_card ▸ hV'_sub) hV'_card, hX'_card]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
        card_nodupLists, Finset.card_erase_of_mem hm₀]
      have hprod1 : (∏ j ∈ Finset.range (b - 1), (X.card - 1 - j)) =
          ∏ u ∈ Finset.Icc 1 (b - 1), (X.card - u) :=
        Finset.prod_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun u hu ↦ ⟨u - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hu; omega),
            by rw [Finset.mem_Icc] at hu; omega⟩) (fun _ _ ↦ by omega)
      have hprod2 : (∏ u' ∈ Finset.Icc 1 (X.card - b - 1) \ V', (X.card - b - u')) =
          ∏ u ∈ Finset.Icc (b + 1) (X.card - 1) \ V, (X.card - u) :=
        Finset.prod_bij (fun u' _ ↦ b + u')
          (fun u' hu' ↦ by
            rw [Finset.mem_sdiff, Finset.mem_Icc] at hu' ⊢
            exact ⟨⟨by omega, by omega⟩, fun hmem ↦ hu'.2
              (Finset.mem_image.mpr ⟨b + u', Finset.mem_erase.mpr ⟨by omega, hmem⟩, by omega⟩)⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun u hu ↦ by
            rw [Finset.mem_sdiff, Finset.mem_Icc] at hu
            refine ⟨u - b, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              fun hu' ↦ ?_⟩, by omega⟩
            rcases Finset.mem_image.mp hu' with ⟨v, hv, hveq⟩
            rw [Finset.mem_erase] at hv; have := Finset.min'_le V v hv.2
            exact hu.2 ((show v = u by omega) ▸ hv.2))
          (fun _ _ ↦ by omega)
      rw [hprod1, hprod2, ← Finset.prod_union]
      · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc]
        refine ⟨fun h ↦ h.elim (fun hu1 ↦ ⟨⟨hu1.1, by omega⟩, fun huV ↦ by
            have := Finset.min'_le V u huV; omega⟩) (fun ⟨hu2, hn⟩ ↦ ⟨⟨by omega, hu2.2⟩, hn⟩),
          fun ⟨⟨hu1, hu2⟩, hunot⟩ ↦ ?_⟩
        rcases lt_trichotomy u b with hlt | rfl | hgt
        · exact Or.inl ⟨hu1, by omega⟩
        · exact absurd hb_mem hunot
        · exact Or.inr ⟨⟨by omega, hu2⟩, hunot⟩
      · rw [Finset.disjoint_left]; intro u hu1 hu2
        rw [Finset.mem_Icc] at hu1; rw [Finset.mem_sdiff, Finset.mem_Icc] at hu2; omega
    · intro tl₁ _ tl₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro G hG₁ hG₂
      rcases Finset.mem_image.mp hG₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hG₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj (List.cons.inj heq).1).2.symm

/-! ### Decomposition and fixed-start enumeration of `A`-distinguished forests -/

private lemma reverse_flatten_nodup {G : List (List ℕ)} :
    G.reverse.flatten.Nodup ↔ G.flatten.Nodup := by
  induction G with
  | nil => simp
  | cons B rest ih =>
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.nodup_append, ih, List.mem_flatten, List.mem_reverse]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun a ha b hb hab ↦ h3 b hb a ha hab.symm⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun a ha b hb hab ↦ h3 b hb a ha hab.symm⟩⟩

private lemma perm_range'_iff {s : ℕ} {L : List ℕ} :
    L.Perm (List.range' 1 s) ↔ L.Nodup ∧ ∀ x, x ∈ L ↔ x ∈ Finset.Icc 1 s :=
  ⟨fun h ↦ ⟨h.nodup_iff.mpr List.nodup_range',
      fun x ↦ by rw [h.mem_iff, List.mem_range'_1, Finset.mem_Icc]; omega⟩,
   fun ⟨hnd, hm⟩ ↦ (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr
      fun x ↦ by rw [hm, List.mem_range'_1, Finset.mem_Icc]; omega⟩

private lemma isADistinguished_iff_split_nat {s : ℕ} {F : List (List ℕ)} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 s) :
    IsADistinguished s F A ↔
      IsNatForestOn (Finset.Icc 1 s \ A) (nonDistPart F A) ∧
        IsNatForestOn A (distPart F A).reverse ∧ F = nonDistPart F A ++ distPart F A := by
  rw [isADistinguished_iff, isOrderedChainForest_iff, perm_range'_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hne, hnd, hcov⟩, -, hsplit, hwt, hinc, hdec⟩
    have hnd_both := List.nodup_append.mp (List.flatten_append ▸ (hsplit ▸ hnd))
    have hmem_nd : ∀ x ∈ (nonDistPart F A).flatten, x ∉ A := fun x hx ↦ by
      rcases List.mem_flatten.mp hx with ⟨B, hB, hxB⟩
      exact (decide_eq_true_eq.mp (List.mem_filter.mp (nonDistPart_def F A ▸ hB)).2) x hxB
    have hmem_d : ∀ x ∈ (distPart F A).flatten, x ∈ A := fun x hx ↦ by
      rcases List.mem_flatten.mp hx with ⟨C, hC, hxC⟩
      exact (decide_eq_true_eq.mp (List.mem_filter.mp (distPart_def F A ▸ hC)).2) x hxC
    have hmem_split : ∀ x, x ∈ F.flatten ↔
        x ∈ (nonDistPart F A).flatten ∨ x ∈ (distPart F A).flatten := fun x ↦ by
      conv_lhs => rw [hsplit, List.flatten_append, List.mem_append]
    refine ⟨⟨fun B hB ↦ hne B (hsplit ▸ List.mem_append_left _ hB), hnd_both.1, fun x ↦ ?_,
        fun B hB ↦ hwt B (hsplit ▸ List.mem_append_left _ hB), hinc⟩,
      ⟨fun C hC ↦ hne C (hsplit ▸ List.mem_append_right _ (List.mem_reverse.mp hC)),
        reverse_flatten_nodup.mpr hnd_both.2.1, fun x ↦ ?_,
        fun C hC ↦ hwt C (hsplit ▸ List.mem_append_right _ (List.mem_reverse.mp hC)),
        by rw [List.map_reverse, List.pairwise_reverse]; exact hdec⟩, hsplit⟩
    · rw [Finset.mem_sdiff]
      exact ⟨fun hx ↦ ⟨(hcov x).mp ((hmem_split x).mpr (Or.inl hx)), hmem_nd x hx⟩,
        fun ⟨hxI, hxA⟩ ↦ ((hmem_split x).mp ((hcov x).mpr hxI)).elim id
          fun hx2 ↦ absurd (hmem_d x hx2) hxA⟩
    · simp only [List.mem_flatten, List.mem_reverse]
      exact ⟨fun hx ↦ hmem_d x (List.mem_flatten.mpr hx), fun hxA ↦
        ((hmem_split x).mp ((hcov x).mpr (hA hxA))).elim (fun hx1 ↦ absurd hxA (hmem_nd x hx1))
          List.mem_flatten.mp⟩
  · rintro ⟨h1, h2, hsplit⟩
    have hF2_cov : ∀ x, x ∈ (distPart F A).flatten ↔ x ∈ A := fun x ↦ by
      simpa [List.mem_flatten] using h2.2.2.1 x
    refine ⟨⟨fun B hB ↦ (List.mem_append.mp (hsplit ▸ hB)).elim (h1.1 B)
        fun h ↦ h2.1 B (List.mem_reverse.mpr h), ?_, fun x ↦ ?_⟩, hA, hsplit,
      fun B hB ↦ (List.mem_append.mp (hsplit ▸ hB)).elim (h1.2.2.2.1 B)
        fun h ↦ h2.2.2.2.1 B (List.mem_reverse.mpr h), h1.2.2.2.2,
      by have := h2.2.2.2.2; rwa [List.map_reverse, List.pairwise_reverse] at this⟩
    · rw [hsplit, List.flatten_append, List.nodup_append]
      exact ⟨h1.2.1, reverse_flatten_nodup.mp h2.2.1, fun a ha b hb hab ↦
        (Finset.mem_sdiff.mp ((h1.2.2.1 a).mp ha)).2 ((hF2_cov a).mp (hab ▸ hb))⟩
    · rw [hsplit, List.flatten_append, List.mem_append, h1.2.2.1, hF2_cov, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left fun hxA ↦ hA hxA,
        fun hxI ↦ if hxA : x ∈ A then Or.inr hxA else Or.inl ⟨hxI, hxA⟩⟩

private lemma nonDistPart_distPart_of_nat {A : Finset ℕ} {s : ℕ} {F₁ G₂ : List (List ℕ)}
    (h1 : IsNatForestOn (Finset.Icc 1 s \ A) F₁) (h2 : IsNatForestOn A G₂) :
    nonDistPart (F₁ ++ G₂.reverse) A = F₁ ∧ distPart (F₁ ++ G₂.reverse) A = G₂.reverse := by
  have hF₁_disj : ∀ B ∈ F₁, ∀ x ∈ B, x ∉ A := fun B hB x hxB ↦
    (Finset.mem_sdiff.mp ((h1.2.2.1 x).mp (List.mem_flatten.mpr ⟨B, hB, hxB⟩))).2
  have hG₂_sub : ∀ C ∈ G₂.reverse, ∀ x ∈ C, x ∈ A := fun C hC x hxC ↦
    (h2.2.2.1 x).mp (List.mem_flatten.mpr ⟨C, List.mem_reverse.mp hC, hxC⟩)
  refine ⟨?_, ?_⟩
  · rw [nonDistPart_def, List.filter_append,
      List.filter_eq_self.mpr (fun B hB ↦ decide_eq_true_eq.mpr (hF₁_disj B hB)),
      List.filter_eq_nil_iff.mpr (fun C hC ↦ ?_), List.append_nil]
    cases hCnil : C with
    | nil => exact absurd hCnil (h2.1 C (List.mem_reverse.mp hC))
    | cons c cs =>
      simp only [decide_eq_true_eq, not_forall]
      exact ⟨c, List.mem_cons_self,
        not_not.mpr (hG₂_sub (c :: cs) (hCnil ▸ hC) c List.mem_cons_self)⟩
  · rw [distPart_def, List.filter_append, List.filter_eq_nil_iff.mpr (fun B hB ↦ ?_),
      List.filter_eq_self.mpr (fun C hC ↦ decide_eq_true_eq.mpr (hG₂_sub C hC)), List.nil_append]
    cases hBnil : B with
    | nil => exact absurd hBnil (h1.1 B hB)
    | cons b bs =>
      simp only [decide_eq_true_eq, not_forall]
      exact ⟨b, List.mem_cons_self, hF₁_disj (b :: bs) (hBnil ▸ hB) b List.mem_cons_self⟩

private lemma internalBlockStarts_split_iff {s i : ℕ} {F₁ G₂ : List (List ℕ)} {U : Finset ℕ}
    (hi_le : i ≤ s) (hUsub : U ⊆ Finset.Icc 1 (s - 1))
    (hsi : 1 ≤ i → i < s → s - i ∈ U)
    (h1_hne : ∀ B ∈ F₁, B ≠ []) (h1_len : F₁.flatten.length = s - i)
    (h2_hne : ∀ C ∈ G₂, C ≠ []) (h2_len : G₂.flatten.length = i) :
    internalBlockStarts (F₁ ++ G₂.reverse) = U ↔
      internalBlockStarts F₁ = U.filter (· < s - i) ∧
        internalBlockStarts G₂ = (U.filter (s - i < ·)).image (s - ·) := by
  have h1_sub : internalBlockStarts F₁ ⊆ Finset.Icc 1 (s - i - 1) := by
    simpa [h1_len] using internalBlockStarts_subset_Icc h1_hne
  have h2_sub : internalBlockStarts G₂ ⊆ Finset.Icc 1 (i - 1) := by
    simpa [h2_len] using internalBlockStarts_subset_Icc h2_hne
  rcases eq_zero_or_pos i with rfl | hi_pos
  · have hG₂nil : G₂ = [] := by
      cases G₂ with | nil => rfl | cons C _ =>
        have := List.length_pos_of_ne_nil (h2_hne C List.mem_cons_self)
        simp only [List.flatten_cons, List.length_append] at h2_len; omega
    subst hG₂nil
    have hUf1 : U.filter (· < s) = U := Finset.filter_eq_self.mpr fun u hu ↦ by
      have := Finset.mem_Icc.mp (hUsub hu); omega
    have hUf2 : U.filter (s < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun u hu ↦ by
      have := Finset.mem_Icc.mp (hUsub hu); omega
    simp [hUf1, hUf2]
  · rcases eq_or_lt_of_le hi_le with rfl | hi_lt
    · have hF₁nil : F₁ = [] := by
        cases F₁ with | nil => rfl | cons B _ =>
          have := List.length_pos_of_ne_nil (h1_hne B List.mem_cons_self)
          simp only [List.flatten_cons, List.length_append] at h1_len; omega
      subst hF₁nil
      have hUf1 : U.filter (· < 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ↦ Nat.not_lt_zero _
      have hUf2 : U.filter (0 < ·) = U := Finset.filter_eq_self.mpr fun u hu ↦ by
        have := Finset.mem_Icc.mp (hUsub hu); omega
      simp only [Nat.sub_self, List.nil_append, internalBlockStarts_nil, hUf1, hUf2, true_and,
        internalBlockStarts_reverse, h2_len]
      refine ⟨fun h ↦ by
        rw [← h]; ext w; simp only [Finset.mem_image]
        exact ⟨fun hw ↦ ⟨i - w, ⟨w, hw, rfl⟩, by have := Finset.mem_Icc.mp (h2_sub hw); omega⟩,
          fun ⟨_, ⟨w', hw', rfl⟩, heq⟩ ↦ by
            have := Finset.mem_Icc.mp (h2_sub hw'); simpa [show w = w' by omega] using hw'⟩,
        fun h ↦ by
          rw [h]; ext u; simp only [Finset.mem_image]
          exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, heq⟩ ↦ by
              have := Finset.mem_Icc.mp (hUsub hv); simpa [show u = v by omega] using hv,
            fun hu ↦ ⟨i - u, ⟨u, hu, rfl⟩, by have := Finset.mem_Icc.mp (hUsub hu); omega⟩⟩⟩
    · have h1_ne : F₁ ≠ [] := fun hnil ↦ by simp [hnil] at h1_len; omega
      have h2_ne : G₂.reverse ≠ [] := fun hnil ↦ by
        rw [List.reverse_eq_nil_iff] at hnil; simp [hnil] at h2_len; omega
      have happ : internalBlockStarts (F₁ ++ G₂.reverse) =
          internalBlockStarts F₁ ∪ insert (s - i) ((internalBlockStarts G₂).image (s - ·)) := by
        rw [internalBlockStarts_append h1_ne h2_ne, h1_len,
          internalBlockStarts_reverse (G := G₂), h2_len, Finset.image_image]
        congr 2; refine Finset.image_congr fun w hw ↦ ?_
        have := Finset.mem_Icc.mp (h2_sub (Finset.mem_coe.mp hw))
        dsimp only [Function.comp_def]; omega
      rw [happ]; refine ⟨?_, ?_⟩
      · rintro rfl; refine ⟨?_, ?_⟩
        · ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_image]
          refine ⟨fun hu ↦ ⟨Or.inl hu, by have := Finset.mem_Icc.mp (h1_sub hu); omega⟩, ?_⟩
          rintro ⟨hu | rfl | ⟨w, hw, rfl⟩, hlt⟩
          · exact hu
          · omega
          · have := Finset.mem_Icc.mp (h2_sub hw); omega
        · ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union,
            Finset.mem_insert]
          refine ⟨fun hw ↦ ⟨s - w, ⟨Or.inr (Or.inr ⟨w, hw, rfl⟩), by
              have := Finset.mem_Icc.mp (h2_sub hw); omega⟩, by
              have := Finset.mem_Icc.mp (h2_sub hw); omega⟩, ?_⟩
          rintro ⟨_, ⟨hu | rfl | ⟨w', hw', rfl⟩, hgt⟩, rfl⟩
          · have := Finset.mem_Icc.mp (h1_sub hu); omega
          · omega
          · have := Finset.mem_Icc.mp (h2_sub hw')
            simpa [show s - (s - w') = w' by omega] using hw'
      · rintro ⟨hst1, hst2⟩; rw [hst1, hst2, Finset.image_image]; ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
          Function.comp_def]
        refine ⟨?_, fun hu ↦ ?_⟩
        · rintro (⟨hu, -⟩ | rfl | ⟨v, ⟨hv, -⟩, rfl⟩)
          · exact hu
          · exact hsi hi_pos hi_lt
          · have := Finset.mem_Icc.mp (hUsub hv)
            simpa [show s - (s - v) = v by omega] using hv
        · rcases lt_trichotomy u (s - i) with hlt | rfl | hgt
          · exact Or.inl ⟨hu, hlt⟩
          · exact Or.inr (Or.inl rfl)
          · have := Finset.mem_Icc.mp (hUsub hu)
            exact Or.inr (Or.inr ⟨u, ⟨hu, hgt⟩, by omega⟩)

private lemma filter_split_zero {S : Finset ℤ} (h0 : (0 : ℤ) ∉ S) :
    S = S.filter (0 < ·) ∪ S.filter (· < 0) ∧ Disjoint (S.filter (0 < ·)) (S.filter (· < 0)) := by
  refine ⟨Finset.ext fun x ↦ ?_, Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; omega⟩
  simp only [Finset.mem_union, Finset.mem_filter]
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact Or.inr ⟨hx, hlt⟩
  · exact absurd hx h0
  · exact Or.inl ⟨hx, hgt⟩

/-- Exact cardinality of `A`-distinguished ordered chain forests of `[s]` with internal
block-start offsets `blockStartsOfFactors s i S`: for `A ∈ (Finset.Icc 1 s).powersetCard i` and
`S ⊆ Finset.Icc (-i + 1) (s - 1 - i)`, the number of such forests equals `∏ x ∈ S, x.natAbs`. -/
theorem card_aDistinguished_with_blockStarts {s i : ℕ} {A : Finset ℕ} {S : Finset ℤ}
    (hs : 1 ≤ s) (hA : A ∈ (Finset.Icc 1 s).powersetCard i)
    (hS : S ⊆ Finset.Icc (-(i : ℤ) + 1) ((s : ℤ) - 1 - i)) :
    (aDistForestsWithStarts s A (blockStartsOfFactors s i S)).card = ∏ x ∈ S, x.natAbs := by
  rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
  have hIcard : (Finset.Icc 1 s).card = s := by rw [Nat.card_Icc]; omega
  have hi_le : i ≤ s := by linarith [Finset.card_le_card hAsub]
  have hcompl_card : (Finset.Icc 1 s \ A).card = s - i := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hIcard, hAcard]
  let U := blockStartsOfFactors s i S
  have hUsub : U ⊆ Finset.Icc 1 (s - 1) := Finset.filter_subset _ _
  by_cases h0 : (0 : ℤ) ∈ S
  · have hi_bounds : 1 ≤ i ∧ i < s := by have := Finset.mem_Icc.mp (hS h0); omega
    have hempty : aDistForestsWithStarts s A U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
      rcases mem_aDistForestsWithStarts_iff.mp hF with ⟨had, hst⟩
      rcases (isADistinguished_iff_split_nat hAsub).mp had with ⟨h1, h2, hsplit⟩
      have h1_len : (nonDistPart F A).flatten.length = s - i := by
        rw [isNatForestOn_length_flatten h1, hcompl_card]
      have h2_len : (distPart F A).flatten.length = i := by
        simpa [List.length_flatten] using (isNatForestOn_length_flatten h2).trans hAcard
      have h1_ne : nonDistPart F A ≠ [] := fun hnil ↦ by simp [hnil] at h1_len; omega
      have h2_ne : distPart F A ≠ [] := fun hnil ↦ by simp [hnil] at h2_len; omega
      have hmem_si : s - i ∈ U := by
        rw [← hst]; conv_lhs => rw [hsplit]
        rw [internalBlockStarts_append h1_ne h2_ne, h1_len]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hcast : (s : ℤ) - i - ((s - i : ℕ) : ℤ) = 0 := by omega
      exact (mem_blockStartsOfFactors_iff.mp hmem_si).2 (hcast ▸ h0)
    rw [hempty, Finset.card_empty, eq_comm]; exact Finset.prod_eq_zero h0 (by simp)
  · have hsi : 1 ≤ i → i < s → s - i ∈ U := fun _ _ ↦ by
      have hcast : (s : ℤ) - i - ((s - i : ℕ) : ℤ) = 0 := by omega
      exact mem_blockStartsOfFactors_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcast ▸ h0⟩
    let U₁ := U.filter (· < s - i); let U₂' := (U.filter (s - i < ·)).image (s - ·)
    have hU₁sub : U₁ ⊆ Finset.Icc 1 ((Finset.Icc 1 s \ A).card - 1) := by
      rw [hcompl_card]; intro u hu; rcases Finset.mem_filter.mp hu with ⟨huU, hult⟩
      have := Finset.mem_Icc.mp (hUsub huU); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hU₂'sub : U₂' ⊆ Finset.Icc 1 (A.card - 1) := by
      rw [hAcard]; intro u' hu'; rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨huU, hugt⟩
      have := Finset.mem_Icc.mp (hUsub huU); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let P := genNatForests U₁.card (Finset.Icc 1 s \ A) U₁ ×ˢ genNatForests U₂'.card A U₂'
    have hbij_prod : aDistForestsWithStarts s A U = P.image (fun p ↦ p.1 ++ p.2.reverse) := by
      ext F; rw [mem_aDistForestsWithStarts_iff, Finset.mem_image]; refine ⟨?_, ?_⟩
      · rintro ⟨had, hst⟩
        rcases (isADistinguished_iff_split_nat hAsub).mp had with ⟨h1, h2, hsplit⟩
        have h1_len : (nonDistPart F A).flatten.length = s - i := by
          rw [isNatForestOn_length_flatten h1, hcompl_card]
        have h2_len : (distPart F A).reverse.flatten.length = i := by
          rw [isNatForestOn_length_flatten h2, hAcard]
        have hst_both := (internalBlockStarts_split_iff hi_le hUsub hsi h1.1 h1_len h2.1 h2_len).mp
          (by simpa [List.reverse_reverse, ← hsplit] using hst)
        exact ⟨(nonDistPart F A, (distPart F A).reverse), Finset.mem_product.mpr
          ⟨(mem_genNatForests_iff hU₁sub rfl).mpr ⟨h1, hst_both.1⟩,
            (mem_genNatForests_iff hU₂'sub rfl).mpr ⟨h2, hst_both.2⟩⟩,
          by simp [List.reverse_reverse, ← hsplit]⟩
      · rintro ⟨⟨F₁, G₂⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨hF₁, hG₂⟩
        rcases (mem_genNatForests_iff hU₁sub rfl).mp hF₁ with ⟨h1, hst1⟩
        rcases (mem_genNatForests_iff hU₂'sub rfl).mp hG₂ with ⟨h2, hst2⟩
        have hparts := nonDistPart_distPart_of_nat h1 h2
        exact ⟨(isADistinguished_iff_split_nat hAsub).mpr
          ⟨by simpa [hparts.1] using h1, by simpa [hparts.2, List.reverse_reverse] using h2,
            by simp [hparts.1, hparts.2]⟩,
          (internalBlockStarts_split_iff hi_le hUsub hsi h1.1
            (by rw [isNatForestOn_length_flatten h1, hcompl_card]) h2.1
            (by rw [isNatForestOn_length_flatten h2, hAcard])).mpr ⟨hst1, hst2⟩⟩
    have hinj_prod : Set.InjOn (fun p : List (List ℕ) × List (List ℕ) ↦ p.1 ++ p.2.reverse)
        (P : Set (List (List ℕ) × List (List ℕ))) := by
      rintro ⟨F₁, G₂⟩ hp ⟨F₁', G₂'⟩ hp' heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hF₁, hG₂⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp') with ⟨hF₁', hG₂'⟩
      have hp1 := nonDistPart_distPart_of_nat ((mem_genNatForests_iff hU₁sub rfl).mp hF₁).1
        ((mem_genNatForests_iff hU₂'sub rfl).mp hG₂).1
      have hp2 := nonDistPart_distPart_of_nat ((mem_genNatForests_iff hU₁sub rfl).mp hF₁').1
        ((mem_genNatForests_iff hU₂'sub rfl).mp hG₂').1
      dsimp only at heq
      exact Prod.ext (by rw [← hp1.1, heq, hp2.1])
        (List.reverse_injective (by rw [← hp1.2, heq, hp2.2]))
    rw [hbij_prod, Finset.card_image_of_injOn hinj_prod, Finset.card_product,
      card_genNatForests hU₁sub rfl, hcompl_card, card_genNatForests hU₂'sub rfl, hAcard]
    rcases filter_split_zero h0 with ⟨hS_split, hS_disj⟩
    conv_rhs => rw [hS_split, Finset.prod_union hS_disj]
    congr 1
    · refine Finset.prod_bij (fun u _ ↦ (s : ℤ) - i - (u : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
        (fun u hu ↦ by rw [Finset.mem_sdiff, Finset.mem_Icc] at hu; omega)
      · intro u hu; rw [Finset.mem_sdiff, Finset.mem_Icc] at hu
        refine Finset.mem_filter.mpr ⟨by_contra fun hnotS ↦ hu.2 (Finset.mem_filter.mpr
          ⟨mem_blockStartsOfFactors_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnotS⟩,
            by omega⟩), by omega⟩
      · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxS, hxpos⟩
        have := Finset.mem_Icc.mp (hS hxS)
        refine ⟨((s : ℤ) - i - x).toNat, Finset.mem_sdiff.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩, by omega⟩
        have hnotS := (mem_blockStartsOfFactors_iff.mp (Finset.mem_filter.mp hmem).1).2
        have hcast : (s : ℤ) - i - ((((s : ℤ) - i - x).toNat : ℕ) : ℤ) = x := by omega
        rw [hcast] at hnotS
        exact hnotS hxS
    · refine Finset.prod_bij (fun u' _ ↦ (u' : ℤ) - (i : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
        (fun u' hu' ↦ by rw [Finset.mem_sdiff, Finset.mem_Icc] at hu'; omega)
      · intro u' hu'; rw [Finset.mem_sdiff, Finset.mem_Icc] at hu'
        refine Finset.mem_filter.mpr ⟨by_contra fun hnotS ↦ hu'.2 ?_, by omega⟩
        have hcast : (s : ℤ) - i - ((s - u' : ℕ) : ℤ) = (u' : ℤ) - i := by omega
        exact Finset.mem_image.mpr ⟨s - u', Finset.mem_filter.mpr
          ⟨mem_blockStartsOfFactors_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            hcast.symm ▸ hnotS⟩, by omega⟩, by omega⟩
      · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxS, hxneg⟩
        have := Finset.mem_Icc.mp (hS hxS)
        refine ⟨(x + i).toNat, Finset.mem_sdiff.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩, by omega⟩
        rcases Finset.mem_image.mp hmem with ⟨u, hu, hueq⟩
        rcases Finset.mem_filter.mp hu with ⟨huU, hugt⟩
        rw [mem_blockStartsOfFactors_iff, Finset.mem_Icc] at huU
        have hcast : (s : ℤ) - i - (u : ℤ) = x := by omega
        exact huU.2 (hcast.symm ▸ hxS)

/-- Counts negative factors in `S` as `i - distinguishedBlockCount F A`. -/
theorem card_neg_factors_eq_sub_distinguishedBlockCount {s i : ℕ} {A : Finset ℕ}
    {S : Finset ℤ} {F : List (List ℕ)}
    (hs : 1 ≤ s) (hA : A ∈ (Finset.Icc 1 s).powersetCard i)
    (hS : S ⊆ Finset.Icc (-(i : ℤ) + 1) ((s : ℤ) - 1 - i))
    (hF : F ∈ aDistForestsWithStarts s A (blockStartsOfFactors s i S)) :
    (S.filter (· < 0)).card = i - distinguishedBlockCount F A ∧
      distinguishedBlockCount F A ≤ i := by
  rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
  have hIcard : (Finset.Icc 1 s).card = s := by rw [Nat.card_Icc]; omega
  have hi_le : i ≤ s := by linarith [Finset.card_le_card hAsub]
  rcases mem_aDistForestsWithStarts_iff.mp hF with ⟨had, hst⟩
  rcases (isADistinguished_iff_split_nat hAsub).mp had with ⟨h1, h2, hsplit⟩
  rcases eq_zero_or_pos i with rfl | hi_pos
  · rcases Finset.card_eq_zero.mp hAcard with rfl
    rw [distinguishedBlockCount_empty (((isOrderedChainForest_iff s F).mp
      ((isADistinguished_iff s F ∅).mp had).1).1)]
    refine ⟨Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_), le_rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxneg⟩; have := Finset.mem_Icc.mp (hS hxS); omega
  · have h1_len : (nonDistPart F A).flatten.length = s - i := by
      rw [isNatForestOn_length_flatten h1, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hAsub, hIcard, hAcard]
    have h2_len : (distPart F A).reverse.flatten.length = i := by
      rw [isNatForestOn_length_flatten h2, hAcard]
    have hF₂_ne : distPart F A ≠ [] := fun hnil ↦ by simp [hnil] at h2_len; omega
    have hF₂_pos : 1 ≤ distinguishedBlockCount F A := by
      rw [distinguishedBlockCount_def]; exact List.length_pos_of_ne_nil hF₂_ne
    have hG₂_sub : internalBlockStarts (distPart F A).reverse ⊆ Finset.Icc 1 (i - 1) := by
      simpa [h2_len] using internalBlockStarts_subset_Icc h2.1
    have hG₂_card : (internalBlockStarts (distPart F A).reverse).card =
        distinguishedBlockCount F A - 1 := by
      rw [distinguishedBlockCount_def, card_internalBlockStarts h2.1, List.length_reverse]
    have hdbc_le : distinguishedBlockCount F A ≤ i := by
      have hle := Finset.card_le_card hG₂_sub; rw [Nat.card_Icc, hG₂_card] at hle; omega
    have hUsub : blockStartsOfFactors s i S ⊆ Finset.Icc 1 (s - 1) := by
      rw [blockStartsOfFactors_def]; exact Finset.filter_subset _ _
    have hsi : 1 ≤ i → i < s → s - i ∈ blockStartsOfFactors s i S := fun _ _ ↦ by
      have h1_ne : nonDistPart F A ≠ [] := fun hnil ↦ by simp [hnil] at h1_len; omega
      rw [← hst]; conv_lhs => rw [hsplit]
      rw [internalBlockStarts_append h1_ne hF₂_ne, h1_len]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hst2 := ((internalBlockStarts_split_iff hi_le hUsub hsi h1.1 h1_len h2.1 h2_len).mp
      (by simpa [List.reverse_reverse, ← hsplit] using hst)).2
    refine ⟨?_, hdbc_le⟩
    have hbij : (S.filter (· < 0)).card =
        (Finset.Icc 1 (i - 1) \ internalBlockStarts (distPart F A).reverse).card := by
      refine Finset.card_bij (fun x _ ↦ (x + i).toNat) ?_ ?_ ?_
      · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxS, hxneg⟩
        have := Finset.mem_Icc.mp (hS hxS)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hw ↦ ?_⟩
        rw [hst2, Finset.mem_image] at hw; rcases hw with ⟨u, hu, hueq⟩
        rcases Finset.mem_filter.mp hu with ⟨huU, hugt⟩
        rw [mem_blockStartsOfFactors_iff, Finset.mem_Icc] at huU
        have hcast : (s : ℤ) - i - (u : ℤ) = x := by omega
        exact huU.2 (hcast.symm ▸ hxS)
      · intro x₁ hx₁ x₂ hx₂ heq
        have := (Finset.mem_filter.mp hx₁).2; have := (Finset.mem_filter.mp hx₂).2
        have := Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hx₁).1)
        have := Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hx₂).1); omega
      · intro u' hu'; rw [Finset.mem_sdiff, Finset.mem_Icc] at hu'
        refine ⟨(u' : ℤ) - i, Finset.mem_filter.mpr ⟨by_contra fun hnotS ↦ hu'.2 ?_, by omega⟩,
          by omega⟩
        rw [hst2, Finset.mem_image]
        have hcast : (s : ℤ) - i - ((s - u' : ℕ) : ℤ) = (u' : ℤ) - i := by omega
        exact ⟨s - u', Finset.mem_filter.mpr ⟨mem_blockStartsOfFactors_iff.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcast.symm ▸ hnotS⟩, by omega⟩, by omega⟩
    rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hG₂_sub, Nat.card_Icc, hG₂_card]; omega

/-- Signed-sum identity for `A`-distinguished ordered chain forests of `[s]` with internal
block-start offsets `blockStartsOfFactors s i S`: summing
`(-1) ^ (i - distinguishedBlockCount F A)` over
`aDistForestsWithStarts s A (blockStartsOfFactors s i S)` yields `∏ x ∈ S, x`. -/
theorem sum_sign_aDistinguished_with_blockStarts {s i : ℕ} {A : Finset ℕ} {S : Finset ℤ}
    (hs : 1 ≤ s) (hA : A ∈ (Finset.Icc 1 s).powersetCard i)
    (hS : S ⊆ Finset.Icc (-(i : ℤ) + 1) ((s : ℤ) - 1 - i)) :
    ∑ F ∈ aDistForestsWithStarts s A (blockStartsOfFactors s i S),
        (-1 : ℤ) ^ (i - distinguishedBlockCount F A) =
      ∏ x ∈ S, x := by
  by_cases h0 : (0 : ℤ) ∈ S
  · have hcard := card_aDistinguished_with_blockStarts hs hA hS
    rw [Finset.prod_eq_zero h0 (by simp), Finset.card_eq_zero] at hcard
    rw [hcard, Finset.sum_empty, eq_comm]; exact Finset.prod_eq_zero h0 rfl
  · have hcongr : ∀ F ∈ aDistForestsWithStarts s A (blockStartsOfFactors s i S),
        (-1 : ℤ) ^ (i - distinguishedBlockCount F A) = (-1 : ℤ) ^ (S.filter (· < 0)).card :=
      fun F hF ↦ by rw [(card_neg_factors_eq_sub_distinguishedBlockCount hs hA hS hF).1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      card_aDistinguished_with_blockStarts hs hA hS, Nat.cast_prod]
    rcases filter_split_zero h0 with ⟨hS_split, hS_disj⟩
    have hpos : (∏ x ∈ S.filter (0 < ·), x) = ∏ x ∈ S.filter (0 < ·), (x.natAbs : ℤ) :=
      Finset.prod_congr rfl fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    have hneg : (∏ x ∈ S.filter (· < 0), x) =
        (-1 : ℤ) ^ (S.filter (· < 0)).card * ∏ x ∈ S.filter (· < 0), (x.natAbs : ℤ) := by
      rw [← Finset.prod_const (-1 : ℤ), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    conv_rhs => rw [hS_split, Finset.prod_union hS_disj, hpos, hneg]
    conv_lhs => arg 1; rw [hS_split, Finset.prod_union hS_disj]
    ring


end Papers.arxiv_2311_01640
