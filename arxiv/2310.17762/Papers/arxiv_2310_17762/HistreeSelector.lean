module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.HistreeDesc

/-!
# Deterministic Selector for Succinct `Histree` Descriptions

Formalizes the deterministic two-candidate selector (`Lemma lem:selector`) from Section 4.2
of Zeyong Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified,
Truly Uniform* (`arXiv:2310.17762`).

## Main definitions

* `selectDescentStep`, `selectInitState`, `selectDescBits`: deterministic selector choosing
  `D_h` from two candidates `{π₁, π₂}`.

## Main results

* `selectDescBits_correct`: Lemma `lem:selector` (`S^f(C, π₁, π₂) = D_h` whenever
  `π₁ = D_h ∨ π₂ = D_h`).
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib.BitString

/-! ### Deterministic Selector (`Lemma lem:selector`) -/

/-- One downward comparison step in `selectDescBits`. -/
@[expose] def selectDescentStep (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (bs₁ bs₂ : List Bool) (st : Option Bool ⊕ (ℕ × ℕ)) : Option Bool ⊕ (ℕ × ℕ) :=
  match st with
  | .inl res => .inl res
  | .inr u =>
    if u.1 == k then
      .inl (some (evalDesc n k C bs₁ u == some (f u.2)))
    else
      let uL := leftChild u
      let uR := rightChild u
      if evalDesc n k C bs₁ uL != evalDesc n k C bs₂ uL then .inr uL
      else if evalDesc n k C bs₁ uR != evalDesc n k C bs₂ uR then .inr uR
      else
        let v₁ := (evalDesc n k C bs₁ u).getD []
        let v₂ := (evalDesc n k C bs₂ u).getD []
        .inl (some (wordLt v₁ v₂))

/-- Explicit step equation for `selectDescentStep`. -/
theorem selectDescentStep_eq (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (bs₁ bs₂ : List Bool) (st : Option Bool ⊕ (ℕ × ℕ)) :
    selectDescentStep n k C f bs₁ bs₂ st =
      match st with
      | .inl res => .inl res
      | .inr u =>
        if u.1 == k then
          .inl (some (evalDesc n k C bs₁ u == some (f u.2)))
        else
          let uL := leftChild u
          let uR := rightChild u
          if evalDesc n k C bs₁ uL != evalDesc n k C bs₂ uL then .inr uL
          else if evalDesc n k C bs₁ uR != evalDesc n k C bs₂ uR then .inr uR
          else
            let v₁ := (evalDesc n k C bs₁ u).getD []
            let v₂ := (evalDesc n k C bs₂ u).getD []
            .inl (some (wordLt v₁ v₂)) :=
  rfl

/-- Find the initial disagreeing vertex (or immediate winner) between two valid distinct
descriptions `bs₁` and `bs₂`. -/
@[expose] def selectInitState (n k : ℕ) (C : List Bool → List Bool) (bs₁ bs₂ : List Bool) :
    Option Bool ⊕ (ℕ × ℕ) :=
  let u₁ := descTermVertex k bs₁
  let u₂ := descTermVertex k bs₂
  if postOrderLt u₁ u₂ then
    if evalDesc n k C bs₁ (leftChild u₁) != evalDesc n k C bs₂ (leftChild u₁) then
      .inr (leftChild u₁)
    else if evalDesc n k C bs₁ (rightChild u₁) != evalDesc n k C bs₂ (rightChild u₁) then
      .inr (rightChild u₁)
    else
      .inl (some false)
  else if postOrderLt u₂ u₁ then
    if evalDesc n k C bs₁ (leftChild u₂) != evalDesc n k C bs₂ (leftChild u₂) then
      .inr (leftChild u₂)
    else if evalDesc n k C bs₁ (rightChild u₂) != evalDesc n k C bs₂ (rightChild u₂) then
      .inr (rightChild u₂)
    else
      .inl (some true)
  else
    match (List.range k).find? fun t =>
        isRightTurn u₁.1 u₁.2 t && (descSlot n k bs₁ t != descSlot n k bs₂ t) with
    | some t => .inr (leftChild (ancestorAt u₁ t))
    | none =>
      if descLeftChild n k bs₁ != descLeftChild n k bs₂ then .inr (leftChild u₁)
      else .inr (rightChild u₁)

/-- Explicit initial-state equation for `selectInitState`. -/
theorem selectInitState_eq (n k : ℕ) (C : List Bool → List Bool) (bs₁ bs₂ : List Bool) :
    selectInitState n k C bs₁ bs₂ =
      let u₁ := descTermVertex k bs₁
      let u₂ := descTermVertex k bs₂
      if postOrderLt u₁ u₂ then
        if evalDesc n k C bs₁ (leftChild u₁) != evalDesc n k C bs₂ (leftChild u₁) then
          .inr (leftChild u₁)
        else if evalDesc n k C bs₁ (rightChild u₁) != evalDesc n k C bs₂ (rightChild u₁) then
          .inr (rightChild u₁)
        else
          .inl (some false)
      else if postOrderLt u₂ u₁ then
        if evalDesc n k C bs₁ (leftChild u₂) != evalDesc n k C bs₂ (leftChild u₂) then
          .inr (leftChild u₂)
        else if evalDesc n k C bs₁ (rightChild u₂) != evalDesc n k C bs₂ (rightChild u₂) then
          .inr (rightChild u₂)
        else
          .inl (some true)
      else
        match (List.range k).find? fun t =>
            isRightTurn u₁.1 u₁.2 t && (descSlot n k bs₁ t != descSlot n k bs₂ t) with
        | some t => .inr (leftChild (ancestorAt u₁ t))
        | none =>
          if descLeftChild n k bs₁ != descLeftChild n k bs₂ then .inr (leftChild u₁)
          else .inr (rightChild u₁) :=
  rfl

/-- Deterministic selector `S^f(C, bs₁, bs₂)` (Section 4.2, Lemma `lem:selector`,
`ECCC_4_4_2024.tex:640-661`). -/
@[expose] def selectDescBits (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (bs₁ bs₂ : List Bool) : List Bool :=
  if !isValidDescBits n k bs₁ then bs₂
  else if !isValidDescBits n k bs₂ then bs₁
  else if bs₁ == bs₂ then bs₁
  else
    let st₀ := selectInitState n k C bs₁ bs₂
    let stFinal := (selectDescentStep n k C f bs₁ bs₂)^[k + 1] st₀
    match stFinal with
    | .inl (some true) => bs₁
    | _ => bs₂

/-- Explicit selector equation for `selectDescBits`. -/
theorem selectDescBits_eq (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (bs₁ bs₂ : List Bool) :
    selectDescBits n k C f bs₁ bs₂ =
      if !isValidDescBits n k bs₁ then bs₂
      else if !isValidDescBits n k bs₂ then bs₁
      else if bs₁ == bs₂ then bs₁
      else
        let st₀ := selectInitState n k C bs₁ bs₂
        let stFinal := (selectDescentStep n k C f bs₁ bs₂)^[k + 1] st₀
        match stFinal with
        | .inl (some true) => bs₁
        | _ => bs₂ :=
  rfl

private theorem selectDescentStep_inl (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (bs₁ bs₂ : List Bool) (r : ℕ) (res : Option Bool) :
    (selectDescentStep n k C f bs₁ bs₂)^[r] (.inl res) = .inl res := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply]; exact ih

private theorem selectDescent_correct {n k : ℕ}
    {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n)
    (hHard : ∀ x : List Bool, x.length = n → ∃ j < 2 ^ k, ggmNodeVal n C x k j ≠ f j)
    {bs₁ bs₂ : List Bool}
    (hv₁ : isValidDescBits n k bs₁ = true) (hv₂ : isValidDescBits n k bs₂ = true)
    (hne : bs₁ ≠ bs₂)
    (hor : bs₁ = canonicalDescBits n k C f ∨ bs₂ = canonicalDescBits n k C f) :
    ∀ m (u : ℕ × ℕ), k - u.1 < m →
      IsTreeVertex k u →
      postOrderLt u (descTermVertex k bs₁) = true →
      postOrderLt u (descTermVertex k bs₂) = true →
      evalDesc n k C bs₁ u ≠ evalDesc n k C bs₂ u →
      (selectDescentStep n k C f bs₁ bs₂)^[m] (.inr u) =
        .inl (some (decide (bs₁ = canonicalDescBits n k C f))) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m ih =>
    intro u hm hu hlt₁ hlt₂ hdiff
    rw [Function.iterate_succ_apply]
    by_cases hleaf : u.1 = k
    · have hstep : selectDescentStep n k C f bs₁ bs₂ (.inr u) =
          .inl (some (evalDesc n k C bs₁ u == some (f u.2))) := by
        simp [selectDescentStep, hleaf]
      rw [hstep, selectDescentStep_inl]
      congr 2
      rcases hor with rfl | rfl
      · rw [evalDesc_canonicalDescBits hC hf hHard hu]
        have hlt' : postOrderLt u (kortenTermVertex n k C f) = true := by
          obtain ⟨_, hterm, _, _, _⟩ := canonicalDescBits_valid_and_parts hC hf hHard
          rwa [← hterm]
        simp [histree_eq_ite, hlt', rawHistreeVal_leaf n k C f hleaf]
      · rw [evalDesc_canonicalDescBits hC hf hHard hu] at hdiff
        have hlt' : postOrderLt u (kortenTermVertex n k C f) = true := by
          obtain ⟨_, hterm, _, _, _⟩ := canonicalDescBits_valid_and_parts hC hf hHard
          rwa [← hterm]
        have heq2 : histree n k C f u = some (f u.2) := by
          simp [histree_eq_ite, hlt', rawHistreeVal_leaf n k C f hleaf]
        rw [heq2] at hdiff
        simp [beq_false_of_ne hdiff, hne]
    · have hneLeaf : (u.1 == k) = false := beq_false_of_ne hleaf
      have hi : u.1 < k := lt_of_le_of_ne hu.1 hleaf
      have hL_V := isTreeVertex_leftChild hu hi
      have hR_V := isTreeVertex_rightChild hu hi
      have hL_lt₁ := postOrderLt_trans (postOrderLt_leftChild u) hlt₁
      have hL_lt₂ := postOrderLt_trans (postOrderLt_leftChild u) hlt₂
      have hR_lt₁ := postOrderLt_trans (postOrderLt_rightChild u) hlt₁
      have hR_lt₂ := postOrderLt_trans (postOrderLt_rightChild u) hlt₂
      by_cases hLdiff : evalDesc n k C bs₁ (leftChild u) ≠ evalDesc n k C bs₂ (leftChild u)
      · have hstep : selectDescentStep n k C f bs₁ bs₂ (.inr u) = .inr (leftChild u) := by
          simp [selectDescentStep, hneLeaf, bne_iff_ne.mpr hLdiff]
        rw [hstep]
        exact ih (leftChild u) (by simp; omega) hL_V hL_lt₁ hL_lt₂ hLdiff
      · push Not at hLdiff
        by_cases hRdiff : evalDesc n k C bs₁ (rightChild u) ≠ evalDesc n k C bs₂ (rightChild u)
        · have hstep : selectDescentStep n k C f bs₁ bs₂ (.inr u) = .inr (rightChild u) := by
            simp [selectDescentStep, hneLeaf, hLdiff, bne_iff_ne.mpr hRdiff]
          rw [hstep]
          exact ih (rightChild u) (by simp; omega) hR_V hR_lt₁ hR_lt₂ hRdiff
        · push Not at hRdiff
          obtain ⟨v₁, hv₁u, hv₁L, hv₁R⟩ := evalDesc_children (C := C) hv₁ hu hi hlt₁
          obtain ⟨v₂, hv₂u, hv₂L, hv₂R⟩ := evalDesc_children (C := C) hv₂ hu hi hlt₂
          have hstep : selectDescentStep n k C f bs₁ bs₂ (.inr u) = .inl (some (wordLt v₁ v₂)) := by
            simp [selectDescentStep, hneLeaf, hLdiff, hRdiff, hv₁u, hv₂u]
          rw [hstep, selectDescentStep_inl]
          have hv₁len : v₁.length = n := length_of_evalDesc_eq_some hC hv₁ hu hv₁u
          have hv₂len : v₂.length = n := length_of_evalDesc_eq_some hC hv₂ hu hv₂u
          have hvne : v₁ ≠ v₂ := fun h => hdiff (by rw [hv₁u, hv₂u, h])
          have htakeEq : (C v₁).take n = (C v₂).take n :=
            Option.some.inj (hv₁L.symm.trans (hLdiff.trans hv₂L))
          have hdropEq : (C v₁).drop n = (C v₂).drop n :=
            Option.some.inj (hv₁R.symm.trans (hRdiff.trans hv₂R))
          have hCeq : C v₁ = C v₂ := by
            rw [← List.take_append_drop n (C v₁), ← List.take_append_drop n (C v₂),
              htakeEq, hdropEq]
          congr 2
          obtain ⟨_, hcanTerm, _, _, _⟩ := canonicalDescBits_valid_and_parts hC hf hHard
          rcases hor with rfl | rfl
          · have h1 := evalDesc_canonicalDescBits hC hf hHard hu
            have hL1 := evalDesc_canonicalDescBits hC hf hHard hL_V
            have hR1 := evalDesc_canonicalDescBits hC hf hHard hR_V
            have hlt' : postOrderLt u (kortenTermVertex n k C f) = true := hcanTerm ▸ hlt₁
            have hL_lt' : postOrderLt (leftChild u) (kortenTermVertex n k C f) = true :=
              hcanTerm ▸ hL_lt₁
            have hR_lt' : postOrderLt (rightChild u) (kortenTermVertex n k C f) = true :=
              hcanTerm ▸ hR_lt₁
            simp only [hv₁u, histree_eq_ite, hlt', ↓reduceIte] at h1
            simp only [hv₁L, histree_eq_ite, hL_lt', ↓reduceIte] at hL1
            simp only [hv₁R, histree_eq_ite, hR_lt', ↓reduceIte] at hR1
            have hlex : lexMinPreimage n C ((C v₁).take n ++ (C v₁).drop n) = some v₁ := by
              rw [rawHistreeVal_internal n k C f hi, hL1.symm, hR1.symm] at h1
              exact h1.symm
            obtain ⟨_, _, hmin⟩ := lexMinPreimage_eq_some_iff.mp hlex
            have hnotLt : wordLt v₂ v₁ = false := by
              cases h : wordLt v₂ v₁ with
              | false => rfl
              | true =>
                exfalso
                exact hmin v₂ hv₂len h (hCeq.symm.trans (List.take_append_drop n (C v₁)).symm)
            have hbvNe : binaryValue v₁ ≠ binaryValue v₂ := fun h =>
              hvne (binaryValue_injective_of_length_eq (hv₁len.trans hv₂len.symm) h)
            have hbvNotLt : ¬ binaryValue v₂ < binaryValue v₁ := fun h => by
              have := (wordLt_iff_binaryValue_lt hv₂len hv₁len).mpr h
              rw [hnotLt] at this
              exact Bool.noConfusion this
            have hbvLt : binaryValue v₁ < binaryValue v₂ := by omega
            simp [(wordLt_iff_binaryValue_lt hv₁len hv₂len).mpr hbvLt]
          · have h2 := evalDesc_canonicalDescBits hC hf hHard hu
            have hL2 := evalDesc_canonicalDescBits hC hf hHard hL_V
            have hR2 := evalDesc_canonicalDescBits hC hf hHard hR_V
            have hlt' : postOrderLt u (kortenTermVertex n k C f) = true := hcanTerm ▸ hlt₂
            have hL_lt' : postOrderLt (leftChild u) (kortenTermVertex n k C f) = true :=
              hcanTerm ▸ hL_lt₂
            have hR_lt' : postOrderLt (rightChild u) (kortenTermVertex n k C f) = true :=
              hcanTerm ▸ hR_lt₂
            simp only [hv₂u, histree_eq_ite, hlt', ↓reduceIte] at h2
            simp only [hv₂L, histree_eq_ite, hL_lt', ↓reduceIte] at hL2
            simp only [hv₂R, histree_eq_ite, hR_lt', ↓reduceIte] at hR2
            have hlex : lexMinPreimage n C ((C v₂).take n ++ (C v₂).drop n) = some v₂ := by
              rw [rawHistreeVal_internal n k C f hi, hL2.symm, hR2.symm] at h2
              exact h2.symm
            obtain ⟨_, _, hmin⟩ := lexMinPreimage_eq_some_iff.mp hlex
            have hnotLt : wordLt v₁ v₂ = false := by
              cases h : wordLt v₁ v₂ with
              | false => rfl
              | true =>
                exfalso
                exact hmin v₁ hv₁len h (hCeq.trans (List.take_append_drop n (C v₂)).symm)
            simp [hnotLt, hne]

/-- **Lemma `lem:selector`** (`ECCC_4_4_2024.tex:640-661`): given two candidate descriptions
`bs₁, bs₂`, whenever at least one equals `D_h = canonicalDescBits n k C f`,
`selectDescBits n k C f bs₁ bs₂` returns `D_h`. -/
theorem selectDescBits_correct {n k : ℕ}
    {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n)
    (hHard : ∀ x : List Bool, x.length = n → ∃ j < 2 ^ k, ggmNodeVal n C x k j ≠ f j)
    {bs₁ bs₂ : List Bool}
    (hor : bs₁ = canonicalDescBits n k C f ∨ bs₂ = canonicalDescBits n k C f) :
    selectDescBits n k C f bs₁ bs₂ = canonicalDescBits n k C f := by
  obtain ⟨hcanValid, _, _, _, _⟩ := canonicalDescBits_valid_and_parts hC hf hHard
  unfold selectDescBits
  dsimp only
  cases hv₁ : isValidDescBits n k bs₁ with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rcases hor with rfl | rfl
    · rw [hcanValid] at hv₁; exact nomatch hv₁
    · rfl
  | true =>
    cases hv₂ : isValidDescBits n k bs₂ with
    | false =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rcases hor with rfl | rfl
      · rfl
      · rw [hcanValid] at hv₂; exact nomatch hv₂
    | true =>
      by_cases heq : bs₁ = bs₂
      · subst heq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rcases hor with rfl | rfl <;> rfl
      · have hbeq : (bs₁ == bs₂) = false := beq_false_of_ne heq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq]
        obtain ⟨hu₁V, hu₁Lt⟩ := isTreeVertex_descTermVertex hv₁
        obtain ⟨hu₂V, hu₂Lt⟩ := isTreeVertex_descTermVertex hv₂
        have hrun : ∀ u, IsTreeVertex k u →
            postOrderLt u (descTermVertex k bs₁) = true →
            postOrderLt u (descTermVertex k bs₂) = true →
            evalDesc n k C bs₁ u ≠ evalDesc n k C bs₂ u →
            (match (selectDescentStep n k C f bs₁ bs₂)^[k + 1] (.inr u) with
              | .inl (some true) => bs₁
              | _ => bs₂) = canonicalDescBits n k C f := by
          intro u hu hl₁ hl₂ hd
          rw [selectDescent_correct hC hf hHard hv₁ hv₂ heq hor (k + 1) u (by omega) hu hl₁ hl₂ hd]
          rcases hor with rfl | rfl
          · simp
          · simp [heq]
        rcases postOrderLt_trichotomy (descTermVertex k bs₁) (descTermVertex k bs₂) with
          hlt12 | huEq | hlt21
        · by_cases hLd : evalDesc n k C bs₁ (leftChild (descTermVertex k bs₁)) ≠
              evalDesc n k C bs₂ (leftChild (descTermVertex k bs₁))
          · have hinit : selectInitState n k C bs₁ bs₂ =
                .inr (leftChild (descTermVertex k bs₁)) := by
              simp [selectInitState, hlt12, bne_iff_ne.mpr hLd]
            rw [hinit]
            exact hrun _ (isTreeVertex_leftChild hu₁V hu₁Lt)
              (postOrderLt_leftChild _) (postOrderLt_trans (postOrderLt_leftChild _) hlt12) hLd
          · push Not at hLd
            by_cases hRd : evalDesc n k C bs₁ (rightChild (descTermVertex k bs₁)) ≠
                evalDesc n k C bs₂ (rightChild (descTermVertex k bs₁))
            · have hinit : selectInitState n k C bs₁ bs₂ =
                  .inr (rightChild (descTermVertex k bs₁)) := by
                simp [selectInitState, hlt12, hLd, bne_iff_ne.mpr hRd]
              rw [hinit]
              exact hrun _ (isTreeVertex_rightChild hu₁V hu₁Lt)
                (postOrderLt_rightChild _) (postOrderLt_trans (postOrderLt_rightChild _) hlt12) hRd
            · push Not at hRd
              have hinit : selectInitState n k C bs₁ bs₂ = .inl (some false) := by
                simp [selectInitState, hlt12, hLd, hRd]
              rw [hinit, selectDescentStep_inl]
              rcases hor with rfl | rfl
              · exfalso
                obtain ⟨v₂, hv₂u, hv₂L, hv₂R⟩ := evalDesc_children (C := C) hv₂ hu₁V hu₁Lt hlt12
                have hv₂len := length_of_evalDesc_eq_some hC hv₂ hu₁V hv₂u
                have hL1 := evalDesc_leftChild_termVertex (C := C) hv₁
                have hR1 := evalDesc_rightChild_termVertex (C := C) hv₁
                have htake : (C v₂).take n = descLeftChild n k (canonicalDescBits n k C f) :=
                  Option.some.inj (hv₂L.symm.trans (hLd.symm.trans hL1))
                have hdrop : (C v₂).drop n = descRightChild n k (canonicalDescBits n k C f) :=
                  Option.some.inj (hv₂R.symm.trans (hRd.symm.trans hR1))
                have hCv₂ : C v₂ = kortenOutput n k C f := by
                  rw [← descOutput_canonicalDescBits hC hf hHard, descOutput_eq, ← htake, ← hdrop,
                    List.take_append_drop]
                exact (kortenOutput_isNonImage hC hf hHard).2 v₂ hv₂len hCv₂
              · rfl
        · have hf1 : postOrderLt (descTermVertex k bs₁) (descTermVertex k bs₂) = false := by
            rw [huEq, postOrderLt_self]
          have hf2 : postOrderLt (descTermVertex k bs₂) (descTermVertex k bs₁) = false := by
            rw [huEq, postOrderLt_self]
          cases hfind : (List.range k).find? (fun t =>
              isRightTurn (descTermVertex k bs₁).1 (descTermVertex k bs₁).2 t &&
                (descSlot n k bs₁ t != descSlot n k bs₂ t)) with
          | some t =>
            have hinit : selectInitState n k C bs₁ bs₂ =
                .inr (leftChild (ancestorAt (descTermVertex k bs₁) t)) := by
              simp [selectInitState, hf1, hf2, hfind]
            rw [hinit]
            have htMem := List.mem_of_find?_eq_some hfind
            have htPred := List.find?_some hfind
            simp only [Bool.and_eq_true, bne_iff_ne] at htPred
            rcases htPred with ⟨hrt, hslotNe⟩
            have hrt₂ : isRightTurn (descTermVertex k bs₂).1 (descTermVertex k bs₂).2 t = true :=
              by simpa [← huEq] using hrt
            have hrt's := (isRightTurn_eq_true_iff _ _ _).mp hrt
            let w := leftChild (ancestorAt (descTermVertex k bs₁) t)
            have hwV : IsTreeVertex k w := by
              refine ⟨by simp [w]; omega, ?_⟩
              simp only [w, leftChild_fst, leftChild_snd, ancestorAt_fst, ancestorAt_snd, pow_succ']
              have : (descTermVertex k bs₁).2 / 2 ^ ((descTermVertex k bs₁).1 - t) < 2 ^ t := by
                have hpow : 2 ^ (descTermVertex k bs₁).1 =
                    2 ^ t * 2 ^ ((descTermVertex k bs₁).1 - t) := by
                  rw [← pow_add]; congr 1; omega
                have hlt2 := hu₁V.2
                rw [hpow, Nat.mul_comm] at hlt2
                exact Nat.div_lt_of_lt_mul hlt2
              omega
            have hltW₁ : postOrderLt w (descTermVertex k bs₁) = true := by
              have hancR : IsAncestor (rightChild (ancestorAt (descTermVertex k bs₁) t))
                  (descTermVertex k bs₁) := by
                refine ⟨by simp; omega, ?_⟩
                simp only [rightChild_fst, rightChild_snd, ancestorAt_fst, ancestorAt_snd]
                rw [div_pow_sub_succ (descTermVertex k bs₁).2 (descTermVertex k bs₁).1 t hrt's.1,
                  hrt's.2]
                rfl
              exact postOrderLt_left_right (isAncestor_refl w) hancR
            have hltW₂ : postOrderLt w (descTermVertex k bs₂) = true := huEq ▸ hltW₁
            have hdiffW : evalDesc n k C bs₁ w ≠ evalDesc n k C bs₂ w := by
              have h1 := evalDesc_properLeftChild (C := C) hv₁ hrt
              have h2 := evalDesc_properLeftChild (C := C) hv₂ hrt₂
              have hw2 : leftChild (ancestorAt (descTermVertex k bs₂) t) = w := by
                simp [w, ← huEq]
              rw [hw2] at h2
              change evalDesc n k C bs₁ w = some (descSlot n k bs₁ t) at h1
              rw [h1, h2]
              intro hEq
              exact hslotNe (Option.some.inj hEq)
            exact hrun w hwV hltW₁ hltW₂ hdiffW
          | none =>
            have hslotsEq : ∀ t < k,
                isRightTurn (descTermVertex k bs₁).1 (descTermVertex k bs₁).2 t = true →
                descSlot n k bs₁ t = descSlot n k bs₂ t := by
              intro t ht hrt
              have hno := List.find?_eq_none.mp hfind t (List.mem_range.mpr ht)
              simp only [hrt, Bool.true_and, bne_iff_ne, not_not] at hno
              exact hno
            by_cases hLne : descLeftChild n k bs₁ ≠ descLeftChild n k bs₂
            · have hinit : selectInitState n k C bs₁ bs₂ =
                  .inr (leftChild (descTermVertex k bs₁)) := by
                simp [selectInitState, hf1, hf2, hfind, bne_iff_ne.mpr hLne]
              rw [hinit]
              have hdiffL : evalDesc n k C bs₁ (leftChild (descTermVertex k bs₁)) ≠
                  evalDesc n k C bs₂ (leftChild (descTermVertex k bs₁)) := by
                rw [evalDesc_leftChild_termVertex hv₁, huEq, evalDesc_leftChild_termVertex hv₂]
                intro hEq; exact hLne (Option.some.inj hEq)
              exact hrun _ (isTreeVertex_leftChild hu₁V hu₁Lt)
                (postOrderLt_leftChild _) (huEq ▸ postOrderLt_leftChild _) hdiffL
            · push Not at hLne
              have hinit : selectInitState n k C bs₁ bs₂ =
                  .inr (rightChild (descTermVertex k bs₁)) := by
                simp [selectInitState, hf1, hf2, hfind, hLne]
              rw [hinit]
              have hRne : descRightChild n k bs₁ ≠ descRightChild n k bs₂ := by
                intro hReq
                exact heq (eq_of_isValidDescBits_eq_evalDesc hv₁ hv₂ huEq hLne hReq hslotsEq)
              have hdiffR : evalDesc n k C bs₁ (rightChild (descTermVertex k bs₁)) ≠
                  evalDesc n k C bs₂ (rightChild (descTermVertex k bs₁)) := by
                rw [evalDesc_rightChild_termVertex hv₁, huEq, evalDesc_rightChild_termVertex hv₂]
                intro hEq; exact hRne (Option.some.inj hEq)
              exact hrun _ (isTreeVertex_rightChild hu₁V hu₁Lt)
                (postOrderLt_rightChild _) (huEq ▸ postOrderLt_rightChild _) hdiffR
        · have hf1 : postOrderLt (descTermVertex k bs₁) (descTermVertex k bs₂) = false :=
            postOrderLt_asymm hlt21
          by_cases hLd : evalDesc n k C bs₁ (leftChild (descTermVertex k bs₂)) ≠
              evalDesc n k C bs₂ (leftChild (descTermVertex k bs₂))
          · have hinit : selectInitState n k C bs₁ bs₂ =
                .inr (leftChild (descTermVertex k bs₂)) := by
              simp [selectInitState, hf1, hlt21, bne_iff_ne.mpr hLd]
            rw [hinit]
            exact hrun _ (isTreeVertex_leftChild hu₂V hu₂Lt)
              (postOrderLt_trans (postOrderLt_leftChild _) hlt21) (postOrderLt_leftChild _) hLd
          · push Not at hLd
            by_cases hRd : evalDesc n k C bs₁ (rightChild (descTermVertex k bs₂)) ≠
                evalDesc n k C bs₂ (rightChild (descTermVertex k bs₂))
            · have hinit : selectInitState n k C bs₁ bs₂ =
                  .inr (rightChild (descTermVertex k bs₂)) := by
                simp [selectInitState, hf1, hlt21, hLd, bne_iff_ne.mpr hRd]
              rw [hinit]
              exact hrun _ (isTreeVertex_rightChild hu₂V hu₂Lt)
                (postOrderLt_trans (postOrderLt_rightChild _) hlt21) (postOrderLt_rightChild _) hRd
            · push Not at hRd
              have hinit : selectInitState n k C bs₁ bs₂ = .inl (some true) := by
                simp [selectInitState, hf1, hlt21, hLd, hRd]
              rw [hinit, selectDescentStep_inl]
              rcases hor with rfl | rfl
              · rfl
              · exfalso
                obtain ⟨v₁, hv₁u, hv₁L, hv₁R⟩ := evalDesc_children (C := C) hv₁ hu₂V hu₂Lt hlt21
                have hv₁len := length_of_evalDesc_eq_some hC hv₁ hu₂V hv₁u
                have hL2 := evalDesc_leftChild_termVertex (C := C) hv₂
                have hR2 := evalDesc_rightChild_termVertex (C := C) hv₂
                have htake : (C v₁).take n = descLeftChild n k (canonicalDescBits n k C f) :=
                  Option.some.inj (hv₁L.symm.trans (hLd.trans hL2))
                have hdrop : (C v₁).drop n = descRightChild n k (canonicalDescBits n k C f) :=
                  Option.some.inj (hv₁R.symm.trans (hRd.trans hR2))
                have hCv₁ : C v₁ = kortenOutput n k C f := by
                  rw [← descOutput_canonicalDescBits hC hf hHard, descOutput_eq, ← htake, ← hdrop,
                    List.take_append_drop]
                exact (kortenOutput_isNonImage hC hf hHard).2 v₁ hv₁len hCv₁

end Papers.arxiv_2310_17762
