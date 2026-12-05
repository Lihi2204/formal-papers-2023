module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Canakci, Hannah Christenson, Robert
   Fleischman, William Gasarch, Nicole McNabb, and Daniel Smolyak, "On SAT Solvers and Ramsey-type
   Numbers", arXiv:2312.01159 (ramseysat.tex, 2023-12-02), https://arxiv.org/abs/2312.01159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import «Papers».arxiv_2312_01159.«LNumber»

/-!
# Exact Evaluation $R_2(L) = 5$ (Theorem 2.2)

This module formalizes Theorem 2.2 from Section 2 of *"On SAT Solvers and Ramsey-type Numbers"*
(`arXiv:2312.01159`, `ramseysat.tex`):

- Every $2$-coloring of `[5] × [5]` contains a monochromatic $L$ (`isLRamsey_five_two`), proved via
  symmetry breaking on `(0, 0)` and a sound unit-propagation / case-split refutation certificate.
- Combined with the $4 \times 4$ witness `lTwoGrid4`, this yields $R_2(L) = 5$
  (`lNumber_two_eq_five`).

## Main declarations

- `Papers.«arxiv-2312.01159».isLRamsey_five_two`: every $2$-coloring of `Fin 5 × Fin 5` contains a
  monochromatic $L$.
- `Papers.«arxiv-2312.01159».lNumber_two_eq_five`: Theorem 2.2 ($R_2(L) = 5$).

## Source correspondence

Formalizes Theorem 2.2 of `ramseysat.tex` (`arXiv:2312.01159`,
lines 105–106):
- `Papers.«arxiv-2312.01159».isLRamsey_five_two`
- `Papers.«arxiv-2312.01159».lNumber_two_eq_five`
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

private inductive LTwoTree where
  | dead : LTwoTree
  | br : Fin 25 → LTwoTree → LTwoTree → LTwoTree

private def lTwoTriples : List (Fin 25 × Fin 25 × Fin 25) :=
  (List.finRange 5).flatMap fun i ↦
    (List.finRange 5).flatMap fun j ↦
      (List.range 5).filterMap fun t ↦
        if ht : 1 ≤ t then
          if hi : i.1 + t < 5 then
            if hj : j.1 + t < 5 then
              let a : Fin 25 := ⟨i.1 * 5 + j.1, by omega⟩
              let b : Fin 25 := ⟨i.1 * 5 + (j.1 + t), by omega⟩
              let c : Fin 25 := ⟨(i.1 + t) * 5 + (j.1 + t), by omega⟩
              some (a, b, c)
            else none
          else none
        else none

private def propStep (st : Fin 25 → Option (Fin 2)) :
    Option (Fin 25 → Option (Fin 2)) :=
  lTwoTriples.foldlM (fun acc (a, b, c) ↦
    match acc a, acc b, acc c with
    | some va, some vb, some vc =>
      if va == vb && vb == vc then none else some acc
    | some va, some vb, none =>
      if va == vb then
        some (Function.update acc c (some (1 - va)))
      else some acc
    | some va, none, some vc =>
      if va == vc then
        some (Function.update acc b (some (1 - va)))
      else some acc
    | none, some vb, some vc =>
      if vb == vc then
        some (Function.update acc a (some (1 - vb)))
      else some acc
    | _, _, _ => some acc) st

private def propIter : ℕ → (Fin 25 → Option (Fin 2)) → Option (Fin 25 → Option (Fin 2))
  | 0, st => some st
  | k + 1, st =>
    match propStep st with
    | none => none
    | some st' => propIter k st'

private def verifyLTwoTree : LTwoTree → (Fin 25 → Option (Fin 2)) → Bool
  | .dead, st => (propIter 4 st).isNone
  | .br v t0 t1, st =>
    match propIter 4 st with
    | none => true
    | some st' =>
      verifyLTwoTree t0 (Function.update st' v (some 0)) &&
        verifyLTwoTree t1 (Function.update st' v (some 1))

private lemma fin2_eq_one_sub_of_ne {x y : Fin 2} (h : x ≠ y) : x = 1 - y := by
  revert x y h
  decide

private lemma propStep_sound {col : Fin 25 → Fin 2}
    (hno : ∀ p ∈ lTwoTriples, ¬ (col p.1 = col p.2.1 ∧ col p.1 = col p.2.2))
    {st : Fin 25 → Option (Fin 2)}
    (hagree : ∀ x val, st x = some val → col x = val) :
    match propStep st with
    | none => False
    | some st' => ∀ x val, st' x = some val → col x = val := by
  have hfold : ∀ (ts : List (Fin 25 × Fin 25 × Fin 25))
      (hts : ∀ p ∈ ts, ¬ (col p.1 = col p.2.1 ∧ col p.1 = col p.2.2))
      (acc : Fin 25 → Option (Fin 2))
      (hacc : ∀ x val, acc x = some val → col x = val),
      match ts.foldlM (fun acc (a, b, c) ↦
        match acc a, acc b, acc c with
        | some va, some vb, some vc =>
          if va == vb && vb == vc then none else some acc
        | some va, some vb, none =>
          if va == vb then some (Function.update acc c (some (1 - va))) else some acc
        | some va, none, some vc =>
          if va == vc then some (Function.update acc b (some (1 - va))) else some acc
        | none, some vb, some vc =>
          if vb == vc then some (Function.update acc a (some (1 - vb))) else some acc
        | _, _, _ => some acc) acc with
      | none => False
      | some st' => ∀ x val, st' x = some val → col x = val := by
    intro ts
    induction ts with
    | nil =>
      intro _ acc hacc
      exact hacc
    | cons p ts ih =>
      intro hts acc hacc
      rcases p with ⟨a, b, c⟩
      have hp : ¬ (col a = col b ∧ col a = col c) := hts (a, b, c) (List.mem_cons_self ..)
      have hts' : ∀ q ∈ ts, ¬ (col q.1 = col q.2.1 ∧ col q.1 = col q.2.2) :=
        fun q hq ↦ hts q (List.mem_cons_of_mem _ hq)
      simp only [List.foldlM_cons]
      cases ha : acc a with
      | none =>
        cases hb : acc b with
        | none => exact ih hts' acc hacc
        | some vb =>
          cases hc : acc c with
          | none => exact ih hts' acc hacc
          | some vc =>
            rcases eq_or_ne vb vc with rfl | hbc
            · simp only [beq_self_eq_true, ↓reduceIte, bind, Option.bind_some]
              refine ih hts' _ fun x val hx ↦ ?_
              rcases eq_or_ne x a with hxa | hne
              · subst hxa
                rw [Function.update_self] at hx
                obtain rfl := Option.some.inj hx
                have hcb := hacc b vb hb
                have hcc := hacc c vb hc
                have hne_ab : col x ≠ col b := fun heq ↦ hp ⟨heq, heq.trans (hcb.trans hcc.symm)⟩
                exact (fin2_eq_one_sub_of_ne hne_ab).trans (congrArg (1 - ·) hcb)
              · rw [Function.update_of_ne hne] at hx
                exact hacc x val hx
            · simp only [beq_iff_eq.not.mpr hbc, Bool.false_eq_true, ↓reduceIte, bind,
                Option.bind_some]
              exact ih hts' acc hacc
      | some va =>
        cases hb : acc b with
        | none =>
          cases hc : acc c with
          | none => exact ih hts' acc hacc
          | some vc =>
            rcases eq_or_ne va vc with rfl | hac
            · simp only [beq_self_eq_true, ↓reduceIte, bind, Option.bind_some]
              refine ih hts' _ fun x val hx ↦ ?_
              rcases eq_or_ne x b with hxb | hne
              · subst hxb
                rw [Function.update_self] at hx
                obtain rfl := Option.some.inj hx
                have hca := hacc a va ha
                have hcc := hacc c va hc
                have hne_ba : col x ≠ col a := fun heq ↦ hp ⟨heq.symm, hca.trans hcc.symm⟩
                exact (fin2_eq_one_sub_of_ne hne_ba).trans (congrArg (1 - ·) hca)
              · rw [Function.update_of_ne hne] at hx
                exact hacc x val hx
            · simp only [beq_iff_eq.not.mpr hac, Bool.false_eq_true, ↓reduceIte, bind,
                Option.bind_some]
              exact ih hts' acc hacc
        | some vb =>
          cases hc : acc c with
          | none =>
            rcases eq_or_ne va vb with rfl | hab
            · simp only [beq_self_eq_true, ↓reduceIte, bind, Option.bind_some]
              refine ih hts' _ fun x val hx ↦ ?_
              rcases eq_or_ne x c with hxc | hne
              · subst hxc
                rw [Function.update_self] at hx
                obtain rfl := Option.some.inj hx
                have hca := hacc a va ha
                have hcb := hacc b va hb
                have hne_ca : col x ≠ col a := fun heq ↦ hp ⟨hca.trans hcb.symm, heq.symm⟩
                exact (fin2_eq_one_sub_of_ne hne_ca).trans (congrArg (1 - ·) hca)
              · rw [Function.update_of_ne hne] at hx
                exact hacc x val hx
            · simp only [beq_iff_eq.not.mpr hab, Bool.false_eq_true, ↓reduceIte, bind,
                Option.bind_some]
              exact ih hts' acc hacc
          | some vc =>
            by_cases h12 : va = vb ∧ vb = vc
            · rcases h12 with ⟨rfl, rfl⟩
              exact absurd ⟨(hacc a va ha).trans (hacc b va hb).symm,
                (hacc a va ha).trans (hacc c va hc).symm⟩ hp
            · have hcond : (va == vb && vb == vc) = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_cases h1 : va = vb
                · exact Or.inr fun h2 ↦ h12 ⟨h1, h2⟩
                · exact Or.inl h1
              simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]
              exact ih hts' acc hacc
  exact hfold lTwoTriples (fun p hp ↦ hno p hp) st hagree

private lemma propIter_sound {col : Fin 25 → Fin 2}
    (hno : ∀ p ∈ lTwoTriples, ¬ (col p.1 = col p.2.1 ∧ col p.1 = col p.2.2)) :
    ∀ (k : ℕ) (st : Fin 25 → Option (Fin 2)),
      (∀ x val, st x = some val → col x = val) →
      match propIter k st with
      | none => False
      | some st' => ∀ x val, st' x = some val → col x = val := by
  intro k
  induction k with
  | zero => intro st h; exact h
  | succ k ih =>
    intro st h
    have hstep := propStep_sound hno h
    dsimp only [propIter]
    cases hs : propStep st with
    | none => rw [hs] at hstep; exact hstep
    | some st' =>
      rw [hs] at hstep
      exact ih st' hstep

private lemma verifyLTwoTree_sound {col : Fin 25 → Fin 2}
    (hno : ∀ p ∈ lTwoTriples, ¬ (col p.1 = col p.2.1 ∧ col p.1 = col p.2.2)) :
    ∀ (tr : LTwoTree) (st : Fin 25 → Option (Fin 2)),
      verifyLTwoTree tr st = true →
      (∀ x val, st x = some val → col x = val) → False := by
  intro tr
  induction tr with
  | dead =>
    intro st hv hagree
    have hiter := propIter_sound hno 4 st hagree
    simp only [verifyLTwoTree, Option.isNone_iff_eq_none] at hv
    rw [hv] at hiter
    exact hiter
  | br v t0 t1 ih0 ih1 =>
    intro st hv hagree
    have hiter := propIter_sound hno 4 st hagree
    simp only [verifyLTwoTree] at hv
    cases hs : propIter 4 st with
    | none => rw [hs] at hiter; exact hiter
    | some st' =>
      rw [hs] at hiter hv
      simp only [Bool.and_eq_true] at hv
      have hcv : col v = 0 ∨ col v = 1 := by
        have hv2 := (col v).2
        rcases eq_or_ne (col v).1 0 with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by omega))
      rcases hcv with hv0 | hv1
      · refine ih0 (Function.update st' v (some 0)) hv.1 fun x val hx ↦ ?_
        rcases eq_or_ne x v with rfl | hne
        · rw [Function.update_self] at hx; exact hv0.trans (Option.some.inj hx)
        · rw [Function.update_of_ne hne] at hx; exact hiter x val hx
      · refine ih1 (Function.update st' v (some 1)) hv.2 fun x val hx ↦ ?_
        rcases eq_or_ne x v with rfl | hne
        · rw [Function.update_self] at hx; exact hv1.trans (Option.some.inj hx)
        · rw [Function.update_of_ne hne] at hx; exact hiter x val hx

private def lTwoFiveCert : LTwoTree :=
  .br 1
    (.br 2 .dead
      (.br 3 (.br 4 .dead .dead) (.br 4 .dead .dead)))
    (.br 2
      (.br 3 (.br 4 .dead .dead) (.br 4 .dead .dead))
      (.br 3 (.br 4 .dead .dead) .dead))

private theorem verifyLTwoTree_lTwoFiveCert :
    verifyLTwoTree lTwoFiveCert (fun x ↦ if x = 0 then some 0 else none) = true := by
  decide

/-- Every $2$-coloring of `Fin 5 × Fin 5` contains a monochromatic $L$. -/
theorem isLRamsey_five_two : IsLRamsey 5 2 := by
  intro col
  by_contra hno
  let swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 (col (0, 0))
  let col' : Fin 5 × Fin 5 → Fin 2 := swap01 ∘ col
  have hno' : ¬ HasMonoL 5 col' := fun h ↦
    hno (by simpa [col', Function.comp_assoc] using h.map_color swap01.symm)
  let flat : Fin 25 → Fin 2 := fun k ↦ col' (⟨k.1 / 5, by omega⟩, ⟨k.1 % 5, by omega⟩)
  have hflat0 : flat 0 = 0 := by simp [flat, col', swap01]
  have htri : ∀ p ∈ lTwoTriples, ¬ (flat p.1 = flat p.2.1 ∧ flat p.1 = flat p.2.2) := by
    intro p hp ⟨h12, h13⟩
    simp only [lTwoTriples, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
      List.mem_range] at hp
    rcases hp with ⟨i, _, j, _, t, _, hp'⟩
    split_ifs at hp' with ht hi hj
    · obtain rfl := Option.some.inj hp'
      have hpt1 : (⟨(i.1 * 5 + j.1) / 5, by omega⟩, ⟨(i.1 * 5 + j.1) % 5, by omega⟩) =
          (i, j) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have hpt2 : (⟨(i.1 * 5 + (j.1 + t)) / 5, by omega⟩,
          ⟨(i.1 * 5 + (j.1 + t)) % 5, by omega⟩) = ((i, ⟨j.1 + t, hj⟩) : Fin 5 × Fin 5) :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have hpt3 : (⟨((i.1 + t) * 5 + (j.1 + t)) / 5, by omega⟩,
          ⟨((i.1 + t) * 5 + (j.1 + t)) % 5, by omega⟩) =
          ((⟨i.1 + t, hi⟩, ⟨j.1 + t, hj⟩) : Fin 5 × Fin 5) :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      simp only [flat, hpt1, hpt2, hpt3] at h12 h13
      exact hno' ⟨col' (i, j), i.1, j.1, t, ht, hi, hj, rfl, h12.symm, h13.symm⟩
  exact verifyLTwoTree_sound htri lTwoFiveCert (fun x ↦ if x = 0 then some 0 else none)
    verifyLTwoTree_lTwoFiveCert fun x val hx ↦ by
      split_ifs at hx with hx0
      · subst hx0; exact hflat0.trans (Option.some.inj hx)

/-- **Theorem 2.2**: Exact value $R_2(L) = 5$. -/
@[simp] theorem lNumber_two_eq_five : lNumber 2 = 5 := by
  apply le_antisymm
  · exact (lNumber_le_iff (by omega)).mpr isLRamsey_five_two
  · have h4 : 4 < lNumber 2 := (lt_lNumber_iff (by omega)).mpr not_isLRamsey_four_two
    omega

end Papers.arxiv_2312_01159

end
