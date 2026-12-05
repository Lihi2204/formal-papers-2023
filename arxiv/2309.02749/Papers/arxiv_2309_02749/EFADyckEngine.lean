module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2309_02749.EFADefs
public import Papers.arxiv_2309_02749.FinAutomata

/-!
# Section 4 (Part 5a): Unified Dyck/Free-Group Stack Engine and Emptiness `FinCFG`

Core stack-cancellation engine and `0`-terminal `FinCFG` emptiness reduction shared by both
free-group EFAs (`symm = true`) and polycyclic-monoid EFAs (`symm = false`) for Theorem
`main.tex:414-416` of Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models
Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.dyckStackStep`, `dyckStackRun`: unified cancellation stack for
  `FreeGroup (Fin k)` (`symm = true`) and `PolycyclicMonoid k` (`symm = false`).
* `Papers.arxiv_2309_02749.fgLiftWord`, `polyLiftLit`, `polyLiftWord`: canonical monoid
  evaluations of raw generator words.
* `Papers.arxiv_2309_02749.DyckWalk`: single-generator walk relation on a digraph.
* `Papers.arxiv_2309_02749.dyckPairNT`, `dyckGraphCFG`: `0`-terminal `FinCFG` deciding
  identity-product walk reachability in a single-generator digraph.

## Main results

* `dyckStackRun_true_iff_freeGroup`: `dyckStackRun true (some []) w = some [] ↔ fgLiftWord w = 1`.
* `dyckStackRun_false_iff_poly`: `dyckStackRun false (some []) w = some [] ↔ polyLiftWord w = 1`.
* `dyckGraphCFG_nonempty_iff`: `(dyckGraphCFG symm N start accept edges).toCFG.language.Nonempty`
  iff there is an accepting `DyckWalk` cancelling to `some []`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Unified stack cancellation for `FreeGroup` and `PolycyclicMonoid` -/

/-- One stack-cancellation step for a free group (`symm = true`) or polycyclic monoid
(`symm = false`, where `true` denotes `p_i` and `false` denotes `q_i`, with `p_i * q_i = 1`). -/
@[expose] def dyckStackStep (symm : Bool) (st : Option (List (ℕ × Bool))) (x : ℕ × Bool) :
    Option (List (ℕ × Bool)) :=
  match st with
  | none => none
  | some [] => if symm || x.2 then some [x] else none
  | some ((j, b) :: rest) =>
    if decide (x.1 = j) && decide (x.2 = !b) && (symm || b) then some rest
    else if symm || x.2 then some (x :: (j, b) :: rest)
    else none

/-- Iterated stack cancellation along a word of generator literals. -/
@[expose] def dyckStackRun (symm : Bool) (st : Option (List (ℕ × Bool))) (w : List (ℕ × Bool)) :
    Option (List (ℕ × Bool)) :=
  w.foldl (dyckStackStep symm) st

/-- Unfolding `dyckStackRun` on `[]`. -/
theorem dyckStackRun_nil (symm : Bool) (st : Option (List (ℕ × Bool))) :
    dyckStackRun symm st [] = st := by rfl

/-- Unfolding `dyckStackRun` on `x :: w`. -/
theorem dyckStackRun_cons (symm : Bool) (st : Option (List (ℕ × Bool)))
    (x : ℕ × Bool) (w : List (ℕ × Bool)) :
    dyckStackRun symm st (x :: w) = dyckStackRun symm (dyckStackStep symm st x) w := by rfl

/-- `dyckStackRun` distributes over list append. -/
theorem dyckStackRun_append (symm : Bool) (st : Option (List (ℕ × Bool)))
    (w₁ w₂ : List (ℕ × Bool)) :
    dyckStackRun symm st (w₁ ++ w₂) = dyckStackRun symm (dyckStackRun symm st w₁) w₂ :=
  List.foldl_append

/-- `dyckStackRun` absorbs `none`. -/
theorem dyckStackRun_none (symm : Bool) (w : List (ℕ × Bool)) :
    dyckStackRun symm none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private lemma dyckStackRun_peel_bot (symm : Bool) (x₀ : ℕ × Bool) :
    ∀ (w st : List (ℕ × Bool)),
      (∀ t ≤ w.length,
        dyckStackRun symm (some (st ++ [x₀])) (w.take t) ≠ some [] ∧
        dyckStackRun symm (some (st ++ [x₀])) (w.take t) ≠ none) →
      ∃ u, dyckStackRun symm (some (st ++ [x₀])) w = some (u ++ [x₀]) ∧
        dyckStackRun symm (some st) w = some u := by
  intro w
  induction w with
  | nil => intro st _; exact ⟨st, rfl, rfl⟩
  | cons x rest ih =>
    intro st hne
    have h1 := hne 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, dyckStackRun_cons, dyckStackRun_nil] at h1
    have hrest : ∀ t ≤ rest.length,
        dyckStackRun symm (dyckStackStep symm (some (st ++ [x₀])) x) (rest.take t) ≠ some [] ∧
        dyckStackRun symm (dyckStackStep symm (some (st ++ [x₀])) x) (rest.take t) ≠ none := by
      intro t ht
      have h := hne (t + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.take_succ_cons, dyckStackRun_cons] using h
    rw [dyckStackRun_cons, dyckStackRun_cons]
    cases st with
    | nil =>
      simp only [List.nil_append, dyckStackStep] at h1 hrest ⊢
      by_cases hcancel : (decide (x.1 = x₀.1) && decide (x.2 = !x₀.2) && (symm || x₀.2)) = true
      · simp only [hcancel, ↓reduceIte] at h1
        exact absurd rfl h1.1
      · simp only [hcancel] at h1 hrest ⊢
        by_cases hpush : (symm || x.2) = true
        · simp only [hpush, ↓reduceIte] at hrest ⊢
          exact ih [x] hrest
        · simp only [hpush] at h1
          exact absurd rfl h1.2
    | cons hd tl =>
      rcases hd with ⟨j, b⟩
      simp only [List.cons_append, dyckStackStep] at h1 hrest ⊢
      by_cases hcancel : (decide (x.1 = j) && decide (x.2 = !b) && (symm || b)) = true
      · simp only [hcancel, ↓reduceIte] at hrest ⊢
        exact ih tl hrest
      · simp only [hcancel] at h1 hrest ⊢
        by_cases hpush : (symm || x.2) = true
        · simp only [hpush, ↓reduceIte] at hrest ⊢
          exact ih (x :: (j, b) :: tl) hrest
        · simp only [hpush] at h1
          exact absurd rfl h1.2

/-! ### Exact equivalence with `FreeGroup (Fin k)` and `PolycyclicMonoid k` -/

/-- Lift a raw literal word `w : List (ℕ × Bool)` into `FreeGroup (Fin k)`. -/
def fgLiftWord {k : ℕ} (w : List (ℕ × Bool)) : FreeGroup (Fin k) :=
  FreeGroup.mk (w.filterMap fun p ↦ if h : p.1 < k then some (⟨p.1, h⟩, p.2) else none)

/-- `fgLiftWord [] = 1`. -/
theorem fgLiftWord_nil {k : ℕ} : fgLiftWord (k := k) [] = 1 := by rfl

/-- `fgLiftWord` is a monoid homomorphism from `List` concatenation to `FreeGroup`. -/
theorem fgLiftWord_append {k : ℕ} (w₁ w₂ : List (ℕ × Bool)) :
    fgLiftWord (k := k) (w₁ ++ w₂) = fgLiftWord w₁ * fgLiftWord w₂ := by
  simp only [fgLiftWord, List.filterMap_append]; rfl

/-- Exact equivalence between `dyckStackRun true` and triviality in `FreeGroup (Fin k)`. -/
theorem dyckStackRun_true_iff_freeGroup {k : ℕ} (w : List (ℕ × Bool))
    (hw : ∀ p ∈ w, p.1 < k) :
    dyckStackRun true (some []) w = some [] ↔ fgLiftWord (k := k) w = 1 := by
  let encFin : List (ℕ × Bool) → List (Fin k × Bool) :=
    List.filterMap fun p ↦ if h : p.1 < k then some (⟨p.1, h⟩, p.2) else none
  let flip : Fin k × Bool → Fin k × Bool := fun p ↦ (p.1, !p.2)
  have hflip_inv : ∀ l : List (Fin k × Bool),
      FreeGroup.mk (l.reverse.map flip) = (FreeGroup.mk l)⁻¹ := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.reverse_cons, List.map_append, List.map_singleton]
      have hmul : FreeGroup.mk (rest.reverse.map flip ++ [flip a]) =
          FreeGroup.mk (rest.reverse.map flip) * FreeGroup.mk [flip a] := rfl
      have hcons : FreeGroup.mk (a :: rest) = FreeGroup.mk [a] * FreeGroup.mk rest := rfl
      rw [hmul, ih, hcons, mul_inv_rev]
      congr 1
  have hmain : ∀ l : List (ℕ × Bool), (∀ p ∈ l, p.1 < k) →
      ∃ st : List (ℕ × Bool),
        (∀ p ∈ st, p.1 < k) ∧
        dyckStackRun true (some []) l = some st ∧
        (encFin st).map flip = FreeGroup.reduce ((encFin l).reverse.map flip) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; exact ⟨[], (fun _ h ↦ by cases h), rfl, rfl⟩
    | append_singleton l x ih =>
      intro hlx
      rcases ih (fun p hp ↦ hlx p (List.mem_append_left _ hp)) with ⟨st, hst_lt, hrun, hred⟩
      have hx : x.1 < k := hlx x (List.mem_append_right _ List.mem_cons_self)
      have henc_app : encFin (l ++ [x]) = encFin l ++ [(⟨x.1, hx⟩, x.2)] := by
        simp [encFin, List.filterMap_append, hx]
      rw [dyckStackRun_append, hrun, dyckStackRun_cons, dyckStackRun_nil, henc_app,
        List.reverse_append, List.reverse_singleton, List.map_append, List.map_singleton,
        List.singleton_append, FreeGroup.reduce.cons, ← hred]
      cases st with
      | nil =>
        refine ⟨[x], (fun p hp ↦ by simp only [List.mem_singleton] at hp; subst hp; exact hx),
          by simp [dyckStackStep], by simp [encFin, hx]⟩
      | cons hd tl =>
        rcases hd with ⟨j, b⟩
        have hj : j < k := hst_lt (j, b) List.mem_cons_self
        have henc_st : encFin ((j, b) :: tl) = (⟨j, hj⟩, b) :: encFin tl := by
          simp [encFin, hj]
        rw [henc_st, List.map_cons]
        simp only [dyckStackStep, Bool.true_or, Bool.and_true, ↓reduceIte, flip, Bool.not_not]
        by_cases hcond : x.1 = j ∧ x.2 = !b
        · have hcond_b : (decide (x.1 = j) && decide (x.2 = !b)) = true := by simp [hcond]
          have hcond_fin : (⟨x.1, hx⟩ : Fin k) = ⟨j, hj⟩ ∧ (!x.2) = b := by
            refine ⟨Fin.ext hcond.1, ?_⟩; cases b <;> simp_all
          refine ⟨tl, (fun p hp ↦ hst_lt p (List.mem_cons_of_mem _ hp)),
            by simp [hcond_b], ?_⟩
          simp [hcond_fin.1, hcond_fin.2]
        · have hcond_b : (decide (x.1 = j) && decide (x.2 = !b)) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact hcond h
          have hnot : ¬ ((⟨x.1, hx⟩ : Fin k) = ⟨j, hj⟩ ∧ (!x.2) = b) := by
            rintro ⟨h1, h2⟩; refine hcond ⟨congrArg Fin.val h1, ?_⟩
            cases b <;> simp_all
          refine ⟨x :: (j, b) :: tl, fun p hp ↦ ?_, by simp [hcond_b], ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact hx
            · exact hst_lt p hp'
          · simp only [encFin, List.filterMap_cons, hx, hj, ↓reduceDIte, List.map_cons]
            rw [ite_eq_right]
            intro h; exact absurd h hnot
  rcases hmain w hw with ⟨st, hst_lt, hrun, hred⟩
  rw [hrun, Option.some.injEq]
  have h1 : FreeGroup.mk (encFin w) = 1 ↔ FreeGroup.reduce ((encFin w).reverse.map flip) = [] := by
    constructor
    · intro h
      have hinv : FreeGroup.mk ((encFin w).reverse.map flip) = FreeGroup.mk [] := by
        rw [hflip_inv, h, inv_one]; rfl
      exact FreeGroup.reduce.sound hinv
    · intro h
      have hinv : FreeGroup.mk ((encFin w).reverse.map flip) = FreeGroup.mk [] :=
        FreeGroup.reduce.exact h
      rw [hflip_inv] at hinv
      exact inv_eq_one.mp hinv
  change st = [] ↔ FreeGroup.mk (encFin w) = 1
  rw [h1, ← hred]
  constructor
  · rintro rfl; rfl
  · intro hnil
    cases st with
    | nil => rfl
    | cons hd tl =>
      have hhd : hd.1 < k := hst_lt hd List.mem_cons_self
      simp [encFin, hhd] at hnil

/-- Single-generator polycyclic literal evaluation: `(i, true) ↦ pGen i`, `(i, false) ↦ qGen i`. -/
def polyLiftLit {k : ℕ} (p : ℕ × Bool) : PolycyclicMonoid k :=
  if h : p.1 < k then
    if p.2 then PolycyclicMonoid.pGen ⟨p.1, h⟩ else PolycyclicMonoid.qGen ⟨p.1, h⟩
  else 1

/-- Polycyclic product of a word of generator literals. -/
def polyLiftWord {k : ℕ} (w : List (ℕ × Bool)) : PolycyclicMonoid k :=
  (w.map (polyLiftLit (k := k))).prod

/-- `polyLiftWord [] = 1`. -/
theorem polyLiftWord_nil {k : ℕ} : polyLiftWord (k := k) [] = 1 := by rfl

/-- `polyLiftWord` distributes over list append. -/
theorem polyLiftWord_append {k : ℕ} (w₁ w₂ : List (ℕ × Bool)) :
    polyLiftWord (k := k) (w₁ ++ w₂) = polyLiftWord w₁ * polyLiftWord w₂ := by
  simp [polyLiftWord]

/-- Factoring `PolycyclicMonoid.elem u v` as `polyLiftWord` of
`u.map (·, false) ++ v.reverse.map (·, true)`. -/
theorem polyLiftWord_encodeElem {k : ℕ} (u v : List ℕ)
    (hu : ∀ x ∈ u, x < k) (hv : ∀ x ∈ v, x < k) :
    polyLiftWord (k := k) (u.map (·, false) ++ v.reverse.map (·, true)) =
      PolycyclicMonoid.elem
        (u.filterMap fun x ↦ if h : x < k then some ⟨x, h⟩ else none)
        (v.filterMap fun x ↦ if h : x < k then some ⟨x, h⟩ else none) := by
  let enc : List ℕ → List (Fin k) :=
    List.filterMap fun x ↦ if h : x < k then some ⟨x, h⟩ else none
  have hu_prod : ∀ l : List ℕ, (∀ x ∈ l, x < k) →
      polyLiftWord (k := k) (l.map (·, false)) = PolycyclicMonoid.elem (enc l) [] := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; exact PolycyclicMonoid.one_eq_elem_nil
    | append_singleton l a ih =>
      intro hla
      have ha : a < k := hla a (List.mem_append_right _ List.mem_cons_self)
      rw [List.map_append, List.map_singleton, polyLiftWord_append,
        ih (fun x hx ↦ hla x (List.mem_append_left _ hx))]
      have hlit : polyLiftWord (k := k) [(a, false)] = PolycyclicMonoid.qGen ⟨a, ha⟩ := by
        simp [polyLiftWord, polyLiftLit, ha]
      rw [hlit, PolycyclicMonoid.elem_mul_qGen_nil]
      simp [enc, List.filterMap_append, ha]
  have hv_prod : ∀ l : List ℕ, (∀ x ∈ l, x < k) →
      polyLiftWord (k := k) (l.reverse.map (·, true)) = PolycyclicMonoid.elem [] (enc l) := by
    intro l
    induction l with
    | nil => intro _; exact PolycyclicMonoid.one_eq_elem_nil
    | cons a rest ih =>
      intro hla
      have ha : a < k := hla a List.mem_cons_self
      rw [List.reverse_cons, List.map_append, List.map_singleton, polyLiftWord_append,
        ih (fun x hx ↦ hla x (List.mem_cons_of_mem _ hx))]
      have hlit : polyLiftWord (k := k) [(a, true)] = PolycyclicMonoid.pGen ⟨a, ha⟩ := by
        simp [polyLiftWord, polyLiftLit, ha]
      rw [hlit, PolycyclicMonoid.elem_mul_pGen]
      simp [enc, ha]
  rw [polyLiftWord_append, hu_prod u hu, hv_prod v hv, PolycyclicMonoid.elem_nil_mul_nil_elem]

/-- Exact equivalence between `dyckStackRun false` and identity product in `PolycyclicMonoid k`. -/
theorem dyckStackRun_false_iff_poly {k : ℕ} (w : List (ℕ × Bool))
    (hw : ∀ p ∈ w, p.1 < k) :
    dyckStackRun false (some []) w = some [] ↔ polyLiftWord (k := k) w = 1 := by
  let encSt : List (ℕ × Bool) → List (Fin k) :=
    List.filterMap fun p ↦ if h : p.1 < k then some ⟨p.1, h⟩ else none
  have hinv : ∀ l : List (ℕ × Bool), (∀ p ∈ l, p.1 < k) →
      match dyckStackRun false (some []) l with
      | some st =>
        (∀ p ∈ st, p.1 < k ∧ p.2 = true) ∧
        polyLiftWord (k := k) l = PolycyclicMonoid.elem [] (encSt st)
      | none =>
        polyLiftWord (k := k) l = 0 ∨
        ∃ u v : List (Fin k), u ≠ [] ∧ polyLiftWord (k := k) l = PolycyclicMonoid.elem u v := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; exact ⟨(fun _ h ↦ by cases h), PolycyclicMonoid.one_eq_elem_nil⟩
    | append_singleton l x ih =>
      intro hlx
      have hx : x.1 < k := hlx x (List.mem_append_right _ List.mem_cons_self)
      have hprev := ih (fun p hp ↦ hlx p (List.mem_append_left _ hp))
      rw [dyckStackRun_append, polyLiftWord_append, dyckStackRun_cons, dyckStackRun_nil]
      cases hst : dyckStackRun false (some []) l with
      | none =>
        rw [hst] at hprev
        simp only [dyckStackStep]
        rcases hprev with h0 | ⟨u, v, hune, heq⟩
        · left; rw [h0, zero_mul]
        · rw [heq]
          cases hx2 : x.2 with
          | true =>
            have hlit : polyLiftWord (k := k) [x] = PolycyclicMonoid.pGen ⟨x.1, hx⟩ := by
              simp [polyLiftWord, polyLiftLit, hx, hx2]
            right; rw [hlit, PolycyclicMonoid.elem_mul_pGen]
            exact ⟨u, ⟨x.1, hx⟩ :: v, hune, rfl⟩
          | false =>
            have hlit : polyLiftWord (k := k) [x] = PolycyclicMonoid.qGen ⟨x.1, hx⟩ := by
              simp [polyLiftWord, polyLiftLit, hx, hx2]
            rw [hlit]
            cases v with
            | nil =>
              right; rw [PolycyclicMonoid.elem_mul_qGen_nil]
              exact ⟨u ++ [⟨x.1, hx⟩], [], by simp, rfl⟩
            | cons j rest =>
              by_cases hij : (⟨x.1, hx⟩ : Fin k) = j
              · subst hij; right; rw [PolycyclicMonoid.elem_mul_qGen_cons_eq]
                exact ⟨u, rest, hune, rfl⟩
              · left; exact PolycyclicMonoid.elem_mul_qGen_cons_ne u rest hij
      | some st =>
        rw [hst] at hprev
        rcases hprev with ⟨hst_inv, hpoly⟩
        rw [hpoly]
        cases st with
        | nil =>
          have henc0 : encSt [] = [] := rfl
          rw [henc0]
          cases hx2 : x.2 with
          | true =>
            have hlit : polyLiftWord (k := k) [x] = PolycyclicMonoid.pGen ⟨x.1, hx⟩ := by
              simp [polyLiftWord, polyLiftLit, hx, hx2]
            simp only [dyckStackStep, Bool.false_or, hx2, ↓reduceIte]
            refine ⟨(fun p hp ↦ by simp only [List.mem_singleton] at hp; subst hp; exact ⟨hx, hx2⟩),
              ?_⟩
            rw [hlit, PolycyclicMonoid.elem_mul_pGen]; simp [encSt, hx]
          | false =>
            have hlit : polyLiftWord (k := k) [x] = PolycyclicMonoid.qGen ⟨x.1, hx⟩ := by
              simp [polyLiftWord, polyLiftLit, hx, hx2]
            simp only [dyckStackStep, Bool.false_or, hx2, Bool.false_eq_true, ↓reduceIte]
            right; rw [hlit, PolycyclicMonoid.elem_mul_qGen_nil]
            exact ⟨[⟨x.1, hx⟩], [], by simp, rfl⟩
        | cons hd tl =>
          rcases hd with ⟨j, b⟩
          have hjb := hst_inv (j, b) List.mem_cons_self
          have hj : j < k := hjb.1
          have hb : b = true := hjb.2
          subst hb
          have henc_hd : encSt ((j, true) :: tl) = ⟨j, hj⟩ :: encSt tl := by simp [encSt, hj]
          rw [henc_hd]
          cases hx2 : x.2 with
          | true =>
            have hlit : polyLiftWord (k := k) [x] = PolycyclicMonoid.pGen ⟨x.1, hx⟩ := by
              simp [polyLiftWord, polyLiftLit, hx, hx2]
            simp only [dyckStackStep, Bool.not_true, Bool.false_or, hx2, Bool.true_eq_false,
              decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun p hp ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨hx, hx2⟩
              · exact hst_inv p hp'
            · rw [hlit, PolycyclicMonoid.elem_mul_pGen]; simp [encSt, hx, hj]
          | false =>
            have hlit : polyLiftWord (k := k) [x] = PolycyclicMonoid.qGen ⟨x.1, hx⟩ := by
              simp [polyLiftWord, polyLiftLit, hx, hx2]
            simp only [dyckStackStep, Bool.not_true, Bool.false_or, hx2, decide_true, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte]
            by_cases hxj : x.1 = j
            · have hfin : (⟨x.1, hx⟩ : Fin k) = ⟨j, hj⟩ := Fin.ext hxj
              simp only [hxj, decide_true, ↓reduceIte]
              refine ⟨(fun p hp ↦ hst_inv p (List.mem_cons_of_mem _ hp)), ?_⟩
              rw [hlit, hfin, PolycyclicMonoid.elem_mul_qGen_cons_eq]
            · have hfin : (⟨x.1, hx⟩ : Fin k) ≠ ⟨j, hj⟩ := fun h ↦ hxj (congrArg Fin.val h)
              simp only [hxj, decide_false, Bool.false_eq_true, ↓reduceIte]
              left; rw [hlit]; exact PolycyclicMonoid.elem_mul_qGen_cons_ne [] (encSt tl) hfin
  have h := hinv w hw
  cases hrun : dyckStackRun false (some []) w with
  | none =>
    rw [hrun] at h
    simp only [reduceCtorEq, false_iff]
    intro h1
    rcases h with h0 | ⟨u, v, hune, heq⟩
    · rw [h0, PolycyclicMonoid.zero_eq_zero, PolycyclicMonoid.one_eq_elem_nil] at h1; cases h1
    · rw [heq, PolycyclicMonoid.one_eq_elem_nil] at h1; cases h1; exact hune rfl
  | some st =>
    rw [hrun] at h
    rcases h with ⟨hst_inv, hpoly⟩
    rw [Option.some.injEq, hpoly, PolycyclicMonoid.one_eq_elem_nil]
    constructor
    · rintro rfl; rfl
    · intro heq
      cases st with
      | nil => rfl
      | cons hd tl =>
        have hhd := (hst_inv hd List.mem_cons_self).1
        simp only [encSt, List.filterMap_cons, hhd, ↓reduceDIte] at heq
        cases heq

/-! ### `0`-terminal `FinCFG` deciding identity-product walks in a single-generator digraph -/

/-- Single-generator walk relation on vertices using `edges : List (ℕ × ℕ × Option (ℕ × Bool))`. -/
inductive DyckWalk (edges : List (ℕ × ℕ × Option (ℕ × Bool))) :
    ℕ → ℕ → List (ℕ × Bool) → Prop
  | nil (p : ℕ) : DyckWalk edges p p []
  | cons_none {p p' q : ℕ} {w : List (ℕ × Bool)}
      (he : (p, p', none) ∈ edges) (hrest : DyckWalk edges p' q w) :
      DyckWalk edges p q w
  | cons_some {p p' q : ℕ} {x : ℕ × Bool} {w : List (ℕ × Bool)}
      (he : (p, p', some x) ∈ edges) (hrest : DyckWalk edges p' q w) :
      DyckWalk edges p q (x :: w)

/-- Concatenation of `DyckWalk`s. -/
theorem DyckWalk.trans {edges : List (ℕ × ℕ × Option (ℕ × Bool))} {p r q : ℕ}
    {w₁ w₂ : List (ℕ × Bool)} (h₁ : DyckWalk edges p r w₁) (h₂ : DyckWalk edges r q w₂) :
    DyckWalk edges p q (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons_none he _ ih => exact DyckWalk.cons_none he (ih h₂)
  | cons_some he _ ih => exact DyckWalk.cons_some he (ih h₂)

private lemma dyckStackRun_symm_wrap (symm : Bool) (x₀ x₁ : ℕ × Bool) (w : List (ℕ × Bool))
    (hmatch : x₁.1 = x₀.1 ∧ x₁.2 = !x₀.2 ∧ (symm || x₀.2) = true)
    (hw : dyckStackRun symm (some []) w = some []) :
    dyckStackRun symm (some []) (x₀ :: w ++ [x₁]) = some [] := by
  let k : ℕ := 1 + max x₀.1 (w.foldl (fun acc p ↦ max acc p.1) 0)
  have hx0 : x₀.1 < k := by dsimp only [k]; omega
  have hx1 : x₁.1 < k := by rw [hmatch.1]; exact hx0
  have hw_lt : ∀ p ∈ w, p.1 < k := by
    have hfold : ∀ (l : List (ℕ × Bool)) (acc : ℕ),
        acc ≤ l.foldl (fun a p ↦ max a p.1) acc ∧
        ∀ p ∈ l, p.1 ≤ l.foldl (fun a p ↦ max a p.1) acc := by
      intro l; induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
      | cons y rest ih =>
        intro acc; rcases ih (max acc y.1) with ⟨h1, h2⟩
        refine ⟨le_trans (le_max_left _ _) h1, fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 p hp'
    intro p hp; have := (hfold w 0).2 p hp; dsimp only [k]; omega
  have hall : ∀ p ∈ x₀ :: w ++ [x₁], p.1 < k := by
    intro p hp
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hw' | hp1
    · exact hx0
    · exact hw_lt p hw'
    · rcases hp1 with rfl | hnil
      · exact hx1
      · cases hnil
  cases symm with
  | true =>
    rw [dyckStackRun_true_iff_freeGroup (k := k) _ hall]
    have hwm : fgLiftWord (k := k) w = 1 := (dyckStackRun_true_iff_freeGroup w hw_lt).mp hw
    have hcat : x₀ :: w ++ [x₁] = [x₀] ++ w ++ [x₁] := rfl
    rw [hcat, fgLiftWord_append, fgLiftWord_append, hwm, mul_one]
    simp only [fgLiftWord, List.filterMap_cons, List.filterMap_nil, hx0, hx1, ↓reduceDIte]
    have hinv : (⟨x₁.1, hx1⟩ : Fin k) = ⟨x₀.1, hx0⟩ := Fin.ext hmatch.1
    rw [hinv, hmatch.2.1]
    cases x₀.2 <;> simp [FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of]
  | false =>
    rw [dyckStackRun_false_iff_poly (k := k) _ hall]
    have hwm : polyLiftWord (k := k) w = 1 := (dyckStackRun_false_iff_poly w hw_lt).mp hw
    have hcat : x₀ :: w ++ [x₁] = [x₀] ++ w ++ [x₁] := rfl
    rw [hcat, polyLiftWord_append, polyLiftWord_append, hwm, mul_one]
    have hx0b : x₀.2 = true := by simpa using hmatch.2.2
    have hx1b : x₁.2 = false := by rw [hmatch.2.1, hx0b]; rfl
    have hfin : (⟨x₁.1, hx1⟩ : Fin k) = ⟨x₀.1, hx0⟩ := Fin.ext hmatch.1
    simp only [polyLiftWord, List.map_singleton, List.prod_singleton, polyLiftLit, hx0, hx1,
      hx0b, hx1b, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, hfin]
    exact PolycyclicMonoid.pGen_mul_qGen_self _

private lemma dyckStackRun_concat (symm : Bool) (w₁ w₂ : List (ℕ × Bool))
    (h₁ : dyckStackRun symm (some []) w₁ = some [])
    (h₂ : dyckStackRun symm (some []) w₂ = some []) :
    dyckStackRun symm (some []) (w₁ ++ w₂) = some [] := by
  rw [dyckStackRun_append, h₁, h₂]

/-- Encode pair `(p, q)` with `p, q < N` as nonterminal `1 + p * N + q` (with `0` reserved for
the start symbol). -/
@[expose] def dyckPairNT (N p q : ℕ) : ℕ := 1 + p * N + q

/-- Construct a `0`-terminal `FinCFG` whose non-emptiness decides whether there is a walk in
`edges` (on vertices `< N`) from `start` to some `f ∈ accept` whose labels cancel to `some []`
under `dyckStackRun symm`. -/
@[expose] def dyckGraphCFG (symm : Bool) (N start : ℕ) (accept : List ℕ)
    (edges : List (ℕ × ℕ × Option (ℕ × Bool))) : FinCFG where
  numNT := N * N
  numT := 0
  initial := 0
  rules :=
    let startRules : List (ℕ × List (Bool × ℕ)) :=
      (accept.filter (· < N)).map fun qf ↦
        (0, [(true, dyckPairNT N (start % N) qf)])
    let reflRules : List (ℕ × List (Bool × ℕ)) :=
      (List.range N).map fun p ↦ (dyckPairNT N p p, [])
    let epsRules : List (ℕ × List (Bool × ℕ)) :=
      edges.flatMap fun e ↦
        if decide (e.1 < N) && decide (e.2.1 < N) && e.2.2.isNone then
          (List.range N).map fun q ↦
            (dyckPairNT N e.1 q, [(true, dyckPairNT N e.2.1 q)])
        else []
    let matchRules : List (ℕ × List (Bool × ℕ)) :=
      edges.flatMap fun e₁ ↦
        match e₁.2.2 with
        | none => []
        | some x₁ =>
          if decide (e₁.1 < N) && decide (e₁.2.1 < N) && (symm || x₁.2) then
            edges.flatMap fun e₂ ↦
              match e₂.2.2 with
              | none => []
              | some x₂ =>
                if decide (e₂.1 < N) && decide (e₂.2.1 < N) &&
                    decide (x₂.1 = x₁.1) && decide (x₂.2 = !x₁.2) then
                  [(dyckPairNT N e₁.1 e₂.2.1, [(true, dyckPairNT N e₁.2.1 e₂.1)])]
                else []
          else []
    let transRules : List (ℕ × List (Bool × ℕ)) :=
      (List.range N).flatMap fun p ↦
        (List.range N).flatMap fun q ↦
          (List.range N).map fun r ↦
            (dyckPairNT N p q, [(true, dyckPairNT N p r), (true, dyckPairNT N r q)])
    startRules ++ reflRules ++ epsRules ++ matchRules ++ transRules

private lemma dyckPairNT_lt {N p q : ℕ} (hp : p < N) (hq : q < N) :
    dyckPairNT N p q < N * N + 1 := by
  simp only [dyckPairNT]
  have hmul : (p + 1) * N ≤ N * N := Nat.mul_le_mul_right N hp
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private lemma dyckPairNT_inj {N p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : q₁ < N) (hq₂ : q₂ < N) (h : dyckPairNT N p₁ q₁ = dyckPairNT N p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  simp only [dyckPairNT] at h
  have h1 : N * p₁ + q₁ = N * p₂ + q₂ := by rw [Nat.mul_comm N p₁, Nat.mul_comm N p₂]; omega
  have hN : 0 < N := by omega
  have hdiv := congrArg (· / N) h1
  have hmod := congrArg (· % N) h1
  rw [Nat.mul_add_div hN, Nat.mul_add_div hN, Nat.div_eq_of_lt hq₁, Nat.div_eq_of_lt hq₂,
    add_zero, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at hmod
  exact ⟨hdiv, hmod⟩

private def encSymCfg {G : FinCFG} : Symbol (Fin G.numT) G.toCFG.NT → Bool × ℕ
  | .terminal a => (false, a.val)
  | .nonterminal A => (true, A.val)

private lemma map_encSymCfg_eq {G : FinCFG} (ss : List (Symbol (Fin G.numT) G.toCFG.NT)) :
    ss.map encSymCfg = ss.map FinCFG.encodeSym :=
  List.map_congr_left fun s _ ↦ by cases s <;> rfl

private lemma parseForest_one_nt {G : FinCFG} (h0 : G.numT = 0)
    {ss : List (Symbol (Fin G.numT) G.toCFG.NT)} (ch : ParseForest G.toCFG ss)
    {x : ℕ} (hmap : ss.map FinCFG.encodeSym = [(true, x)]) :
    ∃ (nt : G.toCFG.NT) (t1 : ParseTree G.toCFG (.nonterminal nt)),
      nt.val = x ∧ t1.size ≤ ch.size := by
  rw [← map_encSymCfg_eq] at hmap
  match ch, hmap with
  | .nil, hmap => simp at hmap
  | .cons t1 tl, hmap =>
    match tl, hmap with
    | .cons _ _, hmap => simp at hmap
    | .nil, hmap =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      match t1, hmap with
      | .leaf a, _ => exact Fin.elim0 (h0 ▸ a)
      | .node r1 hr1 ch1, hmap =>
        simp only [encSymCfg, Prod.mk.injEq, true_and] at hmap
        exact ⟨r1.input, .node r1 hr1 ch1, hmap, by simp⟩

private lemma parseForest_two_nt {G : FinCFG} (h0 : G.numT = 0)
    {ss : List (Symbol (Fin G.numT) G.toCFG.NT)} (ch : ParseForest G.toCFG ss)
    {x y : ℕ} (hmap : ss.map FinCFG.encodeSym = [(true, x), (true, y)]) :
    ∃ (n₁ n₂ : G.toCFG.NT) (t₁ : ParseTree G.toCFG (.nonterminal n₁))
      (t₂ : ParseTree G.toCFG (.nonterminal n₂)),
      n₁.val = x ∧ n₂.val = y ∧ t₁.size ≤ ch.size ∧ t₂.size ≤ ch.size := by
  rw [← map_encSymCfg_eq] at hmap
  match ch, hmap with
  | .nil, hmap => simp at hmap
  | .cons t1 tl, hmap =>
    match tl, hmap with
    | .nil, hmap => simp at hmap
    | .cons t2 tl2, hmap =>
      match tl2, hmap with
      | .cons _ _, hmap => simp at hmap
      | .nil, hmap =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
        match t1, t2, hmap with
        | .leaf a, _, _ => exact Fin.elim0 (h0 ▸ a)
        | _, .leaf a, _ => exact Fin.elim0 (h0 ▸ a)
        | .node r1 hr1 ch1, .node r2 hr2 ch2, ⟨hm1, hm2⟩ =>
          simp only [encSymCfg, Prod.mk.injEq, true_and] at hm1 hm2
          exact ⟨r1.input, r2.input, .node r1 hr1 ch1, .node r2 hr2 ch2, hm1, hm2,
            by simp; omega, by simp; omega⟩

private inductive ValidWalk (edges : List (ℕ × ℕ × Option (ℕ × Bool))) :
    ℕ → ℕ → List (ℕ × ℕ × Option (ℕ × Bool)) → Prop
  | nil (p : ℕ) : ValidWalk edges p p []
  | cons {p p' q : ℕ} {o : Option (ℕ × Bool)} {rest : List (ℕ × ℕ × Option (ℕ × Bool))}
      (he : (p, p', o) ∈ edges) (hrest : ValidWalk edges p' q rest) :
      ValidWalk edges p q ((p, p', o) :: rest)

private lemma ValidWalk.split_append {edges : List (ℕ × ℕ × Option (ℕ × Bool))} :
    ∀ {s₁ s₂ : List (ℕ × ℕ × Option (ℕ × Bool))} {p q : ℕ},
      ValidWalk edges p q (s₁ ++ s₂) →
      ∃ r, ValidWalk edges p r s₁ ∧ ValidWalk edges r q s₂
  | [], _, p, _, h => ⟨p, .nil p, h⟩
  | _ :: _, _, _, _, .cons he hrest =>
    let ⟨r, h1, h2⟩ := ValidWalk.split_append hrest
    ⟨r, .cons he h1, h2⟩

private lemma ValidWalk.of_dyckWalk {edges : List (ℕ × ℕ × Option (ℕ × Bool))}
    {p q : ℕ} {w : List (ℕ × Bool)} (h : DyckWalk edges p q w) :
    ∃ steps, ValidWalk edges p q steps ∧ steps.filterMap (fun e ↦ e.2.2) = w := by
  induction h with
  | nil p => exact ⟨[], .nil p, rfl⟩
  | cons_none he _ ih =>
    rcases ih with ⟨steps, hv, rfl⟩
    exact ⟨(_, _, none) :: steps, .cons he hv, rfl⟩
  | cons_some he _ ih =>
    rcases ih with ⟨steps, hv, rfl⟩
    exact ⟨(_, _, some _) :: steps, .cons he hv, rfl⟩

/-- Exact semantic correctness of `dyckGraphCFG`: non-emptiness iff there exists a walk from
`start % N` to some `qf ∈ accept` (`qf < N`) whose labels cancel to `some []`. -/
theorem dyckGraphCFG_nonempty_iff (symm : Bool) (N start : ℕ) (hN : 0 < N)
    (accept : List ℕ) (edges : List (ℕ × ℕ × Option (ℕ × Bool)))
    (hedges : ∀ e ∈ edges, e.1 < N ∧ e.2.1 < N) :
    (dyckGraphCFG symm N start accept edges).toCFG.language.Nonempty ↔
      ∃ qf ∈ accept, qf < N ∧ ∃ w, DyckWalk edges (start % N) qf w ∧
        dyckStackRun symm (some []) w = some [] := by
  let G := dyckGraphCFG symm N start accept edges
  have hG0 : G.numT = 0 := rfl
  have hsound : ∀ (sz : ℕ),
      ∀ {s : Symbol (Fin G.numT) G.toCFG.NT} (t : ParseTree G.toCFG s), t.size ≤ sz →
        match s with
        | .terminal a => Fin.elim0 a
        | .nonterminal nt =>
          (nt.val = 0 → ∃ qf ∈ accept, qf < N ∧
            ∃ w, DyckWalk edges (start % N) qf w ∧ dyckStackRun symm (some []) w = some []) ∧
          (∀ p q, p < N → q < N → nt.val = dyckPairNT N p q →
            ∃ w, DyckWalk edges p q w ∧ dyckStackRun symm (some []) w = some []) := by
    intro sz
    induction sz with
    | zero =>
      intro s t hs; match t, hs with | .leaf _, hs | .node _ _ _, hs => simp at hs
    | succ sz' ih =>
      intro s t hs
      match t, hs with
      | .leaf a, _ => exact Fin.elim0 a
      | .node r hr ch, hs =>
        have hch_sz : ch.size ≤ sz' := by simp only [ParseTree.size_node] at hs; omega
        have hraw : FinCFG.encodeRule r ∈ G.rules := (G.mem_toCFG_rules_iff r).mp hr
        simp only [G, dyckGraphCFG, List.mem_append] at hraw
        rcases hraw with (((hStart | hRefl) | hEps) | hMatch) | hTrans
        · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hStart
          rcases hStart with ⟨qf, ⟨hqf_acc, hqf_lt⟩, heq⟩
          have hrin : r.input.val = 0 := congrArg Prod.fst heq.symm
          have hrout : r.output.map FinCFG.encodeSym =
              [(true, dyckPairNT N (start % N) qf)] := congrArg Prod.snd heq.symm
          rcases parseForest_one_nt hG0 ch hrout with ⟨nt1, t1, hnt1, ht1_sz⟩
          have hres := (ih t1 (le_trans ht1_sz hch_sz)).2 (start % N) qf
            (Nat.mod_lt start hN) hqf_lt hnt1
          refine ⟨fun _ ↦ ⟨qf, hqf_acc, hqf_lt, hres⟩, fun p q _ _ hne ↦ by
            rw [hrin] at hne; simp only [dyckPairNT] at hne; omega⟩
        · simp only [List.mem_map, List.mem_range] at hRefl
          rcases hRefl with ⟨p₀, hp₀, heq⟩
          have hrin : r.input.val = dyckPairNT N p₀ p₀ := congrArg Prod.fst heq.symm
          refine ⟨fun h0 ↦ by rw [hrin] at h0; simp [dyckPairNT] at h0, fun p q _ hq hpeq ↦ ?_⟩
          rcases dyckPairNT_inj hq hp₀ (hpeq.symm.trans hrin) with ⟨rfl, rfl⟩
          exact ⟨[], DyckWalk.nil _, rfl⟩
        · simp only [List.mem_flatMap] at hEps
          rcases hEps with ⟨e, he_mem, hif⟩
          split_ifs at hif with hcond
          · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
            rcases hcond with ⟨⟨he1, he2⟩, hnone⟩
            simp only [List.mem_map, List.mem_range] at hif
            rcases hif with ⟨q₀, hq₀, heq⟩
            have hrin : r.input.val = dyckPairNT N e.1 q₀ := congrArg Prod.fst heq.symm
            have hrout : r.output.map FinCFG.encodeSym =
                [(true, dyckPairNT N e.2.1 q₀)] := congrArg Prod.snd heq.symm
            rcases parseForest_one_nt hG0 ch hrout with ⟨nt1, t1, hnt1, ht1_sz⟩
            rcases (ih t1 (le_trans ht1_sz hch_sz)).2 e.2.1 q₀ he2 hq₀ hnt1 with ⟨w, hw, hst⟩
            refine ⟨fun h0 ↦ by rw [hrin] at h0; simp [dyckPairNT] at h0,
              fun p q _ hq hpeq ↦ ?_⟩
            rcases dyckPairNT_inj hq hq₀ (hpeq.symm.trans hrin) with ⟨rfl, rfl⟩
            have he' : (e.1, e.2.1, none) ∈ edges := by
              rcases e with ⟨a, b, o⟩; simp only at hnone; subst hnone; exact he_mem
            exact ⟨w, DyckWalk.cons_none he' hw, hst⟩
          · cases hif
        · simp only [List.mem_flatMap] at hMatch
          rcases hMatch with ⟨e₁, he₁_mem, hm1⟩
          cases he1o : e₁.2.2 with
          | none => rw [he1o] at hm1; cases hm1
          | some x₁ =>
            simp only [he1o] at hm1
            split_ifs at hm1 with hc1
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
              rcases hc1 with ⟨⟨he1a, he1b⟩, hsym1⟩
              simp only [List.mem_flatMap] at hm1
              rcases hm1 with ⟨e₂, he₂_mem, hm2⟩
              cases he2o : e₂.2.2 with
              | none => rw [he2o] at hm2; cases hm2
              | some x₂ =>
                simp only [he2o] at hm2
                split_ifs at hm2 with hc2
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                  rcases hc2 with ⟨⟨⟨he2a, he2b⟩, hx21⟩, hx22⟩
                  simp only [List.mem_singleton] at hm2
                  have hrin : r.input.val = dyckPairNT N e₁.1 e₂.2.1 := congrArg Prod.fst hm2
                  have hrout : r.output.map FinCFG.encodeSym =
                      [(true, dyckPairNT N e₁.2.1 e₂.1)] := congrArg Prod.snd hm2
                  rcases parseForest_one_nt hG0 ch hrout with ⟨nt1, t1, hnt1, ht1_sz⟩
                  rcases (ih t1 (le_trans ht1_sz hch_sz)).2 e₁.2.1 e₂.1 he1b he2a hnt1 with
                    ⟨w, hw, hst⟩
                  refine ⟨fun h0 ↦ by rw [hrin] at h0; simp [dyckPairNT] at h0,
                    fun p q _ hq hpeq ↦ ?_⟩
                  rcases dyckPairNT_inj hq he2b (hpeq.symm.trans hrin) with ⟨rfl, rfl⟩
                  have he₁' : (e₁.1, e₁.2.1, some x₁) ∈ edges := by
                    rcases e₁ with ⟨a, b, o⟩; simp only at he1o; subst he1o; exact he₁_mem
                  have he₂' : (e₂.1, e₂.2.1, some x₂) ∈ edges := by
                    rcases e₂ with ⟨a, b, o⟩; simp only at he2o; subst he2o; exact he₂_mem
                  refine ⟨x₁ :: w ++ [x₂],
                    DyckWalk.cons_some he₁' (hw.trans (DyckWalk.cons_some he₂' (.nil _))),
                    dyckStackRun_symm_wrap symm x₁ x₂ w ⟨hx21, hx22, hsym1⟩ hst⟩
                · cases hm2
            · cases hm1
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hTrans
          rcases hTrans with ⟨p₀, hp₀, q₀, hq₀, r₀, hr₀, heq⟩
          have hrin : r.input.val = dyckPairNT N p₀ q₀ := congrArg Prod.fst heq.symm
          have hrout : r.output.map FinCFG.encodeSym =
              [(true, dyckPairNT N p₀ r₀), (true, dyckPairNT N r₀ q₀)] :=
            congrArg Prod.snd heq.symm
          rcases parseForest_two_nt hG0 ch hrout with ⟨n₁, n₂, t₁, t₂, hn₁, hn₂, ht₁, ht₂⟩
          rcases (ih t₁ (le_trans ht₁ hch_sz)).2 p₀ r₀ hp₀ hr₀ hn₁ with ⟨w₁, hw₁, hst₁⟩
          rcases (ih t₂ (le_trans ht₂ hch_sz)).2 r₀ q₀ hr₀ hq₀ hn₂ with ⟨w₂, hw₂, hst₂⟩
          refine ⟨fun h0 ↦ by rw [hrin] at h0; simp [dyckPairNT] at h0,
            fun p q _ hq hpeq ↦ ?_⟩
          rcases dyckPairNT_inj hq hq₀ (hpeq.symm.trans hrin) with ⟨rfl, rfl⟩
          exact ⟨w₁ ++ w₂, hw₁.trans hw₂, dyckStackRun_concat symm w₁ w₂ hst₁ hst₂⟩
  have hrule_mem : ∀ (lhs : ℕ) (rhs : List ℕ) (hlhs : lhs < N * N + 1)
      (hrhs : ∀ x ∈ rhs, x < N * N + 1),
      (lhs, rhs.map (true, ·)) ∈ G.rules →
      G.toCFG.Produces [Symbol.nonterminal ⟨lhs, hlhs⟩]
        (rhs.pmap (fun x hx ↦ Symbol.nonterminal ⟨x, hx⟩) hrhs) := by
    intro lhs rhs hlhs hrhs hmem
    let r : ContextFreeRule (Fin G.numT) G.toCFG.NT :=
      ⟨⟨lhs, hlhs⟩, rhs.pmap (fun x hx ↦ Symbol.nonterminal ⟨x, hx⟩) hrhs⟩
    have henc : FinCFG.encodeRule r = (lhs, rhs.map (true, ·)) := by
      refine Prod.ext rfl ?_
      change (rhs.pmap (fun x hx ↦ Symbol.nonterminal ⟨x, hx⟩) hrhs).map FinCFG.encodeSym = _
      clear hmem hlhs r
      induction rhs with
      | nil => rfl
      | cons a bs ih =>
        simp [List.pmap, FinCFG.encodeSym_nonterminal,
          ih (fun x hx ↦ hrhs x (List.mem_cons_of_mem _ hx))]
    exact ⟨r, (G.mem_toCFG_rules_iff r).mpr (henc ▸ hmem), ContextFreeRule.Rewrites.input_output⟩
  have hcomp_step : ∀ (m : ℕ) (steps : List (ℕ × ℕ × Option (ℕ × Bool))),
      steps.length = m →
      ∀ (p q : ℕ) (hp : p < N) (hq : q < N),
        ValidWalk edges p q steps →
        dyckStackRun symm (some []) (steps.filterMap fun e ↦ e.2.2) = some [] →
        G.toCFG.Derives [Symbol.nonterminal ⟨dyckPairNT N p q, dyckPairNT_lt hp hq⟩] [] := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro steps hlen p q hp hq hv hrun
      cases hv with
      | nil _ =>
        have hr_mem : (dyckPairNT N p p, ([] : List (Bool × ℕ))) ∈ G.rules := by
          simp only [G, dyckGraphCFG, List.mem_append, List.mem_map, List.mem_range]
          left; left; left; right; exact ⟨p, hp, rfl⟩
        exact Relation.ReflTransGen.single (hrule_mem (dyckPairNT N p p) []
          (dyckPairNT_lt hp hp) (fun _ h ↦ by cases h) hr_mem)
      | @cons _ p' _ o rest he₀ hrest =>
        have hp'_lt : p' < N := (hedges _ he₀).2
        cases o with
        | none =>
          have h1 : (dyckPairNT N p q, [(true, dyckPairNT N p' q)]) ∈ G.rules := by
            simp only [G, dyckGraphCFG, List.mem_append, List.mem_flatMap]
            left; left; right
            refine ⟨(p, p', none), he₀, ?_⟩
            simp only [hp, hp'_lt, Option.isNone_none, decide_true, Bool.and_self,
              ↓reduceIte, List.mem_map, List.mem_range]
            exact ⟨q, hq, rfl⟩
          have hprod := hrule_mem (dyckPairNT N p q) [dyckPairNT N p' q]
            (dyckPairNT_lt hp hq)
            (fun x hx ↦ by
              simp only [List.mem_singleton] at hx; subst hx; exact dyckPairNT_lt hp'_lt hq)
            h1
          have hrest_run :
              dyckStackRun symm (some []) (rest.filterMap fun e ↦ e.2.2) = some [] := by
            simpa [List.filterMap_cons] using hrun
          have hrest_der := ih rest.length (by simp only [List.length_cons] at hlen; omega) rest rfl
            p' q hp'_lt hq hrest hrest_run
          exact Relation.ReflTransGen.head hprod hrest_der
        | some x₀ =>
          have hrest_ne : rest ≠ [] := by
            rintro rfl
            simp only [List.filterMap_cons, List.filterMap_nil, dyckStackRun_cons,
              dyckStackRun_nil, dyckStackStep] at hrun
            split_ifs at hrun; cases hrun
          rcases (⟨rest.dropLast, rest.getLast hrest_ne,
            (List.dropLast_append_getLast hrest_ne).symm⟩ : ∃ mid eL, rest = mid ++ [eL]) with
            ⟨mid, eL, rfl⟩
          rcases ValidWalk.split_append hrest with ⟨rL, hmid_v, heL_v⟩
          cases heL_v with
          | @cons _ q' _ oL restL heL hnil =>
            cases hnil
            have hrL_lt : rL < N := (hedges _ heL).1
            cases oL with
            | none =>
              have htrans_mem : (dyckPairNT N p q,
                  [(true, dyckPairNT N p rL), (true, dyckPairNT N rL q)]) ∈ G.rules := by
                simp only [G, dyckGraphCFG, List.mem_append, List.mem_flatMap, List.mem_map,
                  List.mem_range]
                right; exact ⟨p, hp, q, hq, rL, hrL_lt, rfl⟩
              have hprod := hrule_mem (dyckPairNT N p q) [dyckPairNT N p rL, dyckPairNT N rL q]
                (dyckPairNT_lt hp hq)
                (fun x hx ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact dyckPairNT_lt hp hrL_lt
                  · simp only [List.mem_singleton] at hx'; subst hx'; exact dyckPairNT_lt hrL_lt hq)
                htrans_mem
              have hpre_v : ValidWalk edges p rL ((p, p', some x₀) :: mid) := .cons he₀ hmid_v
              have hpre_run : dyckStackRun symm (some [])
                  (((p, p', some x₀) :: mid).filterMap fun e ↦ e.2.2) = some [] := by
                simpa [List.filterMap_cons, List.filterMap_append] using hrun
              have hpre_len : ((p, p', some x₀) :: mid).length < m := by
                simp only [List.length_cons, List.length_append] at hlen ⊢
                omega
              have hpre_der := ih _ hpre_len _ rfl p rL hp hrL_lt hpre_v hpre_run
              have heps_mem : (dyckPairNT N rL q, [(true, dyckPairNT N q q)]) ∈ G.rules := by
                simp only [G, dyckGraphCFG, List.mem_append, List.mem_flatMap]
                left; left; right
                refine ⟨(rL, q, none), heL, ?_⟩
                simp only [hrL_lt, hq, Option.isNone_none, decide_true, Bool.and_self,
                  ↓reduceIte, List.mem_map, List.mem_range]
                exact ⟨q, hq, rfl⟩
              have heps_prod := hrule_mem (dyckPairNT N rL q) [dyckPairNT N q q]
                (dyckPairNT_lt hrL_lt hq)
                (fun x hx ↦ by
                  simp only [List.mem_singleton] at hx; subst hx; exact dyckPairNT_lt hq hq)
                heps_mem
              have hrefl_mem : (dyckPairNT N q q, ([] : List (Bool × ℕ))) ∈ G.rules := by
                simp only [G, dyckGraphCFG, List.mem_append, List.mem_map, List.mem_range]
                left; left; left; right; exact ⟨q, hq, rfl⟩
              have hrefl_prod := hrule_mem (dyckPairNT N q q) [] (dyckPairNT_lt hq hq)
                (fun _ h ↦ by cases h) hrefl_mem
              have hsuf_der : G.toCFG.Derives [Symbol.nonterminal ⟨dyckPairNT N rL q,
                  dyckPairNT_lt hrL_lt hq⟩] [] :=
                Relation.ReflTransGen.head heps_prod (Relation.ReflTransGen.single hrefl_prod)
              have hcomb := (hpre_der.append_right
                [Symbol.nonterminal ⟨dyckPairNT N rL q, dyckPairNT_lt hrL_lt hq⟩]).trans hsuf_der
              exact Relation.ReflTransGen.head hprod hcomb
            | some xL =>
              let full := (p, p', some x₀) :: (mid ++ [(rL, q, some xL)])
              have hfull_v : ValidWalk edges p q full := .cons he₀ hrest
              by_cases hsplit : ∃ k, 1 ≤ k ∧ k < full.length ∧
                  dyckStackRun symm (some []) ((full.take k).filterMap fun e ↦ e.2.2) = some []
              · rcases hsplit with ⟨k, hk1, hkm, hkrun⟩
                let pre := full.take k
                let suf := full.drop k
                have hcat : pre ++ suf = full := List.take_append_drop k full
                rcases ValidWalk.split_append (hcat.symm ▸ hfull_v) with ⟨rV, hpre_v, hsuf_v⟩
                have hrV_lt : rV < N := by
                  generalize hsuf_eq : suf = s at hsuf_v
                  cases hsuf_v with
                  | nil _ => exact hq
                  | cons he _ => exact (hedges _ he).1
                have htrans_mem : (dyckPairNT N p q,
                    [(true, dyckPairNT N p rV), (true, dyckPairNT N rV q)]) ∈ G.rules := by
                  simp only [G, dyckGraphCFG, List.mem_append, List.mem_flatMap, List.mem_map,
                    List.mem_range]
                  right; exact ⟨p, hp, q, hq, rV, hrV_lt, rfl⟩
                have hprod := hrule_mem (dyckPairNT N p q) [dyckPairNT N p rV, dyckPairNT N rV q]
                  (dyckPairNT_lt hp hq)
                  (fun x hx ↦ by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact dyckPairNT_lt hp hrV_lt
                    · simp only [List.mem_singleton] at hx'; subst hx'
                      exact dyckPairNT_lt hrV_lt hq)
                  htrans_mem
                have hpre_len : pre.length < m := by
                  have : pre.length = k := List.length_take_of_le (by omega)
                  have hf : full.length = m := hlen
                  omega
                have hsuf_len : suf.length < m := by
                  have : suf.length = full.length - k := List.length_drop
                  have hf : full.length = m := hlen
                  omega
                have hsuf_run : dyckStackRun symm (some [])
                    (suf.filterMap fun e ↦ e.2.2) = some [] := by
                  have hr2 : dyckStackRun symm (some [])
                      ((pre ++ suf).filterMap fun e ↦ e.2.2) = some [] := hcat.symm ▸ hrun
                  rw [List.filterMap_append, dyckStackRun_append, hkrun] at hr2
                  exact hr2
                have hpre_der := ih pre.length hpre_len pre rfl p rV hp hrV_lt hpre_v hkrun
                have hsuf_der := ih suf.length hsuf_len suf rfl rV q hrV_lt hq hsuf_v hsuf_run
                have hcomb := (hpre_der.append_right
                  [Symbol.nonterminal ⟨dyckPairNT N rV q, dyckPairNT_lt hrV_lt hq⟩]).trans hsuf_der
                exact Relation.ReflTransGen.head hprod hcomb
              · push Not at hsplit
                have hsym0 : (symm || x₀.2) = true := by
                  by_contra hf
                  have hf' : (symm || x₀.2) = false := Bool.eq_false_iff.mpr hf
                  simp only [List.filterMap_cons, dyckStackRun_cons, dyckStackStep,
                    hf', Bool.false_eq_true, ↓reduceIte, dyckStackRun_none] at hrun
                  cases hrun
                let wMid := mid.filterMap fun e ↦ e.2.2
                have hrun_mid : dyckStackRun symm (dyckStackRun symm (some [x₀]) wMid) [xL] =
                    some [] := by
                  have h1 : full.filterMap (fun e ↦ e.2.2) = x₀ :: wMid ++ [xL] := by
                    simp [full, wMid, List.filterMap_append]
                  have h2 : dyckStackRun symm (some []) (x₀ :: wMid ++ [xL]) = some [] := h1 ▸ hrun
                  simp only [List.cons_append, dyckStackRun_cons, dyckStackStep, hsym0, ↓reduceIte,
                    dyckStackRun_append] at h2
                  exact h2
                have hpeel_hyp : ∀ t ≤ wMid.length,
                    dyckStackRun symm (some ([] ++ [x₀])) (wMid.take t) ≠ some [] ∧
                    dyckStackRun symm (some ([] ++ [x₀])) (wMid.take t) ≠ none := by
                  intro t ht
                  have hpref_none : dyckStackRun symm (some [x₀]) (wMid.take t) ≠ none := by
                    intro hnone
                    have hcat : wMid.take t ++ wMid.drop t = wMid := List.take_append_drop t wMid
                    rw [← hcat, dyckStackRun_append, hnone, dyckStackRun_none,
                      dyckStackRun_none] at hrun_mid
                    cases hrun_mid
                  refine ⟨?_, by simpa using hpref_none⟩
                  have hex_k : ∃ j ≤ mid.length,
                      (mid.take j).filterMap (fun e ↦ e.2.2) = wMid.take t := by
                    clear hsplit hrun_mid hpref_none hmid_v hfull_v hrest hlen hrun hrest_ne
                    induction mid generalizing t with
                    | nil =>
                      have ht0 : t = 0 := by simpa [wMid] using ht
                      subst ht0; exact ⟨0, le_rfl, rfl⟩
                    | cons m₀ ms ihm =>
                      cases hm₀ : m₀.2.2 with
                      | none =>
                        have ht' : t ≤ (ms.filterMap fun e ↦ e.2.2).length := by
                          simpa [wMid, List.filterMap_cons, hm₀] using ht
                        rcases ihm t ht' with ⟨j, hj, heq⟩
                        exact ⟨j + 1, Nat.succ_le_succ hj, by
                          simpa [wMid, List.take_succ_cons, List.filterMap_cons, hm₀] using heq⟩
                      | some y =>
                        cases t with
                        | zero => exact ⟨0, Nat.zero_le _, rfl⟩
                        | succ t' =>
                          have ht' : t' ≤ (ms.filterMap fun e ↦ e.2.2).length := by
                            simpa [wMid, List.filterMap_cons, hm₀] using ht
                          rcases ihm t' ht' with ⟨j, hj, heq⟩
                          exact ⟨j + 1, Nat.succ_le_succ hj, by
                            simpa [wMid, List.take_succ_cons, List.filterMap_cons, hm₀] using
                              congrArg (y :: ·) heq⟩
                  rcases hex_k with ⟨j, hj, htake⟩
                  intro hzero
                  have hk_lt : j + 1 < full.length := by simp [full]; omega
                  have hfk : (full.take (j + 1)).filterMap (fun e ↦ e.2.2) = x₀ :: wMid.take t := by
                    have h1 : full.take (j + 1) = (p, p', some x₀) :: mid.take j := by
                      simp [full, List.take_succ_cons, List.take_append_of_le_length hj]
                    rw [h1, List.filterMap_cons, htake]
                  have hrun_k : dyckStackRun symm (some [])
                      ((full.take (j + 1)).filterMap fun e ↦ e.2.2) = some [] := by
                    simp only [hfk, dyckStackRun_cons, dyckStackStep, hsym0, ↓reduceIte]
                    simpa using hzero
                  exact hsplit (j + 1) (by omega) hk_lt hrun_k
                rcases dyckStackRun_peel_bot symm x₀ wMid [] hpeel_hyp with ⟨u, hu1, hu2⟩
                simp only [List.nil_append] at hu1
                rw [hu1, dyckStackRun_cons, dyckStackRun_nil] at hrun_mid
                have hu_nil : u = [] := by
                  cases u with
                  | nil => rfl
                  | cons a as =>
                    simp only [List.cons_append, dyckStackStep] at hrun_mid
                    split_ifs at hrun_mid
                    · cases as <;> simp at hrun_mid
                    · simp at hrun_mid
                subst hu_nil
                simp only [List.nil_append, dyckStackStep] at hrun_mid
                split_ifs at hrun_mid with hmatch hpush2
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                  have hmatch_mem : (dyckPairNT N p q,
                      [(true, dyckPairNT N p' rL)]) ∈ G.rules := by
                    simp only [G, dyckGraphCFG, List.mem_append, List.mem_flatMap]
                    left; right
                    refine ⟨(p, p', some x₀), he₀, ?_⟩
                    simp only [hp, hp'_lt, hsym0, decide_true, Bool.and_self, ↓reduceIte,
                      List.mem_flatMap]
                    refine ⟨(rL, q, some xL), heL, ?_⟩
                    simp only [hrL_lt, hq, hmatch.1.1, hmatch.1.2, decide_true,
                      Bool.and_self, ↓reduceIte, List.mem_singleton]
                  have hprod := hrule_mem (dyckPairNT N p q) [dyckPairNT N p' rL]
                    (dyckPairNT_lt hp hq)
                    (fun x hx ↦ by
                      simp only [List.mem_singleton] at hx; subst hx
                      exact dyckPairNT_lt hp'_lt hrL_lt)
                    hmatch_mem
                  have hmid_len_lt : mid.length < m := by
                    simp only [List.length_cons, List.length_append] at hlen
                    omega
                  have hmid_der := ih mid.length hmid_len_lt mid rfl p' rL hp'_lt hrL_lt hmid_v hu2
                  exact Relation.ReflTransGen.head hprod hmid_der
                · simp at hrun_mid
  constructor
  · rintro ⟨w, hw⟩
    rcases derives_iff_exists_cfgDeriv.mp hw with ⟨_, hd⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, _, _⟩
    exact (hsound t.size t le_rfl).1 rfl
  · rintro ⟨qf, hqf_acc, hqf_lt, w, hwalk, hrun⟩
    rcases ValidWalk.of_dyckWalk hwalk with ⟨steps, hv, hfm⟩
    have hder := hcomp_step steps.length steps rfl (start % N) qf (Nat.mod_lt start hN) hqf_lt
      hv (hfm.symm ▸ hrun)
    have hst_mem : (0, [(true, dyckPairNT N (start % N) qf)]) ∈ G.rules := by
      simp only [G, dyckGraphCFG, List.mem_append, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      left; left; left; left; exact ⟨qf, ⟨hqf_acc, hqf_lt⟩, rfl⟩
    have hst_prod := hrule_mem 0 [dyckPairNT N (start % N) qf] (Nat.zero_lt_succ _)
      (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx
        exact dyckPairNT_lt (Nat.mod_lt start hN) hqf_lt)
      hst_mem
    refine ⟨[], ?_⟩
    exact Relation.ReflTransGen.head hst_prod hder

end Papers.arxiv_2309_02749
