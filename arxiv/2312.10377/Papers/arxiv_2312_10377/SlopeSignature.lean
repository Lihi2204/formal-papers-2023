module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumin Huang, Sergey Kitaev, Artem Pyatkin,
   "An embedding technique in the study of word-representabiliy of graphs", arXiv:2312.10377 (v1),
   https://arxiv.org/abs/2312.10377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10377.PrelimsAndSP

/-!
# Gap-Word Binary Slope Signature and Shift-Form Transitions

This module formalizes the binary slope signature $\tau$ on gap-word vertices $A^n_m(k)$ and the
word-form shift-transition lemmas used in the homomorphism constructions for $S_m(n, k)$ from Sumin
Huang, Sergey Kitaev, and Artem Pyatkin, "An embedding technique in the study of
word-representabiliy of graphs" (`arXiv:2312.10377v1`), under standard Lean axioms.

## Main declarations

- **Gap-word binary slope signature $\tau$**: `gapWordSign`, `gapWordSign_def`,
  `gapWordSign_getElem`, `isIncGapWord_iff_forall_gapWordSign_eq_one`,
  `isDecGapWord_iff_forall_gapWordSign_eq_zero`, `isIncGapWord_iff_isEOne_gapWordSign`,
  `isDecGapWord_iff_isEZero_gapWordSign`, `isIncGapWord_iff_isOOne_gapWordSign`,
  `isDecGapWord_iff_isOZero_gapWordSign`.
- **De Bruijn shift compatibility of $\tau$**: `deBruijnAdj_gapWordSign_of_deBruijnAdj`,
  `tau_adj_cases`, `gapWordSign_eq_drop_snoc_of_deBruijnAdj`,
  `gapWordSign_eq_cons_dropLast_of_deBruijnAdj`.
- **Binary shift-form transition lemmas**: `isOOne_shift_right`, `isOOne_shift_left`,
  `isOZero_shift_right`, `isOZero_shift_left`, `odd_oZero_oOne_aZero_shift_right`,
  `odd_oZero_oOne_aZero_shift_left`, `odd_oOne_oZero_aOne_shift_right`,
  `odd_oOne_oZero_aOne_shift_left`, `odd_oZero_eOne_bZero_shift_right`,
  `odd_oZero_eOne_bZero_shift_left`, `odd_oOne_eZero_bOne_shift_right`,
  `odd_oOne_eZero_bOne_shift_left`.

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 4.3 (`\label{lemo2n}`): `gapWordSign`, `isIncGapWord_iff_forall_gapWordSign_eq_one`,
  `isDecGapWord_iff_forall_gapWordSign_eq_zero`, `isIncGapWord_iff_isEOne_gapWordSign`,
  `isDecGapWord_iff_isEZero_gapWordSign`, `tau_adj_cases`.
- Section 4.4 (`\label{even-Sec}`, `\label{leme2n}`, `\label{lemma-final}`):
  `isIncGapWord_iff_isOOne_gapWordSign`, `isDecGapWord_iff_isOZero_gapWordSign`,
  `deBruijnAdj_gapWordSign_of_deBruijnAdj`, `gapWordSign_eq_drop_snoc_of_deBruijnAdj`,
  `gapWordSign_eq_cons_dropLast_of_deBruijnAdj`, and the binary shift-form transition lemmas
  `isOOne_shift_*`, `isOZero_shift_*`, `odd_oZero_oOne_aZero_shift_*`,
  `odd_oOne_oZero_aOne_shift_*`, `odd_oZero_eOne_bZero_shift_*`, and
  `odd_oOne_eZero_bOne_shift_*`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

open SimpleGraph

/-! ### 1. Gap-Word Binary Slope Signature -/

section GapWordSignAPI

/-- Binary slope signature `τ(u)` of a gap-word vertex `u : GapWordVertex m n k`, recording `0` at
strictly decreasing steps and `1` otherwise. -/
def gapWordSign {m n k : ℕ} (u : GapWordVertex m n k) : DeBruijnVertex (Fin 2) (n - 1) :=
  DeBruijnVertex.mk (List.ofFn fun i : Fin (n - 1) ↦
    if u.1.val[i.1]'(by rw [u.1.length_val]; omega) >
        u.1.val[i.1 + 1]'(by rw [u.1.length_val]; omega)
    then (0 : Fin 2) else 1) List.length_ofFn

/-- Definitional unfolding of `gapWordSign`. -/
lemma gapWordSign_def {m n k : ℕ} (u : GapWordVertex m n k) :
    gapWordSign u = DeBruijnVertex.mk (List.ofFn fun i : Fin (n - 1) ↦
      if u.1.val[i.1]'(by rw [u.1.length_val]; omega) >
          u.1.val[i.1 + 1]'(by rw [u.1.length_val]; omega)
      then (0 : Fin 2) else 1) List.length_ofFn := rfl

/-- Entrywise characterization of `gapWordSign u` at index `i < n - 1`. -/
@[simp, grind =]
lemma gapWordSign_getElem {m n k : ℕ} (u : GapWordVertex m n k) {i : ℕ} (hi : i < n - 1) :
    (gapWordSign u).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) =
      if u.1.val[i]'(by rw [u.1.length_val]; omega) >
          u.1.val[i + 1]'(by rw [u.1.length_val]; omega)
      then 0 else 1 := by simp [gapWordSign]

private lemma gapWordSign_getElem_eq_zero_iff {m n k : ℕ} (hm : 1 ≤ m) (u : GapWordVertex m n k)
    {i : ℕ} (hi : i < n - 1) :
    (gapWordSign u).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) = 0 ↔
      (u.1.val[i + 1]'(by rw [u.1.length_val]; omega)).val + m ≤
        (u.1.val[i]'(by rw [u.1.length_val]; omega)).val := by
  rw [gapWordSign_getElem u hi]
  have hgap := (isGapWord_iff.mp u.2) i (by rw [u.1.length_val]; omega)
  split_ifs with h
  · have hlt : (u.1.val[i + 1]'(by rw [u.1.length_val]; omega)).val <
        (u.1.val[i]'(by rw [u.1.length_val]; omega)).val := h
    exact ⟨fun _ ↦ hgap.elim (fun h1 ↦ by omega) id, fun _ ↦ rfl⟩
  · have hle : (u.1.val[i]'(by rw [u.1.length_val]; omega)).val ≤
        (u.1.val[i + 1]'(by rw [u.1.length_val]; omega)).val := not_lt.mp h
    exact ⟨fun h0 ↦ absurd h0 (by decide), fun hmle ↦ by omega⟩

private lemma gapWordSign_getElem_eq_one_iff {m n k : ℕ} (hm : 1 ≤ m) (u : GapWordVertex m n k)
    {i : ℕ} (hi : i < n - 1) :
    (gapWordSign u).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) = 1 ↔
      (u.1.val[i]'(by rw [u.1.length_val]; omega)).val + m ≤
        (u.1.val[i + 1]'(by rw [u.1.length_val]; omega)).val := by
  rw [gapWordSign_getElem u hi]
  have hgap := (isGapWord_iff.mp u.2) i (by rw [u.1.length_val]; omega)
  split_ifs with h
  · have hlt : (u.1.val[i + 1]'(by rw [u.1.length_val]; omega)).val <
        (u.1.val[i]'(by rw [u.1.length_val]; omega)).val := h
    exact ⟨fun h1 ↦ absurd h1 (by decide), fun hmle ↦ by omega⟩
  · have hle : (u.1.val[i]'(by rw [u.1.length_val]; omega)).val ≤
        (u.1.val[i + 1]'(by rw [u.1.length_val]; omega)).val := not_lt.mp h
    exact ⟨fun _ ↦ hgap.elim id (fun h2 ↦ by omega), fun _ ↦ rfl⟩

/-- For `1 ≤ m`, a gap-word vertex `u` is increasing if and only if every entry of `gapWordSign u`
equals `1`. -/
theorem isIncGapWord_iff_forall_gapWordSign_eq_one {m n k : ℕ} (hm : 1 ≤ m)
    (u : GapWordVertex m n k) : IsIncGapWord m u.1.val ↔ ∀ x ∈ (gapWordSign u).val, x = 1 := by
  rw [isIncGapWord_iff, List.forall_mem_iff_getElem]
  simp only [DeBruijnVertex.length_val, u.1.length_val]
  exact ⟨fun h i hi ↦ (gapWordSign_getElem_eq_one_iff hm u hi).mpr (h i (by omega)),
    fun h i hi ↦ (gapWordSign_getElem_eq_one_iff hm u (by omega)).mp (h i (by omega))⟩

/-- For `1 ≤ m`, a gap-word vertex `u` is decreasing if and only if every entry of `gapWordSign u`
equals `0`. -/
theorem isDecGapWord_iff_forall_gapWordSign_eq_zero {m n k : ℕ} (hm : 1 ≤ m)
    (u : GapWordVertex m n k) : IsDecGapWord m u.1.val ↔ ∀ x ∈ (gapWordSign u).val, x = 0 := by
  rw [isDecGapWord_iff, List.forall_mem_iff_getElem]
  simp only [DeBruijnVertex.length_val, u.1.length_val]
  exact ⟨fun h i hi ↦ (gapWordSign_getElem_eq_zero_iff hm u hi).mpr (h i (by omega)),
    fun h i hi ↦ (gapWordSign_getElem_eq_zero_iff hm u (by omega)).mp (h i (by omega))⟩

/-- For `1 ≤ m` and odd `n ≥ 3`, `u` is an increasing `m`-gap word if and only if `gapWordSign u`
has form `e₁`. -/
theorem isIncGapWord_iff_isEOne_gapWordSign {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ho : Odd n)
    (u : GapWordVertex m n k) : IsIncGapWord m u.1.val ↔ IsEOne (gapWordSign u).val := by
  rw [isIncGapWord_iff_forall_gapWordSign_eq_one hm u, isEOne_iff, DeBruijnVertex.length_val]
  rw [Nat.odd_iff] at ho; exact ⟨fun h ↦ ⟨by omega, by rw [Nat.even_iff]; omega, h⟩, fun h ↦ h.2.2⟩

/-- For `1 ≤ m` and odd `n ≥ 3`, `u` is a decreasing `m`-gap word if and only if `gapWordSign u`
has form `e₀`. -/
theorem isDecGapWord_iff_isEZero_gapWordSign {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ho : Odd n)
    (u : GapWordVertex m n k) : IsDecGapWord m u.1.val ↔ IsEZero (gapWordSign u).val := by
  rw [isDecGapWord_iff_forall_gapWordSign_eq_zero hm u, isEZero_iff, DeBruijnVertex.length_val]
  rw [Nat.odd_iff] at ho; exact ⟨fun h ↦ ⟨by omega, by rw [Nat.even_iff]; omega, h⟩, fun h ↦ h.2.2⟩

/-- For `1 ≤ m` and even `n ≥ 2`, `u` is an increasing `m`-gap word if and only if `gapWordSign u`
has form `o₁`. -/
theorem isIncGapWord_iff_isOOne_gapWordSign {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (he : Even n)
    (u : GapWordVertex m n k) : IsIncGapWord m u.1.val ↔ IsOOne (gapWordSign u).val := by
  rw [isIncGapWord_iff_forall_gapWordSign_eq_one hm u, isOOne_iff, DeBruijnVertex.length_val]
  rw [Nat.even_iff] at he; exact ⟨fun h ↦ ⟨by rw [Nat.odd_iff]; omega, h⟩, fun h ↦ h.2⟩

/-- For `1 ≤ m` and even `n ≥ 2`, `u` is a decreasing `m`-gap word if and only if `gapWordSign u`
has form `o₀`. -/
theorem isDecGapWord_iff_isOZero_gapWordSign {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (he : Even n)
    (u : GapWordVertex m n k) : IsDecGapWord m u.1.val ↔ IsOZero (gapWordSign u).val := by
  rw [isDecGapWord_iff_forall_gapWordSign_eq_zero hm u, isOZero_iff, DeBruijnVertex.length_val]
  rw [Nat.even_iff] at he; exact ⟨fun h ↦ ⟨by rw [Nat.odd_iff]; omega, h⟩, fun h ↦ h.2⟩

private lemma deBruijnAdj_val_eq_drop_snoc {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {u v : DeBruijnVertex α k} (h : DeBruijnAdj u v) :
    v.val = u.val.drop 1 ++ [v.val[k - 1]'(by rw [v.length_val]; omega)] := by
  rw [deBruijnAdj_iff_drop_eq_take hk] at h
  have hv_split := (List.take_append_drop (k - 1) v.val).symm
  have hdrop : v.val.drop (k - 1) = [v.val[k - 1]'(by rw [v.length_val]; omega)] := by
    apply List.ext_getElem (by simp [v.length_val]; omega)
    intro i _ hi2; have hi0 : i = 0 := by simp at hi2; omega
    subst hi0; simp
  conv_lhs => rw [hv_split, ← h, hdrop]

private lemma deBruijnAdj_val_eq_cons_dropLast {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {u v : DeBruijnVertex α k} (h : DeBruijnAdj u v) :
    u.val = (u.val[0]'(by rw [u.length_val]; omega)) :: v.val.dropLast := by
  rw [deBruijnAdj_iff_drop_eq_take hk] at h
  have hu_split : u.val = (u.val[0]'(by rw [u.length_val]; omega)) :: u.val.drop 1 := by
    simpa using List.drop_eq_getElem_cons (by rw [u.length_val]; omega : 0 < u.val.length)
  have hdl : v.val.take (k - 1) = v.val.dropLast := by rw [List.dropLast_eq_take, v.length_val]
  conv_lhs => rw [hu_split, h, hdl]

/-- For `2 ≤ n`, `gapWordSign` preserves directed de Bruijn shift arcs on gap-word vertices. -/
lemma deBruijnAdj_gapWordSign_of_deBruijnAdj {m n k : ℕ} (hn : 2 ≤ n)
    {u v : GapWordVertex m n k} (h : DeBruijnAdj u.1 v.1) :
    DeBruijnAdj (gapWordSign u) (gapWordSign v) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)]
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h
  apply List.ext_getElem (by simp [DeBruijnVertex.length_val])
  intro i hi1 _
  have hi' : i + 1 < n - 1 := by
    simp only [List.length_drop, DeBruijnVertex.length_val] at hi1; omega
  have hdrop : ((gapWordSign u).val.drop 1)[i]'hi1 =
      (gapWordSign u).val[i + 1]'(by rw [DeBruijnVertex.length_val]; exact hi') := by
    rw [List.getElem_drop]; congr 1; omega
  rw [hdrop, List.getElem_take, gapWordSign_getElem u hi', gapWordSign_getElem v (by omega)]
  have hidx : ∀ j, (hj : j < n - 1) →
      u.1.val[j + 1]'(by rw [u.1.length_val]; omega) =
        v.1.val[j]'(by rw [v.1.length_val]; omega) := fun j hj ↦ by
    have hg := congrArg (fun l : List (Fin k) ↦ l[j]?) h
    have hl1 : j < (u.1.val.drop 1).length := by simp [u.1.length_val]; omega
    have hl2 : j < (v.1.val.take (n - 1)).length := by simp [v.1.length_val]; omega
    simp only [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
      List.getElem_drop, List.getElem_take, Option.some.injEq] at hg
    exact (by congr 1; omega : u.1.val[j + 1]'(by rw [u.1.length_val]; omega) =
      u.1.val[1 + j]'(by rw [u.1.length_val]; omega)).trans hg
  rw [hidx i (by omega), hidx (i + 1) hi']

/-- Adjacency transition dichotomy in $S_m(n, k)$ together with induced de Bruijn shift arcs on
`gapWordSign`. -/
theorem tau_adj_cases {m n k : ℕ} (hn : 2 ≤ n) {u v : GapWordVertex m n k}
    (hadj : (subSimplifiedDeBruijnGraph m n k).Adj u v) :
    (DeBruijnAdj u.1 v.1 ∧ DeBruijnAdj (gapWordSign u) (gapWordSign v)) ∨
      (DeBruijnAdj v.1 u.1 ∧ DeBruijnAdj (gapWordSign v) (gapWordSign u)) := by
  rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
  exact hadj.2.elim (fun h ↦ .inl ⟨h, deBruijnAdj_gapWordSign_of_deBruijnAdj hn h⟩)
    (fun h ↦ .inr ⟨h, deBruijnAdj_gapWordSign_of_deBruijnAdj hn h⟩)

/-- Forward shift decomposition of `(gapWordSign v).val` along a de Bruijn arc `u → v`. -/
lemma gapWordSign_eq_drop_snoc_of_deBruijnAdj {m n k : ℕ} (hn : 2 ≤ n)
    {u v : GapWordVertex m n k} (h : DeBruijnAdj u.1 v.1) :
    (gapWordSign v).val = (gapWordSign u).val.drop 1 ++
      [(gapWordSign v).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega)] := by
  simpa only [show n - 1 - 1 = n - 2 by omega] using
    deBruijnAdj_val_eq_drop_snoc (by omega : 1 ≤ n - 1)
      (deBruijnAdj_gapWordSign_of_deBruijnAdj hn h)

/-- Backward shift decomposition of `(gapWordSign u).val` along a de Bruijn arc `u → v`. -/
lemma gapWordSign_eq_cons_dropLast_of_deBruijnAdj {m n k : ℕ} (hn : 2 ≤ n)
    {u v : GapWordVertex m n k} (h : DeBruijnAdj u.1 v.1) :
    (gapWordSign u).val =
      (gapWordSign u).val[0]'(by rw [DeBruijnVertex.length_val]; omega) ::
        (gapWordSign v).val.dropLast :=
  deBruijnAdj_val_eq_cons_dropLast (by omega : 1 ≤ n - 1)
    (deBruijnAdj_gapWordSign_of_deBruijnAdj hn h)

/-! ### 2. Binary Shift-Form Transition Lemmas -/

section ShiftFormTransitions

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma isOOne_singleton_one : IsOOne [1] := ⟨by decide, fun _ hx ↦ by simpa using hx⟩
private lemma isOZero_singleton_zero : IsOZero [0] := ⟨by decide, fun _ hx ↦ by simpa using hx⟩

private lemma eq_of_all_eq {α : Type*} {a : α} {u v : List α} (hlen : u.length = v.length)
    (hu : ∀ x ∈ u, x = a) (hv : ∀ x ∈ v, x = a) : u = v :=
  List.ext_getElem hlen fun _ hi1 hi2 ↦
    (hu _ (List.getElem_mem hi1)).trans (hv _ (List.getElem_mem hi2)).symm

private lemma isConst_cons {a : Fin 2} {w : List (Fin 2)} (hw : ∀ x ∈ w, x = a) :
    ∀ x ∈ a :: w, x = a := fun _ hx ↦ (List.mem_cons.mp hx).elim id (hw _)

private lemma isConst_snoc {a : Fin 2} {w : List (Fin 2)} (hw : ∀ x ∈ w, x = a) :
    ∀ x ∈ w ++ [a], x = a := fun _ hx ↦ (List.mem_append.mp hx).elim (hw _) (by simpa using ·)

private lemma drop_one_append_of_ne_nil {α : Type*} {u v : List α} (hu : u ≠ []) :
    (u ++ v).drop 1 = u.drop 1 ++ v := by
  cases u with | nil => exact absurd rfl hu | cons _ _ => simp

private def flipBit (a : Fin 2) : Fin 2 := 1 - a
private def flipWord (w : List (Fin 2)) : List (Fin 2) := w.map flipBit
private lemma flipBit_flipBit (a : Fin 2) : flipBit (flipBit a) = a := by fin_cases a <;> decide
private lemma flipBit_eq_zero_iff (b : Fin 2) : flipBit b = 0 ↔ b = 1 := by fin_cases b <;> decide
private lemma flipBit_eq_one_iff (b : Fin 2) : flipBit b = 1 ↔ b = 0 := by fin_cases b <;> decide
private lemma flipWord_flipWord (w : List (Fin 2)) : flipWord (flipWord w) = w := by
  simp [flipWord, List.map_map, Function.comp_def, flipBit_flipBit]
private lemma flipWord_length (w : List (Fin 2)) : (flipWord w).length = w.length :=
  List.length_map _
private lemma flipWord_append (u v : List (Fin 2)) :
    flipWord (u ++ v) = flipWord u ++ flipWord v := List.map_append
private lemma flipWord_cons (a : Fin 2) (w : List (Fin 2)) :
    flipWord (a :: w) = flipBit a :: flipWord w := rfl
private lemma flipWord_singleton (a : Fin 2) : flipWord [a] = [flipBit a] := rfl
private lemma flipWord_drop (k : ℕ) (w : List (Fin 2)) :
    flipWord (w.drop k) = (flipWord w).drop k := by simp [flipWord]
private lemma flipWord_dropLast (w : List (Fin 2)) :
    flipWord w.dropLast = (flipWord w).dropLast := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, flipWord_length]; simp [flipWord]
private lemma forall_flipWord {a : Fin 2} {w : List (Fin 2)} :
    (∀ x ∈ flipWord w, x = flipBit a) ↔ ∀ x ∈ w, x = a := by
  simp only [flipWord, List.mem_map]
  exact ⟨fun h x hx ↦
      flipBit_flipBit x ▸ flipBit_flipBit a ▸ congrArg flipBit (h _ ⟨x, hx, rfl⟩),
    fun h _ ⟨x, hx, heq⟩ ↦ heq ▸ congrArg flipBit (h x hx)⟩
private lemma isEOne_flipWord {w : List (Fin 2)} : IsEOne (flipWord w) ↔ IsEZero w := by
  simp only [isEOne_iff, isEZero_iff, flipWord_length]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_flipWord (a := 0)))
private lemma isEZero_flipWord {w : List (Fin 2)} : IsEZero (flipWord w) ↔ IsEOne w := by
  rw [← isEOne_flipWord, flipWord_flipWord]
private lemma isOOne_flipWord {w : List (Fin 2)} : IsOOne (flipWord w) ↔ IsOZero w := by
  simp only [isOOne_iff, isOZero_iff, flipWord_length]
  exact and_congr Iff.rfl (forall_flipWord (a := 0))
private lemma isOZero_flipWord {w : List (Fin 2)} : IsOZero (flipWord w) ↔ IsOOne w := by
  rw [← isOOne_flipWord, flipWord_flipWord]
private lemma isAOne_flipWord {w : List (Fin 2)} : IsAOne (flipWord w) ↔ IsAZero w := by
  cases w with | nil => simp [flipWord] | cons a _ => rcases fin_two_cases a with rfl | rfl <;>
    simp [flipWord, flipBit]
private lemma isAZero_flipWord {w : List (Fin 2)} : IsAZero (flipWord w) ↔ IsAOne w := by
  rw [← isAOne_flipWord, flipWord_flipWord]
private lemma isBOne_flipWord {w : List (Fin 2)} : IsBOne (flipWord w) ↔ IsBZero w := by
  rw [isBOne_iff, isBZero_iff, isAOne_flipWord, flipWord, List.map_eq_nil_iff]
private lemma isBZero_flipWord {w : List (Fin 2)} : IsBZero (flipWord w) ↔ IsBOne w := by
  rw [← isBOne_flipWord, flipWord_flipWord]
private lemma wordSeq_flipWord {P Q P' Q' : List (Fin 2) → Prop}
    (hP : ∀ u, P (flipWord u) ↔ P' u) (hQ : ∀ v, Q (flipWord v) ↔ Q' v)
    {w : List (Fin 2)} : WordSeq P Q (flipWord w) ↔ WordSeq P' Q' w :=
  ⟨fun ⟨u, v, heq, hu, hv⟩ ↦ ⟨flipWord u, flipWord v,
      by have := congrArg flipWord heq; simpa [flipWord_flipWord, flipWord_append] using this,
      (hP _).mp (by simpa [flipWord_flipWord] using hu),
      (hQ _).mp (by simpa [flipWord_flipWord] using hv)⟩,
   fun ⟨u, v, heq, hu, hv⟩ ↦
      ⟨flipWord u, flipWord v, by rw [heq, flipWord_append], (hP u).mpr hu, (hQ v).mpr hv⟩⟩
private lemma wordSeq_flipWord_iff {P Q P' Q' : List (Fin 2) → Prop}
    (hP : ∀ u, P u ↔ P' (flipWord u)) (hQ : ∀ v, Q v ↔ Q' (flipWord v))
    {w : List (Fin 2)} : WordSeq P Q w ↔ WordSeq P' Q' (flipWord w) :=
  ⟨fun ⟨u, v, heq, hu, hv⟩ ↦
      ⟨flipWord u, flipWord v, by rw [heq, flipWord_append], (hP u).mp hu, (hQ v).mp hv⟩,
   fun ⟨u, v, heq, hu, hv⟩ ↦ ⟨flipWord u, flipWord v,
      by have := congrArg flipWord heq; simpa [flipWord_flipWord, flipWord_append] using this,
      (hP _).mpr (by simpa [flipWord_flipWord] using hu),
      (hQ _).mpr (by simpa [flipWord_flipWord] using hv)⟩⟩

private lemma isOOne_cons_one_of_isEOne {w : List (Fin 2)} (h : IsEOne w) : IsOOne (1 :: w) :=
  ⟨by rw [List.length_cons, Nat.odd_iff]; have := Nat.even_iff.mp h.2.1; omega, isConst_cons h.2.2⟩
private lemma isEZero_cons_zero_of_isOZero {w : List (Fin 2)} (h : IsOZero w) : IsEZero (0 :: w) :=
  ⟨by simp, by rw [List.length_cons, Nat.even_iff]; have := Nat.odd_iff.mp h.1; omega,
    isConst_cons h.2⟩
private lemma isOOne_snoc_one_of_isEOne {w : List (Fin 2)} (h : IsEOne w) : IsOOne (w ++ [1]) :=
  ⟨by simp only [List.length_append, List.length_singleton, Nat.odd_iff]
      have := Nat.even_iff.mp h.2.1; omega, isConst_snoc h.2.2⟩
private lemma isEOne_or_nil_drop_one_of_isOOne {w : List (Fin 2)} (h : IsOOne w) :
    IsEOne (w.drop 1) ∨ w.drop 1 = [] := by
  by_cases hlen : w.length = 1
  · right; rw [List.drop_eq_nil_iff]; omega
  · left; have := h.length_pos; have := Nat.odd_iff.mp h.1
    exact ⟨by simp; omega, by rw [List.length_drop, Nat.even_iff]; omega,
      fun x hx ↦ h.2 x (List.mem_of_mem_drop hx)⟩
private lemma isEZero_or_nil_drop_one_of_isOZero {w : List (Fin 2)} (h : IsOZero w) :
    IsEZero (w.drop 1) ∨ w.drop 1 = [] := by
  have h' := isEOne_or_nil_drop_one_of_isOOne (isOOne_flipWord.mpr h)
  rw [← flipWord_drop] at h'
  exact h'.elim (fun h1 ↦ .inl (isEOne_flipWord.mp h1))
    (fun h1 ↦ .inr (by have h2 := congrArg flipWord h1; rwa [flipWord_flipWord] at h2))
private lemma isOOne_dropLast_of_isEOne {w : List (Fin 2)} (h : IsEOne w) : IsOOne w.dropLast :=
  ⟨by rw [List.length_dropLast, Nat.odd_iff]
      have := h.length_pos; have := Nat.even_iff.mp h.2.1; omega,
    fun x hx ↦ h.2.2 x (List.dropLast_subset w hx)⟩

private lemma flipWord_shift_right_eq {w : List (Fin 2)} {b : Fin 2}
    (h : (flipWord w).drop 1 ++ [flipBit b] = flipWord w) : w.drop 1 ++ [b] = w := by
  rw [← flipWord_drop, ← flipWord_singleton b, ← flipWord_append] at h
  have := congrArg flipWord h; simpa [flipWord_flipWord] using this
private lemma flipWord_shift_left_eq {w : List (Fin 2)} {a : Fin 2}
    (h : flipBit a :: (flipWord w).dropLast = flipWord w) : a :: w.dropLast = w := by
  rw [← flipWord_dropLast, ← flipWord_cons a] at h
  have := congrArg flipWord h; simpa [flipWord_flipWord] using this
private lemma odd_oOne_oZero_aOne_flip {w : List (Fin 2)} :
    WordSeq IsOOne (WordSeq IsOZero IsAOne) w ↔
      WordSeq IsOZero (WordSeq IsOOne IsAZero) (flipWord w) :=
  wordSeq_flipWord_iff (fun _ ↦ isOZero_flipWord.symm)
    (fun _ ↦ wordSeq_flipWord_iff (fun _ ↦ isOOne_flipWord.symm) (fun _ ↦ isAZero_flipWord.symm))
private lemma odd_oOne_eZero_bOne_flip {w : List (Fin 2)} :
    WordSeq IsOOne (WordSeq IsEZero IsBOne) w ↔
      WordSeq IsOZero (WordSeq IsEOne IsBZero) (flipWord w) :=
  wordSeq_flipWord_iff (fun _ ↦ isOZero_flipWord.symm)
    (fun _ ↦ wordSeq_flipWord_iff (fun _ ↦ isEOne_flipWord.symm) (fun _ ↦ isBZero_flipWord.symm))

/-- Right-shifting a word of form `o₁` of length at least `3` by appending `b` either reproduces
`w` with `b = 1` or produces a word of form `e₁ o₀` with `b = 0`. -/
lemma isOOne_shift_right {w : List (Fin 2)} (hw : IsOOne w) (hlen : 3 ≤ w.length) (b : Fin 2) :
    (b = 1 ∧ w.drop 1 ++ [b] = w ∧ IsOOne (w.drop 1 ++ [b])) ∨
      (b = 0 ∧ WordSeq IsEOne IsOZero (w.drop 1 ++ [b])) := by
  have hdrop : IsEOne (w.drop 1) := (isEOne_or_nil_drop_one_of_isOOne hw).elim id fun hnil ↦ by
    have := congrArg List.length hnil; simp at this; omega
  rcases fin_two_cases b with rfl | rfl
  · exact .inr ⟨rfl, w.drop 1, [0], rfl, hdrop, isOZero_singleton_zero⟩
  · have h1 := isOOne_snoc_one_of_isEOne hdrop
    exact .inl ⟨rfl, eq_of_all_eq (by simp; omega) h1.2 hw.2, h1⟩

/-- Left-shifting a word of form `o₁` of length at least `3` by prepending `a` either reproduces
`w` with `a = 1` or produces a word of form `o₀ e₁` with `a = 0`. -/
lemma isOOne_shift_left {w : List (Fin 2)} (hw : IsOOne w) (hlen : 3 ≤ w.length) (a : Fin 2) :
    (a = 1 ∧ a :: w.dropLast = w ∧ IsOOne (a :: w.dropLast)) ∨
      (a = 0 ∧ WordSeq IsOZero IsEOne (a :: w.dropLast)) := by
  have := Nat.odd_iff.mp hw.1
  have hdrop : IsEOne w.dropLast := ⟨by rw [List.length_dropLast]; omega,
    by rw [List.length_dropLast, Nat.even_iff]; omega,
    fun x hx ↦ hw.2 x (List.dropLast_subset w hx)⟩
  rcases fin_two_cases a with rfl | rfl
  · exact .inr ⟨rfl, [0], w.dropLast, rfl, isOZero_singleton_zero, hdrop⟩
  · have h1 := isOOne_cons_one_of_isEOne hdrop
    exact .inl ⟨rfl, eq_of_all_eq (by simp [List.length_dropLast]; omega) h1.2 hw.2, h1⟩

/-- Right-shifting a word of form `o₀` of length at least `3` by appending `b` either reproduces
`w` with `b = 0` or produces a word of form `e₀ o₁` with `b = 1`. -/
lemma isOZero_shift_right {w : List (Fin 2)} (hw : IsOZero w) (hlen : 3 ≤ w.length) (b : Fin 2) :
    (b = 0 ∧ w.drop 1 ++ [b] = w ∧ IsOZero (w.drop 1 ++ [b])) ∨
      (b = 1 ∧ WordSeq IsEZero IsOOne (w.drop 1 ++ [b])) := by
  rcases isOOne_shift_right (isOOne_flipWord.mpr hw) (by simpa [flipWord_length] using hlen)
      (flipBit b) with ⟨hb, heq, h1⟩ | ⟨hb, h1⟩
  · obtain rfl : b = 0 := (flipBit_eq_one_iff b).mp hb
    exact .inl ⟨rfl, flipWord_shift_right_eq heq,
      isOOne_flipWord.mp (by rwa [flipWord_append, flipWord_drop, flipWord_singleton])⟩
  · obtain rfl : b = 1 := (flipBit_eq_zero_iff b).mp hb
    rw [← flipWord_drop, ← flipWord_singleton 1, ← flipWord_append] at h1
    exact .inr ⟨rfl, (wordSeq_flipWord (fun _ ↦ isEOne_flipWord)
      (fun _ ↦ isOZero_flipWord)).mp h1⟩

/-- Left-shifting a word of form `o₀` of length at least `3` by prepending `a` either reproduces
`w` with `a = 0` or produces a word of form `o₁ e₀` with `a = 1`. -/
lemma isOZero_shift_left {w : List (Fin 2)} (hw : IsOZero w) (hlen : 3 ≤ w.length) (a : Fin 2) :
    (a = 0 ∧ a :: w.dropLast = w ∧ IsOZero (a :: w.dropLast)) ∨
      (a = 1 ∧ WordSeq IsOOne IsEZero (a :: w.dropLast)) := by
  rcases isOOne_shift_left (isOOne_flipWord.mpr hw) (by simpa [flipWord_length] using hlen)
      (flipBit a) with ⟨ha, heq, h1⟩ | ⟨ha, h1⟩
  · obtain rfl : a = 0 := (flipBit_eq_one_iff a).mp ha
    exact .inl ⟨rfl, flipWord_shift_left_eq heq,
      isOOne_flipWord.mp (by rwa [flipWord_cons, flipWord_dropLast])⟩
  · obtain rfl : a = 1 := (flipBit_eq_zero_iff a).mp ha
    rw [← flipWord_dropLast, ← flipWord_cons 1] at h1
    exact .inr ⟨rfl, (wordSeq_flipWord (fun _ ↦ isOZero_flipWord)
      (fun _ ↦ isEOne_flipWord)).mp h1⟩

/-- Right-shifting an odd-length word of form `o₀ o₁ a₀` produces `e₀ a₁`, `o₁ o₀ a₁`, or
`o₁ e₀ b₁`. -/
lemma odd_oZero_oOne_aZero_shift_right {w : List (Fin 2)} (ho : Odd w.length)
    (hw : WordSeq IsOZero (WordSeq IsOOne IsAZero) w) (b : Fin 2) :
    WordSeq IsEZero IsAOne (w.drop 1 ++ [b]) ∨
      WordSeq IsOOne (WordSeq IsOZero IsAOne) (w.drop 1 ++ [b]) ∨
      WordSeq IsOOne (WordSeq IsEZero IsBOne) (w.drop 1 ++ [b]) := by
  obtain ⟨u, vs, rfl, hu, v, s, rfl, hv, hs⟩ := hw
  rw [drop_one_append_of_ne_nil hu.ne_nil, List.append_assoc, List.append_assoc]
  rcases isEZero_or_nil_drop_one_of_isOZero hu with hu' | hu'
  · exact .inl ⟨u.drop 1, v ++ (s ++ [b]), rfl, hu', isAOne_append_left hv.isAOne⟩
  · right
    have hu1 : u.length = 1 := by
      have := congrArg List.length hu'; simp at this; have := hu.length_pos; omega
    have hsb_even : Even (s ++ [b]).length := by
      simp only [List.length_append, List.length_singleton] at ho ⊢
      rw [Nat.odd_iff] at ho; have := Nat.odd_iff.mp hv.1; rw [Nat.even_iff]; omega
    rw [hu', List.nil_append]
    obtain ⟨u₂, r, hsb_eq, hu₂_pos, hu₂_all, hr⟩ :=
      split_leading_run (a := 0) (isAZero_append_left hs)
    have hur_even : Even (u₂ ++ r).length := hsb_eq ▸ hsb_even
    rw [List.length_append] at hur_even
    rcases Nat.even_or_odd u₂.length with hu₂e | hu₂o
    · refine .inr ⟨v, s ++ [b], rfl, hv, u₂, r, hsb_eq, ⟨hu₂_pos, hu₂e, hu₂_all⟩, ?_⟩
      exact hr.imp id fun ⟨c, hc, hhd⟩ ↦ by rcases fin_two_cases c with rfl | rfl <;> simp_all
    · rcases hr with rfl | ⟨c, hc, hhd⟩
      · rw [List.length_nil, Nat.add_zero, Nat.even_iff] at hur_even
        have := Nat.odd_iff.mp hu₂o; omega
      · have hc1 : c = 1 := by rcases fin_two_cases c with rfl | rfl <;> simp_all
        subst hc1
        exact .inl ⟨v, s ++ [b], rfl, hv, u₂, r, hsb_eq, ⟨hu₂o, hu₂_all⟩, hhd⟩

/-- Left-shifting a word of form `o₀ o₁ a₀` produces `e₀ a₁` or `o₁ o₀ a₁`. -/
lemma odd_oZero_oOne_aZero_shift_left {w : List (Fin 2)}
    (hw : WordSeq IsOZero (WordSeq IsOOne IsAZero) w) (a : Fin 2) :
    WordSeq IsEZero IsAOne (a :: w.dropLast) ∨
      WordSeq IsOOne (WordSeq IsOZero IsAOne) (a :: w.dropLast) := by
  obtain ⟨u, vs, rfl, hu, v, s, rfl, hv, hs⟩ := hw
  rw [List.dropLast_append_of_ne_nil (by simp [hs.ne_nil]),
    List.dropLast_append_of_ne_nil hs.ne_nil]
  have hva : IsAOne (v ++ s.dropLast) := isAOne_append_left hv.isAOne
  rcases fin_two_cases a with rfl | rfl
  · exact .inl ⟨0 :: u, v ++ s.dropLast, rfl, isEZero_cons_zero_of_isOZero hu, hva⟩
  · exact .inr ⟨[1], u ++ (v ++ s.dropLast), rfl, isOOne_singleton_one,
      ⟨u, v ++ s.dropLast, rfl, hu, hva⟩⟩

/-- Right-shifting an odd-length word of form `o₁ o₀ a₁` produces `e₁ a₀`, `o₀ o₁ a₀`, or
`o₀ e₁ b₀`. -/
lemma odd_oOne_oZero_aOne_shift_right {w : List (Fin 2)} (ho : Odd w.length)
    (hw : WordSeq IsOOne (WordSeq IsOZero IsAOne) w) (b : Fin 2) :
    WordSeq IsEOne IsAZero (w.drop 1 ++ [b]) ∨
      WordSeq IsOZero (WordSeq IsOOne IsAZero) (w.drop 1 ++ [b]) ∨
      WordSeq IsOZero (WordSeq IsEOne IsBZero) (w.drop 1 ++ [b]) := by
  rcases odd_oZero_oOne_aZero_shift_right (by simpa [flipWord_length] using ho)
      (odd_oOne_oZero_aOne_flip.mp hw) (flipBit b) with h1 | h2 | h3 <;>
    rw [← flipWord_drop, ← flipWord_singleton, ← flipWord_append] at *
  · exact .inl ((wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isAOne_flipWord)).mp h1)
  · exact .inr (.inl ((wordSeq_flipWord (fun _ ↦ isOOne_flipWord)
      (fun _ ↦ wordSeq_flipWord (fun _ ↦ isOZero_flipWord) (fun _ ↦ isAOne_flipWord))).mp h2))
  · exact .inr (.inr ((wordSeq_flipWord (fun _ ↦ isOOne_flipWord)
      (fun _ ↦ wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isBOne_flipWord))).mp h3))

/-- Left-shifting a word of form `o₁ o₀ a₁` produces `e₁ a₀` or `o₀ o₁ a₀`. -/
lemma odd_oOne_oZero_aOne_shift_left {w : List (Fin 2)}
    (hw : WordSeq IsOOne (WordSeq IsOZero IsAOne) w) (a : Fin 2) :
    WordSeq IsEOne IsAZero (a :: w.dropLast) ∨
      WordSeq IsOZero (WordSeq IsOOne IsAZero) (a :: w.dropLast) := by
  rcases odd_oZero_oOne_aZero_shift_left (odd_oOne_oZero_aOne_flip.mp hw) (flipBit a) with
      h1 | h2 <;> rw [← flipWord_dropLast, ← flipWord_cons] at *
  · exact .inl ((wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isAOne_flipWord)).mp h1)
  · exact .inr ((wordSeq_flipWord (fun _ ↦ isOOne_flipWord)
      (fun _ ↦ wordSeq_flipWord (fun _ ↦ isOZero_flipWord) (fun _ ↦ isAOne_flipWord))).mp h2)

/-- Right-shifting a word of form `o₀ e₁ b₀` produces `e₀ a₁`, `e₁ a₀`, or `o₁`. -/
lemma odd_oZero_eOne_bZero_shift_right {w : List (Fin 2)}
    (hw : WordSeq IsOZero (WordSeq IsEOne IsBZero) w) (b : Fin 2) :
    WordSeq IsEZero IsAOne (w.drop 1 ++ [b]) ∨
      WordSeq IsEOne IsAZero (w.drop 1 ++ [b]) ∨ IsOOne (w.drop 1 ++ [b]) := by
  obtain ⟨u, vs, rfl, hu, v, s, rfl, hv, hs⟩ := hw
  rw [drop_one_append_of_ne_nil hu.ne_nil, List.append_assoc, List.append_assoc]
  rcases isEZero_or_nil_drop_one_of_isOZero hu with hu' | hu'
  · exact .inl ⟨u.drop 1, v ++ (s ++ [b]), rfl, hu', isAOne_append_left hv.isAOne⟩
  · right; rw [hu', List.nil_append]; rcases hs with rfl | hs0
    · rcases fin_two_cases b with rfl | rfl
      · exact .inl ⟨v, [0], rfl, hv, rfl⟩
      · exact .inr (isOOne_snoc_one_of_isEOne hv)
    · exact .inl ⟨v, s ++ [b], rfl, hv, isAZero_append_left hs0⟩

/-- Left-shifting a word of form `o₀ e₁ b₀` produces `e₀ a₁` or `o₁ o₀ a₁`. -/
lemma odd_oZero_eOne_bZero_shift_left {w : List (Fin 2)}
    (hw : WordSeq IsOZero (WordSeq IsEOne IsBZero) w) (a : Fin 2) :
    WordSeq IsEZero IsAOne (a :: w.dropLast) ∨
      WordSeq IsOOne (WordSeq IsOZero IsAOne) (a :: w.dropLast) := by
  obtain ⟨u, vs, rfl, hu, v, s, rfl, hv, hs⟩ := hw
  rw [List.dropLast_append_of_ne_nil (by simp [hv.ne_nil])]
  have hvs_a : IsAOne (v ++ s).dropLast := by
    rcases hs with rfl | hs0
    · rw [List.append_nil]; exact (isOOne_dropLast_of_isEOne hv).isAOne
    · rw [List.dropLast_append_of_ne_nil hs0.ne_nil]; exact isAOne_append_left hv.isAOne
  rcases fin_two_cases a with rfl | rfl
  · exact .inl ⟨0 :: u, (v ++ s).dropLast, rfl, isEZero_cons_zero_of_isOZero hu, hvs_a⟩
  · exact .inr ⟨[1], u ++ (v ++ s).dropLast, rfl, isOOne_singleton_one,
      ⟨u, (v ++ s).dropLast, rfl, hu, hvs_a⟩⟩

/-- Right-shifting a word of form `o₁ e₀ b₁` produces `e₁ a₀`, `e₀ a₁`, or `o₀`. -/
lemma odd_oOne_eZero_bOne_shift_right {w : List (Fin 2)}
    (hw : WordSeq IsOOne (WordSeq IsEZero IsBOne) w) (b : Fin 2) :
    WordSeq IsEOne IsAZero (w.drop 1 ++ [b]) ∨
      WordSeq IsEZero IsAOne (w.drop 1 ++ [b]) ∨ IsOZero (w.drop 1 ++ [b]) := by
  rcases odd_oZero_eOne_bZero_shift_right (odd_oOne_eZero_bOne_flip.mp hw) (flipBit b) with
      h1 | h2 | h3 <;> rw [← flipWord_drop, ← flipWord_singleton, ← flipWord_append] at *
  · exact .inl ((wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isAOne_flipWord)).mp h1)
  · exact .inr (.inl ((wordSeq_flipWord (fun _ ↦ isEOne_flipWord)
      (fun _ ↦ isAZero_flipWord)).mp h2))
  · exact .inr (.inr (isOOne_flipWord.mp h3))

/-- Left-shifting a word of form `o₁ e₀ b₁` produces `e₁ a₀` or `o₀ o₁ a₀`. -/
lemma odd_oOne_eZero_bOne_shift_left {w : List (Fin 2)}
    (hw : WordSeq IsOOne (WordSeq IsEZero IsBOne) w) (a : Fin 2) :
    WordSeq IsEOne IsAZero (a :: w.dropLast) ∨
      WordSeq IsOZero (WordSeq IsOOne IsAZero) (a :: w.dropLast) := by
  rcases odd_oZero_eOne_bZero_shift_left (odd_oOne_eZero_bOne_flip.mp hw) (flipBit a) with
      h1 | h2 <;> rw [← flipWord_dropLast, ← flipWord_cons] at *
  · exact .inl ((wordSeq_flipWord (fun _ ↦ isEZero_flipWord) (fun _ ↦ isAOne_flipWord)).mp h1)
  · exact .inr ((wordSeq_flipWord (fun _ ↦ isOOne_flipWord)
      (fun _ ↦ wordSeq_flipWord (fun _ ↦ isOZero_flipWord) (fun _ ↦ isAOne_flipWord))).mp h2)

end ShiftFormTransitions

end GapWordSignAPI

end Papers.arxiv_2312_10377
