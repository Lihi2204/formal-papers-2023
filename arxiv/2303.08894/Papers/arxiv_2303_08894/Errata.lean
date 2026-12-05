module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Flores, Angelo Taranto, Eric Bond,
   Yakir Forman, "A Formalization of Operads in Coq", arXiv:2303.08894,
   https://arxiv.org/abs/2303.08894. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08894.TypeOperadLaws

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Source Discrepancies Verification and Repaired Statements

This module provides machine-checked counterexamples on `typeOperad.{0}` and repaired statements
for the source discrepancies identified in `CALCO23PaperArXiv.tex`
(`arXiv:2303.08894v1`):

1. **Definition 3 item 3 (`\label{defoperad2}`, line 302)**: Left unity is written as
   `1_d ∘_1 α = α` under 0-based list indexing; for the unary sequence `[d]` of length `1`,
   index `1` fails the index bound `1 < 1` (`errata_leftUnit_index_out_of_bounds`) and produces
   `[d] •_1 c = [d] ++ c ≠ c` (`errata_leftUnit_list_mismatch`). The valid 0-based index is `0`
   (`1_d ∘_0 α = α`, exemplified in `errata_leftUnit_repaired_example`).
2. **Note 8 item 3 (`\label{operadnote1}`, line 389)**: The text writes "if `\und c` has length
   `n`, `1 ≤ n`, `i < n`, and the `n`th entry of `\und c` is `c_i`". Index `n = c.length` is always
   out of bounds (`errata_note8_nth_out_of_bounds`, `errata_note8_nth_default_witness`), whereas
   the `i`-th entry is well-defined and default-independent for `i < c.length`
   (`errata_note8_ith_in_bounds`, `errata_note8_ith_eq_getElem`).
3. **Note 10 (`\label{operadnote2}`, line 414)**: In horizontal associativity, the text writes
   `β : O(c_i; \und b)`, `γ : O(b_j; \und a)` (copied from vertical associativity) instead of
   `β : O(c_i; \und a)`, `γ : O(c_j; \und b)` as in Definition 3 item 1 (line 270). This causes
   both a type mismatch (`O.op ℕ b ≠ O.op ℕ a`) and out-of-bounds indices
   (`errata_note10_horiz_type_mismatch`); `errata_note10_repaired_params` and
   `errata_note10_repaired_horizAssoc` verify `typeOperadLaws.{0}.horizAssoc` under the repaired
   signatures.
4. **Note 15 (`\label{circi in Coq}`, lines 523, 535)**: The splitting of `arr c d` sets `t = c_i`
   and `t' = c_i → c_{i+1} → ⋯ → c_{n-1} → d` (duplicating `c_i`), causing a cardinality/type
   mismatch on both `arr (c.take i) (t → t')` and `arr (c.take i) (arr b t')`
   (`errata_note15_domain_mismatch`). Dropping the duplicated `c_i` (`t' = arr (c.drop (i + 1)) d`)
   recovers exact type equality (`errata_note15_repaired`).
5. **Note 17 item 4 (`\label{tcnote}`, line 552)**: The domain-cast formula writes
   `C_{A → B = B → C} f` for `f : B → C` with `A = B`, which is ill-typed when
   `(B → C) ≠ (A → B)` (`errata_typeCast_arrow_dom_ill_typed`); the well-typed domain cast is
   `C_{(B → C) = (A → C)} f` (`errata_typeCast_arrow_dom_repaired`).

See `Papers/arxiv_2303_08894/README.md` (`## Formalization Notes`) for full prose documentation.
-/

@[expose] public section

namespace Papers.arxiv_2303_08894

/-- Counterexample witness for Definition 3 item 3 (`\label{defoperad2}`, line 302): under the
paper's 0-based indexing (`i < n`), the input list `[ℕ]` of `typeOperad.unit ℕ` has length `1`, so
slot index `1` is out of bounds (`¬ (1 < ([ℕ]).length)`). -/
theorem errata_leftUnit_index_out_of_bounds :
    ¬ (1 < ([ℕ] : List (Type 0)).length) := by
  decide

/-- Substituting `c = [ℕ, Bool]` at index `1` into the unary list `[ℕ]` yields `[ℕ, ℕ, Bool]`,
which differs from `[ℕ, Bool]`, so `1_ℕ ∘_1 α` does not even land in the same operation type as
`α : typeOperad.op ℕ [ℕ, Bool]`. -/
theorem errata_leftUnit_list_mismatch :
    bullet ([ℕ] : List (Type 0)) 1 [ℕ, Bool] ≠ [ℕ, Bool] := by
  intro h
  have hlen := congrArg List.length h
  simp only [bullet_def] at hlen
  simp at hlen

/-- Repaired 0-indexed left unity law instantiated on `typeOperad.{0}` for `d = ℕ`,
`c = [ℕ, Bool]`, and `α : ℕ → Bool → ℕ := fun n _ ↦ n`. -/
theorem errata_leftUnit_repaired_example :
    let α : typeOperad.{0}.op ℕ [ℕ, Bool] := fun n _ ↦ n
    let h_type : typeOperad.{0}.op ℕ (bullet [ℕ] 0 [ℕ, Bool]) =
        typeOperad.{0}.op ℕ [ℕ, Bool] :=
      congrArg (typeOperad.{0}.op ℕ) (bullet_singleton_zero ℕ [ℕ, Bool])
    cast h_type
      (typeOperad.{0}.multiComp 0 1 ℕ ℕ [ℕ, Bool] [ℕ] rfl (Nat.le_refl 1)
        (by decide) Nat.zero_lt_one rfl (typeOperad.{0}.unit ℕ, α)) = α :=
  typeOperadLaws.{0}.leftUnit 2 ℕ [ℕ, Bool] (by decide) rfl (fun n _ ↦ n)

universe u v

/-- Counterexample witness for Note 17 item 4 (`\label{tcnote}`, `CALCO23PaperArXiv.tex:552`):
for `A = B = PUnit` and `C = Bool`, the type `B → C` (`PUnit → Bool`) of `f` does not equal
`A → B` (`PUnit → PUnit`), so the written subscript `A → B = B → C` is ill-typed in general. -/
theorem errata_typeCast_arrow_dom_ill_typed :
    (PUnit.{1} → Bool) ≠ (PUnit.{1} → PUnit.{1}) := by
  intro h
  have hsub : Subsingleton (PUnit.{1} → Bool) :=
    h.symm ▸ (⟨fun a b ↦ funext fun x ↦
      match a x, b x with
      | .unit, .unit => rfl⟩ : Subsingleton (PUnit.{1} → PUnit.{1}))
  exact Bool.false_ne_true
    (congrFun (@Subsingleton.elim (PUnit.{1} → Bool) hsub (fun _ ↦ false) (fun _ ↦ true))
      PUnit.unit)

/-- Repaired domain-cast identity corresponding to Note 17 item 4 (`\label{tcnote}`, line 552):
for `hA : A = B`, `f : B → C`, and `a : A`, casting `f` along `(B → C) = (A → C)` and applying
to `a` equals `f (typeCast hA a)`. -/
theorem errata_typeCast_arrow_dom_repaired {A B : Type u} {C : Type v}
    (hA : A = B) (f : B → C) (a : A) :
    typeCast (congrArg (· → C) hA.symm) f a = f (typeCast hA a) := by
  subst hA
  rfl

/-- Disproof witness for Note 8 item 3 (`\label{operadnote1}`, `CALCO23PaperArXiv.tex:389`):
the length `n = c.length` is never a valid 0-based index (`¬ (c.length < c.length)`), so the
phrase "the `n`th entry of `\und c` is `c_i`" points out of bounds. -/
theorem errata_note8_nth_out_of_bounds :
    ∀ (c : List (Type 0)), ¬ (c.length < c.length) :=
  fun c ↦ Nat.lt_irrefl c.length

/-- Concrete instance of Note 8 item 3: on `c = [ℕ, Bool]` (`n = 2`, `i = 1`, `c_1 = Bool`),
looking up index `n = 2` with default `PUnit` falls out of bounds and returns `PUnit ≠ Bool`. -/
theorem errata_note8_nth_default_witness :
    ([ℕ, Bool] : List (Type 0)).getD 2 PUnit = PUnit ∧
      ([ℕ, Bool] : List (Type 0)).getD 2 PUnit ≠ Bool := by
  refine ⟨rfl, fun h ↦ ?_⟩
  have h' : PUnit.{1} = Bool := h
  have hsub : Subsingleton Bool :=
    h' ▸ (⟨fun a b ↦ match a, b with | .unit, .unit => rfl⟩ : Subsingleton PUnit.{1})
  exact Bool.false_ne_true (@Subsingleton.elim Bool hsub false true)

/-- Repaired indexing statement for Note 8 item 3 (`\label{operadnote1}`,
`CALCO23PaperArXiv.tex:389`): when `i < c.length`, the `i`-th entry `c.getD i d` is independent
of the default element `d` (matching `PUnit` in `ColoredOperad.multiComp`). -/
theorem errata_note8_ith_in_bounds (c : List (Type u)) (i : ℕ) (hi : i < c.length)
    (d : Type u) :
    c.getD i d = c.getD i PUnit.{u + 1} :=
  typeOperad_getD_punit hi d

/-- For `i < c.length`, `c.getD i d` coincides with the well-defined in-bounds entry `c[i]`. -/
theorem errata_note8_ith_eq_getElem (c : List (Type u)) (i : ℕ) (hi : i < c.length)
    (d : Type u) :
    c.getD i d = c[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Counterexample witness for Note 10 (`\label{operadnote2}`, `CALCO23PaperArXiv.tex:414`):
for `c = [ℕ, Bool]`, `a = [ℕ, ℕ]` (`l = 2`), `b = [Bool]` (`m = 1`), `i = 0`, `j = 1`, the
misstated signature `β : O.op ci b` (`Bool → ℕ`) differs from Definition 3(1)'s `O.op ci a`
(`ℕ → ℕ → ℕ`), and `bullet c i b` has length `2`, leaving `l - 1 + j = 2` out of bounds
(`¬ (2 < (bullet c i b).length)`), while `j = 1` is also out of bounds in `b`. -/
theorem errata_note10_horiz_type_mismatch :
    let c : List (Type 0) := [ℕ, Bool]
    let a : List (Type 0) := [ℕ, ℕ]
    let b : List (Type 0) := [Bool]
    let i : ℕ := 0
    let j : ℕ := 1
    let l : ℕ := a.length
    typeOperad.{0}.op ℕ b ≠ typeOperad.{0}.op ℕ a ∧
      (bullet c i b).length = 2 ∧
      ¬ (l - 1 + j < (bullet c i b).length) ∧
      ¬ (j < b.length) := by
  refine ⟨?_, rfl, Nat.lt_irrefl 2, Nat.lt_irrefl 1⟩
  intro h
  have h' : (Bool → ℕ) = (ℕ → ℕ → ℕ) := h
  let decode : ℕ → Bool → ℕ := fun k flag ↦
    match flag with
    | true => (Nat.unpair k).1
    | false => (Nat.unpair k).2
  let diag : ℕ → ℕ → ℕ := fun n _ ↦ typeCast h' (decode n) n 0 + 1
  let f : Bool → ℕ := typeCast h'.symm diag
  let k : ℕ := Nat.pair (f true) (f false)
  have hdecode : decode k = f := by
    funext flag
    cases flag
    · exact congrArg Prod.snd (Nat.unpair_pair (f true) (f false))
    · exact congrArg Prod.fst (Nat.unpair_pair (f true) (f false))
  have hdiag : typeCast h' (decode k) = diag := by
    calc
      typeCast h' (decode k) = typeCast h' (typeCast h'.symm diag) :=
        congrArg (typeCast h') hdecode
      _ = typeCast (h'.symm.trans h') diag := typeCast_trans h'.symm h' diag
      _ = diag := typeCast_self (h'.symm.trans h') diag
  have hval : typeCast h' (decode k) k 0 = diag k 0 :=
    congrFun (congrFun hdiag k) 0
  change typeCast h' (decode k) k 0 = typeCast h' (decode k) k 0 + 1 at hval
  omega

/-- Concrete `HorizAssocParams typeOperad.{0}` using the repaired Definition 3 item 1 signatures
`β : O.op ci a` (`ℕ → ℕ → ℕ`) and `γ : O.op cj b` (`Bool → Bool`) on `c = [ℕ, Bool]`,
`a = [ℕ, ℕ]`, `b = [Bool]`, `i = 0`, `j = 1`. -/
noncomputable def errata_note10_repaired_params : HorizAssocParams typeOperad.{0} where
  n := 2
  m := 1
  l := 2
  i := 0
  j := 1
  d := ℕ
  ci := ℕ
  cj := Bool
  a := [ℕ, ℕ]
  b := [Bool]
  c := [ℕ, Bool]
  α := fun x flag ↦ if flag then x + 10 else x
  β := fun u v ↦ u + 2 * v
  γ := fun flag ↦ !flag
  hn := by decide
  hm := by decide
  hl := by decide
  hij := by decide
  hjn := by decide
  hc := rfl
  hb := rfl
  ha := rfl
  hci := rfl
  hcj := rfl

/-- Verification of horizontal associativity `typeOperadLaws.{0}.horizAssoc` on the repaired
parameter bundle `errata_note10_repaired_params`. -/
theorem errata_note10_repaired_horizAssoc :
    let P := errata_note10_repaired_params
    let hi_c : P.i < P.c.length := P.hc ▸ Nat.lt_trans P.hij P.hjn
    let hj_c : P.j < P.c.length := P.hc ▸ P.hjn
    let h_len_ia : (bullet P.c P.i P.a).length = P.n + P.l - 1 := by
      rw [bullet_length hi_c, P.hc, P.ha]
    let h_len_jb : (bullet P.c P.j P.b).length = P.n + P.m - 1 := by
      rw [bullet_length hj_c, P.hc, P.hb]
    let h_idx_j : P.l - 1 + P.j < P.n + P.l - 1 := by
      have := P.hij; have := P.hjn; have := P.hl; omega
    let h_idx_i : P.i < P.n + P.m - 1 := by
      have := P.hij; have := P.hjn; have := P.hm; omega
    let h_get_cj : (bullet P.c P.i P.a).getD (P.l - 1 + P.j) P.d = P.cj := by
      rw [← P.ha, bullet_getD_right P.hij hj_c (P.ha ▸ P.hl) P.d, P.hcj]
    let h_get_ci : (bullet P.c P.j P.b).getD P.i P.d = P.ci := by
      rw [bullet_getD_left P.hij hj_c P.d, P.hci]
    let h_type :
        typeOperad.{0}.op P.d (bullet (bullet P.c P.i P.a) (P.l - 1 + P.j) P.b) =
          typeOperad.{0}.op P.d (bullet (bullet P.c P.j P.b) P.i P.a) := by
      rw [← P.ha]
      exact congrArg (typeOperad.{0}.op P.d)
        (bullet_horiz_assoc P.hij hj_c (P.ha ▸ P.hl))
    cast h_type
      (typeOperad.{0}.multiComp (P.l - 1 + P.j) (P.n + P.l - 1) P.d P.cj P.b
        (bullet P.c P.i P.a)
        h_len_ia (by have := P.hn; have := P.hl; omega) (P.hb ▸ P.hm) h_idx_j h_get_cj
        (typeOperad.{0}.multiComp P.i P.n P.d P.ci P.a P.c P.hc (by have := P.hn; omega)
          (P.ha ▸ P.hl) (Nat.lt_trans P.hij P.hjn) P.hci (P.α, P.β), P.γ)) =
      typeOperad.{0}.multiComp P.i (P.n + P.m - 1) P.d P.ci P.a (bullet P.c P.j P.b)
        h_len_jb (by have := P.hn; have := P.hm; omega) (P.ha ▸ P.hl) h_idx_i h_get_ci
        (typeOperad.{0}.multiComp P.j P.n P.d P.cj P.b P.c P.hc (by have := P.hn; omega)
          (P.hb ▸ P.hm) P.hjn P.hcj (P.α, P.γ), P.β) :=
  typeOperadLaws.{0}.horizAssoc errata_note10_repaired_params

/-- Counterexample witness for Note 15 (`\label{circi in Coq}`,
`CALCO23PaperArXiv.tex:523, 535`): for `c = [Bool]`, `i = 0`, `b = [PUnit]`, `d = Bool`,
`t = c_0 = Bool`, and the misstated `t'_paper = c_0 → arr (c.drop 1) d = Bool → Bool`,
`arr (c.take i) (t → t'_paper)` (`Bool → Bool → Bool`, cardinality `16`) differs from `arr c d`
(`Bool → Bool`, cardinality `4`), and `arr (c.take i) (arr b t'_paper)` (`PUnit → Bool → Bool`,
cardinality `4`) differs from `arr (bullet c i b) d` (`PUnit → Bool`, cardinality `2`). -/
theorem errata_note15_domain_mismatch :
    let c : List (Type 0) := [Bool]
    let i : ℕ := 0
    let b : List (Type 0) := [PUnit]
    let d : Type 0 := Bool
    let t : Type 0 := c.getD i d
    let t'_paper : Type 0 := c.getD i d → arr (c.drop (i + 1)) d
    arr (c.take i) (t → t'_paper) ≠ arr c d ∧
      arr (c.take i) (arr b t'_paper) ≠ arr (bullet c i b) d := by
  have hbool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hpunit : Nat.card PUnit.{1} = 1 := Nat.card_unique
  have h_bb : Nat.card (Bool → Bool) = 4 := by
    rw [Nat.card_fun, hbool]; decide
  have h_bbb : Nat.card (Bool → Bool → Bool) = 16 := by
    rw [Nat.card_fun, h_bb, hbool]; decide
  have h_pbb : Nat.card (PUnit.{1} → Bool → Bool) = 4 := by
    rw [Nat.card_fun, h_bb, hpunit]; decide
  have h_pb : Nat.card (PUnit.{1} → Bool) = 2 := by
    rw [Nat.card_fun, hbool, hpunit]; decide
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (Bool → Bool → Bool) = (Bool → Bool) := h
    have hcard := congrArg Nat.card h'
    rw [h_bbb, h_bb] at hcard
    omega
  · have h' : (PUnit.{1} → Bool → Bool) = (PUnit.{1} → Bool) := h
    have hcard := congrArg Nat.card h'
    rw [h_pbb, h_pb] at hcard
    omega

/-- Repaired type splitting for Note 15 (`\label{circi in Coq}`,
`CALCO23PaperArXiv.tex:523, 535`): setting `t' = arr (c.drop (i + 1)) d` (omitting the
duplicated leading `c_i`) yields both `arr (c.take i) (c.getD i d → t') = arr c d` for
`i < c.length` and `arr (c.take i) (arr b t') = arr (bullet c i b) d`. -/
theorem errata_note15_repaired {c b : List (Type u)} {i : ℕ} (hi : i < c.length) (d : Type u) :
    let t' : Type u := arr (c.drop (i + 1)) d
    arr (c.take i) (c.getD i d → t') = arr c d ∧
      arr (c.take i) (arr b t') = arr (bullet c i b) d :=
  ⟨(arr_split_at hi d).symm, (arr_bullet c b i d).symm⟩

end Papers.arxiv_2303_08894
