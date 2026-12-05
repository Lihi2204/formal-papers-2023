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

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.List.Basic

/-!
# List-Indexed Symmetric Colored Operads

This module formalizes the list-indexed model of symmetric colored operads from Section 2 and
Subsection 3.1 of Flores, Taranto, Bond, and Forman, *"A Formalization of Operads in Coq"*
(`arXiv:2303.08894`), together with the single-colored specialization discussed in Section 5.

## Main declarations

- `Papers.arxiv_2303_08894.bullet`,
  `Papers.arxiv_2303_08894.getD_eq_getD_of_lt`,
  `Papers.arxiv_2303_08894.example_bullet_three_two`: slotwise list substitution `c •_i b`
  inserting a list `b` in place of the `i`-th entry of `c`, default-element irrelevance in
  bounds, and concrete substitution example `[c₀, c₁, c₂] •_1 [b₀, b₁] = [c₀, b₀, b₁, c₂]`.
- `Papers.arxiv_2303_08894.bullet_horiz_assoc`,
  `Papers.arxiv_2303_08894.bullet_vert_assoc`: horizontal and vertical list-substitution
  associativity identities justifying the type identifications in horizontal and vertical operadic
  associativity.
- `Papers.arxiv_2303_08894.ColoredOperad`,
  `Papers.arxiv_2303_08894.example_multiComp_three_two`: list-indexed colored operad data
  (operations `op d c`, colored units `unit`, permutation equivalences `permEquiv`, and partial
  multi-composition `multiComp`) and the displayed multi-composition signature from Example 2.
- `Papers.arxiv_2303_08894.HorizAssocParams`,
  `Papers.arxiv_2303_08894.ColoredOperadLaws`: horizontal associativity, vertical
  associativity, repaired 0-indexed left unity, and right unity axioms via explicit type casts.
- `Papers.arxiv_2303_08894.singleSortedOp`,
  `Papers.arxiv_2303_08894.singleSortedUnit`,
  `Papers.arxiv_2303_08894.singleSortedPermEquiv`,
  `Papers.arxiv_2303_08894.singleSortedMultiComp`: specialization of a colored operad over a
  singleton color type `PUnit` to arity-indexed operations `ℕ → Type v`.
- `Papers.arxiv_2303_08894.singleSorted_leftUnit`,
  `Papers.arxiv_2303_08894.singleSorted_rightUnit`,
  `Papers.arxiv_2303_08894.singleSorted_horizAssoc`,
  `Papers.arxiv_2303_08894.singleSorted_vertAssoc`: the four simplified single-colored operad
  unity and associativity laws derived from `ColoredOperadLaws`.

## Source correspondence

Corresponds to `CALCO23PaperArXiv.tex` (`arXiv:2303.08894`):

- Definition 1, Note 6, Note 8, Remark 9, Example 2: `Papers.arxiv_2303_08894.bullet`,
  `Papers.arxiv_2303_08894.getD_eq_getD_of_lt`,
  `Papers.arxiv_2303_08894.example_bullet_three_two`,
  `Papers.arxiv_2303_08894.ColoredOperad`,
  `Papers.arxiv_2303_08894.example_multiComp_three_two`
- Definition 3, Remark 4, Eqs. (1)–(3), Note 10: `Papers.arxiv_2303_08894.bullet_horiz_assoc`,
  `Papers.arxiv_2303_08894.bullet_vert_assoc`, `Papers.arxiv_2303_08894.HorizAssocParams`,
  `Papers.arxiv_2303_08894.ColoredOperadLaws`
- Section 5: `Papers.arxiv_2303_08894.singleSortedOp`,
  `Papers.arxiv_2303_08894.singleSortedUnit`,
  `Papers.arxiv_2303_08894.singleSortedPermEquiv`,
  `Papers.arxiv_2303_08894.singleSortedMultiComp`,
  `Papers.arxiv_2303_08894.singleSorted_leftUnit`,
  `Papers.arxiv_2303_08894.singleSorted_rightUnit`,
  `Papers.arxiv_2303_08894.singleSorted_horizAssoc`,
  `Papers.arxiv_2303_08894.singleSorted_vertAssoc`

## Formalization notes

In Definition 3 item 3 (line 302 of `CALCO23PaperArXiv.tex`, `arXiv:2303.08894v1`), left unity is
stated as `1_d ∘_1 α = α` under 0-based list indexing; for the unary input sequence `[d]` of
length `1`, index `1` is out of bounds (`1 < 1` is false) and the valid index is `0`.
`ColoredOperadLaws.leftUnit` uses the repaired index `0` (`1_d ∘_0 α = α`). See
`Papers/arxiv_2303_08894/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2303_08894.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2303_08894

universe u v

section ListBullet

variable {T : Type u}

/-- Slotwise list substitution `c •_i b`, replacing the `i`-th entry of `c` with `b` by
concatenating `c.take i`, `b`, and `c.drop (i + 1)`. -/
def bullet (c : List T) (i : ℕ) (b : List T) : List T :=
  c.take i ++ b ++ c.drop (i + 1)

/-- Unfolding definition of `bullet`. -/
lemma bullet_def (c : List T) (i : ℕ) (b : List T) :
    bullet c i b = c.take i ++ b ++ c.drop (i + 1) := rfl

/-- Length of `bullet c i b` when `i < c.length`. -/
theorem bullet_length {c b : List T} {i : ℕ} (hi : i < c.length) :
    (bullet c i b).length = c.length + b.length - 1 := by
  simp only [bullet, List.length_append, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_of_lt hi)]
  omega

/-- Entries of `bullet c i b` strictly before index `i` agree with those of `c`. -/
theorem bullet_getD_left {c b : List T} {i k : ℕ} (hk : k < i) (hi : i < c.length) (d : T) :
    (bullet c i b).getD k d = c.getD k d := by
  have hk_take : k < (c.take i).length := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
    exact hk
  simp only [bullet, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hk_take, List.getElem?_take_of_lt hk]

/-- Entries of `bullet c i b` inside the inserted block `[i, i + b.length)` agree with `b`. -/
theorem bullet_getD_mid {c b : List T} {i k : ℕ} (hi : i ≤ c.length) (hk : k < b.length)
    (d : T) :
    (bullet c i b).getD (i + k) d = b.getD k d := by
  have htake_len : (c.take i).length = i := List.length_take_of_le hi
  simp only [bullet, List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), htake_len, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- Entries of `bullet c i b` after the inserted block correspond to entries `j > i` of `c`. -/
theorem bullet_getD_right {c b : List T} {i j : ℕ} (hij : i < j) (hj : j < c.length)
    (hb : 1 ≤ b.length) (d : T) :
    (bullet c i b).getD (b.length - 1 + j) d = c.getD j d := by
  have htake_len : (c.take i).length = i := List.length_take_of_le (by omega)
  simp only [bullet, List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), htake_len,
    List.getElem?_append_right (by omega), List.getElem?_drop]
  congr 2
  omega

/-- Substituting `c` at index `0` of a singleton list `[d]` yields `c`. -/
@[simp, grind =]
theorem bullet_singleton_zero (d : T) (c : List T) :
    bullet [d] 0 c = c := by
  simp [bullet]

/-- Substituting the singleton `[c.getD i d]` at index `i < c.length` recovers `c`. -/
theorem bullet_right_singleton {c : List T} {i : ℕ} (hi : i < c.length) (d : T) :
    bullet c i [c.getD i d] = c := by
  have hget : c.getD i d = c[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  calc
    bullet c i [c.getD i d] = c.take i ++ (c[i] :: c.drop (i + 1)) := by
      rw [bullet, hget, List.append_assoc, List.singleton_append]
    _ = c.take i ++ c.drop i := by rw [← List.drop_eq_getElem_cons hi]
    _ = c := List.take_append_drop i c

/-- Horizontal associativity of list slot substitution: for `i < j < c.length` and nonempty `a`,
`(c •_i a) •_{a.length - 1 + j} b = (c •_j b) •_i a`. -/
theorem bullet_horiz_assoc {c a b : List T} {i j : ℕ} (hij : i < j) (hj : j < c.length)
    (ha : 1 ≤ a.length) :
    bullet (bullet c i a) (a.length - 1 + j) b = bullet (bullet c j b) i a := by
  have hi_le : i ≤ c.length := by omega
  have hj_le : j ≤ c.length := by omega
  have htake_i : (c.take i).length = i := List.length_take_of_le hi_le
  have htake_j : (c.take j).length = j := List.length_take_of_le hj_le
  have h_lhs_take :
      (bullet c i a).take (a.length - 1 + j) =
        c.take i ++ a ++ (c.drop (i + 1)).take (j - i - 1) := by
    simp only [bullet, List.append_assoc, List.take_append, htake_i]
    have h1 : a.length - 1 + j - i = a.length + (j - i - 1) := by omega
    have h_outer : (c.take i).take (a.length - 1 + j) = c.take i :=
      List.take_of_length_le (by omega)
    have h_mid : a.take (a.length + (j - i - 1)) = a :=
      List.take_of_length_le (by omega)
    rw [h1, h_outer, h_mid, Nat.add_sub_cancel_left]
  have h_lhs_drop :
      (bullet c i a).drop (a.length - 1 + j + 1) = c.drop (j + 1) := by
    simp only [bullet, List.append_assoc, List.drop_append, htake_i]
    have h1 : a.length - 1 + j + 1 - i = a.length + (j - i) := by omega
    rw [h1, List.drop_of_length_le (by rw [htake_i]; omega), List.drop_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.nil_append, List.nil_append, List.drop_drop]
    congr 1
    omega
  have h_rhs_take : (bullet c j b).take i = c.take i := by
    simp only [bullet, List.append_assoc, List.take_append, htake_j]
    have h1 : i - j = 0 := by omega
    rw [h1, List.take_zero, Nat.zero_sub, List.take_zero, List.nil_append, List.append_nil,
      List.take_take, Nat.min_eq_left (by omega)]
  have h_rhs_drop :
      (bullet c j b).drop (i + 1) = (c.drop (i + 1)).take (j - i - 1) ++ b ++ c.drop (j + 1) := by
    simp only [bullet, List.append_assoc, List.drop_append, htake_j]
    have h1 : i + 1 - j = 0 := by omega
    have h2 : j - (i + 1) = j - i - 1 := by omega
    rw [h1, List.drop_zero, List.drop_take, h2, Nat.zero_sub, List.drop_zero]
  rw [bullet_def, h_lhs_take, h_lhs_drop, bullet_def, h_rhs_take, h_rhs_drop]
  simp only [List.append_assoc]

/-- Vertical associativity of list slot substitution: for `i < c.length` and `j < b.length`,
`c •_i (b •_j a) = (c •_i b) •_{i + j} a`. -/
theorem bullet_vert_assoc {c b a : List T} {i j : ℕ} (hi : i < c.length) (hj : j < b.length) :
    bullet c i (bullet b j a) = bullet (bullet c i b) (i + j) a := by
  have hi_le : i ≤ c.length := by omega
  have hj_le : j ≤ b.length := by omega
  have htake_i : (c.take i).length = i := List.length_take_of_le hi_le
  have htake_j : (b.take j).length = j := List.length_take_of_le hj_le
  have h_rhs_take : (bullet c i b).take (i + j) = c.take i ++ b.take j := by
    simp only [bullet, List.append_assoc, List.take_append, htake_i, Nat.add_sub_cancel_left]
    have h1 : j - b.length = 0 := by omega
    rw [List.take_of_length_le (by rw [htake_i]; omega), h1, List.take_zero, List.append_nil]
  have h_rhs_drop : (bullet c i b).drop (i + j + 1) = b.drop (j + 1) ++ c.drop (i + 1) := by
    simp only [bullet, List.append_assoc, List.drop_append, htake_i]
    have h1 : i + j + 1 - i = j + 1 := by omega
    have h2 : j + 1 - b.length = 0 := by omega
    rw [h1, List.drop_of_length_le (by rw [htake_i]; omega), List.nil_append, h2, List.drop_zero]
  rw [bullet_def, bullet_def, bullet_def, h_rhs_take, h_rhs_drop]
  simp only [List.append_assoc]

/-- When `i < c.length`, `c.getD i d` is independent of the default element `d`. -/
theorem getD_eq_getD_of_lt {c : List T} {i : ℕ} (hi : i < c.length) (d₁ d₂ : T) :
    c.getD i d₁ = c.getD i d₂ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Concrete slotwise list substitution `[c₀, c₁, c₂] •_1 [b₀, b₁] = [c₀, b₀, b₁, c₂]`. -/
theorem example_bullet_three_two (c₀ c₁ c₂ b₀ b₁ : T) :
    bullet [c₀, c₁, c₂] 1 [b₀, b₁] = [c₀, b₀, b₁, c₂] :=
  rfl

end ListBullet

section ColoredOperad

/-- A list-indexed symmetric colored operad on a collection of colors `T : Type u` with
operation sets `op d c : Type v` for target color `d : T` and nonempty input color sequence
`c : List T`. -/
structure ColoredOperad (T : Type u) : Type (max u (v + 1)) where
  /-- Operations with output color `d` and input color list `c`. -/
  op : T → List T → Type v
  /-- The `c`-colored unary identity operation in `op c [c]`. -/
  unit : ∀ c : T, op c [c]
  /-- Bijection between `op d c` and `op d c'` when `1 ≤ c.length` and `c.Perm c'`. -/
  permEquiv : ∀ (d : T) (c c' : List T), 1 ≤ c.length → c.Perm c' → (op d c ≃ op d c')
  /-- Partial multi-composition inserting an operation in `op ci b` (`1 ≤ b.length`) into the
  `i`-th input slot of an operation in `op d c` (`1 ≤ c.length`). -/
  multiComp : ∀ (i n : ℕ) (d ci : T) (b c : List T),
    c.length = n → 1 ≤ n → 1 ≤ b.length → i < n → c.getD i d = ci →
    op d c × op ci b → op d (bullet c i b)

/-- Displayed multi-composition type signature from Example 2 of `arXiv:2303.08894`:
for `c = [c₀, c₁, c₂]`, `b = [b₀, b₁]`, and `i = 1`, `multiComp` maps
`O.op d [c₀, c₁, c₂] × O.op c₁ [b₀, b₁] → O.op d [c₀, b₀, b₁, c₂]`. -/
def example_multiComp_three_two {T : Type u} (O : ColoredOperad.{u, v} T)
    (d c₀ c₁ c₂ b₀ b₁ : T) :
    O.op d [c₀, c₁, c₂] × O.op c₁ [b₀, b₁] → O.op d [c₀, b₀, b₁, c₂] :=
  O.multiComp 1 3 d c₁ [b₀, b₁] [c₀, c₁, c₂] rfl (by decide) (Nat.le_succ 1) (by decide) rfl

/-- Parameter bundle for the horizontal associativity axiom of a list-indexed colored operad,
collecting the lengths, indices, colors, input lists, and composable operations. -/
structure HorizAssocParams {T : Type u} (O : ColoredOperad.{u, v} T) : Type (max u v) where
  /-- Length of the outer input list `c`. -/
  n : ℕ
  /-- Length of the inner input list `b` inserted at slot `j`. -/
  m : ℕ
  /-- Length of the inner input list `a` inserted at slot `i`. -/
  l : ℕ
  /-- First composition slot index in `c`. -/
  i : ℕ
  /-- Second composition slot index in `c`. -/
  j : ℕ
  /-- Output color of the outer operation. -/
  d : T
  /-- Color at slot `i` of `c`. -/
  ci : T
  /-- Color at slot `j` of `c`. -/
  cj : T
  /-- Input color list of `β`. -/
  a : List T
  /-- Input color list of `γ`. -/
  b : List T
  /-- Input color list of `α`. -/
  c : List T
  /-- Outer operation. -/
  α : O.op d c
  /-- Inner operation substituted at slot `i`. -/
  β : O.op ci a
  /-- Inner operation substituted at slot `j`. -/
  γ : O.op cj b
  /-- Outer arity is at least `2`. -/
  hn : 2 ≤ n
  /-- Inner arity `m` is at least `1`. -/
  hm : 1 ≤ m
  /-- Inner arity `l` is at least `1`. -/
  hl : 1 ≤ l
  /-- Strict ordering `i < j` of the two composition slots. -/
  hij : i < j
  /-- Upper bound `j < n` on the second slot index. -/
  hjn : j < n
  /-- Length constraint `c.length = n`. -/
  hc : c.length = n
  /-- Length constraint `b.length = m`. -/
  hb : b.length = m
  /-- Length constraint `a.length = l`. -/
  ha : a.length = l
  /-- Slot `i` of `c` carries color `ci`. -/
  hci : c.getD i d = ci
  /-- Slot `j` of `c` carries color `cj`. -/
  hcj : c.getD j d = cj

/-- Axiomatic constraints for a list-indexed colored operad `O : ColoredOperad T`: horizontal
associativity, vertical associativity, 0-indexed left unity, and right unity. -/
structure ColoredOperadLaws {T : Type u} (O : ColoredOperad.{u, v} T) : Prop where
  /-- Horizontal associativity: sequential multi-compositions at distinct slots `i < j` commute up
  to index shift `l - 1 + j` and the canonical list identification `bullet_horiz_assoc`. -/
  horizAssoc : ∀ P : HorizAssocParams O,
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
        O.op P.d (bullet (bullet P.c P.i P.a) (P.l - 1 + P.j) P.b) =
          O.op P.d (bullet (bullet P.c P.j P.b) P.i P.a) := by
      rw [← P.ha]
      exact congrArg (O.op P.d)
        (bullet_horiz_assoc P.hij hj_c (P.ha ▸ P.hl))
    cast h_type
      (O.multiComp (P.l - 1 + P.j) (P.n + P.l - 1) P.d P.cj P.b (bullet P.c P.i P.a)
        h_len_ia (by have := P.hn; have := P.hl; omega) (P.hb ▸ P.hm) h_idx_j h_get_cj
        (O.multiComp P.i P.n P.d P.ci P.a P.c P.hc (by have := P.hn; omega)
          (P.ha ▸ P.hl) (Nat.lt_trans P.hij P.hjn) P.hci (P.α, P.β), P.γ)) =
      O.multiComp P.i (P.n + P.m - 1) P.d P.ci P.a (bullet P.c P.j P.b)
        h_len_jb (by have := P.hn; have := P.hm; omega) (P.ha ▸ P.hl) h_idx_i h_get_ci
        (O.multiComp P.j P.n P.d P.cj P.b P.c P.hc (by have := P.hn; omega)
          (P.hb ▸ P.hm) P.hjn P.hcj (P.α, P.γ), P.β)
  /-- Vertical associativity: nested multi-composition at slot `i` then `j` agrees with
  multi-composition at slot `i + j` up to `bullet_vert_assoc`. -/
  vertAssoc : ∀ (k m n i j : ℕ) (d ci bj : T) (a b c : List T)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hi : i < n) (hj : j < m)
    (hc : c.length = n) (hb : b.length = m) (ha : a.length = k)
    (hci : c.getD i d = ci) (hbj : b.getD j ci = bj)
    (α : O.op d c) (β : O.op ci b) (γ : O.op bj a),
    let hi_c : i < c.length := hc ▸ hi
    let hj_b : j < b.length := hb ▸ hj
    let h_len_ib : (bullet c i b).length = n + m - 1 := by
      rw [bullet_length hi_c, hc, hb]
    let h_len_ja : 1 ≤ (bullet b j a).length := by
      rw [bullet_length hj_b, hb, ha]; omega
    let h_idx_ij : i + j < n + m - 1 := by omega
    let h_get_bj : (bullet c i b).getD (i + j) d = bj := by
      calc
        (bullet c i b).getD (i + j) d = b.getD j d :=
          bullet_getD_mid (Nat.le_of_lt hi_c) hj_b d
        _ = b.getD j ci := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_b]
          rfl
        _ = bj := hbj
    let h_type :
        O.op d (bullet (bullet c i b) (i + j) a) =
          O.op d (bullet c i (bullet b j a)) :=
      congrArg (O.op d) (bullet_vert_assoc hi_c hj_b).symm
    cast h_type
      (O.multiComp (i + j) (n + m - 1) d bj a (bullet c i b)
        h_len_ib (by omega) (ha ▸ hk) h_idx_ij h_get_bj
        (O.multiComp i n d ci b c hc hn (hb ▸ hm) hi hci (α, β), γ)) =
      O.multiComp i n d ci (bullet b j a) c hc hn h_len_ja hi hci
        (α, O.multiComp j m ci bj a b hb hm (ha ▸ hk) hj hbj (β, γ))
  /-- Left unity (repaired 0-indexed version): composing `unit d` at slot `0` with `α` recovers
  `α` up to `[d] •_0 c = c`. -/
  leftUnit : ∀ (n : ℕ) (d : T) (c : List T) (hn : 1 ≤ n) (hc : c.length = n) (α : O.op d c),
    let h_type : O.op d (bullet [d] 0 c) = O.op d c :=
      congrArg (O.op d) (bullet_singleton_zero d c)
    cast h_type
      (O.multiComp 0 1 d d c [d] rfl (Nat.le_refl 1) (hc ▸ hn) Nat.zero_lt_one rfl
        (O.unit d, α)) = α
  /-- Right unity: composing `α` at slot `i` with `unit ci` recovers `α` up to
  `c •_i [ci] = c`. -/
  rightUnit : ∀ (n i : ℕ) (d ci : T) (c : List T)
    (hn : 1 ≤ n) (hi : i < n) (hc : c.length = n) (hci : c.getD i d = ci) (α : O.op d c),
    let h_type : O.op d (bullet c i [ci]) = O.op d c := by
      rw [← hci]
      exact congrArg (O.op d) (bullet_right_singleton (hc ▸ hi) d)
    cast h_type
      (O.multiComp i n d ci [ci] c hc hn (Nat.le_refl 1) hi hci (α, O.unit ci)) = α

section SingleSorted

/-- Single-colored `n`-ary operations obtained by restricting a colored operad on `PUnit` to
constant input sequences `List.replicate n PUnit.unit`. -/
def singleSortedOp (O : ColoredOperad.{0, v} PUnit) (n : ℕ) : Type v :=
  O.op PUnit.unit (List.replicate n PUnit.unit)

/-- The unary unit `1 ∈ P(1)` of the single-colored operad `singleSortedOp O`. -/
def singleSortedUnit (O : ColoredOperad.{0, v} PUnit) : singleSortedOp O 1 :=
  O.unit PUnit.unit

/-- Permutation equivalence on `singleSortedOp O n` for `1 ≤ n` induced by `O.permEquiv`. -/
def singleSortedPermEquiv (O : ColoredOperad.{0, v} PUnit) {n : ℕ} (hn : 1 ≤ n) :
    singleSortedOp O n ≃ singleSortedOp O n :=
  O.permEquiv PUnit.unit (List.replicate n PUnit.unit) (List.replicate n PUnit.unit)
    (by rw [List.length_replicate]; exact hn) (List.Perm.refl _)

/-- Partial composition `∘_i : P(n) × P(m) → P(n + m - 1)` for `1 ≤ n`, `1 ≤ m`, and `i < n`
on the single-colored specialization `singleSortedOp O`. -/
def singleSortedMultiComp (O : ColoredOperad.{0, v} PUnit) {n m i : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hi : i < n)
    (α : singleSortedOp O n) (β : singleSortedOp O m) :
    singleSortedOp O (n + m - 1) :=
  have h_len : (List.replicate n PUnit.unit).length = n := List.length_replicate
  have h_len_m : 1 ≤ (List.replicate m PUnit.unit).length := by
    rw [List.length_replicate]; exact hm
  have h_get : (List.replicate n PUnit.unit).getD i PUnit.unit = PUnit.unit := rfl
  have h_bullet :
      bullet (List.replicate n PUnit.unit) i (List.replicate m PUnit.unit) =
        List.replicate (n + m - 1) PUnit.unit := by
    simp only [bullet, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hi),
      List.drop_replicate, ← List.replicate_add]
    congr 1
    omega
  cast (congrArg (O.op PUnit.unit) h_bullet)
    (O.multiComp i n PUnit.unit PUnit.unit
      (List.replicate m PUnit.unit) (List.replicate n PUnit.unit) h_len hn h_len_m hi h_get (α, β))

private theorem bullet_replicate (a b idx : ℕ) (hidx : idx < a) (hb : 1 ≤ b) :
    List.replicate (a + b - 1) PUnit.unit =
      bullet (List.replicate a PUnit.unit) idx (List.replicate b PUnit.unit) := by
  simp only [bullet, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hidx),
    List.drop_replicate, ← List.replicate_add]
  congr 1
  omega

private theorem multiComp_heq (O : ColoredOperad.{0, v} PUnit)
    {i₁ i₂ n₁ n₂ : ℕ} (hi_eq : i₁ = i₂) (hn_eq : n₁ = n₂)
    {b₁ b₂ c₁ c₂ : List PUnit} (hb_eq : b₁ = b₂) (hc_eq : c₁ = c₂)
    (hc₁ : c₁.length = n₁) (hn₁ : 1 ≤ n₁) (hb₁ : 1 ≤ b₁.length) (hi₁ : i₁ < n₁)
    (hget₁ : c₁.getD i₁ PUnit.unit = PUnit.unit)
    (hc₂ : c₂.length = n₂) (hn₂ : 1 ≤ n₂) (hb₂ : 1 ≤ b₂.length) (hi₂ : i₂ < n₂)
    (hget₂ : c₂.getD i₂ PUnit.unit = PUnit.unit)
    {α₁ : O.op PUnit.unit c₁} {α₂ : O.op PUnit.unit c₂} (hα : HEq α₁ α₂)
    {β₁ : O.op PUnit.unit b₁} {β₂ : O.op PUnit.unit b₂} (hβ : HEq β₁ β₂) :
    HEq
      (O.multiComp i₁ n₁ PUnit.unit PUnit.unit b₁ c₁ hc₁ hn₁ hb₁ hi₁ hget₁ (α₁, β₁))
      (O.multiComp i₂ n₂ PUnit.unit PUnit.unit b₂ c₂ hc₂ hn₂ hb₂ hi₂ hget₂ (α₂, β₂)) := by
  subst hi_eq hn_eq hb_eq hc_eq
  cases eq_of_heq hα
  cases eq_of_heq hβ
  rfl

private theorem singleSortedMultiComp_heq (O : ColoredOperad.{0, v} PUnit)
    {n m i i' n' : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hi : i < n)
    {b' c' : List PUnit}
    (hi_eq : i = i') (hn_eq : n = n')
    (hb_eq : List.replicate m PUnit.unit = b')
    (hc_eq : List.replicate n PUnit.unit = c')
    (hc' : c'.length = n') (hn' : 1 ≤ n') (hb' : 1 ≤ b'.length) (hi' : i' < n')
    (hget' : c'.getD i' PUnit.unit = PUnit.unit)
    {α : singleSortedOp O n} {α' : O.op PUnit.unit c'} (hα : HEq α α')
    {β : singleSortedOp O m} {β' : O.op PUnit.unit b'} (hβ : HEq β β') :
    HEq (singleSortedMultiComp O hn hm hi α β)
      (O.multiComp i' n' PUnit.unit PUnit.unit b' c' hc' hn' hb' hi' hget' (α', β')) := by
  refine HEq.trans (cast_heq _ _) ?_
  exact multiComp_heq O hi_eq hn_eq hb_eq hc_eq _ hn _ hi _ hc' hn' hb' hi' hget' hα hβ

/-- Left unity law for `singleSortedOp`: `1 ∘_0 α = α` up to arity cast. -/
theorem singleSorted_leftUnit (O : ColoredOperad.{0, v} PUnit) (hO : ColoredOperadLaws O)
    {n : ℕ} (hn : 1 ≤ n) (α : singleSortedOp O n) :
    cast (congrArg (singleSortedOp O) (by omega : 1 + n - 1 = n))
      (singleSortedMultiComp O (Nat.le_refl 1) hn Nat.zero_lt_one (singleSortedUnit O) α) =
      α := by
  refine eq_of_heq ?_
  refine HEq.trans (cast_heq _ _) ?_
  refine HEq.trans (singleSortedMultiComp_heq O (Nat.le_refl 1) hn Nat.zero_lt_one
    rfl rfl rfl rfl rfl (Nat.le_refl 1) (List.length_replicate ▸ hn) Nat.zero_lt_one rfl
    HEq.rfl HEq.rfl) ?_
  exact HEq.trans (HEq.symm (cast_heq _ _))
    (heq_of_eq (hO.leftUnit n PUnit.unit (List.replicate n PUnit.unit) hn List.length_replicate α))

/-- Right unity law for `singleSortedOp`: `α ∘_i 1 = α` up to arity cast. -/
theorem singleSorted_rightUnit (O : ColoredOperad.{0, v} PUnit) (hO : ColoredOperadLaws O)
    {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) (α : singleSortedOp O n) :
    cast (congrArg (singleSortedOp O) (by omega : n + 1 - 1 = n))
      (singleSortedMultiComp O hn (Nat.le_refl 1) hi α (singleSortedUnit O)) = α := by
  refine eq_of_heq ?_
  refine HEq.trans (cast_heq _ _) ?_
  refine HEq.trans (singleSortedMultiComp_heq O hn (Nat.le_refl 1) hi
    rfl rfl rfl rfl List.length_replicate hn (Nat.le_refl 1) hi rfl
    HEq.rfl HEq.rfl) ?_
  exact HEq.trans (HEq.symm (cast_heq _ _))
    (heq_of_eq (hO.rightUnit n i PUnit.unit PUnit.unit (List.replicate n PUnit.unit)
      hn hi List.length_replicate rfl α))

/-- Horizontal associativity law for `singleSortedOp`: for `i < j < n`,
`(α ∘_i β) ∘_{l - 1 + j} γ = (α ∘_j γ) ∘_i β` up to arity cast. -/
theorem singleSorted_horizAssoc (O : ColoredOperad.{0, v} PUnit) (hO : ColoredOperadLaws O)
    {n m l i j : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (hij : i < j) (hjn : j < n)
    (α : singleSortedOp O n) (β : singleSortedOp O l) (γ : singleSortedOp O m) :
    cast (congrArg (singleSortedOp O) (by omega : n + l - 1 + m - 1 = n + m - 1 + l - 1))
      (singleSortedMultiComp O (by omega) hm (by omega : l - 1 + j < n + l - 1)
        (singleSortedMultiComp O (by omega) hl (Nat.lt_trans hij hjn) α β) γ) =
      singleSortedMultiComp O (by omega) hl (by omega : i < n + m - 1)
        (singleSortedMultiComp O (by omega) hm hjn α γ) β := by
  let P : HorizAssocParams O :=
    { n := n, m := m, l := l, i := i, j := j,
      d := PUnit.unit, ci := PUnit.unit, cj := PUnit.unit,
      a := List.replicate l PUnit.unit,
      b := List.replicate m PUnit.unit,
      c := List.replicate n PUnit.unit,
      α := α, β := β, γ := γ,
      hn := hn, hm := hm, hl := hl, hij := hij, hjn := hjn,
      hc := List.length_replicate, hb := List.length_replicate, ha := List.length_replicate,
      hci := rfl, hcj := rfl }
  have h_ia := bullet_replicate n l i (Nat.lt_trans hij hjn) hl
  have h_jb := bullet_replicate n m j hjn hm
  have h_inner_L :=
    singleSortedMultiComp_heq O (by omega : 1 ≤ n) hl (Nat.lt_trans hij hjn)
      rfl rfl rfl rfl P.hc (by omega) (P.ha ▸ P.hl) (Nat.lt_trans P.hij P.hjn) P.hci
      (HEq.rfl : HEq α P.α) (HEq.rfl : HEq β P.β)
  have h_outer_L :=
    singleSortedMultiComp_heq O (by omega : 1 ≤ n + l - 1) hm
      (by omega : l - 1 + j < n + l - 1) rfl rfl rfl h_ia
      (by rw [← h_ia, List.length_replicate]) (by omega)
      (by rw [List.length_replicate]; exact hm) (by omega) (by rw [← h_ia])
      h_inner_L (HEq.rfl : HEq γ P.γ)
  have h_inner_R :=
    singleSortedMultiComp_heq O (by omega : 1 ≤ n) hm hjn
      rfl rfl rfl rfl P.hc (by omega) (P.hb ▸ P.hm) P.hjn P.hcj
      (HEq.rfl : HEq α P.α) (HEq.rfl : HEq γ P.γ)
  have h_outer_R :=
    singleSortedMultiComp_heq O (by omega : 1 ≤ n + m - 1) hl (by omega : i < n + m - 1)
      rfl rfl rfl h_jb
      (by rw [← h_jb, List.length_replicate]) (by omega)
      (by rw [List.length_replicate]; exact hl) (by omega) (by rw [← h_jb])
      h_inner_R (HEq.rfl : HEq β P.β)
  refine eq_of_heq ?_
  refine HEq.trans (cast_heq _ _) ?_
  refine HEq.trans h_outer_L ?_
  exact HEq.trans (HEq.symm (cast_heq _ _))
    (HEq.trans (heq_of_eq (hO.horizAssoc P)) (HEq.symm h_outer_R))

/-- Vertical associativity law for `singleSortedOp`: for `i < n` and `j < m`,
`(α ∘_i β) ∘_{i + j} γ = α ∘_i (β ∘_j γ)` up to arity cast. -/
theorem singleSorted_vertAssoc (O : ColoredOperad.{0, v} PUnit) (hO : ColoredOperadLaws O)
    {k m n i j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hi : i < n) (hj : j < m)
    (α : singleSortedOp O n) (β : singleSortedOp O m) (γ : singleSortedOp O k) :
    cast (congrArg (singleSortedOp O) (by omega : n + m - 1 + k - 1 = n + (m + k - 1) - 1))
      (singleSortedMultiComp O (by omega) hk (by omega : i + j < n + m - 1)
        (singleSortedMultiComp O hn hm hi α β) γ) =
      singleSortedMultiComp O hn (by omega : 1 ≤ m + k - 1) hi α
        (singleSortedMultiComp O hm hk hj β γ) := by
  have h_ib := bullet_replicate n m i hi hm
  have h_jk := bullet_replicate m k j hj hk
  have h_inner_L :=
    singleSortedMultiComp_heq O hn hm hi rfl rfl rfl rfl
      List.length_replicate hn (List.length_replicate ▸ hm) hi rfl
      (HEq.rfl : HEq α α) (HEq.rfl : HEq β β)
  have h_outer_L :=
    singleSortedMultiComp_heq O (by omega : 1 ≤ n + m - 1) hk (by omega : i + j < n + m - 1)
      rfl rfl rfl h_ib
      (by rw [← h_ib, List.length_replicate]) (by omega)
      (by rw [List.length_replicate]; exact hk) (by omega) (by rw [← h_ib])
      h_inner_L (HEq.rfl : HEq γ γ)
  have h_inner_R :=
    singleSortedMultiComp_heq O hm hk hj rfl rfl rfl rfl
      List.length_replicate hm (List.length_replicate ▸ hk) hj rfl
      (HEq.rfl : HEq β β) (HEq.rfl : HEq γ γ)
  have h_outer_R :=
    singleSortedMultiComp_heq O hn (by omega : 1 ≤ m + k - 1) hi rfl rfl h_jk rfl
      List.length_replicate hn (by rw [← h_jk, List.length_replicate]; omega) hi rfl
      (HEq.rfl : HEq α α) h_inner_R
  refine eq_of_heq ?_
  refine HEq.trans (cast_heq _ _) ?_
  refine HEq.trans h_outer_L ?_
  exact HEq.trans (HEq.symm (cast_heq _ _))
    (HEq.trans (heq_of_eq (hO.vertAssoc k m n i j PUnit.unit PUnit.unit PUnit.unit
      (List.replicate k PUnit.unit) (List.replicate m PUnit.unit) (List.replicate n PUnit.unit)
      hn hm hk hi hj List.length_replicate List.length_replicate List.length_replicate
      rfl rfl α β γ)) (HEq.symm h_outer_R))

end SingleSorted

end ColoredOperad

end Papers.arxiv_2303_08894
