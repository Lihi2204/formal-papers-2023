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
import Mathlib.Logic.Equiv.Fintype

/-!
# Tarski Universes and Restricted Suboperads of Types

This module formalizes Subsection 3.2 and Example 12 of Flores, Taranto, Bond, and Forman,
*"A Formalization of Operads in Coq"* (`arXiv:2303.08894`), modeling Tarski universes as code
types equipped with an injective decoding map into `Type v`, constructing the pullback colored
operad along any decoding function, and instantiating the example universe of base sigils
(`N`, `U`, `B`), products, and function types.

Specifically, `simpleCodeOperad` is defined here as the pullback `pullbackOperad elSimple
typeOperad.{0}` of the curried type operad, whereas the product-indexed counterparts
`setsOperadOn` and `simpleSetsOperad` (pulling back `setsOperad`) live in
`Papers.arxiv_2303_08894.SetsOperad`.

## Main declarations

- `Papers.arxiv_2303_08894.TarskiUniverse`: code type `Code : Type u` together with an
  injective interpretation map `el : Code → Type v`.
- `Papers.arxiv_2303_08894.bullet_map`,
  `Papers.arxiv_2303_08894.pullbackOperad`,
  `Papers.arxiv_2303_08894.pullbackOperadLaws`: commutation of `bullet` with `List.map`,
  restriction of a colored operad on `Type v` along a decoding map `el : Code → Type v`, and
  preservation of all `ColoredOperadLaws`.
- `Papers.arxiv_2303_08894.BaseSigil`, `Papers.arxiv_2303_08894.interpBase`,
  `Papers.arxiv_2303_08894.interpBase_injective`,
  `Papers.arxiv_2303_08894.baseTarskiUniverse`: the three-sigil base Tarski universe `{N, U, B}`
  decoding to `ℕ`, `PUnit`, and `Bool`, with injectivity proved via cardinality.
- `Papers.arxiv_2303_08894.SimpleCode`, `Papers.arxiv_2303_08894.elSimple`,
  `Papers.arxiv_2303_08894.elSimple_prod_nat_nat`,
  `Papers.arxiv_2303_08894.simpleCodeOperad`,
  `Papers.arxiv_2303_08894.simpleCodeOperadLaws`: inductive Tarski universe closed under
  products and function spaces and its induced curried pullback `pullbackOperad elSimple
  typeOperad.{0}` (with `setsOperadOn` / `simpleSetsOperad` in `SetsOperad.lean`).
- `Papers.arxiv_2303_08894.simpleCodeOperad_multiComp_witness`,
  `Papers.arxiv_2303_08894.endOperadNat_singleSorted_witness`,
  `Papers.arxiv_2303_08894.endOperadNat_singleSorted_leftUnit_witness`: concrete non-degenerate
  witnesses for `simpleCodeOperad.multiComp`, single-colored `pullbackOperad` composition on `ℕ`,
  and single-colored left unity (`singleSorted_leftUnit`).

## Source correspondence

Corresponds to `CALCO23PaperArXiv.tex` (`arXiv:2303.08894`),
Subsection 3.2 (lines 445–484, Example 12).
-/

@[expose] public section

namespace Papers.arxiv_2303_08894

universe u v w

section PullbackOperad

/-- A Tarski universe in `Type v` consists of a type of codes `Code : Type u` together with an
injective decoding map `el : Code → Type v` realizing `Code` as a subset of `Type v`. -/
structure TarskiUniverse : Type (max (u + 1) (v + 1)) where
  /-- Type of syntactic type codes. -/
  Code : Type u
  /-- Semantic interpretation decoding each code to a type in `Type v`. -/
  el : Code → Type v
  /-- Injectivity of the decoding function `el`. -/
  el_injective : Function.Injective el

/-- Mapping a decoding function `el` over `bullet c i b` commutes with slotwise list
substitution. -/
theorem bullet_map {Code : Type u} {T : Type v} (el : Code → T)
    (c : List Code) (i : ℕ) (b : List Code) :
    (bullet c i b).map el = bullet (c.map el) i (b.map el) := by
  simp only [bullet_def, List.map_append, List.map_take, List.map_drop]

/-- Helper identifying `(c.map el).getD i (el d)` with `el (c.getD i d)` when `i < c.length`. -/
private lemma getD_map_of_lt {Code : Type u} {T : Type v} (el : Code → T)
    {c : List Code} {i : ℕ} (hi : i < c.length) (d : Code) :
    (c.map el).getD i (el d) = el (c.getD i d) := by
  have hi_map : i < (c.map el).length := by rw [List.length_map]; exact hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi_map, Option.getD_some, List.getElem_map]

/-- Pullback of a colored operad `O` on `Type v` along a decoding map `el : Code → Type v`,
restricting colors to codes in `Code`. -/
def pullbackOperad {Code : Type u} (el : Code → Type v)
    (O : ColoredOperad.{v + 1, w} (Type v)) : ColoredOperad.{u, w} Code where
  op d c := O.op (el d) (c.map el)
  unit c := O.unit (el c)
  permEquiv d c c' hc hperm :=
    O.permEquiv (el d) (c.map el) (c'.map el) (by rw [List.length_map]; exact hc) (hperm.map el)
  multiComp i n d ci b c hc hn hb hi hci fg :=
    have hi_c : i < c.length := hc ▸ hi
    have hc_map : (c.map el).length = n := by rw [List.length_map, hc]
    have hb_map : 1 ≤ (b.map el).length := by rw [List.length_map]; exact hb
    have hci_map : (c.map el).getD i (el d) = el ci := by
      rw [getD_map_of_lt el hi_c d, hci]
    cast (congrArg (O.op (el d)) (bullet_map el c i b).symm)
      (O.multiComp i n (el d) (el ci) (b.map el) (c.map el) hc_map hn hb_map hi hci_map fg)

/-- Auxiliary lemma collapsing two consecutive casts to a single cast. -/
private lemma cast_two_eq {α β γ : Type w} (h₁ : β = γ) (h₂ : α = β) (h₃ : α = γ) (x : α) :
    cast h₁ (cast h₂ x) = cast h₃ x := by
  subst h₂
  subst h₁
  rfl

/-- Auxiliary lemma identifying a three-fold cast with a two-fold cast via `cast h_base x = y`. -/
private lemma cast_three_eq_two_of_cast {α β γ δ ε ζ : Type w}
    (h₁ : γ = δ) (h₂ : β = γ) (h₃ : α = β)
    (h₄ : ζ = δ) (h₅ : ε = ζ) (h_base : α = ε)
    (x : α) (y : ε) (hxy : cast h_base x = y) :
    cast h₁ (cast h₂ (cast h₃ x)) = cast h₄ (cast h₅ y) := by
  subst h₃
  subst h₂
  subst h₁
  subst h₅
  subst h₄
  cases h_base
  exact hxy

/-- Auxiliary lemma transporting `O.multiComp` along equalities of the input lists `b` and `c`. -/
private lemma multiComp_congr_lists {C : Type u} (O : ColoredOperad.{u, w} C)
    {i n : ℕ} {d ci : C} {b₁ b₂ c₁ c₂ : List C}
    (hb_eq : b₁ = b₂) (hc_eq : c₁ = c₂)
    (hc₁ : c₁.length = n) (hn : 1 ≤ n) (hb₁ : 1 ≤ b₁.length) (hi : i < n)
    (hci₁ : c₁.getD i d = ci)
    (hc₂ : c₂.length = n) (hb₂ : 1 ≤ b₂.length) (hci₂ : c₂.getD i d = ci)
    (fg : O.op d c₁ × O.op ci b₁) :
    O.multiComp i n d ci b₁ c₁ hc₁ hn hb₁ hi hci₁ fg =
      cast (congrArg (O.op d) (by rw [hb_eq, hc_eq]))
        (O.multiComp i n d ci b₂ c₂ hc₂ hn hb₂ hi hci₂
          (cast (congrArg (O.op d) hc_eq) fg.1, cast (congrArg (O.op ci) hb_eq) fg.2)) := by
  subst hb_eq
  subst hc_eq
  rfl

/-- Pulling back a colored operad along `el : Code → Type v` preserves all four
`ColoredOperadLaws`. -/
theorem pullbackOperadLaws {Code : Type u} (el : Code → Type v)
    {O : ColoredOperad.{v + 1, w} (Type v)} (hO : ColoredOperadLaws O) :
    ColoredOperadLaws (pullbackOperad el O) where
  horizAssoc P := by
    rcases P with ⟨n, m, l, i, j, d, ci, cj, a, b, c, α, β, γ, hn, hm, hl, hij, hjn, hc, hb, ha,
      hci, hcj⟩
    dsimp only [pullbackOperad]
    have hi_c : i < c.length := hc ▸ Nat.lt_trans hij hjn
    have hj_c : j < c.length := hc ▸ hjn
    let P' : HorizAssocParams O :=
      { n := n, m := m, l := l, i := i, j := j
        d := el d, ci := el ci, cj := el cj
        a := a.map el, b := b.map el, c := c.map el
        α := α, β := β, γ := γ
        hn := hn, hm := hm, hl := hl, hij := hij, hjn := hjn
        hc := by rw [List.length_map, hc]
        hb := by rw [List.length_map, hb]
        ha := by rw [List.length_map, ha]
        hci := by rw [getD_map_of_lt el hi_c d, hci]
        hcj := by rw [getD_map_of_lt el hj_c d, hcj] }
    have h_base := hO.horizAssoc P'
    have h_get_ia : (bullet (c.map el) i (a.map el)).getD (l - 1 + j) (el d) = el cj := by
      rw [← ha, ← List.length_map (f := el) (as := a),
        bullet_getD_right hij (by rw [List.length_map]; exact hj_c)
          (by rw [List.length_map, ha]; exact hl) (el d),
        getD_map_of_lt el hj_c d, hcj]
    have h_lhs_step :
        O.multiComp (l - 1 + j) (n + l - 1) (el d) (el cj) (b.map el)
          ((bullet c i a).map el)
          (by rw [List.length_map, bullet_length hi_c, hc, ha])
          (Nat.le_trans (Nat.le_add_right 1 (l - 1))
            (by have := Nat.add_sub_cancel_left 1 (n - 1); omega))
          (by rw [List.length_map, hb]; exact hm)
          (by omega)
          (by rw [getD_map_of_lt el (by rw [bullet_length hi_c, hc, ha]; omega) d, ← ha,
              bullet_getD_right hij hj_c (ha ▸ hl) d, hcj])
          (cast (congrArg (O.op (el d)) (bullet_map el c i a).symm)
            (O.multiComp i n (el d) (el ci) (a.map el) (c.map el)
              (by rw [List.length_map, hc]) (Nat.le_trans (by decide) hn)
              (by rw [List.length_map, ha]; exact hl) (Nat.lt_trans hij hjn)
              (by rw [getD_map_of_lt el hi_c d, hci]) (α, β)), γ) =
        cast (congrArg (O.op (el d)) (by rw [bullet_map el c i a]))
          (O.multiComp (l - 1 + j) (n + l - 1) (el d) (el cj) (b.map el)
            (bullet (c.map el) i (a.map el))
            (by rw [bullet_length (by rw [List.length_map]; exact hi_c), List.length_map,
                List.length_map, hc, ha])
            (Nat.le_trans (Nat.le_add_right 1 (l - 1))
              (by have := Nat.add_sub_cancel_left 1 (n - 1); omega))
            (by rw [List.length_map, hb]; exact hm)
            (by omega)
            h_get_ia
            (O.multiComp i n (el d) (el ci) (a.map el) (c.map el)
              (by rw [List.length_map, hc]) (Nat.le_trans (by decide) hn)
              (by rw [List.length_map, ha]; exact hl) (Nat.lt_trans hij hjn)
              (by rw [getD_map_of_lt el hi_c d, hci]) (α, β), γ)) := by
      rw [multiComp_congr_lists O rfl (bullet_map el c i a)
        (hc₂ := by rw [bullet_length (by rw [List.length_map]; exact hi_c), List.length_map,
          List.length_map, hc, ha])
        (hb₂ := by rw [List.length_map, hb]; exact hm)
        (hci₂ := h_get_ia)]
      refine congrArg (cast _) (congrArg _ (Prod.ext ?_ rfl))
      exact cast_two_eq _ _ rfl _
    have h_rhs_step :
        O.multiComp i (n + m - 1) (el d) (el ci) (a.map el)
          ((bullet c j b).map el)
          (by rw [List.length_map, bullet_length hj_c, hc, hb])
          (Nat.le_trans (Nat.le_add_right 1 (m - 1))
            (by have := Nat.add_sub_cancel_left 1 (n - 1); omega))
          (by rw [List.length_map, ha]; exact hl)
          (by omega)
          (by rw [getD_map_of_lt el (by rw [bullet_length hj_c, hc, hb]; omega) d,
              bullet_getD_left (k := i) (i := j) hij hj_c d, hci])
          (cast (congrArg (O.op (el d)) (bullet_map el c j b).symm)
            (O.multiComp j n (el d) (el cj) (b.map el) (c.map el)
              (by rw [List.length_map, hc]) (Nat.le_trans (by decide) hn)
              (by rw [List.length_map, hb]; exact hm) hjn
              (by rw [getD_map_of_lt el hj_c d, hcj]) (α, γ)), β) =
        cast (congrArg (O.op (el d)) (by rw [bullet_map el c j b]))
          (O.multiComp i (n + m - 1) (el d) (el ci) (a.map el)
            (bullet (c.map el) j (b.map el))
            (by rw [bullet_length (by rw [List.length_map]; exact hj_c), List.length_map,
                List.length_map, hc, hb])
            (Nat.le_trans (Nat.le_add_right 1 (m - 1))
              (by have := Nat.add_sub_cancel_left 1 (n - 1); omega))
            (by rw [List.length_map, ha]; exact hl)
            (by omega)
            (by rw [bullet_getD_left (k := i) (i := j) hij
                  (by rw [List.length_map]; exact hj_c) (el d),
                getD_map_of_lt el hi_c d, hci])
            (O.multiComp j n (el d) (el cj) (b.map el) (c.map el)
              (by rw [List.length_map, hc]) (Nat.le_trans (by decide) hn)
              (by rw [List.length_map, hb]; exact hm) hjn
              (by rw [getD_map_of_lt el hj_c d, hcj]) (α, γ), β)) := by
      rw [multiComp_congr_lists O rfl (bullet_map el c j b)
        (hc₂ := by rw [bullet_length (by rw [List.length_map]; exact hj_c), List.length_map,
          List.length_map, hc, hb])
        (hb₂ := by rw [List.length_map, ha]; exact hl)
        (hci₂ := by rw [bullet_getD_left (k := i) (i := j) hij
            (by rw [List.length_map]; exact hj_c) (el d),
          getD_map_of_lt el hi_c d, hci])]
      refine congrArg (cast _) (congrArg _ (Prod.ext ?_ rfl))
      exact cast_two_eq _ _ rfl _
    rw [h_lhs_step, h_rhs_step]
    exact cast_three_eq_two_of_cast _ _ _ _ _ _ _ _ h_base
  vertAssoc k m n i j d ci bj a b c hn hm hk hi hj hc hb ha hci hbj α β γ := by
    dsimp only [pullbackOperad]
    have hi_c : i < c.length := hc ▸ hi
    have hj_b : j < b.length := hb ▸ hj
    have hb_getD_eq : b.getD j d = b.getD j ci := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_b, Option.getD_some]
    have h_base := hO.vertAssoc k m n i j (el d) (el ci) (el bj)
      (a.map el) (b.map el) (c.map el) hn hm hk hi hj
      (by rw [List.length_map, hc]) (by rw [List.length_map, hb]) (by rw [List.length_map, ha])
      (by rw [getD_map_of_lt el hi_c d, hci]) (by rw [getD_map_of_lt el hj_b ci, hbj]) α β γ
    have h_lhs_step :
        O.multiComp (i + j) (n + m - 1) (el d) (el bj) (a.map el)
          ((bullet c i b).map el)
          (by rw [List.length_map, bullet_length hi_c, hc, hb])
          (by omega)
          (by rw [List.length_map, ha]; exact hk)
          (by omega)
          (by rw [getD_map_of_lt el (by rw [bullet_length hi_c, hc, hb]; omega) d,
              bullet_getD_mid (Nat.le_of_lt hi_c) hj_b d, hb_getD_eq, hbj])
          (cast (congrArg (O.op (el d)) (bullet_map el c i b).symm)
            (O.multiComp i n (el d) (el ci) (b.map el) (c.map el)
              (by rw [List.length_map, hc]) hn (by rw [List.length_map, hb]; exact hm) hi
              (by rw [getD_map_of_lt el hi_c d, hci]) (α, β)), γ) =
        cast (congrArg (O.op (el d)) (by rw [bullet_map el c i b]))
          (O.multiComp (i + j) (n + m - 1) (el d) (el bj) (a.map el)
            (bullet (c.map el) i (b.map el))
            (by rw [bullet_length (by rw [List.length_map]; exact hi_c), List.length_map,
                List.length_map, hc, hb])
            (by omega)
            (by rw [List.length_map, ha]; exact hk)
            (by omega)
            (by rw [bullet_getD_mid (by rw [List.length_map]; exact Nat.le_of_lt hi_c)
                  (by rw [List.length_map]; exact hj_b) (el d),
                getD_map_of_lt el hj_b d, hb_getD_eq, hbj])
            (O.multiComp i n (el d) (el ci) (b.map el) (c.map el)
              (by rw [List.length_map, hc]) hn (by rw [List.length_map, hb]; exact hm) hi
              (by rw [getD_map_of_lt el hi_c d, hci]) (α, β), γ)) := by
      rw [multiComp_congr_lists O rfl (bullet_map el c i b)
        (hc₂ := by rw [bullet_length (by rw [List.length_map]; exact hi_c), List.length_map,
          List.length_map, hc, hb])
        (hb₂ := by rw [List.length_map, ha]; exact hk)
        (hci₂ := by rw [bullet_getD_mid (by rw [List.length_map]; exact Nat.le_of_lt hi_c)
            (by rw [List.length_map]; exact hj_b) (el d),
          getD_map_of_lt el hj_b d, hb_getD_eq, hbj])]
      refine congrArg (cast _) (congrArg _ (Prod.ext ?_ rfl))
      exact cast_two_eq _ _ rfl _
    have h_rhs_step :
        O.multiComp i n (el d) (el ci) ((bullet b j a).map el) (c.map el)
          (by rw [List.length_map, hc]) hn
          (by rw [List.length_map, bullet_length hj_b, hb, ha]; omega)
          hi (by rw [getD_map_of_lt el hi_c d, hci])
          (α, cast (congrArg (O.op (el ci)) (bullet_map el b j a).symm)
            (O.multiComp j m (el ci) (el bj) (a.map el) (b.map el)
              (by rw [List.length_map, hb]) hm (by rw [List.length_map, ha]; exact hk) hj
              (by rw [getD_map_of_lt el hj_b ci, hbj]) (β, γ))) =
        cast (congrArg (O.op (el d)) (by rw [bullet_map el b j a]))
          (O.multiComp i n (el d) (el ci) (bullet (b.map el) j (a.map el)) (c.map el)
            (by rw [List.length_map, hc]) hn
            (by rw [bullet_length (by rw [List.length_map]; exact hj_b), List.length_map,
                List.length_map, hb, ha]; omega)
            hi (by rw [getD_map_of_lt el hi_c d, hci])
            (α, O.multiComp j m (el ci) (el bj) (a.map el) (b.map el)
              (by rw [List.length_map, hb]) hm (by rw [List.length_map, ha]; exact hk) hj
              (by rw [getD_map_of_lt el hj_b ci, hbj]) (β, γ))) := by
      rw [multiComp_congr_lists O (bullet_map el b j a) rfl
        (hc₂ := by rw [List.length_map, hc])
        (hb₂ := by rw [bullet_length (by rw [List.length_map]; exact hj_b), List.length_map,
          List.length_map, hb, ha]; omega)
        (hci₂ := by rw [getD_map_of_lt el hi_c d, hci])]
      refine congrArg (cast _) (congrArg _ (Prod.ext rfl ?_))
      exact cast_two_eq _ _ rfl _
    rw [h_lhs_step, h_rhs_step]
    exact cast_three_eq_two_of_cast _ _ _ _ _ _ _ _ h_base
  leftUnit n d c hn hc α := by
    dsimp only [pullbackOperad]
    have h_base := hO.leftUnit n (el d) (c.map el) hn (by rw [List.length_map, hc]) α
    exact (cast_two_eq _ _ _ _).trans h_base
  rightUnit n i d ci c hn hi hc hci α := by
    dsimp only [pullbackOperad]
    have hi_c : i < c.length := hc ▸ hi
    have h_base := hO.rightUnit n i (el d) (el ci) (c.map el) hn hi
      (by rw [List.length_map, hc]) (by rw [getD_map_of_lt el hi_c d, hci]) α
    exact (cast_two_eq _ _ _ _).trans h_base

end PullbackOperad

section Example12

/-- Base type sigils `B = {N, U, B}` from Example 12 of `arXiv:2303.08894`. -/
inductive BaseSigil : Type
  /-- Sigil `N` denoting the natural numbers `ℕ`. -/
  | nat
  /-- Sigil `U` denoting the unit type `PUnit`. -/
  | unit
  /-- Sigil `B` denoting the Boolean type `Bool`. -/
  | bool
  deriving DecidableEq, Repr

/-- Interpretation `I : BaseSigil → Type` mapping `N ↦ ℕ`, `U ↦ PUnit`, and `B ↦ Bool`. -/
def interpBase : BaseSigil → Type
  | .nat => ℕ
  | .unit => PUnit
  | .bool => Bool

/-- The base sigil interpretation `interpBase` is injective (`ℕ`, `PUnit`, and `Bool` have
pairwise distinct cardinalities). -/
theorem interpBase_injective : Function.Injective interpBase := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> dsimp [interpBase] at h
  · rfl
  · exfalso
    have h_sub : Subsingleton ℕ := h ▸ (inferInstance : Subsingleton PUnit)
    exact Nat.zero_ne_one (Subsingleton.elim 0 1)
  · exfalso
    have h_fin : Fintype ℕ := h ▸ (inferInstance : Fintype Bool)
    exact Fintype.false h_fin
  · exfalso
    have h_sub : Subsingleton ℕ := h.symm ▸ (inferInstance : Subsingleton PUnit)
    exact Nat.zero_ne_one (Subsingleton.elim 0 1)
  · rfl
  · exfalso
    have h_sub : Subsingleton Bool := h.symm ▸ (inferInstance : Subsingleton PUnit)
    exact Bool.false_ne_true (Subsingleton.elim false true)
  · exfalso
    have h_fin : Fintype ℕ := h.symm ▸ (inferInstance : Fintype Bool)
    exact Fintype.false h_fin
  · exfalso
    have h_sub : Subsingleton Bool := h ▸ (inferInstance : Subsingleton PUnit)
    exact Bool.false_ne_true (Subsingleton.elim false true)
  · rfl

/-- The three-sigil base Tarski universe `{N, U, B}` from Example 12. -/
def baseTarskiUniverse : TarskiUniverse.{0, 0} where
  Code := BaseSigil
  el := interpBase
  el_injective := interpBase_injective

/-- Inductive code type `T` of Example 12 generated by base sigils `Ty`, binary products `p`,
and function spaces `fn`. -/
inductive SimpleCode : Type
  /-- Embeds a base type sigil `b : BaseSigil` into `SimpleCode`. -/
  | ty : BaseSigil → SimpleCode
  /-- Product type code `p t t'` decoding to `elSimple t × elSimple t'`. -/
  | prod : SimpleCode → SimpleCode → SimpleCode
  /-- Function type code `fn t t'` decoding to `elSimple t → elSimple t'`. -/
  | fn : SimpleCode → SimpleCode → SimpleCode
  deriving DecidableEq, Repr

/-- Recursive interpretation `El : SimpleCode → Type` decoding codes to Lean types. -/
def elSimple : SimpleCode → Type
  | .ty t => interpBase t
  | .prod t t' => elSimple t × elSimple t'
  | .fn t t' => elSimple t → elSimple t'

/-- Explicit decoding identity from Example 12: `El (p (Ty N) (Ty N)) = ℕ × ℕ`. -/
theorem elSimple_prod_nat_nat :
    elSimple (.prod (.ty .nat) (.ty .nat)) = (ℕ × ℕ) := rfl

/-- The restricted colored operad on `SimpleCode` obtained by pulling back `typeOperad.{0}`
along `elSimple`. -/
noncomputable def simpleCodeOperad : ColoredOperad.{0, 0} SimpleCode :=
  pullbackOperad elSimple typeOperad.{0}

/-- The restricted colored operad `simpleCodeOperad` satisfies all four `ColoredOperadLaws`. -/
theorem simpleCodeOperadLaws : ColoredOperadLaws simpleCodeOperad :=
  pullbackOperadLaws elSimple typeOperadLaws.{0}

/-- Non-degenerate concrete witness for `simpleCodeOperad.multiComp`: substituting
`β : ℕ → ℕ → ℕ` (`fun u v ↦ u * v + 1`) at slot `0` of `α : ℕ → Bool → ℕ`
(`fun x flag ↦ if flag then x + 10 else x`) and evaluating at `(3, 4, true)` yields `23`. -/
theorem simpleCodeOperad_multiComp_witness :
    let c : List SimpleCode := [.ty .nat, .ty .bool]
    let b : List SimpleCode := [.ty .nat, .ty .nat]
    let α : ℕ → Bool → ℕ := fun x flag ↦ if flag then x + 10 else x
    let β : ℕ → ℕ → ℕ := fun u v ↦ u * v + 1
    let f : ℕ → ℕ → Bool → ℕ :=
      simpleCodeOperad.multiComp 0 2 (.ty .nat) (.ty .nat) b c
        rfl (by decide) (by decide) (by decide) rfl (α, β)
    f 3 4 true = (23 : ℕ) := by
  rfl

/-- Non-degenerate concrete witness for the single-colored pullback endomorphism operad
`pullbackOperad (fun _ : PUnit ↦ ℕ) typeOperad.{0}`: composing `α := fun x y ↦ x + 2 * y` at
slot `1` with `β := fun u v ↦ u * v + 1` via `singleSortedMultiComp` and evaluating on `(3, 4, 5)`
yields `3 + 2 * (4 * 5 + 1) = 45`. -/
theorem endOperadNat_singleSorted_witness :
    let endNat : ColoredOperad.{0, 0} PUnit :=
      pullbackOperad (fun _ : PUnit ↦ ℕ) typeOperad.{0}
    let α : singleSortedOp endNat 2 := fun x y ↦ x + 2 * y
    let β : singleSortedOp endNat 2 := fun u v ↦ u * v + 1
    singleSortedMultiComp endNat (i := 1) (by decide) (by decide) (by decide) α β
      3 4 5 = (45 : ℕ) := by
  rfl

/-- Non-degenerate concrete left-unity witness for the single-colored pullback operad
`pullbackOperad (fun _ : PUnit ↦ ℕ) typeOperad.{0}`: composing `singleSortedUnit` at slot `0` with
`α := fun x y ↦ x + 2 * y` recovers `α` via `singleSorted_leftUnit`, yielding `11` on `(3, 4)`. -/
theorem endOperadNat_singleSorted_leftUnit_witness :
    let endNat : ColoredOperad.{0, 0} PUnit :=
      pullbackOperad (fun _ : PUnit ↦ ℕ) typeOperad.{0}
    let α : singleSortedOp endNat 2 := fun x y ↦ x + 2 * y
    singleSortedMultiComp endNat (i := 0) (Nat.le_refl 1) (by decide) Nat.zero_lt_one
      (singleSortedUnit endNat) α 3 4 = (11 : ℕ) := by
  intro endNat α
  have h_unit :=
    singleSorted_leftUnit endNat (pullbackOperadLaws (fun _ : PUnit ↦ ℕ) typeOperadLaws.{0})
      (by decide) α
  have h_cast :
      singleSortedMultiComp endNat (i := 0) (Nat.le_refl 1) (by decide) Nat.zero_lt_one
        (singleSortedUnit endNat) α = α := by
    refine Eq.trans ?_ h_unit
    exact (cast_eq _ _).symm
  exact (congrFun (congrFun h_cast 3) 4).trans rfl

end Example12

end Papers.arxiv_2303_08894
