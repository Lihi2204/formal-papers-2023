module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
public import Papers.arxiv_2309_09999.ExtremumMPG
public import Papers.arxiv_2309_09999.BlockTree

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import Papers.arxiv_2309_09999.CycleSeparation

/-!
# Renewal $e$-Diamonds of Types A and B in $EP$ (`sec:ediamond`)

Formalizes Section 11 (*"$e$-diamond everywhere in $EP$"*, `RGB2_nolineno.tex:404-535`) of
`arXiv:2309.09999v1`:

1. **Exhaustive outer-boundary classification on `4`-semi-MPGs**: defines `RGBTiling.IsTypeA`,
   `RGBTiling.IsTypeB`, `RGBTiling.IsTypeC`, and `RGBTiling.IsTypeD` on any `4`-semi-MPG and proves
   that every `RGBTiling` satisfies **exactly one** of the four types
   (`IsSemiMPG.four_type_trichotomy`), together with Klein `Fin 4`-coloring characterizations on the
   four outer boundary vertices `(a, S, b, N)`.
2. **Primitive $e$-Diamond Theorem (`thm:EPediamond`)**: on `Q = EP - {e}`, `RGBTiling` is nonempty,
   Types C and D are impossible (`not_isTypeC_of_ep`, `not_isTypeD_of_ep`), and every `RGBTiling` is
   either Type A (with dual simple even-length Kempe paths in the two non-outer colors,
   `ep_ediamond_typeA_chains`) or Type B (with a single simple even-length Kempe path in the third
   color, `ep_ediamond_typeB_chain`).
3. **Congruent Partnership and Exact `1 : 2` Cardinality Law (`thm:EPediamond2`)**: constructs the
   involutive component-switching map `IsSemiMPG.switchComponent` across the North vertex `N`,
   showing it coincides with `vcsColoring` (`IsSemiMPG.switchComponent_eq_vcsColoring`) and
   preserves `RGBTiling.IsCongruent` (`IsSemiMPG.isCongruent_switchComponent`), establishing
   `typeA_avoidsOuter_equiv_typeB_avoidsOuter`, existence (`exists_typeA_of_ep`,
   `exists_typeB_of_ep`), bidirectional congruent partnership, and `2 * #TypeA = #TypeB > 0`
   (`two_mul_ncard_typeA_eq_ncard_typeB_of_ep`, `ncard_typeA_ne_ncard_typeB_of_ep`).
4. **Opposite-Diagonal Flipping (`thm:EPNScolorable` & `3ω - 6` Corollary)**: proves that for every
   edge `e = ab` of `EP`, `EP - {e} ∪ {NS}` is a `4`-colorable MPG
   (`colorable_four_deleteEdge_addOpposite_of_ep`, `isMPG_epFlipEdgePlanarMap`), and as `e` ranges
   over `G.edgeSet` this yields `3|V| - 6` distinct `4`-colorable MPGs each differing from `EP` by
   one deleted edge and one added edge (`ncard_epFlippedGraphSet_eq_of_ep`).

## Main declarations

* `Papers.«arxiv-2309.09999».outerEdge`
* `Papers.«arxiv-2309.09999».RGBTiling.IsTypeA`, `Papers.«arxiv-2309.09999».RGBTiling.IsTypeB`,
  `Papers.«arxiv-2309.09999».RGBTiling.IsTypeC`, `Papers.«arxiv-2309.09999».RGBTiling.IsTypeD`,
  `Papers.«arxiv-2309.09999».IsSemiMPG.four_type_trichotomy`
* `Papers.«arxiv-2309.09999».mpgDeleteEdge`, `Papers.«arxiv-2309.09999».epDeleteEdge`,
  `Papers.«arxiv-2309.09999».colorable_four_iff_exists_typeC_or_typeD`
* `Papers.«arxiv-2309.09999».ep_ediamond_typeA_or_typeB`,
  `Papers.«arxiv-2309.09999».ep_ediamond_typeA_chains`,
  `Papers.«arxiv-2309.09999».ep_ediamond_typeB_chain`
* `Papers.«arxiv-2309.09999».EdgeColor.swapOther`,
  `Papers.«arxiv-2309.09999».IsSemiMPG.switchComponent`,
  `Papers.«arxiv-2309.09999».IsSemiMPG.switchComponent_eq_vcsColoring`,
  `Papers.«arxiv-2309.09999».IsSemiMPG.isCongruent_switchComponent`,
  `Papers.«arxiv-2309.09999».typeA_avoidsOuter_equiv_typeB_avoidsOuter`,
  `Papers.«arxiv-2309.09999».exists_typeA_of_ep`, `Papers.«arxiv-2309.09999».exists_typeB_of_ep`,
  `Papers.«arxiv-2309.09999».two_mul_ncard_typeA_eq_ncard_typeB_of_ep`,
  `Papers.«arxiv-2309.09999».ncard_typeA_ne_ncard_typeB_of_ep`
* `Papers.«arxiv-2309.09999».colorable_four_deleteEdge_addOpposite_of_ep`,
  `Papers.«arxiv-2309.09999».epFlipEdgePlanarMap`,
  `Papers.«arxiv-2309.09999».isMPG_epFlipEdgePlanarMap`,
  `Papers.«arxiv-2309.09999».epFlippedGraphSet`,
  `Papers.«arxiv-2309.09999».ncard_epFlippedGraphSet_eq_of_ep`

## Source correspondence

* Section 11, exclusion of Types C and D (`RGB2_nolineno.tex:418-436`) ↔
  `IsSemiMPG.four_type_trichotomy`, `colorable_four_iff_exists_typeC_or_typeD`
* Theorem `thm:EPediamond` (`RGB2_nolineno.tex:441-448`) ↔
  `nonempty_rgbTiling_epDeleteEdge`, `ep_ediamond_typeA_or_typeB`, `ep_ediamond_typeA_chains`,
  `ep_ediamond_typeB_chain`
* Theorem `thm:EPediamond2` (`RGB2_nolineno.tex:465-470`) ↔
  `exists_typeA_of_ep`, `exists_typeB_of_ep`, `IsSemiMPG.isCongruent_switchComponent`,
  `forall_typeA_exists_typeB_switch_of_ep`, `forall_typeB_exists_typeA_switch_of_ep`,
  `two_mul_ncard_typeA_eq_ncard_typeB_of_ep`
* Theorem `thm:EPNScolorable` (`RGB2_nolineno.tex:516-522`) ↔
  `not_adj_ediamond_opposite_of_ep`, `colorable_four_deleteEdge_addOpposite_of_ep`
* Unlabelled Corollary (`RGB2_nolineno.tex:531-533`) ↔
  `isMPG_epFlipEdgePlanarMap`, `ncard_epFlippedGraphSet_eq_of_ep`

## Formalization Notes

* In `arXiv:2309.09999v1`, the display equation in `thm:EPediamond2` (`RGB2_nolineno.tex:468`)
  writes `#Type A = #Type B`. While each individual outer-color pattern of Type A (`4b`) is in
  bijection via North-component switching with a fixed-orientation Type B pattern (`2g` on North,
  `2b` on South), Type A comprises `3` monochromatic boundary patterns (`4r, 4g, 4b`) whereas Type B
  comprises `6` ordered dichromatic patterns `(c_N, c_S)` with `c_N ≠ c_S` (each Type A tiling
  avoids `2` outer colors and switches to `2` distinct Type B tilings, whereas each Type B tiling
  avoids `1` outer color and switches to `1` Type A tiling). Thus `2 * #Type A = #Type B` with
  `0 < #Type A`, so `#Type A ≠ #Type B` (`two_mul_ncard_typeA_eq_ncard_typeB_of_ep`,
  `ncard_typeA_ne_ncard_typeB_of_ep`).
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Boundary Patterns (Types A, B, C, D) on `4`-Semi-MPGs -/

section BoundaryTypes

variable {V : Type*}

/-- Transposition of `EdgeColor` fixing `c` and swapping the other two colors (`red` swaps
`green ↔ blue`, `green` swaps `red ↔ blue`, `blue` swaps `red ↔ green`). -/
def EdgeColor.swapOther : EdgeColor → Perm EdgeColor
  | .red => Equiv.swap .green .blue
  | .green => Equiv.swap .red .blue
  | .blue => Equiv.swap .red .green

@[simp]
theorem EdgeColor.swapOther_self (c : EdgeColor) : c.swapOther c = c := by
  cases c <;> decide

@[simp]
theorem EdgeColor.swapOther_swapOther (c d : EdgeColor) : c.swapOther (c.swapOther d) = d := by
  cases c <;> cases d <;> decide

theorem EdgeColor.swapOther_ne_self {c d : EdgeColor} (h : d ≠ c) : c.swapOther d ≠ d := by
  cases c <;> cases d <;> first | exact (h rfl).elim | decide

theorem EdgeColor.swapOther_eq_of_ne {c d₁ d₂ : EdgeColor} (h1 : d₁ ≠ c) (h2 : d₂ ≠ c)
    (hne : d₁ ≠ d₂) : c.swapOther d₁ = d₂ := by
  cases c <;> cases d₁ <;> cases d₂ <;>
    first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (hne rfl).elim | rfl

private lemma klein_sub_eq_add (x y : ZMod 2 × ZMod 2) : x - y = x + y := by
  rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
  exact Prod.ext (by rw [sub_eq_add_neg, CharTwo.neg_eq]) (by rw [sub_eq_add_neg, CharTwo.neg_eq])

private lemma klein_add_self_zero (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  rcases x with ⟨x₁, x₂⟩
  exact Prod.ext (CharTwo.add_self_eq_zero x₁) (CharTwo.add_self_eq_zero x₂)

theorem EdgeColor.swapOther_toKlein {c d : EdgeColor} (h : d ≠ c) :
    (c.swapOther d).toKlein = d.toKlein + c.toKlein := by
  have h3 : d ≠ c ∧ c ≠ c.swapOther d ∧ d ≠ c.swapOther d := by
    cases c <;> cases d <;> first | exact (h rfl).elim | decide
  have hsum := (EdgeColor.toKlein_add_three_eq_zero_iff d c (c.swapOther d)).mpr h3
  have h' := congrArg (fun x ↦ x + (d.toKlein + c.toKlein)) hsum
  have hlhs : d.toKlein + c.toKlein + (c.swapOther d).toKlein + (d.toKlein + c.toKlein) =
      (c.swapOther d).toKlein := by
    calc d.toKlein + c.toKlein + (c.swapOther d).toKlein + (d.toKlein + c.toKlein)
        = (c.swapOther d).toKlein + ((d.toKlein + c.toKlein) + (d.toKlein + c.toKlein)) := by abel
      _ = (c.swapOther d).toKlein := by rw [klein_add_self_zero, add_zero]
  rw [hlhs, zero_add] at h'
  exact h'

private lemma klein_four_zero_iff (c₀ c₁ c₂ c₃ : EdgeColor) :
    c₀.toKlein + c₁.toKlein + c₂.toKlein + c₃.toKlein = 0 ↔
      (c₀ = c₁ ∧ c₁ = c₂ ∧ c₂ = c₃) ∨
      (c₂ ≠ c₀ ∧ c₂ = c₃ ∧ c₀ = c₁) ∨
      (c₃ ≠ c₁ ∧ c₃ = c₀ ∧ c₁ = c₂) ∨
      (c₃ ≠ c₀ ∧ c₃ = c₁ ∧ c₀ = c₂) := by
  by_cases h01 : c₀ = c₁
  · subst h01; rw [klein_add_self_zero, zero_add]
    have h23 : c₂.toKlein + c₃.toKlein = 0 ↔ c₂ = c₃ :=
      ⟨fun h ↦ EdgeColor.toKlein_injective
        (by simpa [add_assoc, klein_add_self_zero] using congrArg (· + c₃.toKlein) h),
       fun h ↦ h ▸ klein_add_self_zero _⟩
    rw [h23]; cases c₀ <;> cases c₂ <;> cases c₃ <;> decide
  · rw [← EdgeColor.swapOther_toKlein h01, add_assoc, ← add_assoc (c₁.swapOther c₀).toKlein,
      EdgeColor.toKlein_add_three_eq_zero_iff]
    revert h01; cases c₀ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;> decide

/-- The `k`-th undirected edge along the outer face cycle starting at `d_out` in `M`. On an
$e$-diamond `4`-semi-MPG with `d_out` (`a → S`), `k = 0, 1, 2, 3` enumerate `s(a, S)`, `s(S, b)`,
`s(b, N)`, and `s(N, a)` respectively. -/
def outerEdge {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (k : ℕ) : Sym2 V :=
  s(((M.facePerm ^ k) d_out).fst, ((M.facePerm ^ k) d_out).snd)

@[simp]
theorem outerEdge_def {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (k : ℕ) :
    outerEdge M d_out k = s(((M.facePerm ^ k) d_out).fst, ((M.facePerm ^ k) d_out).snd) := by rfl

theorem outerEdge_mem_edgeSet {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (k : ℕ) :
    outerEdge M d_out k ∈ G.edgeSet :=
  ((M.facePerm ^ k) d_out).adj

/-- **Type A** outer boundary pattern (`RGB2_nolineno.tex:427, 445`): all four edges `0, 1, 2, 3`
along the `4`-gon outer face share a single color `c`. -/
def RGBTiling.IsTypeA {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) : Prop :=
  ∃ c : EdgeColor,
    T.color (outerEdge M d_out 0) = c ∧ T.color (outerEdge M d_out 1) = c ∧
    T.color (outerEdge M d_out 2) = c ∧ T.color (outerEdge M d_out 3) = c

/-- **Type B** outer boundary pattern (`RGB2_nolineno.tex:427, 446`): North-`∧` edges (`2, 3`) share
one color `c_N` and South-`∨` edges (`0, 1`) share a distinct color `c_S ≠ c_N`. -/
def RGBTiling.IsTypeB {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) : Prop :=
  ∃ c_N c_S : EdgeColor, c_N ≠ c_S ∧
    T.color (outerEdge M d_out 2) = c_N ∧ T.color (outerEdge M d_out 3) = c_N ∧
    T.color (outerEdge M d_out 0) = c_S ∧ T.color (outerEdge M d_out 1) = c_S

/-- **Type C** outer boundary pattern (`RGB2_nolineno.tex:424-427`, middle graph of Figure 26):
edges `3, 0` incident to `a` share one color `c₁` and edges `1, 2` incident to `b` share a distinct
color `c₂ ≠ c₁`. -/
def RGBTiling.IsTypeC {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) : Prop :=
  ∃ c₁ c₂ : EdgeColor, c₁ ≠ c₂ ∧
    T.color (outerEdge M d_out 3) = c₁ ∧ T.color (outerEdge M d_out 0) = c₁ ∧
    T.color (outerEdge M d_out 1) = c₂ ∧ T.color (outerEdge M d_out 2) = c₂

/-- **Type D** outer boundary pattern (`RGB2_nolineno.tex:424-427`, right graph of Figure 26):
opposite edges `3, 1` share one color `c₁` and opposite edges `0, 2` share a distinct color
`c₂ ≠ c₁`. -/
def RGBTiling.IsTypeD {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) : Prop :=
  ∃ c₁ c₂ : EdgeColor, c₁ ≠ c₂ ∧
    T.color (outerEdge M d_out 3) = c₁ ∧ T.color (outerEdge M d_out 1) = c₁ ∧
    T.color (outerEdge M d_out 0) = c₂ ∧ T.color (outerEdge M d_out 2) = c₂

@[simp]
theorem RGBTiling.isTypeA_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) :
    T.IsTypeA ↔ ∃ c : EdgeColor,
      T.color (outerEdge M d_out 0) = c ∧ T.color (outerEdge M d_out 1) = c ∧
      T.color (outerEdge M d_out 2) = c ∧ T.color (outerEdge M d_out 3) = c := Iff.rfl

@[simp]
theorem RGBTiling.isTypeB_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) :
    T.IsTypeB ↔ ∃ c_N c_S : EdgeColor, c_N ≠ c_S ∧
      T.color (outerEdge M d_out 2) = c_N ∧ T.color (outerEdge M d_out 3) = c_N ∧
      T.color (outerEdge M d_out 0) = c_S ∧ T.color (outerEdge M d_out 1) = c_S := Iff.rfl

@[simp]
theorem RGBTiling.isTypeC_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) :
    T.IsTypeC ↔ ∃ c₁ c₂ : EdgeColor, c₁ ≠ c₂ ∧
      T.color (outerEdge M d_out 3) = c₁ ∧ T.color (outerEdge M d_out 0) = c₁ ∧
      T.color (outerEdge M d_out 1) = c₂ ∧ T.color (outerEdge M d_out 2) = c₂ := Iff.rfl

@[simp]
theorem RGBTiling.isTypeD_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) :
    T.IsTypeD ↔ ∃ c₁ c₂ : EdgeColor, c₁ ≠ c₂ ∧
      T.color (outerEdge M d_out 3) = c₁ ∧ T.color (outerEdge M d_out 1) = c₁ ∧
      T.color (outerEdge M d_out 0) = c₂ ∧ T.color (outerEdge M d_out 2) = c₂ := Iff.rfl

private lemma four_semi_outer_adj {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (hM : IsSemiMPG M d_out 4) :
    let a := d_out.fst
    let S := (M.facePerm d_out).fst
    let b := ((M.facePerm ^ 2) d_out).fst
    let N := ((M.facePerm ^ 3) d_out).fst
    outerEdge M d_out 0 = s(a, S) ∧ G.Adj a S ∧
    outerEdge M d_out 1 = s(S, b) ∧ G.Adj S b ∧
    outerEdge M d_out 2 = s(b, N) ∧ G.Adj b N ∧
    outerEdge M d_out 3 = s(N, a) ∧ G.Adj N a := by
  intro a S b N
  have hfix4 : (M.facePerm ^ 4) d_out = d_out := by
    have h : (M.facePerm ^ Function.minimalPeriod M.facePerm d_out) d_out = d_out := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.facePerm) (x := d_out)
    rwa [hM.2.2.1] at h
  have hs0 : d_out.snd = S := (M.facePerm_fst d_out).symm
  have hs1 : (M.facePerm d_out).snd = b := by
    have h : ((M.facePerm ^ 2) d_out).fst = (M.facePerm d_out).snd := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    exact h.symm
  have hs2 : ((M.facePerm ^ 2) d_out).snd = N := by
    have h : ((M.facePerm ^ 3) d_out).fst = ((M.facePerm ^ 2) d_out).snd := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Perm.mul_apply, M.facePerm_fst]
    exact h.symm
  have hs3 : ((M.facePerm ^ 3) d_out).snd = a := by
    have h := M.facePerm_fst ((M.facePerm ^ 3) d_out)
    rw [← Perm.mul_apply, ← pow_succ', hfix4] at h
    exact h.symm
  have he0 : outerEdge M d_out 0 = s(a, S) := by rw [outerEdge_def, pow_zero, Perm.one_apply, hs0]
  have he1 : outerEdge M d_out 1 = s(S, b) := by rw [outerEdge_def, pow_one, hs1]
  have he2 : outerEdge M d_out 2 = s(b, N) := by rw [outerEdge_def, hs2]
  have he3 : outerEdge M d_out 3 = s(N, a) := by rw [outerEdge_def, hs3]
  exact ⟨he0, hs0 ▸ d_out.adj, he1, hs1 ▸ (M.facePerm d_out).adj,
    he2, hs2 ▸ ((M.facePerm ^ 2) d_out).adj, he3, hs3 ▸ ((M.facePerm ^ 3) d_out).adj⟩

private lemma outer_four_klein_sum_zero [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (hM : IsSemiMPG M d_out 4) (T : RGBTiling M d_out) :
    (T.color (outerEdge M d_out 0)).toKlein + (T.color (outerEdge M d_out 1)).toKlein +
    (T.color (outerEdge M d_out 2)).toKlein + (T.color (outerEdge M d_out 3)).toKlein = 0 := by
  obtain ⟨φ, hφ⟩ := hM.exists_klein_coloring_of_rgbTiling T
  obtain ⟨he0, haS, he1, hSb, he2, hbN, he3, hNa⟩ := four_semi_outer_adj hM
  rw [he0, he1, he2, he3, ← hφ haS, ← hφ hSb, ← hφ hbN, ← hφ hNa]
  abel

private lemma four_type_of_klein_sum_zero {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (T : RGBTiling M d_out)
    (h0 : (T.color (outerEdge M d_out 0)).toKlein + (T.color (outerEdge M d_out 1)).toKlein +
      (T.color (outerEdge M d_out 2)).toKlein + (T.color (outerEdge M d_out 3)).toKlein = 0) :
    (T.IsTypeA ∧ ¬ T.IsTypeB ∧ ¬ T.IsTypeC ∧ ¬ T.IsTypeD) ∨
    (T.IsTypeB ∧ ¬ T.IsTypeA ∧ ¬ T.IsTypeC ∧ ¬ T.IsTypeD) ∨
    (T.IsTypeC ∧ ¬ T.IsTypeA ∧ ¬ T.IsTypeB ∧ ¬ T.IsTypeD) ∨
    (T.IsTypeD ∧ ¬ T.IsTypeA ∧ ¬ T.IsTypeB ∧ ¬ T.IsTypeC) := by
  have hsum := (klein_four_zero_iff _ _ _ _).mp h0
  have hnotAB : T.IsTypeA → ¬ T.IsTypeB := fun ⟨_, h0, _, h2, _⟩ ⟨_, _, hne, hN, _, hS, _⟩ ↦
    hne (hN.symm.trans (h2.trans (h0.symm.trans hS)))
  have hnotAC : T.IsTypeA → ¬ T.IsTypeC := fun ⟨_, h0, h1, _, _⟩ ⟨_, _, hne, _, h0', h1', _⟩ ↦
    hne (h0'.symm.trans (h0.trans (h1.symm.trans h1')))
  have hnotAD : T.IsTypeA → ¬ T.IsTypeD := fun ⟨_, h0, h1, _, _⟩ ⟨_, _, hne, _, h1', h0', _⟩ ↦
    hne (h1'.symm.trans (h1.trans (h0.symm.trans h0')))
  have hnotBC : T.IsTypeB → ¬ T.IsTypeC :=
    fun ⟨_, _, hne, _, h3, h0, _⟩ ⟨_, _, _, h3', h0', _, _⟩ ↦
      hne (h3.symm.trans (h3'.trans (h0'.symm.trans h0)))
  have hnotBD : T.IsTypeB → ¬ T.IsTypeD :=
    fun ⟨_, _, _, _, _, h0, h1⟩ ⟨_, _, hneD, _, h1', h0', _⟩ ↦
      hneD (h1'.symm.trans (h1.trans (h0.symm.trans h0')))
  have hnotCD : T.IsTypeC → ¬ T.IsTypeD :=
    fun ⟨_, _, _, h3, h0, _, _⟩ ⟨_, _, hneD, h3', _, h0', _⟩ ↦
      hneD (h3'.symm.trans (h3.trans (h0.symm.trans h0')))
  rcases hsum with ⟨h01, h12, h23⟩ | ⟨hne, h23, h01⟩ | ⟨hne, h30, h12⟩ | ⟨hne, h31, h02⟩
  · have hA : T.IsTypeA :=
      ⟨_, rfl, h01.symm, (h01.trans h12).symm, ((h01.trans h12).trans h23).symm⟩
    exact Or.inl ⟨hA, hnotAB hA, hnotAC hA, hnotAD hA⟩
  · have hB : T.IsTypeB := ⟨_, _, hne, rfl, h23.symm, rfl, h01.symm⟩
    exact Or.inr (Or.inl ⟨hB, fun hA ↦ hnotAB hA hB, hnotBC hB, hnotBD hB⟩)
  · have hC : T.IsTypeC := ⟨_, _, hne, rfl, h30.symm, rfl, h12.symm⟩
    exact Or.inr (Or.inr (Or.inl ⟨hC, fun hA ↦ hnotAC hA hC, fun hB ↦ hnotBC hB hC, hnotCD hC⟩))
  · have hD : T.IsTypeD := ⟨_, _, hne, rfl, h31.symm, rfl, h02.symm⟩
    exact Or.inr (Or.inr (Or.inr
      ⟨hD, fun hA ↦ hnotAD hA hD, fun hB ↦ hnotBD hB hD, fun hC ↦ hnotCD hC hD⟩))

/-- **Exhaustive and Mutually Exclusive Classification of `4`-Semi-MPG Boundary Tilings
(`RGB2_nolineno.tex:418-428`)**: on any finite `4`-semi-MPG `(M, d_out)`, every
`T : RGBTiling M d_out` satisfies **exactly one** of `IsTypeA`, `IsTypeB`, `IsTypeC`, `IsTypeD`. -/
theorem IsSemiMPG.four_type_trichotomy [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (hM : IsSemiMPG M d_out 4) (T : RGBTiling M d_out) :
    (T.IsTypeA ∧ ¬ T.IsTypeB ∧ ¬ T.IsTypeC ∧ ¬ T.IsTypeD) ∨
    (T.IsTypeB ∧ ¬ T.IsTypeA ∧ ¬ T.IsTypeC ∧ ¬ T.IsTypeD) ∨
    (T.IsTypeC ∧ ¬ T.IsTypeA ∧ ¬ T.IsTypeB ∧ ¬ T.IsTypeD) ∨
    (T.IsTypeD ∧ ¬ T.IsTypeA ∧ ¬ T.IsTypeB ∧ ¬ T.IsTypeC) :=
  four_type_of_klein_sum_zero T (outer_four_klein_sum_zero hM T)

/-- Every `RGBTiling` on a finite $n$-semi-MPG is induced via `rgbTilingOfColoringFour` by an
explicit proper `Fin 4`-coloring of `G`. -/
theorem IsSemiMPG.exists_coloringFour_of_rgbTiling [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (T : RGBTiling M d_out) :
    ∃ C : G.Coloring (Fin 4), hM.rgbTilingOfColoringFour C = T := by
  obtain ⟨φ, hφ⟩ := hM.exists_klein_coloring_of_rgbTiling T
  let C : G.Coloring (Fin 4) :=
    Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ v)) fun {u v} huv heq ↦ by
      have hdiff := hφ huv
      rw [fin4EquivKlein.symm.injective heq, sub_self] at hdiff
      exact (EdgeColor.toKlein_ne_zero _) hdiff.symm
  refine ⟨C, RGBTiling.ext fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  apply EdgeColor.toKlein_injective
  rw [hM.rgbTilingOfColoringFour_toKlein C huv]
  change fin4EquivKlein (fin4EquivKlein.symm (φ v)) -
    fin4EquivKlein (fin4EquivKlein.symm (φ u)) = (T.color s(u, v)).toKlein
  rw [fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply, hφ huv]

/-- Vertex-coloring characterization of `IsTypeA`, `IsTypeB`, `IsTypeC`, `IsTypeD` on any
`4`-semi-MPG `(M, d_out)` with outer `4`-gon vertices `a, S, b, N`. -/
theorem IsSemiMPG.rgbTilingOfColoringFour_type_iff {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (hM : IsSemiMPG M d_out 4) (C : G.Coloring (Fin 4)) :
    let T := hM.rgbTilingOfColoringFour C
    let a := d_out.fst
    let S := (M.facePerm d_out).fst
    let b := ((M.facePerm ^ 2) d_out).fst
    let N := ((M.facePerm ^ 3) d_out).fst
    (T.IsTypeA ↔ C a = C b ∧ C N = C S) ∧
    (T.IsTypeB ↔ C a = C b ∧ C N ≠ C S) ∧
    (T.IsTypeC ↔ C a ≠ C b ∧ C N = C S) ∧
    (T.IsTypeD ↔ C a ≠ C b ∧ C N ≠ C S) := by
  intro T a S b N
  obtain ⟨he0, haS, he1, hSb, he2, hbN, he3, hNa⟩ := four_semi_outer_adj hM
  let ka := fin4EquivKlein (C a); let kS := fin4EquivKlein (C S)
  let kb := fin4EquivKlein (C b); let kN := fin4EquivKlein (C N)
  have hc0 : (T.color (outerEdge M d_out 0)).toKlein = kS - ka := by
    rw [he0, hM.rgbTilingOfColoringFour_toKlein C haS]
  have hc1 : (T.color (outerEdge M d_out 1)).toKlein = kb - kS := by
    rw [he1, hM.rgbTilingOfColoringFour_toKlein C hSb]
  have hc2 : (T.color (outerEdge M d_out 2)).toKlein = kN - kb := by
    rw [he2, hM.rgbTilingOfColoringFour_toKlein C hbN]
  have hc3 : (T.color (outerEdge M d_out 3)).toKlein = ka - kN := by
    rw [he3, hM.rgbTilingOfColoringFour_toKlein C hNa]
  have hab_iff : C a = C b ↔ T.color (outerEdge M d_out 0) = T.color (outerEdge M d_out 1) := by
    rw [← fin4EquivKlein.injective.eq_iff, ← EdgeColor.toKlein_injective.eq_iff, hc0, hc1,
      klein_sub_eq_add, klein_sub_eq_add]
    change ka = kb ↔ kS + ka = kb + kS
    rw [add_comm kb kS]; exact ⟨fun h ↦ by rw [h], fun h ↦ add_left_cancel h⟩
  have hNS_iff : C N = C S ↔ T.color (outerEdge M d_out 3) = T.color (outerEdge M d_out 0) := by
    rw [← fin4EquivKlein.injective.eq_iff, ← EdgeColor.toKlein_injective.eq_iff, hc3, hc0,
      klein_sub_eq_add, klein_sub_eq_add]
    change kN = kS ↔ ka + kN = kS + ka
    rw [add_comm kS ka]; exact ⟨fun h ↦ by rw [h], fun h ↦ add_left_cancel h⟩
  have hsum_zero : (T.color (outerEdge M d_out 0)).toKlein +
      (T.color (outerEdge M d_out 1)).toKlein +
      (T.color (outerEdge M d_out 2)).toKlein +
      (T.color (outerEdge M d_out 3)).toKlein = 0 := by rw [hc0, hc1, hc2, hc3]; abel
  rcases four_type_of_klein_sum_zero T hsum_zero with
    ⟨hA, hnB, hnC, hnD⟩ | ⟨hB, hnA, hnC, hnD⟩ | ⟨hC, hnA, hnB, hnD⟩ | ⟨hD, hnA, hnB, hnC⟩
  · have ⟨c, h0, h1, _, h3⟩ := hA
    have hab : C a = C b := hab_iff.mpr (h0.trans h1.symm)
    have hNS : C N = C S := hNS_iff.mpr (h3.trans h0.symm)
    tauto
  · have ⟨_, _, hne, _, h3, h0, h1⟩ := hB
    have hab : C a = C b := hab_iff.mpr (h0.trans h1.symm)
    have hNS : C N ≠ C S := fun h ↦ hne (h3.symm.trans ((hNS_iff.mp h).trans h0))
    tauto
  · have ⟨_, _, hne, h3, h0, h1, _⟩ := hC
    have hab : C a ≠ C b := fun h ↦ hne (h0.symm.trans ((hab_iff.mp h).trans h1))
    have hNS : C N = C S := hNS_iff.mpr (h3.trans h0.symm)
    tauto
  · have ⟨_, _, hne, h3, h1, h0, _⟩ := hD
    have hab : C a ≠ C b := fun h ↦ hne (h1.symm.trans ((hab_iff.mp h).symm.trans h0))
    have hNS : C N ≠ C S := fun h ↦ hne (h3.symm.trans ((hNS_iff.mp h).trans h0))
    tauto

end BoundaryTypes

/-! ### 2. $e$-Diamond Deletion Maps and Theorem `thm:EPediamond` -/

section EPEDiamond

variable {V : Type*}

/-- The `4`-semi-MPG planar map `M - {e}` obtained by deleting edge `d₀` from a finite MPG `M` on
at least `4` vertices. -/
noncomputable def mpgDeleteEdge [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    PlanarMap (G.deleteEdges {s(d₀.fst, d₀.snd)}) :=
  deleteEdge hM.2.1 M d₀
    (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)

/-- The `4`-semi-MPG planar map `EP - {e}` obtained by deleting edge `d₀` from an extremum
non-`4`-colorable MPG `EP`. -/
noncomputable abbrev epDeleteEdge [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    PlanarMap (G.deleteEdges {s(d₀.fst, d₀.snd)}) :=
  mpgDeleteEdge hEP.isMPG (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)) d₀

/-- Unfolding lemma for `mpgDeleteEdge`. -/
theorem mpgDeleteEdge_def [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    mpgDeleteEdge hM hcard4 d₀ =
      deleteEdge hM.2.1 M d₀
        (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd) := by rfl

/-- Unfolding lemma for `epDeleteEdge`. -/
theorem epDeleteEdge_def [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    epDeleteEdge hEP d₀ =
      deleteEdge hEP.isMPG.2.1 M d₀
        (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hEP.isMPG
            (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP))) d₀.fst d₀.snd) := by rfl

/-- `mpgDeleteEdge hM hcard4 d₀` with `deleteEdgeOuterDart hM d₀` is a `4`-semi-MPG. -/
theorem isSemiMPG_mpgDeleteEdge [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    IsSemiMPG (mpgDeleteEdge hM hcard4 d₀) (deleteEdgeOuterDart hM d₀) 4 :=
  (isSemiMPG_deleteEdge hM hcard4 d₀).1

/-- `epDeleteEdge hEP d₀` with `deleteEdgeOuterDart hEP.isMPG d₀` is a `4`-semi-MPG. -/
theorem isSemiMPG_epDeleteEdge [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    IsSemiMPG (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 4 :=
  isSemiMPG_mpgDeleteEdge hEP.isMPG (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)) d₀

/-- Exact outer-vertex identification on `(mpgDeleteEdge hM hcard4 d₀, deleteEdgeOuterDart hM d₀)`:
the four outer vertices in cyclic order are `(d₀.fst, S, d₀.snd, N)`. -/
theorem mpgDeleteEdge_outer_verts [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    let Q := mpgDeleteEdge hM hcard4 d₀
    let d_out := deleteEdgeOuterDart hM d₀
    d_out.fst = d₀.fst ∧
    (Q.facePerm d_out).fst = (M.facePerm d₀.symm).snd ∧
    ((Q.facePerm ^ 2) d_out).fst = d₀.snd ∧
    ((Q.facePerm ^ 3) d_out).fst = (M.facePerm d₀).snd := by
  intro Q d_out
  obtain ⟨hsemi, h1, h2, h3⟩ := isSemiMPG_deleteEdge hM hcard4 d₀
  refine ⟨?_, h1, h2, h3⟩
  have h2_G := hM.2.1
  have hnot_symm : ¬ M.SameFace d₀ d₀.symm := not_sameFace_symm h2_G M d₀
  let e₁ := M.facePerm d₀.symm; let e₂ := M.facePerm e₁
  let f₁ := M.facePerm d₀; let f₂ := M.facePerm f₁
  have htri_symm : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
    have h : (M.facePerm ^ Function.minimalPeriod M.facePerm d₀.symm) d₀.symm = d₀.symm := by
      simpa only [Perm.coe_pow] using
        Function.iterate_minimalPeriod (f := M.facePerm) (x := d₀.symm)
    rwa [hM.2.2 d₀.symm] at h
  have htri_d₀ : (M.facePerm ^ 3) d₀ = d₀ := by
    have h : (M.facePerm ^ Function.minimalPeriod M.facePerm d₀) d₀ = d₀ := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.facePerm) (x := d₀)
    rwa [hM.2.2 d₀] at h
  have he₂_next : M.facePerm e₂ = d₀.symm := by
    simpa [e₂, e₁, pow_succ', Perm.mul_apply] using htri_symm
  have hf₂_next : M.facePerm f₂ = d₀ := by
    simpa [f₂, f₁, pow_succ', Perm.mul_apply] using htri_d₀
  have he₁_ne : e₁ ≠ d₀ ∧ e₁ ≠ d₀.symm :=
    ⟨by rw [show e₁ = M.rot d₀ by simp [e₁, M.facePerm_apply]]; exact rot_ne_self h2_G M d₀,
     fun h ↦ d₀.fst_ne_snd
       ((M.facePerm_fst d₀.symm).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h))⟩
  have he₂_ne : e₂ ≠ d₀ ∧ e₂ ≠ d₀.symm :=
    ⟨fun h ↦ hnot_symm (M.sameFace_symm ⟨2, by rw [zpow_two, Perm.mul_apply]; exact h⟩),
     fun h ↦ he₁_ne.2 (by have h' := congrArg M.facePerm h; rw [he₂_next] at h'; exact h'.symm)⟩
  have hf₁_ne : f₁ ≠ d₀ ∧ f₁ ≠ d₀.symm :=
    ⟨fun h ↦ d₀.fst_ne_snd
       ((M.facePerm_fst d₀).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h)).symm,
     by rw [show f₁ = M.rot d₀.symm by simp [f₁, M.facePerm_apply]]
        exact rot_ne_self h2_G M d₀.symm⟩
  have hf₂_ne : f₂ ≠ d₀ ∧ f₂ ≠ d₀.symm :=
    ⟨fun h ↦ hf₁_ne.1 (by have h' := congrArg M.facePerm h; rw [hf₂_next] at h'; exact h'.symm),
     fun h ↦ hnot_symm ⟨2, by rw [zpow_two, Perm.mul_apply]; exact h⟩⟩
  let de₁ := dartLiftDeleteEdge d₀ e₁ he₁_ne.1 he₁_ne.2
  let de₂ := dartLiftDeleteEdge d₀ e₂ he₂_ne.1 he₂_ne.2
  let df₁ := dartLiftDeleteEdge d₀ f₁ hf₁_ne.1 hf₁_ne.2
  let df₂ := dartLiftDeleteEdge d₀ f₂ hf₂_ne.1 hf₂_ne.2
  have hinc_de₁ : dartInclDeleteEdge d₀ de₁ = e₁ := dartInclDeleteEdge_dartLiftDeleteEdge _ _ _ _
  have hinc_de₂ : dartInclDeleteEdge d₀ de₂ = e₂ := dartInclDeleteEdge_dartLiftDeleteEdge _ _ _ _
  have hinc_df₁ : dartInclDeleteEdge d₀ df₁ = f₁ := dartInclDeleteEdge_dartLiftDeleteEdge _ _ _ _
  have hinc_df₂ : dartInclDeleteEdge d₀ df₂ = f₂ := dartInclDeleteEdge_dartLiftDeleteEdge _ _ _ _
  have h2_del := hsemi.2.1
  have hstep1 : Q.facePerm de₁ = de₂ := dartInclDeleteEdge_injective d₀ <| by
    change dartInclDeleteEdge d₀ ((deleteEdge h2_G M d₀ h2_del).facePerm de₁) =
      dartInclDeleteEdge d₀ de₂
    rw [dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2_G M d₀ h2_del
      (by rw [hinc_de₁]; exact he₂_ne.1) (by rw [hinc_de₁]; exact he₂_ne.2), hinc_de₁, hinc_de₂]
  have hstep2 : Q.facePerm de₂ = df₁ := dartInclDeleteEdge_injective d₀ <| by
    have heq2 : M.facePerm (dartInclDeleteEdge d₀ de₂) = d₀.symm := by rw [hinc_de₂]; exact he₂_next
    change dartInclDeleteEdge d₀ ((deleteEdge h2_G M d₀ h2_del).facePerm de₂) =
      dartInclDeleteEdge d₀ df₁
    rw [dartInclDeleteEdge_deleteEdge_facePerm_of_eq h2_G M d₀ h2_del (Or.inr heq2),
      heq2, hinc_df₁]
    exact (M.facePerm_apply d₀).symm
  have hstep3 : Q.facePerm df₁ = df₂ := dartInclDeleteEdge_injective d₀ <| by
    change dartInclDeleteEdge d₀ ((deleteEdge h2_G M d₀ h2_del).facePerm df₁) =
      dartInclDeleteEdge d₀ df₂
    rw [dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2_G M d₀ h2_del
      (by rw [hinc_df₁]; exact hf₂_ne.1) (by rw [hinc_df₁]; exact hf₂_ne.2), hinc_df₁, hinc_df₂]
  have hpow3_de₁ : (Q.facePerm ^ 3) de₁ = df₂ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply,
      hstep1, hstep2, hstep3]
  have hne3 : Function.minimalPeriod Q.facePerm de₁ ≠ 3 := fun hp3 ↦ by
    have hfix : (Q.facePerm ^ Function.minimalPeriod Q.facePerm de₁) de₁ = de₁ := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := Q.facePerm) (x := de₁)
    rw [hp3, hpow3_de₁] at hfix
    have hinc : f₂ = e₁ := by
      have h := congrArg (dartInclDeleteEdge d₀) hfix; rwa [hinc_df₂, hinc_de₁] at h
    have hsc1 : M.SameFace d₀ f₂ := ⟨2, by rw [zpow_two, Perm.mul_apply]⟩
    have hsc2 : M.SameFace e₁ d₀.symm := M.sameFace_symm ⟨1, by rw [zpow_one]⟩
    rw [hinc] at hsc1; exact hnot_symm (hsc1.trans hsc2)
  have hsf_de₁ : Q.SameFace de₁ d_out := by
    by_contra hnot; exact hne3 (hsemi.2.2.2 de₁ hnot)
  have hsf_de₂ : Q.SameFace (Q.facePerm d_out) de₂ :=
    ((Q.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hsf_de₁.symm).trans ⟨1, by rw [zpow_one, hstep1]⟩
  have hde₂_fst : de₂.fst = (M.facePerm d₀.symm).snd := by
    rw [← dartInclDeleteEdge_fst d₀ de₂, hinc_de₂]; exact M.facePerm_fst e₁
  have hde₂_eq : Q.facePerm d_out = de₂ :=
    Q.eq_of_sameFace_of_fst_eq h2_del hsf_de₂ (h1.trans hde₂_fst.symm)
  rw [Q.facePerm.injective (hde₂_eq.trans hstep1.symm), ← dartInclDeleteEdge_fst d₀ de₁, hinc_de₁]
  exact M.facePerm_fst d₀.symm

/-- Exact formulas for the four outer edges `0, 1, 2, 3` of `mpgDeleteEdge hM hcard4 d₀`. -/
theorem outerEdges_mpgDeleteEdge [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    let Q := mpgDeleteEdge hM hcard4 d₀
    let d_out := deleteEdgeOuterDart hM d₀
    let a := d₀.fst
    let b := d₀.snd
    let N := (M.facePerm d₀).snd
    let S := (M.facePerm d₀.symm).snd
    outerEdge Q d_out 0 = s(a, S) ∧ outerEdge Q d_out 1 = s(S, b) ∧
    outerEdge Q d_out 2 = s(b, N) ∧ outerEdge Q d_out 3 = s(N, a) := by
  intro Q d_out a b N S
  obtain ⟨h0, h1, h2, h3⟩ := mpgDeleteEdge_outer_verts hM hcard4 d₀
  obtain ⟨he0, _, he1, _, he2, _, he3, _⟩ :=
    four_semi_outer_adj (isSemiMPG_mpgDeleteEdge hM hcard4 d₀)
  exact ⟨by rwa [h0, h1] at he0, by rwa [h1, h2] at he1,
    by rwa [h2, h3] at he2, by rwa [h3, h0] at he3⟩

/-- **Characterization of `4`-Colorability via Types C and D (`RGB2_nolineno.tex:424-427`)**:
for any finite MPG `M` on `≥ 4` vertices and any dart `d₀`, `G.Colorable 4` holds if and only if
`M - {e}` admits an `RGBTiling` of Type C or Type D. -/
theorem colorable_four_iff_exists_typeC_or_typeD [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    G.Colorable 4 ↔
      ∃ T : RGBTiling (mpgDeleteEdge hM hcard4 d₀) (deleteEdgeOuterDart hM d₀),
        T.IsTypeC ∨ T.IsTypeD := by
  let hsemi := isSemiMPG_mpgDeleteEdge hM hcard4 d₀
  obtain ⟨h0, h1, h2, h3⟩ := mpgDeleteEdge_outer_verts hM hcard4 d₀
  constructor
  · rintro ⟨C⟩
    let CQ : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4) :=
      C.comap (Hom.ofLE (G.deleteEdges_le _))
    refine ⟨hsemi.rgbTilingOfColoringFour CQ, ?_⟩
    obtain ⟨_, _, hC_iff, hD_iff⟩ := hsemi.rgbTilingOfColoringFour_type_iff CQ
    rw [h0, h1, h2, h3] at hC_iff hD_iff
    have hne : CQ d₀.fst ≠ CQ d₀.snd := C.valid d₀.adj
    by_cases hNS : CQ (M.facePerm d₀).snd = CQ (M.facePerm d₀.symm).snd
    · exact Or.inl (hC_iff.mpr ⟨hne, hNS⟩)
    · exact Or.inr (hD_iff.mpr ⟨hne, hNS⟩)
  · rintro ⟨T, hCD⟩
    obtain ⟨CQ, rfl⟩ := hsemi.exists_coloringFour_of_rgbTiling T
    obtain ⟨_, _, hC_iff, hD_iff⟩ := hsemi.rgbTilingOfColoringFour_type_iff CQ
    rw [h0, h1, h2, h3] at hC_iff hD_iff
    have hne_ab : CQ d₀.fst ≠ CQ d₀.snd := by
      rcases hCD with hC | hD
      · exact (hC_iff.mp hC).1
      · exact (hD_iff.mp hD).1
    refine ⟨Coloring.mk CQ fun {x y} hxy ↦ ?_⟩
    by_cases heq : s(x, y) = s(d₀.fst, d₀.snd)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_ab
      · exact hne_ab.symm
    · exact CQ.valid (deleteEdges_adj.mpr ⟨hxy, Set.notMem_singleton_iff.mpr heq⟩)

/-- `RGBTiling` on `EP - {e}` is nonempty (`RGB2_nolineno.tex:444`, footnote 4). -/
theorem nonempty_rgbTiling_epDeleteEdge [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    Nonempty (RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)) :=
  (isSemiMPG_epDeleteEdge hEP d₀).colorable_four_iff_nonempty_rgbTiling.mp
    (colorable_four_deleteEdge_of_ep hEP d₀.adj)

/-- No `RGBTiling` on `EP - {e}` has Type C (`RGB2_nolineno.tex:424-427`). -/
theorem not_isTypeC_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)) :
    ¬ T.IsTypeC := fun hC ↦
  hEP.not_colorable_four <|
    (colorable_four_iff_exists_typeC_or_typeD hEP.isMPG
      (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)) d₀).mpr ⟨T, Or.inl hC⟩

/-- No `RGBTiling` on `EP - {e}` has Type D (`RGB2_nolineno.tex:424-427`). -/
theorem not_isTypeD_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)) :
    ¬ T.IsTypeD := fun hD ↦
  hEP.not_colorable_four <|
    (colorable_four_iff_exists_typeC_or_typeD hEP.isMPG
      (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)) d₀).mpr ⟨T, Or.inr hD⟩

/-- **Theorem `thm:EPediamond`(a) (`RGB2_nolineno.tex:444`)**: every `RGBTiling` on `EP - {e}` is
either Type A or Type B (mutually exclusively). -/
theorem ep_ediamond_typeA_or_typeB [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)) :
    (T.IsTypeA ∧ ¬ T.IsTypeB) ∨ (T.IsTypeB ∧ ¬ T.IsTypeA) := by
  rcases (isSemiMPG_epDeleteEdge hEP d₀).four_type_trichotomy T with
    ⟨hA, hnotB, _, _⟩ | ⟨hB, hnotA, _, _⟩ | ⟨hC, _, _, _⟩ | ⟨hD, _, _, _⟩
  · exact Or.inl ⟨hA, hnotB⟩
  · exact Or.inr ⟨hB, hnotA⟩
  · exact (not_isTypeC_of_ep hEP d₀ T hC).elim
  · exact (not_isTypeD_of_ep hEP d₀ T hD).elim

private lemma klein_switch_adj_ne {H : SimpleGraph V} {M_H : PlanarMap H} {d_H : H.Dart}
    {T : RGBTiling M_H d_H} {c : EdgeColor} {v₀ : V}
    [DecidablePred ((T.colorGraph c).Reachable v₀)]
    {φ : V → ZMod 2 × ZMod 2}
    (hφ : ∀ ⦃u v : V⦄, H.Adj u v → φ v - φ u = (T.color s(u, v)).toKlein)
    {x y : V} (hxy : H.Adj x y) :
    (if (T.colorGraph c).Reachable v₀ x then φ x + c.toKlein else φ x) ≠
    (if (T.colorGraph c).Reachable v₀ y then φ y + c.toKlein else φ y) := by
  intro heq
  have hd := hφ hxy
  by_cases hx : (T.colorGraph c).Reachable v₀ x <;>
    by_cases hy : (T.colorGraph c).Reachable v₀ y
  · simp only [hx, hy, ↓reduceIte] at heq
    rw [add_right_cancel heq, sub_self] at hd
    exact (EdgeColor.toKlein_ne_zero _) hd.symm
  · simp only [hx, hy, ↓reduceIte] at heq
    have hne_c : T.color s(x, y) ≠ c := fun hc ↦
      hy (hx.trans ((T.colorGraph_adj c x y).mpr ⟨hxy, hc⟩).reachable)
    have hsum : φ y - φ x = c.toKlein := by
      rw [← heq, klein_sub_eq_add, show (φ x + c.toKlein) + φ x = (φ x + φ x) + c.toKlein by abel,
        klein_add_self_zero, zero_add]
    exact hne_c (EdgeColor.toKlein_injective (hd.symm.trans hsum))
  · simp only [hx, hy, ↓reduceIte] at heq
    have hne_c : T.color s(x, y) ≠ c := fun hc ↦
      hx (hy.trans ((T.colorGraph_adj c y x).mpr
        ⟨hxy.symm, by simpa [Sym2.eq_swap] using hc⟩).reachable)
    have hsum : φ y - φ x = c.toKlein := by
      rw [heq, klein_sub_eq_add, show φ y + (φ y + c.toKlein) = (φ y + φ y) + c.toKlein by abel,
        klein_add_self_zero, zero_add]
    exact hne_c (EdgeColor.toKlein_injective (hd.symm.trans hsum))
  · simp only [hx, hy, ↓reduceIte] at heq
    rw [heq, sub_self] at hd
    exact (EdgeColor.toKlein_ne_zero _) hd.symm

private lemma exists_even_kempe_path_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (c : EdgeColor) :
    ∃ P : (T.colorGraph c).Walk d₀.fst d₀.snd,
      P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  classical
  let hsemi := isSemiMPG_epDeleteEdge hEP d₀
  obtain ⟨CQ, hCQ⟩ := hsemi.exists_coloringFour_of_rgbTiling T
  obtain ⟨h0, _, h2, _⟩ := mpgDeleteEdge_outer_verts hEP.isMPG
    (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)) d₀
  obtain ⟨hA_iff, hB_iff, _, _⟩ := hsemi.rgbTilingOfColoringFour_type_iff CQ
  rw [h0, h2, hCQ] at hA_iff hB_iff
  have hCa_eq_Cb : CQ d₀.fst = CQ d₀.snd :=
    (ep_ediamond_typeA_or_typeB hEP d₀ T).elim (fun h ↦ (hA_iff.mp h.1).1)
      (fun h ↦ (hB_iff.mp h.1).1)
  let φ : V → ZMod 2 × ZMod 2 := fun v ↦ fin4EquivKlein (CQ v)
  have hφ_ab : φ d₀.fst = φ d₀.snd := congrArg fin4EquivKlein hCa_eq_Cb
  have hφ_diff : ∀ ⦃u v : V⦄, (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v →
      φ v - φ u = (T.color s(u, v)).toKlein := fun {u v} huv ↦ by
    rw [← hCQ, hsemi.rgbTilingOfColoringFour_toKlein CQ huv]
  have hreach : (T.colorGraph c).Reachable d₀.fst d₀.snd := by
    by_contra hnot_reach
    let φ' : V → ZMod 2 × ZMod 2 := fun x ↦
      if (T.colorGraph c).Reachable d₀.fst x then φ x + c.toKlein else φ x
    apply hEP.not_colorable_four
    refine ⟨Coloring.mk (fun x ↦ fin4EquivKlein.symm (φ' x)) fun {x y} hxy heq ↦ ?_⟩
    have hφ'_eq : φ' x = φ' y := fin4EquivKlein.symm.injective heq
    by_cases hedge : s(x, y) = s(d₀.fst, d₀.snd)
    · have ha_r : (T.colorGraph c).Reachable d₀.fst d₀.fst := .refl _
      rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [φ', ha_r, hnot_reach, ↓reduceIte] at hφ'_eq
        exact c.toKlein_ne_zero (by simpa [hφ_ab] using congrArg (· - φ d₀.snd) hφ'_eq)
      · simp only [φ', ha_r, hnot_reach, ↓reduceIte] at hφ'_eq
        exact c.toKlein_ne_zero (by simpa [hφ_ab] using (congrArg (· - φ d₀.snd) hφ'_eq).symm)
    · exact klein_switch_adj_ne hφ_diff
        (deleteEdges_adj.mpr ⟨hxy, Set.notMem_singleton_iff.mpr hedge⟩) hφ'_eq
  obtain ⟨W₀⟩ := hreach
  let P := W₀.toPath
  let C₂ : (T.colorGraph c).Coloring (ZMod 2) :=
    Coloring.mk (fun v ↦ c.bipartiteProj (φ v)) fun {u v} huv heq ↦ by
      rw [T.colorGraph_adj] at huv
      have hd : c.bipartiteProj (φ v - φ u) = 0 := by rw [map_sub, heq, sub_self]
      rw [hφ_diff huv.1, huv.2, c.bipartiteProj_toKlein] at hd
      exact absurd hd (by decide)
  have hwalk := zmod2_coloring_walk_end C₂ P.val
  change c.bipartiteProj (φ d₀.snd) = c.bipartiteProj (φ d₀.fst) + (P.val.length : ZMod 2) at hwalk
  have hcast0 : (P.val.length : ZMod 2) = 0 := by
    simpa [hφ_ab] using (congrArg (· - c.bipartiteProj (φ d₀.snd)) hwalk).symm
  obtain ⟨m, hm⟩ := ZMod.natCast_eq_zero_iff_even.mp hcast0
  have hpos : P.val.length ≠ 0 := fun h0 ↦ d₀.fst_ne_snd (Walk.eq_of_length_eq_zero h0)
  exact ⟨P.val, P.property, ⟨m, hm⟩, by omega⟩

/-- **Theorem `thm:EPediamond`(b) (`RGB2_nolineno.tex:445`)**: if `T` is a Type A `RGBTiling` on
`EP - {e}` with common outer boundary color `c_out`, then for **both** of the other two edge colors
`c ≠ c_out` there exists a simple `c`-colored Kempe path in `EP - {e}` between `a = d₀.fst` and
`b = d₀.snd` of even positive length (`≥ 2`). -/
theorem ep_ediamond_typeA_chains [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    {c_out : EdgeColor}
    (hA : T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 0) = c_out ∧
          T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 1) = c_out ∧
          T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 2) = c_out ∧
          T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 3) = c_out)
    {c : EdgeColor} (hc : c ≠ c_out) :
    ∃ P : (T.colorGraph c).Walk d₀.fst d₀.snd,
      P.IsPath ∧ Even P.length ∧ 2 ≤ P.length ∧
      T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 0) ≠ c := by
  obtain ⟨P, hpath, heven, hge2⟩ := exists_even_kempe_path_of_ep hEP d₀ T c
  exact ⟨P, hpath, heven, hge2, hA.1 ▸ hc.symm⟩

/-- **Theorem `thm:EPediamond`(c) (`RGB2_nolineno.tex:446`)**: if `T` is a Type B `RGBTiling` on
`EP - {e}` with North-`∧` color `c_N` and South-`∨` color `c_S` (`c_N ≠ c_S`), then for the unique
third color `c` (`c ≠ c_N` and `c ≠ c_S`) there exists a simple `c`-colored Kempe path in
`EP - {e}` between `a = d₀.fst` and `b = d₀.snd` of even positive length (`≥ 2`). -/
theorem ep_ediamond_typeB_chain [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    {c_N c_S c : EdgeColor}
    (hB : c_N ≠ c_S ∧
          T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 2) = c_N ∧
          T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 3) = c_N ∧
          T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 0) = c_S ∧
          T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 1) = c_S)
    (hcN : c ≠ c_N) (hcS : c ≠ c_S) :
    ∃ P : (T.colorGraph c).Walk d₀.fst d₀.snd,
      P.IsPath ∧ Even P.length ∧ 2 ≤ P.length ∧
      T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 2) ≠ c ∧
      T.color (outerEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) 0) ≠ c := by
  obtain ⟨P, hpath, heven, hge2⟩ := exists_even_kempe_path_of_ep hEP d₀ T c
  exact ⟨P, hpath, heven, hge2, hB.2.1 ▸ hcN.symm, hB.2.2.2.1 ▸ hcS.symm⟩

end EPEDiamond

/-! ### 3. Component Switching, Theorem `thm:EPediamond2`, and Sharp `2 * #TypeA = #TypeB` Law -/

section ComponentSwitching

variable {V : Type*}

/-- Involutive component-switching operation on `RGBTiling M d_out` at vertex `v₀` for color `c`
(`RGB2_nolineno.tex:480-499`): flips the two colors `≠ c` on all edges crossing the boundary of
the `c`-connected component `{x | (T.colorGraph c).Reachable v₀ x}`, while leaving all `c`-edges
and non-crossing edges unchanged. -/
noncomputable def IsSemiMPG.switchComponent [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (v₀ : V) (c : EdgeColor)
    (T : RGBTiling M d_out) : RGBTiling M d_out := by
  classical
  set φ₀ := (hM.exists_klein_coloring_of_rgbTiling T).choose
  have hφ₀ : ∀ ⦃u v : V⦄, G.Adj u v → φ₀ v - φ₀ u = (T.color s(u, v)).toKlein :=
    (hM.exists_klein_coloring_of_rgbTiling T).choose_spec
  let φ' : V → ZMod 2 × ZMod 2 := fun x ↦
    if (T.colorGraph c).Reachable v₀ x then φ₀ x + c.toKlein else φ₀ x
  exact hM.rgbTilingOfColoringFour
    (Coloring.mk (fun x ↦ fin4EquivKlein.symm (φ' x)) fun {x y} hxy h ↦
      klein_switch_adj_ne hφ₀ hxy (fin4EquivKlein.symm.injective h))

/-- Edge-color formula for `switchComponent`: an edge `s(u, v) ∈ G.edgeSet` keeps `T.color s(u, v)`
when `u` and `v` have the same `c`-reachability from `v₀`, and flips by `c.swapOther` when exactly
one endpoint is `c`-reachable from `v₀`. -/
theorem IsSemiMPG.switchComponent_color_adj [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (v₀ : V) (c : EdgeColor)
    (T : RGBTiling M d_out) {u v : V} (huv : G.Adj u v) :
    (hM.switchComponent v₀ c T).color s(u, v) =
      (let _ := Classical.propDecidable ((T.colorGraph c).Reachable v₀ u ↔
         (T.colorGraph c).Reachable v₀ v)
       if ((T.colorGraph c).Reachable v₀ u ↔ (T.colorGraph c).Reachable v₀ v) then
         T.color s(u, v)
       else
         c.swapOther (T.color s(u, v))) := by
  classical
  set φ₀ := (hM.exists_klein_coloring_of_rgbTiling T).choose
  have hφ₀ : ∀ ⦃x y : V⦄, G.Adj x y → φ₀ y - φ₀ x = (T.color s(x, y)).toKlein :=
    (hM.exists_klein_coloring_of_rgbTiling T).choose_spec
  apply EdgeColor.toKlein_injective
  dsimp only [IsSemiMPG.switchComponent]
  rw [hM.rgbTilingOfColoringFour_toKlein _ huv]
  change fin4EquivKlein (fin4EquivKlein.symm
      (if (T.colorGraph c).Reachable v₀ v then φ₀ v + c.toKlein else φ₀ v)) -
    fin4EquivKlein (fin4EquivKlein.symm
      (if (T.colorGraph c).Reachable v₀ u then φ₀ u + c.toKlein else φ₀ u)) = _
  rw [fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply]
  by_cases hu : (T.colorGraph c).Reachable v₀ u <;> by_cases hv : (T.colorGraph c).Reachable v₀ v
  · simp only [hu, hv, ↓reduceIte]; rw [klein_sub_eq_add, show (φ₀ v + c.toKlein) +
        (φ₀ u + c.toKlein) = (φ₀ v + φ₀ u) + (c.toKlein + c.toKlein) by abel,
      klein_add_self_zero, add_zero, ← klein_sub_eq_add, hφ₀ huv]
  · simp only [hu, hv, iff_false, not_true_eq_false, ↓reduceIte]
    have hne_c : T.color s(u, v) ≠ c := fun hc ↦
      hv (hu.trans ((T.colorGraph_adj c u v).mpr ⟨huv, hc⟩).reachable)
    rw [EdgeColor.swapOther_toKlein hne_c, ← hφ₀ huv, klein_sub_eq_add, klein_sub_eq_add]; abel
  · simp only [hu, hv, false_iff, not_true_eq_false, ↓reduceIte]
    have hne_c : T.color s(u, v) ≠ c := fun hc ↦
      hu (hv.trans ((T.colorGraph_adj c v u).mpr
        ⟨huv.symm, by simpa [Sym2.eq_swap] using hc⟩).reachable)
    rw [EdgeColor.swapOther_toKlein hne_c, ← hφ₀ huv, klein_sub_eq_add, klein_sub_eq_add]; abel
  · simp only [hu, hv, ↓reduceIte]; exact hφ₀ huv

/-- `switchComponent` preserves the `c`-colored subgraph `T.colorGraph c` identically. -/
@[simp]
theorem IsSemiMPG.switchComponent_colorGraph_self [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (v₀ : V) (c : EdgeColor)
    (T : RGBTiling M d_out) :
    (hM.switchComponent v₀ c T).colorGraph c = T.colorGraph c := by
  ext u v; rw [RGBTiling.colorGraph_adj, RGBTiling.colorGraph_adj]
  refine ⟨fun ⟨huv, hcol⟩ ↦ ⟨huv, ?_⟩, fun ⟨huv, hcol⟩ ↦ ⟨huv, ?_⟩⟩
  · rw [hM.switchComponent_color_adj v₀ c T huv] at hcol; dsimp only at hcol
    split_ifs at hcol
    · exact hcol
    · simpa using congrArg c.swapOther hcol
  · rw [hM.switchComponent_color_adj v₀ c T huv, hcol]; dsimp only; split_ifs <;> simp

/-- `switchComponent` is an involution on `RGBTiling M d_out`. -/
@[simp]
theorem IsSemiMPG.switchComponent_involutive [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (v₀ : V) (c : EdgeColor)
    (T : RGBTiling M d_out) :
    hM.switchComponent v₀ c (hM.switchComponent v₀ c T) = T := by
  ext e he; induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  rw [hM.switchComponent_color_adj v₀ c _ huv, hM.switchComponent_colorGraph_self,
    hM.switchComponent_color_adj v₀ c T huv]
  dsimp only; split_ifs <;> simp

/-- On any finite `n`-semi-MPG `(M, d_out)`, `switchComponent` at vertex `v₀` agrees identically
with single-block `vcsColoring` on the `c`-connected component containing `v₀`. -/
theorem IsSemiMPG.switchComponent_eq_vcsColoring [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (v₀ : V) (c : EdgeColor)
    (C : G.Coloring (Fin 4)) :
    let T := hM.rgbTilingOfColoringFour C
    hM.switchComponent v₀ c T = hM.rgbTilingOfColoringFour
      (vcsColoring hM C c ((edgeSubgraph G (T.colorSet c)).connectedComponentMk v₀)) := by
  classical
  intro T
  let K := (edgeSubgraph G (T.colorSet c)).connectedComponentMk v₀
  have hG_eq : T.colorGraph c = edgeSubgraph G (T.colorSet c) := by
    ext x y; rw [T.colorGraph_adj, edgeSubgraph_adj, T.mem_colorSet]
    exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, h, hc⟩, fun ⟨h, _, hc⟩ ↦ ⟨h, hc⟩⟩
  have hmem_iff : ∀ x : V, (edgeSubgraph G (T.colorSet c)).connectedComponentMk x = K ↔
      (T.colorGraph c).Reachable v₀ x := fun x ↦ by
    rw [ConnectedComponent.eq, hG_eq]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  ext e he; induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  apply EdgeColor.toKlein_injective
  rw [hM.rgbTilingOfColoringFour_toKlein _ huv, hM.switchComponent_color_adj v₀ c T huv]
  dsimp only
  split_ifs with hiff
  · by_cases hu : ((hM.rgbTilingOfColoringFour C).colorGraph c).Reachable v₀ u
    · have hv := hiff.mp hu
      have hKu := (hmem_iff u).mpr hu; have hKv := (hmem_iff v).mpr hv
      rw [vcsColoring_toKlein_of_mem hM C c K hKu, vcsColoring_toKlein_of_mem hM C c K hKv,
        add_sub_add_right_eq_sub]
      exact hM.rgbTilingOfColoringFour_toKlein C huv
    · have hv : ¬ ((hM.rgbTilingOfColoringFour C).colorGraph c).Reachable v₀ v := fun hv ↦
        hu (hiff.mpr hv)
      have hKu := mt (hmem_iff u).mp hu; have hKv := mt (hmem_iff v).mp hv
      rw [vcsColoring_apply_of_notMem hM C c K hKu, vcsColoring_apply_of_notMem hM C c K hKv,
        hM.rgbTilingOfColoringFour_toKlein C huv]
  · by_cases hu : ((hM.rgbTilingOfColoringFour C).colorGraph c).Reachable v₀ u
    · have hv : ¬ ((hM.rgbTilingOfColoringFour C).colorGraph c).Reachable v₀ v := fun hv ↦
        hiff (iff_of_true hu hv)
      have hKu := (hmem_iff u).mpr hu; have hKv := mt (hmem_iff v).mp hv
      have hne : (hM.rgbTilingOfColoringFour C).color s(u, v) ≠ c := fun hc ↦
        hv (hu.trans (((hM.rgbTilingOfColoringFour C).colorGraph_adj c u v).mpr
          ⟨huv, hc⟩).reachable)
      rw [EdgeColor.swapOther_toKlein hne, hM.rgbTilingOfColoringFour_toKlein C huv,
        vcsColoring_apply_of_notMem hM C c K hKv, vcsColoring_toKlein_of_mem hM C c K hKu,
        klein_sub_eq_add, klein_sub_eq_add]
      abel
    · have hv : ((hM.rgbTilingOfColoringFour C).colorGraph c).Reachable v₀ v := by
        by_contra hnv; exact hiff (iff_of_false hu hnv)
      have hKu := mt (hmem_iff u).mp hu; have hKv := (hmem_iff v).mpr hv
      have hne : (hM.rgbTilingOfColoringFour C).color s(u, v) ≠ c := fun hc ↦
        hu (hv.trans (((hM.rgbTilingOfColoringFour C).colorGraph_adj c v u).mpr
          ⟨huv.symm, by simpa [Sym2.eq_swap] using hc⟩).reachable)
      rw [EdgeColor.swapOther_toKlein hne, hM.rgbTilingOfColoringFour_toKlein C huv,
        vcsColoring_apply_of_notMem hM C c K hKu, vcsColoring_toKlein_of_mem hM C c K hKv,
        klein_sub_eq_add, klein_sub_eq_add]
      abel

/-- On any finite `n`-semi-MPG `(M, d_out)`, `switchComponent` produces a congruent `RGBTiling`
(`T.IsCongruent (hM.switchComponent v₀ c T)`). -/
theorem IsSemiMPG.isCongruent_switchComponent [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (v₀ : V) (c : EdgeColor)
    (T : RGBTiling M d_out) :
    T.IsCongruent (hM.switchComponent v₀ c T) := by
  obtain ⟨C, rfl⟩ := hM.exists_coloringFour_of_rgbTiling T
  rw [hM.switchComponent_eq_vcsColoring v₀ c C, vcs_eq_ecsSet_incident]
  exact RGBTiling.isCongruent_ecsSet _ c _

/-- Predicate that none of the four outer edges `0, 1, 2, 3` has color `c`. -/
def RGBTiling.AvoidsOuter {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (c : EdgeColor) (T : RGBTiling M d_out) : Prop :=
  T.color (outerEdge M d_out 0) ≠ c ∧ T.color (outerEdge M d_out 1) ≠ c ∧
  T.color (outerEdge M d_out 2) ≠ c ∧ T.color (outerEdge M d_out 3) ≠ c

@[simp]
theorem RGBTiling.avoidsOuter_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (c : EdgeColor) (T : RGBTiling M d_out) :
    T.AvoidsOuter c ↔
      T.color (outerEdge M d_out 0) ≠ c ∧ T.color (outerEdge M d_out 1) ≠ c ∧
      T.color (outerEdge M d_out 2) ≠ c ∧ T.color (outerEdge M d_out 3) ≠ c := Iff.rfl

private lemma grandProj_const_of_reachable_colorGraph {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {T : RGBTiling M d_out} {c : EdgeColor} {φ : V → ZMod 2 × ZMod 2}
    (hφ : ∀ ⦃u v : V⦄, G.Adj u v → φ v - φ u = (T.color s(u, v)).toKlein)
    {x y : V} (hr : (T.colorGraph c).Reachable x y) :
    c.grandProj (φ x) = c.grandProj (φ y) := by
  obtain ⟨p⟩ := hr; induction p with
  | nil => rfl
  | @cons u v _ huv _ ih =>
    rw [T.colorGraph_adj] at huv
    have hd : c.grandProj (φ v - φ u) = 0 := by
      rw [hφ huv.1, huv.2, (EdgeColor.grandProj_eq_zero_iff c c).mpr rfl]
    rw [map_sub, sub_eq_zero] at hd; exact hd.symm.trans ih

/-- On any finite `4`-semi-MPG `(M, d_out)` with outer vertices `(a, S, b, N)`, if `T` avoids color
`c` on the outer `4`-gon and `a, b` are `c`-connected (`(T.colorGraph c).Reachable a b`), then `N`
is NOT `c`-connected to any of `a, b, S`, so `switchComponent` at `N` leaves South edges `0, 1`
unchanged and applies `c.swapOther` to North edges `2, 3`. -/
theorem IsSemiMPG.switchComponent_north_outer [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (hM : IsSemiMPG M d_out 4) (c : EdgeColor) (T : RGBTiling M d_out)
    (hav : T.AvoidsOuter c)
    (hab : (T.colorGraph c).Reachable d_out.fst ((M.facePerm ^ 2) d_out).fst) :
    let N := ((M.facePerm ^ 3) d_out).fst
    let T' := hM.switchComponent N c T
    T'.AvoidsOuter c ∧
    T'.color (outerEdge M d_out 0) = T.color (outerEdge M d_out 0) ∧
    T'.color (outerEdge M d_out 1) = T.color (outerEdge M d_out 1) ∧
    T'.color (outerEdge M d_out 2) = c.swapOther (T.color (outerEdge M d_out 2)) ∧
    T'.color (outerEdge M d_out 3) = c.swapOther (T.color (outerEdge M d_out 3)) := by
  classical
  intro N T'
  let a := d_out.fst; let S := (M.facePerm d_out).fst; let b := ((M.facePerm ^ 2) d_out).fst
  obtain ⟨he0, haS, he1, hSb, he2, hbN, he3, hNa⟩ := four_semi_outer_adj hM
  obtain ⟨φ, hφ⟩ := hM.exists_klein_coloring_of_rgbTiling T
  have hnot_Na : ¬ (T.colorGraph c).Reachable N a := fun hr ↦ by
    have hd : c.grandProj (φ a - φ N) = 0 := by
      rw [map_sub, grandProj_const_of_reachable_colorGraph hφ hr, sub_self]
    rw [hφ hNa, ← he3] at hd; exact hav.2.2.2 ((EdgeColor.grandProj_eq_zero_iff c _).mp hd)
  have hnot_Nb : ¬ (T.colorGraph c).Reachable N b := fun hr ↦ hnot_Na (hr.trans hab.symm)
  have hnot_NS : ¬ (T.colorGraph c).Reachable N S := fun hr ↦ by
    obtain ⟨p_ab⟩ := hab; obtain ⟨p_SN⟩ := hr.symm
    let hom : T.colorGraph c →g G := ⟨id, fun h ↦ (T.colorGraph_adj _ _ _).mp h |>.1⟩
    let P_G : G.Walk ((M.facePerm ^ 0) d_out).fst ((M.facePerm ^ 2) d_out).fst := p_ab.map hom
    let Q_G : G.Walk ((M.facePerm ^ 1) d_out).fst ((M.facePerm ^ 3) d_out).fst :=
      (p_SN.map hom).copy (by rw [pow_one]; rfl) rfl
    have hnot_disj := not_disjoint_alternating_face_quad hM.2.1 M d_out
      (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3)
      (by decide) (by decide) (by decide) (by rw [hM.2.2.1]; decide) P_G Q_G
    rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨x, ⟨uP, huP⟩, ⟨uQ, huQ⟩⟩ := hnot_disj
    have hx_ab : x ∈ p_ab.support := by
      have hm : uP.1 ∈ (p_ab.map hom).support := uP.2
      rw [show uP.1 = x from huP, Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨_, hy, rfl⟩; exact hy
    have hx_SN : x ∈ p_SN.support := by
      have hm : uQ.1 ∈ ((p_SN.map hom).copy _ _).support := uQ.2
      rw [show uQ.1 = x from huQ, Walk.support_copy, Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨_, hy, rfl⟩; exact hy
    exact hnot_Na (hr.trans (Reachable.trans ⟨p_SN.takeUntil x hx_SN⟩
      (Reachable.symm ⟨p_ab.takeUntil x hx_ab⟩)))
  have hNN : (T.colorGraph c).Reachable N N := .refl _
  have hc0 : T'.color (outerEdge M d_out 0) = T.color (outerEdge M d_out 0) := by
    rw [he0, hM.switchComponent_color_adj N c T haS]; dsimp only; split_ifs with hiff
    · rfl
    · exact absurd hiff (fun h ↦ h ⟨fun q ↦ (hnot_Na q).elim, fun q ↦ (hnot_NS q).elim⟩)
  have hc1 : T'.color (outerEdge M d_out 1) = T.color (outerEdge M d_out 1) := by
    rw [he1, hM.switchComponent_color_adj N c T hSb]; dsimp only; split_ifs with hiff
    · rfl
    · exact absurd hiff (fun h ↦ h ⟨fun q ↦ (hnot_NS q).elim, fun q ↦ (hnot_Nb q).elim⟩)
  have hc2 : T'.color (outerEdge M d_out 2) = c.swapOther (T.color (outerEdge M d_out 2)) := by
    rw [he2, hM.switchComponent_color_adj N c T hbN]; dsimp only; split_ifs with hiff
    · exact (hnot_Nb (hiff.mpr hNN)).elim
    · rfl
  have hc3 : T'.color (outerEdge M d_out 3) = c.swapOther (T.color (outerEdge M d_out 3)) := by
    rw [he3, hM.switchComponent_color_adj N c T hNa]; dsimp only; split_ifs with hiff
    · exact (hnot_Na (hiff.mp hNN)).elim
    · rfl
  have hne_swap : ∀ {d : EdgeColor}, d ≠ c → c.swapOther d ≠ c := fun hd heq ↦
    hd (by have h := congrArg c.swapOther heq; simpa using h)
  exact ⟨⟨hc0 ▸ hav.1, hc1 ▸ hav.2.1, hc2 ▸ hne_swap hav.2.2.1, hc3 ▸ hne_swap hav.2.2.2⟩,
    hc0, hc1, hc2, hc3⟩

/-- **Involutive Bijection `Type A (avoiding c) ≃ Type B (avoiding c)` on `EP - {e}`
(`thm:EPediamond2` congruence partnership)**: for each fixed edge color `c`, North-component
switching `switchComponent` at `N` restricts to a self-inverse bijection between Type A tilings of
`EP - {e}` avoiding `c` on the outer `4`-gon and Type B tilings of `EP - {e}` avoiding `c` on the
outer `4`-gon. -/
noncomputable def typeA_avoidsOuter_equiv_typeB_avoidsOuter [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) (c : EdgeColor) :
    {T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) //
      T.IsTypeA ∧ T.AvoidsOuter c} ≃
    {T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) //
      T.IsTypeB ∧ T.AvoidsOuter c} := by
  let Q := epDeleteEdge hEP d₀; let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  let hsemi := isSemiMPG_epDeleteEdge hEP d₀; let N := ((Q.facePerm ^ 3) d_out).fst
  have hab_reach : ∀ T : RGBTiling Q d_out,
      (T.colorGraph c).Reachable d_out.fst ((Q.facePerm ^ 2) d_out).fst := fun T ↦ by
    obtain ⟨h0, _, h2, _⟩ := mpgDeleteEdge_outer_verts hEP.isMPG
      (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)) d₀
    obtain ⟨P, _, _, _⟩ := exists_even_kempe_path_of_ep hEP d₀ T c; rw [h0, h2]; exact ⟨P⟩
  have hA_to_B : ∀ {T : RGBTiling Q d_out}, T.IsTypeA → T.AvoidsOuter c →
      (hsemi.switchComponent N c T).IsTypeB ∧ (hsemi.switchComponent N c T).AvoidsOuter c := by
    rintro T ⟨c₀, h0, h1, h2, h3⟩ hav
    obtain ⟨hav', hc0, hc1, hc2, hc3⟩ := hsemi.switchComponent_north_outer c T hav (hab_reach T)
    exact ⟨⟨c.swapOther c₀, c₀, c.swapOther_ne_self (h0 ▸ hav.1),
      hc2.trans (congrArg _ h2), hc3.trans (congrArg _ h3), hc0.trans h0, hc1.trans h1⟩, hav'⟩
  have hB_to_A : ∀ {T : RGBTiling Q d_out}, T.IsTypeB → T.AvoidsOuter c →
      (hsemi.switchComponent N c T).IsTypeA ∧ (hsemi.switchComponent N c T).AvoidsOuter c := by
    rintro T ⟨cN, cS, hne, h2, h3, h0, h1⟩ hav
    obtain ⟨hav', hc0, hc1, hc2, hc3⟩ := hsemi.switchComponent_north_outer c T hav (hab_reach T)
    have hswap : c.swapOther cN = cS :=
      EdgeColor.swapOther_eq_of_ne (h2 ▸ hav.2.2.1) (h0 ▸ hav.1) hne
    exact ⟨⟨cS, hc0.trans h0, hc1.trans h1,
      hc2.trans ((congrArg _ h2).trans hswap), hc3.trans ((congrArg _ h3).trans hswap)⟩, hav'⟩
  exact
    { toFun := fun ⟨T, hA, hav⟩ ↦ ⟨hsemi.switchComponent N c T, hA_to_B hA hav⟩
      invFun := fun ⟨T, hB, hav⟩ ↦ ⟨hsemi.switchComponent N c T, hB_to_A hB hav⟩
      left_inv := fun ⟨T, _, _⟩ ↦ Subtype.ext (hsemi.switchComponent_involutive N c T)
      right_inv := fun ⟨T, _, _⟩ ↦ Subtype.ext (hsemi.switchComponent_involutive N c T) }

/-- Every Type A `RGBTiling` on `EP - {e}` switches in one North-component step to a congruent
Type B `RGBTiling` (`thm:EPediamond2`, first congruence direction). -/
theorem forall_typeA_exists_typeB_switch_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hA : T.IsTypeA) :
    ∃ c : EdgeColor,
      let hsemi := isSemiMPG_epDeleteEdge hEP d₀
      let T' := hsemi.switchComponent
        (((epDeleteEdge hEP d₀).facePerm ^ 3) (deleteEdgeOuterDart hEP.isMPG d₀)).fst c T
      T'.IsTypeB ∧ T.IsCongruent T' := by
  obtain ⟨c₀, h0, h1, h2, h3⟩ := hA
  have hex_c : ∃ c : EdgeColor, c₀ ≠ c := by
    cases c₀ <;> first | exact ⟨.green, by decide⟩ | exact ⟨.red, by decide⟩
  obtain ⟨c, hc⟩ := hex_c
  refine ⟨c, ((typeA_avoidsOuter_equiv_typeB_avoidsOuter hEP d₀ c
    ⟨T, ⟨c₀, h0, h1, h2, h3⟩, h0 ▸ hc, h1 ▸ hc, h2 ▸ hc, h3 ▸ hc⟩).2).1,
    (isSemiMPG_epDeleteEdge hEP d₀).isCongruent_switchComponent _ c T⟩

/-- Every Type B `RGBTiling` on `EP - {e}` switches in one North-component step to a congruent
Type A `RGBTiling` (`thm:EPediamond2`, converse congruence direction). -/
theorem forall_typeB_exists_typeA_switch_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hB : T.IsTypeB) :
    ∃ c : EdgeColor,
      let hsemi := isSemiMPG_epDeleteEdge hEP d₀
      let T' := hsemi.switchComponent
        (((epDeleteEdge hEP d₀).facePerm ^ 3) (deleteEdgeOuterDart hEP.isMPG d₀)).fst c T
      T'.IsTypeA ∧ T.IsCongruent T' := by
  obtain ⟨cN, cS, hne, h2, h3, h0, h1⟩ := hB
  have hex_c : ∃ c : EdgeColor, cN ≠ c ∧ cS ≠ c := by
    cases cN <;> cases cS <;> first
      | exact (hne rfl).elim
      | exact ⟨.red, by decide, by decide⟩
      | exact ⟨.green, by decide, by decide⟩
      | exact ⟨.blue, by decide, by decide⟩
  obtain ⟨c, hcN, hcS⟩ := hex_c
  refine ⟨c, ((typeA_avoidsOuter_equiv_typeB_avoidsOuter hEP d₀ c).symm
    ⟨T, ⟨cN, cS, hne, h2, h3, h0, h1⟩, h0 ▸ hcS, h1 ▸ hcS, h2 ▸ hcN, h3 ▸ hcN⟩).2.1,
    (isSemiMPG_epDeleteEdge hEP d₀).isCongruent_switchComponent _ c T⟩

/-- **Existence of Type A `RGBTiling` on `EP - {e}` (`thm:EPediamond2`, `RGB2_nolineno.tex:466`)**.
-/
theorem exists_typeA_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    ∃ T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀), T.IsTypeA := by
  obtain ⟨T₀⟩ := nonempty_rgbTiling_epDeleteEdge hEP d₀
  rcases ep_ediamond_typeA_or_typeB hEP d₀ T₀ with ⟨hA, _⟩ | ⟨hB, _⟩
  · exact ⟨T₀, hA⟩
  · obtain ⟨_, hA', _⟩ := forall_typeB_exists_typeA_switch_of_ep hEP d₀ T₀ hB; exact ⟨_, hA'⟩

/-- **Existence of Type B `RGBTiling` on `EP - {e}` (`thm:EPediamond2`, `RGB2_nolineno.tex:466`)**.
-/
theorem exists_typeB_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    ∃ T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀), T.IsTypeB := by
  obtain ⟨T₀, hA⟩ := exists_typeA_of_ep hEP d₀
  obtain ⟨_, hB', _⟩ := forall_typeA_exists_typeB_switch_of_ep hEP d₀ T₀ hA; exact ⟨_, hB'⟩

instance instFiniteRGBTiling [Finite V] {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} :
    Finite (RGBTiling M d_out) :=
  Finite.of_injective RGBTiling.color fun _ _ h ↦ RGBTiling.ext fun e _ ↦ congrFun h e

/-- **Sharp Repaired Cardinality Law for Theorem `thm:EPediamond2`
(`RGB2_nolineno.tex:465-470`)**: on `EP - {e}`, both Type A and Type B `RGBTiling` sets are
nonempty and satisfy `2 * #Type A = #Type B` (correcting the `1 : 1` display equation on line 468).
-/
theorem two_mul_ncard_typeA_eq_ncard_typeB_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    let Q := epDeleteEdge hEP d₀
    let d_out := deleteEdgeOuterDart hEP.isMPG d₀
    0 < {T : RGBTiling Q d_out | T.IsTypeA}.ncard ∧
    2 * {T : RGBTiling Q d_out | T.IsTypeA}.ncard =
      {T : RGBTiling Q d_out | T.IsTypeB}.ncard := by
  classical
  intro Q d_out
  let _ : Fintype (RGBTiling Q d_out) := Fintype.ofFinite _
  let FA : Finset (RGBTiling Q d_out) := Finset.univ.filter RGBTiling.IsTypeA
  let FB : Finset (RGBTiling Q d_out) := Finset.univ.filter RGBTiling.IsTypeB
  have hncardA : {T : RGBTiling Q d_out | T.IsTypeA}.ncard = FA.card := by
    rw [← Set.ncard_coe_finset FA]; congr 1; ext T
    simp only [FA, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hncardB : {T : RGBTiling Q d_out | T.IsTypeB}.ncard = FB.card := by
    rw [← Set.ncard_coe_finset FB]; congr 1; ext T
    simp only [FB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [hncardA, hncardB]
  obtain ⟨TA₀, hTA₀⟩ := exists_typeA_of_ep hEP d₀
  refine ⟨Finset.card_pos.mpr ⟨TA₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTA₀⟩⟩, ?_⟩
  have huniv_ec : (Finset.univ : Finset EdgeColor) = {.red, .green, .blue} := by
    ext x; cases x <;> simp
  have hbij_c : ∀ c : EdgeColor,
      (FA.filter (RGBTiling.AvoidsOuter c)).card = (FB.filter (RGBTiling.AvoidsOuter c)).card := by
    intro c
    have hcA : (FA.filter (RGBTiling.AvoidsOuter c)).card =
        Fintype.card {T : RGBTiling Q d_out // T.IsTypeA ∧ T.AvoidsOuter c} := by
      rw [Fintype.card_subtype]; congr 1; ext T
      simp only [FA, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcB : (FB.filter (RGBTiling.AvoidsOuter c)).card =
        Fintype.card {T : RGBTiling Q d_out // T.IsTypeB ∧ T.AvoidsOuter c} := by
      rw [Fintype.card_subtype]; congr 1; ext T
      simp only [FB, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcA, hcB]; exact Fintype.card_congr (typeA_avoidsOuter_equiv_typeB_avoidsOuter hEP d₀ c)
  have hsumA : ∑ c : EdgeColor, (FA.filter (RGBTiling.AvoidsOuter c)).card = 2 * FA.card := by
    have hswap : ∑ c : EdgeColor, (FA.filter (RGBTiling.AvoidsOuter c)).card =
        ∑ T ∈ FA, ((Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    have htwo : ∀ T ∈ FA,
        ((Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c)).card = 2 := by
      intro T hT; obtain ⟨c₀, h0, h1, h2, h3⟩ := (Finset.mem_filter.mp hT).2
      have heq_f : (Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c) =
          ({.red, .green, .blue} : Finset EdgeColor).filter (fun c ↦ c₀ ≠ c) := by
        rw [huniv_ec]; ext c; simp only [Finset.mem_filter, RGBTiling.avoidsOuter_iff]
        rw [h0, h1, h2, h3]; tauto
      rw [heq_f]; cases c₀ <;> decide
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumB : ∑ c : EdgeColor, (FB.filter (RGBTiling.AvoidsOuter c)).card = FB.card := by
    have hswap : ∑ c : EdgeColor, (FB.filter (RGBTiling.AvoidsOuter c)).card =
        ∑ T ∈ FB, ((Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    have hone : ∀ T ∈ FB,
        ((Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c)).card = 1 := by
      intro T hT; obtain ⟨cN, cS, hne, h2, h3, h0, h1⟩ := (Finset.mem_filter.mp hT).2
      have heq_f : (Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c) =
          ({.red, .green, .blue} : Finset EdgeColor).filter (fun c ↦ cS ≠ c ∧ cN ≠ c) := by
        rw [huniv_ec]; ext c; simp only [Finset.mem_filter, RGBTiling.avoidsOuter_iff]
        rw [h0, h1, h2, h3]; tauto
      rw [heq_f]; cases cN <;> cases cS <;> first | exact (hne rfl).elim | decide
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
  calc 2 * FA.card = ∑ c : EdgeColor, (FA.filter (RGBTiling.AvoidsOuter c)).card := hsumA.symm
    _ = ∑ c : EdgeColor, (FB.filter (RGBTiling.AvoidsOuter c)).card :=
          Finset.sum_congr rfl fun c _ ↦ hbij_c c
    _ = FB.card := hsumB

/-- **Disproof of `#Type A = #Type B` in `thm:EPediamond2` (`RGB2_nolineno.tex:468`)**: for every
extremum non-`4`-colorable MPG `EP` and every edge `d₀`, the Type A and Type B `RGBTiling` counts
on `EP - {e}` are **never equal**. -/
theorem ncard_typeA_ne_ncard_typeB_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    {T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) | T.IsTypeA}.ncard ≠
    {T : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) | T.IsTypeB}.ncard := by
  obtain ⟨hpos, h2⟩ := two_mul_ncard_typeA_eq_ncard_typeB_of_ep hEP d₀
  omega

/-- **General Unconditional `1 : 2` Switching Law on Any `4`-Semi-MPG**: on any finite `4`-semi-MPG
`(M, d_out)`, if `T` is a Type A `RGBTiling` whose two non-outer edge colors both connect the
opposite outer vertices `d_out.fst` and `((M.facePerm ^ 2) d_out).fst`, then North-component
switching in those two colors yields **two distinct** Type B tilings of `(M, d_out)`. -/
theorem IsSemiMPG.exists_two_distinct_typeB_switches [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} (hM : IsSemiMPG M d_out 4) (T : RGBTiling M d_out)
    {c_out : EdgeColor}
    (hA : T.color (outerEdge M d_out 0) = c_out ∧ T.color (outerEdge M d_out 1) = c_out ∧
          T.color (outerEdge M d_out 2) = c_out ∧ T.color (outerEdge M d_out 3) = c_out)
    (hchains : ∀ c : EdgeColor, c ≠ c_out →
      (T.colorGraph c).Reachable d_out.fst ((M.facePerm ^ 2) d_out).fst) :
    let N := ((M.facePerm ^ 3) d_out).fst
    ∃ c₁ c₂ : EdgeColor, c₁ ≠ c₂ ∧ c₁ ≠ c_out ∧ c₂ ≠ c_out ∧
      (hM.switchComponent N c₁ T).IsTypeB ∧
      (hM.switchComponent N c₂ T).IsTypeB ∧
      hM.switchComponent N c₁ T ≠ hM.switchComponent N c₂ T := by
  intro N
  have hex2 : ∃ c₁ c₂ : EdgeColor, c₁ ≠ c₂ ∧ c₁ ≠ c_out ∧ c₂ ≠ c_out := by
    cases c_out
    · exact ⟨.green, .blue, by decide, by decide, by decide⟩
    · exact ⟨.red, .blue, by decide, by decide, by decide⟩
    · exact ⟨.red, .green, by decide, by decide, by decide⟩
  obtain ⟨c₁, c₂, h12, h1, h2⟩ := hex2
  have hav₁ : T.AvoidsOuter c₁ :=
    ⟨hA.1 ▸ h1.symm, hA.2.1 ▸ h1.symm, hA.2.2.1 ▸ h1.symm, hA.2.2.2 ▸ h1.symm⟩
  have hav₂ : T.AvoidsOuter c₂ :=
    ⟨hA.1 ▸ h2.symm, hA.2.1 ▸ h2.symm, hA.2.2.1 ▸ h2.symm, hA.2.2.2 ▸ h2.symm⟩
  obtain ⟨_, hc0₁, hc1₁, hc2₁, hc3₁⟩ := hM.switchComponent_north_outer c₁ T hav₁ (hchains c₁ h1)
  obtain ⟨_, hc0₂, hc1₂, hc2₂, hc3₂⟩ := hM.switchComponent_north_outer c₂ T hav₂ (hchains c₂ h2)
  have hB₁ : (hM.switchComponent N c₁ T).IsTypeB :=
    ⟨c₁.swapOther c_out, c_out, c₁.swapOther_ne_self h1.symm,
      hc2₁.trans (congrArg c₁.swapOther hA.2.2.1), hc3₁.trans (congrArg c₁.swapOther hA.2.2.2),
      hc0₁.trans hA.1, hc1₁.trans hA.2.1⟩
  have hB₂ : (hM.switchComponent N c₂ T).IsTypeB :=
    ⟨c₂.swapOther c_out, c_out, c₂.swapOther_ne_self h2.symm,
      hc2₂.trans (congrArg c₂.swapOther hA.2.2.1), hc3₂.trans (congrArg c₂.swapOther hA.2.2.2),
      hc0₂.trans hA.1, hc1₂.trans hA.2.1⟩
  refine ⟨c₁, c₂, h12, h1, h2, hB₁, hB₂, fun heq ↦ ?_⟩
  have hcol := congrArg (fun S : RGBTiling M d_out ↦ S.color (outerEdge M d_out 2)) heq
  rw [hc2₁, hc2₂, hA.2.2.1, EdgeColor.swapOther_eq_of_ne h1.symm h12.symm h2.symm,
    EdgeColor.swapOther_eq_of_ne h2.symm h12 h1.symm] at hcol
  exact h12 hcol.symm

end ComponentSwitching

/-! ### 4. Theorem `thm:EPNScolorable` and the `3ω - 6` Flipped MPGs Corollary -/

section EPNSColorable

variable {V : Type*}

private lemma isVertexConnected_two_of_le_local [Finite V] {G H : SimpleGraph V}
    (hle : G ≤ H) (h2 : G.IsVertexConnected 2) : H.IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V; obtain ⟨hcard3, hconn⟩ := (isVertexConnected_two_iff_card G).mp h2
  rw [isVertexConnected_two_iff_card]; refine ⟨hcard3, fun v ↦ ?_⟩
  obtain ⟨u₀⟩ := (hconn v).nonempty; rw [connected_iff]; refine ⟨fun x y ↦ ?_, ⟨u₀⟩⟩
  obtain ⟨p⟩ := (hconn v).preconnected x y
  exact ⟨p.map (⟨id, fun h ↦ hle h⟩ : G.induce ({v}ᶜ : Set V) →g H.induce ({v}ᶜ : Set V))⟩

private lemma edgeSet_addEdgeGraph {G : SimpleGraph V} {u w : V} (hne : u ≠ w) :
    (addEdgeGraph G u w).edgeSet = insert s(u, w) G.edgeSet := by
  ext e; induction e using Sym2.ind with | _ x y =>
  change (addEdgeGraph G u w).Adj x y ↔ s(x, y) = s(u, w) ∨ G.Adj x y
  rw [addEdgeGraph_adj, Sym2.eq_iff]
  exact ⟨fun h ↦ h.elim Or.inr (fun ⟨_, hxy⟩ ↦ Or.inl hxy), fun h ↦ h.elim (fun hxy ↦ hxy.elim
    (fun ⟨rfl, rfl⟩ ↦ Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩)
    (fun ⟨rfl, rfl⟩ ↦ Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩)) Or.inl⟩

/-- Any finite `2`-connected `PlanarMap` on `≥ 3` vertices with `3 * Nat.card V - 6` edges is a
maximal planar graph (`IsMPG`). -/
theorem isMPG_of_ncard_edgeSet_eq [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    (hcard3 : 3 ≤ Nat.card V) (h2 : G.IsVertexConnected 2)
    (hE : G.edgeSet.ncard = 3 * Nat.card V - 6) : IsMPG M := by
  classical
  let _ := Fintype.ofFinite V; refine ⟨hcard3, h2, fun d₀ ↦ ?_⟩; by_contra hne3_min
  obtain ⟨m, _, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
  have hge3 := three_le_minimalPeriod_facePerm h2 M d₀
  have hne3 : (M.facePerm ^ 3) d₀ ≠ d₀ := fun h3 ↦ by
    have hle3 := (show Function.IsPeriodicPt M.facePerm 3 d₀ by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact h3).minimalPeriod_le
      (by decide)
    omega
  have hm4 : 4 ≤ m := by
    by_contra hlt
    have hm3 : m = 3 := by omega
    rw [hm3] at hper; exact hne3 hper
  let d₁ := M.facePerm d₀; let d₂ := (M.facePerm ^ 2) d₀; let d₃ := (M.facePerm ^ 3) d₀
  have hne02 : d₀.fst ≠ d₂.fst := fun heq ↦ by
    have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ := hc_inj (by simpa [d₂] using heq)
    have : (0 : ℕ) = 2 := congrArg Fin.val hEq; omega
  have hne13 : d₁.fst ≠ d₃.fst := fun heq ↦ by
    have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ := hc_inj (by simpa [d₁, d₃] using heq)
    have : (1 : ℕ) = 3 := congrArg Fin.val hEq; omega
  have hpair : ∃ a b : G.Dart, M.SameFace a b ∧ a.fst ≠ b.fst ∧ ¬ G.Adj a.fst b.fst := by
    by_cases h02 : G.Adj d₀.fst d₂.fst
    · have hn13 := M.not_adj_of_face_quad h2 hne3 h02
      refine ⟨d₁, d₃, ⟨2, ?_⟩, hne13, hn13⟩
      dsimp only [d₁, d₃]; rw [zpow_ofNat, ← Perm.mul_apply, ← pow_succ]
    · exact ⟨d₀, d₂, ⟨2, rfl⟩, hne02, h02⟩
  obtain ⟨a, b, hface, hne, hnadj⟩ := hpair
  have h2₁ := isVertexConnected_two_of_le_local (le_addEdgeGraph G a.fst b.fst) h2
  have hncard₁ : (addEdgeGraph G a.fst b.fst).edgeSet.ncard = G.edgeSet.ncard + 1 := by
    rw [edgeSet_addEdgeGraph hne, Set.ncard_insert_of_notMem hnadj]
  have hbound :=
    ncard_edgeSet_le_three_mul_sub_six_rotation (toPlanarRotation (M.addChord hface hne hnadj)) h2₁
  omega

/-- Opposite vertices `N = (M.facePerm d₀).snd` and `S = (M.facePerm d₀.symm).snd` of any
$e$-diamond in a finite MPG on `≥ 4` vertices are distinct. -/
theorem ediamond_north_ne_south [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    (M.facePerm d₀).snd ≠ (M.facePerm d₀.symm).snd := by
  let Q := mpgDeleteEdge hM hcard4 d₀; let d_out := deleteEdgeOuterDart hM d₀
  have hsemi := isSemiMPG_mpgDeleteEdge hM hcard4 d₀
  obtain ⟨_, h1, _, h3⟩ := mpgDeleteEdge_outer_verts hM hcard4 d₀; intro heq
  have hsf : Q.SameFace ((Q.facePerm ^ 3) d_out) (Q.facePerm d_out) :=
    (Perm.SameCycle.symm ⟨3, by rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]⟩).trans
      ⟨1, by rw [zpow_one]⟩
  have hd_eq := Q.eq_of_sameFace_of_fst_eq hsemi.2.1 hsf (h3.trans (heq.trans h1.symm))
  have h2_fix : (Q.facePerm ^ 2) d_out = d_out := Q.facePerm.injective <| by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Perm.mul_apply] at hd_eq; exact hd_eq
  have hle2 := (show Function.IsPeriodicPt Q.facePerm 2 d_out by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact h2_fix).minimalPeriod_le
    (by decide)
  have hm4 : Function.minimalPeriod Q.facePerm d_out = 4 := hsemi.2.2.1; omega

/-- **Theorem `thm:EPNScolorable`(b) (`RGB2_nolineno.tex:520`)**: for any edge `e = ab` (dart `d₀`)
of an extremum non-`4`-colorable MPG `EP`, the flipped graph `EP - {e} ∪ {NS}` is `4`-colorable. -/
theorem colorable_four_deleteEdge_addOpposite_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    (addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)})
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd).Colorable 4 := by
  let hsemi := isSemiMPG_epDeleteEdge hEP d₀
  obtain ⟨T, hB⟩ := exists_typeB_of_ep hEP d₀
  obtain ⟨CQ, hCQ⟩ := hsemi.exists_coloringFour_of_rgbTiling T
  obtain ⟨h0, h1, h2, h3⟩ := mpgDeleteEdge_outer_verts hEP.isMPG
    (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)) d₀
  obtain ⟨_, hB_iff, _, _⟩ := hsemi.rgbTilingOfColoringFour_type_iff CQ
  rw [h0, h1, h2, h3, hCQ] at hB_iff
  have hNS_ne : CQ (M.facePerm d₀).snd ≠ CQ (M.facePerm d₀.symm).snd := (hB_iff.mp hB).2
  refine ⟨Coloring.mk CQ fun {x y} hxy ↦ ?_⟩; rw [addEdgeGraph_adj] at hxy
  rcases hxy with hQ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact CQ.valid hQ
  · exact hNS_ne
  · exact hNS_ne.symm

/-- Planar map structure on the flipped graph `EP - {e} ∪ {NS}` obtained by inserting chord `NS`
across the `4`-gon outer face of `epDeleteEdge hEP d₀`. -/
noncomputable def epFlipEdgePlanarMap [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    PlanarMap (addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)})
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd) := by
  let Q := epDeleteEdge hEP d₀; let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  have hcard4 : 4 ≤ Nat.card V := le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)
  obtain ⟨_, h1, _, h3⟩ := mpgDeleteEdge_outer_verts hEP.isMPG hcard4 d₀
  let dN := (Q.facePerm ^ 3) d_out; let dS := Q.facePerm d_out
  have hface : Q.SameFace dN dS :=
    (Perm.SameCycle.symm ⟨3, by rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]⟩).trans
      ⟨1, by rw [zpow_one]⟩
  have hne : dN.fst ≠ dS.fst := by rw [h3, h1]; exact ediamond_north_ne_south hEP.isMPG hcard4 d₀
  have hnadj : ¬ (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj dN.fst dS.fst := by
    rw [h3, h1]; exact fun h ↦ not_adj_ediamond_opposite_of_ep hEP d₀ (G.deleteEdges_le _ h)
  exact (Q.addChord hface hne hnadj).ofIso
    { toEquiv := Equiv.refl V
      map_rel_iff' := fun {x y} ↦ by
        change (addEdgeGraph _ _ _).Adj x y ↔ (addEdgeGraph _ dN.fst dS.fst).Adj x y; rw [h3, h1] }

/-- Every flipped planar map `epFlipEdgePlanarMap hEP d₀` on `EP - {e} ∪ {NS}` is a maximal planar
graph (`IsMPG`). -/
theorem isMPG_epFlipEdgePlanarMap [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    IsMPG (epFlipEdgePlanarMap hEP d₀) := by
  have hcard6 := six_le_card_of_ep hEP; have hsemi := isSemiMPG_epDeleteEdge hEP d₀
  have h2_H : (addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)})
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd).IsVertexConnected 2 :=
    isVertexConnected_two_of_le_local (le_addEdgeGraph _ _ _) hsemi.2.1
  have hne_NS := ediamond_north_ne_south hEP.isMPG (by omega) d₀
  have hnadj_NS : ¬ (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd :=
    fun h ↦ not_adj_ediamond_opposite_of_ep hEP d₀ (G.deleteEdges_le _ h)
  have hQ_card := hsemi.ncard_edgeSet_add_eq
  have hH_card : (addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)})
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd).edgeSet.ncard =
      (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet.ncard + 1 := by
    rw [edgeSet_addEdgeGraph hne_NS, Set.ncard_insert_of_notMem hnadj_NS]
  exact isMPG_of_ncard_edgeSet_eq (epFlipEdgePlanarMap hEP d₀) (by omega) h2_H (by omega)

/-- Family of graphs obtained from `M` by flipping any edge `e = ab` to the opposite diagonal `NS`
of its $e$-diamond (`RGB2_nolineno.tex:531-533`). -/
def epFlippedGraphSet {G : SimpleGraph V} (M : PlanarMap G) : Set (SimpleGraph V) :=
  Set.range fun d₀ : G.Dart ↦
    addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)})
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd

/-- **Unlabelled Corollary (`RGB2_nolineno.tex:531-533`)**: as `e` ranges over the edges of `EP`,
the modification `EP - {e} ∪ {NS}` produces `3|V| - 6` distinct `4`-colorable MPGs, each differing
from `EP` by deleting one edge (`e`) and adding one edge (`NS`). -/
theorem ncard_epFlippedGraphSet_eq_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) :
    (∀ H ∈ epFlippedGraphSet M,
      H.Colorable 4 ∧ (∃ MH : PlanarMap H, IsMPG MH) ∧
      (G.edgeSet \ H.edgeSet).ncard = 1 ∧ (H.edgeSet \ G.edgeSet).ncard = 1) ∧
    (epFlippedGraphSet M).ncard = 3 * Nat.card V - 6 := by
  classical
  let _ := Fintype.ofFinite V; have hcard6 := six_le_card_of_ep hEP
  let flip (d₀ : G.Dart) : SimpleGraph V :=
    addEdgeGraph (G.deleteEdges {s(d₀.fst, d₀.snd)})
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd
  have hsdiff_G : ∀ d₀ : G.Dart, G.edgeSet \ (flip d₀).edgeSet = {s(d₀.fst, d₀.snd)} := by
    intro d₀; ext e; induction e using Sym2.ind with | _ x y =>
    change (G.Adj x y ∧ ¬ (flip d₀).Adj x y) ↔ s(x, y) = s(d₀.fst, d₀.snd)
    rw [show (flip d₀).Adj x y ↔ _ from addEdgeGraph_adj _ _ _ x y, deleteEdges_adj,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hG, hnot⟩ ↦ by by_contra hne; exact hnot (Or.inl ⟨hG, hne⟩), fun heq ↦ ?_⟩
    have hnot_opp := not_adj_ediamond_opposite_of_ep hEP d₀
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨d₀.adj, fun h ↦ ?_⟩; rcases h with ⟨_, hne⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hne rfl
      · exact hnot_opp (h1 ▸ h2 ▸ d₀.adj)
      · exact hnot_opp (h1 ▸ h2 ▸ d₀.adj.symm)
    · refine ⟨d₀.adj.symm, fun h ↦ ?_⟩; rcases h with ⟨_, hne⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hne Sym2.eq_swap
      · exact hnot_opp (h1 ▸ h2 ▸ d₀.adj.symm)
      · exact hnot_opp (h1 ▸ h2 ▸ d₀.adj)
  have hsdiff_H : ∀ d₀ : G.Dart,
      (flip d₀).edgeSet \ G.edgeSet = {s((M.facePerm d₀).snd, (M.facePerm d₀.symm).snd)} := by
    intro d₀; have hne_NS := ediamond_north_ne_south hEP.isMPG (by omega) d₀
    ext e; induction e using Sym2.ind with | _ x y =>
    change ((flip d₀).Adj x y ∧ ¬ G.Adj x y) ↔
      s(x, y) = s((M.facePerm d₀).snd, (M.facePerm d₀.symm).snd)
    rw [show (flip d₀).Adj x y ↔ _ from addEdgeGraph_adj _ _ _ x y, deleteEdges_adj,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hnotG⟩ ↦ ?_, fun heq ↦ ?_⟩
    · rcases h with ⟨hG, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hnotG hG).elim
      · rfl
      · exact Sym2.eq_swap
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inr ⟨hne_NS, Or.inl ⟨rfl, rfl⟩⟩, not_adj_ediamond_opposite_of_ep hEP d₀⟩
      · exact ⟨Or.inr ⟨hne_NS.symm, Or.inr ⟨rfl, rfl⟩⟩,
          fun h ↦ not_adj_ediamond_opposite_of_ep hEP d₀ h.symm⟩
  have hflip_symm : ∀ d₀ : G.Dart, flip d₀.symm = flip d₀ := fun d₀ ↦ by
    ext x y
    simp only [flip, addEdgeGraph_adj, deleteEdges_adj, Set.mem_singleton_iff, Dart.symm_symm]
    rw [show s(d₀.symm.fst, d₀.symm.snd) = s(d₀.fst, d₀.snd) from Sym2.eq_swap]; tauto
  refine ⟨?_, ?_⟩
  · rintro H ⟨d₀, rfl⟩
    exact ⟨colorable_four_deleteEdge_addOpposite_of_ep hEP d₀,
      ⟨epFlipEdgePlanarMap hEP d₀, isMPG_epFlipEdgePlanarMap hEP d₀⟩,
      by change (G.edgeSet \ (flip d₀).edgeSet).ncard = 1; rw [hsdiff_G d₀, Set.ncard_singleton],
      by change ((flip d₀).edgeSet \ G.edgeSet).ncard = 1; rw [hsdiff_H d₀, Set.ncard_singleton]⟩
  · have hex_dart : ∀ e : G.edgeSet, ∃ d : G.Dart, s(d.fst, d.snd) = e.1 := by
      rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩
    let toFlip : G.edgeSet → epFlippedGraphSet M := fun e ↦
      ⟨flip (hex_dart e).choose, ⟨(hex_dart e).choose, rfl⟩⟩
    have hinj : Function.Injective toFlip := fun e₁ e₂ hEq ↦ by
      have hsd :=
        congrArg (fun K : SimpleGraph V ↦ G.edgeSet \ K.edgeSet) (congrArg Subtype.val hEq)
      dsimp only [toFlip] at hsd
      rw [hsdiff_G, hsdiff_G, Set.singleton_eq_singleton_iff,
        (hex_dart e₁).choose_spec, (hex_dart e₂).choose_spec] at hsd; exact Subtype.ext hsd
    have hsurj : Function.Surjective toFlip := by
      rintro ⟨H, d₀, rfl⟩; let e : G.edgeSet := ⟨s(d₀.fst, d₀.snd), d₀.adj⟩
      refine ⟨e, Subtype.ext ?_⟩; dsimp only [toFlip]; set d₁ := (hex_dart e).choose
      rcases Sym2.eq_iff.mp (hex_dart e).choose_spec with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [show d₁ = d₀ from Dart.ext _ _ (Prod.ext ha hb)]
      · rw [show d₁ = d₀.symm from Dart.ext _ _ (Prod.ext ha hb), hflip_symm]
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective toFlip ⟨hinj, hsurj⟩),
      Nat.card_coe_set_eq, hEP.isMPG.ncard_edgeSet_eq]

end EPNSColorable

end Papers.arxiv_2309_09999
