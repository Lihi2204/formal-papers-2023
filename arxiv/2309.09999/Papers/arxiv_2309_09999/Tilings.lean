module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.MapBasic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.ZMod.Defs

import Papers.arxiv_2309_09999.Exactness
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# R-Tilings, RGB-Tilings, Grand Tilings, and the First Fundamental Theorem

Formalizes the foundational single-color tiling (`IsRTiling`, `IsRTilingStar`), grand R-tiling
(`IsGrandRTiling`), and RGB-tiling (`RGBTiling`, `MPGRGBTiling`) theory on One Piece (MPGs and
$n$-semi-MPGs) referenced throughout `arXiv:2309.09999v1` (Part I results `RGB1-thm:4RGBtiling`,
`RGB1-thm:4RGBtilingGeneralization`, `RGB1-thm:RtilingOnePiece`,
`RGB1-thm:grandRtilingNoOddCycle`, `RGB1-thm:evenoddRGB`, and `RGB1-thm:RandomWalk`).

## Main declarations

* `Papers.«arxiv-2309.09999».EdgeColor`: the three edge colors `red`, `green`, `blue` with Klein
  four-group encoding `EdgeColor.toKlein : EdgeColor → ZMod 2 × ZMod 2`.
* `Papers.«arxiv-2309.09999».colorable_two_iff_no_odd_closed_walk`,
  `Papers.«arxiv-2309.09999».colorable_two_iff_no_odd_cycle`: equivalence between `H.Colorable 2`
  (bipartiteness) and absence of odd closed walks / odd simple cycles.
* `Papers.«arxiv-2309.09999».IsRTiling`, `Papers.«arxiv-2309.09999».IsRTilingStar`,
  `Papers.«arxiv-2309.09999».IsGrandRTiling`, `Papers.«arxiv-2309.09999».RGBTiling`,
  `Papers.«arxiv-2309.09999».MPGRGBTiling`: tiling carriers on semi-MPGs and MPGs, with synonym
  permutation `RGBTiling.permute`.
* `Papers.«arxiv-2309.09999».IsSemiMPG.isGrandRTiling`,
  `Papers.«arxiv-2309.09999».IsMPG.isGrandRTiling`: every R-tiling on One Piece is grand.
* `Papers.«arxiv-2309.09999».IsSemiMPG.exists_rgbTiling_extending`,
  `Papers.«arxiv-2309.09999».IsSemiMPG.colorable_four_iff_nonempty_rgbTiling`,
  `Papers.«arxiv-2309.09999».IsSemiMPG.colorable_four_iff_exists_rTilingStar`,
  `Papers.«arxiv-2309.09999».IsMPG.colorable_four_iff_nonempty_mpgRGBTiling`,
  `Papers.«arxiv-2309.09999».IsMPG.colorable_four_iff_exists_mpgRTilingStar`: the First
  Fundamental Theorem on One Piece (`RGB1-thm:4RGBtiling`).
* `Papers.«arxiv-2309.09999».IsSemiMPG.even_walk_colorCount_iff`,
  `Papers.«arxiv-2309.09999».IsSemiMPG.even_outer_colorCount_iff`,
  `Papers.«arxiv-2309.09999».even_walk_nonT_iff_same_part`: closed-walk and outer-facet RGB parity
  (`RGB1-thm:evenoddRGB`) and grand-tiling random-walk parity (`RGB1-thm:RandomWalk`).
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Edge Colors and Klein Four-Group Encoding -/

/-- The three edge colors `R`, `G`, `B` painted on edges of a planar map. -/
inductive EdgeColor : Type
  | red : EdgeColor
  | green : EdgeColor
  | blue : EdgeColor
  deriving DecidableEq, Repr

/-- Explicit `Fin 3` equivalence for `EdgeColor`. -/
def edgeColorEquivFin3 : EdgeColor ≃ Fin 3 where
  toFun
    | .red => 0
    | .green => 1
    | .blue => 2
  invFun
    | ⟨0, _⟩ => .red
    | ⟨1, _⟩ => .green
    | ⟨2, _⟩ => .blue
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeEdgeColor : Fintype EdgeColor :=
  Fintype.ofEquiv (Fin 3) edgeColorEquivFin3.symm

@[simp]
theorem card_edgeColor : Fintype.card EdgeColor = 3 := by
  rw [Fintype.card_congr edgeColorEquivFin3, Fintype.card_fin]

/-- Bijection between `Fin 4` (vertex colors `{1, 2, 3, 4}` represented as `0, 1, 2, 3`) and the
Klein four-group `ZMod 2 × ZMod 2`:
* `0 ↦ (0, 0)` (vertex color `1`)
* `1 ↦ (1, 0)` (vertex color `2`)
* `2 ↦ (0, 1)` (vertex color `3`, so `1`–`3` difference `(0, 1)` is `red`)
* `3 ↦ (1, 1)` (vertex color `4`, so `2`–`4` difference `(0, 1)` is `red`,
  `1`–`4`/`2`–`3` difference `(1, 1)` is `green`, and `1`–`2`/`3`–`4` difference `(1, 0)` is
  `blue`). -/
def fin4EquivKlein : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (1, 0)
    | ⟨2, _⟩ => (0, 1)
    | ⟨3, _⟩ => (1, 1)
  invFun p :=
    match p.1.val, p.2.val with
    | 0, 0 => 0
    | 1, 0 => 1
    | 0, 1 => 2
    | _, _ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> rfl

/-- Nonzero Klein four-group vector associated to each `EdgeColor`:
`red ↦ (0, 1)`, `green ↦ (1, 1)`, `blue ↦ (1, 0)`. -/
def EdgeColor.toKlein : EdgeColor → ZMod 2 × ZMod 2
  | .red => (0, 1)
  | .green => (1, 1)
  | .blue => (1, 0)

@[simp]
theorem EdgeColor.toKlein_ne_zero (c : EdgeColor) : c.toKlein ≠ 0 := by
  cases c <;> decide

theorem EdgeColor.toKlein_injective : Function.Injective EdgeColor.toKlein := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Partial inverse sending every nonzero vector of `ZMod 2 × ZMod 2` to its `EdgeColor`. -/
def EdgeColor.ofKlein (v : ZMod 2 × ZMod 2) (hv : v ≠ 0) : EdgeColor :=
  if h1 : v = (0, 1) then .red
  else if h2 : v = (1, 1) then .green
  else if h3 : v = (1, 0) then .blue
  else False.elim (by
    rcases v with ⟨x, y⟩
    fin_cases x <;> fin_cases y
    · exact hv rfl
    · exact h1 rfl
    · exact h3 rfl
    · exact h2 rfl)

@[simp]
theorem EdgeColor.toKlein_ofKlein (v : ZMod 2 × ZMod 2) (hv : v ≠ 0) :
    (EdgeColor.ofKlein v hv).toKlein = v := by
  rcases v with ⟨x, y⟩
  fin_cases x <;> fin_cases y
  · exact (hv rfl).elim
  · rfl
  · rfl
  · rfl

@[simp]
theorem EdgeColor.ofKlein_toKlein (c : EdgeColor) :
    EdgeColor.ofKlein c.toKlein c.toKlein_ne_zero = c := by
  cases c <;> rfl

/-- Three nonzero Klein vectors sum to `0` if and only if they are pairwise distinct. -/
theorem EdgeColor.toKlein_add_three_eq_zero_iff (c₁ c₂ c₃ : EdgeColor) :
    c₁.toKlein + c₂.toKlein + c₃.toKlein = 0 ↔ c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃ := by
  cases c₁ <;> cases c₂ <;> cases c₃ <;> decide

/-- Coordinate projection on `ZMod 2 × ZMod 2` witnessing the grand `ZMod 2`-quotient for color `c`
(`c.grandProj d.toKlein = 0 ↔ d = c`). -/
def EdgeColor.grandProj : EdgeColor → (ZMod 2 × ZMod 2) →+ ZMod 2
  | .red => AddMonoidHom.fst (ZMod 2) (ZMod 2)
  | .blue => AddMonoidHom.snd (ZMod 2) (ZMod 2)
  | .green => AddMonoidHom.fst (ZMod 2) (ZMod 2) + AddMonoidHom.snd (ZMod 2) (ZMod 2)

@[simp]
theorem EdgeColor.grandProj_eq_zero_iff (c d : EdgeColor) :
    c.grandProj d.toKlein = 0 ↔ d = c := by
  cases c <;> cases d <;> decide

/-- Coordinate projection on `ZMod 2 × ZMod 2` sending `c.toKlein` to `1` (used to `2`-color every
`c`-colored subgraph). -/
def EdgeColor.bipartiteProj : EdgeColor → (ZMod 2 × ZMod 2) →+ ZMod 2
  | .red => AddMonoidHom.snd (ZMod 2) (ZMod 2)
  | .blue => AddMonoidHom.fst (ZMod 2) (ZMod 2)
  | .green => AddMonoidHom.fst (ZMod 2) (ZMod 2)

@[simp]
theorem EdgeColor.bipartiteProj_toKlein (c : EdgeColor) :
    c.bipartiteProj c.toKlein = 1 := by
  cases c <;> rfl

private lemma klein_neg_eq (x : ZMod 2 × ZMod 2) : -x = x := by
  rcases x with ⟨a, b⟩
  exact Prod.ext (CharTwo.neg_eq a) (CharTwo.neg_eq b)

private lemma klein_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  rcases x with ⟨a, b⟩
  exact Prod.ext (CharTwo.add_self_eq_zero a) (CharTwo.add_self_eq_zero b)

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma dart_symm_edge_eq {V : Type*} {G : SimpleGraph V} (d : G.Dart) :
    s(d.symm.fst, d.symm.snd) = s(d.fst, d.snd) := by
  rcases d with ⟨⟨u, v⟩, _⟩
  exact Sym2.eq_swap

/-! ### 2. Bipartiteness vs. Absence of Odd Walks and Odd Cycles -/

section BipartiteOddWalk

variable {V : Type*}

/-- Along any walk in a graph `H` that is `2`-colored by `C : H.Coloring (ZMod 2)`, the endpoint
color difference equals `(p.length : ZMod 2)`. -/
theorem zmod2_coloring_walk_end {H : SimpleGraph V} (C : H.Coloring (ZMod 2))
    {u w : V} (p : H.Walk u w) :
    C w = C u + (p.length : ZMod 2) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, ih]
    have hne : C a ≠ C b := C.valid hab
    have hdiff : C b = C a + 1 := by
      rcases zmod2_eq_zero_or_one (C a) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (C b) with hb | hb
      · exact (hne (ha.trans hb.symm)).elim
      · rw [ha, hb]; rfl
      · rw [ha, hb]; decide
      · exact (hne (ha.trans hb.symm)).elim
    rw [hdiff, add_assoc, add_comm (1 : ZMod 2)]

/-- Canonical equivalence `Fin 2 ≃ ZMod 2`. -/
def fin2EquivZMod2 : Fin 2 ≃ ZMod 2 where
  toFun i := if i.1 = 0 then 0 else 1
  invFun z := if z.val = 0 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Every closed walk in a bipartite graph (`H.Colorable 2`) has even length. -/
theorem even_length_of_colorable_two {H : SimpleGraph V} (h2 : H.Colorable 2)
    {u : V} (p : H.Walk u u) : Even p.length := by
  obtain ⟨C₀⟩ := h2
  let C : H.Coloring (ZMod 2) := H.recolorOfEquiv fin2EquivZMod2 C₀
  have h := zmod2_coloring_walk_end C p
  have hzero : (p.length : ZMod 2) = 0 := by
    have h' := congrArg (fun x ↦ C u + x) h
    simpa [← add_assoc, CharTwo.add_self_eq_zero] using h'.symm
  rwa [ZMod.natCast_eq_zero_iff_even] at hzero

private def liftWalkCC {H : SimpleGraph V} {K : H.ConnectedComponent} :
    ∀ {a b : V} (q : H.Walk a b) (ha : a ∈ K.supp) (hb : b ∈ K.supp),
      (∀ z ∈ q.support, z ∈ K.supp) → K.toSimpleGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons h1 q₁, ha, hb, hsub =>
    have hb₁ : _ ∈ K.supp :=
      hsub _ (Walk.support_subset_support_cons q₁ h1 (Walk.start_mem_support _))
    have hadj : K.toSimpleGraph.Adj ⟨_, ha⟩ ⟨_, hb₁⟩ := h1
    .cons hadj (liftWalkCC q₁ hb₁ hb fun z hz ↦
      hsub z (Walk.support_subset_support_cons q₁ h1 hz))

private def mapWalkCC {H : SimpleGraph V} {K : H.ConnectedComponent} :
    ∀ {a b : K.supp}, K.toSimpleGraph.Walk a b → H.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons h1 q₁ => .cons h1 (mapWalkCC q₁)

private lemma length_mapWalkCC {H : SimpleGraph V} {K : H.ConnectedComponent} :
    ∀ {a b : K.supp} (q : K.toSimpleGraph.Walk a b), (mapWalkCC q).length = q.length
  | _, _, .nil => rfl
  | _, _, .cons _ q₁ => congrArg (· + 1) (length_mapWalkCC q₁)

/-- A graph `H` is `2`-colorable (bipartite) if and only if every closed walk in `H` has even
length. -/
theorem colorable_two_iff_no_odd_closed_walk {H : SimpleGraph V} :
    H.Colorable 2 ↔ ∀ (u : V) (p : H.Walk u u), Even p.length := by
  constructor
  · intro h2 u p
    exact even_length_of_colorable_two h2 p
  · intro heven
    rw [colorable_iff_forall_connectedComponent]
    intro K
    classical
    rcases K.nonempty_supp with ⟨v₀, hv₀⟩
    let r₀ : K.supp := ⟨v₀, hv₀⟩
    have hv₀_eq : H.connectedComponentMk v₀ = K := hv₀
    have hreach : ∀ x : K.supp, K.toSimpleGraph.Reachable r₀ x := by
      intro ⟨x, hx⟩
      have hx_eq : H.connectedComponentMk x = K := hx
      have hconn : H.Reachable v₀ x := ConnectedComponent.exact (hv₀_eq.trans hx_eq.symm)
      obtain ⟨p⟩ := hconn
      have hp_mem : ∀ z ∈ p.support, z ∈ K.supp := by
        intro z hz
        change H.connectedComponentMk z = K
        rw [← hv₀_eq]
        exact ConnectedComponent.sound (p.takeUntil z hz).reachable.symm
      exact ⟨liftWalkCC p hv₀ hx hp_mem⟩
    let lenf : K.supp → ℕ := fun x ↦ (hreach x).some.length
    let f : K.supp → Fin 2 := fun x ↦ if Even (lenf x) then 0 else 1
    refine ⟨Coloring.mk f ?_⟩
    intro x y hxy
    dsimp only [f]
    have hcyc_even : Even (lenf x + (lenf y + 1)) := by
      let px := (hreach x).some
      let py := (hreach y).some
      have hadj_xy : H.Adj x.1 y.1 := hxy
      let cyc : H.Walk r₀.1 r₀.1 :=
        (mapWalkCC px).append (.cons hadj_xy (mapWalkCC py).reverse)
      have hc := heven r₀.1 cyc
      have hlen : cyc.length = lenf x + (lenf y + 1) := by
        dsimp only [cyc]
        rw [Walk.length_append, Walk.length_cons, Walk.length_reverse,
          length_mapWalkCC, length_mapWalkCC]
      rwa [hlen] at hc
    by_cases hx : Even (lenf x) <;> by_cases hy : Even (lenf y)
    · obtain ⟨kx, hkx⟩ := hx
      obtain ⟨ky, hky⟩ := hy
      obtain ⟨kc, hkc⟩ := hcyc_even
      omega
    · simp only [hx, hy, ↓reduceIte]
      decide
    · simp only [hx, hy, ↓reduceIte]
      decide
    · rw [Nat.not_even_iff_odd] at hx hy
      obtain ⟨kx, hkx⟩ := hx
      obtain ⟨ky, hky⟩ := hy
      obtain ⟨kc, hkc⟩ := hcyc_even
      omega

private lemma exists_cons_append_of_not_nodup {α : Type*} :
    ∀ {l : List α}, ¬ l.Nodup → ∃ (l₁ : List α) (x : α) (l₂ l₃ : List α),
      l = l₁ ++ x :: l₂ ++ x :: l₃
  | [], h => (h List.nodup_nil).elim
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    by_cases hx : x ∈ xs
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
      exact ⟨[], x, l₂, l₃, rfl⟩
    · have hxs : ¬ xs.Nodup := fun hnd ↦ h ⟨hx, hnd⟩
      obtain ⟨l₁, y, l₂, l₃, rfl⟩ := exists_cons_append_of_not_nodup hxs
      exact ⟨x :: l₁, y, l₂, l₃, by simp⟩

/-- Every closed walk of odd length contains a simple cycle of odd length, so `H.Colorable 2` is
equivalent to having no odd simple cycle (`p.IsCycle → Even p.length`). -/
theorem colorable_two_iff_no_odd_cycle {H : SimpleGraph V} :
    H.Colorable 2 ↔ ∀ (u : V) (p : H.Walk u u), p.IsCycle → Even p.length := by
  rw [colorable_two_iff_no_odd_closed_walk]
  constructor
  · intro h u p _; exact h u p
  · intro hno_cyc u p
    classical
    suffices hlen : ∀ (n : ℕ) {w : V} (q : H.Walk w w), q.length = n → Even q.length from
      hlen p.length p rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w q hq_len
      rcases q with _ | ⟨ha, r⟩
      · exact Even.zero
      · by_cases hsup : r.support.Nodup
        · by_cases h2 : (Walk.cons ha r).length = 2
          · rw [h2]; decide
          · have hcyc : (Walk.cons ha r).IsCycle := by
              rw [Walk.cons_isCycle_iff]
              refine ⟨Walk.isPath_def r |>.mpr hsup, ?_⟩
              intro hedge
              have hr_len_one : r.length = 1 := by
                rcases r with _ | ⟨hb, r'⟩
                · simp at hedge
                · rw [Walk.edges_cons, List.mem_cons] at hedge
                  rcases hedge with heq | hmem_tail
                  · rcases Sym2.eq_iff.mp heq with ⟨hw_b, _⟩ | ⟨hw_c, _⟩
                    · exact (H.loopless.irrefl _ (hw_b ▸ ha)).elim
                    · subst hw_c
                      simp only [Walk.support_cons, List.nodup_cons] at hsup
                      have hr'_nil : r'.Nil := by
                        rcases r' with _ | ⟨hc, r''⟩
                        · exact .nil
                        · simp only [Walk.support_cons, List.nodup_cons] at hsup
                          exact (hsup.2.1 (Walk.end_mem_support _)).elim
                      cases hr'_nil
                      rfl
                  · simp only [Walk.support_cons, List.nodup_cons] at hsup
                    have hb_in : _ ∈ r'.support :=
                      Walk.fst_mem_support_of_mem_edges r' (Sym2.eq_swap ▸ hmem_tail)
                    exact (hsup.1 hb_in).elim
              exact absurd (by simp [Walk.length_cons, hr_len_one] : (Walk.cons ha r).length = 2) h2
            exact hno_cyc w (Walk.cons ha r) hcyc
        · obtain ⟨l₁, x, l₂, l₃, hsplit⟩ := exists_cons_append_of_not_nodup hsup
          have hex_loop : ∀ {a₀ b₀ : V} (s : H.Walk a₀ b₀) (l₁ l₂ l₃ : List V) (x : V),
              s.support = l₁ ++ x :: l₂ ++ x :: l₃ →
              ∃ (p₁ : H.Walk a₀ x) (q₁ : H.Walk x x) (p₂ : H.Walk x b₀),
                0 < q₁.length ∧ s.length = p₁.length + q₁.length + p₂.length := by
            intro a₀ b₀ s
            induction s with
            | nil =>
              intro l₁ l₂ l₃ x hs
              have hlen := congrArg List.length hs
              simp [List.length_append] at hlen
              omega
            | @cons u₁ v₁ w₁ h1 s₁ ihs =>
              intro l₁ l₂ l₃ x hs
              cases l₁ with
              | nil =>
                rw [Walk.support_cons, List.nil_append, List.cons_append] at hs
                obtain ⟨rfl, hs₁⟩ := List.cons.inj hs
                have hx_mem : u₁ ∈ s₁.support := by
                  rw [hs₁]
                  exact List.mem_append_right _ List.mem_cons_self
                let q_pre := s₁.takeUntil u₁ hx_mem
                let p₂ := s₁.dropUntil u₁ hx_mem
                have hlen_s₁ : s₁.length = q_pre.length + p₂.length := by
                  have h := (congrArg Walk.length (s₁.take_spec hx_mem)).symm
                  rwa [Walk.length_append] at h
                refine ⟨.nil, .cons h1 q_pre, p₂, by simp [Walk.length_cons], ?_⟩
                simp [Walk.length_cons, hlen_s₁]
                omega
              | cons z l₁' =>
                simp only [Walk.support_cons, List.cons_append, List.cons.injEq] at hs
                obtain ⟨rfl, hs₁⟩ := hs
                have hs₁' : s₁.support = l₁' ++ x :: l₂ ++ x :: l₃ := by
                  simpa [List.append_assoc] using hs₁
                obtain ⟨p₁, q₁, p₂, hq_pos, hlen_s₁⟩ := ihs l₁' l₂ l₃ x hs₁'
                refine ⟨.cons h1 p₁, q₁, p₂, hq_pos, ?_⟩
                simp [Walk.length_cons, hlen_s₁]
                omega
          obtain ⟨p₁, q₁, p₂, hq₁_pos, hr_len⟩ := hex_loop r l₁ l₂ l₃ x hsplit
          let q₂ : H.Walk w w := .cons ha (p₁.append p₂)
          have hq₂_len : q₂.length = 1 + p₁.length + p₂.length := by
            simp [q₂, Walk.length_cons, Walk.length_append]
            omega
          have htot : q₁.length + q₂.length = (Walk.cons ha r).length := by
            simp [Walk.length_cons, hr_len, hq₂_len]
            omega
          have hlt₁ : q₁.length < n := by omega
          have hlt₂ : q₂.length < n := by omega
          obtain ⟨k1, hk1⟩ := ih q₁.length hlt₁ q₁ rfl
          obtain ⟨k2, hk2⟩ := ih q₂.length hlt₂ q₂ rfl
          exact ⟨k1 + k2, by omega⟩

end BipartiteOddWalk

/-! ### 3. Single-Color Tilings, Grand Tilings, and RGB-Tilings on Planar Maps -/

section TilingTheory

variable {V : Type*}

/-- Subgraph of `G` spanned by an edge subset `T : Set (Sym2 V)`. -/
def edgeSubgraph (G : SimpleGraph V) (T : Set (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ T
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp]
theorem edgeSubgraph_adj {G : SimpleGraph V} {T : Set (Sym2 V)} {u v : V} :
    (edgeSubgraph G T).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ T := Iff.rfl

theorem edgeSubgraph_le (G : SimpleGraph V) (T : Set (Sym2 V)) : edgeSubgraph G T ≤ G :=
  fun _ _ h ↦ h.1

/-- An **R-tiling** (single-color tiling) on a planar map `M` relative to outer dart `d_out` is a
subset `T ⊆ G.edgeSet` such that every non-outer face contains **exactly one** edge of `T` among
its three boundary darts `d`, `M.facePerm d`, `(M.facePerm ^ 2) d`. -/
structure IsRTiling {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Set (Sym2 V)) : Prop where
  subset_edgeSet : T ⊆ G.edgeSet
  inner_unique : ∀ d : G.Dart, ¬ M.SameFace d d_out →
    (s(d.fst, d.snd) ∈ T ∧
      s((M.facePerm d).fst, (M.facePerm d).snd) ∉ T ∧
      s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∉ T) ∨
    (s(d.fst, d.snd) ∉ T ∧
      s((M.facePerm d).fst, (M.facePerm d).snd) ∈ T ∧
      s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∉ T) ∨
    (s(d.fst, d.snd) ∉ T ∧
      s((M.facePerm d).fst, (M.facePerm d).snd) ∉ T ∧
      s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∈ T)

/-- An **R-tiling on an MPG** `M`: every face of `M` contains exactly one edge of `T`. -/
structure IsMPGRTiling {G : SimpleGraph V} (M : PlanarMap G) (T : Set (Sym2 V)) : Prop where
  subset_edgeSet : T ⊆ G.edgeSet
  face_unique : ∀ d : G.Dart,
    (s(d.fst, d.snd) ∈ T ∧
      s((M.facePerm d).fst, (M.facePerm d).snd) ∉ T ∧
      s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∉ T) ∨
    (s(d.fst, d.snd) ∉ T ∧
      s((M.facePerm d).fst, (M.facePerm d).snd) ∈ T ∧
      s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∉ T) ∨
    (s(d.fst, d.snd) ∉ T ∧
      s((M.facePerm d).fst, (M.facePerm d).snd) ∉ T ∧
      s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∈ T)

/-- Every `IsMPGRTiling` on `M` is an `IsRTiling` relative to any outer dart `d_out`. -/
theorem IsMPGRTiling.isRTiling {G : SimpleGraph V} {M : PlanarMap G} {T : Set (Sym2 V)}
    (hT : IsMPGRTiling M T) (d_out : G.Dart) : IsRTiling M d_out T :=
  ⟨hT.subset_edgeSet, fun d _ ↦ hT.face_unique d⟩

/-- An **R-tiling$^\ast$** (`IsRTilingStar`) on `(M, d_out)` is an R-tiling without odd cycles
(equivalently, `edgeSubgraph G T` is `2`-colorable / bipartite). -/
def IsRTilingStar {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Set (Sym2 V)) : Prop :=
  IsRTiling M d_out T ∧ (edgeSubgraph G T).Colorable 2

/-- An **R-tiling$^\ast$** on an MPG `M`. -/
def IsMPGRTilingStar {G : SimpleGraph V} (M : PlanarMap G) (T : Set (Sym2 V)) : Prop :=
  IsMPGRTiling M T ∧ (edgeSubgraph G T).Colorable 2

theorem isRTilingStar_iff {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Set (Sym2 V)) :
    IsRTilingStar M d_out T ↔ IsRTiling M d_out T ∧ (edgeSubgraph G T).Colorable 2 := Iff.rfl

theorem isMPGRTilingStar_iff {G : SimpleGraph V} (M : PlanarMap G) (T : Set (Sym2 V)) :
    IsMPGRTilingStar M T ↔ IsMPGRTiling M T ∧ (edgeSubgraph G T).Colorable 2 := Iff.rfl

/-- A **grand R-tiling** (`IsGrandRTiling G T`) is a subset `T ⊆ G.edgeSet` admitting a vertex
bipartition `g : V → ZMod 2` (`V₁₃` vs `V₂₄`) such that an edge of `G` belongs to `T` iff its
endpoints lie in the same part (`g u = g v`). -/
def IsGrandRTiling (G : SimpleGraph V) (T : Set (Sym2 V)) : Prop :=
  T ⊆ G.edgeSet ∧ ∃ g : V → ZMod 2, ∀ ⦃u v : V⦄, G.Adj u v → (s(u, v) ∈ T ↔ g u = g v)

theorem isGrandRTiling_iff (G : SimpleGraph V) (T : Set (Sym2 V)) :
    IsGrandRTiling G T ↔
      T ⊆ G.edgeSet ∧ ∃ g : V → ZMod 2, ∀ ⦃u v : V⦄, G.Adj u v → (s(u, v) ∈ T ↔ g u = g v) :=
  Iff.rfl

/-- An **RGB-tiling** on a semi-MPG `(M, d_out)` assigns a color `color : Sym2 V → EdgeColor` to
edges (canonicalized to `.red` outside `G.edgeSet`) such that on every non-outer triangular face,
the three boundary edges receive pairwise distinct colors. -/
structure RGBTiling {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) where
  /-- Edge-coloring assignment on `Sym2 V`. -/
  color : Sym2 V → EdgeColor
  /-- Canonical `.red` value outside `G.edgeSet` for extensionality. -/
  color_of_notMem : ∀ e ∉ G.edgeSet, color e = .red
  /-- Pairwise distinctness of the three boundary edge colors on every non-outer face. -/
  inner_distinct : ∀ d : G.Dart, ¬ M.SameFace d d_out →
    color s(d.fst, d.snd) ≠ color s((M.facePerm d).fst, (M.facePerm d).snd) ∧
    color s((M.facePerm d).fst, (M.facePerm d).snd) ≠
      color s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∧
    color s(d.fst, d.snd) ≠ color s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd)

@[ext]
theorem RGBTiling.ext {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T₁ T₂ : RGBTiling M d_out} (h : ∀ e ∈ G.edgeSet, T₁.color e = T₂.color e) : T₁ = T₂ := by
  cases T₁ with | mk c₁ hn₁ _ =>
  cases T₂ with | mk c₂ hn₂ _ =>
  congr; ext e
  by_cases he : e ∈ G.edgeSet
  · exact h e he
  · rw [hn₁ e he, hn₂ e he]

/-- An **RGB-tiling on an MPG** `M`: every face of `M` has pairwise distinct colors on its three
boundary edges. -/
structure MPGRGBTiling {G : SimpleGraph V} (M : PlanarMap G) where
  /-- Edge-coloring assignment on `Sym2 V`. -/
  color : Sym2 V → EdgeColor
  /-- Canonical `.red` value outside `G.edgeSet` for extensionality. -/
  color_of_notMem : ∀ e ∉ G.edgeSet, color e = .red
  /-- Pairwise distinctness of the three boundary edge colors on every face of `M`. -/
  face_distinct : ∀ d : G.Dart,
    color s(d.fst, d.snd) ≠ color s((M.facePerm d).fst, (M.facePerm d).snd) ∧
    color s((M.facePerm d).fst, (M.facePerm d).snd) ≠
      color s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∧
    color s(d.fst, d.snd) ≠ color s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd)

@[ext]
theorem MPGRGBTiling.ext {G : SimpleGraph V} {M : PlanarMap G}
    {T₁ T₂ : MPGRGBTiling M} (h : ∀ e ∈ G.edgeSet, T₁.color e = T₂.color e) : T₁ = T₂ := by
  cases T₁ with | mk c₁ hn₁ _ =>
  cases T₂ with | mk c₂ hn₂ _ =>
  congr; ext e
  by_cases he : e ∈ G.edgeSet
  · exact h e he
  · rw [hn₁ e he, hn₂ e he]

/-- Restriction of an `MPGRGBTiling M` to `RGBTiling M d_out` for any dart `d_out`. -/
def MPGRGBTiling.toRGBTiling {G : SimpleGraph V} {M : PlanarMap G}
    (T : MPGRGBTiling M) (d_out : G.Dart) : RGBTiling M d_out where
  color := T.color
  color_of_notMem := T.color_of_notMem
  inner_distinct d _ := T.face_distinct d

/-- The single-color edge set `{e ∈ G.edgeSet | T.color e = c}` extracted from `T : RGBTiling`. -/
def RGBTiling.colorSet {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) (c : EdgeColor) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | T.color e = c}

@[simp]
theorem RGBTiling.mem_colorSet {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) (c : EdgeColor) (e : Sym2 V) :
    e ∈ T.colorSet c ↔ e ∈ G.edgeSet ∧ T.color e = c := by rfl

/-- The `c`-colored subgraph of `G` under `T : RGBTiling M d_out`. -/
def RGBTiling.colorGraph {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) (c : EdgeColor) : SimpleGraph V :=
  edgeSubgraph G (T.colorSet c)

@[simp]
theorem RGBTiling.colorGraph_adj {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) (c : EdgeColor) (u v : V) :
    (T.colorGraph c).Adj u v ↔ G.Adj u v ∧ T.color s(u, v) = c := by
  simp [RGBTiling.colorGraph, RGBTiling.colorSet]

/-- Synonym action (`RGB2_nolineno.tex:263`): permuting `R/G/B` by `σ : Perm EdgeColor` produces a
synonym `RGBTiling`. -/
noncomputable def RGBTiling.permute {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (σ : Perm EdgeColor) (T : RGBTiling M d_out) : RGBTiling M d_out where
  color e :=
    let _ := Classical.propDecidable (e ∈ G.edgeSet)
    if e ∈ G.edgeSet then σ (T.color e) else .red
  color_of_notMem e he := by simp [he]
  inner_distinct d hd := by
    have h0 : s(d.fst, d.snd) ∈ G.edgeSet := d.adj
    have h1 : s((M.facePerm d).fst, (M.facePerm d).snd) ∈ G.edgeSet := (M.facePerm d).adj
    have h2 : s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∈ G.edgeSet :=
      ((M.facePerm ^ 2) d).adj
    obtain ⟨hn01, hn12, hn02⟩ := T.inner_distinct d hd
    simp only [h0, h1, h2, ↓reduceIte, ne_eq, σ.injective.eq_iff]
    exact ⟨hn01, hn12, hn02⟩

@[simp]
theorem RGBTiling.permute_color_of_mem {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (σ : Perm EdgeColor) (T : RGBTiling M d_out) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (T.permute σ).color e = σ (T.color e) := by
  dsimp only [RGBTiling.permute, RGBTiling.color]
  simp [he]

/-- Two `RGBTiling`s are **synonyms** (`T₁ ≍_syn T₂`, `RGB2_nolineno.tex:263`) if one is obtained
from the other by a global permutation of `EdgeColor`. -/
def RGBTiling.IsSynonym {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T₁ T₂ : RGBTiling M d_out) : Prop :=
  ∃ σ : Perm EdgeColor, T₂ = T₁.permute σ

@[simp]
theorem RGBTiling.isSynonym_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T₁ T₂ : RGBTiling M d_out) :
    RGBTiling.IsSynonym T₁ T₂ ↔ ∃ σ : Perm EdgeColor, T₂ = T₁.permute σ := Iff.rfl

/-- Every color class `T.colorSet c` of an `RGBTiling` is an `IsRTiling`. -/
theorem RGBTiling.isRTiling_colorSet {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) (c : EdgeColor) : IsRTiling M d_out (T.colorSet c) where
  subset_edgeSet _ h := h.1
  inner_unique d hd := by
    have h0 : s(d.fst, d.snd) ∈ G.edgeSet := d.adj
    have h1 : s((M.facePerm d).fst, (M.facePerm d).snd) ∈ G.edgeSet := (M.facePerm d).adj
    have h2 : s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∈ G.edgeSet :=
      ((M.facePerm ^ 2) d).adj
    obtain ⟨hn01, hn12, hn02⟩ := T.inner_distinct d hd
    simp only [RGBTiling.mem_colorSet, h0, h1, h2, true_and]
    set c0 := T.color s(d.fst, d.snd)
    set c1 := T.color s((M.facePerm d).fst, (M.facePerm d).snd)
    set c2 := T.color s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd)
    revert hn01 hn12 hn02
    cases c0 <;> cases c1 <;> cases c2 <;> cases c <;> decide

/-! ### 4. Global Face-Sum Conservation and Exactness on One Piece -/

/-- Conservation of `2`-torsion `1`-cochains across faces of a finite planar map: if `A` is an
`AddCommGroup` in which every `x : A` satisfies `x + x = 0`, and `ω : G.Dart → A` satisfies
`ω d.symm = ω d`, then if `ω` sums to `0` around every face cycle **except possibly** the face of
`d_out`, then `ω` **also** sums to `0` around every face cycle! -/
theorem faceSum_eq_zero_of_other_faces_eq_zero [Finite V] {A : Type*} [AddCommGroup A]
    (hchar2 : ∀ x : A, x + x = 0) {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (ω : G.Dart → A) (hsymm : ∀ d : G.Dart, ω d.symm = ω d)
    (hinner : ∀ d : G.Dart, ¬ M.SameFace d d_out →
      ∑ i : Fin (Function.minimalPeriod M.facePerm d), ω ((M.facePerm ^ i.1) d) = 0) :
    ∀ d : G.Dart,
      ∑ i : Fin (Function.minimalPeriod M.facePerm d), ω ((M.facePerm ^ i.1) d) = 0 := by
  classical
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite _
  have htot : (∑ d : G.Dart, ω d) = 0 := by
    let _ := Fintype.ofFinite V
    have hpair : ∑ d : G.Dart, ω d =
        ∑ e ∈ G.edgeFinset,
          ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ s(d.fst, d.snd) = e), ω d := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d
        simp only [Finset.mem_univ, Finset.mem_biUnion, SimpleGraph.mem_edgeFinset,
          Finset.mem_filter, true_and, true_iff]
        exact ⟨s(d.fst, d.snd), d.adj, rfl⟩
      · intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦
          hne ((Finset.mem_filter.mp hd₁).2.symm.trans (Finset.mem_filter.mp hd₂).2)
    rw [hpair]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    let d₀ : G.Dart := ⟨(u, v), huv⟩
    have hset : Finset.univ.filter (fun d : G.Dart ↦ s(d.fst, d.snd) = s(u, v)) =
        {d₀, d₀.symm} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hd
        rcases Sym2.eq_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
        · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))
      · rintro (rfl | rfl)
        · rfl
        · exact Sym2.eq_swap
    have hne_symm : d₀ ≠ d₀.symm := fun h ↦ huv.ne (congrArg (fun x : G.Dart ↦ x.fst) h)
    rw [hset, Finset.sum_pair hne_symm, hsymm d₀, hchar2]
  let Faces := Quotient (SameCycle.setoid M.facePerm)
  let q_out : Faces := Quotient.mk _ d_out
  have hsum_eq_filter : ∀ (q : Faces) (d₁ : G.Dart), Quotient.mk _ d₁ = q →
      ∑ i : Fin (Function.minimalPeriod M.facePerm d₁), ω ((M.facePerm ^ i.1) d₁) =
        ∑ x ∈ Finset.univ.filter (fun x : G.Dart ↦ Quotient.mk _ x = q), ω x := by
    intro q d₁ hd₁
    set m₁ := Function.minimalPeriod M.facePerm d₁
    have hinj₁ : Function.Injective (fun i : Fin m₁ ↦ (M.facePerm ^ i.1) d₁) := by
      intro i j hij
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
        (by simpa only [Perm.coe_pow] using hij))
    have himg₁ : Finset.univ.image (fun i : Fin m₁ ↦ (M.facePerm ^ i.1) d₁) =
        Finset.univ.filter (fun x : G.Dart ↦ Quotient.mk _ x = q) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, ← hd₁,
        Quotient.eq]
      change (∃ i : Fin m₁, (M.facePerm ^ i.1) d₁ = x) ↔ M.SameFace x d₁
      rw [show M.SameFace x d₁ ↔ M.SameFace d₁ x from ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩,
        sameFace_iff_exists_lt_minimalPeriod]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, hk⟩, hx⟩⟩
    rw [← himg₁, Finset.sum_image (fun i _ j _ h ↦ hinj₁ h)]
  have horbit_sum : ∀ q : Faces,
      ∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ Quotient.mk _ x = q), ω d =
        if q = q_out then
          ∑ i : Fin (Function.minimalPeriod M.facePerm d_out), ω ((M.facePerm ^ i.1) d_out)
        else 0 := by
    intro q
    split_ifs with hq
    · subst hq
      exact (hsum_eq_filter q_out d_out rfl).symm
    · induction q using Quotient.inductionOn with | _ d₀ =>
      rw [← hsum_eq_filter _ d₀ rfl]
      exact hinner d₀ fun hsf ↦ hq (Quotient.sound hsf)
  have hpart : ∑ d : G.Dart, ω d =
      ∑ q : Faces, ∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ Quotient.mk _ x = q), ω d := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp
    · intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦
        hne ((Finset.mem_filter.mp hd₁).2.symm.trans (Finset.mem_filter.mp hd₂).2)
  have hout_zero : ∑ i : Fin (Function.minimalPeriod M.facePerm d_out),
      ω ((M.facePerm ^ i.1) d_out) = 0 := by
    rw [hpart] at htot
    simp only [horbit_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htot
    exact htot
  intro d
  by_cases hsf : M.SameFace d d_out
  · rw [hsum_eq_filter q_out d (Quotient.sound hsf), ← hsum_eq_filter q_out d_out rfl, hout_zero]
  · exact hinner d hsf

/-- **Part I Lemma (`RGB1-thm:RtilingOnePiece`)**: on One Piece (`IsSemiMPG M d_out n`), every
R-tiling `IsRTiling M d_out T` is automatically **grand** (`IsGrandRTiling G T`). -/
theorem IsSemiMPG.isGrandRTiling [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) {T : Set (Sym2 V)}
    (hT : IsRTiling M d_out T) : IsGrandRTiling G T := by
  classical
  refine ⟨hT.subset_edgeSet, ?_⟩
  let ω : G.Dart → ZMod 2 := fun d ↦ if s(d.fst, d.snd) ∈ T then 0 else 1
  have hsymm_eq : ∀ d : G.Dart, ω d.symm = ω d := fun d ↦ by
    dsimp only [ω]
    rw [dart_symm_edge_eq]
  have hinner : ∀ d : G.Dart, ¬ M.SameFace d d_out →
      ∑ i : Fin (Function.minimalPeriod M.facePerm d), ω ((M.facePerm ^ i.1) d) = 0 := by
    intro d hd
    have hper3 : Function.minimalPeriod M.facePerm d = 3 := hM.2.2.2 d hd
    let e : Fin 3 ≃ Fin (Function.minimalPeriod M.facePerm d) := finCongr hper3.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    have he0 : ((M.facePerm ^ (e 0).1) d) = d := rfl
    have he1 : ((M.facePerm ^ (e 1).1) d) = M.facePerm d := by
      change (M.facePerm ^ 1) d = M.facePerm d
      rw [pow_one]
    have he2 : ((M.facePerm ^ (e 2).1) d) = (M.facePerm ^ 2) d := rfl
    rw [he0, he1, he2]
    dsimp only [ω]
    rcases hT.inner_unique d hd with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp only [h0, h1, h2, ↓reduceIte] <;> decide
  have hface := faceSum_eq_zero_of_other_faces_eq_zero CharTwo.add_self_eq_zero M d_out ω
    hsymm_eq hinner
  have hantisymm : ∀ d : G.Dart, ω d.symm = -ω d := fun d ↦
    (hsymm_eq d).trans (CharTwo.neg_eq _).symm
  obtain ⟨g, hg⟩ := exact_of_faceSum_eq_zero hM.2.1 M ω hantisymm hface
  refine ⟨g, fun u v huv ↦ ?_⟩
  have hd := hg ⟨(u, v), huv⟩
  dsimp only [ω] at hd
  split_ifs at hd with hmem
  · simp only [hmem, true_iff]
    exact (sub_eq_zero.mp hd.symm).symm
  · simp only [hmem, false_iff]
    intro heq
    rw [heq, sub_self] at hd
    exact absurd hd (by decide)

private lemma IsMPG.nonempty_dart [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) : Nonempty G.Dart := by
  have hconn := hM.2.1.connected (by decide)
  have hnt : Nontrivial V := by
    let _ := Fintype.ofFinite V
    have h3 := hM.1
    rw [Nat.card_eq_fintype_card] at h3
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨w₀, hw₀⟩ := no_isolated_of_connected hconn v₀
  exact ⟨⟨(v₀, w₀), hw₀⟩⟩

/-- Every `IsMPGRTiling` on an MPG `M` is automatically grand (`IsGrandRTiling G T`). -/
theorem IsMPG.isGrandRTiling [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) {T : Set (Sym2 V)} (hT : IsMPGRTiling M T) : IsGrandRTiling G T := by
  obtain ⟨d₀⟩ := hM.nonempty_dart
  exact (hM.isSemiMPG d₀).isGrandRTiling (hT.isRTiling d₀)

/-- **Klein Exactness of `RGBTiling` on One Piece**: every `T : RGBTiling M d_out` on a finite
$n$-semi-MPG `(M, d_out)` comes from a Klein `4`-coloring `φ : V → ZMod 2 × ZMod 2` such that for
every edge `G.Adj u v`, `φ v - φ u = (T.color s(u, v)).toKlein`. -/
theorem IsSemiMPG.exists_klein_coloring_of_rgbTiling [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (T : RGBTiling M d_out) :
    ∃ φ : V → ZMod 2 × ZMod 2,
      ∀ ⦃u v : V⦄, G.Adj u v → φ v - φ u = (T.color s(u, v)).toKlein := by
  let ω : G.Dart → ZMod 2 × ZMod 2 := fun d ↦ (T.color s(d.fst, d.snd)).toKlein
  have hsymm_eq : ∀ d : G.Dart, ω d.symm = ω d := fun d ↦ by
    dsimp only [ω]
    rw [dart_symm_edge_eq]
  have hinner : ∀ d : G.Dart, ¬ M.SameFace d d_out →
      ∑ i : Fin (Function.minimalPeriod M.facePerm d), ω ((M.facePerm ^ i.1) d) = 0 := by
    intro d hd
    have hper3 : Function.minimalPeriod M.facePerm d = 3 := hM.2.2.2 d hd
    let e : Fin 3 ≃ Fin (Function.minimalPeriod M.facePerm d) := finCongr hper3.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    have he0 : ((M.facePerm ^ (e 0).1) d) = d := rfl
    have he1 : ((M.facePerm ^ (e 1).1) d) = M.facePerm d := by
      change (M.facePerm ^ 1) d = M.facePerm d
      rw [pow_one]
    have he2 : ((M.facePerm ^ (e 2).1) d) = (M.facePerm ^ 2) d := rfl
    rw [he0, he1, he2]
    exact (EdgeColor.toKlein_add_three_eq_zero_iff _ _ _).mpr (T.inner_distinct d hd)
  have hface := faceSum_eq_zero_of_other_faces_eq_zero klein_add_self M d_out ω hsymm_eq hinner
  have hantisymm : ∀ d : G.Dart, ω d.symm = -ω d := fun d ↦
    (hsymm_eq d).trans (klein_neg_eq _).symm
  obtain ⟨φ, hφ⟩ := exact_of_faceSum_eq_zero hM.2.1 M ω hantisymm hface
  exact ⟨φ, fun u v huv ↦ (hφ ⟨(u, v), huv⟩).symm⟩

/-- Every `RGBTiling` on a finite $n$-semi-MPG induces a proper `Fin 4`-vertex-coloring of `G`. -/
noncomputable def IsSemiMPG.toColoringFour [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (T : RGBTiling M d_out) : G.Coloring (Fin 4) := by
  let h_ex := hM.exists_klein_coloring_of_rgbTiling T
  refine Coloring.mk (fun v ↦ fin4EquivKlein.symm (h_ex.choose v)) ?_
  intro u v huv heq
  have hφ_eq : h_ex.choose u = h_ex.choose v := fin4EquivKlein.symm.injective heq
  have hdiff := h_ex.choose_spec huv
  rw [hφ_eq, sub_self] at hdiff
  exact (EdgeColor.toKlein_ne_zero _) hdiff.symm

/-- Conversely, every proper `Fin 4`-coloring `C : G.Coloring (Fin 4)` on an $n$-semi-MPG
`(M, d_out)` induces a canonical `RGBTiling M d_out` via Klein differences. -/
noncomputable def IsSemiMPG.rgbTilingOfColoringFour {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (C : G.Coloring (Fin 4)) : RGBTiling M d_out := by
  let kcol : ∀ {u v : V}, G.Adj u v → EdgeColor := fun {u v} huv ↦
    EdgeColor.ofKlein (fin4EquivKlein (C v) - fin4EquivKlein (C u)) (by
      intro h0
      exact C.valid huv (fin4EquivKlein.injective (sub_eq_zero.mp h0).symm))
  have hkcol_klein : ∀ {u v : V} (huv : G.Adj u v),
      (kcol huv).toKlein = fin4EquivKlein (C v) - fin4EquivKlein (C u) :=
    fun _ ↦ EdgeColor.toKlein_ofKlein _ _
  have hkcol_symm : ∀ {u v : V} (huv : G.Adj u v), kcol huv = kcol huv.symm := by
    intro u v huv
    apply EdgeColor.toKlein_injective
    rw [hkcol_klein huv, hkcol_klein huv.symm]
    have hneg : fin4EquivKlein (C u) - fin4EquivKlein (C v) =
        -(fin4EquivKlein (C v) - fin4EquivKlein (C u)) := by abel
    rw [hneg, klein_neg_eq]
  let fPair : Sym2 V → EdgeColor := Sym2.lift ⟨fun u v ↦
    let _ := Classical.propDecidable (G.Adj u v)
    if huv : G.Adj u v then kcol huv else .red,
    by
      intro u v
      dsimp only
      split_ifs with h1 h2 h2
      · exact hkcol_symm h1
      · exact (h2 h1.symm).elim
      · exact (h1 h2.symm).elim
      · rfl⟩
  have hfPair_dart : ∀ x : G.Dart, fPair s(x.fst, x.snd) = kcol x.adj := by
    intro x
    rcases x with ⟨⟨u, v⟩, huv⟩
    simp [fPair, huv]
  refine
    { color := fPair
      color_of_notMem := fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        have huv : ¬ G.Adj u v := he
        simp [fPair, huv]
      inner_distinct := fun d hd ↦ ?_ }
  have hper3 : Function.minimalPeriod M.facePerm d = 3 := hM.2.2.2 d hd
  have hfix3 : (M.facePerm ^ 3) d = d := by
    rw [← hper3]
    exact facePerm_pow_minimalPeriod M d
  have h01 : d.snd = (M.facePerm d).fst := (M.facePerm_fst d).symm
  have h12 : (M.facePerm d).snd = ((M.facePerm ^ 2) d).fst := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, Perm.mul_apply, M.facePerm_fst]
  have h20 : ((M.facePerm ^ 2) d).snd = d.fst := by
    have h := M.facePerm_fst ((M.facePerm ^ 2) d)
    rw [← Perm.mul_apply, ← pow_succ', hfix3] at h
    exact h.symm
  rw [hfPair_dart d, hfPair_dart (M.facePerm d), hfPair_dart ((M.facePerm ^ 2) d),
    ← EdgeColor.toKlein_add_three_eq_zero_iff,
    hkcol_klein d.adj, hkcol_klein (M.facePerm d).adj, hkcol_klein ((M.facePerm ^ 2) d).adj,
    h01, h12, h20]
  abel

@[simp]
theorem IsSemiMPG.rgbTilingOfColoringFour_toKlein {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4))
    {u v : V} (huv : G.Adj u v) :
    ((hM.rgbTilingOfColoringFour C).color s(u, v)).toKlein =
      fin4EquivKlein (C v) - fin4EquivKlein (C u) := by
  dsimp only [IsSemiMPG.rgbTilingOfColoringFour]
  simp only [Sym2.lift_mk, huv, ↓reduceDIte, EdgeColor.toKlein_ofKlein]

/-- On One Piece (`IsSemiMPG M d_out n`), **every** color class `T.colorSet c` of **any**
`T : RGBTiling M d_out` is automatically bipartite (`Colorable 2`), hence an `IsRTilingStar`! -/
theorem IsSemiMPG.colorable_two_colorGraph [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (T : RGBTiling M d_out) (c : EdgeColor) :
    (T.colorGraph c).Colorable 2 := by
  obtain ⟨φ, hφ⟩ := hM.exists_klein_coloring_of_rgbTiling T
  let f : V → Fin 2 := fun v ↦ fin2EquivZMod2.symm (c.bipartiteProj (φ v))
  refine ⟨Coloring.mk f ?_⟩
  intro u v huv
  rw [RGBTiling.colorGraph_adj] at huv
  intro heq
  have hp_eq : c.bipartiteProj (φ u) = c.bipartiteProj (φ v) := fin2EquivZMod2.symm.injective heq
  have hdiff : c.bipartiteProj (φ v - φ u) = 0 := by
    rw [map_sub, hp_eq, sub_self]
  rw [hφ huv.1, huv.2, EdgeColor.bipartiteProj_toKlein] at hdiff
  exact absurd hdiff (by decide)

/-- Every color class of `T : RGBTiling M d_out` on a finite $n$-semi-MPG is an `IsRTilingStar`. -/
theorem IsSemiMPG.isRTilingStar_colorSet [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (T : RGBTiling M d_out) (c : EdgeColor) :
    IsRTilingStar M d_out (T.colorSet c) :=
  ⟨T.isRTiling_colorSet c, hM.colorable_two_colorGraph T c⟩

/-- **Part I Lemma (`RGB1-thm:grandRtilingNoOddCycle`)**: every grand R-tiling `T` without odd
cycles (`IsGrandRTiling G T` + `(edgeSubgraph G T).Colorable 2`) induces a `4`-coloring of `G` in
which `T` is the exact `.red` edge class! -/
theorem exists_coloring_four_of_isGrandRTiling {G : SimpleGraph V} {T : Set (Sym2 V)}
    (hgrand : IsGrandRTiling G T) (hbip : (edgeSubgraph G T).Colorable 2) :
    ∃ C : G.Coloring (Fin 4), ∀ ⦃u v : V⦄, G.Adj u v →
      (s(u, v) ∈ T ↔
        fin4EquivKlein (C v) - fin4EquivKlein (C u) = EdgeColor.red.toKlein) := by
  obtain ⟨_, g, hg⟩ := hgrand
  obtain ⟨C₂₀⟩ := hbip
  let C₂ : (edgeSubgraph G T).Coloring (ZMod 2) :=
    (edgeSubgraph G T).recolorOfEquiv fin2EquivZMod2 C₂₀
  let φ : V → ZMod 2 × ZMod 2 := fun v ↦ (g v, C₂ v)
  have hvalid : ∀ {u v : V}, G.Adj u v → φ u ≠ φ v := by
    intro u v huv heq
    have hg_eq : g u = g v := congrArg Prod.fst heq
    have hC_eq : C₂ u = C₂ v := congrArg Prod.snd heq
    have hmem : s(u, v) ∈ T := (hg huv).mpr hg_eq
    exact C₂.valid ⟨huv, hmem⟩ hC_eq
  let C : G.Coloring (Fin 4) := Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ v)) fun huv h ↦
    hvalid huv (fin4EquivKlein.symm.injective h)
  refine ⟨C, fun u v huv ↦ ?_⟩
  have hφ : ∀ w, fin4EquivKlein (C w) = (g w, C₂ w) := fun w ↦
    fin4EquivKlein.apply_symm_apply (φ w)
  rw [hφ v, hφ u]
  constructor
  · intro hmem
    have hg_eq : g u = g v := (hg huv).mp hmem
    have hne : C₂ u ≠ C₂ v := C₂.valid ⟨huv, hmem⟩
    have hC_diff : C₂ v - C₂ u = 1 := by
      rcases zmod2_eq_zero_or_one (C₂ u) with hu | hu <;>
        rcases zmod2_eq_zero_or_one (C₂ v) with hv | hv
      · exact (hne (hu.trans hv.symm)).elim
      · rw [hu, hv]; rfl
      · rw [hu, hv]; decide
      · exact (hne (hu.trans hv.symm)).elim
    exact Prod.ext (by rw [Prod.fst_sub, hg_eq, sub_self]; rfl) (by rw [Prod.snd_sub, hC_diff]; rfl)
  · intro hred
    have hg_sub : g v - g u = 0 := congrArg Prod.fst hred
    exact (hg huv).mpr (sub_eq_zero.mp hg_sub).symm

/-- **Extension of Single-Color `IsRTilingStar` to `RGBTiling` on One Piece**: for any color
`c : EdgeColor` and any `IsRTilingStar M d_out T` on a finite $n$-semi-MPG, there exists an
`RGBTiling M d_out` whose `c`-colored edge set is `T`. -/
theorem IsSemiMPG.exists_rgbTiling_extending [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (c : EdgeColor) {T : Set (Sym2 V)} (hT : IsRTilingStar M d_out T) :
    ∃ T_rgb : RGBTiling M d_out, T_rgb.colorSet c = T := by
  obtain ⟨C, hC⟩ := exists_coloring_four_of_isGrandRTiling (hM.isGrandRTiling hT.1) hT.2
  let T₀ := hM.rgbTilingOfColoringFour C
  have hT₀_red : T₀.colorSet .red = T := by
    ext e
    simp only [RGBTiling.mem_colorSet]
    constructor
    · rintro ⟨he, hcol⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := he
      refine (hC huv).mpr ?_
      rw [← hM.rgbTilingOfColoringFour_toKlein C huv, hcol]
    · intro heT
      have heG : e ∈ G.edgeSet := hT.1.subset_edgeSet heT
      refine ⟨heG, ?_⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := heG
      apply EdgeColor.toKlein_injective
      rw [hM.rgbTilingOfColoringFour_toKlein C huv]
      exact (hC huv).mp heT
  refine ⟨T₀.permute (Equiv.swap .red c), ?_⟩
  ext e
  simp only [RGBTiling.mem_colorSet]
  constructor
  · rintro ⟨he, hcol⟩
    rw [RGBTiling.permute_color_of_mem _ _ he] at hcol
    have hred : T₀.color e = .red := by
      have h := Equiv.swap_apply_def .red c (T₀.color e)
      rcases c with _ | _ | _ <;> cases htc : T₀.color e <;> simp_all
    rw [← hT₀_red]
    exact ⟨he, hred⟩
  · intro heT
    have heG : e ∈ G.edgeSet := hT.1.subset_edgeSet heT
    have hred : T₀.color e = .red := by
      have hmem : e ∈ T₀.colorSet .red := hT₀_red.symm ▸ heT
      exact hmem.2
    refine ⟨heG, ?_⟩
    rw [RGBTiling.permute_color_of_mem _ _ heG, hred, Equiv.swap_apply_left]

/-- **First Fundamental Theorem on $n$-Semi-MPGs (`RGB1-thm:4RGBtiling`)**: for a finite
$n$-semi-MPG `(M, d_out)`, `G.Colorable 4` iff `RGBTiling M d_out` is nonempty. -/
theorem IsSemiMPG.colorable_four_iff_nonempty_rgbTiling [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) :
    G.Colorable 4 ↔ Nonempty (RGBTiling M d_out) :=
  ⟨fun ⟨C⟩ ↦ ⟨hM.rgbTilingOfColoringFour C⟩, fun ⟨T⟩ ↦ ⟨hM.toColoringFour T⟩⟩

/-- **First Fundamental Theorem (Single-Color Form) on $n$-Semi-MPGs**: `G.Colorable 4` iff `M`
admits an `IsRTilingStar M d_out T`. -/
theorem IsSemiMPG.colorable_four_iff_exists_rTilingStar [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) :
    G.Colorable 4 ↔ ∃ T : Set (Sym2 V), IsRTilingStar M d_out T := by
  rw [hM.colorable_four_iff_nonempty_rgbTiling]
  exact ⟨fun ⟨T_rgb⟩ ↦ ⟨T_rgb.colorSet .red, hM.isRTilingStar_colorSet T_rgb .red⟩,
    fun ⟨_, hT⟩ ↦ let ⟨T_rgb, _⟩ := hM.exists_rgbTiling_extending .red hT; ⟨T_rgb⟩⟩

/-- **First Fundamental Theorem on MPGs (`RGB1-thm:4RGBtiling`)**: for a finite MPG `M`,
`G.Colorable 4` iff `MPGRGBTiling M` is nonempty. -/
theorem IsMPG.colorable_four_iff_nonempty_mpgRGBTiling [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) :
    G.Colorable 4 ↔ Nonempty (MPGRGBTiling M) := by
  obtain ⟨d₀⟩ := hM.nonempty_dart
  have hsemi := hM.isSemiMPG d₀
  constructor
  · intro ⟨C⟩
    let T₁ := hsemi.rgbTilingOfColoringFour C
    let T₂ := (hM.isSemiMPG d₀.symm).rgbTilingOfColoringFour C
    have heq_col : T₁.color = T₂.color := rfl
    refine ⟨{
      color := T₁.color
      color_of_notMem := T₁.color_of_notMem
      face_distinct := fun d ↦ by
        by_cases hsf : M.SameFace d d₀
        · have hnot : ¬ M.SameFace d d₀.symm := fun h ↦
            not_sameFace_symm hM.2.1 M d₀ (hsf.symm.trans h)
          rw [heq_col]
          exact T₂.inner_distinct d hnot
        · exact T₁.inner_distinct d hsf
    }⟩
  · rintro ⟨T⟩
    exact ⟨hsemi.toColoringFour (T.toRGBTiling d₀)⟩

/-- **First Fundamental Theorem (Single-Color Form) on MPGs (`RGB1-thm:4RGBtiling`)**: for a finite
MPG `M`, `G.Colorable 4` iff `M` admits an `IsMPGRTilingStar M T`. -/
theorem IsMPG.colorable_four_iff_exists_mpgRTilingStar [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) :
    G.Colorable 4 ↔ ∃ T : Set (Sym2 V), IsMPGRTilingStar M T := by
  obtain ⟨d₀⟩ := hM.nonempty_dart
  have hsemi := hM.isSemiMPG d₀
  constructor
  · intro h4
    obtain ⟨T_mpg⟩ := (hM.colorable_four_iff_nonempty_mpgRGBTiling).mp h4
    let T_r := (T_mpg.toRGBTiling d₀).colorSet .red
    refine ⟨T_r, ⟨fun _ h ↦ h.1, fun d ↦ ?_⟩,
      hsemi.colorable_two_colorGraph (T_mpg.toRGBTiling d₀) .red⟩
    by_cases hsf : M.SameFace d d₀
    · have hnot : ¬ M.SameFace d d₀.symm := fun h ↦
        not_sameFace_symm hM.2.1 M d₀ (hsf.symm.trans h)
      exact ((T_mpg.toRGBTiling d₀.symm).isRTiling_colorSet .red).inner_unique d hnot
    · exact ((T_mpg.toRGBTiling d₀).isRTiling_colorSet .red).inner_unique d hsf
  · rintro ⟨T, hT, hbip⟩
    exact (hsemi.colorable_four_iff_exists_rTilingStar).mpr ⟨T, hT.isRTiling d₀, hbip⟩

/-! ### 5. Walk and Cycle RGB Parity (`RGB1-thm:evenoddRGB` and `RGB1-thm:RandomWalk`) -/

/-- Number of edges of `p : G.Walk u w` belonging to an edge set `S : Set (Sym2 V)`, defined by
structural recursion on `p`. -/
noncomputable def walkEdgeCount {G : SimpleGraph V} (S : Set (Sym2 V)) :
    ∀ {u w : V}, G.Walk u w → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := b) _ p =>
    (let _ := Classical.propDecidable (s(u, b) ∈ S); if s(u, b) ∈ S then 1 else 0) +
      walkEdgeCount S p

@[simp]
theorem walkEdgeCount_nil {G : SimpleGraph V} (S : Set (Sym2 V)) (u : V) :
    walkEdgeCount S (Walk.nil : G.Walk u u) = 0 := by rfl

theorem walkEdgeCount_cons {G : SimpleGraph V} (S : Set (Sym2 V))
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkEdgeCount S (.cons h p) =
      (let _ := Classical.propDecidable (s(u, v) ∈ S); if s(u, v) ∈ S then 1 else 0) +
        walkEdgeCount S p := by rfl

/-- **Random-Walk Parity Lemma (`RGB1-thm:RandomWalk`)**: for a grand R-tiling `IsGrandRTiling G T`
with vertex bipartition `g : V → ZMod 2` (`s(u, v) ∈ T ↔ g x = g y`), along any walk
`p : G.Walk u w`, `(walkEdgeCount Tᶜ p : ZMod 2) = g w - g u`. -/
theorem grandRTiling_walk_compl_zmod2 {G : SimpleGraph V} {T : Set (Sym2 V)}
    {g : V → ZMod 2} (hg : ∀ ⦃x y : V⦄, G.Adj x y → (s(x, y) ∈ T ↔ g x = g y))
    {u w : V} (p : G.Walk u w) :
    (walkEdgeCount Tᶜ p : ZMod 2) = g w - g u := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [walkEdgeCount_cons, Nat.cast_add, ih]
    have hstep : ((let _ := Classical.propDecidable (s(a, b) ∈ Tᶜ);
        if s(a, b) ∈ Tᶜ then (1 : ℕ) else 0 : ℕ) : ZMod 2) = g b - g a := by
      classical
      by_cases hmem : s(a, b) ∈ T
      · have hnot : s(a, b) ∉ Tᶜ := fun hc ↦ hc hmem
        have heq : g a = g b := (hg hab).mp hmem
        simp [hnot, heq]
      · have hcompl : s(a, b) ∈ Tᶜ := hmem
        have hne : g a ≠ g b := fun heq ↦ hmem ((hg hab).mpr heq)
        simp only [hcompl, ↓reduceIte, Nat.cast_one]
        rcases zmod2_eq_zero_or_one (g a) with ha | ha <;>
          rcases zmod2_eq_zero_or_one (g b) with hb | hb
        · exact (hne (ha.trans hb.symm)).elim
        · rw [ha, hb]; rfl
        · rw [ha, hb]; decide
        · exact (hne (ha.trans hb.symm)).elim
    rw [hstep]
    abel

/-- Along any walk `p : G.Walk u w`, `walkEdgeCount T p + walkEdgeCount Tᶜ p = p.length`. -/
theorem walkEdgeCount_add_compl {G : SimpleGraph V} (T : Set (Sym2 V))
    {u w : V} (p : G.Walk u w) :
    walkEdgeCount T p + walkEdgeCount Tᶜ p = p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    classical
    rw [walkEdgeCount_cons, walkEdgeCount_cons, Walk.length_cons]
    by_cases hmem : s(a, b) ∈ T
    · have hnot : s(a, b) ∉ Tᶜ := fun hc ↦ hc hmem
      simp only [hmem, hnot, ↓reduceIte]
      omega
    · have hcompl : s(a, b) ∈ Tᶜ := hmem
      simp only [hmem, hcompl, ↓reduceIte]
      omega

/-- **Grand-Tiling Endpoint Parity (`RGB1-thm:RandomWalk`)**: for a grand R-tiling `T` with
bipartition `g : V → ZMod 2`, a walk `p : G.Walk u w` traverses an even number of non-`T` edges iff
`g u = g w`. -/
theorem even_walk_nonT_iff_same_part {G : SimpleGraph V} {T : Set (Sym2 V)}
    {g : V → ZMod 2} (hg : ∀ ⦃x y : V⦄, G.Adj x y → (s(x, y) ∈ T ↔ g x = g y))
    {u w : V} (p : G.Walk u w) :
    Even (walkEdgeCount Tᶜ p) ↔ g u = g w := by
  rw [← ZMod.natCast_eq_zero_iff_even, grandRTiling_walk_compl_zmod2 hg p, sub_eq_zero, eq_comm]

/-- If `u` and `w` are connected by a walk in `edgeSubgraph G T` for a grand R-tiling `T` with
bipartition `g`, then `g u = g w`. -/
theorem same_part_of_reachable_edgeSubgraph {G : SimpleGraph V} {T : Set (Sym2 V)}
    {g : V → ZMod 2} (hg : ∀ ⦃x y : V⦄, G.Adj x y → (s(x, y) ∈ T ↔ g x = g y))
    {u w : V} (hr : (edgeSubgraph G T).Reachable u w) : g u = g w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    exact ((hg hab.1).mp hab.2).trans ih

/-- **Part I Lemma (`RGB1-thm:evenoddRGB`)**: in a finite $n$-semi-MPG `(M, d_out)` with
`T : RGBTiling M d_out`, along **every** closed walk `p : G.Walk u u`, the number of `c`-colored
edges has the **same parity** as `p.length` (`Even (walkEdgeCount (T.colorSet c) p) ↔
Even p.length`). -/
theorem IsSemiMPG.even_walk_colorCount_iff [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (T : RGBTiling M d_out) (c : EdgeColor) {u : V} (p : G.Walk u u) :
    Even (walkEdgeCount (T.colorSet c) p) ↔ Even p.length := by
  obtain ⟨_, g, hg⟩ := hM.isGrandRTiling (T.isRTiling_colorSet c)
  have heven_compl : Even (walkEdgeCount (T.colorSet c)ᶜ p) :=
    (even_walk_nonT_iff_same_part hg p).mpr rfl
  have hsum := walkEdgeCount_add_compl (T.colorSet c) p
  obtain ⟨k, hk⟩ := heven_compl
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + k, by omega⟩
  · rintro ⟨m, hm⟩
    exact ⟨m - k, by omega⟩

/-- Number of outer-boundary darts of `(M, d_out)` having color `c` under `T : RGBTiling M d_out`.
-/
noncomputable def RGBTiling.outerColorCount {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (T : RGBTiling M d_out) (c : EdgeColor) : ℕ :=
  (Finset.univ.filter (fun i : Fin (Function.minimalPeriod M.facePerm d_out) ↦
    T.color s(((M.facePerm ^ i.1) d_out).fst, ((M.facePerm ^ i.1) d_out).snd) = c)).card

/-- Sum of `T.outerColorCount c` over `c ∈ {.red, .green, .blue}` equals the outer face period. -/
theorem RGBTiling.sum_outerColorCount {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (T : RGBTiling M d_out) :
    T.outerColorCount .red + T.outerColorCount .green + T.outerColorCount .blue =
      Function.minimalPeriod M.facePerm d_out := by
  classical
  set m := Function.minimalPeriod M.facePerm d_out
  let col (i : Fin m) := T.color s(((M.facePerm ^ i.1) d_out).fst, ((M.facePerm ^ i.1) d_out).snd)
  have hcard : ∀ c : EdgeColor,
      T.outerColorCount c = (Finset.univ.filter (fun i ↦ col i = c)).card :=
    fun _ ↦ rfl
  rw [hcard, hcard, hcard]
  have hdisj_rg : Disjoint (Finset.univ.filter (fun i ↦ col i = .red))
      (Finset.univ.filter (fun i ↦ col i = .green)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
  have hdisj_rgb : Disjoint (Finset.univ.filter (fun i ↦ col i = .red) ∪
      Finset.univ.filter (fun i ↦ col i = .green))
      (Finset.univ.filter (fun i ↦ col i = .blue)) := by
    rw [Finset.disjoint_left]
    intro i h12 h3
    simp only [Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact absurd (h1.symm.trans h3.2) (by decide)
    · exact absurd (h2.symm.trans h3.2) (by decide)
  rw [← Finset.card_union_of_disjoint hdisj_rg, ← Finset.card_union_of_disjoint hdisj_rgb]
  have hunion : (Finset.univ.filter (fun i ↦ col i = .red) ∪
      Finset.univ.filter (fun i ↦ col i = .green)) ∪
      Finset.univ.filter (fun i ↦ col i = .blue) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases col i <;> simp
  rw [hunion, Finset.card_fin]

/-- **Outer-Facet RGB Parity (`RGB1-thm:evenoddRGB`(b))**: in a finite $n$-semi-MPG `(M, d_out)`,
for every `T : RGBTiling M d_out` and every `c : EdgeColor`, `Even (T.outerColorCount c) ↔ Even n`.
-/
theorem IsSemiMPG.even_outer_colorCount_iff [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (T : RGBTiling M d_out) (c : EdgeColor) :
    Even (T.outerColorCount c) ↔ Even n := by
  classical
  obtain ⟨φ, hφ⟩ := hM.exists_klein_coloring_of_rgbTiling T
  set m := Function.minimalPeriod M.facePerm d_out
  let col (i : Fin m) := T.color s(((M.facePerm ^ i.1) d_out).fst, ((M.facePerm ^ i.1) d_out).snd)
  have hface_zero : ∑ i : Fin m, (col i).toKlein = 0 := by
    have hdiff := faceSum_diff_eq_zero M φ d_out
    refine Eq.trans ?_ hdiff
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hφ ((M.facePerm ^ i.1) d_out).adj).symm
  have hproj : ∑ i : Fin m, c.grandProj (col i).toKlein = 0 := by
    rw [← map_sum, hface_zero, map_zero]
  have hterm : ∑ i : Fin m, c.grandProj (col i).toKlein =
      ∑ i : Fin m, (if col i ≠ c then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : col i = c
    · simp [h, (EdgeColor.grandProj_eq_zero_iff c c).mpr rfl]
    · have hnz : c.grandProj (col i).toKlein ≠ 0 :=
        fun h0 ↦ h ((EdgeColor.grandProj_eq_zero_iff c (col i)).mp h0)
      rcases zmod2_eq_zero_or_one (c.grandProj (col i).toKlein) with hz | hz
      · exact (hnz hz).elim
      · simp [h, hz]
  rw [hterm, Finset.sum_boole] at hproj
  have heven_ne : Even (Finset.univ.filter (fun i : Fin m ↦ col i ≠ c)).card :=
    (ZMod.natCast_eq_zero_iff_even).mp hproj
  have hcompl_card : (Finset.univ.filter (fun i : Fin m ↦ col i = c)).card +
      (Finset.univ.filter (fun i : Fin m ↦ col i ≠ c)).card = m := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m ↦ col i = c))
        (Finset.univ.filter (fun i : Fin m ↦ col i ≠ c)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Finset.univ.filter (fun i : Fin m ↦ col i = c) ∪
        Finset.univ.filter (fun i : Fin m ↦ col i ≠ c) = Finset.univ := by
      ext i; simp [em]
    rw [hunion, Finset.card_fin]
  have hm_n : m = n := hM.2.2.1
  change Even (Finset.univ.filter (fun i : Fin m ↦ col i = c)).card ↔ Even n
  rw [← hm_n]
  obtain ⟨k, hk⟩ := heven_ne
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r + k, by omega⟩
  · rintro ⟨r, hr⟩; exact ⟨r - k, by omega⟩

end TilingTheory

end Papers.arxiv_2309_09999
