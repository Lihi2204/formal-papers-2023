module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2311_09042.FactorVariants

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Rainbow-Component and Distance-$d$ Factor Gadget $G_H^c$

Formalizes the polynomial-time gadget construction $G_H^c$ from Section 3 of Čada, Furuya, Kimura,
Ozeki, Purcell, and Yashima (`arXiv:2311.09042`), reducing $1$-in-$3$-colourability of an
$(r + 1)$-regular $3$-uniform hypergraph $H$ to the existence of a rainbow component $r$-factor
(`rc-$r$-factor`) and, for every $d \ge 3$, to the existence of a distance-$d$-coloured $r$-factor
(`d$d$c-$r$-factor`).

## Main declarations

- `Papers.arxiv_2311_09042.incOrdOfDegree`: canonical computable bijection
  `Fin k ≃ H.incEdges x` on linearly ordered vertex types (via `Colex` order on finsets).
- `Papers.arxiv_2311_09042.pairColor`: canonical triangular-number bijection from unordered
  distinct pairs in `Fin (r + 1)` to `Fin ((r + 1).choose 2)`.
- `Papers.arxiv_2311_09042.GHVert`, `Papers.arxiv_2311_09042.ghGraph`,
  `Papers.arxiv_2311_09042.ghColoring`, `Papers.arxiv_2311_09042.ghFactor`: vertex type,
  underlying simple graph $G_H$, edge-colouring $c$ with $\binom{r + 1}{2}$ colours, and the
  canonical factor $F_\phi$ induced by a vertex assignment $\phi : V \to \mathrm{Bool}$.
- `Papers.arxiv_2311_09042.hasRainbowComponentFFactor_ghGraph_iff`: $G_H^c$ admits an
  `rc-$r$-factor` iff $H$ admits a $1$-in-$3$-colouring (Theorem 4 gadget equivalence).
- `Papers.arxiv_2311_09042.isDistanceColoredFFactor_ghGraph_iff_isRainbowComponentFFactor` and
  `Papers.arxiv_2311_09042.hasDistanceColoredFFactor_ghGraph_iff_hasOneInThreeColoring`: for
  $r \ge 2$ and $d \ge 3$, distance-$d$-coloured $r$-factors of $G_H^c$ coincide with
  `rc-$r$-factors` and exist iff $H$ admits a $1$-in-$3$-colouring.
- `Papers.arxiv_2311_09042.not_hasRainbowComponentFFactor_ghGraph_complete_three_fin_four` and
  `exists_hasRainbowComponentFFactor_ghGraph_witness`: negative Figure 3 witness on $K_4^{(3)}$
  and positive $3$-regular witness on $\mathrm{Fin}\;6$.

## Source correspondence

- Section 3, Theorem 4: construction of $G_H^c$, Figure 3,
  and the bidirectional reduction to $1$-in-$3$-colourability of $(r + 1)$-regular $3$-uniform
  hypergraphs.
- Section 3, remark following Problem `d$d$c-$r$-fac`: equivalence between distance-$d$-coloured
  $r$-factors and `rc-$r$-factors` of $G_H^c$ for $r \ge 2$ and $d \ge 3$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset

/-! ### Canonical Incident-Edge Ordering and Triangular Pair Colouring -/

section CanonicalHelpers

/-- Canonical computable bijection `Fin k ≃ H.incEdges x` for a `k`-regular `3`-uniform hypergraph
on a linearly ordered vertex type `V`, ordering incident hyperedges by `Colex`. -/
def incOrdOfDegree {V : Type*} [LinearOrder V] {k : ℕ}
    (H : TauCeti.UniformHypergraph 3 V) (hreg : ∀ x : V, H.degree x = k) (x : V) :
    Fin k ≃ H.incEdges x :=
  let S : Finset (Colex (Finset V)) := (H.incEdges x).map toColex.toEmbedding
  have hS : S.card = k := by
    rw [Finset.card_map, ← TauCeti.UniformHypergraph.degree_def, hreg x]
  (S.orderIsoOfFin hS).toEquiv.trans
    { toFun := fun s ↦ ⟨ofColex s.1, by
        obtain ⟨e, he, hEq⟩ := Finset.mem_map.mp s.2
        have hof : ofColex s.1 = e := by rw [← hEq]; exact ofColex_toColex e
        rwa [hof]⟩
      invFun := fun e ↦ ⟨toColex e.1, Finset.mem_map.mpr ⟨e.1, e.2, rfl⟩⟩
      left_inv := fun s ↦ Subtype.ext (toColex_ofColex s.1)
      right_inv := fun e ↦ Subtype.ext (ofColex_toColex e.1) }

private lemma choose_two_add_lt {r a b : ℕ} (hab : a < b) (hbr : b ≤ r) :
    b.choose 2 + a < (r + 1).choose 2 := by
  have hstep : b.choose 2 + b = (b + 1).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hmono := Nat.choose_le_choose 2 (Nat.add_le_add_right hbr 1)
  omega

/-- Canonical computable colouring of unordered distinct pairs `{i, j} ⊆ Fin (r + 1)` into
`Fin ((r + 1).choose 2)`, sending `{a, b}` (`a < b`) to `b.choose 2 + a`. -/
def pairColor {r : ℕ} (i j : Fin (r + 1)) (hij : i ≠ j) : Fin ((r + 1).choose 2) :=
  ⟨(max i.1 j.1).choose 2 + min i.1 j.1,
    choose_two_add_lt (by have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega) (by omega)⟩

lemma pairColor_val {r : ℕ} (i j : Fin (r + 1)) (hij : i ≠ j) :
    (pairColor i j hij).1 = (max i.1 j.1).choose 2 + min i.1 j.1 := by rfl

lemma pairColor_symm {r : ℕ} (i j : Fin (r + 1)) (hij : i ≠ j) :
    pairColor j i hij.symm = pairColor i j hij := by
  ext; simp [pairColor_val, Nat.max_comm, Nat.min_comm]

@[simp]
lemma pairColor_castSucc_last {r : ℕ} (a : Fin r) :
    (pairColor a.castSucc (Fin.last r) (Fin.castSucc_lt_last a).ne).1 = r.choose 2 + a.1 := by
  simp [pairColor_val, Nat.le_of_lt a.isLt]

/-- Unordered-pair injectivity of `pairColor`: equal colours force equal unordered pairs. -/
theorem pairColor_injective {r : ℕ} {i₁ j₁ i₂ j₂ : Fin (r + 1)}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (heq : pairColor i₁ j₁ h₁ = pairColor i₂ j₂ h₂) :
    s(i₁, j₁) = s(i₂, j₂) := by
  have hv : (max i₁.1 j₁.1).choose 2 + min i₁.1 j₁.1 =
      (max i₂.1 j₂.1).choose 2 + min i₂.1 j₂.1 := congrArg Fin.val heq
  have hlt₁ : min i₁.1 j₁.1 < max i₁.1 j₁.1 := by
    have : i₁.1 ≠ j₁.1 := fun h ↦ h₁ (Fin.ext h); omega
  have hlt₂ : min i₂.1 j₂.1 < max i₂.1 j₂.1 := by
    have : i₂.1 ≠ j₂.1 := fun h ↦ h₂ (Fin.ext h); omega
  have hmax : max i₁.1 j₁.1 = max i₂.1 j₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := choose_two_add_lt hlt₁ (show max i₁.1 j₁.1 ≤ max i₂.1 j₂.1 - 1 by omega)
      have h2 : max i₂.1 j₂.1 - 1 + 1 = max i₂.1 j₂.1 := by omega
      rw [h2] at h1; omega
    · have h1 := choose_two_add_lt hlt₂ (show max i₂.1 j₂.1 ≤ max i₁.1 j₁.1 - 1 by omega)
      have h2 : max i₁.1 j₁.1 - 1 + 1 = max i₁.1 j₁.1 := by omega
      rw [h2] at h1; omega
  have hmin : min i₁.1 j₁.1 = min i₂.1 j₂.1 := by rw [hmax] at hv; omega
  rw [Sym2.eq_iff]
  rcases le_total i₁.1 j₁.1 with h1le | h1le <;> rcases le_total i₂.1 j₂.1 with h2le | h2le
  · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma exists_pair_choose_two_add :
    ∀ n k : ℕ, k < n.choose 2 → ∃ a b : ℕ, a < b ∧ b < n ∧ b.choose 2 + a = k
  | 0, _, hk => by simp at hk
  | n + 1, k, hk => by
    have hstep : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    by_cases hkn : k < n.choose 2
    · obtain ⟨a, b, hab, hbn, rfl⟩ := exists_pair_choose_two_add n k hkn
      exact ⟨a, b, hab, Nat.lt_succ_of_lt hbn, rfl⟩
    · exact ⟨k - n.choose 2, n, by omega, Nat.lt_succ_self n, by omega⟩

/-- Every colour in `Fin ((r + 1).choose 2)` is either an internal `Q`-clique colour or a
cross-edge colour `{a, r}`. -/
lemma pairColor_dichotomy {r : ℕ} (c : Fin ((r + 1).choose 2)) :
    (∃ a b : Fin r, ∃ hab : a ≠ b,
        pairColor a.castSucc b.castSucc (by simpa using hab) = c) ∨
      (∃ a : Fin r, pairColor a.castSucc (Fin.last r) (Fin.castSucc_lt_last a).ne = c) := by
  by_cases hc : c.1 < r.choose 2
  · left
    obtain ⟨a, b, hab, hbr, hEq⟩ := exists_pair_choose_two_add r c.1 hc
    refine ⟨⟨a, hab.trans hbr⟩, ⟨b, hbr⟩, fun h ↦ by cases h; omega, ?_⟩
    ext; simp [pairColor_val, Nat.max_eq_right hab.le, Nat.min_eq_left hab.le, hEq]
  · right
    have hstep : (r + 1).choose 2 = r.choose 2 + r := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hc' : c.1 < r.choose 2 + r := hstep ▸ c.isLt
    refine ⟨⟨c.1 - r.choose 2, by omega⟩, ?_⟩
    ext
    have hval := pairColor_castSucc_last (⟨c.1 - r.choose 2, by omega⟩ : Fin r)
    dsimp only at hval; omega

end CanonicalHelpers

/-! ### Construction of the Gadget Graph $G_H^c$ -/

section GadgetDef

variable {V : Type*}

/-- Vertex type of $G_H^c$: central clique vertices `central x i` ($x_i$), outer clique vertices
`cliqueQ x i a` (in $Q_i^x$), and hyperedge vertices `edgeVert e` ($v_e$). -/
inductive GHVert (V : Type*) (r : ℕ) (H : TauCeti.UniformHypergraph 3 V) where
  | central (x : V) (i : Fin (r + 1))
  | cliqueQ (x : V) (i : Fin (r + 1)) (a : Fin r)
  | edgeVert (e : H.edges)

/-- Explicit equivalence between `GHVert V r H` and a sum of finite products. -/
def ghVertEquivSum (V : Type*) (r : ℕ) (H : TauCeti.UniformHypergraph 3 V) :
    GHVert V r H ≃ (V × Fin (r + 1)) ⊕ (V × Fin (r + 1) × Fin r) ⊕ H.edges where
  toFun
    | .central x i => .inl (x, i)
    | .cliqueQ x i a => .inr (.inl (x, i, a))
    | .edgeVert e => .inr (.inr e)
  invFun
    | .inl (x, i) => .central x i
    | .inr (.inl (x, i, a)) => .cliqueQ x i a
    | .inr (.inr e) => .edgeVert e
  left_inv | .central _ _ => rfl | .cliqueQ _ _ _ => rfl | .edgeVert _ => rfl
  right_inv | .inl (_, _) => rfl | .inr (.inl (_, _, _)) => rfl | .inr (.inr _) => rfl

instance instDecidableEqGHVert [DecidableEq V] {r : ℕ} {H : TauCeti.UniformHypergraph 3 V} :
    DecidableEq (GHVert V r H) := (ghVertEquivSum V r H).decidableEq

instance instFintypeGHVert [Fintype V] {r : ℕ}
    {H : TauCeti.UniformHypergraph 3 V} : Fintype (GHVert V r H) :=
  Fintype.ofEquiv _ (ghVertEquivSum V r H).symm

/-- Exact vertex count of $G_H^c$: `|V(G_H^c)| = |V| * (r + 1) * (r + 1) + |E(H)|`. -/
theorem card_ghVert [Fintype V] (r : ℕ) (H : TauCeti.UniformHypergraph 3 V) :
    Fintype.card (GHVert V r H) = Fintype.card V * (r + 1) * (r + 1) + #H.edges := by
  rw [Fintype.card_congr (ghVertEquivSum V r H)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]; ring

private def ghAdj [DecidableEq V] (r : ℕ) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) : GHVert V r H → GHVert V r H → Prop
  | .central x i, .central y j => x = y ∧ i ≠ j
  | .cliqueQ x i a, .cliqueQ y j b => x = y ∧ i = j ∧ a ≠ b
  | .central x i, .cliqueQ y j _ | .cliqueQ x i _, .central y j => x = y ∧ i = j
  | .edgeVert e, .cliqueQ x i _ | .cliqueQ x i _, .edgeVert e => (incOrd x i).1 = e.1
  | _, _ => False

/-- The gadget graph $G_H$ (`main.tex:795-809`). -/
def ghGraph [DecidableEq V] (r : ℕ) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) : SimpleGraph (GHVert V r H) where
  Adj := ghAdj r H incOrd
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [ghAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact h
    · exact h
  loopless.irrefl u h := by cases u <;> simp [ghAdj] at h

section AdjColorSimp

variable [DecidableEq V] {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
  {incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x}

@[simp] lemma ghGraph_adj_central_central (x y : V) (i j : Fin (r + 1)) :
    (ghGraph r H incOrd).Adj (.central x i) (.central y j) ↔ x = y ∧ i ≠ j := by rfl
@[simp] lemma ghGraph_adj_cliqueQ_cliqueQ (x y : V) (i j : Fin (r + 1)) (a b : Fin r) :
    (ghGraph r H incOrd).Adj (.cliqueQ x i a) (.cliqueQ y j b) ↔ x = y ∧ i = j ∧ a ≠ b := by rfl
@[simp] lemma ghGraph_adj_central_cliqueQ (x y : V) (i j : Fin (r + 1)) (a : Fin r) :
    (ghGraph r H incOrd).Adj (.central x i) (.cliqueQ y j a) ↔ x = y ∧ i = j := by rfl
@[simp] lemma ghGraph_adj_cliqueQ_central (x y : V) (i j : Fin (r + 1)) (a : Fin r) :
    (ghGraph r H incOrd).Adj (.cliqueQ x i a) (.central y j) ↔ x = y ∧ i = j := by rfl
@[simp] lemma ghGraph_adj_edgeVert_cliqueQ (e : H.edges) (x : V) (i : Fin (r + 1)) (a : Fin r) :
    (ghGraph r H incOrd).Adj (.edgeVert e) (.cliqueQ x i a) ↔ (incOrd x i).1 = e.1 := by rfl
@[simp] lemma ghGraph_adj_cliqueQ_edgeVert (x : V) (i : Fin (r + 1)) (a : Fin r) (e : H.edges) :
    (ghGraph r H incOrd).Adj (.cliqueQ x i a) (.edgeVert e) ↔ (incOrd x i).1 = e.1 := by rfl
@[simp] lemma ghGraph_not_adj_central_edgeVert (x : V) (i : Fin (r + 1)) (e : H.edges) :
    ¬ (ghGraph r H incOrd).Adj (.central x i) (.edgeVert e) := by intro h; exact h
@[simp] lemma ghGraph_not_adj_edgeVert_central (e : H.edges) (x : V) (i : Fin (r + 1)) :
    ¬ (ghGraph r H incOrd).Adj (.edgeVert e) (.central x i) := by intro h; exact h
@[simp] lemma ghGraph_not_adj_edgeVert_edgeVert (e₁ e₂ : H.edges) :
    ¬ (ghGraph r H incOrd).Adj (.edgeVert e₁) (.edgeVert e₂) := by intro h; exact h

instance instDecidableRelGhGraphAdj : DecidableRel (ghGraph r H incOrd).Adj := fun u v ↦ by
  cases u <;> cases v
  · exact decidable_of_iff _ (ghGraph_adj_central_central (incOrd := incOrd) _ _ _ _).symm
  · exact decidable_of_iff _ (ghGraph_adj_central_cliqueQ (incOrd := incOrd) _ _ _ _ _).symm
  · exact isFalse (ghGraph_not_adj_central_edgeVert (incOrd := incOrd) _ _ _)
  · exact decidable_of_iff _ (ghGraph_adj_cliqueQ_central (incOrd := incOrd) _ _ _ _ _).symm
  · exact decidable_of_iff _ (ghGraph_adj_cliqueQ_cliqueQ (incOrd := incOrd) _ _ _ _ _ _).symm
  · exact decidable_of_iff _ (ghGraph_adj_cliqueQ_edgeVert (incOrd := incOrd) _ _ _ _).symm
  · exact isFalse (ghGraph_not_adj_edgeVert_central (incOrd := incOrd) _ _ _)
  · exact decidable_of_iff _ (ghGraph_adj_edgeVert_cliqueQ (incOrd := incOrd) _ _ _ _).symm
  · exact isFalse (ghGraph_not_adj_edgeVert_edgeVert (incOrd := incOrd) _ _)

end AdjColorSimp

private lemma choose_succ_two_pos {r : ℕ} (hr : 2 ≤ r) : 0 < (r + 1).choose 2 :=
  Nat.choose_pos (by omega)

private def ghColorRaw (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V) :
    GHVert V r H → GHVert V r H → Fin ((r + 1).choose 2)
  | .central _ i, .central _ j =>
    if h : i ≠ j then pairColor i j h else ⟨0, choose_succ_two_pos hr⟩
  | .cliqueQ _ _ a, .cliqueQ _ _ b =>
    if h : a ≠ b then pairColor a.castSucc b.castSucc (by simpa using h)
    else ⟨0, choose_succ_two_pos hr⟩
  | .central _ _, .cliqueQ _ _ a | .cliqueQ _ _ a, .central _ _
  | .edgeVert _, .cliqueQ _ _ a | .cliqueQ _ _ a, .edgeVert _ =>
    pairColor a.castSucc (Fin.last r) (Fin.castSucc_lt_last a).ne
  | _, _ => ⟨0, choose_succ_two_pos hr⟩

private lemma ghColorRaw_symm (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (u v : GHVert V r H) : ghColorRaw r hr H u v = ghColorRaw r hr H v u := by
  cases u <;> cases v <;> simp only [ghColorRaw]
  · rename_i x i y j
    by_cases h : i ≠ j
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm),
        pairColor_symm]
    · rw [dite_eq_right_of_eq_false (eq_false h),
        dite_eq_right_of_eq_false (eq_false fun hj ↦ h hj.symm)]
  · rename_i x i a y j b
    by_cases h : a ≠ b
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm),
        pairColor_symm]
    · rw [dite_eq_right_of_eq_false (eq_false h),
        dite_eq_right_of_eq_false (eq_false fun hb ↦ h hb.symm)]

/-- The $\binom{r + 1}{2}$-edge-colouring $c$ of $G_H$ (`main.tex:811-825`). -/
def ghColoring [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) :
    (ghGraph r H incOrd).EdgeLabeling (Fin ((r + 1).choose 2)) :=
  fun e ↦ Sym2.lift ⟨ghColorRaw r hr H, ghColorRaw_symm r hr H⟩ e.1

section ColorSimp

variable [DecidableEq V] {r : ℕ} (hr : 2 ≤ r) {H : TauCeti.UniformHypergraph 3 V}
  {incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x}

@[simp] lemma ghColoring_central_central (x : V) {i j : Fin (r + 1)} (hij : i ≠ j)
    (h : s(GHVert.central x i, GHVert.central x j) ∈ (ghGraph r H incOrd).edgeSet) :
    ghColoring r hr H incOrd ⟨s(.central x i, .central x j), h⟩ = pairColor i j hij := by
  change ghColorRaw r hr H (.central x i) (.central x j) = _; simp [ghColorRaw, hij]

@[simp] lemma ghColoring_cliqueQ_cliqueQ (x : V) (i : Fin (r + 1)) {a b : Fin r} (hab : a ≠ b)
    (h : s(GHVert.cliqueQ x i a, GHVert.cliqueQ x i b) ∈ (ghGraph r H incOrd).edgeSet) :
    ghColoring r hr H incOrd ⟨s(.cliqueQ x i a, .cliqueQ x i b), h⟩ =
      pairColor a.castSucc b.castSucc (by simpa using hab) := by
  change ghColorRaw r hr H (.cliqueQ x i a) (.cliqueQ x i b) = _; simp [ghColorRaw, hab]

@[simp] lemma ghColoring_central_cliqueQ (x : V) (i : Fin (r + 1)) (a : Fin r)
    (h : s(GHVert.central x i, GHVert.cliqueQ x i a) ∈ (ghGraph r H incOrd).edgeSet) :
    ghColoring r hr H incOrd ⟨s(.central x i, .cliqueQ x i a), h⟩ =
      pairColor a.castSucc (Fin.last r) (Fin.castSucc_lt_last a).ne := by rfl

@[simp] lemma ghColoring_edgeVert_cliqueQ {e : H.edges} {x : V} {i : Fin (r + 1)} (a : Fin r)
    (h : s(GHVert.edgeVert e, GHVert.cliqueQ x i a) ∈ (ghGraph r H incOrd).edgeSet) :
    ghColoring r hr H incOrd ⟨s(.edgeVert e, .cliqueQ x i a), h⟩ =
      pairColor a.castSucc (Fin.last r) (Fin.castSucc_lt_last a).ne := by rfl

end ColorSimp

private def incEdgeVert [DecidableEq V] {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) (x : V) (i : Fin (r + 1)) : GHVert V r H :=
  .edgeVert ⟨(incOrd x i).1, (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (incOrd x i).2).1⟩

private def ghFactorAdj [DecidableEq V] (r : ℕ) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) (φ : V → Bool) :
    GHVert V r H → GHVert V r H → Prop
  | .central x i, .central y j => x = y ∧ i ≠ j ∧ φ x = true
  | .cliqueQ x i a, .cliqueQ y j b => x = y ∧ i = j ∧ a ≠ b
  | .central x i, .cliqueQ y j _ | .cliqueQ x i _, .central y j => x = y ∧ i = j ∧ φ x = false
  | .edgeVert e, .cliqueQ x i _ | .cliqueQ x i _, .edgeVert e => (incOrd x i).1 = e.1 ∧ φ x = true
  | _, _ => False

/-- The canonical spanning subgraph $F_\phi$ of $G_H$ (`main.tex:849-856`). -/
def ghFactor [DecidableEq V] (r : ℕ) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) (φ : V → Bool) :
    SimpleGraph (GHVert V r H) where
  Adj := ghFactorAdj r H incOrd φ
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [ghFactorAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.1.symm, h.1 ▸ h.2.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.1 ▸ h.2.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.1 ▸ h.2.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact h
    · exact h
  loopless.irrefl u h := by cases u <;> simp [ghFactorAdj] at h

lemma ghFactor_le_ghGraph [DecidableEq V] (r : ℕ) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) (φ : V → Bool) :
    ghFactor r H incOrd φ ≤ ghGraph r H incOrd := by
  intro u v h
  cases u <;> cases v <;> simp only [ghFactor, ghFactorAdj, ghGraph, ghAdj] at h ⊢
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.1, h.2.1⟩
  · exact h
  · exact h.1
  · exact h.1

end GadgetDef

/-! ### Forward Direction: $1$-in-$3$-Colouring Gives an `rc-$r$-Factor` -/

section ForwardDirection

variable {V : Type*} [DecidableEq V]

private noncomputable def ghBlockId {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) : GHVert V r H → V ⊕ (V × Fin (r + 1))
  | .central x i => if φ x then .inl x else .inr (x, i)
  | .cliqueQ x i _ => .inr (x, i)
  | .edgeVert e =>
    let x := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose
    have hx := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose_spec.1
    .inr (x, (incOrd x).symm ⟨e.1, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨e.2, hx.1⟩⟩)

private def ghLocalIdx {r : ℕ} {H : TauCeti.UniformHypergraph 3 V} (φ : V → Bool) :
    GHVert V r H → Fin (r + 1)
  | .central x i => if φ x then i else Fin.last r
  | .cliqueQ _ _ a => a.castSucc
  | .edgeVert _ => Fin.last r

private def ghBlockVert {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) (φ : V → Bool) :
    (V ⊕ (V × Fin (r + 1))) → Fin (r + 1) → GHVert V r H
  | .inl x, i => .central x i
  | .inr (x, i), k =>
    if hk : k.1 < r then .cliqueQ x i ⟨k.1, hk⟩
    else if φ x then incEdgeVert incOrd x i else .central x i

private lemma ghBlockId_edgeVert_eq {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) {e : H.edges} {x : V} {i : Fin (r + 1)}
    (he : (incOrd x i).1 = e.1) (hx : φ x = true) :
    ghBlockId incOrd hφ (.edgeVert e) = .inr (x, i) := by
  dsimp only [ghBlockId]
  have huniq := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose_spec.2
  have hmem : x ∈ e.1 := he ▸ (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (incOrd x i).2).2
  have hxeq := (huniq x ⟨hmem, hx⟩).symm
  congr 1; refine Prod.ext hxeq ?_
  subst hxeq; apply (incOrd _).injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext he.symm

private lemma ghBlockVert_left_inv {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) (u : GHVert V r H) :
    ghBlockVert incOrd φ (ghBlockId incOrd hφ u) (ghLocalIdx φ u) = u := by
  cases u with
  | central x i => cases hx : φ x <;> simp [ghBlockId, ghLocalIdx, ghBlockVert, hx]
  | cliqueQ x i a => simp [ghBlockId, ghLocalIdx, ghBlockVert, a.isLt]
  | edgeVert e =>
    have hspec := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose_spec.1
    simp only [ghBlockId, ghLocalIdx, ghBlockVert, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      hspec.2, ↓reduceIte, incEdgeVert, GHVert.edgeVert.injEq]
    apply Subtype.ext
    change ((incOrd _) ((incOrd _).symm _)).1 = e.1
    rw [Equiv.apply_symm_apply]

private lemma ghBlockId_eq_inl_imp {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) {u : GHVert V r H} {x : V}
    (hu : ghBlockId incOrd hφ u = .inl x) : φ x = true := by
  cases u with
  | central y j =>
    cases hy : φ y <;> simp only [ghBlockId, hy, Bool.false_eq_true, ↓reduceIte,
      Sum.inl.injEq, reduceCtorEq] at hu
    rwa [← hu]
  | cliqueQ _ _ _ => cases hu
  | edgeVert _ => cases hu

private lemma ghBlockId_ghBlockVert {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) (u : GHVert V r H) (k : Fin (r + 1)) :
    ghBlockId incOrd hφ (ghBlockVert incOrd φ (ghBlockId incOrd hφ u) k) = ghBlockId incOrd hφ u ∧
      ghLocalIdx φ (ghBlockVert incOrd φ (ghBlockId incOrd hφ u) k) = k := by
  cases hb : ghBlockId incOrd hφ u with
  | inl x =>
    have hx := ghBlockId_eq_inl_imp incOrd hφ hb
    simp [ghBlockVert, ghBlockId, ghLocalIdx, hx]
  | inr p =>
    rcases p with ⟨x, i⟩
    by_cases hk : k.1 < r
    · simp [ghBlockVert, hk, ghBlockId, ghLocalIdx]
    · have hklast : k = Fin.last r := Fin.ext (by simp [Fin.val_last]; omega)
      subst hklast
      cases hx : φ x
      · simp [ghBlockVert, ghBlockId, ghLocalIdx, hx]
      · simp only [ghBlockVert, Fin.val_last, lt_self_iff_false, ↓reduceDIte, hx, ↓reduceIte,
          incEdgeVert, ghLocalIdx, and_true]
        exact ghBlockId_edgeVert_eq incOrd hφ rfl hx

private lemma ghFactor_adj_iff_block {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    {incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x} {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) (u v : GHVert V r H) :
    (ghFactor r H incOrd φ).Adj u v ↔
      ghBlockId incOrd hφ u = ghBlockId incOrd hφ v ∧ ghLocalIdx φ u ≠ ghLocalIdx φ v := by
  constructor
  · intro h
    have hb : ghBlockId incOrd hφ u = ghBlockId incOrd hφ v := by
      cases u <;> cases v <;> simp only [ghFactor, ghFactorAdj] at h
      · rcases h with ⟨rfl, _, ht⟩; simp [ghBlockId, ht]
      · rcases h with ⟨rfl, rfl, hf⟩; simp [ghBlockId, hf]
      · rcases h with ⟨rfl, rfl, hf⟩; simp [ghBlockId, hf]
      · rcases h with ⟨rfl, rfl, _⟩; rfl
      · exact (ghBlockId_edgeVert_eq incOrd hφ h.1 h.2).symm
      · exact ghBlockId_edgeVert_eq incOrd hφ h.1 h.2
    refine ⟨hb, fun hi ↦ (ghFactor r H incOrd φ).loopless.irrefl u ?_⟩
    have huv : u = v := by
      rw [← ghBlockVert_left_inv incOrd hφ u, ← ghBlockVert_left_inv incOrd hφ v, hb, hi]
    rwa [← huv] at h
  · rintro ⟨hb, hne⟩
    have hu := (ghBlockVert_left_inv incOrd hφ u).symm
    have hv := (ghBlockVert_left_inv incOrd hφ v).symm
    rw [hu, hv, ← hb]
    cases hbu : ghBlockId incOrd hφ u with
    | inl x => exact ⟨rfl, hne, ghBlockId_eq_inl_imp incOrd hφ hbu⟩
    | inr p =>
      rcases p with ⟨x, i⟩
      by_cases hk1 : (ghLocalIdx φ u).1 < r <;> by_cases hk2 : (ghLocalIdx φ v).1 < r
      · simp only [ghBlockVert, hk1, hk2, ↓reduceDIte, ghFactor, ghFactorAdj, true_and]
        exact fun h ↦ hne (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
      · cases hx : φ x <;> simp [ghBlockVert, hk1, hk2, hx, incEdgeVert, ghFactor, ghFactorAdj]
      · cases hx : φ x <;> simp [ghBlockVert, hk1, hk2, hx, incEdgeVert, ghFactor, ghFactorAdj]
      · exact absurd (Fin.ext (by omega)) hne

private lemma ghBlockId_eq_of_reachable {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    {incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x} {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) {u v : GHVert V r H}
    (h : (ghFactor r H incOrd φ).Reachable u v) :
    ghBlockId incOrd hφ u = ghBlockId incOrd hφ v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact ((ghFactor_adj_iff_block hφ _ _).mp hadj).1.trans ih

private lemma ghColoring_eq_pairColor_localIdx {r : ℕ} (hr : 2 ≤ r)
    {H : TauCeti.UniformHypergraph 3 V} {incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x}
    {φ : V → Bool} {u v : GHVert V r H} (h : (ghFactor r H incOrd φ).Adj u v) :
    ∃ hne : ghLocalIdx φ u ≠ ghLocalIdx φ v,
      ghColoring r hr H incOrd ⟨s(u, v), ghFactor_le_ghGraph r H incOrd φ h⟩ =
        pairColor (ghLocalIdx φ u) (ghLocalIdx φ v) hne := by
  cases u <;> cases v <;> simp only [ghFactor, ghFactorAdj] at h
  · rcases h with ⟨rfl, hij, ht⟩
    exact ⟨by simpa [ghLocalIdx, ht] using hij,
      by simp [ghLocalIdx, ht, ghColoring, ghColorRaw, hij]⟩
  · rcases h with ⟨rfl, rfl, hf⟩
    exact ⟨by simp [ghLocalIdx, hf, (Fin.castSucc_lt_last _).ne'],
      by simp [ghLocalIdx, hf, ghColoring, ghColorRaw, pairColor_symm]⟩
  · rcases h with ⟨rfl, rfl, hf⟩
    exact ⟨by simp [ghLocalIdx, hf, (Fin.castSucc_lt_last _).ne],
      by simp [ghLocalIdx, hf, ghColoring, ghColorRaw]⟩
  · rcases h with ⟨rfl, rfl, hab⟩
    exact ⟨by simpa [ghLocalIdx] using hab, by simp [ghLocalIdx, ghColoring, ghColorRaw, hab]⟩
  · exact ⟨by simp [ghLocalIdx, (Fin.castSucc_lt_last _).ne],
      by simp [ghLocalIdx, ghColoring, ghColorRaw]⟩
  · exact ⟨by simp [ghLocalIdx, (Fin.castSucc_lt_last _).ne'],
      by simp [ghLocalIdx, ghColoring, ghColorRaw, pairColor_symm]⟩

/-- If `φ` is a `1`-in-`3`-colouring of `H`, then `ghFactor r H incOrd φ` is an `rc-r-factor` of
`(ghGraph r H incOrd, ghColoring r hr H incOrd)` (`main.tex:849-865`). -/
theorem isRainbowComponentFFactor_ghFactor {r : ℕ} (hr : 2 ≤ r)
    (H : TauCeti.UniformHypergraph 3 V) (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x)
    {φ : V → Bool} (hφ : IsOneInThreeColoring H φ) :
    IsRainbowComponentFFactor (ghGraph r H incOrd) (ghColoring r hr H incOrd)
      (fun _ ↦ r) (ghFactor r H incOrd φ) := by
  rw [isRainbowComponentFFactor_def]
  have hFF : IsFFactor (ghGraph r H incOrd) (fun _ ↦ r) (ghFactor r H incOrd φ) := by
    rw [isFFactor_iff]
    refine ⟨ghFactor_le_ghGraph r H incOrd φ, fun u ↦ ?_⟩
    let f : Fin (r + 1) → GHVert V r H := ghBlockVert incOrd φ (ghBlockId incOrd hφ u)
    have hset : (ghFactor r H incOrd φ).neighborSet u =
        (((Finset.univ.erase (ghLocalIdx φ u)).image f : Finset _) : Set _) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, ghFactor_adj_iff_block hφ, Finset.mem_coe,
        Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, f]
      refine ⟨fun ⟨hb, hne⟩ ↦ ⟨ghLocalIdx φ w, hne.symm, hb ▸ ghBlockVert_left_inv incOrd hφ w⟩, ?_⟩
      rintro ⟨k, hkne, rfl⟩
      have hk := ghBlockId_ghBlockVert incOrd hφ u k
      exact ⟨hk.1.symm, by rw [hk.2]; exact hkne.symm⟩
    have hfinj : Function.Injective f := fun k₁ k₂ h ↦ by
      have h1 := (ghBlockId_ghBlockVert incOrd hφ u k₁).2
      have h2 := (ghBlockId_ghBlockVert incOrd hφ u k₂).2
      change ghLocalIdx φ (f k₁) = k₁ at h1
      change ghLocalIdx φ (f k₂) = k₂ at h2
      rw [← h1, ← h2, h]
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hfinj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  refine ⟨hFF, isRainbowComponentEdgeColoring_iff_reachable.mpr ?_⟩
  intro e₁ e₂ ⟨w₁, hw₁, w₂, hw₂, hreach⟩ hceq
  rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction s₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hadj₁ : (ghFactor r H incOrd φ).Adj u₁ v₁ := (ghFactor r H incOrd φ).mem_edgeSet.mp hs₁
      have hadj₂ : (ghFactor r H incOrd φ).Adj u₂ v₂ := (ghFactor r H incOrd φ).mem_edgeSet.mp hs₂
      have hb_u₁ : ghBlockId incOrd hφ u₁ = ghBlockId incOrd hφ w₁ := by
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
        · rfl
        · exact ((ghFactor_adj_iff_block hφ _ _).mp hadj₁).1
      have hb_u₂ : ghBlockId incOrd hφ u₂ = ghBlockId incOrd hφ w₂ := by
        rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
        · rfl
        · exact ((ghFactor_adj_iff_block hφ _ _).mp hadj₂).1
      have hb12 := hb_u₁.trans ((ghBlockId_eq_of_reachable hφ hreach).trans hb_u₂.symm)
      have hb_v₁ := ((ghFactor_adj_iff_block hφ _ _).mp hadj₁).1.symm
      have hb_v₂ := ((ghFactor_adj_iff_block hφ _ _).mp hadj₂).1.symm
      obtain ⟨hne₁, hc₁⟩ := ghColoring_eq_pairColor_localIdx hr hadj₁
      obtain ⟨hne₂, hc₂⟩ := ghColoring_eq_pairColor_localIdx hr hadj₂
      have hpair := pairColor_injective hne₁ hne₂ (hc₁.symm.trans (hceq.trans hc₂))
      have hinj : ∀ {a b : GHVert V r H}, ghBlockId incOrd hφ a = ghBlockId incOrd hφ b →
          ghLocalIdx φ a = ghLocalIdx φ b → a = b := by
        intro a b hb hi
        rw [← ghBlockVert_left_inv incOrd hφ a, ← ghBlockVert_left_inv incOrd hφ b, hb, hi]
      apply Subtype.ext
      rcases Sym2.eq_iff.mp hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hinj hb12 hu, hinj (hb_v₁.trans (hb12.trans hb_v₂.symm)) hv⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hinj (hb12.trans hb_v₂.symm) hu, hinj (hb_v₁.trans hb12) hv⟩)

end ForwardDirection

/-! ### Backward Direction and Distance-$d$ Equivalence ($d \ge 3$) -/

section BackwardDirection

variable {V : Type*} [DecidableEq V]

private lemma lineGraph_edist_le_one_of_mem {α : Type*} {F : SimpleGraph α}
    {e₁ e₂ : F.edgeSet} {v : α} (h₁ : v ∈ e₁.1) (h₂ : v ∈ e₂.1) :
    F.lineGraph.edist e₁ e₂ ≤ 1 := by
  by_cases h : e₁ = e₂
  · subst h; simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
      (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h, v, h₁, h₂⟩)).le

private lemma lineGraph_edist_le_three_of_chain {α : Type*} {F : SimpleGraph α}
    {e₁ e₃ e₄ e₂ : F.edgeSet} {v₁ v₂ v₃ : α}
    (h1 : v₁ ∈ e₁.1) (h1' : v₁ ∈ e₃.1) (h2 : v₂ ∈ e₃.1) (h2' : v₂ ∈ e₄.1)
    (h3 : v₃ ∈ e₄.1) (h3' : v₃ ∈ e₂.1) : F.lineGraph.edist e₁ e₂ ≤ 3 :=
  calc F.lineGraph.edist e₁ e₂
      ≤ F.lineGraph.edist e₁ e₃ + F.lineGraph.edist e₃ e₂ := F.lineGraph.edist_triangle
    _ ≤ F.lineGraph.edist e₁ e₃ + (F.lineGraph.edist e₃ e₄ + F.lineGraph.edist e₄ e₂) :=
        add_le_add_right F.lineGraph.edist_triangle _
    _ ≤ 1 + (1 + 1) := add_le_add (lineGraph_edist_le_one_of_mem h1 h1')
        (add_le_add (lineGraph_edist_le_one_of_mem h2 h2') (lineGraph_edist_le_one_of_mem h3 h3'))
    _ = 3 := by decide

private lemma ne_color_of_edist_le_three {α κ : Type*} {G F : SimpleGraph α}
    {c : G.EdgeLabeling κ} {hFG : F ≤ G}
    (hd : IsDistanceEdgeColoring F 3 (restrictEdgeLabeling hFG c))
    {e₁ e₂ : F.edgeSet} (hne : e₁ ≠ e₂) (hdist : F.lineGraph.edist e₁ e₂ ≤ 3) :
    c ⟨e₁.1, SimpleGraph.edgeSet_mono hFG e₁.2⟩ ≠
      c ⟨e₂.1, SimpleGraph.edgeSet_mono hFG e₂.2⟩ := by
  rw [isDistanceEdgeColoring_def] at hd
  exact hd (SimpleGraph.graphPower_adj.mpr ⟨hne, hdist⟩)

private lemma eq_of_neighborSet_subset_finset {α : Type*} {F : SimpleGraph α} {v : α} {r : ℕ}
    {S : Finset α} (hsub : F.neighborSet v ⊆ (S : Set α)) (hcard : S.card ≤ r)
    (hdeg : (F.neighborSet v).ncard = r) : F.neighborSet v = (S : Set α) :=
  Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, hdeg]; exact hcard)
    (Finset.finite_toSet S)

private lemma edgeVert_eq_incEdgeVert {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    {incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x} {x : V} {i : Fin (r + 1)} {e : H.edges}
    (h : (incOrd x i).1 = e.1) : GHVert.edgeVert e = incEdgeVert incOrd x i :=
  congrArg GHVert.edgeVert (Subtype.ext h.symm)

/-- Every distance-`3`-coloured `r`-factor of $G_H^c$ (`2 ≤ r`) equals `ghFactor r H incOrd φ` for
some `1`-in-`3`-colouring `φ` of `H`. -/
theorem exists_isOneInThreeColoring_and_eq_ghFactor_of_isDistanceColoredFFactor {r : ℕ}
    (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) {F : SimpleGraph (GHVert V r H)}
    (hF : IsDistanceColoredFFactor (ghGraph r H incOrd) 3 (ghColoring r hr H incOrd)
      (fun _ ↦ r) F) :
    ∃ φ : V → Bool, IsOneInThreeColoring H φ ∧ F = ghFactor r H incOrd φ := by
  rw [isDistanceColoredFFactor_def] at hF
  rcases hF with ⟨hFF, hd3⟩; rcases isFFactor_iff.mp hFF with ⟨hFG, hdeg⟩
  have hQ_step : ∀ (x : V) (i : Fin (r + 1)) (a : Fin r),
      (∀ b : Fin r, a ≠ b → F.Adj (.cliqueQ x i a) (.cliqueQ x i b)) ∧
        (F.Adj (.cliqueQ x i a) (.central x i) ↔
          ¬ F.Adj (.cliqueQ x i a) (incEdgeVert incOrd x i)) := by
    intro x i a
    have hnot_both : ¬ (F.Adj (.cliqueQ x i a) (.central x i) ∧
        F.Adj (.cliqueQ x i a) (incEdgeVert incOrd x i)) := by
      rintro ⟨h1, h2⟩
      let e₁ : F.edgeSet := ⟨s(.cliqueQ x i a, .central x i), F.mem_edgeSet.mpr h1⟩
      let e₂ : F.edgeSet := ⟨s(.cliqueQ x i a, incEdgeVert incOrd x i), F.mem_edgeSet.mpr h2⟩
      have hne : e₁ ≠ e₂ := fun h ↦ by
        have hv := congrArg Subtype.val h
        simp only [e₁, e₂, Sym2.eq_iff, incEdgeVert, reduceCtorEq, and_false, or_false] at hv
      exact ne_color_of_edist_le_three hd3 hne
        ((lineGraph_edist_le_one_of_mem (v := .cliqueQ x i a)
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).trans (by decide)) rfl
    let Qs : Finset (GHVert V r H) := (Finset.univ.erase a).image (fun b ↦ GHVert.cliqueQ x i b)
    have hQcard : Qs.card = r - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hsub_all : ∀ w ∈ F.neighborSet (.cliqueQ x i a),
        w = .central x i ∨ w = incEdgeVert incOrd x i ∨ w ∈ Qs := by
      intro w hw; have hg := hFG hw
      cases w with
      | central y j =>
        rw [ghGraph_adj_cliqueQ_central] at hg; rcases hg with ⟨rfl, rfl⟩; exact Or.inl rfl
      | cliqueQ y j b =>
        rw [ghGraph_adj_cliqueQ_cliqueQ] at hg; rcases hg with ⟨rfl, rfl, hab⟩
        exact Or.inr (Or.inr (Finset.mem_image.mpr
          ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, rfl⟩))
      | edgeVert e =>
        rw [ghGraph_adj_cliqueQ_edgeVert] at hg; exact Or.inr (Or.inl (edgeVert_eq_incEdgeVert hg))
    by_cases hcen : F.Adj (.cliqueQ x i a) (.central x i)
    · have hnot_e : ¬ F.Adj (.cliqueQ x i a) (incEdgeVert incOrd x i) := fun h ↦ hnot_both ⟨hcen, h⟩
      have heq := eq_of_neighborSet_subset_finset (S := insert (.central x i) Qs)
        (fun w hw ↦ by
          rcases hsub_all w hw with rfl | rfl | hq
          · simp
          · exact absurd hw hnot_e
          · simp [hq])
        (by rw [Finset.card_insert_of_notMem (by simp [Qs]), hQcard]; omega) (hdeg _)
      exact ⟨fun b hab ↦ by
        change GHVert.cliqueQ x i b ∈ F.neighborSet _; rw [heq]; simp [Qs, hab.symm],
        ⟨fun _ ↦ hnot_e, fun _ ↦ hcen⟩⟩
    · have heq := eq_of_neighborSet_subset_finset (S := insert (incEdgeVert incOrd x i) Qs)
        (fun w hw ↦ by
          rcases hsub_all w hw with rfl | rfl | hq
          · exact absurd hw hcen
          · simp
          · simp [hq])
        (by rw [Finset.card_insert_of_notMem (by simp [Qs, incEdgeVert]), hQcard]; omega) (hdeg _)
      have hedge : F.Adj (.cliqueQ x i a) (incEdgeVert incOrd x i) := by
        change incEdgeVert incOrd x i ∈ F.neighborSet _; rw [heq]; simp
      exact ⟨fun b hab ↦ by
        change GHVert.cliqueQ x i b ∈ F.neighborSet _; rw [heq]; simp [Qs, hab.symm],
        ⟨fun h ↦ absurd h hcen, fun h ↦ absurd hedge h⟩⟩
  have hno_mixed : ∀ (x : V) (i j : Fin (r + 1)) (a : Fin r),
      ¬ (F.Adj (.central x i) (.central x j) ∧ F.Adj (.central x i) (.cliqueQ x i a)) := by
    rintro x i j a ⟨hcc, hcq⟩
    have hij : i ≠ j := ((ghGraph_adj_central_central (incOrd := incOrd) x x i j).mp (hFG hcc)).2
    let e₁ : F.edgeSet := ⟨s(.central x i, .central x j), F.mem_edgeSet.mpr hcc⟩
    let e₃ : F.edgeSet := ⟨s(.central x i, .cliqueQ x i a), F.mem_edgeSet.mpr hcq⟩
    have hc1 := ghColoring_central_central hr x hij (SimpleGraph.edgeSet_mono hFG e₁.2)
    rcases pairColor_dichotomy (pairColor i j hij) with ⟨b₁, b₂, hbne, hpair⟩ | ⟨b, hpair⟩
    · let e₂ : F.edgeSet :=
        ⟨s(.cliqueQ x i b₁, .cliqueQ x i b₂), F.mem_edgeSet.mpr ((hQ_step x i b₁).1 b₂ hbne)⟩
      have hne12 : e₁ ≠ e₂ := fun h ↦ by
        have hv := congrArg Subtype.val h
        simp only [e₁, e₂, Sym2.eq_iff, reduceCtorEq, and_false, or_false] at hv
      have hdist : F.lineGraph.edist e₁ e₂ ≤ 3 := by
        by_cases hab₁ : a = b₁
        · subst hab₁
          exact lineGraph_edist_le_three_of_chain (e₃ := e₃) (e₄ := e₃)
            (v₁ := .central x i) (v₂ := .cliqueQ x i a) (v₃ := .cliqueQ x i a)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
            (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
        · let e₄ : F.edgeSet :=
            ⟨s(.cliqueQ x i a, .cliqueQ x i b₁), F.mem_edgeSet.mpr ((hQ_step x i a).1 b₁ hab₁)⟩
          exact lineGraph_edist_le_three_of_chain (e₃ := e₃) (e₄ := e₄)
            (v₁ := .central x i) (v₂ := .cliqueQ x i a) (v₃ := .cliqueQ x i b₁)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      have hc2 := ghColoring_cliqueQ_cliqueQ hr x i hbne (SimpleGraph.edgeSet_mono hFG e₂.2)
      exact ne_color_of_edist_le_three hd3 hne12 hdist (hc1.trans (hpair.symm.trans hc2.symm))
    · by_cases hbcen : F.Adj (.cliqueQ x i b) (.central x i)
      · let e₂ : F.edgeSet := ⟨s(.central x i, .cliqueQ x i b), F.mem_edgeSet.mpr hbcen.symm⟩
        have hne12 : e₁ ≠ e₂ := fun h ↦ by
          have hv := congrArg Subtype.val h; simp [e₁, e₂] at hv
        have hc2 := ghColoring_central_cliqueQ hr x i b (SimpleGraph.edgeSet_mono hFG e₂.2)
        exact ne_color_of_edist_le_three hd3 hne12
          ((lineGraph_edist_le_one_of_mem (v := .central x i)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).trans (by decide))
          (hc1.trans (hpair.symm.trans hc2.symm))
      · have hbedge : F.Adj (.cliqueQ x i b) (incEdgeVert incOrd x i) :=
          by_contra fun h ↦ hbcen ((hQ_step x i b).2.mpr h)
        have hab : a ≠ b := fun h ↦ hbcen (h ▸ hcq.symm)
        let e₂ : F.edgeSet :=
          ⟨s(incEdgeVert incOrd x i, .cliqueQ x i b), F.mem_edgeSet.mpr hbedge.symm⟩
        let e₄ : F.edgeSet :=
          ⟨s(.cliqueQ x i a, .cliqueQ x i b), F.mem_edgeSet.mpr ((hQ_step x i a).1 b hab)⟩
        have hne12 : e₁ ≠ e₂ := fun h ↦ by
          have hv := congrArg Subtype.val h
          simp only [e₁, e₂, Sym2.eq_iff, incEdgeVert, reduceCtorEq, and_false, or_false] at hv
        have hdist := lineGraph_edist_le_three_of_chain (e₁ := e₁) (e₃ := e₃) (e₄ := e₄) (e₂ := e₂)
          (v₁ := .central x i) (v₂ := .cliqueQ x i a) (v₃ := .cliqueQ x i b)
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
        have hc2 := ghColoring_edgeVert_cliqueQ hr b (SimpleGraph.edgeSet_mono hFG e₂.2)
        exact ne_color_of_edist_le_three hd3 hne12 hdist (hc1.trans (hpair.symm.trans hc2.symm))
  have hcen_dich : ∀ (x : V) (i : Fin (r + 1)),
      ((∀ j : Fin (r + 1), i ≠ j → F.Adj (.central x i) (.central x j)) ∧
        (∀ a : Fin r, ¬ F.Adj (.central x i) (.cliqueQ x i a))) ∨
      ((∀ j : Fin (r + 1), ¬ F.Adj (.central x i) (.central x j)) ∧
        (∀ a : Fin r, F.Adj (.central x i) (.cliqueQ x i a))) := by
    intro x i
    by_cases hq : ∃ a : Fin r, F.Adj (.central x i) (.cliqueQ x i a)
    · right; obtain ⟨a₀, ha₀⟩ := hq
      have hnoc : ∀ j, ¬ F.Adj (.central x i) (.central x j) :=
        fun j h ↦ hno_mixed x i j a₀ ⟨h, ha₀⟩
      let S : Finset (GHVert V r H) := Finset.univ.image (fun a : Fin r ↦ GHVert.cliqueQ x i a)
      have heq := eq_of_neighborSet_subset_finset (S := S)
        (fun w hw ↦ by
          have hg := hFG hw
          cases w with
          | central y j =>
            rw [ghGraph_adj_central_central] at hg
            rcases hg with ⟨rfl, _⟩; exact absurd hw (hnoc j)
          | cliqueQ y j a =>
            rw [ghGraph_adj_central_cliqueQ] at hg; rcases hg with ⟨rfl, rfl⟩; simp [S]
          | edgeVert e => exact absurd hg (ghGraph_not_adj_central_edgeVert x i e))
        (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              Finset.card_univ, Fintype.card_fin]) (hdeg _)
      exact ⟨hnoc, fun a ↦ by change GHVert.cliqueQ x i a ∈ F.neighborSet _; rw [heq]; simp [S]⟩
    · left; push Not at hq
      let S : Finset (GHVert V r H) := (Finset.univ.erase i).image (fun j ↦ GHVert.central x j)
      have heq := eq_of_neighborSet_subset_finset (S := S)
        (fun w hw ↦ by
          have hg := hFG hw
          cases w with
          | central y j =>
            have hgj := (ghGraph_adj_central_central (incOrd := incOrd) x y i j).mp hg
            rcases hgj with ⟨rfl, hij⟩; simp [S, hij.symm]
          | cliqueQ y j a =>
            rw [ghGraph_adj_central_cliqueQ] at hg
            rcases hg with ⟨rfl, rfl⟩; exact absurd hw (hq a)
          | edgeVert e => exact absurd hg (ghGraph_not_adj_central_edgeVert x i e))
        (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega)
        (hdeg _)
      exact ⟨fun j hij ↦ by
        change GHVert.central x j ∈ F.neighborSet _; rw [heq]; simp [S, hij.symm], hq⟩
  classical
  let φ : V → Bool := fun x ↦ decide (∀ a : Fin r, ¬ F.Adj (.central x 0) (.cliqueQ x 0 a))
  have hphi_true : ∀ x : V, φ x = true → ∀ i : Fin (r + 1),
      (∀ j : Fin (r + 1), i ≠ j → F.Adj (.central x i) (.central x j)) ∧
      (∀ a : Fin r, ¬ F.Adj (.central x i) (.cliqueQ x i a)) := by
    intro x hx i
    have h0 : ∀ a : Fin r, ¬ F.Adj (.central x 0) (.cliqueQ x 0 a) := of_decide_eq_true hx
    have h0c : ∀ j, (0 : Fin (r + 1)) ≠ j → F.Adj (.central x 0) (.central x j) := by
      rcases hcen_dich x 0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd (h2 ⟨0, by omega⟩) (h0 ⟨0, by omega⟩)
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨h0c, h0⟩
    · rcases hcen_dich x i with h1 | ⟨hnoc, _⟩
      · exact h1
      · exact absurd (h0c i (Ne.symm hi0)).symm (hnoc 0)
  have hphi_false : ∀ x : V, φ x = false → ∀ i : Fin (r + 1),
      (∀ j : Fin (r + 1), ¬ F.Adj (.central x i) (.central x j)) ∧
      (∀ a : Fin r, F.Adj (.central x i) (.cliqueQ x i a)) := by
    intro x hx i
    have h0 : ∃ a : Fin r, F.Adj (.central x 0) (.cliqueQ x 0 a) := by
      have := of_decide_eq_false hx; push Not at this; exact this
    have h0d : (∀ j, ¬ F.Adj (.central x 0) (.central x j)) ∧
        (∀ a : Fin r, F.Adj (.central x 0) (.cliqueQ x 0 a)) := by
      rcases hcen_dich x 0 with ⟨_, h2⟩ | h2
      · obtain ⟨a, ha⟩ := h0; exact absurd ha (h2 a)
      · exact h2
    by_cases hi0 : i = 0
    · subst hi0; exact h0d
    · rcases hcen_dich x i with ⟨hc, _⟩ | h2
      · exact absurd (hc 0 hi0).symm (h0d.1 i)
      · exact h2
  have hFeq : F = ghFactor r H incOrd φ := by
    have hcq_iff : ∀ x y i j a, F.Adj (.central x i) (.cliqueQ y j a) ↔
        (ghFactor r H incOrd φ).Adj (.central x i) (.cliqueQ y j a) := fun x y i j a ↦ by
      refine ⟨fun h ↦ ?_, fun ⟨hx, hi, hfx⟩ ↦ by subst hx hi; exact (hphi_false x hfx i).2 a⟩
      have hg := hFG h; rw [ghGraph_adj_central_cliqueQ] at hg; rcases hg with ⟨rfl, rfl⟩
      cases hx : φ x
      · exact ⟨rfl, rfl, hx⟩
      · exact absurd h ((hphi_true x hx i).2 a)
    have hqe_iff : ∀ x i a e, F.Adj (.cliqueQ x i a) (.edgeVert e) ↔
        (ghFactor r H incOrd φ).Adj (.cliqueQ x i a) (.edgeVert e) := fun x i a e ↦ by
      refine ⟨fun h ↦ ?_, fun ⟨he, hx⟩ ↦ by
        rw [edgeVert_eq_incEdgeVert he]
        exact by_contra fun hn ↦ ((hphi_true x hx i).2 a) ((hQ_step x i a).2.mpr hn).symm⟩
      have hg : (incOrd x i).1 = e.1 := (ghGraph_adj_cliqueQ_edgeVert x i a e).mp (hFG h)
      cases hx : φ x
      · exact absurd (edgeVert_eq_incEdgeVert hg ▸ h)
          ((hQ_step x i a).2.mp ((hphi_false x hx i).2 a).symm)
      · exact ⟨hg, hx⟩
    ext u v
    cases u <;> cases v
    · rename_i x i y j
      refine ⟨fun h ↦ ?_, fun ⟨hx, hij, hfx⟩ ↦ by subst hx; exact (hphi_true x hfx i).1 j hij⟩
      have hg := hFG h; rw [ghGraph_adj_central_central] at hg; rcases hg with ⟨rfl, hij⟩
      cases hx : φ x
      · exact absurd h ((hphi_false x hx i).1 j)
      · exact ⟨rfl, hij, hx⟩
    · exact hcq_iff ..
    · exact ⟨fun h ↦ absurd (hFG h) (ghGraph_not_adj_central_edgeVert _ _ _), False.elim⟩
    · rw [F.adj_comm, (ghFactor r H incOrd φ).adj_comm]; exact hcq_iff ..
    · rename_i x i a y j b
      exact ⟨fun h ↦ (ghGraph_adj_cliqueQ_cliqueQ x y i j a b).mp (hFG h),
        fun ⟨hx, hi, hab⟩ ↦ by subst hx hi; exact (hQ_step x i a).1 b hab⟩
    · exact hqe_iff ..
    · exact ⟨fun h ↦ absurd (hFG h) (ghGraph_not_adj_edgeVert_central _ _ _), False.elim⟩
    · rw [F.adj_comm, (ghFactor r H incOrd φ).adj_comm]; exact hqe_iff ..
    · exact ⟨fun h ↦ absurd (hFG h) (ghGraph_not_adj_edgeVert_edgeVert _ _), False.elim⟩
  refine ⟨φ, ?_, hFeq⟩
  rw [isOneInThreeColoring_def]; intro e heH
  let e' : H.edges := ⟨e, heH⟩
  let fiber (x : {x // x ∈ e.filter (fun x ↦ φ x)}) : Finset (GHVert V r H) :=
    Finset.univ.image (fun a : Fin r ↦ GHVert.cliqueQ x.1
      ((incOrd x.1).symm ⟨e, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr
        ⟨heH, (Finset.mem_filter.mp x.2).1⟩⟩) a)
  let S : Finset (GHVert V r H) := (e.filter (fun x ↦ φ x)).attach.biUnion fiber
  have hS_eq : F.neighborSet (.edgeVert e') = (S : Set _) := by
    rw [hFeq]; ext w; cases w with
    | central _ _ => simp [SimpleGraph.mem_neighborSet, ghFactor, ghFactorAdj, S, fiber]
    | edgeVert _ => simp [SimpleGraph.mem_neighborSet, ghFactor, ghFactorAdj, S, fiber]
    | cliqueQ x i a =>
      simp only [SimpleGraph.mem_neighborSet, ghFactor, ghFactorAdj, e', S, fiber, Finset.mem_coe,
        Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image, Finset.mem_univ,
        GHVert.cliqueQ.injEq]
      refine ⟨fun ⟨heq, hxtrue⟩ ↦ ?_, fun ⟨⟨y, hy⟩, b, h1, h2, h3⟩ ↦ by
        subst h1 h2 h3
        exact ⟨congrArg Subtype.val ((incOrd y).apply_symm_apply _), (Finset.mem_filter.mp hy).2⟩⟩
      have hxmem : x ∈ e :=
        heq ▸ (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (incOrd x i).2).2
      refine ⟨⟨x, Finset.mem_filter.mpr ⟨hxmem, hxtrue⟩⟩, a, rfl, ?_, rfl⟩
      apply (incOrd x).injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext heq.symm
  have hScard : S.card = (e.filter (fun x ↦ φ x)).card * r := by
    rw [Finset.card_biUnion (fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun w hwx hwy ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hwx
      obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hwy
      exact hxy (Subtype.ext (GHVert.cliqueQ.inj hEq).1.symm))]
    have hterm : ∀ x ∈ (e.filter (fun x ↦ φ x)).attach, (fiber x).card = r := fun x _ ↦ by
      dsimp only [fiber]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, smul_eq_mul]
  have hmul : (e.filter (fun x ↦ φ x)).card * r = r := by
    rw [← hScard, ← Set.ncard_coe_finset, ← hS_eq, hdeg (.edgeVert e')]
  nlinarith

/-- **Distance-$d$ equivalence (`main.tex:906-914`)**: for `2 ≤ r` and `3 ≤ d`, a spanning subgraph
`F` of $G_H^c$ is a distance-`d`-coloured `r`-factor if and only if it is an `rc-r-factor`. -/
theorem isDistanceColoredFFactor_ghGraph_iff_isRainbowComponentFFactor {r d : ℕ}
    (hr : 2 ≤ r) (hd : 3 ≤ d) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) (F : SimpleGraph (GHVert V r H)) :
    IsDistanceColoredFFactor (ghGraph r H incOrd) d (ghColoring r hr H incOrd) (fun _ ↦ r) F ↔
      IsRainbowComponentFFactor (ghGraph r H incOrd) (ghColoring r hr H incOrd) (fun _ ↦ r) F := by
  refine ⟨fun hFd ↦ ?_, fun hrc ↦ hrc.isDistanceColoredFFactor d⟩
  rw [isDistanceColoredFFactor_def] at hFd; rcases hFd with ⟨hFF, hcol⟩
  have hF3 : IsDistanceColoredFFactor (ghGraph r H incOrd) 3 (ghColoring r hr H incOrd)
      (fun _ ↦ r) F := by rw [isDistanceColoredFFactor_def]; exact ⟨hFF, hcol.anti_dist hd⟩
  obtain ⟨φ, hφ, rfl⟩ :=
    exists_isOneInThreeColoring_and_eq_ghFactor_of_isDistanceColoredFFactor hr H incOrd hF3
  exact isRainbowComponentFFactor_ghFactor hr H incOrd hφ

/-- **Theorem 4 gadget equivalence (`main.tex:849-885`)**: for `2 ≤ r`, $G_H^c$ has a rainbow
component `r`-factor if and only if `H` has a `1`-in-`3`-colouring. -/
theorem hasRainbowComponentFFactor_ghGraph_iff {r : ℕ} (hr : 2 ≤ r)
    (H : TauCeti.UniformHypergraph 3 V) (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) :
    HasRainbowComponentFFactor (ghGraph r H incOrd) (ghColoring r hr H incOrd) (fun _ ↦ r) ↔
      HasOneInThreeColoring H := by
  rw [hasRainbowComponentFFactor_def, hasOneInThreeColoring_def]
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ⟨_, isRainbowComponentFFactor_ghFactor hr H incOrd hφ⟩⟩
  obtain ⟨φ, hφ, _⟩ := exists_isOneInThreeColoring_and_eq_ghFactor_of_isDistanceColoredFFactor
    hr H incOrd (hF.isDistanceColoredFFactor 3)
  exact ⟨φ, hφ⟩

/-- **Distance-$d$ gadget equivalence (`main.tex:906-914`)**: for `2 ≤ r` and `3 ≤ d`, $G_H^c$ has
a distance-`d`-coloured `r`-factor if and only if `H` has a `1`-in-`3`-colouring. -/
theorem hasDistanceColoredFFactor_ghGraph_iff_hasOneInThreeColoring {r d : ℕ}
    (hr : 2 ≤ r) (hd : 3 ≤ d) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin (r + 1) ≃ H.incEdges x) :
    HasDistanceColoredFFactor (ghGraph r H incOrd) d (ghColoring r hr H incOrd) (fun _ ↦ r) ↔
      HasOneInThreeColoring H := by
  rw [hasDistanceColoredFFactor_def]
  simp_rw [isDistanceColoredFFactor_ghGraph_iff_isRainbowComponentFFactor hr hd H incOrd]
  rw [← hasRainbowComponentFFactor_def]
  exact hasRainbowComponentFFactor_ghGraph_iff hr H incOrd

end BackwardDirection

/-! ### Concrete Witnesses: Figure 3 ($K_4^{(3)}$) and Positive $3$-Regular Instance -/

section Witnesses

private lemma edges_complete_three_fin_four :
    (TauCeti.UniformHypergraph.complete 3 (Fin 4)).edges =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
  ext e; rw [TauCeti.UniformHypergraph.mem_edges_complete]; revert e; decide

/-- Every vertex of $K_4^{(3)}$ has degree `3`. -/
lemma degree_complete_three_fin_four (x : Fin 4) :
    (TauCeti.UniformHypergraph.complete 3 (Fin 4)).degree x = 3 := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def,
    edges_complete_three_fin_four]
  fin_cases x <;> decide

/-- $K_4^{(3)}$ has no `1`-in-`3`-colouring (`main.tex:841-844`). -/
theorem not_hasOneInThreeColoring_complete_three_fin_four :
    ¬ HasOneInThreeColoring (TauCeti.UniformHypergraph.complete 3 (Fin 4)) := by
  rw [hasOneInThreeColoring_def]; rintro ⟨φ, hφ⟩; rw [isOneInThreeColoring_def] at hφ
  have hcnt : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      (if φ a then 1 else 0) + ((if φ b then 1 else 0) + (if φ c then 1 else 0)) = 1 := by
    intro a b c hab hac hbc
    have hc := hφ ({a, b, c} : Finset (Fin 4)) (TauCeti.UniformHypergraph.mem_edges_complete.mpr
      (by rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]))
    rwa [Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at hc
  have h012 := hcnt 0 1 2 (by decide) (by decide) (by decide)
  have h013 := hcnt 0 1 3 (by decide) (by decide) (by decide)
  have h023 := hcnt 0 2 3 (by decide) (by decide) (by decide)
  have h123 := hcnt 1 2 3 (by decide) (by decide) (by decide)
  cases h0 : φ 0 <;> cases h1 : φ 1 <;> cases h2 : φ 2 <;> cases h3 : φ 3 <;>
    simp [h0, h1, h2, h3] at h012 h013 h023 h123

/-- **Figure 3 negative witness (`main.tex:841-844`)**: for $r = 2$ and
$H = K_4^{(3)}$, the gadget graph $G_H^c$ admits no rainbow component `2`-factor. -/
theorem not_hasRainbowComponentFFactor_ghGraph_complete_three_fin_four :
    ¬ HasRainbowComponentFFactor
        (ghGraph 2 (TauCeti.UniformHypergraph.complete 3 (Fin 4))
          (incOrdOfDegree _ degree_complete_three_fin_four))
        (ghColoring 2 (by decide) (TauCeti.UniformHypergraph.complete 3 (Fin 4))
          (incOrdOfDegree _ degree_complete_three_fin_four))
        (fun _ ↦ 2) := by
  rw [hasRainbowComponentFFactor_ghGraph_iff (by decide)]
  exact not_hasOneInThreeColoring_complete_three_fin_four

private def posWitnessHypergraph : TauCeti.UniformHypergraph 3 (Fin 6) where
  edges := {{0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {1, 2, 5}, {1, 2, 4}, {1, 3, 5}}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma posWitnessHypergraph_degree (x : Fin 6) : posWitnessHypergraph.degree x = 3 := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
  fin_cases x <;> decide

/-- Non-vacuity positive witness: there exists a `3`-regular `3`-uniform hypergraph on `Fin 6`
whose gadget $G_H^c$ (`r = 2`) admits a rainbow component `2`-factor. -/
theorem exists_hasRainbowComponentFFactor_ghGraph_witness :
    ∃ (H : TauCeti.UniformHypergraph 3 (Fin 6)) (incOrd : ∀ x, Fin 3 ≃ H.incEdges x),
      HasRainbowComponentFFactor
        (ghGraph 2 H incOrd) (ghColoring 2 (by decide) H incOrd) (fun _ ↦ 2) := by
  refine ⟨posWitnessHypergraph, incOrdOfDegree _ posWitnessHypergraph_degree, ?_⟩
  rw [hasRainbowComponentFFactor_ghGraph_iff (by decide), hasOneInThreeColoring_def]
  refine ⟨fun x ↦ decide (x.1 < 2), ?_⟩
  rw [isOneInThreeColoring_def]; intro e he
  simp only [posWitnessHypergraph, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Witnesses

end Papers.arxiv_2311_09042
