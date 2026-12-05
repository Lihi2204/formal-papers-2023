module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Pritam Chandra Pramanik, "A
   note on an application of discrete Morse theoretic techniques on the complex of disconnected
   graphs", arXiv:2305.08086, https://arxiv.org/abs/2305.08086, DOI:
   https://doi.org/10.1016/j.exco.2025.100174. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2305_08086.Complex

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Increasing Two-Component Forests and Enumeration

Formalizes the combinatorial characterization and enumeration of the two-component increasing
forests appearing in Section 3.1 and Section 5 of Mondal and Pramanik (`arXiv:2305.08086`):
acyclic graphs on `Fin n` (`n ≥ 2`) having two connected components separating vertices `0` and `1`
(corresponding to vertices $1$ and $2$ in the paper) such that vertex labels increase strictly along
every ray starting at `0` or `1`.

## Main declarations

- `Papers.arxiv_2305_08086.IsIncreasingRay`:
  every simple path starting at root `r` has strictly increasing vertex labels along its support.
- `Papers.arxiv_2305_08086.IsIncreasingTwoForest`:
  acyclic graph on `Fin n` (`2 ≤ n`) with `numComponents G = 2`, `¬ G.Reachable 0 1`, and strictly
  increasing rays from both `0` and `1`.
- `Papers.arxiv_2305_08086.isIncreasingTwoForest_iff_parent`:
  parent-function characterization (`¬ G.Adj 0 1` and every `v ≥ 2` has a unique smaller neighbor).
- `Papers.arxiv_2305_08086.graphOfParent`,
  `Papers.arxiv_2305_08086.increasingTwoForestEquivParent`:
  explicit bijection with parent maps `(v : {v : Fin n // 2 ≤ v.val}) → {u : Fin n // u < v}`.
- `Papers.arxiv_2305_08086.edgesOfGraph_card_of_isIncreasingTwoForest`:
  every increasing two-component forest on `Fin n` has `n - 2` edges.
- `Papers.arxiv_2305_08086.card_increasingTwoForest`:
  there are `(n - 1)!` increasing two-component forests on `Fin n` (`2 ≤ n`).

## Source correspondence

- `main.tex`, Section 3.1 (L146--148) and Section 5 (L341--342):
  forests with two components separating vertices $1$ and $2$ with increasing vertex labels along
  rays from $1$ or $2$, having $n - 2$ edges and count $(n - 1)!$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08086

open Finset SimpleGraph

/-- A graph `G` on `Fin n` has strictly increasing rays from a root vertex `r` if every simple path
starting at `r` has strictly increasing vertex labels along its support. -/
def IsIncreasingRay {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  ∀ (v : Fin n) (p : G.Walk r v), p.IsPath → p.support.IsChain (· < ·)

@[simp, grind =]
theorem isIncreasingRay_iff {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n} :
    IsIncreasingRay G r ↔
      ∀ (v : Fin n) (p : G.Walk r v), p.IsPath → p.support.IsChain (· < ·) := by
  rfl

/-- A simple graph `G` on `Fin n` (`2 ≤ n`) is an *increasing two-component forest* if it is
acyclic, has two connected components separating vertices `0` and `1`, and every simple path
starting from `0` or `1` has strictly increasing vertex labels. -/
def IsIncreasingTwoForest {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : Prop :=
  G.IsAcyclic ∧ numComponents G = 2 ∧
    ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    IsIncreasingRay G ⟨0, by omega⟩ ∧ IsIncreasingRay G ⟨1, by omega⟩

@[simp, grind =]
theorem isIncreasingTwoForest_iff {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} :
    IsIncreasingTwoForest hn G ↔
      G.IsAcyclic ∧ numComponents G = 2 ∧
        ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        IsIncreasingRay G ⟨0, by omega⟩ ∧ IsIncreasingRay G ⟨1, by omega⟩ := by
  rfl

private theorem isChain_lt_strict_of_path {n : ℕ} {G : SimpleGraph (Fin n)} {r v : Fin n}
    {p : G.Walk r v} (hc : p.support.IsChain (· < ·)) :
    ∀ {x : Fin n}, x ∈ p.support → x ≠ v → x < v := by
  induction p with
  | nil =>
    intro x hx hxv
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxv hx).elim
  | @cons a b c hab q ih =>
    intro x hx hxv
    rw [Walk.support_cons] at hc hx
    have hqchain : q.support.IsChain (· < ·) := by
      cases q with
      | nil => exact List.IsChain.singleton _
      | cons _ _ => exact (List.isChain_cons_cons.mp hc).2
    have hab_lt : a < b := by
      cases q with
      | nil => exact (List.isChain_cons_cons.mp hc).1
      | cons _ _ => exact (List.isChain_cons_cons.mp hc).1
    rcases List.mem_cons.mp hx with rfl | hxq
    · by_cases hbc : b = c
      · subst hbc; exact hab_lt
      · exact lt_trans hab_lt (ih hqchain q.start_mem_support hbc)
    · exact ih hqchain hxq hxv

private theorem penultimate_lt_of_isChain_lt {n : ℕ} {G : SimpleGraph (Fin n)} {r v : Fin n}
    {p : G.Walk r v} (hp : ¬ p.Nil) (hc : p.support.IsChain (· < ·)) :
    p.penultimate < v := by
  induction p with
  | nil => exact (hp Walk.Nil.nil).elim
  | @cons a b c hab q ih =>
    cases q with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.isChain_cons_cons] at hc
      simpa [Walk.penultimate] using hc.1
    | @cons b' d e hbd q' =>
      rw [Walk.support_cons] at hc
      have hqchain : (Walk.cons hbd q').support.IsChain (· < ·) :=
        (List.isChain_cons_cons.mp hc).2
      have hpen : (Walk.cons hab (Walk.cons hbd q')).penultimate =
          (Walk.cons hbd q').penultimate := by
        simp [Walk.penultimate, Walk.getVert_cons_succ, Walk.length_cons]
      rw [hpen]
      exact ih (by intro h; cases h) hqchain

private theorem exists_parent_of_isIncreasingTwoForest {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : IsIncreasingTwoForest hn G) :
    (¬ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
      ∀ v : Fin n, 2 ≤ v.val → ∃! u : Fin n, u.val < v.val ∧ G.Adj u v := by
  rcases hG with ⟨hacyc, hnum, h01, hray0, hray1⟩
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  refine ⟨fun hadj ↦ h01 hadj.reachable, fun v hv ↦ ?_⟩
  have hcomp : G.Reachable v0 v ∨ G.Reachable v1 v := by
    classical
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    let c0 := G.connectedComponentMk v0
    let c1 := G.connectedComponentMk v1
    have hc01 : c0 ≠ c1 := fun h ↦ h01 (ConnectedComponent.eq.mp h)
    have hcard : Fintype.card G.ConnectedComponent = 2 := by
      rw [← Nat.card_eq_fintype_card, ← numComponents_def]; exact hnum
    have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c0, c1} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_univ, hcard, Finset.card_pair hc01]
    have hmem : G.connectedComponentMk v ∈ ({c0, c1} : Finset G.ConnectedComponent) := by
      rw [← huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, c0, c1, ConnectedComponent.eq] at hmem
    exact hmem.imp Reachable.symm Reachable.symm
  have hroot : ∃ r : Fin n, r.val < 2 ∧ G.Reachable r v ∧ IsIncreasingRay G r := by
    rcases hcomp with hr0 | hr1
    · exact ⟨v0, by change 0 < 2; omega, hr0, hray0⟩
    · exact ⟨v1, by change 1 < 2; omega, hr1, hray1⟩
  obtain ⟨r, hrlt, hrv, hray⟩ := hroot
  obtain ⟨p, hp⟩ := hrv.exists_isPath
  have hne : r ≠ v := by intro heq; subst heq; omega
  have hpnn : ¬ p.Nil := Walk.not_nil_of_ne hne
  have hchain : p.support.IsChain (· < ·) := hray v p hp
  refine ⟨p.penultimate, ⟨penultimate_lt_of_isChain_lt hpnn hchain, p.adj_penultimate hpnn⟩, ?_⟩
  intro w ⟨hwv, hw_adj⟩
  have hrw : G.Reachable r w := hrv.trans hw_adj.symm.reachable
  obtain ⟨q, hq⟩ := hrw.exists_isPath
  have hqchain : q.support.IsChain (· < ·) := hray w q hq
  have hv_not_mem : v ∉ q.support := by
    intro hmem
    have hvw : v ≠ w := ne_of_gt hwv
    have hvlt : v < w := isChain_lt_strict_of_path hqchain hmem hvw
    exact absurd hvlt (not_lt_of_gt hwv)
  have hconcat : (q.concat hw_adj).IsPath := hq.concat hv_not_mem hw_adj
  have hpeq : p = q.concat hw_adj :=
    Subtype.mk.inj ((hacyc.subsingleton_path r v).elim ⟨p, hp⟩ ⟨q.concat hw_adj, hconcat⟩)
  rw [hpeq]
  simp [Walk.penultimate_concat]

private theorem no_cycle_of_unique_smaller_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    (hsmall : ∀ v : Fin n, ∀ u₁ u₂ : Fin n,
      u₁.val < v.val → G.Adj u₁ v → u₂.val < v.val → G.Adj u₂ v → u₁ = u₂) :
    G.IsAcyclic := by
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, by simp⟩
  let m : Fin n := c.support.toFinset.max' hne
  have hm_mem : m ∈ c.support := List.mem_toFinset.mp (Finset.max'_mem _ hne)
  have hm_max : ∀ x ∈ c.support, x ≤ m := fun x hx ↦
    Finset.le_max' _ x (List.mem_toFinset.mpr hx)
  let c' := c.rotate m hm_mem
  have hc' : c'.IsCycle := hc.rotate hm_mem
  have hsupp_eq : ∀ x, x ∈ c'.support ↔ x ∈ c.support := fun x ↦
    Walk.mem_support_rotate_iff c m hm_mem
  have hadj1 : G.Adj m c'.snd := c'.adj_snd hc'.not_nil
  have hadj2 : G.Adj c'.penultimate m := c'.adj_penultimate hc'.not_nil
  have hne12 : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  have hsnd_mem : c'.snd ∈ c.support :=
    (hsupp_eq _).mp (c'.getVert_mem_support 1)
  have hpen_mem : c'.penultimate ∈ c.support :=
    (hsupp_eq _).mp (c'.getVert_mem_support (c'.length - 1))
  have hsnd_lt : c'.snd.val < m.val :=
    lt_of_le_of_ne (hm_max _ hsnd_mem) (fun h ↦ hadj1.ne' (Fin.ext h))
  have hpen_lt : c'.penultimate.val < m.val :=
    lt_of_le_of_ne (hm_max _ hpen_mem) (fun h ↦ hadj2.ne (Fin.ext h))
  exact hne12 (hsmall m c'.snd c'.penultimate hsnd_lt hadj1.symm hpen_lt hadj2)

private theorem isIncreasingRay_of_unique_smaller_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    (hsmall : ∀ v : Fin n, ∀ u₁ u₂ : Fin n,
      u₁.val < v.val → G.Adj u₁ v → u₂.val < v.val → G.Adj u₂ v → u₁ = u₂)
    {r : Fin n} (hr : ∀ w : Fin n, G.Adj r w → r < w) :
    IsIncreasingRay G r := by
  have haux : ∀ (a b : Fin n) (p : G.Walk a b), p.IsPath →
      (∀ (d : Fin n) (q : G.Walk d b) (h : G.Adj a d), p = Walk.cons h q → a < d) →
      p.support.IsChain (· < ·) := by
    intro a b p hp hfirst
    induction p with
    | nil => exact List.IsChain.singleton _
    | @cons x y z hxy q ih =>
      have hxy_lt : x < y := hfirst y q hxy rfl
      cases q with
      | nil =>
        simp [Walk.support_cons, hxy_lt]
      | @cons y' w z' hyw q' =>
        have hqpath : (Walk.cons hyw q').IsPath := hp.of_cons
        have hx_ne_w : x ≠ w := by
          intro hxw
          subst hxw
          have hxmem : x ∈ (Walk.cons hyw q').support := by
            simp [Walk.support_cons]
          have hnodup := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 hxmem
        have hyw_lt : y < w := by
          rcases lt_or_gt_of_ne hyw.ne with hlt | hgt
          · exact hlt
          · exact absurd (hsmall y x w hxy_lt hxy hgt hyw.symm) hx_ne_w
        have hqchain : (Walk.cons hyw q').support.IsChain (· < ·) := by
          refine ih hqpath fun d q'' h heq ↦ ?_
          cases heq
          exact hyw_lt
        rw [Walk.support_cons]
        exact List.isChain_cons_cons.mpr ⟨hxy_lt, hqchain⟩
  intro v p hp
  exact haux r v p hp fun d _ h _ ↦ hr d h

private noncomputable def colorOfParent {n : ℕ} {G : SimpleGraph (Fin n)}
    (hpar : ∀ v : Fin n, 2 ≤ v.val → ∃! u : Fin n, u.val < v.val ∧ G.Adj u v)
    (k : ℕ) : Bool :=
  if h : 2 ≤ k ∧ k < n then
    colorOfParent hpar (hpar ⟨k, h.2⟩ h.1).choose.val
  else
    decide (k = 1)
termination_by k
decreasing_by
  exact (hpar ⟨k, h.2⟩ h.1).choose_spec.1.1

private theorem colorOfParent_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    (hpar : ∀ v : Fin n, 2 ≤ v.val → ∃! u : Fin n, u.val < v.val ∧ G.Adj u v) :
    colorOfParent hpar 0 = false := by
  rw [colorOfParent]
  simp

private theorem colorOfParent_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hpar : ∀ v : Fin n, 2 ≤ v.val → ∃! u : Fin n, u.val < v.val ∧ G.Adj u v) :
    colorOfParent hpar 1 = true := by
  rw [colorOfParent]
  simp

private theorem colorOfParent_step {n : ℕ} {G : SimpleGraph (Fin n)}
    (hpar : ∀ v : Fin n, 2 ≤ v.val → ∃! u : Fin n, u.val < v.val ∧ G.Adj u v)
    (v : Fin n) (hv : 2 ≤ v.val) (u : Fin n) (huv : u.val < v.val) (hadj : G.Adj u v) :
    colorOfParent hpar v.val = colorOfParent hpar u.val := by
  have huniq := (hpar v hv).choose_spec.2 u ⟨huv, hadj⟩
  conv_lhs => rw [colorOfParent]
  have hcond : 2 ≤ v.val ∧ v.val < n := ⟨hv, v.isLt⟩
  simp only [hcond, and_self, ↓reduceDIte]
  rw [← huniq]

private theorem isIncreasingTwoForest_of_parent {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (h01 : ¬ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (hpar : ∀ v : Fin n, 2 ≤ v.val → ∃! u : Fin n, u.val < v.val ∧ G.Adj u v) :
    IsIncreasingTwoForest hn G := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hsmall : ∀ v u₁ u₂ : Fin n,
      u₁.val < v.val → G.Adj u₁ v → u₂.val < v.val → G.Adj u₂ v → u₁ = u₂ := by
    intro v u₁ u₂ h1 ha1 h2 ha2
    by_cases hv : 2 ≤ v.val
    · obtain ⟨u, _, hu⟩ := hpar v hv
      exact (hu u₁ ⟨h1, ha1⟩).trans (hu u₂ ⟨h2, ha2⟩).symm
    · have hv1 : v = v1 := by ext; change v.val = 1; omega
      have hu1 : u₁ = v0 := by ext; change u₁.val = 0; omega
      subst hv1 hu1
      exact (h01 ha1).elim
  have hv0_min : ∀ w : Fin n, G.Adj v0 w → v0 < w := by
    intro w hw
    change 0 < w.val
    have hne : w ≠ v0 := hw.ne'
    have : w.val ≠ 0 := fun h ↦ hne (Fin.ext h)
    omega
  have hv1_min : ∀ w : Fin n, G.Adj v1 w → v1 < w := by
    intro w hw
    change 1 < w.val
    have hne1 : w ≠ v1 := hw.ne'
    have hne0 : w ≠ v0 := fun h ↦ h01 (h ▸ hw).symm
    have : w.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
    have : w.val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
    omega
  have hreach_root : ∀ k : ℕ, ∀ v : Fin n, v.val = k →
      G.Reachable v0 v ∨ G.Reachable v1 v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hvk
      by_cases hk : k < 2
      · by_cases hk0 : k = 0
        · have : v = v0 := Fin.ext (hvk.trans hk0)
          subst this; exact Or.inl Reachable.rfl
        · have : v = v1 := Fin.ext (by change v.val = 1; omega)
          subst this; exact Or.inr Reachable.rfl
      · obtain ⟨u, ⟨huv, hadj⟩, -⟩ := hpar v (by omega)
        have hru := ih u.val (by omega) u rfl
        exact hru.imp (fun h ↦ h.trans hadj.reachable) (fun h ↦ h.trans hadj.reachable)
  have hcolor_adj : ∀ a b : Fin n, G.Adj a b →
      colorOfParent hpar a.val = colorOfParent hpar b.val := by
    intro a b hab
    rcases lt_or_gt_of_ne hab.ne with hlt | hgt
    · by_cases hb : 2 ≤ b.val
      · exact (colorOfParent_step hpar b hb a hlt hab).symm
      · have hb1 : b = v1 := by ext; change b.val = 1; omega
        have ha0 : a = v0 := by ext; change a.val = 0; omega
        subst ha0 hb1
        exact (h01 hab).elim
    · by_cases ha : 2 ≤ a.val
      · exact colorOfParent_step hpar a ha b hgt hab.symm
      · have ha1 : a = v1 := by ext; change a.val = 1; omega
        have hb0 : b = v0 := by ext; change b.val = 0; omega
        subst ha1 hb0
        exact (h01 hab.symm).elim
  have hcolor_reach : ∀ a b : Fin n, G.Reachable a b →
      colorOfParent hpar a.val = colorOfParent hpar b.val := by
    intro a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hcolor_adj _ _ h).trans ih
  have hnot01 : ¬ G.Reachable v0 v1 := by
    intro hr
    have heq := hcolor_reach v0 v1 hr
    change colorOfParent hpar 0 = colorOfParent hpar 1 at heq
    rw [colorOfParent_zero, colorOfParent_one] at heq
    exact Bool.false_ne_true heq
  have hnum : numComponents G = 2 := by
    classical
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    let c0 := G.connectedComponentMk v0
    let c1 := G.connectedComponentMk v1
    have hc01 : c0 ≠ c1 := fun h ↦ hnot01 (ConnectedComponent.eq.mp h)
    have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c0, c1} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      refine ConnectedComponent.ind (fun v ↦ ?_) c
      simp only [c0, c1, ConnectedComponent.eq]
      exact (hreach_root v.val v rfl).imp Reachable.symm Reachable.symm
    rw [numComponents_def, Nat.card_eq_fintype_card, ← Finset.card_univ, huniv,
      Finset.card_pair hc01]
  exact ⟨no_cycle_of_unique_smaller_adj hsmall, hnum, hnot01,
    isIncreasingRay_of_unique_smaller_adj hsmall hv0_min,
    isIncreasingRay_of_unique_smaller_adj hsmall hv1_min⟩

/-- A graph `G` on `Fin n` (`2 ≤ n`) is an increasing two-component forest if and only if vertices
`0` and `1` are non-adjacent and every vertex `v ≥ 2` has a unique smaller neighbor. -/
theorem isIncreasingTwoForest_iff_parent {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    IsIncreasingTwoForest hn G ↔
      (¬ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
        ∀ v : Fin n, 2 ≤ v.val → ∃! u : Fin n, u.val < v.val ∧ G.Adj u v :=
  ⟨exists_parent_of_isIncreasingTwoForest hn,
    fun ⟨h01, hpar⟩ ↦ isIncreasingTwoForest_of_parent hn h01 hpar⟩

/-- Every vertex in an increasing two-component forest is reachable from either `0` or `1`. -/
theorem reachable_zero_or_one_of_isIncreasingTwoForest {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : IsIncreasingTwoForest hn G) (v : Fin n) :
    G.Reachable ⟨0, by omega⟩ v ∨ G.Reachable ⟨1, by omega⟩ v := by
  classical
  rcases hG with ⟨-, hnum, h01, -, -⟩
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let c0 := G.connectedComponentMk ⟨0, by omega⟩
  let c1 := G.connectedComponentMk ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := fun h ↦ h01 (ConnectedComponent.eq.mp h)
  have hcard : Fintype.card G.ConnectedComponent = 2 := by
    rw [← Nat.card_eq_fintype_card, ← numComponents_def]; exact hnum
  have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c0, c1} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, hcard, Finset.card_pair hc01]
  have hmem : G.connectedComponentMk v ∈ ({c0, c1} : Finset G.ConnectedComponent) := by
    rw [← huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton, c0, c1, ConnectedComponent.eq] at hmem
  exact hmem.imp Reachable.symm Reachable.symm

/-- The simple graph determined by a parent function assigning to each vertex `v ≥ 2` a smaller
vertex `f v < v`. -/
def graphOfParent {n : ℕ}
    (f : ∀ v : {v : Fin n // 2 ≤ v.val}, {u : Fin n // u.val < v.1.val}) :
    SimpleGraph (Fin n) where
  Adj a b :=
    (∃ hb : 2 ≤ b.val, (f ⟨b, hb⟩).1 = a) ∨ (∃ ha : 2 ≤ a.val, (f ⟨a, ha⟩).1 = b)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a ↦ by
    rintro (⟨ha, heq⟩ | ⟨ha, heq⟩)
    · exact absurd (heq ▸ (f ⟨a, ha⟩).2) (lt_irrefl _)
    · exact absurd (heq ▸ (f ⟨a, ha⟩).2) (lt_irrefl _)⟩

@[simp, grind =]
theorem graphOfParent_adj {n : ℕ}
    (f : ∀ v : {v : Fin n // 2 ≤ v.val}, {u : Fin n // u.val < v.1.val}) {a b : Fin n} :
    (graphOfParent f).Adj a b ↔
      (∃ hb : 2 ≤ b.val, (f ⟨b, hb⟩).1 = a) ∨ (∃ ha : 2 ≤ a.val, (f ⟨a, ha⟩).1 = b) := by
  rfl

/-- Every parent function defines an increasing two-component forest. -/
theorem isIncreasingTwoForest_graphOfParent {n : ℕ} (hn : 2 ≤ n)
    (f : ∀ v : {v : Fin n // 2 ≤ v.val}, {u : Fin n // u.val < v.1.val}) :
    IsIncreasingTwoForest hn (graphOfParent f) := by
  rw [isIncreasingTwoForest_iff_parent]
  refine ⟨?_, ?_⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp at h
  · intro v hv
    refine ⟨(f ⟨v, hv⟩).1, ⟨(f ⟨v, hv⟩).2, Or.inl ⟨hv, rfl⟩⟩, ?_⟩
    rintro u ⟨huv, ⟨_, heq⟩ | ⟨hu, heq⟩⟩
    · exact heq.symm
    · have hlt : v.val < u.val := heq ▸ (f ⟨u, hu⟩).2
      omega

/-- Equivalence between increasing two-component forests on `Fin n` (`2 ≤ n`) and parent functions
mapping each `v ≥ 2` to a vertex `u < v`. -/
noncomputable def increasingTwoForestEquivParent {n : ℕ} (hn : 2 ≤ n) :
    {G : SimpleGraph (Fin n) // IsIncreasingTwoForest hn G} ≃
      (∀ v : {v : Fin n // 2 ≤ v.val}, {u : Fin n // u.val < v.1.val}) where
  toFun G v :=
    let h := ((isIncreasingTwoForest_iff_parent hn G.1).mp G.2).2 v.1 v.2
    ⟨h.choose, h.choose_spec.1.1⟩
  invFun f := ⟨graphOfParent f, isIncreasingTwoForest_graphOfParent hn f⟩
  left_inv G := by
    ext a b
    have ⟨h01, hpar⟩ := (isIncreasingTwoForest_iff_parent hn G.1).mp G.2
    simp only [graphOfParent_adj]
    constructor
    · rintro (⟨hb, heq⟩ | ⟨ha, heq⟩)
      · rw [← heq]
        exact (hpar b hb).choose_spec.1.2
      · rw [← heq]
        exact (hpar a ha).choose_spec.1.2.symm
    · intro hab
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · by_cases hb : 2 ≤ b.val
        · exact Or.inl ⟨hb, ((hpar b hb).choose_spec.2 a ⟨hlt, hab⟩).symm⟩
        · have hb1 : b = ⟨1, by omega⟩ := by ext; change b.val = 1; omega
          have ha0 : a = ⟨0, by omega⟩ := by ext; change a.val = 0; omega
          rw [ha0, hb1] at hab
          exact (h01 hab).elim
      · by_cases ha : 2 ≤ a.val
        · exact Or.inr ⟨ha, ((hpar a ha).choose_spec.2 b ⟨hgt, hab.symm⟩).symm⟩
        · have ha1 : a = ⟨1, by omega⟩ := by ext; change a.val = 1; omega
          have hb0 : b = ⟨0, by omega⟩ := by ext; change b.val = 0; omega
          rw [ha1, hb0] at hab
          exact (h01 hab.symm).elim
  right_inv f := by
    funext ⟨v, hv⟩
    apply Subtype.ext
    have hspec := ((isIncreasingTwoForest_iff_parent hn (graphOfParent f)).mp
      (isIncreasingTwoForest_graphOfParent hn f)).2 v hv
    have hf : (f ⟨v, hv⟩).1.val < v.val ∧ (graphOfParent f).Adj (f ⟨v, hv⟩).1 v :=
      ⟨(f ⟨v, hv⟩).2, Or.inl ⟨hv, rfl⟩⟩
    exact (hspec.choose_spec.2 _ hf).symm

@[simp]
theorem increasingTwoForestEquivParent_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (f : ∀ v : {v : Fin n // 2 ≤ v.val}, {u : Fin n // u.val < v.1.val}) :
    ((increasingTwoForestEquivParent hn).symm f).1 = graphOfParent f := by
  rfl

/-- Every increasing two-component forest on `Fin n` (`2 ≤ n`) has `n - 2` edges. -/
theorem edgesOfGraph_card_of_isIncreasingTwoForest {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsIncreasingTwoForest hn G) :
    (edgesOfGraph G).card = n - 2 := by
  have ⟨h01, hpar⟩ := (isIncreasingTwoForest_iff_parent hn G).mp hG
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ 2 ≤ v.val)
  have hScard : S.card = n - 2 := by
    have hcompl : (Finset.univ.filter (fun v : Fin n ↦ v.val < 2)).card = 2 := by
      have heq : Finset.univ.filter (fun v : Fin n ↦ v.val < 2) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [heq, Finset.card_pair]
      simp [Fin.ext_iff]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun v : Fin n ↦ v.val < 2)
    have hfil : Finset.univ.filter (fun v : Fin n ↦ ¬ v.val < 2) = S := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfil, hcompl, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [← hScard]
  refine (Finset.card_bij
    (fun (v : Fin n) (hv : v ∈ S) ↦
      let hv2 : 2 ≤ v.val := (Finset.mem_filter.mp hv).2
      let u := (hpar v hv2).choose
      edgeMk u v (ne_of_lt (hpar v hv2).choose_spec.1.1))
    ?_ ?_ ?_).symm
  · intro v hv
    have hv2 : 2 ≤ v.val := (Finset.mem_filter.mp hv).2
    exact (edgeMk_mem_edgesOfGraph G _).mpr (hpar v hv2).choose_spec.1.2
  · intro v₁ hv₁ v₂ hv₂ heq
    have hv₁2 : 2 ≤ v₁.val := (Finset.mem_filter.mp hv₁).2
    have hv₂2 : 2 ≤ v₂.val := (Finset.mem_filter.mp hv₂).2
    have hlt₁ : (hpar v₁ hv₁2).choose.val < v₁.val := (hpar v₁ hv₁2).choose_spec.1.1
    have hlt₂ : (hpar v₂ hv₂2).choose.val < v₂.val := (hpar v₂ hv₂2).choose_spec.1.1
    rw [edgeMk_eq_iff] at heq
    rcases heq with ⟨-, h⟩ | ⟨_, _⟩
    · exact h
    · omega
  · intro e he
    rcases e with ⟨e, hdiag⟩
    have hedge : e ∈ G.edgeSet := (mem_edgesOfGraph G ⟨e, hdiag⟩).mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp hedge
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · have hb : 2 ≤ b.val := by
          by_contra h
          have hb1 : b = ⟨1, by omega⟩ := by ext; change b.val = 1; omega
          have ha0 : a = ⟨0, by omega⟩ := by ext; change a.val = 0; omega
          rw [ha0, hb1] at hab
          exact h01 hab
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, ?_⟩
        have haeq : a = (hpar b hb).choose := (hpar b hb).choose_spec.2 a ⟨hlt, hab⟩
        apply Subtype.ext
        simp only [edgeMk_val, ← haeq]
      · have ha : 2 ≤ a.val := by
          by_contra h
          have ha1 : a = ⟨1, by omega⟩ := by ext; change a.val = 1; omega
          have hb0 : b = ⟨0, by omega⟩ := by ext; change b.val = 0; omega
          rw [ha1, hb0] at hab
          exact h01 hab.symm
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, ?_⟩
        have hbeq : b = (hpar a ha).choose := (hpar a ha).choose_spec.2 b ⟨hgt, hab.symm⟩
        apply Subtype.ext
        simp only [edgeMk_val, ← hbeq, Sym2.eq_swap]

/-- For `n ≥ 3`, every increasing two-component forest is nonempty and disconnected, hence its edge
set belongs to `disconnectedGraphComplex n`. -/
theorem edgesOfGraph_mem_disconnectedGraphComplex_of_isIncreasingTwoForest {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsIncreasingTwoForest (by omega : 2 ≤ n) G) :
    edgesOfGraph G ∈ disconnectedGraphComplex n := by
  rw [mem_disconnectedGraphComplex_iff, graphOfEdges_edgesOfGraph]
  have hcard := edgesOfGraph_card_of_isIncreasingTwoForest (by omega : 2 ≤ n) hG
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  rw [connected_iff_numComponents_eq_one, hG.2.1]
  omega

private theorem prod_range_ge_two_eq_factorial : ∀ n : ℕ, 2 ≤ n →
    ∏ v ∈ Finset.univ.filter (fun v : Fin n ↦ 2 ≤ v.val), v.val = (n - 1).factorial := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have hempty : Finset.univ.filter (fun v : Fin 2 ↦ 2 ≤ v.val) = ∅ := by
        ext v; simp; omega
      rw [hempty]
      simp
    · have hm2 : 2 ≤ m := by omega
      have hlast : (Fin.last m : Fin (m + 1)) ∈
          Finset.univ.filter (fun v : Fin (m + 1) ↦ 2 ≤ v.val) := by
        simp; omega
      rw [← Finset.mul_prod_erase _ _ hlast]
      have herase : (Finset.univ.filter (fun v : Fin (m + 1) ↦ 2 ≤ v.val)).erase (Fin.last m) =
          (Finset.univ.filter (fun v : Fin m ↦ 2 ≤ v.val)).map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨hne, hx2⟩
          have hxlt : x.val < m := by
            have := x.isLt
            have : x.val ≠ m := fun h ↦ hne (Fin.ext h)
            omega
          exact ⟨⟨x.val, hxlt⟩, hx2, Fin.ext rfl⟩
        · rintro ⟨y, hy2, rfl⟩
          exact ⟨Fin.castSucc_ne_last y, hy2⟩
      rw [herase, Finset.prod_map]
      simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last]
      rw [ih hm2]
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [Nat.add_sub_cancel, hm_eq, Nat.factorial_succ, ← hm_eq]

/-- There are `(n - 1)!` increasing two-component forests on `Fin n` (`2 ≤ n`). -/
theorem card_increasingTwoForest {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {G : SimpleGraph (Fin n) // IsIncreasingTwoForest hn G} = (n - 1).factorial := by
  classical
  let _ : Fintype {G : SimpleGraph (Fin n) // IsIncreasingTwoForest hn G} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (increasingTwoForestEquivParent hn),
    Fintype.card_pi]
  have hcard_fiber (v : {v : Fin n // 2 ≤ v.val}) :
      Fintype.card {u : Fin n // u.val < v.1.val} = v.1.val := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter (fun u : Fin n ↦ u.val < v.1.val)).card =
        (Finset.range v.1.val).card := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h
        exact Fin.ext h
      · intro k hk
        have hkv : k < v.1.val := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_trans hkv v.1.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv⟩, rfl⟩
    rw [hbij, Finset.card_range]
  simp_rw [hcard_fiber]
  rw [← Finset.prod_subtype (Finset.univ.filter (fun v : Fin n ↦ 2 ≤ v.val))
    (fun v ↦ by simp)]
  exact prod_range_ge_two_eq_factorial n hn

end Papers.arxiv_2305_08086
