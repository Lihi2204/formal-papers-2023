module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik D. Demaine, Yael Kirkpatrick, Rebecca
   Lin, "Graph Threading", arXiv:2309.10122, https://arxiv.org/abs/2309.10122, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.38. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10122.DoubleThreading
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Threading: Size Bounds for Algorithm 2 and de Caen's Inequality

Formalization of the running-time size analysis in Section 5.2 of *Graph Threading*
(Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`, `main.tex:776–779`):

- **Exact vertex and edge counts of `G'`** (`card_doubleVert_eq`,
  `card_edgeFinset_doubleGraph_eq_general`, `card_edgeFinset_doubleGraph_eq`,
  `card_edgeFinset_doubleGraph_le`): `|V(G')| = 4m` and
  `|E(G')| = m + n + ∑_{v ∈ V} d(v)^2` whenever `δ(G) ≥ 2`.
- **De Caen's inequality (`DECAEN1998245`, `main.tex:777`)** (`sum_sq_degree_le_deCaen`,
  `card_edgeFinset_doubleGraph_le_deCaen`,
  `card_edgeFinset_doubleGraph_le_two_mul_verts_mul_edges`): self-contained proof via the exact
  vertex-deletion recursion `∑_v S(G - v) = (n - 4) S(G)` that
  `∑_{v ∈ V} d(v)^2 ≤ m (2m / (n - 1) + n - 2)` for `n ≥ 2`, yielding `|E(G')| ≤ 2nm`.
-/

public section

namespace Papers.arxiv_2309_10122

section DoubleGraphSize

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Exact vertex count of `G'` in Algorithm 2 (`main.tex:777, 781`): `|V(G')| = 4m`. -/
theorem card_doubleVert_eq :
    Fintype.card (DoubleVert G) = 4 * G.edgeFinset.card := by
  rw [Fintype.card_congr (doubleVertEquiv G), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sigma]
  have hpos : ∀ v : V, Fintype.card {u : V // G.Adj v u} = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p _ ↦ (SimpleGraph.mem_neighborFinset G v p.1).2 p.2)
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
    intro u hu
    exact ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩
  simp only [Fintype.card_fin, hpos]
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

/-- Exact edge count of `G'` in Algorithm 2 (`main.tex:777`):
`|E(G')| = m + #{v | d(v) ≥ 2} + ∑_{v ∈ V} d(v)^2`. -/
theorem card_edgeFinset_doubleGraph_eq_general :
    (doubleGraph G).edgeFinset.card =
      G.edgeFinset.card + (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v).card +
        ∑ v : V, (G.degree v) ^ 2 := by
  classical
  have hhand := (doubleGraph G).sum_degrees_eq_twice_card_edges
  -- Compute the degree of each `pos` vertex: `1 + d(v)`.
  have hdeg_pos : ∀ (v u : V) (h : G.Adj v u),
      (doubleGraph G).degree (.pos v u h) = 1 + G.degree v := by
    intro v u h
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let S := (doubleGraph G).neighborFinset (.pos v u h)
    let T : Finset (DoubleVert G) :=
      insert (.pos u v h.symm) (Finset.univ.image fun i : Fin (G.degree v) ↦ .neg v i)
    have hEq : S = T := by
      ext w
      simp only [S, T, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      cases w with
      | neg v' i =>
        rw [(doubleGraph G).adj_comm, doubleGraph_adj_neg_pos]
        constructor
        · rintro rfl; exact Or.inr ⟨i, rfl⟩
        · rintro (hbad | ⟨j, hEq⟩)
          · cases hbad
          · cases hEq; rfl
      | pos v' u' h' =>
        rw [doubleGraph_adj_pos_pos]
        constructor
        · rintro ⟨rfl, rfl⟩; exact Or.inl rfl
        · rintro (hEq | ⟨_, hbad⟩)
          · cases hEq; exact ⟨rfl, rfl⟩
          · cases hbad
    change S.card = 1 + G.degree v
    rw [hEq, Finset.card_insert_of_notMem]
    · rw [Finset.card_image_of_injective _ (fun i₁ i₂ hEq ↦ by cases hEq; rfl),
        Finset.card_univ, Fintype.card_fin]
      omega
    · simp
  -- Compute the degree of each `neg` vertex: `d(v)` plus `1` if `d(v) ≥ 2` and `i ∈ {0, 1}`.
  have hdeg_neg : ∀ (v : V) (i : Fin (G.degree v)),
      (doubleGraph G).degree (.neg v i) =
        G.degree v + if 2 ≤ G.degree v ∧ (i.val = 0 ∨ i.val = 1) then 1 else 0 := by
    intro v i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let PosImg : Finset (DoubleVert G) :=
      Finset.univ.image fun p : {u : V // G.Adj v u} ↦ .pos v p.1 p.2
    have hPosImg_card : PosImg.card = G.degree v := by
      rw [Finset.card_image_of_injective _ (fun p₁ p₂ hEq ↦ Subtype.ext (by injection hEq)),
        Finset.card_univ]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p _ ↦ (SimpleGraph.mem_neighborFinset G v p.1).2 p.2)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
      intro u hu
      exact ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩
    by_cases hcond : 2 ≤ G.degree v ∧ (i.val = 0 ∨ i.val = 1)
    · have hite : (if 2 ≤ G.degree v ∧ (i.val = 0 ∨ i.val = 1) then 1 else 0) = 1 := by
        simp [hcond]
      rw [hite]
      let mateIdx : Fin (G.degree v) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hEq : (doubleGraph G).neighborFinset (.neg v i) = insert (.neg v mateIdx) PosImg := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, PosImg, Finset.mem_image,
          Finset.mem_univ, true_and]
        cases w with
        | neg v' j =>
          rw [doubleGraph_adj_neg_neg]
          constructor
          · rintro ⟨rfl, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
            · left; congr 1; ext; simp [mateIdx, h0, h1]
            · left; congr 1; ext; simp [mateIdx, h1, h0]
          · rintro (hEq | ⟨_, hbad⟩)
            · cases hEq
              refine ⟨rfl, ?_⟩
              rcases hcond.2 with h0 | h1
              · exact Or.inl ⟨h0, by simp [mateIdx, h0]⟩
              · exact Or.inr ⟨h1, by simp [mateIdx, h1]⟩
            · cases hbad
        | pos v' u' h' =>
          rw [doubleGraph_adj_neg_pos]
          constructor
          · rintro rfl; exact Or.inr ⟨⟨u', h'⟩, rfl⟩
          · rintro (hbad | ⟨p, hEq⟩)
            · cases hbad
            · cases hEq; rfl
      rw [hEq, Finset.card_insert_of_notMem (by simp [PosImg]), hPosImg_card]
    · simp only [hcond, ↓reduceIte, add_zero]
      have hEq : (doubleGraph G).neighborFinset (.neg v i) = PosImg := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, PosImg, Finset.mem_image, Finset.mem_univ,
          true_and]
        cases w with
        | neg v' j =>
          rw [doubleGraph_adj_neg_neg]
          constructor
          · rintro ⟨rfl, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
            · exfalso; exact hcond ⟨by have := j.isLt; omega, Or.inl h0⟩
            · exfalso; exact hcond ⟨by have := i.isLt; omega, Or.inr h1⟩
          · rintro ⟨_, hbad⟩; cases hbad
        | pos v' u' h' =>
          rw [doubleGraph_adj_neg_pos]
          constructor
          · rintro rfl; exact ⟨⟨u', h'⟩, rfl⟩
          · rintro ⟨p, hEq⟩; cases hEq; rfl
      rw [hEq, hPosImg_card]
  -- Sum all degrees via `doubleVertEquiv G`.
  have hsum_deg : ∑ w : DoubleVert G, (doubleGraph G).degree w =
      2 * G.edgeFinset.card +
        2 * (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v).card +
        2 * ∑ v : V, (G.degree v) ^ 2 := by
    rw [← (doubleVertEquiv G).symm.sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sigma, Fintype.sum_sigma]
    have hsum_neg : ∑ v : V, ∑ i : Fin (G.degree v),
        (doubleGraph G).degree ((doubleVertEquiv G).symm (Sum.inl ⟨v, i⟩)) =
        ∑ v : V, (G.degree v) ^ 2 +
          2 * (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v).card := by
      have hper : ∀ v : V,
          ∑ i : Fin (G.degree v), (doubleGraph G).degree (.neg v i) =
            (G.degree v) ^ 2 + if 2 ≤ G.degree v then 2 else 0 := by
        intro v
        simp only [hdeg_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, sq]
        congr 1
        by_cases h2 : 2 ≤ G.degree v
        · simp only [h2, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
            smul_eq_mul, mul_one]
          have hset : (Finset.univ.filter fun i : Fin (G.degree v) ↦ i.val = 0 ∨ i.val = 1) =
              {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
          rw [hset, Finset.card_pair (fun hEq ↦ by have := congrArg Fin.val hEq; simp at this)]
        · simp only [h2, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hrew : ∑ v : V, ∑ i : Fin (G.degree v),
            (doubleGraph G).degree ((doubleVertEquiv G).symm (Sum.inl ⟨v, i⟩)) =
          ∑ v : V, ∑ i : Fin (G.degree v), (doubleGraph G).degree (.neg v i) :=
        Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [doubleVertEquiv_symm_inl]
      rw [hrew]
      simp only [hper, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_pos : ∑ v : V, ∑ p : {u : V // G.Adj v u},
        (doubleGraph G).degree ((doubleVertEquiv G).symm (Sum.inr ⟨v, p⟩)) =
        2 * G.edgeFinset.card + ∑ v : V, (G.degree v) ^ 2 := by
      have hcard_pos : ∀ v : V, Fintype.card {u : V // G.Adj v u} = G.degree v := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ ↦ p.1)
          (fun p _ ↦ (SimpleGraph.mem_neighborFinset G v p.1).2 p.2)
          (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
        intro u hu
        exact ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩
      have hper : ∀ v : V,
          ∑ p : {u : V // G.Adj v u}, (doubleGraph G).degree (.pos v p.1 p.2) =
            G.degree v + (G.degree v) ^ 2 := by
        intro v
        simp only [hdeg_pos, Finset.sum_const, Finset.card_univ, hcard_pos v, smul_eq_mul]
        ring
      have hrew : ∑ v : V, ∑ p : {u : V // G.Adj v u},
            (doubleGraph G).degree ((doubleVertEquiv G).symm (Sum.inr ⟨v, p⟩)) =
          ∑ v : V, ∑ p : {u : V // G.Adj v u}, (doubleGraph G).degree (.pos v p.1 p.2) :=
        Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun p _ ↦ by
          rw [doubleVertEquiv_symm_inr]
      rw [hrew]
      simp only [hper, Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
    rw [hsum_neg, hsum_pos]
    omega
  omega

/-- Exact edge count of `G'` in Algorithm 2 (`main.tex:777`) when `δ(G) ≥ 2`:
`|E(G')| = m + n + ∑_{v ∈ V} d(v)^2`. -/
theorem card_edgeFinset_doubleGraph_eq (hmin : ∀ v : V, 2 ≤ G.degree v) :
    (doubleGraph G).edgeFinset.card =
      G.edgeFinset.card + Fintype.card V + ∑ v : V, (G.degree v) ^ 2 := by
  rw [card_edgeFinset_doubleGraph_eq_general]
  have hfilt : (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v) = Finset.univ := by
    ext v; simp [hmin v]
  rw [hfilt, Finset.card_univ]

/-- Unconditional upper bound `|E(G')| ≤ m + n + ∑_{v ∈ V} d(v)^2`. -/
theorem card_edgeFinset_doubleGraph_le :
    (doubleGraph G).edgeFinset.card ≤
      G.edgeFinset.card + Fintype.card V + ∑ v : V, (G.degree v) ^ 2 := by
  rw [card_edgeFinset_doubleGraph_eq_general]
  have hle : (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v).card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using
      Finset.card_le_card (Finset.filter_subset (fun v : V ↦ 2 ≤ G.degree v) Finset.univ)
  omega

end DoubleGraphSize

section DeCaenInequality

/-- Integer slack for de Caen's inequality (`DECAEN1998245`):
`2m^2 + m(n - 1)(n - 2) - (n - 1) ∑_v d(v)^2 ≥ 0`. -/
private def deCaenSlack {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  let n : ℤ := Fintype.card V
  let m : ℤ := G.edgeFinset.card
  let M1 : ℤ := ∑ v : V, (G.degree v : ℤ) ^ 2
  2 * m ^ 2 + m * (n - 1) * (n - 2) - (n - 1) * M1

private lemma deCaen_fin2_bool (e01 : Bool) :
    let b (x : Bool) : ℕ := if x then 1 else 0
    let d0 := b e01
    let d1 := b e01
    let m := b e01
    1 * (d0 ^ 2 + d1 ^ 2) ≤ 2 * m ^ 2 + 0 * m := by
  cases e01 <;> decide

private lemma deCaen_fin3_bool (e01 e02 e12 : Bool) :
    let b (x : Bool) : ℕ := if x then 1 else 0
    let d0 := b e01 + b e02
    let d1 := b e01 + b e12
    let d2 := b e02 + b e12
    let m := b e01 + b e02 + b e12
    2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) ≤ 2 * m ^ 2 + 2 * m := by
  cases e01 <;> cases e02 <;> cases e12 <;> decide

private lemma deCaen_fin4_bool (e01 e02 e03 e12 e13 e23 : Bool) :
    let b (x : Bool) : ℕ := if x then 1 else 0
    let d0 := b e01 + b e02 + b e03
    let d1 := b e01 + b e12 + b e13
    let d2 := b e02 + b e12 + b e23
    let d3 := b e03 + b e13 + b e23
    let m := b e01 + b e02 + b e03 + b e12 + b e13 + b e23
    3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) ≤ 2 * m ^ 2 + 6 * m := by
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> decide

private lemma deCaenSlack_congr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (e : V ≃ W) (he : ∀ u v : V, G.Adj u v ↔ H.Adj (e u) (e v)) :
    deCaenSlack G = deCaenSlack H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
  have hdeg : ∀ v : V, H.degree (e v) = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
    · intro w hw
      have hH : H.Adj (e v) w := (SimpleGraph.mem_neighborFinset H (e v) w).1 hw
      have hG : G.Adj v (e.symm w) := (he v (e.symm w)).2 (by simpa using hH)
      exact (SimpleGraph.mem_neighborFinset G v (e.symm w)).2 hG
    · intro w₁ _ w₂ _ hEq; exact e.symm.injective hEq
    · intro u hu
      have hG : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).1 hu
      exact ⟨e u, (SimpleGraph.mem_neighborFinset H (e v) (e u)).2 ((he v u).1 hG),
        e.symm_apply_apply u⟩
  have hsum_deg : ∑ v : V, G.degree v = ∑ w : W, H.degree w := by
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun v _ ↦ (hdeg v).symm
  have hsum_sq : ∑ v : V, (G.degree v : ℤ) ^ 2 = ∑ w : W, (H.degree w : ℤ) ^ 2 := by
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hdeg v]
  have hm : G.edgeFinset.card = H.edgeFinset.card := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 := H.sum_degrees_eq_twice_card_edges
    omega
  simp only [deCaenSlack, hcard, hm, hsum_sq]

private lemma degree_eq_sum_decide {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (i : Fin n) :
    H.degree i = ∑ j : Fin n, if decide (H.Adj i j) then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  simp only [decide_eq_true_eq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext j
  simp [SimpleGraph.mem_neighborFinset]

private lemma deCaenSlack_nonneg_fin2 (H : SimpleGraph (Fin 2)) [DecidableRel H.Adj] :
    0 ≤ deCaenSlack H := by
  have hd : ∀ i : Fin 2, H.degree i = ∑ j : Fin 2, if decide (H.Adj i j) then 1 else 0 :=
    degree_eq_sum_decide H
  have h00 : decide (H.Adj 0 0) = false := decide_eq_false (H.loopless.irrefl 0)
  have h11 : decide (H.Adj 1 1) = false := decide_eq_false (H.loopless.irrefl 1)
  have h10 : decide (H.Adj 1 0) = decide (H.Adj 0 1) := by
    simp [SimpleGraph.adj_comm]
  have hd0 : H.degree 0 = if decide (H.Adj 0 1) then 1 else 0 := by
    rw [hd 0, Fin.sum_univ_two, h00]; simp
  have hd1 : H.degree 1 = if decide (H.Adj 0 1) then 1 else 0 := by
    rw [hd 1, Fin.sum_univ_two, h11, h10]; simp
  have hm : H.edgeFinset.card = if decide (H.Adj 0 1) then 1 else 0 := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_two, hd0, hd1] at hhand
    omega
  have hle := deCaen_fin2_bool (decide (H.Adj 0 1))
  dsimp only [deCaenSlack]
  rw [Fintype.card_fin, Fin.sum_univ_two, hd0, hd1, hm]
  zify at hle ⊢
  linarith

private lemma deCaenSlack_nonneg_fin3 (H : SimpleGraph (Fin 3)) [DecidableRel H.Adj] :
    0 ≤ deCaenSlack H := by
  have hd : ∀ i : Fin 3, H.degree i = ∑ j : Fin 3, if decide (H.Adj i j) then 1 else 0 :=
    degree_eq_sum_decide H
  have h00 : decide (H.Adj 0 0) = false := decide_eq_false (H.loopless.irrefl 0)
  have h11 : decide (H.Adj 1 1) = false := decide_eq_false (H.loopless.irrefl 1)
  have h22 : decide (H.Adj 2 2) = false := decide_eq_false (H.loopless.irrefl 2)
  have h10 : decide (H.Adj 1 0) = decide (H.Adj 0 1) := by simp [SimpleGraph.adj_comm]
  have h20 : decide (H.Adj 2 0) = decide (H.Adj 0 2) := by simp [SimpleGraph.adj_comm]
  have h21 : decide (H.Adj 2 1) = decide (H.Adj 1 2) := by simp [SimpleGraph.adj_comm]
  set b01 : ℕ := if decide (H.Adj 0 1) then 1 else 0
  set b02 : ℕ := if decide (H.Adj 0 2) then 1 else 0
  set b12 : ℕ := if decide (H.Adj 1 2) then 1 else 0
  have hd0 : H.degree 0 = b01 + b02 := by
    rw [hd 0, Fin.sum_univ_three, h00]; simp [b01, b02]
  have hd1 : H.degree 1 = b01 + b12 := by
    rw [hd 1, Fin.sum_univ_three, h10, h11]; simp [b01, b12]
  have hd2 : H.degree 2 = b02 + b12 := by
    rw [hd 2, Fin.sum_univ_three, h20, h21, h22]; simp [b02, b12]
  have hm : H.edgeFinset.card = b01 + b02 + b12 := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_three, hd0, hd1, hd2] at hhand
    omega
  have hle : 2 * ((b01 + b02) ^ 2 + (b01 + b12) ^ 2 + (b02 + b12) ^ 2) ≤
      2 * (b01 + b02 + b12) ^ 2 + 2 * (b01 + b02 + b12) :=
    deCaen_fin3_bool (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 1 2))
  dsimp only [deCaenSlack]
  rw [Fintype.card_fin, Fin.sum_univ_three, hd0, hd1, hd2, hm]
  push_cast at hle ⊢
  have hle' : (2 : ℤ) * (((b01 : ℤ) + b02) ^ 2 + ((b01 : ℤ) + b12) ^ 2 +
      ((b02 : ℤ) + b12) ^ 2) ≤
      2 * ((b01 : ℤ) + b02 + b12) ^ 2 + 2 * ((b01 : ℤ) + b02 + b12) := by
    exact_mod_cast hle
  linarith

private lemma deCaenSlack_nonneg_fin4 (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj] :
    0 ≤ deCaenSlack H := by
  have hd : ∀ i : Fin 4, H.degree i = ∑ j : Fin 4, if decide (H.Adj i j) then 1 else 0 :=
    degree_eq_sum_decide H
  have h00 : decide (H.Adj 0 0) = false := decide_eq_false (H.loopless.irrefl 0)
  have h11 : decide (H.Adj 1 1) = false := decide_eq_false (H.loopless.irrefl 1)
  have h22 : decide (H.Adj 2 2) = false := decide_eq_false (H.loopless.irrefl 2)
  have h33 : decide (H.Adj 3 3) = false := decide_eq_false (H.loopless.irrefl 3)
  have h10 : decide (H.Adj 1 0) = decide (H.Adj 0 1) := by simp [SimpleGraph.adj_comm]
  have h20 : decide (H.Adj 2 0) = decide (H.Adj 0 2) := by simp [SimpleGraph.adj_comm]
  have h30 : decide (H.Adj 3 0) = decide (H.Adj 0 3) := by simp [SimpleGraph.adj_comm]
  have h21 : decide (H.Adj 2 1) = decide (H.Adj 1 2) := by simp [SimpleGraph.adj_comm]
  have h31 : decide (H.Adj 3 1) = decide (H.Adj 1 3) := by simp [SimpleGraph.adj_comm]
  have h32 : decide (H.Adj 3 2) = decide (H.Adj 2 3) := by simp [SimpleGraph.adj_comm]
  set b01 : ℕ := if decide (H.Adj 0 1) then 1 else 0
  set b02 : ℕ := if decide (H.Adj 0 2) then 1 else 0
  set b03 : ℕ := if decide (H.Adj 0 3) then 1 else 0
  set b12 : ℕ := if decide (H.Adj 1 2) then 1 else 0
  set b13 : ℕ := if decide (H.Adj 1 3) then 1 else 0
  set b23 : ℕ := if decide (H.Adj 2 3) then 1 else 0
  have hd0 : H.degree 0 = b01 + b02 + b03 := by
    rw [hd 0, Fin.sum_univ_four, h00]; simp [b01, b02, b03, add_assoc]
  have hd1 : H.degree 1 = b01 + b12 + b13 := by
    rw [hd 1, Fin.sum_univ_four, h10, h11]; simp [b01, b12, b13, add_assoc]
  have hd2 : H.degree 2 = b02 + b12 + b23 := by
    rw [hd 2, Fin.sum_univ_four, h20, h21, h22]; simp [b02, b12, b23, add_assoc]
  have hd3 : H.degree 3 = b03 + b13 + b23 := by
    rw [hd 3, Fin.sum_univ_four, h30, h31, h32, h33]; simp [b03, b13, b23, add_assoc]
  have hm : H.edgeFinset.card = b01 + b02 + b03 + b12 + b13 + b23 := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3] at hhand
    omega
  have hle : 3 * ((b01 + b02 + b03) ^ 2 + (b01 + b12 + b13) ^ 2 +
        (b02 + b12 + b23) ^ 2 + (b03 + b13 + b23) ^ 2) ≤
      2 * (b01 + b02 + b03 + b12 + b13 + b23) ^ 2 +
        6 * (b01 + b02 + b03 + b12 + b13 + b23) :=
    deCaen_fin4_bool (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3))
      (decide (H.Adj 1 2)) (decide (H.Adj 1 3)) (decide (H.Adj 2 3))
  dsimp only [deCaenSlack]
  rw [Fintype.card_fin, Fin.sum_univ_four, hd0, hd1, hd2, hd3, hm]
  push_cast at hle ⊢
  have hle' : (3 : ℤ) * (((b01 : ℤ) + b02 + b03) ^ 2 + ((b01 : ℤ) + b12 + b13) ^ 2 +
        ((b02 : ℤ) + b12 + b23) ^ 2 + ((b03 : ℤ) + b13 + b23) ^ 2) ≤
      2 * ((b01 : ℤ) + b02 + b03 + b12 + b13 + b23) ^ 2 +
        6 * ((b01 : ℤ) + b02 + b03 + b12 + b13 + b23) := by
    exact_mod_cast hle
  linarith

/-- Vertex-deletion recursion for `deCaenSlack`:
`∑_{v ∈ V} deCaenSlack (G - v) = (n - 4) * deCaenSlack G`. -/
private lemma sum_deCaenSlack_deleteVert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, deCaenSlack (G.induce {u : V | u ≠ v}) =
      ((Fintype.card V : ℤ) - 4) * deCaenSlack G := by
  classical
  -- Degree, edge count, and Zagreb index `M1` of `G - v`.
  have hdeg_del : ∀ (v : V) (u : {u : V // u ≠ v}),
      (G.induce {w : V | w ≠ v}).degree u =
        G.degree u.1 - if G.Adj u.1 v then 1 else 0 := by
    intro v u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : ((G.induce {w : V | w ≠ v}).neighborFinset u).card =
        ((G.neighborFinset u.1).erase v).card := by
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
      · intro w hw
        have hadj : G.Adj u.1 w.1 :=
          (SimpleGraph.mem_neighborFinset (G.induce {x : V | x ≠ v}) u w).1 hw
        exact Finset.mem_erase.2 ⟨w.2, (SimpleGraph.mem_neighborFinset G u.1 w.1).2 hadj⟩
      · intro b hb
        rcases Finset.mem_erase.1 hb with ⟨hbv, hnb⟩
        have hadj : G.Adj u.1 b := (SimpleGraph.mem_neighborFinset G u.1 b).1 hnb
        exact ⟨⟨b, hbv⟩,
          (SimpleGraph.mem_neighborFinset (G.induce {x : V | x ≠ v}) u ⟨b, hbv⟩).2 hadj, rfl⟩
    rw [hbij]
    by_cases huv : G.Adj u.1 v
    · simp only [huv, ↓reduceIte]
      exact Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u.1 v).2 huv)
    · simp only [huv, ↓reduceIte, Nat.sub_zero]
      rw [Finset.erase_eq_of_notMem]
      simpa [SimpleGraph.mem_neighborFinset] using huv
  have hcard_del : ∀ v : V, Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
    intro v
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hcard_pos : ∀ _v : V, 1 ≤ Fintype.card V := fun v ↦ Fintype.card_pos_iff.2 ⟨v⟩
  have hdeg_del_int : ∀ (v : V) (u : {u : V // u ≠ v}),
      ((G.induce {w : V | w ≠ v}).degree u : ℤ) =
        (G.degree u.1 : ℤ) - if G.Adj u.1 v then 1 else 0 := by
    intro v u
    rw [hdeg_del v u]
    by_cases huv : G.Adj u.1 v
    · have hpos : 1 ≤ G.degree u.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨v, (SimpleGraph.mem_neighborFinset G u.1 v).2 huv⟩
      simp only [huv, ↓reduceIte]
      omega
    · simp [huv]
  have hm_del : ∀ v : V,
      ((G.induce {w : V | w ≠ v}).edgeFinset.card : ℤ) =
        (G.edgeFinset.card : ℤ) - (G.degree v : ℤ) := by
    intro v
    have h1 := (G.induce {w : V | w ≠ v}).sum_degrees_eq_twice_card_edges
    have h2 := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ u : {w : V // w ≠ v}, ((G.induce {w : V | w ≠ v}).degree u : ℤ) =
        (∑ w : V, (G.degree w : ℤ)) - 2 * (G.degree v : ℤ) := by
      have hsub : ∑ u : {w : V // w ≠ v}, ((G.induce {w : V | w ≠ v}).degree u : ℤ) =
          ∑ u : {w : V // w ≠ v}, ((G.degree u.1 : ℤ) - if G.Adj u.1 v then 1 else 0) :=
        Finset.sum_congr rfl fun u _ ↦ hdeg_del_int v u
      rw [hsub, Finset.sum_sub_distrib]
      have hA : ∑ u : {w : V // w ≠ v}, (G.degree u.1 : ℤ) =
          (∑ w : V, (G.degree w : ℤ)) - (G.degree v : ℤ) := by
        have htot := Finset.add_sum_erase Finset.univ (fun w : V ↦ (G.degree w : ℤ))
          (Finset.mem_univ v)
        have hbij : ∑ u : {w : V // w ≠ v}, (G.degree u.1 : ℤ) =
            ∑ w ∈ Finset.univ.erase v, (G.degree w : ℤ) :=
          Finset.sum_bij (fun u _ ↦ u.1)
            (fun u _ ↦ Finset.mem_erase.2 ⟨u.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
            (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.1 hw).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        linarith
      have hB : ∑ u : {w : V // w ≠ v}, (if G.Adj u.1 v then (1 : ℤ) else 0) =
          (G.degree v : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        norm_cast
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
        · intro u hu
          exact (SimpleGraph.mem_neighborFinset G v u.1).2 (Finset.mem_filter.1 hu).2.symm
        · intro w hw
          have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 hw
          exact ⟨⟨w, (G.ne_of_adj hvw).symm⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw.symm⟩, rfl⟩
      linarith
    have h1' : (∑ u : {w : V // w ≠ v}, ((G.induce {w : V | w ≠ v}).degree u : ℤ)) =
        2 * ((G.induce {w : V | w ≠ v}).edgeFinset.card : ℤ) := by exact_mod_cast h1
    have h2' : (∑ w : V, (G.degree w : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by exact_mod_cast h2
    linarith
  have hM1_del : ∀ v : V,
      (∑ u : {w : V // w ≠ v}, ((G.induce {w : V | w ≠ v}).degree u : ℤ) ^ 2) =
        (∑ w : V, (G.degree w : ℤ) ^ 2) - (G.degree v : ℤ) ^ 2 -
          2 * (∑ w ∈ G.neighborFinset v, (G.degree w : ℤ)) + (G.degree v : ℤ) := by
    intro v
    have hsq : ∀ u : {w : V // w ≠ v},
        ((G.induce {w : V | w ≠ v}).degree u : ℤ) ^ 2 =
          (G.degree u.1 : ℤ) ^ 2 -
            (if G.Adj u.1 v then 2 * (G.degree u.1 : ℤ) else 0) +
            (if G.Adj u.1 v then (1 : ℤ) else 0) := by
      intro u
      rw [hdeg_del_int v u]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun u _ ↦ hsq u, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : ∑ u : {w : V // w ≠ v}, (G.degree u.1 : ℤ) ^ 2 =
        (∑ w : V, (G.degree w : ℤ) ^ 2) - (G.degree v : ℤ) ^ 2 := by
      have htot := Finset.add_sum_erase Finset.univ (fun w : V ↦ (G.degree w : ℤ) ^ 2)
        (Finset.mem_univ v)
      have hbij : ∑ u : {w : V // w ≠ v}, (G.degree u.1 : ℤ) ^ 2 =
          ∑ w ∈ Finset.univ.erase v, (G.degree w : ℤ) ^ 2 :=
        Finset.sum_bij (fun u _ ↦ u.1)
          (fun u _ ↦ Finset.mem_erase.2 ⟨u.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
          (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.1 hw).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      linarith
    have hB : ∑ u : {w : V // w ≠ v}, (if G.Adj u.1 v then 2 * (G.degree u.1 : ℤ) else 0) =
        2 * ∑ w ∈ G.neighborFinset v, (G.degree w : ℤ) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun (u : {w : V // w ≠ v}) _ ↦ u.1) ?_
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_ ?_
      · intro u hu
        exact (SimpleGraph.mem_neighborFinset G v u.1).2 (Finset.mem_filter.1 hu).2.symm
      · intro w hw
        have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 hw
        exact ⟨⟨w, (G.ne_of_adj hvw).symm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw.symm⟩, rfl⟩
      · intro _ _; rfl
    have hC : ∑ u : {w : V // w ≠ v}, (if G.Adj u.1 v then (1 : ℤ) else 0) = (G.degree v : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
      · intro u hu
        exact (SimpleGraph.mem_neighborFinset G v u.1).2 (Finset.mem_filter.1 hu).2.symm
      · intro w hw
        have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 hw
        exact ⟨⟨w, (G.ne_of_adj hvw).symm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw.symm⟩, rfl⟩
    linarith
  -- Sum the three identities over `v : V`.
  set n : ℤ := (Fintype.card V : ℤ)
  set m : ℤ := (G.edgeFinset.card : ℤ)
  set M1 : ℤ := ∑ v : V, (G.degree v : ℤ) ^ 2
  have hsum_deg : ∑ v : V, (G.degree v : ℤ) = 2 * m := by
    dsimp only [m]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsum_nbhd : ∑ v : V, ∑ w ∈ G.neighborFinset v, (G.degree w : ℤ) = M1 := by
    calc
      ∑ v : V, ∑ w ∈ G.neighborFinset v, (G.degree w : ℤ)
        = ∑ v : V, ∑ w : V, if G.Adj v w then (G.degree w : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ w : V, ∑ v : V, if G.Adj v w then (G.degree w : ℤ) else 0 := Finset.sum_comm
      _ = ∑ w : V, (G.degree w : ℤ) ^ 2 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter fun v : V ↦ G.Adj v w).card = G.degree w := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          rw [hcard]; ring
  have hterm : ∀ v : V, deCaenSlack (G.induce {u : V | u ≠ v}) =
      2 * (m - (G.degree v : ℤ)) ^ 2 +
        (m - (G.degree v : ℤ)) * (n - 2) * (n - 3) -
        (n - 2) * (M1 - (G.degree v : ℤ) ^ 2 -
          2 * (∑ w ∈ G.neighborFinset v, (G.degree w : ℤ)) + (G.degree v : ℤ)) := by
    intro v
    dsimp only [deCaenSlack]
    have hnv : (Fintype.card ↑{u : V | u ≠ v} : ℤ) = n - 1 := by
      have hp := hcard_pos v
      have hc : Fintype.card ↑{u : V | u ≠ v} = Fintype.card V - 1 := hcard_del v
      dsimp only [n]
      omega
    have hM1v :
        (∑ u : ↑{u : V | u ≠ v}, ((G.induce {u : V | u ≠ v}).degree u : ℤ) ^ 2) =
          M1 - (G.degree v : ℤ) ^ 2 -
            2 * (∑ w ∈ G.neighborFinset v, (G.degree w : ℤ)) + (G.degree v : ℤ) :=
      hM1_del v
    rw [hnv, hm_del v, hM1v]
    ring
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
  -- Expand the sum over `v : V` into polynomials in `n, m, M1`.
  have hsum_const : ∀ c : ℤ, ∑ _v : V, c = n * c := fun c ↦ by
    simp [Finset.sum_const, n]
  have hsum1 : ∑ v : V, (2 * (m - (G.degree v : ℤ)) ^ 2) =
      2 * (n * m ^ 2 - 4 * m ^ 2 + M1) := by
    have : ∀ v : V, 2 * (m - (G.degree v : ℤ)) ^ 2 =
        2 * m ^ 2 - 4 * m * (G.degree v : ℤ) + 2 * (G.degree v : ℤ) ^ 2 := fun v ↦ by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_const,
      ← Finset.mul_sum, hsum_deg]
    change _ + 2 * M1 = _
    ring
  have hsum2 : ∑ v : V, ((m - (G.degree v : ℤ)) * (n - 2) * (n - 3)) =
      (n - 2) * (n - 3) * (n - 2) * m := by
    have : ∀ v : V, (m - (G.degree v : ℤ)) * (n - 2) * (n - 3) =
        m * (n - 2) * (n - 3) - (n - 2) * (n - 3) * (G.degree v : ℤ) := fun v ↦ by ring
    simp only [this, Finset.sum_sub_distrib, hsum_const, ← Finset.mul_sum, hsum_deg]
    ring
  have hsum3 : ∑ v : V,
      ((n - 2) * (M1 - (G.degree v : ℤ) ^ 2 -
        2 * (∑ w ∈ G.neighborFinset v, (G.degree w : ℤ)) + (G.degree v : ℤ))) =
      (n - 2) * ((n - 3) * M1 + 2 * m) := by
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_const, ← Finset.mul_sum,
      hsum_nbhd, hsum_deg]
    change (n - 2) * (n * M1 - M1 - 2 * M1 + 2 * m) = _
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum1, hsum2, hsum3]
  dsimp only [deCaenSlack]
  ring

private lemma deCaenSlack_nonneg_aux : ∀ n : ℕ, 2 ≤ n →
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 0 ≤ deCaenSlack G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ G _ hcard
    classical
    by_cases h2 : n = 2
    · subst h2
      let e := Fintype.equivFinOfCardEq hcard
      let H : SimpleGraph (Fin 2) := SimpleGraph.comap e.symm G
      rw [deCaenSlack_congr G H e (fun u v ↦ by simp [H])]
      exact deCaenSlack_nonneg_fin2 H
    · by_cases h3 : n = 3
      · subst h3
        let e := Fintype.equivFinOfCardEq hcard
        let H : SimpleGraph (Fin 3) := SimpleGraph.comap e.symm G
        rw [deCaenSlack_congr G H e (fun u v ↦ by simp [H])]
        exact deCaenSlack_nonneg_fin3 H
      · by_cases h4 : n = 4
        · subst h4
          let e := Fintype.equivFinOfCardEq hcard
          let H : SimpleGraph (Fin 4) := SimpleGraph.comap e.symm G
          rw [deCaenSlack_congr G H e (fun u v ↦ by simp [H])]
          exact deCaenSlack_nonneg_fin4 H
        · have hge5 : 5 ≤ n := by omega
          have hrec := sum_deCaenSlack_deleteVert G
          have hsum_nonneg : 0 ≤ ∑ v : V, deCaenSlack (G.induce {u : V | u ≠ v}) := by
            refine Finset.sum_nonneg fun v _ ↦ ?_
            have hcv : Fintype.card {u : V // u ≠ v} = n - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
            exact ih (n - 1) (by omega) (by omega) (G.induce {u : V | u ≠ v}) hcv
          rw [hcard] at hrec
          have hpos : (0 : ℤ) < (n : ℤ) - 4 := by omega
          nlinarith

/-- **De Caen's Inequality (`DECAEN1998245`, `main.tex:777`)**: for every finite simple graph `G`
on `n ≥ 2` vertices with `m` edges, `∑_{v ∈ V} d(v)^2 ≤ m (2m / (n - 1) + n - 2)`. -/
theorem sum_sq_degree_le_deCaen {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    (∑ v : V, (G.degree v : ℝ) ^ 2) ≤
      (G.edgeFinset.card : ℝ) *
        (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) +
          ((Fintype.card V : ℝ) - 2)) := by
  have hslack : 0 ≤ deCaenSlack G := deCaenSlack_nonneg_aux (Fintype.card V) hn G rfl
  dsimp only [deCaenSlack] at hslack
  have hslack_real :
      (0 : ℝ) ≤
        2 * (G.edgeFinset.card : ℝ) ^ 2 +
          (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) -
          ((Fintype.card V : ℝ) - 1) * (∑ v : V, (G.degree v : ℝ) ^ 2) := by
    exact_mod_cast hslack
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hne : ((Fintype.card V : ℝ) - 1) ≠ 0 := ne_of_gt hpos
  have hmul :
      ((Fintype.card V : ℝ) - 1) * (∑ v : V, (G.degree v : ℝ) ^ 2) ≤
        ((Fintype.card V : ℝ) - 1) *
          ((G.edgeFinset.card : ℝ) *
            (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) +
              ((Fintype.card V : ℝ) - 2))) := by
    have hrhs :
        ((Fintype.card V : ℝ) - 1) *
          ((G.edgeFinset.card : ℝ) *
            (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) +
              ((Fintype.card V : ℝ) - 2))) =
          2 * (G.edgeFinset.card : ℝ) ^ 2 +
            (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) - 2) := by
      have hdiv : ((Fintype.card V : ℝ) - 1) *
          (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1)) =
          2 * (G.edgeFinset.card : ℝ) := mul_div_cancel₀ _ hne
      calc
        ((Fintype.card V : ℝ) - 1) *
            ((G.edgeFinset.card : ℝ) *
              (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) +
                ((Fintype.card V : ℝ) - 2)))
          = (G.edgeFinset.card : ℝ) *
              (((Fintype.card V : ℝ) - 1) *
                (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1))) +
            (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) - 2) := by ring
        _ = (G.edgeFinset.card : ℝ) * (2 * (G.edgeFinset.card : ℝ)) +
            (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) - 2) := by rw [hdiv]
        _ = 2 * (G.edgeFinset.card : ℝ) ^ 2 +
            (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) - 2) := by ring
    linarith
  exact le_of_mul_le_mul_left hmul hpos

/-- Algorithm 2 edge-count bound via de Caen's inequality (`main.tex:777`). -/
theorem card_edgeFinset_doubleGraph_le_deCaen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    ((doubleGraph G).edgeFinset.card : ℝ) ≤
      (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) +
        (G.edgeFinset.card : ℝ) *
          (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) +
            ((Fintype.card V : ℝ) - 2)) := by
  have h1 : ((doubleGraph G).edgeFinset.card : ℝ) ≤
      (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) + ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    exact_mod_cast card_edgeFinset_doubleGraph_le G
  linarith [sum_sq_degree_le_deCaen G hn]

/-- Asymptotic edge-count bound (`main.tex:777`): for any graph with `δ(G) ≥ 2`, `|E(G')| ≤ 2nm`,
so `|E(G')| = O(nm)`. -/
theorem card_edgeFinset_doubleGraph_le_two_mul_verts_mul_edges {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    (doubleGraph G).edgeFinset.card ≤ 2 * Fintype.card V * G.edgeFinset.card := by
  have hle := card_edgeFinset_doubleGraph_le G
  have hvn : Fintype.card V ≤ G.edgeFinset.card :=
    card_verts_le_card_edges_of_minDegree_two G hmin
  have hsq : ∑ v : V, (G.degree v) ^ 2 ≤ (Fintype.card V - 1) * (2 * G.edgeFinset.card) := by
    calc
      ∑ v : V, (G.degree v) ^ 2
        = ∑ v : V, G.degree v * G.degree v := Finset.sum_congr rfl fun v _ ↦ sq _
      _ ≤ ∑ v : V, (Fintype.card V - 1) * G.degree v := by
          refine Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ ?_
          have hlt := G.degree_lt_card_verts v
          omega
      _ = (Fintype.card V - 1) * ∑ v : V, G.degree v := (Finset.mul_sum ..).symm
      _ = (Fintype.card V - 1) * (2 * G.edgeFinset.card) := by
          rw [G.sum_degrees_eq_twice_card_edges]
  by_cases hn0 : Fintype.card V = 0
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.1 hn0
    have hsum0 : ∑ v : V, G.degree v = 0 := Finset.sum_eq_zero fun v _ ↦ hempty.elim v
    have hsq0 : ∑ v : V, (G.degree v) ^ 2 = 0 := Finset.sum_eq_zero fun v _ ↦ hempty.elim v
    have hm0 : G.edgeFinset.card = 0 := by
      have hhand := G.sum_degrees_eq_twice_card_edges
      omega
    rw [hn0, hm0, hsq0] at hle
    omega
  · have hn1 : 1 ≤ Fintype.card V := by omega
    have hmul : (Fintype.card V - 1) * (2 * G.edgeFinset.card) + 2 * G.edgeFinset.card =
        2 * Fintype.card V * G.edgeFinset.card := by
      zify [hn1]
      ring
    omega

end DeCaenInequality

end Papers.arxiv_2309_10122
