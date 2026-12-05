module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.Minimal

/-!
# Eulerian Tour Builders and Split-Walk Avoidance for $\Gamma(a, b, c, d)$

This auxiliary module provides reusable four-path (`gammaFourWalkUV`) and split-path
(`gammaSplitWalkU`, `gammaSplitWalkV`) Eulerian circuit builders on `gammaGraph a b c d`,
their exact step-index vertex characterizations, and the universal split-walk avoidance lemmas
used in Theorems `a0` and `ba3` of `Papers.arxiv_2304_11021.MinimalBa3`.

## Main declarations

- `Papers.arxiv_2304_11021.gammaFourWalkUV`: 4-path Eulerian tour `.u → .v → .u → .v → .u`.
- `Papers.arxiv_2304_11021.gammaSplitWalkU`,
  `Papers.arxiv_2304_11021.gammaSplitWalkV`: Eulerian tours starting at an internal vertex `s`
  and exiting towards `.u` or `.v` respectively.
- `Papers.arxiv_2304_11021.gammaSplit_avoiding_bipartite`: avoiding pairs at internal vertices in
  the bipartite `a = 0` regime (Theorem `a0`).
- `Papers.arxiv_2304_11021.gammaSplit_avoiding_ba3`: avoiding pairs at internal vertices in the
  `a ≥ 1`, `b ≥ a + 3`, `d < a + b + c + 3` regime (Theorem `ba3`).

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 4, lines 492–588):
supports Theorems `\label{a0}`, and `\label{ba3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### List, walk-concatenation, and conflict helpers -/

section TourHelpers

lemma list_perm_flatMap {α β : Type*} {l₁ l₂ : List α} (f : α → List β)
    (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => rfl
  | cons x _ ih => simpa using ih.append_left (f x)
  | swap x y l =>
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := f y) (l₂ := f x)).append_right (l.flatMap f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma perm_cycle3 {α : Type*} (x u v w : α) :
    [x, v, w, u].Perm [x, u, v, w] :=
  List.Perm.cons x ((List.Perm.cons v (List.Perm.swap u w [])).trans (List.Perm.swap u v [w]))

lemma nodup_four_ne {α : Type*} {a b c d : α} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1⟩

lemma gammaPath_mem_of_perm {X U V W : GammaPath}
    (hperm : [X, U, V, W].Perm [.A, .B, .C, .D]) (Z : GammaPath) :
    Z = X ∨ Z = U ∨ Z = V ∨ Z = W := by
  have hmem : Z ∈ [X, U, V, W] := hperm.symm.mem_iff.mp (by cases Z <;> decide)
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hmem

lemma gamma_hzero {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∀ P : GammaPath, gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v
  | .A, h => gammaGraph_adj_u_v.mpr (.inl h)
  | .B, h => absurd h (by simp; omega)
  | .C, h => absurd h (by simp; omega)
  | .D, h => absurd h (by simp; omega)

private lemma gammaVertex_cover {a b c d : ℕ} (y : GammaVertex a b c d) :
    y = .u ∨ y = .v ∨ ∃ (Q : GammaPath) (j : Fin (gammaPathLen a b c d Q)),
      y = gammaPathVert Q j := by
  cases y with
  | u => exact .inl rfl
  | v => exact .inr (.inl rfl)
  | onA j => exact .inr (.inr ⟨.A, j, rfl⟩)
  | onB j => exact .inr (.inr ⟨.B, j, rfl⟩)
  | onC j => exact .inr (.inr ⟨.C, j, rfl⟩)
  | onD j => exact .inr (.inr ⟨.D, j, rfl⟩)

private lemma append4_getVert {V : Type*} {G : SimpleGraph V} {u v₁ v₂ v₃ w : V}
    (p₁ : G.Walk u v₁) (p₂ : G.Walk v₁ v₂) (p₃ : G.Walk v₂ v₃) (p₄ : G.Walk v₃ w) (t : ℕ) :
    ((p₁.append p₂).append (p₃.append p₄)).getVert t =
      if t ≤ p₁.length then p₁.getVert t
      else if t ≤ p₁.length + p₂.length then p₂.getVert (t - p₁.length)
      else if t ≤ p₁.length + p₂.length + p₃.length then
        p₃.getVert (t - (p₁.length + p₂.length))
      else p₄.getVert (t - (p₁.length + p₂.length + p₃.length)) := by
  rw [Walk.getVert_append', Walk.length_append]
  by_cases h12 : t ≤ p₁.length + p₂.length
  · simp only [h12, ↓reduceIte, Walk.getVert_append']
  · have h1 : ¬ t ≤ p₁.length := by omega
    simp only [h12, h1, ↓reduceIte, Walk.getVert_append']
    by_cases h3 : t ≤ p₁.length + p₂.length + p₃.length
    · have h3' : t - (p₁.length + p₂.length) ≤ p₃.length := by omega
      simp only [h3, h3', ↓reduceIte]
    · have h3' : ¬ t - (p₁.length + p₂.length) ≤ p₃.length := by omega
      simp only [h3, h3', ↓reduceIte,
        show t - (p₁.length + p₂.length) - p₃.length =
          t - (p₁.length + p₂.length + p₃.length) by omega]

private lemma append5_getVert {V : Type*} {G : SimpleGraph V} {u v₁ v₂ v₃ v₄ w : V}
    (p₁ : G.Walk u v₁) (p₂ : G.Walk v₁ v₂) (p₃ : G.Walk v₂ v₃)
    (p₄ : G.Walk v₃ v₄) (p₅ : G.Walk v₄ w) (t : ℕ) :
    ((p₁.append ((p₂.append p₃).append p₄)).append p₅).getVert t =
      if t ≤ p₁.length then p₁.getVert t
      else if t ≤ p₁.length + p₂.length then p₂.getVert (t - p₁.length)
      else if t ≤ p₁.length + p₂.length + p₃.length then
        p₃.getVert (t - (p₁.length + p₂.length))
      else if t ≤ p₁.length + p₂.length + p₃.length + p₄.length then
        p₄.getVert (t - (p₁.length + p₂.length + p₃.length))
      else p₅.getVert (t - (p₁.length + p₂.length + p₃.length + p₄.length)) := by
  rw [Walk.getVert_append', Walk.length_append, Walk.length_append, Walk.length_append]
  by_cases h14 : t ≤ p₁.length + (p₂.length + p₃.length + p₄.length)
  · simp only [h14, ↓reduceIte, Walk.getVert_append', Walk.length_append]
    by_cases h1 : t ≤ p₁.length
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h13 : t - p₁.length ≤ p₂.length + p₃.length
      · simp only [h13, ↓reduceIte]
        by_cases h12 : t - p₁.length ≤ p₂.length
        · have h12' : t ≤ p₁.length + p₂.length := by omega
          simp only [h12, h12', ↓reduceIte]
        · have h12' : ¬ t ≤ p₁.length + p₂.length := by omega
          have h13' : t ≤ p₁.length + p₂.length + p₃.length := by omega
          simp only [h12, h12', h13', ↓reduceIte,
            show t - p₁.length - p₂.length = t - (p₁.length + p₂.length) by omega]
      · have h12' : ¬ t ≤ p₁.length + p₂.length := by omega
        have h13' : ¬ t ≤ p₁.length + p₂.length + p₃.length := by omega
        have h14' : t ≤ p₁.length + p₂.length + p₃.length + p₄.length := by omega
        simp only [h13, h12', h13', h14', ↓reduceIte,
          show t - p₁.length - (p₂.length + p₃.length) =
            t - (p₁.length + p₂.length + p₃.length) by omega]
  · have h1 : ¬ t ≤ p₁.length := by omega
    have h12 : ¬ t ≤ p₁.length + p₂.length := by omega
    have h13 : ¬ t ≤ p₁.length + p₂.length + p₃.length := by omega
    have h14' : ¬ t ≤ p₁.length + p₂.length + p₃.length + p₄.length := by omega
    simp only [h14, h1, h12, h13, h14', ↓reduceIte,
      show t - (p₁.length + (p₂.length + p₃.length + p₄.length)) =
        t - (p₁.length + p₂.length + p₃.length + p₄.length) by omega]

lemma gammaConflict_def_eq {a b c d : ℕ} {x y : GammaVertex a b c d} :
    (x ≠ y ∧ ¬ (gammaGraph a b c d).Adj x y) ↔ ¬ (x = y ∨ (gammaGraph a b c d).Adj x y) := by
  tauto

lemma gammaConflict_u {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {y : GammaVertex a b c d} (h : .u = y ∨ (gammaGraph a b c d).Adj .u y) :
    y = .u ∨ ∃ (Q : GammaPath) (hq : 0 < gammaPathLen a b c d Q),
      y = gammaPathVert Q ⟨0, hq⟩ := by
  rcases h with rfl | hadj
  · exact .inl rfl
  · rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
    · exact .inl rfl
    · rw [gammaGraph_adj_u_v] at hadj; omega
    · rw [gammaGraph_adj_u_vert] at hadj
      exact .inr ⟨Q, lt_of_le_of_lt (Nat.zero_le _) j.isLt, by congr 1; exact Fin.ext hadj⟩

lemma gammaConflict_v {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {y : GammaVertex a b c d} (h : .v = y ∨ (gammaGraph a b c d).Adj .v y) :
    y = .v ∨ ∃ (Q : GammaPath) (hq : 0 < gammaPathLen a b c d Q),
      y = gammaPathVert Q ⟨gammaPathLen a b c d Q - 1, Nat.sub_lt hq zero_lt_one⟩ := by
  rcases h with rfl | hadj
  · exact .inl rfl
  · rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
    · rw [adj_comm, gammaGraph_adj_u_v] at hadj; omega
    · exact .inl rfl
    · rw [gammaGraph_adj_v_vert] at hadj
      exact .inr ⟨Q, lt_of_le_of_lt (Nat.zero_le _) j.isLt,
        by congr 1; exact Fin.ext (by dsimp; omega)⟩

lemma gammaConflict_vert {a b c d : ℕ} {P : GammaPath} {i : ℕ}
    (hi : i < gammaPathLen a b c d P) {y : GammaVertex a b c d}
    (h : gammaPathVert P ⟨i, hi⟩ = y ∨
      (gammaGraph a b c d).Adj (gammaPathVert P ⟨i, hi⟩) y) :
    (y = .u ∧ i = 0) ∨
    (y = .v ∧ i + 1 = gammaPathLen a b c d P) ∨
    ∃ (j : ℕ) (hj : j < gammaPathLen a b c d P),
      y = gammaPathVert P ⟨j, hj⟩ ∧ (i = j ∨ i + 1 = j ∨ j + 1 = i) := by
  rcases h with rfl | hadj
  · exact .inr (.inr ⟨i, hi, rfl, .inl rfl⟩)
  · rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
    · rw [adj_comm, gammaGraph_adj_u_vert] at hadj; exact .inl ⟨rfl, hadj⟩
    · rw [adj_comm, gammaGraph_adj_v_vert] at hadj; exact .inr (.inl ⟨rfl, hadj⟩)
    · rw [gammaGraph_adj_vert_vert] at hadj
      obtain ⟨rfl, hij⟩ := hadj
      exact .inr (.inr ⟨j.val, j.isLt, rfl, .inr hij⟩)

end TourHelpers

/-! ### Four-path tours from `.u` -/

section FourPathTours

/-- Closed walk on `gammaGraph a b c d` starting at `.u` and traversing `P₁ (u→v)`, `P₂ (v→u)`,
`P₃ (u→v)`, `P₄ (v→u)` in sequence. -/
@[expose] def gammaFourWalkUV {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (P₁ P₂ P₃ P₄ : GammaPath) : (gammaGraph a b c d).Walk .u .u :=
  let hz := gamma_hzero (a := a) hb hbc hcd
  ((gammaWalkUV P₁ (hz P₁)).append (gammaWalkVU P₂ (hz P₂))).append
    ((gammaWalkUV P₃ (hz P₃)).append (gammaWalkVU P₄ (hz P₄)))

lemma gammaFourWalkUV_length {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (P₁ P₂ P₃ P₄ : GammaPath) :
    (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).length =
      gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
        gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4 := by
  simp only [gammaFourWalkUV, Walk.length_append, gammaWalkUV_length, gammaWalkVU_length]
  omega

lemma gammaFourWalkUV_isEulerian {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {P₁ P₂ P₃ P₄ : GammaPath} (hperm : [P₁, P₂, P₃, P₄].Perm [.A, .B, .C, .D]) :
    (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).IsEulerian := by
  let hz := gamma_hzero (a := a) hb hbc hcd
  refine gammaGraph_isEulerian_of_edges_perm hb hbc hcd _ ?_
  have h2 := List.reverse_perm (gammaWalkUV P₂ (hz P₂)).edges
  have h4 := List.reverse_perm (gammaWalkUV P₄ (hz P₄)).edges
  have he : (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).edges.Perm
      ((gammaWalkUV P₁ (hz P₁)).edges ++ (gammaWalkUV P₂ (hz P₂)).edges ++
        (gammaWalkUV P₃ (hz P₃)).edges ++ (gammaWalkUV P₄ (hz P₄)).edges) := by
    simp only [gammaFourWalkUV, Walk.edges_append, gammaWalkVU_edges, List.append_assoc]
    exact (List.Perm.refl _).append (h2.append ((List.Perm.refl _).append h4))
  have hfm := list_perm_flatMap (fun P ↦ (gammaWalkUV P (hz P)).edges) hperm
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hfm he ⊢
  exact he.trans hfm

private lemma gammaFourWalkUV_classify {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (P₁ P₂ P₃ P₄ : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4) :
    (t ≤ gammaPathLen a b c d P₁ ∧ ∃ hi : t - 1 < gammaPathLen a b c d P₁,
      (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
        gammaPathVert P₁ ⟨t - 1, hi⟩) ∨
    (t = gammaPathLen a b c d P₁ + 1 ∧
      (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t = .v) ∨
    (gammaPathLen a b c d P₁ + 2 ≤ t ∧
      t ≤ gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 1 ∧
      ∃ hi : gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 1 - t <
          gammaPathLen a b c d P₂,
        (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
          gammaPathVert P₂
            ⟨gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 1 - t, hi⟩) ∨
    (t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 2 ∧
      (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t = .u) ∨
    (gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 3 ≤ t ∧
      t ≤ gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
        gammaPathLen a b c d P₃ + 2 ∧
      ∃ hi : t - (gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 3) <
          gammaPathLen a b c d P₃,
        (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
          gammaPathVert P₃
            ⟨t - (gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 3), hi⟩) ∨
    (t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
        gammaPathLen a b c d P₃ + 3 ∧
      (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t = .v) ∨
    (gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
        gammaPathLen a b c d P₃ + 4 ≤ t ∧
      ∃ hi : gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
          gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 3 - t <
          gammaPathLen a b c d P₄,
        (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
          gammaPathVert P₄
            ⟨gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
              gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 3 - t, hi⟩) := by
  dsimp only [gammaFourWalkUV]
  rw [append4_getVert]
  simp only [gammaWalkUV_length, gammaWalkVU_length]
  by_cases h1 : t ≤ gammaPathLen a b c d P₁ + 1
  · simp only [h1, ↓reduceIte, gammaWalkUV_getVert]
    have ht0 : t ≠ 0 := by omega
    by_cases h1' : t ≤ gammaPathLen a b c d P₁
    · exact .inl ⟨h1', by omega, by simp only [ht0, h1', ↓reduceDIte]⟩
    · exact .inr (.inl ⟨by omega, by simp only [ht0, h1', ↓reduceDIte]⟩)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t ≤ gammaPathLen a b c d P₁ + 1 + (gammaPathLen a b c d P₂ + 1)
    · simp only [h2, ↓reduceIte, gammaWalkVU_getVert]
      have hd0 : t - (gammaPathLen a b c d P₁ + 1) ≠ 0 := by omega
      by_cases h2' : t ≤ gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 1
      · have hd' : t - (gammaPathLen a b c d P₁ + 1) ≤ gammaPathLen a b c d P₂ := by omega
        refine .inr (.inr (.inl ⟨by omega, h2', by omega, ?_⟩))
        simp only [hd0, hd', ↓reduceDIte]; congr 2; omega
      · have hd' : ¬ t - (gammaPathLen a b c d P₁ + 1) ≤ gammaPathLen a b c d P₂ := by omega
        exact .inr (.inr (.inr (.inl ⟨by omega, by simp only [hd0, hd', ↓reduceDIte]⟩)))
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t ≤ gammaPathLen a b c d P₁ + 1 + (gammaPathLen a b c d P₂ + 1) +
          (gammaPathLen a b c d P₃ + 1)
      · simp only [h3, ↓reduceIte, gammaWalkUV_getVert]
        have hd0 : t - (gammaPathLen a b c d P₁ + 1 + (gammaPathLen a b c d P₂ + 1)) ≠ 0 := by
          omega
        by_cases h3' : t ≤ gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
            gammaPathLen a b c d P₃ + 2
        · have hd' : t - (gammaPathLen a b c d P₁ + 1 + (gammaPathLen a b c d P₂ + 1)) ≤
              gammaPathLen a b c d P₃ := by omega
          refine .inr (.inr (.inr (.inr (.inl ⟨by omega, h3', by omega, ?_⟩))))
          simp only [hd0, hd', ↓reduceDIte]; congr 2; omega
        · have hd' : ¬ t - (gammaPathLen a b c d P₁ + 1 + (gammaPathLen a b c d P₂ + 1)) ≤
              gammaPathLen a b c d P₃ := by omega
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,
            by simp only [hd0, hd', ↓reduceDIte]⟩)))))
      · simp only [h3, ↓reduceIte, gammaWalkVU_getVert]
        have hd0 : t - (gammaPathLen a b c d P₁ + 1 + (gammaPathLen a b c d P₂ + 1) +
            (gammaPathLen a b c d P₃ + 1)) ≠ 0 := by omega
        have hd' : t - (gammaPathLen a b c d P₁ + 1 + (gammaPathLen a b c d P₂ + 1) +
            (gammaPathLen a b c d P₃ + 1)) ≤ gammaPathLen a b c d P₄ := by omega
        refine .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)))))
        simp only [hd0, hd', ↓reduceDIte]; congr 2; omega

lemma gammaFourWalkUV_eq_u {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (P₁ P₂ P₃ P₄ : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4)
    (h : (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t = .u) :
    t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 2 := by
  rcases gammaFourWalkUV_classify hb hbc hcd P₁ P₂ P₃ P₄ ht1 htm with
    ⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm

lemma gammaFourWalkUV_eq_v {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (P₁ P₂ P₃ P₄ : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4)
    (h : (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t = .v) :
    t = gammaPathLen a b c d P₁ + 1 ∨
    t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + gammaPathLen a b c d P₃ + 3 := by
  rcases gammaFourWalkUV_classify hb hbc hcd P₁ P₂ P₃ P₄ ht1 htm with
    ⟨_, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, he⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact .inl ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact .inr ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm

lemma gammaFourWalkUV_eq_vert {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (P₁ P₂ P₃ P₄ : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 4)
    {Z : GammaPath} {i : ℕ} (hi : i < gammaPathLen a b c d Z)
    (h : (gammaFourWalkUV (a := a) hb hbc hcd P₁ P₂ P₃ P₄).getVert t =
      gammaPathVert Z ⟨i, hi⟩) :
    (Z = P₁ ∧ t = i + 1) ∨
    (Z = P₂ ∧ t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 1 - i) ∨
    (Z = P₃ ∧ t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ + 3 + i) ∨
    (Z = P₄ ∧ t = gammaPathLen a b c d P₁ + gammaPathLen a b c d P₂ +
      gammaPathLen a b c d P₃ + gammaPathLen a b c d P₄ + 3 - i) := by
  rcases gammaFourWalkUV_classify hb hbc hcd P₁ P₂ P₃ P₄ ht1 htm with
    ⟨ht, _, he⟩ | ⟨_, he⟩ | ⟨_, ht2, _, he⟩ | ⟨_, he⟩ | ⟨_, ht2, _, he⟩ | ⟨_, he⟩ | ⟨ht, _, he⟩
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inl ⟨rfl, by dsimp at hiv; omega⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inl ⟨rfl, by dsimp at hiv; omega⟩)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inr (.inl ⟨rfl, by dsimp at hiv; omega⟩))
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inr (.inr ⟨rfl, by dsimp at hiv; omega⟩))

end FourPathTours

/-! ### Split-path tours from internal vertices -/

section SplitTours

/-- Closed walk on `gammaGraph a b c d` starting at `gammaPathVert X ⟨k, hk⟩`, moving towards `.u`
first (`X_u → P → Q → R → X_v`). -/
@[expose] def gammaSplitWalkU {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (X : GammaPath) (k r : ℕ) (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P Q R : GammaPath) :
    (gammaGraph a b c d).Walk (gammaPathVert X ⟨k, hk⟩) (gammaPathVert X ⟨k, hk⟩) :=
  let hz := gamma_hzero (a := a) hb hbc hcd
  ((gammaToUAux X k hk).append
    (((gammaWalkUV P (hz P)).append (gammaWalkVU Q (hz Q))).append
      (gammaWalkUV R (hz R)))).append
    (gammaFromVAux X r k hkr)

/-- Closed walk on `gammaGraph a b c d` starting at `gammaPathVert X ⟨k, hk⟩`, moving towards `.v`
first (`X_v → P' → Q' → R' → X_u`). -/
@[expose] def gammaSplitWalkV {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (X : GammaPath) (k r : ℕ) (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P' Q' R' : GammaPath) :
    (gammaGraph a b c d).Walk (gammaPathVert X ⟨k, hk⟩) (gammaPathVert X ⟨k, hk⟩) :=
  let hz := gamma_hzero (a := a) hb hbc hcd
  ((gammaToVAux X r k hkr).append
    (((gammaWalkVU P' (hz P')).append (gammaWalkUV Q' (hz Q'))).append
      (gammaWalkVU R' (hz R')))).append
    (gammaFromUAux X k hk)

lemma gammaSplitWalkU_length {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (X : GammaPath) (k r : ℕ) (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P Q R : GammaPath) :
    (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).length =
      gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
        gammaPathLen a b c d R + 4 := by
  simp only [gammaSplitWalkU, Walk.length_append, gammaToUAux_length, gammaWalkUV_length,
    gammaWalkVU_length, gammaFromVAux_length]
  omega

lemma gammaSplitWalkV_length {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (X : GammaPath) (k r : ℕ) (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P' Q' R' : GammaPath) :
    (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').length =
      gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
        gammaPathLen a b c d R' + 4 := by
  simp only [gammaSplitWalkV, Walk.length_append, gammaToVAux_length, gammaWalkVU_length,
    gammaWalkUV_length, gammaFromUAux_length]
  omega

lemma gammaSplitWalkU_isEulerian {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P Q R : GammaPath}
    (hperm : [X, P, Q, R].Perm [.A, .B, .C, .D]) :
    (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).IsEulerian := by
  let hz := gamma_hzero (a := a) hb hbc hcd
  refine gammaGraph_isEulerian_of_edges_perm hb hbc hcd _ ?_
  have h1 := (List.reverse_perm
    (gammaToUAux (a := a) (b := b) (c := c) (d := d) X k hk).edges).symm
  have h3 := List.reverse_perm (gammaWalkUV Q (hz Q)).edges
  have h5 := List.reverse_perm (gammaToVAux (a := a) (b := b) (c := c) (d := d) X r k hkr).edges
  have hAE : ((gammaToUAux X k hk).edges ++ (gammaToVAux X r k hkr).edges.reverse).Perm
      (gammaWalkUV X (hz X)).edges := by
    rw [← gammaWalkUV_edges_eq X (hz X) hk hkr]
    exact h1.append h5
  have he : (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).edges.Perm
      ((gammaWalkUV X (hz X)).edges ++ (gammaWalkUV P (hz P)).edges ++
        (gammaWalkUV Q (hz Q)).edges ++ (gammaWalkUV R (hz R)).edges) := by
    simp only [gammaSplitWalkU, Walk.edges_append, gammaFromVAux_edges, gammaWalkVU_edges,
      List.append_assoc]
    have hp1 : ((gammaToUAux X k hk).edges ++
        ((gammaWalkUV P (hz P)).edges ++ ((gammaWalkUV Q (hz Q)).edges.reverse ++
          ((gammaWalkUV R (hz R)).edges ++ (gammaToVAux X r k hkr).edges.reverse)))).Perm
        (((gammaToUAux X k hk).edges ++ (gammaToVAux X r k hkr).edges.reverse) ++
          ((gammaWalkUV P (hz P)).edges ++ ((gammaWalkUV Q (hz Q)).edges.reverse ++
            (gammaWalkUV R (hz R)).edges))) := by
      have hc := (List.perm_append_comm (l₁ := (gammaWalkUV P (hz P)).edges ++
          ((gammaWalkUV Q (hz Q)).edges.reverse ++ (gammaWalkUV R (hz R)).edges))
        (l₂ := (gammaToVAux X r k hkr).edges.reverse)).append_left (gammaToUAux X k hk).edges
      simpa only [List.append_assoc] using hc
    have hp2 : (((gammaToUAux X k hk).edges ++ (gammaToVAux X r k hkr).edges.reverse) ++
          ((gammaWalkUV P (hz P)).edges ++ ((gammaWalkUV Q (hz Q)).edges.reverse ++
            (gammaWalkUV R (hz R)).edges))).Perm
        ((gammaWalkUV X (hz X)).edges ++ ((gammaWalkUV P (hz P)).edges ++
          ((gammaWalkUV Q (hz Q)).edges ++ (gammaWalkUV R (hz R)).edges))) :=
      hAE.append ((List.Perm.refl _).append (h3.append (List.Perm.refl _)))
    simpa only [List.append_assoc] using hp1.trans hp2
  have hfm := list_perm_flatMap (fun Z ↦ (gammaWalkUV Z (hz Z)).edges) hperm
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hfm he ⊢
  exact he.trans hfm

lemma gammaSplitWalkV_isEulerian {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P' Q' R' : GammaPath}
    (hperm : [X, P', Q', R'].Perm [.A, .B, .C, .D]) :
    (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').IsEulerian := by
  let hz := gamma_hzero (a := a) hb hbc hcd
  refine gammaGraph_isEulerian_of_edges_perm hb hbc hcd _ ?_
  have h2 := List.reverse_perm (gammaWalkUV P' (hz P')).edges
  have h4 := List.reverse_perm (gammaWalkUV R' (hz R')).edges
  have hAE : ((gammaToVAux X r k hkr).edges ++ (gammaToUAux X k hk).edges.reverse).Perm
      (gammaWalkUV X (hz X)).edges := by
    rw [← gammaWalkUV_edges_eq X (hz X) hk hkr]
    exact List.perm_append_comm
  have he : (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').edges.Perm
      ((gammaWalkUV X (hz X)).edges ++ (gammaWalkUV P' (hz P')).edges ++
        (gammaWalkUV Q' (hz Q')).edges ++ (gammaWalkUV R' (hz R')).edges) := by
    simp only [gammaSplitWalkV, Walk.edges_append, gammaFromUAux_edges, gammaWalkVU_edges,
      List.append_assoc]
    have hp1 : ((gammaToVAux X r k hkr).edges ++
        ((gammaWalkUV P' (hz P')).edges.reverse ++ ((gammaWalkUV Q' (hz Q')).edges ++
          ((gammaWalkUV R' (hz R')).edges.reverse ++ (gammaToUAux X k hk).edges.reverse)))).Perm
        (((gammaToVAux X r k hkr).edges ++ (gammaToUAux X k hk).edges.reverse) ++
          ((gammaWalkUV P' (hz P')).edges.reverse ++ ((gammaWalkUV Q' (hz Q')).edges ++
            (gammaWalkUV R' (hz R')).edges.reverse))) := by
      have hc := (List.perm_append_comm (l₁ := (gammaWalkUV P' (hz P')).edges.reverse ++
          ((gammaWalkUV Q' (hz Q')).edges ++ (gammaWalkUV R' (hz R')).edges.reverse))
        (l₂ := (gammaToUAux X k hk).edges.reverse)).append_left (gammaToVAux X r k hkr).edges
      simpa only [List.append_assoc] using hc
    have hp2 : (((gammaToVAux X r k hkr).edges ++ (gammaToUAux X k hk).edges.reverse) ++
          ((gammaWalkUV P' (hz P')).edges.reverse ++ ((gammaWalkUV Q' (hz Q')).edges ++
            (gammaWalkUV R' (hz R')).edges.reverse))).Perm
        ((gammaWalkUV X (hz X)).edges ++ ((gammaWalkUV P' (hz P')).edges ++
          ((gammaWalkUV Q' (hz Q')).edges ++ (gammaWalkUV R' (hz R')).edges))) :=
      hAE.append (h2.append ((List.Perm.refl _).append h4))
    simpa only [List.append_assoc] using hp1.trans hp2
  have hfm := list_perm_flatMap (fun Z ↦ (gammaWalkUV Z (hz Z)).edges) hperm
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hfm he ⊢
  exact he.trans hfm

private lemma gammaSplitWalkU_classify {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (X : GammaPath) (k r : ℕ) (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P Q R : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
      gammaPathLen a b c d R + 4) :
    (t ≤ k ∧ ∃ hi : k - t < gammaPathLen a b c d X,
      (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
        gammaPathVert X ⟨k - t, hi⟩) ∨
    (t = k + 1 ∧ (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t = .u) ∨
    (k + 2 ≤ t ∧ t ≤ k + gammaPathLen a b c d P + 1 ∧
      ∃ hi : t - (k + 2) < gammaPathLen a b c d P,
        (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
          gammaPathVert P ⟨t - (k + 2), hi⟩) ∨
    (t = k + gammaPathLen a b c d P + 2 ∧
      (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t = .v) ∨
    (k + gammaPathLen a b c d P + 3 ≤ t ∧
      t ≤ k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 2 ∧
      ∃ hi : k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 2 - t <
          gammaPathLen a b c d Q,
        (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
          gammaPathVert Q
            ⟨k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 2 - t, hi⟩) ∨
    (t = k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 3 ∧
      (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t = .u) ∨
    (k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 4 ≤ t ∧
      t ≤ k + gammaPathLen a b c d P + gammaPathLen a b c d Q + gammaPathLen a b c d R + 3 ∧
      ∃ hi : t - (k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 4) <
          gammaPathLen a b c d R,
        (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
          gammaPathVert R
            ⟨t - (k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 4), hi⟩) ∨
    (t = k + gammaPathLen a b c d P + gammaPathLen a b c d Q + gammaPathLen a b c d R + 4 ∧
      (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t = .v) ∨
    (k + gammaPathLen a b c d P + gammaPathLen a b c d Q + gammaPathLen a b c d R + 5 ≤ t ∧
      ∃ hi : k + gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
          gammaPathLen a b c d R + 4 - t < gammaPathLen a b c d X,
        (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
          gammaPathVert X ⟨k + gammaPathLen a b c d X + gammaPathLen a b c d P +
            gammaPathLen a b c d Q + gammaPathLen a b c d R + 4 - t, hi⟩) := by
  dsimp only [gammaSplitWalkU]
  rw [append5_getVert]
  simp only [gammaToUAux_length, gammaWalkUV_length, gammaWalkVU_length]
  by_cases h1 : t ≤ k + 1
  · simp only [h1, ↓reduceIte, gammaToUAux_getVert]
    by_cases h1' : t ≤ k
    · exact .inl ⟨h1', by omega, by simp only [h1', ↓reduceDIte]⟩
    · exact .inr (.inl ⟨by omega, by simp only [h1', ↓reduceDIte]⟩)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t ≤ k + 1 + (gammaPathLen a b c d P + 1)
    · simp only [h2, ↓reduceIte, gammaWalkUV_getVert]
      have hd0 : t - (k + 1) ≠ 0 := by omega
      by_cases h2' : t ≤ k + gammaPathLen a b c d P + 1
      · have hd' : t - (k + 1) ≤ gammaPathLen a b c d P := by omega
        refine .inr (.inr (.inl ⟨by omega, h2', by omega, ?_⟩))
        simp only [hd0, hd', ↓reduceDIte]; congr 2
      · have hd' : ¬ t - (k + 1) ≤ gammaPathLen a b c d P := by omega
        exact .inr (.inr (.inr (.inl ⟨by omega, by simp only [hd0, hd', ↓reduceDIte]⟩)))
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t ≤ k + 1 + (gammaPathLen a b c d P + 1) + (gammaPathLen a b c d Q + 1)
      · simp only [h3, ↓reduceIte, gammaWalkVU_getVert]
        have hd0 : t - (k + 1 + (gammaPathLen a b c d P + 1)) ≠ 0 := by omega
        by_cases h3' : t ≤ k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 2
        · have hd' : t - (k + 1 + (gammaPathLen a b c d P + 1)) ≤ gammaPathLen a b c d Q := by
            omega
          refine .inr (.inr (.inr (.inr (.inl ⟨by omega, h3', by omega, ?_⟩))))
          simp only [hd0, hd', ↓reduceDIte]; congr 2; omega
        · have hd' : ¬ t - (k + 1 + (gammaPathLen a b c d P + 1)) ≤
              gammaPathLen a b c d Q := by omega
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,
            by simp only [hd0, hd', ↓reduceDIte]⟩)))))
      · simp only [h3, ↓reduceIte]
        by_cases h4 : t ≤ k + 1 + (gammaPathLen a b c d P + 1) +
            (gammaPathLen a b c d Q + 1) + (gammaPathLen a b c d R + 1)
        · simp only [h4, ↓reduceIte, gammaWalkUV_getVert]
          have hd0 : t - (k + 1 + (gammaPathLen a b c d P + 1) +
              (gammaPathLen a b c d Q + 1)) ≠ 0 := by omega
          by_cases h4' : t ≤ k + gammaPathLen a b c d P + gammaPathLen a b c d Q +
              gammaPathLen a b c d R + 3
          · have hd' : t - (k + 1 + (gammaPathLen a b c d P + 1) +
                (gammaPathLen a b c d Q + 1)) ≤ gammaPathLen a b c d R := by omega
            refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, h4', by omega, ?_⟩))))))
            simp only [hd0, hd', ↓reduceDIte]; congr 2; omega
          · have hd' : ¬ t - (k + 1 + (gammaPathLen a b c d P + 1) +
                (gammaPathLen a b c d Q + 1)) ≤ gammaPathLen a b c d R := by omega
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,
              by simp only [hd0, hd', ↓reduceDIte]⟩)))))))
        · simp only [h4, ↓reduceIte, gammaFromVAux_getVert]
          have hd0 : t - (k + 1 + (gammaPathLen a b c d P + 1) + (gammaPathLen a b c d Q + 1) +
              (gammaPathLen a b c d R + 1)) ≠ 0 := by omega
          have hd' : t - (k + 1 + (gammaPathLen a b c d P + 1) + (gammaPathLen a b c d Q + 1) +
              (gammaPathLen a b c d R + 1)) ≤ r + 1 := by omega
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)))))))
          simp only [hd0, hd', ↓reduceDIte]; congr 2; omega

private lemma gammaSplitWalkV_classify {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (X : GammaPath) (k r : ℕ) (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P' Q' R' : GammaPath) {t : ℕ} (_ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 4) :
    (t ≤ r ∧ ∃ hi : k + t < gammaPathLen a b c d X,
      (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
        gammaPathVert X ⟨k + t, hi⟩) ∨
    (t = r + 1 ∧ (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t = .v) ∨
    (r + 2 ≤ t ∧ t ≤ r + gammaPathLen a b c d P' + 1 ∧
      ∃ hi : r + gammaPathLen a b c d P' + 1 - t < gammaPathLen a b c d P',
        (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
          gammaPathVert P' ⟨r + gammaPathLen a b c d P' + 1 - t, hi⟩) ∨
    (t = r + gammaPathLen a b c d P' + 2 ∧
      (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t = .u) ∨
    (r + gammaPathLen a b c d P' + 3 ≤ t ∧
      t ≤ r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' + 2 ∧
      ∃ hi : t - (r + gammaPathLen a b c d P' + 3) < gammaPathLen a b c d Q',
        (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
          gammaPathVert Q' ⟨t - (r + gammaPathLen a b c d P' + 3), hi⟩) ∨
    (t = r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' + 3 ∧
      (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t = .v) ∨
    (r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' + 4 ≤ t ∧
      t ≤ r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
        gammaPathLen a b c d R' + 3 ∧
      ∃ hi : r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
          gammaPathLen a b c d R' + 3 - t < gammaPathLen a b c d R',
        (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
          gammaPathVert R' ⟨r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
            gammaPathLen a b c d R' + 3 - t, hi⟩) ∨
    (t = r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
        gammaPathLen a b c d R' + 4 ∧
      (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t = .u) ∨
    (r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' + gammaPathLen a b c d R' + 5 ≤ t ∧
      ∃ hi : t - (r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
          gammaPathLen a b c d R' + 5) < gammaPathLen a b c d X,
        (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
          gammaPathVert X ⟨t - (r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
            gammaPathLen a b c d R' + 5), hi⟩) := by
  dsimp only [gammaSplitWalkV]
  rw [append5_getVert]
  simp only [gammaToVAux_length, gammaWalkVU_length, gammaWalkUV_length]
  by_cases h1 : t ≤ r + 1
  · simp only [h1, ↓reduceIte, gammaToVAux_getVert]
    by_cases h1' : t ≤ r
    · exact .inl ⟨h1', by omega, by simp only [h1', ↓reduceDIte]⟩
    · exact .inr (.inl ⟨by omega, by simp only [h1', ↓reduceDIte]⟩)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t ≤ r + 1 + (gammaPathLen a b c d P' + 1)
    · simp only [h2, ↓reduceIte, gammaWalkVU_getVert]
      have hd0 : t - (r + 1) ≠ 0 := by omega
      by_cases h2' : t ≤ r + gammaPathLen a b c d P' + 1
      · have hd' : t - (r + 1) ≤ gammaPathLen a b c d P' := by omega
        refine .inr (.inr (.inl ⟨by omega, h2', by omega, ?_⟩))
        simp only [hd0, hd', ↓reduceDIte]; congr 2; omega
      · have hd' : ¬ t - (r + 1) ≤ gammaPathLen a b c d P' := by omega
        exact .inr (.inr (.inr (.inl ⟨by omega, by simp only [hd0, hd', ↓reduceDIte]⟩)))
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t ≤ r + 1 + (gammaPathLen a b c d P' + 1) + (gammaPathLen a b c d Q' + 1)
      · simp only [h3, ↓reduceIte, gammaWalkUV_getVert]
        have hd0 : t - (r + 1 + (gammaPathLen a b c d P' + 1)) ≠ 0 := by omega
        by_cases h3' : t ≤ r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' + 2
        · have hd' : t - (r + 1 + (gammaPathLen a b c d P' + 1)) ≤
              gammaPathLen a b c d Q' := by omega
          refine .inr (.inr (.inr (.inr (.inl ⟨by omega, h3', by omega, ?_⟩))))
          simp only [hd0, hd', ↓reduceDIte]; congr 2; omega
        · have hd' : ¬ t - (r + 1 + (gammaPathLen a b c d P' + 1)) ≤
              gammaPathLen a b c d Q' := by omega
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,
            by simp only [hd0, hd', ↓reduceDIte]⟩)))))
      · simp only [h3, ↓reduceIte]
        by_cases h4 : t ≤ r + 1 + (gammaPathLen a b c d P' + 1) +
            (gammaPathLen a b c d Q' + 1) + (gammaPathLen a b c d R' + 1)
        · simp only [h4, ↓reduceIte, gammaWalkVU_getVert]
          have hd0 : t - (r + 1 + (gammaPathLen a b c d P' + 1) +
              (gammaPathLen a b c d Q' + 1)) ≠ 0 := by omega
          by_cases h4' : t ≤ r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
              gammaPathLen a b c d R' + 3
          · have hd' : t - (r + 1 + (gammaPathLen a b c d P' + 1) +
                (gammaPathLen a b c d Q' + 1)) ≤ gammaPathLen a b c d R' := by omega
            refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, h4', by omega, ?_⟩))))))
            simp only [hd0, hd', ↓reduceDIte]; congr 2; omega
          · have hd' : ¬ t - (r + 1 + (gammaPathLen a b c d P' + 1) +
                (gammaPathLen a b c d Q' + 1)) ≤ gammaPathLen a b c d R' := by omega
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,
              by simp only [hd0, hd', ↓reduceDIte]⟩)))))))
        · simp only [h4, ↓reduceIte, gammaFromUAux_getVert]
          have hd0 : t - (r + 1 + (gammaPathLen a b c d P' + 1) + (gammaPathLen a b c d Q' + 1) +
              (gammaPathLen a b c d R' + 1)) ≠ 0 := by omega
          have hd' : t - (r + 1 + (gammaPathLen a b c d P' + 1) + (gammaPathLen a b c d Q' + 1) +
              (gammaPathLen a b c d R' + 1)) ≤ k + 1 := by omega
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)))))))
          simp only [hd0, hd', ↓reduceIte, ↓reduceDIte]; congr 2; omega

lemma gammaSplitWalkU_eq_u {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P Q R : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
      gammaPathLen a b c d R + 4)
    (h : (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t = .u) :
    t = k + 1 ∨ t = k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 3 := by
  rcases gammaSplitWalkU_classify hb hbc hcd X k r hk hkr P Q R ht1 htm with
    ⟨_, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨ht, _⟩ |
    ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact .inl ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact .inr ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm

lemma gammaSplitWalkU_eq_v {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P Q R : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
      gammaPathLen a b c d R + 4)
    (h : (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t = .v) :
    t = k + gammaPathLen a b c d P + 2 ∨
    t = k + gammaPathLen a b c d P + gammaPathLen a b c d Q + gammaPathLen a b c d R + 4 := by
  rcases gammaSplitWalkU_classify hb hbc hcd X k r hk hkr P Q R ht1 htm with
    ⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, _, he⟩ | ⟨_, he⟩ |
    ⟨_, _, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, he⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact .inl ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact .inr ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm

lemma gammaSplitWalkU_eq_vert {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P Q R : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
      gammaPathLen a b c d R + 4)
    {Z : GammaPath} {i : ℕ} (hi : i < gammaPathLen a b c d Z)
    (h : (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
      gammaPathVert Z ⟨i, hi⟩) :
    (Z = X ∧ ((i < k ∧ t = k - i) ∨
      (k < i ∧ t = k + gammaPathLen a b c d X + gammaPathLen a b c d P +
        gammaPathLen a b c d Q + gammaPathLen a b c d R + 4 - i))) ∨
    (Z = P ∧ t = k + 2 + i) ∨
    (Z = Q ∧ t = k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 2 - i) ∨
    (Z = R ∧ t = k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 4 + i) := by
  rcases gammaSplitWalkU_classify hb hbc hcd X k r hk hkr P Q R ht1 htm with
    ⟨ht, _, he⟩ | ⟨_, he⟩ | ⟨ht1', ht2', _, he⟩ | ⟨_, he⟩ | ⟨ht1', ht2', _, he⟩ | ⟨_, he⟩ |
    ⟨ht1', ht2', _, he⟩ | ⟨_, he⟩ | ⟨ht, _, he⟩
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inl ⟨rfl, .inl ⟨by dsimp at hiv; omega, by dsimp at hiv; omega⟩⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inl ⟨rfl, by dsimp at hiv; omega⟩)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inr (.inl ⟨rfl, by dsimp at hiv; omega⟩))
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inr (.inr ⟨rfl, by dsimp at hiv; omega⟩))
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inl ⟨rfl, .inr ⟨by dsimp at hiv; omega, by dsimp at hiv; omega⟩⟩

lemma gammaSplitWalkV_eq_v {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P' Q' R' : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 4)
    (h : (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t = .v) :
    t = r + 1 ∨ t = r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' + 3 := by
  rcases gammaSplitWalkV_classify hb hbc hcd X k r hk hkr P' Q' R' ht1 htm with
    ⟨_, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨ht, _⟩ |
    ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact .inl ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact .inr ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _).symm

lemma gammaSplitWalkV_eq_u {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P' Q' R' : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 4)
    (h : (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t = .u) :
    t = r + gammaPathLen a b c d P' + 2 ∨
    t = r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' + gammaPathLen a b c d R' + 4 := by
  rcases gammaSplitWalkV_classify hb hbc hcd X k r hk hkr P' Q' R' ht1 htm with
    ⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, _, he⟩ | ⟨_, he⟩ |
    ⟨_, _, _, he⟩ | ⟨ht, _⟩ | ⟨_, _, he⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact .inl ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact absurd (h.symm.trans he) (by simp)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm
  · exact .inr ht
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _).symm

lemma gammaSplitWalkV_eq_vert {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) (P' Q' R' : GammaPath) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 4)
    {Z : GammaPath} {i : ℕ} (hi : i < gammaPathLen a b c d Z)
    (h : (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
      gammaPathVert Z ⟨i, hi⟩) :
    (Z = X ∧ ((k < i ∧ t = i - k) ∨
      (i < k ∧ t = r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
        gammaPathLen a b c d R' + 5 + i))) ∨
    (Z = P' ∧ t = r + gammaPathLen a b c d P' + 1 - i) ∨
    (Z = Q' ∧ t = r + gammaPathLen a b c d P' + 3 + i) ∨
    (Z = R' ∧ t = r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 3 - i) := by
  rcases gammaSplitWalkV_classify hb hbc hcd X k r hk hkr P' Q' R' ht1 htm with
    ⟨ht, _, he⟩ | ⟨_, he⟩ | ⟨ht1', ht2', _, he⟩ | ⟨_, he⟩ | ⟨ht1', ht2', _, he⟩ | ⟨_, he⟩ |
    ⟨ht1', ht2', _, he⟩ | ⟨_, he⟩ | ⟨ht, _, he⟩
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inl ⟨rfl, .inl ⟨by dsimp at hiv; omega, by dsimp at hiv; omega⟩⟩
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inl ⟨rfl, by dsimp at hiv; omega⟩)
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inr (.inl ⟨rfl, by dsimp at hiv; omega⟩))
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_v _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inr (.inr (.inr ⟨rfl, by dsimp at hiv; omega⟩))
  · exact absurd (h.symm.trans he) (gammaPathVert_ne_u _ _)
  · obtain ⟨rfl, hiv⟩ := gammaPathVert_injective (h.symm.trans he)
    exact .inl ⟨rfl, .inr ⟨by dsimp at hiv; omega, by dsimp at hiv; omega⟩⟩

private lemma gammaSplitWalkU_eq_X {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P Q R : GammaPath}
    (hXP : X ≠ P) (hXQ : X ≠ Q) (hXR : X ≠ R) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
      gammaPathLen a b c d R + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d X)
    (h : (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
      gammaPathVert X ⟨i, hi⟩) :
    (i < k ∧ t = k - i) ∨ (k < i ∧ t = k + gammaPathLen a b c d X + gammaPathLen a b c d P +
      gammaPathLen a b c d Q + gammaPathLen a b c d R + 4 - i) := by
  rcases gammaSplitWalkU_eq_vert hb hbc hcd hk hkr P Q R ht1 htm hi h with
    ⟨_, hres⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩
  · exact hres
  · exact absurd hZ hXP
  · exact absurd hZ hXQ
  · exact absurd hZ hXR

private lemma gammaSplitWalkU_eq_P {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P Q R : GammaPath}
    (hPX : P ≠ X) (hPQ : P ≠ Q) (hPR : P ≠ R) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
      gammaPathLen a b c d R + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d P)
    (h : (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
      gammaPathVert P ⟨i, hi⟩) :
    t = k + 2 + i := by
  rcases gammaSplitWalkU_eq_vert hb hbc hcd hk hkr P Q R ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨_, ht⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩
  · exact absurd hZ hPX
  · exact ht
  · exact absurd hZ hPQ
  · exact absurd hZ hPR

private lemma gammaSplitWalkU_eq_Q {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P Q R : GammaPath}
    (hQX : Q ≠ X) (hQP : Q ≠ P) (hQR : Q ≠ R) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
      gammaPathLen a b c d R + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d Q)
    (h : (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
      gammaPathVert Q ⟨i, hi⟩) :
    t = k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 2 - i := by
  rcases gammaSplitWalkU_eq_vert hb hbc hcd hk hkr P Q R ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨_, ht⟩ | ⟨hZ, _⟩
  · exact absurd hZ hQX
  · exact absurd hZ hQP
  · exact ht
  · exact absurd hZ hQR

private lemma gammaSplitWalkU_eq_R {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P Q R : GammaPath}
    (hRX : R ≠ X) (hRP : R ≠ P) (hRQ : R ≠ Q) {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P + gammaPathLen a b c d Q +
      gammaPathLen a b c d R + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d R)
    (h : (gammaSplitWalkU (a := a) hb hbc hcd X k r hk hkr P Q R).getVert t =
      gammaPathVert R ⟨i, hi⟩) :
    t = k + gammaPathLen a b c d P + gammaPathLen a b c d Q + 4 + i := by
  rcases gammaSplitWalkU_eq_vert hb hbc hcd hk hkr P Q R ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨_, ht⟩
  · exact absurd hZ hRX
  · exact absurd hZ hRP
  · exact absurd hZ hRQ
  · exact ht

private lemma gammaSplitWalkV_eq_X {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P' Q' R' : GammaPath}
    (hXP : X ≠ P') (hXQ : X ≠ Q') (hXR : X ≠ R') {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d X)
    (h : (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
      gammaPathVert X ⟨i, hi⟩) :
    (k < i ∧ t = i - k) ∨ (i < k ∧ t = r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 5 + i) := by
  rcases gammaSplitWalkV_eq_vert hb hbc hcd hk hkr P' Q' R' ht1 htm hi h with
    ⟨_, hres⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩
  · exact hres
  · exact absurd hZ hXP
  · exact absurd hZ hXQ
  · exact absurd hZ hXR

private lemma gammaSplitWalkV_eq_P {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P' Q' R' : GammaPath}
    (hPX : P' ≠ X) (hPQ : P' ≠ Q') (hPR : P' ≠ R') {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d P')
    (h : (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
      gammaPathVert P' ⟨i, hi⟩) :
    t = r + gammaPathLen a b c d P' + 1 - i := by
  rcases gammaSplitWalkV_eq_vert hb hbc hcd hk hkr P' Q' R' ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨_, ht⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩
  · exact absurd hZ hPX
  · exact ht
  · exact absurd hZ hPQ
  · exact absurd hZ hPR

private lemma gammaSplitWalkV_eq_Q {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P' Q' R' : GammaPath}
    (hQX : Q' ≠ X) (hQP : Q' ≠ P') (hQR : Q' ≠ R') {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d Q')
    (h : (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
      gammaPathVert Q' ⟨i, hi⟩) :
    t = r + gammaPathLen a b c d P' + 3 + i := by
  rcases gammaSplitWalkV_eq_vert hb hbc hcd hk hkr P' Q' R' ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨_, ht⟩ | ⟨hZ, _⟩
  · exact absurd hZ hQX
  · exact absurd hZ hQP
  · exact ht
  · exact absurd hZ hQR

private lemma gammaSplitWalkV_eq_R {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {X : GammaPath} {k r : ℕ} (hk : k < gammaPathLen a b c d X)
    (hkr : k + r + 1 = gammaPathLen a b c d X) {P' Q' R' : GammaPath}
    (hRX : R' ≠ X) (hRP : R' ≠ P') (hRQ : R' ≠ Q') {t : ℕ} (ht1 : 1 ≤ t)
    (htm : t < gammaPathLen a b c d X + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 4)
    {i : ℕ} (hi : i < gammaPathLen a b c d R')
    (h : (gammaSplitWalkV (a := a) hb hbc hcd X k r hk hkr P' Q' R').getVert t =
      gammaPathVert R' ⟨i, hi⟩) :
    t = r + gammaPathLen a b c d P' + gammaPathLen a b c d Q' +
      gammaPathLen a b c d R' + 3 - i := by
  rcases gammaSplitWalkV_eq_vert hb hbc hcd hk hkr P' Q' R' ht1 htm hi h with
    ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨hZ, _⟩ | ⟨_, ht⟩
  · exact absurd hZ hRX
  · exact absurd hZ hRP
  · exact absurd hZ hRQ
  · exact ht

/-- Avoiding pair at any internal vertex `gammaPathVert X ⟨k, hk⟩` (`k ≤ r`) in the bipartite
`a = 0` regime (Theorem `a0`). -/
theorem gammaSplit_avoiding_bipartite {b c d : ℕ} (hbip : (gammaGraph 0 b c d).IsBipartite)
    (hb : 2 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < b + c + 3)
    (X U V W : GammaPath) (hperm : [X, U, V, W].Perm [.A, .B, .C, .D]) (hU : U = .A)
    (hVW : gammaPathLen 0 b c d V ≤ gammaPathLen 0 b c d W) {k r : ℕ}
    (hk : k < gammaPathLen 0 b c d X) (hkr : k + r + 1 = gammaPathLen 0 b c d X)
    (hle : k ≤ r) :
    ∃ C₁ C₂ : (gammaGraph 0 b c d).Walk (gammaPathVert X ⟨k, hk⟩) (gammaPathVert X ⟨k, hk⟩),
      (gammaGraph 0 b c d).IsAvoidingPair C₁ C₂ := by
  have hb1 : 1 ≤ b := by omega
  obtain ⟨s0, t0, hbip_st⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
  obtain ⟨hXU, hXV, hXW, hUVne, hUWne, hVWne⟩ := nodup_four_ne (hperm.nodup_iff.mpr (by decide))
  have hsum : gammaPathLen 0 b c d X + gammaPathLen 0 b c d U + gammaPathLen 0 b c d V +
      gammaPathLen 0 b c d W = 0 + b + c + d := by
    simpa [Nat.add_assoc] using (hperm.map (gammaPathLen 0 b c d)).sum_eq
  have hlU0 : gammaPathLen 0 b c d U = 0 := by subst hU; rfl
  have hlV2 : 2 ≤ gammaPathLen 0 b c d V := by
    cases V with
    | A => exact absurd hU hUVne
    | B => simp; omega
    | C => simp; omega
    | D => simp; omega
  have hlW2 : 2 ≤ gammaPathLen 0 b c d W := by
    cases W with
    | A => exact absurd hU hUWne
    | B => simp; omega
    | C => simp; omega
    | D => simp; omega
  have hXle : gammaPathLen 0 b c d X ≤ d := by
    cases X <;> simp <;> omega
  have hr_bound : r ≤ gammaPathLen 0 b c d V + gammaPathLen 0 b c d W + 1 := by
    by_cases hXD : X = .D
    · have hDl : gammaPathLen 0 b c d X = d := by rw [hXD]; rfl
      omega
    · have hD := gammaPath_mem_of_perm hperm .D
      rcases hD with h | h | h | h
      · exact absurd h.symm hXD
      · exfalso; rw [← h] at hU; simp at hU
      · have hDl : gammaPathLen 0 b c d V = d := by rw [← h]; rfl
        omega
      · have hDl : gammaPathLen 0 b c d W = d := by rw [← h]; rfl
        omega
  by_cases hr_le : r ≤ k + 2
  · let C₁ := gammaSplitWalkU (a := 0) hb1 hbc hcd X k r hk hkr V W U
    let C₂ := gammaSplitWalkV (a := 0) hb1 hbc hcd X k r hk hkr U V W
    refine ⟨C₁, C₂,
      gammaSplitWalkU_isEulerian hb1 hbc hcd hk hkr ((perm_cycle3 X U V W).trans hperm),
      gammaSplitWalkV_isEulerian hb1 hbc hcd hk hkr hperm,
      AreAvoidingWalks.of_isBipartiteWith hbip_st
        (by simp [C₁, C₂, gammaSplitWalkU_length, gammaSplitWalkV_length]; omega)
        fun t ht1 htm heq ↦ ?_⟩
    rw [gammaSplitWalkU_length] at htm
    have htm2 : t < gammaPathLen 0 b c d X + gammaPathLen 0 b c d U + gammaPathLen 0 b c d V +
        gammaPathLen 0 b c d W + 4 := by omega
    rcases gammaVertex_cover (C₁.getVert t) with h1u | h1v | ⟨Z, i, h1Z⟩
    · rcases gammaSplitWalkU_eq_u hb1 hbc hcd hk hkr V W U ht1 htm h1u with ht | ht <;>
        rcases gammaSplitWalkV_eq_u hb1 hbc hcd hk hkr U V W ht1 htm2
          (h1u ▸ heq.symm) with ht' | ht' <;> omega
    · rcases gammaSplitWalkU_eq_v hb1 hbc hcd hk hkr V W U ht1 htm h1v with ht | ht <;>
        rcases gammaSplitWalkV_eq_v hb1 hbc hcd hk hkr U V W ht1 htm2
          (h1v ▸ heq.symm) with ht' | ht' <;> omega
    · have h2Z : C₂.getVert t = gammaPathVert Z i := heq.symm.trans h1Z
      rcases gammaPath_mem_of_perm hperm Z with rfl | rfl | rfl | rfl
      · have h1 := gammaSplitWalkU_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm i.isLt h1Z
        have h2 := gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm2 i.isLt h2Z
        rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have hi := i.isLt; omega
      · have h1 := gammaSplitWalkU_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
          ht1 htm i.isLt h1Z
        have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
          ht1 htm2 i.isLt h2Z
        omega
      · have h1 := gammaSplitWalkU_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
          ht1 htm i.isLt h1Z
        have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
          ht1 htm2 i.isLt h2Z
        omega
  · have hr_ge : k + 3 ≤ r := by omega
    let C₁ := gammaSplitWalkU (a := 0) hb1 hbc hcd X k r hk hkr U V W
    let C₂ := gammaSplitWalkV (a := 0) hb1 hbc hcd X k r hk hkr V W U
    refine ⟨C₁, C₂,
      gammaSplitWalkU_isEulerian hb1 hbc hcd hk hkr hperm,
      gammaSplitWalkV_isEulerian hb1 hbc hcd hk hkr ((perm_cycle3 X U V W).trans hperm),
      AreAvoidingWalks.of_isBipartiteWith hbip_st
        (by simp [C₁, C₂, gammaSplitWalkU_length, gammaSplitWalkV_length]; omega)
        fun t ht1 htm heq ↦ ?_⟩
    rw [gammaSplitWalkU_length] at htm
    have htm2 : t < gammaPathLen 0 b c d X + gammaPathLen 0 b c d V + gammaPathLen 0 b c d W +
        gammaPathLen 0 b c d U + 4 := by omega
    rcases gammaVertex_cover (C₁.getVert t) with h1u | h1v | ⟨Z, i, h1Z⟩
    · rcases gammaSplitWalkU_eq_u hb1 hbc hcd hk hkr U V W ht1 htm h1u with ht | ht <;>
        rcases gammaSplitWalkV_eq_u hb1 hbc hcd hk hkr V W U ht1 htm2
          (h1u ▸ heq.symm) with ht' | ht' <;> omega
    · rcases gammaSplitWalkU_eq_v hb1 hbc hcd hk hkr U V W ht1 htm h1v with ht | ht <;>
        rcases gammaSplitWalkV_eq_v hb1 hbc hcd hk hkr V W U ht1 htm2
          (h1v ▸ heq.symm) with ht' | ht' <;> omega
    · have h2Z : C₂.getVert t = gammaPathVert Z i := heq.symm.trans h1Z
      rcases gammaPath_mem_of_perm hperm Z with rfl | rfl | rfl | rfl
      · have h1 := gammaSplitWalkU_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm i.isLt h1Z
        have h2 := gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm2 i.isLt h2Z
        rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have hi := i.isLt; omega
      · have h1 := gammaSplitWalkU_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
          ht1 htm i.isLt h1Z
        have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
          ht1 htm2 i.isLt h2Z
        omega
      · have h1 := gammaSplitWalkU_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
          ht1 htm i.isLt h1Z
        have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
          ht1 htm2 i.isLt h2Z
        omega

/-- Avoiding pair at any internal vertex `gammaPathVert X ⟨k, hk⟩` (`k ≤ r`) in the general
`a ≥ 1`, `b ≥ a + 3`, `d < a + b + c + 3` regime (Theorem `ba3`). -/
theorem gammaSplit_avoiding_ba3 {a b c d : ℕ} (ha : 1 ≤ a) (hab : a + 3 ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d < a + b + c + 3) (X U V W : GammaPath)
    (hperm : [X, U, V, W].Perm [.A, .B, .C, .D])
    (hUV : gammaPathLen a b c d U ≤ gammaPathLen a b c d V)
    (hVW : gammaPathLen a b c d V ≤ gammaPathLen a b c d W) {k r : ℕ}
    (hk : k < gammaPathLen a b c d X) (hkr : k + r + 1 = gammaPathLen a b c d X)
    (hle : k ≤ r) :
    ∃ C₁ C₂ : (gammaGraph a b c d).Walk (gammaPathVert X ⟨k, hk⟩) (gammaPathVert X ⟨k, hk⟩),
      (gammaGraph a b c d).IsAvoidingPair C₁ C₂ := by
  have hb1 : 1 ≤ b := by omega
  obtain ⟨hXU, hXV, hXW, hUVne, hUWne, hVWne⟩ := nodup_four_ne (hperm.nodup_iff.mpr (by decide))
  have hsum : gammaPathLen a b c d X + gammaPathLen a b c d U + gammaPathLen a b c d V +
      gammaPathLen a b c d W = a + b + c + d := by
    simpa [Nat.add_assoc] using (hperm.map (gammaPathLen a b c d)).sum_eq
  have hUpos : 1 ≤ gammaPathLen a b c d U := by
    cases U <;> simp <;> omega
  have hVpos : 1 ≤ gammaPathLen a b c d V := by omega
  have hWpos : 1 ≤ gammaPathLen a b c d W := by omega
  have hXle : gammaPathLen a b c d X ≤ d := by
    cases X <;> simp <;> omega
  have hlV_ge : a + 3 ≤ gammaPathLen a b c d V := by
    by_cases hVA : V = .A
    · have hUA : U ≠ .A := hVA ▸ hUVne
      have hUge : a + 3 ≤ gammaPathLen a b c d U := by
        cases U with
        | A => exact absurd rfl hUA
        | B => simp; omega
        | C => simp; omega
        | D => simp; omega
      have hAl : gammaPathLen a b c d V = a := by rw [hVA]; rfl
      omega
    · cases V with
      | A => exact absurd rfl hVA
      | B => simp; omega
      | C => simp; omega
      | D => simp; omega
  have hr_bound : r ≤ gammaPathLen a b c d U + gammaPathLen a b c d V +
      gammaPathLen a b c d W + 1 := by
    by_cases hXD : X = .D
    · have hDl : gammaPathLen a b c d X = d := by rw [hXD]; rfl
      omega
    · have hD := gammaPath_mem_of_perm hperm .D
      rcases hD with h | h | h | h
      · exact absurd h.symm hXD
      · have hDl : gammaPathLen a b c d U = d := by rw [← h]; rfl
        omega
      · have hDl : gammaPathLen a b c d V = d := by rw [← h]; rfl
        omega
      · have hDl : gammaPathLen a b c d W = d := by rw [← h]; rfl
        omega
  have hr_split : r ≤ k + gammaPathLen a b c d V - 1 ∨
      k + gammaPathLen a b c d U + 3 ≤ r := by
    by_cases hXA : X = .A
    · have hAl : gammaPathLen a b c d X = a := by rw [hXA]; rfl
      omega
    · have hUA : U = .A := by
        rcases gammaPath_mem_of_perm hperm .A with h | h | h | h
        · exact absurd h.symm hXA
        · exact h.symm
        · exfalso; have hAl : gammaPathLen a b c d V = a := by rw [← h]; rfl
          omega
        · exfalso; have hAl : gammaPathLen a b c d W = a := by rw [← h]; rfl
          omega
      have hAl : gammaPathLen a b c d U = a := by rw [hUA]; rfl
      omega
  rcases hr_split with hr_le | hr_ge
  · let C₁ := gammaSplitWalkU (a := a) hb1 hbc hcd X k r hk hkr V W U
    let C₂ := gammaSplitWalkV (a := a) hb1 hbc hcd X k r hk hkr U V W
    refine ⟨C₁, C₂,
      gammaSplitWalkU_isEulerian hb1 hbc hcd hk hkr ((perm_cycle3 X U V W).trans hperm),
      gammaSplitWalkV_isEulerian hb1 hbc hcd hk hkr hperm,
      by simp [C₁, C₂, gammaSplitWalkU_length, gammaSplitWalkV_length]; omega,
      fun t ht1 htm ↦ ?_⟩
    rw [gammaSplitWalkU_length] at htm
    have htm2 : t < gammaPathLen a b c d X + gammaPathLen a b c d U + gammaPathLen a b c d V +
        gammaPathLen a b c d W + 4 := by omega
    rw [gammaConflict_def_eq]
    intro hcon
    rcases gammaVertex_cover (C₁.getVert t) with h1u | h1v | ⟨Z, i, h1Z⟩
    · rcases gammaSplitWalkU_eq_u hb1 hbc hcd hk hkr V W U ht1 htm h1u with ht | ht <;>
        rcases gammaConflict_u ha hb1 hbc hcd (h1u ▸ hcon) with h2u | ⟨Q, hQ, h2Q⟩
      · rcases gammaSplitWalkV_eq_u hb1 hbc hcd hk hkr U V W ht1 htm2 h2u with h | h <;>
          omega
      · rcases gammaPath_mem_of_perm hperm Q with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm2 hQ h2Q with
            ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXU.symm hUVne hUWne ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
            ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
            ht1 htm2 hQ h2Q
          omega
      · rcases gammaSplitWalkV_eq_u hb1 hbc hcd hk hkr U V W ht1 htm2 h2u with h | h <;>
          omega
      · rcases gammaPath_mem_of_perm hperm Q with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm2 hQ h2Q with
            ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXU.symm hUVne hUWne ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
            ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
            ht1 htm2 hQ h2Q
          omega
    · rcases gammaSplitWalkU_eq_v hb1 hbc hcd hk hkr V W U ht1 htm h1v with ht | ht <;>
        rcases gammaConflict_v ha hb1 hbc hcd (h1v ▸ hcon) with h2v | ⟨Q, hQ, h2Q⟩
      · rcases gammaSplitWalkV_eq_v hb1 hbc hcd hk hkr U V W ht1 htm2 h2v with h | h <;>
          omega
      · rcases gammaPath_mem_of_perm hperm Q with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXU.symm hUVne hUWne ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
            ht1 htm2 (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
            ht1 htm2 (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
      · rcases gammaSplitWalkV_eq_v hb1 hbc hcd hk hkr U V W ht1 htm2 h2v with h | h <;>
          omega
      · rcases gammaPath_mem_of_perm hperm Q with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXU.symm hUVne hUWne ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
            ht1 htm2 (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
            ht1 htm2 (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
    · rcases gammaConflict_vert i.isLt (h1Z ▸ hcon) with
        ⟨h2u, hi0⟩ | ⟨h2v, hilast⟩ | ⟨j, hj, h2Z, hij⟩
      · have h2 := gammaSplitWalkV_eq_u hb1 hbc hcd hk hkr U V W ht1 htm2 h2u
        rcases gammaPath_mem_of_perm hperm Z with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkU_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm i.isLt h1Z with
            ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_R hb1 hbc hcd hk hkr hXU.symm hUVne hUWne
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
      · have h2 := gammaSplitWalkV_eq_v hb1 hbc hcd hk hkr U V W ht1 htm2 h2v
        rcases gammaPath_mem_of_perm hperm Z with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkU_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm i.isLt h1Z with
            ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_R hb1 hbc hcd hk hkr hXU.symm hUVne hUWne
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
      · rcases gammaPath_mem_of_perm hperm Z with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkU_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm i.isLt h1Z with
            ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm2 hj h2Z with
              ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h1 := gammaSplitWalkU_eq_R hb1 hbc hcd hk hkr hXU.symm hUVne hUWne
            ht1 htm i.isLt h1Z
          have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXU.symm hUVne hUWne
            ht1 htm2 hj h2Z
          omega
        · have h1 := gammaSplitWalkU_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
            ht1 htm i.isLt h1Z
          have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
            ht1 htm2 hj h2Z
          omega
        · have h1 := gammaSplitWalkU_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
            ht1 htm i.isLt h1Z
          have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
            ht1 htm2 hj h2Z
          omega
  · let C₁ := gammaSplitWalkU (a := a) hb1 hbc hcd X k r hk hkr U V W
    let C₂ := gammaSplitWalkV (a := a) hb1 hbc hcd X k r hk hkr V W U
    refine ⟨C₁, C₂,
      gammaSplitWalkU_isEulerian hb1 hbc hcd hk hkr hperm,
      gammaSplitWalkV_isEulerian hb1 hbc hcd hk hkr ((perm_cycle3 X U V W).trans hperm),
      by simp [C₁, C₂, gammaSplitWalkU_length, gammaSplitWalkV_length]; omega,
      fun t ht1 htm ↦ ?_⟩
    rw [gammaSplitWalkU_length] at htm
    have htm2 : t < gammaPathLen a b c d X + gammaPathLen a b c d V + gammaPathLen a b c d W +
        gammaPathLen a b c d U + 4 := by omega
    rw [gammaConflict_def_eq]
    intro hcon
    rcases gammaVertex_cover (C₁.getVert t) with h1u | h1v | ⟨Z, i, h1Z⟩
    · rcases gammaSplitWalkU_eq_u hb1 hbc hcd hk hkr U V W ht1 htm h1u with ht | ht <;>
        rcases gammaConflict_u ha hb1 hbc hcd (h1u ▸ hcon) with h2u | ⟨Q, hQ, h2Q⟩
      · rcases gammaSplitWalkV_eq_u hb1 hbc hcd hk hkr V W U ht1 htm2 h2u with h | h <;>
          omega
      · rcases gammaPath_mem_of_perm hperm Q with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm2 hQ h2Q with
            ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXU.symm hUVne hUWne ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
            ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
            ht1 htm2 hQ h2Q
          omega
      · rcases gammaSplitWalkV_eq_u hb1 hbc hcd hk hkr V W U ht1 htm2 h2u with h | h <;>
          omega
      · rcases gammaPath_mem_of_perm hperm Q with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm2 hQ h2Q with
            ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXU.symm hUVne hUWne ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
            ht1 htm2 hQ h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
            ht1 htm2 hQ h2Q
          omega
    · rcases gammaSplitWalkU_eq_v hb1 hbc hcd hk hkr U V W ht1 htm h1v with ht | ht <;>
        rcases gammaConflict_v ha hb1 hbc hcd (h1v ▸ hcon) with h2v | ⟨Q, hQ, h2Q⟩
      · rcases gammaSplitWalkV_eq_v hb1 hbc hcd hk hkr V W U ht1 htm2 h2v with h | h <;>
          omega
      · rcases gammaPath_mem_of_perm hperm Q with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXU.symm hUVne hUWne ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
            ht1 htm2 (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
            ht1 htm2 (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
      · rcases gammaSplitWalkV_eq_v hb1 hbc hcd hk hkr V W U ht1 htm2 h2v with h | h <;>
          omega
      · rcases gammaPath_mem_of_perm hperm Q with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXU.symm hUVne hUWne ht1 htm2
            (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
            ht1 htm2 (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
        · have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
            ht1 htm2 (Nat.sub_lt hQ zero_lt_one) h2Q
          omega
    · rcases gammaConflict_vert i.isLt (h1Z ▸ hcon) with
        ⟨h2u, hi0⟩ | ⟨h2v, hilast⟩ | ⟨j, hj, h2Z, hij⟩
      · have h2 := gammaSplitWalkV_eq_u hb1 hbc hcd hk hkr V W U ht1 htm2 h2u
        rcases gammaPath_mem_of_perm hperm Z with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkU_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm i.isLt h1Z with
            ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_P hb1 hbc hcd hk hkr hXU.symm hUVne hUWne
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
      · have h2 := gammaSplitWalkV_eq_v hb1 hbc hcd hk hkr V W U ht1 htm2 h2v
        rcases gammaPath_mem_of_perm hperm Z with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkU_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm i.isLt h1Z with
            ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_P hb1 hbc hcd hk hkr hXU.symm hUVne hUWne
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
        · have h1 := gammaSplitWalkU_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
            ht1 htm i.isLt h1Z
          rcases h2 with h | h <;> omega
      · rcases gammaPath_mem_of_perm hperm Z with rfl | rfl | rfl | rfl
        · rcases gammaSplitWalkU_eq_X hb1 hbc hcd hk hkr hXU hXV hXW ht1 htm i.isLt h1Z with
            ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases gammaSplitWalkV_eq_X hb1 hbc hcd hk hkr hXV hXW hXU ht1 htm2 hj h2Z with
              ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have h1 := gammaSplitWalkU_eq_P hb1 hbc hcd hk hkr hXU.symm hUVne hUWne
            ht1 htm i.isLt h1Z
          have h2 := gammaSplitWalkV_eq_R hb1 hbc hcd hk hkr hXU.symm hUVne hUWne
            ht1 htm2 hj h2Z
          omega
        · have h1 := gammaSplitWalkU_eq_Q hb1 hbc hcd hk hkr hXV.symm hUVne.symm hVWne
            ht1 htm i.isLt h1Z
          have h2 := gammaSplitWalkV_eq_P hb1 hbc hcd hk hkr hXV.symm hVWne hUVne.symm
            ht1 htm2 hj h2Z
          omega
        · have h1 := gammaSplitWalkU_eq_R hb1 hbc hcd hk hkr hXW.symm hUWne.symm hVWne.symm
            ht1 htm i.isLt h1Z
          have h2 := gammaSplitWalkV_eq_Q hb1 hbc hcd hk hkr hXW.symm hVWne.symm hUWne.symm
            ht1 htm2 hj h2Z
          omega

end SplitTours

end Papers.arxiv_2304_11021
