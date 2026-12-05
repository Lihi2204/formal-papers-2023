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

public import Papers.arxiv_2312_10377.Defs

/-!
# Non-Word-Representability of $S(3, 3)$ and $S(3, k)$ for $k \ge 3$

This module formalizes Petyuk's theorem (cited in `arXiv:2312.10377v1`) that the simplified de
Bruijn graphs $S(3, k)$ and $S_0(3, k)$ are not word-representable for all $k \ge 3$, under
standard Lean axioms:

1. **Algebraic encoding of $S(3, 3)$**:
   `v27` embeds `Fin 27` injectively into `DeBruijnVertex (Fin 3) 3` via ternary base-3 digits,
   and `adj27` characterizes adjacency in `SimpleGraph.simplifiedDeBruijnGraph (Fin 3) 3`
   algebraically without case-splitting over all vertex pairs.
2. **Deductive semi-transitivity refutation**:
   Assuming `SimpleGraph.simplifiedDeBruijnGraph (Fin 3) 3` admits a semi-transitive orientation
   `D` with source `001` (`v27 1`), a verified deductive certificate (`Cert`) applies triangle
   acyclicity, non-clique 4-cycle/5-cycle opposite-orientation forcing
   (`Digraph.IsSemiTransitiveOrientationOf.cycle_opposite_of_not_isClique`), and 4-vertex
   shortcut elimination (`Digraph.IsSemiTransitive.adj_of_chain`) across 57 leaves to yield
   `not_isWordRepresentable_simplifiedDeBruijnGraph_three_three`.
3. **Upward alphabet transfer**:
   Using `isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff` and
   `not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le`, non-word-representability extends
   to `SimpleGraph.simplifiedDeBruijnGraph (Fin k) 3` and `subSimplifiedDeBruijnGraph 0 3 k` for
   all `k ≥ 3`.

## Main declarations

- `not_isWordRepresentable_simplifiedDeBruijnGraph_three_three`
- `not_isWordRepresentable_simplifiedDeBruijnGraph_three_of_le`
- `not_isWordRepresentable_subSimplifiedDeBruijnGraph_zero_three_of_le`

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 1.3 (`\label{S0n2-thm}`(iii)):
  `not_isWordRepresentable_simplifiedDeBruijnGraph_three_three`,
  `not_isWordRepresentable_simplifiedDeBruijnGraph_three_of_le`,
  `not_isWordRepresentable_subSimplifiedDeBruijnGraph_zero_three_of_le`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

open SimpleGraph

section AlgebraicModel

private def v27 (i : Fin 27) : DeBruijnVertex (Fin 3) 3 :=
  DeBruijnVertex.mk
    [⟨i.val / 9, by omega⟩, ⟨(i.val / 3) % 3, by omega⟩, ⟨i.val % 3, by omega⟩] rfl

private def v27Nat (n : ℕ) : DeBruijnVertex (Fin 3) 3 :=
  v27 ⟨n % 27, Nat.mod_lt n (by decide)⟩

private lemma v27_injective : Function.Injective v27 := by
  intro i j h
  have hv := congrArg DeBruijnVertex.val h
  simp only [v27, DeBruijnVertex.val_mk, List.cons.injEq, and_true] at hv
  have h0 := congrArg Fin.val hv.1
  have h1 := congrArg Fin.val hv.2.1
  have h2 := congrArg Fin.val hv.2.2
  dsimp at h0 h1 h2
  apply Fin.ext
  omega

private def adj27Nat (i j : ℕ) : Bool :=
  i != j &&
    (((i / 3) % 3 == j / 9 && i % 3 == (j / 3) % 3) ||
      ((j / 3) % 3 == i / 9 && j % 3 == (i / 3) % 3))

private def adj27 (i j : Fin 27) : Bool :=
  adj27Nat i.val j.val

private lemma deBruijnAdj_v27_iff (i j : Fin 27) :
    DeBruijnAdj (v27 i) (v27 j) ↔
      (i.val / 3) % 3 = j.val / 9 ∧ i.val % 3 = (j.val / 3) % 3 := by
  rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)]
  simp only [v27, DeBruijnVertex.val_mk, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons.injEq, and_true, Fin.ext_iff]

private lemma simplifiedDeBruijnGraph_adj_v27_iff (i j : Fin 27) :
    (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27 i) (v27 j) ↔ adj27 i j = true := by
  rw [simplifiedDeBruijnGraph_adj, v27_injective.ne_iff, deBruijnAdj_v27_iff,
    deBruijnAdj_v27_iff]
  simp only [adj27, adj27Nat, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    ne_eq, Fin.ext_iff]

private lemma adj_v27Nat_of_adj27Nat {i j : ℕ} (hi : i < 27) (hj : j < 27)
    (h : adj27Nat i j = true) :
    (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat i) (v27Nat j) := by
  have hfin : adj27 ⟨i, hi⟩ ⟨j, hj⟩ = true := h
  simpa [v27Nat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
    (simplifiedDeBruijnGraph_adj_v27_iff ⟨i, hi⟩ ⟨j, hj⟩).mpr hfin

private lemma not_adj_v27Nat_of_not_adj27Nat {i j : ℕ} (hi : i < 27) (hj : j < 27)
    (h : adj27Nat i j = false) :
    ¬ (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat i) (v27Nat j) := by
  have hfin : adj27 ⟨i, hi⟩ ⟨j, hj⟩ ≠ true := by simp [adj27, h]
  simpa [v27Nat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
    mt (simplifiedDeBruijnGraph_adj_v27_iff ⟨i, hi⟩ ⟨j, hj⟩).mp hfin

end AlgebraicModel

section SemiTransitiveForcing

private lemma force_c3 {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hac : G.Adj a c) :
    D.Adj a c := by
  rcases hD.1.adj_or_adj_of_adj hac with h | hca
  · exact h
  · exact absurd ((Relation.TransGen.single hab |>.tail hbc).tail hca) (hD.isAcyclic a)

private lemma force_c4 {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c d : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnoclique : ¬ G.Adj a c ∨ ¬ G.Adj b d) :
    D.Adj a d ∧ D.Adj d c := by
  refine hD.cycle_opposite_of_not_isClique [a, b, c, d] (by simp) (fun i hi ↦ ?_) ?_
    (fun i hi ↦ ?_)
  · rcases i with _ | _ | _ | _ | i
    · exact hD.1.adj_of_adj hab
    · exact hD.1.adj_of_adj hbc
    · exact hcd
    · simpa using hda
    · simp at hi; omega
  · rcases hnoclique with hnac | hnbd
    · exact ⟨0, 2, by simp, by simp, by decide, hnac⟩
    · exact ⟨1, 3, by simp, by simp, by decide, hnbd⟩
  · rcases i with _ | _ | i
    · exact hab
    · exact hbc
    · simp at hi; omega

private lemma shortcut4_absurd {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c d : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (had : D.Adj a d)
    (hn : ¬ G.Adj a c ∨ ¬ G.Adj b d) : False := by
  let l : List V := [a, b, c, d]
  have hch : l.IsChain D.Adj :=
    List.isChain_cons_cons.mpr ⟨hab,
      List.isChain_cons_cons.mpr ⟨hbc,
        List.isChain_cons_cons.mpr ⟨hcd, List.isChain_singleton _⟩⟩⟩
  have hcord : ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, D.Adj x y := by
    intro x hx y hy
    simp only [l, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton] at hx hy
    obtain rfl := Option.some.inj hx.symm
    obtain rfl := Option.some.inj hy.symm
    exact had
  have hac : D.Adj a c :=
    hD.isSemiTransitive.adj_of_chain (by simp [l]) hch hcord (i := 0) (j := 2)
      (by simp [l]) (by simp [l]) (by decide)
  have hbd : D.Adj b d :=
    hD.isSemiTransitive.adj_of_chain (by simp [l]) hch hcord (i := 1) (j := 3)
      (by simp [l]) (by simp [l]) (by decide)
  rcases hn with hnac | hnbd
  · exact hnac (hD.1.adj_of_adj hac)
  · exact hnbd (hD.1.adj_of_adj hbd)

private lemma force_c5 {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c d e : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a)
    (hnoclique : ¬ G.Adj a c ∨ ¬ G.Adj a d ∨ ¬ G.Adj b d ∨ ¬ G.Adj b e ∨ ¬ G.Adj c e) :
    D.Adj a e ∧ D.Adj e d := by
  refine hD.cycle_opposite_of_not_isClique [a, b, c, d, e] (by simp) (fun i hi ↦ ?_) ?_
    (fun i hi ↦ ?_)
  · rcases i with _ | _ | _ | _ | _ | i
    · exact hD.1.adj_of_adj hab
    · exact hD.1.adj_of_adj hbc
    · exact hD.1.adj_of_adj hcd
    · exact hde
    · simpa using hea
    · simp at hi; omega
  · rcases hnoclique with h | h | h | h | h
    · exact ⟨0, 2, by simp, by simp, by decide, h⟩
    · exact ⟨0, 3, by simp, by simp, by decide, h⟩
    · exact ⟨1, 3, by simp, by simp, by decide, h⟩
    · exact ⟨1, 4, by simp, by simp, by decide, h⟩
    · exact ⟨2, 4, by simp, by simp, by decide, h⟩
  · rcases i with _ | _ | _ | i
    · exact hab
    · exact hbc
    · exact hcd
    · simp at hi; omega

end SemiTransitiveForcing

section DeductiveCertificate

private inductive Step : Type
  | c3 (a b c : ℕ)
  | c4a (a b c d : ℕ)
  | c4b (a b c d : ℕ)
  | c5 (a b c d e : ℕ)

private inductive Kill : Type
  | contraC4A1 (a b c d : ℕ)
  | contraC4A2 (a b c d : ℕ)
  | contraC5A1 (a b c d e : ℕ)
  | contraC5A2 (a b c d e : ℕ)
  | contraP4 (a b c d : ℕ)

private inductive Cert : Type
  | branch (u v : ℕ) (left right : Cert)
  | sub (steps : List Step) (next : Cert)
  | leaf (steps : List Step) (kill : Kill)

private def hasEdge (S : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  S.any fun p ↦ p.1 == a && p.2 == b

private def nonClique4 (a b c d : ℕ) : Bool :=
  !(adj27Nat a c) || !(adj27Nat b d)

private def nonClique5 (a b c d e : ℕ) : Bool :=
  !(adj27Nat a c) || !(adj27Nat a d) || !(adj27Nat b d) || !(adj27Nat b e) || !(adj27Nat c e)

private def Step.apply (S : List (ℕ × ℕ)) : Step → Option (List (ℕ × ℕ))
  | .c3 a b c =>
    if hasEdge S a b && hasEdge S b c && adj27Nat a c then some ((a, c) :: S) else none
  | .c4a a b c d =>
    if d < 27 && hasEdge S a b && hasEdge S b c && adj27Nat c d && adj27Nat d a &&
        nonClique4 a b c d then
      some ((a, d) :: (d, c) :: S)
    else none
  | .c4b a b c d =>
    if hasEdge S a b && hasEdge S c d && hasEdge S a d && adj27Nat b c &&
        nonClique4 a b c d then
      some ((c, b) :: S)
    else none
  | .c5 a b c d e =>
    if e < 27 && hasEdge S a b && hasEdge S b c && hasEdge S c d && adj27Nat d e &&
        adj27Nat e a && nonClique5 a b c d e then
      some ((a, e) :: (e, d) :: S)
    else none

private def applySteps (S : List (ℕ × ℕ)) : List Step → Option (List (ℕ × ℕ))
  | [] => some S
  | st :: rest =>
    match st.apply S with
    | none => none
    | some S' => applySteps S' rest

private def Kill.check (S : List (ℕ × ℕ)) : Kill → Bool
  | .contraC4A1 a b c d =>
    hasEdge S a b && hasEdge S b c && hasEdge S d a && adj27Nat c d && nonClique4 a b c d
  | .contraC4A2 a b c d =>
    hasEdge S a b && hasEdge S b c && hasEdge S c d && adj27Nat d a && nonClique4 a b c d
  | .contraC5A1 a b c d e =>
    hasEdge S a b && hasEdge S b c && hasEdge S c d && hasEdge S e a && adj27Nat d e &&
      nonClique5 a b c d e
  | .contraC5A2 a b c d e =>
    hasEdge S a b && hasEdge S b c && hasEdge S c d && hasEdge S d e && adj27Nat e a &&
      nonClique5 a b c d e
  | .contraP4 a b c d =>
    hasEdge S a b && hasEdge S b c && hasEdge S c d && hasEdge S a d && nonClique4 a b c d

private def Cert.check (S : List (ℕ × ℕ)) : Cert → Bool
  | .branch u v left right =>
    u < 27 && v < 27 && adj27Nat u v && left.check ((u, v) :: S) && right.check ((v, u) :: S)
  | .sub steps next =>
    match applySteps S steps with
    | none => false
    | some S' => next.check S'
  | .leaf steps kill =>
    match applySteps S steps with
    | none => false
    | some S' => kill.check S'

private def ValidState (D : Digraph (DeBruijnVertex (Fin 3) 3)) (S : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, p.1 < 27 ∧ p.2 < 27 ∧ D.Adj (v27Nat p.1) (v27Nat p.2)

private lemma hasEdge_sound {D : Digraph (DeBruijnVertex (Fin 3) 3)} {S : List (ℕ × ℕ)}
    (hS : ValidState D S) {a b : ℕ} (h : hasEdge S a b = true) :
    a < 27 ∧ b < 27 ∧ D.Adj (v27Nat a) (v27Nat b) := by
  simp only [hasEdge, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨x, y⟩, hmem, rfl, rfl⟩ := h
  exact hS (x, y) hmem

private lemma nonClique4_sound {a b c d : ℕ} (ha : a < 27) (hb : b < 27) (hc : c < 27)
    (hd : d < 27) (h : nonClique4 a b c d = true) :
    ¬ (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat a) (v27Nat c) ∨
      ¬ (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat b) (v27Nat d) := by
  simp only [nonClique4, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h1 | h2
  · exact .inl (not_adj_v27Nat_of_not_adj27Nat ha hc h1)
  · exact .inr (not_adj_v27Nat_of_not_adj27Nat hb hd h2)

private lemma nonClique5_sound {a b c d e : ℕ} (ha : a < 27) (hb : b < 27) (hc : c < 27)
    (hd : d < 27) (he : e < 27) (h : nonClique5 a b c d e = true) :
    ¬ (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat a) (v27Nat c) ∨
      ¬ (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat a) (v27Nat d) ∨
      ¬ (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat b) (v27Nat d) ∨
      ¬ (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat b) (v27Nat e) ∨
      ¬ (simplifiedDeBruijnGraph (Fin 3) 3).Adj (v27Nat c) (v27Nat e) := by
  simp only [nonClique5, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · exact .inl (not_adj_v27Nat_of_not_adj27Nat ha hc h1)
  · exact .inr (.inl (not_adj_v27Nat_of_not_adj27Nat ha hd h2))
  · exact .inr (.inr (.inl (not_adj_v27Nat_of_not_adj27Nat hb hd h3)))
  · exact .inr (.inr (.inr (.inl (not_adj_v27Nat_of_not_adj27Nat hb he h4))))
  · exact .inr (.inr (.inr (.inr (not_adj_v27Nat_of_not_adj27Nat hc he h5))))

private lemma Step.sound {D : Digraph (DeBruijnVertex (Fin 3) 3)}
    (hD : D.IsSemiTransitiveOrientationOf (simplifiedDeBruijnGraph (Fin 3) 3))
    {S S' : List (ℕ × ℕ)} (hS : ValidState D S) {st : Step}
    (h : st.apply S = some S') : ValidState D S' := by
  cases st with
  | c3 a b c =>
    simp only [Step.apply] at h
    split_ifs at h with hpre
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true] at hpre
    obtain ⟨⟨hab, hbc⟩, hac⟩ := hpre
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨_, hc, hbcD⟩ := hasEdge_sound hS hbc
    have hacD := force_c3 hD habD hbcD (adj_v27Nat_of_adj27Nat ha hc hac)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨ha, hc, hacD⟩
    · exact hS p hp'
  | c4a a b c d =>
    simp only [Step.apply] at h
    split_ifs at h with hpre
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
    obtain ⟨⟨⟨⟨⟨hd, hab⟩, hbc⟩, hcd⟩, hda⟩, hnc⟩ := hpre
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨_, hc, hbcD⟩ := hasEdge_sound hS hbc
    obtain ⟨hadD, hdcD⟩ := force_c4 hD habD hbcD
      (adj_v27Nat_of_adj27Nat hc hd hcd) (adj_v27Nat_of_adj27Nat hd ha hda)
      (nonClique4_sound ha hb hc hd hnc)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨ha, hd, hadD⟩
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact ⟨hd, hc, hdcD⟩
      · exact hS p hp''
  | c4b a b c d =>
    simp only [Step.apply] at h
    split_ifs at h with hpre
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true] at hpre
    obtain ⟨⟨⟨⟨hab, hcd⟩, had⟩, hbc⟩, hnc⟩ := hpre
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨hc, hd, hcdD⟩ := hasEdge_sound hS hcd
    obtain ⟨_, _, hadD⟩ := hasEdge_sound hS had
    have hcbD : D.Adj (v27Nat c) (v27Nat b) := by
      rcases hD.1.adj_or_adj_of_adj (adj_v27Nat_of_adj27Nat hb hc hbc) with hbcD | hcbD
      · exact False.elim (shortcut4_absurd hD habD hbcD hcdD hadD
          (nonClique4_sound ha hb hc hd hnc))
      · exact hcbD
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hc, hb, hcbD⟩
    · exact hS p hp'
  | c5 a b c d e =>
    simp only [Step.apply] at h
    split_ifs at h with hpre
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
    obtain ⟨⟨⟨⟨⟨⟨he, hab⟩, hbc⟩, hcd⟩, hde⟩, hea⟩, hnc⟩ := hpre
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨_, hc, hbcD⟩ := hasEdge_sound hS hbc
    obtain ⟨_, hd, hcdD⟩ := hasEdge_sound hS hcd
    obtain ⟨haeD, hedD⟩ := force_c5 hD habD hbcD hcdD
      (adj_v27Nat_of_adj27Nat hd he hde) (adj_v27Nat_of_adj27Nat he ha hea)
      (nonClique5_sound ha hb hc hd he hnc)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨ha, he, haeD⟩
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact ⟨he, hd, hedD⟩
      · exact hS p hp''

private lemma applySteps_sound {D : Digraph (DeBruijnVertex (Fin 3) 3)}
    (hD : D.IsSemiTransitiveOrientationOf (simplifiedDeBruijnGraph (Fin 3) 3))
    {S S' : List (ℕ × ℕ)} (hS : ValidState D S) {steps : List Step}
    (h : applySteps S steps = some S') : ValidState D S' := by
  induction steps generalizing S with
  | nil =>
    simp only [applySteps, Option.some.injEq] at h
    exact h ▸ hS
  | cons st rest ih =>
    simp only [applySteps] at h
    cases hst : st.apply S with
    | none => simp [hst] at h
    | some S₁ =>
      simp only [hst] at h
      exact ih (Step.sound hD hS hst) h

private lemma Kill.sound {D : Digraph (DeBruijnVertex (Fin 3) 3)}
    (hD : D.IsSemiTransitiveOrientationOf (simplifiedDeBruijnGraph (Fin 3) 3))
    {S : List (ℕ × ℕ)} (hS : ValidState D S) {k : Kill}
    (h : k.check S = true) : False := by
  cases k with
  | contraC4A1 a b c d =>
    simp only [Kill.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hab, hbc⟩, hda⟩, hcd⟩, hnc⟩ := h
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨_, hc, hbcD⟩ := hasEdge_sound hS hbc
    obtain ⟨hd, _, hdaD⟩ := hasEdge_sound hS hda
    obtain ⟨hadD, _⟩ := force_c4 hD habD hbcD (adj_v27Nat_of_adj27Nat hc hd hcd)
      (hD.1.adj_of_adj hdaD) (nonClique4_sound ha hb hc hd hnc)
    exact hD.1.isOriented.not_adj_symm hadD hdaD
  | contraC4A2 a b c d =>
    simp only [Kill.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hda⟩, hnc⟩ := h
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨_, hc, hbcD⟩ := hasEdge_sound hS hbc
    obtain ⟨_, hd, hcdD⟩ := hasEdge_sound hS hcd
    obtain ⟨_, hdcD⟩ := force_c4 hD habD hbcD (hD.1.adj_of_adj hcdD)
      (adj_v27Nat_of_adj27Nat hd ha hda) (nonClique4_sound ha hb hc hd hnc)
    exact hD.1.isOriented.not_adj_symm hcdD hdcD
  | contraC5A1 a b c d e =>
    simp only [Kill.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hea⟩, hde⟩, hnc⟩ := h
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨_, hc, hbcD⟩ := hasEdge_sound hS hbc
    obtain ⟨_, hd, hcdD⟩ := hasEdge_sound hS hcd
    obtain ⟨he, _, heaD⟩ := hasEdge_sound hS hea
    obtain ⟨haeD, _⟩ := force_c5 hD habD hbcD hcdD (adj_v27Nat_of_adj27Nat hd he hde)
      (hD.1.adj_of_adj heaD) (nonClique5_sound ha hb hc hd he hnc)
    exact hD.1.isOriented.not_adj_symm haeD heaD
  | contraC5A2 a b c d e =>
    simp only [Kill.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hea⟩, hnc⟩ := h
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨_, hc, hbcD⟩ := hasEdge_sound hS hbc
    obtain ⟨_, hd, hcdD⟩ := hasEdge_sound hS hcd
    obtain ⟨_, he, hdeD⟩ := hasEdge_sound hS hde
    obtain ⟨_, hedD⟩ := force_c5 hD habD hbcD hcdD (hD.1.adj_of_adj hdeD)
      (adj_v27Nat_of_adj27Nat he ha hea) (nonClique5_sound ha hb hc hd he hnc)
    exact hD.1.isOriented.not_adj_symm hdeD hedD
  | contraP4 a b c d =>
    simp only [Kill.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, had⟩, hnc⟩ := h
    obtain ⟨ha, hb, habD⟩ := hasEdge_sound hS hab
    obtain ⟨_, hc, hbcD⟩ := hasEdge_sound hS hbc
    obtain ⟨_, hd, hcdD⟩ := hasEdge_sound hS hcd
    obtain ⟨_, _, hadD⟩ := hasEdge_sound hS had
    exact shortcut4_absurd hD habD hbcD hcdD hadD (nonClique4_sound ha hb hc hd hnc)

private lemma Cert.sound {D : Digraph (DeBruijnVertex (Fin 3) 3)}
    (hD : D.IsSemiTransitiveOrientationOf (simplifiedDeBruijnGraph (Fin 3) 3))
    {c : Cert} {S : List (ℕ × ℕ)} (hS : ValidState D S) (hc : c.check S = true) : False := by
  induction c generalizing S with
  | branch u v left right ihL ihR =>
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hu, hv⟩, huv⟩, hL⟩, hR⟩ := hc
    have hadjG := adj_v27Nat_of_adj27Nat hu hv huv
    rcases hD.1.adj_or_adj_of_adj hadjG with huvD | hvuD
    · refine ihL ?_ hL
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hu, hv, huvD⟩
      · exact hS p hp'
    · refine ihR ?_ hR
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hv, hu, hvuD⟩
      · exact hS p hp'
  | sub steps next ih =>
    simp only [Cert.check] at hc
    cases hst : applySteps S steps with
    | none => simp [hst] at hc
    | some S' =>
      simp only [hst] at hc
      exact ih (applySteps_sound hD hS hst) hc
  | leaf steps kill =>
    simp only [Cert.check] at hc
    cases hst : applySteps S steps with
    | none => simp [hst] at hc
    | some S' =>
      simp only [hst] at hc
      exact Kill.sound hD (applySteps_sound hD hS hst) hc

end DeductiveCertificate

section PetyukS33Proof

private def initState : List (ℕ × ℕ) :=
  [(1, 0), (1, 3), (1, 4), (1, 5), (1, 9), (1, 18)]

private def mainCert : Cert :=
  (.branch 5 10
    (.sub
      [.c4a 1 5 10 3, .c4a 1 5 10 4]
      (.branch 3 9
        (.sub
          [.c4a 1 3 9 0, .c4b 1 18 0 9]
          (.branch 10 12
            (.sub
              [.c3 4 10 12, .c4a 3 10 12 9, .c4a 3 10 12 11, .c4a 4 10 12 13]
              (.branch 11 21
                (.sub
                  [.c4a 3 11 21 9, .c4a 3 11 21 10, .c4a 5 10 21 16]
                  (.branch 7 21
                    (.branch 7 11
                      (.leaf
                        [.c4a 7 11 12 22, .c4b 7 22 16 21, .c4b 4 13 22 12, .c4a 16 22 13 14,
                         .c5 1 5 16 14 4]
                        (.contraC4A2 4 14 13 12))
                      (.branch 0 2
                        (.leaf
                          [.c4a 1 0 2 9, .c4b 9 2 7 21, .c4a 11 7 2 6, .c5 1 3 11 6 18]
                          (.contraP4 0 18 6 2))
                        (.leaf
                          [.c4a 2 0 18 6, .c5 2 0 9 21 7, .c4b 2 6 11 7]
                          (.contraC5A1 3 11 6 18 1))))
                    (.leaf
                      [.c4a 9 21 7 2, .c4a 16 21 7 23, .c4a 0 9 2 18, .c4a 5 16 23 15,
                       .c4a 15 23 7 20, .c4a 1 5 15 18, .c4a 18 15 20 6, .c4a 6 20 7 2]
                      (.contraC4A2 0 18 6 2))))
                (.sub
                  [.c4b 3 9 21 11, .c4b 3 10 21 11]
                  (.branch 7 21
                    (.leaf
                      [.c4a 7 21 9 2, .c4b 1 0 2 9, .c4a 2 0 18 6, .c4a 7 2 6 11]
                      (.contraC5A1 3 11 6 18 1))
                    (.branch 21 25
                      (.branch 7 11
                        (.leaf
                          [.c4a 7 11 12 22, .c4a 21 7 22 16, .c4b 4 13 22 12, .c4b 21 16 5 10,
                           .c4a 16 22 13 14, .c5 1 5 16 14 4]
                          (.contraC4A2 4 14 13 12))
                        (.branch 0 2
                          (.leaf
                            [.c4a 1 0 2 9, .c4a 21 9 2 7, .c4a 11 7 2 6, .c5 1 3 11 6 18]
                            (.contraP4 0 18 6 2))
                          (.leaf
                            [.c3 2 0 9, .c4a 2 0 18 6, .c4b 21 7 2 9, .c4b 2 6 11 7]
                            (.contraC5A1 3 11 6 18 1))))
                      (.leaf
                        [.c4a 25 21 7 22, .c4a 25 21 11 8, .c5 25 21 9 12 22, .c4b 22 7 11 12,
                         .c4a 8 11 7 2, .c4b 21 9 2 7, .c4b 1 0 2 9, .c4a 2 0 18 6, .c4b 2 6 11 7]
                        (.contraC5A1 3 11 6 18 1)))))))
            (.sub
              [.c4b 3 9 12 10, .c4b 1 4 12 9]
              (.branch 12 22
                (.branch 13 22
                  (.sub
                    [.c4b 12 4 13 22, .c4a 13 4 10 12, .c4a 13 12 4 14, .c4a 13 12 22 14]
                    (.branch 6 18
                      (.branch 14 15
                        (.branch 5 15
                          (.leaf
                            [.c4a 1 5 15 18, .c4a 6 18 15 19, .c4b 14 4 19 15, .c4b 1 3 19 4,
                             .c5 6 19 3 9 2, .c4b 6 2 0 18]
                            (.contraC4A1 0 2 9 1))
                          (.leaf
                            [.c4a 14 15 5 16, .c4a 13 14 16 22]
                            (.contraC5A2 12 22 16 5 10)))
                        (.leaf
                          [.c4a 15 14 4 19, .c5 15 14 4 10 5, .c4b 1 3 19 4, .c4b 1 18 15 5,
                           .c4b 15 19 6 18, .c5 6 19 3 9 2, .c4b 6 2 0 18]
                          (.contraC4A1 0 2 9 1)))
                      (.leaf
                        [.c4a 0 18 6 2, .c4a 1 0 2 9, .c4a 1 0 2 18, .c5 3 9 2 6 19, .c4a 1 3 19 4,
                         .c4a 1 3 19 5, .c4a 14 4 19 15, .c4a 15 19 6 18, .c4b 1 5 15 18,
                         .c4a 14 15 5 16, .c4a 13 14 16 22]
                        (.contraC5A2 12 22 16 5 10))))
                  (.sub
                    [.c4a 12 22 13 4]
                    (.branch 14 22
                      (.sub
                        [.c3 14 22 13, .c4b 12 4 14 22]
                        (.branch 6 18
                          (.branch 14 15
                            (.branch 5 15
                              (.leaf
                                [.c4a 1 5 15 18, .c4a 6 18 15 19, .c4b 14 4 19 15, .c4b 1 3 19 4,
                                 .c5 6 19 3 9 2, .c4b 6 2 0 18]
                                (.contraC4A1 0 2 9 1))
                              (.leaf
                                [.c4a 14 15 5 16, .c4b 14 16 22 13]
                                (.contraC5A2 12 22 16 5 10)))
                            (.leaf
                              [.c4a 15 14 4 19, .c5 15 14 4 10 5, .c4b 1 3 19 4, .c4b 1 18 15 5,
                               .c4b 15 19 6 18, .c5 6 19 3 9 2, .c4b 6 2 0 18]
                              (.contraC4A1 0 2 9 1)))
                          (.leaf
                            [.c4a 0 18 6 2, .c4a 1 0 2 9, .c4a 1 0 2 18, .c5 3 9 2 6 19,
                             .c4a 1 3 19 4, .c4a 1 3 19 5, .c4a 14 4 19 15, .c4a 15 19 6 18,
                             .c4b 1 5 15 18, .c4a 14 15 5 16, .c4b 14 16 22 13]
                            (.contraC5A2 12 22 16 5 10))))
                      (.sub
                        [.c4a 12 22 14 13, .c4a 22 13 14 16]
                        (.branch 5 16
                          (.sub
                            [.c4a 5 16 14 15, .c4a 1 5 15 18]
                            (.branch 6 18
                              (.leaf
                                [.c4a 6 18 15 19, .c4a 19 15 14 4, .c4b 1 3 19 4, .c5 6 19 3 9 2,
                                 .c4b 6 2 0 18]
                                (.contraC4A1 0 2 9 1))
                              (.leaf
                                [.c4a 0 18 6 2, .c4a 1 0 2 9, .c5 3 9 2 6 19, .c4a 1 3 19 4,
                                 .c4b 18 15 19 6]
                                (.contraC4A2 4 19 15 14))))
                          (.leaf [] (.contraC5A2 12 22 16 5 10)))))))
                (.leaf
                  [.c4a 22 12 4 13, .c4a 22 12 4 14, .c4a 13 4 10 12, .c4b 22 14 13 12,
                   .c4a 22 13 14 16, .c5 16 14 4 10 21, .c4a 22 16 21 7, .c4b 3 9 21 10,
                   .c4a 7 21 9 2, .c4b 1 0 2 9, .c4a 2 0 18 6, .c4a 7 2 6 20, .c4a 20 6 18 15,
                   .c4a 7 20 15 23, .c4b 1 5 15 18, .c4b 7 23 16 21]
                  (.contraC4A2 16 23 15 5))))))
        (.sub
          [.c4b 1 0 9 3, .c4a 9 3 10 12, .c4a 9 3 10 21, .c4a 1 9 0 18, .c4a 1 9 12 4]
          (.branch 12 22
            (.leaf
              [.c4a 4 12 22 13, .c4a 4 12 22 14, .c4b 4 13 12 10, .c4b 12 13 14 22,
               .c4a 14 13 22 16, .c5 1 4 14 16 5, .c4b 5 16 21 10, .c4a 21 16 22 7, .c4a 9 21 7 2,
               .c4a 1 9 2 0, .c4a 1 9 2 18, .c4a 18 0 2 6, .c4a 6 2 7 11, .c5 1 18 6 11 3,
               .c4a 11 7 22 12]
              (.contraC4A1 3 11 12 9))
            (.branch 7 21
              (.branch 21 25
                (.leaf
                  [.c4a 7 21 25 22, .c4a 7 22 12 11, .c4b 9 3 11 12, .c4b 9 21 11 12,
                   .c4a 11 21 25 8, .c4a 7 11 8 2, .c4b 7 2 9 21, .c4a 1 9 2 0, .c4a 1 9 2 18,
                   .c4a 18 0 2 6, .c4a 6 2 8 11]
                  (.contraC5A2 1 18 6 11 3))
                (.branch 22 25
                  (.sub
                    [.c4a 22 25 21 16, .c4a 16 21 10 5]
                    (.branch 4 13
                      (.leaf
                        [.c4b 4 13 12 10, .c4b 4 13 22 12, .c4a 4 12 13 14, .c4a 22 12 13 14,
                         .c4b 22 16 14 13]
                        (.contraC5A2 1 4 14 16 5))
                      (.leaf
                        [.c3 13 4 12, .c4a 13 4 12 22, .c4a 13 22 16 14, .c4b 13 14 4 12]
                        (.contraC5A2 1 4 14 16 5))))
                  (.sub
                    [.c4b 25 22 7 21, .c4a 7 22 12 11, .c4b 9 3 11 12]
                    (.branch 0 2
                      (.leaf
                        [.c3 9 0 2, .c4a 18 0 2 6, .c4b 9 2 7 21, .c4b 7 11 6 2]
                        (.contraC5A2 1 18 6 11 3))
                      (.leaf
                        [.c4b 1 9 2 0, .c4a 2 9 21 7, .c4a 2 7 11 6, .c4b 2 6 18 0]
                        (.contraC5A2 1 18 6 11 3))))))
              (.leaf
                [.c4a 9 21 7 2, .c4a 1 9 2 0, .c4a 1 9 2 18, .c4a 18 0 2 6, .c4a 6 2 7 11,
                 .c5 1 18 6 11 3, .c4b 3 11 12 10]
                (.contraC4A1 12 11 7 22)))))))
    (.sub
      [.c4b 1 3 10 5, .c4b 1 4 10 5]
      (.branch 3 9
        (.sub
          [.c4a 1 3 9 0, .c4a 10 3 9 12, .c4a 10 3 9 21, .c4b 1 18 0 9, .c4b 1 4 12 9]
          (.branch 7 21
            (.leaf
              [.c4a 7 21 9 2, .c4b 1 0 2 9, .c4a 2 0 18 6, .c4a 7 2 6 20, .c4a 20 6 18 15,
               .c4a 7 20 15 23, .c4b 1 5 15 18, .c4a 23 15 5 16, .c4a 7 23 16 21]
              (.contraP4 10 21 16 5))
            (.branch 2 18
              (.sub
                [.c4b 0 9 2 18, .c4b 1 0 2 18, .c4b 21 7 2 9, .c4a 2 0 18 6]
                (.branch 15 18
                  (.sub
                    [.c4b 1 5 15 18]
                    (.branch 5 16
                      (.leaf
                        [.c4a 10 5 16 21, .c4a 15 5 16 23, .c4b 21 7 23 16, .c4a 15 23 7 20,
                         .c4b 15 20 6 18]
                        (.contraP4 2 6 20 7))
                      (.leaf
                        [.c4b 10 21 16 5, .c4a 16 21 7 23, .c4b 16 23 15 5, .c4a 15 23 7 20,
                         .c4b 15 20 6 18]
                        (.contraP4 2 6 20 7))))
                  (.leaf
                    [.c4a 6 18 15 20, .c4a 2 6 20 7, .c4a 7 20 15 23, .c4a 21 7 23 16,
                     .c4a 16 23 15 5]
                    (.contraC4A2 10 21 16 5))))
              (.sub
                [.c3 0 18 2, .c4a 0 18 2 9, .c4a 21 9 2 7]
                (.branch 12 22
                  (.branch 7 22
                    (.sub
                      [.c4a 21 7 22 16, .c4a 10 21 16 5]
                      (.branch 4 13
                        (.leaf
                          [.c4a 12 4 13 22, .c4a 16 22 13 14, .c5 1 5 16 14 4]
                          (.contraC4A1 4 14 13 12))
                        (.leaf
                          [.c4b 10 12 13 4, .c4b 12 22 13 4, .c4a 13 12 4 14, .c4a 13 12 22 14,
                           .c4b 13 14 16 22]
                          (.contraC5A1 5 16 14 4 1))))
                    (.leaf
                      [.c4a 12 22 7 11, .c4a 10 12 11 3, .c4a 11 7 2 6, .c5 1 3 11 6 18]
                      (.contraP4 0 18 6 2)))
                  (.leaf
                    [.c4a 22 12 4 13, .c4a 22 12 4 14, .c5 22 12 9 2 7, .c4b 10 12 13 4,
                     .c4b 22 14 13 12, .c4a 22 13 14 16, .c4b 22 16 21 7]
                    (.contraC5A2 10 21 16 14 4)))))))
        (.sub
          [.c4b 1 0 9 3, .c4a 1 9 0 18]
          (.branch 10 12
            (.sub
              [.c4b 10 12 9 3, .c4a 1 9 12 4]
              (.branch 12 22
                (.leaf
                  [.c4a 4 12 22 13, .c4a 4 12 22 14, .c4a 10 4 13 12, .c4b 12 13 14 22,
                   .c4a 14 13 22 16, .c5 10 4 14 16 21, .c4a 21 16 22 7, .c4b 10 21 9 3,
                   .c4a 9 21 7 2, .c4a 1 9 2 0, .c4a 1 9 2 18, .c4a 18 0 2 6, .c4a 6 2 7 11,
                   .c5 1 18 6 11 3, .c4a 11 7 22 12]
                  (.contraC4A1 3 11 12 9))
                (.branch 13 22
                  (.branch 14 22
                    (.sub
                      [.c4a 14 22 12 13, .c4a 14 13 22 16]
                      (.branch 5 16
                        (.leaf [] (.contraC5A1 5 16 22 12 10))
                        (.sub
                          [.c4a 14 16 5 15, .c4b 1 18 15 5]
                          (.branch 6 18
                            (.leaf
                              [.c4a 6 18 0 2, .c4b 1 9 2 0, .c5 6 2 9 3 19, .c4b 6 19 15 18,
                               .c4b 1 4 19 3]
                              (.contraC4A2 14 15 19 4))
                            (.leaf
                              [.c4a 15 18 6 19, .c4a 14 15 19 4, .c4a 1 4 19 3, .c5 9 3 19 6 2,
                               .c4a 1 9 2 0]
                              (.contraC4A1 0 2 6 18))))))
                    (.sub
                      [.c3 13 22 14, .c4a 13 22 14 4]
                      (.branch 6 18
                        (.leaf
                          [.c4a 6 18 0 2, .c4b 1 9 2 0, .c5 6 2 9 3 19, .c4b 1 4 19 3,
                           .c4a 19 4 14 15, .c4a 6 19 15 18, .c4a 1 18 15 5, .c4a 5 15 14 16,
                           .c4a 10 5 16 21, .c4b 13 22 16 14]
                          (.contraC5A2 10 21 16 22 12))
                        (.branch 14 15
                          (.leaf
                            [.c4a 4 14 15 19, .c5 1 4 14 15 18, .c4a 1 4 19 3, .c4b 18 6 19 15,
                             .c5 9 3 19 6 2, .c4a 1 9 2 0]
                            (.contraC4A1 0 2 6 18))
                          (.branch 5 15
                            (.leaf
                              [.c4a 5 15 14 16, .c4a 10 5 16 21, .c4b 13 22 16 14]
                              (.contraC5A2 10 21 16 22 12))
                            (.leaf
                              [.c4b 1 18 15 5, .c4a 15 18 6 19, .c4b 15 19 4 14, .c4a 1 4 19 3,
                               .c5 9 3 19 6 2, .c4a 1 9 2 0]
                              (.contraC4A1 0 2 6 18)))))))
                  (.sub
                    [.c4b 22 13 4 12, .c4a 10 4 13 12, .c4a 4 12 13 14, .c4a 22 12 13 14]
                    (.branch 6 18
                      (.leaf
                        [.c4a 6 18 0 2, .c4b 1 9 2 0, .c5 6 2 9 3 19, .c4b 1 4 19 3,
                         .c4a 19 4 14 15, .c4a 6 19 15 18, .c4a 1 18 15 5, .c4a 5 15 14 16,
                         .c4a 10 5 16 21, .c4a 16 14 13 22]
                        (.contraC5A2 10 21 16 22 12))
                      (.branch 14 15
                        (.leaf
                          [.c4a 4 14 15 19, .c5 1 4 14 15 18, .c4a 1 4 19 3, .c4b 18 6 19 15,
                           .c5 9 3 19 6 2, .c4a 1 9 2 0]
                          (.contraC4A1 0 2 6 18))
                        (.branch 5 15
                          (.leaf
                            [.c4a 5 15 14 16, .c4a 10 5 16 21, .c4a 16 14 13 22]
                            (.contraC5A2 10 21 16 22 12))
                          (.leaf
                            [.c4b 1 18 15 5, .c4a 15 18 6 19, .c4b 15 19 4 14, .c4a 1 4 19 3,
                             .c5 9 3 19 6 2, .c4a 1 9 2 0]
                            (.contraC4A1 0 2 6 18)))))))))
            (.sub
              [.c3 12 10 4, .c4a 12 10 3 9, .c4a 12 10 3 11, .c4a 12 10 4 13]
              (.branch 11 21
                (.sub
                  [.c4b 11 21 9 3, .c4b 11 21 10 3]
                  (.branch 7 21
                    (.branch 21 25
                      (.leaf
                        [.c4a 7 21 25 22, .c4a 11 21 25 8, .c5 12 9 21 25 22, .c4b 12 11 7 22,
                         .c4a 7 11 8 2, .c4b 7 2 9 21, .c4a 1 9 2 0, .c4a 1 9 2 18, .c4a 18 0 2 6,
                         .c4a 6 2 8 11]
                        (.contraC5A2 1 18 6 11 3))
                      (.branch 7 11
                        (.branch 0 2
                          (.leaf
                            [.c3 9 0 2, .c4a 18 0 2 6, .c4b 9 2 7 21, .c4b 7 11 6 2]
                            (.contraC5A2 1 18 6 11 3))
                          (.leaf
                            [.c4b 1 9 2 0, .c4a 2 9 21 7, .c4a 2 7 11 6, .c4b 2 6 18 0]
                            (.contraC5A2 1 18 6 11 3)))
                        (.leaf
                          [.c4a 12 11 7 22, .c4b 12 22 13 4, .c4a 22 7 21 16, .c4a 13 22 16 14,
                           .c4b 10 5 16 21, .c4a 12 13 14 4]
                          (.contraC5A2 1 4 14 16 5))))
                    (.leaf
                      [.c4a 9 21 7 2, .c4a 1 9 2 0, .c4a 1 9 2 18, .c4a 18 0 2 6, .c4a 6 2 7 11]
                      (.contraC5A2 1 18 6 11 3))))
                (.sub
                  [.c4b 12 9 21 11, .c4b 12 10 21 11, .c4a 21 10 5 16]
                  (.branch 7 21
                    (.leaf
                      [.c3 7 21 11, .c4a 7 21 16 22, .c4b 7 22 12 11, .c4b 12 22 13 4,
                       .c4a 13 22 16 14, .c4a 12 13 14 4]
                      (.contraC5A2 1 4 14 16 5))
                    (.branch 7 11
                      (.branch 0 2
                        (.leaf
                          [.c4a 18 0 2 6, .c5 21 9 0 2 7, .c4b 7 11 6 2]
                          (.contraC5A2 1 18 6 11 3))
                        (.leaf
                          [.c4b 1 9 2 0, .c4b 21 7 2 9, .c4a 2 7 11 6, .c4b 2 6 18 0]
                          (.contraC5A2 1 18 6 11 3)))
                      (.leaf
                        [.c4a 12 11 7 22, .c4b 12 22 13 4, .c4b 21 16 22 7, .c4a 13 22 16 14,
                         .c4a 12 13 14 4]
                        (.contraC5A2 1 4 14 16 5))))))))))))

private theorem mainCert_valid : mainCert.check initState = true := by
  decide

private lemma validState_initState {D : Digraph (DeBruijnVertex (Fin 3) 3)}
    (hD : D.IsSemiTransitiveOrientationOf (simplifiedDeBruijnGraph (Fin 3) 3))
    (hsrc : D.IsSource (v27Nat 1)) : ValidState D initState := by
  have h10 : adj27Nat 1 0 = true := by decide
  have h13 : adj27Nat 1 3 = true := by decide
  have h14 : adj27Nat 1 4 = true := by decide
  have h15 : adj27Nat 1 5 = true := by decide
  have h19 : adj27Nat 1 9 = true := by decide
  have h118 : adj27Nat 1 18 = true := by decide
  have out_adj : ∀ {j : ℕ}, j < 27 → adj27Nat 1 j = true →
      D.Adj (v27Nat 1) (v27Nat j) := fun {j} hj hadj ↦
    (hD.1.adj_or_adj_of_adj (adj_v27Nat_of_adj27Nat (by decide) hj hadj)).elim id
      fun hbad ↦ absurd hbad (hsrc.not_adj (v27Nat j))
  intro p hp
  simp only [initState, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, out_adj (by decide) h10⟩
  · exact ⟨by decide, by decide, out_adj (by decide) h13⟩
  · exact ⟨by decide, by decide, out_adj (by decide) h14⟩
  · exact ⟨by decide, by decide, out_adj (by decide) h15⟩
  · exact ⟨by decide, by decide, out_adj (by decide) h19⟩
  · exact ⟨by decide, by decide, out_adj (by decide) h118⟩

/-- The simplified de Bruijn graph $S(3, 3)$ is not word-representable. -/
theorem not_isWordRepresentable_simplifiedDeBruijnGraph_three_three :
    ¬ (simplifiedDeBruijnGraph (Fin 3) 3).IsWordRepresentable := by
  intro h
  obtain ⟨D, hD, hsrc⟩ := h.exists_isSemiTransitiveOrientationOf_isSource (v27Nat 1)
  exact Cert.sound hD (validState_initState hD hsrc) mainCert_valid

/-- For every `k ≥ 3`, the simplified de Bruijn graph $S(3, k)$ is not word-representable. -/
theorem not_isWordRepresentable_simplifiedDeBruijnGraph_three_of_le {k : ℕ} (hk : 3 ≤ k) :
    ¬ (simplifiedDeBruijnGraph (Fin k) 3).IsWordRepresentable := by
  rw [← isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff]
  exact not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le hk
    fun h ↦ not_isWordRepresentable_simplifiedDeBruijnGraph_three_three
      ((isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff 3 3).mp h)

/-- For every `k ≥ 3`, the `0`-gap simplified de Bruijn graph $S_0(3, k)$ is not
word-representable. -/
theorem not_isWordRepresentable_subSimplifiedDeBruijnGraph_zero_three_of_le {k : ℕ}
    (hk : 3 ≤ k) :
    ¬ (subSimplifiedDeBruijnGraph 0 3 k).IsWordRepresentable := by
  rw [isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff]
  exact not_isWordRepresentable_simplifiedDeBruijnGraph_three_of_le hk

end PetyukS33Proof

end Papers.arxiv_2312_10377
