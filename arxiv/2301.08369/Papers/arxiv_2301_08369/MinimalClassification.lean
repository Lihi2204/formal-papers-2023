module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.LandscapeClassification
public import Papers.arxiv_2301_08369.MinimalSoftGraphs

/-!
# Complete Minimal `λ`-Soft Classification (`5.1..5.30`, `6.1..6.112`, `6.87B`)

Formalizes the exact classification of minimal `λ`-soft graphs (`λ ∈ {1, 2, 3, 4, 5, 6}`) across
all `30` graphs `5.1..5.30` and all `113` entries `6.1..6.112`, `6.87B` (`ck.tex:1368-1595`,
Appendices A & B) under standard Lean axioms.

## Main declarations

- `genNodes`, `genLam`, `genEdges`, `genGraph`, `isLambdaSoftMinimal_genGraph`: the `14`
  minimal generators `5.3@1`, `5.7@2`, `(5.2, 5.22, 6.106)@3`, `(5.5, 6.73, 6.93)@4`,
  `(5.13, 5.15, 6.70)@5`, and `(6.9, 6.16, 6.37)@6`.
- `isLambdaSoftMinimal_crsGraph5_iff`, `isLambdaSoftMinimal_crsGraph6_iff`: complete decidable
  iff characterizations of `IsLambdaSoftMinimal` across `crsGraph5` and `crsGraph6` for `1..6`.
- `nonminimal5_exists_proper_generator_copy`, `nonminimal6_exists_proper_generator_copy`: explicit
  proper subgraph copies (`SimpleGraph.Copy`) from the `14` generators into every non-minimal
  `λ`-soft graph (`32` entries in `5.x`, `160` entries in `6.x`).
- `crsGraph5_minimal_card`, `crsGraph6_minimal_card`, `crsGraph5_6_minimal_card`,
  `crsGraph5_6_distinct_minimal_card`: exact minimal generator counts `(1, 1, 2, 1, 2, 0)` (`5.x`),
  `(0, 0, 1, 2, 1, 3)` (`6.x`), and `(1, 1, 3, 3, 3, 3)` combined (`ck.tex:1580-1582` repaired).
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

/-! ### Part 1: The `14` Minimal `λ`-Soft Generators (`λ ∈ {1..6}`) -/

section MinimalGenerators

/-- Number of vertices of the `14` minimal generators (`g : Fin 14`). -/
@[expose] def genNodes (g : Fin 14) : ℕ :=
  match g with
  | 0 => 3 | 1 => 4 | 2 => 3 | 3 => 5 | 4 => 6 | 5 => 4 | 6 => 6
  | 7 => 6 | 8 => 5 | 9 => 5 | 10 => 6 | 11 => 6 | 12 => 6 | 13 => 6

/-- Soft eigenvalue `λ ∈ {1..6}` of minimal generator `g : Fin 14`. -/
@[expose] def genLam (g : Fin 14) : ℤ :=
  match g with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 4 | 6 => 4
  | 7 => 4 | 8 => 5 | 9 => 5 | 10 => 5 | 11 => 6 | 12 => 6 | 13 => 6

/-- Edge list of minimal generator `g : Fin 14`. -/
@[expose] def genEdges (g : Fin 14) : List (ℕ × ℕ) :=
  match g with
  | 0 => crs5Edges 2   | 1 => crs5Edges 6    | 2 => crs5Edges 1   | 3 => crs5Edges 21
  | 4 => crs6Edges 105 | 5 => crs5Edges 4    | 6 => crs6Edges 72  | 7 => crs6Edges 92
  | 8 => crs5Edges 12  | 9 => crs5Edges 14   | 10 => crs6Edges 69 | 11 => crs6Edges 8
  | 12 => crs6Edges 15 | 13 => crs6Edges 36

/-- The `14` minimal `λ`-soft generator graphs up to `6` vertices. -/
abbrev genGraph (g : Fin 14) : SimpleGraph (Fin (genNodes g)) :=
  mkFinGraph (genNodes g) (genEdges g)

/-- Appendix A graph `5.3` (`P₃`) is minimal `1`-soft. -/
theorem isLambdaSoftMinimal_graph5_3 : IsLambdaSoftMinimal graph5_3 1 := by
  rw [graph5_3_eq_pathGraph]
  exact isLambdaSoftMinimal_pathGraph_three

private lemma isLambdaSoftMinimal_of_int_cast_eq {n : ℕ} {G : SimpleGraph (Fin n)} {a : ℤ} {b : ℝ}
    (hab : (a : ℝ) = b) (h : IsLambdaSoftMinimal G b) : IsLambdaSoftMinimal G (a : ℝ) :=
  hab ▸ h

/-- Every one of the `14` generator graphs `genGraph g` is minimal `(genLam g)`-soft. -/
theorem isLambdaSoftMinimal_genGraph (g : Fin 14) :
    IsLambdaSoftMinimal (genGraph g) (genLam g : ℝ) := by
  fin_cases g
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph5_3
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph5_7
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph5_2
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph5_22
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph6_106
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph5_5
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph6_73
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph6_93
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph5_13
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph5_15
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph6_70
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph6_9
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph6_16
  · exact isLambdaSoftMinimal_of_int_cast_eq (by dsimp [genLam]; norm_num)
      isLambdaSoftMinimal_graph6_37

/-- Decidable membership of `(k, lam)` in the `7` minimal `5.x` pairs. -/
@[expose] def isMinimal5Bool (k : Fin 30) (lam : ℤ) : Bool :=
  (k == 2 && lam == 1) || (k == 6 && lam == 2) || (k == 1 && lam == 3) ||
    (k == 21 && lam == 3) || (k == 4 && lam == 4) || (k == 12 && lam == 5) ||
    (k == 14 && lam == 5)

/-- Decidable membership of `(idx, lam)` in the `7` minimal `6.x` pairs. -/
@[expose] def isMinimal6Bool (idx : Fin 113) (lam : ℤ) : Bool :=
  (idx == 105 && lam == 3) || (idx == 72 && lam == 4) || (idx == 92 && lam == 4) ||
    (idx == 69 && lam == 5) || (idx == 8 && lam == 6) || (idx == 15 && lam == 6) ||
    (idx == 36 && lam == 6)

private lemma isLambdaSoftMinimal_crsGraph5_of_isMinimal5Bool {k : Fin 30} {lam : ℤ}
    (h : isMinimal5Bool k lam = true) : IsLambdaSoftMinimal (crsGraph5 k) (lam : ℝ) := by
  simp only [isMinimal5Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
    ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph5_3
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph5_7
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph5_2
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph5_22
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph5_5
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph5_13
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph5_15

private lemma isLambdaSoftMinimal_crsGraph6_of_isMinimal6Bool {idx : Fin 113} {lam : ℤ}
    (h : isMinimal6Bool idx lam = true) : IsLambdaSoftMinimal (crsGraph6 idx) (lam : ℝ) := by
  simp only [isMinimal6Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
    ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph6_106
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph6_73
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph6_93
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph6_70
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph6_9
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph6_16
  · exact isLambdaSoftMinimal_of_int_cast_eq (by norm_num) isLambdaSoftMinimal_graph6_37

end MinimalGenerators

/-! ### Part 2: Verified Proper-Subgraph Copy Checker and Non-Minimal Reductions -/

section NonMinimalReductions

/-- Decidable undirected edge lookup in `es : List (ℕ × ℕ)`. -/
@[expose] def hasEdgeBool (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  a != b && es.any fun p ↦ (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

/-- Decidable certificate that `perm : List ℕ` induces a proper copy of `mkFinGraph n₁ es₁` inside
`mkFinGraph n₂ es₂`. -/
@[expose] def checkCopySubgraph (n₁ : ℕ) (es₁ : List (ℕ × ℕ)) (n₂ : ℕ) (es₂ : List (ℕ × ℕ))
    (perm : List ℕ) : Bool :=
  esValid n₁ es₁ && esValid n₂ es₂ &&
    perm.length == n₁ && perm.Nodup && perm.all (· < n₂) &&
    es₁.all (fun p ↦ hasEdgeBool es₂ (perm.getD p.1 0) (perm.getD p.2 0)) &&
    (n₁ < n₂ || es₁.length < es₂.length)

private lemma adj_mkFinGraph_of_hasEdgeBool {n : ℕ} {es : List (ℕ × ℕ)} {a b : Fin n}
    (h : hasEdgeBool es a.1 b.1 = true) : (mkFinGraph n es).Adj a b := by
  simp only [hasEdgeBool, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  exact (mkFinGraph_adj n es a b).mpr ⟨fun heq ↦ h.1 (congrArg Fin.val heq), h.2⟩

private lemma hasEdgeBool_symm (es : List (ℕ × ℕ)) (a b : ℕ) :
    hasEdgeBool es a b = hasEdgeBool es b a := by
  simp only [hasEdgeBool]
  rw [bne_comm]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩⟩

private lemma list_getD_of_lt' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma card_edgeFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : G₁.edgeFinset.card = G₂.edgeFinset.card := by
  refine Finset.card_bij (fun s _ ↦ Sym2.map e s) ?_ ?_ ?_
  · intro s hs
    induction s using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs ⊢
      exact e.map_rel_iff.mpr hs
  · intro _ _ _ _ heq
    exact Sym2.map.injective e.injective heq
  · intro t ht
    refine ⟨Sym2.map e.symm t, ?_, by simp [Sym2.map_map]⟩
    induction t using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at ht ⊢
      exact e.symm.map_rel_iff.mpr ht

private theorem copy_and_not_minimal_of_check {n₁ : ℕ} {es₁ : List (ℕ × ℕ)}
    {n₂ : ℕ} {es₂ : List (ℕ × ℕ)} {perm : List ℕ} {lam : ℝ}
    (hchk : checkCopySubgraph n₁ es₁ n₂ es₂ perm = true)
    (hmin₁ : IsLambdaSoftMinimal (mkFinGraph n₁ es₁) lam) :
    (∃ f : SimpleGraph.Copy (mkFinGraph n₁ es₁) (mkFinGraph n₂ es₂),
        f.toSubgraph ≠ ⊤ ∧ Nonempty (f.toSubgraph.coe ≃g mkFinGraph n₁ es₁)) ∧
      ¬ IsLambdaSoftMinimal (mkFinGraph n₂ es₂) lam := by
  classical
  simp only [checkCopySubgraph, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hv₁, hv₂⟩, hlen⟩, hnodup⟩, hlt⟩, hedges⟩, hproper⟩ := hchk
  let toV : Fin n₁ → Fin n₂ := fun i ↦
    ⟨perm[i.1]'(by omega), hlt _ (List.getElem_mem (by omega))⟩
  have hinj : Function.Injective toV := fun i j hij ↦
    Fin.ext ((hnodup.getElem_inj_iff).mp (congrArg Fin.val hij))
  have hadj : ∀ {a b : Fin n₁}, (mkFinGraph n₁ es₁).Adj a b →
      (mkFinGraph n₂ es₂).Adj (toV a) (toV b) := by
    intro a b hab
    rw [mkFinGraph_adj] at hab
    rcases hab.2 with ⟨p, hp, hdir⟩
    have hedge := hedges p hp
    have ha : (toV a).1 = perm.getD a.1 0 := (list_getD_of_lt' perm 0 (by omega)).symm
    have hb : (toV b).1 = perm.getD b.1 0 := (list_getD_of_lt' perm 0 (by omega)).symm
    refine adj_mkFinGraph_of_hasEdgeBool ?_
    rw [ha, hb]
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [← h1, ← h2]
    · rw [hasEdgeBool_symm]
      rwa [← h1, ← h2]
  let f : SimpleGraph.Copy (mkFinGraph n₁ es₁) (mkFinGraph n₂ es₂) :=
    { toHom := ⟨toV, fun h ↦ hadj h⟩
      injective' := hinj }
  have hne_top : f.toSubgraph ≠ ⊤ := by
    intro htop
    let eIso : mkFinGraph n₁ es₁ ≃g mkFinGraph n₂ es₂ :=
      f.isoToSubgraph.trans (htop ▸ SimpleGraph.Subgraph.topIso)
    have hcardV : n₁ = n₂ := by
      simpa using Fintype.card_congr eIso.toEquiv
    have hcardE : es₁.length = es₂.length := by
      rw [← edgeFinset_card_mkFinGraph hv₁, ← edgeFinset_card_mkFinGraph hv₂]
      exact card_edgeFinset_eq_of_iso eIso
    rcases hproper with hltV | hltE
    · exact Nat.ne_of_lt hltV hcardV
    · exact Nat.ne_of_lt hltE hcardE
  have hmin₁' := (isLambdaSoftMinimal_iff _).mp hmin₁
  have hconnSub : f.toSubgraph.coe.Connected := f.isoToSubgraph.symm.connected_iff.mpr hmin₁'.1
  have hsoftSub : IsLambdaSoftGraph f.toSubgraph.coe lam := hmin₁'.2.1.of_iso f.isoToSubgraph.symm
  refine ⟨⟨f, hne_top, ⟨f.isoToSubgraph.symm⟩⟩, fun hmin₂ ↦ ?_⟩
  exact ((isLambdaSoftMinimal_iff _).mp hmin₂).2.2 f.toSubgraph hne_top hconnSub hsoftSub

/-- All `32` non-minimal `(k, lam)` pairs in `crsGraph5`, each paired with a minimal generator
`gid : Fin 14` and injective vertex map `perm`. -/
@[expose] def nonmin5Rows : List (Fin 30 × ℤ × Fin 14 × List ℕ) := [
  (3, 4, 5, [0, 1, 2, 3]), (4, 2, 1, [0, 1, 2, 3]), (5, 1, 0, [0, 1, 2]), (5, 3, 2, [0, 1, 2]),
  (7, 1, 0, [0, 1, 2]), (9, 5, 8, [0, 1, 2, 3, 4]), (10, 3, 2, [0, 1, 2]),
  (10, 5, 8, [0, 1, 2, 3, 4]), (11, 2, 1, [0, 1, 2, 3]), (11, 4, 5, [0, 1, 3, 4]),
  (11, 5, 9, [0, 2, 1, 4, 3]), (12, 3, 2, [0, 1, 2]), (13, 1, 0, [0, 1, 2]),
  (13, 4, 5, [0, 1, 2, 3]), (14, 2, 1, [0, 2, 1, 4]), (15, 3, 2, [0, 1, 2]),
  (16, 2, 1, [0, 1, 2, 3]), (16, 3, 2, [0, 1, 4]), (16, 4, 5, [0, 1, 4, 3]), (17, 1, 0, [0, 1, 2]),
  (17, 2, 1, [0, 1, 2, 3]), (17, 4, 5, [0, 1, 2, 3]), (18, 4, 5, [1, 0, 3, 2]),
  (19, 1, 0, [0, 1, 2]), (19, 3, 2, [0, 1, 2]), (21, 2, 1, [0, 2, 1, 4]), (22, 1, 0, [0, 1, 2]),
  (22, 3, 2, [0, 1, 2]), (24, 3, 2, [0, 1, 2]), (25, 2, 1, [0, 1, 2, 3]), (27, 1, 0, [0, 2, 1]),
  (28, 1, 0, [0, 3, 4])]

/-- Non-minimal `(idx, lam)` reductions for `6.1..6.20` (entries `1..40`). -/
@[expose] def nonmin6Rows1 : List (Fin 113 × ℤ × Fin 14 × List ℕ) := [
  (0, 6, 11, [0, 1, 2, 3, 4, 5]), (1, 4, 5, [0, 1, 2, 4]), (1, 6, 11, [0, 1, 2, 3, 4, 5]),
  (2, 3, 2, [0, 1, 3]), (2, 5, 8, [0, 1, 3, 2, 4]), (2, 6, 12, [1, 0, 3, 2, 4, 5]),
  (3, 4, 5, [0, 1, 2, 4]), (3, 6, 11, [0, 1, 2, 3, 4, 5]), (4, 2, 1, [0, 1, 2, 4]),
  (4, 5, 8, [0, 1, 2, 4, 5]), (4, 6, 13, [2, 0, 1, 4, 3, 5]), (5, 3, 2, [0, 1, 2]),
  (5, 6, 12, [0, 1, 2, 3, 4, 5]), (6, 4, 5, [0, 1, 2, 4]), (6, 6, 13, [1, 0, 2, 4, 3, 5]),
  (7, 3, 2, [0, 1, 2]), (7, 4, 5, [0, 1, 2, 4]), (7, 5, 8, [0, 1, 2, 3, 4]),
  (7, 6, 12, [0, 1, 3, 4, 2, 5]), (8, 4, 5, [0, 1, 2, 4]), (9, 1, 0, [0, 1, 2]),
  (9, 5, 8, [0, 1, 2, 3, 4]), (10, 2, 1, [0, 1, 2, 3]), (10, 3, 2, [0, 1, 3]),
  (10, 5, 8, [0, 1, 3, 2, 5]), (10, 6, 13, [3, 0, 1, 5, 2, 4]), (11, 5, 8, [0, 2, 1, 4, 5]),
  (12, 2, 1, [0, 1, 2, 4]), (12, 4, 5, [0, 1, 4, 5]), (12, 6, 13, [1, 0, 2, 4, 3, 5]),
  (13, 2, 1, [0, 1, 2, 5]), (13, 4, 5, [0, 1, 2, 5]), (13, 5, 8, [0, 2, 1, 5, 4]),
  (15, 3, 2, [0, 1, 4]), (15, 4, 5, [0, 1, 4, 3]), (16, 3, 2, [0, 1, 5]),
  (16, 5, 9, [0, 2, 3, 5, 4]), (17, 4, 5, [0, 1, 5, 4]), (18, 1, 0, [0, 1, 2]),
  (18, 3, 2, [0, 1, 2])]

/-- Non-minimal `(idx, lam)` reductions for `6.19..6.48` (entries `41..80`). -/
@[expose] def nonmin6Rows2 : List (Fin 113 × ℤ × Fin 14 × List ℕ) := [
  (18, 5, 8, [0, 1, 2, 3, 4]), (19, 5, 8, [0, 1, 2, 3, 4]), (20, 2, 1, [0, 1, 2, 4]),
  (20, 4, 5, [0, 1, 4, 5]), (20, 6, 13, [1, 0, 2, 4, 3, 5]), (22, 5, 9, [0, 2, 1, 4, 5]),
  (23, 4, 5, [0, 1, 4, 5]), (24, 3, 2, [0, 1, 2]), (25, 5, 9, [0, 2, 3, 4, 5]),
  (28, 2, 1, [0, 1, 2, 3]), (28, 3, 2, [0, 1, 3]), (28, 4, 5, [0, 3, 1, 5]),
  (28, 5, 8, [0, 3, 1, 2, 5]), (29, 5, 10, [0, 4, 5, 2, 3, 1]), (30, 2, 1, [0, 1, 2, 4]),
  (30, 4, 5, [0, 1, 5, 4]), (31, 3, 2, [0, 1, 5]), (31, 5, 9, [0, 2, 1, 4, 5]),
  (32, 1, 0, [0, 1, 2]), (32, 2, 1, [0, 1, 2, 4]), (32, 4, 5, [1, 0, 4, 2]),
  (32, 5, 9, [0, 2, 1, 3, 4]), (33, 5, 9, [0, 2, 1, 4, 3]), (34, 4, 5, [0, 1, 2, 3]),
  (34, 5, 9, [1, 2, 0, 4, 3]), (35, 1, 0, [0, 1, 2]), (35, 3, 2, [0, 1, 2]),
  (35, 4, 5, [0, 1, 2, 3]), (36, 2, 1, [0, 1, 3, 2]), (37, 1, 0, [0, 1, 2]), (37, 3, 2, [0, 1, 4]),
  (37, 5, 8, [0, 1, 4, 2, 3]), (38, 3, 2, [0, 1, 2]), (38, 5, 8, [0, 2, 1, 3, 4]),
  (39, 2, 1, [0, 1, 2, 5]), (40, 4, 5, [2, 3, 4, 5]), (43, 5, 10, [0, 1, 2, 3, 4, 5]),
  (44, 3, 2, [1, 2, 4]), (44, 5, 9, [1, 3, 2, 5, 4]), (47, 4, 5, [0, 1, 5, 4])]

/-- Non-minimal `(idx, lam)` reductions for `6.49..6.76` (entries `81..120`). -/
@[expose] def nonmin6Rows3 : List (Fin 113 × ℤ × Fin 14 × List ℕ) := [
  (48, 2, 1, [0, 1, 2, 4]), (48, 4, 5, [0, 1, 5, 4]), (49, 3, 2, [0, 3, 4]), (50, 3, 2, [0, 4, 5]),
  (50, 5, 10, [0, 4, 5, 2, 3, 1]), (51, 3, 3, [0, 2, 1, 4, 3]), (52, 1, 0, [0, 1, 2]),
  (52, 4, 5, [0, 1, 2, 3]), (53, 4, 5, [0, 1, 2, 3]), (54, 4, 5, [0, 1, 2, 3]),
  (55, 1, 0, [0, 2, 1]), (55, 2, 1, [0, 2, 1, 4]), (55, 5, 9, [0, 1, 2, 3, 4]),
  (56, 2, 1, [0, 1, 2, 3]), (56, 5, 9, [0, 2, 1, 4, 3]), (57, 1, 0, [0, 1, 2]),
  (57, 3, 2, [0, 1, 4]), (60, 1, 0, [0, 1, 2]), (60, 2, 1, [0, 4, 3, 5]), (60, 3, 2, [0, 1, 2]),
  (60, 4, 5, [0, 4, 3, 5]), (61, 3, 2, [0, 1, 3]), (61, 4, 5, [1, 0, 3, 2]), (62, 3, 2, [0, 1, 4]),
  (63, 2, 1, [0, 2, 1, 4]), (63, 4, 5, [0, 2, 1, 4]), (64, 3, 2, [0, 1, 2]),
  (64, 4, 5, [1, 0, 2, 3]), (65, 2, 1, [0, 1, 3, 5]), (68, 2, 1, [0, 1, 5, 4]),
  (68, 4, 5, [0, 1, 5, 4]), (69, 3, 2, [0, 1, 2]), (70, 2, 1, [0, 2, 3, 5]),
  (70, 4, 7, [0, 1, 2, 3, 5, 4]), (72, 2, 1, [0, 1, 2, 4]), (73, 3, 3, [0, 2, 1, 4, 3]),
  (74, 1, 0, [0, 1, 2]), (74, 2, 1, [0, 1, 2, 3]), (74, 4, 5, [0, 1, 2, 3]),
  (75, 2, 1, [1, 2, 3, 4])]

/-- Non-minimal `(idx, lam)` reductions for `6.78..6.112` and `6.87B` (entries `121..160`). -/
@[expose] def nonmin6Rows4 : List (Fin 113 × ℤ × Fin 14 × List ℕ) := [
  (77, 1, 0, [0, 1, 2]), (77, 4, 5, [1, 0, 3, 2]), (78, 1, 0, [0, 1, 2]), (78, 3, 2, [0, 1, 2]),
  (79, 4, 5, [2, 1, 4, 3]), (80, 2, 1, [0, 1, 2, 3]), (80, 4, 5, [0, 1, 2, 3]),
  (81, 2, 1, [0, 1, 2, 3]), (81, 4, 5, [1, 0, 3, 2]), (82, 3, 2, [0, 1, 2]), (83, 3, 2, [0, 1, 2]),
  (87, 2, 1, [0, 1, 2, 3]), (87, 3, 2, [2, 4, 5]), (89, 2, 1, [0, 2, 1, 4]),
  (90, 2, 1, [0, 1, 2, 3]), (90, 3, 3, [0, 2, 1, 4, 3]), (91, 1, 0, [0, 1, 2]),
  (91, 3, 4, [0, 1, 2, 3, 4, 5]), (92, 2, 1, [2, 3, 4, 5]), (93, 1, 0, [0, 1, 2]),
  (93, 3, 2, [0, 1, 2]), (94, 1, 0, [0, 2, 1]), (96, 1, 0, [0, 1, 2]), (96, 3, 2, [0, 1, 2]),
  (98, 1, 0, [0, 1, 2]), (98, 3, 2, [3, 4, 5]), (99, 3, 2, [3, 4, 5]), (100, 1, 0, [0, 1, 2]),
  (100, 2, 1, [0, 1, 2, 3]), (101, 1, 0, [0, 1, 2]), (102, 2, 1, [1, 2, 4, 3]),
  (103, 2, 1, [0, 1, 2, 3]), (105, 1, 0, [0, 1, 2]), (106, 1, 0, [0, 5, 1]),
  (107, 1, 0, [0, 3, 1]), (108, 1, 0, [0, 2, 1]), (110, 1, 0, [0, 1, 2]), (111, 1, 0, [0, 1, 2]),
  (112, 2, 1, [0, 1, 3, 2]), (112, 3, 3, [1, 2, 0, 4, 3])]

/-- Combined list of all `160` non-minimal `(idx, lam)` pairs in `crsGraph6`. -/
@[expose] def nonmin6Rows : List (Fin 113 × ℤ × Fin 14 × List ℕ) :=
  nonmin6Rows1 ++ nonmin6Rows2 ++ nonmin6Rows3 ++ nonmin6Rows4

/-- Decidable verification for a single `5.x` non-minimal reduction row. -/
@[expose] def checkNonmin5Row (r : Fin 30 × ℤ × Fin 14 × List ℕ) : Bool :=
  (genLam r.2.2.1 == r.2.1) &&
    checkCopySubgraph (genNodes r.2.2.1) (genEdges r.2.2.1) (crs5Nodes r.1) (crs5Edges r.1) r.2.2.2

/-- Decidable verification for a single `6.x` non-minimal reduction row. -/
@[expose] def checkNonmin6Row (r : Fin 113 × ℤ × Fin 14 × List ℕ) : Bool :=
  (genLam r.2.2.1 == r.2.1) &&
    checkCopySubgraph (genNodes r.2.2.1) (genEdges r.2.2.1) 6 (crs6Edges r.1) r.2.2.2

private lemma all_split {α : Type*} (p : α → Bool) (n : ℕ) (l : List α)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

private lemma nonmin5Rows_check : nonmin5Rows.all checkNonmin5Row = true :=
  all_split _ 8 _ (by decide) (all_split _ 8 _ (by decide) (all_split _ 8 _ (by decide)
    (by decide)))

private lemma nonmin6Rows1_check : nonmin6Rows1.all checkNonmin6Row = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide)
    (by decide)))

private lemma nonmin6Rows2_check : nonmin6Rows2.all checkNonmin6Row = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide)
    (by decide)))

private lemma nonmin6Rows3_check : nonmin6Rows3.all checkNonmin6Row = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide)
    (by decide)))

private lemma nonmin6Rows4_check : nonmin6Rows4.all checkNonmin6Row = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide)
    (by decide)))

private lemma nonmin6Rows_check : nonmin6Rows.all checkNonmin6Row = true := by
  simp only [nonmin6Rows, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨nonmin6Rows1_check, nonmin6Rows2_check⟩, nonmin6Rows3_check⟩, nonmin6Rows4_check⟩

private lemma nonmin5Rows_valid (r : Fin 30 × ℤ × Fin 14 × List ℕ) (hr : r ∈ nonmin5Rows) :
    genLam r.2.2.1 = r.2.1 ∧
      (∃ f : SimpleGraph.Copy (genGraph r.2.2.1) (crsGraph5 r.1),
        f.toSubgraph ≠ ⊤ ∧ Nonempty (f.toSubgraph.coe ≃g genGraph r.2.2.1)) ∧
      ¬ IsLambdaSoftMinimal (crsGraph5 r.1) (r.2.1 : ℝ) := by
  have h := List.all_eq_true.mp nonmin5Rows_check r hr
  simp only [checkNonmin5Row, Bool.and_eq_true, beq_iff_eq] at h
  have hlam : (genLam r.2.2.1 : ℝ) = (r.2.1 : ℝ) := by exact_mod_cast h.1
  have hmin := hlam ▸ isLambdaSoftMinimal_genGraph r.2.2.1
  exact ⟨h.1, copy_and_not_minimal_of_check h.2 hmin⟩

private lemma nonmin6Rows_valid (r : Fin 113 × ℤ × Fin 14 × List ℕ) (hr : r ∈ nonmin6Rows) :
    genLam r.2.2.1 = r.2.1 ∧
      (∃ f : SimpleGraph.Copy (genGraph r.2.2.1) (crsGraph6 r.1),
        f.toSubgraph ≠ ⊤ ∧ Nonempty (f.toSubgraph.coe ≃g genGraph r.2.2.1)) ∧
      ¬ IsLambdaSoftMinimal (crsGraph6 r.1) (r.2.1 : ℝ) := by
  have h := List.all_eq_true.mp nonmin6Rows_check r hr
  simp only [checkNonmin6Row, Bool.and_eq_true, beq_iff_eq] at h
  have hlam : (genLam r.2.2.1 : ℝ) = (r.2.1 : ℝ) := by exact_mod_cast h.1
  have hmin := hlam ▸ isLambdaSoftMinimal_genGraph r.2.2.1
  exact ⟨h.1, copy_and_not_minimal_of_check h.2 hmin⟩

private abbrev check5PartitionSlot (lam : ℤ) (j : ℕ) : Bool :=
  if hj : j < 30 then
    let k : Fin 30 := ⟨j, hj⟩
    if isSoft5Bool k lam then
      isMinimal5Bool k lam || nonmin5Rows.any (fun r ↦ r.1 == k && r.2.1 == lam)
    else true
  else true

private abbrev check6PartitionSlot (lam : ℤ) (j : ℕ) : Bool :=
  if hj : j < 113 then
    let idx : Fin 113 := ⟨j, hj⟩
    if isSoft6Bool idx lam then
      isMinimal6Bool idx lam || nonmin6Rows.any (fun r ↦ r.1 == idx && r.2.1 == lam)
    else true
  else true

private lemma all5Part_split (lam : ℤ)
    (h0 : (List.range 15).all (fun j ↦ check5PartitionSlot lam (0 + j)) = true)
    (h1 : (List.range 15).all (fun j ↦ check5PartitionSlot lam (15 + j)) = true) :
    ∀ k : Fin 30, check5PartitionSlot lam k.1 = true := by
  intro k
  have hu : (List.range 30).all (fun j ↦ check5PartitionSlot lam (0 + j)) = true := by
    rw [show (30 : ℕ) = 15 + 15 by rfl, List.range_add, List.all_append, List.all_map]
    simp only [Bool.and_eq_true]
    exact ⟨h0, by simpa [Function.comp_def, Nat.add_assoc] using h1⟩
  simpa using List.all_eq_true.mp hu k.1 (List.mem_range.mpr k.2)

private lemma all6Part_split (lam : ℤ)
    (h0 : (List.range 20).all (fun j ↦ check6PartitionSlot lam (0 + j)) = true)
    (h1 : (List.range 20).all (fun j ↦ check6PartitionSlot lam (20 + j)) = true)
    (h2 : (List.range 20).all (fun j ↦ check6PartitionSlot lam (40 + j)) = true)
    (h3 : (List.range 20).all (fun j ↦ check6PartitionSlot lam (60 + j)) = true)
    (h4 : (List.range 20).all (fun j ↦ check6PartitionSlot lam (80 + j)) = true)
    (h5 : (List.range 13).all (fun j ↦ check6PartitionSlot lam (100 + j)) = true) :
    ∀ idx : Fin 113, check6PartitionSlot lam idx.1 = true := by
  intro idx
  have hsplit : ∀ a b c : ℕ,
      (List.range b).all (fun j ↦ check6PartitionSlot lam (a + j)) = true →
      (List.range c).all (fun j ↦ check6PartitionSlot lam (a + b + j)) = true →
      (List.range (b + c)).all (fun j ↦ check6PartitionSlot lam (a + j)) = true := by
    intro a b c ha hb
    rw [List.range_add, List.all_append, List.all_map]
    simp only [Bool.and_eq_true]
    exact ⟨ha, by simpa [Function.comp_def, Nat.add_assoc] using hb⟩
  have s01 := hsplit 0 20 20 h0 h1
  have s23 := hsplit 40 20 20 h2 h3
  have s45 := hsplit 80 20 13 h4 h5
  have s03 := hsplit 0 40 40 s01 s23
  have sall := hsplit 0 80 33 s03 s45
  simpa using List.all_eq_true.mp sall idx.1 (List.mem_range.mpr idx.2)

private lemma part5_1 : ∀ k : Fin 30, check5PartitionSlot 1 k.1 = true :=
  all5Part_split 1 (by decide) (by decide)
private lemma part5_2 : ∀ k : Fin 30, check5PartitionSlot 2 k.1 = true :=
  all5Part_split 2 (by decide) (by decide)
private lemma part5_3 : ∀ k : Fin 30, check5PartitionSlot 3 k.1 = true :=
  all5Part_split 3 (by decide) (by decide)
private lemma part5_4 : ∀ k : Fin 30, check5PartitionSlot 4 k.1 = true :=
  all5Part_split 4 (by decide) (by decide)
private lemma part5_5 : ∀ k : Fin 30, check5PartitionSlot 5 k.1 = true :=
  all5Part_split 5 (by decide) (by decide)
private lemma part5_6 : ∀ k : Fin 30, check5PartitionSlot 6 k.1 = true :=
  all5Part_split 6 (by decide) (by decide)

private lemma part6_1 : ∀ idx : Fin 113, check6PartitionSlot 1 idx.1 = true :=
  all6Part_split 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma part6_2 : ∀ idx : Fin 113, check6PartitionSlot 2 idx.1 = true :=
  all6Part_split 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma part6_3 : ∀ idx : Fin 113, check6PartitionSlot 3 idx.1 = true :=
  all6Part_split 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma part6_4 : ∀ idx : Fin 113, check6PartitionSlot 4 idx.1 = true :=
  all6Part_split 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma part6_5 : ∀ idx : Fin 113, check6PartitionSlot 5 idx.1 = true :=
  all6Part_split 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma part6_6 : ∀ idx : Fin 113, check6PartitionSlot 6 idx.1 = true :=
  all6Part_split 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma part5_all (k : Fin 30) (lam : Fin 6) :
    check5PartitionSlot ((lam.1 + 1 : ℕ) : ℤ) k.1 = true := by
  fin_cases lam
  exacts [part5_1 k, part5_2 k, part5_3 k, part5_4 k, part5_5 k, part5_6 k]

private lemma part6_all (idx : Fin 113) (lam : Fin 6) :
    check6PartitionSlot ((lam.1 + 1 : ℕ) : ℤ) idx.1 = true := by
  fin_cases lam
  exacts [part6_1 idx, part6_2 idx, part6_3 idx, part6_4 idx, part6_5 idx, part6_6 idx]

/-- Every non-minimal `(crsGraph5 k, lam)` `λ`-soft graph (`λ ∈ {1..6}`) contains an explicit
proper subgraph copy of one of the `14` minimal generators. -/
theorem nonminimal5_exists_proper_generator_copy (k : Fin 30) (lam : Fin 6)
    (hsoft : IsLambdaSoftGraph (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ))
    (hnonmin : ¬ IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)) :
    ∃ g : Fin 14, (genLam g : ℝ) = ((lam.1 + 1 : ℕ) : ℝ) ∧
      ∃ f : SimpleGraph.Copy (genGraph g) (crsGraph5 k),
        f.toSubgraph ≠ ⊤ ∧ Nonempty (f.toSubgraph.coe ≃g genGraph g) := by
  have hsoftb : isSoft5Bool k ((lam.1 + 1 : ℕ) : ℤ) = true :=
    (isLambdaSoftGraph_crsGraph5_iff k lam).mp hsoft
  have hpart := part5_all k lam
  dsimp only [check5PartitionSlot] at hpart
  simp only [k.2, ↓reduceDIte, hsoftb, ↓reduceIte, Bool.or_eq_true] at hpart
  rcases hpart with hm | hnm
  · exact absurd (by exact_mod_cast isLambdaSoftMinimal_crsGraph5_of_isMinimal5Bool hm) hnonmin
  · obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp hnm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    rcases r with ⟨rk, rlam, rgid, rperm⟩
    rcases hm with ⟨rfl, rfl⟩
    obtain ⟨hlam, ⟨f, hne, hiso⟩, _⟩ := nonmin5Rows_valid (k, ((lam.1 + 1 : ℕ) : ℤ), rgid, rperm) hr
    exact ⟨rgid, by exact_mod_cast hlam, f, hne, hiso⟩

/-- Every non-minimal `(crsGraph6 idx, lam)` `λ`-soft graph (`λ ∈ {1..6}`) contains an explicit
proper subgraph copy of one of the `14` minimal generators. -/
theorem nonminimal6_exists_proper_generator_copy (idx : Fin 113) (lam : Fin 6)
    (hsoft : IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ))
    (hnonmin : ¬ IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)) :
    ∃ g : Fin 14, (genLam g : ℝ) = ((lam.1 + 1 : ℕ) : ℝ) ∧
      ∃ f : SimpleGraph.Copy (genGraph g) (crsGraph6 idx),
        f.toSubgraph ≠ ⊤ ∧ Nonempty (f.toSubgraph.coe ≃g genGraph g) := by
  have hsoftb : isSoft6Bool idx ((lam.1 + 1 : ℕ) : ℤ) = true :=
    (isLambdaSoftGraph_crsGraph6_iff idx lam).mp hsoft
  have hpart := part6_all idx lam
  dsimp only [check6PartitionSlot] at hpart
  simp only [idx.2, ↓reduceDIte, hsoftb, ↓reduceIte, Bool.or_eq_true] at hpart
  rcases hpart with hm | hnm
  · exact absurd (by exact_mod_cast isLambdaSoftMinimal_crsGraph6_of_isMinimal6Bool hm) hnonmin
  · obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp hnm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    rcases r with ⟨ridx, rlam, rgid, rperm⟩
    rcases hm with ⟨rfl, rfl⟩
    obtain ⟨hlam, ⟨f, hne, hiso⟩, _⟩ :=
      nonmin6Rows_valid (idx, ((lam.1 + 1 : ℕ) : ℤ), rgid, rperm) hr
    exact ⟨rgid, by exact_mod_cast hlam, f, hne, hiso⟩

/-- Complete decidable classification of `IsLambdaSoftMinimal (crsGraph5 k) λ` across all `30`
Appendix A graphs `5.1..5.30` and all `λ ∈ {1, 2, 3, 4, 5, 6}`. -/
theorem isLambdaSoftMinimal_crsGraph5_iff (k : Fin 30) (lam : Fin 6) :
    IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ) ↔
      isMinimal5Bool k ((lam.1 + 1 : ℕ) : ℤ) = true := by
  constructor
  · intro hmin
    have hsoftb : isSoft5Bool k ((lam.1 + 1 : ℕ) : ℤ) = true :=
      (isLambdaSoftGraph_crsGraph5_iff k lam).mp ((isLambdaSoftMinimal_iff _).mp hmin).2.1
    have hpart := part5_all k lam
    dsimp only [check5PartitionSlot] at hpart
    simp only [k.2, ↓reduceDIte, hsoftb, ↓reduceIte, Bool.or_eq_true] at hpart
    rcases hpart with hm | hnm
    · exact hm
    · obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp hnm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rcases r with ⟨rk, rlam, rgid, rperm⟩
      rcases hm with ⟨rfl, rfl⟩
      exact absurd hmin (by exact_mod_cast (nonmin5Rows_valid _ hr).2.2)
  · intro hm
    exact_mod_cast isLambdaSoftMinimal_crsGraph5_of_isMinimal5Bool hm

/-- Complete decidable classification of `IsLambdaSoftMinimal (crsGraph6 idx) λ` across all `113`
Appendix A entries (`6.1..6.112`, `6.87B`) and all `λ ∈ {1, 2, 3, 4, 5, 6}`. -/
theorem isLambdaSoftMinimal_crsGraph6_iff (idx : Fin 113) (lam : Fin 6) :
    IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ) ↔
      isMinimal6Bool idx ((lam.1 + 1 : ℕ) : ℤ) = true := by
  constructor
  · intro hmin
    have hsoftb : isSoft6Bool idx ((lam.1 + 1 : ℕ) : ℤ) = true :=
      (isLambdaSoftGraph_crsGraph6_iff idx lam).mp ((isLambdaSoftMinimal_iff _).mp hmin).2.1
    have hpart := part6_all idx lam
    dsimp only [check6PartitionSlot] at hpart
    simp only [idx.2, ↓reduceDIte, hsoftb, ↓reduceIte, Bool.or_eq_true] at hpart
    rcases hpart with hm | hnm
    · exact hm
    · obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp hnm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rcases r with ⟨ridx, rlam, rgid, rperm⟩
      rcases hm with ⟨rfl, rfl⟩
      exact absurd hmin (by exact_mod_cast (nonmin6Rows_valid _ hr).2.2)
  · intro hm
    exact_mod_cast isLambdaSoftMinimal_crsGraph6_of_isMinimal6Bool hm

end NonMinimalReductions

/-! ### Part 3: Exact Minimal `λ`-Soft Counts Across `5.1..5.30` and `6.1..6.112`, `6.87B` -/

section MinimalCounts

private lemma fin_filter_card_eq_sum {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ p i = true).card =
      ((List.range n).map fun j ↦
        if hj : j < n then (if p ⟨j, hj⟩ then 1 else 0) else 0).sum := by
  have hsum : ∀ m : ℕ, (∑ i : Fin m, if hj : i.1 < n then
      (if p ⟨i.1, hj⟩ then 1 else 0) else 0) =
      ((List.range m).map fun j ↦
        if hj : j < n then (if p ⟨j, hj⟩ then 1 else 0) else 0).sum := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
      simp [Fin.val_castSucc, ih]
  rw [Finset.card_filter, ← hsum n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

private lemma sum6_chunks (f : ℕ → ℕ)
    (c0 c1 c2 c3 c4 c5 : ℕ)
    (h0 : ((List.range 20).map fun j ↦ f (0 + j)).sum = c0)
    (h1 : ((List.range 20).map fun j ↦ f (20 + j)).sum = c1)
    (h2 : ((List.range 20).map fun j ↦ f (40 + j)).sum = c2)
    (h3 : ((List.range 20).map fun j ↦ f (60 + j)).sum = c3)
    (h4 : ((List.range 20).map fun j ↦ f (80 + j)).sum = c4)
    (h5 : ((List.range 13).map fun j ↦ f (100 + j)).sum = c5) :
    ((List.range 113).map f).sum = c0 + c1 + c2 + c3 + c4 + c5 := by
  have hsplit : ∀ a b c : ℕ,
      ((List.range (b + c)).map fun j ↦ f (a + j)).sum =
        ((List.range b).map fun j ↦ f (a + j)).sum +
        ((List.range c).map fun j ↦ f (a + b + j)).sum := by
    intro a b c
    rw [List.range_add, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, Nat.add_assoc]
  have s01 := hsplit 0 20 20
  have s23 := hsplit 40 20 20
  have s45 := hsplit 80 20 13
  have s03 := hsplit 0 40 40
  have sall := hsplit 0 80 33
  simp only [zero_add] at h0 s01 s03 sall
  rw [show (40 + 20 : ℕ) = 60 by rfl] at s23
  rw [show (80 + 20 : ℕ) = 100 by rfl] at s45
  rw [sall, s03, s01, s23, s45, h0, h1, h2, h3, h4, h5]
  omega

/-- Exact minimal `λ`-soft counts `(1, 1, 2, 1, 2, 0)` across `crsGraph5` (`5.1..5.30`). -/
theorem crsGraph5_minimal_card (lam : Fin 6) :
    let _ := Classical.decPred fun k : Fin 30 ↦
      IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)
    (Finset.univ.filter fun k : Fin 30 ↦
      IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)).card =
      (![1, 1, 2, 1, 2, 0] : Fin 6 → ℕ) lam := by
  intro _
  have hfilter : (Finset.univ.filter fun k : Fin 30 ↦
      IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)) =
      Finset.univ.filter fun k : Fin 30 ↦ isMinimal5Bool k ((lam.1 + 1 : ℕ) : ℤ) = true := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isLambdaSoftMinimal_crsGraph5_iff k lam
  rw [hfilter, fin_filter_card_eq_sum]
  fin_cases lam <;> decide

/-- Exact minimal `λ`-soft counts `(0, 0, 1, 2, 1, 3)` across `crsGraph6` (`Fin 113`). -/
theorem crsGraph6_minimal_card (lam : Fin 6) :
    let _ := Classical.decPred fun idx : Fin 113 ↦
      IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)
    (Finset.univ.filter fun idx : Fin 113 ↦
      IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)).card =
      (![0, 0, 1, 2, 1, 3] : Fin 6 → ℕ) lam := by
  intro _
  have hfilter : (Finset.univ.filter fun idx : Fin 113 ↦
      IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)) =
      Finset.univ.filter fun idx : Fin 113 ↦
        isMinimal6Bool idx ((lam.1 + 1 : ℕ) : ℤ) = true := by
    ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isLambdaSoftMinimal_crsGraph6_iff idx lam
  rw [hfilter, fin_filter_card_eq_sum]
  fin_cases lam <;> dsimp
  · refine sum6_chunks _ 0 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine sum6_chunks _ 0 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine sum6_chunks _ 0 0 0 0 0 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine sum6_chunks _ 0 0 0 1 1 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine sum6_chunks _ 0 0 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine sum6_chunks _ 2 1 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Combined minimal `λ`-soft counts across `crsGraph5` (`5.1..5.30`) and `crsGraph6` (`Fin 113`)
equal `(1, 1, 3, 3, 3, 3)` for `λ ∈ {1, 2, 3, 4, 5, 6}` (refuting `ck.tex:1580-1582`'s
`2, 2, 4` for `λ = 3, 4, 5`). -/
theorem crsGraph5_6_minimal_card (lam : Fin 6) :
    let _ := Classical.decPred fun k : Fin 30 ↦
      IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)
    let _ := Classical.decPred fun idx : Fin 113 ↦
      IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)
    (Finset.univ.filter fun k : Fin 30 ↦
      IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)).card +
      (Finset.univ.filter fun idx : Fin 113 ↦
        IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)).card =
      (![1, 1, 3, 3, 3, 3] : Fin 6 → ℕ) lam := by
  intro _ _
  rw [crsGraph5_minimal_card lam, crsGraph6_minimal_card lam]
  fin_cases lam <;> rfl

/-- Distinct-isomorphism minimal `λ`-soft counts across `5.1..5.30` and `6.1..6.112` (excluding
duplicates `6.87 = 6.86` and `6.87B ≃g 6.91`) also equal `(1, 1, 3, 3, 3, 3)`. -/
theorem crsGraph5_6_distinct_minimal_card (lam : Fin 6) :
    let _ := Classical.decPred fun k : Fin 30 ↦
      IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)
    let _ := Classical.decPred fun idx : Fin 113 ↦
      idx.1 ≠ 86 ∧ idx.1 ≠ 112 ∧ IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)
    (Finset.univ.filter fun k : Fin 30 ↦
      IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)).card +
      (Finset.univ.filter fun idx : Fin 113 ↦
        idx.1 ≠ 86 ∧ idx.1 ≠ 112 ∧
          IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)).card =
      (![1, 1, 3, 3, 3, 3] : Fin 6 → ℕ) lam := by
  classical
  intro _ _
  have h6eq : (Finset.univ.filter fun idx : Fin 113 ↦
      idx.1 ≠ 86 ∧ idx.1 ≠ 112 ∧ IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)) =
      Finset.univ.filter fun idx : Fin 113 ↦
        IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩
    have hb := (isLambdaSoftMinimal_crsGraph6_iff idx lam).mp h
    refine ⟨?_, ?_, h⟩
    · intro heq
      have hidx : idx = 86 := Fin.ext heq
      subst hidx; simp [isMinimal6Bool] at hb
    · intro heq
      have hidx : idx = 112 := Fin.ext heq
      subst hidx; simp [isMinimal6Bool] at hb
  rw [h6eq]
  exact crsGraph5_6_minimal_card lam

end MinimalCounts

end Papers.arxiv_2301_08369
