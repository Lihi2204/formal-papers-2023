module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Dallard, Vadim Lozin, Martin
   Milanič, Kenny Štorgel, Viktor Zamaraev, "Functionality of box intersection graphs",
   arXiv:2301.09493, https://arxiv.org/abs/2301.09493v1, DOI:
   https://doi.org/10.1007/s00025-023-02075-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.SmallFunctionality
public import Papers.arxiv_2301_09493.IntervalBounded

/-!
# Section 2 Line-111 Statement-Discrepancy Analysis

Analysis of the typographical discrepancy in Section 2 (, `main.tex` line 111) of
Clément Dallard, Vadim Lozin, Martin Milanič, Kenny Štorgel, and Viktor Zamaraev, *Functionality of
box intersection graphs* (`arXiv:2301.09493v1`, `main.tex`).

In `main.tex` line 111, the inline definition of "$y$ is a function of $x_1, \dots, x_k$" writes
$A(y, z) = f(A(y, x_1), \dots, A(y, x_k))$ instead of the `[AAL21]` formula
$A(y, z) = f(A(z, x_1), \dots, A(z, x_k))$ formalized by `SimpleGraph.IsVertexFunctionOf` (used in
footnote 1 on lines 133–136 and Theorem 3.2 on line 210). Because $(A(y, x_1), \dots, A(y, x_k))$
is independent of $z$, the literal parameter collapses to $\min(\deg(y), |V(G)| - 1 - \deg(y))$,
failing on $K_{10} \sqcup K_{10}$ ($9 > 8$) and twins in $K_3 \sqcup K_3$ ($\mathrm{sd} = 0$,
literal value $2 > 0 + 1$).

## Main declarations

- `Papers.arxiv_2301_09493.IsLiteralLine111FunctionOf`,
  `Papers.arxiv_2301_09493.literalLine111VertexFunctionality`,
  `Papers.arxiv_2301_09493.literalLine111VertexFunctionality_eq_min_degree`
- `Papers.arxiv_2301_09493.isIntervalGraph_two_cliques`,
  `Papers.arxiv_2301_09493.functionality_two_cliques_le_one`,
  `Papers.arxiv_2301_09493.literalLine111VertexFunctionality_two_cliques`
- `Papers.arxiv_2301_09493.literalLine111VertexFunctionality_two_cliques_ten`,
  `Papers.arxiv_2301_09493.two_cliques_ten_line111_counterexample`,
  `Papers.arxiv_2301_09493.areTwins_two_cliques_three`,
  `Papers.arxiv_2301_09493.vertexSymmDiff_two_cliques_three`,
  `Papers.arxiv_2301_09493.literalLine111VertexFunctionality_two_cliques_three`,
  `Papers.arxiv_2301_09493.two_cliques_three_line111_twin_counterexample`

## Source correspondence

Section 2 (, `main.tex` lines 110–136):
`Papers.arxiv_2301_09493.IsLiteralLine111FunctionOf`,
`Papers.arxiv_2301_09493.literalLine111VertexFunctionality_eq_min_degree`,
`Papers.arxiv_2301_09493.two_cliques_ten_line111_counterexample`,
`Papers.arxiv_2301_09493.two_cliques_three_line111_twin_counterexample`.

## Formalization Notes

Reading $A(y, z) = f(A(y, x_1), \dots, A(y, x_k))$ literally collapses vertex functionality to
$\min(\deg(y), |V(G)| - 1 - \deg(y))$, refuting both the $\le 8$ interval-graph bound and the
twin bound $\mathrm{fun}_G(x) \le \mathrm{sd}_G(x, y) + 1$; under `SimpleGraph.IsVertexFunctionOf`
(`A(z, x_i)`), both hold unconditionally.
-/

public section

namespace Papers.arxiv_2301_09493

open SimpleGraph PaperLib.SimpleGraph PaperLib.EuclideanSpace
open scoped Finset

/-! ### Section 2 Line-111 Discrepancy Analysis and Interval-Graph Counterexamples -/

section LiteralLine111

/-- The literal formula printed in `arXiv:2301.09493v1`, Section 2 (`main.tex` line 111), where
`f` receives `(G.Adj y (x 0), ..., G.Adj y (x (k - 1)))` instead of
`(G.Adj z (x 0), ..., G.Adj z (x (k - 1)))`. Because those inputs do not depend on `z`, `G.Adj y z`
must be constant across all `z ∉ {y} ∪ Set.range x`. -/
@[expose] def IsLiteralLine111FunctionOf {V : Type*} (G : SimpleGraph V) (y : V) {k : ℕ}
    (x : Fin k → V) : Prop :=
  (∀ i, x i ≠ y) ∧ ∃ f : (Fin k → Bool) → Bool,
    ∀ (z : V) (b : Fin k → Bool), z ≠ y → (∀ i, z ≠ x i) →
      (∀ i, b i = true ↔ G.Adj y (x i)) → (G.Adj y z ↔ f b = true)

lemma isLiteralLine111FunctionOf_def {V : Type*} (G : SimpleGraph V) (y : V) {k : ℕ}
    (x : Fin k → V) :
    IsLiteralLine111FunctionOf G y x =
      ((∀ i, x i ≠ y) ∧ ∃ f : (Fin k → Bool) → Bool,
        ∀ (z : V) (b : Fin k → Bool), z ≠ y → (∀ i, z ≠ x i) →
          (∀ i, b i = true ↔ G.Adj y (x i)) → (G.Adj y z ↔ f b = true)) := rfl

@[simp, grind =] lemma isLiteralLine111FunctionOf_iff {V : Type*} {G : SimpleGraph V} {y : V}
    {k : ℕ} {x : Fin k → V} :
    IsLiteralLine111FunctionOf G y x ↔
      (∀ i, x i ≠ y) ∧ ∃ f : (Fin k → Bool) → Bool,
        ∀ (z : V) (b : Fin k → Bool), z ≠ y → (∀ i, z ≠ x i) →
          (∀ i, b i = true ↔ G.Adj y (x i)) → (G.Adj y z ↔ f b = true) := Iff.rfl

/-- Vertex parameter obtained by minimizing tuple length `k` under the literal `main.tex` line 111
predicate `IsLiteralLine111FunctionOf` (`arXiv:2301.09493v1`, Section 2). -/
@[expose] noncomputable def literalLine111VertexFunctionality {V : Type*} (G : SimpleGraph V)
    (y : V) : ℕ :=
  sInf {k : ℕ | ∃ x : Fin k → V, IsLiteralLine111FunctionOf G y x}

lemma literalLine111VertexFunctionality_def {V : Type*} (G : SimpleGraph V) (y : V) :
    literalLine111VertexFunctionality G y =
      sInf {k : ℕ | ∃ x : Fin k → V, IsLiteralLine111FunctionOf G y x} := rfl

/-- Under the literal formula of `arXiv:2301.09493v1`, Section 2 (`main.tex` line 111), a tuple
`x : Fin k → V` determines `y` if and only if `Set.range x` covers either all neighbors of `y` or
all non-neighbors of `y`, so `literalLine111VertexFunctionality G y` equals
`min (G.degree y) (Fintype.card V - 1 - G.degree y)`. -/
theorem literalLine111VertexFunctionality_eq_min_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) :
    literalLine111VertexFunctionality G y =
      min (G.degree y) (Fintype.card V - 1 - G.degree y) := by
  classical
  let N : Finset V := G.neighborFinset y
  let M : Finset V := (Finset.univ.erase y) \ N
  have hN_sub : N ⊆ Finset.univ.erase y := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset y w).mp hw).ne', Finset.mem_univ w⟩
  have hN_card : #N = G.degree y := G.card_neighborFinset_eq_degree y
  have hM_card : #M = Fintype.card V - 1 - G.degree y := by
    rw [Finset.card_sdiff_of_subset hN_sub, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, hN_card]
  have hN_wit : ∃ x : Fin #N → V, IsLiteralLine111FunctionOf G y x := by
    let e : Fin #N ≃ N := N.equivFin.symm
    refine ⟨fun i ↦ (e i).1, fun i ↦ ((G.mem_neighborFinset y (e i).1).mp (e i).2).ne',
      ⟨fun _ ↦ false, fun z _ _ hzx _ ↦ ?_⟩⟩
    simp only [Bool.false_eq_true, iff_false]
    intro hadj
    have hzN : z ∈ N := (G.mem_neighborFinset y z).mpr hadj
    exact hzx (e.symm ⟨z, hzN⟩) (congrArg Subtype.val (e.apply_symm_apply ⟨z, hzN⟩)).symm
  have hM_wit : ∃ x : Fin #M → V, IsLiteralLine111FunctionOf G y x := by
    let e : Fin #M ≃ M := M.equivFin.symm
    refine ⟨fun i ↦ (e i).1,
      fun i ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (e i).2).1).1,
      ⟨fun _ ↦ true, fun z _ hzy hzx _ ↦ ?_⟩⟩
    simp only [iff_true]
    by_contra hnadj
    have hzM : z ∈ M := Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ z⟩,
        fun hzN ↦ hnadj ((G.mem_neighborFinset y z).mp hzN)⟩
    exact hzx (e.symm ⟨z, hzM⟩) (congrArg Subtype.val (e.apply_symm_apply ⟨z, hzM⟩)).symm
  rw [literalLine111VertexFunctionality_def]
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨hN_card ▸ Nat.sInf_le hN_wit, hM_card ▸ Nat.sInf_le hM_wit⟩
  · refine le_csInf ⟨#N, hN_wit⟩ fun k ⟨x, _, f, hf⟩ ↦ ?_
    let b : Fin k → Bool := fun i ↦ decide (G.Adj y (x i))
    have hb : ∀ i, b i = true ↔ G.Adj y (x i) := fun i ↦ decide_eq_true_iff
    cases hfb : f b
    · have hsub : N ⊆ Finset.univ.image x := by
        intro z hzN
        by_contra hz_not
        have hzx : ∀ i, z ≠ x i := fun i h ↦
          hz_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
        have hadj : G.Adj y z := (G.mem_neighborFinset y z).mp hzN
        have htrue := (hf z b hadj.ne' hzx hb).mp hadj
        rw [hfb] at htrue; exact Bool.false_ne_true htrue
      have hle : G.degree y ≤ k := by
        calc G.degree y = #N := hN_card.symm
          _ ≤ #(Finset.univ.image x) := Finset.card_le_card hsub
          _ ≤ #(Finset.univ : Finset (Fin k)) := Finset.card_image_le
          _ = k := Finset.card_fin k
      exact (min_le_left _ _).trans hle
    · have hsub : M ⊆ Finset.univ.image x := by
        intro z hzM
        by_contra hz_not
        have hzx : ∀ i, z ≠ x i := fun i h ↦
          hz_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
        have hzy : z ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzM).1).1
        have hnadj : ¬ G.Adj y z := fun hadj ↦
          (Finset.mem_sdiff.mp hzM).2 ((G.mem_neighborFinset y z).mpr hadj)
        exact hnadj ((hf z b hzy hzx hb).mpr hfb)
      have hle : Fintype.card V - 1 - G.degree y ≤ k := by
        calc Fintype.card V - 1 - G.degree y = #M := hM_card.symm
          _ ≤ #(Finset.univ.image x) := Finset.card_le_card hsub
          _ ≤ #(Finset.univ : Finset (Fin k)) := Finset.card_image_le
          _ = k := Finset.card_fin k
      exact (min_le_right _ _).trans hle

/-- For every `m : ℕ`, the disjoint union of two cliques
`completeGraph (Fin m) ⊕g completeGraph (Fin m)` is a closed-interval graph. -/
theorem isIntervalGraph_two_cliques (m : ℕ) :
    IsClosedIntervalGraph (completeGraph (Fin m) ⊕g completeGraph (Fin m)) :=
  isClosedIntervalGraph_top.sum isClosedIntervalGraph_top

/-- For every `m : ℕ`, `completeGraph (Fin m) ⊕g completeGraph (Fin m)` has functionality at most
`1` (and at most `8`). -/
theorem functionality_two_cliques_le_one (m : ℕ) :
    functionality (completeGraph (Fin m) ⊕g completeGraph (Fin m)) ≤ 1 :=
  PaperLib.SimpleGraph.IsCograph.functionality_le_one (isCograph_top.sum isCograph_top)

private lemma degree_two_cliques {m : ℕ} (y : Fin m ⊕ Fin m)
    [Fintype ((completeGraph (Fin m) ⊕g completeGraph (Fin m)).neighborSet y)] :
    (completeGraph (Fin m) ⊕g completeGraph (Fin m)).degree y = m - 1 := by
  let G := completeGraph (Fin m) ⊕g completeGraph (Fin m)
  have htop : ∀ u : Fin m, ((completeGraph (Fin m)).neighborSet u).ncard = m - 1 := fun u ↦ by
    have hset : (completeGraph (Fin m)).neighborSet u = {u}ᶜ := by ext v; simp [ne_comm]
    rw [hset, ← Finset.coe_singleton, ← Finset.coe_compl, Set.ncard_coe_finset,
      Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [← G.card_neighborFinset_eq_degree y, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  cases y with
  | inl u => rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective, htop u]
  | inr u => rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective, htop u]

/-- For every `m ≥ 1` and every vertex `y` of `completeGraph (Fin m) ⊕g completeGraph (Fin m)`,
the literal `main.tex` line 111 parameter (`arXiv:2301.09493v1`, Section 2) evaluates to `m - 1`. -/
theorem literalLine111VertexFunctionality_two_cliques {m : ℕ} (hm : 1 ≤ m) (y : Fin m ⊕ Fin m) :
    literalLine111VertexFunctionality (completeGraph (Fin m) ⊕g completeGraph (Fin m)) y =
      m - 1 := by
  classical
  rw [literalLine111VertexFunctionality_eq_min_degree, degree_two_cliques]
  have hcard : Fintype.card (Fin m ⊕ Fin m) = m + m := by simp
  rw [hcard]; omega

/-- Every vertex of the `20`-vertex closed-interval graph
`completeGraph (Fin 10) ⊕g completeGraph (Fin 10)` has `literalLine111VertexFunctionality` equal to
`9`, illustrating the typographical slip `f(A(y, x_1), ..., A(y, x_k))` in `arXiv:2301.09493v1`,
Section 2 (`main.tex` line 111). -/
theorem literalLine111VertexFunctionality_two_cliques_ten (y : Fin 10 ⊕ Fin 10) :
    literalLine111VertexFunctionality (completeGraph (Fin 10) ⊕g completeGraph (Fin 10)) y = 9 :=
  literalLine111VertexFunctionality_two_cliques (by omega) y

/-- Combined counterexample for `arXiv:2301.09493v1`, Section 2 (`main.tex` line 111):
`G₂₀ := completeGraph (Fin 10) ⊕g completeGraph (Fin 10)` is a `20`-vertex closed-interval graph
whose standard functionality is at most `8` (in fact at most `1`), whereas every vertex `y`
satisfies `literalLine111VertexFunctionality G₂₀ y = 9 > 8`. -/
theorem two_cliques_ten_line111_counterexample :
    let G₂₀ := completeGraph (Fin 10) ⊕g completeGraph (Fin 10)
    IsClosedIntervalGraph G₂₀ ∧ functionality G₂₀ ≤ 1 ∧ functionality G₂₀ ≤ 8 ∧
      ∀ y : Fin 10 ⊕ Fin 10, literalLine111VertexFunctionality G₂₀ y = 9 :=
  ⟨isIntervalGraph_two_cliques 10, functionality_two_cliques_le_one 10,
    isIntervalGraph_functionality_le_eight (isIntervalGraph_two_cliques 10),
    literalLine111VertexFunctionality_two_cliques_ten⟩

/-- In `completeGraph (Fin 3) ⊕g completeGraph (Fin 3)`, `Sum.inl 0` and `Sum.inl 1` are weak
twins. -/
theorem areTwins_two_cliques_three :
    AreWeakTwins (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) (Sum.inl 0) (Sum.inl 1) := by
  rw [areWeakTwins_iff_forall_ne]
  rintro (w | w) hw0 hw1
  · have h0 : (0 : Fin 3) ≠ w := fun h ↦ hw0 (congrArg Sum.inl h.symm)
    have h1 : (1 : Fin 3) ≠ w := fun h ↦ hw1 (congrArg Sum.inl h.symm)
    simp [h0, h1]
  · simp

/-- In `completeGraph (Fin 3) ⊕g completeGraph (Fin 3)`, `Sum.inl 0` and `Sum.inl 1` have pairwise
symmetric difference `0`. -/
theorem vertexSymmDiff_two_cliques_three :
    vertexSymmDiff (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) (Sum.inl 0) (Sum.inl 1) = 0 :=
  vertexSymmDiff_eq_zero_iff_areWeakTwins.mpr areTwins_two_cliques_three

/-- In `completeGraph (Fin 3) ⊕g completeGraph (Fin 3)`, `Sum.inl 0` has
`literalLine111VertexFunctionality` equal to `2` (`arXiv:2301.09493v1`, Section 2, `main.tex`
line 111). -/
theorem literalLine111VertexFunctionality_two_cliques_three :
    literalLine111VertexFunctionality (completeGraph (Fin 3) ⊕g completeGraph (Fin 3))
      (Sum.inl 0) = 2 :=
  literalLine111VertexFunctionality_two_cliques (by omega) (Sum.inl 0)

/-- Combined twin counterexample for `arXiv:2301.09493v1`, Section 2 (`main.tex` lines 111 and
131–133): `G₆ := completeGraph (Fin 3) ⊕g completeGraph (Fin 3)` is a `6`-vertex closed-interval
graph in which `Sum.inl 0` and `Sum.inl 1` are weak twins with `vertexSymmDiff = 0`, yet
`literalLine111VertexFunctionality G₆ (Sum.inl 0) = 2`, strictly exceeding
`vertexSymmDiff G₆ (Sum.inl 0) (Sum.inl 1) + 1`. -/
theorem two_cliques_three_line111_twin_counterexample :
    let G₆ := completeGraph (Fin 3) ⊕g completeGraph (Fin 3)
    IsClosedIntervalGraph G₆ ∧ AreWeakTwins G₆ (Sum.inl 0) (Sum.inl 1) ∧
      vertexSymmDiff G₆ (Sum.inl 0) (Sum.inl 1) = 0 ∧
      literalLine111VertexFunctionality G₆ (Sum.inl 0) = 2 ∧
      vertexSymmDiff G₆ (Sum.inl 0) (Sum.inl 1) + 1 <
        literalLine111VertexFunctionality G₆ (Sum.inl 0) :=
  ⟨isIntervalGraph_two_cliques 3, areTwins_two_cliques_three, vertexSymmDiff_two_cliques_three,
    literalLine111VertexFunctionality_two_cliques_three, by
      rw [vertexSymmDiff_two_cliques_three, literalLine111VertexFunctionality_two_cliques_three]
      omega⟩

end LiteralLine111

end Papers.arxiv_2301_09493
