module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Fractional colorings of
   partial t-trees with no large clique", arXiv:2302.09028, https://arxiv.org/abs/2302.09028,
   DOI: https://doi.org/10.1016/j.disc.2025.114495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_09028/README.md.
-/

public import Papers.arxiv_2302_09028.UpperBound
public import Papers.arxiv_2302_09028.RecursiveLowerBound

/-!
# Counterexamples for Boundary and Proof-Step Errata (`arXiv:2302.09028`)

This module provides self-contained, genuine-carrier counterexamples for the two boundary and
intermediate proof-step discrepancies documented in `README.md#formalization-notes` for
Peter Bradshaw, *Fractional colorings of partial $t$-trees with no large clique*
(`Fractional.tex`, `arXiv:2302.09028`), proved under standard Lean
axioms.

## Main declarations

- **Degenerate $(t, \omega) = (1, 1)$ boundary**:
  `Papers.arxiv_2302_09028.eq_bot_of_cliqueNum_le_one`,
  `Papers.arxiv_2302_09028.not_treewidth_pos_and_cliqueNum_le_one`,
  `Papers.arxiv_2302_09028.not_exists_graph_cor_fixed_r_one_one`,
  `Papers.arxiv_2302_09028.maxFracChrom_eq_zero_of_pos_of_le_one`,
  `Papers.arxiv_2302_09028.not_maxFracChrom_ge_recursion_one_one`,
  `Papers.arxiv_2302_09028.fractionalChromaticNumber_le_one_of_cliqueNum_le_one`,
  `Papers.arxiv_2302_09028.not_fractionalChromaticNumber_gt_one_sub_log_one_of_cliqueNum_le_one`,
  `Papers.arxiv_2302_09028.exists_boundary_one_one_counterexample`.
- **Case 2 subclique color-union step**:
  `Papers.arxiv_2302_09028.exists_case2_subclique_counterexample`,
  `Papers.arxiv_2302_09028.card_biUnion_blueNeighbors_le`.

## Source correspondence

Corresponds to the boundary and proof-step analyses for:
- Section 4: `\label{thm:recursion}`, and
  `\label{eqn:t}` at $(t, \omega) = (1, 1)$.
- Section 3: Case 2 of the proof of `\label{thm:intro_UB}`
  (`Fractional.tex`, lines 314–318) at $(t, \omega) = (3, 2)$.

## Formalization Notes

1. **Boundary $(t, \omega) = (1, 1)$ in `\label{thm:recursion}`, and
   `\label{eqn:t}`**: The parameter pair $(t, \omega) = (1, 1)$ satisfies the stated Section 4
   inequalities $t \ge 1$, $1 \le \omega \le t + 1$, and $\frac{t + 1}{2} \le \omega \le t$, yet
   every finite graph with clique number at most $1$ is edgeless (`eq_bot_of_cliqueNum_le_one`) and
   hence has treewidth $0 \ne 1$ (`not_treewidth_pos_and_cliqueNum_le_one`). Consequently, the
   class $\mathcal{G}_{1, 1}$ is empty (`not_exists_graph_cor_fixed_r_one_one`),
   `maxFracChrom 1 1 = 0` while the recursive right-hand side evaluates via `maxFracChrom 0 1 = 1`
   to $1$ (`not_maxFracChrom_ge_recursion_one_one`), and even relaxing $\mathrm{tw}(G) = 1$ to
   $\mathrm{tw}(G) \le 1$ yields $\chi_f(G) \le 1 = 1 - \log 1$, refuting the strict inequality
   $f(1, 1) > 1 - \log 1$ (`not_fractionalChromaticNumber_gt_one_sub_log_one_of_cliqueNum_le_one`).
   Requiring $2 \le \omega$ (as in `maxFracChrom_ge_recursion` and
   `exists_graph_fractionalChromaticNumber_ge_harmonic`) repairs these statements.
2. **Subclique color-union count in Case 2 of `\label{thm:intro_UB}`**: When $\ell = |N_B(v)| \ge
   \omega$, each vertex $w$ of the $\ell$-clique $K' = G[N_B(v)]$ still carries a color set
   $\gamma(w)$ of cardinality $t$ rather than $\ell$. At $(t, \omega) = (3, 2)$ on the initial red
   $K_3$ with $\ell = 2$, $|\gamma(V(K'))| = 5$, exceeding the intermediate expression
   $\ell^2 - \ell + \omega - 1 = 3$ while matching the repaired bound
   $t\ell - \ell + \omega - 1 = 5$ (`exists_case2_subclique_counterexample` and
   `card_biUnion_le_of_cliqueFree`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_09028

/-! ### 1. Degenerate $(t, \omega) = (1, 1)$ Boundary Counterexamples -/

section BoundaryOneOne

/-- Every finite simple graph with clique number at most `1` is edgeless (`G = ⊥`), since any
edge forms a `2`-clique. -/
theorem eq_bot_of_cliqueNum_le_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcl : G.cliqueNum ≤ 1) : G = ⊥ := by
  classical
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair (G.ne_of_adj hadj)
  have hcl2 : G.IsClique (({u, v} : Finset V) : Set V) := by
    simp [SimpleGraph.isClique_iff, Set.Pairwise, hadj, hadj.symm]
  have hle := hcl2.card_le_cliqueNum
  omega

/-- For `1 ≤ t`, no finite simple graph simultaneously has treewidth `t` and clique number at
most `1`, because every graph with clique number at most `1` is edgeless and hence has treewidth
`0`. -/
theorem not_treewidth_pos_and_cliqueNum_le_one {V : Type*} [Finite V] (G : SimpleGraph V)
    {t : ℕ} (ht : 1 ≤ t) : ¬ (G.treewidth = t ∧ G.cliqueNum ≤ 1) := by
  rintro ⟨htw, hcl⟩
  rw [eq_bot_of_cliqueNum_le_one G hcl, SimpleGraph.treewidth_bot] at htw
  omega

/-- At `(t, ω) = (1, 1)`, no finite graph on `Fin n` satisfies `G.treewidth = 1`,
`G.cliqueNum = 1`, and the unguarded harmonic lower bound
`1 + 1 - ∑ i ∈ Finset.Icc 1 (1 - 1 + 1), 1 / (1 + 1 - i) ≤ G.fractionalChromaticNumber`. -/
theorem not_exists_graph_cor_fixed_r_one_one :
    ¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.treewidth = 1 ∧ G.cliqueNum = 1 ∧
      (1 : ℝ) + 1 - ∑ i ∈ Finset.Icc 1 (1 - 1 + 1), 1 / ((1 + 1 - i : ℕ) : ℝ) ≤
        G.fractionalChromaticNumber := by
  rintro ⟨n, G, htw, hcl, _⟩
  exact not_exists_treewidth_one_cliqueNum_le_one ⟨Fin n, inferInstance, G, htw, hcl.le⟩

/-- Whenever `1 ≤ t` and `ω ≤ 1`, no finite graph has treewidth `t` and clique number at most `ω`,
so `maxFracChrom t ω = 0`. -/
theorem maxFracChrom_eq_zero_of_pos_of_le_one {t ω : ℕ} (ht : 1 ≤ t) (hω : ω ≤ 1) :
    maxFracChrom t ω = 0 := by
  have hemp : {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.treewidth = t ∧ G.cliqueNum ≤ ω ∧ G.fractionalChromaticNumber = x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, G, htw, hcl, _⟩ ↦
      not_treewidth_pos_and_cliqueNum_le_one G ht ⟨htw, hcl.trans hω⟩
  rw [maxFracChrom_def, hemp, Real.sSup_empty]

/-- At `(t, ω) = (1, 1)`, the unguarded recursive inequality fails: the recursive lower-bound
expression evaluates via `maxFracChrom 0 1 = 1` to `1`, whereas `maxFracChrom 1 1 = 0`. -/
theorem not_maxFracChrom_ge_recursion_one_one :
    ¬ ((1 : ℝ) + 1 -
        ∑ i ∈ Finset.Icc 1 (1 - 1 + 1), 1 / maxFracChrom (1 + 1 - 2 * i) (1 + 1 - i) ≤
      maxFracChrom 1 1) := by
  have hsum : (∑ i ∈ Finset.Icc 1 (1 - 1 + 1), 1 / maxFracChrom (1 + 1 - 2 * i) (1 + 1 - i)) =
      1 := by
    rw [show 1 - 1 + 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
    simp [maxFracChrom_zero_of_one_le le_rfl]
  rw [hsum, maxFracChrom_one_one]
  norm_num

/-- Every finite simple graph with clique number at most `1` is `1`-colorable and therefore has
fractional chromatic number at most `1`. -/
theorem fractionalChromaticNumber_le_one_of_cliqueNum_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcl : G.cliqueNum ≤ 1) :
    G.fractionalChromaticNumber ≤ 1 := by
  have hcol : G.Colorable 1 := by
    rw [eq_bot_of_cliqueNum_le_one G hcl]
    exact ⟨⟨fun _ ↦ 0, fun hadj ↦ False.elim hadj⟩⟩
  simpa using G.fractionalChromaticNumber_le_natCast_of_colorable hcol

/-- At `(t, ω) = (1, 1)`, the strict logarithmic lower bound `1 - Real.log 1 < ...` fails both for
`maxFracChrom 1 1` and for every finite graph `G` with `G.treewidth ≤ 1` and `G.cliqueNum ≤ 1`,
since `1 - Real.log 1 = 1` while `G.fractionalChromaticNumber ≤ 1`. -/
theorem not_fractionalChromaticNumber_gt_one_sub_log_one_of_cliqueNum_le_one :
    (¬ ((1 : ℝ) - Real.log (1 : ℝ) < maxFracChrom 1 1)) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        G.treewidth ≤ 1 → G.cliqueNum ≤ 1 →
          ¬ ((1 : ℝ) - Real.log (1 : ℝ) < G.fractionalChromaticNumber) := by
  refine ⟨?_, fun {V} _ G _ hcl ↦ ?_⟩
  · rw [Real.log_one, sub_zero, maxFracChrom_one_one]
    norm_num
  · rw [Real.log_one, sub_zero, not_lt]
    exact fractionalChromaticNumber_le_one_of_cliqueNum_le_one G hcl

/-- The parameter pair `(t, ω) = (1, 1)` jointly satisfies `1 ≤ t`, `1 ≤ ω ≤ t + 1`, and
`(t + 1) / 2 ≤ ω ≤ t`, yet simultaneously violates the unguarded recursive inequality, the
unguarded harmonic graph-existence bound, and the strict `t - Real.log t` lower bound. -/
theorem exists_boundary_one_one_counterexample :
    ∃ t ω : ℕ,
      1 ≤ t ∧ 1 ≤ ω ∧ ω ≤ t + 1 ∧ ((t : ℝ) + 1) / 2 ≤ (ω : ℝ) ∧ ω ≤ t ∧
      ¬ ((t : ℝ) + 1 -
          ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i) ≤
        maxFracChrom t ω) ∧
      ¬ (∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.treewidth = t ∧ G.cliqueNum = ω ∧
          (t : ℝ) + 1 - ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / ((ω + 1 - i : ℕ) : ℝ) ≤
            G.fractionalChromaticNumber) ∧
      ¬ ((t : ℝ) - Real.log (t : ℝ) < maxFracChrom t ω) :=
  ⟨1, 1, le_rfl, le_rfl, by omega, by norm_num, le_rfl,
    by rw [Nat.cast_one]; exact not_maxFracChrom_ge_recursion_one_one,
    by rw [Nat.cast_one]; exact not_exists_graph_cor_fixed_r_one_one,
    by
      rw [Nat.cast_one, Real.log_one, sub_zero, maxFracChrom_one_one]
      norm_num⟩

end BoundaryOneOne

/-! ### 2. Case 2 Subclique Color-Union Counterexample -/

section CaseTwoSubclique

private def case2InitColoring : Fin 3 → Finset (Fin 10)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {0, 5, 6}

private lemma bot_cliqueFree_three : (⊥ : SimpleGraph (Fin 3)).CliqueFree (2 + 1) := by
  intro C hC
  obtain ⟨hle, _⟩ := SimpleGraph.isNClique_bot_iff.mp hC
  omega

private lemma isLegalBobMove_case2 :
    IsLegalBobMove 3 2 (⊤ : SimpleGraph (Fin 3)) (⊥ : SimpleGraph (Fin 3))
      Finset.univ ({0, 1} : Finset (Fin 3)) := by
  refine (isLegalBobMove_iff 3 2 _ _ _ _).mpr ⟨?_, Finset.subset_univ _, ?_⟩
  · refine ⟨?_, by decide⟩
    intro u _ v _ hne
    rwa [SimpleGraph.top_adj]
  · refine attachFinCliqueGraph_cliqueFree_iff.mpr ⟨bot_cliqueFree_three, fun T _ hT ↦ ?_⟩
    obtain ⟨hle, _⟩ := SimpleGraph.isNClique_bot_iff.mp hT
    omega

/-- At `(t, ω) = (3, 2)` (where `1 ≤ t`, `2 ≤ ω ≤ t`, and `t ^ 2 + ω - 1 = 10`), the initial
`3`-tree `H = ⊤` and edgeless blue subgraph `B = ⊥` on `Fin 3` together with the discrete color
sets `γ 0 = {0, 1, 2}`, `γ 1 = {0, 3, 4}`, `γ 2 = {0, 5, 6}` satisfy all invariants of Alice's
discrete-interval strategy, and Bob's choice of `K = Finset.univ` and `S = {0, 1}` of size
`ℓ = S.card = 2 ≥ ω` is a legal move whose subclique `S` has maximum blue clique size at most
`ω - 1 = 1`, yet `(S.biUnion γ).card = 5` exceeds `ℓ ^ 2 - ℓ + ω - 1 = 3` while matching the
repaired bound `t * ℓ - ℓ + ω - 1 = 5`. -/
theorem exists_case2_subclique_counterexample :
    ∃ (H B : SimpleGraph (Fin 3)) (γ : Fin 3 → Finset (Fin 10)) (K S : Finset (Fin 3)),
      H.IsTTree 3 ∧
      B ≤ H ∧
      B.CliqueFree (2 + 1) ∧
      (∀ u : Fin 3, (γ u).card = 3) ∧
      (∀ ⦃u v : Fin 3⦄, B.Adj u v → Disjoint (γ u) (γ v)) ∧
      (∀ ⦃u v : Fin 3⦄, H.Adj u v → ¬ B.Adj u v → (γ u ∩ γ v).card = 1) ∧
      IsLegalBobMove 3 2 H B K S ∧
      S.card = 2 ∧
      (∀ T : Finset (Fin 3), T ⊆ S → B.IsClique (T : Set (Fin 3)) → T.card ≤ 2 - 1) ∧
      (S.biUnion γ).card = 5 ∧
      ¬ ((S.biUnion γ).card ≤ S.card ^ 2 - S.card + 2 - 1) ∧
      (S.biUnion γ).card = 3 * S.card - S.card + 2 - 1 := by
  refine ⟨⊤, ⊥, case2InitColoring, Finset.univ, {0, 1},
    SimpleGraph.isTTree_top_fin 3, bot_le, bot_cliqueFree_three,
    ?_, fun _ _ hadj ↦ False.elim hadj, ?_, isLegalBobMove_case2,
    by decide, ?_, by decide, by decide, by decide⟩
  · intro u
    fin_cases u <;> decide
  · intro u v hadj _
    have hne : u ≠ v := (SimpleGraph.top_adj _ _).mp hadj
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact absurd rfl hne
      | decide
  · intro T _ hTcl
    exact Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      exact hTcl ha hb hne

/-- General repaired subclique color-union bound for Bob's blue-neighbor choice `S ⊆ K`: whenever
every vertex `u ∈ S` has a color set `γ u` of cardinality `t` with `B`-adjacent color sets
disjoint and red-adjacent color sets in `H` sharing one color, and `(K, S)` is a legal move for Bob
in the `(t, ω)`-game, the color union `S.biUnion γ` has cardinality at most
`t * S.card - S.card + ω - 1` (attained with equality by `exists_case2_subclique_counterexample`).
-/
theorem card_biUnion_blueNeighbors_le {n t ω : ℕ} {α : Type*} [DecidableEq α]
    {H B : SimpleGraph (Fin n)} {γ : Fin n → Finset α} {K S : Finset (Fin n)}
    (hcard : ∀ u ∈ S, (γ u).card = t)
    (hblue : ∀ ⦃u v : Fin n⦄, u ∈ S → v ∈ S → B.Adj u v → Disjoint (γ u) (γ v))
    (hred : ∀ ⦃u v : Fin n⦄, u ∈ S → v ∈ S → H.Adj u v → ¬ B.Adj u v → (γ u ∩ γ v).card = 1)
    (hbob : IsLegalBobMove t ω H B K S) :
    (S.biUnion γ).card ≤ t * S.card - S.card + ω - 1 := by
  rcases eq_or_ne ω 0 with rfl | hω0
  · exact False.elim (hbob.cliqueFree {Fin.last n} ⟨by simp, Finset.card_singleton _⟩)
  have hω1 : 1 ≤ ω := Nat.pos_of_ne_zero hω0
  rcases eq_or_ne t 0 with rfl | ht0
  · have hK0 : K = ∅ := Finset.card_eq_zero.mp hbob.isNClique.card_eq
    have hS0 : S = ∅ := Finset.subset_empty.mp (hK0 ▸ hbob.subset)
    simp [hS0]
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have hS_cf : ∀ T : Finset (Fin n), T ⊆ S → B.IsClique (T : Set (Fin n)) →
      T.card ≤ ω - 1 := by
    intro T hTS hTcl
    by_contra! hgt
    obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (by omega : ω ≤ T.card)
    exact (attachFinCliqueGraph_cliqueFree_iff.mp hbob.cliqueFree).2 T' (hT'T.trans hTS)
      ⟨hTcl.subset hT'T, hT'card⟩
  have hle := card_biUnion_le_of_cliqueFree (hbob.isNClique.isClique.subset hbob.subset)
    hcard hblue hred hS_cf
  have hts : S.card ≤ t * S.card := Nat.le_mul_of_pos_left S.card ht1
  have harith : S.card * (t - 1) + (ω - 1) = t * S.card - S.card + ω - 1 := by
    have hsum1 : 1 ≤ t * S.card - S.card + ω := by omega
    zify [ht1, hω1, hts, hsum1]
    ring
  exact hle.trans_eq harith

end CaseTwoSubclique

end Papers.arxiv_2302_09028
