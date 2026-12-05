module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyan Ma, Ligong Wang, "Distance spectral
   conditions for $ID$-factor-critical and fractional $[a, b]$-factor of graphs",
   arXiv:2310.19259, https://arxiv.org/abs/2310.19259. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SpectralRadius
public import PaperLib.Combinatorics.GraphFactor.FractionalFactor
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Factor Criteria, Spectral Preliminaries, and $ID$-Factor-Criticality (`arXiv:2310.19259`)

Formalization of the background factor characterizations, distance-spectral lemmas, and the
distance spectral radius analysis of $ID$-factor-criticality from Ma and Wang
(`arXiv:2310.19259`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2310_19259`.

## Main declarations

1. **Matching and fractional factor criteria**: Hall's $1$-factor theorem
   (`hall_perfectMatching_iff`), Tutte's $1$-factor theorem (`tutte_perfectMatching_iff`), Tutte's
   fractional $1$-factor theorem (`tutte_fractionalOneFactor_iff`), and the Tutte-type
   $ID$-factor-criticality criterion (`idFactorCritical_iff_forall_indepSet_oddComponents_le`).
2. **Equitable quotients and distance spectral radius lemmas**: repaired equitable quotient
   spectrum and spectral radius theorem (`equitableQuotient_isRoot_and_spectralRadius`) plus a
   counterexample to the literal quotient typo (`le4_literal_counterexample`), strict distance
   spectral monotonicity under edge deletion (`distMatrixSpectralRadius_lt_deleteEdge`), and the
   repaired Lin–Zhang clique-join minimization theorem
   (`distMatrixSpectralRadius_joinCliqueUnion_ge`) plus a counterexample to the literal
   disjoint-union typo (`le6_literal_disjointUnion_counterexample`).
3. **$ID$-factor-criticality and distance spectral radius**: the candidate extremal graph
   `paperExtremalIDGraph`, non-vacuity witness (`th1_hypotheses_nonvacuous`), a connected
   $11$-vertex counterexample disproving the paper's threshold (`th1_counterexample`), the sharp
   edge-count and distance spectral radius sufficiency theorems
   (`idFactorCritical_of_card_edgeFinset_ge`, `idFactorCritical_of_distMatrixSpectralRadius_lt`),
   and sharpness on `cycleGraph 4` (`idFactorCritical_of_distMatrixSpectralRadius_lt_sharpness`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.19259`):
- : `hall_perfectMatching_iff` (repaired `S ⊆ A` + covering bipartition).
- : `tutte_perfectMatching_iff`.
- : `tutte_fractionalOneFactor_iff`.
- : `equitableQuotient_isRoot_and_spectralRadius` and `le4_literal_counterexample`.
- : `distMatrixSpectralRadius_lt_deleteEdge`.
- : `distMatrixSpectralRadius_joinCliqueUnion_ge` and
  `le6_literal_disjointUnion_counterexample`.
- : `idFactorCritical_iff_forall_indepSet_oddComponents_le`.
- : `paperExtremalIDGraph`, `th1_hypotheses_nonvacuous`, `th1_counterexample`,
  `th1_literal_disproof`, `idFactorCritical_of_card_edgeFinset_ge`,
  `idFactorCritical_of_distMatrixSpectralRadius_lt`, and
  `idFactorCritical_of_distMatrixSpectralRadius_lt_sharpness`.

## Formalization notes

Documents statement discrepancies in , , , and
refutes  with a genuine $11$-vertex connected counterexample and a sharp repaired
distance spectral condition. See `Papers/arxiv_2310_19259/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2310_19259

open SimpleGraph
open scoped Matrix

/-! ### 1. Matching and Fractional Factor Characterizations -/

section MatchingCriteria

/-- **Hall's $1$-factor theorem**: a finite bipartite graph `G` with covering bipartition `(A, B)`
(`A ∪ B = Set.univ`) has a perfect matching if and only if `A.ncard = B.ncard` and every
`S ⊆ A` satisfies `S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard`. -/
theorem hall_perfectMatching_iff {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (huni : A ∪ B = Set.univ) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      A.ncard = B.ncard ∧ ∀ S : Set V, S ⊆ A → S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    have huniq := Subgraph.isPerfectMatching_iff.mp hM
    let mate : V → V := fun v ↦ (huniq v).exists.choose
    have hmate_adj : ∀ v : V, M.Adj v (mate v) := fun v ↦ (huniq v).exists.choose_spec
    have hmate_inj : Function.Injective mate := fun u v huv ↦ by
      have hu : M.Adj (mate u) u := (hmate_adj u).symm
      have hv : M.Adj (mate u) v := huv ▸ (hmate_adj v).symm
      exact ((huniq (mate u)).unique hu hv)
    have hAB_le : A.ncard ≤ B.ncard := by
      refine Set.ncard_le_ncard_of_injOn mate ?_ (fun x _ y _ hxy ↦ hmate_inj hxy)
        (Set.toFinite B)
      intro a ha
      exact hAB.mem_of_mem_adj ha (M.adj_sub (hmate_adj a))
    have hBA_le : B.ncard ≤ A.ncard := by
      refine Set.ncard_le_ncard_of_injOn mate ?_ (fun x _ y _ hxy ↦ hmate_inj hxy)
        (Set.toFinite A)
      intro b hb
      exact hAB.mem_of_mem_adj' hb (M.adj_sub (hmate_adj b)).symm
    refine ⟨le_antisymm hAB_le hBA_le, fun S _ ↦ ?_⟩
    refine Set.ncard_le_ncard_of_injOn mate ?_ (fun x _ y _ hxy ↦ hmate_inj hxy)
      (Set.toFinite _)
    intro x hx
    exact Set.mem_biUnion hx (M.adj_sub (hmate_adj x))
  · rintro ⟨hcard, hHall⟩
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨M, hAM, hMatch⟩ := exists_isMatching_of_forall_ncard_le hAB hHall
    let mate : A → V := fun a ↦ (hMatch (hAM a.2)).exists.choose
    have hmate_adj : ∀ a : A, M.Adj a.1 (mate a) := fun a ↦ (hMatch (hAM a.2)).exists.choose_spec
    have hmate_inj : Function.Injective mate := fun a₁ a₂ h ↦ by
      have h1 : M.Adj (mate a₁) a₁.1 := (hmate_adj a₁).symm
      have h2 : M.Adj (mate a₁) a₂.1 := h ▸ (hmate_adj a₂).symm
      have hm : mate a₁ ∈ M.verts := (hmate_adj a₁).snd_mem
      exact Subtype.ext ((hMatch hm).unique h1 h2)
    have himg : Set.range mate ⊆ M.verts ∩ B := by
      rintro _ ⟨a, rfl⟩
      exact ⟨(hmate_adj a).snd_mem, hAB.mem_of_mem_adj a.2 (M.adj_sub (hmate_adj a))⟩
    have hA_le : A.ncard ≤ (M.verts ∩ B).ncard := by
      have hrange : (Set.range mate).ncard = A.ncard := by
        rw [Set.ncard_range_of_injective hmate_inj, Nat.card_coe_set_eq]
      rw [← hrange]
      exact Set.ncard_le_ncard himg (Set.toFinite _)
    have hB_eq : M.verts ∩ B = B :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right (hcard ▸ hA_le) (Set.toFinite B)
    have hBM : B ⊆ M.verts := hB_eq ▸ Set.inter_subset_left
    have hspan : M.IsSpanning := Subgraph.isSpanning_iff.mpr <| by
      rw [← Set.univ_subset_iff, ← huni]
      exact Set.union_subset hAM hBM
    exact ⟨M, hMatch, hspan⟩

/-- **Tutte's $1$-factor theorem**: a finite graph `G` has a perfect matching if and only if every
vertex subset `S` satisfies `((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤ S.ncard`.
-/
theorem tutte_perfectMatching_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ S : Set V, ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤ S.ncard := by
  rw [SimpleGraph.tutte]
  refine forall_congr' fun S ↦ ?_
  rw [SimpleGraph.IsTutteViolator, not_lt]

/-- **Tutte's fractional $1$-factor theorem**: a finite simple graph `G` has a fractional
`[1, 1]`-factor if and only if for every `S : Finset V`, the number of vertices outside `S` having
all neighbors inside `S` is at most `S.card`. -/
theorem tutte_fractionalOneFactor_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasFractionalABFactor 1 1 ↔
      ∀ S : Finset V,
        (Finset.univ.filter fun v ↦ v ∉ S ∧ G.neighborFinset v \ S = ∅).card ≤ S.card :=
  SimpleGraph.hasFractionalABFactor_one_one_iff_forall_isolated_le

/-- **Tutte-type characterization of $ID$-factor-critical graphs**: a finite graph `G` is
$ID$-factor-critical if and only if for every independent set `I` of the same cardinality parity
as `V` and every `S ⊆ Iᶜ`, the graph `G - (I ∪ S)` has at most `S.ncard` odd components. -/
theorem idFactorCritical_iff_forall_indepSet_oddComponents_le {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.IsIDFactorCritical ↔
      ∀ I S : Set V, G.IsIndepSet I → (Even I.ncard ↔ Even (Nat.card V)) → S ⊆ Iᶜ →
        ((⊤ : G.Subgraph).deleteVerts (I ∪ S)).coe.oddComponents.ncard ≤ S.ncard := by
  rw [SimpleGraph.isIDFactorCritical_iff_forall_indepSet_oddComponents_le]
  refine forall_congr' fun I ↦ forall_congr' fun S ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ?_
  rw [Set.subset_compl_iff_disjoint_left]

end MatchingCriteria

/-! ### 2. Equitable Quotients and Distance Spectral Monotonicity -/

section SpectralPreliminaries

/-- **Equitable quotient spectrum and spectral radius**: if `π : V → ι` is a surjective equitable
partition of a real symmetric matrix `M` with quotient matrix `R`, then every root of `R.charpoly`
is a root of `M.charpoly`, and when `M` is entrywise nonnegative, the largest real root of
`R.charpoly` equals `M.realSpectralRadius`. -/
theorem equitableQuotient_isRoot_and_spectralRadius {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [DecidableEq ι] {π : V → ι} (hπ : Function.Surjective π)
    {M : Matrix V V ℝ} {R : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hEq : Matrix.IsEquitablePartition π R M) :
    (∀ μ : ℝ, R.charpoly.IsRoot μ → M.charpoly.IsRoot μ) ∧
      ((∀ i j, 0 ≤ M i j) → sSup {μ : ℝ | R.charpoly.IsRoot μ} = M.realSpectralRadius) := by
  refine ⟨fun μ hμ ↦ hEq.isRoot_charpoly hπ hμ, fun hnn ↦ ?_⟩
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [hEq.csSup_isRoot_charpoly_eq_maxEigenvalue hπ hH hnn]
  exact (hM.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn).symm

/-- **Counterexample to an unscaled graph-quotient identification**: for the connected graph
`G = (⊤ : SimpleGraph (Fin 2))`, the nonnegative irreducible symmetric matrix
`M = (2 : ℝ) • G.distanceMatrix ℝ` has surjective equitable quotient `R = Matrix.of (fun _ _ ↦ 2)`
whose largest eigenvalue is `2 = M.realSpectralRadius`, whereas `G.distMatrixSpectralRadius = 1`.
-/
theorem le4_literal_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (π : Fin 2 → Fin 1) (M : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ),
      G.Connected ∧ M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧ M.IsIrreducible ∧
        Function.Surjective π ∧ Matrix.IsEquitablePartition π R M ∧
        sSup {μ : ℝ | R.charpoly.IsRoot μ} = 2 ∧
        M.realSpectralRadius = 2 ∧
        G.distMatrixSpectralRadius = 1 ∧
        G.distMatrixSpectralRadius ≠ sSup {μ : ℝ | R.charpoly.IsRoot μ} := by
  let G : SimpleGraph (Fin 2) := ⊤
  let π : Fin 2 → Fin 1 := fun _ ↦ 0
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • G.distanceMatrix ℝ
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  have hG_conn : G.Connected := connected_top
  have hM_symm : M.IsSymm := by
    ext i j
    simp [M, G.dist_comm, distanceMatrix_apply]
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦
    mul_nonneg (by norm_num) (G.distanceMatrix_nonneg i j)
  have hM_irr : M.IsIrreducible := by
    refine ⟨hM_nn, fun i j ↦ ?_⟩
    let _ : Quiver (Fin 2) := M.toQuiver
    have hpos : ∀ a b : Fin 2, a ≠ b → (0 : ℝ) < M a b := fun a b hab ↦ by
      simp only [M, Matrix.smul_apply, smul_eq_mul, distanceMatrix_apply]
      have hd : G.dist a b = 1 := dist_eq_one_iff_adj.mpr (show G.Adj a b from hab)
      rw [hd]; norm_num
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hki⟩ := exists_ne i
      refine ⟨(Quiver.Hom.toPath (PLift.up (hpos i k hki.symm))).comp
        (Quiver.Hom.toPath (PLift.up (hpos k i hki))), ?_⟩
      simp only [@Quiver.Path.length_comp (Fin 2) _, @Quiver.Path.length_toPath (Fin 2) _]
      omega
    · refine ⟨Quiver.Hom.toPath (PLift.up (hpos i j hij)), ?_⟩
      simp only [@Quiver.Path.length_toPath (Fin 2) _]; omega
  have hπ_surj : Function.Surjective π := fun b ↦ ⟨0, Subsingleton.elim _ b⟩
  have hEq : Matrix.IsEquitablePartition π R M := fun i b ↦ by
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ π j = b) = Finset.univ := by
      ext j; simp [Subsingleton.elim (π j) b]
    rw [hfilt, Fin.sum_univ_two]
    have h01 : G.dist (0 : Fin 2) 1 = 1 :=
      dist_eq_one_iff_adj.mpr (show G.Adj 0 1 by decide)
    have h10 : G.dist (1 : Fin 2) 0 = 1 :=
      dist_eq_one_iff_adj.mpr (show G.Adj 1 0 by decide)
    fin_cases i <;> simp [M, R, distanceMatrix_apply, h01, h10]
  have hR_root : ∀ μ : ℝ, R.charpoly.IsRoot μ ↔ μ = 2 := fun μ ↦ by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_one,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    dsimp only [R]
    rw [Matrix.of_apply, sub_eq_zero]
  have hR_set : {μ : ℝ | R.charpoly.IsRoot μ} = {(2 : ℝ)} := by
    ext μ; exact hR_root μ
  have hR_sup : sSup {μ : ℝ | R.charpoly.IsRoot μ} = 2 := by
    rw [hR_set, csSup_singleton]
  have hM_rad : M.realSpectralRadius = 2 := by
    have hspec := (equitableQuotient_isRoot_and_spectralRadius hπ_surj hM_symm hEq).2 hM_nn
    rw [← hspec, hR_sup]
  have hG_rad : G.distMatrixSpectralRadius = 1 := by
    rw [show G = (⊤ : SimpleGraph (Fin 2)) from rfl, distMatrixSpectralRadius_top,
      Fintype.card_fin]
    norm_num
  refine ⟨G, π, M, R, hG_conn, hM_symm, hM_nn, hM_irr, hπ_surj, hEq, hR_sup, hM_rad, hG_rad, ?_⟩
  rw [hG_rad, hR_sup]; norm_num

/-- **Distance spectral monotonicity under edge deletion**: deleting an edge `s(u, v)` from `G`
strictly increases the distance spectral radius whenever `G.deleteEdges {s(u, v)}` remains
connected. -/
theorem distMatrixSpectralRadius_lt_deleteEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (hdel : (G.deleteEdges {s(u, v)}).Connected) :
    G.distMatrixSpectralRadius < (G.deleteEdges {s(u, v)}).distMatrixSpectralRadius :=
  hdel.distMatrixSpectralRadius_lt_deleteEdge huv

/-- **Lin–Zhang clique-join minimization**: among clique-union joins `joinCliqueUnion s ns` with
`s ≥ 1` and `p ≥ 2` clique parts of sizes `ns i ≥ 1` summing to `n - s`, the distance spectral
radius is minimized by `extremalJoinClique s (n - s - p + 1) (p - 1) 1`. -/
theorem distMatrixSpectralRadius_joinCliqueUnion_ge {p s n : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s)
    {ns : Fin p → ℕ} (hns : ∀ i, 1 ≤ ns i) (hsum : ∑ i : Fin p, ns i = n - s) :
    (extremalJoinClique s (n - s - p + 1) (p - 1) 1).distMatrixSpectralRadius ≤
      (joinCliqueUnion s ns).distMatrixSpectralRadius :=
  distMatrixSpectralRadius_extremalJoinClique_le_joinCliqueUnion hp hs hns hsum

/-- **Counterexample to replacing join by disjoint union**: for `p = 2, s = 1, n = 3` and
`ns = ![1, 1]`, the disjoint union `(⊤ : SimpleGraph (Fin 1)) ⊕g cliqueUnion ns` is edgeless with
distance spectral radius `0`, strictly below the extremal join's positive spectral radius.
-/
theorem le6_literal_disjointUnion_counterexample :
    ∃ (ns : Fin 2 → ℕ),
      (∀ i, 1 ≤ ns i) ∧ (∑ i : Fin 2, ns i = 3 - 1) ∧
        ((⊤ : SimpleGraph (Fin 1)) ⊕g cliqueUnion ns).distMatrixSpectralRadius = 0 ∧
        0 < (extremalJoinClique 1 (3 - 1 - 2 + 1) (2 - 1) 1).distMatrixSpectralRadius ∧
        ¬ ((extremalJoinClique 1 (3 - 1 - 2 + 1) (2 - 1) 1).distMatrixSpectralRadius ≤
          ((⊤ : SimpleGraph (Fin 1)) ⊕g cliqueUnion ns).distMatrixSpectralRadius) := by
  let ns : Fin 2 → ℕ := ![1, 1]
  have hns : ∀ i : Fin 2, 1 ≤ ns i := fun i ↦ by fin_cases i <;> decide
  have hsum : ∑ i : Fin 2, ns i = 3 - 1 := by decide
  have hbot : (⊤ : SimpleGraph (Fin 1)) ⊕g cliqueUnion ns = ⊥ := by
    ext u v
    rcases u with u | ⟨i, u⟩ <;> rcases v with v | ⟨j, v⟩
    · simp [Subsingleton.elim u v]
    · simp
    · simp
    · simp only [sum_adj_inr, cliqueUnion_adj, bot_adj, iff_false, not_and]
      intro hne hij
      apply hne
      subst hij
      have hui : Subsingleton (Fin (ns i)) := by
        fin_cases i <;> dsimp [ns] <;> infer_instance
      exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim u v))
  have hdisj0 : ((⊤ : SimpleGraph (Fin 1)) ⊕g cliqueUnion ns).distMatrixSpectralRadius = 0 := by
    rw [hbot, distMatrixSpectralRadius_bot]
  let E := extremalJoinClique 1 (3 - 1 - 2 + 1) (2 - 1) 1
  have hE_conn : E.Connected := connected_extremalJoinClique (s := 1) (by omega) 1 1 1
  have hW_pos : 0 < E.distanceWienerIndex := by
    let v0 : Fin 1 ⊕ (Fin (3 - 1 - 2 + 1) ⊕ Σ _ : Fin (2 - 1), Fin 1) := .inl 0
    let v1 : Fin 1 ⊕ (Fin (3 - 1 - 2 + 1) ⊕ Σ _ : Fin (2 - 1), Fin 1) := .inr (.inl 0)
    have : Nontrivial (Fin 1 ⊕ (Fin (3 - 1 - 2 + 1) ⊕ Σ _ : Fin (2 - 1), Fin 1)) :=
      ⟨⟨v0, v1, by simp [v0, v1]⟩⟩
    have htr : 0 < E.transmission v0 := hE_conn.transmission_pos v0
    have h2W : 2 * E.distanceWienerIndex =
        ∑ u, E.transmission u := E.two_mul_distanceWienerIndex_eq_sum_transmission
    have hle : E.transmission v0 ≤ ∑ u, E.transmission u :=
      Finset.single_le_sum (fun u _ ↦ Nat.zero_le _) (Finset.mem_univ v0)
    omega
  have hE_pos : 0 < E.distMatrixSpectralRadius := by
    have hlb := E.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius
    have hW_r : (0 : ℝ) < 2 * (E.distanceWienerIndex : ℝ) /
        (Fintype.card (Fin 1 ⊕ (Fin (3 - 1 - 2 + 1) ⊕ Σ _ : Fin (2 - 1), Fin 1)) : ℝ) := by
      have hcard : 0 < Fintype.card
          (Fin 1 ⊕ (Fin (3 - 1 - 2 + 1) ⊕ Σ _ : Fin (2 - 1), Fin 1)) := Fintype.card_pos
      positivity
    exact hW_r.trans_le hlb
  refine ⟨ns, hns, hsum, hdisj0, hE_pos, ?_⟩
  rw [hdisj0]
  exact not_le_of_gt hE_pos

end SpectralPreliminaries

/-! ### 3. $ID$-Factor-Criticality, Candidate Extremal Disproof, and Sharp Repaired Bound -/

section IDFactorCriticalThreshold

/-- Candidate extremal graph family `(I_r ∨ K_r) ∨ (K_{n - 3r - 1} + I_{r + 1})`. -/
@[expose] def paperExtremalIDGraph (r n : ℕ) :
    SimpleGraph ((Fin r ⊕ Fin r) ⊕ (Fin (n - 3 * r - 1) ⊕ Fin (r + 1))) :=
  ((⊥ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin r))).join
    ((⊤ : SimpleGraph (Fin (n - 3 * r - 1))) ⊕g (⊥ : SimpleGraph (Fin (r + 1))))

/-- Definitional unfolding of `paperExtremalIDGraph`. -/
theorem paperExtremalIDGraph_def (r n : ℕ) :
    paperExtremalIDGraph r n =
      ((⊥ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin r))).join
        ((⊤ : SimpleGraph (Fin (n - 3 * r - 1))) ⊕g (⊥ : SimpleGraph (Fin (r + 1)))) := rfl

private theorem isIDFactorCritical_top {V : Type*} [Finite V] :
    (⊤ : SimpleGraph V).IsIDFactorCritical := by
  rw [isIDFactorCritical_iff]
  intro I _ hpar
  have heven_compl : Even (Nat.card (Iᶜ : Set V)) := by
    rw [Nat.card_coe_set_eq]
    have hsum : I.ncard + (Iᶜ).ncard = Nat.card V := Set.ncard_add_ncard_compl I
    have hmod : I.ncard % 2 = (Nat.card V) % 2 := by
      rcases Nat.even_or_odd I.ncard with he | ho
      · have hv := hpar.mp he
        rw [Nat.even_iff.mp he, Nat.even_iff.mp hv]
      · have hv : Odd (Nat.card V) := Nat.not_even_iff_odd.mp fun hev ↦
          (Nat.not_even_iff_odd.mpr ho) (hpar.mpr hev)
        rw [Nat.odd_iff.mp ho, Nat.odd_iff.mp hv]
    rw [Nat.even_iff]
    omega
  have hind : (⊤ : SimpleGraph V).induce (Iᶜ : Set V) = (⊤ : SimpleGraph (Iᶜ : Set V)) := by
    ext x y
    simp [Subtype.ext_iff]
  rw [hind]
  have hcl : (⊤ : SimpleGraph (Iᶜ : Set V)).IsClique Set.univ := fun x _ y _ hxy ↦ hxy
  have hmatch : ∃ M : (⊤ : SimpleGraph (Iᶜ : Set V)).Subgraph,
      M.verts = Set.univ ∧ M.IsMatching := by
    rw [← hcl.even_iff_exists_isMatching (Set.toFinite _), Set.ncard_univ]
    exact heven_compl
  obtain ⟨M, hverts, hM⟩ := hmatch
  exact ⟨M, hM, Subgraph.isSpanning_iff.mpr hverts⟩

private theorem dist_eq_two_of_universal_left {W : Type*} {H : SimpleGraph W}
    (G : SimpleGraph (Fin 1 ⊕ W)) (hG : G = (⊥ : SimpleGraph (Fin 1)).join H)
    {x y : Fin 1 ⊕ W} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) : G.dist x y = 2 := by
  subst hG
  have hbot_conn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩
  have hconn : ((⊥ : SimpleGraph (Fin 1)).join H).Connected :=
    connected_join_of_left hbot_conn
  have hgt : 1 < ((⊥ : SimpleGraph (Fin 1)).join H).dist x y :=
    hconn.one_lt_dist_of_ne_of_not_adj hxy hnadj
  rcases x with a | a <;> rcases y with b | b
  · exact absurd (congrArg Sum.inl (Subsingleton.elim a b)) hxy
  · exact absurd (join_adj_inl_inr a b) hnadj
  · exact absurd (join_adj_inr_inl a b) hnadj
  · let w : ((⊥ : SimpleGraph (Fin 1)).join H).Walk (.inr a) (.inr b) :=
      Walk.cons (join_adj_inr_inl a 0) (Walk.cons (join_adj_inl_inr 0 b) Walk.nil)
    have hle : ((⊥ : SimpleGraph (Fin 1)).join H).dist (.inr a) (.inr b) ≤ 2 := by
      simpa [w] using dist_le w
    omega

private theorem dist_paperExtremalIDGraph_one_eleven_eq_two
    {x y : (Fin 1 ⊕ Fin 1) ⊕ (Fin (11 - 3 * 1 - 1) ⊕ Fin (1 + 1))}
    (hxy : x ≠ y) (hnadj : ¬ (paperExtremalIDGraph 1 11).Adj x y) :
    (paperExtremalIDGraph 1 11).dist x y = 2 := by
  let H := paperExtremalIDGraph 1 11
  change H.dist x y = 2
  have hbot_conn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩
  have hL : ((⊥ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 1))).Connected :=
    connected_join_of_left hbot_conn
  have hconn : H.Connected := connected_join_of_left hL
  have hgt : 1 < H.dist x y := hconn.one_lt_dist_of_ne_of_not_adj hxy hnadj
  have hinl : ∀ a b : Fin 1 ⊕ Fin 1, a ≠ b →
      ((⊥ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 1))).Adj a b := by
    rintro (a | a) (b | b) hab
    · exact absurd (congrArg Sum.inl (Subsingleton.elim a b)) hab
    · exact join_adj_inl_inr a b
    · exact join_adj_inr_inl a b
    · exact absurd (congrArg Sum.inr (Subsingleton.elim a b)) hab
  rcases x with a | a <;> rcases y with b | b
  · exact absurd (join_adj_inl.mpr (hinl a b fun h ↦ hxy (congrArg Sum.inl h))) hnadj
  · exact absurd (join_adj_inl_inr a b) hnadj
  · exact absurd (join_adj_inr_inl a b) hnadj
  · have hadj1 : H.Adj (.inr a) (.inl (.inl 0)) := by
      dsimp only [H]
      rw [paperExtremalIDGraph_def]
      exact join_adj_inr_inl a (Sum.inl (0 : Fin 1))
    have hadj2 : H.Adj (.inl (.inl 0)) (.inr b) := by
      dsimp only [H]
      rw [paperExtremalIDGraph_def]
      exact join_adj_inl_inr (Sum.inl (0 : Fin 1)) b
    let w : H.Walk (.inr a) (.inr b) := Walk.cons hadj1 (Walk.cons hadj2 Walk.nil)
    have hle : H.dist (.inr a) (.inr b) ≤ 2 := by
      simpa [w] using dist_le w
    omega

private theorem le_distMatrixSpectralRadius_paperExtremal_one_eleven :
    (140 : ℝ) / 11 ≤ (paperExtremalIDGraph 1 11).distMatrixSpectralRadius := by
  classical
  let H := paperExtremalIDGraph 1 11
  let W := (Fin 1 ⊕ Fin 1) ⊕ (Fin (11 - 3 * 1 - 1) ⊕ Fin (1 + 1))
  have hcard : Fintype.card W = 11 := by
    simp [W, Fintype.card_sum, Fintype.card_fin]
  have hdist : ∀ x y : W,
      H.dist x y = if x = y then 0 else if H.Adj x y then 1 else 2 := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hadj : H.Adj x y
      · simp [hxy, hadj, dist_eq_one_iff_adj.mpr hadj]
      · simp only [hxy, ↓reduceIte, hadj]
        exact dist_paperExtremalIDGraph_one_eleven_eq_two hxy hadj
  have hsum_tr : ∑ x : W, H.transmission x = 140 := by
    have htr : ∀ x : W, H.transmission x =
        ∑ y : W, if x = y then 0 else if H.Adj x y then 1 else 2 := fun x ↦ by
      rw [transmission_def]
      exact Finset.sum_congr rfl fun y _ ↦ hdist x y
    have h7 : ∀ j : Fin (11 - 3 * 1 - 1),
        (∑ x : Fin 1 ⊕ Fin 1, (if (.inr (.inl j) : W) = .inl x then 0
          else if H.Adj (.inr (.inl j)) (.inl x) then 1 else 2)) +
        ((∑ k : Fin (11 - 3 * 1 - 1), (if (.inr (.inl j) : W) = .inr (.inl k) then 0
          else if H.Adj (.inr (.inl j)) (.inr (.inl k)) then 1 else 2)) +
         ∑ k : Fin (1 + 1), (if (.inr (.inl j) : W) = .inr (.inr k) then 0
          else if H.Adj (.inr (.inl j)) (.inr (.inr k)) then 1 else 2)) = 12 := fun j ↦ by
      have h1 : ∑ x : Fin 1 ⊕ Fin 1, (if (.inr (.inl j) : W) = .inl x then 0
          else if H.Adj (.inr (.inl j)) (.inl x) then 1 else 2) = 2 := by
        simp [H, paperExtremalIDGraph_def, join_adj_inr_inl]
      have h2 : ∑ k : Fin (11 - 3 * 1 - 1), (if (.inr (.inl j) : W) = .inr (.inl k) then 0
          else if H.Adj (.inr (.inl j)) (.inr (.inl k)) then 1 else 2) = 6 := by
        have hk : ∀ k : Fin (11 - 3 * 1 - 1),
            (if (.inr (.inl j) : W) = .inr (.inl k) then 0
              else if H.Adj (.inr (.inl j)) (.inr (.inl k)) then 1 else 2) =
            if j = k then 0 else 1 := fun k ↦ by
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [H, paperExtremalIDGraph_def, hjk]
        simp_rw [hk]
        have heq : (Finset.univ.erase j : Finset (Fin (11 - 3 * 1 - 1))).card = 6 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hzero : (if j = j then 0 else 1) = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have hrest : ∑ k ∈ Finset.univ.erase j, (if j = k then 0 else 1) = 6 := by
          calc ∑ k ∈ Finset.univ.erase j, (if j = k then 0 else 1)
              = ∑ _k ∈ Finset.univ.erase j, 1 := Finset.sum_congr rfl fun k hk ↦
                  ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hk).1
            _ = 6 := by rw [Finset.sum_const, heq, smul_eq_mul, mul_one]
        omega
      have h3 : ∑ k : Fin (1 + 1), (if (.inr (.inl j) : W) = .inr (.inr k) then 0
          else if H.Adj (.inr (.inl j)) (.inr (.inr k)) then 1 else 2) = 4 := by
        simp [H, paperExtremalIDGraph_def]
      omega
    have h2 : ∀ k : Fin (1 + 1),
        (∑ x : Fin 1 ⊕ Fin 1, (if (.inr (.inr k) : W) = .inl x then 0
          else if H.Adj (.inr (.inr k)) (.inl x) then 1 else 2)) +
        ((∑ j : Fin (11 - 3 * 1 - 1), (if (.inr (.inr k) : W) = .inr (.inl j) then 0
          else if H.Adj (.inr (.inr k)) (.inr (.inl j)) then 1 else 2)) +
         ∑ l : Fin (1 + 1), (if (.inr (.inr k) : W) = .inr (.inr l) then 0
          else if H.Adj (.inr (.inr k)) (.inr (.inr l)) then 1 else 2)) = 18 := fun k ↦ by
      have ha : ∑ x : Fin 1 ⊕ Fin 1, (if (.inr (.inr k) : W) = .inl x then 0
          else if H.Adj (.inr (.inr k)) (.inl x) then 1 else 2) = 2 := by
        simp [H, paperExtremalIDGraph_def, join_adj_inr_inl]
      have hb : ∑ j : Fin (11 - 3 * 1 - 1), (if (.inr (.inr k) : W) = .inr (.inl j) then 0
          else if H.Adj (.inr (.inr k)) (.inr (.inl j)) then 1 else 2) = 14 := by
        simp [H, paperExtremalIDGraph_def]
      have hc : ∑ l : Fin (1 + 1), (if (.inr (.inr k) : W) = .inr (.inr l) then 0
          else if H.Adj (.inr (.inr k)) (.inr (.inr l)) then 1 else 2) = 2 := by
        fin_cases k <;> simp [H, paperExtremalIDGraph_def, Fin.sum_univ_two]
      omega
    have hL0 : ∀ a : Fin 1 ⊕ Fin 1,
        (∑ b : Fin 1 ⊕ Fin 1, (if (.inl a : W) = .inl b then 0
          else if H.Adj (.inl a) (.inl b) then 1 else 2)) +
        ((∑ j : Fin (11 - 3 * 1 - 1), (if (.inl a : W) = .inr (.inl j) then 0
          else if H.Adj (.inl a) (.inr (.inl j)) then 1 else 2)) +
         ∑ k : Fin (1 + 1), (if (.inl a : W) = .inr (.inr k) then 0
          else if H.Adj (.inl a) (.inr (.inr k)) then 1 else 2)) = 10 := fun a ↦ by
      have ha : ∑ b : Fin 1 ⊕ Fin 1, (if (.inl a : W) = .inl b then 0
          else if H.Adj (.inl a) (.inl b) then 1 else 2) = 1 := by
        rcases a with a | a <;>
          simp [H, paperExtremalIDGraph_def, Subsingleton.elim a 0]
      have hb : ∑ j : Fin (11 - 3 * 1 - 1), (if (.inl a : W) = .inr (.inl j) then 0
          else if H.Adj (.inl a) (.inr (.inl j)) then 1 else 2) = 7 := by
        simp [H, paperExtremalIDGraph_def, join_adj_inl_inr]
      have hc : ∑ k : Fin (1 + 1), (if (.inl a : W) = .inr (.inr k) then 0
          else if H.Adj (.inl a) (.inr (.inr k)) then 1 else 2) = 2 := by
        simp [H, paperExtremalIDGraph_def, join_adj_inl_inr]
      omega
    have htr_l : ∀ a : Fin 1 ⊕ Fin 1, H.transmission (.inl a) = 10 := fun a ↦ by
      rw [htr]
      dsimp only [W]
      rw [Fintype.sum_sum_type]
      conv_lhs => enter [2]; rw [Fintype.sum_sum_type]
      exact hL0 a
    have htr_m : ∀ j : Fin (11 - 3 * 1 - 1), H.transmission (.inr (.inl j)) = 12 := fun j ↦ by
      rw [htr]
      dsimp only [W]
      rw [Fintype.sum_sum_type]
      conv_lhs => enter [2]; rw [Fintype.sum_sum_type]
      exact h7 j
    have htr_r : ∀ k : Fin (1 + 1), H.transmission (.inr (.inr k)) = 18 := fun k ↦ by
      rw [htr]
      dsimp only [W]
      rw [Fintype.sum_sum_type]
      conv_lhs => enter [2]; rw [Fintype.sum_sum_type]
      exact h2 k
    dsimp only [W]
    rw [Fintype.sum_sum_type]
    conv_lhs => enter [2]; rw [Fintype.sum_sum_type]
    simp_rw [htr_l, htr_m, htr_r]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  have h2W : 2 * H.distanceWienerIndex = 140 := by
    rw [H.two_mul_distanceWienerIndex_eq_sum_transmission, hsum_tr]
  have hlb := H.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius
  have h2Wr : (2 : ℝ) * (H.distanceWienerIndex : ℝ) = 140 := by exact_mod_cast h2W
  rw [h2Wr, hcard] at hlb
  norm_num at hlb
  exact hlb

/-- **Refutation of the candidate $ID$-factor-critical threshold**: for `r = 1, n = 11`, the
connected graph `I₁ ∨ (K₉ + K₁)` on `11` vertices satisfies
`ρ_D(G) ≤ 25/2 < 140/11 ≤ ρ_D(paperExtremalIDGraph 1 11)`, is not isomorphic to
`paperExtremalIDGraph 1 11`, and is not $ID$-factor-critical (witnessed by `I = {.inl 0}`). -/
theorem th1_counterexample :
    ∃ (G : SimpleGraph (Fin 1 ⊕ (Fin 9 ⊕ Fin 1))),
      Fintype.card (Fin 1 ⊕ (Fin 9 ⊕ Fin 1)) = 11 ∧ G.Connected ∧
        G.distMatrixSpectralRadius ≤ (paperExtremalIDGraph 1 11).distMatrixSpectralRadius ∧
        ¬ G.IsIDFactorCritical ∧
        IsEmpty (G ≃g paperExtremalIDGraph 1 11) := by
  classical
  let V := Fin 1 ⊕ (Fin 9 ⊕ Fin 1)
  let G : SimpleGraph V :=
    (⊥ : SimpleGraph (Fin 1)).join ((⊤ : SimpleGraph (Fin 9)) ⊕g (⊥ : SimpleGraph (Fin 1)))
  have hcard : Fintype.card V = 11 := by simp [V, Fintype.card_sum, Fintype.card_fin]
  have hbot_conn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩
  have hG_conn : G.Connected := connected_join_of_left hbot_conn
  have hnot_id : ¬ G.IsIDFactorCritical := by
    intro hID
    rw [isIDFactorCritical_iff] at hID
    let I : Set V := {.inl 0}
    have hI : G.IsIndepSet I := Set.pairwise_singleton _ _
    have hpar : Even I.ncard ↔ Even (Nat.card V) := by
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, hcard]
      decide
    obtain ⟨M, hM⟩ := hID I hI hpar
    let v₀ : (Iᶜ : Set V) := ⟨.inr (.inr 0), by simp [I]⟩
    obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.mp hM v₀
    have hadj : G.Adj (.inr (.inr 0)) w.1 := M.adj_sub hw
    rcases hw_eq : w.1 with a | (b | c)
    · have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      exact w.2 (by simp [I, hw_eq])
    · rw [hw_eq] at hadj
      simp [G] at hadj
    · rw [hw_eq] at hadj
      simp [G] at hadj
  let u : V → ℝ := Sum.elim (fun _ ↦ 9) (Sum.elim (fun _ ↦ 10) (fun _ ↦ 16))
  have hu_pos : ∀ x : V, 0 < u x := by
    rintro (a | (b | c)) <;> simp [u]
  have hdist_nat : ∀ x y : V,
      G.dist x y = if x = y then 0 else if G.Adj x y then 1 else 2 := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hadj : G.Adj x y
      · simp [hxy, hadj, dist_eq_one_iff_adj.mpr hadj]
      · simp [hxy, hadj, dist_eq_two_of_universal_left G rfl hxy hadj]
  have hmul : ∀ x : V, (G.distanceMatrix ℝ *ᵥ u) x ≤ ((25 : ℝ) / 2) * u x := fun x ↦ by
    rw [Matrix.mulVec, dotProduct]
    have hdist : ∀ y : V,
        (G.distanceMatrix ℝ x y : ℝ) =
          ((if x = y then 0 else if G.Adj x y then 1 else 2 : ℕ) : ℝ) := fun y ↦ by
      rw [distanceMatrix_apply, hdist_nat x y]
    simp_rw [hdist]
    dsimp only [V]
    simp_rw [Fintype.sum_sum_type]
    rcases x with a | (b | c)
    · have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      have h1 : (∑ x : Fin 1,
          ((if (Sum.inl 0 : V) = .inl x then 0
            else if G.Adj (.inl 0) (.inl x) then 1 else 2 : ℕ) : ℝ) * u (.inl x)) = 0 := by
        simp [u]
      have h2 : (∑ x : Fin 9,
          ((if (Sum.inl 0 : V) = .inr (.inl x) then 0
            else if G.Adj (.inl 0) (.inr (.inl x)) then 1 else 2 : ℕ) : ℝ) *
            u (.inr (.inl x))) = 90 := by
        simp [G, u, join_adj_inl_inr]; norm_num
      have h3 : (∑ x : Fin 1,
          ((if (Sum.inl 0 : V) = .inr (.inr x) then 0
            else if G.Adj (.inl 0) (.inr (.inr x)) then 1 else 2 : ℕ) : ℝ) *
            u (.inr (.inr x))) = 16 := by
        simp [G, u, join_adj_inl_inr]
      rw [h1, h2, h3]
      simp [u]; norm_num
    · have h1 : (∑ x : Fin 1,
          ((if (Sum.inr (.inl b) : V) = .inl x then 0
            else if G.Adj (.inr (.inl b)) (.inl x) then 1 else 2 : ℕ) : ℝ) *
            u (.inl x)) = 9 := by
        simp [G, u, join_adj_inr_inl]
      have h2 : (∑ x : Fin 9,
          ((if (Sum.inr (.inl b) : V) = .inr (.inl x) then 0
            else if G.Adj (.inr (.inl b)) (.inr (.inl x)) then 1 else 2 : ℕ) : ℝ) *
            u (.inr (.inl x))) = 80 := by
        have hx : ∀ x : Fin 9,
            ((if (Sum.inr (.inl b) : V) = .inr (.inl x) then 0
              else if G.Adj (.inr (.inl b)) (.inr (.inl x)) then 1 else 2 : ℕ) : ℝ) *
              u (.inr (.inl x)) = if b = x then 0 else 10 := fun x ↦ by
          by_cases hbx : b = x
          · subst hbx; simp
          · simp [G, u, hbx]
        simp_rw [hx]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
        have hzero : (if b = b then (0 : ℝ) else 10) = 0 :=
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have hrest : ∑ x ∈ Finset.univ.erase b, (if b = x then (0 : ℝ) else 10) = 80 := by
          calc ∑ x ∈ Finset.univ.erase b, (if b = x then (0 : ℝ) else 10)
              = ∑ _x ∈ Finset.univ.erase b, (10 : ℝ) := Finset.sum_congr rfl fun x hx ↦
                  ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hx).1
            _ = 80 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                norm_num
        rw [hzero, zero_add, hrest]
      have h3 : (∑ x : Fin 1,
          ((if (Sum.inr (.inl b) : V) = .inr (.inr x) then 0
            else if G.Adj (.inr (.inl b)) (.inr (.inr x)) then 1 else 2 : ℕ) : ℝ) *
            u (.inr (.inr x))) = 32 := by
        simp [G, u]; norm_num
      rw [h1, h2, h3]
      simp [u]; norm_num
    · have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      have h1 : (∑ x : Fin 1,
          ((if (Sum.inr (.inr 0) : V) = .inl x then 0
            else if G.Adj (.inr (.inr 0)) (.inl x) then 1 else 2 : ℕ) : ℝ) *
            u (.inl x)) = 9 := by
        simp [G, u, join_adj_inr_inl]
      have h2 : (∑ x : Fin 9,
          ((if (Sum.inr (.inr 0) : V) = .inr (.inl x) then 0
            else if G.Adj (.inr (.inr 0)) (.inr (.inl x)) then 1 else 2 : ℕ) : ℝ) *
            u (.inr (.inl x))) = 180 := by
        simp [G, u]; norm_num
      have h3 : (∑ x : Fin 1,
          ((if (Sum.inr (.inr 0) : V) = .inr (.inr x) then 0
            else if G.Adj (.inr (.inr 0)) (.inr (.inr x)) then 1 else 2 : ℕ) : ℝ) *
            u (.inr (.inr x))) = 0 := by
        simp [u]
      rw [h1, h2, h3]
      simp [u]; norm_num
  have hG_ub : G.distMatrixSpectralRadius ≤ (25 : ℝ) / 2 :=
    G.distMatrixSpectralRadius_le_of_mulVec_le hu_pos hmul
  have hlt : G.distMatrixSpectralRadius < (paperExtremalIDGraph 1 11).distMatrixSpectralRadius :=
    lt_of_le_of_lt hG_ub (lt_of_lt_of_le (by norm_num)
      le_distMatrixSpectralRadius_paperExtremal_one_eleven)
  have hiso : IsEmpty (G ≃g paperExtremalIDGraph 1 11) := ⟨fun e ↦
    hlt.ne (Iso.distMatrixSpectralRadius_eq e)⟩
  exact ⟨G, hcard, hG_conn, hlt.le, hnot_id, hiso⟩

/-- **Refutation of the literal $ID$-factor-critical spectral statement on `Fin n`**: there exist
`r ≥ 1`, `n ≥ 7r + 4`, and a connected graph `G : SimpleGraph (Fin n)` with
`G.distMatrixSpectralRadius ≤ (paperExtremalIDGraph r n).distMatrixSpectralRadius` that is
neither $ID$-factor-critical nor isomorphic to `paperExtremalIDGraph r n`. -/
theorem th1_literal_disproof :
    ∃ (r n : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ r ∧ 7 * r + 4 ≤ n ∧ G.Connected ∧
        G.distMatrixSpectralRadius ≤ (paperExtremalIDGraph r n).distMatrixSpectralRadius ∧
        ¬ G.IsIDFactorCritical ∧
        IsEmpty (G ≃g paperExtremalIDGraph r n) := by
  classical
  obtain ⟨G, hcard, hG_conn, hG_rad, hnot_id, hiso⟩ := th1_counterexample
  let e : (Fin 1 ⊕ (Fin 9 ⊕ Fin 1)) ≃ Fin 11 :=
    (Fintype.equivFin (Fin 1 ⊕ (Fin 9 ⊕ Fin 1))).trans (finCongr hcard)
  let G' : SimpleGraph (Fin 11) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by simp [G'] }
  refine ⟨1, 11, G', le_rfl, by decide, iso.connected_iff.mp hG_conn, ?_, ?_, ?_⟩
  · simpa only [Iso.distMatrixSpectralRadius_eq iso] using hG_rad
  · exact fun h ↦ hnot_id ((Iso.isIDFactorCritical_iff iso).mpr h)
  · exact ⟨fun e' ↦ hiso.false (iso.trans e')⟩

private theorem ncard_edgeSet_add_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical
  have hunion : G.edgeSet ∪ Gᶜ.edgeSet = (⊤ : SimpleGraph V).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_union, mem_edgeSet, compl_adj, top_adj]
      refine ⟨fun h ↦ h.elim G.ne_of_adj And.left, fun h ↦ ?_⟩
      by_cases hadj : G.Adj u v
      · exact Or.inl hadj
      · exact Or.inr ⟨h, hadj⟩
  have hdisj : Disjoint G.edgeSet Gᶜ.edgeSet := by
    rw [Set.disjoint_left]
    intro e heG heGc
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, compl_adj] at heG heGc
      exact heGc.2 heG
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
    ← coe_edgeFinset (G := (⊤ : SimpleGraph V)), Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two]

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf h1, hf h2]
      · rw [hf h1, hf h2, Sym2.eq_swap]

private theorem ncard_edgeSet_top_eq_choose_two {W : Type*} [Finite W] :
    (⊤ : SimpleGraph W).edgeSet.ncard = (Nat.card W).choose 2 := by
  let _ : Fintype W := Fintype.ofFinite W
  classical
  rw [← coe_edgeFinset (G := (⊤ : SimpleGraph W)), Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card]

private theorem choose_two_algebra (i s d : ℕ) :
    2 * (i + 2 * s + d) ≤ 2 * i.choose 2 +
      (2 * (s + 2 + d).choose 2 - 2 * (d + 1).choose 2) := by
  have hci : 2 * i.choose 2 = i * (i - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd]
  have hcN : 2 * (s + 2 + d).choose 2 = (s + 2 + d) * (s + 1 + d) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (s + 2 + d)).two_dvd,
      show s + 2 + d - 1 = s + 1 + d by omega]
  have hcD : 2 * (d + 1).choose 2 = (d + 1) * d := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 1)).two_dvd,
      Nat.add_sub_cancel]
  have hle : (d + 1) * d ≤ (s + 2 + d) * (s + 1 + d) := Nat.mul_le_mul (by omega) (by omega)
  rw [hci, hcN, hcD]
  suffices h : 2 * (i + 2 * s + d) + (d + 1) * d ≤ i * (i - 1) + (s + 2 + d) * (s + 1 + d) by
    omega
  rcases i with _ | _ | i <;> rcases s with _ | s <;> simp <;> nlinarith

/-- **Edge-count sufficiency for $ID$-factor-criticality**: any finite simple graph `G` on
`n ≥ 3` vertices with at least `(n - 1).choose 2 + 2` edges is $ID$-factor-critical. -/
theorem idFactorCritical_of_card_edgeFinset_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hedge : (Fintype.card V - 1).choose 2 + 2 ≤ G.edgeFinset.card) :
    G.IsIDFactorCritical := by
  classical
  by_contra hnot
  rw [idFactorCritical_iff_forall_indepSet_oddComponents_le] at hnot
  push Not at hnot
  obtain ⟨I, S, hI, hpar, hSc, hviol⟩ := hnot
  have hdisj : Disjoint I S := Set.subset_compl_iff_disjoint_left.mp hSc
  let Hsub := (⊤ : G.Subgraph).deleteVerts (I ∪ S)
  let H := Hsub.coe
  let n := Fintype.card V
  let i := I.ncard
  let s := S.ncard
  let N := Nat.card Hsub.verts
  let p := H.oddComponents.ncard
  have hverts_eq : Hsub.verts = (I ∪ S)ᶜ := by
    change ((⊤ : G.Subgraph).deleteVerts (I ∪ S)).verts = (I ∪ S)ᶜ
    rw [Subgraph.deleteVerts_verts]
    ext x
    simp
  have hsum_n : i + s + N = n := by
    have h1 : (I ∪ S).ncard + ((I ∪ S)ᶜ).ncard = n := by
      simpa [n, Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl (I ∪ S)
    have h2 : (I ∪ S).ncard = i + s := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have h3 : N = ((I ∪ S)ᶜ).ncard := by
      change Nat.card Hsub.verts = _
      rw [hverts_eq, Nat.card_coe_set_eq]
    omega
  have hp_odd : Odd p ↔ Odd s := by
    have h1 : Odd p ↔ Odd N := H.odd_ncard_oddComponents
    have hcard_n : Nat.card V = n := Nat.card_eq_fintype_card
    have hmod_i : i % 2 = n % 2 := by
      rw [← hcard_n]
      rcases Nat.even_or_odd i with he | ho
      · have hv := hpar.mp he
        rw [Nat.even_iff.mp he, Nat.even_iff.mp hv]
      · have hv : Odd (Nat.card V) := Nat.not_even_iff_odd.mp fun hev ↦
          (Nat.not_even_iff_odd.mpr ho) (hpar.mpr hev)
        rw [Nat.odd_iff.mp ho, Nat.odd_iff.mp hv]
    rw [h1, Nat.odd_iff, Nat.odd_iff]
    omega
  have hp_ge : s + 2 ≤ p := by
    have hsp : s < p := hviol
    have hmod : p % 2 = s % 2 := by
      rcases Nat.even_or_odd s with hs | hs
      · have hp' := Nat.not_odd_iff_even.mp (mt hp_odd.mp (Nat.not_odd_iff_even.mpr hs))
        rw [Nat.even_iff.mp hs, Nat.even_iff.mp hp']
      · rw [Nat.odd_iff.mp hs, Nat.odd_iff.mp (hp_odd.mpr hs)]
    omega
  let q := Fintype.card Hsub.coe.ConnectedComponent
  have hp_le_q : p ≤ q := by
    have hle : H.oddComponents.ncard ≤ (Set.univ : Set H.ConnectedComponent).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    simpa [p, q, Set.ncard_univ, Nat.card_eq_fintype_card] using hle
  have hq_ge : s + 2 ≤ q := hp_ge.trans hp_le_q
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  let eComp : Fin q ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm
  let ns : Fin q → ℕ := fun k ↦ (eComp k).supp.ncard
  have hns_pos : ∀ k : Fin q, 1 ≤ ns k := fun k ↦
    Set.ncard_pos (Set.toFinite _) |>.mpr (ConnectedComponent.nonempty_supp _)
  have hns_sum : ∑ k : Fin q, ns k = N := by
    have hbij : ∑ k : Fin q, ns k = ∑ c : H.ConnectedComponent, c.supp.ncard :=
      Fintype.sum_equiv eComp ns (fun c ↦ c.supp.ncard) fun _ ↦ rfl
    have hdisj_c : Pairwise fun c₁ c₂ : H.ConnectedComponent ↦ Disjoint c₁.supp c₂.supp :=
      H.pairwise_disjoint_supp_connectedComponent
    have huniv : Finset.univ.biUnion (fun c : H.ConnectedComponent ↦ c.supp.toFinset) =
        Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Set.mem_toFinset, true_and, iff_true]
      exact ⟨H.connectedComponentMk x, rfl⟩
    have hcard_eq : (Finset.univ : Finset Hsub.verts).card =
        ∑ c : H.ConnectedComponent, c.supp.toFinset.card := by
      rw [← huniv, Finset.card_biUnion]
      intro c₁ _ c₂ _ hne
      exact Set.disjoint_toFinset.mpr (hdisj_c hne)
    simp only [Finset.card_univ, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq] at hcard_eq
    change N = ∑ c : H.ConnectedComponent, c.supp.ncard at hcard_eq
    rw [hbij, ← hcard_eq]
  have hN_ge : q ≤ N := by
    calc q = ∑ _k : Fin q, 1 := by simp
      _ ≤ ∑ k : Fin q, ns k := Finset.sum_le_sum fun k _ ↦ hns_pos k
      _ = N := hns_sum
  have hH_edges_ub : H.edgeSet.ncard ≤ (N - (s + 1)).choose 2 := by
    have hsub_union : H.edgeSet ⊆ ⋃ c : H.ConnectedComponent,
        Sym2.map Subtype.val '' (⊤ : SimpleGraph c.supp).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        refine Set.mem_iUnion.mpr ⟨H.connectedComponentMk x, ?_⟩
        have hxy : x ≠ y := H.ne_of_adj he
        have hx : x ∈ (H.connectedComponentMk x).supp := rfl
        have hy : y ∈ (H.connectedComponentMk x).supp :=
          (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr he.reachable.symm)
        refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
        simpa [Subtype.ext_iff] using hxy
    have hnc_le1 : H.edgeSet.ncard ≤ ∑ c : H.ConnectedComponent,
        (Sym2.map Subtype.val '' (⊤ : SimpleGraph c.supp).edgeSet).ncard :=
      (Set.ncard_le_ncard hsub_union (Set.toFinite _)).trans
        (Set.ncard_iUnion_le_of_fintype _)
    have hnc_eq : ∀ c : H.ConnectedComponent,
        (Sym2.map Subtype.val '' (⊤ : SimpleGraph c.supp).edgeSet).ncard =
          c.supp.ncard.choose 2 :=
      fun c ↦ by
        rw [Set.ncard_image_of_injective _ (sym2_map_injective Subtype.val_injective),
          ncard_edgeSet_top_eq_choose_two, Nat.card_coe_set_eq]
    simp_rw [hnc_eq] at hnc_le1
    have hbij : ∑ c : H.ConnectedComponent, c.supp.ncard.choose 2 =
        ∑ k : Fin q, (ns k).choose 2 :=
      (Fintype.sum_equiv eComp (fun k ↦ (ns k).choose 2) (fun c ↦ c.supp.ncard.choose 2)
        fun _ ↦ rfl).symm
    rw [hbij] at hnc_le1
    have hLZ' : ∑ k : Fin q, (ns k).choose 2 ≤ (N - (q - 1)).choose 2 := by
      simpa using SimpleGraph.sum_choose_two_le_choose_sub_add (t := q) (p := 1) (m := N)
        hns_pos hns_sum
    have hmono : (N - (q - 1)).choose 2 ≤ (N - (s + 1)).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    exact hnc_le1.trans (hLZ'.trans hmono)
  have hHc_lb : N.choose 2 - (N - (s + 1)).choose 2 ≤ Hᶜ.edgeSet.ncard := by
    have hsum_H := ncard_edgeSet_add_compl H
    rw [← Nat.card_eq_fintype_card] at hsum_H
    change H.edgeSet.ncard + Hᶜ.edgeSet.ncard = N.choose 2 at hsum_H
    omega
  let E₁ : Set (Sym2 V) := Sym2.map Subtype.val '' (⊤ : SimpleGraph I).edgeSet
  let E₂ : Set (Sym2 V) := Sym2.map (fun x : Hsub.verts ↦ x.1) '' Hᶜ.edgeSet
  have hE₁_sub : E₁ ⊆ Gᶜ.edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, top_adj, ne_eq, Subtype.ext_iff] at he
      simp only [Sym2.map_mk, mem_edgeSet, compl_adj]
      exact ⟨he, fun hadj ↦ hI u.2 v.2 he hadj⟩
  have hE₂_sub : E₂ ⊆ Gᶜ.edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, compl_adj, ne_eq, Subtype.ext_iff] at he
      simp only [Sym2.map_mk, mem_edgeSet, compl_adj]
      refine ⟨he.1, fun hadj ↦ he.2 ?_⟩
      change Hsub.Adj x y
      rw [Subgraph.deleteVerts_adj]
      have hx : x.1 ∈ (I ∪ S)ᶜ := by rw [← hverts_eq]; exact x.2
      have hy : y.1 ∈ (I ∪ S)ᶜ := by rw [← hverts_eq]; exact y.2
      exact ⟨Set.mem_univ _, hx, Set.mem_univ _, hy, hadj⟩
  have hE₁_disj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hx2_not : x₂.1 ∉ I := by
          have hx : x₂.1 ∈ (I ∪ S)ᶜ := by rw [← hverts_eq]; exact x₂.2
          exact fun h ↦ hx (Or.inl h)
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx2_not (by rw [h1]; exact u₁.2)
        · exact hx2_not (by rw [h1]; exact v₁.2)
  have hE₁_card : E₁.ncard = i.choose 2 := by
    rw [Set.ncard_image_of_injective _ (sym2_map_injective Subtype.val_injective),
      ncard_edgeSet_top_eq_choose_two, Nat.card_coe_set_eq]
  have hE₂_card : E₂.ncard = Hᶜ.edgeSet.ncard :=
    Set.ncard_image_of_injective _ (sym2_map_injective Subtype.val_injective)
  have hGc_lb : i.choose 2 + (N.choose 2 - (N - (s + 1)).choose 2) ≤ Gᶜ.edgeSet.ncard := by
    calc i.choose 2 + (N.choose 2 - (N - (s + 1)).choose 2)
        ≤ E₁.ncard + E₂.ncard := Nat.add_le_add hE₁_card.symm.le (hE₂_card ▸ hHc_lb)
      _ = (E₁ ∪ E₂).ncard := (Set.ncard_union_eq hE₁_disj (Set.toFinite _) (Set.toFinite _)).symm
      _ ≤ Gᶜ.edgeSet.ncard :=
        Set.ncard_le_ncard (Set.union_subset hE₁_sub hE₂_sub) (Set.toFinite _)
  let d := N - (s + 2)
  have hN_eq : N = s + 2 + d := by omega
  have hN_sub : N - (s + 1) = d + 1 := by omega
  have hn_eq : n = i + 2 * s + d + 2 := by omega
  have h_alg : n - 2 ≤ i.choose 2 + (N.choose 2 - (N - (s + 1)).choose 2) := by
    have hmul := choose_two_algebra i s d
    have hsub_le : (d + 1).choose 2 ≤ (s + 2 + d).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    rw [hN_sub, hN_eq]
    omega
  have hGc_n2 : n - 2 ≤ Gᶜ.edgeSet.ncard := h_alg.trans hGc_lb
  have hG_nc : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← coe_edgeFinset (G := G), Set.ncard_coe_finset]
  have hsum_G := ncard_edgeSet_add_compl G
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hchoose_id : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    rw [hm, Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right]
    simp [add_comm]
  change G.edgeSet.ncard + Gᶜ.edgeSet.ncard = n.choose 2 at hsum_G
  change (n - 1).choose 2 + 2 ≤ G.edgeFinset.card at hedge
  omega

/-- **Repaired sharp distance spectral radius sufficiency for $ID$-factor-criticality**: any
connected graph `G` of order `n ≥ 3` satisfying `ρ_D(G) < n + 1 - 4 / n` is
$ID$-factor-critical. -/
theorem idFactorCritical_of_distMatrixSpectralRadius_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hρ : G.distMatrixSpectralRadius <
      (Fintype.card V : ℝ) + 1 - 4 / (Fintype.card V : ℝ)) :
    G.IsIDFactorCritical := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have : Nonempty V := hG.nonempty
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_lt : 2 * (G.distanceWienerIndex : ℝ) < (n : ℝ) * ((n : ℝ) + 1) - 4 := by
    have h1 : 2 * (G.distanceWienerIndex : ℝ) / (n : ℝ) < (n : ℝ) + 1 - 4 / (n : ℝ) :=
      lt_of_le_of_lt G.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius hρ
    have h2 : (2 * (G.distanceWienerIndex : ℝ) / (n : ℝ)) * (n : ℝ) <
        ((n : ℝ) + 1 - 4 / (n : ℝ)) * (n : ℝ) := mul_lt_mul_of_pos_right h1 hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne', sub_mul, div_mul_cancel₀ _ hn_pos.ne'] at h2
    linarith
  have hW_nat : 2 * G.distanceWienerIndex + 4 < n * (n + 1) := by
    have h2 : (2 * G.distanceWienerIndex + 4 : ℝ) < (n * (n + 1) : ℝ) := by linarith
    exact_mod_cast h2
  have hWiener_lb := hG.card_mul_sub_one_sub_card_edgeFinset_le_distanceWienerIndex
  change n * (n - 1) - G.edgeFinset.card ≤ G.distanceWienerIndex at hWiener_lb
  have hsum_nat : 2 * (n * (n - 1)) ≤ 2 * G.distanceWienerIndex + 2 * G.edgeFinset.card := by
    omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsub_eq : n - 1 = m + 2 := by omega
  have hedge : (n - 1).choose 2 + 2 ≤ G.edgeFinset.card := by
    have hch : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 2)).two_dvd,
        show m + 2 - 1 = m + 1 by omega]
    rw [hm, show m + 3 + 1 = m + 4 by omega] at hW_nat
    rw [hsub_eq, hm] at hsum_nat
    have h1 : 2 * ((m + 3) * (m + 2)) + 4 < (m + 3) * (m + 4) + 2 * G.edgeFinset.card := by
      omega
    have h2 : (m + 2) * (m + 1) + 2 < 2 * G.edgeFinset.card := by nlinarith
    rw [← hch] at h2
    rw [hsub_eq]
    omega
  exact idFactorCritical_of_card_edgeFinset_ge G hn hedge

/-- **Sharpness of the repaired bound on `cycleGraph 4`**: `C₄` is connected with
`ρ_D(C₄) = 4 = 4 + 1 - 4 / 4`, and is not $ID$-factor-critical (witnessed by `I = {0, 2}`). -/
theorem idFactorCritical_of_distMatrixSpectralRadius_lt_sharpness :
    (cycleGraph 4).Connected ∧
      (cycleGraph 4).distMatrixSpectralRadius =
        (Fintype.card (Fin 4) : ℝ) + 1 - 4 / (Fintype.card (Fin 4) : ℝ) ∧
      ¬ (cycleGraph 4).IsIDFactorCritical := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hdist : ∀ u v : Fin 4,
      (cycleGraph 4).dist u v = if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 :=
    fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : (cycleGraph 4).Adj u v
        · simp [huv, hadj, dist_eq_one_iff_adj.mpr hadj]
        · simp only [huv, ↓reduceIte, hadj]
          have hmid : (cycleGraph 4).Adj u (u + 1) ∧ (cycleGraph 4).Adj (u + 1) v := by
            revert huv hadj
            revert u v
            decide
          have hgt : 1 < (cycleGraph 4).dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv hadj
          have hle : (cycleGraph 4).dist u v ≤ 2 := by
            let w : (cycleGraph 4).Walk u v :=
              Walk.cons hmid.1 (Walk.cons hmid.2 Walk.nil)
            simpa [w] using dist_le w
          omega
  have htr : ∀ u : Fin 4, (cycleGraph 4).transmission u = 4 := fun u ↦ by
    rw [transmission_def]
    simp_rw [hdist]
    fin_cases u <;> decide
  have heig : (cycleGraph 4).distanceMatrix ℝ *ᵥ (1 : Fin 4 → ℝ) = (4 : ℝ) • (1 : Fin 4 → ℝ) := by
    ext u
    simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.one_apply, mul_one,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ v : Fin 4, ((cycleGraph 4).dist u v : ℝ) =
        (((cycleGraph 4).transmission u : ℕ) : ℝ) := by
      rw [transmission_def, Nat.cast_sum]
    rw [hsum, htr u]
    norm_num
  have hρ : (cycleGraph 4).distMatrixSpectralRadius =
      (Fintype.card (Fin 4) : ℝ) + 1 - 4 / (Fintype.card (Fin 4) : ℝ) := by
    have hrad : (cycleGraph 4).distMatrixSpectralRadius = 4 := by
      rw [distMatrixSpectralRadius_def]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (cycleGraph 4).distanceMatrix_nonneg
        (fun _ ↦ zero_lt_one) heig
    rw [hrad, Fintype.card_fin]
    norm_num
  have hnot : ¬ (cycleGraph 4).IsIDFactorCritical := by
    intro hID
    rw [isIDFactorCritical_iff] at hID
    let I : Set (Fin 4) := {0, 2}
    have hI : (cycleGraph 4).IsIndepSet I := by
      intro x hx y hy hxy hadj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
      · exact hxy rfl
    have hpar : Even I.ncard ↔ Even (Nat.card (Fin 4)) := by
      rw [Set.ncard_pair (by decide), Nat.card_eq_fintype_card, Fintype.card_fin]
      decide
    obtain ⟨M, hM⟩ := hID I hI hpar
    let v₀ : (Iᶜ : Set (Fin 4)) := ⟨1, by simp [I]⟩
    obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.mp hM v₀
    have hadj : (cycleGraph 4).Adj 1 w.1 := M.adj_sub hw
    obtain ⟨wv, hw_mem⟩ := w
    dsimp only at hadj
    have hw_ne0 : wv ≠ 0 := fun h ↦ hw_mem (by simp [I, h])
    have hw_ne2 : wv ≠ 2 := fun h ↦ hw_mem (by simp [I, h])
    fin_cases wv
    · exact hw_ne0 rfl
    · exact (cycleGraph 4).loopless.irrefl 1 hadj
    · exact hw_ne2 rfl
    · exact absurd hadj (by decide)
  exact ⟨hconn, hρ, hnot⟩

/-- **Non-vacuity of the $ID$-factor-critical spectral hypotheses**: `K₁₁ - e` (`r = 1, n = 11`)
is non-complete, connected, satisfies `1 ≤ r`, `7 * r + 4 ≤ n`,
`ρ_D(G) ≤ ρ_D(paperExtremalIDGraph 1 11)`, and is $ID$-factor-critical. -/
theorem th1_hypotheses_nonvacuous :
    ∃ (r n : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ r ∧ 7 * r + 4 ≤ n ∧ G.Connected ∧ G ≠ ⊤ ∧
        G.distMatrixSpectralRadius ≤ (paperExtremalIDGraph r n).distMatrixSpectralRadius ∧
        G.IsIDFactorCritical := by
  classical
  let G : SimpleGraph (Fin 11) :=
    (⊤ : SimpleGraph (Fin 11)).deleteEdges {s((0 : Fin 11), (1 : Fin 11))}
  have hadj_iff : ∀ u v : Fin 11, G.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 1) := fun u v ↦ by
    simp [G, deleteEdges_adj]
  have hne : G ≠ ⊤ := fun h ↦ ((hadj_iff 0 1).mp (by rw [h]; decide)).2 rfl
  have hreach : ∀ x : Fin 11, G.Reachable x 2 := fun x ↦ by
    by_cases hx2 : x = 2
    · subst hx2; exact Reachable.refl 2
    · refine Adj.reachable ((hadj_iff x 2).mpr ⟨hx2, fun heq ↦ ?_⟩)
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have hconn : G.Connected := Connected.mk fun x y ↦ (hreach x).trans (hreach y).symm
  have hmax : G.maxTransmission ≤ 11 := by
    rw [maxTransmission_def]
    refine Finset.sup_le fun u _ ↦ ?_
    have hd : ∀ v : Fin 11, G.dist u v ≤
        if u = v then 0 else if s(u, v) = s((0 : Fin 11), (1 : Fin 11)) then 2 else 1 := fun v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · by_cases h01 : s(u, v) = s((0 : Fin 11), (1 : Fin 11))
        · simp only [huv, ↓reduceIte, h01]
          have hu2 : u ≠ 2 := fun h ↦ by
            rcases Sym2.eq_iff.mp h01 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              exact absurd (h.symm.trans h1) (by decide)
          have hv2 : v ≠ 2 := fun h ↦ by
            rcases Sym2.eq_iff.mp h01 with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              exact absurd (h.symm.trans h2) (by decide)
          have hu2_adj : G.Adj u 2 := (hadj_iff u 2).mpr ⟨hu2, fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)⟩
          have hv2_adj : G.Adj 2 v := (hadj_iff 2 v).mpr ⟨hv2.symm, fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)⟩
          exact dist_le (Walk.cons hu2_adj (Walk.cons hv2_adj Walk.nil))
        · simp [huv, h01, dist_eq_one_iff_adj.mpr ((hadj_iff u v).mpr ⟨huv, h01⟩)]
    have hsum : G.transmission u ≤ ∑ v : Fin 11,
        (if u = v then 0 else if s(u, v) = s((0 : Fin 11), (1 : Fin 11)) then 2 else 1) := by
      rw [transmission_def]
      exact Finset.sum_le_sum fun v _ ↦ hd v
    exact hsum.trans (by fin_cases u <;> decide)
  have hρ_le : G.distMatrixSpectralRadius ≤ 11 :=
    G.distMatrixSpectralRadius_le_maxTransmission.trans (by exact_mod_cast hmax)
  have hID : G.IsIDFactorCritical := idFactorCritical_of_distMatrixSpectralRadius_lt hconn
    (by decide) (by rw [Fintype.card_fin]; norm_num at hρ_le ⊢; linarith)
  have hlb := le_distMatrixSpectralRadius_paperExtremal_one_eleven
  exact ⟨1, 11, G, le_rfl, by decide, hconn, hne, by linarith, hID⟩

end IDFactorCriticalThreshold

end Papers.arxiv_2310_19259
