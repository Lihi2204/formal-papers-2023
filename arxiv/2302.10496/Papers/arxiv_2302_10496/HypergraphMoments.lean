module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Best
public import PaperLib.LinearAlgebra.NonnegativeTensor.TraceFormula
public import Papers.arxiv_2302_10496.PowerDefs
public import Papers.arxiv_2302_10496.WalkDefs

/-!
# Hypergraph Spectral Moments, BEST Reduction, and Subgraph Decomposition

This module formalizes Sections 2.1–2.2 of `arXiv:2302.10496` on canonical `Hypergraph`,
`Hypermatrix`, and `DirectedMultigraph` carriers:

1. **Trace formula and BEST theorem**: `shao_qi_hu_trace_formula_paper` (Lemma 2.1),
   `best_theorem_paper` (Lemma 2.2), the bridge `multiArcClosedWalkCount_eq_multiArcWalkCount`,
   and balance/positivity of multi-arc Eulerian walks.
2. **Hypergraph spectral moment coefficients**: `IsCoveringRootedFamily`, `coveringRootedFamilies`,
   `hypergraphMomentCoeff` ($c_d(\widehat{H})$, eq. (2.2)), `eulerianArcMults`
   ($\mathfrak{D}_d(\widehat{H})$), `rootedFamiliesWithArcMult`, Lemma 2.3
   (`hypergraphMomentCoeff_eq_sum_eulerianArcMults`), and isomorphism invariance
   (`hypergraphMomentCoeff_congr`).
3. **Power hypergraph subgraph decomposition**: eq. (2.3)
   (`powerSpectralMoment_eq_sum_connectedEdgeSubgraph`).

All results in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including statements invoking `Hypermatrix.spectralMoment` via
`Hypermatrix.exists_hypermatrixDetPoly` and `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum`
(both proved in `PaperLib.LinearAlgebra.NonnegativeTensor` under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2302_10496

open scoped Finset

/-! ### 1. Shao–Qi–Hu Trace Formula (Lemma 2.1) and BEST Theorem (Lemma 2.2) -/

/-- Lemma 2.1 (Shao–Qi–Hu trace formula on `Fin n`): for `1 ≤ n`, `2 ≤ k`, `1 ≤ d`, the `d`-th
spectral moment of an order-`k` tensor `A` equals `(k - 1)^(n - 1) * orderedShaoQiHuSum A d`. -/
theorem shao_qi_hu_trace_formula_paper {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (A : Hypermatrix k (Fin n) ℂ) {d : ℕ} (hd : 1 ≤ d) :
    A.spectralMoment d = ((k - 1 : ℂ) ^ (n - 1)) * Hypermatrix.orderedShaoQiHuSum A d :=
  Hypermatrix.shao_qi_hu_trace_formula hn hk A hd

/-- Basis-free form of Lemma 2.1 for any finite nonempty vertex type `W`. -/
theorem spectralMoment_eq_shaoQiHuTraceSum_paper {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {k : ℕ} (hk : 2 ≤ k) (A : Hypermatrix k W ℂ) {d : ℕ} (hd : 1 ≤ d) :
    A.spectralMoment d =
      ((k - 1 : ℂ) ^ (Fintype.card W - 1)) * A.shaoQiHuTraceSum d :=
  Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum hk A hd

/-- Lemma 2.2 (BEST theorem for Eulerian multi-digraphs over any characteristic-zero field `K`). -/
theorem best_theorem_paper {W E K : Type*} [Field K] [CharZero K]
    [Fintype W] [Fintype E] [DecidableEq W] [Nonempty W]
    {D : DirectedMultigraph W E} (hbal : D.IsBalanced) (hpos : ∀ v : W, 0 < D.outdeg v) :
    (Fintype.card D.MultiEulerianWalk : K) =
      (Fintype.card E : K) / (D.arcMultFactorialProd : K) *
        (D.spanningTreeCount : K) * ∏ v : W, ((D.outdeg v - 1).factorial : K) :=
  hbal.card_multiEulerianWalk_cast_eq hpos

/-- Equivalence between `Hypermatrix.multiArcClosedWalkCount` and
`DirectedMultigraph.multiArcWalkCount`. -/
theorem multiArcClosedWalkCount_eq_multiArcWalkCount {W : Type*} [Fintype W] [DecidableEq W]
    (m : W → W → ℕ) :
    Hypermatrix.multiArcClosedWalkCount m = DirectedMultigraph.multiArcWalkCount m := by
  by_cases h0 : (∑ u : W, ∑ v : W, m u v) = 0
  · rw [Hypermatrix.multiArcClosedWalkCount_of_sum_eq_zero h0,
      DirectedMultigraph.multiArcWalkCount_eq_zero_of_sum_eq_zero h0]
  · have hpos : 1 ≤ ∑ u : W, ∑ v : W, m u v := Nat.pos_of_ne_zero h0
    rw [Hypermatrix.multiArcClosedWalkCount_def,
      DirectedMultigraph.multiArcWalkCount_eq_card_of_pos hpos]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]

/-- A multi-arc matrix `m` with `0 < Hypermatrix.multiArcClosedWalkCount m` has at least one arc
and defines a degree-balanced directed multigraph `DirectedMultigraph.ofArcMult m`. -/
theorem isBalanced_and_sum_pos_of_multiArcClosedWalkCount_pos {W : Type*} [Fintype W]
    [DecidableEq W] {m : W → W → ℕ} (hpos : 0 < Hypermatrix.multiArcClosedWalkCount m) :
    (DirectedMultigraph.ofArcMult m).IsBalanced ∧ 1 ≤ ∑ u : W, ∑ v : W, m u v := by
  have hne : (∑ u : W, ∑ v : W, m u v) ≠ 0 := fun h0 ↦ by
    rw [Hypermatrix.multiArcClosedWalkCount_of_sum_eq_zero h0] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hL : 1 ≤ ∑ u : W, ∑ v : W, m u v := Nat.pos_of_ne_zero hne
  set L := ∑ u : W, ∑ v : W, m u v
  rw [Hypermatrix.multiArcClosedWalkCount_def] at hpos
  dsimp only at hpos
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hpos
  obtain ⟨⟨w, hclose, hcnt⟩⟩ := Fintype.card_pos_iff.mp hpos
  refine ⟨(DirectedMultigraph.isBalanced_ofArcMult_iff m).mpr fun v ↦ ?_, hL⟩
  have hin : ∑ u : W, m u v = #(Finset.univ.filter fun t : Fin L ↦ w t.succ = v) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset W))
      (f := fun t : Fin L ↦ w t.castSucc) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hcnt u v]
    congr 1; ext t; simp [and_comm]
  have hout : ∑ u : W, m v u = #(Finset.univ.filter fun t : Fin L ↦ w t.castSucc = v) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset W))
      (f := fun t : Fin L ↦ w t.succ) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hcnt v u]
    congr 1; ext t; simp
  rw [hin, hout, Finset.card_filter, Finset.card_filter]
  have h1 : (∑ i : Fin (L + 1), if w i = v then (1 : ℕ) else 0) =
      (if w 0 = v then 1 else 0) + ∑ t : Fin L, if w t.succ = v then 1 else 0 :=
    Fin.sum_univ_succ _
  have h2 : (∑ i : Fin (L + 1), if w i = v then (1 : ℕ) else 0) =
      (∑ t : Fin L, if w t.castSucc = v then 1 else 0) +
        (if w (Fin.last L) = v then 1 else 0) :=
    Fin.sum_univ_castSucc _
  rw [hclose] at h1
  have h12 := h1.symm.trans h2
  rw [add_comm] at h12
  exact Nat.add_right_cancel h12

/-- Row sums of `Hypermatrix.rootedTupleArcMult L` equal `(L.1 u).length * (k - 1)`. -/
theorem sum_rootedTupleArcMult_right {W : Type*} [Fintype W] {k d : ℕ}
    (L : Hypermatrix.RootedTupleFamily W k d) (u : W) :
    ∑ v : W, Hypermatrix.rootedTupleArcMult L u v = (L.1 u).length * (k - 1) := by
  classical
  have h1 : ∀ l : List (Fin (k - 1) → W),
      ∑ v : W, (l.map fun α ↦ #{t : Fin (k - 1) | α t = v}).sum = l.length * (k - 1) := by
    intro l
    induction l with
    | nil => simp
    | cons α rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_add_distrib, ih]
      have hα : ∑ v : W, #{t : Fin (k - 1) | α t = v} = k - 1 := by
        have hfib := (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (k - 1))))
          (t := (Finset.univ : Finset W)) (f := α) fun _ _ ↦ Finset.mem_univ _).symm
        simpa using hfib
      rw [hα]
      ring
  have hdef : ∀ v : W, Hypermatrix.rootedTupleArcMult L u v =
      ((L.1 u).map fun α ↦ #{t : Fin (k - 1) | α t = v}).sum := fun v ↦ by
    rw [Hypermatrix.rootedTupleArcMult_def]
  simp_rw [hdef]
  exact h1 (L.1 u)

/-- Total arc count of any `L : RootedTupleFamily W k d` is `d * (k - 1)`. -/
theorem sum_sum_rootedTupleArcMult {W : Type*} [Fintype W] {k d : ℕ}
    (L : Hypermatrix.RootedTupleFamily W k d) :
    ∑ u : W, ∑ v : W, Hypermatrix.rootedTupleArcMult L u v = d * (k - 1) := by
  simp_rw [sum_rootedTupleArcMult_right, ← Finset.sum_mul, L.2]

/-! ### 2. Hypergraph Spectral Moment Coefficients and Lemma 2.3 -/

/-- A rooted `d`-tuple family `L` covers a hypergraph `H` if every tuple in `L` spans an edge of
`H` and every edge of `H` is spanned by at least one tuple in `L`. -/
def IsCoveringRootedFamily {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ)
    (L : Hypermatrix.RootedTupleFamily W k d) : Prop :=
  (∀ r : W, ∀ tail ∈ L.1 r, Set.range (Hypermatrix.rootedIdx r tail) ∈ H.edgeSet) ∧
    ∀ e ∈ H.edgeSet, ∃ (r : W) (tail : Fin (k - 1) → W),
      tail ∈ L.1 r ∧ Set.range (Hypermatrix.rootedIdx r tail) = e

/-- Unapplied definition of `IsCoveringRootedFamily`. -/
theorem isCoveringRootedFamily_def {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ) :
    IsCoveringRootedFamily H k d = fun L ↦
      (∀ r : W, ∀ tail ∈ L.1 r, Set.range (Hypermatrix.rootedIdx r tail) ∈ H.edgeSet) ∧
        ∀ e ∈ H.edgeSet, ∃ (r : W) (tail : Fin (k - 1) → W),
          tail ∈ L.1 r ∧ Set.range (Hypermatrix.rootedIdx r tail) = e := by
  rfl

/-- Characterization of `IsCoveringRootedFamily`. -/
theorem isCoveringRootedFamily_iff {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ)
    (L : Hypermatrix.RootedTupleFamily W k d) :
    IsCoveringRootedFamily H k d L ↔
      (∀ r : W, ∀ tail ∈ L.1 r, Set.range (Hypermatrix.rootedIdx r tail) ∈ H.edgeSet) ∧
        ∀ e ∈ H.edgeSet, ∃ (r : W) (tail : Fin (k - 1) → W),
          tail ∈ L.1 r ∧ Set.range (Hypermatrix.rootedIdx r tail) = e := by
  rfl

/-- Finite set `ℱ_d(H)` of rooted `d`-tuple families covering `H`. -/
noncomputable def coveringRootedFamilies {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ) :
    Finset (Hypermatrix.RootedTupleFamily W k d) := by
  classical
  exact Finset.univ.filter (IsCoveringRootedFamily H k d)

/-- Unapplied definition of `coveringRootedFamilies`. -/
theorem coveringRootedFamilies_def {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ) :
    coveringRootedFamilies H k d = by
      classical exact Finset.univ.filter (IsCoveringRootedFamily H k d) := by
  rfl

/-- Membership in `coveringRootedFamilies`. -/
@[simp]
theorem mem_coveringRootedFamilies_iff {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ)
    (L : Hypermatrix.RootedTupleFamily W k d) :
    L ∈ coveringRootedFamilies H k d ↔ IsCoveringRootedFamily H k d L := by
  classical
  simp [coveringRootedFamilies_def]

/-- The `d`-th order spectral moment coefficient `c_d(H)` (eq. (2.2)). -/
noncomputable def hypergraphMomentCoeff {W : Type*} [Finite W] (H : Hypergraph W)
    (k d : ℕ) : ℝ :=
  let _ : Fintype W := Fintype.ofFinite W
  (((k - 1).factorial : ℝ) ^ d)⁻¹ *
    ∑ L ∈ coveringRootedFamilies H k d,
      ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
        (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
        (Hypermatrix.rootedTupleWalkCount L : ℝ)

/-- Formula for `hypergraphMomentCoeff` using any `[Fintype W]` instance. -/
theorem hypergraphMomentCoeff_def {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ) :
    hypergraphMomentCoeff H k d =
      (((k - 1).factorial : ℝ) ^ d)⁻¹ *
        ∑ L ∈ coveringRootedFamilies H k d,
          ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
            (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
            (Hypermatrix.rootedTupleWalkCount L : ℝ) := by
  dsimp only [hypergraphMomentCoeff]
  congr 1
  have hinst : Fintype.ofFinite W = ‹Fintype W› := Subsingleton.elim _ _
  revert hinst
  generalize Fintype.ofFinite W = inst'
  rintro rfl
  rfl

/-- Labeled Eulerian arc-multiplicity matrices `𝔇_d(H)` arising from covering rooted families of
`H` with at least one Eulerian closed walk. -/
noncomputable def eulerianArcMults {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ) :
    Finset (W → W → ℕ) := by
  classical
  exact ((coveringRootedFamilies H k d).filter
    fun L ↦ 0 < Hypermatrix.rootedTupleWalkCount L).image Hypermatrix.rootedTupleArcMult

/-- Unapplied definition of `eulerianArcMults`. -/
theorem eulerianArcMults_def {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ) :
    eulerianArcMults H k d = by
      classical
      exact ((coveringRootedFamilies H k d).filter
        fun L ↦ 0 < Hypermatrix.rootedTupleWalkCount L).image Hypermatrix.rootedTupleArcMult := by
  rfl

/-- Membership characterization for `eulerianArcMults`. -/
theorem mem_eulerianArcMults_iff {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ)
    (m : W → W → ℕ) :
    m ∈ eulerianArcMults H k d ↔
      ∃ L : Hypermatrix.RootedTupleFamily W k d,
        IsCoveringRootedFamily H k d L ∧ 0 < Hypermatrix.rootedTupleWalkCount L ∧
          Hypermatrix.rootedTupleArcMult L = m := by
  classical
  rw [eulerianArcMults_def, Finset.mem_image]
  constructor
  · rintro ⟨L, hL, rfl⟩
    rcases Finset.mem_filter.mp hL with ⟨hcov, hwalk⟩
    exact ⟨L, (mem_coveringRootedFamilies_iff H k d L).mp hcov, hwalk, rfl⟩
  · rintro ⟨L, hcov, hwalk, rfl⟩
    exact ⟨L, Finset.mem_filter.mpr ⟨(mem_coveringRootedFamilies_iff H k d L).mpr hcov, hwalk⟩, rfl⟩

/-- Fiber of covering rooted families of `H` realizing a given arc-multiplicity matrix `m`. -/
noncomputable def rootedFamiliesWithArcMult {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ)
    (m : W → W → ℕ) : Finset (Hypermatrix.RootedTupleFamily W k d) := by
  classical
  exact (coveringRootedFamilies H k d).filter fun L ↦ Hypermatrix.rootedTupleArcMult L = m

/-- Unapplied definition of `rootedFamiliesWithArcMult`. -/
theorem rootedFamiliesWithArcMult_def {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ)
    (m : W → W → ℕ) :
    rootedFamiliesWithArcMult H k d m = by
      classical
      exact (coveringRootedFamilies H k d).filter
        fun L ↦ Hypermatrix.rootedTupleArcMult L = m := by
  rfl

/-- Membership characterization for `rootedFamiliesWithArcMult`. -/
theorem mem_rootedFamiliesWithArcMult_iff {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ)
    (m : W → W → ℕ) (L : Hypermatrix.RootedTupleFamily W k d) :
    L ∈ rootedFamiliesWithArcMult H k d m ↔
      IsCoveringRootedFamily H k d L ∧ Hypermatrix.rootedTupleArcMult L = m := by
  classical
  simp [rootedFamiliesWithArcMult_def]

/-- Every `m ∈ eulerianArcMults H k d` (for `2 ≤ k`, with every vertex of `W` in some edge of `H`)
yields a balanced directed multigraph with positive outdegrees and total arc count `d * (k - 1)`. -/
theorem eulerianArcMult_properties {W : Type*} [Fintype W] [DecidableEq W] {H : Hypergraph W}
    {k d : ℕ} (hk : 2 ≤ k) (hcov : ∀ v : W, ∃ e ∈ H.edgeSet, v ∈ e)
    {m : W → W → ℕ} (hm : m ∈ eulerianArcMults H k d) :
    (DirectedMultigraph.ofArcMult m).IsBalanced ∧
      (∀ v : W, 0 < (DirectedMultigraph.ofArcMult m).outdeg v) ∧
      ∑ u : W, ∑ v : W, m u v = d * (k - 1) := by
  rcases (mem_eulerianArcMults_iff H k d m).mp hm with ⟨L, hL, hwalk, rfl⟩
  have hwalk' : 0 < Hypermatrix.multiArcClosedWalkCount (Hypermatrix.rootedTupleArcMult L) := by
    rw [Hypermatrix.rootedTupleWalkCount_def] at hwalk
    convert hwalk using 2
  have hbal := (isBalanced_and_sum_pos_of_multiArcClosedWalkCount_pos hwalk').1
  refine ⟨hbal, fun v ↦ ?_, sum_sum_rootedTupleArcMult L⟩
  rcases hcov v with ⟨e, he, hv⟩
  rcases hL.2 e he with ⟨r, tail, htail, hrange⟩
  rw [← hrange] at hv
  rcases hv with ⟨idx, hidx⟩
  rw [Hypermatrix.rootedIdx_apply] at hidx
  split_ifs at hidx with h0
  · subst hidx
    rw [DirectedMultigraph.outdeg_ofArcMult, sum_rootedTupleArcMult_right]
    have hlen : 0 < (L.1 r).length := List.length_pos_of_mem htail
    exact Nat.mul_pos hlen (by omega)
  · rw [← hbal v, DirectedMultigraph.indeg_ofArcMult]
    have hle : Hypermatrix.rootedTupleArcMult L r v ≤
        ∑ u : W, Hypermatrix.rootedTupleArcMult L u v :=
      Finset.single_le_sum (f := fun u ↦ Hypermatrix.rootedTupleArcMult L u v)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hpos_rv : 0 < Hypermatrix.rootedTupleArcMult L r v := by
      rw [Hypermatrix.rootedTupleArcMult_def]
      have hterm : 0 < #{t : Fin (k - 1) | tail t = v} :=
        Finset.card_pos.mpr ⟨⟨idx.1 - 1, by omega⟩, by simpa using hidx⟩
      have hle_sum : #{t : Fin (k - 1) | tail t = v} ≤
          ((L.1 r).map fun α ↦ @Finset.card _ (@Finset.filter _ (fun t : Fin (k - 1) ↦ α t = v)
            (Classical.decPred _) Finset.univ)).sum := by
        have hmem := List.mem_map_of_mem
          (f := fun α : Fin (k - 1) → W ↦ @Finset.card _ (@Finset.filter _
            (fun t : Fin (k - 1) ↦ α t = v) (Classical.decPred _) Finset.univ)) htail
        have hcard_eq : #{t : Fin (k - 1) | tail t = v} = @Finset.card _ (@Finset.filter _
            (fun t : Fin (k - 1) ↦ tail t = v) (Classical.decPred _) Finset.univ) := by
          congr 1; ext t; simp
        rw [hcard_eq]
        exact List.le_sum_of_mem hmem
      exact lt_of_lt_of_le hterm hle_sum
    exact lt_of_lt_of_le hpos_rv hle

/-- Lemma 2.3: BEST reduction of the hypergraph spectral moment
coefficient `c_d(H)` as a sum over labeled Eulerian arc-multiplicity matrices `𝔇_d(H)`. -/
theorem hypergraphMomentCoeff_eq_sum_eulerianArcMults {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {H : Hypergraph W} {k d : ℕ} (hk : 2 ≤ k)
    (hcov : ∀ v : W, ∃ e ∈ H.edgeSet, v ∈ e) :
    hypergraphMomentCoeff H k d =
      (d * (k - 1) : ℝ) * (((k - 1).factorial : ℝ) ^ d)⁻¹ *
        ∑ m ∈ eulerianArcMults H k d,
          ((#(rootedFamiliesWithArcMult H k d m) : ℝ) *
            ((DirectedMultigraph.ofArcMult m).spanningTreeCount : ℝ)) /
            (∏ v : W, ((DirectedMultigraph.ofArcMult m).outdeg v : ℝ)) := by
  classical
  rw [hypergraphMomentCoeff_def]
  set S : Finset (Hypermatrix.RootedTupleFamily W k d) :=
    (coveringRootedFamilies H k d).filter fun L ↦ 0 < Hypermatrix.rootedTupleWalkCount L
  have hfilt :
      (∑ L ∈ coveringRootedFamilies H k d,
          ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
            (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
            (Hypermatrix.rootedTupleWalkCount L : ℝ)) =
        ∑ L ∈ S,
          ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
            (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
            (Hypermatrix.rootedTupleWalkCount L : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun L hL hnot ↦ ?_
    have h0 : Hypermatrix.rootedTupleWalkCount L = 0 := by
      have : ¬ 0 < Hypermatrix.rootedTupleWalkCount L := fun hpos ↦
        hnot (Finset.mem_filter.mpr ⟨hL, hpos⟩)
      omega
    simp [h0]
  rw [hfilt]
  have hmaps : ∀ L ∈ S, Hypermatrix.rootedTupleArcMult L ∈ eulerianArcMults H k d := fun L hL ↦ by
    rw [eulerianArcMults_def]
    exact Finset.mem_image_of_mem _ hL
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ m ∈ eulerianArcMults H k d,
      (∑ L ∈ S.filter (fun L ↦ Hypermatrix.rootedTupleArcMult L = m),
          ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
            (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
            (Hypermatrix.rootedTupleWalkCount L : ℝ)) =
        (d * (k - 1) : ℝ) *
          (((#(rootedFamiliesWithArcMult H k d m) : ℝ) *
            ((DirectedMultigraph.ofArcMult m).spanningTreeCount : ℝ)) /
            (∏ v : W, ((DirectedMultigraph.ofArcMult m).outdeg v : ℝ))) := by
    intro m hm
    obtain ⟨hbal, hpos, hsum⟩ := eulerianArcMult_properties hk hcov hm
    have hfib : S.filter (fun L ↦ Hypermatrix.rootedTupleArcMult L = m) =
        rootedFamiliesWithArcMult H k d m := by
      ext L
      simp only [S, Finset.mem_filter, mem_coveringRootedFamilies_iff,
        mem_rootedFamiliesWithArcMult_iff]
      constructor
      · rintro ⟨⟨hL, _⟩, rfl⟩; exact ⟨hL, rfl⟩
      · rintro ⟨hL, rfl⟩
        rcases (mem_eulerianArcMults_iff H k d _).mp hm with ⟨L₀, _, hpos₀, heq₀⟩
        refine ⟨⟨hL, ?_⟩, rfl⟩
        rw [Hypermatrix.rootedTupleWalkCount_def] at hpos₀ ⊢
        simpa [heq₀] using hpos₀
    rw [hfib]
    have hconst : ∀ L ∈ rootedFamiliesWithArcMult H k d m,
        ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
          (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
          (Hypermatrix.rootedTupleWalkCount L : ℝ) =
        ((DirectedMultigraph.ofArcMult m).arcMultFactorialProd : ℝ) /
          (∏ v : W, (((DirectedMultigraph.ofArcMult m).outdeg v).factorial : ℝ)) *
          (Fintype.card (DirectedMultigraph.ofArcMult m).MultiEulerianWalk : ℝ) := by
      intro L hL
      have hLm : Hypermatrix.rootedTupleArcMult L = m :=
        (mem_rootedFamiliesWithArcMult_iff H k d m L).mp hL |>.2
      have hb : Hypermatrix.rootedTupleArcFactProd L =
          (DirectedMultigraph.ofArcMult m).arcMultFactorialProd := by
        rw [Hypermatrix.rootedTupleArcFactProd_def,
          DirectedMultigraph.arcMultFactorialProd_ofArcMult, hLm]
      have hc : Hypermatrix.rootedTupleOutdegFactProd L =
          ∏ v : W, ((DirectedMultigraph.ofArcMult m).outdeg v).factorial := by
        rw [Hypermatrix.rootedTupleOutdegFactProd_def]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [DirectedMultigraph.outdeg_ofArcMult, hLm]
      have hw : Hypermatrix.rootedTupleWalkCount L =
          Fintype.card (DirectedMultigraph.ofArcMult m).MultiEulerianWalk := by
        rw [Hypermatrix.rootedTupleWalkCount_def, ← DirectedMultigraph.multiArcWalkCount_def,
          ← multiArcClosedWalkCount_eq_multiArcWalkCount]
        congr 1
      rw [hb, hc, hw]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      hbal.arcMultFactorialProd_div_prod_outdeg_factorial_mul_card_multiEulerianWalk hpos,
      DirectedMultigraph.card_edge_ofArcMult, hsum]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    push_cast [hk1]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- Invariance of `hypergraphMomentCoeff` under any vertex equivalence preserving hyperedges. -/
theorem hypergraphMomentCoeff_congr_equiv {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (e : W₁ ≃ W₂)
    (he : ∀ s : Set W₁, e '' s ∈ H₂.edgeSet ↔ s ∈ H₁.edgeSet) (k d : ℕ) :
    hypergraphMomentCoeff H₁ k d = hypergraphMomentCoeff H₂ k d := by
  let _ : Fintype W₁ := Fintype.ofFinite W₁
  let _ : Fintype W₂ := Fintype.ofFinite W₂
  classical
  rw [hypergraphMomentCoeff_def, hypergraphMomentCoeff_def]
  congr 1
  let φ : Hypermatrix.RootedTupleFamily W₁ k d ≃ Hypermatrix.RootedTupleFamily W₂ k d :=
    { toFun := fun L ↦ ⟨fun w ↦ (L.1 (e.symm w)).map (e ∘ ·), by
        simpa [List.length_map] using (e.symm.sum_comp (fun v ↦ (L.1 v).length)).trans L.2⟩
      invFun := fun L ↦ ⟨fun v ↦ (L.1 (e v)).map (e.symm ∘ ·), by
        simpa [List.length_map] using (e.sum_comp (fun w ↦ (L.1 w).length)).trans L.2⟩
      left_inv := fun L ↦ Subtype.ext (funext fun v ↦ by simp [List.map_map, Function.comp_def])
      right_inv := fun L ↦ Subtype.ext (funext fun w ↦ by simp [List.map_map, Function.comp_def]) }
  have hrange : ∀ (r : W₁) (tail : Fin (k - 1) → W₁),
      Set.range (Hypermatrix.rootedIdx (e r) (e ∘ tail)) =
        e '' Set.range (Hypermatrix.rootedIdx r tail) := by
    intro r tail
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Hypermatrix.rootedIdx r tail i, ⟨i, rfl⟩, ?_⟩
      rw [Hypermatrix.rootedIdx_apply] at hi ⊢
      split_ifs at hi ⊢ <;> exact hi
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      rw [Hypermatrix.rootedIdx_apply, Hypermatrix.rootedIdx_apply]
      split_ifs <;> rfl
  refine Finset.sum_bij (fun L _ ↦ φ L) ?_ ?_ ?_ ?_
  · intro L hL
    rw [mem_coveringRootedFamilies_iff] at hL ⊢
    constructor
    · intro w tail' htail'
      rcases List.mem_map.mp htail' with ⟨tail, htail, rfl⟩
      have heq : e (e.symm w) = w := e.apply_symm_apply w
      rw [← heq, hrange]
      exact (he _).mpr (hL.1 (e.symm w) tail htail)
    · intro s hs
      have hs' : e.symm '' s ∈ H₁.edgeSet := by
        rw [← he]
        have himg : e '' (e.symm '' s) = s := by
          ext y; simp
        rwa [himg]
      rcases hL.2 (e.symm '' s) hs' with ⟨r, tail, htail, hr⟩
      refine ⟨e r, e ∘ tail, ?_, ?_⟩
      · change e ∘ tail ∈ (L.1 (e.symm (e r))).map (e ∘ ·)
        rw [e.symm_apply_apply]
        exact List.mem_map_of_mem htail
      · rw [hrange, hr]
        ext y; simp
  · intro L₁ _ L₂ _ h
    exact φ.injective h
  · intro L' hL'
    refine ⟨φ.symm L', ?_, φ.apply_symm_apply L'⟩
    rw [mem_coveringRootedFamilies_iff] at hL' ⊢
    constructor
    · intro r tail htail
      rcases List.mem_map.mp htail with ⟨tail', htail', rfl⟩
      rw [← he]
      have hcomp : e ∘ (e.symm ∘ tail') = tail' := funext fun t ↦ e.apply_symm_apply (tail' t)
      rw [← hrange, hcomp]
      exact hL'.1 (e r) tail' htail'
    · intro s hs
      rcases hL'.2 (e '' s) ((he s).mpr hs) with ⟨w, tail', htail', hw⟩
      refine ⟨e.symm w, e.symm ∘ tail', ?_, ?_⟩
      · change e.symm ∘ tail' ∈ (L'.1 (e (e.symm w))).map (e.symm ∘ ·)
        rw [e.apply_symm_apply]
        exact List.mem_map_of_mem htail'
      · apply Set.image_injective.mpr e.injective
        have hcomp : e ∘ (e.symm ∘ tail') = tail' := funext fun t ↦ e.apply_symm_apply (tail' t)
        rw [← hrange, e.apply_symm_apply, hcomp, hw]
  · intro L _
    have hmult : ∀ u v : W₂, Hypermatrix.rootedTupleArcMult (φ L) u v =
        Hypermatrix.rootedTupleArcMult L (e.symm u) (e.symm v) := fun u v ↦ by
      rw [Hypermatrix.rootedTupleArcMult_def, Hypermatrix.rootedTupleArcMult_def]
      change (((L.1 (e.symm u)).map (e ∘ ·)).map fun α ↦ #{t : Fin (k - 1) | α t = v}).sum = _
      rw [List.map_map]
      congr 1; refine List.map_congr_left fun α _ ↦ ?_
      exact congrArg Finset.card (Finset.ext fun t ↦ by simp [← e.eq_symm_apply])
    have hb : Hypermatrix.rootedTupleArcFactProd (φ L) = Hypermatrix.rootedTupleArcFactProd L := by
      rw [Hypermatrix.rootedTupleArcFactProd_def, Hypermatrix.rootedTupleArcFactProd_def,
        ← e.symm.prod_comp (fun u ↦ ∏ v : W₁, (Hypermatrix.rootedTupleArcMult L u v).factorial)]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [← e.symm.prod_comp (fun v ↦ (Hypermatrix.rootedTupleArcMult L (e.symm u) v).factorial)]
      exact Finset.prod_congr rfl fun v _ ↦ by rw [hmult]
    have hc : Hypermatrix.rootedTupleOutdegFactProd (φ L) =
        Hypermatrix.rootedTupleOutdegFactProd L := by
      rw [Hypermatrix.rootedTupleOutdegFactProd_def, Hypermatrix.rootedTupleOutdegFactProd_def,
        ← e.symm.prod_comp (fun u ↦ (∑ v : W₁, Hypermatrix.rootedTupleArcMult L u v).factorial)]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      congr 1
      rw [← e.symm.sum_comp (fun v ↦ Hypermatrix.rootedTupleArcMult L (e.symm u) v)]
      exact Finset.sum_congr rfl fun v _ ↦ hmult u v
    have hw : Hypermatrix.rootedTupleWalkCount (φ L) = Hypermatrix.rootedTupleWalkCount L := by
      rw [Hypermatrix.rootedTupleWalkCount_def, Hypermatrix.rootedTupleWalkCount_def]
      have hfn : Hypermatrix.rootedTupleArcMult (φ L) =
          fun u v ↦ Hypermatrix.rootedTupleArcMult L (e.symm u) (e.symm v) :=
        funext fun u ↦ funext fun v ↦ hmult u v
      rw [hfn, Hypermatrix.multiArcClosedWalkCount_comp]
    rw [hb, hc, hw]

/-- Invariance of `hypergraphMomentCoeff` under hypergraph isomorphism when both hypergraphs have
vertex set `Set.univ`. -/
theorem hypergraphMomentCoeff_congr {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂}
    (hV₁ : H₁.vertexSet = Set.univ) (hV₂ : H₂.vertexSet = Set.univ)
    (φ : H₁.Iso H₂) (k d : ℕ) :
    hypergraphMomentCoeff H₁ k d = hypergraphMomentCoeff H₂ k d := by
  let e₁ : W₁ ≃ { x : W₁ // x ∈ H₁.vertexSet } :=
    { toFun := fun x ↦ ⟨x, by simp [hV₁]⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : { y : W₂ // y ∈ H₂.vertexSet } ≃ W₂ :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, by simp [hV₂]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : W₁ ≃ W₂ := (e₁.trans φ.toEquiv).trans e₂
  refine hypergraphMomentCoeff_congr_equiv e (fun s ↦ ?_) k d
  have hmap : Hypergraph.mapSet φ.toEquiv s = e '' s := by
    rw [Hypergraph.mapSet_def]
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨⟨z, hz⟩, ⟨⟨x, hx⟩, hxs, hxz⟩, rfl⟩
      exact ⟨x, hxs, congrArg Subtype.val hxz⟩
    · rintro ⟨x, hxs, rfl⟩
      exact ⟨φ.toEquiv (e₁ x), ⟨e₁ x, hxs, rfl⟩, rfl⟩
  rw [← hmap, ← φ.map_edgeSet', Set.mem_image]
  constructor
  · rintro ⟨t, ht, hteq⟩
    have hst : t = s := by
      have hinj : Function.Injective (Hypergraph.mapSet φ.toEquiv) := by
        intro a b hab
        ext x
        have h1 : e x ∈ Hypergraph.mapSet φ.toEquiv a ↔ e x ∈ Hypergraph.mapSet φ.toEquiv b :=
          by rw [hab]
        have ha : Hypergraph.mapSet φ.toEquiv a = e '' a := by
          rw [Hypergraph.mapSet_def]; ext y; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨⟨z, hz⟩, ⟨⟨u, hu⟩, hua, huz⟩, rfl⟩; exact ⟨u, hua, congrArg Subtype.val huz⟩
          · rintro ⟨u, hua, rfl⟩; exact ⟨φ.toEquiv (e₁ u), ⟨e₁ u, hua, rfl⟩, rfl⟩
        have hb : Hypergraph.mapSet φ.toEquiv b = e '' b := by
          rw [Hypergraph.mapSet_def]; ext y; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨⟨z, hz⟩, ⟨⟨u, hu⟩, hub, huz⟩, rfl⟩; exact ⟨u, hub, congrArg Subtype.val huz⟩
          · rintro ⟨u, hub, rfl⟩; exact ⟨φ.toEquiv (e₁ u), ⟨e₁ u, hub, rfl⟩, rfl⟩
        rw [ha, hb, e.injective.mem_set_image, e.injective.mem_set_image] at h1
        exact h1
      exact hinj hteq
    exact hst ▸ ht
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- Graph-isomorphism invariance of `hypergraphMomentCoeff (powerHypergraph H k) k d`. -/
theorem hypergraphMomentCoeff_powerHypergraph_congr {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂) (k d : ℕ) :
    hypergraphMomentCoeff (powerHypergraph G₁ k) k d =
      hypergraphMomentCoeff (powerHypergraph G₂ k) k d :=
  hypergraphMomentCoeff_congr (vertexSet_powerHypergraph G₁ k) (vertexSet_powerHypergraph G₂ k)
    (powerHypergraphIso φ k) k d

/-! ### 3. Power Hypergraph Subgraph Decomposition (eq. (2.3)) -/

/-- Pushing a multi-arc matrix forward along an injection preserves `multiArcClosedWalkCount`. -/
private theorem multiArcClosedWalkCount_push {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ι : Y ↪ X) (m : X → X → ℕ)
    (hsupp : ∀ x₁ x₂ : X, 0 < m x₁ x₂ → x₁ ∈ Set.range ι ∧ x₂ ∈ Set.range ι) :
    Hypermatrix.multiArcClosedWalkCount m =
      Hypermatrix.multiArcClosedWalkCount (fun y₁ y₂ ↦ m (ι y₁) (ι y₂)) := by
  have hsum : ∑ x₁ : X, ∑ x₂ : X, m x₁ x₂ = ∑ y₁ : Y, ∑ y₂ : Y, m (ι y₁) (ι y₂) := by
    have h1 : ∀ x₁ : X, ∑ x₂ : X, m x₁ x₂ =
        if x₁ ∈ Set.range ι then ∑ y₂ : Y, m x₁ (ι y₂) else 0 := fun x₁ ↦ by
      split_ifs with hx₁
      · rw [← Finset.sum_map Finset.univ ι (fun x₂ ↦ m x₁ x₂)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x₂ _ hnot ↦ ?_
        by_contra hne
        obtain ⟨_, y₂, rfl⟩ := hsupp x₁ x₂ (Nat.pos_of_ne_zero hne)
        exact hnot (Finset.mem_map.mpr ⟨y₂, Finset.mem_univ _, rfl⟩)
      · refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
        by_contra hne
        exact hx₁ (hsupp x₁ x₂ (Nat.pos_of_ne_zero hne)).1
    simp_rw [h1]
    have hsub :
        (∑ x₁ ∈ Finset.univ.map ι,
            if x₁ ∈ Set.range ι then ∑ y₂ : Y, m x₁ (ι y₂) else 0) =
          ∑ x₁ : X, if x₁ ∈ Set.range ι then ∑ y₂ : Y, m x₁ (ι y₂) else 0 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x₁ _ hnot ↦ ?_
      have hnr : x₁ ∉ Set.range ι := fun ⟨y₁, hy₁⟩ ↦
        hnot (Finset.mem_map.mpr ⟨y₁, Finset.mem_univ _, hy₁⟩)
      simp [hnr]
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    simp
  rw [Hypermatrix.multiArcClosedWalkCount_def, Hypermatrix.multiArcClosedWalkCount_def]
  dsimp only
  rw [hsum]
  set L := ∑ y₁ : Y, ∑ y₂ : Y, m (ι y₁) (ι y₂)
  by_cases hL : L = 0
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    have hLpos : 0 < L := Nat.pos_of_ne_zero hL
    have hw_range : ∀ w : Fin (L + 1) → X,
        (∀ x₁ x₂ : X, #{t : Fin L | w t.castSucc = x₁ ∧ w t.succ = x₂} = m x₁ x₂) →
        ∀ i : Fin (L + 1), w i ∈ Set.range ι := by
      intro w hcnt i
      by_cases hi : i.1 < L
      · let t : Fin L := ⟨i.1, hi⟩
        have hpos : 0 < m (w t.castSucc) (w t.succ) := by
          rw [← hcnt]
          exact Finset.card_pos.mpr ⟨t, by simp⟩
        exact (hsupp _ _ hpos).1
      · have hlast : i = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
        let t : Fin L := ⟨L - 1, by omega⟩
        have hsucc : t.succ = i := Fin.ext (by simp [t, hlast]; omega)
        have hpos : 0 < m (w t.castSucc) (w t.succ) := by
          rw [← hcnt]
          exact Finset.card_pos.mpr ⟨t, by simp⟩
        rw [← hsucc]
        exact (hsupp _ _ hpos).2
    have hto : ∀ (w : Fin (L + 1) → Y),
        (∀ y₁ y₂ : Y, #{t : Fin L | w t.castSucc = y₁ ∧ w t.succ = y₂} = m (ι y₁) (ι y₂)) →
        ∀ x₁ x₂ : X, #{t : Fin L | (ι ∘ w) t.castSucc = x₁ ∧ (ι ∘ w) t.succ = x₂} = m x₁ x₂ := by
      intro w hcnt x₁ x₂
      by_cases h1 : ∃ y₁ : Y, ι y₁ = x₁
      · rcases h1 with ⟨y₁, rfl⟩
        by_cases h2 : ∃ y₂ : Y, ι y₂ = x₂
        · rcases h2 with ⟨y₂, rfl⟩
          simpa [Function.comp_apply, ι.injective.eq_iff] using hcnt y₁ y₂
        · have h0 : m (ι y₁) x₂ = 0 := by
            by_contra hne; exact h2 (hsupp _ _ (Nat.pos_of_ne_zero hne)).2
          rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ht; exact h2 ⟨w t.succ, ht.2⟩
      · have h0 : m x₁ x₂ = 0 := by
          by_contra hne; exact h1 (hsupp _ _ (Nat.pos_of_ne_zero hne)).1
        rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ ht; exact h1 ⟨w t.castSucc, ht.1⟩
    symm
    refine Fintype.card_congr
      { toFun := fun w ↦ ⟨ι ∘ w.1, congrArg ι w.2.1, hto w.1 w.2.2⟩
        invFun := fun w ↦
          ⟨fun i ↦ Classical.choose (hw_range w.1 w.2.2 i), ?_, fun y₁ y₂ ↦ ?_⟩
        left_inv := fun w ↦ Subtype.ext (funext fun i ↦
          ι.injective (Classical.choose_spec (hw_range (ι ∘ w.1) (hto w.1 w.2.2) i)))
        right_inv := fun w ↦ Subtype.ext (funext fun i ↦
          Classical.choose_spec (hw_range w.1 w.2.2 i)) }
    · apply ι.injective
      rw [Classical.choose_spec (hw_range w.1 w.2.2 0),
        Classical.choose_spec (hw_range w.1 w.2.2 (Fin.last L))]
      exact w.2.1
    · rw [← w.2.2 (ι y₁) (ι y₂)]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← Classical.choose_spec (hw_range w.1 w.2.2 t.castSucc), h1],
          by rw [← Classical.choose_spec (hw_range w.1 w.2.2 t.succ), h2]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨ι.injective ((Classical.choose_spec (hw_range w.1 w.2.2 t.castSucc)).trans h1),
          ι.injective ((Classical.choose_spec (hw_range w.1 w.2.2 t.succ)).trans h2)⟩

/-- Canonical injection `PowerVert H.1.coe k ↪ PowerVert G k` for a subgraph `H` of `G`. -/
private def powerVertEmbed {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) (k : ℕ) :
    PowerVert H.coe k ↪ PowerVert G k where
  toFun
    | Sum.inl v => Sum.inl v.1
    | Sum.inr (e, t) =>
      Sum.inr (⟨Sym2.map Subtype.val e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v => exact G.mem_edgeSet.mpr (H.adj_sub (H.coe.mem_edgeSet.mp he))⟩, t)
  inj' x₁ x₂ h := by
    cases x₁ with
    | inl v₁ =>
      cases x₂ with
      | inl v₂ => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr _ => exact absurd h (by simp)
    | inr p₁ =>
      cases x₂ with
      | inl _ => exact absurd h (by simp)
      | inr p₂ =>
        rcases p₁ with ⟨⟨e₁, he₁⟩, t₁⟩
        rcases p₂ with ⟨⟨e₂, he₂⟩, t₂⟩
        have hp := Sum.inr.inj h
        have ht : t₁ = t₂ := congrArg Prod.snd hp
        have he : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ :=
          congrArg (fun p ↦ p.1.1) hp
        have he' : e₁ = e₂ := Sym2.map.injective Subtype.val_injective he
        subst ht; subst he'; rfl

private theorem powerVertEmbed_image_hyperedge {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (k : ℕ) (e : H.coe.edgeSet) :
    powerVertEmbed H k '' powerHyperedge H.coe k e =
      powerHyperedge G k ⟨Sym2.map Subtype.val e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v => exact G.mem_edgeSet.mpr (H.adj_sub (H.coe.mem_edgeSet.mp he))⟩ := by
  ext x
  cases x with
  | inl v =>
    simp only [Set.mem_image, mem_powerHyperedge_inl_iff, Sym2.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      cases y with
      | inl u =>
        have huv : u.1 = v := Sum.inl.inj hyx
        exact ⟨u, (mem_powerHyperedge_inl_iff H.coe k e u).mp hy, huv⟩
      | inr _ => exact absurd hyx (Sum.inr_ne_inl)
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Sum.inl u, (mem_powerHyperedge_inl_iff H.coe k e u).mpr hu, rfl⟩
  | inr p =>
    rcases p with ⟨⟨e', he'⟩, t⟩
    simp only [Set.mem_image, mem_powerHyperedge_inr_iff]
    constructor
    · rintro ⟨y, hy, hyx⟩
      cases y with
      | inl _ => exact absurd hyx (Sum.inl_ne_inr)
      | inr q =>
        rcases q with ⟨e₀, t₀⟩
        have he₀ : e₀ = e := (mem_powerHyperedge_inr_iff H.coe k e _).mp hy
        subst he₀
        have hp := Sum.inr.inj hyx
        exact Subtype.ext (congrArg (fun q ↦ q.1.1) hp).symm
    · intro h
      have heq : e' = Sym2.map Subtype.val e.1 := congrArg Subtype.val h
      refine ⟨Sum.inr (e, t), (mem_powerHyperedge_inr_iff H.coe k e _).mpr rfl, ?_⟩
      change Sum.inr _ = Sum.inr _
      congr 1
      exact Prod.ext (Subtype.ext heq.symm) rfl

/-- For `L : RootedTupleFamily (PowerVert G k) k d` whose tuples are power hyperedges and
`0 < rootedTupleWalkCount L` (`2 ≤ k`, `1 ≤ d`), its covered edges form a
`ConnectedEdgeSubgraph G`. -/
private noncomputable def tupleSupportSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (L : Hypermatrix.RootedTupleFamily (PowerVert G k) k d)
    (hvalid : ∀ r : PowerVert G k, ∀ tail ∈ L.1 r,
      Set.range (Hypermatrix.rootedIdx r tail) ∈ (powerHypergraph G k).edgeSet)
    (hwalk : 0 < Hypermatrix.rootedTupleWalkCount L) : ConnectedEdgeSubgraph G := by
  classical
  let E_L : Set (Sym2 V) :=
    { e : Sym2 V | ∃ (he : e ∈ G.edgeSet) (r : PowerVert G k)
        (tail : Fin (k - 1) → PowerVert G k),
        tail ∈ L.1 r ∧ Set.range (Hypermatrix.rootedIdx r tail) = powerHyperedge G k ⟨e, he⟩ }
  let V_L : Set V := { v : V | ∃ e ∈ E_L, v ∈ e }
  let H₀ : G.Subgraph :=
    { verts := V_L
      Adj := fun u v ↦ s(u, v) ∈ E_L
      adj_sub := fun {u v} h ↦ by rcases h with ⟨he, _⟩; exact G.mem_edgeSet.mp he
      edge_vert := fun {u v} h ↦ ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
  have hedge : H₀.edgeSet.Nonempty := by
    have hsum : 0 < ∑ r : PowerVert G k, (L.1 r).length := by rw [L.2]; omega
    obtain ⟨r, _, hlen⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
    obtain ⟨tail, htail⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hlen)
    obtain ⟨e, he⟩ := (mem_edgeSet_powerHypergraph_iff G k _).mp (hvalid r tail htail)
    refine ⟨e.1, ?_⟩
    rcases e with ⟨e, heG⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨heG, r, tail, htail, he.symm⟩
  have hconn : H₀.coe.Connected := by
    have hwalk' : 0 < Hypermatrix.multiArcClosedWalkCount (Hypermatrix.rootedTupleArcMult L) := by
      rw [Hypermatrix.rootedTupleWalkCount_def] at hwalk; convert hwalk using 2
    have hMge : 1 ≤ ∑ x : PowerVert G k, ∑ y : PowerVert G k,
        Hypermatrix.rootedTupleArcMult L x y :=
      (isBalanced_and_sum_pos_of_multiArcClosedWalkCount_pos hwalk').2
    set M := ∑ x : PowerVert G k, ∑ y : PowerVert G k, Hypermatrix.rootedTupleArcMult L x y
    have hMpos : 0 < M := hMge
    have hneL : M ≠ 0 := Nat.ne_of_gt hMpos
    rw [Hypermatrix.multiArcClosedWalkCount_def] at hwalk'
    dsimp only at hwalk'
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneL] at hwalk'
    obtain ⟨⟨w, _, hcnt⟩⟩ := Fintype.card_pos_iff.mp hwalk'
    have hex_end : ∀ e : G.edgeSet, ∃ u : V, u ∈ e.1 := fun ⟨e, _⟩ ↦ by
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩
    let proj : PowerVert G k → V := fun x ↦ match x with
      | Sum.inl v => v
      | Sum.inr (e, _) => Classical.choose (hex_end e)
    have hproj_mem : ∀ (e : G.edgeSet) (x : PowerVert G k),
        x ∈ powerHyperedge G k e → proj x ∈ e.1 := by
      intro e x hx
      cases x with
      | inl v => exact (mem_powerHyperedge_inl_iff G k e v).mp hx
      | inr p =>
        rcases p with ⟨e', t⟩
        have he' : e' = e := (mem_powerHyperedge_inr_iff G k e _).mp hx
        subst he'
        exact Classical.choose_spec (hex_end e')
    have hstep_edge : ∀ t : Fin M, ∃ e : G.edgeSet, e.1 ∈ E_L ∧
        w t.castSucc ∈ powerHyperedge G k e ∧ w t.succ ∈ powerHyperedge G k e := by
      intro t
      have hpos : 0 < Hypermatrix.rootedTupleArcMult L (w t.castSucc) (w t.succ) := by
        rw [← hcnt]
        exact Finset.card_pos.mpr ⟨t, by simp⟩
      rw [Hypermatrix.rootedTupleArcMult_def] at hpos
      have hex_n : ∃ tail ∈ L.1 (w t.castSucc),
          #{j : Fin (k - 1) | tail j = w t.succ} ≠ 0 := by
        by_contra h
        push Not at h
        refine hpos.ne' (List.sum_eq_zero fun n hn ↦ ?_)
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hn
        simpa using h α hα
      obtain ⟨tail, htail, hn_pos⟩ := hex_n
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn_pos)
      have hj' : tail j = w t.succ := by simpa using hj
      obtain ⟨e, he⟩ := (mem_edgeSet_powerHypergraph_iff G k _).mp (hvalid _ tail htail)
      refine ⟨e, ⟨e.2, w t.castSucc, tail, htail, he.symm⟩, ?_, ?_⟩
      · rw [he]
        exact ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply]⟩
      · rw [he]
        exact ⟨⟨j.1 + 1, by omega⟩, by simp [Hypermatrix.rootedIdx_apply, hj']⟩
    have hw_in_VL : ∀ i : Fin (M + 1), proj (w i) ∈ V_L := fun i ↦ by
      by_cases hi : i.1 < M
      · obtain ⟨e, heE, hx, _⟩ := hstep_edge ⟨i.1, hi⟩
        exact ⟨e.1, heE, hproj_mem e _ hx⟩
      · let t : Fin M := ⟨M - 1, by omega⟩
        have hlast : t.succ = i := Fin.ext (by simp [t]; omega)
        obtain ⟨e, heE, _, hy⟩ := hstep_edge t
        rw [← hlast]
        exact ⟨e.1, heE, hproj_mem e _ hy⟩
    have hreach_step : ∀ t : Fin M,
        H₀.coe.Reachable ⟨proj (w t.castSucc), hw_in_VL t.castSucc⟩
          ⟨proj (w t.succ), hw_in_VL t.succ⟩ := fun t ↦ by
      obtain ⟨⟨e, heG⟩, heE, hx, hy⟩ := hstep_edge t
      have hu : proj (w t.castSucc) ∈ e := hproj_mem ⟨e, heG⟩ _ hx
      have hv : proj (w t.succ) ∈ e := hproj_mem ⟨e, heG⟩ _ hy
      have hpair : proj (w t.castSucc) = proj (w t.succ) ∨
          s(proj (w t.castSucc), proj (w t.succ)) = e := by
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hu hv
          rcases hu with h1 | h1 <;> rcases hv with h2 | h2 <;>
            simp [h1, h2, Sym2.eq_swap]
      rcases hpair with heq | heq
      · have hsub : (⟨proj (w t.castSucc), hw_in_VL t.castSucc⟩ : H₀.verts) =
            ⟨proj (w t.succ), hw_in_VL t.succ⟩ := Subtype.ext heq
        rw [hsub]
      · exact SimpleGraph.Adj.reachable (show s(proj (w t.castSucc), proj (w t.succ)) ∈ E_L from
          heq.symm ▸ heE)
    have hreach0 : ∀ j : ℕ, (hj : j ≤ M) →
        H₀.coe.Reachable ⟨proj (w 0), hw_in_VL 0⟩
          ⟨proj (w ⟨j, Nat.lt_succ_of_le hj⟩), hw_in_VL ⟨j, Nat.lt_succ_of_le hj⟩⟩ := by
      intro j
      induction j with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro hn
        exact (ih (Nat.le_of_succ_le hn)).trans (hreach_step ⟨n, hn⟩)
    have hvisit : ∀ v ∈ V_L, ∃ i : Fin (M + 1), w i = Sum.inl v := fun v hv ↦ by
      rcases hv with ⟨e, ⟨heG, r, tail, htail, hrange⟩, hve⟩
      have hv_mem : Sum.inl v ∈ Set.range (Hypermatrix.rootedIdx r tail) :=
        hrange.symm ▸ (mem_powerHyperedge_inl_iff G k ⟨e, heG⟩ v).mpr hve
      rcases hv_mem with ⟨idx, hidx⟩
      rw [Hypermatrix.rootedIdx_apply] at hidx
      split_ifs at hidx with h0
      · subst hidx
        have hout : 0 < ∑ y : PowerVert G k, Hypermatrix.rootedTupleArcMult L (Sum.inl v) y := by
          rw [sum_rootedTupleArcMult_right]
          exact Nat.mul_pos (List.length_pos_of_mem htail) (by omega)
        obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hout.ne'
        rw [← hcnt] at hy
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hy)
        exact ⟨t.castSucc, (Finset.mem_filter.mp ht).2.1⟩
      · have hpos_rv : 0 < Hypermatrix.rootedTupleArcMult L r (Sum.inl v) := by
          rw [Hypermatrix.rootedTupleArcMult_def]
          have hterm : 0 < @Finset.card _ (@Finset.filter _
              (fun t : Fin (k - 1) ↦ tail t = Sum.inl v) (Classical.decPred _) Finset.univ) :=
            Finset.card_pos.mpr ⟨⟨idx.1 - 1, by omega⟩, by simpa using hidx⟩
          exact lt_of_lt_of_le hterm (List.le_sum_of_mem (List.mem_map_of_mem
            (f := fun α ↦ @Finset.card _ (@Finset.filter _
              (fun t : Fin (k - 1) ↦ α t = Sum.inl v) (Classical.decPred _) Finset.univ)) htail))
        rw [← hcnt] at hpos_rv
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos_rv
        exact ⟨t.succ, (Finset.mem_filter.mp ht).2.2⟩
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨proj (w 0), hw_in_VL 0⟩⟩ }
    obtain ⟨ix, hix⟩ := hvisit x.1 x.2
    obtain ⟨iy, hiy⟩ := hvisit y.1 y.2
    have hx_eq : x = ⟨proj (w ix), hw_in_VL ix⟩ := Subtype.ext (by simp [proj, hix])
    have hy_eq : y = ⟨proj (w iy), hw_in_VL iy⟩ := Subtype.ext (by simp [proj, hiy])
    rw [hx_eq, hy_eq]
    exact (hreach0 ix.1 (Nat.le_of_lt_succ ix.2)).symm.trans
      (hreach0 iy.1 (Nat.le_of_lt_succ iy.2))
  exact ⟨H₀, hconn, hedge⟩

private theorem mem_tupleSupportSubgraph_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (L : Hypermatrix.RootedTupleFamily (PowerVert G k) k d)
    (hvalid : ∀ r : PowerVert G k, ∀ tail ∈ L.1 r,
      Set.range (Hypermatrix.rootedIdx r tail) ∈ (powerHypergraph G k).edgeSet)
    (hwalk : 0 < Hypermatrix.rootedTupleWalkCount L) (e : Sym2 V) :
    e ∈ (tupleSupportSubgraph hk hd L hvalid hwalk).1.edgeSet ↔
      ∃ (he : e ∈ G.edgeSet) (r : PowerVert G k) (tail : Fin (k - 1) → PowerVert G k),
        tail ∈ L.1 r ∧ Set.range (Hypermatrix.rootedIdx r tail) = powerHyperedge G k ⟨e, he⟩ := by
  induction e using Sym2.ind with
  | _ u v =>
    simp [tupleSupportSubgraph, SimpleGraph.Subgraph.mem_edgeSet]

/-- Eq. (2.3) for power hypergraphs: for `2 ≤ k` and `1 ≤ d`, the `d`-th spectral moment of
`G^{(k)}` decomposes over all connected edge-subgraphs of `G` via their hypergraph moment
coefficients. -/
theorem powerSpectralMoment_eq_sum_connectedEdgeSubgraph {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    powerSpectralMoment G k d =
      ((k - 1 : ℂ) ^ (Fintype.card (PowerVert G k) - 1)) *
        ∑ H : ConnectedEdgeSubgraph G,
          (hypergraphMomentCoeff (powerHypergraph H.1.coe k) k d : ℂ) := by
  classical
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  rw [powerSpectralMoment_eq_spectralMoment, Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum hk _ hd]
  congr 1
  have hcast : (powerAdjTensorC G k).shaoQiHuTraceSum d =
      (((powerAdjTensor G k).shaoQiHuTraceSum d : ℝ) : ℂ) := by
    rw [Hypermatrix.shaoQiHuTraceSum_def, Hypermatrix.shaoQiHuTraceSum_def]
    push_cast
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    have hentry : Hypermatrix.rootedTupleEntryProd (powerAdjTensorC G k) L =
        ((Hypermatrix.rootedTupleEntryProd (powerAdjTensor G k) L : ℝ) : ℂ) := by
      rw [Hypermatrix.rootedTupleEntryProd_def, Hypermatrix.rootedTupleEntryProd_def]
      push_cast
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      induction L.1 r with
      | nil => simp
      | cons α rest ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, powerAdjTensorC_apply]
        push_cast
        rfl
    rw [hentry]
  rw [hcast, ← Complex.ofReal_sum]
  congr 1
  rw [Hypermatrix.shaoQiHuTraceSum_def]
  set Valid : Finset (Hypermatrix.RootedTupleFamily (PowerVert G k) k d) :=
    Finset.univ.filter fun L ↦
      (∀ r : PowerVert G k, ∀ tail ∈ L.1 r,
        Set.range (Hypermatrix.rootedIdx r tail) ∈ (powerHypergraph G k).edgeSet) ∧
      0 < Hypermatrix.rootedTupleWalkCount L
  have hentry_eq : ∀ L : Hypermatrix.RootedTupleFamily (PowerVert G k) k d,
      (∀ r : PowerVert G k, ∀ tail ∈ L.1 r,
        Set.range (Hypermatrix.rootedIdx r tail) ∈ (powerHypergraph G k).edgeSet) →
      Hypermatrix.rootedTupleEntryProd (powerAdjTensor G k) L =
        (((k - 1).factorial : ℝ) ^ d)⁻¹ := by
    intro L hL
    rw [Hypermatrix.rootedTupleEntryProd_def]
    have hrow : ∀ r : PowerVert G k,
        ((L.1 r).map fun α ↦ powerAdjTensor G k (Hypermatrix.rootedIdx r α)).prod =
          (((k - 1).factorial : ℝ)⁻¹) ^ (L.1 r).length := fun r ↦ by
      have hmap : ((L.1 r).map fun α ↦ powerAdjTensor G k (Hypermatrix.rootedIdx r α)) =
          List.replicate (L.1 r).length (((k - 1).factorial : ℝ)⁻¹) := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun x hx ↦ ?_⟩
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hx
        rw [powerAdjTensor_def, Hypergraph.adjTensor_apply, one_div]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hL r α hα) hnot
      rw [hmap, List.prod_replicate]
    rw [Finset.prod_congr rfl fun r _ ↦ hrow r, Finset.prod_pow_eq_pow_sum, L.2, inv_pow]
  have hfilt :
      (∑ L : Hypermatrix.RootedTupleFamily (PowerVert G k) k d,
          ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
            (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
            Hypermatrix.rootedTupleEntryProd (powerAdjTensor G k) L *
            (Hypermatrix.rootedTupleWalkCount L : ℝ)) =
        (((k - 1).factorial : ℝ) ^ d)⁻¹ *
          ∑ L ∈ Valid,
            ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
              (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
              (Hypermatrix.rootedTupleWalkCount L : ℝ) := by
    have hsub :
        (∑ L : Hypermatrix.RootedTupleFamily (PowerVert G k) k d,
            ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
              (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
              Hypermatrix.rootedTupleEntryProd (powerAdjTensor G k) L *
              (Hypermatrix.rootedTupleWalkCount L : ℝ)) =
          ∑ L ∈ Valid,
            ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
              (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
              Hypermatrix.rootedTupleEntryProd (powerAdjTensor G k) L *
              (Hypermatrix.rootedTupleWalkCount L : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun L _ hnot ↦ ?_
      simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
        not_forall] at hnot
      rcases hnot with ⟨r, tail, htail, hbad⟩ | h0
      · have hzero : Hypermatrix.rootedTupleEntryProd (powerAdjTensor G k) L = 0 := by
          rw [Hypermatrix.rootedTupleEntryProd_def]
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          refine List.prod_eq_zero (List.mem_map.mpr ⟨tail, htail, ?_⟩)
          rw [powerAdjTensor_def, Hypergraph.adjTensor_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hbad
        simp [hzero]
      · have hzw : Hypermatrix.rootedTupleWalkCount L = 0 := by omega
        simp [hzw]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [hentry_eq L (Finset.mem_filter.mp hL).2.1]
    ring
  rw [hfilt]
  let supp : Hypermatrix.RootedTupleFamily (PowerVert G k) k d → Option (ConnectedEdgeSubgraph G) :=
    fun L ↦
      if h : (∀ r, ∀ tail ∈ L.1 r,
          Set.range (Hypermatrix.rootedIdx r tail) ∈ (powerHypergraph G k).edgeSet) ∧
          0 < Hypermatrix.rootedTupleWalkCount L
      then some (tupleSupportSubgraph hk hd L h.1 h.2) else none
  have hmaps : ∀ L ∈ Valid, supp L ∈ Finset.univ.image some := fun L hL ↦ by
    have hL' := (Finset.mem_filter.mp hL).2
    refine Finset.mem_image.mpr ⟨tupleSupportSubgraph hk hd L hL'.1 hL'.2, Finset.mem_univ _, ?_⟩
    dsimp only [supp]
    split_ifs
    rfl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  let _ : Fintype H.1.verts := Fintype.ofFinite _
  rw [hypergraphMomentCoeff_def]
  congr 1
  set SH : Finset (Hypermatrix.RootedTupleFamily (PowerVert H.1.coe k) k d) :=
    (coveringRootedFamilies (powerHypergraph H.1.coe k) k d).filter
      fun L ↦ 0 < Hypermatrix.rootedTupleWalkCount L
  have hSH :
      (∑ L ∈ coveringRootedFamilies (powerHypergraph H.1.coe k) k d,
          ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
            (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
            (Hypermatrix.rootedTupleWalkCount L : ℝ)) =
        ∑ L ∈ SH,
          ((Hypermatrix.rootedTupleArcFactProd L : ℝ) /
            (Hypermatrix.rootedTupleOutdegFactProd L : ℝ)) *
            (Hypermatrix.rootedTupleWalkCount L : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun L hL hnot ↦ ?_
    have h0 : Hypermatrix.rootedTupleWalkCount L = 0 := by
      have : ¬ 0 < Hypermatrix.rootedTupleWalkCount L := fun hp ↦
        hnot (Finset.mem_filter.mpr ⟨hL, hp⟩)
      omega
    simp [h0]
  rw [hSH]
  let ι := powerVertEmbed H.1 k
  let push : Hypermatrix.RootedTupleFamily (PowerVert H.1.coe k) k d →
      Hypermatrix.RootedTupleFamily (PowerVert G k) k d := fun L ↦
    ⟨fun x ↦ if hx : ∃ y, ι y = x then (L.1 (Classical.choose hx)).map (ι ∘ ·) else [], by
      have h1 : ∀ y : PowerVert H.1.coe k,
          (if hx : ∃ y', ι y' = ι y then (L.1 (Classical.choose hx)).map (ι ∘ ·) else []).length =
            (L.1 y).length := fun y ↦ by
        split_ifs with hex
        · rw [List.length_map, ι.injective (Classical.choose_spec hex)]
        · exact absurd ⟨y, rfl⟩ hex
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
      · rw [Finset.sum_map]
        simpa [h1] using L.2
      · intro x _ hnot
        have hnex : ¬ ∃ y, ι y = x := fun ⟨y, hy⟩ ↦
          hnot (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hy⟩)
        simp [hnex]⟩
  have hpush_mult : ∀ (L : Hypermatrix.RootedTupleFamily (PowerVert H.1.coe k) k d)
      (x₁ x₂ : PowerVert G k),
      Hypermatrix.rootedTupleArcMult (push L) x₁ x₂ =
        if h : (∃ y₁, ι y₁ = x₁) ∧ (∃ y₂, ι y₂ = x₂) then
          Hypermatrix.rootedTupleArcMult L (Classical.choose h.1) (Classical.choose h.2)
        else 0 := fun L x₁ x₂ ↦ by
    rw [Hypermatrix.rootedTupleArcMult_def]
    split_ifs with h
    · rw [Hypermatrix.rootedTupleArcMult_def]
      dsimp only [push]
      split_ifs with h1
      · rw [List.map_map]
        congr 1; refine List.map_congr_left fun α _ ↦ ?_
        have hx₂ : ι (Classical.choose h.2) = x₂ := Classical.choose_spec h.2
        refine congrArg Finset.card (Finset.ext fun t ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ht ↦ ι.injective (ht.trans hx₂.symm), fun ht ↦ (congrArg ι ht).trans hx₂⟩
      · exact absurd h.1 h1
    · dsimp only [push]
      split_ifs with h1
      · have h2 : ¬ ∃ y₂, ι y₂ = x₂ := fun h2 ↦ h ⟨h1, h2⟩
        rw [List.map_map]
        refine List.sum_eq_zero fun n hn ↦ ?_
        obtain ⟨α, _, rfl⟩ := List.mem_map.mp hn
        simp only [Function.comp_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ ht; exact h2 ⟨α t, ht⟩
      · rfl
  have hpush_at : ∀ (L : Hypermatrix.RootedTupleFamily (PowerVert H.1.coe k) k d)
      (y₁ y₂ : PowerVert H.1.coe k),
      Hypermatrix.rootedTupleArcMult (push L) (ι y₁) (ι y₂) =
        Hypermatrix.rootedTupleArcMult L y₁ y₂ := fun L y₁ y₂ ↦ by
    rw [hpush_mult]
    split_ifs with h
    · rw [ι.injective (Classical.choose_spec h.1), ι.injective (Classical.choose_spec h.2)]
    · exact absurd ⟨⟨y₁, rfl⟩, ⟨y₂, rfl⟩⟩ h
  have hpush_supp : ∀ (L : Hypermatrix.RootedTupleFamily (PowerVert H.1.coe k) k d)
      (x₁ x₂ : PowerVert G k),
      0 < Hypermatrix.rootedTupleArcMult (push L) x₁ x₂ →
        x₁ ∈ Set.range ι ∧ x₂ ∈ Set.range ι := fun L x₁ x₂ hpos ↦ by
    rw [hpush_mult] at hpos
    split_ifs at hpos with h
    · exact h
    · exact absurd hpos (Nat.lt_irrefl 0)
  have hpush_walk : ∀ L : Hypermatrix.RootedTupleFamily (PowerVert H.1.coe k) k d,
      Hypermatrix.rootedTupleWalkCount (push L) = Hypermatrix.rootedTupleWalkCount L := fun L ↦ by
    rw [Hypermatrix.rootedTupleWalkCount_def, Hypermatrix.rootedTupleWalkCount_def]
    have hfn := multiArcClosedWalkCount_push ι (Hypermatrix.rootedTupleArcMult (push L))
      (hpush_supp L)
    have heq : (fun y₁ y₂ ↦ Hypermatrix.rootedTupleArcMult (push L) (ι y₁) (ι y₂)) =
        Hypermatrix.rootedTupleArcMult L := funext fun y₁ ↦ funext fun y₂ ↦ hpush_at L y₁ y₂
    rw [heq] at hfn
    convert hfn using 2
  have hpush_range : ∀ (r : PowerVert H.1.coe k) (tail : Fin (k - 1) → PowerVert H.1.coe k),
      Set.range (Hypermatrix.rootedIdx (ι r) (ι ∘ tail)) =
        ι '' Set.range (Hypermatrix.rootedIdx r tail) := fun r tail ↦ by
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Hypermatrix.rootedIdx r tail i, ⟨i, rfl⟩, ?_⟩
      rw [Hypermatrix.rootedIdx_apply] at hi ⊢
      split_ifs at hi ⊢ <;> exact hi
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      rw [Hypermatrix.rootedIdx_apply, Hypermatrix.rootedIdx_apply]
      split_ifs <;> rfl
  symm
  refine Finset.sum_bij (fun L _ ↦ push L) ?_ ?_ ?_ ?_
  · intro L hL
    have hLcov : IsCoveringRootedFamily (powerHypergraph H.1.coe k) k d L :=
      (mem_coveringRootedFamilies_iff _ _ _ _).mp (Finset.mem_filter.mp hL).1
    have hLw : 0 < Hypermatrix.rootedTupleWalkCount L := (Finset.mem_filter.mp hL).2
    have hvalid_push : ∀ r : PowerVert G k, ∀ tail ∈ (push L).1 r,
        Set.range (Hypermatrix.rootedIdx r tail) ∈ (powerHypergraph G k).edgeSet := by
      intro r tail htail
      dsimp only [push] at htail
      split_ifs at htail with hr
      · obtain ⟨tail₀, htail₀, rfl⟩ := List.mem_map.mp htail
        have hch := Classical.choose_spec hr
        rw [← hch, hpush_range]
        obtain ⟨e, he⟩ := (mem_edgeSet_powerHypergraph_iff H.1.coe k _).mp
          (hLcov.1 (Classical.choose hr) tail₀ htail₀)
        rw [← he, powerVertEmbed_image_hyperedge H.1 k e]
        exact (mem_edgeSet_powerHypergraph_iff G k _).mpr ⟨_, rfl⟩
      · exact absurd htail List.not_mem_nil
    have hwalk_push : 0 < Hypermatrix.rootedTupleWalkCount (push L) := by
      rw [hpush_walk]; exact hLw
    simp only [Finset.mem_filter, Valid, Finset.mem_univ, true_and]
    refine ⟨⟨hvalid_push, hwalk_push⟩, ?_⟩
    dsimp only [supp]
    split_ifs with h
    · congr 1
      apply ConnectedEdgeSubgraph.edgeSet_inj
      ext e
      rw [mem_tupleSupportSubgraph_edgeSet]
      constructor
      · rintro ⟨heG, r, tail, htail, hrange⟩
        dsimp only [push] at htail
        split_ifs at htail with hr
        · obtain ⟨tail₀, htail₀, rfl⟩ := List.mem_map.mp htail
          have hch := Classical.choose_spec hr
          rw [← hch, hpush_range] at hrange
          obtain ⟨e₀, he₀⟩ := (mem_edgeSet_powerHypergraph_iff H.1.coe k _).mp
            (hLcov.1 (Classical.choose hr) tail₀ htail₀)
          rw [← he₀, powerVertEmbed_image_hyperedge H.1 k e₀] at hrange
          have hinj := powerHyperedge_injective G k hrange
          have he_eq : e = Sym2.map Subtype.val e₀.1 := (congrArg Subtype.val hinj).symm
          rw [he_eq]
          rcases e₀ with ⟨e₀, he₀'⟩
          induction e₀ using Sym2.ind with
          | _ u v => exact H.1.mem_edgeSet.mpr (H.1.coe.mem_edgeSet.mp he₀')
        · exact absurd htail List.not_mem_nil
      · intro heH
        induction e using Sym2.ind with
        | _ u v =>
          have huv : H.1.Adj u v := H.1.mem_edgeSet.mp heH
          let e₀ : H.1.coe.edgeSet :=
            ⟨s(⟨u, H.1.edge_vert huv⟩, ⟨v, H.1.edge_vert huv.symm⟩), huv⟩
          have he₀_mem : powerHyperedge H.1.coe k e₀ ∈ (powerHypergraph H.1.coe k).edgeSet :=
            (mem_edgeSet_powerHypergraph_iff H.1.coe k _).mpr ⟨e₀, rfl⟩
          rcases hLcov.2 (powerHyperedge H.1.coe k e₀) he₀_mem with ⟨r₀, tail₀, htail₀, hr₀⟩
          refine ⟨G.mem_edgeSet.mpr (H.1.adj_sub huv), ι r₀, ι ∘ tail₀, ?_, ?_⟩
          · dsimp only [push]
            split_ifs with hex
            · rw [ι.injective (Classical.choose_spec hex)]
              exact List.mem_map_of_mem htail₀
            · exact absurd ⟨r₀, rfl⟩ hex
          · rw [hpush_range, hr₀, powerVertEmbed_image_hyperedge H.1 k e₀]
            rfl
    · exact absurd ⟨hvalid_push, hwalk_push⟩ h
  · intro L₁ _ L₂ _ heq
    apply Subtype.ext; funext y
    have hy := congrFun (congrArg Subtype.val heq) (ι y)
    dsimp only [push] at hy
    split_ifs at hy with hex
    · rw [ι.injective (Classical.choose_spec hex)] at hy
      exact List.map_injective_iff.mpr
        (fun α₁ α₂ h ↦ funext fun t ↦ ι.injective (congrFun h t)) hy
    · exact absurd ⟨y, rfl⟩ hex
  · intro L hL
    simp only [Finset.mem_filter, Valid, Finset.mem_univ, true_and] at hL
    rcases hL with ⟨⟨hvalid, hwalk⟩, hsupp_eq⟩
    dsimp only [supp] at hsupp_eq
    split_ifs at hsupp_eq
    replace hsupp_eq := Option.some.inj hsupp_eq
    have hedge_eq : (tupleSupportSubgraph hk hd L hvalid hwalk).1.edgeSet = H.1.edgeSet :=
      congrArg (fun X : ConnectedEdgeSubgraph G ↦ X.1.edgeSet) hsupp_eq
    have hmem_range : ∀ (r : PowerVert G k) (tail : Fin (k - 1) → PowerVert G k),
        tail ∈ L.1 r → r ∈ Set.range ι ∧ ∀ t : Fin (k - 1), tail t ∈ Set.range ι := by
      intro r tail htail
      obtain ⟨⟨e, heG⟩, he⟩ := (mem_edgeSet_powerHypergraph_iff G k _).mp (hvalid r tail htail)
      have heH : e ∈ H.1.edgeSet := by
        rw [← hedge_eq, mem_tupleSupportSubgraph_edgeSet]
        exact ⟨heG, r, tail, htail, he.symm⟩
      have hsub_range : powerHyperedge G k ⟨e, heG⟩ ⊆ Set.range ι := by
        induction e using Sym2.ind with
        | _ u v =>
          have huv : H.1.Adj u v := H.1.mem_edgeSet.mp heH
          let e₀ : H.1.coe.edgeSet :=
            ⟨s(⟨u, H.1.edge_vert huv⟩, ⟨v, H.1.edge_vert huv.symm⟩), huv⟩
          have himg := powerVertEmbed_image_hyperedge H.1 k e₀
          intro x hx
          have hx' : x ∈ ι '' powerHyperedge H.1.coe k e₀ := by
            rw [himg]; exact hx
          rcases hx' with ⟨y, _, rfl⟩
          exact ⟨y, rfl⟩
      refine ⟨hsub_range (he ▸ ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply]⟩), fun t ↦
        hsub_range (he ▸ ⟨⟨t.1 + 1, by omega⟩, by simp [Hypermatrix.rootedIdx_apply]⟩)⟩
    let pull : Hypermatrix.RootedTupleFamily (PowerVert H.1.coe k) k d :=
      ⟨fun y ↦ (L.1 (ι y)).attach.map fun ⟨tail, htail⟩ ↦
        fun t ↦ Classical.choose ((hmem_range (ι y) tail htail).2 t), by
        have hlen : ∀ y : PowerVert H.1.coe k,
            ((L.1 (ι y)).attach.map fun ⟨tail, htail⟩ ↦
              fun t ↦ Classical.choose ((hmem_range (ι y) tail htail).2 t)).length =
            (L.1 (ι y)).length := fun y ↦ by simp
        simp_rw [hlen]
        rw [← Finset.sum_map Finset.univ ι (fun x ↦ (L.1 x).length)]
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · exact L.2
        · intro x _ hnot
          by_contra hne
          obtain ⟨tail, htail⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
          obtain ⟨y, hy⟩ := (hmem_range x tail htail).1
          exact hnot (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hy⟩)⟩
    have hpush_pull : push pull = L := by
      apply Subtype.ext; funext x
      dsimp only [push, pull]
      split_ifs with hx
      · have hch := Classical.choose_spec hx
        rw [hch, List.map_map]
        have hcomp : ((L.1 x).attach.map
            ((ι ∘ ·) ∘ fun p : { tail // tail ∈ L.1 x } ↦
              fun t ↦ Classical.choose ((hmem_range x p.1 p.2).2 t))) =
            (L.1 x).attach.map Subtype.val := by
          refine List.map_congr_left fun ⟨tail, htail⟩ _ ↦ funext fun t ↦ ?_
          exact Classical.choose_spec ((hmem_range x tail htail).2 t)
        rw [hcomp]
        simp
      · symm; rw [List.eq_nil_iff_length_eq_zero]
        by_contra hne
        obtain ⟨tail, htail⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
        exact hx (hmem_range x tail htail).1
    refine ⟨pull, ?_, hpush_pull⟩
    refine Finset.mem_filter.mpr ⟨(mem_coveringRootedFamilies_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro y tail₀ htail₀
      obtain ⟨⟨tail, htail⟩, _, rfl⟩ := List.mem_map.mp htail₀
      obtain ⟨⟨e, heG⟩, he⟩ := (mem_edgeSet_powerHypergraph_iff G k _).mp (hvalid (ι y) tail htail)
      have heH : e ∈ H.1.edgeSet := by
        rw [← hedge_eq, mem_tupleSupportSubgraph_edgeSet]
        exact ⟨heG, ι y, tail, htail, he.symm⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.1.Adj u v := H.1.mem_edgeSet.mp heH
        let e₀ : H.1.coe.edgeSet :=
          ⟨s(⟨u, H.1.edge_vert huv⟩, ⟨v, H.1.edge_vert huv.symm⟩), huv⟩
        rw [mem_edgeSet_powerHypergraph_iff]
        refine ⟨e₀, ?_⟩
        apply Set.image_injective.mpr ι.injective
        rw [powerVertEmbed_image_hyperedge H.1 k e₀, ← hpush_range]
        have hcomp : ι ∘ (fun t ↦ Classical.choose ((hmem_range (ι y) tail htail).2 t)) = tail :=
          funext fun t ↦ Classical.choose_spec ((hmem_range (ι y) tail htail).2 t)
        rw [hcomp]
        have hsub_e : (⟨Sym2.map Subtype.val e₀.1, G.mem_edgeSet.mpr (H.1.adj_sub huv)⟩ :
            G.edgeSet) = ⟨s(u, v), heG⟩ := Subtype.ext rfl
        exact (congrArg (powerHyperedge G k) hsub_e).trans he
    · intro s hs
      obtain ⟨e₀, rfl⟩ := (mem_edgeSet_powerHypergraph_iff H.1.coe k s).mp hs
      have heH : Sym2.map Subtype.val e₀.1 ∈ H.1.edgeSet := by
        rcases e₀ with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with
        | _ u v => exact H.1.mem_edgeSet.mpr (H.1.coe.mem_edgeSet.mp he₀)
      rw [← hedge_eq, mem_tupleSupportSubgraph_edgeSet] at heH
      rcases heH with ⟨heG, r, tail, htail, hrange⟩
      obtain ⟨y, rfl⟩ := (hmem_range r tail htail).1
      refine ⟨y, fun t ↦ Classical.choose ((hmem_range (ι y) tail htail).2 t), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨⟨tail, htail⟩, List.mem_attach _ _, rfl⟩
      · apply Set.image_injective.mpr ι.injective
        rw [← hpush_range, powerVertEmbed_image_hyperedge H.1 k e₀]
        have hcomp : ι ∘ (fun t ↦ Classical.choose ((hmem_range (ι y) tail htail).2 t)) = tail :=
          funext fun t ↦ Classical.choose_spec ((hmem_range (ι y) tail htail).2 t)
        rw [hcomp, hrange]
    · rw [← hpush_walk, hpush_pull]; exact hwalk
  · intro L _
    have hb : Hypermatrix.rootedTupleArcFactProd (push L) =
        Hypermatrix.rootedTupleArcFactProd L := by
      rw [Hypermatrix.rootedTupleArcFactProd_def, Hypermatrix.rootedTupleArcFactProd_def]
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ι))]
      · rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun y₁ _ ↦ ?_
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ι))]
        · rw [Finset.prod_map]
          exact Finset.prod_congr rfl fun y₂ _ ↦ by rw [hpush_at]
        · intro x₂ _ hnot
          have h0 : Hypermatrix.rootedTupleArcMult (push L) (ι y₁) x₂ = 0 := by
            by_contra hne
            obtain ⟨_, y₂, hy₂⟩ := hpush_supp L (ι y₁) x₂ (Nat.pos_of_ne_zero hne)
            exact hnot (Finset.mem_map.mpr ⟨y₂, Finset.mem_univ _, hy₂⟩)
          simp [h0]
      · intro x₁ _ hnot
        refine Finset.prod_eq_one fun x₂ _ ↦ ?_
        have h0 : Hypermatrix.rootedTupleArcMult (push L) x₁ x₂ = 0 := by
          by_contra hne
          obtain ⟨y₁, hy₁⟩ := (hpush_supp L x₁ x₂ (Nat.pos_of_ne_zero hne)).1
          exact hnot (Finset.mem_map.mpr ⟨y₁, Finset.mem_univ _, hy₁⟩)
        simp [h0]
    have hc : Hypermatrix.rootedTupleOutdegFactProd (push L) =
        Hypermatrix.rootedTupleOutdegFactProd L := by
      rw [Hypermatrix.rootedTupleOutdegFactProd_def, Hypermatrix.rootedTupleOutdegFactProd_def]
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ι))]
      · rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun y₁ _ ↦ ?_
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
        · rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun y₂ _ ↦ hpush_at L y₁ y₂
        · intro x₂ _ hnot
          by_contra hne
          obtain ⟨_, y₂, hy₂⟩ := hpush_supp L (ι y₁) x₂ (Nat.pos_of_ne_zero hne)
          exact hnot (Finset.mem_map.mpr ⟨y₂, Finset.mem_univ _, hy₂⟩)
      · intro x₁ _ hnot
        have hsum0 : ∑ x₂ : PowerVert G k, Hypermatrix.rootedTupleArcMult (push L) x₁ x₂ = 0 := by
          refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
          by_contra hne
          obtain ⟨y₁, hy₁⟩ := (hpush_supp L x₁ x₂ (Nat.pos_of_ne_zero hne)).1
          exact hnot (Finset.mem_map.mpr ⟨y₁, Finset.mem_univ _, hy₁⟩)
        simp [hsum0]
    rw [hb, hc, hpush_walk]

end Papers.arxiv_2302_10496
