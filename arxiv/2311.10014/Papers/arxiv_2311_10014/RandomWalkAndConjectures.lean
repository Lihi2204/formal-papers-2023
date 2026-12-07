/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Elad Tzalik, "On the Number
   of Shortest Paths in Graphs", arXiv:2311.10014, https://arxiv.org/abs/2311.10014. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10014.Defs
public import PaperLib.AlgebraicTopology.LatticeHomology.CubicalChain
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

import Mathlib.Combinatorics.SimpleGraph.Metric
import Papers.arxiv_2311_10014.EntropyBound

/-!
# Random Walk Transition Bounds and Higher-Dimensional Minimal-Filling Conjectures

Formalizes the random-walk comment and the two higher-dimensional minimal-filling problems from
`arXiv:2311.10014` (*On the Number of Shortest Paths in Graphs* by Benjamini and Tzalik):
1. A 6-vertex simple-random-walk counterexample (`srwCounterexampleGraph`,
   `srwCounterexampleMatrix`) exceeding `(1 / 2) ^ (3 - 1)` at `t = 3`, and the repaired bound for
   symmetric substochastic matrices (`symmetric_substochastic_pow_le`,
   `symmetric_stochastic_pow_le`).
2. Simplicial `𝔽₂`-minimal fillings (`cofaceBoundedDegree`, `isSimplicialCycle`,
   `IrreducibleSimplicialCycle`, `minFillingSize`, `minimalFillings`, `MinimalFillingsConjecture`)
   and the `d = 1` theorem (`minimalFillings_dim_one_le`, `minimalFillingsConjecture_one`).
3. Cubical Bernoulli minimal fillings in `ℤ³` (`TwoCubeZ3`, `OneCubeZ3`, `cubicalBoundary2Z3`,
   `squareBoundaryCycle`, `bernoulliCubeMeasure`, `weightedFillingSize`,
   `minimalWeightedFillings`, `CubicalMinimalFillingsQuestion`), plus exact all-`1` and
   zero-weight unit-cube witnesses.
-/

public section

namespace Papers.arxiv_2311_10014

open scoped BigOperators Graph Sym2
open Graph MeasureTheory ProbabilityTheory Set

universe u

/-! ### 1. Random Walk on Graphs -/

section RandomWalkCounterexample

/-- Boolean adjacency for the 6-vertex counterexample graph (`0`--`1`--`{2,3,4}`--`5`). -/
def srwCounterexampleAdj (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && (v == 2 || v == 3 || v == 4)) || ((u == 2 || u == 3 || u == 4) && v == 1) ||
  (u == 5 && (v == 2 || v == 3 || v == 4)) || ((u == 2 || u == 3 || u == 4) && v == 5)

/-- Definitional unfolding of `srwCounterexampleAdj`. -/
theorem srwCounterexampleAdj_def (u v : Fin 6) : srwCounterexampleAdj u v =
    ((u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && (v == 2 || v == 3 || v == 4)) ||
    ((u == 2 || u == 3 || u == 4) && v == 1) || (u == 5 && (v == 2 || v == 3 || v == 4)) ||
    ((u == 2 || u == 3 || u == 4) && v == 5)) := (rfl)

/-- The 6-vertex simple graph on which simple random walk exceeds
`(1 / 2) ^ (t - 1)` at `t = 3`. -/
def srwCounterexampleGraph : SimpleGraph (Fin 6) where
  Adj u v := srwCounterexampleAdj u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Definitional unfolding of `srwCounterexampleGraph.Adj`. -/
@[simp] theorem srwCounterexampleGraph_adj_iff (u v : Fin 6) :
    srwCounterexampleGraph.Adj u v ↔ srwCounterexampleAdj u v = true := Iff.rfl

/-- Decidability of adjacency in `srwCounterexampleGraph`. -/
instance instDecidableRelSrwCounterexampleGraphAdj : DecidableRel srwCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (srwCounterexampleAdj u v = true))

/-- Transition matrix of the degree-normalized simple random walk on `srwCounterexampleGraph`. -/
noncomputable def srwCounterexampleMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  fun u v ↦ if srwCounterexampleGraph.Adj u v
    then 1 / (srwCounterexampleGraph.degree u : ℝ) else 0

/-- Definitional unfolding of `srwCounterexampleMatrix`. -/
theorem srwCounterexampleMatrix_def : srwCounterexampleMatrix = fun u v ↦
    if srwCounterexampleGraph.Adj u v then 1 / (srwCounterexampleGraph.degree u : ℝ) else 0 :=
  (rfl)

/-- Entrywise evaluation of `srwCounterexampleMatrix`. -/
@[simp] theorem srwCounterexampleMatrix_apply (u v : Fin 6) : srwCounterexampleMatrix u v =
    if srwCounterexampleGraph.Adj u v then 1 / (srwCounterexampleGraph.degree u : ℝ) else 0 :=
  (rfl)

private lemma srwCounterexampleGraph_degrees :
    srwCounterexampleGraph.degree 0 = 1 ∧ srwCounterexampleGraph.degree 1 = 4 ∧
    srwCounterexampleGraph.degree 2 = 2 ∧ srwCounterexampleGraph.degree 3 = 2 ∧
    srwCounterexampleGraph.degree 4 = 2 ∧ srwCounterexampleGraph.degree 5 = 3 := by decide

/-- The simple-random-walk transition matrix `srwCounterexampleMatrix` is row-stochastic. -/
theorem isStochasticMatrix_srwCounterexampleMatrix :
    IsStochasticMatrix srwCounterexampleMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun u v ↦ by rw [srwCounterexampleMatrix_apply]; split_ifs <;> positivity, fun u ↦ ?_⟩
  simp_rw [srwCounterexampleMatrix_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter (srwCounterexampleGraph.Adj u)).card =
      srwCounterexampleGraph.degree u from by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext v
        simp [SimpleGraph.mem_neighborFinset]]
  exact mul_one_div_cancel (Nat.cast_pos.mpr (by revert u; decide)).ne'

/-- In `0` steps, the walk on `srwCounterexampleGraph` cannot go from `0` to `5`. -/
theorem srwCounterexampleMatrix_pow_zero :
    (srwCounterexampleMatrix ^ 0) 0 5 = 0 := by simp

/-- In `1` step, the walk on `srwCounterexampleGraph` cannot go from `0` to `5`. -/
@[simp] theorem srwCounterexampleMatrix_pow_one : (srwCounterexampleMatrix ^ 1) 0 5 = 0 := by
  rw [pow_one, srwCounterexampleMatrix_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

/-- In `2` steps, the walk on `srwCounterexampleGraph` cannot go from `0` to `5`. -/
@[simp] theorem srwCounterexampleMatrix_pow_two : (srwCounterexampleMatrix ^ 2) 0 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := srwCounterexampleGraph_degrees
  rw [sq, Matrix.mul_apply, Fin.sum_univ_six]; simp only [srwCounterexampleMatrix_apply,
    srwCounterexampleGraph_adj_iff, srwCounterexampleAdj, h0, h1, h2, h3, h4, h5]; norm_num

/-- For every `k < 3`, the `k`-step transition probability from `0` to `5` is `0`. -/
theorem srwCounterexampleMatrix_pow_lt_three {k : ℕ} (hk : k < 3) :
    (srwCounterexampleMatrix ^ k) 0 5 = 0 := by interval_cases k <;> simp

/-- At the minimal hitting time `t = 3`, `(srwCounterexampleMatrix ^ 3) 0 5 = 3 / 8`. -/
theorem srwCounterexampleMatrix_pow_three : (srwCounterexampleMatrix ^ 3) 0 5 = 3 / 8 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := srwCounterexampleGraph_degrees
  rw [pow_succ, sq]; simp only [Matrix.mul_apply, Fin.sum_univ_six, srwCounterexampleMatrix_apply,
    srwCounterexampleGraph_adj_iff, srwCounterexampleAdj, h0, h1, h2, h3, h4, h5]; norm_num

/-- Simple random walk on `srwCounterexampleGraph` exceeds `(1 / 2) ^ (3 - 1)` at `t = 3`. -/
theorem srwCounterexample_gt_bound :
    (1 / 2 : ℝ) ^ (3 - 1) < (srwCounterexampleMatrix ^ 3) 0 5 := by
  rw [srwCounterexampleMatrix_pow_three]; norm_num

end RandomWalkCounterexample

section SymmetricSubstochasticBound

private noncomputable def offDiagMatrix {V : Type u} [DecidableEq V] (P : Matrix V V ℝ) :
    Matrix V V ℝ := fun u v ↦ if u = v then 0 else P u v
private def matReachableIn {V : Type u} (P : Matrix V V ℝ) : ℕ → V → V → Prop
  | 0, a, b => a = b | k + 1, a, b => ∃ z : V, 0 < P a z ∧ matReachableIn P k z b
private lemma matReachableIn_trans {V : Type u} {P : Matrix V V ℝ} : ∀ {i j : ℕ} {a b c : V},
    matReachableIn P i a b → matReachableIn P j b c → matReachableIn P (i + j) a c
  | 0, _, _, _, _, rfl, hbc => by simpa using hbc
  | i + 1, _, _, _, _, ⟨z, haz, hzb⟩, hbc =>
    Nat.succ_add i _ ▸ ⟨z, haz, matReachableIn_trans hzb hbc⟩
private lemma pow_nonneg_of_nonneg {V : Type u} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hnn : ∀ u v, 0 ≤ P u v) : ∀ (k : ℕ) (u v : V), 0 ≤ (P ^ k) u v
  | 0, _, _ => by simp [Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, u, v => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hnn u z) (pow_nonneg_of_nonneg hnn k z v)
private lemma pow_pos_iff_matReachableIn {V : Type u} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hnn : ∀ u v, 0 ≤ P u v) :
    ∀ (k : ℕ) (a b : V), 0 < (P ^ k) a b ↔ matReachableIn P k a b
  | 0, a, b => by simp only [pow_zero, Matrix.one_apply, matReachableIn]; split_ifs <;> simp_all
  | k + 1, a, b => by
    rw [pow_succ', Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      fun z _ ↦ mul_nonneg (hnn a z) (pow_nonneg_of_nonneg hnn k z b)]
    exact ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, pos_of_mul_pos_left hz (pow_nonneg_of_nonneg hnn k z b),
        (pow_pos_iff_matReachableIn hnn k z b).mp (pos_of_mul_pos_right hz (hnn a z))⟩,
      fun ⟨z, hp1, hr⟩ ↦ ⟨z, Finset.mem_univ z,
        mul_pos hp1 ((pow_pos_iff_matReachableIn hnn k z b).mpr hr)⟩⟩
private lemma offDiagMatrix_pow_eq_of_min {V : Type u} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hnn : ∀ u v, 0 ≤ P u v) {x y : V} {t : ℕ}
    (hmin : ∀ k < t, (P ^ k) x y = 0) : ∀ (j i : ℕ) (a : V),
      i + j ≤ t → matReachableIn P i x a → (offDiagMatrix P ^ j) a y = (P ^ j) a y
  | 0, _, _, _, _ => rfl
  | j + 1, i, a, hij, hxa => by
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases eq_or_ne z a with rfl | hza
    · have hpy : (P ^ j) z y = 0 := by_contra fun hne ↦ ((pow_pos_iff_matReachableIn hnn (i + j)
          x y).mpr (matReachableIn_trans hxa ((pow_pos_iff_matReachableIn hnn j z y).mp
            (lt_of_le_of_ne (pow_nonneg_of_nonneg hnn j z y) (Ne.symm hne))))).ne'
          (hmin (i + j) (by omega))
      simp [offDiagMatrix, hpy]
    · simp only [offDiagMatrix, Ne.symm hza, ↓reduceIte]
      by_cases hpaz : P a z = 0; · simp [hpaz]
      · rw [offDiagMatrix_pow_eq_of_min hnn hmin j (i + 1) z (by omega)
          (matReachableIn_trans hxa ⟨z, lt_of_le_of_ne (hnn a z) (Ne.symm hpaz), rfl⟩)]
private noncomputable def approxCount {V : Type u} [DecidableEq V] (P : Matrix V V ℝ)
    (Δ : ℕ) (u v : V) : ℕ := if u = v then 0 else ⌊(Δ : ℝ) * P u v⌋₊
private lemma approxCount_symm {V : Type u} [DecidableEq V] {P : Matrix V V ℝ} (hsymm : P.IsSymm)
    (Δ : ℕ) (u v : V) : approxCount P Δ u v = approxCount P Δ v u := by
  dsimp only [approxCount]; by_cases h : u = v <;> simp [h, Ne.symm, hsymm.apply u v]
private noncomputable def approxGraph {V : Type u} [DecidableEq V] {P : Matrix V V ℝ}
    (hsymm : P.IsSymm) (Δ : ℕ) :
    Graph V (Σ p : Sym2 V, Fin (Sym2.lift ⟨approxCount P Δ, approxCount_symm hsymm Δ⟩ p)) where
  vertexSet := Set.univ; edgeSet := Set.univ; IsLink e a b := e.1 = s(a, b)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (Sym2.eq_iff.mp (h1.symm.trans h2)).imp And.left And.left
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e.1, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial
private lemma approxGraph_eDegree_le {V : Type u} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hnn : ∀ u v, 0 ≤ P u v) (hsymm : P.IsSymm) (hsub : ∀ u, ∑ v, P u v ≤ 1) (Δ : ℕ) (u : V) :
    (approxGraph hsymm Δ).eDegree u ≤ (Δ : ℕ∞) := by
  classical
  have hno_loop : (approxGraph hsymm Δ).loopSet u = ∅ := Set.eq_empty_of_forall_notMem
    fun ⟨p, r⟩ hl ↦ by
      rw [Graph.mem_loopSet] at hl; change p = s(u, u) at hl; subst hl
      have := r.isLt; simp [approxCount] at this
  rw [Graph.eDegree_eq_encard_sdiff_add_two_mul, hno_loop, Set.sdiff_empty, Set.encard_empty,
    mul_zero, add_zero]
  let φ : (Σ v : V, Fin (approxCount P Δ u v)) →
      Σ p : Sym2 V, Fin (Sym2.lift ⟨approxCount P Δ, approxCount_symm hsymm Δ⟩ p) :=
    fun ⟨v, r⟩ ↦ ⟨s(u, v), r⟩
  have hsub_img : (approxGraph hsymm Δ).incidenceSet u ⊆ ↑(Finset.univ.image φ) := by
    rintro ⟨p, r⟩ hinc; obtain ⟨v, hl⟩ := ((approxGraph hsymm Δ).mem_incidenceSet u _).mp hinc
    change p = s(u, v) at hl; subst hl
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨v, r⟩, Finset.mem_univ _, rfl⟩)
  refine (Set.encard_mono hsub_img).trans ((Set.encard_coe_eq_coe_finsetCard _).trans_le
    (Nat.cast_le.mpr (Finset.card_image_le.trans ((Nat.cast_le (α := ℝ)).mp ?_))))
  simp only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  calc ∑ v : V, (approxCount P Δ u v : ℝ)
      ≤ ∑ v : V, (Δ : ℝ) * P u v := Finset.sum_le_sum fun v _ ↦ by
        dsimp only [approxCount]; split_ifs
        · rw [Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg Δ) (hnn u v)
        · exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg Δ) (hnn u v))
    _ = (Δ : ℝ) * ∑ v : V, P u v := (Finset.mul_sum _ _ _).symm
    _ ≤ (Δ : ℝ) := by nlinarith [hsub u, Nat.cast_nonneg (α := ℝ) Δ]
private lemma approxGraph_walk_length_ncard {V : Type u} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hsymm : P.IsSymm) (Δ : ℕ) : ∀ (k : ℕ) (a b : V),
    ({p : (approxGraph hsymm Δ).Walk a b | p.length = k}).ncard =
      ((Matrix.of (approxCount P Δ)) ^ k) a b
  | 0, a, b => by
    rcases eq_or_ne a b with rfl | hab
    · rw [show {p : (approxGraph hsymm Δ).Walk a a | p.length = 0} = {.nil} from Set.ext fun p ↦
        by cases p <;> simp, Set.ncard_singleton, pow_zero, Matrix.one_apply_eq]
    · rw [show {p : (approxGraph hsymm Δ).Walk a b | p.length = 0} = ∅ from
        Set.eq_empty_of_forall_notMem fun p hp ↦ hab (Walk.eq_of_length_eq_zero hp),
        Set.ncard_empty, pow_zero, Matrix.one_apply_ne hab]
  | k + 1, a, b => by
    let G := approxGraph hsymm Δ
    have heq : {p : G.Walk a b | p.length = k + 1} ≃
        Σ z : V, Fin (approxCount P Δ a z) × {q : G.Walk z b | q.length = k} :=
      { toFun := fun ⟨p, hp⟩ ↦ match p, hp with
          | .nil, hp => absurd hp (by simp)
          | .cons e h q, hp => ⟨_, e.2.cast (by rw [show e.1 = s(a, _) from h]; rfl),
              ⟨q, Nat.add_right_cancel (m := 1) ((Walk.length_cons e h q).symm.trans hp)⟩⟩
        invFun := fun ⟨z, r, q, hq⟩ ↦
          ⟨.cons ⟨s(a, z), r⟩ rfl q, (Walk.length_cons _ rfl q).trans (congrArg (· + 1) hq)⟩
        left_inv := fun ⟨p, hp⟩ ↦ by
          rcases p with _ | @⟨_, z, _, ⟨p0, r0⟩, h, q⟩
          · simp at hp
          · change p0 = s(a, z) at h; subst h; rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have _ : ∀ z : V, Finite {q : G.Walk z b | q.length = k} :=
      fun z ↦ G.finite_walk_length_eq (fun _ _ ↦ Set.toFinite _) (Set.mem_univ z) b k
    rw [← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_sigma, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [Nat.card_prod, Nat.card_fin,
      Nat.card_coe_set_eq, approxGraph_walk_length_ncard hsymm Δ k z b, Matrix.of_apply]
private lemma approxGraph_no_short_walk {V : Type u} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hnn : ∀ u v, 0 ≤ P u v) (hsymm : P.IsSymm) (Δ : ℕ) {x y : V} {t : ℕ}
    (hmin : ∀ k < t, (P ^ k) x y = 0) {k : ℕ} (hk : k < t)
    (p : (approxGraph hsymm Δ).Walk x y) (hlen : p.length = k) : False := by
  have hreach : ∀ {a b : V} (q : (approxGraph hsymm Δ).Walk a b), matReachableIn P q.length a b :=
    fun q ↦ by
      induction q with
      | nil => rw [Walk.length_nil]; exact rfl
      | @cons a z b e h q ih =>
        rw [Walk.length_cons]
        have hp : 0 < approxCount P Δ a z :=
          Fin.pos (e.2.cast (by rw [show e.1 = s(a, z) from h]; rfl))
        have hne : a ≠ z := fun heq ↦ by subst heq; simp [approxCount] at hp
        exact ⟨z, pos_of_mul_pos_right (Nat.pos_of_floor_pos
          (by simpa [approxCount, hne] using hp)) (Nat.cast_nonneg Δ), ih⟩
  exact ((pow_pos_iff_matReachableIn hnn k x y).mpr (hlen ▸ hreach p)).ne' (hmin k hk)
private lemma matrix_pow_diff_le {V : Type u} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hBnn : ∀ u v, 0 ≤ B u v)
    (hBA : ∀ u v, B u v ≤ A u v) (hdiff : ∀ u v, A u v - B u v ≤ ε)
    (hAsub : ∀ u, ∑ v, A u v ≤ 1) (hBcol : ∀ v, ∑ u, B u v ≤ 1) :
    ∀ (k : ℕ) (u v : V), (B ^ k) u v ≤ (A ^ k) u v ∧ (A ^ k) u v - (B ^ k) u v ≤ (k : ℝ) * ε
  | 0, _, _ => by simp
  | k + 1, u, v => by
    have hAnn : ∀ a b, 0 ≤ A a b := fun a b ↦ (hBnn a b).trans (hBA a b)
    have hrow : ∀ j w, ∑ z, (A ^ j) w z ≤ 1 := fun j ↦ by
      induction j with
      | zero => intro w; simp [Matrix.one_apply]
      | succ j ih =>
        intro w; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm).trans_le
          ((Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z) (hAnn w z)).trans
            (by simpa using hAsub w))
    have hmul := matrix_pow_diff_le hε hBnn hBA hdiff hAsub hBcol k u
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine ⟨Finset.sum_le_sum fun w _ ↦ mul_le_mul (hmul w).1 (hBA w v)
      (hBnn w v) (pow_nonneg_of_nonneg hAnn k u w), ?_⟩
    rw [← Finset.sum_sub_distrib]
    simp_rw [show ∀ w : V, (A ^ k) u w * A w v - (B ^ k) u w * B w v =
      (A ^ k) u w * (A w v - B w v) + ((A ^ k) u w - (B ^ k) u w) * B w v from fun _ ↦ by ring,
      Finset.sum_add_distrib]
    have hs1 : ∑ w, (A ^ k) u w * (A w v - B w v) ≤ ε := (Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (hdiff w v) (pow_nonneg_of_nonneg hAnn k u w)).trans
      (by rw [← Finset.sum_mul]; nlinarith [hrow k u])
    have hs2 : ∑ w, ((A ^ k) u w - (B ^ k) u w) * B w v ≤ (k : ℝ) * ε :=
      (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hmul w).2 (hBnn w v)).trans
        (by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) (hBcol v))
    push_cast; linarith
private lemma natCast_matrix_pow_div {V : Type u} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℕ) (Δ : ℕ) : ∀ (k : ℕ) (u v : V),
    ((Matrix.of fun a b ↦ (M a b : ℝ) / (Δ : ℝ)) ^ k) u v = (((M ^ k) u v : ℕ) : ℝ) / (Δ : ℝ) ^ k
  | 0, _, _ => by simp only [pow_zero, div_one, Matrix.one_apply]; split_ifs <;> simp
  | k + 1, u, v => by
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [Matrix.of_apply, natCast_matrix_pow_div M Δ k w v, Nat.cast_mul, pow_succ']; ring

/-- **Symmetric substochastic random-walk bound**: if `P` is a symmetric nonnegative substochastic
matrix on a finite state space `V`, `1 ≤ t`, and `(P ^ k) x y = 0` for all `k < t`, then
`(P ^ t) x y ≤ (1 / 2) ^ (t - 1)`. -/
theorem symmetric_substochastic_pow_le {V : Type u} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hnn : ∀ u v, 0 ≤ P u v) (hsymm : P.IsSymm)
    (hsub : ∀ u, ∑ v, P u v ≤ 1) (x y : V) {t : ℕ} (ht : 1 ≤ t)
    (hmin : ∀ k < t, (P ^ k) x y = 0) : (P ^ t) x y ≤ (1 / 2 : ℝ) ^ (t - 1) := by
  let A := offDiagMatrix P; rw [(offDiagMatrix_pow_eq_of_min hnn hmin t 0 x (by omega) rfl).symm]
  have hAsub (u : V) : ∑ v, A u v ≤ 1 := (Finset.sum_le_sum fun v _ ↦ by
    dsimp only [A, offDiagMatrix]; split_ifs <;> [exact hnn u v; exact le_rfl]).trans (hsub u)
  have hbound_Δ (Δ : ℕ) (hΔ : 1 ≤ Δ) : (A ^ t) x y ≤ (1 / 2 : ℝ) ^ (t - 1) + (t : ℝ) / Δ := by
    have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
    let M : Matrix V V ℕ := Matrix.of (approxCount P Δ)
    let B : Matrix V V ℝ := Matrix.of fun u v ↦ (M u v : ℝ) / Δ
    have hBA (u v) : B u v ≤ A u v := by
      simp only [B, M, Matrix.of_apply, A, offDiagMatrix, approxCount]; split_ifs
      · simp
      · exact (div_le_iff₀ hΔpos).mpr
          (by linarith [Nat.floor_le (mul_nonneg hΔpos.le (hnn u v))])
    have hdiff (u v) : A u v - B u v ≤ 1 / (Δ : ℝ) := by
      simp only [B, M, Matrix.of_apply, A, offDiagMatrix, approxCount]; by_cases h : u = v
      · simp only [h, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero]; positivity
      · simp only [h, ↓reduceIte]; rw [le_div_iff₀ hΔpos]
        have hmul : (P u v - (⌊(Δ : ℝ) * P u v⌋₊ : ℝ) / Δ) * Δ =
            (Δ : ℝ) * P u v - ⌊(Δ : ℝ) * P u v⌋₊ := by field_simp
        linarith [(Nat.lt_floor_add_one ((Δ : ℝ) * P u v)).le]
    have hBcol (v) : ∑ u, B u v ≤ 1 := (Finset.sum_congr rfl fun u _ ↦ by
      simp only [B, M, Matrix.of_apply, approxCount_symm hsymm Δ u v]).trans_le
      ((Finset.sum_le_sum fun u _ ↦ hBA v u).trans (hAsub v))
    have htele := (matrix_pow_diff_le (by positivity : (0 : ℝ) ≤ 1 / Δ)
      (fun u v ↦ by simp only [B, Matrix.of_apply]; positivity) hBA hdiff hAsub hBcol t x y).2
    have hBpow : (B ^ t) x y ≤ (1 / 2 : ℝ) ^ (t - 1) := by
      rw [natCast_matrix_pow_div M Δ t x y, ← approxGraph_walk_length_ncard hsymm Δ t x y]
      let G := approxGraph hsymm Δ; by_cases hne : ({p : G.Walk x y | p.length = t}).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have hed : G.edist x y = (t : ℕ∞) := le_antisymm
          ((hp₀ : p₀.length = t) ▸ G.edist_le (Set.mem_univ x) p₀) (by
            rw [G.edist_eq_sInf (Set.mem_univ x)]
            exact le_csInf ⟨(p₀.length : ℕ∞), p₀, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ Nat.cast_le.mpr
              (not_lt.mp fun hlt ↦ approxGraph_no_short_walk hnn hsymm Δ hmin hlt q rfl))
        have hdist : G.dist x y = t := by rw [G.dist_def, hed, ENat.toNat_natCast]
        have habs := counting_shortest_paths_abstract G Δ
          (fun v _ ↦ approxGraph_eDegree_le hnn hsymm hsub Δ v) x y
        rw [hdist, abstractBound_def] at habs
        calc (({p : G.Walk x y | p.length = t}).ncard : ℝ) / (Δ : ℝ) ^ t
            ≤ (shortestPathCount G x y : ℝ) / (Δ : ℝ) ^ t := by
              gcongr; rw [shortestPathCount_def]; exact Set.ncard_le_ncard
                (fun p hp ↦ mem_shortestPathSet_iff.mpr
                  ((Graph.Walk.isGeodesic_iff p).mpr ⟨Set.mem_univ x, hp.trans hdist.symm⟩))
                (finite_shortestPathSet G Δ
                  (fun v _ ↦ approxGraph_eDegree_le hnn hsymm hsub Δ v) x y)
          _ ≤ (2 * ((Δ : ℝ) / 2) ^ t) / (Δ : ℝ) ^ t :=
              div_le_div_of_nonneg_right habs (by positivity)
          _ = (1 / 2 : ℝ) ^ (t - 1) := by
              cases t with | zero => omega | succ m => simp [pow_succ, div_pow]; field_simp
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero, zero_div]
        positivity
    linarith [mul_one_div (t : ℝ) (Δ : ℝ)]
  by_contra hgt; push Not at hgt; set δ := (A ^ t) x y - (1 / 2 : ℝ) ^ (t - 1)
  have hδ : 0 < δ := sub_pos.mpr hgt; obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  have hlt : (t : ℝ) / (max 1 N : ℕ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (le_max_left 1 N))]
    nlinarith [(div_lt_iff₀ hδ).mp hN, Nat.cast_le (α := ℝ).mpr (le_max_right 1 N)]
  linarith [hbound_Δ (max 1 N) (le_max_left 1 N)]

/-- Specialization of `symmetric_substochastic_pow_le` to symmetric row-stochastic matrices. -/
theorem symmetric_stochastic_pow_le {V : Type u} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hstoch : IsStochasticMatrix P) (hsymm : P.IsSymm)
    (x y : V) {t : ℕ} (ht : 1 ≤ t) (hmin : ∀ k < t, (P ^ k) x y = 0) :
    (P ^ t) x y ≤ (1 / 2 : ℝ) ^ (t - 1) :=
  symmetric_substochastic_pow_le P hstoch.nonneg hsymm (fun u ↦ (hstoch.row_sum u).le) x y ht hmin

end SymmetricSubstochasticBound

/-! ### 2. Higher-Dimensional Simplicial Minimal Fillings -/

section SimplicialMinimalFillings

open AbstractSimplicialComplex (RealizationCell)
open TauCeti (OrderedSimplicialChain)

/-- Every `(d - 1)`-face (`|ρ| = d`) of `K` lies in at most `Δ` distinct `d`-faces of `K`. -/
def cofaceBoundedDegree {ι : Type u} (K : AbstractSimplicialComplex ι) (d Δ : ℕ) : Prop :=
  ∀ ρ ∈ K, ρ.card = d → (K.toPreAbstractSimplicialComplex.incidentFacets d ρ).encard ≤ (Δ : ℕ∞)

/-- Definitional unfolding of `cofaceBoundedDegree`. -/
theorem cofaceBoundedDegree_def {ι : Type u} (K : AbstractSimplicialComplex ι) (d Δ : ℕ) :
    cofaceBoundedDegree K d Δ ↔ ∀ ρ ∈ K, ρ.card = d →
      (K.toPreAbstractSimplicialComplex.incidentFacets d ρ).encard ≤ (Δ : ℕ∞) := Iff.rfl

/-- Simplicial `𝔽₂`-augmentation homomorphism summing `0`-chain coefficients. -/
noncomputable def simplicialAugmentation {ι : Type u}
    (K : AbstractSimplicialComplex ι) : OrderedSimplicialChain K (ZMod 2) 0 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun _ : RealizationCell K 0 ↦ (1 : ZMod 2))

/-- Definitional unfolding of `simplicialAugmentation`. -/
theorem simplicialAugmentation_def {ι : Type u}
    (K : AbstractSimplicialComplex ι) : simplicialAugmentation K =
      Finsupp.linearCombination (ZMod 2) (fun _ : RealizationCell K 0 ↦ (1 : ZMod 2)) := (rfl)

/-- Simplicial `𝔽₂`-boundary map `C_d(K; 𝔽₂) → C_{d-1}(K; 𝔽₂)` (zero in degree `0`). -/
noncomputable def simplicialBoundary {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) : (d : ℕ) →
    OrderedSimplicialChain K (ZMod 2) d →ₗ[ZMod 2] OrderedSimplicialChain K (ZMod 2) (d - 1)
  | 0 => 0
  | k + 1 => OrderedSimplicialChain.boundary (ZMod 2) k

/-- At `d = 0`, `simplicialBoundary` is zero. -/
@[simp] theorem simplicialBoundary_zero {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) : simplicialBoundary K 0 = 0 := (rfl)

/-- At `d = k + 1`, `simplicialBoundary` is
`TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k`. -/
@[simp] theorem simplicialBoundary_succ {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) :
    simplicialBoundary K (k + 1) = OrderedSimplicialChain.boundary (ZMod 2) k := (rfl)

/-- Predicate that `c ∈ C_n(K; 𝔽₂)` is a reduced simplicial `n`-cycle. -/
def isSimplicialCycle {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) :
    (n : ℕ) → OrderedSimplicialChain K (ZMod 2) n → Prop
  | 0, c => simplicialAugmentation K c = 0
  | k + 1, c => OrderedSimplicialChain.boundary (ZMod 2) k c = 0

/-- Characterization of `0`-cycles via `simplicialAugmentation`. -/
@[simp] theorem isSimplicialCycle_zero_iff {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (c : OrderedSimplicialChain K (ZMod 2) 0) :
    isSimplicialCycle K 0 c ↔ simplicialAugmentation K c = 0 := Iff.rfl

/-- Characterization of `(k + 1)`-cycles via `OrderedSimplicialChain.boundary`. -/
@[simp] theorem isSimplicialCycle_succ_iff {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) (c : OrderedSimplicialChain K (ZMod 2) (k + 1)) :
    isSimplicialCycle K (k + 1) c ↔ OrderedSimplicialChain.boundary (ZMod 2) k c = 0 := Iff.rfl

/-- A simplicial cycle `c ∈ Z_n(K; 𝔽₂)` is irreducible if it admits no decomposition `c = c₁ + c₂`
into two nonzero simplicial `n`-cycles of disjoint support. -/
def IrreducibleSimplicialCycle {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (n : ℕ) (c : OrderedSimplicialChain K (ZMod 2) n) : Prop :=
  isSimplicialCycle K n c ∧ ∀ c₁ c₂ : OrderedSimplicialChain K (ZMod 2) n,
    isSimplicialCycle K n c₁ → isSimplicialCycle K n c₂ →
    c = c₁ + c₂ → Disjoint c₁.support c₂.support → c₁ = 0 ∨ c₂ = 0

/-- Definitional unfolding of `IrreducibleSimplicialCycle`. -/
theorem irreducibleSimplicialCycle_def {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) (c : OrderedSimplicialChain K (ZMod 2) n) :
    IrreducibleSimplicialCycle K n c ↔ isSimplicialCycle K n c ∧
      ∀ c₁ c₂ : OrderedSimplicialChain K (ZMod 2) n, isSimplicialCycle K n c₁ →
        isSimplicialCycle K n c₂ → c = c₁ + c₂ → Disjoint c₁.support c₂.support →
        c₁ = 0 ∨ c₂ = 0 := Iff.rfl

/-- Minimum support size `m(cyc) = min { |supp(f)| : ∂f = cyc }` over `C_d(K; 𝔽₂)`. -/
noncomputable def minFillingSize {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (d : ℕ) (cyc : OrderedSimplicialChain K (ZMod 2) (d - 1)) : ℕ :=
  sInf {m : ℕ | ∃ f : OrderedSimplicialChain K (ZMod 2) d,
    simplicialBoundary K d f = cyc ∧ f.support.card = m}

/-- Definitional unfolding of `minFillingSize`. -/
theorem minFillingSize_def {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (d : ℕ) (cyc : OrderedSimplicialChain K (ZMod 2) (d - 1)) :
    minFillingSize K d cyc = sInf {m : ℕ | ∃ f : OrderedSimplicialChain K (ZMod 2) d,
      simplicialBoundary K d f = cyc ∧ f.support.card = m} := (rfl)

/-- The set of minimal `d`-chain fillings of `cyc` achieving `minFillingSize K d cyc`. -/
def minimalFillings {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (d : ℕ) (cyc : OrderedSimplicialChain K (ZMod 2) (d - 1)) :
    Set (OrderedSimplicialChain K (ZMod 2) d) :=
  {f : OrderedSimplicialChain K (ZMod 2) d |
    simplicialBoundary K d f = cyc ∧ f.support.card = minFillingSize K d cyc}

/-- Definitional unfolding of `minimalFillings`. -/
theorem minimalFillings_def {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (d : ℕ) (cyc : OrderedSimplicialChain K (ZMod 2) (d - 1)) :
    minimalFillings K d cyc = {f : OrderedSimplicialChain K (ZMod 2) d |
      simplicialBoundary K d f = cyc ∧ f.support.card = minFillingSize K d cyc} := (rfl)

/-- Membership in `minimalFillings K d cyc`. -/
@[simp] theorem mem_minimalFillings_iff {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} {cyc : OrderedSimplicialChain K (ZMod 2) (d - 1)}
    {f : OrderedSimplicialChain K (ZMod 2) d} :
    f ∈ minimalFillings K d cyc ↔
      simplicialBoundary K d f = cyc ∧ f.support.card = minFillingSize K d cyc := Iff.rfl

/-- **Higher-Dimensional Minimal Fillings Conjecture** (`arXiv:2311.10014`, Conjecture 5): for
`d ≥ 1`, there exist `0 < c < 1` and `C > 0` such that in every simplicial complex `K` of
`(d - 1)`-coface degree at most `Δ`, every fillable irreducible `(d - 1)`-cycle `cyc` over `𝔽₂`
has finitely many minimal fillings and at most `C * (c * Δ) ^ m(cyc)` of them. -/
def MinimalFillingsConjecture (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (Δ : ℕ)
      (cyc : OrderedSimplicialChain K (ZMod 2) (d - 1)),
      cofaceBoundedDegree K d Δ → IrreducibleSimplicialCycle K (d - 1) cyc →
      (∃ f : OrderedSimplicialChain K (ZMod 2) d, simplicialBoundary K d f = cyc) →
      (minimalFillings K d cyc).Finite ∧
        ((minimalFillings K d cyc).ncard : ℝ) ≤ C * (c * (Δ : ℝ)) ^ minFillingSize K d cyc

/-- Definitional unfolding of `MinimalFillingsConjecture`. -/
theorem minimalFillingsConjecture_def (d : ℕ) :
    MinimalFillingsConjecture.{u} d ↔ ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (Δ : ℕ)
        (cyc : OrderedSimplicialChain K (ZMod 2) (d - 1)),
        cofaceBoundedDegree K d Δ → IrreducibleSimplicialCycle K (d - 1) cyc →
        (∃ f : OrderedSimplicialChain K (ZMod 2) d, simplicialBoundary K d f = cyc) →
        (minimalFillings K d cyc).Finite ∧
          ((minimalFillings K d cyc).ncard : ℝ) ≤
            C * (c * (Δ : ℝ)) ^ minFillingSize K d cyc := Iff.rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a <;> [exact absurd rfl ha; rfl]
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
private lemma finsupp_zmod2_add_self {α : Type*} (f : α →₀ ZMod 2) : f + f = 0 := by
  ext a; exact zmod2_add_self (f a)
private lemma finsupp_zmod2_add_cancel {α : Type*} {a b c : α →₀ ZMod 2} (h : a + b = c) :
    a = c + b := by rw [← h, add_assoc, finsupp_zmod2_add_self, add_zero]
private lemma finsupp_zmod2_ext {α : Type*} {f g : α →₀ ZMod 2} (h : f.support = g.support) :
    f = g := by
  ext a; by_cases ha : a ∈ f.support
  · rw [zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp ha),
      zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp (h ▸ ha))]
  · rw [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp (h ▸ ha)]
private lemma finsupp_zmod2_support_add_of_subset {α : Type*} [DecidableEq α]
    {f g : α →₀ ZMod 2} (hsub : g.support ⊆ f.support) :
    (f + g).support = f.support \ g.support := by
  ext a; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_sdiff]
  by_cases hf : f a = 0
  · simp [hf, Finsupp.notMem_support_iff.mp fun h ↦ Finsupp.mem_support_iff.mp (hsub h) hf]
  · by_cases hg : g a = 0
    · simp [hf, hg]
    · rw [zmod2_eq_one_of_ne_zero hf, zmod2_eq_one_of_ne_zero hg,
        show (1 + 1 : ZMod 2) = 0 from rfl]; simp
private lemma support_single_add_single_zmod2 {α : Type*} [DecidableEq α] {u v : α}
    (huv : u ≠ v) : (Finsupp.single u (1 : ZMod 2) + Finsupp.single v 1).support = {u, v} := by
  ext w; by_cases hwu : w = u; · subst hwu; simp [huv.symm]
  by_cases hwv : w = v; · subst hwv; simp [huv]
  simp [hwu, hwv]
private lemma isSimplicialCycle_zero_iff_even_card {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (c : OrderedSimplicialChain K (ZMod 2) 0) :
    isSimplicialCycle K 0 c ↔ Even c.support.card := by
  rw [isSimplicialCycle_zero_iff, simplicialAugmentation_def, Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.sum_congr rfl fun v hv ↦ by
      rw [zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hv), one_smul],
    Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
private lemma vertex_inj {ι : Type u} {K : AbstractSimplicialComplex ι} {x y : ι}
    (h : RealizationCell.vertex K x = RealizationCell.vertex K y) : x = y := by
  simpa using congrArg (fun c : RealizationCell K 0 ↦ c.1.1) h

/-- Every nonzero irreducible `0`-cycle over `𝔽₂` is the sum of two distinct vertex `0`-cells. -/
theorem irreducibleSimplicialCycle_zero_ne_zero_iff {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (cyc : OrderedSimplicialChain K (ZMod 2) 0) :
    IrreducibleSimplicialCycle K 0 cyc ∧ cyc ≠ 0 ↔ ∃ x y : ι, x ≠ y ∧
      cyc = Finsupp.single (RealizationCell.vertex K x) 1 +
        Finsupp.single (RealizationCell.vertex K y) 1 := by
  constructor
  · rintro ⟨⟨hcyc, hirr⟩, hne⟩
    obtain ⟨k, hk⟩ := (isSimplicialCycle_zero_iff_even_card K cyc).mp hcyc
    have hpos : 0 < cyc.support.card := (Finsupp.support_nonempty_iff.mpr hne).card_pos
    have hcard2 : cyc.support.card = 2 := by
      by_contra hne2; obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hpos
      obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (show 0 < (cyc.support.erase v₁).card by
        rw [Finset.card_erase_of_mem hv₁]; omega)
      have hv₁₂ : v₁ ≠ v₂ := (Finset.mem_erase.mp hv₂).1.symm
      let c₁ := Finsupp.single v₁ (1 : ZMod 2) + Finsupp.single v₂ 1; let c₂ := cyc + c₁
      have hsupp₁ := support_single_add_single_zmod2 hv₁₂
      have hsub₁ : c₁.support ⊆ cyc.support := hsupp₁ ▸ Finset.insert_subset hv₁
        (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hv₂).2)
      have hsupp₂ := finsupp_zmod2_support_add_of_subset hsub₁
      have hc₂_card : c₂.support.card = k + k - 2 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hsub₁; dsimp only [c₂]
        rw [← hsupp₂, hsupp₁, Finset.card_pair hv₁₂, hk] at hadd; omega
      have hcyc₁ : isSimplicialCycle K 0 c₁ := by
        rw [isSimplicialCycle_zero_iff_even_card, hsupp₁, Finset.card_pair hv₁₂]; exact ⟨1, rfl⟩
      have hcyc₂ : isSimplicialCycle K 0 c₂ := by
        rw [isSimplicialCycle_zero_iff_even_card, hc₂_card]; exact ⟨k - 1, by omega⟩
      have heq : cyc = c₁ + c₂ :=
        (finsupp_zmod2_add_cancel (rfl : cyc + c₁ = c₂)).trans (add_comm c₂ c₁)
      rcases hirr c₁ c₂ hcyc₁ hcyc₂ heq (hsupp₂ ▸ disjoint_sdiff_self_right) with hc₁0 | hc₂0
      · have h := congrArg Finsupp.support hc₁0; rw [hsupp₁, Finsupp.support_zero] at h; simp at h
      · rw [hc₂0, Finsupp.support_zero, Finset.card_empty] at hc₂_card; omega
    obtain ⟨u, v, huv, hsupp⟩ := Finset.card_eq_two.mp hcard2
    refine ⟨u.vertexEmbedding 0, v.vertexEmbedding 0,
      fun heq ↦ huv (by rw [u.eq_vertex, v.eq_vertex, heq]), ?_⟩
    rw [← u.eq_vertex, ← v.eq_vertex]
    exact finsupp_zmod2_ext (hsupp.trans (support_single_add_single_zmod2 huv).symm)
  · rintro ⟨x, y, hxy, rfl⟩
    have hvxy : RealizationCell.vertex K x ≠ RealizationCell.vertex K y :=
      fun h ↦ hxy (vertex_inj h)
    have hsupp := support_single_add_single_zmod2 hvxy
    refine ⟨⟨by rw [isSimplicialCycle_zero_iff_even_card, hsupp, Finset.card_pair hvxy]
                exact ⟨1, rfl⟩, fun c₁ c₂ hc₁ hc₂ heq hdisj ↦ ?_⟩, fun h0 ↦ ?_⟩
    · have hsub : c₁.support ⊆ (c₁ + c₂).support := fun w hw ↦ by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hw), add_zero]
        exact Finsupp.mem_support_iff.mp hw
      have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
      rw [← finsupp_zmod2_support_add_of_subset hsub, show (c₁ + c₂) + c₁ = c₂ by
        rw [add_comm c₁ c₂, add_assoc, finsupp_zmod2_add_self, add_zero],
        ← heq, hsupp, Finset.card_pair hvxy] at hsdiff
      obtain ⟨k₁, _⟩ := (isSimplicialCycle_zero_iff_even_card K c₁).mp hc₁
      obtain ⟨k₂, _⟩ := (isSimplicialCycle_zero_iff_even_card K c₂).mp hc₂
      by_cases hz : k₁ = 0 <;> [left; right] <;>
        exact Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
    · have h := congrArg Finsupp.support h0; rw [hsupp, Finsupp.support_zero] at h; simp at h

private def oneSkeletonCell {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {u v : ι} (hadj : K.oneSkeleton.Adj u v) : RealizationCell K 1 :=
  ⟨⟨{u, v}, (K.oneSkeleton_adj.mp hadj).2⟩, Finset.card_pair (K.oneSkeleton_adj.mp hadj).1⟩
private lemma boundary_single_cell_apply {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (c : RealizationCell K 1) (w : ι) :
    OrderedSimplicialChain.boundary (ZMod 2) 0 (Finsupp.single c 1)
      (RealizationCell.vertex K w) = if w ∈ c.1.1 then 1 else 0 := by
  rw [OrderedSimplicialChain.boundary_single_one]
  have hiff := OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff (ZMod 2) c
    (RealizationCell.vertex K w)
  rw [RealizationCell.vertex_val, Finset.singleton_subset_iff] at hiff
  by_cases hw : w ∈ c.1.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]; exact zmod2_eq_one_of_ne_zero (hiff.mpr hw)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]; exact not_ne_iff.mp (hiff.not.mpr hw)
private noncomputable def walkChain {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} :
    ∀ {a b : ι}, K.oneSkeleton.Walk a b → OrderedSimplicialChain K (ZMod 2) 1
  | _, _, .nil => 0
  | _, _, .cons hadj q => Finsupp.single (oneSkeletonCell hadj) 1 + walkChain q
private lemma boundary_walkChain {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} :
    ∀ {a b : ι} (p : K.oneSkeleton.Walk a b), simplicialBoundary K 1 (walkChain p) =
      Finsupp.single (RealizationCell.vertex K a) 1 +
        Finsupp.single (RealizationCell.vertex K b) 1
  | a, _, .nil => by simp [walkChain, finsupp_zmod2_add_self]
  | a, b, .cons (v := w) hadj q => by
    have h1 : OrderedSimplicialChain.boundary (ZMod 2) 0
        (Finsupp.single (oneSkeletonCell hadj) 1) =
        Finsupp.single (RealizationCell.vertex K a) 1 +
          Finsupp.single (RealizationCell.vertex K w) 1 := by
      have haw : a ≠ w := (K.oneSkeleton_adj.mp hadj).1
      ext d; rw [d.eq_vertex]; set z := d.vertexEmbedding 0; rw [boundary_single_cell_apply]
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      have hi (u : ι) : RealizationCell.vertex K u = RealizationCell.vertex K z ↔ u = z :=
        ⟨vertex_inj, fun h ↦ by subst h; rfl⟩
      simp only [oneSkeletonCell, Finset.mem_insert, Finset.mem_singleton, hi]
      rcases eq_or_ne z a with rfl | hza; · simp [haw.symm]
      rcases eq_or_ne z w with rfl | hzw; · simp [haw]
      simp [Ne.symm hza, Ne.symm hzw, hza, hzw]
    rw [simplicialBoundary_succ, walkChain, map_add, h1, ← simplicialBoundary_succ,
      boundary_walkChain q]; ext d; simp only [Finsupp.add_apply]
    rw [show ∀ x1 x2 x3 : ZMod 2, (x1 + x2) + (x2 + x3) = x1 + ((x2 + x2) + x3) from
      fun _ _ _ ↦ by abel, zmod2_add_self, zero_add]
private lemma mem_support_walkChain_subset {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} : ∀ {a b : ι} (p : K.oneSkeleton.Walk a b)
      {c : RealizationCell K 1}, c ∈ (walkChain p).support → ∀ z ∈ c.1.1, z ∈ p.support
  | _, _, .nil, _, hc, _, _ => by simp [walkChain] at hc
  | a, _, .cons hadj q, c, hc, z, hz => by
    rw [walkChain] at hc; rcases Finset.mem_union.mp (Finsupp.support_add hc) with hc1 | hcq
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hc1; subst hc1
      rcases Finset.mem_insert.mp hz with rfl | hzw; · simp
      · rw [Finset.mem_singleton.mp hzw]; simp [SimpleGraph.Walk.start_mem_support]
    · exact List.mem_cons_of_mem a (mem_support_walkChain_subset q hcq z hz)
private lemma walkChain_isPath_support {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} :
    ∀ {a b : ι} (p : K.oneSkeleton.Walk a b), p.IsPath → (walkChain p).support.card = p.length ∧
      ∀ {w : ι} (hadj : K.oneSkeleton.Adj a w) (q : K.oneSkeleton.Walk w b), p = .cons hadj q →
        ∀ c, c ∈ (walkChain p).support ∧ a ∈ c.1.1 ↔ c = oneSkeletonCell hadj
  | _, _, .nil, _ => ⟨by simp [walkChain], fun _ _ h ↦ by cases h⟩
  | a, b, .cons (v := w) hadj q, hp => by
    obtain ⟨hq_path, ha_notMem⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp
    have hnot : oneSkeletonCell hadj ∉ (walkChain q).support := fun hm ↦
      ha_notMem (mem_support_walkChain_subset q hm a (by simp [oneSkeletonCell]))
    have hsupp_eq : (walkChain (.cons hadj q)).support =
        insert (oneSkeletonCell hadj) (walkChain q).support := by
      ext c; simp only [walkChain, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.single_apply, Finset.mem_insert]
      rcases eq_or_ne c (oneSkeletonCell hadj) with rfl | hc
      · rw [Finsupp.notMem_support_iff.mp hnot, add_zero]; simp
      · simp [Ne.symm hc, hc]
    refine ⟨by rw [hsupp_eq, Finset.card_insert_of_notMem hnot,
      (walkChain_isPath_support q hq_path).1, SimpleGraph.Walk.length_cons], fun _ _ heq c ↦ ?_⟩
    cases heq; rw [hsupp_eq, Finset.mem_insert]
    exact ⟨fun ⟨hc_or, ha_c⟩ ↦ hc_or.elim id fun hcq ↦
        absurd (mem_support_walkChain_subset q hcq a ha_c) ha_notMem,
      fun h ↦ by subst h; exact ⟨Or.inl rfl, by simp [oneSkeletonCell]⟩⟩
private lemma walkChain_injective_on_isPath {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} : ∀ {a b : ι} {p₁ p₂ : K.oneSkeleton.Walk a b},
      p₁.IsPath → p₂.IsPath → walkChain p₁ = walkChain p₂ → p₁ = p₂
  | _, _, .nil, .nil, _, _, _ => rfl
  | _, _, .nil, .cons _ _, _, hp₂, heq => by
    have h := (walkChain_isPath_support _ hp₂).1; rw [← heq] at h; simp [walkChain] at h
  | _, _, .cons _ _, .nil, hp₁, _, heq => by
    have h := (walkChain_isPath_support _ hp₁).1; rw [heq] at h; simp [walkChain] at h
  | a, _, .cons (v := w₁) hadj₁ q₁, .cons (v := w₂) hadj₂ q₂, hp₁, hp₂, heq => by
    have hcell : oneSkeletonCell hadj₁ = oneSkeletonCell hadj₂ :=
      ((walkChain_isPath_support (.cons hadj₂ q₂) hp₂).2 hadj₂ q₂ rfl _).mp
        (heq ▸ ((walkChain_isPath_support (.cons hadj₁ q₁) hp₁).2 hadj₁ q₁ rfl _).mpr rfl)
    have hmem : w₁ ∈ ({a, w₂} : Finset ι) := by
      have h1 : w₁ ∈ (oneSkeletonCell hadj₁).1.1 := by simp [oneSkeletonCell]
      rw [hcell] at h1; simpa [oneSkeletonCell] using h1
    have hw : w₁ = w₂ := (Finset.mem_insert.mp hmem).elim
      (fun h ↦ absurd h.symm (K.oneSkeleton_adj.mp hadj₁).1) Finset.mem_singleton.mp
    subst hw; have hadd := congrArg (Finsupp.single (oneSkeletonCell hadj₁) 1 + ·) heq
    dsimp only [walkChain] at hadd; rw [hcell, ← add_assoc, finsupp_zmod2_add_self, zero_add,
      ← add_assoc, finsupp_zmod2_add_self, zero_add] at hadd
    rw [walkChain_injective_on_isPath ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hp₁).1
      ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hp₂).1 hadd]
private lemma exists_path_subset_of_filling {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {x y : ι} {f : OrderedSimplicialChain K (ZMod 2) 1}
    (hf : simplicialBoundary K 1 f = Finsupp.single (RealizationCell.vertex K x) 1 +
      Finsupp.single (RealizationCell.vertex K y) 1) :
    ∃ p : K.oneSkeleton.Walk x y, p.IsPath ∧ (walkChain p).support ⊆ f.support := by
  let H : SimpleGraph ι :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ c ∈ f.support, c.1.1 = {u, v}
      symm := ⟨fun u v ⟨hne, c, hc, hv⟩ ↦ ⟨hne.symm, c, hc, hv.trans (Finset.pair_comm u v)⟩⟩
      loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hle : H ≤ K.oneSkeleton :=
    fun _ _ ⟨hne, c, _, hv⟩ ↦ K.oneSkeleton_adj.mpr ⟨hne, hv ▸ c.1.2⟩
  have hreach : H.Reachable x y := by
    by_contra hnr
    classical
    let f_C : OrderedSimplicialChain K (ZMod 2) 1 :=
      ∑ c ∈ f.support.filter fun c ↦ ∀ z ∈ c.1.1, H.Reachable x z, Finsupp.single c 1
    have hbd_C : simplicialBoundary K 1 f_C = Finsupp.single (RealizationCell.vertex K x) 1 := by
      ext d; rw [d.eq_vertex]; set w := d.vertexEmbedding 0; rw [simplicialBoundary_succ]
      by_cases hxw : H.Reachable x w
      · have hzero : ∑ c ∈ f.support.filter (fun c ↦ ¬ ∀ z ∈ c.1.1, H.Reachable x z),
            (OrderedSimplicialChain.boundary (ZMod 2) 0 (Finsupp.single c 1))
              (RealizationCell.vertex K w) = 0 := Finset.sum_eq_zero fun c hc ↦ by
          rw [boundary_single_cell_apply]; refine ite_eq_right_iff.mpr fun hwc ↦ absurd
            (fun z hzc ↦ ?_) (Finset.mem_filter.mp hc).2
          rcases eq_or_ne w z with rfl | hwz; · exact hxw
          · exact hxw.trans (SimpleGraph.Adj.reachable ⟨hwz, c, (Finset.mem_filter.mp hc).1,
              (Finset.eq_of_subset_of_card_le (Finset.insert_subset hwc
                (Finset.singleton_subset_iff.mpr hzc)) (by rw [c.2, Finset.card_pair hwz])).symm⟩)
        have hfeq : f = ∑ c ∈ f.support, Finsupp.single c (1 : ZMod 2) := by
          conv_lhs => rw [← Finsupp.sum_single f]
          exact Finset.sum_congr rfl fun c hc ↦ by
            rw [zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hc)]
        have hval : (OrderedSimplicialChain.boundary (ZMod 2) 0 f_C) (RealizationCell.vertex K w)
            = (OrderedSimplicialChain.boundary (ZMod 2) 0 f) (RealizationCell.vertex K w) := by
          dsimp only [f_C]; conv_rhs => rw [hfeq, map_sum, Finsupp.finsetSum_apply]
          rw [map_sum, Finsupp.finsetSum_apply, ← Finset.sum_filter_add_sum_filter_not f.support
            (fun c ↦ ∀ z ∈ c.1.1, H.Reachable x z), hzero, add_zero]
        have hyw : RealizationCell.vertex K y ≠ RealizationCell.vertex K w :=
          fun heq ↦ hnr (vertex_inj heq ▸ hxw)
        rw [hval, ← simplicialBoundary_succ, hf, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hyw.symm, add_zero]
      · dsimp only [f_C]; rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_zero fun c hc ↦ by
          rw [boundary_single_cell_apply]
          exact ite_eq_right_iff.mpr fun hwc ↦ absurd ((Finset.mem_filter.mp hc).2 w hwc) hxw]
        exact (Finsupp.single_eq_of_ne fun heq ↦ hxw (by rw [vertex_inj heq])).symm
    have haug0 := LinearMap.congr_fun
      (OrderedSimplicialChain.augmentation_comp_boundary (K := K) (ZMod 2)) f_C
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ← simplicialBoundary_succ,
      ← simplicialAugmentation_def, hbd_C, simplicialAugmentation_def,
      Finsupp.linearCombination_single, one_smul] at haug0; exact one_ne_zero haug0
  obtain ⟨p₀, hp₀⟩ := hreach.exists_isPath
  have hsub : ∀ {a b : ι} (q : H.Walk a b), (walkChain (q.mapLe hle)).support ⊆ f.support := by
    intro a b q; induction q with
    | nil => simp [SimpleGraph.Walk.mapLe, walkChain]
    | @cons a w b hadjH r ih =>
      change (walkChain (.cons (hle hadjH) (r.mapLe hle))).support ⊆ f.support
      dsimp only [walkChain]; refine Finsupp.support_add.trans (Finset.union_subset ?_ ih)
      rcases hadjH with ⟨hne, c, hc, hval⟩
      rw [show oneSkeletonCell (hle ⟨hne, c, hc, hval⟩) = c from RealizationCell.ext hval.symm,
        Finsupp.support_single _ one_ne_zero, Finset.singleton_subset_iff]; exact hc
  exact ⟨p₀.mapLe hle, by rw [SimpleGraph.Walk.isPath_def] at hp₀ ⊢; simpa using hp₀, hsub p₀⟩
private lemma minFillingSize_dim_one_eq_dist {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {x y : ι}
    (hfill : ∃ f : OrderedSimplicialChain K (ZMod 2) 1, simplicialBoundary K 1 f =
      Finsupp.single (RealizationCell.vertex K x) 1 +
        Finsupp.single (RealizationCell.vertex K y) 1) :
    minFillingSize K 1 (Finsupp.single (RealizationCell.vertex K x) 1 +
      Finsupp.single (RealizationCell.vertex K y) 1) = K.oneSkeleton.dist x y := by
  obtain ⟨f₀, hf₀⟩ := hfill; obtain ⟨p₀, _, _⟩ := exists_path_subset_of_filling hf₀
  obtain ⟨q₀, hq₀_len⟩ := p₀.reachable.exists_walk_length_eq_dist
  rw [minFillingSize_def]; refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨walkChain q₀, boundary_walkChain q₀, ?_⟩
    rw [(walkChain_isPath_support q₀ (SimpleGraph.Walk.isPath_of_length_eq_dist q₀ hq₀_len)).1,
      hq₀_len]
  · refine le_csInf ⟨(walkChain q₀).support.card, walkChain q₀, boundary_walkChain q₀, rfl⟩ ?_
    rintro m ⟨f, hf, rfl⟩; obtain ⟨p, hp_path, hsub⟩ := exists_path_subset_of_filling hf
    calc K.oneSkeleton.dist x y ≤ p.length := K.oneSkeleton.dist_le p
      _ = (walkChain p).support.card := ((walkChain_isPath_support p hp_path).1).symm
      _ ≤ f.support.card := Finset.card_le_card hsub

/-- For any vertices `x, y` connected by a `1`-chain filling, the minimal fillings of `{x} + {y}`
are in canonical bijection with `shortestPathSet (Graph.ofSimpleGraph K.oneSkeleton) x y`. -/
noncomputable def minimalFillingsDimOneEquiv {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {x y : ι}
    (hfill : ∃ f : OrderedSimplicialChain K (ZMod 2) 1, simplicialBoundary K 1 f =
      Finsupp.single (RealizationCell.vertex K x) 1 +
        Finsupp.single (RealizationCell.vertex K y) 1) :
    shortestPathSet (Graph.ofSimpleGraph K.oneSkeleton) x y ≃
      minimalFillings K 1 (Finsupp.single (RealizationCell.vertex K x) 1 +
        Finsupp.single (RealizationCell.vertex K y) 1) :=
  let cyc := Finsupp.single (RealizationCell.vertex K x) (1 : ZMod 2) +
    Finsupp.single (RealizationCell.vertex K y) 1
  have hmin_eq := minFillingSize_dim_one_eq_dist K hfill
  have hsurj : ∀ f ∈ minimalFillings K 1 cyc,
      ∃ p : K.oneSkeleton.Walk x y, p.length = K.oneSkeleton.dist x y ∧ walkChain p = f := by
    rintro f ⟨hf_bd, hf_card⟩; rw [hmin_eq] at hf_card
    obtain ⟨p, hp_path, hsub⟩ := exists_path_subset_of_filling hf_bd
    have hcard_p := (walkChain_isPath_support p hp_path).1
    have hdist_le := K.oneSkeleton.dist_le p; have hsub_le := Finset.card_le_card hsub
    exact ⟨p, by omega, finsupp_zmod2_ext (Finset.eq_of_subset_of_card_le hsub (by omega))⟩
  have hto (p : shortestPathSet (Graph.ofSimpleGraph K.oneSkeleton) x y) :
      p.1.toSimpleGraph.length = K.oneSkeleton.dist x y ∧
      walkChain p.1.toSimpleGraph ∈ minimalFillings K 1 cyc :=
    have hlen : p.1.toSimpleGraph.length = K.oneSkeleton.dist x y := by
      rw [Graph.Walk.length_toSimpleGraph, ← Graph.dist_ofSimpleGraph K.oneSkeleton x y]
      exact (mem_shortestPathSet_iff.mp p.2).length_eq_dist
    ⟨hlen, boundary_walkChain _, by rw [(walkChain_isPath_support _
      (SimpleGraph.Walk.isPath_of_length_eq_dist _ hlen)).1, hlen, hmin_eq]⟩
  { toFun := fun p ↦ ⟨walkChain p.1.toSimpleGraph, (hto p).2⟩
    invFun := fun ⟨f, hf⟩ ↦ ⟨(Classical.choose (hsurj f hf)).toGraph, mem_shortestPathSet_iff.mpr
      ((Graph.Walk.isGeodesic_toGraph_iff _).mpr (Classical.choose_spec (hsurj f hf)).1)⟩
    left_inv := fun p ↦ Subtype.ext <| by
      obtain ⟨hp'_len, hp'_eq⟩ := Classical.choose_spec (hsurj _ (hto p).2)
      change (Classical.choose (hsurj _ (hto p).2)).toGraph = p.1
      rw [walkChain_injective_on_isPath (SimpleGraph.Walk.isPath_of_length_eq_dist _ hp'_len)
        (SimpleGraph.Walk.isPath_of_length_eq_dist _ (hto p).1) hp'_eq,
        _root_.Graph.Walk.toGraph_toSimpleGraph]
    right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| by
      change walkChain (Classical.choose (hsurj f hf)).toGraph.toSimpleGraph = f
      rw [_root_.SimpleGraph.Walk.toSimpleGraph_toGraph, (Classical.choose_spec (hsurj f hf)).2] }
private lemma eDegree_ofSimpleGraph_oneSkeleton_le {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {Δ : ℕ} (hdeg : cofaceBoundedDegree K 1 Δ) (v : ι) :
    (Graph.ofSimpleGraph K.oneSkeleton).eDegree v ≤ (Δ : ℕ∞) := by
  classical
  rw [Graph.eDegree_eq_encard_incidenceSet, Graph.incidenceSet_ofSimpleGraph]
  have hinj : Set.InjOn (Sym2.toFinset : Sym2 ι → Finset ι) (K.oneSkeleton.incidenceSet v) :=
    fun e₁ _ e₂ _ h ↦ Sym2.ext fun z ↦ by simpa [Sym2.mem_toFinset] using congrArg (z ∈ ·) h
  have himg : Sym2.toFinset '' (K.oneSkeleton.incidenceSet v) ⊆
      K.toPreAbstractSimplicialComplex.incidentFacets 1 {v} := by
    rintro _ ⟨e, ⟨heE, hve⟩, rfl⟩; rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨hab, hmemK⟩ := K.oneSkeleton_adj.mp (heE : K.oneSkeleton.Adj a b)
      rw [show (s(a, b) : Sym2 ι).toFinset = {a, b} by ext z; simp [Sym2.mem_toFinset]]
      refine ⟨hmemK, Finset.singleton_subset_iff.mpr ?_, Finset.card_pair hab⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;> simp
  exact (hinj.encard_image.symm.trans_le (Set.encard_mono himg)).trans
    (hdeg {v} (K.singleton_mem v) (Finset.card_singleton v))

/-- **Unconditional `d = 1` Minimal Fillings Bound**: in any simplicial complex `K` whose vertices
lie in at most `Δ` edges, every fillable irreducible `0`-cycle `cyc` over `𝔽₂` has finitely many
minimal `1`-chain fillings and at most `2 * (Δ / 2) ^ m(cyc)` of them. -/
theorem minimalFillings_dim_one_le {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (Δ : ℕ) (hdeg : cofaceBoundedDegree K 1 Δ)
    (cyc : OrderedSimplicialChain K (ZMod 2) 0) (hirr : IrreducibleSimplicialCycle K 0 cyc)
    (hfill : ∃ f : OrderedSimplicialChain K (ZMod 2) 1, simplicialBoundary K 1 f = cyc) :
    (minimalFillings K 1 cyc).Finite ∧
      ((minimalFillings K 1 cyc).ncard : ℝ) ≤ 2 * ((Δ : ℝ) / 2) ^ minFillingSize K 1 cyc := by
  by_cases hcyc0 : cyc = 0
  · subst hcyc0; have hmin0 : minFillingSize K 1 0 = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, map_zero _, by simp⟩)
    have hset : minimalFillings K 1 0 = {0} := by
      ext f; rw [mem_minimalFillings_iff, hmin0, Finset.card_eq_zero, Finsupp.support_eq_empty]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨map_zero _, rfl⟩⟩
    rw [hset, hmin0, Set.ncard_singleton, pow_zero, mul_one]
    exact ⟨Set.finite_singleton 0, by norm_num⟩
  · obtain ⟨x, y, _, rfl⟩ := (irreducibleSimplicialCycle_zero_ne_zero_iff K cyc).mp ⟨hirr, hcyc0⟩
    let G := Graph.ofSimpleGraph K.oneSkeleton
    have hed : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞) :=
      fun v _ ↦ eDegree_ofSimpleGraph_oneSkeleton_le hdeg v
    let e := minimalFillingsDimOneEquiv K hfill
    let cyc' := Finsupp.single (RealizationCell.vertex K x) (1 : ZMod 2) +
      Finsupp.single (RealizationCell.vertex K y) 1
    have _ : Finite (shortestPathSet G x y) := finite_shortestPathSet G Δ hed x y
    have _ : Finite (minimalFillings K 1 cyc') := Finite.of_equiv _ e
    have hcard : (minimalFillings K 1 cyc').ncard = shortestPathCount G x y := by
      rw [shortestPathCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr e.symm
    refine ⟨Set.toFinite _, ?_⟩
    rw [hcard, (minFillingSize_dim_one_eq_dist K hfill).trans
      (Graph.dist_ofSimpleGraph K.oneSkeleton x y).symm, ← abstractBound_def]
    exact counting_shortest_paths_abstract G Δ hed x y

/-- **Conjecture 5 holds in dimension `d = 1`** with `c(1) = 1 / 2` and `C = 2`. -/
theorem minimalFillingsConjecture_one : MinimalFillingsConjecture.{u} 1 := by
  refine ⟨1 / 2, by norm_num, by norm_num, 2, by norm_num, fun K Δ cyc hdeg hirr hfill ↦ ?_⟩
  obtain ⟨hfin, hle⟩ := minimalFillings_dim_one_le K Δ hdeg cyc hirr hfill
  exact ⟨hfin, hle.trans_eq (by ring)⟩

end SimplicialMinimalFillings

/-! ### 3. Cubical Bernoulli Minimal Fillings in `ℤ³` -/

section CubicalBernoulliFillings

/-- `2`-dimensional unit cubes (plaquettes) in the cubical lattice `ℤ³`. -/
abbrev TwoCubeZ3 : Type := {c : TauCeti.PlumbingCube (Fin 3) // c.dimension = 2}

/-- `1`-dimensional unit cubes (edges) in the cubical lattice `ℤ³`. -/
abbrev OneCubeZ3 : Type := {c : TauCeti.PlumbingCube (Fin 3) // c.dimension = 1}

/-- Finite `𝔽₂`-cubical `q`-chains in `ℤ³`. -/
abbrev CubicalChainZ3 (q : ℕ) : Type :=
  {c : TauCeti.PlumbingCube (Fin 3) // c.dimension = q} →₀ ZMod 2

/-- Cubical `𝔽₂`-boundary of a single `2`-cube generator in `ℤ³`. -/
noncomputable def twoCubeBoundaryZ3 (c : TwoCubeZ3) : CubicalChainZ3 1 :=
  ∑ j ∈ c.1.directions.attach,
    (Finsupp.single ⟨c.1.frontFace j.1, by rw [c.1.dimension_frontFace_of_mem j.2, c.2]⟩ 1 +
     Finsupp.single
       ⟨c.1.eraseDirection j.1, by rw [c.1.dimension_eraseDirection_of_mem j.2, c.2]⟩ 1)

/-- Cubical `𝔽₂`-boundary homomorphism `∂₂ : C₂(ℤ³; 𝔽₂) → C₁(ℤ³; 𝔽₂)`. -/
noncomputable def cubicalBoundary2Z3 : CubicalChainZ3 2 →ₗ[ZMod 2] CubicalChainZ3 1 :=
  Finsupp.linearCombination (ZMod 2) twoCubeBoundaryZ3

/-- Definitional unfolding of `cubicalBoundary2Z3`. -/
theorem cubicalBoundary2Z3_def :
    cubicalBoundary2Z3 = Finsupp.linearCombination (ZMod 2) twoCubeBoundaryZ3 := (rfl)

/-- Action of `cubicalBoundary2Z3` on a single `2`-cube generator. -/
@[simp] theorem cubicalBoundary2Z3_single (c : TwoCubeZ3) :
    cubicalBoundary2Z3 (Finsupp.single c 1) = twoCubeBoundaryZ3 c := by
  rw [cubicalBoundary2Z3_def, Finsupp.linearCombination_single, one_smul]

/-- Constructor for a unit `1`-cube in `ℤ³` at `(x, y, z)` along axis `d`. -/
def oneCubeZ3Mk (x y z : ℤ) (d : Fin 3) : OneCubeZ3 :=
  ⟨⟨![x, y, z], {d}⟩, Finset.card_singleton d⟩

/-- Constructor for a unit `2`-cube in `ℤ³` at `(x, y, z)` spanning axes `{a, b}` (`a ≠ b`). -/
def twoCubeZ3Mk (x y z : ℤ) {a b : Fin 3} (hab : a ≠ b) : TwoCubeZ3 :=
  ⟨⟨![x, y, z], {a, b}⟩, Finset.card_pair hab⟩

/-- Boundary `1`-cycle of the `n × n` square `[0, n] × [0, n] × {0}` in `ℤ³`. -/
noncomputable def squareBoundaryCycle (n : ℕ) : CubicalChainZ3 1 :=
  ∑ i ∈ Finset.range n, (Finsupp.single (oneCubeZ3Mk (i : ℤ) 0 0 0) 1 +
    Finsupp.single (oneCubeZ3Mk (i : ℤ) (n : ℤ) 0 0) 1 +
    Finsupp.single (oneCubeZ3Mk 0 (i : ℤ) 0 1) 1 +
    Finsupp.single (oneCubeZ3Mk (n : ℤ) (i : ℤ) 0 1) 1)

/-- Definitional unfolding of `squareBoundaryCycle`. -/
theorem squareBoundaryCycle_def (n : ℕ) :
    squareBoundaryCycle n = ∑ i ∈ Finset.range n, (Finsupp.single (oneCubeZ3Mk (i : ℤ) 0 0 0) 1 +
      Finsupp.single (oneCubeZ3Mk (i : ℤ) (n : ℤ) 0 0) 1 +
      Finsupp.single (oneCubeZ3Mk 0 (i : ℤ) 0 1) 1 +
      Finsupp.single (oneCubeZ3Mk (n : ℤ) (i : ℤ) 0 1) 1) := (rfl)

/-- The canonical flat `2`-chain filling of `[0, n] × [0, n] × {0}` of `n ^ 2` plaquettes. -/
noncomputable def squareFlatFilling (n : ℕ) : CubicalChainZ3 2 :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    Finsupp.single (twoCubeZ3Mk (i : ℤ) (j : ℤ) 0 (by decide : (0 : Fin 3) ≠ 1)) 1

/-- Definitional unfolding of `squareFlatFilling`. -/
theorem squareFlatFilling_def (n : ℕ) :
    squareFlatFilling n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      Finsupp.single (twoCubeZ3Mk (i : ℤ) (j : ℤ) 0 (by decide : (0 : Fin 3) ≠ 1)) 1 := (rfl)

/-- Independent Bernoulli product measure on `{0, 1}`-valued `2`-cube weights with
parameter `p`. -/
noncomputable def bernoulliCubeMeasure (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    Measure (TwoCubeZ3 → Bool) :=
  Measure.infinitePi fun _ : TwoCubeZ3 ↦ ProbabilityTheory.bernoulliMeasure true false ⟨p, hp⟩

/-- `bernoulliCubeMeasure p hp` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliCubeMeasure (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (bernoulliCubeMeasure p hp) := by
  dsimp only [bernoulliCubeMeasure]; infer_instance

/-- Weighted size `∑_{ℓ ∈ supp(f)} X_ℓ` of a cubical `2`-chain `f` under weights `ω`. -/
def weightedFillingSize (ω : TwoCubeZ3 → Bool) (f : CubicalChainZ3 2) : ℕ :=
  (f.support.filter fun c ↦ ω c = true).card

/-- Definitional unfolding of `weightedFillingSize`. -/
theorem weightedFillingSize_def (ω : TwoCubeZ3 → Bool) (f : CubicalChainZ3 2) :
    weightedFillingSize ω f = (f.support.filter fun c ↦ ω c = true).card := (rfl)

/-- A `2`-chain `f` is an irreducible cubical filling of `squareBoundaryCycle n` if
`∂₂ f = squareBoundaryCycle n` and no nonzero subchain supported in `supp(f)` is a `2`-cycle. -/
def isIrreducibleCubicalFilling (n : ℕ) (f : CubicalChainZ3 2) : Prop :=
  cubicalBoundary2Z3 f = squareBoundaryCycle n ∧
    ∀ g : CubicalChainZ3 2, g ≠ 0 → g.support ⊆ f.support → cubicalBoundary2Z3 g ≠ 0

/-- Minimum weighted size among irreducible cubical fillings of `squareBoundaryCycle n`. -/
noncomputable def minWeightedFillingSize (ω : TwoCubeZ3 → Bool) (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ f : CubicalChainZ3 2,
    isIrreducibleCubicalFilling n f ∧ weightedFillingSize ω f = m}

/-- Set of minimal weighted irreducible cubical fillings of `squareBoundaryCycle n`. -/
def minimalWeightedFillings (ω : TwoCubeZ3 → Bool) (n : ℕ) : Set (CubicalChainZ3 2) :=
  {f : CubicalChainZ3 2 |
    isIrreducibleCubicalFilling n f ∧ weightedFillingSize ω f = minWeightedFillingSize ω n}

/-- **Cubical Minimal Fillings Question** (`arXiv:2311.10014`, Question 6): for `p` sufficiently
close to `1`, the number of minimal-weight irreducible fillings of the `n × n` square in `ℤ³` is
almost surely finite and grows exponentially in `n` with high probability as `n → ∞`. -/
def CubicalMinimalFillingsQuestion : Prop :=
  ∃ (p₀ : ℝ) (hp₀ : 0 < p₀), p₀ < 1 ∧ ∀ (p : ℝ) (hp : p ∈ Set.Ioo p₀ 1),
    ∃ c : ℝ, 1 < c ∧ Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliCubeMeasure p ⟨(hp₀.trans hp.1).le, hp.2.le⟩).real
        {ω : TwoCubeZ3 → Bool | (minimalWeightedFillings ω n).Finite ∧
          c ^ n ≤ ((minimalWeightedFillings ω n).ncard : ℝ)}) Filter.atTop (nhds 1)

/-- Definitional unfolding of `CubicalMinimalFillingsQuestion`. -/
theorem cubicalMinimalFillingsQuestion_def :
    CubicalMinimalFillingsQuestion ↔
      ∃ (p₀ : ℝ) (hp₀ : 0 < p₀), p₀ < 1 ∧ ∀ (p : ℝ) (hp : p ∈ Set.Ioo p₀ 1),
        ∃ c : ℝ, 1 < c ∧ Filter.Tendsto
          (fun n : ℕ ↦ (bernoulliCubeMeasure p ⟨(hp₀.trans hp.1).le, hp.2.le⟩).real
            {ω : TwoCubeZ3 → Bool | (minimalWeightedFillings ω n).Finite ∧
              c ^ n ≤ ((minimalWeightedFillings ω n).ncard : ℝ)}) Filter.atTop (nhds 1) := Iff.rfl

private noncomputable def edge1 (x y z : ℤ) (d : Fin 3) : CubicalChainZ3 1 :=
  Finsupp.single (oneCubeZ3Mk x y z d) 1
private noncomputable def colFunctional (i j : ℤ) : CubicalChainZ3 1 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun e : OneCubeZ3 ↦
    if e.1.directions = {0} ∧ e.1.base 0 = i ∧ e.1.base 1 ≤ j then 1 else 0
private lemma colFunctional_twoCubeBoundary (i j : ℤ) (c : TwoCubeZ3) :
    colFunctional i j (twoCubeBoundaryZ3 c) =
      if c.1.directions = {0, 1} ∧ c.1.base 0 = i ∧ c.1.base 1 = j then 1 else 0 := by
  let g : Fin 3 → ZMod 2 := fun k ↦
    (if c.1.directions.erase k = {0} ∧ (c.1.base + (Pi.single k 1 : Fin 3 → ℤ)) 0 = i ∧
          (c.1.base + (Pi.single k 1 : Fin 3 → ℤ)) 1 ≤ j then (1 : ZMod 2) else 0) +
    (if c.1.directions.erase k = {0} ∧ c.1.base 0 = i ∧ c.1.base 1 ≤ j then 1 else 0)
  have hsum : colFunctional i j (twoCubeBoundaryZ3 c) = ∑ k ∈ c.1.directions, g k := by
    rw [← Finset.sum_attach c.1.directions g]; dsimp only [colFunctional, twoCubeBoundaryZ3]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_add, Finsupp.linearCombination_single, one_smul, g,
      TauCeti.PlumbingCube.frontFace_directions, TauCeti.PlumbingCube.eraseDirection_directions,
      TauCeti.PlumbingCube.frontFace_base, TauCeti.PlumbingCube.eraseDirection_base]; congr 1
  have hdirs : c.1.directions = {0, 1} ∨ c.1.directions = {0, 2} ∨ c.1.directions = {1, 2} := by
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp c.2
    rw [heq]; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  rw [hsum]; rcases hdirs with hd | hd | hd
  · rw [hd, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    have h0 : g 0 = 0 := by dsimp only [g]; rw [hd]; simp
    have h1 : g 1 = (if c.1.base 0 = i ∧ c.1.base 1 + 1 ≤ j then (1 : ZMod 2) else 0) +
        (if c.1.base 0 = i ∧ c.1.base 1 ≤ j then 1 else 0) := by
      dsimp only [g]; rw [hd]; simp [show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide]
    rw [h0, zero_add, h1]; simp only [true_and]
    by_cases hxi : c.1.base 0 = i <;> by_cases hyj : c.1.base 1 = j <;>
      by_cases hlt : c.1.base 1 < j <;> simp [hxi, hyj,
        show c.1.base 1 + 1 ≤ j ↔ c.1.base 1 < j by omega,
        show c.1.base 1 ≤ j ↔ c.1.base 1 = j ∨ c.1.base 1 < j by omega, hlt, zmod2_add_self]
  · rw [hd, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]; simp [g, hd, show
      ({0, 2} : Finset (Fin 3)).erase 2 = {0} by decide, show ({0, 2} : Finset (Fin 3)) ≠ {0, 1}
      by decide, zmod2_add_self]
  · rw [hd, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; simp [g, hd, show
      ({1, 2} : Finset (Fin 3)).erase 2 ≠ {0} by decide, show ({1, 2} : Finset (Fin 3)) ≠ {0, 1}
      by decide]
private lemma exists_plaque_in_col {n i j : ℕ} (hi : i < n) (hj : j < n)
    {f : CubicalChainZ3 2} (hf : cubicalBoundary2Z3 f = squareBoundaryCycle n) :
    ∃ c ∈ f.support, c.1.directions = {0, 1} ∧ c.1.base 0 = (i : ℤ) ∧ c.1.base 1 = (j : ℤ) := by
  classical
  have hcol_bd : colFunctional (i : ℤ) (j : ℤ) (cubicalBoundary2Z3 f) =
      ((f.support.filter fun c ↦ c.1.directions = {0, 1} ∧ c.1.base 0 = (i : ℤ) ∧
        c.1.base 1 = (j : ℤ)).card : ZMod 2) := by
    rw [cubicalBoundary2Z3_def, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [map_smul, smul_eq_mul, colFunctional_twoCubeBoundary,
      zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hc), one_mul]; split_ifs <;> simp
  have hsq : colFunctional (i : ℤ) (j : ℤ) (squareBoundaryCycle n) = 1 := by
    dsimp only [squareBoundaryCycle]; rw [map_sum]
    rw [Finset.sum_congr rfl fun (a : ℕ) _ ↦ (by
      simp [colFunctional, oneCubeZ3Mk, show ({1} : Finset (Fin 3)) ≠ {0} by decide,
        show (0 : ℤ) ≤ j by omega, show ¬ ((n : ℤ) ≤ j) by omega] :
      colFunctional (i : ℤ) (j : ℤ) (Finsupp.single (oneCubeZ3Mk (a : ℤ) 0 0 0) 1 +
        Finsupp.single (oneCubeZ3Mk (a : ℤ) (n : ℤ) 0 0) 1 +
        Finsupp.single (oneCubeZ3Mk 0 (a : ℤ) 0 1) 1 +
        Finsupp.single (oneCubeZ3Mk (n : ℤ) (a : ℤ) 0 1) 1) =
        if (a : ℤ) = (i : ℤ) then 1 else 0)]
    simp only [Nat.cast_inj, Finset.sum_ite_eq', Finset.mem_range.mpr hi, ↓reduceIte]
  rw [← hf, hcol_bd] at hsq
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by
    rw [h, Nat.cast_zero] at hsq; exact zero_ne_one hsq)
  exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩
private lemma cubicalBoundary2Z3_face {x y z : ℤ} {a b : Fin 3} (hab : a ≠ b)
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℤ} (h₁ : ![x, y, z] + Pi.single a 1 = ![x₁, y₁, z₁])
    (h₂ : ![x, y, z] + Pi.single b 1 = ![x₂, y₂, z₂]) :
    cubicalBoundary2Z3 (Finsupp.single (twoCubeZ3Mk x y z hab) 1) =
      edge1 x₁ y₁ z₁ b + edge1 x y z b + edge1 x₂ y₂ z₂ a + edge1 x y z a := by
  rw [cubicalBoundary2Z3_single]; dsimp only [twoCubeBoundaryZ3]
  have ha : a ∈ (twoCubeZ3Mk x y z hab).1.directions := by simp [twoCubeZ3Mk]
  have hb : b ∈ (twoCubeZ3Mk x y z hab).1.directions := by simp [twoCubeZ3Mk]
  have hatt : (twoCubeZ3Mk x y z hab).1.directions.attach = {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext ⟨k, hk⟩; exact (by simpa [Subtype.mk.injEq] using Finset.mem_insert.mp hk)
  have her {u v : Fin 3} (huv : u ≠ v) : ({u, v} : Finset (Fin 3)).erase u = {v} := by
    ext k; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ huv.symm, Or.inr h⟩⟩
  have mkF (k d : Fin 3) (hk : k ∈ (twoCubeZ3Mk x y z hab).1.directions)
      (he : ({a, b} : Finset (Fin 3)).erase k = {d}) :
      (⟨(twoCubeZ3Mk x y z hab).1.frontFace k, by rw [(twoCubeZ3Mk x y z
          hab).1.dimension_frontFace_of_mem hk, (twoCubeZ3Mk x y z hab).2]⟩ : OneCubeZ3) =
        ⟨⟨![x, y, z] + Pi.single k 1, {d}⟩, Finset.card_singleton d⟩ ∧
      (⟨(twoCubeZ3Mk x y z hab).1.eraseDirection k, by rw [(twoCubeZ3Mk x y z
          hab).1.dimension_eraseDirection_of_mem hk, (twoCubeZ3Mk x y z hab).2]⟩ : OneCubeZ3) =
        oneCubeZ3Mk x y z d :=
    ⟨Subtype.ext (TauCeti.PlumbingCube.ext (TauCeti.PlumbingCube.frontFace_base _ k)
      ((TauCeti.PlumbingCube.frontFace_directions _ k).trans he)),
     Subtype.ext (TauCeti.PlumbingCube.ext (TauCeti.PlumbingCube.eraseDirection_base _ k)
      ((TauCeti.PlumbingCube.eraseDirection_directions _ k).trans he))⟩
  rw [hatt, Finset.sum_pair (fun h ↦ hab (congrArg Subtype.val h)), (mkF a b ha (her hab)).1,
    (mkF a b ha (her hab)).2, (mkF b a hb (Finset.pair_comm a b ▸ her hab.symm)).1,
    (mkF b a hb (Finset.pair_comm a b ▸ her hab.symm)).2]
  simp only [edge1, oneCubeZ3Mk, h₁, h₂]; abel
private lemma cubicalBoundary2Z3_horiz (x y z : ℤ) :
    cubicalBoundary2Z3 (Finsupp.single (twoCubeZ3Mk x y z (by decide : (0 : Fin 3) ≠ 1)) 1) =
      edge1 (x + 1) y z 1 + edge1 x y z 1 + edge1 x (y + 1) z 0 + edge1 x y z 0 :=
  cubicalBoundary2Z3_face _ (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
private lemma cubicalBoundary2Z3_front (x y z : ℤ) :
    cubicalBoundary2Z3 (Finsupp.single (twoCubeZ3Mk x y z (by decide : (0 : Fin 3) ≠ 2)) 1) =
      edge1 (x + 1) y z 2 + edge1 x y z 2 + edge1 x y (z + 1) 0 + edge1 x y z 0 :=
  cubicalBoundary2Z3_face _ (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
private lemma cubicalBoundary2Z3_side (x y z : ℤ) :
    cubicalBoundary2Z3 (Finsupp.single (twoCubeZ3Mk x y z (by decide : (1 : Fin 3) ≠ 2)) 1) =
      edge1 x (y + 1) z 2 + edge1 x y z 2 + edge1 x y (z + 1) 1 + edge1 x y z 1 :=
  cubicalBoundary2Z3_face _ (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
private lemma finset_sum_range_zmod2_telescope (g : ℕ → CubicalChainZ3 1) : ∀ n : ℕ,
    ∑ k ∈ Finset.range n, (g (k + 1) + g k) = g 0 + g n
  | 0 => by simp [finsupp_zmod2_add_self]
  | m + 1 => by
    rw [Finset.sum_range_succ, finset_sum_range_zmod2_telescope g m, show (g 0 + g m) +
      (g (m + 1) + g m) = g 0 + ((g m + g m) + g (m + 1)) by abel,
      finsupp_zmod2_add_self, zero_add]

/-- The flat `n × n` `2`-chain `squareFlatFilling n` fills `squareBoundaryCycle n`. -/
theorem cubicalBoundary2Z3_squareFlatFilling (n : ℕ) :
    cubicalBoundary2Z3 (squareFlatFilling n) = squareBoundaryCycle n := by
  rw [squareFlatFilling_def, map_sum]; simp_rw [map_sum, cubicalBoundary2Z3_horiz]
  have hsplit : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (edge1 ((i : ℤ) + 1) (j : ℤ) 0 1 + edge1 (i : ℤ) (j : ℤ) 0 1 +
       edge1 (i : ℤ) ((j : ℤ) + 1) 0 0 + edge1 (i : ℤ) (j : ℤ) 0 0) =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (edge1 ((i + 1 : ℕ) : ℤ) (j : ℤ) 0 1 + edge1 (i : ℤ) (j : ℤ) 0 1)) +
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (edge1 (i : ℤ) ((j + 1 : ℕ) : ℤ) 0 0 + edge1 (i : ℤ) (j : ℤ) 0 0)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; abel
  have h1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (edge1 ((i + 1 : ℕ) : ℤ) (j : ℤ) 0 1 + edge1 (i : ℤ) (j : ℤ) 0 1) =
      ∑ j ∈ Finset.range n, (edge1 0 (j : ℤ) 0 1 + edge1 (n : ℤ) (j : ℤ) 0 1) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
      finset_sum_range_zmod2_telescope (fun k ↦ edge1 k j 0 1) n
  have h2 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (edge1 (i : ℤ) ((j + 1 : ℕ) : ℤ) 0 0 + edge1 (i : ℤ) (j : ℤ) 0 0) =
      ∑ i ∈ Finset.range n, (edge1 (i : ℤ) 0 0 0 + edge1 (i : ℤ) (n : ℤ) 0 0) :=
    Finset.sum_congr rfl fun i _ ↦ finset_sum_range_zmod2_telescope (fun k ↦ edge1 i k 0 0) n
  rw [hsplit, h1, h2, squareBoundaryCycle_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [edge1]; abel
private lemma horizPlaque_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℤ}
    (h : twoCubeZ3Mk x₁ y₁ z₁ (by decide : (0 : Fin 3) ≠ 1) =
      twoCubeZ3Mk x₂ y₂ z₂ (by decide : (0 : Fin 3) ≠ 1)) : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨congrFun (congrArg (fun c : TwoCubeZ3 ↦ c.1.base) h) 0,
   congrFun (congrArg (fun c : TwoCubeZ3 ↦ c.1.base) h) 1,
   congrFun (congrArg (fun c : TwoCubeZ3 ↦ c.1.base) h) 2⟩
private lemma support_squareFlatFilling (n : ℕ) :
    (squareFlatFilling n).support = (Finset.range n ×ˢ Finset.range n).image fun p ↦
      twoCubeZ3Mk (p.1 : ℤ) (p.2 : ℤ) 0 (by decide : (0 : Fin 3) ≠ 1) := by
  let S := (Finset.range n ×ˢ Finset.range n).image fun p ↦
    twoCubeZ3Mk (p.1 : ℤ) (p.2 : ℤ) 0 (by decide : (0 : Fin 3) ≠ 1)
  have heq : squareFlatFilling n = ∑ c ∈ S, Finsupp.single c 1 := by
    rw [squareFlatFilling_def, ← Finset.sum_product']
    exact (Finset.sum_image (f := fun c ↦ Finsupp.single c (1 : ZMod 2)) fun p₁ _ p₂ _ h ↦
      have ⟨hx, hy, _⟩ := horizPlaque_inj h; Prod.ext (Nat.cast_inj.mp hx)
      (Nat.cast_inj.mp hy)).symm
  rw [heq]; ext c; simp only [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
  change (∑ b ∈ S, (Finsupp.single b (1 : ZMod 2)) c) ≠ 0 ↔ c ∈ S
  by_cases hc : c ∈ S
  · rw [Finset.sum_eq_single c (fun _ _ hbc ↦ by simp [hbc.symm]) (fun h ↦ absurd hc h),
      Finsupp.single_eq_same]; exact ⟨fun _ ↦ hc, fun _ ↦ one_ne_zero⟩
  · rw [Finset.sum_eq_zero fun _ hb ↦ by simp [show c ≠ _ from fun h ↦ hc (h ▸ hb)]]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hc⟩

/-- The flat filling `squareFlatFilling n` has support size `n ^ 2`. -/
theorem card_support_squareFlatFilling (n : ℕ) : (squareFlatFilling n).support.card = n ^ 2 := by
  rw [support_squareFlatFilling, Finset.card_image_of_injOn, Finset.card_product,
    Finset.card_range, sq]
  exact fun _ _ _ _ h ↦ have ⟨hx, hy, _⟩ := horizPlaque_inj h
    Prod.ext (Nat.cast_inj.mp hx) (Nat.cast_inj.mp hy)
private lemma exists_inj_col_plaques {n : ℕ} {f : CubicalChainZ3 2}
    (hf : cubicalBoundary2Z3 f = squareBoundaryCycle n) : ∃ ψ : ℕ × ℕ → TwoCubeZ3,
      (∀ p ∈ Finset.range n ×ˢ Finset.range n, ψ p ∈ f.support ∧ (ψ p).1.directions = {0, 1} ∧
        (ψ p).1.base 0 = (p.1 : ℤ) ∧ (ψ p).1.base 1 = (p.2 : ℤ)) ∧
      Set.InjOn ψ ((Finset.range n ×ˢ Finset.range n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  classical
  let S := Finset.range n ×ˢ Finset.range n
  have hex : ∀ p ∈ S, ∃ c ∈ f.support, c.1.directions = {0, 1} ∧
      c.1.base 0 = (p.1 : ℤ) ∧ c.1.base 1 = (p.2 : ℤ) := fun p hp ↦
    exists_plaque_in_col (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
      (Finset.mem_range.mp (Finset.mem_product.mp hp).2) hf
  let ψ : ℕ × ℕ → TwoCubeZ3 := fun p ↦ if hp : p ∈ S then Classical.choose (hex p hp)
    else twoCubeZ3Mk 0 0 0 (by decide : (0 : Fin 3) ≠ 1)
  have hspec : ∀ p ∈ S, ψ p ∈ f.support ∧ (ψ p).1.directions = {0, 1} ∧
      (ψ p).1.base 0 = (p.1 : ℤ) ∧ (ψ p).1.base 1 = (p.2 : ℤ) := fun p hp ↦ by
    simp only [ψ, hp, ↓reduceDIte]; exact Classical.choose_spec (hex p hp)
  refine ⟨ψ, hspec, fun p₁ hp₁ p₂ hp₂ h ↦ ?_⟩
  have hb1 := (hspec p₁ hp₁).2.2; have hb2 := (hspec p₂ hp₂).2.2; rw [h] at hb1
  exact Prod.ext (Nat.cast_inj.mp (hb1.1.symm.trans hb2.1))
    (Nat.cast_inj.mp (hb1.2.symm.trans hb2.2))

/-- Every `2`-chain filling of `squareBoundaryCycle n` uses at least `n ^ 2` plaquettes. -/
theorem card_support_ge_sq_of_cubicalBoundary_eq {n : ℕ} {f : CubicalChainZ3 2}
    (hf : cubicalBoundary2Z3 f = squareBoundaryCycle n) : n ^ 2 ≤ f.support.card := by
  obtain ⟨ψ, hspec, hinj⟩ := exists_inj_col_plaques hf
  calc n ^ 2 = ((Finset.range n ×ˢ Finset.range n).image ψ).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, sq]
    _ ≤ f.support.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun p hp ↦ (hspec p hp).1)
private lemma edge1_apply (x₁ y₁ z₁ x₂ y₂ z₂ : ℤ) (d₁ d₂ : Fin 3) :
    edge1 x₁ y₁ z₁ d₁ (oneCubeZ3Mk x₂ y₂ z₂ d₂) =
      if x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ ∧ d₁ = d₂ then 1 else 0 := by
  refine Finsupp.single_apply.trans (if_congr ⟨fun h ↦ ⟨congrFun (congrArg
    (fun e : OneCubeZ3 ↦ e.1.base) h) 0, congrFun (congrArg (fun e : OneCubeZ3 ↦ e.1.base) h) 1,
    congrFun (congrArg (fun e : OneCubeZ3 ↦ e.1.base) h) 2, Finset.singleton_inj.mp (congrArg
    (fun e : OneCubeZ3 ↦ e.1.directions) h)⟩, fun ⟨hx, hy, hz, hd⟩ ↦ by subst hx hy hz hd; rfl⟩
    rfl rfl)
private lemma squareBoundaryCycle_apply_vert {n i j : ℕ} (hi : i < n) (hj : j < n) (z : ℤ) :
    squareBoundaryCycle n (oneCubeZ3Mk (i : ℤ) (j : ℤ) z 1) = if i = 0 ∧ z = 0 then 1 else 0 := by
  dsimp only [squareBoundaryCycle]; rw [Finsupp.finsetSum_apply]
  have hni : (n : ℤ) ≠ (i : ℤ) := by omega
  change ∑ k ∈ Finset.range n, (edge1 (k : ℤ) 0 0 0 + edge1 (k : ℤ) (n : ℤ) 0 0 +
    edge1 0 (k : ℤ) 0 1 + edge1 (n : ℤ) (k : ℤ) 0 1) (oneCubeZ3Mk (i : ℤ) (j : ℤ) z 1) = _
  rw [Finset.sum_congr rfl fun (k : ℕ) _ ↦ show (edge1 (k : ℤ) 0 0 0 +
      edge1 (k : ℤ) (n : ℤ) 0 0 + edge1 0 (k : ℤ) 0 1 + edge1 (n : ℤ) (k : ℤ) 0 1)
      (oneCubeZ3Mk (i : ℤ) (j : ℤ) z 1) = if k = j ∧ i = 0 ∧ z = 0 then 1 else 0 from by
    simp only [Finsupp.add_apply, edge1_apply, show (0 : Fin 3) ≠ 1 by decide, and_false,
      ↓reduceIte, zero_add, hni, false_and, add_zero, and_true, Nat.cast_inj,
      eq_comm (a := (0 : ℤ)), Int.natCast_eq_zero]
    exact if_congr ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩ rfl rfl]
  by_cases hiz : i = 0 ∧ z = 0 <;>
    simp [hiz, Finset.sum_ite_eq' (Finset.range n) j, Finset.mem_range.mpr hj]

/-- Every `2`-chain filling of `squareBoundaryCycle n` of minimum size `n ^ 2` equals
`squareFlatFilling n`. -/
theorem eq_squareFlatFilling_of_card_support_eq_sq {n : ℕ} {f : CubicalChainZ3 2}
    (hf : cubicalBoundary2Z3 f = squareBoundaryCycle n) (hcard : f.support.card = n ^ 2) :
    f = squareFlatFilling n := by
  classical
  obtain ⟨ψ, hψ_spec, hinj⟩ := exists_inj_col_plaques hf
  let S := Finset.range n ×ˢ Finset.range n
  have himg_eq : S.image ψ = f.support := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun p hp ↦ (hψ_spec p hp).1)
    (by rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_product, Finset.card_range, sq])
  let z : ℕ → ℕ → ℤ := fun i j ↦ (ψ (i, j)).1.base 2
  have hψ_eq {i j : ℕ} (hi : i < n) (hj : j < n) :
      ψ (i, j) = twoCubeZ3Mk (i : ℤ) (j : ℤ) (z i j) (by decide : (0 : Fin 3) ≠ 1) := by
    have hs := hψ_spec (i, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
      Finset.mem_range.mpr hj⟩)
    apply Subtype.ext; apply TauCeti.PlumbingCube.ext
    · ext k; fin_cases k <;> [exact hs.2.2.1; exact hs.2.2.2; rfl]
    · rw [hs.2.1]; rfl
  have hz_zero (i j : ℕ) (hi : i < n) (hj : j < n) : z i j = 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_contra hne; let e0 := oneCubeZ3Mk (i : ℤ) (j : ℤ) (z i j) 1
      have hterm {a b : ℕ} (ha : a < n) (hb : b < n) :
          twoCubeBoundaryZ3 (ψ (a, b)) e0 = if a = i ∧ b = j then 1 else 0 := by
        rw [hψ_eq ha hb, ← cubicalBoundary2Z3_single, cubicalBoundary2Z3_horiz]
        simp only [e0, Finsupp.add_apply, edge1_apply, show (0 : Fin 3) ≠ 1 by decide,
          and_false, ↓reduceIte, add_zero]
        by_cases h1 : (a : ℤ) + 1 = i ∧ (b : ℤ) = j ∧ z a b = z i j
        · obtain rfl := Nat.cast_inj.mp h1.2.1
          exact absurd (h1.2.2.symm.trans (ih a (by omega) ha)) hne
        · rw [ite_eq_right_iff.mpr fun ⟨h1a, h1b, h1z⟩ ↦ absurd ⟨h1a, h1b, h1z.1⟩ h1, zero_add]
          by_cases h2 : a = i ∧ b = j
          · obtain ⟨rfl, rfl⟩ := h2; simp
          · rw [ite_eq_right_iff.mpr fun ⟨h2a, h2b, _⟩ ↦ absurd ⟨Nat.cast_inj.mp h2a,
              Nat.cast_inj.mp h2b⟩ h2, ite_eq_right_iff.mpr fun ⟨h2a, h2b⟩ ↦ absurd ⟨h2a, h2b⟩ h2]
      have hbd_e0 : cubicalBoundary2Z3 f e0 = 1 := by
        rw [cubicalBoundary2Z3_def, Finsupp.linearCombination_apply, Finsupp.sum,
          Finsupp.finsetSum_apply, ← himg_eq, Finset.sum_image (fun _ _ _ _ h ↦ hinj ‹_› ‹_› h),
          Finset.sum_product, Finset.sum_eq_single i (fun a ha hne_a ↦ Finset.sum_eq_zero
            fun b hb ↦ by rw [Finsupp.smul_apply, smul_eq_mul, hterm (Finset.mem_range.mp ha)
              (Finset.mem_range.mp hb), ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne_a,
              mul_zero]) (fun h ↦ absurd (Finset.mem_range.mpr hi) h), Finset.sum_eq_single j
            (fun b hb hne_b ↦ by rw [Finsupp.smul_apply, smul_eq_mul, hterm hi
              (Finset.mem_range.mp hb), ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne_b,
              mul_zero]) (fun h ↦ absurd (Finset.mem_range.mpr hj) h), Finsupp.smul_apply,
          smul_eq_mul, hterm hi hj, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
          zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp (hψ_spec (i, j)
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩)).1),
          mul_one]
      rw [hf, squareBoundaryCycle_apply_vert hi hj] at hbd_e0; simp [hne] at hbd_e0
  refine finsupp_zmod2_ext ?_; rw [← himg_eq, support_squareFlatFilling]
  ext c; simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨⟨i, j⟩, ⟨hi, hj⟩, hc⟩ ↦ ⟨(i, j), ⟨hi, hj⟩, by rw [← hc, hψ_eq hi hj,
    hz_zero i j hi hj]⟩, fun ⟨⟨i, j⟩, ⟨hi, hj⟩, hc⟩ ↦ ⟨(i, j), ⟨hi, hj⟩,
      by rw [hψ_eq hi hj, hz_zero i j hi hj, hc]⟩⟩
private lemma isIrreducibleCubicalFilling_squareFlatFilling (n : ℕ) :
    isIrreducibleCubicalFilling n (squareFlatFilling n) := by
  refine ⟨cubicalBoundary2Z3_squareFlatFilling n, fun g hg0 hsub hbd0 ↦ ?_⟩
  have hge := card_support_ge_sq_of_cubicalBoundary_eq (f := squareFlatFilling n + g)
    (by rw [map_add, cubicalBoundary2Z3_squareFlatFilling n, hbd0, add_zero])
  have hadd_card : (squareFlatFilling n + g).support.card + g.support.card = n ^ 2 := by
    rw [finsupp_zmod2_support_add_of_subset hsub, Finset.card_sdiff_add_card_eq_card hsub,
      card_support_squareFlatFilling n]
  have hgpos : 0 < g.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hg0)
  omega

/-- Under all-`1` weights (`ω ≡ true`), `squareFlatFilling n` is the unique minimal cubical
filling of `squareBoundaryCycle n`, with minimum size `n ^ 2` and count `1`. -/
theorem minimalWeightedFillings_all_ones (n : ℕ) :
    minWeightedFillingSize (fun _ ↦ true) n = n ^ 2 ∧
    minimalWeightedFillings (fun _ ↦ true) n = {squareFlatFilling n} ∧
    (minimalWeightedFillings (fun _ ↦ true) n).ncard = 1 := by
  have hw_eq (f : CubicalChainZ3 2) : weightedFillingSize (fun _ ↦ true) f = f.support.card := by
    simp [weightedFillingSize_def]
  have hmin : minWeightedFillingSize (fun _ ↦ true) n = n ^ 2 := le_antisymm
    (Nat.sInf_le ⟨squareFlatFilling n, isIrreducibleCubicalFilling_squareFlatFilling n,
      by rw [hw_eq, card_support_squareFlatFilling n]⟩)
    (le_csInf ⟨n ^ 2, squareFlatFilling n, isIrreducibleCubicalFilling_squareFlatFilling n,
      by rw [hw_eq, card_support_squareFlatFilling n]⟩ fun m ⟨f, hf, hm⟩ ↦ by
      rw [← hm, hw_eq]; exact card_support_ge_sq_of_cubicalBoundary_eq hf.1)
  have hset : minimalWeightedFillings (fun _ ↦ true) n = {squareFlatFilling n} := by
    ext f; simp only [minimalWeightedFillings, Set.mem_ofPred_eq, Set.mem_singleton_iff, hmin,
      hw_eq]
    exact ⟨fun ⟨hf1, hf2⟩ ↦ eq_squareFlatFilling_of_card_support_eq_sq hf1.1 hf2, fun h ↦
      h ▸ ⟨isIrreducibleCubicalFilling_squareFlatFilling n, card_support_squareFlatFilling n⟩⟩
  exact ⟨hmin, hset, by rw [hset, Set.ncard_singleton]⟩
private abbrev unitCubeBottom : TwoCubeZ3 := twoCubeZ3Mk 0 0 0 (by decide : (0 : Fin 3) ≠ 1)
private abbrev unitCubeTop : TwoCubeZ3 := twoCubeZ3Mk 0 0 1 (by decide : (0 : Fin 3) ≠ 1)
private abbrev unitCubeLeft : TwoCubeZ3 := twoCubeZ3Mk 0 0 0 (by decide : (1 : Fin 3) ≠ 2)
private abbrev unitCubeRight : TwoCubeZ3 := twoCubeZ3Mk 1 0 0 (by decide : (1 : Fin 3) ≠ 2)
private abbrev unitCubeFront : TwoCubeZ3 := twoCubeZ3Mk 0 0 0 (by decide : (0 : Fin 3) ≠ 2)
private abbrev unitCubeBack : TwoCubeZ3 := twoCubeZ3Mk 0 1 0 (by decide : (0 : Fin 3) ≠ 2)

/-- The six `2`-dimensional faces of the unit `3`-cube `[0, 1]³` in `ℤ³`. -/
def unitCubeFaces : Finset TwoCubeZ3 :=
  {unitCubeBottom, unitCubeTop, unitCubeLeft, unitCubeRight, unitCubeFront, unitCubeBack}

/-- Weight configuration on `TwoCubeZ3` assigning `0` (`false`) to the six faces of `[0, 1]³` and
`1` (`true`) to all other plaquettes. -/
def zeroWeightUnitCubeConfig (c : TwoCubeZ3) : Bool := !(c ∈ unitCubeFaces)

/-- The `5`-plaquette open tent consisting of the top and four vertical faces of `[0, 1]³`. -/
noncomputable def unitCubeOpenTent : CubicalChainZ3 2 :=
  Finsupp.single unitCubeTop 1 + Finsupp.single unitCubeLeft 1 + Finsupp.single unitCubeRight 1 +
    Finsupp.single unitCubeFront 1 + Finsupp.single unitCubeBack 1
private def unitCubeFaceVec : Fin 6 → TwoCubeZ3
  | 0 => unitCubeBottom | 1 => unitCubeTop | 2 => unitCubeLeft
  | 3 => unitCubeRight | 4 => unitCubeFront | 5 => unitCubeBack
private lemma unitCubeFaceVec_inj : Function.Injective unitCubeFaceVec := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg
    (fun c : TwoCubeZ3 ↦ (c.1.base 0, c.1.base 1, c.1.base 2, c.1.directions)) hij) (by decide)
private lemma unitCube_twoCycle_cases {g : CubicalChainZ3 2}
    (hsub : g.support ⊆ unitCubeFaces) (hbd : cubicalBoundary2Z3 g = 0) :
    g = 0 ∨ g = Finsupp.single unitCubeBottom 1 + unitCubeOpenTent := by
  have hfaces : unitCubeFaces = Finset.univ.image unitCubeFaceVec := by
    ext c; simp only [unitCubeFaces, Finset.mem_image, Finset.mem_univ, true_and,
      Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false, unitCubeFaceVec,
      Finset.mem_insert, Finset.mem_singleton]; tauto
  have hsum : g = ∑ i : Fin 6, g (unitCubeFaceVec i) • Finsupp.single (unitCubeFaceVec i) 1 := by
    rw [← Finset.sum_image (f := fun c ↦ g c • Finsupp.single c (1 : ZMod 2))
      (fun _ _ _ _ h ↦ unitCubeFaceVec_inj h), ← hfaces]
    ext x; rw [Finsupp.finsetSum_apply]; by_cases hx : x ∈ unitCubeFaces
    · rw [Finset.sum_eq_single x (fun _ _ hbx ↦ by simp [hbx.symm]) (fun h ↦ absurd hx h)]; simp
    · rw [Finset.sum_eq_zero fun _ hb ↦ by simp [show x ≠ _ from fun h ↦ hx (h ▸ hb)]]
      exact Finsupp.notMem_support_iff.mp fun hm ↦ hx (hsub hm)
  rw [Fin.sum_univ_six] at hsum; simp only [unitCubeFaceVec] at hsum
  have hbd_exp := congrArg cubicalBoundary2Z3 hsum; rw [hbd] at hbd_exp
  simp only [map_add, map_smul, unitCubeBottom, unitCubeTop, unitCubeLeft, unitCubeRight,
    unitCubeFront, unitCubeBack, cubicalBoundary2Z3_horiz, cubicalBoundary2Z3_side,
    cubicalBoundary2Z3_front] at hbd_exp
  have eq_of {a b : ZMod 2} (h : (0 : ZMod 2) = a + b) : a = b := by
    have ha := congrArg (· + b) h
    rwa [zero_add, add_assoc, zmod2_add_self, add_zero, eq_comm] at ha
  have ev (x y z : ℤ) (d : Fin 3) :=
    congrArg (fun f : CubicalChainZ3 1 ↦ f (oneCubeZ3Mk x y z d)) hbd_exp
  have h5 : g unitCubeBottom = g unitCubeFront ∧ g unitCubeBottom = g unitCubeBack ∧
      g unitCubeBottom = g unitCubeLeft ∧ g unitCubeBottom = g unitCubeRight ∧
      g unitCubeTop = g unitCubeFront := by
    refine ⟨eq_of ?_, eq_of ?_, eq_of ?_, eq_of ?_, eq_of ?_⟩ <;>
      [have he := ev 0 0 0 0; have he := ev 0 1 0 0; have he := ev 0 0 0 1;
        have he := ev 1 0 0 1; have he := ev 0 0 1 0] <;>
      (simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        edge1_apply] at he; norm_num at he; exact he)
  rw [← h5.1, ← h5.2.1, ← h5.2.2.1, ← h5.2.2.2.1, h5.2.2.2.2, ← h5.1] at hsum
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (g unitCubeBottom) with h | h <;>
    rw [h] at hsum
  · left; simpa only [zero_smul, add_zero] using hsum
  · right; simp only [one_smul] at hsum; rw [hsum]; dsimp only [unitCubeOpenTent]; abel
private lemma squareFlatFilling_one : squareFlatFilling 1 = Finsupp.single unitCubeBottom 1 := by
  rw [squareFlatFilling_def, Finset.sum_range_one, Finset.sum_range_one]; rfl
private lemma unitCubeBottom_notMem_openTent : unitCubeBottom ∉ unitCubeOpenTent.support := by
  have h0 (j : Fin 6) (hj : (0 : Fin 6) ≠ j) : (Finsupp.single (unitCubeFaceVec j) (1 : ZMod 2))
      unitCubeBottom = 0 := Finsupp.single_eq_of_ne (fun h ↦ hj (unitCubeFaceVec_inj h))
  rw [Finsupp.mem_support_iff, not_not]; dsimp only [unitCubeOpenTent]
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
  change (Finsupp.single (unitCubeFaceVec 1) (1 : ZMod 2)) unitCubeBottom +
    (Finsupp.single (unitCubeFaceVec 2) (1 : ZMod 2)) unitCubeBottom +
    (Finsupp.single (unitCubeFaceVec 3) (1 : ZMod 2)) unitCubeBottom +
    (Finsupp.single (unitCubeFaceVec 4) (1 : ZMod 2)) unitCubeBottom +
    (Finsupp.single (unitCubeFaceVec 5) (1 : ZMod 2)) unitCubeBottom = 0
  rw [h0 1 (by decide), h0 2 (by decide), h0 3 (by decide), h0 4 (by decide), h0 5 (by decide)]
  norm_num

/-- Parallel zero-weight plaque witness at `n = 1`: when the six faces of `[0, 1]³` have weight
`0` and all other plaquettes have weight `1`, `squareBoundaryCycle 1` has minimum weighted filling
size `0` and `2` distinct minimal irreducible fillings (`squareFlatFilling 1` and
`unitCubeOpenTent`). -/
theorem minimalWeightedFillings_zeroWeight_unitCube :
    minWeightedFillingSize zeroWeightUnitCubeConfig 1 = 0 ∧
    minimalWeightedFillings zeroWeightUnitCubeConfig 1 = {squareFlatFilling 1, unitCubeOpenTent} ∧
    (minimalWeightedFillings zeroWeightUnitCubeConfig 1).ncard = 2 := by
  have htent_sub : unitCubeOpenTent.support ⊆ unitCubeFaces := by
    simp only [unitCubeOpenTent, unitCubeFaces]
    repeat refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
    all_goals simp
  have htent_bd : cubicalBoundary2Z3 unitCubeOpenTent = squareBoundaryCycle 1 := by
    have h0 : cubicalBoundary2Z3 (Finsupp.single unitCubeBottom 1 + unitCubeOpenTent) = 0 := by
      simp only [unitCubeOpenTent, unitCubeBottom, unitCubeTop, unitCubeLeft, unitCubeRight,
        unitCubeFront, unitCubeBack, map_add, cubicalBoundary2Z3_horiz, cubicalBoundary2Z3_side,
        cubicalBoundary2Z3_front]; ext e; simp only [Finsupp.add_apply, Finsupp.zero_apply]
      ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
    rw [map_add, ← squareFlatFilling_one, cubicalBoundary2Z3_squareFlatFilling 1] at h0
    exact (finsupp_zmod2_add_cancel ((add_comm _ _).trans h0)).trans (zero_add _)
  have htent_irr : isIrreducibleCubicalFilling 1 unitCubeOpenTent := ⟨htent_bd,
    fun g hg0 hsub hbd0 ↦ (unitCube_twoCycle_cases (hsub.trans htent_sub) hbd0).elim hg0 fun hg ↦
      unitCubeBottom_notMem_openTent (hsub (by simp [hg, Finsupp.notMem_support_iff.mp
        unitCubeBottom_notMem_openTent]))⟩
  have hflat_w : weightedFillingSize zeroWeightUnitCubeConfig (squareFlatFilling 1) = 0 := by
    simp [weightedFillingSize_def, squareFlatFilling_one, zeroWeightUnitCubeConfig, unitCubeFaces]
  have htent_w : weightedFillingSize zeroWeightUnitCubeConfig unitCubeOpenTent = 0 := by
    rw [weightedFillingSize_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c hc ↦ by simp [zeroWeightUnitCubeConfig, htent_sub hc]
  have hmin : minWeightedFillingSize zeroWeightUnitCubeConfig 1 = 0 := Nat.eq_zero_of_le_zero
    (Nat.sInf_le ⟨squareFlatFilling 1, isIrreducibleCubicalFilling_squareFlatFilling 1, hflat_w⟩)
  have hset : minimalWeightedFillings zeroWeightUnitCubeConfig 1 =
      {squareFlatFilling 1, unitCubeOpenTent} := by
    ext f; simp only [minimalWeightedFillings, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, hmin]
    refine ⟨fun ⟨⟨hf_bd, _⟩, hf_w⟩ ↦ ?_, fun h ↦ h.elim
      (· ▸ ⟨isIrreducibleCubicalFilling_squareFlatFilling 1, hflat_w⟩) (· ▸ ⟨htent_irr, htent_w⟩)⟩
    have hf_sub : ∀ c ∈ f.support, zeroWeightUnitCubeConfig c = true → False := by
      simpa [weightedFillingSize_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] using hf_w
    have hf_mem : f.support ⊆ unitCubeFaces := fun c hc ↦
      by_contra fun hmem ↦ hf_sub c hc (by simp [zeroWeightUnitCubeConfig, hmem])
    have hg_sub : (f + squareFlatFilling 1).support ⊆ unitCubeFaces := Finsupp.support_add.trans
      (Finset.union_subset hf_mem (by simp [squareFlatFilling_one, unitCubeFaces]))
    have hg_bd : cubicalBoundary2Z3 (f + squareFlatFilling 1) = 0 := by
      rw [map_add, hf_bd, cubicalBoundary2Z3_squareFlatFilling 1, finsupp_zmod2_add_self]
    rcases unitCube_twoCycle_cases hg_sub hg_bd with hg0 | hg1
    · left; exact (finsupp_zmod2_add_cancel hg0).trans (zero_add _)
    · right; rw [finsupp_zmod2_add_cancel hg1, squareFlatFilling_one,
        add_comm (Finsupp.single unitCubeBottom 1), add_assoc, finsupp_zmod2_add_self, add_zero]
  have hne_ft : squareFlatFilling 1 ≠ unitCubeOpenTent := fun h ↦ unitCubeBottom_notMem_openTent
    (by rw [← h, squareFlatFilling_one, Finsupp.support_single _ one_ne_zero]; simp)
  exact ⟨hmin, hset, by rw [hset, Set.ncard_pair hne_ft]⟩

end CubicalBernoulliFillings

end Papers.arxiv_2311_10014
