module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.MinPlusPathLength
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Bellman-Ford Path-Length Algorithm and Simple-Graph Distance Bridges

This module formalizes Algorithm 1, the early-exit unweighted diameter algorithm, and the
unweighted simple-graph distance bridges from Section 1 of Silvia Noschese and Lothar Reichel,
*Network analysis with the aid of the path length matrix* (`arXiv:2305.07978v1`):

1. **Dynamic-programming path-length algorithm** (`pathlengthStep`, `pathlengthMatrixAlg`):
   faithful formalization of Algorithm 1 with proof of equality with `pathLengthMatrix A level`
   for any simple weight matrix `A` and `1 ≤ level` (`pathlengthMatrixAlg_eq_pathLengthMatrix`).
2. **Early-exit unweighted diameter** (`unweightedDiamLoop`, `unweightedDiamAlg`): repaired
   early-exit diameter computation matching `SimpleGraph.diam` for nonempty connected simple graphs
   (`unweightedDiamAlg_eq_diam`).
3. **Simple-graph distance and stabilization bridges**: exact correspondence between
   `pathLengthMatrix (G.adjMatrix ℝ) k` and `SimpleGraph.edist`
   (`pathLengthMatrix_adjMatrix_eq_edist_of_le`, `pathLengthMatrix_adjMatrix_eq_top_of_lt`,
   `pathLengthMatrix_adjMatrix_eq_edist`), and exact stabilization thresholds for connected simple
   graphs (`exists_stabilize_pathLengthMatrix_of_connected`).

## Main declarations

- `pathlengthStep`, `pathlengthStep_def`, `pathlengthMatrixAlg`, `pathlengthMatrixAlg_def`,
  `pathlengthMatrixAlg_eq_pathLengthMatrix`
- `unweightedDiamLoop`, `unweightedDiamLoop_zero`, `unweightedDiamLoop_succ`, `unweightedDiamAlg`,
  `unweightedDiamAlg_def`
- `pathLengthMatrix_adjMatrix_eq_edist_of_le`, `pathLengthMatrix_adjMatrix_eq_top_of_lt`,
  `pathLengthMatrix_adjMatrix_eq_edist`, `exists_stabilize_pathLengthMatrix_of_connected`,
  `unweightedDiamAlg_eq_diam`

## Source correspondence

- `main.tex` (`\label{s1}`, lines 128–228):
  - Diameter `\label{d_G}`, stabilization, and `SimpleGraph.edist` correspondence
    (lines 128–165): `pathLengthMatrix_adjMatrix_eq_edist`,
    `pathLengthMatrix_adjMatrix_eq_edist_of_le`, `pathLengthMatrix_adjMatrix_eq_top_of_lt`,
    `exists_stabilize_pathLengthMatrix_of_connected`.
  - Algorithm 1 and early-exit diameter (lines 183–228): `pathlengthStep`, `pathlengthMatrixAlg`,
    `pathlengthMatrixAlg_eq_pathLengthMatrix`, `unweightedDiamLoop`, `unweightedDiamAlg`,
    `unweightedDiamAlg_eq_diam`.

## Formalization Notes

- Lines 176–177 state that Algorithm 1 applies to negative weights, whereas lines 207–209
  unconditionally reset `A(i, i) = 0`; `pathlengthMatrixAlg_eq_pathLengthMatrix` assumes
  `IsSimpleWeightMatrix A` and `1 ≤ level`.
- Lines 219–222 place the `break` check only inside the `for count = 1 : level - 1` loop and
  return `count + 1`, which misses complete graphs (`diam = 1`) and single-vertex graphs
  (`diam = 0`); `unweightedDiamAlg` checks `Fintype.card V ≤ 1` and `pathLengthMatrix A 1`
  before entering the loop.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### Dynamic-programming path-length algorithm and early-exit diameter -/

section AlgorithmOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One outer iteration of the dynamic-programming path-length update (updating `C(i, j)` for
`j ≠ i` over `k ≠ j` with `B k j ≠ ⊤`, then setting `A_next = C_next` with zero diagonal). -/
noncomputable def pathlengthStep (B : Matrix V V (WithTop ℝ))
    (state : Matrix V V (WithTop ℝ) × Matrix V V (WithTop ℝ)) :
    Matrix V V (WithTop ℝ) × Matrix V V (WithTop ℝ) :=
  let A_cur := state.1
  let C_cur := state.2
  let C_next : Matrix V V (WithTop ℝ) :=
    Matrix.of fun i j ↦
      if j ≠ i then
        min (C_cur i j)
          ((Finset.univ.filter fun k : V ↦ B k j ≠ ⊤ ∧ k ≠ j).inf
            fun k ↦ A_cur i k + B k j)
      else C_cur i j
  let A_next : Matrix V V (WithTop ℝ) :=
    Matrix.of fun i j ↦ if i = j then 0 else C_next i j
  (A_next, C_next)

/-- Definitional unfolding of `pathlengthStep`. -/
theorem pathlengthStep_def (B : Matrix V V (WithTop ℝ))
    (state : Matrix V V (WithTop ℝ) × Matrix V V (WithTop ℝ)) :
    pathlengthStep B state =
      let C_next : Matrix V V (WithTop ℝ) :=
        Matrix.of fun i j ↦
          if j ≠ i then
            min (state.2 i j)
              ((Finset.univ.filter fun k : V ↦ B k j ≠ ⊤ ∧ k ≠ j).inf
                fun k ↦ state.1 i k + B k j)
          else state.2 i j
      (Matrix.of fun i j ↦ if i = j then 0 else C_next i j, C_next) := by rfl

/-- Dynamic-programming path-length algorithm: initializes `B` by converting vanishing
off-diagonal entries of `A` to `⊤` and `C` to all `⊤`, then iterates `pathlengthStep B`
`level - 1` times. -/
noncomputable def pathlengthMatrixAlg (A : Matrix V V ℝ) (level : ℕ) :
    Matrix V V (WithTop ℝ) :=
  let B : Matrix V V (WithTop ℝ) :=
    Matrix.of fun i j ↦ if A i j = 0 ∧ i ≠ j then ⊤ else (A i j : WithTop ℝ)
  ((pathlengthStep B)^[level - 1] (B, Matrix.of fun _ _ ↦ ⊤)).1

/-- Definitional unfolding of `pathlengthMatrixAlg`. -/
theorem pathlengthMatrixAlg_def (A : Matrix V V ℝ) (level : ℕ) :
    pathlengthMatrixAlg A level =
      let B : Matrix V V (WithTop ℝ) :=
        Matrix.of fun i j ↦ if A i j = 0 ∧ i ≠ j then ⊤ else (A i j : WithTop ℝ)
      ((pathlengthStep B)^[level - 1] (B, Matrix.of fun _ _ ↦ ⊤)).1 := by rfl

private theorem initB_eq_pathLengthMatrix_one {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) :
    (Matrix.of fun i j ↦ if A i j = 0 ∧ i ≠ j then ⊤ else (A i j : WithTop ℝ)) =
      pathLengthMatrix A 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hA.diag i]
  · rw [pathLengthMatrix_one_of_ne A hij]; simp [hij]

private theorem pathlengthStep_iterate_spec {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (m : ℕ) :
    let B := pathLengthMatrix A 1
    let C0 : Matrix V V (WithTop ℝ) := Matrix.of fun _ _ ↦ ⊤
    let state := (pathlengthStep B)^[m] (B, C0)
    state.1 = pathLengthMatrix A (m + 1) ∧
      ∀ i j, j ≠ i → (m = 0 → state.2 i j = ⊤) ∧ (0 < m → state.2 i j = state.1 i j) := by
  let B := pathLengthMatrix A 1
  let C0 : Matrix V V (WithTop ℝ) := Matrix.of fun _ _ ↦ ⊤
  induction m with
  | zero => refine ⟨rfl, fun i j _ ↦ ⟨fun _ ↦ rfl, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩⟩
  | succ m ih =>
    obtain ⟨ihA, ihC⟩ := ih
    dsimp only
    rw [Function.iterate_succ_apply']
    set state := (pathlengthStep B)^[m] (B, C0)
    have hCnext : ∀ i j, j ≠ i →
        (pathlengthStep B state).2 i j = pathLengthMatrix A (m + 2) i j := by
      intro i j hji
      rw [pathlengthStep_def]
      dsimp only [Matrix.of_apply]
      simp only [hji, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [pathLengthMatrix_succ_apply]
      refine le_antisymm (Finset.le_inf fun k _ ↦ ?_) (le_min ?_ (Finset.le_inf fun k _ ↦ ?_))
      · by_cases hBk : B k j = ⊤
        · have hBk' : pathLengthMatrix A 1 k j = ⊤ := hBk
          rw [ihA, hBk', add_top]; exact le_top
        · by_cases hkj : k = j
          · subst hkj
            rw [pathLengthMatrix_one_diag, add_zero, ← ihA]
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · by_cases hBik : B i k = ⊤
              · have hstate : state.1 i k = ⊤ := by simpa [state, B] using hBik
                rw [hstate]; exact le_top
              · have hmem : i ∈ Finset.univ.filter fun u ↦ B u k ≠ ⊤ ∧ u ≠ k :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i, hBik, hji.symm⟩
                refine min_le_of_right_le ((Finset.inf_le hmem).trans ?_)
                have hdiag : state.1 i i = 0 := ihA ▸ pathLengthMatrix_diag_eq_zero hA 1 i
                rw [hdiag, zero_add]; change B i k ≤ state.1 i k; rw [ihA]
            · exact min_le_of_left_le ((ihC i k hji).2 hmpos).le
          · exact min_le_of_right_le ((Finset.inf_le (Finset.mem_filter.mpr
              ⟨Finset.mem_univ k, hBk, hkj⟩)).trans (by rw [ihA]))
      · rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rw [(ihC i j hji).1 rfl]; exact le_top
        · rw [(ihC i j hji).2 hmpos, ihA, ← pathLengthMatrix_succ_apply]
          exact pathLengthMatrix_antitone_k A (Nat.le_succ (m + 1)) i j
      · rw [ihA]; exact Finset.inf_le (Finset.mem_univ k)
    refine ⟨?_, fun i j hji ↦ ⟨fun h0 ↦ (Nat.succ_ne_zero m h0).elim, fun _ ↦ ?_⟩⟩
    · ext i j
      by_cases hij : i = j
      · subst hij
        rw [pathlengthStep_def]; dsimp only [Matrix.of_apply]; simp only [↓reduceIte]
        exact (pathLengthMatrix_diag_eq_zero hA (m + 2) i).symm
      · rw [pathlengthStep_def]; dsimp only [Matrix.of_apply]; simp only [hij, ↓reduceIte]
        exact hCnext i j (Ne.symm hij)
    · rw [pathlengthStep_def]; dsimp only [Matrix.of_apply]; simp [hji.symm]

/-- **Correctness of `pathlengthMatrixAlg`**: for any simple weight matrix `A` and `1 ≤ level`,
`pathlengthMatrixAlg A level` equals `pathLengthMatrix A level`. -/
theorem pathlengthMatrixAlg_eq_pathLengthMatrix {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    {level : ℕ} (hlevel : 1 ≤ level) :
    pathlengthMatrixAlg A level = pathLengthMatrix A level := by
  rw [pathlengthMatrixAlg_def, initB_eq_pathLengthMatrix_one hA]
  simpa [Nat.sub_add_cancel hlevel] using (pathlengthStep_iterate_spec hA (level - 1)).1

/-- Early-exit inner loop for `unweightedDiamAlg`, iterating `pathlengthStep B` up to
`rem` times and returning the step count once every entry of `state'.1` is finite (`≠ ⊤`). -/
noncomputable def unweightedDiamLoop (B : Matrix V V (WithTop ℝ)) :
    ℕ → ℕ → Matrix V V (WithTop ℝ) × Matrix V V (WithTop ℝ) → ℕ
  | 0, k, _ => k
  | rem + 1, k, state =>
    let state' := pathlengthStep B state
    if (Finset.univ.filter fun p : V × V ↦ state'.1 p.1 p.2 = ⊤) = ∅ then k + 1
    else unweightedDiamLoop B rem (k + 1) state'

/-- Base case of `unweightedDiamLoop` when zero iterations remain. -/
@[simp]
theorem unweightedDiamLoop_zero (B : Matrix V V (WithTop ℝ)) (k : ℕ)
    (state : Matrix V V (WithTop ℝ) × Matrix V V (WithTop ℝ)) :
    unweightedDiamLoop B 0 k state = k := by rfl

/-- Recursive step equation for `unweightedDiamLoop`. -/
@[simp]
theorem unweightedDiamLoop_succ (B : Matrix V V (WithTop ℝ)) (rem k : ℕ)
    (state : Matrix V V (WithTop ℝ) × Matrix V V (WithTop ℝ)) :
    unweightedDiamLoop B (rem + 1) k state =
      let state' := pathlengthStep B state
      if (Finset.univ.filter fun p : V × V ↦ state'.1 p.1 p.2 = ⊤) = ∅ then k + 1
      else unweightedDiamLoop B rem (k + 1) state' := by rfl

/-- Repaired early-exit diameter algorithm: returns `0` if `Fintype.card V ≤ 1`, checks
`pathLengthMatrix A 1` for `⊤` before entering the dynamic-programming loop (returning `1` when
no `⊤` entry appears), and otherwise iterates `pathlengthStep` up to `Fintype.card V - 2` times,
stopping as soon as all entries become finite. -/
noncomputable def unweightedDiamAlg (A : Matrix V V ℝ) : ℕ :=
  if Fintype.card V ≤ 1 then 0
  else
    let B : Matrix V V (WithTop ℝ) :=
      Matrix.of fun i j ↦ if A i j = 0 ∧ i ≠ j then ⊤ else (A i j : WithTop ℝ)
    if (Finset.univ.filter fun p : V × V ↦ pathLengthMatrix A 1 p.1 p.2 = ⊤) = ∅ then 1
    else unweightedDiamLoop B (Fintype.card V - 2) 1 (B, Matrix.of fun _ _ ↦ ⊤)

/-- Definitional unfolding of `unweightedDiamAlg`. -/
theorem unweightedDiamAlg_def (A : Matrix V V ℝ) :
    unweightedDiamAlg A =
      if Fintype.card V ≤ 1 then 0
      else
        let B : Matrix V V (WithTop ℝ) :=
          Matrix.of fun i j ↦ if A i j = 0 ∧ i ≠ j then ⊤ else (A i j : WithTop ℝ)
        if (Finset.univ.filter fun p : V × V ↦ pathLengthMatrix A 1 p.1 p.2 = ⊤) = ∅ then 1
        else unweightedDiamLoop B (Fintype.card V - 2) 1 (B, Matrix.of fun _ _ ↦ ⊤) := by
  rfl

end AlgorithmOne

/-! ### Simple-graph bridges: extended distance, stabilization, and early-exit diameter -/

section AdjMatrixDistance

private def walkToArrowWalk {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {u v : V}, G.Walk u v → TauCeti.ArrowWalk (G.adjMatrix ℝ).supportDigraph.AdjHom u v
  | _, _, .nil => TauCeti.ArrowWalk.nil _
  | _, _, @Walk.cons _ _ u x _ hadj w =>
    have hadj' : (G.adjMatrix ℝ).supportDigraph.Adj u x := by
      rw [Matrix.supportDigraph_adj, SimpleGraph.adjMatrix_apply]
      simp [hadj]
    ((TauCeti.ArrowWalk.nil u).cons ⟨hadj'⟩).comp (walkToArrowWalk G w)

private theorem length_walkToArrowWalk {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (w : G.Walk u v) : (walkToArrowWalk G w).length = w.length := by
  induction w with
  | nil => rfl
  | @cons u x v hadj w ih =>
    have hcomp : (((TauCeti.ArrowWalk.nil u).cons
        (⟨by simp [Matrix.supportDigraph_adj, SimpleGraph.adjMatrix_apply, hadj]⟩ :
          (G.adjMatrix ℝ).supportDigraph.AdjHom u x)).comp
        (walkToArrowWalk G w)).length =
        1 + (walkToArrowWalk G w).length := by
      exact @Quiver.Path.length_comp V ⟨(G.adjMatrix ℝ).supportDigraph.AdjHom⟩ u x
        ((TauCeti.ArrowWalk.nil u).cons _) v (walkToArrowWalk G w)
    change (((TauCeti.ArrowWalk.nil u).cons _).comp (walkToArrowWalk G w)).length = w.length + 1
    rw [hcomp, ih]
    omega

private def arrowWalkToWalk {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk (G.adjMatrix ℝ).supportDigraph.AdjHom u v → G.Walk u v
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ x y p e =>
    have hadj : G.Adj x y := by
      have hpos : 0 < (G.adjMatrix ℝ) x y := e.down
      rw [SimpleGraph.adjMatrix_apply] at hpos
      by_contra hnot
      simp [hnot] at hpos
    (arrowWalkToWalk G p).concat hadj

private theorem length_arrowWalkToWalk {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (p : TauCeti.ArrowWalk (G.adjMatrix ℝ).supportDigraph.AdjHom u v) :
    (arrowWalkToWalk G p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((arrowWalkToWalk G p).concat _).length = TauCeti.ArrowWalk.length p + 1
    rw [Walk.length_concat, ih]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact characterization of `pathLengthMatrix (G.adjMatrix ℝ) k i j` when `G.edist i j ≤ k`. -/
theorem pathLengthMatrix_adjMatrix_eq_edist_of_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {i j : V} (hle : G.edist i j ≤ k) :
    pathLengthMatrix (G.adjMatrix ℝ) k i j = (G.edist i j).map Nat.cast := by
  have hne_top : G.edist i j ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
  let d : ℕ := (G.edist i j).toNat
  have hd : (d : ℕ∞) = G.edist i j := ENat.natCast_toNat hne_top
  have hdk : d ≤ k := Nat.cast_le.mp (hd.symm ▸ hle)
  obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe hd.symm
  let p := walkToArrowWalk G w
  have hplen : p.length = d := (length_walkToArrowWalk G w).trans hw
  have hpwt : arrowWalkWeight (G.adjMatrix ℝ) p = (d : ℝ) := by
    rw [arrowWalkWeight_adjMatrix, hplen]
  have hle_mat : pathLengthMatrix (G.adjMatrix ℝ) k i j ≤ ((d : ℝ) : WithTop ℝ) :=
    hpwt ▸ pathLengthMatrix_le_arrowWalkWeight (isSimpleWeightMatrix_adjMatrix G) p
      (hplen.symm ▸ hdk)
  obtain ⟨q, -, -, hqwt⟩ := exists_isPath_arrowWalkWeight_eq_pathLengthMatrix
    (isSimpleWeightMatrix_adjMatrix G) (lt_of_le_of_lt hle_mat (WithTop.coe_lt_top _))
  have hqlen : (q.length : ℝ) ≤ (d : ℝ) :=
    WithTop.coe_le_coe.mp (by rw [← arrowWalkWeight_adjMatrix G q, hqwt]; exact hle_mat)
  have hd_le_q : d ≤ q.length := Nat.cast_le.mp (by
    rw [hd, ← length_arrowWalkToWalk G q]; exact G.edist_le (arrowWalkToWalk G q))
  have hq_eq : (q.length : ℝ) = (d : ℝ) := le_antisymm hqlen (Nat.cast_le.mpr hd_le_q)
  rw [← hqwt, arrowWalkWeight_adjMatrix, hq_eq, ← hd]; simp [d]

/-- When `k < G.edist i j`, no walk of length at most `k` connects `i` to `j`, so
`pathLengthMatrix (G.adjMatrix ℝ) k i j = ⊤`. -/
theorem pathLengthMatrix_adjMatrix_eq_top_of_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {i j : V} (hlt : (k : ℕ∞) < G.edist i j) :
    pathLengthMatrix (G.adjMatrix ℝ) k i j = ⊤ := by
  by_contra hne
  obtain ⟨q, -, hqlen, -⟩ := exists_isPath_arrowWalkWeight_eq_pathLengthMatrix
    (isSimpleWeightMatrix_adjMatrix G) (lt_top_iff_ne_top.mpr hne)
  have hle : G.edist i j ≤ k :=
    (G.edist_le (arrowWalkToWalk G q)).trans (by rw [length_arrowWalkToWalk]; exact_mod_cast hqlen)
  exact (not_le_of_gt hlt) hle

omit [DecidableEq V] in
private theorem edist_le_card_sub_one_of_reachable (G : SimpleGraph V) {u v : V}
    (hr : G.Reachable u v) : G.edist u v ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨w, -⟩ := hr.exists_walk_length_eq_edist
  obtain ⟨q, -, -, hqcard, -⟩ :=
    exists_isPath_arrowWalkWeight_le (isSimpleWeightMatrix_adjMatrix G).nonneg (walkToArrowWalk G w)
  exact (G.edist_le (arrowWalkToWalk G q)).trans
    (by rw [length_arrowWalkToWalk]; exact Nat.cast_le.mpr hqcard)

/-- Exact bridge between `pathLengthMatrix (G.adjMatrix ℝ) k i j` (for `k ≥ Fintype.card V - 1`)
and the extended graph distance `G.edist i j`. -/
theorem pathLengthMatrix_adjMatrix_eq_edist (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) (i j : V) :
    pathLengthMatrix (G.adjMatrix ℝ) k i j = (G.edist i j).map Nat.cast := by
  by_cases hreach : G.Reachable i j
  · exact pathLengthMatrix_adjMatrix_eq_edist_of_le G
      ((edist_le_card_sub_one_of_reachable G hreach).trans (Nat.cast_le.mpr hk))
  · have htop : G.edist i j = ⊤ := G.edist_eq_top_of_not_reachable hreach
    rw [pathLengthMatrix_adjMatrix_eq_top_of_lt G (htop ▸ ENat.natCast_lt_top k), htop]; rfl

/-- Stabilization of powers of `tropAdjMatrix (G.adjMatrix ℝ)` for distinct vertices in an
unweighted connected simple graph: for `kHat := G.dist i j`, `1 ≤ kHat < Fintype.card V`, all
powers `m ≥ kHat` agree with `(kHat : ℝ)`, and all powers `h < kHat` equal `⊤`. -/
theorem exists_stabilize_pathLengthMatrix_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {i j : V} (hij : i ≠ j) :
    ∃ kHat : ℕ, 1 ≤ kHat ∧ kHat < Fintype.card V ∧
      (∀ m : ℕ, kHat ≤ m → pathLengthMatrix (G.adjMatrix ℝ) m i j = (kHat : ℝ)) ∧
      (∀ h : ℕ, h < kHat → pathLengthMatrix (G.adjMatrix ℝ) h i j = ⊤) := by
  have hreach : G.Reachable i j := hG i j
  have hpos : 1 ≤ G.dist i j := hreach.pos_dist_of_ne hij
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hle_card : G.dist i j ≤ Fintype.card V - 1 := by
    rw [← Nat.cast_le (α := ℕ∞), hreach.coe_dist_eq_edist]
    exact edist_le_card_sub_one_of_reachable G hreach
  refine ⟨G.dist i j, hpos, by omega, fun m hm ↦ ?_, fun h hh ↦ ?_⟩
  · have hed : G.edist i j ≤ (m : ℕ∞) :=
      hreach.coe_dist_eq_edist ▸ Nat.cast_le.mpr hm
    rw [pathLengthMatrix_adjMatrix_eq_edist_of_le G hed, ← hreach.coe_dist_eq_edist]; rfl
  · exact pathLengthMatrix_adjMatrix_eq_top_of_lt G (hreach.coe_dist_eq_edist ▸ Nat.cast_lt.mpr hh)

omit [DecidableEq V] in
private theorem diam_le_card_sub_one_of_connected (G : SimpleGraph V) [Nonempty V]
    (hG : G.Connected) : G.diam ≤ Fintype.card V - 1 := by
  have hed : G.ediam ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
    G.ediam_le_of_edist_le fun u v ↦ edist_le_card_sub_one_of_reachable G (hG u v)
  rw [SimpleGraph.diam]
  exact Nat.cast_le.mp ((ENat.natCast_toNat (G.connected_iff_ediam_ne_top.mp hG)).symm ▸ hed)

private theorem forall_pathLengthMatrix_ne_top_iff_diam_le (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] (hG : G.Connected) (k : ℕ) :
    (∀ i j, pathLengthMatrix (G.adjMatrix ℝ) k i j ≠ ⊤) ↔ G.diam ≤ k := by
  have hed_eq : (G.diam : ℕ∞) = G.ediam :=
    ENat.natCast_toNat (G.connected_iff_ediam_ne_top.mp hG)
  constructor
  · intro hall
    rw [← Nat.cast_le (α := ℕ∞), hed_eq, G.ediam_le_iff]
    intro i j; by_contra hlt
    exact hall i j (pathLengthMatrix_adjMatrix_eq_top_of_lt G (lt_of_not_ge hlt))
  · intro hle i j
    rw [pathLengthMatrix_adjMatrix_eq_edist_of_le G
      (G.edist_le_ediam.trans (hed_eq ▸ Nat.cast_le.mpr hle))]
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (G.edist_ne_top_iff_reachable.mpr (hG i j))
    exact hd ▸ WithTop.coe_ne_top

omit [DecidableEq V] in
private theorem filter_top_eq_empty_iff (M : Matrix V V (WithTop ℝ)) :
    (Finset.univ.filter fun p : V × V ↦ M p.1 p.2 = ⊤) = ∅ ↔ ∀ i j, M i j ≠ ⊤ := by
  simp [Finset.filter_eq_empty_iff]

private theorem unweightedDiamLoop_eq_diam (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hG : G.Connected) :
    ∀ (rem k : ℕ) (state : Matrix V V (WithTop ℝ) × Matrix V V (WithTop ℝ)),
      k + rem = Fintype.card V - 1 → 1 ≤ k → k < G.diam →
      state = (pathlengthStep (pathLengthMatrix (G.adjMatrix ℝ) 1))^[k - 1]
        (pathLengthMatrix (G.adjMatrix ℝ) 1, Matrix.of fun _ _ ↦ ⊤) →
      unweightedDiamLoop (pathLengthMatrix (G.adjMatrix ℝ) 1) rem k state = G.diam := by
  intro rem
  induction rem with
  | zero =>
    intro k _ hsum _ hkd _; have hd_le := diam_le_card_sub_one_of_connected G hG; omega
  | succ rem ih =>
    intro k state hsum hk hkd hstate
    rw [unweightedDiamLoop]
    have hstep_eq : pathlengthStep (pathLengthMatrix (G.adjMatrix ℝ) 1) state =
        (pathlengthStep (pathLengthMatrix (G.adjMatrix ℝ) 1))^[k]
          (pathLengthMatrix (G.adjMatrix ℝ) 1, Matrix.of fun _ _ ↦ ⊤) := by
      rw [hstate, ← Function.iterate_succ_apply'
        (pathlengthStep (pathLengthMatrix (G.adjMatrix ℝ) 1)) (k - 1),
        Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    have hA : (pathlengthStep (pathLengthMatrix (G.adjMatrix ℝ) 1) state).1 =
        pathLengthMatrix (G.adjMatrix ℝ) (k + 1) := by
      rw [hstep_eq]; exact (pathlengthStep_iterate_spec (isSimpleWeightMatrix_adjMatrix G) k).1
    rw [hA]
    by_cases hfin : ∀ i j, pathLengthMatrix (G.adjMatrix ℝ) (k + 1) i j ≠ ⊤
    · have hflt := (filter_top_eq_empty_iff _).mpr hfin
      simp only [hflt, ↓reduceIte]
      have hle : G.diam ≤ k + 1 := (forall_pathLengthMatrix_ne_top_iff_diam_le G hG (k + 1)).mp hfin
      omega
    · have hflt := (filter_top_eq_empty_iff _).not.mpr hfin
      simp only [hflt, ↓reduceIte]
      have hnot : ¬ G.diam ≤ k + 1 :=
        (forall_pathLengthMatrix_ne_top_iff_diam_le G hG (k + 1)).not.mp hfin
      refine ih (k + 1) (pathlengthStep (pathLengthMatrix (G.adjMatrix ℝ) 1) state)
        (by omega) (by omega) (by omega) (by rw [hstep_eq, Nat.add_sub_cancel])

/-- **Exactness of the early-exit diameter algorithm**: for any nonempty finite connected simple
graph `G`, `unweightedDiamAlg (G.adjMatrix ℝ) = G.diam`. -/
theorem unweightedDiamAlg_eq_diam [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) :
    unweightedDiamAlg (G.adjMatrix ℝ) = G.diam := by
  rw [unweightedDiamAlg_def, initB_eq_pathLengthMatrix_one (isSimpleWeightMatrix_adjMatrix G)]
  by_cases hcard : Fintype.card V ≤ 1
  · simp only [hcard, ↓reduceIte]
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    simp [SimpleGraph.diam, ediam_eq_zero_of_subsingleton]
  · simp only [hcard, ↓reduceIte]
    have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hd_pos : 1 ≤ G.diam := by
      have hne0 : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp hG; omega
    by_cases h1 : ∀ i j, pathLengthMatrix (G.adjMatrix ℝ) 1 i j ≠ ⊤
    · have hflt := (filter_top_eq_empty_iff _).mpr h1
      simp only [hflt, ↓reduceIte]
      have hd_le : G.diam ≤ 1 := (forall_pathLengthMatrix_ne_top_iff_diam_le G hG 1).mp h1
      omega
    · have hflt := (filter_top_eq_empty_iff _).not.mpr h1
      simp only [hflt, ↓reduceIte]
      have hnot : ¬ G.diam ≤ 1 := (forall_pathLengthMatrix_ne_top_iff_diam_le G hG 1).not.mp h1
      exact unweightedDiamLoop_eq_diam G hG (Fintype.card V - 2) 1 _ (by omega) le_rfl (by omega)
        (by simp)

end AdjMatrixDistance

end Papers.arxiv_2305_07978
