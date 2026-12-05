module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Doheon Kim, Seok-Bae Yun,
   "On the convergence result of the gradient-push algorithm on directed graphs with constant
   stepsize", arXiv:2302.08779, https://arxiv.org/abs/2302.08779. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Directed Graph Mixing Matrix, Perron–Frobenius Distribution, and Weighted $\pi$-Norm

This module formalizes Section 2 of Choi–Kim–Yun (`arXiv:2302.08779`):

1. **Graph assumptions `(G1)`–`(G2)` and push mixing matrix $W$ (`\eqref{eq-2-0}`)**:
   in-neighborhoods $N_i^{\mathrm{in}}$, out-neighborhoods $N_j^{\mathrm{out}}$, out-degrees
   $d_j = |N_j^{\mathrm{out}}|$, self-loop condition `(G1)`, strong connectivity `(G2)`, and
   the column-stochastic matrix $W_{ij} = 1 / d_j$ for $(j, i) \in E$ and $0$ otherwise.
2. **Irreducibility, primitivity, and stationary vector $\pi$ (`\eqref{eq-2-19}`)**:
   proof that $W$ is irreducible and primitive, existence of the strictly positive stationary
   vector $\pi$ with $\sum_{j} \pi_j = 1$ and $W \pi = \pi$, and algebraic properties of
   $W^\infty = \pi 1_n^\top$.
3. **Weighted $\pi$-inner product, $\pi$-norm, and induced matrix norm**:
   $\langle x, y \rangle_\pi = \sum_i \pi_i^{-1} x_i y_i$, $\|x\|_\pi$, induced matrix norm
   $\vertiii{A}_\pi = \vertiii{D_\pi^{-1} A D_\pi}_2$,
   $\vertiii{W}_\pi = \vertiii{W^\infty}_\pi = 1$, and strict contraction
   $\sigma_W := \vertiii{W - W^\infty}_\pi < 1$.
4. **Push-sum weight trajectory $y(t)$ (`\eqref{eq-2-40}`) and uniform inverse bound $\delta$**:
   exponential convergence $\|y(t) - n\pi\|_\pi \le \sigma_W^t \|1_n - n\pi\|_\pi$, uniform
   positivity lower bound on $y_i(t)$, and finiteness of
   $\delta = \sup_{t \ge 0} \max_{i} y_i(t)^{-1} \ge 1$ (`\eqref{eq-2-43}`).

## Main declarations

- `Papers.arxiv_2302_08779.inNeighbors`, `Papers.arxiv_2302_08779.outNeighbors`,
  `Papers.arxiv_2302_08779.outDeg`, `Papers.arxiv_2302_08779.HasSelfLoops`,
  `Papers.arxiv_2302_08779.IsStronglyConnected`, `Papers.arxiv_2302_08779.pushWeightMatrix`.
- `Papers.arxiv_2302_08779.pushWeightMatrix_mem_colStochastic`,
  `Papers.arxiv_2302_08779.pushWeightMatrix_isIrreducible`,
  `Papers.arxiv_2302_08779.pushWeightMatrix_isPrimitive`.
- `Papers.arxiv_2302_08779.stationaryDist`, `Papers.arxiv_2302_08779.stationaryDist_spec`,
  `Papers.arxiv_2302_08779.limitMatrix`.
- `Papers.arxiv_2302_08779.piInner`, `Papers.arxiv_2302_08779.piNorm`,
  `Papers.arxiv_2302_08779.piOpNorm`, `Papers.arxiv_2302_08779.piOpNorm_pushWeightMatrix`,
  `Papers.arxiv_2302_08779.piOpNorm_limitMatrix`.
- `Papers.arxiv_2302_08779.sigmaW`, `Papers.arxiv_2302_08779.sigmaW_nonneg`,
  `Papers.arxiv_2302_08779.sigmaW_lt_one`.
- `Papers.arxiv_2302_08779.ySeq`, `Papers.arxiv_2302_08779.piNorm_ySeq_sub_le`,
  `Papers.arxiv_2302_08779.invYSup`, `Papers.arxiv_2302_08779.one_le_invYSup`,
  `Papers.arxiv_2302_08779.inv_ySeq_le_invYSup`.

## Source correspondence

- `Near_DGD-Direct_gp-version11.tex`, Section 2:
  - `(G1)`, `(G2)` & `\eqref{eq-2-0}`: `HasSelfLoops`, `IsStronglyConnected`, `pushWeightMatrix`.
  - `\eqref{eq-2-19}` & `\eqref{eq-2-35}`: `stationaryDist`, `stationaryDist_spec`, `limitMatrix`.
  - Section 2 unnumbered lemma (line 294): `piOpNorm_pushWeightMatrix`, `piOpNorm_limitMatrix`.
  - Lemma `\label{lem-2-1}` (line 320): `sigmaW`, `sigmaW_lt_one`.
  - `\eqref{eq-2-40}` & `\eqref{eq-2-43}`: `piNorm_ySeq_sub_le`, `invYSup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_08779

open Filter Finset Matrix Topology
open scoped InnerProductSpace Matrix

section DigraphBasic

variable {V : Type*}

/-- Assumption `(G1)`: every vertex of `G` has a self-loop `(i, i) ∈ E`. -/
def HasSelfLoops (G : Digraph V) : Prop :=
  ∀ i : V, G.Adj i i

/-- Assumption `(G2)`: `G` is strongly connected (a directed walk exists between any two
vertices). -/
def IsStronglyConnected (G : Digraph V) : Prop :=
  ∀ i j : V, Relation.ReflTransGen G.Adj i j

/-- Rank-one limit matrix $W^\infty = \pi 1_n^\top$ (`\eqref{eq-2-35}`). -/
def limitMatrix (π : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i _ ↦ π i

@[simp]
theorem limitMatrix_apply (π : V → ℝ) (i j : V) : limitMatrix π i j = π i := rfl

/-- Similarity conjugation $D_\pi^{-1} A D_\pi$ with $D_\pi = \mathrm{diag}(\sqrt{\pi_i})$. -/
noncomputable def piSimMatrix (π : V → ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (Real.sqrt (π i))⁻¹ * A i j * Real.sqrt (π j)

@[simp]
theorem piSimMatrix_apply (π : V → ℝ) (A : Matrix V V ℝ) (i j : V) :
    piSimMatrix π A i j = (Real.sqrt (π i))⁻¹ * A i j * Real.sqrt (π j) := rfl

theorem piSimMatrix_one [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i) :
    piSimMatrix π (1 : Matrix V V ℝ) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [piSimMatrix, Matrix.of_apply, Matrix.one_apply_eq, mul_one]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ i))
  · simp [piSimMatrix, Matrix.one_apply_ne hij]

end DigraphBasic

section DigraphFinite

variable {V : Type*} [Fintype V]

/-- Finite set of in-neighbors $N_i^{\mathrm{in}} = \{j \in V \mid (j, i) \in E\}$ of vertex `i`. -/
noncomputable def inNeighbors (G : Digraph V) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun j ↦ G.Adj j i

/-- Finite set of out-neighbors $N_j^{\mathrm{out}} = \{i \in V \mid (j, i) \in E\}$ of
vertex `j`. -/
noncomputable def outNeighbors (G : Digraph V) (j : V) : Finset V := by
  classical
  exact Finset.univ.filter fun i ↦ G.Adj j i

/-- Out-degree $d_j = |N_j^{\mathrm{out}}|$ of vertex `j` in `G`. -/
noncomputable def outDeg (G : Digraph V) (j : V) : ℕ :=
  (outNeighbors G j).card

theorem outDeg_def (G : Digraph V) (j : V) : outDeg G j = (outNeighbors G j).card := rfl

@[simp, grind =]
theorem mem_inNeighbors {G : Digraph V} {i j : V} : j ∈ inNeighbors G i ↔ G.Adj j i := by
  classical
  simp [inNeighbors]

@[simp, grind =]
theorem mem_outNeighbors {G : Digraph V} {i j : V} : i ∈ outNeighbors G j ↔ G.Adj j i := by
  classical
  simp [outNeighbors]

/-- Under `(G1)`, every vertex has strictly positive out-degree `0 < outDeg G j`. -/
theorem outDeg_pos_of_hasSelfLoops {G : Digraph V} (hG1 : HasSelfLoops G) (j : V) :
    0 < outDeg G j :=
  Finset.card_pos.mpr ⟨j, mem_outNeighbors.mpr (hG1 j)⟩

/-- Push-sum column-stochastic weight matrix $W$ (`\eqref{eq-2-0}`): $W_{ij} = 1 / d_j$ if
$(j, i) \in E$ and $0$ otherwise. -/
noncomputable def pushWeightMatrix (G : Digraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦ if G.Adj j i then (1 : ℝ) / (outDeg G j : ℝ) else 0

theorem pushWeightMatrix_apply_of_adj {G : Digraph V} {i j : V} (h : G.Adj j i) :
    pushWeightMatrix G i j = (1 : ℝ) / (outDeg G j : ℝ) := by
  classical
  simp [pushWeightMatrix, h]

theorem pushWeightMatrix_apply_of_not_adj {G : Digraph V} {i j : V} (h : ¬ G.Adj j i) :
    pushWeightMatrix G i j = 0 := by
  classical
  simp [pushWeightMatrix, h]

theorem pushWeightMatrix_nonneg (G : Digraph V) (i j : V) :
    0 ≤ pushWeightMatrix G i j := by
  classical
  simp only [pushWeightMatrix, Matrix.of_apply]
  split_ifs <;> positivity

theorem pushWeightMatrix_pos_iff {G : Digraph V} (hG1 : HasSelfLoops G) (i j : V) :
    0 < pushWeightMatrix G i j ↔ G.Adj j i := by
  classical
  simp only [pushWeightMatrix, Matrix.of_apply]
  split_ifs with h
  · exact iff_of_true (one_div_pos.mpr (Nat.cast_pos.mpr (outDeg_pos_of_hasSelfLoops hG1 j))) h
  · simp [h]

theorem pushWeightMatrix_diag_pos {G : Digraph V} (hG1 : HasSelfLoops G) (i : V) :
    0 < pushWeightMatrix G i i :=
  (pushWeightMatrix_pos_iff hG1 i i).mpr (hG1 i)

/-- Under `(G1)`, every column sum of `pushWeightMatrix G` equals `1`. -/
theorem sum_col_pushWeightMatrix {G : Digraph V} (hG1 : HasSelfLoops G) (j : V) :
    ∑ i : V, pushWeightMatrix G i j = 1 := by
  classical
  have hdeg : (outDeg G j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (outDeg_pos_of_hasSelfLoops hG1 j).ne'
  have hfilter : ∑ i : V, (if G.Adj j i then (1 : ℝ) / (outDeg G j : ℝ) else 0) =
      ∑ _i ∈ outNeighbors G j, (1 : ℝ) / (outDeg G j : ℝ) := by
    rw [← Finset.sum_filter]
    rfl
  calc ∑ i : V, pushWeightMatrix G i j
      = ∑ i : V, (if G.Adj j i then (1 : ℝ) / (outDeg G j : ℝ) else 0) := by
          simp [pushWeightMatrix]
    _ = ∑ _i ∈ outNeighbors G j, (1 : ℝ) / (outDeg G j : ℝ) := hfilter
    _ = (outDeg G j : ℝ) * ((1 : ℝ) / (outDeg G j : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, outDeg]
    _ = 1 := mul_one_div_cancel hdeg

/-- Under `(G1)`, `pushWeightMatrix G ∈ Matrix.colStochastic ℝ V`. -/
theorem pushWeightMatrix_mem_colStochastic [DecidableEq V] {G : Digraph V}
    (hG1 : HasSelfLoops G) : pushWeightMatrix G ∈ Matrix.colStochastic ℝ V := by
  rw [Matrix.mem_colStochastic_iff_sum]
  exact ⟨pushWeightMatrix_nonneg G, sum_col_pushWeightMatrix hG1⟩

theorem ones_vecMul_pushWeightMatrix {G : Digraph V} (hG1 : HasSelfLoops G) :
    (fun _ : V ↦ (1 : ℝ)) ᵥ* pushWeightMatrix G = fun _ : V ↦ (1 : ℝ) := by
  ext j
  simp [Matrix.vecMul, dotProduct, sum_col_pushWeightMatrix hG1 j]

/-- Under `(G1)` and `(G2)`, `pushWeightMatrix G` is irreducible (`Matrix.IsIrreducible`). -/
theorem pushWeightMatrix_isIrreducible {G : Digraph V} (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) : (pushWeightMatrix G).IsIrreducible := by
  refine ⟨pushWeightMatrix_nonneg G, fun i j ↦ ?_⟩
  let _ : Quiver V := Matrix.toQuiver (pushWeightMatrix G)
  have hwalk : ∀ a b : V, Relation.ReflTransGen G.Adj a b → Nonempty (Quiver.Path b a) := by
    intro a b h
    induction h with
    | refl => exact ⟨Quiver.Path.nil⟩
    | @tail b c _ e ih =>
      obtain ⟨p⟩ := ih
      exact ⟨(Quiver.Path.nil.cons
        (PLift.up ((pushWeightMatrix_pos_iff hG1 c b).mpr e))).comp p⟩
  obtain ⟨p⟩ := hwalk j i (hG2 j i)
  exact ⟨p.cons (PLift.up (pushWeightMatrix_diag_pos hG1 j)), Nat.zero_lt_succ _⟩

/-- Under `(G1)` and `(G2)`, `pushWeightMatrix G` is primitive (`Matrix.IsPrimitive`). -/
theorem pushWeightMatrix_isPrimitive [DecidableEq V] {G : Digraph V} (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) : (pushWeightMatrix G).IsPrimitive := by
  let W := pushWeightMatrix G
  have hIrr : W.IsIrreducible := pushWeightMatrix_isIrreducible hG1 hG2
  obtain ⟨-, N, hN, hOneAdd⟩ := hIrr.isPrimitive_one_add
  refine ⟨pushWeightMatrix_nonneg G, N, hN, fun i j ↦ ?_⟩
  have hdiag : ∀ k : V, 0 < W k k := pushWeightMatrix_diag_pos hG1
  let cmin : ℝ := Finset.univ.inf'
    ⟨i, Finset.mem_univ i⟩ (fun k ↦ min (1 / 2 : ℝ) (W k k / 2))
  have hcmin_pos : 0 < cmin := by
    rw [Finset.lt_inf'_iff ⟨i, Finset.mem_univ i⟩]
    intro k _
    exact lt_min (by norm_num) (half_pos (hdiag k))
  have hle : ∀ a b : V, cmin * (1 + W) a b ≤ W a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have h1 : cmin ≤ W a a / 2 :=
        (Finset.inf'_le _ (Finset.mem_univ a)).trans (min_le_right _ _)
      have h2 : cmin ≤ 1 / 2 :=
        (Finset.inf'_le _ (Finset.mem_univ a)).trans (min_le_left _ _)
      simp only [Matrix.add_apply, Matrix.one_apply_eq]
      nlinarith [hdiag a]
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hab, zero_add]
      have h2 : cmin ≤ 1 / 2 :=
        (Finset.inf'_le _ (Finset.mem_univ a)).trans (min_le_left _ _)
      exact mul_le_of_le_one_left (pushWeightMatrix_nonneg G a b) (by linarith)
  have hpow_le : ∀ m : ℕ, ∀ a b : V, cmin ^ m * ((1 + W) ^ m) a b ≤ (W ^ m) a b := by
    intro m
    induction m with
    | zero =>
      intro a b
      by_cases hab : a = b <;> simp [hab]
    | succ m ih =>
      intro a b
      simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := hle a k
      have h2 := ih k b
      have h1_nn : ∀ x y : V, 0 ≤ (1 : Matrix V V ℝ) x y := fun x y ↦ by
        by_cases h : x = y
        · subst h; simp
        · simp [Matrix.one_apply_ne h]
      have hnn1 : 0 ≤ (1 + W) a k := add_nonneg (h1_nn a k) (pushWeightMatrix_nonneg G a k)
      have hnn2 : 0 ≤ ((1 + W) ^ m) k b :=
        Matrix.pow_apply_nonneg (fun x y ↦ add_nonneg (h1_nn x y) (pushWeightMatrix_nonneg G x y))
          m k b
      calc cmin * cmin ^ m * ((1 + W) a k * ((1 + W) ^ m) k b)
          = (cmin * (1 + W) a k) * (cmin ^ m * ((1 + W) ^ m) k b) := by ring
        _ ≤ W a k * (W ^ m) k b :=
            mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hcmin_pos.le m) hnn2)
              (pushWeightMatrix_nonneg G a k)
  exact lt_of_lt_of_le (mul_pos (pow_pos hcmin_pos N) (hOneAdd i j)) (hpow_le N i j)

/-! ### Perron–Frobenius stationary distribution $\pi$ and limit matrix $W^\infty$ -/

/-- Existence of a strictly positive stationary distribution $\pi$ for `pushWeightMatrix G`. -/
theorem exists_stationaryDist {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) :
    ∃ π : V → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ pushWeightMatrix G *ᵥ π = π := by
  let W := pushWeightMatrix G
  have hIrr : W.IsIrreducible := pushWeightMatrix_isIrreducible hG1 hG2
  obtain ⟨r, -, v, hv, hWv⟩ := hIrr.exists_mulVec_eq_smul
  have hs_pos : 0 < ∑ i : V, v i := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hr : r = 1 := by
    have hsum : ∑ i : V, (W *ᵥ v) i = ∑ i : V, (r • v) i := congrArg (fun u ↦ ∑ i, u i) hWv
    have hlhs : ∑ i : V, (W *ᵥ v) i = ∑ j : V, v j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, sum_col_pushWeightMatrix hG1 j, one_mul]
    have hrhs : ∑ i : V, (r • v) i = r * ∑ i : V, v i := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hlhs, hrhs] at hsum
    exact mul_right_cancel₀ hs_pos.ne' (hsum.symm.trans (one_mul _).symm)
  let π : V → ℝ := (∑ i : V, v i)⁻¹ • v
  have hπ_pos : ∀ i, 0 < π i := fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv i)
  have hπ_sum : ∑ i : V, π i = 1 := by
    simp only [π, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  have hWπ : W *ᵥ π = π := by
    rw [Matrix.mulVec_smul, hWv, hr, one_smul]
  exact ⟨π, hπ_pos, hπ_sum, hWπ⟩

/-- Strictly positive stationary probability distribution $\pi$ of `pushWeightMatrix G`
(`\eqref{eq-2-19}`), satisfying $\pi_i > 0$, $\sum_i \pi_i = 1$, and $W \pi = \pi$. -/
noncomputable def stationaryDist (G : Digraph V) [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) : V → ℝ :=
  Classical.choose (exists_stationaryDist hG1 hG2)

/-- Defining properties of `stationaryDist`: strict positivity, unit sum, and invariance
$W \pi = \pi$. -/
theorem stationaryDist_spec {G : Digraph V} [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) :
    (∀ i, 0 < stationaryDist G hG1 hG2 i) ∧
      ∑ i : V, stationaryDist G hG1 hG2 i = 1 ∧
      pushWeightMatrix G *ᵥ stationaryDist G hG1 hG2 = stationaryDist G hG1 hG2 :=
  Classical.choose_spec (exists_stationaryDist hG1 hG2)

theorem limitMatrix_mulVec (π u : V → ℝ) :
    limitMatrix π *ᵥ u = (∑ j : V, u j) • π := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm, Finset.mul_sum]

theorem limitMatrix_mul_of_colStochastic {W : Matrix V V ℝ} (hW : ∀ j, ∑ i, W i j = 1)
    (π : V → ℝ) : limitMatrix π * W = limitMatrix π := by
  ext i j
  simp [Matrix.mul_apply, ← Finset.mul_sum, hW j]

theorem mul_limitMatrix_of_mulVec_eq {W : Matrix V V ℝ} {π : V → ℝ} (hWπ : W *ᵥ π = π) :
    W * limitMatrix π = limitMatrix π := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hWπ i

theorem limitMatrix_mul_limitMatrix {π : V → ℝ} (hπ1 : ∑ i, π i = 1) :
    limitMatrix π * limitMatrix π = limitMatrix π := by
  ext i j
  simp [Matrix.mul_apply, ← Finset.mul_sum, hπ1]

/-! ### Weighted $\pi$-inner product, $\pi$-norm, and induced operator norm -/

/-- Weighted $\pi$-inner product $\langle x, y \rangle_\pi = \sum_i \pi_i^{-1} x_i y_i$. -/
noncomputable def piInner (π u v : V → ℝ) : ℝ :=
  ∑ i : V, (π i)⁻¹ * (u i * v i)

theorem piInner_def (π u v : V → ℝ) :
    piInner π u v = ∑ i : V, (π i)⁻¹ * (u i * v i) := rfl

/-- Weighted $\pi$-norm $\|x\|_\pi = \sqrt{\sum_i \pi_i^{-1} x_i^2}$. -/
noncomputable def piNorm (π u : V → ℝ) : ℝ :=
  Real.sqrt (piInner π u u)

theorem piNorm_def (π u : V → ℝ) :
    piNorm π u = Real.sqrt (piInner π u u) := rfl

theorem piNorm_ones (π : V → ℝ) :
    piNorm π (fun _ : V ↦ (1 : ℝ)) = Real.sqrt (∑ j : V, (π j)⁻¹) := by
  simp [piNorm_def, piInner_def]

theorem piNorm_eq_one_of_sum_eq_one {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (hπ_sum : ∑ i : V, π i = 1) : piNorm π π = 1 := by
  rw [piNorm_def, piInner_def]
  have hterm : ∀ i : V, (π i)⁻¹ * (π i * π i) = π i := fun i ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (hπ i).ne', one_mul]
  simp_rw [hterm]
  rw [hπ_sum, Real.sqrt_one]

/-- Isometric embedding of `(V → ℝ, piNorm π)` into `EuclideanSpace ℝ V`. -/
noncomputable def piEmbed (π u : V → ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦ (Real.sqrt (π i))⁻¹ * u i

theorem piNorm_eq_norm_piEmbed {π : V → ℝ} (hπ : ∀ i, 0 < π i) (u : V → ℝ) :
    piNorm π u = ‖piEmbed π u‖ := by
  rw [piNorm, EuclideanSpace.norm_eq, piInner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [piEmbed, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (hπ i).le]
  ring

theorem piNorm_nonneg (π u : V → ℝ) : 0 ≤ piNorm π u :=
  Real.sqrt_nonneg _

theorem piNorm_sq {π : V → ℝ} (hπ : ∀ i, 0 < π i) (u : V → ℝ) :
    piNorm π u ^ 2 = ∑ i : V, (π i)⁻¹ * u i ^ 2 := by
  rw [piNorm, Real.sq_sqrt]
  · simp [piInner, sq]
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hπ i).le) (mul_self_nonneg _)

@[simp]
theorem piNorm_zero (π : V → ℝ) : piNorm π 0 = 0 := by
  simp [piNorm, piInner]

theorem piNorm_neg (π u : V → ℝ) : piNorm π (-u) = piNorm π u := by
  simp [piNorm, piInner]

theorem piNorm_smul {π : V → ℝ} (hπ : ∀ i, 0 < π i) (c : ℝ) (u : V → ℝ) :
    piNorm π (c • u) = |c| * piNorm π u := by
  rw [piNorm_eq_norm_piEmbed hπ, piNorm_eq_norm_piEmbed hπ]
  have hemb : piEmbed π (c • u) = c • piEmbed π u := by
    ext i
    simp only [piEmbed, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul]
    ring
  rw [hemb, norm_smul, Real.norm_eq_abs]

theorem piNorm_add_le {π : V → ℝ} (hπ : ∀ i, 0 < π i) (u v : V → ℝ) :
    piNorm π (u + v) ≤ piNorm π u + piNorm π v := by
  rw [piNorm_eq_norm_piEmbed hπ, piNorm_eq_norm_piEmbed hπ, piNorm_eq_norm_piEmbed hπ]
  have hemb : piEmbed π (u + v) = piEmbed π u + piEmbed π v := by
    ext i
    simp only [piEmbed, Pi.add_apply, WithLp.ofLp_add]
    ring
  rw [hemb]
  exact norm_add_le _ _

theorem piNorm_sub_le {π : V → ℝ} (hπ : ∀ i, 0 < π i) (u v : V → ℝ) :
    piNorm π (u - v) ≤ piNorm π u + piNorm π v := by
  simpa only [sub_eq_add_neg, piNorm_neg] using piNorm_add_le hπ u (-v)

theorem piEmbed_mulVec [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix V V ℝ) (u : V → ℝ) :
    piEmbed π (A *ᵥ u) = Matrix.toLpLin 2 2 (piSimMatrix π A) (piEmbed π u) := by
  ext i
  simp only [piEmbed, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.toLpLin_apply,
    piSimMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsqrt : Real.sqrt (π j) * (Real.sqrt (π j))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ j))
  calc (Real.sqrt (π i))⁻¹ * (A i j * u j)
      = (Real.sqrt (π i))⁻¹ * A i j * (Real.sqrt (π j) * (Real.sqrt (π j))⁻¹) * u j := by
          rw [hsqrt, mul_one, mul_assoc]
    _ = (Real.sqrt (π i))⁻¹ * A i j * Real.sqrt (π j) * ((Real.sqrt (π j))⁻¹ * u j) := by ring

/-- Induced matrix norm $\vertiii{A}_\pi = \vertiii{D_\pi^{-1} A D_\pi}_2$. -/
noncomputable def piOpNorm [DecidableEq V] (π : V → ℝ) (A : Matrix V V ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (piSimMatrix π A))‖

theorem piOpNorm_def [DecidableEq V] (π : V → ℝ) (A : Matrix V V ℝ) :
    piOpNorm π A =
      ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (piSimMatrix π A))‖ := rfl

theorem piOpNorm_nonneg [DecidableEq V] (π : V → ℝ) (A : Matrix V V ℝ) : 0 ≤ piOpNorm π A :=
  norm_nonneg _

theorem piOpNorm_sub_le [DecidableEq V] (π : V → ℝ) (A B : Matrix V V ℝ) :
    piOpNorm π (A - B) ≤ piOpNorm π A + piOpNorm π B := by
  have hsub : piSimMatrix π (A - B) = piSimMatrix π A - piSimMatrix π B := by
    ext i j
    simp only [piSimMatrix_apply, Matrix.sub_apply]
    ring
  rw [piOpNorm_def, hsub]
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (piOpNorm_nonneg π A) (piOpNorm_nonneg π B)) fun x ↦ ?_
  have hlin : Matrix.toLpLin 2 2 (piSimMatrix π A - piSimMatrix π B) x =
      Matrix.toLpLin 2 2 (piSimMatrix π A) x - Matrix.toLpLin 2 2 (piSimMatrix π B) x := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      WithLp.ofLp_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [LinearMap.coe_toContinuousLinearMap', hlin]
  calc ‖Matrix.toLpLin 2 2 (piSimMatrix π A) x - Matrix.toLpLin 2 2 (piSimMatrix π B) x‖
      ≤ ‖Matrix.toLpLin 2 2 (piSimMatrix π A) x‖ +
          ‖Matrix.toLpLin 2 2 (piSimMatrix π B) x‖ := norm_sub_le _ _
    _ ≤ piOpNorm π A * ‖x‖ + piOpNorm π B * ‖x‖ :=
        add_le_add
          (ContinuousLinearMap.le_opNorm
            (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (piSimMatrix π A))) x)
          (ContinuousLinearMap.le_opNorm
            (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (piSimMatrix π B))) x)
    _ = (piOpNorm π A + piOpNorm π B) * ‖x‖ := by ring

theorem piNorm_mulVec_le [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix V V ℝ) (u : V → ℝ) :
    piNorm π (A *ᵥ u) ≤ piOpNorm π A * piNorm π u := by
  rw [piNorm_eq_norm_piEmbed hπ, piNorm_eq_norm_piEmbed hπ, piEmbed_mulVec hπ]
  exact ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (piSimMatrix π A))) (piEmbed π u)

theorem piSimMatrix_mul {π : V → ℝ} (hπ : ∀ i, 0 < π i) (A B : Matrix V V ℝ) :
    piSimMatrix π (A * B) = piSimMatrix π A * piSimMatrix π B := by
  ext i j
  simp only [piSimMatrix, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsqrt : Real.sqrt (π k) * (Real.sqrt (π k))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ k))
  calc (Real.sqrt (π i))⁻¹ * (A i k * B k j) * Real.sqrt (π j)
      = (Real.sqrt (π i))⁻¹ * A i k * (Real.sqrt (π k) * (Real.sqrt (π k))⁻¹) *
          B k j * Real.sqrt (π j) := by rw [hsqrt]; ring
    _ = (Real.sqrt (π i))⁻¹ * A i k * Real.sqrt (π k) *
          ((Real.sqrt (π k))⁻¹ * B k j * Real.sqrt (π j)) := by ring

theorem piSimMatrix_pow [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix V V ℝ) (m : ℕ) : piSimMatrix π (A ^ m) = (piSimMatrix π A) ^ m := by
  induction m with
  | zero => simp [piSimMatrix_one hπ]
  | succ m ih => rw [pow_succ, pow_succ, piSimMatrix_mul hπ, ih]

theorem piOpNorm_one [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i) :
    piOpNorm π (1 : Matrix V V ℝ) ≤ 1 := by
  rw [piOpNorm, piSimMatrix_one hπ]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have h1 : Matrix.toLpLin 2 2 (1 : Matrix V V ℝ) x = x := by
    ext i
    simp
  rw [LinearMap.coe_toContinuousLinearMap', h1, one_mul]

theorem piOpNorm_mul_le [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i) (A B : Matrix V V ℝ) :
    piOpNorm π (A * B) ≤ piOpNorm π A * piOpNorm π B := by
  rw [piOpNorm, piSimMatrix_mul hπ]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (piOpNorm_nonneg π A) (piOpNorm_nonneg π B)) fun x ↦ ?_
  have hcomp : Matrix.toLpLin 2 2 (piSimMatrix π A * piSimMatrix π B) x =
      Matrix.toLpLin 2 2 (piSimMatrix π A) (Matrix.toLpLin 2 2 (piSimMatrix π B) x) := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [LinearMap.coe_toContinuousLinearMap', hcomp]
  calc ‖Matrix.toLpLin 2 2 (piSimMatrix π A) (Matrix.toLpLin 2 2 (piSimMatrix π B) x)‖
      ≤ piOpNorm π A * ‖Matrix.toLpLin 2 2 (piSimMatrix π B) x‖ :=
        ContinuousLinearMap.le_opNorm
          (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (piSimMatrix π A))) _
    _ ≤ piOpNorm π A * (piOpNorm π B * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_opNorm
            (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (piSimMatrix π B))) x)
          (piOpNorm_nonneg π A)
    _ = piOpNorm π A * piOpNorm π B * ‖x‖ := by ring

theorem piOpNorm_pow_le [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix V V ℝ) (t : ℕ) : piOpNorm π (A ^ t) ≤ (piOpNorm π A) ^ t := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero]
    exact piOpNorm_one hπ
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact (piOpNorm_mul_le hπ (A ^ t) A).trans
      (mul_le_mul_of_nonneg_right ih (piOpNorm_nonneg π A))

theorem piOpNorm_le_of_forall_piNorm_le [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix V V ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : V → ℝ, piNorm π (A *ᵥ u) ≤ C * piNorm π u) :
    piOpNorm π A ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  let u : V → ℝ := fun i ↦ Real.sqrt (π i) * x.ofLp i
  have hx : piEmbed π u = x := by
    ext i
    simp only [piEmbed, u, WithLp.ofLp_toLp]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ i)), one_mul]
  rw [LinearMap.coe_toContinuousLinearMap', ← hx, ← piEmbed_mulVec hπ,
    ← piNorm_eq_norm_piEmbed hπ, ← piNorm_eq_norm_piEmbed hπ]
  exact hbound u

theorem piOpNorm_eq_of_unit_eigenvec [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix V V ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : V → ℝ, piNorm π (A *ᵥ u) ≤ C * piNorm π u)
    {v : V → ℝ} (hv_ne : piNorm π v ≠ 0) (hAv : A *ᵥ v = C • v) :
    piOpNorm π A = C := by
  refine le_antisymm (piOpNorm_le_of_forall_piNorm_le hπ A hC hbound) ?_
  have h1 := piNorm_mulVec_le hπ A v
  rw [hAv, piNorm_smul hπ, abs_of_nonneg hC] at h1
  exact le_of_mul_le_mul_right h1 (lt_of_le_of_ne (piNorm_nonneg π v) hv_ne.symm)

/-! ### Section 2 Lemma 1 ($\vertiii{W}_\pi = \vertiii{W^\infty}_\pi = 1$) and Lemma `lem-2-1` -/

/-- Section 2 Lemma 1 (part 1): $\vertiii{W}_\pi = 1$ under `(G1)` and `(G2)`. -/
theorem piOpNorm_pushWeightMatrix [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) :
    piOpNorm (stationaryDist G hG1 hG2) (pushWeightMatrix G) = 1 := by
  let W := pushWeightMatrix G
  let π := stationaryDist G hG1 hG2
  obtain ⟨hπ0, hπ_sum0, hWπ0⟩ := stationaryDist_spec hG1 hG2
  have hπ : ∀ i, 0 < π i := hπ0
  have hπ_sum : ∑ i : V, π i = 1 := hπ_sum0
  have hWπ : W *ᵥ π = π := hWπ0
  have hW_nonneg : ∀ i j, 0 ≤ W i j := pushWeightMatrix_nonneg G
  have hbound : ∀ u : V → ℝ, piNorm π (W *ᵥ u) ≤ 1 * piNorm π u := by
    intro u
    rw [one_mul]
    refine (sq_le_sq₀ (piNorm_nonneg π _) (piNorm_nonneg π _)).mp ?_
    rw [piNorm_sq hπ, piNorm_sq hπ]
    calc ∑ i : V, (π i)⁻¹ * ((W *ᵥ u) i) ^ 2
        ≤ ∑ i : V, (π i)⁻¹ * ((∑ j : V, W i j * π j) *
            ∑ j : V, W i j * (u j ^ 2 / π j)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hπ i).le)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
            (fun j ↦ Real.sqrt (W i j * π j))
            (fun j ↦ Real.sqrt (W i j) * (u j / Real.sqrt (π j)))
          have hl : (∑ j : V, Real.sqrt (W i j * π j) *
              (Real.sqrt (W i j) * (u j / Real.sqrt (π j)))) = (W *ᵥ u) i := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsqW : Real.sqrt (W i j) * Real.sqrt (W i j) = W i j :=
              Real.mul_self_sqrt (hW_nonneg i j)
            have hdiv : Real.sqrt (π j) * (u j / Real.sqrt (π j)) = u j :=
              mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hπ j))
            rw [Real.sqrt_mul (hW_nonneg i j)]
            calc Real.sqrt (W i j) * Real.sqrt (π j) *
                  (Real.sqrt (W i j) * (u j / Real.sqrt (π j)))
                = (Real.sqrt (W i j) * Real.sqrt (W i j)) *
                    (Real.sqrt (π j) * (u j / Real.sqrt (π j))) := by ring
              _ = W i j * u j := by rw [hsqW, hdiv]
          have hr1 : ∑ j : V, Real.sqrt (W i j * π j) ^ 2 = ∑ j : V, W i j * π j :=
            Finset.sum_congr rfl fun j _ ↦
              Real.sq_sqrt (mul_nonneg (hW_nonneg i j) (hπ j).le)
          have hr2 : ∑ j : V, (Real.sqrt (W i j) * (u j / Real.sqrt (π j))) ^ 2 =
              ∑ j : V, W i j * (u j ^ 2 / π j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_pow, div_pow, Real.sq_sqrt (hW_nonneg i j), Real.sq_sqrt (hπ j).le]
          rw [hl, hr1, hr2] at hcs
          exact hcs
      _ = ∑ i : V, ∑ j : V, W i j * ((π j)⁻¹ * u j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrow : ∑ j : V, W i j * π j = π i := congrFun hWπ i
          rw [hrow, ← mul_assoc, inv_mul_cancel₀ (hπ i).ne', one_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ j : V, (π j)⁻¹ * u j ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, sum_col_pushWeightMatrix hG1 j, one_mul]
  have hπ_ne : piNorm π π ≠ 0 := by
    intro h0
    have hsq := piNorm_sq hπ π
    rw [h0, sq, zero_mul] at hsq
    have hterm : ∀ i : V, (π i)⁻¹ * π i ^ 2 = π i := fun i ↦ by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ (hπ i).ne', one_mul]
    simp_rw [hterm] at hsq
    linarith [hπ_sum]
  exact piOpNorm_eq_of_unit_eigenvec hπ W zero_le_one hbound hπ_ne
    (by simpa only [one_smul] using hWπ)

/-- Section 2 Lemma 1 (part 2): $\vertiii{W^\infty}_\pi = 1$ under `(G1)` and `(G2)`. -/
theorem piOpNorm_limitMatrix [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) :
    piOpNorm (stationaryDist G hG1 hG2) (limitMatrix (stationaryDist G hG1 hG2)) = 1 := by
  let π := stationaryDist G hG1 hG2
  obtain ⟨hπ0, hπ_sum0, -⟩ := stationaryDist_spec hG1 hG2
  have hπ : ∀ i, 0 < π i := hπ0
  have hπ_sum : ∑ i : V, π i = 1 := hπ_sum0
  have hπ_norm : piNorm π π = 1 := by
    rw [piNorm, piInner]
    have hterm : ∀ i : V, (π i)⁻¹ * (π i * π i) = π i := fun i ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (hπ i).ne', one_mul]
    simp_rw [hterm]
    rw [hπ_sum, Real.sqrt_one]
  have hbound : ∀ u : V → ℝ, piNorm π (limitMatrix π *ᵥ u) ≤ 1 * piNorm π u := by
    intro u
    rw [one_mul, limitMatrix_mulVec, piNorm_smul hπ, hπ_norm, mul_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun i ↦ Real.sqrt (π i)) (fun i ↦ (Real.sqrt (π i))⁻¹ * u i)
    have hl : (∑ i : V, Real.sqrt (π i) * ((Real.sqrt (π i))⁻¹ * u i)) = ∑ i : V, u i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ i)), one_mul]
    have hr1 : ∑ i : V, Real.sqrt (π i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hπ _).le, hπ_sum]
    have hr2 : ∑ i : V, ((Real.sqrt (π i))⁻¹ * u i) ^ 2 = piNorm π u ^ 2 := by
      rw [piNorm_sq hπ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (hπ i).le]
    rw [hl, hr1, one_mul, hr2] at hcs
    exact (sq_le_sq₀ (abs_nonneg _) (piNorm_nonneg π u)).mp (by simpa [sq_abs] using hcs)
  have hWInf_π : limitMatrix π *ᵥ π = (1 : ℝ) • π := by
    rw [limitMatrix_mulVec, hπ_sum]
  exact piOpNorm_eq_of_unit_eigenvec hπ (limitMatrix π) zero_le_one hbound
    (by rw [hπ_norm]; exact one_ne_zero) hWInf_π

/-- Spectral contraction factor $\sigma_W := \vertiii{W - W^\infty}_\pi$. -/
noncomputable def sigmaW [DecidableEq V] (G : Digraph V) [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) : ℝ :=
  piOpNorm (stationaryDist G hG1 hG2)
    (pushWeightMatrix G - limitMatrix (stationaryDist G hG1 hG2))

theorem sigmaW_def [DecidableEq V] (G : Digraph V) [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) :
    sigmaW G hG1 hG2 =
      piOpNorm (stationaryDist G hG1 hG2)
        (pushWeightMatrix G - limitMatrix (stationaryDist G hG1 hG2)) := rfl

theorem sigmaW_nonneg [DecidableEq V] {G : Digraph V} [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) : 0 ≤ sigmaW G hG1 hG2 :=
  piOpNorm_nonneg _ _

/-- Under `(G1)` and `(G2)`, $\sigma_W = \vertiii{W - W^\infty}_\pi < 1$. -/
theorem sigmaW_lt_one [DecidableEq V] {G : Digraph V} [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) : sigmaW G hG1 hG2 < 1 := by
  let W := pushWeightMatrix G
  let π := stationaryDist G hG1 hG2
  obtain ⟨hπ0, hπ_sum0, hWπ0⟩ := stationaryDist_spec hG1 hG2
  have hπ : ∀ i, 0 < π i := hπ0
  have hπ_sum : ∑ i : V, π i = 1 := hπ_sum0
  have hWπ : W *ᵥ π = π := hWπ0
  let S : Matrix V V ℝ := piSimMatrix π W
  let u : V → ℝ := fun i ↦ Real.sqrt (π i)
  let uVec : EuclideanSpace ℝ V := WithLp.toLp 2 u
  have hu_pos : ∀ i, 0 < u i := fun i ↦ Real.sqrt_pos.mpr (hπ i)
  have hu_norm : ‖uVec‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : V, ‖uVec.ofLp i‖ ^ 2 = 1 := by
      simp [uVec, Real.norm_eq_abs, sq_abs, u, Real.sq_sqrt (hπ _).le, hπ_sum]
    rw [hsum, Real.sqrt_one]
  have hSu : S *ᵥ u = u := by
    ext i
    simp only [S, piSimMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, u]
    have hrow : ∑ j : V, W i j * π j = π i := congrFun hWπ i
    have hinv : (Real.sqrt (π i))⁻¹ * Real.sqrt (π i) = 1 :=
      inv_mul_cancel₀ (hu_pos i).ne'
    have hpi_sq : Real.sqrt (π i) * Real.sqrt (π i) = π i := Real.mul_self_sqrt (hπ i).le
    calc ∑ j : V, (Real.sqrt (π i))⁻¹ * W i j * Real.sqrt (π j) * Real.sqrt (π j)
        = (Real.sqrt (π i))⁻¹ * ∑ j : V, W i j * π j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc _ (Real.sqrt (π j)), Real.mul_self_sqrt (hπ j).le, mul_assoc]
      _ = (Real.sqrt (π i))⁻¹ * π i := by rw [hrow]
      _ = (Real.sqrt (π i))⁻¹ * (Real.sqrt (π i) * Real.sqrt (π i)) := by
          congr 1
          exact hpi_sq.symm
      _ = ((Real.sqrt (π i))⁻¹ * Real.sqrt (π i)) * Real.sqrt (π i) := by ring
      _ = Real.sqrt (π i) := by rw [hinv, one_mul]
  have hSTu : Sᵀ *ᵥ u = u := by
    ext j
    simp only [Matrix.transpose_apply, S, piSimMatrix, Matrix.of_apply, Matrix.mulVec,
      dotProduct, u]
    calc ∑ i : V, (Real.sqrt (π i))⁻¹ * W i j * Real.sqrt (π j) * Real.sqrt (π i)
        = (∑ i : V, W i j) * Real.sqrt (π j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinv : (Real.sqrt (π i))⁻¹ * Real.sqrt (π i) = 1 :=
            inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ i))
          calc (Real.sqrt (π i))⁻¹ * W i j * Real.sqrt (π j) * Real.sqrt (π i)
              = ((Real.sqrt (π i))⁻¹ * Real.sqrt (π i)) * (W i j * Real.sqrt (π j)) := by ring
            _ = W i j * Real.sqrt (π j) := by rw [hinv, one_mul]
      _ = Real.sqrt (π j) := by rw [sum_col_pushWeightMatrix hG1 j, one_mul]
  have hS_prim : S.IsPrimitive := by
    obtain ⟨hW_nn, k, hk, hWk⟩ := pushWeightMatrix_isPrimitive hG1 hG2
    refine ⟨fun i j ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu_pos i).le) (hW_nn i j))
      (hu_pos j).le, k, hk, fun i j ↦ ?_⟩
    rw [← piSimMatrix_pow hπ W k, piSimMatrix, Matrix.of_apply]
    exact mul_pos (mul_pos (inv_pos.mpr (hu_pos i)) (hWk i j)) (hu_pos j)
  let M : Matrix V V ℝ := Sᵀ * S
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMu : M *ᵥ u = u := by
    rw [← Matrix.mulVec_mulVec, hSu, hSTu]
  have hM_prim : M.IsPrimitive := by
    obtain ⟨hS_nn, k, hk, hSk⟩ := hS_prim
    let dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ S i i
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_inf'_iff Finset.univ_nonempty]
      intro i _
      simp only [S, piSimMatrix, Matrix.of_apply]
      exact mul_pos (mul_pos (inv_pos.mpr (hu_pos i))
        (pushWeightMatrix_diag_pos hG1 i)) (hu_pos i)
    have hSM : ∀ a b : V, dmin * S a b ≤ M a b := by
      intro a b
      dsimp only [M]
      rw [Matrix.mul_apply]
      have hterm : dmin * S a b ≤ Sᵀ a a * S a b :=
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ a)) (hS_nn a b)
      exact hterm.trans (Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (hS_nn l a) (hS_nn l b)) (Finset.mem_univ a))
    have hpowM : ∀ m : ℕ, ∀ a b : V, dmin ^ m * (S ^ m) a b ≤ (M ^ m) a b := by
      intro m
      induction m with
      | zero =>
        intro a b
        by_cases hab : a = b <;> simp [hab]
      | succ m ih =>
        intro a b
        simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hM_nn : ∀ x y, 0 ≤ M x y := fun x y ↦
          Finset.sum_nonneg fun z _ ↦ mul_nonneg (hS_nn z x) (hS_nn z y)
        calc dmin * dmin ^ m * (S a l * (S ^ m) l b)
            = (dmin * S a l) * (dmin ^ m * (S ^ m) l b) := by ring
          _ ≤ M a l * (M ^ m) l b :=
              mul_le_mul (hSM a l) (ih l b)
                (mul_nonneg (pow_nonneg hdmin_pos.le m) (Matrix.pow_apply_nonneg hS_nn m l b))
                (hM_nn a l)
    refine ⟨fun a b ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (hS_nn z a) (hS_nn z b),
      k, hk, fun a b ↦ lt_of_lt_of_le (mul_pos (pow_pos hdmin_pos k) (hSk a b)) (hpowM k a b)⟩
  let b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V) := hM_herm.eigenvectorBasis
  let ev : V → ℝ := hM_herm.eigenvalues
  have hev_lt : ∀ j : V, ev j ≠ 1 → ev j < 1 := by
    intro j hj
    have hbj_ne : (⇑(b j) : V → ℝ) ≠ 0 := by
      intro h0
      have hn := b.orthonormal.1 j
      have hbj0 : b j = 0 := by
        ext i
        exact congrFun h0 i
      rw [hbj0, norm_zero] at hn
      exact zero_ne_one hn
    let zb : V → ℂ := fun i ↦ ((b j).ofLp i : ℂ)
    have hMb : M.map (algebraMap ℝ ℂ) *ᵥ zb = ((ev j : ℂ)) • zb := by
      ext i
      have hreal := congrFun (hM_herm.mulVec_eigenvectorBasis j) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, zb] at hreal ⊢
      have hcast : ((∑ x : V, M i x * (b j).ofLp x : ℝ) : ℂ) =
          ((ev j * (b j).ofLp i : ℝ) : ℂ) := congrArg (algebraMap ℝ ℂ) hreal
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hcast
    have hlt := hM_prim.norm_lt_of_mulVec_eq_smul hu_pos
      (by simpa only [one_smul] using hMu)
      (fun h ↦ hbj_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i)))
      hMb (Complex.ofReal_ne_one.mpr hj)
    rw [Complex.norm_real, Real.norm_eq_abs] at hlt
    exact (abs_lt.mp hlt).2
  let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun j ↦ if ev j = 1 then 0 else max 0 (ev j)
  have hrmax_nonneg : 0 ≤ rmax := by
    obtain ⟨j₀⟩ := ‹Nonempty V›
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ j₀))
    split_ifs <;> simp
  have hrmax_lt : rmax < 1 := by
    rw [Finset.sup'_lt_iff Finset.univ_nonempty]
    intro j _
    split_ifs with hj
    · exact zero_lt_one
    · exact max_lt zero_lt_one (hev_lt j hj)
  have hdiff_sim : piSimMatrix π (W - limitMatrix π) = S - Matrix.of fun i j ↦ u i * u j := by
    ext i j
    simp only [piSimMatrix, Matrix.sub_apply, Matrix.of_apply, limitMatrix_apply, S, u]
    have hinv : (Real.sqrt (π i))⁻¹ * Real.sqrt (π i) = 1 :=
      inv_mul_cancel₀ (hu_pos i).ne'
    have hpi_sq : Real.sqrt (π i) * Real.sqrt (π i) = π i := Real.mul_self_sqrt (hπ i).le
    have h1 : (Real.sqrt (π i))⁻¹ * π i * Real.sqrt (π j) = Real.sqrt (π i) * Real.sqrt (π j) := by
      calc (Real.sqrt (π i))⁻¹ * π i * Real.sqrt (π j)
          = (Real.sqrt (π i))⁻¹ * (Real.sqrt (π i) * Real.sqrt (π i)) * Real.sqrt (π j) := by
              rw [hpi_sq]
        _ = ((Real.sqrt (π i))⁻¹ * Real.sqrt (π i)) * (Real.sqrt (π i) * Real.sqrt (π j)) := by ring
        _ = Real.sqrt (π i) * Real.sqrt (π j) := by rw [hinv, one_mul]
    rw [mul_sub, sub_mul, h1]
  have hop : piOpNorm π (W - limitMatrix π) ≤ Real.sqrt rmax := by
    rw [piOpNorm, hdiff_sim]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    let c : ℝ := ⟪uVec, x⟫_ℝ
    let y : EuclideanSpace ℝ V := x - c • uVec
    have hy_orth : ⟪uVec, y⟫_ℝ = 0 := by
      simp only [y, c, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
        one_pow, mul_one, sub_self]
    have hy_norm : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hpyth : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖c • uVec‖ ^ 2 := by
        have hx_eq : x = y + c • uVec := (sub_add_cancel x (c • uVec)).symm
        conv_lhs => rw [hx_eq]
        rw [norm_add_sq_real, inner_smul_right, real_inner_comm uVec y, hy_orth, mul_zero,
          mul_zero, add_zero]
      linarith [sq_nonneg ‖c • uVec‖]
    have hact : Matrix.toLpLin 2 2 (S - Matrix.of fun i j ↦ u i * u j) x =
        Matrix.toLpLin 2 2 S y := by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.mulVec,
        dotProduct, y, c, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, uVec, WithLp.ofLp_toLp, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      have hSu_i : ∑ j : V, S i j * u j = u i := congrFun hSu i
      calc ∑ j : V, (S i j - u i * u j) * x.ofLp j
          = ∑ j : V, S i j * x.ofLp j - u i * ∑ j : V, x.ofLp j * u j := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : V, S i j * x.ofLp j - (∑ j : V, x.ofLp j * u j) * (∑ j : V, S i j * u j) := by
            rw [hSu_i, mul_comm]
        _ = ∑ j : V, S i j * (x.ofLp j - (∑ l : V, x.ofLp l * u l) * u j) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [LinearMap.coe_toContinuousLinearMap', hact]
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt hrmax_nonneg]
    have hinner_M : ‖Matrix.toLpLin 2 2 S y‖ ^ 2 = ⟪y, Matrix.toLpLin 2 2 M y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        M, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hparseval_y : ∑ j : V, ⟪b j, y⟫_ℝ ^ 2 = ‖y‖ ^ 2 := by
      have hsq : ‖b.repr y‖ ^ 2 = ∑ j : V, ⟪b j, y⟫_ℝ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, b.repr_apply_apply]
      rw [← hsq, b.repr.norm_map]
    have hspec : ⟪y, Matrix.toLpLin 2 2 M y⟫_ℝ = ∑ j : V, ev j * ⟪b j, y⟫_ℝ ^ 2 := by
      have hy_repr : y = ∑ j : V, ⟪b j, y⟫_ℝ • b j := by
        have hs := (b.sum_repr y).symm
        simp only [b.repr_apply_apply] at hs
        exact hs
      conv_lhs => rw [hy_repr]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heig : Matrix.toLpLin 2 2 M (b j) = ev j • b j := by
        ext i
        simpa [Matrix.toLpLin_apply] using congrFun (hM_herm.mulVec_eigenvectorBasis j) i
      rw [map_smul, heig, inner_smul_right, inner_smul_right, sum_inner]
      have horth_sum : ∑ l : V, ⟪⟪b l, y⟫_ℝ • b l, b j⟫_ℝ = ⟪b j, y⟫_ℝ := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
            b.orthonormal.1 j, one_pow, mul_one]
        · intro l _ hlj
          rw [inner_smul_left, starRingEnd_apply, star_trivial, b.orthonormal.2 hlj, mul_zero]
        · intro hj_mem
          exact absurd (Finset.mem_univ j) hj_mem
      rw [horth_sum]
      ring
    rw [hinner_M, hspec]
    calc ∑ j : V, ev j * ⟪b j, y⟫_ℝ ^ 2
        ≤ ∑ j : V, rmax * ⟪b j, y⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : ev j = 1
          · have hbj_eig : M *ᵥ (b j).ofLp = (1 : ℝ) • (b j).ofLp := by
              simpa only [b, ev, hj, one_smul] using hM_herm.mulVec_eigenvectorBasis j
            obtain ⟨c₀, hc₀⟩ := hM_prim.isIrreducible.exists_eq_smul_of_mulVec_eq_smul
              (r := (1 : ℝ)) hu_pos
              (by simpa only [one_smul] using hMu) hbj_eig
            have hbj_vec : b j = c₀ • uVec := by
              ext i
              exact congrFun hc₀ i
            have hinner0 : ⟪b j, y⟫_ℝ = 0 := by
              rw [hbj_vec, inner_smul_left, starRingEnd_apply, star_trivial, hy_orth, mul_zero]
            simp [hinner0]
          · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hite : max 0 (ev j) ≤ if ev j = 1 then 0 else max 0 (ev j) := by
              simp [hj]
            exact (le_max_right 0 (ev j)).trans
              (hite.trans (Finset.le_sup' (f := fun l ↦ if ev l = 1 then 0 else max 0 (ev l))
                (Finset.mem_univ j)))
      _ = rmax * ∑ j : V, ⟪b j, y⟫_ℝ ^ 2 := by rw [← Finset.mul_sum]
      _ = rmax * ‖y‖ ^ 2 := by rw [hparseval_y]
      _ ≤ rmax * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hy_norm hrmax_nonneg
  exact hop.trans_lt ((Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hrmax_lt))

/-! ### Push-sum weight trajectory $y(t)$ (`\eqref{eq-2-40}`) and uniform inverse bound $\delta$ -/

/-- Push-sum weight trajectory $y(t) \in \mathbb{R}^V$ initialized at $y(0) = 1_n$ and updated by
$y(t+1) = W y(t)$ (`\eqref{eq-2-1}`/`\eqref{eq-2-2}`). -/
def ySeq (W : Matrix V V ℝ) : ℕ → V → ℝ
  | 0 => fun _ ↦ 1
  | t + 1 => W *ᵥ ySeq W t

@[simp]
theorem ySeq_zero (W : Matrix V V ℝ) : ySeq W 0 = fun _ ↦ 1 := rfl

@[simp]
theorem ySeq_succ (W : Matrix V V ℝ) (t : ℕ) : ySeq W (t + 1) = W *ᵥ ySeq W t := rfl

theorem ySeq_eq_pow_mulVec [DecidableEq V] (W : Matrix V V ℝ) (t : ℕ) :
    ySeq W t = (W ^ t) *ᵥ fun _ ↦ 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [ySeq_succ, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Positivity $y_i(t) > 0$ for all $t \in \mathbb{N}$ and $i \in V$ (line 266). -/
theorem ySeq_pos {G : Digraph V} (hG1 : HasSelfLoops G) (t : ℕ) (i : V) :
    0 < ySeq (pushWeightMatrix G) t i := by
  induction t generalizing i with
  | zero => exact zero_lt_one
  | succ t ih =>
    rw [ySeq_succ, Matrix.mulVec, dotProduct]
    refine lt_of_lt_of_le
      (mul_pos (pushWeightMatrix_diag_pos hG1 i) (ih i))
      (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (pushWeightMatrix_nonneg G i j) (ih j).le)
        (Finset.mem_univ i))

/-- Sum conservation $\sum_{i \in V} y_i(t) = |V|$ for all $t \in \mathbb{N}$. -/
theorem sum_ySeq {G : Digraph V} (hG1 : HasSelfLoops G) (t : ℕ) :
    ∑ i : V, ySeq (pushWeightMatrix G) t i = (Fintype.card V : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [ySeq_succ, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hcol : ∀ j : V, (∑ i : V, pushWeightMatrix G i j * ySeq (pushWeightMatrix G) t j) =
        ySeq (pushWeightMatrix G) t j := fun j ↦ by
      rw [← Finset.sum_mul, sum_col_pushWeightMatrix hG1 j, one_mul]
    simp_rw [hcol, ih]

/-- Equation `\eqref{eq-2-40}`: $\|y(t) - n\pi\|_\pi \le \sigma_W^t \|1_n - n\pi\|_\pi$ for all
$t \in \mathbb{N}$. -/
theorem piNorm_ySeq_sub_le [DecidableEq V] {G : Digraph V} [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) (t : ℕ) :
    piNorm (stationaryDist G hG1 hG2)
        (ySeq (pushWeightMatrix G) t - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) ≤
      (sigmaW G hG1 hG2) ^ t *
        piNorm (stationaryDist G hG1 hG2)
          ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) := by
  let W := pushWeightMatrix G
  let π := stationaryDist G hG1 hG2
  let WInf := limitMatrix π
  obtain ⟨hπ0, hπ_sum0, hWπ0⟩ := stationaryDist_spec hG1 hG2
  have hπ : ∀ i, 0 < π i := hπ0
  have hπ_sum : ∑ i : V, π i = 1 := hπ_sum0
  have hWπ : W *ᵥ π = π := hWπ0
  have hpow_id : ∀ k : ℕ, (W - WInf) ^ k *ᵥ ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • π) =
      ySeq W k - (Fintype.card V : ℝ) • π := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub_mul : ∀ v : V → ℝ, (W - WInf) *ᵥ v = W *ᵥ v - WInf *ᵥ v := fun v ↦ by
        ext i
        simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hsub_mul, ySeq_succ, limitMatrix_mulVec]
      have hsum_diff : ∑ j : V, (ySeq W k - (Fintype.card V : ℝ) • π) j = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        rw [sum_ySeq hG1 k, hπ_sum, mul_one, sub_self]
      rw [hsum_diff, zero_smul, sub_zero, Matrix.mulVec_sub, Matrix.mulVec_smul, hWπ]
  rw [← hpow_id t]
  exact (piNorm_mulVec_le hπ _ _).trans
    (mul_le_mul_of_nonneg_right (piOpNorm_pow_le hπ (W - WInf) t) (piNorm_nonneg π _))

/-- Uniqueness of the stationary probability distribution $\pi$: any vector $q : V \to \mathbb{R}$
with $\sum_i q_i = 1$ and $W q = q$ equals `stationaryDist G hG1 hG2`. -/
theorem stationaryDist_unique {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) {q : V → ℝ}
    (hq_sum : ∑ i : V, q i = 1) (hWq : pushWeightMatrix G *ᵥ q = q) :
    stationaryDist G hG1 hG2 = q := by
  classical
  obtain ⟨hπ, hπ_sum, hWπ⟩ := stationaryDist_spec hG1 hG2
  have hsub : (pushWeightMatrix G - limitMatrix (stationaryDist G hG1 hG2)) *ᵥ
      (stationaryDist G hG1 hG2 - q) = stationaryDist G hG1 hG2 - q := by
    have hdiff_sum : ∑ j : V, (stationaryDist G hG1 hG2 - q) j = 0 := by
      simp [Finset.sum_sub_distrib, hπ_sum, hq_sum]
    have hsub_mul : (pushWeightMatrix G - limitMatrix (stationaryDist G hG1 hG2)) *ᵥ
        (stationaryDist G hG1 hG2 - q) =
        pushWeightMatrix G *ᵥ (stationaryDist G hG1 hG2 - q) -
          limitMatrix (stationaryDist G hG1 hG2) *ᵥ (stationaryDist G hG1 hG2 - q) := by
      ext i
      simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [hsub_mul, limitMatrix_mulVec, hdiff_sum, zero_smul, sub_zero, Matrix.mulVec_sub, hWπ, hWq]
  have hnorm_le := piNorm_mulVec_le hπ
    (pushWeightMatrix G - limitMatrix (stationaryDist G hG1 hG2)) (stationaryDist G hG1 hG2 - q)
  rw [hsub, ← sigmaW_def] at hnorm_le
  have hnorm_zero : piNorm (stationaryDist G hG1 hG2) (stationaryDist G hG1 hG2 - q) = 0 := by
    by_contra hne
    have hpos : 0 < piNorm (stationaryDist G hG1 hG2) (stationaryDist G hG1 hG2 - q) :=
      lt_of_le_of_ne (piNorm_nonneg _ _) (Ne.symm hne)
    have hlt := mul_lt_mul_of_pos_right (sigmaW_lt_one hG1 hG2) hpos
    linarith
  have hsq : piNorm (stationaryDist G hG1 hG2) (stationaryDist G hG1 hG2 - q) ^ 2 = 0 := by
    rw [hnorm_zero, sq, zero_mul]
  rw [piNorm_sq hπ] at hsq
  ext i
  have hnn : ∀ j ∈ (Finset.univ : Finset V),
      0 ≤ (stationaryDist G hG1 hG2 j)⁻¹ * (stationaryDist G hG1 hG2 - q) j ^ 2 :=
    fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hπ j).le) (sq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsq i (Finset.mem_univ i)
  have hsq_i : (stationaryDist G hG1 hG2 - q) i ^ 2 = 0 :=
    (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (hπ i).ne')
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_i)

/-- Uniform positivity lower bound on $y_i(t)$ across all $(t, i) \in \mathbb{N} \times V$. -/
theorem exists_ySeq_lower_bound {G : Digraph V} [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : ℕ) (i : V), c ≤ ySeq (pushWeightMatrix G) t i := by
  classical
  let W := pushWeightMatrix G
  let π := stationaryDist G hG1 hG2
  obtain ⟨hπ0, -, -⟩ := stationaryDist_spec hG1 hG2
  have hπ : ∀ i, 0 < π i := hπ0
  let n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty π
  have hpmin : 0 < pmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hπ i
  let pmax : ℝ := Finset.univ.sup' Finset.univ_nonempty π
  have hpmax : 0 < pmax := lt_of_lt_of_le hpmin
    ((Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary V))).trans
      (Finset.le_sup' _ (Finset.mem_univ (Classical.arbitrary V))))
  let C0 : ℝ := Real.sqrt pmax *
    piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π)
  have hdiff_le : ∀ (t : ℕ) (i : V), |ySeq W t i - n * π i| ≤ (sigmaW G hG1 hG2) ^ t * C0 := by
    intro t i
    have hcomp : (ySeq W t i - n * π i) ^ 2 ≤
        pmax * piNorm π (ySeq W t - n • π) ^ 2 := by
      rw [piNorm_sq hπ, Finset.mul_sum]
      have hterm : (ySeq W t i - n * π i) ^ 2 ≤
          pmax * ((π i)⁻¹ * (ySeq W t - n • π) i ^ 2) := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hpi_le : π i ≤ pmax := Finset.le_sup' π (Finset.mem_univ i)
        calc (ySeq W t i - n * π i) ^ 2
            = (π i) * ((π i)⁻¹ * (ySeq W t i - n * π i) ^ 2) := by
              rw [← mul_assoc, mul_inv_cancel₀ (hπ i).ne', one_mul]
          _ ≤ pmax * ((π i)⁻¹ * (ySeq W t i - n * π i) ^ 2) :=
              mul_le_mul_of_nonneg_right hpi_le
                (mul_nonneg (inv_nonneg.mpr (hπ i).le) (sq_nonneg _))
      exact hterm.trans (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg hpmax.le (mul_nonneg (inv_nonneg.mpr (hπ j).le) (sq_nonneg _)))
        (Finset.mem_univ i))
    have habs : |ySeq W t i - n * π i| ≤ Real.sqrt pmax * piNorm π (ySeq W t - n • π) := by
      refine (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (piNorm_nonneg π _))).mp ?_
      rw [sq_abs, mul_pow, Real.sq_sqrt hpmax.le]
      exact hcomp
    calc |ySeq W t i - n * π i|
        ≤ Real.sqrt pmax * piNorm π (ySeq W t - n • π) := habs
      _ ≤ Real.sqrt pmax * ((sigmaW G hG1 hG2) ^ t *
            piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π)) :=
          mul_le_mul_of_nonneg_left (piNorm_ySeq_sub_le hG1 hG2 t) (Real.sqrt_nonneg _)
      _ = (sigmaW G hG1 hG2) ^ t * C0 := by ring
  have hlim : Tendsto (fun t : ℕ ↦ (sigmaW G hG1 hG2) ^ t * C0) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sigmaW_nonneg hG1 hG2)
        (sigmaW_lt_one hG1 hG2)).mul_const C0
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (n * pmin / 2) (by positivity)
  let prefixSet : Finset (ℕ × V) := Finset.range (T + 1) ×ˢ Finset.univ
  have hprefixSet : prefixSet.Nonempty :=
    ⟨(0, Classical.arbitrary V), Finset.mk_mem_product (Finset.mem_range.mpr (Nat.zero_lt_succ T))
      (Finset.mem_univ _)⟩
  let prefixMin : ℝ := prefixSet.inf' hprefixSet fun p ↦ ySeq W p.1 p.2
  have hprefix_pos : 0 < prefixMin :=
    (Finset.lt_inf'_iff hprefixSet).mpr fun p _ ↦ ySeq_pos hG1 p.1 p.2
  refine ⟨min (n * pmin / 2) prefixMin, lt_min (by positivity) hprefix_pos, fun t i ↦ ?_⟩
  by_cases ht : T ≤ t
  · have hdist := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (pow_nonneg (sigmaW_nonneg hG1 hG2) t)
        (mul_nonneg (Real.sqrt_nonneg _) (piNorm_nonneg π _)))] at hdist
    have h1 := (abs_le.mp (hdiff_le t i)).1
    have h2 : n * pmin ≤ n * π i :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le π (Finset.mem_univ i)) hn.le
    exact (min_le_left _ _).trans (by linarith)
  · have hmem : (t, i) ∈ prefixSet :=
      Finset.mk_mem_product (Finset.mem_range.mpr (by omega)) (Finset.mem_univ i)
    exact (min_le_right _ _).trans (Finset.inf'_le _ hmem)

/-- Uniform inverse weight bound $\delta := \sup_{t \in \mathbb{N}} \max_{i \in V} y_i(t)^{-1}$
(`\eqref{eq-2-43}`). -/
noncomputable def invYSup (G : Digraph V) : ℝ :=
  ⨆ p : ℕ × V, (ySeq (pushWeightMatrix G) p.1 p.2)⁻¹

theorem invYSup_def (G : Digraph V) :
    invYSup G = ⨆ p : ℕ × V, (ySeq (pushWeightMatrix G) p.1 p.2)⁻¹ := rfl

theorem inv_ySeq_le_invYSup {G : Digraph V} [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) (t : ℕ) (i : V) :
    (ySeq (pushWeightMatrix G) t i)⁻¹ ≤ invYSup G := by
  obtain ⟨c, hc, hlb⟩ := exists_ySeq_lower_bound hG1 hG2
  have hbdd : BddAbove (Set.range fun p : ℕ × V ↦ (ySeq (pushWeightMatrix G) p.1 p.2)⁻¹) := by
    refine ⟨c⁻¹, ?_⟩
    rintro _ ⟨⟨s, j⟩, rfl⟩
    exact inv_anti₀ hc (hlb s j)
  exact le_ciSup hbdd (t, i)

theorem one_le_invYSup {G : Digraph V} [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) : 1 ≤ invYSup G := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have h0 : (ySeq (pushWeightMatrix G) 0 i₀)⁻¹ = 1 := by simp
  rw [← h0]
  exact inv_ySeq_le_invYSup hG1 hG2 0 i₀

theorem invYSup_pos {G : Digraph V} [Nonempty V] (hG1 : HasSelfLoops G)
    (hG2 : IsStronglyConnected G) : 0 < invYSup G :=
  zero_lt_one.trans_le (one_le_invYSup hG1 hG2)

end DigraphFinite

end Papers.arxiv_2302_08779
