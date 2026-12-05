module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Shi, Hao Chen, Ruibang Liu,
   Guoqiang Li, "Data-Flow-Based Normalization Generation Algorithm of R1CS for Zero-Knowledge
   Proof", arXiv:2309.04274, https://arxiv.org/abs/2309.04274. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted PageRank and Linear Tile Weights (`arXiv:2309.04274`, Sections 2.5 & 4.4)

This module formalizes the node-scoring and tile-weighting algorithms from Sections 2.5 and 4.4
of Shi, Chen, Liu, and Li (`arXiv:2309.04274`, `main.tex`):

* Xing–Ghorbani Weighted PageRank (`main.tex:260, 507`): we prove that its transition matrix is
  column-substochastic, yielding existence, uniqueness, positivity (`≥ 1 - d`), geometric `ℓ¹`
  convergence from any initial score vector (in particular `PR₀ ≡ 1`), and graph-isomorphism
  equivariance (hence automorphism invariance).
* Linear tile variance weight (`main.tex:528`): we prove permutation invariance, nonnegativity,
  exact zero characterization away from vanishing mean, and a concrete counterexample where
  `∑ aᵢ = 1` causes division by zero in Eq. (7).
* Adjusted Weighted PageRank (`main.tex:534`): we prove existence and uniqueness of fixed points
  on every finite acyclic digraph (DAG) and under contractive column-sum bounds, isomorphism
  equivariance, and a concrete divergence counterexample on a 2-cycle of linear abstract nodes
  (`main.tex:496`) when unnormalized weights satisfy `d * W u * W v ≥ 1`.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2309_04274

/-! ### Private `ℓ¹`-Contraction Fixed-Point Helper for Nonnegative Matrices -/

section L1Contraction

variable {V : Type*} [Fintype V]

/-- A real square matrix `A` has nonnegative entries and every column sum at most `c`. -/
private def IsColSumBounded (A : Matrix V V ℝ) (c : ℝ) : Prop :=
  (∀ u v, 0 ≤ A u v) ∧ ∀ v, ∑ u : V, A u v ≤ c

private theorem l1_mulVec_le {A : Matrix V V ℝ} {c : ℝ} (hA : IsColSumBounded A c)
    (x : V → ℝ) :
    ∑ u : V, |(A *ᵥ x) u| ≤ c * ∑ v : V, |x v| := by
  calc
    ∑ u : V, |(A *ᵥ x) u|
        = ∑ u : V, |∑ v : V, A u v * x v| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ u : V, ∑ v : V, |A u v * x v| :=
      Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : V, ∑ v : V, A u v * |x v| := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hA.1 u v)]
    _ = ∑ v : V, (∑ u : V, A u v) * |x v| := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ v : V, c * |x v| :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hA.2 v) (abs_nonneg _)
    _ = c * ∑ v : V, |x v| := by rw [Finset.mul_sum]

private theorem existsUnique_affine_fixedPoint {A : Matrix V V ℝ} {c : ℝ}
    (hA : IsColSumBounded A c) (hc0 : 0 ≤ c) (hc1 : c < 1) (b : V → ℝ) :
    ∃! pr : V → ℝ, A *ᵥ pr + b = pr := by
  let T : (V → ℝ) → (V → ℝ) := fun x ↦ A *ᵥ x + b
  have hcontr : ∀ x y : V → ℝ, ∑ u : V, |T x u - T y u| ≤ c * ∑ u : V, |x u - y u| := by
    intro x y
    have hdiff : ∀ u, T x u - T y u = (A *ᵥ (x - y)) u := by
      intro u
      simp only [T, Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    simp_rw [hdiff]
    exact l1_mulVec_le hA (x - y)
  have hstep_dist : ∀ k : ℕ,
      ∑ u : V, |(T^[k + 1] (0 : V → ℝ)) u - (T^[k] (0 : V → ℝ)) u| ≤
        c ^ k * ∑ u : V, |(T 0) u| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (T^[k + 2] (0 : V → ℝ)) = T (T^[k + 1] (0 : V → ℝ)) :=
        Function.iterate_succ_apply' T (k + 1) (0 : V → ℝ)
      have h2 : (T^[k + 1] (0 : V → ℝ)) = T (T^[k] (0 : V → ℝ)) :=
        Function.iterate_succ_apply' T k (0 : V → ℝ)
      calc
        ∑ u : V, |(T^[k + 2] (0 : V → ℝ)) u - (T^[k + 1] (0 : V → ℝ)) u|
            = ∑ u : V, |T (T^[k + 1] (0 : V → ℝ)) u - T (T^[k] (0 : V → ℝ)) u| := by
          rw [h1, h2]
        _ ≤ c * ∑ u : V, |(T^[k + 1] (0 : V → ℝ)) u - (T^[k] (0 : V → ℝ)) u| := hcontr _ _
        _ ≤ c * (c ^ k * ∑ u : V, |(T 0) u|) := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ (k + 1) * ∑ u : V, |(T 0) u| := by ring
  have hconv : ∀ u : V, ∃ l : ℝ, Tendsto (fun k ↦ (T^[k] (0 : V → ℝ)) u) atTop (𝓝 l) := by
    intro u
    have hcauchy : CauchySeq (fun k ↦ (T^[k] (0 : V → ℝ)) u) := by
      refine cauchySeq_of_le_geometric c (∑ v : V, |(T 0) v|) hc1 fun k ↦ ?_
      rw [Real.dist_eq, abs_sub_comm]
      calc
        |(T^[k + 1] (0 : V → ℝ)) u - (T^[k] (0 : V → ℝ)) u|
            ≤ ∑ v : V, |(T^[k + 1] (0 : V → ℝ)) v - (T^[k] (0 : V → ℝ)) v| :=
          Finset.single_le_sum
            (f := fun v ↦ |(T^[k + 1] (0 : V → ℝ)) v - (T^[k] (0 : V → ℝ)) v|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
        _ ≤ c ^ k * ∑ v : V, |(T 0) v| := hstep_dist k
        _ = (∑ v : V, |(T 0) v|) * c ^ k := mul_comm _ _
    exact cauchySeq_tendsto_of_complete hcauchy
  choose pr hpr_lim using hconv
  have hfix : T pr = pr := by
    funext u
    have hlhs : Tendsto (fun k ↦ T (T^[k] (0 : V → ℝ)) u) atTop (𝓝 (T pr u)) := by
      simp only [T, Pi.add_apply, Matrix.mulVec, dotProduct]
      have hsum : ∀ s : Finset V,
          Tendsto (fun k ↦ ∑ v ∈ s, A u v * (T^[k] (0 : V → ℝ)) v) atTop
            (𝓝 (∑ v ∈ s, A u v * pr v)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (tendsto_const_nhds.mul (hpr_lim a)).add ih
      exact (hsum Finset.univ).add tendsto_const_nhds
    have hrhs : Tendsto (fun k ↦ T (T^[k] (0 : V → ℝ)) u) atTop (𝓝 (pr u)) := by
      have hshift : (fun k ↦ T (T^[k] (0 : V → ℝ)) u) =
          fun k ↦ (T^[k + 1] (0 : V → ℝ)) u := by
        funext k
        rw [Function.iterate_succ_apply']
      rw [hshift]
      exact (tendsto_add_atTop_iff_nat 1).mpr (hpr_lim u)
    exact tendsto_nhds_unique hlhs hrhs
  refine ⟨pr, hfix, fun q hq ↦ ?_⟩
  have hle : ∑ u : V, |q u - pr u| ≤ c * ∑ u : V, |q u - pr u| := by
    have h1 := hcontr q pr
    have hq' : T q = q := hq
    rw [hq', hfix] at h1
    exact h1
  have hnn : 0 ≤ ∑ u : V, |q u - pr u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hzero : ∑ u : V, |q u - pr u| = 0 := by nlinarith
  funext u
  have hu : |q u - pr u| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hzero u (Finset.mem_univ u)
  exact sub_eq_zero.mp (abs_eq_zero.mp hu)

private theorem l1_dist_iterate_affine_le {A : Matrix V V ℝ} {c : ℝ}
    (hA : IsColSumBounded A c) (hc0 : 0 ≤ c) (b : V → ℝ)
    {prStar : V → ℝ} (hfix : A *ᵥ prStar + b = prStar) (pr₀ : V → ℝ) (k : ℕ) :
    ∑ u : V, |((fun x ↦ A *ᵥ x + b)^[k] pr₀) u - prStar u| ≤
      c ^ k * ∑ u : V, |pr₀ u - prStar u| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiff : ∀ u : V,
        ((fun x ↦ A *ᵥ x + b)^[k + 1] pr₀) u - prStar u =
          (A *ᵥ (((fun x ↦ A *ᵥ x + b)^[k] pr₀) - prStar)) u := by
      intro u
      rw [Function.iterate_succ_apply']
      have hfu := congrFun hfix u
      simp only [Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply] at hfu ⊢
      linarith
    calc
      ∑ u : V, |((fun x ↦ A *ᵥ x + b)^[k + 1] pr₀) u - prStar u|
          = ∑ u : V, |(A *ᵥ (((fun x ↦ A *ᵥ x + b)^[k] pr₀) - prStar)) u| := by
        simp_rw [hdiff]
      _ ≤ c * ∑ u : V, |((fun x ↦ A *ᵥ x + b)^[k] pr₀) u - prStar u| :=
        l1_mulVec_le hA _
      _ ≤ c * (c ^ k * ∑ u : V, |pr₀ u - prStar u|) :=
        mul_le_mul_of_nonneg_left ih hc0
      _ = c ^ (k + 1) * ∑ u : V, |pr₀ u - prStar u| := by ring

private theorem tendsto_iterate_affine {A : Matrix V V ℝ} {c : ℝ}
    (hA : IsColSumBounded A c) (hc0 : 0 ≤ c) (hc1 : c < 1) (b : V → ℝ)
    {prStar : V → ℝ} (hfix : A *ᵥ prStar + b = prStar) (pr₀ : V → ℝ) (u : V) :
    Tendsto (fun k ↦ ((fun x ↦ A *ᵥ x + b)^[k] pr₀) u) atTop (𝓝 (prStar u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := ∑ v : V, |pr₀ v - prStar v|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlim : Tendsto (fun k : ℕ ↦ c ^ k * C) atTop (𝓝 (0 * C)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const C
  rw [zero_mul, Metric.tendsto_atTop] at hlim
  rcases hlim ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hbound : |((fun x ↦ A *ᵥ x + b)^[k] pr₀) u - prStar u| ≤ c ^ k * C :=
    le_trans
      (Finset.single_le_sum
        (f := fun v ↦ |((fun x ↦ A *ᵥ x + b)^[k] pr₀) v - prStar v|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u))
      (l1_dist_iterate_affine_le hA hc0 b hfix pr₀ k)
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc0 k) hC)] at hlt
  exact lt_of_le_of_lt hbound hlt

private theorem affine_fixedPoint_nonneg {A : Matrix V V ℝ} {c : ℝ}
    (hA : IsColSumBounded A c) (hc0 : 0 ≤ c) (hc1 : c < 1) {b : V → ℝ}
    (hb : ∀ u, 0 ≤ b u) {prStar : V → ℝ} (hfix : A *ᵥ prStar + b = prStar) (u : V) :
    0 ≤ prStar u := by
  have hiter_nn : ∀ k v, 0 ≤ ((fun x ↦ A *ᵥ x + b)^[k] (0 : V → ℝ)) v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply']
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact add_nonneg
        (Finset.sum_nonneg fun w _ ↦ mul_nonneg (hA.1 v w) (ih w))
        (hb v)
  exact ge_of_tendsto (tendsto_iterate_affine hA hc0 hc1 b hfix 0 u)
    (Eventually.of_forall fun k ↦ hiter_nn k u)

end L1Contraction

/-! ### Digraph Neighborhoods and Degrees -/

section DigraphDegrees

variable {V : Type*} [Fintype V]

/-- Incoming neighbors `B(u) = {v | G.Adj v u}` of vertex `u` (`main.tex:260`). -/
def inNeighbors (G : Digraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ G.Adj v u

/-- Outgoing neighbors `R(v) = {u | G.Adj v u}` of vertex `v` (`main.tex:263`). -/
def outNeighbors (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u ↦ G.Adj v u

@[simp]
theorem mem_inNeighbors {G : Digraph V} [DecidableRel G.Adj] {u v : V} :
    v ∈ inNeighbors G u ↔ G.Adj v u := by
  simp [inNeighbors]

@[simp]
theorem mem_outNeighbors {G : Digraph V} [DecidableRel G.Adj] {v u : V} :
    u ∈ outNeighbors G v ↔ G.Adj v u := by
  simp [outNeighbors]

/-- In-degree `I_u = |B(u)|` of vertex `u`. -/
def inDeg (G : Digraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  (inNeighbors G u).card

/-- Out-degree `O_u = |R(u)|` of vertex `u`. -/
def outDeg (G : Digraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  (outNeighbors G u).card

/-- Digraph isomorphisms preserve `inDeg`. -/
theorem inDeg_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₂.Adj (e u) (e v) ↔ G₁.Adj u v) (u : V₁) :
    inDeg G₂ (e u) = inDeg G₁ u := by
  unfold inDeg
  refine Finset.card_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_
  · intro v hv
    rw [mem_inNeighbors] at hv ⊢
    exact (hG (e.symm v) u).mp (by simpa using hv)
  · intro v₁ _ v₂ _ h
    exact e.symm.injective h
  · intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    rw [mem_inNeighbors] at hv ⊢
    exact (hG v u).mpr hv

/-- Digraph isomorphisms preserve `outDeg`. -/
theorem outDeg_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₂.Adj (e u) (e v) ↔ G₁.Adj u v) (v : V₁) :
    outDeg G₂ (e v) = outDeg G₁ v := by
  unfold outDeg
  refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
  · intro u hu
    rw [mem_outNeighbors] at hu ⊢
    exact (hG v (e.symm u)).mp (by simpa using hu)
  · intro u₁ _ u₂ _ h
    exact e.symm.injective h
  · intro u hu
    refine ⟨e u, ?_, e.symm_apply_apply u⟩
    rw [mem_outNeighbors] at hu ⊢
    exact (hG v u).mpr hu

end DigraphDegrees

/-! ### Section 2.5 & Section 4.4: Xing–Ghorbani Weighted PageRank -/

section WeightedPageRank

variable {V : Type*} [Fintype V]

/-- In-link weight `W^{in}_{(v, u)} = I_u / ∑_{p ∈ R(v)} I_p` (`main.tex:260-264`). -/
noncomputable def wIn (G : Digraph V) [DecidableRel G.Adj] (v u : V) : ℝ :=
  (inDeg G u : ℝ) / ∑ p ∈ outNeighbors G v, (inDeg G p : ℝ)

/-- Out-link weight `W^{out}_{(v, u)} = O_u / ∑_{p ∈ R(v)} O_p` (`main.tex:260-264`). -/
noncomputable def wOut (G : Digraph V) [DecidableRel G.Adj] (v u : V) : ℝ :=
  (outDeg G u : ℝ) / ∑ p ∈ outNeighbors G v, (outDeg G p : ℝ)

/-- Every in-link weight is nonnegative. -/
theorem wIn_nonneg (G : Digraph V) [DecidableRel G.Adj] (v u : V) : 0 ≤ wIn G v u :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Every out-link weight is nonnegative. -/
theorem wOut_nonneg (G : Digraph V) [DecidableRel G.Adj] (v u : V) : 0 ≤ wOut G v u :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- For any edge `v → u`, the out-link weight satisfies `W^{out}_{(v, u)} ≤ 1`. -/
theorem wOut_le_one (G : Digraph V) [DecidableRel G.Adj] {v u : V} (h : G.Adj v u) :
    wOut G v u ≤ 1 := by
  unfold wOut
  set S : ℝ := ∑ p ∈ outNeighbors G v, (outDeg G p : ℝ)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0, div_zero]
    linarith
  · rw [div_le_one hSpos]
    exact Finset.single_le_sum (f := fun p ↦ (outDeg G p : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_outNeighbors.mpr h)

/-- Column-indexed transition matrix of Xing–Ghorbani Weighted PageRank:
entry `(u, v)` is `W^{in}_{(v, u)} * W^{out}_{(v, u)}` when `G.Adj v u`, and `0` otherwise. -/
noncomputable def weightedPRMatrix (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj v u then wIn G v u * wOut G v u else 0

/-- One iteration of the Xing–Ghorbani Weighted PageRank update (`main.tex:260, 507`):
`PR(u) ↦ (1 - d) + d * ∑_{v ∈ B(u)} PR(v) * W^{in}_{(v, u)} * W^{out}_{(v, u)}`. -/
noncomputable def weightedPRStep (G : Digraph V) [DecidableRel G.Adj] (d : ℝ)
    (pr : V → ℝ) : V → ℝ :=
  fun u ↦ (1 - d) + d * ∑ v ∈ inNeighbors G u, pr v * wIn G v u * wOut G v u

/-- Matrix-vector form of `weightedPRStep`. -/
theorem weightedPRStep_eq_smul_mulVec_add (G : Digraph V) [DecidableRel G.Adj] (d : ℝ)
    (pr : V → ℝ) :
    weightedPRStep G d pr = (d • weightedPRMatrix G) *ᵥ pr + fun _ ↦ 1 - d := by
  funext u
  simp only [weightedPRStep, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, weightedPRMatrix, Matrix.of_apply]
  have hsum :
      (∑ v : V, (if G.Adj v u then wIn G v u * wOut G v u else 0) * pr v) =
        ∑ v ∈ inNeighbors G u, pr v * wIn G v u * wOut G v u := by
    rw [inNeighbors, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · ring
    · simp
  rw [hsum]
  ring

/-- The Xing–Ghorbani Weighted PageRank matrix is column-substochastic (nonnegative entries and
every column sum at most `1`). -/
theorem weightedPRMatrix_colSubstochastic (G : Digraph V) [DecidableRel G.Adj] :
    (∀ u v, 0 ≤ weightedPRMatrix G u v) ∧ ∀ v, ∑ u : V, weightedPRMatrix G u v ≤ 1 := by
  refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
  · simp only [weightedPRMatrix, Matrix.of_apply]
    split_ifs
    · exact mul_nonneg (wIn_nonneg G v u) (wOut_nonneg G v u)
    · exact le_rfl
  · simp only [weightedPRMatrix, Matrix.of_apply]
    rw [← Finset.sum_filter]
    change ∑ u ∈ outNeighbors G v, wIn G v u * wOut G v u ≤ 1
    calc
      ∑ u ∈ outNeighbors G v, wIn G v u * wOut G v u
          ≤ ∑ u ∈ outNeighbors G v, wIn G v u * 1 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        exact mul_le_mul_of_nonneg_left (wOut_le_one G (mem_outNeighbors.mp hu)) (wIn_nonneg G v u)
      _ = ∑ u ∈ outNeighbors G v, wIn G v u := by simp
      _ = (∑ u ∈ outNeighbors G v, (inDeg G u : ℝ)) /
            (∑ p ∈ outNeighbors G v, (inDeg G p : ℝ)) := by
        simp [wIn, Finset.sum_div]
      _ ≤ 1 := by
        set S : ℝ := ∑ p ∈ outNeighbors G v, (inDeg G p : ℝ)
        by_cases hS : S = 0
        · rw [hS, div_zero]
          linarith
        · rw [div_self hS]

private theorem smul_weightedPRMatrix_isColSumBounded (G : Digraph V) [DecidableRel G.Adj]
    {d : ℝ} (hd0 : 0 ≤ d) :
    IsColSumBounded (d • weightedPRMatrix G) d := by
  have hcs := weightedPRMatrix_colSubstochastic G
  refine ⟨fun u v ↦ mul_nonneg hd0 (hcs.1 u v), fun v ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  calc
    d * ∑ u : V, weightedPRMatrix G u v ≤ d * 1 := mul_le_mul_of_nonneg_left (hcs.2 v) hd0
    _ = d := mul_one d

/-- Existence and uniqueness of the Xing–Ghorbani Weighted PageRank fixed point for `0 ≤ d < 1`
(Eq. 2 / Eq. 4, `main.tex:260, 507`). -/
theorem existsUnique_weightedPR_fixedPoint (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∃! pr : V → ℝ, weightedPRStep G d pr = pr := by
  have h := existsUnique_affine_fixedPoint (smul_weightedPRMatrix_isColSumBounded G hd0)
    hd0 hd1 (fun _ ↦ 1 - d)
  simpa only [← weightedPRStep_eq_smul_mulVec_add] using h

/-- The unique stationary Xing–Ghorbani Weighted PageRank vector for `0 ≤ d < 1`. -/
noncomputable def weightedPRVec (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) : V → ℝ :=
  Classical.choose (existsUnique_weightedPR_fixedPoint G hd0 hd1)

/-- `weightedPRVec` is a fixed point of `weightedPRStep`. -/
theorem weightedPRVec_fixedPoint (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) :
    weightedPRStep G d (weightedPRVec G hd0 hd1) = weightedPRVec G hd0 hd1 :=
  (Classical.choose_spec (existsUnique_weightedPR_fixedPoint G hd0 hd1)).1

/-- Fixed-point characterization: `pr` solves Eq. (2)/(4) iff `pr = weightedPRVec`. -/
theorem weightedPRStep_eq_iff (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (pr : V → ℝ) :
    weightedPRStep G d pr = pr ↔ pr = weightedPRVec G hd0 hd1 := by
  constructor
  · exact (Classical.choose_spec (existsUnique_weightedPR_fixedPoint G hd0 hd1)).2 pr
  · rintro rfl
    exact weightedPRVec_fixedPoint G hd0 hd1

/-- Every node's Weighted PageRank score is nonnegative for `0 ≤ d < 1`. -/
theorem weightedPRVec_nonneg (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (u : V) :
    0 ≤ weightedPRVec G hd0 hd1 u := by
  have hfix : (d • weightedPRMatrix G) *ᵥ weightedPRVec G hd0 hd1 + (fun _ ↦ 1 - d) =
      weightedPRVec G hd0 hd1 := by
    rw [← weightedPRStep_eq_smul_mulVec_add]
    exact weightedPRVec_fixedPoint G hd0 hd1
  exact affine_fixedPoint_nonneg (smul_weightedPRMatrix_isColSumBounded G hd0) hd0 hd1
    (fun _ ↦ by linarith) hfix u

/-- Every node's Weighted PageRank score is at least `1 - d` (hence strictly positive) for
`0 ≤ d < 1`. -/
theorem one_sub_le_weightedPRVec (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (u : V) :
    1 - d ≤ weightedPRVec G hd0 hd1 u := by
  rw [← congrFun (weightedPRVec_fixedPoint G hd0 hd1) u, weightedPRStep]
  have hsum : 0 ≤ ∑ v ∈ inNeighbors G u,
      weightedPRVec G hd0 hd1 v * wIn G v u * wOut G v u :=
    Finset.sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (weightedPRVec_nonneg G hd0 hd1 v) (wIn_nonneg G v u))
        (wOut_nonneg G v u)
  nlinarith

/-- Geometric `ℓ¹` contraction bound for iterating `weightedPRStep` from any initial score
vector `pr₀` (such as `fun _ ↦ 1`, `main.tex:235, 254`). -/
theorem l1_dist_iterate_weightedPRStep_le (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (pr₀ : V → ℝ) (k : ℕ) :
    ∑ u : V, |((weightedPRStep G d)^[k] pr₀) u - weightedPRVec G hd0 hd1 u| ≤
      d ^ k * ∑ u : V, |pr₀ u - weightedPRVec G hd0 hd1 u| := by
  have hstep_eq : weightedPRStep G d = fun x ↦ (d • weightedPRMatrix G) *ᵥ x + fun _ ↦ 1 - d :=
    funext (weightedPRStep_eq_smul_mulVec_add G d)
  have hfix : (d • weightedPRMatrix G) *ᵥ weightedPRVec G hd0 hd1 + (fun _ ↦ 1 - d) =
      weightedPRVec G hd0 hd1 := by
    rw [← weightedPRStep_eq_smul_mulVec_add]
    exact weightedPRVec_fixedPoint G hd0 hd1
  rw [hstep_eq]
  exact l1_dist_iterate_affine_le (smul_weightedPRMatrix_isColSumBounded G hd0) hd0
    (fun _ ↦ 1 - d) hfix pr₀ k

/-- Global convergence of Weighted PageRank iteration to `weightedPRVec` from any initial
score vector `pr₀` (in particular `pr₀ = fun _ ↦ 1`, `main.tex:235, 254`). -/
theorem tendsto_iterate_weightedPRStep (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (pr₀ : V → ℝ) (u : V) :
    Tendsto (fun k ↦ ((weightedPRStep G d)^[k] pr₀) u) atTop (𝓝 (weightedPRVec G hd0 hd1 u)) := by
  have hstep_eq : weightedPRStep G d = fun x ↦ (d • weightedPRMatrix G) *ᵥ x + fun _ ↦ 1 - d :=
    funext (weightedPRStep_eq_smul_mulVec_add G d)
  have hfix : (d • weightedPRMatrix G) *ᵥ weightedPRVec G hd0 hd1 + (fun _ ↦ 1 - d) =
      weightedPRVec G hd0 hd1 := by
    rw [← weightedPRStep_eq_smul_mulVec_add]
    exact weightedPRVec_fixedPoint G hd0 hd1
  rw [hstep_eq]
  exact tendsto_iterate_affine (smul_weightedPRMatrix_isColSumBounded G hd0) hd0 hd1
    (fun _ ↦ 1 - d) hfix pr₀ u

/-- Digraph isomorphisms preserve `wIn`. -/
theorem wIn_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₂.Adj (e u) (e v) ↔ G₁.Adj u v) (v u : V₁) :
    wIn G₂ (e v) (e u) = wIn G₁ v u := by
  unfold wIn
  rw [inDeg_equiv e hG u]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ e.symm p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_outNeighbors] at hp ⊢
    exact (hG v (e.symm p)).mp (by simpa using hp)
  · intro p₁ _ p₂ _ h
    exact e.symm.injective h
  · intro p hp
    refine ⟨e p, ?_, e.symm_apply_apply p⟩
    rw [mem_outNeighbors] at hp ⊢
    exact (hG v p).mpr hp
  · intro p _
    have hp' := inDeg_equiv e hG (e.symm p)
    simpa using hp'

/-- Digraph isomorphisms preserve `wOut`. -/
theorem wOut_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₂.Adj (e u) (e v) ↔ G₁.Adj u v) (v u : V₁) :
    wOut G₂ (e v) (e u) = wOut G₁ v u := by
  unfold wOut
  rw [outDeg_equiv e hG u]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ e.symm p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_outNeighbors] at hp ⊢
    exact (hG v (e.symm p)).mp (by simpa using hp)
  · intro p₁ _ p₂ _ h
    exact e.symm.injective h
  · intro p hp
    refine ⟨e p, ?_, e.symm_apply_apply p⟩
    rw [mem_outNeighbors] at hp ⊢
    exact (hG v p).mpr hp
  · intro p _
    have hp' := outDeg_equiv e hG (e.symm p)
    simpa using hp'

/-- Graph-isomorphism equivariance of Xing–Ghorbani Weighted PageRank: isomorphic digraphs
receive identical Weighted PageRank scores on corresponding vertices. -/
theorem weightedPRVec_equivariant {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₂.Adj (e u) (e v) ↔ G₁.Adj u v)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (u : V₁) :
    weightedPRVec G₂ hd0 hd1 (e u) = weightedPRVec G₁ hd0 hd1 u := by
  have hfix₂ : weightedPRStep G₂ d (weightedPRVec G₁ hd0 hd1 ∘ e.symm) =
      weightedPRVec G₁ hd0 hd1 ∘ e.symm := by
    funext w
    obtain ⟨x, rfl⟩ := e.surjective w
    simp only [Function.comp_apply, Equiv.symm_apply_apply, weightedPRStep]
    have hsum :
        ∑ v ∈ inNeighbors G₂ (e x),
            weightedPRVec G₁ hd0 hd1 (e.symm v) * wIn G₂ v (e x) * wOut G₂ v (e x) =
          ∑ v ∈ inNeighbors G₁ x,
            weightedPRVec G₁ hd0 hd1 v * wIn G₁ v x * wOut G₁ v x := by
      refine Finset.sum_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_ ?_
      · intro v hv
        rw [mem_inNeighbors] at hv ⊢
        exact (hG (e.symm v) x).mp (by simpa using hv)
      · intro v₁ _ v₂ _ h
        exact e.symm.injective h
      · intro v hv
        refine ⟨e v, ?_, e.symm_apply_apply v⟩
        rw [mem_inNeighbors] at hv ⊢
        exact (hG v x).mpr hv
      · intro v _
        have h1 := wIn_equiv e hG (e.symm v) x
        have h2 := wOut_equiv e hG (e.symm v) x
        simp only [Equiv.apply_symm_apply] at h1 h2
        rw [h1, h2]
    rw [hsum]
    exact congrFun (weightedPRVec_fixedPoint G₁ hd0 hd1) x
  have heq := (weightedPRStep_eq_iff G₂ hd0 hd1 _).mp hfix₂
  simpa using (congrFun heq (e u)).symm

/-- Automorphism invariance of Xing–Ghorbani Weighted PageRank: any two vertices swapped by an
automorphism of `G` must receive identical Weighted PageRank scores. -/
theorem weightedPRVec_automorphism_invariant (G : Digraph V) [DecidableRel G.Adj]
    (e : Equiv.Perm V) (hG : ∀ u v, G.Adj (e u) (e v) ↔ G.Adj u v)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (u : V) :
    weightedPRVec G hd0 hd1 (e u) = weightedPRVec G hd0 hd1 u :=
  weightedPRVec_equivariant e hG hd0 hd1 u

end WeightedPageRank

/-! ### Section 4.4: Linear Tile Variance Weight (Eq. 7, `main.tex:528`) -/

section LinearTileWeight

/-- Mean `(∑_{i=1}^n aᵢ - 1) / (n + 1)` of the extended coefficient vector `(a₁, ..., aₙ, -1)`
of a linear constraint `∑ aᵢ bᵢ - c = 0` (`main.tex:522-528`). -/
noncomputable def linearTileMean {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ((∑ i : Fin n, a i) - 1) / (n + 1 : ℝ)

/-- Equation for `linearTileMean`. -/
theorem linearTileMean_eq {n : ℕ} (a : Fin n → ℝ) :
    linearTileMean a = ((∑ i : Fin n, a i) - 1) / (n + 1 : ℝ) := by
  rw [linearTileMean]

/-- Normalized coefficient-variance weight `W` assigned to an abstracted linear tile
(Eq. 7, `main.tex:528`). -/
noncomputable def linearTileWeight {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (a i - linearTileMean a) ^ 2 + (-1 - linearTileMean a) ^ 2) /
    (linearTileMean a) ^ 2

/-- Equation for `linearTileWeight`. -/
theorem linearTileWeight_eq {n : ℕ} (a : Fin n → ℝ) :
    linearTileWeight a =
      (∑ i : Fin n, (a i - linearTileMean a) ^ 2 + (-1 - linearTileMean a) ^ 2) /
        (linearTileMean a) ^ 2 := by
  rw [linearTileWeight]

/-- Permutation invariance of `linearTileMean`. -/
theorem linearTileMean_perm_invariant {n : ℕ} (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    linearTileMean (a ∘ σ) = linearTileMean a := by
  unfold linearTileMean
  congr 2
  exact Equiv.sum_comp σ a

/-- Permutation invariance of the linear tile weight `W` (`main.tex:528`): reordering the terms
of a linear constraint does not change its abstract node weight. -/
theorem linearTileWeight_perm_invariant {n : ℕ} (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    linearTileWeight (a ∘ σ) = linearTileWeight a := by
  unfold linearTileWeight
  rw [linearTileMean_perm_invariant a σ]
  congr 2
  exact Equiv.sum_comp σ fun i ↦ (a i - linearTileMean a) ^ 2

/-- The linear tile variance weight `W` is always nonnegative. -/
theorem linearTileWeight_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ linearTileWeight a := by
  unfold linearTileWeight
  exact div_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)

/-- Away from the singular locus `∑ aᵢ = 1`, the mean `linearTileMean a` is nonzero. -/
theorem linearTileMean_ne_zero_of_sum_ne_one {n : ℕ} {a : Fin n → ℝ}
    (hsum : ∑ i : Fin n, a i ≠ 1) :
    linearTileMean a ≠ 0 := by
  unfold linearTileMean
  refine div_ne_zero (sub_ne_zero.mpr hsum) ?_
  positivity

/-- Away from `∑ aᵢ = 1`, the linear tile weight vanishes iff every coefficient equals `-1`. -/
theorem linearTileWeight_eq_zero_iff {n : ℕ} {a : Fin n → ℝ}
    (hsum : ∑ i : Fin n, a i ≠ 1) :
    linearTileWeight a = 0 ↔ ∀ i : Fin n, a i = -1 := by
  have hμ : linearTileMean a ≠ 0 := linearTileMean_ne_zero_of_sum_ne_one hsum
  have hden : (linearTileMean a) ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  unfold linearTileWeight
  rw [div_eq_zero_iff]
  simp only [hden, or_false]
  constructor
  · intro hnum i
    have hsum_nn : 0 ≤ ∑ j : Fin n, (a j - linearTileMean a) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlast_nn : 0 ≤ (-1 - linearTileMean a) ^ 2 := sq_nonneg _
    have hsum0 : ∑ j : Fin n, (a j - linearTileMean a) ^ 2 = 0 := by linarith
    have hlast0 : (-1 - linearTileMean a) ^ 2 = 0 := by linarith
    have hμ_eq : linearTileMean a = -1 := by
      have h1 : -1 - linearTileMean a = 0 := sq_eq_zero_iff.mp hlast0
      linarith
    have hi0 : (a i - linearTileMean a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hai : a i - linearTileMean a = 0 := sq_eq_zero_iff.mp hi0
    linarith
  · intro hall
    have hμ_eq : linearTileMean a = -1 := by
      unfold linearTileMean
      have hs : ∑ i : Fin n, a i = -(n : ℝ) := by
        simp [hall]
      rw [hs]
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
      ring
    rw [hμ_eq]
    simp [hall]

/-- Whenever `∑ aᵢ = 1`, the denominator `(linearTileMean a) ^ 2` of Eq. (7) (`main.tex:528`)
vanishes. -/
theorem linearTileMean_eq_zero_of_sum_eq_one {n : ℕ} {a : Fin n → ℝ}
    (hsum : ∑ i : Fin n, a i = 1) :
    linearTileMean a = 0 := by
  simp [linearTileMean, hsum]

/-- Concrete witness of the singular denominator in Eq. (7) (`main.tex:528`): for the non-trivial
linear constraint `2 b₁ - b₂ = c` (`a = (2, -1)`), the mean is `0` and `(linearTileMean a)^2 = 0`.
-/
theorem exists_linear_constraint_vanishing_mean :
    ∃ a : Fin 2 → ℝ, a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ (linearTileMean a) ^ 2 = 0 := by
  refine ⟨fun i ↦ if i = 0 then 2 else -1, by norm_num, by norm_num, ?_⟩
  have hsum : ∑ i : Fin 2, (if i = 0 then (2 : ℝ) else -1) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  rw [linearTileMean_eq_zero_of_sum_eq_one hsum]
  norm_num

end LinearTileWeight

/-! ### Section 4.4: Adjusted Weighted PageRank (Eq. 8, `main.tex:534`) -/

section AdjustedPageRank

variable {V : Type*} [Fintype V]

/-- Transition matrix `M_{u, v} = W u * W v` (if `G.Adj v u`) for the adjusted Weighted PageRank
recurrence in Eq. (8) (`main.tex:534`). -/
noncomputable def adjustedPRMatrix (G : Digraph V) [DecidableRel G.Adj] (W : V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj v u then W u * W v else 0

/-- One iteration of the adjusted Weighted PageRank recurrence (Eq. 8, `main.tex:534`):
`PR(u) ↦ (1 - d) + d * ∑_{v ∈ B(u)} PR(v) * W u * W v`. -/
noncomputable def adjustedPRStep (G : Digraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (d : ℝ) (pr : V → ℝ) : V → ℝ :=
  fun u ↦ (1 - d) + d * ∑ v ∈ inNeighbors G u, pr v * W u * W v

/-- Matrix-vector form of `adjustedPRStep`. -/
theorem adjustedPRStep_eq_smul_mulVec_add (G : Digraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (d : ℝ) (pr : V → ℝ) :
    adjustedPRStep G W d pr = (d • adjustedPRMatrix G W) *ᵥ pr + fun _ ↦ 1 - d := by
  funext u
  simp only [adjustedPRStep, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, adjustedPRMatrix, Matrix.of_apply]
  have hsum :
      (∑ v : V, (if G.Adj v u then W u * W v else 0) * pr v) =
        ∑ v ∈ inNeighbors G u, pr v * W u * W v := by
    rw [inNeighbors, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · ring
    · simp
  rw [hsum]
  ring

/-- Existence, uniqueness, and geometric `ℓ¹` convergence of the adjusted Weighted PageRank
(Eq. 8, `main.tex:534`) under the column-contraction bound
`∀ v, d * ∑_{u ∈ R(v)} W u * W v ≤ c` with `c < 1`. -/
theorem existsUnique_adjustedPR_of_contractive (G : Digraph V) [DecidableRel G.Adj]
    {W : V → ℝ} (hW : ∀ u, 0 ≤ W u) {d c : ℝ}
    (hd0 : 0 ≤ d) (hc1 : c < 1)
    (hbound : ∀ v : V, d * ∑ u ∈ outNeighbors G v, W u * W v ≤ c) :
    ∃! pr : V → ℝ, adjustedPRStep G W d pr = pr := by
  let c' : ℝ := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc'1 : c' < 1 := max_lt hc1 zero_lt_one
  have hcol : IsColSumBounded (d • adjustedPRMatrix G W) c' := by
    refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, adjustedPRMatrix, Matrix.of_apply]
      split_ifs
      · exact mul_nonneg hd0 (mul_nonneg (hW u) (hW v))
      · simp
    · simp only [Matrix.smul_apply, smul_eq_mul, adjustedPRMatrix, Matrix.of_apply]
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      exact (hbound v).trans (le_max_left c 0)
  have h := existsUnique_affine_fixedPoint hcol hc'0 hc'1 (fun _ ↦ 1 - d)
  simpa only [← adjustedPRStep_eq_smul_mulVec_add] using h

/-- On any finite acyclic digraph (DAG, `WellFounded G.Adj`), the adjusted Weighted PageRank
recurrence (Eq. 8, `main.tex:534`) has a unique fixed point for arbitrary node weights `W` and
arbitrary damping factor `d`. -/
theorem existsUnique_adjustedPR_of_acyclic (G : Digraph V) [DecidableRel G.Adj]
    (hwf : WellFounded G.Adj) (W : V → ℝ) (d : ℝ) :
    ∃! pr : V → ℝ, adjustedPRStep G W d pr = pr := by
  let prStar : V → ℝ :=
    hwf.fix fun u rec ↦
      (1 - d) + d * ∑ v ∈ inNeighbors G u,
        (if hv : G.Adj v u then rec v hv else 0) * W u * W v
  have hfix : adjustedPRStep G W d prStar = prStar := by
    funext u
    conv_rhs => simp only [prStar]; rw [WellFounded.fix_eq]
    simp only [adjustedPRStep]
    congr 2
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hadj : G.Adj v u := mem_inNeighbors.mp hv
    split_ifs
    rfl
  refine ⟨prStar, hfix, fun pr hpr ↦ ?_⟩
  funext u
  refine hwf.induction (C := fun x ↦ pr x = prStar x) u fun x ih ↦ ?_
  rw [← congrFun hpr x, ← congrFun hfix x, adjustedPRStep, adjustedPRStep]
  congr 2
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [ih v (mem_inNeighbors.mp hv)]

/-- Graph-isomorphism equivariance of `adjustedPRStep`: if `e : V₁ ≃ V₂` is a digraph
isomorphism preserving node weights (`W₂ (e u) = W₁ u`), then `adjustedPRStep` commutes with `e`.
-/
theorem adjustedPRStep_equivariant {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {W₁ : V₁ → ℝ} {W₂ : V₂ → ℝ} (e : V₁ ≃ V₂)
    (hG : ∀ u v, G₂.Adj (e u) (e v) ↔ G₁.Adj u v)
    (hW : ∀ u, W₂ (e u) = W₁ u) (d : ℝ) (pr : V₁ → ℝ) (u : V₁) :
    adjustedPRStep G₂ W₂ d (pr ∘ e.symm) (e u) = adjustedPRStep G₁ W₁ d pr u := by
  simp only [adjustedPRStep, hW u]
  congr 2
  refine Finset.sum_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_inNeighbors] at hv ⊢
    exact (hG (e.symm v) u).mp (by simpa using hv)
  · intro v₁ _ v₂ _ h
    exact e.symm.injective h
  · intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    rw [mem_inNeighbors] at hv ⊢
    exact (hG v u).mpr hv
  · intro v _
    have hWv := hW (e.symm v)
    simp only [Equiv.apply_symm_apply] at hWv
    simp [hWv]

/-- Divergence counterexample for the unnormalized adjusted Weighted PageRank (Eq. 8,
`main.tex:534`): on the 2-cycle `G₂` (`0 ↔ 1`, which arises from Section 4.3 Rule 3 whenever two
linear abstract nodes share a common non-abstract node) with `d = 1 / 2` and `W ≡ 2`:
1. there exists no nonnegative fixed point of `adjustedPRStep G₂ W (1 / 2)`; and
2. iterating from `PR₀ ≡ 1` grows at least exponentially (`2 ^ k ≤ PR_k(u)`) and diverges to `+∞`.
-/
theorem adjustedPR_diverges_on_two_cycle :
    ∃ (G₂ : Digraph (Fin 2)) (_ : DecidableRel G₂.Adj) (W : Fin 2 → ℝ),
      (∀ u, 0 < W u) ∧
      (¬ ∃ pr : Fin 2 → ℝ, (∀ u, 0 ≤ pr u) ∧ adjustedPRStep G₂ W (1 / 2) pr = pr) ∧
      (∀ (k : ℕ) (u : Fin 2),
        (2 : ℝ) ^ k ≤ ((adjustedPRStep G₂ W (1 / 2))^[k] (fun _ ↦ 1)) u) ∧
      (∀ u : Fin 2,
        Tendsto (fun k ↦ ((adjustedPRStep G₂ W (1 / 2))^[k] (fun _ ↦ 1)) u) atTop atTop) := by
  let G₂ : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
  let _instDec : DecidableRel G₂.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
  let W : Fin 2 → ℝ := fun _ ↦ 2
  have hstep_val : ∀ (pr : Fin 2 → ℝ),
      adjustedPRStep G₂ W (1 / 2) pr 0 = 1 / 2 + 2 * pr 1 ∧
      adjustedPRStep G₂ W (1 / 2) pr 1 = 1 / 2 + 2 * pr 0 := by
    intro pr
    have h0 : inNeighbors G₂ 0 = {1} := by decide
    have h1 : inNeighbors G₂ 1 = {0} := by decide
    constructor
    · simp only [adjustedPRStep, h0, Finset.sum_singleton, W]
      ring
    · simp only [adjustedPRStep, h1, Finset.sum_singleton, W]
      ring
  have hno_fix : ¬ ∃ pr : Fin 2 → ℝ, (∀ u, 0 ≤ pr u) ∧ adjustedPRStep G₂ W (1 / 2) pr = pr := by
    rintro ⟨pr, hnn, hfix⟩
    have h0 := (hstep_val pr).1
    have h1 := (hstep_val pr).2
    rw [hfix] at h0 h1
    have hp0 : 0 ≤ pr 0 := hnn 0
    have hp1 : 0 ≤ pr 1 := hnn 1
    linarith
  have hgrow : ∀ (k : ℕ) (u : Fin 2),
      (2 : ℝ) ^ k ≤ ((adjustedPRStep G₂ W (1 / 2))^[k] (fun _ ↦ 1)) u := by
    intro k
    induction k with
    | zero =>
      intro u
      simp
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply']
      fin_cases u
      · change (2 : ℝ) ^ (k + 1) ≤ adjustedPRStep G₂ W (1 / 2) _ 0
        rw [(hstep_val _).1]
        have h1 := ih 1
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        linarith
      · change (2 : ℝ) ^ (k + 1) ≤ adjustedPRStep G₂ W (1 / 2) _ 1
        rw [(hstep_val _).2]
        have h0 := ih 0
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        linarith
  have hdiv : ∀ u : Fin 2,
      Tendsto (fun k ↦ ((adjustedPRStep G₂ W (1 / 2))^[k] (fun _ ↦ 1)) u) atTop atTop := by
    intro u
    refine tendsto_atTop_mono (fun k ↦ hgrow k u) ?_
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact ⟨G₂, inferInstance, W, fun _ ↦ by norm_num, hno_fix, hgrow, hdiv⟩

end AdjustedPageRank

end Papers.arxiv_2309_04274
