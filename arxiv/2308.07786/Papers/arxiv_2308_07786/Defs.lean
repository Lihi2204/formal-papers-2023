module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Generalized Affine Fractal Interpolation Functions

This module defines the data structure for generalized affine fractal interpolation functions
(FIFs) satisfying conditions (A1)–(A3) of Jiang and Ruan (`arXiv:2308.07786v2`), together with
dyadic/$N$-adic subintervals, oscillations, sum functions, vertical scaling matrices, spectral
radius limits, zero-point multiplicities, and box-dimension equality predicates on canonical
`Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2308_07786.GenAffineFIF`: generalized affine FIF system satisfying (A1)–(A3).
- `Papers.arxiv_2308_07786.graphSet`, `Papers.arxiv_2308_07786.HasBoxDim`: graph of a
  function on `[a, b]` and box-dimension equality via `Metric.lowerBoxDim`/`Metric.upperBoxDim`.
- `Papers.arxiv_2308_07786.subIcc`, `Papers.arxiv_2308_07786.osc`,
  `Papers.arxiv_2308_07786.oscSum`: $N$-adic subintervals $J_j^k$, oscillation $O(g, U)$, and
  level-$k$ total oscillation $O_k(g, [a, b])$.
- `Papers.arxiv_2308_07786.GenAffineFIF.sumFunc`, `gammaSup`, `gammaInf`, `zeroMultAt`,
  `zeroMult`: $\gamma$, $\gamma^*$, $\gamma_*$, $\mathcal{ZM}(\mathbf{S}, x)$, and
  $\mathcal{ZM}(\mathbf{S})$.
- `Papers.arxiv_2308_07786.GenAffineFIF.upperMat`, `lowerMat`, `rhoSup`, `rhoInf`: vertical
  scaling matrices $\overline{M}_k$, $\underline{M}_k$ and spectral radius limits $\rho^*$,
  $\rho_*$.
-/

public section

open Set Metric
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_07786

/-! ### Graphs, Box Dimension, Subintervals, and Oscillations -/

/-- The graph $\Gamma g = \{(x, g(x)) : x \in [a, b]\} \subseteq \mathbb{R} \times \mathbb{R}$. -/
def graphSet (g : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  (fun x ↦ (x, g x)) '' Icc a b

lemma graphSet_def (g : ℝ → ℝ) (a b : ℝ) :
    graphSet g a b = (fun x ↦ (x, g x)) '' Icc a b := by rfl

@[simp]
lemma mem_graphSet_iff {g : ℝ → ℝ} {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ graphSet g a b ↔ p.1 ∈ Icc a b ∧ g p.1 = p.2 := by
  simp only [graphSet_def, mem_image, Prod.ext_iff]
  constructor
  · rintro ⟨x, hx, rfl, h2⟩; exact ⟨hx, h2⟩
  · rintro ⟨hx, h2⟩; exact ⟨p.1, hx, rfl, h2⟩

/-- A subset $E \subseteq X$ has box dimension $d \in [0, \infty]$ when its lower and upper box
dimensions both equal $d$. -/
def HasBoxDim {X : Type*} [PseudoMetricSpace X] (E : Set X) (d : ℝ≥0∞) : Prop :=
  Metric.lowerBoxDim E = d ∧ Metric.upperBoxDim E = d

lemma hasBoxDim_def {X : Type*} [PseudoMetricSpace X] (E : Set X) (d : ℝ≥0∞) :
    HasBoxDim E d = (Metric.lowerBoxDim E = d ∧ Metric.upperBoxDim E = d) := by rfl

@[simp]
lemma hasBoxDim_iff {X : Type*} [PseudoMetricSpace X] {E : Set X} {d : ℝ≥0∞} :
    HasBoxDim E d ↔ Metric.lowerBoxDim E = d ∧ Metric.upperBoxDim E = d := by rfl

/-- The $j$-th $N$-adic subinterval $J_j^k = [a + \frac{j}{N^k}(b-a), a + \frac{j+1}{N^k}(b-a)]$
(0-indexed, $0 \le j < N^k$) of $[a, b]$. -/
noncomputable def subIcc (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) : Set ℝ :=
  Icc (a + (j : ℝ) / (N : ℝ) ^ k * (b - a)) (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a))

lemma subIcc_def (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    subIcc N a b k j =
      Icc (a + (j : ℝ) / (N : ℝ) ^ k * (b - a))
        (a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)) := by rfl

/-- Left endpoint of `subIcc N a b k j`. -/
noncomputable def subIccLeft (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) : ℝ :=
  a + (j : ℝ) / (N : ℝ) ^ k * (b - a)

/-- Right endpoint of `subIcc N a b k j`. -/
noncomputable def subIccRight (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) : ℝ :=
  a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a)

lemma subIccLeft_def (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    subIccLeft N a b k j = a + (j : ℝ) / (N : ℝ) ^ k * (b - a) := by rfl

lemma subIccRight_def (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    subIccRight N a b k j = a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a) := by rfl

lemma subIcc_eq_Icc (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    subIcc N a b k j = Icc (subIccLeft N a b k j) (subIccRight N a b k j) := by rfl

lemma subIccLeft_le_subIccRight {N : ℕ} {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (N ^ k)) :
    subIccLeft N a b k j ≤ subIccRight N a b k j := by
  rw [subIccLeft_def, subIccRight_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdiv : (j : ℝ) / (N : ℝ) ^ k ≤ ((j : ℝ) + 1) / (N : ℝ) ^ k :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hdiv hba]

lemma subIccLeft_lt_subIccRight {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b) (k : ℕ)
    (j : Fin (N ^ k)) : subIccLeft N a b k j < subIccRight N a b k j := by
  rw [subIccLeft_def, subIccRight_def]
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv : (j : ℝ) / (N : ℝ) ^ k < ((j : ℝ) + 1) / (N : ℝ) ^ k :=
    div_lt_div_of_pos_right (by linarith) hNk
  linarith [mul_lt_mul_of_pos_right hdiv hba]

lemma subIccRight_sub_subIccLeft {N : ℕ} (hN : 0 < N) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    subIccRight N a b k j - subIccLeft N a b k j = (b - a) / (N : ℝ) ^ k := by
  rw [subIccRight_def, subIccLeft_def]
  have hNk : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne')
  field_simp [hNk]
  ring

lemma subIcc_nonempty {N : ℕ} {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (N ^ k)) :
    (subIcc N a b k j).Nonempty :=
  ⟨subIccLeft N a b k j, le_rfl, subIccLeft_le_subIccRight hab k j⟩

lemma isCompact_subIcc (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    IsCompact (subIcc N a b k j) :=
  isCompact_Icc

lemma subIcc_subset_Icc {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (N ^ k)) :
    subIcc N a b k j ⊆ Icc a b := by
  rw [subIcc_eq_Icc]
  refine Icc_subset_Icc ?_ ?_
  · rw [subIccLeft_def]
    have : 0 ≤ (j : ℝ) / (N : ℝ) ^ k * (b - a) := by
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (sub_nonneg.mpr hab)
    linarith
  · rw [subIccRight_def]
    have hNk : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
    have hj : ((j : ℝ) + 1) ≤ (N : ℝ) ^ k := by
      have : (j : ℕ) + 1 ≤ N ^ k := j.isLt
      exact_mod_cast this
    have hdiv : ((j : ℝ) + 1) / (N : ℝ) ^ k ≤ 1 := (div_le_one hNk).mpr hj
    have hmul : ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a) ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab)
    linarith

lemma diam_subIcc {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (N ^ k)) :
    Metric.diam (subIcc N a b k j) = (b - a) / (N : ℝ) ^ k := by
  rw [subIcc_eq_Icc, Real.diam_Icc (subIccLeft_le_subIccRight hab k j),
    subIccRight_sub_subIccLeft hN]

lemma subIcc_zero (N : ℕ) (a b : ℝ) (j : Fin (N ^ 0)) :
    subIcc N a b 0 j = Icc a b := by
  have hj : (j : ℕ) = 0 := by have := j.isLt; simp at this; omega
  rw [subIcc_def, hj]; simp

lemma subIcc_succ_subset {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (ℓ : Fin (N ^ k)) (d : Fin N) :
    subIcc N a b (k + 1) ⟨ℓ.1 * N + d.1, by
      calc ℓ.1 * N + d.1 < ℓ.1 * N + N := Nat.add_lt_add_left d.isLt _
        _ = (ℓ.1 + 1) * N := by ring
        _ ≤ N ^ k * N := Nat.mul_le_mul_right N ℓ.isLt
        _ = N ^ (k + 1) := by rw [pow_succ]⟩ ⊆ subIcc N a b k ℓ := by
  rw [subIcc_eq_Icc, subIcc_eq_Icc]
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine Icc_subset_Icc ?_ ?_
  · rw [subIccLeft_def, subIccLeft_def]
    simp only [Nat.cast_add, Nat.cast_mul, pow_succ]
    have h1 : (ℓ : ℝ) / (N : ℝ) ^ k ≤ ((ℓ : ℝ) * (N : ℝ) + (d : ℝ)) / ((N : ℝ) ^ k * (N : ℝ)) := by
      rw [div_le_div_iff₀ hNk (mul_pos hNk hNpos)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d.1]
    linarith [mul_le_mul_of_nonneg_right h1 hba]
  · rw [subIccRight_def, subIccRight_def]
    simp only [Nat.cast_add, Nat.cast_mul, pow_succ]
    have hd : (d : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast d.isLt
    have h1 : ((ℓ : ℝ) * (N : ℝ) + (d : ℝ) + 1) / ((N : ℝ) ^ k * (N : ℝ)) ≤
        ((ℓ : ℝ) + 1) / (N : ℝ) ^ k := by
      rw [div_le_div_iff₀ (mul_pos hNk hNpos) hNk]
      nlinarith
    linarith [mul_le_mul_of_nonneg_right h1 hba]

/-- Oscillation $O(g, U) = \mathrm{diam}(g(U)) = \sup_{x', x'' \in U} |g(x') - g(x'')|$. -/
noncomputable def osc (g : ℝ → ℝ) (U : Set ℝ) : ℝ :=
  Metric.diam (g '' U)

lemma osc_def (g : ℝ → ℝ) (U : Set ℝ) : osc g U = Metric.diam (g '' U) := by rfl

lemma osc_nonneg (g : ℝ → ℝ) (U : Set ℝ) : 0 ≤ osc g U := Metric.diam_nonneg

lemma abs_sub_le_osc {g : ℝ → ℝ} {U : Set ℝ} (hbdd : Bornology.IsBounded (g '' U))
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) : |g x - g y| ≤ osc g U := by
  rw [osc_def, ← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem hbdd (mem_image_of_mem g hx) (mem_image_of_mem g hy)

lemma osc_le_of_forall_abs_sub_le {g : ℝ → ℝ} {U : Set ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ U, ∀ y ∈ U, |g x - g y| ≤ c) : osc g U ≤ c := by
  rw [osc_def]
  refine Metric.diam_le_of_forall_dist_le hc ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Real.dist_eq]
  exact h x hx y hy

lemma osc_mono {g : ℝ → ℝ} {U V : Set ℝ} (hUV : U ⊆ V) (hbdd : Bornology.IsBounded (g '' V)) :
    osc g U ≤ osc g V :=
  Metric.diam_mono (image_mono hUV) hbdd

lemma osc_image_eq (g h : ℝ → ℝ) (U : Set ℝ) : osc g (h '' U) = osc (g ∘ h) U := by
  rw [osc_def, osc_def, image_image]; rfl

/-- Level-$k$ total oscillation $O_k(g, [a, b]) = \sum_{j=0}^{N^k - 1} O(g, J_j^k)$. -/
@[irreducible] noncomputable def oscSum (N : ℕ) (g : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin (N ^ k), osc g (subIcc N a b k j)

lemma oscSum_def (N : ℕ) (g : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    oscSum N g a b k = ∑ j : Fin (N ^ k), osc g (subIcc N a b k j) := by
  rw [oscSum]

lemma oscSum_nonneg (N : ℕ) (g : ℝ → ℝ) (a b : ℝ) (k : ℕ) : 0 ≤ oscSum N g a b k := by
  rw [oscSum_def]; exact Finset.sum_nonneg fun _ _ ↦ osc_nonneg g _

lemma oscSum_zero (N : ℕ) (g : ℝ → ℝ) (a b : ℝ) : oscSum N g a b 0 = osc g (Icc a b) := by
  rw [oscSum_def]
  have h1 : N ^ 0 = 1 := pow_zero N
  let e : Fin (N ^ 0) ≃ Fin 1 := finCongr h1
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_one, subIcc_zero]

/-! ### Generalized Affine FIF System Satisfying (A1)–(A3) -/

/-- A generalized affine fractal interpolation function (FIF) system satisfying standing
conditions (A1)–(A3) of Jiang and Ruan (`arXiv:2308.07786v2`, Section 2.1):
- $N \ge 2$ uniform subintervals of $I = [x_0, x_N]$ with $x_0 < x_N$ (A1);
- continuous vertical scaling functions $S_i$ of bounded variation on $I$ with $|S_i(x)| < 1$
  on $I$ (A2);
- continuous functions $q_i$ of bounded variation on $I$ (A3);
- endpoint join-up conditions $S_i(x_0) y_0 + q_i(x_0) = y_{i-1}$ and
  $S_i(x_N) y_N + q_i(x_N) = y_i$. -/
structure GenAffineFIF where
  /-- Number of subintervals $N \ge 2$. -/
  N : ℕ
  /-- Standing assumption $N \ge 2$. -/
  hN : 2 ≤ N
  /-- Left endpoint $x_0$. -/
  x₀ : ℝ
  /-- Right endpoint $x_N$. -/
  xN : ℝ
  /-- Non-degeneracy $x_0 < x_N$. -/
  hx : x₀ < xN
  /-- Interpolation ordinates $y_0, \dots, y_N$. -/
  y : Fin (N + 1) → ℝ
  /-- Vertical scaling functions $S_1, \dots, S_N$ (0-indexed). -/
  S : Fin N → ℝ → ℝ
  /-- Translation/forcing functions $q_1, \dots, q_N$ (0-indexed). -/
  q : Fin N → ℝ → ℝ
  /-- Continuity of each $S_i$ on $[x_0, x_N]$. -/
  hS_cont : ∀ i : Fin N, ContinuousOn (S i) (Icc x₀ xN)
  /-- Condition (A2)(a): each $S_i$ has bounded variation on $[x_0, x_N]$. -/
  hS_bv : ∀ i : Fin N, BoundedVariationOn (S i) (Icc x₀ xN)
  /-- Condition (A2)(b): $|S_i(x)| < 1$ for all $x \in [x_0, x_N]$. -/
  hS_lt_one : ∀ i : Fin N, ∀ x ∈ Icc x₀ xN, |S i x| < 1
  /-- Continuity of each $q_i$ on $[x_0, x_N]$. -/
  hq_cont : ∀ i : Fin N, ContinuousOn (q i) (Icc x₀ xN)
  /-- Condition (A3): each $q_i$ has bounded variation on $[x_0, x_N]$. -/
  hq_bv : ∀ i : Fin N, BoundedVariationOn (q i) (Icc x₀ xN)
  /-- Left endpoint join-up: $F_i(x_0, y_0) = y_{i-1}$. -/
  h_left : ∀ i : Fin N, S i x₀ * y 0 + q i x₀ = y i.castSucc
  /-- Right endpoint join-up: $F_i(x_N, y_N) = y_i$. -/
  h_right : ∀ i : Fin N, S i xN * y (Fin.last N) + q i xN = y i.succ

namespace GenAffineFIF

variable (G : GenAffineFIF)

/-- Domain interval $I = [x_0, x_N]$. -/
abbrev domainI : Set ℝ := Icc G.x₀ G.xN

lemma domainI_def : G.domainI = Icc G.x₀ G.xN := by rfl

lemma N_pos : 0 < G.N := by have := G.hN; omega

lemma N_ne_zero : G.N ≠ 0 := G.N_pos.ne'

lemma N_cast_pos : (0 : ℝ) < G.N := Nat.cast_pos.mpr G.N_pos

lemma N_cast_gt_one : (1 : ℝ) < G.N := by exact_mod_cast (show 1 < G.N by have := G.hN; omega)

lemma log_N_pos : 0 < Real.log G.N := Real.log_pos G.N_cast_gt_one

lemma length_pos : 0 < G.xN - G.x₀ := sub_pos.mpr G.hx

lemma domainI_nonempty : G.domainI.Nonempty := ⟨G.x₀, le_rfl, G.hx.le⟩

lemma isCompact_domainI : IsCompact G.domainI := isCompact_Icc

/-- Uniform knots $x_k = x_0 + k (x_N - x_0) / N$ for $0 \le k \le N$, satisfying (A1). -/
noncomputable def knot (k : Fin (G.N + 1)) : ℝ :=
  G.x₀ + (k : ℝ) * (G.xN - G.x₀) / G.N

lemma knot_def (k : Fin (G.N + 1)) :
    G.knot k = G.x₀ + (k : ℝ) * (G.xN - G.x₀) / G.N := by rfl

@[simp]
lemma knot_zero : G.knot 0 = G.x₀ := by simp [knot_def]

@[simp]
lemma knot_last : G.knot (Fin.last G.N) = G.xN := by
  rw [knot_def, Fin.val_last]
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  field_simp [hN]; ring

lemma knot_succ_sub (i : Fin G.N) :
    G.knot i.succ - G.knot i.castSucc = (G.xN - G.x₀) / G.N := by
  rw [knot_def, knot_def, Fin.val_succ, Fin.val_castSucc]
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  push_cast
  field_simp [hN]; ring

lemma strictMono_knot : StrictMono G.knot := by
  intro a b hab
  rw [knot_def, knot_def]
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hpos : 0 < (G.xN - G.x₀) / G.N := div_pos G.length_pos G.N_cast_pos
  have : (a : ℝ) * ((G.xN - G.x₀) / G.N) < (b : ℝ) * ((G.xN - G.x₀) / G.N) :=
    mul_lt_mul_of_pos_right hlt hpos
  linarith [mul_div_assoc (a : ℝ) (G.xN - G.x₀) (G.N : ℝ),
    mul_div_assoc (b : ℝ) (G.xN - G.x₀) (G.N : ℝ)]

/-- Contractive affine map $L_i(x) = (x - x_0)/N + x_i$ (0-indexed) mapping
$I \to [x_i, x_{i+1}]$. -/
noncomputable def LMap (i : Fin G.N) (x : ℝ) : ℝ :=
  (x - G.x₀) / G.N + G.knot i.castSucc

lemma LMap_def (i : Fin G.N) :
    G.LMap i = fun x ↦ (x - G.x₀) / G.N + G.knot i.castSucc := by rfl

lemma LMap_apply (i : Fin G.N) (x : ℝ) :
    G.LMap i x = (x - G.x₀) / G.N + G.knot i.castSucc := by rfl

@[simp]
lemma LMap_x₀ (i : Fin G.N) : G.LMap i G.x₀ = G.knot i.castSucc := by simp [LMap_apply]

@[simp]
lemma LMap_xN (i : Fin G.N) : G.LMap i G.xN = G.knot i.succ := by
  rw [LMap_apply, ← G.knot_succ_sub i]; ring

/-- Inverse of `LMap i`: $L_i^{-1}(t) = x_0 + N (t - x_i)$. -/
noncomputable def LInv (i : Fin G.N) (t : ℝ) : ℝ :=
  G.x₀ + G.N * (t - G.knot i.castSucc)

lemma LInv_def (i : Fin G.N) :
    G.LInv i = fun t ↦ G.x₀ + G.N * (t - G.knot i.castSucc) := by rfl

lemma LInv_apply (i : Fin G.N) (t : ℝ) :
    G.LInv i t = G.x₀ + G.N * (t - G.knot i.castSucc) := by rfl

@[simp]
lemma LInv_LMap (i : Fin G.N) (x : ℝ) : G.LInv i (G.LMap i x) = x := by
  rw [LInv_apply, LMap_apply]
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  field_simp [hN]; ring

@[simp]
lemma LMap_LInv (i : Fin G.N) (t : ℝ) : G.LMap i (G.LInv i t) = t := by
  rw [LMap_apply, LInv_apply]
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  field_simp [hN]; ring

lemma LMap_mem_subIcc (i : Fin G.N) {x : ℝ} (hx : x ∈ G.domainI) :
    G.LMap i x ∈ Icc (G.knot i.castSucc) (G.knot i.succ) := by
  have hN : (0 : ℝ) < G.N := G.N_cast_pos
  rw [LMap_apply]
  constructor
  · have : 0 ≤ (x - G.x₀) / G.N := div_nonneg (sub_nonneg.mpr hx.1) hN.le
    linarith
  · have : (x - G.x₀) / G.N ≤ (G.xN - G.x₀) / G.N :=
      div_le_div_of_nonneg_right (sub_le_sub_right hx.2 G.x₀) hN.le
    linarith [G.knot_succ_sub i]

lemma LMap_mem_domainI (i : Fin G.N) {x : ℝ} (hx : x ∈ G.domainI) :
    G.LMap i x ∈ G.domainI := by
  have h := G.LMap_mem_subIcc i hx
  have h0 : G.x₀ ≤ G.knot i.castSucc := by
    rw [← G.knot_zero]; exact G.strictMono_knot.monotone (Fin.zero_le _)
  have h1 : G.knot i.succ ≤ G.xN := by
    rw [← G.knot_last]; exact G.strictMono_knot.monotone (Fin.le_last _)
  exact ⟨h0.trans h.1, h.2.trans h1⟩

lemma LInv_mem_domainI (i : Fin G.N) {t : ℝ} (ht : t ∈ Icc (G.knot i.castSucc) (G.knot i.succ)) :
    G.LInv i t ∈ G.domainI := by
  have hN : (0 : ℝ) < G.N := G.N_cast_pos
  rw [LInv_apply]
  constructor
  · linarith [mul_nonneg hN.le (sub_nonneg.mpr ht.1)]
  · have hsub : t - G.knot i.castSucc ≤ (G.xN - G.x₀) / G.N := by
      linarith [ht.2, G.knot_succ_sub i]
    have hmul : (G.N : ℝ) * (t - G.knot i.castSucc) ≤ G.N * ((G.xN - G.x₀) / G.N) :=
      mul_le_mul_of_nonneg_left hsub hN.le
    rw [mul_div_cancel₀ _ hN.ne'] at hmul
    linarith

lemma image_LMap_domainI (i : Fin G.N) :
    G.LMap i '' G.domainI = Icc (G.knot i.castSucc) (G.knot i.succ) := by
  refine Subset.antisymm ?_ fun t ht ↦ ⟨G.LInv i t, G.LInv_mem_domainI i ht, G.LMap_LInv i t⟩
  rintro _ ⟨x, hx, rfl⟩; exact G.LMap_mem_subIcc i hx

/-- Image of a level-$k$ subinterval $I_j^k$ under $L_i$ is the level-$(k+1)$ subinterval
$I_{i N^k + j}^{k+1}$. -/
lemma image_LMap_subIcc (i : Fin G.N) (k : ℕ) (j : Fin (G.N ^ k)) :
    G.LMap i '' subIcc G.N G.x₀ G.xN k j =
      subIcc G.N G.x₀ G.xN (k + 1) ⟨i.1 * G.N ^ k + j.1, by
        calc i.1 * G.N ^ k + j.1 < i.1 * G.N ^ k + G.N ^ k := Nat.add_lt_add_left j.isLt _
          _ = (i.1 + 1) * G.N ^ k := by ring
          _ ≤ G.N * G.N ^ k := Nat.mul_le_mul_right (G.N ^ k) i.isLt
          _ = G.N ^ (k + 1) := by rw [pow_succ']⟩ := by
  have hN : (0 : ℝ) < G.N := G.N_cast_pos
  have hNk : (G.N : ℝ) ^ k ≠ 0 := pow_ne_zero k hN.ne'
  have h1 : G.LMap i (subIccLeft G.N G.x₀ G.xN k j) =
      subIccLeft G.N G.x₀ G.xN (k + 1) ⟨i.1 * G.N ^ k + j.1, by
        calc i.1 * G.N ^ k + j.1 < i.1 * G.N ^ k + G.N ^ k := Nat.add_lt_add_left j.isLt _
          _ = (i.1 + 1) * G.N ^ k := by ring
          _ ≤ G.N * G.N ^ k := Nat.mul_le_mul_right (G.N ^ k) i.isLt
          _ = G.N ^ (k + 1) := by rw [pow_succ']⟩ := by
    rw [LMap_apply, subIccLeft_def, subIccLeft_def, knot_def]
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ']
    field_simp [hN.ne', hNk]; ring
  have h2 : G.LMap i (subIccRight G.N G.x₀ G.xN k j) =
      subIccRight G.N G.x₀ G.xN (k + 1) ⟨i.1 * G.N ^ k + j.1, by
        calc i.1 * G.N ^ k + j.1 < i.1 * G.N ^ k + G.N ^ k := Nat.add_lt_add_left j.isLt _
          _ = (i.1 + 1) * G.N ^ k := by ring
          _ ≤ G.N * G.N ^ k := Nat.mul_le_mul_right (G.N ^ k) i.isLt
          _ = G.N ^ (k + 1) := by rw [pow_succ']⟩ := by
    rw [LMap_apply, subIccRight_def, subIccRight_def, knot_def]
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ']
    field_simp [hN.ne', hNk]; ring
  rw [subIcc_eq_Icc, subIcc_eq_Icc, ← h1, ← h2]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨?_, ?_⟩ <;> rw [LMap_apply, LMap_apply]
    · linarith [div_le_div_of_nonneg_right (sub_le_sub_right hx1 G.x₀) hN.le]
    · linarith [div_le_div_of_nonneg_right (sub_le_sub_right hx2 G.x₀) hN.le]
  · rintro y ⟨hy1, hy2⟩
    refine ⟨G.LInv i y, ⟨?_, ?_⟩, G.LMap_LInv i y⟩
    · rw [LMap_apply] at hy1
      rw [LInv_apply]
      have : (subIccLeft G.N G.x₀ G.xN k j - G.x₀) / G.N ≤ y - G.knot i.castSucc := by linarith
      have hmul := mul_le_mul_of_nonneg_left this hN.le
      rw [mul_div_cancel₀ _ hN.ne'] at hmul; linarith
    · rw [LMap_apply] at hy2
      rw [LInv_apply]
      have : y - G.knot i.castSucc ≤ (subIccRight G.N G.x₀ G.xN k j - G.x₀) / G.N := by linarith
      have hmul := mul_le_mul_of_nonneg_left this hN.le
      rw [mul_div_cancel₀ _ hN.ne'] at hmul; linarith

/-- Vertical map $F_i(x, y) = S_i(x) y + q_i(x)$. -/
def FMap (i : Fin G.N) (x y : ℝ) : ℝ := G.S i x * y + G.q i x

lemma FMap_def (i : Fin G.N) (x y : ℝ) : G.FMap i x y = G.S i x * y + G.q i x := by rfl

@[simp]
lemma FMap_apply (i : Fin G.N) (x y : ℝ) : G.FMap i x y = G.S i x * y + G.q i x := by rfl

/-- Planar IFS map $W_i(x, y) = (L_i(x), F_i(x, y))$. -/
noncomputable def WMap (i : Fin G.N) (p : ℝ × ℝ) : ℝ × ℝ :=
  (G.LMap i p.1, G.FMap i p.1 p.2)

lemma WMap_def (i : Fin G.N) (p : ℝ × ℝ) :
    G.WMap i p = (G.LMap i p.1, G.FMap i p.1 p.2) := by rfl

@[simp]
lemma WMap_apply (i : Fin G.N) (x y : ℝ) :
    G.WMap i (x, y) = (G.LMap i x, G.S i x * y + G.q i x) := by rfl

lemma continuousOn_S (i : Fin G.N) : ContinuousOn (G.S i) G.domainI :=
  G.hS_cont i

/-- Zero-point multiplicity $\mathcal{ZM}(\mathbf{S}, x) = \#\{i : S_i(x) = 0\}$ at
$x \in \mathbb{R}$. -/
noncomputable def zeroMultAt (x : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin G.N ↦ G.S i x = 0).card

lemma zeroMultAt_eq_card (x : ℝ) [DecidablePred fun i : Fin G.N ↦ G.S i x = 0] :
    G.zeroMultAt x = (Finset.univ.filter fun i : Fin G.N ↦ G.S i x = 0).card := by
  dsimp only [zeroMultAt]
  congr 1; ext i; simp

lemma zeroMultAt_le_N (x : ℝ) : G.zeroMultAt x ≤ G.N := by
  classical
  rw [G.zeroMultAt_eq_card x]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin G.N)

/-- Maximum zero-point multiplicity
$\mathcal{ZM}(\mathbf{S}) = \max_{x \in I} \mathcal{ZM}(\mathbf{S}, x)$. -/
noncomputable def zeroMult : ℕ :=
  sSup ((fun x ↦ G.zeroMultAt x) '' G.domainI)

lemma zeroMult_def : G.zeroMult = sSup ((fun x ↦ G.zeroMultAt x) '' G.domainI) := by rfl

private lemma bddAbove_image_zeroMultAt : BddAbove ((fun x ↦ G.zeroMultAt x) '' G.domainI) :=
  ⟨G.N, by rintro _ ⟨x, _, rfl⟩; exact G.zeroMultAt_le_N x⟩

lemma zeroMultAt_le_zeroMult {x : ℝ} (hx : x ∈ G.domainI) : G.zeroMultAt x ≤ G.zeroMult :=
  le_csSup G.bddAbove_image_zeroMultAt ⟨x, hx, rfl⟩

lemma exists_eq_zeroMult : ∃ x ∈ G.domainI, G.zeroMultAt x = G.zeroMult :=
  Nat.sSup_mem (G.domainI_nonempty.image _) G.bddAbove_image_zeroMultAt

lemma zeroMult_le_iff {m : ℕ} : G.zeroMult ≤ m ↔ ∀ x ∈ G.domainI, G.zeroMultAt x ≤ m :=
  ⟨fun h _ hx ↦ (G.zeroMultAt_le_zeroMult hx).trans h, fun h ↦ by
    obtain ⟨x, hx, hEq⟩ := G.exists_eq_zeroMult
    rw [← hEq]; exact h x hx⟩

/-- Maximum vertical scaling factor $s^* = \max_{i, x \in I} |S_i(x)| < 1$. -/
noncomputable def maxAbsS : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, G.N_pos⟩⟩)
    fun i : Fin G.N ↦ sSup ((fun x ↦ |G.S i x|) '' G.domainI)

lemma maxAbsS_nonneg : 0 ≤ G.maxAbsS := by
  have hi : (⟨0, G.N_pos⟩ : Fin G.N) ∈ Finset.univ := Finset.mem_univ _
  have hle : sSup ((fun x ↦ |G.S ⟨0, G.N_pos⟩ x|) '' G.domainI) ≤ G.maxAbsS :=
    Finset.le_sup' (fun i : Fin G.N ↦ sSup ((fun x ↦ |G.S i x|) '' G.domainI)) hi
  have hbdd : BddAbove ((fun x ↦ |G.S ⟨0, G.N_pos⟩ x|) '' G.domainI) :=
    (G.isCompact_domainI.image_of_continuousOn
      ((G.continuousOn_S ⟨0, G.N_pos⟩).abs)).bddAbove
  have h0 : |G.S ⟨0, G.N_pos⟩ G.x₀| ≤ sSup ((fun x ↦ |G.S ⟨0, G.N_pos⟩ x|) '' G.domainI) :=
    le_csSup hbdd ⟨G.x₀, G.domainI_nonempty.choose_spec.1 |> fun _ ↦ ⟨le_rfl, G.hx.le⟩, rfl⟩
  linarith [abs_nonneg (G.S ⟨0, G.N_pos⟩ G.x₀)]

lemma abs_S_le_maxAbsS (i : Fin G.N) {x : ℝ} (hx : x ∈ G.domainI) :
    |G.S i x| ≤ G.maxAbsS := by
  have hbdd : BddAbove ((fun t ↦ |G.S i t|) '' G.domainI) :=
    (G.isCompact_domainI.image_of_continuousOn ((G.continuousOn_S i).abs)).bddAbove
  exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans
    (Finset.le_sup' (fun j : Fin G.N ↦ sSup ((fun t ↦ |G.S j t|) '' G.domainI))
      (Finset.mem_univ i))

lemma maxAbsS_lt_one : G.maxAbsS < 1 := by
  rw [maxAbsS, Finset.sup'_lt_iff]
  intro i _
  obtain ⟨x, hx, hmax⟩ := G.isCompact_domainI.exists_isMaxOn G.domainI_nonempty
    (G.continuousOn_S i).abs
  have hsup : sSup ((fun t ↦ |G.S i t|) '' G.domainI) = |G.S i x| := by
    refine le_antisymm ?_ ?_
    · exact csSup_le (G.domainI_nonempty.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht)
    · exact le_csSup (G.isCompact_domainI.image_of_continuousOn (G.continuousOn_S i).abs).bddAbove
        ⟨x, hx, rfl⟩
  rw [hsup]
  exact G.hS_lt_one i x hx

/-! ### Sum Function $\gamma$, $\gamma^*$, $\gamma_*$ -/

/-- The sum function $\gamma(x) = \sum_{i=1}^N |S_i(x)|$. -/
def sumFunc (x : ℝ) : ℝ := ∑ i : Fin G.N, |G.S i x|

lemma sumFunc_def : G.sumFunc = fun x ↦ ∑ i : Fin G.N, |G.S i x| := by rfl

@[simp]
lemma sumFunc_apply (x : ℝ) : G.sumFunc x = ∑ i : Fin G.N, |G.S i x| := by rfl

lemma continuousOn_sumFunc : ContinuousOn G.sumFunc G.domainI := by
  rw [sumFunc_def]
  classical
  have hsum : ∀ s : Finset (Fin G.N),
      ContinuousOn (fun x ↦ ∑ i ∈ s, |G.S i x|) G.domainI := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | @insert a s ha ih =>
      have : (fun x ↦ ∑ i ∈ insert a s, |G.S i x|) =
          fun x ↦ |G.S a x| + ∑ i ∈ s, |G.S i x| := by
        ext x; exact Finset.sum_insert ha
      rw [this]
      exact (G.continuousOn_S a).abs.add ih
  exact hsum Finset.univ

lemma sumFunc_nonneg (x : ℝ) : 0 ≤ G.sumFunc x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Maximum $\gamma^* = \max_{x \in I} \gamma(x)$. -/
noncomputable def gammaSup : ℝ := sSup (G.sumFunc '' G.domainI)

/-- Minimum $\gamma_* = \min_{x \in I} \gamma(x)$. -/
noncomputable def gammaInf : ℝ := sInf (G.sumFunc '' G.domainI)

lemma gammaSup_def : G.gammaSup = sSup (G.sumFunc '' G.domainI) := by rfl

lemma gammaInf_def : G.gammaInf = sInf (G.sumFunc '' G.domainI) := by rfl

lemma exists_eq_gammaSup : ∃ x ∈ G.domainI, G.sumFunc x = G.gammaSup := by
  obtain ⟨x, hx, hmax⟩ :=
    G.isCompact_domainI.exists_isMaxOn G.domainI_nonempty G.continuousOn_sumFunc
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup (G.isCompact_domainI.image_of_continuousOn G.continuousOn_sumFunc).bddAbove
      ⟨x, hx, rfl⟩
  · exact csSup_le (G.domainI_nonempty.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht)

lemma exists_eq_gammaInf : ∃ x ∈ G.domainI, G.sumFunc x = G.gammaInf := by
  obtain ⟨x, hx, hmin⟩ :=
    G.isCompact_domainI.exists_isMinOn G.domainI_nonempty G.continuousOn_sumFunc
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csInf (G.domainI_nonempty.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmin ht)
  · exact csInf_le (G.isCompact_domainI.image_of_continuousOn G.continuousOn_sumFunc).bddBelow
      ⟨x, hx, rfl⟩

lemma sumFunc_le_gammaSup {x : ℝ} (hx : x ∈ G.domainI) : G.sumFunc x ≤ G.gammaSup :=
  le_csSup (G.isCompact_domainI.image_of_continuousOn G.continuousOn_sumFunc).bddAbove ⟨x, hx, rfl⟩

lemma gammaInf_le_sumFunc {x : ℝ} (hx : x ∈ G.domainI) : G.gammaInf ≤ G.sumFunc x :=
  csInf_le (G.isCompact_domainI.image_of_continuousOn G.continuousOn_sumFunc).bddBelow ⟨x, hx, rfl⟩

lemma gammaInf_nonneg : 0 ≤ G.gammaInf := by
  obtain ⟨x, _, hx⟩ := G.exists_eq_gammaInf; rw [← hx]; exact G.sumFunc_nonneg x

lemma gammaInf_le_gammaSup : G.gammaInf ≤ G.gammaSup := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_gammaInf; rw [← hEq]; exact G.sumFunc_le_gammaSup hx

lemma gammaSup_nonneg : 0 ≤ G.gammaSup := G.gammaInf_nonneg.trans G.gammaInf_le_gammaSup

/-! ### Vertical Scaling Matrices and Spectral Radius Limits -/

/-- Maximum $\overline{s}_{i, j}^k = \max_{x \in I_j^k} |S_i(x)|$. -/
noncomputable def sBar (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) : ℝ :=
  sSup ((fun x ↦ |G.S i x|) '' subIcc G.N G.x₀ G.xN k j)

/-- Minimum $\underline{s}_{i, j}^k = \min_{x \in I_j^k} |S_i(x)|$. -/
noncomputable def sUnder (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) : ℝ :=
  sInf ((fun x ↦ |G.S i x|) '' subIcc G.N G.x₀ G.xN k j)

lemma sBar_def (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) :
    G.sBar k i j = sSup ((fun x ↦ |G.S i x|) '' subIcc G.N G.x₀ G.xN k j) := by rfl

lemma sUnder_def (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) :
    G.sUnder k i j = sInf ((fun x ↦ |G.S i x|) '' subIcc G.N G.x₀ G.xN k j) := by rfl

lemma exists_eq_sBar (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) :
    ∃ x ∈ subIcc G.N G.x₀ G.xN k j, |G.S i x| = G.sBar k i j := by
  have hsub := subIcc_subset_Icc G.N_pos G.hx.le k j
  have hcont : ContinuousOn (fun x ↦ |G.S i x|) (subIcc G.N G.x₀ G.xN k j) :=
    ((G.continuousOn_S i).abs).mono hsub
  obtain ⟨x, hx, hmax⟩ := (isCompact_subIcc G.N G.x₀ G.xN k j).exists_isMaxOn
    (subIcc_nonempty G.hx.le k j) hcont
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup ((isCompact_subIcc G.N G.x₀ G.xN k j).image_of_continuousOn hcont).bddAbove
      ⟨x, hx, rfl⟩
  · exact csSup_le ((subIcc_nonempty G.hx.le k j).image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht)

lemma exists_eq_sUnder (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) :
    ∃ x ∈ subIcc G.N G.x₀ G.xN k j, |G.S i x| = G.sUnder k i j := by
  have hsub := subIcc_subset_Icc G.N_pos G.hx.le k j
  have hcont : ContinuousOn (fun x ↦ |G.S i x|) (subIcc G.N G.x₀ G.xN k j) :=
    ((G.continuousOn_S i).abs).mono hsub
  obtain ⟨x, hx, hmin⟩ := (isCompact_subIcc G.N G.x₀ G.xN k j).exists_isMinOn
    (subIcc_nonempty G.hx.le k j) hcont
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csInf ((subIcc_nonempty G.hx.le k j).image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact hmin ht)
  · exact csInf_le ((isCompact_subIcc G.N G.x₀ G.xN k j).image_of_continuousOn hcont).bddBelow
      ⟨x, hx, rfl⟩

lemma abs_S_le_sBar {k : ℕ} {i : Fin G.N} {j : Fin (G.N ^ k)} {x : ℝ}
    (hx : x ∈ subIcc G.N G.x₀ G.xN k j) : |G.S i x| ≤ G.sBar k i j := by
  have hcont : ContinuousOn (fun t ↦ |G.S i t|) (subIcc G.N G.x₀ G.xN k j) :=
    ((G.continuousOn_S i).abs).mono (subIcc_subset_Icc G.N_pos G.hx.le k j)
  exact le_csSup ((isCompact_subIcc G.N G.x₀ G.xN k j).image_of_continuousOn hcont).bddAbove
    ⟨x, hx, rfl⟩

lemma sUnder_le_abs_S {k : ℕ} {i : Fin G.N} {j : Fin (G.N ^ k)} {x : ℝ}
    (hx : x ∈ subIcc G.N G.x₀ G.xN k j) : G.sUnder k i j ≤ |G.S i x| := by
  have hcont : ContinuousOn (fun t ↦ |G.S i t|) (subIcc G.N G.x₀ G.xN k j) :=
    ((G.continuousOn_S i).abs).mono (subIcc_subset_Icc G.N_pos G.hx.le k j)
  exact csInf_le ((isCompact_subIcc G.N G.x₀ G.xN k j).image_of_continuousOn hcont).bddBelow
    ⟨x, hx, rfl⟩

lemma sUnder_nonneg (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) : 0 ≤ G.sUnder k i j := by
  obtain ⟨x, _, hx⟩ := G.exists_eq_sUnder k i j; rw [← hx]; exact abs_nonneg _

lemma sUnder_le_sBar (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) : G.sUnder k i j ≤ G.sBar k i j := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_sUnder k i j; rw [← hEq]; exact G.abs_S_le_sBar hx

lemma sBar_nonneg (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) : 0 ≤ G.sBar k i j :=
  (G.sUnder_nonneg k i j).trans (G.sUnder_le_sBar k i j)

lemma sBar_le_maxAbsS (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)) : G.sBar k i j ≤ G.maxAbsS := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_sBar k i j
  rw [← hEq]
  exact G.abs_S_le_maxAbsS i (subIcc_subset_Icc G.N_pos G.hx.le k j hx)

/-- Upper level-$k$ vertical scaling matrix $\overline{M}_k$ ($k \ge 1$) of size $N^k \times N^k$.
For row $r = i N^{k-1} + \ell$ ($0 \le i < N$, $0 \le \ell < N^{k-1}$) and column $j$, the
$(r, j)$-entry is $\overline{s}_{i, j}^k$ if $\ell N \le j < (\ell + 1) N$ (i.e., $j / N = \ell$),
and $0$ otherwise. -/
noncomputable def upperMat (k : ℕ) (hk : 1 ≤ k) : Matrix (Fin (G.N ^ k)) (Fin (G.N ^ k)) ℝ :=
  fun r j ↦
    if j.1 / G.N = r.1 % G.N ^ (k - 1) then
      G.sBar k ⟨r.1 / G.N ^ (k - 1), by
        rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1))]
        have : G.N * G.N ^ (k - 1) = G.N ^ k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        omega⟩ j
    else 0

/-- Lower level-$k$ vertical scaling matrix $\underline{M}_k$ ($k \ge 1$) of size
$N^k \times N^k$. -/
noncomputable def lowerMat (k : ℕ) (hk : 1 ≤ k) : Matrix (Fin (G.N ^ k)) (Fin (G.N ^ k)) ℝ :=
  fun r j ↦
    if j.1 / G.N = r.1 % G.N ^ (k - 1) then
      G.sUnder k ⟨r.1 / G.N ^ (k - 1), by
        rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1))]
        have : G.N * G.N ^ (k - 1) = G.N ^ k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        omega⟩ j
    else 0

lemma upperMat_apply (k : ℕ) (hk : 1 ≤ k) (r j : Fin (G.N ^ k)) :
    G.upperMat k hk r j =
      if j.1 / G.N = r.1 % G.N ^ (k - 1) then
        G.sBar k ⟨r.1 / G.N ^ (k - 1), by
          rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1))]
          have : G.N * G.N ^ (k - 1) = G.N ^ k := by
            conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          omega⟩ j
      else 0 := by rfl

lemma lowerMat_apply (k : ℕ) (hk : 1 ≤ k) (r j : Fin (G.N ^ k)) :
    G.lowerMat k hk r j =
      if j.1 / G.N = r.1 % G.N ^ (k - 1) then
        G.sUnder k ⟨r.1 / G.N ^ (k - 1), by
          rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1))]
          have : G.N * G.N ^ (k - 1) = G.N ^ k := by
            conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          omega⟩ j
      else 0 := by rfl

lemma upperMat_nonneg (k : ℕ) (hk : 1 ≤ k) (r j : Fin (G.N ^ k)) : 0 ≤ G.upperMat k hk r j := by
  rw [upperMat_apply]; split_ifs
  · exact G.sBar_nonneg k _ j
  · exact le_rfl

lemma lowerMat_nonneg (k : ℕ) (hk : 1 ≤ k) (r j : Fin (G.N ^ k)) : 0 ≤ G.lowerMat k hk r j := by
  rw [lowerMat_apply]; split_ifs
  · exact G.sUnder_nonneg k _ j
  · exact le_rfl

lemma lowerMat_le_upperMat (k : ℕ) (hk : 1 ≤ k) (r j : Fin (G.N ^ k)) :
    G.lowerMat k hk r j ≤ G.upperMat k hk r j := by
  rw [lowerMat_apply, upperMat_apply]; split_ifs
  · exact G.sUnder_le_sBar k _ j
  · exact le_rfl

/-- Upper level-$k$ column-sum bound $\overline{\gamma}_k = \max_j \sum_i \overline{s}_{i, j}^k$. -/
noncomputable def gammaBar (k : ℕ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos G.N_pos k⟩⟩)
    fun j : Fin (G.N ^ k) ↦ ∑ i : Fin G.N, G.sBar k i j

lemma gammaBar_def (k : ℕ) :
    G.gammaBar k =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos G.N_pos k⟩⟩)
        fun j : Fin (G.N ^ k) ↦ ∑ i : Fin G.N, G.sBar k i j := by rfl

/-- Lower level-$k$ column-sum bound
$\underline{\gamma}_k = \min_j \sum_i \underline{s}_{i, j}^k$. -/
noncomputable def gammaUnder (k : ℕ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos G.N_pos k⟩⟩)
    fun j : Fin (G.N ^ k) ↦ ∑ i : Fin G.N, G.sUnder k i j

lemma gammaUnder_def (k : ℕ) :
    G.gammaUnder k =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos G.N_pos k⟩⟩)
        fun j : Fin (G.N ^ k) ↦ ∑ i : Fin G.N, G.sUnder k i j := by rfl

/-- Upper spectral radius limit $\rho^* = \inf_{k \ge 1} \rho(\overline{M}_k)$
(equal to $\lim_{k \to \infty} \rho(\overline{M}_k)$ by antitone convergence). -/
noncomputable def rhoSup : ℝ :=
  ⨅ k : ℕ, Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k))

/-- Lower spectral radius limit $\rho_* = \sup_{k \ge 1} \rho(\underline{M}_k)$
(equal to $\lim_{k \to \infty} \rho(\underline{M}_k)$ by monotone convergence). -/
noncomputable def rhoInf : ℝ :=
  ⨆ k : ℕ, Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k))

lemma rhoSup_def :
    G.rhoSup = ⨅ k : ℕ, Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k)) := by rfl

lemma rhoInf_def :
    G.rhoInf = ⨆ k : ℕ, Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k)) := by rfl

/-- Oscillation vector $V(g, k, p) \in \mathbb{R}^{N^k}$ with entries $O_p(g, I_j^k)$. -/
noncomputable def oscVec (g : ℝ → ℝ) (k p : ℕ) : Fin (G.N ^ k) → ℝ :=
  fun j ↦ oscSum G.N g (subIccLeft G.N G.x₀ G.xN k j) (subIccRight G.N G.x₀ G.xN k j) p

lemma oscVec_apply (g : ℝ → ℝ) (k p : ℕ) (j : Fin (G.N ^ k)) :
    G.oscVec g k p j =
      oscSum G.N g (subIccLeft G.N G.x₀ G.xN k j) (subIccRight G.N G.x₀ G.xN k j) p := by rfl

lemma oscVec_nonneg (g : ℝ → ℝ) (k p : ℕ) (j : Fin (G.N ^ k)) : 0 ≤ G.oscVec g k p j :=
  oscSum_nonneg G.N g _ _ p

/-- Error vector $\xi_k(M) \in \mathbb{R}^{N^k}$ with entries
$M \cdot \mathrm{Var}(S_i, I_\ell^{k-1}) + \mathrm{Var}(q_i, I_\ell^{k-1})$ at index
$i N^{k-1} + \ell$. Evaluated at $M = M_f$, this gives the oscillation-recurrence error vector. -/
noncomputable def errVec (M : ℝ) (k : ℕ) (hk : 1 ≤ k) : Fin (G.N ^ k) → ℝ :=
  fun r ↦
    let i : Fin G.N := ⟨r.1 / G.N ^ (k - 1), by
      rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1))]
      have : G.N * G.N ^ (k - 1) = G.N ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      omega⟩
    let ℓ : Fin (G.N ^ (k - 1)) := ⟨r.1 % G.N ^ (k - 1), Nat.mod_lt _ (pow_pos G.N_pos (k - 1))⟩
    M * (eVariationOn (G.S i) (subIcc G.N G.x₀ G.xN (k - 1) ℓ)).toReal +
      (eVariationOn (G.q i) (subIcc G.N G.x₀ G.xN (k - 1) ℓ)).toReal

lemma errVec_apply (M : ℝ) (k : ℕ) (hk : 1 ≤ k) (r : Fin (G.N ^ k)) :
    G.errVec M k hk r =
      let i : Fin G.N := ⟨r.1 / G.N ^ (k - 1), by
        rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1))]
        have : G.N * G.N ^ (k - 1) = G.N ^ k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        omega⟩
      let ℓ : Fin (G.N ^ (k - 1)) := ⟨r.1 % G.N ^ (k - 1), Nat.mod_lt _ (pow_pos G.N_pos (k - 1))⟩
      M * (eVariationOn (G.S i) (subIcc G.N G.x₀ G.xN (k - 1) ℓ)).toReal +
        (eVariationOn (G.q i) (subIcc G.N G.x₀ G.xN (k - 1) ℓ)).toReal := by rfl

lemma errVec_nonneg {M : ℝ} (hM : 0 ≤ M) (k : ℕ) (hk : 1 ≤ k) (r : Fin (G.N ^ k)) :
    0 ≤ G.errVec M k hk r := by
  rw [errVec_apply]
  exact add_nonneg (mul_nonneg hM ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

end GenAffineFIF

end Papers.arxiv_2308_07786
