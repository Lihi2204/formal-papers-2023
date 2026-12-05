module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qu Luo, Zilong Liu, Gaojie Chen, Pei Xiao,
   "Enhancing Signal Space Diversity for SCMA Over Rayleigh Fading Channels", arXiv:2308.13330
   (v1), https://arxiv.org/abs/2308.13330v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# SSD-SCMA System Model, Codebooks, Rayleigh Fading Channel, and MPA Equations

This module formalizes the downlink sparse code multiple access system with quadrature component
delay (`SSD-SCMA`) over Rayleigh fading channels (`arXiv:2308.13330v1`, Section II and
Section V-A):

1. **Factor graphs and SCMA mapping matrices**: `ScmaFactorGraph`, indicator matrix
   `indicatorMatrix`, sparse mapping matrices `mappingMatrix`, user/resource neighborhoods
   `userResources` and `resourceUsers`, and the canonical `(4 × 6)` factor graph
   `factorGraph4x6`.
2. **SCMA codebooks and real I/Q signal space representation**: `ScmaCodebookSystem`,
   `sparseCodeword`, `superimposedComplex`, real I/Q embedding `iqEmbed` / `iqEuclidean` / `iqVec`,
   total trace energy `totalTraceEnergy`, and bit-labeled codebooks `BitCodebookSystem` with
   Hamming distances `userBitHammingDist` and `msgHammingDist`.
3. **Rayleigh fading, AWGN, phase-equalizer invariance, and Markov channel kernels**:
   `rayleighGainMeasure`, `cscmaRayleighGainMeasure`, `awgnRealMeasure`, `phaseRotate`,
   `phaseEqualizeVec`, `ssdConditionalMeasure`, `ssdChannelKernel`, `cscmaConditionalMeasure`,
   `cscmaChannelKernel`, `uniformMsgMeasure`, and the complex Gaussian squared-norm exponential
   law `complexGaussian_normSq_law`.
4. **Message passing algorithm (MPA) detection equations**: `mpaLikelihood`,
   `mpaResourceToUser`, `mpaUserToResourceRaw`, `mpaUserToResource`, and `mpaInit`, together with
   nonnegativity, positivity, normalization, and product-factorization lemmas.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2308_13330

/-! ### 1. Factor Graphs and SCMA Mapping Matrices -/

/-- A sparse code multiple access factor graph with `K` orthogonal resource nodes, `J` user
nodes, and `N` active resources per user, encoded via injective resource-support maps
`supp j : Fin N ↪ Fin K`. -/
@[ext]
structure ScmaFactorGraph (K J N : ℕ) where
  /-- Assignment of `N` distinct active resource nodes to each user `j : Fin J`. -/
  supp : Fin J → (Fin N ↪ Fin K)

section FactorGraph

variable {K J N : ℕ}

/-- The set `φ_j` of active resource nodes used by user `j`. -/
def ScmaFactorGraph.userResources (G : ScmaFactorGraph K J N) (j : Fin J) : Finset (Fin K) :=
  Finset.univ.map (G.supp j)

/-- Definitional unfolding of `ScmaFactorGraph.userResources`. -/
theorem ScmaFactorGraph.userResources_def (G : ScmaFactorGraph K J N) (j : Fin J) :
    G.userResources j = Finset.univ.map (G.supp j) := by rfl

/-- Resource `k` belongs to `G.userResources j` iff `k` is in the range of `G.supp j`. -/
@[simp]
theorem ScmaFactorGraph.mem_userResources {G : ScmaFactorGraph K J N} {j : Fin J} {k : Fin K} :
    k ∈ G.userResources j ↔ ∃ n : Fin N, G.supp j n = k := by
  simp [userResources_def]

/-- Every user occupies exactly `N` distinct resource nodes. -/
@[simp]
theorem ScmaFactorGraph.card_userResources (G : ScmaFactorGraph K J N) (j : Fin J) :
    (G.userResources j).card = N := by
  simp [userResources_def]

/-- The set `ϕ_k` of users colliding on resource node `k`. -/
def ScmaFactorGraph.resourceUsers (G : ScmaFactorGraph K J N) (k : Fin K) : Finset (Fin J) :=
  Finset.univ.filter fun j ↦ k ∈ G.userResources j

/-- Definitional unfolding of `ScmaFactorGraph.resourceUsers`. -/
theorem ScmaFactorGraph.resourceUsers_def (G : ScmaFactorGraph K J N) (k : Fin K) :
    G.resourceUsers k = Finset.univ.filter fun j ↦ k ∈ G.userResources j := by rfl

/-- User `j` collides on resource `k` iff resource `k` is active for user `j`. -/
@[simp]
theorem ScmaFactorGraph.mem_resourceUsers {G : ScmaFactorGraph K J N} {k : Fin K} {j : Fin J} :
    j ∈ G.resourceUsers k ↔ k ∈ G.userResources j := by
  simp [resourceUsers_def]

/-- The `K × J` binary factor-graph indicator matrix `F` (`true` iff `k ∈ φ_j`). -/
def ScmaFactorGraph.indicatorMatrix (G : ScmaFactorGraph K J N) : Matrix (Fin K) (Fin J) Bool :=
  Matrix.of fun k j ↦ decide (k ∈ G.userResources j)

/-- Definitional unfolding of `ScmaFactorGraph.indicatorMatrix`. -/
theorem ScmaFactorGraph.indicatorMatrix_def (G : ScmaFactorGraph K J N) :
    G.indicatorMatrix = Matrix.of fun k j ↦ decide (k ∈ G.userResources j) := by rfl

/-- Entrywise evaluation of the factor-graph indicator matrix. -/
@[simp]
theorem ScmaFactorGraph.indicatorMatrix_apply (G : ScmaFactorGraph K J N)
    (k : Fin K) (j : Fin J) :
    G.indicatorMatrix k j = decide (k ∈ G.userResources j) := by rfl

/-- The indicator entry `(k, j)` is `true` iff resource `k` is active for user `j`. -/
theorem ScmaFactorGraph.indicatorMatrix_eq_true_iff (G : ScmaFactorGraph K J N)
    (k : Fin K) (j : Fin J) :
    G.indicatorMatrix k j = true ↔ k ∈ G.userResources j := by
  simp

/-- The `K × N` sparse mapping matrix `V_j` embedding `N`-dimensional codewords into `ℝ^K`. -/
def ScmaFactorGraph.mappingMatrix (G : ScmaFactorGraph K J N) (j : Fin J) :
    Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k n ↦ if G.supp j n = k then 1 else 0

/-- Definitional unfolding of `ScmaFactorGraph.mappingMatrix`. -/
theorem ScmaFactorGraph.mappingMatrix_def (G : ScmaFactorGraph K J N) (j : Fin J) :
    G.mappingMatrix j = Matrix.of fun k n ↦ if G.supp j n = k then 1 else 0 := by rfl

/-- Entrywise evaluation of `ScmaFactorGraph.mappingMatrix`. -/
@[simp]
theorem ScmaFactorGraph.mappingMatrix_apply (G : ScmaFactorGraph K J N)
    (j : Fin J) (k : Fin K) (n : Fin N) :
    G.mappingMatrix j k n = if G.supp j n = k then 1 else 0 := by rfl

/-- Columns of the sparse mapping matrix `V_j` are orthonormal: `V_jᵀ * V_j = I_N`. -/
theorem ScmaFactorGraph.mappingMatrix_transpose_mul_self (G : ScmaFactorGraph K J N)
    (j : Fin J) :
    (G.mappingMatrix j)ᵀ * G.mappingMatrix j = 1 := by
  ext n n'
  simp [Matrix.mul_apply, (G.supp j).injective.eq_iff, Matrix.one_apply, eq_comm]

/-- Entrywise product `V_j * V_jᵀ`: diagonal `1` on `φ_j` and `0` elsewhere. -/
theorem ScmaFactorGraph.mappingMatrix_mul_transpose_apply (G : ScmaFactorGraph K J N)
    (j : Fin J) (k k' : Fin K) :
    (G.mappingMatrix j * (G.mappingMatrix j)ᵀ) k k' =
      if k = k' ∧ k ∈ G.userResources j then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mappingMatrix_apply, mem_userResources]
  by_cases hkk : k = k'
  · subst hkk
    by_cases hk : ∃ n : Fin N, G.supp j n = k
    · rcases hk with ⟨n, rfl⟩
      rw [ite_eq_left ⟨rfl, n, rfl⟩]
      simp [(G.supp j).injective.eq_iff]
    · rw [ite_eq_right (by simpa using hk)]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hn : G.supp j n ≠ k := fun h ↦ hk ⟨n, h⟩
      simp [hn]
  · rw [ite_eq_right fun h ↦ hkk h.1]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases hn : G.supp j n = k
    · simp [hn, hkk]
    · simp [hn]

/-- Diagonal entries of `V_j * V_jᵀ` recover the indicator column `f_j = diag(V_j V_jᵀ)`. -/
theorem ScmaFactorGraph.mappingMatrix_mul_transpose_diag (G : ScmaFactorGraph K J N)
    (j : Fin J) (k : Fin K) :
    (G.mappingMatrix j * (G.mappingMatrix j)ᵀ) k k =
      if k ∈ G.userResources j then 1 else 0 := by
  simpa using G.mappingMatrix_mul_transpose_apply j k k

/-- The indicator entry `(k, j)` is `true` iff `(V_j * V_jᵀ)_{k,k} = 1`. -/
theorem ScmaFactorGraph.indicatorMatrix_eq_true_iff_diag (G : ScmaFactorGraph K J N)
    (k : Fin K) (j : Fin J) :
    G.indicatorMatrix k j = true ↔ (G.mappingMatrix j * (G.mappingMatrix j)ᵀ) k k = 1 := by
  rw [indicatorMatrix_eq_true_iff, mappingMatrix_mul_transpose_diag]
  split_ifs with hk
  · simp [hk]
  · simp [hk]

end FactorGraph

private def pairEmbed4 (a b : Fin 4) (hab : a ≠ b) : Fin 2 ↪ Fin 4 where
  toFun n := if n = 0 then a else b
  inj' n₁ n₂ h := by
    fin_cases n₁ <;> fin_cases n₂ <;> simp_all

/-- Canonical `(4 × 6)` SCMA factor graph with `N = 2` active resources per user and `d_f = 3`
users colliding per resource node. -/
def factorGraph4x6 : ScmaFactorGraph 4 6 2 where
  supp j := match j with
    | 0 => pairEmbed4 1 3 (by decide)
    | 1 => pairEmbed4 0 2 (by decide)
    | 2 => pairEmbed4 0 1 (by decide)
    | 3 => pairEmbed4 2 3 (by decide)
    | 4 => pairEmbed4 0 3 (by decide)
    | 5 => pairEmbed4 1 2 (by decide)

/-- Entrywise evaluation of the resource-support map of `factorGraph4x6`. -/
@[simp]
theorem factorGraph4x6_supp_apply (j : Fin 6) (n : Fin 2) :
    factorGraph4x6.supp j n =
      match j with
      | 0 => if n = 0 then 1 else 3
      | 1 => if n = 0 then 0 else 2
      | 2 => if n = 0 then 0 else 1
      | 3 => if n = 0 then 2 else 3
      | 4 => if n = 0 then 0 else 3
      | 5 => if n = 0 then 1 else 2 := by
  fin_cases j <;> rfl

/-- Mapping matrix `V₁` (`j = 0`) of `factorGraph4x6`. -/
theorem factorGraph4x6_mappingMatrix_zero :
    factorGraph4x6.mappingMatrix 0 = Matrix.of (fun k : Fin 4 ↦
      (match k with
      | 0 => ![0, 0]
      | 1 => ![1, 0]
      | 2 => ![0, 0]
      | 3 => ![0, 1] : Fin 2 → ℝ)) := by
  ext k n
  fin_cases k <;> fin_cases n <;> simp

/-- Mapping matrix `V₂` (`j = 1`) of `factorGraph4x6`. -/
theorem factorGraph4x6_mappingMatrix_one :
    factorGraph4x6.mappingMatrix 1 = Matrix.of (fun k : Fin 4 ↦
      (match k with
      | 0 => ![1, 0]
      | 1 => ![0, 0]
      | 2 => ![0, 1]
      | 3 => ![0, 0] : Fin 2 → ℝ)) := by
  ext k n
  fin_cases k <;> fin_cases n <;> simp

/-- Indicator matrix `F_{4 × 6}` of `factorGraph4x6`. -/
theorem factorGraph4x6_indicatorMatrix :
    factorGraph4x6.indicatorMatrix = Matrix.of (fun k : Fin 4 ↦
      match k with
      | 0 => ![false, true,  true,  false, true,  false]
      | 1 => ![true,  false, true,  false, false, true]
      | 2 => ![false, true,  false, true,  false, true]
      | 3 => ![true,  false, false, true,  true,  false]) := by
  ext k j
  fin_cases k <;> fin_cases j <;> simp [Fin.exists_fin_two]

/-- Each resource node in `factorGraph4x6` serves `d_f = 3` users. -/
theorem factorGraph4x6_card_resourceUsers (k : Fin 4) :
    (factorGraph4x6.resourceUsers k).card = 3 := by
  fin_cases k
  · have hset : factorGraph4x6.resourceUsers 0 = {1, 2, 4} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    exact (congrArg Finset.card hset).trans (by decide)
  · have hset : factorGraph4x6.resourceUsers 1 = {0, 2, 5} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    exact (congrArg Finset.card hset).trans (by decide)
  · have hset : factorGraph4x6.resourceUsers 2 = {1, 3, 5} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    exact (congrArg Finset.card hset).trans (by decide)
  · have hset : factorGraph4x6.resourceUsers 3 = {0, 3, 4} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    exact (congrArg Finset.card hset).trans (by decide)

/-- Each user in `factorGraph4x6` occupies `d_v = 2` resource nodes. -/
theorem factorGraph4x6_card_userResources (j : Fin 6) :
    (factorGraph4x6.userResources j).card = 2 :=
  factorGraph4x6.card_userResources j

/-! ### 2. Codebook System and Signal-Space I/Q Representation -/

/-- A downlink SCMA codebook collection of `J` users, each with `M` codewords of length `N`
mapped over `K` orthogonal resources via `graph`. -/
@[ext]
structure ScmaCodebookSystem (K J N M : ℕ) where
  /-- Underlying `K × J` factor graph. -/
  graph : ScmaFactorGraph K J N
  /-- Compact `N`-dimensional constellation codewords `c_{j, m}` for each user `j` and index
  `m`. -/
  userCode : Fin J → Fin M → Fin N → ℂ

section CodebookSystem

variable {K J N M : ℕ}

/-- Sparse `K`-dimensional complex codeword `x_{j, m} = V_j c_{j, m}` for user `j` and message
`m`. -/
def ScmaCodebookSystem.sparseCodeword (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin M) : Fin K → ℂ :=
  ((S.graph.mappingMatrix j).map Complex.ofReal) *ᵥ (S.userCode j m)

/-- Definitional unfolding of `ScmaCodebookSystem.sparseCodeword`. -/
theorem ScmaCodebookSystem.sparseCodeword_def (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin M) :
    S.sparseCodeword j m = ((S.graph.mappingMatrix j).map Complex.ofReal) *ᵥ (S.userCode j m) := by
      rfl

/-- Entrywise formula for `ScmaCodebookSystem.sparseCodeword`. -/
theorem ScmaCodebookSystem.sparseCodeword_apply (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin M) (k : Fin K) :
    S.sparseCodeword j m k = ∑ n : Fin N, if S.graph.supp j n = k then S.userCode j m n else 0 := by
  simp only [sparseCodeword_def, Matrix.mulVec, dotProduct, Matrix.map_apply,
    ScmaFactorGraph.mappingMatrix_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

/-- At the `n`-th active resource `S.graph.supp j n`, `sparseCodeword` equals `userCode j m n`. -/
@[simp]
theorem ScmaCodebookSystem.sparseCodeword_supp (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin M) (n : Fin N) :
    S.sparseCodeword j m (S.graph.supp j n) = S.userCode j m n := by
  simp [sparseCodeword_apply, (S.graph.supp j).injective.eq_iff]

/-- Outside user `j`'s active resource set `φ_j`, `sparseCodeword` vanishes. -/
theorem ScmaCodebookSystem.sparseCodeword_eq_zero_of_notMem (S : ScmaCodebookSystem K J N M)
    {j : Fin J} {k : Fin K} (m : Fin M) (hk : k ∉ S.graph.userResources j) :
    S.sparseCodeword j m k = 0 := by
  rw [ScmaFactorGraph.mem_userResources, not_exists] at hk
  simp [sparseCodeword_apply, hk]

/-- Sum of squared norms of the sparse codeword equals that of the compact codeword. -/
theorem ScmaCodebookSystem.sum_normSq_sparseCodeword (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin M) :
    ∑ k : Fin K, ‖S.sparseCodeword j m k‖ ^ 2 = ∑ n : Fin N, ‖S.userCode j m n‖ ^ 2 := by
  have hsplit :
      ∑ k : Fin K, ‖S.sparseCodeword j m k‖ ^ 2 =
        ∑ k ∈ S.graph.userResources j, ‖S.sparseCodeword j m k‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp [S.sparseCodeword_eq_zero_of_notMem m hk]
  rw [hsplit, ScmaFactorGraph.userResources_def, Finset.sum_map]
  simp

/-- Superimposed complex transmitted signal `r(m) = ∑ j, x_{j, m_j}` across all `J` users. -/
def ScmaCodebookSystem.superimposedComplex (S : ScmaCodebookSystem K J N M)
    (m : Fin J → Fin M) : Fin K → ℂ :=
  fun k ↦ ∑ j : Fin J, S.sparseCodeword j (m j) k

/-- Definitional unfolding of `ScmaCodebookSystem.superimposedComplex`. -/
theorem ScmaCodebookSystem.superimposedComplex_def (S : ScmaCodebookSystem K J N M)
    (m : Fin J → Fin M) :
    S.superimposedComplex m = fun k ↦ ∑ j : Fin J, S.sparseCodeword j (m j) k := by rfl

/-- Entrywise evaluation of `ScmaCodebookSystem.superimposedComplex`. -/
@[simp]
theorem ScmaCodebookSystem.superimposedComplex_apply (S : ScmaCodebookSystem K J N M)
    (m : Fin J → Fin M) (k : Fin K) :
    S.superimposedComplex m k = ∑ j : Fin J, S.sparseCodeword j (m j) k := by rfl

/-- On resource `k`, `superimposedComplex m k` reduces to the colliding users `ϕ_k`. -/
theorem ScmaCodebookSystem.superimposedComplex_apply_eq_sum_resourceUsers
    (S : ScmaCodebookSystem K J N M) (m : Fin J → Fin M) (k : Fin K) :
    S.superimposedComplex m k =
      ∑ j ∈ S.graph.resourceUsers k, S.sparseCodeword j (m j) k := by
  rw [superimposedComplex_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [ScmaFactorGraph.mem_resourceUsers] at hj
  exact S.sparseCodeword_eq_zero_of_notMem (m j) hj

/-- Real I/Q embedding of a `K`-dimensional complex vector into `Fin K × Bool → ℝ`, with
`false` indexing the in-phase (real) component and `true` indexing the quadrature (imaginary)
component. -/
def iqEmbed (r : Fin K → ℂ) : Fin K × Bool → ℝ :=
  fun p ↦ if p.2 then (r p.1).im else (r p.1).re

/-- Definitional unfolding of `iqEmbed`. -/
theorem iqEmbed_def (r : Fin K → ℂ) :
    iqEmbed r = fun p ↦ if p.2 then (r p.1).im else (r p.1).re := by rfl

/-- Coordinatewise evaluation of `iqEmbed`. -/
@[simp]
theorem iqEmbed_apply (r : Fin K → ℂ) (p : Fin K × Bool) :
    iqEmbed r p = if p.2 then (r p.1).im else (r p.1).re := by rfl

/-- In-phase coordinate of `iqEmbed r`. -/
theorem iqEmbed_false (r : Fin K → ℂ) (k : Fin K) : iqEmbed r (k, false) = (r k).re := by rfl

/-- Quadrature coordinate of `iqEmbed r`. -/
theorem iqEmbed_true (r : Fin K → ℂ) (k : Fin K) : iqEmbed r (k, true) = (r k).im := by rfl

/-- `iqEmbed` preserves addition. -/
theorem iqEmbed_add (r₁ r₂ : Fin K → ℂ) : iqEmbed (r₁ + r₂) = iqEmbed r₁ + iqEmbed r₂ := by
  ext ⟨k, l⟩
  cases l <;> simp

/-- `iqEmbed` preserves subtraction. -/
theorem iqEmbed_sub (r₁ r₂ : Fin K → ℂ) : iqEmbed (r₁ - r₂) = iqEmbed r₁ - iqEmbed r₂ := by
  ext ⟨k, l⟩
  cases l <;> simp

/-- Squared Euclidean norm is preserved by the real I/Q embedding. -/
theorem sum_sq_iqEmbed (r : Fin K → ℂ) :
    ∑ p : Fin K × Bool, (iqEmbed r p) ^ 2 = ∑ k : Fin K, ‖r k‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool, iqEmbed_false, iqEmbed_true, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, sq, sq, add_comm]

/-- Euclidean-space version of `iqEmbed` in `EuclideanSpace ℝ (Fin K × Bool)`. -/
def iqEuclidean (r : Fin K → ℂ) : EuclideanSpace ℝ (Fin K × Bool) :=
  WithLp.toLp 2 (iqEmbed r)

/-- Definitional unfolding of `iqEuclidean`. -/
theorem iqEuclidean_def (r : Fin K → ℂ) : iqEuclidean r = WithLp.toLp 2 (iqEmbed r) := by rfl

/-- Coordinatewise evaluation of `iqEuclidean`. -/
@[simp]
theorem iqEuclidean_apply (r : Fin K → ℂ) (p : Fin K × Bool) :
    iqEuclidean r p = iqEmbed r p := by rfl

/-- Squared Euclidean norm of `iqEuclidean r` equals `∑ k, ‖r k‖ ^ 2`. -/
theorem norm_sq_iqEuclidean (r : Fin K → ℂ) :
    ‖iqEuclidean r‖ ^ 2 = ∑ k : Fin K, ‖r k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [iqEuclidean_apply, Real.norm_eq_abs, sq_abs]
  exact sum_sq_iqEmbed r

/-- Squared Euclidean distance in `EuclideanSpace ℝ (Fin K × Bool)` agrees with the complex
superimposed codeword distance. -/
theorem dist_sq_iqEuclidean (r₁ r₂ : Fin K → ℂ) :
    ‖iqEuclidean r₁ - iqEuclidean r₂‖ ^ 2 = ∑ k : Fin K, ‖r₁ k - r₂ k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsub : ∀ p, (iqEuclidean r₁ - iqEuclidean r₂) p = iqEmbed (r₁ - r₂) p := by
    intro p
    simp only [PiLp.sub_apply, iqEuclidean_apply, iqEmbed_sub, Pi.sub_apply]
  simp_rw [hsub, Real.norm_eq_abs, sq_abs]
  exact sum_sq_iqEmbed (r₁ - r₂)

/-- The `2K`-dimensional real I/Q signal vector `w(m)` associated with multiuser message `m`. -/
def ScmaCodebookSystem.iqVec (S : ScmaCodebookSystem K J N M) (m : Fin J → Fin M) :
    Fin K × Bool → ℝ :=
  iqEmbed (S.superimposedComplex m)

/-- Definitional unfolding of `ScmaCodebookSystem.iqVec`. -/
theorem ScmaCodebookSystem.iqVec_def (S : ScmaCodebookSystem K J N M) (m : Fin J → Fin M) :
    S.iqVec m = iqEmbed (S.superimposedComplex m) := by rfl

/-- Coordinatewise evaluation of `ScmaCodebookSystem.iqVec`. -/
@[simp]
theorem ScmaCodebookSystem.iqVec_apply (S : ScmaCodebookSystem K J N M)
    (m : Fin J → Fin M) (p : Fin K × Bool) :
    S.iqVec m p = if p.2 then (S.superimposedComplex m p.1).im
      else (S.superimposedComplex m p.1).re := by rfl

/-- In-phase component of `S.iqVec m` at resource `k` expressed over colliding users `ϕ_k`. -/
theorem ScmaCodebookSystem.iqVec_false (S : ScmaCodebookSystem K J N M)
    (m : Fin J → Fin M) (k : Fin K) :
    S.iqVec m (k, false) =
      ∑ j ∈ S.graph.resourceUsers k, (S.sparseCodeword j (m j) k).re := by
  rw [iqVec_apply, ite_eq_right Bool.false_ne_true, superimposedComplex_apply_eq_sum_resourceUsers,
    Complex.re_sum]

/-- Quadrature component of `S.iqVec m` at resource `k` expressed over colliding users `ϕ_k`. -/
theorem ScmaCodebookSystem.iqVec_true (S : ScmaCodebookSystem K J N M)
    (m : Fin J → Fin M) (k : Fin K) :
    S.iqVec m (k, true) =
      ∑ j ∈ S.graph.resourceUsers k, (S.sparseCodeword j (m j) k).im := by
  rw [iqVec_apply, ite_eq_left rfl, superimposedComplex_apply_eq_sum_resourceUsers, Complex.im_sum]

/-- Squared Euclidean difference between two I/Q signal vectors equals the complex codeword
squared distance. -/
theorem ScmaCodebookSystem.sum_sq_sub_iqVec (S : ScmaCodebookSystem K J N M)
    (m₁ m₂ : Fin J → Fin M) :
    ∑ p : Fin K × Bool, (S.iqVec m₁ p - S.iqVec m₂ p) ^ 2 =
      ∑ k : Fin K, ‖S.superimposedComplex m₁ k - S.superimposedComplex m₂ k‖ ^ 2 := by
  have hsub : ∀ p, S.iqVec m₁ p - S.iqVec m₂ p =
      iqEmbed (S.superimposedComplex m₁ - S.superimposedComplex m₂) p := by
    intro p
    simp only [iqVec_def, iqEmbed_sub, Pi.sub_apply]
  simp_rw [hsub]
  exact sum_sq_iqEmbed (S.superimposedComplex m₁ - S.superimposedComplex m₂)

/-- Total codebook energy `∑_{j=1}^J Tr(X_j^H X_j)` across all users and codewords. -/
def ScmaCodebookSystem.totalTraceEnergy (S : ScmaCodebookSystem K J N M) : ℝ :=
  ∑ j : Fin J, ∑ m : Fin M, ∑ n : Fin N, ‖S.userCode j m n‖ ^ 2

/-- Definitional unfolding of `ScmaCodebookSystem.totalTraceEnergy`. -/
theorem ScmaCodebookSystem.totalTraceEnergy_def (S : ScmaCodebookSystem K J N M) :
    S.totalTraceEnergy = ∑ j : Fin J, ∑ m : Fin M, ∑ n : Fin N, ‖S.userCode j m n‖ ^ 2 := by rfl

/-- Total codebook trace energy is nonnegative. -/
theorem ScmaCodebookSystem.totalTraceEnergy_nonneg (S : ScmaCodebookSystem K J N M) :
    0 ≤ S.totalTraceEnergy := by
  rw [totalTraceEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Total trace energy expressed in terms of the `K`-dimensional sparse codewords `x_{j,m}`. -/
theorem ScmaCodebookSystem.totalTraceEnergy_eq_sum_sparseCodeword
    (S : ScmaCodebookSystem K J N M) :
    S.totalTraceEnergy =
      ∑ j : Fin J, ∑ m : Fin M, ∑ k : Fin K, ‖S.sparseCodeword j m k‖ ^ 2 := by
  rw [totalTraceEnergy_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  exact (S.sum_normSq_sparseCodeword j m).symm

end CodebookSystem

/-- SCMA codebook system equipped with `b`-bit binary codeword labels per user. -/
@[ext]
structure BitCodebookSystem (K J N M b : ℕ) extends ScmaCodebookSystem K J N M where
  /-- Binary labeling map assigning a `b`-bit vector to each user's codeword index. -/
  label : Fin J → Fin M → (Fin b → Bool)

section BitCodebook

variable {K J N M b : ℕ}

/-- Bit-level Hamming distance between user `j`'s codewords `m` and `m'`. -/
def BitCodebookSystem.userBitHammingDist (B : BitCodebookSystem K J N M b)
    (j : Fin J) (m m' : Fin M) : ℕ :=
  hammingDist (B.label j m) (B.label j m')

/-- Definitional unfolding of `BitCodebookSystem.userBitHammingDist`. -/
theorem BitCodebookSystem.userBitHammingDist_def (B : BitCodebookSystem K J N M b)
    (j : Fin J) (m m' : Fin M) :
    B.userBitHammingDist j m m' = hammingDist (B.label j m) (B.label j m') := by rfl

/-- Total bit-level Hamming distance `n_E(m, m')` between multiuser messages `m` and `m'`. -/
def BitCodebookSystem.msgHammingDist (B : BitCodebookSystem K J N M b)
    (m m' : Fin J → Fin M) : ℕ :=
  ∑ j : Fin J, B.userBitHammingDist j (m j) (m' j)

/-- Definitional unfolding of `BitCodebookSystem.msgHammingDist`. -/
theorem BitCodebookSystem.msgHammingDist_def (B : BitCodebookSystem K J N M b)
    (m m' : Fin J → Fin M) :
    B.msgHammingDist m m' = ∑ j : Fin J, hammingDist (B.label j (m j)) (B.label j (m' j)) := by rfl

/-- Hamming distance from a multiuser message to itself is zero. -/
@[simp]
theorem BitCodebookSystem.msgHammingDist_self (B : BitCodebookSystem K J N M b)
    (m : Fin J → Fin M) :
    B.msgHammingDist m m = 0 := by
  simp [msgHammingDist_def]

/-- Multiuser bit Hamming distance is symmetric. -/
theorem BitCodebookSystem.msgHammingDist_comm (B : BitCodebookSystem K J N M b)
    (m m' : Fin J → Fin M) :
    B.msgHammingDist m m' = B.msgHammingDist m' m := by
  simp only [msgHammingDist_def]
  refine Finset.sum_congr rfl fun j _ ↦ hammingDist_comm _ _

/-- Triangle inequality for multiuser bit Hamming distance. -/
theorem BitCodebookSystem.msgHammingDist_triangle (B : BitCodebookSystem K J N M b)
    (m₁ m₂ m₃ : Fin J → Fin M) :
    B.msgHammingDist m₁ m₃ ≤ B.msgHammingDist m₁ m₂ + B.msgHammingDist m₂ m₃ := by
  simp only [msgHammingDist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ hammingDist_triangle _ _ _

/-- Multiuser bit Hamming distance is bounded above by the total number of bits `J * b`. -/
theorem BitCodebookSystem.msgHammingDist_le (B : BitCodebookSystem K J N M b)
    (m m' : Fin J → Fin M) :
    B.msgHammingDist m m' ≤ J * b := by
  rw [msgHammingDist_def]
  calc
    ∑ j : Fin J, hammingDist (B.label j (m j)) (B.label j (m' j))
        ≤ ∑ _j : Fin J, b :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa using hammingDist_le_card_fintype (x := B.label j (m j)) (y := B.label j (m' j))
    _ = J * b := by simp

/-- Standard `b`-bit binary representation of an index `m : Fin M`. -/
def natBitLabel (b M : ℕ) (m : Fin M) (i : Fin b) : Bool :=
  m.val.testBit i.val

/-- Definitional unfolding of `natBitLabel`. -/
theorem natBitLabel_def (b M : ℕ) (m : Fin M) (i : Fin b) :
    natBitLabel b M m i = m.val.testBit i.val := by rfl

/-- `natBitLabel b M` is injective whenever `M ≤ 2 ^ b`. -/
theorem natBitLabel_injective {b M : ℕ} (hM : M ≤ 2 ^ b) :
    Function.Injective (natBitLabel b M) := by
  intro m₁ m₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < b
  · exact congr_fun h ⟨k, hk⟩
  · have hm₁ : m₁.val < 2 ^ k :=
      m₁.isLt.trans_le (hM.trans (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hk)))
    have hm₂ : m₂.val < 2 ^ k :=
      m₂.isLt.trans_le (hM.trans (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hk)))
    rw [Nat.testBit_lt_two_pow hm₁, Nat.testBit_lt_two_pow hm₂]

end BitCodebook

/-! ### 3. Rayleigh Fading, AWGN, Phase-Equalizer Invariance, and Channel Kernels -/

/-- Squared Rayleigh fading gains `s_{k, l} = |h_{k, l}|^2 ~ Exp(1)` independently across
in-phase and quadrature components `(k, l) : Fin K × Bool`. -/
def rayleighGainMeasure (K : ℕ) : Measure (Fin K × Bool → ℝ) :=
  Measure.pi fun _ ↦ ProbabilityTheory.expMeasure 1

/-- Definitional unfolding of `rayleighGainMeasure`. -/
theorem rayleighGainMeasure_def (K : ℕ) :
    rayleighGainMeasure K = Measure.pi fun _ ↦ ProbabilityTheory.expMeasure 1 := by rfl

/-- `rayleighGainMeasure K` is a probability measure. -/
instance isProbabilityMeasure_rayleighGainMeasure (K : ℕ) :
    IsProbabilityMeasure (rayleighGainMeasure K) := by
  rw [rayleighGainMeasure_def]
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  infer_instance

/-- Squared Rayleigh fading gains are almost surely strictly positive on all coordinates. -/
theorem ae_pos_rayleighGainMeasure (K : ℕ) :
    ∀ᵐ s ∂rayleighGainMeasure K, ∀ p : Fin K × Bool, 0 < s p := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_all_iff]
  intro p
  rw [rayleighGainMeasure_def]
  exact (Measure.quasiMeasurePreserving_eval (fun _ ↦ ProbabilityTheory.expMeasure 1) p).ae
    (TauCeti.Probability.ae_pos_expMeasure 1)

/-- Squared Rayleigh fading gains are almost surely nonnegative on all coordinates. -/
theorem ae_nonneg_rayleighGainMeasure (K : ℕ) :
    ∀ᵐ s ∂rayleighGainMeasure K, ∀ p : Fin K × Bool, 0 ≤ s p :=
  (ae_pos_rayleighGainMeasure K).mono fun _ hs p ↦ (hs p).le

/-- Laplace transform of the unit-rate exponential law: `∫ exp(-(c * x)) d(Exp 1) = (1 + c)⁻¹`
for `0 ≤ c`. -/
theorem integral_exp_neg_mul_expMeasure {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : ℝ, Real.exp (-(c * x)) ∂ProbabilityTheory.expMeasure 1 = (1 + c)⁻¹ := by
  have hneg : (-c : ℝ) < 1 := by linarith
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -c) zero_lt_one hneg
  rw [ProbabilityTheory.mgf] at hmgf
  simpa only [id_eq, neg_mul, sub_neg_eq_add, one_div] using hmgf

/-- Expectation of `∏ p, exp(-(c p * s p))` under `rayleighGainMeasure K`. -/
theorem integral_prod_exp_neg_mul_rayleighGainMeasure {K : ℕ} (c : Fin K × Bool → ℝ)
    (hc : ∀ p, 0 ≤ c p) :
    ∫ s : Fin K × Bool → ℝ, (∏ p : Fin K × Bool, Real.exp (-(c p * s p)))
      ∂rayleighGainMeasure K = ∏ p : Fin K × Bool, (1 + c p)⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [rayleighGainMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun p x ↦ Real.exp (-(c p * x)))]
  refine Finset.prod_congr rfl fun p _ ↦ integral_exp_neg_mul_expMeasure (hc p)

/-- Squared norm of a bivariate independent Gaussian `(gaussianReal 0 2⁻¹) × (gaussianReal 0 2⁻¹)`
has unit-rate exponential law `expMeasure 1`. -/
theorem prod_gaussianReal_map_sum_sq :
    ((ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)).prod
      (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0))).map
        (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) =
      ProbabilityTheory.expMeasure 1 := by
  let μpi : Measure (Bool → ℝ) :=
    Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)
  let e : (Bool → ℝ) → ℝ × ℝ := fun y ↦ (y false, y true)
  have he : Measurable e := by fun_prop
  have hprod : μpi.map e =
      (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)).prod
        (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply he (hs.prod ht)]
    have hpre : e ⁻¹' (s ×ˢ t) = Set.univ.pi (fun b ↦ if b then t else s) := by
      ext y
      simp [e]
    rw [hpre, Measure.pi_pi, Fintype.prod_bool]
    simp [mul_comm]
  have hcomp :
      (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) ∘ e = fun y : Bool → ℝ ↦ ∑ b : Bool, y b ^ 2 := by
    ext y
    simp [e, add_comm]
  rw [← hprod, Measure.map_map (by fun_prop) he, hcomp]
  rw [TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Bool) (2⁻¹ : ℝ≥0)]
  rw [Fintype.card_bool, Nat.cast_ofNat, TauCeti.Probability.chiSquaredMeasure_two]
  have hhalf : (0 : ℝ) < ((2⁻¹ : ℝ≥0) : ℝ) := by positivity
  rw [TauCeti.Probability.expMeasure_map_const_mul hhalf]
  norm_num

/-- A complex Gaussian variable whose real and imaginary parts are independent `𝒩(0, 1/2)`
random variables has squared magnitude distributed as `Exp(1)`. -/
theorem complexGaussian_normSq_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ × ℝ}
    (hIndep : ProbabilityTheory.IndepFun (fun ω ↦ (Z ω).1) (fun ω ↦ (Z ω).2) P)
    (hRe : ProbabilityTheory.HasLaw (fun ω ↦ (Z ω).1)
      (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hIm : ProbabilityTheory.HasLaw (fun ω ↦ (Z ω).2)
      (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (Z ω).1 ^ 2 + (Z ω).2 ^ 2)
      (ProbabilityTheory.expMeasure 1) P := by
  have hP : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := fun ω ↦ (Z ω).1),
      ← Measure.map_apply_of_aemeasurable hRe.aemeasurable MeasurableSet.univ,
      hRe.map_eq, measure_univ]⟩
  have hpair : ProbabilityTheory.HasLaw Z
      ((ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)).prod
        (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0))) P := by
    have hZ := hIndep.hasLaw_prod hRe hIm
    simpa using hZ
  have hsq : ProbabilityTheory.HasLaw (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2)
      (ProbabilityTheory.expMeasure 1)
      ((ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)).prod
        (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0))) :=
    ⟨by fun_prop, prod_gaussianReal_map_sum_sq⟩
  simpa [Function.comp_def] using hsq.comp hpair

/-- Conventional SCMA Rayleigh squared fading gains `s_k = |h_k|^2 ~ Exp(1)` shared across
in-phase and quadrature components of each resource `k : Fin K`. -/
def cscmaRayleighGainMeasure (K : ℕ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ ↦ ProbabilityTheory.expMeasure 1

/-- Definitional unfolding of `cscmaRayleighGainMeasure`. -/
theorem cscmaRayleighGainMeasure_def (K : ℕ) :
    cscmaRayleighGainMeasure K = Measure.pi fun _ ↦ ProbabilityTheory.expMeasure 1 := by rfl

/-- `cscmaRayleighGainMeasure K` is a probability measure. -/
instance isProbabilityMeasure_cscmaRayleighGainMeasure (K : ℕ) :
    IsProbabilityMeasure (cscmaRayleighGainMeasure K) := by
  rw [cscmaRayleighGainMeasure_def]
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  infer_instance

/-- Conventional SCMA Rayleigh squared gains are almost surely strictly positive. -/
theorem ae_pos_cscmaRayleighGainMeasure (K : ℕ) :
    ∀ᵐ s ∂cscmaRayleighGainMeasure K, ∀ k : Fin K, 0 < s k := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_all_iff]
  intro k
  rw [cscmaRayleighGainMeasure_def]
  exact (Measure.quasiMeasurePreserving_eval (fun _ ↦ ProbabilityTheory.expMeasure 1) k).ae
    (TauCeti.Probability.ae_pos_expMeasure 1)

/-- Expectation of `∏ k, exp(-(c k * s k))` under `cscmaRayleighGainMeasure K`. -/
theorem integral_prod_exp_neg_mul_cscmaRayleighGainMeasure {K : ℕ} (c : Fin K → ℝ)
    (hc : ∀ k, 0 ≤ c k) :
    ∫ s : Fin K → ℝ, (∏ k : Fin K, Real.exp (-(c k * s k)))
      ∂cscmaRayleighGainMeasure K = ∏ k : Fin K, (1 + c k)⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [cscmaRayleighGainMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun k x ↦ Real.exp (-(c k * x)))]
  refine Finset.prod_congr rfl fun k _ ↦ integral_exp_neg_mul_expMeasure (hc k)

/-- Real `2K`-dimensional AWGN measure with independent `𝒩(0, N_0 / 2)` entries. -/
def awgnRealMeasure (K : ℕ) (N0 : ℝ) : Measure (Fin K × Bool → ℝ) :=
  Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal

/-- Definitional unfolding of `awgnRealMeasure`. -/
theorem awgnRealMeasure_def (K : ℕ) (N0 : ℝ) :
    awgnRealMeasure K N0 =
      Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal := by rfl

/-- `awgnRealMeasure K N0` is a probability measure. -/
instance isProbabilityMeasure_awgnRealMeasure (K : ℕ) (N0 : ℝ) :
    IsProbabilityMeasure (awgnRealMeasure K N0) := by
  rw [awgnRealMeasure_def]
  infer_instance

/-- The AWGN measure is invariant under negation `n ↦ -n`. -/
theorem awgnRealMeasure_map_neg (K : ℕ) (N0 : ℝ) :
    (awgnRealMeasure K N0).map Neg.neg = awgnRealMeasure K N0 := by
  rw [awgnRealMeasure_def]
  have hneg : (Neg.neg : (Fin K × Bool → ℝ) → (Fin K × Bool → ℝ)) = fun x i ↦ -x i := rfl
  rw [hneg, Measure.pi_map_pi (μ := fun _ : Fin K × Bool ↦
    ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal) (fun _ ↦ measurable_neg.aemeasurable)]
  simp [ProbabilityTheory.gaussianReal_map_neg]

/-- Mean squared norm of the `2K`-dimensional AWGN vector equals `K * N0` when `0 ≤ N0`. -/
theorem integral_sum_sq_awgnRealMeasure (K : ℕ) {N0 : ℝ} (hN0 : 0 ≤ N0) :
    ∫ n : Fin K × Bool → ℝ, (∑ p : Fin K × Bool, n p ^ 2) ∂awgnRealMeasure K N0 =
      (K : ℝ) * N0 := by
  rw [awgnRealMeasure_def, MeasureTheory.integral_finsetSum]
  · have hcoord : ∀ p : Fin K × Bool,
        ∫ n : Fin K × Bool → ℝ, n p ^ 2
          ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal) =
        N0 / 2 := by
      intro p
      have hev := MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin K × Bool ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal)
        (i := p) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      rw [hev]
      have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := (N0 / 2).toNNReal)
      have hmean : ∫ x : ℝ, x ∂ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal = 0 :=
        ProbabilityTheory.integral_id_gaussianReal
      have hid : MemLp id 2 (ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal) :=
        ProbabilityTheory.memLp_id_gaussianReal 2
      rw [ProbabilityTheory.variance_eq_sub hid] at hvar
      simp only [Pi.pow_apply, id_eq, hmean, sq, mul_zero, sub_zero] at hvar
      simpa [sq, Real.coe_toNNReal _ (by linarith : 0 ≤ N0 / 2)] using hvar
    simp_rw [hcoord]
    simp [Fintype.card_prod, Fintype.card_bool]
    ring
  · intro p _
    refine MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin K × Bool ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal)
      (i := p) (f := fun x : ℝ ↦ x ^ 2) ?_
    have hid : MemLp id 2 (ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal) :=
      ProbabilityTheory.memLp_id_gaussianReal 2
    simpa [sq] using (memLp_two_iff_integrable_sq hid.aestronglyMeasurable).mp hid

/-- Planar rotation by angle `θ` representing phase equalization `e^{iθ} (x + i y)` on `ℝ × ℝ`. -/
def phaseRotate (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.cos θ - z.2 * Real.sin θ, z.1 * Real.sin θ + z.2 * Real.cos θ)

/-- Definitional unfolding of `phaseRotate`. -/
theorem phaseRotate_def (θ : ℝ) (z : ℝ × ℝ) :
    phaseRotate θ z =
      (z.1 * Real.cos θ - z.2 * Real.sin θ, z.1 * Real.sin θ + z.2 * Real.cos θ) := by rfl

/-- Coordinatewise evaluation of `phaseRotate`. -/
@[simp]
theorem phaseRotate_apply (θ : ℝ) (x y : ℝ) :
    phaseRotate θ (x, y) =
      (x * Real.cos θ - y * Real.sin θ, x * Real.sin θ + y * Real.cos θ) := by rfl

/-- `phaseRotate θ` agrees with complex multiplication by `exp (θ * I)`. -/
theorem phaseRotate_eq_mul_exp (θ : ℝ) (z : ℂ) :
    phaseRotate θ (z.re, z.im) =
      ((Complex.exp ((θ : ℂ) * Complex.I) * z).re,
       (Complex.exp ((θ : ℂ) * Complex.I) * z).im) := by
  rw [phaseRotate_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ext <;> ring

private def phaseRotateCLM (θ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseRotate θ
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp [phaseRotate_apply] <;> ring
      map_smul' := fun _ ⟨_, _⟩ ↦ by ext <;> simp [phaseRotate_apply] <;> ring }

private theorem charFunDual_gaussianReal_zero (v : ℝ≥0) (L : StrongDual ℝ ℝ) :
    MeasureTheory.charFunDual (ProbabilityTheory.gaussianReal 0 v) L =
      Complex.exp (-((v : ℝ) : ℂ) * ((L 1 : ℝ) : ℂ) ^ 2 / 2) := by
  rw [MeasureTheory.charFunDual_eq_charFun_map_one]
  have hfun : (L : ℝ → ℝ) = (L 1 * ·) := by
    ext x; simpa [smul_eq_mul, mul_comm] using L.map_smul x (1 : ℝ)
  rw [hfun, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero,
    ProbabilityTheory.charFun_gaussianReal]
  push_cast
  ring_nf

private theorem exp_rot_charFun_eq (v : ℝ≥0) (a b θ : ℝ) :
    Complex.exp (-((v : ℝ) : ℂ) * ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) ^ 2 / 2) *
      Complex.exp (-((v : ℝ) : ℂ) * ((-a * Real.sin θ + b * Real.cos θ : ℝ) : ℂ) ^ 2 / 2) =
    Complex.exp (-((v : ℝ) : ℂ) * (a : ℂ) ^ 2 / 2) *
      Complex.exp (-((v : ℝ) : ℂ) * (b : ℂ) ^ 2 / 2) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hsum : (a * Real.cos θ + b * Real.sin θ) ^ 2 + (-a * Real.sin θ + b * Real.cos θ) ^ 2 =
      a ^ 2 + b ^ 2 := by
    calc _ = (a ^ 2 + b ^ 2) * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsumC : ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) ^ 2 +
      ((-a * Real.sin θ + b * Real.cos θ : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    exact_mod_cast hsum
  linear_combination -(((v : ℝ) : ℂ) / 2) * hsumC

/-- Circular symmetry of bivariate isotropic Gaussian noise: any planar rotation `phaseRotate θ`
preserves `(gaussianReal 0 v).prod (gaussianReal 0 v)`. -/
theorem prod_gaussianReal_map_phaseRotate (v : ℝ≥0) (θ : ℝ) :
    ((ProbabilityTheory.gaussianReal 0 v).prod
      (ProbabilityTheory.gaussianReal 0 v)).map (phaseRotate θ) =
    (ProbabilityTheory.gaussianReal 0 v).prod (ProbabilityTheory.gaussianReal 0 v) := by
  have hfun : (phaseRotate θ : ℝ × ℝ → ℝ × ℝ) = phaseRotateCLM θ := rfl
  rw [hfun]
  have : IsProbabilityMeasure (((ProbabilityTheory.gaussianReal 0 v).prod
      (ProbabilityTheory.gaussianReal 0 v)).map (phaseRotateCLM θ)) :=
    ⟨by rw [Measure.map_apply (phaseRotateCLM θ).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [MeasureTheory.charFunDual_map, MeasureTheory.charFunDual_prod,
    MeasureTheory.charFunDual_prod, charFunDual_gaussianReal_zero,
    charFunDual_gaussianReal_zero, charFunDual_gaussianReal_zero, charFunDual_gaussianReal_zero]
  have h1 : ((L ∘SL phaseRotateCLM θ) ∘SL ContinuousLinearMap.inl ℝ ℝ ℝ) 1 =
      L (1, 0) * Real.cos θ + L (0, 1) * Real.sin θ := by
    have hval : ((L ∘SL phaseRotateCLM θ) ∘SL ContinuousLinearMap.inl ℝ ℝ ℝ) 1 =
        L (Real.cos θ • (1, 0) + Real.sin θ • (0, 1)) := by
      simp [phaseRotateCLM, phaseRotate_apply]
    rw [hval, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have h2 : ((L ∘SL phaseRotateCLM θ) ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      -L (1, 0) * Real.sin θ + L (0, 1) * Real.cos θ := by
    have hval : ((L ∘SL phaseRotateCLM θ) ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
        L ((-Real.sin θ) • (1, 0) + Real.cos θ • (0, 1)) := by
      simp [phaseRotateCLM, phaseRotate_apply]
    rw [hval, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [h1, h2]
  exact exp_rot_charFun_eq v (L (1, 0)) (L (0, 1)) θ

/-- Per-resource phase equalizer applying planar rotation `phaseRotate (θ k)` to the I/Q pair of
each resource `k : Fin K`. -/
def phaseEqualizeVec {K : ℕ} (θ : Fin K → ℝ) (n : Fin K × Bool → ℝ) : Fin K × Bool → ℝ :=
  fun p ↦
    if p.2 then n (p.1, false) * Real.sin (θ p.1) + n (p.1, true) * Real.cos (θ p.1)
    else n (p.1, false) * Real.cos (θ p.1) - n (p.1, true) * Real.sin (θ p.1)

/-- Definitional unfolding of `phaseEqualizeVec`. -/
theorem phaseEqualizeVec_def {K : ℕ} (θ : Fin K → ℝ) (n : Fin K × Bool → ℝ) :
    phaseEqualizeVec θ n = fun p ↦
      if p.2 then n (p.1, false) * Real.sin (θ p.1) + n (p.1, true) * Real.cos (θ p.1)
      else n (p.1, false) * Real.cos (θ p.1) - n (p.1, true) * Real.sin (θ p.1) := by rfl

/-- Coordinatewise evaluation of `phaseEqualizeVec`. -/
@[simp]
theorem phaseEqualizeVec_apply {K : ℕ} (θ : Fin K → ℝ) (n : Fin K × Bool → ℝ)
    (p : Fin K × Bool) :
    phaseEqualizeVec θ n p =
      if p.2 then n (p.1, false) * Real.sin (θ p.1) + n (p.1, true) * Real.cos (θ p.1)
      else n (p.1, false) * Real.cos (θ p.1) - n (p.1, true) * Real.sin (θ p.1) := by rfl

private def phaseEqualizeCLM {K : ℕ} (θ : Fin K → ℝ) :
    (Fin K × Bool → ℝ) →L[ℝ] (Fin K × Bool → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseEqualizeVec θ
      map_add' := fun _ _ ↦ by ext ⟨_, l⟩; cases l <;> simp [phaseEqualizeVec_apply] <;> ring
      map_smul' := fun _ _ ↦ by ext ⟨_, l⟩; cases l <;> simp [phaseEqualizeVec_apply] <;> ring }

/-- The `2K`-dimensional AWGN measure is invariant under per-resource phase equalization
`n ↦ phaseEqualizeVec θ n`. -/
theorem awgnRealMeasure_map_phaseEqualizeVec (K : ℕ) (N0 : ℝ) (θ : Fin K → ℝ) :
    (awgnRealMeasure K N0).map (phaseEqualizeVec θ) = awgnRealMeasure K N0 := by
  have hfun : (phaseEqualizeVec θ : (Fin K × Bool → ℝ) → (Fin K × Bool → ℝ)) =
      phaseEqualizeCLM θ := rfl
  rw [hfun]
  have : IsProbabilityMeasure ((awgnRealMeasure K N0).map (phaseEqualizeCLM θ)) :=
    ⟨by rw [Measure.map_apply (phaseEqualizeCLM θ).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [MeasureTheory.charFunDual_map, awgnRealMeasure_def, MeasureTheory.charFunDual_pi,
    MeasureTheory.charFunDual_pi, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fintype.prod_bool, Fintype.prod_bool, charFunDual_gaussianReal_zero,
    charFunDual_gaussianReal_zero, charFunDual_gaussianReal_zero, charFunDual_gaussianReal_zero]
  set a : ℝ := L (Pi.single (k, false) 1)
  set b : ℝ := L (Pi.single (k, true) 1)
  have hfalse : ((L ∘SL phaseEqualizeCLM θ) ∘SL
      ContinuousLinearMap.single ℝ (fun _ : Fin K × Bool ↦ ℝ) (k, false)) 1 =
      a * Real.cos (θ k) + b * Real.sin (θ k) := by
    have hvec : phaseEqualizeCLM θ (Pi.single (k, false) 1) =
        Real.cos (θ k) • Pi.single (k, false) 1 + Real.sin (θ k) • Pi.single (k, true) 1 := by
      ext ⟨k', l'⟩
      by_cases hk : k' = k
      · subst hk; cases l' <;> simp [phaseEqualizeCLM, phaseEqualizeVec_apply]
      · cases l' <;> simp [phaseEqualizeCLM, phaseEqualizeVec_apply, hk]
    change L (phaseEqualizeCLM θ (Pi.single (k, false) 1)) = _
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have htrue : ((L ∘SL phaseEqualizeCLM θ) ∘SL
      ContinuousLinearMap.single ℝ (fun _ : Fin K × Bool ↦ ℝ) (k, true)) 1 =
      -a * Real.sin (θ k) + b * Real.cos (θ k) := by
    have hvec : phaseEqualizeCLM θ (Pi.single (k, true) 1) =
        (-Real.sin (θ k)) • Pi.single (k, false) 1 + Real.cos (θ k) • Pi.single (k, true) 1 := by
      ext ⟨k', l'⟩
      by_cases hk : k' = k
      · subst hk; cases l' <;> simp [phaseEqualizeCLM, phaseEqualizeVec_apply]
      · cases l' <;> simp [phaseEqualizeCLM, phaseEqualizeVec_apply, hk]
    change L (phaseEqualizeCLM θ (Pi.single (k, true) 1)) = _
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hfalse, htrue, mul_comm]
  exact (exp_rot_charFun_eq (N0 / 2).toNNReal a b (θ k)).trans (mul_comm _ _)

/-- Conditional output law `y | (w, s)` with coordinatewise mean `√(s p) * w p` and variance
`N0 / 2`. -/
def ssdConditionalMeasure {K : ℕ} (N0 : ℝ) (s : Fin K × Bool → ℝ) (w : Fin K × Bool → ℝ) :
    Measure (Fin K × Bool → ℝ) :=
  Measure.pi fun p ↦ ProbabilityTheory.gaussianReal (Real.sqrt (s p) * w p) (N0 / 2).toNNReal

/-- Definitional unfolding of `ssdConditionalMeasure`. -/
theorem ssdConditionalMeasure_def {K : ℕ} (N0 : ℝ) (s w : Fin K × Bool → ℝ) :
    ssdConditionalMeasure N0 s w =
      Measure.pi fun p ↦
        ProbabilityTheory.gaussianReal (Real.sqrt (s p) * w p) (N0 / 2).toNNReal := by rfl

/-- `ssdConditionalMeasure N0 s w` is a probability measure. -/
instance isProbabilityMeasure_ssdConditionalMeasure {K : ℕ} (N0 : ℝ)
    (s w : Fin K × Bool → ℝ) :
    IsProbabilityMeasure (ssdConditionalMeasure N0 s w) := by
  rw [ssdConditionalMeasure_def]
  infer_instance

/-- The conditional output measure equals the pushforward of AWGN by signal addition
`n ↦ (fun p ↦ √(s p) * w p + n p)`. -/
theorem ssdConditionalMeasure_eq_map_add {K : ℕ} (N0 : ℝ) (s w : Fin K × Bool → ℝ) :
    ssdConditionalMeasure N0 s w =
      (awgnRealMeasure K N0).map (fun n p ↦ Real.sqrt (s p) * w p + n p) := by
  rw [ssdConditionalMeasure_def, awgnRealMeasure_def]
  rw [Measure.pi_map_pi (μ := fun _ : Fin K × Bool ↦
      ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal)
    (fun p ↦ (measurable_const_add (Real.sqrt (s p) * w p)).aemeasurable)]
  congr 1
  ext1 p
  rw [ProbabilityTheory.gaussianReal_map_const_add, zero_add]

/-- Conditional SSD-SCMA channel Markov kernel `m ↦ y | (m, s)` given channel gains `s`. -/
def ssdChannelKernel {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) :
    ProbabilityTheory.Kernel (Fin J → Fin M) (Fin K × Bool → ℝ) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun m ↦ ssdConditionalMeasure N0 s (S.iqVec m)

/-- Definitional unfolding of `ssdChannelKernel`. -/
theorem ssdChannelKernel_def {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) :
    ssdChannelKernel S N0 s =
      ProbabilityTheory.Kernel.ofFunOfCountable fun m ↦
        ssdConditionalMeasure N0 s (S.iqVec m) := by rfl

/-- Evaluation of `ssdChannelKernel` at a multiuser message `m`. -/
@[simp]
theorem ssdChannelKernel_apply {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) (m : Fin J → Fin M) :
    ssdChannelKernel S N0 s m = ssdConditionalMeasure N0 s (S.iqVec m) := by rfl

/-- `ssdChannelKernel` is a Markov kernel. -/
instance isMarkovKernel_ssdChannelKernel {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) :
    ProbabilityTheory.IsMarkovKernel (ssdChannelKernel S N0 s) :=
  ⟨fun m ↦ by rw [ssdChannelKernel_apply]; infer_instance⟩

/-- Conditional output law `y | (w, s)` for conventional SCMA (C-SCMA), where the in-phase and
quadrature components on resource `k` share the single Rayleigh fading amplitude `√(s k)`. -/
def cscmaConditionalMeasure {K : ℕ} (N0 : ℝ) (s : Fin K → ℝ) (w : Fin K × Bool → ℝ) :
    Measure (Fin K × Bool → ℝ) :=
  Measure.pi fun p ↦ ProbabilityTheory.gaussianReal (Real.sqrt (s p.1) * w p) (N0 / 2).toNNReal

/-- Definitional unfolding of `cscmaConditionalMeasure`. -/
theorem cscmaConditionalMeasure_def {K : ℕ} (N0 : ℝ) (s : Fin K → ℝ) (w : Fin K × Bool → ℝ) :
    cscmaConditionalMeasure N0 s w =
      Measure.pi fun p ↦
        ProbabilityTheory.gaussianReal (Real.sqrt (s p.1) * w p) (N0 / 2).toNNReal := by rfl

/-- C-SCMA conditional output measure equals SSD-SCMA with shared per-resource gains `p ↦ s p.1`. -/
theorem cscmaConditionalMeasure_eq_ssdConditionalMeasure {K : ℕ} (N0 : ℝ)
    (s : Fin K → ℝ) (w : Fin K × Bool → ℝ) :
    cscmaConditionalMeasure N0 s w = ssdConditionalMeasure N0 (fun p ↦ s p.1) w := by rfl

/-- `cscmaConditionalMeasure N0 s w` is a probability measure. -/
instance isProbabilityMeasure_cscmaConditionalMeasure {K : ℕ} (N0 : ℝ)
    (s : Fin K → ℝ) (w : Fin K × Bool → ℝ) :
    IsProbabilityMeasure (cscmaConditionalMeasure N0 s w) := by
  rw [cscmaConditionalMeasure_eq_ssdConditionalMeasure]
  infer_instance

/-- The C-SCMA conditional output measure equals the pushforward of AWGN by signal addition
`n ↦ (fun p ↦ √(s p.1) * w p + n p)`. -/
theorem cscmaConditionalMeasure_eq_map_add {K : ℕ} (N0 : ℝ) (s : Fin K → ℝ)
    (w : Fin K × Bool → ℝ) :
    cscmaConditionalMeasure N0 s w =
      (awgnRealMeasure K N0).map (fun n p ↦ Real.sqrt (s p.1) * w p + n p) :=
  ssdConditionalMeasure_eq_map_add N0 (fun p ↦ s p.1) w

/-- Conditional conventional SCMA (C-SCMA) channel Markov kernel `m ↦ y | (m, s)` given per-resource
squared fading gains `s : Fin K → ℝ`. -/
def cscmaChannelKernel {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K → ℝ) :
    ProbabilityTheory.Kernel (Fin J → Fin M) (Fin K × Bool → ℝ) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun m ↦ cscmaConditionalMeasure N0 s (S.iqVec m)

/-- Definitional unfolding of `cscmaChannelKernel`. -/
theorem cscmaChannelKernel_def {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K → ℝ) :
    cscmaChannelKernel S N0 s =
      ProbabilityTheory.Kernel.ofFunOfCountable fun m ↦
        cscmaConditionalMeasure N0 s (S.iqVec m) := by rfl

/-- Evaluation of `cscmaChannelKernel` at a multiuser message `m`. -/
@[simp]
theorem cscmaChannelKernel_apply {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K → ℝ) (m : Fin J → Fin M) :
    cscmaChannelKernel S N0 s m = cscmaConditionalMeasure N0 s (S.iqVec m) := by rfl

/-- C-SCMA channel kernel equals SSD-SCMA channel kernel with shared per-resource gains. -/
theorem cscmaChannelKernel_eq_ssdChannelKernel {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K → ℝ) :
    cscmaChannelKernel S N0 s = ssdChannelKernel S N0 (fun p ↦ s p.1) := by
  ext m s'
  rfl

/-- `cscmaChannelKernel` is a Markov kernel. -/
instance isMarkovKernel_cscmaChannelKernel {K J N M : ℕ} (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K → ℝ) :
    ProbabilityTheory.IsMarkovKernel (cscmaChannelKernel S N0 s) :=
  ⟨fun m ↦ by rw [cscmaChannelKernel_apply]; infer_instance⟩

/-- Uniform prior measure over the `M^J` multiuser message vectors `Fin J → Fin M`. -/
def uniformMsgMeasure (J M : ℕ) : Measure (Fin J → Fin M) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `uniformMsgMeasure`. -/
theorem uniformMsgMeasure_def (J M : ℕ) :
    uniformMsgMeasure J M = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- `uniformMsgMeasure J M` is a probability measure whenever `M ≠ 0`. -/
instance isProbabilityMeasure_uniformMsgMeasure (J M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformMsgMeasure J M) := by
  rw [uniformMsgMeasure_def]
  infer_instance

/-- Every multiuser message `m` has equal prior probability `(M ^ J)⁻¹`. -/
theorem uniformMsgMeasure_singleton (J M : ℕ) (m : Fin J → Fin M) :
    uniformMsgMeasure J M {m} = ((M ^ J : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformMsgMeasure_def]
  simpa [Fintype.card_fun, Fintype.card_fin] using
    Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin J → Fin M)) m

/-- Expectation under `uniformMsgMeasure J M` is the average over `Fin J → Fin M`. -/
theorem integral_uniformMsgMeasure {J M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin J → Fin M) → E) :
    ∫ m, f m ∂uniformMsgMeasure J M = ((M ^ J : ℕ) : ℝ)⁻¹ • ∑ m : Fin J → Fin M, f m := by
  rw [uniformMsgMeasure_def, TauCeti.Probability.integral_uniformOn_univ]
  simp [Fintype.card_fin]

/-! ### 4. Message Passing Algorithm (MPA) Detection Equations -/

section MPA

variable {K J N M : ℕ}

/-- Two-dimensional Gaussian conditional likelihood at resource node `k` under noise variance
`N0 / 2` per real I/Q coordinate. -/
def ScmaCodebookSystem.mpaLikelihood (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) : ℝ :=
  ∏ l : Bool, ProbabilityTheory.gaussianPDFReal
    (Real.sqrt (s (k, l)) * S.iqVec m (k, l)) (N0 / 2).toNNReal (y (k, l))

/-- Definitional unfolding of `ScmaCodebookSystem.mpaLikelihood`. -/
theorem ScmaCodebookSystem.mpaLikelihood_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) :
    S.mpaLikelihood N0 s y k m = ∏ l : Bool, ProbabilityTheory.gaussianPDFReal
      (Real.sqrt (s (k, l)) * S.iqVec m (k, l)) (N0 / 2).toNNReal (y (k, l)) := by rfl

/-- `mpaLikelihood` is nonnegative. -/
theorem ScmaCodebookSystem.mpaLikelihood_nonneg (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) :
    0 ≤ S.mpaLikelihood N0 s y k m := by
  rw [mpaLikelihood_def]
  exact Finset.prod_nonneg fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

/-- `mpaLikelihood` is strictly positive whenever `0 < N0`. -/
theorem ScmaCodebookSystem.mpaLikelihood_pos (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) (s y : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) :
    0 < S.mpaLikelihood N0 s y k m := by
  rw [mpaLikelihood_def]
  have hv : (N0 / 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith
  exact Finset.prod_pos fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv

/-- `mpaLikelihood` at resource `k` depends only on the messages of colliding users `ϕ_k`. -/
theorem ScmaCodebookSystem.mpaLikelihood_congr_resourceUsers (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ) (k : Fin K) {m₁ m₂ : Fin J → Fin M}
    (hm : ∀ j ∈ S.graph.resourceUsers k, m₁ j = m₂ j) :
    S.mpaLikelihood N0 s y k m₁ = S.mpaLikelihood N0 s y k m₂ := by
  rw [mpaLikelihood_def, mpaLikelihood_def]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  cases l
  · rw [iqVec_false, iqVec_false, Finset.sum_congr rfl fun j hj ↦ by rw [hm j hj]]
  · rw [iqVec_true, iqVec_true, Finset.sum_congr rfl fun j hj ↦ by rw [hm j hj]]

/-- Exponential closed form of `mpaLikelihood` for `0 < N0`. -/
theorem ScmaCodebookSystem.mpaLikelihood_eq_exp (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) (s y : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) :
    S.mpaLikelihood N0 s y k m =
      (π * N0)⁻¹ *
        Real.exp (- (∑ l : Bool, (y (k, l) - Real.sqrt (s (k, l)) * S.iqVec m (k, l)) ^ 2) /
          N0) := by
  have hv : ((N0 / 2).toNNReal : ℝ) = N0 / 2 := Real.coe_toNNReal (N0 / 2) (by linarith)
  have hpi : 0 < π * N0 := mul_pos Real.pi_pos hN0
  have hsqrt : Real.sqrt (2 * π * (N0 / 2)) = Real.sqrt (π * N0) := by congr 1; ring
  rw [mpaLikelihood_def, Fintype.prod_bool]
  simp only [ProbabilityTheory.gaussianPDFReal_def, hv, hsqrt]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hpi.le, ← Real.exp_add, Fintype.sum_bool]
  congr 2
  field_simp [hN0.ne']
  ring

/-- Product factorization of the resource-node MPA likelihoods into the full `2K`-dimensional
Gaussian joint density. -/
theorem ScmaCodebookSystem.prod_mpaLikelihood_eq (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ) (m : Fin J → Fin M) :
    (∏ k : Fin K, S.mpaLikelihood N0 s y k m) =
      ∏ p : Fin K × Bool, ProbabilityTheory.gaussianPDFReal
        (Real.sqrt (s p) * S.iqVec m p) (N0 / 2).toNNReal (y p) := by
  simp_rw [mpaLikelihood_def]
  rw [Fintype.prod_prod_type]

/-- Joint exponential form of the product of resource-node likelihoods for `0 < N0`. -/
theorem ScmaCodebookSystem.prod_mpaLikelihood_eq_exp (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) (s y : Fin K × Bool → ℝ) (m : Fin J → Fin M) :
    (∏ k : Fin K, S.mpaLikelihood N0 s y k m) =
      ((π * N0) ^ K)⁻¹ *
        Real.exp (- (∑ p : Fin K × Bool, (y p - Real.sqrt (s p) * S.iqVec m p) ^ 2) / N0) := by
  simp_rw [S.mpaLikelihood_eq_exp hN0]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, ← Real.exp_sum, Fintype.sum_prod_type]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Resource-to-user MPA belief update `I_{r_k → u_j}^{(t)}(m_j)`. -/
def ScmaCodebookSystem.mpaResourceToUser (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ)
    (msgUR : Fin J → Fin K → Fin M → ℝ) (k : Fin K) (j : Fin J) (mj : Fin M) : ℝ :=
  ∑ assign : ((S.graph.resourceUsers k).erase j) → Fin M,
    S.mpaLikelihood N0 s y k
      (fun i ↦ if i = j then mj else
        if hi : i ∈ (S.graph.resourceUsers k).erase j then assign ⟨i, hi⟩ else mj) *
      ∏ i : ((S.graph.resourceUsers k).erase j), msgUR i.1 k (assign i)

/-- Definitional unfolding of `ScmaCodebookSystem.mpaResourceToUser`. -/
theorem ScmaCodebookSystem.mpaResourceToUser_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ)
    (msgUR : Fin J → Fin K → Fin M → ℝ) (k : Fin K) (j : Fin J) (mj : Fin M) :
    S.mpaResourceToUser N0 s y msgUR k j mj =
      ∑ assign : ((S.graph.resourceUsers k).erase j) → Fin M,
        S.mpaLikelihood N0 s y k
          (fun i ↦ if i = j then mj else
            if hi : i ∈ (S.graph.resourceUsers k).erase j then assign ⟨i, hi⟩ else mj) *
          ∏ i : ((S.graph.resourceUsers k).erase j), msgUR i.1 k (assign i) := by rfl

/-- `mpaResourceToUser` preserves nonnegativity of incoming user-to-resource messages. -/
theorem ScmaCodebookSystem.mpaResourceToUser_nonneg (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ)
    {msgUR : Fin J → Fin K → Fin M → ℝ} (k : Fin K) (j : Fin J) (mj : Fin M)
    (hmsg : ∀ i ∈ (S.graph.resourceUsers k).erase j, ∀ m, 0 ≤ msgUR i k m) :
    0 ≤ S.mpaResourceToUser N0 s y msgUR k j mj := by
  rw [mpaResourceToUser_def]
  refine Finset.sum_nonneg fun assign _ ↦ mul_nonneg (S.mpaLikelihood_nonneg N0 s y k _) ?_
  exact Finset.prod_nonneg fun i _ ↦ hmsg i.1 i.2 (assign i)

/-- `mpaResourceToUser` preserves strict positivity whenever `0 < N0` and `M ≠ 0`. -/
theorem ScmaCodebookSystem.mpaResourceToUser_pos (S : ScmaCodebookSystem K J N M) [NeZero M]
    {N0 : ℝ} (hN0 : 0 < N0) (s y : Fin K × Bool → ℝ)
    {msgUR : Fin J → Fin K → Fin M → ℝ} (k : Fin K) (j : Fin J) (mj : Fin M)
    (hmsg : ∀ i ∈ (S.graph.resourceUsers k).erase j, ∀ m, 0 < msgUR i k m) :
    0 < S.mpaResourceToUser N0 s y msgUR k j mj := by
  rw [mpaResourceToUser_def]
  have hne : Nonempty (((S.graph.resourceUsers k).erase j) → Fin M) :=
    ⟨fun _ ↦ ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  refine Finset.sum_pos (fun assign _ ↦
    mul_pos (S.mpaLikelihood_pos hN0 s y k _)
      (Finset.prod_pos fun i _ ↦ hmsg i.1 i.2 (assign i))) Finset.univ_nonempty

/-- Unnormalized user-to-resource MPA product `∏_{ℓ ∈ φ_j \ {k}} I_{r_ℓ → u_j}(m_j)`. -/
def ScmaCodebookSystem.mpaUserToResourceRaw (S : ScmaCodebookSystem K J N M)
    (msgRU : Fin K → Fin J → Fin M → ℝ) (j : Fin J) (k : Fin K) (mj : Fin M) : ℝ :=
  ∏ ℓ ∈ (S.graph.userResources j).erase k, msgRU ℓ j mj

/-- Definitional unfolding of `ScmaCodebookSystem.mpaUserToResourceRaw`. -/
theorem ScmaCodebookSystem.mpaUserToResourceRaw_def (S : ScmaCodebookSystem K J N M)
    (msgRU : Fin K → Fin J → Fin M → ℝ) (j : Fin J) (k : Fin K) (mj : Fin M) :
    S.mpaUserToResourceRaw msgRU j k mj =
      ∏ ℓ ∈ (S.graph.userResources j).erase k, msgRU ℓ j mj := by rfl

/-- `mpaUserToResourceRaw` preserves nonnegativity. -/
theorem ScmaCodebookSystem.mpaUserToResourceRaw_nonneg (S : ScmaCodebookSystem K J N M)
    {msgRU : Fin K → Fin J → Fin M → ℝ} (j : Fin J) (k : Fin K) (mj : Fin M)
    (hmsg : ∀ ℓ ∈ (S.graph.userResources j).erase k, ∀ m, 0 ≤ msgRU ℓ j m) :
    0 ≤ S.mpaUserToResourceRaw msgRU j k mj := by
  rw [mpaUserToResourceRaw_def]
  exact Finset.prod_nonneg fun ℓ hℓ ↦ hmsg ℓ hℓ mj

/-- `mpaUserToResourceRaw` preserves strict positivity. -/
theorem ScmaCodebookSystem.mpaUserToResourceRaw_pos (S : ScmaCodebookSystem K J N M)
    {msgRU : Fin K → Fin J → Fin M → ℝ} (j : Fin J) (k : Fin K) (mj : Fin M)
    (hmsg : ∀ ℓ ∈ (S.graph.userResources j).erase k, ∀ m, 0 < msgRU ℓ j m) :
    0 < S.mpaUserToResourceRaw msgRU j k mj := by
  rw [mpaUserToResourceRaw_def]
  exact Finset.prod_pos fun ℓ hℓ ↦ hmsg ℓ hℓ mj

/-- Normalized user-to-resource MPA belief update `I_{u_j → r_k}^{(t)}(m_j)`. -/
def ScmaCodebookSystem.mpaUserToResource (S : ScmaCodebookSystem K J N M)
    (msgRU : Fin K → Fin J → Fin M → ℝ) (j : Fin J) (k : Fin K) (mj : Fin M) : ℝ :=
  S.mpaUserToResourceRaw msgRU j k mj /
    ∑ m : Fin M, S.mpaUserToResourceRaw msgRU j k m

/-- Definitional unfolding of `ScmaCodebookSystem.mpaUserToResource`. -/
theorem ScmaCodebookSystem.mpaUserToResource_def (S : ScmaCodebookSystem K J N M)
    (msgRU : Fin K → Fin J → Fin M → ℝ) (j : Fin J) (k : Fin K) (mj : Fin M) :
    S.mpaUserToResource msgRU j k mj =
      S.mpaUserToResourceRaw msgRU j k mj /
        ∑ m : Fin M, S.mpaUserToResourceRaw msgRU j k m := by rfl

/-- `mpaUserToResource` preserves nonnegativity of incoming resource-to-user messages. -/
theorem ScmaCodebookSystem.mpaUserToResource_nonneg (S : ScmaCodebookSystem K J N M)
    {msgRU : Fin K → Fin J → Fin M → ℝ} (j : Fin J) (k : Fin K) (mj : Fin M)
    (hmsg : ∀ ℓ ∈ (S.graph.userResources j).erase k, ∀ m, 0 ≤ msgRU ℓ j m) :
    0 ≤ S.mpaUserToResource msgRU j k mj := by
  rw [mpaUserToResource_def]
  refine div_nonneg (S.mpaUserToResourceRaw_nonneg j k mj hmsg) ?_
  exact Finset.sum_nonneg fun m _ ↦ S.mpaUserToResourceRaw_nonneg j k m hmsg

/-- `mpaUserToResource` is strictly positive whenever `M ≠ 0` and all incoming beliefs are
positive. -/
theorem ScmaCodebookSystem.mpaUserToResource_pos (S : ScmaCodebookSystem K J N M) [NeZero M]
    {msgRU : Fin K → Fin J → Fin M → ℝ} (j : Fin J) (k : Fin K) (mj : Fin M)
    (hmsg : ∀ ℓ ∈ (S.graph.userResources j).erase k, ∀ m, 0 < msgRU ℓ j m) :
    0 < S.mpaUserToResource msgRU j k mj := by
  rw [mpaUserToResource_def]
  refine div_pos (S.mpaUserToResourceRaw_pos j k mj hmsg) ?_
  exact Finset.sum_pos (fun m _ ↦ S.mpaUserToResourceRaw_pos j k m hmsg) Finset.univ_nonempty

/-- Outgoing beliefs from `u_j` to `r_k` sum to `1` over all `M` codewords. -/
theorem ScmaCodebookSystem.sum_mpaUserToResource_eq_one (S : ScmaCodebookSystem K J N M)
    [NeZero M] {msgRU : Fin K → Fin J → Fin M → ℝ} (j : Fin J) (k : Fin K)
    (hmsg : ∀ ℓ ∈ (S.graph.userResources j).erase k, ∀ m, 0 < msgRU ℓ j m) :
    ∑ mj : Fin M, S.mpaUserToResource msgRU j k mj = 1 := by
  simp_rw [mpaUserToResource_def, ← Finset.sum_div]
  have hden : ∑ m : Fin M, S.mpaUserToResourceRaw msgRU j k m ≠ 0 :=
    (Finset.sum_pos (fun m _ ↦ S.mpaUserToResourceRaw_pos j k m hmsg)
      Finset.univ_nonempty).ne'
  exact div_self hden

/-- Uniform initial MPA belief `1 / M` for equiprobable codebook messages. -/
def mpaInit (J K M : ℕ) : Fin J → Fin K → Fin M → ℝ :=
  fun _ _ _ ↦ (M : ℝ)⁻¹

/-- Definitional unfolding of `mpaInit`. -/
theorem mpaInit_def (J K M : ℕ) : mpaInit J K M = fun _ _ _ ↦ (M : ℝ)⁻¹ := by rfl

/-- Evaluation of `mpaInit`. -/
@[simp]
theorem mpaInit_apply (J K M : ℕ) (j : Fin J) (k : Fin K) (m : Fin M) :
    mpaInit J K M j k m = (M : ℝ)⁻¹ := by rfl

/-- `mpaInit` is strictly positive whenever `M ≠ 0`. -/
theorem mpaInit_pos (J K M : ℕ) [NeZero M] (j : Fin J) (k : Fin K) (m : Fin M) :
    0 < mpaInit J K M j k m := by
  simp [Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))]

/-- `mpaInit` sums to `1` over `m : Fin M` whenever `M ≠ 0`. -/
theorem sum_mpaInit_eq_one (J K M : ℕ) [NeZero M] (j : Fin J) (k : Fin K) :
    ∑ m : Fin M, mpaInit J K M j k m = 1 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp [hM]

end MPA

end Papers.arxiv_2308_13330

end
