module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianzhou Luo, Dingchuan Yang, Ke Wei,
   "Improved Complexity Analysis of the Sinkhorn and Greenkhorn Algorithms for Optimal
   Transport", arXiv:2305.14939, https://arxiv.org/abs/2305.14939. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Data.Matrix.Scaling.Basic
public import TauCeti.Data.Matrix.Sinkhorn.Basic

/-!
# Core Definitions for Sinkhorn and Greenkhorn Optimal Transport Complexity

This module defines the discrete Kantorovich optimal transport problem, the Shannon entropic
regularized primal and dual objectives, the `(C, γ)`-transform and `\overline{(C, γ)}`-transform,
the scalar and vector Kullback–Leibler divergences, the matrix rounding scheme `roundMatrix`, and
the Sinkhorn and Greenkhorn iterative algorithms on canonical `TauCeti` matrix scaling and
Sinkhorn carriers.

## Main declarations

* `Papers.arxiv_2305_14939.IsProbVec`, `Papers.arxiv_2305_14939.IsPosProbVec`: probability and
  strictly positive probability vectors on a finite index type.
* `Papers.arxiv_2305_14939.IsTransportPlan`, `Papers.arxiv_2305_14939.IsKantorovichOptimal`:
  transport polytope membership and Kantorovich optimality.
* `Papers.arxiv_2305_14939.entropicDualObj`, `Papers.arxiv_2305_14939.cTransform`,
  `Papers.arxiv_2305_14939.cBarTransform`: dual entropic objective and its partial maximizers.
* `Papers.arxiv_2305_14939.roundMatrix`: Altschuler–Weed–Rigollet rounding onto the transport
  polytope.
* `Papers.arxiv_2305_14939.sinkhornUV`, `Papers.arxiv_2305_14939.sinkhornPlanAt`,
  `Papers.arxiv_2305_14939.sinkhornDualAt`: primal and dual iterates of the Sinkhorn algorithm.
* `Papers.arxiv_2305_14939.greenkhornUV`, `Papers.arxiv_2305_14939.greenkhornPlanAt`,
  `Papers.arxiv_2305_14939.greenkhornDualAt`: primal and dual iterates of the Greenkhorn
  algorithm.

## Source correspondence

* Section 1 (Eqs. (1)–(2)): `IsTransportPlan`, `IsKantorovichOptimal`,
  `discreteEntropy`, `entropicPrimalObj`, `klDivVec`.
* Section 2 (Algorithm 1, Algorithm 2, Eq. (5), Definition 2.5):
  `sinkhornUV`, `roundMatrix`, `entropicDualObj`, `cTransform`, `cBarTransform`.
* Section 3 (Algorithm 3): `scalarKL`, `greenkhornUV`.

## Formalization notes

* In Algorithm 2, line 402 writes `(Pᵀ 1_n)_j > b_j` instead of `(P'ᵀ 1_n)_j > b_j`;
  `roundMatrix` follows Appendix A (line 995) and Altschuler–Weed–Rigollet (2017, Algorithm 2)
  using `colSums P' j > b j`. See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section VectorNorms

variable {ι : Type*} [Fintype ι]

/-- A vector `a : ι → ℝ` lies in the probability simplex `Δ_ι` if it is entrywise nonnegative
and sums to `1`. -/
def IsProbVec (a : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1

/-- A vector `a : ι → ℝ` is a strictly positive probability vector if every entry is positive
and its entries sum to `1`. -/
def IsPosProbVec (a : ι → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ ∑ i, a i = 1

theorem isPosProbVec_iff (a : ι → ℝ) :
    IsPosProbVec a ↔ (∀ i, 0 < a i) ∧ ∑ i, a i = 1 :=
  Iff.rfl

theorem isProbVec_iff (a : ι → ℝ) :
    IsProbVec a ↔ (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 :=
  Iff.rfl

theorem IsPosProbVec.isProbVec {a : ι → ℝ} (ha : IsPosProbVec a) : IsProbVec a :=
  ⟨fun i ↦ (ha.1 i).le, ha.2⟩

theorem IsPosProbVec.nonempty {a : ι → ℝ} (ha : IsPosProbVec a) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := ha.2
  simp at this

theorem IsProbVec.nonempty {a : ι → ℝ} (ha : IsProbVec a) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := ha.2
  simp at this

/-- The `ℓ₁`-norm `∑ i, |x i|` of a real vector. -/
def l1NormVec (x : ι → ℝ) : ℝ :=
  ∑ i, |x i|

theorem l1NormVec_def (x : ι → ℝ) : l1NormVec x = ∑ i, |x i| :=
  (rfl)

theorem l1NormVec_nonneg (x : ι → ℝ) : 0 ≤ l1NormVec x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1NormVec_eq_sum_of_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    l1NormVec x = ∑ i, x i :=
  Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

theorem l1NormVec_eq_one_of_isProbVec {a : ι → ℝ} (ha : IsProbVec a) :
    l1NormVec a = 1 :=
  (l1NormVec_eq_sum_of_nonneg ha.1).trans ha.2

/-- The `ℓ_∞`-norm `max_i |x i|` of a real vector on a nonempty finite index set. -/
def linftyNormVec [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)

theorem linftyNormVec_def [Nonempty ι] (x : ι → ℝ) :
    linftyNormVec x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) :=
  (rfl)

theorem abs_le_linftyNormVec [Nonempty ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ linftyNormVec x :=
  Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ i)

theorem linftyNormVec_nonneg [Nonempty ι] (x : ι → ℝ) : 0 ≤ linftyNormVec x :=
  (abs_nonneg (x (Classical.arbitrary ι))).trans (abs_le_linftyNormVec x _)

theorem linftyNormVec_le_iff [Nonempty ι] {x : ι → ℝ} {M : ℝ} :
    linftyNormVec x ≤ M ↔ ∀ i, |x i| ≤ M := by
  simp [linftyNormVec_def]

/-- Largest entry of a vector on a nonempty finite index type. -/
def vecMax [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- Smallest entry of a vector on a nonempty finite index type. -/
def vecMin [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

theorem vecMax_def [Nonempty ι] (x : ι → ℝ) :
    vecMax x = Finset.univ.sup' Finset.univ_nonempty x :=
  (rfl)

theorem vecMin_def [Nonempty ι] (x : ι → ℝ) :
    vecMin x = Finset.univ.inf' Finset.univ_nonempty x :=
  (rfl)

theorem le_vecMax [Nonempty ι] (x : ι → ℝ) (i : ι) : x i ≤ vecMax x :=
  Finset.le_sup' x (Finset.mem_univ i)

theorem vecMin_le [Nonempty ι] (x : ι → ℝ) (i : ι) : vecMin x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

theorem vecMax_le_iff [Nonempty ι] {x : ι → ℝ} {M : ℝ} :
    vecMax x ≤ M ↔ ∀ i, x i ≤ M := by
  simp [vecMax]

theorem le_vecMin_iff [Nonempty ι] {x : ι → ℝ} {m : ℝ} :
    m ≤ vecMin x ↔ ∀ i, m ≤ x i := by
  simp [vecMin]

end VectorNorms

section MatrixNormsAndMarginals

variable {ι κ : Type*}

/-- Vector of row sums `(P 1)_i = ∑ j, P i j`. -/
def rowSums [Fintype κ] (P : Matrix ι κ ℝ) (i : ι) : ℝ :=
  ∑ j, P i j

@[simp] theorem rowSums_apply [Fintype κ] (P : Matrix ι κ ℝ) (i : ι) :
    rowSums P i = ∑ j, P i j :=
  (rfl)

/-- Vector of column sums `(Pᵀ 1)_j = ∑ i, P i j`. -/
def colSums [Fintype ι] (P : Matrix ι κ ℝ) (j : κ) : ℝ :=
  ∑ i, P i j

@[simp] theorem colSums_apply [Fintype ι] (P : Matrix ι κ ℝ) (j : κ) :
    colSums P j = ∑ i, P i j :=
  (rfl)

/-- The entrywise `ℓ₁`-norm `∑ i, ∑ j, |P i j|` of a real matrix. -/
def l1NormMat [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, |P i j|

theorem l1NormMat_def [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) :
    l1NormMat P = ∑ i, ∑ j, |P i j| :=
  (rfl)

theorem l1NormMat_nonneg [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) : 0 ≤ l1NormMat P :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1NormMat_eq_sum_of_nonneg [Fintype ι] [Fintype κ] {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) :
    l1NormMat P = ∑ i, ∑ j, P i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hP i j)

/-- The entrywise `ℓ_∞`-norm `max_{i,j} |C i j|` of a real matrix on nonempty finite types. -/
def linftyNormMat [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ |C p.1 p.2|)

theorem linftyNormMat_def [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) :
    linftyNormMat C = Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ |C p.1 p.2|) :=
  (rfl)

theorem abs_le_linftyNormMat [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |C i j| ≤ linftyNormMat C :=
  Finset.le_sup' (fun p : ι × κ ↦ |C p.1 p.2|) (Finset.mem_univ (i, j))

theorem linftyNormMat_nonneg [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) :
    0 ≤ linftyNormMat C :=
  (abs_nonneg (C (Classical.arbitrary ι) (Classical.arbitrary κ))).trans
    (abs_le_linftyNormMat C _ _)

/-- Largest entry of a matrix on nonempty finite index types. -/
def matMax [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ C p.1 p.2)

/-- Smallest entry of a matrix on nonempty finite index types. -/
def matMin [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ C p.1 p.2)

theorem matMax_def [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) :
    matMax C = Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ C p.1 p.2) :=
  (rfl)

theorem matMin_def [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) :
    matMin C = Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ C p.1 p.2) :=
  (rfl)

theorem le_matMax [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (i : ι) (j : κ) :
    C i j ≤ matMax C :=
  Finset.le_sup' (fun p : ι × κ ↦ C p.1 p.2) (Finset.mem_univ (i, j))

theorem matMin_le [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (i : ι) (j : κ) :
    matMin C ≤ C i j :=
  Finset.inf'_le (fun p : ι × κ ↦ C p.1 p.2) (Finset.mem_univ (i, j))

/-- Total `ℓ₁` marginal violation `‖P 1 - a‖₁ + ‖Pᵀ 1 - b‖₁`. -/
def marginalError [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : ℝ :=
  l1NormVec (fun i ↦ rowSums P i - a i) + l1NormVec (fun j ↦ colSums P j - b j)

theorem marginalError_def [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    marginalError P a b =
      l1NormVec (fun i ↦ rowSums P i - a i) + l1NormVec (fun j ↦ colSums P j - b j) :=
  (rfl)

theorem marginalError_nonneg [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    0 ≤ marginalError P a b :=
  add_nonneg (l1NormVec_nonneg _) (l1NormVec_nonneg _)

/-- Frobenius inner product `⟨C, P⟩ = ∑ i, ∑ j, C i j * P i j`. -/
def matInner [Fintype ι] [Fintype κ] (C P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * P i j

theorem matInner_def [Fintype ι] [Fintype κ] (C P : Matrix ι κ ℝ) :
    matInner C P = ∑ i, ∑ j, C i j * P i j :=
  (rfl)

/-- Membership `P ∈ Π(a, b)` in the discrete transportation polytope. -/
def IsTransportPlan [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ)
    (P : Matrix ι κ ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b

theorem isTransportPlan_iff [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ)
    (P : Matrix ι κ ℝ) :
    IsTransportPlan a b P ↔ (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b :=
  Iff.rfl

/-- `Pstar` is an optimal solution to the Kantorovich problem `\min_{P ∈ Π(a, b)} ⟨C, P⟩`. -/
def IsKantorovichOptimal [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Pstar : Matrix ι κ ℝ) : Prop :=
  IsTransportPlan a b Pstar ∧ ∀ P, IsTransportPlan a b P → matInner C Pstar ≤ matInner C P

theorem isKantorovichOptimal_iff [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (Pstar : Matrix ι κ ℝ) :
    IsKantorovichOptimal C a b Pstar ↔
      IsTransportPlan a b Pstar ∧ ∀ P, IsTransportPlan a b P → matInner C Pstar ≤ matInner C P :=
  Iff.rfl

end MatrixNormsAndMarginals

section EntropicOT

variable {ι κ : Type*}

/-- Discrete Shannon entropy `H(P) = -∑_{i,j} P_{ij} (log P_{ij} - 1)`. -/
noncomputable def discreteEntropy [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) : ℝ :=
  -∑ i, ∑ j, P i j * (Real.log (P i j) - 1)

theorem discreteEntropy_def [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) :
    discreteEntropy P = -∑ i, ∑ j, P i j * (Real.log (P i j) - 1) :=
  (rfl)

/-- Entropic regularized Kantorovich primal objective `⟨C, P⟩ - γ H(P)`. -/
noncomputable def entropicPrimalObj [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ : ℝ)
    (P : Matrix ι κ ℝ) : ℝ :=
  matInner C P - γ * discreteEntropy P

theorem entropicPrimalObj_def [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (γ : ℝ)
    (P : Matrix ι κ ℝ) :
    entropicPrimalObj C γ P = matInner C P - γ * discreteEntropy P :=
  (rfl)

/-- Gibbs kernel `K = exp(-C / γ)`. -/
noncomputable def gibbsKernel (C : Matrix ι κ ℝ) (γ : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.exp (-C i j / γ)

@[simp] theorem gibbsKernel_apply (C : Matrix ι κ ℝ) (γ : ℝ) (i : ι) (j : κ) :
    gibbsKernel C γ i j = Real.exp (-C i j / γ) :=
  (rfl)

theorem gibbsKernel_pos (C : Matrix ι κ ℝ) (γ : ℝ) (i : ι) (j : κ) :
    0 < gibbsKernel C γ i j :=
  Real.exp_pos _

/-- Dual objective `h(f, g) = ⟨f, a⟩ + ⟨g, b⟩ - γ ∑_{i,j} exp((f_i + g_j - C_{ij}) / γ)`. -/
noncomputable def entropicDualObj [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (γ : ℝ) (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  (∑ i, f i * a i) + (∑ j, g j * b j) -
    γ * ∑ i, ∑ j, Real.exp ((f i + g j - C i j) / γ)

theorem entropicDualObj_def [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (γ : ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObj C a b γ f g =
      (∑ i, f i * a i) + (∑ j, g j * b j) -
        γ * ∑ i, ∑ j, Real.exp ((f i + g j - C i j) / γ) :=
  (rfl)

/-- `(C, γ)`-transform `f^{(C, γ)}_j = γ log b_j - γ log ∑_i exp((f_i - C_{ij}) / γ)`. -/
noncomputable def cTransform [Fintype ι] (C : Matrix ι κ ℝ) (b : κ → ℝ) (γ : ℝ)
    (f : ι → ℝ) : κ → ℝ :=
  fun j ↦ γ * Real.log (b j) - γ * Real.log (∑ i, Real.exp ((f i - C i j) / γ))

@[simp] theorem cTransform_apply [Fintype ι] (C : Matrix ι κ ℝ) (b : κ → ℝ) (γ : ℝ)
    (f : ι → ℝ) (j : κ) :
    cTransform C b γ f j =
      γ * Real.log (b j) - γ * Real.log (∑ i, Real.exp ((f i - C i j) / γ)) :=
  (rfl)

/-- `\overline{(C, γ)}`-transform
`g^{\overline{(C, γ)}}_i = γ log a_i - γ log ∑_j exp((g_j - C_{ij}) / γ)`. -/
noncomputable def cBarTransform [Fintype κ] (C : Matrix ι κ ℝ) (a : ι → ℝ) (γ : ℝ)
    (g : κ → ℝ) : ι → ℝ :=
  fun i ↦ γ * Real.log (a i) - γ * Real.log (∑ j, Real.exp ((g j - C i j) / γ))

@[simp] theorem cBarTransform_apply [Fintype κ] (C : Matrix ι κ ℝ) (a : ι → ℝ) (γ : ℝ)
    (g : κ → ℝ) (i : ι) :
    cBarTransform C a γ g i =
      γ * Real.log (a i) - γ * Real.log (∑ j, Real.exp ((g j - C i j) / γ)) :=
  (rfl)

/-- Scalar Bregman / KL divergence `ρ(x, y) = y - x + x log(x / y)` (with `ρ(0, 0) = 0`). -/
noncomputable def scalarKL (x y : ℝ) : ℝ :=
  y - x + x * Real.log (x / y)

theorem scalarKL_def (x y : ℝ) : scalarKL x y = y - x + x * Real.log (x / y) :=
  (rfl)

@[simp] theorem scalarKL_zero_left (y : ℝ) : scalarKL 0 y = y := by
  simp [scalarKL_def]

@[simp] theorem scalarKL_self (x : ℝ) : scalarKL x x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [scalarKL_def, div_self hx]

/-- Vector KL divergence `KL(a ‖ b) = ∑_i ρ(a_i, b_i)`. -/
noncomputable def klDivVec [Fintype ι] (a b : ι → ℝ) : ℝ :=
  ∑ i, scalarKL (a i) (b i)

theorem klDivVec_def [Fintype ι] (a b : ι → ℝ) : klDivVec a b = ∑ i, scalarKL (a i) (b i) :=
  (rfl)

end EntropicOT

section Rounding

variable {ι κ : Type*}

/-- Row rescaling factor `x_i = min(1, a_i / (P 1)_i)` in Algorithm 2 (`Round`). -/
noncomputable def roundRowScale [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ) (i : ι) : ℝ :=
  if rowSums P i > a i then a i / rowSums P i else 1

/-- Row-rescaled matrix `P' = diag(x) P` in Algorithm 2 (`Round`). -/
noncomputable def roundStepOne [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ roundRowScale P a i * P i j

/-- Column rescaling factor `y_j = min(1, b_j / (P'ᵀ 1)_j)` in Algorithm 2 (`Round`). -/
noncomputable def roundColScale [Fintype ι] (P' : Matrix ι κ ℝ) (b : κ → ℝ) (j : κ) : ℝ :=
  if colSums P' j > b j then b j / colSums P' j else 1

/-- Doubly-rescaled sub-marginal matrix `P'' = P' diag(y)` in Algorithm 2 (`Round`). -/
noncomputable def roundStepTwo [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) : Matrix ι κ ℝ :=
  let P' := roundStepOne P a
  Matrix.of fun i j ↦ P' i j * roundColScale P' b j

/-- Rounding algorithm `Round(P, a, b)` (Algorithm 2) projecting a nonnegative matrix `P` onto
the transportation polytope `Π(a, b)` when `∑ i, a i = ∑ j, b j`. -/
noncomputable def roundMatrix [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) : Matrix ι κ ℝ :=
  let P'' := roundStepTwo P a b
  let deltaA : ι → ℝ := fun i ↦ a i - rowSums P'' i
  let deltaB : κ → ℝ := fun j ↦ b j - colSums P'' j
  Matrix.of fun i j ↦ P'' i j + deltaA i * deltaB j / l1NormVec deltaA

theorem roundStepOne_apply [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ) (i : ι) (j : κ) :
    roundStepOne P a i j = roundRowScale P a i * P i j :=
  (rfl)

theorem roundStepTwo_apply [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (i : ι) (j : κ) :
    roundStepTwo P a b i j = roundStepOne P a i j * roundColScale (roundStepOne P a) b j :=
  (rfl)

theorem roundMatrix_apply [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (i : ι) (j : κ) :
    roundMatrix P a b i j =
      roundStepTwo P a b i j +
        (a i - rowSums (roundStepTwo P a b) i) * (b j - colSums (roundStepTwo P a b) j) /
          l1NormVec (fun i' ↦ a i' - rowSums (roundStepTwo P a b) i') :=
  (rfl)

theorem roundRowScale_def [Fintype κ] (P : Matrix ι κ ℝ) (a : ι → ℝ) (i : ι) :
    roundRowScale P a i = if rowSums P i > a i then a i / rowSums P i else 1 :=
  (rfl)

theorem roundColScale_def [Fintype ι] (P' : Matrix ι κ ℝ) (b : κ → ℝ) (j : κ) :
    roundColScale P' b j = if colSums P' j > b j then b j / colSums P' j else 1 :=
  (rfl)

end Rounding

section SinkhornAlg

variable {ι κ : Type*}

/-- Primal scaling factor sequence `(u_k, v_k)` generated by Algorithm 1 (Sinkhorn).
At even `k`, `u_{k+1} = a / (K v_k)` and `v_{k+1} = v_k`; at odd `k`, `u_{k+1} = u_k` and
`v_{k+1} = b / (K.transpose u_k)`. -/
noncomputable def sinkhornUV [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) : ℕ → (ι → ℝ) × (κ → ℝ)
  | 0 => (u₀, v₀)
  | k + 1 =>
    let uv := sinkhornUV K a b u₀ v₀ k
    if Even k then
      (K.sinkhornUpdate a uv.2, uv.2)
    else
      (uv.1, K.transpose.sinkhornUpdate b uv.1)

@[simp] theorem sinkhornUV_zero [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) :
    sinkhornUV K a b u₀ v₀ 0 = (u₀, v₀) :=
  (rfl)

theorem sinkhornUV_succ_even [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) {k : ℕ} (hk : Even k) :
    sinkhornUV K a b u₀ v₀ (k + 1) =
      (K.sinkhornUpdate a (sinkhornUV K a b u₀ v₀ k).2, (sinkhornUV K a b u₀ v₀ k).2) := by
  simp [sinkhornUV, hk]

theorem sinkhornUV_succ_odd [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) {k : ℕ} (hk : ¬Even k) :
    sinkhornUV K a b u₀ v₀ (k + 1) =
      ((sinkhornUV K a b u₀ v₀ k).1,
        K.transpose.sinkhornUpdate b (sinkhornUV K a b u₀ v₀ k).1) := by
  simp [sinkhornUV, hk]

/-- Transport plan `P_k = diag(u_k) K diag(v_k)` at iteration `k` of Sinkhorn. -/
noncomputable def sinkhornPlanAt [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  let uv := sinkhornUV K a b u₀ v₀ k
  Matrix.of fun i j ↦ uv.1 i * K i j * uv.2 j

@[simp] theorem sinkhornPlanAt_apply [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) (k : ℕ) (i : ι) (j : κ) :
    sinkhornPlanAt K a b u₀ v₀ k i j =
      (sinkhornUV K a b u₀ v₀ k).1 i * K i j * (sinkhornUV K a b u₀ v₀ k).2 j :=
  (rfl)

/-- Dual iterate pair `(f_k, g_k) = (γ log u_k, γ log v_k)` of Sinkhorn. -/
noncomputable def sinkhornDualAt [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) (γ : ℝ) (k : ℕ) : (ι → ℝ) × (κ → ℝ) :=
  let uv := sinkhornUV K a b u₀ v₀ k
  (fun i ↦ γ * Real.log (uv.1 i), fun j ↦ γ * Real.log (uv.2 j))

@[simp] theorem sinkhornDualAt_fst [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) (γ : ℝ) (k : ℕ) (i : ι) :
    (sinkhornDualAt K a b u₀ v₀ γ k).1 i =
      γ * Real.log ((sinkhornUV K a b u₀ v₀ k).1 i) :=
  (rfl)

@[simp] theorem sinkhornDualAt_snd [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) (γ : ℝ) (k : ℕ) (j : κ) :
    (sinkhornDualAt K a b u₀ v₀ γ k).2 j =
      γ * Real.log ((sinkhornUV K a b u₀ v₀ k).2 j) :=
  (rfl)

theorem sinkhornPlanAt_isDiagonalScaling [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (u₀ : ι → ℝ) (v₀ : κ → ℝ) (k : ℕ) :
    Matrix.IsDiagonalScaling (sinkhornPlanAt K a b u₀ v₀ k) K
      (sinkhornUV K a b u₀ v₀ k).1 (sinkhornUV K a b u₀ v₀ k).2 :=
  (Matrix.isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl

theorem sinkhornUV_pos [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j) (k : ℕ) :
    (∀ i, 0 < (sinkhornUV K a b u₀ v₀ k).1 i) ∧
      (∀ j, 0 < (sinkhornUV K a b u₀ v₀ k).2 j) := by
  induction k with
  | zero => exact ⟨hu₀, hv₀⟩
  | succ k ih =>
    by_cases hk : Even k
    · rw [sinkhornUV_succ_even K a b u₀ v₀ hk]
      exact ⟨fun i ↦ Matrix.sinkhornUpdate_pos hK ha ih.2 i, ih.2⟩
    · rw [sinkhornUV_succ_odd K a b u₀ v₀ hk]
      have hKt : ∀ j i, 0 < K.transpose j i := fun j i ↦ by simpa using hK i j
      exact ⟨ih.1, fun j ↦ Matrix.sinkhornUpdate_pos hKt hb ih.1 j⟩

end SinkhornAlg

section GreenkhornAlg

variable {ι κ : Type*}

/-- Diagonal scaling matrix `diag(u) K diag(v)`. -/
def diagScalingMat (K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ u i * K i j * v j

@[simp] theorem diagScalingMat_apply (K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (i : ι) (j : κ) :
    diagScalingMat K u v i j = u i * K i j * v j :=
  (rfl)

/-- Deterministic greedy row index `I ∈ argmax_i ρ(a_i, (P 1)_i)` in Algorithm 3. -/
noncomputable def greenkhornRowIdx [Fintype ι] [Fintype κ] [Nonempty ι]
    (a : ι → ℝ) (P : Matrix ι κ ℝ) : ι :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun i ↦ scalarKL (a i) (rowSums P i)) Finset.univ_nonempty)

theorem greenkhornRowIdx_spec [Fintype ι] [Fintype κ] [Nonempty ι]
    (a : ι → ℝ) (P : Matrix ι κ ℝ) (i : ι) :
    scalarKL (a i) (rowSums P i) ≤
      scalarKL (a (greenkhornRowIdx a P)) (rowSums P (greenkhornRowIdx a P)) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun i ↦ scalarKL (a i) (rowSums P i)) Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- Deterministic greedy column index `J ∈ argmax_j ρ(b_j, (Pᵀ 1)_j)` in Algorithm 3. -/
noncomputable def greenkhornColIdx [Fintype ι] [Fintype κ] [Nonempty κ]
    (b : κ → ℝ) (P : Matrix ι κ ℝ) : κ :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun j ↦ scalarKL (b j) (colSums P j)) Finset.univ_nonempty)

theorem greenkhornColIdx_spec [Fintype ι] [Fintype κ] [Nonempty κ]
    (b : κ → ℝ) (P : Matrix ι κ ℝ) (j : κ) :
    scalarKL (b j) (colSums P j) ≤
      scalarKL (b (greenkhornColIdx b P)) (colSums P (greenkhornColIdx b P)) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun j ↦ scalarKL (b j) (colSums P j)) Finset.univ_nonempty)).2 j (Finset.mem_univ j)

/-- One step of the Greenkhorn coordinate-scaling update (Algorithm 3). -/
noncomputable def greenkhornStep [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (uv : (ι → ℝ) × (κ → ℝ)) : (ι → ℝ) × (κ → ℝ) := by
  classical
  let P := diagScalingMat K uv.1 uv.2
  let I := greenkhornRowIdx a P
  let J := greenkhornColIdx b P
  exact if scalarKL (a I) (rowSums P I) > scalarKL (b J) (colSums P J) then
    (Function.update uv.1 I (K.sinkhornUpdate a uv.2 I), uv.2)
  else
    (uv.1, Function.update uv.2 J (K.transpose.sinkhornUpdate b uv.1 J))

theorem greenkhornStep_row [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [DecidableEq ι] (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (uv : (ι → ℝ) × (κ → ℝ))
    (h : scalarKL (a (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2)))
          (rowSums (diagScalingMat K uv.1 uv.2)
            (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2))) >
        scalarKL (b (greenkhornColIdx b (diagScalingMat K uv.1 uv.2)))
          (colSums (diagScalingMat K uv.1 uv.2)
            (greenkhornColIdx b (diagScalingMat K uv.1 uv.2)))) :
    greenkhornStep K a b uv =
      (Function.update uv.1 (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2))
        (K.sinkhornUpdate a uv.2 (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2))), uv.2) := by
  classical
  simp only [greenkhornStep, h, ↓reduceIte]
  congr 1
  ext i
  simp [Function.update_apply]

theorem greenkhornStep_col [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [DecidableEq κ] (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (uv : (ι → ℝ) × (κ → ℝ))
    (h : ¬scalarKL (a (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2)))
          (rowSums (diagScalingMat K uv.1 uv.2)
            (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2))) >
        scalarKL (b (greenkhornColIdx b (diagScalingMat K uv.1 uv.2)))
          (colSums (diagScalingMat K uv.1 uv.2)
            (greenkhornColIdx b (diagScalingMat K uv.1 uv.2)))) :
    greenkhornStep K a b uv =
      (uv.1, Function.update uv.2 (greenkhornColIdx b (diagScalingMat K uv.1 uv.2))
        (K.transpose.sinkhornUpdate b uv.1
          (greenkhornColIdx b (diagScalingMat K uv.1 uv.2)))) := by
  classical
  simp only [greenkhornStep, h, ↓reduceIte]
  congr 1
  ext j
  simp [Function.update_apply]

/-- Primal scaling factor sequence `(u_k, v_k)` generated by Algorithm 3 (Greenkhorn)
with initialization `(u₀, v₀) = (a, b)`. -/
noncomputable def greenkhornUV [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    ℕ → (ι → ℝ) × (κ → ℝ)
  | 0 => (a, b)
  | k + 1 => greenkhornStep K a b (greenkhornUV K a b k)

@[simp] theorem greenkhornUV_zero [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    greenkhornUV K a b 0 = (a, b) :=
  (rfl)

theorem greenkhornUV_succ [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    greenkhornUV K a b (k + 1) = greenkhornStep K a b (greenkhornUV K a b k) :=
  (rfl)

/-- Transport plan `P_k = diag(u_k) K diag(v_k)` at iteration `k` of Greenkhorn. -/
noncomputable def greenkhornPlanAt [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  let uv := greenkhornUV K a b k
  diagScalingMat K uv.1 uv.2

@[simp] theorem greenkhornPlanAt_apply [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) (i : ι) (j : κ) :
    greenkhornPlanAt K a b k i j =
      (greenkhornUV K a b k).1 i * K i j * (greenkhornUV K a b k).2 j :=
  (rfl)

/-- Dual iterate pair `(f_k, g_k) = (γ log u_k, γ log v_k)` of Greenkhorn. -/
noncomputable def greenkhornDualAt [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (γ : ℝ) (k : ℕ) :
    (ι → ℝ) × (κ → ℝ) :=
  let uv := greenkhornUV K a b k
  (fun i ↦ γ * Real.log (uv.1 i), fun j ↦ γ * Real.log (uv.2 j))

@[simp] theorem greenkhornDualAt_fst [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (γ : ℝ) (k : ℕ) (i : ι) :
    (greenkhornDualAt K a b γ k).1 i =
      γ * Real.log ((greenkhornUV K a b k).1 i) :=
  (rfl)

@[simp] theorem greenkhornDualAt_snd [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (γ : ℝ) (k : ℕ) (j : κ) :
    (greenkhornDualAt K a b γ k).2 j =
      γ * Real.log ((greenkhornUV K a b k).2 j) :=
  (rfl)

theorem greenkhornPlanAt_isDiagonalScaling [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    Matrix.IsDiagonalScaling (greenkhornPlanAt K a b k) K
      (greenkhornUV K a b k).1 (greenkhornUV K a b k).2 :=
  (Matrix.isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl

theorem greenkhornUV_pos [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j) (k : ℕ) :
    (∀ i, 0 < (greenkhornUV K a b k).1 i) ∧
      (∀ j, 0 < (greenkhornUV K a b k).2 j) := by
  classical
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ k ih =>
    rw [greenkhornUV_succ, greenkhornStep]
    split_ifs
    · refine ⟨fun i ↦ ?_, ih.2⟩
      dsimp only
      rw [Function.update_apply]
      split_ifs with hi
      · exact Matrix.sinkhornUpdate_pos hK ha ih.2 _
      · exact ih.1 i
    · refine ⟨ih.1, fun j ↦ ?_⟩
      dsimp only
      rw [Function.update_apply]
      split_ifs with hj
      · have hKt : ∀ j i, 0 < K.transpose j i := fun j i ↦ by simpa using hK i j
        exact Matrix.sinkhornUpdate_pos hKt hb ih.1 _
      · exact ih.2 j

end GreenkhornAlg

end Papers.arxiv_2305_14939
