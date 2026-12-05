module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiushan Jiang, Li Wang, Dongya Zhao, Ling
   Shi, "Model-free Reinforcement Learning for ${H_{2}/H_{\infty}}$ Control of Stochastic
   Discrete-time Systems", arXiv:2311.14992 (v1), https://arxiv.org/abs/2311.14992. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14992.QFunctions
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Online Model-Free Q-Learning Algorithm for Stochastic $H_2/H_\infty$ Control

Formalizes Section III-B ("Online Implementation of the Model-free Algorithm") and the stopping
conditions of Algorithm 1 from Jiang, Wang, Zhao, and Shi (`arXiv:2311.14992v1`, lines 429–626 and
875–884) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_14992.SymUpperIdx`, `Papers.arxiv_2311_14992.symVecDim`,
  `Papers.arxiv_2311_14992.vecs`, `Papers.arxiv_2311_14992.vech`,
  `Papers.arxiv_2311_14992.unvecs`, `Papers.arxiv_2311_14992.vech_dotProduct_vecs`.
- `Papers.arxiv_2311_14992.tdTarget1`, `Papers.arxiv_2311_14992.tdTarget2`,
  `Papers.arxiv_2311_14992.leastSquaresVec`,
  `Papers.arxiv_2311_14992.leastSquaresVec_isLeast_sqNorm`,
  `Papers.arxiv_2311_14992.symVecDim_le_of_isUnit_det_transpose_mul_self`.
- `Papers.arxiv_2311_14992.qBellmanStep`, `Papers.arxiv_2311_14992.qBellmanIter`,
  `Papers.arxiv_2311_14992.qDataStep`, `Papers.arxiv_2311_14992.qDataStep_eq_qBellmanStep`,
  `Papers.arxiv_2311_14992.qStoppingCond`, `Papers.arxiv_2311_14992.qStoppingCondPrinted`.

## Source correspondence

- Section III-B, `\eqref{Qi+1:vector}`–`\eqref{eQi+1:vector}` (`final_version.tex:481-500`):
  `SymUpperIdx`, `vecs`, `vech`, `unvecs`, `vech_dotProduct_vecs`,
  `qFuncFromMat_eq_vech_dotProduct_vecs`.
- Section III-B, `\eqref{dkH}`–`\eqref{eAx=b}` & Algorithm 1 `\label{alg1}`
  (`final_version.tex:501-626`): `tdTarget1`, `tdTarget2`, `leastSquaresVec`, `qBellmanIter`,
  `qDataStep_eq_qBellmanStep`.
- Section III-B `L592` & Section III-C `\eqref{stable-stopping}` (`final_version.tex:875-884`):
  `qStoppingCond`, `qStoppingCondPrinted`.

## Formalization Notes

See Item 4 of `README.md#formalization-notes` for the subscript discrepancy between Algorithm 1
condition 3 (`qStoppingCond`) and printed `\eqref{stable-stopping}` (`qStoppingCondPrinted`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2311_14992

/-! ### Symmetric upper-triangular index and matrix vectorization -/

section SymmetricVectorization

/-- Upper-triangular index set $\{(i, j) \in \iota \times \iota : i \le j\}$ for symmetric
matrix vectorization (`\eqref{Qi+1:vector}`). -/
def SymUpperIdx (ι : Type*) [LinearOrder ι] : Type _ :=
  { q : ι × ι // q.1 ≤ q.2 }

instance {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableLE ι] :
    Fintype (SymUpperIdx ι) :=
  Subtype.fintype _

instance {ι : Type*} [LinearOrder ι] [DecidableEq ι] :
    DecidableEq (SymUpperIdx ι) :=
  Subtype.instDecidableEq

/-- Dimension $d(d+1)/2$ of the upper-triangular vectorization of a $d \times d$ symmetric
matrix (`\eqref{Qi+1:vector}`). -/
def symVecDim (d : ℕ) : ℕ :=
  d * (d + 1) / 2

/-- Definitional formula for `symVecDim`. -/
theorem symVecDim_def (d : ℕ) : symVecDim d = d * (d + 1) / 2 := rfl

/-- Explicit equivalence between `SymUpperIdx (Fin d)` and the triangular dependent sum
$\sum_{j < d} \mathrm{Fin}(j + 1)$. -/
def symUpperIdxFinEquiv (d : ℕ) : SymUpperIdx (Fin d) ≃ Σ j : Fin d, Fin (j.1 + 1) where
  toFun q := ⟨q.1.2, ⟨q.1.1.1, Nat.lt_succ_of_le q.2⟩⟩
  invFun p :=
    ⟨(⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (Nat.succ_le_of_lt p.1.2)⟩, p.1), Nat.le_of_lt_succ p.2.2⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private lemma sum_fin_succ_eq_tri (d : ℕ) : ∑ j : Fin d, (j.1 + 1) = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (d + 1) ↦ j.1 + 1)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show (d + 1) * (d + 1 + 1) = d * (d + 1) + (d + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by omega)]

/-- Cardinality of `SymUpperIdx (Fin d)` equals `symVecDim d` ($d(d+1)/2$, `L491` & `L617`). -/
theorem card_symUpperIdx_fin (d : ℕ) : Fintype.card (SymUpperIdx (Fin d)) = symVecDim d := by
  rw [Fintype.card_congr (symUpperIdxFinEquiv d), Fintype.card_sigma]
  simp only [Fintype.card_fin, symVecDim_def]
  exact sum_fin_succ_eq_tri d

/-- Upper-triangular vectorization $\mathrm{vecs}(H)$ of a matrix $H$, listing entries
$H_{ij}$ for $i \le j$ (`\eqref{Qi+1:vector}`). -/
def vecs {ι : Type*} [LinearOrder ι] (H : Matrix ι ι ℝ) : SymUpperIdx ι → ℝ :=
  fun q ↦ H q.1.1 q.1.2

/-- Definitional formula for `vecs`. -/
theorem vecs_def {ι : Type*} [LinearOrder ι] (H : Matrix ι ι ℝ) :
    vecs H = fun q ↦ H q.1.1 q.1.2 := rfl

/-- Entrywise evaluation of `vecs`. -/
@[simp, grind =]
lemma vecs_apply {ι : Type*} [LinearOrder ι] (H : Matrix ι ι ℝ) (q : SymUpperIdx ι) :
    vecs H q = H q.1.1 q.1.2 := rfl

/-- Half-vectorization $\mathrm{vech}(Z)$ of a matrix $Z$, weighting diagonal entries by $1$
and strictly upper-triangular entries ($i < j$) by $2$ (`\eqref{Qi+1:vector}`). -/
def vech {ι : Type*} [LinearOrder ι] (Z : Matrix ι ι ℝ) : SymUpperIdx ι → ℝ :=
  fun q ↦ if q.1.1 = q.1.2 then Z q.1.1 q.1.1 else 2 * Z q.1.1 q.1.2

/-- Definitional formula for `vech`. -/
theorem vech_def {ι : Type*} [LinearOrder ι] (Z : Matrix ι ι ℝ) :
    vech Z = fun q ↦ if q.1.1 = q.1.2 then Z q.1.1 q.1.1 else 2 * Z q.1.1 q.1.2 := rfl

/-- Entrywise evaluation of `vech`. -/
lemma vech_apply {ι : Type*} [LinearOrder ι] (Z : Matrix ι ι ℝ) (q : SymUpperIdx ι) :
    vech Z q = if q.1.1 = q.1.2 then Z q.1.1 q.1.1 else 2 * Z q.1.1 q.1.2 := rfl

/-- Symmetric matrix reconstruction $\mathrm{vecs}^{-1}(\theta)$ from upper-triangular
coordinates $\theta : \mathrm{SymUpperIdx}\,\iota \to \mathbb{R}$. -/
def unvecs {ι : Type*} [LinearOrder ι] (θ : SymUpperIdx ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if h : i ≤ j then θ ⟨(i, j), h⟩ else θ ⟨(j, i), (lt_of_not_ge h).le⟩

/-- Definitional formula for `unvecs`. -/
theorem unvecs_def {ι : Type*} [LinearOrder ι] (θ : SymUpperIdx ι → ℝ) :
    unvecs θ = Matrix.of fun i j ↦
      if h : i ≤ j then θ ⟨(i, j), h⟩ else θ ⟨(j, i), (lt_of_not_ge h).le⟩ := rfl

/-- Symmetry of `unvecs θ` for every upper-triangular coordinate vector `θ`. -/
theorem isSymm_unvecs {ι : Type*} [LinearOrder ι] (θ : SymUpperIdx ι → ℝ) :
    (unvecs θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, unvecs_def, Matrix.of_apply]
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · obtain rfl := le_antisymm hij hji
      rfl
    · simp [hij, hji]
  · have hji : j ≤ i := (lt_of_not_ge hij).le
    simp [hij, hji]

/-- Left inverse property `unvecs (vecs H) = H` for symmetric matrices `H`. -/
theorem unvecs_vecs {ι : Type*} [LinearOrder ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    unvecs (vecs H) = H := by
  ext i j
  simp only [unvecs_def, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · exact hH.apply i j

/-- Right inverse property `vecs (unvecs θ) = θ` on `SymUpperIdx ι`. -/
@[simp]
theorem vecs_unvecs {ι : Type*} [LinearOrder ι] (θ : SymUpperIdx ι → ℝ) :
    vecs (unvecs θ) = θ := by
  ext ⟨⟨i, j⟩, hij⟩
  simp [vecs_def, unvecs_def, hij]

/-- Injectivity of `vecs` restricted to symmetric matrices. -/
theorem vecs_injective_of_isSymm {ι : Type*} [LinearOrder ι] {H₁ H₂ : Matrix ι ι ℝ}
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm) (h : vecs H₁ = vecs H₂) : H₁ = H₂ := by
  rw [← unvecs_vecs h₁, ← unvecs_vecs h₂, h]

/-- Inner-product trace identity $\mathrm{vech}(Z)^\top \mathrm{vecs}(H) = \mathrm{tr}(Z H)$
for symmetric matrices $Z, H$ (`\eqref{Qi+1:vector}`). -/
theorem vech_dotProduct_vecs {ι : Type*} [Fintype ι] [LinearOrder ι]
    {Z H : Matrix ι ι ℝ} (hZ : Z.IsSymm) (hH : H.IsSymm) :
    vech Z ⬝ᵥ vecs H = Matrix.trace (Z * H) := by
  classical
  have htr : Matrix.trace (Z * H) = ∑ i : ι, ∑ j : ι, Z i j * H i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hH.apply j i]
  have hsplit (i j : ι) : Z i j * H i j =
      (if i = j then Z i i * H i i else 0) + (if i < j then Z i j * H i j else 0) +
        (if j < i then Z i j * H i j else 0) := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt.ne, hlt, not_lt_of_gt hlt]
    · simp
    · simp [hgt.ne', hgt, not_lt_of_gt hgt]
  have hlower : (∑ i : ι, ∑ j : ι, if j < i then Z i j * H i j else 0) =
      ∑ i : ι, ∑ j : ι, if i < j then Z i j * H i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hji
    · rw [hZ.apply i j, hH.apply i j]
    · rfl
  have hlhs : vech Z ⬝ᵥ vecs H =
      ∑ i : ι, ∑ j : ι, if i ≤ j then
        (if i = j then Z i i * H i i else 2 * (Z i j * H i j)) else 0 := by
    have hsub : (∑ q : SymUpperIdx ι, vech Z q * vecs H q) =
        ∑ q ∈ Finset.univ.filter (fun q : ι × ι ↦ q.1 ≤ q.2),
          (if q.1 = q.2 then Z q.1 q.1 else 2 * Z q.1 q.2) * H q.1 q.2 := by
      refine Finset.sum_nbij' (fun q ↦ q.1)
        (fun q ↦ if h : q.1 ≤ q.2 then ⟨q, h⟩ else ⟨(q.1, q.1), le_rfl⟩)
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun q _ ↦ dite_eq_left_of_eq_true (eq_true q.2))
        (fun q hq ↦ by
          have hle : q.1 ≤ q.2 := (Finset.mem_filter.mp hq).2
          simp [hle])
        (fun q _ ↦ by simp only [vech_apply, vecs_apply])
    rw [dotProduct, hsub, Finset.sum_filter, Fintype.sum_prod_type]
    dsimp only
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij heq
    · subst heq; ring
    · ring
    · ring
  have hsum_add3 (f g h : ι → ι → ℝ) :
      (∑ i : ι, ∑ j : ι, (f i j + g i j + h i j)) =
        (∑ i : ι, ∑ j : ι, f i j) + (∑ i : ι, ∑ j : ι, g i j) +
          (∑ i : ι, ∑ j : ι, h i j) := by
    simp only [Finset.sum_add_distrib]
  have hsum_split : (∑ i : ι, ∑ j : ι, Z i j * H i j) =
      (∑ i : ι, ∑ j : ι, if i = j then Z i i * H i i else 0) +
      (∑ i : ι, ∑ j : ι, if i < j then Z i j * H i j else 0) +
      (∑ i : ι, ∑ j : ι, if j < i then Z i j * H i j else 0) := by
    rw [← hsum_add3]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
  rw [hlhs, htr, hsum_split, hlower]
  have hcomb : (((∑ i : ι, ∑ j : ι, if i = j then Z i i * H i i else 0) +
      ∑ i : ι, ∑ j : ι, if i < j then Z i j * H i j else 0) +
      (∑ i : ι, ∑ j : ι, if i < j then Z i j * H i j else 0)) =
      ∑ i : ι, ∑ j : ι, ((if i = j then Z i i * H i i else 0) +
        2 * (if i < j then Z i j * H i j else 0)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt.le, hlt.ne, hlt]
  · simp
  · simp [not_le_of_gt hgt, hgt.ne', not_lt_of_gt hgt]

/-- Second-moment matrix $\mathcal{Z} = \mathbb{E}[z z^\top]$ (`\eqref{Qi+1:vector}`). -/
noncomputable def secondMomentMat {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  ProbabilityTheory.vecSecondMoment μ z

/-- Definitional formula for `secondMomentMat`. -/
theorem secondMomentMat_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) :
    secondMomentMat μ z = Matrix.of fun i j ↦ ∫ a, z a i * z a j ∂μ := rfl

/-- Symmetry of `secondMomentMat μ z`. -/
theorem isSymm_secondMomentMat {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) : (secondMomentMat μ z).IsSymm :=
  ProbabilityTheory.isSymm_vecSecondMoment μ z

/-- Quadratic expectation identity $\mathbb{E}[z^\top H z] = \mathrm{tr}(\mathcal{Z} H) =
\mathrm{vech}(\mathcal{Z})^\top \mathrm{vecs}(H)$ for symmetric $H$ (`L481-492`). -/
theorem quad_expectation_eq_trace_and_vech {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {z : Ω → ι → ℝ} (hz : ∀ i, MemLp (fun a ↦ z a i) 2 μ)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    ∫ a, z a ⬝ᵥ (H *ᵥ z a) ∂μ = Matrix.trace (secondMomentMat μ z * H) ∧
      ∀ [LinearOrder ι],
        ∫ a, z a ⬝ᵥ (H *ᵥ z a) ∂μ = vech (secondMomentMat μ z) ⬝ᵥ vecs H := by
  have htr : ∫ a, z a ⬝ᵥ (H *ᵥ z a) ∂μ = Matrix.trace (secondMomentMat μ z * H) := by
    rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment H hz,
      Matrix.trace_mul_comm]
    rfl
  refine ⟨htr, fun [LinearOrder ι] ↦ ?_⟩
  rw [htr, ← vech_dotProduct_vecs (isSymm_secondMomentMat μ z) hH]

private lemma memLp_augVec_coord {Ω n m₁ m₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Ω → n → ℝ} {u : Ω → m₁ → ℝ} {v : Ω → m₂ → ℝ}
    (hx : ∀ i, MemLp (fun a ↦ x a i) 2 μ) (hu : ∀ i, MemLp (fun a ↦ u a i) 2 μ)
    (hv : ∀ i, MemLp (fun a ↦ v a i) 2 μ) (j : n ⊕ m₁ ⊕ m₂) :
    MemLp (fun a ↦ augVec (x a) (u a) (v a) j) 2 μ := by
  rcases j with j | j | j <;> [exact hx j; exact hu j; exact hv j]

/-- Reindexed vectorization formula for `qFuncFromMat` on $n \oplus m_1 \oplus m_2$ via any
equivalence `e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d` (`\eqref{Qi+1:vector}`, `\eqref{eQi+1:vector}`). -/
theorem qFuncFromMat_eq_vech_dotProduct_vecs {Ω n m₁ m₂ : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m₁] [Fintype m₂] {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d)
    {μ : Measure Ω} {H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (hH : H.IsSymm)
    {x : Ω → n → ℝ} {u : Ω → m₁ → ℝ} {v : Ω → m₂ → ℝ}
    (hx : ∀ i, MemLp (fun a ↦ x a i) 2 μ) (hu : ∀ i, MemLp (fun a ↦ u a i) 2 μ)
    (hv : ∀ i, MemLp (fun a ↦ v a i) 2 μ) :
    let z := fun a ↦ augVec (x a) (u a) (v a)
    qFuncFromMat μ H x u v =
      vech ((secondMomentMat μ z).reindex e e) ⬝ᵥ vecs (H.reindex e e) := by
  intro z
  have hz_lp : ∀ i : Fin d, MemLp (fun a ↦ (z a ∘ e.symm) i) 2 μ := fun i ↦
    memLp_augVec_coord hx hu hv (e.symm i)
  have hH_symm : (H.reindex e e).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ hH.apply (e.symm i) (e.symm j)
  have hpt : ∀ a : Ω, z a ⬝ᵥ (H *ᵥ z a) =
      (z a ∘ e.symm) ⬝ᵥ ((H.reindex e e) *ᵥ (z a ∘ e.symm)) := by
    intro a
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply, Finset.mul_sum]
    refine (e.symm.sum_comp fun p ↦ ∑ q, z a p * (H p q * z a q)).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ ↦
      (e.symm.sum_comp fun q ↦ z a (e.symm i) * (H (e.symm i) q * z a q)).symm
  rw [qFuncFromMat_def, funext hpt]
  exact (quad_expectation_eq_trace_and_vech hz_lp hH_symm).2

end SymmetricVectorization

/-! ### Probed inputs and temporal-difference Bellman targets -/

section ProbedInputsAndTDTargets

/-- Probed control input $\hat{u}_k = K_2 x_k + e_{uk}$ with exploration noise `eu` (`L534`). -/
def probedCtrl {n m₁ : Type*} [Fintype n] (K₂ : Matrix m₁ n ℝ) (x : n → ℝ)
    (eu : m₁ → ℝ) : m₁ → ℝ :=
  K₂ *ᵥ x + eu

/-- Definitional formula for `probedCtrl`. -/
theorem probedCtrl_def {n m₁ : Type*} [Fintype n] (K₂ : Matrix m₁ n ℝ) (x : n → ℝ)
    (eu : m₁ → ℝ) :
    probedCtrl K₂ x eu = K₂ *ᵥ x + eu := rfl

/-- Probed disturbance input $\hat{v}_k = K_1 x_k + e_{vk}$ with exploration noise `ev`
(`L535`). -/
def probedDist {n m₂ : Type*} [Fintype n] (K₁ : Matrix m₂ n ℝ) (x : n → ℝ)
    (ev : m₂ → ℝ) : m₂ → ℝ :=
  K₁ *ᵥ x + ev

/-- Definitional formula for `probedDist`. -/
theorem probedDist_def {n m₂ : Type*} [Fintype n] (K₁ : Matrix m₂ n ℝ) (x : n → ℝ)
    (ev : m₂ → ℝ) :
    probedDist K₁ x ev = K₁ *ᵥ x + ev := rfl

/-- One-step temporal-difference target $d_1(\hat{z}_k, H_1) = r_1(x_k, \hat{u}_k, \hat{v}_k)
+ \mathbb{E}[z_{k+1}^\top H_1 z_{k+1}]$ for the $H_\infty$ Q-function
(`\eqref{dkH}`, `\eqref{edkH}`). -/
noncomputable def tdTarget1 {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (μ : Measure Ω) (C : Matrix p n ℝ) (γ : ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (H₁ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (x_curr x_next : Ω → n → ℝ) (u_curr : Ω → m₁ → ℝ) (v_curr : Ω → m₂ → ℝ) : ℝ :=
  stageCost1 μ C γ x_curr u_curr v_curr +
    qFuncFromMat μ H₁ x_next (fun a ↦ K₂ *ᵥ x_next a) (fun a ↦ K₁ *ᵥ x_next a)

/-- Definitional formula for `tdTarget1`. -/
theorem tdTarget1_def {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (μ : Measure Ω) (C : Matrix p n ℝ) (γ : ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (H₁ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (x_curr x_next : Ω → n → ℝ) (u_curr : Ω → m₁ → ℝ) (v_curr : Ω → m₂ → ℝ) :
    tdTarget1 μ C γ K₁ K₂ H₁ x_curr x_next u_curr v_curr =
      stageCost1 μ C γ x_curr u_curr v_curr +
        qFuncFromMat μ H₁ x_next (fun a ↦ K₂ *ᵥ x_next a) (fun a ↦ K₁ *ᵥ x_next a) := rfl

/-- One-step temporal-difference target $d_2(\hat{z}_k, H_2) = r_2(x_k, \hat{u}_k, \hat{v}_k)
+ \mathbb{E}[z_{k+1}^\top H_2 z_{k+1}]$ for the $H_2$ Q-function
(`\eqref{dkH}`, `\eqref{edkH}`). -/
noncomputable def tdTarget2 {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (μ : Measure Ω) (C : Matrix p n ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (x_curr x_next : Ω → n → ℝ) (u_curr : Ω → m₁ → ℝ) (v_curr : Ω → m₂ → ℝ) : ℝ :=
  stageCost2 μ C x_curr u_curr v_curr +
    qFuncFromMat μ H₂ x_next (fun a ↦ K₂ *ᵥ x_next a) (fun a ↦ K₁ *ᵥ x_next a)

/-- Definitional formula for `tdTarget2`. -/
theorem tdTarget2_def {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (μ : Measure Ω) (C : Matrix p n ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (x_curr x_next : Ω → n → ℝ) (u_curr : Ω → m₁ → ℝ) (v_curr : Ω → m₂ → ℝ) :
    tdTarget2 μ C K₁ K₂ H₂ x_curr x_next u_curr v_curr =
      stageCost2 μ C x_curr u_curr v_curr +
        qFuncFromMat μ H₂ x_next (fun a ↦ K₂ *ᵥ x_next a) (fun a ↦ K₁ *ᵥ x_next a) := rfl

/-- Exact Bellman bridge for `tdTarget1`: along any controlled SDLTI trajectory driven by white
noise `ω`, `tdTarget1` equals the quadratic Q-function induced by `qMat1` at
`P₁ = qEvalMat H₁ K₁ K₂` (`\eqref{Q1Q2:i}`, `\eqref{edkH}`). -/
theorem tdTarget1_eq_qFuncFromMat_qMat1 {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (H₁ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u) (hv_na : IsNoiseNonAnticipative ω v)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ) (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ)
    (k : ℕ) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    tdTarget1 μ C γ K₁ K₂ H₁ (x k) (x (k + 1)) (u k) (v k) =
      qFuncFromMat μ (qMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (qEvalMat H₁ K₁ K₂))
        (x k) (u k) (v k) := by
  intro x
  rw [tdTarget1_def, qFuncFromMat_feedback_eq,
    ← qMat1_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C γ (qEvalMat H₁ K₁ K₂)
      hω x₀ hu_na hv_na hu_lp hv_lp k,
    qFuncFromMat_def]

/-- Exact Bellman bridge for `tdTarget2`: along any controlled SDLTI trajectory driven by white
noise `ω`, `tdTarget2` equals the quadratic Q-function induced by `qMat2` at
`P₂ = qEvalMat H₂ K₁ K₂` (`\eqref{Q1Q2:i}`, `\eqref{edkH}`). -/
theorem tdTarget2_eq_qFuncFromMat_qMat2 {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u) (hv_na : IsNoiseNonAnticipative ω v)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ) (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ)
    (k : ℕ) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    tdTarget2 μ C K₁ K₂ H₂ (x k) (x (k + 1)) (u k) (v k) =
      qFuncFromMat μ (qMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) (qEvalMat H₂ K₁ K₂))
        (x k) (u k) (v k) := by
  intro x
  rw [tdTarget2_def, qFuncFromMat_feedback_eq,
    ← qMat2_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C (qEvalMat H₂ K₁ K₂)
      hω x₀ hu_na hv_na hu_lp hv_lp k,
    qFuncFromMat_def]

end ProbedInputsAndTDTargets

/-! ### Full-rank least-squares parameter recovery -/

section LeastSquares

/-- Ordinary least-squares estimator $\hat{\theta} = (X^\top X)^{-1} X^\top Y$ (`\eqref{eAx=b}`). -/
noncomputable def leastSquaresVec {s c : Type*} [Fintype s] [Fintype c] [DecidableEq c]
    (X : Matrix s c ℝ) (Y : s → ℝ) : c → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)

/-- Definitional formula for `leastSquaresVec`. -/
theorem leastSquaresVec_def {s c : Type*} [Fintype s] [Fintype c] [DecidableEq c]
    (X : Matrix s c ℝ) (Y : s → ℝ) :
    leastSquaresVec X Y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) := rfl

/-- Normal equations $(X^\top X) \hat{\theta} = X^\top Y$ when $X^\top X$ is nonsingular. -/
theorem leastSquaresVec_normal_eq {s c : Type*} [Fintype s] [Fintype c] [DecidableEq c]
    {X : Matrix s c ℝ} (hdet : IsUnit (Xᵀ * X).det) (Y : s → ℝ) :
    (Xᵀ * X) *ᵥ leastSquaresVec X Y = Xᵀ *ᵥ Y := by
  rw [leastSquaresVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Exact parameter recovery $\hat{\theta} = \theta$ on noiseless observations $Y = X \theta$
when $X^\top X$ is nonsingular (`\eqref{eAx=b}`). -/
theorem leastSquaresVec_mulVec_eq {s c : Type*} [Fintype s] [Fintype c] [DecidableEq c]
    {X : Matrix s c ℝ} (hdet : IsUnit (Xᵀ * X).det) (θ : c → ℝ) :
    leastSquaresVec X (X *ᵥ θ) = θ := by
  rw [leastSquaresVec_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Global least-squares optimality of `leastSquaresVec X Y`: it minimizes the squared residual
norm $\|X \theta - Y\|_2^2$ over all $\theta : c \to \mathbb{R}$ (`\eqref{Ax=b}`). -/
theorem leastSquaresVec_isLeast_sqNorm {s c : Type*} [Fintype s] [Fintype c] [DecidableEq c]
    {X : Matrix s c ℝ} (hdet : IsUnit (Xᵀ * X).det) (Y : s → ℝ) :
    IsLeast { r : ℝ | ∃ θ : c → ℝ, r = (X *ᵥ θ - Y) ⬝ᵥ (X *ᵥ θ - Y) }
      ((X *ᵥ leastSquaresVec X Y - Y) ⬝ᵥ (X *ᵥ leastSquaresVec X Y - Y)) := by
  refine ⟨⟨leastSquaresVec X Y, rfl⟩, fun r ⟨θ, hr⟩ ↦ ?_⟩
  rw [hr]
  let θ₀ := leastSquaresVec X Y
  let r₀ := X *ᵥ θ₀ - Y
  let δ := θ - θ₀
  have hnorm_eq : Xᵀ *ᵥ r₀ = 0 := by
    dsimp only [r₀, θ₀]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, leastSquaresVec_normal_eq hdet Y, sub_self]
  have hdecomp : X *ᵥ θ - Y = r₀ + X *ᵥ δ := by
    simp only [r₀, δ, Matrix.mulVec_sub]
    abel
  have hcross : (X *ᵥ δ) ⬝ᵥ r₀ = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hnorm_eq,
      zero_dotProduct]
  have horth : r₀ ⬝ᵥ (X *ᵥ δ) = 0 := by
    rw [dotProduct_comm, hcross]
  have hnonneg : 0 ≤ (X *ᵥ δ) ⬝ᵥ (X *ᵥ δ) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [hdecomp, add_dotProduct, dotProduct_add, dotProduct_add, hcross, horth]
  linarith

/-- Full-rank sample-count necessity (`L617`): if $X^\top X$ is nonsingular, then `X.mulVec` is
injective and the sample count satisfies $\mathrm{card}(c) \le \mathrm{card}(s)$
($N \ge p(p+1)/2$). -/
theorem card_le_of_isUnit_det_transpose_mul_self {s c : Type*}
    [Fintype s] [Fintype c] [DecidableEq c]
    {X : Matrix s c ℝ} (hdet : IsUnit (Xᵀ * X).det) :
    Function.Injective X.mulVec ∧ Fintype.card c ≤ Fintype.card s := by
  have hinj : Function.Injective X.mulVec := by
    intro θ₁ θ₂ h
    have h1 := congrArg (fun y ↦ (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  refine ⟨hinj, ?_⟩
  have hfin := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective X.mulVecLin from hinj)
  simpa only [Module.finrank_pi] using hfin

/-- Specialized sample-count bound $d(d+1)/2 \le \mathrm{card}(s)$ (`L617`) for symmetric
upper-triangular regressors of dimension $d$. -/
theorem symVecDim_le_of_isUnit_det_transpose_mul_self {s : Type*} [Fintype s] {d : ℕ}
    {X : Matrix s (SymUpperIdx (Fin d)) ℝ} (hdet : IsUnit (Xᵀ * X).det) :
    symVecDim d ≤ Fintype.card s := by
  rw [← card_symUpperIdx_fin]
  exact (card_le_of_isUnit_det_transpose_mul_self hdet).2

end LeastSquares

/-! ### Algorithm 1 iteration, data-driven update, and stopping conditions -/

section Algorithm1

/-- One ideal Bellman Q-learning update $(H_1^{(i)}, H_2^{(i)}) \mapsto (H_1^{(i+1)}, H_2^{(i+1)})$
given by `\eqref{Q1Q2:i}`, `\eqref{K1K2:i by H1H2}`, and `\eqref{Pi:Hi}`. -/
noncomputable def qBellmanStep {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ)
    (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ :=
  let K₁ := qGain1 H.1 H.2
  let K₂ := qGain2 H.1 H.2
  (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ (qEvalMat H.1 K₁ K₂),
   qMat2 A₁ A₂ B₁ C₁ C₂ Q (qEvalMat H.2 K₁ K₂))

/-- Definitional formula for `qBellmanStep`. -/
theorem qBellmanStep_def {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ)
    (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qBellmanStep A₁ A₂ B₁ C₁ C₂ Q γ H =
      let K₁ := qGain1 H.1 H.2
      let K₂ := qGain2 H.1 H.2
      (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ (qEvalMat H.1 K₁ K₂),
       qMat2 A₁ A₂ B₁ C₁ C₂ Q (qEvalMat H.2 K₁ K₂)) := rfl

/-- Symmetry preservation for `qBellmanStep`. -/
theorem isSymm_qBellmanStep {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ)
    {H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ}
    (hH₁ : H.1.IsSymm) (hH₂ : H.2.IsSymm) :
    (qBellmanStep A₁ A₂ B₁ C₁ C₂ Q γ H).1.IsSymm ∧
      (qBellmanStep A₁ A₂ B₁ C₁ C₂ Q γ H).2.IsSymm :=
  ⟨isSymm_qMat1 A₁ A₂ B₁ C₁ C₂ hQ γ (isSymm_qEvalMat hH₁ _ _),
   isSymm_qMat2 A₁ A₂ B₁ C₁ C₂ hQ (isSymm_qEvalMat hH₂ _ _)⟩

/-- Iterative Bellman Q-learning sequence $(H_1^{(i)}, H_2^{(i)})_{i \in \mathbb{N}}$ starting
from $(0, 0)$. -/
noncomputable def qBellmanIter {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) :
    ℕ → Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ
  | 0 => (0, 0)
  | i + 1 => qBellmanStep A₁ A₂ B₁ C₁ C₂ Q γ (qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ i)

/-- Initial iterate $(H_1^{(0)}, H_2^{(0)}) = (0, 0)$ of `qBellmanIter`. -/
@[simp]
lemma qBellmanIter_zero {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) :
    qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ 0 = (0, 0) := rfl

/-- Step recurrence for `qBellmanIter`. -/
theorem qBellmanIter_succ {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) :
    qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
      qBellmanStep A₁ A₂ B₁ C₁ C₂ Q γ (qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ i) := rfl

/-- All iterates of `qBellmanIter` remain symmetric when `Q` is symmetric. -/
theorem isSymm_qBellmanIter {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) (i : ℕ) :
    (qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ i).1.IsSymm ∧
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ i).2.IsSymm := by
  induction i with
  | zero => exact ⟨Matrix.isSymm_zero, Matrix.isSymm_zero⟩
  | succ i ih => exact isSymm_qBellmanStep A₁ A₂ B₁ C₁ C₂ hQ γ ih.1 ih.2

/-- Model-free data-driven Q-learning update $(H_1^{(i+1)}, H_2^{(i+1)})$ from regressor matrix
`X` and TD target vectors `(Y₁, Y₂)` via least squares (`\eqref{eAx=b}`). -/
noncomputable def qDataStep {n m₁ m₂ s : Type*} {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d)
    [Fintype s] (X : Matrix s (SymUpperIdx (Fin d)) ℝ) (Y₁ Y₂ : s → ℝ) :
    Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ :=
  ((unvecs (leastSquaresVec X Y₁)).reindex e.symm e.symm,
   (unvecs (leastSquaresVec X Y₂)).reindex e.symm e.symm)

/-- Definitional formula for `qDataStep`. -/
theorem qDataStep_def {n m₁ m₂ s : Type*} {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d)
    [Fintype s] (X : Matrix s (SymUpperIdx (Fin d)) ℝ) (Y₁ Y₂ : s → ℝ) :
    qDataStep e X Y₁ Y₂ =
      ((unvecs (leastSquaresVec X Y₁)).reindex e.symm e.symm,
       (unvecs (leastSquaresVec X Y₂)).reindex e.symm e.symm) := rfl

private lemma reindex_unvecs_leastSquares_eq {n m₁ m₂ s : Type*} {d : ℕ}
    (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d) [Fintype s]
    {X : Matrix s (SymUpperIdx (Fin d)) ℝ} (hdet : IsUnit (Xᵀ * X).det)
    {H' : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (hH' : H'.IsSymm)
    {Y : s → ℝ} (hY : ∀ r : s, Y r = X r ⬝ᵥ vecs (H'.reindex e e)) :
    (unvecs (leastSquaresVec X Y)).reindex e.symm e.symm = H' := by
  have hY_vec : Y = X *ᵥ vecs (H'.reindex e e) := funext fun r ↦ hY r
  have hH'_re : (H'.reindex e e).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ hH'.apply (e.symm i) (e.symm j)
  rw [hY_vec, leastSquaresVec_mulVec_eq hdet, unvecs_vecs hH'_re]
  ext i j
  simp

/-- Exact equivalence of model-free `qDataStep` with ideal `qBellmanStep` under full-rank
persistence of excitation `IsUnit (Xᵀ * X).det` and exact TD targets (`\eqref{eAx=b}`). -/
theorem qDataStep_eq_qBellmanStep {Ω n m₁ m₂ p s : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p] [Fintype s]
    {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d)
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ)
    {H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ}
    (hH₁ : H.1.IsSymm) (hH₂ : H.2.IsSymm)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω)
    (x₀ : s → n → ℝ) (u : s → ℕ → Ω → m₁ → ℝ) (v : s → ℕ → Ω → m₂ → ℝ) (k : s → ℕ)
    (hu_na : ∀ r, IsNoiseNonAnticipative ω (u r))
    (hv_na : ∀ r, IsNoiseNonAnticipative ω (v r))
    (hu_lp : ∀ r t j, MemLp (fun a ↦ u r t a j) 2 μ)
    (hv_lp : ∀ r t j, MemLp (fun a ↦ v r t a j) 2 μ)
    {X : Matrix s (SymUpperIdx (Fin d)) ℝ} (hdet : IsUnit (Xᵀ * X).det)
    (hX : ∀ r : s,
      let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω (x₀ r) (u r) (v r)
      X r = vech
        ((secondMomentMat μ (fun a ↦ augVec (x (k r) a) (u r (k r) a) (v r (k r) a))).reindex e e))
    {Y₁ Y₂ : s → ℝ}
    (hY₁ : ∀ r : s,
      let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω (x₀ r) (u r) (v r)
      Y₁ r = tdTarget1 μ C γ (qGain1 H.1 H.2) (qGain2 H.1 H.2) H.1
        (x (k r)) (x (k r + 1)) (u r (k r)) (v r (k r)))
    (hY₂ : ∀ r : s,
      let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω (x₀ r) (u r) (v r)
      Y₂ r = tdTarget2 μ C (qGain1 H.1 H.2) (qGain2 H.1 H.2) H.2
        (x (k r)) (x (k r + 1)) (u r (k r)) (v r (k r))) :
    qDataStep e X Y₁ Y₂ = qBellmanStep A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ H := by
  have hQ : (Cᵀ * C).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  obtain ⟨hH₁', hH₂'⟩ := isSymm_qBellmanStep A₁ A₂ B₁ C₁ C₂ hQ γ hH₁ hH₂
  rw [qDataStep_def]
  refine Prod.ext ?_ ?_
  · refine reindex_unvecs_leastSquares_eq e hdet hH₁' fun r ↦ ?_
    have hx_lp := Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω (x₀ r)
      (hu_na r) (hv_na r) (hu_lp r) (hv_lp r) (k r)
    rw [hY₁ r, tdTarget1_eq_qFuncFromMat_qMat1 A₁ A₂ B₁ C₁ C₂ C γ _ _ H.1
      hω (x₀ r) (hu_na r) (hv_na r) (hu_lp r) (hv_lp r) (k r)]
    exact (qFuncFromMat_eq_vech_dotProduct_vecs e hH₁' hx_lp
      (hu_lp r (k r)) (hv_lp r (k r))).trans (by rw [← hX r])
  · refine reindex_unvecs_leastSquares_eq e hdet hH₂' fun r ↦ ?_
    have hx_lp := Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω (x₀ r)
      (hu_na r) (hv_na r) (hu_lp r) (hv_lp r) (k r)
    rw [hY₂ r, tdTarget2_eq_qFuncFromMat_qMat2 A₁ A₂ B₁ C₁ C₂ C _ _ H.2
      hω (x₀ r) (hu_na r) (hv_na r) (hu_lp r) (hv_lp r) (k r)]
    exact (qFuncFromMat_eq_vech_dotProduct_vecs e hH₂' hx_lp
      (hu_lp r (k r)) (hv_lp r (k r))).trans (by rw [← hX r])

/-- Energy-decrease termination condition (condition 3 of Algorithm 1, `L592`):
$Q_2^{(i+1)}(x, u^{(i+1)}, v^{(i+1)}) - Q_2^{(i)}(x, u^{(i)}, v^{(i)}) <
r_2(x, u^{(i+1)}, v^{(i+1)})$ for all nonzero states $x \ne 0$. -/
def qStoppingCond {n m₁ m₂ p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (C : Matrix p n ℝ)
    (H₁_curr H₂_curr H₁_next H₂_next : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Prop :=
  ∀ x : n → ℝ, x ≠ 0 →
    x ⬝ᵥ (qEvalMat H₂_next (qGain1 H₁_next H₂_next) (qGain2 H₁_next H₂_next) *ᵥ x) -
        x ⬝ᵥ (qEvalMat H₂_curr (qGain1 H₁_curr H₂_curr) (qGain2 H₁_curr H₂_curr) *ᵥ x) <
      (C *ᵥ x) ⬝ᵥ (C *ᵥ x) +
        (qGain2 H₁_next H₂_next *ᵥ x) ⬝ᵥ (qGain2 H₁_next H₂_next *ᵥ x)

/-- Definitional formula for `qStoppingCond`. -/
theorem qStoppingCond_def {n m₁ m₂ p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (C : Matrix p n ℝ)
    (H₁_curr H₂_curr H₁_next H₂_next : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qStoppingCond C H₁_curr H₂_curr H₁_next H₂_next =
      ∀ x : n → ℝ, x ≠ 0 →
        x ⬝ᵥ (qEvalMat H₂_next (qGain1 H₁_next H₂_next) (qGain2 H₁_next H₂_next) *ᵥ x) -
            x ⬝ᵥ (qEvalMat H₂_curr (qGain1 H₁_curr H₂_curr) (qGain2 H₁_curr H₂_curr) *ᵥ x) <
          (C *ᵥ x) ⬝ᵥ (C *ᵥ x) +
            (qGain2 H₁_next H₂_next *ᵥ x) ⬝ᵥ (qGain2 H₁_next H₂_next *ᵥ x) := rfl

/-- Characterization of `qStoppingCond` in terms of `qFuncFromMat` and `stageCost2` on any
probability space (`L592`). -/
theorem qStoppingCond_iff_qFuncFromMat {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Matrix p n ℝ)
    (H₁_curr H₂_curr H₁_next H₂_next : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qStoppingCond C H₁_curr H₂_curr H₁_next H₂_next ↔
      ∀ x : n → ℝ, x ≠ 0 →
        qFuncFromMat μ H₂_next (fun _ ↦ x) (fun _ ↦ qGain2 H₁_next H₂_next *ᵥ x)
            (fun _ ↦ qGain1 H₁_next H₂_next *ᵥ x) -
          qFuncFromMat μ H₂_curr (fun _ ↦ x) (fun _ ↦ qGain2 H₁_curr H₂_curr *ᵥ x)
            (fun _ ↦ qGain1 H₁_curr H₂_curr *ᵥ x) <
        stageCost2 μ C (fun _ ↦ x) (fun _ ↦ qGain2 H₁_next H₂_next *ᵥ x)
          (fun _ ↦ qGain1 H₁_next H₂_next *ᵥ x) := by
  rw [qStoppingCond_def]
  refine forall_congr' fun x ↦ imp_congr Iff.rfl ?_
  rw [qFuncFromMat_feedback_eq, qFuncFromMat_feedback_eq, stageCost2_def]
  simp only [integral_const, probReal_univ, one_smul]

/-- Printed variant `\eqref{stable-stopping}` (`L879`) of the termination condition, which
subtracts $Q_1^{(i)}(x, u^{(i)}, v^{(i)})$ in place of $Q_2^{(i)}(x, u^{(i)}, v^{(i)})$. -/
def qStoppingCondPrinted {n m₁ m₂ p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (C : Matrix p n ℝ)
    (H₁_curr H₂_curr H₁_next H₂_next : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Prop :=
  ∀ x : n → ℝ, x ≠ 0 →
    x ⬝ᵥ (qEvalMat H₂_next (qGain1 H₁_next H₂_next) (qGain2 H₁_next H₂_next) *ᵥ x) -
        x ⬝ᵥ (qEvalMat H₁_curr (qGain1 H₁_curr H₂_curr) (qGain2 H₁_curr H₂_curr) *ᵥ x) <
      (C *ᵥ x) ⬝ᵥ (C *ᵥ x) +
        (qGain2 H₁_next H₂_next *ᵥ x) ⬝ᵥ (qGain2 H₁_next H₂_next *ᵥ x)

/-- Definitional formula for `qStoppingCondPrinted`. -/
theorem qStoppingCondPrinted_def {n m₁ m₂ p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (C : Matrix p n ℝ)
    (H₁_curr H₂_curr H₁_next H₂_next : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qStoppingCondPrinted C H₁_curr H₂_curr H₁_next H₂_next =
      ∀ x : n → ℝ, x ≠ 0 →
        x ⬝ᵥ (qEvalMat H₂_next (qGain1 H₁_next H₂_next) (qGain2 H₁_next H₂_next) *ᵥ x) -
            x ⬝ᵥ (qEvalMat H₁_curr (qGain1 H₁_curr H₂_curr) (qGain2 H₁_curr H₂_curr) *ᵥ x) <
          (C *ᵥ x) ⬝ᵥ (C *ᵥ x) +
            (qGain2 H₁_next H₂_next *ᵥ x) ⬝ᵥ (qGain2 H₁_next H₂_next *ᵥ x) := rfl

/-- Characterization of `qStoppingCondPrinted` in terms of `qFuncFromMat` and `stageCost2` on
any probability space (`\eqref{stable-stopping}`, `L879`). -/
theorem qStoppingCondPrinted_iff_qFuncFromMat {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Matrix p n ℝ)
    (H₁_curr H₂_curr H₁_next H₂_next : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qStoppingCondPrinted C H₁_curr H₂_curr H₁_next H₂_next ↔
      ∀ x : n → ℝ, x ≠ 0 →
        qFuncFromMat μ H₂_next (fun _ ↦ x) (fun _ ↦ qGain2 H₁_next H₂_next *ᵥ x)
            (fun _ ↦ qGain1 H₁_next H₂_next *ᵥ x) -
          qFuncFromMat μ H₁_curr (fun _ ↦ x) (fun _ ↦ qGain2 H₁_curr H₂_curr *ᵥ x)
            (fun _ ↦ qGain1 H₁_curr H₂_curr *ᵥ x) <
        stageCost2 μ C (fun _ ↦ x) (fun _ ↦ qGain2 H₁_next H₂_next *ᵥ x)
          (fun _ ↦ qGain1 H₁_next H₂_next *ᵥ x) := by
  rw [qStoppingCondPrinted_def]
  refine forall_congr' fun x ↦ imp_congr Iff.rfl ?_
  rw [qFuncFromMat_feedback_eq, qFuncFromMat_feedback_eq, stageCost2_def]
  simp only [integral_const, probReal_univ, one_smul]

end Algorithm1

end Papers.arxiv_2311_14992
