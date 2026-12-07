module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuesheng Xu,
   "Successive Affine Learning for Deep Neural Networks",
   arXiv:2305.07996 (v2), https://arxiv.org/abs/2305.07996. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Deep Neural Networks, $L_2(\mathbb{D}, \mathbb{R}^t)$, and Multi-Grade Deep Learning

This module formalizes the foundational neural network architectures, vector-valued $L_2$ Hilbert
spaces, and single-grade and multi-grade deep learning optimization formulations from Section 2 of
Yuesheng Xu, *"Successive Affine Learning for Deep Neural Networks"* (`arXiv:2305.07996v2`):

1. **Vector-valued activations, affine layers, consecutive composition, and DNNs**:
   `Euclid`, `vecAct`, `affineMap`, `consecutiveComp`, `dnnHiddenLayer`, `dnnEval`, `dnnRec`, and
   their equivalence `dnnEval_eq_dnnRec`.
2. **Vector-valued $L_2(\mathbb{D}, \mathbb{R}^t)$ space and single-grade / multi-grade models**:
   `DomainL2` with its coordinatewise inner product and norm identities
   (`inner_domainL2_eq_sum_integral`, `norm_sq_domainL2_eq_sum_integral`), single-grade discrete
   and continuous learning objectives (`discreteSingleGradeObj`, `contSingleGradeObj`,
   `dnnHypothesisSet`), and the $l$-grade multi-grade deep learning (MGDL) model (`MGDLGradeStep`,
   `mgdlApproxSet`, `mgdlSuperposition`, `mgdl_error_telescoping`).

## Source correspondence

- Section 2 (`\label{Approximation-by-Neural-Networks}`, lines 171--321) & Figure 3.1 (`SAL.pdf`,
  line 335):
  - `\eqref{activationF}` (line 182): `vecAct`, `vecAct_apply`, `vecAct_zero_of_map_zero`,
    `continuous_vecAct`, `measurable_vecAct`, `norm_vecAct_le_of_coord_bound`
  - Affine layer $\mathbf{x} \mapsto \mathbf{W}\mathbf{x} + \mathbf{b}$ (line 197): `affineMap`,
    `affineMap_apply`, `continuous_affineMap`, `measurable_affineMap`, `norm_affineMap_le`
  - `\eqref{consecutive_composition}` (line 187): `consecutiveComp`, `consecutiveComp_zero`,
    `consecutiveComp_succ`
  - `\eqref{DNN}`, `\eqref{Step1}`, `\eqref{Recursion}` (lines 194--206): `dnnHiddenLayer`,
    `dnnEval`, `dnnRec`, `dnnEval_eq_dnnRec`
  - `\eqref{Basic-Min-Problem}` (line 226): `discreteSingleGradeObj`
  - $L_2(\mathbb{D}, \mathbb{R}^t)$ inner product & norm (lines 233--245): `DomainL2`,
    `inner_domainL2_eq_sum_integral`, `norm_sq_domainL2_eq_sum_integral`,
    `memLp_domainL2_of_bounded_measurable`
  - `\eqref{Basic-Min-Problem-cont}` (line 248): `dnnHypothesisSet`, `contSingleGradeObj`
  - `\eqref{error1-G}`--`\eqref{Final-NN}` (lines 255--311): `MGDLGradeStep`, `MGDLGradeStep.eval`,
    `mgdlApproxSet`, `mgdlSuperposition`, `mgdl_error_telescoping`

## Formalization Notes

None in this module; see `Papers/arxiv_2305_07996/Analysis.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_07996

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Matrix

/-! ### Euclidean vectors, componentwise activations, and consecutive compositions -/

/-- Canonical $d$-dimensional real Euclidean space $\mathbb{R}^d$ equipped with the $\ell_2$ inner
product and norm. -/
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Componentwise vector-valued activation $\sigma(\mathbf{x}) := [\sigma(x_1), \dots,
\sigma(x_d)]^\top$ on $\mathbb{R}^d$. -/
noncomputable def vecAct {d : ℕ} (σ : ℝ → ℝ) (x : Euclid d) : Euclid d :=
  WithLp.toLp 2 (fun i ↦ σ (x.ofLp i))

/-- Definitional equation for `vecAct`. -/
theorem vecAct_def {d : ℕ} (σ : ℝ → ℝ) (x : Euclid d) :
    vecAct σ x = WithLp.toLp 2 (fun i ↦ σ (x.ofLp i)) := by rfl

/-- Coordinate evaluation of `vecAct`. -/
@[simp, grind =]
theorem vecAct_apply {d : ℕ} (σ : ℝ → ℝ) (x : Euclid d) (i : Fin d) :
    (vecAct σ x).ofLp i = σ (x.ofLp i) := by rfl

/-- If $\sigma(0) = 0$, then the componentwise activation maps $\mathbf{0} \in \mathbb{R}^d$ to
$\mathbf{0}$. -/
theorem vecAct_zero_of_map_zero {σ : ℝ → ℝ} (h0 : σ 0 = 0) (d : ℕ) :
    vecAct σ (0 : Euclid d) = 0 := by
  ext i
  simp [h0]

/-- Componentwise application of a continuous scalar function is continuous on $\mathbb{R}^d$. -/
theorem continuous_vecAct {σ : ℝ → ℝ} (hσ : Continuous σ) (d : ℕ) :
    Continuous (vecAct (d := d) σ) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦ hσ.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))

/-- Componentwise application of a Borel-measurable scalar function is measurable on
$\mathbb{R}^d$. -/
theorem measurable_vecAct {σ : ℝ → ℝ} (hσ : Measurable σ) (d : ℕ) :
    Measurable (vecAct (d := d) σ) :=
  (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
    (measurable_pi_iff.mpr fun i ↦
      hσ.comp ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))))

/-- Euclidean norm bound on `vecAct` when $|\sigma|$ is uniformly bounded by $M \ge 0$ on the
coordinates of $\mathbf{x}$. -/
theorem norm_vecAct_le_of_coord_bound {σ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) {d : ℕ} {x : Euclid d}
    (hx : ∀ i : Fin d, |σ (x.ofLp i)| ≤ M) :
    ‖vecAct σ x‖ ≤ Real.sqrt d * M := by
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i : Fin d, ‖(vecAct σ x).ofLp i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin d, M ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Real.norm_eq_abs, vecAct_apply]
        exact sq_le_sq.mpr (by simpa [abs_abs, abs_of_nonneg hM] using hx i)
    _ = Real.sqrt (d * M ^ 2) := by simp
    _ = Real.sqrt d * M := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]

/-- Affine transformation $\mathbf{x} \mapsto \mathbf{W}\mathbf{x} + \mathbf{b}$ from
$\mathbb{R}^n$ to $\mathbb{R}^m$. -/
noncomputable def affineMap {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Euclid m)
    (x : Euclid n) : Euclid m :=
  WithLp.toLp 2 (W *ᵥ x.ofLp) + b

/-- Definitional equation for `affineMap`. -/
theorem affineMap_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Euclid m) (x : Euclid n) :
    affineMap W b x = WithLp.toLp 2 (W *ᵥ x.ofLp) + b := by rfl

/-- Coordinate evaluation of `affineMap`. -/
@[simp, grind =]
theorem affineMap_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Euclid m)
    (x : Euclid n) (i : Fin m) :
    (affineMap W b x).ofLp i = (∑ j : Fin n, W i j * x.ofLp j) + b.ofLp i := by
  simp [affineMap, Matrix.mulVec, dotProduct]

/-- Continuity of `affineMap` between finite-dimensional Euclidean spaces. -/
theorem continuous_affineMap {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Euclid m) :
    Continuous (affineMap W b) := by
  have hrow : ∀ i : Fin m, Continuous fun x : Euclid n ↦ ∑ j : Fin n, W i j * x.ofLp j := by
    intro i
    induction Finset.univ (α := Fin n) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a)).add ih
  refine Continuous.add ?_ continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi hrow)

/-- Borel measurability of `affineMap`. -/
theorem measurable_affineMap {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Euclid m) :
    Measurable (affineMap W b) :=
  (continuous_affineMap W b).measurable

/-- Entrywise $\ell_1$--$\ell_2$ Euclidean norm bound on `affineMap`. -/
theorem norm_affineMap_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Euclid m)
    (x : Euclid n) :
    ‖affineMap W b x‖ ≤
      (∑ i : Fin m, ∑ j : Fin n, |W i j|) * ‖x‖ + ‖b‖ := by
  rw [affineMap_def]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  have h1 : ‖(WithLp.toLp 2 (W *ᵥ x.ofLp) : Euclid m)‖ ≤
      ∑ i : Fin m, |(W *ᵥ x.ofLp) i| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    have hsq : ∀ s : Finset (Fin m),
        ∑ i ∈ s, ‖(W *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ i ∈ s, |(W *ᵥ x.ofLp) i|) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, Real.norm_eq_abs]
        have hsum_nn : 0 ≤ ∑ i ∈ s, |(W *ᵥ x.ofLp) i| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hpos : 0 ≤ 2 * |(W *ᵥ x.ofLp) a| * ∑ i ∈ s, |(W *ᵥ x.ofLp) i| :=
          mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hsum_nn
        linarith
    exact hsq Finset.univ
  refine h1.trans ?_
  calc
    ∑ i : Fin m, |(W *ᵥ x.ofLp) i|
      ≤ ∑ i : Fin m, ∑ j : Fin n, |W i j| * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    _ = (∑ i : Fin m, ∑ j : Fin n, |W i j|) * ‖x‖ := by
        simp_rw [← Finset.sum_mul]

/-- Consecutive composition $\bigodot_{k=1}^n f_k := f_n \circ f_{n-1} \circ \cdots \circ f_1$
of dimension-compatible maps, with $\bigodot_{k=1}^0 f_k = \mathrm{id}$. -/
def consecutiveComp {m : ℕ → ℕ}
    (f : ∀ k : ℕ, Euclid (m k) → Euclid (m (k + 1))) :
    (n : ℕ) → Euclid (m 0) → Euclid (m n)
  | 0 => id
  | n + 1 => f n ∘ consecutiveComp f n

/-- Base case $n = 0$ of consecutive composition. -/
@[simp, grind =]
theorem consecutiveComp_zero {m : ℕ → ℕ}
    (f : ∀ k : ℕ, Euclid (m k) → Euclid (m (k + 1))) (x : Euclid (m 0)) :
    consecutiveComp f 0 x = x := by rfl

/-- Recursive step of consecutive composition. -/
@[simp, grind =]
theorem consecutiveComp_succ {m : ℕ → ℕ}
    (f : ∀ k : ℕ, Euclid (m k) → Euclid (m (k + 1))) (n : ℕ) (x : Euclid (m 0)) :
    consecutiveComp f (n + 1) x = f n (consecutiveComp f n x) := by rfl

/-! ### Standard DNNs, $L_2(\mathbb{D}, \mathbb{R}^t)$, Single-Grade, and MGDL Models -/

/-- Hidden-layer composition $\bigodot_{i=1}^k \sigma(\mathbf{W}_i \cdot + \mathbf{b}_i)$ of a
deep neural network across $k$ hidden layers. -/
noncomputable def dnnHiddenLayer {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    Euclid (m 0) → Euclid (m k) :=
  consecutiveComp (fun j x ↦ vecAct σ (affineMap (W j) (b j) x)) k

/-- Definitional equation for `dnnHiddenLayer`. -/
theorem dnnHiddenLayer_def {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    dnnHiddenLayer σ W b k =
      consecutiveComp (fun j x ↦ vecAct σ (affineMap (W j) (b j) x)) k := by rfl

/-- Base case $k = 0$ of `dnnHiddenLayer`. -/
@[simp, grind =]
theorem dnnHiddenLayer_zero {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (x : Euclid (m 0)) :
    dnnHiddenLayer σ W b 0 x = x := by rfl

/-- Recursive step of `dnnHiddenLayer`. -/
@[simp, grind =]
theorem dnnHiddenLayer_succ {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (x : Euclid (m 0)) :
    dnnHiddenLayer σ W b (k + 1) x =
      vecAct σ (affineMap (W k) (b k) (dnnHiddenLayer σ W b k x)) := by rfl

/-- Standard $(n + 1)$-layer deep neural network $\mathcal{N}_{n+1}(\mathbf{x}) :=
\mathbf{W}_{n+1} \bigodot_{i=1}^n \sigma(\mathbf{W}_i \cdot + \mathbf{b}_i)(\mathbf{x}) +
\mathbf{b}_{n+1}$ with $n$ hidden layers and one linear output layer. -/
noncomputable def dnnEval {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (n : ℕ) (x : Euclid (m 0)) :
    Euclid (m (n + 1)) :=
  affineMap (W n) (b n) (dnnHiddenLayer σ W b n x)

/-- Definitional equation for `dnnEval`. -/
theorem dnnEval_def {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (n : ℕ) (x : Euclid (m 0)) :
    dnnEval σ W b n x = affineMap (W n) (b n) (dnnHiddenLayer σ W b n x) := by rfl

/-- Recursive formulation of an $(n + 1)$-layer deep neural network, applying $\sigma$ after each
hidden affine layer $1, \dots, n$ and the identity map at the output layer $n + 1$. -/
noncomputable def dnnRec {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    (n : ℕ) → Euclid (m 0) → Euclid (m (n + 1))
  | 0 => fun x ↦ affineMap (W 0) (b 0) x
  | n + 1 => fun x ↦
      affineMap (W (n + 1)) (b (n + 1)) (vecAct σ (dnnRec σ W b n x))

/-- Base case $n = 0$ of `dnnRec`. -/
@[simp, grind =]
theorem dnnRec_zero {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (x : Euclid (m 0)) :
    dnnRec σ W b 0 x = affineMap (W 0) (b 0) x := by rfl

/-- Recursive step of `dnnRec`. -/
@[simp, grind =]
theorem dnnRec_succ {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (n : ℕ) (x : Euclid (m 0)) :
    dnnRec σ W b (n + 1) x =
      affineMap (W (n + 1)) (b (n + 1)) (vecAct σ (dnnRec σ W b n x)) := by rfl

/-- Equivalence of the closed-form consecutive-composition DNN `dnnEval` and the recursive DNN
`dnnRec` for every depth $n$ and input $\mathbf{x}$. -/
theorem dnnEval_eq_dnnRec {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (n : ℕ) (x : Euclid (m 0)) :
    dnnEval σ W b n x = dnnRec σ W b n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dnnEval, dnnHiddenLayer_succ, dnnRec, ← ih]

/-- Discrete single-grade empirical least-squares objective
$\sum_{k=0}^{N-1} \|\mathcal{N}_{n+1}(\mathbf{x}_k) - \mathbf{y}_k\|_{\ell_2}^2$ on $N$ sample
pairs $\{(\mathbf{x}_k, \mathbf{y}_k)\}_{k=0}^{N-1}$. -/
noncomputable def discreteSingleGradeObj {N : ℕ} {m : ℕ → ℕ} (n : ℕ) (σ : ℝ → ℝ)
    (xData : Fin N → Euclid (m 0)) (yData : Fin N → Euclid (m (n + 1)))
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) : ℝ :=
  ∑ k : Fin N, ‖dnnEval σ W b n (xData k) - yData k‖ ^ 2

/-- Definitional equation for `discreteSingleGradeObj`. -/
theorem discreteSingleGradeObj_def {N : ℕ} {m : ℕ → ℕ} (n : ℕ) (σ : ℝ → ℝ)
    (xData : Fin N → Euclid (m 0)) (yData : Fin N → Euclid (m (n + 1)))
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    discreteSingleGradeObj n σ xData yData W b =
      ∑ k : Fin N, ‖dnnEval σ W b n (xData k) - yData k‖ ^ 2 := by rfl

/-- Hilbert space $L_2(\mathbb{D}, \mathbb{R}^t)$ of square-integrable vector-valued functions
on a domain $\mathbb{D} \subseteq \mathbb{R}^s$ with respect to restricted Lebesgue measure. -/
noncomputable abbrev DomainL2 (s t : ℕ) (𝔻 : Set (Euclid s)) :=
  MeasureTheory.Lp (Euclid t) 2 (volume.restrict 𝔻)

/-- Coordinatewise integral-sum formula $\langle \mathbf{f}, \mathbf{g} \rangle =
\sum_{j=1}^t \int_{\mathbb{D}} f_j(\mathbf{x}) g_j(\mathbf{x})\,d\mathbf{x}$ for the inner product
of $L_2(\mathbb{D}, \mathbb{R}^t)$. -/
theorem inner_domainL2_eq_sum_integral {s t : ℕ} {𝔻 : Set (Euclid s)}
    (f g : DomainL2 s t 𝔻) :
    inner ℝ f g =
      ∑ j : Fin t, ∫ x in 𝔻, ((f : Euclid s → Euclid t) x).ofLp j *
        ((g : Euclid s → Euclid t) x).ofLp j := by
  rw [L2.inner_def]
  have hpt : (fun x : Euclid s ↦ inner ℝ ((f : Euclid s → Euclid t) x)
      ((g : Euclid s → Euclid t) x)) =
      fun x : Euclid s ↦ ∑ j : Fin t, ((f : Euclid s → Euclid t) x).ofLp j *
        ((g : Euclid s → Euclid t) x).ofLp j := by
    funext x
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hpt, integral_finsetSum]
  intro j _
  have hcoord : ∀ h : DomainL2 s t 𝔻,
      MemLp (fun x : Euclid s ↦ ((h : Euclid s → Euclid t) x).ofLp j) 2
        (volume.restrict 𝔻) := fun h ↦ by
    refine (Lp.memLp h).of_le_mul (c := 1) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin t ↦ ℝ) j).comp_aestronglyMeasurable
        (Lp.memLp h).aestronglyMeasurable
    · rw [one_mul, Real.norm_eq_abs]
      exact PiLp.norm_apply_le (h x) j
  exact (hcoord f).integrable_mul (hcoord g)

/-- Coordinatewise $L_2$-norm-squared sum formula $\|\mathbf{g}\|^2 =
\sum_{j=1}^t \int_{\mathbb{D}} g_j(\mathbf{x})^2\,d\mathbf{x}$ on $L_2(\mathbb{D}, \mathbb{R}^t)$.
-/
theorem norm_sq_domainL2_eq_sum_integral {s t : ℕ} {𝔻 : Set (Euclid s)}
    (g : DomainL2 s t 𝔻) :
    ‖g‖ ^ 2 = ∑ j : Fin t, ∫ x in 𝔻, (((g : Euclid s → Euclid t) x).ofLp j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_domainL2_eq_sum_integral]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [sq]

/-- Any Borel-measurable function $\mathbf{g} : \mathbb{R}^s \to \mathbb{R}^t$ that is uniformly
bounded on a bounded measurable domain $\mathbb{D} \subseteq \mathbb{R}^s$ belongs to
$L_2(\mathbb{D}, \mathbb{R}^t)$. -/
theorem memLp_domainL2_of_bounded_measurable {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {g : Euclid s → Euclid t} (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ x ∈ 𝔻, ‖g x‖ ≤ C) :
    MemLp g 2 (volume.restrict 𝔻) := by
  have hfin : (volume.restrict 𝔻) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact h𝔻_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict 𝔻) := ⟨hfin⟩
  refine MemLp.of_bound hg_meas.aestronglyMeasurable (max C 0) ?_
  rw [ae_restrict_iff' h𝔻_meas]
  exact Eventually.of_forall fun x hx ↦ (hg_bdd x hx).trans (le_max_left C 0)

/-- The non-convex hypothesis set $\Omega_{n+1} \subseteq L_2(\mathbb{D}, \mathbb{R}^t)$ of all
square-integrable $(n + 1)$-layer deep neural networks from $\mathbb{R}^s$ to $\mathbb{R}^t$. -/
def dnnHypothesisSet {s t : ℕ} (𝔻 : Set (Euclid s)) (σ : ℝ → ℝ) (n : ℕ) :
    Set (DomainL2 s t 𝔻) :=
  {g | ∃ (m : ℕ → ℕ) (hm0 : m 0 = s) (hmLast : m (n + 1) = t)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))),
    ∀ᵐ x ∂(volume.restrict 𝔻),
      (g : Euclid s → Euclid t) x =
        WithLp.toLp 2 (fun i : Fin t ↦
          (dnnEval σ W b n (WithLp.toLp 2 fun j : Fin (m 0) ↦ x.ofLp (Fin.cast hm0 j))).ofLp
            (Fin.cast hmLast.symm i))}

/-- Membership characterization for `dnnHypothesisSet`. -/
theorem mem_dnnHypothesisSet_iff {s t : ℕ} {𝔻 : Set (Euclid s)} {σ : ℝ → ℝ} {n : ℕ}
    {g : DomainL2 s t 𝔻} :
    g ∈ dnnHypothesisSet 𝔻 σ n ↔
      ∃ (m : ℕ → ℕ) (hm0 : m 0 = s) (hmLast : m (n + 1) = t)
        (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
        (b : ∀ k : ℕ, Euclid (m (k + 1))),
        ∀ᵐ x ∂(volume.restrict 𝔻),
          (g : Euclid s → Euclid t) x =
            WithLp.toLp 2 (fun i : Fin t ↦
              (dnnEval σ W b n (WithLp.toLp 2 fun j : Fin (m 0) ↦ x.ofLp (Fin.cast hm0 j))).ofLp
                (Fin.cast hmLast.symm i)) := by rfl

/-- Continuous single-grade least-squares objective
$\|\mathbf{f} - \mathbf{g}\|_{L_2(\mathbb{D}, \mathbb{R}^t)}^2$. -/
noncomputable def contSingleGradeObj {s t : ℕ} {𝔻 : Set (Euclid s)}
    (f g : DomainL2 s t 𝔻) : ℝ :=
  ‖f - g‖ ^ 2

/-- Definitional equation for `contSingleGradeObj`. -/
theorem contSingleGradeObj_def {s t : ℕ} {𝔻 : Set (Euclid s)} (f g : DomainL2 s t 𝔻) :
    contSingleGradeObj f g = ‖f - g‖ ^ 2 := by rfl

/-- Shallow neural network parameters for a single grade of the multi-grade deep learning (MGDL)
model, mapping $\mathbb{R}^{d_{\mathrm{in}}}$ to $\mathbb{R}^{d_{\mathrm{out}}}$. -/
@[ext]
structure MGDLGradeStep (din dout : ℕ) where
  /-- Number of hidden layers in this grade's shallow network. -/
  depth : ℕ
  /-- Layer widths for this grade's shallow network. -/
  widths : ℕ → ℕ
  /-- Input width matches `din`. -/
  width_zero : widths 0 = din
  /-- Output width matches `dout`. -/
  width_last : widths (depth + 1) = dout
  /-- Weight matrices of this grade's shallow network. -/
  weights : ∀ k : ℕ, Matrix (Fin (widths (k + 1))) (Fin (widths k)) ℝ
  /-- Bias vectors of this grade's shallow network. -/
  biases : ∀ k : ℕ, Euclid (widths (k + 1))

/-- Pointwise evaluation of a single MGDL grade network on $\mathbb{R}^{d_{\mathrm{in}}}$. -/
noncomputable def MGDLGradeStep.eval {din dout : ℕ} (σ : ℝ → ℝ)
    (step : MGDLGradeStep din dout) (x : Euclid din) : Euclid dout :=
  WithLp.toLp 2 fun i : Fin dout ↦
    (dnnEval σ step.weights step.biases step.depth
      (WithLp.toLp 2 fun j : Fin (step.widths 0) ↦ x.ofLp (Fin.cast step.width_zero j))).ofLp
      (Fin.cast step.width_last.symm i)

/-- Definitional equation for `MGDLGradeStep.eval`. -/
theorem MGDLGradeStep.eval_def {din dout : ℕ} (σ : ℝ → ℝ)
    (step : MGDLGradeStep din dout) (x : Euclid din) :
    step.eval σ x =
      WithLp.toLp 2 fun i : Fin dout ↦
        (dnnEval σ step.weights step.biases step.depth
          (WithLp.toLp 2 fun j : Fin (step.widths 0) ↦ x.ofLp (Fin.cast step.width_zero j))).ofLp
          (Fin.cast step.width_last.symm i) := by rfl

/-- The MGDL approximation set $\Omega_{i+1} \subseteq L_2(\mathbb{D}, \mathbb{R}^t)$ at grade
$i + 1$, consisting of shallow networks of hidden depth `kNext` stacked on top of the fixed
previous-grade composite network `prevFeature`. -/
def mgdlApproxSet {s t : ℕ} (𝔻 : Set (Euclid s)) (σ : ℝ → ℝ) (kNext : ℕ)
    (prevFeature : Euclid s → Euclid t) : Set (DomainL2 s t 𝔻) :=
  {g | ∃ step : MGDLGradeStep t t,
    step.depth = kNext ∧
    ∀ᵐ x ∂(volume.restrict 𝔻),
      (g : Euclid s → Euclid t) x = step.eval σ (prevFeature x)}

/-- Membership characterization for `mgdlApproxSet`. -/
theorem mem_mgdlApproxSet_iff {s t : ℕ} {𝔻 : Set (Euclid s)} {σ : ℝ → ℝ} {kNext : ℕ}
    {prevFeature : Euclid s → Euclid t} {g : DomainL2 s t 𝔻} :
    g ∈ mgdlApproxSet 𝔻 σ kNext prevFeature ↔
      ∃ step : MGDLGradeStep t t,
        step.depth = kNext ∧
        ∀ᵐ x ∂(volume.restrict 𝔻),
          (g : Euclid s → Euclid t) x = step.eval σ (prevFeature x) := by rfl

/-- Superposition $\overline{\mathbf{f}}_l := \sum_{i=1}^l \mathbf{f}_i$ of $l$ grade
approximations in $L_2(\mathbb{D}, \mathbb{R}^t)$. -/
noncomputable def mgdlSuperposition {s t : ℕ} {𝔻 : Set (Euclid s)}
    (fGrade : ℕ → DomainL2 s t 𝔻) (l : ℕ) : DomainL2 s t 𝔻 :=
  ∑ i ∈ Finset.range l, fGrade (i + 1)

/-- Definitional equation for `mgdlSuperposition`. -/
theorem mgdlSuperposition_def {s t : ℕ} {𝔻 : Set (Euclid s)}
    (fGrade : ℕ → DomainL2 s t 𝔻) (l : ℕ) :
    mgdlSuperposition fGrade l = ∑ i ∈ Finset.range l, fGrade (i + 1) := by rfl

/-- Base case $l = 0$ of `mgdlSuperposition`. -/
@[simp, grind =]
theorem mgdlSuperposition_zero {s t : ℕ} {𝔻 : Set (Euclid s)}
    (fGrade : ℕ → DomainL2 s t 𝔻) :
    mgdlSuperposition fGrade 0 = 0 := by
  simp [mgdlSuperposition]

/-- Recursive step of `mgdlSuperposition`. -/
@[simp, grind =]
theorem mgdlSuperposition_succ {s t : ℕ} {𝔻 : Set (Euclid s)}
    (fGrade : ℕ → DomainL2 s t 𝔻) (l : ℕ) :
    mgdlSuperposition fGrade (l + 1) = mgdlSuperposition fGrade l + fGrade (l + 1) := by
  simp [mgdlSuperposition, Finset.sum_range_succ]

/-- Telescoping error identity $\mathbf{e}_l^* = \mathbf{f} - \overline{\mathbf{f}}_l$ for any
MGDL residual recursion $\mathbf{e}_0^* = \mathbf{f}$ and
$\mathbf{e}_{i+1}^* = \mathbf{e}_i^* - \mathbf{f}_{i+1}$. -/
theorem mgdl_error_telescoping {s t : ℕ} {𝔻 : Set (Euclid s)}
    (f : DomainL2 s t 𝔻) (fGrade eStar : ℕ → DomainL2 s t 𝔻)
    (he0 : eStar 0 = f) (heSucc : ∀ i : ℕ, eStar (i + 1) = eStar i - fGrade (i + 1))
    (l : ℕ) :
    eStar l = f - mgdlSuperposition fGrade l := by
  induction l with
  | zero =>
    simp [he0]
  | succ l ih =>
    rw [heSucc l, ih, mgdlSuperposition_succ, sub_add_eq_sub_sub]

end Papers.arxiv_2305_07996
