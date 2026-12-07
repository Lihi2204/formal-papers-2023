module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Core Definitions for High-Dimensional Bingham Distributions

Canonical definitions for the Bingham distribution on the unit sphere $\mathcal{S}^{d-1}$ with
respect to the normalized surface measure `TauCeti.Probability.uniformSphereMeasure`, its
normalizing constant $\Psi_d(\Sigma)$, one-part zonal polynomials $C_{(k)}(\Sigma)$, symmetric
matrix Riesz gradient $\nabla$, remainder series $R_m(\Sigma)$ and $\nabla R_m(\Sigma)$, and
asymptotic constants $\gamma_1, \gamma_2, \gamma_3$.

## Main declarations

- `UnitSphere`: the unit sphere $\mathcal{S}^{d-1} \subset \mathbb{R}^d$.
- `quadForm`: the quadratic form $x' S x$ on $\mathbb{R}^d$, bridged to `Matrix.toEuclideanLin`.
- `binghamNormalizingConst`:
  $\Psi_d(\Sigma) = \int_{\mathcal{S}^{d-1}} \exp(x'\Sigma x)\,\mathrm{d}x$.
- `binghamPdf` and `binghamMeasure`: Bingham probability density and distribution on
  $\mathcal{S}^{d-1}$ with respect to `TauCeti.Probability.uniformSphereMeasure`.
- `risingFactorial`: the rising factorial $(a)_k = a(a+1)\cdots(a+k-1)$.
- `zonalPolyOnePart`: zonal polynomial $C_{(k)}(\Sigma)$ indexed by the one-part partition $(k)$,
  together with its degree-$k$ homogeneity (`zonalPolyOnePart_smul`).
- `binghamTailRemainder`: remainder tail $R_m(\Sigma)$ of the zonal polynomial series for
  $\Psi_d(\Sigma)$.
- `symBasis`, `symMatrixGrad`, `zonalPolyGradOnePart`, `binghamGradTailRemainder`: symmetric
  matrix gradient $\nabla f(\Sigma)$, gradient $\nabla C_{(k)}(\Sigma)$ (homogeneous of degree
  $k - 1$), and remainder $\nabla R_m(\Sigma)$.
- `gamma1`, `gamma2`, `gamma3`: universal and growth-rate constants in the remainder bounds.

## Source correspondence

- `main.tex` (`arXiv:2303.10290` v1), Sections 1–3:
  `\label{eq_Bingham_pdf}`, `\label{eq_constants}`.

## Formalization notes

None in this module; see `Papers/arxiv_2303_10290/README.md` (`## Formalization Notes`) for
discrepancies in later displays.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2303_10290

/-- The unit sphere $\mathcal{S}^{d-1} = \{x \in \mathbb{R}^d : \|x\|_2 = 1\}$ centered at the
origin in $d$-dimensional Euclidean space. -/
abbrev UnitSphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The quadratic form $x' S x = \sum_{i,j} x_i S_{i,j} x_j$ for
$x \in \mathbb{R}^d$ and $S \in \mathbb{R}^{d \times d}$. -/
noncomputable def quadForm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  star x.ofLp ⬝ᵥ (S *ᵥ x.ofLp)

/-- Evaluation formula for `quadForm`. -/
@[simp]
theorem quadForm_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm S x = ∑ i : Fin d, ∑ j : Fin d, x.ofLp i * S i j * x.ofLp j := by
  rw [quadForm]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Inner-product representation of `quadForm`: $x' S x = \langle x, Sx\rangle$. -/
theorem quadForm_eq_inner_toEuclideanLin {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm S x = ⟪x, Matrix.toEuclideanLin S x⟫_ℝ := by
  rw [quadForm_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The normalizing constant $\Psi_d(S) = \int_{\mathcal{S}^{d-1}} \exp(x' S x)\,\mathrm{d}x$
of the Bingham distribution on $\mathcal{S}^{d-1}$ with respect to the normalized uniform
surface measure. -/
noncomputable def binghamNormalizingConst (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ x : UnitSphere d, Real.exp (quadForm S x.1) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

/-- Definition lemma for `binghamNormalizingConst`. -/
theorem binghamNormalizingConst_def (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    binghamNormalizingConst d S =
      ∫ x : UnitSphere d, Real.exp (quadForm S x.1)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rw [binghamNormalizingConst]

/-- The Bingham probability density function
$\phi(x; S) = [\Psi_d(S)]^{-1} \exp(x' S x)$ on $\mathcal{S}^{d-1}$. -/
noncomputable def binghamPdf (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (x : UnitSphere d) : ℝ :=
  (binghamNormalizingConst d S)⁻¹ * Real.exp (quadForm S x.1)

/-- Evaluation formula for `binghamPdf`. -/
@[simp]
theorem binghamPdf_apply (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (x : UnitSphere d) :
    binghamPdf d S x = (binghamNormalizingConst d S)⁻¹ * Real.exp (quadForm S x.1) := by
  rw [binghamPdf]

/-- The Bingham probability distribution on $\mathcal{S}^{d-1}$ with density $\phi(x; S)$
with respect to `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def binghamMeasure (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measure (UnitSphere d) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).withDensity
    fun x ↦ ENNReal.ofReal (binghamPdf d S x)

/-- Definition lemma for `binghamMeasure`. -/
theorem binghamMeasure_def (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    binghamMeasure d S =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).withDensity
        fun x ↦ ENNReal.ofReal (binghamPdf d S x) := by
  rw [binghamMeasure]

/-- Rising factorial $(a)_k = a(a+1)\cdots(a+k-1)$ for $a \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
noncomputable def risingFactorial (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a

/-- Definition lemma for `risingFactorial`. -/
theorem risingFactorial_def (a : ℝ) (k : ℕ) :
    risingFactorial a k = (ascPochhammer ℝ k).eval a := by
  rw [risingFactorial]

@[simp]
theorem risingFactorial_zero (a : ℝ) : risingFactorial a 0 = 1 := by
  simp [risingFactorial]

theorem risingFactorial_one (a : ℝ) : risingFactorial a 1 = a := by
  simp [risingFactorial]

@[simp]
theorem risingFactorial_succ (a : ℝ) (k : ℕ) :
    risingFactorial a (k + 1) = risingFactorial a k * (a + k) := by
  simp [risingFactorial, _root_.ascPochhammer_succ_eval]

theorem risingFactorial_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < risingFactorial a k :=
  _root_.ascPochhammer_pos k a ha

/-- Finite index set of integer tuples $(i_1, \dots, i_k) \in \{0, \dots, k\}^k$ satisfying
$\sum_{j=1}^k j \, i_j = k$. -/
def partitionIndexSet (k : ℕ) : Finset (Fin k → Fin (k + 1)) :=
  Finset.univ.filter fun idx ↦ ∑ j : Fin k, (j.val + 1) * (idx j).val = k

/-- Membership characterization for `partitionIndexSet`. -/
@[simp]
theorem mem_partitionIndexSet {k : ℕ} {idx : Fin k → Fin (k + 1)} :
    idx ∈ partitionIndexSet k ↔ ∑ j : Fin k, (j.val + 1) * (idx j).val = k := by
  simp [partitionIndexSet]

/-- The zonal polynomial $C_{(k)}(S)$ corresponding to the one-part partition $(k)$,
defined by
$C_{(k)}(S) = \frac{k!}{(1/2)_k} \sum_{i_1 + 2i_2 + \cdots + k i_k = k}
\prod_{j=1}^k \frac{[\mathrm{tr}(S^j)]^{i_j}}{i_j! (2j)^{i_j}}$. -/
noncomputable def zonalPolyOnePart {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((k.factorial : ℝ) / risingFactorial (1 / 2) k) *
    ∑ idx ∈ partitionIndexSet k,
      ∏ j : Fin k,
        ((S ^ (j.val + 1)).trace ^ (idx j).val) /
          (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)

/-- Definition lemma for `zonalPolyOnePart`. -/
theorem zonalPolyOnePart_def {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyOnePart k S =
      ((k.factorial : ℝ) / risingFactorial (1 / 2) k) *
        ∑ idx ∈ partitionIndexSet k,
          ∏ j : Fin k,
            ((S ^ (j.val + 1)).trace ^ (idx j).val) /
              (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) := by
  rw [zonalPolyOnePart]

@[simp]
theorem zonalPolyOnePart_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyOnePart 0 S = 1 := by
  simp [zonalPolyOnePart, partitionIndexSet]

@[simp]
theorem zonalPolyOnePart_one {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyOnePart 1 S = S.trace := by
  rw [zonalPolyOnePart_def]
  have hset : partitionIndexSet 1 = {fun _ ↦ ⟨1, by omega⟩} := by
    ext idx
    simp only [mem_partitionIndexSet, Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul,
      Finset.mem_singleton]
    constructor
    · intro h
      ext j
      fin_cases j
      simpa using h
    · rintro rfl
      rfl
  rw [hset, Finset.sum_singleton, Fin.prod_univ_one]
  norm_num [risingFactorial_one]
  ring

theorem zonalPolyOnePart_two {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyOnePart 2 S = (1 / 3 : ℝ) * (S.trace ^ 2 + 2 * (S ^ 2).trace) := by
  rw [zonalPolyOnePart_def]
  let idxA : Fin 2 → Fin 3 := ![⟨2, by omega⟩, ⟨0, by omega⟩]
  let idxB : Fin 2 → Fin 3 := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hne : idxA ≠ idxB := by
    intro h
    have := congr_fun h 0
    simp [idxA, idxB] at this
  have hset : partitionIndexSet 2 = {idxA, idxB} := by
    ext idx
    simp only [mem_partitionIndexSet, Fin.sum_univ_two, Fin.val_zero, zero_add, one_mul,
      Fin.val_one, Nat.reduceAdd, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h0 : (idx 0).val ≤ 2 := by omega
      have h1 : (idx 1).val ≤ 1 := by omega
      interval_cases h0v : (idx 0).val <;> interval_cases h1v : (idx 1).val <;> try omega
      · right
        ext j; fin_cases j <;> simp [idxB, h0v, h1v]
      · left
        ext j; fin_cases j <;> simp [idxA, h0v, h1v]
    · rintro (rfl | rfl) <;> simp [idxA, idxB]
  rw [hset, Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
  have hrf : risingFactorial (1 / 2) 2 = 3 / 4 := by
    rw [risingFactorial_succ, risingFactorial_one]
    norm_num
  rw [hrf]
  simp [idxA, idxB, Nat.factorial]
  ring

/-- Degree-$k$ homogeneity of the one-part zonal polynomial:
$C_{(k)}(c S) = c^k C_{(k)}(S)$ for all $c \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem zonalPolyOnePart_smul {d : ℕ} (k : ℕ) (c : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyOnePart k (c • S) = c ^ k * zonalPolyOnePart k S := by
  rw [zonalPolyOnePart_def, zonalPolyOnePart_def]
  have hsum :
      (∑ idx ∈ partitionIndexSet k,
        ∏ j : Fin k,
          (((c • S) ^ (j.val + 1)).trace ^ (idx j).val) /
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) =
      c ^ k *
        ∑ idx ∈ partitionIndexSet k,
          ∏ j : Fin k,
            ((S ^ (j.val + 1)).trace ^ (idx j).val) /
              (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    have hpow : c ^ k = ∏ j : Fin k, c ^ ((j.val + 1) * (idx j).val) := by
      rw [Finset.prod_pow_eq_pow_sum, mem_partitionIndexSet.mp hidx]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, mul_pow, ← pow_mul]
    ring
  rw [hsum]
  ring

/-- The remainder tail $R_m(S) = \sum_{k=m}^\infty \frac{(1/2)_k}{(d/2)_k}
\frac{C_{(k)}(S)}{k!}$ of the zonal polynomial series for $\Psi_d(S)$. -/
noncomputable def binghamTailRemainder (d m : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑' k : ℕ,
    (risingFactorial (1 / 2) (k + m) / risingFactorial ((d : ℝ) / 2) (k + m)) *
      (zonalPolyOnePart (k + m) S / ((k + m).factorial : ℝ))

/-- Definition lemma for `binghamTailRemainder`. -/
theorem binghamTailRemainder_def (d m : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    binghamTailRemainder d m S =
      ∑' k : ℕ,
        (risingFactorial (1 / 2) (k + m) / risingFactorial ((d : ℝ) / 2) (k + m)) *
          (zonalPolyOnePart (k + m) S / ((k + m).factorial : ℝ)) := by
  rw [binghamTailRemainder]

/-- Elementary symmetric basis matrix $E_{i,j}^{\mathrm{sym}}$ with entries
$(E_{i,j}^{\mathrm{sym}})_{a,b} = \delta_{a,i}\delta_{b,j} + \delta_{a,j}\delta_{b,i}$. -/
def symBasis {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)

/-- Entrywise evaluation of `symBasis`. -/
@[simp]
theorem symBasis_apply {d : ℕ} (i j a b : Fin d) :
    symBasis i j a b = (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0) := by
  rw [symBasis, Matrix.of_apply]

theorem symBasis_isSymm {d : ℕ} (i j : Fin d) : (symBasis i j).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, symBasis_apply]
  grind

/-- The symmetric matrix gradient operator
$\nabla f(S) = \big(\tfrac{1}{2}(1 + \delta_{i,j}) \frac{\partial}{\partial s_{i,j}}
f(S)\big)$ on the space of $d \times d$ symmetric matrices, realized via directional
derivatives along `symBasis i j`. -/
noncomputable def symMatrixGrad {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * deriv (fun t : ℝ ↦ f (S + t • symBasis i j)) 0

/-- Entrywise evaluation of `symMatrixGrad`. -/
@[simp]
theorem symMatrixGrad_apply {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    symMatrixGrad f S i j = (1 / 2 : ℝ) * deriv (fun t : ℝ ↦ f (S + t • symBasis i j)) 0 := by
  rw [symMatrixGrad, Matrix.of_apply]

theorem symMatrixGrad_isSymm {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : (symMatrixGrad f S).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symMatrixGrad_apply]
  have hsym : symBasis j i = symBasis i j := by
    ext a b
    simp only [symBasis_apply]
    ring
  rw [hsym]

/-- Explicit polynomial formula for $\nabla C_{(k)}(S)$ obtained by differentiating
the power-sum representation of $C_{(k)}(S)$. -/
noncomputable def zonalPolyGradOnePart {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((k.factorial : ℝ) / risingFactorial (1 / 2) k) •
    ∑ idx ∈ partitionIndexSet k,
      ∑ l : Fin k,
        ((((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ) /
          (((idx l).val.factorial : ℝ) *
            (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)) *
          (∏ j ∈ Finset.univ.erase l,
            ((S ^ (j.val + 1)).trace ^ (idx j).val) /
              (((idx j).val.factorial : ℝ) *
                (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
          ((S ^ (l.val + 1)).trace ^ ((idx l).val - 1))) •
        (S ^ l.val)

/-- Definition lemma for `zonalPolyGradOnePart`. -/
theorem zonalPolyGradOnePart_def {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyGradOnePart k S =
      ((k.factorial : ℝ) / risingFactorial (1 / 2) k) •
        ∑ idx ∈ partitionIndexSet k,
          ∑ l : Fin k,
            ((((l.val + 1 : ℕ) : ℝ) * ((idx l).val : ℝ) /
              (((idx l).val.factorial : ℝ) *
                (2 * ((l.val + 1 : ℕ) : ℝ)) ^ (idx l).val)) *
              (∏ j ∈ Finset.univ.erase l,
                ((S ^ (j.val + 1)).trace ^ (idx j).val) /
                  (((idx j).val.factorial : ℝ) *
                    (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) *
              ((S ^ (l.val + 1)).trace ^ ((idx l).val - 1))) •
            (S ^ l.val) := by
  rw [zonalPolyGradOnePart]

@[simp]
theorem zonalPolyGradOnePart_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyGradOnePart 0 S = 0 := by
  simp [zonalPolyGradOnePart]

/-- Degree-$(k - 1)$ homogeneity of $\nabla C_{(k)}(S)$ for $k \ge 1$ (`main.tex`, line 287):
$\nabla C_{(k)}(c S) = c^{k - 1} \nabla C_{(k)}(S)$ for all $c \in \mathbb{R}$. -/
theorem zonalPolyGradOnePart_smul {d : ℕ} {k : ℕ} (hk : 1 ≤ k) (c : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyGradOnePart k (c • S) = c ^ (k - 1) • zonalPolyGradOnePart k S := by
  rw [zonalPolyGradOnePart_def, zonalPolyGradOnePart_def, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hil : (idx l).val = 0
  · simp [hil]
  have hil_pos : 1 ≤ (idx l).val := Nat.one_le_iff_ne_zero.mpr hil
  have hsum_idx : ∑ j : Fin k, (j.val + 1) * (idx j).val = k := mem_partitionIndexSet.mp hidx
  have hexp :
      (∑ j ∈ Finset.univ.erase l, (j.val + 1) * (idx j).val) +
        (l.val + 1) * ((idx l).val - 1) + l.val = k - 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ (j.val + 1) * (idx j).val)
      (Finset.mem_univ l)
    have hmul : (l.val + 1) * ((idx l).val - 1) + (l.val + 1) = (l.val + 1) * (idx l).val := by
      have hsub := Nat.mul_sub_left_distrib (l.val + 1) (idx l).val 1
      have hle := Nat.mul_le_mul_left (l.val + 1) hil_pos
      omega
    omega
  have hprod :
      (∏ j ∈ Finset.univ.erase l,
        (((c • S) ^ (j.val + 1)).trace ^ (idx j).val) /
          (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) =
      c ^ (∑ j ∈ Finset.univ.erase l, (j.val + 1) * (idx j).val) *
        ∏ j ∈ Finset.univ.erase l,
          ((S ^ (j.val + 1)).trace ^ (idx j).val) /
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, mul_pow, ← pow_mul]
    ring
  have htrace_pow :
      (((c • S) ^ (l.val + 1)).trace ^ ((idx l).val - 1)) =
        c ^ ((l.val + 1) * ((idx l).val - 1)) *
          ((S ^ (l.val + 1)).trace ^ ((idx l).val - 1)) := by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, mul_pow, ← pow_mul]
  rw [hprod, htrace_pow, smul_pow, smul_smul, smul_smul]
  congr 1
  rw [← hexp, pow_add, pow_add]
  ring

/-- The gradient remainder tail
$\nabla R_m(S) = \sum_{k=m}^\infty \frac{(1/2)_k}{(d/2)_k} \frac{\nabla C_{(k)}(S)}{k!}$
of the zonal polynomial series for $\nabla \Psi_d(S)$. -/
noncomputable def binghamGradTailRemainder (d m : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑' k : ℕ,
    ((risingFactorial (1 / 2) (k + m) / risingFactorial ((d : ℝ) / 2) (k + m)) /
      ((k + m).factorial : ℝ)) •
      zonalPolyGradOnePart (k + m) S

/-- Definition lemma for `binghamGradTailRemainder`. -/
theorem binghamGradTailRemainder_def (d m : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    binghamGradTailRemainder d m S =
      ∑' k : ℕ,
        ((risingFactorial (1 / 2) (k + m) / risingFactorial ((d : ℝ) / 2) (k + m)) /
          ((k + m).factorial : ℝ)) •
          zonalPolyGradOnePart (k + m) S := by
  rw [binghamGradTailRemainder]

/-- Universal constant $\gamma_1 = \tfrac{1}{2}(1 + \sqrt{3})$. -/
noncomputable def gamma1 : ℝ :=
  (1 + Real.sqrt 3) / 2

/-- Definition lemma for `gamma1`. -/
theorem gamma1_def : gamma1 = (1 + Real.sqrt 3) / 2 := by
  rw [gamma1]

/-- Growth-scaled constant $\gamma_2 = \gamma_0 \gamma_1$. -/
noncomputable def gamma2 (γ0 : ℝ) : ℝ :=
  γ0 * gamma1

/-- Definition lemma for `gamma2`. -/
theorem gamma2_def (γ0 : ℝ) : gamma2 γ0 = γ0 * gamma1 := by
  rw [gamma2]

/-- Universal constant $\gamma_3 = 2^{3/2} e^{1/2} / \gamma_1$. -/
noncomputable def gamma3 : ℝ :=
  2 * Real.sqrt (2 * Real.exp 1) / gamma1

/-- Definition lemma for `gamma3`. -/
theorem gamma3_def : gamma3 = 2 * Real.sqrt (2 * Real.exp 1) / gamma1 := by
  rw [gamma3]

end Papers.arxiv_2303_10290
