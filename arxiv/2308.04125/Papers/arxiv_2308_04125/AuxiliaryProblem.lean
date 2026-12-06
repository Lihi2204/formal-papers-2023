

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Ming Yan, Junjie Yu, "Sorted
   L1/L2 Minimization for Sparse Signal Recovery", arXiv:2308.04125,
   https://arxiv.org/abs/2308.04125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04125.SortedPenalty
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Auxiliary Kernel Problem, Infima Identities, and Minimizing Sequences

This module formalizes the noise-free, noisy, and auxiliary kernel optimization problems from
Sections 2 and 3 of `main.tex`, together with Lemmas 2, 3, and 4
(and their counterexample-backed errata repairs):

1. **Problem infima, solution sets, and minimizing sequences**:
   extended-real noise-free infimum `Papers.arxiv_2308_04125.noiseFreeInf` ($s^*$), noise-free
   minimizer set `Papers.arxiv_2308_04125.noiseFreeMinSet`, extended-real kernel infimum
   `Papers.arxiv_2308_04125.kernelInf` ($p^*$), kernel minimizer set
   `Papers.arxiv_2308_04125.kernelMinSet`, unconstrained noisy objective
   `Papers.arxiv_2308_04125.noisyObj`, noisy infimum `Papers.arxiv_2308_04125.noisyInf` ($F^*$),
   noisy minimizer set `Papers.arxiv_2308_04125.noisyMinSet`, and unbounded minimizing sequences
   `Papers.arxiv_2308_04125.IsUnboundedMinimizingSeq`. Using `EReal` for $s^*$ and $p^*$ prevents
   Mathlib's junk value `sInf ∅ = 0` when $A x = b$ is inconsistent or $\ker(A) = \{0\}$.
2. **Sharp kernel ratio bound & trivial zero exclusion**:
   improved lower bound $\frac{\delta}{1 - \delta} \frac{\|x\|_1}{\|x\|_2} \le R_\omega(x)$ for
   $x \ne 0$, and exclusion of $0$ from `noiseFreeMinSet` whenever $b \ne 0$.
3. **Lemma `\label{lemma: nonempty of p^*}` (`kernelInf` finiteness and attainment)**:
   counterexample showing the published claim fails when $\ker(A) = \{0\}$ (where $p^* = +\infty$
   and the kernel solution set is empty), and repaired theorem proving
   $\delta \le p^* < +\infty$ and `(Papers.arxiv_2308_04125.kernelMinSet ω A).Nonempty` whenever
   $\ker(A) \ne \{0\}$ (and in particular whenever $m < n$).
4. **Lemma `\label{s^*< p^*}` (`s^* \le p^*`)**:
   counterexample showing $s^* \le p^*$ fails when $b \notin \mathrm{range}(A)$ and
   $\ker(A) \ne \{0\}$, and repaired theorem proving `noiseFreeInf ω A b ≤ kernelInf ω A`
   whenever $b \in \mathrm{range}(A)$.
5. **Lemma `\label{thm:s^*=p^*}` ($s^* = p^*$ vs. unbounded minimizing sequences) and existence**:
   counterexample showing the equivalence fails when $b \notin \mathrm{range}(A)$ and
   $\ker(A) = \{0\}$ (where $s^* = p^* = +\infty$ yet no minimizing sequence exists), repaired
   equivalence assuming $b \in \mathrm{range}(A)$, and the resulting noise-free existence theorem
   $b \in \mathrm{range}(A) \land s^* < p^* \implies \mathrm{noiseFreeMinSet}.Nonempty$.

## Main declarations

* `Papers.arxiv_2308_04125.noiseFreeInf`, `Papers.arxiv_2308_04125.noiseFreeMinSet`,
  `Papers.arxiv_2308_04125.kernelInf`, `Papers.arxiv_2308_04125.kernelMinSet`,
  `Papers.arxiv_2308_04125.noisyObj`, `Papers.arxiv_2308_04125.noisyInf`,
  `Papers.arxiv_2308_04125.noisyMinSet`, `Papers.arxiv_2308_04125.IsUnboundedMinimizingSeq`
* `Papers.arxiv_2308_04125.mul_l1Norm_div_one_sub_mul_norm_le_sortedL1L2`,
  `Papers.arxiv_2308_04125.zero_not_mem_noiseFreeMinSet_of_ne_zero`
* `Papers.arxiv_2308_04125.not_kernelInf_lt_top_of_ker_eq_bot`,
  `Papers.arxiv_2308_04125.kernelInf_lt_top_and_kernelMinSet_nonempty`,
  `Papers.arxiv_2308_04125.kernelInf_lt_top_and_kernelMinSet_nonempty_of_lt`
* `Papers.arxiv_2308_04125.not_noiseFreeInf_le_kernelInf`,
  `Papers.arxiv_2308_04125.noiseFreeInf_le_kernelInf`
* `Papers.arxiv_2308_04125.not_noiseFreeInf_eq_kernelInf_iff_unbounded`,
  `Papers.arxiv_2308_04125.noiseFreeInf_eq_kernelInf_iff_exists_unbounded`,
  `Papers.arxiv_2308_04125.noiseFreeMinSet_nonempty_of_noiseFreeInf_lt_kernelInf`

## Source correspondence

Read against `main.tex`:

* `\eqref{noise-free problem}`, `\eqref{eq:s^*}`: `Papers.arxiv_2308_04125.noiseFreeInf`,
  `Papers.arxiv_2308_04125.noiseFreeMinSet`.
* `\eqref{noisy problem}`, `\eqref{F*<infty}`: `Papers.arxiv_2308_04125.noisyObj`,
  `Papers.arxiv_2308_04125.noisyInf`, `Papers.arxiv_2308_04125.noisyMinSet`.
* `\eqref{eq:p^*}`: `Papers.arxiv_2308_04125.kernelInf`, `Papers.arxiv_2308_04125.kernelMinSet`.
* Line 328 (zero optimality in noise-free problem):
  `Papers.arxiv_2308_04125.zero_mem_noiseFreeMinSet_zero`,
  `Papers.arxiv_2308_04125.zero_not_mem_noiseFreeMinSet_of_ne_zero`.
* `\label{lemma: nonempty of p^*}`: `Papers.arxiv_2308_04125.not_kernelInf_lt_top_of_ker_eq_bot`,
  `Papers.arxiv_2308_04125.kernelInf_lt_top_and_kernelMinSet_nonempty`,
  `Papers.arxiv_2308_04125.kernelInf_lt_top_and_kernelMinSet_nonempty_of_lt`.
* `\label{s^*< p^*}`: `Papers.arxiv_2308_04125.not_noiseFreeInf_le_kernelInf`,
  `Papers.arxiv_2308_04125.noiseFreeInf_le_kernelInf`.
* `\label{thm:s^*=p^*}`: `Papers.arxiv_2308_04125.IsUnboundedMinimizingSeq`,
  `Papers.arxiv_2308_04125.not_noiseFreeInf_eq_kernelInf_iff_unbounded`,
  `Papers.arxiv_2308_04125.noiseFreeInf_eq_kernelInf_iff_exists_unbounded`.
* Lines 586–591 (noise-free existence from $s^* < p^*$):
  `Papers.arxiv_2308_04125.noiseFreeMinSet_nonempty_of_noiseFreeInf_lt_kernelInf`.
-/

public section

namespace Papers.arxiv_2308_04125

open Filter Topology

/-! ### 1. Problem infima, solution sets, and minimizing sequences -/

section ProblemDefinitions

variable {m n : ℕ}

/-- Extended-real noise-free optimal value
$s^* = \inf \{R_\omega(x) \mid A x = b\}$ in $\mathrm{EReal}$, avoiding the real `sInf ∅ = 0`
default when $A x = b$ has no solution. -/
noncomputable def noiseFreeInf (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EReal :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ (sortedL1L2 ω x : EReal)) ''
    {x | A.toEuclideanLin x = b})

/-- Definitional equality for `SortedL1L2.noiseFreeInf`. -/
lemma noiseFreeInf_def (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    noiseFreeInf ω A b =
      sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ (sortedL1L2 ω x : EReal)) ''
        {x | A.toEuclideanLin x = b}) := by
  rw [noiseFreeInf]

/-- Set of global minimizers of the noise-free sorted $L_1 / L_2$ problem
$\min_x R_\omega(x)$ subject to $A x = b$. -/
def noiseFreeMinSet (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | A.toEuclideanLin x = b ∧ ∀ y, A.toEuclideanLin y = b → sortedL1L2 ω x ≤ sortedL1L2 ω y}

/-- Definitional equality for `SortedL1L2.noiseFreeMinSet`. -/
lemma noiseFreeMinSet_def (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    noiseFreeMinSet ω A b =
      {x | A.toEuclideanLin x = b ∧
        ∀ y, A.toEuclideanLin y = b → sortedL1L2 ω x ≤ sortedL1L2 ω y} := by
  rw [noiseFreeMinSet]

/-- Membership characterization for `SortedL1L2.noiseFreeMinSet`. -/
@[simp, grind =]
lemma mem_noiseFreeMinSet_iff {ω : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ noiseFreeMinSet ω A b ↔
      A.toEuclideanLin x = b ∧ ∀ y, A.toEuclideanLin y = b → sortedL1L2 ω x ≤ sortedL1L2 ω y := by
  rw [noiseFreeMinSet_def]
  rfl

/-- Any feasible point bounds `SortedL1L2.noiseFreeInf` from above. -/
theorem noiseFreeInf_le_of_eq {ω : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x = b) :
    noiseFreeInf ω A b ≤ (sortedL1L2 ω x : EReal) := by
  rw [noiseFreeInf_def]
  exact sInf_le ⟨x, hx, rfl⟩

/-- When $b \in \mathrm{range}(A)$, `SortedL1L2.noiseFreeInf` is strictly below $+\infty$. -/
theorem noiseFreeInf_lt_top_of_mem_range {ω : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    noiseFreeInf ω A b < ⊤ := by
  obtain ⟨x, hx⟩ := hb
  exact (noiseFreeInf_le_of_eq hx).trans_lt (EReal.coe_lt_top _)

/-- For nonnegative weights, `SortedL1L2.noiseFreeInf` is nonnegative. -/
theorem noiseFreeInf_nonneg {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    0 ≤ noiseFreeInf ω A b := by
  rw [noiseFreeInf_def]
  refine le_sInf ?_
  rintro _ ⟨x, _, rfl⟩
  exact EReal.coe_nonneg.mpr (sortedL1L2_nonneg hω x)

/-- Membership in `SortedL1L2.noiseFreeMinSet` equals attainment of `SortedL1L2.noiseFreeInf`. -/
theorem mem_noiseFreeMinSet_iff_eq_noiseFreeInf {ω : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ noiseFreeMinSet ω A b ↔
      A.toEuclideanLin x = b ∧ (sortedL1L2 ω x : EReal) = noiseFreeInf ω A b := by
  rw [mem_noiseFreeMinSet_iff]
  refine and_congr_right fun hx ↦ ⟨fun hmin ↦ ?_, fun heq y hy ↦ ?_⟩
  · refine le_antisymm ?_ (noiseFreeInf_le_of_eq hx)
    rw [noiseFreeInf_def]
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hmin y hy)
  · have hle : (sortedL1L2 ω x : EReal) ≤ (sortedL1L2 ω y : EReal) :=
      heq ▸ noiseFreeInf_le_of_eq hy
    exact EReal.coe_le_coe_iff.mp hle

/-- Extended-real auxiliary kernel infimum
$p^* = \inf \{R_\omega(v) \mid v \in \ker(A) \setminus \{0\}\}$ in $\mathrm{EReal}$. -/
noncomputable def kernelInf (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : EReal :=
  sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦ (sortedL1L2 ω v : EReal)) ''
    {v | v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0})

/-- Definitional equality for `SortedL1L2.kernelInf`. -/
lemma kernelInf_def (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelInf ω A =
      sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦ (sortedL1L2 ω v : EReal)) ''
        {v | v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0}) := by
  rw [kernelInf]

/-- Set of global minimizers of the auxiliary kernel problem on $\ker(A) \setminus \{0\}$. -/
def kernelMinSet (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0 ∧
    ∀ w ∈ LinearMap.ker A.toEuclideanLin, w ≠ 0 → sortedL1L2 ω v ≤ sortedL1L2 ω w}

/-- Definitional equality for `SortedL1L2.kernelMinSet`. -/
lemma kernelMinSet_def (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelMinSet ω A =
      {v | v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0 ∧
        ∀ w ∈ LinearMap.ker A.toEuclideanLin, w ≠ 0 → sortedL1L2 ω v ≤ sortedL1L2 ω w} := by
  rw [kernelMinSet]

/-- Membership characterization for `SortedL1L2.kernelMinSet`. -/
@[simp, grind =]
lemma mem_kernelMinSet_iff {ω : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ kernelMinSet ω A ↔
      v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0 ∧
        ∀ w ∈ LinearMap.ker A.toEuclideanLin, w ≠ 0 → sortedL1L2 ω v ≤ sortedL1L2 ω w := by
  rw [kernelMinSet_def]
  rfl

/-- Any nonzero kernel vector bounds `SortedL1L2.kernelInf` from above. -/
theorem kernelInf_le_of_mem_ker {ω : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv_ker : v ∈ LinearMap.ker A.toEuclideanLin)
    (hv_ne : v ≠ 0) :
    kernelInf ω A ≤ (sortedL1L2 ω v : EReal) := by
  rw [kernelInf_def]
  exact sInf_le ⟨v, ⟨hv_ker, hv_ne⟩, rfl⟩

/-- Membership in `SortedL1L2.kernelMinSet` equals attainment of `SortedL1L2.kernelInf`. -/
theorem mem_kernelMinSet_iff_eq_kernelInf {ω : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ kernelMinSet ω A ↔
      v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0 ∧
        (sortedL1L2 ω v : EReal) = kernelInf ω A := by
  rw [mem_kernelMinSet_iff]
  refine and_congr_right fun hv_ker ↦ and_congr_right fun hv_ne ↦ ?_
  constructor
  · intro hmin
    refine le_antisymm ?_ (kernelInf_le_of_mem_ker hv_ker hv_ne)
    rw [kernelInf_def]
    refine le_sInf ?_
    rintro _ ⟨w, ⟨hw_ker, hw_ne⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hmin w hw_ker hw_ne)
  · intro heq w hw_ker hw_ne
    have hle : (sortedL1L2 ω v : EReal) ≤ (sortedL1L2 ω w : EReal) :=
      heq ▸ kernelInf_le_of_mem_ker hw_ker hw_ne
    exact EReal.coe_le_coe_iff.mp hle

/-- Unconstrained noisy sorted $L_1 / L_2$ objective
$F(x) = \lambda R_\omega(x) + \frac{1}{2} \|A x - b\|_2^2$. -/
noncomputable def noisyObj (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * sortedL1L2 ω x + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2

/-- Definitional equality for `SortedL1L2.noisyObj`. -/
lemma noisyObj_def (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    noisyObj ω A b lam x =
      lam * sortedL1L2 ω x + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
  rw [noisyObj]

/-- Evaluation of `SortedL1L2.noisyObj` at $0$. -/
@[simp, grind =]
lemma noisyObj_zero (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    noisyObj ω A b lam 0 = (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  simp [noisyObj_def]

/-- Nonnegativity of `SortedL1L2.noisyObj` when `ω ≥ 0` and `lam ≥ 0`. -/
theorem noisyObj_nonneg {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ noisyObj ω A b lam x := by
  rw [noisyObj_def]
  exact add_nonneg (mul_nonneg hlam (sortedL1L2_nonneg hω x)) (by positivity)

/-- Optimal value $F^* = \inf_{x \in \mathbb{R}^n} F(x)$ of the noisy problem. -/
noncomputable def noisyInf (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : ℝ :=
  sInf (Set.range (noisyObj ω A b lam))

/-- Definitional equality for `SortedL1L2.noisyInf`. -/
lemma noisyInf_def (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    noisyInf ω A b lam = sInf (Set.range (noisyObj ω A b lam)) := by
  rw [noisyInf]

/-- Boundedness below of the range of `SortedL1L2.noisyObj` when `ω ≥ 0` and `lam ≥ 0`. -/
theorem bddBelow_range_noisyObj {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow (Set.range (noisyObj ω A b lam)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact noisyObj_nonneg hω A b hlam x⟩

/-- Nonnegativity of `SortedL1L2.noisyInf` when `ω ≥ 0` and `lam ≥ 0`. -/
theorem noisyInf_nonneg {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ noisyInf ω A b lam := by
  rw [noisyInf_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact noisyObj_nonneg hω A b hlam x

/-- Any vector $x \in \mathbb{R}^n$ bounds `SortedL1L2.noisyInf` from above when `ω ≥ 0` and
`lam ≥ 0`. -/
theorem noisyInf_le {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin n)) :
    noisyInf ω A b lam ≤ noisyObj ω A b lam x := by
  rw [noisyInf_def]
  exact csInf_le (bddBelow_range_noisyObj hω A b hlam) ⟨x, rfl⟩

/-- Set of global minimizers of the noisy problem. -/
def noisyMinSet (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ y, noisyObj ω A b lam x ≤ noisyObj ω A b lam y}

/-- Definitional equality for `SortedL1L2.noisyMinSet`. -/
lemma noisyMinSet_def (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    noisyMinSet ω A b lam = {x | ∀ y, noisyObj ω A b lam x ≤ noisyObj ω A b lam y} := by
  rw [noisyMinSet]

/-- Membership characterization for `SortedL1L2.noisyMinSet`. -/
@[simp, grind =]
lemma mem_noisyMinSet_iff {ω : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ noisyMinSet ω A b lam ↔ ∀ y, noisyObj ω A b lam x ≤ noisyObj ω A b lam y := by
  rw [noisyMinSet_def]
  rfl

/-- Membership in `SortedL1L2.noisyMinSet` equals attainment of `SortedL1L2.noisyInf` when
`ω ≥ 0` and `lam ≥ 0`. -/
theorem mem_noisyMinSet_iff_eq_noisyInf {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ noisyMinSet ω A b lam ↔ noisyObj ω A b lam x = noisyInf ω A b lam := by
  rw [mem_noisyMinSet_iff]
  constructor
  · intro hmin
    refine le_antisymm ?_ (noisyInf_le hω A b hlam x)
    rw [noisyInf_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact hmin y
  · intro heq y
    exact heq ▸ noisyInf_le hω A b hlam y

/-- An unbounded minimizing sequence for `SortedL1L2.noiseFreeInf`: every term satisfies
$A x_k = b$, `(sortedL1L2 ω (x k) : EReal) → noiseFreeInf ω A b`, and `‖x k‖` is unbounded
above. -/
def IsUnboundedMinimizingSeq (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ BddAbove (Set.range fun k ↦ ‖x k‖) ∧
    (∀ k, A.toEuclideanLin (x k) = b) ∧
    Tendsto (fun k ↦ (sortedL1L2 ω (x k) : EReal)) atTop (nhds (noiseFreeInf ω A b))

/-- Definitional equality for `SortedL1L2.IsUnboundedMinimizingSeq`. -/
lemma isUnboundedMinimizingSeq_def (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsUnboundedMinimizingSeq ω A b x =
      (¬ BddAbove (Set.range fun k ↦ ‖x k‖) ∧
        (∀ k, A.toEuclideanLin (x k) = b) ∧
        Tendsto (fun k ↦ (sortedL1L2 ω (x k) : EReal)) atTop (nhds (noiseFreeInf ω A b))) := by
  rw [IsUnboundedMinimizingSeq]

end ProblemDefinitions

/-! ### 2. Improved ratio lower bound and noise-free zero exclusion -/

section BoundsAndZero

/-- Tighter ratio lower bound incorporating the complementary denominator factor $1 - \delta$:
if $x \ne 0$ and $\delta \le \omega_i$ with $0 \le \delta$, then
$(\delta / (1 - \delta)) (\|x\|_1 / \|x\|_2) \le R_\omega(x)$. -/
theorem mul_l1Norm_div_one_sub_mul_norm_le_sortedL1L2 {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ : ℝ} (hδ : 0 ≤ δ) (hωδ : ∀ i, δ ≤ ω i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (δ / (1 - δ)) * (x.l1Norm / ‖x‖) ≤ sortedL1L2 ω x := by
  have hδ1 : δ < 1 := lt_of_le_of_lt (hωδ ⟨0, hω.dim_pos⟩) hω.zero_lt_one
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnum : δ * x.l1Norm ≤ sortedNumerator ω x := by
    rw [← sum_sortedAbs x, Finset.mul_sum, sortedNumerator_def]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hωδ k) (sortedAbs_nonneg x k)
  have hden : sortedDenom ω x ≤ (1 - δ) * ‖x‖ := by
    rw [sortedDenom_def]
    have hsum : ∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2 ≤ ((1 - δ) * ‖x‖) ^ 2 := by
      rw [mul_pow, ← sum_sortedAbs_sq x, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsq : (1 - ω k) ^ 2 ≤ (1 - δ) ^ 2 := by
        have h0 : 0 ≤ 1 - ω k := sub_nonneg.mpr (hω.le_one k)
        have hle : 1 - ω k ≤ 1 - δ := sub_le_sub_left (hωδ k) 1
        exact sq_le_sq' (by linarith) hle
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc
      Real.sqrt (∑ k : Fin n, (1 - ω k) ^ 2 * sortedAbs x k ^ 2)
          ≤ Real.sqrt (((1 - δ) * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = (1 - δ) * ‖x‖ := Real.sqrt_sq (mul_nonneg h1δ_pos.le (norm_nonneg x))
  have hden_pos : 0 < sortedDenom ω x := sortedDenom_pos_of_ne_zero hω hx
  rw [sortedL1L2_eq_div ω hx]
  calc
    (δ / (1 - δ)) * (x.l1Norm / ‖x‖) = (δ * x.l1Norm) / ((1 - δ) * ‖x‖) := by
      rw [div_mul_div_comm]
    _ ≤ (δ * x.l1Norm) / sortedDenom ω x :=
      div_le_div_of_nonneg_left (mul_nonneg hδ (EuclideanSpace.l1Norm_nonneg x)) hden_pos hden
    _ ≤ sortedNumerator ω x / sortedDenom ω x :=
      div_le_div_of_nonneg_right hnum hden_pos.le

/-- When $b = 0$ and $\omega \ge 0$, $0$ is a global minimizer of the noise-free problem. -/
theorem zero_mem_noiseFreeMinSet_zero {m n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ noiseFreeMinSet ω A 0 := by
  rw [mem_noiseFreeMinSet_iff]
  exact ⟨map_zero _, fun y _ ↦ by simpa only [sortedL1L2_zero] using sortedL1L2_nonneg hω y⟩

/-- When $b \ne 0$, $0$ is infeasible for $A x = b$ and therefore cannot belong to
`SortedL1L2.noiseFreeMinSet`. -/
theorem zero_not_mem_noiseFreeMinSet_of_ne_zero {m n : ℕ} (ω : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ noiseFreeMinSet ω A b := by
  rw [mem_noiseFreeMinSet_iff]
  rintro ⟨h0, _⟩
  rw [map_zero] at h0
  exact hb h0.symm

end BoundsAndZero

/-! ### 3. Lemma 2: finiteness and attainment of `kernelInf` ($p^*$) -/

section Lemma2

/-- Counterexample showing that finiteness and nonemptiness of `SortedL1L2.kernelMinSet` fail
without nontrivial kernel: for $A = I_2$ and $\omega \equiv 1 / 2$, `IsSortedWeight ω` and
$\omega_i \ge 1 / 2 > 0$ hold, yet `kernelInf ω A = ⊤` and `kernelMinSet ω A = ∅`. -/
theorem not_kernelInf_lt_top_of_ker_eq_bot :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 2 → ℝ) (δ : ℝ),
      A = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ ω = (fun _ ↦ 1 / 2) ∧ δ = 1 / 2 ∧
      IsSortedWeight ω ∧ 0 < δ ∧ (∀ i, δ ≤ ω i) ∧
      LinearMap.ker A.toEuclideanLin = ⊥ ∧
      kernelInf ω A = ⊤ ∧ ¬ (kernelInf ω A < ⊤) ∧ kernelMinSet ω A = ∅ := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  set ω : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set δ : ℝ := 1 / 2
  have hω : IsSortedWeight ω := isSortedWeight_const (by decide) (by norm_num) (by norm_num)
  have hker : LinearMap.ker A.toEuclideanLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hmul : A.mulVec x.ofLp = x.ofLp := Matrix.one_mulVec x.ofLp
    ext i
    have hi := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) hx
    change (A.mulVec x.ofLp) i = 0 at hi
    rw [hmul] at hi
    exact hi
  have hpinf : kernelInf ω A = ⊤ := by
    rw [kernelInf_def]
    have hempty : {v : EuclideanSpace ℝ (Fin 2) |
        v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0} = ∅ := by
      ext v
      simp [hker]
    rw [hempty, Set.image_empty, sInf_empty]
  have hmempty : kernelMinSet ω A = ∅ := by
    ext v
    simp [kernelMinSet_def, hker]
  refine ⟨A, ω, δ, rfl, rfl, rfl, hω, by norm_num, fun _ ↦ le_rfl, hker, hpinf,
    by rw [hpinf]; exact lt_irrefl ⊤, hmempty⟩

/-- Finiteness and attainment of the auxiliary kernel infimum: whenever $\omega$ is a sorted
weight vector with $\omega_i \ge \delta > 0$ and $\ker(A) \ne \{0\}$, we have
$\delta \le p^* < +\infty$ and `(SortedL1L2.kernelMinSet ω A).Nonempty`. -/
theorem kernelInf_lt_top_and_kernelMinSet_nonempty {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i)
    {A : Matrix (Fin m) (Fin n) ℝ} (hker : LinearMap.ker A.toEuclideanLin ≠ ⊥) :
    (δ : EReal) ≤ kernelInf ω A ∧ kernelInf ω A < ⊤ ∧ (kernelMinSet ω A).Nonempty := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {v | v ∈ LinearMap.ker A.toEuclideanLin ∧ ‖v‖ = 1}
  have hSne : S.Nonempty := by
    have hbot : ∃ v ∈ LinearMap.ker A.toEuclideanLin, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hker (Submodule.eq_bot_iff _ |>.mpr h)
    obtain ⟨v, hv_ker, hv_ne⟩ := hbot
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
    refine ⟨‖v‖⁻¹ • v, (LinearMap.ker A.toEuclideanLin).smul_mem _ hv_ker, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hv_ne),
      inv_mul_cancel₀ hv_norm]
  have hScpt : IsCompact S := by
    have hS_eq : S = (LinearMap.ker A.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n))) ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext v
      simp [S]
    rw [hS_eq]
    exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left
      (LinearMap.ker A.toEuclideanLin).isClosed_of_finiteDimensional
  have hScont : ContinuousOn (sortedL1L2 ω) S :=
    (continuousOn_sortedL1L2 hω).mono fun v hv ↦ by
      intro h0
      have hv1 : ‖v‖ = 1 := hv.2
      rw [h0, norm_zero] at hv1
      linarith
  obtain ⟨vStar, hvStar_mem, hvStar_min⟩ := hScpt.exists_isMinOn hSne hScont
  have hvStar_ker : vStar ∈ LinearMap.ker A.toEuclideanLin := hvStar_mem.1
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ by
    have h1 := hvStar_mem.2
    rw [h0, norm_zero] at h1
    linarith
  have hvStar_in : vStar ∈ kernelMinSet ω A := by
    rw [mem_kernelMinSet_iff]
    refine ⟨hvStar_ker, hvStar_ne, fun w hw_ker hw_ne ↦ ?_⟩
    have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    have hunit_mem : (‖w‖⁻¹ • w) ∈ S := ⟨(LinearMap.ker A.toEuclideanLin).smul_mem _ hw_ker, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw_ne),
        inv_mul_cancel₀ hw_norm]⟩
    have hle := isMinOn_iff.mp hvStar_min _ hunit_mem
    rwa [sortedL1L2_smul ω (inv_ne_zero hw_norm) w] at hle
  have hpk_eq : (sortedL1L2 ω vStar : EReal) = kernelInf ω A :=
    ((mem_kernelMinSet_iff_eq_kernelInf).mp hvStar_in).2.2
  have hδ_le : (δ : EReal) ≤ kernelInf ω A := by
    rw [← hpk_eq]
    exact EReal.coe_le_coe_iff.mpr (le_sortedL1L2_of_forall_le hω hδ hωδ hvStar_ne)
  exact ⟨hδ_le, hpk_eq ▸ EReal.coe_lt_top _, ⟨vStar, hvStar_in⟩⟩

/-- Underdetermined specialization of kernel attainment: whenever $m < n$, $\ker(A) \ne \{0\}$
holds automatically, so $\delta \le p^* < +\infty$ and `(SortedL1L2.kernelMinSet ω A).Nonempty`. -/
theorem kernelInf_lt_top_and_kernelMinSet_nonempty_of_lt {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i)
    {A : Matrix (Fin m) (Fin n) ℝ} (hmn : m < n) :
    (δ : EReal) ≤ kernelInf ω A ∧ kernelInf ω A < ⊤ ∧ (kernelMinSet ω A).Nonempty := by
  have hker : LinearMap.ker A.toEuclideanLin ≠ ⊥ := by
    intro hbot
    have hrk := A.toEuclideanLin.finrank_range_add_finrank_ker
    have hker0 : Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) = 0 := by
      rw [hbot, finrank_bot]
    have hrange : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ m := by
      simpa [finrank_euclideanSpace_fin] using
        Submodule.finrank_le (LinearMap.range A.toEuclideanLin)
    rw [finrank_euclideanSpace_fin, hker0, add_zero] at hrk
    omega
  exact kernelInf_lt_top_and_kernelMinSet_nonempty hω hδ hωδ hker

end Lemma2

/-! ### 4. Lemma 3: comparison $s^* \le p^*$ -/

section Lemma3

/-- Counterexample showing $s^* \le p^*$ fails for inconsistent systems: when
$b \notin \mathrm{range}(A)$ and $\ker(A) \ne \{0\}$, we have $s^* = +\infty$ while
$p^* < +\infty$, so `¬ noiseFreeInf ω A b ≤ kernelInf ω A`. -/
theorem not_noiseFreeInf_le_kernelInf :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 2 → ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      IsSortedWeight ω ∧ b ∉ LinearMap.range A.toEuclideanLin ∧
      noiseFreeInf ω A b = ⊤ ∧ kernelInf ω A < ⊤ ∧
      ¬ (noiseFreeInf ω A b ≤ kernelInf ω A) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  set ω : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hω : IsSortedWeight ω := isSortedWeight_const (by decide) (by norm_num) (by norm_num)
  have hb : b ∉ LinearMap.range A.toEuclideanLin := by
    rintro ⟨x, hx⟩
    have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hx
    have hleft : (A.toEuclideanLin x) 1 = 0 := by
      change (A.mulVec x.ofLp) 1 = 0
      simp [A, Matrix.mulVec, dotProduct]
    have hright : b 1 = 1 := rfl
    rw [hleft, hright] at h1
    norm_num at h1
  have hsinf : noiseFreeInf ω A b = ⊤ := by
    rw [noiseFreeInf_def]
    have hempty : {x : EuclideanSpace ℝ (Fin 2) | A.toEuclideanLin x = b} = ∅ := by
      ext x
      exact iff_of_false (fun hx ↦ hb ⟨x, hx⟩) (Set.notMem_empty _)
    rw [hempty, Set.image_empty, sInf_empty]
  have hv_ker : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    ext i
    fin_cases i
    · change (A.mulVec (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp) 0 = 0
      simp [A, Matrix.mulVec, dotProduct]
    · change (A.mulVec (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp) 1 = 0
      simp [A, Matrix.mulVec, dotProduct]
  have hv_ne : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h0
    simp at h1
  have hpinf : kernelInf ω A < ⊤ :=
    (kernelInf_le_of_mem_ker hv_ker hv_ne).trans_lt (EReal.coe_lt_top _)
  refine ⟨A, ω, b, hω, hb, hsinf, hpinf, fun hle ↦ ?_⟩
  rw [hsinf] at hle
  exact hpinf.ne (top_le_iff.mp hle)

/-- Comparison inequality between the noise-free and auxiliary kernel infima: assuming
$\omega$ is a sorted weight vector and $b \in \mathrm{range}(A)$, we have $s^* \le p^*$. -/
theorem noiseFreeInf_le_kernelInf {m n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    noiseFreeInf ω A b ≤ kernelInf ω A := by
  obtain ⟨x₀, hx₀⟩ := hb
  rw [kernelInf_def]
  refine le_sInf ?_
  rintro _ ⟨v, ⟨hv_ker, hv_ne⟩, rfl⟩
  have hlim_real : Tendsto (fun k : ℕ ↦ sortedL1L2 ω (x₀ + (k : ℝ) • v)) atTop
      (nhds (sortedL1L2 ω v)) :=
    tendsto_sortedL1L2_add_nat_smul hω x₀ hv_ne
  have hlim_ereal : Tendsto (fun k : ℕ ↦ (sortedL1L2 ω (x₀ + (k : ℝ) • v) : EReal)) atTop
      (nhds (sortedL1L2 ω v : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hlim_real
  refine ge_of_tendsto hlim_ereal (Filter.Eventually.of_forall fun k ↦ ?_)
  refine noiseFreeInf_le_of_eq ?_
  rw [map_add, map_smul, hx₀, LinearMap.mem_ker.mp hv_ker, smul_zero, add_zero]

end Lemma3

/-! ### 5. Lemma 4: characterization of $s^* = p^*$ and noise-free solution existence -/

section Lemma4

/-- Counterexample showing that `s^* = p^*` does not yield an unbounded minimizing sequence
without feasibility: when $b \notin \mathrm{range}(A)$ and $\ker(A) = \{0\}$, both $s^*$ and $p^*$
equal $+\infty$, yet no feasible sequence exists. -/
theorem not_noiseFreeInf_eq_kernelInf_iff_unbounded :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (ω : Fin 1 → ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      IsSortedWeight ω ∧ b ∉ LinearMap.range A.toEuclideanLin ∧
      noiseFreeInf ω A b = kernelInf ω A ∧
      ¬ ∃ x, IsUnboundedMinimizingSeq ω A b x := by
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set ω : Fin 1 → ℝ := fun _ ↦ 1 / 2
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hω : IsSortedWeight ω := isSortedWeight_const (by decide) (by norm_num) (by norm_num)
  have hb : b ∉ LinearMap.range A.toEuclideanLin := by
    rintro ⟨x, hx⟩
    have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hx
    have hleft : (A.toEuclideanLin x) 1 = 0 := by
      change (A.mulVec x.ofLp) 1 = 0
      simp [A, Matrix.mulVec, dotProduct]
    have hright : b 1 = 1 := rfl
    rw [hleft, hright] at h1
    norm_num at h1
  have hsinf : noiseFreeInf ω A b = ⊤ := by
    rw [noiseFreeInf_def]
    have hempty : {x : EuclideanSpace ℝ (Fin 1) | A.toEuclideanLin x = b} = ∅ := by
      ext x
      exact iff_of_false (fun hx ↦ hb ⟨x, hx⟩) (Set.notMem_empty _)
    rw [hempty, Set.image_empty, sInf_empty]
  have hker : LinearMap.ker A.toEuclideanLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext i
    fin_cases i
    have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hx
    have hleft : (A.toEuclideanLin x) 0 = x 0 := by
      change (A.mulVec x.ofLp) 0 = x 0
      simp [A, Matrix.mulVec, dotProduct]
    simpa [hleft] using h0
  have hpinf : kernelInf ω A = ⊤ := by
    rw [kernelInf_def]
    have hempty : {v : EuclideanSpace ℝ (Fin 1) |
        v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0} = ∅ := by
      ext v
      simp [hker]
    rw [hempty, Set.image_empty, sInf_empty]
  refine ⟨A, ω, b, hω, hb, hsinf.trans hpinf.symm, fun ⟨x, hx⟩ ↦ ?_⟩
  exact hb ⟨x 0, hx.2.1 0⟩

private lemma exists_subseq_norm_ge {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (hunbdd : ¬ BddAbove (Set.range fun k ↦ ‖x k‖)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ((k : ℝ) + 1) ≤ ‖x (φ k)‖ := by
  have hpick : ∀ m : ℕ, ∀ R : ℝ, ∃ k : ℕ, m < k ∧ R ≤ ‖x k‖ := by
    intro m R
    by_contra h
    push Not at h
    set M : ℝ := max R (∑ i ∈ Finset.range (m + 1), ‖x i‖)
    apply hunbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : m < k
    · exact (h k hk).le.trans (le_max_left _ _)
    · have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      calc
        ‖x k‖ ≤ ∑ i ∈ Finset.range (m + 1), ‖x i‖ :=
          Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i)) hmem
        _ ≤ M := le_max_right _ _
  have hzero : ∃ a : ℕ, (0 < a + 1) ∧ (((0 : ℕ) : ℝ) + 1) ≤ ‖x a‖ := by
    obtain ⟨a, _, ha⟩ := hpick 0 1
    exact ⟨a, Nat.succ_pos a, by simpa using ha⟩
  let f : ℕ → ℕ × ℕ := Nat.rec (0, Classical.choose hzero) fun k p ↦
    (k + 1, Classical.choose (hpick p.2 (((k + 1 : ℕ) : ℝ) + 1)))
  have hφ_prop : ∀ k : ℕ, ((k : ℝ) + 1) ≤ ‖x (f k).2‖ := by
    intro k
    cases k with
    | zero => dsimp [f]; simpa using (Classical.choose_spec hzero).2
    | succ k =>
      dsimp [f]
      exact (Classical.choose_spec (hpick (f k).2 (((k + 1 : ℕ) : ℝ) + 1))).2
  have hstrict : StrictMono fun k : ℕ ↦ (f k).2 := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [f]
    exact (Classical.choose_spec (hpick (f k).2 (((k + 1 : ℕ) : ℝ) + 1))).1
  exact ⟨fun k ↦ (f k).2, hstrict, hφ_prop⟩

/-- Characterization of `s^* = p^*` via unbounded minimizing sequences: assuming $\omega$ is a
sorted weight vector and $b \in \mathrm{range}(A)$, we have $s^* = p^*$ if and only if there
exists an unbounded minimizing sequence `SortedL1L2.IsUnboundedMinimizingSeq ω A b x`. -/
theorem noiseFreeInf_eq_kernelInf_iff_exists_unbounded {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    noiseFreeInf ω A b = kernelInf ω A ↔ ∃ x, IsUnboundedMinimizingSeq ω A b x := by
  constructor
  · intro heq
    have hlt_top : kernelInf ω A < ⊤ := heq ▸ noiseFreeInf_lt_top_of_mem_range hb
    have hker : LinearMap.ker A.toEuclideanLin ≠ ⊥ := by
      intro hbot
      have hpinf : kernelInf ω A = ⊤ := by
        rw [kernelInf_def]
        have hempty : {v : EuclideanSpace ℝ (Fin n) |
            v ∈ LinearMap.ker A.toEuclideanLin ∧ v ≠ 0} = ∅ := by
          ext v
          simp [hbot]
        rw [hempty, Set.image_empty, sInf_empty]
      exact hlt_top.ne hpinf
    set δ : ℝ := ω ⟨0, hω.dim_pos⟩
    have hδ : 0 < δ := hω.pos ⟨0, hω.dim_pos⟩
    have hωδ : ∀ i : Fin n, δ ≤ ω i := fun i ↦
      hω.monotone (Fin.le_def.mpr (Nat.zero_le i.1))
    obtain ⟨_, _, ⟨dStar, hdStar_mem⟩⟩ := kernelInf_lt_top_and_kernelMinSet_nonempty hω hδ hωδ hker
    obtain ⟨hdStar_ker, hdStar_ne, hdStar_eq⟩ := (mem_kernelMinSet_iff_eq_kernelInf).mp hdStar_mem
    obtain ⟨x₀, hx₀⟩ := hb
    refine ⟨fun k ↦ x₀ + (k : ℝ) • dStar, ?_, ?_, ?_⟩
    · intro hbdd
      obtain ⟨M, hM⟩ := hbdd
      have hd_pos : 0 < ‖dStar‖ := norm_pos_iff.mpr hdStar_ne
      obtain ⟨k, hk⟩ := exists_nat_gt ((M + ‖x₀‖) / ‖dStar‖)
      have hnorm : M < ‖x₀ + (k : ℝ) • dStar‖ := by
        have htri : ‖(k : ℝ) • dStar‖ - ‖x₀‖ ≤ ‖x₀ + (k : ℝ) • dStar‖ := by
          have h1 : ‖(k : ℝ) • dStar‖ = ‖(x₀ + (k : ℝ) • dStar) - x₀‖ := by
            congr 1; abel
          linarith [norm_sub_le (x₀ + (k : ℝ) • dStar) x₀]
        have hk_mul : M + ‖x₀‖ < (k : ℝ) * ‖dStar‖ := (div_lt_iff₀ hd_pos).mp hk
        have hsmul : ‖(k : ℝ) • dStar‖ = (k : ℝ) * ‖dStar‖ := by
          rw [norm_smul, Real.norm_natCast]
        linarith
      exact not_lt_of_ge (hM ⟨k, rfl⟩) hnorm
    · intro k
      rw [map_add, map_smul, hx₀, LinearMap.mem_ker.mp hdStar_ker, smul_zero, add_zero]
    · have hlim_real : Tendsto (fun k : ℕ ↦ sortedL1L2 ω (x₀ + (k : ℝ) • dStar)) atTop
          (nhds (sortedL1L2 ω dStar)) :=
        tendsto_sortedL1L2_add_nat_smul hω x₀ hdStar_ne
      have hlim_ereal : Tendsto (fun k : ℕ ↦ (sortedL1L2 ω (x₀ + (k : ℝ) • dStar) : EReal))
          atTop (nhds (sortedL1L2 ω dStar : EReal)) :=
        (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hlim_real
      rwa [hdStar_eq, ← heq] at hlim_ereal
  · rintro ⟨x, hunbdd, hfeas, hlim⟩
    refine le_antisymm (noiseFreeInf_le_kernelInf hω hb) ?_
    obtain ⟨φ, hφ_mono, hφ_ge⟩ := exists_subseq_norm_ge x hunbdd
    let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x (φ k)‖⁻¹ • x (φ k)
    have hnorm_pos : ∀ k, 0 < ‖x (φ k)‖ := fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact lt_of_lt_of_le hk1 (hφ_ge k)
    have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hnorm_pos k), inv_mul_cancel₀ (hnorm_pos k).ne']
    obtain ⟨uStar, huStar_mem, ψ, hψ_mono, hu_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_mem
    have huStar_norm : ‖uStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huStar_mem
    have huStar_ne : uStar ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at huStar_norm
      linarith
    have hAu_lim : Tendsto (fun j ↦ A.toEuclideanLin (u (ψ j))) atTop (nhds 0) := by
      have hinv : Tendsto (fun j ↦ (‖x (φ (ψ j))‖ : ℝ)⁻¹) atTop (nhds 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        rw [tendsto_atTop_atTop]
        intro M
        obtain ⟨N, hN⟩ := exists_nat_ge M
        refine ⟨N, fun j hj ↦ ?_⟩
        have hj' : (N : ℝ) ≤ (ψ j : ℝ) := by exact_mod_cast le_trans hj (hψ_mono.id_le j)
        have hnorm_j : ((ψ j : ℝ) + 1) ≤ ‖x (φ (ψ j))‖ := hφ_ge (ψ j)
        linarith
      have hformula : (fun j ↦ A.toEuclideanLin (u (ψ j))) =
          fun j ↦ (‖x (φ (ψ j))‖ : ℝ)⁻¹ • b := by
        funext j
        dsimp [u]
        rw [map_smul, hfeas (φ (ψ j))]
      rw [hformula]
      simpa using hinv.smul_const b
    have hAu_cont : Tendsto (fun j ↦ A.toEuclideanLin (u (ψ j))) atTop
        (nhds (A.toEuclideanLin uStar)) :=
      (A.toEuclideanLin.continuous_of_finiteDimensional).continuousAt.tendsto.comp hu_lim
    have huStar_ker : uStar ∈ LinearMap.ker A.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      exact tendsto_nhds_unique hAu_cont hAu_lim
    have hR_lim_ereal : Tendsto (fun j ↦ (sortedL1L2 ω (u (ψ j)) : EReal)) atTop
        (nhds (sortedL1L2 ω uStar : EReal)) := by
      have hreal := (continuousAt_sortedL1L2 hω huStar_ne).tendsto.comp hu_lim
      exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hreal
    have hR_eq : (fun j ↦ (sortedL1L2 ω (u (ψ j)) : EReal)) =
        fun j ↦ (sortedL1L2 ω (x (φ (ψ j))) : EReal) := by
      funext j
      dsimp [u]
      rw [sortedL1L2_smul ω (inv_ne_zero (hnorm_pos (ψ j)).ne') (x (φ (ψ j)))]
    have hR_sub_lim : Tendsto (fun j ↦ (sortedL1L2 ω (u (ψ j)) : EReal)) atTop
        (nhds (noiseFreeInf ω A b)) := by
      rw [hR_eq]
      exact hlim.comp (StrictMono.tendsto_atTop (StrictMono.comp hφ_mono hψ_mono))
    have hval_eq : (sortedL1L2 ω uStar : EReal) = noiseFreeInf ω A b :=
      tendsto_nhds_unique hR_lim_ereal hR_sub_lim
    exact hval_eq ▸ kernelInf_le_of_mem_ker huStar_ker huStar_ne

/-- Existence of a global noise-free optimal solution whenever $b \in \mathrm{range}(A)$ and
$s^* < p^*$. -/
theorem noiseFreeMinSet_nonempty_of_noiseFreeInf_lt_kernelInf {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (hlt : noiseFreeInf ω A b < kernelInf ω A) :
    (noiseFreeMinSet ω A b).Nonempty := by
  by_cases hb0 : b = 0
  · subst hb0
    exact ⟨0, zero_mem_noiseFreeMinSet_zero (fun i ↦ (hω.pos i).le) A⟩
  · have hbot : (0 : EReal) ≤ noiseFreeInf ω A b :=
      noiseFreeInf_nonneg (fun i ↦ (hω.pos i).le) A b
    have htop : noiseFreeInf ω A b < ⊤ := noiseFreeInf_lt_top_of_mem_range hb
    set sReal : ℝ := (noiseFreeInf ω A b).toReal
    have hs_eq : (sReal : EReal) = noiseFreeInf ω A b :=
      EReal.coe_toReal htop.ne (lt_of_lt_of_le (EReal.bot_lt_zero) hbot).ne'
    have hex_seq : ∀ k : ℕ, ∃ x : EuclideanSpace ℝ (Fin n),
        A.toEuclideanLin x = b ∧
          (sortedL1L2 ω x : EReal) < ((sReal + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hs_lt : noiseFreeInf ω A b < ((sReal + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
        rw [← hs_eq]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := sInf_lt_iff.mp hs_lt
      exact ⟨x, hx, hx_lt⟩
    choose x hx_feas hx_lt using hex_seq
    have hlim_real : Tendsto (fun k : ℕ ↦ sortedL1L2 ω (x k)) atTop (nhds sReal) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hge : sReal ≤ sortedL1L2 ω (x k) := by
        have hle : (sReal : EReal) ≤ (sortedL1L2 ω (x k) : EReal) := by
          rw [hs_eq]
          exact noiseFreeInf_le_of_eq (hx_feas k)
        exact EReal.coe_le_coe_iff.mp hle
      have hlt_real : sortedL1L2 ω (x k) < sReal + 1 / ((k : ℝ) + 1) :=
        EReal.coe_lt_coe_iff.mp (hx_lt k)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith
    have hlim_ereal : Tendsto (fun k : ℕ ↦ (sortedL1L2 ω (x k) : EReal)) atTop
        (nhds (noiseFreeInf ω A b)) := by
      rw [← hs_eq]
      exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hlim_real
    have hbdd : BddAbove (Set.range fun k ↦ ‖x k‖) := by
      by_contra hunbdd
      have heq := (noiseFreeInf_eq_kernelInf_iff_exists_unbounded hω hb).mpr
        ⟨x, hunbdd, hx_feas, hlim_ereal⟩
      exact hlt.ne heq
    obtain ⟨R, hR⟩ := hbdd
    have hx_ball : ∀ k, x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR ⟨k, rfl⟩
    obtain ⟨xBar, _, φ, hφ_mono, hx_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hx_ball
    have hxBar_feas : A.toEuclideanLin xBar = b := by
      have hA_lim : Tendsto (fun j ↦ A.toEuclideanLin (x (φ j))) atTop
          (nhds (A.toEuclideanLin xBar)) :=
        (A.toEuclideanLin.continuous_of_finiteDimensional).continuousAt.tendsto.comp hx_lim
      have hA_const : Tendsto (fun j ↦ A.toEuclideanLin (x (φ j))) atTop (nhds b) := by
        simp only [hx_feas]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hA_lim hA_const
    have hxBar_ne : xBar ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hxBar_feas
      exact hb0 hxBar_feas.symm
    have hR_sub_lim : Tendsto (fun j ↦ sortedL1L2 ω (x (φ j))) atTop
        (nhds (sortedL1L2 ω xBar)) :=
      (continuousAt_sortedL1L2 hω hxBar_ne).tendsto.comp hx_lim
    have hR_sub_s : Tendsto (fun j ↦ sortedL1L2 ω (x (φ j))) atTop (nhds sReal) :=
      hlim_real.comp hφ_mono.tendsto_atTop
    have hxBar_val : sortedL1L2 ω xBar = sReal := tendsto_nhds_unique hR_sub_lim hR_sub_s
    refine ⟨xBar, mem_noiseFreeMinSet_iff_eq_noiseFreeInf.mpr ⟨hxBar_feas, ?_⟩⟩
    rw [hxBar_val, hs_eq]

end Lemma4

end Papers.arxiv_2308_04125

end
