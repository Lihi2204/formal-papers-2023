module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rockford Sison,
   "Computing the Coefficients for Non-Periodic Highly Oscillatory Orthonormal Functions",
   arXiv:2301.07538 (v1), https://arxiv.org/abs/2301.07538. Original paper copyright (c) 2023
   Rockford Sison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2301_07538.Basis

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Oscillatory Derivative Matrix in the Legendre-Trigonometric Basis

Formalizes, in `namespace Papers.«arxiv-2301.07538»`, the Legendre-trigonometric coordinate
expansion and pointwise derivative formulas for the paired recurrence functions
`(oscBasisP, oscBasisQ)`, the explicit `2 × 2` blocks `(oscBlockI1, oscBlockI2, oscBlockZero)`
and `2 × 2`-block upper-triangular derivative matrix `oscDerivMatrix` acting on
Legendre-trigonometric coordinate vectors (`D *ᵥ f = g`), the restricted differentiation
endomorphism `oscDerivEndo` on `oscTrigSpan ω N`, and explicit counterexamples documenting the
Section 4 basis-label, transpose, and block-triangularity discrepancies.

## Main declarations (in `namespace Papers.«arxiv-2301.07538»`)

* `oscBasisPLegendreCosCoeff`, `oscBasisPLegendreSinCoeff`, `oscBasisQLegendreCosCoeff`,
  `oscBasisQLegendreSinCoeff`, `oscBasisP_eq_sum_legendre_trig`,
  `oscBasisQ_eq_sum_legendre_trig`, `oscBasisP_legendre_trig_coeff_unique`,
  `oscBasisQ_legendre_trig_coeff_unique`, `hasDerivAt_oscBasisP_eq_sum_legendre`,
  `deriv_oscBasisP_eq_sum_legendre`, `hasDerivAt_oscBasisQ_eq_sum_legendre`,
  `deriv_oscBasisQ_eq_sum_legendre`.
* `oscBlockI1`, `oscBlockI2`, `oscBlockZero`, `oscDerivBlock`, `oscDerivMatrix`,
  `oscDerivMatrix_blockTriangular`, `oscDerivMatrix_apply_eq_zero_of_div_lt`,
  `det_oscDerivMatrix`, `isUnit_oscDerivMatrix`, `hasDerivAt_legendreTrigFun_eq_transpose_mulVec`,
  `deriv_legendreTrigFun_eq_transpose_mulVec`, `hasDerivAt_sum_legendreTrigFun`,
  `deriv_sum_legendreTrigFun`, `oscDerivEndo`, `toMatrix_legendreTrigBasis_oscDerivEndo`,
  `oscDerivMatrix_mulVec_repr_legendreTrigBasis`.
* `toMatrix_monomialTrigBasis_oscDerivEndo_block_zero_one`,
  `toMatrix_monomialTrigBasis_oscDerivEndo_entry_zero_four`,
  `toMatrix_monomialTrigBasis_oscDerivEndo_entry_two_four`, `oscDerivMatrix_entry_two_four`,
  `toMatrix_monomialTrigBasis_oscDerivEndo_ne_oscDerivMatrix_forall`.
* `oscDerivMatrix_ne_monomialTrigBasis_deriv`,
  `toMatrix_monomialTrigBasis_oscDerivEndo_ne_oscDerivMatrix`,
  `oscDerivMatrix_mulVec_basis_ne_deriv_at_zero`, `oscDerivMatrix_entry_one_zero`,
  `oscDerivMatrix_not_upperTriangular`.

## Source correspondence

Corresponds to Section 4 of Rockford Sison, "Computing the Coefficients for Non-Periodic Highly
Oscillatory Orthonormal Functions", arXiv:2301.07538v1
(`osc_int.tex`, lines 262-318):
* Eqs. (4.1)-(4.2): `oscBasisP_eq_sum_legendre_trig`, `hasDerivAt_oscBasisP_eq_sum_legendre`,
  `deriv_oscBasisP_eq_sum_legendre` (and companions for `oscBasisQ`).
* Eqs. (4.4)-(4.5) and coordinate differentiation: `oscBlockI1`, `oscBlockI2`, `oscBlockZero`,
  `oscDerivBlock`, `oscDerivMatrix`, `hasDerivAt_sum_legendreTrigFun`,
  `toMatrix_legendreTrigBasis_oscDerivEndo`.

## Formalization notes

In `arXiv:2301.07538v1`, Section 4 uses three notational and basis-label conventions around the
explicit matrix $\mathbf{D}$ of Eq. (4.5) that are clarified here (see also
`Papers/arxiv-2301.07538/README.md`, `## Formalization Notes`):
1. Line 310 refers to $\mathbf{D}$ as the derivative matrix in the monomial-trigonometric basis
   $\{\cos(\omega x), \sin(\omega x), x\cos(\omega x), x\sin(\omega x), \dots, x^N\cos(\omega x),
   x^N\sin(\omega x)\}$, whereas its off-diagonal weights $(2r + 1)\mathbf{I}_1$ come from the
   Legendre derivative identity $P_c'(x) = \sum_{r < c,\, c - r\text{ odd}} (2r + 1) P_r(x)$, so
   $\mathbf{D}$ represents differentiation in `legendreTrigBasis` rather than `monomialTrigBasis`
   (compare `toMatrix_legendreTrigBasis_oscDerivEndo` and
   `toMatrix_monomialTrigBasis_oscDerivEndo_ne_oscDerivMatrix_forall`).
2. Eq. (4.3) (line 275) writes $\vec{b}' = \mathbf{D}\vec{b}$ on the basis vector, whereas lines
   313-315 write $\mathbf{D}\vec{f} = \vec{g}$ on coordinate vectors; for the matrix $\mathbf{D}$
   of Eq. (4.5), coordinate vectors satisfy $\vec{g} = \mathbf{D}\vec{f}$ while the basis column
   vector satisfies $\vec{L}'(x) = \mathbf{D}^T \vec{L}(x)$ (compare
   `deriv_legendreTrigFun_eq_transpose_mulVec` and
   `oscDerivMatrix_mulVec_basis_ne_deriv_at_zero`).
3. Line 277 describes $\mathbf{D}$ as triangular; because each diagonal `2 × 2` block is
   $\omega \mathbf{I}_2$ with lower-left entry $-\omega$, $\mathbf{D}$ is `2 × 2`-block
   upper-triangular rather than scalar upper-triangular when $\omega \ne 0$ (compare
   `oscDerivMatrix_blockTriangular` and `oscDerivMatrix_not_upperTriangular`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07538

open Matrix Set Polynomial
open scoped Real BigOperators Polynomial

/-- Coordinate extraction from a finite linear combination of basis vectors. -/
theorem basis_repr_sum_smul {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (b : Module.Basis ι ℝ M) (v : ι → ℝ) (i : ι) :
    b.repr (∑ j : ι, v j • b j) i = v i := by
  classical
  simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]

section LegendreExpansionAndDeriv

/-- Cosine-Legendre coordinate $a_{kj}$ of `oscBasisP ω k` along $P_j(x)\cos(\omega x)$ in
`legendreTrigBasis hω k`. -/
def oscBasisPLegendreCosCoeff {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (legendreTrigBasis hω k).repr ⟨oscBasisP ω k, oscBasisP_mem_oscTrigSpan ω le_rfl⟩
    ⟨2 * j.val, by omega⟩

/-- Sine-Legendre coordinate $b_{kj}$ of `oscBasisP ω k` along $P_j(x)\sin(\omega x)$ in
`legendreTrigBasis hω k`. -/
def oscBasisPLegendreSinCoeff {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (legendreTrigBasis hω k).repr ⟨oscBasisP ω k, oscBasisP_mem_oscTrigSpan ω le_rfl⟩
    ⟨2 * j.val + 1, by omega⟩

/-- Cosine-Legendre coordinate of `oscBasisQ ω k` along $P_j(x)\cos(\omega x)$ in
`legendreTrigBasis hω k`. -/
def oscBasisQLegendreCosCoeff {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (legendreTrigBasis hω k).repr ⟨oscBasisQ ω k, oscBasisQ_mem_oscTrigSpan ω le_rfl⟩
    ⟨2 * j.val, by omega⟩

/-- Sine-Legendre coordinate of `oscBasisQ ω k` along $P_j(x)\sin(\omega x)$ in
`legendreTrigBasis hω k`. -/
def oscBasisQLegendreSinCoeff {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (legendreTrigBasis hω k).repr ⟨oscBasisQ ω k, oscBasisQ_mem_oscTrigSpan ω le_rfl⟩
    ⟨2 * j.val + 1, by omega⟩

lemma oscBasisPLegendreCosCoeff_def {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (j : Fin (k + 1)) :
    oscBasisPLegendreCosCoeff hω k j =
      (legendreTrigBasis hω k).repr ⟨oscBasisP ω k, oscBasisP_mem_oscTrigSpan ω le_rfl⟩
        ⟨2 * j.val, by omega⟩ := by rfl

lemma oscBasisPLegendreSinCoeff_def {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (j : Fin (k + 1)) :
    oscBasisPLegendreSinCoeff hω k j =
      (legendreTrigBasis hω k).repr ⟨oscBasisP ω k, oscBasisP_mem_oscTrigSpan ω le_rfl⟩
        ⟨2 * j.val + 1, by omega⟩ := by rfl

lemma oscBasisQLegendreCosCoeff_def {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (j : Fin (k + 1)) :
    oscBasisQLegendreCosCoeff hω k j =
      (legendreTrigBasis hω k).repr ⟨oscBasisQ ω k, oscBasisQ_mem_oscTrigSpan ω le_rfl⟩
        ⟨2 * j.val, by omega⟩ := by rfl

lemma oscBasisQLegendreSinCoeff_def {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (j : Fin (k + 1)) :
    oscBasisQLegendreSinCoeff hω k j =
      (legendreTrigBasis hω k).repr ⟨oscBasisQ ω k, oscBasisQ_mem_oscTrigSpan ω le_rfl⟩
        ⟨2 * j.val + 1, by omega⟩ := by rfl

/-- Expansion of `oscBasisP ω k` in the Legendre-trigonometric basis
$\{P_j(x)\cos(\omega x), P_j(x)\sin(\omega x)\}_{j=0}^k$ for any nonzero frequency `ω`. -/
theorem oscBasisP_eq_sum_legendre_trig {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (x : ℝ) :
    oscBasisP ω k x =
      ∑ j : Fin (k + 1),
        (oscBasisPLegendreCosCoeff hω k j * (legendre j.val).eval x * Real.cos (ω * x) +
          oscBasisPLegendreSinCoeff hω k j * (legendre j.val).eval x * Real.sin (ω * x)) := by
  have hsum := congr_arg (fun g : oscTrigSpan ω k ↦ (g : ℝ → ℝ) x)
    ((legendreTrigBasis hω k).sum_repr ⟨oscBasisP ω k, oscBasisP_mem_oscTrigSpan ω le_rfl⟩).symm
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coe_legendreTrigBasis] at hsum
  rw [hsum, sum_fin_two_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [oscBasisPLegendreCosCoeff_def, oscBasisPLegendreSinCoeff_def,
    legendreTrigFun_two_mul, legendreTrigFun_two_mul_add_one]; ring

/-- Expansion of `oscBasisQ ω k` in the Legendre-trigonometric basis
$\{P_j(x)\cos(\omega x), P_j(x)\sin(\omega x)\}_{j=0}^k$ for any nonzero frequency `ω`. -/
theorem oscBasisQ_eq_sum_legendre_trig {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (x : ℝ) :
    oscBasisQ ω k x =
      ∑ j : Fin (k + 1),
        (oscBasisQLegendreCosCoeff hω k j * (legendre j.val).eval x * Real.cos (ω * x) +
          oscBasisQLegendreSinCoeff hω k j * (legendre j.val).eval x * Real.sin (ω * x)) := by
  have hsum := congr_arg (fun g : oscTrigSpan ω k ↦ (g : ℝ → ℝ) x)
    ((legendreTrigBasis hω k).sum_repr ⟨oscBasisQ ω k, oscBasisQ_mem_oscTrigSpan ω le_rfl⟩).symm
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coe_legendreTrigBasis] at hsum
  rw [hsum, sum_fin_two_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [oscBasisQLegendreCosCoeff_def, oscBasisQLegendreSinCoeff_def,
    legendreTrigFun_two_mul, legendreTrigFun_two_mul_add_one]; ring

/-- Uniqueness of Legendre-trigonometric expansion coefficients for elements of
`oscTrigSpan ω k` agreeing on `[-1, 1]`. -/
theorem legendre_trig_coeff_unique_aux {ω : ℝ} (hω : ω ≠ 0) (k : ℕ)
    (f : oscTrigSpan ω k) {a b : Fin (k + 1) → ℝ}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, (f : ℝ → ℝ) x =
      ∑ j : Fin (k + 1),
        (a j * (legendre j.val).eval x * Real.cos (ω * x) +
          b j * (legendre j.val).eval x * Real.sin (ω * x))) :
    (∀ j : Fin (k + 1), a j = (legendreTrigBasis hω k).repr f ⟨2 * j.val, by omega⟩) ∧
      (∀ j : Fin (k + 1), b j = (legendreTrigBasis hω k).repr f ⟨2 * j.val + 1, by omega⟩) := by
  let v : Fin (2 * (k + 1)) → ℝ := fun i ↦
    if i.val % 2 = 0 then a ⟨i.val / 2, by omega⟩ else b ⟨i.val / 2, by omega⟩
  let g : oscTrigSpan ω k := ∑ i : Fin (2 * (k + 1)), v i • legendreTrigBasis hω k i
  have hg_eval : ∀ x : ℝ, (g : ℝ → ℝ) x =
      ∑ j : Fin (k + 1),
        (a j * (legendre j.val).eval x * Real.cos (ω * x) +
          b j * (legendre j.val).eval x * Real.sin (ω * x)) := fun x ↦ by
    simp only [g, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, coe_legendreTrigBasis]
    rw [sum_fin_two_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    simp only [v, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2),
      hmod, hdiv, legendreTrigFun_two_mul, legendreTrigFun_two_mul_add_one]; ring
  obtain ⟨P, Q, _, _, hsub_eq⟩ := (mem_oscTrigSpan_iff ω k ((f : ℝ → ℝ) - (g : ℝ → ℝ))).mp
    (Submodule.sub_mem _ f.2 g.2)
  have hPQ : P = 0 ∧ Q = 0 := (oscPolyTrig_eq_zero_on_Icc_iff hω P Q).mp fun x hx ↦ by
    rw [← hsub_eq, Pi.sub_apply, h x hx, hg_eval x, sub_self]
  have hfg : f = g := Subtype.ext <| sub_eq_zero.mp <| by
    rw [hsub_eq, hPQ.1, hPQ.2]; ext x; exact oscPolyTrig_zero ω x
  have hrepr : ∀ i : Fin (2 * (k + 1)), (legendreTrigBasis hω k).repr f i = v i := fun i ↦ by
    rw [hfg]; exact basis_repr_sum_smul (legendreTrigBasis hω k) v i
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa [v, Nat.mul_div_right _ (by norm_num : 0 < 2)] using (hrepr ⟨2 * j.val, by omega⟩).symm
  · have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    simpa [v, hmod, hdiv] using (hrepr ⟨2 * j.val + 1, by omega⟩).symm

/-- Uniqueness of the Legendre-trigonometric coefficients `(a, b)` of `oscBasisP ω k` on
`[-1, 1]`. -/
theorem oscBasisP_legendre_trig_coeff_unique {ω : ℝ} (hω : ω ≠ 0) (k : ℕ)
    {a b : Fin (k + 1) → ℝ}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, oscBasisP ω k x =
      ∑ j : Fin (k + 1),
        (a j * (legendre j.val).eval x * Real.cos (ω * x) +
          b j * (legendre j.val).eval x * Real.sin (ω * x))) :
    a = oscBasisPLegendreCosCoeff hω k ∧ b = oscBasisPLegendreSinCoeff hω k := by
  obtain ⟨ha, hb⟩ := legendre_trig_coeff_unique_aux hω k
    ⟨oscBasisP ω k, oscBasisP_mem_oscTrigSpan ω le_rfl⟩ h
  exact ⟨funext ha, funext hb⟩

/-- Uniqueness of the Legendre-trigonometric coefficients `(a, b)` of `oscBasisQ ω k` on
`[-1, 1]`. -/
theorem oscBasisQ_legendre_trig_coeff_unique {ω : ℝ} (hω : ω ≠ 0) (k : ℕ)
    {a b : Fin (k + 1) → ℝ}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, oscBasisQ ω k x =
      ∑ j : Fin (k + 1),
        (a j * (legendre j.val).eval x * Real.cos (ω * x) +
          b j * (legendre j.val).eval x * Real.sin (ω * x))) :
    a = oscBasisQLegendreCosCoeff hω k ∧ b = oscBasisQLegendreSinCoeff hω k := by
  obtain ⟨ha, hb⟩ := legendre_trig_coeff_unique_aux hω k
    ⟨oscBasisQ ω k, oscBasisQ_mem_oscTrigSpan ω le_rfl⟩ h
  exact ⟨funext ha, funext hb⟩

private lemma hasDerivAt_sum_legendre_pair (ω : ℝ) (k : ℕ) (a b : Fin (k + 1) → ℝ) (x : ℝ) :
    HasDerivAt
      (fun t ↦ ∑ j : Fin (k + 1),
        (a j * (legendre j.val).eval t * Real.cos (ω * t) +
          b j * (legendre j.val).eval t * Real.sin (ω * t)))
      (∑ j : Fin (k + 1),
        (a j * ((derivative (legendre j.val)).eval x * Real.cos (ω * x) -
            ω * (legendre j.val).eval x * Real.sin (ω * x)) +
          b j * ((derivative (legendre j.val)).eval x * Real.sin (ω * x) +
            ω * (legendre j.val).eval x * Real.cos (ω * x)))) x := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hterm : (fun t ↦ a j * (legendre j.val).eval t * Real.cos (ω * t) +
      b j * (legendre j.val).eval t * Real.sin (ω * t)) =
      oscPolyTrig ω (C (a j) * legendre j.val) (C (b j) * legendre j.val) := by
    ext t; simp only [oscPolyTrig_apply, eval_mul, eval_C]
  rw [hterm]
  refine (hasDerivAt_oscPolyTrig ω (C (a j) * legendre j.val)
    (C (b j) * legendre j.val) x).congr_deriv ?_
  simp only [oscPolyTrig_apply, derivative_C_mul, eval_add, eval_sub, eval_mul, eval_C]; ring

/-- Pointwise `HasDerivAt` formula for `oscBasisP ω k` in terms of its Legendre-trigonometric
expansion (`ω ≠ 0`). -/
theorem hasDerivAt_oscBasisP_eq_sum_legendre {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (x : ℝ) :
    HasDerivAt (oscBasisP ω k)
      (∑ j : Fin (k + 1),
        (oscBasisPLegendreCosCoeff hω k j *
            ((derivative (legendre j.val)).eval x * Real.cos (ω * x) -
              ω * (legendre j.val).eval x * Real.sin (ω * x)) +
          oscBasisPLegendreSinCoeff hω k j *
            ((derivative (legendre j.val)).eval x * Real.sin (ω * x) +
              ω * (legendre j.val).eval x * Real.cos (ω * x)))) x := by
  rw [show oscBasisP ω k = fun t ↦ ∑ j : Fin (k + 1),
      (oscBasisPLegendreCosCoeff hω k j * (legendre j.val).eval t * Real.cos (ω * t) +
        oscBasisPLegendreSinCoeff hω k j * (legendre j.val).eval t * Real.sin (ω * t)) from
    funext (oscBasisP_eq_sum_legendre_trig hω k)]
  exact hasDerivAt_sum_legendre_pair ω k
    (oscBasisPLegendreCosCoeff hω k) (oscBasisPLegendreSinCoeff hω k) x

/-- Pointwise `deriv` formula for `oscBasisP ω k` in terms of its Legendre-trigonometric
expansion (`ω ≠ 0`). -/
theorem deriv_oscBasisP_eq_sum_legendre {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (x : ℝ) :
    deriv (oscBasisP ω k) x =
      ∑ j : Fin (k + 1),
        (oscBasisPLegendreCosCoeff hω k j *
            ((derivative (legendre j.val)).eval x * Real.cos (ω * x) -
              ω * (legendre j.val).eval x * Real.sin (ω * x)) +
          oscBasisPLegendreSinCoeff hω k j *
            ((derivative (legendre j.val)).eval x * Real.sin (ω * x) +
              ω * (legendre j.val).eval x * Real.cos (ω * x))) :=
  (hasDerivAt_oscBasisP_eq_sum_legendre hω k x).deriv

/-- Pointwise `HasDerivAt` formula for `oscBasisQ ω k` in terms of its Legendre-trigonometric
expansion (`ω ≠ 0`). -/
theorem hasDerivAt_oscBasisQ_eq_sum_legendre {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (x : ℝ) :
    HasDerivAt (oscBasisQ ω k)
      (∑ j : Fin (k + 1),
        (oscBasisQLegendreCosCoeff hω k j *
            ((derivative (legendre j.val)).eval x * Real.cos (ω * x) -
              ω * (legendre j.val).eval x * Real.sin (ω * x)) +
          oscBasisQLegendreSinCoeff hω k j *
            ((derivative (legendre j.val)).eval x * Real.sin (ω * x) +
              ω * (legendre j.val).eval x * Real.cos (ω * x)))) x := by
  rw [show oscBasisQ ω k = fun t ↦ ∑ j : Fin (k + 1),
      (oscBasisQLegendreCosCoeff hω k j * (legendre j.val).eval t * Real.cos (ω * t) +
        oscBasisQLegendreSinCoeff hω k j * (legendre j.val).eval t * Real.sin (ω * t)) from
    funext (oscBasisQ_eq_sum_legendre_trig hω k)]
  exact hasDerivAt_sum_legendre_pair ω k
    (oscBasisQLegendreCosCoeff hω k) (oscBasisQLegendreSinCoeff hω k) x

/-- Pointwise `deriv` formula for `oscBasisQ ω k` in terms of its Legendre-trigonometric
expansion (`ω ≠ 0`). -/
theorem deriv_oscBasisQ_eq_sum_legendre {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (x : ℝ) :
    deriv (oscBasisQ ω k) x =
      ∑ j : Fin (k + 1),
        (oscBasisQLegendreCosCoeff hω k j *
            ((derivative (legendre j.val)).eval x * Real.cos (ω * x) -
              ω * (legendre j.val).eval x * Real.sin (ω * x)) +
          oscBasisQLegendreSinCoeff hω k j *
            ((derivative (legendre j.val)).eval x * Real.sin (ω * x) +
              ω * (legendre j.val).eval x * Real.cos (ω * x))) :=
  (hasDerivAt_oscBasisQ_eq_sum_legendre hω k x).deriv

end LegendreExpansionAndDeriv

section DerivativeMatrix

/-- The `2 × 2` identity block $\mathbf{I}_1 = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 1
\end{smallmatrix}\bigr)$ appearing in the off-diagonal Legendre derivative blocks of $\mathbf{D}$.
-/
def oscBlockI1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0

/-- The `2 × 2` skew-symmetric trigonometric differentiation block
$\mathbf{I}_2 = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$. -/
def oscBlockI2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- The `2 × 2` zero block $\mathbf{0} = \bigl(\begin{smallmatrix} 0 & 0 \\ 0 & 0
\end{smallmatrix}\bigr)$. -/
def oscBlockZero : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 0

lemma oscBlockI1_def : oscBlockI1 = Matrix.of fun i j ↦ if i = j then 1 else 0 := by rfl
lemma oscBlockI2_def :
    oscBlockI2 =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl
lemma oscBlockZero_def : oscBlockZero = Matrix.of fun _ _ ↦ 0 := by rfl

@[simp, grind =]
theorem oscBlockI1_apply (i j : Fin 2) : oscBlockI1 i j = if i = j then 1 else 0 := by rfl

@[simp, grind =]
theorem oscBlockI2_apply (i j : Fin 2) :
    oscBlockI2 i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

@[simp, grind =]
theorem oscBlockZero_apply (i j : Fin 2) : oscBlockZero i j = 0 := by rfl

/-- `oscBlockI1` coincides with the `2 × 2` identity matrix `1`. -/
theorem oscBlockI1_eq_one : oscBlockI1 = 1 := by ext i j; simp [Matrix.one_apply]

/-- `oscBlockZero` coincides with the `2 × 2` zero matrix `0`. -/
theorem oscBlockZero_eq_zero : oscBlockZero = 0 := by ext _ _; rfl

/-- Determinant of `oscBlockI2`: $\det \mathbf{I}_2 = 1$. -/
theorem det_oscBlockI2 : oscBlockI2.det = 1 := by rw [Matrix.det_fin_two]; norm_num

/-- Determinant of the scaled diagonal block $\omega \mathbf{I}_2$: $\det(\omega \mathbf{I}_2) =
\omega^2$. -/
theorem det_smul_oscBlockI2 (ω : ℝ) : (ω • oscBlockI2).det = ω ^ 2 := by
  rw [Matrix.det_smul, Fintype.card_fin, det_oscBlockI2, mul_one]

/-- The `(r, c)`-th `2 × 2` block of the oscillatory derivative matrix $\mathbf{D}$:
$\omega \mathbf{I}_2$ on `r = c`, $(2r + 1)\mathbf{I}_1$ for `r < c` with `Odd (c - r)`, and
`oscBlockZero` otherwise. -/
def oscDerivBlock (ω : ℝ) (r c : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if r = c then ω • oscBlockI2
  else if r < c ∧ Odd (c - r) then (2 * (r : ℝ) + 1) • oscBlockI1
  else oscBlockZero

lemma oscDerivBlock_def (ω : ℝ) (r c : ℕ) :
    oscDerivBlock ω r c =
      if r = c then ω • oscBlockI2
      else if r < c ∧ Odd (c - r) then (2 * (r : ℝ) + 1) • oscBlockI1
      else oscBlockZero := by rfl

/-- Diagonal `2 × 2` block of `oscDerivBlock`: `oscDerivBlock ω r r = ω • oscBlockI2`. -/
@[simp, grind =]
theorem oscDerivBlock_self (ω : ℝ) (r : ℕ) : oscDerivBlock ω r r = ω • oscBlockI2 := by
  simp [oscDerivBlock_def]

/-- Off-diagonal odd-distance `2 × 2` block of `oscDerivBlock`: `(2r + 1) • oscBlockI1`. -/
theorem oscDerivBlock_of_lt_odd (ω : ℝ) {r c : ℕ} (hrc : r < c) (hodd : Odd (c - r)) :
    oscDerivBlock ω r c = (2 * (r : ℝ) + 1) • oscBlockI1 := by
  simp [oscDerivBlock_def, hrc.ne, hrc, hodd]

/-- Subdiagonal `2 × 2` block of `oscDerivBlock` (`c < r`): `oscBlockZero`. -/
theorem oscDerivBlock_of_gt (ω : ℝ) {r c : ℕ} (hcr : c < r) :
    oscDerivBlock ω r c = oscBlockZero := by
  simp [oscDerivBlock_def, hcr.ne', not_lt_of_gt hcr]

/-- The `2(N + 1) × 2(N + 1)` oscillatory derivative matrix $\mathbf{D}$ assembled from the `2 × 2`
blocks `oscDerivBlock ω (i / 2) (j / 2)`. -/
def oscDerivMatrix (ω : ℝ) (N : ℕ) :
    Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  Matrix.of fun i j ↦
    oscDerivBlock ω (i.val / 2) (j.val / 2)
      ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
      ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩

lemma oscDerivMatrix_def (ω : ℝ) (N : ℕ) :
    oscDerivMatrix ω N =
      Matrix.of fun i j ↦
        oscDerivBlock ω (i.val / 2) (j.val / 2)
          ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
          ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩ := by rfl

@[simp, grind =]
theorem oscDerivMatrix_apply (ω : ℝ) (N : ℕ) (i j : Fin (2 * (N + 1))) :
    oscDerivMatrix ω N i j =
      oscDerivBlock ω (i.val / 2) (j.val / 2)
        ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
        ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩ := by rfl

/-- Block-indexed extraction of `oscDerivMatrix ω N` at block row `r`, block column `c`, and
intra-block indices `u, v : Fin 2`. -/
theorem oscDerivMatrix_block (ω : ℝ) (N : ℕ) (r c : Fin (N + 1)) (u v : Fin 2) :
    oscDerivMatrix ω N ⟨2 * r.val + u.val, by omega⟩ ⟨2 * c.val + v.val, by omega⟩ =
      oscDerivBlock ω r.val c.val u v := by
  simp only [oscDerivMatrix_apply]
  have hu := u.isLt; have hv := v.isLt
  congr 1 <;> first | omega | exact Fin.ext (by dsimp; omega)

private lemma oscDerivMatrix_even_even (ω : ℝ) (N : ℕ) (r c : Fin (N + 1)) :
    oscDerivMatrix ω N ⟨2 * r.val, by omega⟩ ⟨2 * c.val, by omega⟩ =
      if r.val < c.val ∧ Odd (c.val - r.val) then 2 * (r.val : ℝ) + 1 else 0 := by
  have hb := oscDerivMatrix_block ω N r c 0 0
  simp only [Fin.val_zero, add_zero, oscDerivBlock_def] at hb
  rw [hb]; split_ifs <;> first | omega | simp

private lemma oscDerivMatrix_even_odd (ω : ℝ) (N : ℕ) (r c : Fin (N + 1)) :
    oscDerivMatrix ω N ⟨2 * r.val, by omega⟩ ⟨2 * c.val + 1, by omega⟩ =
      if r.val = c.val then ω else 0 := by
  have hb := oscDerivMatrix_block ω N r c 0 1
  simp only [Fin.val_zero, Fin.val_one, add_zero, oscDerivBlock_def] at hb
  rw [hb]; split_ifs <;> simp

private lemma oscDerivMatrix_odd_even (ω : ℝ) (N : ℕ) (r c : Fin (N + 1)) :
    oscDerivMatrix ω N ⟨2 * r.val + 1, by omega⟩ ⟨2 * c.val, by omega⟩ =
      if r.val = c.val then -ω else 0 := by
  have hb := oscDerivMatrix_block ω N r c 1 0
  simp only [Fin.val_zero, Fin.val_one, add_zero, oscDerivBlock_def] at hb
  rw [hb]; split_ifs <;> simp

private lemma oscDerivMatrix_odd_odd (ω : ℝ) (N : ℕ) (r c : Fin (N + 1)) :
    oscDerivMatrix ω N ⟨2 * r.val + 1, by omega⟩ ⟨2 * c.val + 1, by omega⟩ =
      if r.val < c.val ∧ Odd (c.val - r.val) then 2 * (r.val : ℝ) + 1 else 0 := by
  have hb := oscDerivMatrix_block ω N r c 1 1
  simp only [Fin.val_one, oscDerivBlock_def] at hb
  rw [hb]; split_ifs <;> first | omega | simp

/-- `oscDerivMatrix ω N` is `2 × 2`-block upper-triangular with respect to `i ↦ i.val / 2`. -/
theorem oscDerivMatrix_blockTriangular (ω : ℝ) (N : ℕ) :
    (oscDerivMatrix ω N).BlockTriangular (fun i : Fin (2 * (N + 1)) ↦ i.val / 2) := by
  intro i j hij
  rw [oscDerivMatrix_apply, oscDerivBlock_of_gt ω hij, oscBlockZero_apply]

/-- Explicit sub-block vanishing for `oscDerivMatrix ω N` whenever `j.val / 2 < i.val / 2`. -/
theorem oscDerivMatrix_apply_eq_zero_of_div_lt (ω : ℝ) (N : ℕ)
    {i j : Fin (2 * (N + 1))} (hij : j.val / 2 < i.val / 2) :
    oscDerivMatrix ω N i j = 0 :=
  oscDerivMatrix_blockTriangular ω N hij

/-- Exact determinant of `oscDerivMatrix ω N`: $\det \mathbf{D} = \omega^{2(N + 1)}$. -/
theorem det_oscDerivMatrix (ω : ℝ) (N : ℕ) :
    (oscDerivMatrix ω N).det = ω ^ (2 * (N + 1)) := by
  let b : Fin (2 * (N + 1)) → Fin (N + 1) := fun i ↦ ⟨i.val / 2, by omega⟩
  have hbt : (oscDerivMatrix ω N).BlockTriangular b := fun i j hij ↦
    oscDerivMatrix_blockTriangular ω N (Fin.lt_def.mp hij)
  rw [hbt.det_fintype]
  have hdiag : ∀ k : Fin (N + 1), ((oscDerivMatrix ω N).toSquareBlock b k).det = ω ^ 2 := fun k ↦ by
    let e : Fin 2 ≃ {i : Fin (2 * (N + 1)) // b i = k} :=
      { toFun := fun u ↦ ⟨⟨2 * k.val + u.val, by omega⟩, Fin.ext (by dsimp [b]; omega)⟩
        invFun := fun i ↦ ⟨i.1.val % 2, Nat.mod_lt _ (by norm_num)⟩
        left_inv := fun u ↦ Fin.ext (by have := u.isLt; dsimp; omega)
        right_inv := fun i ↦ by
          ext; have hi : i.1.val / 2 = k.val := congr_arg Fin.val i.2
          have := i.1.isLt; dsimp; omega }
    rw [← Matrix.det_reindex_self e.symm ((oscDerivMatrix ω N).toSquareBlock b k)]
    have hsub : Matrix.reindex e.symm e.symm ((oscDerivMatrix ω N).toSquareBlock b k) =
        ω • oscBlockI2 := by
      ext u v
      change oscDerivMatrix ω N ⟨2 * k.val + u.val, by omega⟩ ⟨2 * k.val + v.val, by omega⟩ =
        (ω • oscBlockI2) u v
      rw [oscDerivMatrix_block ω N k k u v, oscDerivBlock_self]
    rw [hsub, det_smul_oscBlockI2]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- `oscDerivMatrix ω N` is invertible (`IsUnit`) for every nonzero frequency `ω ≠ 0`. -/
theorem isUnit_oscDerivMatrix {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    IsUnit (oscDerivMatrix ω N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_oscDerivMatrix, isUnit_iff_ne_zero]
  exact pow_ne_zero _ hω

private lemma eval_derivative_legendre_eq_fin_sum (N : ℕ) (c : Fin (N + 1)) (x : ℝ) :
    (derivative (legendre c.val)).eval x =
      ∑ r : Fin (N + 1),
        (if r.val < c.val ∧ Odd (c.val - r.val) then (2 * (r.val : ℝ) + 1) else 0) *
          (legendre r.val).eval x := by
  rw [derivative_legendre_eq_sum_odd c.val, eval_finsetSum]
  simp only [eval_mul, eval_C]
  let f : ℕ → ℝ := fun r ↦
    (if r < c.val ∧ Odd (c.val - r) then (2 * (r : ℝ) + 1) else 0) * (legendre r).eval x
  rw [show (∑ r : Fin (N + 1),
      (if r.val < c.val ∧ Odd (c.val - r.val) then (2 * (r.val : ℝ) + 1) else 0) *
        (legendre r.val).eval x) = ∑ r : Fin (N + 1), f r.val from rfl,
    Fin.sum_univ_eq_sum_range f (N + 1)]
  dsimp only [f]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hr, hodd⟩ ↦ ⟨hr.trans c.isLt, hr, hodd⟩, fun ⟨_, hr, hodd⟩ ↦ ⟨hr, hodd⟩⟩

/-- Pointwise `HasDerivAt` of each Legendre-trigonometric basis function expressed via the transpose
$\mathbf{D}^T$ acting on the basis evaluation vector. -/
theorem hasDerivAt_legendreTrigFun_eq_transpose_mulVec (ω : ℝ) (N : ℕ)
    (j : Fin (2 * (N + 1))) (x : ℝ) :
    HasDerivAt (legendreTrigFun ω j.val)
      (((oscDerivMatrix ω N)ᵀ *ᵥ fun i ↦ legendreTrigFun ω i.val x) j) x := by
  rcases Nat.even_or_odd' j.val with ⟨c, hc | hc⟩
  · let cFin : Fin (N + 1) := ⟨c, by omega⟩
    have hj : j = ⟨2 * cFin.val, by omega⟩ := Fin.ext hc
    rw [hc, show legendreTrigFun ω (2 * c) = oscPolyTrig ω (legendre c) 0 by
      ext t; simp [oscPolyTrig_apply]]
    refine (hasDerivAt_oscPolyTrig ω (legendre c) 0 x).congr_deriv ?_
    simp only [oscPolyTrig_apply, derivative_zero, mul_zero, add_zero, zero_sub, eval_neg,
      eval_mul, eval_C, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [sum_fin_two_mul, hj]
    simp_rw [oscDerivMatrix_even_even, oscDerivMatrix_odd_even, legendreTrigFun_two_mul,
      legendreTrigFun_two_mul_add_one, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← eval_derivative_legendre_eq_fin_sum N cFin x]
    simp only [ite_mul, zero_mul]; simp_rw [← Fin.ext_iff]; rw [Finset.sum_ite_eq']; simp [cFin]
  · let cFin : Fin (N + 1) := ⟨c, by omega⟩
    have hj : j = ⟨2 * cFin.val + 1, by omega⟩ := Fin.ext hc
    rw [hc, show legendreTrigFun ω (2 * c + 1) = oscPolyTrig ω 0 (legendre c) by
      ext t; simp [oscPolyTrig_apply]]
    refine (hasDerivAt_oscPolyTrig ω 0 (legendre c) x).congr_deriv ?_
    simp only [oscPolyTrig_apply, derivative_zero, zero_add, mul_zero, sub_zero, eval_mul,
      eval_C, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [sum_fin_two_mul, hj]
    simp_rw [oscDerivMatrix_even_odd, oscDerivMatrix_odd_odd, legendreTrigFun_two_mul,
      legendreTrigFun_two_mul_add_one, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul _ _ (Real.sin (ω * x)),
      ← eval_derivative_legendre_eq_fin_sum N cFin x]
    simp only [ite_mul, zero_mul]; simp_rw [← Fin.ext_iff]; rw [Finset.sum_ite_eq']; simp [cFin]

/-- Basis-vector transpose identity: the column vector of derivatives of `legendreTrigFun ω` equals
$\mathbf{D}^T$ times the column vector of `legendreTrigFun ω` evaluations. -/
theorem deriv_legendreTrigFun_eq_transpose_mulVec (ω : ℝ) (N : ℕ) (x : ℝ) :
    (fun i : Fin (2 * (N + 1)) ↦ deriv (legendreTrigFun ω i.val) x) =
      (oscDerivMatrix ω N)ᵀ *ᵥ fun i ↦ legendreTrigFun ω i.val x :=
  funext fun j ↦ (hasDerivAt_legendreTrigFun_eq_transpose_mulVec ω N j x).deriv

/-- Coordinate differentiation theorem in the Legendre-trigonometric family (`HasDerivAt` form):
for every frequency `ω`, degree bound `N`, coordinate vector `fVec`, and `x : ℝ`, differentiating
$\sum_i f_i L_i(t)$ multiplies the coordinate vector by `oscDerivMatrix ω N` ($\mathbf{D} f = g$).
-/
theorem hasDerivAt_sum_legendreTrigFun (ω : ℝ) (N : ℕ)
    (fVec : Fin (2 * (N + 1)) → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑ i : Fin (2 * (N + 1)), fVec i * legendreTrigFun ω i.val t)
      (∑ i : Fin (2 * (N + 1)), (oscDerivMatrix ω N *ᵥ fVec) i * legendreTrigFun ω i.val x) x := by
  refine (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_legendreTrigFun_eq_transpose_mulVec ω N j x).const_mul (fVec j)).congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate differentiation theorem in the Legendre-trigonometric family (`deriv` form). -/
theorem deriv_sum_legendreTrigFun (ω : ℝ) (N : ℕ)
    (fVec : Fin (2 * (N + 1)) → ℝ) (x : ℝ) :
    deriv (fun t ↦ ∑ i : Fin (2 * (N + 1)), fVec i * legendreTrigFun ω i.val t) x =
      ∑ i : Fin (2 * (N + 1)), (oscDerivMatrix ω N *ᵥ fVec) i * legendreTrigFun ω i.val x :=
  (hasDerivAt_sum_legendreTrigFun ω N fVec x).deriv

private lemma degree_derivative_lt_succ {P : ℝ[X]} {N : ℕ}
    (hP : P.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    (derivative P).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · exact (degree_derivative_lt hP0).trans hP

private lemma degree_C_mul_lt_succ (c : ℝ) {P : ℝ[X]} {N : ℕ}
    (hP : P.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    (C c * P).degree < ((N + 1 : ℕ) : WithBot ℕ) :=
  (degree_mul_le (C c) P).trans_lt (add_lt_of_nonpos_of_lt degree_C_le hP)

/-- Every function in `oscTrigSpan ω N` is everywhere differentiable on `ℝ`. -/
theorem differentiable_of_mem_oscTrigSpan {ω : ℝ} {N : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ oscTrigSpan ω N) : Differentiable ℝ f := by
  obtain ⟨P, Q, _, _, rfl⟩ := (mem_oscTrigSpan_iff ω N f).mp hf
  exact fun x ↦ (hasDerivAt_oscPolyTrig ω P Q x).differentiableAt

/-- `oscTrigSpan ω N` is invariant under `deriv` for all `ω : ℝ` and `N : ℕ`. -/
theorem deriv_mem_oscTrigSpan {ω : ℝ} {N : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ oscTrigSpan ω N) : deriv f ∈ oscTrigSpan ω N := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := (mem_oscTrigSpan_iff ω N f).mp hf
  rw [show deriv (oscPolyTrig ω P Q) =
      oscPolyTrig ω (derivative P + C ω * Q) (derivative Q - C ω * P) from
    funext fun x ↦ (hasDerivAt_oscPolyTrig ω P Q x).deriv]
  exact (mem_oscTrigSpan_iff ω N _).mpr ⟨derivative P + C ω * Q, derivative Q - C ω * P,
    (degree_add_le _ _).trans_lt (max_lt (degree_derivative_lt_succ hP)
      (degree_C_mul_lt_succ ω hQ)),
    (degree_sub_le _ _).trans_lt (max_lt (degree_derivative_lt_succ hQ)
      (degree_C_mul_lt_succ ω hP)), rfl⟩

/-- The differentiation operator restricted to a linear endomorphism of `oscTrigSpan ω N`. -/
def oscDerivEndo (ω : ℝ) (N : ℕ) : Module.End ℝ (oscTrigSpan ω N) where
  toFun f := ⟨deriv f.1, deriv_mem_oscTrigSpan f.2⟩
  map_add' f g := Subtype.ext <| funext fun x ↦
    deriv_add (differentiable_of_mem_oscTrigSpan f.2 x) (differentiable_of_mem_oscTrigSpan g.2 x)
  map_smul' c f := Subtype.ext <| funext fun x ↦
    deriv_const_smul c (differentiable_of_mem_oscTrigSpan f.2 x)

lemma oscDerivEndo_def (ω : ℝ) (N : ℕ) (f : oscTrigSpan ω N) :
    oscDerivEndo ω N f = ⟨deriv f.1, deriv_mem_oscTrigSpan f.2⟩ := by rfl

@[simp, grind =]
theorem coe_oscDerivEndo_apply (ω : ℝ) (N : ℕ) (f : oscTrigSpan ω N) :
    ((oscDerivEndo ω N f : oscTrigSpan ω N) : ℝ → ℝ) = deriv (f : ℝ → ℝ) := by rfl

/-- The matrix of `oscDerivEndo ω N` in `legendreTrigBasis hω N` is `oscDerivMatrix ω N`. -/
theorem toMatrix_legendreTrigBasis_oscDerivEndo {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    LinearMap.toMatrix (legendreTrigBasis hω N) (legendreTrigBasis hω N) (oscDerivEndo ω N) =
      oscDerivMatrix ω N := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hcol : oscDerivEndo ω N (legendreTrigBasis hω N j) =
      ∑ r : Fin (2 * (N + 1)), oscDerivMatrix ω N r j • legendreTrigBasis hω N r := by
    ext x
    simp only [coe_oscDerivEndo_apply, coe_legendreTrigBasis, Submodule.coe_sum,
      SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have htr := congr_fun (deriv_legendreTrigFun_eq_transpose_mulVec ω N x) j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using htr
  rw [hcol]
  exact basis_repr_sum_smul (legendreTrigBasis hω N) (fun r ↦ oscDerivMatrix ω N r j) i

/-- Coordinate action of `oscDerivEndo ω N` in `legendreTrigBasis hω N`: multiplying the
`legendreTrigBasis`-coordinate vector of `f` by `oscDerivMatrix ω N` yields the coordinate vector
of `oscDerivEndo ω N f`. -/
theorem oscDerivMatrix_mulVec_repr_legendreTrigBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (f : oscTrigSpan ω N) :
    oscDerivMatrix ω N *ᵥ (legendreTrigBasis hω N).repr f =
      (legendreTrigBasis hω N).repr (oscDerivEndo ω N f) := by
  rw [← toMatrix_legendreTrigBasis_oscDerivEndo hω N]
  exact LinearMap.toMatrix_mulVec_repr (legendreTrigBasis hω N) (legendreTrigBasis hω N)
    (oscDerivEndo ω N) f

/-- Pointwise `HasDerivAt` formula for a finite linear combination in any basis of
`oscTrigSpan ω N` via the matrix of `oscDerivEndo ω N`. -/
theorem hasDerivAt_sum_basis_oscTrigSpan {ω : ℝ} {N : ℕ}
    (b : Module.Basis (Fin (2 * (N + 1))) ℝ (oscTrigSpan ω N))
    (c : Fin (2 * (N + 1)) → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑ i : Fin (2 * (N + 1)), c i * (b i : ℝ → ℝ) t)
      (∑ i : Fin (2 * (N + 1)),
        (LinearMap.toMatrix b b (oscDerivEndo ω N) *ᵥ c) i * (b i : ℝ → ℝ) x) x := by
  let fSub : oscTrigSpan ω N := ∑ i : Fin (2 * (N + 1)), c i • b i
  have hf_eq : (fun t ↦ ∑ i : Fin (2 * (N + 1)), c i * (b i : ℝ → ℝ) t) = (fSub : ℝ → ℝ) := by
    ext t; simp [fSub, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrepr : (b.repr fSub : Fin (2 * (N + 1)) → ℝ) = c :=
    funext fun i ↦ basis_repr_sum_smul b c i
  have hvec := LinearMap.toMatrix_mulVec_repr b b (oscDerivEndo ω N) fSub
  rw [hrepr] at hvec
  have hd_eq : (∑ i : Fin (2 * (N + 1)),
        (LinearMap.toMatrix b b (oscDerivEndo ω N) *ᵥ c) i * (b i : ℝ → ℝ) x) =
      deriv (fSub : ℝ → ℝ) x := by
    have hs := congr_arg (fun g : oscTrigSpan ω N ↦ (g : ℝ → ℝ) x)
      (b.sum_repr (oscDerivEndo ω N fSub))
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      coe_oscDerivEndo_apply] at hs
    rw [← hs]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [congr_fun hvec i]
  rw [hf_eq, hd_eq]
  exact (differentiable_of_mem_oscTrigSpan fSub.2 x).hasDerivAt

private lemma oscDerivEndo_monomialTrigBasis_two_mul {ω : ℝ} (hω : ω ≠ 0) {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    oscDerivEndo ω N (monomialTrigBasis hω N ⟨2 * k, by omega⟩) =
      (k : ℝ) • monomialTrigBasis hω N ⟨2 * (k - 1), by omega⟩ +
        (-ω) • monomialTrigBasis hω N ⟨2 * k + 1, by omega⟩ := by
  ext x
  simp only [coe_oscDerivEndo_apply, coe_monomialTrigBasis, Submodule.coe_add, SetLike.val_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show monomialTrigFun ω (2 * k) = oscPolyTrig ω (X ^ k) 0 by
    ext t; simp [oscPolyTrig_apply], (hasDerivAt_oscPolyTrig ω (X ^ k) 0 x).deriv]
  simp only [oscPolyTrig_apply, derivative_X_pow, derivative_zero, eval_mul, eval_C, eval_X,
    eval_pow, eval_neg, mul_zero, add_zero, zero_sub, monomialTrigFun_two_mul,
    monomialTrigFun_two_mul_add_one]; ring

/-- In `monomialTrigBasis hω N` (`N ≥ 1`), the `(0, 2)` entry of `oscDerivEndo ω N` is `1`. -/
theorem toMatrix_monomialTrigBasis_oscDerivEndo_block_zero_one {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (hN : 1 ≤ N) :
    LinearMap.toMatrix (monomialTrigBasis hω N) (monomialTrigBasis hω N) (oscDerivEndo ω N)
      ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 := by
  rw [LinearMap.toMatrix_apply, oscDerivEndo_monomialTrigBasis_two_mul hω (k := 1) le_rfl hN,
    map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]; simp

/-- In `monomialTrigBasis hω 2`, the `(0, 4)` entry of `oscDerivEndo ω 2` is `0`. -/
theorem toMatrix_monomialTrigBasis_oscDerivEndo_entry_zero_four {ω : ℝ} (hω : ω ≠ 0) :
    LinearMap.toMatrix (monomialTrigBasis hω 2) (monomialTrigBasis hω 2) (oscDerivEndo ω 2)
      ⟨0, by omega⟩ ⟨4, by omega⟩ = 0 := by
  rw [LinearMap.toMatrix_apply, oscDerivEndo_monomialTrigBasis_two_mul hω (k := 2) (by omega)
    le_rfl, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]; simp

/-- In `monomialTrigBasis hω 2`, the `(2, 4)` entry of `oscDerivEndo ω 2` is `2`. -/
theorem toMatrix_monomialTrigBasis_oscDerivEndo_entry_two_four {ω : ℝ} (hω : ω ≠ 0) :
    LinearMap.toMatrix (monomialTrigBasis hω 2) (monomialTrigBasis hω 2) (oscDerivEndo ω 2)
      ⟨2, by omega⟩ ⟨4, by omega⟩ = 2 := by
  rw [LinearMap.toMatrix_apply, oscDerivEndo_monomialTrigBasis_two_mul hω (k := 2) (by omega)
    le_rfl, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]; simp

/-- Explicit `(2, 4)` entry of `oscDerivMatrix ω 2`: `oscDerivMatrix ω 2 2 4 = 3`. -/
theorem oscDerivMatrix_entry_two_four (ω : ℝ) :
    oscDerivMatrix ω 2 ⟨2, by omega⟩ ⟨4, by omega⟩ = 3 := by
  have h := oscDerivMatrix_even_even ω 2 ⟨1, by omega⟩ ⟨2, by omega⟩
  norm_num [Nat.odd_iff] at h; exact h

/-- For every nonzero frequency `ω ≠ 0`, the matrix of `oscDerivEndo ω 2` in `monomialTrigBasis`
does not equal `oscDerivMatrix ω 2`, witnessed at entry `(2, 4)` (`2 ≠ 3`). -/
theorem toMatrix_monomialTrigBasis_oscDerivEndo_ne_oscDerivMatrix_forall {ω : ℝ} (hω : ω ≠ 0) :
    LinearMap.toMatrix (monomialTrigBasis hω 2) (monomialTrigBasis hω 2) (oscDerivEndo ω 2) ≠
      oscDerivMatrix ω 2 := by
  intro heq
  have h2 := toMatrix_monomialTrigBasis_oscDerivEndo_entry_two_four hω
  rw [heq, oscDerivMatrix_entry_two_four] at h2; norm_num at h2

end DerivativeMatrix

section ConventionDisproofs

/-- Counterexample at `ω = 2π` (`m = 1`), `N = 2`, `x = 1/2`: applying `oscDerivMatrix (2 * π) 2`
to the fifth unit vector `e₄` (representing $x^2 \cos(2\pi x)$ in `monomialTrigFun`) evaluates in
the monomial-trigonometric family to `-3/2` rather than the true derivative `-1`, confirming that
`oscDerivMatrix` is with respect to `legendreTrigBasis` rather than `monomialTrigBasis`. -/
theorem oscDerivMatrix_ne_monomialTrigBasis_deriv :
    (∑ i : Fin (2 * (2 + 1)),
        (oscDerivMatrix (2 * π) 2 *ᵥ Pi.single (⟨4, by omega⟩ : Fin (2 * (2 + 1))) 1) i *
          monomialTrigFun (2 * π) i.val (1 / 2)) ≠
      deriv (fun x : ℝ ↦ x ^ 2 * Real.cos (2 * π * x)) (1 / 2) := by
  have hlhs : (∑ i : Fin (2 * (2 + 1)),
      (oscDerivMatrix (2 * π) 2 *ᵥ Pi.single (⟨4, by omega⟩ : Fin (2 * (2 + 1))) 1) i *
        monomialTrigFun (2 * π) i.val (1 / 2)) = -(3 / 2 : ℝ) := by
    have h4 : (⟨4, by omega⟩ : Fin (2 * (2 + 1))) = ⟨2 * (2 : Fin 3).val, by omega⟩ := rfl
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, h4]
    rw [sum_fin_two_mul 3]
    simp only [monomialTrigFun_two_mul, monomialTrigFun_two_mul_add_one]
    rw [Fin.sum_univ_three]
    simp only [oscDerivMatrix_even_even, oscDerivMatrix_odd_even]
    norm_num [Nat.odd_iff, show (2 * π : ℝ) * (1 / 2 : ℝ) = π by ring]
  have hrhs : deriv (fun x : ℝ ↦ x ^ 2 * Real.cos (2 * π * x)) (1 / 2) = -1 := by
    rw [show (fun x : ℝ ↦ x ^ 2 * Real.cos (2 * π * x)) = oscPolyTrig (2 * π) (X ^ 2) 0 by
      ext x; simp [oscPolyTrig_apply]]
    rw [(hasDerivAt_oscPolyTrig (2 * π) (X ^ 2) 0 (1 / 2)).deriv]
    simp only [oscPolyTrig_apply, derivative_X_sq, mul_zero, add_zero, derivative_zero, zero_sub,
      eval_neg, eval_mul, eval_C, eval_X, show (2 * π : ℝ) * (1 / 2 : ℝ) = π by ring,
      Real.cos_pi, Real.sin_pi]; ring
  rw [hlhs, hrhs]; norm_num

/-- Matrix-level corollary at `ω = 2π`, `N = 2`: the matrix of `oscDerivEndo (2 * π) 2` in
`monomialTrigBasis` does not equal `oscDerivMatrix (2 * π) 2`. -/
theorem toMatrix_monomialTrigBasis_oscDerivEndo_ne_oscDerivMatrix :
    LinearMap.toMatrix
        (monomialTrigBasis (mul_ne_zero two_ne_zero Real.pi_ne_zero) 2)
        (monomialTrigBasis (mul_ne_zero two_ne_zero Real.pi_ne_zero) 2)
        (oscDerivEndo (2 * π) 2) ≠
      oscDerivMatrix (2 * π) 2 := by
  intro heq
  let hω : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let j4 : Fin (2 * (2 + 1)) := ⟨4, by omega⟩
  have hrepr : oscDerivMatrix (2 * π) 2 *ᵥ Pi.single j4 (1 : ℝ) =
      (monomialTrigBasis hω 2).repr (oscDerivEndo (2 * π) 2 (monomialTrigBasis hω 2 j4)) := by
    have hm := LinearMap.toMatrix_mulVec_repr (monomialTrigBasis hω 2) (monomialTrigBasis hω 2)
      (oscDerivEndo (2 * π) 2) (monomialTrigBasis hω 2 j4)
    rw [heq] at hm
    have hsingle :
        ((monomialTrigBasis hω 2).repr (monomialTrigBasis hω 2 j4) : Fin (2 * (2 + 1)) → ℝ) =
          Pi.single j4 1 := by
      ext i; simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
    rwa [hsingle] at hm
  have heval := congr_arg (fun g : oscTrigSpan (2 * π) 2 ↦ (g : ℝ → ℝ) (1 / 2))
    ((monomialTrigBasis hω 2).sum_repr (oscDerivEndo (2 * π) 2 (monomialTrigBasis hω 2 j4)))
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coe_monomialTrigBasis, coe_oscDerivEndo_apply] at heval
  have hmb4 : monomialTrigFun (2 * π) j4.val = fun x : ℝ ↦ x ^ 2 * Real.cos (2 * π * x) :=
    funext (monomialTrigFun_two_mul (2 * π) 2)
  rw [← hrepr, hmb4] at heval
  exact oscDerivMatrix_ne_monomialTrigBasis_deriv heval

/-- Counterexample at `ω = 2π`, `N = 2`, `x = 0`: multiplying the basis evaluation column vector
directly by `oscDerivMatrix (2 * π) 2` without transpose yields `-2π` in component `1`, whereas
`d/dx(sin(2π x))|_{x=0} = +2π`. -/
theorem oscDerivMatrix_mulVec_basis_ne_deriv_at_zero :
    (oscDerivMatrix (2 * π) 2 *ᵥ fun i ↦ legendreTrigFun (2 * π) i.val 0) ⟨1, by omega⟩ ≠
      deriv (legendreTrigFun (2 * π) 1) 0 := by
  have h1 : (⟨1, by omega⟩ : Fin (2 * (2 + 1))) = ⟨2 * (0 : Fin 3).val + 1, by omega⟩ := rfl
  have hlhs :
      (oscDerivMatrix (2 * π) 2 *ᵥ fun i ↦ legendreTrigFun (2 * π) i.val 0) ⟨1, by omega⟩ =
        -(2 * π) := by
    simp only [Matrix.mulVec, dotProduct, h1]
    rw [sum_fin_two_mul 3]
    simp only [oscDerivMatrix_odd_even, legendreTrigFun_two_mul, legendreTrigFun_two_mul_add_one,
      mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero]
    rw [Fin.sum_univ_three]; norm_num
  have hrhs : deriv (legendreTrigFun (2 * π) 1) 0 = 2 * π := by
    have htr := congr_fun (deriv_legendreTrigFun_eq_transpose_mulVec (2 * π) 2 0) ⟨1, by omega⟩
    dsimp only at htr; rw [htr]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h1]
    rw [sum_fin_two_mul 3]
    simp only [oscDerivMatrix_even_odd, legendreTrigFun_two_mul, legendreTrigFun_two_mul_add_one,
      mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero]
    rw [Fin.sum_univ_three]; norm_num
  rw [hlhs, hrhs]; linarith [Real.pi_pos]

/-- Explicit subdiagonal entry `(1, 0)` of `oscDerivMatrix (2 * π) 2`:
`oscDerivMatrix (2 * π) 2 1 0 = -(2 * π)`. -/
theorem oscDerivMatrix_entry_one_zero :
    oscDerivMatrix (2 * π) 2 ⟨1, by omega⟩ ⟨0, by omega⟩ = -(2 * π) := by simp

/-- At `ω = 2π`, `N = 2`, the subdiagonal entry `(1, 0)` of `oscDerivMatrix (2 * π) 2` is nonzero,
so `oscDerivMatrix (2 * π) 2` is `2 × 2`-block upper-triangular rather than scalar
upper-triangular. -/
theorem oscDerivMatrix_not_upperTriangular :
    oscDerivMatrix (2 * π) 2 ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 ∧
      ¬ (oscDerivMatrix (2 * π) 2).IsUpperTriangular := by
  have hne : oscDerivMatrix (2 * π) 2 ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
    rw [oscDerivMatrix_entry_one_zero]; linarith [Real.pi_pos]
  exact ⟨hne, fun hut ↦ hne (hut (by decide))⟩

end ConventionDisproofs

end Papers.arxiv_2301_07538
