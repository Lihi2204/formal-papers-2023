module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15578.TemperedDistributions
public import Papers.arxiv_2306_15578.PolynomialBounds

import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Distributional Calculus and Fourier Symbol Identities on $\mathbb{T}^m \times \mathbb{R}^n$

This module formalizes multiplication by smooth multipliers of uniform polynomial growth and
partial differentiation on $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$,
the distributional partial and mixed Fourier derivative/monomial identities from Section 2
(lines 390–395) of `arXiv:2306.15578`, the conjugation automorphisms $\Psi_a$ and $\Psi_q$ on
$\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ from Section 3.2, and regularity transfer for
1D polynomial differential symbols.

## Main declarations

* `Papers.«arxiv-2306.15578».distribMulTempGrowth`: continuous multiplication $u \mapsto g u$ on
  $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ for `IsUniformTempGrowthSmooth g`.
* `Papers.«arxiv-2306.15578».distribPderivTCLM`, `Papers.«arxiv-2306.15578».distribPderivXCLM`,
  `Papers.«arxiv-2306.15578».distribPartialDerivTorusEuclidCLM`: distributional partial derivatives
  $\partial_{t_i} u$, $\partial_{x_j} u$, and $\partial_t^\alpha \partial_x^\beta u$.
* `Papers.«arxiv-2306.15578».distribPartialFourierTorus_distribPartialDerivTorus`,
  `Papers.«arxiv-2306.15578».distribPartialFourierRn_distribPartialDerivEuclid`,
  `Papers.«arxiv-2306.15578».distribPartialFourierRn_mul_negI_euclidMonomial`: the three
  distributional Fourier derivative/monomial identities from Section 2 (lines 392–394).
* `Papers.«arxiv-2306.15578».psiADistrib`, `Papers.«arxiv-2306.15578».psiQDistrib`:
  distributional automorphisms induced by $e^{i\xi A(t)}$ and $e^{Q(t)}$ preserving regularity in
  $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$.
* `Papers.«arxiv-2306.15578».isRegularSchwartzDistrib_of_polySymbol_dvd`: regularity transfer
  $L u = f \in \mathcal{S}(\mathbb{T}^1 \times \mathbb{R}) \implies u \in \mathcal{S}(\mathbb{T}^1
  \times \mathbb{R})$ when the mixed Fourier symbol $S(k, \xi)$ is nonvanishing with uniformly
  polynomially bounded $\xi$-derivatives of $S(k, \cdot)^{-1}$.

## Source correspondence

* Section 2, lines 390–395 of `main_atual.tex`:
  distributional multiplication $gu$, partial derivatives $\partial_t^\alpha \partial_x^\beta u$,
  and partial Fourier identities $\mathcal{F}_{\mathbb{T}^m}(\partial_t^\alpha u)(k) =
  (ik)^\alpha \widehat{u}(k)$, $\mathcal{F}_{\mathbb{R}^n}(\partial_x^\beta u) =
  (i\xi)^\beta \widehat{u}$, and $\mathcal{F}_{\mathbb{R}^n}((-ix)^\gamma u) =
  \partial_\xi^\gamma \widehat{u}$.
* Section 3.1, lines 513–518: regularity transfer from symbol invertibility and derivative bounds.
* Section 3.2, lines 638–703: distributional operators $\Psi_a$ and $\Psi_q$ as automorphisms of
  $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ preserving $\mathcal{S}(\mathbb{T}^1 \times
  \mathbb{R})$.
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform LineDeriv Manifold
  NNReal Real RealInnerProductSpace SchwartzMap
open scoped Papers.arxiv_2306_15578

/-! ### Section 1: Distributional Multiplication and Partial Derivatives -/

/-- Multiplication $u \mapsto g \cdot u$ on $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ by a
smooth multiplier $g$ of uniform polynomial growth, defined by duality
$\langle g u, f \rangle = \langle u, g f \rangle$. -/
@[expose] def distribMulTempGrowth {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) :
    TorusEuclidDistrib m n →L[ℂ] TorusEuclidDistrib m n :=
  (mulTempGrowthCLM g hg).precomp ℂ

theorem distribMulTempGrowth_def {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribMulTempGrowth g hg u f = u (mulTempGrowthCLM g hg f) := rfl

@[simp, grind =]
theorem distribMulTempGrowth_apply {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribMulTempGrowth g hg u f = u (mulTempGrowthCLM g hg f) := rfl

@[simp]
theorem distribMulTempGrowth_one {m n : ℕ} (u : TorusEuclidDistrib m n) :
    distribMulTempGrowth (1 : Torus m × Euclid n → ℂ)
      (isUniformTempGrowthSmooth_const 1) u = u := by
  ext f; simp

theorem distribMulTempGrowth_mul {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsUniformTempGrowthSmooth g₁) (hg₂ : IsUniformTempGrowthSmooth g₂)
    (u : TorusEuclidDistrib m n) :
    distribMulTempGrowth (g₁ * g₂) (hg₁.mul hg₂) u =
      distribMulTempGrowth g₂ hg₂ (distribMulTempGrowth g₁ hg₁ u) := by
  ext f
  simp only [distribMulTempGrowth_apply]
  exact congr_arg u (by rw [mulTempGrowthCLM_mul, ContinuousLinearMap.comp_apply])

theorem distribMulTempGrowth_add {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsUniformTempGrowthSmooth g₁) (hg₂ : IsUniformTempGrowthSmooth g₂)
    (u : TorusEuclidDistrib m n) :
    distribMulTempGrowth (g₁ + g₂) (hg₁.add hg₂) u =
      distribMulTempGrowth g₁ hg₁ u + distribMulTempGrowth g₂ hg₂ u := by
  ext f
  simp only [distribMulTempGrowth_apply, add_apply]
  rw [mulTempGrowthCLM_add, add_apply, map_add]

theorem distribMulTempGrowth_schwartzToDistrib {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) (φ : TorusEuclidSchwartz m n) :
    distribMulTempGrowth g hg (schwartzToDistrib φ) =
      schwartzToDistrib (mulTempGrowthCLM g hg φ) := by
  ext f
  simp only [distribMulTempGrowth_apply, schwartzToDistrib_apply, mulTempGrowthCLM_apply]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  ring

theorem distribMulTempGrowth_isRegularSchwartzDistrib {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) {u : TorusEuclidDistrib m n}
    (hu : IsRegularSchwartzDistrib u) :
    IsRegularSchwartzDistrib (distribMulTempGrowth g hg u) := by
  rcases hu with ⟨φ, rfl⟩
  exact ⟨mulTempGrowthCLM g hg φ, (distribMulTempGrowth_schwartzToDistrib g hg φ).symm⟩

/-- First-order distributional partial derivative $\partial_{t_i} : \mathcal{S}'(\mathbb{T}^m \times
\mathbb{R}^n) \to \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ acting by
$\langle \partial_{t_i} u, f \rangle = -\langle u, \partial_{t_i} f \rangle$. -/
@[expose] def distribPderivTCLM (m n : ℕ) (i : Fin m) :
    TorusEuclidDistrib m n →L[ℂ] TorusEuclidDistrib m n :=
  -((pderivTCLM m n i).precomp ℂ)

theorem distribPderivTCLM_def (m n : ℕ) (i : Fin m) (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribPderivTCLM m n i u f = -u (pderivTCLM m n i f) := rfl

@[simp, grind =]
theorem distribPderivTCLM_apply (m n : ℕ) (i : Fin m) (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribPderivTCLM m n i u f = -u (pderivTCLM m n i f) := rfl

/-- First-order distributional partial derivative $\partial_{x_j} : \mathcal{S}'(\mathbb{T}^m \times
\mathbb{R}^n) \to \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ acting by
$\langle \partial_{x_j} u, f \rangle = -\langle u, \partial_{x_j} f \rangle$. -/
@[expose] def distribPderivXCLM (m n : ℕ) (j : Fin n) :
    TorusEuclidDistrib m n →L[ℂ] TorusEuclidDistrib m n :=
  -((pderivXCLM m n j).precomp ℂ)

theorem distribPderivXCLM_def (m n : ℕ) (j : Fin n) (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribPderivXCLM m n j u f = -u (pderivXCLM m n j f) := rfl

@[simp, grind =]
theorem distribPderivXCLM_apply (m n : ℕ) (j : Fin n) (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribPderivXCLM m n j u f = -u (pderivXCLM m n j f) := rfl

/-- Higher-order distributional partial derivative $\partial_t^\alpha \partial_x^\beta :
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n) \to \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$
acting by $\langle \partial_t^\alpha \partial_x^\beta u, f \rangle =
(-1)^{|\alpha| + |\beta|} \langle u, \partial_t^\alpha \partial_x^\beta f \rangle$. -/
@[expose] def distribPartialDerivTorusEuclidCLM (m n : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ) :
    TorusEuclidDistrib m n →L[ℂ] TorusEuclidDistrib m n :=
  ((-1 : ℂ) ^ (multiIndexLen α + multiIndexLen β)) •
    ((partialDerivTorusEuclidCLM m n α β).precomp ℂ)

theorem distribPartialDerivTorusEuclidCLM_def (m n : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ)
    (u : TorusEuclidDistrib m n) (f : TorusEuclidSchwartz m n) :
    distribPartialDerivTorusEuclidCLM m n α β u f =
      (-1 : ℂ) ^ (multiIndexLen α + multiIndexLen β) *
        u (partialDerivTorusEuclidCLM m n α β f) := rfl

@[simp, grind =]
theorem distribPartialDerivTorusEuclidCLM_apply (m n : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ)
    (u : TorusEuclidDistrib m n) (f : TorusEuclidSchwartz m n) :
    distribPartialDerivTorusEuclidCLM m n α β u f =
      (-1 : ℂ) ^ (multiIndexLen α + multiIndexLen β) *
        u (partialDerivTorusEuclidCLM m n α β f) := rfl

@[simp]
theorem distribPartialDerivTorusEuclidCLM_zero (m n : ℕ) (u : TorusEuclidDistrib m n) :
    distribPartialDerivTorusEuclidCLM m n 0 0 u = u := by
  ext f; simp

theorem distribPartialDerivTorusEuclidCLM_comp (m n : ℕ) (α₁ α₂ : Fin m → ℕ) (β₁ β₂ : Fin n → ℕ)
    (u : TorusEuclidDistrib m n) :
    distribPartialDerivTorusEuclidCLM m n α₁ β₁
        (distribPartialDerivTorusEuclidCLM m n α₂ β₂ u) =
      distribPartialDerivTorusEuclidCLM m n (α₁ + α₂) (β₁ + β₂) u := by
  ext f
  simp only [distribPartialDerivTorusEuclidCLM_apply, multiIndexLen_add]
  have hcomp : partialDerivTorusEuclidCLM m n α₂ β₂ (partialDerivTorusEuclidCLM m n α₁ β₁ f) =
      partialDerivTorusEuclidCLM m n (α₁ + α₂) (β₁ + β₂) f := by
    ext p
    have hfn : (partialDerivTorusEuclidCLM m n α₁ β₁ f : Torus m × Euclid n → ℂ) =
        partialDerivTorusEuclid α₁ β₁ f :=
      funext fun q ↦ partialDerivTorusEuclidCLM_apply m n α₁ β₁ f q
    rw [partialDerivTorusEuclidCLM_apply, partialDerivTorusEuclidCLM_apply, hfn,
      partialDerivTorusEuclid_comp f.smooth α₂ α₁ β₂ β₁, add_comm α₂ α₁, add_comm β₂ β₁]
  rw [hcomp, ← mul_assoc, ← pow_add]
  congr 2
  omega

theorem distribPartialDerivTorusEuclidCLM_single_torus (m n : ℕ) (i : Fin m) :
    distribPartialDerivTorusEuclidCLM m n (Pi.single i 1) 0 = distribPderivTCLM m n i := by
  ext u f
  simp only [distribPartialDerivTorusEuclidCLM_apply, distribPderivTCLM_apply,
    multiIndexLen_single, multiIndexLen_zero, add_zero, pow_one, neg_one_mul]
  congr 2

theorem distribPartialDerivTorusEuclidCLM_single_euclid (m n : ℕ) (j : Fin n) :
    distribPartialDerivTorusEuclidCLM m n 0 (Pi.single j 1) = distribPderivXCLM m n j := by
  ext u f
  simp only [distribPartialDerivTorusEuclidCLM_apply, distribPderivXCLM_apply,
    multiIndexLen_single, multiIndexLen_zero, zero_add, pow_one, neg_one_mul]
  congr 2

private lemma isUniformTempGrowthSmooth_of_schwartz {m n : ℕ} (φ : TorusEuclidSchwartz m n) :
    IsUniformTempGrowthSmooth (φ : Torus m × Euclid n → ℂ) := by
  refine ⟨φ.smooth, fun α β ↦ ?_⟩
  obtain ⟨C, hC⟩ := φ.decay' α β 0
  refine ⟨max C 0, 0, le_max_right C 0, fun t x ↦ ?_⟩
  rw [pow_zero, mul_one]
  have h0 : |euclidMonomial (0 : Fin n → ℕ) x| = 1 := by simp [euclidMonomial_zero]
  have h1 := hC t x
  rw [h0, one_mul] at h1
  exact h1.trans (le_max_left C 0)

theorem distribPderivTCLM_schwartzToDistrib {m n : ℕ} (i : Fin m)
    (φ : TorusEuclidSchwartz m n) :
    distribPderivTCLM m n i (schwartzToDistrib φ) = schwartzToDistrib (pderivTCLM m n i φ) := by
  ext f
  simp only [distribPderivTCLM_apply, schwartzToDistrib_apply, pderivTCLM_apply]
  have h1 := integral_pderivT_mul (φ : Torus m × Euclid n → ℂ)
    (isUniformTempGrowthSmooth_of_schwartz φ) i f
  rw [h1, neg_neg]

theorem distribPderivXCLM_schwartzToDistrib {m n : ℕ} (j : Fin n)
    (φ : TorusEuclidSchwartz m n) :
    distribPderivXCLM m n j (schwartzToDistrib φ) = schwartzToDistrib (pderivXCLM m n j φ) := by
  ext f
  simp only [distribPderivXCLM_apply, schwartzToDistrib_apply, pderivXCLM_apply]
  have h1 := integral_pderivX_mul (φ : Torus m × Euclid n → ℂ)
    (isUniformTempGrowthSmooth_of_schwartz φ) j f
  rw [h1, neg_neg]

theorem distribPartialDerivTorusEuclidCLM_schwartzToDistrib {m n : ℕ} (α : Fin m → ℕ)
    (β : Fin n → ℕ) (φ : TorusEuclidSchwartz m n) :
    distribPartialDerivTorusEuclidCLM m n α β (schwartzToDistrib φ) =
      schwartzToDistrib (partialDerivTorusEuclidCLM m n α β φ) := by
  ext f
  simp only [distribPartialDerivTorusEuclidCLM_apply, schwartzToDistrib_apply,
    partialDerivTorusEuclidCLM_apply]
  rw [integral_partialDerivTorusEuclid_mul (φ : Torus m × Euclid n → ℂ)
    (isUniformTempGrowthSmooth_of_schwartz φ) α β f, ← mul_assoc, ← pow_add,
    show multiIndexLen α + multiIndexLen β + (multiIndexLen α + multiIndexLen β) =
      2 * (multiIndexLen α + multiIndexLen β) by omega,
    pow_mul, neg_one_sq, one_pow, one_mul]

theorem distribPderivTCLM_mul {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) (i : Fin m) (u : TorusEuclidDistrib m n) :
    distribPderivTCLM m n i (distribMulTempGrowth g hg u) =
      distribMulTempGrowth (pderivT i g) (hg.pderivT i) u +
        distribMulTempGrowth g hg (distribPderivTCLM m n i u) := by
  ext f
  simp only [distribPderivTCLM_apply, distribMulTempGrowth_apply, add_apply]
  rw [pderivT_mulTempGrowthCLM hg i f, map_add, neg_add]
  ring

theorem distribPderivXCLM_mul {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) (j : Fin n) (u : TorusEuclidDistrib m n) :
    distribPderivXCLM m n j (distribMulTempGrowth g hg u) =
      distribMulTempGrowth (pderivX j g) (hg.pderivX j) u +
        distribMulTempGrowth g hg (distribPderivXCLM m n j u) := by
  ext f
  simp only [distribPderivXCLM_apply, distribMulTempGrowth_apply, add_apply]
  rw [pderivX_mulTempGrowthCLM hg j f, map_add, neg_add]
  ring

/-! ### Section 2: Distributional Partial Fourier Derivative & Monomial Identities -/

private lemma pderivT_charTensorSchwartz {m n : ℕ} (i : Fin m) (k : Fin m → ℤ)
    (ψ : 𝓢(Euclid n, ℂ)) :
    pderivTCLM m n i (charTensorSchwartz k ψ) =
      (Complex.I * (k i : ℂ)) • charTensorSchwartz k ψ := by
  ext ⟨t, x⟩
  rw [pderivTCLM_apply, TorusEuclidSchwartz.smul_apply, smul_eq_mul]
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hd : HasDerivAt (fun s : ℝ ↦ liftTorusEuclid (charTensorSchwartz k ψ)
      ((τ, x) + s • torusCoverBasis i))
      ((Complex.I * (k i : ℂ)) * charTensorSchwartz k ψ (torusMk τ, x)) 0 := by
    have hfun : (fun s : ℝ ↦ liftTorusEuclid (charTensorSchwartz k ψ)
          ((τ, x) + s • torusCoverBasis i)) =
        fun s : ℝ ↦ Complex.exp ((Complex.I * ∑ r : Fin m, (k r : ℂ) * (τ r : ℂ)) +
          (Complex.I * (k i : ℂ)) * (s : ℂ)) * ψ x := by
      ext s
      have harg : liftTorusEuclid (charTensorSchwartz k ψ) ((τ, x) + s • torusCoverBasis i) =
          charTensorSchwartz k ψ (torusMk (τ + s • (Pi.single i (1 : ℝ) : Fin m → ℝ)), x) := by
        simp [liftTorusEuclid_apply, torusCoverBasis_def]
      rw [harg, charTensorSchwartz_apply, torusChar_torusMk]
      have hs : ∑ r : Fin m, (k r : ℂ) *
            ((τ + s • (Pi.single i (1 : ℝ) : Fin m → ℝ)) r : ℂ) =
          (∑ r : Fin m, (k r : ℂ) * (τ r : ℂ)) + (k i : ℂ) * (s : ℂ) := by
        rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
          Finset.sum_eq_single i (fun r _ hr ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hr, smul_zero, add_zero,
              sub_self])
            (fun h ↦ (h (Finset.mem_univ i)).elim)]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Complex.ofReal_add]
        ring
      rw [hs]; ring_nf
    rw [hfun]
    have hd_lin : HasDerivAt (fun s : ℝ ↦
        (Complex.I * ∑ r : Fin m, (k r : ℂ) * (τ r : ℂ)) + (Complex.I * (k i : ℂ)) * (s : ℂ))
        (Complex.I * (k i : ℂ)) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
        (Complex.I * (k i : ℂ))).const_add (Complex.I * ∑ r : Fin m, (k r : ℂ) * (τ r : ℂ))
    have hd_exp := (hd_lin.cexp).mul_const (ψ x)
    convert hd_exp using 1
    simp only [charTensorSchwartz_apply, torusChar_torusMk, Complex.ofReal_zero, mul_zero,
      add_zero]
    ring
  exact (hasDerivAt_pderivT_cover (charTensorSchwartz k ψ).smooth i τ x).unique hd

/-- Identity (1) of Section 2 (line 392):
$\mathcal{F}_{\mathbb{T}^m}(\partial_{t_i} u)(k) = i k_i \mathcal{F}_{\mathbb{T}^m}(u)(k)$
in $\mathcal{S}'(\mathbb{R}^n)$. -/
theorem distribPartialFourierTorus_distribPderivTCLM {m n : ℕ} (i : Fin m)
    (u : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribPartialFourierTorus (distribPderivTCLM m n i u) k =
      (Complex.I * (k i : ℂ)) • distribPartialFourierTorus u k := by
  ext ψ
  simp only [distribPartialFourierTorus_apply, distribPderivTCLM_apply,
    smul_apply, smul_eq_mul, pderivT_charTensorSchwartz, Pi.neg_apply,
    Int.cast_neg, map_smul]
  ring

/-- Multi-index torus derivative Fourier identity (line 392):
$\mathcal{F}_{\mathbb{T}^m}(\partial_t^\alpha u)(k) = (i k)^\alpha \mathcal{F}_{\mathbb{T}^m}(u)(k)$
in $\mathcal{S}'(\mathbb{R}^n)$. -/
theorem distribPartialFourierTorus_distribPartialDerivTorus {m n : ℕ} (α : Fin m → ℕ)
    (u : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribPartialFourierTorus (distribPartialDerivTorusEuclidCLM m n α 0 u) k =
      (∏ i : Fin m, (Complex.I * (k i : ℂ)) ^ α i) • distribPartialFourierTorus u k := by
  have haux : ∀ (d : ℕ) (α : Fin m → ℕ), multiIndexLen α = d →
      distribPartialFourierTorus (distribPartialDerivTorusEuclidCLM m n α 0 u) k =
        (∏ i : Fin m, (Complex.I * (k i : ℂ)) ^ α i) • distribPartialFourierTorus u k := by
    intro d
    induction d with
    | zero =>
      intro α hα
      have hα0 : α = 0 := funext fun i ↦ by
        have hi : α i ≤ multiIndexLen α :=
          Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        change α i = 0; omega
      subst hα0; simp
    | succ d ih =>
      intro α hα
      have hex : ∃ i : Fin m, 0 < α i := by
        by_contra hnone; push Not at hnone
        have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hnone i)
        rw [hα0, multiIndexLen_zero] at hα; omega
      obtain ⟨i, hi⟩ := hex
      let α' : Fin m → ℕ := Function.update α i (α i - 1)
      have hα_eq : α = (Pi.single i 1 : Fin m → ℕ) + α' := by
        ext r
        by_cases hr : r = i
        · subst hr; simp [α', Function.update_self]; omega
        · simp [α', Function.update_of_ne hr, Pi.single_eq_of_ne hr]
      have hlen' : multiIndexLen α' = d := by
        have h1 : multiIndexLen α = 1 + multiIndexLen α' := by
          rw [hα_eq, multiIndexLen_add, multiIndexLen_single]
        omega
      rw [hα_eq, ← zero_add (0 : Fin n → ℕ), ← distribPartialDerivTorusEuclidCLM_comp,
        distribPartialDerivTorusEuclidCLM_single_torus,
        distribPartialFourierTorus_distribPderivTCLM, ih α' hlen', smul_smul]
      congr 1
      have hprod : ∏ r : Fin m, (Complex.I * (k r : ℂ)) ^ (((Pi.single i 1 : Fin m → ℕ) + α') r) =
          (Complex.I * (k i : ℂ)) * ∏ r : Fin m, (Complex.I * (k r : ℂ)) ^ (α' r) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have h1 : ((Pi.single i 1 : Fin m → ℕ) + α') i = α' i + 1 := by
          simp only [Pi.add_apply, Pi.single_eq_same]; omega
        rw [h1, pow_succ', mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hne : r ≠ i := (Finset.mem_erase.mp hr).1
        simp only [Pi.add_apply, Pi.single_eq_of_ne hne, zero_add]
      rw [hprod]
  exact haux (multiIndexLen α) α rfl

private lemma partialFourierRn_pderivX_apply {m n : ℕ} (j : Fin n) (f : TorusEuclidSchwartz m n)
    (t : Torus m) (ξ : Euclid n) :
    partialFourierRn (pderivX j f) t ξ =
      (Complex.I * (ξ j : ℂ)) * partialFourierRn f t ξ := by
  let φ : 𝓢(Euclid n, ℂ) := sliceSchwartz f t
  have hline : sliceSchwartz (pderivXCLM m n j f) t =
      LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ := by
    ext x
    rw [sliceSchwartz_apply, pderivXCLM_apply, pderivX_def,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    have hd1 := hasDerivAt_pderivX_cover f.smooth j τ x
    rw [pderivX_def] at hd1
    have hd2 : HasDerivAt (fun s : ℝ ↦ liftTorusEuclid f ((τ, x) + s • euclidCoverBasis j))
        (fderiv ℝ (φ : Euclid n → ℂ) x (EuclideanSpace.single j 1)) 0 := by
      have hfun : (fun s : ℝ ↦ liftTorusEuclid f ((τ, x) + s • euclidCoverBasis j)) =
          fun s : ℝ ↦ (φ : Euclid n → ℂ) (x + s • EuclideanSpace.single j 1) := by
        ext s; simp [φ, sliceSchwartz_apply, liftTorusEuclid_apply, euclidCoverBasis_def]
      rw [hfun]
      have hg1 : HasFDerivAt (φ : Euclid n → ℂ) (fderiv ℝ (φ : Euclid n → ℂ) x)
          (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
        simpa using (φ.differentiableAt (x := x)).hasFDerivAt
      have hg2 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j 1)
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
      exact hg1.comp_hasDerivAt 0 hg2
    exact hd1.unique hd2
  have h1 : partialFourierRn (pderivX j f) t ξ =
      ((𝓕 (sliceSchwartz (pderivXCLM m n j f) t) : 𝓢(Euclid n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)) := by
    rw [partialFourierRn_eq_fourier, SchwartzMap.fourier_coe]
    have hfun : (fun x ↦ pderivX j f (t, x)) = ⇑(sliceSchwartz (pderivXCLM m n j f) t) := by
      ext x; simp [sliceSchwartz_apply, pderivXCLM_apply]
    rw [hfun]
  have h2 : partialFourierRn f t ξ = ((𝓕 φ : 𝓢(Euclid n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)) := by
    rw [partialFourierRn_eq_fourier]
    rfl
  rw [h1, hline, SchwartzMap.fourier_lineDerivOp_apply, ← h2, smul_eq_mul]
  congr 1
  have hinner : ⟪(2 * Real.pi)⁻¹ • ξ, EuclideanSpace.single j (1 : ℝ)⟫ =
      (2 * Real.pi)⁻¹ * ξ j := by
    rw [inner_smul_left, EuclideanSpace.inner_single_right, one_mul]
    simp
  rw [hinner, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  field_simp [h2pi]

private lemma pderivX_partialFourierRn_apply {m n : ℕ} (j : Fin n) (f : TorusEuclidSchwartz m n)
    (t : Torus m) (ξ : Euclid n) :
    pderivX j (fun p ↦ partialFourierRn f p.1 p.2) (t, ξ) =
      partialFourierRn (fun p ↦ (-Complex.I * (p.2 j : ℂ)) * f p) t ξ := by
  let g : TorusEuclidSchwartz m n :=
    mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ (-Complex.I * (p.2 j : ℂ)))
      ((isUniformTempGrowthSmooth_euclidCoord j).smul (-Complex.I)) f
  let φ : 𝓢(Euclid n, ℂ) := sliceSchwartz f t
  have hsm_f : IsSmoothTorusEuclid (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2) := by
    have heq : (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2) =
        (partialFourierRnCLM m n f : Torus m × Euclid n → ℂ) :=
      funext fun ⟨_, _⟩ ↦ (partialFourierRnCLM_apply f _ _).symm
    rw [heq]; exact (partialFourierRnCLM m n f).smooth
  have hderiv1 : pderivX j (fun p ↦ partialFourierRn f p.1 p.2) (t, ξ) =
      ((2 * Real.pi)⁻¹ : ℂ) *
        (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (𝓕 φ))
          ((2 * Real.pi)⁻¹ • ξ) := by
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    have hd1 := hasDerivAt_pderivX_cover hsm_f j τ ξ
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ liftTorusEuclid (fun p ↦ partialFourierRn f p.1 p.2)
          ((τ, ξ) + s • euclidCoverBasis j))
        (((2 * Real.pi)⁻¹ : ℂ) *
          (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (𝓕 φ))
            ((2 * Real.pi)⁻¹ • ξ)) 0 := by
      have hfun : (fun s : ℝ ↦ liftTorusEuclid (fun p ↦ partialFourierRn f p.1 p.2)
            ((τ, ξ) + s • euclidCoverBasis j)) =
          fun s : ℝ ↦ ((𝓕 φ : 𝓢(Euclid n, ℂ)) : Euclid n → ℂ)
            ((2 * Real.pi)⁻¹ • (ξ + s • EuclideanSpace.single j (1 : ℝ))) := by
        ext s
        have hpt : liftTorusEuclid (fun p ↦ partialFourierRn f p.1 p.2)
            ((τ, ξ) + s • euclidCoverBasis j) =
            partialFourierRn f (torusMk τ) (ξ + s • EuclideanSpace.single j (1 : ℝ)) := by
          simp [liftTorusEuclid_apply, euclidCoverBasis_def]
        rw [hpt, partialFourierRn_eq_fourier]
        rfl
      rw [hfun]
      have hf1 : HasFDerivAt ((𝓕 φ : 𝓢(Euclid n, ℂ)) : Euclid n → ℂ)
          (fderiv ℝ ((𝓕 φ : 𝓢(Euclid n, ℂ)) : Euclid n → ℂ) ((2 * Real.pi)⁻¹ • ξ))
          ((2 * Real.pi)⁻¹ • (ξ + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))) := by
        rw [zero_smul, add_zero]
        exact ((𝓕 φ).differentiableAt (x := (2 * Real.pi)⁻¹ • ξ)).hasFDerivAt
      have hf2 : HasDerivAt
          (fun s : ℝ ↦ (2 * Real.pi)⁻¹ • (ξ + s • EuclideanSpace.single j (1 : ℝ)))
          ((2 * Real.pi)⁻¹ • EuclideanSpace.single j (1 : ℝ)) 0 := by
        have hinner : HasDerivAt (fun s : ℝ ↦ ξ + s • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ)) 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add ξ
        exact hinner.const_smul (2 * Real.pi)⁻¹
      have hcomp := hf1.comp_hasDerivAt 0 hf2
      have hval : fderiv ℝ ((𝓕 φ : 𝓢(Euclid n, ℂ)) : Euclid n → ℂ) ((2 * Real.pi)⁻¹ • ξ)
          ((2 * Real.pi)⁻¹ • EuclideanSpace.single j (1 : ℝ)) =
          ((2 * Real.pi)⁻¹ : ℂ) *
            (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (𝓕 φ))
              ((2 * Real.pi)⁻¹ • ξ) := by
        rw [(fderiv ℝ ((𝓕 φ : 𝓢(Euclid n, ℂ)) : Euclid n → ℂ) ((2 * Real.pi)⁻¹ • ξ)).map_smul,
          SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul, Complex.ofReal_inv,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
      rwa [hval] at hcomp
    exact hd1.unique hd2
  have hinner_eq : (fun x : Euclid n ↦ ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) =
      ⇑(EuclideanSpace.proj j) := by
    ext x; simp [EuclideanSpace.inner_single_right]
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hslice_g : sliceSchwartz g t =
      (-Complex.I : ℂ) •
        SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1 : ℝ))) φ := by
    ext x
    rw [sliceSchwartz_apply, smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply]
    · simp only [g, mulTempGrowthCLM_apply, φ, sliceSchwartz_apply,
        EuclideanSpace.inner_single_right, one_mul, Complex.real_smul]
      change -Complex.I * (x j : ℂ) * f (t, x) = -Complex.I * ((x j : ℂ) * f (t, x))
      ring
    · rw [hinner_eq]; exact (EuclideanSpace.proj j).hasTemperateGrowth
  have hg_four : partialFourierRn (fun p ↦ (-Complex.I * (p.2 j : ℂ)) * f p) t ξ =
      ((𝓕 (sliceSchwartz g t) : 𝓢(Euclid n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)) := by
    rw [partialFourierRn_eq_fourier]
    rfl
  have hfourier_smul : ∀ (c : ℂ) (ψ : 𝓢(Euclid n, ℂ)) (y : Euclid n),
      (𝓕 (c • ψ) : 𝓢(Euclid n, ℂ)) y = c * (𝓕 ψ : 𝓢(Euclid n, ℂ)) y := fun c ψ y ↦
    congr_fun (congr_arg DFunLike.coe ((SchwartzMap.fourierTransformCLM ℂ).map_smul c ψ)) y
  rw [hderiv1, hg_four, hslice_g, SchwartzMap.lineDerivOp_fourier_eq, hfourier_smul,
    hfourier_smul]
  field_simp [h2pi]

/-- Identity (2) of Section 2 (line 393):
$\mathcal{F}_{\mathbb{R}^n}(\partial_{x_j} u) = i \xi_j \mathcal{F}_{\mathbb{R}^n}(u)$
in $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem distribPartialFourierRn_distribPderivXCLM {m n : ℕ} (j : Fin n)
    (u : TorusEuclidDistrib m n) :
    distribPartialFourierRn (distribPderivXCLM m n j u) =
      distribMulTempGrowth (fun p : Torus m × Euclid n ↦ Complex.I * (p.2 j : ℂ))
        ((isUniformTempGrowthSmooth_euclidCoord j).smul Complex.I)
        (distribPartialFourierRn u) := by
  ext f
  simp only [distribPartialFourierRn_apply, distribPderivXCLM_apply, distribMulTempGrowth_apply]
  have hf_eq : pderivXCLM m n j (partialFourierRnCLM m n f) =
      partialFourierRnCLM m n
        (mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ -Complex.I * (p.2 j : ℂ))
          ((isUniformTempGrowthSmooth_euclidCoord j).smul (-Complex.I)) f) := by
    ext ⟨t, ξ⟩
    rw [pderivXCLM_apply, partialFourierRnCLM_apply]
    have hfn : pderivX j ⇑(partialFourierRnCLM m n f) (t, ξ) =
        pderivX j (fun p ↦ partialFourierRn f p.1 p.2) (t, ξ) := by
      congr 1; ext ⟨_, _⟩; exact partialFourierRnCLM_apply f _ _
    rw [hfn, pderivX_partialFourierRn_apply]
    congr 1
  have hmul_eq : mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ Complex.I * (p.2 j : ℂ))
        ((isUniformTempGrowthSmooth_euclidCoord j).smul Complex.I) f =
      -mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ -Complex.I * (p.2 j : ℂ))
        ((isUniformTempGrowthSmooth_euclidCoord j).smul (-Complex.I)) f := by
    ext ⟨t, x⟩; simp
  rw [hf_eq, hmul_eq, map_neg, map_neg]

/-- Multi-index Euclidean derivative Fourier identity (line 393):
$\mathcal{F}_{\mathbb{R}^n}(\partial_x^\beta u) = (i \xi)^\beta \mathcal{F}_{\mathbb{R}^n}(u)$
in $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem distribPartialFourierRn_distribPartialDerivEuclid {m n : ℕ} (β : Fin n → ℕ)
    (u : TorusEuclidDistrib m n) :
    distribPartialFourierRn (distribPartialDerivTorusEuclidCLM m n 0 β u) =
      distribMulTempGrowth
        (fun p : Torus m × Euclid n ↦ ∏ j : Fin n, (Complex.I * (p.2 j : ℂ)) ^ β j)
        (by
          have hfn : (fun p : Torus m × Euclid n ↦ ∏ j : Fin n, (Complex.I * (p.2 j : ℂ)) ^ β j) =
              fun p ↦ (Complex.I ^ multiIndexLen β) * (euclidMonomial β p.2 : ℂ) := by
            ext ⟨t, x⟩
            simp only [euclidMonomial_def, multiIndexLen_def, mul_pow, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod, Complex.ofReal_pow]
          rw [hfn]
          exact (isUniformTempGrowthSmooth_euclidMonomial β).smul (Complex.I ^ multiIndexLen β))
        (distribPartialFourierRn u) := by
  have haux : ∀ (d : ℕ) (β : Fin n → ℕ), multiIndexLen β = d →
      ∀ (hβ_unif : IsUniformTempGrowthSmooth
          (fun p : Torus m × Euclid n ↦ ∏ j : Fin n, (Complex.I * (p.2 j : ℂ)) ^ β j)),
        distribPartialFourierRn (distribPartialDerivTorusEuclidCLM m n 0 β u) =
          distribMulTempGrowth _ hβ_unif (distribPartialFourierRn u) := by
    intro d
    induction d with
    | zero =>
      intro β hβ hβ_unif
      have hβ0 : β = 0 := funext fun j ↦ by
        have hj : β j ≤ multiIndexLen β :=
          Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        change β j = 0; omega
      subst hβ0
      ext f
      simp only [distribPartialDerivTorusEuclidCLM_zero, distribMulTempGrowth_apply]
      congr 1
      ext ⟨_, _⟩; simp
    | succ d ih =>
      intro β hβ hβ_unif
      have hex : ∃ j : Fin n, 0 < β j := by
        by_contra hnone; push Not at hnone
        have hβ0 : β = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (hnone j)
        rw [hβ0, multiIndexLen_zero] at hβ; omega
      obtain ⟨j, hj⟩ := hex
      let β' : Fin n → ℕ := Function.update β j (β j - 1)
      have hβ_eq : β = (Pi.single j 1 : Fin n → ℕ) + β' := by
        ext r
        by_cases hr : r = j
        · subst hr; simp [β', Function.update_self]; omega
        · simp [β', Function.update_of_ne hr, Pi.single_eq_of_ne hr]
      have hlen' : multiIndexLen β' = d := by
        have h1 : multiIndexLen β = 1 + multiIndexLen β' := by
          rw [hβ_eq, multiIndexLen_add, multiIndexLen_single]
        omega
      have hβ'_unif : IsUniformTempGrowthSmooth
          (fun p : Torus m × Euclid n ↦ ∏ r : Fin n, (Complex.I * (p.2 r : ℂ)) ^ β' r) := by
        have hfn : (fun p : Torus m × Euclid n ↦ ∏ r : Fin n, (Complex.I * (p.2 r : ℂ)) ^ β' r) =
            fun p ↦ (Complex.I ^ multiIndexLen β') * (euclidMonomial β' p.2 : ℂ) := by
          ext ⟨t, x⟩
          simp only [euclidMonomial_def, multiIndexLen_def, mul_pow, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod, Complex.ofReal_pow]
        rw [hfn]
        exact (isUniformTempGrowthSmooth_euclidMonomial β').smul (Complex.I ^ multiIndexLen β')
      have hj_unif : IsUniformTempGrowthSmooth
          (fun p : Torus m × Euclid n ↦ Complex.I * (p.2 j : ℂ)) :=
        (isUniformTempGrowthSmooth_euclidCoord j).smul Complex.I
      have hsplit : (fun p : Torus m × Euclid n ↦ ∏ r : Fin n, (Complex.I * (p.2 r : ℂ)) ^ β r) =
          (fun p ↦ ∏ r : Fin n, (Complex.I * (p.2 r : ℂ)) ^ β' r) *
            (fun p ↦ Complex.I * (p.2 j : ℂ)) := by
        ext ⟨t, x⟩
        simp only [Pi.mul_apply]
        rw [hβ_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have h1 : ((Pi.single j 1 : Fin n → ℕ) + β') j = β' j + 1 := by
          simp only [Pi.add_apply, Pi.single_eq_same]; omega
        rw [h1, pow_succ']
        have hrest : ∏ r ∈ Finset.univ.erase j,
              (Complex.I * (x r : ℂ)) ^ (((Pi.single j 1 : Fin n → ℕ) + β') r) =
            ∏ r ∈ Finset.univ.erase j, (Complex.I * (x r : ℂ)) ^ (β' r) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne : r ≠ j := (Finset.mem_erase.mp hr).1
          simp only [Pi.add_apply, Pi.single_eq_of_ne hne, zero_add]
        rw [hrest]; ring
      ext f
      have hc := distribPartialDerivTorusEuclidCLM_comp m n 0 0 (Pi.single j 1) β' u
      rw [zero_add] at hc
      have hstep : distribPartialDerivTorusEuclidCLM m n 0 β u =
          distribPderivXCLM m n j (distribPartialDerivTorusEuclidCLM m n 0 β' u) := by
        rw [hβ_eq, ← hc, distribPartialDerivTorusEuclidCLM_single_euclid]
      rw [hstep, distribPartialFourierRn_distribPderivXCLM, ih β' hlen' hβ'_unif]
      have hmul := congr_arg (fun w : TorusEuclidDistrib m n ↦ w f)
        (distribMulTempGrowth_mul hβ'_unif hj_unif (distribPartialFourierRn u))
      rw [← hmul]
      simp only [distribMulTempGrowth_apply]
      congr 1; ext ⟨t, x⟩
      simp only [mulTempGrowthCLM_apply]
      rw [congr_fun hsplit (t, x)]
  exact haux (multiIndexLen β) β rfl _

/-- Identity (3) of Section 2 (line 394), first order:
$\mathcal{F}_{\mathbb{R}^n}((-i x_j) u) = \partial_{\xi_j} \mathcal{F}_{\mathbb{R}^n}(u)$
in $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem distribPartialFourierRn_mul_negI_euclidCoord {m n : ℕ} (j : Fin n)
    (u : TorusEuclidDistrib m n) :
    distribPartialFourierRn
        (distribMulTempGrowth (fun p : Torus m × Euclid n ↦ -Complex.I * (p.2 j : ℂ))
          ((isUniformTempGrowthSmooth_euclidCoord j).smul (-Complex.I)) u) =
      distribPderivXCLM m n j (distribPartialFourierRn u) := by
  ext f
  simp only [distribPartialFourierRn_apply, distribMulTempGrowth_apply, distribPderivXCLM_apply]
  have hf_eq : partialFourierRnCLM m n (pderivXCLM m n j f) =
      mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ Complex.I * (p.2 j : ℂ))
        ((isUniformTempGrowthSmooth_euclidCoord j).smul Complex.I)
        (partialFourierRnCLM m n f) := by
    ext ⟨t, ξ⟩
    rw [partialFourierRnCLM_apply, mulTempGrowthCLM_apply, partialFourierRnCLM_apply]
    have hfn : (pderivXCLM m n j f : Torus m × Euclid n → ℂ) = pderivX j f :=
      funext fun p ↦ pderivXCLM_apply m n j f p
    rw [hfn, partialFourierRn_pderivX_apply]
  have hneg : mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ -Complex.I * (p.2 j : ℂ))
        ((isUniformTempGrowthSmooth_euclidCoord j).smul (-Complex.I))
        (partialFourierRnCLM m n f) =
      -partialFourierRnCLM m n (pderivXCLM m n j f) := by
    rw [hf_eq]; ext ⟨t, ξ⟩; simp
  rw [hneg, map_neg]

/-- Identity (3) of Section 2 (line 394), multi-index form:
$\mathcal{F}_{\mathbb{R}^n}((-i x)^\gamma u) = \partial_\xi^\gamma \mathcal{F}_{\mathbb{R}^n}(u)$
in $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem distribPartialFourierRn_mul_negI_euclidMonomial {m n : ℕ} (γ : Fin n → ℕ)
    (u : TorusEuclidDistrib m n) :
    distribPartialFourierRn
        (distribMulTempGrowth
          (fun p : Torus m × Euclid n ↦
            ((-Complex.I) ^ multiIndexLen γ) * (euclidMonomial γ p.2 : ℂ))
          (isUniformTempGrowthSmooth_negI_euclidMonomial γ) u) =
      distribPartialDerivTorusEuclidCLM m n 0 γ (distribPartialFourierRn u) := by
  have haux : ∀ (d : ℕ) (γ : Fin n → ℕ), multiIndexLen γ = d →
      distribPartialFourierRn
          (distribMulTempGrowth
            (fun p : Torus m × Euclid n ↦
              ((-Complex.I) ^ multiIndexLen γ) * (euclidMonomial γ p.2 : ℂ))
            (isUniformTempGrowthSmooth_negI_euclidMonomial γ) u) =
        distribPartialDerivTorusEuclidCLM m n 0 γ (distribPartialFourierRn u) := by
    intro d
    induction d with
    | zero =>
      intro γ hγ
      have hγ0 : γ = 0 := funext fun j ↦ by
        have hj : γ j ≤ multiIndexLen γ :=
          Finset.single_le_sum (f := γ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        change γ j = 0; omega
      subst hγ0
      ext f
      simp only [distribPartialFourierRn_apply, distribMulTempGrowth_apply,
        distribPartialDerivTorusEuclidCLM_zero]
      congr 1; ext ⟨_, _⟩; simp [euclidMonomial_zero]
    | succ d ih =>
      intro γ hγ
      have hex : ∃ j : Fin n, 0 < γ j := by
        by_contra hnone; push Not at hnone
        have hγ0 : γ = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (hnone j)
        rw [hγ0, multiIndexLen_zero] at hγ; omega
      obtain ⟨j, hj⟩ := hex
      let γ' : Fin n → ℕ := Function.update γ j (γ j - 1)
      have hγ_eq : γ = (Pi.single j 1 : Fin n → ℕ) + γ' := by
        ext r
        by_cases hr : r = j
        · subst hr; simp [γ', Function.update_self]; omega
        · simp [γ', Function.update_of_ne hr, Pi.single_eq_of_ne hr]
      have hlen' : multiIndexLen γ' = d := by
        have h1 : multiIndexLen γ = 1 + multiIndexLen γ' := by
          rw [hγ_eq, multiIndexLen_add, multiIndexLen_single]
        omega
      have hsplit :
          (fun p : Torus m × Euclid n ↦
            ((-Complex.I) ^ multiIndexLen γ) * (euclidMonomial γ p.2 : ℂ)) =
          (fun p : Torus m × Euclid n ↦
            ((-Complex.I) ^ multiIndexLen γ') * (euclidMonomial γ' p.2 : ℂ)) *
          (fun p : Torus m × Euclid n ↦ -Complex.I * (p.2 j : ℂ)) := by
        ext ⟨t, x⟩
        simp only [Pi.mul_apply, hγ_eq, multiIndexLen_add, multiIndexLen_single, pow_add, pow_one,
          euclidMonomial_def, Complex.ofReal_prod, Complex.ofReal_pow]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have h1 : ((Pi.single j 1 : Fin n → ℕ) + γ') j = γ' j + 1 := by
          simp only [Pi.add_apply, Pi.single_eq_same]; omega
        rw [h1, pow_succ']
        have hrest : ∏ r ∈ Finset.univ.erase j,
              (x r : ℂ) ^ (((Pi.single j 1 : Fin n → ℕ) + γ') r) =
            ∏ r ∈ Finset.univ.erase j, (x r : ℂ) ^ (γ' r) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne : r ≠ j := (Finset.mem_erase.mp hr).1
          simp only [Pi.add_apply, Pi.single_eq_of_ne hne, zero_add]
        rw [hrest]; ring
      have hmul_u :
          distribMulTempGrowth
            (fun p : Torus m × Euclid n ↦
              ((-Complex.I) ^ multiIndexLen γ) * (euclidMonomial γ p.2 : ℂ))
            (isUniformTempGrowthSmooth_negI_euclidMonomial γ) u =
          distribMulTempGrowth
            (fun p : Torus m × Euclid n ↦ -Complex.I * (p.2 j : ℂ))
            ((isUniformTempGrowthSmooth_euclidCoord j).smul (-Complex.I))
            (distribMulTempGrowth
              (fun p : Torus m × Euclid n ↦
                ((-Complex.I) ^ multiIndexLen γ') * (euclidMonomial γ' p.2 : ℂ))
              (isUniformTempGrowthSmooth_negI_euclidMonomial γ') u) := by
        rw [← distribMulTempGrowth_mul]
        ext f; simp only [distribMulTempGrowth_apply]
        congr 1; ext ⟨t, x⟩
        simp only [mulTempGrowthCLM_apply]
        rw [congr_fun hsplit (t, x)]
      have hc := distribPartialDerivTorusEuclidCLM_comp m n 0 0 (Pi.single j 1) γ'
        (distribPartialFourierRn u)
      rw [zero_add] at hc
      rw [hmul_u, distribPartialFourierRn_mul_negI_euclidCoord, ih γ' hlen',
        hγ_eq, ← hc, distribPartialDerivTorusEuclidCLM_single_euclid]
  exact haux (multiIndexLen γ) γ rfl

/-! ### Section 3: Distributional Conjugation Automorphisms $\Psi_a$ and $\Psi_q$ -/

/-- Distributional phase multiplier $u \mapsto e^{i \xi A(t)} u$ as a continuous linear
automorphism of $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ with inverse $e^{-i \xi A(t)}$. -/
@[expose] def distribPhaseMultiplierCLE (A : Torus 1 → ℝ) (hA : IsSmoothTorusReal A) :
    TorusEuclidDistrib 1 1 ≃L[ℂ] TorusEuclidDistrib 1 1 :=
  ContinuousLinearEquiv.equivOfInverse
    (distribMulTempGrowth (phaseMultiplier A) (isUniformTempGrowthSmooth_phaseMultiplier hA))
    (distribMulTempGrowth (phaseMultiplier (-A))
      (isUniformTempGrowthSmooth_phaseMultiplier hA.neg))
    (fun u ↦ by
      ext f
      simp only [distribMulTempGrowth_apply]
      exact congr_arg u ((phaseMultiplierCLE A hA).apply_symm_apply f))
    (fun u ↦ by
      ext f
      simp only [distribMulTempGrowth_apply]
      exact congr_arg u ((phaseMultiplierCLE A hA).symm_apply_apply f))

/-- Conjugation automorphism $\Psi_a : \mathcal{S}'(\mathbb{T}^1 \times \mathbb{R}) \simeq_L
\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ from Section 3.2 (Proposition 3.1, line 642),
given by $\Psi_a u = \mathcal{F}_{\mathbb{R}}^{-1}(e^{i \xi A(t)} \widehat{u}(t, \xi))$. -/
@[expose] def psiADistrib (A : Torus 1 → ℝ) (hA : IsSmoothTorusReal A) :
    TorusEuclidDistrib 1 1 ≃L[ℂ] TorusEuclidDistrib 1 1 :=
  ContinuousLinearEquiv.equivOfInverse
    (distribInvPartialFourierRn.comp
      ((distribMulTempGrowth (phaseMultiplier A)
          (isUniformTempGrowthSmooth_phaseMultiplier hA)).comp
        distribPartialFourierRn))
    (distribInvPartialFourierRn.comp
      ((distribMulTempGrowth (phaseMultiplier (-A))
          (isUniformTempGrowthSmooth_phaseMultiplier hA.neg)).comp
        distribPartialFourierRn))
    (fun u ↦ by
      simp only [ContinuousLinearMap.comp_apply]
      rw [distribPartialFourierRn_distribInvPartialFourierRn]
      have hinv :
          distribMulTempGrowth (phaseMultiplier (-A))
              (isUniformTempGrowthSmooth_phaseMultiplier hA.neg)
              (distribMulTempGrowth (phaseMultiplier A)
                (isUniformTempGrowthSmooth_phaseMultiplier hA)
                (distribPartialFourierRn u)) =
            distribPartialFourierRn u :=
        (distribPhaseMultiplierCLE A hA).symm_apply_apply (distribPartialFourierRn u)
      rw [hinv, distribInvPartialFourierRn_distribPartialFourierRn])
    (fun u ↦ by
      simp only [ContinuousLinearMap.comp_apply]
      rw [distribPartialFourierRn_distribInvPartialFourierRn]
      have hinv :
          distribMulTempGrowth (phaseMultiplier A)
              (isUniformTempGrowthSmooth_phaseMultiplier hA)
              (distribMulTempGrowth (phaseMultiplier (-A))
                (isUniformTempGrowthSmooth_phaseMultiplier hA.neg)
                (distribPartialFourierRn u)) =
            distribPartialFourierRn u :=
        (distribPhaseMultiplierCLE A hA).apply_symm_apply (distribPartialFourierRn u)
      rw [hinv, distribInvPartialFourierRn_distribPartialFourierRn])

theorem psiADistrib_apply (A : Torus 1 → ℝ) (hA : IsSmoothTorusReal A)
    (u : TorusEuclidDistrib 1 1) :
    psiADistrib A hA u =
      distribInvPartialFourierRn
        (distribMulTempGrowth (phaseMultiplier A)
          (isUniformTempGrowthSmooth_phaseMultiplier hA)
          (distribPartialFourierRn u)) := rfl

theorem psiADistrib_symm_apply (A : Torus 1 → ℝ) (hA : IsSmoothTorusReal A)
    (u : TorusEuclidDistrib 1 1) :
    (psiADistrib A hA).symm u =
      distribInvPartialFourierRn
        (distribMulTempGrowth (phaseMultiplier (-A))
          (isUniformTempGrowthSmooth_phaseMultiplier hA.neg)
          (distribPartialFourierRn u)) := rfl

theorem psiADistrib_schwartzToDistrib (A : Torus 1 → ℝ) (hA : IsSmoothTorusReal A)
    (φ : TorusEuclidSchwartz 1 1) :
    psiADistrib A hA (schwartzToDistrib φ) =
      schwartzToDistrib
        ((partialFourierRnCLE 1 1).symm (phaseMultiplierCLE A hA (partialFourierRnCLE 1 1 φ))) := by
  rw [psiADistrib_apply, distribPartialFourierRn_schwartzToDistrib,
    distribMulTempGrowth_schwartzToDistrib, distribInvPartialFourierRn_schwartzToDistrib,
    partialFourierRnCLE_apply, partialFourierRnCLE_symm_apply]
  rfl

theorem psiADistrib_symm_schwartzToDistrib (A : Torus 1 → ℝ) (hA : IsSmoothTorusReal A)
    (φ : TorusEuclidSchwartz 1 1) :
    (psiADistrib A hA).symm (schwartzToDistrib φ) =
      schwartzToDistrib
        ((partialFourierRnCLE 1 1).symm
          ((phaseMultiplierCLE A hA).symm (partialFourierRnCLE 1 1 φ))) := by
  rw [psiADistrib_symm_apply, distribPartialFourierRn_schwartzToDistrib,
    distribMulTempGrowth_schwartzToDistrib, distribInvPartialFourierRn_schwartzToDistrib,
    partialFourierRnCLE_apply, partialFourierRnCLE_symm_apply]
  rfl

theorem psiADistrib_isRegularSchwartzDistrib_iff (A : Torus 1 → ℝ) (hA : IsSmoothTorusReal A)
    (u : TorusEuclidDistrib 1 1) :
    IsRegularSchwartzDistrib (psiADistrib A hA u) ↔ IsRegularSchwartzDistrib u := by
  constructor
  · rintro ⟨ψ, hψ⟩
    have hu : u = (psiADistrib A hA).symm (schwartzToDistrib ψ) := by
      rw [hψ, (psiADistrib A hA).symm_apply_apply]
    rw [hu, psiADistrib_symm_schwartzToDistrib]
    exact ⟨_, rfl⟩
  · rintro ⟨φ, rfl⟩
    rw [psiADistrib_schwartzToDistrib]
    exact ⟨_, rfl⟩

/-- Conjugation automorphism $\Psi_q : \mathcal{S}'(\mathbb{T}^1 \times \mathbb{R}^n) \simeq_L
\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R}^n)$ from Section 3.2 (Proposition 3.3, line 690),
given by $(\Psi_q u)(t, x) = e^{Q(t)} u(t, x)$ with inverse $e^{-Q(t)} u(t, x)$. -/
@[expose] def psiQDistrib {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q) :
    TorusEuclidDistrib 1 n ≃L[ℂ] TorusEuclidDistrib 1 n :=
  ContinuousLinearEquiv.equivOfInverse
    (distribMulTempGrowth (expTorusMultiplier Q)
      (isUniformTempGrowthSmooth_expTorusMultiplier hQ))
    (distribMulTempGrowth (expTorusMultiplier (-Q))
      (isUniformTempGrowthSmooth_expTorusMultiplier hQ.neg))
    (fun u ↦ by
      ext f
      simp only [distribMulTempGrowth_apply]
      exact congr_arg u ((expTorusMultiplierCLE Q hQ).apply_symm_apply f))
    (fun u ↦ by
      ext f
      simp only [distribMulTempGrowth_apply]
      exact congr_arg u ((expTorusMultiplierCLE Q hQ).symm_apply_apply f))

theorem psiQDistrib_apply {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (u : TorusEuclidDistrib 1 n) (f : TorusEuclidSchwartz 1 n) :
    psiQDistrib Q hQ u f = u (expTorusMultiplierCLE Q hQ f) := rfl

theorem psiQDistrib_symm_apply {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (u : TorusEuclidDistrib 1 n) (f : TorusEuclidSchwartz 1 n) :
    (psiQDistrib Q hQ).symm u f = u ((expTorusMultiplierCLE Q hQ).symm f) := rfl

theorem psiQDistrib_schwartzToDistrib {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (φ : TorusEuclidSchwartz 1 n) :
    psiQDistrib Q hQ (schwartzToDistrib φ) =
      schwartzToDistrib (expTorusMultiplierCLE Q hQ φ) :=
  distribMulTempGrowth_schwartzToDistrib (expTorusMultiplier Q)
    (isUniformTempGrowthSmooth_expTorusMultiplier hQ) φ

theorem psiQDistrib_symm_schwartzToDistrib {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (φ : TorusEuclidSchwartz 1 n) :
    (psiQDistrib Q hQ).symm (schwartzToDistrib φ) =
      schwartzToDistrib ((expTorusMultiplierCLE Q hQ).symm φ) :=
  distribMulTempGrowth_schwartzToDistrib (expTorusMultiplier (-Q))
    (isUniformTempGrowthSmooth_expTorusMultiplier hQ.neg) φ

theorem psiQDistrib_isRegularSchwartzDistrib_iff {n : ℕ} (Q : Torus 1 → ℂ) (hQ : IsSmoothTorus Q)
    (u : TorusEuclidDistrib 1 n) :
    IsRegularSchwartzDistrib (psiQDistrib Q hQ u) ↔ IsRegularSchwartzDistrib u := by
  constructor
  · rintro ⟨ψ, hψ⟩
    have hu : u = (psiQDistrib Q hQ).symm (schwartzToDistrib ψ) := by
      rw [hψ, (psiQDistrib Q hQ).symm_apply_apply]
    rw [hu, psiQDistrib_symm_schwartzToDistrib]
    exact ⟨_, rfl⟩
  · rintro ⟨φ, rfl⟩
    rw [psiQDistrib_schwartzToDistrib]
    exact ⟨_, rfl⟩

/-! ### Section 4: Symbol Regularity Transfer on $\mathbb{T}^1 \times \mathbb{R}$ -/

private noncomputable def euclid1EquivReal : Euclid 1 ≃L[ℝ] ℝ :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private lemma euclid1EquivReal_apply (ξ : Euclid 1) : euclid1EquivReal ξ = ξ 0 := rfl

private lemma euclid1EquivReal_symm_apply (r : ℝ) :
    euclid1EquivReal.symm r = fun _ : Fin 1 ↦ r := rfl

private lemma norm_euclid1_eq_abs (ξ : Euclid 1) : ‖ξ‖ = |ξ 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, ← sq_abs, Real.sqrt_sq (abs_nonneg _), abs_abs]

private lemma iteratedDeriv_comp_euclid1 {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (β : ℕ)
    (ξ : Euclid 1) :
    ‖euclidPartialDeriv (fun _ : Fin 1 ↦ β) (fun η : Euclid 1 ↦ g (η 0)) ξ‖ =
      ‖iteratedDeriv β g (ξ 0)‖ := by
  let gE : Euclid 1 → ℂ := fun η ↦ g (η 0)
  have h1 : ∀ (r : ℕ) (η : Euclid 1),
      (pderivRn (0 : Fin 1))^[r] gE η = iteratedDeriv r g (η 0) := by
    intro r
    induction r with
    | zero => intro η; simp [gE]
    | succ r ih =>
      intro η
      rw [Function.iterate_succ_apply', pderivRn_def]
      have hfn : (fun s : ℝ ↦ (pderivRn (0 : Fin 1))^[r] gE
            (η + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
          fun s : ℝ ↦ iteratedDeriv r g (η 0 + s) := by
        ext s; rw [ih]; simp
      rw [hfn]
      have hd : HasDerivAt (iteratedDeriv r g) (iteratedDeriv (r + 1) g (η 0)) (η 0) := by
        rw [iteratedDeriv_succ]
        exact ((hg.differentiable_iteratedDeriv r
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r))) (η 0)).hasDerivAt
      have hadd : HasDerivAt (fun s : ℝ ↦ η 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (η 0)
      have hd' : HasDerivAt (iteratedDeriv r g) (iteratedDeriv (r + 1) g (η 0)) (η 0 + 0) := by
        rwa [add_zero]
      have hcomp := (hd'.scomp 0 hadd).deriv
      rw [one_smul] at hcomp
      exact hcomp
  have hfold : euclidPartialDeriv (fun _ : Fin 1 ↦ β) gE ξ =
      (pderivRn (0 : Fin 1))^[β] gE ξ := by
    simp [euclidPartialDeriv_def, List.finRange_succ]
  rw [hfold, h1 β ξ]

/-- Helper turning 1D `ContDiff ℝ ∞` and polynomial bounds on `iteratedDeriv` into
`Function.HasTemperateGrowth` on `Euclid 1`. -/
theorem hasTemperateGrowth_euclid1_of_iteratedDeriv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hpoly : ∀ β : ℕ, ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
      ∀ r : ℝ, ‖iteratedDeriv β g r‖ ≤ C * (1 + r ^ 2) ^ (M : ℝ)) :
    Function.HasTemperateGrowth (fun ξ : Euclid 1 ↦ g (ξ 0)) := by
  have hcomp_def : (fun ξ : Euclid 1 ↦ g (ξ 0)) = g ∘ euclid1EquivReal := rfl
  refine ⟨by rw [hcomp_def]; exact hg.comp euclid1EquivReal.contDiff, fun d ↦ ?_⟩
  obtain ⟨C, M, hC0, hC⟩ := hpoly d
  refine ⟨2 * M, C, fun ξ ↦ ?_⟩
  have hop : ‖iteratedFDeriv ℝ d (fun η : Euclid 1 ↦ g (η 0)) ξ‖ ≤
      ‖iteratedDeriv d g (ξ 0)‖ := by
    have hcomp_eq : iteratedFDeriv ℝ d (fun η : Euclid 1 ↦ g (η 0)) ξ =
        iteratedFDeriv ℝ d (g ∘ euclid1EquivReal.toContinuousLinearMap) ξ := rfl
    rw [hcomp_eq,
      ContinuousLinearMap.iteratedFDeriv_comp_right euclid1EquivReal.toContinuousLinearMap hg ξ
        (WithTop.coe_le_coe.mpr le_top)]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hvec : ‖iteratedFDeriv ℝ d g (euclid1EquivReal ξ) (fun i ↦ euclid1EquivReal (v i))‖ ≤
        ‖iteratedFDeriv ℝ d g (euclid1EquivReal ξ)‖ * ∏ i : Fin d, ‖euclid1EquivReal (v i)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    have h1d : ‖iteratedFDeriv ℝ d g (ξ 0)‖ = ‖iteratedDeriv d g (ξ 0)‖ :=
      norm_iteratedFDeriv_eq_norm_iteratedDeriv
    have hvi : ∀ i : Fin d, ‖euclid1EquivReal (v i)‖ ≤ ‖v i‖ := fun i ↦ by
      rw [euclid1EquivReal_apply, Real.norm_eq_abs, ← norm_euclid1_eq_abs]
    have hprod_aux : ∀ s : Finset (Fin d),
        ∏ i ∈ s, ‖euclid1EquivReal (v i)‖ ≤ ∏ i ∈ s, ‖v i‖ := fun s ↦
      Finset.induction_on s (by simp) fun a s ha ih ↦ by
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hvi a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
    calc ‖iteratedFDeriv ℝ d g (euclid1EquivReal ξ) (fun i ↦ euclid1EquivReal (v i))‖
        ≤ ‖iteratedFDeriv ℝ d g (ξ 0)‖ * ∏ i : Fin d, ‖euclid1EquivReal (v i)‖ := hvec
      _ ≤ ‖iteratedDeriv d g (ξ 0)‖ * ∏ i : Fin d, ‖v i‖ := by
          rw [h1d]
          exact mul_le_mul_of_nonneg_left (hprod_aux Finset.univ) (norm_nonneg _)
  have hpow : (1 + (ξ 0) ^ 2) ^ (M : ℝ) ≤ (1 + ‖ξ‖) ^ (2 * M) := by
    rw [Real.rpow_natCast, norm_euclid1_eq_abs]
    have hsq : 1 + (ξ 0) ^ 2 ≤ (1 + |ξ 0|) ^ 2 := by
      have habs : (ξ 0) ^ 2 = |ξ 0| ^ 2 := (sq_abs (ξ 0)).symm
      rw [habs]; nlinarith [abs_nonneg (ξ 0)]
    exact (pow_le_pow_left₀ (by positivity) hsq M).trans_eq (by rw [← pow_mul])
  exact hop.trans ((hC (ξ 0)).trans (mul_le_mul_of_nonneg_left hpow hC0))

/-- Regularity transfer on $\mathbb{T}^1 \times \mathbb{R}$ (Section 3.1, lines 513–518):
if $u \in \mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ and $f \in \mathcal{S}(\mathbb{T}^1 \times
\mathbb{R})$ satisfy $S(k, \xi) \widehat{\widehat{u}}(k, \xi) = \widehat{\widehat{f}}(k, \xi)$ in
$\mathcal{S}'(\mathbb{R})$ for every $k \in \mathbb{Z}$, where $S(k, \xi) \neq 0$ everywhere and
$\partial_\xi^\beta (S(k, \cdot)^{-1})(\xi)$ grows at most polynomially in $\xi$ uniformly in $k$,
then $u \in \mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$. -/
theorem isRegularSchwartzDistrib_of_polySymbol_dvd
    (u : TorusEuclidDistrib 1 1) (f : TorusEuclidSchwartz 1 1)
    (S : ℤ → ℝ → ℂ)
    (hS_smooth : ∀ k : ℤ, ContDiff ℝ ∞ (S k))
    (hS_growth : ∀ k : ℤ, Function.HasTemperateGrowth (fun ξ : Euclid 1 ↦ S k (ξ 0)))
    (hS_ne : ∀ (k : ℤ) (r : ℝ), S k r ≠ 0)
    (hInv_deriv : ∀ β : ℕ, ∃ (K : ℝ) (D : ℕ), 0 ≤ K ∧
      ∀ (k : ℤ) (r : ℝ), ‖iteratedDeriv β (fun η ↦ (S k η)⁻¹) r‖ ≤ K * (1 + r ^ 2) ^ (D : ℝ))
    (h_eq : ∀ (k : ℤ) (ψ : 𝓢(Euclid 1, ℂ)),
      distribMixedPartialFourier u (fun _ : Fin 1 ↦ k)
          (SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclid 1 ↦ S k (ξ 0)) ψ) =
        distribMixedPartialFourier (schwartzToDistrib f) (fun _ : Fin 1 ↦ k) ψ) :
    IsRegularSchwartzDistrib u := by
  let invS : ℤ → ℝ → ℂ := fun k r ↦ (S k r)⁻¹
  have hInv_smooth : ∀ k : ℤ, ContDiff ℝ ∞ (invS k) :=
    fun k ↦ (hS_smooth k).inv (hS_ne k)
  have hInv_growth : ∀ k : ℤ, Function.HasTemperateGrowth (fun ξ : Euclid 1 ↦ invS k (ξ 0)) :=
    fun k ↦ hasTemperateGrowth_euclid1_of_iteratedDeriv (hInv_smooth k) fun β ↦ by
      obtain ⟨K, D, hK0, hK⟩ := hInv_deriv β
      exact ⟨K, D, hK0, fun r ↦ hK k r⟩
  let g : (Fin 1 → ℤ) → Euclid 1 → ℂ :=
    fun k ξ ↦ invS (k 0) (ξ 0) * mixedPartialFourier f k ξ
  have hf_mix :=
    (memTorusEuclidSchwartz_iff_mixedPartialFourier_decay
      f.smooth (integrable_torusEuclidSchwartz f)).mp f.memTorusEuclidSchwartz
  have hg_smooth : ∀ k : Fin 1 → ℤ, ContDiff ℝ ∞ (g k) := fun k ↦
    ((hInv_smooth (k 0)).comp euclid1EquivReal.contDiff).mul (hf_mix.1 k)
  have hg_decay : ∀ (β : Fin 1 → ℕ) (N : ℝ), 0 < N →
      ∃ C > 0, ∀ (k : Fin 1 → ℤ) (ξ : Euclid 1),
        ‖euclidPartialDeriv β (g k) ξ‖ ≤
          C * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by
    intro β N hN
    let b : ℕ := β 0
    have hβ_eq : β = fun _ : Fin 1 ↦ b := funext fun i ↦ by fin_cases i; rfl
    let F_slice : (Fin 1 → ℤ) → ℝ → ℂ :=
      fun k r ↦ mixedPartialFourier f k (euclid1EquivReal.symm r)
    have hF_smooth : ∀ k : Fin 1 → ℤ, ContDiff ℝ ∞ (F_slice k) := fun k ↦
      (hf_mix.1 k).comp (euclid1EquivReal.symm.contDiff)
    have hF_deriv : ∀ (j : ℕ) (M : ℝ), 0 < M →
        ∃ C > 0, ∀ (k : Fin 1 → ℤ) (r : ℝ),
          ‖iteratedDeriv j (F_slice k) r‖ ≤
            C * (1 + intNormSq k) ^ (-M / 2) * (1 + r ^ 2) ^ (-M / 2) := by
      intro j M hM
      obtain ⟨C, hCpos, hC⟩ := hf_mix.2 (fun _ : Fin 1 ↦ j) 0 M hM
      refine ⟨C, hCpos, fun k r ↦ ?_⟩
      let ξ : Euclid 1 := euclid1EquivReal.symm r
      have h1 := hC k ξ
      have hF_eq : mixedPartialFourier (f : Torus 1 × Euclid 1 → ℂ) k =
          fun η : Euclid 1 ↦ F_slice k (η 0) := by
        ext η; dsimp only [F_slice]; congr 1; ext i; fin_cases i; rfl
      rw [euclidMonomial_zero, abs_one, one_mul, hF_eq,
        iteratedDeriv_comp_euclid1 (hF_smooth k) j ξ] at h1
      have hξ0 : ξ 0 = r := rfl
      have hnorm : ‖ξ‖ ^ 2 = r ^ 2 := by rw [norm_euclid1_eq_abs, sq_abs, hξ0]
      rw [hξ0, hnorm] at h1
      exact h1
    choose K_fn D_fn hK0 hK using fun j : ℕ ↦ hInv_deriv j
    let Dmax : ℕ := (Finset.range (b + 1)).sup D_fn
    let N' : ℝ := N + 2 * (Dmax : ℝ)
    choose C_fn hC_pos hC using fun j : ℕ ↦ hF_deriv j N' (by positivity)
    let Ctot : ℝ := ∑ j ∈ Finset.range (b + 1), (b.choose j : ℝ) * K_fn j * C_fn (b - j)
    have hCtot : 0 ≤ Ctot := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK0 j)) (hC_pos (b - j)).le
    refine ⟨Ctot + 1, by positivity, fun k ξ ↦ ?_⟩
    have hg_eq : g k = fun η : Euclid 1 ↦ invS (k 0) (η 0) * F_slice k (η 0) := by
      ext η; dsimp only [g, F_slice]; congr 2; ext i; fin_cases i; rfl
    rw [hβ_eq, hg_eq, iteratedDeriv_comp_euclid1 ((hInv_smooth (k 0)).mul (hF_smooth k)) b ξ]
    have hleib : ‖iteratedDeriv b (invS (k 0) * F_slice k) (ξ 0)‖ ≤
        ∑ j ∈ Finset.range (b + 1),
          (b.choose j : ℝ) * ‖iteratedDeriv j (invS (k 0)) (ξ 0)‖ *
            ‖iteratedDeriv (b - j) (F_slice k) (ξ 0)‖ := by
      rw [iteratedDeriv_mul ((hInv_smooth (k 0)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        ((hF_smooth k).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hterm : ∀ j ∈ Finset.range (b + 1),
        (b.choose j : ℝ) * ‖iteratedDeriv j (invS (k 0)) (ξ 0)‖ *
          ‖iteratedDeriv (b - j) (F_slice k) (ξ 0)‖ ≤
        ((b.choose j : ℝ) * K_fn j * C_fn (b - j)) *
          (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by
      intro j hj
      have h1 := hK j (k 0) (ξ 0)
      have h2 := hC (b - j) k (ξ 0)
      have hDj : (1 + (ξ 0) ^ 2) ^ (D_fn j : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (Dmax : ℝ) := by
        rw [norm_euclid1_eq_abs, sq_abs]
        exact Real.rpow_le_rpow_of_exponent_le (by nlinarith)
          (Nat.cast_le.mpr (Finset.le_sup hj))
      have hk_le : (1 + intNormSq k) ^ (-N' / 2) ≤ (1 + intNormSq k) ^ (-N / 2) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_one_add_intNormSq k)
          (by dsimp only [N']; linarith [Nat.cast_nonneg (α := ℝ) Dmax])
      have hξ_eq : (1 + ‖ξ‖ ^ 2) ^ (Dmax : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-N' / 2) =
          (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [N']; ring
      have h2' : ‖iteratedDeriv (b - j) (F_slice k) (ξ 0)‖ ≤
          C_fn (b - j) * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N' / 2) := by
        rw [norm_euclid1_eq_abs, sq_abs]
        exact h2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk_le (hC_pos (b - j)).le) (by positivity))
      calc (b.choose j : ℝ) * ‖iteratedDeriv j (invS (k 0)) (ξ 0)‖ *
              ‖iteratedDeriv (b - j) (F_slice k) (ξ 0)‖
          ≤ (b.choose j : ℝ) * (K_fn j * (1 + ‖ξ‖ ^ 2) ^ (Dmax : ℝ)) *
              (C_fn (b - j) * (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N' / 2)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_left hDj (hK0 j))) (Nat.cast_nonneg _))
              h2' (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (hK0 j) (Real.rpow_nonneg (by positivity) _)))
        _ = ((b.choose j : ℝ) * K_fn j * C_fn (b - j)) *
              (1 + intNormSq k) ^ (-N / 2) *
              ((1 + ‖ξ‖ ^ 2) ^ (Dmax : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-N' / 2)) := by ring
        _ = ((b.choose j : ℝ) * K_fn j * C_fn (b - j)) *
              (1 + intNormSq k) ^ (-N / 2) * (1 + ‖ξ‖ ^ 2) ^ (-N / 2) := by rw [hξ_eq]
    refine hleib.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [Ctot]; linarith)
        (Real.rpow_nonneg (one_add_intNormSq_pos k).le _))
      (Real.rpow_nonneg (by positivity) _)
  let φ : TorusEuclidSchwartz 1 1 := invMixedPartialFourierSchwartz g hg_smooth hg_decay
  refine ⟨φ, eq_of_distribMixedPartialFourier_eq fun k ↦ ?_⟩
  have hk_eq : k = fun _ : Fin 1 ↦ k 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hk_eq]
  ext ψ
  let ψ_tilde : 𝓢(Euclid 1, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclid 1 ↦ invS (k 0) (ξ 0)) ψ
  have hψ_recover :
      SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclid 1 ↦ S (k 0) (ξ 0)) ψ_tilde = ψ := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (hS_growth (k 0)),
      SchwartzMap.smulLeftCLM_apply_apply (hInv_growth (k 0)), smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (hS_ne (k 0) (ξ 0)), one_mul]
  have hu_step : distribMixedPartialFourier u (fun _ : Fin 1 ↦ k 0) ψ =
      distribMixedPartialFourier (schwartzToDistrib f) (fun _ : Fin 1 ↦ k 0) ψ_tilde := by
    conv_lhs => rw [← hψ_recover]
    exact h_eq (k 0) ψ_tilde
  rw [hu_step, distribMixedPartialFourier_schwartzToDistrib,
    distribMixedPartialFourier_schwartzToDistrib,
    mixedPartialFourier_invMixedPartialFourierSchwartz g hg_smooth hg_decay]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [g, ψ_tilde]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hInv_growth (k 0)), smul_eq_mul]
  ring

/-- Schwartz global hypoellipticity (SGH) on $\mathbb{T}^m \times \mathbb{R}^n$ (Section 3,
Definition 3.1, lines 398–400): an operator $L : \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n) \to
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ is Schwartz globally hypoelliptic if whenever
$L u \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ for some
$u \in \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$, one has
$u \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
def IsSchwartzGloballyHypoelliptic {m n : ℕ}
    (L : TorusEuclidDistrib m n → TorusEuclidDistrib m n) : Prop :=
  ∀ u : TorusEuclidDistrib m n,
    IsRegularSchwartzDistrib (L u) → IsRegularSchwartzDistrib u

theorem isSchwartzGloballyHypoelliptic_def {m n : ℕ}
    (L : TorusEuclidDistrib m n → TorusEuclidDistrib m n) :
    IsSchwartzGloballyHypoelliptic L ↔
      ∀ u : TorusEuclidDistrib m n,
        IsRegularSchwartzDistrib (L u) → IsRegularSchwartzDistrib u :=
  Iff.rfl

@[simp, grind =]
theorem isSchwartzGloballyHypoelliptic_iff {m n : ℕ}
    {L : TorusEuclidDistrib m n → TorusEuclidDistrib m n} :
    IsSchwartzGloballyHypoelliptic L ↔
      ∀ u : TorusEuclidDistrib m n,
        IsRegularSchwartzDistrib (L u) → IsRegularSchwartzDistrib u :=
  Iff.rfl

end

end Papers.arxiv_2306_15578
