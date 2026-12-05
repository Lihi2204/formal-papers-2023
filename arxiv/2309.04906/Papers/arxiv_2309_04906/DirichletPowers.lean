module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredy M. Sobrado Suárez, Lesly D. Barbosa
   Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes, "Stability and
   Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic
   Effects and Intermediate Damping", arXiv:2309.04906 (v1), https://arxiv.org/abs/2309.04906.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04906.SineBasis

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.MeanInequalities

/-!
# Fractional Powers of the Dirichlet Laplacian, Lions' Interpolation, and Finite Sine Density

This module constructs the real fractional powers $A^\sigma$ ($\sigma \in \mathbb{R}$) of the
one-dimensional Dirichlet Laplacian $A = -\partial_{xx}$ on `L2Interval l` ($l > 0$) via the
orthonormal Fourier sine basis `sineBasis l hl`, and establishes their domains, bounded negative
powers, Sobolev identifications, duality/resolvent estimates, Lions' interpolation inequality, and
density of finite sine modes under standard Lean axioms for `arXiv:2309.04906v1`.

## Main declarations

* `Papers.«arxiv-2309.04906».MemFracDomain`, `fracSubmodule`, `fracSubmodule_mono`,
  `fracSubmodule_eq_top_of_nonpos`, `fracSubmodule_half_eq_h1Zero`,
  `fracSubmodule_one_eq_h2Dirichlet`
* `Papers.«arxiv-2309.04906».fracPowApply`, `fracPowLinear`, `fracPow`, `fracNegPowCLM`,
  `norm_fracNegPowCLM_le`
* `Papers.«arxiv-2309.04906».fracPow_zero_apply`, `fracPow_one_eq_dirichletLaplacian`,
  `norm_fracPow_half_eq_norm_weakDeriv`, `inner_fracPow_half_eq_inner_weakDeriv`,
  `inner_fracPow_comm`, `inner_fracPow_add`, `inner_fracPow_split`,
  `inner_dirichletLaplacian_fracNegPow`, `fracPowLinear_comp`, `norm_fracPow_le_of_le`,
  `norm_le_poincare`, `norm_fracPow_half_weakDeriv_neg_half_le`,
  `norm_weakDeriv_fracNegPow_eq`, `inner_weakDeriv_left_fracNegPow`,
  `exists_dirichletLaplacian_add_smul_eq`
* `Papers.«arxiv-2309.04906».lions_interpolation`
* `Papers.«arxiv-2309.04906».finiteSineModes`, `partialSineSum`, `dense_finiteSineModes`,
  `dense_fracSubmodule`, `dense_h1ZeroSubmodule`, `dense_h2DirichletSubmodule`,
  `tendsto_partialSineSum`, `tendsto_weakDeriv_partialSineSum_sub`,
  `tendsto_weakDeriv_partialSineSum`, `tendsto_dirichletLaplacian_partialSineSum`

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 2, Remark 1 (lines 334–339): strict
  positivity, self-adjointness, fractional powers $A^\sigma$, boundedness for $\sigma \le 0$,
  continuous embeddings $\mathfrak{D}(A^{\sigma_1}) \hookrightarrow \mathfrak{D}(A^{\sigma_2})$,
  and $\mathfrak{D}(A^{1/2}) = H_0^1(0, l)$.
* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 3.2, Theorem `Lions-Landau-Kolmogorov`
  (lines 884–889): Lions' interpolation inequality for fractional powers of $A$.
* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 3.3.2 (lines 1301–1406): resolvent splitting
  $i\lambda u_1 + A u_1 = f$ and sharp $A^{-1/2} \partial_x$ duality bound.
* Finite sine span density and truncation convergence for Galerkin approximations in Sections 2–3.

## Formalization notes

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 3.3.2 (lines 1315 and 1364): the stated
  equality $\|A^{-1/2} \psi_x\| = \|\psi\|$ fails when $\int_0^l \psi \ne 0$, since
  $A^{-1/2}$ maps into $H_0^1(0,l)$ whereas $\psi_x$ satisfies Neumann boundary behavior.
  `norm_fracPow_half_weakDeriv_neg_half_le` proves the sharp valid inequality
  $\|A^{-1/2} \psi_x\| \le \|\psi\|$, which suffices for the resolvent estimates.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real Topology lp

namespace Papers.arxiv_2309_04906

/-! ### 1. Fractional Domains `MemFracDomain` and `fracSubmodule` -/

section FractionalDomains

/-- Spectral domain predicate for $A^\sigma$: $u \in \mathfrak{D}(A^\sigma)$ iff
$\sum_k \mu_k^{2\sigma} |\langle e_k, u \rangle|^2 < \infty$. -/
def MemFracDomain (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : L2Interval l) : Prop :=
  Summable fun k : ℕ ↦
    dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr u k‖ ^ 2

theorem memFracDomain_def (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : L2Interval l) :
    MemFracDomain l hl σ u =
      Summable fun k : ℕ ↦
        dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr u k‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem memFracDomain_iff (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : L2Interval l) :
    MemFracDomain l hl σ u ↔
      Summable fun k : ℕ ↦
        dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr u k‖ ^ 2 :=
  Iff.rfl

theorem memFracDomain_zero (l : ℝ) (hl : 0 < l) (σ : ℝ) : MemFracDomain l hl σ 0 := by
  rw [memFracDomain_iff]
  simp

theorem MemFracDomain.add {l : ℝ} {hl : 0 < l} {σ : ℝ} {u v : L2Interval l}
    (hu : MemFracDomain l hl σ u) (hv : MemFracDomain l hl σ v) :
    MemFracDomain l hl σ (u + v) := by
  rw [memFracDomain_iff] at hu hv ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _) (sq_nonneg _))
    (fun k ↦ ?_) ((hu.add hv).mul_left 2)
  have hnorm : ‖(sineBasis l hl).repr (u + v) k‖ ^ 2 ≤
      2 * (‖(sineBasis l hl).repr u k‖ ^ 2 + ‖(sineBasis l hl).repr v k‖ ^ 2) := by
    rw [map_add, lp.coeFn_add, Pi.add_apply]
    have htri := norm_add_le ((sineBasis l hl).repr u k) ((sineBasis l hl).repr v k)
    nlinarith [sq_nonneg (‖(sineBasis l hl).repr u k‖ - ‖(sineBasis l hl).repr v k‖),
      sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr htri]
  calc
    dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr (u + v) k‖ ^ 2
        ≤ dirichletEigval l k ^ (2 * σ) *
            (2 * (‖(sineBasis l hl).repr u k‖ ^ 2 + ‖(sineBasis l hl).repr v k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (dirichletEigval_pos hl k).le _)
    _ = 2 * (dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr u k‖ ^ 2 +
            dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr v k‖ ^ 2) := by ring

theorem MemFracDomain.smul {l : ℝ} {hl : 0 < l} {σ : ℝ} (c : ℂ) {u : L2Interval l}
    (hu : MemFracDomain l hl σ u) : MemFracDomain l hl σ (c • u) := by
  rw [memFracDomain_iff] at hu ⊢
  refine (hu.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

theorem MemFracDomain.neg {l : ℝ} {hl : 0 < l} {σ : ℝ} {u : L2Interval l}
    (hu : MemFracDomain l hl σ u) : MemFracDomain l hl σ (-u) := by
  simpa using hu.smul (-1)

theorem MemFracDomain.sub {l : ℝ} {hl : 0 < l} {σ : ℝ} {u v : L2Interval l}
    (hu : MemFracDomain l hl σ u) (hv : MemFracDomain l hl σ v) :
    MemFracDomain l hl σ (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Domain $\mathfrak{D}(A^\sigma)$ as a complex submodule of `L2Interval l`. -/
def fracSubmodule (l : ℝ) (hl : 0 < l) (σ : ℝ) : Submodule ℂ (L2Interval l) where
  carrier := {u | MemFracDomain l hl σ u}
  zero_mem' := memFracDomain_zero l hl σ
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

theorem fracSubmodule_def (l : ℝ) (hl : 0 < l) (σ : ℝ) :
    (fracSubmodule l hl σ : Set (L2Interval l)) = {u | MemFracDomain l hl σ u} := by
  rfl

@[simp, grind =]
theorem mem_fracSubmodule_iff (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : L2Interval l) :
    u ∈ fracSubmodule l hl σ ↔ MemFracDomain l hl σ u :=
  Iff.rfl

private lemma eigval_rpow_le_of_le {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) (k : ℕ) :
    dirichletEigval l k ^ (2 * σ₂) ≤
      ((Real.pi / l) ^ 2) ^ (2 * (σ₂ - σ₁)) * dirichletEigval l k ^ (2 * σ₁) := by
  have hpi : 0 < (Real.pi / l) ^ 2 := by positivity [Real.pi_pos]
  have hk := dirichletEigval_pos hl k
  have hlow := sq_pi_div_le_dirichletEigval hl k
  have hdiff : 2 * (σ₂ - σ₁) ≤ 0 := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hpi hlow hdiff
  calc
    dirichletEigval l k ^ (2 * σ₂)
        = dirichletEigval l k ^ (2 * (σ₂ - σ₁) + 2 * σ₁) := by ring_nf
    _ = dirichletEigval l k ^ (2 * (σ₂ - σ₁)) * dirichletEigval l k ^ (2 * σ₁) :=
          Real.rpow_add hk _ _
    _ ≤ ((Real.pi / l) ^ 2) ^ (2 * (σ₂ - σ₁)) * dirichletEigval l k ^ (2 * σ₁) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hk.le _)

theorem MemFracDomain.mono {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) {u : L2Interval l}
    (hu : MemFracDomain l hl σ₁ u) : MemFracDomain l hl σ₂ u := by
  rw [memFracDomain_iff] at hu ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _) (sq_nonneg _))
    (fun k ↦ ?_) (hu.mul_left (((Real.pi / l) ^ 2) ^ (2 * (σ₂ - σ₁))))
  calc
    dirichletEigval l k ^ (2 * σ₂) * ‖(sineBasis l hl).repr u k‖ ^ 2
        ≤ (((Real.pi / l) ^ 2) ^ (2 * (σ₂ - σ₁)) * dirichletEigval l k ^ (2 * σ₁)) *
            ‖(sineBasis l hl).repr u k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (eigval_rpow_le_of_le hl hσ k) (sq_nonneg _)
    _ = ((Real.pi / l) ^ 2) ^ (2 * (σ₂ - σ₁)) *
            (dirichletEigval l k ^ (2 * σ₁) * ‖(sineBasis l hl).repr u k‖ ^ 2) := by ring

theorem fracSubmodule_mono {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) :
    fracSubmodule l hl σ₁ ≤ fracSubmodule l hl σ₂ :=
  fun _ hu ↦ hu.mono hl hσ

theorem fracSubmodule_zero_eq_top (l : ℝ) (hl : 0 < l) : fracSubmodule l hl 0 = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_fracSubmodule_iff, memFracDomain_iff]
  have hsum := (sineBasis l hl).summable_norm_sq_inner u
  refine hsum.congr fun k ↦ ?_
  rw [HilbertBasis.repr_apply_apply, mul_zero, Real.rpow_zero, one_mul]

theorem fracSubmodule_eq_top_of_nonpos (l : ℝ) (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0) :
    fracSubmodule l hl σ = ⊤ :=
  top_le_iff.mp ((fracSubmodule_zero_eq_top l hl).symm ▸ fracSubmodule_mono hl hσ)

theorem fracSubmodule_le_half (l : ℝ) (hl : 0 < l) (σ : ℝ) :
    fracSubmodule l hl σ ≤ fracSubmodule l hl (σ / 2) := by
  rcases le_or_gt 0 σ with hσ | hσ
  · exact fracSubmodule_mono hl (by linarith)
  · rw [fracSubmodule_eq_top_of_nonpos l hl (show σ / 2 ≤ 0 by linarith)]
    exact le_top

theorem fracSubmodule_half_eq_h1Zero (l : ℝ) (hl : 0 < l) :
    fracSubmodule l hl (1 / 2) = h1ZeroSubmodule l := by
  ext u
  rw [mem_fracSubmodule_iff, memFracDomain_iff, mem_h1ZeroSubmodule_iff_summable hl u]
  simp only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

theorem fracSubmodule_one_eq_h2Dirichlet (l : ℝ) (hl : 0 < l) :
    fracSubmodule l hl 1 = h2DirichletSubmodule l := by
  ext u
  rw [mem_fracSubmodule_iff, memFracDomain_iff, mem_h2DirichletSubmodule_iff_summable hl u]
  simp only [mul_one, Real.rpow_two]

theorem sineBasis_mem_fracSubmodule (l : ℝ) (hl : 0 < l) (σ : ℝ) (k : ℕ) :
    sineBasis l hl k ∈ fracSubmodule l hl σ := by
  rw [mem_fracSubmodule_iff, memFracDomain_iff]
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  rw [Finset.mem_singleton] at hj
  rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne hj, norm_zero, sq,
    mul_zero, mul_zero]

end FractionalDomains

/-! ### 2. Fractional Operators `fracPowLinear`, `fracPow`, and Bounded `fracNegPowCLM` -/

section FractionalOperators

private lemma memℓp_fracPow (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : L2Interval l)
    (hu : MemFracDomain l hl σ u) :
    Memℓp (fun k : ℕ ↦ ((dirichletEigval l k ^ σ : ℝ) : ℂ) * (sineBasis l hl).repr u k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (memFracDomain_iff l hl σ u |>.mp hu).congr fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _), mul_pow]
  rw [← Real.rpow_two (dirichletEigval l k ^ σ),
    ← Real.rpow_mul (dirichletEigval_pos hl k).le, mul_comm σ 2]

/-- Apply $A^\sigma$ to an element `u : L2Interval l` satisfying `MemFracDomain l hl σ u`. -/
def fracPowApply (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : L2Interval l)
    (hu : MemFracDomain l hl σ u) : L2Interval l :=
  (sineBasis l hl).repr.symm ⟨_, memℓp_fracPow l hl σ u hu⟩

@[simp]
theorem sineBasis_repr_fracPowApply (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : L2Interval l)
    (hu : MemFracDomain l hl σ u) (k : ℕ) :
    (sineBasis l hl).repr (fracPowApply l hl σ u hu) k =
      ((dirichletEigval l k ^ σ : ℝ) : ℂ) * (sineBasis l hl).repr u k := by
  rw [fracPowApply, LinearIsometryEquiv.apply_symm_apply]

theorem hasSum_fracPowApply (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : L2Interval l)
    (hu : MemFracDomain l hl σ u) :
    HasSum
      (fun k : ℕ ↦
        (((dirichletEigval l k ^ σ : ℝ) : ℂ) * (sineBasis l hl).repr u k) • sineBasis l hl k)
      (fracPowApply l hl σ u hu) := by
  simpa only [sineBasis_repr_fracPowApply] using
    (sineBasis l hl).hasSum_repr (fracPowApply l hl σ u hu)

/-- Linear operator $A^\sigma : \mathfrak{D}(A^\sigma) \to L^2(0, l; \mathbb{C})$. -/
def fracPowLinear (l : ℝ) (hl : 0 < l) (σ : ℝ) : fracSubmodule l hl σ →ₗ[ℂ] L2Interval l where
  toFun u := fracPowApply l hl σ u.1 u.2
  map_add' u v := by
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    have hL := sineBasis_repr_fracPowApply l hl σ (u + v).1 (u + v).2 k
    have h1 := sineBasis_repr_fracPowApply l hl σ u.1 u.2 k
    have h2 := sineBasis_repr_fracPowApply l hl σ v.1 v.2 k
    have hR : (sineBasis l hl).repr
        (fracPowApply l hl σ u.1 u.2 + fracPowApply l hl σ v.1 v.2) k =
        ((dirichletEigval l k ^ σ : ℝ) : ℂ) * (sineBasis l hl).repr (u + v).1 k := by
      rw [map_add, lp.coeFn_add, Pi.add_apply, h1, h2, Submodule.coe_add, map_add, lp.coeFn_add,
        Pi.add_apply]
      ring
    exact hL.trans hR.symm
  map_smul' c u := by
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    have hL := sineBasis_repr_fracPowApply l hl σ (c • u).1 (c • u).2 k
    have h1 := sineBasis_repr_fracPowApply l hl σ u.1 u.2 k
    have hR : (sineBasis l hl).repr (c • fracPowApply l hl σ u.1 u.2) k =
        ((dirichletEigval l k ^ σ : ℝ) : ℂ) * (sineBasis l hl).repr (c • u).1 k := by
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h1, Submodule.coe_smul, map_smul,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    exact hL.trans (by simpa only [RingHom.id_apply] using hR.symm)

theorem fracPowLinear_def (l : ℝ) (hl : 0 < l) (σ : ℝ) :
    ⇑(fracPowLinear l hl σ) =
      fun u ↦ fracPowApply l hl σ u.1 ((mem_fracSubmodule_iff l hl σ u.1).mp u.2) := by
  rfl

theorem fracPowLinear_apply (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : fracSubmodule l hl σ) :
    fracPowLinear l hl σ u =
      fracPowApply l hl σ u.1 ((mem_fracSubmodule_iff l hl σ u.1).mp u.2) := by
  rfl

@[simp]
theorem sineBasis_repr_fracPow (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : fracSubmodule l hl σ) (k : ℕ) :
    (sineBasis l hl).repr (fracPowLinear l hl σ u) k =
      ((dirichletEigval l k ^ σ : ℝ) : ℂ) * (sineBasis l hl).repr (u : L2Interval l) k := by
  rw [fracPowLinear_apply, sineBasis_repr_fracPowApply]

/-- Unbounded operator $A^\sigma : \mathfrak{D}(A^\sigma) \subset L^2(0, l) \to L^2(0, l)$. -/
@[expose] def fracPow (l : ℝ) (hl : 0 < l) (σ : ℝ) : L2Interval l →ₗ.[ℂ] L2Interval l where
  domain := fracSubmodule l hl σ
  toFun := fracPowLinear l hl σ

@[simp]
theorem fracPow_domain (l : ℝ) (hl : 0 < l) (σ : ℝ) :
    (fracPow l hl σ).domain = fracSubmodule l hl σ :=
  rfl

@[simp]
theorem fracPow_apply (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : fracSubmodule l hl σ) :
    fracPow l hl σ u = fracPowLinear l hl σ u :=
  rfl

theorem fracPowLinear_sineBasis (l : ℝ) (hl : 0 < l) (σ : ℝ) (k : ℕ) :
    fracPowLinear l hl σ ⟨sineBasis l hl k, sineBasis_mem_fracSubmodule l hl σ k⟩ =
      ((dirichletEigval l k ^ σ : ℝ) : ℂ) • sineBasis l hl k := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun j ↦ ?_))
  rw [sineBasis_repr_fracPow, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with hjk
  · subst hjk; simp
  · simp

theorem norm_sq_eq_tsum (l : ℝ) (hl : 0 < l) (x : L2Interval l) :
    ‖x‖ ^ 2 = ∑' k : ℕ, ‖(sineBasis l hl).repr x k‖ ^ 2 := by
  have h := ((sineBasis l hl).tsum_norm_sq_inner x).symm
  refine h.trans (tsum_congr fun k ↦ ?_)
  rw [HilbertBasis.repr_apply_apply]

theorem norm_fracPow_sq_eq_tsum (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : fracSubmodule l hl σ) :
    ‖fracPowLinear l hl σ u‖ ^ 2 =
      ∑' k : ℕ,
        dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr (u : L2Interval l) k‖ ^ 2 := by
  rw [norm_sq_eq_tsum l hl]
  refine tsum_congr fun k ↦ ?_
  rw [sineBasis_repr_fracPow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _), mul_pow,
    ← Real.rpow_two (dirichletEigval l k ^ σ),
    ← Real.rpow_mul (dirichletEigval_pos hl k).le, mul_comm σ 2]

theorem inner_eq_tsum (l : ℝ) (hl : 0 < l) (x y : L2Interval l) :
    ⟪x, y⟫_ℂ = ∑' k : ℕ, star ((sineBasis l hl).repr x k) * (sineBasis l hl).repr y k := by
  rw [← (sineBasis l hl).tsum_inner_mul_inner x y]
  refine tsum_congr fun k ↦ ?_
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ← inner_conj_symm x (sineBasis l hl k), Complex.star_def]

theorem inner_fracPow_eq_tsum (l : ℝ) (hl : 0 < l) (σ : ℝ) (u : fracSubmodule l hl σ)
    (y : L2Interval l) :
    ⟪fracPowLinear l hl σ u, y⟫_ℂ =
      ∑' k : ℕ,
        ((dirichletEigval l k ^ σ : ℝ) : ℂ) *
          star ((sineBasis l hl).repr (u : L2Interval l) k) *
          (sineBasis l hl).repr y k := by
  rw [inner_eq_tsum l hl]
  refine tsum_congr fun k ↦ ?_
  rw [sineBasis_repr_fracPow, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

theorem inner_fracPow_fracPow_eq_tsum {l : ℝ} (hl : 0 < l) (α β : ℝ)
    (u : fracSubmodule l hl α) (v : fracSubmodule l hl β) :
    ⟪fracPowLinear l hl α u, fracPowLinear l hl β v⟫_ℂ =
      ∑' k : ℕ,
        ((dirichletEigval l k ^ (α + β) : ℝ) : ℂ) *
          star ((sineBasis l hl).repr (u : L2Interval l) k) *
          (sineBasis l hl).repr (v : L2Interval l) k := by
  rw [inner_eq_tsum l hl]
  refine tsum_congr fun k ↦ ?_
  rw [sineBasis_repr_fracPow, sineBasis_repr_fracPow, star_mul, Complex.star_def,
    Complex.conj_ofReal, Real.rpow_add (dirichletEigval_pos hl k), Complex.ofReal_mul]
  ring

theorem norm_fracPow_le_of_le {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ} (hle : σ₂ ≤ σ₁)
    (u : fracSubmodule l hl σ₁) :
    ‖fracPowLinear l hl σ₂ ⟨u, fracSubmodule_mono hl hle u.2⟩‖ ≤
      ((Real.pi / l) ^ 2) ^ (σ₂ - σ₁) * ‖fracPowLinear l hl σ₁ u‖ := by
  set C : ℝ := ((Real.pi / l) ^ 2) ^ (σ₂ - σ₁)
  have hC : 0 ≤ C := Real.rpow_nonneg (sq_nonneg _) _
  have hsq : ‖fracPowLinear l hl σ₂ ⟨u, fracSubmodule_mono hl hle u.2⟩‖ ^ 2 ≤
      (C * ‖fracPowLinear l hl σ₁ u‖) ^ 2 := by
    rw [norm_fracPow_sq_eq_tsum, mul_pow, norm_fracPow_sq_eq_tsum, ← tsum_mul_left]
    have hsum1 := memFracDomain_iff l hl σ₁ u.1 |>.mp u.2
    have hsum2 := memFracDomain_iff l hl σ₂ u.1 |>.mp (fracSubmodule_mono hl hle u.2)
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum2 (hsum1.mul_left (C ^ 2))
    have hC2 : C ^ 2 = ((Real.pi / l) ^ 2) ^ (2 * (σ₂ - σ₁)) := by
      dsimp only [C]
      rw [← Real.rpow_two (((Real.pi / l) ^ 2) ^ (σ₂ - σ₁)),
        ← Real.rpow_mul (sq_nonneg _), mul_comm (σ₂ - σ₁) 2]
    rw [hC2]
    calc
      dirichletEigval l k ^ (2 * σ₂) * ‖(sineBasis l hl).repr (u : L2Interval l) k‖ ^ 2
          ≤ (((Real.pi / l) ^ 2) ^ (2 * (σ₂ - σ₁)) * dirichletEigval l k ^ (2 * σ₁)) *
              ‖(sineBasis l hl).repr (u : L2Interval l) k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (eigval_rpow_le_of_le hl hle k) (sq_nonneg _)
      _ = ((Real.pi / l) ^ 2) ^ (2 * (σ₂ - σ₁)) *
              (dirichletEigval l k ^ (2 * σ₁) *
                ‖(sineBasis l hl).repr (u : L2Interval l) k‖ ^ 2) := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

private lemma norm_fracPow_nonpos_le (l : ℝ) (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0) (u : L2Interval l) :
    ‖fracPowLinear l hl σ
        ⟨u, (fracSubmodule_eq_top_of_nonpos l hl hσ).symm ▸ Submodule.mem_top⟩‖ ≤
      ((Real.pi / l) ^ 2) ^ σ * ‖u‖ := by
  have hu0 : u ∈ fracSubmodule l hl 0 :=
    (fracSubmodule_zero_eq_top l hl).symm ▸ Submodule.mem_top
  have h := norm_fracPow_le_of_le hl hσ ⟨u, hu0⟩
  have h0 : fracPowLinear l hl 0 ⟨u, hu0⟩ = u := by
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    simp
  rw [h0, sub_zero] at h
  exact h

/-- Bounded continuous linear operator $A^\sigma \in \mathcal{L}(L^2(0, l))$ for $\sigma \le 0$. -/
def fracNegPowCLM (l : ℝ) (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0) :
    L2Interval l →L[ℂ] L2Interval l :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        fracPowLinear l hl σ
          ⟨u, (fracSubmodule_eq_top_of_nonpos l hl hσ).symm ▸ Submodule.mem_top⟩
      map_add' := fun u v ↦ by
        rw [← (fracPowLinear l hl σ).map_add]
        rfl
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        rw [← (fracPowLinear l hl σ).map_smul]
        rfl }
    (((Real.pi / l) ^ 2) ^ σ)
    (norm_fracPow_nonpos_le l hl hσ)

theorem fracNegPowCLM_def (l : ℝ) (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0) :
    ⇑(fracNegPowCLM l hl hσ) = fun u ↦
      fracPowLinear l hl σ
        ⟨u, (fracSubmodule_eq_top_of_nonpos l hl hσ).symm ▸ Submodule.mem_top⟩ := by
  rfl

@[simp]
theorem fracNegPowCLM_apply (l : ℝ) (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0) (u : L2Interval l) :
    fracNegPowCLM l hl hσ u =
      fracPowLinear l hl σ
        ⟨u, (fracSubmodule_eq_top_of_nonpos l hl hσ).symm ▸ Submodule.mem_top⟩ := by
  rfl

theorem sineBasis_repr_fracNegPowCLM (l : ℝ) (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0)
    (u : L2Interval l) (k : ℕ) :
    (sineBasis l hl).repr (fracNegPowCLM l hl hσ u) k =
      ((dirichletEigval l k ^ σ : ℝ) : ℂ) * (sineBasis l hl).repr u k := by
  rw [fracNegPowCLM_apply, sineBasis_repr_fracPow]

theorem norm_fracNegPowCLM_le (l : ℝ) (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0) :
    ‖fracNegPowCLM l hl hσ‖ ≤ ((Real.pi / l) ^ 2) ^ σ :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (sq_nonneg _) σ) _

end FractionalOperators

/-! ### 3. Algebraic Identities, Embeddings, Duality, and Resolvent Estimates -/

section IdentitiesAndDuality

theorem fracPow_zero_apply {l : ℝ} (hl : 0 < l) (u : fracSubmodule l hl 0) :
    fracPowLinear l hl 0 u = (u : L2Interval l) := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  simp

theorem fracNegPowCLM_zero (l : ℝ) (hl : 0 < l) :
    fracNegPowCLM l hl (le_refl 0) = ContinuousLinearMap.id ℂ (L2Interval l) := by
  ext u
  rw [fracNegPowCLM_apply, fracPow_zero_apply hl, ContinuousLinearMap.id_apply]

theorem fracPow_one_eq_dirichletLaplacian {l : ℝ} (hl : 0 < l) {u : L2Interval l}
    (hu1 : u ∈ fracSubmodule l hl 1) (hu2 : u ∈ h2DirichletSubmodule l) :
    fracPowLinear l hl 1 ⟨u, hu1⟩ = dirichletLaplacian l hl ⟨u, hu2⟩ := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have h1 := sineBasis_repr_fracPow l hl 1 ⟨u, hu1⟩ k
  have h2 := sineBasis_repr_dirichletLaplacian hl ⟨u, hu2⟩ k
  rw [Real.rpow_one] at h1
  exact h1.trans h2.symm

theorem norm_fracPow_half_eq_norm_weakDeriv {l : ℝ} (hl : 0 < l) {u : L2Interval l}
    (hu : u ∈ fracSubmodule l hl (1 / 2)) (hu' : u ∈ h1ZeroSubmodule l) :
    ‖fracPowLinear l hl (1 / 2) ⟨u, hu⟩‖ = ‖weakDeriv l hl ⟨u, hu'⟩‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_fracPow_sq_eq_tsum, norm_weakDeriv_sq_eq_tsum hl ⟨u, hu'⟩]
  simp only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

theorem inner_fracPow_half_eq_inner_weakDeriv {l : ℝ} (hl : 0 < l) {u v : L2Interval l}
    (hu : u ∈ fracSubmodule l hl (1 / 2)) (hv : v ∈ fracSubmodule l hl (1 / 2))
    (hu' : u ∈ h1ZeroSubmodule l) (hv' : v ∈ h1ZeroSubmodule l) :
    ⟪fracPowLinear l hl (1 / 2) ⟨u, hu⟩, fracPowLinear l hl (1 / 2) ⟨v, hv⟩⟫_ℂ =
      ⟪weakDeriv l hl ⟨u, hu'⟩, weakDeriv l hl ⟨v, hv'⟩⟫_ℂ := by
  let T1 : h1ZeroSubmodule l →ₗ[ℂ] L2Interval l :=
    { toFun := fun w ↦ fracPowLinear l hl (1 / 2) ⟨w.1, (fracSubmodule_half_eq_h1Zero l hl).ge w.2⟩
      map_add' := fun x y ↦ by rw [← (fracPowLinear l hl (1 / 2)).map_add]; rfl
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [← (fracPowLinear l hl (1 / 2)).map_smul]
        rfl }
  let T2 : h1ZeroSubmodule l →ₗ[ℂ] L2Interval l := weakDeriv l hl
  have hnorm : ∀ w : h1ZeroSubmodule l, ‖T1 w‖ ^ 2 = ‖T2 w‖ ^ 2 := fun w ↦ by
    change ‖fracPowLinear l hl (1 / 2) ⟨w.1, (fracSubmodule_half_eq_h1Zero l hl).ge w.2⟩‖ ^ 2 =
      ‖weakDeriv l hl w‖ ^ 2
    rw [norm_fracPow_half_eq_norm_weakDeriv hl _ w.2]
  have hpol : ∀ x y : L2Interval l,
      (4 : ℂ) * ⟪x, y⟫_ℂ =
        ((‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * ((‖x + Complex.I • y‖ ^ 2 - ‖x - Complex.I • y‖ ^ 2 : ℝ) : ℂ) := by
    intro x y
    have h1 : (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 : ℝ) = 4 * (⟪x, y⟫_ℂ).re := by
      rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex]
      ring
    have h2 : (‖x + Complex.I • y‖ ^ 2 - ‖x - Complex.I • y‖ ^ 2 : ℝ) =
        -(4 * (⟪x, y⟫_ℂ).im) := by
      rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_smul_right]
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        one_mul, zero_sub]
      ring
    rw [h1, h2]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  have hadd := hnorm (⟨u, hu'⟩ + ⟨v, hv'⟩)
  have hsub := hnorm (⟨u, hu'⟩ - ⟨v, hv'⟩)
  have haddi := hnorm (⟨u, hu'⟩ + Complex.I • ⟨v, hv'⟩)
  have hsubi := hnorm (⟨u, hu'⟩ - Complex.I • ⟨v, hv'⟩)
  simp only [map_add, map_sub, map_smul] at hadd hsub haddi hsubi
  have ha : ‖T1 ⟨u, hu'⟩ + T1 ⟨v, hv'⟩‖ ^ 2 - ‖T1 ⟨u, hu'⟩ - T1 ⟨v, hv'⟩‖ ^ 2 =
      ‖T2 ⟨u, hu'⟩ + T2 ⟨v, hv'⟩‖ ^ 2 - ‖T2 ⟨u, hu'⟩ - T2 ⟨v, hv'⟩‖ ^ 2 := by
    linarith
  have hb : ‖T1 ⟨u, hu'⟩ + Complex.I • T1 ⟨v, hv'⟩‖ ^ 2 -
        ‖T1 ⟨u, hu'⟩ - Complex.I • T1 ⟨v, hv'⟩‖ ^ 2 =
      ‖T2 ⟨u, hu'⟩ + Complex.I • T2 ⟨v, hv'⟩‖ ^ 2 -
        ‖T2 ⟨u, hu'⟩ - Complex.I • T2 ⟨v, hv'⟩‖ ^ 2 := by
    linarith
  change (4 : ℂ) * ⟪T1 ⟨u, hu'⟩, T1 ⟨v, hv'⟩⟫_ℂ = (4 : ℂ) * ⟪T2 ⟨u, hu'⟩, T2 ⟨v, hv'⟩⟫_ℂ
  rw [hpol (T1 ⟨u, hu'⟩) (T1 ⟨v, hv'⟩), hpol (T2 ⟨u, hu'⟩) (T2 ⟨v, hv'⟩), ha, hb]

theorem inner_fracPow_comm {l : ℝ} (hl : 0 < l) (σ : ℝ) (u v : fracSubmodule l hl σ) :
    ⟪fracPowLinear l hl σ u, (v : L2Interval l)⟫_ℂ =
      ⟪(u : L2Interval l), fracPowLinear l hl σ v⟫_ℂ := by
  rw [inner_fracPow_eq_tsum l hl σ u (v : L2Interval l), ← inner_conj_symm,
    inner_fracPow_eq_tsum l hl σ v (u : L2Interval l), ← Complex.star_def, tsum_star]
  refine tsum_congr fun k ↦ ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

theorem inner_fracPow_add {l : ℝ} (hl : 0 < l) {α β : ℝ} {u v : L2Interval l}
    (hu : u ∈ fracSubmodule l hl α) (hv : v ∈ fracSubmodule l hl β)
    (huab : u ∈ fracSubmodule l hl (α + β)) :
    ⟪fracPowLinear l hl (α + β) ⟨u, huab⟩, v⟫_ℂ =
      ⟪fracPowLinear l hl α ⟨u, hu⟩, fracPowLinear l hl β ⟨v, hv⟩⟫_ℂ := by
  rw [inner_fracPow_eq_tsum l hl (α + β) ⟨u, huab⟩ v,
    inner_fracPow_fracPow_eq_tsum hl α β ⟨u, hu⟩ ⟨v, hv⟩]

theorem inner_fracPow_split {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ}
    (u : fracSubmodule l hl σ₁) (v : fracSubmodule l hl σ₂)
    (hu : (u : L2Interval l) ∈ fracSubmodule l hl (σ₁ + σ₂)) :
    ⟪fracPowLinear l hl (σ₁ + σ₂) ⟨u.1, hu⟩, (v : L2Interval l)⟫_ℂ =
      ⟪fracPowLinear l hl σ₁ u, fracPowLinear l hl σ₂ v⟫_ℂ :=
  inner_fracPow_add hl u.2 v.2 hu

theorem inner_fracPow_split_right {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ}
    (u : fracSubmodule l hl σ₁) (v : fracSubmodule l hl σ₂)
    (hv : (v : L2Interval l) ∈ fracSubmodule l hl (σ₁ + σ₂)) :
    ⟪(u : L2Interval l), fracPowLinear l hl (σ₁ + σ₂) ⟨v.1, hv⟩⟫_ℂ =
      ⟪fracPowLinear l hl σ₁ u, fracPowLinear l hl σ₂ v⟫_ℂ := by
  rw [← inner_conj_symm, inner_fracPow_eq_tsum l hl (σ₁ + σ₂) ⟨v.1, hv⟩ (u : L2Interval l),
    ← Complex.star_def, tsum_star, inner_fracPow_fracPow_eq_tsum hl σ₁ σ₂ u v]
  refine tsum_congr fun k ↦ ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

theorem inner_fracPow_eq_inner_fracPow_of_add_eq {l : ℝ} (hl : 0 < l)
    {α₁ β₁ α₂ β₂ : ℝ} (hsum : α₁ + β₁ = α₂ + β₂) {u v : L2Interval l}
    (hu1 : u ∈ fracSubmodule l hl α₁) (hv1 : v ∈ fracSubmodule l hl β₁)
    (hu2 : u ∈ fracSubmodule l hl α₂) (hv2 : v ∈ fracSubmodule l hl β₂) :
    ⟪fracPowLinear l hl α₁ ⟨u, hu1⟩, fracPowLinear l hl β₁ ⟨v, hv1⟩⟫_ℂ =
      ⟪fracPowLinear l hl α₂ ⟨u, hu2⟩, fracPowLinear l hl β₂ ⟨v, hv2⟩⟫_ℂ := by
  rw [inner_fracPow_fracPow_eq_tsum hl α₁ β₁ ⟨u, hu1⟩ ⟨v, hv1⟩,
    inner_fracPow_fracPow_eq_tsum hl α₂ β₂ ⟨u, hu2⟩ ⟨v, hv2⟩, hsum]

theorem inner_fracPow_self_eq_norm_sq {l : ℝ} (hl : 0 < l) (σ : ℝ) (u : fracSubmodule l hl σ) :
    ⟪fracPowLinear l hl σ u, (u : L2Interval l)⟫_ℂ =
      ((‖fracPowLinear l hl (σ / 2) ⟨u.1, fracSubmodule_le_half l hl σ u.2⟩‖ ^ 2 : ℝ) : ℂ) := by
  have heq := inner_fracPow_eq_inner_fracPow_of_add_eq hl (by ring : σ + 0 = σ / 2 + σ / 2)
    (u := u.1) (v := u.1) u.2 ((fracSubmodule_zero_eq_top l hl).symm ▸ Submodule.mem_top)
    (fracSubmodule_le_half l hl σ u.2) (fracSubmodule_le_half l hl σ u.2)
  rw [fracPow_zero_apply hl] at heq
  rw [heq]
  simp

theorem fracPowLinear_mem_fracSubmodule_iff {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ}
    (u : fracSubmodule l hl σ₂) :
    fracPowLinear l hl σ₂ u ∈ fracSubmodule l hl σ₁ ↔
      (u : L2Interval l) ∈ fracSubmodule l hl (σ₁ + σ₂) := by
  rw [mem_fracSubmodule_iff, memFracDomain_iff, mem_fracSubmodule_iff, memFracDomain_iff]
  refine summable_congr fun k ↦ ?_
  rw [sineBasis_repr_fracPow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _), mul_pow,
    ← Real.rpow_two (dirichletEigval l k ^ σ₂),
    ← Real.rpow_mul (dirichletEigval_pos hl k).le, mul_comm σ₂ 2,
    ← mul_assoc, ← Real.rpow_add (dirichletEigval_pos hl k)]
  ring_nf

theorem fracPowLinear_comp {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ} (u : L2Interval l)
    (hu2 : u ∈ fracSubmodule l hl σ₂) (hu12 : u ∈ fracSubmodule l hl (σ₁ + σ₂)) :
    fracPowLinear l hl σ₁
        ⟨fracPowLinear l hl σ₂ ⟨u, hu2⟩,
          (fracPowLinear_mem_fracSubmodule_iff hl ⟨u, hu2⟩).mpr hu12⟩ =
      fracPowLinear l hl (σ₁ + σ₂) ⟨u, hu12⟩ := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have h1 := sineBasis_repr_fracPow l hl σ₁
    ⟨fracPowLinear l hl σ₂ ⟨u, hu2⟩,
      (fracPowLinear_mem_fracSubmodule_iff hl ⟨u, hu2⟩).mpr hu12⟩ k
  have h2 := sineBasis_repr_fracPow l hl σ₂ ⟨u, hu2⟩ k
  have h3 := sineBasis_repr_fracPow l hl (σ₁ + σ₂) ⟨u, hu12⟩ k
  rw [h2] at h1
  refine h1.trans (h3.trans ?_).symm
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (dirichletEigval_pos hl k)]

theorem fracNegPowCLM_mem_fracSubmodule {l : ℝ} (hl : 0 < l) {σ α : ℝ} (hσ : σ ≤ 0)
    (hα : α + σ ≤ 0) (u : L2Interval l) :
    fracNegPowCLM l hl hσ u ∈ fracSubmodule l hl α := by
  rw [fracNegPowCLM_apply, fracPowLinear_mem_fracSubmodule_iff hl]
  rw [fracSubmodule_eq_top_of_nonpos l hl hα]
  exact Submodule.mem_top

theorem fracPowLinear_fracNegPowCLM {l : ℝ} (hl : 0 < l) {σ α : ℝ} (hσ : σ ≤ 0)
    (hα : α + σ ≤ 0) (u : L2Interval l) :
    fracPowLinear l hl α
        ⟨fracNegPowCLM l hl hσ u, fracNegPowCLM_mem_fracSubmodule hl hσ hα u⟩ =
      fracNegPowCLM l hl hα u := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have h1 := sineBasis_repr_fracPow l hl α
    ⟨fracNegPowCLM l hl hσ u, fracNegPowCLM_mem_fracSubmodule hl hσ hα u⟩ k
  have h2 := sineBasis_repr_fracNegPowCLM l hl hσ u k
  have h3 := sineBasis_repr_fracNegPowCLM l hl hα u k
  rw [h2] at h1
  refine h1.trans (h3.trans ?_).symm
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (dirichletEigval_pos hl k)]

theorem fracNegPowCLM_fracPowLinear {l : ℝ} (hl : 0 < l) {σ α : ℝ} (hσ : σ ≤ 0)
    (u : fracSubmodule l hl α) :
    fracNegPowCLM l hl hσ (fracPowLinear l hl α u) =
      fracPowLinear l hl (σ + α) ⟨u.1, fracSubmodule_mono hl (by linarith) u.2⟩ := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have h1 := sineBasis_repr_fracNegPowCLM l hl hσ (fracPowLinear l hl α u) k
  have h2 := sineBasis_repr_fracPow l hl α u k
  have h3 := sineBasis_repr_fracPow l hl (σ + α)
    ⟨u.1, fracSubmodule_mono hl (by linarith) u.2⟩ k
  rw [h2] at h1
  refine h1.trans (h3.trans ?_).symm
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (dirichletEigval_pos hl k)]

theorem fracNegPowCLM_comp {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≤ 0) (hσ₂ : σ₂ ≤ 0)
    (u : L2Interval l) :
    fracNegPowCLM l hl hσ₁ (fracNegPowCLM l hl hσ₂ u) =
      fracNegPowCLM l hl (add_nonpos hσ₁ hσ₂) u := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have h1 := sineBasis_repr_fracNegPowCLM l hl hσ₁ (fracNegPowCLM l hl hσ₂ u) k
  have h2 := sineBasis_repr_fracNegPowCLM l hl hσ₂ u k
  have h3 := sineBasis_repr_fracNegPowCLM l hl (add_nonpos hσ₁ hσ₂) u k
  rw [h2] at h1
  refine h1.trans (h3.trans ?_).symm
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (dirichletEigval_pos hl k)]

theorem fracNegPowCLM_fracPowLinear_eq_self {l : ℝ} (hl : 0 < l) {α : ℝ} (hα : 0 ≤ α)
    (u : fracSubmodule l hl α) :
    fracNegPowCLM l hl (neg_nonpos.mpr hα) (fracPowLinear l hl α u) = (u : L2Interval l) := by
  rw [fracNegPowCLM_fracPowLinear]
  have h0 : -α + α = 0 := neg_add_cancel α
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have h1 := sineBasis_repr_fracPow l hl (-α + α)
    ⟨u.1, fracSubmodule_mono hl (by linarith) u.2⟩ k
  refine h1.trans ?_
  dsimp only
  rw [h0, Real.rpow_zero, Complex.ofReal_one, one_mul]

theorem fracPowLinear_neg_fracNegPowCLM {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0)
    (u : L2Interval l) :
    fracPowLinear l hl (-σ)
        ⟨fracNegPowCLM l hl hσ u,
          fracNegPowCLM_mem_fracSubmodule hl hσ (show -σ + σ ≤ 0 by linarith) u⟩ = u := by
  rw [fracPowLinear_fracNegPowCLM hl hσ (by linarith), fracNegPowCLM_apply]
  have h0 : -σ + σ = 0 := neg_add_cancel σ
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have h1 := sineBasis_repr_fracPow l hl (-σ + σ)
    ⟨u, (fracSubmodule_eq_top_of_nonpos l hl (show -σ + σ ≤ 0 by linarith)).symm ▸
      Submodule.mem_top⟩ k
  refine h1.trans ?_
  dsimp only
  rw [h0, Real.rpow_zero, Complex.ofReal_one, one_mul]

theorem inner_fracNegPowCLM_comm {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0)
    (u v : L2Interval l) :
    ⟪fracNegPowCLM l hl hσ u, v⟫_ℂ = ⟪u, fracNegPowCLM l hl hσ v⟫_ℂ := by
  rw [fracNegPowCLM_apply, fracNegPowCLM_apply]
  exact inner_fracPow_comm hl σ
    ⟨u, (fracSubmodule_eq_top_of_nonpos l hl hσ).symm ▸ Submodule.mem_top⟩
    ⟨v, (fracSubmodule_eq_top_of_nonpos l hl hσ).symm ▸ Submodule.mem_top⟩

theorem inner_dirichletLaplacian_fracNegPow {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0)
    (u : h2DirichletSubmodule l) (v : L2Interval l) :
    ⟪dirichletLaplacian l hl u, fracNegPowCLM l hl hσ v⟫_ℂ =
      ⟪fracPowLinear l hl (1 + σ)
          ⟨(u : L2Interval l),
            fracSubmodule_mono hl (by linarith) ((fracSubmodule_one_eq_h2Dirichlet l hl).ge u.2)⟩,
        v⟫_ℂ := by
  have hu1 : (u : L2Interval l) ∈ fracSubmodule l hl 1 :=
    (fracSubmodule_one_eq_h2Dirichlet l hl).ge u.2
  have hA : dirichletLaplacian l hl u = fracPowLinear l hl 1 ⟨u.1, hu1⟩ :=
    (fracPow_one_eq_dirichletLaplacian hl hu1 u.2).symm
  rw [hA, fracNegPowCLM_apply]
  have heq := inner_fracPow_eq_inner_fracPow_of_add_eq hl (by ring : (1 : ℝ) + σ = (1 + σ) + 0)
    (u := u.1) (v := v) hu1 ((fracSubmodule_eq_top_of_nonpos l hl hσ).symm ▸ Submodule.mem_top)
    (fracSubmodule_mono hl (by linarith) hu1)
    ((fracSubmodule_zero_eq_top l hl).symm ▸ Submodule.mem_top)
  rw [fracPow_zero_apply hl] at heq
  exact heq

theorem norm_le_poincare {l : ℝ} (hl : 0 < l) (u : h1ZeroSubmodule l) :
    ‖(u : L2Interval l)‖ ≤ (l / Real.pi) * ‖weakDeriv l hl u‖ := by
  have hu : (u : L2Interval l) ∈ fracSubmodule l hl (1 / 2) :=
    (fracSubmodule_half_eq_h1Zero l hl).ge u.2
  have h := norm_fracPow_le_of_le hl (by norm_num : (0 : ℝ) ≤ 1 / 2) ⟨u.1, hu⟩
  rw [fracPow_zero_apply hl, norm_fracPow_half_eq_norm_weakDeriv hl hu u.2] at h
  have hconst : ((Real.pi / l) ^ 2) ^ (0 - 1 / 2 : ℝ) = l / Real.pi := by
    rw [zero_sub, show -(1 / 2 : ℝ) = (1 / 2 : ℝ) * (-1) by norm_num,
      Real.rpow_mul (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity [Real.pi_pos]), Real.rpow_neg_one, inv_div]
  rwa [hconst] at h

theorem fracNegPowCLM_mem_h1Zero {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ -1 / 2)
    (u : L2Interval l) :
    fracNegPowCLM l hl (hσ.trans (by norm_num)) u ∈ h1ZeroSubmodule l := by
  rw [← fracSubmodule_half_eq_h1Zero l hl]
  exact fracNegPowCLM_mem_fracSubmodule hl (hσ.trans (by norm_num)) (by linarith) u

theorem norm_weakDeriv_fracNegPow_eq {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ -1 / 2)
    (u : L2Interval l) :
    ‖weakDeriv l hl
      ⟨fracNegPowCLM l hl (hσ.trans (by norm_num)) u, fracNegPowCLM_mem_h1Zero hl hσ u⟩‖ =
      ‖fracPowLinear l hl (σ + 1 / 2)
        ⟨u, (fracSubmodule_eq_top_of_nonpos l hl (show σ + 1 / 2 ≤ 0 by linarith)).symm ▸
          Submodule.mem_top⟩‖ := by
  have hmem := fracNegPowCLM_mem_fracSubmodule hl (hσ.trans (by norm_num))
    (show 1 / 2 + σ ≤ 0 by linarith) u
  have heq1 := (norm_fracPow_half_eq_norm_weakDeriv hl hmem
    (fracNegPowCLM_mem_h1Zero hl hσ u)).symm
  have heq2 : fracPowLinear l hl (1 / 2)
        ⟨fracNegPowCLM l hl (hσ.trans (by norm_num)) u, hmem⟩ =
      fracPowLinear l hl (σ + 1 / 2)
        ⟨u, (fracSubmodule_eq_top_of_nonpos l hl (show σ + 1 / 2 ≤ 0 by linarith)).symm ▸
          Submodule.mem_top⟩ := by
    rw [fracPowLinear_fracNegPowCLM hl (hσ.trans (by norm_num)) (show 1 / 2 + σ ≤ 0 by linarith) u,
      fracNegPowCLM_apply]
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    have hL := sineBasis_repr_fracPow l hl (1 / 2 + σ)
      ⟨u, (fracSubmodule_eq_top_of_nonpos l hl (show 1 / 2 + σ ≤ 0 by linarith)).symm ▸
        Submodule.mem_top⟩ k
    have hR := sineBasis_repr_fracPow l hl (σ + 1 / 2)
      ⟨u, (fracSubmodule_eq_top_of_nonpos l hl (show σ + 1 / 2 ≤ 0 by linarith)).symm ▸
        Submodule.mem_top⟩ k
    refine hL.trans (hR.trans ?_).symm
    dsimp only
    rw [add_comm (1 / 2) σ]
  exact heq1.trans (congrArg norm heq2)

theorem norm_weakDeriv_fracNegPow_neg_half {l : ℝ} (hl : 0 < l) (u : L2Interval l) :
    ‖weakDeriv l hl
      ⟨fracNegPowCLM l hl (by norm_num : (-1 / 2 : ℝ) ≤ 0) u,
        fracNegPowCLM_mem_h1Zero hl le_rfl u⟩‖ = ‖u‖ := by
  rw [norm_weakDeriv_fracNegPow_eq hl le_rfl u]
  have hadd : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
  have hzero :
      fracPowLinear l hl ((-1 / 2 : ℝ) + 1 / 2)
        ⟨u, (fracSubmodule_eq_top_of_nonpos l hl (show (-1 / 2 : ℝ) + 1 / 2 ≤ 0 by norm_num)).symm ▸
          Submodule.mem_top⟩ = u := by
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    have h1 := sineBasis_repr_fracPow l hl ((-1 / 2 : ℝ) + 1 / 2)
      ⟨u, (fracSubmodule_eq_top_of_nonpos l hl (show (-1 / 2 : ℝ) + 1 / 2 ≤ 0 by norm_num)).symm ▸
        Submodule.mem_top⟩ k
    refine h1.trans ?_
    dsimp only
    rw [hadd, Real.rpow_zero, Complex.ofReal_one, one_mul]
  rw [hzero]

theorem inner_weakDeriv_left {l : ℝ} (hl : 0 < l) (v w : h1ZeroSubmodule l) :
    ⟪weakDeriv l hl v, (w : L2Interval l)⟫_ℂ = -⟪(v : L2Interval l), weakDeriv l hl w⟫_ℂ := by
  obtain ⟨fv, hfv, hvfv⟩ := memH1Zero_iff l v.1 |>.mp (mem_h1ZeroSubmodule_iff l v.1 |>.mp v.2)
  obtain ⟨fw, hfw, hwfw⟩ := memH1Zero_iff l w.1 |>.mp (mem_h1ZeroSubmodule_iff l w.1 |>.mp w.2)
  have hdv := coeFn_weakDeriv_ae_eq hl v hfv hvfv
  have hdw := coeFn_weakDeriv_ae_eq hl w hfw hwfw
  rw [inner_eq_l2IntervalPairing_swap hl.le _ _ hdv hwfw,
    inner_eq_l2IntervalPairing_swap hl.le _ _ hvfv hdw,
    TauCeti.l2IntervalPairing_deriv_of_h1Zero hl.le hfw.isInH1Interval hfv, neg_neg]

theorem inner_weakDeriv_left_fracNegPow {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ -1 / 2)
    (v : h1ZeroSubmodule l) (w : L2Interval l) :
    ⟪weakDeriv l hl v, fracNegPowCLM l hl (hσ.trans (by norm_num)) w⟫_ℂ =
      -⟪(v : L2Interval l),
        weakDeriv l hl
          ⟨fracNegPowCLM l hl (hσ.trans (by norm_num)) w,
            fracNegPowCLM_mem_h1Zero hl hσ w⟩⟫_ℂ :=
  inner_weakDeriv_left hl v ⟨_, fracNegPowCLM_mem_h1Zero hl hσ w⟩

theorem inner_fracNegPow_weakDeriv {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ -1 / 2)
    (g : L2Interval l) (ψ : h1ZeroSubmodule l) :
    ⟪g, fracNegPowCLM l hl (hσ.trans (by norm_num)) (weakDeriv l hl ψ)⟫_ℂ =
      -⟪weakDeriv l hl
          ⟨fracNegPowCLM l hl (hσ.trans (by norm_num)) g, fracNegPowCLM_mem_h1Zero hl hσ g⟩,
        (ψ : L2Interval l)⟫_ℂ := by
  rw [← inner_fracNegPowCLM_comm hl (hσ.trans (by norm_num)) g (weakDeriv l hl ψ),
    ← inner_conj_symm (fracNegPowCLM l hl (hσ.trans (by norm_num)) g) (weakDeriv l hl ψ),
    inner_weakDeriv_left hl ψ ⟨_, fracNegPowCLM_mem_h1Zero hl hσ g⟩,
    map_neg, inner_conj_symm]

private lemma inner_self_complex_eq_ofReal {l : ℝ} (x : L2Interval l) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp

theorem norm_fracNegPow_weakDeriv_le {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ -1 / 2)
    (ψ : h1ZeroSubmodule l) :
    ‖fracNegPowCLM l hl (hσ.trans (by norm_num)) (weakDeriv l hl ψ)‖ ≤
      ((Real.pi / l) ^ 2) ^ (σ + 1 / 2) * ‖(ψ : L2Interval l)‖ := by
  set w : L2Interval l := fracNegPowCLM l hl (hσ.trans (by norm_num)) (weakDeriv l hl ψ)
  set C : ℝ := ((Real.pi / l) ^ 2) ^ (σ + 1 / 2)
  have hC : 0 ≤ C := Real.rpow_nonneg (sq_nonneg _) _
  have hw_sq : ‖w‖ ^ 2 ≤ (C * ‖(ψ : L2Interval l)‖) * ‖w‖ := by
    have hself : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := (inner_self_complex_eq_ofReal w).symm
    have hnorm : ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ := by
      rw [← hself, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm]
    have hibp := inner_fracNegPow_weakDeriv hl hσ w ψ
    change ⟪w, w⟫_ℂ = -⟪weakDeriv l hl
        ⟨fracNegPowCLM l hl (hσ.trans (by norm_num)) w, fracNegPowCLM_mem_h1Zero hl hσ w⟩,
      (ψ : L2Interval l)⟫_ℂ at hibp
    rw [hibp, norm_neg]
    calc
      ‖⟪weakDeriv l hl ⟨fracNegPowCLM l hl (hσ.trans (by norm_num)) w,
            fracNegPowCLM_mem_h1Zero hl hσ w⟩, (ψ : L2Interval l)⟫_ℂ‖
          ≤ ‖weakDeriv l hl ⟨fracNegPowCLM l hl (hσ.trans (by norm_num)) w,
              fracNegPowCLM_mem_h1Zero hl hσ w⟩‖ * ‖(ψ : L2Interval l)‖ :=
            norm_inner_le_norm _ _
      _ = ‖fracNegPowCLM l hl (by linarith : σ + 1 / 2 ≤ 0) w‖ * ‖(ψ : L2Interval l)‖ := by
            rw [norm_weakDeriv_fracNegPow_eq hl hσ w]; rfl
      _ ≤ (‖fracNegPowCLM l hl (by linarith : σ + 1 / 2 ≤ 0)‖ * ‖w‖) * ‖(ψ : L2Interval l)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg _)
      _ ≤ (C * ‖w‖) * ‖(ψ : L2Interval l)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_fracNegPowCLM_le l hl (by linarith))
                (norm_nonneg _))
              (norm_nonneg _)
      _ = (C * ‖(ψ : L2Interval l)‖) * ‖w‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
  · rw [← hw0]; exact mul_nonneg hC (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hw_sq) hwpos

theorem norm_fracPow_half_weakDeriv_neg_half_le {l : ℝ} (hl : 0 < l) (ψ : h1ZeroSubmodule l) :
    ‖fracNegPowCLM l hl (by norm_num : (-1 / 2 : ℝ) ≤ 0) (weakDeriv l hl ψ)‖ ≤
      ‖(ψ : L2Interval l)‖ := by
  have h := norm_fracNegPow_weakDeriv_le hl le_rfl ψ
  have h0 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
  simpa only [h0, Real.rpow_zero, one_mul] using h

theorem dirichletLaplacian_add_smul_estimates {l : ℝ} (hl : 0 < l) {lam : ℝ} {f : L2Interval l}
    {u₁ : h2DirichletSubmodule l}
    (hu₁ : ((lam : ℂ) * Complex.I) • (u₁ : L2Interval l) + dirichletLaplacian l hl u₁ = f) :
    |lam| * ‖(u₁ : L2Interval l)‖ ≤ ‖f‖ ∧
      |lam| ^ (1 / 2 : ℝ) *
          ‖fracPowLinear l hl (1 / 2)
            ⟨u₁.1, fracSubmodule_mono hl (by norm_num : (1 / 2 : ℝ) ≤ 1)
              ((fracSubmodule_one_eq_h2Dirichlet l hl).ge u₁.2)⟩‖ ≤ ‖f‖ ∧
        ‖dirichletLaplacian l hl u₁‖ ≤ ‖f‖ := by
  have hu_half : (u₁ : L2Interval l) ∈ fracSubmodule l hl (1 / 2) :=
    fracSubmodule_mono hl (by norm_num : (1 / 2 : ℝ) ≤ 1)
      ((fracSubmodule_one_eq_h2Dirichlet l hl).ge u₁.2)
  have hu_h1 : (u₁ : L2Interval l) ∈ h1ZeroSubmodule l :=
    h2DirichletSubmodule_le_h1ZeroSubmodule l u₁.2
  have heq1 : ⟪(u₁ : L2Interval l), f⟫_ℂ =
      ((lam * ‖(u₁ : L2Interval l)‖ ^ 2 : ℝ) : ℂ) * Complex.I +
        ((‖fracPowLinear l hl (1 / 2) ⟨u₁.1, hu_half⟩‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hu₁, inner_add_right, inner_smul_right, inner_self_complex_eq_ofReal,
      inner_dirichletLaplacian_right hl u₁ ⟨u₁.1, hu_h1⟩, inner_self_complex_eq_ofReal,
      ← norm_fracPow_half_eq_norm_weakDeriv hl hu_half hu_h1, Complex.ofReal_mul]
    ring
  have him : lam * ‖(u₁ : L2Interval l)‖ ^ 2 = (⟪(u₁ : L2Interval l), f⟫_ℂ : ℂ).im := by
    have h := congrArg Complex.im heq1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] at h
    exact h.symm
  have hre : ‖fracPowLinear l hl (1 / 2) ⟨u₁.1, hu_half⟩‖ ^ 2 =
      (⟪(u₁ : L2Interval l), f⟫_ℂ : ℂ).re := by
    have h := congrArg Complex.re heq1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero] at h
    linarith
  have hbd1 : |lam| * ‖(u₁ : L2Interval l)‖ ≤ ‖f‖ := by
    have hmul : (|lam| * ‖(u₁ : L2Interval l)‖) * ‖(u₁ : L2Interval l)‖ ≤
        ‖f‖ * ‖(u₁ : L2Interval l)‖ := by
      calc
        (|lam| * ‖(u₁ : L2Interval l)‖) * ‖(u₁ : L2Interval l)‖
            = |lam * ‖(u₁ : L2Interval l)‖ ^ 2| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (‖(u₁ : L2Interval l)‖))]; ring
        _ = |(⟪(u₁ : L2Interval l), f⟫_ℂ : ℂ).im| := by rw [him]
        _ ≤ ‖⟪(u₁ : L2Interval l), f⟫_ℂ‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(u₁ : L2Interval l)‖ * ‖f‖ := norm_inner_le_norm _ _
        _ = ‖f‖ * ‖(u₁ : L2Interval l)‖ := mul_comm _ _
    rcases eq_or_lt_of_le (norm_nonneg (u₁ : L2Interval l)) with hu0 | hupos
    · rw [← hu0, mul_zero]; exact norm_nonneg f
    · exact le_of_mul_le_mul_right hmul hupos
  have hbd2 : |lam| ^ (1 / 2 : ℝ) * ‖fracPowLinear l hl (1 / 2) ⟨u₁.1, hu_half⟩‖ ≤ ‖f‖ := by
    have hsq : (|lam| ^ (1 / 2 : ℝ) * ‖fracPowLinear l hl (1 / 2) ⟨u₁.1, hu_half⟩‖) ^ 2 ≤
        ‖f‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_two (|lam| ^ (1 / 2 : ℝ)), ← Real.rpow_mul (abs_nonneg lam),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, hre]
      calc
        |lam| * (⟪(u₁ : L2Interval l), f⟫_ℂ : ℂ).re
            ≤ |lam| * ‖⟪(u₁ : L2Interval l), f⟫_ℂ‖ :=
              mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (abs_nonneg _)
        _ ≤ |lam| * (‖(u₁ : L2Interval l)‖ * ‖f‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
        _ = (|lam| * ‖(u₁ : L2Interval l)‖) * ‖f‖ := by ring
        _ ≤ ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_right hbd1 (norm_nonneg _)
        _ = ‖f‖ ^ 2 := by ring
    exact (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _))
      (norm_nonneg _)).mp hsq
  have heq2 : ⟪dirichletLaplacian l hl u₁, f⟫_ℂ =
      ((lam * ‖fracPowLinear l hl (1 / 2) ⟨u₁.1, hu_half⟩‖ ^ 2 : ℝ) : ℂ) * Complex.I +
        ((‖dirichletLaplacian l hl u₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hu₁, inner_add_right, inner_smul_right, inner_dirichletLaplacian_left hl u₁ ⟨u₁.1, hu_h1⟩,
      inner_self_complex_eq_ofReal, inner_self_complex_eq_ofReal,
      ← norm_fracPow_half_eq_norm_weakDeriv hl hu_half hu_h1, Complex.ofReal_mul]
    ring
  have hre2 : ‖dirichletLaplacian l hl u₁‖ ^ 2 = (⟪dirichletLaplacian l hl u₁, f⟫_ℂ : ℂ).re := by
    have h := congrArg Complex.re heq2
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero] at h
    linarith
  have hbd3 : ‖dirichletLaplacian l hl u₁‖ ≤ ‖f‖ := by
    have hmul : ‖dirichletLaplacian l hl u₁‖ * ‖dirichletLaplacian l hl u₁‖ ≤
        ‖f‖ * ‖dirichletLaplacian l hl u₁‖ := by
      calc
        ‖dirichletLaplacian l hl u₁‖ * ‖dirichletLaplacian l hl u₁‖
            = ‖dirichletLaplacian l hl u₁‖ ^ 2 := by ring
        _ = (⟪dirichletLaplacian l hl u₁, f⟫_ℂ : ℂ).re := hre2
        _ ≤ ‖⟪dirichletLaplacian l hl u₁, f⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖dirichletLaplacian l hl u₁‖ * ‖f‖ := norm_inner_le_norm _ _
        _ = ‖f‖ * ‖dirichletLaplacian l hl u₁‖ := mul_comm _ _
    rcases eq_or_lt_of_le (norm_nonneg (dirichletLaplacian l hl u₁)) with hA0 | hApos
    · rw [← hA0]; exact norm_nonneg f
    · exact le_of_mul_le_mul_right hmul hApos
  exact ⟨hbd1, hbd2, hbd3⟩

theorem exists_dirichletLaplacian_add_smul_eq {l : ℝ} (hl : 0 < l) (lam : ℝ) (f : L2Interval l) :
    ∃! u₁ : h2DirichletSubmodule l,
      ((lam : ℂ) * Complex.I) • (u₁ : L2Interval l) + dirichletLaplacian l hl u₁ = f := by
  let c : ℕ → ℂ := fun k ↦
    ((lam : ℂ) * Complex.I + (dirichletEigval l k : ℂ))⁻¹ * (sineBasis l hl).repr f k
  have hc_norm : ∀ k : ℕ, ‖(lam : ℂ) * Complex.I + (dirichletEigval l k : ℂ)‖ ^ 2 =
      lam ^ 2 + dirichletEigval l k ^ 2 := fun k ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  have hc_le : ∀ k : ℕ, dirichletEigval l k ^ 2 * ‖c k‖ ^ 2 ≤ ‖(sineBasis l hl).repr f k‖ ^ 2 := by
    intro k
    have hden_pos : 0 < lam ^ 2 + dirichletEigval l k ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (dirichletEigval_pos hl k))
    have hden_sq : dirichletEigval l k ^ 2 ≤ lam ^ 2 + dirichletEigval l k ^ 2 := by
      linarith [sq_nonneg lam]
    dsimp only [c]
    rw [norm_mul, norm_inv, mul_pow, inv_pow, hc_norm k]
    calc
      dirichletEigval l k ^ 2 *
          ((lam ^ 2 + dirichletEigval l k ^ 2)⁻¹ * ‖(sineBasis l hl).repr f k‖ ^ 2)
          = (dirichletEigval l k ^ 2 / (lam ^ 2 + dirichletEigval l k ^ 2)) *
              ‖(sineBasis l hl).repr f k‖ ^ 2 := by ring
      _ ≤ 1 * ‖(sineBasis l hl).repr f k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr hden_sq) (sq_nonneg _)
      _ = ‖(sineBasis l hl).repr f k‖ ^ 2 := one_mul _
  have hf_sum : Summable fun k : ℕ ↦ ‖(sineBasis l hl).repr f k‖ ^ 2 :=
    ((sineBasis l hl).summable_norm_sq_inner f).congr fun k ↦ by
      rw [HilbertBasis.repr_apply_apply]
  have hc_lp : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hf_sum.mul_left (((Real.pi / l) ^ 2) ^ 2)⁻¹)
    have hpi : 0 < ((Real.pi / l) ^ 2) ^ 2 := by positivity [Real.pi_pos]
    have hlow := sq_pi_div_le_dirichletEigval hl k
    have hsq : ((Real.pi / l) ^ 2) ^ 2 ≤ dirichletEigval l k ^ 2 :=
      sq_le_sq₀ (by positivity [Real.pi_pos]) (dirichletEigval_pos hl k).le |>.mpr hlow
    have hle1 : ((Real.pi / l) ^ 2) ^ 2 * ‖c k‖ ^ 2 ≤ ‖(sineBasis l hl).repr f k‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans (hc_le k)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (le_inv_mul_iff₀ hpi).mpr hle1
  let u₀ : L2Interval l := (sineBasis l hl).repr.symm ⟨c, hc_lp⟩
  have hu₀_repr : ∀ k : ℕ, (sineBasis l hl).repr u₀ k = c k := fun k ↦ by
    change ((sineBasis l hl).repr ((sineBasis l hl).repr.symm ⟨c, hc_lp⟩)) k = c k
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hu₀_h2 : u₀ ∈ h2DirichletSubmodule l := by
    rw [mem_h2DirichletSubmodule_iff_summable hl u₀]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ ?_) hf_sum
    rw [hu₀_repr]
    exact hc_le k
  let u₁ : h2DirichletSubmodule l := ⟨u₀, hu₀_h2⟩
  have hu₁_eq : ((lam : ℂ) * Complex.I) • (u₁ : L2Interval l) + dirichletLaplacian l hl u₁ = f := by
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    have hA := sineBasis_repr_dirichletLaplacian hl u₁ k
    rw [map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      hA]
    change ((lam : ℂ) * Complex.I) * (sineBasis l hl).repr u₀ k +
        (dirichletEigval l k : ℂ) * (sineBasis l hl).repr u₀ k = (sineBasis l hl).repr f k
    rw [hu₀_repr]
    have hne : (lam : ℂ) * Complex.I + (dirichletEigval l k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, Complex.zero_re] at hre
      exact (dirichletEigval_pos hl k).ne' (by linarith)
    dsimp only [c]
    calc
      ((lam : ℂ) * Complex.I) *
            (((lam : ℂ) * Complex.I + (dirichletEigval l k : ℂ))⁻¹ * (sineBasis l hl).repr f k) +
          (dirichletEigval l k : ℂ) *
            (((lam : ℂ) * Complex.I + (dirichletEigval l k : ℂ))⁻¹ * (sineBasis l hl).repr f k)
          = (((lam : ℂ) * Complex.I + (dirichletEigval l k : ℂ)) *
              ((lam : ℂ) * Complex.I + (dirichletEigval l k : ℂ))⁻¹) *
              (sineBasis l hl).repr f k := by ring
      _ = (sineBasis l hl).repr f k := by rw [mul_inv_cancel₀ hne, one_mul]
  refine ⟨u₁, hu₁_eq, ?_⟩
  intro v hv
  have hmap : dirichletLaplacian l hl (v - u₁) =
      dirichletLaplacian l hl v - dirichletLaplacian l hl u₁ :=
    (dirichletLaplacian l hl).map_sub v u₁
  have hdiff : ((lam : ℂ) * Complex.I) • ((v - u₁ : h2DirichletSubmodule l) : L2Interval l) +
      dirichletLaplacian l hl (v - u₁) = 0 := by
    rw [Submodule.coe_sub, hmap, smul_sub, sub_add_sub_comm, hv, hu₁_eq, sub_self]
  have hest := (dirichletLaplacian_add_smul_estimates hl hdiff).2.2
  rw [norm_zero] at hest
  have hA0 : dirichletLaplacian l hl (v - u₁) = 0 := norm_le_zero_iff.mp hest
  have hpoinc := norm_le_poincare hl
    ⟨((v - u₁ : h2DirichletSubmodule l) : L2Interval l),
      h2DirichletSubmodule_le_h1ZeroSubmodule l (v - u₁).2⟩
  have hhalf_sq :
      ‖weakDeriv l hl
        ⟨((v - u₁ : h2DirichletSubmodule l) : L2Interval l),
          h2DirichletSubmodule_le_h1ZeroSubmodule l (v - u₁).2⟩‖ ^ 2 = 0 := by
    have hid := inner_dirichletLaplacian_left hl (v - u₁)
      ⟨((v - u₁ : h2DirichletSubmodule l) : L2Interval l),
        h2DirichletSubmodule_le_h1ZeroSubmodule l (v - u₁).2⟩
    rw [hA0, inner_zero_left, inner_self_complex_eq_ofReal] at hid
    exact Complex.ofReal_eq_zero.mp hid.symm
  have hwd0 : ‖weakDeriv l hl
      ⟨((v - u₁ : h2DirichletSubmodule l) : L2Interval l),
        h2DirichletSubmodule_le_h1ZeroSubmodule l (v - u₁).2⟩‖ = 0 :=
    sq_eq_zero_iff.mp hhalf_sq
  rw [hwd0, mul_zero] at hpoinc
  have hsub0 : ((v - u₁ : h2DirichletSubmodule l) : L2Interval l) = 0 :=
    norm_le_zero_iff.mp hpoinc
  exact sub_eq_zero.mp (Subtype.ext hsub0)

theorem exists_dirichletLaplacian_add_smul_eq_estimates {l : ℝ} (hl : 0 < l) (lam : ℝ)
    (f : L2Interval l) :
    ∃ u₁ : h2DirichletSubmodule l,
      ((lam : ℂ) * Complex.I) • (u₁ : L2Interval l) + dirichletLaplacian l hl u₁ = f ∧
      |lam| * ‖(u₁ : L2Interval l)‖ ≤ ‖f‖ ∧
      |lam| ^ (1 / 2 : ℝ) *
          ‖fracPowLinear l hl (1 / 2)
            ⟨u₁.1, fracSubmodule_mono hl (by norm_num : (1 / 2 : ℝ) ≤ 1)
              ((fracSubmodule_one_eq_h2Dirichlet l hl).ge u₁.2)⟩‖ ≤ ‖f‖ ∧
      ‖dirichletLaplacian l hl u₁‖ ≤ ‖f‖ := by
  obtain ⟨u₁, hu₁, _⟩ := exists_dirichletLaplacian_add_smul_eq hl lam f
  exact ⟨u₁, hu₁, dirichletLaplacian_add_smul_estimates hl hu₁⟩

end IdentitiesAndDuality

/-! ### 4. Lions' Interpolation Theorem (`Lions-Landau-Kolmogorov`) -/

section LionsInterpolation

private lemma repr_eq_zero_of_norm_fracPow_eq_zero {l : ℝ} (hl : 0 < l) {σ : ℝ}
    (u : fracSubmodule l hl σ) (hu : ‖fracPowLinear l hl σ u‖ = 0) (k : ℕ) :
    (sineBasis l hl).repr u.1 k = 0 := by
  have hsum : Summable fun j : ℕ ↦
      dirichletEigval l j ^ (2 * σ) * ‖(sineBasis l hl).repr u.1 j‖ ^ 2 :=
    (mem_fracSubmodule_iff l hl σ u.1).mp u.2
  have htsum : ∑' j : ℕ,
      dirichletEigval l j ^ (2 * σ) * ‖(sineBasis l hl).repr u.1 j‖ ^ 2 = 0 := by
    rw [← norm_fracPow_sq_eq_tsum l hl σ u, hu, sq, mul_zero]
  have hle : dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr u.1 k‖ ^ 2 ≤ 0 := by
    calc
      dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr u.1 k‖ ^ 2
          ≤ ∑' j : ℕ, dirichletEigval l j ^ (2 * σ) * ‖(sineBasis l hl).repr u.1 j‖ ^ 2 :=
            hsum.le_tsum k fun j _ ↦
              mul_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl j).le _) (sq_nonneg _)
      _ = 0 := htsum
  have hterm0 : dirichletEigval l k ^ (2 * σ) * ‖(sineBasis l hl).repr u.1 k‖ ^ 2 = 0 :=
    le_antisymm hle
      (mul_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _) (sq_nonneg _))
  have hpos : 0 < dirichletEigval l k ^ (2 * σ) :=
    Real.rpow_pos_of_pos (dirichletEigval_pos hl k) _
  have hsq0 : ‖(sineBasis l hl).repr u.1 k‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hterm0).resolve_left hpos.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Lions' interpolation inequality: for $\alpha < \beta < \gamma$ and
$u \in \mathfrak{D}(A^\gamma)$,
$\|A^\beta u\| \le \|A^\alpha u\|^{(\gamma - \beta)/(\gamma - \alpha)}
\|A^\gamma u\|^{(\beta - \alpha)/(\gamma - \alpha)}$. -/
theorem lions_interpolation {l : ℝ} (hl : 0 < l) {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (u : fracSubmodule l hl γ) :
    ‖fracPowLinear l hl β ⟨u, fracSubmodule_mono hl hβγ.le u.2⟩‖ ≤
      ‖fracPowLinear l hl α ⟨u, fracSubmodule_mono hl (hαβ.trans hβγ).le u.2⟩‖ ^
          ((γ - β) / (γ - α)) *
        ‖fracPowLinear l hl γ u‖ ^ ((β - α) / (γ - α)) := by
  let uα : fracSubmodule l hl α := ⟨u.1, fracSubmodule_mono hl (hαβ.trans hβγ).le u.2⟩
  let uβ : fracSubmodule l hl β := ⟨u.1, fracSubmodule_mono hl hβγ.le u.2⟩
  set Nα : ℝ := ‖fracPowLinear l hl α uα‖
  set Nγ : ℝ := ‖fracPowLinear l hl γ u‖
  set θ : ℝ := (β - α) / (γ - α)
  have hγα : 0 < γ - α := sub_pos.mpr (hαβ.trans hβγ)
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hαβ.le) hγα.le
  have hθ₁ : θ ≤ 1 := (div_le_one hγα).mpr (sub_le_sub_right hβγ.le α)
  have h1θ : 1 - θ = (γ - β) / (γ - α) := by
    dsimp only [θ]; field_simp; ring
  rw [← h1θ]
  by_cases hα0 : Nα = 0
  · have hzero : fracPowLinear l hl β uβ = 0 := by
      refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
      rw [sineBasis_repr_fracPow, repr_eq_zero_of_norm_fracPow_eq_zero hl uα hα0 k, mul_zero,
        map_zero, lp.coeFn_zero, Pi.zero_apply]
    change ‖fracPowLinear l hl β uβ‖ ≤ Nα ^ (1 - θ) * Nγ ^ θ
    rw [hzero, norm_zero]
    positivity
  · by_cases hγ0 : Nγ = 0
    · have hzero : fracPowLinear l hl β uβ = 0 := by
        refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
        rw [sineBasis_repr_fracPow, repr_eq_zero_of_norm_fracPow_eq_zero hl u hγ0 k, mul_zero,
          map_zero, lp.coeFn_zero, Pi.zero_apply]
      change ‖fracPowLinear l hl β uβ‖ ≤ Nα ^ (1 - θ) * Nγ ^ θ
      rw [hzero, norm_zero]
      positivity
    · have hNα : 0 < Nα := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα0)
      have hNγ : 0 < Nγ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hγ0)
      have hA : 0 < Nα ^ 2 := sq_pos_of_pos hNα
      have hC : 0 < Nγ ^ 2 := sq_pos_of_pos hNγ
      let fα : ℕ → ℝ := fun k ↦
        dirichletEigval l k ^ (2 * α) * ‖(sineBasis l hl).repr u.1 k‖ ^ 2
      let fβ : ℕ → ℝ := fun k ↦
        dirichletEigval l k ^ (2 * β) * ‖(sineBasis l hl).repr u.1 k‖ ^ 2
      let fγ : ℕ → ℝ := fun k ↦
        dirichletEigval l k ^ (2 * γ) * ‖(sineBasis l hl).repr u.1 k‖ ^ 2
      have hfα_sum : Summable fα := (mem_fracSubmodule_iff l hl α u.1).mp uα.2
      have hfγ_sum : Summable fγ := (mem_fracSubmodule_iff l hl γ u.1).mp u.2
      have hexp : (1 - θ) * (2 * α) + θ * (2 * γ) = 2 * β := by
        dsimp only [θ]; field_simp; ring
      have h1θ_add : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
      have hpoint : ∀ k : ℕ, fβ k ≤
          ((1 - θ) * (fα k / Nα ^ 2) + θ * (fγ k / Nγ ^ 2)) *
            ((Nα ^ 2) ^ (1 - θ) * (Nγ ^ 2) ^ θ) := by
        intro k
        have hfα_nn : 0 ≤ fα k :=
          mul_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _) (sq_nonneg _)
        have hfγ_nn : 0 ≤ fγ k :=
          mul_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _) (sq_nonneg _)
        have hgeom : fβ k = (fα k) ^ (1 - θ) * (fγ k) ^ θ := by
          dsimp only [fα, fβ, fγ]
          have hμpos := dirichletEigval_pos hl k
          rw [Real.mul_rpow (Real.rpow_nonneg hμpos.le _) (sq_nonneg _),
            Real.mul_rpow (Real.rpow_nonneg hμpos.le _) (sq_nonneg _),
            ← Real.rpow_mul hμpos.le, ← Real.rpow_mul hμpos.le]
          calc
            dirichletEigval l k ^ (2 * β) * ‖(sineBasis l hl).repr u.1 k‖ ^ 2
                = dirichletEigval l k ^ ((1 - θ) * (2 * α) + θ * (2 * γ)) *
                    (‖(sineBasis l hl).repr u.1 k‖ ^ 2) ^ ((1 - θ) + θ) := by
                  rw [hexp, h1θ_add, Real.rpow_one]
            _ = (dirichletEigval l k ^ (2 * α * (1 - θ)) * dirichletEigval l k ^ (2 * γ * θ)) *
                  ((‖(sineBasis l hl).repr u.1 k‖ ^ 2) ^ (1 - θ) *
                    (‖(sineBasis l hl).repr u.1 k‖ ^ 2) ^ θ) := by
                  rw [Real.rpow_add hμpos,
                    Real.rpow_add' (sq_nonneg _) (by rw [h1θ_add]; exact one_ne_zero),
                    mul_comm (1 - θ) (2 * α), mul_comm θ (2 * γ)]
            _ = (dirichletEigval l k ^ (2 * α * (1 - θ)) *
                    (‖(sineBasis l hl).repr u.1 k‖ ^ 2) ^ (1 - θ)) *
                  (dirichletEigval l k ^ (2 * γ * θ) *
                    (‖(sineBasis l hl).repr u.1 k‖ ^ 2) ^ θ) := by ring
        rw [hgeom]
        exact Real.geom_mean_le_arith_mean2_weighted_div_mul hfα_nn hfγ_nn hA hC hθ₀ hθ₁
      have hrhs_sum : Summable fun k : ℕ ↦
          ((1 - θ) * (fα k / Nα ^ 2) + θ * (fγ k / Nγ ^ 2)) *
            ((Nα ^ 2) ^ (1 - θ) * (Nγ ^ 2) ^ θ) :=
        (((hfα_sum.div_const (Nα ^ 2)).mul_left (1 - θ)).add
          ((hfγ_sum.div_const (Nγ ^ 2)).mul_left θ)).mul_right _
      have htsum_le := Summable.tsum_le_tsum hpoint ((mem_fracSubmodule_iff l hl β u.1).mp uβ.2)
        hrhs_sum
      have hrhs_eval : (∑' k : ℕ,
          ((1 - θ) * (fα k / Nα ^ 2) + θ * (fγ k / Nγ ^ 2)) *
            ((Nα ^ 2) ^ (1 - θ) * (Nγ ^ 2) ^ θ)) = (Nα ^ 2) ^ (1 - θ) * (Nγ ^ 2) ^ θ := by
        rw [tsum_mul_right,
          Summable.tsum_add ((hfα_sum.div_const _).mul_left _) ((hfγ_sum.div_const _).mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const]
        have hsumα : ∑' k : ℕ, fα k = Nα ^ 2 := (norm_fracPow_sq_eq_tsum l hl α uα).symm
        have hsumγ : ∑' k : ℕ, fγ k = Nγ ^ 2 := (norm_fracPow_sq_eq_tsum l hl γ u).symm
        rw [hsumα, hsumγ, div_self hA.ne', div_self hC.ne', mul_one, mul_one, h1θ_add, one_mul]
      have hsq : ‖fracPowLinear l hl β uβ‖ ^ 2 ≤ (Nα ^ (1 - θ) * Nγ ^ θ) ^ 2 := by
        calc
          ‖fracPowLinear l hl β uβ‖ ^ 2 = ∑' k : ℕ, fβ k := norm_fracPow_sq_eq_tsum l hl β uβ
          _ ≤ (Nα ^ 2) ^ (1 - θ) * (Nγ ^ 2) ^ θ := htsum_le.trans_eq hrhs_eval
          _ = (Nα ^ (1 - θ) * Nγ ^ θ) ^ 2 := by
            dsimp only [Nα, Nγ]
            rw [mul_pow, ← Real.rpow_two ‖fracPowLinear l hl α uα‖,
              ← Real.rpow_two ‖fracPowLinear l hl γ u‖,
              ← Real.rpow_two (‖fracPowLinear l hl α uα‖ ^ (1 - θ)),
              ← Real.rpow_two (‖fracPowLinear l hl γ u‖ ^ θ),
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
              mul_comm 2 (1 - θ), mul_comm 2 θ]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))).mp hsq

end LionsInterpolation

/-! ### 5. Finite Sine Span Density and Truncation Convergence -/

section FiniteSineModes

/-- Submodule of finite linear combinations of Dirichlet sine modes `sineBasis l hl k`. -/
def finiteSineModes (l : ℝ) (hl : 0 < l) : Submodule ℂ (L2Interval l) :=
  Submodule.span ℂ (Set.range (sineBasis l hl))

theorem finiteSineModes_def (l : ℝ) (hl : 0 < l) :
    finiteSineModes l hl = Submodule.span ℂ (Set.range (sineBasis l hl)) := by
  rfl

theorem sineBasis_mem_finiteSineModes (l : ℝ) (hl : 0 < l) (k : ℕ) :
    sineBasis l hl k ∈ finiteSineModes l hl :=
  Submodule.subset_span ⟨k, rfl⟩

theorem finiteSineModes_le_fracSubmodule (l : ℝ) (hl : 0 < l) (σ : ℝ) :
    finiteSineModes l hl ≤ fracSubmodule l hl σ :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr (sineBasis_mem_fracSubmodule l hl σ))

theorem finiteSineModes_le_h1Zero (l : ℝ) (hl : 0 < l) :
    finiteSineModes l hl ≤ h1ZeroSubmodule l := by
  rw [← fracSubmodule_half_eq_h1Zero l hl]
  exact finiteSineModes_le_fracSubmodule l hl (1 / 2)

theorem finiteSineModes_le_h2Dirichlet (l : ℝ) (hl : 0 < l) :
    finiteSineModes l hl ≤ h2DirichletSubmodule l := by
  rw [← fracSubmodule_one_eq_h2Dirichlet l hl]
  exact finiteSineModes_le_fracSubmodule l hl 1

/-- $N$-mode Fourier sine truncation $P_N u = \sum_{k < N} \langle e_k, u \rangle e_k$. -/
def partialSineSum (l : ℝ) (hl : 0 < l) (N : ℕ) : L2Interval l →ₗ[ℂ] L2Interval l where
  toFun u := ∑ k ∈ Finset.range N, (sineBasis l hl).repr u k • sineBasis l hl k
  map_add' u v := by
    simp only [map_add, lp.coeFn_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem partialSineSum_def (l : ℝ) (hl : 0 < l) (N : ℕ) :
    partialSineSum l hl N =
      { toFun := fun u ↦ ∑ k ∈ Finset.range N, (sineBasis l hl).repr u k • sineBasis l hl k
        map_add' := fun u v ↦ by
          simp only [map_add, lp.coeFn_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
            Finset.smul_sum, RingHom.id_apply] } := by
  rfl

@[simp, grind =]
theorem partialSineSum_apply (l : ℝ) (hl : 0 < l) (N : ℕ) (u : L2Interval l) :
    partialSineSum l hl N u =
      ∑ k ∈ Finset.range N, (sineBasis l hl).repr u k • sineBasis l hl k := by
  rfl

theorem partialSineSum_mem_finiteSineModes {l : ℝ} (hl : 0 < l) (N : ℕ) (u : L2Interval l) :
    partialSineSum l hl N u ∈ finiteSineModes l hl := by
  rw [partialSineSum_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (sineBasis_mem_finiteSineModes l hl k)

theorem sineBasis_repr_partialSineSum (l : ℝ) (hl : 0 < l) (N : ℕ) (u : L2Interval l) (k : ℕ) :
    (sineBasis l hl).repr (partialSineSum l hl N u) k =
      if k < N then (sineBasis l hl).repr u k else 0 := by
  rw [partialSineSum_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]

theorem mem_finiteSineModes_iff {l : ℝ} (hl : 0 < l) (u : L2Interval l) :
    u ∈ finiteSineModes l hl ↔ ∃ N : ℕ, ∀ k ≥ N, (sineBasis l hl).repr u k = 0 := by
  constructor
  · intro hu
    rw [finiteSineModes_def] at hu
    refine Submodule.span_induction ?_ ⟨0, fun _ _ ↦ by simp⟩ ?_ ?_ hu
    · rintro _ ⟨m, rfl⟩
      refine ⟨m + 1, fun k hk ↦ ?_⟩
      rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    · rintro x y _ _ ⟨Nx, hx⟩ ⟨Ny, hy⟩
      refine ⟨max Nx Ny, fun k hk ↦ ?_⟩
      rw [map_add, lp.coeFn_add, Pi.add_apply, hx k (le_trans (le_max_left _ _) hk),
        hy k (le_trans (le_max_right _ _) hk), add_zero]
    · rintro c x _ ⟨Nx, hx⟩
      refine ⟨Nx, fun k hk ↦ ?_⟩
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx k hk, mul_zero]
  · rintro ⟨N, hN⟩
    have heq : u = partialSineSum l hl N u := by
      refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
      rw [sineBasis_repr_partialSineSum]
      split_ifs with hk
      · rfl
      · exact hN k (not_lt.mp hk)
    rw [heq]
    exact partialSineSum_mem_finiteSineModes hl N u

theorem tendsto_partialSineSum {l : ℝ} (hl : 0 < l) (u : L2Interval l) :
    Tendsto (fun N ↦ partialSineSum l hl N u) atTop (𝓝 u) := by
  simpa only [partialSineSum_apply] using ((sineBasis l hl).hasSum_repr u).tendsto_sum_nat

theorem dense_finiteSineModes (l : ℝ) (hl : 0 < l) :
    Dense (finiteSineModes l hl : Set (L2Interval l)) := by
  refine Metric.dense_iff.mpr fun u r hr ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_partialSineSum hl u) r hr
  exact ⟨partialSineSum l hl N u, hN N le_rfl, partialSineSum_mem_finiteSineModes hl N u⟩

theorem dense_fracSubmodule (l : ℝ) (hl : 0 < l) (σ : ℝ) :
    Dense (fracSubmodule l hl σ : Set (L2Interval l)) :=
  (dense_finiteSineModes l hl).mono (finiteSineModes_le_fracSubmodule l hl σ)

theorem dense_h1ZeroSubmodule (l : ℝ) (hl : 0 < l) :
    Dense (h1ZeroSubmodule l : Set (L2Interval l)) :=
  (dense_finiteSineModes l hl).mono (finiteSineModes_le_h1Zero l hl)

theorem dense_h2DirichletSubmodule (l : ℝ) (hl : 0 < l) :
    Dense (h2DirichletSubmodule l : Set (L2Interval l)) :=
  (dense_finiteSineModes l hl).mono (finiteSineModes_le_h2Dirichlet l hl)

theorem fracPowLinear_partialSineSum {l : ℝ} (hl : 0 < l) (σ : ℝ) (N : ℕ)
    (u : fracSubmodule l hl σ) :
    fracPowLinear l hl σ
        ⟨partialSineSum l hl N u.1,
          finiteSineModes_le_fracSubmodule l hl σ
            (partialSineSum_mem_finiteSineModes hl N u.1)⟩ =
      partialSineSum l hl N (fracPowLinear l hl σ u) := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  have hL := sineBasis_repr_fracPow l hl σ
    ⟨partialSineSum l hl N u.1,
      finiteSineModes_le_fracSubmodule l hl σ (partialSineSum_mem_finiteSineModes hl N u.1)⟩ k
  have hR := sineBasis_repr_partialSineSum l hl N (fracPowLinear l hl σ u) k
  refine hL.trans (hR.trans ?_).symm
  dsimp only
  rw [sineBasis_repr_partialSineSum, sineBasis_repr_fracPow]
  split_ifs <;> simp

theorem tendsto_fracPow_partialSineSum_sub {l : ℝ} (hl : 0 < l) (σ : ℝ)
    (u : fracSubmodule l hl σ) :
    Tendsto
      (fun N ↦ fracPowLinear l hl σ
        (u - ⟨partialSineSum l hl N u.1,
          finiteSineModes_le_fracSubmodule l hl σ
            (partialSineSum_mem_finiteSineModes hl N u.1)⟩))
      atTop (𝓝 0) := by
  have hsub : Tendsto
      (fun N ↦ fracPowLinear l hl σ u - partialSineSum l hl N (fracPowLinear l hl σ u))
      atTop (𝓝 (fracPowLinear l hl σ u - fracPowLinear l hl σ u)) :=
    tendsto_const_nhds.sub (tendsto_partialSineSum hl (fracPowLinear l hl σ u))
  rw [sub_self] at hsub
  refine hsub.congr fun N ↦ ?_
  rw [map_sub, fracPowLinear_partialSineSum hl σ N u]

theorem tendsto_weakDeriv_partialSineSum_sub {l : ℝ} (hl : 0 < l) (u : h1ZeroSubmodule l) :
    Tendsto
      (fun N ↦ ‖weakDeriv l hl
        (u - ⟨partialSineSum l hl N u.1,
          finiteSineModes_le_h1Zero l hl (partialSineSum_mem_finiteSineModes hl N u.1)⟩)‖)
      atTop (𝓝 0) := by
  have hu : (u : L2Interval l) ∈ fracSubmodule l hl (1 / 2) :=
    (fracSubmodule_half_eq_h1Zero l hl).ge u.2
  have h := (tendsto_fracPow_partialSineSum_sub hl (1 / 2) ⟨u.1, hu⟩).norm
  rw [norm_zero] at h
  refine h.congr fun N ↦ ?_
  exact norm_fracPow_half_eq_norm_weakDeriv hl
    (fracSubmodule_mono hl le_rfl (Submodule.sub_mem _ hu
      (finiteSineModes_le_fracSubmodule l hl (1 / 2)
        (partialSineSum_mem_finiteSineModes hl N u.1))))
    (u - ⟨partialSineSum l hl N u.1,
      finiteSineModes_le_h1Zero l hl (partialSineSum_mem_finiteSineModes hl N u.1)⟩).2

theorem tendsto_weakDeriv_partialSineSum {l : ℝ} (hl : 0 < l) (u : h1ZeroSubmodule l) :
    Tendsto
      (fun N ↦ weakDeriv l hl
        ⟨partialSineSum l hl N u.1,
          finiteSineModes_le_h1Zero l hl (partialSineSum_mem_finiteSineModes hl N u.1)⟩)
      atTop (𝓝 (weakDeriv l hl u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_weakDeriv_partialSineSum_sub hl u).congr fun N ↦ ?_
  rw [← map_sub, ← neg_sub u _, map_neg, norm_neg]

theorem tendsto_dirichletLaplacian_partialSineSum {l : ℝ} (hl : 0 < l)
    (u : h2DirichletSubmodule l) :
    Tendsto
      (fun N ↦ dirichletLaplacian l hl
        ⟨partialSineSum l hl N u.1,
          finiteSineModes_le_h2Dirichlet l hl (partialSineSum_mem_finiteSineModes hl N u.1)⟩)
      atTop (𝓝 (dirichletLaplacian l hl u)) := by
  have hu : (u : L2Interval l) ∈ fracSubmodule l hl 1 :=
    (fracSubmodule_one_eq_h2Dirichlet l hl).ge u.2
  refine (tendsto_partialSineSum hl (dirichletLaplacian l hl u)).congr fun N ↦ ?_
  rw [← fracPow_one_eq_dirichletLaplacian hl
    (finiteSineModes_le_fracSubmodule l hl 1 (partialSineSum_mem_finiteSineModes hl N u.1))
    (finiteSineModes_le_h2Dirichlet l hl (partialSineSum_mem_finiteSineModes hl N u.1)),
    fracPowLinear_partialSineSum hl 1 N ⟨u.1, hu⟩,
    fracPow_one_eq_dirichletLaplacian hl hu u.2]
  rfl

end FiniteSineModes

end Papers.arxiv_2309_04906
