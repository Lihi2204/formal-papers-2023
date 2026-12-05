module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_06612.ResolventSpectrum
public import Papers.arxiv_2305_06612.SpectralFactorization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Linear Hydrodynamic Manifolds, Explicit Eigenfunctions, and Shear Multiplicity

This module formalizes the explicit velocity-space eigenfunction representation of the linearized
Shakhov Fourier-mode operator $\hat{\mathcal{L}}_{\mathbf{k}}$, the linear equivalence between the
eigenspace and the finite-dimensional kernel of $\mathbf{D}_r G_S(-\tau\lambda - 1) - \mathrm{Id}$,
the exact geometric multiplicity $\ge 2$ (and $= 2$ generically) of shear eigenvalues, the linear
hydrodynamic manifold and exact closed hydrodynamic moment evolution
$\hat{\mathbf{h}}_t = \mathbf{A} \Lambda \mathbf{A}^{-1} \hat{\mathbf{h}}$, its non-vacuous
instantiation at $\mathbf{k} = 0$ (including exponential attraction and uniqueness) and at
$\mathbf{k} \neq 0$, and counterexamples to the printed Section 5 source discrepancies under
standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2305_06612.shakhovEigenfun`,
  `Papers.arxiv_2305_06612.shakhovEigenfun_apply_ae`,
  `Papers.arxiv_2305_06612.shakhovCoeff_shakhovEigenfun`,
  `Papers.arxiv_2305_06612.shakhovEigenspace`,
  `Papers.arxiv_2305_06612.shakhovModeOp_shakhovEigenfun_iff`,
  `Papers.arxiv_2305_06612.eq_shakhovEigenfun_of_mem_shakhovEigenspace`,
  `Papers.arxiv_2305_06612.shakhovEigenspaceEquiv`:
  explicit streaming-resolvent eigenfunction construction, moment identity, dual moment equation,
  and linear equivalence between the $8 \times 8$ matrix kernel and the operator eigenspace.
- `Papers.arxiv_2305_06612.two_le_finrank_shakhovEigenspace_of_sigmaShear_eq_zero`,
  `Papers.arxiv_2305_06612.two_le_finrank_shakhovEigenspace_of_sigmaShearLamPos_eq_zero`,
  `Papers.arxiv_2305_06612.two_le_finrank_shakhovEigenspace_of_sigmaShearLamNeg_eq_zero`,
  `Papers.arxiv_2305_06612.finrank_shakhovEigenspace_eq_two_of_sigmaShear_eq_zero`:
  exact geometric multiplicity $\ge 2$ (and $= 2$ away from diffusive-acoustic intersections and
  $r = 5/4$) of shear eigenvalues, refuting the source claim of geometric multiplicity one.
- `Papers.arxiv_2305_06612.hydroManifold`, `Papers.arxiv_2305_06612.hydroState`,
  `Papers.arxiv_2305_06612.hydroMoments`, `Papers.arxiv_2305_06612.hydroMomentMatrix`,
  `Papers.arxiv_2305_06612.hasDerivAt_hydroState`,
  `Papers.arxiv_2305_06612.hydroMoments_hydroState`,
  `Papers.arxiv_2305_06612.hasDerivAt_hydroMoments_hydroState`,
  `Papers.arxiv_2305_06612.hasDerivAt_hydroMoments_closed`,
  `Papers.arxiv_2305_06612.hydroMoments_hydroState_eq_closed`:
  finite-dimensional invariant linear hydrodynamic manifold, exact modal evolution, and exact
  closed hydrodynamic moment system.
- `Papers.arxiv_2305_06612.hydroEigenvalZero`, `Papers.arxiv_2305_06612.hydroEigenfunZero`,
  `Papers.arxiv_2305_06612.hydroMomentMatrix_zero_eq_one`,
  `Papers.arxiv_2305_06612.hydroManifoldZero_momentEquiv`,
  `Papers.arxiv_2305_06612.fullStateZero_exponential_attraction`,
  `Papers.arxiv_2305_06612.hydroManifoldZero_unique_slow_invariant`,
  `Papers.arxiv_2305_06612.exists_twoDim_shearSubmanifold`:
  non-vacuous instantiations at $\mathbf{k} = 0$ (all four slow-manifold properties) and
  $\mathbf{k} \neq 0$ (two-dimensional invariant shear submanifold).
- `Papers.arxiv_2305_06612.eigfun_alpha_vs_Dr_alpha_counterexample`,
  `Papers.arxiv_2305_06612.hydro_matrix_A_non_square_erratum`,
  `Papers.arxiv_2305_06612.greenS_gaussian_exponent_typo_counterexample`:
  explicit witnesses for the printed Section 5 errata.

## Source correspondence

Formalizes Section 5 and the shear geometric-multiplicity
analysis from Subsection 4.3 and Section 5 of Florian Kogelbauer and Ilya Karlin, *Spectral
Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model*, `arXiv:2305.06612v1`.

## Formalization Notes

- Subsection 4.3 and Section 5 of `arXiv:2305.06612v1` assert that shear eigenvalues have
  algebraic multiplicity two and geometric multiplicity one (forming a shear Jordan block);
  `two_le_finrank_shakhovEigenspace_of_sigmaShear_eq_zero` proves that every shear eigenvalue for
  $\mathbf{k} \neq 0$ has geometric multiplicity at least two (and exactly two generically by
  `finrank_shakhovEigenspace_eq_two_of_sigmaShear_eq_zero`).
- Equations `\label{eigf2ts}`–`\label{alpha}` conflate the eigenfunction coefficient vector
  $\boldsymbol{\gamma} \in \ker(\mathbf{D}_r G_S - \mathrm{Id})$ with the moment vector
  $\boldsymbol{\alpha} = \langle \hat{f}^{\mathrm{eig}}, \mathbf{e}\rangle_{\mathbf{v}} =
  G_S \boldsymbol{\gamma}$, which satisfy $\boldsymbol{\gamma} = \mathbf{D}_r \boldsymbol{\alpha}$
  and disagree for $r \neq 1$; witnessed by `eigfun_alpha_vs_Dr_alpha_counterexample`.
- Omitting the second transverse shear eigenvector per shear eigenvalue makes the moment matrix
  $\mathbf{A}$ rectangular ($8 \times 6$) rather than invertible ($8 \times 8$); witnessed by
  `hydro_matrix_A_non_square_erratum`.
- The integral formula for $G_S(z)$ in Section 5 prints $e^{-|\mathbf{v}|/2}$ in place of the
  normalized Maxwellian $(2\pi)^{-3/2} e^{-|\mathbf{v}|^2/2}$; witnessed by
  `greenS_gaussian_exponent_typo_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Complex Filter InnerProductSpace MeasureTheory Real Set WithLp
open scoped InnerProductSpace LinearPMap Matrix Topology

private lemma neg_tau_mul_sub_one_re_ne_zero {τ : ℝ} (hτ : τ ≠ 0) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) : (-(τ : ℂ) * lam - 1).re ≠ 0 := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.one_re]
  intro h; apply hre; field_simp [hτ]; linarith

private lemma diagDr_mulVec_apply (r : ℝ) (α : Fin 8 → ℂ) (j : Fin 8) :
    (diagDr r *ᵥ α) j = diagDr r j j * α j := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single j (fun l _ hlj ↦ by rw [diagDr_apply_of_ne r hlj.symm, zero_mul])
      (by simp)]

/-! ### 1. Explicit Eigenfunctions and Kernel Equivalence -/

/-- Explicit velocity-space eigenfunction candidate
$\hat{f}_{\boldsymbol{\gamma}} = -\sum_{j=0}^7 \gamma_j
((-\tau\lambda - 1) - \mathrm{i}\tau \mathcal{S}_{\mathbf{k}})^{-1} e_j$. -/
def shakhovEigenfun (k : WaveVec) (τ : ℝ) (lam : ℂ) (γ : Fin 8 → ℂ) : VelHilbert :=
  ∑ j : Fin 8,
    γ j • (-(((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(τ : ℂ) * lam - 1))
      (shakhovBasis j))

/-- Defining formula for `shakhovEigenfun`. -/
theorem shakhovEigenfun_def (k : WaveVec) (τ : ℝ) (lam : ℂ) (γ : Fin 8 → ℂ) :
    shakhovEigenfun k τ lam γ =
      ∑ j : Fin 8,
        γ j • (-(((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(τ : ℂ) * lam - 1))
          (shakhovBasis j)) := by
  unfold shakhovEigenfun; rfl

/-- Linearity of `shakhovEigenfun` as the streaming resolvent applied to
$\sum_j \gamma_j e_j$. -/
theorem shakhovEigenfun_eq_neg_resolvent (k : WaveVec) (τ : ℝ) (lam : ℂ) (γ : Fin 8 → ℂ) :
    shakhovEigenfun k τ lam γ =
      -(((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(τ : ℂ) * lam - 1))
        (∑ j : Fin 8, γ j • shakhovBasis j) := by
  set R : VelHilbert →L[ℂ] VelHilbert :=
    -(((Complex.I * (τ : ℂ)) • streamOp k).resolvent (-(τ : ℂ) * lam - 1))
  rw [shakhovEigenfun_def, ← neg_apply]
  change ∑ j : Fin 8, γ j • R (shakhovBasis j) = R (∑ j : Fin 8, γ j • shakhovBasis j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (map_smul R (γ j) (shakhovBasis j)).symm

/-- `shakhovEigenfun k τ lam` as a `ℂ`-linear map `(Fin 8 → ℂ) →ₗ[ℂ] VelHilbert`. -/
def shakhovEigenfunLinearMap (k : WaveVec) (τ : ℝ) (lam : ℂ) :
    (Fin 8 → ℂ) →ₗ[ℂ] VelHilbert where
  toFun := shakhovEigenfun k τ lam
  map_add' γ₁ γ₂ := by
    simp only [shakhovEigenfun_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c γ := by
    simp only [shakhovEigenfun_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul]

/-- Evaluation of `shakhovEigenfunLinearMap`. -/
@[simp]
theorem shakhovEigenfunLinearMap_apply (k : WaveVec) (τ : ℝ) (lam : ℂ) (γ : Fin 8 → ℂ) :
    shakhovEigenfunLinearMap k τ lam γ = shakhovEigenfun k τ lam γ := by
  unfold shakhovEigenfunLinearMap; rfl

private lemma coeFn_finset_sum_velHilbert {ι : Type*} (s : Finset ι) (g : ι → VelHilbert) :
    ⇑(∑ i ∈ s, g i) =ᵐ[velMeasure] fun v ↦ ∑ i ∈ s, (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 velMeasure] with v hv
    simpa only [Pi.zero_apply, Finset.sum_empty] using hv
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with v hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

/-- Almost-everywhere velocity-space representation of `shakhovEigenfun`:
$\hat{f}_{\boldsymbol{\gamma}}(\mathbf{v}) =
\frac{\sum_{j=0}^7 \gamma_j e_j(\mathbf{v})}{\tau \mathrm{i}\mathbf{k}\cdot\mathbf{v} + 1 +
\tau\lambda}$ a.e. in $\mathbf{v}$. -/
theorem shakhovEigenfun_apply_ae {τ : ℝ} (hτ : τ ≠ 0) (k : WaveVec) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) (γ : Fin 8 → ℂ) :
    ⇑(shakhovEigenfun k τ lam γ) =ᵐ[velMeasure]
      fun v ↦
        (∑ j : Fin 8, γ j * (shakhovBasisFun j v : ℂ)) /
          ((τ : ℂ) * Complex.I * streamSymbol k v + 1 + (τ : ℂ) * lam) := by
  have hz : (-(τ : ℂ) * lam - 1).re ≠ 0 := neg_tau_mul_sub_one_re_ne_zero hτ hre
  rw [shakhovEigenfun_eq_neg_resolvent]
  have hsum_ae :
      ⇑(∑ j : Fin 8, γ j • shakhovBasis j) =ᵐ[velMeasure]
        fun v ↦ ∑ j : Fin 8, γ j * (shakhovBasisFun j v : ℂ) := by
    have h1 := coeFn_finset_sum_velHilbert Finset.univ (fun j : Fin 8 ↦ γ j • shakhovBasis j)
    have h2 : ∀ᵐ v ∂velMeasure, ∀ j : Fin 8,
        (γ j • shakhovBasis j) v = γ j * (shakhovBasisFun j v : ℂ) :=
      ae_all_iff.mpr fun j ↦ by
        filter_upwards [Lp.coeFn_smul (γ j) (shakhovBasis j), coeFn_shakhovBasis j] with v hs hb
        rw [hs, Pi.smul_apply, smul_eq_mul, hb]
    filter_upwards [h1, h2] with v hv hall
    rw [hv]; exact Finset.sum_congr rfl fun j _ ↦ hall j
  filter_upwards [neg_resolvent_I_mul_tau_smul_streamOp_apply_ae hτ k hz
      (∑ j : Fin 8, γ j • shakhovBasis j), hsum_ae] with v hres hs
  rw [hres, hs]; congr 1; ring

/-- Exact moment identity for `shakhovEigenfun`:
$\langle \mathbf{e}, \hat{f}_{\boldsymbol{\gamma}} \rangle_{\mathbf{v}} =
G_S(-\tau\lambda - 1) \boldsymbol{\gamma}$. -/
theorem shakhovCoeff_shakhovEigenfun {τ : ℝ} (hτ : τ ≠ 0) (k : WaveVec) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) (γ : Fin 8 → ℂ) :
    shakhovCoeff (shakhovEigenfun k τ lam γ) =
      greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) *ᵥ γ := by
  have hz : (-(τ : ℂ) * lam - 1).re ≠ 0 := neg_tau_mul_sub_one_re_ne_zero hτ hre
  have hGS := greenS_eq_greenIntegralMatrix hτ k hz
  ext m
  rw [shakhovCoeff_def, shakhovEigenfun_def, inner_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, ← greenS_apply, hGS]
  have hsym : greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) j m =
      greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) m j := by
    conv_lhs =>
      rw [← greenIntegralMatrix_transpose k τ (-(τ : ℂ) * lam - 1), Matrix.transpose_apply]
  rw [hsym, mul_comm]

/-- Domain membership of `shakhovEigenfun k τ lam γ` in `shakhovModeOp τ r k`. -/
theorem shakhovEigenfun_mem_domain {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) (γ : Fin 8 → ℂ) :
    shakhovEigenfun k τ lam γ ∈ (shakhovModeOp τ r k).domain := by
  have hz : (-(τ : ℂ) * lam - 1).re ≠ 0 := neg_tau_mul_sub_one_re_ne_zero hτ hre
  have hA := LinearPMap.isResolventAt_resolvent (mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz)
  rw [shakhovModeOp_domain, shakhovEigenfun_eq_neg_resolvent]
  exact Submodule.neg_mem _ (hA.mem_domain (∑ j : Fin 8, γ j • shakhovBasis j))

/-- The eigenspace of `shakhovModeOp τ r k` for eigenvalue `lam`, realized as a `ℂ`-submodule of
`VelHilbert`. -/
def shakhovEigenspace (τ r : ℝ) (k : WaveVec) (lam : ℂ) : Submodule ℂ VelHilbert :=
  (LinearMap.ker ((shakhovModeOp τ r k).shiftLinearMap lam)).map
    (shakhovModeOp τ r k).domain.subtype

/-- Defining formula for `shakhovEigenspace`. -/
theorem shakhovEigenspace_def (τ r : ℝ) (k : WaveVec) (lam : ℂ) :
    shakhovEigenspace τ r k lam =
      (LinearMap.ker ((shakhovModeOp τ r k).shiftLinearMap lam)).map
        (shakhovModeOp τ r k).domain.subtype := by
  unfold shakhovEigenspace; rfl

/-- Membership characterization of `shakhovEigenspace`. -/
theorem mem_shakhovEigenspace_iff (τ r : ℝ) (k : WaveVec) (lam : ℂ) (f : VelHilbert) :
    f ∈ shakhovEigenspace τ r k lam ↔
      ∃ hf : f ∈ (shakhovModeOp τ r k).domain, shakhovModeOp τ r k ⟨f, hf⟩ = lam • f := by
  rw [shakhovEigenspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨⟨g, hg⟩, hker, rfl⟩
    rw [LinearMap.mem_ker, LinearPMap.shiftLinearMap_apply, sub_eq_zero] at hker
    exact ⟨hg, hker.symm⟩
  · rintro ⟨hf, heig⟩
    exact ⟨⟨f, hf⟩, by rw [LinearMap.mem_ker, LinearPMap.shiftLinearMap_apply, heig, sub_self], rfl⟩

/-- Exact eigenfunction equivalence for `shakhovEigenfun`: off $\mathrm{Re}\,\lambda = -1/\tau$,
$\hat{f}_{\boldsymbol{\gamma}}$ is an eigenfunction of $\hat{\mathcal{L}}_{\mathbf{k}}$ with
eigenvalue $\lambda$ if and only if
$(\mathbf{D}_r G_S(-\tau\lambda - 1) - \mathrm{Id}) \boldsymbol{\gamma} = 0$. -/
theorem shakhovModeOp_shakhovEigenfun_iff {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) (γ : Fin 8 → ℂ) :
    shakhovModeOp τ r k ⟨shakhovEigenfun k τ lam γ, shakhovEigenfun_mem_domain hτ r k hre γ⟩ =
        lam • shakhovEigenfun k τ lam γ ↔
      (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1) *ᵥ γ = 0 := by
  set z : ℂ := -(τ : ℂ) * lam - 1
  have hz : z.re ≠ 0 := neg_tau_mul_sub_one_re_ne_zero hτ hre
  set A := (Complex.I * (τ : ℂ)) • streamOp k
  have hRA := LinearPMap.isResolventAt_resolvent (mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz)
  set y : VelHilbert := ∑ j : Fin 8, γ j • shakhovBasis j
  set f : VelHilbert := shakhovEigenfun k τ lam γ
  have hf_eq : f = -(A.resolvent z y) := shakhovEigenfun_eq_neg_resolvent k τ lam γ
  have hf_dom : f ∈ (shakhovModeOp τ r k).domain := shakhovEigenfun_mem_domain hτ r k hre γ
  have hf_stream : f ∈ (streamOp k).domain := le_of_eq (shakhovModeOp_domain τ r k) hf_dom
  have haux_shift :
      (auxStreamCollOp τ r k).shiftLinearMap z
          ⟨f, le_of_eq (auxStreamCollOp_domain τ r k).symm hf_stream⟩ =
        ∑ j : Fin 8,
          (((diagDr r * greenIntegralMatrix k τ z - 1) *ᵥ γ) j) • shakhovBasis j := by
    rw [LinearPMap.shiftLinearMap_apply, auxStreamCollOp_apply]
    have hA_eq : z • f - A ⟨f, hf_stream⟩ = -y := by
      have hsub : (⟨f, hf_stream⟩ : A.domain) = -⟨A.resolvent z y, hRA.mem_domain y⟩ :=
        Subtype.ext hf_eq
      rw [hsub, A.map_neg, hf_eq, smul_neg, sub_neg_eq_add,
        show -(z • A.resolvent z y) + A ⟨A.resolvent z y, hRA.mem_domain y⟩ =
          -(z • A.resolvent z y - A ⟨A.resolvent z y, hRA.mem_domain y⟩) from by abel,
        hRA.smul_sub_apply]
    have hBf : shakhovB r f =
        ∑ j : Fin 8, (((diagDr r * greenIntegralMatrix k τ z) *ᵥ γ) j) • shakhovBasis j := by
      rw [shakhovB_apply_eq_sum_diagDr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [shakhovCoeff_shakhovEigenfun hτ k hre γ, ← Matrix.mulVec_mulVec, diagDr_mulVec_apply]
    have haux_rew :
        z • f - ((Complex.I * (τ : ℂ)) • streamOp k ⟨f, hf_stream⟩ - shakhovB r f) =
          shakhovB r f + (z • f - A ⟨f, hf_stream⟩) := by
      change z • f - (A ⟨f, hf_stream⟩ - shakhovB r f) = _; abel
    rw [haux_rew, hA_eq, hBf, ← sub_eq_add_neg]
    simp only [y, ← Finset.sum_sub_distrib, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      sub_smul]
  have hscale := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨f, hf_stream⟩
  have hτ_ne : -(τ : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hτ)
  have hsub_dom :
      (⟨f, le_of_eq (shakhovModeOp_domain τ r k).symm hf_stream⟩ : (shakhovModeOp τ r k).domain) =
        ⟨f, hf_dom⟩ := Subtype.ext rfl
  rw [hsub_dom, haux_shift] at hscale
  constructor
  · intro heig
    have hshift0 : (shakhovModeOp τ r k).shiftLinearMap lam ⟨f, hf_dom⟩ = 0 := by
      rw [LinearPMap.shiftLinearMap_apply, heig, sub_self]
    rw [hshift0, smul_zero] at hscale
    ext j
    exact (Fintype.linearIndependent_iff.mp linearIndependent_shakhovBasis) _ hscale j
  · intro hker
    have hzero : (-(τ : ℂ)) • (shakhovModeOp τ r k).shiftLinearMap lam ⟨f, hf_dom⟩ = 0 := by
      rw [← hscale]
      refine Finset.sum_eq_zero fun j _ ↦ by rw [hker, Pi.zero_apply, zero_smul]
    have hshift0 := (smul_eq_zero.mp hzero).resolve_left hτ_ne
    rw [LinearPMap.shiftLinearMap_apply, sub_eq_zero] at hshift0
    exact hshift0.symm

/-- Every eigenfunction of `shakhovModeOp τ r k` off $\mathrm{Re}\,\lambda = -1/\tau$ is
reconstructed from its weighted moments
$\boldsymbol{\gamma} = \mathbf{D}_r \langle \mathbf{e}, f \rangle_{\mathbf{v}}$ via
`shakhovEigenfun`. -/
theorem eq_shakhovEigenfun_of_mem_shakhovEigenspace {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec)
    {lam : ℂ} (hre : lam.re ≠ -(1 / τ)) {f : VelHilbert}
    (hf : f ∈ shakhovEigenspace τ r k lam) :
    f = shakhovEigenfun k τ lam (diagDr r *ᵥ shakhovCoeff f) := by
  obtain ⟨hf_dom, heig⟩ := (mem_shakhovEigenspace_iff τ r k lam f).mp hf
  set z : ℂ := -(τ : ℂ) * lam - 1
  have hz : z.re ≠ 0 := neg_tau_mul_sub_one_re_ne_zero hτ hre
  set A := (Complex.I * (τ : ℂ)) • streamOp k
  have hRA := LinearPMap.isResolventAt_resolvent (mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz)
  have hf_stream : f ∈ (streamOp k).domain := le_of_eq (shakhovModeOp_domain τ r k) hf_dom
  have hscale := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨f, hf_stream⟩
  have hshift0 : (shakhovModeOp τ r k).shiftLinearMap lam
      ⟨f, le_of_eq (shakhovModeOp_domain τ r k).symm hf_stream⟩ = 0 := by
    rw [LinearPMap.shiftLinearMap_apply]
    have hsub : (⟨f, le_of_eq (shakhovModeOp_domain τ r k).symm hf_stream⟩ :
        (shakhovModeOp τ r k).domain) = ⟨f, hf_dom⟩ := Subtype.ext rfl
    rw [hsub, heig, sub_self]
  rw [hshift0, smul_zero, LinearPMap.shiftLinearMap_apply, auxStreamCollOp_apply] at hscale
  have hA_eq : z • f - A ⟨f, hf_stream⟩ = -shakhovB r f := by
    have h1 : z • f - (A ⟨f, hf_stream⟩ - shakhovB r f) = 0 := hscale
    calc z • f - A ⟨f, hf_stream⟩
        = (z • f - (A ⟨f, hf_stream⟩ - shakhovB r f)) - shakhovB r f := by abel
      _ = -shakhovB r f := by rw [h1, zero_sub]
  have hBf_eq : shakhovB r f = ∑ j : Fin 8, ((diagDr r *ᵥ shakhovCoeff f) j) • shakhovBasis j := by
    rw [shakhovB_apply_eq_sum_diagDr]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [diagDr_mulVec_apply]
  calc f = A.resolvent z (z • f - A ⟨f, hf_stream⟩) := (hRA.apply_smul_sub ⟨f, hf_stream⟩).symm
    _ = A.resolvent z (-shakhovB r f) := by rw [hA_eq]
    _ = -(A.resolvent z) (shakhovB r f) := map_neg (A.resolvent z) (shakhovB r f)
    _ = -(A.resolvent z) (∑ j : Fin 8, ((diagDr r *ᵥ shakhovCoeff f) j) • shakhovBasis j) := by
          rw [hBf_eq]
    _ = shakhovEigenfun k τ lam (diagDr r *ᵥ shakhovCoeff f) :=
          (shakhovEigenfun_eq_neg_resolvent k τ lam _).symm

/-- Dual moment equations for `f ∈ shakhovEigenspace τ r k lam`:
$\boldsymbol{\gamma} = \mathbf{D}_r \boldsymbol{\alpha} \in \ker(\mathbf{D}_r G_S - \mathrm{Id})$
and $\boldsymbol{\alpha} = \langle \mathbf{e}, f\rangle \in
\ker(G_S \mathbf{D}_r - \mathrm{Id})$. -/
theorem mem_ker_dual_of_mem_shakhovEigenspace {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec)
    {lam : ℂ} (hre : lam.re ≠ -(1 / τ)) {f : VelHilbert}
    (hf : f ∈ shakhovEigenspace τ r k lam) :
    (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1) *ᵥ
        (diagDr r *ᵥ shakhovCoeff f) = 0 ∧
      (greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) * diagDr r - 1) *ᵥ shakhovCoeff f = 0 := by
  have hrec := eq_shakhovEigenfun_of_mem_shakhovEigenspace hτ r k hre hf
  obtain ⟨hf_dom, heig⟩ := (mem_shakhovEigenspace_iff τ r k lam f).mp hf
  have hker_γ :
      (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1) *ᵥ
          (diagDr r *ᵥ shakhovCoeff f) = 0 := by
    refine (shakhovModeOp_shakhovEigenfun_iff hτ r k hre _).mp ?_
    have hsub :
        (⟨shakhovEigenfun k τ lam (diagDr r *ᵥ shakhovCoeff f),
          shakhovEigenfun_mem_domain hτ r k hre _⟩ : (shakhovModeOp τ r k).domain) =
          ⟨f, hf_dom⟩ := Subtype.ext hrec.symm
    rw [hsub, heig]
    exact congrArg (lam • ·) hrec
  refine ⟨hker_γ, ?_⟩
  have hα : shakhovCoeff f =
      (greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) * diagDr r) *ᵥ shakhovCoeff f := by
    calc shakhovCoeff f
        = shakhovCoeff (shakhovEigenfun k τ lam (diagDr r *ᵥ shakhovCoeff f)) := by rw [← hrec]
      _ = greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) *ᵥ (diagDr r *ᵥ shakhovCoeff f) :=
            shakhovCoeff_shakhovEigenfun hτ k hre _
      _ = (greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) * diagDr r) *ᵥ shakhovCoeff f := by
            rw [Matrix.mulVec_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hα, sub_self]

/-- Exact linear equivalence between the finite-dimensional kernel
$\ker(\mathbf{D}_r G_S(-\tau\lambda - 1) - \mathrm{Id})$ and the operator eigenspace
`shakhovEigenspace τ r k lam` off $\mathrm{Re}\,\lambda = -1/\tau$. -/
def shakhovEigenspaceEquiv {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) :
    LinearMap.ker (Matrix.mulVecLin
        (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1)) ≃ₗ[ℂ]
      shakhovEigenspace τ r k lam where
  toFun γ :=
    ⟨shakhovEigenfun k τ lam γ.1,
      (mem_shakhovEigenspace_iff τ r k lam _).mpr
        ⟨shakhovEigenfun_mem_domain hτ r k hre γ.1,
          (shakhovModeOp_shakhovEigenfun_iff hτ r k hre γ.1).mpr γ.2⟩⟩
  map_add' γ₁ γ₂ := Subtype.ext <| by
    change shakhovEigenfunLinearMap k τ lam (γ₁.1 + γ₂.1) = _
    rw [map_add]; rfl
  map_smul' c γ := Subtype.ext <| by
    change shakhovEigenfunLinearMap k τ lam (c • γ.1) = _
    rw [map_smul]; rfl
  invFun f :=
    ⟨diagDr r *ᵥ shakhovCoeff f.1,
      (mem_ker_dual_of_mem_shakhovEigenspace hτ r k hre f.2).1⟩
  left_inv γ := Subtype.ext <| by
    dsimp only
    rw [shakhovCoeff_shakhovEigenfun hτ k hre γ.1, Matrix.mulVec_mulVec]
    have hγ : (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1) *ᵥ γ.1 = 0 := γ.2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hγ
    exact hγ
  right_inv f := Subtype.ext <|
    (eq_shakhovEigenfun_of_mem_shakhovEigenspace hτ r k hre f.2).symm

/-- Forward action of `shakhovEigenspaceEquiv`. -/
@[simp]
theorem shakhovEigenspaceEquiv_apply {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ))
    (γ : LinearMap.ker (Matrix.mulVecLin
      (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1))) :
    (shakhovEigenspaceEquiv hτ r k hre γ : VelHilbert) = shakhovEigenfun k τ lam γ.1 := by
  unfold shakhovEigenspaceEquiv; rfl

/-- Inverse action of `shakhovEigenspaceEquiv`. -/
@[simp]
theorem shakhovEigenspaceEquiv_symm_apply {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) (f : shakhovEigenspace τ r k lam) :
    ((shakhovEigenspaceEquiv hτ r k hre).symm f : Fin 8 → ℂ) = diagDr r *ᵥ shakhovCoeff f.1 := by
  unfold shakhovEigenspaceEquiv; rfl

/-! ### 2. Exact Geometric Multiplicity of Shear Eigenvalues -/

private lemma diagDr_mul_greenIntegralMatrix_sub_one_eq_conj_matrixN {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ} (hre : lam.re ≠ -(1 / τ)) :
    diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1 =
      (Complex.I * ((τ * waveNumber k : ℝ) : ℂ))⁻¹ •
        (basisRotMatrix (waveRot k) *
          (diagDrC (r : ℂ) * matrixN (spectralZeta k τ lam) -
            (Complex.I * ((τ * waveNumber k : ℝ) : ℂ)) • 1) *
          (basisRotMatrix (waveRot k)).transpose) := by
  have hz : (-(τ : ℂ) * lam - 1).re ≠ 0 := neg_tau_mul_sub_one_re_ne_zero hτ hre
  have hκ : τ * waveNumber k ≠ 0 := mul_ne_zero hτ ((waveNumber_pos_iff k).mpr hk).ne'
  set c : ℂ := Complex.I * ((τ * waveNumber k : ℝ) : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ)
  set Q := basisRotMatrix (waveRot k)
  have hcomm : diagDr r * Q = Q * diagDr r := diagDr_mul_basisRotMatrix r (waveRot k)
  calc diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1
      = diagDr r * (Q * alignedGreenMatrix (τ * waveNumber k) (-(τ : ℂ) * lam - 1) * Qᵀ) -
          Q * 1 * Qᵀ := by
          rw [greenIntegralMatrix_eq_conj_alignedGreenMatrix k τ hz, Matrix.mul_one,
            basisRotMatrix_mul_transpose]
    _ = Q * (diagDr r * alignedGreenMatrix (τ * waveNumber k) (-(τ : ℂ) * lam - 1) - 1) * Qᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (diagDr r),
            ← Matrix.mul_assoc (diagDr r) Q, hcomm]
          simp only [Matrix.mul_assoc]
    _ = Q * (c⁻¹ • (diagDrC (r : ℂ) * matrixN (spectralZeta k τ lam) - c • 1)) * Qᵀ := by
          rw [alignedGreenMatrix_eq_smul_matrixN hκ hz, spectralZeta_eq_div_I_mul,
            smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul, Matrix.mul_smul, diagDrC_ofReal]
    _ = c⁻¹ • (Q * (diagDrC (r : ℂ) * matrixN (spectralZeta k τ lam) - c • 1) * Qᵀ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

private def splitBlockEquiv : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) × (Fin 4 → ℂ) where
  toFun v := (![v 1, v 5], ![v 2, v 6], ![v 0, v 3, v 4, v 7])
  map_add' _ _ := by ext i <;> fin_cases i <;> simp
  map_smul' _ _ := by ext i <;> fin_cases i <;> simp
  invFun p := ![p.2.2 0, p.1 0, p.2.1 0, p.2.2 1, p.2.2 2, p.1 1, p.2.1 1, p.2.2 3]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨s1, s2, d⟩; ext i <;> fin_cases i <;> rfl

private lemma matrixNOf_mulVec_block_entries (κ r Zval ζ : ℂ) (v : Fin 8 → ℂ) :
    let A := diagDrC r * matrixNOf Zval ζ - (Complex.I * κ) • 1
    let S := shearBlockOf κ r Zval ζ
    let D := diffAcBlockOf κ r Zval ζ
    (A *ᵥ v) 1 = (S *ᵥ ![v 1, v 5]) 0 ∧ (A *ᵥ v) 5 = (S *ᵥ ![v 1, v 5]) 1 ∧
      (A *ᵥ v) 2 = (S *ᵥ ![v 2, v 6]) 0 ∧ (A *ᵥ v) 6 = (S *ᵥ ![v 2, v 6]) 1 ∧
      (A *ᵥ v) 0 = (D *ᵥ ![v 0, v 3, v 4, v 7]) 0 ∧ (A *ᵥ v) 3 = (D *ᵥ ![v 0, v 3, v 4, v 7]) 1 ∧
      (A *ᵥ v) 4 = (D *ᵥ ![v 0, v 3, v 4, v 7]) 2 ∧
      (A *ᵥ v) 7 = (D *ᵥ ![v 0, v 3, v 4, v 7]) 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_two, Fin.sum_univ_four,
      shearBlockOf_def, diffAcBlockOf_def, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, diagDrC_def,
      matrixNOf_def, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
     norm_num)

private lemma matrixNOf_mulVec_eq_zero_iff (κ r Zval ζ : ℂ) (v : Fin 8 → ℂ) :
    (diagDrC r * matrixNOf Zval ζ - (Complex.I * κ) • 1) *ᵥ v = 0 ↔
      shearBlockOf κ r Zval ζ *ᵥ (splitBlockEquiv v).1 = 0 ∧
        shearBlockOf κ r Zval ζ *ᵥ (splitBlockEquiv v).2.1 = 0 ∧
        diffAcBlockOf κ r Zval ζ *ᵥ (splitBlockEquiv v).2.2 = 0 := by
  obtain ⟨h1, h5, h2, h6, h0, h3, h4, h7⟩ := matrixNOf_mulVec_block_entries κ r Zval ζ v
  dsimp only [splitBlockEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro hv
    refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> dsimp only [Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk])
    · rw [← h1]; exact congr_fun hv 1
    · rw [← h5]; exact congr_fun hv 5
    · rw [← h2]; exact congr_fun hv 2
    · rw [← h6]; exact congr_fun hv 6
    · rw [← h0]; exact congr_fun hv 0
    · rw [← h3]; exact congr_fun hv 3
    · rw [← h4]; exact congr_fun hv 4
    · rw [← h7]; exact congr_fun hv 7
  · rintro ⟨hs1, hs2, hda⟩
    ext i
    fin_cases i <;> dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [h0]; exact congr_fun hda 0
    · rw [h1]; exact congr_fun hs1 0
    · rw [h2]; exact congr_fun hs2 0
    · rw [h3]; exact congr_fun hda 1
    · rw [h4]; exact congr_fun hda 2
    · rw [h5]; exact congr_fun hs1 1
    · rw [h6]; exact congr_fun hs2 1
    · rw [h7]; exact congr_fun hda 3

private lemma det_shearBlockOf_eq_neg_sq_mul_sigmaShearOf {κ : ℂ} (hκ : κ ≠ 0) (r Zval ζ : ℂ) :
    (shearBlockOf κ r Zval ζ).det = -(κ ^ 2) * sigmaShearOf κ r Zval ζ := by
  rw [det_shearBlockOf, sigmaShearOf_def]
  field_simp [hκ]

private def kerBlockEquiv {k : WaveVec} (hk : k ≠ 0) {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) :
    LinearMap.ker (Matrix.mulVecLin
        (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1)) ≃ₗ[ℂ]
      LinearMap.ker (shearBlockOf ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ)
        (Complex.plasmaDispersion (spectralZeta k τ lam)) (spectralZeta k τ lam)).mulVecLin ×
      LinearMap.ker (shearBlockOf ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ)
        (Complex.plasmaDispersion (spectralZeta k τ lam)) (spectralZeta k τ lam)).mulVecLin ×
      LinearMap.ker (diffAcBlockOf ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ)
        (Complex.plasmaDispersion (spectralZeta k τ lam)) (spectralZeta k τ lam)).mulVecLin :=
  let κ : ℝ := τ * waveNumber k
  have hκ : κ ≠ 0 := mul_ne_zero hτ ((waveNumber_pos_iff k).mpr hk).ne'
  have hc_ne : (Complex.I * (κ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ))
  let Q := basisRotMatrix (waveRot k)
  let N := diagDrC (r : ℂ) * matrixN (spectralZeta k τ lam) - (Complex.I * (κ : ℂ)) • 1
  have hM_eq := diagDr_mul_greenIntegralMatrix_sub_one_eq_conj_matrixN hk hτ r hre
  let eMN : LinearMap.ker (Matrix.mulVecLin
      (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1)) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.mulVecLin N) :=
    { toFun := fun γ ↦ ⟨Qᵀ *ᵥ γ.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        obtain ⟨v, hv⟩ := γ
        change (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1) *ᵥ v = 0 at hv
        rw [hM_eq, Matrix.smul_mulVec] at hv
        have h1 : (Q * N * Qᵀ) *ᵥ v = 0 := (smul_eq_zero.mp hv).resolve_left hc_ne
        have h2 := congr_arg (Qᵀ *ᵥ ·) h1
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mulVec_zero] at h2
        rw [← Matrix.mul_assoc Qᵀ Q, show Qᵀ * Q = 1 from basisRotMatrix_transpose_mul _,
          Matrix.one_mul, ← Matrix.mulVec_mulVec] at h2
        exact h2⟩
      map_add' := fun γ₁ γ₂ ↦ Subtype.ext (Matrix.mulVec_add Qᵀ γ₁.1 γ₂.1)
      map_smul' := fun c γ ↦ Subtype.ext (Matrix.mulVec_smul Qᵀ c γ.1)
      invFun := fun w ↦ ⟨Q *ᵥ w.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hw : N *ᵥ w.1 = 0 := w.2
        rw [hM_eq, Matrix.smul_mulVec]
        change (Complex.I * (κ : ℂ))⁻¹ • ((Q * N * Qᵀ) *ᵥ (Q *ᵥ w.1)) = 0
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Q * N),
          show Qᵀ * Q = 1 from basisRotMatrix_transpose_mul _, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, smul_zero]⟩
      left_inv := fun γ ↦ Subtype.ext <| by
        change Q *ᵥ (Qᵀ *ᵥ γ.1) = γ.1
        rw [Matrix.mulVec_mulVec, show Q * Qᵀ = 1 from basisRotMatrix_mul_transpose _,
          Matrix.one_mulVec]
      right_inv := fun w ↦ Subtype.ext <| by
        change Qᵀ *ᵥ (Q *ᵥ w.1) = w.1
        rw [Matrix.mulVec_mulVec, show Qᵀ * Q = 1 from basisRotMatrix_transpose_mul _,
          Matrix.one_mulVec] }
  let eN : LinearMap.ker (Matrix.mulVecLin N) ≃ₗ[ℂ]
      LinearMap.ker (shearBlockOf (κ : ℂ) (r : ℂ)
        (Complex.plasmaDispersion (spectralZeta k τ lam)) (spectralZeta k τ lam)).mulVecLin ×
      LinearMap.ker (shearBlockOf (κ : ℂ) (r : ℂ)
        (Complex.plasmaDispersion (spectralZeta k τ lam)) (spectralZeta k τ lam)).mulVecLin ×
      LinearMap.ker (diffAcBlockOf (κ : ℂ) (r : ℂ)
        (Complex.plasmaDispersion (spectralZeta k τ lam)) (spectralZeta k τ lam)).mulVecLin :=
    { toFun := fun w ↦
        have hw : (diagDrC (r : ℂ) * matrixNOf (Complex.plasmaDispersion (spectralZeta k τ lam))
            (spectralZeta k τ lam) - (Complex.I * (κ : ℂ)) • 1) *ᵥ w.1 = 0 := by
          have hw0 : N *ᵥ w.1 = 0 := w.2
          simpa only [N, matrixN_def] using hw0
        have hsp := (matrixNOf_mulVec_eq_zero_iff (κ : ℂ) (r : ℂ) _ _ w.1).mp hw
        (⟨(splitBlockEquiv w.1).1, hsp.1⟩,
          ⟨(splitBlockEquiv w.1).2.1, hsp.2.1⟩,
          ⟨(splitBlockEquiv w.1).2.2, hsp.2.2⟩)
      map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul]
      invFun := fun p ↦ ⟨splitBlockEquiv.symm (p.1.1, p.2.1.1, p.2.2.1), by
        change (diagDrC (r : ℂ) * matrixN (spectralZeta k τ lam) - (Complex.I * (κ : ℂ)) • 1) *ᵥ
          _ = 0
        rw [matrixN_def, matrixNOf_mulVec_eq_zero_iff]
        simp only [LinearEquiv.apply_symm_apply]
        exact ⟨p.1.2, p.2.1.2, p.2.2.2⟩⟩
      left_inv := fun w ↦ Subtype.ext (splitBlockEquiv.symm_apply_apply w.1)
      right_inv := fun p ↦ by rcases p with ⟨s1, s2, d⟩; ext <;> simp }
  eMN.trans eN

/-- Every shear eigenvalue of `shakhovModeOp τ r k` ($\mathbf{k} \neq 0$, $\tau \neq 0$,
$\mathrm{Re}\,\lambda \neq -1/\tau$, $\Sigma_{\mathrm{shear}} = 0$) admits two linearly
independent eigenfunctions and therefore has geometric multiplicity at least $2$, refuting the
printed claim of geometric multiplicity one in `arXiv:2305.06612v1`. -/
theorem two_le_finrank_shakhovEigenspace_of_sigmaShear_eq_zero {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ} (hre : lam.re ≠ -(1 / τ))
    (hshear : sigmaShear ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) = 0) :
    2 ≤ Module.finrank ℂ (shakhovEigenspace τ r k lam) := by
  set κ : ℝ := τ * waveNumber k
  have hκC : (κ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hτ ((waveNumber_pos_iff k).mpr hk).ne')
  set S := shearBlockOf (κ : ℂ) (r : ℂ)
    (Complex.plasmaDispersion (spectralZeta k τ lam)) (spectralZeta k τ lam)
  have hdetS : S.det = 0 := by
    rw [det_shearBlockOf_eq_neg_sq_mul_sigmaShearOf hκC, ← sigmaShear_def, hshear, mul_zero]
  obtain ⟨u, hu0, hSu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetS
  have : Nontrivial (LinearMap.ker S.mulVecLin) :=
    ⟨⟨⟨u, hSu⟩, 0, fun h ↦ hu0 (congr_arg Subtype.val h)⟩⟩
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker S.mulVecLin) := Module.finrank_pos
  dsimp only [S, κ] at hpos
  rw [← (shakhovEigenspaceEquiv hτ r k hre).finrank_eq, (kerBlockEquiv hk hτ r hre).finrank_eq,
    Module.finrank_prod, Module.finrank_prod]
  omega

/-- Upper-half-plane corollary: every shear eigenvalue with $\tau\,\mathrm{Re}\,\lambda + 1 > 0$
and $\Sigma_{\mathrm{shear}}^+(\lambda) = 0$ has geometric multiplicity at least $2$. -/
theorem two_le_finrank_shakhovEigenspace_of_sigmaShearLamPos_eq_zero {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {lam : ℂ} (hlam : 0 < τ * lam.re + 1)
    (hshear : sigmaShearLamPos k τ r lam = 0) :
    2 ≤ Module.finrank ℂ (shakhovEigenspace τ r k lam) := by
  have hre : lam.re ≠ -(1 / τ) := fun h ↦ by
    have : τ * lam.re + 1 = 0 := by rw [h]; field_simp [hτ.ne']; ring
    linarith
  have him : 0 < (spectralZeta k τ lam).im := by
    rw [im_spectralZeta]; exact div_pos hlam (mul_pos hτ ((waveNumber_pos_iff k).mpr hk))
  refine two_le_finrank_shakhovEigenspace_of_sigmaShear_eq_zero hk hτ.ne' r hre ?_
  rw [sigmaShear_eq_pos_of_im_pos _ _ him, ← sigmaShearLamPos_def]; exact hshear

/-- Lower-half-plane corollary: every shear eigenvalue with $\tau\,\mathrm{Re}\,\lambda + 1 < 0$
and $\Sigma_{\mathrm{shear}}^-(\lambda) = 0$ has geometric multiplicity at least $2$. -/
theorem two_le_finrank_shakhovEigenspace_of_sigmaShearLamNeg_eq_zero {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {lam : ℂ} (hlam : τ * lam.re + 1 < 0)
    (hshear : sigmaShearLamNeg k τ r lam = 0) :
    2 ≤ Module.finrank ℂ (shakhovEigenspace τ r k lam) := by
  have hre : lam.re ≠ -(1 / τ) := fun h ↦ by
    have : τ * lam.re + 1 = 0 := by rw [h]; field_simp [hτ.ne']; ring
    linarith
  have him : (spectralZeta k τ lam).im < 0 := by
    rw [im_spectralZeta]
    exact div_neg_of_neg_of_pos hlam (mul_pos hτ ((waveNumber_pos_iff k).mpr hk))
  refine two_le_finrank_shakhovEigenspace_of_sigmaShear_eq_zero hk hτ.ne' r hre ?_
  rw [sigmaShear_eq_neg_of_im_neg _ _ him, ← sigmaShearLamNeg_def]; exact hshear

private lemma shearBlockOf_ne_zero {κ r : ℂ} (hκ : κ ≠ 0) (hr : r ≠ 5 / 4) (Zval ζ : ℂ) :
    shearBlockOf κ r Zval ζ ≠ 0 := by
  intro hzero
  have h00 : shearBlockOf κ r Zval ζ 0 0 = 0 := by rw [hzero]; rfl
  have h01 : shearBlockOf κ r Zval ζ 0 1 = 0 := by rw [hzero]; rfl
  have h11 : shearBlockOf κ r Zval ζ 1 1 = 0 := by rw [hzero]; rfl
  simp only [shearBlockOf_def, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_eight, diagDrC_def,
    matrixNOf_def, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.val_one, Fin.reduceEq,
    ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val] at h00 h01 h11
  norm_num at h00 h01 h11
  have hs10_ne : (Real.sqrt 10 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hZ : Zval = Complex.I * κ := by linear_combination h00
  have hlin : ζ + (ζ ^ 2 - 1) * Zval = 0 := by
    have h01' : (ζ + (ζ ^ 2 - 1) * Zval) / (Real.sqrt 10 : ℂ) = 0 := by linear_combination h01
    exact (div_eq_zero_iff.mp h01').resolve_right hs10_ne
  have hcomb :
      (8 * r - 10) * (Complex.I * κ) =
        10 * ((1 / 10 : ℂ) * r * (ζ * (ζ ^ 2 - 1) + (ζ ^ 4 - 2 * ζ ^ 2 + 9) * Zval) -
          Complex.I * κ) -
        r * (ζ ^ 2 - 1) * (ζ + (ζ ^ 2 - 1) * Zval) - 8 * r * (Zval - Complex.I * κ) := by ring
  have h11' : (1 / 10 : ℂ) * r * (ζ * (ζ ^ 2 - 1) + (ζ ^ 4 - 2 * ζ ^ 2 + 9) * Zval) -
      Complex.I * κ = 0 := by linear_combination h11
  rw [h11', hlin, hZ] at hcomb
  simp only [mul_zero, sub_self] at hcomb
  have hr0 : 8 * r - 10 = 0 :=
    (mul_eq_zero.mp hcomb).resolve_right (mul_ne_zero Complex.I_ne_zero hκ)
  apply hr; linear_combination hr0 / 8

private lemma finrank_ker_two_by_two_eq_one {S : Matrix (Fin 2) (Fin 2) ℂ} (hdet : S.det = 0)
    (hne : S ≠ 0) : Module.finrank ℂ (LinearMap.ker S.mulVecLin) = 1 := by
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker S.mulVecLin) := by
    obtain ⟨u, hu0, hSu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have : Nontrivial (LinearMap.ker S.mulVecLin) :=
      ⟨⟨⟨u, hSu⟩, 0, fun h ↦ hu0 (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hlt : Module.finrank ℂ (LinearMap.ker S.mulVecLin) < 2 := by
    have hne_top : LinearMap.ker S.mulVecLin ≠ ⊤ := fun htop ↦ by
      apply hne; ext i j
      have hj : Pi.single j (1 : ℂ) ∈ LinearMap.ker S.mulVecLin := htop ▸ Submodule.mem_top
      simpa [Matrix.mulVec_single] using congr_fun hj i
    simpa only [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_lt hne_top
  omega

/-- Generic exact geometric multiplicity two for shear eigenvalues: whenever $\mathbf{k} \neq 0$,
$\tau \neq 0$, $r \neq 5/4$, $\mathrm{Re}\,\lambda \neq -1/\tau$, $\Sigma_{\mathrm{shear}} = 0$,
and $\Sigma_{\mathrm{diff,ac}} \neq 0$, the eigenspace has dimension exactly $2$. -/
theorem finrank_shakhovEigenspace_eq_two_of_sigmaShear_eq_zero {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) {r : ℝ} (hr : r ≠ 5 / 4) {lam : ℂ} (hre : lam.re ≠ -(1 / τ))
    (hshear : sigmaShear ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) = 0)
    (hdiff : sigmaDiffAc ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) ≠ 0) :
    Module.finrank ℂ (shakhovEigenspace τ r k lam) = 2 := by
  set κ : ℝ := τ * waveNumber k
  have hκC : (κ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hτ ((waveNumber_pos_iff k).mpr hk).ne')
  have hrC : (r : ℂ) ≠ 5 / 4 := fun h ↦ hr <| by
    have hre' := congr_arg Complex.re h
    norm_num at hre'
    exact hre'
  set ζ : ℂ := spectralZeta k τ lam
  set S := shearBlockOf (κ : ℂ) (r : ℂ) (Complex.plasmaDispersion ζ) ζ
  set D := diffAcBlockOf (κ : ℂ) (r : ℂ) (Complex.plasmaDispersion ζ) ζ
  have hdetS : S.det = 0 := by
    rw [det_shearBlockOf_eq_neg_sq_mul_sigmaShearOf hκC, ← sigmaShear_def, hshear, mul_zero]
  have hdetD : D.det ≠ 0 := by
    rw [det_diffAcBlockOf]
    have hfac :
        (1 / 30 : ℂ) * (sigmaPoly3 (κ : ℂ) (r : ℂ) ζ +
            sigmaPoly4 (κ : ℂ) (r : ℂ) ζ * Complex.plasmaDispersion ζ +
            sigmaPoly5 (κ : ℂ) (r : ℂ) ζ * Complex.plasmaDispersion ζ ^ 2) =
          (κ : ℂ) ^ 4 * sigmaDiffAc (κ : ℂ) (r : ℂ) ζ := by
      rw [sigmaDiffAc_def, sigmaDiffAcOf_def]; field_simp [hκC]
    rw [hfac]; exact mul_ne_zero (pow_ne_zero 4 hκC) hdiff
  have hkerD : Module.finrank ℂ (LinearMap.ker D.mulVecLin) = 0 := by
    rw [Submodule.finrank_eq_zero]
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
    exact ⟨fun hv ↦ Matrix.eq_zero_of_mulVec_eq_zero hdetD hv,
      fun hv ↦ by rw [hv, Matrix.mulVec_zero]⟩
  rw [← (shakhovEigenspaceEquiv hτ r k hre).finrank_eq, (kerBlockEquiv hk hτ r hre).finrank_eq,
    Module.finrank_prod, Module.finrank_prod,
    finrank_ker_two_by_two_eq_one hdetS (shearBlockOf_ne_zero hκC hrC _ _), hkerD]

/-! ### 3. Linear Hydrodynamic Manifold, Exact Closure, and Slow-Manifold Properties -/

/-- The finite-dimensional linear hydrodynamic manifold spanned by a finite family of eigenfunctions
`fEig : ι → (shakhovModeOp τ r k).domain`. -/
def hydroManifold {ι : Type*} {τ r : ℝ} {k : WaveVec}
    (fEig : ι → (shakhovModeOp τ r k).domain) : Submodule ℂ VelHilbert :=
  Submodule.span ℂ (Set.range fun i ↦ (fEig i : VelHilbert))

/-- Defining formula for `hydroManifold`. -/
theorem hydroManifold_def {ι : Type*} {τ r : ℝ} {k : WaveVec}
    (fEig : ι → (shakhovModeOp τ r k).domain) :
    hydroManifold fEig = Submodule.span ℂ (Set.range fun i ↦ (fEig i : VelHilbert)) := by
  unfold hydroManifold; rfl

/-- Modal superposition state on the linear hydrodynamic manifold:
$\hat{f}_{\mathrm{hydro}}(t) = \sum_i e^{\lambda_i t} \beta_{0,i} \hat{f}^{\mathrm{eig}}_i$. -/
def hydroState {ι : Type*} [Fintype ι] {τ r : ℝ} {k : WaveVec} (lam : ι → ℂ)
    (fEig : ι → (shakhovModeOp τ r k).domain) (β₀ : ι → ℂ) (t : ℝ) : VelHilbert :=
  ∑ i : ι, (Complex.exp (lam i * (t : ℂ)) * β₀ i) • (fEig i : VelHilbert)

/-- Defining formula for `hydroState`. -/
theorem hydroState_def {ι : Type*} [Fintype ι] {τ r : ℝ} {k : WaveVec} (lam : ι → ℂ)
    (fEig : ι → (shakhovModeOp τ r k).domain) (β₀ : ι → ℂ) (t : ℝ) :
    hydroState lam fEig β₀ t =
      ∑ i : ι, (Complex.exp (lam i * (t : ℂ)) * β₀ i) • (fEig i : VelHilbert) := by
  unfold hydroState; rfl

/-- Initial condition of `hydroState` at $t = 0$. -/
@[simp]
theorem hydroState_zero {ι : Type*} [Fintype ι] {τ r : ℝ} {k : WaveVec} (lam : ι → ℂ)
    (fEig : ι → (shakhovModeOp τ r k).domain) (β₀ : ι → ℂ) :
    hydroState lam fEig β₀ 0 = ∑ i : ι, β₀ i • (fEig i : VelHilbert) := by
  simp [hydroState_def]

/-- The linear hydrodynamic manifold contains the base Maxwellian perturbation state `0`. -/
theorem zero_mem_hydroManifold {ι : Type*} {τ r : ℝ} {k : WaveVec}
    (fEig : ι → (shakhovModeOp τ r k).domain) :
    (0 : VelHilbert) ∈ hydroManifold fEig :=
  Submodule.zero_mem _

/-- Every linear hydrodynamic manifold spanned by a finite family of eigenfunctions is
finite-dimensional. -/
theorem finiteDimensional_hydroManifold {ι : Type*} [Finite ι] {τ r : ℝ} {k : WaveVec}
    (fEig : ι → (shakhovModeOp τ r k).domain) :
    FiniteDimensional ℂ (hydroManifold fEig) := by
  rw [hydroManifold_def]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Every linear hydrodynamic manifold spanned by a finite family of eigenfunctions is closed in
`VelHilbert`. -/
theorem isClosed_hydroManifold {ι : Type*} [Finite ι] {τ r : ℝ} {k : WaveVec}
    (fEig : ι → (shakhovModeOp τ r k).domain) :
    IsClosed (hydroManifold fEig : Set VelHilbert) := by
  have := finiteDimensional_hydroManifold fEig
  exact Submodule.isClosed_of_finiteDimensional (hydroManifold fEig)

/-- The linear hydrodynamic manifold lies inside the domain of `shakhovModeOp τ r k`. -/
theorem hydroManifold_le_domain {ι : Type*} {τ r : ℝ} {k : WaveVec}
    (fEig : ι → (shakhovModeOp τ r k).domain) :
    hydroManifold fEig ≤ (shakhovModeOp τ r k).domain := by
  rw [hydroManifold_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩; exact (fEig i).2

/-- Invariance of `hydroManifold fEig` under `shakhovModeOp τ r k` when each `fEig i` is an
eigenfunction. -/
theorem hydroManifold_invariant {ι : Type*} {τ r : ℝ} {k : WaveVec} (lam : ι → ℂ)
    (fEig : ι → (shakhovModeOp τ r k).domain)
    (heig : ∀ i, shakhovModeOp τ r k (fEig i) = lam i • (fEig i : VelHilbert))
    {f : VelHilbert} (hf : f ∈ hydroManifold fEig) :
    shakhovModeOp τ r k ⟨f, hydroManifold_le_domain fEig hf⟩ ∈ hydroManifold fEig := by
  have hmem_span : f ∈ Submodule.span ℂ (Set.range fun i ↦ (fEig i : VelHilbert)) := by
    rwa [← hydroManifold_def]
  refine Submodule.span_induction
    (p := fun u hu ↦
      shakhovModeOp τ r k ⟨u, hydroManifold_le_domain fEig (hydroManifold_def fEig ▸ hu)⟩ ∈
        hydroManifold fEig)
    ?_ ?_ ?_ ?_ hmem_span
  · rintro _ ⟨i, rfl⟩
    have hsub : (⟨(fEig i : VelHilbert),
        hydroManifold_le_domain fEig (hydroManifold_def fEig ▸ Submodule.subset_span ⟨i, rfl⟩)⟩ :
        (shakhovModeOp τ r k).domain) = fEig i := Subtype.ext rfl
    rw [hsub, heig i]
    exact Submodule.smul_mem _ _ (hydroManifold_def fEig ▸ Submodule.subset_span ⟨i, rfl⟩)
  · have hsub : (⟨0, hydroManifold_le_domain fEig (hydroManifold_def fEig ▸ Submodule.zero_mem _)⟩ :
        (shakhovModeOp τ r k).domain) = 0 := Subtype.ext rfl
    rw [hsub, (shakhovModeOp τ r k).map_zero]
    exact Submodule.zero_mem _
  · intro u v hu hv ihu ihv
    have hsub :
        (⟨u + v, hydroManifold_le_domain fEig
            (hydroManifold_def fEig ▸ Submodule.add_mem _ hu hv)⟩ :
          (shakhovModeOp τ r k).domain) =
          ⟨u, hydroManifold_le_domain fEig (hydroManifold_def fEig ▸ hu)⟩ +
          ⟨v, hydroManifold_le_domain fEig (hydroManifold_def fEig ▸ hv)⟩ := Subtype.ext rfl
    rw [hsub, (shakhovModeOp τ r k).map_add]
    exact Submodule.add_mem _ ihu ihv
  · intro c u hu ihu
    have hsub :
        (⟨c • u, hydroManifold_le_domain fEig
            (hydroManifold_def fEig ▸ Submodule.smul_mem _ c hu)⟩ :
          (shakhovModeOp τ r k).domain) =
          c • ⟨u, hydroManifold_le_domain fEig (hydroManifold_def fEig ▸ hu)⟩ := Subtype.ext rfl
    rw [hsub, (shakhovModeOp τ r k).map_smul]
    exact Submodule.smul_mem _ c ihu

/-- Every modal state `hydroState lam fEig β₀ t` lies in `hydroManifold fEig`. -/
theorem hydroState_mem_hydroManifold {ι : Type*} [Fintype ι] {τ r : ℝ} {k : WaveVec}
    (lam : ι → ℂ) (fEig : ι → (shakhovModeOp τ r k).domain) (β₀ : ι → ℂ) (t : ℝ) :
    hydroState lam fEig β₀ t ∈ hydroManifold fEig := by
  rw [hydroState_def, hydroManifold_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every modal state `hydroState lam fEig β₀ t` lies in `(shakhovModeOp τ r k).domain`. -/
theorem hydroState_mem_domain {ι : Type*} [Fintype ι] {τ r : ℝ} {k : WaveVec}
    (lam : ι → ℂ) (fEig : ι → (shakhovModeOp τ r k).domain) (β₀ : ι → ℂ) (t : ℝ) :
    hydroState lam fEig β₀ t ∈ (shakhovModeOp τ r k).domain :=
  hydroManifold_le_domain fEig (hydroState_mem_hydroManifold lam fEig β₀ t)

private lemma hasDerivAt_exp_mul_ofReal (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ))) (μ * Complex.exp (μ * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id t).ofReal_comp).const_mul μ
  simpa only [mul_comm] using h1.cexp

private lemma hasDerivAt_exp_smul_vec (μ c : ℂ) (v : VelHilbert) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Complex.exp (μ * (s : ℂ)) * c) • v)
      ((μ * (Complex.exp (μ * (t : ℂ)) * c)) • v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)) * c)
      (μ * (Complex.exp (μ * (t : ℂ)) * c)) t := by
    simpa only [mul_assoc] using (hasDerivAt_exp_mul_ofReal μ t).mul_const c
  have h2 :=
    ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply] using h2

private lemma hasDerivAt_hydroState_raw {ι : Type*} [Fintype ι] {τ r : ℝ} {k : WaveVec}
    (lam : ι → ℂ) (fEig : ι → (shakhovModeOp τ r k).domain) (β₀ : ι → ℂ) (t : ℝ) :
    HasDerivAt (hydroState lam fEig β₀)
      (∑ i : ι, (lam i * (Complex.exp (lam i * (t : ℂ)) * β₀ i)) • (fEig i : VelHilbert)) t := by
  have hfun : hydroState lam fEig β₀ =
      fun s : ℝ ↦ ∑ i : ι, (Complex.exp (lam i * (s : ℂ)) * β₀ i) • (fEig i : VelHilbert) :=
    funext fun s ↦ hydroState_def lam fEig β₀ s
  rw [hfun]
  exact HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ ↦ hasDerivAt_exp_smul_vec (lam i) (β₀ i) (fEig i : VelHilbert) t

/-- Exact time evolution along the linear hydrodynamic manifold:
$\partial_t \hat{f}_{\mathrm{hydro}}(t) = \hat{\mathcal{L}}_{\mathbf{k}}
\hat{f}_{\mathrm{hydro}}(t)$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_hydroState {ι : Type*} [Fintype ι] {τ r : ℝ} {k : WaveVec} (lam : ι → ℂ)
    (fEig : ι → (shakhovModeOp τ r k).domain)
    (heig : ∀ i, shakhovModeOp τ r k (fEig i) = lam i • (fEig i : VelHilbert))
    (β₀ : ι → ℂ) (t : ℝ) :
    HasDerivAt (hydroState lam fEig β₀)
      (shakhovModeOp τ r k ⟨hydroState lam fEig β₀ t, hydroState_mem_domain lam fEig β₀ t⟩) t := by
  have hdom_eq :
      (⟨hydroState lam fEig β₀ t, hydroState_mem_domain lam fEig β₀ t⟩ :
          (shakhovModeOp τ r k).domain) =
        ∑ i : ι, (Complex.exp (lam i * (t : ℂ)) * β₀ i) • fEig i := by
    apply Subtype.ext
    simp only [hydroState_def, Submodule.coe_sum, SetLike.val_smul]
  have hval :
      shakhovModeOp τ r k ⟨hydroState lam fEig β₀ t, hydroState_mem_domain lam fEig β₀ t⟩ =
        ∑ i : ι, (lam i * (Complex.exp (lam i * (t : ℂ)) * β₀ i)) • (fEig i : VelHilbert) := by
    rw [hdom_eq]
    change (shakhovModeOp τ r k).toFun
      (∑ i : ι, (Complex.exp (lam i * (t : ℂ)) * β₀ i) • fEig i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    change (Complex.exp (lam i * (t : ℂ)) * β₀ i) • shakhovModeOp τ r k (fEig i) = _
    rw [heig i, smul_smul, mul_comm]
  rw [hval]
  exact hasDerivAt_hydroState_raw lam fEig β₀ t

/-- Vector of eight hydrodynamic moments
$\hat{\mathbf{h}} = \langle \mathbf{e}, f \rangle_{\mathbf{v}} \in \mathbb{C}^8$. -/
def hydroMoments (f : VelHilbert) : Fin 8 → ℂ :=
  shakhovCoeff f

/-- Defining formula for `hydroMoments`. -/
theorem hydroMoments_def (f : VelHilbert) : hydroMoments f = shakhovCoeff f := by
  unfold hydroMoments; rfl

/-- Componentwise evaluation of `hydroMoments`. -/
@[simp]
theorem hydroMoments_apply (f : VelHilbert) (j : Fin 8) :
    hydroMoments f j = shakhovCoeff f j := by
  unfold hydroMoments; rfl

private def hydroMomentsCLM : VelHilbert →L[ℂ] (Fin 8 → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin 8 ↦ innerSL ℂ (shakhovBasis j)

private lemma hydroMomentsCLM_apply (f : VelHilbert) : hydroMomentsCLM f = hydroMoments f := by
  ext j; simp [hydroMomentsCLM, hydroMoments_apply, shakhovCoeff_def]

/-- Modal moment matrix
$\mathbf{A}_{j,i} = \langle e_j, \hat{f}^{\mathrm{eig}}_i\rangle_{\mathbf{v}}$ relating modal
amplitudes to the eight hydrodynamic moments. -/
def hydroMomentMatrix {ι : Type*} (fEig : ι → VelHilbert) : Matrix (Fin 8) ι ℂ :=
  Matrix.of fun j i ↦ shakhovCoeff (fEig i) j

/-- Defining formula for `hydroMomentMatrix`. -/
theorem hydroMomentMatrix_def {ι : Type*} (fEig : ι → VelHilbert) :
    hydroMomentMatrix fEig = Matrix.of fun j i ↦ shakhovCoeff (fEig i) j := by
  unfold hydroMomentMatrix; rfl

/-- Entrywise evaluation of `hydroMomentMatrix`. -/
@[simp]
theorem hydroMomentMatrix_apply {ι : Type*} (fEig : ι → VelHilbert) (j : Fin 8) (i : ι) :
    hydroMomentMatrix fEig j i = shakhovCoeff (fEig i) j := by
  unfold hydroMomentMatrix; rfl

/-- Exact linear relation $\hat{\mathbf{h}}(t) = \mathbf{A} \boldsymbol{\beta}(t)$. -/
theorem hydroMoments_hydroState {ι : Type*} [Fintype ι] {τ r : ℝ} {k : WaveVec}
    (lam : ι → ℂ) (fEig : ι → (shakhovModeOp τ r k).domain) (β₀ : ι → ℂ) (t : ℝ) :
    hydroMoments (hydroState lam fEig β₀ t) =
      hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert)) *ᵥ
        fun i ↦ Complex.exp (lam i * (t : ℂ)) * β₀ i := by
  ext j
  rw [hydroMoments_apply, shakhovCoeff_def, hydroState_def, inner_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, hydroMomentMatrix_apply, shakhovCoeff_def, mul_comm]

/-- Exact time derivative of the hydrodynamic moments in modal coordinates:
$\hat{\mathbf{h}}_t(t) = \mathbf{A} \Lambda \boldsymbol{\beta}(t)$. -/
theorem hasDerivAt_hydroMoments_hydroState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ r : ℝ} {k : WaveVec} (lam : ι → ℂ) (fEig : ι → (shakhovModeOp τ r k).domain)
    (β₀ : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hydroMoments (hydroState lam fEig β₀ s))
      (hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert)) *ᵥ
        (Matrix.diagonal lam *ᵥ fun i ↦ Complex.exp (lam i * (t : ℂ)) * β₀ i)) t := by
  have hcomp :
      (fun s : ℝ ↦ hydroMoments (hydroState lam fEig β₀ s)) =
        (hydroMomentsCLM.restrictScalars ℝ) ∘ (hydroState lam fEig β₀) :=
    funext fun s ↦ (hydroMomentsCLM_apply _).symm
  have hderiv :=
    (hydroMomentsCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_hydroState_raw lam fEig β₀ t)
  rw [hcomp]
  refine hderiv.congr_deriv ?_
  ext j
  rw [ContinuousLinearMap.coe_restrictScalars', hydroMomentsCLM_apply, hydroMoments_apply,
    shakhovCoeff_def, inner_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, hydroMomentMatrix_apply, shakhovCoeff_def, Matrix.mulVec_diagonal, mul_comm]

/-- Exact closed hydrodynamic evolution equation:
for an eight-mode eigenbasis with invertible moment matrix $\mathbf{A}$,
$\hat{\mathbf{h}}_t = \mathbf{A} \Lambda \mathbf{A}^{-1} \hat{\mathbf{h}}$. -/
theorem hasDerivAt_hydroMoments_closed {τ r : ℝ} {k : WaveVec} (lam : Fin 8 → ℂ)
    (fEig : Fin 8 → (shakhovModeOp τ r k).domain)
    (hA : IsUnit (hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert))).det)
    (β₀ : Fin 8 → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hydroMoments (hydroState lam fEig β₀ s))
      ((hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert)) * Matrix.diagonal lam *
          (hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert)))⁻¹) *ᵥ
        hydroMoments (hydroState lam fEig β₀ t)) t := by
  set A := hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert))
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hrhs :
      (A * Matrix.diagonal lam * A⁻¹) *ᵥ hydroMoments (hydroState lam fEig β₀ t) =
        A *ᵥ (Matrix.diagonal lam *ᵥ fun i ↦ Complex.exp (lam i * (t : ℂ)) * β₀ i) := by
    rw [hydroMoments_hydroState]
    change (A * Matrix.diagonal lam * A⁻¹) *ᵥ (A *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc A (Matrix.diagonal lam),
      Matrix.mul_assoc A, Matrix.mul_assoc (Matrix.diagonal lam), hinv, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [hrhs]
  exact hasDerivAt_hydroMoments_hydroState lam fEig β₀ t

/-- Exact closed-form solution of the hydrodynamic moment system:
$\hat{\mathbf{h}}(t) = \mathbf{A}\,\mathrm{diag}(e^{\lambda_i t})\,\mathbf{A}^{-1}
\hat{\mathbf{h}}(0)$. -/
theorem hydroMoments_hydroState_eq_closed {τ r : ℝ} {k : WaveVec} (lam : Fin 8 → ℂ)
    (fEig : Fin 8 → (shakhovModeOp τ r k).domain)
    (hA : IsUnit (hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert))).det)
    (β₀ : Fin 8 → ℂ) (t : ℝ) :
    hydroMoments (hydroState lam fEig β₀ t) =
      (hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert)) *
          Matrix.diagonal (fun i ↦ Complex.exp (lam i * (t : ℂ))) *
          (hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert)))⁻¹) *ᵥ
        hydroMoments (hydroState lam fEig β₀ 0) := by
  set A := hydroMomentMatrix (fun i ↦ (fEig i : VelHilbert))
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  rw [hydroMoments_hydroState, hydroMoments_hydroState]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  change A *ᵥ _ = (A * Matrix.diagonal _ * A⁻¹) *ᵥ (A *ᵥ _)
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc A, Matrix.mul_assoc A,
    Matrix.mul_assoc (Matrix.diagonal _), hinv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  congr 1; ext i; rw [Matrix.mulVec_diagonal]

/-! ### 4. Non-Vacuous Instantiations at $\mathbf{k} = 0$ and $\mathbf{k} \neq 0$ -/

/-- The eight hydrodynamic eigenvalues at $\mathbf{k} = 0$: five conserved zeros ($j < 5$) and
three heat-flux eigenvalues $(r - 1)/\tau$ ($j \ge 5$). -/
def hydroEigenvalZero (τ r : ℝ) (j : Fin 8) : ℂ :=
  if j.val < 5 then 0 else (((r - 1) / τ : ℝ) : ℂ)

/-- Defining formula for `hydroEigenvalZero`. -/
theorem hydroEigenvalZero_def (τ r : ℝ) (j : Fin 8) :
    hydroEigenvalZero τ r j = if j.val < 5 then 0 else (((r - 1) / τ : ℝ) : ℂ) := by
  unfold hydroEigenvalZero; rfl

/-- The eight orthonormal eigenfunctions `shakhovBasis j` viewed in the domain of
`shakhovModeOp τ r 0`. -/
def hydroEigenfunZero (τ r : ℝ) (j : Fin 8) : (shakhovModeOp τ r 0).domain :=
  ⟨shakhovBasis j, by rw [shakhovModeOp_zero_domain]; trivial⟩

/-- Underlying Hilbert-space vector of `hydroEigenfunZero`. -/
@[simp]
theorem hydroEigenfunZero_coe (τ r : ℝ) (j : Fin 8) :
    (hydroEigenfunZero τ r j : VelHilbert) = shakhovBasis j := by
  unfold hydroEigenfunZero; rfl

/-- Eigenvalue equation at $\mathbf{k} = 0$ for all eight modes `hydroEigenfunZero τ r j`. -/
theorem shakhovModeOp_zero_hydroEigenfunZero (τ r : ℝ) (j : Fin 8) :
    shakhovModeOp τ r 0 (hydroEigenfunZero τ r j) =
      hydroEigenvalZero τ r j • (hydroEigenfunZero τ r j : VelHilbert) := by
  rw [hydroEigenvalZero_def, hydroEigenfunZero_coe]
  by_cases hj : j.val < 5
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, zero_smul]
    exact shakhovModeOp_zero_shakhovBasis_of_lt_five τ r hj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have h := shakhovModeOp_zero_shakhovBasis_of_five_le τ r (Nat.le_of_not_lt hj)
    have hcoeff : (((r - 1) / τ : ℝ) : ℂ) = (-(1 - r) / τ : ℂ) := by
      push_cast; ring
    rw [hcoeff]
    exact h

/-- At $\mathbf{k} = 0$, the hydrodynamic moment matrix is the $8 \times 8$ identity matrix. -/
theorem hydroMomentMatrix_zero_eq_one (τ r : ℝ) :
    hydroMomentMatrix (fun j : Fin 8 ↦ (hydroEigenfunZero τ r j : VelHilbert)) = 1 := by
  ext i j
  rw [hydroMomentMatrix_apply, hydroEigenfunZero_coe, shakhovCoeff_shakhovBasis, Matrix.one_apply]

/-- At $\mathbf{k} = 0$, the hydrodynamic moment matrix is invertible (`IsUnit det`). -/
theorem isUnit_det_hydroMomentMatrix_zero (τ r : ℝ) :
    IsUnit (hydroMomentMatrix (fun j : Fin 8 ↦ (hydroEigenfunZero τ r j : VelHilbert))).det := by
  rw [hydroMomentMatrix_zero_eq_one, Matrix.det_one]
  exact isUnit_one

/-- Property 1 at $\mathbf{k} = 0$: the hydrodynamic manifold contains `0` and all five conserved
equilibrium modes ($j < 5$). -/
theorem conservedModes_mem_hydroManifoldZero (τ r : ℝ) {j : Fin 8} (hj : j.val < 5) :
    shakhovBasis j ∈ hydroManifold (hydroEigenfunZero τ r) ∧
      shakhovModeOp τ r 0 (hydroEigenfunZero τ r j) = 0 := by
  refine ⟨?_, shakhovModeOp_zero_shakhovBasis_of_lt_five τ r hj⟩
  rw [hydroManifold_def]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Property 2 at $\mathbf{k} = 0$: `hydroMoments` restricts to an exact linear equivalence
between `hydroManifold (hydroEigenfunZero τ r)` and $\mathbb{C}^8$. -/
def hydroManifoldZero_momentEquiv (τ r : ℝ) :
    hydroManifold (hydroEigenfunZero τ r) ≃ₗ[ℂ] (Fin 8 → ℂ) where
  toFun f := hydroMoments f.1
  map_add' f g := by
    ext j; simp [hydroMoments_apply, shakhovCoeff_def, inner_add_right]
  map_smul' c f := by
    ext j; simp [hydroMoments_apply, shakhovCoeff_def, inner_smul_right]
  invFun α :=
    ⟨∑ j : Fin 8, α j • shakhovBasis j, by
      rw [hydroManifold_def]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  left_inv f := Subtype.ext <| by
    have hf : f.1 ∈ Submodule.span ℂ (Set.range shakhovBasis) := by
      simpa [hydroManifold_def] using f.2
    refine Submodule.span_induction
      (p := fun u _ ↦ ∑ j : Fin 8, hydroMoments u j • shakhovBasis j = u)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩
      simp [hydroMoments_apply, shakhovCoeff_shakhovBasis]
    · simp [hydroMoments_apply, shakhovCoeff_def]
    · intro u v _ _ ihu ihv
      have hadd : ∀ j : Fin 8, hydroMoments (u + v) j = hydroMoments u j + hydroMoments v j :=
        fun j ↦ by simp [hydroMoments_apply, shakhovCoeff_def, inner_add_right]
      simp only [hadd, add_smul, Finset.sum_add_distrib, ihu, ihv]
    · intro c u _ ihu
      have hsmul : ∀ j : Fin 8, hydroMoments (c • u) j = c * hydroMoments u j :=
        fun j ↦ by simp [hydroMoments_apply, shakhovCoeff_def, inner_smul_right]
      simp only [hsmul, ← smul_smul, ← Finset.smul_sum, ihu]
  right_inv α := by
    ext j
    simp [hydroMoments_apply, shakhovCoeff_def, inner_sum, inner_smul_right, inner_shakhovBasis]

/-- Exact closed moment equations at $\mathbf{k} = 0$: $\dot h_j = 0$ for $j < 5$ and
$\dot h_j = \frac{r - 1}{\tau} h_j$ for $j \ge 5$. -/
theorem hasDerivAt_hydroMoments_zero (τ r : ℝ) (β₀ : Fin 8 → ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ hydroMoments (hydroState (hydroEigenvalZero τ r) (hydroEigenfunZero τ r) β₀ s))
      (Matrix.diagonal (hydroEigenvalZero τ r) *ᵥ
        hydroMoments (hydroState (hydroEigenvalZero τ r) (hydroEigenfunZero τ r) β₀ t)) t := by
  have h := hasDerivAt_hydroMoments_closed (hydroEigenvalZero τ r) (hydroEigenfunZero τ r)
    (isUnit_det_hydroMomentMatrix_zero τ r) β₀ t
  have hinv1 : (1 : Matrix (Fin 8) (Fin 8) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  simpa only [hydroMomentMatrix_zero_eq_one, hinv1, Matrix.one_mul, Matrix.mul_one] using h

private lemma rem_mem_orthogonal_shakhovBasis (f : VelHilbert) :
    (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) f ∈
      (Submodule.span ℂ (Set.range shakhovBasis))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction
    (p := fun w _ ↦ ⟪w, (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) f⟫_ℂ = 0)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, rfl⟩
    simp only [sub_apply, one_apply_eq_self, inner_sub_right]
    rw [← inner_projP5_left, ← inner_projP8_left, projP5_shakhovBasis, projP8_shakhovBasis]
    by_cases hj : j.val < 5
    · have hge : ¬ 5 ≤ j.val := by omega
      simp [hj, hge]
    · have hge : 5 ≤ j.val := by omega
      simp [hj, hge]
  · simp
  · intro u v _ _ ihu ihv; rw [inner_add_left, ihu, ihv, add_zero]
  · intro c u _ ihu; rw [inner_smul_left, ihu, mul_zero]

private lemma projP5_add_projP8_eq_sum (f : VelHilbert) :
    projP5 f + projP8 f = ∑ j : Fin 8, shakhovCoeff f j • shakhovBasis j := by
  rw [projP5_apply, projP8_apply, Fin.sum_univ_eight]
  simp only [Finset.sum_insert (by decide : (0 : Fin 8) ∉ ({1, 2, 3, 4} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (1 : Fin 8) ∉ ({2, 3, 4} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 4} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))),
    Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))),
    Finset.sum_singleton]
  abel

/-- Property 3 at $\mathbf{k} = 0$ (exponential attraction and spectral gap): for $\tau > 0$ and
$r > 0$, every trajectory $f(t)$ with initial datum $f_0 \in \mathrm{VelHilbert}$ solves
$\dot f = \hat{\mathcal{L}}_0 f$ globally, approaches its projection on the hydrodynamic manifold
at exact exponential rate $e^{-t/\tau}$, and every slow eigenvalue satisfies
$\mathrm{Re}\,\lambda_j > -1/\tau$. -/
theorem fullStateZero_exponential_attraction {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (f₀ : VelHilbert) :
    let fH : ℝ → VelHilbert :=
      hydroState (hydroEigenvalZero τ r) (hydroEigenfunZero τ r) (shakhovCoeff f₀)
    let fPerp : VelHilbert := (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) f₀
    let f : ℝ → VelHilbert := fun t ↦ fH t + Complex.exp (((-1 / τ : ℝ) : ℂ) * (t : ℂ)) • fPerp
    f 0 = f₀ ∧
      (∀ t : ℝ, HasDerivAt f
        (shakhovModeOp τ r 0 ⟨f t, by rw [shakhovModeOp_zero_domain]; trivial⟩) t) ∧
      (∀ t : ℝ, ‖f t - fH t‖ = Real.exp (-t / τ) * ‖fPerp‖) ∧
      (∀ j : Fin 8, -(1 / τ) < (hydroEigenvalZero τ r j).re) := by
  intro fH fPerp f
  have hfPerp_orth := rem_mem_orthogonal_shakhovBasis f₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [f, fH, fPerp]
    rw [hydroState_zero]
    simp only [hydroEigenfunZero_coe, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      sub_apply, one_apply_eq_self, ← projP5_add_projP8_eq_sum]
    abel
  · intro t
    have hH := hasDerivAt_hydroState (hydroEigenvalZero τ r) (hydroEigenfunZero τ r)
      (shakhovModeOp_zero_hydroEigenfunZero τ r) (shakhovCoeff f₀) t
    have hP : HasDerivAt (fun s : ℝ ↦ Complex.exp (((-1 / τ : ℝ) : ℂ) * (s : ℂ)) • fPerp)
        ((((-1 / τ : ℝ) : ℂ) * Complex.exp (((-1 / τ : ℝ) : ℂ) * (t : ℂ))) • fPerp) t := by
      simpa only [mul_one] using hasDerivAt_exp_smul_vec (((-1 / τ : ℝ) : ℂ)) 1 fPerp t
    convert hH.add hP using 1
    have hdom :
        (⟨f t, by rw [shakhovModeOp_zero_domain]; trivial⟩ : (shakhovModeOp τ r 0).domain) =
          ⟨fH t, hydroState_mem_domain _ _ _ t⟩ +
            Complex.exp (((-1 / τ : ℝ) : ℂ) * (t : ℂ)) •
              ⟨fPerp, by rw [shakhovModeOp_zero_domain]; trivial⟩ := Subtype.ext rfl
    rw [hdom, (shakhovModeOp τ r 0).map_add, (shakhovModeOp τ r 0).map_smul,
      shakhovModeOp_zero_of_mem_orthogonal τ r hfPerp_orth, smul_smul]
    congr 2
    push_cast; ring
  · intro t
    dsimp only [f]
    rw [add_sub_cancel_left, norm_smul, Complex.norm_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 2; ring
  · intro j
    rw [hydroEigenvalZero_def]
    by_cases hj : j.val < 5
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Complex.zero_re]
      linarith [one_div_pos.mpr hτ]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Complex.ofReal_re,
        show -(1 / τ) = (-1) / τ by ring]
      exact div_lt_div_of_pos_right (by linarith) hτ

private lemma collisionShiftCLM_quad_eq_rem {τ r : ℝ} (hτ : τ ≠ 0) (w : VelHilbert) :
    collisionShiftCLM τ r (collisionShiftCLM τ r w - (((r - 1) / τ : ℝ) : ℂ) • w) =
      (((r / τ ^ 2 : ℝ) : ℂ)) • (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) w := by
  set w5 := projP5 w
  set w8 := projP8 w
  set wPerp := (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) w
  have hw_decomp : w = w5 + w8 + wPerp := by
    simp only [w5, w8, wPerp, sub_apply, one_apply_eq_self]; abel
  have hT5 : collisionShiftCLM τ r w5 = 0 := by
    rw [collisionShiftCLM_apply, shakhovB_apply]
    simp only [w5, projP5_projP5, projP8_projP5, smul_zero, add_zero, ← add_smul]
    rw [show (-(1 / τ : ℝ) : ℂ) + ((1 / τ : ℝ) : ℂ) = 0 by ring, zero_smul]
  have hT8 : collisionShiftCLM τ r w8 = (((r - 1) / τ : ℝ) : ℂ) • w8 := by
    rw [collisionShiftCLM_apply, shakhovB_apply]
    simp only [w8, projP5_projP8, projP8_projP8, zero_add, smul_smul, ← add_smul]
    congr 1; push_cast; field_simp [hτ]; ring
  have hTP : collisionShiftCLM τ r wPerp = ((-1 / τ : ℝ) : ℂ) • wPerp := by
    have h := shakhovModeOp_zero_of_mem_orthogonal τ r (rem_mem_orthogonal_shakhovBasis w)
    rw [shakhovModeOp_zero_apply] at h
    convert h using 2; push_cast; ring
  have hstep1 :
      collisionShiftCLM τ r w - (((r - 1) / τ : ℝ) : ℂ) • w =
        (-(((r - 1) / τ : ℝ) : ℂ)) • w5 + (((-r / τ : ℝ) : ℂ)) • wPerp := by
    conv_lhs => rw [hw_decomp]
    rw [map_add, map_add, hT5, hT8, hTP, zero_add, smul_add, smul_add]
    have hcoeff : ((-1 / τ : ℝ) : ℂ) - (((r - 1) / τ : ℝ) : ℂ) = (((-r / τ : ℝ) : ℂ)) := by
      push_cast; field_simp [hτ]; ring
    rw [← hcoeff, sub_smul, neg_smul]; abel
  rw [hstep1, map_add, map_smul, map_smul, hT5, hTP, smul_zero, zero_add, smul_smul]
  congr 1; push_cast; field_simp [hτ]

/-- Property 4 at $\mathbf{k} = 0$ (uniqueness of the slow hydrodynamic manifold): for $\tau \neq 0$
and $r \neq 0$, every `shakhovModeOp τ r 0`-invariant submodule `W` of `VelHilbert` containing no
nonzero fast $(-1/\tau)$-eigenvector is contained in `hydroManifold (hydroEigenfunZero τ r)`.
Consequently, `hydroManifold (hydroEigenfunZero τ r)` is the unique $8$-dimensional
`shakhovModeOp τ r 0`-invariant submodule with no nonzero $(-1/\tau)$-eigenvector. -/
theorem hydroManifoldZero_unique_slow_invariant {τ r : ℝ} (hτ : τ ≠ 0) (hr : r ≠ 0)
    (W : Submodule ℂ VelHilbert)
    (hinv : ∀ w ∈ W, shakhovModeOp τ r 0 ⟨w, by rw [shakhovModeOp_zero_domain]; trivial⟩ ∈ W)
    (hno_fast : ∀ w ∈ W,
      shakhovModeOp τ r 0 ⟨w, by rw [shakhovModeOp_zero_domain]; trivial⟩ =
        ((-1 / τ : ℝ) : ℂ) • w → w = 0) :
    W ≤ hydroManifold (hydroEigenfunZero τ r) ∧
      (Module.finrank ℂ W = 8 → W = hydroManifold (hydroEigenfunZero τ r)) := by
  have hle : W ≤ hydroManifold (hydroEigenfunZero τ r) := by
    intro w hw
    have hTw : collisionShiftCLM τ r w ∈ W := by
      simpa only [shakhovModeOp_zero_apply] using hinv w hw
    have hdiff := Submodule.sub_mem W hTw (Submodule.smul_mem W (((r - 1) / τ : ℝ) : ℂ) hw)
    have hquad_mem :
        (((r / τ ^ 2 : ℝ) : ℂ)) • (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) w ∈ W := by
      rw [← collisionShiftCLM_quad_eq_rem hτ w]
      simpa only [shakhovModeOp_zero_apply] using hinv _ hdiff
    have hquad_eig :
        shakhovModeOp τ r 0
            ⟨(((r / τ ^ 2 : ℝ) : ℂ)) • (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) w,
              by rw [shakhovModeOp_zero_domain]; trivial⟩ =
          ((-1 / τ : ℝ) : ℂ) •
            ((((r / τ ^ 2 : ℝ) : ℂ)) • (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) w) := by
      have hdom :
          (⟨(((r / τ ^ 2 : ℝ) : ℂ)) • (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) w,
              by rw [shakhovModeOp_zero_domain]; trivial⟩ : (shakhovModeOp τ r 0).domain) =
            (((r / τ ^ 2 : ℝ) : ℂ)) •
              ⟨(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) w,
                by rw [shakhovModeOp_zero_domain]; trivial⟩ := Subtype.ext rfl
      rw [hdom, (shakhovModeOp τ r 0).map_smul,
        shakhovModeOp_zero_of_mem_orthogonal τ r (rem_mem_orthogonal_shakhovBasis w), smul_comm]
      congr 2; push_cast; ring
    have hquad0 := hno_fast _ hquad_mem hquad_eig
    have hrem0 : (1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) w = 0 :=
      (smul_eq_zero.mp hquad0).resolve_left
        (Complex.ofReal_ne_zero.mpr (div_ne_zero hr (pow_ne_zero 2 hτ)))
    have hw_eq : w = ∑ j : Fin 8, shakhovCoeff w j • shakhovBasis j := by
      rw [← projP5_add_projP8_eq_sum]
      simp only [sub_apply, one_apply_eq_self] at hrem0
      calc w = (projP5 w + projP8 w) + (w - projP5 w - projP8 w) := by abel
        _ = projP5 w + projP8 w := by rw [hrem0, add_zero]
    rw [hw_eq, hydroManifold_def]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨hle, fun hdim ↦ ?_⟩
  have : FiniteDimensional ℂ (hydroManifold (hydroEigenfunZero τ r)) :=
    finiteDimensional_hydroManifold _
  have hfinM : Module.finrank ℂ (hydroManifold (hydroEigenfunZero τ r)) = 8 := by
    rw [(hydroManifoldZero_momentEquiv τ r).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- Non-vacuous inhomogeneous instantiation ($\mathbf{k} \neq 0$): every shear eigenvalue
$\lambda$ yields two linearly independent eigenfunctions spanning a closed, two-dimensional,
`shakhovModeOp τ r k`-invariant shear submanifold with exact exponential modal evolution. -/
theorem exists_twoDim_shearSubmanifold {k : WaveVec} (hk : k ≠ 0) {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    {lam : ℂ} (hre : lam.re ≠ -(1 / τ))
    (hshear : sigmaShear ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) = 0) :
    ∃ fEig : Fin 2 → (shakhovModeOp τ r k).domain,
      (∀ i, shakhovModeOp τ r k (fEig i) = lam • (fEig i : VelHilbert)) ∧
      LinearIndependent ℂ (fun i ↦ (fEig i : VelHilbert)) ∧
      Module.finrank ℂ (hydroManifold fEig) = 2 ∧
      IsClosed (hydroManifold fEig : Set VelHilbert) ∧
      (∀ β₀ t, HasDerivAt (hydroState (fun _ ↦ lam) fEig β₀)
        (shakhovModeOp τ r k ⟨hydroState (fun _ ↦ lam) fEig β₀ t,
          hydroState_mem_domain _ fEig β₀ t⟩) t) := by
  have h2 := two_le_finrank_shakhovEigenspace_of_sigmaShear_eq_zero hk hτ r hre hshear
  have : FiniteDimensional ℂ (shakhovEigenspace τ r k lam) :=
    (shakhovEigenspaceEquiv hτ r k hre).finiteDimensional
  let b := Module.finBasis ℂ (shakhovEigenspace τ r k lam)
  let emb : Fin 2 ↪ Fin (Module.finrank ℂ (shakhovEigenspace τ r k lam)) :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt h2⟩,
      fun _ _ hij ↦ Fin.ext (by simpa using congr_arg Fin.val hij)⟩
  have hmem : ∀ i : Fin 2, ∃ hf : (b (emb i) : VelHilbert) ∈ (shakhovModeOp τ r k).domain,
      shakhovModeOp τ r k ⟨(b (emb i) : VelHilbert), hf⟩ = lam • (b (emb i) : VelHilbert) :=
    fun i ↦ (mem_shakhovEigenspace_iff τ r k lam _).mp (b (emb i)).2
  let fEig : Fin 2 → (shakhovModeOp τ r k).domain :=
    fun i ↦ ⟨(b (emb i) : VelHilbert), (hmem i).choose⟩
  have hlin : LinearIndependent ℂ (fun i : Fin 2 ↦ (fEig i : VelHilbert)) :=
    (b.linearIndependent.comp emb emb.injective).map'
      (shakhovEigenspace τ r k lam).subtype (Submodule.ker_subtype _)
  refine ⟨fEig, fun i ↦ (hmem i).choose_spec, hlin, ?_, isClosed_hydroManifold fEig, fun β₀ t ↦
    hasDerivAt_hydroState (fun _ ↦ lam) fEig (fun i ↦ (hmem i).choose_spec) β₀ t⟩
  rw [hydroManifold_def, finrank_span_eq_card hlin, Fintype.card_fin]

/-! ### 5. Section 5 Source Discrepancy Counterexamples -/

private lemma greenIntegralMatrix_zero_eq_smul_one {τ : ℝ} (hτ : τ ≠ 0) {z : ℂ} (hz : z.re ≠ 0) :
    greenIntegralMatrix 0 τ z = (-z)⁻¹ • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  have hz_ne : z ≠ 0 := fun h0 ↦ hz (by rw [h0, Complex.zero_re])
  have hres0 : ((Complex.I * (τ : ℂ)) • streamOp 0).IsResolventAt z
      (z⁻¹ • ContinuousLinearMap.id ℂ VelHilbert) := by
    refine ⟨fun _ ↦ by rw [LinearPMap.smul_domain, streamOp_zero_domain]; trivial, fun y ↦ ?_,
      fun x ↦ ?_⟩
    · change z • (z⁻¹ • y) - (Complex.I * (τ : ℂ)) • streamOp 0 _ = y
      rw [streamOp_zero_apply, smul_zero, sub_zero, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
    · change z⁻¹ • (z • (x : VelHilbert) - (Complex.I * (τ : ℂ)) • streamOp 0 _) = (x : VelHilbert)
      rw [streamOp_zero_apply, smul_zero, sub_zero, smul_smul, inv_mul_cancel₀ hz_ne, one_smul]
  rw [← greenS_eq_greenIntegralMatrix hτ 0 hz]
  ext n m
  rw [greenS_apply, LinearPMap.resolvent_eq_of_isResolventAt hres0]
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_neg_right, inner_smul_right,
    inner_shakhovBasis, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, inv_neg]
  by_cases h : n = m
  · subst h; simp
  · have h' : m ≠ n := Ne.symm h
    simp [h, h']

/-- Erratum counterexample for the eigenfunction moment conflation: for $r = 1/2 \neq 1$,
$\tau = 1$, $\mathbf{k} = 0$, $\lambda = -1/2$, and $\boldsymbol{\gamma} = \mathbf{e}_5$,
$\boldsymbol{\gamma} \in \ker(\mathbf{D}_r G_S(-\tau\lambda - 1) - \mathrm{Id})$ generates a
nonzero eigenfunction $\hat{f}_{\boldsymbol{\gamma}}$ whose moment vector
$\boldsymbol{\alpha} = \langle \mathbf{e}, \hat{f}_{\boldsymbol{\gamma}}\rangle_{\mathbf{v}} =
2 \mathbf{e}_5$ differs from $\boldsymbol{\gamma}$, so substituting $\boldsymbol{\alpha}$ into the
eigenfunction formula fails to recover $\hat{f}_{\boldsymbol{\gamma}}$. -/
theorem eigfun_alpha_vs_Dr_alpha_counterexample :
    let γ : Fin 8 → ℂ := Pi.single 5 1
    let lam : ℂ := -(1 / 2 : ℂ)
    let f : VelHilbert := shakhovEigenfun 0 1 lam γ
    (diagDr (1 / 2) * greenIntegralMatrix 0 1 (-(1 : ℂ) * lam - 1) - 1) *ᵥ γ = 0 ∧
      f ∈ shakhovEigenspace 1 (1 / 2) 0 lam ∧
      f ≠ 0 ∧
      shakhovCoeff f ≠ γ ∧
      shakhovEigenfun 0 1 lam (shakhovCoeff f) ≠ f := by
  intro γ lam f
  have hτ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hre : lam.re ≠ -(1 / (1 : ℝ)) := by
    simp only [lam, Complex.neg_re, one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat]
    norm_num
  have hz_eq : -(1 : ℂ) * lam - 1 = -(1 / 2 : ℂ) := by dsimp only [lam]; ring
  have hz : (-(1 : ℂ) * lam - 1).re ≠ 0 := by
    simpa only [Complex.ofReal_one] using neg_tau_mul_sub_one_re_ne_zero hτ hre
  have hG : greenIntegralMatrix 0 1 (-(1 : ℂ) * lam - 1) =
      (2 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
    rw [greenIntegralMatrix_zero_eq_smul_one hτ hz, hz_eq]
    congr 1; norm_num
  have hker : (diagDr (1 / 2) * greenIntegralMatrix 0 1 (-(1 : ℂ) * lam - 1) - 1) *ᵥ γ = 0 := by
    rw [hG]; ext j
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      diagDr_mulVec_apply]
    fin_cases j <;> simp [γ, diagDr_apply_same]
  have hcoeff : shakhovCoeff f = (2 : ℂ) • γ := by
    dsimp only [f]
    rw [shakhovCoeff_shakhovEigenfun hτ 0 hre γ, Complex.ofReal_one, hG, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hf_eig : f ∈ shakhovEigenspace 1 (1 / 2) 0 lam :=
    (mem_shakhovEigenspace_iff 1 (1 / 2) 0 lam f).mpr
      ⟨shakhovEigenfun_mem_domain hτ (1 / 2) 0 hre γ,
        (shakhovModeOp_shakhovEigenfun_iff hτ (1 / 2) 0 hre γ).mpr
          (by simpa only [Complex.ofReal_one] using hker)⟩
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have h5 := congr_fun hcoeff 5
    rw [hf0, shakhovCoeff_def, inner_zero_right] at h5
    simp [γ] at h5
  have hcoeff_ne : shakhovCoeff f ≠ γ := fun heq ↦ by
    have h5 := congr_fun (hcoeff.symm.trans heq) 5
    simp [γ] at h5
  have heig_ne : shakhovEigenfun 0 1 lam (shakhovCoeff f) ≠ f := fun heq ↦ by
    have h2f : shakhovEigenfun 0 1 lam (shakhovCoeff f) = (2 : ℂ) • f := by
      rw [hcoeff]; exact (shakhovEigenfunLinearMap 0 1 lam).map_smul (2 : ℂ) γ
    rw [h2f] at heq
    have hsub : ((2 : ℂ) - 1) • f = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact hf_ne (by simpa only [show (2 : ℂ) - 1 = 1 by norm_num, one_smul] using hsub)
  exact ⟨hker, hf_eig, hf_ne, hcoeff_ne, heig_ne⟩

/-- Erratum witness for the non-square moment matrix: omitting the second transverse shear
eigenvector per shear mode yields a rectangular $8 \times 6$ moment matrix $\mathbf{A}$, which
cannot admit a right inverse $\mathbf{B}$ satisfying $\mathbf{A} \mathbf{B} = \mathrm{Id}_8$. -/
theorem hydro_matrix_A_non_square_erratum (A : Matrix (Fin 8) (Fin 6) ℂ) :
    ¬ ∃ B : Matrix (Fin 6) (Fin 8) ℂ, A * B = 1 := by
  rintro ⟨B, hAB⟩
  have hsurj : Function.Surjective A.mulVecLin := fun v ↦
    ⟨B *ᵥ v, by
      change A *ᵥ (B *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_pi, Fintype.card_fin] at hle
  omega

/-- Erratum counterexample for the Gaussian weight in $G_S(z)$: the printed weight
$e^{-|\mathbf{v}|/2}$ disagrees with the normalized 3D Maxwellian
$(2\pi)^{-3/2} e^{-|\mathbf{v}|^2/2}$ at $\mathbf{v} = 0$, and the unnormalized exponent also
disagrees with $e^{-|\mathbf{v}|^2/2}$ at $\mathbf{v} = 2\mathbf{e}_1$. -/
theorem greenS_gaussian_exponent_typo_counterexample :
    Real.exp (-‖(0 : VelSpace)‖ / 2) ≠ gaussDensity3D (0 : VelSpace) ∧
      Real.exp (-‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ / 2) ≠
        Real.exp (-‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 / 2) := by
  constructor
  · rw [gaussDensity3D_def, norm_zero]
    simp only [neg_zero, zero_div, Real.exp_zero, zero_pow two_ne_zero, mul_one]
    have hlt : (2 * Real.pi) ^ (-(3 : ℝ) / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Real.two_le_pi]) (by norm_num)
    exact hlt.ne'
  · have hnorm : ‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.norm_eq]
      simp
    rw [hnorm]
    intro heq
    have hinj := Real.exp_injective heq
    norm_num at hinj

end Papers.arxiv_2305_06612

end
