module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldad Bettelheim, "Whitham Approach to
   Certain Large Fluctuation Problems in Statistical Mechanics", arXiv:2307.09030 (v1),
   https://arxiv.org/abs/2307.09030. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2307_09030.SteepestDescentWhitham
public import PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi

/-!
# Genus-$g$ Riemann Theta Solution of the Reduced Riemann–Hilbert Problem

This module formalizes Subsection 5.2 (*Solution of the Reduced Problem*, Eqs. 5.37–5.51 and
Fig. `cycles`) of Eldad Bettelheim, *Whitham Approach to Certain Large Fluctuation Problems in
Statistical Mechanics* (`arXiv:2307.09030v1`), built on the canonical genus-$g$ Siegel upper
half-space and Riemann theta series in
`PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi`:

1. **Genus-$g$ Riemann Theta Function in Paper Normalization (Eqs. 5.37–5.42)**:
   On the hyperelliptic spectral curve $R_{2g+2}(k) = \prod_{j=1}^{2(g+1)} \sqrt{k - \lambda_j}$
   with $a$-normalized holomorphic differentials $\oint_{a_j} \omega_i = 2\pi i \delta_{ij}$ and
   $b$-period matrix $B = 2\pi i \Omega$ ($\Omega \in \mathfrak{H}_g$, i.e.
   `Matrix.IsSiegelUpperHalf Ω`), we define the paper's Riemann theta function
   $$\theta(\mathbf{A}) = \sum_{\mathbf{m} \in \mathbb{Z}^g}
     \exp\!\left(\frac{1}{2}\, \mathbf{m}^T B \mathbf{m} + \mathbf{m}^T \mathbf{A}\right)
     = \theta_{\mathrm{Riemann}}\!\left(\frac{\mathbf{A}}{2\pi i}, \Omega\right),$$
   prove its lattice series expansion (`thetaPaper_eq_tsum`), non-vanishing at the Siegel
   basepoint $\Omega = i I_g$ (`thetaPaper_I_smul_one_zero_ne_zero`), $2\pi i \mathbb{Z}^g$
   periodicity (`thetaPaper_add_twoPiI_int`), $B$-period quasi-periodicity
   (`thetaPaper_add_periodB`), and genus-$0$ constant value $\theta \equiv 1$
   (`thetaPaper_zero_eq_one`).
2. **Spinor Fourth-Root Factor, Reduced Parametrix $M_\pm$, and Jump Laws (Eqs. 5.15, 5.43–5.44)**:
   We formalize the matrix transformation $M_\pm = G_\pm \mathrm{diag}(k, 1)$ (Eq. 5.43), the
   Szegő/spinor fourth-root factor `spinorGamma`, `spinorAlpha γ = (γ + γ⁻¹) / 2`,
   `spinorBeta γ = (γ - γ⁻¹) / (2i)`, and the cut-boundary limit `spinor_fourthRoot_cut_jump`.
   Incorporating the spinor matrix and removing the spurious $-V$ from the row-1 theta
   denominators yields the repaired $2 \times 2$ Baker–Akhiezer matrix `finiteGapM`, for which we
   prove $a$-cycle invariance (`finiteGapM_aCycle_invariant`), full $2 \times 2$ matrix $b$-cycle
   invariance (`finiteGapM_bCycle_invariant`), and the exact Section 5.1 determinant-$1$ branch-cut
   jump `finiteGapM_sheet_swap_jump` with `sdCutJump h₀` (Eq. 5.15), alongside the literal printed
   formula `finiteGapMPrinted` (Eq. 5.44).
3. **Asymptotic Extraction and Finite-Gap Oscillatory Solutions $(q, p)$ (Eqs. 4.9, 5.45–5.51)**:
   Substituting the large-$k$ expansion `W x k = 1 + k⁻¹ Ψ₁ + k⁻¹ E k` with
   `diagExpSigmaZ (-i k x / 2)` into the spatial Lax ODE (Eq. 4.9), we prove
   `lax_asymptotic_psi1_matching` ($\frac{i}{2}[\sigma_z, \Psi_1] = U(0)$, hence
   $(\Psi_1)_{12} = i p / 8$, $(\Psi_1)_{21} = i q$), accompanied by the exact rational 1-soliton
   Darboux witness `lax_asymptotic_psi1_matching_witness`. We define the finite-gap oscillatory
   fields `finiteGapQ` and `finiteGapP` (Eqs. 5.50–5.51, with corrected $+\omega_0 dt$ sign in
   $p$), verify the genus-$0$ Abelian asymptotics (`genusZero_dOmega_primitives_identity`,
   `genusZero_omegat_asymptotic`, `genusZero_omegaN_identity`), prove Cole–Hopf recovery
   (`finiteGap_genusZero_recovers_coleHopf`, `genusZero_hj_phase_connection`), and construct
   counterexamples to the printed Section 5.2 discrepancies.

## Main declarations

* `Papers.«arxiv-2307.09030».spectralR2g2`, `Papers.«arxiv-2307.09030».periodMatrixB`,
  `Papers.«arxiv-2307.09030».thetaPaper`: spectral curve product and genus-$g$ Riemann theta
  function in the paper's $2\pi i$ normalization.
* `Papers.«arxiv-2307.09030».spinorAlpha`, `Papers.«arxiv-2307.09030».spinorBeta`,
  `Papers.«arxiv-2307.09030».spinorGamma`,
  `Papers.«arxiv-2307.09030».spinorAlpha_neg_I_mul`,
  `Papers.«arxiv-2307.09030».spinorBeta_neg_I_mul`,
  `Papers.«arxiv-2307.09030».spinorAlpha_sq_add_spinorBeta_sq`,
  `Papers.«arxiv-2307.09030».spinor_fourthRoot_cut_jump`: Szegő/spinor fourth-root factor and
  cut-boundary limit laws.
* `Papers.«arxiv-2307.09030».toParametrixM`, `Papers.«arxiv-2307.09030».finiteGapM`,
  `Papers.«arxiv-2307.09030».finiteGapMPrinted`,
  `Papers.«arxiv-2307.09030».finiteGapM_aCycle_invariant`,
  `Papers.«arxiv-2307.09030».finiteGapM_bCycle_invariant`,
  `Papers.«arxiv-2307.09030».finiteGapM_sheet_swap_jump`: Baker–Akhiezer matrix $M_\pm$, full
  $2 \times 2$ cycle monodromy, and determinant-$1$ cut jump identity.
* `Papers.«arxiv-2307.09030».lax_asymptotic_psi1_matching`,
  `Papers.«arxiv-2307.09030».lax_asymptotic_psi1_matching_witness`,
  `Papers.«arxiv-2307.09030».finiteGapQ`, `Papers.«arxiv-2307.09030».finiteGapP`,
  `Papers.«arxiv-2307.09030».genusZeroOmega0`,
  `Papers.«arxiv-2307.09030».genusZero_omegat_asymptotic`,
  `Papers.«arxiv-2307.09030».finiteGap_genusZero_recovers_coleHopf`,
  `Papers.«arxiv-2307.09030».printed_eq5_44_finiteGapM_counterexample`,
  `Papers.«arxiv-2307.09030».printed_eq5_45_49_asymptotic_counterexample`,
  `Papers.«arxiv-2307.09030».printed_eq5_44_48_psi1_and_sign_counterexample`,
  `Papers.«arxiv-2307.09030».printed_eq5_45_omega0_normalization_counterexample`: finite-gap
  Lax extraction, oscillatory NLS fields, genus-$0$ Cole–Hopf recovery, and counterexamples.

## Source correspondence

* `WhithamArxiv2.tex` (`arXiv:2307.09030v1`):
  * Eqs. `(5.37)`–`(5.42)` & Fig. `cycles`: `spectralR2g2`, `periodMatrixB`, `thetaPaper`,
    `thetaPaper_eq_tsum`, `thetaPaper_add_twoPiI_int`, `thetaPaper_add_periodB`.
  * Eqs. `(5.15)`, `(5.43)`–`(5.44)`: `toParametrixM`, `toParametrixM_jump`, `spinorAlpha`,
    `spinorBeta`, `spinorGamma`, `spinor_fourthRoot_cut_jump`, `finiteGapM`, `finiteGapMPrinted`,
    `finiteGapM_aCycle_invariant`, `finiteGapM_bCycle_invariant`, `finiteGapM_sheet_swap_jump`.
  * Eqs. `(4.9)`, `(5.45)`–`(5.51)` & genus-$0$ paragraph (lines 590–616):
    `lax_asymptotic_psi1_matching`, `lax_asymptotic_psi1_matching_witness`, `finiteGapQ`,
    `finiteGapP`, `genusZeroOmega0`, `genusZero_omegat_asymptotic`,
    `finiteGap_genusZero_recovers_coleHopf`, `printed_eq5_44_finiteGapM_counterexample`,
    `printed_eq5_45_49_asymptotic_counterexample`, `printed_eq5_44_48_psi1_and_sign_counterexample`,
    `printed_eq5_45_omega0_normalization_counterexample`.

## Formalization Notes

* In Eq. `(5.44)` (`WhithamArxiv2.tex:581–583`), the printed matrix $M_\pm$ omits the
  Szegő/spinor fourth-root factor (leading to a $\det = -1$ sheet-swap matrix instead of Eq.
  `(5.15)`'s `sdCutJump h₀` of $\det = +1$) and places $-V$ in both numerator and denominator of
  row 1 (leaving an uncancelled $e^{-\mathbf{m}\cdot\mathbf{V}}$ factor under $b$-cycle shifts;
  witnessed by `printed_eq5_44_finiteGapM_counterexample`).
* In Eqs. `(\ref{MplusExpansion})` / `(5.45)` and `(5.49)` (`WhithamArxiv2.tex:591, 604`), the
  off-diagonal scalar phase $e^{i x k - t k^2}$ gives $\partial_x E \, E^{-1} = i k I_2 \neq U(k)$
  rather than $\mathrm{diag}(e^{-i k x/2}, e^{i k x/2})$, and Eq. `(5.49)` drops the factor $i$
  in $(\Psi_1)_{12} = i p / 8$, $(\Psi_1)_{21} = i q$
  (`printed_eq5_45_49_asymptotic_counterexample`).
* In Eqs. `(\ref{Psi1})` / `(5.46)`, `(5.49)`, and `(\ref{pNLSoscill})` / `(5.51)` (lines 593,
  604, 610), the exponential factor in $(\Psi_1)_{12}$ and $p$ is printed with
  $e^{-\int i k_0 dx - \omega_0 dt}$ instead of $e^{-\int i k_0 dx + \omega_0 dt}$ (needed so
  $q p = -2\rho$ is phase-free in genus $0$ and matches $p = -2\rho e^{S/2}$), and
  $(\Psi_1)_{12} = -p / 8$ paired with $(\Psi_1)_{12} = \rho_0 \cdots$ yields $p = -2\rho_0 \cdots$
  rather than $\rho_0$ (`printed_eq5_44_48_psi1_and_sign_counterexample`).
* In Eq. `(\ref{LArgeOmegaXP})` / `(5.47)` (line 599) and line 615, $\Omega_t(z) = \pm(2 z^2 -
  \omega_0) + O(1/z)$ uses $4\Omega_t(z)$ relative to $d\Omega_t / dz \sim \pm z$ in Eq. `(5.34)`
  while line 615 reports $\omega_0 = 2\rho - v^2/4$ (whereas $4\Omega_t$ gives $O(1)$ constant
  $\rho - v^2/2$ and the genus-$0$ Cole–Hopf rate $-\partial_t(-S/2)$ is $\rho/2 - v^2/4$;
  `printed_eq5_45_omega0_normalization_counterexample`).
-/

public section

namespace Papers.arxiv_2307_09030

open AlgebraicGeometry
open scoped BigOperators Matrix Topology

/-! ### Genus-`g` Riemann Theta Function in Paper Normalization -/

section PaperTheta

/-- Hyperelliptic spectral curve product `R_{2g+2}(k) = ∏ j : Fin (2 * (g + 1)), √(k - λ_j)`
from Eq. `(5.37)`. -/
noncomputable def spectralR2g2 (g : ℕ) (lam : Fin (2 * (g + 1)) → ℂ) (k : ℂ) : ℂ :=
  ∏ j : Fin (2 * (g + 1)), Complex.sqrt (k - lam j)

/-- Paper `b`-period matrix `B = (2π i) • Ω` associated with a normalized Siegel period matrix
`Ω : Matrix (Fin g) (Fin g) ℂ` (`∮_{a_j} ω_i = 2π i δ_{ij}` in Eq. `(5.38)`,
`B_{ij} = ∮_{b_j} ω_i` in Eq. `(5.40)`). -/
noncomputable def periodMatrixB (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) • Ω

/-- Unfolding identity for `periodMatrixB`. -/
theorem periodMatrixB_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    periodMatrixB g Ω = (2 * (Real.pi : ℂ) * Complex.I) • Ω := (rfl)

/-- Paper Riemann theta function `θ(A) = θ_Riemann(A / (2π i), Ω)` from Eq. `(5.41)`, built
directly on `AlgebraicGeometry.riemannTheta`. -/
noncomputable def thetaPaper (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Fin g → ℂ) : ℂ :=
  riemannTheta g Ω (fun i ↦ A i / (2 * (Real.pi : ℂ) * Complex.I))

/-- Unfolding identity for `thetaPaper`. -/
theorem thetaPaper_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Fin g → ℂ) :
    thetaPaper g Ω A = riemannTheta g Ω (fun i ↦ A i / (2 * (Real.pi : ℂ) * Complex.I)) := (rfl)

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma quad_periodB_eq (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) :
    (1 / 2 : ℂ) * quadOmega g (periodMatrixB g Ω) v =
      (Real.pi : ℂ) * Complex.I * quadOmega g Ω v := by
  simp only [periodMatrixB_def, quadOmega_apply, bilinOmega_apply, complexDot_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma two_pi_I_dot_div (g : ℕ) (v A : Fin g → ℂ) :
    2 * (Real.pi : ℂ) * Complex.I *
        complexDot g v (fun i ↦ A i / (2 * (Real.pi : ℂ) * Complex.I)) =
      complexDot g v A := by
  simp only [complexDot_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [two_pi_I_ne_zero]

/-- Exact agreement between `thetaPaper g Ω A` and the paper's lattice series
`∑' m : Fin g → ℤ, exp((1/2) m^T B m + m^T A)` where `B = periodMatrixB g Ω` (Eq. `5.41`). -/
theorem thetaPaper_eq_tsum (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Fin g → ℂ) :
    thetaPaper g Ω A =
      ∑' m : Fin g → ℤ,
        Complex.exp
          ((1 / 2 : ℂ) * quadOmega g (periodMatrixB g Ω) (fun i ↦ (m i : ℂ)) +
            complexDot g (fun i ↦ (m i : ℂ)) A) := by
  rw [thetaPaper_def, riemannTheta_def]
  congr 1; ext m
  rw [riemannThetaTerm_apply, quad_periodB_eq, two_pi_I_dot_div]

/-- `a`-cycle periodicity of `thetaPaper`: shifting `A` by `2π i n` (`n ∈ ℤ^g`) leaves `θ(A)`
unchanged, for any `Ω ∈ SiegelUpperHalfSpace (Fin g)`. -/
theorem thetaPaper_add_twoPiI_int (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (A : Fin g → ℂ) (n : Fin g → ℤ) :
    thetaPaper g Ω (fun i ↦ A i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) =
      thetaPaper g Ω A := by
  have hfund := (isFundamentalTheta_iff g Ω (riemannTheta g Ω)).mp
    (isFundamentalTheta_riemannTheta g hΩ)
    (fun i ↦ A i / (2 * (Real.pi : ℂ) * Complex.I)) 0 n
  have harg :
      (fun i ↦ (A i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) /
          (2 * (Real.pi : ℂ) * Complex.I)) =
        (fun i ↦ A i / (2 * (Real.pi : ℂ) * Complex.I)) +
          latticePoint g Ω (fun _ : Fin g ↦ (0 : ℂ)) (fun i ↦ (n i : ℂ)) := by
    ext i; simp only [latticePoint_apply, Pi.add_apply]
    rw [show (fun _ : Fin g ↦ (0 : ℂ)) = 0 from rfl, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    field_simp [two_pi_I_ne_zero]
  rw [thetaPaper_def, thetaPaper_def, harg]
  have h0 : (fun i : Fin g ↦ ((0 : Fin g → ℤ) i : ℂ)) = fun _ ↦ (0 : ℂ) := by ext i; simp
  rw [h0] at hfund
  have hquad0 : quadOmega g Ω (fun _ : Fin g ↦ (0 : ℂ)) = 0 := by
    simp [quadOmega_apply, bilinOmega_apply, complexDot_apply]
  have hdot0 : complexDot g (fun _ : Fin g ↦ (0 : ℂ))
      (fun i ↦ A i / (2 * (Real.pi : ℂ) * Complex.I)) = 0 := by
    simp [complexDot_apply]
  rw [hfund, hquad0, hdot0]; simp

/-- `b`-cycle quasi-periodicity of `thetaPaper`: for `Ω ∈ SiegelUpperHalfSpace (Fin g)` and
`m, n ∈ ℤ^g`, shifting `A` by `B m + 2π i n` multiplies `θ(A)` by
`exp(-(1/2) m^T B m - m^T A)`. -/
theorem thetaPaper_add_periodB (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (A : Fin g → ℂ) (m n : Fin g → ℤ) :
    thetaPaper g Ω
        (A + (periodMatrixB g Ω).mulVec (fun i ↦ (m i : ℂ)) +
          fun i ↦ 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) =
      Complex.exp
        (-(1 / 2 : ℂ) * quadOmega g (periodMatrixB g Ω) (fun i ↦ (m i : ℂ)) -
          complexDot g (fun i ↦ (m i : ℂ)) A) *
        thetaPaper g Ω A := by
  have hfund := (isFundamentalTheta_iff g Ω (riemannTheta g Ω)).mp
    (isFundamentalTheta_riemannTheta g hΩ)
    (fun i ↦ A i / (2 * (Real.pi : ℂ) * Complex.I)) m n
  have harg :
      (fun i ↦ (A + (periodMatrixB g Ω).mulVec (fun j ↦ (m j : ℂ)) +
          fun j ↦ 2 * (Real.pi : ℂ) * Complex.I * (n j : ℂ)) i /
          (2 * (Real.pi : ℂ) * Complex.I)) =
        (fun i ↦ A i / (2 * (Real.pi : ℂ) * Complex.I)) +
          latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) := by
    ext i
    simp only [periodMatrixB_def, Matrix.smul_mulVec, latticePoint_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp [two_pi_I_ne_zero]; ring
  rw [thetaPaper_def, thetaPaper_def, harg, hfund]; congr 2
  linear_combination quad_periodB_eq g Ω (fun i ↦ (m i : ℂ)) -
    two_pi_I_dot_div g (fun i ↦ (m i : ℂ)) A

/-- Genus-`0` degeneration of the Riemann theta function: for `g = 0`, `θ(A) = 1` identically. -/
theorem thetaPaper_zero_eq_one (Ω : Matrix (Fin 0) (Fin 0) ℂ) (A : Fin 0 → ℂ) :
    thetaPaper 0 Ω A = 1 := by
  rw [thetaPaper_def, riemannTheta_def, tsum_fintype]
  have huniv : (Finset.univ : Finset (Fin 0 → ℤ)) = {0} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    exact Fin.elim0 i
  rw [huniv, Finset.sum_singleton, riemannThetaTerm_apply]
  simp [quadOmega_apply, bilinOmega_apply, complexDot_apply]

/-- Genuine Siegel upper half-space non-vacuity witness: for every genus `g`, `i • 1` belongs to
the Siegel upper half-space and `thetaPaper g (i • 1) 0 ≠ 0`. -/
theorem thetaPaper_I_smul_one_zero_ne_zero (g : ℕ) :
    Matrix.IsSiegelUpperHalf (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) ∧
      thetaPaper g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 ≠ 0 := by
  refine ⟨Matrix.IsSiegelUpperHalf.I_smul_one, ?_⟩
  rw [thetaPaper_def]
  have h0 : (fun i : Fin g ↦ (0 : Fin g → ℂ) i / (2 * (Real.pi : ℂ) * Complex.I)) = 0 := by
    ext i; simp
  rw [h0]
  exact riemannTheta_I_smul_one_zero_ne_zero g

end PaperTheta

/-! ### Spinor Fourth-Root Factor, Reduced Parametrix `M_±`, and Jump Laws -/

section ReducedParametrix

/-- Change of variables `M_± = G_± diag(k, 1)` from Eq. `(5.43)`. -/
noncomputable def toParametrixM (k : ℂ) (Gpm : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Gpm * Matrix.matrixTwo k 0 0 1

/-- For `k ≠ 0`, `M_± = G_± diag(k, 1)` transforms right-multiplicative Riemann–Hilbert jumps
`G_- = G_+ J` into `M_- = M_+ (diag(k⁻¹, 1) J diag(k, 1))`. -/
theorem toParametrixM_jump (k : ℂ) (hk : k ≠ 0) (G_plus G_minus J : Matrix (Fin 2) (Fin 2) ℂ)
    (hjump : G_minus = G_plus * J) :
    toParametrixM k G_minus =
      toParametrixM k G_plus * (Matrix.matrixTwo k⁻¹ 0 0 1 * J * Matrix.matrixTwo k 0 0 1) := by
  have hinv : Matrix.matrixTwo k 0 0 1 * Matrix.matrixTwo k⁻¹ 0 0 1 = 1 := by
    rw [Matrix.matrixTwo_mul, ← Matrix.matrixTwo_one, Matrix.matrixTwo_inj]
    refine ⟨?_, by ring, by ring, by ring⟩
    rw [mul_inv_cancel₀ hk, mul_zero, add_zero]
  simp only [toParametrixM, hjump]
  calc
    G_plus * J * Matrix.matrixTwo k 0 0 1
      = G_plus * (1 * J) * Matrix.matrixTwo k 0 0 1 := by rw [Matrix.one_mul]
    _ = G_plus * ((Matrix.matrixTwo k 0 0 1 * Matrix.matrixTwo k⁻¹ 0 0 1) * J) *
          Matrix.matrixTwo k 0 0 1 := by rw [hinv]
    _ = G_plus * Matrix.matrixTwo k 0 0 1 *
          (Matrix.matrixTwo k⁻¹ 0 0 1 * J * Matrix.matrixTwo k 0 0 1) := by
          simp only [Matrix.mul_assoc]

/-- Even Szegő/spinor matrix coefficient `α(γ) = (γ + γ⁻¹) / 2` used to match the `det = +1`
off-diagonal jump matrix across `[λ_{2j+1}, λ_{2j+2}]` (Eqs. `5.15` & `5.44`). -/
noncomputable def spinorAlpha (γ : ℂ) : ℂ :=
  (γ + γ⁻¹) / 2

/-- Unfolding identity for `spinorAlpha`. -/
theorem spinorAlpha_def (γ : ℂ) : spinorAlpha γ = (γ + γ⁻¹) / 2 := (rfl)

/-- Odd Szegő/spinor matrix coefficient `β(γ) = (γ - γ⁻¹) / (2i)` used to match the `det = +1`
off-diagonal jump matrix across `[λ_{2j+1}, λ_{2j+2}]` (Eqs. `5.15` & `5.44`). -/
noncomputable def spinorBeta (γ : ℂ) : ℂ :=
  (γ - γ⁻¹) / (2 * Complex.I)

/-- Unfolding identity for `spinorBeta`. -/
theorem spinorBeta_def (γ : ℂ) : spinorBeta γ = (γ - γ⁻¹) / (2 * Complex.I) := (rfl)

@[simp] theorem spinorAlpha_one : spinorAlpha 1 = 1 := by simp [spinorAlpha_def]

@[simp] theorem spinorBeta_one : spinorBeta 1 = 0 := by simp [spinorBeta_def]

/-- Genus-`g` Szegő/spinor fourth-root product
`γ(k) = ∏ j : Fin (g + 1), ((k - λ_{2j+1}) / (k - λ_{2j}))^(1/4)` attached to the cuts
`[λ_{2j}, λ_{2j+1}]` of the spectral curve `R_{2g+2}` (Eq. `5.37`). -/
noncomputable def spinorGamma (g : ℕ) (lam : Fin (2 * (g + 1)) → ℂ) (k : ℂ) : ℂ :=
  ∏ j : Fin (g + 1),
    ((k - lam ⟨2 * j.1 + 1, by omega⟩) / (k - lam ⟨2 * j.1, by omega⟩)) ^ (1 / 4 : ℂ)

/-- Unfolding identity for `spinorGamma`. -/
theorem spinorGamma_def (g : ℕ) (lam : Fin (2 * (g + 1)) → ℂ) (k : ℂ) :
    spinorGamma g lam k =
      ∏ j : Fin (g + 1),
        ((k - lam ⟨2 * j.1 + 1, by omega⟩) / (k - lam ⟨2 * j.1, by omega⟩)) ^ (1 / 4 : ℂ) :=
  (rfl)

/-- Spinor monodromy across a cut: replacing `γ` by `-i γ` maps `spinorAlpha` to `spinorBeta`. -/
theorem spinorAlpha_neg_I_mul {γ : ℂ} (hγ : γ ≠ 0) :
    spinorAlpha (-Complex.I * γ) = spinorBeta γ := by
  have hinv : (-Complex.I * γ)⁻¹ = Complex.I * γ⁻¹ := by
    rw [mul_inv]
    have hIinv : (-Complex.I)⁻¹ = Complex.I := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
    rw [hIinv]
  rw [spinorAlpha_def, spinorBeta_def, hinv]
  field_simp [Complex.I_ne_zero, hγ]
  rw [Complex.I_sq]
  ring

/-- Spinor monodromy across a cut: replacing `γ` by `-i γ` maps `spinorBeta` to `-spinorAlpha`. -/
theorem spinorBeta_neg_I_mul {γ : ℂ} (hγ : γ ≠ 0) :
    spinorBeta (-Complex.I * γ) = -spinorAlpha γ := by
  have hinv : (-Complex.I * γ)⁻¹ = Complex.I * γ⁻¹ := by
    rw [mul_inv]
    have hIinv : (-Complex.I)⁻¹ = Complex.I := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
    rw [hIinv]
  rw [spinorBeta_def, spinorAlpha_def, hinv]
  field_simp [Complex.I_ne_zero]
  ring

/-- Unimodularity identity `α(γ)^2 + β(γ)^2 = 1` for the Szegő/spinor coefficients whenever
`γ ≠ 0`. -/
theorem spinorAlpha_sq_add_spinorBeta_sq {γ : ℂ} (hγ : γ ≠ 0) :
    spinorAlpha γ ^ 2 + spinorBeta γ ^ 2 = 1 := by
  rw [spinorAlpha_def, spinorBeta_def]
  field_simp [hγ, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

private lemma fourthRoot_cut_side_limit {a x b : ℝ} (hax : a < x) (hxb : x < b) (c : ℂ)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        (((x : ℂ) + c + (σ : ℂ) * Complex.I * (ε : ℂ) - ((b : ℂ) + c)) /
          ((x : ℂ) + c + (σ : ℂ) * Complex.I * (ε : ℂ) - ((a : ℂ) + c))) ^ (1 / 4 : ℂ))
      (𝓝[>] 0)
      (𝓝 (Complex.exp (((Real.log ((b - x) / (x - a)) : ℂ) +
        (σ : ℂ) * (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ)))) := by
  have hr_pos : 0 < (b - x) / (x - a) := div_pos (sub_pos.mpr hxb) (sub_pos.mpr hax)
  have hba_pos : 0 < b - a := sub_pos.mpr (lt_trans hax hxb)
  have hxa_pos : 0 < x - a := sub_pos.mpr hax
  let r : ℝ := (b - x) / (x - a)
  let w : ℝ → ℂ := fun ε ↦
    (((x : ℂ) + c + (σ : ℂ) * Complex.I * (ε : ℂ) - ((b : ℂ) + c)) /
      ((x : ℂ) + c + (σ : ℂ) * Complex.I * (ε : ℂ) - ((a : ℂ) + c)))
  let u : ℝ → ℂ := fun ε ↦ -w ε
  have hw_eq : ∀ ε : ℝ, w ε =
      (((x - b : ℝ) : ℂ) + (σ : ℂ) * Complex.I * (ε : ℂ)) /
        (((x - a : ℝ) : ℂ) + (σ : ℂ) * Complex.I * (ε : ℂ)) := by
    intro ε; dsimp [w]; push_cast; ring_nf
  have hu_eq : ∀ ε : ℝ, u ε =
      (((b - x : ℝ) : ℂ) - (σ : ℂ) * Complex.I * (ε : ℂ)) /
        (((x - a : ℝ) : ℂ) + (σ : ℂ) * Complex.I * (ε : ℂ)) := by
    intro ε; dsimp [u]; rw [hw_eq]; push_cast; ring
  have hden_ne : ∀ ε : ℝ, (((x - a : ℝ) : ℂ) + (σ : ℂ) * Complex.I * (ε : ℂ)) ≠ 0 := by
    intro ε h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hw_ne : ∀ ε : ℝ, w ε ≠ 0 := by
    intro ε; rw [hw_eq]; refine div_ne_zero ?_ (hden_ne ε)
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hu_im : ∀ ε : ℝ, (u ε).im =
      -(σ * ε * (b - a)) / Complex.normSq (((x - a : ℝ) : ℂ) + (σ : ℂ) * Complex.I * (ε : ℂ)) := by
    intro ε; rw [hu_eq, Complex.div_im]; simp only [Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.I_im,
      Complex.ofReal_im, mul_one, sub_self, Complex.sub_im, Complex.add_im, Complex.mul_im,
      zero_add, zero_sub]; rw [← sub_div]; congr 1; ring
  have hofReal0 : Filter.Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have hu_lim : Filter.Tendsto u (𝓝[>] 0) (𝓝 (r : ℂ)) := by
    have hnum : Filter.Tendsto (fun ε : ℝ ↦ ((b - x : ℝ) : ℂ) - (σ : ℂ) * Complex.I * (ε : ℂ))
        (𝓝 0) (𝓝 ((b - x : ℝ) : ℂ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hofReal0)
    have hden : Filter.Tendsto (fun ε : ℝ ↦ ((x - a : ℝ) : ℂ) + (σ : ℂ) * Complex.I * (ε : ℂ))
        (𝓝 0) (𝓝 ((x - a : ℝ) : ℂ)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hofReal0)
    have hdiv := hnum.div hden (Complex.ofReal_ne_zero.mpr hxa_pos.ne')
    rw [Complex.ofReal_div]
    exact (hdiv.mono_left nhdsWithin_le_nhds).congr fun ε ↦ by rw [Pi.div_apply, ← hu_eq ε]
  have huarg : Filter.Tendsto (fun ε : ℝ ↦ (u ε).arg) (𝓝[>] 0) (𝓝 0) := by
    have hr_slit : (r : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hr_pos))
    have ht := (Complex.continuousAt_arg hr_slit).tendsto.comp hu_lim
    rwa [Complex.arg_ofReal_of_nonneg hr_pos.le] at ht
  have harg_lim : Filter.Tendsto (fun ε : ℝ ↦ (w ε).arg) (𝓝[>] 0) (𝓝 (σ * Real.pi)) := by
    rcases hσ with rfl | rfl
    · have hev : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), (u ε).arg + Real.pi = (w ε).arg := by
        refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
        have him : (u ε).im < 0 := by
          rw [hu_im]; exact div_neg_of_neg_of_pos (by nlinarith [Set.mem_Ioi.mp hε])
            (Complex.normSq_pos.mpr (hden_ne ε))
        rw [show w ε = -(u ε) by dsimp [u]; ring]
        exact (Complex.arg_neg_eq_arg_add_pi_of_im_neg him).symm
      simpa using (huarg.add tendsto_const_nhds).congr' hev
    · have hev : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), (u ε).arg - Real.pi = (w ε).arg := by
        refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
        have him : 0 < (u ε).im := by
          rw [hu_im]; exact div_pos (by nlinarith [Set.mem_Ioi.mp hε])
            (Complex.normSq_pos.mpr (hden_ne ε))
        rw [show w ε = -(u ε) by dsimp [u]; ring]
        exact (Complex.arg_neg_eq_arg_sub_pi_of_im_pos him).symm
      simpa using (huarg.sub tendsto_const_nhds).congr' hev
  have hnorm_lim : Filter.Tendsto (fun ε : ℝ ↦ ‖w ε‖) (𝓝[>] 0) (𝓝 r) := by
    have hnorm := hu_lim.norm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at hnorm
    exact hnorm.congr fun ε ↦ by dsimp [u]; rw [norm_neg]
  have hlog_lim : Filter.Tendsto (fun ε : ℝ ↦ Complex.log (w ε))
      (𝓝[>] 0) (𝓝 ((Real.log r : ℂ) + (σ : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
    have hcre := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_log hr_pos.ne').tendsto.comp hnorm_lim)
    have hcim := (Complex.continuous_ofReal.continuousAt.tendsto.comp harg_lim).mul
      (tendsto_const_nhds (x := Complex.I))
    rw [Complex.ofReal_mul] at hcim
    refine (hcre.add hcim).congr fun ε ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Complex.log_re (w ε), ← Complex.log_im (w ε), Complex.re_add_im]
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp
    (hlog_lim.mul (tendsto_const_nhds (x := (1 / 4 : ℂ))))
  refine hexp.congr fun ε ↦ ?_
  dsimp only [Function.comp_apply, w]
  rw [Complex.cpow_def_of_ne_zero (hw_ne ε)]

/-- Cut-boundary limit of the fourth-root spinor factor `((z - (b + c)) / (z - (a + c)))^(1/4)`:
for real `a < x < b` and complex shift `c` (such as `c = i v / 2`), the upper limit `ε → 0⁺` along
`x + c + i ε` exists and is `γ₀ ≠ 0`, while the lower limit along `x + c - i ε` equals `-i γ₀`. -/
theorem spinor_fourthRoot_cut_jump {a x b : ℝ} (hax : a < x) (hxb : x < b) (c : ℂ) :
    let γFun : ℂ → ℂ := fun z ↦ ((z - ((b : ℂ) + c)) / (z - ((a : ℂ) + c))) ^ (1 / 4 : ℂ)
    ∃ γ₀ : ℂ, γ₀ ≠ 0 ∧
      Filter.Tendsto (fun ε : ℝ ↦ γFun ((x : ℂ) + c + Complex.I * (ε : ℂ)))
        (𝓝[>] 0) (𝓝 γ₀) ∧
      Filter.Tendsto (fun ε : ℝ ↦ γFun ((x : ℂ) + c - Complex.I * (ε : ℂ)))
        (𝓝[>] 0) (𝓝 (-Complex.I * γ₀)) := by
  intro γFun
  let r : ℝ := (b - x) / (x - a)
  let γ₀ : ℂ := Complex.exp (((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ))
  refine ⟨γ₀, Complex.exp_ne_zero _, ?_, ?_⟩
  · simpa [γFun, γ₀, r] using fourthRoot_cut_side_limit hax hxb c 1 (Or.inl rfl)
  · have hlim := fourthRoot_cut_side_limit hax hxb c (-1) (Or.inr rfl)
    have hexp_rot : Complex.exp (-((Real.pi : ℂ) / 2) * Complex.I) = -Complex.I := by
      rw [show -((Real.pi : ℂ) / 2) * Complex.I = (-(Real.pi : ℂ) / 2) * Complex.I by ring,
        Complex.exp_mul_I, show -(Real.pi : ℂ) / 2 = -((Real.pi : ℂ) / 2) by ring,
        Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      ring
    have hval : Complex.exp (((Real.log r : ℂ) + ((-1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I) *
        (1 / 4 : ℂ)) = -Complex.I * γ₀ := by
      rw [show ((Real.log r : ℂ) + ((-1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ) =
          (-((Real.pi : ℂ) / 2) * Complex.I) +
            ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ) by push_cast; ring,
        Complex.exp_add, hexp_rot]
    dsimp only [r] at hval
    rw [hval] at hlim
    refine hlim.congr fun ε ↦ ?_
    dsimp only [γFun]
    congr 2 <;> push_cast <;> ring

/-- Repaired Baker–Akhiezer `2 × 2` matrix `M_±` built from genus-`g` Riemann theta functions
and the Szegő/spinor factor `(spinorAlpha γ, spinorBeta γ)` (Eqs. `5.15` & `5.44`): relative to
the literal printed Eq. `(5.44)`, the spurious `-V` is removed from the row-1 theta denominator
`θ (A_upper + D)` / `θ (A_lower + D)` and the row-1 prefactor `θ D` restores `b`-cycle
invariance across both rows, while `(spinorAlpha γ, spinorBeta γ)` produces the `det = +1` cut
jump `sdCutJump h₀`. -/
noncomputable def finiteGapM (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (D V A_g A_upper A_lower : Fin g → ℂ) (γ gVal intOmegaN : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let θ := thetaPaper g Ω
  Matrix.matrixTwo
    (spinorAlpha γ * ((θ D * θ (A_g + A_upper - V + D)) /
        (θ (A_upper + D) * θ (A_g - V + D))) *
      Complex.exp (gVal - intOmegaN))
    (-spinorBeta γ * ((θ D * θ (A_g + A_lower - V + D)) /
        (θ (A_lower + D) * θ (A_g - V + D))) *
      Complex.exp (-gVal + intOmegaN))
    (spinorBeta γ * ((θ D * θ (A_g + A_upper + D)) /
        (θ (A_upper + D) * θ (A_g + D))) *
      Complex.exp gVal)
    (spinorAlpha γ * ((θ D * θ (A_g + A_lower + D)) /
        (θ (A_lower + D) * θ (A_g + D))) *
      Complex.exp (-gVal))

/-- Literal printed Eq. `(5.44)` (`WhithamArxiv2.tex:581–583`), without the spinor fourth-root
factor and with `-V` in both numerator and denominator of row 1. -/
noncomputable def finiteGapMPrinted (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (D V A_g A_upper A_lower : Fin g → ℂ) (gVal intOmegaN : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let θ := thetaPaper g Ω
  Matrix.matrixTwo
    ((θ (D - V) * θ (A_g + A_upper - V + D)) /
        (θ (A_upper - V + D) * θ (A_g - V + D)) *
      Complex.exp (gVal - intOmegaN))
    ((θ (D - V) * θ (A_g + A_lower - V + D)) /
        (θ (A_lower - V + D) * θ (A_g - V + D)) *
      Complex.exp (-gVal + intOmegaN))
    ((θ D * θ (A_g + A_upper + D)) /
        (θ (A_upper + D) * θ (A_g + D)) *
      Complex.exp gVal)
    ((θ D * θ (A_g + A_lower + D)) /
        (θ (A_lower + D) * θ (A_g + D)) *
      Complex.exp (-gVal))

/-- `a`-cycle single-valuedness of `finiteGapM`: shifting `A_upper` and `A_lower` by integer
multiples of `2π i` (`∮_{a_j} ω_i = 2π i δ_{ij}`) and `intOmegaN` by `2π i n_N` leaves
`finiteGapM` strictly invariant. -/
theorem finiteGapM_aCycle_invariant (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω)
    (D V A_g A_upper A_lower : Fin g → ℂ) (nUp nLo : Fin g → ℤ)
    (γ gVal intOmegaN : ℂ) (nN : ℤ) :
    finiteGapM g Ω D V A_g
        (fun i ↦ A_upper i + 2 * (Real.pi : ℂ) * Complex.I * (nUp i : ℂ))
        (fun i ↦ A_lower i + 2 * (Real.pi : ℂ) * Complex.I * (nLo i : ℂ))
        γ gVal (intOmegaN + (nN : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      finiteGapM g Ω D V A_g A_upper A_lower γ gVal intOmegaN := by
  have hshift : ∀ (X : Fin g → ℂ) (n : Fin g → ℤ),
      thetaPaper g Ω (fun i ↦ X i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) =
        thetaPaper g Ω X := fun X n ↦ thetaPaper_add_twoPiI_int g hΩ X n
  have hadd1 : ∀ (C Y : Fin g → ℂ) (n : Fin g → ℤ),
      A_g + (fun i ↦ Y i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) - C + D =
        fun i ↦ (A_g + Y - C + D) i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) := by
    intro C Y n; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hadd2 : ∀ (Y : Fin g → ℂ) (n : Fin g → ℤ),
      (fun i ↦ Y i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) + D =
        fun i ↦ (Y + D) i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) := by
    intro Y n; ext i; simp only [Pi.add_apply]; ring
  have hadd3 : ∀ (Y : Fin g → ℂ) (n : Fin g → ℤ),
      A_g + (fun i ↦ Y i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) + D =
        fun i ↦ (A_g + Y + D) i + 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) := by
    intro Y n; ext i; simp only [Pi.add_apply]; ring
  have hexp1 : Complex.exp (gVal - (intOmegaN + (nN : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) =
      Complex.exp (gVal - intOmegaN) := by
    rw [show gVal - (intOmegaN + (nN : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
        (gVal - intOmegaN) + ((-nN : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp2 : Complex.exp (-gVal + (intOmegaN + (nN : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) =
      Complex.exp (-gVal + intOmegaN) := by
    rw [show -gVal + (intOmegaN + (nN : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
        (-gVal + intOmegaN) + (nN : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [finiteGapM, hadd1, hadd2, hadd3, hshift, hexp1, hexp2]

private lemma bCycle_theta_ratio (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (D S A_sheet denomC : Fin g → ℂ) (m : Fin g → ℤ)
    (hdenA : thetaPaper g Ω (A_sheet + D) ≠ 0) :
    (thetaPaper g Ω D *
        thetaPaper g Ω (S + (A_sheet + (periodMatrixB g Ω).mulVec (fun i ↦ (m i : ℂ))) + D)) /
      (thetaPaper g Ω ((A_sheet + (periodMatrixB g Ω).mulVec (fun i ↦ (m i : ℂ))) + D) *
        thetaPaper g Ω denomC) =
    Complex.exp (-complexDot g (fun i ↦ (m i : ℂ)) S) *
      ((thetaPaper g Ω D * thetaPaper g Ω (S + A_sheet + D)) /
        (thetaPaper g Ω (A_sheet + D) * thetaPaper g Ω denomC)) := by
  set mc : Fin g → ℂ := fun i ↦ (m i : ℂ)
  set B := periodMatrixB g Ω
  have hzero : (fun i ↦ 2 * (Real.pi : ℂ) * Complex.I * ((0 : Fin g → ℤ) i : ℂ)) = 0 := by
    ext i; simp
  have hnum_arg : S + (A_sheet + B.mulVec mc) + D =
      (S + A_sheet + D) + B.mulVec mc +
        fun i ↦ 2 * (Real.pi : ℂ) * Complex.I * ((0 : Fin g → ℤ) i : ℂ) := by
    rw [hzero, add_zero]; ext i; simp only [Pi.add_apply]; ring
  have hden_arg : (A_sheet + B.mulVec mc) + D =
      (A_sheet + D) + B.mulVec mc +
        fun i ↦ 2 * (Real.pi : ℂ) * Complex.I * ((0 : Fin g → ℤ) i : ℂ) := by
    rw [hzero, add_zero]; ext i; simp only [Pi.add_apply]; ring
  rw [hnum_arg, hden_arg, thetaPaper_add_periodB g hΩ (S + A_sheet + D) m 0,
    thetaPaper_add_periodB g hΩ (A_sheet + D) m 0]
  have hdot : complexDot g mc (S + A_sheet + D) =
      complexDot g mc S + complexDot g mc (A_sheet + D) := by
    rw [add_assoc, complexDot_add_right]
  set E := Complex.exp (-(1 / 2 : ℂ) * quadOmega g B mc - complexDot g mc (A_sheet + D))
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hdenA_ne : E * thetaPaper g Ω (A_sheet + D) ≠ 0 := mul_ne_zero hE_ne hdenA
  have hE_num :
      Complex.exp (-(1 / 2 : ℂ) * quadOmega g B mc - complexDot g mc (S + A_sheet + D)) =
        Complex.exp (-complexDot g mc S) * E := by
    rw [hdot, ← Complex.exp_add]; congr 1; ring
  have hratio :
      (E * thetaPaper g Ω (S + A_sheet + D)) / (E * thetaPaper g Ω (A_sheet + D)) =
        thetaPaper g Ω (S + A_sheet + D) / thetaPaper g Ω (A_sheet + D) := by
    rw [div_eq_iff hdenA_ne]
    calc
      E * thetaPaper g Ω (S + A_sheet + D)
        = E * (thetaPaper g Ω (S + A_sheet + D) / thetaPaper g Ω (A_sheet + D) *
            thetaPaper g Ω (A_sheet + D)) := by rw [div_mul_cancel₀ _ hdenA]
      _ = thetaPaper g Ω (S + A_sheet + D) / thetaPaper g Ω (A_sheet + D) *
            (E * thetaPaper g Ω (A_sheet + D)) := by ring
  rw [hE_num]
  calc
    (thetaPaper g Ω D *
        (Complex.exp (-complexDot g mc S) * E * thetaPaper g Ω (S + A_sheet + D))) /
        (E * thetaPaper g Ω (A_sheet + D) * thetaPaper g Ω denomC)
      = Complex.exp (-complexDot g mc S) *
          ((E * thetaPaper g Ω (S + A_sheet + D)) / (E * thetaPaper g Ω (A_sheet + D))) *
          (thetaPaper g Ω D / thetaPaper g Ω denomC) := by ring
    _ = Complex.exp (-complexDot g mc S) *
          (thetaPaper g Ω (S + A_sheet + D) / thetaPaper g Ω (A_sheet + D)) *
          (thetaPaper g Ω D / thetaPaper g Ω denomC) := by rw [hratio]
    _ = Complex.exp (-complexDot g mc S) *
          ((thetaPaper g Ω D * thetaPaper g Ω (S + A_sheet + D)) /
            (thetaPaper g Ω (A_sheet + D) * thetaPaper g Ω denomC)) := by ring

/-- Full `2 × 2` matrix `b`-cycle single-valuedness of `finiteGapM` (Eqs. `5.42` & `5.44`):
shifting `A_upper ↦ A_upper + B m`, `A_lower ↦ A_lower - B m`, `gVal ↦ gVal + m · A_g`, and
`intOmegaN ↦ intOmegaN + m · V` leaves every entry of `finiteGapM` invariant whenever the sheet
denominators `θ(A_upper + D)` and `θ(A_lower + D)` are nonzero. -/
theorem finiteGapM_bCycle_invariant (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω)
    (D V A_g A_upper A_lower : Fin g → ℂ) (m : Fin g → ℤ) (γ gVal intOmegaN : ℂ)
    (hdenUp : thetaPaper g Ω (A_upper + D) ≠ 0)
    (hdenLo : thetaPaper g Ω (A_lower + D) ≠ 0) :
    finiteGapM g Ω D V A_g
        (A_upper + (periodMatrixB g Ω).mulVec (fun i ↦ (m i : ℂ)))
        (A_lower - (periodMatrixB g Ω).mulVec (fun i ↦ (m i : ℂ)))
        γ
        (gVal + complexDot g (fun i ↦ (m i : ℂ)) A_g)
        (intOmegaN + complexDot g (fun i ↦ (m i : ℂ)) V) =
      finiteGapM g Ω D V A_g A_upper A_lower γ gVal intOmegaN := by
  set mc : Fin g → ℂ := fun i ↦ (m i : ℂ)
  set nm : Fin g → ℤ := fun i ↦ -m i
  set nmc : Fin g → ℂ := fun i ↦ (nm i : ℂ)
  set B := periodMatrixB g Ω
  have hnmc : nmc = fun i ↦ -mc i := by ext i; simp [nmc, nm, mc]
  have hlo_eq : A_lower - B.mulVec mc = A_lower + B.mulVec nmc := by
    rw [hnmc]; ext i
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_neg,
      Finset.sum_neg_distrib]
    ring
  have hdot_nm : ∀ X : Fin g → ℂ, complexDot g nmc X = -complexDot g mc X := by
    intro X; rw [hnmc, complexDot_apply, complexDot_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot_sub : complexDot g mc (A_g - V) = complexDot g mc A_g - complexDot g mc V := by
    simp only [complexDot_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hrew1 : ∀ X : Fin g → ℂ, A_g + X - V + D = (A_g - V) + X + D := by
    intro X; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hexp_up1 :
      Complex.exp (-complexDot g mc (A_g - V)) *
          Complex.exp ((gVal + complexDot g mc A_g) - (intOmegaN + complexDot g mc V)) =
        Complex.exp (gVal - intOmegaN) := by
    rw [hdot_sub, ← Complex.exp_add]; congr 1; ring
  have hexp_lo1 :
      Complex.exp (-complexDot g nmc (A_g - V)) *
          Complex.exp (-(gVal + complexDot g mc A_g) + (intOmegaN + complexDot g mc V)) =
        Complex.exp (-gVal + intOmegaN) := by
    rw [hdot_nm, hdot_sub, ← Complex.exp_add]; congr 1; ring
  have hexp_up2 :
      Complex.exp (-complexDot g mc A_g) * Complex.exp (gVal + complexDot g mc A_g) =
        Complex.exp gVal := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_lo2 :
      Complex.exp (-complexDot g nmc A_g) * Complex.exp (-(gVal + complexDot g mc A_g)) =
        Complex.exp (-gVal) := by
    rw [hdot_nm, ← Complex.exp_add]; congr 1; ring
  dsimp only [finiteGapM]
  have hreassoc : ∀ a b c d : ℂ, a * (b * c) * d = a * c * (b * d) := fun _ _ _ _ ↦ by ring
  rw [Matrix.matrixTwo_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrew1 (A_upper + B.mulVec mc), hrew1 A_upper,
      bCycle_theta_ratio g hΩ D (A_g - V) A_upper (A_g - V + D) m hdenUp, hreassoc, hexp_up1]
  · rw [hlo_eq, hrew1 (A_lower + B.mulVec nmc), hrew1 A_lower,
      bCycle_theta_ratio g hΩ D (A_g - V) A_lower (A_g - V + D) nm hdenLo, hreassoc, hexp_lo1]
  · rw [bCycle_theta_ratio g hΩ D A_g A_upper (A_g + D) m hdenUp, hreassoc, hexp_up2]
  · rw [hlo_eq, bCycle_theta_ratio g hΩ D A_g A_lower (A_g + D) nm hdenLo, hreassoc, hexp_lo2]

private lemma sdCutJump_eq (h₀ : ℂ) :
    sdCutJump h₀ =
      Matrix.matrixTwo 0 (Complex.exp (-Complex.I * h₀)) (-Complex.exp (Complex.I * h₀)) 0 := by
  let I : MFTIntervalIntegrals :=
    { seg := fun _ _ ↦ 0, negInfZero := 0, zeroPosInf := 1,
      add_seg := fun _ _ _ ↦ by simp, seg_self := fun _ ↦ rfl }
  have haPlus : mftAPlus 1 I = 1 := by simp [mftAPlus_def, I]
  have haMinus : mftAMinus 1 I = 2 := by rw [mftAMinus_def]; norm_num [I]
  have haProd : mftAPlus 1 I * mftAMinus 1 I = 2 := by rw [haPlus, haMinus, one_mul]
  let gPlus : ℂ := -((Real.log 2 / 4 : ℝ) : ℂ) + (Complex.log 2 - Complex.I * h₀) / 2
  let gMinus : ℂ := ((Real.log 2 / 4 : ℝ) : ℂ) + (Complex.log 2 - Complex.I * h₀) / 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg_sub : gPlus - gMinus = -((Real.log 2 / 2 : ℝ) : ℂ) := by
    dsimp [gPlus, gMinus]; push_cast; ring
  have hg_sub_re : (gPlus - gMinus).re = -(Real.log 2 / 2) := by
    rw [hg_sub, Complex.neg_re, Complex.ofReal_re]
  have hg_add : gPlus + gMinus = Complex.log 2 - Complex.I * h₀ := by
    dsimp [gPlus, gMinus]; ring
  have hcut := (conjugateRHJump_region3_cut (Λ := 1) (k := 0) (x := 0) (t := 1)
    (gPlus := gPlus) (gMinus := gMinus) (h₀ := h₀) I one_ne_zero (by rw [haProd]; norm_num)
    (by rw [haMinus, hg_add]; simp)
    (by rw [hg_sub_re]; linarith)
    (by
      rw [haProd, hg_sub_re]
      have hnorm : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [hnorm]; linarith)).1
  have hconj : conjugateRHJump gPlus gMinus (mftJumpG 1 0 0 1 I) =
      Matrix.matrixTwo (Complex.exp (gPlus - gMinus))
        (Complex.exp (-Complex.I * h₀))
        (-Complex.exp (Complex.I * h₀) / 2)
        (Complex.exp (gMinus - gPlus) / 2) := by
    rw [mftJumpG_def, haProd, haMinus, conjugateRHJump_entries, Matrix.matrixTwo_inj]
    have hexp2 : Complex.exp (Complex.log (2 : ℂ)) = 2 := Complex.exp_log (by norm_num)
    refine ⟨by ring, ?_, ?_, by ring⟩
    · rw [hg_add, show -Complex.I * 0 * 0 + (1 - 1) * 0 ^ 2 - Complex.log 2 =
        -Complex.log 2 by ring, sub_eq_add_neg, Complex.exp_add,
        show Complex.exp (-(Complex.I * h₀)) = Complex.exp (-Complex.I * h₀) by congr 1; ring,
        Complex.exp_neg, hexp2]
      ring
    · rw [show -(gPlus + gMinus) = -(Complex.log 2) + Complex.I * h₀ by rw [hg_add]; ring,
        Complex.exp_add, Complex.exp_neg, hexp2,
        show Complex.I * 0 * 0 - (1 - 1) * 0 ^ 2 + Complex.log 2 = Complex.log 2 by ring, hexp2]
      ring
  have hdiff : sdCutJump h₀ =
      conjugateRHJump gPlus gMinus (mftJumpG 1 0 0 1 I) -
        Matrix.matrixTwo (Complex.exp (gPlus - gMinus)) 0
          (Complex.exp (Complex.I * h₀) / 2) (Complex.exp (gMinus - gPlus) / 2) := by
    rw [hcut, haProd]; simp
  rw [hdiff, hconj, Matrix.matrixTwo_sub, Matrix.matrixTwo_inj]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Exact branch-cut jump law for `finiteGapM` (Eqs. `5.15` & `5.44`): interchanging the upper and
lower sheets `A_plus ↔ A_minus` while `g_+ + g_- = i h₀`, `∫ Ω_{N,+} + ∫ Ω_{N,-} = 0`, and the
spinor fourth-root undergoes the cut-boundary rotation `γ ↦ -i γ` (`spinor_fourthRoot_cut_jump`)
yields the exact Section 5.1 determinant-`+1` cut jump matrix `sdCutJump h₀`. -/
theorem finiteGapM_sheet_swap_jump (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (D V A_g A_plus A_minus : Fin g → ℂ)
    {γ : ℂ} (hγ : γ ≠ 0)
    (gPlus gMinus intNPlus intNMinus h₀ : ℂ)
    (hg_cut : gPlus + gMinus = Complex.I * h₀)
    (hN_cut : intNPlus + intNMinus = 0) :
    finiteGapM g Ω D V A_g A_minus A_plus (-Complex.I * γ) gMinus intNMinus =
      finiteGapM g Ω D V A_g A_plus A_minus γ gPlus intNPlus * sdCutJump h₀ := by
  have hg1 : gMinus - intNMinus = (-gPlus + intNPlus) + Complex.I * h₀ := by
    linear_combination hg_cut - hN_cut
  have hg2 : -gMinus + intNMinus = (gPlus - intNPlus) + (-Complex.I * h₀) := by
    linear_combination -hg_cut + hN_cut
  have hg3 : gMinus = -gPlus + Complex.I * h₀ := by linear_combination hg_cut
  have hg4 : -gMinus = gPlus + (-Complex.I * h₀) := by linear_combination -hg_cut
  dsimp only [finiteGapM]
  rw [sdCutJump_eq, Matrix.matrixTwo_mul, Matrix.matrixTwo_inj,
    spinorAlpha_neg_I_mul hγ, spinorBeta_neg_I_mul hγ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg1, Complex.exp_add]; ring
  · rw [hg2, Complex.exp_add]; ring
  · rw [hg3, Complex.exp_add]; ring
  · rw [hg4, Complex.exp_add]; ring

end ReducedParametrix

/-! ### Asymptotic Extraction and Finite-Gap Oscillatory Solutions `(q, p)` -/

section FiniteGapSolutions

/-- Large-`k` Lax asymptotic residue extraction (Eqs. `4.9`, `5.43`, `5.45`, `5.46`, `5.49`):
if `M(y, k) = toParametrixM k (W y k * diagExpSigmaZ (-i k y / 2))` solves the spatial Lax ODE
`∂_y M = laxU q p k * M` for large `k` (`k → cocompact ℂ`), where `W x k = 1 + k⁻¹ • Ψ₁ +
k⁻¹ • E k` with `W' k → 0` and `E k → 0` as `k → ∞`, then the `O(1)` commutator equation
`(i / 2) • [σ_z, Ψ₁] = laxU q p 0` holds, yielding `(Ψ₁)₀₁ = i p / 8` and `(Ψ₁)₁₀ = i q`, or
equivalently `p = -8 i (Ψ₁)₀₁` and `q = -i (Ψ₁)₁₀`. -/
theorem lax_asymptotic_psi1_matching
    {W : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {W' E : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ₁ : Matrix (Fin 2) (Fin 2) ℂ} {q p : ℂ} {x : ℝ}
    (hW_deriv : ∀ᶠ k : ℂ in Filter.cocompact ℂ,
      Matrix.HasEntryDerivAt (fun y ↦ W y k) (W' k) x)
    (hW_asymp : ∀ᶠ k : ℂ in Filter.cocompact ℂ,
      W x k = 1 + k⁻¹ • Ψ₁ + k⁻¹ • E k)
    (hW'_tendsto : Filter.Tendsto W' (Filter.cocompact ℂ) (𝓝 0))
    (hE_tendsto : Filter.Tendsto E (Filter.cocompact ℂ) (𝓝 0))
    (hM_lax : ∀ᶠ k : ℂ in Filter.cocompact ℂ,
      Matrix.HasEntryDerivAt
        (fun y ↦ toParametrixM k (W y k * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2)))
        (laxU q p k *
          toParametrixM k (W x k * diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2))) x) :
    ((Complex.I / 2) • Matrix.adCommutator pauliZ Ψ₁ = laxU q p 0) ∧
      (Ψ₁ 0 1 = Complex.I * p / 8 ∧ Ψ₁ 1 0 = Complex.I * q) ∧
      (p = -8 * Complex.I * Ψ₁ 0 1 ∧ q = -Complex.I * Ψ₁ 1 0) := by
  have hk_ne : ∀ᶠ k : ℂ in Filter.cocompact ℂ, k ≠ 0 :=
    (tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)).mono fun _ hk ↦
      norm_pos_iff.mp hk
  have hlaxU_split : ∀ k : ℂ, laxU q p k = (-Complex.I * k / 2) • pauliZ + laxU q p 0 := by
    intro k
    rw [laxU_def, pauliZ_def, laxU_def, Matrix.matrixTwo_smul, Matrix.matrixTwo_add,
      Matrix.matrixTwo_inj]
    exact ⟨by ring, by ring, by ring, by ring⟩
  let R : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    -W' k - (Complex.I / 2) • Matrix.adCommutator pauliZ (E k) +
      k⁻¹ • (laxU q p 0 * Ψ₁) + k⁻¹ • (laxU q p 0 * E k)
  have hR_eq : ∀ᶠ k : ℂ in Filter.cocompact ℂ,
      (Complex.I / 2) • Matrix.adCommutator pauliZ Ψ₁ - laxU q p 0 = R k := by
    filter_upwards [hk_ne, hW_deriv, hW_asymp, hM_lax] with k hk hWd hWas hMk
    have harg : HasDerivAt (fun y : ℝ ↦ -Complex.I * k * (y : ℂ) / 2)
        (-Complex.I * k / 2) x := by
      have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
      simpa using (hx.const_mul (-Complex.I * k)).div_const (2 : ℂ)
    let D₁ := diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2)
    let D₁_inv := diagExpSigmaZ (Complex.I * k * (x : ℂ) / 2)
    let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.matrixTwo k 0 0 1
    let K_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.matrixTwo k⁻¹ 0 0 1
    have hD_inv : D₁ * D₁_inv = 1 := by
      dsimp only [D₁, D₁_inv]
      rw [show Complex.I * k * (x : ℂ) / 2 = -(-Complex.I * k * (x : ℂ) / 2) by ring,
        diagExpSigmaZ_mul_neg]
    have hK_inv : K * K_inv = 1 := by
      dsimp only [K, K_inv]; rw [Matrix.matrixTwo_mul, ← Matrix.matrixTwo_one, Matrix.matrixTwo_inj]
      exact ⟨by rw [mul_inv_cancel₀ hk, mul_zero, add_zero], by ring, by ring, by ring⟩
    have hM_prod := (hWd.mul (diagExpSigmaZ_hasEntryDerivAt harg)).mul
      (Matrix.HasEntryDerivAt.const K x)
    have heq_deriv := hM_prod.entrywiseDeriv_eq.symm.trans hMk.entrywiseDeriv_eq
    rw [Matrix.mul_zero, add_zero] at heq_deriv
    have hW_ode : W' k + W x k * ((-Complex.I * k / 2) • pauliZ) = laxU q p k * W x k := by
      have hmul := congrArg (· * (K_inv * D₁_inv)) heq_deriv
      calc
        W' k + W x k * ((-Complex.I * k / 2) • pauliZ)
          = (W' k + W x k * ((-Complex.I * k / 2) • pauliZ)) *
              (D₁ * (K * K_inv) * D₁_inv) := by
                rw [hK_inv, Matrix.mul_one, hD_inv, Matrix.mul_one]
        _ = ((W' k * D₁ + W x k * ((-Complex.I * k / 2) • pauliZ * D₁)) * K) *
              (K_inv * D₁_inv) := by simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = (laxU q p k * (W x k * D₁ * K)) * (K_inv * D₁_inv) := hmul
        _ = laxU q p k * W x k := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc K K_inv D₁_inv, hK_inv, Matrix.one_mul, hD_inv, Matrix.mul_one]
    rw [hWas, hlaxU_split k] at hW_ode
    have hck : (-Complex.I * k / 2) * k⁻¹ = -(Complex.I / 2) := by field_simp [hk]
    have hck' : k⁻¹ * (-Complex.I * k / 2) = -(Complex.I / 2) := by field_simp [hk]
    have hLHS : W' k + (1 + k⁻¹ • Ψ₁ + k⁻¹ • E k) * ((-Complex.I * k / 2) • pauliZ) =
        W' k + (-Complex.I * k / 2) • pauliZ + (-(Complex.I / 2)) • (Ψ₁ * pauliZ) +
          (-(Complex.I / 2)) • (E k * pauliZ) := by
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul]
      rw [hck]; abel
    have hRHS : ((-Complex.I * k / 2) • pauliZ + laxU q p 0) * (1 + k⁻¹ • Ψ₁ + k⁻¹ • E k) =
        (-Complex.I * k / 2) • pauliZ + (-(Complex.I / 2)) • (pauliZ * Ψ₁) +
          (-(Complex.I / 2)) • (pauliZ * E k) + laxU q p 0 +
          k⁻¹ • (laxU q p 0 * Ψ₁) + k⁻¹ • (laxU q p 0 * E k) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_smul]
      rw [hck']; abel
    rw [hLHS, hRHS] at hW_ode
    dsimp only [R]
    rw [Matrix.adCommutator_apply, Matrix.adCommutator_apply, smul_sub, smul_sub, ← sub_eq_zero]
    calc
      (Complex.I / 2) • (pauliZ * Ψ₁) - (Complex.I / 2) • (Ψ₁ * pauliZ) - laxU q p 0 -
          (-W' k - ((Complex.I / 2) • (pauliZ * E k) - (Complex.I / 2) • (E k * pauliZ)) +
            k⁻¹ • (laxU q p 0 * Ψ₁) + k⁻¹ • (laxU q p 0 * E k))
        = (W' k + (-Complex.I * k / 2) • pauliZ + (-(Complex.I / 2)) • (Ψ₁ * pauliZ) +
              (-(Complex.I / 2)) • (E k * pauliZ)) -
            ((-Complex.I * k / 2) • pauliZ + (-(Complex.I / 2)) • (pauliZ * Ψ₁) +
              (-(Complex.I / 2)) • (pauliZ * E k) + laxU q p 0 +
              k⁻¹ • (laxU q p 0 * Ψ₁) + k⁻¹ • (laxU q p 0 * E k)) := by
            simp only [neg_smul]; abel
      _ = 0 := by rw [hW_ode, sub_self]
  have hinv_t : Filter.Tendsto (fun k : ℂ ↦ k⁻¹) (Filter.cocompact ℂ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_norm_cocompact_atTop.inv_tendsto_atTop.congr fun k ↦ by
        rw [Pi.inv_apply, ← norm_inv])
  have hR_t : Filter.Tendsto R (Filter.cocompact ℂ) (𝓝 0) := by
    have hE_comm : Filter.Tendsto (fun k : ℂ ↦
        (Complex.I / 2) • Matrix.adCommutator pauliZ (E k)) (Filter.cocompact ℂ) (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := pauliZ)).mul hE_tendsto).sub
        (hE_tendsto.mul (tendsto_const_nhds (x := pauliZ)))
      simpa only [Matrix.adCommutator_apply, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        smul_zero] using (tendsto_const_nhds (x := Complex.I / 2)).smul h1
    have h1 : Filter.Tendsto (fun k : ℂ ↦ k⁻¹ • (laxU q p 0 * Ψ₁)) (Filter.cocompact ℂ) (𝓝 0) :=
      by simpa only [zero_smul] using hinv_t.smul (tendsto_const_nhds (x := laxU q p 0 * Ψ₁))
    have h2 : Filter.Tendsto (fun k : ℂ ↦ k⁻¹ • (laxU q p 0 * E k))
        (Filter.cocompact ℂ) (𝓝 0) := by
      simpa only [Matrix.mul_zero, zero_smul] using
        hinv_t.smul ((tendsto_const_nhds (x := laxU q p 0)).mul hE_tendsto)
    simpa only [R, neg_zero, sub_zero, add_zero] using ((hW'_tendsto.neg.sub hE_comm).add h1).add h2
  have hconst_t : Filter.Tendsto
      (fun _ : ℂ ↦ (Complex.I / 2) • Matrix.adCommutator pauliZ Ψ₁ - laxU q p 0)
      (Filter.cocompact ℂ) (𝓝 0) := hR_t.congr' (hR_eq.mono fun _ h ↦ h.symm)
  have hcomm : (Complex.I / 2) • Matrix.adCommutator pauliZ Ψ₁ = laxU q p 0 :=
    sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst_t)
  have hcomm_ent := hcomm
  rw [← Matrix.eta_matrixTwo Ψ₁, pauliZ_def, Matrix.adCommutator_matrixTwo,
    Matrix.matrixTwo_smul, laxU_def, Matrix.matrixTwo_inj] at hcomm_ent
  obtain ⟨_, h01, h10, _⟩ := hcomm_ent
  have h01' : Complex.I * Ψ₁ 0 1 = -p / 8 := by linear_combination h01
  have h10' : -Complex.I * Ψ₁ 1 0 = q := by linear_combination h10
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨hcomm, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linear_combination -Complex.I * h01' + (Ψ₁ 0 1) * hI2
  · linear_combination Complex.I * h10' + (Ψ₁ 1 0) * hI2
  · linear_combination 8 * h01'
  · linear_combination -h10'

/-- Joint non-vacuity witness for `lax_asymptotic_psi1_matching` using the exact rational
1-soliton Darboux matrix `W y k = 1 + k⁻¹ • ((i / y) • matrixTwo (-1) (-1) 1 1)` at `x = 1`,
`q = 1`, `p = -8`: `(W 1 k).det = 1` for every `k : ℂ` and all five hypotheses of
`lax_asymptotic_psi1_matching` hold jointly with `Ψ₁ = i • matrixTwo (-1) (-1) 1 1`. -/
theorem lax_asymptotic_psi1_matching_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.matrixTwo (-1) (-1) 1 1
    let W : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun y k ↦ 1 + k⁻¹ • ((Complex.I / (y : ℂ)) • A)
    let W' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ k⁻¹ • ((-Complex.I) • A)
    let E : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 0
    let Ψ₁ : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • A
    (∀ k : ℂ, (W 1 k).det = 1) ∧
    (∀ᶠ k : ℂ in Filter.cocompact ℂ,
      Matrix.HasEntryDerivAt (fun y ↦ W y k) (W' k) 1) ∧
    (∀ᶠ k : ℂ in Filter.cocompact ℂ,
      W 1 k = 1 + k⁻¹ • Ψ₁ + k⁻¹ • E k) ∧
    Filter.Tendsto W' (Filter.cocompact ℂ) (𝓝 0) ∧
    Filter.Tendsto E (Filter.cocompact ℂ) (𝓝 0) ∧
    (∀ᶠ k : ℂ in Filter.cocompact ℂ,
      Matrix.HasEntryDerivAt
        (fun y ↦ toParametrixM k (W y k * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2)))
        (laxU 1 (-8) k *
          toParametrixM k (W 1 k * diagExpSigmaZ (-Complex.I * k * ((1 : ℝ) : ℂ) / 2))) 1) := by
  intro A W W' E Ψ₁
  have hW_mat : ∀ (y : ℝ) (k : ℂ), W y k = Matrix.matrixTwo
      (1 + (-k⁻¹ * Complex.I) * (y : ℂ)⁻¹) ((-k⁻¹ * Complex.I) * (y : ℂ)⁻¹)
      ((k⁻¹ * Complex.I) * (y : ℂ)⁻¹) (1 + (k⁻¹ * Complex.I) * (y : ℂ)⁻¹) := by
    intro y k; dsimp only [W, A]
    rw [← Matrix.matrixTwo_one, Matrix.matrixTwo_smul, Matrix.matrixTwo_smul,
      Matrix.matrixTwo_add, Matrix.matrixTwo_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf
  have hW'_mat : ∀ k : ℂ, W' k = Matrix.matrixTwo
      (-(-k⁻¹ * Complex.I)) (-(-k⁻¹ * Complex.I)) (-(k⁻¹ * Complex.I)) (-(k⁻¹ * Complex.I)) := by
    intro k; dsimp only [W', A]; rw [Matrix.matrixTwo_smul, Matrix.matrixTwo_smul,
      Matrix.matrixTwo_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hdet : ∀ k : ℂ, (W 1 k).det = 1 := fun k ↦ by
    rw [hW_mat 1 k, Matrix.det_matrixTwo]; simp only [Complex.ofReal_one, inv_one, mul_one]; ring
  have h_ofReal : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 1 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 (hasDerivAt_id 1)
  have hW_deriv : ∀ k : ℂ, Matrix.HasEntryDerivAt (fun y ↦ W y k) (W' k) 1 := by
    intro k
    have h_inv : HasDerivAt (fun y : ℝ ↦ (y : ℂ)⁻¹) (-1 : ℂ) 1 :=
      (h_ofReal.inv (by norm_num : ((1 : ℝ) : ℂ) ≠ 0)).congr_deriv (by norm_num)
    rw [show (fun y : ℝ ↦ W y k) = fun y : ℝ ↦ Matrix.matrixTwo
        (1 + (-k⁻¹ * Complex.I) * (y : ℂ)⁻¹) ((-k⁻¹ * Complex.I) * (y : ℂ)⁻¹)
        ((k⁻¹ * Complex.I) * (y : ℂ)⁻¹) (1 + (k⁻¹ * Complex.I) * (y : ℂ)⁻¹) from
        funext fun y ↦ hW_mat y k, hW'_mat k, Matrix.hasEntryDerivAt_matrixTwo_iff]
    exact ⟨((h_inv.const_mul (-k⁻¹ * Complex.I)).const_add 1).congr_deriv (by ring),
      (h_inv.const_mul (-k⁻¹ * Complex.I)).congr_deriv (by ring),
      (h_inv.const_mul (k⁻¹ * Complex.I)).congr_deriv (by ring),
      ((h_inv.const_mul (k⁻¹ * Complex.I)).const_add 1).congr_deriv (by ring)⟩
  have hW_asymp : ∀ k : ℂ, W 1 k = 1 + k⁻¹ • Ψ₁ + k⁻¹ • E k := fun k ↦ by
    dsimp only [W, E, Ψ₁]; simp only [Complex.ofReal_one, div_one, smul_zero, add_zero]
  have hinv_t : Filter.Tendsto (fun k : ℂ ↦ k⁻¹) (Filter.cocompact ℂ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_norm_cocompact_atTop.inv_tendsto_atTop.congr fun k ↦ by
        rw [Pi.inv_apply, ← norm_inv])
  have hW'_t : Filter.Tendsto W' (Filter.cocompact ℂ) (𝓝 0) := by
    simpa only [zero_smul] using hinv_t.smul (tendsto_const_nhds (x := (-Complex.I) • A))
  have hk_ne : ∀ᶠ k : ℂ in Filter.cocompact ℂ, k ≠ 0 :=
    (tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)).mono fun _ hk ↦
      norm_pos_iff.mp hk
  have hM_lax : ∀ᶠ k : ℂ in Filter.cocompact ℂ,
      Matrix.HasEntryDerivAt
        (fun y ↦ toParametrixM k (W y k * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2)))
        (laxU 1 (-8) k *
          toParametrixM k (W 1 k * diagExpSigmaZ (-Complex.I * k * ((1 : ℝ) : ℂ) / 2))) 1 := by
    refine hk_ne.mono fun k hk ↦ ?_
    have harg : HasDerivAt (fun y : ℝ ↦ -Complex.I * k * (y : ℂ) / 2) (-Complex.I * k / 2) 1 := by
      simpa using (h_ofReal.const_mul (-Complex.I * k)).div_const (2 : ℂ)
    let D₁ := diagExpSigmaZ (-Complex.I * k * ((1 : ℝ) : ℂ) / 2)
    let K := Matrix.matrixTwo k 0 0 1
    have hode : W' k + W 1 k * ((-Complex.I * k / 2) • pauliZ) = laxU 1 (-8) k * W 1 k := by
      rw [hW_mat 1 k, hW'_mat k, pauliZ_def, laxU_def, Matrix.matrixTwo_smul,
        Matrix.matrixTwo_mul, Matrix.matrixTwo_mul, Matrix.matrixTwo_add, Matrix.matrixTwo_inj]
      simp only [Complex.ofReal_one, inv_one, mul_one]
      refine ⟨by field_simp [hk]; ring, by field_simp [hk]; ring_nf; rw [Complex.I_sq]; ring,
        by field_simp [hk]; ring_nf; rw [Complex.I_sq]; ring, by field_simp [hk]; ring⟩
    have hderiv_eq :
        (W' k * D₁ + W 1 k * ((-Complex.I * k / 2) • pauliZ * D₁)) * K + (W 1 k * D₁) * 0 =
          laxU 1 (-8) k * (W 1 k * D₁ * K) := by
      calc
        (W' k * D₁ + W 1 k * ((-Complex.I * k / 2) • pauliZ * D₁)) * K + (W 1 k * D₁) * 0
          = (W' k + W 1 k * ((-Complex.I * k / 2) • pauliZ)) * (D₁ * K) := by
              simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_assoc]
        _ = laxU 1 (-8) k * (W 1 k * D₁ * K) := by rw [hode]; simp only [Matrix.mul_assoc]
    dsimp only [D₁, K] at hderiv_eq
    dsimp only [toParametrixM]
    rw [← hderiv_eq]
    exact ((hW_deriv k).mul (diagExpSigmaZ_hasEntryDerivAt harg)).mul
      (Matrix.HasEntryDerivAt.const (Matrix.matrixTwo k 0 0 1) 1)
  exact ⟨hdet, Filter.Eventually.of_forall hW_deriv, Filter.Eventually.of_forall hW_asymp,
    hW'_t, tendsto_const_nhds, hM_lax⟩

/-- Finite-gap oscillatory solution `q` of the real-field NLS hierarchy from Eq. `(5.50)`,
parameterized by Siegel period matrix `Ω`, vectors `D, V, A_g`, and integrated phase
`Φ = ∫ (i k₀ dx - ω₀ dt)`. -/
noncomputable def finiteGapQ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (D V A_g : Fin g → ℂ) (Φ : ℂ) : ℂ :=
  let θ := thetaPaper g Ω
  (θ D * θ (A_g + V + D)) / (θ (V + D) * θ (A_g + D)) * Complex.exp Φ

/-- Finite-gap oscillatory solution `p` of the real-field NLS hierarchy from Eq. `(5.51)`
(with the corrected opposite phase `-Φ = -∫ (i k₀ dx - ω₀ dt) = ∫ (-i k₀ dx + ω₀ dt)` so that
`q * p` is phase-invariant in genus `0`). -/
noncomputable def finiteGapP (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (D V A_g : Fin g → ℂ) (ρ₀ Φ : ℂ) : ℂ :=
  let θ := thetaPaper g Ω
  (-2 : ℂ) * ρ₀ * (θ (A_g - V + D) * θ D) / (θ (D - V) * θ (A_g + D)) * Complex.exp (-Φ)

/-- Genus-`0` dispersion parameter `ω₀ = 2 ρ - v^2 / 4` cited on line 615 of the paper
(note that in the dispersionless Hamilton–Jacobi equation `∂_t S = ρ - v^2 / 2`, the phase
`-S / 2` has time derivative `-(ρ / 2 - v^2 / 4)`, matching the `-v^2 / 4` velocity term while the
factor `2` vs `1/2` on `ρ` comes from the `2 i` normalization in `2 Ω_t`). -/
noncomputable def genusZeroOmega0 (ρ v : ℂ) : ℂ :=
  2 * ρ - v ^ 2 / 4

/-- Exact genus-`0` Abelian integral derivative identities (Eqs. `5.34` & `5.47`):
on the genus-`0` curve `R₂(z)^2 = (z - λ₁)(z - λ₂)` (`R₂(z) ≠ 0`), `Ω_x(z) = R₂(z)` satisfies
`Ω_x'(z) = dΩ_x(z) / dz = (z - (λ₁ + λ₂) / 2) / R₂(z)`, and
`Ω_t(z) = (1 / 2) (z + (λ₁ + λ₂) / 2) R₂(z)` satisfies
`Ω_t'(z) = dΩ_t(z) / dz = (z (z - (λ₁ + λ₂) / 2) - (λ₂ - λ₁)^2 / 8) / R₂(z)`. -/
theorem genusZero_dOmega_primitives_identity {z lam₁ lam₂ R : ℂ}
    (hR : R ^ 2 = (z - lam₁) * (z - lam₂)) (hR_ne : R ≠ 0) :
    ((2 * z - (lam₁ + lam₂)) / (2 * R) = (z - (lam₁ + lam₂) / 2) / R) ∧
    ((R + (z + (lam₁ + lam₂) / 2) * ((z - (lam₁ + lam₂) / 2) / R)) / 2 =
      (z * (z - (lam₁ + lam₂) / 2) - (lam₂ - lam₁) ^ 2 / 8) / R) := by
  refine ⟨by field_simp [hR_ne], ?_⟩
  calc
    (R + (z + (lam₁ + lam₂) / 2) * ((z - (lam₁ + lam₂) / 2) / R)) / 2
      = (R ^ 2 + (z + (lam₁ + lam₂) / 2) * (z - (lam₁ + lam₂) / 2)) / (2 * R) := by
          field_simp [hR_ne]
    _ = (z * (z - (lam₁ + lam₂) / 2) - (lam₂ - lam₁) ^ 2 / 8) / R := by
          rw [hR]
          field_simp [hR_ne]
          ring

/-- Large-`z` asymptotic relation for `2 Ω_t(z) = (z + i v / 2) R₂(z)` in genus `0`
(`λ_{1,2} = i v / 2 ∓ s`, `s^2 = ρ`, Eq. `5.47`):
`4 ((z + i v / 2) R₂(z))^2 - (2 z^2 - (ρ - v^2 / 2))^2 = -4 i ρ v z + (2 ρ v^2 - ρ^2)`,
confirming the `O(1)` asymptotic constant `-(ρ - v^2 / 2)` (i.e. `ω₀ = ρ - v^2 / 2` in
`2 Ω_t(z) = 2 z^2 - ω₀ + O(1/z)`). -/
theorem genusZero_omegat_asymptotic {z v ρ R : ℂ}
    (hR : R ^ 2 = (z - Complex.I * v / 2) ^ 2 - ρ) :
    4 * ((z + Complex.I * v / 2) * R) ^ 2 - (2 * z ^ 2 - (ρ - v ^ 2 / 2)) ^ 2 =
      -4 * Complex.I * ρ * v * z + (2 * ρ * v ^ 2 - ρ ^ 2) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hI2]
      _ = 1 := by ring
  rw [mul_pow, hR]
  ring_nf
  rw [hI2, hI4]
  ring

/-- Genus-`0` Abelian integral identity for `Ω_N(z) = log ((z - i v / 2 + R₂(z)) / √ρ)`
(Eq. `5.48`): `(z - i v / 2 + R₂(z)) * (z - i v / 2 - R₂(z)) = ρ`, showing that
`exp(Ω_N(z)) = (z - i v / 2 + R₂(z)) / √ρ ~ 2 z / √ρ` as `z → ∞` with `ρ₀ = ρ`. -/
theorem genusZero_omegaN_identity {z v ρ R : ℂ}
    (hR : R ^ 2 = (z - Complex.I * v / 2) ^ 2 - ρ) :
    (z - Complex.I * v / 2 + R) * (z - Complex.I * v / 2 - R) = ρ := by
  linear_combination -hR

/-- Genus-`0` degeneration theorem (lines 615–616): when `g = 0`, the Riemann theta factors
degenerate identically to `1` (`thetaPaper_zero_eq_one`), and substituting `ρ₀ = ρ(x, t)` and
`Φ = -S(x, t) / 2` (`∫ i k₀ dx = -(1/2) ∫ v dx` with `k₀ = i v / 2`) into `finiteGapQ` and
`finiteGapP` recovers the exact real Cole–Hopf fields `coleHopfQ S x t` and `coleHopfP ρ S x t`. -/
theorem finiteGap_genusZero_recovers_coleHopf (Ω : Matrix (Fin 0) (Fin 0) ℂ)
    (D V A_g : Fin 0 → ℂ) (ρ S : ℝ → ℝ → ℝ) (x t : ℝ) :
    finiteGapQ 0 Ω D V A_g (-(S x t : ℂ) / 2) = (coleHopfQ S x t : ℂ) ∧
      finiteGapP 0 Ω D V A_g (ρ x t : ℂ) (-(S x t : ℂ) / 2) = (coleHopfP ρ S x t : ℂ) := by
  have hθ : ∀ X : Fin 0 → ℂ, thetaPaper 0 Ω X = 1 := thetaPaper_zero_eq_one Ω
  refine ⟨?_, ?_⟩
  · simp only [finiteGapQ, hθ, coleHopfQ_apply]
    have hexp_arg : -(S x t : ℂ) / 2 = ((-S x t / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp_arg, ← Complex.ofReal_exp]
    ring
  · simp only [finiteGapP, hθ, coleHopfP_apply]
    have hexp_arg : -(-(S x t : ℂ) / 2) = ((S x t / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp_arg, ← Complex.ofReal_exp]
    push_cast
    ring

/-- Phase-cancellation identity for `finiteGapQ * finiteGapP` in genus `0`: with the corrected
opposite phase `-Φ` in `finiteGapP`, `finiteGapQ 0 Ω D V A_g Φ * finiteGapP 0 Ω D V A_g ρ₀ Φ =
-2 ρ₀` is independent of `Φ` (whereas using `+Φ` in both factors would leave a spurious `exp(2 Φ)`
factor). -/
theorem finiteGap_genusZero_product (Ω : Matrix (Fin 0) (Fin 0) ℂ)
    (D V A_g : Fin 0 → ℂ) (ρ₀ Φ : ℂ) :
    finiteGapQ 0 Ω D V A_g Φ * finiteGapP 0 Ω D V A_g ρ₀ Φ = -2 * ρ₀ := by
  have hθ : ∀ X : Fin 0 → ℂ, thetaPaper 0 Ω X = 1 := thetaPaper_zero_eq_one Ω
  have hexp : Complex.exp Φ * Complex.exp (-Φ) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [finiteGapQ, finiteGapP, hθ]
  calc
    1 * 1 / (1 * 1) * Complex.exp Φ * ((-2 : ℂ) * ρ₀ * (1 * 1) / (1 * 1) * Complex.exp (-Φ))
      = -2 * ρ₀ * (Complex.exp Φ * Complex.exp (-Φ)) := by ring
    _ = -2 * ρ₀ := by rw [hexp, mul_one]

/-- Genus-`0` Hamilton–Jacobi phase connection (lines 615–616): if real fields `(ρ, v, S)`
satisfy the Hamilton–Jacobi relations `∂_x S = v` and `∂_t S = ρ - v^2 / 2`, then the genus-`0`
oscillatory phase `Φ(x, t) = -S(x, t) / 2` satisfies `∂_x Φ = i (i v / 2)` (`= i k₀`) and
`∂_t Φ = -(ρ / 2 - v^2 / 4)`. -/
theorem genusZero_hj_phase_connection {ρ v S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hSx : HasDerivAt (fun y ↦ S y t) (v x t) x)
    (hSt : HasDerivAt (fun s ↦ S x s) (ρ x t - (v x t) ^ 2 / 2) t) :
    HasDerivAt (fun y : ℝ ↦ -(S y t : ℂ) / 2)
        (Complex.I * (Complex.I * (v x t : ℂ) / 2)) x ∧
      HasDerivAt (fun s : ℝ ↦ -(S x s : ℂ) / 2)
        (-((ρ x t : ℂ) / 2 - (v x t : ℂ) ^ 2 / 4)) t := by
  have hx_c : HasDerivAt (fun y : ℝ ↦ (S y t : ℂ)) (v x t : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hSx
  have ht_c : HasDerivAt (fun s : ℝ ↦ (S x s : ℂ)) ((ρ x t - (v x t) ^ 2 / 2 : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hSt
  refine ⟨?_, ?_⟩
  · have h1 := hx_c.neg.div_const (2 : ℂ)
    convert h1 using 1
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((v x t : ℂ) / 2) * hI
  · have h1 := ht_c.neg.div_const (2 : ℂ)
    convert h1 using 1
    push_cast
    ring

end FiniteGapSolutions

/-! ### Counterexamples for Printed Section 5.2 Discrepancies -/

section Section52ErrataCounterexamples

private lemma thetaPaper_one_I_real_ne_zero (x : ℝ) :
    thetaPaper 1 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ (x : ℂ)) ≠ 0 := by
  let z : Fin 1 → ℂ := fun _ ↦ (x : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)
  let f : ℤ → ℝ := fun k ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2 + (k : ℝ) * x)
  have hexp_eq : ∀ k : ℤ, Complex.exp ((Real.pi : ℂ) * Complex.I * Complex.I * (k : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
        ((x : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))) = ((f k : ℝ) : ℂ) := by
    intro k; dsimp only [f]; rw [Complex.ofReal_exp]; congr 1
    have h1 : (Real.pi : ℂ) * Complex.I * Complex.I * (k : ℂ) ^ 2 =
        -((Real.pi : ℂ) * (k : ℂ) ^ 2) := by
      rw [mul_assoc (Real.pi : ℂ) Complex.I Complex.I, Complex.I_mul_I]; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
        ((x : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) = (k : ℂ) * (x : ℂ) := by
      calc
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((x : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))
          = (k : ℂ) * (x : ℂ) *
              ((2 * (Real.pi : ℂ) * Complex.I) / (2 * (Real.pi : ℂ) * Complex.I)) := by ring
        _ = (k : ℂ) * (x : ℂ) := by rw [div_self two_pi_I_ne_zero, mul_one]
    rw [h1, h2]; push_cast; ring
  have hs_fin := summable_riemannThetaTerm 1 Matrix.IsSiegelUpperHalf.I_smul_one z
  have hs_c : Summable (fun k : ℤ ↦ ((f k : ℝ) : ℂ)) := by
    refine ((Equiv.summable_iff (Equiv.funUnique (Fin 1) ℤ).symm).mpr hs_fin).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [riemannThetaTerm_apply, quadOmega_apply, bilinOmega_apply, complexDot_apply,
      complexDot_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
      dotProduct, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Equiv.funUnique_symm_apply, uniqueElim_const, z]
    rw [← hexp_eq k]; congr 1; ring
  have hs_re : Summable f := (Complex.reCLM.summable hs_c).congr fun k ↦ by simp
  have hsum_pos : 0 < ∑' k : ℤ, f k :=
    hs_re.tsum_pos (fun k ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hval : thetaPaper 1 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ (x : ℂ)) =
      ∑' k : ℤ, ((f k : ℝ) : ℂ) := by
    rw [thetaPaper_def, riemannTheta_I_smul_one_eq_prod, Fin.prod_univ_one]
    congr 1; ext k; exact hexp_eq k
  rw [hval]; intro hzero
  have hre := congrArg Complex.re hzero
  rw [Complex.re_tsum hs_c, show ∑' k : ℤ, (((f k : ℝ) : ℂ)).re = ∑' k : ℤ, f k from rfl,
    Complex.zero_re] at hre
  exact hsum_pos.ne' hre

/-- Concrete counterexamples refuting the printed Eq. `(5.44)` (`WhithamArxiv2.tex:581–583`):
1. At genus `g = 1`, `Ω = i • 1`, `D = 0`, `V = 1`, `A_g = 0`, `A_upper = 1`, `A_lower = 1`,
   `m = 1`, `γ = 1`, `gVal = 0`, `intOmegaN = 0`: every theta denominator is nonzero, `finiteGapM`
   is strictly `b`-cycle invariant, whereas `finiteGapMPrinted` picks up an uncancelled
   `exp (-1) ≠ 1` in entry `(0, 0)` because row 1 puts `-V` in both numerator and denominator.
2. At genus `g = 0`, `finiteGapMPrinted` fails the Section 5.1 jump `M_- = M_+ * sdCutJump h₀` for
   all `h₀ : ℂ`, and its sheet-swap matrix `[[0, exp (-i h₀)], [exp (i h₀), 0]]` has determinant
   `-1 ≠ 1 = (sdCutJump h₀).det`. -/
theorem printed_eq5_44_finiteGapM_counterexample :
    let Ω : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • 1
    let D : Fin 1 → ℂ := 0
    let V : Fin 1 → ℂ := 1
    let A_g : Fin 1 → ℂ := 0
    let A_upper : Fin 1 → ℂ := 1
    let A_lower : Fin 1 → ℂ := 1
    let m : Fin 1 → ℤ := 1
    let mc : Fin 1 → ℂ := fun i ↦ (m i : ℂ)
    let B := periodMatrixB 1 Ω
    (thetaPaper 1 Ω (A_upper + D) ≠ 0 ∧ thetaPaper 1 Ω (A_lower + D) ≠ 0 ∧
      thetaPaper 1 Ω (A_g + D) ≠ 0 ∧ thetaPaper 1 Ω (A_g - V + D) ≠ 0 ∧
      thetaPaper 1 Ω (A_upper - V + D) ≠ 0 ∧
      thetaPaper 1 Ω (A_upper + B.mulVec mc - V + D) ≠ 0 ∧
      finiteGapM 1 Ω D V A_g (A_upper + B.mulVec mc) (A_lower - B.mulVec mc) 1
          (0 + complexDot 1 mc A_g) (0 + complexDot 1 mc V) =
        finiteGapM 1 Ω D V A_g A_upper A_lower 1 0 0 ∧
      (finiteGapMPrinted 1 Ω D V A_g (A_upper + B.mulVec mc) (A_lower - B.mulVec mc)
          (0 + complexDot 1 mc A_g) (0 + complexDot 1 mc V)) 0 0 = Complex.exp (-1) ∧
      (finiteGapMPrinted 1 Ω D V A_g A_upper A_lower 0 0) 0 0 = 1 ∧
      finiteGapMPrinted 1 Ω D V A_g (A_upper + B.mulVec mc) (A_lower - B.mulVec mc)
          (0 + complexDot 1 mc A_g) (0 + complexDot 1 mc V) ≠
        finiteGapMPrinted 1 Ω D V A_g A_upper A_lower 0 0) ∧
    (∀ (Ω₀ : Matrix (Fin 0) (Fin 0) ℂ) (D₀ V₀ A₀ A_plus A_minus : Fin 0 → ℂ)
        (gPlus gMinus intNPlus intNMinus h₀ : ℂ),
        gPlus + gMinus = Complex.I * h₀ → intNPlus + intNMinus = 0 →
        finiteGapMPrinted 0 Ω₀ D₀ V₀ A₀ A_minus A_plus gMinus intNMinus ≠
          finiteGapMPrinted 0 Ω₀ D₀ V₀ A₀ A_plus A_minus gPlus intNPlus * sdCutJump h₀) ∧
    (∀ h₀ : ℂ,
      (Matrix.matrixTwo 0 (Complex.exp (-Complex.I * h₀)) (Complex.exp (Complex.I * h₀)) 0).det =
        -1 ∧ (sdCutJump h₀).det = 1 ∧ (-1 : ℂ) ≠ 1) := by
  intro Ω D V A_g A_upper A_lower m mc B
  have h1 := thetaPaper_one_I_real_ne_zero 1
  have h0 := thetaPaper_one_I_real_ne_zero 0
  have hm1 := thetaPaper_one_I_real_ne_zero (-1)
  have hdenUp : thetaPaper 1 Ω (A_upper + D) ≠ 0 := by
    rwa [show A_upper + D = fun _ ↦ ((1 : ℝ) : ℂ) by ext i; simp [A_upper, D]]
  have hdenLo : thetaPaper 1 Ω (A_lower + D) ≠ 0 := by
    rwa [show A_lower + D = fun _ ↦ ((1 : ℝ) : ℂ) by ext i; simp [A_lower, D]]
  have hdenAg : thetaPaper 1 Ω (A_g + D) ≠ 0 := by
    rwa [show A_g + D = fun _ ↦ ((0 : ℝ) : ℂ) by ext i; simp [A_g, D]]
  have hdenAgV : thetaPaper 1 Ω (A_g - V + D) ≠ 0 := by
    rwa [show A_g - V + D = fun _ ↦ ((-1 : ℝ) : ℂ) by ext i; simp [A_g, V, D]]
  have hdenUpV : thetaPaper 1 Ω (A_upper - V + D) ≠ 0 := by
    rwa [show A_upper - V + D = fun _ ↦ ((0 : ℝ) : ℂ) by ext i; simp [A_upper, V, D]]
  have hshiftArg : A_upper + B.mulVec mc - V + D =
      (fun _ ↦ ((0 : ℝ) : ℂ)) + B.mulVec mc +
        fun i ↦ 2 * (Real.pi : ℂ) * Complex.I * ((0 : Fin 1 → ℤ) i : ℂ) := by
    ext i; simp [A_upper, V, D]
  have hdenShift : thetaPaper 1 Ω (A_upper + B.mulVec mc - V + D) ≠ 0 := by
    rw [hshiftArg, thetaPaper_add_periodB 1 Matrix.IsSiegelUpperHalf.I_smul_one _ m 0]
    exact mul_ne_zero (Complex.exp_ne_zero _) h0
  have hM_inv := finiteGapM_bCycle_invariant 1 Matrix.IsSiegelUpperHalf.I_smul_one
    D V A_g A_upper A_lower m 1 0 0 hdenUp hdenLo
  have hdot0 : complexDot 1 mc A_g = 0 := by simp [complexDot_apply, A_g]
  have hdot1 : complexDot 1 mc V = 1 := by simp [complexDot_apply, mc, m, V]
  have htheta_DV : thetaPaper 1 Ω (D - V) = thetaPaper 1 Ω (A_g - V + D) := by
    congr 1; ext i; simp [D, A_g]
  have hP_shift :
      (finiteGapMPrinted 1 Ω D V A_g (A_upper + B.mulVec mc) (A_lower - B.mulVec mc)
          (0 + complexDot 1 mc A_g) (0 + complexDot 1 mc V)) 0 0 = Complex.exp (-1) := by
    dsimp only [finiteGapMPrinted]
    rw [Matrix.matrixTwo_zero_zero]
    rw [show A_g + (A_upper + B.mulVec mc) - V + D = A_upper + B.mulVec mc - V + D by
        ext i; simp [A_g],
      htheta_DV, hdot0, hdot1, mul_comm (thetaPaper 1 Ω (A_g - V + D)),
      div_self (mul_ne_zero hdenShift hdenAgV), one_mul]
    congr 1; ring
  have hP_unsh : (finiteGapMPrinted 1 Ω D V A_g A_upper A_lower 0 0) 0 0 = 1 := by
    dsimp only [finiteGapMPrinted]
    rw [Matrix.matrixTwo_zero_zero]
    simp only [sub_zero, Complex.exp_zero, mul_one]
    rw [show A_g + A_upper - V + D = A_upper - V + D by ext i; simp [A_g], htheta_DV,
      mul_comm (thetaPaper 1 Ω (A_g - V + D)), div_self (mul_ne_zero hdenUpV hdenAgV)]
  have hexp_ne : Complex.exp (-1 : ℂ) ≠ 1 := by
    intro h; have hre := congrArg Complex.re h
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.one_re] at hre
    have hlt := Real.exp_strictMono (show (-1 : ℝ) < 0 by norm_num)
    rw [hre, Real.exp_zero] at hlt; exact lt_irrefl 1 hlt
  have hP_ne :
      finiteGapMPrinted 1 Ω D V A_g (A_upper + B.mulVec mc) (A_lower - B.mulVec mc)
          (0 + complexDot 1 mc A_g) (0 + complexDot 1 mc V) ≠
        finiteGapMPrinted 1 Ω D V A_g A_upper A_lower 0 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    rw [hP_shift, hP_unsh] at h00; exact hexp_ne h00
  refine ⟨⟨hdenUp, hdenLo, hdenAg, hdenAgV, hdenUpV, hdenShift, hM_inv, hP_shift, hP_unsh,
      hP_ne⟩, ?_, ?_⟩
  · intro Ω₀ D₀ V₀ A₀ A_plus A_minus gPlus gMinus intNPlus intNMinus h₀ hg_cut hN_cut hjump
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hjump
    dsimp only [finiteGapMPrinted] at h00
    rw [sdCutJump_eq, Matrix.matrixTwo_mul, Matrix.matrixTwo_zero_zero,
      Matrix.matrixTwo_zero_zero] at h00
    simp only [thetaPaper_zero_eq_one, one_mul, div_one, mul_zero, zero_add] at h00
    rw [show gMinus - intNMinus = -gPlus + intNPlus + Complex.I * h₀ by
        linear_combination hg_cut - hN_cut,
      Complex.exp_add] at h00
    have hzero : 2 * (Complex.exp (-gPlus + intNPlus) * Complex.exp (Complex.I * h₀)) = 0 := by
      linear_combination h00
    exact (mul_ne_zero two_ne_zero
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))) hzero
  · intro h₀; refine ⟨?_, ?_, by norm_num⟩
    · rw [Matrix.det_matrixTwo, zero_mul, zero_sub, ← Complex.exp_add]; simp
    · rw [sdCutJump_eq, Matrix.det_matrixTwo, zero_mul, zero_sub, mul_neg, neg_neg,
        ← Complex.exp_add]; simp

/-- Counterexample refuting (i) the printed scalar phase in Eq. `(5.45)` (`WhithamArxiv2.tex:591`),
where `E_printed x t k = [[0, exp(i x k - t k^2)], [k exp(i x k - t k^2), 0]]` satisfies
`∂_x E_printed * inv2x2 E_printed = (i k) • 1 ≠ laxU q p k` for every `k ≠ 0` and all `q, p : ℂ`,
and (ii) Eq. `(5.49)`'s omitted `i` factor (`(i / 2) • [σ_z, [[0, -(-8)/8], [1, 0]]] ≠
  laxU 1 (-8) 0`). -/
theorem printed_eq5_45_49_asymptotic_counterexample :
    let E_printed : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun x t k ↦
      Matrix.matrixTwo 0 (Complex.exp (Complex.I * (x : ℂ) * k - (t : ℂ) * k ^ 2))
        (k * Complex.exp (Complex.I * (x : ℂ) * k - (t : ℂ) * k ^ 2)) 0
    (∀ (x t : ℝ) (k q p : ℂ), k ≠ 0 →
      Matrix.HasEntryDerivAt (fun y ↦ E_printed y t k)
        ((Complex.I * k) • E_printed x t k) x ∧
      ((Complex.I * k) • E_printed x t k) * inv2x2 (E_printed x t k) = (Complex.I * k) • 1 ∧
      ((Complex.I * k) • E_printed x t k) * inv2x2 (E_printed x t k) ≠ laxU q p k) ∧
    ((Complex.I / 2) • Matrix.adCommutator pauliZ (Matrix.matrixTwo 0 (-(-8 : ℂ) / 8) 1 0) ≠
      laxU 1 (-8) 0) := by
  intro E_printed; refine ⟨?_, ?_⟩
  · intro x t k q p hk
    have hx_c : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
    have harg : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ) * k - (t : ℂ) * k ^ 2)
        (Complex.I * k) x := by
      simpa [mul_assoc] using ((hx_c.const_mul Complex.I).mul_const k).sub_const ((t : ℂ) * k ^ 2)
    have hexp := (Complex.hasDerivAt_exp _).comp x harg
    have hderiv : Matrix.HasEntryDerivAt (fun y ↦ E_printed y t k)
        ((Complex.I * k) • E_printed x t k) x := by
      dsimp only [E_printed]; rw [Matrix.matrixTwo_smul, Matrix.hasEntryDerivAt_matrixTwo_iff]
      refine ⟨by simpa using hasDerivAt_const x (0 : ℂ), ?_, ?_,
        by simpa using hasDerivAt_const x (0 : ℂ)⟩
      · exact (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by rw [smul_eq_mul, mul_comm])
      · exact ((hexp.const_mul k).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [smul_eq_mul]; ring)
    have hdet : (E_printed x t k).det ≠ 0 := by
      dsimp only [E_printed]; rw [Matrix.det_matrixTwo, zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hk (Complex.exp_ne_zero _))
    have hprod : ((Complex.I * k) • E_printed x t k) * inv2x2 (E_printed x t k) =
        (Complex.I * k) • 1 := by rw [Matrix.smul_mul, mul_inv2x2 hdet]
    refine ⟨hderiv, hprod, fun h ↦ ?_⟩
    rw [hprod] at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, laxU_def,
      Matrix.matrixTwo_zero_zero] at h00
    exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hk)
      (by linear_combination h00 : (3 / 2 : ℂ) * Complex.I * k = 0)
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    rw [pauliZ_def, Matrix.adCommutator_matrixTwo, Matrix.matrixTwo_smul, laxU_def,
      Matrix.matrixTwo_zero_one, Matrix.matrixTwo_zero_one] at h01
    norm_num at h01; exact absurd (congrArg Complex.im h01) (by norm_num)

/-- Concrete genus-`0` counterexample refuting the printed `(\Psi_1)_{12}` prefactor `\rho_0` in
Eq. `(5.46)` (`\ref{Psi1}`, line 593) and Eq. `(5.49)` (line 604) relative to
`(\Psi_1)_{12} = i p / 8` and Eq. `(5.51)` (`\ref{pNLSoscill}`, line 610), and refuting the printed
`-ω₀ dt` exponent sign in `p` (line 610): for `(ρ, v) = (1, 0)`, `S(x, t) = t`, the opposite-sign
fields `(q, p) = (e^{-t/2}, -2 e^{t/2})` match `finiteGapQ` and `finiteGapP` and satisfy
`IsRealNLSSolutionOn` and `q * p = -2`, whereas the printed same-sign field
`p_printed = -2 e^{-t/2}` violates both `q * p = -2` and `IsRealNLSSolutionOn`. -/
theorem printed_eq5_44_48_psi1_and_sign_counterexample :
    let Ω : Matrix (Fin 0) (Fin 0) ℂ := 0
    let zeroVec : Fin 0 → ℂ := 0
    let θ := thetaPaper 0 Ω
    let psi12Printed : ℂ :=
      1 * (θ (zeroVec - zeroVec + zeroVec) * θ zeroVec) /
        (θ (zeroVec - zeroVec) * θ (zeroVec + zeroVec)) * Complex.exp 0
    let p0 : ℂ := finiteGapP 0 Ω zeroVec zeroVec zeroVec 1 0
    let qFin : ℝ → ℝ → ℝ := fun x t ↦ coleHopfQ (fun _ s ↦ s) x t
    let pCorrected : ℝ → ℝ → ℝ := fun x t ↦ coleHopfP (fun _ _ ↦ 1) (fun _ s ↦ s) x t
    let pPrinted : ℝ → ℝ → ℝ := fun _ t ↦ -2 * Real.exp (-t / 2)
    psi12Printed ≠ -p0 / 8 ∧
      ((1 : ℂ) / 4) * (θ (zeroVec - zeroVec + zeroVec) * θ zeroVec) /
          (θ (zeroVec - zeroVec) * θ (zeroVec + zeroVec)) * Complex.exp 0 =
        -p0 / 8 ∧
      (∀ x t : ℝ, (qFin x t : ℂ) = finiteGapQ 0 Ω zeroVec zeroVec zeroVec (-(t : ℂ) / 2) ∧
        (pCorrected x t : ℂ) = finiteGapP 0 Ω zeroVec zeroVec zeroVec 1 (-(t : ℂ) / 2)) ∧
      IsRealNLSSolutionOn qFin pCorrected Set.univ Set.univ ∧
      (∀ x t : ℝ, qFin x t * pCorrected x t = -2) ∧
      qFin 0 1 * pPrinted 0 1 ≠ -2 ∧
      ¬ IsRealNLSSolutionOn qFin pPrinted Set.univ Set.univ := by
  intro Ω zeroVec θ psi12Printed p0 qFin pCorrected pPrinted
  have hθ : ∀ X : Fin 0 → ℂ, θ X = 1 := thetaPaper_zero_eq_one Ω
  have hpsi : psi12Printed = 1 := by simp [psi12Printed, hθ]
  have hp0 : p0 = -2 := by simp [p0, finiteGapP, thetaPaper_zero_eq_one]
  have hrec : ∀ x t : ℝ,
      (qFin x t : ℂ) = finiteGapQ 0 Ω zeroVec zeroVec zeroVec (-(t : ℂ) / 2) ∧
      (pCorrected x t : ℂ) = finiteGapP 0 Ω zeroVec zeroVec zeroVec 1 (-(t : ℂ) / 2) := by
    intro x t
    have hfg := finiteGap_genusZero_recovers_coleHopf Ω zeroVec zeroVec zeroVec
      (fun _ _ ↦ 1) (fun _ s ↦ s) x t
    exact ⟨hfg.1.symm, hfg.2.symm⟩
  have hqt : ∀ x t : ℝ, HasDerivAt (fun s : ℝ ↦ qFin x s) (-(1 / 2 : ℝ) * Real.exp (-t / 2)) t :=
    fun x t ↦ (((hasDerivAt_id t).neg.div_const (2 : ℝ)).exp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp [qFin]; rw [coleHopfQ_apply])).congr_deriv
      (by simp [Pi.neg_apply]; ring)
  have hpt_cor : ∀ x t : ℝ, HasDerivAt (fun s : ℝ ↦ pCorrected x s) (-Real.exp (t / 2)) t :=
    fun x t ↦ (((((hasDerivAt_id t).div_const (2 : ℝ)).exp).const_mul
      (-2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp [pCorrected]; rw [coleHopfP_apply]; ring)
      ).congr_deriv (by simp; ring)
  have hnls_cor : IsRealNLSSolutionOn qFin pCorrected Set.univ Set.univ := by
    rw [isRealNLSSolutionOn_def]; intro x _ t _
    have hq_eq : (fun y : ℝ ↦ qFin y t) = fun _ ↦ Real.exp (-t / 2) :=
      funext fun y ↦ by dsimp [qFin]; rw [coleHopfQ_apply]
    have hp_eq : (fun y : ℝ ↦ pCorrected y t) = fun _ ↦ -2 * Real.exp (t / 2) :=
      funext fun y ↦ by dsimp [pCorrected]; rw [coleHopfP_apply]; ring
    have hq_d : deriv (fun y ↦ qFin y t) = fun _ ↦ 0 := by
      rw [hq_eq]; exact funext fun _ ↦ deriv_const _ _
    have hp_d : deriv (fun y ↦ pCorrected y t) = fun _ ↦ 0 := by
      rw [hp_eq]; exact funext fun _ ↦ deriv_const _ _
    have hexp : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
    refine ⟨by rw [hq_eq]; exact differentiableAt_const _,
      by rw [hq_d]; exact differentiableAt_const _, (hqt x t).differentiableAt,
      by rw [hp_eq]; exact differentiableAt_const _,
      by rw [hp_d]; exact differentiableAt_const _, (hpt_cor x t).differentiableAt, ?_, ?_⟩
    · rw [(hqt x t).deriv, hq_d, deriv_const, zero_add]
      dsimp [qFin, pCorrected]; rw [coleHopfQ_apply, coleHopfP_apply]
      linear_combination (1 / 2 : ℝ) * Real.exp (-t / 2) * hexp
    · rw [(hpt_cor x t).deriv, hp_d, deriv_const, neg_zero, zero_sub]
      dsimp [qFin, pCorrected]; rw [coleHopfQ_apply, coleHopfP_apply]
      linear_combination Real.exp (t / 2) * hexp
  have hprod_cor : ∀ x t : ℝ, qFin x t * pCorrected x t = -2 := fun x t ↦ by
    have hexp : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
    dsimp [qFin, pCorrected]; rw [coleHopfQ_apply, coleHopfP_apply]; linear_combination -2 * hexp
  have hprod_pr : qFin 0 1 * pPrinted 0 1 ≠ -2 := fun h ↦ by
    have hexp : Real.exp (-(1 : ℝ) / 2) * Real.exp (-(1 : ℝ) / 2) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    have hval : qFin 0 1 * pPrinted 0 1 = -2 * Real.exp (-1) := by
      dsimp [qFin, pPrinted]; rw [coleHopfQ_apply]; linear_combination -2 * hexp
    rw [hval] at h
    have hexp1 : Real.exp (-1 : ℝ) = 1 := by linarith
    have hlt := Real.exp_strictMono (show (-1 : ℝ) < 0 by norm_num)
    rw [hexp1, Real.exp_zero] at hlt; exact lt_irrefl 1 hlt
  have hnot_pr : ¬ IsRealNLSSolutionOn qFin pPrinted Set.univ Set.univ := fun hnls ↦ by
    rw [isRealNLSSolutionOn_def] at hnls
    obtain ⟨_, _, _, _, _, _, _, hp_pde⟩ := hnls 0 (Set.mem_univ 0) 0 (Set.mem_univ 0)
    have hpt0 : HasDerivAt (fun s : ℝ ↦ pPrinted 0 s) 1 0 :=
      ((((hasDerivAt_id (0 : ℝ)).neg.div_const (2 : ℝ)).exp).const_mul
        (-2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
        (by simp; norm_num)
    have hp_d : deriv (fun y : ℝ ↦ pPrinted y 0) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [hpt0.deriv, hp_d, deriv_const] at hp_pde
    dsimp [qFin, pPrinted] at hp_pde; rw [coleHopfQ_apply] at hp_pde; norm_num at hp_pde
  refine ⟨?_, ?_, hrec, hnls_cor, hprod_cor, hprod_pr, hnot_pr⟩
  · rw [hpsi, hp0]; norm_num
  · simp [hθ, hp0]; norm_num

/-- Counterexample witnessing the normalization and constant mismatches among Eq. `(5.34)`
(`dΩ_t / dz ~ ±z`), Eq. `(5.47)` (`\ref{LArgeOmegaXP}`, `Ω_t(z) = ±(2 z^2 - ω₀) + O(1/z)`),
line 615 (`genusZeroOmega0 ρ v = 2 ρ - v^2 / 4`), and the Cole–Hopf dispersionless phase rate
`∂_t(-S/2) = -(ρ/2 - v^2/4)`. -/
theorem printed_eq5_45_omega0_normalization_counterexample :
    ((1 : ℂ) + Complex.I * 0 / 2) * 1 / 2 ≠ 2 * (1 : ℂ) ^ 2 ∧
      ((1 : ℂ) - 0 ^ 2 / 2) ≠ (genusZeroOmega0 1 0 : ℂ) ∧
      ((1 : ℝ) / 2 - 0 ^ 2 / 4) ≠ (genusZeroOmega0 1 0).re ∧
      ¬ IsRealNLSSolutionOn (fun _ t ↦ Real.exp (-2 * t))
          (fun _ t ↦ -2 * Real.exp (2 * t)) Set.univ Set.univ := by
  refine ⟨by norm_num, by dsimp only [genusZeroOmega0]; norm_num,
    by dsimp only [genusZeroOmega0]; norm_num, fun hnls ↦ ?_⟩
  rw [isRealNLSSolutionOn_def] at hnls
  obtain ⟨_, _, _, _, _, _, hq_pde, _⟩ := hnls 0 (Set.mem_univ 0) 0 (Set.mem_univ 0)
  have hqt0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 : ℝ) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).exp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
  have hq_d : deriv (fun y : ℝ ↦ Real.exp (-2 * 0)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  rw [hqt0.deriv, hq_d, deriv_const] at hq_pde; norm_num at hq_pde

end Section52ErrataCounterexamples

end Papers.arxiv_2307_09030

