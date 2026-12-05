module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2306_05833.ConvexRayGeometry
public import Papers.arxiv_2306_05833.IntegralFormulation3D
public import Papers.arxiv_2306_05833.PhaseAndPlanck
public import Papers.arxiv_2306_05833.Stratified1D

/-!
# Counterexamples for Compiled-Source Formula Discrepancies (`arXiv:2306.05833v1`)

Compiling Lean counterexamples on genuine canonical carriers demonstrating the 7 formula
discrepancies recorded in `README.md#formalization-notes` for
`scatteringPHT.tex` (`arXiv:2306.05833v1`):

1. `erratum1_source_prefactor_counterexample`: Eqs. `\eqref{RTa}` (line 263) and
   `\eqref{ssource}` (line 290) multiply $\beta_\nu \bm\omega \cdot \mathbf{K}_\nu$ by
   $(1 - a_\nu)$ instead of $a_\nu$.
2. `erratum2_flux_sign_counterexample`: Eq. `\eqref{gen1}` (lines 325, 332) writes
   $(\bm y - \bm x)$ instead of $(\bm x - \bm y)$ in $\mathbf{K}^E_\nu$ and
   $\mathcal{K}[\mathcal{S}_\nu]$, negating the radiative flux vector.
3. `erratum3_incoming_direction_counterexample`: Eqs. `\eqref{SE1}` (line 304), `\eqref{SE23}`
   (line 310), `\eqref{SEE1}` (lines 367, 383), and `\eqref{REE1}` (lines 390, 404) pass
   $(\bm y - \bm x)/|\bm y - \bm x|$ instead of the incoming ray direction
   $(\bm x - \bm y)/|\bm x - \bm y|$ into $Q_\nu$ and $\mathcal{S}_\nu$.
4. `erratum4_unnormalized_reflected_direction_counterexample`: Eq. `\eqref{REE1}` (lines 391,
   394, 403) uses $|\bm y - \bm x|^3$ instead of $|\bm y - \bm x|^4$ in $\mathbf{K}^E_{\nu,1}$ and
   unnormalized $(\bm x - \bm x'_n)$ instead of $(\bm x - \bm x'_n)/|\bm x - \bm x'_n|$ in
   $\mathbf{K}^E_{\nu,2}$ and $\bar{\mathcal{K}}[\mathcal{S}_\nu]$, violating
   $\|\mathbf{K}_\nu\| \le J_\nu$ when $|\bm x - \bm x'_n| > 1$.
5. `erratum5_rayleigh_normalization_counterexample`: Eqs. 466 and 469 write $\frac{3}{16}$
   instead of $\frac{3}{8}$ in the azimuthal Rayleigh phase function, yielding
   $\frac{1}{2} \int_{-1}^1 p_\nu(\mu, \mu')\,\mathrm{d}\mu' = \frac{1 + b_\nu}{2} \ne 1$ for
   $b_\nu < 1$ (contradicting eq. 473).
6. `erratum6_stratifiedP_prefactor_counterexample`: Eq. `\eqref{DefPRS}` (line 496) omits the
   $\kappa_\nu a_\nu$ factor in $\mathcal{P}_\nu(\tau)$ required by `\eqref{RTSlab1}` (line 435).
7. `erratum7_green_kernel_and_refl_sign_counterexample`: Eqs. `\eqref{source}` (lines 520–522) and
   `\eqref{algo:two}` (lines 532–544) write $E_3$ instead of $E_i$ in $F_i(\tau, t)$, evaluate
   $\mathcal{R}^n_\nu(\tau), \mathcal{P}^n_\nu(\tau)$ at $\tau$ instead of $t$, and negate the
   upward reflected term in $K^{n+1}_\nu(\tau)$ for $r_\nu > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open KineticTransport MeasureTheory Metric Set
open scoped Interval Real InnerProductSpace

/-! ### Erratum 1: `(1 - a_ν)` vs `a_ν` in `\eqref{RTa}` and `\eqref{ssource}` -/

/-- Counterexample showing that the literal `\eqref{ssource}` formula
`κ * (1 - a) * (B + β * ⟪ω, K⟫) + κ * a * J` disagrees with the true source `rteSource3D`
derived from `\eqref{onea}` whenever `a ≠ 1 / 2` and `β * ⟪ω, K⟫ ≠ 0`. -/
theorem erratum1_source_prefactor_counterexample :
    let κ : ℝ := 1
    let a : ℝ := 1 / 4
    let β : ℝ := 1 / 2
    let B : ℝ := 1
    let J : ℝ := 1
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let ω : UnitSphere 3 := ⟨e₀, by simp [e₀]⟩
    let K : EuclideanSpace ℝ (Fin 3) := (1 / 3 : ℝ) • e₀
    let literalSource : ℝ := κ * (1 - a) * (B + β * ⟪ω.1, K⟫_ℝ) + κ * a * J
    0 < a ∧ a < 1 ∧ 0 < β ∧ β < 1 ∧ ‖K‖ ≤ J ∧
      literalSource ≠ rteSource3D κ a β B J K ω := by
  intro κ a β B J e₀ ω K literalSource
  have hinner : ⟪ω.1, K⟫_ℝ = 1 / 3 := by
    simp [ω, K, e₀, inner_smul_right]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnormK : ‖K‖ ≤ J := by
    rw [show K = (1 / 3 : ℝ) • e₀ from rfl, norm_smul,
      Real.norm_of_nonneg (by norm_num), he₀]
    norm_num [J]
  refine ⟨by norm_num [a], by norm_num [a], by norm_num [β], by norm_num [β], hnormK, ?_⟩
  rw [rteSource3D_apply]
  dsimp only [literalSource]
  rw [hinner]
  norm_num [κ, a, β, B, J]

/-! ### Erratum 2: `(y - x)` vs `(x - y)` sign in `\eqref{gen1}` radiative flux -/

/-- Counterexample on the unit ball `B(0, 1) ⊆ ℝ³` showing that replacing `(x - y)` by `(y - x)`
in the volume flux integral (`\eqref{gen1}`, line 332) negates the true volume radiative flux
`volumeFlux3D Ω κ S x`. -/
theorem erratum2_flux_sign_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let x : EuclideanSpace ℝ (Fin 3) := 0
    let κ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ := fun _ ω ↦ max 0 (ω.1.ofLp 0)
    let literalVolFlux : EuclideanSpace ℝ (Fin 3) :=
      (4 * Real.pi)⁻¹ •
        ∫ y in Ω,
          ((S y (radialDir y x) * Real.exp (-segmentOpticalDepth κ x y)) / ‖y - x‖ ^ (3 : ℕ)) •
            (y - x)
    literalVolFlux = -volumeFlux3D Ω κ S x := by
  intro Ω x κ S literalVolFlux
  rw [volumeFlux3D_apply]
  dsimp only [literalVolFlux]
  rw [← smul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun
    (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1)).measurableSet
    fun (y : EuclideanSpace ℝ (Fin 3)) _ ↦ ?_
  simp only [x, zero_sub, sub_zero, smul_neg, neg_neg, mul_div_assoc]

/-! ### Erratum 3: Outgoing vs incoming direction in `\eqref{SE1}` and `\eqref{SE23}` -/

/-- Counterexample showing that evaluating the anisotropic source `S(y, ω)` at the outgoing
direction `radialDir x y` (`(y - x)/‖y - x‖`, as written in `\eqref{SE23}` line 310) instead of
the incoming ray direction `radialDir y x` (`(x - y)/‖x - y‖`) flips the sign of the flux
contribution. -/
theorem erratum3_incoming_direction_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 3) := 0
    let y : EuclideanSpace ℝ (Fin 3) := -e₀
    let K : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • e₀
    rteSource3D 1 (1 / 2) (1 / 2) 1 1 K (radialDir x y) ≠
      rteSource3D 1 (1 / 2) (1 / 2) 1 1 K (radialDir y x) := by
  intro e₀ x y K
  have hyx : y ≠ x := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
    simp [y, x, e₀] at h0
  have hnorm : ‖y - x‖ = 1 := by
    simp [y, x, e₀]
  have hxy : (radialDir x y).1 = -e₀ := by
    rw [coe_radialDir_of_ne hyx, hnorm]
    simp [y, x, e₀]
  have hyx_dir : (radialDir y x).1 = e₀ := by
    rw [radialDir_neg_eq hyx, hxy, neg_neg]
  rw [rteSource3D_apply, rteSource3D_apply, hxy, hyx_dir]
  have h1 : ⟪-e₀, K⟫_ℝ = -(1 / 2 : ℝ) := by
    simp [K, e₀, inner_neg_left, inner_smul_right]
  have h2 : ⟪e₀, K⟫_ℝ = 1 / 2 := by
    simp [K, e₀, inner_smul_right]
  rw [h1, h2]
  norm_num

/-! ### Erratum 4: Unnormalized `(x - x'_n)` in `\eqref{REE1}` violates `‖K‖ ≤ J` -/

/-- Counterexample showing that weighting a positive scalar radiance contribution `c > 0` by the
unnormalized displacement `x - x'` (as written in `\eqref{REE1}` lines 394, 403) instead of the
unit direction `(x - x') / ‖x - x'‖` violates the physical flux bound `‖K‖ ≤ J` whenever
`‖x - x'‖ > 1`. -/
theorem erratum4_unnormalized_reflected_direction_counterexample :
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let x : EuclideanSpace ℝ (Fin 3) := (-2 : ℝ) • e₂
    let x' : EuclideanSpace ℝ (Fin 3) := 0
    let c : ℝ := 1
    let unnormalizedFlux : EuclideanSpace ℝ (Fin 3) := c • (x - x')
    let normalizedFlux : EuclideanSpace ℝ (Fin 3) := c • (radialDir x' x).1
    c < ‖unnormalizedFlux‖ ∧ ‖normalizedFlux‖ ≤ c := by
  intro e₂ x x' c unnormalizedFlux normalizedFlux
  have hnorm_un : ‖unnormalizedFlux‖ = 2 := by
    dsimp only [unnormalizedFlux]
    rw [norm_smul, Real.norm_of_nonneg zero_le_one, one_mul]
    simp [x, x', e₂, norm_smul]
  have hnorm_n : ‖normalizedFlux‖ = 1 := by
    dsimp only [normalizedFlux]
    rw [norm_smul, Real.norm_of_nonneg zero_le_one, one_mul,
      mem_sphere_zero_iff_norm.mp (radialDir x' x).2]
  exact ⟨by linarith, by linarith⟩

/-! ### Erratum 5: `3 / 16` vs `3 / 8` Rayleigh factor in eqs. 466, 469, 473 -/

/-- Counterexample from `Stratified1D` showing that with the `3 / 16` prefactor written in eq. 469,
the half-range average of `compositePhase1D 0 0 μ` is `1 / 2 ≠ 1` (contradicting eq. 473). -/
theorem erratum5_rayleigh_normalization_counterexample (μ : ℝ) :
    (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, compositePhase1D 0 0 μ μ' ≠ 1 :=
  integral_compositePhase1D_zero_ne_one 0 μ

/-! ### Erratum 6: Missing `κ_ν a_ν` prefactor in `𝒫_ν(τ)` in `\eqref{DefPRS}` (line 496) -/

/-- Counterexample showing that the literal `\eqref{DefPRS}` formula
`(3 / 16) * (1 - b) * (-J + 3 * L)` disagrees with the consistent coefficient `stratifiedP`
required by `\eqref{RTSlab1}` whenever `κ * a ≠ 1` and `(1 - b) * (-J + 3 * L) ≠ 0`. -/
theorem erratum6_stratifiedP_prefactor_counterexample :
    let κ : ℝ := 2
    let a : ℝ := 1 / 4
    let b : ℝ := 0
    let J : ℝ := 1
    let L : ℝ := 2 / 3
    let literalP : ℝ := (3 / 16 : ℝ) * (1 - b) * (-J + 3 * L)
    0 < κ ∧ 0 < a ∧ a < 1 ∧ 0 ≤ L ∧ L ≤ J ∧ literalP ≠ stratifiedP κ a b J L := by
  intro κ a b J L literalP
  refine ⟨by norm_num [κ], by norm_num [a], by norm_num [a], by norm_num [L],
    by norm_num [L, J], ?_⟩
  rw [stratifiedP_apply]
  dsimp only [literalP]
  norm_num [κ, a, b, J, L]

/-! ### Erratum 7: Green's function index `E_3` vs `E_i` and reflection sign in `\eqref{source}` -/

/-- Counterexample showing that (1) replacing `E_i` by `E_3` in `F_i` (`\eqref{source}`, line 522)
alters the kernel (`expIntegral 1 1 ≠ expIntegral 3 1`), and (2) subtracting the upward reflected
kernel for `r_ν > 0` (`\eqref{algo:two}`, lines 539–540) negates a strictly positive term. -/
theorem erratum7_green_kernel_and_refl_sign_counterexample :
    expIntegral 1 1 ≠ expIntegral 3 1 ∧
      let r : ℝ := 1 / 2;
      -((r / 2) * expIntegral 2 3) ≠ (r / 2) * expIntegral 2 3 := by
  refine ⟨?_, ?_⟩
  · have h1 := expIntegral_recurrence 1 zero_lt_one
    have h2 := expIntegral_recurrence 2 zero_lt_one
    have h3pos := expIntegral_pos 3 zero_lt_one
    push_cast at h1 h2
    linarith
  · intro r
    have hpos : 0 < (r / 2) * expIntegral 2 3 :=
      mul_pos (by norm_num [r]) (expIntegral_pos 2 (by norm_num))
    linarith

end Papers.arxiv_2306_05833
