module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.DiscreteTorus.LocalLimit
public import Papers.arxiv_2311_14176.Concentration

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Continuum Limit Profile and Quantitative Hydrodynamic Limit on the Torus

Formalizes Proposition 2.5 (`pr:limit-profile`, `main.tex` lines 385–392, proved in Section 6 lines
881–892) and Corollary 2.6 (`cor:HDL`, `main.tex` lines 396–404, including the continuum periodic
heat flow $\partial_t \rho = \frac{1}{2} \Delta \rho$ on `UnitAddTorus (Fin d)`,
counterexamples to literal display discrepancies, and the sharp repaired Lipschitz hydrodynamic
limit) of Federico Sau, *Concentration and local smoothness of the averaging process*
(`arXiv:2311.14176v2`).

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.14176».exists_diffusive_concentration_sqrt_le`: diffusive $O(1 / N)$ bound
  for `Real.sqrt (avgFluctuationL2Sq d N (Pi.single 0 1) (t * N ^ 2))` on `t ∈ Set.Icc a b`.
* `Papers.«arxiv-2311.14176».exists_limit_profile_sup_le`,
  `Papers.«arxiv-2311.14176».csup_limit_profile_le`: Proposition 2.5 (`pr:limit-profile`).
* `Papers.«arxiv-2311.14176».torusHalfLaplacianFlow`,
  `Papers.«arxiv-2311.14176».hasDerivAt_torusHalfLaplacianFlow`,
  `Papers.«arxiv-2311.14176».tendsto_torusHalfLaplacianFlow_zero`: continuum heat flow
  $\partial_t \rho = \frac{1}{2} \Delta \rho$ on `UnitAddTorus (Fin d)`.
* `Papers.«arxiv-2311.14176».counterexample_hdl_div_pi`,
  `Papers.«arxiv-2311.14176».counterexample_hdl_oscillatory_continuous`,
  `Papers.«arxiv-2311.14176».exists_hydrodynamic_limit_lipschitz_le`,
  `Papers.«arxiv-2311.14176».csup_hydrodynamic_limit_lipschitz_le`,
  `Papers.«arxiv-2311.14176».exists_hydrodynamic_limit_of_lipschitz`: counterexamples and
  sharp repaired quantitative hydrodynamic limit (Corollary 2.6 `cor:HDL`).

## Source correspondence

* `main.tex` (`arXiv:2311.14176v2`):
  * Section 2.2 (Proposition 2.5 `pr:limit-profile`, Corollary 2.6 `cor:HDL`, lines 385–404).
  * Section 6 (proof of Proposition 2.5, lines 881–892).

## Formalization notes

* Corollary 2.6 (`cor:HDL`, `main.tex` lines 396–404):
  1. `Ψ ∈ C(𝕋^d_N)` is a notation slip for `Ψ ∈ C(𝕋^d)` (integrated over `𝕋^d` on line 402).
  2. The initial discrepancy writes `‖ξ / π - g(· / N) / π‖₁` instead of `‖ξ / π - g(· / N)‖₁`,
     dividing the macroscopic density `g` by `π ≡ N⁻ᵈ` a second time (`counterexample_hdl_div_pi`).
  3. Uniform `O(1 / N)` Riemann quadrature with a constant `C = C(a, b, d, g)` independent of
     `Ψ` fails over arbitrary continuous `Ψ ∈ C(𝕋^d)`, even for the fixed constant initial profile
     `g ≡ 1` (`counterexample_hdl_oscillatory_continuous`), and holds sharply under Lipschitz
     regularity (`exists_hydrodynamic_limit_lipschitz_le`,
     `exists_hydrodynamic_limit_of_lipschitz`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Complex Filter Laplacian MeasureTheory ProbabilityTheory Real Set Topology UnitAddTorus WithLp
open scoped BigOperators Convolution ENNReal Matrix

/-! ### 1. Diffusive Limit Profile (Proposition 2.5) -/

private lemma vecMul_pi_single_zero' {V : Type*} [Fintype V] [DecidableEq V] [Zero V]
    (M : Matrix V V ℝ) (y : V) :
    ((Pi.single 0 (1 : ℝ) : V → ℝ) ᵥ* M) y = M 0 y := by
  change ∑ u : V, (Pi.single 0 (1 : ℝ) : V → ℝ) u * M u y = M 0 y
  rw [Finset.sum_eq_single 0 (fun u _ hu ↦ by simp [hu])
    (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0)))]; simp

private lemma rpow_half_add_one_eq_sqrt_pow'' {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    t ^ ((d : ℝ) / 2 + 1) = √t ^ (d + 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; push_cast; ring

/-- Uniform diffusive $O(1 / N)$ fluctuation bound on compact intervals `t ∈ Set.Icc a b`
(`0 < a ≤ b`) deduced from `exists_concentration_bounds`. -/
theorem exists_diffusive_concentration_sqrt_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc a b →
        Real.sqrt (avgFluctuationL2Sq d N (Pi.single 0 1) (t * (N : ℝ) ^ 2)) ≤ C / (N : ℝ) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨B, hB, _, _, C₂, hC₂, N₁, hN₁, hconc⟩ := exists_concentration_bounds hd
  let m : ℝ := min 1 (√a ^ (d + 2))
  have hm_pos : 0 < m := lt_min zero_lt_one (pow_pos (Real.sqrt_pos.mpr ha) (d + 2))
  let M : ℝ := C₂ * Real.exp (B * b) / m
  let N₀ : ℕ := max N₁ (⌈1 / √a⌉₊ + 1)
  refine ⟨√M, Real.sqrt_pos.mpr (by positivity), N₀, hN₁.trans (le_max_left _ _),
    fun {N} _ hN {t} ht ↦ ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := hN₁.trans hN_ge_N₁
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let s : ℝ := t * (N : ℝ) ^ 2
  have hs0 : 0 ≤ s := mul_nonneg (ha.le.trans ht.1) (sq_nonneg _)
  have hsqrt_s : √a * (N : ℝ) ≤ √s := calc
    √a * (N : ℝ)
      = √a * √((N : ℝ) ^ 2) := by rw [Real.sqrt_sq hN_pos.le]
    _ = √(a * (N : ℝ) ^ 2) := (Real.sqrt_mul ha.le _).symm
    _ ≤ √s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _))
  have hdenom_ge : m * (N : ℝ) ^ (d + 2) ≤
      max (min ((N : ℝ) ^ (d + 2)) (s ^ ((d : ℝ) / 2 + 1))) 1 := by
    refine le_trans ?_ (le_max_left _ _)
    rw [rpow_half_add_one_eq_sqrt_pow'' hs0 d]
    refine le_min (mul_le_of_le_one_left (pow_nonneg hN_pos.le _) (min_le_left 1 _)) ?_
    calc
      m * (N : ℝ) ^ (d + 2)
        ≤ √a ^ (d + 2) * (N : ℝ) ^ (d + 2) :=
          mul_le_mul_of_nonneg_right (min_le_right 1 _) (pow_nonneg hN_pos.le _)
      _ = (√a * (N : ℝ)) ^ (d + 2) := (mul_pow _ _ _).symm
      _ ≤ √s ^ (d + 2) := pow_le_pow_left₀ (by positivity) hsqrt_s (d + 2)
  have hexp_rel_le1 : Real.exp (-2 * s / torusRelaxationTime N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (torusRelaxationTime_pos (N := N) (by omega)).le)
  have hexp_B_le : Real.exp (B * s / (N : ℝ) ^ (d + 2)) ≤ Real.exp (B * b) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      B * s / (N : ℝ) ^ (d + 2)
        ≤ B * (b * (N : ℝ) ^ 2) / (N : ℝ) ^ (d + 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)) hB.le)
            (by positivity)
      _ = (B * b) / (N : ℝ) ^ d := by rw [pow_add]; field_simp [hN_pos.ne']
      _ ≤ B * b := div_le_self (by positivity) (one_le_pow₀ hN_ge1)
  have hsq_bd : avgFluctuationL2Sq d N (Pi.single 0 1) s ≤ M / (N : ℝ) ^ 2 := by
    have hub := (hconc hN_ge_N₁ hs0).2
    have hmin_le1 : min 1 s ≤ 1 := min_le_left 1 s
    have hscale_le : torusDirichletScale d N s ≤ 1 / (m * (N : ℝ) ^ 2) := by
      rw [torusDirichletScale_def]
      calc
        (N : ℝ) ^ d * Real.exp (-2 * s / torusRelaxationTime N) /
            max (min ((N : ℝ) ^ (d + 2)) (s ^ ((d : ℝ) / 2 + 1))) 1
          ≤ ((N : ℝ) ^ d * 1) / (m * (N : ℝ) ^ (d + 2)) :=
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_rel_le1 (pow_nonneg hN_pos.le d))
              (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity)
                (mul_pos hm_pos (pow_pos hN_pos (d + 2))) hdenom_ge)
        _ = 1 / (m * (N : ℝ) ^ 2) := by rw [pow_add]; field_simp [hN_pos.ne', hm_pos.ne']
    calc
      avgFluctuationL2Sq d N (Pi.single 0 1) s
        ≤ C₂ * 1 * (1 / (m * (N : ℝ) ^ 2)) * Real.exp (B * b) :=
          hub.trans (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hmin_le1 hC₂.le) hscale_le
              (torusDirichletScale_nonneg d N s) (by positivity))
            hexp_B_le (Real.exp_nonneg _) (by positivity))
      _ = M / (N : ℝ) ^ 2 := by dsimp only [M]; field_simp [hN_pos.ne', hm_pos.ne']
  calc
    Real.sqrt (avgFluctuationL2Sq d N (Pi.single 0 1) s)
      ≤ Real.sqrt (M / (N : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq_bd
    _ = √M / (N : ℝ) := by rw [Real.sqrt_div (by positivity), Real.sqrt_sq hN_pos.le]

/-- Continuum $L^p$ limit profile on diffusive timescales: for `1 ≤ d` and `0 < a ≤ b`, uniformly
over `t ∈ Set.Icc a b`, `p ∈ Set.Icc 1 2`, and sufficiently large `N`,
`avgLpDist d N p (Pi.single 0 1) (t * N ^ 2)` approximates
`(∫ u, |UnitAddTorus.torusHeatKernel d (t / 2) u - 1| ^ p) ^ (1 / p)` within `C / N`, where
`UnitAddTorus.torusHeatKernel d (t / 2)` is the fundamental solution of
`∂_t ρ = (1 / 2) Δ ρ` on `UnitAddTorus (Fin d)`. -/
theorem exists_limit_profile_sup_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {p : ℝ}, p ∈ Set.Icc 1 2 →
        ∀ {t : ℝ}, t ∈ Set.Icc a b →
          |avgLpDist d N p (Pi.single 0 1) (t * (N : ℝ) ^ 2) -
            (∫ u : UnitAddTorus (Fin d),
              |UnitAddTorus.torusHeatKernel d (t / 2) u - 1| ^ p) ^ (1 / p)| ≤
            C / (N : ℝ) := by
  obtain ⟨C₁, hC₁, N₀, hN₀, hfluct⟩ := exists_diffusive_concentration_sqrt_le hd ha hab
  obtain ⟨C₂, hC₂, hclt⟩ := exists_local_clt_torusHeatKernel_sub_one_rpow_integral_le d ha hab
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, N₀, hN₀, fun {N} _ hN {p} hp {t} ht ↦ ?_⟩
  have hN3 : 3 ≤ N := hN₀.trans hN
  let s : ℝ := t * (N : ℝ) ^ 2
  have hs0 : 0 ≤ s := mul_nonneg (ha.le.trans ht.1) (sq_nonneg _)
  have hlb := rwLpDist_pi_single_zero_le_avgLpDist d N hp.1 hs0
  have hub := avgLpDist_pi_single_zero_le_rwLpDist_add_sqrt_avgFluctuationL2Sq d N hp s
  have hdiff1 : |avgLpDist d N p (Pi.single 0 1) s - rwLpDist d N p (Pi.single 0 1) s| ≤
      C₁ / (N : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlb)]
    exact (by linarith : avgLpDist d N p (Pi.single 0 1) s - rwLpDist d N p (Pi.single 0 1) s ≤
      Real.sqrt (avgFluctuationL2Sq d N (Pi.single 0 1) s)).trans (hfluct hN ht)
  have hrw_eq : rwLpDist d N p (Pi.single 0 1) s =
      (∑ x : Fin d → ZMod N, torusUniform d N x *
        |heatKernelMatrix (torusSrwRate d N) s 0 x / torusUniform d N x - 1| ^ p) ^ (1 / p) := by
    rw [rwLpDist_def]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [vecMul_pi_single_zero']
  have hdiff2 : |rwLpDist d N p (Pi.single 0 1) s -
      (∫ u : UnitAddTorus (Fin d),
        |UnitAddTorus.torusHeatKernel d (t / 2) u - 1| ^ p) ^ (1 / p)| ≤ C₂ / (N : ℝ) := by
    rw [hrw_eq]; exact hclt hN3 ht hp
  rw [add_div]
  exact (abs_sub_le _ (rwLpDist d N p (Pi.single 0 1) s) _).trans (add_le_add hdiff1 hdiff2)

/-! ### 2. Continuum Heat Flow and Quantitative Hydrodynamic Limit (Corollary 2.6) -/

/-- Continuum periodic heat flow $h_t^g(u)$ on `UnitAddTorus (Fin d)` solving
$\partial_t \rho = \frac{1}{2} \Delta \rho$ with initial profile $\rho_0 = g$. -/
def torusHalfLaplacianFlow (d : ℕ) (g : UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (u : UnitAddTorus (Fin d)) : ℝ :=
  if t ≤ 0 then g u
  else ∫ v : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (t / 2) (u - v) * g v

/-- Definitional expansion of `torusHalfLaplacianFlow`. -/
theorem torusHalfLaplacianFlow_def (d : ℕ) (g : UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (u : UnitAddTorus (Fin d)) :
    torusHalfLaplacianFlow d g t u =
      if t ≤ 0 then g u
      else ∫ v : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (t / 2) (u - v) * g v := by
  rfl

/-- Evaluation of `torusHalfLaplacianFlow` for `t ≤ 0` (including `t = 0`). -/
@[simp] theorem torusHalfLaplacianFlow_of_nonpos (d : ℕ) (g : UnitAddTorus (Fin d) → ℝ) {t : ℝ}
    (ht : t ≤ 0) (u : UnitAddTorus (Fin d)) :
    torusHalfLaplacianFlow d g t u = g u := by
  rw [torusHalfLaplacianFlow_def, ite_eq_left ht]

/-- Evaluation of `torusHalfLaplacianFlow` for `t > 0`. -/
theorem torusHalfLaplacianFlow_of_pos (d : ℕ) (g : UnitAddTorus (Fin d) → ℝ) {t : ℝ}
    (ht : 0 < t) (u : UnitAddTorus (Fin d)) :
    torusHalfLaplacianFlow d g t u =
      ∫ v : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (t / 2) (u - v) * g v := by
  rw [torusHalfLaplacianFlow_def, ite_eq_right (not_le.mpr ht)]

/-- Constant profiles are stationary under `torusHalfLaplacianFlow`. -/
@[simp] theorem torusHalfLaplacianFlow_const (d : ℕ) (c : ℝ) (t : ℝ)
    (u : UnitAddTorus (Fin d)) :
    torusHalfLaplacianFlow d (fun _ ↦ c) t u = c := by
  by_cases ht : t ≤ 0
  · simp [ht]
  · replace ht : 0 < t := not_le.mp ht
    have heven : ∀ v : UnitAddTorus (Fin d),
        UnitAddTorus.torusHeatKernel d (t / 2) (u - v) =
          UnitAddTorus.torusHeatKernel d (t / 2) (v + -u) := fun v ↦ by
      rw [← UnitAddTorus.torusHeatKernel_neg, show -(u - v) = v + -u by abel]
    rw [torusHalfLaplacianFlow_of_pos d _ ht]
    simp_rw [heven]
    rw [integral_mul_const, integral_add_right_eq_self _ (-u) (μ := volume),
      UnitAddTorus.integral_torusHeatKernel (half_pos ht), one_mul]

/-- Right-continuity at `t = 0`: `torusHalfLaplacianFlow d g t u → g u` as `t → 0⁺` for every
continuous initial profile `g`. -/
theorem tendsto_torusHalfLaplacianFlow_zero {d : ℕ} {g : UnitAddTorus (Fin d) → ℝ}
    (hg : Continuous g) (u : UnitAddTorus (Fin d)) :
    Tendsto (fun t ↦ torusHalfLaplacianFlow d g t u) (𝓝[>] 0) (𝓝 (g u)) := by
  have h0 : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t / 2) 0 := (continuous_id.div_const 2).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hhalf : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,
      eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ ht ↦ half_pos ht)⟩
  refine ((UnitAddTorus.torusHeatSemigroup_tendsto_self hg u).comp hhalf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (torusHalfLaplacianFlow_of_pos d g ht u).symm

/-- For every continuous `g : UnitAddTorus (Fin d) → ℝ`, `torusHalfLaplacianFlow d g` satisfies the
heat equation $\partial_t \rho = \frac{1}{2} \Delta \rho$ at every `t > 0` and Euclidean point
`x`. -/
theorem hasDerivAt_torusHalfLaplacianFlow {d : ℕ} {g : UnitAddTorus (Fin d) → ℝ}
    (hg : Continuous g) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s ↦ torusHalfLaplacianFlow d g s (fun i ↦ (x.ofLp i : UnitAddCircle)))
      ((1 / 2 : ℝ) *
        Δ (fun y : EuclideanSpace ℝ (Fin d) ↦
          torusHalfLaplacianFlow d g t (fun i ↦ (y.ofLp i : UnitAddCircle))) x) t := by
  let proj : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d) :=
    fun w i ↦ (w.ofLp i : UnitAddCircle)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := g ∘ proj
  let M : ℝ := ‖(⟨g, hg⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  have hM : ∀ w, ‖φ w‖ ≤ M := fun w ↦ (ContinuousMap.mk g hg).norm_coe_le_norm (proj w)
  have hd_conv := TauCeti.hasDerivAt_heatKernel_convolution (half_pos ht)
    (ae_of_all _ hM) x
  have hhalf_deriv : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id' t).div_const (2 : ℝ)
  have hcomp := (hd_conv.comp t hhalf_deriv).congr_deriv (mul_comm _ _)
  have hspatial : (TauCeti.heatKernel (t / 2) ⋆ φ) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ torusHalfLaplacianFlow d g t (proj y) :=
    funext fun y ↦ by
      rw [torusHalfLaplacianFlow_of_pos d g ht,
        UnitAddTorus.torusHeatKernel_conv_eq_heatKernel_conv (half_pos ht) hg y]
      rfl
  rw [hspatial] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [torusHalfLaplacianFlow_of_pos d g hs,
    UnitAddTorus.torusHeatKernel_conv_eq_heatKernel_conv (half_pos hs) hg x]
  rfl

/-- Counterexample showing that an initial-data error term of the form `‖ξ / π - g(· / N) / π‖₁`
divides `g` by `π ≡ N⁻ᵈ` a second time, making the hydrodynamic error bound false even for constant
`g` and `Ψ` at `d = 1`, `t = 1`. -/
theorem counterexample_hdl_div_pi :
    ¬ ∃ C > 0, ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ (ξ : (Fin 1 → ZMod N) → ℝ), IsProbDist ξ →
          ∀ (g Ψ : C(UnitAddTorus (Fin 1), ℝ)),
            ∫ ω, |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x *
                Ψ (torusEmbed x)) -
              ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u|
              ∂avgEnvLaw 1 N ≤
            ‖Ψ‖ * (C / (N : ℝ) +
              ∑ x : Fin 1 → ZMod N, torusUniform 1 N x *
                |ξ x / torusUniform 1 N x - g (torusEmbed x) / torusUniform 1 N x|) := by
  rintro ⟨C, hC, N₀, hbd⟩
  let N : ℕ := max (max N₀ 3) (⌈2 * C⌉₊ + 2)
  have hN_ge_N₀ : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN3 : 3 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN_ceil : ⌈2 * C⌉₊ + 2 ≤ N := le_max_right _ _
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ξ : (Fin 1 → ZMod N) → ℝ := torusUniform 1 N
  let g : C(UnitAddTorus (Fin 1), ℝ) := ContinuousMap.const _ ((N : ℝ)⁻¹)
  let Ψ : C(UnitAddTorus (Fin 1), ℝ) := ContinuousMap.const _ 1
  have hspec := hbd N hN_ge_N₀ ξ (isProbDist_torusUniform 1 N) g Ψ
  have hlhs : ∫ ω, |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x *
        Ψ (torusEmbed x)) -
      ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u| ∂avgEnvLaw 1 N =
      1 - (N : ℝ)⁻¹ := by
    have hg_flow : ∀ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u = (N : ℝ)⁻¹ :=
      fun u ↦ torusHalfLaplacianFlow_const 1 ((N : ℝ)⁻¹) 1 u
    have hpt : ∀ ω : AvgEnv 1 N,
        |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)) -
          ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u| =
        1 - (N : ℝ)⁻¹ := fun ω ↦ by
      simp_rw [hg_flow]
      simp only [ξ, Ψ, etaProcess_torusUniform, ContinuousMap.const_apply, mul_one,
        (isProbDist_torusUniform 1 N).sum_eq_one, integral_const, smul_eq_mul, probReal_univ,
        one_mul]
      have hinv_le : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
      exact abs_of_nonneg (sub_nonneg.mpr hinv_le)
    simp_rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hinit0 : ∑ x : Fin 1 → ZMod N, torusUniform 1 N x *
      |ξ x / torusUniform 1 N x - g (torusEmbed x) / torusUniform 1 N x| = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [ξ, g, torusUniform_apply]
  have hnorm_Ψ : ‖Ψ‖ = 1 := by simp [Ψ]
  rw [hlhs, hinit0, add_zero, hnorm_Ψ, one_mul] at hspec
  have h2C : 2 * C + 2 ≤ (N : ℝ) := by
    have h1 : (⌈2 * C⌉₊ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_ceil
    linarith [Nat.le_ceil (2 * C)]
  have hmul := mul_le_mul_of_nonneg_left hspec hN_pos.le
  have hl : (N : ℝ) * (1 - (N : ℝ)⁻¹) = (N : ℝ) - 1 := by field_simp [hN_pos.ne']
  have hr : (N : ℝ) * (C / (N : ℝ)) = C := mul_div_cancel₀ C hN_pos.ne'
  linarith

/-- Counterexample showing that even for the fixed constant initial profile `g ≡ 1` and with the
corrected initial-data error `‖ξ / π - g(· / N)‖₁`, no constant `C` independent of `Ψ ∈ C(𝕋^d)`
can hold without Lipschitz control on `Ψ`: taking `ξ = π` and the oscillatory mode
`Ψ_N(u) = Re(exp(2πi N u_0))` gives `‖Ψ_N‖ ≤ 1`, zero initial error, and pairing error `1`. -/
theorem counterexample_hdl_oscillatory_continuous :
    let g : C(UnitAddTorus (Fin 1), ℝ) := ContinuousMap.const _ 1
    ¬ ∃ C > 0, ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ (ξ : (Fin 1 → ZMod N) → ℝ), IsProbDist ξ →
          ∀ (Ψ : C(UnitAddTorus (Fin 1), ℝ)),
            ∫ ω, |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x *
                Ψ (torusEmbed x)) -
              ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u|
              ∂avgEnvLaw 1 N ≤
            ‖Ψ‖ * (C / (N : ℝ) +
              ∑ x : Fin 1 → ZMod N, torusUniform 1 N x *
                |ξ x / torusUniform 1 N x - g (torusEmbed x)|) := by
  intro g
  rintro ⟨C, hC, N₀, hbd⟩
  let N : ℕ := max (max N₀ 3) (⌈C⌉₊ + 1)
  have hN_ge_N₀ : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN3 : 3 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN_ceil : ⌈C⌉₊ + 1 ≤ N := le_max_right _ _
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ξ : (Fin 1 → ZMod N) → ℝ := torusUniform 1 N
  let kN : Fin 1 → ℤ := fun _ ↦ (N : ℤ)
  let Ψ : C(UnitAddTorus (Fin 1), ℝ) :=
    ⟨fun u ↦ (mFourier kN u).re, Complex.continuous_re.comp (mFourier kN).continuous⟩
  have hΨ_grid : ∀ x : Fin 1 → ZMod N, Ψ (torusEmbed x) = 1 := fun x ↦ by
    change (mFourier kN (torusEmbed x)).re = 1
    rw [mFourier_torusEmbed]
    have hk0 : (fun i : Fin 1 ↦ (kN i : ZMod N)) = 0 := by ext i; simp [kN]
    rw [hk0, ZMod.piAddChar_zero_left, AddChar.zero_apply, Complex.one_re]
  have hΨ_int : ∫ u : UnitAddTorus (Fin 1), Ψ u = 0 := by
    let r₀ : ℝ := 1 / (2 * (N : ℝ))
    let u₀ : UnitAddTorus (Fin 1) := fun _ ↦ (r₀ : UnitAddCircle)
    have hshift : ∀ u : UnitAddTorus (Fin 1), Ψ (u + u₀) = -Ψ u := fun u ↦ by
      obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe u
      have hadd : (fun i : Fin 1 ↦ (y i : UnitAddCircle)) + u₀ =
          fun i ↦ (((y i + r₀ : ℝ)) : UnitAddCircle) := by
        ext i; exact (QuotientAddGroup.mk_add _ (y i) r₀).symm
      change (mFourier kN ((fun i : Fin 1 ↦ (y i : UnitAddCircle)) + u₀)).re =
        -(mFourier kN (fun i : Fin 1 ↦ (y i : UnitAddCircle))).re
      rw [hadd, TauCeti.UnitAddTorus.mFourier_coe_apply, TauCeti.UnitAddTorus.mFourier_coe_apply,
        Fin.sum_univ_one, Fin.sum_univ_one]
      have hexp_split :
          (2 * (Real.pi : ℂ) * Complex.I * ((kN 0 : ℂ) * ((y 0 + r₀ : ℝ) : ℂ))) =
            (2 * (Real.pi : ℂ) * Complex.I * ((kN 0 : ℂ) * (y 0 : ℂ))) +
              (Real.pi : ℂ) * Complex.I := by
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [kN, r₀]; push_cast; field_simp [hNc]
      rw [hexp_split, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.neg_re]
    have hinv := integral_add_right_eq_self (Ψ : UnitAddTorus (Fin 1) → ℝ) u₀ (μ := volume)
    simp_rw [hshift, integral_neg] at hinv
    linarith
  have hspec := hbd N hN_ge_N₀ ξ (isProbDist_torusUniform 1 N) Ψ
  have hlhs : ∫ ω, |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x *
        Ψ (torusEmbed x)) -
      ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u| ∂avgEnvLaw 1 N = 1 := by
    have hg_flow : ∀ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u = 1 :=
      fun u ↦ torusHalfLaplacianFlow_const 1 1 1 u
    have hpt : ∀ ω : AvgEnv 1 N,
        |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)) -
          ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u| = 1 := fun ω ↦ by
      simp_rw [hg_flow]
      simp only [ξ, etaProcess_torusUniform, hΨ_grid, mul_one,
        (isProbDist_torusUniform 1 N).sum_eq_one, one_mul, hΨ_int, sub_zero, abs_one]
    simp_rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hinit0 : ∑ x : Fin 1 → ZMod N, torusUniform 1 N x *
      |ξ x / torusUniform 1 N x - g (torusEmbed x)| = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hpi_ne : torusUniform 1 N x ≠ 0 := (torusUniform_pos x).ne'
    simp [ξ, g]
  have hnorm_le1 : ‖Ψ‖ ≤ 1 := ContinuousMap.norm_le _ zero_le_one |>.mpr fun u ↦ by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply kN u)
  rw [hlhs, hinit0, add_zero] at hspec
  have hCN_lt1 : C / (N : ℝ) < 1 := by
    rw [div_lt_one hN_pos]
    have h1 : (⌈C⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ceil
    linarith [Nat.le_ceil C]
  have hrhs_lt1 : ‖Ψ‖ * (C / (N : ℝ)) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hnorm_le1) hCN_lt1
  linarith

/-- Uniform supremum and Lipschitz bounds on `UnitAddTorus.torusHeatKernel d s` for `s ≥ s₀ > 0`. -/
theorem exists_torusHeatKernel_sup_and_lipschitz_of_ge (d : ℕ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ M_K > 0, ∃ L_K > 0, ∀ {s : ℝ}, s₀ ≤ s →
      (∀ u : UnitAddTorus (Fin d), |UnitAddTorus.torusHeatKernel d s u| ≤ M_K) ∧
      (∀ x y : EuclideanSpace ℝ (Fin d),
        |UnitAddTorus.torusHeatKernel d s (fun i ↦ (x.ofLp i : UnitAddCircle)) -
          UnitAddTorus.torusHeatKernel d s (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤
          L_K * ‖x - y‖) := by
  set c : ℝ := 2 * Real.pi ^ 2 * s₀
  have hc : 0 < c := by positivity
  have hsum_lat : Summable fun k : Fin d → ℤ ↦ Real.exp (-c * ∑ i : Fin d, (k i : ℝ) ^ 2) := by
    let p : ℕ := d + 1
    have hp_pos : 0 < p := by omega
    let B : ℝ := (p.factorial : ℝ) / c ^ p
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
      ((TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin d)).mul_left
        ((2 : ℝ) ^ p * max 1 B))
    rw [Fintype.card_fin, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    set q : ℝ := ∑ i : Fin d, (k i : ℝ) ^ 2
    have hq_nn : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hk0 : k = 0
    · subst hk0
      simp only [q, Pi.zero_apply, Int.cast_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
        mul_zero, Real.exp_zero, norm_zero, add_zero, one_pow, mul_one]
      nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := p) (by norm_num), le_max_left (1 : ℝ) B]
    · obtain ⟨i₀, hi₀⟩ : ∃ i, k i ≠ 0 := by simpa [funext_iff] using hk0
      have hq_ge1 : 1 ≤ q := by
        have h1 : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
        exact (by nlinarith [sq_abs (k i₀ : ℝ)] : (1 : ℝ) ≤ (k i₀ : ℝ) ^ 2).trans
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ i₀))
      have hnorm_le : ‖k‖ ≤ √q := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg q)).mpr fun i ↦ ?_
        rw [← Int.norm_cast_real, Real.norm_eq_abs]
        exact Real.le_sqrt_of_sq_le
          ((sq_abs (k i : ℝ)).trans_le
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)))
      have h1_le : 1 + ‖k‖ ≤ 2 * √q := by
        linarith [Real.one_le_sqrt.mpr hq_ge1]
      have hpow_le : (1 + ‖k‖) ^ p ≤ (2 : ℝ) ^ p * q ^ p := by
        calc
          (1 + ‖k‖) ^ p ≤ (2 * √q) ^ p := pow_le_pow_left₀ (by positivity) h1_le p
          _ = (2 : ℝ) ^ p * (√q ^ p) := mul_pow 2 (√q) p
          _ ≤ (2 : ℝ) ^ p * (q ^ p) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg q)
                (by nlinarith [Real.sq_sqrt hq_nn, Real.one_le_sqrt.mpr hq_ge1] : √q ≤ q) p)
              (by positivity)
      have hexp_q : Real.exp (-c * q) * q ^ p ≤ B := by
        rw [neg_mul, Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
        have hfac := Real.pow_div_factorial_le_exp (c * q) (by positivity) p
        rw [div_le_iff₀ (by positivity), mul_pow] at hfac
        dsimp only [B]
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc p)]
        linarith
      calc
        Real.exp (-c * q) * (1 + ‖k‖) ^ p
          ≤ Real.exp (-c * q) * ((2 : ℝ) ^ p * q ^ p) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
        _ = (2 : ℝ) ^ p * (Real.exp (-c * q) * q ^ p) := by ring
        _ ≤ (2 : ℝ) ^ p * max 1 B :=
            mul_le_mul_of_nonneg_left (hexp_q.trans (le_max_right 1 B)) (by positivity)
  let M_u : ℝ := 1 / c
  have hMu : ∀ u : ℝ, 0 ≤ u → u * Real.exp (-c * u) ≤ M_u := fun u _ ↦ by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (c * u)
    have h2 : u ≤ M_u * (c * u + 1) := by
      dsimp only [M_u]
      have : 1 / c * (c * u) = u := by field_simp [hc.ne']
      linarith [div_pos one_pos hc]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by dsimp only [M_u]; positivity))
  let w₀ : (Fin d → ℤ) → ℝ := fun k ↦ Real.exp (-c * ∑ i : Fin d, (k i : ℝ) ^ 2)
  let w₁ : (Fin d → ℤ) → ℝ :=
    fun k ↦ 2 * Real.pi * ((d : ℝ) + M_u) * Real.exp (-c * ∑ i : Fin d, (k i : ℝ) ^ 2)
  have hw₀_sum : Summable w₀ := hsum_lat
  have hw₁_sum : Summable w₁ := hsum_lat.mul_left _
  let M_K : ℝ := 1 + ∑' k : Fin d → ℤ, w₀ k
  let L_K : ℝ := 1 + ∑' k : Fin d → ℤ, w₁ k
  have hMK_pos : 0 < M_K := by
    have : 0 ≤ ∑' k : Fin d → ℤ, w₀ k := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    dsimp only [M_K]; linarith
  have hLK_pos : 0 < L_K := by
    have : 0 ≤ ∑' k : Fin d → ℤ, w₁ k := tsum_nonneg fun _ ↦ by dsimp only [w₁, M_u]; positivity
    dsimp only [L_K]; linarith
  refine ⟨M_K, hMK_pos, L_K, hLK_pos, fun {s} hs ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀ hs
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      HasSum (fun k : Fin d → ℤ ↦
        Real.exp (-4 * Real.pi ^ 2 * s * ∑ i : Fin d, (k i : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * z.ofLp i))
        (UnitAddTorus.torusHeatKernel d s (fun i ↦ (z.ofLp i : UnitAddCircle))) := fun z ↦ by
    have hC := ((UnitAddTorus.hasSum_torusHeatKernel_mFourier (n := d) hs_pos).map
      (ContinuousMap.evalCLM ℂ (fun i ↦ (z.ofLp i : UnitAddCircle)))
      (ContinuousMap.evalCLM ℂ _).continuous).map Complex.reCLM Complex.reCLM.continuous
    refine hC.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, ContinuousMap.coe_smul, ContinuousMap.evalCLM_apply,
      Pi.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    have hexp : (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin d, (k i : ℂ) * (z.ofLp i : ℂ)) =
        (((2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * z.ofLp i) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  constructor
  · intro u
    obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe u
    let z : EuclideanSpace ℝ (Fin d) := toLp 2 y
    change |UnitAddTorus.torusHeatKernel d s (fun i ↦ (z.ofLp i : UnitAddCircle))| ≤ M_K
    rw [← Real.norm_eq_abs]
    refine ((hpt z).norm_le_of_bounded hw₀_sum.hasSum fun k ↦ ?_).trans
      (by dsimp only [M_K]; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hq0 : 0 ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp_le : Real.exp (-4 * Real.pi ^ 2 * s * ∑ i : Fin d, (k i : ℝ) ^ 2) ≤ w₀ k := by
      dsimp only [w₀, c]
      refine Real.exp_le_exp.mpr ?_
      have hcoef : 2 * Real.pi ^ 2 * s₀ ≤ 4 * Real.pi ^ 2 * s := by
        nlinarith [sq_nonneg Real.pi]
      have hmul := mul_le_mul_of_nonneg_right hcoef hq0
      linarith
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans hexp_le
  · intro x y
    have hsub := (hpt x).sub (hpt y)
    have hterm : ∀ k : Fin d → ℤ,
        |Real.exp (-4 * Real.pi ^ 2 * s * ∑ i : Fin d, (k i : ℝ) ^ 2) *
            Real.cos (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x.ofLp i) -
          Real.exp (-4 * Real.pi ^ 2 * s * ∑ i : Fin d, (k i : ℝ) ^ 2) *
            Real.cos (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * y.ofLp i)| ≤
          w₁ k * ‖x - y‖ := fun k ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      set θx : ℝ := 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x.ofLp i
      set θy : ℝ := 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * y.ofLp i
      have hcos_diff : |Real.cos θx - Real.cos θy| ≤ |θx - θy| := by
        rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        have h1 := Real.abs_sin_le_one ((θx + θy) / 2)
        have h2 : |Real.sin ((θx - θy) / 2)| ≤ |(θx - θy) / 2| := Real.abs_sin_le_abs
        rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h2
        nlinarith [abs_nonneg (Real.sin ((θx - θy) / 2))]
      have hθ_diff : |θx - θy| ≤ 2 * Real.pi * (∑ i : Fin d, |(k i : ℝ)|) * ‖x - y‖ := by
        have heq : θx - θy = 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * (x.ofLp i - y.ofLp i) := by
          simp only [θx, θy, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          mul_assoc (2 * Real.pi)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i) (abs_nonneg _)
      set q : ℝ := ∑ i : Fin d, (k i : ℝ) ^ 2
      have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsum_abs_le : ∑ i : Fin d, |(k i : ℝ)| ≤ (d : ℝ) + q := by
        calc
          ∑ i : Fin d, |(k i : ℝ)|
            ≤ ∑ i : Fin d, (1 + (k i : ℝ) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
                nlinarith [sq_abs (k i : ℝ), sq_nonneg (|(k i : ℝ)| - 1)]
          _ = (d : ℝ) + q := by simp [Finset.sum_add_distrib, q]
      have hexp_split : Real.exp (-4 * Real.pi ^ 2 * s * q) * (∑ i : Fin d, |(k i : ℝ)|) ≤
          ((d : ℝ) + M_u) * Real.exp (-c * q) := by
        have hs_le : Real.exp (-4 * Real.pi ^ 2 * s * q) ≤ Real.exp (-2 * c * q) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : 2 * c * q = 4 * Real.pi ^ 2 * s₀ * q := by dsimp only [c]; ring
          have h2 : 4 * Real.pi ^ 2 * s₀ * q ≤ 4 * Real.pi ^ 2 * s * q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hq0
          linarith
        calc
          Real.exp (-4 * Real.pi ^ 2 * s * q) * (∑ i : Fin d, |(k i : ℝ)|)
            ≤ Real.exp (-2 * c * q) * ((d : ℝ) + q) :=
              mul_le_mul hs_le hsum_abs_le
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Real.exp_pos _).le
          _ = ((d : ℝ) * Real.exp (-c * q) + q * Real.exp (-c * q)) * Real.exp (-c * q) := by
              rw [show Real.exp (-2 * c * q) = Real.exp (-c * q) * Real.exp (-c * q) by
                rw [← Real.exp_add]; congr 1; ring]; ring
          _ ≤ ((d : ℝ) * 1 + M_u) * Real.exp (-c * q) :=
              mul_le_mul_of_nonneg_right
                (add_le_add (mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (by nlinarith)) (Nat.cast_nonneg d)) (hMu q hq0))
                (Real.exp_pos _).le
          _ = ((d : ℝ) + M_u) * Real.exp (-c * q) := by ring
      calc
        Real.exp (-4 * Real.pi ^ 2 * s * q) * |Real.cos θx - Real.cos θy|
          ≤ Real.exp (-4 * Real.pi ^ 2 * s * q) *
              (2 * Real.pi * (∑ i : Fin d, |(k i : ℝ)|) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (hcos_diff.trans hθ_diff) (Real.exp_pos _).le
        _ = 2 * Real.pi * (Real.exp (-4 * Real.pi ^ 2 * s * q) *
              (∑ i : Fin d, |(k i : ℝ)|)) * ‖x - y‖ := by ring
        _ ≤ 2 * Real.pi * (((d : ℝ) + M_u) * Real.exp (-c * q)) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (norm_nonneg _)
        _ = w₁ k * ‖x - y‖ := by dsimp only [w₁, q]; ring
    rw [← Real.norm_eq_abs]
    calc
      ‖UnitAddTorus.torusHeatKernel d s (fun i ↦ (x.ofLp i : UnitAddCircle)) -
          UnitAddTorus.torusHeatKernel d s (fun i ↦ (y.ofLp i : UnitAddCircle))‖
        ≤ ∑' k : Fin d → ℤ, w₁ k * ‖x - y‖ :=
          hsub.norm_le_of_bounded (hw₁_sum.mul_right _).hasSum fun k ↦ by
            rw [Real.norm_eq_abs]; exact hterm k
      _ = (∑' k : Fin d → ℤ, w₁ k) * ‖x - y‖ := tsum_mul_right
      _ ≤ L_K * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [L_K]; linarith) (norm_nonneg _)

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have hdiff_int : Integrable (fun ω ↦ (f ω - m) ^ 2) μ := by
    have hrew : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 :=
      funext fun _ ↦ by ring
    rw [hrew]
    exact (hf2.sub (hf.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂μ = (∫ ω, (f ω) ^ 2 ∂μ) - m ^ 2 := by
    have hrew : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 :=
      funext fun _ ↦ by ring
    rw [hrew, integral_add (f := fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) (g := fun _ ↦ m ^ 2)
        (hf2.sub (hf.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun ω ↦ (f ω) ^ 2) (g := fun ω ↦ 2 * m * f ω) hf2 (hf.const_mul (2 * m)),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    dsimp only [m]; ring
  linarith

/-- Quantitative hydrodynamic limit on diffusive timescales (uniform Lipschitz form): for `1 ≤ d`
and `0 < a ≤ b`, there exist `C > 0` and `N₀ ≥ 3` such that for all `N ≥ N₀`, every initial law
`ξ` on `Fin d → ZMod N`, every `Lg`-Lipschitz `g ∈ C(𝕋^d)`, every `LΨ`-Lipschitz `Ψ ∈ C(𝕋^d)`,
and every `t ∈ Set.Icc a b`, the mean empirical pairing error against
`torusHalfLaplacianFlow d g t` is bounded by
`C * ((1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) / N + ‖Ψ‖ * ‖ξ / π - g(· / N)‖₁`. -/
theorem exists_hydrodynamic_limit_lipschitz_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        ∀ {ξ : (Fin d → ZMod N) → ℝ}, IsProbDist ξ →
          ∀ {g Ψ : C(UnitAddTorus (Fin d), ℝ)} {Lg LΨ : ℝ},
            0 ≤ Lg → 0 ≤ LΨ →
            (∀ x y : EuclideanSpace ℝ (Fin d),
              |g (fun i ↦ (x.ofLp i : UnitAddCircle)) -
                g (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ Lg * ‖x - y‖) →
            (∀ x y : EuclideanSpace ℝ (Fin d),
              |Ψ (fun i ↦ (x.ofLp i : UnitAddCircle)) -
                Ψ (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ LΨ * ‖x - y‖) →
            ∀ {t : ℝ}, t ∈ Set.Icc a b →
              ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ (t * (N : ℝ) ^ 2) ω x *
                    Ψ (torusEmbed x)) -
                  ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|
                  ∂avgEnvLaw d N ≤
                C * ((1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) / (N : ℝ) +
                  ‖Ψ‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
                    |ξ x / torusUniform d N x - g (torusEmbed x)| := by
  obtain ⟨C_fl, hC_fl, N₀, hN₀, hfluct⟩ := exists_diffusive_concentration_sqrt_le hd ha hab
  obtain ⟨C_clt, hC_clt, hclt⟩ := exists_local_clt_torusHeatKernel_sup_le_div_natCast d ha hab
  obtain ⟨M_K, hMK, L_K, hLK, hK_reg⟩ :=
    exists_torusHeatKernel_sup_and_lipschitz_of_ge d (s₀ := a / 2) (half_pos ha)
  let C : ℝ := C_fl + C_clt + Real.sqrt d * (1 + M_K + 2 * L_K)
  refine ⟨C, by positivity, N₀, hN₀,
    fun {N} _ hN {ξ} hξ {g Ψ Lg LΨ} hLg hLΨ hlip_g hlip_Ψ {t} ht ↦ ?_⟩
  have hN3 : 3 ≤ N := hN₀.trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have ht2_ge : a / 2 ≤ t / 2 := by linarith [ht.1]
  have ht2_pos : 0 < t / 2 := lt_of_lt_of_le (half_pos ha) ht2_ge
  obtain ⟨hK_sup, hK_lip⟩ := hK_reg ht2_ge
  let s : ℝ := t * (N : ℝ) ^ 2
  let K : UnitAddTorus (Fin d) → ℝ := UnitAddTorus.torusHeatKernel d (t / 2)
  have hK_cont : Continuous K := UnitAddTorus.continuous_torusHeatKernel ht2_pos
  -- Step 1: fluctuation `η_{t N^2}^ξ → π_{t N^2}^ξ`.
  let m_rw : ℝ := ∑ x : Fin d → ZMod N,
    (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) s) x * Ψ (torusEmbed x)
  have hstep1 : ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - m_rw|
      ∂avgEnvLaw d N ≤ ‖Ψ‖ * C_fl / (N : ℝ) := by
    have hpt_ω : ∀ ω : AvgEnv d N,
        |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - m_rw| ≤
          ‖Ψ‖ * Real.sqrt (∑ x : Fin d → ZMod N, torusUniform d N x *
            (etaProcess d N ξ s ω x / torusUniform d N x -
              (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) s) x / torusUniform d N x) ^ 2) :=
      fun ω ↦ by
        let δ : (Fin d → ZMod N) → ℝ := fun x ↦
          etaProcess d N ξ s ω x / torusUniform d N x -
            (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) s) x / torusUniform d N x
        have hrew : (∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - m_rw =
            ∑ x : Fin d → ZMod N, torusUniform d N x * δ x * Ψ (torusEmbed x) := by
          dsimp only [m_rw, δ]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hpi_ne : torusUniform d N x ≠ 0 := (torusUniform_pos x).ne'
          field_simp [hpi_ne]
        have hl1_l2 : ∑ x : Fin d → ZMod N, torusUniform d N x * |δ x| ≤
            Real.sqrt (∑ x : Fin d → ZMod N, torusUniform d N x * (δ x) ^ 2) := by
          have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) :=
            Even.convexOn_pow (by decide : Even 2)
          have hj := hconv.map_sum_le (t := Finset.univ) (p := fun x : Fin d → ZMod N ↦ |δ x|)
            (fun x _ ↦ (torusUniform_pos x).le) (isProbDist_torusUniform d N).sum_eq_one
            (fun _ _ ↦ Set.mem_univ _)
          simp only [smul_eq_mul, sq_abs] at hj
          exact Real.le_sqrt_of_sq_le hj
        rw [hrew]
        calc
          |∑ x : Fin d → ZMod N, torusUniform d N x * δ x * Ψ (torusEmbed x)|
            ≤ ∑ x : Fin d → ZMod N, |torusUniform d N x * δ x * Ψ (torusEmbed x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Fin d → ZMod N, torusUniform d N x * |δ x| * ‖Ψ‖ :=
              Finset.sum_le_sum fun x _ ↦ by
                rw [abs_mul, abs_mul, abs_of_pos (torusUniform_pos x)]
                exact mul_le_mul_of_nonneg_left (Ψ.norm_coe_le_norm _)
                  (mul_nonneg (torusUniform_pos x).le (abs_nonneg _))
          _ = ‖Ψ‖ * ∑ x : Fin d → ZMod N, torusUniform d N x * |δ x| := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ ‖Ψ‖ * Real.sqrt (∑ x : Fin d → ZMod N, torusUniform d N x * (δ x) ^ 2) :=
              mul_le_mul_of_nonneg_left hl1_l2 (norm_nonneg Ψ)
    let Z : AvgEnv d N → ℝ := fun ω ↦ ∑ x : Fin d → ZMod N, torusUniform d N x *
      (etaProcess d N ξ s ω x / torusUniform d N x -
        (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) s) x / torusUniform d N x) ^ 2
    have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (torusUniform_pos x).le (sq_nonneg _)
    have hZ_int : Integrable Z (avgEnvLaw d N) :=
      integrable_finsetSum Finset.univ fun x _ ↦ by
        simp_rw [etaProcess_def]
        exact (integrable_comp_etaTransition d N
          (F := fun M ↦ ((ξ ᵥ* M) x / torusUniform d N x -
            (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) s) x / torusUniform d N x) ^ 2)
          (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s).const_mul _
    have hZ_sqrt_int : Integrable (fun ω ↦ Real.sqrt (Z ω)) (avgEnvLaw d N) := by
      dsimp only [Z]
      simp_rw [etaProcess_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ Real.sqrt (∑ x : Fin d → ZMod N, torusUniform d N x *
          ((ξ ᵥ* M) x / torusUniform d N x -
            (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) s) x / torusUniform d N x) ^ 2))
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s
    have hEZ : ∫ ω, Z ω ∂avgEnvLaw d N = avgFluctuationL2Sq d N ξ s := by
      dsimp only [Z]
      rw [integral_finsetSum Finset.univ fun x _ ↦ by
        simp_rw [etaProcess_def]
        exact (integrable_comp_etaTransition d N
          (F := fun M ↦ ((ξ ᵥ* M) x / torusUniform d N x -
            (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) s) x / torusUniform d N x) ^ 2)
          (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s).const_mul _,
        avgFluctuationL2Sq_def]
      exact Finset.sum_congr rfl fun x _ ↦ integral_const_mul _ _
    have hjens : (∫ ω, Real.sqrt (Z ω) ∂avgEnvLaw d N) ≤
        Real.sqrt (avgFluctuationL2Sq d N ξ s) := by
      have hsq_eq : (fun ω ↦ (Real.sqrt (Z ω)) ^ 2) = Z :=
        funext fun ω ↦ Real.sq_sqrt (hZ_nn ω)
      have hj := sq_integral_le_integral_sq (avgEnvLaw d N) hZ_sqrt_int (by rwa [hsq_eq])
      rw [hsq_eq, hEZ] at hj
      exact Real.le_sqrt_of_sq_le hj
    have hlhs_int : Integrable (fun ω ↦
        |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - m_rw|)
        (avgEnvLaw d N) := by
      simp_rw [etaProcess_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ |(∑ x : Fin d → ZMod N, (ξ ᵥ* M) x * Ψ (torusEmbed x)) - m_rw|)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s
    calc
      ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - m_rw|
          ∂avgEnvLaw d N
        ≤ ∫ ω, ‖Ψ‖ * Real.sqrt (Z ω) ∂avgEnvLaw d N :=
          integral_mono hlhs_int (hZ_sqrt_int.const_mul _) hpt_ω
      _ = ‖Ψ‖ * ∫ ω, Real.sqrt (Z ω) ∂avgEnvLaw d N := integral_const_mul _ _
      _ ≤ ‖Ψ‖ * Real.sqrt (avgFluctuationL2Sq d N (Pi.single 0 1) s) :=
          mul_le_mul_of_nonneg_left
            (hjens.trans (Real.sqrt_le_sqrt (avgFluctuationL2Sq_le_pi_single_zero d N hξ s)))
            (norm_nonneg Ψ)
      _ ≤ ‖Ψ‖ * (C_fl / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hfluct hN ht) (norm_nonneg Ψ)
      _ = ‖Ψ‖ * C_fl / (N : ℝ) := by ring
  -- Step 2: replace `ξ` by `g_N(y) = π(y) * g(torusEmbed y)`.
  let m_gN : ℝ := ∑ y : Fin d → ZMod N,
    (torusUniform d N y * g (torusEmbed y)) *
      ∑ x : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x)
  have hstep2 : |m_rw - m_gN| ≤
      ‖Ψ‖ * ∑ y : Fin d → ZMod N, torusUniform d N y *
        |ξ y / torusUniform d N y - g (torusEmbed y)| := by
    have hm_rw_eq : m_rw = ∑ y : Fin d → ZMod N, ξ y *
        ∑ x : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x) := by
      dsimp only [m_rw, Matrix.vecMul, dotProduct]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.mul_sum]; congr 1; ext x; ring
    have hinner_bd : ∀ y : Fin d → ZMod N,
        |∑ x : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x)| ≤
          ‖Ψ‖ := fun y ↦ by
      have hs0 : 0 ≤ s := mul_nonneg ht_pos.le (sq_nonneg _)
      calc
        |∑ x : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x)|
          ≤ ∑ x : Fin d → ZMod N,
              |heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) s y x * ‖Ψ‖ :=
            Finset.sum_le_sum fun x _ ↦ by
              rw [abs_mul,
                abs_of_nonneg (heatKernelMatrix_nonneg (hasNonnegOffDiag_torusSrwRate d N) hs0 y x)]
              exact mul_le_mul_of_nonneg_left (Ψ.norm_coe_le_norm _)
                (heatKernelMatrix_nonneg (hasNonnegOffDiag_torusSrwRate d N) hs0 y x)
        _ = ‖Ψ‖ := by rw [← Finset.sum_mul, sum_heatKernelMatrix_row, one_mul]
    rw [hm_rw_eq]
    dsimp only [m_gN]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ y : Fin d → ZMod N,
          (ξ y * ∑ x, heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x) -
            torusUniform d N y * g (torusEmbed y) *
              ∑ x, heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x))|
        ≤ ∑ y : Fin d → ZMod N,
            |(ξ y - torusUniform d N y * g (torusEmbed y)) *
              ∑ x, heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x)| := by
          simp_rw [← sub_mul]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Fin d → ZMod N, |ξ y - torusUniform d N y * g (torusEmbed y)| * ‖Ψ‖ :=
          Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner_bd y) (abs_nonneg _)
      _ = ‖Ψ‖ * ∑ y : Fin d → ZMod N, torusUniform d N y *
            |ξ y / torusUniform d N y - g (torusEmbed y)| := by
          rw [← Finset.sum_mul, mul_comm]
          congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hpi_pos := torusUniform_pos (d := d) (N := N) y
          have heq : ξ y - torusUniform d N y * g (torusEmbed y) =
              torusUniform d N y * (ξ y / torusUniform d N y - g (torusEmbed y)) := by
            field_simp [hpi_pos.ne']
          rw [heq, abs_mul, abs_of_pos hpi_pos]
  -- Step 3: local CLT `π_{t N^2}(y, x) / π(x) → K(torusEmbed x - torusEmbed y)`.
  let m_K : ℝ := ∑ y : Fin d → ZMod N, torusUniform d N y * g (torusEmbed y) *
    ∑ x : Fin d → ZMod N, torusUniform d N x * K (torusEmbed x - torusEmbed y) * Ψ (torusEmbed x)
  have hstep3 : |m_gN - m_K| ≤ ‖g‖ * ‖Ψ‖ * C_clt / (N : ℝ) := by
    have hpt_xy : ∀ y x : Fin d → ZMod N,
        |heatKernelMatrix (torusSrwRate d N) s y x / torusUniform d N x -
          K (torusEmbed x - torusEmbed y)| ≤ C_clt / (N : ℝ) := fun y x ↦ by
      have htr : heatKernelMatrix (torusSrwRate d N) s y x =
          heatKernelMatrix (torusSrwRate d N) s 0 (x - y) := by
        simpa [sub_eq_add_neg] using
          (heatKernelMatrix_torusSrwRate_add_right s y x (-y)).symm
      have hpi : torusUniform d N x = torusUniform d N (x - y) := by
        simp [torusUniform_apply]
      rw [htr, hpi, ← torusEmbed_sub]
      exact hclt hN3 ht (x - y)
    dsimp only [m_gN, m_K]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ y : Fin d → ZMod N,
          (torusUniform d N y * g (torusEmbed y) *
              ∑ x, heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x) -
            torusUniform d N y * g (torusEmbed y) *
              ∑ x, torusUniform d N x * K (torusEmbed x - torusEmbed y) * Ψ (torusEmbed x))|
        ≤ ∑ y : Fin d → ZMod N, torusUniform d N y * |g (torusEmbed y)| *
            ∑ x : Fin d → ZMod N, torusUniform d N x *
              |heatKernelMatrix (torusSrwRate d N) s y x / torusUniform d N x -
                K (torusEmbed x - torusEmbed y)| * |Ψ (torusEmbed x)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
          rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (torusUniform_pos y),
            ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ ↦ ?_))
            (mul_nonneg (torusUniform_pos y).le (abs_nonneg _))
          have hpi_pos := torusUniform_pos (d := d) (N := N) x
          have hrew : heatKernelMatrix (torusSrwRate d N) s y x * Ψ (torusEmbed x) -
              torusUniform d N x * K (torusEmbed x - torusEmbed y) * Ψ (torusEmbed x) =
              torusUniform d N x *
                (heatKernelMatrix (torusSrwRate d N) s y x / torusUniform d N x -
                  K (torusEmbed x - torusEmbed y)) * Ψ (torusEmbed x) := by
            field_simp [hpi_pos.ne']
          rw [hrew, abs_mul, abs_mul, abs_of_pos hpi_pos]
      _ ≤ ∑ y : Fin d → ZMod N, torusUniform d N y * ‖g‖ *
            ∑ x : Fin d → ZMod N, torusUniform d N x * (C_clt / (N : ℝ)) * ‖Ψ‖ :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul
            (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (torusUniform_pos y).le)
            (Finset.sum_le_sum fun x _ ↦ mul_le_mul
              (mul_le_mul_of_nonneg_left (hpt_xy y x) (torusUniform_pos x).le)
              (Ψ.norm_coe_le_norm _) (abs_nonneg _)
              (mul_nonneg (torusUniform_pos x).le (div_nonneg hC_clt.le hN_pos.le)))
            (Finset.sum_nonneg fun x _ ↦
              mul_nonneg (mul_nonneg (torusUniform_pos x).le (abs_nonneg _)) (abs_nonneg _))
            (mul_nonneg (torusUniform_pos y).le (norm_nonneg g))
      _ = ‖g‖ * ‖Ψ‖ * C_clt / (N : ℝ) := by
          simp_rw [← Finset.sum_mul, (isProbDist_torusUniform d N).sum_eq_one]; ring
  -- Step 4: double Lipschitz Riemann quadrature `m_K → ∫ u, h_t^g(u) * Ψ(u)`.
  let Φ : UnitAddTorus (Fin d) → ℝ := fun v ↦ ∫ u : UnitAddTorus (Fin d), K (u - v) * Ψ u
  let m_mid : ℝ := ∑ y : Fin d → ZMod N, torusUniform d N y * (g (torusEmbed y) * Φ (torusEmbed y))
  have hstep4a : |m_K - m_mid| ≤
      Real.sqrt d * ‖g‖ * (M_K * LΨ + L_K * ‖Ψ‖) / (N : ℝ) := by
    have hquad_y : ∀ y : Fin d → ZMod N,
        |(∑ x : Fin d → ZMod N,
            torusUniform d N x * (K (torusEmbed x - torusEmbed y) * Ψ (torusEmbed x))) -
          Φ (torusEmbed y)| ≤ Real.sqrt d * (M_K * LΨ + L_K * ‖Ψ‖) / (N : ℝ) := fun y ↦ by
      obtain ⟨vy, hvy⟩ := TauCeti.UnitAddTorus.surjective_coe (torusEmbed y)
      let wy : EuclideanSpace ℝ (Fin d) := toLp 2 vy
      have hwy : (fun i : Fin d ↦ (wy.ofLp i : UnitAddCircle)) = torusEmbed y := hvy
      refine abs_sum_torusUniform_mul_sub_integral_le (f := fun u ↦ K (u - torusEmbed y) * Ψ u)
        (L := M_K * LΨ + L_K * ‖Ψ‖) fun x₁ x₂ ↦ ?_
      have hsub_proj : ∀ z : EuclideanSpace ℝ (Fin d),
          (fun i : Fin d ↦ (z.ofLp i : UnitAddCircle)) - torusEmbed y =
            fun i ↦ ((z - wy).ofLp i : UnitAddCircle) := fun z ↦ by
        rw [← hwy]; ext i; simp [QuotientAddGroup.mk_sub]
      rw [hsub_proj x₁, hsub_proj x₂]
      have h1 := hK_lip (x₁ - wy) (x₂ - wy)
      rw [show (x₁ - wy) - (x₂ - wy) = x₁ - x₂ by abel] at h1
      have h2 := hlip_Ψ x₁ x₂
      have h3 := hK_sup (fun i ↦ ((x₁ - wy).ofLp i : UnitAddCircle))
      have h4 := Ψ.norm_coe_le_norm (fun i ↦ (x₂.ofLp i : UnitAddCircle))
      calc
        |K (fun i ↦ ((x₁ - wy).ofLp i : UnitAddCircle)) *
            Ψ (fun i ↦ (x₁.ofLp i : UnitAddCircle)) -
          K (fun i ↦ ((x₂ - wy).ofLp i : UnitAddCircle)) *
            Ψ (fun i ↦ (x₂.ofLp i : UnitAddCircle))|
          ≤ |K (fun i ↦ ((x₁ - wy).ofLp i : UnitAddCircle))| *
              |Ψ (fun i ↦ (x₁.ofLp i : UnitAddCircle)) -
                Ψ (fun i ↦ (x₂.ofLp i : UnitAddCircle))| +
            |K (fun i ↦ ((x₁ - wy).ofLp i : UnitAddCircle)) -
                K (fun i ↦ ((x₂ - wy).ofLp i : UnitAddCircle))| *
              |Ψ (fun i ↦ (x₂.ofLp i : UnitAddCircle))| := by
            have hid : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ * b₁ - a₂ * b₂ =
                a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := fun _ _ _ _ ↦ by ring
            rw [hid]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ M_K * (LΨ * ‖x₁ - x₂‖) + (L_K * ‖x₁ - x₂‖) * ‖Ψ‖ :=
            add_le_add (mul_le_mul h3 h2 (abs_nonneg _) hMK.le)
              (mul_le_mul h1 h4 (abs_nonneg _) (mul_nonneg hLK.le (norm_nonneg _)))
        _ = (M_K * LΨ + L_K * ‖Ψ‖) * ‖x₁ - x₂‖ := by ring
    have hmK_eq : m_K = ∑ y : Fin d → ZMod N, torusUniform d N y * g (torusEmbed y) *
        ∑ x : Fin d → ZMod N,
          torusUniform d N x * (K (torusEmbed x - torusEmbed y) * Ψ (torusEmbed x)) := by
      dsimp only [m_K]; simp_rw [mul_assoc]
    rw [hmK_eq]
    dsimp only [m_mid]
    simp_rw [← mul_assoc (torusUniform d N _) (g _)]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ y : Fin d → ZMod N,
          (torusUniform d N y * g (torusEmbed y) *
              ∑ x, torusUniform d N x * (K (torusEmbed x - torusEmbed y) * Ψ (torusEmbed x)) -
            torusUniform d N y * g (torusEmbed y) * Φ (torusEmbed y))|
        ≤ ∑ y : Fin d → ZMod N, torusUniform d N y * |g (torusEmbed y)| *
            |(∑ x, torusUniform d N x * (K (torusEmbed x - torusEmbed y) * Ψ (torusEmbed x))) -
              Φ (torusEmbed y)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
          rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (torusUniform_pos y)]
      _ ≤ ∑ y : Fin d → ZMod N, torusUniform d N y * ‖g‖ *
            (Real.sqrt d * (M_K * LΨ + L_K * ‖Ψ‖) / (N : ℝ)) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul
            (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (torusUniform_pos y).le)
            (hquad_y y) (abs_nonneg _) (mul_nonneg (torusUniform_pos y).le (norm_nonneg g))
      _ = Real.sqrt d * ‖g‖ * (M_K * LΨ + L_K * ‖Ψ‖) / (N : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, (isProbDist_torusUniform d N).sum_eq_one,
            one_mul]; ring
  have hΦ_sup : ∀ v : UnitAddTorus (Fin d), |Φ v| ≤ ‖Ψ‖ := fun v ↦ by
    have hint_KΨ : Integrable (fun u : UnitAddTorus (Fin d) ↦ K (u - v) * ‖Ψ‖) :=
      (((hK_cont.comp (continuous_id.sub continuous_const)).mul continuous_const)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    calc
      |Φ v| ≤ ∫ u : UnitAddTorus (Fin d), |K (u - v) * Ψ u| := abs_integral_le_integral_abs
      _ ≤ ∫ u : UnitAddTorus (Fin d), K (u - v) * ‖Ψ‖ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint_KΨ
            (ae_of_all _ fun u ↦ by
              dsimp only
              rw [abs_mul, abs_of_pos (UnitAddTorus.torusHeatKernel_pos ht2_pos (u - v))]
              exact mul_le_mul_of_nonneg_left (Ψ.norm_coe_le_norm u)
                (UnitAddTorus.torusHeatKernel_pos ht2_pos (u - v)).le)
      _ = ‖Ψ‖ := by
          simp_rw [sub_eq_add_neg]
          rw [integral_mul_const, integral_add_right_eq_self K (-v) (μ := volume),
            UnitAddTorus.integral_torusHeatKernel ht2_pos, one_mul]
  have hΦ_lip : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      |Φ (fun i ↦ (x₁.ofLp i : UnitAddCircle)) - Φ (fun i ↦ (x₂.ofLp i : UnitAddCircle))| ≤
        L_K * ‖Ψ‖ * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    let p₁ : UnitAddTorus (Fin d) := fun i ↦ (x₁.ofLp i : UnitAddCircle)
    let p₂ : UnitAddTorus (Fin d) := fun i ↦ (x₂.ofLp i : UnitAddCircle)
    have hint1 : Integrable (fun u : UnitAddTorus (Fin d) ↦ K (u - p₁) * Ψ u) :=
      (((hK_cont.comp (continuous_id.sub continuous_const)).mul Ψ.continuous)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    have hint2 : Integrable (fun u : UnitAddTorus (Fin d) ↦ K (u - p₂) * Ψ u) :=
      (((hK_cont.comp (continuous_id.sub continuous_const)).mul Ψ.continuous)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    have hpt_u : ∀ u : UnitAddTorus (Fin d),
        |K (u - p₁) * Ψ u - K (u - p₂) * Ψ u| ≤ L_K * ‖Ψ‖ * ‖x₁ - x₂‖ := fun u ↦ by
      obtain ⟨yu, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe u
      let wu : EuclideanSpace ℝ (Fin d) := toLp 2 yu
      have hsub1 : (fun i : Fin d ↦ (yu i : UnitAddCircle)) - p₁ =
          fun i ↦ ((wu - x₁).ofLp i : UnitAddCircle) := by
        ext i; simp [wu, p₁, QuotientAddGroup.mk_sub]
      have hsub2 : (fun i : Fin d ↦ (yu i : UnitAddCircle)) - p₂ =
          fun i ↦ ((wu - x₂).ofLp i : UnitAddCircle) := by
        ext i; simp [wu, p₂, QuotientAddGroup.mk_sub]
      rw [← sub_mul, abs_mul, hsub1, hsub2]
      have h1 := hK_lip (wu - x₁) (wu - x₂)
      rw [show (wu - x₁) - (wu - x₂) = -(x₁ - x₂) by abel, norm_neg] at h1
      exact (mul_le_mul h1 (Ψ.norm_coe_le_norm _) (abs_nonneg _)
        (mul_nonneg hLK.le (norm_nonneg _))).trans_eq (by ring)
    dsimp only [Φ]
    rw [← integral_sub hint1 hint2]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
        (ae_of_all _ hpt_u)).trans_eq (by simp [probReal_univ]))
  have hfub_cont : ∫ v : UnitAddTorus (Fin d), g v * Φ v =
      ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u := by
    let H : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ :=
      fun p ↦ g p.1 * (K (p.2 - p.1) * Ψ p.2)
    have hH_cont : Continuous H :=
      (g.continuous.comp continuous_fst).mul
        ((hK_cont.comp (continuous_snd.sub continuous_fst)).mul (Ψ.continuous.comp continuous_snd))
    have hH_int : Integrable H (volume.prod volume) :=
      hH_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hl : (∫ v : UnitAddTorus (Fin d), g v * Φ v) =
        ∫ v : UnitAddTorus (Fin d), ∫ u : UnitAddTorus (Fin d), H (v, u) :=
      integral_congr_ae (ae_of_all _ fun v ↦ (integral_const_mul (g v) _).symm)
    have hr : (∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u) =
        ∫ u : UnitAddTorus (Fin d), ∫ v : UnitAddTorus (Fin d), H (v, u) :=
      integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only
        rw [torusHalfLaplacianFlow_of_pos d g ht_pos u, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only [H]; ring))
    rw [hl, hr, integral_integral_swap hH_int]
  have hstep4b : |m_mid - ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u| ≤
      Real.sqrt d * (Lg + ‖g‖ * L_K) * ‖Ψ‖ / (N : ℝ) := by
    rw [← hfub_cont]
    refine (abs_sum_torusUniform_mul_sub_integral_le (f := fun v ↦ g v * Φ v)
      (L := (Lg + ‖g‖ * L_K) * ‖Ψ‖) fun x₁ x₂ ↦ ?_).trans_eq (by ring)
    have h1 := hlip_g x₁ x₂
    have h2 := hΦ_lip x₁ x₂
    have h3 := hΦ_sup (fun i ↦ (x₁.ofLp i : UnitAddCircle))
    have h4 := g.norm_coe_le_norm (fun i ↦ (x₂.ofLp i : UnitAddCircle))
    calc
      |g (fun i ↦ (x₁.ofLp i : UnitAddCircle)) * Φ (fun i ↦ (x₁.ofLp i : UnitAddCircle)) -
        g (fun i ↦ (x₂.ofLp i : UnitAddCircle)) * Φ (fun i ↦ (x₂.ofLp i : UnitAddCircle))|
        ≤ |g (fun i ↦ (x₁.ofLp i : UnitAddCircle)) - g (fun i ↦ (x₂.ofLp i : UnitAddCircle))| *
            |Φ (fun i ↦ (x₁.ofLp i : UnitAddCircle))| +
          |g (fun i ↦ (x₂.ofLp i : UnitAddCircle))| *
            |Φ (fun i ↦ (x₁.ofLp i : UnitAddCircle)) -
              Φ (fun i ↦ (x₂.ofLp i : UnitAddCircle))| := by
          have hid : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ * b₁ - a₂ * b₂ =
              (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := fun _ _ _ _ ↦ by ring
          rw [hid]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (Lg * ‖x₁ - x₂‖) * ‖Ψ‖ + ‖g‖ * (L_K * ‖Ψ‖ * ‖x₁ - x₂‖) :=
          add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (mul_nonneg hLg (norm_nonneg _)))
            (mul_le_mul h4 h2 (abs_nonneg _) (norm_nonneg g))
      _ = ((Lg + ‖g‖ * L_K) * ‖Ψ‖) * ‖x₁ - x₂‖ := by ring
  -- Combine all four steps via triangle inequality under `∫ ω, ... ∂avgEnvLaw d N`.
  let I_cont : ℝ := ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u
  let R_const : ℝ := |m_rw - m_gN| + |m_gN - m_K| + |m_K - m_mid| + |m_mid - I_cont|
  have hpt_tri : ∀ ω : AvgEnv d N,
      |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - I_cont| ≤
        |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - m_rw| + R_const :=
    fun ω ↦ by
      dsimp only [R_const]
      have h1 := abs_sub_le (∑ x, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) m_rw I_cont
      have h2 := abs_sub_le m_rw m_gN I_cont
      have h3 := abs_sub_le m_gN m_K I_cont
      have h4 := abs_sub_le m_K m_mid I_cont
      linarith
  have hint_total : Integrable (fun ω ↦
      |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - I_cont|)
      (avgEnvLaw d N) := by
    simp_rw [etaProcess_def]
    exact integrable_comp_etaTransition d N
      (F := fun M ↦ |(∑ x : Fin d → ZMod N, (ξ ᵥ* M) x * Ψ (torusEmbed x)) - I_cont|)
      (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s
  have hint_fl : Integrable (fun ω ↦
      |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - m_rw|)
      (avgEnvLaw d N) := by
    simp_rw [etaProcess_def]
    exact integrable_comp_etaTransition d N
      (F := fun M ↦ |(∑ x : Fin d → ZMod N, (ξ ᵥ* M) x * Ψ (torusEmbed x)) - m_rw|)
      (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s
  have htotal : ∫ ω,
        |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - I_cont|
        ∂avgEnvLaw d N ≤
      (∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - m_rw|
        ∂avgEnvLaw d N) + R_const := by
    refine (integral_mono hint_total (hint_fl.add (integrable_const R_const)) hpt_tri).trans_eq ?_
    exact (integral_add hint_fl (integrable_const R_const)).trans
      (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
  have hnum_le : ‖Ψ‖ * C_fl + ‖g‖ * ‖Ψ‖ * C_clt +
        Real.sqrt d * ‖g‖ * (M_K * LΨ + L_K * ‖Ψ‖) +
        Real.sqrt d * (Lg + ‖g‖ * L_K) * ‖Ψ‖ ≤
      C * ((1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) := by
    have hdiff : C * ((1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) -
        (‖Ψ‖ * C_fl + ‖g‖ * ‖Ψ‖ * C_clt +
          Real.sqrt d * ‖g‖ * (M_K * LΨ + L_K * ‖Ψ‖) +
          Real.sqrt d * (Lg + ‖g‖ * L_K) * ‖Ψ‖) =
        C_fl * ((‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) +
        C_clt * ((1 + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) +
        Real.sqrt d * ((1 + M_K + 2 * L_K) * ‖Ψ‖ + (1 + M_K) * ‖g‖ * ‖Ψ‖ +
          (M_K + 2 * L_K) * Lg * ‖Ψ‖ + (1 + 2 * L_K) * ‖g‖ * LΨ) := by
      dsimp only [C]; ring
    have hnn : 0 ≤ C_fl * ((‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) +
        C_clt * ((1 + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) +
        Real.sqrt d * ((1 + M_K + 2 * L_K) * ‖Ψ‖ + (1 + M_K) * ‖g‖ * ‖Ψ‖ +
          (M_K + 2 * L_K) * Lg * ‖Ψ‖ + (1 + 2 * L_K) * ‖g‖ * LΨ) := by
      positivity
    linarith
  calc
    ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - I_cont|
        ∂avgEnvLaw d N
      ≤ ‖Ψ‖ * C_fl / (N : ℝ) +
          ((‖Ψ‖ * ∑ y : Fin d → ZMod N, torusUniform d N y *
              |ξ y / torusUniform d N y - g (torusEmbed y)|) +
            ‖g‖ * ‖Ψ‖ * C_clt / (N : ℝ) +
            Real.sqrt d * ‖g‖ * (M_K * LΨ + L_K * ‖Ψ‖) / (N : ℝ) +
            Real.sqrt d * (Lg + ‖g‖ * L_K) * ‖Ψ‖ / (N : ℝ)) := by
        dsimp only [R_const] at htotal
        linarith [htotal, hstep1, hstep2, hstep3, hstep4a, hstep4b]
    _ = (‖Ψ‖ * C_fl + ‖g‖ * ‖Ψ‖ * C_clt +
          Real.sqrt d * ‖g‖ * (M_K * LΨ + L_K * ‖Ψ‖) +
          Real.sqrt d * (Lg + ‖g‖ * L_K) * ‖Ψ‖) / (N : ℝ) +
        ‖Ψ‖ * ∑ y : Fin d → ZMod N, torusUniform d N y *
          |ξ y / torusUniform d N y - g (torusEmbed y)| := by ring
    _ ≤ C * ((1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) / (N : ℝ) +
        ‖Ψ‖ * ∑ y : Fin d → ZMod N, torusUniform d N y *
          |ξ y / torusUniform d N y - g (torusEmbed y)| := by
        linarith [div_le_div_of_nonneg_right hnum_le hN_pos.le]

/-- Fixed-Lipschitz corollary of `exists_hydrodynamic_limit_lipschitz_le`: for any fixed Lipschitz
`g, Ψ ∈ C(𝕋^d)`, the hydrodynamic pairing error is `O(1 / N)` plus `‖Ψ‖ * ‖ξ / π - g(· / N)‖₁`
uniformly over `t ∈ Set.Icc a b` and all initial laws `ξ`. -/
theorem exists_hydrodynamic_limit_of_lipschitz {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {g Ψ : C(UnitAddTorus (Fin d), ℝ)} {Lg LΨ : ℝ}
    (hLg : 0 ≤ Lg) (hLΨ : 0 ≤ LΨ)
    (hlip_g : ∀ x y : EuclideanSpace ℝ (Fin d),
      |g (fun i ↦ (x.ofLp i : UnitAddCircle)) -
        g (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ Lg * ‖x - y‖)
    (hlip_Ψ : ∀ x y : EuclideanSpace ℝ (Fin d),
      |Ψ (fun i ↦ (x.ofLp i : UnitAddCircle)) -
        Ψ (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ LΨ * ‖x - y‖) :
    ∃ C' > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        ∀ {ξ : (Fin d → ZMod N) → ℝ}, IsProbDist ξ →
          ∀ {t : ℝ}, t ∈ Set.Icc a b →
            ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ (t * (N : ℝ) ^ 2) ω x *
                  Ψ (torusEmbed x)) -
                ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|
                ∂avgEnvLaw d N ≤
              C' / (N : ℝ) +
                ‖Ψ‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
                  |ξ x / torusUniform d N x - g (torusEmbed x)| := by
  obtain ⟨C, hC, N₀, hN₀, hbd⟩ := exists_hydrodynamic_limit_lipschitz_le hd ha hab
  let C' : ℝ := C * ((1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) + 1
  have hC'_pos : 0 < C' := by
    have hg0 : 0 ≤ ‖g‖ := norm_nonneg g
    have hΨ0 : 0 ≤ ‖Ψ‖ := norm_nonneg Ψ
    have hinner : 0 ≤ (1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ := by positivity
    dsimp only [C']; positivity
  refine ⟨C', hC'_pos, N₀, hN₀, fun {N} _ hN {ξ} hξ {t} ht ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine (hbd hN hξ hLg hLΨ hlip_g hlip_Ψ ht).trans ?_
  have hle : C * ((1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) / (N : ℝ) ≤ C' / (N : ℝ) :=
    div_le_div_of_nonneg_right (by dsimp only [C']; linarith) hN_pos.le
  linarith

/-- Supremum-over-`[a, b]` formulation of Proposition 2.5 (`pr:limit-profile`, `main.tex`
line 390). -/
theorem csup_limit_profile_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ {p : ℝ}, p ∈ Set.Icc 1 2 →
        sSup {r : ℝ | ∃ t ∈ Set.Icc a b,
          r = |avgLpDist d N p (Pi.single 0 1) (t * (N : ℝ) ^ 2) -
            (∫ u : UnitAddTorus (Fin d),
              |UnitAddTorus.torusHeatKernel d (t / 2) u - 1| ^ p) ^ (1 / p)|} ≤
          C / (N : ℝ) := by
  obtain ⟨C, hC, N₀, hN₀, hbd⟩ := exists_limit_profile_sup_le hd ha hab
  refine ⟨C, hC, N₀, hN₀, fun {N} _ hN {p} hp ↦ ?_⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  exact csSup_le ⟨_, ⟨a, ha_mem, rfl⟩⟩ fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hbd hN hp ht

/-- Supremum-over-`[a, b]` formulation of Corollary 2.6 (`cor:HDL`, `main.tex` line 402) in the
repaired Lipschitz regime. -/
theorem csup_hydrodynamic_limit_lipschitz_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        ∀ {ξ : (Fin d → ZMod N) → ℝ}, IsProbDist ξ →
          ∀ {g Ψ : C(UnitAddTorus (Fin d), ℝ)} {Lg LΨ : ℝ},
            0 ≤ Lg → 0 ≤ LΨ →
            (∀ x y : EuclideanSpace ℝ (Fin d),
              |g (fun i ↦ (x.ofLp i : UnitAddCircle)) -
                g (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ Lg * ‖x - y‖) →
            (∀ x y : EuclideanSpace ℝ (Fin d),
              |Ψ (fun i ↦ (x.ofLp i : UnitAddCircle)) -
                Ψ (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ LΨ * ‖x - y‖) →
            sSup {r : ℝ | ∃ t ∈ Set.Icc a b,
              r = ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ (t * (N : ℝ) ^ 2) ω x *
                    Ψ (torusEmbed x)) -
                  ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|
                  ∂avgEnvLaw d N} ≤
              C * ((1 + ‖g‖ + Lg) * ‖Ψ‖ + ‖g‖ * LΨ) / (N : ℝ) +
                ‖Ψ‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
                  |ξ x / torusUniform d N x - g (torusEmbed x)| := by
  obtain ⟨C, hC, N₀, hN₀, hbd⟩ := exists_hydrodynamic_limit_lipschitz_le hd ha hab
  refine ⟨C, hC, N₀, hN₀, fun {N} _ hN {ξ} hξ {g Ψ Lg LΨ} hLg hLΨ hlip_g hlip_Ψ ↦ ?_⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  exact csSup_le ⟨_, ⟨a, ha_mem, rfl⟩⟩ fun _ ⟨t, ht, hr⟩ ↦
    hr ▸ hbd hN hξ hLg hLΨ hlip_g hlip_Ψ ht

end Papers.arxiv_2311_14176
end
