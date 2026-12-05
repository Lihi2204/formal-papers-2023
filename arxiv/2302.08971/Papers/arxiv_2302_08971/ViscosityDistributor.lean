module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simon-Christian Klein and Thomas Sonar, "Entropy-aware non-oscillatory high-order finite volume
methods using the Dafermos entropy rate criterion", arXiv:2302.08971 (v1),
https://arxiv.org/abs/2302.08971. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.08971/README.md. -/

public import Papers.arxiv_2302_08971.Fluxes
public import Papers.arxiv_2302_08971.Reconstruction

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Burgers' Dafermos Optimizer and Viscosity Redistribution

This module formalizes Section 3b (`3b_fluxes.tex`) of Klein and Sonar (`arXiv:2302.08971v1`):

1. **Burgers' Dafermos optimizer (`3b_fluxes.tex` Example 2)**:
   - `burgersDafermosOptimizer` and `burgersDafermosOptimizer_isMinimizer` giving the closed-form
     minimizer for $f(u) = \frac{1}{2} u^2$ over compact intervals $[a, b]$ for all
     $u_l, u_r \in \mathbb{R}$ (handling $u_l = u_r$, $u_l < u_r$, and $u_l > u_r$, including the
     $|a| = |b|$ tie).
2. **Viscosity form and unboundedness counterexample (`3b_fluxes.tex` §3.2.2, `eq:dispsplit`)**:
   - `viscositySplit` (`eq:dispsplit`), `mlfViscosity`, and
     `unbounded_mlfViscosity_counterexample` (near-zero interface jump at a smooth extremum).
3. **Viscosity distributor and Lemma 2 (`3b_fluxes.tex` §3.2.2)**:
   - `sigmaWeightedJumpSum`, `sigmaDissipation`, `redistributedViscosity`,
     `lemma_viscosity_distributor_entropy_monotone` (exact preservation at $A = 1$ and
     monotonicity $\le$ for $A \ge 1$ under periodic $\mathbb{Z}/N\mathbb{Z}$ indexing), and
     `lemma_viscosity_distributor_totalFVEntropy_le` (full interface-flux total finite-volume
     entropy dissipation comparison with arbitrary base flux `f_c`).
4. **Lemma 3 (`lem:viscbound`) erratum, counterexample, and sharp repair (`3b_fluxes.tex` lines
   233–289)**:
   - `lemma_viscbound_counterexample`: concrete $\mathbb{Z}/6\mathbb{Z}$ linear-advection instance
     ($f(u)=u$, $U(u)=u^2/2$, $A=1$, $p=1$, $\sigma \equiv 1/3$, $C_2 = 8/25$, $C_1=C_3=C_4=C_5=1$)
     whose redistributed viscosity $29/9$ strictly exceeds the unadjusted bound $25/8$.
   - `lemma_viscbound_sharp_repair` and `cauchy_schwarz_stencil_sq_ratio_sharp`: corrected upper
     bound incorporating the exact stencil aspect factor $(1 + \sqrt{2p + 1}) / 2$, together with
     exact sharpness attainment for every $p \in \mathbb{N}$.
   - `linear_const_exact_tv_bound` and `linear_const_exact_tv_bound_poly_witness`: Lipschitz TV
     bound for constant-exact linear base reconstructions (`3b_fluxes.tex` lines 273–284) and
     concrete conservative polynomial reconstruction witness on `Fin 3`.
   - `single_spike_redistributed_viscosity_eq` and `single_spike_redistributed_viscosity_witness`:
     single-spike analysis motivating $A = 1 / \sigma_0$ (`fig:Alowb`) and explicit `ZMod 4`
     joint-hypothesis witness.

## Main declarations

- `Papers.«arxiv-2302.08971».burgersDafermosOptimizer`
- `Papers.«arxiv-2302.08971».burgersDafermosOptimizer_isMinimizer`
- `Papers.«arxiv-2302.08971».viscositySplit`
- `Papers.«arxiv-2302.08971».mlfViscosity`
- `Papers.«arxiv-2302.08971».unbounded_mlfViscosity_counterexample`
- `Papers.«arxiv-2302.08971».sigmaWeightedJumpSum`
- `Papers.«arxiv-2302.08971».sigmaDissipation`
- `Papers.«arxiv-2302.08971».redistributedViscosity`
- `Papers.«arxiv-2302.08971».lemma_viscosity_distributor_entropy_monotone`
- `Papers.«arxiv-2302.08971».lemma_viscosity_distributor_totalFVEntropy_le`
- `Papers.«arxiv-2302.08971».lemma_viscbound_counterexample`
- `Papers.«arxiv-2302.08971».lemma_viscbound_sharp_repair`
- `Papers.«arxiv-2302.08971».cauchy_schwarz_stencil_sq_ratio_sharp`
- `Papers.«arxiv-2302.08971».linear_const_exact_tv_bound`
- `Papers.«arxiv-2302.08971».linear_const_exact_tv_bound_poly_witness`
- `Papers.«arxiv-2302.08971».single_spike_redistributed_viscosity_eq`
- `Papers.«arxiv-2302.08971».single_spike_redistributed_viscosity_witness`

## Source correspondence

- `3b_fluxes.tex`:
  - Example 2: `burgersDafermosOptimizer`, `burgersDafermosOptimizer_isMinimizer`.
  - `eq:dispsplit`, `fig:brokenf`: `viscositySplit`, `mlfViscosity`,
    `unbounded_mlfViscosity_counterexample`.
  - Lemma (`The viscosity distributor is entropy dissipation monotone`):
    `sigmaWeightedJumpSum`, `sigmaDissipation`, `redistributedViscosity`,
    `lemma_viscosity_distributor_entropy_monotone`,
    `lemma_viscosity_distributor_totalFVEntropy_le`.
  - Lemma `\label{lem:viscbound}` (`The viscosity distributor bounds viscosity`):
    `lemma_viscbound_counterexample`, `lemma_viscbound_sharp_repair`,
    `cauchy_schwarz_stencil_sq_ratio_sharp`.
  - Constant-exact linear TV bound and $A = 1/\sigma_0$ (`fig:Alowb`):
    `linear_const_exact_tv_bound`, `linear_const_exact_tv_bound_poly_witness`,
    `single_spike_redistributed_viscosity_eq`, `single_spike_redistributed_viscosity_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2302_08971

open scoped InnerProductSpace

/-! ### 1. Burgers' Dafermos Optimizer (`3b_fluxes.tex` Example 2) -/

section BurgersOptimizer

/-- Closed-form Dafermos optimizer (`3b_fluxes.tex` Example 2) for Burgers' flux $f(u) = u^2/2$
on a compact convex interval $[a, b] \subseteq \mathbb{R}$. -/
noncomputable def burgersDafermosOptimizer (a b u_l u_r : ℝ) : ℝ :=
  if u_l < u_r then
    if 0 ∈ Set.Icc a b then 0
    else if 0 < a then a
    else b
  else
    if |b| ≥ |a| then b else a

theorem burgersDafermosOptimizer_mem_Icc {a b : ℝ} (hab : a ≤ b) (u_l u_r : ℝ) :
    burgersDafermosOptimizer a b u_l u_r ∈ Set.Icc a b := by
  dsimp [burgersDafermosOptimizer]
  split_ifs with hlt h0 ha hge
  · exact h0
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩
  · exact ⟨hab, le_rfl⟩
  · exact ⟨le_rfl, hab⟩

/-- **Example 2 (`3b_fluxes.tex`)**: for strictly convex differentiable entropy `U : ℝ → ℝ` and
`a ≤ b`, `burgersDafermosOptimizer a b u_l u_r` minimizes `(U' u_r - U' u_l) * (u^2 / 2)` over all
`u ∈ Set.Icc a b`. -/
theorem burgersDafermosOptimizer_isMinimizer {U U' : ℝ → ℝ}
    (hU : StrictConvexOn ℝ Set.univ U) (hU' : ∀ x, HasDerivAt U (U' x) x)
    {a b : ℝ} (hab : a ≤ b) (u_l u_r : ℝ) :
    burgersDafermosOptimizer a b u_l u_r ∈ Set.Icc a b ∧
      ∀ u ∈ Set.Icc a b,
        (U' u_r - U' u_l) * ((burgersDafermosOptimizer a b u_l u_r) ^ 2 / 2) ≤
          (U' u_r - U' u_l) * (u ^ 2 / 2) := by
  refine ⟨burgersDafermosOptimizer_mem_Icc hab u_l u_r, fun u hu ↦ ?_⟩
  rcases eq_or_ne u_l u_r with rfl | hne
  · simp
  · rcases hu with ⟨hau, hub⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [scalar_dafermos_godunov_min_iff hU hU' hlt (fun x ↦ x ^ 2 / 2)]
      dsimp [burgersDafermosOptimizer]
      simp only [hlt, ↓reduceIte]
      split_ifs with h0 ha
      · rw [zero_pow (by norm_num), zero_div]
        exact div_nonneg (sq_nonneg u) zero_le_two
      · nlinarith
      · have hbn : b < 0 := by
          by_contra hnb
          push Not at hnb
          have hle : a ≤ 0 := by
            by_contra hna
            push Not at hna
            exact ha hna
          exact h0 ⟨hle, hnb⟩
        nlinarith
    · rw [scalar_dafermos_godunov_max_iff hU hU' hgt (fun x ↦ x ^ 2 / 2)]
      dsimp [burgersDafermosOptimizer]
      simp only [not_lt.mpr hgt.le, ↓reduceIte]
      have habs : |u| ≤ max |a| |b| := by
        rw [abs_le]
        constructor
        · have h1 : -|a| ≤ a := neg_abs_le a
          have h2 : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left |a| |b|)
          linarith
        · exact hub.trans ((le_abs_self b).trans (le_max_right |a| |b|))
      have hsq : u ^ 2 ≤ (max |a| |b|) ^ 2 := by
        rw [← sq_abs u]
        exact sq_le_sq' (by linarith [abs_nonneg u, le_max_left |a| |b|, abs_nonneg a]) habs
      split_ifs with hge
      · rw [max_eq_right hge] at hsq
        rw [sq_abs] at hsq
        linarith
      · push Not at hge
        rw [max_eq_left hge.le] at hsq
        rw [sq_abs] at hsq
        linarith

end BurgersOptimizer

/-! ### 2. Viscosity Splitting and Unbounded Viscosity Counterexample -/

section ViscositySplitting

variable {k : ℕ}

/-- Numerical viscosity splitting (`eq:dispsplit`): separating the base flux dissipation from the
quadratic entropy dissipation `- μ * ‖dU_r - dU_l‖ ^ 2`. -/
theorem viscositySplit (f_uc dU_l dU_r : EuclideanSpace ℝ (Fin k)) (μ : ℝ) :
    ⟪dU_r - dU_l, f_uc + μ • (dU_l - dU_r)⟫_ℝ =
      ⟪dU_r - dU_l, f_uc⟫_ℝ - μ * ‖dU_r - dU_l‖ ^ 2 := by
  have hsub : dU_l - dU_r = -(dU_r - dU_l) := (neg_sub dU_r dU_l).symm
  rw [inner_add_right, inner_smul_right, hsub, inner_neg_right, real_inner_self_eq_norm_sq]
  ring

/-- Scalar viscosity coefficient of the Modified Lax–Friedrichs flux (`3b_fluxes.tex` line 42),
set to `0` when `dU_l = dU_r`. -/
noncomputable def mlfViscosity (L_f r : ℝ) (dU_l dU_r : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if dU_l = dU_r then 0 else L_f * r / ‖dU_l - dU_r‖

theorem mlfViscosity_eq_mlf (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u_c : EuclideanSpace ℝ (Fin k)) (r L_f : ℝ) (dU_l dU_r : EuclideanSpace ℝ (Fin k)) :
    modifiedLaxFriedrichsFlux f u_c r L_f dU_l dU_r =
      f u_c + (mlfViscosity L_f r dU_l dU_r) • (dU_l - dU_r) := by
  by_cases h : dU_l = dU_r
  · simp [modifiedLaxFriedrichsFlux_of_eq, mlfViscosity, h]
  · simp [modifiedLaxFriedrichsFlux_of_ne, mlfViscosity, h]

/-- **Counterexample for bounded MLF viscosity (`fig:brokenf`, `3b_fluxes.tex` lines 83–88)**:
for fixed positive `L_f > 0`, `r > 0`, and arbitrarily large bound `M : ℝ`, smooth profiles near an
extremum can have arbitrarily close adjacent cell averages `u_l ≠ u_r` (with `U(u) = u^2/2`), making
the unregularized MLF viscosity `mlfViscosity L_f r dU_l dU_r` strictly exceed `M`. -/
theorem unbounded_mlfViscosity_counterexample {L_f r : ℝ} (hL : 0 < L_f) (hr : 0 < r) (M : ℝ) :
    ∃ dU_l dU_r : EuclideanSpace ℝ (Fin 1),
      dU_l ≠ dU_r ∧ M < mlfViscosity L_f r dU_l dU_r := by
  let δ : ℝ := (L_f * r) / (2 * (max M 0 + 1))
  have hδ_pos : 0 < δ := by positivity
  let dU_l : EuclideanSpace ℝ (Fin 1) := 0
  let dU_r : EuclideanSpace ℝ (Fin 1) := δ • EuclideanSpace.single 0 (1 : ℝ)
  have hne : dU_l ≠ dU_r := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [dU_l, dU_r] at h0
    linarith
  have hnorm : ‖dU_l - dU_r‖ = δ := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  refine ⟨dU_l, dU_r, hne, ?_⟩
  have hvisc : mlfViscosity L_f r dU_l dU_r = L_f * r / ‖dU_l - dU_r‖ := by
    dsimp [mlfViscosity]
    split_ifs with h0
    · exact absurd h0 hne
    · rfl
  rw [hvisc, hnorm]
  have hcalc : L_f * r / δ = 2 * (max M 0 + 1) := by
    dsimp [δ]
    have h1 : 0 < max M 0 + 1 := by positivity
    field_simp [hL.ne', hr.ne', h1.ne']
  rw [hcalc]
  have hm : M ≤ max M 0 := le_max_left M 0
  have h0 : 0 ≤ max M 0 := le_max_right M 0
  linarith

end ViscositySplitting

/-! ### 3. Viscosity Distributor and Entropy Dissipation Monotonicity (`Lemma 2`) -/

section ViscosityDistributor

variable {N k : ℕ} [NeZero N]

/-- Weighted squared entropy-variable jump sum
$\sum_{l = -p}^p \sigma_l \|dU_{m+l+1} - dU_{m+l}\|^2$ on a periodic `N`-cell grid (`3b_fluxes.tex`
lines 189–190). -/
noncomputable def sigmaWeightedJumpSum (p : ℕ) (σ : ℤ → ℝ)
    (dU : ZMod N → EuclideanSpace ℝ (Fin k)) (m : ZMod N) : ℝ :=
  ∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), σ l * ‖dU (m + (l : ZMod N) + 1) - dU (m + (l : ZMod N))‖ ^ 2

omit [NeZero N] in
theorem sigmaWeightedJumpSum_nonneg (p : ℕ) {σ : ℤ → ℝ} (hσ : ∀ l, 0 ≤ σ l)
    (dU : ZMod N → EuclideanSpace ℝ (Fin k)) (m : ZMod N) :
    0 ≤ sigmaWeightedJumpSum p σ dU m :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (hσ l) (sq_nonneg _)

/-- Entropy dissipation rate `- dE_σ / dt_{m+1/2}` associated with the kernel `σ`. -/
noncomputable def sigmaDissipation (p : ℕ) (σ : ℤ → ℝ)
    (dU : ZMod N → EuclideanSpace ℝ (Fin k)) (m : ZMod N) : ℝ :=
  -sigmaWeightedJumpSum p σ dU m

/-- Redistributed viscosity (`3b_fluxes.tex` line 196):
$(\sigma \eavs \mu)_{k+1/2} = A \sum_{l = -p}^p \sigma_l \frac{\|dU_{k+l+1} - dU_{k+l}\|^2
\mu_{k+l+1/2}}{\sum_{j=-p}^p \sigma_j \|dU_{k+l+j+1} - dU_{k+l+j}\|^2}$, cleanly guarded to `0`
when the denominator vanishes (in which case each contributing term is also `0` whenever `σ ≥ 0`
and `σ 0 > 0`). -/
noncomputable def redistributedViscosity (p : ℕ) (A : ℝ) (σ : ℤ → ℝ)
    (dU : ZMod N → EuclideanSpace ℝ (Fin k)) (μ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  A * ∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
    let m : ZMod N := i + (l : ZMod N)
    let den := sigmaWeightedJumpSum p σ dU m
    if den = 0 then 0
    else σ l * (‖dU (m + 1) - dU m‖ ^ 2 * μ m / den)

omit [NeZero N] in
theorem redistributedViscosity_nonneg {p : ℕ} {A : ℝ} (hA : 0 ≤ A) {σ : ℤ → ℝ} (hσ : ∀ l, 0 ≤ σ l)
    (dU : ZMod N → EuclideanSpace ℝ (Fin k)) {μ : ZMod N → ℝ} (hμ : ∀ i, 0 ≤ μ i) (i : ZMod N) :
    0 ≤ redistributedViscosity p A σ dU μ i := by
  refine mul_nonneg hA (Finset.sum_nonneg fun l _ ↦ ?_)
  dsimp only
  split_ifs with hd
  · exact le_rfl
  · exact mul_nonneg (hσ l) (div_nonneg (mul_nonneg (sq_nonneg _) (hμ _))
      (sigmaWeightedJumpSum_nonneg p hσ dU _))

private lemma neg_mem_Icc_iff_mem (p : ℕ) (l : ℤ) :
    -l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) ↔ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) := by
  simp only [Finset.mem_Icc]
  omega

omit [NeZero N] in
private lemma term_eq_zero_of_denom_zero {p : ℕ} {σ : ℤ → ℝ} (hσ_nn : ∀ l, 0 ≤ σ l)
    (hσ0 : 0 < σ 0) {dU : ZMod N → EuclideanSpace ℝ (Fin k)} {m : ZMod N}
    (hden : sigmaWeightedJumpSum p σ dU m = 0) :
    ‖dU (m + 1) - dU m‖ ^ 2 = 0 := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    mul_nonneg (hσ_nn l) (sq_nonneg _)).mp hden 0 h0_mem
  simp only [Int.cast_zero, add_zero] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hσ0.ne'

private lemma total_dissipation_redistributed_eq_one {p : ℕ} {σ : ℤ → ℝ}
    (hσ_nn : ∀ l, 0 ≤ σ l) (hσ_symm : ∀ l, σ (-l) = σ l)
    (hσ0 : 0 < σ 0) (dU : ZMod N → EuclideanSpace ℝ (Fin k)) (μ : ZMod N → ℝ) :
    ∑ i : ZMod N, -(redistributedViscosity p 1 σ dU μ i * ‖dU (i + 1) - dU i‖ ^ 2) =
      ∑ i : ZMod N, -(μ i * ‖dU (i + 1) - dU i‖ ^ 2) := by
  let S : Finset ℤ := Finset.Icc (-(p : ℤ)) (p : ℤ)
  have hleft_pos :
      ∑ i : ZMod N, redistributedViscosity p 1 σ dU μ i * ‖dU (i + 1) - dU i‖ ^ 2 =
        ∑ i : ZMod N, μ i * ‖dU (i + 1) - dU i‖ ^ 2 := by
    simp_rw [redistributedViscosity, one_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hshift :
        ∑ l ∈ S, ∑ i : ZMod N,
          (if sigmaWeightedJumpSum p σ dU (i + (l : ZMod N)) = 0 then (0 : ℝ)
           else σ l * (‖dU (i + (l : ZMod N) + 1) - dU (i + (l : ZMod N))‖ ^ 2 *
             μ (i + (l : ZMod N)) / sigmaWeightedJumpSum p σ dU (i + (l : ZMod N)))) *
            ‖dU (i + 1) - dU i‖ ^ 2 =
        ∑ l ∈ S, ∑ m : ZMod N,
          (if sigmaWeightedJumpSum p σ dU m = 0 then (0 : ℝ)
           else σ (-l) * (‖dU (m + 1) - dU m‖ ^ 2 * μ m /
             sigmaWeightedJumpSum p σ dU m)) *
            ‖dU (m + ((-l : ℤ) : ZMod N) + 1) - dU (m + ((-l : ℤ) : ZMod N))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Fintype.sum_equiv (Equiv.addRight (l : ZMod N)) _ _ fun i ↦ ?_
      change (if sigmaWeightedJumpSum p σ dU (i + (l : ZMod N)) = 0 then (0 : ℝ)
          else σ l * (‖dU (i + (l : ZMod N) + 1) - dU (i + (l : ZMod N))‖ ^ 2 *
            μ (i + (l : ZMod N)) / sigmaWeightedJumpSum p σ dU (i + (l : ZMod N)))) *
          ‖dU (i + 1) - dU i‖ ^ 2 =
        (if sigmaWeightedJumpSum p σ dU (i + (l : ZMod N)) = 0 then (0 : ℝ)
          else σ (-l) * (‖dU (i + (l : ZMod N) + 1) - dU (i + (l : ZMod N))‖ ^ 2 *
            μ (i + (l : ZMod N)) / sigmaWeightedJumpSum p σ dU (i + (l : ZMod N)))) *
          ‖dU (i + (l : ZMod N) + ((-l : ℤ) : ZMod N) + 1) -
            dU (i + (l : ZMod N) + ((-l : ℤ) : ZMod N))‖ ^ 2
      have hid : i + (l : ZMod N) + ((-l : ℤ) : ZMod N) = i := by
        rw [Int.cast_neg]
        ring
      rw [hid, hσ_symm l]
    rw [hshift]
    have hrefl_S :
        ∑ l ∈ S, ∑ m : ZMod N,
          (if sigmaWeightedJumpSum p σ dU m = 0 then (0 : ℝ)
           else σ (-l) * (‖dU (m + 1) - dU m‖ ^ 2 * μ m /
             sigmaWeightedJumpSum p σ dU m)) *
            ‖dU (m + ((-l : ℤ) : ZMod N) + 1) - dU (m + ((-l : ℤ) : ZMod N))‖ ^ 2 =
        ∑ j ∈ S, ∑ m : ZMod N,
          (if sigmaWeightedJumpSum p σ dU m = 0 then (0 : ℝ)
           else σ j * (‖dU (m + 1) - dU m‖ ^ 2 * μ m /
             sigmaWeightedJumpSum p σ dU m)) *
            ‖dU (m + (j : ZMod N) + 1) - dU (m + (j : ZMod N))‖ ^ 2 := by
      refine Finset.sum_bij (fun l _ ↦ -l) (fun l hl ↦ (neg_mem_Icc_iff_mem p l).mpr hl)
        (fun a b _ _ hab ↦ neg_inj.mp hab) (fun j hj ↦ ⟨-j, (neg_mem_Icc_iff_mem p j).mpr hj,
          neg_neg j⟩) fun l _ ↦ rfl
    rw [hrefl_S, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hden : sigmaWeightedJumpSum p σ dU m = 0
    · have hj0 : ‖dU (m + 1) - dU m‖ ^ 2 = 0 :=
        term_eq_zero_of_denom_zero hσ_nn hσ0 hden
      simp [hden, hj0]
    · have hterm_sum :
          ∑ j ∈ S, (σ j * (‖dU (m + 1) - dU m‖ ^ 2 * μ m / sigmaWeightedJumpSum p σ dU m)) *
              ‖dU (m + (j : ZMod N) + 1) - dU (m + (j : ZMod N))‖ ^ 2 =
          (‖dU (m + 1) - dU m‖ ^ 2 * μ m / sigmaWeightedJumpSum p σ dU m) *
            sigmaWeightedJumpSum p σ dU m := by
        rw [sigmaWeightedJumpSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp only [hden, ↓reduceIte, hterm_sum]
      rw [div_mul_cancel₀ _ hden, mul_comm]
  simp only [Finset.sum_neg_distrib, hleft_pos]

/-- **Lemma 2 (`3b_fluxes.tex` lines 203–230)**: For a symmetric nonnegative discrete mollifier
`σ` on `[-p, p]` with `σ 0 > 0` (the normalization constant $\sum_l \sigma_l = 1$ cancels in the
ratio), the redistributed viscosity preserves total entropy dissipation identically when `A = 1`,
and is at least as entropy-dissipative as the original viscosity `μ` (i.e. has more negative total
entropy time derivative) whenever `A ≥ 1` and `μ ≥ 0`. -/
theorem lemma_viscosity_distributor_entropy_monotone
    (p : ℕ) {A : ℝ} (hA : 1 ≤ A) {σ : ℤ → ℝ} (hσ_nn : ∀ l, 0 ≤ σ l)
    (hσ_symm : ∀ l, σ (-l) = σ l) (hσ0 : 0 < σ 0)
    (dU : ZMod N → EuclideanSpace ℝ (Fin k)) {μ : ZMod N → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    (∑ i : ZMod N, ⟪dU (i + 1) - dU i,
        (redistributedViscosity p A σ dU μ i) • (dU i - dU (i + 1))⟫_ℝ ≤
      ∑ i : ZMod N, ⟪dU (i + 1) - dU i, μ i • (dU i - dU (i + 1))⟫_ℝ) ∧
    (A = 1 →
      ∑ i : ZMod N, ⟪dU (i + 1) - dU i,
          (redistributedViscosity p A σ dU μ i) • (dU i - dU (i + 1))⟫_ℝ =
        ∑ i : ZMod N, ⟪dU (i + 1) - dU i, μ i • (dU i - dU (i + 1))⟫_ℝ) := by
  have hinner_eq : ∀ (ν : ZMod N → ℝ) (i : ZMod N),
      ⟪dU (i + 1) - dU i, ν i • (dU i - dU (i + 1))⟫_ℝ = -(ν i * ‖dU (i + 1) - dU i‖ ^ 2) := by
    intro ν i
    have hsplit := viscositySplit (0 : EuclideanSpace ℝ (Fin k)) (dU i) (dU (i + 1)) (ν i)
    simpa using hsplit
  simp_rw [hinner_eq]
  have heq1 := total_dissipation_redistributed_eq_one (p := p) hσ_nn hσ_symm hσ0 dU μ
  have hscale : ∀ i : ZMod N,
      redistributedViscosity p A σ dU μ i = A * redistributedViscosity p 1 σ dU μ i := by
    intro i
    simp [redistributedViscosity]
  constructor
  · rw [← heq1]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hscale i]
    have hv1 : 0 ≤ redistributedViscosity p 1 σ dU μ i :=
      redistributedViscosity_nonneg zero_le_one hσ_nn dU hμ i
    have hprod : redistributedViscosity p 1 σ dU μ i * ‖dU (i + 1) - dU i‖ ^ 2 ≤
        A * redistributedViscosity p 1 σ dU μ i * ‖dU (i + 1) - dU i‖ ^ 2 := by
      have h1 : redistributedViscosity p 1 σ dU μ i ≤ A * redistributedViscosity p 1 σ dU μ i :=
        le_mul_of_one_le_left hv1 hA
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith
  · intro hA1
    subst hA1
    exact heq1

/-- **Total finite-volume entropy dissipation comparison (`3b_fluxes.tex` Lemma 2)**:
for any base interface flux `f_c : ZMod N → EuclideanSpace ℝ (Fin k)`, replacing the unregularized
viscosity `μ` in `F_MLF i = f_c i + μ i • (dU i - dU (i + 1))` by `redistributedViscosity`
yields total finite-volume entropy time derivative
$\sum_i \langle dU_i, F^{\mathrm{SV}}_{i-1} - F^{\mathrm{SV}}_i \rangle \le
\sum_i \langle dU_i, F^{\mathrm{MLF}}_{i-1} - F^{\mathrm{MLF}}_i \rangle$ for all $A \ge 1$,
with exact equality when $A = 1$. -/
theorem lemma_viscosity_distributor_totalFVEntropy_le
    (p : ℕ) {A : ℝ} (hA : 1 ≤ A) {σ : ℤ → ℝ} (hσ_nn : ∀ l, 0 ≤ σ l)
    (hσ_symm : ∀ l, σ (-l) = σ l) (hσ0 : 0 < σ 0)
    (dU : ZMod N → EuclideanSpace ℝ (Fin k)) {μ : ZMod N → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (f_c : ZMod N → EuclideanSpace ℝ (Fin k)) :
    let F_MLF : ZMod N → EuclideanSpace ℝ (Fin k) :=
      fun i ↦ f_c i + μ i • (dU i - dU (i + 1))
    let F_SV : ZMod N → EuclideanSpace ℝ (Fin k) :=
      fun i ↦ f_c i + redistributedViscosity p A σ dU μ i • (dU i - dU (i + 1))
    (∑ i : ZMod N, ⟪dU i, F_SV (i - 1) - F_SV i⟫_ℝ ≤
      ∑ i : ZMod N, ⟪dU i, F_MLF (i - 1) - F_MLF i⟫_ℝ) ∧
    (A = 1 →
      ∑ i : ZMod N, ⟪dU i, F_SV (i - 1) - F_SV i⟫_ℝ =
        ∑ i : ZMod N, ⟪dU i, F_MLF (i - 1) - F_MLF i⟫_ℝ) := by
  intro F_MLF F_SV
  have hsum_eq : ∀ F : ZMod N → EuclideanSpace ℝ (Fin k),
      ∑ i : ZMod N, ⟪dU i, F (i - 1) - F i⟫_ℝ =
        ∑ i : ZMod N, ⟪dU (i + 1) - dU i, F i⟫_ℝ := by
    intro F
    rw [totalFVEntropy_deriv_isolate_interface dU F 0]
    exact Finset.add_sum_erase Finset.univ (fun i ↦ ⟪dU (i + 1) - dU i, F i⟫_ℝ)
      (Finset.mem_univ 0)
  rw [hsum_eq F_SV, hsum_eq F_MLF]
  have hsplit_sum : ∀ ν : ZMod N → ℝ,
      (∑ i : ZMod N, ⟪dU (i + 1) - dU i, f_c i + ν i • (dU i - dU (i + 1))⟫_ℝ) =
        (∑ i : ZMod N, ⟪dU (i + 1) - dU i, f_c i⟫_ℝ) +
          (∑ i : ZMod N, ⟪dU (i + 1) - dU i, ν i • (dU i - dU (i + 1))⟫_ℝ) := by
    intro ν
    simp_rw [inner_add_right, Finset.sum_add_distrib]
  change (∑ i : ZMod N, ⟪dU (i + 1) - dU i,
      f_c i + redistributedViscosity p A σ dU μ i • (dU i - dU (i + 1))⟫_ℝ ≤
      ∑ i : ZMod N, ⟪dU (i + 1) - dU i, f_c i + μ i • (dU i - dU (i + 1))⟫_ℝ) ∧
    (A = 1 →
      ∑ i : ZMod N, ⟪dU (i + 1) - dU i,
        f_c i + redistributedViscosity p A σ dU μ i • (dU i - dU (i + 1))⟫_ℝ =
        ∑ i : ZMod N, ⟪dU (i + 1) - dU i, f_c i + μ i • (dU i - dU (i + 1))⟫_ℝ)
  rw [hsplit_sum (redistributedViscosity p A σ dU μ), hsplit_sum μ]
  rcases lemma_viscosity_distributor_entropy_monotone p hA hσ_nn hσ_symm hσ0 dU hμ with
    ⟨hle, heq⟩
  exact ⟨add_le_add_right hle _, fun hA1 ↦ by rw [heq hA1]⟩

end ViscosityDistributor

/-! ### 4. Lemma 3 (`lem:viscbound`) Erratum, Counterexample, and Sharp Repair -/

section ViscosityBound

/-- Local stencil total variation $\mathrm{TV}_{S_m}(u) = \sum_{l = -p}^p \|u_{m+l+1} - u_{m+l}\|$
on the symmetric `(2p + 1)`-edge window centered at interface `m`. -/
noncomputable def stencilTV {N k : ℕ} (p : ℕ)
    (u : ZMod N → EuclideanSpace ℝ (Fin k)) (m : ZMod N) : ℝ :=
  ∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), ‖u (m + (l : ZMod N) + 1) - u (m + (l : ZMod N))‖

theorem stencilTV_nonneg {N k : ℕ} (p : ℕ)
    (u : ZMod N → EuclideanSpace ℝ (Fin k)) (m : ZMod N) : 0 ≤ stencilTV p u m :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- **Counterexample to Lemma 3 (`lem:viscbound`, `3b_fluxes.tex` lines 233–271 of
`arXiv:2302.08971v1`)**:
Consider the genuine scalar conservation law $f(u) = u$ with strictly convex quadratic entropy
$U(u) = \frac{1}{2} u^2$ on `EuclideanSpace ℝ (Fin 1)` over a periodic `N = 6`-cell grid with
cell averages `(0, 1, 3, 4, 6, 7)`. Set $p = 1$, $A = 1$, uniform normalized mollifier
$\sigma_l = 1/3$ for $l \in [-1, 1]$ with lower bound $C_2 = 8/25 < 1/3$, entropy constants
$C_3 = C_4 = 1$, flux-speed bound $C_5 = 1$, and information radius indicator
$\mathcal{S}(m) = \mathrm{TV}_{S_m}(u)$ (so $C_1 = 1$). Every hypothesis of `lem:viscbound` holds
on the periodic conservation-law grid, yet the redistributed viscosity at interface `2 : ZMod 6`
equals `29 / 9 = 3.222...`, strictly exceeding `A * C_1 * C_2⁻¹ * C_3⁻² * C_4 * C_5 = 25 / 8`. -/
theorem lemma_viscbound_counterexample :
    let uVals : ZMod 6 → ℝ := ![0, 1, 3, 4, 6, 7]
    let u : ZMod 6 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ uVals i • EuclideanSpace.single 0 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let dU_map : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let dU : ZMod 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦ dU_map (u i)
    let σ : ℤ → ℝ := fun _ ↦ 1 / 3
    let A : ℝ := 1
    let C₁ : ℝ := 1
    let C₂ : ℝ := 8 / 25
    let C₃ : ℝ := 1
    let C₄ : ℝ := 1
    let C₅ : ℝ := 1
    let S_rad : ZMod 6 → ℝ := fun m ↦ stencilTV 1 u m
    let μ : ZMod 6 → ℝ := fun m ↦ mlfViscosity C₅ (S_rad m) (dU m) (dU (m + 1))
    IsEntropyPair f burgersVecEntropy burgersVecEntropy ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), IsStrictlyHyperbolic f x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt burgersVecEntropy (dU_map x) x) ∧
    (∀ l, 0 ≤ σ l) ∧
    (∀ l, σ (-l) = σ l) ∧
    (∑ l ∈ Finset.Icc (-1 : ℤ) 1, σ l = 1) ∧
    (∀ l ∈ Finset.Icc (-1 : ℤ) 1, C₂ < σ l) ∧
    (∀ m : ZMod 6, S_rad m ≤ C₁ * stencilTV 1 u m) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 1),
      C₃ * ‖x - y‖ ≤ ‖dU_map x - dU_map y‖ ∧ ‖dU_map x - dU_map y‖ ≤ C₄ * ‖x - y‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), ‖fderiv ℝ f x‖ ≤ C₅) ∧
    redistributedViscosity 1 A σ dU μ (2 : ZMod 6) = 29 / 9 ∧
    A * C₁ * C₂⁻¹ * C₃⁻¹ ^ 2 * C₄ * C₅ = 25 / 8 ∧
    A * C₁ * C₂⁻¹ * C₃⁻¹ ^ 2 * C₄ * C₅ < redistributedViscosity 1 A σ dU μ (2 : ZMod 6) := by
  intro uVals u f dU_map dU σ A C₁ C₂ C₃ C₄ C₅ S_rad μ
  have hnorm1 : ∀ x y : ℝ,
      ‖x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
          y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = |x - y| := by
    intro x y
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have hμ_val : ∀ m : ZMod 6,
      ‖dU (m + 1) - dU m‖ ^ 2 * μ m = ‖u (m + 1) - u m‖ * stencilTV 1 u m := by
    intro m
    by_cases h : dU m = dU (m + 1)
    · have hsub : u (m + 1) - u m = 0 := by
        dsimp [dU, dU_map] at h
        rw [h, sub_self]
      simp [h, hsub]
    · have hpos : 0 < ‖dU m - dU (m + 1)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      rw [show μ m = C₅ * S_rad m / ‖dU m - dU (m + 1)‖ by simp [μ, mlfViscosity, h]]
      rw [norm_sub_rev (dU (m + 1)) (dU m)]
      have hc : C₅ = 1 := rfl
      rw [hc, one_mul, sq, mul_assoc, mul_div_cancel₀ _ hpos.ne', norm_sub_rev]
      rfl
  have hd0 : ‖u (0 + 1 : ZMod 6) - u 0‖ = 1 := by
    dsimp [u, uVals]
    rw [hnorm1]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd1 : ‖u (1 + 1 : ZMod 6) - u 1‖ = 2 := by
    dsimp [u, uVals]
    rw [hnorm1]
    norm_num
  have hd2 : ‖u (2 + 1 : ZMod 6) - u 2‖ = 1 := by
    dsimp [u, uVals]
    rw [hnorm1]
    norm_num
  have hd3 : ‖u (3 + 1 : ZMod 6) - u 3‖ = 2 := by
    dsimp [u, uVals]
    rw [hnorm1]
    norm_num
  have hd4 : ‖u (4 + 1 : ZMod 6) - u 4‖ = 1 := by
    dsimp [u, uVals]
    rw [hnorm1]
    norm_num
  have hIcc1 : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  have h10 : (1 : ZMod 6) + ((-1 : ℤ) : ZMod 6) = 0 := by decide
  have h11 : (1 : ZMod 6) + ((0 : ℤ) : ZMod 6) = 1 := by decide
  have h12 : (1 : ZMod 6) + ((1 : ℤ) : ZMod 6) = 2 := by decide
  have h21 : (2 : ZMod 6) + ((-1 : ℤ) : ZMod 6) = 1 := by decide
  have h22 : (2 : ZMod 6) + ((0 : ℤ) : ZMod 6) = 2 := by decide
  have h23 : (2 : ZMod 6) + ((1 : ℤ) : ZMod 6) = 3 := by decide
  have h32 : (3 : ZMod 6) + ((-1 : ℤ) : ZMod 6) = 2 := by decide
  have h33 : (3 : ZMod 6) + ((0 : ℤ) : ZMod 6) = 3 := by decide
  have h34 : (3 : ZMod 6) + ((1 : ℤ) : ZMod 6) = 4 := by decide
  have htv_expand : ∀ m : ZMod 6, stencilTV 1 u m =
      ‖u (m + ((-1 : ℤ) : ZMod 6) + 1) - u (m + ((-1 : ℤ) : ZMod 6))‖ +
      (‖u (m + ((0 : ℤ) : ZMod 6) + 1) - u (m + ((0 : ℤ) : ZMod 6))‖ +
        ‖u (m + ((1 : ℤ) : ZMod 6) + 1) - u (m + ((1 : ℤ) : ZMod 6))‖) := by
    intro m
    rw [stencilTV, hIcc1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
  have htv1 : stencilTV 1 u (1 : ZMod 6) = 4 := by
    rw [htv_expand, h10, h11, h12, hd0, hd1, hd2]
    norm_num
  have htv2 : stencilTV 1 u (2 : ZMod 6) = 5 := by
    rw [htv_expand, h21, h22, h23, hd1, hd2, hd3]
    norm_num
  have htv3 : stencilTV 1 u (3 : ZMod 6) = 4 := by
    rw [htv_expand, h32, h33, h34, hd2, hd3, hd4]
    norm_num
  have hsw_expand : ∀ m : ZMod 6, sigmaWeightedJumpSum 1 σ dU m =
      (1 / 3 : ℝ) * ‖u (m + ((-1 : ℤ) : ZMod 6) + 1) - u (m + ((-1 : ℤ) : ZMod 6))‖ ^ 2 +
      ((1 / 3 : ℝ) * ‖u (m + ((0 : ℤ) : ZMod 6) + 1) - u (m + ((0 : ℤ) : ZMod 6))‖ ^ 2 +
        (1 / 3 : ℝ) * ‖u (m + ((1 : ℤ) : ZMod 6) + 1) - u (m + ((1 : ℤ) : ZMod 6))‖ ^ 2) := by
    intro m
    rw [sigmaWeightedJumpSum, hIcc1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    rfl
  have hsw1 : sigmaWeightedJumpSum 1 σ dU (1 : ZMod 6) = 2 := by
    rw [hsw_expand, h10, h11, h12, hd0, hd1, hd2]
    norm_num
  have hsw2 : sigmaWeightedJumpSum 1 σ dU (2 : ZMod 6) = 3 := by
    rw [hsw_expand, h21, h22, h23, hd1, hd2, hd3]
    norm_num
  have hsw3 : sigmaWeightedJumpSum 1 σ dU (3 : ZMod 6) = 2 := by
    rw [hsw_expand, h32, h33, h34, hd2, hd3, hd4]
    norm_num
  have hred : redistributedViscosity 1 A σ dU μ (2 : ZMod 6) = 29 / 9 := by
    rw [redistributedViscosity, show (A : ℝ) = 1 by rfl, one_mul, hIcc1,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [h21, h22, h23, hsw1, hsw2, hsw3]
    norm_num
    change (1 / 3 : ℝ) * (‖dU (1 + 1) - dU 1‖ ^ 2 * μ 1 / 2) +
      ((1 / 3 : ℝ) * (‖dU (2 + 1) - dU 2‖ ^ 2 * μ 2 / 3) +
        (1 / 3 : ℝ) * (‖dU (3 + 1) - dU 3‖ ^ 2 * μ 3 / 2)) = 29 / 9
    rw [hμ_val 1, hμ_val 2, hμ_val 3, htv1, htv2, htv3, hd1, hd2, hd3]
    norm_num
  have hclaim : A * C₁ * C₂⁻¹ * C₃⁻¹ ^ 2 * C₄ * C₅ = 25 / 8 := by
    norm_num [A, C₁, C₂, C₃, C₄, C₅]
  have hfd_id : ∀ x : EuclideanSpace ℝ (Fin 1), ‖fderiv ℝ f x‖ ≤ C₅ := by
    intro x
    have hf_id : fderiv ℝ f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      fderiv_fun_id
    rw [hf_id]
    have hnorm1_le : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    exact hnorm1_le
  have hep_id : IsEntropyPair f burgersVecEntropy burgersVecEntropy := by
    rcases burgersVec_isEntropyPair_and_strictlyHyperbolic.1 with ⟨hconv, hU, _, _⟩
    refine ⟨hconv, hU, hU, fun x ↦ ?_⟩
    have hf_id : fderiv ℝ f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      fderiv_fun_id
    rw [hf_id, ContinuousLinearMap.comp_id]
  have hhyp : ∀ x : EuclideanSpace ℝ (Fin 1), IsStrictlyHyperbolic f x := by
    intro x
    refine ⟨fun _ ↦ 1, fun i j hij ↦ absurd (Fin.ext (by omega)) hij.ne, fun i ↦ ?_⟩
    fin_cases i
    refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · intro h0
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp at h
    · have hf_id : fderiv ℝ f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
        fderiv_fun_id
      rw [hf_id]
      simp
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt burgersVecEntropy (dU_map x) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hcoord : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) proj0 x :=
      proj0.hasFDerivAt
    have hfd : HasFDerivAt burgersVecEntropy (x 0 • proj0) x := by
      refine (((hcoord.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_)
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    refine hfd.congr_fderiv ?_
    ext v
    have hfin1 : ⟪dU_map x, v⟫_ℝ = x 0 * v 0 := by
      simp [dU_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    simp [proj0, hfin1]
  refine ⟨hep_id, hhyp, hgrad, fun _ ↦ by norm_num, fun _ ↦ rfl, ?_, fun _ _ ↦ by norm_num [C₂],
    fun _ ↦ le_of_eq (by dsimp [S_rad, C₁]; ring),
    fun x y ↦ ⟨by dsimp [dU_map, C₃]; rw [one_mul], by dsimp [dU_map, C₄]; rw [one_mul]⟩,
    hfd_id, hred, hclaim, by rw [hred, hclaim]; norm_num⟩
  change ∑ l ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), σ l = 1
  rw [hIcc1]
  norm_num

private lemma sq_sum_le_card_mul_sum_sq_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have hterm : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma cauchy_schwarz_stencil_sq_ratio (p : ℕ) (a : ℤ → ℝ) :
    a 0 * (∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), a l) ≤
      ((1 + Real.sqrt (2 * (p : ℝ) + 1)) / 2) *
        (∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), a l ^ 2) := by
  let S : Finset ℤ := Finset.Icc (-(p : ℤ)) (p : ℤ)
  have h0_mem : (0 : ℤ) ∈ S := by simp only [S, Finset.mem_Icc]; omega
  let S' : Finset ℤ := S.erase 0
  have hcard_S : S.card = 2 * p + 1 := by
    change (Finset.Icc (-(p : ℤ)) (p : ℤ)).card = 2 * p + 1
    rw [Int.card_Icc]
    omega
  have hcard_S' : S'.card = 2 * p := by
    rw [Finset.card_erase_of_mem h0_mem, hcard_S]
    omega
  let s : ℝ := ∑ l ∈ S', a l
  let q : ℝ := ∑ l ∈ S', a l ^ 2
  have hsum_split : ∑ l ∈ S, a l = a 0 + s := (Finset.add_sum_erase S a h0_mem).symm
  have hsq_split : ∑ l ∈ S, a l ^ 2 = a 0 ^ 2 + q :=
    (Finset.add_sum_erase S (fun l ↦ a l ^ 2) h0_mem).symm
  rw [hsum_split, hsq_split]
  by_cases hp : p = 0
  · subst hp
    have hS'_empty : S' = ∅ := Finset.card_eq_zero.mp hcard_S'
    simp [s, q, hS'_empty, sq]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    have hcs : s ^ 2 ≤ (2 * (p : ℝ)) * q := by
      have h := sq_sum_le_card_mul_sum_sq_finset S' a
      simpa [s, q, hcard_S'] using h
    let α : ℝ := (1 + Real.sqrt (2 * (p : ℝ) + 1)) / 2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp)
    have hrad_gt1 : 1 < Real.sqrt (2 * (p : ℝ) + 1) := by
      have harg : (1 : ℝ) < 2 * (p : ℝ) + 1 := by linarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (2 * (p : ℝ) + 1) := Real.sqrt_lt_sqrt zero_le_one harg
    have hα_gt1 : 1 < α := by dsimp [α]; linarith
    have hα_quad : α * (α - 1) = (p : ℝ) / 2 := by
      have hsq : Real.sqrt (2 * (p : ℝ) + 1) ^ 2 = 2 * (p : ℝ) + 1 :=
        Real.sq_sqrt (by positivity)
      dsimp [α]
      linear_combination hsq / 4
    have hq_ge : s ^ 2 / (2 * (p : ℝ)) ≤ q := by
      rwa [div_le_iff₀ (by positivity), mul_comm]
    have hstep1 : α * (a 0 ^ 2 + s ^ 2 / (2 * (p : ℝ))) ≤ α * (a 0 ^ 2 + q) := by
      have hα_nn : 0 ≤ α := by linarith
      gcongr
    have hsq_id : (α - 1) * a 0 ^ 2 - a 0 * s + α / (2 * (p : ℝ)) * s ^ 2 =
        (2 * (α - 1) * a 0 - s) ^ 2 / (4 * (α - 1)) := by
      have h1 : α - 1 ≠ 0 := by linarith
      have h2 : (2 : ℝ) * (p : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
      linear_combination s ^ 2 * (4 * hα_quad)
    have hnn_sq : 0 ≤ (2 * (α - 1) * a 0 - s) ^ 2 / (4 * (α - 1)) :=
      div_nonneg (sq_nonneg _) (by linarith)
    have hkey : a 0 * (a 0 + s) ≤ α * (a 0 ^ 2 + s ^ 2 / (2 * (p : ℝ))) := by
      have hdiff : α * (a 0 ^ 2 + s ^ 2 / (2 * (p : ℝ))) - a 0 * (a 0 + s) =
          (α - 1) * a 0 ^ 2 - a 0 * s + α / (2 * (p : ℝ)) * s ^ 2 := by ring
      linarith [hsq_id, hnn_sq]
    exact hkey.trans hstep1

/-- **Repaired Lemma 3 (`lem:viscbound`, `3b_fluxes.tex` lines 233–271)**:
Under all hypotheses of Lemma 3 on a periodic `N`-cell mesh (`0 ≤ σ`, `0 < C₂`, `C₂ ≤ σ l` for
all `l ∈ [-p, p]`, `∑ σ l = 1`, `σ 0 > 0`, `0 ≤ C₁, C₄, C₅`, `0 < C₃`, information radius bound
`S_rad m ≤ C₁ * stencilTV p u m`, entropy-variable bi-Lipschitz equivalence
`C₃ ‖x - y‖ ≤ ‖dU x - dU y‖ ≤ C₄ ‖x - y‖`, and `μ m = mlfViscosity C₅ (S_rad m) (dU m) (dU (m+1))`),
the redistributed viscosity is bounded uniformly above by
`((1 + Real.sqrt (2 * p + 1)) / 2) * (A * C₁ * C₂⁻¹ * C₃⁻¹ ^ 2 * C₄ * C₅)`.
The extra factor `(1 + √(2p + 1)) / 2` corrects the missing norm-equivalence constant between
`TV_S(u)^2` ($\ell^1$-squared) and `∑_{l ∈ S} ‖u_{l+1} - u_l‖^2` ($\ell^2$-squared). -/
theorem lemma_viscbound_sharp_repair {N k : ℕ} (p : ℕ)
    {A C₁ C₂ C₃ C₄ C₅ : ℝ} (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    {σ : ℤ → ℝ} (hσ_nn : ∀ l, 0 ≤ σ l) (hσ_lb : ∀ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), C₂ ≤ σ l)
    (hσ_sum : ∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), σ l = 1)
    (u dU : ZMod N → EuclideanSpace ℝ (Fin k))
    (S_rad : ZMod N → ℝ)
    (hS : ∀ m : ZMod N, S_rad m ≤ C₁ * stencilTV p u m)
    (hdU_lo : ∀ m : ZMod N, C₃ * ‖u (m + 1) - u m‖ ≤ ‖dU (m + 1) - dU m‖)
    (hdU_hi : ∀ m : ZMod N, ‖dU (m + 1) - dU m‖ ≤ C₄ * ‖u (m + 1) - u m‖)
    (i : ZMod N) :
    let μ : ZMod N → ℝ := fun m ↦ mlfViscosity C₅ (S_rad m) (dU m) (dU (m + 1))
    redistributedViscosity p A σ dU μ i ≤
      ((1 + Real.sqrt (2 * (p : ℝ) + 1)) / 2) * (A * C₁ * C₂⁻¹ * C₃⁻¹ ^ 2 * C₄ * C₅) := by
  intro μ
  let α : ℝ := (1 + Real.sqrt (2 * (p : ℝ) + 1)) / 2
  have hα_pos : 0 < α := by
    have hs : 0 ≤ Real.sqrt (2 * (p : ℝ) + 1) := Real.sqrt_nonneg _
    dsimp [α]
    linarith
  let bound : ℝ := α * (C₁ * C₂⁻¹ * C₃⁻¹ ^ 2 * C₄ * C₅)
  have hbound_nn : 0 ≤ bound := by positivity
  have hterm : ∀ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
      (let m : ZMod N := i + (l : ZMod N)
       let den := sigmaWeightedJumpSum p σ dU m
       if den = 0 then (0 : ℝ)
       else σ l * (‖dU (m + 1) - dU m‖ ^ 2 * μ m / den)) ≤ σ l * bound := by
    intro l hl
    dsimp only
    split_ifs with hden
    · exact mul_nonneg (hσ_nn l) hbound_nn
    · refine mul_le_mul_of_nonneg_left ?_ (hσ_nn l)
      set m : ZMod N := i + (l : ZMod N)
      have hden_pos : 0 < sigmaWeightedJumpSum p σ dU m :=
        lt_of_le_of_ne (sigmaWeightedJumpSum_nonneg p hσ_nn dU m) (Ne.symm hden)
      have hnum_le : ‖dU (m + 1) - dU m‖ ^ 2 * μ m ≤
          C₁ * C₄ * C₅ * (‖u (m + 1) - u m‖ * stencilTV p u m) := by
        by_cases hm : dU m = dU (m + 1)
        · have h0 : ‖dU (m + 1) - dU m‖ ^ 2 * μ m = 0 := by simp [μ, mlfViscosity, hm]
          rw [h0]
          exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (stencilTV_nonneg p u m))
        · have hpos : 0 < ‖dU m - dU (m + 1)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hm)
          rw [show μ m = C₅ * S_rad m / ‖dU m - dU (m + 1)‖ by simp [μ, mlfViscosity, hm]]
          rw [norm_sub_rev (dU (m + 1)) (dU m), sq, mul_assoc, mul_div_cancel₀ _ hpos.ne',
            norm_sub_rev]
          have h5S : C₅ * S_rad m ≤ C₅ * (C₁ * stencilTV p u m) :=
            mul_le_mul_of_nonneg_left (hS m) hC₅
          have hS_nn : 0 ≤ C₅ * (C₁ * stencilTV p u m) :=
            mul_nonneg hC₅ (mul_nonneg hC₁ (stencilTV_nonneg p u m))
          have hmul : ‖dU (m + 1) - dU m‖ * (C₅ * S_rad m) ≤
              (C₄ * ‖u (m + 1) - u m‖) * (C₅ * (C₁ * stencilTV p u m)) := by
            have h1 : ‖dU (m + 1) - dU m‖ * (C₅ * S_rad m) ≤
                ‖dU (m + 1) - dU m‖ * (C₅ * (C₁ * stencilTV p u m)) :=
              mul_le_mul_of_nonneg_left h5S (norm_nonneg _)
            have h2 : ‖dU (m + 1) - dU m‖ * (C₅ * (C₁ * stencilTV p u m)) ≤
                (C₄ * ‖u (m + 1) - u m‖) * (C₅ * (C₁ * stencilTV p u m)) :=
              mul_le_mul_of_nonneg_right (hdU_hi m) hS_nn
            exact h1.trans h2
          calc ‖dU (m + 1) - dU m‖ * (C₅ * S_rad m)
              ≤ (C₄ * ‖u (m + 1) - u m‖) * (C₅ * (C₁ * stencilTV p u m)) := hmul
            _ = C₁ * C₄ * C₅ * (‖u (m + 1) - u m‖ * stencilTV p u m) := by ring
      let a : ℤ → ℝ := fun j ↦ ‖u (m + (j : ZMod N) + 1) - u (m + (j : ZMod N))‖
      have ha0 : a 0 = ‖u (m + 1) - u m‖ := by simp [a]
      have htv_eq : stencilTV p u m = ∑ j ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), a j := rfl
      have hcs := cauchy_schwarz_stencil_sq_ratio p a
      rw [ha0, ← htv_eq] at hcs
      have hden_lb : C₃ ^ 2 * C₂ * (∑ j ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), a j ^ 2) ≤
          sigmaWeightedJumpSum p σ dU m := by
        rw [sigmaWeightedJumpSum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hstep1 :
            C₃ ^ 2 * a j ^ 2 ≤ ‖dU (m + (j : ZMod N) + 1) - dU (m + (j : ZMod N))‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (hdU_lo (m + (j : ZMod N))) 2
        calc C₃ ^ 2 * C₂ * a j ^ 2
            = C₂ * (C₃ ^ 2 * a j ^ 2) := by ring
          _ ≤ σ j * ‖dU (m + (j : ZMod N) + 1) - dU (m + (j : ZMod N))‖ ^ 2 :=
              mul_le_mul (hσ_lb j hj) hstep1 (by positivity) (hσ_nn j)
      have hnum_bound : ‖dU (m + 1) - dU m‖ ^ 2 * μ m ≤
          bound * sigmaWeightedJumpSum p σ dU m := by
        calc ‖dU (m + 1) - dU m‖ ^ 2 * μ m
            ≤ C₁ * C₄ * C₅ * (‖u (m + 1) - u m‖ * stencilTV p u m) := hnum_le
          _ ≤ C₁ * C₄ * C₅ * (α * ∑ j ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), a j ^ 2) := by
              gcongr
          _ = bound * (C₃ ^ 2 * C₂ * ∑ j ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), a j ^ 2) := by
              dsimp [bound]
              field_simp [hC₂.ne', hC₃.ne']
          _ ≤ bound * sigmaWeightedJumpSum p σ dU m := by
              gcongr
      exact (div_le_iff₀ hden_pos).mpr hnum_bound
  rw [redistributedViscosity]
  calc A * ∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
        (let m : ZMod N := i + (l : ZMod N)
         let den := sigmaWeightedJumpSum p σ dU m
         if den = 0 then 0 else σ l * (‖dU (m + 1) - dU m‖ ^ 2 * μ m / den))
      ≤ A * ∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (σ l * bound) := by
        gcongr with l hl
        exact hterm l hl
    _ = A * ((∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), σ l) * bound) := by
        rw [Finset.sum_mul]
    _ = α * (A * C₁ * C₂⁻¹ * C₃⁻¹ ^ 2 * C₄ * C₅) := by
        rw [hσ_sum, one_mul]
        dsimp [bound]
        ring

/-- **Sharpness of the repaired stencil Cauchy–Schwarz constant (`lem:viscbound`)**:
for every stencil half-width `p : ℕ`, the strictly positive jump profile
`a l = 1 + √(2p + 1)` at `l = 0` and `a l = 1` for `l ≠ 0` attains exact equality in
`cauchy_schwarz_stencil_sq_ratio`, proving that `(1 + √(2p + 1)) / 2` in
`lemma_viscbound_sharp_repair` is optimal for all `p`. -/
theorem cauchy_schwarz_stencil_sq_ratio_sharp (p : ℕ) :
    let a : ℤ → ℝ := fun l ↦ if l = 0 then 1 + Real.sqrt (2 * (p : ℝ) + 1) else 1
    (∀ l, 0 < a l) ∧
      a 0 * (∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), a l) =
        ((1 + Real.sqrt (2 * (p : ℝ) + 1)) / 2) *
          (∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), a l ^ 2) := by
  intro a
  let r : ℝ := Real.sqrt (2 * (p : ℝ) + 1)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hpos : ∀ l, 0 < a l := by
    intro l
    dsimp [a]
    split_ifs
    · change 0 < 1 + r
      linarith
    · exact zero_lt_one
  refine ⟨hpos, ?_⟩
  let S : Finset ℤ := Finset.Icc (-(p : ℤ)) (p : ℤ)
  have h0_mem : (0 : ℤ) ∈ S := by simp only [S, Finset.mem_Icc]; omega
  let S' : Finset ℤ := S.erase 0
  have hcard_S : S.card = 2 * p + 1 := by
    change (Finset.Icc (-(p : ℤ)) (p : ℤ)).card = 2 * p + 1
    rw [Int.card_Icc]
    omega
  have hcard_S' : S'.card = 2 * p := by
    rw [Finset.card_erase_of_mem h0_mem, hcard_S]
    omega
  have ha0 : a 0 = 1 + r := by simp [a, r]
  have ha_ne : ∀ l ∈ S', a l = 1 := by
    intro l hl
    have hl0 : l ≠ 0 := (Finset.mem_erase.mp hl).1
    simp [a, hl0]
  have ha_sq_ne : ∀ l ∈ S', a l ^ 2 = 1 := by
    intro l hl
    rw [ha_ne l hl, one_pow]
  have hsum_a : ∑ l ∈ S, a l = (1 + r) + 2 * (p : ℝ) := by
    rw [← Finset.add_sum_erase S a h0_mem, ha0, Finset.sum_congr rfl ha_ne,
      Finset.sum_const, nsmul_eq_mul, mul_one, hcard_S']
    push_cast
    ring
  have hsum_sq : ∑ l ∈ S, a l ^ 2 = (1 + r) ^ 2 + 2 * (p : ℝ) := by
    rw [← Finset.add_sum_erase S (fun l ↦ a l ^ 2) h0_mem, ha0,
      Finset.sum_congr rfl ha_sq_ne, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_S']
    push_cast
    ring
  change a 0 * (∑ l ∈ S, a l) = ((1 + r) / 2) * (∑ l ∈ S, a l ^ 2)
  rw [ha0, hsum_a, hsum_sq]
  have hr2 : r ^ 2 = 2 * (p : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [show (2 : ℝ) * (p : ℝ) = r ^ 2 - 1 by linarith]
  ring

/-- **Constant-exact linear base reconstruction TV bound (`3b_fluxes.tex` lines 273–284)**:
Given `K` linear reconstruction functionals `R_k : EuclideanSpace ℝ (Fin M) → ℝ` on a contiguous
stencil of `M` cells (`1 ≤ M`) that are exact for constants (`R_k (constVec c) = c`), the
bounding-sphere information radius `boundingSphereRadius (fun j ↦ embed1D (R_k j u))` is bounded
by `(max_j ‖R_k j‖) * √M * ∑_{m : Fin (M - 1)} |u ⟨m+1, _⟩ - u ⟨m, _⟩|`, showing the first
hypothesis `S_rad ≤ C₁ * TV_S(u)` of `lem:viscbound` holds for every constant-exact linear
reconstruction scheme. -/
theorem linear_const_exact_tv_bound {K M : ℕ} (hM : 1 ≤ M)
    (R_k : Fin K → (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ))
    (hconst : ∀ j (c : ℝ), R_k j (WithLp.toLp 2 (fun _ : Fin M ↦ c)) = c)
    {C_R : ℝ} (hCR : ∀ j : Fin K, ‖R_k j‖ ≤ C_R) (hCR_nn : 0 ≤ C_R)
    (u : EuclideanSpace ℝ (Fin M)) :
    boundingSphereRadius (fun j ↦ embed1D (R_k j u)) ≤
      C_R * Real.sqrt M *
        ∑ m : Fin (M - 1), |u ⟨(m : ℕ) + 1, by omega⟩ - u ⟨(m : ℕ), by omega⟩| := by
  let ubar : ℝ := (∑ i : Fin M, u i) / (M : ℝ)
  let c_vec : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun _ : Fin M ↦ ubar)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let tv : ℝ := ∑ m : Fin (M - 1), |u ⟨(m : ℕ) + 1, by omega⟩ - u ⟨(m : ℕ), by omega⟩|
  have htv_nn : 0 ≤ tv := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let uNat : ℕ → ℝ := fun n ↦ if hn : n < M then u ⟨n, hn⟩ else 0
  let stepDiff : ℕ → ℝ := fun r ↦
    if _ : r < M - 1 then |uNat (r + 1) - uNat r| else 0
  have htv_nat : tv = ∑ r ∈ Finset.range (M - 1), stepDiff r := by
    dsimp [tv]
    symm
    refine Finset.sum_bij (fun r hr ↦ ⟨r, Finset.mem_range.mp hr⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ congrArg Fin.val heq)
      (fun m _ ↦ ⟨m.val, Finset.mem_range.mpr m.isLt, Fin.ext rfl⟩)
      fun r hr ↦ ?_
    have hlt := Finset.mem_range.mp hr
    simp [stepDiff, hlt, uNat, show r + 1 < M by omega, show r < M by omega]
  have hdev_pt : ∀ i : Fin M, |u i - ubar| ≤ tv := by
    intro i
    have hstep_le : ∀ d a : ℕ, a + d < M →
        |uNat (a + d) - uNat a| ≤ ∑ r ∈ Finset.Ico a (a + d), stepDiff r := by
      intro d
      induction d with
      | zero => intro a _; simp
      | succ d ih =>
        intro a had
        have h1 : a + d < M := by omega
        have htri : |uNat (a + (d + 1)) - uNat a| ≤
            |uNat (a + (d + 1)) - uNat (a + d)| + |uNat (a + d) - uNat a| := by
          have heq : uNat (a + (d + 1)) - uNat a =
              (uNat (a + (d + 1)) - uNat (a + d)) + (uNat (a + d) - uNat a) := by ring
          rw [heq]
          exact abs_add_le _ _
        have hstep_r : |uNat (a + (d + 1)) - uNat (a + d)| = stepDiff (a + d) := by
          have hlt : a + d < M - 1 := by omega
          simp [stepDiff, hlt, Nat.add_assoc]
        calc |uNat (a + (d + 1)) - uNat a|
            ≤ |uNat (a + (d + 1)) - uNat (a + d)| + |uNat (a + d) - uNat a| := htri
          _ = stepDiff (a + d) + |uNat (a + d) - uNat a| := by rw [hstep_r]
          _ ≤ stepDiff (a + d) + ∑ r ∈ Finset.Ico a (a + d), stepDiff r := by
              gcongr
              exact ih a h1
          _ = ∑ r ∈ Finset.Ico a (a + (d + 1)), stepDiff r := by
              rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
              ring
    have hIco_le : ∀ p q : ℕ, q < M → ∑ r ∈ Finset.Ico p q, stepDiff r ≤ tv := by
      intro p q hq
      have hsub : Finset.Ico p q ⊆ Finset.range (M - 1) := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        rw [Finset.mem_range]
        omega
      rw [htv_nat]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ by
        dsimp [stepDiff]; split_ifs <;> positivity
    have hu_eq : ∀ a : Fin M, u a = uNat a.val := by
      intro a
      dsimp [uNat]
      split_ifs with h'
      · rfl
      · exact absurd a.isLt h'
    have hdiff_bound : ∀ a b : Fin M, |u a - u b| ≤ tv := by
      intro a b
      rw [hu_eq a, hu_eq b]
      rcases le_total (a : ℕ) (b : ℕ) with hab | hba
      · rw [abs_sub_comm]
        have hsum := hstep_le ((b : ℕ) - (a : ℕ)) (a : ℕ) (by omega)
        have hba_eq : (a : ℕ) + ((b : ℕ) - (a : ℕ)) = (b : ℕ) := by omega
        rw [hba_eq] at hsum
        exact hsum.trans (hIco_le (a : ℕ) (b : ℕ) b.isLt)
      · have hsum := hstep_le ((a : ℕ) - (b : ℕ)) (b : ℕ) (by omega)
        have hab_eq : (b : ℕ) + ((a : ℕ) - (b : ℕ)) = (a : ℕ) := by omega
        rw [hab_eq] at hsum
        exact hsum.trans (hIco_le (b : ℕ) (a : ℕ) a.isLt)
    calc |u i - ubar|
        = |((∑ _j : Fin M, u i) - (∑ j : Fin M, u j)) / (M : ℝ)| := by
            congr 1
            simp only [ubar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hMpos.ne']
      _ = |∑ j : Fin M, (u i - u j)| / (M : ℝ) := by
            rw [← Finset.sum_sub_distrib, abs_div, abs_of_pos hMpos]
      _ ≤ (∑ j : Fin M, |u i - u j|) / (M : ℝ) := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ _j : Fin M, tv) / (M : ℝ) := by
            gcongr with j _
            exact hdiff_bound i j
      _ = tv := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hMpos.ne']
  have hnorm_diff : ‖u - c_vec‖ ≤ Real.sqrt M * tv := by
    have hsq : ‖u - c_vec‖ ^ 2 ≤ (Real.sqrt M * tv) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin M, ‖(u - c_vec) i‖ ^ 2
          = ∑ i : Fin M, |u i - ubar| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [c_vec, Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin M, tv ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact pow_le_pow_left₀ (abs_nonneg _) (hdev_pt i) 2
        _ = (M : ℝ) * tv ^ 2 := by simp
        _ = (Real.sqrt M * tv) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hMpos.le]
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) htv_nn)] at hle
  rw [boundingSphereRadius_def]
  refine NumericalAnalysis.OptimalRecovery.chebyshevRadius_le_of_forall_dist_le
    (y := embed1D ubar) (by positivity) ?_
  rintro _ ⟨j, rfl⟩
  rw [dist_embed1D, abs_sub_comm]
  have heq : R_k j u - ubar = R_k j (u - c_vec) := by
    rw [map_sub, hconst j ubar]
  rw [heq, ← Real.norm_eq_abs]
  calc ‖R_k j (u - c_vec)‖
      ≤ ‖R_k j‖ * ‖u - c_vec‖ := (R_k j).le_opNorm (u - c_vec)
    _ ≤ C_R * (Real.sqrt M * tv) := by
        exact mul_le_mul (hCR j) hnorm_diff (norm_nonneg _) hCR_nn
    _ = C_R * Real.sqrt M * tv := by ring

open scoped Polynomial

private noncomputable def polyEvalCLM {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (t : ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (polyReconstruction x (fun i ↦ u i)).eval t
      map_add' := fun u v ↦ by
        have huv : (fun i : Fin m ↦ (u + v) i) = (fun i ↦ u i) + (fun i ↦ v i) := rfl
        rw [huv, polyReconstruction_add hx, Polynomial.eval_add]
      map_smul' := fun c u ↦ by
        have hcu : (fun i : Fin m ↦ (c • u) i) = c • (fun i ↦ u i) := rfl
        rw [hcu, polyReconstruction_smul hx, Polynomial.eval_mul, Polynomial.eval_C,
          RingHom.id_apply, smul_eq_mul] }

/-- Concrete non-degenerate joint-hypothesis witness for `linear_const_exact_tv_bound` with
`M = 3` cells and `K = 2` conservative polynomial reconstruction evaluation functionals at
`t₀ = 1` and `t₁ = 2` on the uniform grid `x j = j`, evaluated on the nonconstant state
`u = (0, 1, 4)`. -/
theorem linear_const_exact_tv_bound_poly_witness :
    let x : Fin 4 → ℝ := fun j ↦ (j : ℝ)
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 4]
    let C_R : ℝ := 4 / 3
    ∃ R_k : Fin 2 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      (∀ v : EuclideanSpace ℝ (Fin 3),
        R_k 0 v = (polyReconstruction x (fun i ↦ v i)).eval 1 ∧
        R_k 1 v = (polyReconstruction x (fun i ↦ v i)).eval 2) ∧
      (1 ≤ 3) ∧
      (∀ j (c : ℝ), R_k j (WithLp.toLp 2 (fun _ : Fin 3 ↦ c)) = c) ∧
      (∀ j : Fin 2, ‖R_k j‖ ≤ C_R) ∧
      (0 ≤ C_R) ∧
      u 0 ≠ u 1 ∧
      boundingSphereRadius (fun j ↦ embed1D (R_k j u)) ≤
        C_R * Real.sqrt 3 *
          ∑ m : Fin 2, |u ⟨(m : ℕ) + 1, by omega⟩ - u ⟨(m : ℕ), by omega⟩| := by
  intro x u C_R
  have hx : StrictMono x := fun a b hab ↦ Nat.cast_lt.mpr hab
  let R₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := polyEvalCLM hx 1
  let R₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := polyEvalCLM hx 2
  let R_k : Fin 2 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := ![R₀, R₁]
  have hconst : ∀ j (c : ℝ), R_k j (WithLp.toLp 2 (fun _ : Fin 3 ↦ c)) = c := by
    intro j c
    fin_cases j
    · change (polyReconstruction x (fun _ : Fin 3 ↦ c)).eval 1 = c
      rw [polyReconstruction_const (by omega) hx c, Polynomial.eval_C]
    · change (polyReconstruction x (fun _ : Fin 3 ↦ c)).eval 2 = c
      rw [polyReconstruction_const (by omega) hx c, Polynomial.eval_C]
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let P₀ : ℝ[X] :=
    Polynomial.C (11 / 6 : ℝ) - Polynomial.C 2 * Polynomial.X +
      Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2
  let Q₀ : ℝ[X] :=
    Polynomial.C (11 / 6 : ℝ) * Polynomial.X - Polynomial.X ^ 2 +
      Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3
  have hderiv0 : ∀ t : ℝ, HasDerivAt (fun s ↦ Q₀.eval s) (P₀.eval t) t := by
    intro t
    refine (Q₀.hasDerivAt t).congr_deriv ?_
    simp only [Q₀, P₀, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_X_pow]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hcont0 : Continuous (fun t ↦ P₀.eval t) :=
    continuous_iff_continuousAt.mpr fun t ↦ (P₀.hasDerivAt t).continuousAt
  have havg0 : ∀ i : Fin 3,
      fvCellAverage (fun t ↦ P₀.eval t) (x i.castSucc) (x i.succ) = (e 0) i := by
    intro i
    have hint := hcont0.intervalIntegrable (μ := MeasureTheory.volume) (x i.castSucc) (x i.succ)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv0 t) hint
    rw [fvCellAverage_def, smul_eq_mul, hi]
    fin_cases i <;>
      · simp [x, Q₀, e]
        norm_num
  have hdeg0 : P₀.degree < (3 : ℕ) := by
    have hd1 : (Polynomial.C (11 / 6 : ℝ) - Polynomial.C 2 * Polynomial.X).degree ≤ 1 := by
      refine (Polynomial.degree_sub_le _ _).trans
        (max_le (Polynomial.degree_C_le.trans (by decide)) ?_)
      exact (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
    have hd2 : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2).degree ≤ 2 :=
      (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le 2))
    have hd : P₀.degree ≤ (2 : ℕ) :=
      (Polynomial.degree_add_le _ _).trans (max_le (hd1.trans (by decide)) hd2)
    exact hd.trans_lt (by decide)
  have hpoly0 : polyReconstruction x (fun i ↦ (e 0) i) = P₀ :=
    polyReconstruction_unique hx (degree_polyReconstruction_lt hx _) hdeg0
      fun i ↦ (fvCellAverage_polyReconstruction hx _ i).trans (havg0 i).symm
  let P₁ : ℝ[X] :=
    -Polynomial.C (7 / 6 : ℝ) + Polynomial.C 3 * Polynomial.X - Polynomial.X ^ 2
  let Q₁ : ℝ[X] :=
    -Polynomial.C (7 / 6 : ℝ) * Polynomial.X + Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 -
      Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3
  have hderiv1 : ∀ t : ℝ, HasDerivAt (fun s ↦ Q₁.eval s) (P₁.eval t) t := by
    intro t
    refine (Q₁.hasDerivAt t).congr_deriv ?_
    simp only [Q₁, P₁, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_neg, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, neg_zero, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_X_pow]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hcont1 : Continuous (fun t ↦ P₁.eval t) :=
    continuous_iff_continuousAt.mpr fun t ↦ (P₁.hasDerivAt t).continuousAt
  have havg1 : ∀ i : Fin 3,
      fvCellAverage (fun t ↦ P₁.eval t) (x i.castSucc) (x i.succ) = (e 1) i := by
    intro i
    have hint := hcont1.intervalIntegrable (μ := MeasureTheory.volume) (x i.castSucc) (x i.succ)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv1 t) hint
    rw [fvCellAverage_def, smul_eq_mul, hi]
    fin_cases i <;>
      · simp [x, Q₁, e]
        norm_num
  have hdeg1 : P₁.degree < (3 : ℕ) := by
    have hd1 : (-Polynomial.C (7 / 6 : ℝ) + Polynomial.C 3 * Polynomial.X).degree ≤ 1 := by
      refine (Polynomial.degree_add_le _ _).trans
        (max_le (by rw [Polynomial.degree_neg]; exact Polynomial.degree_C_le.trans (by decide)) ?_)
      exact (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
    have hd : P₁.degree ≤ (2 : ℕ) :=
      (Polynomial.degree_sub_le _ _).trans
        (max_le (hd1.trans (by decide)) (Polynomial.degree_X_pow_le 2))
    exact hd.trans_lt (by decide)
  have hpoly1 : polyReconstruction x (fun i ↦ (e 1) i) = P₁ :=
    polyReconstruction_unique hx (degree_polyReconstruction_lt hx _) hdeg1
      fun i ↦ (fvCellAverage_polyReconstruction hx _ i).trans (havg1 i).symm
  have he_sum : e 0 + e 1 + e 2 = WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp [e]
  have hR0_e0 : R₀ (e 0) = 1 / 3 := by
    change (polyReconstruction x (fun i ↦ (e 0) i)).eval 1 = 1 / 3
    rw [hpoly0]
    simp [P₀]
    norm_num
  have hR0_e1 : R₀ (e 1) = 5 / 6 := by
    change (polyReconstruction x (fun i ↦ (e 1) i)).eval 1 = 5 / 6
    rw [hpoly1]
    simp [P₁]
    norm_num
  have hR0_e2 : R₀ (e 2) = -(1 / 6 : ℝ) := by
    have hsum1 : R₀ (e 0 + e 1 + e 2) = 1 := by
      rw [he_sum]
      exact hconst 0 1
    rw [map_add, map_add, hR0_e0, hR0_e1] at hsum1
    linarith
  have hR1_e0 : R₁ (e 0) = -(1 / 6 : ℝ) := by
    change (polyReconstruction x (fun i ↦ (e 0) i)).eval 2 = -(1 / 6 : ℝ)
    rw [hpoly0]
    simp [P₀]
    norm_num
  have hR1_e1 : R₁ (e 1) = 5 / 6 := by
    change (polyReconstruction x (fun i ↦ (e 1) i)).eval 2 = 5 / 6
    rw [hpoly1]
    simp [P₁]
    norm_num
  have hR1_e2 : R₁ (e 2) = 1 / 3 := by
    have hsum1 : R₁ (e 0 + e 1 + e 2) = 1 := by
      rw [he_sum]
      exact hconst 1 1
    rw [map_add, map_add, hR1_e0, hR1_e1] at hsum1
    linarith
  have hnorm_bound : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      |L (e 0)| + |L (e 1)| + |L (e 2)| = C_R → ‖L‖ ≤ C_R := by
    intro L hL
    refine ContinuousLinearMap.opNorm_le_bound L (by norm_num [C_R]) fun v ↦ ?_
    have hv : v = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 := by
      ext i
      fin_cases i <;> simp [e]
    have hLv : L v = v 0 * L (e 0) + v 1 * L (e 1) + v 2 * L (e 2) := by
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, smul_eq_mul]
    have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    have hv2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 2
    calc ‖L v‖
        = |v 0 * L (e 0) + v 1 * L (e 1) + v 2 * L (e 2)| := by rw [Real.norm_eq_abs, hLv]
      _ ≤ |v 0 * L (e 0) + v 1 * L (e 1)| + |v 2 * L (e 2)| := abs_add_le _ _
      _ ≤ (|v 0 * L (e 0)| + |v 1 * L (e 1)|) + |v 2 * L (e 2)| :=
            add_le_add_left (abs_add_le _ _) _
      _ = |v 0| * |L (e 0)| + |v 1| * |L (e 1)| + |v 2| * |L (e 2)| := by
            simp only [abs_mul]
      _ ≤ ‖v‖ * |L (e 0)| + ‖v‖ * |L (e 1)| + ‖v‖ * |L (e 2)| := by gcongr
      _ = (|L (e 0)| + |L (e 1)| + |L (e 2)|) * ‖v‖ := by ring
      _ = C_R * ‖v‖ := by rw [hL]
  have hCR : ∀ j : Fin 2, ‖R_k j‖ ≤ C_R := by
    intro j
    fin_cases j
    · refine hnorm_bound R₀ ?_
      rw [hR0_e0, hR0_e1, hR0_e2]
      norm_num [C_R]
    · refine hnorm_bound R₁ ?_
      rw [hR1_e0, hR1_e1, hR1_e2]
      norm_num [C_R]
  have hCR_nn : 0 ≤ C_R := by norm_num [C_R]
  have hne : u 0 ≠ u 1 := by
    dsimp [u]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨R_k, ?_, by decide, hconst, hCR, hCR_nn, hne, ?_⟩
  · intro v
    exact ⟨rfl, rfl⟩
  · exact linear_const_exact_tv_bound (by decide) R_k hconst hCR hCR_nn u

/-- **Single-spike redistribution calculation (`fig:Alowb`, `3b_fluxes.tex` lines 285–289)**:
Suppose the unregularized viscosity `μ` is supported solely at interface `0 : ZMod N` (`μ i = 0` for
`i ≠ 0`) and the entropy-variable jumps have constant norm `c > 0` across all interfaces. Then
choosing `A = (σ 0)⁻¹` yields exact recovery `(σ * μ)_0 = μ_0` at the shock interface `0`. -/
theorem single_spike_redistributed_viscosity_eq {N k : ℕ} (p : ℕ)
    (hp : 2 * p + 1 ≤ N)
    {σ : ℤ → ℝ}
    (hσ_sum : ∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), σ l = 1) (hσ0 : 0 < σ 0)
    (dU : ZMod N → EuclideanSpace ℝ (Fin k)) {c : ℝ} (hc : 0 < c)
    (hjump : ∀ i : ZMod N, ‖dU (i + 1) - dU i‖ = c)
    (μ₀ : ℝ) :
    let μ : ZMod N → ℝ := fun i ↦ if i = 0 then μ₀ else 0
    redistributedViscosity p (σ 0)⁻¹ σ dU μ 0 = μ₀ := by
  intro μ
  have hden : ∀ m : ZMod N, sigmaWeightedJumpSum p σ dU m = c ^ 2 := by
    intro m
    rw [sigmaWeightedJumpSum]
    simp_rw [hjump, ← Finset.sum_mul, hσ_sum, one_mul]
  have hden_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) := by simp
  have hinj : ∀ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (l : ZMod N) = 0 ↔ l = 0 := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    constructor
    · intro h
      have hdvd : (N : ℤ) ∣ l := (ZMod.intCast_zmod_eq_zero_iff_dvd l N).mp h
      obtain ⟨q, rfl⟩ := hdvd
      by_contra hq0
      have hbd1 : -(p : ℤ) ≤ (N : ℤ) * q := hl.1
      have hbd2 : (N : ℤ) * q ≤ (p : ℤ) := hl.2
      have hN1 : (2 : ℤ) * (p : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hp
      rcases lt_trichotomy q 0 with hqn | rfl | hqp
      · have hqle : q ≤ -1 := by omega
        nlinarith
      · exact hq0 rfl
      · have hqge : 1 ≤ q := by omega
        nlinarith
    · rintro rfl; simp
  have hsum :
      ∑ l ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
        (let m : ZMod N := 0 + (l : ZMod N)
         let den := sigmaWeightedJumpSum p σ dU m
         if den = 0 then 0 else σ l * (‖dU (m + 1) - dU m‖ ^ 2 * μ m / den)) =
      σ 0 * μ₀ := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · dsimp only
      rw [hden]
      split_ifs with h0
      · exact absurd h0 hden_ne
      · simp only [Int.cast_zero, add_zero, μ, ↓reduceIte, hjump]
        field_simp [hden_ne]
    · intro l hl hl0
      dsimp only
      rw [hden]
      split_ifs with h0
      · exact absurd h0 hden_ne
      · have hne0 : (0 : ZMod N) + (l : ZMod N) ≠ 0 := by
          rw [zero_add]
          exact (hinj l hl).not.mpr hl0
        have hmu0 : μ (0 + (l : ZMod N)) = 0 := by
          dsimp [μ]
          split_ifs with hz
          · exact absurd hz hne0
          · rfl
        rw [hmu0, mul_zero, zero_div, mul_zero]
    · intro hnot; exact absurd h0_mem hnot
  rw [redistributedViscosity, hsum, inv_mul_cancel_left₀ hσ0.ne']

/-- Concrete non-degenerate joint-hypothesis witness for `single_spike_redistributed_viscosity_eq`
on `ZMod 4` with `p = 1`, `k = 1`, uniform normalized mollifier `σ ≡ 1 / 3`, alternating
unit-jump entropy variable `dU`, and single-spike viscosity `μ₀ = 7` at interface `0`. -/
theorem single_spike_redistributed_viscosity_witness :
    let σ : ℤ → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let dU : ZMod 4 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ (if i.val % 2 = 0 then (0 : ℝ) else 1) • EuclideanSpace.single 0 (1 : ℝ)
    let μ₀ : ℝ := 7
    let μ : ZMod 4 → ℝ := fun i ↦ if i = 0 then μ₀ else 0
    (2 * 1 + 1 ≤ 4) ∧
      (∑ l ∈ Finset.Icc (-1 : ℤ) 1, σ l = 1) ∧
      (0 < σ 0) ∧
      ((0 : ℝ) < 1) ∧
      (∀ i : ZMod 4, ‖dU (i + 1) - dU i‖ = 1) ∧
      redistributedViscosity 1 (σ 0)⁻¹ σ dU μ 0 = 7 := by
  intro σ dU μ₀ μ
  have hp : 2 * 1 + 1 ≤ 4 := by decide
  have hIcc1 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hσ_sum : ∑ l ∈ Finset.Icc (-1 : ℤ) 1, σ l = 1 := by
    rw [hIcc1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [σ]
  have hσ0 : 0 < σ 0 := by norm_num [σ]
  have hc : (0 : ℝ) < 1 := zero_lt_one
  have hnorm1 : ∀ x y : ℝ,
      ‖x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
          y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = |x - y| := by
    intro x y
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have hjump : ∀ i : ZMod 4, ‖dU (i + 1) - dU i‖ = 1 := by
    intro i
    have hparity : (i.val % 2 = 0 ∧ (i + 1).val % 2 = 1) ∨
        (i.val % 2 = 1 ∧ (i + 1).val % 2 = 0) := by
      fin_cases i <;> decide
    rcases hparity with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · simp only [dU, h1, h2, ↓reduceIte]
        rw [hnorm1]
        norm_num
  refine ⟨hp, hσ_sum, hσ0, hc, hjump, ?_⟩
  exact single_spike_redistributed_viscosity_eq 1 hp hσ_sum hσ0 dU hc hjump μ₀

end ViscosityBound

end Papers.arxiv_2302_08971
