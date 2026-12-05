module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Yannick
   Sire, "Nonlocal degenerate Isaacs operators: H&ouml;lder regularity", arXiv:2310.11111,
   https://arxiv.org/abs/2310.11111, DOI: https://doi.org/10.4310/mrl.260112002107. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundaryGreen.DistanceCollar
public import PaperLib.Analysis.EllipticPDE.DistanceRegularity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2310_11111.BarrierIntegrals
public import Papers.arxiv_2310_11111.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Boundary Distance Blow-Up and Power-Distance Barrier Estimates

This module establishes the boundary blow-up limit for the exterior distance function on bounded
$C^1$ domains, the strict negative barrier estimate for $\mathcal{I} d^\alpha$ ($0 < \alpha < s$)
in an interior collar of a bounded $C^2$ domain, and the resulting global boundary power-distance
bound $|u(x)| \leq C d(x)^\alpha$ for viscosity solutions of the homogeneous exterior Dirichlet
problem.

## Main declarations

* `tendsto_domainDist_rescaled_of_isC1Domain`: rescaled boundary blow-up limit of `domainDist Ω`
  along sequences approaching a boundary point of a bounded $C^1$ domain.
* `exists_collar_isaacsOp_domainDist_rpow_le`: strict barrier inequality
  `isaacsOp s (fun z ↦ domainDist Ω z ^ α) x ≤ -m * domainDist Ω x ^ (α - 2 * s)` in a boundary
  collar of a bounded $C^2$ domain when `0 < s < 1` and `0 < α < s`.
* `exists_abs_le_mul_domainDist_rpow`, `exists_global_abs_le_mul_domainDist_rpow`: power-distance
  boundary decay bound `|u x| ≤ C * domainDist Ω x ^ α` for Dirichlet viscosity solutions with
  `f ∈ C(Ω) ∩ L^∞(Ω)`.

## Source correspondence

Read against `main.tex`:

* `\label{lembar}`, `\label{eq1lemma}`: `tendsto_domainDist_rescaled_of_isC1Domain`.
* `\label{propdist}`, `\label{eq1gr}`: `exists_collar_isaacsOp_domainDist_rpow_le`.
* `\label{probarr}`, `\label{globalestimate}`: `exists_abs_le_mul_domainDist_rpow`,
  `exists_global_abs_le_mul_domainDist_rpow`.

## Formalization Notes

* Proof of Lemma 2.2 (`main.tex:297`): the assertion that the signed distance of an arbitrary
  bounded $C^1$ domain is $C^1$ on an open tubular neighborhood of $\partial \Omega$ fails in
  general (witnessed by `PDE.exists_isC1Domain_not_tubular_c1_inwardSignedDist` in
  `PaperLib/Analysis/EllipticPDE/PinchedDiskCounterexample.lean`).
  `tendsto_domainDist_rescaled_of_isC1Domain` instead proves `\label{eq1lemma}` directly from $C^1$
  boundary-flattening charts via `PDE.tendsto_infDist_compl_rescaled_of_isC1Domain`.
-/

public section

namespace Papers.arxiv_2310_11111

open Filter InnerProductSpace MeasureTheory PaperLib PaperLib.PDE Set TauCeti.PDE Topology
open PaperLib.Metric (domainDist domainDist_apply domainDist_nonneg domainDist_eq_zero_of_notMem
  lipschitzWith_domainDist)
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Boundary blow-up limit of the exterior distance function -/

/-- Rescaled boundary blow-up limit of `Metric.domainDist Ω` along a sequence `x n ∈ Ω` converging
to a boundary point `x_bar ∈ frontier Ω` of a bounded $C^1$ domain `Ω` and a sequence of unit
directions `ξ n → ξ_bar`:
`domainDist Ω (x n + (domainDist Ω (x n) * τ) • ξ n) / domainDist Ω (x n) →
max (1 + τ * ⟪PDE.c1InnerNormal hN Ω x_bar, ξ_bar⟫_ℝ) 0`. -/
theorem tendsto_domainDist_rescaled_of_isC1Domain {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsC1Domain hN Ω)
    {x ξ : ℕ → EuclideanSpace ℝ (Fin N)} {x_bar ξ_bar : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ n, x n ∈ Ω) (hx_lim : Tendsto x atTop (𝓝 x_bar)) (hx_bar : x_bar ∈ frontier Ω)
    (hξ : ∀ n, ξ n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hξ_lim : Tendsto ξ atTop (𝓝 ξ_bar)) (τ : ℝ) :
    Tendsto (fun n ↦ domainDist Ω (x n + (domainDist Ω (x n) * τ) • ξ n) / domainDist Ω (x n))
      atTop (𝓝 (max (1 + τ * ⟪PDE.c1InnerNormal hN Ω x_bar, ξ_bar⟫_ℝ) 0)) := by
  simp only [domainDist_apply]
  exact PDE.tendsto_infDist_compl_rescaled_of_isC1Domain hΩ hx hx_lim hx_bar
    (fun n ↦ by simpa only [Metric.mem_sphere, dist_zero_right] using hξ n) hξ_lim τ

/-! ### 2. Collar regularity and analytic helpers for `domainDist Ω ^ α` -/

section Helpers

variable {N : ℕ}

private lemma domainDist_pos_of_mem {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsC1Domain hN Ω) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    0 < domainDist Ω x := by
  obtain ⟨q₀, hq₀⟩ := PDE.isC1Domain_frontier_nonempty hΩ
  have hΩc : Ωᶜ.Nonempty := ⟨q₀, by simpa [hΩ.isOpen.interior_eq] using hq₀.2⟩
  have hnot_cl : x ∉ closure Ωᶜ := by
    rw [closure_compl, hΩ.isOpen.interior_eq, mem_compl_iff, not_not]
    exact hx
  rw [domainDist_apply]
  exact (Metric.infDist_pos_iff_notMem_closure hΩc).mp hnot_cl

private lemma continuous_domainDist_rpow (Ω : Set (EuclideanSpace ℝ (Fin N))) {α : ℝ}
    (hα : 0 ≤ α) : Continuous (fun z ↦ domainDist Ω z ^ α) :=
  ((lipschitzWith_domainDist Ω).continuous).rpow_const fun _ ↦ Or.inr hα

private lemma domainDist_rpow_eq_zero_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ}
    (hα : 0 < α) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Ω) :
    domainDist Ω x ^ α = 0 := by
  rw [domainDist_eq_zero_of_notMem hx, Real.zero_rpow hα.ne']

private lemma isBounded_range_domainDist_rpow {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) {α : ℝ} (hα : 0 < α) :
    Bornology.IsBounded (Set.range (fun z ↦ domainDist Ω z ^ α)) := by
  refine ((hΩ.isCompact_closure.image (continuous_domainDist_rpow Ω hα.le)).isBounded.union
    (Bornology.isBounded_singleton (x := (0 : ℝ)))).subset ?_
  rintro _ ⟨z, rfl⟩
  by_cases hz : z ∈ closure Ω
  · exact Or.inl ⟨z, hz, rfl⟩
  · exact Or.inr (mem_singleton_iff.mpr
      (domainDist_rpow_eq_zero_of_notMem hα fun h ↦ hz (subset_closure h)))

private lemma exists_abs_le_of_isBounded_range {X : Type*} {u : X → ℝ}
    (hu : Bornology.IsBounded (Set.range u)) : ∃ B ≥ 0, ∀ x, |u x| ≤ B := by
  obtain ⟨B, hB⟩ := hu.subset_closedBall (0 : ℝ)
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx : |u x| ≤ B := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hB ⟨x, rfl⟩
  exact hx.trans (le_max_left _ _)

private lemma isOpen_domainDist_collar {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (μ : ℝ) : IsOpen {x ∈ Ω | domainDist Ω x < μ} :=
  hΩ.inter (isOpen_Iio.preimage (lipschitzWith_domainDist Ω).continuous)

private lemma contDiffOn_two_domainDist_rpow {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : PDE.IsC2Domain hN Ω) {μ₀ μ α : ℝ}
    (hd_cd2 : ContDiffOn ℝ 2 (fun z ↦ Metric.infDist z Ωᶜ) {x ∈ Ω | Metric.infDist x Ωᶜ < μ₀})
    (hμ : μ ≤ μ₀) :
    ContDiffOn ℝ 2 (fun z ↦ domainDist Ω z ^ α) {x ∈ Ω | domainDist Ω x < μ} := by
  simp only [← domainDist_apply] at hd_cd2
  have hd_sub : ContDiffOn ℝ 2 (domainDist Ω) {x ∈ Ω | domainDist Ω x < μ} :=
    hd_cd2.mono fun x hx ↦ ⟨hx.1, hx.2.trans_le hμ⟩
  exact hd_sub.rpow_const_of_ne fun x hx ↦ (domainDist_pos_of_mem hΩ.isC1Domain hx.1).ne'

private lemma rpow_add_le_add_rpow_of_le_one {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hα₀.ne']
  · have hs : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hself : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ u ^ α := fun u hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hupos
      · simp [Real.zero_rpow hα₀.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hupos hu1 hα₁
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ α :=
      hself _ (div_nonneg ha hs.le) (div_le_one_of_le₀ (by linarith) hs.le)
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ α :=
      hself _ (div_nonneg hb hs.le) (div_le_one_of_le₀ (by linarith) hs.le)
    have hsum : 1 ≤ (a ^ α + b ^ α) / (a + b) ^ α := by
      calc (1 : ℝ) = a / (a + b) + b / (a + b) := by rw [← add_div, div_self hs.ne']
        _ ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := add_le_add h1 h2
        _ = (a ^ α + b ^ α) / (a + b) ^ α := by
            rw [Real.div_rpow ha hs.le, Real.div_rpow hb hs.le, add_div]
    exact (one_le_div (Real.rpow_pos_of_pos hs α)).mp hsum

private lemma abs_rpow_sub_rpow_le {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) : |a ^ α - b ^ α| ≤ |a - b| ^ α := by
  rcases le_total b a with hba | hab
  · have h1 := rpow_add_le_add_rpow_of_le_one hb (sub_nonneg.mpr hba) hα₀ hα₁
    rw [add_sub_cancel] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hα₀.le)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith
  · have h1 := rpow_add_le_add_rpow_of_le_one ha (sub_nonneg.mpr hab) hα₀ hα₁
    rw [add_sub_cancel] at h1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hα₀.le)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith

/-- Rescaled symmetric second difference of `domainDist Ω ^ α` at `x` along direction `ξ` and
dimensionless step `t`. -/
private noncomputable def rescaledDistDiff (Ω : Set (EuclideanSpace ℝ (Fin N))) (α : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  (domainDist Ω (x + (domainDist Ω x * t) • ξ) / domainDist Ω x) ^ α +
    (domainDist Ω (x + (domainDist Ω x * (-t)) • ξ) / domainDist Ω x) ^ α - 2

private lemma abs_domainDist_shift_sub_le (Ω : Set (EuclideanSpace ℝ (Fin N)))
    {x ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1) (u : ℝ) :
    |domainDist Ω (x + (domainDist Ω x * u) • ξ) - domainDist Ω x| ≤ domainDist Ω x * |u| := by
  have hlip := (lipschitzWith_domainDist Ω).dist_le_mul (x + (domainDist Ω x * u) • ξ) x
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, hξ,
    mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (domainDist_nonneg Ω x)] at hlip
  exact hlip

private lemma abs_rescaledDistDiff_tail_le {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {x ξ : EuclideanSpace ℝ (Fin N)} (hd : 0 < domainDist Ω x)
    (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 0 < t) :
    |rescaledDistDiff Ω α x ξ t| ≤ 2 * t ^ α := by
  have hterm : ∀ u : ℝ,
      |(domainDist Ω (x + (domainDist Ω x * u) • ξ) / domainDist Ω x) ^ α - 1| ≤ |u| ^ α := by
    intro u
    set q := domainDist Ω (x + (domainDist Ω x * u) • ξ) / domainDist Ω x
    have hq0 : 0 ≤ q := div_nonneg (domainDist_nonneg Ω _) hd.le
    have hdiff : |q - 1| ≤ |u| := by
      have h1 : q - 1 = (domainDist Ω (x + (domainDist Ω x * u) • ξ) - domainDist Ω x) /
          domainDist Ω x := by dsimp only [q]; rw [sub_div, div_self hd.ne']
      rw [h1, abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm |u|]
      exact abs_domainDist_shift_sub_le Ω hξ u
    calc |q ^ α - 1| = |q ^ α - (1 : ℝ) ^ α| := by rw [Real.one_rpow]
      _ ≤ |q - 1| ^ α := abs_rpow_sub_rpow_le hq0 zero_le_one hα₀ hα₁
      _ ≤ |u| ^ α := Real.rpow_le_rpow (abs_nonneg _) hdiff hα₀.le
  have hp := hterm t
  have hm := hterm (-t)
  rw [abs_of_pos ht] at hp
  rw [abs_neg, abs_of_pos ht] at hm
  rw [rescaledDistDiff, show (domainDist Ω (x + (domainDist Ω x * t) • ξ) / domainDist Ω x) ^ α +
      (domainDist Ω (x + (domainDist Ω x * (-t)) • ξ) / domainDist Ω x) ^ α - 2 =
      ((domainDist Ω (x + (domainDist Ω x * t) • ξ) / domainDist Ω x) ^ α - 1) +
      ((domainDist Ω (x + (domainDist Ω x * (-t)) • ξ) / domainDist Ω x) ^ α - 1) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma hasDerivAt_line_c2 {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    {x v : EuclideanSpace ℝ (Fin N)} {u : ℝ} (hu : x + u • v ∈ U) :
    HasDerivAt (fun s : ℝ ↦ φ (x + s • v)) (fderiv ℝ φ (x + u • v) v) u ∧
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (x + s • v) v)
        (fderiv ℝ (fderiv ℝ φ) (x + u • v) v v) u := by
  have h1 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hU).1 hφ
  have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hU).1 h1.2.2
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v u := by
    have h := ((hasDerivAt_id' u).smul_const v).const_add x; rwa [one_smul] at h
  have hφ_fd : HasFDerivAt φ (fderiv ℝ φ (x + u • v)) (x + u • v) :=
    ((h1.1 _ hu).differentiableAt (hU.mem_nhds hu)).hasFDerivAt
  have hφ'_fd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (x + u • v)) (x + u • v) :=
    ((h2.1 _ hu).differentiableAt (hU.mem_nhds hu)).hasFDerivAt
  refine ⟨hφ_fd.comp_hasDerivAt u hline, ?_⟩
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  exact (ev.hasFDerivAt.comp (x + u • v) hφ'_fd).comp_hasDerivAt u hline

private lemma abs_rescaledDistDiff_near_le {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {μ₀ M α : ℝ} (hμ₀ : 0 < μ₀) (hM : 0 ≤ M) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hd_cd2 : ContDiffOn ℝ 2 (domainDist Ω) {z ∈ Ω | domainDist Ω z < μ₀})
    (hgrad1 : ∀ z ∈ Ω, domainDist Ω z < μ₀ → ‖gradient (domainDist Ω) z‖ = 1)
    (hhess : ∀ z ∈ Ω, domainDist Ω z < μ₀ → ‖iteratedFDeriv ℝ 2 (domainDist Ω) z‖ ≤ M)
    {x ξ : EuclideanSpace ℝ (Fin N)} (_hx : x ∈ Ω) (hd : 0 < domainDist Ω x)
    (hd_lt : domainDist Ω x < (4 / 5) * μ₀) (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    |rescaledDistDiff Ω α x ξ t| ≤
      2 * (|α * (α - 1)| * (3 / 4 : ℝ) ^ (α - 2) + α * (3 / 4 : ℝ) ^ (α - 1) * (μ₀ * M)) *
        t ^ 2 := by
  set d := domainDist Ω x
  set U₀ : Set (EuclideanSpace ℝ (Fin N)) := {z ∈ Ω | domainDist Ω z < μ₀}
  have hU₀ : IsOpen U₀ := isOpen_domainDist_collar hΩ μ₀
  set C₀ : ℝ := |α * (α - 1)| * (3 / 4 : ℝ) ^ (α - 2) + α * (3 / 4 : ℝ) ^ (α - 1) * (μ₀ * M)
  have hC₀ : 0 ≤ C₀ := by positivity
  let v : EuclideanSpace ℝ (Fin N) := d • ξ
  let z : ℝ → EuclideanSpace ℝ (Fin N) := fun u ↦ x + u • v
  have hz_eq : ∀ u : ℝ, x + (d * u) • ξ = z u := fun u ↦ by
    dsimp only [z, v]; rw [mul_comm d u, mul_smul]
  have hz_mem : ∀ u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), z u ∈ U₀ ∧ 3 / 4 ≤ domainDist Ω (z u) / d := by
    intro u hu
    have hu_abs : |u| ≤ 1 / 4 := abs_le.mpr hu
    have hdiff : |domainDist Ω (z u) - d| ≤ (1 / 4) * d := by
      rw [← hz_eq u]
      calc |domainDist Ω (x + (d * u) • ξ) - d| ≤ d * |u| := abs_domainDist_shift_sub_le Ω hξ u
        _ ≤ (1 / 4) * d := by nlinarith
    have hlo : (3 / 4) * d ≤ domainDist Ω (z u) := by linarith [(abs_le.mp hdiff).1]
    have hhi : domainDist Ω (z u) ≤ (5 / 4) * d := by linarith [(abs_le.mp hdiff).2]
    have hz_pos : 0 < domainDist Ω (z u) := by linarith
    have hzΩ : z u ∈ Ω := by
      by_contra hnot
      linarith [domainDist_eq_zero_of_notMem hnot]
    exact ⟨⟨hzΩ, by linarith⟩, (le_div_iff₀ hd).mpr hlo⟩
  let q : ℝ → ℝ := fun u ↦ domainDist Ω (z u) / d
  let q' : ℝ → ℝ := fun u ↦ fderiv ℝ (domainDist Ω) (z u) ξ
  let q'' : ℝ → ℝ := fun u ↦ d * fderiv ℝ (fderiv ℝ (domainDist Ω)) (z u) ξ ξ
  have hqd : ∀ u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt q (q' u) u ∧ HasDerivAt q' (q'' u) u := by
    intro u hu
    obtain ⟨hd1, hd2⟩ := hasDerivAt_line_c2 hU₀ hd_cd2 (hz_mem u hu).1
    refine ⟨?_, ?_⟩
    · convert hd1.div_const d using 1
      dsimp only [q', v]
      rw [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hd.ne']
    · have hd1_eq : (fun s : ℝ ↦ fderiv ℝ (domainDist Ω) (x + s • v) v / d) = q' := by
        ext s; dsimp only [q', v]; rw [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hd.ne']
      rw [← hd1_eq]
      convert hd2.div_const d using 1
      simp only [q'', v, z, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hd.ne']
  let h : ℝ → ℝ := fun u ↦ (q u) ^ α
  let h' : ℝ → ℝ := fun u ↦ α * (q u) ^ (α - 1) * q' u
  let h'' : ℝ → ℝ := fun u ↦
    α * (α - 1) * (q u) ^ (α - 2) * (q' u) ^ 2 + α * (q u) ^ (α - 1) * q'' u
  have hhd : ∀ u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
      HasDerivAt h (h' u) u ∧ HasDerivAt h' (h'' u) u ∧ |h'' u| ≤ C₀ := by
    intro u hu
    obtain ⟨hzU, hq_ge⟩ := hz_mem u hu
    have hq_pos : 0 < q u := by linarith
    obtain ⟨hq1, hq2⟩ := hqd u hu
    have hh1 : HasDerivAt h (h' u) u := by
      convert hq1.rpow_const (p := α) (Or.inl hq_pos.ne') using 1
      dsimp only [h']; ring
    have hh2 : HasDerivAt h' (h'' u) u := by
      have hp1 : HasDerivAt (fun s ↦ α * (q s) ^ (α - 1))
          (α * ((α - 1) * (q u) ^ (α - 1 - 1) * q' u)) u := by
        refine (HasDerivAt.rpow_const hq1 (p := α - 1) (Or.inl hq_pos.ne')).const_mul α
          |>.congr_deriv ?_
        ring
      convert hp1.mul hq2 using 1
      dsimp only [h'']
      rw [show α - 1 - 1 = α - 2 by ring]
      ring
    have hq'_le : |q' u| ≤ 1 := by
      have hinner : q' u = ⟪gradient (domainDist Ω) (z u), ξ⟫_ℝ := by
        dsimp only [q']; rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [hinner]
      calc |⟪gradient (domainDist Ω) (z u), ξ⟫_ℝ|
          ≤ ‖gradient (domainDist Ω) (z u)‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hgrad1 (z u) hzU.1 hzU.2, hξ, mul_one]
    have hq''_le : |q'' u| ≤ μ₀ * M := by
      dsimp only [q'']
      rw [abs_mul, abs_of_pos hd]
      have hiter : |fderiv ℝ (fderiv ℝ (domainDist Ω)) (z u) ξ ξ| ≤ M := by
        rw [← iteratedFDeriv_two_apply (domainDist Ω) (z u) (fun _ ↦ ξ), ← Real.norm_eq_abs]
        calc ‖iteratedFDeriv ℝ 2 (domainDist Ω) (z u) (fun _ ↦ ξ)‖
            ≤ ‖iteratedFDeriv ℝ 2 (domainDist Ω) (z u)‖ * ∏ _ : Fin 2, ‖ξ‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 2 (domainDist Ω) (z u)‖ := by simp [hξ]
          _ ≤ M := hhess (z u) hzU.1 hzU.2
      exact mul_le_mul (by linarith) hiter (abs_nonneg _) hμ₀.le
    have hpow2 : (q u) ^ (α - 2) ≤ (3 / 4 : ℝ) ^ (α - 2) := by
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hq_ge (by linarith)
    have hpow1 : (q u) ^ (α - 1) ≤ (3 / 4 : ℝ) ^ (α - 1) := by
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hq_ge (by linarith)
    have hsq_le : (q' u) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (q' u)]
    have hh''_le : |h'' u| ≤ C₀ := by
      dsimp only [h'', C₀]
      have ht1_le : |α * (α - 1) * (q u) ^ (α - 2) * (q' u) ^ 2| ≤
          |α * (α - 1)| * (3 / 4 : ℝ) ^ (α - 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq_pos.le (α - 2)),
          abs_of_nonneg (sq_nonneg (q' u))]
        calc |α * (α - 1)| * (q u) ^ (α - 2) * (q' u) ^ 2
            ≤ |α * (α - 1)| * (3 / 4 : ℝ) ^ (α - 2) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _)) hsq_le
                (sq_nonneg _) (by positivity)
          _ = |α * (α - 1)| * (3 / 4 : ℝ) ^ (α - 2) := mul_one _
      have ht2_le : |α * (q u) ^ (α - 1) * q'' u| ≤
          α * (3 / 4 : ℝ) ^ (α - 1) * (μ₀ * M) := by
        rw [abs_mul, abs_mul, abs_of_pos hα₀, abs_of_nonneg (Real.rpow_nonneg hq_pos.le (α - 1))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hα₀.le) hq''_le (abs_nonneg _)
          (by positivity)
      exact (abs_add_le _ _).trans (add_le_add ht1_le ht2_le)
    exact ⟨hh1, hh2, hh''_le⟩
  let g : ℝ → ℝ := fun u ↦ h u + h (-u) - 2
  let g' : ℝ → ℝ := fun u ↦ h' u - h' (-u)
  let g'' : ℝ → ℝ := fun u ↦ h'' u + h'' (-u)
  have hg1 : ∀ u ∈ Icc (0 : ℝ) t, HasDerivAt g (g' u) u := fun u hu ↦ by
    have hp := (hhd u ⟨by linarith [hu.1], hu.2.trans ht1⟩).1
    have hm :=
      ((hhd (-u) ⟨by linarith [hu.2, ht1], by linarith [hu.1]⟩).1).comp u (hasDerivAt_neg u)
    exact ((hp.fun_add hm).sub_const 2).congr_deriv (by dsimp only [g']; ring)
  have hg2 : ∀ u ∈ Icc (0 : ℝ) t, HasDerivAt g' (g'' u) u ∧ ‖g'' u‖ ≤ 2 * C₀ := fun u hu ↦ by
    obtain ⟨_, hp2, hp_bd⟩ := hhd u ⟨by linarith [hu.1], hu.2.trans ht1⟩
    obtain ⟨_, hm2, hm_bd⟩ := hhd (-u) ⟨by linarith [hu.2, ht1], by linarith [hu.1]⟩
    refine ⟨?_, ?_⟩
    · exact (hp2.fun_sub (hm2.comp u (hasDerivAt_neg u))).congr_deriv (by dsimp only [g'']; ring)
    · rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by linarith)
  have hg'_le : ∀ u ∈ Icc (0 : ℝ) t, ‖g' u‖ ≤ (2 * C₀) * t := fun u hu ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
      (s := Icc 0 t) (fun s hs ↦ (hg2 s hs).1.hasDerivWithinAt) (fun s hs ↦ (hg2 s hs).2)
      (convex_Icc 0 t) ⟨le_rfl, ht0⟩ hu
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [hg'0, sub_zero, sub_zero, Real.norm_of_nonneg hu.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  have hg_le := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := Icc 0 t) (fun s hs ↦ (hg1 s hs).hasDerivWithinAt) hg'_le (convex_Icc 0 t)
    ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩
  have hg0 : g 0 = 0 := by
    dsimp only [g, h, q, z]
    rw [neg_zero, zero_smul, add_zero, div_self hd.ne', Real.one_rpow]
    ring
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg ht0] at hg_le
  have hgt_eq : rescaledDistDiff Ω α x ξ t = g t := by
    dsimp only [rescaledDistDiff, g, h, q]
    rw [hz_eq t, hz_eq (-t)]
  rw [hgt_eq]
  exact hg_le.trans_eq (by ring)

private lemma rescaled_directionalFracOp_eq_integral {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {s α : ℝ} {x ξ : EuclideanSpace ℝ (Fin N)} (hd : 0 < domainDist Ω x) :
    domainDist Ω x ^ (2 * s - α) * directionalFracOp s ξ (fun z ↦ domainDist Ω z ^ α) x =
      Real.fracLaplacianConst (2 * s) *
        ∫ t in Ioi (0 : ℝ), rescaledDistDiff Ω α x ξ t / t ^ (1 + 2 * s) := by
  set d := domainDist Ω x
  rw [directionalFracOp_apply, mul_left_comm]
  congr 1
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun τ : ℝ ↦ secondDiff (fun z ↦ domainDist Ω z ^ α) x (τ • ξ) / τ ^ (1 + 2 * s)) 0 hd
  rw [mul_zero, smul_eq_mul] at hsub
  have hinv : ∫ τ in Ioi (0 : ℝ),
      secondDiff (fun z ↦ domainDist Ω z ^ α) x (τ • ξ) / τ ^ (1 + 2 * s) =
      d * ∫ t in Ioi (0 : ℝ),
        secondDiff (fun z ↦ domainDist Ω z ^ α) x ((d * t) • ξ) / (d * t) ^ (1 + 2 * s) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [hinv, ← mul_assoc, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hd_pow : d ^ (2 * s - α) * d / d ^ (1 + 2 * s) = (d ^ α)⁻¹ := by
    rw [← Real.rpow_add_one hd.ne', ← Real.rpow_sub hd,
      show 2 * s - α + 1 - (1 + 2 * s) = -α by ring, Real.rpow_neg hd.le]
  have hnum : (domainDist Ω (x + (d * t) • ξ) ^ α + domainDist Ω (x - (d * t) • ξ) ^ α -
      2 * d ^ α) * (d ^ α)⁻¹ = rescaledDistDiff Ω α x ξ t := by
    have hdα : d ^ α ≠ 0 := (Real.rpow_pos_of_pos hd α).ne'
    calc (domainDist Ω (x + (d * t) • ξ) ^ α + domainDist Ω (x - (d * t) • ξ) ^ α - 2 * d ^ α) *
          (d ^ α)⁻¹
        = domainDist Ω (x + (d * t) • ξ) ^ α / d ^ α +
            domainDist Ω (x - (d * t) • ξ) ^ α / d ^ α - 2 * (d ^ α * (d ^ α)⁻¹) := by
            simp only [div_eq_mul_inv]; ring
      _ = rescaledDistDiff Ω α x ξ t := by
          dsimp only [rescaledDistDiff]
          rw [← Real.div_rpow (domainDist_nonneg Ω _) hd.le,
            ← Real.div_rpow (domainDist_nonneg Ω _) hd.le, mul_inv_cancel₀ hdα, mul_one,
            mul_neg, neg_smul, ← sub_eq_add_neg]
  rw [secondDiff_apply, Real.mul_rpow hd.le ht.le]
  calc d ^ (2 * s - α) * d *
        ((domainDist Ω (x + (d * t) • ξ) ^ α + domainDist Ω (x - (d * t) • ξ) ^ α - 2 * d ^ α) /
          (d ^ (1 + 2 * s) * t ^ (1 + 2 * s)))
      = ((domainDist Ω (x + (d * t) • ξ) ^ α + domainDist Ω (x - (d * t) • ξ) ^ α - 2 * d ^ α) *
          (d ^ (2 * s - α) * d / d ^ (1 + 2 * s))) / t ^ (1 + 2 * s) := by ring
    _ = rescaledDistDiff Ω α x ξ t / t ^ (1 + 2 * s) := by rw [hd_pow, hnum]

private lemma integral_limit_barrier1D_eq {s α : ℝ} (hs₀ : 0 < s) (γ : ℝ) :
    ∫ t in Ioi (0 : ℝ),
        ((max (1 + t * γ) 0) ^ α + (max (1 - t * γ) 0) ^ α - 2) / t ^ (1 + 2 * s) =
      |γ| ^ (2 * s) * barrierIntegral1D s α := by
  by_cases hγ : γ = 0
  · subst hγ
    have hzero : (fun t : ℝ ↦
        ((max (1 + t * 0) 0) ^ α + (max (1 - t * 0) 0) ^ α - 2) / t ^ (1 + 2 * s)) =
        fun _ ↦ 0 := by
      ext t
      simp only [mul_zero, add_zero, sub_zero, max_eq_left zero_le_one, Real.one_rpow]
      ring
    rw [hzero, integral_zero, abs_zero, Real.zero_rpow (by linarith : (2 * s : ℝ) ≠ 0), zero_mul]
  · set a := |γ|
    have ha : 0 < a := abs_pos.mpr hγ
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ((max (1 + t * γ) 0) ^ α + (max (1 - t * γ) 0) ^ α - 2) / t ^ (1 + 2 * s) =
        a ^ (1 + 2 * s) * ∫ t in Ioi (0 : ℝ),
          ((1 + a * t) ^ α + (max (1 - a * t) 0) ^ α - 2) / (a * t) ^ (1 + 2 * s) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hsym : (max (1 + t * γ) 0) ^ α + (max (1 - t * γ) 0) ^ α =
          (1 + a * t) ^ α + (max (1 - a * t) 0) ^ α := by
        have h1 : 0 ≤ 1 + a * t := by positivity
        rcases lt_or_gt_of_ne hγ with hneg | hpos
        · have ha_eq : a = -γ := abs_of_neg hneg
          rw [show 1 + t * γ = 1 - a * t by rw [ha_eq]; ring,
            show 1 - t * γ = 1 + a * t by rw [ha_eq]; ring, max_eq_left h1, add_comm]
        · have ha_eq : a = γ := abs_of_pos hpos
          rw [show 1 + t * γ = 1 + a * t by rw [ha_eq]; ring,
            show 1 - t * γ = 1 - a * t by rw [ha_eq]; ring, max_eq_left h1]
      rw [hsym, Real.mul_rpow ha.le ht.le]
      field_simp [(Real.rpow_pos_of_pos ha _).ne']
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun τ : ℝ ↦ ((1 + τ) ^ α + (max (1 - τ) 0) ^ α - 2) / τ ^ (1 + 2 * s)) 0 ha
    rw [mul_zero, smul_eq_mul, ← barrierIntegral1D_def] at hcomp
    rw [hcongr, hcomp, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]
    congr 1; ring

private lemma tendsto_rescaled_directionalFracOp_domainDist_rpow {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω)
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s)
    {x ξ : ℕ → EuclideanSpace ℝ (Fin N)} {x_bar ξ_bar : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ k, x k ∈ Ω) (hx_lim : Tendsto x atTop (𝓝 x_bar)) (hx_bar : x_bar ∈ frontier Ω)
    (hξ : ∀ k, ξ k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hξ_lim : Tendsto ξ atTop (𝓝 ξ_bar)) :
    Tendsto (fun k ↦ domainDist Ω (x k) ^ (2 * s - α) *
        directionalFracOp s (ξ k) (fun z ↦ domainDist Ω z ^ α) (x k))
      atTop
      (𝓝 (Real.fracLaplacianConst (2 * s) *
        |⟪PDE.c1InnerNormal hN Ω x_bar, ξ_bar⟫_ℝ| ^ (2 * s) * barrierIntegral1D s α)) := by
  obtain ⟨μ₀, hμ₀, M₀, hcd2_raw, hgrad1_raw, hhess_raw⟩ :=
    PDE.exists_collar_c2_infDist_compl_of_isC2Domain hΩ
  simp only [← domainDist_apply] at hcd2_raw hgrad1_raw hhess_raw
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hhess : ∀ z ∈ Ω, domainDist Ω z < μ₀ → ‖iteratedFDeriv ℝ 2 (domainDist Ω) z‖ ≤ M :=
    fun z hzΩ hzμ ↦ (hhess_raw z hzΩ hzμ).trans (le_max_left _ _)
  have hα₁ : α < 1 := hαs.trans hs₁
  set C₀ : ℝ := 2 * (|α * (α - 1)| * (3 / 4 : ℝ) ^ (α - 2) + α * (3 / 4 : ℝ) ^ (α - 1) * (μ₀ * M))
  let bound : ℝ → ℝ := fun t ↦
    if t ≤ 1 / 4 then C₀ * t ^ (1 - 2 * s) else 2 * t ^ (α - 1 - 2 * s)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hr : (0 : ℝ) < 1 / 4 := by norm_num
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    have h1 : IntegrableOn (fun t : ℝ ↦ C₀ * t ^ (1 - 2 * s)) (Ioc 0 (1 / 4)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s))).const_mul C₀
    have h2 : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (α - 1 - 2 * s)) (Ioi (1 / 4)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : α - 1 - 2 * s < -1) hr).const_mul 2
    exact IntegrableOn.union
      (h1.congr_fun (fun t ht ↦ by dsimp only [bound]; simp only [ht.2, ↓reduceIte])
        measurableSet_Ioc)
      (h2.congr_fun (fun t (ht : 1 / 4 < t) ↦ by
        dsimp only [bound]; simp only [not_le.mpr ht, ↓reduceIte]) measurableSet_Ioi)
  have hd_pos : ∀ k, 0 < domainDist Ω (x k) :=
    fun k ↦ domainDist_pos_of_mem hΩ.isC1Domain (hx k)
  have hx_bar_notMem : x_bar ∉ Ω := by simpa [hΩ.isOpen.interior_eq] using hx_bar.2
  have hd_lim : Tendsto (fun k ↦ domainDist Ω (x k)) atTop (𝓝 0) := by
    have hc := ((lipschitzWith_domainDist Ω).continuous.tendsto x_bar).comp hx_lim
    rwa [domainDist_eq_zero_of_notMem hx_bar_notMem] at hc
  have hev_lt : ∀ᶠ k in atTop, domainDist Ω (x k) < (4 / 5) * μ₀ :=
    hd_lim.eventually (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < (4 / 5) * μ₀))
  set γ : ℝ := ⟪PDE.c1InnerNormal hN Ω x_bar, ξ_bar⟫_ℝ
  have hint_lim : Tendsto
      (fun k ↦ ∫ t in Ioi (0 : ℝ), rescaledDistDiff Ω α (x k) (ξ k) t / t ^ (1 + 2 * s))
      atTop
      (𝓝 (∫ t in Ioi (0 : ℝ),
        ((max (1 + t * γ) 0) ^ α + (max (1 - t * γ) 0) ^ α - 2) / t ^ (1 + 2 * s))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun k ↦ Measurable.aestronglyMeasurable ?_
      have hd_cont : Continuous (domainDist Ω) := (lipschitzWith_domainDist Ω).continuous
      have hkp : Continuous (fun t : ℝ ↦
          (domainDist Ω (x k + (domainDist Ω (x k) * t) • ξ k) / domainDist Ω (x k)) ^ α) :=
        ((hd_cont.comp (continuous_const.add
          ((continuous_const.mul continuous_id).smul continuous_const))).div_const _).rpow_const
          fun _ ↦ Or.inr hα₀.le
      have hkm : Continuous (fun t : ℝ ↦
          (domainDist Ω (x k + (domainDist Ω (x k) * (-t)) • ξ k) / domainDist Ω (x k)) ^ α) :=
        ((hd_cont.comp (continuous_const.add
          ((continuous_const.mul continuous_neg).smul continuous_const))).div_const _).rpow_const
          fun _ ↦ Or.inr hα₀.le
      exact (((hkp.add hkm).sub continuous_const).measurable).div (measurable_id.pow_const _)
    · filter_upwards [hev_lt] with k hk_lt
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hξ_norm : ‖ξ k‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hξ k
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      dsimp only [bound]
      split_ifs with hle
      · calc |rescaledDistDiff Ω α (x k) (ξ k) t| / t ^ (1 + 2 * s)
            ≤ (C₀ * t ^ 2) / t ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right
                (abs_rescaledDistDiff_near_le hΩ.isOpen hμ₀ hM hα₀ hα₁ hcd2_raw hgrad1_raw hhess
                  (hx k) (hd_pos k) hk_lt hξ_norm ht.le hle)
                (Real.rpow_pos_of_pos ht _).le
          _ = C₀ * t ^ (1 - 2 * s) := by
              rw [mul_div_assoc, ← Real.rpow_two t, ← Real.rpow_sub ht]; congr 2; ring
      · calc |rescaledDistDiff Ω α (x k) (ξ k) t| / t ^ (1 + 2 * s)
            ≤ (2 * t ^ α) / t ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right
                (abs_rescaledDistDiff_tail_le hα₀ hα₁.le (hd_pos k) hξ_norm ht)
                (Real.rpow_pos_of_pos ht _).le
          _ = 2 * t ^ (α - 1 - 2 * s) := by
              rw [mul_div_assoc, ← Real.rpow_sub ht]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (_ht : 0 < t)
      have hpos_lim := (tendsto_domainDist_rescaled_of_isC1Domain hΩ.isC1Domain hx hx_lim hx_bar
        hξ hξ_lim t).rpow_const (Or.inr hα₀.le)
      have hneg_lim := (tendsto_domainDist_rescaled_of_isC1Domain hΩ.isC1Domain hx hx_lim hx_bar
        hξ hξ_lim (-t)).rpow_const (Or.inr hα₀.le)
      rw [show 1 + -t * γ = 1 - t * γ by ring] at hneg_lim
      exact (((hpos_lim.add hneg_lim).sub_const 2).div_const (t ^ (1 + 2 * s)))
  rw [integral_limit_barrier1D_eq hs₀ γ] at hint_lim
  have hmul := hint_lim.const_mul (Real.fracLaplacianConst (2 * s))
  rw [← mul_assoc] at hmul
  exact hmul.congr fun k ↦ (rescaled_directionalFracOp_eq_integral (hd_pos k)).symm

end Helpers

/-! ### 3. Collar supersolution barrier estimate for `domainDist Ω ^ α` -/

/-- Strict negative barrier estimate for `domainDist Ω ^ α` in a boundary collar of a bounded $C^2$
domain `Ω`: for `0 < s < 1` and `0 < α < s`, there exist constants `μ > 0` and `m > 0` such that
`isaacsOp s (fun z ↦ domainDist Ω z ^ α) x ≤ -m * domainDist Ω x ^ (α - 2 * s)` for all `x ∈ Ω`
with `domainDist Ω x < μ`. -/
theorem exists_collar_isaacsOp_domainDist_rpow_le {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω)
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s) :
    ∃ μ > 0, ∃ m > 0, ∀ x ∈ Ω, domainDist Ω x < μ →
      isaacsOp s (fun z ↦ domainDist Ω z ^ α) x ≤ -m * domainDist Ω x ^ (α - 2 * s) := by
  by_contra hcontra
  push Not at hcontra
  have hex : ∀ n : ℕ, ∃ x ∈ Ω, domainDist Ω x < 1 / (n + 1 : ℝ) ∧
      -(1 / (n + 1 : ℝ)) * domainDist Ω x ^ (α - 2 * s) <
        isaacsOp s (fun z ↦ domainDist Ω z ^ α) x :=
    fun n ↦ hcontra (1 / (n + 1 : ℝ)) (by positivity) (1 / (n + 1 : ℝ)) (by positivity)
  choose x hx_mem hx_dist hx_op using hex
  obtain ⟨x_bar, hx_bar_cl, φ₁, hφ₁_mono, hx_sub⟩ :=
    hΩ.isCompact_closure.tendsto_subseq fun n ↦ subset_closure (hx_mem n)
  let y : ℕ → EuclideanSpace ℝ (Fin N) := x ∘ φ₁
  have hy_mem : ∀ k, y k ∈ Ω := fun k ↦ hx_mem (φ₁ k)
  have hy_dist_lim : Tendsto (fun k ↦ domainDist Ω (y k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ domainDist_nonneg Ω (y k))
      (fun k ↦ (hx_dist (φ₁ k)).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ₁_mono.tendsto_atTop
  have hx_bar_d0 : domainDist Ω x_bar = 0 :=
    tendsto_nhds_unique (((lipschitzWith_domainDist Ω).continuous.tendsto x_bar).comp hx_sub)
      hy_dist_lim
  have hx_bar : x_bar ∈ frontier Ω := by
    rw [frontier, Set.mem_sdiff, hΩ.isOpen.interior_eq]
    refine ⟨hx_bar_cl, fun hxΩ ↦ ?_⟩
    linarith [domainDist_pos_of_mem hΩ.isC1Domain hxΩ]
  obtain ⟨μ₀, hμ₀, _, hcd2_raw, _, _⟩ := PDE.exists_collar_c2_infDist_compl_of_isC2Domain hΩ
  set U₀ : Set (EuclideanSpace ℝ (Fin N)) := {z ∈ Ω | domainDist Ω z < μ₀}
  have hU₀_open : IsOpen U₀ := isOpen_domainDist_collar hΩ.isOpen μ₀
  let d_α : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ domainDist Ω z ^ α
  have hdα_cd2 : ContDiffOn ℝ 2 d_α U₀ :=
    contDiffOn_two_domainDist_rpow hΩ hcd2_raw le_rfl
  obtain ⟨B, _, hdα_bdd⟩ :=
    exists_abs_le_of_isBounded_range (isBounded_range_domainDist_rpow hΩ.isBounded hα₀)
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.sphere 0 1
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀ : e₀ ∈ S := by simp [S, e₀, PiLp.norm_single]
  have hS_ne : S.Nonempty := ⟨e₀, he₀⟩
  set ν : EuclideanSpace ℝ (Fin N) := PDE.c1InnerNormal hN Ω x_bar
  have hν_norm : ‖ν‖ = 1 := PDE.norm_c1InnerNormal hΩ.isC1Domain hx_bar
  have hν_mem : ν ∈ S := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hν_norm
  have hξ_ex : ∀ k : ℕ, ∃ ξ ∈ S, domainDist Ω (y k) < μ₀ →
      isaacsOp s d_α (y k) ≤
        directionalFracOp s ξ d_α (y k) + directionalFracOp s ν d_α (y k) +
          (1 / (k + 1 : ℝ)) * domainDist Ω (y k) ^ (α - 2 * s) := by
    intro k
    by_cases hk : domainDist Ω (y k) < μ₀
    · have hyk_U₀ : y k ∈ U₀ := ⟨hy_mem k, hk⟩
      obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.mp hU₀_open (y k) hyk_U₀
      have hr : 0 < r' / 2 := half_pos hr'
      have hsub : Metric.closedBall (y k) (r' / 2) ⊆ U₀ :=
        (Metric.closedBall_subset_ball (half_lt_self hr')).trans hball
      have hbdd_sup := bddAbove_directionalFracOp_of_c2_near hs₀ hs₁ ⟨B, hdα_bdd⟩ hU₀_open hr
        hsub hdα_cd2 fun _ _ ↦ rfl
      have hbdd_inf := bddBelow_directionalFracOp_of_c2_near hs₀ hs₁ ⟨B, hdα_bdd⟩ hU₀_open hr
        hsub hdα_cd2 fun _ _ ↦ rfl
      have hd_pos : 0 < domainDist Ω (y k) := domainDist_pos_of_mem hΩ.isC1Domain (hy_mem k)
      set ε : ℝ := (1 / (k + 1 : ℝ)) * domainDist Ω (y k) ^ (α - 2 * s)
      have hε : 0 < ε := mul_pos (by positivity) (Real.rpow_pos_of_pos hd_pos _)
      obtain ⟨_, ⟨ξ, hξS, rfl⟩, hsup_lt⟩ := exists_lt_of_lt_csSup
        (hS_ne.image fun ξ ↦ directionalFracOp s ξ d_α (y k))
        (sub_lt_self (sSup ((fun ξ ↦ directionalFracOp s ξ d_α (y k)) '' S)) hε)
      have hinf_le : sInf ((fun ξ ↦ directionalFracOp s ξ d_α (y k)) '' S) ≤
          directionalFracOp s ν d_α (y k) := csInf_le hbdd_inf ⟨ν, hν_mem, rfl⟩
      refine ⟨ξ, hξS, fun _ ↦ ?_⟩
      rw [isaacsOp_apply]
      linarith
    · exact ⟨e₀, he₀, fun h ↦ absurd h hk⟩
  choose ξ hξ_mem hξ_ineq using hξ_ex
  obtain ⟨ξ_bar, _hξ_bar, φ₂, hφ₂_mono, hξ_sub⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).tendsto_subseq hξ_mem
  let z : ℕ → EuclideanSpace ℝ (Fin N) := y ∘ φ₂
  let η : ℕ → EuclideanSpace ℝ (Fin N) := ξ ∘ φ₂
  have hz_mem : ∀ j, z j ∈ Ω := fun j ↦ hy_mem (φ₂ j)
  have hz_lim : Tendsto z atTop (𝓝 x_bar) := hx_sub.comp hφ₂_mono.tendsto_atTop
  have hη_mem : ∀ j, η j ∈ S := fun j ↦ hξ_mem (φ₂ j)
  have hlim1 := tendsto_rescaled_directionalFracOp_domainDist_rpow hΩ hs₀ hs₁ hα₀ hαs
    hz_mem hz_lim hx_bar hη_mem hξ_sub
  have hlim2 := tendsto_rescaled_directionalFracOp_domainDist_rpow hΩ hs₀ hs₁ hα₀ hαs
    hz_mem hz_lim hx_bar (fun _ ↦ hν_mem) tendsto_const_nhds
  rw [real_inner_self_eq_norm_sq, hν_norm, one_pow, abs_one, Real.one_rpow, mul_one] at hlim2
  have hsum_lim := hlim1.add hlim2
  have hlow_lim : Tendsto (fun j : ℕ ↦ -(2 / (φ₂ j + 1 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).neg.comp
      hφ₂_mono.tendsto_atTop
    simpa only [mul_zero, neg_zero, Function.comp_def, mul_one_div] using h1
  have hev_ineq : ∀ᶠ j in atTop, -(2 / (φ₂ j + 1 : ℝ)) ≤
      domainDist Ω (z j) ^ (2 * s - α) * directionalFracOp s (η j) d_α (z j) +
        domainDist Ω (z j) ^ (2 * s - α) * directionalFracOp s ν d_α (z j) := by
    have hz_dist_lim : Tendsto (fun j ↦ domainDist Ω (z j)) atTop (𝓝 0) :=
      hy_dist_lim.comp hφ₂_mono.tendsto_atTop
    filter_upwards [hz_dist_lim.eventually (isOpen_Iio.mem_nhds hμ₀)] with j hj_lt
    set k := φ₂ j
    have hd_pos : 0 < domainDist Ω (z j) := domainDist_pos_of_mem hΩ.isC1Domain (hz_mem j)
    have hpow_pos : 0 < domainDist Ω (z j) ^ (2 * s - α) := Real.rpow_pos_of_pos hd_pos _
    have hpow_cancel :
        domainDist Ω (z j) ^ (2 * s - α) * domainDist Ω (z j) ^ (α - 2 * s) = 1 := by
      rw [← Real.rpow_add hd_pos, show (2 * s - α) + (α - 2 * s) = 0 by ring, Real.rpow_zero]
    have hop_z : -(1 / (φ₁ k + 1 : ℝ)) * domainDist Ω (z j) ^ (α - 2 * s) <
        isaacsOp s d_α (z j) := hx_op (φ₁ k)
    have hstep1 := mul_lt_mul_of_pos_left hop_z hpow_pos
    have hk_le : (1 : ℝ) / (φ₁ k + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hφ₁_mono.id_le k) 1)
    have hstep1' :
        -(1 / (k + 1 : ℝ)) < domainDist Ω (z j) ^ (2 * s - α) * isaacsOp s d_α (z j) := by
      have hmul : domainDist Ω (z j) ^ (2 * s - α) *
          (-(1 / (φ₁ k + 1 : ℝ)) * domainDist Ω (z j) ^ (α - 2 * s)) =
          -(1 / (φ₁ k + 1 : ℝ)) := by
        calc domainDist Ω (z j) ^ (2 * s - α) *
              (-(1 / (φ₁ k + 1 : ℝ)) * domainDist Ω (z j) ^ (α - 2 * s))
            = -(1 / (φ₁ k + 1 : ℝ)) *
                (domainDist Ω (z j) ^ (2 * s - α) * domainDist Ω (z j) ^ (α - 2 * s)) := by ring
          _ = -(1 / (φ₁ k + 1 : ℝ)) := by rw [hpow_cancel, mul_one]
      rw [hmul] at hstep1
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left (hξ_ineq k hj_lt) hpow_pos.le
    have hstep2' : domainDist Ω (z j) ^ (2 * s - α) * isaacsOp s d_α (z j) ≤
        domainDist Ω (z j) ^ (2 * s - α) * directionalFracOp s (η j) d_α (z j) +
          domainDist Ω (z j) ^ (2 * s - α) * directionalFracOp s ν d_α (z j) +
          1 / (k + 1 : ℝ) := by
      calc domainDist Ω (z j) ^ (2 * s - α) * isaacsOp s d_α (z j)
          ≤ domainDist Ω (z j) ^ (2 * s - α) *
              (directionalFracOp s (η j) d_α (z j) + directionalFracOp s ν d_α (z j) +
                (1 / (k + 1 : ℝ)) * domainDist Ω (z j) ^ (α - 2 * s)) := hstep2
        _ = domainDist Ω (z j) ^ (2 * s - α) * directionalFracOp s (η j) d_α (z j) +
              domainDist Ω (z j) ^ (2 * s - α) * directionalFracOp s ν d_α (z j) +
              (1 / (k + 1 : ℝ)) *
                (domainDist Ω (z j) ^ (2 * s - α) * domainDist Ω (z j) ^ (α - 2 * s)) := by ring
        _ = domainDist Ω (z j) ^ (2 * s - α) * directionalFracOp s (η j) d_α (z j) +
              domainDist Ω (z j) ^ (2 * s - α) * directionalFracOp s ν d_α (z j) +
              1 / (k + 1 : ℝ) := by rw [hpow_cancel, mul_one]
    have htwo : -(2 / (k + 1 : ℝ)) = -(1 / (k + 1 : ℝ)) - 1 / (k + 1 : ℝ) := by ring
    linarith
  have hge0 := le_of_tendsto_of_tendsto hlow_lim hsum_lim hev_ineq
  have hCs_pos : 0 < Real.fracLaplacianConst (2 * s) :=
    Real.fracLaplacianConst_pos (by linarith) (by linarith)
  have hl_neg : barrierIntegral1D s α < 0 := barrierIntegral1D_neg hs₀ hs₁ hα₀ hαs
  have hfac_pos : 0 < |⟪ν, ξ_bar⟫_ℝ| ^ (2 * s) + 1 :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg _) _) one_pos
  have hlt0 : Real.fracLaplacianConst (2 * s) * |⟪ν, ξ_bar⟫_ℝ| ^ (2 * s) * barrierIntegral1D s α +
      Real.fracLaplacianConst (2 * s) * barrierIntegral1D s α < 0 := by
    rw [show Real.fracLaplacianConst (2 * s) * |⟪ν, ξ_bar⟫_ℝ| ^ (2 * s) * barrierIntegral1D s α +
        Real.fracLaplacianConst (2 * s) * barrierIntegral1D s α =
        (Real.fracLaplacianConst (2 * s) * (|⟪ν, ξ_bar⟫_ℝ| ^ (2 * s) + 1)) *
          barrierIntegral1D s α by ring]
    exact mul_neg_of_pos_of_neg (mul_pos hCs_pos hfac_pos) hl_neg
  linarith

/-! ### 4. Global power-distance barrier bounds for Dirichlet viscosity solutions -/

section GlobalBarrierEstimate

variable {N : ℕ}

private lemma exists_bound_of_continuousOn_of_memLp_top {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hΩ : IsOpen Ω) (hf_cont : ContinuousOn f Ω)
    (hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict Ω)) :
    ∃ F ≥ 0, ∀ x ∈ Ω, |f x| ≤ F := by
  set F : ℝ := (eLpNorm f ∞ (volume.restrict Ω)).toReal
  refine ⟨F, ENNReal.toReal_nonneg, fun x₀ hx₀ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hcont_abs : ContinuousAt (fun x ↦ |f x|) x₀ :=
    (hf_cont.continuousAt (hΩ.mem_nhds hx₀)).abs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (hΩ.mem_nhds hx₀) (hcont_abs.preimage_mem_nhds (Ioi_mem_nhds hlt))
  have hball_sub_Ω : Metric.ball x₀ r ⊆ Ω := fun x hx ↦ (hball hx).1
  have hpos_meas : (volume.restrict Ω) (Metric.ball x₀ r) ≠ 0 := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hball_sub_Ω]
    exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr)
  have hae : ∀ᵐ x ∂(volume.restrict Ω), ‖f x‖ₑ ≤ eLpNorm f ∞ (volume.restrict Ω) := by
    rw [eLpNorm_exponent_top hf_bdd.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hsub_null : Metric.ball x₀ r ⊆
      {x | ¬ ‖f x‖ₑ ≤ eLpNorm f ∞ (volume.restrict Ω)} := fun x hx hle ↦ by
    have hFx : F < |f x| := (hball hx).2
    have hle_real : |f x| ≤ F := by
      have htr := ENNReal.toReal_mono hf_bdd.eLpNorm_lt_top.ne hle
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), F] using htr
    linarith
  exact hpos_meas (measure_mono_null hsub_null (ae_iff.mp hae))

private lemma exists_upper_le_mul_domainDist_rpow {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω)
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} {F : ℝ}
    (hF : ∀ x ∈ Ω, |f x| ≤ F) (hu : IsDirichletViscositySolution s Ω f u) :
    ∃ C > 0, ∀ x ∈ Ω, u x ≤ C * domainDist Ω x ^ α := by
  obtain ⟨hu_cont, hu_sol, hu_ext⟩ := (isDirichletViscositySolution_iff s Ω f u).mp hu
  obtain ⟨hu_sub, _⟩ := (isViscositySolution_iff s Ω f u).mp hu_sol
  obtain ⟨μ₁, hμ₁, m, hm, hisaacs⟩ :=
    exists_collar_isaacsOp_domainDist_rpow_le hΩ hs₀ hs₁ hα₀ hαs
  obtain ⟨μ₂, hμ₂, _, hcd2_raw, _, _⟩ := PDE.exists_collar_c2_infDist_compl_of_isC2Domain hΩ
  set μ : ℝ := min μ₁ μ₂
  have hμ : 0 < μ := lt_min hμ₁ hμ₂
  set Ω_μ : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Ω | domainDist Ω x < μ}
  have hΩ_μ_open : IsOpen Ω_μ := isOpen_domainDist_collar hΩ.isOpen μ
  let d_α : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ domainDist Ω z ^ α
  have hdα_cd2 : ContDiffOn ℝ 2 d_α Ω_μ :=
    contDiffOn_two_domainDist_rpow hΩ hcd2_raw (min_le_right _ _)
  have hu_bdd := hu.isBounded_range hΩ.isBounded
  obtain ⟨B, _, hB⟩ := exists_abs_le_of_isBounded_range hu_bdd
  have hμα_pos : 0 < μ ^ α := Real.rpow_pos_of_pos hμ α
  have hmμ_pos : 0 < m * μ ^ (α - 2 * s) := mul_pos hm (Real.rpow_pos_of_pos hμ _)
  set C : ℝ := max 1 (max (B / μ ^ α) ((F + 1) / (m * μ ^ (α - 2 * s))))
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ C * d_α z
  have hv_far : ∀ x ∈ Ω, μ ≤ domainDist Ω x → u x ≤ v x := fun x _ hxμ ↦ by
    have hBC : B ≤ C * μ ^ α :=
      (div_le_iff₀ hμα_pos).mp ((le_max_left _ _).trans (le_max_right _ _))
    calc u x ≤ |u x| := le_abs_self _
      _ ≤ B := hB x
      _ ≤ C * μ ^ α := hBC
      _ ≤ C * domainDist Ω x ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hμ.le hxμ hα₀.le) hC_pos.le
  refine ⟨C, hC_pos, fun x₁ hx₁ ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hv_cont : Continuous v := continuous_const.mul (continuous_domainDist_rpow Ω hα₀.le)
  obtain ⟨x₀, _hx₀_cl, hx₀_max⟩ := hΩ.isCompact_closure.exists_isMaxOn
    ⟨x₁, subset_closure hx₁⟩ (hu_cont.sub hv_cont).continuousOn
  have hpos_max : 0 < u x₀ - v x₀ :=
    (sub_pos.mpr hgt).trans_le (hx₀_max (subset_closure hx₁))
  have hx₀_Ω : x₀ ∈ Ω := by
    by_contra hx₀_not
    have h0 : u x₀ - v x₀ = 0 := by
      dsimp only [v, d_α]
      rw [hu_ext x₀ hx₀_not, domainDist_rpow_eq_zero_of_notMem hα₀ hx₀_not, mul_zero, sub_self]
    linarith
  have hx₀_μ : domainDist Ω x₀ < μ := by
    by_contra hge
    linarith [hv_far x₀ hx₀_Ω (not_lt.mp hge)]
  have hx₀_mem : x₀ ∈ Ω_μ := ⟨hx₀_Ω, hx₀_μ⟩
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ v z + (u x₀ - v x₀)
  have hφ_touch : ∀ z, u z ≤ φ z := fun z ↦ by
    dsimp only [φ]
    by_cases hz : z ∈ closure Ω
    · linarith [show u z - v z ≤ u x₀ - v x₀ from hx₀_max hz]
    · have hz_not : z ∉ Ω := fun h ↦ hz (subset_closure h)
      have hv0 : v z = 0 := by
        dsimp only [v, d_α]
        rw [domainDist_rpow_eq_zero_of_notMem hα₀ hz_not, mul_zero]
      linarith [hu_ext z hz_not, hv0]
  have hφ_bdd : Bornology.IsBounded (Set.range φ) := by
    obtain ⟨D, _, hD⟩ :=
      exists_abs_le_of_isBounded_range (isBounded_range_domainDist_rpow hΩ.isBounded hα₀)
    refine (Metric.isBounded_closedBall (x := (0 : ℝ))
      (r := C * D + |u x₀ - v x₀|)).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    dsimp only [φ, v]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_pos hC_pos]; exact mul_le_mul_of_nonneg_left (hD z) hC_pos.le) le_rfl)
  have hsub_ineq := hu_sub.le_isaacsOp_of_global_touch (φ := φ) hs₀ hs₁ hu_bdd hx₀_Ω
    (hv_cont.add continuous_const).measurable hφ_bdd hΩ_μ_open hx₀_mem
    ((contDiffOn_const.mul hdα_cd2).add contDiffOn_const) (by dsimp only [φ]; ring) hφ_touch
  rw [show isaacsOp s φ x₀ = isaacsOp s v x₀ from isaacsOp_add_const s (u x₀ - v x₀) v x₀,
    isaacsOp_const_mul s hC_pos.le] at hsub_ineq
  have hd_pos : 0 < domainDist Ω x₀ := domainDist_pos_of_mem hΩ.isC1Domain hx₀_Ω
  have hpow_ge : μ ^ (α - 2 * s) ≤ domainDist Ω x₀ ^ (α - 2 * s) :=
    Real.rpow_le_rpow_of_nonpos hd_pos hx₀_μ.le (by linarith)
  have hFC : F + 1 ≤ C * (m * μ ^ (α - 2 * s)) :=
    (div_le_iff₀ hmμ_pos).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hop_le : C * isaacsOp s d_α x₀ ≤ -(F + 1) := by
    have h1 := mul_le_mul_of_nonneg_left
      (hisaacs x₀ hx₀_Ω (hx₀_μ.trans_le (min_le_left _ _))) hC_pos.le
    have h2 : C * (m * μ ^ (α - 2 * s)) ≤ C * (m * domainDist Ω x₀ ^ (α - 2 * s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ge hm.le) hC_pos.le
    linarith
  linarith [(abs_le.mp (hF x₀ hx₀_Ω)).1]

/-- Boundary power-distance estimate on `Ω` for a Dirichlet viscosity solution `u` of
$\mathcal{I} u = f$ in a bounded $C^2$ domain `Ω` with $u = 0$ outside `Ω` and
$f \in C(\Omega) \cap L^\infty(\Omega)$: for `0 < s < 1` and `0 < α < s`, there exists `C > 0`
such that `|u x| ≤ C * domainDist Ω x ^ α` for all `x ∈ Ω`. -/
theorem exists_abs_le_mul_domainDist_rpow {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω)
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict Ω))
    (hu : IsDirichletViscositySolution s Ω f u) :
    ∃ C > 0, ∀ x ∈ Ω, |u x| ≤ C * domainDist Ω x ^ α := by
  obtain ⟨F, _, hF⟩ := exists_bound_of_continuousOn_of_memLp_top hΩ.isOpen hf_cont hf_bdd
  obtain ⟨C₁, hC₁, hup⟩ := exists_upper_le_mul_domainDist_rpow hΩ hs₀ hs₁ hα₀ hαs hF hu
  obtain ⟨C₂, _, hlow⟩ := exists_upper_le_mul_domainDist_rpow hΩ hs₀ hs₁ hα₀ hαs
    (f := -f) (fun x hx ↦ by simp only [Pi.neg_apply, abs_neg]; exact hF x hx) hu.neg
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := hlow x hx
    simp only [Pi.neg_apply] at h1
    have h2 : C₂ * domainDist Ω x ^ α ≤ max C₁ C₂ * domainDist Ω x ^ α :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (domainDist_nonneg Ω x) _)
    linarith
  · exact (hup x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (domainDist_nonneg Ω x) _))

/-- Global power-distance estimate on $\mathbb{R}^N$ for a Dirichlet viscosity solution `u` of
$\mathcal{I} u = f$ in a bounded $C^2$ domain `Ω` with $u = 0$ outside `Ω` and
$f \in C(\Omega) \cap L^\infty(\Omega)$: for `0 < s < 1` and `0 < α < s`, there exists `C > 0`
such that `|u x| ≤ C * domainDist Ω x ^ α` for every `x : EuclideanSpace ℝ (Fin N)`. -/
theorem exists_global_abs_le_mul_domainDist_rpow {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω)
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict Ω))
    (hu : IsDirichletViscositySolution s Ω f u) :
    ∃ C > 0, ∀ x, |u x| ≤ C * domainDist Ω x ^ α := by
  obtain ⟨C, hC, hΩ_est⟩ := exists_abs_le_mul_domainDist_rpow hΩ hs₀ hs₁ hα₀ hαs hf_cont hf_bdd hu
  obtain ⟨_, _, hu_ext⟩ := (isDirichletViscositySolution_iff s Ω f u).mp hu
  refine ⟨C, hC, fun x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · exact hΩ_est x hx
  · rw [hu_ext x hx, domainDist_rpow_eq_zero_of_notMem hα₀ hx, abs_zero, mul_zero]

end GlobalBarrierEstimate

end Papers.arxiv_2310_11111
