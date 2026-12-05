module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "The existence of
   ground state solutions for nonlinear p-Laplacian equations on lattice graphs",
   arXiv:2310.08119, https://arxiv.org/abs/2310.08119v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08119.SpherePalaisSmale

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence of Ground State Solutions and Main Theorem

This module proves the main result of Hua and Xu (arXiv:2310.08119, Theorem 1): under
assumptions `(A₁)`--`(A₅)` for `1 < p < ∞`, the Nehari infimum `c = inf_{u ∈ N} Φ(u)` is strictly
positive and attained, and every minimizer on the Nehari manifold `N` is a ground state, weak, and
pointwise solution of `-Δ_p u + V(x)|u|^{p-2}u = f(x, u)` on `ℤ^N`. It also establishes the
weak-versus-pointwise solution equivalence in `E` and provides a concrete non-degenerate witness on
`ℤ^2` with `p = 3` and a non-constant `2`-periodic potential.

## Main declarations

* `energyDeriv_deltaE`, `energyDeriv_eq_zero_of_forall_deltaE`,
  `isWeakSolution_iff_isPointwiseSolution`: evaluation against vertex deltas `δ_x` and
  equivalence between weak and pointwise solutions in `E`.
* `nonempty_energySpace_sphere`, `nonempty_nehariManifold`,
  `exists_sphere_barrier_energyFunctional`,
  `nehariInfimum_pos`, `bddBelow_energyFunctional_nehariManifold`: nonemptiness of `S` and `N`,
  sphere barrier at small norm `α`, and strict positivity `0 < c`.
* `fderiv_eq_zero_of_mem_nehariManifold_eq_inf`, `exists_palaisSmaleSeq_spherePsi`,
  `exists_palaisSmaleSeqAt_nehariInfimum`, `weak_limit_attains_nehariInfimum`: Ekeland
  Palais--Smale sequence on `S` and discrete Fatou weak-limit attainment.
* `theorem_1`: main existence and ground-state characterization theorem.
* `groundState_witness_z2_p3`: concrete non-degenerate intended-domain witness on `ℤ^2` with
  `T = 2`, `p = 3`, and non-constant `2`-periodic potential.

## Source correspondence

Corresponds to `p-laplacian.tex`:
* Section 1, Theorem `\label{thm1}` (lines 228--231): `theorem_1`.
* Section 2, Definition & Lemma (lines 293--305): `isWeakSolution_iff_isPointwiseSolution`.
* Section 4, Proof of Theorem `\label{thm1}` (lines 690--788):
  `exists_sphere_barrier_energyFunctional`, `nehariInfimum_pos`,
  `fderiv_eq_zero_of_mem_nehariManifold_eq_inf`, `exists_palaisSmaleSeq_spherePsi`,
  `exists_palaisSmaleSeqAt_nehariInfimum`, `weak_limit_attains_nehariInfimum`, `theorem_1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2310_08119

section WeakPointwiseAndBarrier

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Pairing `energyDeriv` against a vertex delta `deltaE ... x` yields the discrete equation
residual `-Δ_p u(x) + V(x)|u(x)|^{p-2}u(x) - f(x, u(x))`. -/
theorem energyDeriv_deltaE (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    energyDeriv hp₁ hV_lb hA1 hA3 u (deltaE N V p hp hV x) =
      -pLaplacian N p u x + V x * signedRpow p (u x) - f x (u x) := by
  classical
  let δ : LatticeVertex N →₀ ℝ := Finsupp.single x 1
  have hδ_eq : ∀ y : LatticeVertex N, deltaE N V p hp hV x y = δ y := fun y ↦ by
    rw [deltaE_apply]; simp [δ, Finsupp.single_apply, eq_comm]
  have hedge : (1 / 2 : ℝ) * ∑' e : LatticeEdge N, signedRpow p (u e.1.2 - u e.1.1) *
      (deltaE N V p hp hV x e.1.2 - deltaE N V p hp hV x e.1.1) = -pLaplacian N p u x := by
    rw [tsum_congr fun e ↦ by rw [signedRpow_def, hδ_eq e.1.2, hδ_eq e.1.1],
      integration_by_parts u δ]
    exact (tsum_eq_single x fun y hy ↦ by
      rw [show δ y = 0 from Finsupp.single_eq_of_ne hy, mul_zero]).trans (by simp [δ])
  have hvert : (∑' y : LatticeVertex N, V y * signedRpow p (u y) * deltaE N V p hp hV x y) =
      V x * signedRpow p (u x) :=
    (tsum_eq_single x fun y hy ↦ by simp [deltaE_apply, hy]).trans (by simp [deltaE_apply])
  have hpot : (∑' y : LatticeVertex N, f y (u y) * deltaE N V p hp hV x y) = f x (u x) :=
    (tsum_eq_single x fun y hy ↦ by simp [deltaE_apply, hy]).trans (by simp [deltaE_apply])
  rw [energyDeriv_apply, hedge, hvert, hpot]

/-- If `energyDeriv ... u` vanishes on every vertex delta `deltaE ... x`, then `energyDeriv ... u`
vanishes identically on `E`. -/
theorem energyDeriv_eq_zero_of_forall_deltaE (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) {u : EnergySpace N V p hp hV}
    (hdelta : ∀ x : LatticeVertex N, energyDeriv hp₁ hV_lb hA1 hA3 u (deltaE N V p hp hV x) = 0) :
    energyDeriv hp₁ hV_lb hA1 hA3 u = 0 := by
  ext v
  obtain ⟨V₁, hV₁, hVb⟩ := hV_lb
  have hsum := hasSum_deltaE hV₁ hVb v
  have hL : HasSum (fun x : LatticeVertex N ↦
      energyDeriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u (v x • deltaE N V p hp hV x))
      (energyDeriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u v) :=
    hsum.map (energyDeriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u).toLinearMap.toAddMonoidHom
      (energyDeriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u).continuous
  have h0 : HasSum (fun x : LatticeVertex N ↦
      energyDeriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u (v x • deltaE N V p hp hV x)) 0 := by
    convert (hasSum_zero : HasSum (fun _ : LatticeVertex N ↦ (0 : ℝ)) 0) using 1
    ext x; rw [map_smul, smul_eq_mul, hdelta x, mul_zero]
  exact hL.unique h0

/-- In `E` under `(A₁)`, `(A₃)`, and a uniform positive lower bound on `V`, weak solutions and
pointwise solutions coincide. -/
theorem isWeakSolution_iff_isPointwiseSolution (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (u : EnergySpace N V p hp hV) :
    IsWeakSolution f u ↔ IsPointwiseSolution V p f u := by
  refine ⟨fun hu ↦ isPointwiseSolution_of_isWeakSolution hu, fun hu ↦ ?_⟩
  rw [isWeakSolution_iff_energyDeriv_eq_zero hp₁ hV_lb hA1 hA3 u]
  exact energyDeriv_eq_zero_of_forall_deltaE hp₁ hV_lb hA1 hA3 fun x ↦ by
    rw [energyDeriv_deltaE, (isPointwiseSolution_def V p f u).mp hu x, sub_self]

/-- The unit sphere `Metric.sphere 0 1` in `EnergySpace N V p hp hV` is nonempty for all `N`. -/
theorem nonempty_energySpace_sphere :
    Nonempty (Metric.sphere (0 : EnergySpace N V p hp hV) 1) := by
  let e₀ := deltaE N V p hp hV 0
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : EnergySpace N V p hp hV ↦ u 0) h0
    simp [e₀] at h1
  exact ⟨⟨‖e₀‖⁻¹ • e₀, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]⟩⟩

/-- Under `(A₁)` and `(A₃)`--`(A₅)` and a uniform positive lower bound on `V`, the Nehari manifold
of `energyFunctional f` is nonempty. -/
theorem nonempty_nehariManifold (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) :
    (TauCeti.nehariManifold
      (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)).Nonempty :=
  let ⟨w, hw⟩ := nonempty_energySpace_sphere (N := N) (V := V) (p := p) (hp := hp) (hV := hV)
  ⟨hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w,
    hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero hw)⟩

/-- Sphere barrier at small norm: there exist `α > 0` and `β > 0` such that `β ≤ Φ(u)` for every
`u ∈ E` with `‖u‖ = α`. -/
theorem exists_sphere_barrier_energyFunctional (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∀ u : EnergySpace N V p hp hV,
      ‖u‖ = α → β ≤ energyFunctional f u := by
  obtain ⟨V₁, hV₁, hVb⟩ := hV_lb
  obtain ⟨q, hq, heps⟩ := lemma_epsilon hp₁ hA1 hA3
  obtain ⟨C, hC, hbound⟩ := heps (V₁ / 2) (half_pos hV₁)
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq0 : 0 < q := hp0.trans hq
  have hqp : 0 < q - p := sub_pos.mpr hq
  let K : ℝ := (C / q) * V₁ ^ (-(q / p))
  have hK : 0 < K := by positivity
  let α : ℝ := (1 / (4 * p * K)) ^ (1 / (q - p))
  have hα : 0 < α := by positivity
  refine ⟨α, hα, (1 / (4 * p)) * α ^ p, by positivity, fun u hu ↦ ?_⟩
  have hsum_ant := summable_antideriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u
  have hmem_p := memℓp_energySpace hp₁ hV₁ hVb u
  have hsum_p : Summable (fun x : LatticeVertex N ↦ |u x| ^ p) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem_p.summable ((ENNReal.toReal_ofReal hp0.le).symm ▸ hp0)
  have hsum_q : Summable (fun x : LatticeVertex N ↦ |u x| ^ q) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      (lp_embedding hp hq.le hmem_p).1.summable ((ENNReal.toReal_ofReal hq0.le).symm ▸ hq0)
  have htsum_abs : |potentialEnergy f u| ≤
      ∑' x : LatticeVertex N, (((V₁ / 2) / p) * |u x| ^ p + (C / q) * |u x| ^ q) := by
    rw [potentialEnergy_def, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum_ant.norm).trans (hsum_ant.norm.tsum_le_tsum
      (fun x ↦ by simpa [Real.norm_eq_abs] using (antideriv_abs_le_of_growth hp₁ hq hC.le
        ((assumptionA1_def N p f).mp hA1).1 hbound x (u x)).1)
      ((hsum_p.mul_left _).add (hsum_q.mul_left _)))
  rw [(hsum_p.mul_left ((V₁ / 2) / p)).tsum_add (hsum_q.mul_left (C / q)),
    tsum_mul_left, tsum_mul_left] at htsum_abs
  have hp_le := tsum_abs_rpow_le_energy hp₁ le_rfl hV₁ hVb u
  rw [div_self hp0.ne', Real.rpow_neg_one] at hp_le
  have hq_le := tsum_abs_rpow_le_energy hp₁ hq.le hV₁ hVb u
  have hpot_le : potentialEnergy f u ≤ (1 / (2 * p)) * α ^ p + K * α ^ q := by
    refine (le_abs_self _).trans (htsum_abs.trans ?_)
    calc ((V₁ / 2) / p) * ∑' x, |u x| ^ p + (C / q) * ∑' x, |u x| ^ q
        ≤ ((V₁ / 2) / p) * (V₁⁻¹ * ‖u‖ ^ p) + (C / q) * (V₁ ^ (-(q / p)) * ‖u‖ ^ q) := by
            gcongr
      _ = (1 / (2 * p)) * α ^ p + K * α ^ q := by
            dsimp [K]; rw [hu]; field_simp [hp0.ne', hV₁.ne', hq0.ne']
  have hα_qp : K * α ^ (q - p) = 1 / (4 * p) := by
    have hpow : α ^ (q - p) = 1 / (4 * p * K) := by
      dsimp [α]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqp.ne', Real.rpow_one]
    rw [hpow]; field_simp [hp0.ne', hK.ne']
  have hα_q : K * α ^ q = (1 / (4 * p)) * α ^ p := by
    calc K * α ^ q = K * (α ^ p * α ^ (q - p)) := by
          rw [← Real.rpow_add hα]; congr 2; ring
      _ = (K * α ^ (q - p)) * α ^ p := by ring
      _ = (1 / (4 * p)) * α ^ p := by rw [hα_qp]
  have hhalf : (1 / p) * α ^ p - ((1 / (2 * p)) * α ^ p + (1 / (4 * p)) * α ^ p) =
      (1 / (4 * p)) * α ^ p := by field_simp [hp0.ne']; ring
  rw [energyFunctional_def, kineticEnergy_def, hu]
  linarith [hpot_le, hα_q, hhalf]

/-- Positive lower bound `0 < c` for the Nehari infimum and boundedness below of `Φ` on `N`. -/
theorem nehariInfimum_pos_and_bddBelow (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) :
    let Φ := energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f
    0 < TauCeti.nehariInfimum Φ ∧ BddBelow (Φ '' TauCeti.nehariManifold Φ) := by
  obtain ⟨α, hα, β, hβ, hbar⟩ := exists_sphere_barrier_energyFunctional (hp := hp) (hV := hV)
    hp₁ hV_lb hA1 hA3
  have hne := nonempty_nehariManifold (hp := hp) (hV := hV) hp₁ hV_lb hA1 hA3 hA4 hA5
  have hlow : ∀ u : EnergySpace N V p hp hV,
      u ∈ TauCeti.nehariManifold (energyFunctional f) → β ≤ energyFunctional f u :=
    fun u hu ↦ by
      have hu_ne := (TauCeti.mem_nehariManifold_iff.mp hu).1
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let t : ℝ := α / ‖u‖
      have ht_pos : 0 < t := div_pos hα hu_pos
      have hnorm : ‖t • u‖ = α := by
        dsimp [t]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, div_mul_cancel₀ _ hu_pos.ne']
      have hs1 : rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 u = 1 :=
        rayScale_eq_of_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 zero_lt_one (by simpa using hu)
      calc β ≤ energyFunctional f (t • u) := hbar (t • u) hnorm
        _ = rayEnergy f u t := (rayEnergy_def f u t).symm
        _ ≤ rayEnergy f u (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 u) :=
            rayEnergy_le_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 u ht_pos.le
        _ = energyFunctional f u := by rw [hs1, rayEnergy_one]
  exact ⟨hβ.trans_le (TauCeti.le_nehariInfimum hne hlow),
    ⟨β, by rintro _ ⟨u, hu, rfl⟩; exact hlow u hu⟩⟩

/-- Strict positivity of the Nehari infimum `c > 0`. -/
theorem nehariInfimum_pos (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) :
    0 < TauCeti.nehariInfimum
      (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) :=
  (nehariInfimum_pos_and_bddBelow hp₁ hV_lb hA1 hA3 hA4 hA5).1

/-- Boundedness below of `Φ '' N`. -/
theorem bddBelow_energyFunctional_nehariManifold (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) :
    BddBelow (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f ''
      TauCeti.nehariManifold
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)) :=
  (nehariInfimum_pos_and_bddBelow hp₁ hV_lb hA1 hA3 hA4 hA5).2

end WeakPointwiseAndBarrier

section EkelandAndPalaisSmale

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Any minimizer of `Φ` on the Nehari manifold `N` is a critical point of `Φ` in `E`. -/
theorem fderiv_eq_zero_of_mem_nehariManifold_eq_inf (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) {u : EnergySpace N V p hp hV}
    (hu_mem : u ∈ TauCeti.nehariManifold (energyFunctional f))
    (hu_eq : energyFunctional f u =
      TauCeti.nehariInfimum
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)) :
    fderiv ℝ (energyFunctional f) u = 0 := by
  let w : Metric.sphere (0 : EnergySpace N V p hp hV) 1 :=
    (nehariHomeo hp₁ hV_lb hA1 hA3 hA4 hA5).symm ⟨u, hu_mem⟩
  have hw_proj : hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1 = u :=
    (nehariHomeo_apply hp₁ hV_lb hA1 hA3 hA4 hA5 w).symm.trans
      (congrArg Subtype.val ((nehariHomeo hp₁ hV_lb hA1 hA3 hA4 hA5).apply_symm_apply ⟨u, hu_mem⟩))
  have hbdd := bddBelow_energyFunctional_nehariManifold (hp := hp) (hV := hV)
    hp₁ hV_lb hA1 hA3 hA4 hA5
  have hmin : IsLocalMin (fun z : tangentSpace hp₁ w.1 ↦
      spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (sphereChartInvFun hp₁ w z)) 0 :=
    Eventually.of_forall fun z ↦ by
      dsimp only
      rw [sphereChartInvFun_zero, spherePsi_def, hatPsi_def, hw_proj, hu_eq, spherePsi_def,
        hatPsi_def]
      exact TauCeti.nehariInfimum_le hbdd (hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4
        hA5 (sphere_ne_zero (sphereChartInvFun hp₁ w z).2))
  have hderiv0 : spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w = 0 :=
    hmin.hasFDerivAt_eq_zero
      (hasFDerivAt_spherePsi_comp_invFun hp₁ hV_lb hA1 hA3 hA4 hA5 w)
  rw [← hw_proj]
  exact (spherePsiDeriv_eq_zero_iff_fderiv_eq_zero hp₁ hV_lb hA1 hA3 hA4 hA5 w).mp hderiv0

private lemma dist_sphereChartInvFun_le (hp₁ : 1 < p)
    (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) (z : tangentSpace hp₁ w.1)
    {t : ℝ} (ht : |t| * ‖z‖ ≤ 1 / 2) :
    dist (sphereChartInvFun hp₁ w (t • z)) w ≤ 4 * |t| * ‖z‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, coe_sphereChartInvFun]
  have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  let r : ℝ := ‖w.1 + (t • z).1‖
  have htri : |r - 1| ≤ |t| * ‖z‖ := by
    have h1 := abs_norm_sub_norm_le (w.1 + (t • z).1) w.1
    rw [hw1, add_sub_cancel_left] at h1
    simpa [r, norm_smul, Real.norm_eq_abs] using h1
  have hr_ge : (1 / 2 : ℝ) ≤ r := by linarith [(abs_le.mp htri).1]
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_ge
  have hsplit : r⁻¹ • (w.1 + (t • z).1) - w.1 = ((1 - r) / r) • w.1 + r⁻¹ • (t • z).1 := by
    rw [div_eq_mul_inv, sub_mul, mul_inv_cancel₀ hr_pos.ne', one_mul, sub_smul, one_smul,
      smul_add]; abel
  change ‖r⁻¹ • (w.1 + (t • z).1) - w.1‖ ≤ 4 * |t| * ‖z‖
  rw [hsplit]
  have h1 : ‖((1 - r) / r) • w.1‖ ≤ 2 * (|t| * ‖z‖) := by
    rw [norm_smul, Real.norm_eq_abs, hw1, mul_one, abs_div, abs_of_pos hr_pos, abs_sub_comm]
    calc |r - 1| / r ≤ (|t| * ‖z‖) / (1 / 2) := div_le_div₀ (by positivity) htri (by norm_num) hr_ge
      _ = 2 * (|t| * ‖z‖) := by ring
  have h2 : ‖r⁻¹ • (t • z).1‖ ≤ 2 * (|t| * ‖z‖) := by
    have htz : ‖(t • z).1‖ = |t| * ‖z‖ := by
      change ‖t • z.1‖ = _; rw [norm_smul, Real.norm_eq_abs]; rfl
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, htz]
    calc r⁻¹ * (|t| * ‖z‖) ≤ (1 / 2)⁻¹ * (|t| * ‖z‖) :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ hr_pos (by norm_num)).mpr hr_ge) (by positivity)
      _ = 2 * (|t| * ‖z‖) := by norm_num
  linarith [norm_add_le (((1 - r) / r) • w.1) (r⁻¹ • (t • z).1)]

private lemma spherePsiDeriv_le_of_ekeland (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) {w : Metric.sphere (0 : EnergySpace N V p hp hV) 1} {η : ℝ}
    (hη : 0 < η) (hek : ∀ y : Metric.sphere (0 : EnergySpace N V p hp hV) 1,
      spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 w ≤
        spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 y + η * dist y w) :
    ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ ≤ 4 * η := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hdir : ∀ v : tangentSpace hp₁ w.1,
      -(4 * η * ‖v‖) ≤ spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w v := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let g : ℝ → ℝ := fun t ↦ spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5
        (sphereChartInvFun hp₁ w (t • v))
      have hderiv : HasDerivAt g (spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w v) 0 := by
        have hray : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
          simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
        have hfd : HasFDerivAt (fun z : tangentSpace hp₁ w.1 ↦
            spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (sphereChartInvFun hp₁ w z))
            (spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w) ((0 : ℝ) • v) := by
          simpa only [zero_smul] using
            hasFDerivAt_spherePsi_comp_invFun hp₁ hV_lb hA1 hA3 hA4 hA5 w
        exact hfd.comp_hasDerivAt 0 hray
      have hslop : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0)
          (𝓝 (spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w v)) := by
        have h0 := hderiv.tendsto_slope_zero.mono_left
          (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Set.Ioi 0) ↦ ne_of_gt (Set.mem_Ioi.mp hx))
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp [g, smul_eq_mul, div_eq_inv_mul]
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, -(4 * η * ‖v‖) ≤ (g t - g 0) / t := by
        have hmem : Ioo (0 : ℝ) ((2 * ‖v‖)⁻¹) ∈ 𝓝[>] 0 :=
          Ioo_mem_nhdsGT (inv_pos.mpr (by positivity))
        filter_upwards [hmem] with t ⟨ht_pos, ht_lt⟩
        have ht_bound : |t| * ‖v‖ ≤ 1 / 2 := by
          rw [abs_of_pos ht_pos]
          exact (mul_le_mul_of_nonneg_right ht_lt.le (norm_nonneg v)).trans_eq (by
            field_simp [hv_pos.ne'])
        have hek_t := hek (sphereChartInvFun hp₁ w (t • v))
        have hdist := dist_sphereChartInvFun_le hp₁ w v ht_bound
        rw [abs_of_pos ht_pos] at hdist
        have hg0 : g 0 = spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 w := by
          dsimp [g]; rw [zero_smul, sphereChartInvFun_zero]
        rw [hg0, le_div_iff₀ ht_pos]
        nlinarith [mul_le_mul_of_nonneg_left hdist hη.le]
      exact ge_of_tendsto hslop hev
  rw [Real.norm_eq_abs, abs_le]
  have h1 := hdir z
  have h2 := hdir (-z)
  rw [map_neg, norm_neg] at h2
  exact ⟨by linarith, by linarith⟩

/-- Existence of a minimizing Palais--Smale sequence `{w_n} ⊂ S` for `Ψ` at the Nehari infimum
`c` via Ekeland's variational principle. -/
theorem exists_palaisSmaleSeq_spherePsi {T : ℕ} (hp₁ : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA2 : AssumptionA2 N T V f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) :
    let Φ := energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f
    let hV_lb := exists_lb_of_assumptionA2 hA2
    ∃ w : ℕ → Metric.sphere (0 : EnergySpace N V p hp hV) 1,
      Tendsto (fun n ↦ spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w n)) atTop
        (𝓝 (TauCeti.nehariInfimum Φ)) ∧
      Tendsto (fun n ↦ ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 (w n)‖) atTop (𝓝 0) := by
  let hV_lb := exists_lb_of_assumptionA2 hA2
  let Ψ := spherePsi (hp := hp) (hV := hV) hp₁ hV_lb hA1 hA3 hA4 hA5
  let Φ := energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f
  let c := TauCeti.nehariInfimum Φ
  have : Nonempty (Metric.sphere (0 : EnergySpace N V p hp hV) 1) := nonempty_energySpace_sphere
  have : CompleteSpace (Metric.sphere (0 : EnergySpace N V p hp hV) 1) :=
    Metric.isClosed_sphere.completeSpace_coe
  have hΨ_eq : Ψ = fun w ↦ hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w.1 :=
    funext (spherePsi_def hp₁ hV_lb hA1 hA3 hA4 hA5)
  have hcont : Continuous Ψ := by
    rw [hΨ_eq]
    exact (contDiffOn_hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5).continuousOn.comp_continuous
      continuous_subtype_val fun w ↦ sphere_ne_zero w.2
  have hrange : Set.range Ψ = Φ '' TauCeti.nehariManifold Φ := by
    rw [← hatPsi_image_sphere_eq hp₁ hV_lb hA1 hA3 hA4 hA5, hΨ_eq]
    ext y; constructor
    · rintro ⟨w, rfl⟩; exact ⟨w.1, w.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  have hbdd : BddBelow (Set.range Ψ) := by
    rw [hrange]; exact bddBelow_energyFunctional_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5
  have hinf : (⨅ y, Ψ y) = c := by
    rw [iInf, hrange, ← TauCeti.nehariInfimum_def]
  have hex : ∀ n : ℕ, ∃ w : Metric.sphere (0 : EnergySpace N V p hp hV) 1,
      Ψ w ≤ c + ((n : ℝ) + 1)⁻¹ ^ 2 ∧
      ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ ≤ 4 * ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    let η : ℝ := ((n : ℝ) + 1)⁻¹
    have hη : 0 < η := by positivity
    let ε : ℝ := η ^ 2
    have hε : 0 < ε := sq_pos_of_pos hη
    obtain ⟨w₀, hw₀, _⟩ := TauCeti.exists_isApproxMin hbdd hε
    obtain ⟨w, hw_le, _, hstrict⟩ :=
      TauCeti.ekeland_sqrt hcont.lowerSemicontinuous hbdd hε hw₀
    have hsqrt : √ε = η := Real.sqrt_sq hη.le
    have hw_bound : Ψ w ≤ c + ε := hw_le.trans (by simpa [hinf] using hw₀)
    have hderiv_le := spherePsiDeriv_le_of_ekeland hp₁ hV_lb hA1 hA3 hA4 hA5 hη fun y ↦ by
      rcases eq_or_ne y w with rfl | hyw
      · rw [dist_self, mul_zero, add_zero]
      · exact hsqrt ▸ (hstrict y hyw).le
    exact ⟨w, hw_bound, hderiv_le⟩
  choose w hw_val hw_deriv using hex
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨w, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (hinv_zero.pow 2))
    (fun n ↦ show c ≤ Ψ (w n) by rw [← hinf]; exact ciInf_le hbdd (w n)) hw_val,
    squeeze_zero (fun n ↦ norm_nonneg (spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 (w n)))
      hw_deriv (by simpa using hinv_zero.const_mul 4)⟩

/-- Existence of a minimizing Palais--Smale sequence `{u_n} ⊂ N` for `Φ` at level `c`. -/
theorem exists_palaisSmaleSeqAt_nehariInfimum {T : ℕ} (hp₁ : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA2 : AssumptionA2 N T V f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) :
    let Φ := energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f
    ∃ u : ℕ → EnergySpace N V p hp hV,
      (∀ n, u n ∈ TauCeti.nehariManifold Φ) ∧
      TauCeti.IsPalaisSmaleSeqAt Φ (TauCeti.nehariInfimum Φ) u := by
  let hV_lb := exists_lb_of_assumptionA2 hA2
  obtain ⟨w, hw_val, hw_ps⟩ := exists_palaisSmaleSeq_spherePsi (hp := hp) (hV := hV)
    hp₁ hA1 hA2 hA3 hA4 hA5
  refine ⟨fun n ↦ hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 (w n).1, fun n ↦
    hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero (w n).2),
    (isPalaisSmaleSeqAt_spherePsi_iff_nehari hp₁ hA1 hA2 hA3 hA4 hA5 _ w).mp ⟨hw_val, hw_ps⟩⟩

end EkelandAndPalaisSmale

section WeakLimitAndMainTheorem

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

private lemma continuous_antideriv {x : LatticeVertex N} {f : LatticeVertex N → ℝ → ℝ}
    (hcont : Continuous (f x)) : Continuous (antideriv f x) := by
  rw [show antideriv f x = fun u ↦ ∫ s in (0 : ℝ)..u, f x s from funext (antideriv_def f x)]
  exact continuous_iff_continuousAt.mpr fun u ↦
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt).continuousAt

/-- If a Palais--Smale sequence `{v_n} ⊂ N` at level `c` converges pointwise to `v ∈ E`, then
`Φ'(v) = 0`, and if `v ≠ 0`, then `v ∈ N` and `Φ(v) = c`. -/
theorem weak_limit_attains_nehariInfimum (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) {v : ℕ → EnergySpace N V p hp hV} {v_lim : EnergySpace N V p hp hV}
    (hv_neh : ∀ n, v n ∈ TauCeti.nehariManifold (energyFunctional f))
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional f)
      (TauCeti.nehariInfimum
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)) v)
    (hv_pt : ∀ x : LatticeVertex N, Tendsto (fun n ↦ v n x) atTop (𝓝 (v_lim x))) :
    fderiv ℝ (energyFunctional f) v_lim = 0 ∧
      (v_lim ≠ 0 → v_lim ∈ TauCeti.nehariManifold (energyFunctional f) ∧
        energyFunctional f v_lim = TauCeti.nehariInfimum
          (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)) := by
  let c := TauCeti.nehariInfimum
    (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)
  have hf_cont : ∀ x : LatticeVertex N, Continuous (f x) := ((assumptionA1_def N p f).mp hA1).1
  have hderiv0 : energyDeriv hp₁ hV_lb hA1 hA3 v_lim = 0 := by
    refine energyDeriv_eq_zero_of_forall_deltaE hp₁ hV_lb hA1 hA3 fun x₀ ↦ ?_
    have hcont_x₀ : Continuous (fun u : LatticeVertex N → ℝ ↦
        -pLaplacian N p u x₀ + V x₀ * signedRpow p (u x₀) - f x₀ (u x₀)) := by
      have hsr := continuous_signedRpow hp₁
      have hplap : Continuous (fun u : LatticeVertex N → ℝ ↦ pLaplacian N p u x₀) := by
        simp_rw [pLaplacian_def, ← signedRpow_def]
        exact continuous_finsetSum _ fun y _ ↦
          hsr.comp ((continuous_apply y).sub (continuous_apply x₀))
      exact (hplap.neg.add (continuous_const.mul (hsr.comp (continuous_apply x₀)))).sub
        ((hf_cont x₀).comp (continuous_apply x₀))
    have htend_val : Tendsto (fun n ↦ energyDeriv hp₁ hV_lb hA1 hA3 (v n) (deltaE N V p hp hV x₀))
        atTop (𝓝 (energyDeriv hp₁ hV_lb hA1 hA3 v_lim (deltaE N V p hp hV x₀))) := by
      simp_rw [energyDeriv_deltaE]
      exact hcont_x₀.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hv_pt)
    have htend_zero : Tendsto (fun n ↦ energyDeriv hp₁ hV_lb hA1 hA3 (v n) (deltaE N V p hp hV x₀))
        atTop (𝓝 0) := by
      let d₀ : ℝ := ‖deltaE N V p hp hV x₀‖
      have hlim : Tendsto (fun n ↦ ‖fderiv ℝ (energyFunctional f) (v n)‖ * d₀) atTop (𝓝 0) := by
        simpa only [zero_mul] using Tendsto.mul_const d₀ hps.tendsto_norm_fderiv
      refine squeeze_zero_norm (fun n ↦ ?_) hlim
      rw [← fderiv_energyFunctional hp₁ hV_lb hA1 hA3 (v n)]
      exact (fderiv ℝ (energyFunctional f) (v n)).le_opNorm (deltaE N V p hp hV x₀)
    exact tendsto_nhds_unique htend_val htend_zero
  have hfd0 : fderiv ℝ (energyFunctional f) v_lim = 0 := by
    rw [fderiv_energyFunctional hp₁ hV_lb hA1 hA3]; exact hderiv0
  refine ⟨hfd0, fun hv_ne ↦ ?_⟩
  have hv_mem : v_lim ∈ TauCeti.nehariManifold (energyFunctional f) :=
    TauCeti.mem_nehariManifold_of_fderiv_eq_zero hv_ne hfd0
  refine ⟨hv_mem, le_antisymm ?_ (TauCeti.nehariInfimum_le
    (bddBelow_energyFunctional_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5) hv_mem)⟩
  let g : LatticeVertex N → ℝ → ℝ := fun x s ↦ (1 / p) * f x s * s - antideriv f x s
  have hg_nn : ∀ x s, 0 ≤ g x s := fun x s ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [g]
    · exact sub_nonneg.mpr (lemma_f_antideriv hp₁ hA3 hA4 hs x).2.le
  have hg_sum : Summable (fun x : LatticeVertex N ↦ g x (v_lim x)) := by
    simpa [g, mul_assoc] using
      ((summable_f_mul hp₁ hV_lb hA1 hA3 v_lim v_lim).mul_left (1 / p)).sub
        (summable_antideriv hp₁ hV_lb hA1 hA3 v_lim)
  have hfin_le : ∀ s : Finset (LatticeVertex N), ∑ x ∈ s, g x (v_lim x) ≤ c := fun s ↦ by
    have hcont_s : Continuous (fun u : LatticeVertex N → ℝ ↦ ∑ x ∈ s, g x (u x)) :=
      continuous_finsetSum s fun x _ ↦
        (((continuous_const.mul ((hf_cont x).comp (continuous_apply x))).mul
          (continuous_apply x)).sub ((continuous_antideriv (hf_cont x)).comp (continuous_apply x)))
    have hlim_s : Tendsto (fun n ↦ ∑ x ∈ s, g x (v n x)) atTop (𝓝 (∑ x ∈ s, g x (v_lim x))) :=
      hcont_s.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hv_pt)
    have hle_n : ∀ n, ∑ x ∈ s, g x (v n x) ≤ energyFunctional f (v n) := fun n ↦ by
      have hg_sum_n : Summable (fun x : LatticeVertex N ↦ g x (v n x)) := by
        simpa [g, mul_assoc] using
          ((summable_f_mul hp₁ hV_lb hA1 hA3 (v n) (v n)).mul_left (1 / p)).sub
            (summable_antideriv hp₁ hV_lb hA1 hA3 (v n))
      have hid := energyFunctional_sub_one_div_mul_deriv hp₁ hV_lb hA1 hA3 (v n)
      have hnv : energyDeriv hp₁ hV_lb hA1 hA3 (v n) (v n) = 0 := by
        simpa [fderiv_energyFunctional hp₁ hV_lb hA1 hA3] using
          (TauCeti.mem_nehariManifold_iff.mp (hv_neh n)).2
      rw [hnv, mul_zero, sub_zero] at hid
      exact (hg_sum_n.sum_le_tsum s fun x _ ↦ hg_nn x (v n x)).trans hid.symm.le
    exact le_of_tendsto_of_tendsto hlim_s hps.tendsto_apply (Eventually.of_forall hle_n)
  have htsum_le : ∑' x : LatticeVertex N, g x (v_lim x) ≤ c :=
    le_of_tendsto hg_sum.hasSum (Eventually.of_forall hfin_le)
  have hid_lim := energyFunctional_sub_one_div_mul_deriv hp₁ hV_lb hA1 hA3 v_lim
  rw [hderiv0, zero_apply, mul_zero, sub_zero] at hid_lim
  exact hid_lim.trans_le htsum_le

private lemma not_tendsto_lq_zero_of_ps_nehari (hp₁ : 1 < p)
    {V₁ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    {q : ℝ} (hq : p < q)
    (hq_spec : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (x : LatticeVertex N) (s : ℝ),
      |f x s| ≤ ε * |s| ^ (p - 1) + C * |s| ^ (q - 1))
    {u : ℕ → EnergySpace N V p hp hV}
    (hu_neh : ∀ n, u n ∈ TauCeti.nehariManifold (energyFunctional f))
    {δ : ℝ} (hδ : 0 < δ) (hu_lb : ∀ n, δ ≤ ‖u n‖) :
    ¬ Tendsto (fun n ↦ ‖(⟨⇑(u n), (lp_embedding hp hq.le
      (memℓp_energySpace hp₁ hV₁ hVb (u n))).1⟩ : lpReal (LatticeVertex N) q)‖) atTop (𝓝 0) := by
  intro hzero
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq0 : 0 < q := hp0.trans hq
  obtain ⟨C, hC, hbound⟩ := hq_spec (V₁ / 2) (half_pos hV₁)
  let uq : ℕ → lpReal (LatticeVertex N) q := fun n ↦
    ⟨⇑(u n), (lp_embedding hp hq.le (memℓp_energySpace hp₁ hV₁ hVb (u n))).1⟩
  have hnorm_le : ∀ n, (1 / 2 : ℝ) * ‖u n‖ ^ p ≤ C * ‖uq n‖ ^ q := fun n ↦ by
    have heq : ‖u n‖ ^ p = ∑' x : LatticeVertex N, f x (u n x) * u n x :=
      ((mem_nehariManifold_energyFunctional_iff hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 (u n)).mp
        (hu_neh n)).2
    have hmem_p := memℓp_energySpace hp₁ hV₁ hVb (u n)
    have hsum_p : Summable (fun x : LatticeVertex N ↦ |u n x| ^ p) := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
        hmem_p.summable ((ENNReal.toReal_ofReal hp0.le).symm ▸ hp0)
    have hsum_q : Summable (fun x : LatticeVertex N ↦ |u n x| ^ q) := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
        (uq n).2.summable ((ENNReal.toReal_ofReal hq0.le).symm ▸ hq0)
    have hpt : ∀ x : LatticeVertex N, f x (u n x) * u n x ≤
        (V₁ / 2) * |u n x| ^ p + C * |u n x| ^ q := fun x ↦ by
      rcases eq_or_ne (u n x) 0 with h0 | hnx
      · simp [h0, f_zero_eq_zero_of_A1_A3 hp₁ hA1 hA3 x, Real.zero_rpow hp0.ne',
          Real.zero_rpow hq0.ne']
      · have haw : 0 < |u n x| := abs_pos.mpr hnx
        have h1 : |u n x| ^ (p - 1) * |u n x| = |u n x| ^ p := by
          calc |u n x| ^ (p - 1) * |u n x| = |u n x| ^ (p - 1) * |u n x| ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = |u n x| ^ ((p - 1) + 1) := (Real.rpow_add haw _ _).symm
            _ = |u n x| ^ p := by ring_nf
        have h2 : |u n x| ^ (q - 1) * |u n x| = |u n x| ^ q := by
          calc |u n x| ^ (q - 1) * |u n x| = |u n x| ^ (q - 1) * |u n x| ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = |u n x| ^ ((q - 1) + 1) := (Real.rpow_add haw _ _).symm
            _ = |u n x| ^ q := by ring_nf
        calc f x (u n x) * u n x ≤ |f x (u n x) * u n x| := le_abs_self _
          _ = |f x (u n x)| * |u n x| := abs_mul _ _
          _ ≤ ((V₁ / 2) * |u n x| ^ (p - 1) + C * |u n x| ^ (q - 1)) * |u n x| :=
              mul_le_mul_of_nonneg_right (hbound x (u n x)) (abs_nonneg _)
          _ = (V₁ / 2) * |u n x| ^ p + C * |u n x| ^ q := by rw [add_mul, mul_assoc, h1,
              mul_assoc, h2]
    have htsum : ‖u n‖ ^ p ≤ (V₁ / 2) * ∑' x, |u n x| ^ p + C * ‖uq n‖ ^ q := by
      rw [heq]
      have hts := (summable_f_mul hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 (u n) (u n)).tsum_le_tsum hpt
        ((hsum_p.mul_left _).add (hsum_q.mul_left _))
      rwa [(hsum_p.mul_left _).tsum_add (hsum_q.mul_left _), tsum_mul_left, tsum_mul_left,
        ← lpReal_rpow_eq_tsum hq0 (u n) (uq n).2] at hts
    have hp_le := tsum_abs_rpow_le_energy hp₁ le_rfl hV₁ hVb (u n)
    rw [div_self hp0.ne', Real.rpow_neg_one] at hp_le
    have hhalf : (V₁ / 2) * ∑' x, |u n x| ^ p ≤ (1 / 2 : ℝ) * ‖u n‖ ^ p := by
      calc (V₁ / 2) * ∑' x, |u n x| ^ p ≤ (V₁ / 2) * (V₁⁻¹ * ‖u n‖ ^ p) :=
            mul_le_mul_of_nonneg_left hp_le (by positivity)
        _ = (1 / 2 : ℝ) * ‖u n‖ ^ p := by field_simp [hV₁.ne']
    linarith
  have hlim0 : Tendsto (fun n ↦ C * ‖uq n‖ ^ q) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hq0.ne'] using (hzero.rpow_const (Or.inr hq0.le)).const_mul C
  obtain ⟨n, hn⟩ := (hlim0.eventually (Iio_mem_nhds (by positivity :
    0 < (1 / 2 : ℝ) * δ ^ p))).exists
  have hdp : (1 / 2 : ℝ) * δ ^ p ≤ (1 / 2 : ℝ) * ‖u n‖ ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le (hu_lb n) hp0.le) (by norm_num)
  linarith [hnorm_le n]

private lemma exists_nonzero_shift_of_ps_nehari {T : ℕ} (hp₁ : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA2 : AssumptionA2 N T V f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    {u : ℕ → EnergySpace N V p hp hV}
    (hu_neh : ∀ n, u n ∈ TauCeti.nehariManifold (energyFunctional f))
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional f)
      (TauCeti.nehariInfimum
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)) u)
    {δ d : ℝ} (hδ : 0 < δ) (hu_lb : ∀ n, δ ≤ ‖u n‖) (hu_ub : ∀ n, ‖u n‖ ≤ d) :
    ∃ u_lim : EnergySpace N V p hp hV, u_lim ≠ 0 ∧
      u_lim ∈ TauCeti.nehariManifold (energyFunctional f) ∧
      energyFunctional f u_lim = TauCeti.nehariInfimum
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) ∧
      fderiv ℝ (energyFunctional f) u_lim = 0 := by
  obtain ⟨V₁, V₂, hV₁, hVb⟩ := exists_bounds_of_assumptionA2 hA2
  obtain ⟨hT, hperV, hperf, _⟩ := (assumptionA2_def N T V f).mp hA2
  have hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x := ⟨V₁, hV₁, fun x ↦ (hVb x).1⟩
  obtain ⟨q, hq, hq_spec⟩ := lemma_epsilon hp₁ hA1 hA3
  have hnot_q := not_tendsto_lq_zero_of_ps_nehari hp₁ hV₁ (fun x ↦ (hVb x).1) hA1 hA3 hq hq_spec
    hu_neh hδ hu_lb
  rw [Metric.tendsto_atTop] at hnot_q; push Not at hnot_q
  obtain ⟨β, hβ, hfreq⟩ := hnot_q
  obtain ⟨σ₁, hσ₁_mono, hσ₁_ge⟩ := extraction_forall_of_frequently
    (fun _ : ℕ ↦ (frequently_atTop.mpr hfreq).mono fun _ h ↦ by
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (lp.norm_nonneg' _)] using h)
  have hp0 : 0 < p := zero_lt_one.trans hp₁; have hq0 : 0 < q := hp0.trans hq
  have hqp : 0 < q - p := sub_pos.mpr hq
  have hd_pos : 0 < d := hδ.trans_le (hu_lb 0 |>.trans (hu_ub 0))
  let up_bd : ℝ := V₁ ^ (-(1 / p)) * d; have hup_bd : 0 < up_bd := by positivity
  let γ : ℝ := (β / up_bd ^ (p / q)) ^ (q / (q - p)); have hγ : 0 < γ := by positivity
  have hz_ex : ∀ k, ∃ z : LatticeVertex N, γ / 2 ≤ |u (σ₁ k) z| := fun k ↦ by
    let w := u (σ₁ k); have hmem_p := memℓp_energySpace hp₁ hV₁ (fun x ↦ (hVb x).1) w
    let wp : lpReal (LatticeVertex N) p := ⟨⇑w, hmem_p⟩
    let winf : lp (fun _ : LatticeVertex N ↦ ℝ) ∞ := ⟨⇑w, (lp_embedding hp hq.le hmem_p).2.1⟩
    have hwp_le : ‖wp‖ ≤ up_bd := by
      have h1 := tsum_abs_rpow_le_energy hp₁ le_rfl hV₁ (fun x ↦ (hVb x).1) w
      rw [← lpReal_rpow_eq_tsum hp0 w hmem_p, div_self hp0.ne', Real.rpow_neg_one] at h1
      have h2 := (Real.rpow_le_rpow_iff (lp.norm_nonneg' wp) hup_bd.le hp0).mp (by
        calc ‖wp‖ ^ p ≤ V₁⁻¹ * ‖w‖ ^ p := h1
          _ ≤ V₁⁻¹ * d ^ p := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) (hu_ub (σ₁ k)) hp0.le) (by positivity)
          _ = up_bd ^ p := by
              dsimp [up_bd]; rw [Real.mul_rpow (Real.rpow_nonneg hV₁.le _) hd_pos.le,
                ← Real.rpow_mul hV₁.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one])
      exact h2
    have hpow_le : β ≤ ‖winf‖ ^ ((q - p) / q) * up_bd ^ (p / q) :=
      (hσ₁_ge k).trans ((lp_interpolation_rpow hp hq wp).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (lp.norm_nonneg' wp) hwp_le (div_nonneg hp0.le hq0.le))
        (Real.rpow_nonneg (lp.norm_nonneg' winf) _)))
    have hrpow := Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ (Real.rpow_pos_of_pos hup_bd _)).mpr hpow_le) (div_nonneg hq0.le hqp.le)
    rw [← Real.rpow_mul (lp.norm_nonneg' winf),
      show ((q - p) / q) * (q / (q - p)) = 1 by field_simp [hq0.ne', hqp.ne'],
      Real.rpow_one] at hrpow
    by_contra! hall
    have hle : ‖winf‖ ≤ γ / 2 := lp.norm_le_of_forall_le (half_pos hγ).le fun y ↦ (hall y).le
    linarith
  choose z hz_ge using hz_ex
  choose m hm_omega using fun k ↦ exists_shift_mem_periodicOmega hT (z k)
  let r : ℕ → LatticeVertex N := fun k ↦ z k - (T : ℤ) • m k
  have : Finite (periodicOmega N T) := (finite_periodicOmega N T).to_subtype
  obtain ⟨⟨x₀, _⟩, hx₀_inf⟩ := Finite.exists_infinite_fiber
    (fun k : ℕ ↦ (⟨r k, hm_omega k⟩ : periodicOmega N T))
  obtain ⟨τ, hτ_mono, hτ_eq⟩ := extraction_forall_of_frequently (fun _ : ℕ ↦
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp (by
      simpa [Set.preimage, Subtype.ext_iff] using hx₀_inf)))
  let u_tilde : ℕ → EnergySpace N V p hp hV := fun j ↦ shiftEnergy hperV (m (τ j)) (u (σ₁ (τ j)))
  have hu_tilde_neh : ∀ j, u_tilde j ∈ TauCeti.nehariManifold (energyFunctional f) := fun j ↦ by
    rw [mem_nehariManifold_energyFunctional_iff hp₁ hV_lb hA1 hA3]
    have h0 := (mem_nehariManifold_energyFunctional_iff hp₁ hV_lb hA1 hA3 _).mp (hu_neh (σ₁ (τ j)))
    refine ⟨fun h0' ↦ h0.1 ((shiftEnergy hperV _).map_eq_zero_iff.mp h0'), ?_⟩
    have hed := energyDeriv_shift hp₁ hV_lb hperV hA1 hA3 hperf (m (τ j))
      (u (σ₁ (τ j))) (u (σ₁ (τ j)))
    have hed0 : energyDeriv hp₁ hV_lb hA1 hA3 (u (σ₁ (τ j))) (u (σ₁ (τ j))) = 0 := by
      rw [energyDeriv_self, sub_eq_zero]; exact h0.2
    rwa [hed0, energyDeriv_self, sub_eq_zero] at hed
  have hps_tilde : TauCeti.IsPalaisSmaleSeqAt (energyFunctional f)
      (TauCeti.nehariInfimum
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)) u_tilde := by
    have hsub := hps.comp_strictMono (hσ₁_mono.comp hτ_mono)
    rw [TauCeti.isPalaisSmaleSeqAt_iff] at hsub ⊢
    refine ⟨?_, ?_⟩
    · refine hsub.1.congr fun j ↦ ?_
      exact (energyFunctional_shift hperV hperf (m (τ j)) (u (σ₁ (τ j)))).symm
    · refine hsub.2.congr fun j ↦ ?_
      dsimp [u_tilde]
      rw [fderiv_energyFunctional hp₁ hV_lb hA1 hA3, fderiv_energyFunctional hp₁ hV_lb hA1 hA3,
        norm_energyDeriv_shift hp₁ hV_lb hperV hA1 hA3 hperf]
  obtain ⟨u_lim, σ₂, hσ₂_mono, _, hu_pt⟩ := energySpace_weak_subseq hp₁ hV₁ hVb
    (u := u_tilde) ⟨d, fun j ↦ by
      dsimp [u_tilde]; rw [LinearIsometryEquiv.norm_map]; exact hu_ub (σ₁ (τ j))⟩
  have hx₀_ge : γ / 2 ≤ |u_lim x₀| := ge_of_tendsto (hu_pt x₀).abs
    (Eventually.of_forall fun k ↦ by
      have hge := hz_ge (τ (σ₂ k))
      have hr_eq : r (τ (σ₂ k)) = x₀ := hτ_eq (σ₂ k)
      dsimp [u_tilde]; rw [shiftEnergy_apply, ← hr_eq]
      simpa [r, sub_add_cancel] using hge)
  have hu_lim_ne : u_lim ≠ 0 := fun h0 ↦ by
    have : |u_lim x₀| = 0 := by simp [h0]
    linarith [half_pos hγ]
  obtain ⟨hfd, himp⟩ := weak_limit_attains_nehariInfimum hp₁ hV_lb hA1 hA3 hA4 hA5
    (fun k ↦ hu_tilde_neh (σ₂ k)) (hps_tilde.comp_strictMono hσ₂_mono) hu_pt
  obtain ⟨hmem, hval⟩ := himp hu_lim_ne
  exact ⟨u_lim, hu_lim_ne, hmem, hval, hfd⟩

/-- Existence and ground-state characterization on `ℤ^N` for `1 < p < ∞`: under structural
assumptions `(A₁)`--`(A₅)` for `V` and `f`, the Nehari infimum `c = inf_{u ∈ N} Φ(u)` is
strictly positive and attained on `N`, and every `u ∈ N` with `Φ(u) = c` is a ground state,
weak, and pointwise solution of `-Δ_p u + V(x)|u|^{p-2}u = f(x, u)`. -/
theorem theorem_1 {N T : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} (hp₁ : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA2 : AssumptionA2 N T V f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) :
    let Φ := energyFunctional (N := N) (V := V) (p := p) (hp := hp₁.le)
      (hV := ((assumptionA2_def N T V f).mp hA2).2.2.2) f
    0 < TauCeti.nehariInfimum Φ ∧
      (∃ u ∈ TauCeti.nehariManifold Φ, Φ u = TauCeti.nehariInfimum Φ) ∧
      ∀ u ∈ TauCeti.nehariManifold Φ, Φ u = TauCeti.nehariInfimum Φ →
        IsGroundState f u ∧ IsWeakSolution f u ∧ IsPointwiseSolution V p f u := by
  let hp : 1 ≤ p := hp₁.le
  obtain ⟨hT, hperV, _, hV⟩ := (assumptionA2_def N T V f).mp hA2
  let hV_lb := exists_lb_of_assumptionA2 hA2
  have hc_pos := nehariInfimum_pos (hp := hp) (hV := hV) hp₁ hV_lb hA1 hA3 hA4 hA5
  have hchar : ∀ u ∈ TauCeti.nehariManifold
      (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f),
      energyFunctional f u = TauCeti.nehariInfimum
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) →
      IsGroundState f u ∧ IsWeakSolution f u ∧ IsPointwiseSolution V p f u :=
    fun u hu_mem hu_eq ↦ by
      have hfd := fderiv_eq_zero_of_mem_nehariManifold_eq_inf hp₁ hV_lb hA1 hA3 hA4 hA5 hu_mem hu_eq
      have hgs := isGroundState_of_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hu_mem hu_eq hfd
      have hwk := (isWeakSolution_iff_fderiv_eq_zero hp₁ hV_lb hA1 hA3 u).mpr hfd
      exact ⟨hgs, hwk, isPointwiseSolution_of_isWeakSolution hwk⟩
  obtain ⟨w, hw_val, hw_ps⟩ := exists_palaisSmaleSeq_spherePsi (hp := hp) (hV := hV)
    hp₁ hA1 hA2 hA3 hA4 hA5
  let u : ℕ → EnergySpace N V p hp hV := fun n ↦
    hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 (w n).1
  have hu_neh : ∀ n, u n ∈ TauCeti.nehariManifold (energyFunctional f) := fun n ↦
    hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero (w n).2)
  have hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional f) (TauCeti.nehariInfimum
      (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)) u :=
    (isPalaisSmaleSeqAt_spherePsi_iff_nehari hp₁ hA1 hA2 hA3 hA4 hA5 _ w).mp ⟨hw_val, hw_ps⟩
  obtain ⟨M, hM⟩ := hps.tendsto_apply.bddAbove_range
  obtain ⟨d, hd⟩ := bddAbove_norm_of_bddAbove_energyFunctional_nehariManifold hp₁ hA1 hA2 hA3 hA4
    hA5 hu_neh (fun n ↦ hM ⟨n, rfl⟩)
  obtain ⟨δ, hδ, hdelta⟩ := exists_pos_le_rayScale_sphere hp₁ hV_lb hA1 hA3 hA4 hA5
  have hu_lb : ∀ n, δ ≤ ‖u n‖ := fun n ↦ by
    dsimp [u]; rw [norm_hatNehariProj, mem_sphere_zero_iff_norm.mp (w n).2, mul_one]
    exact hdelta (w n).1 (w n).2
  obtain ⟨u_lim, σ, _, _, hu_pt⟩ := energySpace_weak_subseq_of_isTPeriodic hp₁ hT hperV ⟨d, hd⟩
  have hex_att : ∃ u ∈ TauCeti.nehariManifold
      (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f),
      energyFunctional f u = TauCeti.nehariInfimum
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) := by
    by_cases hzero : u_lim = 0
    · obtain ⟨u_tilde, _, hmem, hval, _⟩ := exists_nonzero_shift_of_ps_nehari hp₁ hA1 hA2 hA3 hA4
        hA5 hu_neh hps hδ hu_lb hd
      exact ⟨u_tilde, hmem, hval⟩
    · obtain ⟨_, himp⟩ := weak_limit_attains_nehariInfimum hp₁ hV_lb hA1 hA3 hA4 hA5
        (fun k ↦ hu_neh (σ k)) (hps.comp_strictMono ‹StrictMono σ›) hu_pt
      exact ⟨u_lim, (himp hzero).1, (himp hzero).2⟩
  exact ⟨hc_pos, hex_att, hchar⟩

end WeakLimitAndMainTheorem

section IntendedDomainWitness

/-- Non-constant $2$-periodic potential `V(x) = 2 + [x₀ even]` on `ℤ^2`. -/
def witnessPotentialZ2 (x : LatticeVertex 2) : ℝ :=
  2 + if x 0 % 2 = 0 then 1 else 0

/-- Cubic nonlinearity `f(x, u) = V(x) u^3` for the `p = 3` witness on `ℤ^2`. -/
def witnessNonlinearityZ2 (x : LatticeVertex 2) (u : ℝ) : ℝ :=
  witnessPotentialZ2 x * u ^ 3

/-- Intended-domain non-vacuity witness: on the infinite-dimensional lattice `ℤ^2` (`N = 2`),
with non-constant `2`-periodic potential `witnessPotentialZ2` (`V(0) = 3 ≠ 2 = V(e₀)`),
exponent `p = 3 ≠ 2`, and `f(x, u) = V(x) u^3`, assumptions `(A₁)`--`(A₅)` all hold and
`theorem_1` yields a nontrivial ground state solution. -/
theorem groundState_witness_z2_p3 :
    let V := witnessPotentialZ2
    let f := witnessNonlinearityZ2
    V 0 ≠ V (basisVec 0) ∧
      AssumptionA1 2 3 f ∧ AssumptionA2 2 2 V f ∧ AssumptionA3 2 3 f ∧
      AssumptionA4 2 3 f ∧ AssumptionA5 2 3 f ∧
      ∃ u : EnergySpace 2 V 3 (by norm_num) (fun x ↦ by dsimp [V, witnessPotentialZ2]; split_ifs <;>
        norm_num),
        u ≠ 0 ∧ IsGroundState f u ∧ IsPointwiseSolution V 3 f u := by
  have hp₁ : (1 : ℝ) < 3 := by norm_num
  have hV_bounds : ∀ x : LatticeVertex 2,
      (2 : ℝ) ≤ witnessPotentialZ2 x ∧ witnessPotentialZ2 x ≤ 3 := fun x ↦ by
    dsimp [witnessPotentialZ2]; split_ifs <;> norm_num
  have hV_pos : ∀ x : LatticeVertex 2, 0 < witnessPotentialZ2 x := fun x ↦
    lt_of_lt_of_le (by norm_num) (hV_bounds x).1
  have hdiff : witnessPotentialZ2 0 ≠ witnessPotentialZ2 (basisVec 0) := by
    have h0 : witnessPotentialZ2 0 = 3 := by norm_num [witnessPotentialZ2]
    have h1 : witnessPotentialZ2 (basisVec 0) = 2 := by
      simp [witnessPotentialZ2]
    rw [h0, h1]; norm_num
  have hA1 : AssumptionA1 2 3 witnessNonlinearityZ2 := (assumptionA1_def 2 3 _).mpr <| by
    refine ⟨fun x ↦ continuous_const.mul (continuous_pow 3), 3, by norm_num, 4, by norm_num,
      fun x u ↦ ?_⟩
    have huv : |witnessPotentialZ2 x * u ^ 3| ≤ 3 * |u| ^ 3 := by
      rw [abs_mul, abs_of_pos (hV_pos x), abs_pow]
      exact mul_le_mul_of_nonneg_right (hV_bounds x).2 (by positivity)
    have hrpow : |u| ^ (3 : ℕ) = |u| ^ ((4 : ℝ) - 1) := by
      rw [show ((4 : ℝ) - 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [witnessNonlinearityZ2, ← hrpow]
    linarith [huv]
  have hperV : IsTPeriodic 2 2 witnessPotentialZ2 := (isTPeriodic_def 2 2 _).mpr fun x i ↦ by
    have hmod : (x + ((2 : ℕ) : ℤ) • basisVec i) 0 % 2 = x 0 % 2 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        Int.add_mul_emod_self_left (x 0) 2 (basisVec i 0)
    simp only [witnessPotentialZ2, hmod]
  have hA2 : AssumptionA2 2 2 witnessPotentialZ2 witnessNonlinearityZ2 :=
    (assumptionA2_def 2 2 _ _).mpr
      ⟨by norm_num, hperV, fun u ↦ (isTPeriodic_def 2 2 _).mpr fun x i ↦ by
        dsimp [witnessNonlinearityZ2]
        exact congrArg (· * u ^ 3) ((isTPeriodic_def 2 2 _).mp hperV x i), hV_pos⟩
  have hA3 : AssumptionA3 2 3 witnessNonlinearityZ2 :=
    (assumptionA3_def 2 3 _).mpr fun ε hε ↦ by
      refine ⟨ε / 3, by positivity, fun x u _ hu ↦ ?_⟩
      rw [witnessNonlinearityZ2, abs_mul, abs_of_pos (hV_pos x), abs_pow]
      have h1 : witnessPotentialZ2 x * |u| ^ 3 = (witnessPotentialZ2 x * |u|) * |u| ^ 2 := by ring
      have h2 : witnessPotentialZ2 x * |u| ≤ 3 * (ε / 3) :=
        mul_le_mul (hV_bounds x).2 hu.le (abs_nonneg u) (by norm_num)
      have h3 : (|u| : ℝ) ^ (2 : ℕ) = |u| ^ ((3 : ℝ) - 1) := by
        rw [show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1, ← h3]
      calc (witnessPotentialZ2 x * |u|) * |u| ^ 2 ≤ (3 * (ε / 3)) * |u| ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε * |u| ^ 2 := by ring
  have hA4 : AssumptionA4 2 3 witnessNonlinearityZ2 := (assumptionA4_def 2 3 _).mpr fun x ↦ by
    have hEq : ∀ u : ℝ, u ≠ 0 →
        witnessNonlinearityZ2 x u / |u| ^ ((3 : ℝ) - 1) = witnessPotentialZ2 x * u := fun u hu ↦ by
      have h31 : ((3 : ℝ) - 1) = (2 : ℕ) := by norm_num
      rw [witnessNonlinearityZ2, h31, Real.rpow_natCast, sq_abs]
      field_simp [hu]
    refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · dsimp only; rw [hEq a (ne_of_lt ha), hEq b (ne_of_lt hb)]
      exact mul_lt_mul_of_pos_left hab (hV_pos x)
    · dsimp only; rw [hEq a (ne_of_gt ha), hEq b (ne_of_gt hb)]
      exact mul_lt_mul_of_pos_left hab (hV_pos x)
  have hA5 : AssumptionA5 2 3 witnessNonlinearityZ2 := (assumptionA5_def 2 3 _).mpr fun M ↦ by
    refine ⟨max (2 * M) 1, lt_max_of_lt_right zero_lt_one, fun x u hu ↦ ?_⟩
    have hau : 1 ≤ |u| := (le_max_right (2 * M) 1).trans hu
    have hant : antideriv witnessNonlinearityZ2 x u = witnessPotentialZ2 x * (u ^ 4 / 4) := by
      rw [antideriv_def]
      simp_rw [witnessNonlinearityZ2, intervalIntegral.integral_const_mul, integral_pow]
      ring
    have hdiv : antideriv witnessNonlinearityZ2 x u / |u| ^ (3 : ℝ) =
        (witnessPotentialZ2 x / 4) * |u| := by
      have h4 : u ^ 4 = |u| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hant, h4, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have hu0 : |u| ≠ 0 := by linarith
      field_simp [hu0]
    rw [hdiv]
    calc M = (2 / 4 : ℝ) * (2 * M) := by ring
      _ ≤ (2 / 4 : ℝ) * |u| :=
          mul_le_mul_of_nonneg_left ((le_max_left (2 * M) 1).trans hu) (by norm_num)
      _ ≤ (witnessPotentialZ2 x / 4) * |u| :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hV_bounds x).1 (by norm_num)) (by positivity)
  obtain ⟨_, ⟨u, hu_mem, hu_val⟩, hchar⟩ := theorem_1 hp₁ hA1 hA2 hA3 hA4 hA5
  obtain ⟨hgs, _, hpt⟩ := hchar u hu_mem hu_val
  exact ⟨hdiff, hA1, hA2, hA3, hA4, hA5, u, hgs.ne_zero, hgs, hpt⟩

end IntendedDomainWitness

end Papers.arxiv_2310_08119
