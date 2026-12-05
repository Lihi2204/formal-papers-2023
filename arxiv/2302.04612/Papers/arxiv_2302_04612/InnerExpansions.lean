module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import PaperLib.Analysis.PDE.PhaseField.OptimalProfile
public import PaperLib.Analysis.PDE.PhaseField.TubularCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Formal Asymptotic Expansions and Leading-Order Inner Analysis for Cell Blebbing

Outer and inner asymptotic expansion framework, parallel-surface curvature expansions, repaired
auxiliary phase-field expansions with concrete 3D counterexamples, outer phase-field
identification, leading-order inner velocity/pressure elimination and constancy, optimal-profile
uniqueness from the sixth-order profile ODE, and leading-order linker species elimination for
Nöldner–Burger–Garcke (`arXiv:2302.04612v1`).

## Main declarations

* Expansions & scale separation: `HasOuterExpansion`, `HasInnerExpansion` (with `_def`/`_iff`),
  `HasOuterExpansion.of_le`, `HasOuterExpansion.tendsto_zero_coeff`,
  `HasOuterExpansion.toHasInnerExpansion`, `outerExpansion_coeff_unique`,
  `innerExpansion_coeff_unique`, `innerExpansion_coeff_eq_zero_of_isBigO`.
* Parallel curvatures: `lemma_parallel_curvatures`.
* Auxiliary phase-field expansions & counterexamples: `pfGradNorm_sub_normalDeriv_isBigO`,
  `pfGradNorm_expansion`, `doubleWell_inner_expansion`, `glEnergyDensity_inner_expansion`,
  `pfGradNorm_inv_expansion`, `pfMeanCurv_inner_expansion`,
  `erratum_doubleWell_sq_coeff_counterexample`,
  `erratum_glEnergyDensity_cross_coeff_counterexample`,
  `erratum_invGradNorm_sign_counterexample`, `erratum_pfMeanCurv_sign_counterexample`.
* Outer expansion: `outerPhaseField_sq_eq_one`, `outerPhaseField_eq_pm_one_of_energy_bound`,
  `outerPhaseField_eq_init_of_continuous`.
* Inner velocity & pressure: `innerVelocity_eq_zero_of_second_deriv_eq_zero`,
  `innerVelocity_pressure_step_with_forcing`, `innerVelocity_pressure_step_eq_zero`,
  `inner_momentum_neg_order_induction`, `innerVelocity_zero_const_and_no_jump`,
  `outerVelocity_no_jump`.
* Optimal profile & species: `innerAllenCahnResidual`, `innerWillmoreProfileOp`,
  `innerPhaseField_fourth_order_eq_zero`, `innerPhaseField_zero_eq_optimalProfile`,
  `innerSpecies_zero_deriv_eq_zero`, `innerSpecies_neg_order_eq_zero`,
  `innerSpecies_neg_order_induction`.

## Source correspondence

Section 3 (excluding Sec. 3.8) of `main_arxive.tex`
(`arXiv:2302.04612v1`):
- Sec. 3.1 (`\label{lemma:formal asymptotics:expansions}`, L1450–1549): `lemma_parallel_curvatures`.
- Sec. 3.2 (L1621–1712): `HasOuterExpansion`, `HasInnerExpansion`, uniqueness & scale separation.
- Sec. 3.2 (`\label{lemma:formal asymptotics:transformation diff op}`, L1715–1844): proved in
  `PaperLib.Analysis.PDE.PhaseField.TubularCalculus`.
- Sec. 3.2 (`helpful expansion one`, L1846–2137): `pfGradNorm_expansion`,
  `doubleWell_inner_expansion`, `glEnergyDensity_inner_expansion`, `pfGradNorm_inv_expansion`,
  `pfMeanCurv_inner_expansion`.
- Sec. 3.3 (L2171–2327): `outerPhaseField_sq_eq_one`,
  `outerPhaseField_eq_pm_one_of_energy_bound`, `outerPhaseField_eq_init_of_continuous`.
- Sec. 3.4–3.5 (L2328–2597) & Sec. 3.9 (L4464–4643): velocity/pressure elimination, constancy,
  and `outerVelocity_no_jump`.
- Sec. 3.6 (L2598–2734): `innerPhaseField_fourth_order_eq_zero`,
  `innerPhaseField_zero_eq_optimalProfile`.
- Sec. 3.7 (L2735–2931): `innerSpecies_neg_order_eq_zero`, `innerSpecies_neg_order_induction`,
  `innerSpecies_zero_deriv_eq_zero`.

## Formalization notes

Five statement discrepancies in Section 3 of `arXiv:2302.04612v1`:
1. L1491 & L1529 write $\iota_{S,\varepsilon}(\pi_S(x))$ instead of $\iota_{S,\varepsilon}(x)$
   (setting $z = 0$); `lemma_parallel_curvatures` evaluates along $y + \varepsilon z \nabla d(y)$.
2. L1882 omits $1/2$ on $W''(\rho_0)\rho_1^2$ (`doubleWell_inner_expansion`,
   `erratum_doubleWell_sq_coeff_counterexample`).
3. L1902 & L1986 write $2\hat\rho_0'\hat\rho_1'$ instead of $\hat\rho_0'\hat\rho_1'$
   (`glEnergyDensity_inner_expansion`, `erratum_glEnergyDensity_cross_coeff_counterexample`).
4. L1923 writes $+\varepsilon^2 \hat\rho_1'/(\hat\rho_0')^2$ instead of minus (cf. proof L2007;
   `pfGradNorm_inv_expansion`, `erratum_invGradNorm_sign_counterexample`).
5. L1958 & L2106 write $+\hat\rho_1''$ instead of $-\hat\rho_1''$ (`pfMeanCurv_inner_expansion`,
   `erratum_pfMeanCurv_sign_counterexample`).
-/

@[expose] public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Asymptotic expansion predicates and scale separation -/

section AsymptoticExpansions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regular (outer) asymptotic expansion of `q : ℝ → E` to order `n` as `ε → 0⁺`:
`q ε = ∑ k ∈ Finset.range (n + 1), ε ^ k • coeff k + o(ε ^ n)`. -/
def HasOuterExpansion (q : ℝ → E) (coeff : ℕ → E) (n : ℕ) : Prop :=
  (fun ε : ℝ ↦ q ε - ∑ k ∈ Finset.range (n + 1), ε ^ k • coeff k) =o[𝓝[>] (0 : ℝ)]
    (fun ε : ℝ ↦ ε ^ n)
lemma hasOuterExpansion_def (q : ℝ → E) (coeff : ℕ → E) (n : ℕ) :
    HasOuterExpansion q coeff n = ((fun ε : ℝ ↦
      q ε - ∑ k ∈ Finset.range (n + 1), ε ^ k • coeff k) =o[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ n) := rfl
@[simp, grind =] lemma hasOuterExpansion_iff {q : ℝ → E} {coeff : ℕ → E} {n : ℕ} :
    HasOuterExpansion q coeff n ↔ ((fun ε : ℝ ↦
      q ε - ∑ k ∈ Finset.range (n + 1), ε ^ k • coeff k) =o[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ n) := Iff.rfl

/-- Laurent-type (inner) asymptotic expansion of `q : ℝ → E` from order `-N` to `n` as `ε → 0⁺`:
`q ε = ∑ k ∈ Finset.Icc (-N) n, ε ^ k • coeff k + o(ε ^ n)`. -/
def HasInnerExpansion (q : ℝ → E) (coeff : ℤ → E) (N n : ℕ) : Prop :=
  (fun ε : ℝ ↦ q ε - ∑ k ∈ Finset.Icc (-(N : ℤ)) (n : ℤ), (ε ^ k) • coeff k)
    =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ n)
lemma hasInnerExpansion_def (q : ℝ → E) (coeff : ℤ → E) (N n : ℕ) :
    HasInnerExpansion q coeff N n = ((fun ε : ℝ ↦
      q ε - ∑ k ∈ Finset.Icc (-(N : ℤ)) (n : ℤ), (ε ^ k) • coeff k) =o[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ n) := rfl
@[simp, grind =] lemma hasInnerExpansion_iff {q : ℝ → E} {coeff : ℤ → E} {N n : ℕ} :
    HasInnerExpansion q coeff N n ↔ ((fun ε : ℝ ↦
      q ε - ∑ k ∈ Finset.Icc (-(N : ℤ)) (n : ℤ), (ε ^ k) • coeff k) =o[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ n) := Iff.rfl

private lemma isLittleO_zpow_of_lt {a b : ℤ} (hab : a < b) :
    (fun ε : ℝ ↦ ε ^ b) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ a) := by
  set m : ℕ := (b - a).toNat
  have hm_pos : 0 < m := by omega
  have hm_eq : (m : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have htend : Tendsto (fun ε : ℝ ↦ ε ^ m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_pow hm_pos.ne'] using
      ((continuous_pow m).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [self_mem_nhdsWithin, htend.eventually (Metric.ball_mem_nhds (0 : ℝ) hc)] with
    ε hε hball
  have hpos : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hpos m)] at hball
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hpos b),
    abs_of_pos (zpow_pos hpos a),
    show ε ^ b = ε ^ m * ε ^ a by
      rw [mul_comm, ← zpow_natCast, ← zpow_add₀ hpos.ne', hm_eq, add_sub_cancel]]
  exact mul_le_mul_of_nonneg_right hball.le (zpow_pos hpos a).le

private lemma isLittleO_zpow_smul_of_lt {a b : ℤ} (hab : a < b) (v : E) :
    (fun ε : ℝ ↦ (ε ^ b) • v) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ a) := by
  have h1 := isLittleO_zpow_of_lt hab
  rw [Asymptotics.isLittleO_iff] at h1 ⊢; intro c hc
  by_cases hv : ‖v‖ = 0
  · filter_upwards with ε; rw [norm_smul, hv, mul_zero]; positivity
  · filter_upwards [h1 (div_pos hc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)))] with ε hε
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hε (norm_nonneg _)).trans_eq (by field_simp [hv])
private lemma isBigO_zpow_of_le {a b : ℤ} (hab : a ≤ b) :
    (fun ε : ℝ ↦ ε ^ b) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ a) :=
  (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ isBigO_refl _ _) fun h ↦ (isLittleO_zpow_of_lt h).isBigO
private lemma isBigO_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m) := by
  simpa only [zpow_natCast] using isBigO_zpow_of_le (Int.ofNat_le.mpr hmn)
private lemma eq_zero_of_zpow_smul_isLittleO {k : ℤ} {v : E}
    (h : (fun ε : ℝ ↦ (ε ^ k) • v) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ k)) : v = 0 := by
  by_contra hv
  obtain ⟨ε, hbound, hε⟩ := ((Asymptotics.isLittleO_iff.mp h (half_pos (norm_pos_iff.mpr hv))).and
    self_mem_nhdsWithin).exists
  have hzk : 0 < ε ^ k := zpow_pos hε k
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hzk, mul_comm (‖v‖ / 2)] at hbound
  linarith [le_of_mul_le_mul_left hbound hzk, norm_pos_iff.mpr hv]

private lemma laurent_sum_coeff_eq_zero {d : ℤ → E} {N n : ℕ} {M : ℤ} (hM : M ≤ n)
    (h : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ M →
      (fun ε : ℝ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (n : ℤ), (ε ^ j) • d j)
        =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ k)) :
    ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ M → d k = 0 := by
  have haux : ∀ i : ℕ, ∀ k : ℤ, k = -(N : ℤ) + i → k ≤ M → d k = 0 := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro k hk_eq hkM; have hk_lo : -(N : ℤ) ≤ k := by omega
      have hlt_zero : ∀ j ∈ Finset.Icc (-(N : ℤ)) (n : ℤ), j < k → d j = 0 := fun j hj hjk ↦
        ih (j - -(N : ℤ)).toNat (by have := (Finset.mem_Icc.mp hj).1; omega) j
          (by have := (Finset.mem_Icc.mp hj).1; omega) (by omega)
      set s := (Finset.Icc (-(N : ℤ)) (n : ℤ)).filter (fun j ↦ k < j)
      have htail : (fun ε : ℝ ↦ ∑ j ∈ s, (ε ^ j) • d j) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ k) :=
        (Asymptotics.IsLittleO.sum (A := fun j ε ↦ (ε ^ j) • d j)
          fun j hj ↦ isLittleO_zpow_smul_of_lt (Finset.mem_filter.mp hj).2 _).congr'
          (Eventually.of_forall fun ε ↦ Finset.sum_apply ε _ _) EventuallyEq.rfl
      refine eq_zero_of_zpow_smul_isLittleO (((h k hk_lo hkM).sub htail).congr'
        (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl)
      have hsum_eq : ∑ j ∈ Finset.Icc (-(N : ℤ)) (n : ℤ), (ε ^ j) • d j = (ε ^ k) • d k +
          ∑ j ∈ s, (ε ^ j) • d j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hk_lo, by omega⟩)]; congr 1
        refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hj).2.ne', (Finset.mem_filter.mp hj).1⟩) fun j hj hnot ↦ ?_).symm
        have hmem' := Finset.mem_erase.mp hj
        have hle : j ≤ k := by
          by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hmem'.2, hgt⟩)
        rw [hlt_zero j hmem'.2 (lt_of_le_of_ne hle hmem'.1), smul_zero]
      dsimp only; rw [hsum_eq, add_sub_cancel_right]
  intro k hk_lo hkM; exact haux (k - -(N : ℤ)).toNat k (by omega) hkM

/-- Truncation of an outer asymptotic expansion to any lower order `m ≤ n`. -/
theorem HasOuterExpansion.of_le {q : ℝ → E} {coeff : ℕ → E} {m n : ℕ}
    (h : HasOuterExpansion q coeff n) (hmn : m ≤ n) : HasOuterExpansion q coeff m := by
  rw [hasOuterExpansion_iff] at h ⊢
  set s := (Finset.range (n + 1)).filter (fun k ↦ m < k)
  have htail : (fun ε : ℝ ↦ ∑ k ∈ s, ε ^ k • coeff k) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m) :=
    (Asymptotics.IsLittleO.sum (A := fun k ε ↦ ε ^ k • coeff k) fun k hk ↦ by
      simpa only [zpow_natCast] using
        isLittleO_zpow_smul_of_lt (Int.ofNat_lt.mpr (Finset.mem_filter.mp hk).2) (coeff k)).congr'
      (Eventually.of_forall fun ε ↦ Finset.sum_apply ε _ _) EventuallyEq.rfl
  refine ((h.trans_isBigO (isBigO_pow_of_le hmn)).add htail).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  have hsplit : ∑ k ∈ Finset.range (n + 1), ε ^ k • coeff k =
      (∑ k ∈ Finset.range (m + 1), ε ^ k • coeff k) + ∑ k ∈ s, ε ^ k • coeff k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k ↦ k ≤ m)]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
        fun _ _ ↦ rfl)
      (Finset.sum_congr (by ext k; simp only [s, Finset.mem_filter, Finset.mem_range, not_le])
        fun _ _ ↦ rfl)
  dsimp only; rw [hsplit]; abel

/-- Any function admitting an outer asymptotic expansion converges to its `0`-th coefficient as
`ε → 0⁺`. -/
theorem HasOuterExpansion.tendsto_zero_coeff {q : ℝ → E} {coeff : ℕ → E} {n : ℕ}
    (h : HasOuterExpansion q coeff n) : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (coeff 0)) := by
  have h0' : (fun ε : ℝ ↦ q ε - coeff 0) =o[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa [hasOuterExpansion_iff, Finset.sum_range_one] using h.of_le (Nat.zero_le n)
  simpa using ((Asymptotics.isLittleO_one_iff ℝ).mp h0').add (tendsto_const_nhds (x := coeff 0))

/-- Every outer asymptotic expansion is an inner asymptotic expansion with `N = 0`. -/
theorem HasOuterExpansion.toHasInnerExpansion {q : ℝ → E} {coeff : ℕ → E} {n : ℕ}
    (h : HasOuterExpansion q coeff n) :
    HasInnerExpansion q (fun k : ℤ ↦ if 0 ≤ k then coeff k.toNat else 0) 0 n := by
  rw [hasOuterExpansion_iff] at h; rw [hasInnerExpansion_iff]
  refine h.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; congr 1; symm
  refine Finset.sum_bij (fun k _ ↦ k.toNat)
    (fun k hk ↦ by simp only [Finset.mem_Icc, Nat.cast_zero, neg_zero] at hk; simp; omega)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [Finset.mem_Icc, Nat.cast_zero, neg_zero] at hk₁ hk₂; omega)
    (fun m hm ↦ ⟨(m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩,
      by simp⟩)
    (fun k hk ↦ by
      have hk0 : 0 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [hk0, ← zpow_natCast, Int.toNat_of_nonneg hk0])

/-- Uniqueness of coefficients in an inner (Laurent) asymptotic expansion. -/
theorem innerExpansion_coeff_unique {q : ℝ → E} {c₁ c₂ : ℤ → E} {N n : ℕ}
    (h₁ : HasInnerExpansion q c₁ N n) (h₂ : HasInnerExpansion q c₂ N n)
    {k : ℤ} (hk₁ : -(N : ℤ) ≤ k) (hk₂ : k ≤ n) : c₁ k = c₂ k := by
  rw [hasInnerExpansion_iff] at h₁ h₂
  have hsub : (fun ε : ℝ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (n : ℤ), (ε ^ j) • (c₂ j - c₁ j))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ n) :=
    (h₁.sub h₂).congr' (Eventually.of_forall fun ε ↦ by
      dsimp only; rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm) EventuallyEq.rfl
  exact (sub_eq_zero.mp (laurent_sum_coeff_eq_zero (M := (n : ℤ)) le_rfl
    (fun j _ hj₂ ↦ hsub.trans_isBigO (by simpa [zpow_natCast] using isBigO_zpow_of_le hj₂))
    k hk₁ hk₂)).symm

/-- Uniqueness of coefficients in an outer asymptotic expansion. -/
theorem outerExpansion_coeff_unique {q : ℝ → E} {c₁ c₂ : ℕ → E} {n : ℕ}
    (h₁ : HasOuterExpansion q c₁ n) (h₂ : HasOuterExpansion q c₂ n)
    {k : ℕ} (hk : k ≤ n) : c₁ k = c₂ k := by
  simpa using innerExpansion_coeff_unique h₁.toHasInnerExpansion h₂.toHasInnerExpansion
    (k := (k : ℤ)) (by omega) (Int.ofNat_le.mpr hk)

/-- Scale-separation lemma: if `q` admits an inner expansion from `-N` to `n` and satisfies
`q(ε) = O(ε ^ m)` as `ε → 0⁺`, then every coefficient `coeff k` with `-N ≤ k ≤ n` and `k < m`
vanishes. -/
theorem innerExpansion_coeff_eq_zero_of_isBigO {q : ℝ → E} {coeff : ℤ → E} {N n : ℕ} {m : ℤ}
    (h : HasInnerExpansion q coeff N n) (hO : q =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m))
    {k : ℤ} (hk₁ : -(N : ℤ) ≤ k) (hk₂ : k ≤ n) (hkm : k < m) : coeff k = 0 := by
  rw [hasInnerExpansion_iff] at h
  refine laurent_sum_coeff_eq_zero (M := min (m - 1) (n : ℤ)) (min_le_right _ _)
    (fun j _ hj₂ ↦ ?_) k hk₁ (le_min (by omega) hk₂)
  have hq : q =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ j) :=
    hO.trans_isLittleO (isLittleO_zpow_of_lt (by have := le_trans hj₂ (min_le_left _ _); omega))
  have hrem := h.trans_isBigO
    (by simpa [zpow_natCast] using isBigO_zpow_of_le (le_trans hj₂ (min_le_right _ _)))
  exact (hq.sub hrem).congr' (Eventually.of_forall fun ε ↦ by simp) EventuallyEq.rfl

end AsymptoticExpansions

/-! ### Section 2: Parallel-surface curvature expansions -/

section ParallelCurvatures

private lemma normalRay_properties {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) {t : ℝ} (ht : |t| < δ) :
    normalRay d y t ∈ openTube d δ ∧ gradient d (normalRay d y t) = gradient d y := by
  have hy0 : d y = 0 := mem_levelSet_iff.mp hy
  have hy_tube : y ∈ openTube d δ := by simpa [mem_openTube_iff, hy0] using hδ
  have hseg := normalRay_mem_openTube hcont hC2 heik hy_tube (by simpa [hy0] using ht)
  exact ⟨hseg t right_mem_uIcc, gradient_normalRay_eq (isOpen_openTube hcont δ) hC2 heik hseg⟩

private lemma normalDeriv_extMeanCurv_second_order_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0) {κ₁ κ₂ : ℝ}
    (hboth : ∀ t : ℝ, |t| < δ → 1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
      extMeanCurv d (normalRay d y t) = κ₁ / (1 - t * κ₁) + κ₂ / (1 - t * κ₂) ∧
      extGaussCurv d (normalRay d y t) = (κ₁ / (1 - t * κ₁)) * (κ₂ / (1 - t * κ₂))) (z : ℝ) :
    (fun ε : ℝ ↦ ⟪gradient (extMeanCurv d) (normalRay d y (ε * z)),
        gradient d (normalRay d y (ε * z))⟫_ℝ -
      ((κ₁ ^ 2 + κ₂ ^ 2) + 2 * ε * z * (κ₁ ^ 3 + κ₂ ^ 3)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hterm (κ : ℝ) : (fun ε : ℝ ↦ κ ^ 2 / (1 - ε * z * κ) ^ 2 - (κ ^ 2 + 2 * ε * z * κ ^ 3))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
    have hcond : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ 1 - ε * z * κ ∧ |ε * z * κ| ≤ 1 :=
      (((by fun_prop : ContinuousAt (fun ε : ℝ ↦ 1 - ε * z * κ) 0).eventually
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 - 0 * z * κ))).and
        ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z * κ|) 0).eventually
        (gt_mem_nhds (by norm_num : |0 * z * κ| < (1 : ℝ)))) |>.filter_mono
        nhdsWithin_le_nhds).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
    refine Asymptotics.isBigO_iff.mpr ⟨20 * |z| ^ 2 * |κ| ^ 4, ?_⟩
    filter_upwards [hcond] with ε ⟨hε1, hε2⟩
    have hden_pos : 0 < 1 - ε * z * κ := by linarith
    have halg : κ ^ 2 / (1 - ε * z * κ) ^ 2 - (κ ^ 2 + 2 * ε * z * κ ^ 3) =
        ε ^ 2 * (z ^ 2 * κ ^ 4 * (3 - 2 * (ε * z * κ)) / (1 - ε * z * κ) ^ 2) := by
      have hne : (1 - ε * z * κ) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
      rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]; ring
    rw [halg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow,
      abs_pow, abs_pow, abs_pow, abs_of_pos hden_pos, mul_comm (|ε| ^ 2), div_eq_mul_inv]
    have hnum_le : |3 - 2 * (ε * z * κ)| ≤ 5 := by
      have := abs_sub (3 : ℝ) (2 * (ε * z * κ))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
    have hinv_le : ((1 - ε * z * κ) ^ 2)⁻¹ ≤ 4 :=
      (inv_le_comm₀ (pow_pos hden_pos 2) (by norm_num : (0 : ℝ) < 4)).mpr (by nlinarith)
    calc |z| ^ 2 * |κ| ^ 4 * |3 - 2 * (ε * z * κ)| * ((1 - ε * z * κ) ^ 2)⁻¹ * |ε| ^ 2
        ≤ |z| ^ 2 * |κ| ^ 4 * 5 * 4 * |ε| ^ 2 := by gcongr
      _ = 20 * |z| ^ 2 * |κ| ^ 4 * |ε| ^ 2 := by ring
  refine ((hterm κ₁).add (hterm κ₂)).congr' ?_ EventuallyEq.rfl
  filter_upwards [nhdsWithin_le_nhds
    ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
      (gt_mem_nhds (by simpa using hδ)))] with ε hε
  obtain ⟨-, -, hHε, hKε⟩ := hboth (ε * z) hε
  rw [inner_gradient_extMeanCurv_normal_eq_sq_sub_two_gauss hcont hC3 heik
    (normalRay_properties hδ hcont hC2 heik hy hε).1, hHε, hKε, ← div_pow, ← div_pow]; ring

/-- Parallel-surface curvature formulas and second-order small-`ε` normal-ray expansions on a
`C⁴` eikonal tubular neighbourhood `openTube d δ`: principal curvatures `κ₁, κ₂` at
`y ∈ {d = 0}` satisfy `H̄(y) = κ₁ + κ₂`, `K̄(y) = κ₁ κ₂`, the exact rational formulas for `H̄` and
`⟨∇H̄, ∇d⟩`, the identities `⟨∇H̄, ∇d⟩ = H̄² - 2 K̄` and `∂_ν² H̄ = 2 H̄ (H̄² - 3 K̄)`, and the
`O(ε²)` Taylor expansions along `y + ε z ∇d(y)`. -/
theorem lemma_parallel_curvatures {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC4 : ContDiffOn ℝ 4 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) :
    ∃ κ₁ κ₂ : ℝ, extMeanCurv d y = κ₁ + κ₂ ∧ extGaussCurv d y = κ₁ * κ₂ ∧
      (∀ t : ℝ, |t| < δ → 1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
        extMeanCurv d (normalRay d y t) = κ₁ / (1 - t * κ₁) + κ₂ / (1 - t * κ₂) ∧
        ⟪gradient (extMeanCurv d) (normalRay d y t), gradient d (normalRay d y t)⟫_ℝ =
          κ₁ ^ 2 / (1 - t * κ₁) ^ 2 + κ₂ ^ 2 / (1 - t * κ₂) ^ 2 ∧
        ⟪gradient (extMeanCurv d) (normalRay d y t), gradient d (normalRay d y t)⟫_ℝ =
          extMeanCurv d (normalRay d y t) ^ 2 - 2 * extGaussCurv d (normalRay d y t) ∧
        normalHessian (extMeanCurv d) d (normalRay d y t) =
          2 * extMeanCurv d (normalRay d y t) *
            (extMeanCurv d (normalRay d y t) ^ 2 - 3 * extGaussCurv d (normalRay d y t))) ∧
      (∀ z : ℝ,
        (fun ε : ℝ ↦ extMeanCurv d (normalRay d y (ε * z)) -
          ((κ₁ + κ₂) + ε * z * (κ₁ ^ 2 + κ₂ ^ 2))) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) ∧
        (fun ε : ℝ ↦ ⟪gradient (extMeanCurv d) (normalRay d y (ε * z)),
            gradient d (normalRay d y (ε * z))⟫_ℝ -
          ((κ₁ ^ 2 + κ₂ ^ 2) + 2 * ε * z * (κ₁ ^ 3 + κ₂ ^ 3)))
          =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2)) := by
  have hC3 := hC4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hC2 := hC4.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  obtain ⟨κ₁, κ₂, hH0, hK0, hboth⟩ :=
    exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy
  refine ⟨κ₁, κ₂, hH0, hK0, fun t ht ↦ ?_, fun z ↦ ?_⟩
  · have hmem := (normalRay_properties hδ hcont hC2 heik hy ht).1
    obtain ⟨hne1, hne2, hHt, hKt⟩ := hboth t ht
    have hgrad_id := inner_gradient_extMeanCurv_normal_eq_sq_sub_two_gauss hcont hC3 heik hmem
    refine ⟨hne1, hne2, hHt, ?_, hgrad_id, normalHessian_extMeanCurv_eq hcont hC4 heik hmem⟩
    rw [hgrad_id, hHt, hKt, ← div_pow, ← div_pow]; ring
  · exact ⟨(extMeanCurv_normalRay_isBigO hδ hcont hC2 heik hy z).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [hH0, hK0]; ring) EventuallyEq.rfl,
      normalDeriv_extMeanCurv_second_order_isBigO hδ hcont hC3 heik hy hboth z⟩

end ParallelCurvatures

/-! ### Section 3: Auxiliary phase-field expansions (repaired) and counterexamples -/

section AuxiliaryPhaseFieldExpansions

/-- Along `x_ε = y + ε z ∇d(y)` in a `C²` eikonal tube, if `⟨∇d(y), ∇ρ_ε(x_ε)⟩ = ε⁻¹ a₀ + O(1)`
with `a₀ > 0` and the tangential gradient is `O(ε)`, then
`‖∇ρ_ε(x_ε)‖ - ⟨∇d(y), ∇ρ_ε(x_ε)⟩ = O(ε³)` as `ε → 0⁺`. -/
theorem pfGradNorm_sub_normalDeriv_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ) {ρ : ℝ → E3 → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hnorm_grad : (fun ε : ℝ ↦ ⟪gradient d y, gradient (ρ ε) (normalRay d y (ε * z))⟫_ℝ - ε⁻¹ * a₀)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (htan_grad : (fun ε : ℝ ↦ tangentialGrad d (ρ ε) (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖ -
        ⟪gradient d y, gradient (ρ ε) (normalRay d y (ε * z))⟫_ℝ)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  have hν_norm : ‖gradient d y‖ = 1 :=
    heik.2 y (by simpa [mem_openTube_iff, mem_levelSet_iff.mp hy] using hδ)
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hnorm_grad
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp htan_grad
  have hsmall_tube : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * z| < δ := nhdsWithin_le_nhds
    ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
      (gt_mem_nhds (by simpa using hδ)))
  have hsmall_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (|C₁| + 1) < a₀ / 2 := nhdsWithin_le_nhds
    ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ ε * (|C₁| + 1)) 0).eventually
      (gt_mem_nhds (by simpa using half_pos ha₀)))
  refine Asymptotics.isBigO_iff.mpr ⟨C₂ ^ 2 / a₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsmall_tube, hsmall_eps, hC₁, hC₂] with
    ε hε hδ_lt hε_lt hbd1 hbd2
  have hε_pos : 0 < ε := hε
  set x := normalRay d y (ε * z); set g := gradient (ρ ε) x; set ν := gradient d y
  set a := ⟪ν, g⟫_ℝ; set w := tangentialGrad d (ρ ε) x
  have hw_eq : w = g - a • ν := by
    dsimp only [w, a, g]
    rw [tangentialGrad_eq_sub, (normalRay_properties hδ hcont hC2 heik hy hδ_lt).2, real_inner_comm]
  have hpyth : ‖g‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
    have horth : ⟪a • ν, w⟫_ℝ = 0 := by
      rw [hw_eq, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]; simp only [a]; ring
    rw [show g = a • ν + w by rw [hw_eq]; abel, norm_add_sq_real, horth, norm_smul,
      Real.norm_eq_abs, hν_norm, mul_one, sq_abs]; ring
  have ha_ge : a₀ / (2 * ε) ≤ a := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hbd1
    have hlt : |C₁| < a₀ / (2 * ε) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hhalf : ε⁻¹ * a₀ = 2 * (a₀ / (2 * ε)) := by field_simp [hε_pos.ne']
    linarith [(abs_le.mp (le_trans hbd1 (le_abs_self C₁))).1]
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hle_norm : a ≤ ‖g‖ := by nlinarith [norm_nonneg g, sq_nonneg ‖w‖]
  have hden_ge : a₀ / ε ≤ ‖g‖ + a := by linarith [show a₀ / ε = 2 * (a₀ / (2 * ε)) by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_norm),
    abs_of_pos (pow_pos hε_pos 3),
    show ‖g‖ - a = ‖w‖ ^ 2 / (‖g‖ + a) from
      (eq_div_iff (lt_of_lt_of_le (by positivity) hden_ge).ne').mpr (by linarith)]
  rw [Real.norm_eq_abs, abs_of_pos hε_pos] at hbd2
  calc ‖w‖ ^ 2 / (‖g‖ + a) ≤ (C₂ ^ 2 * ε ^ 2) / (a₀ / ε) :=
        div_le_div₀ (by positivity) ((pow_le_pow_left₀ (norm_nonneg w) hbd2 2).trans_eq (by ring))
          (by positivity) hden_ge
    _ = C₂ ^ 2 / a₀ * ε ^ 3 := by field_simp [ha₀.ne', hε_pos.ne']

/-- Expansion of `‖∇ρ_ε(x_ε)‖` to order `O(ε²)` along `x_ε = y + ε z ∇d(y)` when the normal
derivative expands as `ε⁻¹ a₀ + a₁ + ε a₂ + O(ε²)` (`a₀ > 0`) and the tangential gradient is
`O(ε)`. -/
theorem pfGradNorm_expansion {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ) {ρ : ℝ → E3 → ℝ} {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀)
    (hnorm_grad : (fun ε : ℝ ↦ ⟪gradient d y, gradient (ρ ε) (normalRay d y (ε * z))⟫_ℝ -
        (ε⁻¹ * a₀ + a₁ + ε * a₂)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (htan_grad : (fun ε : ℝ ↦ tangentialGrad d (ρ ε) (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖ - (ε⁻¹ * a₀ + a₁ + ε * a₂))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have h1 : (fun ε : ℝ ↦ ⟪gradient d y, gradient (ρ ε) (normalRay d y (ε * z))⟫_ℝ - ε⁻¹ * a₀)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (((hnorm_grad.trans (by simpa only [pow_zero] using isBigO_pow_of_le (by decide : 0 ≤ 2))).add
      (isBigO_const_const a₁ one_ne_zero _)).add
      ((by simpa only [pow_zero, pow_one] using isBigO_pow_of_le (by decide : 0 ≤ 1) :
        (fun ε : ℝ ↦ ε) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))).const_mul_left a₂)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  exact (((pfGradNorm_sub_normalDeriv_isBigO hδ hcont hC2 heik hy z ha₀ h1 htan_grad).trans
    (isBigO_pow_of_le (by decide : 2 ≤ 3))).add hnorm_grad).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Third-order inner expansion of `W(ρ_ε(x_ε))` along a normal ray, with exact factor `1 / 2` on
`W''(r₀) * r₁ ^ 2`. -/
theorem doubleWell_inner_expansion {d : E3 → ℝ} {y : E3} {z : ℝ} {ρ : ℝ → E3 → ℝ} {r₀ r₁ r₂ : ℝ}
    (hρ : (fun ε : ℝ ↦ ρ ε (normalRay d y (ε * z)) - (r₀ + ε * r₁ + ε ^ 2 * r₂))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3)) :
    (fun ε : ℝ ↦ doubleWell (ρ ε (normalRay d y (ε * z))) -
        (doubleWell r₀ + ε * (doubleWellDeriv r₀ * r₁) +
          ε ^ 2 * (doubleWellDeriv r₀ * r₂ + (1 / 2) * doubleWellDeriv2 r₀ * r₁ ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) :=
  doubleWell_expansion_isBigO hρ

private lemma inv_poly_expansion_isBigO {u : ℝ → ℝ} (f : ℝ → ℝ) (c₀ c₁ c₂ c₃ c₄ : ℝ)
    {r₀ r₁ : ℝ} (hu : (fun ε : ℝ ↦ u ε - (r₀ + ε * r₁)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hpoly : ∀ h, f (r₀ + h) = c₀ + c₁ * h + c₂ * h ^ 2 + c₃ * h ^ 3 + c₄ * h ^ 4) :
    (fun ε : ℝ ↦ ε⁻¹ * f (u ε) - (ε⁻¹ * c₀ + c₁ * r₁)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hdiff : (fun ε : ℝ ↦ u ε - r₀) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (((isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left r₁).add
      (hu.trans (by simpa only [pow_one] using isBigO_pow_of_le (by decide : 1 ≤ 2)))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hsq : (fun ε : ℝ ↦ (u ε - r₀) ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
    simpa only [sq] using hdiff.mul hdiff
  have hcube : (fun ε : ℝ ↦ (u ε - r₀) ^ 3) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
    ((hsq.mul hdiff).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)).trans
      (isBigO_pow_of_le (by decide : 2 ≤ 3))
  have hfour : (fun ε : ℝ ↦ (u ε - r₀) ^ 4) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
    ((hsq.mul hsq).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)).trans
      (isBigO_pow_of_le (by decide : 2 ≤ 4))
  have hf2 : (fun ε : ℝ ↦ f (u ε) - (c₀ + ε * (c₁ * r₁))) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
    ((((hu.const_mul_left c₁).add (hsq.const_mul_left c₂)).add
      (hcube.const_mul_left c₃)).add (hfour.const_mul_left c₄)).congr' (Eventually.of_forall fun ε ↦
        by dsimp only; have h := hpoly (u ε - r₀); rw [add_sub_cancel] at h; rw [h]; ring)
      EventuallyEq.rfl
  refine ((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).mul hf2).congr' ?_ ?_ <;>
    (filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [ne_of_gt hε])

/-- Inner expansion of the Ginzburg–Landau energy density `(ε / 2) * ‖∇ρ_ε‖² + ε⁻¹ * W(ρ_ε)` to
order `O(ε)` along a normal ray, with exact coefficient `1` (not `2`) on `a₀ * a₁`. -/
theorem glEnergyDensity_inner_expansion {d : E3 → ℝ} {y : E3} {z : ℝ} {ρ : ℝ → E3 → ℝ}
    {r₀ r₁ a₀ a₁ : ℝ}
    (hρ : (fun ε : ℝ ↦ ρ ε (normalRay d y (ε * z)) - (r₀ + ε * r₁))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hgrad : (fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖ - (ε⁻¹ * a₀ + a₁))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ((ε / 2) * ‖gradient (ρ ε) (normalRay d y (ε * z))‖ ^ 2 +
          ε⁻¹ * doubleWell (ρ ε (normalRay d y (ε * z)))) -
        (ε⁻¹ * ((1 / 2) * a₀ ^ 2 + doubleWell r₀) + (a₀ * a₁ + doubleWellDeriv r₀ * r₁)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  set rg : ℝ → ℝ := fun ε ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖ - (ε⁻¹ * a₀ + a₁)
  have hgrad_part : (fun ε : ℝ ↦ (ε / 2) * ‖gradient (ρ ε) (normalRay d y (ε * z))‖ ^ 2 -
      (ε⁻¹ * ((1 / 2) * a₀ ^ 2) + a₀ * a₁)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have ht3 := (((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hgrad).trans
      (by simpa only [sq, pow_one] using isBigO_pow_of_le (by decide : 1 ≤ 2))).const_mul_left a₁
    have ht4 : (fun ε : ℝ ↦ (1 / 2) * (ε * rg ε ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
      ((((isBigO_refl (fun ε : ℝ ↦ ε) _).mul (hgrad.mul hgrad)).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl).trans
        (by simpa [pow_three, mul_assoc] using
          isBigO_pow_of_le (by decide : 1 ≤ 3))).const_mul_left (1 / 2)
    refine ((((hgrad.const_mul_left a₀).add
      ((isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left ((1 / 2) * a₁ ^ 2))).add ht3).add ht4).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [show ‖gradient (ρ ε) (normalRay d y (ε * z))‖ = ε⁻¹ * a₀ + a₁ + rg ε by simp [rg]]
    field_simp [ne_of_gt hε]; ring
  have hW_part := inv_poly_expansion_isBigO doubleWell (doubleWell r₀) (doubleWellDeriv r₀)
    ((1 / 2) * doubleWellDeriv2 r₀) ((1 / 6) * doubleWellDeriv3 r₀) ((1 / 24) * doubleWellDeriv4 r₀)
    hρ (fun h ↦ by rw [doubleWell_add])
  exact (hgrad_part.add hW_part).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-- Third-order inner expansion of `‖∇ρ_ε(x_ε)‖⁻¹` along a normal ray, with exact minus sign
`- ε² * (a₁ / a₀²)`. -/
theorem pfGradNorm_inv_expansion {d : E3 → ℝ} {y : E3} {z : ℝ} {ρ : ℝ → E3 → ℝ}
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (hgrad : (fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖ - (ε⁻¹ * a₀ + a₁))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖⁻¹ -
        (ε * a₀⁻¹ - ε ^ 2 * (a₁ / a₀ ^ 2))) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  set G : ℝ → ℝ := fun ε ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖
  set rg : ℝ → ℝ := fun ε ↦ G ε - (ε⁻¹ * a₀ + a₁)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hgrad
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (|a₁| + |C| * ε) < a₀ / 2 := nhdsWithin_le_nhds
    ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ ε * (|a₁| + |C| * ε)) 0).eventually
      (gt_mem_nhds (by simpa using half_pos ha₀)))
  have hu_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a₀ / 2 ≤ ε * G ε := by
    filter_upwards [self_mem_nhdsWithin, hsmall, hC] with ε hε hε_lt hbd
    have hε_pos : 0 < ε := hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε_pos] at hbd
    have hrg_le : |rg ε| ≤ |C| * ε :=
      le_trans hbd (mul_le_mul_of_nonneg_right (le_abs_self C) hε_pos.le)
    have hu_eq : ε * G ε = a₀ + ε * a₁ + ε * rg ε := by
      rw [show G ε = ε⁻¹ * a₀ + a₁ + rg ε by simp [rg]]; field_simp [hε_pos.ne']
    have h1 : |ε * a₁ + ε * rg ε| ≤ ε * (|a₁| + |C| * ε) :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos hε_pos]; nlinarith [hε_pos.le])
    linarith [(abs_le.mp h1).1]
  have hnum : (fun ε : ℝ ↦ -(ε * a₀ * rg ε) + ε ^ 2 * a₁ ^ 2 + ε ^ 2 * a₁ * rg ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
    (((((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hgrad).const_mul_left (-a₀)).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)).add
      (((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left (a₁ ^ 2)).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl)).add
      (((((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).mul hgrad).const_mul_left a₁).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)).trans
        (isBigO_pow_of_le (by decide : 2 ≤ 3)))
  have hinv_bdd : (fun ε : ℝ ↦ (a₀ ^ 2 * (ε * G ε))⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2 / a₀ ^ 3, ?_⟩
    filter_upwards [hu_ge] with ε hge
    have hprod_ge : a₀ ^ 3 / 2 ≤ a₀ ^ 2 * (ε * G ε) := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by positivity) hprod_ge))]
    simpa [div_eq_mul_inv] using inv_anti₀ (by positivity : 0 < a₀ ^ 3 / 2) hprod_ge
  refine ((((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hnum).mul hinv_bdd).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hu_ge] with ε hε hge
  have hε_pos : 0 < ε := hε
  have hG_ne : G ε ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hge; linarith
  change ε * (-(ε * a₀ * rg ε) + ε ^ 2 * a₁ ^ 2 + ε ^ 2 * a₁ * rg ε) * (a₀ ^ 2 * (ε * G ε))⁻¹ =
    (G ε)⁻¹ - (ε * a₀⁻¹ - ε ^ 2 * (a₁ / a₀ ^ 2))
  field_simp [hε_pos.ne', ha₀.ne', hG_ne]
  rw [show G ε = ε⁻¹ * a₀ + a₁ + rg ε by simp [rg]]; field_simp [hε_pos.ne']; ring

/-- Leading-order inner expansion of `‖∇ρ_ε‖ * (-ε Δρ_ε + ε⁻¹ W'(ρ_ε))` along a normal ray when
`r₀'' = W'(r₀)`, with exact minus sign `- r₁''`. -/
theorem pfMeanCurv_inner_expansion {d : E3 → ℝ} {y : E3} {z : ℝ} {ρ : ℝ → E3 → ℝ}
    {r₀ r₁ r₀' r₀'' r₁'' : ℝ} (hopt : r₀'' = doubleWellDeriv r₀)
    (hρ : (fun ε : ℝ ↦ ρ ε (normalRay d y (ε * z)) - (r₀ + ε * r₁))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hgrad : (fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖ - ε⁻¹ * r₀')
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hlap : (fun ε : ℝ ↦ euclideanLaplacian (ρ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ ^ 2 * r₀'' + ε⁻¹ * (r₁'' - extMeanCurv d y * r₀')))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d y (ε * z))‖ *
          (-ε * euclideanLaplacian (ρ ε) (normalRay d y (ε * z)) +
            ε⁻¹ * doubleWellDeriv (ρ ε (normalRay d y (ε * z)))) -
        ε⁻¹ * r₀' * (r₀' * extMeanCurv d y - r₁'' + doubleWellDeriv2 r₀ * r₁))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  set x : ℝ → E3 := fun ε ↦ normalRay d y (ε * z); set H₀ : ℝ := extMeanCurv d y
  set B : ℝ := r₀' * H₀ - r₁'' + doubleWellDeriv2 r₀ * r₁
  have hW'_term := inv_poly_expansion_isBigO doubleWellDeriv (doubleWellDeriv r₀)
    (doubleWellDeriv2 r₀) ((1 / 2) * doubleWellDeriv3 r₀) ((1 / 6) * doubleWellDeriv4 r₀) 0 hρ
    (fun h ↦ by rw [doubleWellDeriv_add]; ring)
  have hlap_term : (fun ε : ℝ ↦ -ε * euclideanLaplacian (ρ ε) (x ε) -
      (-ε⁻¹ * r₀'' + (r₀' * H₀ - r₁''))) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    refine (((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hlap).const_mul_left (-1 : ℝ)).congr' ?_
      (Eventually.of_forall fun _ ↦ by simp)
    filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [ne_of_gt hε]; ring
  have hbracket : (fun ε : ℝ ↦ (-ε * euclideanLaplacian (ρ ε) (x ε) +
      ε⁻¹ * doubleWellDeriv (ρ ε (x ε))) - B) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (hlap_term.add hW'_term).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [B]; rw [hopt]; ring) EventuallyEq.rfl
  set rb : ℝ → ℝ := fun ε ↦
    (-ε * euclideanLaplacian (ρ ε) (x ε) + ε⁻¹ * doubleWellDeriv (ρ ε (x ε))) - B
  set rg : ℝ → ℝ := fun ε ↦ ‖gradient (ρ ε) (x ε)‖ - ε⁻¹ * r₀'
  have ht1 : (fun ε : ℝ ↦ (r₀' * ε⁻¹) * rb ε) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine (((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).const_mul_left r₀').mul hbracket).congr'
      EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact inv_mul_cancel₀ (ne_of_gt hε)
  refine ((ht1.add (hgrad.const_mul_left B)).add ((hgrad.mul hbracket).trans
    (by simpa only [pow_zero, pow_one, one_mul] using isBigO_pow_of_le (by decide : 0 ≤ 1)))).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  change r₀' * ε⁻¹ * rb ε + B * rg ε + rg ε * rb ε =
    ‖gradient (ρ ε) (x ε)‖ *
      (-ε * euclideanLaplacian (ρ ε) (x ε) + ε⁻¹ * doubleWellDeriv (ρ ε (x ε))) - ε⁻¹ * r₀' * B
  rw [show ‖gradient (ρ ε) (x ε)‖ = ε⁻¹ * r₀' + rg ε by simp [rg],
    show -ε * euclideanLaplacian (ρ ε) (x ε) + ε⁻¹ * doubleWellDeriv (ρ ε (x ε)) = B + rb ε by
      simp [rb]]
  ring

private lemma not_isBigO_zpow_of_ne_zero (c : ℝ) {a b : ℤ} (hc : c ≠ 0) (hab : a < b) :
    ¬ ((fun ε : ℝ ↦ c * ε ^ a) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ b)) := fun hO ↦
  hc (eq_zero_of_zpow_smul_isLittleO ((hO.trans_isLittleO (isLittleO_zpow_of_lt hab)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]) EventuallyEq.rfl))

private lemma grad_lap_optimalProfile_pert {ρ₁ : ℝ → ℝ} (hρ₁ : ContDiff ℝ 2 ρ₁) {ε : ℝ}
    (hε : 0 < ε) :
    let d := coordSignedDist 2
    let ρ : E3 → ℝ := fun x ↦ optimalProfile (d x / ε) + ε * ρ₁ (d x / ε)
    gradient ρ 0 = (ε⁻¹ * optimalProfileDeriv 0 + deriv ρ₁ 0) • stdBasisVec 0 ∧
      euclideanLaplacian ρ 0 = (ε⁻¹) ^ 2 * optimalProfileDeriv2 0 + ε⁻¹ * deriv (deriv ρ₁) 0 := by
  let d := coordSignedDist 2
  have hC3 : ContDiffOn ℝ 3 d (openTube d 1) :=
    ((contDiff_coordSignedDist 2).of_le le_top).contDiffOn
  have h0 : (0 : E3) ∈ openTube d 1 := by simp [mem_openTube_iff, d]
  let f : ℝ → ℝ := fun s ↦ optimalProfile s + ε * ρ₁ s
  have hq2 : ContDiffAt ℝ 2 (fun p : E3 × ℝ ↦ f p.2) (interfacialCoord d ε 0) :=
    ((contDiff_optimalProfile.add (contDiff_const.mul hρ₁)).comp contDiff_snd).contDiffAt
  have hd1 : deriv f = fun s ↦ optimalProfileDeriv s + ε * deriv ρ₁ s := funext fun s ↦
    ((hasDerivAt_optimalProfile s).fun_add
      (((hρ₁.differentiable (by norm_num) s).hasDerivAt).const_mul ε)).deriv
  have hd2 : deriv (deriv f) 0 = optimalProfileDeriv2 0 + ε * deriv (deriv ρ₁) 0 := by
    rw [hd1]
    have hρ₁' := ((hρ₁.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).deriv').differentiable
      (by norm_num)
    exact ((hasDerivAt_optimalProfileDeriv 0).fun_add ((hρ₁' 0).hasDerivAt.const_mul ε)).deriv
  have hg := gradient_comp_interfacialCoord (ε := ε) (continuous_coordSignedDist 2)
    (hC3.of_le (by norm_num)) (isEikonalOn_coordSignedDist 2 _) h0
    (hq2.differentiableAt (by norm_num))
  have hl := euclideanLaplacian_comp_interfacialCoord (ε := ε) (continuous_coordSignedDist 2) hC3
    (isEikonalOn_coordSignedDist 2 _) h0 hq2
  refine ⟨?_, ?_⟩
  · change gradient (fun x ↦ f (d x / ε)) 0 = _
    rw [show (fun x ↦ f (d x / ε)) = (fun p : E3 × ℝ ↦ f p.2) ∘ interfacialCoord d ε from rfl, hg]
    simp only [coordSignedDist_apply, PiLp.zero_apply, zero_div, hd1, gradient_coordSignedDist,
      tangentialGrad_const, add_zero]; congr 1; field_simp [hε.ne']
  · change euclideanLaplacian (fun x ↦ f (d x / ε)) 0 = _
    rw [show (fun x ↦ f (d x / ε)) = (fun p : E3 × ℝ ↦ f p.2) ∘ interfacialCoord d ε from rfl, hl]
    simp only [coordSignedDist_apply, PiLp.zero_apply, zero_div, hd2, extMeanCurv_coordSignedDist,
      mul_zero, zero_mul, sub_zero, surfaceLaplacian_const, add_zero]; field_simp [hε.ne']

private lemma optimalProfileDeriv3_zero_eq : optimalProfileDeriv3 0 = -(1 / Real.sqrt 2) := by
  rw [optimalProfileDeriv3_def, optimalProfile_zero, doubleWellDeriv2_def, optimalProfileDeriv_zero]
  ring

private lemma abs_optimalProfile_add_deriv_lt_one {ε : ℝ} (hε : |ε| ≤ 1 / 2) (z : ℝ) :
    |optimalProfile z + ε * optimalProfileDeriv z| < 1 := by
  have hq := abs_optimalProfile_lt_one z
  have hsq : Real.sqrt 2 > 1 := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
  have h1 : optimalProfileDeriv z < 2 * (1 - |optimalProfile z|) := by
    rw [optimalProfileDeriv_def, div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have : 1 - optimalProfile z ^ 2 = (1 - |optimalProfile z|) * (1 + |optimalProfile z|) := by
      rw [← sq_abs (optimalProfile z)]; ring
    nlinarith [abs_nonneg (optimalProfile z)]
  calc |optimalProfile z + ε * optimalProfileDeriv z|
      ≤ |optimalProfile z| + |ε| * optimalProfileDeriv z := by
        simpa [abs_mul, abs_of_pos (optimalProfileDeriv_pos z)] using
          abs_add_le (optimalProfile z) (ε * optimalProfileDeriv z)
    _ < |optimalProfile z| + (1 - |optimalProfile z|) := by
        nlinarith [optimalProfileDeriv_pos z, abs_nonneg ε]
    _ = 1 := by ring

private lemma abs_optimalProfile_add_deriv2_lt_one {ε : ℝ} (hε : |ε| ≤ 1 / 4) (z : ℝ) :
    |optimalProfile z + ε * optimalProfileDeriv2 z| < 1 := by
  have hrel : optimalProfileDeriv2 z =
      -(Real.sqrt 2 * optimalProfile z * optimalProfileDeriv z) := by
    rw [optimalProfileDeriv2_def, optimalProfileDeriv_def]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [hrel, show optimalProfile z + ε * -(Real.sqrt 2 * optimalProfile z * optimalProfileDeriv z) =
    optimalProfile z + (-(ε * Real.sqrt 2 * optimalProfile z)) * optimalProfileDeriv z by ring]
  refine abs_optimalProfile_add_deriv_lt_one ?_ z
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
    rwa [Real.sqrt_sq zero_le_two] at this
  have h1 : |ε| * Real.sqrt 2 ≤ 1 / 2 := by nlinarith [abs_nonneg ε]
  nlinarith [(abs_optimalProfile_lt_one z).le, abs_nonneg (optimalProfile z)]

private lemma gradNorm_optimalProfile_add_deriv2_isBigO :
    (fun ε : ℝ ↦ ‖gradient (fun x : E3 ↦ optimalProfile (coordSignedDist 2 x / ε) +
        ε * optimalProfileDeriv2 (coordSignedDist 2 x / ε))
        (normalRay (coordSignedDist 2) 0 (ε * 0))‖ -
      (ε⁻¹ * optimalProfileDeriv 0 + optimalProfileDeriv3 0))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hlt
  have hpos : 0 < ε⁻¹ * optimalProfileDeriv 0 + optimalProfileDeriv3 0 := by
    rw [optimalProfileDeriv_zero, optimalProfileDeriv3_zero_eq]
    have : 2 < ε⁻¹ := (lt_inv_comm₀ zero_lt_two hε).mpr (by linarith)
    have : (0 : ℝ) < (ε⁻¹ - 1) / Real.sqrt 2 :=
      div_pos (by linarith) (Real.sqrt_pos.mpr zero_lt_two)
    linarith [show ε⁻¹ * (1 / Real.sqrt 2) + -(1 / Real.sqrt 2) = (ε⁻¹ - 1) / Real.sqrt 2 by ring]
  rw [mul_zero, normalRay_zero, (grad_lap_optimalProfile_pert contDiff_optimalProfileDeriv2 hε).1,
    deriv_optimalProfileDeriv2, norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one,
    abs_of_pos hpos, sub_self]

/-- Counterexample showing that omitting `1 / 2` on `W''(ρ₀) ρ₁²` in the third-order expansion of
`W(ρ)` fails on `ρ_ε(x) = q(x₀ / ε) + ε q'(x₀ / ε)` on `{x₀ = 0}`. -/
theorem erratum_doubleWell_sq_coeff_counterexample :
    let d : E3 → ℝ := coordSignedDist 2
    let ρ : ℝ → E3 → ℝ := fun ε x ↦ optimalProfile (d x / ε) + ε * optimalProfileDeriv (d x / ε)
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x : E3, |ρ ε x| < 1) ∧
    ¬ ((fun ε : ℝ ↦ doubleWell (ρ ε (normalRay d 0 (ε * 0))) -
        (doubleWell (optimalProfile 0) + ε * (doubleWellDeriv (optimalProfile 0) *
          optimalProfileDeriv 0) + ε ^ 2 * (doubleWellDeriv (optimalProfile 0) * 0 +
          doubleWellDeriv2 (optimalProfile 0) * optimalProfileDeriv 0 ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3)) := by
  intro d ρ
  refine ⟨fun ε hε x ↦ abs_optimalProfile_add_deriv_lt_one (by rw [abs_of_pos hε.1]; exact hε.2.le)
    (d x / ε), fun hfalse ↦ ?_⟩
  have hρ : (fun ε : ℝ ↦ ρ ε (normalRay d 0 (ε * 0)) -
      (optimalProfile 0 + ε * optimalProfileDeriv 0 + ε ^ 2 * 0))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) :=
    (isBigO_zero _ _).congr' (Eventually.of_forall fun _ ↦ by simp [ρ, d, normalRay_def])
      EventuallyEq.rfl
  exact not_isBigO_zpow_of_ne_zero
    (-((1 / 2) * doubleWellDeriv2 (optimalProfile 0) * optimalProfileDeriv 0 ^ 2))
    (by rw [optimalProfile_zero, doubleWellDeriv2_def, optimalProfileDeriv_zero, div_pow, one_pow,
      Real.sq_sqrt zero_le_two]; norm_num) (by decide : (2 : ℤ) < 3)
    ((hfalse.sub (doubleWell_inner_expansion hρ)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; norm_cast; ring)
      (Eventually.of_forall fun _ ↦ by norm_cast))

/-- Counterexample showing that factor `2` (instead of `1`) on `ρ̂₀' ρ̂₁'` in the Ginzburg–Landau
energy-density expansion fails on `ρ_ε(x) = q(x₀ / ε) + ε q''(x₀ / ε)` on `{x₀ = 0}`. -/
theorem erratum_glEnergyDensity_cross_coeff_counterexample :
    let d : E3 → ℝ := coordSignedDist 2
    let ρ : ℝ → E3 → ℝ := fun ε x ↦ optimalProfile (d x / ε) + ε * optimalProfileDeriv2 (d x / ε)
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ x : E3, |ρ ε x| < 1) ∧
    ¬ ((fun ε : ℝ ↦ ((ε / 2) * ‖gradient (ρ ε) (normalRay d 0 (ε * 0))‖ ^ 2 +
          ε⁻¹ * doubleWell (ρ ε (normalRay d 0 (ε * 0)))) -
        (ε⁻¹ * ((1 / 2) * optimalProfileDeriv 0 ^ 2 + doubleWell (optimalProfile 0)) +
          (2 * (optimalProfileDeriv 0 * optimalProfileDeriv3 0) +
            doubleWellDeriv (optimalProfile 0) * optimalProfileDeriv2 0)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) := by
  intro d ρ
  refine ⟨fun ε hε x ↦ abs_optimalProfile_add_deriv2_lt_one (by rw [abs_of_pos hε.1]; exact hε.2.le)
    (d x / ε), fun hfalse ↦ ?_⟩
  have hρ : (fun ε : ℝ ↦ ρ ε (normalRay d 0 (ε * 0)) -
      (optimalProfile 0 + ε * optimalProfileDeriv2 0)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
    (isBigO_zero _ _).congr' (Eventually.of_forall fun _ ↦ by simp [ρ, d, normalRay_def])
      EventuallyEq.rfl
  exact not_isBigO_zpow_of_ne_zero (optimalProfileDeriv 0 * optimalProfileDeriv3 0)
    (by rw [optimalProfileDeriv3_zero_eq, optimalProfileDeriv_zero]
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; norm_num) (by decide : (0 : ℤ) < 1)
    (((glEnergyDensity_inner_expansion hρ gradNorm_optimalProfile_add_deriv2_isBigO).sub
      hfalse).congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [zpow_zero, mul_one]; ring)
      (Eventually.of_forall fun _ ↦ by simp))

/-- Counterexample showing that the plus sign (instead of minus) on `ε² (ρ̂₁' / (ρ̂₀')²)` in the
expansion of `‖∇ρ‖⁻¹` fails on `ρ_ε(x) = q(x₀ / ε) + ε q''(x₀ / ε)` on `{x₀ = 0}`. -/
theorem erratum_invGradNorm_sign_counterexample :
    let d : E3 → ℝ := coordSignedDist 2
    let ρ : ℝ → E3 → ℝ := fun ε x ↦ optimalProfile (d x / ε) + ε * optimalProfileDeriv2 (d x / ε)
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ x : E3, |ρ ε x| < 1) ∧
    ¬ ((fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d 0 (ε * 0))‖⁻¹ -
        (ε * (optimalProfileDeriv 0)⁻¹ +
          ε ^ 2 * (optimalProfileDeriv3 0 / optimalProfileDeriv 0 ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3)) := by
  intro d ρ
  refine ⟨fun ε hε x ↦ abs_optimalProfile_add_deriv2_lt_one (by rw [abs_of_pos hε.1]; exact hε.2.le)
    (d x / ε), fun hfalse ↦ ?_⟩
  exact not_isBigO_zpow_of_ne_zero (2 * (optimalProfileDeriv3 0 / optimalProfileDeriv 0 ^ 2))
    (by rw [optimalProfileDeriv3_zero_eq, optimalProfileDeriv_zero]
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; norm_num) (by decide : (2 : ℤ) < 3)
    (((pfGradNorm_inv_expansion (optimalProfileDeriv_pos 0)
        gradNorm_optimalProfile_add_deriv2_isBigO).sub hfalse).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; norm_cast; ring)
      (Eventually.of_forall fun _ ↦ by norm_cast))

/-- Counterexample showing that the plus sign (instead of minus) on `ρ̂₁''` in the leading-order
phase-field mean curvature expansion fails on `ρ_ε(x) = q(x₀ / ε) + ε q'(x₀ / ε)` on `{x₀ = 0}`. -/
theorem erratum_pfMeanCurv_sign_counterexample :
    let d : E3 → ℝ := coordSignedDist 2
    let ρ : ℝ → E3 → ℝ := fun ε x ↦ optimalProfile (d x / ε) + ε * optimalProfileDeriv (d x / ε)
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x : E3, |ρ ε x| < 1) ∧
    ¬ ((fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d 0 (ε * 0))‖ *
          (-ε * euclideanLaplacian (ρ ε) (normalRay d 0 (ε * 0)) +
            ε⁻¹ * doubleWellDeriv (ρ ε (normalRay d 0 (ε * 0)))) -
        ε⁻¹ * optimalProfileDeriv 0 * (optimalProfileDeriv 0 * extMeanCurv d 0 +
          optimalProfileDeriv3 0 + doubleWellDeriv2 (optimalProfile 0) * optimalProfileDeriv 0))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) := by
  intro d ρ
  refine ⟨fun ε hε x ↦ abs_optimalProfile_add_deriv_lt_one (by rw [abs_of_pos hε.1]; exact hε.2.le)
    (d x / ε), fun hfalse ↦ ?_⟩
  have hρ : (fun ε : ℝ ↦ ρ ε (normalRay d 0 (ε * 0)) -
      (optimalProfile 0 + ε * optimalProfileDeriv 0)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
    (isBigO_zero _ _).congr' (Eventually.of_forall fun _ ↦ by simp [ρ, d, normalRay_def])
      EventuallyEq.rfl
  have hgrad : (fun ε : ℝ ↦ ‖gradient (ρ ε) (normalRay d 0 (ε * 0))‖ - ε⁻¹ * optimalProfileDeriv 0)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_zero _ _).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [mul_zero, normalRay_zero]
      change 0 = ‖gradient (fun x ↦ optimalProfile (d x / ε) +
        ε * optimalProfileDeriv (d x / ε)) 0‖ - ε⁻¹ * optimalProfileDeriv 0
      rw [(grad_lap_optimalProfile_pert contDiff_optimalProfileDeriv hε).1,
        deriv_optimalProfileDeriv, optimalProfileDeriv2_zero, add_zero, norm_smul,
        Real.norm_eq_abs, norm_stdBasisVec, mul_one,
        abs_of_pos (mul_pos (inv_pos.mpr hε) (optimalProfileDeriv_pos 0)), sub_self])
      EventuallyEq.rfl
  have hlap : (fun ε : ℝ ↦ euclideanLaplacian (ρ ε) (normalRay d 0 (ε * 0)) -
        ((ε⁻¹) ^ 2 * optimalProfileDeriv2 0 +
          ε⁻¹ * (optimalProfileDeriv3 0 - extMeanCurv d 0 * optimalProfileDeriv 0)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_zero _ _).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [mul_zero, normalRay_zero]
      change 0 = euclideanLaplacian (fun x ↦ optimalProfile (d x / ε) +
        ε * optimalProfileDeriv (d x / ε)) 0 - _
      rw [(grad_lap_optimalProfile_pert contDiff_optimalProfileDeriv hε).2,
        funext deriv_optimalProfileDeriv, deriv_optimalProfileDeriv2]
      simp [d, extMeanCurv_coordSignedDist]) EventuallyEq.rfl
  exact not_isBigO_zpow_of_ne_zero (2 * optimalProfileDeriv 0 * optimalProfileDeriv3 0)
    (by rw [optimalProfileDeriv3_zero_eq, optimalProfileDeriv_zero]
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; norm_num) (by decide : (-1 : ℤ) < 0)
    (((pfMeanCurv_inner_expansion (optimalProfile_ode 0) hρ hgrad hlap).sub hfalse).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [zpow_neg_one]; ring)
      (Eventually.of_forall fun _ ↦ by simp))

end AuxiliaryPhaseFieldExpansions

/-! ### Section 4: Outer expansion of phase fields -/

section OuterExpansion

/-- If `φ : ℝ → ℝ` has an outer asymptotic expansion `HasOuterExpansion φ coeff n` and satisfies
`W(φ ε) = O(ε)` as `ε → 0⁺`, then `W(coeff 0) = 0`, hence `coeff 0 ∈ {-1, 1}`. -/
theorem outerPhaseField_sq_eq_one {φ : ℝ → ℝ} {coeff : ℕ → ℝ} {n : ℕ}
    (hexp : HasOuterExpansion φ coeff n)
    (hW : (fun ε : ℝ ↦ doubleWell (φ ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    doubleWell (coeff 0) = 0 ∧ (coeff 0 = 1 ∨ coeff 0 = -1) := by
  have hW0 : doubleWell (coeff 0) = 0 := tendsto_nhds_unique
    (((contDiff_doubleWell (n := ⊤)).continuous.continuousAt.tendsto).comp hexp.tendsto_zero_coeff)
    (hW.trans_tendsto (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))
  exact ⟨hW0, (doubleWell_eq_zero_iff (coeff 0)).mp hW0⟩

/-- On an open outer region `U ⊆ ℝ³`, if continuous phase fields `φ : ℝ → E3 → ℝ` converge
pointwise to a continuous limit `φ₀` as `ε → 0⁺` with uniformly bounded Ginzburg–Landau energy on
`U`, then `φ₀ x ∈ {-1, 1}` for every `x ∈ U`. -/
theorem outerPhaseField_eq_pm_one_of_energy_bound {U : Set E3} (hU : IsOpen U)
    {φ : ℝ → E3 → ℝ} {φ₀ : E3 → ℝ} (hφ₀ : ContinuousOn φ₀ U)
    (hφ_cont : ∀ ε > 0, ContinuousOn (φ ε) U)
    (hconv : ∀ x ∈ U, Tendsto (fun ε : ℝ ↦ φ ε x) (𝓝[>] (0 : ℝ)) (𝓝 (φ₀ x))) {C : ℝ}
    (henergy : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∫⁻ x in U, ENNReal.ofReal ((ε / 2) * ‖gradient (φ ε) x‖ ^ 2 +
          ε⁻¹ * doubleWell (φ ε x)) ≤ ENNReal.ofReal C)
    {x : E3} (hx : x ∈ U) : φ₀ x = 1 ∨ φ₀ x = -1 := by
  have hseq_pos : ∀ k : ℕ, (0 : ℝ) < (k + 1 : ℝ)⁻¹ := fun k ↦ by positivity
  have hseq_tend : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall hseq_pos)
  have hW_bound : ∀ᶠ k : ℕ in atTop,
      ∫⁻ y in U, ENNReal.ofReal (doubleWell (φ ((k + 1 : ℝ)⁻¹) y)) ≤
        ENNReal.ofReal (((k + 1 : ℝ)⁻¹) * C) := by
    filter_upwards [hseq_tend.eventually henergy] with k hk
    set ε : ℝ := (k + 1 : ℝ)⁻¹; have hε : 0 < ε := hseq_pos k
    calc ∫⁻ y in U, ENNReal.ofReal (doubleWell (φ ε y))
        = ENNReal.ofReal ε * ∫⁻ y in U, ENNReal.ofReal (ε⁻¹ * doubleWell (φ ε y)) := by
          rw [← lintegral_const_mul' _ _ (by simp)]
          exact lintegral_congr fun y ↦ by
            rw [← ENNReal.ofReal_mul hε.le, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      _ ≤ ENNReal.ofReal ε * ∫⁻ y in U, ENNReal.ofReal ((ε / 2) * ‖gradient (φ ε) y‖ ^ 2 +
            ε⁻¹ * doubleWell (φ ε y)) := by
          gcongr with y; linarith [show 0 ≤ (ε / 2) * ‖gradient (φ ε) y‖ ^ 2 by positivity]
      _ ≤ ENNReal.ofReal (ε * C) := by rw [ENNReal.ofReal_mul hε.le]; gcongr
  have hlim_int : Tendsto (fun k : ℕ ↦
      ∫⁻ y in U, ENNReal.ofReal (doubleWell (φ ((k + 1 : ℝ)⁻¹) y))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Function.comp_def, zero_mul] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const C))
      (Eventually.of_forall fun _ ↦ bot_le) hW_bound
  have hcW := (contDiff_doubleWell (n := ⊤)).continuous
  have hint0 : ∫⁻ y in U, ENNReal.ofReal (doubleWell (φ₀ y)) = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ y in U, ENNReal.ofReal (doubleWell (φ₀ y))
        = ∫⁻ y in U, Filter.liminf (fun k : ℕ ↦
            ENNReal.ofReal (doubleWell (φ ((k + 1 : ℝ)⁻¹) y))) atTop :=
          setLIntegral_congr_fun hU.measurableSet fun y hy ↦
            (((ENNReal.continuous_ofReal.comp hcW).continuousAt.tendsto.comp
              ((hconv y hy).comp hseq_tend)).liminf_eq).symm
      _ ≤ Filter.liminf (fun k : ℕ ↦
            ∫⁻ y in U, ENNReal.ofReal (doubleWell (φ ((k + 1 : ℝ)⁻¹) y))) atTop :=
          MeasureTheory.lintegral_liminf_le' fun k ↦
            ((ENNReal.continuous_ofReal.comp hcW).comp_continuousOn
              (hφ_cont _ (hseq_pos k))).aemeasurable hU.measurableSet
      _ = 0 := hlim_int.liminf_eq
  have hW0 : doubleWell (φ₀ x) = 0 := by
    by_contra hne; have hpos := lt_of_le_of_ne (doubleWell_nonneg _) (Ne.symm hne)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (Filter.inter_mem (hU.mem_nhds hx)
      (((hcW.comp_continuousOn hφ₀).continuousAt (hU.mem_nhds hx)).eventually
        (lt_mem_nhds (half_lt_self hpos))))
    have hle : ENNReal.ofReal (doubleWell (φ₀ x) / 2) * volume (Metric.ball x r) ≤ 0 := by
      rw [← hint0, ← setLIntegral_const]
      exact (setLIntegral_mono' measurableSet_ball fun y hy ↦
        ENNReal.ofReal_le_ofReal (hball y hy).2.le).trans
        (lintegral_mono_set fun y hy ↦ (hball y hy).1)
    exact not_lt_of_ge hle (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne'
      (Metric.measure_ball_pos volume x hr).ne')
  exact (doubleWell_eq_zero_iff (φ₀ x)).mp hW0

/-- Time continuity of a `{-1, 1}`-valued outer leading-order phase field on `[0, T]` forces it to
remain equal to its initial value `φ₀ 0 x` for all `t ∈ [0, T]`. -/
theorem outerPhaseField_eq_init_of_continuous {T : ℝ} {φ₀ : ℝ → E3 → ℝ} {x : E3}
    (hcont : ContinuousOn (fun t ↦ φ₀ t x) (Set.Icc 0 T))
    (hval : ∀ t ∈ Set.Icc 0 T, φ₀ t x = 1 ∨ φ₀ t x = -1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : φ₀ t x = φ₀ 0 x := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, le_trans hs.2 ht.2⟩
  rcases hval 0 ⟨le_rfl, le_trans ht.1 ht.2⟩ with h0 | h0 <;> rcases hval t ht with ht' | ht'
  · rw [ht', h0]
  · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 (hcont.mono hsub)
      (by rw [ht', h0]; norm_num : (0 : ℝ) ∈ Set.Icc (φ₀ t x) (φ₀ 0 x))
    rcases hval s (hsub hs) with h1 | hm1 <;> linarith
  · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 (hcont.mono hsub)
      (by rw [ht', h0]; norm_num : (0 : ℝ) ∈ Set.Icc (φ₀ 0 x) (φ₀ t x))
    rcases hval s (hsub hs) with h1 | hm1 <;> linarith
  · rw [ht', h0]

end OuterExpansion

/-! ### Section 5: Inner velocity and pressure leading-order elimination and constancy -/

section InnerVelocityPressure

private lemma deriv_coord_E3 {v : ℝ → E3} (hv : Differentiable ℝ v) (i : Fin 3) (z : ℝ) :
    deriv (fun s ↦ v s i) z = deriv v z i :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt z
    (hv z).hasDerivAt).deriv
private lemma deriv2_coord_E3 {v : ℝ → E3} (hv : Differentiable ℝ v)
    (hv' : Differentiable ℝ (deriv v)) (i : Fin 3) (z : ℝ) :
    deriv (deriv (fun s ↦ v s i)) z = deriv (deriv v) z i := by
  rw [show deriv (fun s ↦ v s i) = fun s ↦ deriv v s i from funext (deriv_coord_E3 hv i)]
  exact deriv_coord_E3 hv' i z
private lemma diff_coord_E3 {v : ℝ → E3} (hv : Differentiable ℝ v)
    (hv' : Differentiable ℝ (deriv v)) (i : Fin 3) :
    Differentiable ℝ (fun s ↦ v s i) ∧ Differentiable ℝ (deriv (fun s ↦ v s i)) :=
  ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiable.comp hv, by
    rw [show deriv (fun s ↦ v s i) = fun s ↦ deriv v s i from funext (deriv_coord_E3 hv i)]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiable.comp hv'⟩
private lemma deriv_pressure_of_momentum_div {η : ℝ} {ν : E3} (hν : ‖ν‖ = 1)
    {v : ℝ → E3} {p f : ℝ → ℝ} (hv' : Differentiable ℝ (deriv v))
    (hmom : ∀ z, -(η • deriv (deriv v) z) + deriv p z • ν = f z • ν)
    (hdiv : ∀ z, ⟪deriv v z, ν⟫_ℝ = 0) (z : ℝ) : deriv p z = f z := by
  have hd : HasDerivAt (fun s ↦ ⟪deriv v s, ν⟫_ℝ) ⟪deriv (deriv v) z, ν⟫_ℝ z := by
    simpa using (hv' z).hasDerivAt.inner ℝ (hasDerivAt_const z ν)
  have hv2_orth : ⟪deriv (deriv v) z, ν⟫_ℝ = 0 := by
    rw [← hd.deriv, show (fun s ↦ ⟪deriv v s, ν⟫_ℝ) = fun _ ↦ (0 : ℝ) from funext hdiv]
    exact deriv_const z (0 : ℝ)
  have hdot := congrArg (fun w : E3 ↦ ⟪w, ν⟫_ℝ) (hmom z)
  rwa [inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hv2_orth, real_inner_self_eq_norm_sq, hν, one_pow, mul_zero, neg_zero,
    zero_add, mul_one, mul_one] at hdot

/-- Base elimination step for inner velocity profiles: if `-η v'' = 0` with `η > 0` and
`v(z) → 0` as `z → +∞`, then `v = 0` identically. -/
theorem innerVelocity_eq_zero_of_second_deriv_eq_zero {η : ℝ} (hη : 0 < η)
    {v : ℝ → E3} (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hode : ∀ z, -(η • deriv (deriv v) z) = 0) (htop : Tendsto v atTop (𝓝 0)) (z : ℝ) :
    v z = 0 := by
  have hv2 : ∀ t, deriv (deriv v) t = 0 := fun t ↦
    (smul_eq_zero.mp (neg_eq_zero.mp (hode t))).resolve_left hη.ne'
  ext i; obtain ⟨hvi, hvi'⟩ := diff_coord_E3 hv hv' i
  exact eq_zero_of_second_deriv_eq_zero_of_tendsto hvi hvi'
    (fun t ↦ by rw [deriv2_coord_E3 hv hv' i t, hv2 t, PiLp.zero_apply])
    (by simpa [Function.comp_def] using
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.continuousAt.tendsto).comp htop) z

/-- Forced momentum-incompressibility step: if `-η v'' + p' • ν = f • ν` and `⟪v', ν⟫ = 0` for
`η > 0` and unit normal `‖ν‖ = 1`, then `p' = f` and `v'' = 0` everywhere; moreover, if `v → 0` at
`+∞`, then `v = 0` identically. -/
theorem innerVelocity_pressure_step_with_forcing {η : ℝ} (hη : 0 < η) {ν : E3} (hν : ‖ν‖ = 1)
    {v : ℝ → E3} {p f : ℝ → ℝ} (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hmom : ∀ z, -(η • deriv (deriv v) z) + deriv p z • ν = f z • ν)
    (hdiv : ∀ z, ⟪deriv v z, ν⟫_ℝ = 0) (hv_top : Tendsto v atTop (𝓝 0)) :
    (∀ z, deriv p z = f z) ∧ (∀ z, deriv (deriv v) z = 0) ∧ (∀ z, v z = 0) := by
  have hp' := deriv_pressure_of_momentum_div hν hv' hmom hdiv
  have hv2_neg : ∀ z, -(η • deriv (deriv v) z) = 0 := fun z ↦ by
    have h := hmom z; rw [hp' z] at h; exact add_right_cancel (b := f z • ν) (by simpa using h)
  exact ⟨hp', fun z ↦ (smul_eq_zero.mp (neg_eq_zero.mp (hv2_neg z))).resolve_left hη.ne',
    innerVelocity_eq_zero_of_second_deriv_eq_zero hη hv hv' hv2_neg hv_top⟩

/-- Homogeneous momentum-incompressibility step: if `-η v'' + p' • ν = 0` and `⟪v', ν⟫ = 0` for
`η > 0` and unit normal `‖ν‖ = 1`, with `v → 0` and `p → 0` at `+∞`, then `p' = 0`, `p = 0`,
`v'' = 0`, and `v = 0` everywhere. -/
theorem innerVelocity_pressure_step_eq_zero {η : ℝ} (hη : 0 < η) {ν : E3} (hν : ‖ν‖ = 1)
    {v : ℝ → E3} {p : ℝ → ℝ} (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hp : Differentiable ℝ p) (hmom : ∀ z, -(η • deriv (deriv v) z) + deriv p z • ν = 0)
    (hdiv : ∀ z, ⟪deriv v z, ν⟫_ℝ = 0) (hv_top : Tendsto v atTop (𝓝 0))
    (hp_top : Tendsto p atTop (𝓝 0)) :
    (∀ z, deriv p z = 0) ∧ (∀ z, p z = 0) ∧ (∀ z, deriv (deriv v) z = 0) ∧ (∀ z, v z = 0) := by
  obtain ⟨hp', hv2, hv0⟩ := innerVelocity_pressure_step_with_forcing hη hν hv hv'
    (f := fun _ ↦ 0) (fun z ↦ by simpa using hmom z) hdiv hv_top
  exact ⟨hp', fun z ↦ tendsto_nhds_unique tendsto_const_nhds
    (hp_top.congr fun s ↦ is_const_of_deriv_eq_zero hp hp' s z), hv2, hv0⟩

/-- Inductive elimination of negative-order inner velocity profiles `v_k` (`-N ≤ k ≤ M`) and
pressure profiles `p_k` (`-N ≤ k ≤ M - 1`) from the leading-order momentum and incompressibility
hierarchy. -/
theorem inner_momentum_neg_order_induction {η : ℝ} (hη : 0 < η) {ν : E3} (hν : ‖ν‖ = 1)
    {N : ℕ} {M : ℤ} (hNM : -(N : ℤ) ≤ M) {v : ℤ → ℝ → E3} {p : ℤ → ℝ → ℝ}
    (hv : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ M →
      Differentiable ℝ (v k) ∧ Differentiable ℝ (deriv (v k)))
    (hv_top : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ M → Tendsto (v k) atTop (𝓝 0))
    (hp : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ M - 1 → Differentiable ℝ (p k))
    (hp_top : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ M - 1 → Tendsto (p k) atTop (𝓝 0))
    (hbase : ∀ z, -(η • deriv (deriv (v (-(N : ℤ)))) z) = 0)
    (hmom : ∀ ℓ : ℤ, -(N : ℤ) ≤ ℓ → ℓ ≤ M - 1 →
      (∀ j : ℤ, -(N : ℤ) ≤ j → j ≤ ℓ → ∀ z, v j z = 0) →
      (∀ j : ℤ, -(N : ℤ) ≤ j → j < ℓ → ∀ z, p j z = 0) →
      (∀ z, -(η • deriv (deriv (v (ℓ + 1))) z) + deriv (p ℓ) z • ν = 0) ∧
      (∀ z, ⟪deriv (v (ℓ + 1)) z, ν⟫_ℝ = 0)) :
    (∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ M → ∀ z, v k z = 0) ∧
    (∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ M - 1 → ∀ z, p k z = 0) := by
  have hind : ∀ m : ℕ, -(N : ℤ) + m ≤ M →
      (∀ j : ℤ, -(N : ℤ) ≤ j → j ≤ -(N : ℤ) + m → ∀ z, v j z = 0) ∧
      (∀ j : ℤ, -(N : ℤ) ≤ j → j < -(N : ℤ) + m → ∀ z, p j z = 0) := by
    intro m; induction m with
    | zero =>
      intro _
      have h0 := innerVelocity_eq_zero_of_second_deriv_eq_zero hη
        (hv _ le_rfl hNM).1 (hv _ le_rfl hNM).2 hbase (hv_top _ le_rfl hNM)
      exact ⟨fun j hj1 hj2 z ↦ by rw [show j = -(N : ℤ) by omega]; exact h0 z,
        fun j hj1 hj2 ↦ by omega⟩
    | succ m ih =>
      intro hm; set ℓ : ℤ := -(N : ℤ) + m
      obtain ⟨ihv, ihp⟩ := ih (by omega)
      obtain ⟨hmom_ℓ, hdiv_ℓ⟩ := hmom ℓ (by omega) (by omega) ihv ihp
      obtain ⟨-, hp_ℓ, -, hv_succ⟩ := innerVelocity_pressure_step_eq_zero hη hν
        (hv (ℓ + 1) (by omega) (by omega)).1 (hv (ℓ + 1) (by omega) (by omega)).2
        (hp ℓ (by omega) (by omega)) hmom_ℓ hdiv_ℓ
        (hv_top (ℓ + 1) (by omega) (by omega)) (hp_top ℓ (by omega) (by omega))
      exact ⟨fun j hj1 hj2 z ↦ (eq_or_lt_of_le (show j ≤ ℓ + 1 by omega)).elim
          (fun h ↦ h ▸ hv_succ z) fun h ↦ ihv j hj1 (by omega) z,
        fun j hj1 hj2 z ↦ (eq_or_lt_of_le (show j ≤ ℓ by omega)).elim
          (fun h ↦ h ▸ hp_ℓ z) fun h ↦ ihp j hj1 h z⟩
  obtain ⟨hv_all, hp_all⟩ := hind (M - -(N : ℤ)).toNat (by omega)
  exact ⟨fun k hk1 hk2 ↦ hv_all k hk1 (by omega), fun k hk1 hk2 ↦ hp_all k hk1 (by omega)⟩

/-- Leading-order inner velocity constancy and vanishing of `p_{-1}`: if
`-η v₀'' + p_{-1}' • ν = 0` and `⟪v₀', ν⟫ = 0` for `η > 0` and unit normal `‖ν‖ = 1`, with
`p_{-1} → 0` at `+∞` and `v₀` bounded on `ℝ`, then `p_{-1} = 0`, `v₀' = 0`, and `v₀` is constant
in the fast normal variable `z`. -/
theorem innerVelocity_zero_const_and_no_jump {η : ℝ} (hη : 0 < η) {ν : E3} (hν : ‖ν‖ = 1)
    {v₀ : ℝ → E3} {p_neg1 : ℝ → ℝ} (hv₀ : Differentiable ℝ v₀)
    (hv₀' : Differentiable ℝ (deriv v₀)) (hp : Differentiable ℝ p_neg1)
    (hmom : ∀ z, -(η • deriv (deriv v₀) z) + deriv p_neg1 z • ν = 0)
    (hdiv : ∀ z, ⟪deriv v₀ z, ν⟫_ℝ = 0) (hp_top : Tendsto p_neg1 atTop (𝓝 0))
    (hv₀_bdd : ∃ M : ℝ, ∀ z, ‖v₀ z‖ ≤ M) :
    (∀ z, p_neg1 z = 0) ∧ (∀ z, deriv v₀ z = 0) ∧ (∀ z₁ z₂, v₀ z₁ = v₀ z₂) := by
  have hp' : ∀ z, deriv p_neg1 z = 0 := deriv_pressure_of_momentum_div hν hv₀'
    (f := fun _ ↦ 0) (fun z ↦ by simpa using hmom z) hdiv
  have hv2 : ∀ z, deriv (deriv v₀) z = 0 := fun z ↦ by
    have h := hmom z; rw [hp' z, zero_smul, add_zero] at h
    exact (smul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hη.ne'
  rcases hv₀_bdd with ⟨M, hM⟩
  have hv1 : ∀ z, deriv v₀ z = 0 := fun z ↦ by
    ext i; obtain ⟨hvi, hvi'⟩ := diff_coord_E3 hv₀ hv₀' i
    rw [← deriv_coord_E3 hv₀ i z]
    exact deriv_eq_zero_of_second_deriv_eq_zero_of_bdd hvi hvi'
      (fun s ↦ by rw [deriv2_coord_E3 hv₀ hv₀' i s, hv2 s, PiLp.zero_apply])
      ⟨M, fun s ↦ le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v₀ s) i) (hM s)⟩ z
  exact ⟨fun z ↦ tendsto_nhds_unique tendsto_const_nhds
    (hp_top.congr fun s ↦ is_const_of_deriv_eq_zero hp hp' s z),
    hv1, fun z₁ z₂ ↦ is_const_of_deriv_eq_zero hv₀ hv1 z₁ z₂⟩

/-- No-jump condition for the leading-order outer velocity across the interface: if `v₀` is
constant in `z` and matches one-sided outer limits `v_plus` at `+∞` and `v_minus` at `-∞`, then
`v_plus = v_minus`. -/
theorem outerVelocity_no_jump {v₀ : ℝ → E3} {v_plus v_minus : E3}
    (hconst : ∀ z₁ z₂, v₀ z₁ = v₀ z₂)
    (hplus : Tendsto v₀ atTop (𝓝 v_plus)) (hminus : Tendsto v₀ atBot (𝓝 v_minus)) :
    v_plus = v_minus :=
  (tendsto_nhds_unique hplus (tendsto_const_nhds.congr fun z ↦ (hconst z 0).symm)).trans
    (tendsto_nhds_unique hminus (tendsto_const_nhds.congr fun z ↦ (hconst z 0).symm)).symm

end InnerVelocityPressure

/-! ### Section 6: Leading-order optimal profile derivation -/

section OptimalProfileDerivation

/-- One-dimensional Allen–Cahn profile residual `f(z) = φ₀''(z) - W'(φ₀(z))`. -/
noncomputable def innerAllenCahnResidual (φ₀ : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv φ₀) z - doubleWellDeriv (φ₀ z)
lemma innerAllenCahnResidual_def (φ₀ : ℝ → ℝ) (z : ℝ) :
    innerAllenCahnResidual φ₀ z = deriv (deriv φ₀) z - doubleWellDeriv (φ₀ z) := rfl

/-- Fourth-order 1D Willmore profile operator
`g(z) = f''(z) - f(z) * W''(φ₀(z))` where `f = innerAllenCahnResidual φ₀`. -/
noncomputable def innerWillmoreProfileOp (φ₀ : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv (innerAllenCahnResidual φ₀)) z -
    innerAllenCahnResidual φ₀ z * doubleWellDeriv2 (φ₀ z)
lemma innerWillmoreProfileOp_def (φ₀ : ℝ → ℝ) (z : ℝ) :
    innerWillmoreProfileOp φ₀ z =
      deriv (deriv (innerAllenCahnResidual φ₀)) z -
        innerAllenCahnResidual φ₀ z * doubleWellDeriv2 (φ₀ z) := rfl

private lemma contDiff_innerAllenCahnResidual {φ₀ : ℝ → ℝ} (hφ₀ : ContDiff ℝ 6 φ₀) :
    ContDiff ℝ 4 (innerAllenCahnResidual φ₀) := by
  have h2 := ((hφ₀.of_le (by norm_num : (5 : WithTop ℕ∞) + 1 ≤ 6)).deriv'.of_le
    (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).deriv'
  rw [show innerAllenCahnResidual φ₀ = fun z ↦ deriv (deriv φ₀) z - doubleWellDeriv (φ₀ z) from
    funext (innerAllenCahnResidual_def φ₀)]
  exact h2.sub (contDiff_doubleWellDeriv.comp (hφ₀.of_le (by norm_num)))
private lemma contDiff_innerWillmoreProfileOp {φ₀ : ℝ → ℝ} (hφ₀ : ContDiff ℝ 6 φ₀) :
    ContDiff ℝ 2 (innerWillmoreProfileOp φ₀) := by
  have hf4 := contDiff_innerAllenCahnResidual hφ₀
  have hf2 := ((hf4.of_le (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).deriv'.of_le
    (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).deriv'
  rw [show innerWillmoreProfileOp φ₀ = fun z ↦ deriv (deriv (innerAllenCahnResidual φ₀)) z -
      innerAllenCahnResidual φ₀ z * doubleWellDeriv2 (φ₀ z) from
    funext (innerWillmoreProfileOp_def φ₀)]
  exact hf2.sub ((hf4.of_le (by norm_num)).mul
    (contDiff_doubleWellDeriv2.comp (hφ₀.of_le (by norm_num))))

private lemma tendsto_deriv_atTop_zero_of_mvt {f : ℝ → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (htop : Tendsto f atTop (𝓝 c)) (hd2 : Tendsto (deriv (deriv f)) atTop (𝓝 0)) :
    Tendsto (deriv f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hdiff_top : Tendsto (fun z : ℝ ↦ f (z + 1) - f z) atTop (𝓝 0) := by
    simpa [sub_self] using
      (htop.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub htop
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hdiff_top) (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hd2) (ε / 2) (half_pos hε)
  refine ⟨max M₁ M₂, fun z hz ↦ ?_⟩
  obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope f (by linarith : z < z + 1)
    hf.continuous.continuousOn hf.differentiableOn
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (deriv f) hη.1
    hf'.continuous.continuousOn hf'.differentiableOn
  have hξ_s : deriv f z = (f (z + 1) - f z) - deriv (deriv f) ξ * (η - z) := by
    linarith [show deriv f η = f (z + 1) - f z by rw [hη_eq]; ring,
      (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hη.1))).mp hξ_eq]
  have hle : |deriv f z| ≤ |f (z + 1) - f z| + |deriv (deriv f) ξ| := by
    have hlen : |η - z| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hη.1)]; linarith [hη.2]
    calc |deriv f z| ≤ |f (z + 1) - f z| + |deriv (deriv f) ξ| * |η - z| := by
          rw [hξ_s, ← abs_mul]; exact abs_sub _ _
      _ ≤ |f (z + 1) - f z| + |deriv (deriv f) ξ| := by nlinarith [abs_nonneg (deriv (deriv f) ξ)]
  have h1 := hM₁ z (le_trans (le_max_left _ _) hz)
  have h2 := hM₂ ξ (le_trans (le_trans (le_max_right _ _) hz) hξ.1.le)
  rw [Real.dist_eq, sub_zero] at h1 h2 ⊢; linarith

private lemma eq_zero_of_linear_second_deriv_ivp {f a : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) (ha : Continuous a)
    (hode : ∀ z, deriv (deriv f) z = a z * f z) (h0 : f 0 = 0) (hd0 : deriv f 0 = 0) (z : ℝ) :
    f z = 0 := by
  set R : ℝ := |z| + 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.continuousOn (s := Set.Icc (-R) R))
  set K : NNReal := ⟨max M 1, by positivity⟩
  have hlip : ∀ t ∈ Set.Ioo (-R) R,
      LipschitzOnWith K (fun p : ℝ × ℝ ↦ (p.2, a t * p.1)) Set.univ := fun t ht ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro p _ q _
    simp only [Prod.dist_eq, Real.dist_eq, K]
    change max |p.2 - q.2| |a t * p.1 - a t * q.1| ≤ max M 1 * max |p.1 - q.1| |p.2 - q.2|
    refine max_le ?_ ?_
    · nlinarith [le_max_right M 1, le_max_right |p.1 - q.1| |p.2 - q.2|, abs_nonneg (p.2 - q.2)]
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hM t (Ioo_subset_Icc_self ht))
        (le_max_left M 1)) (le_max_left _ _) (abs_nonneg _) (by positivity)
  have heq := ODE_solution_unique_of_mem_Icc (a := -R) (b := R) (t₀ := 0)
    (v := fun t (p : ℝ × ℝ) ↦ (p.2, a t * p.1)) (s := fun _ ↦ Set.univ) hlip
    ⟨by linarith [abs_nonneg z], by linarith [abs_nonneg z]⟩
    (hf.continuous.prodMk hf'.continuous).continuousOn
    (fun t _ ↦ HasDerivAt.prodMk (hf t).hasDerivAt (hode t ▸ (hf' t).hasDerivAt))
    (fun _ _ ↦ Set.mem_univ _) continuousOn_const
    (fun t _ ↦ by
      simpa using HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ)))
    (fun _ _ ↦ Set.mem_univ _) (Prod.ext h0 hd0 : (f 0, deriv f 0) = ((0 : ℝ), (0 : ℝ)))
  exact congrArg Prod.fst (heq ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩)

/-- First reduction of the sixth-order leading-order phase-field equation: if `g'' = 0` everywhere
for `g = innerWillmoreProfileOp φ₀` and `g(z) → 0` as `z → +∞`, then `g = 0` everywhere. -/
theorem innerPhaseField_fourth_order_eq_zero {φ₀ : ℝ → ℝ} (hφ₀ : ContDiff ℝ 6 φ₀)
    (h6 : ∀ z, deriv (deriv (innerWillmoreProfileOp φ₀)) z = 0)
    (hg_top : Tendsto (innerWillmoreProfileOp φ₀) atTop (𝓝 0)) (z : ℝ) :
    innerWillmoreProfileOp φ₀ z = 0 := by
  have hg2 := contDiff_innerWillmoreProfileOp hφ₀
  exact eq_zero_of_second_deriv_eq_zero_of_tendsto (hg2.differentiable (by norm_num))
    (((hg2.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).deriv').differentiable (by norm_num))
    h6 hg_top z

/-- Optimal-profile uniqueness from the sixth-order leading-order phase-field ODE: any `C⁶`
solution `φ₀` of `(innerWillmoreProfileOp φ₀)'' = 0` with `g → 0`, `f → 0`, and `φ₀ → 1` at
`+∞`, centered and inflected transversely at the interface (`φ₀(0) = 0`, `φ₀''(0) = 0`,
`φ₀'(0) ≠ 0`), satisfies `g = 0`, `f = 0`, and `φ₀ = PhaseField.optimalProfile` everywhere. -/
theorem innerPhaseField_zero_eq_optimalProfile {φ₀ : ℝ → ℝ} (hφ₀ : ContDiff ℝ 6 φ₀)
    (h6 : ∀ z, deriv (deriv (innerWillmoreProfileOp φ₀)) z = 0)
    (hg_top : Tendsto (innerWillmoreProfileOp φ₀) atTop (𝓝 0))
    (hf_top : Tendsto (innerAllenCahnResidual φ₀) atTop (𝓝 0))
    (h0 : φ₀ 0 = 0) (hd2_0 : deriv (deriv φ₀) 0 = 0) (hd1_0 : deriv φ₀ 0 ≠ 0)
    (htop : Tendsto φ₀ atTop (𝓝 1)) :
    (∀ z, innerWillmoreProfileOp φ₀ z = 0) ∧ (∀ z, innerAllenCahnResidual φ₀ z = 0) ∧
    (∀ z, φ₀ z = PhaseField.optimalProfile z) := by
  have hg0 := innerPhaseField_fourth_order_eq_zero hφ₀ h6 hg_top
  set f : ℝ → ℝ := innerAllenCahnResidual φ₀
  have hf4 := contDiff_innerAllenCahnResidual hφ₀
  have hf_d : Differentiable ℝ f := hf4.differentiable (by norm_num)
  have hf'_d := ((hf4.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 4)).deriv').differentiable
    (by norm_num)
  have hφ_d := hφ₀.differentiable (by norm_num)
  have hφ'_cd := (hφ₀.of_le (by norm_num : (5 : WithTop ℕ∞) + 1 ≤ 6)).deriv'
  have hφ'_d := hφ'_cd.differentiable (by norm_num)
  have hφ''_d := ((hφ'_cd.of_le (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).deriv').differentiable
    (by norm_num)
  have hf_ode : ∀ z, deriv (deriv f) z = doubleWellDeriv2 (φ₀ z) * f z := fun z ↦ by
    have h := hg0 z; rw [innerWillmoreProfileOp_def] at h; linarith
  have hφ''_eq : deriv (deriv φ₀) = fun z ↦ doubleWellDeriv (φ₀ z) + f z :=
    funext fun z ↦ by dsimp only [f]; rw [innerAllenCahnResidual_def]; ring
  have hφ'''_eq : ∀ z, deriv (deriv (deriv φ₀)) z =
      doubleWellDeriv2 (φ₀ z) * deriv φ₀ z + deriv f z := fun z ↦ by
    rw [hφ''_eq]; exact (((hasDerivAt_doubleWellDeriv (φ₀ z)).comp z
      (hφ_d z).hasDerivAt).fun_add (hf_d z).hasDerivAt).deriv
  set H : ℝ → ℝ := fun z ↦ deriv f z * deriv φ₀ z - f z * deriv (deriv φ₀) z + f z ^ 2 / 2
  have hH_d : ∀ z, HasDerivAt H 0 z := fun z ↦
    ((((hf'_d z).hasDerivAt.fun_mul (hφ'_d z).hasDerivAt).fun_sub
      ((hf_d z).hasDerivAt.fun_mul (hφ''_d z).hasDerivAt)).fun_add
      (((hf_d z).hasDerivAt.fun_pow 2).div_const 2)).congr_deriv
      (by rw [hf_ode z, hφ'''_eq z]; norm_num; ring)
  have hφ''_top : Tendsto (deriv (deriv φ₀)) atTop (𝓝 0) := by
    have hc := ((contDiff_doubleWellDeriv (n := ⊤)).continuous.continuousAt (x := 1)).tendsto
    rw [show doubleWellDeriv 1 = 0 by rw [doubleWellDeriv_def]; norm_num] at hc
    rw [hφ''_eq]; simpa [add_zero] using (hc.comp htop).add hf_top
  have hf''_top : Tendsto (deriv (deriv f)) atTop (𝓝 0) := by
    have hc := ((contDiff_doubleWellDeriv2 (n := ⊤)).continuous.continuousAt (x := 1)).tendsto
    rw [show doubleWellDeriv2 1 = 2 by rw [doubleWellDeriv2_def]; norm_num] at hc
    simpa [mul_zero] using ((hc.comp htop).mul hf_top).congr fun z ↦ (hf_ode z).symm
  have hH_top : Tendsto H atTop (𝓝 0) := by
    simpa [mul_zero, sub_zero, zero_pow two_ne_zero, zero_div, add_zero] using
      (((tendsto_deriv_atTop_zero_of_mvt hf_d hf'_d hf_top hf''_top).mul
        (tendsto_deriv_atTop_zero_of_mvt hφ_d hφ'_d htop hφ''_top)).sub
        (hf_top.mul hφ''_top)).add ((hf_top.pow 2).div_const 2)
  have hH0 : H 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hH_top.congr fun s ↦ is_const_of_deriv_eq_zero (fun t ↦ (hH_d t).differentiableAt)
      (fun t ↦ (hH_d t).deriv) s 0)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [innerAllenCahnResidual_def, hd2_0, h0, doubleWellDeriv_def]; norm_num
  have hfd0 : deriv f 0 = 0 := by
    dsimp only [H] at hH0; rw [hf0] at hH0
    exact (mul_eq_zero.mp (by linarith : deriv f 0 * deriv φ₀ 0 = 0)).resolve_right hd1_0
  have hf_zero := eq_zero_of_linear_second_deriv_ivp hf_d hf'_d
    ((contDiff_doubleWellDeriv2 (n := ⊤)).continuous.comp hφ_d.continuous) hf_ode hf0 hfd0
  exact ⟨hg0, hf_zero, eq_optimalProfile_of_ode (hφ₀.of_le (by norm_num))
    (fun z ↦ sub_eq_zero.mp (hf_zero z)) h0 htop⟩

end OptimalProfileDerivation

/-! ### Section 7: Leading-order species elimination -/

section InnerSpecies

/-- Leading-order normal constancy for a species density `ρ₀`: for diffusivity `η_a > 0`, if
`((q')² * η_a * ρ₀')' = 0` everywhere and `ρ₀'` is bounded, then `ρ₀' = 0` and `ρ₀` is constant
in the fast normal variable `z`. -/
theorem innerSpecies_zero_deriv_eq_zero {η_a : ℝ} (hη : 0 < η_a) {ρ₀ : ℝ → ℝ}
    (hρ₀ : Differentiable ℝ ρ₀) (hρ₀' : Differentiable ℝ (deriv ρ₀))
    (hode : ∀ z, deriv (fun s ↦ optimalProfileDeriv s ^ 2 * η_a * deriv ρ₀ s) z = 0)
    (hbdd : ∃ M : ℝ, ∀ z, |deriv ρ₀ z| ≤ M) :
    (∀ z, deriv ρ₀ z = 0) ∧ (∀ z₁ z₂, ρ₀ z₁ = ρ₀ z₂) := by
  have hw : ∀ t, deriv (fun s ↦ optimalProfileDeriv s ^ 2 * deriv ρ₀ s) t = 0 := fun t ↦ by
    have h0 := hode t
    rw [show (fun s ↦ optimalProfileDeriv s ^ 2 * η_a * deriv ρ₀ s) =
        fun s ↦ η_a * (optimalProfileDeriv s ^ 2 * deriv ρ₀ s) from funext fun s ↦ by ring,
      deriv_const_mul_field] at h0
    exact (mul_eq_zero.mp h0).resolve_left hη.ne'
  have hd0 := deriv_eq_zero_of_weighted_deriv_zero hρ₀' hw hbdd
  exact ⟨hd0, fun z₁ z₂ ↦ is_const_of_deriv_eq_zero hρ₀ hd0 z₁ z₂⟩

/-- Elimination of a negative-order inner species profile `ρ_ℓ`: for diffusivity `η_a > 0`, if
`((q')² * η_a * ρ_ℓ')' = 0` everywhere, `ρ_ℓ'` is bounded, and `ρ_ℓ(z) → 0` as `z → +∞`, then
`ρ_ℓ = 0` identically. -/
theorem innerSpecies_neg_order_eq_zero {η_a : ℝ} (hη : 0 < η_a) {ρ_ℓ : ℝ → ℝ}
    (hρ : Differentiable ℝ ρ_ℓ) (hρ' : Differentiable ℝ (deriv ρ_ℓ))
    (hode : ∀ z, deriv (fun s ↦ optimalProfileDeriv s ^ 2 * η_a * deriv ρ_ℓ s) z = 0)
    (hbdd : ∃ M : ℝ, ∀ z, |deriv ρ_ℓ z| ≤ M) (htop : Tendsto ρ_ℓ atTop (𝓝 0)) (z : ℝ) :
    ρ_ℓ z = 0 :=
  tendsto_nhds_unique tendsto_const_nhds
    (htop.congr fun s ↦ (innerSpecies_zero_deriv_eq_zero hη hρ hρ' hode hbdd).2 s z)

/-- Inductive elimination of all negative-order inner species profiles `ρ_k` (`-N ≤ k ≤ -1`) from
the leading-order weighted diffusion hierarchy. -/
theorem innerSpecies_neg_order_induction {η_a : ℝ} (hη : 0 < η_a) {N : ℕ} {ρ : ℤ → ℝ → ℝ}
    (hρ : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ -1 →
      Differentiable ℝ (ρ k) ∧ Differentiable ℝ (deriv (ρ k)))
    (hbdd : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ -1 → ∃ M : ℝ, ∀ z, |deriv (ρ k) z| ≤ M)
    (htop : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ -1 → Tendsto (ρ k) atTop (𝓝 0))
    (hode : ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ -1 →
      (∀ j : ℤ, -(N : ℤ) ≤ j → j < k → ∀ z, ρ j z = 0) →
      ∀ z, deriv (fun s ↦ (optimalProfileDeriv s ^ 2 / 2 + doubleWell (optimalProfile s)) *
        η_a * deriv (ρ k) s) z = 0) :
    ∀ k : ℤ, -(N : ℤ) ≤ k → k ≤ -1 → ∀ z, ρ k z = 0 := by
  have haux : ∀ i : ℕ, ∀ k : ℤ, k = -(N : ℤ) + i → k ≤ -1 → ∀ z, ρ k z = 0 := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro k hk_eq hk_hi z
      have hk_lo : -(N : ℤ) ≤ k := by omega
      have hlt : ∀ j : ℤ, -(N : ℤ) ≤ j → j < k → ∀ s, ρ j s = 0 := fun j hj1 hjk s ↦
        ih (j - -(N : ℤ)).toNat (by omega) j (by omega) (by omega) s
      have hode_k : ∀ s, deriv (fun u ↦ optimalProfileDeriv u ^ 2 * η_a * deriv (ρ k) u) s = 0 :=
        fun s ↦ by simpa [ginzburgLandauProfile_eq_deriv_sq] using hode k hk_lo hk_hi hlt s
      exact innerSpecies_neg_order_eq_zero hη (hρ k hk_lo hk_hi).1 (hρ k hk_lo hk_hi).2
        hode_k (hbdd k hk_lo hk_hi) (htop k hk_lo hk_hi) z
  intro k hk1 hk2 z; exact haux (k - -(N : ℤ)).toNat k (by omega) hk2 z

end InnerSpecies

end Papers.arxiv_2302_04612
