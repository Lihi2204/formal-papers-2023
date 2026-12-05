module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2307_00906.Defs
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile.Finite

/-!
# Particle-Based Calibration, Empirical Wasserstein Identity, and Optimal Parameter Existence

Formalization of the Appendix particle calibration scheme and the empirical discrepancy metrics for
Giacomo Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for opinion dynamics
with social network contacts"*, `arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025), 264–290),
proved under standard Lean axioms.

## Main results

* **Asymptotic DSMC particle step and Nanbu opinion update**: `dsmcDensityStep_nonneg`,
  `dsmcDensityStep_integrable`, `dsmcDensityStep_integral_eq`, and `dsmcDensityStep_nanbu`
  establish nonnegativity preservation, total mass conservation over `stateMeasure`, and reduction
  to the gain operator when $\Delta t = \epsilon$; `nanbuOpinionStep_eq_opinionPost`,
  `nanbuOpinionStep_zero_noise_mem_Icc`, `nanbuOpinionStep_pair_mean_eq`, and
  `not_literalNanbuAlgorithmStep_mem_Icc` formalize the Algorithm 1 opinion update rule, its
  $[-1, 1]$ invariance and pair-mean conservation, and the counterexample for literal Algorithm 1
  omitting the $(v_{i_*}^n - v_i^n)$ factor.
* **One-dimensional empirical $p$-Wasserstein sorted-sample formula**:
  `quantile_empiricalMeasureOfFintype_eq` evaluates the empirical quantile function on each
  subinterval $(k/N, (k+1)/N)$, and
  `empiricalWassersteinDiscrepancy_eq_ofReal_sortedSampleDiscrepancy`,
  `toReal_empiricalWassersteinDiscrepancy_eq`, `toReal_empiricalWassersteinDiscrepancy_eq_sort`,
  `empiricalWassersteinDiscrepancy_eq_zero_iff`, and `empiricalWassersteinDiscrepancy_comp_equiv`
  prove the exact sorted-sample identity, permutation invariance, and multiset separation.
* **$L^p$ opinion discrepancy**: `lpOpinionDiscrepancy_nonneg`, `lpOpinionDiscrepancy_comm`,
  `lpOpinionDiscrepancy_eq_eLpNorm_rpow`, and `lpOpinionDiscrepancy_eq_zero_iff` relate the
  $[-1, 1]$ density discrepancy to `eLpNorm` and prove vanishing iff almost-everywhere equality.
* **Constrained parameter calibration**: `exists_isMinOn_multiTimeCalibrationLoss` establishes
  global minimizer existence on any nonempty compact parameter set $\Theta \subseteq \mathbb{R}^4$,
  instantiated on the concrete admissible parameter boxes `test4ParameterBox` and
  `test5ParameterBox`.

## Source correspondence

* Section 4 (`\label{test4}`, `\label{test5}`): admissible parameter boxes $\Theta$ on lines 808
  and 856.
* Section 6 (`\label{sec:appendix}`): `\label{eq:dsmc}`, `\label{nanbu}`, `\label{eq:wass_1db}`,
  `\label{eq:wass_1d}`, `\label{eq:wass_1dc}`.
-/

public section

namespace Papers.arxiv_2307_00906

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Asymptotic DSMC particle-based scheme -/

/-- The asymptotic DSMC density update preserves nonnegativity whenever $0 < \Delta t \le \epsilon$
and both the current density $f$ and the gain density $Q^+$ are nonnegative. -/
theorem dsmcDensityStep_nonneg {Δt ε : ℝ} (hΔt : 0 < Δt) (hle : Δt ≤ ε)
    {f Qplus : ℝ → ℝ → ℝ} {v c : ℝ} (hf : 0 ≤ f v c) (hQ : 0 ≤ Qplus v c) :
    0 ≤ dsmcDensityStep Δt ε f Qplus v c := by
  rw [dsmcDensityStep_apply]
  have hε : 0 < ε := hΔt.trans_le hle
  have h1 : 0 ≤ 1 - Δt / ε := sub_nonneg.mpr ((div_le_one hε).mpr hle)
  have h2 : 0 ≤ Δt / ε := div_nonneg hΔt.le hε.le
  exact add_nonneg (mul_nonneg h1 hf) (mul_nonneg h2 hQ)

/-- The asymptotic DSMC density update preserves integrability over $[-1, 1] \times (0, \infty)$. -/
theorem dsmcDensityStep_integrable {Δt ε : ℝ} {f Qplus : ℝ → ℝ → ℝ}
    (hf_int : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2) stateMeasure)
    (hQ_int : Integrable (fun z : ℝ × ℝ ↦ Qplus z.1 z.2) stateMeasure) :
    Integrable (fun z : ℝ × ℝ ↦ dsmcDensityStep Δt ε f Qplus z.1 z.2) stateMeasure := by
  simp_rw [dsmcDensityStep_apply]
  exact (hf_int.const_mul (1 - Δt / ε)).add (hQ_int.const_mul (Δt / ε))

/-- Total mass conservation for the asymptotic DSMC update: when $f$ and $Q^+$ are integrable
with unit total mass over $[-1, 1] \times (0, \infty)$ and $\epsilon \neq 0$, the updated density
also has unit total mass. -/
theorem dsmcDensityStep_integral_eq {Δt ε : ℝ} (hε : ε ≠ 0) {f Qplus : ℝ → ℝ → ℝ}
    (hf_int : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2) stateMeasure)
    (hQ_int : Integrable (fun z : ℝ × ℝ ↦ Qplus z.1 z.2) stateMeasure)
    (hf_mass : ∫ z, f z.1 z.2 ∂stateMeasure = 1)
    (hQ_mass : ∫ z, Qplus z.1 z.2 ∂stateMeasure = 1) :
    ∫ z, dsmcDensityStep Δt ε f Qplus z.1 z.2 ∂stateMeasure = 1 := by
  simp_rw [dsmcDensityStep_apply]
  rw [integral_add (hf_int.const_mul _) (hQ_int.const_mul _),
    integral_const_mul, integral_const_mul, hf_mass, hQ_mass]
  field_simp
  ring

/-- In the Nanbu regime $\Delta t = \epsilon$ with $\epsilon \neq 0$, the DSMC convex combination
reduces identically to the gain density $Q^+$. -/
theorem dsmcDensityStep_nanbu {ε : ℝ} (hε : ε ≠ 0) (f Qplus : ℝ → ℝ → ℝ) (v c : ℝ) :
    dsmcDensityStep ε ε f Qplus v c = Qplus v c := by
  rw [dsmcDensityStep_apply, div_self hε, sub_self, zero_mul, zero_add, one_mul]

/-- Faithful Algorithm 1 (Nanbu) binary opinion update under quasi-invariant scaling
$\alpha \mapsto \epsilon \alpha$ and $\sigma \mapsto \sqrt{\epsilon}\sigma$:
$v' = v + \epsilon \alpha P(v, v_*, c, c_*)(v_* - v) + \sqrt{\epsilon}\sigma D(v, c)\xi$. -/
noncomputable def nanbuOpinionStep (ε α σ : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (v vStar c cStar ξ : ℝ) : ℝ :=
  v + ε * α * P v vStar c cStar * (vStar - v) + √ε * σ * D v c * ξ

theorem nanbuOpinionStep_def (ε α σ : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (v vStar c cStar ξ : ℝ) :
    nanbuOpinionStep ε α σ P D v vStar c cStar ξ =
      v + ε * α * P v vStar c cStar * (vStar - v) + √ε * σ * D v c * ξ := by rfl

/-- The faithful Algorithm 1 opinion update coincides with `opinionPost` at scaled alignment rate
$\epsilon \alpha$ and noise realization $\sqrt{\epsilon}\sigma \xi$. -/
theorem nanbuOpinionStep_eq_opinionPost (ε α σ : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (v vStar c cStar ξ : ℝ) :
    nanbuOpinionStep ε α σ P D v vStar c cStar ξ =
      opinionPost (ε * α) P D v vStar c cStar (√ε * σ * ξ) := by
  rw [nanbuOpinionStep_def, opinionPost_apply]; ring

/-- Under zero diffusion ($\xi = 0$) and $0 \le \epsilon \alpha P(v, v_*, c, c_*) \le 1$, the
faithful Nanbu opinion step preserves $[-1, 1]$. -/
theorem nanbuOpinionStep_zero_noise_mem_Icc {ε α σ v vStar c cStar : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hvStar : vStar ∈ Icc (-1 : ℝ) 1)
    (hγ0 : 0 ≤ ε * α * P v vStar c cStar) (hγ1 : ε * α * P v vStar c cStar ≤ 1) :
    nanbuOpinionStep ε α σ P D v vStar c cStar 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [nanbuOpinionStep_def, mul_zero, add_zero]
  rcases hv with ⟨_, _⟩; rcases hvStar with ⟨_, _⟩
  constructor <;> nlinarith

/-- Pairwise mean opinion conservation for the zero-diffusion Nanbu update when the propensity
satisfies $P(v, v_*, c, c_*) = P(v_*, v, c_*, c)$. -/
theorem nanbuOpinionStep_pair_mean_eq {ε α σ v vStar c cStar : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hSymm : P v vStar c cStar = P vStar v cStar c) :
    (nanbuOpinionStep ε α σ P D v vStar c cStar 0 +
        nanbuOpinionStep ε α σ P D vStar v cStar c 0) / 2 =
      (v + vStar) / 2 := by
  rw [nanbuOpinionStep_def, nanbuOpinionStep_def, hSymm]; ring

/-- Literal opinion update displayed in Algorithm 1 (`\label{nanbu}`, lines 973–974), which omits
the alignment factor $(v_{i_*}^n - v_i^n)$. -/
noncomputable def literalNanbuAlgorithmStep (ε α σ : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (v vStar c cStar ξ : ℝ) : ℝ :=
  v + ε * α * P v vStar c cStar + √ε * σ * D v c * ξ

theorem literalNanbuAlgorithmStep_def (ε α σ : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (v vStar c cStar ξ : ℝ) :
    literalNanbuAlgorithmStep ε α σ P D v vStar c cStar ξ =
      v + ε * α * P v vStar c cStar + √ε * σ * D v c * ξ := by rfl

/-- Counterexample showing that the literal Algorithm 1 display omitting $(v_{i_*}^n - v_i^n)$
pushes two consensus agents at $v = v_* = 1$ with zero noise ($\xi = 0$) and unit propensity
$P \equiv 1$ outside $[-1, 1]$ for any $\epsilon, \alpha > 0$, whereas the faithful update preserves
$v' = 1 \in [-1, 1]$. -/
theorem not_literalNanbuAlgorithmStep_mem_Icc {ε α σ c cStar : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (D : ℝ → ℝ → ℝ) :
    let P : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
    1 < literalNanbuAlgorithmStep ε α σ P D 1 1 c cStar 0 ∧
      literalNanbuAlgorithmStep ε α σ P D 1 1 c cStar 0 ∉ Icc (-1 : ℝ) 1 ∧
      nanbuOpinionStep ε α σ P D 1 1 c cStar 0 = 1 := by
  intro P
  have hlt : 1 < literalNanbuAlgorithmStep ε α σ P D 1 1 c cStar 0 := by
    rw [literalNanbuAlgorithmStep_def]; dsimp only [P]
    nlinarith [mul_pos hε hα]
  refine ⟨hlt, fun hmem ↦ by linarith [hmem.2], ?_⟩
  rw [nanbuOpinionStep_def]; ring

/-! ### Part 2: Exact 1D empirical $p$-Wasserstein sorted-sample identity -/

private noncomputable def unitSubinterval (N : ℕ) (k : Fin N) : Set ℝ :=
  Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N)

private lemma unitSubinterval_subset_Ioo {N : ℕ} [NeZero N] (k : Fin N) :
    unitSubinterval N k ⊆ Ioo (0 : ℝ) 1 := by
  intro u hu
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.val
  have hk_lt : (k : ℕ) + 1 ≤ N := k.isLt
  have hk1_le : ((k : ℝ) + 1) / N ≤ 1 := by
    rw [div_le_one hN]
    exact_mod_cast hk_lt
  exact ⟨(div_nonneg hk_nonneg hN.le).trans_lt hu.1, hu.2.trans_le hk1_le⟩

private lemma pairwiseDisjoint_unitSubinterval (N : ℕ) [NeZero N] :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) (unitSubinterval N) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro u hui huj
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hi1_le_j : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hsep : ((i : ℝ) + 1) / N ≤ (j : ℝ) / N := div_le_div_of_nonneg_right hi1_le_j hN.le
    linarith [hui.2, huj.1]
  · have hj1_le_i : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hsep : ((j : ℝ) + 1) / N ≤ (i : ℝ) / N := div_le_div_of_nonneg_right hj1_le_i hN.le
    linarith [huj.2, hui.1]

private lemma volume_unitSubinterval {N : ℕ} [NeZero N] (k : Fin N) :
    volume (unitSubinterval N k) = ENNReal.ofReal ((N : ℝ)⁻¹) := by
  rw [unitSubinterval, Real.volume_Ioo]
  congr 1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  ring

private lemma Ioo_zero_one_ae_eq_iUnion_unitSubinterval (N : ℕ) [NeZero N] :
    Ioo (0 : ℝ) 1 =ᵐ[volume] ⋃ k ∈ (Finset.univ : Finset (Fin N)), unitSubinterval N k := by
  have hsub : (⋃ k ∈ (Finset.univ : Finset (Fin N)), unitSubinterval N k) ⊆ Ioo (0 : ℝ) 1 := by
    refine iUnion₂_subset fun k _ ↦ unitSubinterval_subset_Ioo k
  have hdiff_sub :
      Ioo (0 : ℝ) 1 \ (⋃ k ∈ (Finset.univ : Finset (Fin N)), unitSubinterval N k) ⊆
        ((Finset.univ : Finset (Fin N)).image (fun k : Fin N ↦ (k : ℝ) / N) : Set ℝ) := by
    intro u ⟨hu, hnot⟩
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hmul_nonneg : 0 ≤ u * N := mul_nonneg hu.1.le hN.le
    have hmul_lt : u * N < N := by simpa using mul_lt_mul_of_pos_right hu.2 hN
    set m : ℕ := ⌊u * N⌋₊
    have hm_le : (m : ℝ) ≤ u * N := Nat.floor_le hmul_nonneg
    have hm_lt_succ : u * N < (m : ℝ) + 1 := Nat.lt_floor_add_one (u * N)
    have hm_lt_N : m < N := by
      have hm_real : (m : ℝ) < N := hm_le.trans_lt hmul_lt
      exact_mod_cast hm_real
    let k : Fin N := ⟨m, hm_lt_N⟩
    have hle : (k : ℝ) / N ≤ u := (div_le_iff₀ hN).mpr hm_le
    have hlt : u < ((k : ℝ) + 1) / N := (lt_div_iff₀ hN).mpr hm_lt_succ
    have hnot_lt : ¬ (k : ℝ) / N < u := fun hlt' ↦
      hnot (mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hlt', hlt⟩)
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
    exact ⟨k, le_antisymm hle (not_lt.mp hnot_lt)⟩
  have hnull :
      volume (Ioo (0 : ℝ) 1 \ (⋃ k ∈ (Finset.univ : Finset (Fin N)), unitSubinterval N k)) = 0 :=
    measure_mono_null hdiff_sub ((Finset.finite_toSet _).measure_zero volume)
  rw [ae_eq_set]
  exact ⟨hnull, measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp)⟩

/-- For any finite real sample $v : \mathrm{Fin}\,N \to \mathbb{R}$ and any sorting permutation
$\pi$ making $v \circ \pi$ monotone, the quantile of the empirical probability measure on each
open subinterval $(k/N, (k+1)/N)$ equals the $k$-th order statistic $v(\pi(k))$. -/
theorem quantile_empiricalMeasureOfFintype_eq {N : ℕ} [NeZero N] (v : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (hπ : Monotone (v ∘ π)) {k : Fin N} {u : ℝ}
    (hu : u ∈ Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N)) :
    (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ).quantile u = v (π k) := by
  let _ : MeasurableSpace (Fin N) := ⊤
  have _ : MeasurableSingletonClass (Fin N) := ⟨fun _ ↦ trivial⟩
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := unitSubinterval_subset_Ioo k hu
  rw [TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn,
    TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff v hu01, Fintype.card_fin]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  constructor
  · have hcard_eq :
        (Finset.univ.filter fun i : Fin N ↦ v i < v (π k)).card =
          (Finset.univ.filter fun i : Fin N ↦ v (π i) < v (π k)).card := by
      refine Finset.card_equiv π.symm ?_
      intro i
      simp
    have hsub : (Finset.univ.filter fun i : Fin N ↦ v (π i) < v (π k)) ⊆ Finset.Iio k := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      by_contra hki
      exact (not_lt_of_ge (hπ (not_lt.mp hki))) hi.2
    have hcard_le : (Finset.univ.filter fun i : Fin N ↦ v i < v (π k)).card ≤ (k : ℕ) := by
      rw [hcard_eq]
      exact (Finset.card_le_card hsub).trans_eq (Fin.card_Iio k)
    have hdiv_le : ((Finset.univ.filter fun i : Fin N ↦ v i < v (π k)).card : ℝ) / N ≤
        (k : ℝ) / N := div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hN.le
    exact hdiv_le.trans_lt hu.1
  · have hcard_eq :
        (Finset.univ.filter fun i : Fin N ↦ v i ≤ v (π k)).card =
          (Finset.univ.filter fun i : Fin N ↦ v (π i) ≤ v (π k)).card := by
      refine Finset.card_equiv π.symm ?_
      intro i
      simp
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun i : Fin N ↦ v (π i) ≤ v (π k) := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hπ hi⟩
    have hk1_le : (k : ℕ) + 1 ≤ (Finset.univ.filter fun i : Fin N ↦ v i ≤ v (π k)).card := by
      rw [hcard_eq, ← Fin.card_Iic k]
      exact Finset.card_le_card hsub
    have hle_div : ((k : ℝ) + 1) / N ≤
        ((Finset.univ.filter fun i : Fin N ↦ v i ≤ v (π k)).card : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hk1_le) hN.le
    exact hu.2.le.trans hle_div

/-- Specialization of `quantile_empiricalMeasureOfFintype_eq` to the canonical stable sort
`Tuple.sort v`. -/
theorem quantile_empiricalMeasureOfFintype_sort {N : ℕ} [NeZero N] (v : Fin N → ℝ)
    {k : Fin N} {u : ℝ} (hu : u ∈ Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N)) :
    (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ).quantile u =
      v (Tuple.sort v k) := by
  exact quantile_empiricalMeasureOfFintype_eq v (Tuple.sort v) (Tuple.monotone_sort v) hu

/-- Nonnegativity of the 1D sorted-sample discrepancy for any exponent $p \in \mathbb{R}$. -/
theorem sortedSampleDiscrepancy_nonneg {N : ℕ} (p : ℝ) (π π' : Equiv.Perm (Fin N))
    (v vHat : Fin N → ℝ) :
    0 ≤ sortedSampleDiscrepancy p π π' v vHat := by
  rw [sortedSampleDiscrepancy_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- Symmetry of the 1D sorted-sample discrepancy. -/
theorem sortedSampleDiscrepancy_comm {N : ℕ} (p : ℝ) (π π' : Equiv.Perm (Fin N))
    (v vHat : Fin N → ℝ) :
    sortedSampleDiscrepancy p π π' v vHat = sortedSampleDiscrepancy p π' π vHat v := by
  simp_rw [sortedSampleDiscrepancy_def, abs_sub_comm]

/-- Invariance of `sortedSampleDiscrepancy` under any choice of monotone sorting permutations. -/
theorem sortedSampleDiscrepancy_eq_sort {N : ℕ} (p : ℝ) {π π' : Equiv.Perm (Fin N)}
    (v vHat : Fin N → ℝ) (hπ : Monotone (v ∘ π)) (hπ' : Monotone (vHat ∘ π')) :
    sortedSampleDiscrepancy p π π' v vHat =
      sortedSampleDiscrepancy p (Tuple.sort v) (Tuple.sort vHat) v vHat := by
  have hv : v ∘ π = v ∘ Tuple.sort v := Tuple.unique_monotone hπ (Tuple.monotone_sort v)
  have hvHat : vHat ∘ π' = vHat ∘ Tuple.sort vHat :=
    Tuple.unique_monotone hπ' (Tuple.monotone_sort vHat)
  rw [sortedSampleDiscrepancy_def, sortedSampleDiscrepancy_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : v (π i) = v (Tuple.sort v i) := congrFun hv i
  have h2 : vHat (π' i) = vHat (Tuple.sort vHat i) := congrFun hvHat i
  rw [h1, h2]

/-- Permutation invariance of the sorted-sample discrepancy under sample reindexings. -/
theorem sortedSampleDiscrepancy_perm {N : ℕ} (p : ℝ) (σ τ : Equiv.Perm (Fin N))
    (v vHat : Fin N → ℝ) :
    sortedSampleDiscrepancy p (Tuple.sort (v ∘ σ)) (Tuple.sort (vHat ∘ τ)) (v ∘ σ) (vHat ∘ τ) =
      sortedSampleDiscrepancy p (Tuple.sort v) (Tuple.sort vHat) v vHat := by
  rw [sortedSampleDiscrepancy_def, sortedSampleDiscrepancy_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (v ∘ σ) (Tuple.sort (v ∘ σ) i) = v (Tuple.sort v i) :=
    congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := v) (σ := σ)) i
  have h2 : (vHat ∘ τ) (Tuple.sort (vHat ∘ τ) i) = vHat (Tuple.sort vHat i) :=
    congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := vHat) (σ := τ)) i
  simp only [Function.comp_apply] at h1 h2 ⊢
  rw [h1, h2]

/-- For $N \ge 1$ and $p > 0$, the sorted-sample discrepancy vanishes if and only if the sorted
samples agree identically (i.e., the two sample multisets coincide). -/
theorem sortedSampleDiscrepancy_eq_zero_iff {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p)
    {π π' : Equiv.Perm (Fin N)} (v vHat : Fin N → ℝ)
    (hπ : Monotone (v ∘ π)) (hπ' : Monotone (vHat ∘ π')) :
    sortedSampleDiscrepancy p π π' v vHat = 0 ↔ v ∘ Tuple.sort v = vHat ∘ Tuple.sort vHat := by
  rw [sortedSampleDiscrepancy_eq_sort p v vHat hπ hπ', sortedSampleDiscrepancy_def]
  have hNinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [mul_eq_zero, or_iff_right hNinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  simp_rw [Finset.mem_univ, forall_true_left,
    Real.rpow_eq_zero (abs_nonneg _) hp.ne', abs_eq_zero, sub_eq_zero]
  exact funext_iff.symm

/-- Canonical `Tuple.sort` specialization of `sortedSampleDiscrepancy_eq_zero_iff`. -/
theorem sortedSampleDiscrepancy_sort_eq_zero_iff {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p)
    (v vHat : Fin N → ℝ) :
    sortedSampleDiscrepancy p (Tuple.sort v) (Tuple.sort vHat) v vHat = 0 ↔
      v ∘ Tuple.sort v = vHat ∘ Tuple.sort vHat := by
  exact sortedSampleDiscrepancy_eq_zero_iff hp v vHat
    (Tuple.monotone_sort v) (Tuple.monotone_sort vHat)

/-- Exact 1D empirical $p$-Wasserstein sorted-sample formula: for every $1 \le p < \infty$ and
arbitrary sorting permutations $\pi, \pi'$ of the $N$ particles, the empirical $p$-Wasserstein
discrepancy equals the average $p$-th power of the sorted pointwise differences. -/
theorem empiricalWassersteinDiscrepancy_eq_ofReal_sortedSampleDiscrepancy
    {N : ℕ} [NeZero N] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (v vHat : Fin N → ℝ) {π π' : Equiv.Perm (Fin N)}
    (hπ : Monotone (v ∘ π)) (hπ' : Monotone (vHat ∘ π')) :
    empiricalWassersteinDiscrepancy p v vHat =
      ENNReal.ofReal (sortedSampleDiscrepancy p.toReal π π' v vHat) := by
  rw [empiricalWassersteinDiscrepancy_def]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hW :
      TauCeti.wassersteinEDist p
          (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ)
          (TauCeti.Probability.empiricalMeasureOfFintype vHat : Measure ℝ) ^ p.toReal =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ‖(TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ).quantile t -
            (TauCeti.Probability.empiricalMeasureOfFintype vHat : Measure ℝ).quantile t‖ₑ ^
            p.toReal := by
    refine TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub hp _ _
  rw [hW]
  rw [setLIntegral_congr (Ioo_zero_one_ae_eq_iUnion_unitSubinterval N)]
  rw [lintegral_biUnion_finset (pairwiseDisjoint_unitSubinterval N)
    (fun _ _ ↦ measurableSet_Ioo)]
  have hterm : ∀ k : Fin N,
      (∫⁻ t in unitSubinterval N k,
          ‖(TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ).quantile t -
            (TauCeti.Probability.empiricalMeasureOfFintype vHat : Measure ℝ).quantile t‖ₑ ^
            p.toReal) =
        ENNReal.ofReal ((N : ℝ)⁻¹ * |v (π k) - vHat (π' k)| ^ p.toReal) := by
    intro k
    have hmeas : MeasurableSet (unitSubinterval N k) := measurableSet_Ioo
    have hcongr : EqOn
        (fun t ↦
          ‖(TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ).quantile t -
            (TauCeti.Probability.empiricalMeasureOfFintype vHat : Measure ℝ).quantile t‖ₑ ^
            p.toReal)
        (fun _ ↦ ‖v (π k) - vHat (π' k)‖ₑ ^ p.toReal) (unitSubinterval N k) := by
      intro t ht
      dsimp only
      rw [quantile_empiricalMeasureOfFintype_eq v π hπ ht,
        quantile_empiricalMeasureOfFintype_eq vHat π' hπ' ht]
    rw [setLIntegral_congr_fun hmeas hcongr, setLIntegral_const,
      volume_unitSubinterval, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Real.rpow_nonneg (abs_nonneg _) _))]
  rw [sortedSampleDiscrepancy_def, Finset.mul_sum]

/-- Real-valued form of the exact 1D empirical $p$-Wasserstein sorted-sample formula for all
$1 \le p < \infty$. -/
theorem toReal_empiricalWassersteinDiscrepancy_eq {N : ℕ} [NeZero N] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (v vHat : Fin N → ℝ) {π π' : Equiv.Perm (Fin N)}
    (hπ : Monotone (v ∘ π)) (hπ' : Monotone (vHat ∘ π')) :
    (empiricalWassersteinDiscrepancy p v vHat).toReal =
      sortedSampleDiscrepancy p.toReal π π' v vHat := by
  rw [empiricalWassersteinDiscrepancy_eq_ofReal_sortedSampleDiscrepancy hp hp_top v vHat hπ hπ',
    ENNReal.toReal_ofReal (sortedSampleDiscrepancy_nonneg _ _ _ _ _)]

/-- Exact 1D empirical $p$-Wasserstein identity in `ℝ≥0∞` specialized to `Tuple.sort`. -/
theorem empiricalWassersteinDiscrepancy_eq_ofReal_sort {N : ℕ} [NeZero N] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (v vHat : Fin N → ℝ) :
    empiricalWassersteinDiscrepancy p v vHat =
      ENNReal.ofReal
        (sortedSampleDiscrepancy p.toReal (Tuple.sort v) (Tuple.sort vHat) v vHat) := by
  exact empiricalWassersteinDiscrepancy_eq_ofReal_sortedSampleDiscrepancy hp hp_top v vHat
    (Tuple.monotone_sort v) (Tuple.monotone_sort vHat)

/-- Real-valued 1D empirical $p$-Wasserstein identity specialized to `Tuple.sort`. -/
theorem toReal_empiricalWassersteinDiscrepancy_eq_sort {N : ℕ} [NeZero N] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (v vHat : Fin N → ℝ) :
    (empiricalWassersteinDiscrepancy p v vHat).toReal =
      sortedSampleDiscrepancy p.toReal (Tuple.sort v) (Tuple.sort vHat) v vHat := by
  exact toReal_empiricalWassersteinDiscrepancy_eq hp hp_top v vHat
    (Tuple.monotone_sort v) (Tuple.monotone_sort vHat)

/-- Exact $1$-Wasserstein sorted-sample calibration formula used in the multi-time Twitter
experiments. -/
theorem toReal_empiricalWassersteinDiscrepancy_one_eq_sort {N : ℕ} [NeZero N]
    (v vHat : Fin N → ℝ) :
    (empiricalWassersteinDiscrepancy 1 v vHat).toReal =
      (N : ℝ)⁻¹ * ∑ i : Fin N, |v (Tuple.sort v i) - vHat (Tuple.sort vHat i)| := by
  rw [toReal_empiricalWassersteinDiscrepancy_eq_sort le_rfl ENNReal.one_ne_top,
    sortedSampleDiscrepancy_def]
  simp only [ENNReal.toReal_one, Real.rpow_one]

/-- The empirical $p$-Wasserstein discrepancy vanishes if and only if the sorted samples
coincide. -/
theorem empiricalWassersteinDiscrepancy_eq_zero_iff {N : ℕ} [NeZero N] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (v vHat : Fin N → ℝ) :
    empiricalWassersteinDiscrepancy p v vHat = 0 ↔
      v ∘ Tuple.sort v = vHat ∘ Tuple.sort vHat := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  rw [empiricalWassersteinDiscrepancy_eq_ofReal_sort hp hp_top v vHat,
    ENNReal.ofReal_eq_zero, ← sortedSampleDiscrepancy_sort_eq_zero_iff hp_pos v vHat]
  exact ⟨fun h ↦ le_antisymm h (sortedSampleDiscrepancy_nonneg _ _ _ _ _), fun h ↦ h.le⟩

/-- Symmetry of the empirical $p$-Wasserstein discrepancy for $1 \le p < \infty$. -/
theorem empiricalWassersteinDiscrepancy_comm {N : ℕ} [NeZero N] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (v vHat : Fin N → ℝ) :
    empiricalWassersteinDiscrepancy p v vHat = empiricalWassersteinDiscrepancy p vHat v := by
  rw [empiricalWassersteinDiscrepancy_eq_ofReal_sort hp hp_top v vHat,
    empiricalWassersteinDiscrepancy_eq_ofReal_sort hp hp_top vHat v,
    sortedSampleDiscrepancy_comm]

/-- Permutation invariance of the empirical $p$-Wasserstein discrepancy. -/
theorem empiricalWassersteinDiscrepancy_comp_equiv {N : ℕ} [NeZero N] (p : ℝ≥0∞)
    (σ τ : Equiv.Perm (Fin N)) (v vHat : Fin N → ℝ) :
    empiricalWassersteinDiscrepancy p (v ∘ σ) (vHat ∘ τ) =
      empiricalWassersteinDiscrepancy p v vHat := by
  rw [empiricalWassersteinDiscrepancy_def, empiricalWassersteinDiscrepancy_def,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ v,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv τ vHat]

/-! ### Part 3: $L^p$ opinion discrepancy -/

/-- Nonnegativity of the $L^p$ opinion density discrepancy on $[-1, 1]$. -/
theorem lpOpinionDiscrepancy_nonneg (p : ℝ) (g gHat : ℝ → ℝ) :
    0 ≤ lpOpinionDiscrepancy p g gHat := by
  rw [lpOpinionDiscrepancy_def]
  exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Symmetry of the $L^p$ opinion density discrepancy on $[-1, 1]$. -/
theorem lpOpinionDiscrepancy_comm (p : ℝ) (g gHat : ℝ → ℝ) :
    lpOpinionDiscrepancy p g gHat = lpOpinionDiscrepancy p gHat g := by
  simp_rw [lpOpinionDiscrepancy_def, abs_sub_comm]

/-- Relation between `lpOpinionDiscrepancy` and the canonical `eLpNorm` seminorm on
$[-1, 1]$ for $1 \le p$. -/
theorem lpOpinionDiscrepancy_eq_eLpNorm_rpow {p : ℝ} (hp : 1 ≤ p) {g gHat : ℝ → ℝ}
    (hmem : MemLp (g - gHat) (ENNReal.ofReal p) (volume.restrict (Icc (-1 : ℝ) 1))) :
    lpOpinionDiscrepancy p g gHat =
      (eLpNorm (g - gHat) (ENNReal.ofReal p) (volume.restrict (Icc (-1 : ℝ) 1))).toReal ^ p := by
  set μ : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hint : Integrable (fun v ↦ |g v - gHat v| ^ p) μ := by
    simpa [Real.norm_eq_abs, hq_toReal] using hmem.integrable_norm_rpow hq0 hq_top
  have hofReal_int :
      ENNReal.ofReal (lpOpinionDiscrepancy p g gHat) =
        ∫⁻ v, ENNReal.ofReal (|g v - gHat v| ^ p) ∂μ := by
    rw [lpOpinionDiscrepancy_def]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun v ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have heLp_rpow :
      eLpNorm (g - gHat) (ENNReal.ofReal p) μ ^ p =
        ∫⁻ v, ENNReal.ofReal (|g v - gHat v| ^ p) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmem.aestronglyMeasurable,
      hq_toReal, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
    refine lintegral_congr fun v ↦ ?_
    simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hEq : ENNReal.ofReal (lpOpinionDiscrepancy p g gHat) =
      eLpNorm (g - gHat) (ENNReal.ofReal p) μ ^ p := hofReal_int.trans heLp_rpow.symm
  have htoReal := congrArg ENNReal.toReal hEq
  rwa [ENNReal.toReal_ofReal (lpOpinionDiscrepancy_nonneg p g gHat),
    ← ENNReal.toReal_rpow] at htoReal

/-- For $1 \le p$ and integrable difference $g - \hat g \in L^p([-1, 1])$, the $L^p$ opinion
discrepancy vanishes if and only if $g$ and $\hat g$ agree almost everywhere with respect to
`volume.restrict (Icc (-1) 1)`. -/
theorem lpOpinionDiscrepancy_eq_zero_iff {p : ℝ} (hp : 1 ≤ p) {g gHat : ℝ → ℝ}
    (hmem : MemLp (g - gHat) (ENNReal.ofReal p) (volume.restrict (Icc (-1 : ℝ) 1))) :
    lpOpinionDiscrepancy p g gHat = 0 ↔
      g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] gHat := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hlt_top :
      eLpNorm (g - gHat) (ENNReal.ofReal p) (volume.restrict (Icc (-1 : ℝ) 1)) ≠ ∞ :=
    hmem.eLpNorm_lt_top.ne
  rw [lpOpinionDiscrepancy_eq_eLpNorm_rpow hp hmem,
    Real.rpow_eq_zero ENNReal.toReal_nonneg hp_pos.ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left hlt_top,
    MeasureTheory.eLpNorm_eq_zero_iff hq0]
  constructor <;> intro h <;> filter_upwards [h] with v hv
  · exact sub_eq_zero.mp hv
  · exact sub_eq_zero.mpr hv

/-- Almost-everywhere pointwise characterization on $[-1, 1]$ for vanishing $L^p$ opinion
discrepancy. -/
theorem lpOpinionDiscrepancy_eq_zero_iff_ae {p : ℝ} (hp : 1 ≤ p) {g gHat : ℝ → ℝ}
    (hmem : MemLp (g - gHat) (ENNReal.ofReal p) (volume.restrict (Icc (-1 : ℝ) 1))) :
    lpOpinionDiscrepancy p g gHat = 0 ↔
      ∀ᵐ v ∂volume, v ∈ Icc (-1 : ℝ) 1 → g v = gHat v := by
  rw [lpOpinionDiscrepancy_eq_zero_iff hp hmem]
  exact ae_restrict_iff' measurableSet_Icc

/-! ### Part 4: Constrained parameter calibration and admissible parameter boxes -/

/-- Closed coordinate hyperrectangle $\prod_{i=0}^3 [a_i, b_i] \subseteq \mathbb{R}^4$. -/
def parameterBox (a b : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  Set.pi univ fun i ↦ Icc (a i) (b i)

/-- Explicit set-product unfolding of `parameterBox`. -/
theorem parameterBox_def (a b : Fin 4 → ℝ) :
    parameterBox a b = Set.pi univ fun i ↦ Icc (a i) (b i) := by rfl

/-- Coordinatewise interval membership characterization for `parameterBox`. -/
@[simp]
theorem mem_parameterBox_iff (a b θ : Fin 4 → ℝ) :
    θ ∈ parameterBox a b ↔ ∀ i : Fin 4, θ i ∈ Icc (a i) (b i) := by
  rw [parameterBox_def, Set.mem_univ_pi]

/-- Every closed parameter hyperrectangle in $\mathbb{R}^4$ is compact. -/
theorem isCompact_parameterBox (a b : Fin 4 → ℝ) : IsCompact (parameterBox a b) := by
  rw [parameterBox_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- A closed parameter hyperrectangle is nonempty whenever $a_i \le b_i$ for each coordinate. -/
theorem nonempty_parameterBox {a b : Fin 4 → ℝ} (h : ∀ i : Fin 4, a i ≤ b i) :
    (parameterBox a b).Nonempty := by
  exact ⟨a, (mem_parameterBox_iff a b a).mpr fun i ↦ ⟨le_rfl, h i⟩⟩

private lemma continuousOn_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the multi-time empirical calibration objective on $\Theta \subseteq \mathbb{R}^4$
whenever every snapshot discrepancy $\theta \mapsto D_m(\theta)$ is continuous on $\Theta$. -/
theorem continuousOn_multiTimeCalibrationLoss {M : ℕ} (D : Fin M → (Fin 4 → ℝ) → ℝ)
    {Θ : Set (Fin 4 → ℝ)} (hD : ∀ m : Fin M, ContinuousOn (D m) Θ) :
    ContinuousOn (multiTimeCalibrationLoss D) Θ := by
  have hfun : multiTimeCalibrationLoss D = fun θ ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, D m θ := by
    ext θ; exact multiTimeCalibrationLoss_def D θ
  rw [hfun]
  exact continuousOn_const.mul (continuousOn_finset_sum_real Finset.univ fun m _ ↦ hD m)

/-- Existence of a global minimizer for the constrained multi-time calibration objective on any
nonempty compact admissible parameter set $\Theta \subseteq \mathbb{R}^4$ with continuous snapshot
discrepancies. -/
theorem exists_isMinOn_multiTimeCalibrationLoss {M : ℕ} (D : Fin M → (Fin 4 → ℝ) → ℝ)
    {Θ : Set (Fin 4 → ℝ)} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (hD : ∀ m : Fin M, ContinuousOn (D m) Θ) :
    ∃ θStar ∈ Θ, IsMinOn (multiTimeCalibrationLoss D) Θ θStar := by
  exact hΘ_compact.exists_isMinOn hΘ_ne (continuousOn_multiTimeCalibrationLoss D hD)

/-- Existence of a global minimizer on any nonempty closed coordinate hyperrectangle in
$\mathbb{R}^4$. -/
theorem exists_isMinOn_multiTimeCalibrationLoss_parameterBox {M : ℕ}
    (D : Fin M → (Fin 4 → ℝ) → ℝ) {a b : Fin 4 → ℝ} (hab : ∀ i : Fin 4, a i ≤ b i)
    (hD : ∀ m : Fin M, ContinuousOn (D m) (parameterBox a b)) :
    ∃ θStar ∈ parameterBox a b,
      IsMinOn (multiTimeCalibrationLoss D) (parameterBox a b) θStar := by
  exact exists_isMinOn_multiTimeCalibrationLoss D
    (isCompact_parameterBox a b) (nonempty_parameterBox hab) hD

/-- Admissible parameter box $[1/2, 3/2] \times [1/5, 7/10] \times [3/2, 5/2] \times [8, 11]$
for the single-snapshot Twitter re-admission calibration problem. -/
noncomputable def test4ParameterBox : Set (Fin 4 → ℝ) :=
  parameterBox ![1 / 2, 1 / 5, 3 / 2, 8] ![3 / 2, 7 / 10, 5 / 2, 11]

/-- Unfolding identity for `test4ParameterBox`. -/
theorem test4ParameterBox_def :
    test4ParameterBox = parameterBox ![1 / 2, 1 / 5, 3 / 2, 8] ![3 / 2, 7 / 10, 5 / 2, 11] := by
  rfl

/-- Explicit four-coordinate membership characterization for `test4ParameterBox`. -/
@[simp]
theorem mem_test4ParameterBox_iff (θ : Fin 4 → ℝ) :
    θ ∈ test4ParameterBox ↔
      θ 0 ∈ Icc (1 / 2 : ℝ) (3 / 2) ∧ θ 1 ∈ Icc (1 / 5 : ℝ) (7 / 10) ∧
        θ 2 ∈ Icc (3 / 2 : ℝ) (5 / 2) ∧ θ 3 ∈ Icc (8 : ℝ) 11 := by
  rw [test4ParameterBox_def, mem_parameterBox_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp [and_assoc]

/-- The admissible parameter box `test4ParameterBox` is compact. -/
theorem isCompact_test4ParameterBox : IsCompact test4ParameterBox := by
  rw [test4ParameterBox_def]
  exact isCompact_parameterBox _ _

/-- The admissible parameter box `test4ParameterBox` is nonempty, witnessed by the initialization
point $(1.1, 0.4, 2, 10)$. -/
theorem nonempty_test4ParameterBox : test4ParameterBox.Nonempty := by
  refine ⟨![11 / 10, 2 / 5, 2, 10], (mem_test4ParameterBox_iff _).mpr ?_⟩
  norm_num

/-- Existence of a global minimizer on `test4ParameterBox` for any continuous calibration
discrepancy. -/
theorem exists_isMinOn_multiTimeCalibrationLoss_test4 {M : ℕ} (D : Fin M → (Fin 4 → ℝ) → ℝ)
    (hD : ∀ m : Fin M, ContinuousOn (D m) test4ParameterBox) :
    ∃ θStar ∈ test4ParameterBox, IsMinOn (multiTimeCalibrationLoss D) test4ParameterBox θStar := by
  exact exists_isMinOn_multiTimeCalibrationLoss D
    isCompact_test4ParameterBox nonempty_test4ParameterBox hD

/-- Admissible parameter box $[1/2, 1] \times [1/10, 3/2] \times [1/100, 2] \times [0, 1/20]$
for the multi-snapshot climate-change Twitter calibration problem. -/
noncomputable def test5ParameterBox : Set (Fin 4 → ℝ) :=
  parameterBox ![1 / 2, 1 / 10, 1 / 100, 0] ![1, 3 / 2, 2, 1 / 20]

/-- Unfolding identity for `test5ParameterBox`. -/
theorem test5ParameterBox_def :
    test5ParameterBox = parameterBox ![1 / 2, 1 / 10, 1 / 100, 0] ![1, 3 / 2, 2, 1 / 20] := by
  rfl

/-- Explicit four-coordinate membership characterization for `test5ParameterBox`. -/
@[simp]
theorem mem_test5ParameterBox_iff (θ : Fin 4 → ℝ) :
    θ ∈ test5ParameterBox ↔
      θ 0 ∈ Icc (1 / 2 : ℝ) 1 ∧ θ 1 ∈ Icc (1 / 10 : ℝ) (3 / 2) ∧
        θ 2 ∈ Icc (1 / 100 : ℝ) 2 ∧ θ 3 ∈ Icc (0 : ℝ) (1 / 20) := by
  rw [test5ParameterBox_def, mem_parameterBox_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp [and_assoc]

/-- The admissible parameter box `test5ParameterBox` is compact. -/
theorem isCompact_test5ParameterBox : IsCompact test5ParameterBox := by
  rw [test5ParameterBox_def]
  exact isCompact_parameterBox _ _

/-- The admissible parameter box `test5ParameterBox` is nonempty, witnessed by the initialization
point $(0.75, 1.25, 0.65, 0.03)$. -/
theorem nonempty_test5ParameterBox : test5ParameterBox.Nonempty := by
  refine ⟨![3 / 4, 5 / 4, 13 / 20, 3 / 100], (mem_test5ParameterBox_iff _).mpr ?_⟩
  norm_num

/-- Existence of a global minimizer on `test5ParameterBox` for any continuous multi-time
calibration discrepancy. -/
theorem exists_isMinOn_multiTimeCalibrationLoss_test5 {M : ℕ} (D : Fin M → (Fin 4 → ℝ) → ℝ)
    (hD : ∀ m : Fin M, ContinuousOn (D m) test5ParameterBox) :
    ∃ θStar ∈ test5ParameterBox, IsMinOn (multiTimeCalibrationLoss D) test5ParameterBox θStar := by
  exact exists_isMinOn_multiTimeCalibrationLoss D
    isCompact_test5ParameterBox nonempty_test5ParameterBox hD

end Papers.arxiv_2307_00906
