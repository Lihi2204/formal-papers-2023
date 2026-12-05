module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "Change of variable and
   discrete Hardy inequality", arXiv:2307.04971, https://arxiv.org/abs/2307.04971. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04971.ChangeOfVariable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Topology.Order.DecreasingRearrangement

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.ZetaValues

/-!
# Ingham Representation and the Discrete Hardy Inequality

Formalization of Section 3 and the Section 1 discrete Hardy inequality and constant optimality of
Yi C. Huang, *Change of variable and discrete Hardy inequality* (`arXiv:2307.04971`), proved under
standard Lean axioms:

- The Ingham integral representation of Cesàro means on $(0, 1)$
  (`ingham_cesaro_eq_integral`, `ingham_cesaro_eq_intervalIntegral`);
- Integrability of the $\ell^p$-norm series (`integrableOn_ingham_rhs`) and the Ingham $\ell^p$
  triangle inequality (`ingham_lp_triangle_ineq`);
- An explicit pointwise counterexample (`ingham_pointwise_cov_counterexample`) showing why the
  change-of-variable estimate cannot be inserted pointwise into the Ingham integral without
  antitonicity;
- The repaired Section 3 proof of the discrete Hardy inequality for antitone sequences
  (`discrete_hardy_inequality_of_antitone`) via `discrete_change_of_variable_via_continuum` and
  the $\beta$-integral $\int_0^1 s^{-1/p}\,ds = p / (p - 1)$;
- Extension to general sequences $a \in \ell^p(\mathbb{N}, \mathbb{C})$ via finite rearrangement
  majorization (`sum_le_sum_decreasingRearrangement`, `norm_cesaroMean_le_decreasingRearrangement`)
  and $\ell^p$-norm domination of the decreasing rearrangement, yielding
  `tsum_norm_cesaroMean_rpow_le`, `cesaroMean_memℓp`, and `discrete_hardy_inequality`;
- The bounded linear Cesàro operator `cesaroLp` on $\ell^p(\mathbb{N}, \mathbb{C})$, sharpness of
  $p / (p - 1)$ (`discrete_hardy_constant_optimal`, `opNorm_cesaroLp_eq`), and a concrete $\ell^2$
  witness (`discrete_hardy_witness_single_zero`).

## Main declarations

- `Papers.«arxiv-2307.04971».integrableOn_floor_mul_Ioo`,
  `Papers.«arxiv-2307.04971».ingham_cesaro_eq_integral`,
  `Papers.«arxiv-2307.04971».ingham_cesaro_eq_intervalIntegral`: Ingham representation of
  `cesaroMean`.
- `Papers.«arxiv-2307.04971».integrableOn_ingham_rhs`,
  `Papers.«arxiv-2307.04971».ingham_lp_triangle_ineq`: Ingham $\ell^p$ Minkowski-type integral
  inequality.
- `Papers.«arxiv-2307.04971».ingham_pointwise_cov_counterexample`: failure of pointwise insertion
  of `\label{eqn:cov}` without monotonicity.
- `Papers.«arxiv-2307.04971».discrete_hardy_inequality_of_antitone`: repaired Section 3 proof for
  antitone `n ↦ ‖a n‖`.
- `Papers.«arxiv-2307.04971».sum_le_sum_decreasingRearrangement`,
  `Papers.«arxiv-2307.04971».norm_cesaroMean_le_decreasingRearrangement`,
  `Papers.«arxiv-2307.04971».tsum_norm_cesaroMean_rpow_le`,
  `Papers.«arxiv-2307.04971».cesaroMean_memℓp`,
  `Papers.«arxiv-2307.04971».discrete_hardy_inequality`: general discrete Hardy inequality on
  `lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)`.
- `Papers.«arxiv-2307.04971».cesaroLp`, `Papers.«arxiv-2307.04971».cesaroLp_apply`,
  `Papers.«arxiv-2307.04971».norm_cesaroLp_le`,
  `Papers.«arxiv-2307.04971».discrete_hardy_constant_optimal`,
  `Papers.«arxiv-2307.04971».opNorm_cesaroLp_eq`,
  `Papers.«arxiv-2307.04971».discrete_hardy_witness_single_zero`: bounded Cesàro operator, exact
  operator norm $p / (p - 1)$, and concrete $\ell^2$ witness.

## Source correspondence

`Hua-DiscHardyCount.ltx` (`arXiv:2307.04971`), Sections 1 and 3:

- Section 1 (`\label{eqn:dhi}`): `tsum_norm_cesaroMean_rpow_le`, `cesaroMean_memℓp`,
  `discrete_hardy_inequality`, `norm_cesaroLp_le`, `discrete_hardy_constant_optimal`,
  `opNorm_cesaroLp_eq`, `discrete_hardy_witness_single_zero`.
- Section 3 (line 407, Ingham representation): `integrableOn_floor_mul_Ioo`,
  `ingham_cesaro_eq_integral`, `ingham_cesaro_eq_intervalIntegral`.
- Section 3 (`\label{eqn:Ingham}`, lines 408–411): `integrableOn_ingham_rhs`,
  `ingham_lp_triangle_ineq`.
- Section 3 (lines 412–413, repaired via antitonicity + decreasing rearrangement):
  `ingham_pointwise_cov_counterexample`, `discrete_hardy_inequality_of_antitone`,
  `sum_le_sum_decreasingRearrangement`, `norm_cesaroMean_le_decreasingRearrangement`,
  `tsum_norm_cesaroMean_rpow_le`.

See `README.md` (`## Formalization Notes`) for details on the Section 3 pointwise insertion
counterexample and the rearrangement-based proof of the discrete Hardy inequality.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2307_04971

/-! ### Ingham integral representation -/

section InghamRep

private noncomputable def inghamSubinterval (n k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))

private theorem measurableSet_inghamSubinterval (n k : ℕ) :
    MeasurableSet (inghamSubinterval n k) :=
  measurableSet_Ico

private theorem inghamSubinterval_pairwiseDisjoint (n : ℕ) :
    Set.Pairwise (Finset.range (n + 1) : Set ℕ)
      (fun j k ↦ Disjoint (inghamSubinterval n j) (inghamSubinterval n k)) := by
  intro j _ k _ hjk
  rw [Set.disjoint_left]
  intro s hsj hsk
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · have hcast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
    have hdiv : ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hcast hn_pos.le
    linarith [hsj.2, hsk.1]
  · have hcast : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
    have hdiv : ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (j : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hcast hn_pos.le
    linarith [hsk.2, hsj.1]

private theorem inghamSubinterval_biUnion_eq (n : ℕ) :
    (⋃ k ∈ Finset.range (n + 1), inghamSubinterval n k) = Set.Ico (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  ext s
  simp only [Set.mem_iUnion, Finset.mem_range, inghamSubinterval, Set.mem_Ico]
  constructor
  · rintro ⟨k, hk, hlo, hhi⟩
    refine ⟨(div_nonneg (Nat.cast_nonneg k) hn_pos.le).trans hlo, ?_⟩
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    exact hhi.trans_le ((div_le_one hn_pos).2 hcast)
  · rintro ⟨hs0, hs1⟩
    have hmul0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * s := mul_nonneg hn_pos.le hs0
    have hmul1 : ((n + 1 : ℕ) : ℝ) * s < ((n + 1 : ℕ) : ℝ) := by
      simpa using mul_lt_mul_of_pos_left hs1 hn_pos
    refine ⟨⌊((n + 1 : ℕ) : ℝ) * s⌋₊, Nat.floor_lt' (Nat.succ_ne_zero n) |>.2 hmul1, ?_, ?_⟩
    · rw [div_le_iff₀ hn_pos]
      exact (Nat.floor_le hmul0).trans_eq (mul_comm _ _)
    · rw [lt_div_iff₀ hn_pos, mul_comm]
      have hlt := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * s)
      simpa [Nat.cast_add, Nat.cast_one] using hlt

private theorem floor_mul_eq_on_inghamSubinterval {n k : ℕ} {s : ℝ}
    (hs : s ∈ inghamSubinterval n k) :
    ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = k := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  have hlo : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * s := by
    rw [mul_comm]
    exact (div_le_iff₀ hn_pos).1 hs.1
  have hhi : ((n + 1 : ℕ) : ℝ) * s < (k : ℝ) + 1 := by
    have h := (lt_div_iff₀ hn_pos).1 hs.2
    rw [mul_comm] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  exact Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hlo) |>.2 ⟨hlo, hhi⟩

private theorem integrableOn_floor_mul_inghamSubinterval (a : ℕ → ℂ) (n k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊) (inghamSubinterval n k) := by
  have hvol : volume (inghamSubinterval n k) < ⊤ := by
    rw [inghamSubinterval, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  refine (integrableOn_const (μ := volume) (C := a k) (hs := hvol.ne)).congr_fun ?_
    (measurableSet_inghamSubinterval n k)
  intro s hs
  dsimp only
  rw [floor_mul_eq_on_inghamSubinterval hs]

private theorem integral_floor_mul_inghamSubinterval (a : ℕ → ℂ) (n k : ℕ) :
    ∫ s in inghamSubinterval n k, a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ =
      ((n + 1 : ℕ) : ℂ)⁻¹ * a k := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  have hcongr :
      ∫ s in inghamSubinterval n k, a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ =
        ∫ _s in inghamSubinterval n k, a k :=
    setIntegral_congr_fun (measurableSet_inghamSubinterval n k) fun s hs ↦ by
      rw [floor_mul_eq_on_inghamSubinterval hs]
  have hdiff :
      ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - (k : ℝ) / ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast
    field_simp [hn_pos.ne']
    ring
  rw [hcongr, setIntegral_const, inghamSubinterval, Real.volume_real_Ico, hdiff,
    max_eq_left (inv_nonneg.2 hn_pos.le), Complex.real_smul]
  push_cast
  rfl

/-- For every complex sequence `a : ℕ → ℂ` and index `n : ℕ`, the step function
`s ↦ a ⌊(n + 1) * s⌋₊` is integrable on `(0, 1)`. -/
theorem integrableOn_floor_mul_Ioo (a : ℕ → ℂ) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦ a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊) (Set.Ioo (0 : ℝ) 1) := by
  have hIco :
      IntegrableOn (fun s : ℝ ↦ a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊) (Set.Ico (0 : ℝ) 1) := by
    rw [← inghamSubinterval_biUnion_eq n]
    exact integrableOn_finset_iUnion.2 fun k _ ↦
      integrableOn_floor_mul_inghamSubinterval a n k
  exact hIco.mono_set Set.Ioo_subset_Ico_self

/-- **Ingham integral representation (set integral on `(0, 1)`):**
`∫ s in Set.Ioo 0 1, a ⌊(n + 1) * s⌋₊ = cesaroMean a n`. -/
theorem ingham_cesaro_eq_integral (a : ℕ → ℂ) (n : ℕ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = cesaroMean a n := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ico, ← inghamSubinterval_biUnion_eq n,
    integral_biUnion_finset (Finset.range (n + 1))
      (fun k _ ↦ measurableSet_inghamSubinterval n k)
      (inghamSubinterval_pairwiseDisjoint n)
      (fun k _ ↦ integrableOn_floor_mul_inghamSubinterval a n k)]
  simp_rw [integral_floor_mul_inghamSubinterval]
  rw [← Finset.mul_sum, cesaroMean_def]

/-- **Ingham integral representation (interval integral on `0..1`):**
`∫ s in 0..1, a ⌊(n + 1) * s⌋₊ = cesaroMean a n`. -/
theorem ingham_cesaro_eq_intervalIntegral (a : ℕ → ℂ) (n : ℕ) :
    ∫ s in (0 : ℝ)..1, a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = cesaroMean a n := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact ingham_cesaro_eq_integral a n

end InghamRep

/-! ### Ingham $\ell^p$ triangle inequality -/

section InghamTriangle

private theorem summable_norm_rpow_of_memℓp {p : ℝ} (hp : 1 < p) {a : ℕ → ℂ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    Summable fun n : ℕ ↦ ‖a n‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  have hsum := (memℓp_gen_iff hq_pos).1 ha
  rwa [ENNReal.toReal_ofReal hp0.le] at hsum

private theorem memℓp_one_norm_rpow {p : ℝ} (hp : 1 < p) {a : ℕ → ℂ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    Memℓp (fun n : ℕ ↦ ((‖a n‖ ^ p : ℝ) : ℂ)) 1 := by
  have hsum : Summable fun n : ℕ ↦ ‖a n‖ ^ p := summable_norm_rpow_of_memℓp hp ha
  refine memℓp_gen ?_
  simpa [ENNReal.toReal_one, Real.rpow_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hsum

private theorem integrableOn_rpow_neg_one_div (p : ℝ) (hp : 1 < p) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / p))) (Set.Ioo (0 : ℝ) 1) := by
  refine (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 ?_
  have hlt : 1 / p < 1 := (div_lt_one (zero_lt_one.trans hp)).2 hp
  linarith

private theorem ingham_rhs_aestronglyMeasurable {p : ℝ} (hp : 1 < p) {a : ℕ → ℂ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : Memℓp (fun n : ℕ ↦ ((‖a n‖ ^ p : ℝ) : ℂ)) 1 := memℓp_one_norm_rpow hp ha
  let S : ℕ → ℝ → ℝ := fun N s ↦
    (∑ n ∈ Finset.range N, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p)
  have hS_meas (N : ℕ) : Measurable (S N) := by
    refine Measurable.pow_const ?_ (1 / p)
    refine Finset.measurable_sum (Finset.range N) fun n _ ↦ ?_
    have hfloor : Measurable fun s : ℝ ↦ ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ :=
      Nat.measurable_floor.comp (measurable_const.mul measurable_id)
    exact (((Measurable.of_discrete (α := ℕ) (f := fun k ↦ ‖a k‖)).comp hfloor).pow_const p)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hS_meas N).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsum_s : Summable fun n : ℕ ↦ ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p := by
    have h0 := summable_norm_floor_mul_of_memℓp_one hc hs.1
    refine h0.congr fun n ↦ ?_
    simp [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have htend :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p)
        atTop (nhds (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p)) :=
    hsum_s.hasSum.tendsto_sum_nat
  exact ((Real.continuous_rpow_const (one_div_nonneg.2 hp0.le)).tendsto _).comp htend

/-- For `1 < p` and `a ∈ ℓ^p`, the Ingham right-hand side integrand
`s ↦ (∑' n, ‖a ⌊(n + 1) * s⌋₊‖ ^ p) ^ (1 / p)` is integrable on `(0, 1)`. -/
theorem integrableOn_ingham_rhs {p : ℝ} (hp : 1 < p) {a : ℕ → ℂ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    IntegrableOn (fun s : ℝ ↦ (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p))
      (Set.Ioo (0 : ℝ) 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : Memℓp (fun n : ℕ ↦ ((‖a n‖ ^ p : ℝ) : ℂ)) 1 := memℓp_one_norm_rpow hp ha
  let C : ℝ := (2 * ∑' m : ℕ, ‖a m‖ ^ p) ^ (1 / p)
  have hdom : IntegrableOn (fun s : ℝ ↦ C * s ^ (-(1 / p))) (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_rpow_neg_one_div p hp).const_mul C
  refine hdom.mono' (ingham_rhs_aestronglyMeasurable hp ha) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hceil_bound := discrete_change_of_variable_ceil_bound hc hs.1
  have hc_norm (m : ℕ) : ‖((‖a m‖ ^ p : ℝ) : ℂ)‖ = ‖a m‖ ^ p := by
    simp [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [hc_norm] at hceil_bound
  have hdiv :
      ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p ≤
        (⌈s⁻¹⌉₊ : ℝ) * ∑' m : ℕ, ‖a m‖ ^ p := by
    have hmul :
        s * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p ≤
          s * ((⌈s⁻¹⌉₊ : ℝ) * ∑' m : ℕ, ‖a m‖ ^ p) := by
      simpa only [mul_assoc] using hceil_bound
    exact (mul_le_mul_iff_right₀ hs.1).1 hmul
  have h1_lt : 1 < s⁻¹ := (one_lt_inv₀ hs.1).2 hs.2
  have hceil_le : (⌈s⁻¹⌉₊ : ℝ) ≤ 2 * s⁻¹ := by
    have hlt := Nat.ceil_lt_add_one (inv_nonneg.2 hs.1.le)
    linarith
  have hle_inv :
      ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p ≤
        (2 * ∑' m : ℕ, ‖a m‖ ^ p) * s⁻¹ := by
    refine hdiv.trans ?_
    have htsum0 : 0 ≤ ∑' m : ℕ, ‖a m‖ ^ p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc
      (⌈s⁻¹⌉₊ : ℝ) * ∑' m : ℕ, ‖a m‖ ^ p
          ≤ (2 * s⁻¹) * ∑' m : ℕ, ‖a m‖ ^ p := mul_le_mul_of_nonneg_right hceil_le htsum0
      _ = (2 * ∑' m : ℕ, ‖a m‖ ^ p) * s⁻¹ := by ring
  have hrhs_nonneg : 0 ≤ (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [Real.norm_of_nonneg hrhs_nonneg]
  calc
    (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p)
        ≤ ((2 * ∑' m : ℕ, ‖a m‖ ^ p) * s⁻¹) ^ (1 / p) :=
      Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle_inv
        (one_div_nonneg.2 hp0.le)
    _ = C * (s⁻¹) ^ (1 / p) := by
      rw [Real.mul_rpow (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)) (inv_nonneg.2 hs.1.le)]
    _ = C * s ^ (-(1 / p)) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_mul hs.1.le, neg_one_mul]

/-- **Ingham $\ell^p$ triangle inequality:**
for `1 < p`, `a ∈ ℓ^p`, and every truncation horizon `N : ℕ`,
`(∑ n ∈ Finset.range (N + 1), ‖cesaroMean a n‖ ^ p) ^ (1 / p) ≤
  ∫ s in Set.Ioo 0 1, (∑' n, ‖a ⌊(n + 1) * s⌋₊‖ ^ p) ^ (1 / p)`. -/
theorem ingham_lp_triangle_ineq {p : ℝ} (hp : 1 < p) {a : ℕ → ℂ}
    (ha : Memℓp a (ENNReal.ofReal p)) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ‖cesaroMean a n‖ ^ p) ^ (1 / p) ≤
      ∫ s in Set.Ioo (0 : ℝ) 1, (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hq_pos : 0 < q.toReal := by rwa [hq_toReal]
  let F : ℝ → PiLp q (fun _ : Fin (N + 1) ↦ ℂ) :=
    fun s ↦ WithLp.toLp q (fun n : Fin (N + 1) ↦ a ⌊((n.1 + 1 : ℕ) : ℝ) * s⌋₊)
  have hF_eq (s : ℝ) :
      F s = ∑ n : Fin (N + 1), a ⌊((n.1 + 1 : ℕ) : ℝ) * s⌋₊ • PiLp.single q n (1 : ℂ) := by
    refine PiLp.ext fun k ↦ ?_
    change F s k =
      ((∑ n : Fin (N + 1), a ⌊((n.1 + 1 : ℕ) : ℝ) * s⌋₊ • PiLp.single q n (1 : ℂ)) :
        PiLp q (fun _ : Fin (N + 1) ↦ ℂ)) k
    rw [WithLp.ofLp_sum]
    simp only [F, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single]
    rw [Finset.sum_eq_single k (fun n _ hnk ↦ by simp [Pi.single_eq_of_ne hnk.symm])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp
  have hF_int : IntegrableOn F (Set.Ioo (0 : ℝ) 1) := by
    have hsum_int :
        IntegrableOn
          (fun s : ℝ ↦
            ∑ n : Fin (N + 1), a ⌊((n.1 + 1 : ℕ) : ℝ) * s⌋₊ • PiLp.single q n (1 : ℂ))
          (Set.Ioo (0 : ℝ) 1) :=
      integrable_finsetSum Finset.univ fun n _ ↦
        (integrableOn_floor_mul_Ioo a n.1).smul_const
          (PiLp.single q n (1 : ℂ) : PiLp q (fun _ : Fin (N + 1) ↦ ℂ))
    exact hsum_int.congr_fun (fun s _ ↦ (hF_eq s).symm) measurableSet_Ioo
  have hcoord (n : Fin (N + 1)) :
      (∫ s in Set.Ioo (0 : ℝ) 1, F s) n = cesaroMean a n.1 := by
    let π := PiLp.proj (𝕜 := ℂ) q (fun _ : Fin (N + 1) ↦ ℂ) n
    change π (∫ s in Set.Ioo (0 : ℝ) 1, F s) = cesaroMean a n.1
    rw [← π.integral_comp_comm hF_int]
    simp only [π, PiLp.proj_apply, F]
    exact ingham_cesaro_eq_integral a n.1
  have hnorm_int :
      ‖∫ s in Set.Ioo (0 : ℝ) 1, F s‖ =
        (∑ n ∈ Finset.range (N + 1), ‖cesaroMean a n‖ ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum hq_pos, hq_toReal, ← Fin.sum_univ_eq_sum_range]
    simp_rw [hcoord]
  have htri : ‖∫ s in Set.Ioo (0 : ℝ) 1, F s‖ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, ‖F s‖ :=
    norm_integral_le_integral_norm F
  have hc : Memℓp (fun n : ℕ ↦ ((‖a n‖ ^ p : ℝ) : ℂ)) 1 := memℓp_one_norm_rpow hp ha
  have hmono :
      ∫ s in Set.Ioo (0 : ℝ) 1, ‖F s‖ ≤
        ∫ s in Set.Ioo (0 : ℝ) 1, (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p) := by
    refine setIntegral_mono_on hF_int.norm (integrableOn_ingham_rhs hp ha) measurableSet_Ioo
      fun s hs ↦ ?_
    rw [PiLp.norm_eq_sum hq_pos, hq_toReal]
    have hsum_s : Summable fun n : ℕ ↦ ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p := by
      have h0 := summable_norm_floor_mul_of_memℓp_one hc hs.1
      refine h0.congr fun n ↦ ?_
      simp [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hfin_le :
        (∑ n : Fin (N + 1), ‖F s n‖ ^ p) ≤ ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p := by
      have hrewrite :
          ∑ n : Fin (N + 1), ‖F s n‖ ^ p =
            ∑ n ∈ Finset.range (N + 1), ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p := by
        rw [← Fin.sum_univ_eq_sum_range]
      rw [hrewrite]
      exact hsum_s.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hfin_le (one_div_nonneg.2 hp0.le)
  exact hnorm_int.symm.trans_le (htri.trans hmono)

end InghamTriangle

/-! ### Pointwise counterexample without monotonicity -/

section Line412Counterexample

/-- Pointwise counterexample to inserting the discrete change-of-variable inequality directly into
the Ingham integral without antitonicity: for any `1 < p` and any `s ∈ [2 / 3, 3 / 4)`,
`covCounterexampleSeq` has `∑' n, ‖covCounterexampleSeq n‖ ^ p = 1` while
`1 < s * ∑' n, ‖covCounterexampleSeq ⌊(n + 1) * s⌋₊‖ ^ p`. -/
theorem ingham_pointwise_cov_counterexample {p s : ℝ} (hp : 1 < p) (hs_lo : 2 / 3 ≤ s)
    (hs_hi : s < 3 / 4) :
    1 < s * ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p ∧
      ∑' n : ℕ, ‖covCounterexampleSeq n‖ ^ p = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hs_pos : 0 < s := by linarith
  have hnorm_rpow (k : ℕ) : ‖covCounterexampleSeq k‖ ^ p = ‖covCounterexampleSeq k‖ := by
    rw [covCounterexampleSeq_apply]
    split_ifs <;> simp [Real.zero_rpow hp0]
  have htsum_eq : ∑' n : ℕ, ‖covCounterexampleSeq n‖ ^ p = 1 := by
    simp_rw [hnorm_rpow]
    have hfun :
        (fun n : ℕ ↦ ‖covCounterexampleSeq n‖) = fun n : ℕ ↦ if n = 2 then (1 : ℝ) else 0 := by
      ext n
      rw [covCounterexampleSeq_apply]
      split_ifs <;> simp
    rw [hfun, tsum_ite_eq]
  have hceil2 : ⌈((2 : ℕ) : ℝ) / s⌉₊ = 3 := by
    refine (Nat.ceil_eq_iff (by norm_num)).2 ?_
    constructor
    · rw [lt_div_iff₀ hs_pos]
      norm_num
      linarith
    · rw [div_le_iff₀ hs_pos]
      norm_num
      linarith
  have hceil3 : ⌈((2 + 1 : ℕ) : ℝ) / s⌉₊ = 5 := by
    refine (Nat.ceil_eq_iff (by norm_num)).2 ?_
    constructor
    · rw [lt_div_iff₀ hs_pos]
      norm_num
      linarith
    · rw [div_le_iff₀ hs_pos]
      norm_num
      linarith
  have hcard : (covIndexSet 2 s).card = 2 := by
    rw [covIndexSet_def, hceil2, hceil3, Nat.card_Ico]
    decide
  have htsum_floor :
      ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p = 2 := by
    simp_rw [hnorm_rpow]
    rw [tsum_norm_floor_mul_eq_tsum_card_covIndexSet memℓp_one_covCounterexampleSeq hs_pos]
    have hfun :
        (fun m : ℕ ↦ ((covIndexSet m s).card : ℝ) * ‖covCounterexampleSeq m‖) =
          fun m : ℕ ↦ if m = 2 then ((covIndexSet 2 s).card : ℝ) else 0 := by
      ext m
      rw [covCounterexampleSeq_apply]
      by_cases hm : m = 2 <;> simp [hm]
    rw [hfun, tsum_ite_eq, hcard]
    norm_num
  refine ⟨?_, htsum_eq⟩
  rw [htsum_floor]
  linarith

end Line412Counterexample

/-! ### Discrete Hardy inequality for antitone sequences -/

section AntitoneHardy

private theorem integral_Ioo_rpow_neg_one_div {p : ℝ} (hp : 1 < p) :
    ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (-(1 / p)) = p / (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlt : -1 < -(1 / p) := by
    have : 1 / p < 1 := (div_lt_one hp0).2 hp
    linarith
  have hpos_exp : 0 < -(1 / p) + 1 := by linarith
  have hexp_eq : -(1 / p) + 1 = (p - 1) / p := by
    field_simp [hp0.ne']
    ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hlt), Real.one_rpow, Real.zero_rpow hpos_exp.ne', sub_zero, hexp_eq,
    one_div_div]

/-- **Discrete Hardy inequality for antitone sequences:**
if `1 < p`, `a ∈ ℓ^p`, and `n ↦ ‖a n‖` is antitone, then `n ↦ ‖cesaroMean a n‖ ^ p` is summable and
`(∑' n, ‖cesaroMean a n‖ ^ p) ^ (1 / p) ≤ (p / (p - 1)) * (∑' n, ‖a n‖ ^ p) ^ (1 / p)`. -/
theorem discrete_hardy_inequality_of_antitone {p : ℝ} (hp : 1 < p) {a : ℕ → ℂ}
    (ha : Memℓp a (ENNReal.ofReal p)) (hanti : Antitone fun n ↦ ‖a n‖) :
    Summable (fun n : ℕ ↦ ‖cesaroMean a n‖ ^ p) ∧
      (∑' n : ℕ, ‖cesaroMean a n‖ ^ p) ^ (1 / p) ≤
        (p / (p - 1)) * (∑' n : ℕ, ‖a n‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : Memℓp (fun n : ℕ ↦ ((‖a n‖ ^ p : ℝ) : ℂ)) 1 := memℓp_one_norm_rpow hp ha
  have hc_norm (m : ℕ) : ‖((‖a m‖ ^ p : ℝ) : ℂ)‖ = ‖a m‖ ^ p := by
    simp [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hanti_c : Antitone fun n : ℕ ↦ ‖((‖a n‖ ^ p : ℝ) : ℂ)‖ := by
    intro m n hmn
    dsimp only
    rw [hc_norm m, hc_norm n]
    exact Real.rpow_le_rpow (norm_nonneg _) (hanti hmn) hp0.le
  let A : ℝ := (∑' m : ℕ, ‖a m‖ ^ p) ^ (1 / p)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hC0 : 0 ≤ (p / (p - 1)) * A := mul_nonneg (div_nonneg hp0.le (sub_pos.2 hp).le) hA0
  have hfinite (N : ℕ) :
      (∑ n ∈ Finset.range (N + 1), ‖cesaroMean a n‖ ^ p) ^ (1 / p) ≤ (p / (p - 1)) * A := by
    have htri := ingham_lp_triangle_ineq hp ha N
    have hdom : IntegrableOn (fun s : ℝ ↦ A * s ^ (-(1 / p))) (Set.Ioo (0 : ℝ) 1) :=
      (integrableOn_rpow_neg_one_div p hp).const_mul A
    have hmono :
        ∫ s in Set.Ioo (0 : ℝ) 1, (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p) ≤
          ∫ s in Set.Ioo (0 : ℝ) 1, A * s ^ (-(1 / p)) := by
      refine setIntegral_mono_on (integrableOn_ingham_rhs hp ha) hdom measurableSet_Ioo
        fun s hs ↦ ?_
      have hcov := discrete_change_of_variable_via_continuum hc hanti_c hs.1
      simp_rw [hc_norm] at hcov
      have hdiv : ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p ≤ (∑' m : ℕ, ‖a m‖ ^ p) * s⁻¹ := by
        rw [← mul_le_mul_iff_right₀ hs.1]
        calc
          s * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p
              ≤ ∑' m : ℕ, ‖a m‖ ^ p := hcov
          _ = s * ((∑' m : ℕ, ‖a m‖ ^ p) * s⁻¹) := by
            rw [mul_left_comm, mul_inv_cancel₀ hs.1.ne', mul_one]
      calc
        (∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ^ p) ^ (1 / p)
            ≤ ((∑' m : ℕ, ‖a m‖ ^ p) * s⁻¹) ^ (1 / p) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hdiv
            (one_div_nonneg.2 hp0.le)
        _ = A * (s⁻¹) ^ (1 / p) := by
          rw [Real.mul_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (inv_nonneg.2 hs.1.le)]
        _ = A * s ^ (-(1 / p)) := by
          rw [← Real.rpow_neg_one s, ← Real.rpow_mul hs.1.le, neg_one_mul]
    have hint_val : ∫ s in Set.Ioo (0 : ℝ) 1, A * s ^ (-(1 / p)) = (p / (p - 1)) * A := by
      rw [integral_const_mul, integral_Ioo_rpow_neg_one_div hp, mul_comm]
    exact htri.trans (hmono.trans_eq hint_val)
  have hrange (M : ℕ) :
      ∑ n ∈ Finset.range M, ‖cesaroMean a n‖ ^ p ≤ ((p / (p - 1)) * A) ^ p := by
    cases M with
    | zero =>
      simp [Real.rpow_nonneg hC0]
    | succ N =>
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        (hfinite N) hp0.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  have hsum : Summable fun n : ℕ ↦ ‖cesaroMean a n‖ ^ p :=
    summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hrange
  refine ⟨hsum, ?_⟩
  have htsum_le : ∑' n : ℕ, ‖cesaroMean a n‖ ^ p ≤ ((p / (p - 1)) * A) ^ p :=
    hsum.tsum_le_of_sum_range_le hrange
  have hrpow := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    htsum_le (one_div_nonneg.2 hp0.le)
  rwa [← Real.rpow_mul hC0, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow

end AntitoneHardy

/-! ### General discrete Hardy inequality via decreasing rearrangement -/

section RearrangementHardy

/-- Every finite sum of entries of a bounded nonnegative family is bounded by the corresponding
initial partial sum of its decreasing rearrangement. -/
theorem sum_le_sum_decreasingRearrangement {ι : Type*} {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i)
    (hr : BddAbove (Set.range r)) (s : Finset ι) :
    ∑ i ∈ s, r i ≤ ∑ k ∈ Finset.range s.card, TauCeti.decreasingRearrangement r k := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f : Fin s.card → ℝ := fun k ↦ r (e k)
  let σ := Tuple.sortDesc f
  let g : Fin s.card ↪ ι :=
    σ.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _))
  have hgk (k : Fin s.card) : g k = (e (σ k) : ι) := by simp [g]
  have hg : Antitone (r ∘ g) := Tuple.antitone_sortDesc f
  have hle (k : Fin s.card) : r (g k) ≤ TauCeti.decreasingRearrangement r k := by
    rcases eq_or_lt_of_le (hr₀ (g k)) with h0 | _
    · rw [← h0]
      exact TauCeti.decreasingRearrangement_nonneg k
    · refine TauCeti.le_decreasingRearrangement hr (s := (Finset.Iic k).map g) (by simp) ?_
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact hg (Finset.mem_Iic.1 hj)
  calc
    ∑ i ∈ s, r i = ∑ k : Fin s.card, r (g k) := by
      rw [← Finset.sum_coe_sort s, ← e.sum_comp, ← Equiv.sum_comp σ]
      simp only [hgk]
    _ ≤ ∑ k : Fin s.card, TauCeti.decreasingRearrangement r k :=
      Finset.sum_le_sum fun k _ ↦ hle k
    _ = ∑ k ∈ Finset.range s.card, TauCeti.decreasingRearrangement r k :=
      Fin.sum_univ_eq_sum_range _ _

/-- Each Cesàro mean norm `‖cesaroMean a n‖` of a norm-bounded complex sequence is dominated by
the `n`-th Cesàro mean norm of its decreasing rearrangement. -/
theorem norm_cesaroMean_le_decreasingRearrangement {a : ℕ → ℂ}
    (ha : BddAbove (Set.range fun k : ℕ ↦ ‖a k‖)) (n : ℕ) :
    ‖cesaroMean a n‖ ≤
      ‖cesaroMean (fun k : ℕ ↦ (TauCeti.decreasingRearrangement (fun j ↦ ‖a j‖) k : ℂ)) n‖ := by
  let r : ℕ → ℝ := fun j ↦ ‖a j‖
  let b : ℕ → ℂ := fun k ↦ (TauCeti.decreasingRearrangement r k : ℂ)
  have hr₀ : ∀ j : ℕ, 0 ≤ r j := fun j ↦ norm_nonneg (a j)
  have hsum_le := sum_le_sum_decreasingRearrangement hr₀ ha (Finset.range (n + 1))
  rw [Finset.card_range] at hsum_le
  have hdiv_le :
      (∑ k ∈ Finset.range (n + 1), r k) / ((n + 1 : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.range (n + 1), TauCeti.decreasingRearrangement r k) / ((n + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)
  have hb_eq :
      cesaroMean b n =
        (((∑ k ∈ Finset.range (n + 1), TauCeti.decreasingRearrangement r k) /
          ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [cesaroMean_def, div_eq_inv_mul]
    push_cast [b]
    rfl
  have hrearr_nonneg :
      0 ≤ (∑ k ∈ Finset.range (n + 1), TauCeti.decreasingRearrangement r k) / ((n + 1 : ℕ) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ TauCeti.decreasingRearrangement_nonneg k)
      (Nat.cast_nonneg _)
  have hb_norm :
      ‖cesaroMean b n‖ =
        (∑ k ∈ Finset.range (n + 1), TauCeti.decreasingRearrangement r k) / ((n + 1 : ℕ) : ℝ) := by
    rw [hb_eq, Complex.norm_real, Real.norm_of_nonneg hrearr_nonneg]
  exact (norm_cesaroMean_le a n).trans (hdiv_le.trans_eq hb_norm.symm)

/-- **Discrete Hardy inequality for general `ℓ^p` sequences:**
if `1 < p` and `a ∈ ℓ^p`, then `n ↦ ‖cesaroMean a n‖ ^ p` is summable and
`(∑' n, ‖cesaroMean a n‖ ^ p) ^ (1 / p) ≤ (p / (p - 1)) * (∑' n, ‖a n‖ ^ p) ^ (1 / p)`. -/
theorem tsum_norm_cesaroMean_rpow_le {p : ℝ} (hp : 1 < p) {a : ℕ → ℂ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    Summable (fun n : ℕ ↦ ‖cesaroMean a n‖ ^ p) ∧
      (∑' n : ℕ, ‖cesaroMean a n‖ ^ p) ^ (1 / p) ≤
        (p / (p - 1)) * (∑' n : ℕ, ‖a n‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ ^ p := summable_norm_rpow_of_memℓp hp ha
  let r : ℕ → ℝ := fun j ↦ ‖a j‖
  have hr₀ : ∀ j : ℕ, 0 ≤ r j := fun j ↦ norm_nonneg (a j)
  have hr_null : Tendsto r cofinite (nhds 0) := by
    have hrpow_null : Tendsto (fun j : ℕ ↦ (‖a j‖ ^ p)) cofinite (nhds 0) :=
      ha_sum.tendsto_cofinite_zero
    have hcont := (Real.continuous_rpow_const (one_div_nonneg.2 hp0.le)).tendsto 0
    rw [Real.zero_rpow (one_div_ne_zero hp0.ne')] at hcont
    refine (hcont.comp hrpow_null).congr fun j ↦ ?_
    simp [r, ← Real.rpow_mul (norm_nonneg (a j)), hp0.ne']
  have hbdd : BddAbove (Set.range r) := hr_null.bddAbove_range_of_cofinite
  let b : ℕ → ℂ := fun k ↦ (TauCeti.decreasingRearrangement r k : ℂ)
  have hb_norm (k : ℕ) : ‖b k‖ = TauCeti.decreasingRearrangement r k := by
    simp [b, Complex.norm_real, Real.norm_of_nonneg (TauCeti.decreasingRearrangement_nonneg k)]
  have hb_anti : Antitone fun k : ℕ ↦ ‖b k‖ := by
    intro m n hmn
    dsimp only
    rw [hb_norm m, hb_norm n]
    exact TauCeti.antitone_decreasingRearrangement hmn
  have hfin_gt {δ : ℝ} (hδ : 0 < δ) : Set.Finite {j : ℕ | δ < r j} := by
    have hev : ∀ᶠ j in cofinite, r j < δ := hr_null.eventually (gt_mem_nhds hδ)
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun j hj ↦ not_lt.2 hj.le
  have hex_emb (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
      ∃ σ : Fin N ↪ ℕ, ∀ k : Fin N, TauCeti.decreasingRearrangement r k - ε ≤ r (σ k) := by
    induction N with
    | zero => exact ⟨Function.Embedding.ofIsEmpty, fun k ↦ Fin.elim0 k⟩
    | succ N ih =>
      obtain ⟨σ, hσ⟩ := ih
      have hj : ∃ j : ℕ, j ∉ Finset.image σ Finset.univ ∧
          TauCeti.decreasingRearrangement r N - ε ≤ r j := by
        by_cases hlt : ε < TauCeti.decreasingRearrangement r N
        · have hδ : 0 < TauCeti.decreasingRearrangement r N - ε := sub_pos.2 hlt
          let S : Finset ℕ := (hfin_gt hδ).toFinset
          have hcard : N + 1 ≤ S.card := by
            by_contra! hle
            have hle' : S.card ≤ N := Nat.lt_succ_iff.1 hle
            have hdr : TauCeti.decreasingRearrangement r N ≤
                TauCeti.decreasingRearrangement r N - ε := by
              refine TauCeti.decreasingRearrangement_le_of_card_le (s := S) hδ.le hle'
                fun j hj ↦ ?_
              exact not_lt.1 fun h ↦ hj ((hfin_gt hδ).mem_toFinset.2 h)
            linarith
          have hcard_img : (Finset.image σ Finset.univ).card < S.card := by
            calc
              (Finset.image σ Finset.univ).card ≤ (Finset.univ : Finset (Fin N)).card :=
                Finset.card_image_le
              _ = N := Finset.card_fin N
              _ < N + 1 := Nat.lt_succ_self N
              _ ≤ S.card := hcard
          obtain ⟨j, hjS, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_img
          refine ⟨j, hj_not, ?_⟩
          exact ((hfin_gt hδ).mem_toFinset.1 hjS).le
        · obtain ⟨j, hj_not⟩ := Infinite.exists_notMem_finset (Finset.image σ Finset.univ)
          refine ⟨j, hj_not, ?_⟩
          have hle : TauCeti.decreasingRearrangement r N - ε ≤ 0 := by linarith
          exact hle.trans (hr₀ j)
      obtain ⟨j, hj_not, hj_le⟩ := hj
      let f : Fin (N + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ σ i) j
      refine ⟨⟨f, ?_⟩, ?_⟩
      · intro x y hxy
        cases x using Fin.lastCases <;> cases y using Fin.lastCases
        · rfl
        · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hxy
          exact (hj_not (Finset.mem_image.2 ⟨_, Finset.mem_univ _, hxy.symm⟩)).elim
        · simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at hxy
          exact (hj_not (Finset.mem_image.2 ⟨_, Finset.mem_univ _, hxy⟩)).elim
        · simp only [f, Fin.snoc_castSucc] at hxy
          exact congrArg Fin.castSucc (σ.injective hxy)
      · intro k
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · change TauCeti.decreasingRearrangement r N - ε ≤ r (f (Fin.last N))
          simp only [f, Fin.snoc_last]
          exact hj_le
        · change TauCeti.decreasingRearrangement r k' - ε ≤ r (f k'.castSucc)
          simp only [f, Fin.snoc_castSucc]
          exact hσ k'
  have hsum_range_le (N : ℕ) :
      ∑ k ∈ Finset.range N, ‖b k‖ ^ p ≤ ∑' j : ℕ, ‖a j‖ ^ p := by
    have hε_le (m : ℕ) :
        ∑ k ∈ Finset.range N, (max 0 (‖b k‖ - ((m + 1 : ℕ) : ℝ)⁻¹)) ^ p ≤
          ∑' j : ℕ, ‖a j‖ ^ p := by
      obtain ⟨σ, hσ⟩ :=
        hex_emb ((m + 1 : ℕ) : ℝ)⁻¹ (inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos m))) N
      calc
        ∑ k ∈ Finset.range N, (max 0 (‖b k‖ - ((m + 1 : ℕ) : ℝ)⁻¹)) ^ p
            = ∑ k : Fin N, (max 0 (‖b k‖ - ((m + 1 : ℕ) : ℝ)⁻¹)) ^ p :=
          (Fin.sum_univ_eq_sum_range _ N).symm
        _ ≤ ∑ k : Fin N, ‖a (σ k)‖ ^ p := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          refine Real.rpow_le_rpow (le_max_left _ _) ?_ hp0.le
          refine max_le (norm_nonneg _) ?_
          rw [hb_norm k]
          exact hσ k
        _ = ∑ j ∈ Finset.univ.map σ, ‖a j‖ ^ p :=
          (Finset.sum_map Finset.univ σ (fun j ↦ ‖a j‖ ^ p)).symm
        _ ≤ ∑' j : ℕ, ‖a j‖ ^ p :=
          ha_sum.sum_le_tsum (Finset.univ.map σ) (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have htend_k (k : ℕ) :
        Tendsto (fun m : ℕ ↦ (max 0 (‖b k‖ - ((m + 1 : ℕ) : ℝ)⁻¹)) ^ p)
          atTop (nhds (‖b k‖ ^ p)) := by
      have hsucc : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop :=
        tendsto_atTop_atTop.2 fun n ↦ ⟨n, fun m hm ↦ by omega⟩
      have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsucc)
      have hsub : Tendsto (fun m : ℕ ↦ max 0 (‖b k‖ - ((m + 1 : ℕ) : ℝ)⁻¹)) atTop
          (nhds (max 0 (‖b k‖ - 0))) :=
        tendsto_const_nhds.max (tendsto_const_nhds.sub hinv)
      rw [sub_zero, max_eq_right (norm_nonneg _)] at hsub
      exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp hsub
    have htend_aux (M : ℕ) :
        Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range M, (max 0 (‖b k‖ - ((m + 1 : ℕ) : ℝ)⁻¹)) ^ p)
          atTop (nhds (∑ k ∈ Finset.range M, ‖b k‖ ^ p)) := by
      induction M with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (htend_k n)
    have htend := htend_aux N
    exact le_of_tendsto htend (Eventually.of_forall hε_le)
  have hb_sum : Summable fun k : ℕ ↦ ‖b k‖ ^ p :=
    summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_range_le
  have hb_mem : Memℓp b (ENNReal.ofReal p) := by
    refine memℓp_gen ?_
    simpa [ENNReal.toReal_ofReal hp0.le] using hb_sum
  have htsum_le_a : ∑' k : ℕ, ‖b k‖ ^ p ≤ ∑' k : ℕ, ‖a k‖ ^ p :=
    hb_sum.tsum_le_of_sum_range_le hsum_range_le
  obtain ⟨hb_csum, hb_le⟩ := discrete_hardy_inequality_of_antitone hp hb_mem hb_anti
  have htsum_rpow_le :
      (∑' k : ℕ, ‖b k‖ ^ p) ^ (1 / p) ≤ (∑' k : ℕ, ‖a k‖ ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htsum_le_a
      (one_div_nonneg.2 hp0.le)
  replace hb_le :
      (∑' n : ℕ, ‖cesaroMean b n‖ ^ p) ^ (1 / p) ≤
        (p / (p - 1)) * (∑' k : ℕ, ‖a k‖ ^ p) ^ (1 / p) :=
    hb_le.trans (mul_le_mul_of_nonneg_left htsum_rpow_le
      (div_nonneg hp0.le (sub_pos.2 hp).le))
  have hpt_le (n : ℕ) : ‖cesaroMean a n‖ ^ p ≤ ‖cesaroMean b n‖ ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_cesaroMean_le_decreasingRearrangement hbdd n) hp0.le
  have ha_csum : Summable fun n : ℕ ↦ ‖cesaroMean a n‖ ^ p :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hpt_le hb_csum
  refine ⟨ha_csum, ?_⟩
  have htsum_le : ∑' n : ℕ, ‖cesaroMean a n‖ ^ p ≤ ∑' n : ℕ, ‖cesaroMean b n‖ ^ p :=
    ha_csum.tsum_le_tsum hpt_le hb_csum
  have hrpow_le :
      (∑' n : ℕ, ‖cesaroMean a n‖ ^ p) ^ (1 / p) ≤
        (∑' n : ℕ, ‖cesaroMean b n‖ ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htsum_le
      (one_div_nonneg.2 hp0.le)
  exact hrpow_le.trans hb_le

/-- The Cesàro mean sequence `cesaroMean a` belongs to `ℓ^p` whenever `1 < p` and `a ∈ ℓ^p`. -/
theorem cesaroMean_memℓp {p : ℝ} (hp : 1 < p) (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    Memℓp (cesaroMean a) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  exact (tsum_norm_cesaroMean_rpow_le hp (lp.memℓp a)).1

/-- **Discrete Hardy inequality on `lp`:**
for `1 < p` and `a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)`,
`‖⟨cesaroMean a, cesaroMean_memℓp hp a⟩‖ ≤ (p / (p - 1)) * ‖a‖`. -/
theorem discrete_hardy_inequality {p : ℝ} (hp : 1 < p)
    (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    ‖(⟨cesaroMean a, cesaroMean_memℓp hp a⟩ : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p))‖ ≤
      (p / (p - 1)) * ‖a‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  rw [lp.norm_eq_tsum_rpow hq_pos, lp.norm_eq_tsum_rpow hq_pos, ENNReal.toReal_ofReal hp0.le]
  exact (tsum_norm_cesaroMean_rpow_le hp (lp.memℓp a)).2

end RearrangementHardy

/-! ### Continuous linear Cesàro operator, sharpness, and concrete witness -/

section CesaroOperatorAndSharpness

/-- The continuous linear Cesàro averaging operator on `lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)`
for `1 < p`. -/
noncomputable def cesaroLp {p : ℝ} (hp : 1 < p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
    lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨cesaroMean a, cesaroMean_memℓp hp a⟩
      map_add' := fun a b ↦ by
        ext n
        exact cesaroMean_add a b n
      map_smul' := fun c a ↦ by
        ext n
        exact cesaroMean_smul c a n }
    (p / (p - 1)) fun a ↦ discrete_hardy_inequality hp a

/-- Coordinate evaluation formula for `cesaroLp`. -/
@[simp, grind =]
theorem cesaroLp_apply {p : ℝ} (hp : 1 < p)
    (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) (n : ℕ) :
    cesaroLp hp a n = cesaroMean a n := by
  simp [cesaroLp]

/-- Operator norm upper bound `‖cesaroLp hp‖ ≤ p / (p - 1)`. -/
theorem norm_cesaroLp_le {p : ℝ} (hp : 1 < p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
    ‖cesaroLp hp‖ ≤ p / (p - 1) :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  LinearMap.mkContinuous_norm_le _ (div_nonneg (zero_lt_one.trans hp).le (sub_pos.2 hp).le)
    fun a ↦ discrete_hardy_inequality hp a

private theorem cesaro_test_integral_bound {p : ℝ} (hp : 1 < p) (n : ℕ) :
    (p / (p - 1)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  have hlt : -1 < -(1 / p) := by
    have : 1 / p < 1 := (div_lt_one hp0).2 hp
    linarith
  have hsum_int :
      ∑ k ∈ Finset.range (n + 1),
          ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(1 / p)) =
        ∫ x in (1 : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-(1 / p)) := by
    let g : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x : ℝ ↦ x ^ (-(1 / p))) (a := g) (n := n + 1) fun _ _ ↦
      intervalIntegral.intervalIntegrable_rpow' hlt
    have hg0 : g 0 = 1 := by simp [g]
    have hg_succ (k : ℕ) : g (k + 1) = ((k + 2 : ℕ) : ℝ) := by
      push_cast [g]
      ring
    have hg_n : g (n + 1) = ((n + 2 : ℕ) : ℝ) := hg_succ n
    rw [hg0, hg_n] at h
    simpa only [g, hg_succ] using h
  have hpiece (k : ℕ) :
      ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(1 / p)) ≤
        ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hconst_int :
        ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) =
          ∫ _x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast
      ring
    rw [hconst_int]
    refine intervalIntegral.integral_mono_on hk_le (intervalIntegral.intervalIntegrable_rpow' hlt)
      intervalIntegrable_const fun x hx ↦ ?_
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
    exact Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (neg_nonpos.2 (one_div_nonneg.2 hp0.le))
  have hint_exact :
      ∫ x in (1 : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-(1 / p)) =
        (p / (p - 1)) * (((n + 2 : ℕ) : ℝ) ^ (1 - 1 / p) - 1) := by
    rw [integral_rpow (Or.inl hlt), Real.one_rpow]
    have hexp : -(1 / p) + 1 = 1 - 1 / p := by ring
    have hden : 1 - 1 / p = (p - 1) / p := by field_simp [hp0.ne']
    rw [hexp, hden, div_div_eq_mul_div, mul_comm]
    ring
  have hmon_n :
      ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / p) ≤ ((n + 2 : ℕ) : ℝ) ^ (1 - 1 / p) := by
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hexp : 0 ≤ 1 - 1 / p := by linarith
    exact Real.rpow_le_rpow hn_pos.le hle hexp
  have hsum_low :
      (p / (p - 1)) * (((n + 1 : ℕ) : ℝ) ^ (1 - 1 / p) - 1) ≤
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
    calc
      (p / (p - 1)) * (((n + 1 : ℕ) : ℝ) ^ (1 - 1 / p) - 1)
          ≤ (p / (p - 1)) * (((n + 2 : ℕ) : ℝ) ^ (1 - 1 / p) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hmon_n 1)
          (div_nonneg hp0.le (sub_pos.2 hp).le)
      _ = ∫ x in (1 : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-(1 / p)) := hint_exact.symm
      _ = ∑ k ∈ Finset.range (n + 1),
            ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(1 / p)) := hsum_int.symm
      _ ≤ ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) :=
        Finset.sum_le_sum fun k _ ↦ hpiece k
  have hmul := mul_le_mul_of_nonneg_left hsum_low (inv_nonneg.2 hn_pos.le)
  have hrpow_mul :
      ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / p) =
        ((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    congr 1
    ring
  calc
    (p / (p - 1)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) - ((n + 1 : ℕ) : ℝ)⁻¹)
        = (p / (p - 1)) *
            (((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / p) -
              ((n + 1 : ℕ) : ℝ)⁻¹) := by
      rw [hrpow_mul]
    _ = ((n + 1 : ℕ) : ℝ)⁻¹ * ((p / (p - 1)) * (((n + 1 : ℕ) : ℝ) ^ (1 - 1 / p) - 1)) := by
      ring
    _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) := hmul

private noncomputable def hardyRemainderSeq (p : ℝ) (n : ℕ) : ℂ :=
  (((p / (p - 1)) * ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)

private theorem memℓp_hardyRemainderSeq {p : ℝ} (hp : 1 < p) :
    Memℓp (hardyRemainderSeq p) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc_pos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.2 hp)
  have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹ := Real.summable_nat_rpow_inv.2 hp
  have hshift : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hnat
  have hconst : Summable fun n : ℕ ↦ (p / (p - 1)) ^ p * (((n + 1 : ℕ) : ℝ) ^ p)⁻¹ :=
    hshift.mul_left ((p / (p - 1)) ^ p)
  have hr_sum : Summable fun n : ℕ ↦ ‖hardyRemainderSeq p n‖ ^ p := by
    refine hconst.congr fun n ↦ ?_
    have hnonneg : 0 ≤ (p / (p - 1)) * ((n + 1 : ℕ) : ℝ)⁻¹ :=
      mul_nonneg hc_pos.le (inv_nonneg.2 (Nat.cast_nonneg _))
    have hnorm : ‖hardyRemainderSeq p n‖ = (p / (p - 1)) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [hardyRemainderSeq, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [hnorm, Real.mul_rpow hc_pos.le (inv_nonneg.2 (Nat.cast_nonneg _)),
      Real.inv_rpow (Nat.cast_nonneg _)]
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  exact hr_sum

private noncomputable def hardyTestSeq (p : ℝ) (N k : ℕ) : ℂ :=
  if k < N then ((((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) : ℝ) : ℂ) else 0

private theorem memℓp_hardyTestSeq {p : ℝ} (hp : 1 < p) (N : ℕ) :
    Memℓp (hardyTestSeq p N) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
  have hkn : ¬k < N := by simpa using hk
  simp [hardyTestSeq, hkn, Real.zero_rpow hp0.ne']

private theorem norm_hardyTestSeq_rpow {p : ℝ} (hp : 1 < p) (N : ℕ) :
    ‖(⟨hardyTestSeq p N, memℓp_hardyTestSeq hp N⟩ :
        lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p))‖ ^ p =
      ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  let a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) := ⟨hardyTestSeq p N, memℓp_hardyTestSeq hp N⟩
  change ‖a‖ ^ p = _
  have hnorm_eq := lp.norm_rpow_eq_tsum hq_pos a
  rw [ENNReal.toReal_ofReal hp0.le] at hnorm_eq
  rw [hnorm_eq]
  have htsum_eq : ∑' k : ℕ, ‖a k‖ ^ p = ∑ k ∈ Finset.range N, ‖a k‖ ^ p := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hkn : ¬k < N := by simpa using hk
    change ‖hardyTestSeq p N k‖ ^ p = 0
    simp [hardyTestSeq, hkn, Real.zero_rpow hp0.ne']
  rw [htsum_eq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < N := Finset.mem_range.1 hk
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
  change ‖hardyTestSeq p N k‖ ^ p = 1 / ((k : ℝ) + 1)
  simp only [hardyTestSeq, ite_eq_left hkn, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
  rw [← Real.rpow_mul hk_pos.le, neg_mul, one_div_mul_cancel hp0.ne',
    Real.rpow_neg_one, one_div, Nat.cast_add, Nat.cast_one]

/-- **Optimality of the discrete Hardy constant `p / (p - 1)`:**
for any `1 < p` and any `C < p / (p - 1)`, there exists a nonzero element `a ∈ ℓ^p` such that
`C * ‖a‖ < ‖cesaroLp hp a‖`. -/
theorem discrete_hardy_constant_optimal {p C : ℝ} (hp : 1 < p) (hC : C < p / (p - 1)) :
    ∃ a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p), a ≠ 0 ∧ C * ‖a‖ < ‖cesaroLp hp a‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  let c : ℝ := p / (p - 1)
  have hc_pos : 0 < c := div_pos hp0 (sub_pos.2 hp)
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  let R : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
    ⟨hardyRemainderSeq p, memℓp_hardyRemainderSeq hp⟩
  let a : ℕ → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
    fun N ↦ ⟨hardyTestSeq p N, memℓp_hardyTestSeq hp N⟩
  have ha_tendsto : Tendsto (fun N : ℕ ↦ ‖a N‖) atTop atTop := by
    have hpow : Tendsto (fun N : ℕ ↦ ‖a N‖ ^ p) atTop atTop := by
      simpa only [← norm_hardyTestSeq_rpow hp] using
        Real.tendsto_sum_range_one_div_nat_succ_atTop
    have ht := (tendsto_rpow_atTop (one_div_pos.2 hp0)).comp hpow
    refine ht.congr fun N ↦ ?_
    rw [Function.comp_apply, ← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have ha_lower (N : ℕ) : c * ‖a N‖ - ‖R‖ ≤ ‖cesaroLp hp (a N)‖ := by
    have hcoord_le (n : ℕ) :
        lp.toNorm ((c : ℂ) • a N) n ≤
          (lp.toNorm (cesaroLp hp (a N)) + lp.toNorm R) n := by
      change ‖(c : ℂ) * a N n‖ ≤ ‖cesaroLp hp (a N) n‖ + ‖R n‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      by_cases hn : n < N
      · have hfn : ‖a N n‖ = ((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
          change ‖hardyTestSeq p N n‖ = _
          rw [hardyTestSeq, ite_eq_left hn, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        have hces :
            cesaroLp hp (a N) n =
              ((((n + 1 : ℕ) : ℝ)⁻¹ *
                ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) : ℝ) : ℂ) := by
          rw [cesaroLp_apply, cesaroMean_def]
          have hsum_f :
              ∑ k ∈ Finset.range (n + 1), a N k =
                ((∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkN : k < N := (Finset.mem_range.1 hk).trans_le hn
            change hardyTestSeq p N k = _
            simp [hardyTestSeq, hkN]
          rw [hsum_f]
          push_cast
          rfl
        have hces_norm :
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) ≤
              ‖cesaroLp hp (a N) n‖ := by
          rw [hces, Complex.norm_real, Real.norm_eq_abs]
          exact le_abs_self _
        have hR_norm : ‖R n‖ = c * ((n + 1 : ℕ) : ℝ)⁻¹ := by
          change ‖hardyRemainderSeq p n‖ = _
          have hnonneg : 0 ≤ c * ((n + 1 : ℕ) : ℝ)⁻¹ :=
            mul_nonneg hc_pos.le (inv_nonneg.2 (Nat.cast_nonneg _))
          rw [hardyRemainderSeq, Complex.norm_real, Real.norm_of_nonneg hnonneg]
        rw [hfn, hR_norm]
        linarith [cesaro_test_integral_bound hp n]
      · have hzero : a N n = 0 := by
          change hardyTestSeq p N n = 0
          simp [hardyTestSeq, hn]
        rw [hzero, norm_zero, mul_zero]
        exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsum_rpow :
        ∑' n : ℕ, ‖((c : ℂ) • a N) n‖ ^ p ≤
          ∑' n : ℕ, ‖(lp.toNorm (cesaroLp hp (a N)) + lp.toNorm R) n‖ ^ p := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
      · have hle := hcoord_le n
        have hlhs : 0 ≤ lp.toNorm ((c : ℂ) • a N) n := norm_nonneg _
        have hrhs : (lp.toNorm (cesaroLp hp (a N)) + lp.toNorm R) n =
            ‖(lp.toNorm (cesaroLp hp (a N)) + lp.toNorm R) n‖ := by
          change ‖cesaroLp hp (a N) n‖ + ‖R n‖ = ‖‖cesaroLp hp (a N) n‖ + ‖R n‖‖
          rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [← hrhs]
        exact Real.rpow_le_rpow hlhs hle hp0.le
      · have hs1 := (lp.memℓp ((c : ℂ) • a N)).summable hq_pos
        rwa [ENNReal.toReal_ofReal hp0.le] at hs1
      · have hs2 := (lp.memℓp (lp.toNorm (cesaroLp hp (a N)) + lp.toNorm R)).summable hq_pos
        rwa [ENNReal.toReal_ofReal hp0.le] at hs2
    have hnorm_le :
        ‖(c : ℂ) • a N‖ ≤ ‖lp.toNorm (cesaroLp hp (a N)) + lp.toNorm R‖ := by
      rw [lp.norm_eq_tsum_rpow hq_pos, lp.norm_eq_tsum_rpow hq_pos, ENNReal.toReal_ofReal hp0.le]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_rpow
        (one_div_nonneg.2 hp0.le)
    have htri :
        ‖lp.toNorm (cesaroLp hp (a N)) + lp.toNorm R‖ ≤ ‖cesaroLp hp (a N)‖ + ‖R‖ := by
      calc
        ‖lp.toNorm (cesaroLp hp (a N)) + lp.toNorm R‖
            ≤ ‖lp.toNorm (cesaroLp hp (a N))‖ + ‖lp.toNorm R‖ := norm_add_le _ _
        _ = ‖cesaroLp hp (a N)‖ + ‖R‖ := by rw [lp.norm_toNorm, lp.norm_toNorm]
    have hsmul : ‖(c : ℂ) • a N‖ = c * ‖a N‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    linarith [hsmul ▸ hnorm_le, htri]
  have hδ : 0 < c - C := sub_pos.2 hC
  have hgt : ∃ N : ℕ, 1 ≤ N ∧ ‖R‖ / (c - C) < ‖a N‖ := by
    have h1 := (ha_tendsto.eventually_gt_atTop (‖R‖ / (c - C))).and (eventually_ge_atTop 1)
    obtain ⟨N, hN_gt, hN_ge⟩ := h1.exists
    exact ⟨N, hN_ge, hN_gt⟩
  obtain ⟨N, hN1, hN_gt⟩ := hgt
  refine ⟨a N, ?_, ?_⟩
  · intro hzero
    have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) ↦ x 0) hzero
    change hardyTestSeq p N 0 = 0 at h0
    simp [hardyTestSeq] at h0
    omega
  · have hmul : ‖R‖ < (c - C) * ‖a N‖ := by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).1 hN_gt
    linarith [ha_lower N]

/-- Exact operator norm of the Cesàro operator on `ℓ^p`: `‖cesaroLp hp‖ = p / (p - 1)`. -/
theorem opNorm_cesaroLp_eq {p : ℝ} (hp : 1 < p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
    ‖cesaroLp hp‖ = p / (p - 1) :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  le_antisymm (norm_cesaroLp_le hp) <| by
    by_contra! hlt
    obtain ⟨a, _, ha_lt⟩ := discrete_hardy_constant_optimal hp hlt
    exact (ha_lt.trans_le ((cesaroLp hp).le_opNorm a)).false

/-- Concrete nontrivial witness at `p = 2`: for the unit vector `e₀ = lp.single (ENNReal.ofReal 2)
0 1`, `‖e₀‖ = 1`, `‖cesaroLp _ e₀‖ = π / √6`, and `‖cesaroLp _ e₀‖ < 2 * ‖e₀‖`. -/
theorem discrete_hardy_witness_single_zero :
    let a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal 2) := lp.single (ENNReal.ofReal 2) (0 : ℕ) (1 : ℂ)
    ‖a‖ = 1 ∧
      ‖cesaroLp (one_lt_two : (1 : ℝ) < 2) a‖ = Real.pi / Real.sqrt 6 ∧
      ‖cesaroLp (one_lt_two : (1 : ℝ) < 2) a‖ < 2 * ‖a‖ := by
  intro a
  have hp2 : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.2 (by norm_num)
  have ha_norm : ‖a‖ = 1 := by
    simp [a, lp.norm_single hp2]
  have hces_eval (n : ℕ) : cesaroLp (one_lt_two : (1 : ℝ) < 2) a n = ((n : ℂ) + 1)⁻¹ := by
    rw [cesaroLp_apply, cesaroMean_apply]
    have hsum : ∑ k ∈ Finset.range (n + 1), a k = 1 := by
      have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.succ_pos n)
      rw [Finset.sum_eq_single 0]
      · simp [a]
      · intro k _ hk0
        simp [a, lp.single_apply, Pi.single_eq_of_ne hk0]
      · intro hnot
        exact (hnot h0).elim
    rw [hsum, mul_one]
  have hq_pos : 0 < (ENNReal.ofReal 2).toReal := by
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)).2 hasSum_zeta_two
    simpa using h0
  have hces_norm : ‖cesaroLp (one_lt_two : (1 : ℝ) < 2) a‖ = Real.pi / Real.sqrt 6 := by
    rw [lp.norm_eq_tsum_rpow hq_pos, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    have hrew :
        (fun n : ℕ ↦ ‖cesaroLp (one_lt_two : (1 : ℝ) < 2) a n‖ ^ (2 : ℝ)) =
          fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      ext n
      rw [hces_eval n, norm_inv]
      have hn1 : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hn1, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_two, inv_pow,
        one_div]
    rw [hrew, hzeta.tsum_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg Real.pi),
      Real.sqrt_sq Real.pi_pos.le]
  have hlt : Real.pi / Real.sqrt 6 < 2 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    nlinarith [Real.pi_lt_four, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
  refine ⟨ha_norm, hces_norm, ?_⟩
  rw [hces_norm, ha_norm, mul_one]
  exact hlt

end CesaroOperatorAndSharpness

end Papers.arxiv_2307_04971
