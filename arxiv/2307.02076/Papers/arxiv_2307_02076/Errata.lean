module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth M. Mayer, Laura Cottatellucci,
   Robert Schober, "Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power
   Supply in an Indoor Space", arXiv:2307.02076 (v1), https://arxiv.org/abs/2307.02076, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3407861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02076.Optimization
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Analytical Discrepancy Counterexamples

Formalizes concrete, standard-Lean-axiom counterexamples witnessing the analytical
discrepancies in `arXiv:2307.02076v1`:

1. `errata_l2_density_unbounded` and `errata_dirac_not_abs_cont` (Lemma 1 & Appendix A):
   normalized nonnegative probability densities on `[-1, 1]²` have unbounded `L²` norm, and point
   masses (such as `δ_{(0,0)}`) are singular with respect to 2D Lebesgue measure.
2. `errata_lagrangian_joint_max_unbounded` (Lemma 2, eq. `(Problem: Lagrangian General Problem)`):
   unconstrained maximization over `o ∈ ℝ` without `∑ λ = 1` is unbounded above.
3. `errata_critical_receiver_zero_multiplier` (Lemma 2, `λ_{xz} > 0` for all `r ∈ R_crit`):
   a 3-receiver geometry where all 3 receivers are critical for the unique max-min optimizer, yet
   every nonnegative KKT multiplier vector forces `λ (3, 4) = 0`.
4. `errata_corollary_insufficient_without_feasibility` (Proposition 1 / Corollary 1):
   a 2-receiver geometry where `P_bad = δ_{(1,0)}` satisfies the support-maximizing dual
   conditions at `m = 3/10` yet achieves only `1/10 < 3/10` at receiver `(-2, 0)`.
5. `errata_fBar2_deriv_zero_away_from_rx` (Appendix E): the partial derivative `∂\bar{f}/∂a_x` can
   vanish at points `a_x` distinct from every critical receiver's `x`-coordinate.
6. `errata_positive_measure_nowhere_dense` (Appendix F): positive 2D Lebesgue measure of a closed
   set does not imply it contains a non-empty open subset.
7. `errata_asymmetric_optimal_dist` (`Text/Methods.tex:167`): even on a reflection-symmetric room,
   transmit aperture, and receiver lattice, an optimal power distribution need not be `x`- or
   `z`-reflection symmetric, and breaking symmetry need not reduce the objective value.

## Source correspondence

* `Text/Methods.tex` (`arXiv:2307.02076v1`): Lemma
  `\label{lemma: Omega set}`, Lemma `\label{lemma: Lagrangian General Problem}`, Proposition
  `\label{proposition: Necessary and Sufficient Constraints}`, Corollary
  `\label{corollary: Optimality of distribution iff two equations hold}`, Propositions
  `\label{proposition: Nowhere dense set}`–`\label{proposition: Measure zero}`, and the symmetry
  claim at `Text/Methods.tex:167` (see also `Text/Performance_Sensitivity_Analysis.tex:36`).
* `Text/Appendix.tex`: Appendix A,
  Appendix B, Appendices C–D, Appendix E, and Appendix F.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_02076

/-! ### 1. L² Unboundedness and Dirac Singularity (Lemma 1 & Appendix A) -/

/-- Concentrating square `[-1/(n+1), 1/(n+1)]² ⊆ [-1, 1]²` for the `L²` counterexample. -/
noncomputable def errataBox (n : ℕ) : Set (ℝ × ℝ) :=
  Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) ×ˢ
    Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))

theorem errataBox_def (n : ℕ) :
    errataBox n = Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) ×ˢ
      Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) := by rw [errataBox]

@[simp]
theorem mem_errataBox (n : ℕ) (a : ℝ × ℝ) :
    a ∈ errataBox n ↔
      (-(1 / ((n : ℝ) + 1)) ≤ a.1 ∧ a.1 ≤ 1 / ((n : ℝ) + 1)) ∧
        (-(1 / ((n : ℝ) + 1)) ≤ a.2 ∧ a.2 ≤ 1 / ((n : ℝ) + 1)) := by
  rw [errataBox_def, mem_prod, mem_Icc, mem_Icc]

private theorem measurableSet_errataBox (n : ℕ) : MeasurableSet (errataBox n) := by
  rw [errataBox_def]; exact measurableSet_Icc.prod measurableSet_Icc

private theorem errataBox_subset_unitSquare (n : ℕ) :
    errataBox n ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  intro a ha; rw [mem_errataBox] at ha
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [mem_prod, mem_Icc, mem_Icc]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem errataBox_subset_carrier {room : CuboidRoom} (tx : TransmitRectangle room) :
    ∃ N : ℕ, ∀ n ≥ N, errataBox n ⊆ tx.carrier := by
  have hmin_pos : 0 < min (tx.Lax / 2) (tx.Laz / 2) :=
    lt_min (half_pos tx.hLax_pos) (half_pos tx.hLaz_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (tx.Lax / 2) (tx.Laz / 2))
  refine ⟨N, fun n hn a ha ↦ ?_⟩
  rw [mem_errataBox] at ha; rw [tx.mem_carrier]
  have hn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hinv : 1 / ((n : ℝ) + 1) ≤ min (tx.Lax / 2) (tx.Laz / 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / min (tx.Lax / 2) (tx.Laz / 2) < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hmin_pos] at h1; linarith
  have hx : 1 / ((n : ℝ) + 1) ≤ tx.Lax / 2 := hinv.trans (min_le_left _ _)
  have hz : 1 / ((n : ℝ) + 1) ≤ tx.Laz / 2 := hinv.trans (min_le_right _ _)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem volume_errataBox_real (n : ℕ) :
    ((volume : Measure (ℝ × ℝ)) (errataBox n)).toReal = 4 / ((n : ℝ) + 1) ^ 2 := by
  have hvol : (volume : Measure (ℝ × ℝ)) (errataBox n) =
      (volume : Measure ℝ) (Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) *
        (volume : Measure ℝ) (Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) := by
    rw [errataBox_def, Measure.volume_eq_prod, Measure.prod_prod]
  have hdiff_nn : 0 ≤ 1 / ((n : ℝ) + 1) - -(1 / ((n : ℝ) + 1)) := by
    rw [sub_neg_eq_add]; positivity
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hvol, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdiff_nn]
  field_simp; ring

/-- Sequence of normalized nonnegative probability densities concentrated on `errataBox n`. -/
noncomputable def errataDensity (n : ℕ) (a : ℝ × ℝ) : ℝ :=
  (errataBox n).indicator (fun _ ↦ ((n : ℝ) + 1) ^ 2 / 4) a

theorem errataDensity_def (n : ℕ) :
    errataDensity n = (errataBox n).indicator (fun _ ↦ ((n : ℝ) + 1) ^ 2 / 4) := by
  ext a; rw [errataDensity]

@[simp]
theorem errataDensity_apply (n : ℕ) (a : ℝ × ℝ) :
    errataDensity n a = (errataBox n).indicator (fun _ ↦ ((n : ℝ) + 1) ^ 2 / 4) a := by
  rw [errataDensity]

private theorem errataDensity_integral (n : ℕ) :
    ∫ a, errataDensity n a ∂(volume : Measure (ℝ × ℝ)) = 1 := by
  rw [errataDensity_def, integral_indicator (measurableSet_errataBox n),
    setIntegral_const, Measure.real_def, volume_errataBox_real, smul_eq_mul]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem errataDensity_sq_integral (n : ℕ) :
    ∫ a, (errataDensity n a) ^ 2 ∂(volume : Measure (ℝ × ℝ)) = ((n : ℝ) + 1) ^ 2 / 4 := by
  have hfn : (fun a ↦ (errataDensity n a) ^ 2) =
      (errataBox n).indicator (fun _ ↦ (((n : ℝ) + 1) ^ 2 / 4) ^ 2) := by
    ext a; rw [errataDensity_apply]; by_cases ha : a ∈ errataBox n <;> simp [ha]
  rw [hfn, integral_indicator (measurableSet_errataBox n),
    setIntegral_const, Measure.real_def, volume_errataBox_real, smul_eq_mul]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Concrete `L²`-unboundedness counterexample refuting Lemma 1 and Appendix A's claim that
normalized nonnegative densities `p ∈ Ω` are uniformly bounded in `L²([-1, 1]²)`. -/
theorem errata_l2_density_unbounded :
    (∀ n a, 0 ≤ errataDensity n a) ∧
    (∀ n a, a ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → errataDensity n a = 0) ∧
    (∀ n, ∫ a, errataDensity n a ∂(volume : Measure (ℝ × ℝ)) = 1) ∧
    (∀ n, ∫ a, (errataDensity n a) ^ 2 ∂(volume : Measure (ℝ × ℝ)) =
      ((n : ℝ) + 1) ^ 2 / 4) ∧
    (∀ B : ℝ, ∃ n : ℕ,
      B < ∫ a, (errataDensity n a) ^ 2 ∂(volume : Measure (ℝ × ℝ))) := by
  refine ⟨?_, ?_, errataDensity_integral, errataDensity_sq_integral, ?_⟩
  · intro n a; rw [errataDensity_apply]; exact indicator_nonneg (fun _ _ ↦ by positivity) a
  · intro n a ha; rw [errataDensity_apply, indicator_of_notMem]
    exact fun hbox ↦ ha (errataBox_subset_unitSquare n hbox)
  · intro B; obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (4 * B)); refine ⟨n, ?_⟩
    rw [errataDensity_sq_integral]
    have hB : 4 * B < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    have hsq : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
    linarith

/-- For any transmit aperture `tx`, all sufficiently concentrated `errataDensity n` vanish outside
`tx.carrier`, integrate to `1` over `tx.carrier`, and have unbounded `L²` norm on `tx.carrier`. -/
theorem errata_l2_density_unbounded_on_aperture {room : CuboidRoom}
    (tx : TransmitRectangle room) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ a, a ∉ tx.carrier → errataDensity n a = 0) ∧
      (∫ a in tx.carrier, errataDensity n a ∂(volume : Measure (ℝ × ℝ)) = 1) ∧
      (∫ a in tx.carrier, (errataDensity n a) ^ 2 ∂(volume : Measure (ℝ × ℝ)) =
        ((n : ℝ) + 1) ^ 2 / 4) := by
  obtain ⟨N, hN⟩ := errataBox_subset_carrier tx
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub := hN n hn
  have hmeas : MeasurableSet tx.carrier := tx.isClosed_carrier.measurableSet
  have hzero : ∀ a, a ∉ tx.carrier → errataDensity n a = 0 := fun a ha ↦ by
    rw [errataDensity_apply, indicator_of_notMem]; exact fun hbox ↦ ha (hsub hbox)
  refine ⟨hzero, ?_, ?_⟩
  · have h_ind : tx.carrier.indicator (errataDensity n) = errataDensity n := by
      ext a; by_cases ha : a ∈ tx.carrier
      · simp [ha]
      · rw [indicator_of_notMem ha, hzero a ha]
    rw [← integral_indicator hmeas, h_ind, errataDensity_integral]
  · have h_ind : tx.carrier.indicator (fun a ↦ (errataDensity n a) ^ 2) =
        fun a ↦ (errataDensity n a) ^ 2 := by
      ext a; by_cases ha : a ∈ tx.carrier
      · simp [ha]
      · rw [indicator_of_notMem ha, hzero a ha, zero_pow two_ne_zero]
    rw [← integral_indicator hmeas, h_ind, errataDensity_sq_integral]

/-- Instantiation of `errata_l2_density_unbounded_on_aperture` at `sampleAperture`. -/
theorem errata_l2_density_unbounded_sampleAperture :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ a, a ∉ sampleAperture.carrier → errataDensity n a = 0) ∧
      (∫ a in sampleAperture.carrier, errataDensity n a ∂(volume : Measure (ℝ × ℝ)) = 1) ∧
      (∫ a in sampleAperture.carrier, (errataDensity n a) ^ 2
        ∂(volume : Measure (ℝ × ℝ)) = ((n : ℝ) + 1) ^ 2 / 4) :=
  errata_l2_density_unbounded_on_aperture sampleAperture

/-- The point-mass Dirac measure at `(0, 0) ∈ ℝ × ℝ` is not absolutely continuous with respect
to 2D Lebesgue measure, so optimal discrete measures cannot lie in `L²` as densities. -/
theorem errata_dirac_not_abs_cont :
    ¬ (Measure.dirac ((0, 0) : ℝ × ℝ) ≪ (volume : Measure (ℝ × ℝ))) := by
  intro h
  have hset : ({((0, 0) : ℝ × ℝ)} : Set (ℝ × ℝ)) = Icc (0 : ℝ) 0 ×ˢ Icc (0 : ℝ) 0 := by
    simp [Icc_self, singleton_prod_singleton]
  have hvol : (volume : Measure (ℝ × ℝ)) {((0, 0) : ℝ × ℝ)} = 0 := by
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; simp
  have hdir := h hvol
  rw [Measure.dirac_apply_of_mem (mem_singleton (0, 0))] at hdir
  exact one_ne_zero hdir

/-! ### 2. Unbounded Joint Lagrangian Maximization (Lemma 2) -/

/-- Whenever `∑ r ∈ rcrit, lam r ≠ 1`, unconstrained maximization over `o ∈ ℝ` of the augmented
objective in Lemma 2's eq. `(Problem: Lagrangian General Problem)` is unbounded above. -/
theorem errata_lagrangian_joint_max_unbounded (room : CuboidRoom)
    (tx : TransmitRectangle room) (rcrit : Finset (ℝ × ℝ))
    (P : PowerDist tx.carrier) (lam : ℝ × ℝ → ℝ)
    (hlam : ∑ r ∈ rcrit, lam r ≠ 1) :
    ∀ M : ℝ, ∃ o : ℝ,
      M < o - ∑ r ∈ rcrit, (o - rxPower P (floorKernelC tx r)) * lam r := by
  intro M
  let S : ℝ := ∑ r ∈ rcrit, lam r
  let C : ℝ := ∑ r ∈ rcrit, rxPower P (floorKernelC tx r) * lam r
  have hS : 1 - S ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  refine ⟨(M + 1 - C) / (1 - S), ?_⟩
  have hsplit : (1 - S) * ((M + 1 - C) / (1 - S)) + C = M + 1 := by field_simp; ring
  have hid : ((M + 1 - C) / (1 - S)) -
      ∑ r ∈ rcrit, (((M + 1 - C) / (1 - S)) - rxPower P (floorKernelC tx r)) * lam r =
      (1 - S) * ((M + 1 - C) / (1 - S)) + C := by
    have hsum : ∑ r ∈ rcrit,
        (((M + 1 - C) / (1 - S)) - rxPower P (floorKernelC tx r)) * lam r =
        ((M + 1 - C) / (1 - S)) * S - C := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp only [S, C]
    rw [hsum]; ring
  linarith

/-! ### 3. Critical Receiver Forced to Zero Multiplier (Lemma 2) -/

/-- Three-receiver counterexample room `12m × 100m × 12m`. -/
def room3 : CuboidRoom := ⟨12, 100, 12, by norm_num, by norm_num, by norm_num⟩

@[simp] theorem room3_Lx : room3.Lx = 12 := by rw [room3]
@[simp] theorem room3_Ly : room3.Ly = 100 := by rw [room3]
@[simp] theorem room3_Lz : room3.Lz = 12 := by rw [room3]

/-- Central `2m × 2m` ceiling transmit aperture `[-1, 1]²` for `room3`. -/
def tx3 : TransmitRectangle room3 :=
  ⟨2, 2, by norm_num, by rw [room3_Lx]; norm_num, by norm_num, by rw [room3_Lz]; norm_num⟩

@[simp] theorem tx3_Lax : tx3.Lax = 2 := by rw [tx3]
@[simp] theorem tx3_Laz : tx3.Laz = 2 := by rw [tx3]

theorem tx3_mem_carrier (a : ℝ × ℝ) :
    a ∈ tx3.carrier ↔ (-1 ≤ a.1 ∧ a.1 ≤ 1) ∧ (-1 ≤ a.2 ∧ a.2 ≤ 1) := by
  rw [tx3.mem_carrier, tx3_Lax, tx3_Laz]; norm_num

/-- Three-point receiver lattice `{(-5, 0), (5, 0), (3, 4)}` equidistant from `(0, 0)`. -/
noncomputable def rxGrid3 : Finset (ℝ × ℝ) := by classical exact {(-5, 0), (5, 0), (3, 4)}

theorem rxGrid3_def : rxGrid3 = by classical exact {(-5, 0), (5, 0), (3, 4)} := by rw [rxGrid3]

theorem mem_rxGrid3 (r : ℝ × ℝ) :
    r ∈ rxGrid3 ↔ r = (-5, 0) ∨ r = (5, 0) ∨ r = (3, 4) := by
  classical rw [rxGrid3_def]; simp only [Finset.mem_insert, Finset.mem_singleton]

theorem rxGrid3_subset_floorBox : ∀ r ∈ rxGrid3, r ∈ room3.floorBox := by
  intro r hr; rw [mem_rxGrid3] at hr; rw [room3.mem_floorBox, room3_Lx, room3_Lz]
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem integrable_floorKernelC {room : CuboidRoom} (tx : TransmitRectangle room)
    (r : ℝ × ℝ) (P : PowerDist tx.carrier) :
    Integrable (fun a : tx.carrier ↦ floorKernelC tx r a) (P : Measure tx.carrier) :=
  (floorKernelC tx r).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem rxGrid3_sum (g : ℝ × ℝ → ℝ) :
    ∑ r ∈ rxGrid3, g r = g (-5, 0) + g (5, 0) + g (3, 4) := by
  classical rw [rxGrid3_def]
  have h1' : ((-5, 0) : ℝ × ℝ) ∉ ({(5, 0), (3, 4)} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; norm_num
  have h2' : ((5, 0) : ℝ × ℝ) ∉ ({(3, 4)} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; norm_num
  rw [Finset.sum_insert h1', Finset.sum_insert h2', Finset.sum_singleton]; ring

private theorem pair_avg_le_room3 (a : ℝ × ℝ) :
    (1 / 2 : ℝ) * floorKernel room3 (-5, 0) a + (1 / 2 : ℝ) * floorKernel room3 (5, 0) a ≤
      1 / 10025 := by
  rw [floorKernel_def, floorKernel_def, room3_Ly]
  have h1 : ((-5 - a.1) ^ 2 + (100 : ℝ) ^ 2 + (0 - a.2) ^ 2)⁻¹ ≤ ((a.1 + 5) ^ 2 + 10000)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg a.2])
  have h2 : ((5 - a.1) ^ 2 + (100 : ℝ) ^ 2 + (0 - a.2) ^ 2)⁻¹ ≤ ((a.1 - 5) ^ 2 + 10000)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg a.2])
  have h_alg : (1 / 2 : ℝ) * ((a.1 + 5) ^ 2 + 10000)⁻¹ +
      (1 / 2 : ℝ) * ((a.1 - 5) ^ 2 + 10000)⁻¹ ≤ 1 / 10025 := by
    rw [← sub_nonneg]
    have hdiff : 1 / 10025 - ((1 / 2 : ℝ) * ((a.1 + 5) ^ 2 + 10000)⁻¹ +
        (1 / 2 : ℝ) * ((a.1 - 5) ^ 2 + 10000)⁻¹) = a.1 ^ 2 * (a.1 ^ 2 + 9925) /
          (10025 * ((a.1 + 5) ^ 2 + 10000) * ((a.1 - 5) ^ 2 + 10000)) := by field_simp; ring
    rw [hdiff]; positivity
  linarith

/-- On `room3`, `tx3`, `rxGrid3`, `δ_{(0,0)}` attains the exact max-min value `1 / 10025` with all
3 receivers critical, yet every nonnegative dual multiplier vector satisfying the upper bound
must assign `lam (3, 4) = 0`, refuting `λ_{xz} > 0` for all `r ∈ R_crit` in Lemma 2. -/
theorem errata_critical_receiver_zero_multiplier :
    (∀ r ∈ rxGrid3,
      rxPower (diracDist ⟨(0, 0), tx3.zero_mem_carrier⟩) (floorKernelC tx3 r) = 1 / 10025) ∧
    (∀ P : PowerDist tx3.carrier,
      ∃ r ∈ rxGrid3, rxPower P (floorKernelC tx3 r) ≤ 1 / 10025) ∧
    (∀ lam : ℝ × ℝ → ℝ,
      (∀ r ∈ rxGrid3, 0 ≤ lam r) →
      (0 < ∑ r ∈ rxGrid3, lam r) →
      (∀ a ∈ tx3.carrier,
        (∑ r ∈ rxGrid3, lam r * floorKernel room3 r a) / (∑ r ∈ rxGrid3, lam r) ≤
          1 / 10025) →
      lam (3, 4) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr; rw [mem_rxGrid3] at hr
    rw [rxPower_diracDist, floorKernelC_apply, floorKernel_def, room3_Ly]
    rcases hr with rfl | rfl | rfl <;> norm_num
  · intro P; by_contra! hgt
    have h1 := hgt (-5, 0) ((mem_rxGrid3 _).mpr (Or.inl rfl))
    have h2 := hgt (5, 0) ((mem_rxGrid3 _).mpr (Or.inr (Or.inl rfl)))
    have hf1 := integrable_floorKernelC tx3 (-5, 0) P
    have hf2 := integrable_floorKernelC tx3 (5, 0) P
    have havg : (1 / 2 : ℝ) * rxPower P (floorKernelC tx3 (-5, 0)) +
        (1 / 2 : ℝ) * rxPower P (floorKernelC tx3 (5, 0)) ≤ 1 / 10025 := by
      rw [rxPower_def, rxPower_def, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hf1.const_mul _) (hf2.const_mul _)]
      have hc : ∫ _ : tx3.carrier, (1 / 10025 : ℝ) ∂(P : Measure tx3.carrier) = 1 / 10025 := by
        simp
      rw [← hc]
      refine integral_mono ((hf1.const_mul _).add (hf2.const_mul _))
        (integrable_const _) fun a ↦ ?_
      simp only [floorKernelC_apply]; exact pair_avg_le_room3 a.1
    linarith
  · intro lam hlam_nonneg hlam_pos hbar
    by_contra h3_ne
    have hl1 : 0 ≤ lam (-5, 0) := hlam_nonneg (-5, 0) ((mem_rxGrid3 _).mpr (Or.inl rfl))
    have hl2 : 0 ≤ lam (5, 0) := hlam_nonneg (5, 0) ((mem_rxGrid3 _).mpr (Or.inr (Or.inl rfl)))
    have hl3 : 0 < lam (3, 4) := lt_of_le_of_ne
      (hlam_nonneg (3, 4) ((mem_rxGrid3 _).mpr (Or.inr (Or.inr rfl)))) (Ne.symm h3_ne)
    let eps : ℝ := min 1 (lam (3, 4) / (lam (-5, 0) + lam (5, 0) + 1))
    have heps_pos : 0 < eps := lt_min zero_lt_one (div_pos hl3 (by linarith))
    have heps_le_one : eps ≤ 1 := min_le_left _ _
    have heps_le_ratio : eps ≤ lam (3, 4) / (lam (-5, 0) + lam (5, 0) + 1) := min_le_right _ _
    have ha_mem : ((0, eps) : ℝ × ℝ) ∈ tx3.carrier := by
      rw [tx3_mem_carrier]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, heps_le_one⟩⟩
    have h_at_eps := hbar (0, eps) ha_mem
    simp_rw [rxGrid3_sum] at h_at_eps hlam_pos
    have h_cleared :
        lam (-5, 0) * (10025 + eps ^ 2)⁻¹ + lam (5, 0) * (10025 + eps ^ 2)⁻¹ +
          lam (3, 4) * (10025 - 8 * eps + eps ^ 2)⁻¹ ≤
            (1 / 10025) * (lam (-5, 0) + lam (5, 0) + lam (3, 4)) := by
      have h0 := (div_le_iff₀ hlam_pos).mp h_at_eps
      rw [floorKernel_def, floorKernel_def, floorKernel_def, room3_Ly] at h0
      convert h0 using 3 <;> ring_nf
    have hden3_pos : (0 : ℝ) < 10025 - 8 * eps + eps ^ 2 := by
      have : 10025 - 8 * eps + eps ^ 2 = 10009 + (4 - eps) ^ 2 := by ring
      rw [this]; positivity
    have h_gain : 7 * eps / 10025 ^ 2 ≤ (10025 - 8 * eps + eps ^ 2)⁻¹ - 1 / 10025 := by
      have hid : (10025 - 8 * eps + eps ^ 2)⁻¹ - 1 / 10025 =
          eps * (8 - eps) / (10025 * (10025 - 8 * eps + eps ^ 2)) := by field_simp; ring
      rw [hid]; exact div_le_div₀ (by nlinarith) (by nlinarith) (by positivity) (by nlinarith)
    have h_loss : 1 / 10025 - (10025 + eps ^ 2)⁻¹ ≤ eps ^ 2 / 10025 ^ 2 := by
      have hid : 1 / 10025 - (10025 + eps ^ 2)⁻¹ = eps ^ 2 / (10025 * (10025 + eps ^ 2)) := by
        field_simp; ring
      rw [hid]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have h_scaled : 7 * lam (3, 4) * eps ≤ (lam (-5, 0) + lam (5, 0)) * eps ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left h_gain hl3.le
      have h2 := mul_le_mul_of_nonneg_left h_loss (add_nonneg hl1 hl2)
      have h_ineq : lam (3, 4) * (7 * eps / 10025 ^ 2) ≤
          (lam (-5, 0) + lam (5, 0)) * (eps ^ 2 / 10025 ^ 2) := by linarith
      have := mul_le_mul_of_nonneg_right h_ineq (by positivity : (0 : ℝ) ≤ 10025 ^ 2)
      linarith
    have h_div : 7 * lam (3, 4) ≤ (lam (-5, 0) + lam (5, 0)) * eps := by
      nlinarith [mul_nonneg_iff.mp (by nlinarith :
        0 ≤ ((lam (-5, 0) + lam (5, 0)) * eps - 7 * lam (3, 4)) * eps)]
    have h_upper : (lam (-5, 0) + lam (5, 0)) * eps < lam (3, 4) := by
      have hmul := mul_le_mul_of_nonneg_left heps_le_ratio (add_nonneg hl1 hl2)
      have hstrict : (lam (-5, 0) + lam (5, 0)) *
          (lam (3, 4) / (lam (-5, 0) + lam (5, 0) + 1)) < lam (3, 4) := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    linarith

/-! ### 4. Corollary 1 Non-Sufficiency Without Primal Feasibility (Prop. 1 / Cor. 1) -/

/-- Two-receiver counterexample room `6m × 1m × 2m`. -/
def room2 : CuboidRoom := ⟨6, 1, 2, by norm_num, by norm_num, by norm_num⟩

@[simp] theorem room2_Lx : room2.Lx = 6 := by rw [room2]
@[simp] theorem room2_Ly : room2.Ly = 1 := by rw [room2]
@[simp] theorem room2_Lz : room2.Lz = 2 := by rw [room2]

/-- Central `2m × 2m` ceiling transmit aperture `[-1, 1]²` for `room2`. -/
def tx2 : TransmitRectangle room2 :=
  ⟨2, 2, by norm_num, by rw [room2_Lx]; norm_num, by norm_num, by norm_num [room2_Lz]⟩

@[simp] theorem tx2_Lax : tx2.Lax = 2 := by rw [tx2]
@[simp] theorem tx2_Laz : tx2.Laz = 2 := by rw [tx2]

theorem tx2_mem_carrier (a : ℝ × ℝ) :
    a ∈ tx2.carrier ↔ (-1 ≤ a.1 ∧ a.1 ≤ 1) ∧ (-1 ≤ a.2 ∧ a.2 ≤ 1) := by
  rw [tx2.mem_carrier, tx2_Lax, tx2_Laz]; norm_num

/-- Symmetric two-receiver floor lattice `{(-2, 0), (2, 0)}` inside `room2.floorBox`. -/
noncomputable def rxGrid2 : Finset (ℝ × ℝ) := by classical exact {(-2, 0), (2, 0)}

theorem rxGrid2_def : rxGrid2 = by classical exact {(-2, 0), (2, 0)} := by rw [rxGrid2]

theorem mem_rxGrid2 (r : ℝ × ℝ) : r ∈ rxGrid2 ↔ r = (-2, 0) ∨ r = (2, 0) := by
  classical rw [rxGrid2_def]; simp only [Finset.mem_insert, Finset.mem_singleton]

theorem rxGrid2_subset_floorBox : ∀ r ∈ rxGrid2, r ∈ room2.floorBox := by
  intro r hr; rw [mem_rxGrid2] at hr; rw [room2.mem_floorBox, room2_Lx, room2_Lz]
  rcases hr with rfl | rfl <;> norm_num

/-- Equal KKT multipliers `lam2 _ = 1 / 2` on `rxGrid2`. -/
noncomputable def lam2 : ℝ × ℝ → ℝ := fun _ ↦ (1 : ℝ) / 2

@[simp] theorem lam2_apply (r : ℝ × ℝ) : lam2 r = 1 / 2 := by rw [lam2]

/-- Optimal max-min floor power value `m2 = 3 / 10` on `rxGrid2`. -/
noncomputable def m2 : ℝ := (3 : ℝ) / 10

@[simp] theorem m2_def : m2 = 3 / 10 := by rw [m2]

theorem negOne_mem_tx2 : ((-1, 0) : ℝ × ℝ) ∈ tx2.carrier := by rw [tx2_mem_carrier]; norm_num
theorem one_mem_tx2 : ((1, 0) : ℝ × ℝ) ∈ tx2.carrier := by rw [tx2_mem_carrier]; norm_num

/-- Symmetric two-point optimal distribution `(1/2) δ_{(-1,0)} + (1/2) δ_{(1,0)}`. -/
noncomputable def P_opt : PowerDist tx2.carrier :=
  convexComb (1 / 2) (by norm_num) (by norm_num)
    (diracDist ⟨(-1, 0), negOne_mem_tx2⟩) (diracDist ⟨(1, 0), one_mem_tx2⟩)

theorem P_opt_def :
    P_opt = convexComb (1 / 2) (by norm_num) (by norm_num)
      (diracDist ⟨(-1, 0), negOne_mem_tx2⟩) (diracDist ⟨(1, 0), one_mem_tx2⟩) := by rw [P_opt]

/-- Asymmetric point mass `δ_{(1,0)}` satisfying the support condition on `fBar2` yet failing
primal feasibility at `(-2, 0)`. -/
noncomputable def P_bad : PowerDist tx2.carrier := diracDist ⟨(1, 0), one_mem_tx2⟩

theorem P_bad_def : P_bad = diracDist ⟨(1, 0), one_mem_tx2⟩ := by rw [P_bad]

/-- Weighted average channel kernel `fBar2` on `rxGrid2` with weights `lam2`. -/
noncomputable def fBar2 (a : ℝ × ℝ) : ℝ :=
  (∑ r ∈ rxGrid2, lam2 r * floorKernel room2 r a) / (∑ r ∈ rxGrid2, lam2 r)

theorem fBar2_def (a : ℝ × ℝ) :
    fBar2 a = (∑ r ∈ rxGrid2, lam2 r * floorKernel room2 r a) / (∑ r ∈ rxGrid2, lam2 r) := by
  rw [fBar2]

private theorem rxGrid2_sum (g : ℝ × ℝ → ℝ) :
    ∑ r ∈ rxGrid2, g r = g (-2, 0) + g (2, 0) := by
  classical rw [rxGrid2_def]
  have hne : ((-2, 0) : ℝ × ℝ) ∉ ({(2, 0)} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; norm_num
  rw [Finset.sum_insert hne, Finset.sum_singleton]

private theorem fBar2_eq_avg (a : ℝ × ℝ) :
    fBar2 a =
      (1 / 2 : ℝ) * floorKernel room2 (-2, 0) a + (1 / 2 : ℝ) * floorKernel room2 (2, 0) a := by
  rw [fBar2_def, rxGrid2_sum, rxGrid2_sum, lam2_apply, lam2_apply]; ring

theorem continuous_fBar2 : Continuous fBar2 := by
  have hfn : fBar2 = fun a ↦
      (1 / 2 : ℝ) * floorKernel room2 (-2, 0) a + (1 / 2 : ℝ) * floorKernel room2 (2, 0) a :=
    funext fBar2_eq_avg
  rw [hfn]
  exact (continuous_const.mul (continuous_floorKernel room2 (-2, 0))).add
    (continuous_const.mul (continuous_floorKernel room2 (2, 0)))

/-- Bundled continuous weighted average kernel `fBar2` on `tx2.carrier`. -/
noncomputable def fBar2C : C(tx2.carrier, ℝ) :=
  ⟨fun a ↦ fBar2 a.1, continuous_fBar2.comp continuous_subtype_val⟩

@[simp] theorem fBar2C_apply (a : tx2.carrier) : fBar2C a = fBar2 a.1 := by rw [fBar2C]; rfl

private theorem fBar2_le_three_tenths {a : ℝ × ℝ} (ha : a ∈ tx2.carrier) : fBar2 a ≤ 3 / 10 := by
  rw [tx2_mem_carrier] at ha
  rw [fBar2_eq_avg, floorKernel_def, floorKernel_def, room2_Ly]
  have h1 : ((-2 - a.1) ^ 2 + (1 : ℝ) ^ 2 + (0 - a.2) ^ 2)⁻¹ ≤ ((a.1 + 2) ^ 2 + 1)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg a.2])
  have h2 : ((2 - a.1) ^ 2 + (1 : ℝ) ^ 2 + (0 - a.2) ^ 2)⁻¹ ≤ ((a.1 - 2) ^ 2 + 1)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg a.2])
  have h_alg : (1 / 2 : ℝ) * ((a.1 + 2) ^ 2 + 1)⁻¹ +
      (1 / 2 : ℝ) * ((a.1 - 2) ^ 2 + 1)⁻¹ ≤ 3 / 10 := by
    rw [← sub_nonneg]
    have hdiff : 3 / 10 - ((1 / 2 : ℝ) * ((a.1 + 2) ^ 2 + 1)⁻¹ +
        (1 / 2 : ℝ) * ((a.1 - 2) ^ 2 + 1)⁻¹) = (1 - a.1 ^ 2) * (25 - 3 * a.1 ^ 2) /
          (10 * ((a.1 + 2) ^ 2 + 1) * ((a.1 - 2) ^ 2 + 1)) := by field_simp; ring
    rw [hdiff]
    have hx_sq : a.1 ^ 2 ≤ 1 := by nlinarith [ha.1.1, ha.1.2]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-- On `room2`, `tx2`, `rxGrid2`, `P_bad = δ_{(1,0)}` satisfies all dual support-maximizing
conditions of Proposition 1 and Corollary 1 (`fBar2 ≤ 3/10` everywhere on `tx2.carrier`,
`fBar2 (1, 0) = 3/10`, `∫ fBar2 dP ≤ 3/10 = ∫ fBar2 dP_bad`), yet achieves only `1/10 < 3/10`
at `(-2, 0)`, showing those conditions alone are insufficient without primal feasibility. -/
theorem errata_corollary_insufficient_without_feasibility :
    (∀ r ∈ rxGrid2, rxPower P_opt (floorKernelC tx2 r) = 3 / 10) ∧
    (∀ P : PowerDist tx2.carrier,
      ∃ r ∈ rxGrid2, rxPower P (floorKernelC tx2 r) ≤ 3 / 10) ∧
    (∀ a ∈ tx2.carrier,
      (∑ r ∈ rxGrid2, lam2 r * floorKernel room2 r a) / (∑ r ∈ rxGrid2, lam2 r) ≤ 3 / 10) ∧
    (fBar2 (1, 0) = 3 / 10) ∧
    (∀ P : PowerDist tx2.carrier, rxPower P fBar2C ≤ 3 / 10) ∧
    (rxPower P_bad fBar2C = 3 / 10) ∧
    (rxPower P_bad (floorKernelC tx2 (-2, 0)) = 1 / 10 ∧
      rxPower P_bad (floorKernelC tx2 (-2, 0)) < 3 / 10) := by
  have hfBar_le : ∀ P : PowerDist tx2.carrier, rxPower P fBar2C ≤ 3 / 10 := by
    intro P; rw [rxPower_def]
    have hf_int : Integrable (fun a : tx2.carrier ↦ fBar2C a) (P : Measure tx2.carrier) :=
      fBar2C.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc : ∫ _ : tx2.carrier, (3 / 10 : ℝ) ∂(P : Measure tx2.carrier) = 3 / 10 := by simp
    rw [← hc]
    refine integral_mono hf_int (integrable_const _) fun a ↦ ?_
    rw [fBar2C_apply]; exact fBar2_le_three_tenths a.2
  refine ⟨?_, ?_, ?_, ?_, hfBar_le, ?_, ?_⟩
  · intro r hr; rw [mem_rxGrid2] at hr
    rw [P_opt_def, rxPower_convexComb, rxPower_diracDist, rxPower_diracDist,
      floorKernelC_apply, floorKernelC_apply, floorKernel_def, floorKernel_def, room2_Ly]
    rcases hr with rfl | rfl <;> norm_num
  · intro P; by_contra! hgt
    have h1 := hgt (-2, 0) ((mem_rxGrid2 _).mpr (Or.inl rfl))
    have h2 := hgt (2, 0) ((mem_rxGrid2 _).mpr (Or.inr rfl))
    have hf1 := integrable_floorKernelC tx2 (-2, 0) P
    have hf2 := integrable_floorKernelC tx2 (2, 0) P
    have hsum : (1 / 2 : ℝ) * rxPower P (floorKernelC tx2 (-2, 0)) +
        (1 / 2 : ℝ) * rxPower P (floorKernelC tx2 (2, 0)) = rxPower P fBar2C := by
      rw [rxPower_def, rxPower_def, rxPower_def, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hf1.const_mul _) (hf2.const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      simp only [floorKernelC_apply, fBar2C_apply, fBar2_eq_avg]
    have := hfBar_le P; linarith
  · intro a ha; rw [← fBar2_def]; exact fBar2_le_three_tenths ha
  · rw [fBar2_eq_avg, floorKernel_def, floorKernel_def, room2_Ly]; norm_num
  · rw [P_bad_def, rxPower_diracDist, fBar2C_apply, fBar2_eq_avg, floorKernel_def,
      floorKernel_def, room2_Ly]; norm_num
  · rw [P_bad_def, rxPower_diracDist, floorKernelC_apply, floorKernel_def, room2_Ly]; norm_num

/-! ### 5. Partial Derivative Vanishing Away from Receivers (Appendix E) -/

/-- On `room2` and `rxGrid2 = {(-2, 0), (2, 0)}` with equal multipliers `lam2 = 1/2`, the
`a_x`-partial derivative of `fBar2` vanishes at `(0, 0) ∈ tx2.carrier` even though every critical
receiver satisfies `r.1 ≠ 0` (refuting Appendix E's claim that `∂\bar{f}/∂a_x = 0` forces
`x = a_x`). -/
theorem errata_fBar2_deriv_zero_away_from_rx :
    ((0, 0) ∈ tx2.carrier) ∧
    (∀ r ∈ rxGrid2, r.1 ≠ 0) ∧
    HasDerivAt (fun x : ℝ ↦ fBar2 (x, 0)) 0 0 := by
  refine ⟨tx2.zero_mem_carrier, fun r hr ↦ ?_, ?_⟩
  · rw [mem_rxGrid2] at hr
    rcases hr with rfl | rfl <;> norm_num
  · have hfn : (fun x : ℝ ↦ fBar2 (x, 0)) = fun x : ℝ ↦
        (1 / 2 : ℝ) * ((-2 - x) ^ 2 + (1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2)⁻¹ +
        (1 / 2 : ℝ) * ((2 - x) ^ 2 + (1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2)⁻¹ := by
      ext x
      rw [fBar2_eq_avg, floorKernel_def, floorKernel_def, room2_Ly]
    rw [hfn]
    have hl1 : HasDerivAt (fun x : ℝ ↦ (-2 - x) ^ 2 + (1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) 4 0 := by
      have hsub : HasDerivAt (fun x : ℝ ↦ (-2 : ℝ) - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (-2 : ℝ)
      have hpow := hsub.pow 2
      have hc : HasDerivAt (fun x : ℝ ↦ (-2 - x) ^ 2 + ((1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2))
          (↑2 * (-2 - 0) ^ (2 - 1) * -1) 0 :=
        hpow.add_const ((1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2)
      convert hc using 1 <;> [ext x; norm_num]
      ring
    have hl2 : HasDerivAt (fun x : ℝ ↦ (2 - x) ^ 2 + (1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) (-4) 0 := by
      have hsub : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (2 : ℝ)
      have hpow := hsub.pow 2
      have hc : HasDerivAt (fun x : ℝ ↦ (2 - x) ^ 2 + ((1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2))
          (↑2 * (2 - 0) ^ (2 - 1) * -1) 0 :=
        hpow.add_const ((1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2)
      convert hc using 1 <;> [ext x; norm_num]
      ring
    have hi1 := hl1.inv (by norm_num)
    have hi2 := hl2.inv (by norm_num)
    have hcomb := (hi1.const_mul (1 / 2 : ℝ)).add (hi2.const_mul (1 / 2 : ℝ))
    convert hcomb using 1
    norm_num

/-! ### 6. Positive Lebesgue Measure with Empty Interior (Appendix F) -/

private noncomputable def ratEnum : ℕ → ℚ := (exists_surjective_nat ℚ).choose

private lemma ratEnum_surjective : Function.Surjective ratEnum :=
  (exists_surjective_nat ℚ).choose_spec

private noncomputable def errataDenseOpen : Set ℝ :=
  ⋃ n : ℕ, Ioo ((ratEnum n : ℝ) - (1 / 2 : ℝ) ^ (n + 3))
    ((ratEnum n : ℝ) + (1 / 2 : ℝ) ^ (n + 3))

private lemma isOpen_errataDenseOpen : IsOpen errataDenseOpen :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo

private lemma dense_errataDenseOpen : Dense errataDenseOpen := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x < x + ε)
  obtain ⟨n, rfl⟩ := ratEnum_surjective q
  refine ⟨(ratEnum n : ℝ), hball ?_, mem_iUnion.mpr ⟨n, mem_Ioo.mpr ⟨?_, ?_⟩⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) := by positivity
    linarith
  · have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) := by positivity
    linarith

private lemma volume_errataDenseOpen_le :
    (volume : Measure ℝ) errataDenseOpen ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  have hle : (volume : Measure ℝ) errataDenseOpen ≤ ∑' n : ℕ, (volume : Measure ℝ)
      (Ioo ((ratEnum n : ℝ) - (1 / 2 : ℝ) ^ (n + 3))
        ((ratEnum n : ℝ) + (1 / 2 : ℝ) ^ (n + 3))) :=
    measure_iUnion_le _
  have hterm : ∀ n : ℕ, (volume : Measure ℝ)
      (Ioo ((ratEnum n : ℝ) - (1 / 2 : ℝ) ^ (n + 3))
        ((ratEnum n : ℝ) + (1 / 2 : ℝ) ^ (n + 3))) =
      ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := fun n ↦ by
    rw [Real.volume_Ioo]
    congr 1
    ring
  simp_rw [hterm] at hle
  have hsum : ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
    have h_geom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_two).mul_left (1 / 4 : ℝ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) h_geom, tsum_mul_left,
      tsum_geometric_two]
    norm_num
  exact hle.trans_eq hsum

/-- Compact nowhere-dense fat Cantor-type subset of `[0, 1]² ⊆ tx2.carrier` with positive 2D
Lebesgue measure `≥ 1 / 2`. -/
noncomputable def errataFatSet : Set (ℝ × ℝ) :=
  (Icc (0 : ℝ) 1 \ errataDenseOpen) ×ˢ Icc (0 : ℝ) 1

private lemma errataFatSet_def :
    errataFatSet = (Icc (0 : ℝ) 1 \ errataDenseOpen) ×ˢ Icc (0 : ℝ) 1 := by
  rw [errataFatSet]

/-- Refutes Appendix F's assumption that every positive-measure subset contains a non-empty open
set: `errataFatSet ⊆ tx2.carrier` is compact, closed, nowhere dense (hence has empty interior and
contains no non-empty open subset), yet has 2D Lebesgue measure at least `1 / 2`. -/
theorem errata_positive_measure_nowhere_dense :
    errataFatSet ⊆ tx2.carrier ∧
    IsCompact errataFatSet ∧
    IsClosed errataFatSet ∧
    IsNowhereDense errataFatSet ∧
    interior errataFatSet = ∅ ∧
    (∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ errataFatSet → V = ∅) ∧
    ENNReal.ofReal (1 / 2 : ℝ) ≤ (volume : Measure (ℝ × ℝ)) errataFatSet ∧
    0 < (volume : Measure (ℝ × ℝ)) errataFatSet := by
  have hline_comp : IsCompact (Icc (0 : ℝ) 1 \ errataDenseOpen) :=
    isCompact_Icc.diff isOpen_errataDenseOpen
  have hline_closed : IsClosed (Icc (0 : ℝ) 1 \ errataDenseOpen) := hline_comp.isClosed
  have hfat_comp : IsCompact errataFatSet := by
    rw [errataFatSet_def]
    exact hline_comp.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  have hfat_closed : IsClosed errataFatSet := hfat_comp.isClosed
  have hint_line : interior (Icc (0 : ℝ) 1 \ errataDenseOpen) = ∅ := by
    refine eq_empty_of_subset_empty ?_
    calc
      interior (Icc (0 : ℝ) 1 \ errataDenseOpen)
          ⊆ interior (errataDenseOpenᶜ) := interior_mono fun _ hx ↦ hx.2
      _ = (closure errataDenseOpen)ᶜ := interior_compl
      _ = (univ : Set ℝ)ᶜ := by rw [dense_errataDenseOpen.closure_eq]
      _ = ∅ := compl_univ
  have hint_fat : interior errataFatSet = ∅ := by
    rw [errataFatSet_def, interior_prod_eq, hint_line, empty_prod]
  have hnd_fat : IsNowhereDense errataFatSet :=
    hfat_closed.isNowhereDense_iff.mpr hint_fat
  have hno_open : ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ errataFatSet → V = ∅ := fun V hV hsub ↦ by
    have hsub_int := interior_maximal hsub hV
    rw [hint_fat] at hsub_int
    exact subset_empty_iff.mp hsub_int
  have hvol_line : ENNReal.ofReal (1 / 2 : ℝ) ≤
      (volume : Measure ℝ) (Icc (0 : ℝ) 1 \ errataDenseOpen) := by
    have hcov : Icc (0 : ℝ) 1 ⊆ (Icc (0 : ℝ) 1 \ errataDenseOpen) ∪ errataDenseOpen := fun x hx ↦ by
      by_cases h : x ∈ errataDenseOpen
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have h1 : (1 : ℝ≥0∞) ≤ (volume : Measure ℝ) (Icc (0 : ℝ) 1 \ errataDenseOpen) +
        (volume : Measure ℝ) errataDenseOpen := by
      calc
        (1 : ℝ≥0∞) = (volume : Measure ℝ) (Icc (0 : ℝ) 1) := by
          rw [Real.volume_Icc]; simp
        _ ≤ (volume : Measure ℝ) ((Icc (0 : ℝ) 1 \ errataDenseOpen) ∪ errataDenseOpen) :=
          measure_mono hcov
        _ ≤ (volume : Measure ℝ) (Icc (0 : ℝ) 1 \ errataDenseOpen) +
            (volume : Measure ℝ) errataDenseOpen :=
          measure_union_le _ _
    have h2 : (1 : ℝ≥0∞) ≤ (volume : Measure ℝ) (Icc (0 : ℝ) 1 \ errataDenseOpen) +
        ENNReal.ofReal (1 / 2 : ℝ) :=
      h1.trans (add_le_add le_rfl volume_errataDenseOpen_le)
    have hsplit : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hsplit] at h2
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h2
  have hvol_fat : ENNReal.ofReal (1 / 2 : ℝ) ≤ (volume : Measure (ℝ × ℝ)) errataFatSet := by
    rw [errataFatSet_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simpa using hvol_line
  refine ⟨?_, hfat_comp, hfat_closed, hnd_fat, hint_fat, hno_open, hvol_fat, ?_⟩
  · intro a ha
    rw [errataFatSet_def, mem_prod, Set.mem_sdiff, mem_Icc, mem_Icc] at ha
    rw [tx2_mem_carrier]
    exact ⟨⟨by linarith [ha.1.1.1], ha.1.1.2⟩, ⟨by linarith [ha.2.1], ha.2.2⟩⟩
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hvol_fat

/-! ### 7. Asymmetric Optimal Distribution on Symmetric Geometry (`Text/Methods.tex:167`) -/

/-- Reflection-symmetric `6m × 1m × 6m` counterexample room (`L_x = L_z = 6`, `L_y = 1`). -/
def crossRoom : CuboidRoom := ⟨6, 1, 6, by norm_num, by norm_num, by norm_num⟩

@[simp] theorem crossRoom_Lx : crossRoom.Lx = 6 := by rw [crossRoom]
@[simp] theorem crossRoom_Ly : crossRoom.Ly = 1 := by rw [crossRoom]
@[simp] theorem crossRoom_Lz : crossRoom.Lz = 6 := by rw [crossRoom]

/-- Central `2m × 2m` ceiling transmit aperture `[-1, 1]²` for `crossRoom`. -/
def crossTx : TransmitRectangle crossRoom :=
  ⟨2, 2, by norm_num, by rw [crossRoom_Lx]; norm_num, by norm_num, by rw [crossRoom_Lz]; norm_num⟩

@[simp] theorem crossTx_Lax : crossTx.Lax = 2 := by rw [crossTx]
@[simp] theorem crossTx_Laz : crossTx.Laz = 2 := by rw [crossTx]

theorem crossTx_mem_carrier (a : ℝ × ℝ) :
    a ∈ crossTx.carrier ↔ (-1 ≤ a.1 ∧ a.1 ≤ 1) ∧ (-1 ≤ a.2 ∧ a.2 ≤ 1) := by
  rw [crossTx.mem_carrier, crossTx_Lax, crossTx_Laz]; norm_num

/-- Four-point cross receiver lattice `{(-3, 0), (3, 0), (0, -3), (0, 3)}` invariant under both
`x`- and `z`-axis reflections. -/
noncomputable def crossRxGrid : Finset (ℝ × ℝ) := by
  classical exact {(-3, 0), (3, 0), (0, -3), (0, 3)}

theorem crossRxGrid_def :
    crossRxGrid = by classical exact {(-3, 0), (3, 0), (0, -3), (0, 3)} := by
  rw [crossRxGrid]

theorem mem_crossRxGrid (r : ℝ × ℝ) :
    r ∈ crossRxGrid ↔ r = (-3, 0) ∨ r = (3, 0) ∨ r = (0, -3) ∨ r = (0, 3) := by
  classical rw [crossRxGrid_def]; simp only [Finset.mem_insert, Finset.mem_singleton]

theorem crossRxGrid_nonempty : crossRxGrid.Nonempty :=
  ⟨(-3, 0), (mem_crossRxGrid _).mpr (Or.inl rfl)⟩

theorem crossRxGrid_subset_floorBox : ∀ r ∈ crossRxGrid, r ∈ crossRoom.floorBox := by
  intro r hr; rw [mem_crossRxGrid] at hr; rw [crossRoom.mem_floorBox, crossRoom_Lx, crossRoom_Lz]
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

theorem one_one_mem_crossTx : ((1, 1) : ℝ × ℝ) ∈ crossTx.carrier := by
  rw [crossTx_mem_carrier]; norm_num

theorem negOne_negOne_mem_crossTx : ((-1, -1) : ℝ × ℝ) ∈ crossTx.carrier := by
  rw [crossTx_mem_carrier]; norm_num

/-- Asymmetric two-point optimal distribution `½ δ_{(1,1)} + ½ δ_{(-1,-1)}` on `crossTx.carrier`. -/
noncomputable def crossAsymDist : PowerDist crossTx.carrier :=
  convexComb (1 / 2) (by norm_num) (by norm_num)
    (diracDist ⟨(1, 1), one_one_mem_crossTx⟩)
    (diracDist ⟨(-1, -1), negOne_negOne_mem_crossTx⟩)

theorem crossAsymDist_def :
    crossAsymDist = convexComb (1 / 2) (by norm_num) (by norm_num)
      (diracDist ⟨(1, 1), one_one_mem_crossTx⟩)
      (diracDist ⟨(-1, -1), negOne_negOne_mem_crossTx⟩) := by
  rw [crossAsymDist]

private theorem crossRxGrid_sum (g : ℝ × ℝ → ℝ) :
    ∑ r ∈ crossRxGrid, g r = g (-3, 0) + g (3, 0) + g (0, -3) + g (0, 3) := by
  classical rw [crossRxGrid_def]
  have h1 : ((-3, 0) : ℝ × ℝ) ∉ ({(3, 0), (0, -3), (0, 3)} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; norm_num
  have h2 : ((3, 0) : ℝ × ℝ) ∉ ({(0, -3), (0, 3)} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; norm_num
  have h3 : ((0, -3) : ℝ × ℝ) ∉ ({(0, 3)} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; norm_num
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ring

private lemma crossFloorKernel_sum_le {a : ℝ × ℝ} (ha : a ∈ crossTx.carrier) :
    floorKernel crossRoom (-3, 0) a + floorKernel crossRoom (3, 0) a +
        floorKernel crossRoom (0, -3) a + floorKernel crossRoom (0, 3) a ≤
      4 / 9 := by
  rw [crossTx_mem_carrier] at ha
  set d1 : ℝ := (-3 - a.1) ^ 2 + (1 : ℝ) ^ 2 + (0 - a.2) ^ 2
  set d2 : ℝ := (3 - a.1) ^ 2 + (1 : ℝ) ^ 2 + (0 - a.2) ^ 2
  set d3 : ℝ := (0 - a.1) ^ 2 + (1 : ℝ) ^ 2 + (-3 - a.2) ^ 2
  set d4 : ℝ := (0 - a.1) ^ 2 + (1 : ℝ) ^ 2 + (3 - a.2) ^ 2
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hd3 : 0 < d3 := by positivity
  have hd4 : 0 < d4 := by positivity
  rw [floorKernel_def, floorKernel_def, floorKernel_def, floorKernel_def, crossRoom_Ly]
  change d1⁻¹ + d2⁻¹ + d3⁻¹ + d4⁻¹ ≤ 4 / 9
  set u : ℝ := 1 - a.1 ^ 2
  set v : ℝ := 1 - a.2 ^ 2
  have hu0 : 0 ≤ u := by nlinarith [ha.1.1, ha.1.2]
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith [sq_nonneg a.1]
  have hv0 : 0 ≤ v := by nlinarith [ha.2.1, ha.2.2]
  have hv1 : v ≤ 1 := by dsimp only [v]; linarith [sq_nonneg a.2]
  have hid : 4 / 9 - (d1⁻¹ + d2⁻¹ + d3⁻¹ + d4⁻¹) =
      (4 * (u + v) ^ 4 + u * (1296 - 936 * u - 12 * u ^ 2) +
          v * (1296 - 936 * v - 12 * v ^ 2) + u * v * (3312 - 36 * u - 36 * v)) /
        (9 * d1 * d2 * d3 * d4) := by
    field_simp
    dsimp only [d1, d2, d3, d4, u, v]
    ring
  have h1 : 0 ≤ 1296 - 936 * u - 12 * u ^ 2 := by nlinarith
  have h2 : 0 ≤ 1296 - 936 * v - 12 * v ^ 2 := by nlinarith
  have h3 : 0 ≤ 3312 - 36 * u - 36 * v := by linarith
  have hnum : 0 ≤ 4 * (u + v) ^ 4 + u * (1296 - 936 * u - 12 * u ^ 2) +
      v * (1296 - 936 * v - 12 * v ^ 2) + u * v * (3312 - 36 * u - 36 * v) := by
    positivity
  have hdiff : 0 ≤ 4 / 9 - (d1⁻¹ + d2⁻¹ + d3⁻¹ + d4⁻¹) := by
    rw [hid]; exact div_nonneg hnum (by positivity)
  linarith

/-- Even on the `x`- and `z`-symmetric room `crossRoom`, transmit aperture `crossTx`, and floor
receiver lattice `crossRxGrid ⊆ crossRoom.floorBox`, the asymmetric two-point distribution
`crossAsymDist = ½ δ_{(1,1)} + ½ δ_{(-1,-1)}` achieves the exact global max-min optimum `1 / 9`
while violating both `reflectX` and `reflectZ` symmetry (`Text/Methods.tex:167`). -/
theorem errata_asymmetric_optimal_dist :
    (∀ r ∈ crossRxGrid, r ∈ crossRoom.floorBox) ∧
    (∀ r ∈ crossRxGrid, (-r.1, r.2) ∈ crossRxGrid) ∧
    (∀ r ∈ crossRxGrid, (r.1, -r.2) ∈ crossRxGrid) ∧
    (optimalPowerValue crossTx crossRxGrid crossRxGrid_nonempty = 1 / 9) ∧
    (worstFloorPower crossTx crossRxGrid crossRxGrid_nonempty crossAsymDist = 1 / 9) ∧
    (IsMaxOn (worstFloorPower crossTx crossRxGrid crossRxGrid_nonempty) Set.univ crossAsymDist) ∧
    (crossAsymDist.map (reflectX crossTx) ≠ crossAsymDist) ∧
    (crossAsymDist.map (reflectZ crossTx) ≠ crossAsymDist) := by
  have hrx_x : ∀ r ∈ crossRxGrid, (-r.1, r.2) ∈ crossRxGrid := by
    intro r hr; rw [mem_crossRxGrid] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inr (Or.inl (by norm_num)))
    · exact Or.inr (Or.inr (Or.inr (by norm_num)))
  have hrx_z : ∀ r ∈ crossRxGrid, (r.1, -r.2) ∈ crossRxGrid := by
    intro r hr; rw [mem_crossRxGrid] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (Or.inr (by norm_num)))
    · exact Or.inr (Or.inr (Or.inl (by norm_num)))
  have hfeas : IsEpigraphFeasible crossTx crossRxGrid (1 / 9) crossAsymDist := by
    rw [isEpigraphFeasible_iff]
    intro r hr
    rw [mem_crossRxGrid] at hr
    rw [crossAsymDist_def, rxPower_convexComb, rxPower_diracDist, rxPower_diracDist,
      floorKernelC_apply, floorKernelC_apply, floorKernel_def, floorKernel_def, crossRoom_Ly]
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  let lam : ℝ × ℝ → ℝ := fun _ ↦ 1 / 4
  have hsum_lam : ∑ r ∈ crossRxGrid, lam r = 1 := by
    rw [crossRxGrid_sum]; norm_num [lam]
  have hle : ∀ a ∈ crossTx.carrier, fBar crossRoom crossRxGrid lam a ≤ 1 / 9 := by
    intro a ha
    rw [fBar_def, hsum_lam, div_one]
    have hmul : ∑ r ∈ crossRxGrid, lam r * floorKernel crossRoom r a =
        (1 / 4) * ∑ r ∈ crossRxGrid, floorKernel crossRoom r a := by
      rw [Finset.mul_sum]
    rw [hmul, crossRxGrid_sum]
    have hsum_le := crossFloorKernel_sum_le ha
    linarith
  obtain ⟨hmax, hworst, hopt, -⟩ :=
    cor1_sufficiency_of_feasible crossTx crossRxGrid crossRxGrid_nonempty crossRxGrid Subset.rfl
      lam (fun _ _ ↦ by norm_num [lam]) (by rw [hsum_lam]; norm_num) (1 / 9) crossAsymDist
      hfeas hle
  have hcont_rx : Continuous (reflectX crossTx) := by
    have h1 : Continuous (fun a : crossTx.carrier ↦ (reflectX crossTx a).1) := by
      rw [show (fun a : crossTx.carrier ↦ (reflectX crossTx a).1) = fun a ↦ (-a.1.1, a.1.2) from
        funext (reflectX_apply crossTx)]
      exact (continuous_fst.comp continuous_subtype_val).neg.prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact Continuous.subtype_mk h1 (fun a ↦ (reflectX crossTx a).2)
  have hcont_rz : Continuous (reflectZ crossTx) := by
    have h1 : Continuous (fun a : crossTx.carrier ↦ (reflectZ crossTx a).1) := by
      rw [show (fun a : crossTx.carrier ↦ (reflectZ crossTx a).1) = fun a ↦ (a.1.1, -a.1.2) from
        funext (reflectZ_apply crossTx)]
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp continuous_subtype_val).neg
    exact Continuous.subtype_mk h1 (fun a ↦ (reflectZ crossTx a).2)
  let k : C(crossTx.carrier, ℝ) := floorKernelC crossTx (1, 1)
  have hk_asym : rxPower crossAsymDist k = 5 / 9 := by
    rw [crossAsymDist_def, rxPower_convexComb, rxPower_diracDist, rxPower_diracDist]
    dsimp only [k]
    rw [floorKernelC_apply, floorKernelC_apply, floorKernel_def, floorKernel_def, crossRoom_Ly]
    norm_num
  have hk_rx : rxPower (crossAsymDist.map (reflectX crossTx)) k = 1 / 5 := by
    let gx : C(crossTx.carrier, ℝ) := ⟨fun a ↦ k (reflectX crossTx a), k.continuous.comp hcont_rx⟩
    have hmap : rxPower (crossAsymDist.map (reflectX crossTx)) k = rxPower crossAsymDist gx := by
      rw [rxPower_def, ProbabilityMeasure.toMeasure_map,
        integral_map hcont_rx.measurable.aemeasurable k.continuous.aestronglyMeasurable,
        rxPower_def]
      rfl
    rw [hmap, crossAsymDist_def, rxPower_convexComb, rxPower_diracDist, rxPower_diracDist]
    simp only [gx, ContinuousMap.coe_mk, k, floorKernelC_apply, reflectX_apply, floorKernel_def,
      crossRoom_Ly]
    norm_num
  have hk_rz : rxPower (crossAsymDist.map (reflectZ crossTx)) k = 1 / 5 := by
    let gz : C(crossTx.carrier, ℝ) := ⟨fun a ↦ k (reflectZ crossTx a), k.continuous.comp hcont_rz⟩
    have hmap : rxPower (crossAsymDist.map (reflectZ crossTx)) k = rxPower crossAsymDist gz := by
      rw [rxPower_def, ProbabilityMeasure.toMeasure_map,
        integral_map hcont_rz.measurable.aemeasurable k.continuous.aestronglyMeasurable,
        rxPower_def]
      rfl
    rw [hmap, crossAsymDist_def, rxPower_convexComb, rxPower_diracDist, rxPower_diracDist]
    simp only [gz, ContinuousMap.coe_mk, k, floorKernelC_apply, reflectZ_apply, floorKernel_def,
      crossRoom_Ly]
    norm_num
  refine ⟨crossRxGrid_subset_floorBox, hrx_x, hrx_z, hopt.symm, hworst, hmax, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun P ↦ rxPower P k) heq
    rw [hk_rx, hk_asym] at h
    norm_num at h
  · intro heq
    have h := congrArg (fun P ↦ rxPower P k) heq
    rw [hk_rz, hk_asym] at h
    norm_num at h

end Papers.arxiv_2307_02076
