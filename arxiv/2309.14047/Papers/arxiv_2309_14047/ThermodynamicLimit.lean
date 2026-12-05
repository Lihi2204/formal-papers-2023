module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vudtiwat Ngampruetikorn, David J. Schwab,
   "Random-Energy Secret Sharing via Extreme Synergy", arXiv:2309.14047 (v1),
   https://arxiv.org/abs/2309.14047v1, DOI: https://doi.org/10.1103/PhysRevLett.133.257401.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.GibbsBoltzmann
public import PaperLib.Probability.ExtremeValue.RandomEnergyLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Thermodynamic Limit of the Random-Energy Model and Subsystem Entropies

Thermodynamic-limit free-energy density, full-system bit-entropy density, rescaled conditional
Random-Energy Model (REM) parameters, conditional bit-entropy, and extensive subsystem marginal
bit-entropy for the Random-Energy Model of $N$ Ising spins with i.i.d. Gaussian energies
$E_\sigma \sim \mathcal{N}(0, N J^2 / 2)$ as a function of reduced temperature $t = \beta_c / \beta$
with critical inverse temperature $\beta_c = 2\sqrt{\ln 2}/J$.

## Main declarations

* `Papers.arxiv_2309_14047.remFreeEnergyDensity`,
  `Papers.arxiv_2309_14047.remFreeEnergyDensity_def`,
  `Papers.arxiv_2309_14047.remFreeEnergyDensity_of_ge_one`,
  `Papers.arxiv_2309_14047.remFreeEnergyDensity_of_lt_one`,
  `Papers.arxiv_2309_14047.remFreeEnergyDensity_one`: limiting free-energy density
  $\lim_{N \to \infty} \mathbb{E}[\ln Z(\beta)] / (N \ln 2)$ as a function of reduced temperature
  $t = \beta_c / \beta$.
* `Papers.arxiv_2309_14047.remFreeEnergyDensity_eq_remFreeEnergyLimit`: equivalence between
  `remFreeEnergyDensity t` and `ProbabilityTheory.remFreeEnergyLimit (√(2 ln 2) / t)` for `0 < t`.
* `Papers.arxiv_2309_14047.tendsto_remExpectedLogPartition_div`: convergence of the expected
  normalized log-partition function $\mathbb{E}[\ln Z(\beta)] / (N \ln 2)$ to
  `remFreeEnergyDensity t` as $N \to \infty$.
* `Papers.arxiv_2309_14047.remEntropyDensity`, `Papers.arxiv_2309_14047.remThermoEntropy`,
  `Papers.arxiv_2309_14047.remEntropyDensity_of_ge_one`,
  `Papers.arxiv_2309_14047.remEntropyDensity_of_lt_one`,
  `Papers.arxiv_2309_14047.remEntropyDensity_one`,
  `Papers.arxiv_2309_14047.remEntropyDensity_nonneg`,
  `Papers.arxiv_2309_14047.remEntropyDensity_lt_one_bound`,
  `Papers.arxiv_2309_14047.continuousAt_remEntropyDensity_one`,
  `Papers.arxiv_2309_14047.strictMonoOn_remEntropyDensity`,
  `Papers.arxiv_2309_14047.tendsto_remEntropyDensity_atTop`,
  `Papers.arxiv_2309_14047.remEntropyDensity_eq_sub_deriv`: thermodynamic-limit bit-entropy
  density $S(\sigma)/N$, phase-transition properties at $t = 1$, high-temperature limit $1$, and
  Legendre derivative relation $S(\sigma)/N = \phi(\beta) - \beta \partial_\beta \phi(\beta)$.
* `Papers.arxiv_2309_14047.condSystemSize`, `Papers.arxiv_2309_14047.condCoupling`,
  `Papers.arxiv_2309_14047.condCriticalInvTemp`,
  `Papers.arxiv_2309_14047.condSystemSize_mul_condCoupling_sq`,
  `Papers.arxiv_2309_14047.condCriticalInvTemp_eq`,
  `Papers.arxiv_2309_14047.condReducedTemp_eq`,
  `Papers.arxiv_2309_14047.remThermoCondEntropy`,
  `Papers.arxiv_2309_14047.remThermoCondEntropy_eq_rescaled`: rescaled conditional REM size
  $\tilde{N} = N - M$, coupling $\tilde{J} = J / \sqrt{1 - m}$, critical inverse temperature
  $\tilde{\beta}_c = \sqrt{1 - m}\,\beta_c$, and conditional bit-entropy
  $S(\sigma^s \mid \sigma^m)$.
* `Papers.arxiv_2309_14047.remThermoMarginalEntropy`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_eq_sub_cond`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_eq_min`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_of_lt_one`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_eq_full`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_eq_capacity`,
  `Papers.arxiv_2309_14047.remThermoMarginalEntropy_le_capacity`: marginal bit-entropy
  $S(\sigma^m) = \min(S(\sigma), M)$ of an extensive subsystem of fraction $m \in [0, 1)$ across the
  frozen, maximal-correlation, and capacity-plateau regimes.

## Source correspondence

In `main.tex` (`arXiv:2309.14047v1`):
* Equation (2) (lines 87–95): `remFreeEnergyDensity`, `remFreeEnergyDensity_eq_remFreeEnergyLimit`,
  `tendsto_remExpectedLogPartition_div`.
* Equation (3) (`\label{eq:entropy}`, lines 99–110): `remEntropyDensity`, `remThermoEntropy`,
  `remEntropyDensity_of_ge_one`, `remEntropyDensity_of_lt_one`, `remEntropyDensity_one`,
  `remEntropyDensity_nonneg`, `remEntropyDensity_lt_one_bound`,
  `continuousAt_remEntropyDensity_one`, `strictMonoOn_remEntropyDensity`,
  `tendsto_remEntropyDensity_atTop`, `remEntropyDensity_eq_sub_deriv`.
* Conditional REM rescaling & Equation (5) (`\label{eq:cond_entropy}`, lines 134–144):
  `condSystemSize`, `condCoupling`, `condCriticalInvTemp`, `condSystemSize_mul_condCoupling_sq`,
  `condCriticalInvTemp_eq`, `condReducedTemp_eq`, `remThermoCondEntropy`,
  `remThermoCondEntropy_eq_rescaled`.
* Equation (4) (line 131), Equation (6) (`\label{eq:marginal_entropy}`, lines 148–162), and
  Footnote 2 (`\label{ft:marginal_entropy}`, lines 580–583): `remThermoMarginalEntropy`,
  `remThermoMarginalEntropy_eq_sub_cond`, `remThermoMarginalEntropy_eq_min`,
  `remThermoMarginalEntropy_of_lt_one`, `remThermoMarginalEntropy_eq_full`,
  `remThermoMarginalEntropy_eq_capacity`, `remThermoMarginalEntropy_le_capacity`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_14047

/-! ### 1. Thermodynamic-Limit Free Energy of the REM -/

/-- Thermodynamic-limit normalized free-energy density
$\lim_{N \to \infty} \mathbb{E}[\ln Z(\beta)] / (N \ln 2)$ of the Random-Energy Model as a
function of reduced temperature $t = \beta_c / \beta$: $1 + t^{-2}$ in the paramagnetic phase
$t \ge 1$ and $2 t^{-1}$ in the frozen phase $t < 1$. -/
@[expose] noncomputable def remFreeEnergyDensity (t : ℝ) : ℝ :=
  if 1 ≤ t then 1 + t⁻¹ ^ 2 else 2 * t⁻¹

/-- Definitional unfolding of `remFreeEnergyDensity`. -/
theorem remFreeEnergyDensity_def (t : ℝ) :
    remFreeEnergyDensity t = if 1 ≤ t then 1 + t⁻¹ ^ 2 else 2 * t⁻¹ := rfl

/-- In the paramagnetic phase `1 ≤ t`, `remFreeEnergyDensity t = 1 + t⁻¹ ^ 2`. -/
@[grind =]
theorem remFreeEnergyDensity_of_ge_one {t : ℝ} (ht : 1 ≤ t) :
    remFreeEnergyDensity t = 1 + t⁻¹ ^ 2 := by
  rw [remFreeEnergyDensity_def, ite_eq_left_iff]
  intro h
  exact absurd ht h

/-- In the frozen phase `t < 1`, `remFreeEnergyDensity t = 2 * t⁻¹`. -/
@[grind =]
theorem remFreeEnergyDensity_of_lt_one {t : ℝ} (ht : t < 1) :
    remFreeEnergyDensity t = 2 * t⁻¹ := by
  rw [remFreeEnergyDensity_def, ite_eq_right_iff]
  intro h
  exact absurd h (not_le.mpr ht)

/-- At the critical reduced temperature `t = 1`, `remFreeEnergyDensity 1 = 2`. -/
@[simp, grind =]
theorem remFreeEnergyDensity_one : remFreeEnergyDensity 1 = 2 := by
  rw [remFreeEnergyDensity_of_ge_one le_rfl]
  norm_num

/-- For `0 < t`, `remFreeEnergyDensity t` agrees with Derrida's normalized free-energy limit
`ProbabilityTheory.remFreeEnergyLimit (√(2 ln 2) * t⁻¹)`. -/
theorem remFreeEnergyDensity_eq_remFreeEnergyLimit {t : ℝ} (ht : 0 < t) :
    remFreeEnergyDensity t =
      ProbabilityTheory.remFreeEnergyLimit (Real.sqrt (2 * Real.log 2) * t⁻¹) := by
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  have huc_pos : 0 < Real.sqrt (2 * Real.log 2) := Real.sqrt_pos.mpr hlog2
  have huc_sq : (Real.sqrt (2 * Real.log 2)) ^ 2 = 2 * Real.log 2 := Real.sq_sqrt hlog2.le
  by_cases ht1 : 1 ≤ t
  · have hu_le : Real.sqrt (2 * Real.log 2) * t⁻¹ ≤ Real.sqrt (2 * Real.log 2) :=
      mul_le_of_le_one_right huc_pos.le (inv_le_one_of_one_le₀ ht1)
    rw [remFreeEnergyDensity_of_ge_one ht1, remFreeEnergyLimit_of_le hu_le, mul_pow, huc_sq]
    congr 1
    field_simp [hlog2.ne']
  · push Not at ht1
    have hinv_gt : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr ht1
    have hu_gt : Real.sqrt (2 * Real.log 2) < Real.sqrt (2 * Real.log 2) * t⁻¹ :=
      lt_mul_of_one_lt_right huc_pos hinv_gt
    rw [remFreeEnergyDensity_of_lt_one ht1, remFreeEnergyLimit_of_gt hu_gt]
    field_simp [huc_pos.ne']

private lemma hasLaw_stdGaussian_of_remEnergy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : 0 < J)
    (hY : HasLaw Y (gaussianReal 0 ⟨(N : ℝ) * J ^ 2 / 2, by positivity⟩) P) :
    HasLaw (fun ω ↦ -(Y ω) / (Real.sqrt (N : ℝ) * J / Real.sqrt 2)) (gaussianReal 0 1) P := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := Real.sqrt (N : ℝ) * J / Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  have hneg : HasLaw (-Y) (gaussianReal (-0) ⟨(N : ℝ) * J ^ 2 / 2, by positivity⟩) P :=
    ProbabilityTheory.gaussianReal_neg hY
  have hdiv : HasLaw (fun ω ↦ (-Y) ω / c)
      (gaussianReal (-0 / c)
        (⟨(N : ℝ) * J ^ 2 / 2, by positivity⟩ / ⟨c ^ 2, sq_nonneg c⟩)) P :=
    ProbabilityTheory.gaussianReal_div_const hneg c
  have hlaw_eq : gaussianReal (-0 / c)
      (⟨(N : ℝ) * J ^ 2 / 2, by positivity⟩ / ⟨c ^ 2, sq_nonneg c⟩) = gaussianReal 0 1 := by
    rw [gaussianReal_ext_iff]
    refine ⟨by simp, ?_⟩
    ext
    change ((N : ℝ) * J ^ 2 / 2) / c ^ 2 = (1 : ℝ)
    simp only [c]
    rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt zero_le_two]
    field_simp [hN_pos.ne', hJ.ne']
  rw [hlaw_eq] at hdiv
  simpa [Pi.neg_apply] using hdiv

section AuxSeq

universe u

private def remSpaceAux (Ω : ℕ → Type u) : ℕ → Type u
  | 0 => ULift.{u} ℝ
  | n + 1 => Ω (n + 1)

private instance instMeasRemSpaceAux {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)] (N : ℕ) :
    MeasurableSpace (remSpaceAux Ω N) :=
  match N with
  | 0 => inferInstanceAs (MeasurableSpace (ULift.{u} ℝ))
  | n + 1 => ‹∀ N, MeasurableSpace (Ω N)› (n + 1)

private noncomputable def remMeasureAux {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) : ∀ N, Measure (remSpaceAux Ω N)
  | 0 => Measure.map ULift.up (gaussianReal 0 1)
  | n + 1 => P (n + 1)

private instance instProbRemMeasureAux {Ω : ℕ → Type u}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (N : ℕ) :
    IsProbabilityMeasure (remMeasureAux P N) :=
  match N with
  | 0 =>
    { measure_univ :=
        (Measure.map_apply
          (measurable_up : Measurable (ULift.up : ℝ → remSpaceAux Ω 0))
          MeasurableSet.univ).trans (by rw [Set.preimage_univ, measure_univ]) }
  | n + 1 => ‹∀ N, IsProbabilityMeasure (P N)› (n + 1)

private noncomputable def remVarAux {Ω : ℕ → Type u}
    (E : ∀ N, Fin (2 ^ N) → Ω N → ℝ) (J : ℝ) :
    ∀ N, Fin (2 ^ N) → remSpaceAux Ω N → ℝ
  | 0 => fun _ ω ↦ ULift.down ω
  | n + 1 => fun i ω ↦ -(E (n + 1) i ω) / (Real.sqrt ((n + 1 : ℕ) : ℝ) * J / Real.sqrt 2)

private lemma iIndepFun_remVarAux {Ω : ℕ → Type u}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {E : ∀ N, Fin (2 ^ N) → Ω N → ℝ} (h_indep : ∀ N, iIndepFun (E N) (P N)) (J : ℝ) :
    ∀ N, iIndepFun (remVarAux E J N) (remMeasureAux P N)
  | 0 => by
    rw [iIndepFun_iff]
    intro s f' _
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, measure_univ,
        Finset.prod_empty]
    · have hs_eq : s = {i₀} := by
        ext i
        simp only [Finset.mem_singleton]
        refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ hi₀⟩
        ext
        have hi : i.1 < 2 ^ 0 := i.2
        have hi₀' : i₀.1 < 2 ^ 0 := i₀.2
        simp only [pow_zero] at hi hi₀'
        omega
      subst hs_eq
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton]
  | n + 1 =>
    (h_indep (n + 1)).comp
      (fun _ x ↦ -x / (Real.sqrt ((n + 1 : ℕ) : ℝ) * J / Real.sqrt 2))
      (fun _ ↦ by fun_prop)

private lemma hasLaw_remVarAux {Ω : ℕ → Type u}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {E : ∀ N, Fin (2 ^ N) → Ω N → ℝ} {J : ℝ} (hJ : 0 < J)
    (hE : ∀ N i, HasLaw (E N i) (gaussianReal 0 ⟨(N : ℝ) * J ^ 2 / 2, by positivity⟩) (P N)) :
    ∀ N i, HasLaw (remVarAux E J N i) (gaussianReal 0 1) (remMeasureAux P N)
  | 0, _ =>
    ⟨(measurable_down : Measurable (ULift.down : remSpaceAux Ω 0 → ℝ)).aemeasurable,
      (Measure.map_map
        (measurable_down : Measurable (ULift.down : remSpaceAux Ω 0 → ℝ))
        (measurable_up : Measurable (ULift.up : ℝ → remSpaceAux Ω 0))).trans
        (by
          simp only [Function.comp_def]
          exact Measure.map_id)⟩
  | n + 1, i =>
    hasLaw_stdGaussian_of_remEnergy (by omega) hJ (hE (n + 1) i)

end AuxSeq

/-- **Thermodynamic limit of the expected REM log-partition function**: for coupling $J > 0$,
inverse temperature $\beta > 0$, reduced temperature $t = (2\sqrt{\ln 2}/J)/\beta$, and i.i.d.
centered Gaussian energy levels $E_\sigma \sim \mathcal{N}(0, N J^2 / 2)$ across
$\sigma \in \{0, \dots, 2^N - 1\}$, the normalized expected log-partition function
$\mathbb{E}[\ln Z(\beta)] / (N \ln 2)$ converges as $N \to \infty$ to `remFreeEnergyDensity t`. -/
theorem tendsto_remExpectedLogPartition_div
    {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {E : ∀ N, Fin (2 ^ N) → Ω N → ℝ}
    (h_indep : ∀ N, iIndepFun (E N) (P N))
    (hE : ∀ N i, HasLaw (E N i) (gaussianReal 0 ⟨(N : ℝ) * J ^ 2 / 2, by positivity⟩) (P N)) :
    Tendsto
      (fun N : ℕ ↦
        (∫ ω, logPartitionFn (E N · ω) β ∂P N) / ((N : ℝ) * Real.log 2))
      atTop (𝓝 (remFreeEnergyDensity ((2 * Real.sqrt (Real.log 2) / J) / β))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t : ℝ := (2 * Real.sqrt (Real.log 2) / J) / β
  have ht_pos : 0 < t := by positivity
  set u : ℝ := Real.sqrt (2 * Real.log 2) * t⁻¹
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_eq : u = β * J / Real.sqrt 2 := by
    have hsqrt2 : Real.sqrt (2 * Real.log 2) = Real.sqrt 2 * Real.sqrt (Real.log 2) :=
      Real.sqrt_mul zero_le_two (Real.log 2)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hsqrtLog_ne : Real.sqrt (Real.log 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hlog2_pos
    simp only [u, t, hsqrt2]
    field_simp [hJ.ne', hβ.ne', hsqrt2_ne, hsqrtLog_ne]
    rw [hsq2]
  have hlim := tendsto_remFreeEnergyDensity (iIndepFun_remVarAux h_indep J)
    (hasLaw_remVarAux hJ hE) hu_nonneg
  rw [remFreeEnergyDensity_eq_remFreeEnergyLimit ht_pos]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨n, rfl⟩
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set scale : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ) * J / Real.sqrt 2
  have hscale_ne : scale ≠ 0 := by positivity
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hterm : ∀ (i : Fin (2 ^ (n + 1))) (ω : Ω (n + 1)),
      Real.sqrt ((n + 1 : ℕ) : ℝ) * u * (-(E (n + 1) i ω) / scale) = -β * E (n + 1) i ω := by
    intro i ω
    rw [hu_eq]
    simp only [scale]
    field_simp [hscale_ne, hsqrt2_ne]
  simp only [remSpaceAux, remMeasureAux, remVarAux, logPartitionFn_def, partitionFn_def,
    Nat.succ_eq_add_one, scale, hterm]

/-! ### 2. Thermodynamic-Limit Entropy of the Full REM -/

/-- Thermodynamic-limit bit-entropy per spin $S(\sigma) / N$ of the Random-Energy Model as a
function of reduced temperature $t = \beta_c / \beta$: $1 - t^{-2}$ in the paramagnetic phase
$t \ge 1$ and $0$ in the frozen phase $t < 1$. -/
@[expose] noncomputable def remEntropyDensity (t : ℝ) : ℝ :=
  if 1 ≤ t then 1 - t⁻¹ ^ 2 else 0

/-- Definitional unfolding of `remEntropyDensity`. -/
theorem remEntropyDensity_def (t : ℝ) :
    remEntropyDensity t = if 1 ≤ t then 1 - t⁻¹ ^ 2 else 0 := rfl

/-- Total thermodynamic-limit bit-entropy $S(\sigma) = N \cdot \mathrm{remEntropyDensity}(t)$ of an
$N$-spin Random-Energy Model at reduced temperature $t$. -/
@[expose] noncomputable def remThermoEntropy (N t : ℝ) : ℝ :=
  N * remEntropyDensity t

/-- Definitional unfolding of `remThermoEntropy`. -/
theorem remThermoEntropy_def (N t : ℝ) :
    remThermoEntropy N t = N * remEntropyDensity t := rfl

/-- In the paramagnetic phase `1 ≤ t`, `remEntropyDensity t = 1 - t⁻¹ ^ 2`. -/
@[grind =]
theorem remEntropyDensity_of_ge_one {t : ℝ} (ht : 1 ≤ t) :
    remEntropyDensity t = 1 - t⁻¹ ^ 2 := by
  rw [remEntropyDensity_def, ite_eq_left_iff]
  intro h
  exact absurd ht h

/-- In the frozen phase `t < 1`, `remEntropyDensity t = 0`. -/
@[grind =]
theorem remEntropyDensity_of_lt_one {t : ℝ} (ht : t < 1) :
    remEntropyDensity t = 0 := by
  rw [remEntropyDensity_def, ite_eq_right_iff]
  intro h
  exact absurd h (not_le.mpr ht)

/-- At the critical reduced temperature `t = 1`, `remEntropyDensity 1 = 0`. -/
@[simp, grind =]
theorem remEntropyDensity_one : remEntropyDensity 1 = 0 := by
  rw [remEntropyDensity_of_ge_one le_rfl]
  norm_num

/-- The thermodynamic-limit bit-entropy density is nonnegative for every `t : ℝ`. -/
theorem remEntropyDensity_nonneg (t : ℝ) : 0 ≤ remEntropyDensity t := by
  by_cases ht : 1 ≤ t
  · rw [remEntropyDensity_of_ge_one ht]
    have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    nlinarith [inv_nonneg.mpr (zero_le_one.trans ht)]
  · push Not at ht
    rw [remEntropyDensity_of_lt_one ht]

/-- The thermodynamic-limit bit-entropy density is strictly less than `1` bit per spin for
every `t : ℝ`. -/
theorem remEntropyDensity_lt_one_bound (t : ℝ) : remEntropyDensity t < 1 := by
  by_cases ht : 1 ≤ t
  · rw [remEntropyDensity_of_ge_one ht]
    have hpos : 0 < t⁻¹ := inv_pos.mpr (zero_lt_one.trans_le ht)
    nlinarith [sq_pos_of_pos hpos]
  · push Not at ht
    rw [remEntropyDensity_of_lt_one ht]
    exact zero_lt_one

/-- `remEntropyDensity` is continuous at the critical point `t = 1`. -/
theorem continuousAt_remEntropyDensity_one : ContinuousAt remEntropyDensity 1 := by
  have hcont_hi : ContinuousAt (fun t : ℝ ↦ 1 - t⁻¹ ^ 2) 1 :=
    continuousAt_const.sub ((continuousAt_inv₀ one_ne_zero).pow 2)
  rw [Metric.continuousAt_iff] at hcont_hi ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_hi ε hε
  refine ⟨δ, hδ_pos, fun {t} ht ↦ ?_⟩
  rw [remEntropyDensity_one]
  by_cases ht1 : 1 ≤ t
  · rw [remEntropyDensity_of_ge_one ht1]
    have hval : (1 : ℝ) - (1 : ℝ)⁻¹ ^ 2 = 0 := by norm_num
    simpa [hval] using hδ ht
  · push Not at ht1
    rw [remEntropyDensity_of_lt_one ht1, dist_self]
    exact hε

/-- `remEntropyDensity` is strictly increasing on the paramagnetic phase `Set.Ici 1`. -/
theorem strictMonoOn_remEntropyDensity : StrictMonoOn remEntropyDensity (Set.Ici 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [remEntropyDensity_of_ge_one ht₁, remEntropyDensity_of_ge_one ht₂]
  have ht₁_pos : 0 < t₁ := zero_lt_one.trans_le ht₁
  have ht₂_pos : 0 < t₂ := zero_lt_one.trans_le ht₂
  have hinv_lt : t₂⁻¹ < t₁⁻¹ := inv_strictAnti₀ ht₁_pos hlt
  have hsq_lt : t₂⁻¹ ^ 2 < t₁⁻¹ ^ 2 := by
    nlinarith [inv_nonneg.mpr ht₁_pos.le, inv_nonneg.mpr ht₂_pos.le]
  linarith

/-- In the high-temperature limit `t → +∞`, `remEntropyDensity t` converges to `1` bit per spin. -/
theorem tendsto_remEntropyDensity_atTop :
    Tendsto remEntropyDensity atTop (𝓝 1) := by
  have hlim : Tendsto (fun t : ℝ ↦ 1 - t⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (remEntropyDensity_of_ge_one ht).symm

/-- **Thermodynamic Legendre relation for REM bit-entropy**: away from the phase transition
(`0 < t` and `t ≠ 1`), the bit-entropy density equals
$\phi(\beta) - \beta \frac{\partial \phi(\beta)}{\partial \beta}$ expressed in terms of
reduced temperature $t = \beta_c / \beta$ (i.e. with $\beta / \beta_c = t^{-1}$). -/
theorem remEntropyDensity_eq_sub_deriv {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1) :
    remEntropyDensity t =
      remFreeEnergyDensity t - t⁻¹ * deriv (fun s : ℝ ↦ remFreeEnergyDensity s⁻¹) t⁻¹ := by
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · have hinv_gt : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr hlt
    have hev : (fun s : ℝ ↦ remFreeEnergyDensity s⁻¹) =ᶠ[𝓝 t⁻¹] fun s : ℝ ↦ 2 * s := by
      filter_upwards [eventually_gt_nhds hinv_gt] with s hs
      have hsinv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
      rw [remFreeEnergyDensity_of_lt_one hsinv_lt, inv_inv]
    have hd : HasDerivAt (fun s : ℝ ↦ remFreeEnergyDensity s⁻¹) 2 t⁻¹ := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      simpa using (hasDerivAt_id t⁻¹).const_mul 2
    rw [remEntropyDensity_of_lt_one hlt, remFreeEnergyDensity_of_lt_one hlt, hd.deriv]
    ring
  · have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hev : (fun s : ℝ ↦ remFreeEnergyDensity s⁻¹) =ᶠ[𝓝 t⁻¹] fun s : ℝ ↦ 1 + s ^ 2 := by
      filter_upwards [eventually_lt_nhds hinv_lt, eventually_gt_nhds (inv_pos.mpr ht0)] with
        s hs1 hs0
      have hsinv_gt : 1 < s⁻¹ := (one_lt_inv₀ hs0).mpr hs1
      rw [remFreeEnergyDensity_of_ge_one hsinv_gt.le, inv_inv]
    have hd : HasDerivAt (fun s : ℝ ↦ remFreeEnergyDensity s⁻¹) (2 * t⁻¹) t⁻¹ := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      simpa using (hasDerivAt_pow 2 t⁻¹).const_add 1
    rw [remEntropyDensity_of_ge_one hgt.le, remFreeEnergyDensity_of_ge_one hgt.le, hd.deriv]
    ring

/-! ### 3. Conditional REM Rescaling and Conditional Entropy -/

/-- Effective spin count $\tilde{N} = N - M$ of the conditional Random-Energy Model obtained by
fixing a secret subsystem of $M$ spins out of $N$. -/
@[expose] def condSystemSize (N M : ℝ) : ℝ :=
  N - M

/-- Definitional unfolding of `condSystemSize`. -/
theorem condSystemSize_def (N M : ℝ) :
    condSystemSize N M = N - M := rfl

/-- Rescaled energy coupling $\tilde{J} = J / \sqrt{1 - m}$ of the conditional Random-Energy Model
when conditioning on an extensive secret fraction $m = M / N < 1$. -/
@[expose] noncomputable def condCoupling (J m : ℝ) : ℝ :=
  J / Real.sqrt (1 - m)

/-- Definitional unfolding of `condCoupling`. -/
theorem condCoupling_def (J m : ℝ) :
    condCoupling J m = J / Real.sqrt (1 - m) := rfl

/-- Critical inverse temperature $\tilde{\beta}_c = \sqrt{1 - m}\,\beta_c$ of the conditional
Random-Energy Model for secret fraction $m < 1$ and coupling $J$. -/
@[expose] noncomputable def condCriticalInvTemp (J m : ℝ) : ℝ :=
  Real.sqrt (1 - m) * (2 * Real.sqrt (Real.log 2) / J)

/-- Definitional unfolding of `condCriticalInvTemp`. -/
theorem condCriticalInvTemp_def (J m : ℝ) :
    condCriticalInvTemp J m = Real.sqrt (1 - m) * (2 * Real.sqrt (Real.log 2) / J) := rfl

/-- Invariance of the energy-level variance scale $\tilde{N} \tilde{J}^2 = N J^2$ when $m < 1$
and $M = m N$. -/
theorem condSystemSize_mul_condCoupling_sq {N M J m : ℝ} (hm : m < 1) (hM : M = m * N) :
    condSystemSize N M * (condCoupling J m) ^ 2 = N * J ^ 2 := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hsq : (Real.sqrt (1 - m)) ^ 2 = 1 - m := Real.sq_sqrt h1m.le
  rw [condSystemSize_def, condCoupling_def, hM, div_pow, hsq]
  field_simp [h1m.ne']

/-- Consistency of the conditional critical inverse temperature with the rescaled coupling:
$\tilde{\beta}_c = 2\sqrt{\ln 2} / \tilde{J}$ for $m < 1$. -/
theorem condCriticalInvTemp_eq {J m : ℝ} (hm : m < 1) :
    condCriticalInvTemp J m = 2 * Real.sqrt (Real.log 2) / condCoupling J m := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hsqrt_ne : Real.sqrt (1 - m) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
  rw [condCriticalInvTemp_def, condCoupling_def]
  field_simp [hsqrt_ne]

/-- The reduced temperature of the conditional REM equals $\tilde{t} = \sqrt{1 - m}\,t$. -/
theorem condReducedTemp_eq (J β m : ℝ) :
    condCriticalInvTemp J m / β = Real.sqrt (1 - m) * ((2 * Real.sqrt (Real.log 2) / J) / β) := by
  rw [condCriticalInvTemp_def]
  ring

/-- Thermodynamic-limit conditional bit-entropy $S(\sigma^s \mid \sigma^m)$ of the shares given a
secret of fraction $m \in [0, 1)$ at reduced temperature $t$: $N (1 - m - t^{-2})$ for
$t \ge 1 / \sqrt{1 - m}$ and $0$ otherwise. -/
@[expose] noncomputable def remThermoCondEntropy (N m t : ℝ) : ℝ :=
  if 1 / Real.sqrt (1 - m) ≤ t then N * (1 - m - t⁻¹ ^ 2) else 0

/-- Definitional unfolding of `remThermoCondEntropy`. -/
theorem remThermoCondEntropy_def (N m t : ℝ) :
    remThermoCondEntropy N m t =
      if 1 / Real.sqrt (1 - m) ≤ t then N * (1 - m - t⁻¹ ^ 2) else 0 := rfl

/-- The conditional bit-entropy $S(\sigma^s \mid \sigma^m)$ equals the thermodynamic-limit entropy
`remThermoEntropy (N * (1 - m)) (√(1 - m) * t)` of the rescaled REM of size $N(1 - m)$ at
reduced temperature $\tilde{t} = \sqrt{1 - m}\,t$. -/
theorem remThermoCondEntropy_eq_rescaled {N m t : ℝ} (hm : m < 1) :
    remThermoCondEntropy N m t =
      remThermoEntropy (N * (1 - m)) (Real.sqrt (1 - m) * t) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr h1m
  have hsq : (Real.sqrt (1 - m)) ^ 2 = 1 - m := Real.sq_sqrt h1m.le
  have hthresh : 1 / Real.sqrt (1 - m) ≤ t ↔ 1 ≤ Real.sqrt (1 - m) * t := by
    rw [div_le_iff₀ hsqrt_pos, mul_comm]
  rw [remThermoCondEntropy_def, remThermoEntropy_def, remEntropyDensity_def]
  by_cases ht : 1 / Real.sqrt (1 - m) ≤ t
  · have ht' : 1 ≤ Real.sqrt (1 - m) * t := hthresh.mp ht
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht' h), mul_inv, mul_pow,
      inv_pow (Real.sqrt (1 - m)) 2, hsq]
    field_simp [h1m.ne']
  · have ht' : ¬ 1 ≤ Real.sqrt (1 - m) * t := fun h ↦ ht (hthresh.mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ht'), mul_zero]

/-! ### 4. Marginal Entropy of an Extensive Subsystem -/

/-- Thermodynamic-limit marginal bit-entropy $S(\sigma^m)$ of an extensive subsystem of fraction
$m$ of the Random-Energy Model at reduced temperature $t$: $N \min(m, 1 - t^{-2})$ for $t \ge 1$
and $0$ for $t < 1$. -/
@[expose] noncomputable def remThermoMarginalEntropy (N m t : ℝ) : ℝ :=
  if 1 ≤ t then N * min m (1 - t⁻¹ ^ 2) else 0

/-- Definitional unfolding of `remThermoMarginalEntropy`. -/
theorem remThermoMarginalEntropy_def (N m t : ℝ) :
    remThermoMarginalEntropy N m t = if 1 ≤ t then N * min m (1 - t⁻¹ ^ 2) else 0 := rfl

/-- **Chain-rule derivation of subsystem marginal entropy**: for $0 \le m < 1$ and $0 < t$,
$S(\sigma^m) = S(\sigma) - S(\sigma^s \mid \sigma^m)$. -/
theorem remThermoMarginalEntropy_eq_sub_cond {N m t : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (ht : 0 < t) :
    remThermoMarginalEntropy N m t = remThermoEntropy N t - remThermoCondEntropy N m t := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hsqrt_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr h1m
  have hsq : (Real.sqrt (1 - m)) ^ 2 = 1 - m := Real.sq_sqrt h1m.le
  have h_one_le_thresh : 1 ≤ 1 / Real.sqrt (1 - m) := by
    rw [le_div_iff₀ hsqrt_pos, one_mul]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hthresh_iff : 1 / Real.sqrt (1 - m) ≤ t ↔ m ≤ 1 - t⁻¹ ^ 2 := by
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
    constructor
    · intro h
      rw [div_le_iff₀ hsqrt_pos] at h
      have h1 : t⁻¹ ≤ Real.sqrt (1 - m) := by
        have hmul : t⁻¹ * 1 ≤ t⁻¹ * (t * Real.sqrt (1 - m)) :=
          mul_le_mul_of_nonneg_left h hinv_pos.le
        rw [mul_one, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
        exact hmul
      have h2 : t⁻¹ ^ 2 ≤ 1 - m := by
        calc
          t⁻¹ ^ 2 ≤ (Real.sqrt (1 - m)) ^ 2 := by nlinarith
          _ = 1 - m := hsq
      linarith
    · intro h
      have h2 : t⁻¹ ^ 2 ≤ (Real.sqrt (1 - m)) ^ 2 := by linarith
      have h1 : t⁻¹ ≤ Real.sqrt (1 - m) := by nlinarith
      rw [div_le_iff₀ hsqrt_pos]
      have hmul : 1 ≤ t * Real.sqrt (1 - m) := by
        have := mul_le_mul_of_nonneg_left h1 ht.le
        rwa [mul_inv_cancel₀ ht.ne'] at this
      linarith
  by_cases ht1 : 1 ≤ t
  · rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h),
      remThermoEntropy_def, remEntropyDensity_of_ge_one ht1, remThermoCondEntropy_def]
    by_cases hth : 1 / Real.sqrt (1 - m) ≤ t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hth h), min_eq_left (hthresh_iff.mp hth)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hth),
        min_eq_right (le_of_not_ge fun h ↦ hth (hthresh_iff.mpr h)), sub_zero]
  · push Not at ht1
    have hnot_th : ¬ 1 / Real.sqrt (1 - m) ≤ t := not_le.mpr (ht1.trans_le h_one_le_thresh)
    rw [remThermoMarginalEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht1)),
      remThermoEntropy_def, remEntropyDensity_of_lt_one ht1,
      remThermoCondEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_th)]
    ring

/-- **Minimum formula for subsystem marginal entropy**: for $N \ge 0$ and $m \ge 0$,
$S(\sigma^m) = \min(S(\sigma), m N)$. -/
theorem remThermoMarginalEntropy_eq_min {N m t : ℝ} (hN : 0 ≤ N) (hm : 0 ≤ m) :
    remThermoMarginalEntropy N m t = min (remThermoEntropy N t) (m * N) := by
  by_cases ht1 : 1 ≤ t
  · rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h),
      remThermoEntropy_def, remEntropyDensity_of_ge_one ht1, mul_comm m N,
      ← mul_min_of_nonneg _ _ hN, min_comm]
  · push Not at ht1
    rw [remThermoMarginalEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht1)),
      remThermoEntropy_def, remEntropyDensity_of_lt_one ht1, mul_zero,
      min_eq_left (mul_nonneg hm hN)]

/-- **Frozen regime (`t < 1`)**: the subsystem marginal bit-entropy vanishes identically. -/
@[grind =]
theorem remThermoMarginalEntropy_of_lt_one {N m t : ℝ} (ht : t < 1) :
    remThermoMarginalEntropy N m t = 0 := by
  rw [remThermoMarginalEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]

/-- **Maximal-correlation regime (`1 ≤ t ≤ 1 / √(1 - m)`)**: the subsystem carries the full
entropy of the entire system, $S(\sigma^m) = S(\sigma)$. -/
theorem remThermoMarginalEntropy_eq_full {N m t : ℝ}
    (hm1 : m < 1) (ht1 : 1 ≤ t) (ht2 : t ≤ 1 / Real.sqrt (1 - m)) :
    remThermoMarginalEntropy N m t = remThermoEntropy N t := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hsqrt_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr h1m
  have hsq : (Real.sqrt (1 - m)) ^ 2 = 1 - m := Real.sq_sqrt h1m.le
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hle : 1 - t⁻¹ ^ 2 ≤ m := by
    rw [le_div_iff₀ hsqrt_pos] at ht2
    have hinv : Real.sqrt (1 - m) ≤ t⁻¹ := by
      have hmul : (t * Real.sqrt (1 - m)) * t⁻¹ ≤ 1 * t⁻¹ :=
        mul_le_mul_of_nonneg_right ht2 hinv_pos.le
      rw [mul_comm t _, mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one, one_mul] at hmul
      exact hmul
    have hsq_le : 1 - m ≤ t⁻¹ ^ 2 := by
      calc
        1 - m = (Real.sqrt (1 - m)) ^ 2 := hsq.symm
        _ ≤ t⁻¹ ^ 2 := by nlinarith [hsqrt_pos.le, hinv_pos.le]
    linarith
  rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h),
    remThermoEntropy_def, remEntropyDensity_of_ge_one ht1, min_eq_right hle]

/-- **Capacity-plateau regime (`1 / √(1 - m) ≤ t`)**: for $0 \le m < 1$, the subsystem
bit-entropy saturates at its maximum capacity $M = m N$. -/
theorem remThermoMarginalEntropy_eq_capacity {N m t : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (ht : 1 / Real.sqrt (1 - m) ≤ t) :
    remThermoMarginalEntropy N m t = m * N := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hsqrt_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr h1m
  have hsq : (Real.sqrt (1 - m)) ^ 2 = 1 - m := Real.sq_sqrt h1m.le
  have h_one_le_thresh : 1 ≤ 1 / Real.sqrt (1 - m) := by
    rw [le_div_iff₀ hsqrt_pos, one_mul]
    exact Real.sqrt_le_one.mpr (by linarith)
  have ht1 : 1 ≤ t := h_one_le_thresh.trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hm_le : m ≤ 1 - t⁻¹ ^ 2 := by
    rw [div_le_iff₀ hsqrt_pos] at ht
    have hinv : t⁻¹ ≤ Real.sqrt (1 - m) := by
      have hmul : t⁻¹ * 1 ≤ t⁻¹ * (t * Real.sqrt (1 - m)) :=
        mul_le_mul_of_nonneg_left ht hinv_pos.le
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul
      exact hmul
    have hsq_le : t⁻¹ ^ 2 ≤ 1 - m := by
      calc
        t⁻¹ ^ 2 ≤ (Real.sqrt (1 - m)) ^ 2 := by nlinarith [hsqrt_pos.le, hinv_pos.le]
        _ = 1 - m := hsq
    linarith
  rw [remThermoMarginalEntropy_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h), min_eq_left hm_le,
    mul_comm]

/-- **Subsystem capacity bound**: for $N \ge 0$ and $m \ge 0$, the subsystem marginal bit-entropy
never exceeds $M = m N$. -/
theorem remThermoMarginalEntropy_le_capacity {N m t : ℝ} (hN : 0 ≤ N) (hm : 0 ≤ m) :
    remThermoMarginalEntropy N m t ≤ m * N := by
  rw [remThermoMarginalEntropy_eq_min hN hm]
  exact min_le_right _ _

end Papers.arxiv_2309_14047

end
