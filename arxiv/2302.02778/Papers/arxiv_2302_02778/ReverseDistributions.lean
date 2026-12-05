module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Løvbak, Frédéric Blondeel, Adam Lee,
   Lander Vanroye, Andreas Van Barel, Giovanni Samaey, "Reversible random number generation for
   adjoint Monte Carlo simulation of the heat equation", arXiv:2302.02778,
   https://arxiv.org/abs/2302.02778, DOI: https://doi.org/10.1007/978-3-031-59762-6_22. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.LinearCongruential
public import PaperLib.Probability.MonteCarlo.MarsagliaTail
public import PaperLib.Probability.MonteCarlo.ZigguratPartition
public import PaperLib.Probability.MonteCarlo.ZigguratSampler
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Reverse Sampling of Exponential and Ziggurat Normal Distributions

This module formalizes Section 3.3.1 and Section 3.3.2 of Emil Løvbak, Frédéric Blondeel,
Adam Lee, Lander Vanroye, Andreas Van Barel, and Giovanni Samaey, *Reversible random number
generation for adjoint Monte Carlo simulation of the heat equation* (`arXiv:2302.02778`):

- Exponential inverse CDF transformation $\phi = 1 - e^{-R\eta}$,
  $\eta = -\ln(1 - \phi) / R$, exact equivalence with `MeasureTheory.Measure.quantile` on
  `(0, 1)`, pushforward of `TauCeti.Probability.uniformMeasure 0 1` to
  `ProbabilityTheory.expMeasure R`, and order-independent LCG reversal.
- Ziggurat normal accept-reject sampling (`ProbabilityTheory.ZigguratPartition 8` for Figure 1a,
  exact Figure 1b accept/reject point witnesses, and variable auxiliary RNG draw count
  `0`, `1`, or `1 + 2 * i`).
- Deterministic seeded auxiliary PRNG reversal via `ZMod.lcgPrev` and both reachability-bias
  mechanisms for `64`-bit seeds into `256`-bit auxiliary states.
- Exact two-stream reversibility on bounded fast/wedge Ziggurat trials, single-stream ambiguity
  witnesses, an explicit two-stream Ziggurat+Marsaglia tail-loop collision counterexample, and
  repaired reversible transitions via deterministic tail seeding or loop-count state augmentation.

## Main declarations

- `expInvCDF`, `expInvCDF_eq_quantile`, `expInvCDF_cdf_expMeasure`, `cdf_expMeasure_expInvCDF`,
  `expCdfEquiv`, `map_expInvCDF_uniformMeasure`, `expInvCDF_reversible_sequence`:
  exponential inverse CDF sampling and bidirectional LCG reversal.
- `exists_zigguratPartition_eight`, `ziggurat8_acceptedLaw_eq_gaussianReal`,
  `fig1b_phi1_rejected`, `fig1b_phi2_accepted`, `zigguratAuxDrawsNeeded`:
  8-layer Ziggurat existence, Figure 1b checks, and variable auxiliary draw counts.
- `zigguratSeededTrial`, `zigguratSeededStep`, `zigguratSeededRun_reverse`,
  `seeded_map_bitVec64_to_256_not_surjective`, `ziggurat_fastAcceptProb_pos`:
  seeded fallback reversal and non-surjectivity / fast-path reachability restrictions.
- `twoStreamZigguratEquiv`, `oneStream_ziggurat_not_injective`,
  `twoStream_marsaglia_tail_not_injective`, `twoStreamSeededTailEquiv`,
  `twoStreamCountedStep_injective`:
  positive two-stream reversibility without tail loops, single-stream and two-stream
  unbounded-loop ambiguity counterexamples, and repaired reversible multi-stream formulations.

## Source correspondence

- Exponential CDF and inverse CDF sampling: Section 3.3.1, eqs. (29)--(30)
  (`Loevbak.tex`, lines 332--343).
- Ziggurat accept-reject algorithm, 8-layer partition, and zoomed wedge trial points:
  Section 3.3.2, Figures 1a--1b (`ziggurat.tex`, `zigguratzoom.tex`,
  `Loevbak.tex`, lines 344--364).
- Variable RNG consumption, single-stream ambiguity, seeded auxiliary PRNG reversal, and
  reachability bias: Section 3.3.2 (`Loevbak.tex`, lines 365--370).
- Multi-stream reversible generators and loop-length ambiguity analysis: Section 3.3.2
  (`Loevbak.tex`, line 371).

## Formalization Notes

- Section 3.3.2 (`Loevbak.tex`, line 371) states that two reversible generators suffice for the
  Ziggurat algorithm including Marsaglia's tail method because the secondary access pattern is
  determined by $\zeta_k$ alone. This holds when avoiding Marsaglia's variable-length rejection
  loop (`twoStreamZigguratEquiv`), but fails injectivity on the tail branch because distinct
  stream-2 starting states consuming `1` versus `2` pairs land on the exact same terminal state
  and sample (`twoStream_marsaglia_tail_not_injective`). Reversibility holds either by seeding the
  tail loop deterministically from one secondary draw (`twoStreamSeededTailEquiv`) or by tracking
  the Marsaglia loop iteration count (`twoStreamCountedStep_injective`).
-/

public section

namespace Papers.arxiv_2302_02778

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Section 1: Exponential Inverse CDF Sampling and Reversal -/

/-- Inverse cumulative distribution function $\mathrm{CDF}_{\mathcal{E}(R)}^{-1}(\phi) =
-\ln(1 - \phi) / R$ of the exponential distribution with rate $R$. -/
noncomputable def expInvCDF (R phi : ℝ) : ℝ :=
  -Real.log (1 - phi) / R

/-- Definitional unfolding of `expInvCDF`. -/
theorem expInvCDF_def (R phi : ℝ) :
    expInvCDF R phi = -Real.log (1 - phi) / R := by rfl

/-- Pointwise evaluation of `expInvCDF`. -/
@[simp, grind =]
theorem expInvCDF_apply (R phi : ℝ) :
    expInvCDF R phi = -Real.log (1 - phi) / R := by rfl

/-- Zero evaluation of `expInvCDF`. -/
theorem expInvCDF_zero (R : ℝ) : expInvCDF R 0 = 0 := by
  simp [expInvCDF_apply]

/-- Nonnegativity of `expInvCDF R phi` for $0 < R$ and $\phi \in [0, 1)$. -/
theorem expInvCDF_nonneg {R phi : ℝ} (hR : 0 < R) (hphi : phi ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ expInvCDF R phi := by
  rw [expInvCDF_apply]
  have h1_pos : 0 < 1 - phi := sub_pos.mpr hphi.2
  have h1_le : 1 - phi ≤ 1 := sub_le_self 1 hphi.1
  have hlog : Real.log (1 - phi) ≤ 0 := Real.log_nonpos h1_pos.le h1_le
  exact div_nonneg (neg_nonneg.mpr hlog) hR.le

/-- Strict positivity of `expInvCDF R phi` for $0 < R$ and $\phi \in (0, 1)$. -/
theorem expInvCDF_pos {R phi : ℝ} (hR : 0 < R) (hphi : phi ∈ Set.Ioo (0 : ℝ) 1) :
    0 < expInvCDF R phi := by
  rw [expInvCDF_apply]
  have hlog : Real.log (1 - phi) < 0 :=
    Real.log_neg (sub_pos.mpr hphi.2) (sub_lt_self 1 hphi.1)
  exact div_pos (neg_pos.mpr hlog) hR

/-- Strict monotonicity of `expInvCDF R` on $(-\infty, 1)$ when $0 < R$. -/
theorem strictMonoOn_expInvCDF {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (expInvCDF R) (Set.Iio (1 : ℝ)) := by
  intro a ha b hb hab
  rw [expInvCDF_apply, expInvCDF_apply]
  have hlt : Real.log (1 - b) < Real.log (1 - a) :=
    Real.log_lt_log (sub_pos.mpr hb) (sub_lt_sub_left hab 1)
  exact div_lt_div_of_pos_right (neg_lt_neg hlt) hR

/-- Measurability of `expInvCDF R`. -/
@[fun_prop]
theorem measurable_expInvCDF (R : ℝ) : Measurable (expInvCDF R) := by
  rw [funext (expInvCDF_apply R)]
  exact ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg).div_const R

/-- Strict monotonicity of `ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R)` on the
preimage of $(0, 1)$ when $0 < R$. -/
theorem strictMonoOn_cdf_expMeasure {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R))
      (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R) ⁻¹' Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [Set.mem_preimage, Set.mem_Ioo] at hx hy
  have hx_nonneg : 0 ≤ x := by
    by_contra hx_neg
    have h0 : ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R) x = 0 := by
      rw [ProbabilityTheory.cdf_expMeasure_eq hR x]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hx_neg
    linarith [hx.1]
  have hy_nonneg : 0 ≤ y := hx_nonneg.trans hxy.le
  rw [ProbabilityTheory.cdf_expMeasure_eq hR x, ProbabilityTheory.cdf_expMeasure_eq hR y,
    ite_eq_left_iff.mpr fun h ↦ absurd hx_nonneg h,
    ite_eq_left_iff.mpr fun h ↦ absurd hy_nonneg h]
  have hexp : Real.exp (-(R * y)) < Real.exp (-(R * x)) := by
    rw [Real.exp_lt_exp]
    nlinarith
  linarith

/-- Forward evaluation of `ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R)` on
`expInvCDF R phi` recovers `phi` for every $\phi \in [0, 1)$ when $0 < R$. -/
theorem cdf_expMeasure_expInvCDF {R phi : ℝ} (hR : 0 < R)
    (hphi : phi ∈ Set.Ico (0 : ℝ) 1) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R) (expInvCDF R phi) = phi := by
  have hx_nonneg : 0 ≤ expInvCDF R phi := expInvCDF_nonneg hR hphi
  rw [ProbabilityTheory.cdf_expMeasure_eq hR,
    ite_eq_left_iff.mpr fun h ↦ absurd hx_nonneg h, expInvCDF_apply]
  have hmul : -(R * (-Real.log (1 - phi) / R)) = Real.log (1 - phi) := by
    field_simp [hR.ne']
  rw [hmul, Real.exp_log (sub_pos.mpr hphi.2)]
  ring

/-- Left-inverse identity `expInvCDF R (cdf (expMeasure R) η) = η` for $\eta \ge 0$ and
$0 < R$. -/
theorem expInvCDF_cdf_expMeasure {R η : ℝ} (hR : 0 < R) (hη : 0 ≤ η) :
    expInvCDF R (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R) η) = η := by
  rw [ProbabilityTheory.cdf_expMeasure_eq hR η,
    ite_eq_left_iff.mpr fun h ↦ absurd hη h, expInvCDF_apply,
    show 1 - (1 - Real.exp (-(R * η))) = Real.exp (-(R * η)) by ring, Real.log_exp]
  field_simp [hR.ne']

/-- Exact agreement between `expInvCDF R` and `MeasureTheory.Measure.quantile` of
`ProbabilityTheory.expMeasure R` on $(0, 1)$ when $0 < R$. -/
theorem expInvCDF_eq_quantile {R phi : ℝ} (hR : 0 < R)
    (hphi : phi ∈ Set.Ioo (0 : ℝ) 1) :
    expInvCDF R phi = (ProbabilityTheory.expMeasure R).quantile phi := by
  have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R) (expInvCDF R phi) = phi :=
    cdf_expMeasure_expInvCDF hR ⟨hphi.1.le, hphi.2⟩
  exact (MeasureTheory.Measure.quantile_eq_of_cdf_eq (ProbabilityTheory.expMeasure R)
    (strictMonoOn_cdf_expMeasure hR) hcdf hphi).symm

/-- Explicit bijection between $[0, 1)$ and $[0, \infty)$ realizing the exponential CDF and
inverse CDF pair for rate $0 < R$. -/
noncomputable def expCdfEquiv (R : ℝ) (hR : 0 < R) : Set.Ico (0 : ℝ) 1 ≃ Set.Ici (0 : ℝ) where
  toFun phi := ⟨expInvCDF R phi.1, expInvCDF_nonneg hR phi.2⟩
  invFun eta :=
    ⟨ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R) eta.1,
      ProbabilityTheory.cdf_nonneg (ProbabilityTheory.expMeasure R) eta.1,
      TauCeti.Probability.cdf_expMeasure_lt_one hR eta.1⟩
  left_inv phi := Subtype.ext (cdf_expMeasure_expInvCDF hR phi.2)
  right_inv eta := Subtype.ext (expInvCDF_cdf_expMeasure hR eta.2)

/-- Forward evaluation of `expCdfEquiv` in $\mathbb{R}$. -/
@[simp, grind =]
theorem expCdfEquiv_apply (R : ℝ) (hR : 0 < R) (phi : Set.Ico (0 : ℝ) 1) :
    ((expCdfEquiv R hR phi : Set.Ici (0 : ℝ)) : ℝ) = -Real.log (1 - phi.1) / R := by rfl

/-- Inverse evaluation of `expCdfEquiv` in $\mathbb{R}$. -/
@[simp, grind =]
theorem expCdfEquiv_symm_apply (R : ℝ) (hR : 0 < R) (eta : Set.Ici (0 : ℝ)) :
    (((expCdfEquiv R hR).symm eta : Set.Ico (0 : ℝ) 1) : ℝ) =
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure R) eta.1 := by rfl

/-- Distributional correctness of inverse CDF sampling: pushing
`TauCeti.Probability.uniformMeasure 0 1` forward along `expInvCDF R` equals
`ProbabilityTheory.expMeasure R` whenever $0 < R$. -/
theorem map_expInvCDF_uniformMeasure {R : ℝ} (hR : 0 < R) :
    (TauCeti.Probability.uniformMeasure 0 1).map (expInvCDF R) =
      ProbabilityTheory.expMeasure R := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure R) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hR
  have hvol_eq : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · exact measure_mono_null (fun x ⟨hx, hnot⟩ ↦ False.elim (hnot ⟨hx.1, hx.2.le⟩))
        measure_empty
    · refine measure_mono_null (t := {(1 : ℝ)}) ?_
        (Real.volume_singleton : volume {(1 : ℝ)} = 0)
      intro x ⟨⟨hx0, hx1⟩, hnot⟩
      exact le_antisymm hx1 (not_lt.mp fun hlt ↦ hnot ⟨hx0, hlt⟩)
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul, Measure.restrict_congr_set hvol_eq]
  have hae : expInvCDF R =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (ProbabilityTheory.expMeasure R).quantile := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with phi hphi
    exact expInvCDF_eq_quantile hR hphi
  rw [hunif, Measure.map_congr hae,
    MeasureTheory.Measure.map_quantile_volume_Ioo (ProbabilityTheory.expMeasure R)]

/-- Bidirectional point-by-point reversal of inverse-CDF exponential samples driven by any
invertible linear congruential generator `(m, a, c)`. -/
theorem expInvCDF_lcgIter_reverse (m a c : ℕ) (ha : Nat.Coprime a m)
    (u : ZMod m → ℝ) (R : ℝ) (s₀ : ZMod m) (n k : ℤ) :
    expInvCDF R (u (ZMod.lcgIter m a c ha (k - n) (ZMod.lcgIter m a c ha n s₀))) =
      expInvCDF R (u (ZMod.lcgIter m a c ha k s₀)) := by
  rw [ZMod.lcgIter_sub_add]

/-- Order-independent forward/backward sequence reversal for inverse-CDF exponential sampling:
stepping backward from the terminal LCG state `sN = ZMod.lcgOrbit m a c s₀ N` reproduces every
element of the forward exponential sample sequence in exact reverse order. -/
theorem expInvCDF_reversible_sequence (m a c : ℕ) (ha : Nat.Coprime a m)
    (u : ZMod m → ℝ) (R : ℝ) (s₀ : ZMod m) (N : ℕ) :
    let sN := ZMod.lcgOrbit m a c s₀ N
    (∀ j : ℕ, j ≤ N →
      expInvCDF R (u ((ZMod.lcgPrev m a c ha)^[N - j] sN)) =
        expInvCDF R (u (ZMod.lcgOrbit m a c s₀ j))) ∧
      (List.ofFn fun j : Fin N ↦ expInvCDF R (u (ZMod.lcgOrbit m a c s₀ j.1))).reverse =
        List.ofFn fun i : Fin N ↦ expInvCDF R (u ((ZMod.lcgPrev m a c ha)^[i.1 + 1] sN)) := by
  intro sN
  have hrev_state : ∀ j : ℕ, j ≤ N →
      (ZMod.lcgPrev m a c ha)^[N - j] sN = ZMod.lcgOrbit m a c s₀ j := by
    intro j hj
    have hcancel : ∀ d x : ZMod m, ∀ k : ℕ,
        (ZMod.lcgPrev m a c ha)^[k] (ZMod.lcgOrbit m a c x k) = x := by
      intro _ x k
      induction k generalizing x with
      | zero => rfl
      | succ k ih =>
        rw [ZMod.lcgOrbit_def, Function.iterate_succ_apply, Function.iterate_succ_apply',
          ← ZMod.lcgOrbit_def, ZMod.lcgPrev_lcgStep]
        exact ih x
    have hsN : sN = ZMod.lcgOrbit m a c (ZMod.lcgOrbit m a c s₀ j) (N - j) := by
      dsimp only [sN]
      rw [← ZMod.lcgOrbit_add, Nat.add_sub_of_le hj]
    rw [hsN]
    exact hcancel s₀ (ZMod.lcgOrbit m a c s₀ j) (N - j)
  refine ⟨fun j hj ↦ by rw [hrev_state j hj], ?_⟩
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < N := by simpa using hi₂
  rw [List.getElem_reverse]
  simp only [List.getElem_ofFn, List.length_ofFn]
  have hsub : N - (N - 1 - i) = i + 1 := by omega
  rw [← hrev_state (N - 1 - i) (by omega), hsub]

/-! ### Section 2: Ziggurat Partition, Figures 1a--1b, and Variable RNG Consumption -/

/-- Existence of the 8-layer Ziggurat partition covering the standard normal density. -/
theorem exists_zigguratPartition_eight :
    Nonempty (ProbabilityTheory.ZigguratPartition 8) :=
  ProbabilityTheory.exists_zigguratPartition (by decide)

/-- Every 8-layer Ziggurat partition recovers `ProbabilityTheory.gaussianReal 0 1` identically
from its single-step conditioned sampler. -/
theorem ziggurat8_acceptedLaw_eq_gaussianReal
    (P : ProbabilityTheory.ZigguratPartition 8) :
    P.acceptedLaw = ProbabilityTheory.gaussianReal 0 1 :=
  P.acceptedLaw_eq_gaussianReal

/-- Zoomed Figure 1b first trial point $(\phi_1, \psi_1) = (1, 0.7)$ lies strictly above the
standard normal envelope $\exp(-\phi_1^2 / 2)$ and is therefore rejected. -/
theorem fig1b_phi1_rejected :
    (0.7 : ℝ) > Real.exp (-(1 : ℝ) ^ 2 / 2) := by
  have h_le : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h_inv : Real.exp (-(1 : ℝ) ^ 2 / 2) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [show -(1 : ℝ) ^ 2 / 2 = -(1 / 2 : ℝ) by norm_num, Real.exp_neg]
  have h_ub : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (2 / 3 : ℝ) := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

/-- Zoomed Figure 1b second trial point $(\phi_2, \psi_2) = (0.88, 0.65)$ lies strictly below the
standard normal envelope $\exp(-\phi_2^2 / 2)$ and is therefore accepted. -/
theorem fig1b_phi2_accepted_lt :
    (0.65 : ℝ) < Real.exp (-(0.88 : ℝ) ^ 2 / 2) := by
  have h_half : (0.8064 : ℝ) ≤ Real.exp (-0.1936 : ℝ) := by
    linarith [Real.add_one_le_exp (-0.1936 : ℝ)]
  have h_sq : (0.8064 : ℝ) ^ 2 ≤ (Real.exp (-0.1936 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h_half 2
  have h_exp : (Real.exp (-0.1936 : ℝ)) ^ 2 = Real.exp (-(0.88 : ℝ) ^ 2 / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h_num : (0.65 : ℝ) < (0.8064 : ℝ) ^ 2 := by norm_num
  linarith

/-- Non-strict Figure 1b acceptance inequality matching
`ProbabilityTheory.ZigguratPartition.acceptEvent`. -/
theorem fig1b_phi2_accepted :
    (0.65 : ℝ) ≤ Real.exp (-(0.88 : ℝ) ^ 2 / 2) :=
  fig1b_phi2_accepted_lt.le

/-- Connection of the zoomed Figure 1b points to `ProbabilityTheory.ZigguratPartition.acceptEvent`
on any upper wedge `z.1 + 1 < Z` with `P.xGrid z.castSucc ≤ |P.proposalX z u₁|`. -/
theorem fig1b_acceptEvent_witness {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    {z : Fin Z} (hz : z.1 + 1 < Z) (τ : ℝ) :
    (∀ u₁ u₂ : ℝ, P.xGrid z.castSucc ≤ |P.proposalX z u₁| →
      P.proposalX z u₁ = 1 → P.proposalY z u₂ = 0.7 →
      (z, u₁, u₂, τ) ∉ P.acceptEvent) ∧
    (∀ u₁ u₂ : ℝ, P.proposalX z u₁ = 0.88 → P.proposalY z u₂ = 0.65 →
      (z, u₁, u₂, τ) ∈ P.acceptEvent) := by
  refine ⟨fun u₁ u₂ hge hx hy hmem ↦ ?_, fun u₁ u₂ hx hy ↦ ?_⟩
  · have hmem' :
        (if z.1 + 1 < Z then
          |P.proposalX z u₁| < P.xGrid z.castSucc ∨
            P.proposalY z u₂ ≤ Real.exp (-(P.proposalX z u₁) ^ 2 / 2)
        else True) := hmem
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h] at hmem'
    rcases hmem' with hfast | hwedge
    · exact hge.not_gt hfast
    · rw [hx, hy] at hwedge
      linarith [fig1b_phi1_rejected]
  · have hgoal :
        (if z.1 + 1 < Z then
          |P.proposalX z u₁| < P.xGrid z.castSucc ∨
            P.proposalY z u₂ ≤ Real.exp (-(P.proposalX z u₁) ^ 2 / 2)
        else True) := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, hx, hy]
      exact Or.inr fig1b_phi2_accepted
    exact hgoal

/-- Exact count of auxiliary uniform random numbers consumed by one Ziggurat trial at layer
`z : Fin Z` and horizontal proposal `u₁ : ℝ`, given `marsagliaTrials : ℕ` rejection pairs when
entering the base-layer tail fallback: `0` on the fast path, `1` on an upper wedge check, and
`1 + 2 * marsagliaTrials` on the Marsaglia tail branch. -/
noncomputable def zigguratAuxDrawsNeeded {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (z : Fin Z) (u₁ : ℝ) (marsagliaTrials : ℕ) : ℕ :=
  if |P.proposalX z u₁| < P.xGrid z.castSucc then 0
  else if z.1 + 1 < Z then 1
  else 1 + 2 * marsagliaTrials

/-- Definitional unfolding of `zigguratAuxDrawsNeeded`. -/
theorem zigguratAuxDrawsNeeded_def {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (z : Fin Z) (u₁ : ℝ) (marsagliaTrials : ℕ) :
    zigguratAuxDrawsNeeded P z u₁ marsagliaTrials =
      if |P.proposalX z u₁| < P.xGrid z.castSucc then 0
      else if z.1 + 1 < Z then 1
      else 1 + 2 * marsagliaTrials := by rfl

/-- Fast-path evaluation of `zigguratAuxDrawsNeeded`. -/
theorem zigguratAuxDrawsNeeded_fast {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    {z : Fin Z} {u₁ : ℝ} (hfast : |P.proposalX z u₁| < P.xGrid z.castSucc)
    (marsagliaTrials : ℕ) :
    zigguratAuxDrawsNeeded P z u₁ marsagliaTrials = 0 := by
  rw [zigguratAuxDrawsNeeded_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hfast h

/-- Upper-wedge evaluation of `zigguratAuxDrawsNeeded`. -/
theorem zigguratAuxDrawsNeeded_wedge {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    {z : Fin Z} {u₁ : ℝ} (hnot : P.xGrid z.castSucc ≤ |P.proposalX z u₁|)
    (hz : z.1 + 1 < Z) (marsagliaTrials : ℕ) :
    zigguratAuxDrawsNeeded P z u₁ marsagliaTrials = 1 := by
  rw [zigguratAuxDrawsNeeded_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot.not_gt,
    ite_eq_left_iff.mpr fun h ↦ absurd hz h]

/-- Base-layer Marsaglia tail evaluation of `zigguratAuxDrawsNeeded`. -/
theorem zigguratAuxDrawsNeeded_tail {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    {z : Fin Z} {u₁ : ℝ} (hnot : P.xGrid z.castSucc ≤ |P.proposalX z u₁|)
    (hz : ¬ z.1 + 1 < Z) (marsagliaTrials : ℕ) :
    zigguratAuxDrawsNeeded P z u₁ marsagliaTrials = 1 + 2 * marsagliaTrials := by
  rw [zigguratAuxDrawsNeeded_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot.not_gt,
    ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Every Ziggurat trial consumes `0`, `1`, or `1 + 2 * marsagliaTrials` auxiliary uniform
values. -/
theorem zigguratAuxDrawsNeeded_cases {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (z : Fin Z) (u₁ : ℝ) (marsagliaTrials : ℕ) :
    zigguratAuxDrawsNeeded P z u₁ marsagliaTrials = 0 ∨
      zigguratAuxDrawsNeeded P z u₁ marsagliaTrials = 1 ∨
      zigguratAuxDrawsNeeded P z u₁ marsagliaTrials = 1 + 2 * marsagliaTrials := by
  by_cases hfast : |P.proposalX z u₁| < P.xGrid z.castSucc
  · exact Or.inl (zigguratAuxDrawsNeeded_fast P hfast marsagliaTrials)
  · by_cases hz : z.1 + 1 < Z
    · exact Or.inr (Or.inl (zigguratAuxDrawsNeeded_wedge P (not_lt.mp hfast) hz marsagliaTrials))
    · exact Or.inr (Or.inr (zigguratAuxDrawsNeeded_tail P (not_lt.mp hfast) hz marsagliaTrials))

/-! ### Section 3: Seeded Auxiliary PRNG Reversal and Reachability Bias -/

/-- Single deterministic Ziggurat trial driven by primary LCG state `s : ZMod m`, falling back
to an auxiliary PRNG seeded deterministically from `seedAux s` on non-fast branches. -/
noncomputable def zigguratSeededTrial {Z m : ℕ} {Aux : Type*}
    (P : ProbabilityTheory.ZigguratPartition Z) (layerOf : ZMod m → Fin Z)
    (u₁ : ZMod m → ℝ) (auxWedge : Aux → ℝ) (auxTail : Aux → ℝ)
    (seedAux : ZMod m → Aux) (s : ZMod m) : Option ℝ :=
  let z := layerOf s
  let φ := P.proposalX z (u₁ s)
  if |φ| < P.xGrid z.castSucc then some φ
  else if z.1 + 1 < Z then
    if P.proposalY z (auxWedge (seedAux s)) ≤ Real.exp (-φ ^ 2 / 2) then some φ else none
  else some (auxTail (seedAux s))

/-- Definitional unfolding of `zigguratSeededTrial`. -/
theorem zigguratSeededTrial_def {Z m : ℕ} {Aux : Type*}
    (P : ProbabilityTheory.ZigguratPartition Z) (layerOf : ZMod m → Fin Z)
    (u₁ : ZMod m → ℝ) (auxWedge : Aux → ℝ) (auxTail : Aux → ℝ)
    (seedAux : ZMod m → Aux) (s : ZMod m) :
    zigguratSeededTrial P layerOf u₁ auxWedge auxTail seedAux s =
      let z := layerOf s
      let φ := P.proposalX z (u₁ s)
      if |φ| < P.xGrid z.castSucc then some φ
      else if z.1 + 1 < Z then
        if P.proposalY z (auxWedge (seedAux s)) ≤ Real.exp (-φ ^ 2 / 2) then some φ else none
      else some (auxTail (seedAux s)) := by rfl

/-- On the fast path, `zigguratSeededTrial` returns `some (P.proposalX (layerOf s) (u₁ s))`
independently of the auxiliary seed and auxiliary RNG functions. -/
theorem zigguratSeededTrial_fast {Z m : ℕ} {Aux : Type*}
    (P : ProbabilityTheory.ZigguratPartition Z) (layerOf : ZMod m → Fin Z)
    (u₁ : ZMod m → ℝ) (auxWedge : Aux → ℝ) (auxTail : Aux → ℝ)
    (seedAux : ZMod m → Aux) {s : ZMod m}
    (hfast : |P.proposalX (layerOf s) (u₁ s)| < P.xGrid (layerOf s).castSucc) :
    zigguratSeededTrial P layerOf u₁ auxWedge auxTail seedAux s =
      some (P.proposalX (layerOf s) (u₁ s)) := by
  rw [zigguratSeededTrial_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hfast h

/-- Single-step primary-state transition `(s', outcome)` for the seeded-auxiliary Ziggurat
sampler: the primary LCG always advances by exactly one step `ZMod.lcgStep m a c s`. -/
noncomputable def zigguratSeededStep {Z m a c : ℕ} {Aux : Type*}
    (P : ProbabilityTheory.ZigguratPartition Z) (layerOf : ZMod m → Fin Z)
    (u₁ : ZMod m → ℝ) (auxWedge : Aux → ℝ) (auxTail : Aux → ℝ)
    (seedAux : ZMod m → Aux) (s : ZMod m) : ZMod m × Option ℝ :=
  (ZMod.lcgStep m a c s, zigguratSeededTrial P layerOf u₁ auxWedge auxTail seedAux s)

/-- Definitional unfolding of `zigguratSeededStep`. -/
theorem zigguratSeededStep_def {Z m a c : ℕ} {Aux : Type*}
    (P : ProbabilityTheory.ZigguratPartition Z) (layerOf : ZMod m → Fin Z)
    (u₁ : ZMod m → ℝ) (auxWedge : Aux → ℝ) (auxTail : Aux → ℝ)
    (seedAux : ZMod m → Aux) (s : ZMod m) :
    zigguratSeededStep (a := a) (c := c) P layerOf u₁ auxWedge auxTail seedAux s =
      (ZMod.lcgStep m a c s, zigguratSeededTrial P layerOf u₁ auxWedge auxTail seedAux s) := by
  rfl

/-- Pointwise evaluation of `zigguratSeededStep`. -/
@[simp, grind =]
theorem zigguratSeededStep_apply {Z m a c : ℕ} {Aux : Type*}
    (P : ProbabilityTheory.ZigguratPartition Z) (layerOf : ZMod m → Fin Z)
    (u₁ : ZMod m → ℝ) (auxWedge : Aux → ℝ) (auxTail : Aux → ℝ)
    (seedAux : ZMod m → Aux) (s : ZMod m) :
    zigguratSeededStep (a := a) (c := c) P layerOf u₁ auxWedge auxTail seedAux s =
      ((a : ZMod m) * s + (c : ZMod m),
        zigguratSeededTrial P layerOf u₁ auxWedge auxTail seedAux s) := by
  rw [zigguratSeededStep_def, ZMod.lcgStep_apply]

/-- Applying `ZMod.lcgPrev` to the post-step primary state of `zigguratSeededStep` recovers the
exact prior primary state `s`, making the step transition injective. -/
theorem zigguratSeededStep_lcgPrev {Z m a c : ℕ} {Aux : Type*} (ha : Nat.Coprime a m)
    (P : ProbabilityTheory.ZigguratPartition Z) (layerOf : ZMod m → Fin Z)
    (u₁ : ZMod m → ℝ) (auxWedge : Aux → ℝ) (auxTail : Aux → ℝ)
    (seedAux : ZMod m → Aux) (s : ZMod m) :
    ZMod.lcgPrev m a c ha
      (zigguratSeededStep (a := a) (c := c) P layerOf u₁ auxWedge auxTail seedAux s).1 = s := by
  rw [zigguratSeededStep_def]
  exact ZMod.lcgPrev_lcgStep m a c ha s

/-- Multi-trial reversal for the seeded Ziggurat sampler: after `k` trials from `s₀` ending at
`s_k = ZMod.lcgOrbit m a c s₀ k`, stepping backward `k` times via `ZMod.lcgPrev` recovers `s₀`,
and backward traversal reproduces the exact trial-by-trial sequence of outcomes (including on an
accepting run of `k + 1` trials). -/
theorem zigguratSeededRun_reverse {Z m a c : ℕ} {Aux : Type*} (ha : Nat.Coprime a m)
    (P : ProbabilityTheory.ZigguratPartition Z) (layerOf : ZMod m → Fin Z)
    (u₁ : ZMod m → ℝ) (auxWedge : Aux → ℝ) (auxTail : Aux → ℝ)
    (seedAux : ZMod m → Aux) (s₀ : ZMod m) (k : ℕ) :
    let s_k := ZMod.lcgOrbit m a c s₀ k
    (ZMod.lcgPrev m a c ha)^[k] s_k = s₀ ∧
      ∀ j : ℕ, j ≤ k →
        zigguratSeededTrial P layerOf u₁ auxWedge auxTail seedAux
            ((ZMod.lcgPrev m a c ha)^[k - j] s_k) =
          zigguratSeededTrial P layerOf u₁ auxWedge auxTail seedAux
            (ZMod.lcgOrbit m a c s₀ j) := by
  intro s_k
  have hrev : ∀ n : ℕ, ∀ x : ZMod m,
      (ZMod.lcgPrev m a c ha)^[n] (ZMod.lcgOrbit m a c x n) = x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [ZMod.lcgOrbit_def, Function.iterate_succ_apply, Function.iterate_succ_apply',
        ← ZMod.lcgOrbit_def, ZMod.lcgPrev_lcgStep]
      exact ih x
  refine ⟨hrev k s₀, fun j hj ↦ ?_⟩
  have hs : (ZMod.lcgPrev m a c ha)^[k - j] s_k = ZMod.lcgOrbit m a c s₀ j := by
    have hsk : s_k = ZMod.lcgOrbit m a c (ZMod.lcgOrbit m a c s₀ j) (k - j) := by
      dsimp only [s_k]
      rw [← ZMod.lcgOrbit_add, Nat.add_sub_of_le hj]
    rw [hsk]
    exact hrev (k - j) (ZMod.lcgOrbit m a c s₀ j)
  rw [hs]

/-- No deterministic `64`-bit-to-`256`-bit seeding function `BitVec 64 → BitVec 256` can surject
onto the `256`-bit state space of `xoshiro256+`; its reachable image has size at most `2^64`
inside a state space of size `2^256`. -/
theorem seeded_map_bitVec64_to_256_not_surjective (f : BitVec 64 → BitVec 256) :
    ¬ Function.Surjective f ∧
      ∃ S : Finset (BitVec 256), (∀ x : BitVec 64, f x ∈ S) ∧
        S.card ≤ 2 ^ 64 ∧ S.card < 2 ^ 256 := by
  have h_not_surj : ¬ Function.Surjective f := by
    intro hf
    let g : Fin (2 ^ 64) → Fin (2 ^ 256) := fun i ↦ (f (BitVec.ofFin i)).toFin
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, hx⟩ := hf (BitVec.ofFin y)
      refine ⟨x.toFin, ?_⟩
      simp [g, hx]
    have hcard := Fintype.card_le_of_surjective g hg
    simp only [Fintype.card_fin] at hcard
    have hlt : 2 ^ 64 < 2 ^ 256 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  refine ⟨h_not_surj, Finset.univ.image (fun i : Fin (2 ^ 64) ↦ f (BitVec.ofFin i)),
    fun x ↦ Finset.mem_image.mpr ⟨x.toFin, Finset.mem_univ _, by simp⟩, ?_, ?_⟩
  · calc (Finset.univ.image (fun i : Fin (2 ^ 64) ↦ f (BitVec.ofFin i))).card
        ≤ (Finset.univ : Finset (Fin (2 ^ 64))).card := Finset.card_image_le
      _ = 2 ^ 64 := Fintype.card_fin (2 ^ 64)
  · have hle : (Finset.univ.image (fun i : Fin (2 ^ 64) ↦ f (BitVec.ofFin i))).card ≤ 2 ^ 64 :=
      (Finset.card_image_le).trans_eq (Fintype.card_fin (2 ^ 64))
    exact hle.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by norm_num))

/-- Strict positivity of the Ziggurat fast-path probability `P.fastAcceptProb` for every
$Z$-layer Ziggurat partition (`2 ≤ Z`), so the fraction `1 - P.fastAcceptProb` of states that
ever invoke the auxiliary generator is strictly less than `1`. -/
theorem ziggurat_fastAcceptProb_pos {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z) :
    0 < P.fastAcceptProb ∧ 1 - P.fastAcceptProb < 1 := by
  have hZ2 : 2 ≤ Z := P.two_le
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (by omega)
  let z₁ : Fin Z := ⟨1, by omega⟩
  have hz₁_pos : (0 : Fin (Z + 1)) < z₁.castSucc := Fin.mk_lt_mk.mpr zero_lt_one
  have hx₁_pos : 0 < P.xGrid z₁.castSucc := P.xGrid_pos_of_pos hz₁_pos
  have hx₂_pos : 0 < P.xGrid z₁.succ := P.xGrid_succ_pos z₁
  have hlayer_pos : 0 < P.layerFastAcceptProb z₁ := by
    rw [ProbabilityTheory.ZigguratPartition.layerFastAcceptProb_apply]
    exact div_pos hx₁_pos hx₂_pos
  have hsum_pos : 0 < ∑ z : Fin Z, P.layerFastAcceptProb z :=
    Finset.sum_pos' (fun z _ ↦ P.layerFastAcceptProb_nonneg z)
      ⟨z₁, Finset.mem_univ z₁, hlayer_pos⟩
  have hpos : 0 < P.fastAcceptProb := by
    rw [P.fastAcceptProb_eq_avg]
    exact mul_pos (one_div_pos.mpr hZ_pos) hsum_pos
  exact ⟨hpos, sub_lt_self 1 hpos⟩

private lemma map_proposalX_uniform {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (z : Fin Z) :
    (TauCeti.Probability.uniformMeasure (-1) 1).map (P.proposalX z) =
      TauCeti.Probability.uniformMeasure (-P.xGrid z.succ) (P.xGrid z.succ) := by
  have h1 : TauCeti.Probability.uniformMeasure (-1) 1 =
      (TauCeti.Probability.uniformMeasure 0 1).map (fun t : ℝ ↦ -1 + (1 - (-1)) * t) :=
    (TauCeti.Probability.map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1)).symm
  have h2 : (TauCeti.Probability.uniformMeasure 0 1).map
        (fun t : ℝ ↦ -P.xGrid z.succ + (P.xGrid z.succ - -P.xGrid z.succ) * t) =
      TauCeti.Probability.uniformMeasure (-P.xGrid z.succ) (P.xGrid z.succ) :=
    TauCeti.Probability.map_uniformMeasure_affine (by linarith [P.xGrid_succ_pos z])
  have hcomp : P.proposalX z ∘ (fun t : ℝ ↦ -1 + (1 - (-1)) * t) =
      fun t : ℝ ↦ -P.xGrid z.succ + (P.xGrid z.succ - -P.xGrid z.succ) * t := by
    ext t
    rw [Function.comp_apply, ProbabilityTheory.ZigguratPartition.proposalX_apply]
    ring
  have hmp : Measurable (P.proposalX z) := by
    rw [funext (ProbabilityTheory.ZigguratPartition.proposalX_apply P z)]
    exact measurable_const.mul measurable_id
  have hlin : Measurable (fun t : ℝ ↦ -1 + (1 - (-1)) * t) := by fun_prop
  rw [h1, Measure.map_map hmp hlin, hcomp, h2]

/-- Exact proposal-space probability of the Ziggurat fast-path event `|φ| < x_z`, and strict `< 1`
probability of the non-fast seed-eligible complement `|φ| ≥ x_z`. -/
theorem ziggurat_fastPath_measureReal_eq {Z : ℕ}
    (P : ProbabilityTheory.ZigguratPartition Z) :
    P.proposalSpaceMeasure.real
        {ω : Fin Z × ℝ × ℝ × ℝ | |P.proposalX ω.1 ω.2.1| < P.xGrid ω.1.castSucc} =
      P.fastAcceptProb ∧
      P.proposalSpaceMeasure.real
          {ω : Fin Z × ℝ × ℝ × ℝ | P.xGrid ω.1.castSucc ≤ |P.proposalX ω.1 ω.2.1|} =
        1 - P.fastAcceptProb := by
  classical
  let E : Set (Fin Z × ℝ × ℝ × ℝ) :=
    {ω | |P.proposalX ω.1 ω.2.1| < P.xGrid ω.1.castSucc}
  have hmeas_E : MeasurableSet E := by
    have hE_eq : E = ⋃ z : Fin Z, ({z} : Set (Fin Z)) ×ˢ
        ({u₁ : ℝ | |P.proposalX z u₁| < P.xGrid z.castSucc} ×ˢ Set.univ) := by
      ext ⟨z, u₁, u₂, τ⟩
      simp [E]
    rw [hE_eq]
    refine MeasurableSet.iUnion fun z ↦ (measurableSet_singleton z).prod ?_
    refine (measurableSet_lt ?_ measurable_const).prod MeasurableSet.univ
    rw [show (fun u₁ : ℝ ↦ |P.proposalX z u₁|) = fun u₁ ↦ |P.xGrid z.succ * u₁| by
      ext u₁; rw [ProbabilityTheory.ZigguratPartition.proposalX_apply]]
    exact (measurable_const.mul measurable_id).norm
  have hr_tail_pos : 0 < P.xGrid
      ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩ :=
    P.xGrid_pos_of_pos (Fin.mk_lt_mk.mpr (Nat.sub_pos_of_lt P.two_le))
  have hprob_tail : IsProbabilityMeasure (ProbabilityTheory.marsagliaTailSignedLaw
      (P.xGrid ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le)
        zero_lt_one)⟩)) :=
    ProbabilityTheory.isProbabilityMeasure_marsagliaTailSignedLaw hr_tail_pos
  have hprob_u1 : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hlayer_def :
      ProbabilityTheory.ZigguratPartition.layerIndexMeasure Z =
        (Z : ℝ≥0∞)⁻¹ • Measure.count := rfl
  have hprop_def :
      P.proposalSpaceMeasure =
        (ProbabilityTheory.ZigguratPartition.layerIndexMeasure Z).prod
          ((TauCeti.Probability.uniformMeasure (-1) 1).prod
            ((TauCeti.Probability.uniformMeasure 0 1).prod
              (ProbabilityTheory.marsagliaTailSignedLaw
                (P.xGrid ⟨Z - 1, Nat.lt_succ_of_lt
                  (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩)))) := rfl
  have hprob_idx :
      IsProbabilityMeasure (ProbabilityTheory.ZigguratPartition.layerIndexMeasure Z) := by
    refine ⟨?_⟩
    rw [hlayer_def, _root_.smul_apply, smul_eq_mul,
      Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt P.two_le).ne') (ENNReal.natCast_ne_top Z)
  have hslice : ∀ z : Fin Z,
      ((TauCeti.Probability.uniformMeasure (-1) 1).prod
        ((TauCeti.Probability.uniformMeasure 0 1).prod
          (ProbabilityTheory.marsagliaTailSignedLaw
            (P.xGrid ⟨Z - 1, Nat.lt_succ_of_lt
              (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩))))
          (Prod.mk z ⁻¹' E) =
        ENNReal.ofReal (P.layerFastAcceptProb z) := by
    intro z
    set a : ℝ := P.xGrid z.castSucc
    set c : ℝ := P.xGrid z.succ
    have hc : 0 < c := P.xGrid_succ_pos z
    have hac : a < c := P.strictMono_xGrid (Fin.castSucc_lt_succ (i := z))
    have ha0 : 0 ≤ a := P.xGrid_nonneg z.castSucc
    have hpre : Prod.mk z ⁻¹' E =
        {u₁ : ℝ | |P.proposalX z u₁| < a} ×ˢ (Set.univ ×ˢ Set.univ) := by
      ext ⟨u₁, u₂, τ⟩
      simp [E, a]
    have hmp : Measurable (P.proposalX z) := by
      rw [funext (ProbabilityTheory.ZigguratPartition.proposalX_apply P z)]
      exact measurable_const.mul measurable_id
    have hmeas_lt : MeasurableSet {x : ℝ | |x| < a} :=
      measurableSet_lt continuous_abs.measurable measurable_const
    rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one,
      show {u₁ : ℝ | |P.proposalX z u₁| < a} = P.proposalX z ⁻¹' {x : ℝ | |x| < a} by rfl,
      ← Measure.map_apply hmp hmeas_lt, map_proposalX_uniform P z,
      TauCeti.Probability.uniformMeasure_apply]
    have hinter : {x : ℝ | |x| < a} ∩ Set.Ioc (-c) c = Set.Ioo (-a) a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, ⟨by linarith, by linarith⟩⟩⟩
    rw [hinter, Real.volume_Ioo]
    rcases eq_or_lt_of_le ha0 with ha_zero | ha_pos
    · have ha_eq : a = 0 := ha_zero.symm
      rw [ha_eq, neg_zero, sub_self, ENNReal.ofReal_zero, mul_zero,
        ProbabilityTheory.ZigguratPartition.layerFastAcceptProb_apply,
        show P.xGrid z.castSucc = 0 from ha_eq, zero_div, ENNReal.ofReal_zero]
    · have h2a : a - -a = 2 * a := by ring
      have h2c : c - -c = 2 * c := by ring
      rw [h2a, h2c, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ProbabilityTheory.ZigguratPartition.layerFastAcceptProb_apply]
      change (2 * c)⁻¹ * (2 * a) = a / c
      field_simp [hc.ne']
  have hmeas_val : P.proposalSpaceMeasure E = ENNReal.ofReal P.fastAcceptProb := by
    rw [hprop_def, Measure.prod_apply hmeas_E, hlayer_def, lintegral_smul_measure,
      lintegral_fintype]
    simp_rw [Measure.count_singleton, mul_one, hslice]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ P.layerFastAcceptProb_nonneg z)]
    have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (Nat.zero_lt_of_lt P.two_le)
    rw [show ((Z : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (Z : ℝ)) by
      rw [one_div, ← ENNReal.ofReal_natCast Z, ← ENNReal.ofReal_inv_of_pos hZ_pos]]
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      P.fastAcceptProb_eq_avg]
  have hE_real : P.proposalSpaceMeasure.real E = P.fastAcceptProb := by
    rw [Measure.real, hmeas_val, ENNReal.toReal_ofReal P.fastAcceptProb_nonneg]
  have hprob_prop : IsProbabilityMeasure P.proposalSpaceMeasure := by
    rw [hprop_def]
    infer_instance
  have hcompl_eq : {ω : Fin Z × ℝ × ℝ × ℝ |
      P.xGrid ω.1.castSucc ≤ |P.proposalX ω.1 ω.2.1|} = Eᶜ := by
    ext ω
    simp [E]
  have huniv_real : P.proposalSpaceMeasure.real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  rw [show {ω : Fin Z × ℝ × ℝ × ℝ | |P.proposalX ω.1 ω.2.1| < P.xGrid ω.1.castSucc} = E from rfl,
    hcompl_eq, measureReal_compl hmeas_E, huniv_real, hE_real]
  exact ⟨rfl, rfl⟩

/-! ### Section 4: Multi-Stream Reversibility, Ambiguity Counterexamples, and Tail Repairs -/

/-- Exact two-stream Ziggurat transition on bounded fast/wedge steps (avoiding the Marsaglia tail
loop): stream `1` advances once per trial and determines via `needAux s.1` whether stream `2`
advances once or remains unchanged. -/
def twoStreamZigguratStep (m₁ a₁ c₁ m₂ a₂ c₂ : ℕ) (needAux : ZMod m₁ → Bool)
    (s : ZMod m₁ × ZMod m₂) : ZMod m₁ × ZMod m₂ :=
  (ZMod.lcgStep m₁ a₁ c₁ s.1,
    if needAux s.1 then ZMod.lcgStep m₂ a₂ c₂ s.2 else s.2)

/-- Definitional unfolding of `twoStreamZigguratStep`. -/
theorem twoStreamZigguratStep_def (m₁ a₁ c₁ m₂ a₂ c₂ : ℕ) (needAux : ZMod m₁ → Bool)
    (s : ZMod m₁ × ZMod m₂) :
    twoStreamZigguratStep m₁ a₁ c₁ m₂ a₂ c₂ needAux s =
      (ZMod.lcgStep m₁ a₁ c₁ s.1,
        if needAux s.1 then ZMod.lcgStep m₂ a₂ c₂ s.2 else s.2) := by rfl

/-- Exact backward step inverting `twoStreamZigguratStep` without storing auxiliary draw counts:
recover `s₁` from stream `1` first via `ZMod.lcgPrev`, then invert stream `2` conditionally on
`needAux s₁`. -/
def twoStreamZigguratPrev (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂) (needAux : ZMod m₁ → Bool)
    (t : ZMod m₁ × ZMod m₂) : ZMod m₁ × ZMod m₂ :=
  let s₁ := ZMod.lcgPrev m₁ a₁ c₁ ha₁ t.1
  (s₁, if needAux s₁ then ZMod.lcgPrev m₂ a₂ c₂ ha₂ t.2 else t.2)

/-- Definitional unfolding of `twoStreamZigguratPrev`. -/
theorem twoStreamZigguratPrev_def (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂) (needAux : ZMod m₁ → Bool)
    (t : ZMod m₁ × ZMod m₂) :
    twoStreamZigguratPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ needAux t =
      let s₁ := ZMod.lcgPrev m₁ a₁ c₁ ha₁ t.1
      (s₁, if needAux s₁ then ZMod.lcgPrev m₂ a₂ c₂ ha₂ t.2 else t.2) := by rfl

/-- Exact bijection `ZMod m₁ × ZMod m₂ ≃ ZMod m₁ × ZMod m₂` for two-stream fast/wedge Ziggurat
steps. -/
def twoStreamZigguratEquiv (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂) (needAux : ZMod m₁ → Bool) :
    (ZMod m₁ × ZMod m₂) ≃ (ZMod m₁ × ZMod m₂) where
  toFun := twoStreamZigguratStep m₁ a₁ c₁ m₂ a₂ c₂ needAux
  invFun := twoStreamZigguratPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ needAux
  left_inv s := by
    rw [twoStreamZigguratPrev_def, twoStreamZigguratStep_def]
    ext
    · exact ZMod.lcgPrev_lcgStep m₁ a₁ c₁ ha₁ s.1
    · dsimp only
      rw [ZMod.lcgPrev_lcgStep]
      split_ifs
      · exact ZMod.lcgPrev_lcgStep m₂ a₂ c₂ ha₂ s.2
      · rfl
  right_inv t := by
    rw [twoStreamZigguratPrev_def, twoStreamZigguratStep_def]
    ext
    · dsimp only
      exact ZMod.lcgStep_lcgPrev m₁ a₁ c₁ ha₁ t.1
    · dsimp only
      split_ifs <;> first | exact ZMod.lcgStep_lcgPrev m₂ a₂ c₂ ha₂ t.2 | rfl

/-- Forward evaluation of `twoStreamZigguratEquiv`. -/
@[simp, grind =]
theorem twoStreamZigguratEquiv_apply (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂) (needAux : ZMod m₁ → Bool)
    (s : ZMod m₁ × ZMod m₂) :
    twoStreamZigguratEquiv m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ needAux s =
      twoStreamZigguratStep m₁ a₁ c₁ m₂ a₂ c₂ needAux s := by rfl

/-- Inverse evaluation of `twoStreamZigguratEquiv`. -/
@[simp, grind =]
theorem twoStreamZigguratEquiv_symm_apply (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂) (needAux : ZMod m₁ → Bool)
    (t : ZMod m₁ × ZMod m₂) :
    (twoStreamZigguratEquiv m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ needAux).symm t =
      twoStreamZigguratPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ needAux t := by rfl

/-- Multi-step reversal and exact stream-2 draw-count invariant for `K` consecutive fast/wedge
two-stream Ziggurat trials. -/
theorem twoStreamZiggurat_reverse_iter (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂) (needAux : ZMod m₁ → Bool)
    (s : ZMod m₁ × ZMod m₂) (K : ℕ) :
    (twoStreamZigguratPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ needAux)^[K]
        ((twoStreamZigguratStep m₁ a₁ c₁ m₂ a₂ c₂ needAux)^[K] s) = s ∧
      (twoStreamZigguratStep m₁ a₁ c₁ m₂ a₂ c₂ needAux)^[K] s =
        (ZMod.lcgOrbit m₁ a₁ c₁ s.1 K,
          ZMod.lcgOrbit m₂ a₂ c₂ s.2
            (∑ j : Fin K, if needAux (ZMod.lcgOrbit m₁ a₁ c₁ s.1 j.1) then 1 else 0)) := by
  let e := twoStreamZigguratEquiv m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ needAux
  have hrev : (twoStreamZigguratPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ needAux)^[K]
      ((twoStreamZigguratStep m₁ a₁ c₁ m₂ a₂ c₂ needAux)^[K] s) = s := by
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      change e.symm^[K] (e.symm (e (e^[K] s))) = s
      rw [e.symm_apply_apply]
      exact ih
  refine ⟨hrev, ?_⟩
  clear hrev
  induction K generalizing s with
  | zero => simp [ZMod.lcgOrbit_zero]
  | succ K ih =>
    rw [Function.iterate_succ_apply', ih s, twoStreamZigguratStep_def]
    ext
    · dsimp only
      rw [ZMod.lcgOrbit_succ, ZMod.lcgStep_apply]
    · dsimp only
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      split_ifs with haux
      · rw [ZMod.lcgOrbit_succ, ZMod.lcgStep_apply]
      · rw [add_zero]

/-- Single-stream Ziggurat fast/wedge step on one LCG `(m, a, c)`: fast paths consume `1` uniform
(`lcgStep`), while upper wedge checks consume `2` uniforms (`lcgStep` twice) from the same
sequence. -/
noncomputable def oneStreamZigguratStep {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (m a c : ℕ) (layerOf : ZMod m → Fin Z) (u₁ u₂ : ZMod m → ℝ) (s : ZMod m) :
    ZMod m × Option ℝ :=
  let z := layerOf s
  let φ := P.proposalX z (u₁ s)
  let s₁ := ZMod.lcgStep m a c s
  if |φ| < P.xGrid z.castSucc then (s₁, some φ)
  else
    let s₂ := ZMod.lcgStep m a c s₁
    let ψ := P.proposalY z (u₂ s₁)
    if ψ ≤ Real.exp (-φ ^ 2 / 2) then (s₂, some φ) else (s₂, none)

/-- Definitional unfolding of `oneStreamZigguratStep`. -/
theorem oneStreamZigguratStep_def {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (m a c : ℕ) (layerOf : ZMod m → Fin Z) (u₁ u₂ : ZMod m → ℝ) (s : ZMod m) :
    oneStreamZigguratStep P m a c layerOf u₁ u₂ s =
      let z := layerOf s
      let φ := P.proposalX z (u₁ s)
      let s₁ := ZMod.lcgStep m a c s
      if |φ| < P.xGrid z.castSucc then (s₁, some φ)
      else
        let s₂ := ZMod.lcgStep m a c s₁
        let ψ := P.proposalY z (u₂ s₁)
        if ψ ≤ Real.exp (-φ ^ 2 / 2) then (s₂, some φ) else (s₂, none) := by rfl

/-- Single-stream ambiguity counterexample: on the full-period LCG `(4, 5, 1)` on `ZMod 4`
driving a `2`-layer Ziggurat partition, two distinct initial states `0 ≠ 1` (upper-wedge step
consuming `2` uniforms vs. fast-path step consuming `1` uniform) land on the exact same
terminal state `2 : ZMod 4` and produce the exact same accepted sample `some 0`. -/
theorem oneStream_ziggurat_not_injective :
    ZMod.IsFullPeriodLCG 4 5 1 ∧
      ∃ (P : ProbabilityTheory.ZigguratPartition 2)
        (layerOf : ZMod 4 → Fin 2) (u₁ u₂ : ZMod 4 → ℝ),
        (∀ s, u₁ s ∈ Set.Ioo (-1 : ℝ) 1) ∧
        (∀ s, u₂ s ∈ Set.Ioo (0 : ℝ) 1) ∧
        (0 : ZMod 4) ≠ 1 ∧
        oneStreamZigguratStep P 4 5 1 layerOf u₁ u₂ 0 = ((2 : ZMod 4), some (0 : ℝ)) ∧
        oneStreamZigguratStep P 4 5 1 layerOf u₁ u₂ 1 = ((2 : ZMod 4), some (0 : ℝ)) := by
  have hfull : ZMod.IsFullPeriodLCG 4 5 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ZMod.isFullPeriodLCG_two_pow_iff (by decide)]
    exact ⟨by decide, by decide⟩
  obtain ⟨P⟩ := ProbabilityTheory.exists_zigguratPartition (le_refl 2)
  let layerOf : ZMod 4 → Fin 2 := fun s ↦ if s = 0 then 0 else 1
  let u₁ : ZMod 4 → ℝ := fun _ ↦ 0
  let u₂ : ZMod 4 → ℝ := fun _ ↦ 1 / 2
  refine ⟨hfull, P, layerOf, u₁, u₂, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by decide, ?_, ?_⟩
  · have hstep0 : ZMod.lcgStep 4 5 1 (0 : ZMod 4) = 1 := by decide
    have hstep1 : ZMod.lcgStep 4 5 1 (1 : ZMod 4) = 2 := by decide
    have hnot : ¬ (|(0 : ℝ)| < P.xGrid (0 : Fin 2).castSucc) := by
      have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := Fin.ext rfl
      rw [h0, P.xGrid_zero, abs_zero]
      exact lt_irrefl 0
    have hy1 : P.yGrid (1 : Fin 3) ≤ 1 := by
      have hlt : P.yGrid (1 : Fin 3) < P.yGrid (0 : Fin 3) := P.strictAnti_yGrid (by decide)
      rw [P.yGrid_zero] at hlt
      exact hlt.le
    have hwedge : P.proposalY 0 (1 / 2 : ℝ) ≤ Real.exp (-(0 : ℝ) ^ 2 / 2) := by
      rw [ProbabilityTheory.ZigguratPartition.proposalY_apply,
        show (0 : Fin 2).castSucc = (0 : Fin 3) from Fin.ext rfl,
        show (0 : Fin 2).succ = (1 : Fin 3) from Fin.ext rfl, P.yGrid_zero]
      norm_num
      linarith
    dsimp only [oneStreamZigguratStep]
    have hl0 : layerOf 0 = 0 := by simp [layerOf]
    rw [hl0, ProbabilityTheory.ZigguratPartition.proposalX_apply, show u₁ 0 = 0 from rfl,
      mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hstep0, hstep1,
      show u₂ 1 = 1 / 2 from rfl]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hwedge h
  · have hstep1 : ZMod.lcgStep 4 5 1 (1 : ZMod 4) = 2 := by decide
    have hx1 : 0 < P.xGrid (1 : Fin 2).castSucc :=
      P.xGrid_pos_of_pos (Fin.mk_lt_mk.mpr zero_lt_one)
    dsimp only [oneStreamZigguratStep]
    have hl1 : layerOf 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [hl1, ProbabilityTheory.ZigguratPartition.proposalX_apply, show u₁ 1 = 0 from rfl,
      mul_zero, hstep1, ite_eq_left_iff.mpr fun h ↦ absurd (by simpa using hx1) h]

private lemma ziggurat2_tail_threshold_bounds (P : ProbabilityTheory.ZigguratPartition 2) :
    let r := P.xGrid ⟨1, by decide⟩
    (1 : ℝ) < r ∧ r < 2 ∧ r + 1 / 5 < P.xGrid (Fin.last 2) := by
  intro r
  have hr_pos : 0 < r := P.xGrid_pos_of_pos (Fin.mk_lt_mk.mpr zero_lt_one)
  have hy_eq : P.yGrid ⟨1, by decide⟩ = Real.exp (-r ^ 2 / 2) :=
    P.yGrid_eq_exp ⟨1, by decide⟩
  have hupper : r * (1 - Real.exp (-r ^ 2 / 2)) = P.layerArea := by
    have h0 := P.upper_area_eq ⟨0, by decide⟩
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl,
      show (⟨0 + 1, by decide⟩ : Fin 3) = ⟨1, by decide⟩ from rfl, P.yGrid_zero, hy_eq] at h0
    exact h0
  have hbase : P.xGrid (Fin.last 2) * Real.exp (-r ^ 2 / 2) = P.layerArea := by
    have hb := P.base_area_eq
    rwa [show (⟨2 - 1, by decide⟩ : Fin 3) = ⟨1, by decide⟩ from rfl, hy_eq] at hb
  have htail : P.xGrid (Fin.last 2) - r = ProbabilityTheory.millsRatio r := by
    have hexp_inv : Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [ProbabilityTheory.millsRatio_eq_exp_mul_integral, P.tail_area_eq, hy_eq]
    calc P.xGrid (Fin.last 2) - r
        = ((P.xGrid (Fin.last 2) - r) * Real.exp (-r ^ 2 / 2)) * Real.exp (r ^ 2 / 2) := by
          rw [mul_assoc, mul_comm (Real.exp (-r ^ 2 / 2)), hexp_inv, mul_one]
      _ = Real.exp (r ^ 2 / 2) * ((P.xGrid (Fin.last 2) - r) * Real.exp (-r ^ 2 / 2)) :=
          mul_comm _ _
  have hbal : r * (1 - 2 * Real.exp (-r ^ 2 / 2)) =
      ProbabilityTheory.millsRatio r * Real.exp (-r ^ 2 / 2) := by
    have hx2 : P.xGrid (Fin.last 2) = r + ProbabilityTheory.millsRatio r := by linarith
    rw [hx2] at hbase
    linarith
  have hmills_pos : 0 < ProbabilityTheory.millsRatio r := ProbabilityTheory.millsRatio_pos r
  have hr_gt_one : 1 < r := by
    by_contra hle
    have hr1 : r ≤ 1 := not_lt.mp hle
    have hsq_le : r ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    have hexp_le : Real.exp (r ^ 2 / 2) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hsq_le
    have h12 : 2 * Real.exp (-r ^ 2 / 2) < 1 := by
      have hprod : 0 < r * (1 - 2 * Real.exp (-r ^ 2 / 2)) := by
        rw [hbal]; exact mul_pos hmills_pos (Real.exp_pos _)
      nlinarith
    have h2_lt : 2 < Real.exp (r ^ 2 / 2) := by
      rw [show -r ^ 2 / 2 = -(r ^ 2 / 2) by ring, Real.exp_neg] at h12
      have hpos := Real.exp_pos (r ^ 2 / 2)
      nlinarith [mul_inv_cancel₀ hpos.ne']
    have hexp_half : 4 < (Real.exp (1 / 2 : ℝ)) ^ 2 := by
      have h2_lt' : 2 < Real.exp (1 / 2 : ℝ) := h2_lt.trans_le hexp_le
      nlinarith
    have hsq_eq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [Real.exp_one_lt_d9]
  have hr_lt_two : r < 2 := by
    by_contra hge
    have hr2 : 2 ≤ r := not_lt.mp hge
    have hexp_one : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_two : 4 ≤ Real.exp 2 := by
      have hsq_eq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hsq_ge : -r ^ 2 / 2 ≤ -2 := by nlinarith
    have hexp_r_le : Real.exp (-r ^ 2 / 2) ≤ 1 / 4 :=
      (Real.exp_le_exp.mpr hsq_ge).trans hexp_neg2
    have hlhs : 1 ≤ r * (1 - 2 * Real.exp (-r ^ 2 / 2)) := by nlinarith
    have hmills_lt : ProbabilityTheory.millsRatio r < 1 / 2 := by
      have hinv : r⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact (inv_le_inv₀ hr_pos (by norm_num)).mpr hr2
      exact (ProbabilityTheory.millsRatio_lt_inv hr_pos).trans_le hinv
    have hrhs : ProbabilityTheory.millsRatio r * Real.exp (-r ^ 2 / 2) < 1 / 8 := by nlinarith
    linarith
  have hmills_lb : 1 / 5 < ProbabilityTheory.millsRatio r := by
    have hdiv := ProbabilityTheory.div_add_one_lt_millsRatio r
    have hden : r ^ 2 + 1 < 5 := by nlinarith
    have hlow : 1 / 5 < r / (r ^ 2 + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact hlow.trans hdiv
  exact ⟨hr_gt_one, hr_lt_two, by linarith⟩

/-- Bounded deterministic Marsaglia tail rejection loop reading consecutive uniform pairs
`(u₂ s, u₂ (lcgStep s))` from LCG stream `(m, a, c)`. -/
noncomputable def marsagliaStreamLoop (r : ℝ) (m a c : ℕ) (u₂ : ZMod m → ℝ) :
    ℕ → ZMod m → Option (ZMod m × ℝ)
  | 0, _ => none
  | fuel + 1, s =>
    let sNext := ZMod.lcgStep m a c s
    let sAfter := ZMod.lcgStep m a c sNext
    let pair := (u₂ s, u₂ sNext)
    if (0 < pair.1 ∧ pair.1 < 1) ∧ (0 < pair.2 ∧ pair.2 < 1) ∧
        (-Real.log pair.1 / r) ^ 2 < 2 * (-Real.log pair.2) then
      some (sAfter, (ProbabilityTheory.marsagliaTailProposal r pair).1)
    else
      marsagliaStreamLoop r m a c u₂ fuel sAfter

/-- Zero-fuel evaluation of `marsagliaStreamLoop`. -/
@[simp, grind =]
theorem marsagliaStreamLoop_zero (r : ℝ) (m a c : ℕ) (u₂ : ZMod m → ℝ) (s : ZMod m) :
    marsagliaStreamLoop r m a c u₂ 0 s = none := by rfl

/-- Step unfolding of `marsagliaStreamLoop` at positive fuel. -/
theorem marsagliaStreamLoop_succ (r : ℝ) (m a c : ℕ) (u₂ : ZMod m → ℝ)
    (fuel : ℕ) (s : ZMod m) :
    marsagliaStreamLoop r m a c u₂ (fuel + 1) s =
      let sNext := ZMod.lcgStep m a c s
      let sAfter := ZMod.lcgStep m a c sNext
      let pair := (u₂ s, u₂ sNext)
      if (0 < pair.1 ∧ pair.1 < 1) ∧ (0 < pair.2 ∧ pair.2 < 1) ∧
          (-Real.log pair.1 / r) ^ 2 < 2 * (-Real.log pair.2) then
        some (sAfter, (ProbabilityTheory.marsagliaTailProposal r pair).1)
      else
        marsagliaStreamLoop r m a c u₂ fuel sAfter := by rfl

/-- Two-stream Ziggurat+Marsaglia step transition on `ZMod m₁ × ZMod m₂` where stream `1`
selects `(layerOf s₁, u₁ s₁)` and stream `2` supplies either `0` uniforms (fast path), `1`
uniform (upper wedge), or `2 * i` pairs (`marsagliaStreamLoop`) on the base-layer tail. -/
noncomputable def twoStreamZigguratMarsagliaStep {Z : ℕ}
    (P : ProbabilityTheory.ZigguratPartition Z)
    (m₁ a₁ c₁ m₂ a₂ c₂ : ℕ) (layerOf : ZMod m₁ → Fin Z)
    (u₁ : ZMod m₁ → ℝ) (u₂ : ZMod m₂ → ℝ) (fuel : ℕ)
    (s : ZMod m₁ × ZMod m₂) : Option ((ZMod m₁ × ZMod m₂) × ℝ) :=
  let z := layerOf s.1
  let φ := P.proposalX z (u₁ s.1)
  let s₁' := ZMod.lcgStep m₁ a₁ c₁ s.1
  if |φ| < P.xGrid z.castSucc then
    some ((s₁', s.2), φ)
  else if z.1 + 1 < Z then
    let s₂' := ZMod.lcgStep m₂ a₂ c₂ s.2
    let ψ := P.proposalY z (u₂ s.2)
    if ψ ≤ Real.exp (-φ ^ 2 / 2) then some ((s₁', s₂'), φ) else none
  else
    let r := P.xGrid z.castSucc
    (marsagliaStreamLoop r m₂ a₂ c₂ u₂ fuel s.2).map fun res ↦ ((s₁', res.1), res.2)

/-- Definitional unfolding of `twoStreamZigguratMarsagliaStep`. -/
theorem twoStreamZigguratMarsagliaStep_def {Z : ℕ}
    (P : ProbabilityTheory.ZigguratPartition Z)
    (m₁ a₁ c₁ m₂ a₂ c₂ : ℕ) (layerOf : ZMod m₁ → Fin Z)
    (u₁ : ZMod m₁ → ℝ) (u₂ : ZMod m₂ → ℝ) (fuel : ℕ)
    (s : ZMod m₁ × ZMod m₂) :
    twoStreamZigguratMarsagliaStep P m₁ a₁ c₁ m₂ a₂ c₂ layerOf u₁ u₂ fuel s =
      let z := layerOf s.1
      let φ := P.proposalX z (u₁ s.1)
      let s₁' := ZMod.lcgStep m₁ a₁ c₁ s.1
      if |φ| < P.xGrid z.castSucc then
        some ((s₁', s.2), φ)
      else if z.1 + 1 < Z then
        let s₂' := ZMod.lcgStep m₂ a₂ c₂ s.2
        let ψ := P.proposalY z (u₂ s.2)
        if ψ ≤ Real.exp (-φ ^ 2 / 2) then some ((s₁', s₂'), φ) else none
      else
        let r := P.xGrid z.castSucc
        (marsagliaStreamLoop r m₂ a₂ c₂ u₂ fuel s.2).map fun res ↦ ((s₁', res.1), res.2) := by
  rfl

/-- Exact two-stream Marsaglia tail-loop collision counterexample: for any
`P : ProbabilityTheory.ZigguratPartition 2`, full-period LCGs `(4, 5, 1)` on stream `1` and
`(8, 5, 1)` on stream `2`, and explicit uniforms in `(-1, 1)` and `(0, 1)`, the two distinct
initial states `(0, 0) ≠ (0, 6)` both enter the base-layer Marsaglia tail (`z = 1`,
`|φ| ≥ x₁`), consume `2` pairs from `(0, 0)` vs. `1` pair from `(0, 6)`, and terminate for every
`fuel ≥ 2` at the exact same state `(1, 4)` with the exact same sample `r - Real.log (3 / 4) / r`.
Hence reversing `(ZMod 4 × ZMod 8)` without tracking the Marsaglia loop count is impossible. -/
theorem twoStream_marsaglia_tail_not_injective :
    ZMod.IsFullPeriodLCG 4 5 1 ∧ ZMod.IsFullPeriodLCG 8 5 1 ∧
      ∀ (P : ProbabilityTheory.ZigguratPartition 2),
        let r := P.xGrid ⟨1, by decide⟩
        ∃ (layerOf : ZMod 4 → Fin 2) (u₁ : ZMod 4 → ℝ) (u₂ : ZMod 8 → ℝ),
          (∀ s, u₁ s ∈ Set.Ioo (-1 : ℝ) 1) ∧
          (∀ s, u₂ s ∈ Set.Ioo (0 : ℝ) 1) ∧
          (0, (0 : ZMod 8)) ≠ (0, (6 : ZMod 8)) ∧
          ∀ fuel : ℕ, 2 ≤ fuel →
            twoStreamZigguratMarsagliaStep P 4 5 1 8 5 1 layerOf u₁ u₂ fuel
                ((0 : ZMod 4), (0 : ZMod 8)) =
              some (((1 : ZMod 4), (4 : ZMod 8)), r - Real.log (3 / 4) / r) ∧
            twoStreamZigguratMarsagliaStep P 4 5 1 8 5 1 layerOf u₁ u₂ fuel
                ((0 : ZMod 4), (6 : ZMod 8)) =
              some (((1 : ZMod 4), (4 : ZMod 8)), r - Real.log (3 / 4) / r) := by
  have hfull₁ : ZMod.IsFullPeriodLCG 4 5 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ZMod.isFullPeriodLCG_two_pow_iff (by decide)]
    exact ⟨by decide, by decide⟩
  have hfull₂ : ZMod.IsFullPeriodLCG 8 5 1 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ZMod.isFullPeriodLCG_two_pow_iff (by decide)]
    exact ⟨by decide, by decide⟩
  refine ⟨hfull₁, hfull₂, fun P ↦ ?_⟩
  obtain ⟨hr1, hr2, htail_x2⟩ := ziggurat2_tail_threshold_bounds P
  set r : ℝ := P.xGrid ⟨1, by decide⟩
  let layerOf : ZMod 4 → Fin 2 := fun _ ↦ ⟨1, by decide⟩
  let u₁ : ZMod 4 → ℝ := fun _ ↦ 19 / 20
  let u₂ : ZMod 8 → ℝ := fun s ↦
    if s = 0 then 1 / 16
    else if s = 1 then 3 / 4
    else if s = 6 then 3 / 4
    else if s = 7 then 1 / 4
    else 1 / 2
  have hu₁_mem : ∀ s : ZMod 4, u₁ s ∈ Set.Ioo (-1 : ℝ) 1 := fun _ ↦ by norm_num [u₁]
  have hu₂_mem : ∀ s : ZMod 8, u₂ s ∈ Set.Ioo (0 : ℝ) 1 := fun s ↦ by
    dsimp only [u₂]
    split_ifs <;> norm_num
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hrej : ((1 / 16 : ℝ), (3 / 4 : ℝ)) ∉ ProbabilityTheory.marsagliaTailAcceptSet r := by
    rw [ProbabilityTheory.mem_marsagliaTailAcceptSet]
    rintro ⟨_, _, hlt⟩
    have hlog16 : 2 < -Real.log (1 / 16 : ℝ) := by
      rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) by norm_num, Real.log_zpow]
      push_cast
      linarith
    have hdiv_gt : 1 < (-Real.log (1 / 16 : ℝ) / r) ^ 2 := by
      have hgt1 : 1 < -Real.log (1 / 16 : ℝ) / r := (one_lt_div (by linarith)).mpr (by linarith)
      nlinarith
    have hlog34 : -Real.log (3 / 4 : ℝ) ≤ 1 / 3 := by
      rw [← Real.log_inv, show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith
  have hacc : ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∈ ProbabilityTheory.marsagliaTailAcceptSet r := by
    rw [ProbabilityTheory.mem_marsagliaTailAcceptSet]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hlog34 : -Real.log (3 / 4 : ℝ) ≤ 1 / 3 := by
      rw [← Real.log_inv, show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have hlog34_nonneg : 0 ≤ -Real.log (3 / 4 : ℝ) :=
      neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
    have hsq : (-Real.log (3 / 4 : ℝ) / r) ^ 2 < 1 := by
      have hle1 : -Real.log (3 / 4 : ℝ) / r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hnn : 0 ≤ -Real.log (3 / 4 : ℝ) / r := div_nonneg hlog34_nonneg (by linarith)
      nlinarith
    have hlog14 : 1 < -Real.log (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
      push_cast
      linarith
    linarith
  have hrej_cond : ¬ ((0 < (1 / 16 : ℝ) ∧ (1 / 16 : ℝ) < 1) ∧
      (0 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1) ∧
      (-Real.log (1 / 16 : ℝ) / r) ^ 2 < 2 * (-Real.log (3 / 4 : ℝ))) :=
    fun h ↦ hrej (ProbabilityTheory.mem_marsagliaTailAcceptSet.mpr h)
  have hacc_cond : (0 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1) ∧
      (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1) ∧
      (-Real.log (3 / 4 : ℝ) / r) ^ 2 < 2 * (-Real.log (1 / 4 : ℝ)) :=
    ProbabilityTheory.mem_marsagliaTailAcceptSet.mp hacc
  have htail_ge : r ≤ |P.proposalX ⟨1, by decide⟩ (19 / 20 : ℝ)| := by
    rw [ProbabilityTheory.ZigguratPartition.proposalX_apply,
      show (⟨1, by decide⟩ : Fin 2).succ = Fin.last 2 from rfl]
    have hx2_pos : 0 < P.xGrid (Fin.last 2) := by linarith
    rw [abs_of_pos (by positivity)]
    linarith
  have hstep1_0 : ZMod.lcgStep 4 5 1 (0 : ZMod 4) = 1 := by decide
  have hstep2_0 : ZMod.lcgStep 8 5 1 (0 : ZMod 8) = 1 := by decide
  have hstep2_1 : ZMod.lcgStep 8 5 1 (1 : ZMod 8) = 6 := by decide
  have hstep2_6 : ZMod.lcgStep 8 5 1 (6 : ZMod 8) = 7 := by decide
  have hstep2_7 : ZMod.lcgStep 8 5 1 (7 : ZMod 8) = 4 := by decide
  have hu2_0 : u₂ 0 = 1 / 16 := by simp [u₂]
  have hu2_1 : u₂ 1 = 3 / 4 := by
    dsimp only [u₂]
    split_ifs <;> first | contradiction | rfl
  have hu2_6 : u₂ 6 = 3 / 4 := by
    dsimp only [u₂]
    split_ifs <;> first | contradiction | rfl
  have hu2_7 : u₂ 7 = 1 / 4 := by
    dsimp only [u₂]
    split_ifs <;> first | contradiction | rfl
  refine ⟨layerOf, u₁, u₂, hu₁_mem, hu₂_mem, by decide, fun fuel hfuel ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
  have hloop6 : ∀ m, marsagliaStreamLoop r 8 5 1 u₂ (m + 1) (6 : ZMod 8) =
      some ((4 : ZMod 8), r - Real.log (3 / 4) / r) := by
    intro m
    rw [marsagliaStreamLoop, hstep2_6, hstep2_7, hu2_6, hu2_7, ite_eq_left_iff.mpr fun h ↦
      absurd hacc_cond h, ProbabilityTheory.marsagliaTailProposal_apply]
  have hloop0 : marsagliaStreamLoop r 8 5 1 u₂ (k + 2) (0 : ZMod 8) =
      some ((4 : ZMod 8), r - Real.log (3 / 4) / r) := by
    rw [marsagliaStreamLoop, hstep2_0, hstep2_1, hu2_0, hu2_1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hrej_cond, hloop6 k]
  have hnot_fast : ¬ (|P.proposalX ⟨1, by decide⟩ (19 / 20 : ℝ)| <
      P.xGrid (⟨1, by decide⟩ : Fin 2).castSucc) :=
    not_lt_of_ge htail_ge
  have hnot_upper : ¬ ((⟨1, by decide⟩ : Fin 2).1 + 1 < 2) := by decide
  constructor
  · dsimp only [twoStreamZigguratMarsagliaStep]
    rw [show layerOf 0 = ⟨1, by decide⟩ from rfl, show u₁ 0 = 19 / 20 from rfl,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_fast,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_upper, hstep1_0]
    change (marsagliaStreamLoop r 8 5 1 u₂ (k + 2) 0).map _ = _
    rw [hloop0, Option.map_some]
  · dsimp only [twoStreamZigguratMarsagliaStep]
    rw [show layerOf 0 = ⟨1, by decide⟩ from rfl, show u₁ 0 = 19 / 20 from rfl,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_fast,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_upper, hstep1_0]
    change (marsagliaStreamLoop r 8 5 1 u₂ (k + 2) 6).map _ = _
    rw [hloop6 (k + 1), Option.map_some]

/-- Repaired two-stream reversible transition (a): deterministic tail-loop seeding from
`(s₁, s₂)`. Stream `1` advances once per trial (`ζ_k`); stream `2` advances `0` times on the fast
path and `1` time on any non-fast path (both upper wedge and base tail, where the Marsaglia loop
is seeded deterministically from `(s₁, s₂)`), yielding an exact `Equiv` on `ZMod m₁ × ZMod m₂`. -/
def twoStreamSeededTailEquiv {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂)
    (layerOf : ZMod m₁ → Fin Z) (u₁ : ZMod m₁ → ℝ)
    [DecidablePred fun s₁ : ZMod m₁ ↦
      |P.proposalX (layerOf s₁) (u₁ s₁)| < P.xGrid (layerOf s₁).castSucc] :
    (ZMod m₁ × ZMod m₂) ≃ (ZMod m₁ × ZMod m₂) :=
  twoStreamZigguratEquiv m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂
    fun s₁ ↦ !decide (|P.proposalX (layerOf s₁) (u₁ s₁)| < P.xGrid (layerOf s₁).castSucc)

/-- Pointwise evaluation of `twoStreamSeededTailEquiv`. -/
@[simp, grind =]
theorem twoStreamSeededTailEquiv_apply {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂)
    (layerOf : ZMod m₁ → Fin Z) (u₁ : ZMod m₁ → ℝ)
    [DecidablePred fun s₁ : ZMod m₁ ↦
      |P.proposalX (layerOf s₁) (u₁ s₁)| < P.xGrid (layerOf s₁).castSucc]
    (s : ZMod m₁ × ZMod m₂) :
    twoStreamSeededTailEquiv P m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ layerOf u₁ s =
      ((a₁ : ZMod m₁) * s.1 + (c₁ : ZMod m₁),
        if !decide (|P.xGrid (layerOf s.1).succ * u₁ s.1| < P.xGrid (layerOf s.1).castSucc)
          then (a₂ : ZMod m₂) * s.2 + (c₂ : ZMod m₂) else s.2) := by
  simp [twoStreamSeededTailEquiv, twoStreamZigguratStep_def]

/-- Inverse evaluation of `twoStreamSeededTailEquiv`. -/
@[simp, grind =]
theorem twoStreamSeededTailEquiv_symm_apply {Z : ℕ} (P : ProbabilityTheory.ZigguratPartition Z)
    (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂)
    (layerOf : ZMod m₁ → Fin Z) (u₁ : ZMod m₁ → ℝ)
    [DecidablePred fun s₁ : ZMod m₁ ↦
      |P.proposalX (layerOf s₁) (u₁ s₁)| < P.xGrid (layerOf s₁).castSucc]
    (t : ZMod m₁ × ZMod m₂) :
    (twoStreamSeededTailEquiv P m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ layerOf u₁).symm t =
      twoStreamZigguratPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂
        (fun s₁ ↦ !decide (|P.proposalX (layerOf s₁) (u₁ s₁)| < P.xGrid (layerOf s₁).castSucc))
        t := by
  simp [twoStreamSeededTailEquiv]

/-- Repaired two-stream transition (b): recording the explicit auxiliary draw count
`auxCount s₁ s₂` consumed on stream `2` alongside `(s₁', s₂')` makes the transition strictly
injective with an explicit inverse using `ZMod.lcgPrev`. -/
def twoStreamCountedStep (m₁ a₁ c₁ m₂ a₂ c₂ : ℕ) (auxCount : ZMod m₁ → ZMod m₂ → ℕ)
    (s : ZMod m₁ × ZMod m₂) : (ZMod m₁ × ZMod m₂) × ℕ :=
  ((ZMod.lcgStep m₁ a₁ c₁ s.1, ZMod.lcgOrbit m₂ a₂ c₂ s.2 (auxCount s.1 s.2)),
    auxCount s.1 s.2)

/-- Definitional unfolding of `twoStreamCountedStep`. -/
theorem twoStreamCountedStep_def (m₁ a₁ c₁ m₂ a₂ c₂ : ℕ) (auxCount : ZMod m₁ → ZMod m₂ → ℕ)
    (s : ZMod m₁ × ZMod m₂) :
    twoStreamCountedStep m₁ a₁ c₁ m₂ a₂ c₂ auxCount s =
      ((ZMod.lcgStep m₁ a₁ c₁ s.1, ZMod.lcgOrbit m₂ a₂ c₂ s.2 (auxCount s.1 s.2)),
        auxCount s.1 s.2) := by rfl

/-- Explicit left inverse recovering `(s₁, s₂)` from `twoStreamCountedStep` output via
`ZMod.lcgPrev` on stream `1` and `(ZMod.lcgPrev)^[k]` on stream `2`. -/
def twoStreamCountedPrev (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂)
    (t : (ZMod m₁ × ZMod m₂) × ℕ) : ZMod m₁ × ZMod m₂ :=
  (ZMod.lcgPrev m₁ a₁ c₁ ha₁ t.1.1, (ZMod.lcgPrev m₂ a₂ c₂ ha₂)^[t.2] t.1.2)

/-- Definitional unfolding of `twoStreamCountedPrev`. -/
theorem twoStreamCountedPrev_def (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂)
    (t : (ZMod m₁ × ZMod m₂) × ℕ) :
    twoStreamCountedPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂ t =
      (ZMod.lcgPrev m₁ a₁ c₁ ha₁ t.1.1, (ZMod.lcgPrev m₂ a₂ c₂ ha₂)^[t.2] t.1.2) := by rfl

/-- Exact left-inverse and injectivity theorem for `twoStreamCountedStep`. -/
theorem twoStreamCountedStep_injective (m₁ a₁ c₁ : ℕ) (ha₁ : Nat.Coprime a₁ m₁)
    (m₂ a₂ c₂ : ℕ) (ha₂ : Nat.Coprime a₂ m₂) (auxCount : ZMod m₁ → ZMod m₂ → ℕ) :
    (∀ s, twoStreamCountedPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂
      (twoStreamCountedStep m₁ a₁ c₁ m₂ a₂ c₂ auxCount s) = s) ∧
      Function.Injective (twoStreamCountedStep m₁ a₁ c₁ m₂ a₂ c₂ auxCount) := by
  have hcancel : ∀ k : ℕ, ∀ x : ZMod m₂,
      (ZMod.lcgPrev m₂ a₂ c₂ ha₂)^[k] (ZMod.lcgOrbit m₂ a₂ c₂ x k) = x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [ZMod.lcgOrbit_def, Function.iterate_succ_apply, Function.iterate_succ_apply',
        ← ZMod.lcgOrbit_def, ZMod.lcgPrev_lcgStep]
      exact ih x
  have hleft : ∀ s, twoStreamCountedPrev m₁ a₁ c₁ ha₁ m₂ a₂ c₂ ha₂
      (twoStreamCountedStep m₁ a₁ c₁ m₂ a₂ c₂ auxCount s) = s := fun s ↦ by
    ext
    · exact ZMod.lcgPrev_lcgStep m₁ a₁ c₁ ha₁ s.1
    · exact hcancel (auxCount s.1 s.2) s.2
  exact ⟨hleft, fun s t hst ↦ by rw [← hleft s, hst, hleft t]⟩

end Papers.arxiv_2302_02778
