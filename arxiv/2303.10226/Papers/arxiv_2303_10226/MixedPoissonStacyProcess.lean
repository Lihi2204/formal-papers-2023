module

/- Source paper attribution (adapted work):
   Adapted from: Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, and Milan Stehlík,
   "Mixed Poisson process with Stacy mixing variable - Working version",
   arXiv:2303.10226 (v1), https://arxiv.org/abs/2303.10226.
   Copyright (c) 2023 Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, Milan Stehlík,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0, Sec. 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2303_10226.MixedPoissonStacyDist
public import Papers.arxiv_2303_10226.PoissonCounting
public import Papers.arxiv_2303_10226.Stacy

import PaperLib.Probability.Distributions.ConjugateDisintegration
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Mixed Poisson Process with Stacy Mixing Variable (MPPS Process)

Formalization of Definition 6, Section 3 Note 2, Theorem 3(a)–(h), and Post-Proof Notes 1–2 from
Section 3 of Jordanova, Savov, Tchorbadjieff, and Stehlík (`arXiv:2303.10226v1`, lines 330–431):

1. **Definition 6 & canonical instantiation** (`mppsProcess`, `IsMPPSProcess`,
   `canonicalMPPSMeasure`, `isMPPSProcess_canonical`, `isMPPSProcess_canonical_benchmark`):
   randomly rate-scaled and deterministically time-changed homogeneous Poisson counting processes
   `N(t) = N₁(ξ λ(t))` with `ξ ∼ Stacy(α, β; c)` independent of a unit-rate homogeneous Poisson
   process `N₁`, together with a concrete realization on `ℝ × (ℕ → ℝ)` and right-continuous
   quantization disintegration of finite-grid increments given `ξ`.
2. **Marginal time intersections & scaling** (Theorem 3(a), Section 3 Note 2, Post-Proof Note 1):
   `N(t) ∼ MPStacy(α, β / λ(t), c)` for `t > 0`, Negative Binomial / Pólya time intersections at
   `c = 1`, and single-time distributional equivalence `N₁(ξ λ(t)) =ᵈ N₁(ξ*(t))` for
   `ξ*(t) ∼ Stacy(α, β / λ(t); c)`.
3. **Moments, variance, PGF, and factorial moments** (Theorem 3(b), 3(c), 3(f), Post-Proof Note 2):
   mean, repaired variance formula, probability generating function and Laplace-mixture identity on
   `[-1, 1]`, and falling factorial moments.
4. **Posterior mixing laws, mean-square regression, and finite-dimensional distributions**
   (Theorem 3(d), 3(e), 3(g), 3(h)): regular conditional distribution `ξ | N(t) = n` via
   `mpStacyPosteriorKernel`, posterior expectation and `condExp` regression, and joint $O_{PS}$ and
   $M_{PS}$ laws of finite-dimensional time intersections and additive increments.

## Main declarations

* `Papers.arxiv_2303_10226.mppsProcess`, `Papers.arxiv_2303_10226.IsMPPSProcess`,
  `Papers.arxiv_2303_10226.canonicalMPPSMeasure`,
  `Papers.arxiv_2303_10226.isMPPSProcess_canonical`
* `Papers.arxiv_2303_10226.hasCondDistrib_mpps_increments`,
  `Papers.arxiv_2303_10226.hasCondDistrib_mppsProcess_clampedScaledPoissonKernel`
* `Papers.arxiv_2303_10226.hasLaw_mppsProcess`, `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_one_eq_negativeBinomialMeasure`,
  `Papers.arxiv_2303_10226.identDistrib_mppsProcess_scale`
* `Papers.arxiv_2303_10226.IsMPPSProcess.integral_natCast`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.variance_natCast`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.integral_pow`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.integral_descFactorial`
* `Papers.arxiv_2303_10226.hasCondDistrib_mppsProcess_posterior`,
  `Papers.arxiv_2303_10226.condDistrib_mppsProcess_eq_posterior`,
  `Papers.arxiv_2303_10226.condExp_mixing_mppsProcess`
* `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_grid_nat`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_grid`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_increments_nat`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_increments`

## Source correspondence

* `arXiv_2023.tex`, Section 3 (lines 330–431):
  - `\label{Def:6}` (line 330) and Note 2 (lines 347–349)
  - Theorem 3 items (a)–(h) (lines 371–389) and Post-Proof Notes 1–2 (lines 426–431).

## Formalization notes

* **Theorem 3(b) variance factors** (line 377): in the displayed formula for $\mathbb{D}N(t)$, the
  second and third parenthesized terms omit the dimensionless time-scale ratios $\lambda(t)/\beta$
  and $\lambda(t)$ respectively (at $\alpha = 1, \beta = 1/4, c = 1, \lambda(t) = t, t = 1$, the
  printed expression evaluates to $-4 < 0$, whereas $\mathbb{D}N(1) = 20$; see
  `erratum_theorem3b_literal_variance_neg` and `erratum_theorem3b_variance_ne_literal`).
* **Theorem 3(c) & Post-Proof Note 2 PGF domain** (lines 379, 430): the stated condition $z < 1$
  includes $z < -1$, where $\mathbb{E}[z^{N(t)}]$ fails to converge absolutely in general (for
  $\alpha = \beta = c = 1, \lambda(t) = t, t = 1, z = -3$, $z^{N(1)}$ is not integrable; see
  `erratum_theorem3c_pgf_not_integrable_neg_three`). The identity holds unconditionally for all
  $z \in [-1, 1]$.
* **Theorem 3(g, h) strict grid positivity** (lines 386–389): Definitions 7 and 8 require strict
  inequalities $0 < \lambda_1 < \dots < \lambda_n$, so $0 \le t_1 \le \dots \le t_n$ must be
  strengthened to $0 < t_1 < \dots < t_n$ for membership in $O_{PS}$ and $M_{PS}$ (at $t_1 = 0$,
  $\lambda(t_1) = 0$ lies outside the parameter domain and the Krätzel factor can diverge; see
  `erratum_theorem3gh_zero_time_not_orderedPoissonStacy`). Relaxed-monotonicity PMF formulas for
  $0 \le t_1 \le \dots \le t_n$ with $0 < t_n$ are also provided.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_10226

open ProbabilityTheory

/-! ### 1. Definition 6, Canonical Realization, and Master Disintegration Bridge -/

/-- Time-changed and randomly rate-scaled counting process `N(t)(ω) = N₁((ξ(ω) * lam(t))₊)(ω)`
(`\label{Def:6}`). -/
def mppsProcess {Ω : Type*} (N₁ : ℝ≥0 → Ω → ℕ) (ξ : Ω → ℝ) (lam : ℝ → ℝ)
    (t : ℝ) (ω : Ω) : ℕ :=
  N₁ (ξ ω * lam t).toNNReal ω

theorem mppsProcess_def {Ω : Type*} (N₁ : ℝ≥0 → Ω → ℕ) (ξ : Ω → ℝ) (lam : ℝ → ℝ)
    (t : ℝ) (ω : Ω) :
    mppsProcess N₁ ξ lam t ω = N₁ (ξ ω * lam t).toNNReal ω := by rfl

@[simp, grind =]
theorem mppsProcess_apply {Ω : Type*} (N₁ : ℝ≥0 → Ω → ℕ) (ξ : Ω → ℝ) (lam : ℝ → ℝ)
    (t : ℝ) (ω : Ω) :
    mppsProcess N₁ ξ lam t ω = N₁ (ξ ω * lam t).toNNReal ω := by rfl

/-- Predicate `N ∈ MPPS(α, β, c, lam)` under `P` (`\label{Def:6}`, line 330): `0 < α`, `0 < β`,
`c ≠ 0`, `IsTimeChangeFunction lam`, and there exist a unit-rate homogeneous Poisson process `N₁`
and an independent `Stacy(α, β; c)` random variable `ξ` such that `N t =ᵐ[P] mppsProcess N₁ ξ lam t`
for all `t ≥ 0`. -/
def IsMPPSProcess {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ → Ω → ℕ) (α β c : ℝ) (lam : ℝ → ℝ) (P : Measure Ω) : Prop :=
  0 < α ∧ 0 < β ∧ c ≠ 0 ∧ IsTimeChangeFunction lam ∧
    ∃ (N₁ : ℝ≥0 → Ω → ℕ) (ξ : Ω → ℝ),
      IsHomogeneousPoissonProcess N₁ 1 P ∧
      HasLaw ξ (stacyMeasure α β c) P ∧
      IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P ∧
      ∀ t ≥ 0, N t =ᵐ[P] mppsProcess N₁ ξ lam t

@[grind =]
theorem isMPPSProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω} :
    IsMPPSProcess N α β c lam P ↔
      0 < α ∧ 0 < β ∧ c ≠ 0 ∧ IsTimeChangeFunction lam ∧
        ∃ (N₁ : ℝ≥0 → Ω → ℕ) (ξ : Ω → ℝ),
          IsHomogeneousPoissonProcess N₁ 1 P ∧
          HasLaw ξ (stacyMeasure α β c) P ∧
          IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P ∧
          ∀ t ≥ 0, N t =ᵐ[P] mppsProcess N₁ ξ lam t := by rfl

/-- Direct constructor for `IsMPPSProcess` on `mppsProcess N₁ ξ lam`. -/
theorem isMPPSProcess_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) :
    IsMPPSProcess (mppsProcess N₁ ξ lam) α β c lam P :=
  ⟨hα, hβ, hc, hlam, N₁, ξ, hN₁, hξ, hind, fun _ _ ↦ EventuallyEq.rfl⟩

/-- The underlying measure of an MPPS process is a probability measure. -/
theorem IsMPPSProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) : IsProbabilityMeasure P := by
  obtain ⟨_, _, _, _, _, _, hN₁, _, _, _⟩ := isMPPSProcess_iff.mp h
  exact hN₁.isProbabilityMeasure

/-- Canonical sample space `ℝ × (ℕ → ℝ)` carrying a Stacy rate coordinate and unit-rate exponential
inter-arrival coordinates. -/
abbrev canonicalMPPSSpace : Type := ℝ × (ℕ → ℝ)

/-- Product probability measure `stacyMeasure α β c ⊗ (expMeasure 1)^ℕ` on `canonicalMPPSSpace`. -/
def canonicalMPPSMeasure (α β c : ℝ) : Measure canonicalMPPSSpace :=
  (stacyMeasure α β c).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)

/-- Mixing rate coordinate on `canonicalMPPSSpace`. -/
def canonicalMPPSMixing (p : canonicalMPPSSpace) : ℝ := p.1

/-- Unit-rate renewal Poisson process on `canonicalMPPSSpace`. -/
def canonicalUnitPoissonProcess (t : ℝ≥0) (p : canonicalMPPSSpace) : ℕ :=
  TauCeti.Probability.renewalCountNat (fun k (d : ℕ → ℝ) ↦ (d k).toNNReal) t p.2

/-- For valid parameters, `canonicalMPPSMeasure α β c` is a probability measure. -/
theorem isProbabilityMeasure_canonicalMPPSMeasure {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    IsProbabilityMeasure (canonicalMPPSMeasure α β c) := by
  unfold canonicalMPPSMeasure
  have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  infer_instance

/-- `canonicalUnitPoissonProcess` is a unit-rate homogeneous Poisson process under
`canonicalMPPSMeasure α β c`. -/
theorem isHomogeneousPoissonProcess_canonicalUnitPoissonProcess {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    IsHomogeneousPoissonProcess canonicalUnitPoissonProcess 1 (canonicalMPPSMeasure α β c) := by
  have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (canonicalMPPSMeasure α β c) :=
    isProbabilityMeasure_canonicalMPPSMeasure hα hβ hc
  let E (k : ℕ) (p : canonicalMPPSSpace) : ℝ≥0 := (p.2 k).toNNReal
  have hE_meas (k : ℕ) : Measurable (E k) :=
    measurable_real_toNNReal.comp ((measurable_pi_apply k).comp measurable_snd)
  have hsnd : MeasurePreserving Prod.snd (canonicalMPPSMeasure α β c)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    MeasureTheory.measurePreserving_snd
  have hindep_base : iIndepFun (fun k (d : ℕ → ℝ) ↦ (d k).toNNReal)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1)
      (X := fun _ (y : ℝ) ↦ y.toNNReal) (fun _ ↦ measurable_real_toNNReal)
  have hindep : iIndepFun E (canonicalMPPSMeasure α β c) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hE_meas]
    let toNNSeq : (ℕ → ℝ) → (ℕ → ℝ≥0) := fun d k ↦ (d k).toNNReal
    have htoNN_meas : Measurable toNNSeq :=
      measurable_pi_iff.mpr fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)
    have hpi_map : (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map toNNSeq =
        Measure.infinitePi fun i ↦ Measure.map (E i) (canonicalMPPSMeasure α β c) := by
      have hmap : (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map toNNSeq =
          Measure.infinitePi fun k : ℕ ↦ (expMeasure 1).map Real.toNNReal :=
        Measure.infinitePi_map_pi (fun _ : ℕ ↦ expMeasure 1) (fun _ ↦ measurable_real_toNNReal)
      rw [hmap]
      refine congrArg Measure.infinitePi (funext fun k ↦ ?_)
      have hev : (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (Function.eval k) =
          expMeasure 1 :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).map_eq
      rw [← hev, ← hsnd.map_eq,
        Measure.map_map measurable_real_toNNReal (measurable_pi_apply k),
        Measure.map_map (measurable_real_toNNReal.comp (measurable_pi_apply k)) measurable_snd]
      rfl
    rw [show (fun (p : canonicalMPPSSpace) (k : ℕ) ↦ E k p) = toNNSeq ∘ Prod.snd from rfl,
      ← Measure.map_map htoNN_meas measurable_snd, hsnd.map_eq, hpi_map]
  have hlaw (k : ℕ) : HasLaw (fun p ↦ (E k p : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ))
      (canonicalMPPSMeasure α β c) := by
    rw [NNReal.coe_one]
    have heval : HasLaw (fun d : ℕ → ℝ ↦ d k) (expMeasure 1)
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).hasLaw
    have hp : HasLaw (fun p : canonicalMPPSSpace ↦ p.2 k) (expMeasure 1)
        (canonicalMPPSMeasure α β c) := heval.comp hsnd.hasLaw
    exact hp.congr ((TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hp).mono fun p hp_pos ↦
      Real.coe_toNNReal (p.2 k) hp_pos.le)
  have heq : canonicalUnitPoissonProcess = TauCeti.Probability.renewalCountNat E := by
    ext t p
    exact (TauCeti.Probability.renewalCountNat_comp
      (fun k (d : ℕ → ℝ) ↦ (d k).toNNReal) Prod.snd t p).symm
  rw [heq]
  exact isHomogeneousPoissonProcess_renewalCountNat hE_meas hindep hlaw

/-- Canonical intended-domain instantiation of `IsMPPSProcess` for any `0 < α`, `0 < β`, `c ≠ 0`,
and `IsTimeChangeFunction lam`. -/
theorem isMPPSProcess_canonical {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam) :
    IsMPPSProcess (mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing lam)
      α β c lam (canonicalMPPSMeasure α β c) := by
  have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (canonicalMPPSMeasure α β c) :=
    isProbabilityMeasure_canonicalMPPSMeasure hα hβ hc
  have hN₁ := isHomogeneousPoissonProcess_canonicalUnitPoissonProcess hα hβ hc
  have hfst : MeasurePreserving Prod.fst (canonicalMPPSMeasure α β c) (stacyMeasure α β c) :=
    MeasureTheory.measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (canonicalMPPSMeasure α β c)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := MeasureTheory.measurePreserving_snd
  have hξ : HasLaw canonicalMPPSMixing (stacyMeasure α β c) (canonicalMPPSMeasure α β c) :=
    hfst.hasLaw
  have hind_coord : IndepFun (Prod.fst : canonicalMPPSSpace → ℝ) Prod.snd
      (canonicalMPPSMeasure α β c) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hfst.map_eq, hsnd.map_eq]
    exact Measure.map_id
  have hpath_meas : Measurable (fun (d : ℕ → ℝ) (s : ℝ≥0) ↦
      TauCeti.Probability.renewalCountNat (fun k e ↦ (e k).toNNReal) s d) :=
    measurable_pi_iff.mpr fun s ↦ TauCeti.Probability.measurable_renewalCountNat
      (fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)) s
  have hind : IndepFun (fun p (s : ℝ≥0) ↦ canonicalUnitPoissonProcess s p)
      canonicalMPPSMixing (canonicalMPPSMeasure α β c) :=
    hind_coord.symm.comp hpath_meas measurable_id
  exact isMPPSProcess_mppsProcess hα hβ hc hlam hN₁ hξ hind

/-- Concrete benchmark instantiation of `IsMPPSProcess` at `α = 1 / 2`, `β = 2`, `c = 1 / 2`,
and `lam t = t ^ 2` (matching Figure 7 on line 342 of `arXiv:2303.10226`). -/
theorem isMPPSProcess_canonical_benchmark :
    IsMPPSProcess
      (mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing (fun t : ℝ ↦ t ^ 2))
      (1 / 2) 2 (1 / 2) (fun t : ℝ ↦ t ^ 2) (canonicalMPPSMeasure (1 / 2) 2 (1 / 2)) :=
  isMPPSProcess_canonical (by norm_num) (by norm_num) (by norm_num) isTimeChangeFunction_sq

/-- Multivariate Poisson product Markov kernel `x ↦ ⊗ᵢ Pois((x * dᵢ)₊)` on `Fin n → ℕ`. -/
def incrementProductKernel {n : ℕ} (d : Fin n → ℝ) : Kernel ℝ (Fin n → ℕ) where
  toFun x := Measure.pi fun i : Fin n ↦ poissonMeasure (x * d i).toNNReal
  measurable' := by
    let ν (i : Fin n) (x : ℝ) : ProbabilityMeasure ℕ :=
      ⟨poissonMeasure (x * d i).toNNReal, inferInstance⟩
    exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν fun i ↦
      (TauCeti.Probability.measurable_poissonMeasure.comp
        (measurable_real_toNNReal.comp (measurable_id.mul_const (d i)))).subtype_mk

theorem incrementProductKernel_apply {n : ℕ} (d : Fin n → ℝ) (x : ℝ) :
    incrementProductKernel d x =
      Measure.pi fun i : Fin n ↦ poissonMeasure (x * d i).toNNReal := by rfl

instance instIsMarkovKernelIncrementProductKernel {n : ℕ} (d : Fin n → ℝ) :
    IsMarkovKernel (incrementProductKernel d) :=
  ⟨fun x ↦ by rw [incrementProductKernel_apply]; infer_instance⟩

private lemma continuousOn_incrementProductKernel_singleton {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (m : Fin n → ℕ) :
    ContinuousOn (fun x : ℝ ↦ incrementProductKernel d x {m}) (Ici 0) := by
  have heq : EqOn (fun x : ℝ ↦ incrementProductKernel d x {m})
      (fun x : ℝ ↦ ENNReal.ofReal
        (∏ i : Fin n, Real.exp (-(x * d i)) * (x * d i) ^ m i / (m i).factorial)) (Ici 0) := by
    intro x (hx : 0 ≤ x)
    dsimp only
    rw [incrementProductKernel_apply,
      show ({m} : Set (Fin n → ℕ)) = Set.univ.pi (fun i ↦ {m i}) by ext v; simp [funext_iff],
      Measure.pi_pi]
    have hfac (i : Fin n) : poissonMeasure (x * d i).toNNReal {m i} =
        ENNReal.ofReal (Real.exp (-(x * d i)) * (x * d i) ^ m i / (m i).factorial) := by
      rw [poissonMeasure_singleton, Real.coe_toNNReal _ (mul_nonneg hx (hd i))]
    simp_rw [hfac, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ div_nonneg
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg hx (hd i)) _))
      (Nat.cast_nonneg _)]
  refine ContinuousOn.congr (Continuous.continuousOn (ENNReal.continuous_ofReal.comp ?_)) heq
  clear heq
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).mul
      ((continuous_id.mul continuous_const).pow (m i))).div_const _).mul ih

/-- **Master Conditional Increment Law**: for a unit-rate homogeneous Poisson process `N₁`
independent of an almost-surely positive variable `ξ` and any monotone nonnegative grid
`u : Fin (n + 1) → ℝ`, the randomly scaled increments
`i ↦ N₁ (ξ ω * u i.succ).toNNReal ω - N₁ (ξ ω * u i.castSucc).toNNReal ω` have conditional
distribution `incrementProductKernel (fun i ↦ u i.succ - u i.castSucc)` given `ξ`. -/
theorem hasCondDistrib_mpps_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    (hξ : AEMeasurable ξ P) (hξ_pos : ∀ᵐ ω ∂P, 0 < ξ ω)
    (hu0 : 0 ≤ u 0) (hu : Monotone u) :
    HasCondDistrib
      (fun ω (i : Fin n) ↦ N₁ (ξ ω * u i.succ).toNNReal ω - N₁ (ξ ω * u i.castSucc).toNNReal ω)
      ξ (incrementProductKernel (fun i ↦ u i.succ - u i.castSucc)) P := by
  have : IsProbabilityMeasure P := hN₁.isProbabilityMeasure
  let ξ' : Ω → ℝ := hξ.mk ξ
  have hξ'_meas : Measurable ξ' := hξ.measurable_mk
  have hξ_eq : ξ =ᵐ[P] ξ' := hξ.ae_eq_mk
  have hind' : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ' P := hind.congr .rfl hξ_eq
  have hξ'_pos : ∀ᵐ ω ∂P, 0 < ξ' ω := hξ_pos.congr (hξ_eq.mono fun _ h ↦ by rw [h])
  have hu_nn (j : Fin (n + 1)) : 0 ≤ u j := hu0.trans (hu (Fin.zero_le j))
  let d : Fin n → ℝ := fun i ↦ u i.succ - u i.castSucc
  have hd_nn (i : Fin n) : 0 ≤ d i := sub_nonneg.mpr (hu i.castSucc_le_succ)
  let Y : Ω → (Fin n → ℕ) :=
    fun ω i ↦ N₁ (ξ' ω * u i.succ).toNNReal ω - N₁ (ξ' ω * u i.castSucc).toNNReal ω
  have hY_meas : Measurable Y := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hm (c : ℝ) : Measurable (fun ω ↦ N₁ (ξ' ω * c).toNNReal ω) :=
      hN₁.measurable_uncurry.comp
        ((measurable_real_toNNReal.comp (hξ'_meas.mul_const c)).prodMk measurable_id)
    exact (hm (u i.succ)).sub (hm (u i.castSucc))
  suffices hmain : HasCondDistrib Y ξ' (incrementProductKernel d) P by
    have hmap_ξ : P.map ξ = P.map ξ' := Measure.map_congr hξ_eq
    refine ⟨hξ.prodMk (hY_meas.aemeasurable.congr
      (hξ_eq.symm.mono fun _ hω ↦ funext fun i ↦ by dsimp only [Y]; rw [hω])), ?_⟩
    rw [hmap_ξ, ← hmain.map_eq]
    exact Measure.map_congr (hξ_eq.mono fun _ hω ↦ Prod.ext hω (funext fun i ↦ by
      dsimp only [Y]; rw [hω]))
  have : IsProbabilityMeasure (P.map ξ') :=
    (Measure.isProbabilityMeasure_map_iff hξ'_meas.aemeasurable).mpr inferInstance
  refine ⟨(hξ'_meas.prodMk hY_meas).aemeasurable, ?_⟩
  apply MeasurableEquiv.prodComm.measurableEmbedding.map_injective
  change (P.map (fun ω ↦ (ξ' ω, Y ω))).map Prod.swap =
    (P.map ξ' ⊗ₘ incrementProductKernel d).map Prod.swap
  rw [Measure.map_map measurable_swap (hξ'_meas.prodMk hY_meas),
    measure_eq_iff_singleton_prod_eq]
  intro m A hA
  rw [Measure.map_apply (measurable_swap.comp (hξ'_meas.prodMk hY_meas))
      ((measurableSet_singleton m).prod hA),
    Measure.map_apply measurable_swap ((measurableSet_singleton m).prod hA),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hA (measurableSet_singleton m),
    setLIntegral_map hA (Kernel.measurable_coe _ (measurableSet_singleton m)) hξ'_meas]
  change P {ω | Y ω = m ∧ ξ' ω ∈ A} = _
  let q (r k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) / ((r : ℝ) + 1)
  let step (r : ℕ) (x : ℝ) : ℝ := q r ⌊x * ((r : ℝ) + 1)⌋₊
  let Y_step (r : ℕ) (ω : Ω) (i : Fin n) : ℕ :=
    N₁ (step r (ξ' ω) * u i.succ).toNNReal ω - N₁ (step r (ξ' ω) * u i.castSucc).toNNReal ω
  have hstep_meas (r : ℕ) : Measurable (step r) :=
    (measurable_of_countable (q r)).comp ((measurable_id.mul_const ((r : ℝ) + 1)).nat_floor)
  have hY_step_meas (r : ℕ) : Measurable (Y_step r) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hm (c : ℝ) : Measurable (fun ω ↦ N₁ (step r (ξ' ω) * c).toNNReal ω) :=
      hN₁.measurable_uncurry.comp
        ((measurable_real_toNNReal.comp (((hstep_meas r).comp hξ'_meas).mul_const c)).prodMk
          measurable_id)
    exact (hm (u i.succ)).sub (hm (u i.castSucc))
  have hquant_eq (r : ℕ) :
      P {ω | Y_step r ω = m ∧ ξ' ω ∈ A} =
        ∫⁻ ω in ξ' ⁻¹' A, incrementProductKernel d (step r (ξ' ω)) {m} ∂P := by
    let B (k : ℕ) : Set Ω :=
      {ω | ξ' ω ∈ A ∧ 0 < ξ' ω ∧ ⌊ξ' ω * ((r : ℝ) + 1)⌋₊ = k}
    have hB_meas (k : ℕ) : MeasurableSet (B k) :=
      (hξ'_meas hA).inter ((measurableSet_lt measurable_const hξ'_meas).inter
        ((hξ'_meas.mul_const ((r : ℝ) + 1)).nat_floor (measurableSet_singleton k)))
    have hB_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) := fun k₁ k₂ hne ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.2.symm.trans h₂.2.2)
    have hunion_A : (⋃ k : ℕ, B k) =ᵐ[P] (ξ' ⁻¹' A) := by
      filter_upwards [hξ'_pos] with ω hpos
      refine ⟨fun hU ↦ ?_, fun hAω ↦ ?_⟩
      · obtain ⟨_, hk⟩ := mem_iUnion.mp hU
        exact hk.1
      · exact mem_iUnion.mpr ⟨_, hAω, hpos, rfl⟩
    have hlhs_split : P {ω | Y_step r ω = m ∧ ξ' ω ∈ A} =
        ∑' k : ℕ, P (B k ∩ {ω | Y_step r ω = m}) := by
      have hU_eq : (⋃ k : ℕ, B k ∩ {ω | Y_step r ω = m}) =
          (⋃ k : ℕ, B k) ∩ {ω | Y_step r ω = m} := (Set.iUnion_inter _ _).symm
      have hmeas_sum : ∑' k : ℕ, P (B k ∩ {ω | Y_step r ω = m}) =
          P (⋃ k : ℕ, B k ∩ {ω | Y_step r ω = m}) :=
        (measure_iUnion (fun k₁ k₂ hne ↦ (hB_disj hne).mono inter_subset_left inter_subset_left)
          (fun k ↦ (hB_meas k).inter (hY_step_meas r (measurableSet_singleton m)))).symm
      rw [hmeas_sum, hU_eq]
      refine measure_congr ?_
      filter_upwards [hunion_A] with ω hω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage] at hω ⊢
      rw [hω, and_comm]
    have hrhs_split : (∫⁻ ω in ξ' ⁻¹' A, incrementProductKernel d (step r (ξ' ω)) {m} ∂P) =
        ∑' k : ℕ, ∫⁻ ω in B k, incrementProductKernel d (step r (ξ' ω)) {m} ∂P := by
      have hsub := setLIntegral_congr (μ := P)
        (f := fun ω ↦ incrementProductKernel d (step r (ξ' ω)) {m}) hunion_A
      rw [← hsub]
      exact lintegral_iUnion hB_meas hB_disj (fun ω ↦ incrementProductKernel d (step r (ξ' ω)) {m})
    rw [hlhs_split, hrhs_split]
    refine tsum_congr fun k ↦ ?_
    let Y_det (ω : Ω) (i : Fin n) : ℕ :=
      N₁ (q r k * u i.succ).toNNReal ω - N₁ (q r k * u i.castSucc).toNNReal ω
    have hdet_eq : B k ∩ {ω | Y_step r ω = m} = B k ∩ {ω | Y_det ω = m} := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
      intro hB; simp only [Y_step, Y_det, step, hB.2.2]
    have hproj_meas : Measurable (fun (path : ℝ≥0 → ℕ) (i : Fin n) ↦
        path (q r k * u i.succ).toNNReal - path (q r k * u i.castSucc).toNNReal) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hB_set : MeasurableSet {x : ℝ | x ∈ A ∧ 0 < x ∧ ⌊x * ((r : ℝ) + 1)⌋₊ = k} :=
      hA.inter (measurableSet_Ioi.inter
        ((measurable_id.mul_const ((r : ℝ) + 1)).nat_floor (measurableSet_singleton k)))
    have hind_det : IndepFun Y_det ξ' P := hind'.comp hproj_meas measurable_id
    have hY_det_meas : Measurable Y_det := hproj_meas.comp (measurable_pi_iff.mpr hN₁.measurable)
    have hlaw_det : P.map Y_det = incrementProductKernel d (q r k) := by
      have hqr : 0 < q r k := by positivity
      have hu_grid : Monotone (fun j : Fin (n + 1) ↦ (q r k * u j).toNNReal) :=
        fun a b hab ↦ Real.toNNReal_mono (mul_le_mul_of_nonneg_left (hu hab) hqr.le)
      rw [(hN₁.hasLaw_increments hu_grid).map_eq, incrementProductKernel_apply]
      refine congrArg Measure.pi (funext fun i ↦ ?_)
      congr 1; rw [one_mul]; apply NNReal.eq
      rw [NNReal.coe_sub (hu_grid i.castSucc_le_succ),
        Real.coe_toNNReal _ (mul_nonneg hqr.le (hu_nn _)),
        Real.coe_toNNReal _ (mul_nonneg hqr.le (hu_nn _)),
        Real.coe_toNNReal _ (mul_nonneg hqr.le (hd_nn i)), mul_sub]
    have hind_inter : P (B k ∩ {ω | Y_det ω = m}) = P (B k) * (P.map Y_det) {m} := by
      rw [inter_comm, show B k = ξ' ⁻¹' {x | x ∈ A ∧ 0 < x ∧ ⌊x * ((r : ℝ) + 1)⌋₊ = k} from rfl,
        show {ω | Y_det ω = m} = Y_det ⁻¹' {m} from rfl,
        indepFun_iff_measure_inter_preimage_eq_mul.mp hind_det _ _
          (measurableSet_singleton m) hB_set,
        ← Measure.map_apply hY_det_meas (measurableSet_singleton m), mul_comm]
    rw [hdet_eq, hind_inter, hlaw_det]
    have hconst_on : ∀ ω ∈ B k,
        incrementProductKernel d (step r (ξ' ω)) {m} = incrementProductKernel d (q r k) {m} :=
      fun ω hω ↦ by simp only [step, hω.2.2]
    rw [setLIntegral_congr_fun (hB_meas k) hconst_on, setLIntegral_const, mul_comm]
  have hstep_tendsto {x : ℝ} (hx : 0 < x) :
      Tendsto (fun r : ℕ ↦ step r x) atTop (𝓝[≥] x) := by
    have hle_s (r : ℕ) : x ≤ step r x := by
      refine (le_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)).mpr ?_
      have hlt := Nat.lt_floor_add_one (x * ((r : ℝ) + 1))
      exact_mod_cast hlt.le
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hle_s⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      hle_s fun r ↦ ?_
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hfl : (⌊x * ((r : ℝ) + 1)⌋₊ : ℝ) ≤ x * ((r : ℝ) + 1) := Nat.floor_le (by positivity)
    dsimp only [step, q]
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact (add_le_add_left (div_le_div_of_nonneg_right hfl hr_pos.le) _).trans_eq
      (by rw [mul_div_cancel_right₀ _ hr_pos.ne', one_div])
  have hlhs_lim : Tendsto (fun r : ℕ ↦ P {ω | Y_step r ω = m ∧ ξ' ω ∈ A}) atTop
      (𝓝 (P {(ω : Ω) | Y ω = m ∧ ξ' ω ∈ A})) := by
    let g (r : ℕ) (ω : Ω) : ℝ≥0∞ :=
      (Y_step r ⁻¹' {m} ∩ ξ' ⁻¹' A).indicator 1 ω
    let gLim (ω : Ω) : ℝ≥0∞ :=
      (Y ⁻¹' {m} ∩ ξ' ⁻¹' A).indicator 1 ω
    have hg_meas (r : ℕ) : Measurable (g r) :=
      measurable_const.indicator
        ((hY_step_meas r (measurableSet_singleton m)).inter (hξ'_meas hA))
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := P) (F := g) (f := gLim)
      (bound := fun _ : Ω ↦ (1 : ℝ≥0∞)) hg_meas
      (fun r ↦ Eventually.of_forall fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
      (by simp) ?_
    · have hg_eval (r : ℕ) : ∫⁻ ω, g r ω ∂P = P {ω | Y_step r ω = m ∧ ξ' ω ∈ A} := by
        dsimp only [g]
        rw [lintegral_indicator_one
          ((hY_step_meas r (measurableSet_singleton m)).inter (hξ'_meas hA))]
        rfl
      have hgLim_eval : ∫⁻ ω, gLim ω ∂P = P {ω | Y ω = m ∧ ξ' ω ∈ A} := by
        dsimp only [gLim]
        rw [lintegral_indicator_one ((hY_meas (measurableSet_singleton m)).inter (hξ'_meas hA))]
        rfl
      simpa only [hg_eval, hgLim_eval] using hlim
    · filter_upwards [hξ'_pos, hN₁.ae_continuousWithinAt] with ω hpos hrc
      have hev_coord (j : Fin (n + 1)) :
          ∀ᶠ r : ℕ in atTop,
            N₁ (step r (ξ' ω) * u j).toNNReal ω = N₁ (ξ' ω * u j).toNNReal ω := by
        have ht_j : Tendsto (fun r : ℕ ↦ (step r (ξ' ω) * u j).toNNReal) atTop
            (𝓝[≥] (ξ' ω * u j).toNNReal) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun r ↦ ?_⟩
          · exact continuous_real_toNNReal.continuousAt.tendsto.comp
              (((tendsto_nhdsWithin_iff.mp (hstep_tendsto hpos)).1).mul_const (u j))
          · exact Real.toNNReal_mono (mul_le_mul_of_nonneg_right
              (by
                refine (le_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)).mpr ?_
                exact_mod_cast (Nat.lt_floor_add_one (ξ' ω * ((r : ℝ) + 1))).le) (hu_nn j))
        exact ((hrc (ξ' ω * u j).toNNReal).tendsto.comp ht_j)
          ((isOpen_discrete {N₁ (ξ' ω * u j).toNNReal ω}).mem_nhds rfl)
      have hev_Y : ∀ᶠ r : ℕ in atTop, Y_step r ω = Y ω :=
        (eventually_all.mpr hev_coord).mono fun r hr ↦ funext fun i ↦ by
          dsimp only [Y_step, Y]; rw [hr, hr]
      exact tendsto_const_nhds.congr' (hev_Y.mono fun r hr ↦ by
        dsimp only [g, gLim]
        by_cases hmem : Y ω = m ∧ ξ' ω ∈ A
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa [hr] using hmem)]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by simpa [hr] using hmem)])
  have hrhs_lim : Tendsto
      (fun r : ℕ ↦ ∫⁻ ω in ξ' ⁻¹' A, incrementProductKernel d (step r (ξ' ω)) {m} ∂P) atTop
      (𝓝 (∫⁻ ω in ξ' ⁻¹' A, incrementProductKernel d (ξ' ω) {m} ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ≥0∞))
      (fun r ↦ (Kernel.measurable_coe _ (measurableSet_singleton m)).comp
        ((hstep_meas r).comp hξ'_meas))
      (fun _ ↦ Eventually.of_forall fun _ ↦ prob_le_one)
      (by simp [measure_ne_top]) ?_
    filter_upwards [ae_restrict_of_ae hξ'_pos] with ω hpos
    have hcont := (continuousOn_incrementProductKernel_singleton hd_nn m) (ξ' ω) hpos.le
    exact hcont.tendsto.comp
      (tendsto_nhdsWithin_mono_right (Ici_subset_Ici.mpr hpos.le) (hstep_tendsto hpos))
  exact tendsto_nhds_unique (hlhs_lim.congr hquant_eq) hrhs_lim

/-- Univariate conditional Poisson law at `0 ≤ lam t`: `mppsProcess N₁ ξ lam t` given `ξ` has
conditional distribution `clampedScaledPoissonKernel (lam t)`. -/
theorem hasCondDistrib_mppsProcess_clampedScaledPoissonKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {lam : ℝ → ℝ} {t : ℝ}
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    (hξ : AEMeasurable ξ P) (hξ_pos : ∀ᵐ ω ∂P, 0 < ξ ω)
    (hlam_nn : 0 ≤ lam t) :
    HasCondDistrib (mppsProcess N₁ ξ lam t) ξ (clampedScaledPoissonKernel (lam t)) P := by
  have : IsProbabilityMeasure P := hN₁.isProbabilityMeasure
  let u : Fin 2 → ℝ := ![0, lam t]
  have hu_mono : Monotone u := Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exact hlam_nn
  have h1 := (hasCondDistrib_mpps_increments hN₁ hind hξ hξ_pos (le_rfl : 0 ≤ u 0)
    hu_mono).comp_left (measurable_pi_apply (0 : Fin 1))
  have hker_ae : (incrementProductKernel (fun i : Fin 1 ↦ u i.succ - u i.castSucc)).map
      (fun v ↦ v 0) =ᵐ[P.map ξ] clampedScaledPoissonKernel (lam t) := by
    filter_upwards [(ae_map_iff hξ measurableSet_Ioi).mpr hξ_pos] with x hx
    rw [Kernel.map_apply _ (measurable_pi_apply 0), incrementProductKernel_apply,
      (measurePreserving_eval _ (0 : Fin 1)).map_eq, clampedScaledPoissonKernel_of_pos _ hx]
    simp [u]
  refine ⟨hξ.prodMk ?_, ?_⟩
  · exact h1.aemeasurable_snd.congr
      (hN₁.ae_zero.mono fun ω h0 ↦ by simp [u, h0])
  · rw [← Measure.compProd_congr hker_ae, ← h1.map_eq]
    exact Measure.map_congr (hN₁.ae_zero.mono fun ω h0 ↦ by simp [u, h0])

/-! ### 2. Theorem 3(a), Section 3 Note 2 (`c = 1`), and Post-Proof Note 1 -/

/-- At `t = 0`, `mppsProcess N₁ ξ lam 0 =ᵐ[P] 0` whenever `lam 0 = 0` and `N₁ 0 =ᵐ[P] 0`. -/
theorem mppsProcess_zero_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {lam : ℝ → ℝ}
    (h0 : ∀ᵐ ω ∂P, N₁ 0 ω = 0) (hlam0 : lam 0 = 0) :
    mppsProcess N₁ ξ lam 0 =ᵐ[P] 0 :=
  h0.mono fun _ hω ↦ by simp [hlam0, hω]

/-- At `t = 0`, any MPPS process vanishes almost surely. -/
theorem IsMPPSProcess.ae_zero {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) : ∀ᵐ ω ∂P, N 0 ω = 0 := by
  obtain ⟨_, _, _, hlam, N₁, ξ, hN₁, _, _, hae⟩ := isMPPSProcess_iff.mp h
  filter_upwards [hae 0 le_rfl, mppsProcess_zero_ae_eq_zero hN₁.ae_zero hlam.map_zero] with ω h1 h2
  exact h1.trans h2

/-- Reversed joint law `(mppsProcess N₁ ξ lam t, ξ)` under `P` for `0 < t`. -/
private lemma map_pair_mppsProcess_posterior {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) {t : ℝ} (ht : 0 < t) :
    AEMeasurable (mppsProcess N₁ ξ lam t) P ∧
      P.map (fun ω ↦ (mppsProcess N₁ ξ lam t ω, ξ ω)) =
        mpStacyMeasure α (β / lam t) c ⊗ₘ mpStacyPosteriorKernel α β c (lam t) := by
  have : IsProbabilityMeasure P := hN₁.isProbabilityMeasure
  have hlt : 0 < lam t := lam_pos_of_pos hlam ht
  have hcd := hasCondDistrib_mppsProcess_clampedScaledPoissonKernel hN₁ hind hξ.aemeasurable
    (ae_pos_of_hasLaw_stacyMeasure hξ) hlt.le
  refine ⟨hcd.aemeasurable_snd, ?_⟩
  calc P.map (fun ω ↦ (mppsProcess N₁ ξ lam t ω, ξ ω))
      = (P.map (fun ω ↦ (ξ ω, mppsProcess N₁ ξ lam t ω))).map Prod.swap := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hcd.aemeasurable]
        rfl
    _ = (stacyMeasure α β c ⊗ₘ clampedScaledPoissonKernel (lam t)).map Prod.swap := by
        rw [hcd.map_eq, hξ.map_eq]
    _ = mpStacyMeasure α (β / lam t) c ⊗ₘ mpStacyPosteriorKernel α β c (lam t) := by
        rw [stacyMeasure_def]
        exact map_swap_compProd_mpStacyPosteriorKernel hα hβ hc hlt

/-- **Theorem 3(a) (explicit `mppsProcess` form)**: for `0 < t`, `mppsProcess N₁ ξ lam t` has law
`mpStacyMeasure α (β / lam t) c`. -/
theorem hasLaw_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) {t : ℝ} (ht : 0 < t) :
    HasLaw (mppsProcess N₁ ξ lam t) (mpStacyMeasure α (β / lam t) c) P := by
  obtain ⟨hm, hjoint⟩ := map_pair_mppsProcess_posterior hα hβ hc hlam hN₁ hξ hind ht
  refine ⟨hm, ?_⟩
  have hfst := congrArg Measure.fst hjoint
  have : IsProbabilityMeasure (mpStacyMeasure α (β / lam t) c) :=
    isProbabilityMeasure_mpStacyMeasure hα (div_pos hβ (lam_pos_of_pos hlam ht)) hc
  rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (hm.prodMk hξ.aemeasurable), Measure.fst_compProd] at hfst
  exact hfst

/-- **Theorem 3(a) (`IsMPPSProcess` form, line 374)**: for `0 < t`, `N t` has law
`mpStacyMeasure α (β / lam t) c`. -/
theorem IsMPPSProcess.hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {t : ℝ} (ht : 0 < t) :
    HasLaw (N t) (mpStacyMeasure α (β / lam t) c) P := by
  obtain ⟨hα, hβ, hc, hlam, N₁, ξ, hN₁, hξ, hind, hae⟩ := isMPPSProcess_iff.mp h
  exact (hasLaw_mppsProcess hα hβ hc hlam hN₁ hξ hind ht).congr (hae t ht.le)

/-- Explicit Krätzel point-mass formula for `P(N(t) = n)` (`0 < t`, lines 397–400). -/
theorem IsMPPSProcess.probReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    P.real {ω | N t ω = n} =
      |c| * (lam t) ^ n / ((n.factorial : ℝ) * β ^ n * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - (n : ℝ)) (lam t / β) := by
  obtain ⟨hα, hβ, hc, hlam, _⟩ := isMPPSProcess_iff.mp h
  have hlt : 0 < lam t := lam_pos_of_pos hlam ht
  have hlaw := h.hasLaw ht
  rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ k = n) (measurableSet_singleton n),
    show {x : ℕ | x = n} = {n} by ext; simp, mpStacyMeasure_real_singleton,
    mpStacyPMFReal_of_valid hα (div_pos hβ hlt) hc n, one_div_div, div_pow]
  field_simp [hβ.ne', hlt.ne']

/-- **Section 3 Note 2 (`c = 1` Negative Binomial law, lines 347–349)**: when `c = 1` and `0 < t`,
`N t` has law `negativeBinomialMeasure α (β / (lam t + β))`. -/
theorem IsMPPSProcess.hasLaw_one_eq_negativeBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β 1 lam P) {t : ℝ} (ht : 0 < t) :
    HasLaw (N t) (TauCeti.Probability.negativeBinomialMeasure α (β / (lam t + β))) P := by
  obtain ⟨hα, hβ, _, hlam, _⟩ := isMPPSProcess_iff.mp h
  rw [← mpStacyMeasure_one_eq_negativeBinomialMeasure hα hβ (lam_pos_of_pos hlam ht)]
  exact h.hasLaw ht

/-- **Section 3 Note 2 (`c = 1` PMF formula, line 348)**. -/
theorem IsMPPSProcess.probReal_one_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β 1 lam P) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    P.real {ω | N t ω = n} =
      Real.Gamma ((n : ℝ) + α) / ((n.factorial : ℝ) * Real.Gamma α) *
        (lam t / (lam t + β)) ^ n * (β / (lam t + β)) ^ α := by
  obtain ⟨hα, hβ, _, hlam, _⟩ := isMPPSProcess_iff.mp h
  have hlaw := h.hasLaw ht
  rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ k = n) (measurableSet_singleton n),
    show {x : ℕ | x = n} = {n} by ext; simp, mpStacyMeasure_real_singleton,
    mpStacyPMFReal_one hα hβ (lam_pos_of_pos hlam ht) n]

/-- **Post-Proof Note 1 (lines 426–427)**: for `0 < t` and `ξ' ∼ Stacy(α, β / lam t; c)`
independent of a unit-rate homogeneous Poisson process `N₁'`, `N t` has the same distribution as
`ω ↦ N₁' (ξ' ω).toNNReal ω`. -/
theorem identDistrib_mppsProcess_scale
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {N₁' : ℝ≥0 → Ω' → ℕ} {ξ' : Ω' → ℝ}
    {α β c : ℝ} {lam : ℝ → ℝ}
    (h : IsMPPSProcess N α β c lam P) {t : ℝ} (ht : 0 < t)
    (hN₁' : IsHomogeneousPoissonProcess N₁' 1 Q)
    (hξ' : HasLaw ξ' (stacyMeasure α (β / lam t) c) Q)
    (hind' : IndepFun (fun ω (s : ℝ≥0) ↦ N₁' s ω) ξ' Q) :
    IdentDistrib (N t) (fun ω ↦ N₁' (ξ' ω).toNNReal ω) P Q := by
  obtain ⟨hα, hβ, hc, hlam, _⟩ := isMPPSProcess_iff.mp h
  have hlt : 0 < lam t := lam_pos_of_pos hlam ht
  have hrhs := hasLaw_mppsProcess hα (div_pos hβ hlt) hc isTimeChangeFunction_id
    hN₁' hξ' hind' one_pos
  rw [id_eq, div_one] at hrhs
  exact (h.hasLaw ht).identDistrib (hrhs.congr (ae_of_all _ fun ω ↦ by
    rw [mppsProcess_def, id_eq, mul_one]))

/-! ### 3. Theorem 3(b), 3(c), 3(f), and Post-Proof Note 2 (Moments, Variance, PGF) -/

private lemma prod_range_sub_eq_descFactorial (m k : ℕ) :
    (∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ))) = (m.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    by_cases hkm : k ≤ m
    · rw [Nat.cast_sub hkm]
    · have hlt : m < k := not_le.mp hkm
      rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, zero_mul,
        Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero]

private lemma integrable_pow_toNNReal_stacyMeasure {α b c : ℝ}
    (hα : 0 < α) (hb : 0 < b) (hc : c ≠ 0) {k : ℕ} (hk : -α < (k : ℝ) / c) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) ((stacyMeasure α b c).map Real.toNNReal) := by
  rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
  refine ((integrable_rpow_stacyMeasure_iff hα hb hc (k : ℝ)).mpr hk).congr ?_
  filter_upwards [ae_pos_stacyMeasure α b c] with y hy
  simp [Real.coe_toNNReal y hy.le, Real.rpow_natCast]

private lemma integral_pow_toNNReal_stacyMeasure {α b c : ℝ}
    (hα : 0 < α) (hb : 0 < b) (hc : c ≠ 0) {k : ℕ} (hk : -α < (k : ℝ) / c) :
    ∫ x, (x : ℝ) ^ k ∂((stacyMeasure α b c).map Real.toNNReal) =
      Real.Gamma (α + (k : ℝ) / c) / (b ^ k * Real.Gamma α) := by
  rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    ← Real.rpow_natCast b k, ← integral_rpow_stacyMeasure hα hb hc hk]
  refine integral_congr_ae ((ae_pos_stacyMeasure α b c).mono fun y hy ↦ ?_)
  dsimp only; rw [Real.coe_toNNReal y hy.le, ← Real.rpow_natCast]

/-- **Theorem 3(f) integrability**: for `-α < (k : ℝ) / c` and `0 ≤ t`, the `k`-th falling
factorial of `N t` is integrable under `P`. -/
theorem IsMPPSProcess.integrable_descFactorial {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {k : ℕ} (hk : -α < (k : ℝ) / c) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ ∏ j ∈ Finset.range k, ((N t ω : ℝ) - (j : ℝ))) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  simp_rw [prod_range_sub_eq_descFactorial]
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact (integrable_const ((0 : ℕ).descFactorial k : ℝ)).congr
      (h.ae_zero.mono fun _ h0 ↦ by dsimp only; rw [h0])
  · obtain ⟨hα, hβ, hc, hlam, _⟩ := isMPPSProcess_iff.mp h
    have hlt : 0 < lam t := lam_pos_of_pos hlam ht_pos
    have hlaw := h.hasLaw ht_pos
    rw [mpStacyMeasure_eq_mixedPoissonMeasure hα (div_pos hβ hlt) hc, ← stacyMeasure_def] at hlaw
    exact hlaw.integrable_fun_comp
      ((TauCeti.Probability.integrable_descFactorial_mixedPoissonMeasure_iff k).mpr
        (integrable_pow_toNNReal_stacyMeasure hα (div_pos hβ hlt) hc hk))

/-- **Theorem 3(f) closed-form falling factorial moment (line 385)**: for `-α < (k : ℝ) / c` and
`0 ≤ t`, `𝔼[N(t)(N(t)-1)⋯(N(t)-k+1)] = λ(t)^k * Γ(α + k / c) / (β^k * Γ(α))`. -/
theorem IsMPPSProcess.integral_descFactorial {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {k : ℕ} (hk : -α < (k : ℝ) / c) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (∏ j ∈ Finset.range k, ((N t ω : ℝ) - (j : ℝ))) ∂P) =
      (lam t) ^ k * Real.Gamma (α + (k : ℝ) / c) / (β ^ k * Real.Gamma α) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨hα, hβ, hc, hlam, _⟩ := isMPPSProcess_iff.mp h
  simp_rw [prod_range_sub_eq_descFactorial]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [integral_congr_ae (h.ae_zero.mono fun ω h0 ↦
        show ((N 0 ω).descFactorial k : ℝ) = ((0 : ℕ).descFactorial k : ℝ) by rw [h0]),
      integral_const, probReal_univ, one_smul, hlam.map_zero]
    rcases k with _ | k
    · simp [(Real.Gamma_pos_of_pos hα).ne']
    · rw [Nat.zero_descFactorial_succ, Nat.cast_zero, zero_pow (Nat.succ_ne_zero k)]
      simp
  · have hlt : 0 < lam t := lam_pos_of_pos hlam ht_pos
    have hlaw := h.hasLaw ht_pos
    rw [mpStacyMeasure_eq_mixedPoissonMeasure hα (div_pos hβ hlt) hc, ← stacyMeasure_def] at hlaw
    rw [show (fun ω ↦ ((N t ω).descFactorial k : ℝ)) =
        (fun m : ℕ ↦ (m.descFactorial k : ℝ)) ∘ N t from rfl,
      hlaw.integral_comp (f := fun m : ℕ ↦ (m.descFactorial k : ℝ))
        AEStronglyMeasurable.of_discrete,
      TauCeti.Probability.integral_descFactorial_mixedPoissonMeasure,
      integral_pow_toNNReal_stacyMeasure hα (div_pos hβ hlt) hc hk, div_pow]
    field_simp [hβ.ne', hlt.ne', (Real.Gamma_pos_of_pos hα).ne']

/-- **Theorem 3(f) mixing-moment form (line 385)**: for `-α < (k : ℝ) / c` and `0 ≤ t`,
`𝔼[∏_{j < k} (N(t) - j)] = λ(t)^k * 𝔼[ξ^k]`. -/
theorem integral_descFactorial_mppsProcess_eq_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    {k : ℕ} (hk : -α < (k : ℝ) / c) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (∏ j ∈ Finset.range k, ((mppsProcess N₁ ξ lam t ω : ℝ) - (j : ℝ))) ∂P) =
      (lam t) ^ k * ∫ ω, ξ ω ^ k ∂P := by
  have hmpps := isMPPSProcess_mppsProcess hα hβ hc hlam hN₁ hξ hind
  rw [hmpps.integral_descFactorial hk ht]
  have hmom := integral_rpow_of_hasLaw_stacyMeasure hα hβ hc hξ hk
  have hpow_eq : (fun ω ↦ ξ ω ^ (k : ℝ)) = fun ω ↦ ξ ω ^ k := funext fun _ ↦ Real.rpow_natCast _ k
  rw [hpow_eq, Real.rpow_natCast] at hmom
  rw [hmom, mul_div_assoc]

/-- **Theorem 3(b) mean integrability**: for `-1 / c < α` and `0 ≤ t`, `(N t : Ω → ℝ)` is
integrable. -/
theorem IsMPPSProcess.integrable_natCast {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) (hαc : -1 / c < α) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ (N t ω : ℝ)) P := by
  have hk : -α < ((1 : ℕ) : ℝ) / c := by rw [Nat.cast_one]; rw [neg_div] at hαc; linarith
  simpa using h.integrable_descFactorial hk ht

/-- **Theorem 3(b) mean formula (line 376)**: for `-1 / c < α` and `0 ≤ t`,
`𝔼[N(t)] = Γ(α + 1 / c) / (β * Γ(α)) * λ(t)`. -/
theorem IsMPPSProcess.integral_natCast {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) (hαc : -1 / c < α) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (N t ω : ℝ) ∂P) = Real.Gamma (α + 1 / c) / (β * Real.Gamma α) * lam t := by
  have hk : -α < ((1 : ℕ) : ℝ) / c := by rw [Nat.cast_one]; rw [neg_div] at hαc; linarith
  have h1 := h.integral_descFactorial hk ht
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero, Nat.cast_one,
    pow_one] at h1
  rw [h1]; ring

/-- Explicit `mppsProcess` mean formula (`-1 / c < α`, `0 ≤ t`). -/
theorem integral_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    (hαc : -1 / c < α) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (mppsProcess N₁ ξ lam t ω : ℝ) ∂P) =
      Real.Gamma (α + 1 / c) / (β * Real.Gamma α) * lam t :=
  (isMPPSProcess_mppsProcess hα hβ hc hlam hN₁ hξ hind).integral_natCast hαc ht

/-- **Theorem 3(b) repaired variance formula**: for `-min (1 / c) (2 / c) < α` and `0 ≤ t`,
`Var(N(t)) = λ(t) * (Γ(α + 1/c) / (β * Γ(α))) * (1 + (λ(t)/β) * (Γ(α + 2/c) / Γ(α + 1/c)) -
  (λ(t)/β) * (Γ(α + 1/c) / Γ(α)))`. -/
theorem IsMPPSProcess.variance_natCast {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) (hαc : -min (1 / c) (2 / c) < α)
    {t : ℝ} (ht : 0 ≤ t) :
    variance (fun ω ↦ (N t ω : ℝ)) P =
      lam t * (Real.Gamma (α + 1 / c) / (β * Real.Gamma α)) *
        (1 + (lam t / β) * (Real.Gamma (α + 2 / c) / Real.Gamma (α + 1 / c)) -
          (lam t / β) * (Real.Gamma (α + 1 / c) / Real.Gamma α)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨hα, hβ, hc, hlam, _⟩ := isMPPSProcess_iff.mp h
  have hmin : -α < min (1 / c) (2 / c) := by linarith
  obtain ⟨hk1, hk2⟩ := lt_min_iff.mp hmin
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : (fun ω ↦ (N 0 ω : ℝ)) =ᵐ[P] 0 :=
      h.ae_zero.mono fun _ hω ↦ by simp [hω]
    rw [variance_congr h0, variance_zero, hlam.map_zero, zero_mul, zero_mul]
  · have hlt : 0 < lam t := lam_pos_of_pos hlam ht_pos
    let ρ := (stacyMeasure α (β / lam t) c).map Real.toNNReal
    have : IsProbabilityMeasure (stacyMeasure α (β / lam t) c) :=
      isProbabilityMeasure_stacyMeasure hα (div_pos hβ hlt) hc
    have : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
    have hlaw := h.hasLaw ht_pos
    rw [mpStacyMeasure_eq_mixedPoissonMeasure hα (div_pos hβ hlt) hc, ← stacyMeasure_def] at hlaw
    have hmem2 : MemLp (fun x : ℝ≥0 ↦ (x : ℝ)) 2 ρ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr
        (integrable_pow_toNNReal_stacyMeasure hα (div_pos hβ hlt) hc (k := 2) (by simpa using hk2))
    have hvar_map : variance (fun ω ↦ (N t ω : ℝ)) P =
        variance (fun k : ℕ ↦ (k : ℝ)) (TauCeti.Probability.mixedPoissonMeasure ρ) := by
      rw [← hlaw.map_eq,
        variance_map (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aemeasurable
          hlaw.aemeasurable]
      rfl
    rw [hvar_map, TauCeti.Probability.variance_mixedPoissonMeasure ρ hmem2,
      variance_eq_sub hmem2]
    have hE1 := integral_pow_toNNReal_stacyMeasure hα (div_pos hβ hlt) hc (k := 1)
      (by simpa using hk1)
    have hE2 := integral_pow_toNNReal_stacyMeasure hα (div_pos hβ hlt) hc (k := 2)
      (by simpa using hk2)
    simp only [Nat.cast_one, pow_one] at hE1
    simp only [Nat.cast_ofNat, Pi.pow_apply] at hE2 ⊢
    rw [hE1, hE2]
    have hG1 : Real.Gamma (α + 1 / c) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG0 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    calc Real.Gamma (α + 1 / c) / (β / lam t * Real.Gamma α) +
          (Real.Gamma (α + 2 / c) / ((β / lam t) ^ 2 * Real.Gamma α) -
            (Real.Gamma (α + 1 / c) / (β / lam t * Real.Gamma α)) ^ 2)
        = lam t * (Real.Gamma (α + 1 / c) / (β * Real.Gamma α)) *
            (1 + (lam t / β) * (Real.Gamma (α + 2 / c) / Real.Gamma (α + 1 / c)) -
              (lam t / β) * (Real.Gamma (α + 1 / c) / Real.Gamma α)) := by
          rw [mul_sub, mul_add, mul_one,
            show lam t * (Real.Gamma (α + 1 / c) / (β * Real.Gamma α)) *
                (lam t / β * (Real.Gamma (α + 2 / c) / Real.Gamma (α + 1 / c))) =
              Real.Gamma (α + 2 / c) / ((β / lam t) ^ 2 * Real.Gamma α) by
              have hdiv : Real.Gamma (α + 1 / c) / Real.Gamma (α + 1 / c) = 1 := div_self hG1
              calc lam t * (Real.Gamma (α + 1 / c) / (β * Real.Gamma α)) *
                    (lam t / β * (Real.Gamma (α + 2 / c) / Real.Gamma (α + 1 / c)))
                  = (lam t * lam t) / (β * β) *
                      (Real.Gamma (α + 1 / c) / Real.Gamma (α + 1 / c)) *
                      (Real.Gamma (α + 2 / c) / Real.Gamma α) := by ring
                _ = (lam t * lam t) / (β * β) * 1 *
                      (Real.Gamma (α + 2 / c) / Real.Gamma α) := by rw [hdiv]
                _ = Real.Gamma (α + 2 / c) / ((β / lam t) ^ 2 * Real.Gamma α) := by
                      field_simp [hβ.ne', hlt.ne', hG0],
            show lam t * (Real.Gamma (α + 1 / c) / (β * Real.Gamma α)) *
                (lam t / β * (Real.Gamma (α + 1 / c) / Real.Gamma α)) =
              (Real.Gamma (α + 1 / c) / (β / lam t * Real.Gamma α)) ^ 2 by
              field_simp [hβ.ne', hlt.ne', hG0],
            show lam t * (Real.Gamma (α + 1 / c) / (β * Real.Gamma α)) =
              Real.Gamma (α + 1 / c) / (β / lam t * Real.Gamma α) by
              field_simp [hβ.ne', hlt.ne', hG0]]
          ring

/-- Explicit `mppsProcess` variance formula (`-min (1 / c) (2 / c) < α`, `0 ≤ t`). -/
theorem variance_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    (hαc : -min (1 / c) (2 / c) < α) {t : ℝ} (ht : 0 ≤ t) :
    variance (fun ω ↦ (mppsProcess N₁ ξ lam t ω : ℝ)) P =
      lam t * (Real.Gamma (α + 1 / c) / (β * Real.Gamma α)) *
        (1 + (lam t / β) * (Real.Gamma (α + 2 / c) / Real.Gamma (α + 1 / c)) -
          (lam t / β) * (Real.Gamma (α + 1 / c) / Real.Gamma α)) :=
  (isMPPSProcess_mppsProcess hα hβ hc hlam hN₁ hξ hind).variance_natCast hαc ht

private lemma integral_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    ∫ k : ℕ, z ^ k ∂poissonMeasure r = Real.exp (-(r : ℝ) * (1 - z)) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  have hterm : (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial * z ^ n) =
      fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (((r : ℝ) * z) ^ n / n.factorial) := by
    funext n; rw [mul_pow]; ring
  rw [hterm, tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * z)).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 1; ring

/-- **Theorem 3(c) PGF integrability on `[-1, 1]`**: for `z ∈ Set.Icc (-1 : ℝ) 1` and `0 ≤ t`,
`ω ↦ z ^ (N t ω)` is `P`-integrable. -/
theorem IsMPPSProcess.integrable_pow_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ z ^ (N t ω)) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hae_meas : AEMeasurable (N t) P := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact aemeasurable_const.congr (h.ae_zero.mono fun ω h0 ↦ h0.symm)
    · exact (h.hasLaw ht_pos).aemeasurable
  refine Integrable.of_bound ((measurable_of_countable (fun k : ℕ ↦ z ^ k)).comp_aemeasurable
    hae_meas).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg z) (abs_le.mpr ⟨hz.1, hz.2⟩)

/-- **Post-Proof Note 2 (repaired domain `z ∈ [-1, 1]`, lines 429–430)**: for `z ∈ [-1, 1]` and
`0 ≤ t`, `𝔼[z^{N(t)}] = 𝔼[exp (-ξ * λ(t) * (1 - z))]`. -/
theorem integral_pow_mppsProcess_eq_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, z ^ (mppsProcess N₁ ξ lam t ω) ∂P) =
      ∫ ω, Real.exp (-(ξ ω * lam t * (1 - z))) ∂P := by
  have : IsProbabilityMeasure P := hN₁.isProbabilityMeasure
  have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 := mppsProcess_zero_ae_eq_zero (ξ := ξ) hN₁.ae_zero hlam.map_zero
    rw [integral_congr_ae (h0.mono fun ω hω ↦ show z ^ mppsProcess N₁ ξ lam 0 ω = z ^ 0 by
      have : mppsProcess N₁ ξ lam 0 ω = 0 := hω
      rw [this])]
    simp [hlam.map_zero]
  · have hlt : 0 < lam t := lam_pos_of_pos hlam ht_pos
    have hcd := hasCondDistrib_mppsProcess_clampedScaledPoissonKernel hN₁ hind hξ.aemeasurable
      (ae_pos_of_hasLaw_stacyMeasure hξ) hlt.le
    have hjoint : P.map (fun ω ↦ (ξ ω, mppsProcess N₁ ξ lam t ω)) =
        stacyMeasure α β c ⊗ₘ clampedScaledPoissonKernel (lam t) := by
      rw [hcd.map_eq, hξ.map_eq]
    have hcomp_int : Integrable (fun p : ℝ × ℕ ↦ z ^ p.2)
        (stacyMeasure α β c ⊗ₘ clampedScaledPoissonKernel (lam t)) := by
      refine Integrable.of_bound ((measurable_of_countable fun k : ℕ ↦ z ^ k).comp
        measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg z) (abs_le.mpr ⟨hz.1, hz.2⟩)
    calc (∫ ω, z ^ (mppsProcess N₁ ξ lam t ω) ∂P)
        = ∫ p : ℝ × ℕ, z ^ p.2 ∂(P.map (fun ω ↦ (ξ ω, mppsProcess N₁ ξ lam t ω))) := by
          rw [integral_map hcd.aemeasurable
            ((hjoint ▸ hcomp_int : Integrable (fun p : ℝ × ℕ ↦ z ^ p.2)
              (P.map (fun ω ↦ (ξ ω, mppsProcess N₁ ξ lam t ω))))).1]
      _ = ∫ x, (∫ k, z ^ k ∂clampedScaledPoissonKernel (lam t) x) ∂(stacyMeasure α β c) := by
          rw [hjoint, Measure.integral_compProd hcomp_int]
      _ = ∫ x, Real.exp (-(x * lam t * (1 - z))) ∂(stacyMeasure α β c) := by
          refine integral_congr_ae ((ae_pos_stacyMeasure α β c).mono fun x hx ↦ ?_)
          dsimp only
          rw [clampedScaledPoissonKernel_of_pos _ hx, integral_pow_poissonMeasure,
            Real.coe_toNNReal _ (mul_pos hx hlt).le, neg_mul]
      _ = ∫ ω, Real.exp (-(ξ ω * lam t * (1 - z))) ∂P := by
          symm
          exact hξ.integral_comp (f := fun x : ℝ ↦ Real.exp (-(x * lam t * (1 - z))))
            (by fun_prop : Measurable _).aestronglyMeasurable

/-- **Theorem 3(c) PGF Krätzel formula (repaired domain `z ∈ [-1, 1]`, line 379)**: for
`z ∈ [-1, 1]` and `0 ≤ t`, `𝔼[z^{N(t)}] = |c| / Γ(α) * Z_{-c}^{-c * α}(λ(t) / β * (1 - z))`. -/
theorem IsMPPSProcess.integral_pow {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, z ^ (N t ω) ∂P) =
      |c| / Real.Gamma α * Real.kratzel (-c) (-c * α) (lam t / β * (1 - z)) := by
  obtain ⟨hα, hβ, hc, hlam, N₁, ξ, hN₁, hξ, hind, hae⟩ := isMPPSProcess_iff.mp h
  rw [integral_congr_ae ((hae t ht).mono fun ω hω ↦ show z ^ N t ω = z ^ mppsProcess N₁ ξ lam t ω by
      rw [hω]),
    integral_pow_mppsProcess_eq_laplace hα hβ hc hlam hN₁ hξ hind hz ht]
  have hs_nn : 0 ≤ lam t * (1 - z) := mul_nonneg (hlam.nonneg ht) (sub_nonneg.mpr hz.2)
  have hlap := integral_exp_neg_mul_of_hasLaw_stacyMeasure_of_nonneg hα hβ hc hξ hs_nn
  have hrew : (fun ω ↦ Real.exp (-(ξ ω * lam t * (1 - z)))) =
      fun ω ↦ Real.exp (-(lam t * (1 - z) * ξ ω)) := by
    funext ω; congr 1; ring
  rw [hrew, hlap, mul_div_right_comm]

/-! ### 4. Theorem 3(d), 3(e), 3(g), and 3(h) (Posteriors, Regression, Finite-Dimensional Laws) -/

/-- **Theorem 3(d) (`HasCondDistrib` posterior law, lines 380–381)**: for `0 < t`, `ξ` given
`mppsProcess N₁ ξ lam t` has conditional distribution `mpStacyPosteriorKernel α β c (lam t)`. -/
theorem hasCondDistrib_mppsProcess_posterior {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) {t : ℝ} (ht : 0 < t) :
    HasCondDistrib ξ (mppsProcess N₁ ξ lam t) (mpStacyPosteriorKernel α β c (lam t)) P := by
  obtain ⟨hm, hjoint⟩ := map_pair_mppsProcess_posterior hα hβ hc hlam hN₁ hξ hind ht
  have hlaw := hasLaw_mppsProcess hα hβ hc hlam hN₁ hξ hind ht
  refine ⟨hm.prodMk hξ.aemeasurable, ?_⟩
  rw [hlaw.map_eq, hjoint]

/-- **Theorem 3(d) (exact regular `condDistrib` at every count `n : ℕ`, line 381)**: for
`Measurable ξ` and `0 < t`, `condDistrib ξ (mppsProcess N₁ ξ lam t) P n` equals
`mpStacyPosteriorKernel α β c (lam t) n` for every `n : ℕ`. -/
theorem condDistrib_mppsProcess_eq_posterior {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ_meas : Measurable ξ) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    condDistrib ξ (mppsProcess N₁ ξ lam t) P n = mpStacyPosteriorKernel α β c (lam t) n := by
  have hcd := hasCondDistrib_mppsProcess_posterior hα hβ hc hlam hN₁ hξ hind ht
  have hlaw := hasLaw_mppsProcess hα hβ hc hlam hN₁ hξ hind ht
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hcd.aemeasurable_fst hξ_meas.aemeasurable
    hcd.map_eq
  rw [hlaw.map_eq] at hae
  have hne : mpStacyMeasure α (β / lam t) c {n} ≠ 0 := by
    rw [mpStacyMeasure_singleton]
    exact ENNReal.ofReal_ne_zero_iff.mpr
      (mpStacyPMFReal_pos hα (div_pos hβ (lam_pos_of_pos hlam ht)) hc n)
  by_contra hdiff
  exact hne (measure_mono_null (Set.singleton_subset_iff.mpr hdiff) (ae_iff.mp hae))

/-- **Theorem 3(e) (`condExp` mean-square regression, lines 382–383)**: for `-1 / c < α`,
`Measurable ξ`, and `0 < t`, `𝔼[ξ | mppsProcess N₁ ξ lam t]` equals
`Z_{-c}^{-c*α - N(t) - 1}(λ(t)/β) / (β * Z_{-c}^{-c*α - N(t)}(λ(t)/β))` almost surely. -/
theorem condExp_mixing_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ_meas : Measurable ξ) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    (hαc : -1 / c < α) {t : ℝ} (ht : 0 < t) :
    P[ξ | MeasurableSpace.comap (mppsProcess N₁ ξ lam t) inferInstance] =ᵐ[P] fun ω ↦
      Real.kratzel (-c) (-c * α - (mppsProcess N₁ ξ lam t ω : ℝ) - 1) (lam t / β) /
        (β * Real.kratzel (-c) (-c * α - (mppsProcess N₁ ξ lam t ω : ℝ)) (lam t / β)) := by
  have : IsProbabilityMeasure P := hN₁.isProbabilityMeasure
  have hNt_meas : Measurable (mppsProcess N₁ ξ lam t) :=
    hN₁.measurable_uncurry.comp
      ((measurable_real_toNNReal.comp (hξ_meas.mul_const (lam t))).prodMk measurable_id)
  have hξ_int : Integrable ξ P := by
    have hrpow : Integrable (fun ω ↦ ξ ω ^ (1 : ℝ)) P :=
      (integrable_rpow_of_hasLaw_stacyMeasure_iff hα hβ hc hξ).mpr
        (by rw [neg_div] at hαc; linarith)
    exact hrpow.congr ((ae_pos_of_hasLaw_stacyMeasure hξ).mono fun ω hpos ↦ Real.rpow_one (ξ ω))
  filter_upwards [condExp_ae_eq_integral_condDistrib' hNt_meas hξ_int] with ω hce
  rw [hce, condDistrib_mppsProcess_eq_posterior hα hβ hc hlam hN₁ hξ_meas hξ hind ht,
    integral_id_mpStacyPosteriorKernel hα hβ hc (lam_pos_of_pos hlam ht)]

private def zeroPrefix {n : ℕ} (g : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  if _ : (j : ℕ) = 0 then 0 else g ⟨(j : ℕ) - 1, by omega⟩

private lemma zeroPrefix_succ {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    zeroPrefix g i.succ = g i := by
  simp [zeroPrefix]

private lemma zeroPrefix_zero {n : ℕ} (g : Fin n → ℝ) : zeroPrefix g 0 = 0 := by
  simp [zeroPrefix]

private lemma zeroPrefix_step {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    zeroPrefix g i.succ - zeroPrefix g i.castSucc = poissonIncrementStep g i := by
  rw [zeroPrefix_succ, poissonIncrementStep_def]
  split_ifs with hi
  · rw [show i.castSucc = 0 from Fin.ext (by simpa using hi), zeroPrefix_zero, sub_zero]
  · simp [zeroPrefix, hi]

private lemma sum_nat_step_le {n : ℕ} {k : Fin n → ℕ} (hk : Monotone k) (i : Fin n) :
    (∑ j : Fin n with j ≤ i,
      if _ : (j : ℕ) = 0 then k j else k j - k ⟨(j : ℕ) - 1, by omega⟩) = k i := by
  obtain ⟨r, hr⟩ := i
  induction r with
  | zero =>
    have hset : ({j : Fin n | j ≤ ⟨0, hr⟩} : Finset (Fin n)) = {⟨0, hr⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    rw [hset, Finset.sum_singleton]
    simp
  | succ r ih =>
    have hr' : r < n := Nat.lt_of_succ_lt hr
    have hset : ({j : Fin n | j ≤ ⟨r + 1, hr⟩} : Finset (Fin n)) =
        insert ⟨r + 1, hr⟩ ({j : Fin n | j ≤ ⟨r, hr'⟩} : Finset (Fin n)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; omega
    have hnot : (⟨r + 1, hr⟩ : Fin n) ∉ ({j : Fin n | j ≤ ⟨r, hr'⟩} : Finset (Fin n)) := by
      simp [Fin.le_def]
    rw [hset, Finset.sum_insert hnot, ih hr', dite_eq_right (Nat.succ_ne_zero r)]
    have hle : k ⟨r, hr'⟩ ≤ k ⟨r + 1, hr⟩ := hk (Fin.le_def.mpr (by dsimp; omega))
    exact Nat.sub_add_cancel hle

/-- Joint bind law of adjacent `ℕ` increments along any nonnegative monotone time grid. -/
private lemma hasLaw_stepDiff_bind_of_monotone {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht0 : 0 ≤ t ⟨0, hn⟩) (ht : Monotone t) :
    (∀ᵐ ω ∂P, Monotone (fun j : Fin n ↦ N (t j) ω)) ∧
      HasLaw (fun ω (i : Fin n) ↦
          if _ : (i : ℕ) = 0 then N (t i) ω else N (t i) ω - N (t ⟨(i : ℕ) - 1, by omega⟩) ω)
        ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).bind
          (fun x ↦ Measure.pi fun i : Fin n ↦
            poissonMeasure (x * poissonIncrementStep (lam ∘ t) i).toNNReal)) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨hα, hβ, hc, hlam, N₁, ξ, hN₁, hξ, hind, hae⟩ := isMPPSProcess_iff.mp h
  have ht_nn (j : Fin n) : 0 ≤ t j := ht0.trans (ht (Fin.le_def.mpr (Nat.zero_le _)))
  have hlam_mono : Monotone (lam ∘ t) := fun a b hab ↦ by
    rcases (ht hab).eq_or_lt with heq | hlt
    · simp [heq]
    · exact (hlam.strictMonoOn (ht_nn a) (ht_nn b) hlt).le
  let u : Fin (n + 1) → ℝ := zeroPrefix (lam ∘ t)
  have hu_mono : Monotone u := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    dsimp only [u]
    rw [zeroPrefix_succ]
    by_cases h0 : (j : ℕ) = 0
    · rw [show j.castSucc = 0 from Fin.ext (by simpa using h0), zeroPrefix_zero]
      exact hlam.nonneg (ht_nn j)
    · rw [zeroPrefix, dite_eq_right (by simpa using h0)]
      exact hlam_mono (Fin.le_def.mpr (by dsimp; omega))
  have hcd := hasCondDistrib_mpps_increments hN₁ hind hξ.aemeasurable
    (ae_pos_of_hasLaw_stacyMeasure hξ) (by simp [u, zeroPrefix] : 0 ≤ u 0) hu_mono
  have hall_eq : ∀ᵐ ω ∂P, ∀ j : Fin n, N (t j) ω = mppsProcess N₁ ξ lam (t j) ω :=
    ae_all_iff.mpr fun j ↦ hae (t j) (ht_nn j)
  have hae_mono : ∀ᵐ ω ∂P, Monotone (fun j : Fin n ↦ N (t j) ω) := by
    filter_upwards [hall_eq, hN₁.ae_monotone, ae_pos_of_hasLaw_stacyMeasure hξ] with ω heq hm hpos
      a b hab
    dsimp only
    rw [heq a, heq b]
    exact hm (Real.toNNReal_mono (mul_le_mul_of_nonneg_left (hlam_mono hab) hpos.le))
  refine ⟨hae_mono, ?_⟩
  have hstep_eq : (fun i : Fin n ↦ u i.succ - u i.castSucc) = poissonIncrementStep (lam ∘ t) :=
    funext fun i ↦ zeroPrefix_step (lam ∘ t) i
  rw [hstep_eq] at hcd
  have hbind : HasLaw
      (fun ω (i : Fin n) ↦ N₁ (ξ ω * u i.succ).toNNReal ω - N₁ (ξ ω * u i.castSucc).toNNReal ω)
      ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).bind
        (incrementProductKernel (poissonIncrementStep (lam ∘ t)))) P := by
    refine ⟨hcd.aemeasurable_snd, ?_⟩
    have hsnd := congrArg Measure.snd hcd.map_eq
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      hcd.aemeasurable, Measure.snd_compProd, hξ.map_eq, stacyMeasure_def] at hsnd
    exact hsnd
  refine hbind.congr ?_
  filter_upwards [hall_eq, hN₁.ae_zero] with ω heq h0
  funext i
  change (if _ : (i : ℕ) = 0 then N (t i) ω else N (t i) ω - N (t ⟨(i : ℕ) - 1, by omega⟩) ω) =
    N₁ (ξ ω * zeroPrefix (lam ∘ t) i.succ).toNNReal ω -
      N₁ (ξ ω * zeroPrefix (lam ∘ t) i.castSucc).toNNReal ω
  rw [zeroPrefix_succ]
  split_ifs with hi
  · rw [show i.castSucc = 0 from Fin.ext (by simpa using hi), zeroPrefix_zero, mul_zero,
      Real.toNNReal_zero, h0, tsub_zero, heq i]
    rfl
  · have hcs : i.castSucc = (⟨(i : ℕ) - 1, by omega⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
    rw [hcs, zeroPrefix_succ, heq i, heq ⟨(i : ℕ) - 1, by omega⟩]
    rfl

/-- **Theorem 3(h) (`ℕ` increments form, repaired strict grid `0 < t₀ < ⋯ < tₙ₋₁`, line 389)**:
the additive increments `(N(t₁), N(t₂) - N(t₁), ..., N(tₙ) - N(tₙ₋₁))` have law
`mixedPoissonStacyVecNatMeasure n α β c (lam ∘ t)`. -/
theorem IsMPPSProcess.hasLaw_increments_nat {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht0 : 0 < t ⟨0, hn⟩) (ht : StrictMono t) :
    HasLaw (fun ω (i : Fin n) ↦
        if _ : (i : ℕ) = 0 then N (t i) ω else N (t i) ω - N (t ⟨(i : ℕ) - 1, by omega⟩) ω)
      (mixedPoissonStacyVecNatMeasure n α β c (lam ∘ t)) P := by
  obtain ⟨hα, hβ, hc, hlam, _⟩ := isMPPSProcess_iff.mp h
  have hlam0 : 0 < (lam ∘ t) ⟨0, hn⟩ := lam_pos_of_pos hlam ht0
  have hlam_strict : StrictMono (lam ∘ t) := fun a b hab ↦
    hlam.strictMonoOn (ht0.le.trans (ht.monotone (Fin.le_def.mpr (Nat.zero_le _))))
      (ht0.le.trans (ht.monotone (Fin.le_def.mpr (Nat.zero_le _)))) (ht hab)
  rw [← bind_generalizedGammaMeasure_pi_poissonMeasure hn hα hβ hc hlam0 hlam_strict]
  exact (hasLaw_stepDiff_bind_of_monotone h hn ht0.le ht.monotone).2

/-- **Theorem 3(g) (`ℕ` grid form, repaired strict grid `0 < t₀ < ⋯ < tₙ₋₁`, lines 386–387)**:
`(N(t₁), ..., N(tₙ))` has law `orderedPoissonStacyNatMeasure n α β c (lam ∘ t)`. -/
theorem IsMPPSProcess.hasLaw_grid_nat {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht0 : 0 < t ⟨0, hn⟩) (ht : StrictMono t) :
    HasLaw (fun ω (i : Fin n) ↦ N (t i) ω)
      (orderedPoissonStacyNatMeasure n α β c (lam ∘ t)) P := by
  obtain ⟨hae_mono, _⟩ := hasLaw_stepDiff_bind_of_monotone h hn ht0.le ht.monotone
  have hinc := hasLaw_natPartialSumVec_of_mixedPoissonStacyVecNatMeasure
    (h.hasLaw_increments_nat hn ht0 ht)
  exact hinc.congr (hae_mono.mono fun ω hmono ↦ funext fun i ↦ (sum_nat_step_le hmono i).symm)

/-- **Theorem 3(g) (`ℤ` grid form, lines 386–387)**: `(N(t₁), ..., N(tₙ))` as an integer tuple has
law `orderedPoissonStacyMeasure n α β c (lam ∘ t)` for `0 < t₀ < ⋯ < tₙ₋₁`. -/
theorem IsMPPSProcess.hasLaw_grid {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht0 : 0 < t ⟨0, hn⟩) (ht : StrictMono t) :
    HasLaw (fun ω (i : Fin n) ↦ (N (t i) ω : ℤ))
      (orderedPoissonStacyMeasure n α β c (lam ∘ t)) P := by
  have hgrid := h.hasLaw_grid_nat hn ht0 ht
  let castVec : (Fin n → ℕ) → (Fin n → ℤ) := fun k i ↦ (k i : ℤ)
  refine ⟨(Measurable.of_discrete (f := castVec)).aemeasurable.comp_aemeasurable
    hgrid.aemeasurable, ?_⟩
  rw [show (fun ω (i : Fin n) ↦ (N (t i) ω : ℤ)) = castVec ∘ (fun ω i ↦ N (t i) ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (.of_discrete) hgrid.aemeasurable, hgrid.map_eq,
    map_natCast_orderedPoissonStacyNatMeasure]

/-- **Theorem 3(h) (`ℤ` increments form, line 389)**: `(N(t₁), N(t₂) - N(t₁), ..., N(tₙ) - N(tₙ₋₁))`
has law `mixedPoissonStacyVecMeasure n α β c (lam ∘ t)` for `0 < t₀ < ⋯ < tₙ₋₁`. -/
theorem IsMPPSProcess.hasLaw_increments {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht0 : 0 < t ⟨0, hn⟩) (ht : StrictMono t) :
    HasLaw (fun ω (i : Fin n) ↦ diffVec (fun j ↦ (N (t j) ω : ℤ)) i)
      (mixedPoissonStacyVecMeasure n α β c (lam ∘ t)) P :=
  hasLaw_diffVec_of_orderedPoissonStacyMeasure (h.hasLaw_grid hn ht0 ht)

/-- **Theorem 3(h) relaxed-monotonicity PMF**: for `0 ≤ t₀ ≤ ⋯ ≤ tₙ₋₁` with `0 < tₙ₋₁`, the
joint increment probability evaluates to the Krätzel formula even when consecutive times coincide
or `t₀ = 0`. -/
theorem IsMPPSProcess.probReal_increments_of_monotone {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht0 : 0 ≤ t ⟨0, hn⟩) (ht : Monotone t) (ht_last : 0 < t ⟨n - 1, by omega⟩)
    (m : Fin n → ℕ) :
    P.real {ω | (fun i : Fin n ↦
        if _ : (i : ℕ) = 0 then N (t i) ω else N (t i) ω - N (t ⟨(i : ℕ) - 1, by omega⟩) ω) = m} =
      |c| * (∏ i : Fin n, poissonIncrementStep (lam ∘ t) i ^ m i) /
        (β ^ (∑ i : Fin n, m i) * (∏ i : Fin n, ((m i).factorial : ℝ)) * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - ∑ i : Fin n, (m i : ℝ))
          (lam (t ⟨n - 1, by omega⟩) / β) := by
  obtain ⟨hα, hβ, hc, hlam, _⟩ := isMPPSProcess_iff.mp h
  have ht_nn (j : Fin n) : 0 ≤ t j := ht0.trans (ht (Fin.le_def.mpr (Nat.zero_le _)))
  have hlam_mono : Monotone (lam ∘ t) := fun a b hab ↦ by
    rcases (ht hab).eq_or_lt with heq | hlt
    · simp [heq]
    · exact (hlam.strictMonoOn (ht_nn a) (ht_nn b) hlt).le
  obtain ⟨_, hlaw⟩ := hasLaw_stepDiff_bind_of_monotone h hn ht0 ht
  rw [hlaw.measureReal_eq (p := fun v : Fin n → ℕ ↦ v = m) (measurableSet_singleton m),
    show {v : Fin n → ℕ | v = m} = {m} by ext; simp, measureReal_def,
    bind_generalizedGammaMeasure_pi_poissonMeasure_singleton_of_monotone hn hα hβ hc
      (hlam.nonneg ht0) hlam_mono (lam_pos_of_pos hlam ht_last) m,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg c)
      (Finset.prod_nonneg fun i _ ↦
        pow_nonneg (poissonIncrementStep_nonneg (hlam.nonneg ht0) hlam_mono i) _))
      (mul_nonneg (mul_nonneg (pow_nonneg hβ.le _)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (Real.Gamma_pos_of_pos hα).le))
      (Real.kratzel_nonneg _ _ _))]
  rfl

/-! ### 5. Compiling Errata Counterexamples for Theorem 3(b), 3(c), and 3(g, h) -/

/-- Literal right-hand side of the variance formula printed in Theorem 3(b) (line 377 of
`arXiv:2303.10226v1`). -/
def theorem3bLiteralVarianceRHS (α β c : ℝ) (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam t * (Real.Gamma (α + 1 / c) / (β * Real.Gamma α)) *
    (1 + Real.Gamma (α + 2 / c) / Real.Gamma (α + 1 / c) -
      Real.Gamma (α + 1 / c) / (β * Real.Gamma α))

/-- **Erratum witness for Theorem 3(b) (line 377)**: at `α = 1`, `β = 1 / 4`, `c = 1`, `lam = id`,
and `t = 1` (satisfying all standing and local hypotheses), the literal printed expression equals
`-4 < 0`. -/
theorem erratum_theorem3b_literal_variance_neg :
    theorem3bLiteralVarianceRHS 1 (1 / 4) 1 id 1 = -4 ∧
      theorem3bLiteralVarianceRHS 1 (1 / 4) 1 id 1 < 0 := by
  have hg3 : Real.Gamma (1 + 2 / (1 : ℝ)) = 2 := by
    rw [show (1 : ℝ) + 2 / 1 = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_two]
    norm_num
  have hval : theorem3bLiteralVarianceRHS 1 (1 / 4) 1 id 1 = -4 := by
    unfold theorem3bLiteralVarianceRHS
    rw [hg3, show (1 : ℝ) + 1 / 1 = 2 by norm_num, Real.Gamma_two, Real.Gamma_one]
    norm_num
  exact ⟨hval, hval ▸ by norm_num⟩

/-- **Erratum refutation for Theorem 3(b) (line 377)**: on the canonical MPPS process at `α = 1`,
`β = 1 / 4`, `c = 1`, `lam = id`, `t = 1`, the true variance is `20`, strictly disagreeing with
the literal printed expression `-4`. -/
theorem erratum_theorem3b_variance_ne_literal :
    let P := canonicalMPPSMeasure 1 (1 / 4) 1
    let N := mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing id
    IsMPPSProcess N 1 (1 / 4) 1 id P ∧
      -min (1 / (1 : ℝ)) (2 / (1 : ℝ)) < 1 ∧
      variance (fun ω ↦ (N 1 ω : ℝ)) P = 20 ∧
      variance (fun ω ↦ (N 1 ω : ℝ)) P ≠ theorem3bLiteralVarianceRHS 1 (1 / 4) 1 id 1 := by
  have hmpps := isMPPSProcess_canonical (α := 1) (β := 1 / 4) (c := 1)
    zero_lt_one (by norm_num) one_ne_zero isTimeChangeFunction_id
  have hdom : -min (1 / (1 : ℝ)) (2 / (1 : ℝ)) < 1 := by norm_num
  have hg3 : Real.Gamma (1 + 2 / (1 : ℝ)) = 2 := by
    rw [show (1 : ℝ) + 2 / 1 = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_two]
    norm_num
  have hvar : variance (fun ω ↦
      (mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing id 1 ω : ℝ))
      (canonicalMPPSMeasure 1 (1 / 4) 1) = 20 := by
    rw [hmpps.variance_natCast hdom zero_le_one, hg3,
      show (1 : ℝ) + 1 / 1 = 2 by norm_num, Real.Gamma_two, Real.Gamma_one]
    norm_num
  refine ⟨hmpps, hdom, hvar, ?_⟩
  rw [hvar, erratum_theorem3b_literal_variance_neg.1]
  norm_num

/-- **Erratum refutation for Theorem 3(c) & Post-Proof Note 2 (lines 379, 430)**: at `α = 1`,
`β = 1`, `c = 1`, `lam = id`, `t = 1`, and `z = -3` (satisfying `z < 1`), `(-3) ^ N(1)` is
neither PMF-summable nor `P`-integrable. -/
theorem erratum_theorem3c_pgf_not_integrable_neg_three :
    let P := canonicalMPPSMeasure 1 1 1
    let N := mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing id
    (-3 : ℝ) < 1 ∧
      IsMPPSProcess N 1 1 1 id P ∧
      ¬ Summable (fun n : ℕ ↦ (-3 : ℝ) ^ n * P.real {ω | N 1 ω = n}) ∧
      ¬ Integrable (fun ω ↦ (-3 : ℝ) ^ (N 1 ω)) P := by
  have hmpps := isMPPSProcess_canonical (α := 1) (β := 1) (c := 1)
    zero_lt_one zero_lt_one one_ne_zero isTimeChangeFunction_id
  have : IsProbabilityMeasure (canonicalMPPSMeasure 1 1 1) :=
    isProbabilityMeasure_canonicalMPPSMeasure zero_lt_one zero_lt_one one_ne_zero
  let P := canonicalMPPSMeasure 1 1 1
  let N := mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing id
  have hpmf (n : ℕ) : P.real {ω | N 1 ω = n} = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [hmpps.probReal_one_eq one_pos n, id_eq, Real.Gamma_one, mul_one,
      Real.Gamma_nat_eq_factorial, div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul]
    norm_num [pow_succ]
  have hnot_sum : ¬ Summable (fun n : ℕ ↦ (-3 : ℝ) ^ n * P.real {ω | N 1 ω = n}) := by
    intro hsum
    have hzero := hsum.norm.tendsto_atTop_zero
    have hge (n : ℕ) : (1 / 2 : ℝ) ≤ ‖(-3 : ℝ) ^ n * P.real {ω | N 1 ω = n}‖ := by
      rw [hpmf n, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
        show |(-3 : ℝ)| = 3 by norm_num, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, pow_succ]
      have h1 : (1 : ℝ) ≤ 3 ^ n * (1 / 2 : ℝ) ^ n := by
        rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
      linarith
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hzero) (1 / 4) (by norm_num)
    have hlt := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith [hge N₀]
  have hnot_int : ¬ Integrable (fun ω ↦ (-3 : ℝ) ^ (N 1 ω)) P := by
    intro hint
    have hlaw := hmpps.hasLaw (t := 1) one_pos
    have : IsProbabilityMeasure (P.map (N 1)) :=
      (Measure.isProbabilityMeasure_map_iff hlaw.aemeasurable).mpr inferInstance
    have hint_map : Integrable (fun n : ℕ ↦ (-3 : ℝ) ^ n) (P.map (N 1)) :=
      (integrable_map_measure AEStronglyMeasurable.of_discrete hlaw.aemeasurable).mpr hint
    have hsum_abs : Summable (fun n : ℕ ↦ ‖(-3 : ℝ) ^ n‖ * (P.map (N 1)).real {n}) := by
      rw [← Measure.sum_smul_dirac (P.map (N 1))] at hint_map
      have hiff := integrable_sum_dirac_iff (x := id) (c := fun n : ℕ ↦ (P.map (N 1)) {n})
        (f := fun n : ℕ ↦ (-3 : ℝ) ^ n) (fun n ↦ measure_ne_top _ _)
      simpa [measureReal_def, mul_comm] using hiff.mp hint_map
    refine hnot_sum (Summable.of_norm ?_)
    refine hsum_abs.congr fun n ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg,
      hlaw.measureReal_eq (p := fun k : ℕ ↦ k = n) (measurableSet_singleton n),
      show {x : ℕ | x = n} = {n} by ext; simp, ← hlaw.map_eq]
  exact ⟨by norm_num, hmpps, hnot_sum, hnot_int⟩

/-- **Erratum refutation for Theorem 3(g, h) boundary `t₁ = 0` (lines 386–389)**: for the
nonnegative grid `t₀ = fun _ : Fin 1 ↦ 0` (`0 ≤ t₀ 0` and `Monotone t₀`), `(lam ∘ t₀) 0 = 0`
falls outside the strict parameter domain of Definitions 7 and 8 (so `N(t₀)` does not have law
`orderedPoissonStacyMeasure` and its increment does not have law `mixedPoissonStacyVecMeasure`),
and at `α = 1 / 2`, `c = -1`, `k₁ = 1` the Krätzel integral `Z_1^{-1/2}(0)` diverges. -/
theorem erratum_theorem3gh_zero_time_not_orderedPoissonStacy
    {Ω : Type*} [MeasurableSpace Ω] {N : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ} {P : Measure Ω}
    (h : IsMPPSProcess N α β c lam P) :
    let t₀ : Fin 1 → ℝ := fun _ ↦ 0
    0 ≤ t₀ ⟨0, one_pos⟩ ∧ Monotone t₀ ∧
      ¬ HasLaw (fun ω (i : Fin 1) ↦ (N (t₀ i) ω : ℤ))
          (orderedPoissonStacyMeasure 1 α β c (lam ∘ t₀)) P ∧
      ¬ HasLaw (fun ω (i : Fin 1) ↦ diffVec (fun j ↦ (N (t₀ j) ω : ℤ)) i)
          (mixedPoissonStacyVecMeasure 1 α β c (lam ∘ t₀)) P ∧
      ¬ Real.KratzelIntegrable (-(-1 : ℝ)) (-(-1 : ℝ) * (1 / 2) - 1) 0 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨_, _, _, hlam, _⟩ := isMPPSProcess_iff.mp h
  let t₀ : Fin 1 → ℝ := fun _ ↦ 0
  have hpmf_ord (k : Fin 1 → ℤ) : orderedPoissonStacyPMFReal 1 α β c (lam ∘ t₀) k = 0 := by
    rw [orderedPoissonStacyPMFReal_def]
    split_ifs with hk
    · rw [orderedPoissonStacyNatPMFReal_def, dite_eq_left one_pos, ite_eq_right]
      intro hv; exact (lt_irrefl (0 : ℝ)) (by simpa [t₀, hlam.map_zero] using hv.2.2.2.1)
    · rfl
  have hpmf_mix (k : Fin 1 → ℤ) :
      (if ∀ i, 0 ≤ k i then
        mixedPoissonStacyVecPMFReal 1 α β c (lam ∘ t₀) (fun i ↦ (k i).natAbs) else 0) = 0 := by
    split_ifs with hk
    · rw [mixedPoissonStacyVecPMFReal_def, dite_eq_left one_pos, ite_eq_right]
      intro hv; exact (lt_irrefl (0 : ℝ)) (by simpa [t₀, hlam.map_zero] using hv.2.2.2.1)
    · rfl
  have hord_zero : orderedPoissonStacyMeasure 1 α β c (lam ∘ t₀) = 0 := by
    simp [orderedPoissonStacyMeasure_def, hpmf_ord]
  have hmix_zero : mixedPoissonStacyVecMeasure 1 α β c (lam ∘ t₀) = 0 := by
    rw [mixedPoissonStacyVecMeasure_def]
    simp_rw [hpmf_mix, ENNReal.ofReal_zero, zero_smul, Measure.sum_zero]
  have hnot_ord : ¬ HasLaw (fun ω (i : Fin 1) ↦ (N (t₀ i) ω : ℤ))
      (orderedPoissonStacyMeasure 1 α β c (lam ∘ t₀)) P := by
    intro hl
    have : IsProbabilityMeasure (orderedPoissonStacyMeasure 1 α β c (lam ∘ t₀)) :=
      hl.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
    exact IsProbabilityMeasure.ne_zero _ hord_zero
  have hnot_mix : ¬ HasLaw (fun ω (i : Fin 1) ↦ diffVec (fun j ↦ (N (t₀ j) ω : ℤ)) i)
      (mixedPoissonStacyVecMeasure 1 α β c (lam ∘ t₀)) P := by
    intro hl
    have : IsProbabilityMeasure (mixedPoissonStacyVecMeasure 1 α β c (lam ∘ t₀)) :=
      hl.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
    exact IsProbabilityMeasure.ne_zero _ hmix_zero
  have hnot_krat : ¬ Real.KratzelIntegrable (-(-1 : ℝ)) (-(-1 : ℝ) * (1 / 2) - 1) 0 := by
    intro hint
    rw [Real.kratzelIntegrable_def] at hint
    have hIoo : IntegrableOn
        (fun y : ℝ ↦ y ^ ((-(-1 : ℝ) * (1 / 2) - 1) - 1) * Real.exp (-(y ^ (-(-1 : ℝ)) + 0 / y)))
        (Ioo 0 1) := hint.mono_set Ioo_subset_Ioi_self
    have hpow : IntegrableOn (fun y : ℝ ↦ Real.exp (-1) * y ^ (-3 / 2 : ℝ)) (Ioo 0 1) := by
      refine hIoo.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y ⟨hy0, hy1⟩
      have hexp_eq : Real.exp (-1) * y ^ (-3 / 2 : ℝ) =
          y ^ ((-(-1 : ℝ) * (1 / 2) - 1) - 1) * Real.exp (-1) := by
        rw [show (-(-1 : ℝ) * (1 / 2) - 1) - 1 = (-3 / 2 : ℝ) by norm_num, mul_comm]
      rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hy0 _)).le, hexp_eq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hy0 _).le
      simp only [neg_neg, Real.rpow_one, zero_div, add_zero]
      linarith
    have hpow' : IntegrableOn (fun y : ℝ ↦ y ^ (-3 / 2 : ℝ)) (Ioo (0 : ℝ) 1) := by
      rw [IntegrableOn]
      simpa [inv_mul_cancel_left₀ (Real.exp_pos (-1)).ne'] using
        hpow.const_mul (Real.exp (-1))⁻¹
    have hgt : (-1 : ℝ) < -3 / 2 :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hpow'
    norm_num at hgt
  exact ⟨le_rfl, monotone_const, hnot_ord, hnot_mix, hnot_krat⟩

end Papers.arxiv_2303_10226

