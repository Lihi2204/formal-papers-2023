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

public import Papers.arxiv_2303_10226.MixedPoissonStacyProcess

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Superposition of Conditionally Independent Poisson Processes with Stacy Intensity

Formalization of Theorem 4(a) and Theorem 4(b) from Section 3 of Jordanova, Savov, Tchorbadjieff,
and Stehlík (`arXiv:2303.10226v1`, lines 432–458):

1. **Path law and scaling kernel of an MPPS process** (`mppsPathMeasure`, `mppsScaleKernel`):
   full path law on `ℝ≥0 → ℕ` of an `MPPS(α, β, c, lam)` process via the Stacy mixture of
   `poissonProcessPathKernel`, together with finite-dimensional distribution identification against
   every `IsMPPSProcess` realization (for arbitrary nonnegative time tuples).
2. **Theorem 4(a) — deterministic $s$-fold superposition** (`hasLaw_sum_mppsPathMeasure`,
   `identDistrib_sum_mpps_of_isMPPSProcess`): summing the first `s > 0` conditionally independent
   homogeneous Poisson processes with common Stacy intensity `ξ ∼ Stacy(α, β; c)` along any
   time-change `lam` produces the path law `mppsPathMeasure α (β / s) c lam` and coincides in all
   finite-dimensional distributions (`\stackrel{f.d.d.}{=}`) with any `MPPS(α, β / s, c, lam)`
   process.
3. **Theorem 4(b) — random-index superposition** (`hasLaw_randomSum_mppsScaleKernel`,
   `identDistrib_randomSum_mpps`, `identDistrib_fdd_randomSum_mpps`): for a positive integer
   random index `η` independent of `(ξ, N_seq)`, summing the first `η` processes yields the
   `(P.map η)`-mixture of `mppsScaleKernel α β c lam`, matching any coupled process
   `M_rand` whose conditional path law given `η'` is `mppsScaleKernel α β c lam` in full path
   distribution and in all finite-dimensional distributions.
4. **Concrete intended-domain model witness and dependent-$\eta$ erratum counterexample**:
   explicit product-space realization jointly satisfying all hypotheses of Theorem 4(a) and 4(b)
   (`theorem4_concrete_witness`), and a concrete counterexample
   (`erratum_theorem4b_dependent_eta_counterexample`) showing that omitting independence of `η` from
   `(ξ, N_seq)` invalidates Theorem 4(b).

## Main declarations

* `Papers.arxiv_2303_10226.mppsPathMeasure`, `Papers.arxiv_2303_10226.mppsScaleKernel`,
  `Papers.arxiv_2303_10226.hasLaw_mppsPathMeasure_of_mppsProcess`,
  `Papers.arxiv_2303_10226.isMPPSProcess_hasLaw_grid_eval`
* `Papers.arxiv_2303_10226.hasLaw_sum_mppsPathMeasure`,
  `Papers.arxiv_2303_10226.identDistrib_sum_mpps_of_isMPPSProcess`
* `Papers.arxiv_2303_10226.hasLaw_randomSum_mppsScaleKernel`,
  `Papers.arxiv_2303_10226.identDistrib_randomSum_mpps`,
  `Papers.arxiv_2303_10226.identDistrib_fdd_randomSum_mpps`
* `Papers.arxiv_2303_10226.theorem4_concrete_witness`,
  `Papers.arxiv_2303_10226.erratum_theorem4b_dependent_eta_counterexample`

## Source correspondence

* `arXiv_2023.tex`, Section 3, Theorem 4(a) and Theorem 4(b)
  (lines 432–458).

## Formalization notes

* **Theorem 4(b) independence hypothesis on $\eta$** (lines 437–440): Theorem 4(b) requires that
  the random index $\eta$ be independent of $(\xi, (N_{j,\xi})_{j \ge 1})$, rather than merely an
  arbitrary positive integer random variable on the same probability space. When $\eta = 2$ on
  $\{N_{1,\xi}(1) = 0\}$ and $\eta = 1$ otherwise under $\alpha = \beta = c = 1$,
  $\lambda = \mathrm{id}$, the random sum satisfies
  $\mathbb{P}(\sum_{j=1}^{\eta} N_{j,\xi}(1) = 0) = 1/3$, whereas the mixture
  $\sum_{s \ge 1} \mathbb{P}(\eta = s)\,\mathbb{P}(N_{\alpha, \beta/s, c, \lambda}(1) = 0)$
  equals $5/12$ (see `erratum_theorem4b_dependent_eta_counterexample`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_10226

open ProbabilityTheory

/-! ### 1. Path Law and Scale Kernel of an MPPS Process -/

/-- Path law on `ℝ≥0 → ℕ` of an `MPPS(α, β, c, lam)` process (`Measure.dirac 0` outside the valid
Stacy parameter domain `0 < α ∧ 0 < β ∧ c ≠ 0`). -/
def mppsPathMeasure (α β c : ℝ) (lam : ℝ → ℝ) : Measure (ℝ≥0 → ℕ) :=
  if 0 < α ∧ 0 < β ∧ c ≠ 0 then
    ((stacyMeasure α β c).bind poissonProcessPathKernel).map
      (fun path (t : ℝ≥0) ↦ path (lam (t : ℝ)).toNNReal)
  else Measure.dirac 0

theorem mppsPathMeasure_def (α β c : ℝ) (lam : ℝ → ℝ) :
    mppsPathMeasure α β c lam =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 then
        ((stacyMeasure α β c).bind poissonProcessPathKernel).map
          (fun path (t : ℝ≥0) ↦ path (lam (t : ℝ)).toNNReal)
      else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem mppsPathMeasure_of_valid {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (lam : ℝ → ℝ) :
    mppsPathMeasure α β c lam =
      ((stacyMeasure α β c).bind poissonProcessPathKernel).map
        (fun path (t : ℝ≥0) ↦ path (lam (t : ℝ)).toNNReal) := by
  rw [mppsPathMeasure_def, ite_eq_left ⟨hα, hβ, hc⟩]

/-- `mppsPathMeasure α β c lam` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureMppsPathMeasure (α β c : ℝ) (lam : ℝ → ℝ) :
    IsProbabilityMeasure (mppsPathMeasure α β c lam) := by
  rw [mppsPathMeasure_def]
  split_ifs with h
  · obtain ⟨hα, hβ, hc⟩ := h
    have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
    have : IsProbabilityMeasure ((stacyMeasure α β c).bind poissonProcessPathKernel) :=
      isProbabilityMeasure_bind poissonProcessPathKernel.measurable.aemeasurable
        (ae_of_all _ fun _ ↦ inferInstance)
    have htime : Measurable (fun (path : ℝ≥0 → ℕ) (t : ℝ≥0) ↦ path (lam (t : ℝ)).toNNReal) :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (lam (t : ℝ)).toNNReal
    exact (Measure.isProbabilityMeasure_map_iff htime.aemeasurable).mpr inferInstance
  · infer_instance

/-- Markov kernel `ℕ ⇝ (ℝ≥0 → ℕ)` sending `s > 0` to `mppsPathMeasure α (β / s) c lam` and `0` to
`Measure.dirac 0`. -/
def mppsScaleKernel (α β c : ℝ) (lam : ℝ → ℝ) : Kernel ℕ (ℝ≥0 → ℕ) where
  toFun s := if 0 < s then mppsPathMeasure α (β / (s : ℝ)) c lam else Measure.dirac 0
  measurable' := Measurable.of_discrete

theorem mppsScaleKernel_def (α β c : ℝ) (lam : ℝ → ℝ) (s : ℕ) :
    mppsScaleKernel α β c lam s =
      if 0 < s then mppsPathMeasure α (β / (s : ℝ)) c lam else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem mppsScaleKernel_of_pos (α β c : ℝ) (lam : ℝ → ℝ) {s : ℕ} (hs : 0 < s) :
    mppsScaleKernel α β c lam s = mppsPathMeasure α (β / (s : ℝ)) c lam := by
  rw [mppsScaleKernel_def, ite_eq_left hs]

@[simp, grind =]
theorem mppsScaleKernel_zero (α β c : ℝ) (lam : ℝ → ℝ) :
    mppsScaleKernel α β c lam 0 = Measure.dirac 0 := by
  rw [mppsScaleKernel_def, ite_eq_right (lt_irrefl 0)]

/-- `mppsScaleKernel α β c lam` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelMppsScaleKernel (α β c : ℝ) (lam : ℝ → ℝ) :
    IsMarkovKernel (mppsScaleKernel α β c lam) :=
  ⟨fun s ↦ by
    rw [mppsScaleKernel_def]
    split_ifs <;> infer_instance⟩

private lemma isHomogeneousPoissonProcess_canExpBase :
    IsHomogeneousPoissonProcess
      (TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal)) 1
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hindep : iIndepFun (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1) (X := fun _ (y : ℝ) ↦ y)
      (fun _ ↦ measurable_id)).comp (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
  have hlaw (k : ℕ) : HasLaw (fun d : ℕ → ℝ ↦ ((d k).toNNReal : ℝ))
      (expMeasure ((1 : ℝ≥0) : ℝ)) (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
    rw [NNReal.coe_one]
    have he := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).hasLaw
    exact he.congr ((TauCeti.Probability.ae_pos_of_hasLaw_expMeasure he).mono fun d hd ↦
      Real.coe_toNNReal _ hd.le)
  exact isHomogeneousPoissonProcess_renewalCountNat
    (fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)) hindep hlaw

private lemma isHomogeneousPoissonProcess_canUnitProd {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    IsHomogeneousPoissonProcess (fun t (p : ℝ × (ℕ → ℝ)) ↦
        TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) t p.2) 1
      ((stacyMeasure α β c).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let P₀ := (stacyMeasure α β c).prod μ₀
  let E (k : ℕ) (p : ℝ × (ℕ → ℝ)) : ℝ≥0 := (p.2 k).toNNReal
  have hE_meas (k : ℕ) : Measurable (E k) :=
    measurable_real_toNNReal.comp ((measurable_pi_apply k).comp measurable_snd)
  have hsnd : MeasurePreserving Prod.snd P₀ μ₀ := MeasureTheory.measurePreserving_snd
  have hindep_base : iIndepFun (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) μ₀ :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1) (X := fun _ (y : ℝ) ↦ y)
      (fun _ ↦ measurable_id)).comp (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
  have hindep : iIndepFun E P₀ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hE_meas]
    let toNNSeq : (ℕ → ℝ) → (ℕ → ℝ≥0) := fun d k ↦ (d k).toNNReal
    have htoNN_meas : Measurable toNNSeq :=
      measurable_pi_iff.mpr fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)
    have hmap : μ₀.map toNNSeq = Measure.infinitePi fun k ↦ (expMeasure 1).map Real.toNNReal :=
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ expMeasure 1) (fun _ ↦ measurable_real_toNNReal)
    rw [show (fun (p : ℝ × (ℕ → ℝ)) (k : ℕ) ↦ E k p) = toNNSeq ∘ Prod.snd from rfl,
      ← Measure.map_map htoNN_meas measurable_snd, hsnd.map_eq, hmap]
    refine congrArg Measure.infinitePi (funext fun k ↦ ?_)
    have hev : μ₀.map (Function.eval k) = expMeasure 1 :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).map_eq
    rw [← hev, ← hsnd.map_eq,
      Measure.map_map measurable_real_toNNReal (measurable_pi_apply k),
      Measure.map_map (measurable_real_toNNReal.comp (measurable_pi_apply k)) measurable_snd]
    rfl
  have hlaw (k : ℕ) : HasLaw (fun p ↦ (E k p : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P₀ := by
    rw [NNReal.coe_one]
    have he := ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).comp hsnd).hasLaw
    exact he.congr ((TauCeti.Probability.ae_pos_of_hasLaw_expMeasure he).mono fun p hp ↦
      Real.coe_toNNReal _ hp.le)
  have heq : (fun t (p : ℝ × (ℕ → ℝ)) ↦
        TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) t p.2) =
      TauCeti.Probability.renewalCountNat E := by
    ext t p
    exact (TauCeti.Probability.renewalCountNat_comp
      (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) Prod.snd t p).symm
  rw [heq]
  exact isHomogeneousPoissonProcess_renewalCountNat hE_meas hindep hlaw

private lemma bind_poissonProcessPathKernel_eq_prod {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    (stacyMeasure α β c).bind poissonProcessPathKernel =
      ((stacyMeasure α β c).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
        (fun p (s : ℝ≥0) ↦
          TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal)
            (p.1.toNNReal * s) p.2) := by
  have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcan := isHomogeneousPoissonProcess_canUnitProd hα hβ hc
  let Φ : ℝ × (ℕ → ℝ) → (ℝ≥0 → ℕ) :=
    fun p s ↦ TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal)
      (p.1.toNNReal * s) p.2
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_iff.mpr fun s ↦ ?_
    exact hcan.measurable_uncurry.comp
      (((measurable_real_toNNReal.comp measurable_fst).mul_const s).prodMk measurable_id)
  ext S hS
  rw [Measure.bind_apply hS poissonProcessPathKernel.measurable.aemeasurable,
    Measure.map_apply hΦ_meas hS, Measure.prod_apply (hΦ_meas hS)]
  refine lintegral_congr_ae ((ae_pos_stacyMeasure α β c).mono fun x hx ↦ ?_)
  dsimp only
  rw [poissonProcessPathKernel_of_pos hx,
    Measure.map_apply (measurable_pi_iff.mpr fun t ↦
      isHomogeneousPoissonProcess_canExpBase.measurable (x.toNNReal * t)) hS]
  rfl

private lemma mppsPathMeasure_eq_prod {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (lam : ℝ → ℝ) :
    mppsPathMeasure α β c lam =
      ((stacyMeasure α β c).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
        (fun p (t : ℝ≥0) ↦
          mppsProcess (fun s q ↦ TauCeti.Probability.renewalCountNat
            (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) s q.2) Prod.fst lam (t : ℝ) p) := by
  have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcan := isHomogeneousPoissonProcess_canUnitProd hα hβ hc
  have htime : Measurable (fun (path : ℝ≥0 → ℕ) (t : ℝ≥0) ↦ path (lam (t : ℝ)).toNNReal) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (lam (t : ℝ)).toNNReal
  have hΦ_meas : Measurable (fun (p : ℝ × (ℕ → ℝ)) (s : ℝ≥0) ↦
      TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal)
        (p.1.toNNReal * s) p.2) := by
    refine measurable_pi_iff.mpr fun s ↦ ?_
    exact hcan.measurable_uncurry.comp
      (((measurable_real_toNNReal.comp measurable_fst).mul_const s).prodMk measurable_id)
  rw [mppsPathMeasure_of_valid hα hβ hc, bind_poissonProcessPathKernel_eq_prod hα hβ hc,
    Measure.map_map htime hΦ_meas]
  refine Measure.map_congr ?_
  have hae_pos : ∀ᵐ p : ℝ × (ℕ → ℝ) ∂((stacyMeasure α β c).prod
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)), 0 < p.1 :=
    MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae (ae_pos_stacyMeasure α β c)
  filter_upwards [hae_pos] with p hp
  ext t
  change TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal)
      (p.1.toNNReal * (lam (t : ℝ)).toNNReal) p.2 =
    mppsProcess (fun s q ↦ TauCeti.Probability.renewalCountNat
      (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) s q.2) Prod.fst lam (t : ℝ) p
  rw [mppsProcess_apply, ← Real.toNNReal_mul hp.le]

private lemma hasLaw_prod_mppsPathMeasure {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (lam : ℝ → ℝ) :
    HasLaw
      (fun (p : ℝ × (ℕ → ℝ)) (t : ℝ≥0) ↦
        mppsProcess (fun s q ↦ TauCeti.Probability.renewalCountNat
          (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) s q.2) Prod.fst lam (t : ℝ) p)
      (mppsPathMeasure α β c lam)
      ((stacyMeasure α β c).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)) := by
  have hcan := isHomogeneousPoissonProcess_canUnitProd hα hβ hc
  have hm : Measurable (fun (p : ℝ × (ℕ → ℝ)) (t : ℝ≥0) ↦
      mppsProcess (fun s q ↦ TauCeti.Probability.renewalCountNat
        (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) s q.2) Prod.fst lam (t : ℝ) p) := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    simp_rw [mppsProcess_apply]
    exact hcan.measurable_uncurry.comp
      ((measurable_real_toNNReal.comp (measurable_fst.mul_const (lam (t : ℝ)))).prodMk
        measurable_id)
  exact ⟨hm.aemeasurable, (mppsPathMeasure_eq_prod hα hβ hc lam).symm⟩

private lemma hasLaw_mppsProcess_nnreal_tuple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    (m : ℕ) (u : Fin m → ℝ≥0) :
    HasLaw (fun ω (i : Fin m) ↦ mppsProcess N₁ ξ lam (u i : ℝ) ω)
      ((mppsPathMeasure α β c lam).map (fun path (i : Fin m) ↦ path (u i))) P := by
  have : IsProbabilityMeasure P := hN₁.isProbabilityMeasure
  have : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let Q := (stacyMeasure α β c).prod μ₀
  let N_can : ℝ≥0 → ℝ × (ℕ → ℝ) → ℕ :=
    fun s p ↦ TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) s p.2
  have hcan := isHomogeneousPoissonProcess_canUnitProd hα hβ hc
  have hξ_can : HasLaw (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) (stacyMeasure α β c) Q :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hind_can : IndepFun (fun p (s : ℝ≥0) ↦ N_can s p) (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) Q := by
    have hcoord : IndepFun (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) Prod.snd Q := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, MeasureTheory.measurePreserving_fst.map_eq,
        MeasureTheory.measurePreserving_snd.map_eq]
      exact Measure.map_id
    have hpath_meas : Measurable (fun (d : ℕ → ℝ) (s : ℝ≥0) ↦
        TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) s d) :=
      measurable_pi_iff.mpr fun s ↦ TauCeti.Probability.measurable_renewalCountNat
        (fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)) s
    exact hcoord.symm.comp hpath_meas measurable_id
  have hcan_law := hasLaw_prod_mppsPathMeasure hα hβ hc lam
  have hmap_can :
      (Q.map fun p (i : Fin m) ↦ mppsProcess N_can Prod.fst lam (u i : ℝ) p) =
      (mppsPathMeasure α β c lam).map (fun path (i : Fin m) ↦ path (u i)) := by
    let evalU : (ℝ≥0 → ℕ) → (Fin m → ℕ) := fun path i ↦ path (u i)
    have hevalU_meas : Measurable evalU := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (u i)
    rw [← hcan_law.map_eq, AEMeasurable.map_map_of_aemeasurable hevalU_meas.aemeasurable
      hcan_law.aemeasurable]
    rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hm_lhs : Measurable (fun ω (i : Fin 0) ↦ mppsProcess N₁ ξ lam (u i : ℝ) ω) :=
      measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
    have hm_rhs : Measurable (fun (path : ℝ≥0 → ℕ) (i : Fin 0) ↦ path (u i)) :=
      measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
    have : IsProbabilityMeasure (P.map (fun ω (i : Fin 0) ↦ mppsProcess N₁ ξ lam (u i : ℝ) ω)) :=
      (Measure.isProbabilityMeasure_map_iff hm_lhs.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((mppsPathMeasure α β c lam).map
        (fun path (i : Fin 0) ↦ path (u i))) :=
      (Measure.isProbabilityMeasure_map_iff hm_rhs.aemeasurable).mpr inferInstance
    refine ⟨hm_lhs.aemeasurable, ?_⟩
    ext S _
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hS_univ : S = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
        rw [Subsingleton.elim y x]; exact hx
      rw [hS_univ, measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]
  · let F : Finset ℝ≥0 := Finset.univ.image u
    let k : ℕ := F.card
    have hk : 0 < k :=
      Finset.card_pos.mpr ⟨u ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let g : Fin k → ℝ≥0 := F.orderEmbOfFin rfl
    have hg_strict : StrictMono g := (F.orderEmbOfFin rfl).strictMono
    let v : Fin (k + 1) → ℝ :=
      fun j ↦ if _ : (j : ℕ) = 0 then 0 else lam (g ⟨(j : ℕ) - 1, by omega⟩ : ℝ)
    have hv_mono : Monotone v := Fin.monotone_iff_le_succ.mpr fun j ↦ by
      dsimp only [v]
      have hsucc : ((j.succ : Fin (k + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero j
      rw [dite_eq_right hsucc]
      by_cases h0 : (j : ℕ) = 0
      · rw [dite_eq_left (by simpa using h0)]
        exact hlam.nonneg (NNReal.coe_nonneg _)
      · rw [dite_eq_right (by simpa using h0)]
        exact (hlam.strictMonoOn (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
          (NNReal.coe_lt_coe.mpr (hg_strict (Fin.lt_def.mpr (by dsimp; omega))))).le
    have hcd_P := hasCondDistrib_mpps_increments hN₁ hind hξ.aemeasurable
      (ae_pos_of_hasLaw_stacyMeasure hξ) (by simp [v] : 0 ≤ v 0) hv_mono
    have hcd_Q := hasCondDistrib_mpps_increments hcan hind_can hξ_can.aemeasurable
      (ae_pos_of_hasLaw_stacyMeasure hξ_can) (by simp [v] : 0 ≤ v 0) hv_mono
    have hinc_eq :
        (P.map fun ω (j : Fin k) ↦
          N₁ (ξ ω * v j.succ).toNNReal ω - N₁ (ξ ω * v j.castSucc).toNNReal ω) =
        Q.map fun p (j : Fin k) ↦
          N_can (p.1 * v j.succ).toNNReal p - N_can (p.1 * v j.castSucc).toNNReal p := by
      have hsndP := congrArg Measure.snd hcd_P.map_eq
      have hsndQ := congrArg Measure.snd hcd_Q.map_eq
      rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        hcd_P.aemeasurable, Measure.snd_compProd, hξ.map_eq] at hsndP
      rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        hcd_Q.aemeasurable, Measure.snd_compProd, hξ_can.map_eq] at hsndQ
      exact hsndP.trans hsndQ.symm
    let idx (i : Fin m) : Fin k :=
      (F.orderIsoOfFin rfl).symm ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hidx_eq (i : Fin m) : g (idx i) = u i :=
      congrArg Subtype.val ((F.orderIsoOfFin rfl).apply_symm_apply _)
    let recSum : (Fin k → ℕ) → (Fin m → ℕ) :=
      fun d i ↦ ∑ j : Fin k with j ≤ idx i, d j
    have hrec_P : (fun ω i ↦ mppsProcess N₁ ξ lam (u i : ℝ) ω) =ᵐ[P]
        recSum ∘ (fun ω (j : Fin k) ↦
          N₁ (ξ ω * v j.succ).toNNReal ω - N₁ (ξ ω * v j.castSucc).toNNReal ω) := by
      filter_upwards [hN₁.ae_zero, hN₁.ae_monotone, ae_pos_of_hasLaw_stacyMeasure hξ] with
        ω h0 hmono hpos
      funext i
      dsimp only [Function.comp_apply, recSum]
      rw [mppsProcess_apply, ← hidx_eq i]
      obtain ⟨r, hr⟩ := idx i
      have htel (r : ℕ) (hr : r < k) :
          (∑ j : Fin k with j ≤ ⟨r, hr⟩,
            (N₁ (ξ ω * v j.succ).toNNReal ω - N₁ (ξ ω * v j.castSucc).toNNReal ω)) =
          N₁ (ξ ω * lam (g ⟨r, hr⟩ : ℝ)).toNNReal ω := by
        induction r with
        | zero =>
          have hset : ({j : Fin k | j ≤ ⟨0, hr⟩} : Finset (Fin k)) = {⟨0, hr⟩} := by
            ext j; simp [Fin.ext_iff, Fin.le_def]
          rw [hset, Finset.sum_singleton]
          have hv0 : v (⟨0, hr⟩ : Fin k).castSucc = 0 := by simp [v]
          have hv1 : v (⟨0, hr⟩ : Fin k).succ = lam (g ⟨0, hr⟩ : ℝ) := by simp [v]
          rw [hv0, hv1, mul_zero, Real.toNNReal_zero, h0, tsub_zero]
        | succ r ih =>
          have hr' : r < k := Nat.lt_of_succ_lt hr
          have hset : ({j : Fin k | j ≤ ⟨r + 1, hr⟩} : Finset (Fin k)) =
              insert ⟨r + 1, hr⟩ ({j : Fin k | j ≤ ⟨r, hr'⟩} : Finset (Fin k)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, Fin.le_def]; omega
          have hnot : (⟨r + 1, hr⟩ : Fin k) ∉ ({j : Fin k | j ≤ ⟨r, hr'⟩} : Finset (Fin k)) := by
            simp [Fin.le_def]
          rw [hset, Finset.sum_insert hnot, ih hr']
          have hcs : v (⟨r + 1, hr⟩ : Fin k).castSucc = lam (g ⟨r, hr'⟩ : ℝ) := by simp [v]
          have hsc : v (⟨r + 1, hr⟩ : Fin k).succ = lam (g ⟨r + 1, hr⟩ : ℝ) := by simp [v]
          rw [hcs, hsc]
          have hle : N₁ (ξ ω * lam (g ⟨r, hr'⟩ : ℝ)).toNNReal ω ≤
              N₁ (ξ ω * lam (g ⟨r + 1, hr⟩ : ℝ)).toNNReal ω :=
            hmono (Real.toNNReal_mono (mul_le_mul_of_nonneg_left
              ((hlam.strictMonoOn (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
                (NNReal.coe_lt_coe.mpr (hg_strict (Fin.lt_def.mpr (by dsimp; omega))))).le)
              hpos.le))
          exact Nat.sub_add_cancel hle
      exact (htel r hr).symm
    have hrec_Q : (fun p i ↦ mppsProcess N_can Prod.fst lam (u i : ℝ) p) =ᵐ[Q]
        recSum ∘ (fun p (j : Fin k) ↦
          N_can (p.1 * v j.succ).toNNReal p - N_can (p.1 * v j.castSucc).toNNReal p) := by
      filter_upwards [hcan.ae_zero, hcan.ae_monotone, ae_pos_of_hasLaw_stacyMeasure hξ_can] with
        p h0 hmono hpos
      funext i
      dsimp only [Function.comp_apply, recSum]
      rw [mppsProcess_apply, ← hidx_eq i]
      obtain ⟨r, hr⟩ := idx i
      have htel (r : ℕ) (hr : r < k) :
          (∑ j : Fin k with j ≤ ⟨r, hr⟩,
            (N_can (p.1 * v j.succ).toNNReal p - N_can (p.1 * v j.castSucc).toNNReal p)) =
          N_can (p.1 * lam (g ⟨r, hr⟩ : ℝ)).toNNReal p := by
        induction r with
        | zero =>
          have hset : ({j : Fin k | j ≤ ⟨0, hr⟩} : Finset (Fin k)) = {⟨0, hr⟩} := by
            ext j; simp [Fin.ext_iff, Fin.le_def]
          rw [hset, Finset.sum_singleton]
          have hv0 : v (⟨0, hr⟩ : Fin k).castSucc = 0 := by simp [v]
          have hv1 : v (⟨0, hr⟩ : Fin k).succ = lam (g ⟨0, hr⟩ : ℝ) := by simp [v]
          have hN0 : N_can 0 p = 0 := h0
          rw [hv0, hv1, mul_zero, Real.toNNReal_zero, hN0, tsub_zero]
        | succ r ih =>
          have hr' : r < k := Nat.lt_of_succ_lt hr
          have hset : ({j : Fin k | j ≤ ⟨r + 1, hr⟩} : Finset (Fin k)) =
              insert ⟨r + 1, hr⟩ ({j : Fin k | j ≤ ⟨r, hr'⟩} : Finset (Fin k)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, Fin.le_def]; omega
          have hnot : (⟨r + 1, hr⟩ : Fin k) ∉ ({j : Fin k | j ≤ ⟨r, hr'⟩} : Finset (Fin k)) := by
            simp [Fin.le_def]
          rw [hset, Finset.sum_insert hnot, ih hr']
          have hcs : v (⟨r + 1, hr⟩ : Fin k).castSucc = lam (g ⟨r, hr'⟩ : ℝ) := by simp [v]
          have hsc : v (⟨r + 1, hr⟩ : Fin k).succ = lam (g ⟨r + 1, hr⟩ : ℝ) := by simp [v]
          rw [hcs, hsc]
          have hle : N_can (p.1 * lam (g ⟨r, hr'⟩ : ℝ)).toNNReal p ≤
              N_can (p.1 * lam (g ⟨r + 1, hr⟩ : ℝ)).toNNReal p :=
            hmono (Real.toNNReal_mono (mul_le_mul_of_nonneg_left
              ((hlam.strictMonoOn (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
                (NNReal.coe_lt_coe.mpr (hg_strict (Fin.lt_def.mpr (by dsimp; omega))))).le)
              hpos.le))
          exact Nat.sub_add_cancel hle
      exact (htel r hr).symm
    have hmap_P_eq_Q :
        (P.map fun ω (i : Fin m) ↦ mppsProcess N₁ ξ lam (u i : ℝ) ω) =
        Q.map fun p (i : Fin m) ↦ mppsProcess N_can Prod.fst lam (u i : ℝ) p := by
      rw [Measure.map_congr hrec_P, Measure.map_congr hrec_Q,
        ← AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete (f := recSum)).aemeasurable
          hcd_P.aemeasurable_snd,
        ← AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete (f := recSum)).aemeasurable
          hcd_Q.aemeasurable_snd,
        hinc_eq]
    refine ⟨((Measurable.of_discrete (f := recSum)).aemeasurable.comp_aemeasurable
      hcd_P.aemeasurable_snd).congr hrec_P.symm, hmap_P_eq_Q.trans hmap_can⟩

/-- Finite-dimensional evaluation law of any `IsMPPSProcess M α β c lam P` on any nonnegative
time tuple `t : Fin m → ℝ`. -/
theorem isMPPSProcess_hasLaw_grid_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ → Ω → ℕ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hM : IsMPPSProcess M α β c lam P) {m : ℕ} {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    HasLaw (fun ω (i : Fin m) ↦ M (t i) ω)
      ((mppsPathMeasure α β c lam).map (fun path (i : Fin m) ↦ path (t i).toNNReal)) P := by
  obtain ⟨hα, hβ, hc, hlam, N₁, ξ, hN₁, hξ, hind, hae⟩ := isMPPSProcess_iff.mp hM
  let u : Fin m → ℝ≥0 := fun i ↦ (t i).toNNReal
  have hlaw := hasLaw_mppsProcess_nnreal_tuple hα hβ hc hlam hN₁ hξ hind m u
  have hae_eq : (fun ω (i : Fin m) ↦ mppsProcess N₁ ξ lam (u i : ℝ) ω) =ᵐ[P]
      fun ω (i : Fin m) ↦ M (t i) ω := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin m, M (t i) ω = mppsProcess N₁ ξ lam (t i) ω :=
      ae_all_iff.mpr fun i ↦ hae (t i) (ht i)
    refine hall.mono fun ω hω ↦ funext fun i ↦ ?_
    change mppsProcess N₁ ξ lam ((u i : ℝ)) ω = M (t i) ω
    rw [hω i]
    simp [u, Real.coe_toNNReal (t i) (ht i)]
  exact hlaw.congr hae_eq.symm

/-- Full path law identification for a direct `mppsProcess N₁ ξ lam` realization: if `N₁` is a
unit-rate homogeneous Poisson process independent of `ξ ∼ Stacy(α, β; c)`, then
`ω (t : ℝ≥0) ↦ mppsProcess N₁ ξ lam (t : ℝ) ω` has law `mppsPathMeasure α β c lam`. -/
theorem hasLaw_mppsPathMeasure_of_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) :
    HasLaw (fun ω (t : ℝ≥0) ↦ mppsProcess N₁ ξ lam (t : ℝ) ω)
      (mppsPathMeasure α β c lam) P := by
  have : IsProbabilityMeasure P := hN₁.isProbabilityMeasure
  let ξ' : Ω → ℝ := hξ.aemeasurable.mk ξ
  have hξ'_meas : Measurable ξ' := hξ.aemeasurable.measurable_mk
  have hξ_eq : ξ =ᵐ[P] ξ' := hξ.aemeasurable.ae_eq_mk
  have hmeas_mk : Measurable (fun ω (t : ℝ≥0) ↦ mppsProcess N₁ ξ' lam (t : ℝ) ω) := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    simp_rw [mppsProcess_apply]
    exact hN₁.measurable_uncurry.comp
      ((measurable_real_toNNReal.comp (hξ'_meas.mul_const (lam (t : ℝ)))).prodMk measurable_id)
  have hpath_ae : (fun ω (t : ℝ≥0) ↦ mppsProcess N₁ ξ lam (t : ℝ) ω) =ᵐ[P]
      fun ω (t : ℝ≥0) ↦ mppsProcess N₁ ξ' lam (t : ℝ) ω :=
    hξ_eq.mono fun ω hω ↦ by ext t; simp only [mppsProcess_apply, hω]
  have hmeas_path : AEMeasurable (fun ω (t : ℝ≥0) ↦ mppsProcess N₁ ξ lam (t : ℝ) ω) P :=
    hmeas_mk.aemeasurable.congr hpath_ae.symm
  refine ⟨hmeas_path, ?_⟩
  have : IsProbabilityMeasure (P.map (fun ω (t : ℝ≥0) ↦ mppsProcess N₁ ξ lam (t : ℝ) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_path).mpr inferInstance
  refine ext_of_generate_finite (measurableCylinders fun _ : ℝ≥0 ↦ ℕ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
    (by rw [measure_univ, measure_univ])
  rintro C hC
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  let e : (s → ℕ) ≃ (Fin s.card → ℕ) :=
    Equiv.piCongrLeft (fun _ ↦ ℕ) s.equivFin
  let u : Fin s.card → ℝ≥0 := fun i ↦ (s.equivFin.symm i : ℝ≥0)
  have he_pre : cylinder s S =
      (fun (path : ℝ≥0 → ℕ) (i : Fin s.card) ↦ path (u i)) ⁻¹' (e '' S) := by
    ext path
    simp only [mem_cylinder, mem_preimage, mem_image]
    constructor
    · intro hp
      refine ⟨s.restrict path, hp, ?_⟩
      funext i
      simp [e, u, Equiv.piCongrLeft]
    · rintro ⟨f, hf, hfe⟩
      have hsub : f = s.restrict path := by
        funext ⟨x, hx⟩
        have hx' := congrFun hfe (s.equivFin ⟨x, hx⟩)
        simpa [e, u, Equiv.piCongrLeft] using hx'
      rwa [← hsub]
  have hS_img : MeasurableSet (e '' S) := MeasurableSet.of_discrete
  have hu_law := hasLaw_mppsProcess_nnreal_tuple hα hβ hc hlam hN₁ hξ hind s.card u
  have heval_meas : Measurable (fun (path : ℝ≥0 → ℕ) (i : Fin s.card) ↦ path (u i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (u i)
  rw [he_pre, Measure.map_apply_of_aemeasurable hmeas_path (heval_meas hS_img),
    ← Measure.map_apply heval_meas hS_img, ← hu_law.map_eq,
    Measure.map_apply_of_aemeasurable hu_law.aemeasurable hS_img]
  rfl

/-! ### 2. Theorem 4(a) — Deterministic $s$-Fold Superposition -/

/-- **Theorem 4(a) (path-law form, lines 434–436)**: for conditionally independent homogeneous
Poisson processes `N_seq 0, N_seq 1, ...` given `ξ ∼ Stacy(α, β; c)` and `0 < s`, summing the
first `s` time-changed processes `(t ↦ ∑ j ∈ Finset.range s, N_seq j (lam t)₊)` has path law
`mppsPathMeasure α (β / s) c lam`. -/
theorem hasLaw_sum_mppsPathMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {N_seq : ℕ → ℝ≥0 → Ω → ℕ}
    {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (_hlam : IsTimeChangeFunction lam)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hN : HasCondDistrib (fun ω j u ↦ N_seq j u ω) ξ iidPoissonProcessSeqKernel P)
    {s : ℕ} (hs : 0 < s) :
    HasLaw (fun ω (t : ℝ≥0) ↦ ∑ j ∈ Finset.range s, N_seq j (lam (t : ℝ)).toNNReal ω)
      (mppsPathMeasure α (β / (s : ℝ)) c lam) P := by
  let sumFn : (ℕ → ℝ≥0 → ℕ) → (ℝ≥0 → ℕ) :=
    fun seq (t : ℝ≥0) ↦ ∑ j ∈ Finset.range s, seq j (lam (t : ℝ)).toNNReal
  have hsum_meas : Measurable sumFn := measurable_pi_iff.mpr fun t ↦
    Finset.measurable_sum (Finset.range s) fun j _ ↦
      (measurable_pi_apply (lam (t : ℝ)).toNNReal).comp (measurable_pi_apply j)
  refine ⟨hsum_meas.aemeasurable.comp_aemeasurable hN.aemeasurable_snd, ?_⟩
  have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hseq_law : P.map (fun ω j u ↦ N_seq j u ω) =
      (stacyMeasure α β c).bind iidPoissonProcessSeqKernel := by
    have hsnd := congrArg Measure.snd hN.map_eq
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      hN.aemeasurable, Measure.snd_compProd, hξ.map_eq] at hsnd
    exact hsnd
  have hcomp : (fun ω (t : ℝ≥0) ↦ ∑ j ∈ Finset.range s, N_seq j (lam (t : ℝ)).toNNReal ω) =
      sumFn ∘ (fun ω j u ↦ N_seq j u ω) := rfl
  let sum0 : (ℕ → ℝ≥0 → ℕ) → (ℝ≥0 → ℕ) := fun seq u ↦ ∑ j ∈ Finset.range s, seq j u
  let timeFn : (ℝ≥0 → ℕ) → (ℝ≥0 → ℕ) := fun path (t : ℝ≥0) ↦ path (lam (t : ℝ)).toNNReal
  have hsum0_meas : Measurable sum0 := measurable_pi_iff.mpr fun u ↦
    Finset.measurable_sum (Finset.range s) fun j _ ↦
      (measurable_pi_apply u).comp (measurable_pi_apply j)
  have htime_meas : Measurable timeFn :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (lam (t : ℝ)).toNNReal
  have hsplit : sumFn = timeFn ∘ sum0 := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hsum_meas.aemeasurable hN.aemeasurable_snd,
    hseq_law, hsplit, ← Measure.map_map htime_meas hsum0_meas,
    Measure.map_bind (m := stacyMeasure α β c) iidPoissonProcessSeqKernel.measurable.aemeasurable
      hsum0_meas.aemeasurable]
  have hker : ((stacyMeasure α β c).bind
        (fun x ↦ (iidPoissonProcessSeqKernel x).map sum0)) =
      (stacyMeasure α (β / (s : ℝ)) c).bind poissonProcessPathKernel := by
    have hae : (fun x ↦ (iidPoissonProcessSeqKernel x).map sum0) =ᵐ[stacyMeasure α β c]
        fun x ↦ poissonProcessPathKernel ((s : ℝ) * x) :=
      (ae_pos_stacyMeasure α β c).mono fun x hx ↦ map_sum_iidPoissonProcessSeqKernel hs hx
    rw [Measure.bind_congr_right hae, ← stacyMeasure_map_const_mul α β c hs_pos,
      Measure.bind_map (measurable_const_mul (s : ℝ)).aemeasurable
        poissonProcessPathKernel.measurable.aemeasurable]
  rw [hker, mppsPathMeasure_of_valid hα (div_pos hβ hs_pos) hc lam]

/-- **Theorem 4(a) (finite-dimensional distribution equality, lines 434–436)**:
for any `IsMPPSProcess M α (β / s) c lam P'`, the finite-dimensional distributions of
`∑ j ∈ Finset.range s, N_seq j (lam (t i))₊` agree with those of `M` on every nonnegative time
tuple `t : Fin m → ℝ`. -/
theorem identDistrib_sum_mpps_of_isMPPSProcess
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {N_seq : ℕ → ℝ≥0 → Ω → ℕ} {M : ℝ → Ω' → ℕ}
    {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hN : HasCondDistrib (fun ω j u ↦ N_seq j u ω) ξ iidPoissonProcessSeqKernel P)
    {s : ℕ} (hs : 0 < s)
    (hM : IsMPPSProcess M α (β / (s : ℝ)) c lam P')
    {m : ℕ} {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    IdentDistrib
      (fun ω (i : Fin m) ↦ ∑ j ∈ Finset.range s, N_seq j (lam (t i)).toNNReal ω)
      (fun ω' (i : Fin m) ↦ M (t i) ω') P P' := by
  have hpath := hasLaw_sum_mppsPathMeasure hα hβ hc hlam hξ hN hs
  let evalT : (ℝ≥0 → ℕ) → (Fin m → ℕ) := fun path i ↦ path (t i).toNNReal
  have hevalT_meas : Measurable evalT :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (t i).toNNReal
  have hL : HasLaw (fun ω (i : Fin m) ↦ ∑ j ∈ Finset.range s, N_seq j (lam (t i)).toNNReal ω)
      ((mppsPathMeasure α (β / (s : ℝ)) c lam).map evalT) P := by
    have hcomp := HasLaw.comp ⟨hevalT_meas.aemeasurable, rfl⟩ hpath
    refine hcomp.congr (ae_of_all _ fun ω ↦ funext fun i ↦ ?_)
    dsimp only [Function.comp_apply, evalT]
    rw [Real.coe_toNNReal (t i) (ht i)]
  exact hL.identDistrib (isMPPSProcess_hasLaw_grid_eval hM ht)

/-! ### 3. Theorem 4(b) — Random-Index Superposition -/

/-- **Theorem 4(b) (random-sum mixture path law, lines 437–440)**: for a positive natural random
variable `η` (a.e. measurable and taking positive integer values a.s.) independent of `(ξ, N_seq)`,
summing the first `η` conditionally independent Poisson processes along `lam` has path law
`(P.map η).bind (mppsScaleKernel α β c lam)`. -/
theorem hasLaw_randomSum_mppsScaleKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {N_seq : ℕ → ℝ≥0 → Ω → ℕ} {η : Ω → ℕ}
    {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hN : HasCondDistrib (fun ω j u ↦ N_seq j u ω) ξ iidPoissonProcessSeqKernel P)
    (hη_meas : AEMeasurable η P)
    (hη_pos : ∀ᵐ ω ∂P, 0 < η ω)
    (hη_indep : IndepFun η (fun ω ↦ (ξ ω, fun j u ↦ N_seq j u ω)) P) :
    HasLaw (fun ω (t : ℝ≥0) ↦ ∑ j ∈ Finset.range (η ω), N_seq j (lam (t : ℝ)).toNNReal ω)
      ((P.map η).bind (mppsScaleKernel α β c lam)) P := by
  let η_mk : Ω → ℕ := hη_meas.mk η
  have hη_mk_meas : Measurable η_mk := hη_meas.measurable_mk
  have hη_ae : η =ᵐ[P] η_mk := hη_meas.ae_eq_mk
  have hN_meas : AEMeasurable (fun ω j u ↦ N_seq j u ω) P := hN.aemeasurable_snd
  let N_mk : Ω → (ℕ → ℝ≥0 → ℕ) := hN_meas.mk _
  have hN_mk_meas : Measurable N_mk := hN_meas.measurable_mk
  have hN_ae : (fun ω j u ↦ N_seq j u ω) =ᵐ[P] N_mk := hN_meas.ae_eq_mk
  let sumFn (s : ℕ) : (ℕ → ℝ≥0 → ℕ) → (ℝ≥0 → ℕ) :=
    fun seq (t : ℝ≥0) ↦ ∑ j ∈ Finset.range s, seq j (lam (t : ℝ)).toNNReal
  have hsumFn_meas (s : ℕ) : Measurable (sumFn s) := measurable_pi_iff.mpr fun t ↦
    Finset.measurable_sum (Finset.range s) fun j _ ↦
      (measurable_pi_apply (lam (t : ℝ)).toNNReal).comp (measurable_pi_apply j)
  let evalSum : ℕ × (ℕ → ℝ≥0 → ℕ) → (ℝ≥0 → ℕ) := fun q ↦ sumFn q.1 q.2
  have hevalSum_meas : Measurable evalSum :=
    measurable_from_prod_countable_right (fun s ↦ hsumFn_meas s)
  let Y_mk : Ω → (ℝ≥0 → ℕ) := fun ω ↦ sumFn (η_mk ω) (N_mk ω)
  have hY_mk_meas : Measurable Y_mk := hevalSum_meas.comp (hη_mk_meas.prodMk hN_mk_meas)
  let Y : Ω → (ℝ≥0 → ℕ) :=
    fun ω (t : ℝ≥0) ↦ ∑ j ∈ Finset.range (η ω), N_seq j (lam (t : ℝ)).toNNReal ω
  have hY_ae : Y =ᵐ[P] Y_mk := (hη_ae.and hN_ae).mono fun ω ⟨h1, h2⟩ ↦ by
    ext t
    simp only [Y, Y_mk, sumFn, h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrFun (congrFun h2 j) (lam (t : ℝ)).toNNReal
  have hY_meas : AEMeasurable Y P := hY_mk_meas.aemeasurable.congr hY_ae.symm
  refine ⟨hY_meas, ?_⟩
  rw [Measure.map_congr hY_ae, Measure.map_congr hη_ae]
  have hind_mk : IndepFun η_mk N_mk P :=
    (hη_indep.comp measurable_id measurable_snd).congr hη_ae hN_ae
  ext S hS
  rw [Measure.map_apply hY_mk_meas hS,
    Measure.bind_apply hS (mppsScaleKernel α β c lam).measurable.aemeasurable]
  have hunion : Y_mk ⁻¹' S = ⋃ s : ℕ, (η_mk ⁻¹' {s}) ∩ (sumFn s ∘ N_mk) ⁻¹' S := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff,
      Function.comp_apply, Y_mk]
    exact ⟨fun h ↦ ⟨η_mk ω, rfl, h⟩, fun ⟨s, hs, h⟩ ↦ hs ▸ h⟩
  have hdisj : Pairwise (fun s₁ s₂ ↦
      Disjoint ((η_mk ⁻¹' {s₁}) ∩ (sumFn s₁ ∘ N_mk) ⁻¹' S)
        ((η_mk ⁻¹' {s₂}) ∩ (sumFn s₂ ∘ N_mk) ⁻¹' S)) := fun s₁ s₂ hne ↦
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hm_piece (s : ℕ) : MeasurableSet ((η_mk ⁻¹' {s}) ∩ (sumFn s ∘ N_mk) ⁻¹' S) :=
    (hη_mk_meas (measurableSet_singleton s)).inter (((hsumFn_meas s).comp hN_mk_meas) hS)
  rw [hunion, measure_iUnion hdisj hm_piece]
  have hrhs_tsum : (∫⁻ s : ℕ, mppsScaleKernel α β c lam s S ∂(P.map η_mk)) =
      ∑' s : ℕ, P (η_mk ⁻¹' {s}) * mppsScaleKernel α β c lam s S := by
    rw [lintegral_countable' (fun s ↦ mppsScaleKernel α β c lam s S)]
    refine tsum_congr fun s ↦ ?_
    rw [Measure.map_apply hη_mk_meas (measurableSet_singleton s), mul_comm]
  rw [hrhs_tsum]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : 0 < s
  · have hsum_law := hasLaw_sum_mppsPathMeasure hα hβ hc hlam hξ hN hs
    have hcomp_ae : (sumFn s ∘ N_mk) =ᵐ[P]
        fun ω (t : ℝ≥0) ↦ ∑ j ∈ Finset.range s, N_seq j (lam (t : ℝ)).toNNReal ω :=
      hN_ae.symm.mono fun ω hω ↦ by
        ext t; simp only [Function.comp_apply, sumFn]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact congrFun (congrFun hω j) (lam (t : ℝ)).toNNReal
    have hlaw_eq : P ((sumFn s ∘ N_mk) ⁻¹' S) = mppsPathMeasure α (β / (s : ℝ)) c lam S := by
      have hmap_comp : P.map (sumFn s ∘ N_mk) =
          P.map (fun ω (t : ℝ≥0) ↦ ∑ j ∈ Finset.range s, N_seq j (lam (t : ℝ)).toNNReal ω) :=
        Measure.map_congr hcomp_ae
      rw [← Measure.map_apply ((hsumFn_meas s).comp hN_mk_meas) hS, hmap_comp, hsum_law.map_eq]
    have hind_s : IndepFun η_mk (sumFn s ∘ N_mk) P :=
      hind_mk.comp measurable_id (hsumFn_meas s)
    have h1 := indepFun_iff_measure_inter_preimage_eq_mul.mp hind_s
      ({s} : Set ℕ) S (measurableSet_singleton s) hS
    rw [h1, hlaw_eq, mppsScaleKernel_of_pos _ _ _ _ hs]
  · obtain rfl : s = 0 := Nat.eq_zero_of_not_pos hs
    have hη_mk_pos : ∀ᵐ ω ∂P, 0 < η_mk ω := hη_pos.congr (hη_ae.mono fun _ h ↦ by rw [h])
    have hη0 : P (η_mk ⁻¹' {0}) = 0 := by
      rw [show η_mk ⁻¹' {0} = {ω | ¬ 0 < η_mk ω} by ext ω; simp]
      exact ae_iff.mp hη_mk_pos
    have hzero_lhs : P (η_mk ⁻¹' {0} ∩ (fun ω ↦ sumFn 0 (N_mk ω)) ⁻¹' S) = 0 :=
      measure_mono_null Set.inter_subset_left hη0
    change P (η_mk ⁻¹' {0} ∩ (fun ω ↦ sumFn 0 (N_mk ω)) ⁻¹' S) =
      P (η_mk ⁻¹' {0}) * mppsScaleKernel α β c lam 0 S
    rw [hzero_lhs, hη0, zero_mul]

/-- **Theorem 4(b) (coupled process path equality, lines 437–440)**: if `(η', M_rand)` on `(Ω', P')`
has `IdentDistrib η η' P P'` and
`HasCondDistrib (fun ω' t ↦ M_rand t ω') η' (mppsScaleKernel α β c lam) P'`,
then the random superposition `∑_{j < η} N_seq j (lam t)₊` has the same full path distribution as
`M_rand`. -/
theorem identDistrib_randomSum_mpps
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → ℝ} {N_seq : ℕ → ℝ≥0 → Ω → ℕ} {η : Ω → ℕ}
    {η' : Ω' → ℕ} {M_rand : ℝ → Ω' → ℕ}
    {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hN : HasCondDistrib (fun ω j u ↦ N_seq j u ω) ξ iidPoissonProcessSeqKernel P)
    (hη_meas : AEMeasurable η P)
    (hη_pos : ∀ᵐ ω ∂P, 0 < η ω)
    (hη_indep : IndepFun η (fun ω ↦ (ξ ω, fun j u ↦ N_seq j u ω)) P)
    (hη_eq : IdentDistrib η η' P P')
    (hM_rand : HasCondDistrib (fun ω' (t : ℝ≥0) ↦ M_rand (t : ℝ) ω') η'
      (mppsScaleKernel α β c lam) P') :
    IdentDistrib
      (fun ω (t : ℝ≥0) ↦ ∑ j ∈ Finset.range (η ω), N_seq j (lam (t : ℝ)).toNNReal ω)
      (fun ω' (t : ℝ≥0) ↦ M_rand (t : ℝ) ω') P P' := by
  have hL := hasLaw_randomSum_mppsScaleKernel hα hβ hc hlam hξ hN hη_meas hη_pos hη_indep
  have hR_map : P'.map (fun ω' (t : ℝ≥0) ↦ M_rand (t : ℝ) ω') =
      (P.map η).bind (mppsScaleKernel α β c lam) := by
    have hsnd := congrArg Measure.snd hM_rand.map_eq
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      hM_rand.aemeasurable, Measure.snd_compProd, ← hη_eq.map_eq] at hsnd
    exact hsnd
  exact hL.identDistrib ⟨hM_rand.aemeasurable_snd, hR_map⟩

/-- **Theorem 4(b) (finite-dimensional distribution equality, lines 437–440)**:
for every nonnegative time tuple `t : Fin m → ℝ`, the finite-dimensional distributions of the
random-index superposition `∑_{j < η} N_seq j (lam (t i))₊` agree with those of `M_rand`. -/
theorem identDistrib_fdd_randomSum_mpps
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → ℝ} {N_seq : ℕ → ℝ≥0 → Ω → ℕ} {η : Ω → ℕ}
    {η' : Ω' → ℕ} {M_rand : ℝ → Ω' → ℕ}
    {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam : IsTimeChangeFunction lam)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hN : HasCondDistrib (fun ω j u ↦ N_seq j u ω) ξ iidPoissonProcessSeqKernel P)
    (hη_meas : AEMeasurable η P)
    (hη_pos : ∀ᵐ ω ∂P, 0 < η ω)
    (hη_indep : IndepFun η (fun ω ↦ (ξ ω, fun j u ↦ N_seq j u ω)) P)
    (hη_eq : IdentDistrib η η' P P')
    (hM_rand : HasCondDistrib (fun ω' (t : ℝ≥0) ↦ M_rand (t : ℝ) ω') η'
      (mppsScaleKernel α β c lam) P')
    {m : ℕ} {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    IdentDistrib
      (fun ω (i : Fin m) ↦ ∑ j ∈ Finset.range (η ω), N_seq j (lam (t i)).toNNReal ω)
      (fun ω' (i : Fin m) ↦ M_rand (t i) ω') P P' := by
  have hid := identDistrib_randomSum_mpps hα hβ hc hlam hξ hN hη_meas hη_pos hη_indep hη_eq hM_rand
  let evalT : (ℝ≥0 → ℕ) → (Fin m → ℕ) := fun path i ↦ path (t i).toNNReal
  have hevalT_meas : Measurable evalT :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (t i).toNNReal
  have hcomp := hid.comp hevalT_meas
  have h1 : (evalT ∘ fun ω (u : ℝ≥0) ↦ ∑ j ∈ Finset.range (η ω), N_seq j (lam (u : ℝ)).toNNReal ω) =
      fun ω (i : Fin m) ↦ ∑ j ∈ Finset.range (η ω), N_seq j (lam (t i)).toNNReal ω := by
    ext ω i; simp [evalT, Real.coe_toNNReal (t i) (ht i)]
  have h2 : (evalT ∘ fun ω' (u : ℝ≥0) ↦ M_rand (u : ℝ) ω') =
      fun ω' (i : Fin m) ↦ M_rand (t i) ω' := by
    ext ω' i; simp [evalT, Real.coe_toNNReal (t i) (ht i)]
  rwa [h1, h2] at hcomp

/-! ### 4. Concrete Intended-Domain Model Witness and Dependent-$\eta$ Erratum Counterexample -/

/-- Product probability measure on `(ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ` carrying a Stacy intensity `ξ`,
conditionally independent homogeneous Poisson processes `N_seq`, and an independent random index
`η` taking values `1` and `2` equally often (`α = 1`, `β = 2`, `c = 1`, `lam = id`). -/
def theorem4WitnessSpaceMeasure : Measure ((ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ) :=
  (stacyMeasure 1 2 1 ⊗ₘ iidPoissonProcessSeqKernel).prod
    ((1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2)

/-- Coupled target probability measure on `ℕ × (ℝ≥0 → ℕ)` carrying a random index `η'` with law
`1/2 δ₁ + 1/2 δ₂` and a conditionally `mppsScaleKernel 1 2 1 id`-distributed path `M_rand`. -/
def theorem4CoupledWitnessMeasure : Measure (ℕ × (ℝ≥0 → ℕ)) :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) ⊗ₘ
    mppsScaleKernel 1 2 1 id

/-- **Concrete non-degenerate model witness for Theorems 4(a) and 4(b)**: exhibits concrete objects
`(ξ, N_seq, η)` on `theorem4WitnessSpaceMeasure` and `(η', M_rand)` on
`theorem4CoupledWitnessMeasure` jointly satisfying all hypotheses of Theorems 4(a) and 4(b)
(`α = 1`, `β = 2`, `c = 1`, `lam = id`). -/
theorem theorem4_concrete_witness :
    let P := theorem4WitnessSpaceMeasure
    let P' := theorem4CoupledWitnessMeasure
    let ξ : (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ → ℝ := fun q ↦ q.1.1
    let N_seq : ℕ → ℝ≥0 → (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ → ℕ := fun j u q ↦ q.1.2 j u
    let η : (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ → ℕ := Prod.snd
    let η' : ℕ × (ℝ≥0 → ℕ) → ℕ := Prod.fst
    let M_rand : ℝ → ℕ × (ℝ≥0 → ℕ) → ℕ := fun t p ↦ p.2 t.toNNReal
    IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧
      HasLaw ξ (stacyMeasure 1 2 1) P ∧
      HasCondDistrib (fun q j u ↦ N_seq j u q) ξ iidPoissonProcessSeqKernel P ∧
      (∀ᵐ q ∂P, 0 < η q) ∧
      IndepFun η (fun q ↦ (ξ q, fun j u ↦ N_seq j u q)) P ∧
      IdentDistrib η η' P P' ∧
      HasCondDistrib (fun p (t : ℝ≥0) ↦ M_rand (t : ℝ) p) η' (mppsScaleKernel 1 2 1 id) P' ∧
      HasLaw (fun q (t : ℝ≥0) ↦ ∑ j ∈ Finset.range 2, N_seq j (id (t : ℝ)).toNNReal q)
        (mppsPathMeasure 1 (2 / (2 : ℝ)) 1 id) P ∧
      IdentDistrib
        (fun q (t : ℝ≥0) ↦ ∑ j ∈ Finset.range (η q), N_seq j (id (t : ℝ)).toNNReal q)
        (fun p (t : ℝ≥0) ↦ M_rand (t : ℝ) p) P P' := by
  have : IsProbabilityMeasure (stacyMeasure 1 2 1) :=
    isProbabilityMeasure_stacyMeasure zero_lt_one (by norm_num) one_ne_zero
  have : IsProbabilityMeasure (stacyMeasure 1 2 1 ⊗ₘ iidPoissonProcessSeqKernel) := inferInstance
  have hν_prob : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) := by
    refine ⟨by
      simp only [FunLike.coe_add, Pi.add_apply, smul_apply, Measure.dirac_apply, mem_univ,
        indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1⟩
  have hP_prob : IsProbabilityMeasure theorem4WitnessSpaceMeasure := by
    unfold theorem4WitnessSpaceMeasure; infer_instance
  have hP'_prob : IsProbabilityMeasure theorem4CoupledWitnessMeasure := by
    unfold theorem4CoupledWitnessMeasure; infer_instance
  let P := theorem4WitnessSpaceMeasure
  let P' := theorem4CoupledWitnessMeasure
  let ξ : (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ → ℝ := fun q ↦ q.1.1
  let N_seq : ℕ → ℝ≥0 → (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ → ℕ := fun j u q ↦ q.1.2 j u
  let η : (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ → ℕ := Prod.snd
  let η' : ℕ × (ℝ≥0 → ℕ) → ℕ := Prod.fst
  let M_rand : ℝ → ℕ × (ℝ≥0 → ℕ) → ℕ := fun t p ↦ p.2 t.toNNReal
  have hfst : MeasurePreserving Prod.fst P (stacyMeasure 1 2 1 ⊗ₘ iidPoissonProcessSeqKernel) :=
    MeasureTheory.measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd P
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
    MeasureTheory.measurePreserving_snd
  have hξ_law : HasLaw ξ (stacyMeasure 1 2 1) P := by
    refine ⟨(measurable_fst.comp measurable_fst).aemeasurable, ?_⟩
    rw [show ξ = Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst,
      hfst.map_eq]
    exact Measure.fst_compProd (stacyMeasure 1 2 1) iidPoissonProcessSeqKernel
  have hN_cd : HasCondDistrib (fun q j u ↦ N_seq j u q) ξ iidPoissonProcessSeqKernel P := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    have hcomp_eq : (fun q : (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ ↦ (ξ q, fun j u ↦ N_seq j u q)) =
        Prod.fst := rfl
    rw [hcomp_eq, hfst.map_eq, hξ_law.map_eq]
  have hη_pos : ∀ᵐ q ∂P, 0 < η q := by
    rw [ae_iff]
    have hsub : {q : (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ | ¬ 0 < η q} = Prod.snd ⁻¹' {0} := by
      ext q; simp [η]
    rw [hsub, ← Measure.map_apply measurable_snd (measurableSet_singleton 0), hsnd.map_eq]
    simp
  have hη_indep : IndepFun η (fun q ↦ (ξ q, fun j u ↦ N_seq j u q)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable, hsnd.map_eq, hfst.map_eq]
    have hprod_id : P.map (fun q : (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ ↦ (q.1, q.2)) = P := Measure.map_id
    have hswap_eq : (fun q : (ℝ × (ℕ → ℝ≥0 → ℕ)) × ℕ ↦ (η q, (ξ q, fun j u ↦ N_seq j u q))) =
        Prod.swap ∘ (fun q ↦ (q.1, q.2)) := rfl
    rw [hswap_eq, ← Measure.map_map measurable_swap (measurable_fst.prodMk measurable_snd),
      hprod_id, show P = (stacyMeasure 1 2 1 ⊗ₘ iidPoissonProcessSeqKernel).prod
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) from rfl,
      Measure.prod_swap]
  have hη_eq : IdentDistrib η η' P P' :=
    ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, by
      rw [hsnd.map_eq]; exact (Measure.fst_compProd _ _).symm⟩
  have hM_cd : HasCondDistrib (fun p (t : ℝ≥0) ↦ M_rand (t : ℝ) p) η'
      (mppsScaleKernel 1 2 1 id) P' := by
    have hpair : (fun p : ℕ × (ℝ≥0 → ℕ) ↦ (η' p, fun (t : ℝ≥0) ↦ M_rand (t : ℝ) p)) = id := by
      ext p t <;> simp [η', M_rand]
    refine ⟨measurable_id.aemeasurable.congr (ae_of_all _ fun p ↦ (congrFun hpair p).symm), ?_⟩
    rw [hpair, Measure.map_id]
    change theorem4CoupledWitnessMeasure = P'.map Prod.fst ⊗ₘ mppsScaleKernel 1 2 1 id
    rw [show P'.map Prod.fst =
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) from
        Measure.fst_compProd _ _]
    rfl
  exact ⟨hP_prob, hP'_prob, hξ_law, hN_cd, hη_pos, hη_indep, hη_eq, hM_cd,
    hasLaw_sum_mppsPathMeasure zero_lt_one (by norm_num) one_ne_zero isTimeChangeFunction_id
      hξ_law hN_cd (by norm_num),
    identDistrib_randomSum_mpps zero_lt_one (by norm_num) one_ne_zero isTimeChangeFunction_id
      hξ_law hN_cd measurable_snd.aemeasurable hη_pos hη_indep hη_eq hM_cd⟩

/-- **Erratum counterexample for dependent $\eta$ in Theorem 4(b) (lines 437–440)**:
on `P = stacyMeasure 1 1 1 ⊗ₘ iidPoissonProcessSeqKernel` (`α = 1`, `β = 1`, `c = 1`, `lam = id`),
letting `ξ = Prod.fst`, `N_seq j u p = p.2 j u`, and `η p := if N_seq 0 1 p = 0 then 2 else 1`
(which satisfies `∀ p, 0 < η p` but depends on `N_seq`), we have
`P.real {p | ∑ j ∈ Finset.range (η p), N_seq j 1 p = 0} = 1 / 3`, whereas the
`mppsScaleKernel`-mixture assigns `{path | path 1 = 0}` probability `5 / 12 ≠ 1 / 3`. Thus
`¬ HasLaw (fun p t ↦ ∑ j ∈ Finset.range (η p), N_seq j t p)` for
`(P.map η).bind (mppsScaleKernel 1 1 1 id)` under `P`. -/
theorem erratum_theorem4b_dependent_eta_counterexample :
    let P := stacyMeasure 1 1 1 ⊗ₘ iidPoissonProcessSeqKernel
    let ξ : ℝ × (ℕ → ℝ≥0 → ℕ) → ℝ := Prod.fst
    let N_seq : ℕ → ℝ≥0 → ℝ × (ℕ → ℝ≥0 → ℕ) → ℕ := fun j u p ↦ p.2 j u
    let η : ℝ × (ℕ → ℝ≥0 → ℕ) → ℕ := fun p ↦ if N_seq 0 1 p = 0 then 2 else 1
    IsProbabilityMeasure P ∧
      HasLaw ξ (stacyMeasure 1 1 1) P ∧
      HasCondDistrib (fun p j u ↦ N_seq j u p) ξ iidPoissonProcessSeqKernel P ∧
      (∀ p, 0 < η p) ∧
      P.real {p | ∑ j ∈ Finset.range (η p), N_seq j 1 p = 0} = 1 / 3 ∧
      ((P.map η).bind (mppsScaleKernel 1 1 1 id)).real {path | path 1 = 0} = 5 / 12 ∧
      P.real {p | ∑ j ∈ Finset.range (η p), N_seq j 1 p = 0} ≠
        ((P.map η).bind (mppsScaleKernel 1 1 1 id)).real {path | path 1 = 0} ∧
      ¬ HasLaw (fun p (t : ℝ≥0) ↦ ∑ j ∈ Finset.range (η p), N_seq j t p)
          ((P.map η).bind (mppsScaleKernel 1 1 1 id)) P := by
  have : IsProbabilityMeasure (stacyMeasure 1 1 1) :=
    isProbabilityMeasure_stacyMeasure zero_lt_one zero_lt_one one_ne_zero
  have : IsProbabilityMeasure (stacyMeasure 1 1 1 ⊗ₘ iidPoissonProcessSeqKernel) := inferInstance
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P := stacyMeasure 1 1 1 ⊗ₘ iidPoissonProcessSeqKernel
  let ξ : ℝ × (ℕ → ℝ≥0 → ℕ) → ℝ := Prod.fst
  let N_seq : ℕ → ℝ≥0 → ℝ × (ℕ → ℝ≥0 → ℕ) → ℕ := fun j u p ↦ p.2 j u
  let η : ℝ × (ℕ → ℝ≥0 → ℕ) → ℕ := fun p ↦ if N_seq 0 1 p = 0 then 2 else 1
  have hξ_law : HasLaw ξ (stacyMeasure 1 1 1) P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩
  have hN_cd : HasCondDistrib (fun p j u ↦ N_seq j u p) ξ iidPoissonProcessSeqKernel P := by
    refine ⟨measurable_id.aemeasurable, ?_⟩
    have hid_map : P.map (fun p : ℝ × (ℕ → ℝ≥0 → ℕ) ↦ (ξ p, fun j u ↦ N_seq j u p)) = P :=
      Measure.map_id
    rw [hid_map, hξ_law.map_eq]
  have hη_pos : ∀ p, 0 < η p := fun p ↦ by dsimp only [η]; split_ifs <;> norm_num
  have hker_eval {x : ℝ} (hx : 0 < x) (j : ℕ) :
      ((iidPoissonProcessSeqKernel x).map fun seq : ℕ → ℝ≥0 → ℕ ↦ seq j 1) =
        poissonMeasure x.toNNReal := by
    let Φ : (ℕ → ℝ) → (ℝ≥0 → ℕ) :=
      fun e t ↦ TauCeti.Probability.renewalCountNat (fun n d ↦ (d n).toNNReal) (x.toNNReal * t) e
    have hΦ : Measurable Φ := measurable_pi_iff.mpr fun t ↦
      TauCeti.Probability.measurable_renewalCountNat
        (fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)) (x.toNNReal * t)
    have hproj_law : ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
        (fun e : ℕ → ℝ ↦ Φ e 1)) = poissonMeasure x.toNNReal := by
      simpa [Φ, mul_one] using
        (isHomogeneousPoissonProcess_canExpBase.hasLaw (x.toNNReal * 1)).map_eq
    rw [iidPoissonProcessSeqKernel_of_pos hx,
      show (fun seq : ℕ → ℝ≥0 → ℕ ↦ seq j 1) =
        (fun path : ℝ≥0 → ℕ ↦ path 1) ∘ (fun seq ↦ seq j) from rfl,
      ← Measure.map_map (measurable_pi_apply 1) (measurable_pi_apply j),
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonProcessPathKernel x) j).map_eq,
      poissonProcessPathKernel_of_pos hx, Measure.map_map (measurable_pi_apply 1) hΦ]
    exact hproj_law
  have hker_pair {x : ℝ} (hx : 0 < x) :
      ((iidPoissonProcessSeqKernel x).map fun seq : ℕ → ℝ≥0 → ℕ ↦ (seq 0 1, seq 1 1)) =
        (poissonMeasure x.toNNReal).prod (poissonMeasure x.toNNReal) := by
    let Q := Measure.infinitePi fun _ : ℕ ↦ poissonProcessPathKernel x
    have h01 : IndepFun (fun seq : ℕ → ℝ≥0 → ℕ ↦ seq 0 1)
        (fun seq : ℕ → ℝ≥0 → ℕ ↦ seq 1 1) Q :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ poissonProcessPathKernel x)
        (X := fun _ (path : ℝ≥0 → ℕ) ↦ path 1) (fun _ ↦ measurable_pi_apply 1)).indepFun
        (by decide : (0 : ℕ) ≠ 1)
    have hprod_eq := h01.map_prod_eq_prod_map_map
      ((measurable_pi_apply 1).comp (measurable_pi_apply 0)).aemeasurable
      ((measurable_pi_apply 1).comp (measurable_pi_apply 1)).aemeasurable
    rw [iidPoissonProcessSeqKernel_of_pos hx]
    change Q.map (fun seq ↦ (seq 0 1, seq 1 1)) =
      (poissonMeasure x.toNNReal).prod (poissonMeasure x.toNNReal)
    have hq0 : Q.map (fun seq : ℕ → ℝ≥0 → ℕ ↦ seq 0 1) = poissonMeasure x.toNNReal := by
      simpa [iidPoissonProcessSeqKernel_of_pos hx] using hker_eval hx 0
    have hq1 : Q.map (fun seq : ℕ → ℝ≥0 → ℕ ↦ seq 1 1) = poissonMeasure x.toNNReal := by
      simpa [iidPoissonProcessSeqKernel_of_pos hx] using hker_eval hx 1
    calc Q.map (fun seq : ℕ → ℝ≥0 → ℕ ↦ (seq 0 1, seq 1 1))
        = (Q.map fun seq ↦ seq 0 1).prod (Q.map fun seq ↦ seq 1 1) := hprod_eq
      _ = (poissonMeasure x.toNNReal).prod (poissonMeasure x.toNNReal) := by rw [hq0, hq1]
  have hstacy_lap {a : ℝ} (ha : 0 < a) :
      ∫ x, Real.exp (-(a * x)) ∂(stacyMeasure 1 1 1) = 1 / (1 + a) := by
    rw [integral_exp_neg_mul_stacyMeasure zero_lt_one zero_lt_one one_ne_zero ha,
      abs_one, Real.Gamma_one, div_one, one_mul, div_one,
      show -(1 : ℝ) * 1 = -1 by ring]
    have hk : Real.kratzel (-1) (-1) a = (1 + a) ^ (-1 : ℝ) * Real.Gamma 1 := by
      simpa using Real.kratzel_neg_one_left (ν := -1) (x := a) (by linarith) (by norm_num)
    rw [hk, Real.Gamma_one, mul_one, Real.rpow_neg_one, one_div]
  have hstacy_lap_real {a : ℝ} (ha : 0 < a) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x))) ∂(stacyMeasure 1 1 1)).toReal = 1 / (1 + a) := by
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-(a * x))) (stacyMeasure 1 1 1) :=
      integrable_exp_neg_mul_stacyMeasure 1 1 1 ha.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (Real.exp_pos _).le), hstacy_lap ha]
  have hLHS : P.real {p | ∑ j ∈ Finset.range (η p), N_seq j 1 p = 0} = 1 / 3 := by
    have hset : {p : ℝ × (ℕ → ℝ≥0 → ℕ) | ∑ j ∈ Finset.range (η p), N_seq j 1 p = 0} =
        {p | N_seq 0 1 p = 0 ∧ N_seq 1 1 p = 0} := by
      ext p
      simp only [mem_ofPred_eq, η, N_seq]
      split_ifs with h0
      · simp [Finset.sum_range_succ, h0]
      · simp [Finset.range_one, h0]
    have hm_set : MeasurableSet {p : ℝ × (ℕ → ℝ≥0 → ℕ) | N_seq 0 1 p = 0 ∧ N_seq 1 1 p = 0} :=
      ((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp measurable_snd)
        (measurableSet_singleton 0)).inter
        ((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp measurable_snd)
        (measurableSet_singleton 0))
    rw [hset, measureReal_def, Measure.compProd_apply hm_set]
    have hl : (∫⁻ x, iidPoissonProcessSeqKernel x
          (Prod.mk x ⁻¹' {p | N_seq 0 1 p = 0 ∧ N_seq 1 1 p = 0}) ∂stacyMeasure 1 1 1) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(2 * x))) ∂stacyMeasure 1 1 1 := by
      refine lintegral_congr_ae ((ae_pos_stacyMeasure 1 1 1).mono fun x hx ↦ ?_)
      dsimp only
      have hpre : Prod.mk x ⁻¹' {p | N_seq 0 1 p = 0 ∧ N_seq 1 1 p = 0} =
          (fun seq : ℕ → ℝ≥0 → ℕ ↦ (seq 0 1, seq 1 1)) ⁻¹' {((0 : ℕ), (0 : ℕ))} := by
        ext seq; simp [N_seq]
      have hpair_meas : Measurable (fun seq : ℕ → ℝ≥0 → ℕ ↦ (seq 0 1, seq 1 1)) :=
        ((measurable_pi_apply 1).comp (measurable_pi_apply 0)).prodMk
          ((measurable_pi_apply 1).comp (measurable_pi_apply 1))
      rw [hpre, ← Measure.map_apply hpair_meas (measurableSet_singleton (0, 0)), hker_pair hx,
        show ({((0 : ℕ), (0 : ℕ))} : Set (ℕ × ℕ)) = {0} ×ˢ {0} by ext; simp,
        Measure.prod_prod, poissonMeasure_singleton,
        Real.coe_toNNReal x hx.le, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    rw [hl, hstacy_lap_real (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hη_meas : Measurable η := by
    have hm0 : Measurable (fun p : ℝ × (ℕ → ℝ≥0 → ℕ) ↦ N_seq 0 1 p) :=
      (measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp measurable_snd)
    exact Measurable.ite (hm0 (measurableSet_singleton 0)) measurable_const measurable_const
  have hη_prob_2 : P.real {p | η p = 2} = 1 / 2 := by
    have hset : {p : ℝ × (ℕ → ℝ≥0 → ℕ) | η p = 2} = {p | N_seq 0 1 p = 0} := by
      ext p; simp only [mem_ofPred_eq, η]; split_ifs with h0 <;> simp [h0]
    have hm_set : MeasurableSet {p : ℝ × (ℕ → ℝ≥0 → ℕ) | N_seq 0 1 p = 0} :=
      (measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp measurable_snd)
        (measurableSet_singleton 0)
    rw [hset, measureReal_def, Measure.compProd_apply hm_set]
    have hl : (∫⁻ x, iidPoissonProcessSeqKernel x (Prod.mk x ⁻¹' {p | N_seq 0 1 p = 0})
          ∂stacyMeasure 1 1 1) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂stacyMeasure 1 1 1 := by
      refine lintegral_congr_ae ((ae_pos_stacyMeasure 1 1 1).mono fun x hx ↦ ?_)
      dsimp only
      have hpre : Prod.mk x ⁻¹' {p | N_seq 0 1 p = 0} =
          (fun seq : ℕ → ℝ≥0 → ℕ ↦ seq 0 1) ⁻¹' {0} := by ext seq; simp [N_seq]
      have h0_meas : Measurable (fun seq : ℕ → ℝ≥0 → ℕ ↦ seq 0 1) :=
        (measurable_pi_apply 1).comp (measurable_pi_apply 0)
      rw [hpre, ← Measure.map_apply h0_meas (measurableSet_singleton 0), hker_eval hx 0,
        poissonMeasure_singleton]
      simp [Real.coe_toNNReal x hx.le]
    rw [hl, hstacy_lap_real one_pos]
    norm_num
  have hη_prob_1 : P.real {p | η p = 1} = 1 / 2 := by
    have hcomp : {p : ℝ × (ℕ → ℝ≥0 → ℕ) | η p = 1} = ({p : ℝ × (ℕ → ℝ≥0 → ℕ) | η p = 2})ᶜ := by
      ext p; simp only [mem_ofPred_eq, mem_compl_iff, η]; split_ifs <;> simp
    have hm_set : MeasurableSet {p : ℝ × (ℕ → ℝ≥0 → ℕ) | η p = 2} :=
      hη_meas (measurableSet_singleton 2)
    rw [hcomp, measureReal_compl hm_set, probReal_univ, hη_prob_2]
    norm_num
  have hη_other {s : ℕ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) : P (η ⁻¹' {s}) = 0 := by
    have hempty : η ⁻¹' {s} = ∅ := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, η]
      split_ifs <;> omega
    simp [hempty]
  have hmpps_0 {s : ℕ} (hs : 0 < s) :
      (mppsPathMeasure 1 (1 / (s : ℝ)) 1 id).real {path | path 1 = 0} = 1 / (1 + (s : ℝ)) := by
    have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
    have hβs : 0 < 1 / (s : ℝ) := div_pos one_pos hs_pos
    have : IsProbabilityMeasure (stacyMeasure 1 (1 / (s : ℝ)) 1) :=
      isProbabilityMeasure_stacyMeasure zero_lt_one hβs one_ne_zero
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let Qs := (stacyMeasure 1 (1 / (s : ℝ)) 1).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
    let Ns : ℝ≥0 → ℝ × (ℕ → ℝ) → ℕ :=
      fun t q ↦ TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) t q.2
    have hNs := isHomogeneousPoissonProcess_canUnitProd zero_lt_one hβs one_ne_zero
    have hξs : HasLaw (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) (stacyMeasure 1 (1 / (s : ℝ)) 1) Qs :=
      MeasureTheory.measurePreserving_fst.hasLaw
    have hinds : IndepFun (fun q (t : ℝ≥0) ↦ Ns t q) (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) Qs := by
      have hcoord : IndepFun (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) Prod.snd Qs := by
        rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable, MeasureTheory.measurePreserving_fst.map_eq,
          MeasureTheory.measurePreserving_snd.map_eq]
        exact Measure.map_id
      have hpath_meas : Measurable (fun (d : ℕ → ℝ) (t : ℝ≥0) ↦
          TauCeti.Probability.renewalCountNat (fun n (e : ℕ → ℝ) ↦ (e n).toNNReal) t d) :=
        measurable_pi_iff.mpr fun t ↦ TauCeti.Probability.measurable_renewalCountNat
          (fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)) t
      exact hcoord.symm.comp hpath_meas measurable_id
    have hmpps := isMPPSProcess_mppsProcess zero_lt_one hβs one_ne_zero isTimeChangeFunction_id
      hNs hξs hinds
    have hlaw := hasLaw_prod_mppsPathMeasure zero_lt_one hβs one_ne_zero id
    have hprob := hmpps.probReal_one_eq (t := 1) one_pos 0
    simp only [id_eq, Nat.cast_zero, zero_add, Real.Gamma_one, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, pow_zero, one_mul, Real.rpow_one] at hprob
    have hmatch : (mppsPathMeasure 1 (1 / (s : ℝ)) 1 id).real {path | path 1 = 0} =
        Qs.real {p | mppsProcess Ns Prod.fst id 1 p = 0} := by
      have hm0 : MeasurableSet ({path : ℝ≥0 → ℕ | path 1 = 0}) :=
        measurable_pi_apply 1 (measurableSet_singleton 0)
      rw [← hlaw.map_eq, measureReal_def, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm0,
        measureReal_def]
      rfl
    rw [hmatch, hprob]
    field_simp [hs_pos.ne']
    ring
  have hRHS : ((P.map η).bind (mppsScaleKernel 1 1 1 id)).real {path | path 1 = 0} = 5 / 12 := by
    have hm0 : MeasurableSet ({path : ℝ≥0 → ℕ | path 1 = 0}) :=
      measurable_pi_apply 1 (measurableSet_singleton 0)
    have hbind_eq : ((P.map η).bind (mppsScaleKernel 1 1 1 id)) {path | path 1 = 0} =
        P (η ⁻¹' {1}) * mppsScaleKernel 1 1 1 id 1 {path | path 1 = 0} +
          P (η ⁻¹' {2}) * mppsScaleKernel 1 1 1 id 2 {path | path 1 = 0} := by
      rw [Measure.bind_apply hm0 (mppsScaleKernel 1 1 1 id).measurable.aemeasurable,
        lintegral_countable' (fun s ↦ mppsScaleKernel 1 1 1 id s {path | path 1 = 0})]
      have htsum : (∑' s : ℕ, mppsScaleKernel 1 1 1 id s {path | path 1 = 0} * (P.map η) {s}) =
          ∑' s : ℕ, P (η ⁻¹' {s}) * mppsScaleKernel 1 1 1 id s {path | path 1 = 0} := by
        refine tsum_congr fun s ↦ ?_
        rw [Measure.map_apply hη_meas (measurableSet_singleton s), mul_comm]
      have hfin_sum : (∑' s : ℕ, P (η ⁻¹' {s}) * mppsScaleKernel 1 1 1 id s {path | path 1 = 0}) =
          ∑ s ∈ ({1, 2} : Finset ℕ),
            P (η ⁻¹' {s}) * mppsScaleKernel 1 1 1 id s {path | path 1 = 0} := by
        refine tsum_eq_sum fun s hs ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rw [hη_other hs.1 hs.2, zero_mul]
      rw [htsum, hfin_sum, Finset.sum_pair (by decide)]
    rw [measureReal_def, hbind_eq, ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    change P.real {p | η p = 1} * (mppsScaleKernel 1 1 1 id 1).real {path | path 1 = 0} +
      P.real {p | η p = 2} * (mppsScaleKernel 1 1 1 id 2).real {path | path 1 = 0} = 5 / 12
    rw [mppsScaleKernel_of_pos _ _ _ _ one_pos, mppsScaleKernel_of_pos _ _ _ _ (by norm_num),
      hη_prob_1, hη_prob_2, hmpps_0 one_pos, hmpps_0 (by norm_num)]
    norm_num
  have hne : P.real {p | ∑ j ∈ Finset.range (η p), N_seq j 1 p = 0} ≠
      ((P.map η).bind (mppsScaleKernel 1 1 1 id)).real {path | path 1 = 0} := by
    rw [hLHS, hRHS]; norm_num
  have hnot_law : ¬ HasLaw (fun p (t : ℝ≥0) ↦ ∑ j ∈ Finset.range (η p), N_seq j t p)
      ((P.map η).bind (mppsScaleKernel 1 1 1 id)) P := by
    intro hlaw
    have hm0 : MeasurableSet ({path : ℝ≥0 → ℕ | path 1 = 0}) :=
      measurable_pi_apply 1 (measurableSet_singleton 0)
    have hpre : (fun p (t : ℝ≥0) ↦ ∑ j ∈ Finset.range (η p), N_seq j t p) ⁻¹'
        {path | path 1 = 0} = {p | ∑ j ∈ Finset.range (η p), N_seq j 1 p = 0} := rfl
    have heq : P.real {p | ∑ j ∈ Finset.range (η p), N_seq j 1 p = 0} =
        ((P.map η).bind (mppsScaleKernel 1 1 1 id)).real {path | path 1 = 0} := by
      rw [← hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm0,
        hlaw.map_eq, measureReal_def]
    exact hne heq
  exact ⟨inferInstance, hξ_law, hN_cd, hη_pos, hLHS, hRHS, hne, hnot_law⟩

end Papers.arxiv_2303_10226

