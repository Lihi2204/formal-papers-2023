module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import PaperLib.Probability.Distributions.BernoulliConvolution
public import PaperLib.Probability.Distributions.SolomyakBernoulli
public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Moments.Cumulant
public import Papers.arxiv_2306_16553.MarkovConvergence
public import Papers.arxiv_2306_16553.PeriodicFluctuations

import PaperLib.MeasureTheory.Constructions.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Invariance

/-!
# Cumulant Scaling and Bernoulli-Convolution Limiting Opinion Laws

This module formalizes Assertion (2) of Theorem 4.1 (`\label{thmconvergence}`, lines 1041--1047)
together with its Appendix A.5 proof (`\label{proof:thmconvergence}`, lines 2413--2426), a
canonical-model counterexample to the $n = 1$ central-moment remark at line 1046, and Remark 4.1
(lines 1053--1063) of `arXiv:2306.16553v1`:

1. **Stationary i.i.d. Markov kernel duality & cumulant scaling (Theorem 4.1(2))**:
   when major influencers $\{X^0(t)\}_{t \in \mathbb{N}}$ are independent with stationary marginal
   $\pi$, the transition kernel `Kernel.const _ π` is reversible, `markovChainLaw π (Kernel.const
   _ π)` and its time-reversed path law both equal `Measure.infinitePi fun _ ↦ π`, `0` lies in the
   interior of `integrableExpSet` for both $P_\infty$ and $P^0(0)$, the moment- and
   cumulant-generating functions satisfy $M(x) = M(cx) M^0(x)$ and $\log M(x) = \log M(cx) +
   \log M^0(x)$, and for every $n \ge 1$ the single-class cumulants satisfy
   $\varphi_n = (1 - c^n)^{-1} \varphi_n^0$. For $n = 1$, $\varphi_1 = \mathbb{E}[P_\infty]$; for
   $n = 2, 3$, $\varphi_n$ coincides with the $n$-th central moment. On `CanonicalSpace N 1 1`
   with $c = c^0 = 1/2$ and fair `Bernoulli(1/2)` influencers,
   $\varphi_1 = 1/2 \neq 0 = \mu_1(P_\infty)$.
2. **Bernoulli convolutions & social inertia (Remark 4.1)**:
   for $K = 1$, $M_0 = 1$, $c \in (0, 1)$, $c^0 = 1 - c$, and i.i.d. `Bernoulli(1/2)` influencer
   opinions, $\beta = \frac{c}{1 - c}(2 P_\infty - 1)$ has law
   `ProbabilityTheory.bernoulliConvolution c`,
   inducing Jessen--Wintner pure-type dichotomy on the limiting public opinion law, `Uniform[0, 1]`
   at $c = 1/2$, the Cantor distribution at $c = 1/3$, generalized Cantor support, singularity, and
   the trajectory social-inertia gap $(c, 1 - c)$ for $0 < c < 1/2$, Solomyak almost-everywhere
   absolute continuity with $L^2(\mathbb{R})$ density on $(1/2, 1)$, and Erdős singularity at the
   reciprocal golden ratio $c = (\sqrt{5} - 1)/2 \in (1/2, 1)$, all proved under standard Lean
   axioms.

## Main declarations

* `Papers.«arxiv-2306.16553».markovChainLaw_const_eq_infinitePi`,
  `Papers.«arxiv-2306.16553».markovChainLaw_timeReversed_const_eq_infinitePi`: equivalence between
  stationary `Kernel.const _ π` Markov chains, their time reversals, and `Measure.infinitePi`.
* `Papers.«arxiv-2306.16553».zero_mem_interior_integrableExpSet_mkvLimitOpinion_singleClass`,
  `Papers.«arxiv-2306.16553».mgf_mkvLimitOpinion_singleClass_eq`,
  `Papers.«arxiv-2306.16553».cgf_mkvLimitOpinion_singleClass_eq`,
  `Papers.«arxiv-2306.16553».cumulant_mkvLimitOpinion_singleClass_iid`,
  `Papers.«arxiv-2306.16553».cumulant_mkvLimitOpinion_singleClass_of_markovChainLaw`: Theorem
  4.1(2) MGF/CGF equations and cumulant scaling $\varphi_n = (1 - c^n)^{-1} \varphi_n^0$.
* `Papers.«arxiv-2306.16553».centralMoment_mkvLimitOpinion_singleClass_two`,
  `Papers.«arxiv-2306.16553».centralMoment_mkvLimitOpinion_singleClass_three`,
  `Papers.«arxiv-2306.16553».canonicalModel_first_cumulant_ne_centralMoment`: low-order moment
  identities and canonical-model counterexample refuting $n = 1$ central-moment equality.
* `Papers.«arxiv-2306.16553».hasLaw_bernoulliTransform_mkvLimitOpinion`,
  `Papers.«arxiv-2306.16553».map_mkvLimitOpinion_ac_or_mutuallySingular`,
  `Papers.«arxiv-2306.16553».map_mkvLimitOpinion_half`,
  `Papers.«arxiv-2306.16553».map_mkvLimitOpinion_one_third`,
  `Papers.«arxiv-2306.16553».mutuallySingular_map_mkvLimitOpinion_of_lt_half`,
  `Papers.«arxiv-2306.16553».linearMkvProcess_singleClass_notMem_Ioo`,
  `Papers.«arxiv-2306.16553».ae_map_mkvLimitOpinion_ac_memLp_two_Ioo`,
  `Papers.«arxiv-2306.16553».mutuallySingular_map_mkvLimitOpinion_invGoldenRatio`: Remark 4.1
  Bernoulli-convolution laws and social-inertia gap theorems.

## Source correspondence

* Subsection 4.1 (`\label{subs:X0Markov}`, lines 1041--1063): Theorem 4.1(2) and Remark 4.1.
* Appendix A.5 (`\label{proof:thmconvergence}`, lines 2413--2426): proof of Theorem 4.1(2).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Finset Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Stationary i.i.d. Markov kernel duality and exponential integrability -/

section IIDMarkovDuality

/-- On a countable measurable singleton space, the state-independent kernel `Kernel.const S π` is
reversible with respect to `π`. -/
theorem isReversible_const_kernel {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (π : Measure S) :
    (Kernel.const S π).IsReversible π :=
  Kernel.isReversible_iff_singleton.mpr fun x y ↦ by simp [mul_comm]

/-- On a countable measurable singleton space, any probability measure `π` is invariant under
`Kernel.const S π`. -/
theorem invariant_const_kernel {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (π : Measure S) [IsProbabilityMeasure π] :
    (Kernel.const S π).Invariant π :=
  (isReversible_const_kernel π).invariant

/-- When `0 < π {i}`, the time-reversed transition probability of `Kernel.const S π` satisfies
`((Kernel.const S π).timeReversed π) i {j} = π {j}` (`\widehat{q}_{i,j} = \pi(j)` in Appendix A.5,
line 2414). -/
theorem timeReversed_const_apply_singleton {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (π : Measure S) [IsProbabilityMeasure π]
    {i : S} (hi : 0 < π {i}) (j : S) :
    ((Kernel.const S π).timeReversed π) i {j} = π {j} := by
  rw [Kernel.timeReversed_apply_singleton_of_pos_of_lt_top _ π hi (measure_lt_top π {i}) j,
    Kernel.const_apply, ← mul_assoc, mul_right_comm,
    ENNReal.inv_mul_cancel hi.ne' (measure_ne_top π {i}), one_mul]

/-- The Markov chain path law driven by `Kernel.const S π` from initial distribution `π` coincides
with the i.i.d. product measure `Measure.infinitePi fun _ : ℕ ↦ π`. -/
theorem markovChainLaw_const_eq_infinitePi {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π] :
    markovChainLaw π (Kernel.const S π) = Measure.infinitePi fun _ : ℕ ↦ π := by
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  cases w with
  | nil => simp
  | cons a tl =>
      let n := tl.length
      let wVec : Fin (n + 1) → S := fun i ↦ (a :: tl)[i.1]'i.2
      have hproj_m : Measurable (fun x : ℕ → S ↦ fun i : Fin (n + 1) ↦ x i.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      have hcyl : PiNat.wordCylinder (a :: tl) =
          (fun x : ℕ → S ↦ fun i : Fin (n + 1) ↦ x i.1) ⁻¹' {wVec} := by
        ext x
        simp [PiNat.mem_wordCylinder_iff, funext_iff, Fin.forall_iff, wVec, n]
      rw [MeasureTheory.infinitePi_wordCylinder, hcyl,
        ← Measure.map_apply hproj_m (measurableSet_singleton wVec),
        TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
      let f : Fin (n + 1) → ℝ≥0∞ := fun i ↦ π {wVec i}
      have hrhs : (∏ i : Fin (a :: tl).length, π {(a :: tl)[i.1]'i.2}) =
          ∏ i : Fin (n + 1), f i := rfl
      rw [hrhs, Fin.prod_univ_succ]
      simp [f, wVec, Kernel.const_apply]

/-- Because `Kernel.const S π` is reversible with respect to `π`, the time-reversed Markov chain
path law also coincides with `Measure.infinitePi fun _ : ℕ ↦ π`. -/
theorem markovChainLaw_timeReversed_const_eq_infinitePi {S : Type*} [Countable S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π] :
    @markovChainLaw _ _ π ((Kernel.const S π).timeReversed π)
      (invariant_const_kernel π).isMarkovKernel_timeReversed =
      Measure.infinitePi fun _ : ℕ ↦ π := by
  let _ : IsMarkovKernel ((Kernel.const S π).timeReversed π) :=
    (invariant_const_kernel π).isMarkovKernel_timeReversed
  rw [((invariant_const_kernel π).isReversible_iff_markovChainLaw_timeReversed_eq.mp
    (isReversible_const_kernel π)), markovChainLaw_const_eq_infinitePi π]

/-- Any i.i.d. sequence `X` with marginal `π` has path law `markovChainLaw π (Kernel.const S π)`. -/
theorem hasLaw_markovChainLaw_const_of_iIndepFun {Ω S : Type*} [MeasurableSpace Ω]
    [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure S} [IsProbabilityMeasure π]
    {X : ℕ → Ω → S} (hX_m : ∀ t, Measurable (X t)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ t, HasLaw (X t) π P) :
    HasLaw (fun ω t ↦ X t ω) (markovChainLaw π (Kernel.const S π)) P := by
  refine ⟨(measurable_pi_iff.mpr hX_m).aemeasurable, ?_⟩
  rw [markovChainLaw_const_eq_infinitePi π,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hX_m).mp hX_indep]
  congr 1; funext t; exact (hX_law t).map_eq

/-- Any sequence `Y` with path law `markovChainLaw π ((Kernel.const S π).timeReversed π)` is i.i.d.
with marginal `π`. -/
theorem iIndepFun_and_hasLaw_of_hasLaw_timeReversed_const {Ω' S : Type*} [MeasurableSpace Ω']
    [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P' : Measure Ω'} {π : Measure S} [IsProbabilityMeasure π]
    {Y : ℕ → Ω' → S} (hY_m : ∀ t, Measurable (Y t))
    (hY : HasLaw (fun ω' t ↦ Y t ω')
      (@markovChainLaw _ _ π ((Kernel.const S π).timeReversed π)
        (invariant_const_kernel π).isMarkovKernel_timeReversed) P') :
    iIndepFun Y P' ∧ ∀ t, HasLaw (Y t) π P' := by
  have hmap : P'.map (fun ω' t ↦ Y t ω') = Measure.infinitePi fun _ : ℕ ↦ π :=
    hY.map_eq.trans (markovChainLaw_timeReversed_const_eq_infinitePi π)
  have hmarg (t : ℕ) : HasLaw (Y t) π P' := by
    refine ⟨(hY_m t).aemeasurable, ?_⟩
    have hcomp : Y t = (fun x : ℕ → S ↦ x t) ∘ (fun ω' s ↦ Y s ω') := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) (measurable_pi_iff.mpr hY_m), hmap]
    exact Measure.infinitePi_map_eval _ t
  have _ : IsProbabilityMeasure P' := by
    have hu := congrArg (fun m : Measure (ℕ → S) ↦ m Set.univ) hmap
    rw [Measure.map_apply (measurable_pi_iff.mpr hY_m) MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := Measure.infinitePi fun _ : ℕ ↦ π)] at hu
    exact ⟨hu⟩
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hY_m).mpr ?_, hmarg⟩
  rw [hmap]
  congr 1; funext t; exact (hmarg t).map_eq.symm

private lemma integrableExpSet_eq_univ_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX_m : Measurable X)
    (B : ℝ) (hbound : ∀ ω, |X ω| ≤ B) :
    integrableExpSet X P = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp (measurable_const.mul hX_m)).aestronglyMeasurable
    (Real.exp (|t| * B)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc
    t * X ω ≤ |t * X ω| := le_abs_self _
    _ = |t| * |X ω| := abs_mul t (X ω)
    _ ≤ |t| * B := mul_le_mul_of_nonneg_left (hbound ω) (abs_nonneg t)

/-- On any finite measure space, `0` belongs to the interior of `integrableExpSet` for the
single-class limiting opinion `mkvLimitOpinion C C0 Y · 0` whenever `0 ≤ C 0 0 < 1`. -/
theorem zero_mem_interior_integrableExpSet_mkvLimitOpinion_singleClass {Ω' : Type*}
    [MeasurableSpace Ω'] {M₀ : ℕ} {P' : Measure Ω'} [IsFiniteMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ) {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hY_m : ∀ t, Measurable (Y t)) :
    0 ∈ interior (integrableExpSet (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) P') := by
  have hC_lt : ‖C‖ < 1 := by rwa [frobenius_norm_fin1_eq hc0]
  let M : ℝ := ∑ m : Fin M₀, |C0 0 m|
  have huniv : integrableExpSet (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) P' = Set.univ :=
    integrableExpSet_eq_univ_of_bounded
      ((measurable_pi_apply 0).comp (measurable_mkvLimitOpinion hC_lt C0 hY_m))
      (M / (1 - C 0 0))
      (fun ω' ↦ by
        rw [singleClass_mkvLimitOpinion_eq hc0 hc1 C0 Y ω']
        exact abs_tsum_geom_mul_le hc0 hc1 fun t ↦ abs_singleClass_mulVec_le C0 _)
  rw [huniv, interior_univ]
  exact Set.mem_univ 0

/-- On any finite measure space, `0` belongs to the interior of `integrableExpSet` for the
single-class weighted influencer opinion `(C0.mulVec (opinionVal ∘ X ω)) 0`. -/
theorem zero_mem_interior_integrableExpSet_influencer_singleClass {Ω : Type*}
    [MeasurableSpace Ω] {M₀ : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ) {X : Ω → Fin M₀ → Fin 2} (hX_m : Measurable X) :
    0 ∈ interior (integrableExpSet (fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X ω m))) 0) P) := by
  let g : (Fin M₀ → Fin 2) → ℝ := fun y ↦ (C0.mulVec (fun m ↦ opinionVal (y m))) 0
  have hg_m : Measurable g := .of_discrete
  have huniv : integrableExpSet (fun ω ↦ g (X ω)) P = Set.univ :=
    integrableExpSet_eq_univ_of_bounded (hg_m.comp hX_m)
      (∑ m : Fin M₀, |C0 0 m|)
      (fun ω ↦ abs_singleClass_mulVec_le C0 (X ω))
  rw [show (fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X ω m))) 0) = fun ω ↦ g (X ω) from rfl,
    huniv, interior_univ]
  exact Set.mem_univ 0

end IIDMarkovDuality

/-! ### Theorem 4.1(2): Single-class cumulant scaling and $n = 1$ counterexample -/

section CumulantScaling

/-- One-step shift decomposition of `mkvLimitOpinion` in the single-class case `K = 1`:
$P_\infty = (C^0 Y(1))_0 + c \, P_\infty^{\mathrm{shift}}$ whenever `0 ≤ c < 1`. -/
theorem singleClass_mkvLimitOpinion_eq_add_shift {Ω' : Type*} {M₀ : ℕ}
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2) (ω' : Ω') :
    mkvLimitOpinion C C0 Y ω' 0 =
      (C0.mulVec (fun m ↦ opinionVal (Y 1 ω' m))) 0 +
        C 0 0 * mkvLimitOpinion C C0 (fun s ω'' ↦ Y (s + 1) ω'') ω' 0 := by
  rw [singleClass_mkvLimitOpinion_eq hc0 hc1 C0 Y ω',
    singleClass_mkvLimitOpinion_eq hc0 hc1 C0 (fun s ω'' ↦ Y (s + 1) ω'') ω',
    (summable_geom_mul_bounded hc0 hc1 fun t ↦ abs_singleClass_mulVec_le C0 _).tsum_eq_zero_add]
  simp only [pow_zero, zero_add, one_mul, pow_succ', mul_assoc, tsum_mul_left]

private lemma indepFun_eval_one_and_shift_two {Ω' S₀ : Type*} [MeasurableSpace Ω']
    [MeasurableSpace S₀] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {π : Measure S₀} [IsProbabilityMeasure π]
    {Y : ℕ → Ω' → S₀} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) π P') :
    IndepFun (Y 1) (fun ω' t ↦ Y (t + 2) ω') P' ∧
    IdentDistrib (fun ω' t ↦ Y (t + 2) ω') (fun ω' t ↦ Y (t + 1) ω') P' P' := by
  let μ : Measure (ℕ → S₀) := Measure.infinitePi fun _ : ℕ ↦ π
  let Φ : Ω' → (ℕ → S₀) := fun ω' t ↦ Y t ω'
  have hΦ_m : Measurable Φ := measurable_pi_iff.mpr hY_m
  have hΦ_map : P'.map Φ = μ := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hY_m).mp hY_indep]
    congr 1; funext t; exact (hY_law t).map_eq
  let A : Set ℕ := {1}
  let B : Set ℕ := {k : ℕ | 2 ≤ k}
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro k hkA hkB
    simp only [A, B, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hkA hkB
    omega
  have hind_dom := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ π) hdisj
  let a1 : A := ⟨1, Set.mem_singleton 1⟩
  let bIdx : ℕ → B := fun t ↦ ⟨t + 2, by change 2 ≤ t + 2; omega⟩
  let p1 : (A → S₀) → S₀ := fun r ↦ r a1
  let p2 : (B → S₀) → (ℕ → S₀) := fun r t ↦ r (bIdx t)
  have hp1_m : Measurable p1 := measurable_pi_apply a1
  have hp2_m : Measurable p2 := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (bIdx t)
  let rA : (ℕ → S₀) → (A → S₀) := fun x ↦ A.domRestrict x
  let rB : (ℕ → S₀) → (B → S₀) := fun x ↦ B.domRestrict x
  have hrA_m : Measurable rA := measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1
  have hrB_m : Measurable rB := measurable_pi_iff.mpr fun b ↦ measurable_pi_apply b.1
  have hind_μ : IndepFun (p1 ∘ rA) (p2 ∘ rB) μ := hind_dom.comp hp1_m hp2_m
  have h1_m : Measurable (p1 ∘ rA) := hp1_m.comp hrA_m
  have h2_m : Measurable (p2 ∘ rB) := hp2_m.comp hrB_m
  have hind_P' : IndepFun ((p1 ∘ rA) ∘ Φ) ((p2 ∘ rB) ∘ Φ) P' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (h1_m.comp hΦ_m).aemeasurable
      (h2_m.comp hΦ_m).aemeasurable]
    change P'.map ((fun x ↦ ((p1 ∘ rA) x, (p2 ∘ rB) x)) ∘ Φ) = _
    rw [← Measure.map_map (h1_m.prodMk h2_m) hΦ_m, ← Measure.map_map h1_m hΦ_m,
      ← Measure.map_map h2_m hΦ_m, hΦ_map]
    exact hind_μ.map_prod_eq_prod_map_map h1_m.aemeasurable h2_m.aemeasurable
  let sh1 : (ℕ → S₀) → (ℕ → S₀) := fun x t ↦ x (t + 1)
  let sh2 : (ℕ → S₀) → (ℕ → S₀) := fun x t ↦ x (t + 2)
  have hsh1_m : Measurable sh1 := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1)
  have hsh2_m : Measurable sh2 := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 2)
  have hsh1_map : μ.map sh1 = μ :=
    Measure.map_infinitePi_infinitePi_of_inj (add_left_injective 1)
  have hsh2_map : μ.map sh2 = μ :=
    Measure.map_infinitePi_infinitePi_of_inj (add_left_injective 2)
  have hid : IdentDistrib (sh2 ∘ Φ) (sh1 ∘ Φ) P' P' := by
    refine ⟨(hsh2_m.comp hΦ_m).aemeasurable, (hsh1_m.comp hΦ_m).aemeasurable, ?_⟩
    rw [← Measure.map_map hsh2_m hΦ_m, ← Measure.map_map hsh1_m hΦ_m, hΦ_map, hsh2_map, hsh1_map]
  exact ⟨hind_P', hid⟩

private lemma indepFun_head_and_shifted_mkvLimitOpinion {Ω' : Type*} [MeasurableSpace Ω']
    {M₀ : ℕ} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π]
    {Y : ℕ → Ω' → Fin M₀ → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) π P') :
    IndepFun (fun ω' ↦ (C0.mulVec (fun m ↦ opinionVal (Y 1 ω' m))) 0)
      (fun ω' ↦ mkvLimitOpinion C C0 (fun s ω'' ↦ Y (s + 1) ω'') ω' 0) P' ∧
    IdentDistrib (fun ω' ↦ mkvLimitOpinion C C0 (fun s ω'' ↦ Y (s + 1) ω'') ω' 0)
      (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) P' P' := by
  obtain ⟨hind_seq, hid_seq⟩ := indepFun_eval_one_and_shift_two hY_m hY_indep hY_law
  let S₀ := Fin M₀ → Fin 2
  let g : S₀ → ℝ := fun y ↦ (C0.mulVec (fun m ↦ opinionVal (y m))) 0
  have hg_m : Measurable g := .of_discrete
  let F : (ℕ → S₀) → ℝ := fun z ↦ ∑' t : ℕ, (C 0 0) ^ t * g (z t)
  have hF_m : Measurable F := by
    refine measurable_of_tendsto_metrizable
      (f := fun n (z : ℕ → S₀) ↦ ∑ t ∈ Finset.range n, (C 0 0) ^ t * g (z t))
      (fun n ↦ Finset.measurable_sum _ fun t _ ↦
        measurable_const.mul (hg_m.comp (measurable_pi_apply t)))
      (tendsto_pi_nhds.mpr fun z ↦
        (summable_geom_mul_bounded hc0 hc1 fun t ↦ abs_singleClass_mulVec_le C0 (z t)).hasSum
          |>.tendsto_sum_nat)
  have h1 : (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) = F ∘ (fun ω' t ↦ Y (t + 1) ω') :=
    funext fun ω' ↦ singleClass_mkvLimitOpinion_eq hc0 hc1 C0 Y ω'
  have h2 : (fun ω' ↦ mkvLimitOpinion C C0 (fun s ω'' ↦ Y (s + 1) ω'') ω' 0) =
      F ∘ (fun ω' t ↦ Y (t + 2) ω') :=
    funext fun ω' ↦ singleClass_mkvLimitOpinion_eq hc0 hc1 C0 (fun s ω'' ↦ Y (s + 1) ω'') ω'
  have hind1 : IndepFun (fun ω' ↦ g (Y 1 ω')) (F ∘ (fun ω' t ↦ Y (t + 2) ω')) P' :=
    hind_seq.comp hg_m hF_m
  have hid1 : IdentDistrib (F ∘ (fun ω' t ↦ Y (t + 2) ω')) (F ∘ (fun ω' t ↦ Y (t + 1) ω')) P' P' :=
    hid_seq.comp hF_m
  refine ⟨Eq.subst (motive := fun Z ↦ IndepFun (fun ω' ↦ g (Y 1 ω')) Z P') h2.symm hind1, ?_⟩
  exact Eq.subst (motive := fun W ↦ IdentDistrib _ W P' P') h1.symm
    (Eq.subst (motive := fun Z ↦ IdentDistrib Z (F ∘ (fun ω' t ↦ Y (t + 1) ω')) P' P') h2.symm hid1)

private lemma mgf_eq_of_add_const_mul {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {W U V : Ω' → ℝ} {U₀ : Ω → ℝ} {c : ℝ}
    (hU_m : Measurable U) (hV_m : Measurable V)
    (hind : IndepFun U V P') (hU_id : IdentDistrib U U₀ P' P) (hV_id : IdentDistrib V W P' P')
    (hW : W = U + fun ω' ↦ c * V ω') (x : ℝ) :
    mgf W P' x = mgf W P' (c * x) * mgf U₀ P x := by
  have hind_c : IndepFun U (fun ω' ↦ c * V ω') P' :=
    hind.comp measurable_id (measurable_const_mul c)
  have hmgf_U : mgf U P' x = mgf U₀ P x := by
    rw [← mgf_id_map hU_id.aemeasurable_fst, ← mgf_id_map hU_id.aemeasurable_snd, hU_id.map_eq]
  have hmgf_V : mgf V P' (c * x) = mgf W P' (c * x) := by
    rw [← mgf_id_map hV_id.aemeasurable_fst, ← mgf_id_map hV_id.aemeasurable_snd, hV_id.map_eq]
  calc
    mgf W P' x = mgf (U + fun ω' ↦ c * V ω') P' x := by rw [hW]
    _ = mgf U P' x * mgf (fun ω' ↦ c * V ω') P' x :=
        hind_c.mgf_add' hU_m.aestronglyMeasurable (measurable_const.mul hV_m).aestronglyMeasurable
    _ = mgf U₀ P x * mgf W P' (c * x) := by rw [hmgf_U, mgf_const_mul, hmgf_V]
    _ = mgf W P' (c * x) * mgf U₀ P x := mul_comm _ _

/-- Appendix A.5 moment-generating function relation (line 2418): for single class `K = 1` with
`c = C 0 0 ∈ [0, 1)` and i.i.d. influencers of law `π`,
$M_{P_\infty}(x) = M_{P_\infty}(c x) M_{P^0(0)}(x)$ for every $x \in \mathbb{R}$. -/
theorem mgf_mkvLimitOpinion_singleClass_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {M₀ : ℕ}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π]
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0_0 : HasLaw (X0 0) π P)
    (hY_m : ∀ t, Measurable (Y t)) (hY_indep : iIndepFun Y P')
    (hY_law : ∀ t, HasLaw (Y t) π P') (x : ℝ) :
    let c : ℝ := C 0 0
    let P_inf : Ω' → ℝ := fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0
    let P0_0 : Ω → ℝ := fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0
    mgf P_inf P' x = mgf P_inf P' (c * x) * mgf P0_0 P x := by
  intro c P_inf P0_0
  have hC_lt : ‖C‖ < 1 := by rwa [frobenius_norm_fin1_eq hc0]
  obtain ⟨hind, hid_tail⟩ :=
    indepFun_head_and_shifted_mkvLimitOpinion hc0 hc1 C0 hY_m hY_indep hY_law
  let g : (Fin M₀ → Fin 2) → ℝ := fun y ↦ (C0.mulVec (fun m ↦ opinionVal (y m))) 0
  have hg_m : Measurable g := .of_discrete
  exact mgf_eq_of_add_const_mul (hg_m.comp (hY_m 1))
    ((measurable_pi_apply 0).comp (measurable_mkvLimitOpinion hC_lt C0 fun s ↦ hY_m (s + 1)))
    hind (((hY_law 1).identDistrib hX0_0).comp hg_m) hid_tail
    (funext fun ω' ↦ singleClass_mkvLimitOpinion_eq_add_shift hc0 hc1 C0 Y ω') x

/-- Appendix A.5 cumulant-generating function relation (line 2421):
$\log M_{P_\infty}(x) = \log M_{P_\infty}(c x) + \log M_{P^0(0)}(x)$ for every
$x \in \mathbb{R}$. -/
theorem cgf_mkvLimitOpinion_singleClass_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π]
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} (hX0_m : Measurable (X0 0))
    {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0_0 : HasLaw (X0 0) π P)
    (hY_m : ∀ t, Measurable (Y t)) (hY_indep : iIndepFun Y P')
    (hY_law : ∀ t, HasLaw (Y t) π P') (x : ℝ) :
    let c : ℝ := C 0 0
    let P_inf : Ω' → ℝ := fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0
    let P0_0 : Ω → ℝ := fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0
    cgf P_inf P' x = cgf P_inf P' (c * x) + cgf P0_0 P x := by
  intro c P_inf P0_0
  have hC_lt : ‖C‖ < 1 := by rwa [frobenius_norm_fin1_eq hc0]
  let M : ℝ := ∑ m : Fin M₀, |C0 0 m|
  have hP_univ : integrableExpSet P_inf P' = Set.univ :=
    integrableExpSet_eq_univ_of_bounded
      ((measurable_pi_apply 0).comp (measurable_mkvLimitOpinion hC_lt C0 hY_m))
      (M / (1 - C 0 0))
      (fun ω' ↦ by
        dsimp only [P_inf]
        rw [singleClass_mkvLimitOpinion_eq hc0 hc1 C0 Y ω']
        exact abs_tsum_geom_mul_le hc0 hc1 fun t ↦ abs_singleClass_mulVec_le C0 _)
  have hP0_univ : integrableExpSet P0_0 P = Set.univ := by
    let g : (Fin M₀ → Fin 2) → ℝ := fun y ↦ (C0.mulVec (fun m ↦ opinionVal (y m))) 0
    exact integrableExpSet_eq_univ_of_bounded
      ((Measurable.of_discrete (f := g)).comp hX0_m) M
      (fun ω ↦ abs_singleClass_mulVec_le C0 _)
  have hmem1 : c * x ∈ integrableExpSet P_inf P' := by rw [hP_univ]; trivial
  have hmem2 : x ∈ integrableExpSet P0_0 P := by rw [hP0_univ]; trivial
  have hpos1 : 0 < mgf P_inf P' (c * x) := mgf_pos hmem1
  have hpos2 : 0 < mgf P0_0 P x := mgf_pos hmem2
  rw [cgf, mgf_mkvLimitOpinion_singleClass_eq hc0 hc1 C0 hX0_0 hY_m hY_indep hY_law x,
    Real.log_mul hpos1.ne' hpos2.ne', ← cgf, ← cgf]

/-- **Theorem 4.1(2) (direct i.i.d. form)**: for a single community `K = 1` with
`c = C 0 0 ∈ [0, 1)` and i.i.d. major influencers `Y` of marginal `π` matching `X0 0`, the `n`-th
cumulant of `P_∞` satisfies $\varphi_n = (1 - c^n)^{-1} \varphi_n^0$ for every $n \ge 1$. -/
theorem cumulant_mkvLimitOpinion_singleClass_iid {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {M₀ : ℕ}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π]
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0_0 : HasLaw (X0 0) π P)
    (hY_m : ∀ t, Measurable (Y t)) (hY_indep : iIndepFun Y P')
    (hY_law : ∀ t, HasLaw (Y t) π P')
    {n : ℕ} (hn : 1 ≤ n) :
    cumulant (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) n P' =
      (1 - (C 0 0) ^ n)⁻¹ *
        cumulant (fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0) n P := by
  let c : ℝ := C 0 0
  let P_inf : Ω' → ℝ := fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0
  let U : Ω' → ℝ := fun ω' ↦ (C0.mulVec (fun m ↦ opinionVal (Y 1 ω' m))) 0
  let V : Ω' → ℝ := fun ω' ↦ mkvLimitOpinion C C0 (fun s ω'' ↦ Y (s + 1) ω'') ω' 0
  let P0_0 : Ω → ℝ := fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0
  obtain ⟨hind, hid_tail⟩ :=
    indepFun_head_and_shifted_mkvLimitOpinion hc0 hc1 C0 hY_m hY_indep hY_law
  have hP_eq : P_inf = fun ω' ↦ U ω' + c * V ω' :=
    funext fun ω' ↦ singleClass_mkvLimitOpinion_eq_add_shift hc0 hc1 C0 Y ω'
  have hU_int : 0 ∈ interior (integrableExpSet U P') :=
    zero_mem_interior_integrableExpSet_influencer_singleClass C0 (hY_m 1)
  have hV_int : 0 ∈ interior (integrableExpSet V P') :=
    zero_mem_interior_integrableExpSet_mkvLimitOpinion_singleClass hc0 hc1 C0
      (fun s ↦ hY_m (s + 1))
  have hcV_int : 0 ∈ interior (integrableExpSet (fun ω' ↦ c * V ω') P') :=
    zero_mem_interior_integrableExpSet_const_mul hV_int c
  have hind_c : IndepFun U (fun ω' ↦ c * V ω') P' :=
    hind.comp measurable_id (measurable_const_mul c)
  have hadd : cumulant P_inf n P' = cumulant U n P' + c ^ n * cumulant V n P' := by
    conv_lhs => rw [hP_eq]
    rw [hind_c.cumulant_fun_add hU_int hcV_int n, cumulant_const_mul hV_int c n]
  have hV_eq : cumulant V n P' = cumulant P_inf n P' :=
    cumulant_congr_identDistrib hid_tail n
  have hU_id : IdentDistrib U P0_0 P' P := by
    let g : (Fin M₀ → Fin 2) → ℝ := fun y ↦ (C0.mulVec (fun m ↦ opinionVal (y m))) 0
    exact ((hY_law 1).identDistrib hX0_0).comp (Measurable.of_discrete (f := g))
  have hU_eq : cumulant U n P' = cumulant P0_0 n P :=
    cumulant_congr_identDistrib hU_id n
  rw [hV_eq, hU_eq] at hadd
  have hrel : (1 - c ^ n) * cumulant P_inf n P' = cumulant P0_0 n P := by linarith
  have hcn_lt : c ^ n < 1 := pow_lt_one₀ hc0 hc1 (by omega)
  have h1c_ne : 1 - c ^ n ≠ 0 := by linarith
  calc
    cumulant P_inf n P' = (1 - c ^ n)⁻¹ * ((1 - c ^ n) * cumulant P_inf n P') := by
      field_simp [h1c_ne]
    _ = (1 - c ^ n)⁻¹ * cumulant P0_0 n P := by rw [hrel]

/-- **Theorem 4.1(2) (stationary `markovChainLaw` form)**: when `X0` has stationary i.i.d. path law
`markovChainLaw π (Kernel.const _ π)` and `Y` has time-reversed path law
`markovChainLaw π ((Kernel.const _ π).timeReversed π)`, the single-class cumulants satisfy
$\varphi_n = (1 - c^n)^{-1} \varphi_n^0$ for every $n \ge 1$. -/
theorem cumulant_mkvLimitOpinion_singleClass_of_markovChainLaw {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {M₀ : ℕ}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π]
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π (Kernel.const _ π)) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π ((Kernel.const _ π).timeReversed π)
        (invariant_const_kernel π).isMarkovKernel_timeReversed) P')
    (hY_m : ∀ t, Measurable (Y t))
    {n : ℕ} (hn : 1 ≤ n) :
    cumulant (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) n P' =
      (1 - (C 0 0) ^ n)⁻¹ *
        cumulant (fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0) n P := by
  obtain ⟨hY_indep, hY_law⟩ := iIndepFun_and_hasLaw_of_hasLaw_timeReversed_const hY_m hY
  have hX0_0 : HasLaw (X0 0) π P :=
    hasLaw_eval_of_invariant (invariant_const_kernel π) hX0 0
  exact cumulant_mkvLimitOpinion_singleClass_iid hc0 hc1 C0 hX0_0 hY_m hY_indep hY_law hn

/-- First cumulant of `mkvLimitOpinion` in the single-class case equals its expectation (raw first
moment) $\mathbb{E}[P_\infty]$. -/
theorem cumulant_one_mkvLimitOpinion_singleClass {Ω' : Type*} [MeasurableSpace Ω'] {M₀ : ℕ}
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ) {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hY_m : ∀ t, Measurable (Y t)) :
    cumulant (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) 1 P' =
      ∫ ω', mkvLimitOpinion C C0 Y ω' 0 ∂P' :=
  cumulant_one_eq_integral
    (zero_mem_interior_integrableExpSet_mkvLimitOpinion_singleClass hc0 hc1 C0 hY_m)

/-- Second cumulant of `mkvLimitOpinion` equals its second central moment, yielding
$\mu_2(P_\infty) = (1 - c^2)^{-1} \mu_2(P^0(0))$ under i.i.d. influencers. -/
theorem centralMoment_mkvLimitOpinion_singleClass_two {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π]
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} (hX0_m : Measurable (X0 0))
    {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0_0 : HasLaw (X0 0) π P)
    (hY_m : ∀ t, Measurable (Y t)) (hY_indep : iIndepFun Y P')
    (hY_law : ∀ t, HasLaw (Y t) π P') :
    let P_inf : Ω' → ℝ := fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0
    let P0_0 : Ω → ℝ := fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0
    cumulant P_inf 2 P' = centralMoment P_inf 2 P' ∧
    centralMoment P_inf 2 P' = (1 - (C 0 0) ^ 2)⁻¹ * centralMoment P0_0 2 P := by
  intro P_inf P0_0
  have h1 := cumulant_two_eq_centralMoment
    (zero_mem_interior_integrableExpSet_mkvLimitOpinion_singleClass (P' := P') hc0 hc1 C0 hY_m)
  have h2 := cumulant_two_eq_centralMoment
    (zero_mem_interior_integrableExpSet_influencer_singleClass (P := P) C0 hX0_m)
  have hsc := cumulant_mkvLimitOpinion_singleClass_iid hc0 hc1 C0 hX0_0 hY_m hY_indep hY_law
    (n := 2) (by decide)
  exact ⟨h1, by rw [← h1, ← h2, hsc]⟩

/-- Third cumulant of `mkvLimitOpinion` equals its third central moment, yielding
$\mu_3(P_\infty) = (1 - c^3)^{-1} \mu_3(P^0(0))$ under i.i.d. influencers. -/
theorem centralMoment_mkvLimitOpinion_singleClass_three {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π]
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} (hX0_m : Measurable (X0 0))
    {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0_0 : HasLaw (X0 0) π P)
    (hY_m : ∀ t, Measurable (Y t)) (hY_indep : iIndepFun Y P')
    (hY_law : ∀ t, HasLaw (Y t) π P') :
    let P_inf : Ω' → ℝ := fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0
    let P0_0 : Ω → ℝ := fun ω ↦ (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0
    cumulant P_inf 3 P' = centralMoment P_inf 3 P' ∧
    centralMoment P_inf 3 P' = (1 - (C 0 0) ^ 3)⁻¹ * centralMoment P0_0 3 P := by
  intro P_inf P0_0
  have h1 := cumulant_three_eq_centralMoment
    (zero_mem_interior_integrableExpSet_mkvLimitOpinion_singleClass (P' := P') hc0 hc1 C0 hY_m)
  have h2 := cumulant_three_eq_centralMoment
    (zero_mem_interior_integrableExpSet_influencer_singleClass (P := P) C0 hX0_m)
  have hsc := cumulant_mkvLimitOpinion_singleClass_iid hc0 hc1 C0 hX0_0 hY_m hY_indep hY_law
    (n := 3) (by decide)
  exact ⟨h1, by rw [← h1, ← h2, hsc]⟩

/-- Marginal law of a single fair `Bernoulli(1/2)` major influencer on `Fin 1 → Fin 2`. -/
def fairSingleInfluencerLaw : Measure (Fin 1 → Fin 2) :=
  (bernoulliMeasure (1 : Fin 2) 0 ⟨1 / 2, by norm_num⟩).map (fun x _ ↦ x)

lemma fairSingleInfluencerLaw_def :
    fairSingleInfluencerLaw =
      (bernoulliMeasure (1 : Fin 2) 0 ⟨1 / 2, by norm_num⟩).map (fun x _ ↦ x) := by rfl

instance instIsProbabilityMeasureFairSingleInfluencerLaw :
    IsProbabilityMeasure fairSingleInfluencerLaw := by
  dsimp only [fairSingleInfluencerLaw]
  have _ : Measurable (fun (x : Fin 2) (_ : Fin 1) ↦ x) := .of_discrete
  infer_instance

private lemma echoChamberInfluencerMeasure_half_eq :
    echoChamberInfluencerMeasure ⟨1 / 2, by norm_num⟩ =
      Measure.infinitePi fun _ : ℕ ↦ fairSingleInfluencerLaw := by
  have hsymm : unitInterval.symm ⟨1 / 2, by norm_num⟩ = ⟨1 / 2, by norm_num⟩ := by
    ext; simp [unitInterval.coe_symm_eq]; norm_num
  change (Measure.infinitePi fun _ : ℕ ↦
    (bernoulliMeasure (1 : Fin 2) 0
      (unitInterval.symm ⟨1 / 2, by norm_num⟩)).map (fun x _ ↦ x)) = _
  rw [hsymm, fairSingleInfluencerLaw_def]

/-- **Genuine canonical-model counterexample for $n = 1$** (`DHM_VoterSubmitted.tex` line 1046):
on `CanonicalSpace N 1 1` under `canonicalMeasure (scalarLinearFeatureMeasure (1 / 2))
(echoChamberInfluencerMeasure ⟨1 / 2, _⟩) 1 M` (`c = 1/2`, `c^0 = 1/2`, synchronized updates
`h = 1`, i.i.d. `Bernoulli(1/2)` influencer), all standing assumptions of Sections 2 and 4 and
Theorem 4.1(2) hold simultaneously, yet the first cumulant of $P_\infty$ equals $1/2$ whereas its
first central moment equals $0$. -/
theorem canonicalModel_first_cumulant_ne_centralMoment {N M : ℕ} [NeZero N]
    (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    let halfUI : unitInterval := ⟨1 / 2, by norm_num⟩
    let P := canonicalMeasure (N := N) (scalarLinearFeatureMeasure (1 / 2))
      (echoChamberInfluencerMeasure halfUI) 1 M
    let cMat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let c0Mat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let C := linearPeerMatrix P cMat (canonicalFeatures 0)
    let C0 := linearInfluencerMatrix P c0Mat (canonicalFeatures 0)
    let P_inf : CanonicalSpace N 1 1 → ℝ :=
      fun ω ↦ mkvLimitOpinion C C0 canonicalInfluencers ω 0
    IsCanonicalModelRealization (N := N) (scalarLinearFeatureMeasure (1 / 2))
      (echoChamberInfluencerMeasure halfUI) 1 M ∧
    IsLinearMeanFieldSetup P cMat c0Mat (canonicalFeatures 0) ∧
    HasLaw (fun ω t ↦ canonicalInfluencers t ω)
      (markovChainLaw fairSingleInfluencerLaw (Kernel.const _ fairSingleInfluencerLaw)) P ∧
    cumulant P_inf 1 P = 1 / 2 ∧
    centralMoment P_inf 1 P = 0 ∧
    cumulant P_inf 1 P ≠ centralMoment P_inf 1 P := by
  intro halfUI P cMat c0Mat C C0 P_inf
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_canonicalMeasure (N := N) (scalarLinearFeatureMeasure (1 / 2))
      (echoChamberInfluencerMeasure halfUI) 1 hMN
  have hreal : IsCanonicalModelRealization (N := N) (scalarLinearFeatureMeasure (1 / 2))
      (echoChamberInfluencerMeasure halfUI) 1 M :=
    canonicalMeasure_realizes_all (scalarLinearFeatureMeasure (1 / 2))
      (echoChamberInfluencerMeasure halfUI) 1 zero_lt_one hM1 hMN
  have hfeat0 : HasLaw (canonicalFeatures 0) (scalarLinearFeatureMeasure (1 / 2)) P :=
    hreal.2.2.2.2.1 0
  have hlin_id := isLinearMeanFieldSetup_scalarLinearFeatureMeasure
    (c := 1 / 2) (c0 := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hlin : IsLinearMeanFieldSetup P cMat c0Mat (canonicalFeatures 0) := by
    refine ⟨measurable_canonicalFeatures 0, hlin_id.c_nonneg, hlin_id.c0_nonneg,
      hlin_id.c0_row_nonzero, hlin_id.row_sum_le_one, ?_, ?_, ?_⟩
    · have hms : MeasurableSet {x : AgentFeatures 1 1 |
          ∀ m : Fin 1, x.influencerWeight m = c0Mat x.community m} := by
        have hset : ({x : AgentFeatures 1 1 |
            ∀ m : Fin 1, x.influencerWeight m = c0Mat x.community m} : Set (AgentFeatures 1 1)) =
            ⋂ m : Fin 1, {x | x.influencerWeight m = c0Mat x.community m} := by ext; simp
        rw [hset]
        exact MeasurableSet.iInter fun m ↦ measurableSet_eq_fun
          ((measurable_pi_apply m).comp AgentFeatures.measurable_influencerWeight)
          ((Measurable.of_discrete (f := fun k : Fin 1 ↦ c0Mat k m)).comp
            AgentFeatures.measurable_community)
      have hae_map : ∀ᵐ x ∂P.map (canonicalFeatures 0),
          ∀ m : Fin 1, x.influencerWeight m = c0Mat x.community m := by
        rw [hfeat0.map_eq]; exact hlin_id.influencerWeight_ae_eq
      exact (ae_map_iff (measurable_canonicalFeatures 0).aemeasurable hms).mp hae_map
    · exact hlin_id.hasLaw_threshold.comp hfeat0
    · have hcomm_const : (fun ω : CanonicalSpace N 1 1 ↦ (canonicalFeatures 0 ω).community) =
          fun _ ↦ (0 : Fin 1) := funext fun _ ↦ Subsingleton.elim _ _
      rw [hcomm_const]
      exact indepFun_const_right _ (0 : Fin 1)
  have hX0_law : HasLaw (fun ω t ↦ canonicalInfluencers t ω)
      (markovChainLaw fairSingleInfluencerLaw (Kernel.const _ fairSingleInfluencerLaw)) P := by
    refine ⟨(measurable_pi_iff.mpr measurable_canonicalInfluencers).aemeasurable, ?_⟩
    rw [hreal.2.2.2.2.2.map_eq, echoChamberInfluencerMeasure_half_eq,
      markovChainLaw_const_eq_infinitePi]
  have hY_law : HasLaw (fun ω t ↦ canonicalInfluencers t ω)
      (@markovChainLaw _ _ fairSingleInfluencerLaw
        ((Kernel.const _ fairSingleInfluencerLaw).timeReversed fairSingleInfluencerLaw)
        (invariant_const_kernel fairSingleInfluencerLaw).isMarkovKernel_timeReversed) P := by
    refine ⟨(measurable_pi_iff.mpr measurable_canonicalInfluencers).aemeasurable, ?_⟩
    rw [hreal.2.2.2.2.2.map_eq, echoChamberInfluencerMeasure_half_eq,
      markovChainLaw_timeReversed_const_eq_infinitePi]
  have hprob_comm : P.real {ω | (canonicalFeatures 0 ω).community = 0} = 1 := by
    have huniv : {ω : CanonicalSpace N 1 1 | (canonicalFeatures 0 ω).community = 0} = Set.univ := by
      ext ω; simp [Subsingleton.elim ((canonicalFeatures 0 ω).community) 0]
    rw [huniv, probReal_univ]
  have hC00 : C 0 0 = 1 / 2 := by
    simp [C, linearPeerMatrix_apply, hprob_comm, cMat]
  have hC0_00 : C0 0 0 = 1 / 2 := by
    simp [C0, linearInfluencerMatrix_apply, hprob_comm, c0Mat]
  have hc0 : 0 ≤ C 0 0 := by rw [hC00]; norm_num
  have hc1 : C 0 0 < 1 := by rw [hC00]; norm_num
  have hcum1 : cumulant P_inf 1 P = 1 / 2 := by
    rw [cumulant_one_mkvLimitOpinion_singleClass hc0 hc1 C0 measurable_canonicalInfluencers,
      singleClass_integral_mkvLimitOpinion hc0 hc1 C0
        (invariant_const_kernel fairSingleInfluencerLaw) hX0_law hY_law
        measurable_canonicalInfluencers measurable_canonicalInfluencers]
    have hX0_0 : HasLaw (canonicalInfluencers 0) fairSingleInfluencerLaw P :=
      hasLaw_eval_of_invariant (invariant_const_kernel fairSingleInfluencerLaw) hX0_law 0
    let g : (Fin 1 → Fin 2) → ℝ := fun y ↦ (C0.mulVec (fun m ↦ opinionVal (y m))) 0
    have hg_m : Measurable g := .of_discrete
    have hint_P0 : ∫ ω, (C0.mulVec (fun m ↦ opinionVal (canonicalInfluencers 0 ω m))) 0 ∂P =
        1 / 4 := by
      change ∫ ω, g (canonicalInfluencers 0 ω) ∂P = 1 / 4
      rw [← integral_map (measurable_canonicalInfluencers 0).aemeasurable hg_m.aestronglyMeasurable,
        hX0_0.map_eq, fairSingleInfluencerLaw_def,
        integral_map (Measurable.of_discrete (f := fun (x : Fin 2) (_ : Fin 1) ↦ x)).aemeasurable
          hg_m.aestronglyMeasurable,
        integral_bernoulliMeasure]
      simp only [g, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hC0_00, opinionVal_one, opinionVal_zero, smul_eq_mul]
      norm_num
    rw [hC00, hint_P0]
    norm_num
  have hcent1 : centralMoment P_inf 1 P = 0 := centralMoment_one
  exact ⟨hreal, hlin, hX0_law, hcum1, hcent1, by rw [hcum1, hcent1]; norm_num⟩

end CumulantScaling

/-! ### Remark 4.1: Bernoulli convolutions, Jessen--Wintner, Uniform/Cantor, and social inertia -/

section RemarkBernoulliConvolutions

/-- Affine bijection $\beta \mapsto \frac{1}{2}\bigl(\frac{1 - c}{c}\beta + 1\bigr)$ mapping the
standardized Bernoulli convolution $\beta = \frac{c}{1 - c}(2 P_\infty - 1)$ back to the limiting
public opinion $P_\infty$. -/
def bernoulliToOpinionAffine (c β : ℝ) : ℝ := (((1 - c) / c) * β + 1) / 2

lemma bernoulliToOpinionAffine_def (c β : ℝ) :
    bernoulliToOpinionAffine c β = (((1 - c) / c) * β + 1) / 2 := by rfl

@[simp, grind =] lemma bernoulliToOpinionAffine_apply (c β : ℝ) :
    bernoulliToOpinionAffine c β = (((1 - c) / c) * β + 1) / 2 := by rfl

lemma bernoulliToOpinionAffine_left_inv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    bernoulliToOpinionAffine c ((c / (1 - c)) * (2 * x - 1)) = x := by
  have hc_ne : c ≠ 0 := hc0.ne'
  have h1c_ne : 1 - c ≠ 0 := by linarith
  rw [bernoulliToOpinionAffine_apply]
  field_simp [hc_ne, h1c_ne]
  ring

lemma bernoulliToOpinionAffine_right_inv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (β : ℝ) :
    (c / (1 - c)) * (2 * bernoulliToOpinionAffine c β - 1) = β := by
  have hc_ne : c ≠ 0 := hc0.ne'
  have h1c_ne : 1 - c ≠ 0 := by linarith
  rw [bernoulliToOpinionAffine_apply]
  field_simp [hc_ne, h1c_ne]
  ring

/-- Pointwise series identity (`DHM_VoterSubmitted.tex` line 1054): when $K = 1$, $M_0 = 1$,
$c = C_{0,0} \in [0, 1)$, and $C^0_{0,0} = 1 - c$, the rescaled limiting opinion
$\beta = \frac{c}{1 - c}(2 P_\infty - 1)$ equals `ProbabilityTheory.bernoulliConvolutionSeries c`
evaluated on the boolean trajectory `k ↦ decide (Y (k + 1) ω' 0 = 1)`. -/
theorem bernoulliTransform_mkvLimitOpinion_eq_series {Ω' : Type*}
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 1 - C 0 0)
    (Y : ℕ → Ω' → Fin 1 → Fin 2) (ω' : Ω') :
    (C 0 0 / (1 - C 0 0)) * (2 * mkvLimitOpinion C C0 Y ω' 0 - 1) =
      ProbabilityTheory.bernoulliConvolutionSeries (C 0 0)
        (fun k ↦ decide (Y (k + 1) ω' 0 = 1)) := by
  let c : ℝ := C 0 0
  have hc_abs : |c| < 1 := by rw [abs_of_nonneg hc0]; exact hc1
  have h1c_ne : 1 - c ≠ 0 := by linarith
  have hgeo : HasSum (fun k : ℕ ↦ c ^ k) (1 - c)⁻¹ := hasSum_geometric_of_lt_one hc0 hc1
  have hone : (1 : ℝ) = (1 - c) * ∑' k : ℕ, c ^ k := by
    rw [hgeo.tsum_eq, mul_inv_cancel₀ h1c_ne]
  have hlim : mkvLimitOpinion C C0 Y ω' 0 =
      (1 - c) * ∑' k : ℕ, c ^ k * opinionVal (Y (k + 1) ω' 0) := by
    rw [singleClass_mkvLimitOpinion_eq hc0 hc1 C0 Y ω', ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hC0]
    ring
  have hsum_op : Summable (fun k : ℕ ↦ c ^ k * opinionVal (Y (k + 1) ω' 0)) :=
    summable_geom_mul_bounded hc0 hc1 fun k ↦ by
      rw [abs_of_nonneg (opinionVal_nonneg _)]
      exact opinionVal_le_one _
  have hsum2 : Summable (fun k : ℕ ↦ c ^ k * (2 * opinionVal (Y (k + 1) ω' 0))) :=
    (hsum_op.mul_left 2).congr fun k ↦ by ring
  have h2P : 2 * mkvLimitOpinion C C0 Y ω' 0 - 1 =
      (1 - c) * ∑' k : ℕ, c ^ k * (2 * opinionVal (Y (k + 1) ω' 0) - 1) := by
    rw [hlim]
    conv_lhs => enter [2]; rw [hone]
    have hmul2 : 2 * ((1 - c) * ∑' k : ℕ, c ^ k * opinionVal (Y (k + 1) ω' 0)) =
        (1 - c) * ∑' k : ℕ, c ^ k * (2 * opinionVal (Y (k + 1) ω' 0)) := by
      rw [show 2 * ((1 - c) * ∑' k : ℕ, c ^ k * opinionVal (Y (k + 1) ω' 0)) =
        (1 - c) * (2 * ∑' k : ℕ, c ^ k * opinionVal (Y (k + 1) ω' 0)) by ring, ← tsum_mul_left]
      congr 1; refine tsum_congr fun k ↦ by ring
    rw [hmul2, ← mul_sub, ← hsum2.tsum_sub hgeo.summable]
    congr 1; refine tsum_congr fun k ↦ by ring
  rw [h2P, ProbabilityTheory.bernoulliConvolutionSeries_of_abs_lt_one hc_abs]
  have hcancel : (c / (1 - c)) * ((1 - c) * ∑' k : ℕ, c ^ k *
      (2 * opinionVal (Y (k + 1) ω' 0) - 1)) =
      c * ∑' k : ℕ, c ^ k * (2 * opinionVal (Y (k + 1) ω' 0) - 1) := by
    field_simp [h1c_ne]
  rw [hcancel, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hy : Y (k + 1) ω' 0 = 0 ∨ Y (k + 1) ω' 0 = 1 := by
    generalize Y (k + 1) ω' 0 = z
    fin_cases z <;> simp
  rcases hy with hy0 | hy1
  · simp [hy0, pow_succ']
  · rw [hy1, opinionVal_one, pow_succ',
      show (if decide ((1 : Fin 2) = 1) then (1 : ℝ) else -1) = 1 by simp]
    ring

private lemma map_decide_eq_cantorUniformMeasure {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    P'.map (fun ω' k ↦ decide (Y (k + 1) ω' 0 = 1)) = MeasureTheory.cantorUniformMeasure := by
  let d : (Fin 1 → Fin 2) → Bool := fun y ↦ decide (y 0 = 1)
  have hd_m : Measurable d := .of_discrete
  let B : ℕ → Ω' → Bool := fun k ω' ↦ d (Y (k + 1) ω')
  have hB_m (k : ℕ) : Measurable (B k) := hd_m.comp (hY_m (k + 1))
  have hB_indep : iIndepFun B P' :=
    (hY_indep.precomp (add_left_injective 1)).comp (fun _ ↦ d) (fun _ ↦ hd_m)
  have hB_marg (k : ℕ) : P'.map (B k) = MeasureTheory.uniformBoolPMF.toMeasure := by
    have hmap : P'.map (B k) = fairSingleInfluencerLaw.map d := by
      change P'.map (d ∘ Y (k + 1)) = _
      rw [← Measure.map_map hd_m (hY_m (k + 1)), (hY_law (k + 1)).map_eq]
    rw [hmap, fairSingleInfluencerLaw_def,
      Measure.map_map hd_m (Measurable.of_discrete (f := fun (x : Fin 2) (_ : Fin 1) ↦ x)),
      map_bernoulliMeasure]
    refine Measure.ext_of_singleton fun b ↦ ?_
    cases b
    · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        MeasureTheory.uniformBoolPMF_apply,
        bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
          (by decide) (by decide),
        ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
      simp [unitInterval.coe_symm_eq]
      norm_num
    · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        MeasureTheory.uniformBoolPMF_apply,
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
          (by decide) (by decide),
        ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
      simp
  rw [show (fun ω' k ↦ decide (Y (k + 1) ω' 0 = 1)) = fun ω' k ↦ B k ω' from rfl,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hB_m).mp hB_indep,
    MeasureTheory.cantorUniformMeasure_def]
  congr 1; funext k; exact hB_marg k

/-- **Remark 4.1 (standardized Bernoulli-convolution law)**: when $K = 1$, $M_0 = 1$,
$c = C_{0,0} \in [0, 1)$, $C^0_{0,0} = 1 - c$, and `Y` is an i.i.d. sequence of fair
`Bernoulli(1/2)` influencer opinions, $\beta = \frac{c}{1 - c}(2 P_\infty - 1)$ has law
`ProbabilityTheory.bernoulliConvolution c`. -/
theorem hasLaw_bernoulliTransform_mkvLimitOpinion {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 1 - C 0 0)
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    HasLaw (fun ω' ↦ (C 0 0 / (1 - C 0 0)) * (2 * mkvLimitOpinion C C0 Y ω' 0 - 1))
      (ProbabilityTheory.bernoulliConvolution (C 0 0)) P' := by
  have hC_lt : ‖C‖ < 1 := by rwa [frobenius_norm_fin1_eq hc0]
  have hm : Measurable (fun ω' ↦ (C 0 0 / (1 - C 0 0)) * (2 * mkvLimitOpinion C C0 Y ω' 0 - 1)) :=
    measurable_const.mul
      ((measurable_const.mul ((measurable_pi_apply 0).comp
        (measurable_mkvLimitOpinion hC_lt C0 hY_m))).sub measurable_const)
  refine ⟨hm.aemeasurable, ?_⟩
  have heq : (fun ω' ↦ (C 0 0 / (1 - C 0 0)) * (2 * mkvLimitOpinion C C0 Y ω' 0 - 1)) =
      ProbabilityTheory.bernoulliConvolutionSeries (C 0 0) ∘
        (fun ω' k ↦ decide (Y (k + 1) ω' 0 = 1)) :=
    funext fun ω' ↦ bernoulliTransform_mkvLimitOpinion_eq_series hc0 hc1 hC0 Y ω'
  have henc_m : Measurable (fun ω' k ↦ decide (Y (k + 1) ω' 0 = 1)) :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := fun y : Fin 1 → Fin 2 ↦ decide (y 0 = 1))).comp (hY_m (k + 1))
  rw [heq, ← Measure.map_map (ProbabilityTheory.measurable_bernoulliConvolutionSeries (C 0 0))
    henc_m, map_decide_eq_cantorUniformMeasure hY_m hY_indep hY_law,
    ← ProbabilityTheory.bernoulliConvolution_def]

/-- Exact pushforward law of $P_\infty$ for $c \in (0, 1)$: the distribution of
`mkvLimitOpinion C C0 Y · 0` equals `(bernoulliConvolution c).map (bernoulliToOpinionAffine c)`. -/
theorem map_mkvLimitOpinion_eq_map_bernoulliConvolution {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 < C 0 0) (hc1 : C 0 0 < 1)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 1 - C 0 0)
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) =
      (ProbabilityTheory.bernoulliConvolution (C 0 0)).map
        (bernoulliToOpinionAffine (C 0 0)) := by
  have hβ := hasLaw_bernoulliTransform_mkvLimitOpinion hc0.le hc1 hC0 hY_m hY_indep hY_law
  have haff_m : Measurable (bernoulliToOpinionAffine (C 0 0)) := by
    unfold bernoulliToOpinionAffine; fun_prop
  have hcomp : bernoulliToOpinionAffine (C 0 0) ∘
      (fun ω' ↦ (C 0 0 / (1 - C 0 0)) * (2 * mkvLimitOpinion C C0 Y ω' 0 - 1)) =
      fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0 :=
    funext fun ω' ↦ bernoulliToOpinionAffine_left_inv hc0 hc1 _
  rw [← hβ.map_eq, AEMeasurable.map_map_of_aemeasurable haff_m.aemeasurable hβ.aemeasurable, hcomp]

private lemma volume_preimage_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) (s : Set ℝ) :
    volume ((fun x : ℝ ↦ a * x + b) ⁻¹' s) = ENNReal.ofReal |a⁻¹| * volume s := by
  have hpre : (fun x : ℝ ↦ a * x + b) ⁻¹' s = (a * ·) ⁻¹' ((· + b) ⁻¹' s) := rfl
  rw [hpre, Real.volume_preimage_mul_left ha, measure_preimage_add_right volume b s]

private lemma map_affine_absolutelyContinuous {μ : Measure ℝ} (hac : μ ≪ volume)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    μ.map (fun x : ℝ ↦ a * x + b) ≪ volume := by
  have hf_m : Measurable (fun x : ℝ ↦ a * x + b) := by fun_prop
  refine Measure.AbsolutelyContinuous.mk fun s hsm hvol ↦ ?_
  rw [Measure.map_apply hf_m hsm]
  refine hac ?_
  rw [volume_preimage_affine ha b s, hvol, mul_zero]

private lemma map_affine_mutuallySingular {μ : Measure ℝ} (hsing : μ ⟂ₘ volume)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    μ.map (fun x : ℝ ↦ a * x + b) ⟂ₘ volume := by
  rcases hsing with ⟨S, hS_m, hμS, hvolSc⟩
  let f : ℝ → ℝ := fun x ↦ a * x + b
  let g : ℝ → ℝ := fun y ↦ a⁻¹ * y + (-a⁻¹ * b)
  have hf_m : Measurable f := by fun_prop
  have hg_m : Measurable g := by fun_prop
  have hgf (x : ℝ) : g (f x) = x := by dsimp [f, g]; field_simp [ha]; ring
  refine ⟨g ⁻¹' S, hS_m.preimage hg_m, ?_, ?_⟩
  · rw [Measure.map_apply hf_m (hS_m.preimage hg_m)]
    have hpre : f ⁻¹' (g ⁻¹' S) = S := by ext x; simp [hgf]
    rwa [hpre]
  · have hcompl : (g ⁻¹' S)ᶜ = g ⁻¹' Sᶜ := rfl
    rw [hcompl, volume_preimage_affine (inv_ne_zero ha) (-a⁻¹ * b) Sᶜ, hvolSc, mul_zero]

private lemma map_affine_ac_and_memLp_two_rnDeriv {μ : Measure ℝ} [SigmaFinite μ]
    (hac : μ ≪ volume)
    (hLp : MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    let ν := μ.map (fun x : ℝ ↦ a * x + b)
    ν ≪ volume ∧ MemLp (fun y : ℝ ↦ (ν.rnDeriv volume y).toReal) 2 volume := by
  intro ν
  let f : ℝ → ℝ := fun x ↦ a * x + b
  let g : ℝ → ℝ := fun y ↦ a⁻¹ * y + (-a⁻¹ * b)
  have hf_m : Measurable f := by fun_prop
  have hg_m : Measurable g := by fun_prop
  have ha_ne : a ≠ 0 := ha.ne'
  have hgf (x : ℝ) : g (f x) = x := by dsimp [f, g]; field_simp [ha_ne]; ring
  have hfg (y : ℝ) : f (g y) = y := by dsimp [f, g]; field_simp [ha_ne]; ring
  have hvol_map_g : volume.map g = ENNReal.ofReal a • volume := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hg_m hs, volume_preimage_affine (inv_ne_zero ha_ne) (-a⁻¹ * b) s,
      inv_inv, abs_of_pos ha, smul_apply, smul_eq_mul]
  let w : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal a⁻¹ * μ.rnDeriv volume (g y)
  have hw_m : Measurable w :=
    measurable_const.mul ((Measure.measurable_rnDeriv μ volume).comp hg_m)
  have hν_wd : ν = volume.withDensity w := by
    have hμ_wd : μ = volume.withDensity (μ.rnDeriv volume) :=
      (Measure.withDensity_rnDeriv_eq μ volume hac).symm
    refine Measure.ext fun B hB ↦ ?_
    rw [show ν B = μ (f ⁻¹' B) from Measure.map_apply hf_m hB]
    conv_lhs => rw [hμ_wd]
    rw [withDensity_apply _ (hB.preimage hf_m), withDensity_apply _ hB]
    have h_ind (y : ℝ) :
        B.indicator w y =
          ENNReal.ofReal a⁻¹ * (f ⁻¹' B).indicator (μ.rnDeriv volume) (g y) := by
      by_cases hy : y ∈ B
      · have hgy : g y ∈ f ⁻¹' B := by simpa [hfg] using hy
        simp [w, hy, hgy]
      · have hgy : g y ∉ f ⁻¹' B := by simpa [hfg] using hy
        simp [w, hy, hgy]
    have hl : ∫⁻ y in B, w y ∂volume =
        ENNReal.ofReal a⁻¹ * ∫⁻ y, (f ⁻¹' B).indicator (μ.rnDeriv volume) (g y) ∂volume := by
      rw [← lintegral_indicator hB]
      simp_rw [h_ind]
      exact lintegral_const_mul _
        (((Measure.measurable_rnDeriv μ volume).indicator (hB.preimage hf_m)).comp hg_m)
    rw [hl, ← lintegral_map ((Measure.measurable_rnDeriv μ volume).indicator (hB.preimage hf_m))
      hg_m, hvol_map_g, lintegral_smul_measure, lintegral_indicator (hB.preimage hf_m),
      smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
      inv_mul_cancel₀ ha_ne, ENNReal.ofReal_one, one_mul]
  have hν_ac : ν ≪ volume := map_affine_absolutelyContinuous hac ha_ne b
  have hrn_ae : (fun y : ℝ ↦ (ν.rnDeriv volume y).toReal) =ᵐ[volume]
      fun y ↦ a⁻¹ * (μ.rnDeriv volume (g y)).toReal := by
    have hae1 : ν.rnDeriv volume =ᵐ[volume] w := by
      rw [hν_wd]
      exact Measure.rnDeriv_withDensity volume hw_m
    filter_upwards [hae1] with y hy
    rw [hy]
    simp only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)]
  let e : ℝ ≃ᵐ ℝ :=
    { toEquiv :=
        { toFun := g
          invFun := f
          left_inv := hfg
          right_inv := hgf }
      measurable_toFun := hg_m
      measurable_invFun := hf_m }
  let ρ : ℝ → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  have hρ_map : MemLp ρ 2 (volume.map e) := by
    change MemLp ρ 2 (volume.map g)
    rw [hvol_map_g]
    exact hLp.smul_measure ENNReal.ofReal_ne_top
  have hρ_comp : MemLp (ρ ∘ g) 2 volume := (e.memLp_map_measure_iff).mp hρ_map
  exact ⟨hν_ac, (hρ_comp.const_mul a⁻¹).ae_eq hrn_ae.symm⟩

private lemma bernoulliToOpinionAffine_eq_linear (c : ℝ) :
    bernoulliToOpinionAffine c = fun β : ℝ ↦ ((1 - c) / (2 * c)) * β + 1 / 2 := by
  funext β
  rw [bernoulliToOpinionAffine_apply]
  ring

/-- **Remark 4.1 (Jessen--Wintner pure-type dichotomy for $P_\infty$)**: for every $c \in (0, 1)$,
the limiting public-opinion law `P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0)` is either
absolutely continuous or mutually singular with respect to Lebesgue measure. -/
theorem map_mkvLimitOpinion_ac_or_mutuallySingular {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 < C 0 0) (hc1 : C 0 0 < 1)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 1 - C 0 0)
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) ≪ volume ∨
      P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) ⟂ₘ volume := by
  rw [map_mkvLimitOpinion_eq_map_bernoulliConvolution hc0 hc1 hC0 hY_m hY_indep hY_law,
    bernoulliToOpinionAffine_eq_linear]
  have ha : (1 - C 0 0) / (2 * C 0 0) ≠ 0 :=
    div_ne_zero (by linarith) (mul_ne_zero two_ne_zero hc0.ne')
  rcases ProbabilityTheory.bernoulliConvolution_ac_or_mutuallySingular (C 0 0) with hac | hsing
  · exact Or.inl (map_affine_absolutelyContinuous hac ha (1 / 2))
  · exact Or.inr (map_affine_mutuallySingular hsing ha (1 / 2))

/-- **Remark 4.1 ($c = 1/2$ uniform distribution)**: when $c = 1/2$ and $c^0 = 1/2$, the limiting
public-opinion distribution of $P_\infty$ is `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_mkvLimitOpinion_half {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hC : C 0 0 = 1 / 2)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 1 / 2)
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hc0 : 0 < C 0 0 := by rw [hC]; norm_num
  have hc1 : C 0 0 < 1 := by rw [hC]; norm_num
  have hC0' : C0 0 0 = 1 - C 0 0 := by rw [hC0, hC]; norm_num
  rw [map_mkvLimitOpinion_eq_map_bernoulliConvolution hc0 hc1 hC0' hY_m hY_indep hY_law, hC]
  have haff : bernoulliToOpinionAffine (1 / 2) = fun β : ℝ ↦ (β + 1) / 2 := by
    funext β; rw [bernoulliToOpinionAffine_apply]; ring
  rw [haff, ProbabilityTheory.map_bernoulliConvolution_half]

/-- **Remark 4.1 ($c = 1/3$ Cantor distribution)**: when $c = 1/3$ and $c^0 = 2/3$, the limiting
public-opinion distribution of $P_\infty$ is the middle-thirds Cantor distribution
`TauCeti.cantorStieltjesFunction.measure`. -/
theorem map_mkvLimitOpinion_one_third {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hC : C 0 0 = 1 / 3)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 2 / 3)
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) =
      TauCeti.cantorStieltjesFunction.measure := by
  have hc0 : 0 < C 0 0 := by rw [hC]; norm_num
  have hc1 : C 0 0 < 1 := by rw [hC]; norm_num
  have hC0' : C0 0 0 = 1 - C 0 0 := by rw [hC0, hC]; norm_num
  rw [map_mkvLimitOpinion_eq_map_bernoulliConvolution hc0 hc1 hC0' hY_m hY_indep hY_law, hC]
  have haff : bernoulliToOpinionAffine (1 / 3) = fun β : ℝ ↦ β + 1 / 2 := by
    funext β; rw [bernoulliToOpinionAffine_apply]; ring
  rw [haff, ProbabilityTheory.map_bernoulliConvolution_one_third]

/-- Generalized Cantor set in `[0, 1]` supporting the limiting public opinion $P_\infty$ for
$c \in (0, 1/2)$, obtained as the affine image of `ProbabilityTheory.generalizedCantorSet c`. -/
def opinionGeneralizedCantorSet (c : ℝ) : Set ℝ :=
  bernoulliToOpinionAffine c '' ProbabilityTheory.generalizedCantorSet c

lemma opinionGeneralizedCantorSet_def (c : ℝ) :
    opinionGeneralizedCantorSet c =
      bernoulliToOpinionAffine c '' ProbabilityTheory.generalizedCantorSet c := by rfl

/-- Compactness of `opinionGeneralizedCantorSet c` for every `c : ℝ`. -/
theorem isCompact_opinionGeneralizedCantorSet (c : ℝ) :
    IsCompact (opinionGeneralizedCantorSet c) :=
  (ProbabilityTheory.isCompact_generalizedCantorSet c).image
    (by unfold bernoulliToOpinionAffine; fun_prop)

/-- For $c \in (0, 1)$, `opinionGeneralizedCantorSet c` is contained in `[0, 1]`. -/
theorem opinionGeneralizedCantorSet_subset_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    opinionGeneralizedCantorSet c ⊆ Set.Icc 0 1 := by
  rintro _ ⟨β, hβ, rfl⟩
  rw [ProbabilityTheory.generalizedCantorSet_of_mem_Ioo hc0 hc1] at hβ
  have h0 := Set.mem_iInter.mp hβ 0
  rcases Set.mem_iUnion.mp h0 with ⟨_, hmem⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, zero_add, pow_one,
    Set.mem_Icc] at hmem
  have h1c_pos : 0 < 1 - c := by linarith
  have hlo : -1 ≤ ((1 - c) / c) * β := by
    have hmul := mul_le_mul_of_nonneg_left hmem.1 (div_nonneg h1c_pos.le hc0.le)
    have hsimp : ((1 - c) / c) * -(c / (1 - c)) = -1 := by
      field_simp [hc0.ne', h1c_pos.ne']
    rwa [hsimp] at hmul
  have hhi : ((1 - c) / c) * β ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hmem.2 (div_nonneg h1c_pos.le hc0.le)
    have hsimp : ((1 - c) / c) * (c / (1 - c)) = 1 := by
      field_simp [hc0.ne', h1c_pos.ne']
    rwa [hsimp] at hmul
  rw [bernoulliToOpinionAffine_apply]
  exact ⟨by linarith, by linarith⟩

/-- For $c \in (0, 1)$, every sample value of $P_\infty$ lies in `opinionGeneralizedCantorSet c`,
so its complement has pushforward measure zero. -/
theorem map_mkvLimitOpinion_compl_opinionGeneralizedCantorSet {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 < C 0 0) (hc1 : C 0 0 < 1)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 1 - C 0 0)
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    (P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0))
      (opinionGeneralizedCantorSet (C 0 0))ᶜ = 0 := by
  rw [map_mkvLimitOpinion_eq_map_bernoulliConvolution hc0 hc1 hC0 hY_m hY_indep hY_law]
  have haff_m : Measurable (bernoulliToOpinionAffine (C 0 0)) := by
    unfold bernoulliToOpinionAffine; fun_prop
  have hc_m : MeasurableSet (opinionGeneralizedCantorSet (C 0 0))ᶜ :=
    (isCompact_opinionGeneralizedCantorSet (C 0 0)).isClosed.measurableSet.compl
  rw [Measure.map_apply haff_m hc_m]
  refine measure_mono_null ?_
    (ProbabilityTheory.bernoulliConvolution_compl_generalizedCantorSet_eq_zero hc0 hc1)
  intro β hβ hmem
  exact hβ ⟨β, hmem, rfl⟩

/-- **Remark 4.1 (subcritical $0 < c < 1/2$ generalized Cantor support and singularity)**: for
every $c \in (0, 1/2)$, `opinionGeneralizedCantorSet c` has Lebesgue measure `0` and the limiting
public-opinion law is mutually singular with respect to Lebesgue measure. -/
theorem mutuallySingular_map_mkvLimitOpinion_of_lt_half {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 < C 0 0) (hc_half : C 0 0 < 1 / 2)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 1 - C 0 0)
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    volume (opinionGeneralizedCantorSet (C 0 0)) = 0 ∧
      P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) ⟂ₘ volume := by
  have hc1 : C 0 0 < 1 := by linarith
  let c := C 0 0
  have ha : (1 - c) / (2 * c) ≠ 0 :=
    div_ne_zero (by dsimp [c]; linarith) (mul_ne_zero two_ne_zero hc0.ne')
  have hvol : volume (opinionGeneralizedCantorSet c) = 0 := by
    let g : ℝ → ℝ := fun x ↦ (c / (1 - c)) * (2 * x - 1)
    have hsub : opinionGeneralizedCantorSet c ⊆ g ⁻¹' ProbabilityTheory.generalizedCantorSet c := by
      rintro _ ⟨β, hβ, rfl⟩
      change (c / (1 - c)) * (2 * bernoulliToOpinionAffine c β - 1) ∈
        ProbabilityTheory.generalizedCantorSet c
      rwa [bernoulliToOpinionAffine_right_inv hc0 hc1 β]
    have hg_lin : g = fun x : ℝ ↦ ((2 * c) / (1 - c)) * x + (-(c / (1 - c))) := by
      funext x; dsimp [g]; ring
    have hg_ne : (2 * c) / (1 - c) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hc0.ne') (by dsimp [c]; linarith)
    refine measure_mono_null hsub ?_
    rw [hg_lin, volume_preimage_affine hg_ne,
      ProbabilityTheory.volume_generalizedCantorSet_eq_zero hc0 hc_half, mul_zero]
  have hsing : P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) ⟂ₘ volume := by
    rw [map_mkvLimitOpinion_eq_map_bernoulliConvolution hc0 hc1 hC0 hY_m hY_indep hY_law,
      bernoulliToOpinionAffine_eq_linear]
    exact map_affine_mutuallySingular
      (ProbabilityTheory.mutuallySingular_bernoulliConvolution_of_lt_half hc0 hc_half) ha (1 / 2)
  exact ⟨hvol, hsing⟩

/-- Single-class `[0, 1]` invariance of the deterministic trajectory `linearMkvProcess` when
$c \in [0, 1]$, $p_0 \in [0, 1]$, and influencer weight $c^0 = 1 - c$. -/
theorem linearMkvProcess_singleClass_mem_Icc {c p0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : p0 ∈ Set.Icc 0 1) (x0 : ℕ → Fin 1 → Fin 2) (t : ℕ) :
    linearMkvProcess (Matrix.of fun _ _ : Fin 1 ↦ c) ![p0]
      (fun s ↦ ![(1 - c) * opinionVal (x0 s 0)]) t 0 ∈ Set.Icc 0 1 := by
  induction t with
  | zero => simpa using hp0
  | succ t ih =>
      simp only [linearMkvProcess_succ, Pi.add_apply, Matrix.mulVec, dotProduct,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
        Matrix.cons_val_zero]
      have h1c : 0 ≤ 1 - c := by linarith
      have hop := opinionVal_mem_Icc (x0 t 0)
      exact ⟨add_nonneg (mul_nonneg hc0 ih.1) (mul_nonneg h1c hop.1),
        by nlinarith [ih.2, hop.2]⟩

/-- **Remark 4.1 social-inertia lower jump bound** (lines 1062--1063): when the major influencer
has opinion `1` at step `t`, the next public opinion `P(t + 1)` is at least `1 - c` (e.g., at least
`2/3` when `c = 1/3`), even starting from `0`. -/
theorem linearMkvProcess_singleClass_ge_one_sub_of_one {c p0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : p0 ∈ Set.Icc 0 1) (x0 : ℕ → Fin 1 → Fin 2) (t : ℕ) (hx : x0 t 0 = 1) :
    1 - c ≤ linearMkvProcess (Matrix.of fun _ _ : Fin 1 ↦ c) ![p0]
      (fun s ↦ ![(1 - c) * opinionVal (x0 s 0)]) (t + 1) 0 := by
  have ht := linearMkvProcess_singleClass_mem_Icc hc0 hc1 hp0 x0 t
  simp only [linearMkvProcess_succ, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_zero, hx,
    opinionVal_one, mul_one]
  nlinarith [ht.1]

/-- **Remark 4.1 social-inertia upper jump bound** (lines 1062--1063): when the major influencer
has opinion `0` at step `t`, the next public opinion `P(t + 1)` is at most `c` (e.g., at most `1/3`
when `c = 1/3`), even starting from `1`. -/
theorem linearMkvProcess_singleClass_le_of_zero {c p0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : p0 ∈ Set.Icc 0 1) (x0 : ℕ → Fin 1 → Fin 2) (t : ℕ) (hx : x0 t 0 = 0) :
    linearMkvProcess (Matrix.of fun _ _ : Fin 1 ↦ c) ![p0]
      (fun s ↦ ![(1 - c) * opinionVal (x0 s 0)]) (t + 1) 0 ≤ c := by
  have ht := linearMkvProcess_singleClass_mem_Icc hc0 hc1 hp0 x0 t
  simp only [linearMkvProcess_succ, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_zero, hx,
    opinionVal_zero, mul_zero, add_zero]
  nlinarith [ht.2]

/-- **Remark 4.1 forbidden trajectory interval** (lines 1062--1063): for every initial opinion
$p_0 \in [0, 1]$, every binary influencer trajectory `x0`, and every positive time $t \ge 1$, the
public opinion `linearMkvProcess` never visits the open interval `(c, 1 - c)`. -/
theorem linearMkvProcess_singleClass_notMem_Ioo {c p0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : p0 ∈ Set.Icc 0 1) (x0 : ℕ → Fin 1 → Fin 2) {t : ℕ} (ht : 1 ≤ t) :
    linearMkvProcess (Matrix.of fun _ _ : Fin 1 ↦ c) ![p0]
      (fun s ↦ ![(1 - c) * opinionVal (x0 s 0)]) t 0 ∉ Set.Ioo c (1 - c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hx : x0 k 0 = 0 ∨ x0 k 0 = 1 := by
    generalize x0 k 0 = z
    fin_cases z <;> simp
  rcases hx with hx0 | hx1
  · have hle := linearMkvProcess_singleClass_le_of_zero hc0 hc1 hp0 x0 k hx0
    exact fun hmem ↦ not_lt_of_ge hle hmem.1
  · have hge := linearMkvProcess_singleClass_ge_one_sub_of_one hc0 hc1 hp0 x0 k hx1
    exact fun hmem ↦ not_lt_of_ge hge hmem.2

/-- Specialization of the social-inertia forbidden interval to $c = 1/3$: for all $t \ge 1$, the
public opinion never visits $(1/3, 2/3)$ (`DHM_VoterSubmitted.tex` line 1063). -/
theorem linearMkvProcess_one_third_notMem_Ioo {p0 : ℝ} (hp0 : p0 ∈ Set.Icc 0 1)
    (x0 : ℕ → Fin 1 → Fin 2) {t : ℕ} (ht : 1 ≤ t) :
    linearMkvProcess (Matrix.of fun _ _ : Fin 1 ↦ (1 / 3 : ℝ)) ![p0]
      (fun s ↦ ![(2 / 3 : ℝ) * opinionVal (x0 s 0)]) t 0 ∉ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
  have h1 : (2 / 3 : ℝ) = 1 - 1 / 3 := by norm_num
  rw [h1]
  exact linearMkvProcess_singleClass_notMem_Ioo (by norm_num) (by norm_num) hp0 x0 ht

/-- At $c = 1/2$, the forbidden jump interval $(c, 1 - c) = (1/2, 1/2)$ collapses to the empty set
(`DHM_VoterSubmitted.tex` line 1063). -/
theorem socialInertiaGap_half_eq_empty :
    Set.Ioo (1 / 2 : ℝ) (1 - 1 / 2) = ∅ := by norm_num

/-- **Remark 4.1 (Solomyak almost-everywhere $L^2$-density for $P_\infty$ on $(1/2, 1)$)**: for
Lebesgue-almost every $c \in (1/2, 1)$, the limiting public-opinion distribution of $P_\infty$
(with $C_{0,0} = c$ and $C^0_{0,0} = 1 - c$) is absolutely continuous with respect to Lebesgue
measure and has an $L^2(\mathbb{R})$ Radon--Nikodym density. -/
theorem ae_map_mkvLimitOpinion_ac_memLp_two_Ioo {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    ∀ᵐ c ∂(Measure.restrict volume (Set.Ioo (1 / 2 : ℝ) 1)),
      let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
      let C0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 - c
      let μ := P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0)
      μ ≪ volume ∧ MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ProbabilityTheory.solomyak_bernoulliConvolution_ae_ac_memLp_two] with c ⟨hc_half, hc1⟩
      ⟨hac, hLp⟩
  have hc0 : 0 < c := by linarith
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  let C0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 - c
  have hmap := map_mkvLimitOpinion_eq_map_bernoulliConvolution (C := C) (C0 := C0)
    (by simpa [C] using hc0) (by simpa [C] using hc1) (by simp [C, C0]) hY_m hY_indep hY_law
  change (P'.map fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) ≪ volume ∧ _
  rw [hmap, show C 0 0 = c from rfl, bernoulliToOpinionAffine_eq_linear]
  have ha_pos : 0 < (1 - c) / (2 * c) :=
    div_pos (by linarith) (mul_pos zero_lt_two hc0)
  exact map_affine_ac_and_memLp_two_rnDeriv hac hLp ha_pos (1 / 2)

/-- **Remark 4.1 (Erdős golden-ratio singular example in $(1/2, 1)$)**: at the reciprocal golden
ratio $c = (\sqrt{5} - 1) / 2 \in (1/2, 1)$, the limiting public-opinion distribution of $P_\infty$
is mutually singular with respect to Lebesgue measure (proved under standard Lean axioms). -/
theorem mutuallySingular_map_mkvLimitOpinion_invGoldenRatio {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hC : C 0 0 = ProbabilityTheory.invGoldenRatio)
    {C0 : Matrix (Fin 1) (Fin 1) ℝ} (hC0 : C0 0 0 = 1 - ProbabilityTheory.invGoldenRatio)
    {Y : ℕ → Ω' → Fin 1 → Fin 2} (hY_m : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P') (hY_law : ∀ t, HasLaw (Y t) fairSingleInfluencerLaw P') :
    ProbabilityTheory.invGoldenRatio ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      P'.map (fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0) ⟂ₘ volume := by
  obtain ⟨hlo, hhi⟩ := ProbabilityTheory.invGoldenRatio_mem_Ioo
  have hc0 : 0 < C 0 0 := by rw [hC]; linarith
  have hc1 : C 0 0 < 1 := by rw [hC]; exact hhi
  have hC0' : C0 0 0 = 1 - C 0 0 := by rw [hC0, hC]
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  rw [map_mkvLimitOpinion_eq_map_bernoulliConvolution hc0 hc1 hC0' hY_m hY_indep hY_law,
    hC, bernoulliToOpinionAffine_eq_linear]
  have ha : (1 - ProbabilityTheory.invGoldenRatio) / (2 * ProbabilityTheory.invGoldenRatio) ≠ 0 :=
    div_ne_zero (by linarith) (mul_ne_zero two_ne_zero (by linarith))
  exact map_affine_mutuallySingular
    ProbabilityTheory.mutuallySingular_bernoulliConvolution_invGoldenRatio ha (1 / 2)

end RemarkBernoulliConvolutions

end Papers.arxiv_2306_16553
