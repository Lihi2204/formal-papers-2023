module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, "Integral means of
   solutions of the one-dimensional Poisson equation with Robin boundary conditions",
   arXiv:2312.12535v1, https://arxiv.org/abs/2312.12535, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128706. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.PolarizationConvergence
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2312_12535.IntegralInequalities
public import Papers.arxiv_2312_12535.PolarizationComparison
public import Papers.arxiv_2312_12535.PolarizationSolution
public import Papers.arxiv_2312_12535.Rearrangement
public import Papers.arxiv_2312_12535.RearrangementGreen
public import Papers.arxiv_2312_12535.RobinProblem
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Symmetric Decreasing Rearrangement Integral Means, $L^p$ Inequalities, and Interpolation

This module formalizes iterated polarization convergence (`f_n → f#` in `L¹` and `u_{f_n} → u_{f#}`
uniformly on `[-π, π]`), the symmetric decreasing rearrangement convex integral mean comparison
theorem with its strict-monotonicity equality characterization (`f = f#` a.e.), $L^p$ norm
inequalities (`1 ≤ p ≤ ∞`), polarization interpolation, and a concrete strict intended-domain
witness, proved from `arXiv:2312.12535v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.12535».iteratedRobinPolarize` and
  `Papers.«arxiv-2312.12535».exists_seq_polarize_tendsto_robinSDR`: `L¹` convergence of iterated
  polarizations to `f#` and uniform convergence of the corresponding Robin solutions.
* `Papers.«arxiv-2312.12535».integral_comp_robinSolution_le_robinSDR`,
  `Papers.«arxiv-2312.12535».integral_comp_robinSolution_eq_robinSDR_iff`,
  `Papers.«arxiv-2312.12535».isRobinSolution_integral_comp_le_robinSDR`, and
  `Papers.«arxiv-2312.12535».isRobinSolution_integral_comp_eq_robinSDR_iff`: symmetric decreasing
  rearrangement convex integral mean comparison and equality iff `f = f#` a.e.
* `Papers.«arxiv-2312.12535».eLpNorm_robinSolution_le_robinSDR`,
  `Papers.«arxiv-2312.12535».isRobinSolution_eLpNorm_le_robinSDR`,
  `Papers.«arxiv-2312.12535».isRobinSolution_eLpNorm_top_le_robinSDR`, and
  `Papers.«arxiv-2312.12535».integral_comp_robinSolution_interpolation`: $L^p$ norm
  inequalities (`1 ≤ p ≤ ∞`) and polarization interpolation.
* `Papers.«arxiv-2312.12535».exists_robin_polarize_sdr_strict_witness`: concrete non-degenerate
  intended-domain witness of strict inequality at both steps of the interpolation chain.

## Source correspondence

* `arXiv:2312.12535v1`, Section 1 (Theorem `\label{sdrconvex}`, `\label{ineq sdr}`,
  `\label{Lp sdr}`, and interpolation inequality), Section 4 (Theorem `\label{max of uf}`
  solution-predicate form), and Section 5 (Lemma `\label{seq of polar to sdr}` and proof of
  Theorem `\label{sdrconvex}`).
-/

public noncomputable section

namespace Papers.arxiv_2312_12535

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

/-! ### Iterated polarization convergence on `[-π, π]` -/

/-- Iterated origin-directed polarization on `[-π, π]` along an axis sequence `b : ℕ → ℝ`. -/
@[expose]
def iteratedRobinPolarize (b : ℕ → ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => robinPolarize (b n) (iteratedRobinPolarize b f n)

@[simp]
theorem iteratedRobinPolarize_zero (b : ℕ → ℝ) (f : ℝ → ℝ) :
    iteratedRobinPolarize b f 0 = f := rfl

@[simp]
theorem iteratedRobinPolarize_succ (b : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    iteratedRobinPolarize b f (n + 1) =
      robinPolarize (b n) (iteratedRobinPolarize b f n) := rfl

theorem iteratedRobinPolarize_def (b : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    iteratedRobinPolarize b f n = Nat.rec f (fun k g ↦ robinPolarize (b k) g) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iteratedRobinPolarize_succ, ih]

theorem iteratedRobinPolarize_nonneg_ae (b : ℕ → ℝ) {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (n : ℕ) :
    0 ≤ᵐ[volume.restrict (Icc (-π) π)] iteratedRobinPolarize b f n := by
  induction n with
  | zero => exact hf_nn
  | succ k ih => exact ae_restrict_of_ae (robinPolarize_nonneg_ae (b k) ih)

theorem IntegrableOn.iteratedRobinPolarize (b : ℕ → ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume) (n : ℕ) :
    IntegrableOn (Papers.arxiv_2312_12535.iteratedRobinPolarize b f n) (Icc (-π) π) volume := by
  induction n with
  | zero => exact hf
  | succ k ih => exact Papers.arxiv_2312_12535.IntegrableOn.robinPolarize ih (b k)

theorem robinSDR_iteratedRobinPolarize {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Icc (-π) π) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume) (n : ℕ) :
    robinSDR (iteratedRobinPolarize b f n) = robinSDR f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iteratedRobinPolarize_succ, robinSDR_robinPolarize (hb k)
      ((IntegrableOn.iteratedRobinPolarize b hf k).aemeasurable), ih]

/-- **Iterated polarization convergence:** for `α > 0` and `0 ≤ f ∈ L¹[-π, π]`, there exists a
sequence `b : ℕ → ℝ` in `(-π, 0) ∪ (0, π)` such that `iteratedRobinPolarize b f n → f#` in
`L¹[-π, π]` and `u_{f_n} → u_{f#}` uniformly on `[-π, π]`. -/
theorem exists_seq_polarize_tendsto_robinSDR {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    ∃ b : ℕ → ℝ, (∀ n, b n ∈ Ioo (-π) 0 ∪ Ioo 0 π) ∧
      Tendsto (fun n ↦ ∫ y in Icc (-π) π,
        |iteratedRobinPolarize b f n y - robinSDR f y|) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun n x ↦ robinSolution α (iteratedRobinPolarize b f n) x)
        (robinSolution α (robinSDR f)) atTop (Icc (-π) π) := by
  let S := Icc (-π) π
  let f₀ : ℝ → ℝ := S.indicator (fun y ↦ max 0 (f y))
  have hf₀_nn : ∀ y, 0 ≤ f₀ y := indicator_nonneg fun y _ ↦ le_max_left 0 (f y)
  have hf₀_ae_S : f₀ =ᵐ[volume.restrict S] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_nn] with y hy hyS
    dsimp only [f₀]
    rw [indicator_of_mem hyS]
    exact max_eq_right (hy hyS)
  have hf₀_int : Integrable f₀ volume := by
    have hind : S.indicator f₀ = f₀ := by
      ext y; by_cases hy : y ∈ S <;> simp [f₀, hy]
    rw [← hind, integrable_indicator_iff measurableSet_Icc]
    exact hf.congr_fun_ae hf₀_ae_S.symm
  have hf₀_supp : ∀ y, y ∉ S → f₀ y = 0 := fun y hy ↦ indicator_of_notMem hy _
  have hsdr_eq : robinSDR f = realSchwarzRearr f₀ := by
    rw [robinSDR_def]
    refine realSchwarzRearr_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_nn] with y hy
    by_cases hyS : y ∈ S
    · dsimp only [f₀]
      rw [indicator_of_mem hyS, indicator_of_mem hyS]
      exact (max_eq_right (hy hyS)).symm
    · dsimp only [f₀]
      rw [indicator_of_notMem hyS, indicator_of_notMem hyS]
  obtain ⟨b, hb_mem, hb_l1⟩ := exists_tendsto_l1_iteratedPolarizeZero_of_support_Icc Real.pi_pos
    (Eventually.of_forall hf₀_nn) hf₀_int (Eventually.of_forall hf₀_supp)
  have hb_Icc : ∀ n, b n ∈ S := fun n ↦ (hb_mem n).elim
    (fun h ↦ ⟨h.1.le, h.2.le.trans Real.pi_pos.le⟩)
    (fun h ↦ ⟨(by linarith [Real.pi_pos, h.1] : -π ≤ b n), h.2.le⟩)
  have hiter_ae : ∀ n, iteratedRobinPolarize b f n =ᵐ[volume.restrict S]
      iteratedPolarizeZero b f₀ n := by
    intro n
    induction n with
    | zero =>
      rw [iteratedRobinPolarize_zero, iteratedPolarizeZero_zero]
      exact hf₀_ae_S.symm
    | succ k ih =>
      have hind_k : S.indicator (iteratedPolarizeZero b f₀ k) = iteratedPolarizeZero b f₀ k := by
        ext y
        by_cases hy : y ∈ S
        · exact indicator_of_mem hy _
        · rw [indicator_of_notMem hy,
            iteratedPolarizeZero_eq_zero_of_notMem_Icc hb_Icc hf₀_nn hf₀_supp k hy]
      have hpol_k : robinPolarize (b k) (iteratedPolarizeZero b f₀ k) =
          iteratedPolarizeZero b f₀ (k + 1) := by
        ext y
        rw [robinPolarize_apply, hind_k, iteratedPolarizeZero_succ]
      rw [iteratedRobinPolarize_succ, ← hpol_k]
      exact ae_restrict_of_ae (robinPolarize_congr_ae (b k) ih)
  have hl1_S : Tendsto (fun n ↦ ∫ y in S, |iteratedRobinPolarize b f n y - robinSDR f y|)
      atTop (𝓝 0) := by
    have hle : ∀ n, (∫ y in S, |iteratedRobinPolarize b f n y - robinSDR f y|) ≤
        ∫ y, |iteratedPolarizeZero b f₀ n y - realSchwarzRearr f₀ y| := fun n ↦ by
      have hae : (fun y ↦ |iteratedRobinPolarize b f n y - robinSDR f y|) =ᵐ[volume.restrict S]
          fun y ↦ |iteratedPolarizeZero b f₀ n y - realSchwarzRearr f₀ y| :=
        (hiter_ae n).mono fun y hy ↦ by dsimp only; rw [hy, hsdr_eq]
      rw [integral_congr_ae hae]
      exact setIntegral_le_integral
        ((Integrable.iteratedPolarizeZero hf₀_int b n).sub hf₀_int.realSchwarzRearr).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb_l1
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hle
  refine ⟨b, hb_mem, hl1_S, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  have hG0 : 0 < greenRobin α 0 0 :=
    greenRobin_pos hα ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hlim_G : Tendsto (fun n ↦ greenRobin α 0 0 *
      ∫ y in S, |iteratedRobinPolarize b f n y - robinSDR f y|) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hl1_S
  filter_upwards [(tendsto_order.mp hlim_G).2 ε hε] with n hn x hx
  have hlin : robinSolution α (robinSDR f) x -
      robinSolution α (iteratedRobinPolarize b f n) x =
      robinSolution α (fun y ↦ robinSDR f y - iteratedRobinPolarize b f n y) x := by
    have h := robinSolution_linear α 1 (-1) (IntegrableOn.robinSDR hf)
      (IntegrableOn.iteratedRobinPolarize b hf n) x
    simpa [sub_eq_add_neg] using h.symm
  have hbound := robinSolution_bound hα
    ((IntegrableOn.robinSDR hf).sub (IntegrableOn.iteratedRobinPolarize b hf n)) hx
  rw [Real.dist_eq, hlin]
  refine lt_of_le_of_lt hbound ?_
  have habs_eq : (∫ y in S, |(robinSDR f - iteratedRobinPolarize b f n) y|) =
      ∫ y in S, |iteratedRobinPolarize b f n y - robinSDR f y| :=
    setIntegral_congr_fun measurableSet_Icc fun y _ ↦ abs_sub_comm _ _
  rwa [habs_eq]

/-! ### Symmetric decreasing rearrangement comparison, $L^p$ inequalities, and interpolation -/

/-- **Symmetric decreasing rearrangement and convex integral means (inequality):**
for `α > 0`, a.e.-nonnegative `f ∈ L¹[-π, π]`, and convex increasing `φ : ℝ → ℝ`,
`∫_{[-π, π]} φ(u_f) ≤ ∫_{[-π, π]} φ(u_{f#})`. -/
theorem integral_comp_robinSolution_le_robinSDR {α : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) :
    ∫ x in Icc (-π) π, φ (robinSolution α f x) ≤
      ∫ x in Icc (-π) π, φ (robinSolution α (robinSDR f) x) := by
  let S := Icc (-π) π
  let μ := volume.restrict S
  obtain ⟨b, hb_mem, _, hu_unif⟩ := exists_seq_polarize_tendsto_robinSDR hα hf hf_nn
  let F : ℕ → ℝ → ℝ := fun n x ↦ φ (robinSolution α (iteratedRobinPolarize b f n) x)
  let G : ℝ → ℝ := fun x ↦ φ (robinSolution α (robinSDR f) x)
  have hmono : Monotone fun n ↦ ∫ x in S, F n x := monotone_nat_of_le_succ fun n ↦
    integral_comp_robinSolution_le_polarize hα (hb_mem n)
      (IntegrableOn.iteratedRobinPolarize b hf n) (iteratedRobinPolarize_nonneg_ae b hf_nn n)
      hφ_conv hφ_mono
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ_conv.continuousOn isOpen_univ)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_robinSolution (IntegrableOn.robinSDR hf))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hu_unif) 1 one_pos)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_cont.continuousOn (s := Icc (-(M₀ + 1)) (M₀ + 1)))
  have hmeas_shift : ∀ n, AEStronglyMeasurable (F (n + N₀)) μ := fun n ↦
    (hφ_cont.comp_continuousOn
      (continuousOn_robinSolution (IntegrableOn.iteratedRobinPolarize b hf (n + N₀)))
      ).aestronglyMeasurable measurableSet_Icc
  have hbound_shift : ∀ n, ∀ᵐ x ∂μ, ‖F (n + N₀) x‖ ≤ C := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h1 : |robinSolution α (iteratedRobinPolarize b f (n + N₀)) x -
        robinSolution α (robinSDR f) x| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hN₀ (n + N₀) (Nat.le_add_left N₀ n) x hx
    have h2 : |robinSolution α (robinSDR f) x| ≤ M₀ := hM₀ x hx
    have h3 : robinSolution α (iteratedRobinPolarize b f (n + N₀)) x ∈
        Icc (-(M₀ + 1)) (M₀ + 1) := abs_le.mp <| by
      calc |robinSolution α (iteratedRobinPolarize b f (n + N₀)) x|
        _ = |(robinSolution α (iteratedRobinPolarize b f (n + N₀)) x -
              robinSolution α (robinSDR f) x) + robinSolution α (robinSDR f) x| := by ring_nf
        _ ≤ |robinSolution α (iteratedRobinPolarize b f (n + N₀)) x -
              robinSolution α (robinSDR f) x| + |robinSolution α (robinSDR f) x| := abs_add_le _ _
        _ ≤ 1 + M₀ := add_le_add h1.le h2
        _ = M₀ + 1 := add_comm _ _
    exact hC _ h3
  have hlim_shift : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F (n + N₀) x) atTop (𝓝 (G x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have ht := hu_unif.tendsto_at hx
    exact ((hφ_cont.tendsto _).comp ht).comp (tendsto_add_atTop_nat N₀)
  have hconv_shift : Tendsto (fun n ↦ ∫ x in S, F (n + N₀) x) atTop (𝓝 (∫ x in S, G x)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C) hmeas_shift
      (integrable_const C) hbound_shift hlim_shift
  have hconv : Tendsto (fun n ↦ ∫ x in S, F n x) atTop (𝓝 (∫ x in S, G x)) :=
    (tendsto_add_atTop_iff_nat N₀).mp hconv_shift
  exact ge_of_tendsto hconv (eventually_atTop.mpr ⟨0, fun n _ ↦ hmono (Nat.zero_le n)⟩)

/-- **Equality characterization for symmetric decreasing rearrangement convex integral means:**
when `φ` is convex and strictly increasing on `ℝ`, `∫_{[-π, π]} φ(u_f) = ∫_{[-π, π]} φ(u_{f#})`
iff `f = f#` a.e. on `[-π, π]`. -/
theorem integral_comp_robinSolution_eq_robinSDR_iff {α : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_smono : StrictMono φ) :
    (∫ x in Icc (-π) π, φ (robinSolution α f x) =
      ∫ x in Icc (-π) π, φ (robinSolution α (robinSDR f) x)) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinSDR f := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun hae ↦ ?_⟩
  · obtain ⟨b, hb, hb_ne⟩ := exists_polarize_ne_ae_of_ne_robinSDR hf hf_nn hne
    have hlt : ∫ x in Icc (-π) π, φ (robinSolution α f x) <
        ∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize b f) x) := by
      refine lt_of_le_of_ne
        (integral_comp_robinSolution_le_polarize hα hb hf hf_nn hφ_conv hφ_smono.monotone) ?_
      intro heq_b
      exact hb_ne (((integral_comp_robinSolution_eq_polarize_iff hα hb hf hf_nn hφ_conv
        hφ_smono).mp heq_b).symm)
    have hb_Icc : b ∈ Icc (-π) π := hb.elim
      (fun h ↦ ⟨h.1.le, h.2.le.trans Real.pi_pos.le⟩)
      (fun h ↦ ⟨(by linarith [Real.pi_pos, h.1] : -π ≤ b), h.2.le⟩)
    have hle := integral_comp_robinSolution_le_robinSDR hα (IntegrableOn.robinPolarize hf b)
      (ae_restrict_of_ae (robinPolarize_nonneg_ae b hf_nn)) hφ_conv hφ_smono.monotone
    rw [robinSDR_robinPolarize hb_Icc hf.aemeasurable] at hle
    exact (hlt.trans_le hle).ne heq
  · refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [robinSolution_congr_ae hae]

/-- Strong-solution predicate formulation of the convex integral-mean inequality under symmetric
decreasing rearrangement for arbitrary `u, u_sdr` solving the Robin problem for `f` and `f#`. -/
theorem isRobinSolution_integral_comp_le_robinSDR {α : ℝ} {f u usdr φ : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hu : IsRobinSolution α f u)
    (husdr : IsRobinSolution α (robinSDR f) usdr) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) :
    ∫ x in Icc (-π) π, φ (u x) ≤ ∫ x in Icc (-π) π, φ (usdr x) := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦
      congrArg φ (hu.eqOn_robinSolution hα hf hx)),
    setIntegral_congr_fun measurableSet_Icc (fun x hx ↦
      congrArg φ (husdr.eqOn_robinSolution hα (IntegrableOn.robinSDR hf) hx))]
  exact integral_comp_robinSolution_le_robinSDR hα hf hf_nn hφ_conv hφ_mono

/-- Strong-solution predicate formulation of the strict-monotonicity equality characterization
under symmetric decreasing rearrangement for arbitrary `u, u_sdr` solving the Robin problem for `f`
and `f#`. -/
theorem isRobinSolution_integral_comp_eq_robinSDR_iff {α : ℝ} {f u usdr φ : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hu : IsRobinSolution α f u)
    (husdr : IsRobinSolution α (robinSDR f) usdr) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_smono : StrictMono φ) :
    (∫ x in Icc (-π) π, φ (u x) = ∫ x in Icc (-π) π, φ (usdr x)) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinSDR f := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦
      congrArg φ (hu.eqOn_robinSolution hα hf hx)),
    setIntegral_congr_fun measurableSet_Icc (fun x hx ↦
      congrArg φ (husdr.eqOn_robinSolution hα (IntegrableOn.robinSDR hf) hx))]
  exact integral_comp_robinSolution_eq_robinSDR_iff hα hf hf_nn hφ_conv hφ_smono

private lemma convexOn_max_zero_rpow_sdr {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max t 0) ^ p) := by
  have hcr := convexOn_rpow hp
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
    (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
  have h1 : (max (a * x + b * y) 0) ^ p ≤ (a * max x 0 + b * max y 0) ^ p :=
    Real.rpow_le_rpow (le_max_right _ _) hmax hp0
  have h2 := hcr.2 (le_max_right x 0) (le_max_right y 0) ha hb hab
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

/-- **$L^p$ norm inequality under symmetric decreasing rearrangement (`1 ≤ p ≤ ∞`):**
`‖u_f‖_{L^p[-π, π]} ≤ ‖u_{f#}‖_{L^p[-π, π]}`. -/
theorem eLpNorm_robinSolution_le_robinSDR {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (robinSolution α f) p (volume.restrict (Icc (-π) π)) ≤
      eLpNorm (robinSolution α (robinSDR f)) p (volume.restrict (Icc (-π) π)) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact (eLpNorm_top_robinSolution_le_robinSDR hα hf hf_nn).1
  · have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hmono : Monotone (fun t : ℝ ↦ (max t 0) ^ p.toReal) := fun _ _ hxy ↦
      Real.rpow_le_rpow (le_max_right _ _) (max_le_max hxy le_rfl) (zero_le_one.trans hp_real)
    have hsdr_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] robinSDR f :=
      ae_restrict_of_ae (Eventually.of_forall (robinSDR_nonneg f))
    rw [eLpNorm_robinSolution_eq_ofReal_integral_max_rpow hα hf hf_nn hp hp_top,
      eLpNorm_robinSolution_eq_ofReal_integral_max_rpow hα (IntegrableOn.robinSDR hf)
        hsdr_nn hp hp_top]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    exact integral_comp_robinSolution_le_robinSDR hα hf hf_nn
      (convexOn_max_zero_rpow_sdr hp_real) hmono

/-- Strong-solution predicate formulation of the $L^p$ inequality under symmetric decreasing
rearrangement (`‖u‖_{L^p[-π, π]} ≤ ‖u_{f#}‖_{L^p[-π, π]}`) for arbitrary `u, u_sdr` solving the
Robin problem for `f` and `f#`. -/
theorem isRobinSolution_eLpNorm_le_robinSDR {α : ℝ} {f u usdr : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hu : IsRobinSolution α f u)
    (husdr : IsRobinSolution α (robinSDR f) usdr) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm u p (volume.restrict (Icc (-π) π)) ≤
      eLpNorm usdr p (volume.restrict (Icc (-π) π)) := by
  have heq1 : eLpNorm u p (volume.restrict (Icc (-π) π)) =
      eLpNorm (robinSolution α f) p (volume.restrict (Icc (-π) π)) :=
    eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      hu.eqOn_robinSolution hα hf hx)
  have heq2 : eLpNorm usdr p (volume.restrict (Icc (-π) π)) =
      eLpNorm (robinSolution α (robinSDR f)) p (volume.restrict (Icc (-π) π)) :=
    eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      husdr.eqOn_robinSolution hα (IntegrableOn.robinSDR hf) hx)
  rw [heq1, heq2]
  exact eLpNorm_robinSolution_le_robinSDR hα hf hf_nn hp

/-- Solution-predicate version of the sharp `L^∞` maximum principle
`‖u‖_{L^∞} ≤ ‖u_{f#}‖_{L^∞} = u_{f#}(0)` with equality iff `f = f#` a.e. -/
theorem isRobinSolution_eLpNorm_top_le_robinSDR {α : ℝ} {f u usdr : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hu : IsRobinSolution α f u)
    (husdr : IsRobinSolution α (robinSDR f) usdr) :
    eLpNorm u ⊤ (volume.restrict (Icc (-π) π)) ≤
      eLpNorm usdr ⊤ (volume.restrict (Icc (-π) π)) ∧
    eLpNorm usdr ⊤ (volume.restrict (Icc (-π) π)) = ENNReal.ofReal (usdr 0) ∧
    (eLpNorm u ⊤ (volume.restrict (Icc (-π) π)) =
      eLpNorm usdr ⊤ (volume.restrict (Icc (-π) π)) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinSDR f) := by
  have h0 : (0 : ℝ) ∈ Icc (-π) π := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have heq1 : eLpNorm u ⊤ (volume.restrict (Icc (-π) π)) =
      eLpNorm (robinSolution α f) ⊤ (volume.restrict (Icc (-π) π)) :=
    eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      hu.eqOn_robinSolution hα hf hx)
  have heq2 : eLpNorm usdr ⊤ (volume.restrict (Icc (-π) π)) =
      eLpNorm (robinSolution α (robinSDR f)) ⊤ (volume.restrict (Icc (-π) π)) :=
    eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      husdr.eqOn_robinSolution hα (IntegrableOn.robinSDR hf) hx)
  have husdr0 : usdr 0 = robinSolution α (robinSDR f) 0 :=
    husdr.eqOn_robinSolution hα (IntegrableOn.robinSDR hf) h0
  rw [heq1, heq2, husdr0]
  exact eLpNorm_top_robinSolution_le_robinSDR hα hf hf_nn

/-- **Polarization interpolation of convex integral means:**
`∫_{[-π, π]} φ(u_f) ≤ ∫_{[-π, π]} φ(u_{f_H}) ≤ ∫_{[-π, π]} φ(u_{f#})`. -/
theorem integral_comp_robinSolution_interpolation {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) :
    ∫ x in Icc (-π) π, φ (robinSolution α f x) ≤
        ∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize b f) x) ∧
      ∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize b f) x) ≤
        ∫ x in Icc (-π) π, φ (robinSolution α (robinSDR f) x) := by
  have hb_Icc : b ∈ Icc (-π) π := hb.elim
    (fun h ↦ ⟨h.1.le, h.2.le.trans Real.pi_pos.le⟩)
    (fun h ↦ ⟨(by linarith [Real.pi_pos, h.1] : -π ≤ b), h.2.le⟩)
  have h1 := integral_comp_robinSolution_le_polarize hα hb hf hf_nn hφ_conv hφ_mono
  have h2 := integral_comp_robinSolution_le_robinSDR hα (IntegrableOn.robinPolarize hf b)
    (ae_restrict_of_ae (robinPolarize_nonneg_ae b hf_nn)) hφ_conv hφ_mono
  rw [robinSDR_robinPolarize hb_Icc hf.aemeasurable] at h2
  exact ⟨h1, h2⟩

/-! ### Joint intended-domain non-vacuity and strict-interpolation witness -/

/-- Concrete non-degenerate intended-domain witness with `α = 1`, `f = 1_{[π/2, π]}`, `b = π/2`,
and `φ = Real.exp`, exhibiting strong Robin solutions `u_f`, `u_{f_H}`, `u_{f#}` and strict
inequality at both steps of the interpolation chain. -/
theorem exists_robin_polarize_sdr_strict_witness :
    ∃ (α b : ℝ) (f φ u uH usdr : ℝ → ℝ),
      0 < α ∧ b ∈ Ioo (-π) 0 ∪ Ioo 0 π ∧ IntegrableOn f (Icc (-π) π) volume ∧
      0 ≤ᵐ[volume.restrict (Icc (-π) π)] f ∧
      ConvexOn ℝ Set.univ φ ∧ Monotone φ ∧ StrictMono φ ∧
      IsRobinSolution α f u ∧ IsRobinSolution α (robinPolarize b f) uH ∧
      IsRobinSolution α (robinSDR f) usdr ∧
      ∫ x in Icc (-π) π, φ (u x) < ∫ x in Icc (-π) π, φ (uH x) ∧
      ∫ x in Icc (-π) π, φ (uH x) < ∫ x in Icc (-π) π, φ (usdr x) := by
  let S := Icc (-π) π
  let f : ℝ → ℝ := (Icc (π / 2) π).indicator fun _ ↦ (1 : ℝ)
  have hpi := Real.pi_pos
  have hf_int : IntegrableOn f S volume :=
    ((integrableOn_const (hs := by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc).integrableOn
  have hf_nn : 0 ≤ᵐ[volume.restrict S] f :=
    Eventually.of_forall (indicator_nonneg fun _ _ ↦ zero_le_one)
  have hb_mem : π / 2 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  have hne1 : ¬ f =ᵐ[volume.restrict S] robinPolarize (π / 2) f := by
    intro hae
    have hsub : Ioo (0 : ℝ) (π / 2) ⊆ {y | f y ≠ robinPolarize (π / 2) f y} ∩ S := fun y hy ↦ by
      have hyS : y ∈ S := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hyI : y ∈ Icc (2 * (π / 2) - π) (π / 2) := ⟨by linarith [hy.1], hy.2.le⟩
      have href : 2 * (π / 2) - y ∈ Icc (π / 2) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hfy : f y = 0 := indicator_of_notMem (fun hm ↦ by linarith [hy.2, hm.1]) _
      have hfref : f (2 * (π / 2) - y) = 1 := indicator_of_mem href _
      have hpol : robinPolarize (π / 2) f y = 1 := by
        rw [robinPolarize_of_pos_mem_Icc_left hb_mem hyI, hfy, hfref]
        norm_num
      exact ⟨by rw [mem_ofPred_eq, hfy, hpol]; norm_num, hyS⟩
    have hnull : volume (Ioo (0 : ℝ) (π / 2)) = 0 := measure_mono_null hsub <| by
      rwa [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc] at hae
    exact (by simp [Real.volume_Ioo, hpi] : 0 < volume (Ioo (0 : ℝ) (π / 2))).ne' hnull
  have hfH_eq : robinPolarize (π / 2) f =ᵐ[volume.restrict S]
      (Icc (0 : ℝ) (π / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun y hyS ↦ ?_
    by_cases hy0 : y < 0
    · rw [robinPolarize_of_pos_mem_Ico hb_mem (indicator_nonneg fun _ _ ↦ zero_le_one)
        ⟨hyS.1, by linarith⟩,
        indicator_of_notMem (fun hm ↦ by linarith [hm.1, hy0]),
        indicator_of_notMem (fun hm ↦ by linarith [hm.1, hy0])]
    · push Not at hy0
      rcases le_or_gt y (π / 2) with hyp | hpy
      · have hyI : y ∈ Icc (2 * (π / 2) - π) (π / 2) := ⟨by linarith, hyp⟩
        have href : 2 * (π / 2) - y ∈ Icc (π / 2) π := ⟨by linarith, by linarith⟩
        rw [robinPolarize_of_pos_mem_Icc_left hb_mem hyI]
        dsimp only [f]
        rw [indicator_of_mem href, indicator_of_mem (s := Icc (0 : ℝ) (π / 2)) ⟨hy0, hyp⟩,
          max_eq_right]
        exact indicator_le_self' (fun _ _ ↦ zero_le_one) y
      · have hyI : y ∈ Icc (π / 2) π := ⟨hpy.le, hyS.2⟩
        have href_not : 2 * (π / 2) - y ∉ Icc (π / 2) π := fun hm ↦ by linarith [hm.1]
        rw [robinPolarize_of_pos_mem_Icc_right hb_mem hyI]
        dsimp only [f]
        rw [indicator_of_notMem href_not, indicator_of_mem hyI,
          indicator_of_notMem (fun hm ↦ by linarith [hm.2]), min_eq_right zero_le_one]
  have hne2 : ¬ robinPolarize (π / 2) f =ᵐ[volume.restrict S]
      robinSDR (robinPolarize (π / 2) f) := by
    intro hae
    let g := robinPolarize (π / 2) f
    have hrefl_eq : reflectAt (0 : ℝ) = fun y : ℝ ↦ -y := by
      ext y; simp [reflectAt_apply]
    have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
      hrefl_eq ▸ measurePreserving_reflectAt (0 : ℝ)
    have h0 : ∀ᵐ y ∂volume, y ∈ S → g y = robinSDR g y :=
      (ae_restrict_iff' measurableSet_Icc).mp hae
    have h1 : ∀ᵐ y ∂volume, y ∈ S →
        g y = (Icc (0 : ℝ) (π / 2)).indicator (fun _ ↦ (1 : ℝ)) y :=
      (ae_restrict_iff' measurableSet_Icc).mp hfH_eq
    have h0_neg : ∀ᵐ y ∂volume, -y ∈ S → g (-y) = robinSDR g (-y) :=
      hmp.quasiMeasurePreserving.ae h0
    have h1_neg : ∀ᵐ y ∂volume, -y ∈ S →
        g (-y) = (Icc (0 : ℝ) (π / 2)).indicator (fun _ ↦ (1 : ℝ)) (-y) :=
      hmp.quasiMeasurePreserving.ae h1
    have hIoo_null : ∀ᵐ y ∂volume, y ∉ Ioo (0 : ℝ) (π / 2) := by
      filter_upwards [h0, h0_neg, h1, h1_neg] with y hy0 hy0n hy1 hy1n hyIoo
      have hyS : y ∈ S := ⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩
      have hnyS : -y ∈ S := ⟨by linarith [hyIoo.2], by linarith [hyIoo.1]⟩
      have hgy : g y = 1 := by
        rw [hy1 hyS, indicator_of_mem (⟨hyIoo.1.le, hyIoo.2.le⟩ : y ∈ Icc (0 : ℝ) (π / 2))]
      have hgny : g (-y) = 0 := by
        rw [hy1n hnyS, indicator_of_notMem (fun hm ↦ by linarith [hyIoo.1, hm.1])]
      have heq : g y = g (-y) := by
        rw [hy0 hyS, hy0n hnyS, robinSDR_even]
      linarith
    have hnull : volume (Ioo (0 : ℝ) (π / 2)) = 0 :=
      measure_mono_null (fun y hy ↦ by simpa [mem_ofPred_eq] using hy) (ae_iff.1 hIoo_null)
    have hpos : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) (π / 2)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos.ne' hnull
  let g := robinPolarize (π / 2) f
  have hb_Icc : π / 2 ∈ S := ⟨by linarith, by linarith⟩
  have hg_int : IntegrableOn g S volume := IntegrableOn.robinPolarize hf_int (π / 2)
  have hg_nn : 0 ≤ᵐ[volume.restrict S] g :=
    ae_restrict_of_ae (robinPolarize_nonneg_ae (π / 2) hf_nn)
  have hsdr_int : IntegrableOn (robinSDR f) S volume := IntegrableOn.robinSDR hf_int
  have hlt1 : ∫ x in S, Real.exp (robinSolution 1 f x) <
      ∫ x in S, Real.exp (robinSolution 1 g x) := by
    refine lt_of_le_of_ne
      (integral_comp_robinSolution_le_polarize one_pos (Or.inr hb_mem) hf_int hf_nn
        convexOn_exp Real.exp_strictMono.monotone) ?_
    intro heq
    exact hne1 ((integral_comp_robinSolution_eq_polarize_iff one_pos (Or.inr hb_mem) hf_int hf_nn
      convexOn_exp Real.exp_strictMono).mp heq)
  have hlt2 : ∫ x in S, Real.exp (robinSolution 1 g x) <
      ∫ x in S, Real.exp (robinSolution 1 (robinSDR f) x) := by
    rw [← robinSDR_robinPolarize hb_Icc hf_int.aemeasurable]
    refine lt_of_le_of_ne
      (integral_comp_robinSolution_le_robinSDR one_pos hg_int hg_nn convexOn_exp
        Real.exp_strictMono.monotone) ?_
    intro heq
    exact hne2 ((integral_comp_robinSolution_eq_robinSDR_iff one_pos hg_int hg_nn
      convexOn_exp Real.exp_strictMono).mp heq)
  exact ⟨1, π / 2, f, Real.exp, robinSolution 1 f, robinSolution 1 g, robinSolution 1 (robinSDR f),
    one_pos, Or.inr hb_mem, hf_int, hf_nn, convexOn_exp, Real.exp_strictMono.monotone,
    Real.exp_strictMono, isRobinSolution_robinSolution one_pos hf_int,
    isRobinSolution_robinSolution one_pos hg_int,
    isRobinSolution_robinSolution one_pos hsdr_int, hlt1, hlt2⟩

end Papers.arxiv_2312_12535

end
