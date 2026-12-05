module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Zhihui Yu, Peter W. Glynn, "On the
   Maximization of Long-Run Reward CVaR for Markov Decision Processes", arXiv:2312.01586,
   https://arxiv.org/abs/2312.01586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01586.Defs
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Saddle-Point Minimax Reduction, Breakpoints, and Polyhedral Support Bounds

Saddle-point reformulation, piecewise-linear breakpoint analysis, and polyhedral extreme-point
support bounds for Xia–Yu–Glynn (*On the Maximization of Long-Run Reward CVaR for Markov Decision
Processes*, `arXiv:2312.01586v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.01586».occupancyPolytope_nonempty`, `Papers.«arxiv-2312.01586».saddleObj`,
  `Papers.«arxiv-2312.01586».saddleObj_eq_rockafellarUryasev`,
  `Papers.«arxiv-2312.01586».isLeast_saddleObj_rewardInterval`,
  `Papers.«arxiv-2312.01586».sInf_saddleObj_eq_finCVaR`.
* `Papers.«arxiv-2312.01586».IsCVaRSaddlePoint`, `Papers.«arxiv-2312.01586».saddleValue`,
  `Papers.«arxiv-2312.01586».exists_isCVaRSaddlePoint`,
  `Papers.«arxiv-2312.01586».maximin_saddleObj_eq_minimax_saddleObj`,
  `Papers.«arxiv-2312.01586».isCVaRSaddlePoint_iff_eq_saddleValue`,
  `Papers.«arxiv-2312.01586».rewardBreakpoints`,
  `Papers.«arxiv-2312.01586».affine_saddleObj_on_interval_of_no_breakpoint`,
  `Papers.«arxiv-2312.01586».exists_mem_admPairs_isMinOn_saddleObj`.
* `Papers.«arxiv-2312.01586».thresholdOccupancyPolytope`,
  `Papers.«arxiv-2312.01586».saddleObj_le_of_mem_thresholdOccupancyPolytope`,
  `Papers.«arxiv-2312.01586».mem_thresholdOccupancyPolytope_finVaR`,
  `Papers.«arxiv-2312.01586».card_posSupport_le_of_mem_extremePoints_occupancyPolytope`,
  `Papers.«arxiv-2312.01586».card_posSupport_le_of_mem_extremePoints_thresholdOccupancyPolytope`.

## Source correspondence

* Section 3 (`\label{sec:exi}`): `\label{equ:max_CVaR}`, `\label{equ:spe_form}`,
  `\label{equ:saddle}`, `\label{lem:exist}`, `\label{eq_minmax}`, `\label{equ:iff}`,
  `\label{thm:random}`, `\label{equ:VaR_Cd}`, `\label{equ:cons1}`, `\label{equ:cons2}`,
  `\label{equ:cop}`.
* Section 4 (`\label{sec:alg}`): `\label{lem:piecewise}` and `\label{equ:dual LP}`.

-/

public section

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2312_01586

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Nonemptiness of `occupancyPolytope M` on a nonempty state space without ergodicity. -/
theorem occupancyPolytope_nonempty [Nonempty S] (M : FiniteAdmMDP S A) :
    (occupancyPolytope M).Nonempty := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let d : DeterministicPolicy M :=
    ⟨fun s ↦ (M.adm_nonempty s).choose, fun s ↦ (M.adm_nonempty s).choose_spec⟩
  let P : Matrix S S ℝ := d.toStationary.transitionMatrix
  have hP := d.toStationary.isStochasticMatrix_transitionMatrix; rw [isStochasticMatrix_iff] at hP
  have hrow (i : S) : ∑ j : S, P i j = 1 := hP.2 i
  let Δ : Set (S → ℝ) := {μ | (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1}
  have hcl1 : IsClosed {μ : S → ℝ | ∀ s, 0 ≤ μ s} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)
  have hΔ_comp : IsCompact Δ :=
    (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ ↦ 1)).of_isClosed_subset
      (hcl1.inter (isClosed_eq (by fun_prop) continuous_const)) fun μ ⟨hnn, hs⟩ ↦
      ⟨hnn, fun s ↦ (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ s)).trans_eq hs⟩
  have hΔ_conv : Convex ℝ Δ := fun _ h₁ _ h₂ a b ha hb hab ↦
    ⟨fun s ↦ add_nonneg (mul_nonneg ha (h₁.1 s)) (mul_nonneg hb (h₂.1 s)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁.2, h₂.2, mul_one, hab]⟩
  have hΔ_ne : Δ.Nonempty :=
    ⟨Pi.single s₀ 1, fun s ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  have hf_cont : Continuous (fun μ : S → ℝ ↦ μ ᵥ* P) :=
    continuous_pi fun j ↦ by simp only [Matrix.vecMul, dotProduct]; fun_prop
  have hf_maps : MapsTo (fun μ : S → ℝ ↦ μ ᵥ* P) Δ Δ := fun μ hμ ↦
    ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ.1 i) (hP.1 i j), by
      simp_rw [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hrow, mul_one, hμ.2]⟩
  obtain ⟨μ_lim, ⟨hlim_nn, hlim_sum⟩, hstat⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn hΔ_comp hΔ_conv hΔ_ne
      hf_cont.continuousOn hf_maps
  refine ⟨fun p ↦ μ_lim p.1 * d.toStationary.act p.1 p.2, (mem_occupancyPolytope_iff M).mpr
    ⟨fun i a ha ↦ by rw [d.toStationary.zero_of_notMem i a ha, mul_zero],
     fun p ↦ mul_nonneg (hlim_nn p.1) (d.toStationary.nonneg p.1 p.2), ?_, fun j ↦ ?_⟩⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, d.toStationary.sum_univ_eq_one, mul_one, hlim_sum]
  · have hsup : ∑ p ∈ M.admPairs, M.P p.1 p.2 j * (μ_lim p.1 * d.toStationary.act p.1 p.2) =
        ∑ p : S × A, M.P p.1 p.2 j * (μ_lim p.1 * d.toStationary.act p.1 p.2) :=
      Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦ by
        rw [M.mem_admPairs] at hp
        rw [d.toStationary.zero_of_notMem p.1 p.2 hp, mul_zero, mul_zero]
    dsimp only; rw [← Finset.mul_sum, d.toStationary.sum_eq_one, mul_one, ← congr_fun hstat j,
      hsup, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [P, StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply,
      StationaryPolicy.toMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Saddle objective `v(x, y) = ∑_{(i, a) ∈ K} x(i, a) (y + (1 - α)⁻¹ max(r(i, a) - y, 0))`. -/
noncomputable def saddleObj (M : FiniteAdmMDP S A) (α : ℝ) (x : S × A → ℝ) (y : ℝ) : ℝ :=
  ∑ p ∈ M.admPairs, x p * (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0)

/-- Unapplied definitional equality for `saddleObj`. -/
lemma saddleObj_def (M : FiniteAdmMDP S A) (α : ℝ) : saddleObj M α =
    fun x y ↦ ∑ p ∈ M.admPairs, x p * (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0) := by rfl

/-- Pointwise evaluation of `saddleObj`. -/
@[simp, grind =]
lemma saddleObj_apply (M : FiniteAdmMDP S A) (α : ℝ) (x : S × A → ℝ) (y : ℝ) : saddleObj M α x y =
    ∑ p ∈ M.admPairs, x p * (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0) := by rfl

private lemma saddleObj_eq_add_sum_admPairs {M : FiniteAdmMDP S A} {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) (α y : ℝ) :
    saddleObj M α x y = y + (1 - α)⁻¹ * ∑ p ∈ M.admPairs, x p * max (M.r p.1 p.2 - y) 0 := by
  rcases (mem_occupancyPolytope_iff M).mp hx with ⟨hzero, _, hsum1, _⟩
  have hsum_adm : ∑ p ∈ M.admPairs, x p = 1 :=
    (Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦
      hzero p.1 p.2 (by rwa [M.mem_admPairs] at hp)).trans hsum1
  have hsplit : saddleObj M α x y = (∑ p ∈ M.admPairs, x p) * y +
      (1 - α)⁻¹ * ∑ p ∈ M.admPairs, x p * max (M.r p.1 p.2 - y) 0 := by
    rw [saddleObj_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hsum_adm, one_mul]

/-- Rockafellar–Uryasev representation of `saddleObj M α x y` on `occupancyPolytope M`. -/
theorem saddleObj_eq_rockafellarUryasev {M : FiniteAdmMDP S A} {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) (α y : ℝ) : saddleObj M α x y =
      y + (1 - α)⁻¹ * ∑ p : S × A, x p * max (Function.uncurry M.extReward p - y) 0 := by
  rcases (mem_occupancyPolytope_iff M).mp hx with ⟨hzero, _, _, _⟩
  rw [saddleObj_eq_add_sum_admPairs hx α y]; congr 2
  refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
    (Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦ by
      rw [M.mem_admPairs] at hp; rw [hzero p.1 p.2 hp, zero_mul])
  rw [M.mem_admPairs] at hp; rw [Function.uncurry_apply_pair, M.extReward_of_mem hp]

private lemma saddleObj_zero_minReward [Nonempty S] (M : FiniteAdmMDP S A) {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) :
    saddleObj M 0 x M.minReward = ∑ p : S × A, x p * Function.uncurry M.extReward p := by
  have hsum1 := ((mem_occupancyPolytope_iff M).mp hx).2.2.1
  rw [saddleObj_eq_rockafellarUryasev hx 0 M.minReward, sub_zero, inv_one, one_mul]
  have hmax (p : S × A) : max (Function.uncurry M.extReward p - M.minReward) 0 =
      Function.uncurry M.extReward p - M.minReward :=
    max_eq_left (sub_nonneg.mpr (M.rewardInterval_def ▸ M.extReward_mem_rewardInterval p.1 p.2).1)
  simp_rw [hmax, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]; ring

/-- Attainment of `finCVaR` as least element of `(saddleObj M α x) '' M.rewardInterval`. -/
theorem isLeast_saddleObj_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    IsLeast ((saddleObj M α x) '' M.rewardInterval)
      (finCVaR x α (Function.uncurry M.extReward)) := by
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩; dsimp only
  have hprob := isProbDist_of_mem_occupancyPolytope hx
  have hZ (p : S × A) : Function.uncurry M.extReward p ∈ Set.Icc M.minReward M.maxReward :=
    M.rewardInterval_def ▸ M.extReward_mem_rewardInterval p.1 p.2
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [finCVaR_of_nonpos x le_rfl]
    refine ⟨⟨M.minReward, M.rewardInterval_def ▸ ⟨le_rfl, M.minReward_le_maxReward⟩,
      saddleObj_zero_minReward M hx⟩, fun _ ⟨y, _, hy⟩ ↦ hy ▸ ?_⟩
    rw [saddleObj_eq_rockafellarUryasev hx 0 y, sub_zero, inv_one, one_mul]
    calc ∑ p : S × A, x p * Function.uncurry M.extReward p
        ≤ ∑ p : S × A, x p * (y + max (Function.uncurry M.extReward p - y) 0) :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [le_max_left (Function.uncurry M.extReward p - y) 0]) (hprob.nonneg p)
      _ = y + ∑ p : S × A, x p * max (Function.uncurry M.extReward p - y) 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob.sum_eq_one, one_mul]
  · have hleast := M.rewardInterval_def ▸ isLeast_rockafellarUryasev_Icc hprob ⟨hα0, hα.2⟩ hZ
    have hfun : (fun y : ℝ ↦
        y + (1 - α)⁻¹ * ∑ p : S × A, x p * max (Function.uncurry M.extReward p - y) 0) =
        saddleObj M α x := funext fun y ↦ (saddleObj_eq_rockafellarUryasev hx α y).symm
    rwa [hfun] at hleast

/-- Infimum over `M.rewardInterval` of `saddleObj M α x` equals `finCVaR` for `α ∈ [0, 1)`. -/
theorem sInf_saddleObj_eq_finCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    sInf ((saddleObj M α x) '' M.rewardInterval) = finCVaR x α (Function.uncurry M.extReward) :=
  (isLeast_saddleObj_rewardInterval M hα hx).csInf_eq

/-- Saddle-point predicate for `(xstar, ystar) ∈ occupancyPolytope M × M.rewardInterval`. -/
def IsCVaRSaddlePoint [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ)
    (xstar : S × A → ℝ) (ystar : ℝ) : Prop :=
  xstar ∈ occupancyPolytope M ∧ ystar ∈ M.rewardInterval ∧
    (∀ x ∈ occupancyPolytope M, saddleObj M α x ystar ≤ saddleObj M α xstar ystar) ∧
    (∀ y ∈ M.rewardInterval, saddleObj M α xstar ystar ≤ saddleObj M α xstar y)

/-- Unapplied definitional equality for `IsCVaRSaddlePoint`. -/
lemma isCVaRSaddlePoint_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) :
    IsCVaRSaddlePoint M α = fun xstar ystar ↦
      xstar ∈ occupancyPolytope M ∧ ystar ∈ M.rewardInterval ∧
        (∀ x ∈ occupancyPolytope M, saddleObj M α x ystar ≤ saddleObj M α xstar ystar) ∧
        (∀ y ∈ M.rewardInterval, saddleObj M α xstar ystar ≤ saddleObj M α xstar y) := by rfl

/-- Logical characterization of `IsCVaRSaddlePoint`. -/
@[simp, grind =]
lemma isCVaRSaddlePoint_iff [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ)
    (xstar : S × A → ℝ) (ystar : ℝ) :
    IsCVaRSaddlePoint M α xstar ystar ↔ xstar ∈ occupancyPolytope M ∧ ystar ∈ M.rewardInterval ∧
      (∀ x ∈ occupancyPolytope M, saddleObj M α x ystar ≤ saddleObj M α xstar ystar) ∧
      (∀ y ∈ M.rewardInterval, saddleObj M α xstar ystar ≤ saddleObj M α xstar y) := by rfl

/-- Equivalence between `IsCVaRSaddlePoint` and `IsSaddlePointOn`. -/
theorem isCVaRSaddlePoint_iff_isSaddlePointOn [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (xstar : S × A → ℝ) (ystar : ℝ) :
    IsCVaRSaddlePoint M α xstar ystar ↔ xstar ∈ occupancyPolytope M ∧ ystar ∈ M.rewardInterval ∧
      IsSaddlePointOn M.rewardInterval (occupancyPolytope M)
        (fun y x ↦ saddleObj M α x y) ystar xstar := by
  rw [isCVaRSaddlePoint_iff]
  exact and_congr_right fun hx ↦ and_congr_right fun hy ↦
    ⟨fun ⟨hmax, hmin⟩ y hy' x hx' ↦ (hmax x hx').trans (hmin y hy'),
     fun hs ↦ ⟨fun x hx' ↦ hs ystar hy x hx', fun y hy' ↦ hs y hy' xstar hx⟩⟩

/-- Common maximin saddle value `v^* = sup_{x ∈ X} inf_{y ∈ Y} v(x, y)`. -/
noncomputable def saddleValue [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) : ℝ :=
  GameTheory.maximinValue M.rewardInterval (occupancyPolytope M) (fun y x ↦ saddleObj M α x y)

/-- Definitional equality for `saddleValue`. -/
lemma saddleValue_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) :
    saddleValue M α = GameTheory.maximinValue M.rewardInterval (occupancyPolytope M)
      (fun y x ↦ saddleObj M α x y) := by rfl

private lemma continuous_uncurry_saddleObj_swap (M : FiniteAdmMDP S A) (α : ℝ) :
    Continuous (Function.uncurry fun (y : ℝ) (x : S × A → ℝ) ↦ saddleObj M α x y) := by
  have heq : (Function.uncurry fun (y : ℝ) (x : S × A → ℝ) ↦ saddleObj M α x y) =
      fun q : ℝ × (S × A → ℝ) ↦
        ∑ p ∈ M.admPairs, q.2 p * (q.1 + (1 - α)⁻¹ * max (M.r p.1 p.2 - q.1) 0) :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]; fun_prop

private lemma concaveOn_saddleObj_fst (M : FiniteAdmMDP S A) (α y : ℝ) :
    ConcaveOn ℝ (occupancyPolytope M) (fun x ↦ saddleObj M α x y) := by
  refine ⟨convex_occupancyPolytope M, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq ?_⟩
  simp only [saddleObj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma convexOn_saddleObj_snd [Nonempty S] (M : FiniteAdmMDP S A) {α : ℝ} (hα : α < 1)
    {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    ConvexOn ℝ M.rewardInterval (saddleObj M α x) := by
  have hx_nn := ((mem_occupancyPolytope_iff M).mp hx).2.1
  have hinv_nn : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hα.le)
  refine ⟨M.convex_rewardInterval, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [saddleObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hlin : M.r p.1 p.2 - (a * y₁ + b * y₂) =
      a * (M.r p.1 p.2 - y₁) + b * (M.r p.1 p.2 - y₂) := by linear_combination -hab * M.r p.1 p.2
  have hmax : max (M.r p.1 p.2 - (a * y₁ + b * y₂)) 0 ≤
      a * max (M.r p.1 p.2 - y₁) 0 + b * max (M.r p.1 p.2 - y₂) 0 :=
    max_le (hlin ▸ add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hstep : a * y₁ + b * y₂ + (1 - α)⁻¹ * max (M.r p.1 p.2 - (a * y₁ + b * y₂)) 0 ≤
      a * (y₁ + (1 - α)⁻¹ * max (M.r p.1 p.2 - y₁) 0) +
        b * (y₂ + (1 - α)⁻¹ * max (M.r p.1 p.2 - y₂) 0) := by
    linarith [mul_le_mul_of_nonneg_left hmax hinv_nn]
  exact (mul_le_mul_of_nonneg_left hstep (hx_nn p)).trans_eq (by ring)

/-- Every CVaR saddle point attains `saddleValue M α`. -/
theorem saddleObj_eq_saddleValue_of_isCVaRSaddlePoint [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} {xstar : S × A → ℝ} {ystar : ℝ} (hs : IsCVaRSaddlePoint M α xstar ystar) :
    saddleObj M α xstar ystar = saddleValue M α := by
  rcases (isCVaRSaddlePoint_iff_isSaddlePointOn M α xstar ystar).mp hs with ⟨hx, hy, hsaddle⟩
  rw [saddleValue_def]
  exact (GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    M.isCompact_rewardInterval (isCompact_occupancyPolytope M)
    (continuous_uncurry_saddleObj_swap M α).continuousOn hy hx hsaddle).1.symm

/-- Existence of a saddle point `(xstar, ystar)` attaining `saddleValue M α` for `α ∈ [0, 1)`. -/
theorem exists_isCVaRSaddlePoint [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∃ xstar ystar, IsCVaRSaddlePoint M α xstar ystar ∧
      saddleObj M α xstar ystar = saddleValue M α := by
  obtain ⟨ystar, hy, xstar, hx, hsaddle, hval₁, _⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
      M.rewardInterval_nonempty M.isCompact_rewardInterval (occupancyPolytope_nonempty M)
      (isCompact_occupancyPolytope M) (continuous_uncurry_saddleObj_swap M α).continuousOn
      (fun _ hx ↦ (convexOn_saddleObj_snd M hα.2 hx).quasiconvexOn)
      (fun y _ ↦ (concaveOn_saddleObj_fst M α y).quasiconcaveOn)
  exact ⟨xstar, ystar,
    (isCVaRSaddlePoint_iff_isSaddlePointOn M α xstar ystar).mpr ⟨hx, hy, hsaddle⟩,
    by rw [saddleValue_def, hval₁]⟩

/-- Minimax equality `sup_{x ∈ X} inf_{y ∈ Y} v(x, y) = inf_{y ∈ Y} sup_{x ∈ X} v(x, y)`. -/
theorem maximin_saddleObj_eq_minimax_saddleObj [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    sSup ((fun x ↦ sInf ((saddleObj M α x) '' M.rewardInterval)) '' occupancyPolytope M) =
      sInf ((fun y ↦ sSup ((fun x ↦ saddleObj M α x y) '' occupancyPolytope M)) ''
        M.rewardInterval) := by
  have heq := GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn
    M.rewardInterval_nonempty M.isCompact_rewardInterval (occupancyPolytope_nonempty M)
    (isCompact_occupancyPolytope M) (continuous_uncurry_saddleObj_swap M α).continuousOn
    (fun _ hx ↦ (convexOn_saddleObj_snd M hα.2 hx).quasiconvexOn)
    (fun y _ ↦ (concaveOn_saddleObj_fst M α y).quasiconcaveOn)
  rwa [GameTheory.maximinValue_def, GameTheory.minimaxValue_def] at heq

/-- Two-sided `saddleValue` inequality characterization of a CVaR saddle point and its value. -/
theorem isCVaRSaddlePoint_iff_eq_saddleValue [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} {xstar : S × A → ℝ} {ystar : ℝ}
    (hx : xstar ∈ occupancyPolytope M) (hy : ystar ∈ M.rewardInterval) :
    (IsCVaRSaddlePoint M α xstar ystar ∧ saddleObj M α xstar ystar = saddleValue M α) ↔
      ∀ x ∈ occupancyPolytope M, ∀ y ∈ M.rewardInterval,
        saddleObj M α x ystar ≤ saddleValue M α ∧ saddleValue M α ≤ saddleObj M α xstar y := by
  rw [isCVaRSaddlePoint_iff]
  refine ⟨fun ⟨⟨_, _, hmax, hmin⟩, hval⟩ x hx' y hy' ↦
    ⟨(hmax x hx').trans_eq hval, hval.symm.trans_le (hmin y hy')⟩, fun h ↦ ?_⟩
  have hval := le_antisymm (h xstar hx ystar hy).1 (h xstar hx ystar hy).2
  exact ⟨⟨hx, hy, fun x hx' ↦ (h x hx' ystar hy).1.trans_eq hval.symm,
    fun y hy' ↦ hval.trans_le (h xstar hx y hy').2⟩, hval⟩

/-- Direct equivalence between `IsCVaRSaddlePoint` and two-sided `saddleValue` inequalities. -/
theorem isCVaRSaddlePoint_iff_forall_saddleValue [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} {xstar : S × A → ℝ} {ystar : ℝ}
    (hx : xstar ∈ occupancyPolytope M) (hy : ystar ∈ M.rewardInterval) :
    IsCVaRSaddlePoint M α xstar ystar ↔ ∀ x ∈ occupancyPolytope M, ∀ y ∈ M.rewardInterval,
      saddleObj M α x ystar ≤ saddleValue M α ∧ saddleValue M α ≤ saddleObj M α xstar y := by
  rw [← isCVaRSaddlePoint_iff_eq_saddleValue M hx hy]
  exact ⟨fun hs ↦ ⟨hs, saddleObj_eq_saddleValue_of_isCVaRSaddlePoint M hs⟩, And.left⟩

/-- Finite set `{r(i, a) : (i, a) ∈ K}` of admissible reward breakpoints. -/
noncomputable def rewardBreakpoints (M : FiniteAdmMDP S A) : Finset ℝ := by
  classical exact M.admPairs.image (Function.uncurry M.r)

/-- Membership in `rewardBreakpoints M`. -/
@[simp, grind =]
lemma mem_rewardBreakpoints_iff (M : FiniteAdmMDP S A) (v : ℝ) :
    v ∈ rewardBreakpoints M ↔ ∃ p ∈ M.admPairs, M.r p.1 p.2 = v := by
  classical simp [rewardBreakpoints, Function.uncurry]

/-- Affinity of `y ↦ saddleObj M α x y` on any interval `[a, b]` free of interior breakpoints. -/
theorem affine_saddleObj_on_interval_of_no_breakpoint (M : FiniteAdmMDP S A) (α : ℝ)
    (x : S × A → ℝ) {a b : ℝ} (hno : ∀ p ∈ M.admPairs, M.r p.1 p.2 ≤ a ∨ b ≤ M.r p.1 p.2) :
    ∃ m c : ℝ, ∀ y ∈ Set.Icc a b, saddleObj M α x y = m * y + c := by
  refine ⟨∑ p ∈ M.admPairs, (if b ≤ M.r p.1 p.2 then x p * (1 - (1 - α)⁻¹) else x p),
    ∑ p ∈ M.admPairs, (if b ≤ M.r p.1 p.2 then x p * ((1 - α)⁻¹ * M.r p.1 p.2) else 0),
    fun y hy ↦ ?_⟩
  rw [saddleObj_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hbp : b ≤ M.r p.1 p.2
  · simp only [hbp, ↓reduceIte, max_eq_left (sub_nonneg.mpr (hy.2.trans hbp))]; ring
  · simp only [hbp, ↓reduceIte, max_eq_right (sub_nonpos.mpr (((hno p hp).resolve_right hbp).trans
      hy.1))]; ring

/-- Attainment of the `M.rewardInterval` minimum of `saddleObj M α x` at an admissible reward. -/
theorem exists_mem_admPairs_isMinOn_saddleObj [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    ∃ p₀ ∈ M.admPairs, IsMinOn (saddleObj M α x) M.rewardInterval (M.r p₀.1 p₀.2) ∧
      saddleObj M α x (M.r p₀.1 p₀.2) = sInf ((saddleObj M α x) '' M.rewardInterval) := by
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  have hleast := isLeast_saddleObj_rewardInterval M hα hx
  have hsInf := sInf_saddleObj_eq_finCVaR M hα hx; dsimp only at hleast hsInf
  suffices ∃ p₀ ∈ M.admPairs,
      saddleObj M α x (M.r p₀.1 p₀.2) = finCVaR x α (Function.uncurry M.extReward) by
    obtain ⟨p₀, hp₀, heq⟩ := this
    exact ⟨p₀, hp₀, fun y hy ↦ heq.trans_le (hleast.2 ⟨y, hy, rfl⟩), heq.trans hsInf.symm⟩
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · obtain ⟨p₀, hp₀, hp₀_eq⟩ :=
      Finset.exists_mem_eq_inf' M.admPairs_nonempty (Function.uncurry M.r)
    have hr : M.r p₀.1 p₀.2 = M.minReward := M.minReward_def.symm ▸ hp₀_eq.symm
    exact ⟨p₀, hp₀, by rw [hr, saddleObj_zero_minReward M hx, finCVaR_of_nonpos x le_rfl]⟩
  · obtain ⟨p₀, hp₀_pos, hp₀_var⟩ := exists_pos_eq_finVaR
      (isProbDist_of_mem_occupancyPolytope hx) ⟨hα0, hα.2.le⟩ (Function.uncurry M.extReward)
    have hp₀_adm : p₀.2 ∈ M.adm p₀.1 := by
      by_contra hnot; linarith [((mem_occupancyPolytope_iff M).mp hx).1 p₀.1 p₀.2 hnot]
    have hr : M.r p₀.1 p₀.2 = finVaR x α (Function.uncurry M.extReward) := by
      rw [← hp₀_var, Function.uncurry_apply_pair, M.extReward_of_mem hp₀_adm]
    exact ⟨p₀, (M.mem_admPairs p₀).mpr hp₀_adm,
      by rw [hr, saddleObj_eq_rockafellarUryasev hx α, finCVaR_of_mem_Ioo x ⟨hα0, hα.2⟩]⟩

/-- Occupancy polytope augmented by linear cumulative-mass threshold constraints at `ystar`. -/
noncomputable def thresholdOccupancyPolytope (M : FiniteAdmMDP S A) (ystar α : ℝ) :
    Set (S × A → ℝ) :=
  {x ∈ occupancyPolytope M |
    α ≤ (∑ p ∈ M.admPairs with M.r p.1 p.2 ≤ ystar, x p) ∧
    (∑ p ∈ M.admPairs with M.r p.1 p.2 < ystar, x p) ≤ α}

/-- Definitional equality for `thresholdOccupancyPolytope`. -/
lemma thresholdOccupancyPolytope_def (M : FiniteAdmMDP S A) (ystar α : ℝ) :
    thresholdOccupancyPolytope M ystar α = {x ∈ occupancyPolytope M |
      α ≤ (∑ p ∈ M.admPairs with M.r p.1 p.2 ≤ ystar, x p) ∧
      (∑ p ∈ M.admPairs with M.r p.1 p.2 < ystar, x p) ≤ α} := by rfl

/-- Membership in `thresholdOccupancyPolytope M ystar α`. -/
@[simp, grind =]
lemma mem_thresholdOccupancyPolytope_iff (M : FiniteAdmMDP S A) (ystar α : ℝ) {x : S × A → ℝ} :
    x ∈ thresholdOccupancyPolytope M ystar α ↔ x ∈ occupancyPolytope M ∧
      α ≤ (∑ p ∈ M.admPairs with M.r p.1 p.2 ≤ ystar, x p) ∧
      (∑ p ∈ M.admPairs with M.r p.1 p.2 < ystar, x p) ≤ α := by rfl

/-- Convexity of `thresholdOccupancyPolytope M ystar α`. -/
theorem convex_thresholdOccupancyPolytope (M : FiniteAdmMDP S A) (ystar α : ℝ) :
    Convex ℝ (thresholdOccupancyPolytope M ystar α) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab; rw [mem_thresholdOccupancyPolytope_iff] at hx₁ hx₂ ⊢
  refine ⟨convex_occupancyPolytope M hx₁.1 hx₂.1 ha hb hab, ?_, ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  · linarith [mul_le_mul_of_nonneg_left hx₁.2.1 ha, mul_le_mul_of_nonneg_left hx₂.2.1 hb,
      show a * α + b * α = α by linear_combination α * hab]
  · linarith [mul_le_mul_of_nonneg_left hx₁.2.2 ha, mul_le_mul_of_nonneg_left hx₂.2.2 hb,
      show a * α + b * α = α by linear_combination α * hab]

/-- Compactness of `thresholdOccupancyPolytope M ystar α`. -/
theorem isCompact_thresholdOccupancyPolytope (M : FiniteAdmMDP S A) (ystar α : ℝ) :
    IsCompact (thresholdOccupancyPolytope M ystar α) := by
  have hc1 : Continuous (fun x : S × A → ℝ ↦ ∑ p ∈ M.admPairs with M.r p.1 p.2 ≤ ystar, x p) :=
    by fun_prop
  have hc2 : Continuous (fun x : S × A → ℝ ↦ ∑ p ∈ M.admPairs with M.r p.1 p.2 < ystar, x p) :=
    by fun_prop
  exact (isCompact_occupancyPolytope M).inter_right
    ((isClosed_le continuous_const hc1).inter (isClosed_le hc2 continuous_const))

/-- Global optimality of `ystar` for `y ↦ saddleObj M α x y` when `x` satisfies the thresholds. -/
theorem saddleObj_le_of_mem_thresholdOccupancyPolytope {M : FiniteAdmMDP S A}
    {ystar α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : S × A → ℝ}
    (hx : x ∈ thresholdOccupancyPolytope M ystar α) (y : ℝ) :
    saddleObj M α x ystar ≤ saddleObj M α x y := by
  rcases (mem_thresholdOccupancyPolytope_iff M ystar α).mp hx with ⟨hx_occ, hge, hle⟩
  rcases (mem_occupancyPolytope_iff M).mp hx_occ with ⟨hzero, hnn, hsum1, _⟩
  have htot : ∑ p ∈ M.admPairs, x p = 1 :=
    (Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦
      hzero p.1 p.2 (by rwa [M.mem_admPairs] at hp)).trans hsum1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  suffices 0 ≤ (1 - α) * (saddleObj M α x y - saddleObj M α x ystar) by
    linarith [nonneg_of_mul_nonneg_right this h1α]
  have hexp : (1 - α) * (saddleObj M α x y - saddleObj M α x ystar) = (1 - α) * (y - ystar) +
      ∑ p ∈ M.admPairs, x p * (max (M.r p.1 p.2 - y) 0 - max (M.r p.1 p.2 - ystar) 0) := by
    rw [saddleObj_eq_add_sum_admPairs hx_occ α y, saddleObj_eq_add_sum_admPairs hx_occ α ystar]
    have hmul : (1 - α) * ((1 - α)⁻¹ * (∑ p ∈ M.admPairs, x p * max (M.r p.1 p.2 - y) 0 -
         ∑ p ∈ M.admPairs, x p * max (M.r p.1 p.2 - ystar) 0)) =
        ∑ p ∈ M.admPairs, x p * (max (M.r p.1 p.2 - y) 0 - max (M.r p.1 p.2 - ystar) 0) := by
      rw [mul_inv_cancel_left₀ h1α.ne', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hexp]; rcases le_total ystar y with hy | hy
  · have hcomp := Finset.sum_filter_add_sum_filter_not M.admPairs (fun p ↦ M.r p.1 p.2 ≤ ystar) x
    have hsum_ge : -(y - ystar) * (∑ p ∈ M.admPairs with ¬ M.r p.1 p.2 ≤ ystar, x p) ≤
        ∑ p ∈ M.admPairs, x p * (max (M.r p.1 p.2 - y) 0 - max (M.r p.1 p.2 - ystar) 0) := by
      rw [Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hp_le : M.r p.1 p.2 ≤ ystar
      · rw [max_eq_right (sub_nonpos.mpr (hp_le.trans hy)), max_eq_right (sub_nonpos.mpr hp_le)]
        simp [hp_le]
      · simp only [hp_le, not_false_eq_true, ↓reduceIte,
          max_eq_left (sub_nonneg.mpr (not_le.mp hp_le).le)]
        exact (by ring : -(y - ystar) * x p = x p * (-(y - ystar))).trans_le
          (mul_le_mul_of_nonneg_left (by linarith [le_max_left (M.r p.1 p.2 - y) 0]) (hnn p))
    nlinarith
  · have hcomp := Finset.sum_filter_add_sum_filter_not M.admPairs (fun p ↦ M.r p.1 p.2 < ystar) x
    have hsum_ge : (ystar - y) * (∑ p ∈ M.admPairs with ¬ M.r p.1 p.2 < ystar, x p) ≤
        ∑ p ∈ M.admPairs, x p * (max (M.r p.1 p.2 - y) 0 - max (M.r p.1 p.2 - ystar) 0) := by
      rw [Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hp_lt : M.r p.1 p.2 < ystar
      · simp only [hp_lt, not_true_eq_false, ↓reduceIte, mul_zero,
          max_eq_right (sub_nonpos.mpr hp_lt.le), sub_zero]
        exact mul_nonneg (hnn p) (le_max_right _ _)
      · have hp_ge : ystar ≤ M.r p.1 p.2 := not_lt.mp hp_lt
        simp only [hp_lt, not_false_eq_true, ↓reduceIte, max_eq_left (sub_nonneg.mpr hp_ge),
          max_eq_left (sub_nonneg.mpr (hy.trans hp_ge))]
        exact le_of_eq (by ring)
    nlinarith

/-- Membership of `x ∈ occupancyPolytope M` in `thresholdOccupancyPolytope` at `finVaR`. -/
theorem mem_thresholdOccupancyPolytope_finVaR (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    x ∈ thresholdOccupancyPolytope M (finVaR x α (Function.uncurry M.extReward)) α := by
  have hprob := isProbDist_of_mem_occupancyPolytope hx
  have hzero := ((mem_occupancyPolytope_iff M).mp hx).1
  set ystar := finVaR x α (Function.uncurry M.extReward)
  have hind_eq (P : ℝ → Prop) [DecidablePred P] :
      (∑ p : S × A, {p | P (Function.uncurry M.extReward p)}.indicator x p) =
        ∑ p ∈ M.admPairs with P (M.r p.1 p.2), x p := by
    rw [Finset.sum_filter, Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦ by
      rw [M.mem_admPairs] at hp; simp [hzero p.1 p.2 hp]]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.2 ∈ M.adm p.1
    · rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq]
      exact congrArg (fun v ↦ if P v then x p else 0) (M.extReward_of_mem hp)
    · rw [Set.indicator_apply, hzero p.1 p.2 hp]; split_ifs <;> rfl
  refine (mem_thresholdOccupancyPolytope_iff M ystar α).mpr ⟨hx, ?_, ?_⟩
  · have hcdf := le_finCdf_finVaR hprob ⟨hα.1, hα.2.le⟩ (Function.uncurry M.extReward)
    rwa [finCdf_apply, hind_eq (· ≤ ystar)] at hcdf
  · have hlt := (sum_lt_finVaR_lt hprob ⟨hα.1, hα.2.le⟩ (Function.uncurry M.extReward)).le
    rwa [hind_eq (· < ystar)] at hlt

private lemma exists_occupancy_perturbation_of_card_gt (M : FiniteAdmMDP S A) {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (L_extra : (S × A → ℝ) →ₗ[ℝ] W)
    (hcard : (Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))).card +
      Module.finrank ℝ W < (M.admPairs.filter (fun p ↦ 0 < x p)).card) :
    ∃ (d_vec : S × A → ℝ) (ε₁ : ℝ), d_vec ≠ 0 ∧ 0 < ε₁ ∧ L_extra d_vec = 0 ∧
      ∀ t : ℝ, |t| ≤ ε₁ → x + t • d_vec ∈ occupancyPolytope M := by
  set supp := M.admPairs.filter (fun p ↦ 0 < x p)
  set S_pos := Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))
  rcases (mem_occupancyPolytope_iff M).mp hx with ⟨hzero, hnn, hsum1, hflow⟩
  have hS_ne : S_pos.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 (i : S) : ∑ a ∈ M.adm i, x (i, a) = 0 :=
      le_antisymm (not_lt.mp fun h ↦ Finset.eq_empty_iff_forall_notMem.mp hemp i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (Finset.sum_nonneg fun a _ ↦ hnn (i, a))
    have htot : ∑ p : S × A, x p = 0 := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun i _ ↦
        (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ hzero i a ha).symm.trans (hall0 i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hS_ne; classical
  let extVec : (supp → ℝ) →ₗ[ℝ] (S × A → ℝ) :=
    { toFun := fun δ p ↦ if hp : p ∈ supp then δ ⟨p, hp⟩ else 0
      map_add' := fun _ _ ↦ by ext p; by_cases hp : p ∈ supp <;> simp [hp]
      map_smul' := fun _ _ ↦ by ext p; by_cases hp : p ∈ supp <;> simp [hp] }
  let flowVec (j : S) : (S × A → ℝ) →ₗ[ℝ] ℝ :=
    (∑ a ∈ M.adm j, LinearMap.proj (R := ℝ) (j, a)) -
      ∑ p ∈ M.admPairs, M.P p.1 p.2 j • LinearMap.proj (R := ℝ) p
  let sumVec : (S × A → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ p : S × A, v p, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let R := {j : S // j ∈ S_pos.erase i₀}
  let L_full : (S × A → ℝ) →ₗ[ℝ] ((R → ℝ) × ℝ) × W :=
    LinearMap.prod (LinearMap.prod (LinearMap.pi fun j : R ↦ flowVec j.1) sumVec) L_extra
  have hS_pos_ge : 1 ≤ S_pos.card := Finset.one_le_card.mpr ⟨i₀, hi₀⟩
  have hlt_fin : Module.finrank ℝ (((R → ℝ) × ℝ) × W) < Module.finrank ℝ (supp → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hi₀]; omega
  obtain ⟨δ, hδ_ker, hδ_ne⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L_full.comp extVec) hlt_fin)
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hδ_ker; set d_vec := extVec δ
  have hd0 {p : S × A} (hp : p ∉ supp) : d_vec p = 0 := dite_eq_right_iff.mpr fun h ↦ (hp h).elim
  have hflow_eval (j : S) (v : S × A → ℝ) :
      flowVec j v = (∑ a ∈ M.adm j, v (j, a)) - ∑ p ∈ M.admPairs, M.P p.1 p.2 j * v p := by
    simp [flowVec]
  have hδ_erase (j : S) (hj : j ∈ S_pos.erase i₀) : flowVec j d_vec = 0 :=
    congr_fun (congrArg (fun q ↦ q.1.1) hδ_ker) ⟨j, hj⟩
  have hδ_sum : ∑ p : S × A, d_vec p = 0 := congrArg (fun q ↦ q.1.2) hδ_ker
  have hflow_outside (j : S) (hj : j ∉ S_pos) : flowVec j d_vec = 0 := by
    rw [hflow_eval]
    have hj_sum : ∑ a ∈ M.adm j, x (j, a) = 0 :=
      le_antisymm (not_lt.mp (by simpa [S_pos] using hj)) (Finset.sum_nonneg fun a _ ↦ hnn (j, a))
    have h1 : ∑ a ∈ M.adm j, d_vec (j, a) = 0 := Finset.sum_eq_zero fun a ha ↦
      hd0 fun hm ↦ (Finset.mem_filter.mp hm).2.ne' <|
        le_antisymm ((Finset.single_le_sum (fun b _ ↦ hnn (j, b)) ha).trans_eq hj_sum) (hnn _)
    have hfj : ∑ q ∈ M.admPairs, M.P q.1 q.2 j * x q = 0 := by rw [← hflow j, hj_sum]
    have h2 : ∑ p ∈ M.admPairs, M.P p.1 p.2 j * d_vec p = 0 := Finset.sum_eq_zero fun p hp ↦ by
      by_cases hps : p ∈ supp
      · have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
          mul_nonneg (M.P_nonneg q.1 q.2 ((M.mem_admPairs q).mp hq) j) (hnn q)).mp hfj p hp
        rw [(mul_eq_zero.mp ht0).resolve_right (Finset.mem_filter.mp hps).2.ne', zero_mul]
      · rw [hd0 hps, mul_zero]
    exact sub_eq_zero.mpr (h1.trans h2.symm)
  have hflow_all (j : S) : flowVec j d_vec = 0 := by
    have htot_flow : ∑ k : S, flowVec k d_vec = 0 := by
      simp_rw [hflow_eval, Finset.sum_sub_distrib]
      have hA : ∑ k : S, ∑ a ∈ M.adm k, d_vec (k, a) = ∑ p : S × A, d_vec p := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_subset (Finset.subset_univ (M.adm k))
          fun a _ ha ↦ hd0 fun hm ↦ ha ((M.mem_admPairs (k, a)).mp (Finset.mem_filter.mp hm).1)
      have hB : ∑ k : S, ∑ p ∈ M.admPairs, M.P p.1 p.2 k * d_vec p = ∑ p : S × A, d_vec p := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
          (Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦
            hd0 fun hm ↦ hp (Finset.mem_filter.mp hm).1)
        rw [← Finset.sum_mul, M.P_sum_eq_one p.1 p.2 ((M.mem_admPairs p).mp hp), one_mul]
      rw [hA, hB, sub_self]
    have hS_flow : ∑ k ∈ S_pos, flowVec k d_vec = 0 :=
      (Finset.sum_subset (Finset.subset_univ S_pos) fun k _ ↦ hflow_outside k).trans htot_flow
    rw [← Finset.add_sum_erase S_pos (fun k ↦ flowVec k d_vec) hi₀, Finset.sum_eq_zero hδ_erase,
      add_zero] at hS_flow
    exact if hj : j ∈ S_pos then
      (if hji : j = i₀ then hji ▸ hS_flow else hδ_erase j (Finset.mem_erase.mpr ⟨hji, hj⟩))
    else hflow_outside j hj
  have hsupp_ne : supp.Nonempty := Finset.card_pos.mp (by omega)
  let M_δ : ℝ := 1 + supp.sup' hsupp_ne (fun p ↦ |d_vec p|)
  have hM_pos : 0 < M_δ := by
    obtain ⟨p₀, hp₀⟩ := hsupp_ne
    linarith [abs_nonneg (d_vec p₀), Finset.le_sup' (fun p ↦ |d_vec p|) hp₀]
  let m_x : ℝ := supp.inf' hsupp_ne x
  have hm_pos : 0 < m_x :=
    (Finset.lt_inf'_iff hsupp_ne).mpr fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hε₁_pos : 0 < m_x / M_δ := div_pos hm_pos hM_pos
  have hd_ne : d_vec ≠ 0 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hδ_ne; simp only [Pi.zero_apply] at hu
    exact fun h0 ↦ hu (by simpa [d_vec, extVec, u.2] using congr_fun h0 u.1)
  refine ⟨d_vec, m_x / M_δ, hd_ne, hε₁_pos, congrArg Prod.snd hδ_ker,
    fun t ht ↦ (mem_occupancyPolytope_iff M).mpr ⟨fun i a ha ↦ ?_, fun p ↦ ?_, ?_, fun j ↦ ?_⟩⟩
  · simp [hzero i a ha, hd0 fun hm ↦ ha ((M.mem_admPairs (i, a)).mp (Finset.mem_filter.mp hm).1)]
  · by_cases hps : p ∈ supp
    · have hprod : |t * d_vec p| ≤ m_x := by
        rw [abs_mul]; exact (mul_le_mul ht (by linarith [Finset.le_sup' (fun q ↦ |d_vec q|) hps])
          (abs_nonneg _) hε₁_pos.le).trans_eq (div_mul_cancel₀ m_x hM_pos.ne')
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [(abs_le.mp hprod).1, Finset.inf'_le x hps]
    · simp [hd0 hps, hnn p]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum1, hδ_sum, mul_zero, add_zero]
  · have hfx : flowVec j x = 0 := by rw [hflow_eval]; exact sub_eq_zero.mpr (hflow j)
    have hft : flowVec j (x + t • d_vec) = 0 := by
      rw [map_add, map_smul, hfx, hflow_all j, smul_zero, add_zero]
    rw [hflow_eval] at hft; exact sub_eq_zero.mp hft

omit [Fintype S] [Fintype A] in
private lemma not_mem_extremePoints_of_pm {P : Set (S × A → ℝ)} {x d_vec : S × A → ℝ} {ε : ℝ}
    (hx : x ∈ P.extremePoints ℝ) (hd : d_vec ≠ 0) (hε : 0 < ε)
    (hp : x + ε • d_vec ∈ P) (hm : x + (-ε) • d_vec ∈ P) : False := by
  have hseg : x ∈ openSegment ℝ (x + ε • d_vec) (x + (-ε) • d_vec) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have hsmul : ε • d_vec = 0 := by
    simpa using sub_eq_zero.mpr ((mem_extremePoints_iff_left.mp hx).2 _ hp _ hm hseg)
  exact hd ((smul_eq_zero.mp hsmul).resolve_left hε.ne')

/-- Extreme points of `occupancyPolytope M` have at most `|S_pos|` positive entries. -/
theorem card_posSupport_le_of_mem_extremePoints_occupancyPolytope
    (M : FiniteAdmMDP S A) {x : S × A → ℝ} (hx : x ∈ (occupancyPolytope M).extremePoints ℝ) :
    (M.admPairs.filter (fun p ↦ 0 < x p)).card ≤
      (Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))).card := by
  by_contra! hlt
  have hcard : (Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))).card +
      Module.finrank ℝ Unit < (M.admPairs.filter (fun p ↦ 0 < x p)).card := by
    rwa [Module.finrank_zero_of_subsingleton, add_zero]
  obtain ⟨d_vec, ε₁, hd_ne, hε₁_pos, _, hmem⟩ :=
    exists_occupancy_perturbation_of_card_gt M hx.1 (0 : (S × A → ℝ) →ₗ[ℝ] Unit) hcard
  exact not_mem_extremePoints_of_pm hx hd_ne hε₁_pos
    (hmem ε₁ (by rw [abs_of_pos hε₁_pos])) (hmem (-ε₁) (by rw [abs_neg, abs_of_pos hε₁_pos]))

/-- Extreme points of `thresholdOccupancyPolytope M ystar α` have at most `|S_pos| + 1` positive
entries. -/
theorem card_posSupport_le_of_mem_extremePoints_thresholdOccupancyPolytope
    (M : FiniteAdmMDP S A) {ystar α : ℝ} {x : S × A → ℝ}
    (hx : x ∈ (thresholdOccupancyPolytope M ystar α).extremePoints ℝ) :
    (M.admPairs.filter (fun p ↦ 0 < x p)).card ≤
      (Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))).card + 1 := by
  by_contra! hlt
  rcases (mem_thresholdOccupancyPolytope_iff M ystar α).mp hx.1 with ⟨hx_occ, hge, hle⟩
  have hcard : (Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))).card +
      Module.finrank ℝ ℝ < (M.admPairs.filter (fun p ↦ 0 < x p)).card := by
    rwa [Module.finrank_self]
  let thrLin (P : ℝ → Prop) [DecidablePred P] : (S × A → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ p ∈ M.admPairs with P (M.r p.1 p.2), v p
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  rcases eq_or_lt_of_le hge with hge_eq | hge_lt
  · obtain ⟨d_vec, ε₁, hd_ne, hε₁_pos, hd_sum_le, hmem⟩ :=
      exists_occupancy_perturbation_of_card_gt M hx_occ (thrLin (· ≤ ystar)) hcard
    have hthr_mem (t : ℝ) (ht : |t| ≤ ε₁) :
        x + t • d_vec ∈ thresholdOccupancyPolytope M ystar α := by
      have hocc_t := hmem t ht
      have hsum_le_t : thrLin (· ≤ ystar) (x + t • d_vec) = α := by
        rw [map_add, map_smul, hd_sum_le, smul_zero, add_zero]; exact hge_eq.symm
      refine (mem_thresholdOccupancyPolytope_iff M ystar α).mpr ⟨hocc_t, hsum_le_t.ge, ?_⟩
      rw [← hsum_le_t]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
        fun p _ _ ↦ ((mem_occupancyPolytope_iff M).mp hocc_t).2.1 p
      rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.le⟩
    exact not_mem_extremePoints_of_pm hx hd_ne hε₁_pos
      (hthr_mem ε₁ (by rw [abs_of_pos hε₁_pos]))
      (hthr_mem (-ε₁) (by rw [abs_neg, abs_of_pos hε₁_pos]))
  · obtain ⟨d_vec, ε₁, hd_ne, hε₁_pos, hd_sum_lt, hmem⟩ :=
      exists_occupancy_perturbation_of_card_gt M hx_occ (thrLin (· < ystar)) hcard
    let S_le : ℝ := ∑ p ∈ M.admPairs with M.r p.1 p.2 ≤ ystar, x p
    let D : ℝ := ∑ p ∈ M.admPairs with M.r p.1 p.2 ≤ ystar, d_vec p
    have hgap : 0 < S_le - α := sub_pos.mpr hge_lt
    have hD1 : 0 < |D| + 1 := by positivity
    let ε : ℝ := min ε₁ ((S_le - α) / (|D| + 1))
    have hε_pos : 0 < ε := lt_min hε₁_pos (div_pos hgap hD1)
    have hthr_mem (t : ℝ) (ht : |t| ≤ ε) :
        x + t • d_vec ∈ thresholdOccupancyPolytope M ystar α := by
      refine (mem_thresholdOccupancyPolytope_iff M ystar α).mpr
        ⟨hmem t (ht.trans (min_le_left _ _)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]; change α ≤ S_le + t * D
        have hbound : |t * D| ≤ S_le - α := by
          rw [abs_mul]; exact (mul_le_mul (ht.trans (min_le_right _ _)) (by linarith)
            (abs_nonneg _) (div_pos hgap hD1).le).trans_eq (div_mul_cancel₀ _ hD1.ne')
        linarith [(abs_le.mp hbound).1]
      · have hlt_t : thrLin (· < ystar) (x + t • d_vec) = thrLin (· < ystar) x := by
          rw [map_add, map_smul, hd_sum_lt, smul_zero, add_zero]
        exact hlt_t.le.trans hle
    exact not_mem_extremePoints_of_pm hx hd_ne hε_pos
      (hthr_mem ε (by rw [abs_of_pos hε_pos]))
      (hthr_mem (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))

end Papers.arxiv_2312_01586
