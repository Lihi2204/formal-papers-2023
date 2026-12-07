module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.FiniteHorizonMDP
public import Papers.arxiv_2304_07278.EmpiricalOccupancy

/-!
# Augmented MDPs for Substochastic Empirical Occupancy Optimization

Absorbing-state augmentation converting a substochastic empirical kernel `Phat` and initial law
`d₀` on `S` into finite-horizon MDPs over `Option S` (absorbing state `none`), with exact
occupancy/value equivalence to `empStateOcc`/`empOcc` and Frank–Wolfe subroutine bounds:

1. **Substochastic augmentation**: `augInitPMF`, `augKernelFull`, `augKernelStep`,
   `augRewardFull`, `augRewardStep`.
2. **Policy extension, restriction, and occupancy equivalence**: `extendPolicy`, `restrictPolicy`,
   `detStateOcc_augKernelFull_some`, `detOcc_augKernelFull_some`,
   `detOcc_augKernelFull_eq_restrict`, `detStateOcc_augKernelStep_some`,
   `detOcc_augKernelStep_some`.
3. **Value equivalence and DP optimality**: `detPolicyVInitial_augFull_eq_firstVar`,
   `optPolicyFull`, `optPolicyFull_isMaxOn_firstVar`, `optPolicyFull_isMaxOn_ratio`,
   `detPolicyVInitial_augStep_eq_firstVar`, `optPolicyStep`, `optPolicyStep_isMaxOn_firstVar`,
   `optPolicyStep_isMaxOn_ratio`.
4. **Frank–Wolfe subroutine bounds**: `algSubroutineBehavior_empOcc_ratio_le`,
   `algSubroutineBehavior_empOcc_optPolicyFull_le`, `algSubroutineStep_empOcc_ratio_le`,
   `algSubroutineStep_empOcc_optPolicyStep_le`.
5. **Non-vacuity witness on `Fin 2`**: `exists_nontrivial_augMDP_witness`.

## Source correspondence

- `algorithm.tex`: augmented reward and transition kernel definitions for the full-horizon and
  step-`h` MDPs, and Algorithms 2 and 3.
  Note on `augKernelStep`: the 1-indexed step-`h` augmented transition kernel keeps transitions for
  `j ≤ h`, whereas `augRewardStep` is supported only at `j = h₀` and `empOcc ... h₀` depends only
  on `j.val < h₀.val`. Defining `augKernelStep` as `augKernelFull` for `j.val < h₀.val` and
  `PMF.pure none` for `h₀.val ≤ j.val` agrees identically on `empOcc ... h₀` and
  `detPolicyVInitial` while remaining independent of `Phat` for `j ≥ h₀`.
- `analysis.tex`: stopping-rule near-optimality condition and step-`j` Frank–Wolfe optimality and
  stopping-rule bounds.
-/

public section

noncomputable section

open Finset ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Substochastic augmentation to `Option S` -/

section AugInit

variable {S : Type*} [Fintype S]

/-- Real-valued substochastic extension of `d₀ : S → ℝ` to `Option S` is a probability law. -/
theorem isProbDist_augInit {d₀ : S → ℝ} (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) :
    IsProbDist (fun o : Option S ↦ Option.elim o (1 - ∑ s : S, d₀ s) d₀) := by
  refine isProbDist_iff.mpr ⟨fun o ↦ ?_, by rw [Fintype.sum_option]; simp⟩
  cases o with | none => exact sub_nonneg.mpr hd₀_sum | some s => exact hd₀ s

/-- Augmented initial `PMF (Option S)` putting `d₀ s` on `some s` and `1 - ∑ s, d₀ s` on
`none`. -/
def augInitPMF (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) :
    PMF (Option S) :=
  (isProbDist_augInit hd₀ hd₀_sum).toPMF

/-- Definitional unfolding of `Papers.arxiv_2304_07278.augInitPMF`. -/
theorem augInitPMF_def (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) :
    augInitPMF d₀ hd₀ hd₀_sum = (isProbDist_augInit hd₀ hd₀_sum).toPMF := by rfl

/-- Pointwise evaluation of `augInitPMF`. -/
theorem augInitPMF_apply (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    (o : Option S) :
    augInitPMF d₀ hd₀ hd₀_sum o = ENNReal.ofReal (Option.elim o (1 - ∑ s : S, d₀ s) d₀) := by
  rw [augInitPMF_def, IsProbDist.toPMF_apply]

/-- Evaluation of `augInitPMF` on `some s`. -/
@[simp]
theorem augInitPMF_some (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    (s : S) : augInitPMF d₀ hd₀ hd₀_sum (some s) = ENNReal.ofReal (d₀ s) := by
  rw [augInitPMF_apply]; rfl

/-- Evaluation of `augInitPMF` on `none`. -/
@[simp]
theorem augInitPMF_none (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) :
    augInitPMF d₀ hd₀ hd₀_sum none = ENNReal.ofReal (1 - ∑ s : S, d₀ s) := by
  rw [augInitPMF_apply]; rfl

/-- Real-valued probability of `some s` under `augInitPMF`. -/
theorem toReal_augInitPMF_some (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    (s : S) : (augInitPMF d₀ hd₀ hd₀_sum (some s)).toReal = d₀ s := by
  rw [augInitPMF_some, ENNReal.toReal_ofReal (hd₀ s)]

/-- Real-valued probability of `none` under `augInitPMF`. -/
theorem toReal_augInitPMF_none (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) :
    (augInitPMF d₀ hd₀ hd₀_sum none).toReal = 1 - ∑ s : S, d₀ s := by
  rw [augInitPMF_none, ENNReal.toReal_ofReal (sub_nonneg.mpr hd₀_sum)]

end AugInit

section AugKernel

variable {H : ℕ} {S A : Type*} [Fintype S]

/-- Full-horizon augmented transition kernel `P̂^{aug}` on `Option S`, absorbing at `none`. -/
def augKernelFull (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) :
    Fin H → Option S → A → PMF (Option S) :=
  fun h o a ↦ match o with
    | some s => augInitPMF (Phat h s a) (hP h s a) (hP_sum h s a)
    | none => PMF.pure none

/-- Definitional unfolding of `Papers.arxiv_2304_07278.augKernelFull`. -/
theorem augKernelFull_def (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) :
    augKernelFull Phat hP hP_sum = fun h o a ↦ match o with
      | some s => augInitPMF (Phat h s a) (hP h s a) (hP_sum h s a)
      | none => PMF.pure none := by rfl

/-- Evaluation of `augKernelFull` from `some s`. -/
@[simp, grind =]
theorem augKernelFull_some (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h : Fin H) (s : S) (a : A) :
    augKernelFull Phat hP hP_sum h (some s) a =
      augInitPMF (Phat h s a) (hP h s a) (hP_sum h s a) := by rfl

/-- Evaluation of `augKernelFull` from `none`. -/
@[simp, grind =]
theorem augKernelFull_none (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h : Fin H) (a : A) :
    augKernelFull Phat hP hP_sum h none a = PMF.pure none := by rfl

/-- Step-`h₀` augmented kernel `P̂^{aug, h₀}`: follows `augKernelFull` for `j.val < h₀.val` and
absorbs into `PMF.pure none` for `h₀.val ≤ j.val`. -/
def augKernelStep (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) :
    Fin H → Option S → A → PMF (Option S) :=
  fun j o a ↦ if j.val < h₀.val then augKernelFull Phat hP hP_sum j o a else PMF.pure none

/-- Definitional unfolding of `Papers.arxiv_2304_07278.augKernelStep`. -/
theorem augKernelStep_def (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) :
    augKernelStep Phat hP hP_sum h₀ = fun j o a ↦
      if j.val < h₀.val then augKernelFull Phat hP hP_sum j o a else PMF.pure none := by rfl

/-- Pointwise evaluation of `augKernelStep`. -/
theorem augKernelStep_apply (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ j : Fin H) (o : Option S) (a : A) :
    augKernelStep Phat hP hP_sum h₀ j o a =
      if j.val < h₀.val then augKernelFull Phat hP hP_sum j o a else PMF.pure none := by rfl

/-- `augKernelStep` agrees with `augKernelFull` whenever `j.val < h₀.val`. -/
theorem augKernelStep_of_lt (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) {h₀ j : Fin H} (hj : j.val < h₀.val)
    (o : Option S) (a : A) :
    augKernelStep Phat hP hP_sum h₀ j o a = augKernelFull Phat hP hP_sum j o a := by
  rw [augKernelStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- `augKernelStep` absorbs into `PMF.pure none` whenever `h₀.val ≤ j.val`. -/
theorem augKernelStep_of_le (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) {h₀ j : Fin H} (hj : h₀.val ≤ j.val)
    (o : Option S) (a : A) :
    augKernelStep Phat hP hP_sum h₀ j o a = PMF.pure none := by
  rw [augKernelStep_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hj)]

/-- `augKernelStep` absorbs at `none`. -/
@[simp, grind =]
theorem augKernelStep_none (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ j : Fin H) (a : A) :
    augKernelStep Phat hP hP_sum h₀ j none a = PMF.pure none := by
  rw [augKernelStep_apply]; split_ifs <;> simp

/-- Prefix-locality of `augKernelStep`: `augKernelStep Phat hP hP_sum h₀` depends only on `Phat k`
for `k.val < h₀.val`. -/
theorem augKernelStep_congr_lt {Phat₁ Phat₂ : Fin H → S → A → S → ℝ}
    {hP₁ : ∀ h s a s', 0 ≤ Phat₁ h s a s'} {hP_sum₁ : ∀ h s a, ∑ s' : S, Phat₁ h s a s' ≤ 1}
    {hP₂ : ∀ h s a s', 0 ≤ Phat₂ h s a s'} {hP_sum₂ : ∀ h s a, ∑ s' : S, Phat₂ h s a s' ≤ 1}
    {h₀ : Fin H} (hcongr : ∀ k : Fin H, k.val < h₀.val → Phat₁ k = Phat₂ k) :
    augKernelStep Phat₁ hP₁ hP_sum₁ h₀ = augKernelStep Phat₂ hP₂ hP_sum₂ h₀ := by
  funext j o a
  rw [augKernelStep_apply, augKernelStep_apply]
  split_ifs with hj
  · cases o with
    | none => simp
    | some s =>
      rw [augKernelFull_some, augKernelFull_some]
      ext s'
      rw [augInitPMF_apply, augInitPMF_apply, hcongr j hj]
  · rfl

end AugKernel

section AugReward

variable {H : ℕ} {S A : Type*}

/-- Full-horizon augmented reward `r_b(h, o, a)`. -/
def augRewardFull (ε : ℝ) (meanD : Fin H → S → A → ℝ) : Fin H → Option S → A → ℝ :=
  fun h o a ↦ match o with | some s => 1 / (ε + meanD h s a) | none => 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.augRewardFull`. -/
theorem augRewardFull_def (ε : ℝ) (meanD : Fin H → S → A → ℝ) :
    augRewardFull ε meanD =
      fun h o a ↦ match o with | some s => 1 / (ε + meanD h s a) | none => 0 := by rfl

/-- Evaluation of `augRewardFull` on `some s`. -/
@[simp, grind =]
theorem augRewardFull_some (ε : ℝ) (meanD : Fin H → S → A → ℝ) (h : Fin H) (s : S) (a : A) :
    augRewardFull ε meanD h (some s) a = 1 / (ε + meanD h s a) := by rfl

/-- Evaluation of `augRewardFull` on `none`. -/
@[simp, grind =]
theorem augRewardFull_none (ε : ℝ) (meanD : Fin H → S → A → ℝ) (h : Fin H) (a : A) :
    augRewardFull ε meanD h none a = 0 := by rfl

/-- Step-`h₀` augmented reward `r_b^{h₀}(h, o, a)`. -/
def augRewardStep (h₀ : Fin H) (ε : ℝ) (meanDStep : S → A → ℝ) : Fin H → Option S → A → ℝ :=
  fun h o a ↦ match o with
    | some s => if h = h₀ then 1 / (ε + meanDStep s a) else 0
    | none => 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.augRewardStep`. -/
theorem augRewardStep_def (h₀ : Fin H) (ε : ℝ) (meanDStep : S → A → ℝ) :
    augRewardStep h₀ ε meanDStep = fun h o a ↦ match o with
      | some s => if h = h₀ then 1 / (ε + meanDStep s a) else 0
      | none => 0 := by rfl

/-- Evaluation of `augRewardStep` on `some s`. -/
@[simp, grind =]
theorem augRewardStep_some (h₀ : Fin H) (ε : ℝ) (meanDStep : S → A → ℝ) (h : Fin H) (s : S)
    (a : A) :
    augRewardStep h₀ ε meanDStep h (some s) a =
      if h = h₀ then 1 / (ε + meanDStep s a) else 0 := by rfl

/-- Evaluation of `augRewardStep` on `none`. -/
@[simp, grind =]
theorem augRewardStep_none (h₀ : Fin H) (ε : ℝ) (meanDStep : S → A → ℝ) (h : Fin H) (a : A) :
    augRewardStep h₀ ε meanDStep h none a = 0 := by rfl

end AugReward

/-! ### 2. Policy extension, restriction, and occupancy equivalence -/

section PolicyMaps

variable {H : ℕ} {S A : Type*}

/-- Extend a deterministic policy `π : Fin H → S → A` to `Option S` with fallback `a₀`. -/
def extendPolicy (π : Fin H → S → A) (a₀ : A) : Fin H → Option S → A :=
  fun h o ↦ match o with | some s => π h s | none => a₀

/-- Definitional unfolding of `Papers.arxiv_2304_07278.extendPolicy`. -/
theorem extendPolicy_def (π : Fin H → S → A) (a₀ : A) :
    extendPolicy π a₀ = fun h o ↦ match o with | some s => π h s | none => a₀ := by rfl

/-- Evaluation of `extendPolicy` on `some s`. -/
@[simp, grind =]
theorem extendPolicy_some (π : Fin H → S → A) (a₀ : A) (h : Fin H) (s : S) :
    extendPolicy π a₀ h (some s) = π h s := by rfl

/-- Evaluation of `extendPolicy` on `none`. -/
@[simp, grind =]
theorem extendPolicy_none (π : Fin H → S → A) (a₀ : A) (h : Fin H) :
    extendPolicy π a₀ h none = a₀ := by rfl

/-- Restrict an augmented policy `πb : Fin H → Option S → A` back to `S`. -/
def restrictPolicy (πb : Fin H → Option S → A) : Fin H → S → A :=
  fun h s ↦ πb h (some s)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.restrictPolicy`. -/
theorem restrictPolicy_def (πb : Fin H → Option S → A) :
    restrictPolicy πb = fun h s ↦ πb h (some s) := by rfl

/-- Pointwise evaluation of `restrictPolicy`. -/
@[simp, grind =]
theorem restrictPolicy_apply (πb : Fin H → Option S → A) (h : Fin H) (s : S) :
    restrictPolicy πb h s = πb h (some s) := by rfl

/-- Restricting an extended policy recovers the original policy. -/
@[simp]
theorem restrictPolicy_extendPolicy (π : Fin H → S → A) (a₀ : A) :
    restrictPolicy (extendPolicy π a₀) = π := by ext h s; simp

end PolicyMaps

section OccupancyEquivalence

variable {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]

private lemma empStateOcc_succ_eq_sum_policy (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ)
    (pol : Fin H → S → A) (h : Fin H) (s' : S) :
    empStateOcc d₀ Phat pol h.succ s' =
      ∑ s : S, empStateOcc d₀ Phat pol h.castSucc s * Phat h s (pol h s) s' := by
  rw [empStateOcc_succ_eq_inner]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [empOcc_apply, eq_comm]

/-- `detStateOcc` under `augKernelFull` on `some s` equals `empStateOcc` of `restrictPolicy πb`. -/
theorem detStateOcc_augKernelFull_eq_restrict (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s)
    (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (πb : Fin H → Option S → A) (j : Fin (H + 1)) (s : S) :
    detStateOcc (augKernelFull Phat hP hP_sum) (augInitPMF d₀ hd₀ hd₀_sum) πb j (some s) =
      empStateOcc d₀ Phat (restrictPolicy πb) j s := by
  induction j using Fin.induction generalizing s with
  | zero => rw [detStateOcc_zero, toReal_augInitPMF_some, empStateOcc_zero]
  | succ h ih =>
    rw [detStateOcc_succ, Fintype.sum_option, empStateOcc_succ_eq_sum_policy]
    have hnone : ((augKernelFull Phat hP hP_sum h none (πb h none)) (some s)).toReal = 0 := by
      simp [PMF.pure_apply]
    rw [hnone, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun sPrev _ ↦ ?_
    rw [ih sPrev, augKernelFull_some, restrictPolicy_apply, toReal_augInitPMF_some]

/-- `detStateOcc` under `augKernelFull` and `extendPolicy π a₀` on `some s` equals
`empStateOcc`. -/
theorem detStateOcc_augKernelFull_some (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s)
    (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (π : Fin H → S → A) (a₀ : A) (j : Fin (H + 1)) (s : S) :
    detStateOcc (augKernelFull Phat hP hP_sum) (augInitPMF d₀ hd₀ hd₀_sum)
        (extendPolicy π a₀) j (some s) =
      empStateOcc d₀ Phat π j s := by
  simpa [restrictPolicy_extendPolicy] using
    detStateOcc_augKernelFull_eq_restrict d₀ hd₀ hd₀_sum Phat hP hP_sum (extendPolicy π a₀) j s

/-- `detOcc` under `augKernelFull` at `(some s, a)` depends only on `restrictPolicy πb`. -/
theorem detOcc_augKernelFull_eq_restrict (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s)
    (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (πb : Fin H → Option S → A) (h : Fin H) (s : S) (a : A) :
    detOcc (augKernelFull Phat hP hP_sum) (augInitPMF d₀ hd₀ hd₀_sum) πb h (some s) a =
      empOcc d₀ Phat (restrictPolicy πb) h s a := by
  rw [detOcc_apply, detStateOcc_augKernelFull_eq_restrict, empOcc_apply, restrictPolicy_apply]
  by_cases ha : πb h (some s) = a <;> simp [ha, Ne.symm]

/-- `detOcc` under `augKernelFull` and `extendPolicy π a₀` at `(some s, a)` equals `empOcc`. -/
theorem detOcc_augKernelFull_some (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (π : Fin H → S → A) (a₀ : A) (h : Fin H)
    (s : S) (a : A) :
    detOcc (augKernelFull Phat hP hP_sum) (augInitPMF d₀ hd₀ hd₀_sum)
        (extendPolicy π a₀) h (some s) a =
      empOcc d₀ Phat π h s a := by
  simpa [restrictPolicy_extendPolicy] using
    detOcc_augKernelFull_eq_restrict d₀ hd₀ hd₀_sum Phat hP hP_sum (extendPolicy π a₀) h s a

/-- For `j.val ≤ h₀.val`, `detStateOcc` under `augKernelStep` agrees with `empStateOcc`. -/
theorem detStateOcc_augKernelStep_some (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s)
    (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (h₀ : Fin H) (πb : Fin H → Option S → A) {j : Fin (H + 1)} (hj : j.val ≤ h₀.val) (s : S) :
    detStateOcc (augKernelStep Phat hP hP_sum h₀) (augInitPMF d₀ hd₀ hd₀_sum) πb j (some s) =
      empStateOcc d₀ Phat (restrictPolicy πb) j s := by
  induction j using Fin.induction generalizing s with
  | zero => rw [detStateOcc_zero, toReal_augInitPMF_some, empStateOcc_zero]
  | succ h ih =>
    have hlt : h.val < h₀.val := by simp only [Fin.val_succ] at hj; omega
    have hle : h.castSucc.val ≤ h₀.val := by simp only [Fin.val_castSucc]; omega
    rw [detStateOcc_succ, Fintype.sum_option, empStateOcc_succ_eq_sum_policy]
    have hnone :
        ((augKernelStep Phat hP hP_sum h₀ h none (πb h none)) (some s)).toReal = 0 := by
      simp [PMF.pure_apply]
    rw [hnone, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun sPrev _ ↦ ?_
    rw [ih hle sPrev, augKernelStep_of_lt Phat hP hP_sum hlt, augKernelFull_some,
      restrictPolicy_apply, toReal_augInitPMF_some]

/-- `detOcc` under `augKernelStep` at step `h₀` equals `empOcc d₀ Phat (restrictPolicy πb) h₀`. -/
theorem detOcc_augKernelStep_some (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) (πb : Fin H → Option S → A)
    (s : S) (a : A) :
    detOcc (augKernelStep Phat hP hP_sum h₀) (augInitPMF d₀ hd₀ hd₀_sum) πb h₀ (some s) a =
      empOcc d₀ Phat (restrictPolicy πb) h₀ s a := by
  rw [detOcc_apply, detStateOcc_augKernelStep_some d₀ hd₀ hd₀_sum Phat hP hP_sum h₀ πb
    (by simp [Fin.val_castSucc]), empOcc_apply, restrictPolicy_apply]
  by_cases ha : πb h₀ (some s) = a <;> simp [ha, Ne.symm]

end OccupancyEquivalence

/-! ### 3. Value equivalence and dynamic-programming optimality -/

section ValueAndOptimality

variable {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]

/-- Expected value under `augKernelFull` and `augRewardFull` for any augmented policy `πb`. -/
theorem detPolicyVInitial_augFull_eq_restrict [DecidableEq A] (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s)
    (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (ε : ℝ) (meanD : Fin H → S → A → ℝ) (πb : Fin H → Option S → A) :
    detPolicyVInitial (augKernelFull Phat hP hP_sum) (augRewardFull ε meanD) πb
        (augInitPMF d₀ hd₀ hd₀_sum) =
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
        empOcc d₀ Phat (restrictPolicy πb) h s a / (ε + meanD h s a) := by
  rw [detPolicyVInitial_eq_sum_detOcc_mul_reward]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Fintype.sum_option, augRewardFull_none, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [detOcc_augKernelFull_eq_restrict, augRewardFull_some, mul_one_div]

/-- Exact value equivalence for an extended policy `extendPolicy π a₀` on the full-horizon MDP. -/
theorem detPolicyVInitial_augFull_eq_firstVar [DecidableEq A] (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s)
    (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (ε : ℝ) (meanD : Fin H → S → A → ℝ) (π : Fin H → S → A) (a₀ : A) :
    detPolicyVInitial (augKernelFull Phat hP hP_sum) (augRewardFull ε meanD)
        (extendPolicy π a₀) (augInitPMF d₀ hd₀ hd₀_sum) =
      ∑ h : Fin H, ∑ s : S, ∑ a : A, empOcc d₀ Phat π h s a / (ε + meanD h s a) := by
  simpa [restrictPolicy_extendPolicy] using
    detPolicyVInitial_augFull_eq_restrict d₀ hd₀ hd₀_sum Phat hP hP_sum ε meanD (extendPolicy π a₀)

/-- Deterministic optimal policy on `S` extracted from `optDetPolicy` on `augKernelFull`. -/
def optPolicyFull [Nonempty A] (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (ε : ℝ) (meanD : Fin H → S → A → ℝ) :
    Fin H → S → A :=
  restrictPolicy (optDetPolicy (augKernelFull Phat hP hP_sum) (augRewardFull ε meanD))

/-- Definitional unfolding of `Papers.arxiv_2304_07278.optPolicyFull`. -/
theorem optPolicyFull_def [Nonempty A] (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (ε : ℝ) (meanD : Fin H → S → A → ℝ) :
    optPolicyFull Phat hP hP_sum ε meanD =
      restrictPolicy (optDetPolicy (augKernelFull Phat hP hP_sum) (augRewardFull ε meanD)) := by
  rfl

/-- DP optimality: `optPolicyFull` maximizes `∑ h s a, empOcc d₀ Phat π h s a / (ε + meanD h s a)`
over deterministic policies `π`. -/
theorem le_sum_empOcc_div_optPolicyFull [DecidableEq A] [Nonempty A] (d₀ : S → ℝ)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (ε : ℝ) (meanD : Fin H → S → A → ℝ) (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A, empOcc d₀ Phat π h s a / (ε + meanD h s a)) ≤
      ∑ h : Fin H, ∑ s : S, ∑ a : A,
        empOcc d₀ Phat (optPolicyFull Phat hP hP_sum ε meanD) h s a / (ε + meanD h s a) := by
  let a₀ : A := Classical.arbitrary A
  rw [← detPolicyVInitial_augFull_eq_firstVar d₀ hd₀ hd₀_sum Phat hP hP_sum ε meanD π a₀,
    optPolicyFull_def, ← detPolicyVInitial_augFull_eq_restrict d₀ hd₀ hd₀_sum Phat hP hP_sum ε
      meanD, detPolicyVInitial_def, detPolicyVInitial_optDetPolicy_eq_optVInitial]
  exact policyVInitial_le_optVInitial _ _ _ _

/-- `optPolicyFull` globally maximizes `logDesignFirstVarPMF`. -/
theorem optPolicyFull_isMaxOn_firstVar [DecidableEq S] [DecidableEq A] [Nonempty A] (d₀ : S → ℝ)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (ε : ℝ) (μ : PMF (Fin H → S → A)) :
    IsMaxOn (logDesignFirstVarPMF ε (mdpOccupancyTriple fun h π s a ↦ empOcc d₀ Phat π h s a) μ)
      Set.univ (optPolicyFull Phat hP hP_sum ε fun h s a ↦
        ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat π' h s a) := by
  intro π _
  change logDesignFirstVarPMF ε (mdpOccupancyTriple fun h π' s a ↦ empOcc d₀ Phat π' h s a) μ π ≤
    logDesignFirstVarPMF ε (mdpOccupancyTriple fun h π' s a ↦ empOcc d₀ Phat π' h s a) μ _
  simp only [logDesignFirstVarPMF_mdpOccupancyTriple]
  exact le_sum_empOcc_div_optPolicyFull d₀ hd₀ hd₀_sum Phat hP hP_sum ε _ π

/-- `optPolicyFull` globally maximizes `logDesignRatioPMF`. -/
theorem optPolicyFull_isMaxOn_ratio [DecidableEq S] [DecidableEq A] [Nonempty A] (d₀ : S → ℝ)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (ε : ℝ) (μ : PMF (Fin H → S → A)) :
    IsMaxOn (logDesignRatioPMF ε (mdpOccupancyTriple fun h π s a ↦ empOcc d₀ Phat π h s a) μ)
      Set.univ (optPolicyFull Phat hP hP_sum ε fun h s a ↦
        ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat π' h s a) := by
  rw [logDesignRatioPMF_def, isMaxOn_logDesignRatio_iff_isMaxOn_logDesignFirstVar]
  simpa only [logDesignFirstVarPMF_def] using
    optPolicyFull_isMaxOn_firstVar d₀ hd₀ hd₀_sum Phat hP hP_sum ε μ

/-- Expected value under `augKernelStep` and `augRewardStep` at step `h₀` for any `πb`. -/
theorem detPolicyVInitial_augStep_eq_restrict [DecidableEq A] (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s)
    (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (h₀ : Fin H) (ε : ℝ) (meanDStep : S → A → ℝ) (πb : Fin H → Option S → A) :
    detPolicyVInitial (augKernelStep Phat hP hP_sum h₀) (augRewardStep h₀ ε meanDStep) πb
        (augInitPMF d₀ hd₀ hd₀_sum) =
      ∑ s : S, ∑ a : A, empOcc d₀ Phat (restrictPolicy πb) h₀ s a / (ε + meanDStep s a) := by
  rw [detPolicyVInitial_eq_sum_detOcc_mul_reward, Finset.sum_eq_single h₀]
  · simp only [Fintype.sum_option, augRewardStep_none, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [detOcc_augKernelStep_some, augRewardStep_some, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      mul_one_div]
  · intro h _ hne
    refine Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    cases o with | none => simp | some s => simp [hne]
  · simp

/-- Exact step-`h₀` value equivalence for an extended policy `extendPolicy π a₀`. -/
theorem detPolicyVInitial_augStep_eq_firstVar [DecidableEq A] (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s)
    (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (h₀ : Fin H) (ε : ℝ) (meanDStep : S → A → ℝ) (π : Fin H → S → A) (a₀ : A) :
    detPolicyVInitial (augKernelStep Phat hP hP_sum h₀) (augRewardStep h₀ ε meanDStep)
        (extendPolicy π a₀) (augInitPMF d₀ hd₀ hd₀_sum) =
      ∑ s : S, ∑ a : A, empOcc d₀ Phat π h₀ s a / (ε + meanDStep s a) := by
  simpa [restrictPolicy_extendPolicy] using
    detPolicyVInitial_augStep_eq_restrict d₀ hd₀ hd₀_sum Phat hP hP_sum h₀ ε meanDStep
      (extendPolicy π a₀)

/-- Deterministic optimal policy on `S` extracted from `optDetPolicy` on `augKernelStep`. -/
def optPolicyStep [Nonempty A] (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) (ε : ℝ)
    (meanDStep : S → A → ℝ) : Fin H → S → A :=
  restrictPolicy
    (optDetPolicy (augKernelStep Phat hP hP_sum h₀) (augRewardStep h₀ ε meanDStep))

/-- Definitional unfolding of `Papers.arxiv_2304_07278.optPolicyStep`. -/
theorem optPolicyStep_def [Nonempty A] (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (h₀ : Fin H) (ε : ℝ) (meanDStep : S → A → ℝ) :
    optPolicyStep Phat hP hP_sum h₀ ε meanDStep =
      restrictPolicy
        (optDetPolicy (augKernelStep Phat hP hP_sum h₀) (augRewardStep h₀ ε meanDStep)) := by rfl

/-- Step-`h₀` DP optimality: `optPolicyStep` maximizes
`∑ s a, empOcc d₀ Phat π h₀ s a / (ε + meanDStep s a)`. -/
theorem le_sum_empOcc_div_optPolicyStep [DecidableEq A] [Nonempty A] (d₀ : S → ℝ)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (h₀ : Fin H) (ε : ℝ) (meanDStep : S → A → ℝ) (π : Fin H → S → A) :
    (∑ s : S, ∑ a : A, empOcc d₀ Phat π h₀ s a / (ε + meanDStep s a)) ≤
      ∑ s : S, ∑ a : A,
        empOcc d₀ Phat (optPolicyStep Phat hP hP_sum h₀ ε meanDStep) h₀ s a /
          (ε + meanDStep s a) := by
  let a₀ : A := Classical.arbitrary A
  rw [← detPolicyVInitial_augStep_eq_firstVar d₀ hd₀ hd₀_sum Phat hP hP_sum h₀ ε meanDStep π a₀,
    optPolicyStep_def, ← detPolicyVInitial_augStep_eq_restrict d₀ hd₀ hd₀_sum Phat hP hP_sum h₀ ε
      meanDStep, detPolicyVInitial_def, detPolicyVInitial_optDetPolicy_eq_optVInitial]
  exact policyVInitial_le_optVInitial _ _ _ _

/-- `optPolicyStep` globally maximizes the step-`h₀` `logDesignFirstVarPMF`. -/
theorem optPolicyStep_isMaxOn_firstVar [DecidableEq S] [DecidableEq A] [Nonempty A] (d₀ : S → ℝ)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (h₀ : Fin H) (ε : ℝ) (μ : PMF (Fin H → S → A)) :
    IsMaxOn (logDesignFirstVarPMF ε (stepOccupancyPair fun π s a ↦ empOcc d₀ Phat π h₀ s a) μ)
      Set.univ (optPolicyStep Phat hP hP_sum h₀ ε fun s a ↦
        ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat π' h₀ s a) := by
  intro π _
  change logDesignFirstVarPMF ε (stepOccupancyPair fun π' s a ↦ empOcc d₀ Phat π' h₀ s a) μ π ≤
    logDesignFirstVarPMF ε (stepOccupancyPair fun π' s a ↦ empOcc d₀ Phat π' h₀ s a) μ _
  simp only [logDesignFirstVarPMF_stepOccupancyPair]
  exact le_sum_empOcc_div_optPolicyStep d₀ hd₀ hd₀_sum Phat hP hP_sum h₀ ε _ π

/-- `optPolicyStep` globally maximizes the step-`h₀` `logDesignRatioPMF`. -/
theorem optPolicyStep_isMaxOn_ratio [DecidableEq S] [DecidableEq A] [Nonempty A] (d₀ : S → ℝ)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1) (Phat : Fin H → S → A → S → ℝ)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (h₀ : Fin H) (ε : ℝ) (μ : PMF (Fin H → S → A)) :
    IsMaxOn (logDesignRatioPMF ε (stepOccupancyPair fun π s a ↦ empOcc d₀ Phat π h₀ s a) μ)
      Set.univ (optPolicyStep Phat hP hP_sum h₀ ε fun s a ↦
        ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat π' h₀ s a) := by
  rw [logDesignRatioPMF_def, isMaxOn_logDesignRatio_iff_isMaxOn_logDesignFirstVar]
  simpa only [logDesignFirstVarPMF_def] using
    optPolicyStep_isMaxOn_firstVar d₀ hd₀ hd₀_sum Phat hP hP_sum h₀ ε μ

/-- Prefix-locality of `optPolicyStep`: `optPolicyStep Phat hP hP_sum h₀ ε meanDStep` depends only
on `Phat k` for `k.val < h₀.val`. -/
theorem optPolicyStep_congr_lt [Nonempty A] {Phat₁ Phat₂ : Fin H → S → A → S → ℝ}
    {hP₁ : ∀ h s a s', 0 ≤ Phat₁ h s a s'} {hP_sum₁ : ∀ h s a, ∑ s' : S, Phat₁ h s a s' ≤ 1}
    {hP₂ : ∀ h s a s', 0 ≤ Phat₂ h s a s'} {hP_sum₂ : ∀ h s a, ∑ s' : S, Phat₂ h s a s' ≤ 1}
    {h₀ : Fin H} (ε : ℝ) (meanDStep : S → A → ℝ)
    (hcongr : ∀ k : Fin H, k.val < h₀.val → Phat₁ k = Phat₂ k) :
    optPolicyStep Phat₁ hP₁ hP_sum₁ h₀ ε meanDStep =
      optPolicyStep Phat₂ hP₂ hP_sum₂ h₀ ε meanDStep := by
  rw [optPolicyStep_def, optPolicyStep_def, augKernelStep_congr_lt hcongr]

end ValueAndOptimality

/-! ### 4. Near-optimality of `algSubroutineBehavior` and `algSubroutineStep` -/

section SubroutineConnection

/-- Full-horizon Frank–Wolfe behavior-policy subroutine (`alg:sub2`) invoking the DP oracle
`optPolicyFull` directly. -/
def algSubroutineBehaviorDP {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (d₀ : S → ℝ)
    (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) : PMF (Fin H → S → A) :=
  algSubroutineBehaviorWith K H
    (fun μ ↦ optPolicyFull Phat hP hP_sum (1 / ((K : ℝ) * (H : ℝ))) fun h s a ↦
      ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat π' h s a)
    (fun h π' s a ↦ empOcc d₀ Phat π' h s a)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.algSubroutineBehaviorDP`. -/
theorem algSubroutineBehaviorDP_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (d₀ : S → ℝ)
    (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) :
    algSubroutineBehaviorDP K d₀ Phat hP hP_sum =
      algSubroutineBehaviorWith K H
        (fun μ ↦ optPolicyFull Phat hP hP_sum (1 / ((K : ℝ) * (H : ℝ))) fun h s a ↦
          ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat π' h s a)
        (fun h π' s a ↦ empOcc d₀ Phat π' h s a) := by rfl

/-- Step-wise Frank–Wolfe exploration subroutine (`alg:sub1`) invoking the DP oracle
`optPolicyStep` directly. -/
def algSubroutineStepDP {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (d₀ : S → ℝ)
    (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) : PMF (Fin H → S → A) :=
  algSubroutineStepWith K H
    (fun μ ↦ optPolicyStep Phat hP hP_sum h₀ (1 / ((K : ℝ) * (H : ℝ))) fun s a ↦
      ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat π' h₀ s a)
    (fun π' s a ↦ empOcc d₀ Phat π' h₀ s a)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.algSubroutineStepDP`. -/
theorem algSubroutineStepDP_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (d₀ : S → ℝ)
    (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) :
    algSubroutineStepDP K d₀ Phat hP hP_sum h₀ =
      algSubroutineStepWith K H
        (fun μ ↦ optPolicyStep Phat hP hP_sum h₀ (1 / ((K : ℝ) * (H : ℝ))) fun s a ↦
          ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat π' h₀ s a)
        (fun π' s a ↦ empOcc d₀ Phat π' h₀ s a) := by rfl

/-- Prefix-locality of `algSubroutineStepDP`: depends only on `Phat k` for `k.val < h₀.val`. -/
theorem algSubroutineStepDP_congr_lt {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (d₀ : S → ℝ)
    {Phat₁ Phat₂ : Fin H → S → A → S → ℝ}
    {hP₁ : ∀ h s a s', 0 ≤ Phat₁ h s a s'} {hP_sum₁ : ∀ h s a, ∑ s' : S, Phat₁ h s a s' ≤ 1}
    {hP₂ : ∀ h s a s', 0 ≤ Phat₂ h s a s'} {hP_sum₂ : ∀ h s a, ∑ s' : S, Phat₂ h s a s' ≤ 1}
    {h₀ : Fin H} (hcongr : ∀ k : Fin H, k.val < h₀.val → Phat₁ k = Phat₂ k) :
    algSubroutineStepDP K d₀ Phat₁ hP₁ hP_sum₁ h₀ =
      algSubroutineStepDP K d₀ Phat₂ hP₂ hP_sum₂ h₀ := by
  have hemp_pt : ∀ π' : Fin H → S → A, empOcc d₀ Phat₁ π' h₀ = empOcc d₀ Phat₂ π' h₀ :=
    fun π' ↦ empOcc_congr_le hcongr
  have hemp : (fun π' s a ↦ empOcc d₀ Phat₁ π' h₀ s a) =
      (fun π' s a ↦ empOcc d₀ Phat₂ π' h₀ s a) := funext fun π' ↦ hemp_pt π'
  have hgreedy : (fun μ : PMF (Fin H → S → A) ↦
      optPolicyStep Phat₁ hP₁ hP_sum₁ h₀ (1 / ((K : ℝ) * (H : ℝ))) fun s a ↦
        ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat₁ π' h₀ s a) =
      (fun μ : PMF (Fin H → S → A) ↦
      optPolicyStep Phat₂ hP₂ hP_sum₂ h₀ (1 / ((K : ℝ) * (H : ℝ))) fun s a ↦
        ∑ π' : Fin H → S → A, (μ π').toReal * empOcc d₀ Phat₂ π' h₀ s a) := by
    funext μ
    simp_rw [hemp_pt]
    exact optPolicyStep_congr_lt _ _ hcongr
  rw [algSubroutineStepDP_def, algSubroutineStepDP_def, hgreedy, hemp]

variable {K H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
  [Nonempty S] [Nonempty A]

/-- Full-horizon Frank–Wolfe near-optimality bound for `algSubroutineBehaviorDP`. -/
theorem algSubroutineBehaviorDP_empOcc_ratio_le (hK : 1 ≤ K) (hH : 1 ≤ H)
    {d₀ : S → ℝ} (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    {Phat : Fin H → S → A → S → ℝ} (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (π : Fin H → S → A) :
    let dHat : Fin H → (Fin H → S → A) → S → A → ℝ := fun h π' s a ↦ empOcc d₀ Phat π' h s a
    let μb : PMF (Fin H → S → A) := algSubroutineBehaviorDP K d₀ Phat hP hP_sum
    (∑ h : Fin H, ∑ s : S, ∑ a : A, dHat h π s a /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μb π').toReal * dHat h π' s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ∧
      (∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHat h π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μb π').toReal * dHat h π' s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hgreedy : ∀ π' : Fin H → S → A,
      logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ)))
          (mdpOccupancyTriple fun h π' s a ↦ empOcc d₀ Phat π' h s a)
          (algSubroutineBehaviorDP K d₀ Phat hP hP_sum).toProbDist π' ≤
        logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ)))
          (mdpOccupancyTriple fun h π' s a ↦ empOcc d₀ Phat π' h s a)
          (algSubroutineBehaviorDP K d₀ Phat hP hP_sum).toProbDist
          (optPolicyFull Phat hP hP_sum (1 / ((K : ℝ) * (H : ℝ))) fun h s a ↦
            ∑ π'' : Fin H → S → A,
              ((algSubroutineBehaviorDP K d₀ Phat hP hP_sum) π'').toReal *
                empOcc d₀ Phat π'' h s a) := fun π' ↦ by
    simp only [← logDesignFirstVarPMF_def]
    exact optPolicyFull_isMaxOn_firstVar d₀ hd₀ hd₀_sum Phat hP hP_sum _ _ (Set.mem_univ π')
  exact ⟨algSubroutineBehaviorWith_firstVar_le _ hK hH
      (fun h π' s a ↦ empOcc_nonneg π' hd₀ hP h s a)
      (fun h π' ↦ sum_empOcc_le_one π' hd₀ hd₀_sum hP hP_sum h) hgreedy π,
    algSubroutineBehaviorWith_ratio_le _ hK hH
      (fun h π' s a ↦ empOcc_nonneg π' hd₀ hP h s a)
      (fun h π' ↦ sum_empOcc_le_one π' hd₀ hd₀_sum hP hP_sum h) hgreedy π⟩

/-- Step-wise Frank–Wolfe near-optimality bound for `algSubroutineStepDP`. -/
theorem algSubroutineStepDP_empOcc_ratio_le (hK : 1 ≤ K) (hH : 1 ≤ H)
    {d₀ : S → ℝ} (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    {Phat : Fin H → S → A → S → ℝ} (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) (π : Fin H → S → A) :
    let dHatStep : (Fin H → S → A) → S → A → ℝ := fun π' s a ↦ empOcc d₀ Phat π' h₀ s a
    let μh : PMF (Fin H → S → A) := algSubroutineStepDP K d₀ Phat hP hP_sum h₀
    (∑ s : S, ∑ a : A, dHatStep π s a /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μh π').toReal * dHatStep π' s a)) ≤
        2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ∧
      (∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHatStep π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μh π').toReal * dHatStep π' s a)) ≤
        2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hgreedy : ∀ π' : Fin H → S → A,
      logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ)))
          (stepOccupancyPair fun π' s a ↦ empOcc d₀ Phat π' h₀ s a)
          (algSubroutineStepDP K d₀ Phat hP hP_sum h₀).toProbDist π' ≤
        logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ)))
          (stepOccupancyPair fun π' s a ↦ empOcc d₀ Phat π' h₀ s a)
          (algSubroutineStepDP K d₀ Phat hP hP_sum h₀).toProbDist
          (optPolicyStep Phat hP hP_sum h₀ (1 / ((K : ℝ) * (H : ℝ))) fun s a ↦
            ∑ π'' : Fin H → S → A,
              ((algSubroutineStepDP K d₀ Phat hP hP_sum h₀) π'').toReal *
                empOcc d₀ Phat π'' h₀ s a) := fun π' ↦ by
    simp only [← logDesignFirstVarPMF_def]
    exact optPolicyStep_isMaxOn_firstVar d₀ hd₀ hd₀_sum Phat hP hP_sum h₀ _ _ (Set.mem_univ π')
  exact ⟨algSubroutineStepWith_firstVar_le _ hK hH
      (fun π' s a ↦ empOcc_nonneg π' hd₀ hP h₀ s a)
      (fun π' ↦ sum_empOcc_le_one π' hd₀ hd₀_sum hP hP_sum h₀) hgreedy π,
    algSubroutineStepWith_ratio_le _ hK hH
      (fun π' s a ↦ empOcc_nonneg π' hd₀ hP h₀ s a)
      (fun π' ↦ sum_empOcc_le_one π' hd₀ hd₀_sum hP hP_sum h₀) hgreedy π⟩

/-- Full-horizon Frank–Wolfe near-optimality bound. -/
theorem algSubroutineBehavior_empOcc_ratio_le (hK : 1 ≤ K) (hH : 1 ≤ H)
    {d₀ : S → ℝ} (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    {Phat : Fin H → S → A → S → ℝ} (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (π : Fin H → S → A) :
    let dHat : Fin H → (Fin H → S → A) → S → A → ℝ := fun h π' s a ↦ empOcc d₀ Phat π' h s a
    let μb : PMF (Fin H → S → A) := algSubroutineBehavior K H dHat
    (∑ h : Fin H, ∑ s : S, ∑ a : A, dHat h π s a /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μb π').toReal * dHat h π' s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ∧
      (∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHat h π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μb π').toReal * dHat h π' s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
  ⟨algSubroutineBehavior_firstVar_le hK hH (fun h π' s a ↦ empOcc_nonneg π' hd₀ hP h s a)
      (fun h π' ↦ sum_empOcc_le_one π' hd₀ hd₀_sum hP hP_sum h) π,
    algSubroutineBehavior_ratio_le hK hH (fun h π' s a ↦ empOcc_nonneg π' hd₀ hP h s a)
      (fun h π' ↦ sum_empOcc_le_one π' hd₀ hd₀_sum hP hP_sum h) π⟩

/-- DP-policy version of `algSubroutineBehavior_empOcc_ratio_le`. -/
theorem algSubroutineBehavior_empOcc_optPolicyFull_le (hK : 1 ≤ K) (hH : 1 ≤ H)
    {d₀ : S → ℝ} (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    {Phat : Fin H → S → A → S → ℝ} (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (π : Fin H → S → A) :
    let dHat : Fin H → (Fin H → S → A) → S → A → ℝ := fun h π' s a ↦ empOcc d₀ Phat π' h s a
    let μb : PMF (Fin H → S → A) := algSubroutineBehavior K H dHat
    let ε : ℝ := 1 / ((K : ℝ) * (H : ℝ))
    let meanDb : Fin H → S → A → ℝ :=
      fun h s a ↦ ∑ π' : Fin H → S → A, (μb π').toReal * dHat h π' s a
    let πDP : Fin H → S → A := optPolicyFull Phat hP hP_sum ε meanDb
    (∑ h : Fin H, ∑ s : S, ∑ a : A, dHat h π s a / (ε + meanDb h s a)) ≤
        (∑ h : Fin H, ∑ s : S, ∑ a : A, dHat h πDP s a / (ε + meanDb h s a)) ∧
      (∑ h : Fin H, ∑ s : S, ∑ a : A, dHat h πDP s a / (ε + meanDb h s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ∧
      (∑ h : Fin H, ∑ s : S, ∑ a : A, (ε + dHat h πDP s a) / (ε + meanDb h s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  dsimp only
  refine ⟨le_sum_empOcc_div_optPolicyFull d₀ hd₀ hd₀_sum Phat hP hP_sum _ _ π, ?_⟩
  exact algSubroutineBehavior_empOcc_ratio_le hK hH hd₀ hd₀_sum hP hP_sum _

/-- Step-wise Frank–Wolfe near-optimality bound. -/
theorem algSubroutineStep_empOcc_ratio_le (hK : 1 ≤ K) (hH : 1 ≤ H)
    {d₀ : S → ℝ} (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    {Phat : Fin H → S → A → S → ℝ} (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) (π : Fin H → S → A) :
    let dHatStep : (Fin H → S → A) → S → A → ℝ := fun π' s a ↦ empOcc d₀ Phat π' h₀ s a
    let μh : PMF (Fin H → S → A) := algSubroutineStep K H dHatStep
    (∑ s : S, ∑ a : A, dHatStep π s a /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μh π').toReal * dHatStep π' s a)) ≤
        2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ∧
      (∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHatStep π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + ∑ π' : Fin H → S → A, (μh π').toReal * dHatStep π' s a)) ≤
        2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
  ⟨algSubroutineStep_firstVar_le hK hH (fun π' s a ↦ empOcc_nonneg π' hd₀ hP h₀ s a)
      (fun π' ↦ sum_empOcc_le_one π' hd₀ hd₀_sum hP hP_sum h₀) π,
    algSubroutineStep_ratio_le hK hH (fun π' s a ↦ empOcc_nonneg π' hd₀ hP h₀ s a)
      (fun π' ↦ sum_empOcc_le_one π' hd₀ hd₀_sum hP hP_sum h₀) π⟩

/-- DP-policy version of `algSubroutineStep_empOcc_ratio_le`. -/
theorem algSubroutineStep_empOcc_optPolicyStep_le (hK : 1 ≤ K) (hH : 1 ≤ H)
    {d₀ : S → ℝ} (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    {Phat : Fin H → S → A → S → ℝ} (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (h₀ : Fin H) (π : Fin H → S → A) :
    let dHatStep : (Fin H → S → A) → S → A → ℝ := fun π' s a ↦ empOcc d₀ Phat π' h₀ s a
    let μh : PMF (Fin H → S → A) := algSubroutineStep K H dHatStep
    let ε : ℝ := 1 / ((K : ℝ) * (H : ℝ))
    let meanDh : S → A → ℝ := fun s a ↦ ∑ π' : Fin H → S → A, (μh π').toReal * dHatStep π' s a
    let πDP : Fin H → S → A := optPolicyStep Phat hP hP_sum h₀ ε meanDh
    (∑ s : S, ∑ a : A, dHatStep π s a / (ε + meanDh s a)) ≤
        (∑ s : S, ∑ a : A, dHatStep πDP s a / (ε + meanDh s a)) ∧
      (∑ s : S, ∑ a : A, dHatStep πDP s a / (ε + meanDh s a)) ≤
        2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ∧
      (∑ s : S, ∑ a : A, (ε + dHatStep πDP s a) / (ε + meanDh s a)) ≤
        2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  dsimp only
  refine ⟨le_sum_empOcc_div_optPolicyStep d₀ hd₀ hd₀_sum Phat hP hP_sum h₀ _ _ π, ?_⟩
  exact algSubroutineStep_empOcc_ratio_le hK hH hd₀ hd₀_sum hP hP_sum h₀ _

end SubroutineConnection

/-! ### 5. Non-vacuity witness on `Fin 2` -/

section NonVacuityWitness

/-- Non-vacuity witness on `S = Fin 2`, `A = Fin 2`, `H = 2` with strictly substochastic `d₀` and
`Phat` assigning strictly positive probability to `none`. -/
theorem exists_nontrivial_augMDP_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : DecidableEq S) (_ : DecidableEq A)
      (_ : Nontrivial S) (_ : Nontrivial A) (K H : ℕ) (_ : 1 ≤ K) (_ : 1 ≤ H)
      (d₀ : S → ℝ) (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
      (Phat : Fin H → S → A → S → ℝ) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
      (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1) (π : Fin H → S → A) (a₀ : A) (h₀ : Fin H),
      0 < (augInitPMF d₀ hd₀ hd₀_sum none).toReal ∧
        (∀ h s a, 0 < (augKernelFull Phat hP hP_sum h (some s) a none).toReal) ∧
        (∀ h s a, detOcc (augKernelFull Phat hP hP_sum) (augInitPMF d₀ hd₀ hd₀_sum)
          (extendPolicy π a₀) h (some s) a = empOcc d₀ Phat π h s a) ∧
        (∀ s a, detOcc (augKernelStep Phat hP hP_sum h₀) (augInitPMF d₀ hd₀ hd₀_sum)
          (extendPolicy π a₀) h₀ (some s) a = empOcc d₀ Phat π h₀ s a) := by
  let d₀ : Fin 2 → ℝ := fun s ↦ if s = 0 then (1 / 2 : ℝ) else 1 / 4
  have hd₀ : ∀ s : Fin 2, 0 ≤ d₀ s := fun s ↦ by dsimp [d₀]; split_ifs <;> norm_num
  have hd₀_sum : ∑ s : Fin 2, d₀ s ≤ 1 := by simp only [Fin.sum_univ_two, d₀]; norm_num
  let Phat : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ s a s' ↦
    if s = s' then (1 / 2 : ℝ) else if a = 0 then (1 / 4 : ℝ) else 0
  have hP : ∀ (h : Fin 2) (s a s' : Fin 2), 0 ≤ Phat h s a s' := fun _ s a s' ↦ by
    dsimp [Phat]; split_ifs <;> norm_num
  have hP_sum : ∀ (h : Fin 2) (s a : Fin 2), ∑ s' : Fin 2, Phat h s a s' ≤ 1 := fun _ s a ↦ by
    fin_cases s <;> fin_cases a <;> simp only [Fin.sum_univ_two, Phat] <;> norm_num
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 4, 2, by decide, by decide, d₀, hd₀, hd₀_sum, Phat, hP, hP_sum,
    fun _ s ↦ s, 0, ⟨1, by decide⟩, ?_, ?_, ?_, ?_⟩
  · rw [toReal_augInitPMF_none]; simp only [Fin.sum_univ_two, d₀]; norm_num
  · intro _ s a; rw [augKernelFull_some, toReal_augInitPMF_none]
    fin_cases s <;> fin_cases a <;> simp only [Fin.sum_univ_two, Phat] <;> norm_num
  · intro h s a; exact detOcc_augKernelFull_some d₀ hd₀ hd₀_sum Phat hP hP_sum _ 0 h s a
  · intro s a
    simpa [restrictPolicy_extendPolicy] using
      detOcc_augKernelStep_some d₀ hd₀ hd₀_sum Phat hP hP_sum ⟨1, by decide⟩
        (extendPolicy (fun _ s ↦ s) 0) s a

end NonVacuityWitness

end Papers.arxiv_2304_07278
