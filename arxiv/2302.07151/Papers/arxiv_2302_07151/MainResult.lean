module
/- Source paper attribution (adapted work): Authors: K. G. Bakshi, S. Sinha.
Title: "On Zero-Sum Two Person Perfect Information Stochastic Games", arXiv:2302.07151 (v1),
https://arxiv.org/abs/2302.07151v1. Copyright © 2023 K. G. Bakshi, S. Sinha. License: Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode; Section 5 disclaimer of
warranties, provided "as is" without warranties of any kind). Adaptation notice: AI-generated
Lean 4 formalization adapted and modified from the source preprint; no endorsement is implied. -/

public import Papers.arxiv_2302_07151.Preliminaries
public import PaperLib.Probability.MarkovGame.Blackwell

import Mathlib.Topology.Algebra.Polynomial

/-!
# Main Result & Policy-Improvement Algorithm for Undiscounted PISGs

Formalization of Sections 3 and 4 of K. G. Bakshi and S. Sinha, *"On Zero-Sum Two Person Perfect
Information Stochastic Games"*, `arXiv:2302.07151v1`:

1. **Discounted perfect-information Bellman operator & fixed-discount pure saddle points**:
   `pisgDiscountedBellmanOp`, `contractingWith_pisgDiscountedBellmanOp`, and
   `exists_pure_discountedSaddle_pisg`.
2. **Vanishing-discount Blackwell asymptotics & mutual Blackwell best responses**:
   `exists_mutualBlackwellBestResponse_of_isPerfectInfoSG`.
3. **Existence of optimal pure stationary strategies & value vector (Theorem 2, )**:
   `isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg`,
   `exists_pureStationary_optimal_and_value_pisg`, and
   `exists_pureSemiStationary_saddle_pisg`.
4. **Best-response policy-improvement algorithm (Section 4)**:
   `pisgPolicyImprovementOrbit`, `isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit`,
   `isBlackwellBestResponseOrbit_terminates_of_raghavanSyed`,
   `pisgPolicyImprovement_terminates_of_raghavanSyed`,
   `isBlackwellBestResponseOrbit_terminates_of_subsingleton_right`,
   `isBlackwellBestResponseOrbit_terminates_of_subsingleton_left`,
   `pisgPolicyImprovement_terminates_of_subsingleton_right`, and
   `pisgPolicyImprovement_terminates_of_subsingleton_left`.

## Main declarations

* `Papers.arxiv_2302_07151.pisgDiscountedBellmanOp`,
  `Papers.arxiv_2302_07151.contractingWith_pisgDiscountedBellmanOp`,
  `Papers.arxiv_2302_07151.exists_pure_discountedSaddle_pisg`,
  `Papers.arxiv_2302_07151.exists_mutualBlackwellBestResponse_of_isPerfectInfoSG`.
* `Papers.arxiv_2302_07151.isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg`,
  `Papers.arxiv_2302_07151.exists_pureStationary_optimal_and_value_pisg`,
  `Papers.arxiv_2302_07151.exists_pureSemiStationary_saddle_pisg`.
* `Papers.arxiv_2302_07151.pisgPolicyImprovementOrbit`,
  `Papers.arxiv_2302_07151.isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit`,
  `Papers.arxiv_2302_07151.isBlackwellBestResponseOrbit_terminates_of_raghavanSyed`,
  `Papers.arxiv_2302_07151.pisgPolicyImprovement_terminates_of_raghavanSyed`,
  `Papers.arxiv_2302_07151.isBlackwellBestResponseOrbit_terminates_of_subsingleton_right`,
  `Papers.arxiv_2302_07151.isBlackwellBestResponseOrbit_terminates_of_subsingleton_left`,
  `Papers.arxiv_2302_07151.pisgPolicyImprovement_terminates_of_subsingleton_right`,
  `Papers.arxiv_2302_07151.pisgPolicyImprovement_terminates_of_subsingleton_left`.

## Source correspondence

* Section 3, Theorem 2 of `arXiv:2302.07151v1`:
  `exists_pureStationary_optimal_and_value_pisg` (via discounted perfect-information saddle
  points `exists_pure_discountedSaddle_pisg`, vanishing-discount Blackwell limits
  `exists_mutualBlackwellBestResponse_of_isPerfectInfoSG`, and multichain modified-bias
  verification `isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg`), together with
  pure semi-stationary saddle-point existence `exists_pureSemiStationary_saddle_pisg`.
* Section 4 of `arXiv:2302.07151v1`: alternating Blackwell best-response policy-improvement
  algorithm (`pisgPolicyImprovementOrbit`,
  `isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit`), conditional finite-step termination
  under Raghavan–Syed Conjecture 8.1 (`isBlackwellBestResponseOrbit_terminates_of_raghavanSyed`,
  `pisgPolicyImprovement_terminates_of_raghavanSyed`), and unconditional single-controller
  termination (`isBlackwellBestResponseOrbit_terminates_of_subsingleton_right`,
  `isBlackwellBestResponseOrbit_terminates_of_subsingleton_left`,
  `pisgPolicyImprovement_terminates_of_subsingleton_right`,
  `pisgPolicyImprovement_terminates_of_subsingleton_left`).

## Formalization notes

See `Papers/arxiv_2302_07151/README.md` (`## Formalization Notes`, noting Section 3 remarks on
Lemma 3.1 hypotheses and Section 4 conditional reliance on Raghavan–Syed Conjecture 8.1).
-/

public section

namespace Papers.arxiv_2302_07151

open Filter Finset Function MeasureTheory Matrix ProbabilityTheory Polynomial
open scoped BigOperators ENNReal Topology

/-! ### 1. Discounted perfect-information Bellman contraction and pure saddle points -/

section DiscountedPISGBellman

universe u
variable {S : Type u} [Fintype S] {A B : S → Type u}
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
  [∀ s, Fintype (B s)] [∀ s, Nonempty (B s)]

/-- Normalized `γ`-discounted Shapley Bellman minimax operator for a finite two-player zero-sum
stochastic game. -/
@[expose] noncomputable def pisgDiscountedBellmanOp (q : ∀ s, A s → B s → S → ℝ)
    (r : ∀ s, A s → B s → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : A s ↦
    Finset.univ.inf' Finset.univ_nonempty fun b : B s ↦
      (1 - γ) * r s a b + γ * ∑ s', q s a b s' * v s'

lemma pisgDiscountedBellmanOp_def (q : ∀ s, A s → B s → S → ℝ)
    (r : ∀ s, A s → B s → ℝ) (γ : ℝ) (v : S → ℝ) :
    pisgDiscountedBellmanOp q r γ v = fun s ↦
      Finset.univ.sup' Finset.univ_nonempty fun a : A s ↦
        Finset.univ.inf' Finset.univ_nonempty fun b : B s ↦
          (1 - γ) * r s a b + γ * ∑ s', q s a b s' * v s' := rfl

@[simp, grind =]
lemma pisgDiscountedBellmanOp_apply (q : ∀ s, A s → B s → S → ℝ)
    (r : ∀ s, A s → B s → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    pisgDiscountedBellmanOp q r γ v s =
      Finset.univ.sup' Finset.univ_nonempty fun a : A s ↦
        Finset.univ.inf' Finset.univ_nonempty fun b : B s ↦
          (1 - γ) * r s a b + γ * ∑ s', q s a b s' * v s' := rfl

private lemma abs_inf'_sub_inf'_le {ι : Type u} [Fintype ι] [Nonempty ι]
    (f g : ι → ℝ) {C : ℝ} (h : ∀ i, |f i - g i| ≤ C) :
    |Finset.univ.inf' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty g| ≤ C := by
  have hle : ∀ u v : ι → ℝ, (∀ i, u i - v i ≤ C) →
      Finset.univ.inf' Finset.univ_nonempty u - Finset.univ.inf' Finset.univ_nonempty v ≤ C := by
    intro u v huv
    suffices Finset.univ.inf' Finset.univ_nonempty u - C ≤
        Finset.univ.inf' Finset.univ_nonempty v by linarith
    refine (Finset.le_inf'_iff Finset.univ_nonempty v).mpr fun i _ ↦ ?_
    have h1 : Finset.univ.inf' Finset.univ_nonempty u ≤ u i :=
      Finset.inf'_le (s := Finset.univ) (f := u) (Finset.mem_univ i)
    linarith [huv i]
  rw [abs_sub_le_iff]
  exact ⟨hle f g fun i ↦ (abs_sub_le_iff.mp (h i)).1,
    hle g f fun i ↦ (abs_sub_le_iff.mp (h i)).2⟩

private lemma abs_sup'_sub_sup'_le {ι : Type u} [Fintype ι] [Nonempty ι]
    (f g : ι → ℝ) {C : ℝ} (h : ∀ i, |f i - g i| ≤ C) :
    |Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.sup' Finset.univ_nonempty g| ≤ C := by
  have hle : ∀ u v : ι → ℝ, (∀ i, u i - v i ≤ C) →
      Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.sup' Finset.univ_nonempty v ≤ C := by
    intro u v huv
    suffices Finset.univ.sup' Finset.univ_nonempty u ≤
        Finset.univ.sup' Finset.univ_nonempty v + C by linarith
    refine (Finset.sup'_le_iff Finset.univ_nonempty u).mpr fun i _ ↦ ?_
    have h1 : v i ≤ Finset.univ.sup' Finset.univ_nonempty v :=
      Finset.le_sup' (s := Finset.univ) (f := v) (Finset.mem_univ i)
    linarith [huv i]
  rw [abs_sub_le_iff]
  exact ⟨hle f g fun i ↦ (abs_sub_le_iff.mp (h i)).1,
    hle g f fun i ↦ (abs_sub_le_iff.mp (h i)).2⟩

/-- For any non-stopping transition law `q` and discount factor `0 ≤ γ < 1`,
`pisgDiscountedBellmanOp q r γ` is a `γ`-contraction on `(S → ℝ, dist)`. -/
theorem contractingWith_pisgDiscountedBellmanOp {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : NNReal) (pisgDiscountedBellmanOp q r γ) := by
  refine ⟨by exact_mod_cast hγ₁, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun s ↦ ?_
  rw [Real.dist_eq, pisgDiscountedBellmanOp_apply, pisgDiscountedBellmanOp_apply]
  refine abs_sup'_sub_sup'_le _ _ fun a ↦ abs_inf'_sub_inf'_le _ _ fun b ↦ ?_
  have hdiff : ((1 - γ) * r s a b + γ * ∑ s', q s a b s' * v₁ s') -
      ((1 - γ) * r s a b + γ * ∑ s', q s a b s' * v₂ s') =
      γ * ∑ s', q s a b s' * (v₁ s' - v₂ s') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hγ₀
  calc
    ∑ s' : S, |q s a b s' * (v₁ s' - v₂ s')|
        = ∑ s' : S, q s a b s' * dist (v₁ s') (v₂ s') := by
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hq.nonneg s a b s'), Real.dist_eq]
    _ ≤ ∑ s' : S, q s a b s' * dist v₁ v₂ :=
      Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (dist_le_pi_dist v₁ v₂ s') (hq.nonneg s a b s')
    _ = dist v₁ v₂ := by rw [← Finset.sum_mul, hq.sum_eq_one s a b, one_mul]

private lemma exists_pisg_stage_saddle_point (q : ∀ s, A s → B s → S → ℝ)
    (r : ∀ s, A s → B s → ℝ) (γ : ℝ) (v : S → ℝ) (hpi : IsPerfectInfoSG A B) (s : S) :
    ∃ (aStar : A s) (bStar : B s),
      (∀ a : A s, (1 - γ) * r s a bStar + γ * ∑ s', q s a bStar s' * v s' ≤
        pisgDiscountedBellmanOp q r γ v s) ∧
      (∀ b : B s, pisgDiscountedBellmanOp q r γ v s ≤
        (1 - γ) * r s aStar b + γ * ∑ s', q s aStar b s' * v s') ∧
      (1 - γ) * r s aStar bStar + γ * ∑ s', q s aStar bStar s' * v s' =
        pisgDiscountedBellmanOp q r γ v s := by
  let F : A s → B s → ℝ := fun a b ↦ (1 - γ) * r s a b + γ * ∑ s', q s a b s' * v s'
  rcases isPerfectInfoSG_iff_subsingleton.mp hpi s with hBs | hAs
  · let b₀ : B s := Classical.arbitrary (B s)
    have hinf_eq : ∀ a : A s, Finset.univ.inf' Finset.univ_nonempty (F a) = F a b₀ := fun a ↦
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ b₀))
        ((Finset.le_inf'_iff Finset.univ_nonempty (F a)).mpr fun b _ ↦ by
          rw [Subsingleton.elim b b₀])
    obtain ⟨aStar, _, haMax⟩ :=
      Finset.exists_max_image Finset.univ (fun a ↦ F a b₀) Finset.univ_nonempty
    have hop_eq : pisgDiscountedBellmanOp q r γ v s = F aStar b₀ := by
      rw [pisgDiscountedBellmanOp_apply]
      have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun a : A s ↦
          Finset.univ.inf' Finset.univ_nonempty (F a)) =
          Finset.univ.sup' Finset.univ_nonempty fun a : A s ↦ F a b₀ := by
        refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) (Finset.sup'_le _ _ fun a _ ↦ ?_)
        · rw [hinf_eq a]; exact Finset.le_sup' (f := fun a' ↦ F a' b₀) (Finset.mem_univ a)
        · exact (hinf_eq a).symm.trans_le
            (Finset.le_sup' (f := fun a' ↦ Finset.univ.inf' Finset.univ_nonempty (F a'))
              (Finset.mem_univ a))
      rw [hsup_eq]
      exact le_antisymm (Finset.sup'_le _ _ fun a _ ↦ haMax a (Finset.mem_univ a))
        (Finset.le_sup' (f := fun a ↦ F a b₀) (Finset.mem_univ aStar))
    exact ⟨aStar, b₀, fun a ↦ hop_eq ▸ haMax a (Finset.mem_univ a),
      fun b ↦ by rw [hop_eq, Subsingleton.elim b b₀], hop_eq.symm⟩
  · let a₀ : A s := Classical.arbitrary (A s)
    obtain ⟨bStar, _, hbMin⟩ :=
      Finset.exists_min_image Finset.univ (fun b ↦ F a₀ b) Finset.univ_nonempty
    have hop_eq : pisgDiscountedBellmanOp q r γ v s = F a₀ bStar := by
      rw [pisgDiscountedBellmanOp_apply]
      have hcomm : (Finset.univ.sup' Finset.univ_nonempty fun a : A s ↦
          Finset.univ.inf' Finset.univ_nonempty fun b : B s ↦ F a b) =
          Finset.univ.inf' Finset.univ_nonempty fun b : B s ↦ F a₀ b := by
        refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_)
          (Finset.le_sup' (f := fun a' ↦ Finset.univ.inf' Finset.univ_nonempty (F a'))
            (Finset.mem_univ a₀))
        have ha_eq : (fun b : B s ↦ F a b) = fun b : B s ↦ F a₀ b := by
          ext b; rw [Subsingleton.elim a a₀]
        rw [ha_eq]
      rw [hcomm]
      exact le_antisymm (Finset.inf'_le (f := fun b ↦ F a₀ b) (Finset.mem_univ bStar))
        ((Finset.le_inf'_iff Finset.univ_nonempty (F a₀)).mpr fun b _ ↦ hbMin b (Finset.mem_univ b))
    exact ⟨a₀, bStar, fun a ↦ by rw [hop_eq, Subsingleton.elim a a₀],
      fun b ↦ hop_eq ▸ hbMin b (Finset.mem_univ b), hop_eq.symm⟩

/-- **Fixed-Discount Pure Saddle-Point Theorem**: for any finite non-stopping PISG `(q, r)` and
discount factor `0 ≤ γ < 1`, there exist deterministic pure stationary rules `(f_γ, g_γ)` forming
a `γ`-discounted saddle point over all stationary strategies. -/
theorem exists_pure_discountedSaddle_pisg {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (hpi : IsPerfectInfoSG A B)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ (f : ∀ s, A s) (g : ∀ s, B s),
      (∀ f', IsStateDepPolicy f' → ∀ s,
        stateDepDiscountedValue (fun s a ↦ q s a (g s)) (fun s a ↦ r s a (g s)) γ f' s ≤
          stateDepDiscountedValue (fun s a ↦ q s a (g s)) (fun s a ↦ r s a (g s)) γ
            (stateDepPurePolicy f) s) ∧
      (∀ g', IsStateDepPolicy g' → ∀ s,
        stateDepDiscountedValue (fun s b ↦ q s (f s) b) (fun s b ↦ r s (f s) b) γ
            (stateDepPurePolicy g) s ≤
          stateDepDiscountedValue (fun s b ↦ q s (f s) b) (fun s b ↦ r s (f s) b) γ g' s) := by
  classical
  have hcontr := contractingWith_pisgDiscountedBellmanOp hq r hγ₀ hγ₁
  let vStar := hcontr.fixedPoint (pisgDiscountedBellmanOp q r γ)
  have hvStar_fp : pisgDiscountedBellmanOp q r γ vStar = vStar := hcontr.fixedPoint_isFixedPt
  choose f g hfg_max hfg_min hfg_val using fun s ↦ exists_pisg_stage_saddle_point q r γ vStar hpi s
  have hv_eq_fp : ∀ s, (1 - γ) * r s (f s) (g s) + γ * ∑ s', q s (f s) (g s) s' * vStar s' =
      vStar s := fun s ↦ (hfg_val s).trans (congr_fun hvStar_fp s)
  let qA : ∀ s, A s → S → ℝ := fun s a ↦ q s a (g s)
  let rA : ∀ s, A s → ℝ := fun s a ↦ r s a (g s)
  let qB : ∀ s, B s → S → ℝ := fun s b ↦ q s (f s) b
  let rB : ∀ s, B s → ℝ := fun s b ↦ r s (f s) b
  have hqA : IsStateDepMDPKernel qA := fun s a ↦ hq s a (g s)
  have hqB : IsStateDepMDPKernel qB := fun s b ↦ hq s (f s) b
  have hvalA : stateDepDiscountedValue qA rA γ (stateDepPurePolicy f) = vStar := by
    let MA := stateDepMDPMatrix qA (stateDepPurePolicy f)
    have hMA := isStochasticMatrix_stateDepMDPMatrix hqA (isStateDepPolicy_stateDepPurePolicy f)
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_isStochasticMatrix hMA hγ₀ hγ₁)
    have hlin : (1 - γ • MA) *ᵥ vStar = (1 - γ) • stateDepMDPReward rA (stateDepPurePolicy f) := by
      ext s
      have hs : ((1 - γ • MA) *ᵥ vStar) s = vStar s - γ * (MA *ᵥ vStar) s := by
        rw [Matrix.sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hs]
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, MA, stateDepMDPMatrix_pure,
        stateDepMDPReward_pure, qA, rA, Matrix.of_apply]
      linarith [hv_eq_fp s]
    have hcancel : (1 - γ • MA)⁻¹ *ᵥ ((1 - γ) • stateDepMDPReward rA (stateDepPurePolicy f)) =
        (1 - γ) • ((1 - γ • MA)⁻¹ *ᵥ stateDepMDPReward rA (stateDepPurePolicy f)) := by
      rw [mulVec_smul]
    rw [stateDepDiscountedValue_def, ← hcancel, ← hlin, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have hvalB : stateDepDiscountedValue qB rB γ (stateDepPurePolicy g) = vStar := by
    let MB := stateDepMDPMatrix qB (stateDepPurePolicy g)
    have hMB := isStochasticMatrix_stateDepMDPMatrix hqB (isStateDepPolicy_stateDepPurePolicy g)
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_isStochasticMatrix hMB hγ₀ hγ₁)
    have hlin : (1 - γ • MB) *ᵥ vStar = (1 - γ) • stateDepMDPReward rB (stateDepPurePolicy g) := by
      ext s
      have hs : ((1 - γ • MB) *ᵥ vStar) s = vStar s - γ * (MB *ᵥ vStar) s := by
        rw [Matrix.sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hs]
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, MB, stateDepMDPMatrix_pure,
        stateDepMDPReward_pure, qB, rB, Matrix.of_apply]
      linarith [hv_eq_fp s]
    have hcancel : (1 - γ • MB)⁻¹ *ᵥ ((1 - γ) • stateDepMDPReward rB (stateDepPurePolicy g)) =
        (1 - γ) • ((1 - γ • MB)⁻¹ *ᵥ stateDepMDPReward rB (stateDepPurePolicy g)) := by
      rw [mulVec_smul]
    rw [stateDepDiscountedValue_def, ← hcancel, ← hlin, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  refine ⟨f, g, fun f' hf' s ↦ ?_, fun g' hg' s ↦ ?_⟩
  · rw [hvalA]
    have hMf' := isStochasticMatrix_stateDepMDPMatrix hqA hf'
    have hdet' := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_isStochasticMatrix hMf' hγ₀ hγ₁)
    have hineq : ∀ t, ((1 - γ) • stateDepMDPReward rA f') t ≤
        ((1 - γ • stateDepMDPMatrix qA f') *ᵥ vStar) t := fun t ↦ by
      have ht : ((1 - γ • stateDepMDPMatrix qA f') *ᵥ vStar) t =
          vStar t - γ * (stateDepMDPMatrix qA f' *ᵥ vStar) t := by
        rw [Matrix.sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [ht]
      simp only [Pi.smul_apply, smul_eq_mul, stateDepMDPReward_apply, mulVec, dotProduct,
        stateDepMDPMatrix_apply, qA, rA]
      have hsum : (1 - γ) * ∑ a : A t, f' t a * r t a (g t) +
          γ * ∑ s' : S, (∑ a : A t, f' t a * q t a (g t) s') * vStar s' =
          ∑ a : A t, f' t a * ((1 - γ) * r t a (g t) + γ * ∑ s', q t a (g t) s' * vStar s') := by
        have h1 : (1 - γ) * ∑ a : A t, f' t a * r t a (g t) =
            ∑ a : A t, f' t a * ((1 - γ) * r t a (g t)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        have h2 : γ * ∑ s' : S, (∑ a : A t, f' t a * q t a (g t) s') * vStar s' =
            ∑ a : A t, f' t a * (γ * ∑ s' : S, q t a (g t) s' * vStar s') := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      have hbound : ∑ a : A t, f' t a *
          ((1 - γ) * r t a (g t) + γ * ∑ s', q t a (g t) s' * vStar s') ≤ vStar t := by
        calc
          ∑ a : A t, f' t a *
              ((1 - γ) * r t a (g t) + γ * ∑ s', q t a (g t) s' * vStar s')
              ≤ ∑ a : A t, f' t a * vStar t := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ((hf' t).nonneg a)
            exact (hfg_max t a).trans_eq (congr_fun hvStar_fp t)
          _ = vStar t := by rw [← Finset.sum_mul, (hf' t).sum_eq_one, one_mul]
      linarith
    have hmono := one_sub_smul_inv_mulVec_mono hMf' hγ₀ hγ₁ hineq s
    have hvec : (1 - γ • stateDepMDPMatrix qA f')⁻¹ *ᵥ
        ((1 - γ • stateDepMDPMatrix qA f') *ᵥ vStar) = vStar := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet', one_mulVec]
    rw [stateDepDiscountedValue_def]
    have hmono' : ((1 - γ) • ((1 - γ • stateDepMDPMatrix qA f')⁻¹ *ᵥ
        stateDepMDPReward rA f')) s ≤ vStar s := by
      rw [← mulVec_smul]
      exact hmono.trans_eq (congr_fun hvec s)
    exact hmono'
  · rw [hvalB]
    have hMg' := isStochasticMatrix_stateDepMDPMatrix hqB hg'
    have hdet' := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_isStochasticMatrix hMg' hγ₀ hγ₁)
    have hineq : ∀ t, ((1 - γ • stateDepMDPMatrix qB g') *ᵥ vStar) t ≤
        ((1 - γ) • stateDepMDPReward rB g') t := fun t ↦ by
      have ht : ((1 - γ • stateDepMDPMatrix qB g') *ᵥ vStar) t =
          vStar t - γ * (stateDepMDPMatrix qB g' *ᵥ vStar) t := by
        rw [Matrix.sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [ht]
      simp only [Pi.smul_apply, smul_eq_mul, stateDepMDPReward_apply, mulVec, dotProduct,
        stateDepMDPMatrix_apply, qB, rB]
      have hsum : (1 - γ) * ∑ b : B t, g' t b * r t (f t) b +
          γ * ∑ s' : S, (∑ b : B t, g' t b * q t (f t) b s') * vStar s' =
          ∑ b : B t, g' t b * ((1 - γ) * r t (f t) b + γ * ∑ s', q t (f t) b s' * vStar s') := by
        have h1 : (1 - γ) * ∑ b : B t, g' t b * r t (f t) b =
            ∑ b : B t, g' t b * ((1 - γ) * r t (f t) b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
        have h2 : γ * ∑ s' : S, (∑ b : B t, g' t b * q t (f t) b s') * vStar s' =
            ∑ b : B t, g' t b * (γ * ∑ s' : S, q t (f t) b s' * vStar s') := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun s' _ ↦ by ring
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      have hbound : vStar t ≤ ∑ b : B t, g' t b *
          ((1 - γ) * r t (f t) b + γ * ∑ s', q t (f t) b s' * vStar s') := by
        calc
          vStar t = ∑ b : B t, g' t b * vStar t := by
            rw [← Finset.sum_mul, (hg' t).sum_eq_one, one_mul]
          _ ≤ ∑ b : B t, g' t b *
              ((1 - γ) * r t (f t) b + γ * ∑ s', q t (f t) b s' * vStar s') := by
            refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ ((hg' t).nonneg b)
            exact (congr_fun hvStar_fp t).symm.trans_le (hfg_min t b)
      linarith
    have hmono := one_sub_smul_inv_mulVec_mono hMg' hγ₀ hγ₁ hineq s
    have hvec : (1 - γ • stateDepMDPMatrix qB g')⁻¹ *ᵥ
        ((1 - γ • stateDepMDPMatrix qB g') *ᵥ vStar) = vStar := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet', one_mulVec]
    rw [stateDepDiscountedValue_def]
    have hmono' : vStar s ≤ ((1 - γ) • ((1 - γ • stateDepMDPMatrix qB g')⁻¹ *ᵥ
        stateDepMDPReward rB g')) s := by
      rw [← mulVec_smul]
      exact (congr_fun hvec s).symm.trans_le hmono
    exact hmono'

end DiscountedPISGBellman

/-! ### 2. Vanishing-discount Blackwell limit and Main Theorem (Theorem 2) -/

section MainTheorem

universe u
variable {S : Type u} [Fintype S] {A B : S → Type u}
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
  [∀ s, Fintype (B s)] [∀ s, Nonempty (B s)]

private noncomputable def pisgPolyMat [DecidableEq S] (M : Matrix S S ℝ) : Matrix S S ℝ[X] :=
  (1 : Matrix S S ℝ[X]) - M.map fun x ↦ Polynomial.C x * Polynomial.X

private lemma pisgMapMatrix_eval [DecidableEq S] (M : Matrix S S ℝ) (γ : ℝ) :
    ((Polynomial.evalRingHom γ).mapMatrix) (pisgPolyMat M) = 1 - γ • M := by
  rw [pisgPolyMat, map_sub, map_one]; ext s s'
  simp only [Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.smul_apply, smul_eq_mul]
  ring

private lemma pisgEvalDet [DecidableEq S] (M : Matrix S S ℝ) (γ : ℝ) :
    (pisgPolyMat M).det.eval γ = (1 - γ • M).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, pisgMapMatrix_eval]

private lemma pisgEvalDet_pos [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 < (pisgPolyMat M).det.eval γ := by
  have hne : ∀ t ∈ Set.Ico (0 : ℝ) 1, (pisgPolyMat M).det.eval t ≠ 0 := fun t ht ↦ by
    rw [pisgEvalDet]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_isStochasticMatrix hM ht.1 ht.2)).ne_zero
  have h0 : (pisgPolyMat M).det.eval 0 = 1 := by
    rw [pisgEvalDet, zero_smul, sub_zero, Matrix.det_one]
  by_contra hle; push Not at hle
  have hlt : (pisgPolyMat M).det.eval γ < 0 := lt_of_le_of_ne hle (hne γ ⟨hγ₀, hγ₁⟩)
  obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc' hγ₀
    (pisgPolyMat M).det.continuous.continuousOn ⟨hlt.le, by linarith⟩
  exact hne t ⟨ht_mem.1, ht_mem.2.trans_lt hγ₁⟩ ht_zero

private noncomputable def pisgPolyNum [DecidableEq S] (M : Matrix S S ℝ) (u : S → ℝ)
    (s : S) : ℝ[X] :=
  ∑ s', (pisgPolyMat M).adjugate s s' * Polynomial.C (u s')

private lemma pisgDet_mul_inv_mulVec [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (u : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    (pisgPolyMat M).det.eval γ * (((1 - γ • M)⁻¹ *ᵥ u) s) =
      (pisgPolyNum M u s).eval γ := by
  have hdet_unit := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hadj_vec : (1 - γ • M).det • ((1 - γ • M)⁻¹ *ᵥ u) = (1 - γ • M).adjugate *ᵥ u := by
    calc
      (1 - γ • M).det • ((1 - γ • M)⁻¹ *ᵥ u) =
          (1 - γ • M)⁻¹ *ᵥ (((1 - γ • M).det • (1 : Matrix S S ℝ)) *ᵥ u) := by
        rw [Matrix.smul_mulVec, one_mulVec, mulVec_smul]
      _ = (1 - γ • M)⁻¹ *ᵥ (((1 - γ • M) * (1 - γ • M).adjugate) *ᵥ u) := by
        rw [Matrix.mul_adjugate]
      _ = (1 - γ • M).adjugate *ᵥ u := by
        rw [← mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, one_mulVec]
  have hs := congr_fun hadj_vec s
  rw [Pi.smul_apply, smul_eq_mul, ← pisgEvalDet] at hs
  rw [hs, pisgPolyNum, ← Polynomial.coe_evalRingHom, map_sum]
  rw [show (1 - γ • M).adjugate =
      ((Polynomial.evalRingHom γ).mapMatrix) (pisgPolyMat M).adjugate by
    rw [← pisgMapMatrix_eval, RingHom.map_adjugate]]
  simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]

private lemma pisgExists_rootFree_Ico_one (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ γ₁ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ₁ 1, P.eval γ ≠ 0 := by
  classical
  let R : Finset ℝ := insert 0 (P.roots.toFinset.filter (· < 1))
  have hR_ne : R.Nonempty := Finset.insert_nonempty 0 _
  let m := R.max' hR_ne
  have hm0 : 0 ≤ m := Finset.le_max' R 0 (Finset.mem_insert_self 0 _)
  have hm1 : m < 1 := by
    rcases Finset.mem_insert.mp (Finset.max'_mem R hR_ne) with hm_eq | hflt
    · change m = 0 at hm_eq; linarith
    · exact (Finset.mem_filter.mp hflt).2
  refine ⟨(m + 1) / 2, ⟨by linarith, by linarith⟩, fun γ hγ hroot ↦ ?_⟩
  have hmem_R : γ ∈ R := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hroot), hγ.2⟩)
  linarith [Finset.le_max' R γ hmem_R, hγ.1]

private lemma pisgEventually_le_of_infinitely_often [DecidableEq S]
    {M₁ M₂ : Matrix S S ℝ} (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂)
    (r₁ r₂ : S → ℝ) {V₁ V₂ : ℝ → S → ℝ}
    (hV₁ : ∀ γ, V₁ γ = (1 - γ) • ((1 - γ • M₁)⁻¹ *ᵥ r₁))
    (hV₂ : ∀ γ, V₂ γ = (1 - γ) • ((1 - γ • M₂)⁻¹ *ᵥ r₂))
    {γSeq : ℕ → ℝ} (hγSeq_mem : ∀ k, γSeq k ∈ Set.Ico (0 : ℝ) 1) (s : S)
    (hγSeq_lim : ∀ γ₁ < (1 : ℝ), ∃ k, γSeq k ∈ Set.Ico γ₁ 1 ∧ V₂ (γSeq k) s ≤ V₁ (γSeq k) s) :
    ∃ γ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ₀ 1, V₂ γ s ≤ V₁ γ s := by
  let P : ℝ[X] := (pisgPolyMat M₂).det * pisgPolyNum M₁ r₁ s -
    (pisgPolyMat M₁).det * pisgPolyNum M₂ r₂ s
  have hP_ident : ∀ γ ∈ Set.Ico (0 : ℝ) 1,
      (pisgPolyMat M₁).det.eval γ * (pisgPolyMat M₂).det.eval γ * (V₁ γ s - V₂ γ s) =
        (1 - γ) * P.eval γ := fun γ hγ ↦ by
    have h1 := pisgDet_mul_inv_mulVec hM₁ r₁ hγ.1 hγ.2 s
    have h2 := pisgDet_mul_inv_mulVec hM₂ r₂ hγ.1 hγ.2 s
    rw [hV₁, hV₂]
    simp only [Pi.smul_apply, smul_eq_mul, P, Polynomial.eval_sub, Polynomial.eval_mul]
    linear_combination (1 - γ) * (pisgPolyMat M₂).det.eval γ * h1 -
      (1 - γ) * (pisgPolyMat M₁).det.eval γ * h2
  by_cases hP : P = 0
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun γ hγ ↦ ?_⟩
    have hid := hP_ident γ hγ; rw [hP, Polynomial.eval_zero, mul_zero] at hid
    have hprod := mul_pos (pisgEvalDet_pos hM₁ hγ.1 hγ.2) (pisgEvalDet_pos hM₂ hγ.1 hγ.2)
    linarith [(mul_eq_zero.mp hid).resolve_left hprod.ne']
  · obtain ⟨γ₁, hγ₁_mem, hγ₁_root⟩ := pisgExists_rootFree_Ico_one P hP
    refine ⟨γ₁, hγ₁_mem, fun γ hγ ↦ ?_⟩
    obtain ⟨k, hk_mem, hval_k⟩ := hγSeq_lim γ₁ hγ₁_mem.2
    have hP_pos_k : 0 < P.eval (γSeq k) := by
      have hid_k := hP_ident (γSeq k) (hγSeq_mem k)
      have hprod := mul_pos (pisgEvalDet_pos hM₁ (hγSeq_mem k).1 (hγSeq_mem k).2)
        (pisgEvalDet_pos hM₂ (hγSeq_mem k).1 (hγSeq_mem k).2)
      have hnonneg : 0 ≤ P.eval (γSeq k) := nonneg_of_mul_nonneg_right
        (hid_k ▸ mul_nonneg hprod.le (sub_nonneg.mpr hval_k))
        (sub_pos.mpr (hγSeq_mem k).2)
      exact lt_of_le_of_ne hnonneg (hγ₁_root (γSeq k) hk_mem).symm
    have hP_nonneg_γ : 0 ≤ P.eval γ := by
      by_contra hlt; push Not at hlt
      rcases le_total γ (γSeq k) with hle | hge
      · obtain ⟨t, ht_mem, ht_zero⟩ :=
          intermediate_value_Icc hle P.continuous.continuousOn ⟨hlt.le, hP_pos_k.le⟩
        exact hγ₁_root t ⟨hγ.1.trans ht_mem.1, ht_mem.2.trans_lt hk_mem.2⟩ ht_zero
      · obtain ⟨t, ht_mem, ht_zero⟩ :=
          intermediate_value_Icc' hge P.continuous.continuousOn ⟨hlt.le, hP_pos_k.le⟩
        exact hγ₁_root t ⟨hk_mem.1.trans ht_mem.1, ht_mem.2.trans_lt hγ.2⟩ ht_zero
    have hγ_Ico0 : γ ∈ Set.Ico (0 : ℝ) 1 := ⟨hγ₁_mem.1.trans hγ.1, hγ.2⟩
    have hprod := mul_pos (pisgEvalDet_pos hM₁ hγ_Ico0.1 hγ_Ico0.2)
      (pisgEvalDet_pos hM₂ hγ_Ico0.1 hγ_Ico0.2)
    have hdiff : 0 ≤ V₁ γ s - V₂ γ s := nonneg_of_mul_nonneg_right
      ((hP_ident γ hγ_Ico0).symm ▸ mul_nonneg (sub_nonneg.mpr hγ.2.le) hP_nonneg_γ) hprod
    linarith

/-- **Mutual Blackwell Best-Response Existence for PISGs**: every finite non-stopping zero-sum
two-person perfect-information stochastic game admits a pair of pure stationary strategies
`(f*, g*)` forming a mutual Blackwell best response. -/
theorem exists_mutualBlackwellBestResponse_of_isPerfectInfoSG
    {q : ∀ s, A s → B s → S → ℝ} (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (hpi : IsPerfectInfoSG A B) :
    ∃ (f : ∀ s, A s) (g : ∀ s, B s), IsMutualBlackwellBestResponse q r f g := by
  classical
  let γSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hγSeq_mem : ∀ k : ℕ, γSeq k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    exact ⟨by linarith, by linarith⟩
  choose fSeq gSeq hfSeq hgSeq using fun k : ℕ ↦
    exists_pure_discountedSaddle_pisg hq r hpi (hγSeq_mem k).1 (hγSeq_mem k).2
  let pairSeq : ℕ → (∀ s, A s) × (∀ s, B s) := fun k ↦ (fSeq k, gSeq k)
  obtain ⟨⟨fStar, gStar⟩, hStar_inf⟩ := Finite.exists_infinite_fiber pairSeq
  have hInfSet : (pairSeq ⁻¹' {(fStar, gStar)}).Infinite := Set.infinite_coe_iff.mp hStar_inf
  have hInf_above : ∀ γ₁ < (1 : ℝ), ∃ k : ℕ,
      γSeq k ∈ Set.Ico γ₁ 1 ∧ fSeq k = fStar ∧ gSeq k = gStar := fun γ₁ hγ₁ ↦ by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - γ₁))
    obtain ⟨k, hk_mem, hk_gt⟩ := hInfSet.exists_gt K
    have hk_pair : (fSeq k, gSeq k) = (fStar, gStar) := hk_mem
    refine ⟨k, ⟨?_, (hγSeq_mem k).2⟩, Prod.mk.inj hk_pair⟩
    have h1γ₁ : 0 < 1 - γ₁ := sub_pos.mpr hγ₁
    have hk2_gt : 1 / (1 - γ₁) < (k : ℝ) + 2 := by linarith [Nat.cast_lt (α := ℝ).mpr hk_gt]
    have hinv_lt : 1 / ((k : ℝ) + 2) < 1 - γ₁ :=
      (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ h1γ₁).mp hk2_gt |>.trans_eq (mul_comm _ _))
    dsimp only [γSeq]; linarith
  let qA : ∀ s, A s → S → ℝ := fun s a ↦ q s a (gStar s)
  let rA : ∀ s, A s → ℝ := fun s a ↦ r s a (gStar s)
  let qB : ∀ s, B s → S → ℝ := fun s b ↦ q s (fStar s) b
  let rB : ∀ s, B s → ℝ := fun s b ↦ r s (fStar s) b
  have hqA : IsStateDepMDPKernel qA := fun s a ↦ hq s a (gStar s)
  have hqB : IsStateDepMDPKernel qB := fun s b ↦ hq s (fStar s) b
  have hbwA : IsBlackwellOptimalPolicy qA rA (stateDepPurePolicy fStar) := by
    have hpairA : ∀ p : (∀ s, A s) × S, ∃ γ_p ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ_p 1,
        stateDepDiscountedValue qA rA γ (stateDepPurePolicy p.1) p.2 ≤
          stateDepDiscountedValue qA rA γ (stateDepPurePolicy fStar) p.2 := by
      rintro ⟨f, s⟩
      exact pisgEventually_le_of_infinitely_often
        (isStochasticMatrix_stateDepMDPMatrix hqA (isStateDepPolicy_stateDepPurePolicy fStar))
        (isStochasticMatrix_stateDepMDPMatrix hqA (isStateDepPolicy_stateDepPurePolicy f))
        (stateDepMDPReward rA (stateDepPurePolicy fStar))
        (stateDepMDPReward rA (stateDepPurePolicy f))
        (fun γ ↦ stateDepDiscountedValue_eq _ _ γ _)
        (fun γ ↦ stateDepDiscountedValue_eq _ _ γ _)
        hγSeq_mem s fun γ₁ hγ₁ ↦ by
          obtain ⟨k, hk_mem, hfk, hgk⟩ := hInf_above γ₁ hγ₁
          refine ⟨k, hk_mem, ?_⟩
          have hle := hfSeq k (stateDepPurePolicy f) (isStateDepPolicy_stateDepPurePolicy f) s
          have hqA_eq : (fun t a ↦ q t a (gSeq k t)) = qA := by ext t a s'; simp [qA, hgk]
          have hrA_eq : (fun t a ↦ r t a (gSeq k t)) = rA := by ext t a; simp [rA, hgk]
          rw [hqA_eq, hrA_eq, hfk] at hle; exact hle
    choose γMapA hγMapA_mem hγMapA_le using hpairA
    let ΓA : Finset ℝ := insert 0 (Finset.univ.image γMapA)
    let γ₀ := ΓA.max' (Finset.insert_nonempty 0 _)
    have hγ₀_mem : γ₀ ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨Finset.le_max' ΓA 0 (Finset.mem_insert_self 0 _), ?_⟩
      rcases Finset.mem_insert.mp (Finset.max'_mem ΓA (Finset.insert_nonempty 0 _)) with h0 | hi
      · change γ₀ = 0 at h0; linarith
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hi; change γMapA p = γ₀ at hp
        exact hp ▸ (hγMapA_mem p).2
    refine ⟨isStateDepPolicy_stateDepPurePolicy fStar, γ₀, hγ₀_mem, fun γ hγ f' hf' s ↦ ?_⟩
    obtain ⟨f_γ, hf_γ⟩ :=
      exists_pure_discountedOptimal_stateDepMDP hqA rA (hγ₀_mem.1.trans hγ.1) hγ.2
    have hγ_ge : γMapA (f_γ, s) ≤ γ :=
      (Finset.le_max' ΓA (γMapA (f_γ, s))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem γMapA (mem_univ (f_γ, s))))).trans hγ.1
    exact (hf_γ f' hf' s).trans (hγMapA_le (f_γ, s) γ ⟨hγ_ge, hγ.2⟩)
  have hbwB : IsBlackwellMinOptimalPolicy qB rB (stateDepPurePolicy gStar) := by
    rw [isBlackwellMinOptimalPolicy_iff]
    have hpairB : ∀ p : (∀ s, B s) × S, ∃ γ_p ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ_p 1,
        stateDepDiscountedValue qB rB γ (stateDepPurePolicy gStar) p.2 ≤
          stateDepDiscountedValue qB rB γ (stateDepPurePolicy p.1) p.2 := by
      rintro ⟨g, s⟩
      exact pisgEventually_le_of_infinitely_often
        (isStochasticMatrix_stateDepMDPMatrix hqB (isStateDepPolicy_stateDepPurePolicy g))
        (isStochasticMatrix_stateDepMDPMatrix hqB (isStateDepPolicy_stateDepPurePolicy gStar))
        (stateDepMDPReward rB (stateDepPurePolicy g))
        (stateDepMDPReward rB (stateDepPurePolicy gStar))
        (fun γ ↦ stateDepDiscountedValue_eq _ _ γ _)
        (fun γ ↦ stateDepDiscountedValue_eq _ _ γ _)
        hγSeq_mem s fun γ₁ hγ₁ ↦ by
          obtain ⟨k, hk_mem, hfk, hgk⟩ := hInf_above γ₁ hγ₁
          refine ⟨k, hk_mem, ?_⟩
          have hle := hgSeq k (stateDepPurePolicy g) (isStateDepPolicy_stateDepPurePolicy g) s
          have hqB_eq : (fun t b ↦ q t (fSeq k t) b) = qB := by ext t b s'; simp [qB, hfk]
          have hrB_eq : (fun t b ↦ r t (fSeq k t) b) = rB := by ext t b; simp [rB, hfk]
          rw [hqB_eq, hrB_eq, hgk] at hle; exact hle
    choose γMapB hγMapB_mem hγMapB_le using hpairB
    let ΓB : Finset ℝ := insert 0 (Finset.univ.image γMapB)
    let γ₀ := ΓB.max' (Finset.insert_nonempty 0 _)
    have hγ₀_mem : γ₀ ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨Finset.le_max' ΓB 0 (Finset.mem_insert_self 0 _), ?_⟩
      rcases Finset.mem_insert.mp (Finset.max'_mem ΓB (Finset.insert_nonempty 0 _)) with h0 | hi
      · change γ₀ = 0 at h0; linarith
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hi; change γMapB p = γ₀ at hp
        exact hp ▸ (hγMapB_mem p).2
    refine ⟨isStateDepPolicy_stateDepPurePolicy gStar, γ₀, hγ₀_mem, fun γ hγ g' hg' s ↦ ?_⟩
    obtain ⟨g_γ, hg_γ⟩ :=
      exists_pure_discountedOptimal_stateDepMDP hqB (fun s b ↦ -rB s b)
        (hγ₀_mem.1.trans hγ.1) hγ.2
    have hγ_ge : γMapB (g_γ, s) ≤ γ :=
      (Finset.le_max' ΓB (γMapB (g_γ, s))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem γMapB (mem_univ (g_γ, s))))).trans hγ.1
    have hmin_γ : stateDepDiscountedValue qB rB γ (stateDepPurePolicy g_γ) s ≤
        stateDepDiscountedValue qB rB γ g' s := by
      have hneg := hg_γ g' hg' s
      simp only [stateDepDiscountedValue_neg, Pi.neg_apply, neg_le_neg_iff] at hneg; exact hneg
    exact (hγMapB_le (g_γ, s) γ ⟨hγ_ge, hγ.2⟩).trans hmin_γ
  exact ⟨fStar, gStar, hbwA, hbwB⟩

omit [Fintype S] [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)] in
private lemma sgPolicyMatrix_pure_eq (q : ∀ s, A s → B s → S → ℝ)
    (f : ∀ s, A s) (g : ∀ s, B s) :
    sgPolicyMatrix q (sgPureStationary f) (sgPureStationary g) =
      Matrix.of fun s s' ↦ q s (f s) (g s) s' := by
  ext s s'
  simp only [sgPolicyMatrix_apply, Matrix.of_apply]
  have hinner : ∀ a : A s,
      (∑ b : B s, sgPureStationary f s a * sgPureStationary g s b * q s a b s') =
        sgPureStationary f s a * q s a (g s) s' := fun a ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_sgPureStationary_mul]
  simp_rw [hinner, sum_sgPureStationary_mul]

omit [Fintype S] [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)] in
private lemma sgPolicyReward_pure_eq (r : ∀ s, A s → B s → ℝ)
    (f : ∀ s, A s) (g : ∀ s, B s) :
    sgPolicyReward r (sgPureStationary f) (sgPureStationary g) =
      fun s ↦ r s (f s) (g s) := by
  ext s
  simp only [sgPolicyReward_apply]
  have hinner : ∀ a : A s,
      (∑ b : B s, sgPureStationary f s a * sgPureStationary g s b * r s a b) =
        sgPureStationary f s a * r s a (g s) := fun a ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_sgPureStationary_mul]
  simp_rw [hinner, sum_sgPureStationary_mul]

omit [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)] in
/-- Any mutual pure Blackwell best-response profile `(f*, g*)` in a finite non-stopping PISG is an
optimal pure stationary strategy pair over **all behavioral strategies** `(π₁, π₂) ∈ Π₁ × Π₂`,
with value vector `φ = Q^*(f*, g*) r(f*, g*)`. -/
theorem isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg [DecidableEq S]
    {q : ∀ s, A s → B s → S → ℝ} (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (hpi : IsPerfectInfoSG A B) {fStar : ∀ s, A s} {gStar : ∀ s, B s}
    (hfg : IsMutualBlackwellBestResponse q r fStar gStar) :
    let φ : S → ℝ :=
      cesaroLimitMatrix (sgPolicyMatrix q (sgPureStationary fStar) (sgPureStationary gStar)) *ᵥ
        sgPolicyReward r (sgPureStationary fStar) (sgPureStationary gStar)
    IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) φ ∧
      HasSGValueVector hq r φ := by
  intro φ
  obtain ⟨S₁, S₂, hpart⟩ := exists_subsingleton_partition_of_isPerfectInfoSG hpi
  obtain ⟨w₁, w₂, hw₁, hw₂, _, _⟩ :=
    exists_perfectInfo_modified_bias_pair_of_isMutualBlackwellBestResponse hq r hpart hfg
  have hφ_eq : φ = cesaroLimitMatrix (Matrix.of fun s s' ↦ q s (fStar s) (gStar s) s') *ᵥ
      fun s ↦ r s (fStar s) (gStar s) := by
    simp only [φ, sgPolicyMatrix_pure_eq, sgPolicyReward_pure_eq]
  have hopt : IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure fStar)
      (isSGBehavioral₂_pure gStar) φ := by
    intro s; refine ⟨fun π₁ hπ₁ ↦ ?_, fun π₂ hπ₂ ↦ ?_⟩
    · have hle := sgLimitingAvgPayoff_le_of_modified_bias hq r (isSGStationary₂_pure gStar)
        (φ := φ) (w := w₂)
        (fun t a ↦ by
          rw [sum_sgPureStationary_mul, hφ_eq]; exact (hw₂ t a).1)
        (fun t a ↦ by
          rw [sum_sgPureStationary_mul, hφ_eq]; exact (hw₂ t a).2)
        hπ₁ s
      exact hle
    · have hge := sgLimitingAvgPayoff_ge_of_modified_bias hq r (isSGStationary_pure fStar)
        (φ := φ) (w := w₁)
        (fun t b ↦ by
          rw [sum_sgPureStationary_mul, hφ_eq]; exact (hw₁ t b).1)
        (fun t b ↦ by
          rw [sum_sgPureStationary_mul, hφ_eq]; exact (hw₁ t b).2)
        hπ₂ s
      exact hge
  exact ⟨hopt, hasSGValueVector_of_isSGOptimalStrategyPair hq r hopt⟩

/-- **Main Result (Theorem 2, )**: Any zero-sum two person undiscounted finite
perfect-information stochastic game admits a value vector `φ : S → ℝ` and an optimal pure
stationary strategy pair `(f*, g*)` over all behavioral strategies `(π₁, π₂) ∈ Π₁ × Π₂`. -/
theorem exists_pureStationary_optimal_and_value_pisg
    {q : ∀ s, A s → B s → S → ℝ} (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (hpi : IsPerfectInfoSG A B) :
    ∃ (fStar : ∀ s, A s) (gStar : ∀ s, B s) (φ : S → ℝ),
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) φ ∧
        HasSGValueVector hq r φ ∧
        ∀ s : S,
          sgLimitingAvgPayoff hq r s (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) =
            φ s := by
  classical
  obtain ⟨fStar, gStar, hfg⟩ := exists_mutualBlackwellBestResponse_of_isPerfectInfoSG hq r hpi
  let φ : S → ℝ :=
    cesaroLimitMatrix (sgPolicyMatrix q (sgPureStationary fStar) (sgPureStationary gStar)) *ᵥ
      sgPolicyReward r (sgPureStationary fStar) (sgPureStationary gStar)
  obtain ⟨hopt, hval⟩ := isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg hq r hpi hfg
  exact ⟨fStar, gStar, φ, hopt, hval,
    fun s ↦ sgLimitingAvgPayoff_pureStationary_eq_cesaro hq r fStar gStar s⟩

/-- **Pure Semi-Stationary Saddle-Point Existence (`PISG.tex:146, 304`)**: every finite
non-stopping PISG admits a pure semi-stationary strategy pair `(ξ₁, ξ₂)` and value vector `φ`
forming a saddle point at every initial state `t ∈ S` over all behavioral and pure stationary
strategies. -/
theorem exists_pureSemiStationary_saddle_pisg
    {q : ∀ s, A s → B s → S → ℝ} (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (hpi : IsPerfectInfoSG A B) :
    ∃ (ξ₁ : S → ∀ s, A s) (ξ₂ : S → ∀ s, B s) (φ : S → ℝ),
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pureSemiStationary ξ₁)
        (isSGBehavioral₂_pureSemiStationary ξ₂) φ ∧
      HasSGValueVector hq r φ ∧
      ∀ (t : S) (f : ∀ s, A s) (g : ∀ s, B s),
        sgLimitingAvgPayoff hq r t (isSGBehavioral₁_pure f) (isSGBehavioral₂_pure (ξ₂ t)) ≤ φ t ∧
        φ t ≤ sgLimitingAvgPayoff hq r t (isSGBehavioral₁_pure (ξ₁ t)) (isSGBehavioral₂_pure g)
          := by
  obtain ⟨fStar, gStar, φ, hopt, hval, _⟩ :=
    exists_pureStationary_optimal_and_value_pisg hq r hpi
  exact ⟨fun _ ↦ fStar, fun _ ↦ gStar, φ, hopt, hval, fun t f g ↦
    ⟨(hopt t).1 _ (isSGBehavioral₁_pure f), (hopt t).2 _ (isSGBehavioral₂_pure g)⟩⟩

end MainTheorem

/-! ### 3. Section 4 Policy-Improvement Best-Response Algorithm -/

section PolicyImprovementAlgorithm

universe u
variable {S : Type u} [Fintype S] {A B : S → Type u}
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
  [∀ s, Fintype (B s)] [∀ s, Nonempty (B s)]

/-- Alternating Blackwell best-response policy-improvement sequence `(f_k, g_k)_{k ∈ ℕ}` starting
from an initial pure strategy `g₀` of Player II (Section 4, Steps 1–4). -/
noncomputable def pisgPolicyImprovementOrbit {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (g₀ : ∀ s, B s) :
    ℕ → (∀ s, A s) × (∀ s, B s) :=
  Classical.choose (exists_isBlackwellBestResponseOrbit hq r g₀)

/-- Initial condition `(pisgPolicyImprovementOrbit hq r g₀ 0).2 = g₀` (Step 1). -/
theorem pisgPolicyImprovementOrbit_zero_snd {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (g₀ : ∀ s, B s) :
    (pisgPolicyImprovementOrbit hq r g₀ 0).2 = g₀ :=
  (Classical.choose_spec (exists_isBlackwellBestResponseOrbit hq r g₀)).1

/-- Every iterate `(f_k, g_k)` of `pisgPolicyImprovementOrbit` satisfies the alternating Blackwell
best-response update rules (Steps 2–4). -/
theorem isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (g₀ : ∀ s, B s) :
    IsBlackwellBestResponseOrbit q r (pisgPolicyImprovementOrbit hq r g₀) :=
  (Classical.choose_spec (exists_isBlackwellBestResponseOrbit hq r g₀)).2

/-- Under Raghavan–Syed Conjecture 8.1 (`RaghavanSyedBlackwellTerminationConjecture`), **every**
valid alternating Blackwell best-response sequence `seq` (regardless of tie-breaking in Steps 2 and
4) terminates in finitely many steps `k` at an optimal pure stationary strategy pair with value
vector `φ`. -/
theorem isBlackwellBestResponseOrbit_terminates_of_raghavanSyed [DecidableEq S]
    {q : ∀ s, A s → B s → S → ℝ} (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (hpi : IsPerfectInfoSG A B) {seq : ℕ → (∀ s, A s) × (∀ s, B s)}
    (hseq : IsBlackwellBestResponseOrbit q r seq)
    (hconj : RaghavanSyedBlackwellTerminationConjecture) :
    ∃ k : ℕ,
      let fStar := (seq k).1
      let gStar := (seq k).2
      let φ :=
        cesaroLimitMatrix (sgPolicyMatrix q (sgPureStationary fStar) (sgPureStationary gStar)) *ᵥ
          sgPolicyReward r (sgPureStationary fStar) (sgPureStationary gStar)
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) φ ∧
        HasSGValueVector hq r φ := by
  obtain ⟨S₁, S₂, hpart⟩ := exists_subsingleton_partition_of_isPerfectInfoSG hpi
  obtain ⟨k, hmut⟩ := hasBlackwellBestResponseTermination_of_conjecture hpart hq r hconj seq hseq
  exact ⟨k, isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg hq r hpi hmut⟩

/-- Under Raghavan–Syed Conjecture 8.1 (`RaghavanSyedBlackwellTerminationConjecture`), the
policy-improvement algorithm terminates in finitely many steps `k` at a pure stationary optimal
strategy pair `(f_k, g_k)` with value vector `φ`. -/
theorem pisgPolicyImprovement_terminates_of_raghavanSyed [DecidableEq S]
    {q : ∀ s, A s → B s → S → ℝ} (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (hpi : IsPerfectInfoSG A B) (g₀ : ∀ s, B s)
    (hconj : RaghavanSyedBlackwellTerminationConjecture) :
    ∃ k : ℕ,
      let fStar := (pisgPolicyImprovementOrbit hq r g₀ k).1
      let gStar := (pisgPolicyImprovementOrbit hq r g₀ k).2
      let φ :=
        cesaroLimitMatrix (sgPolicyMatrix q (sgPureStationary fStar) (sgPureStationary gStar)) *ᵥ
          sgPolicyReward r (sgPureStationary fStar) (sgPureStationary gStar)
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) φ ∧
        HasSGValueVector hq r φ :=
  isBlackwellBestResponseOrbit_terminates_of_raghavanSyed hq r hpi
    (isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit hq r g₀) hconj

omit [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)] in
private lemma isBlackwellBestResponseOrbit_terminates_of_termination [DecidableEq S]
    {q : ∀ s, A s → B s → S → ℝ} (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (hpi : IsPerfectInfoSG A B) {seq : ℕ → (∀ s, A s) × (∀ s, B s)}
    (hseq : IsBlackwellBestResponseOrbit q r seq)
    (hterm : HasBlackwellBestResponseTermination q r) :
    ∃ k : ℕ,
      let φ := cesaroLimitMatrix
        (sgPolicyMatrix q (sgPureStationary (seq k).1) (sgPureStationary (seq k).2)) *ᵥ
          sgPolicyReward r (sgPureStationary (seq k).1) (sgPureStationary (seq k).2)
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure (seq k).1)
        (isSGBehavioral₂_pure (seq k).2) φ ∧ HasSGValueVector hq r φ := by
  obtain ⟨k, hmut⟩ := hterm seq hseq
  exact ⟨k, isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg hq r hpi hmut⟩

/-- Unconditional single-controller termination (Player I controls all states): **every** valid
alternating Blackwell best-response sequence `seq` terminates in finitely many steps `k` at an
optimal pure stationary strategy pair with value vector `φ`. -/
theorem isBlackwellBestResponseOrbit_terminates_of_subsingleton_right [DecidableEq S]
    [∀ s, Subsingleton (B s)] {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    {seq : ℕ → (∀ s, A s) × (∀ s, B s)} (hseq : IsBlackwellBestResponseOrbit q r seq) :
    ∃ k : ℕ,
      let φ := cesaroLimitMatrix
        (sgPolicyMatrix q (sgPureStationary (seq k).1) (sgPureStationary (seq k).2)) *ᵥ
          sgPolicyReward r (sgPureStationary (seq k).1) (sgPureStationary (seq k).2)
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure (seq k).1)
        (isSGBehavioral₂_pure (seq k).2) φ ∧ HasSGValueVector hq r φ :=
  isBlackwellBestResponseOrbit_terminates_of_termination hq r
    (isPerfectInfoSG_iff_subsingleton.mpr fun _ ↦ Or.inl inferInstance) hseq
    (hasBlackwellBestResponseTermination_of_subsingleton_right q r)

/-- Unconditional single-controller termination (Player II controls all states): **every** valid
alternating Blackwell best-response sequence `seq` terminates in finitely many steps `k` at an
optimal pure stationary strategy pair with value vector `φ`. -/
theorem isBlackwellBestResponseOrbit_terminates_of_subsingleton_left [DecidableEq S]
    [∀ s, Subsingleton (A s)] {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    {seq : ℕ → (∀ s, A s) × (∀ s, B s)} (hseq : IsBlackwellBestResponseOrbit q r seq) :
    ∃ k : ℕ,
      let φ := cesaroLimitMatrix
        (sgPolicyMatrix q (sgPureStationary (seq k).1) (sgPureStationary (seq k).2)) *ᵥ
          sgPolicyReward r (sgPureStationary (seq k).1) (sgPureStationary (seq k).2)
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure (seq k).1)
        (isSGBehavioral₂_pure (seq k).2) φ ∧ HasSGValueVector hq r φ :=
  isBlackwellBestResponseOrbit_terminates_of_termination hq r
    (isPerfectInfoSG_iff_subsingleton.mpr fun _ ↦ Or.inr inferInstance) hseq
    (hasBlackwellBestResponseTermination_of_subsingleton_left q r)

/-- Unconditional single-controller termination (Player I controls all states): the
policy-improvement algorithm terminates at step `k = 0` at an optimal pure stationary pair. -/
theorem pisgPolicyImprovement_terminates_of_subsingleton_right [DecidableEq S]
    [∀ s, Subsingleton (B s)] {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (g₀ : ∀ s, B s) :
    let fStar := (pisgPolicyImprovementOrbit hq r g₀ 0).1
    let gStar := (pisgPolicyImprovementOrbit hq r g₀ 0).2
    let φ :=
      cesaroLimitMatrix (sgPolicyMatrix q (sgPureStationary fStar) (sgPureStationary gStar)) *ᵥ
        sgPolicyReward r (sgPureStationary fStar) (sgPureStationary gStar)
    IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) φ ∧
      HasSGValueVector hq r φ := by
  have hpi : IsPerfectInfoSG A B :=
    isPerfectInfoSG_iff_subsingleton.mpr fun _ ↦ Or.inl inferInstance
  have horb0 := isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit hq r g₀ 0
  have hmin0 : IsBlackwellMinOptimalPolicy
      (fun s b ↦ q s ((pisgPolicyImprovementOrbit hq r g₀ 0).1 s) b)
      (fun s b ↦ r s ((pisgPolicyImprovementOrbit hq r g₀ 0).1 s) b)
      (stateDepPurePolicy (pisgPolicyImprovementOrbit hq r g₀ 0).2) := by
    rw [isBlackwellMinOptimalPolicy_iff]
    refine ⟨isStateDepPolicy_stateDepPurePolicy _, 0, ⟨le_rfl, zero_lt_one⟩, fun γ _ g' hg' s ↦ ?_⟩
    have hg'_eq : g' = stateDepPurePolicy (pisgPolicyImprovementOrbit hq r g₀ 0).2 := by
      ext t b; obtain rfl : b = (pisgPolicyImprovementOrbit hq r g₀ 0).2 t := Subsingleton.elim _ _
      have huniv : (Finset.univ : Finset (B t)) = {(pisgPolicyImprovementOrbit hq r g₀ 0).2 t} := by
        ext b'; simp [Subsingleton.elim b' ((pisgPolicyImprovementOrbit hq r g₀ 0).2 t)]
      have hsum := hg'.sum_eq_one t
      rw [huniv, Finset.sum_singleton] at hsum; rw [hsum, stateDepPurePolicy_apply_self]
    rw [hg'_eq]
  exact isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg hq r hpi ⟨horb0.1, hmin0⟩

/-- Unconditional single-controller termination (Player II controls all states): the
policy-improvement algorithm terminates in at most `1` step (`k ≤ 1`) at an optimal pure
stationary pair. -/
theorem pisgPolicyImprovement_terminates_of_subsingleton_left [DecidableEq S]
    [∀ s, Subsingleton (A s)] {q : ∀ s, A s → B s → S → ℝ}
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (g₀ : ∀ s, B s) :
    ∃ k ≤ 1,
      let fStar := (pisgPolicyImprovementOrbit hq r g₀ k).1
      let gStar := (pisgPolicyImprovementOrbit hq r g₀ k).2
      let φ :=
        cesaroLimitMatrix (sgPolicyMatrix q (sgPureStationary fStar) (sgPureStationary gStar)) *ᵥ
          sgPolicyReward r (sgPureStationary fStar) (sgPureStationary gStar)
      IsSGOptimalStrategyPair hq r (isSGBehavioral₁_pure fStar) (isSGBehavioral₂_pure gStar) φ ∧
        HasSGValueVector hq r φ := by
  have hpi : IsPerfectInfoSG A B :=
    isPerfectInfoSG_iff_subsingleton.mpr fun _ ↦ Or.inr inferInstance
  rcases (isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit hq r g₀ 0).2 with
    ⟨hmin₀, _⟩ | ⟨_, hmin₁⟩
  · exact ⟨0, Nat.zero_le 1, isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg hq r hpi
      ⟨(isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit hq r g₀ 0).1, hmin₀⟩⟩
  · have hf_eq : (pisgPolicyImprovementOrbit hq r g₀ 1).1 =
        (pisgPolicyImprovementOrbit hq r g₀ 0).1 := funext fun _ ↦ Subsingleton.elim _ _
    rw [← hf_eq] at hmin₁
    exact ⟨1, le_rfl, isSGOptimalStrategyPair_of_isMutualBlackwellBestResponse_pisg hq r hpi
      ⟨(isBlackwellBestResponseOrbit_pisgPolicyImprovementOrbit hq r g₀ 1).1, hmin₁⟩⟩

end PolicyImprovementAlgorithm

end Papers.arxiv_2302_07151
