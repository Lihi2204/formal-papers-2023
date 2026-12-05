module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.ObservabilityMHE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local Existence, Uniqueness, and Fast Online Estimation in MHPE

Formalization of Sections 4.1 (`prop:existence_uniqueness`) and 4.2 (`as:opti_algo`,
`eq:opti_algo_convergence`, `eq:online_estimate`) of Flayac, Nair, and Shames
(`arXiv:2303.13993v1`) under standard Lean axioms:

1. Uniform Hessian Lipschitz bound $K(M, \nu) \ge 0$ (non-decreasing in $\nu$), local
   $(\bar{\delta} - K(M, \nu)\nu)$-strong convexity, and existence and uniqueness of the noisy
   MHPE minimizer $p^*_{t,\nu}$ on $\widebar{B}(\bar{p}, \nu)$ under $L$-step observability
   after feedback and $K(M, \nu)\nu < \bar{\delta}$
   (`exists_lipschitzBound_strongConvex_and_unique_mhpe_minimizer`,
   `exists_lipschitzBound_and_unique_mhpe_minimizer`, Proposition `prop:existence_uniqueness`).
2. Repaired interior strict and isolated local optimality of $p^*_{t,\nu}$ whenever
   $p^*_{t,\nu} \in B(\bar{p}, \nu)$ (`isStrictLocalMin_mhpe_of_mem_ball`,
   `isStrictLocalMinOn_mhpe_of_mem_ball`, `isIsolatedLocalMinOn_mhpe_of_mem_ball`,
   `isStrictLocalMin_cumulativeError_of_mem_ball`, `prop_existence_uniqueness_repaired`).
3. Contractive fast optimization routine assumption (`FastOptimizerAssump`, Assumption
   `as:opti_algo`, `eq:opti_algo_convergence`) and recursive online parameter estimate
   $\hat{p}_{t+1} = \psi_t(\hat{p}_t)$ (`fastMHPEEstimate`, `eq:online_estimate`).

## Main declarations

* `Papers.arxiv_2303_13993.exists_lipschitzBound_strongConvex_and_unique_mhpe_minimizer`,
  `Papers.arxiv_2303_13993.exists_lipschitzBound_and_unique_mhpe_minimizer`:
  Proposition `prop:existence_uniqueness` (local $(\bar{\delta} - K(M, \nu)\nu)$-strong
  convexity, existence, and uniqueness on $\widebar{B}(\bar{p}, \nu)$).
* `Papers.arxiv_2303_13993.isStrictLocalMin_mhpe_of_mem_ball`,
  `Papers.arxiv_2303_13993.isStrictLocalMinOn_mhpe_of_mem_ball`,
  `Papers.arxiv_2303_13993.isIsolatedLocalMinOn_mhpe_of_mem_ball`,
  `Papers.arxiv_2303_13993.isStrictLocalMin_cumulativeError_of_mem_ball`,
  `Papers.arxiv_2303_13993.prop_existence_uniqueness_repaired`:
  repaired interior strict and isolated local minimality theorems for Proposition
  `prop:existence_uniqueness`.
* `Papers.arxiv_2303_13993.FastOptimizerAssump`,
  `Papers.arxiv_2303_13993.fastOptimizerAssump_def`: Assumption `as:opti_algo`
  (`eq:opti_algo_convergence`).
* `Papers.arxiv_2303_13993.fastMHPEEstimate`,
  `Papers.arxiv_2303_13993.fastMHPEEstimate_eq_init`,
  `Papers.arxiv_2303_13993.fastMHPEEstimate_succ_of_ge`: online fast MHPE recursion
  `eq:online_estimate`.

## Source correspondence

* `sample.tex` (`arXiv:2303.13993v1`):
  - Section 4.1 (`\label{prop:existence_uniqueness}`, lines 192–254):
    `exists_lipschitzBound_strongConvex_and_unique_mhpe_minimizer`,
    `exists_lipschitzBound_and_unique_mhpe_minimizer`, `isStrictLocalMin_mhpe_of_mem_ball`,
    `isStrictLocalMinOn_mhpe_of_mem_ball`, `isIsolatedLocalMinOn_mhpe_of_mem_ball`,
    `isStrictLocalMin_cumulativeError_of_mem_ball`, `prop_existence_uniqueness_repaired`.
  - Section 4.2 (`\label{as:opti_algo}`, lines 272–293): `FastOptimizerAssump`,
    `fastOptimizerAssump_def`, `fastMHPEEstimate`, `fastMHPEEstimate_eq_init`,
    `fastMHPEEstimate_succ_of_ge`.

## Formalization notes

* In `sample.tex` (`arXiv:2303.13993v1`, lines 192–198),
  Proposition `prop:existence_uniqueness` asserts that the unique minimizer $p^*_{t,\nu}$ of
  `eq:noisy_MHE` on $\widebar{B}(\bar{p}, \nu)$ is also an unconstrained local minimizer on
  $\mathbb{R}^{n_p}$. When $p^*_{t,\nu}$ lies on the boundary $\partial B(\bar{p}, \nu)$, it need
  not be an unconstrained local minimizer (`counterexample_prop_existence_uniqueness` in
  `Papers/arxiv_2303_13993/Counterexamples.lean`); the repaired interior local-optimality
  conclusions hold whenever $p^*_{t,\nu} \in B(\bar{p}, \nu)$
  (`isStrictLocalMin_mhpe_of_mem_ball`, `isStrictLocalMinOn_mhpe_of_mem_ball`,
  `isIsolatedLocalMinOn_mhpe_of_mem_ball`, `isStrictLocalMin_cumulativeError_of_mem_ball`,
  `prop_existence_uniqueness_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Local Existence and Uniqueness of the MHPE Minimizer (Proposition 4.3) -/

section LocalExistenceUniqueness

variable {nx nu np ny : ℕ}

private abbrev ParamEnv (nx nu np ny L : ℕ) :=
  EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
    (Fin L → EuclideanSpace ℝ (Fin nu)) × (Fin L → EuclideanSpace ℝ (Fin ny))

private noncomputable def cumulativeErrorSndDeriv (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) (L : ℕ) (z : ParamEnv nx nu np ny L) :
    EuclideanSpace ℝ (Fin np) →L[ℝ] (EuclideanSpace ℝ (Fin np) →L[ℝ] ℝ) :=
  let P := EuclideanSpace ℝ (Fin np)
  let Rest := EuclideanSpace ℝ (Fin nx) × (Fin L → EuclideanSpace ℝ (Fin nu)) ×
    (Fin L → EuclideanSpace ℝ (Fin ny))
  let inlP : P →L[ℝ] ParamEnv nx nu np ny L := ContinuousLinearMap.inl ℝ P Rest
  let G : ParamEnv nx nu np ny L → ℝ :=
    fun w ↦ cumulativeError dyn θ w.2.1 w.2.2.1 w.2.2.2 w.1
  let F1 : ParamEnv nx nu np ny L → (P →L[ℝ] ℝ) :=
    fun w ↦ (fderiv ℝ G w).comp inlP
  (fderiv ℝ F1 z).comp inlP

private lemma cumulativeErrorSndDeriv_eq_fderiv (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny))
    (p : EuclideanSpace ℝ (Fin np)) :
    cumulativeErrorSndDeriv dyn θ L (p, xInit, uSeq, vSeq) =
      fderiv ℝ (fderiv ℝ (cumulativeError dyn θ xInit uSeq vSeq)) p := by
  let P := EuclideanSpace ℝ (Fin np)
  let Rest := EuclideanSpace ℝ (Fin nx) × (Fin L → EuclideanSpace ℝ (Fin nu)) ×
    (Fin L → EuclideanSpace ℝ (Fin ny))
  let inlP : P →L[ℝ] ParamEnv nx nu np ny L := ContinuousLinearMap.inl ℝ P Rest
  let G : ParamEnv nx nu np ny L → ℝ :=
    fun w ↦ cumulativeError dyn θ w.2.1 w.2.2.1 w.2.2.2 w.1
  let F1 : ParamEnv nx nu np ny L → (P →L[ℝ] ℝ) :=
    fun w ↦ (fderiv ℝ G w).comp inlP
  have hG : ContDiff ℝ 3 G := contDiff_cumulativeError dyn θ
  have hG1 : Differentiable ℝ G := hG.differentiable (by decide)
  have hF1_cd : ContDiff ℝ 2 F1 :=
    ((ContinuousLinearMap.compL ℝ P (ParamEnv nx nu np ny L) ℝ).flip inlP).contDiff.comp
      (hG.fderiv_right (m := 2) (by norm_num))
  have hF1_diff : Differentiable ℝ F1 := hF1_cd.differentiable (by decide)
  have harg : ∀ q : P, HasFDerivAt (fun y : P ↦ (y, xInit, uSeq, vSeq)) inlP q := fun q ↦ by
    have heq : (fun y : P ↦ inlP y + ((0 : P), xInit, uSeq, vSeq)) =
        fun y : P ↦ (y, xInit, uSeq, vSeq) := by
      ext y <;> simp [inlP]
    exact heq ▸ (inlP.hasFDerivAt (x := q)).add_const ((0 : P), xInit, uSeq, vSeq)
  have hf1 : fderiv ℝ (cumulativeError dyn θ xInit uSeq vSeq) =
      fun q ↦ F1 (q, xInit, uSeq, vSeq) := by
    funext q
    change fderiv ℝ (G ∘ fun y : P ↦ (y, xInit, uSeq, vSeq)) q = (fderiv ℝ G _).comp inlP
    exact ((hG1 _).hasFDerivAt.comp q (harg q)).fderiv
  rw [hf1]
  change (fderiv ℝ F1 (p, xInit, uSeq, vSeq)).comp inlP =
    fderiv ℝ (F1 ∘ fun y : P ↦ (y, xInit, uSeq, vSeq)) p
  exact (((hF1_diff _).hasFDerivAt.comp p (harg p)).fderiv).symm

private lemma contDiff_cumulativeErrorSndDeriv (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) (L : ℕ) :
    ContDiff ℝ 1 (cumulativeErrorSndDeriv dyn θ L) := by
  let P := EuclideanSpace ℝ (Fin np)
  let Rest := EuclideanSpace ℝ (Fin nx) × (Fin L → EuclideanSpace ℝ (Fin nu)) ×
    (Fin L → EuclideanSpace ℝ (Fin ny))
  let inlP : P →L[ℝ] ParamEnv nx nu np ny L := ContinuousLinearMap.inl ℝ P Rest
  let G : ParamEnv nx nu np ny L → ℝ :=
    fun w ↦ cumulativeError dyn θ w.2.1 w.2.2.1 w.2.2.2 w.1
  let F1 : ParamEnv nx nu np ny L → (P →L[ℝ] ℝ) :=
    fun w ↦ (fderiv ℝ G w).comp inlP
  have hG : ContDiff ℝ 3 G := contDiff_cumulativeError dyn θ
  have hF1_cd : ContDiff ℝ 2 F1 :=
    ((ContinuousLinearMap.compL ℝ P (ParamEnv nx nu np ny L) ℝ).flip inlP).contDiff.comp
      (hG.fderiv_right (m := 2) (by norm_num))
  exact ((ContinuousLinearMap.compL ℝ P (ParamEnv nx nu np ny L) (P →L[ℝ] ℝ)).flip
    inlP).contDiff.comp (hF1_cd.fderiv_right (m := 1) le_rfl)

private lemma exists_secondDeriv_lipschitzBound (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) (L : ℕ) :
    ∃ (K : ℝ → ℝ → ℝ),
      (∀ M ν, 0 ≤ K M ν) ∧
      (∀ M ν₁ ν₂, ν₁ ≤ ν₂ → K M ν₁ ≤ K M ν₂) ∧
      ∀ {M ν : ℝ}, 0 ≤ ν →
        ∀ {xInit : EuclideanSpace ℝ (Fin nx)}, ‖xInit‖ ≤ M →
        ∀ {uSeq : Fin L → EuclideanSpace ℝ (Fin nu)}, (∀ j, uSeq j ∈ dyn.ctrlSet) →
        ∀ {vSeq : Fin L → EuclideanSpace ℝ (Fin ny)}, ‖vSeq‖ ≤ ν →
        ∀ p ∈ Metric.closedBall dyn.trueParam ν,
        ∀ v : EuclideanSpace ℝ (Fin np),
          |fderiv ℝ (fderiv ℝ (cumulativeError dyn θ xInit uSeq vSeq)) p v v -
            fderiv ℝ (fderiv ℝ (noiseFreeError dyn θ xInit uSeq)) dyn.trueParam v v| ≤
              K M ν * ν * ‖v‖ ^ 2 := by
  let P := EuclideanSpace ℝ (Fin np)
  let V := Fin L → EuclideanSpace ℝ (Fin ny)
  let F2 := cumulativeErrorSndDeriv dyn θ L
  have hF2_cd : ContDiff ℝ 1 F2 := contDiff_cumulativeErrorSndDeriv dyn θ L
  have hF2_diff : Differentiable ℝ F2 := hF2_cd.differentiable one_ne_zero
  let embL : (P × V) →L[ℝ] ParamEnv nx nu np ny L :=
    (ContinuousLinearMap.fst ℝ P V).prod
      ((0 : (P × V) →L[ℝ] EuclideanSpace ℝ (Fin nx)).prod
        ((0 : (P × V) →L[ℝ] (Fin L → EuclideanSpace ℝ (Fin nu))).prod
          (ContinuousLinearMap.snd ℝ P V)))
  let Φ : ParamEnv nx nu np ny L → ℝ := fun z ↦ ‖fderiv ℝ F2 z‖ * ‖embL‖
  have hΦ_cont : Continuous Φ :=
    ((hF2_cd.continuous_fderiv one_ne_zero).norm).mul continuous_const
  let box : ℝ → ℝ → Set (ParamEnv nx nu np ny L) := fun M ν ↦
    Metric.closedBall dyn.trueParam (max ν 0) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) (max M 0) ×ˢ
      (Set.univ.pi fun _ : Fin L ↦ dyn.ctrlSet) ×ˢ
      Metric.closedBall (0 : V) (max ν 0)
  have hbox_comp : ∀ M ν, IsCompact (box M ν) := fun M ν ↦
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ ↦ dyn.ctrlSet_compact).prod (isCompact_closedBall _ _)))
  let K : ℝ → ℝ → ℝ := fun M ν ↦ max 0 (sSup (Φ '' box M ν))
  refine ⟨K, fun M ν ↦ le_max_left 0 _, fun M ν₁ ν₂ hν ↦ ?_, ?_⟩
  · have hsub : box M ν₁ ⊆ box M ν₂ := by
      intro z hz
      exact ⟨Metric.closedBall_subset_closedBall (max_le_max hν le_rfl) hz.1,
        hz.2.1, hz.2.2.1,
        Metric.closedBall_subset_closedBall (max_le_max hν le_rfl) hz.2.2.2⟩
    rcases (Φ '' box M ν₁).eq_empty_or_nonempty with hemp | hne
    · simp only [K, hemp, Real.sSup_empty, max_self, le_max_left]
    · exact max_le_max le_rfl
        (csSup_le_csSup ((hbox_comp M ν₂).image hΦ_cont).bddAbove
          hne (Set.image_mono hsub))
  · intro M ν hν xInit hxInit uSeq huSeq vSeq hvSeq p hp v
    have hM_nonneg : 0 ≤ M := (norm_nonneg xInit).trans hxInit
    let slice : P × V → (P →L[ℝ] (P →L[ℝ] ℝ)) := fun pair ↦ F2 (pair.1, xInit, uSeq, pair.2)
    have hslice_deriv : ∀ pair : P × V,
        HasFDerivAt slice ((fderiv ℝ F2 (pair.1, xInit, uSeq, pair.2)).comp embL) pair :=
      fun pair ↦ by
        have harg : HasFDerivAt (fun w : P × V ↦ (w.1, xInit, uSeq, w.2)) embL pair :=
          (hasFDerivAt_fst.prodMk ((hasFDerivAt_const xInit pair).prodMk
            ((hasFDerivAt_const uSeq pair).prodMk hasFDerivAt_snd)))
        exact (hF2_diff _).hasFDerivAt.comp pair harg
    let dom : Set (P × V) := Metric.closedBall dyn.trueParam ν ×ˢ Metric.closedBall (0 : V) ν
    have hdom_conv : Convex ℝ dom := (convex_closedBall _ _).prod (convex_closedBall _ _)
    have hbound : ∀ pair ∈ dom, ‖fderiv ℝ slice pair‖ ≤ K M ν := fun pair hpair ↦ by
      have hz_mem : (pair.1, xInit, uSeq, pair.2) ∈ box M ν := by
        refine ⟨?_, ?_, fun j _ ↦ huSeq j, ?_⟩
        · simpa [max_eq_left hν] using hpair.1
        · rw [Metric.mem_closedBall, dist_zero_right, max_eq_left hM_nonneg]
          exact hxInit
        · simpa [max_eq_left hν] using hpair.2
      rw [(hslice_deriv pair).fderiv]
      calc ‖(fderiv ℝ F2 (pair.1, xInit, uSeq, pair.2)).comp embL‖
          ≤ ‖fderiv ℝ F2 (pair.1, xInit, uSeq, pair.2)‖ * ‖embL‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = Φ (pair.1, xInit, uSeq, pair.2) := rfl
        _ ≤ sSup (Φ '' box M ν) :=
            le_csSup ((hbox_comp M ν).image hΦ_cont).bddAbove
              (Set.mem_image_of_mem Φ hz_mem)
        _ ≤ K M ν := le_max_right 0 _
    have hp_dom : (p, vSeq) ∈ dom :=
      ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hvSeq⟩
    have h0_dom : (dyn.trueParam, (0 : V)) ∈ dom :=
      ⟨Metric.mem_closedBall_self hν, Metric.mem_closedBall_self hν⟩
    have hlip := hdom_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun pair _ ↦ (hslice_deriv pair).differentiableAt) hbound h0_dom hp_dom
    have hdist_le : ‖(p, vSeq) - (dyn.trueParam, (0 : V))‖ ≤ ν := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simpa only [Prod.fst_sub, ← dist_eq_norm, Metric.mem_closedBall] using hp
      · simpa only [Prod.snd_sub, sub_zero] using hvSeq
    have hop_le : ‖slice (p, vSeq) - slice (dyn.trueParam, (0 : V))‖ ≤ K M ν * ν :=
      hlip.trans (mul_le_mul_of_nonneg_left hdist_le (le_max_left 0 _))
    have h_eq1 : slice (p, vSeq) = fderiv ℝ (fderiv ℝ (cumulativeError dyn θ xInit uSeq vSeq)) p :=
      cumulativeErrorSndDeriv_eq_fderiv dyn θ xInit uSeq vSeq p
    have h_eq0 : slice (dyn.trueParam, (0 : V)) =
        fderiv ℝ (fderiv ℝ (noiseFreeError dyn θ xInit uSeq)) dyn.trueParam := by
      have hnf : noiseFreeError dyn θ xInit uSeq = cumulativeError dyn θ xInit uSeq 0 := by
        funext q; exact noiseFreeError_def dyn θ xInit uSeq q
      rw [hnf]
      exact cumulativeErrorSndDeriv_eq_fderiv dyn θ xInit uSeq 0 dyn.trueParam
    rw [← h_eq1, ← h_eq0]
    calc |slice (p, vSeq) v v - slice (dyn.trueParam, (0 : V)) v v|
        = ‖((slice (p, vSeq) - slice (dyn.trueParam, (0 : V))) v) v‖ := by
          rw [Real.norm_eq_abs, sub_apply, sub_apply]
      _ ≤ ‖(slice (p, vSeq) - slice (dyn.trueParam, (0 : V))) v‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖slice (p, vSeq) - slice (dyn.trueParam, (0 : V))‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ ((K M ν * ν) * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hop_le (norm_nonneg v))
            (norm_nonneg v)
      _ = K M ν * ν * ‖v‖ ^ 2 := by ring

/-- **Proposition 4.3 (`prop:existence_uniqueness`, strong convexity and uniqueness)**:
under $L$-step observability after feedback (`as:observability_feedback`), there exists
$K(M, \nu) \ge 0$ non-decreasing in $\nu$ such that whenever $K(M, \nu)\nu < \bar{\delta}$
(`eq:neighhood_eps`), for every $x_{\mathrm{init}} \in \widebar{B}(0, M)$,
$u_{\mathrm{seq}} \in \mathcal{U}^L$ satisfying $\mathcal{O}(\bar{p}, x_{\mathrm{init}},
u_{\mathrm{seq}}) \succeq \bar{\delta} I$, and $\Vert v_{\mathrm{seq}} \Vert \le \nu$, the noisy
MHPE objective `cumulativeError` is $(\bar{\delta} - K(M, \nu)\nu)$-strongly convex on
$\widebar{B}(\bar{p}, \nu)$ and admits a unique minimizer $p^*_{t,\nu}$ on
$\widebar{B}(\bar{p}, \nu)$. -/
theorem exists_lipschitzBound_strongConvex_and_unique_mhpe_minimizer
    (dyn : ParamDynamics nx nu np ny) (θ : PenaltyFunction np dyn.paramSet) (L : ℕ) :
    ∃ (K : ℝ → ℝ → ℝ),
      (∀ M ν, 0 ≤ K M ν) ∧
      (∀ M ν₁ ν₂, ν₁ ≤ ν₂ → K M ν₁ ≤ K M ν₂) ∧
      ∀ {M δbar ν : ℝ}, 0 < δbar → 0 < ν → K M ν * ν < δbar →
        ∀ {xInit : EuclideanSpace ℝ (Fin nx)}, ‖xInit‖ ≤ M →
        ∀ {uSeq : Fin L → EuclideanSpace ℝ (Fin nu)}, (∀ j, uSeq j ∈ dyn.ctrlSet) →
        (observabilityGramian dyn xInit uSeq dyn.trueParam -
          δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef →
        ∀ {vSeq : Fin L → EuclideanSpace ℝ (Fin ny)}, ‖vSeq‖ ≤ ν →
        StrongConvexOn (Metric.closedBall dyn.trueParam ν) (δbar - K M ν * ν)
          (cumulativeError dyn θ xInit uSeq vSeq) ∧
        ∃! pstar : EuclideanSpace ℝ (Fin np),
          pstar ∈ Metric.closedBall dyn.trueParam ν ∧
          IsMinOn (cumulativeError dyn θ xInit uSeq vSeq)
            (Metric.closedBall dyn.trueParam ν) pstar := by
  obtain ⟨K, hK_nonneg, hK_mono, hK_lip⟩ := exists_secondDeriv_lipschitzBound dyn θ L
  refine ⟨K, hK_nonneg, hK_mono, ?_⟩
  intro M δbar ν _hδ hν hK_cond xInit hxInit uSeq huSeq hgram vSeq hvSeq
  let m : ℝ := δbar - K M ν * ν
  have hm : 0 < m := sub_pos.mpr hK_cond
  have hC_cd : ContDiff ℝ 2 (cumulativeError dyn θ xInit uSeq vSeq) :=
    (contDiff_cumulativeError_param dyn θ xInit uSeq vSeq).of_le (by decide)
  have hCbar_cd : ContDiffAt ℝ 2 (noiseFreeError dyn θ xInit uSeq) dyn.trueParam :=
    ((contDiff_noiseFreeError_param dyn θ xInit uSeq).of_le (by decide)).contDiffAt
  have hCbar_psd : (Optimization.hessianMatrix (noiseFreeError dyn θ xInit uSeq) dyn.trueParam -
      δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef := by
    rw [hessianMatrix_noiseFreeError_trueParam, add_sub_right_comm]
    exact hgram.add (hessianMatrix_penalty_posSemidef dyn θ dyn.trueParam)
  have hC_hess : ∀ p ∈ Metric.closedBall dyn.trueParam ν,
      (Optimization.hessianMatrix (cumulativeError dyn θ xInit uSeq vSeq) p -
        m • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef := by
    intro p hp
    rw [hessianMatrix_sub_smul_posSemidef_iff (hC_cd.contDiffAt (x := p)) m]
    intro v
    have h1 := (hessianMatrix_sub_smul_posSemidef_iff hCbar_cd δbar).mp hCbar_psd v
    have h2 := (abs_le.mp (hK_lip hν.le hxInit huSeq hvSeq p hp v)).1
    dsimp only [m]
    linarith
  have hC_sc : StrongConvexOn (Metric.closedBall dyn.trueParam ν) m
      (cumulativeError dyn θ xInit uSeq vSeq) :=
    strongConvexOn_of_hessianMatrix_sub_posSemidef
      (convex_closedBall dyn.trueParam ν) hC_cd hC_hess
  exact ⟨hC_sc, existsUnique_isMinOn_of_strongConvexOn_compact
    (isCompact_closedBall dyn.trueParam ν) (Metric.nonempty_closedBall.mpr hν.le)
    hm hC_sc hC_cd.continuous.continuousOn⟩

/-- **Proposition 4.3 (`prop:existence_uniqueness`, local existence and uniqueness)**:
under $L$-step observability after feedback (`as:observability_feedback`), there exists
$K(M, \nu) \ge 0$ non-decreasing in $\nu$ such that whenever $K(M, \nu)\nu < \bar{\delta}$
(`eq:neighhood_eps`), for every $x_{\mathrm{init}} \in \widebar{B}(0, M)$,
$u_{\mathrm{seq}} \in \mathcal{U}^L$ satisfying $\mathcal{O}(\bar{p}, x_{\mathrm{init}},
u_{\mathrm{seq}}) \succeq \bar{\delta} I$, and $\Vert v_{\mathrm{seq}} \Vert \le \nu$, the noisy
MHPE objective `cumulativeError` admits a unique minimizer $p^*_{t,\nu}$ on
$\widebar{B}(\bar{p}, \nu)$. -/
theorem exists_lipschitzBound_and_unique_mhpe_minimizer (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) (L : ℕ) :
    ∃ (K : ℝ → ℝ → ℝ),
      (∀ M ν, 0 ≤ K M ν) ∧
      (∀ M ν₁ ν₂, ν₁ ≤ ν₂ → K M ν₁ ≤ K M ν₂) ∧
      ∀ {M δbar ν : ℝ}, 0 < δbar → 0 < ν → K M ν * ν < δbar →
        ∀ {xInit : EuclideanSpace ℝ (Fin nx)}, ‖xInit‖ ≤ M →
        ∀ {uSeq : Fin L → EuclideanSpace ℝ (Fin nu)}, (∀ j, uSeq j ∈ dyn.ctrlSet) →
        (observabilityGramian dyn xInit uSeq dyn.trueParam -
          δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef →
        ∀ {vSeq : Fin L → EuclideanSpace ℝ (Fin ny)}, ‖vSeq‖ ≤ ν →
        ∃! pstar : EuclideanSpace ℝ (Fin np),
          pstar ∈ Metric.closedBall dyn.trueParam ν ∧
          IsMinOn (cumulativeError dyn θ xInit uSeq vSeq)
            (Metric.closedBall dyn.trueParam ν) pstar := by
  obtain ⟨K, hK_nonneg, hK_mono, hK_res⟩ :=
    exists_lipschitzBound_strongConvex_and_unique_mhpe_minimizer dyn θ L
  refine ⟨K, hK_nonneg, hK_mono, ?_⟩
  intro M δbar ν hδ hν hK xInit hx uSeq hu hgram vSeq hv
  exact (hK_res (M := M) hδ hν hK hx hu hgram hv).2

end LocalExistenceUniqueness

/-! ### 2. Repaired Interior Strict and Isolated Local Optimality -/

section RepairedInteriorOptimality

/-- **Repaired interior strict local optimality for Proposition 4.3 (`prop:existence_uniqueness`)**:
whenever a strongly convex objective $F$ on $\widebar{B}(\bar{p}, \nu)$ attains its constrained
minimum at an **interior** point $p^* \in B(\bar{p}, \nu)$, $p^*$ is an unconstrained local
minimizer on the whole space and strictly minimizes $F$ on $B(\bar{p}, \nu)$. -/
theorem isStrictLocalMin_mhpe_of_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {pbar pstar : E} {ν m : ℝ} (hm : 0 < m)
    (hF_sc : StrongConvexOn (Metric.closedBall pbar ν) m F)
    (hpstar_ball : pstar ∈ Metric.ball pbar ν)
    (hpstar_min : IsMinOn F (Metric.closedBall pbar ν) pstar) :
    IsLocalMin F pstar ∧ ∀ q ∈ Metric.ball pbar ν, q ≠ pstar → F pstar < F q := by
  refine ⟨?_, ?_⟩
  · rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    exact ⟨Metric.ball pbar ν, Metric.isOpen_ball.mem_nhds hpstar_ball,
      fun q hq ↦ hpstar_min (Metric.ball_subset_closedBall hq)⟩
  · intro q hq hq_ne
    have hstrict := (hF_sc.strictConvexOn hm).2
      (Metric.ball_subset_closedBall hpstar_ball) (Metric.ball_subset_closedBall hq)
      hq_ne.symm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid_mem : (1 / 2 : ℝ) • pstar + (1 / 2 : ℝ) • q ∈ Metric.closedBall pbar ν :=
      hF_sc.1 (Metric.ball_subset_closedBall hpstar_ball) (Metric.ball_subset_closedBall hq)
        (by norm_num) (by norm_num) (by norm_num)
    have hmid_ge : F pstar ≤ F ((1 / 2 : ℝ) • pstar + (1 / 2 : ℝ) • q) := hpstar_min hmid_mem
    simp only [smul_eq_mul] at hstrict
    linarith

/-- Interior constrained minimizer $p^* \in B(\bar{p}, \nu)$ of a strongly convex objective is a
strict local minimizer on `Set.univ` in the sense of `Optimization.IsStrictLocalMinOn`. -/
theorem isStrictLocalMinOn_mhpe_of_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {pbar pstar : E} {ν m : ℝ} (hm : 0 < m)
    (hF_sc : StrongConvexOn (Metric.closedBall pbar ν) m F)
    (hpstar_ball : pstar ∈ Metric.ball pbar ν)
    (hpstar_min : IsMinOn F (Metric.closedBall pbar ν) pstar) :
    Optimization.IsStrictLocalMinOn F Set.univ pstar := by
  refine ⟨trivial, ?_⟩
  rw [Filter.eventually_iff_exists_mem]
  exact ⟨Metric.ball pbar ν, Metric.isOpen_ball.mem_nhds hpstar_ball,
    fun q hq _ hne ↦ (isStrictLocalMin_mhpe_of_mem_ball hm hF_sc hpstar_ball hpstar_min).2 q hq hne⟩

/-- Interior constrained minimizer $p^* \in B(\bar{p}, \nu)$ of a strongly convex objective is an
isolated local minimizer on `Set.univ` in the sense of `Optimization.IsIsolatedLocalMinOn`. -/
theorem isIsolatedLocalMinOn_mhpe_of_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {pbar pstar : E} {ν m : ℝ} (hm : 0 < m)
    (hF_sc : StrongConvexOn (Metric.closedBall pbar ν) m F)
    (hpstar_ball : pstar ∈ Metric.ball pbar ν)
    (hpstar_min : IsMinOn F (Metric.closedBall pbar ν) pstar) :
    Optimization.IsIsolatedLocalMinOn F Set.univ pstar := by
  have hstrict := isStrictLocalMinOn_mhpe_of_mem_ball hm hF_sc hpstar_ball hpstar_min
  refine ⟨trivial, hstrict.isLocalMinOn, ?_⟩
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball pbar ν, Metric.isOpen_ball.mem_nhds hpstar_ball, fun q hq _ hq_loc ↦ ?_⟩
  by_contra hq_ne
  have hlt : F pstar < F q :=
    (isStrictLocalMin_mhpe_of_mem_ball hm hF_sc hpstar_ball hpstar_min).2 q hq hq_ne
  have hq_nhds : ∀ᶠ z in 𝓝 q, F q ≤ F z := by
    rw [IsLocalMinOn, IsMinFilter, nhdsWithin_univ] at hq_loc
    exact hq_loc
  have ht_tend : Tendsto (fun t : ℝ ↦ (1 - t) • q + t • pstar) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • q + t • pstar) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hcw : Tendsto (fun t : ℝ ↦ (1 - t) • q + t • pstar) (𝓝[>] (0 : ℝ))
        (𝓝 ((1 - (0 : ℝ)) • q + (0 : ℝ) • pstar)) :=
      hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using hcw
  have hself : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt1_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, ht_ge, ht_pos, ht_lt1⟩ :=
    ((ht_tend.eventually hq_nhds).and (hself.and hlt1_ev)).exists
  have hsc_t := (hF_sc.strictConvexOn hm).2
    (Metric.ball_subset_closedBall hq) (Metric.ball_subset_closedBall hpstar_ball) hq_ne
    (sub_pos.mpr ht_lt1) ht_pos (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hsc_t
  nlinarith

/-- Specialization of the repaired interior local-optimality conclusions of Proposition 4.3
(`prop:existence_uniqueness`) directly to the noisy MHPE objective
`cumulativeError dyn θ xInit uSeq vSeq` when $p^*_{t,\nu} \in B(\bar{p}, \nu)$. -/
theorem isStrictLocalMin_cumulativeError_of_mem_ball {nx nu np ny : ℕ}
    (dyn : ParamDynamics nx nu np ny) (θ : PenaltyFunction np dyn.paramSet)
    {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (vSeq : Fin L → EuclideanSpace ℝ (Fin ny))
    {pstar : EuclideanSpace ℝ (Fin np)} {ν m : ℝ} (hm : 0 < m)
    (hF_sc : StrongConvexOn (Metric.closedBall dyn.trueParam ν) m
      (cumulativeError dyn θ xInit uSeq vSeq))
    (hpstar_ball : pstar ∈ Metric.ball dyn.trueParam ν)
    (hpstar_min : IsMinOn (cumulativeError dyn θ xInit uSeq vSeq)
      (Metric.closedBall dyn.trueParam ν) pstar) :
    IsLocalMin (cumulativeError dyn θ xInit uSeq vSeq) pstar ∧
      (∀ q ∈ Metric.ball dyn.trueParam ν, q ≠ pstar →
        cumulativeError dyn θ xInit uSeq vSeq pstar <
          cumulativeError dyn θ xInit uSeq vSeq q) ∧
      Optimization.IsStrictLocalMinOn (cumulativeError dyn θ xInit uSeq vSeq) Set.univ pstar ∧
      Optimization.IsIsolatedLocalMinOn (cumulativeError dyn θ xInit uSeq vSeq) Set.univ pstar :=
  ⟨(isStrictLocalMin_mhpe_of_mem_ball hm hF_sc hpstar_ball hpstar_min).1,
   (isStrictLocalMin_mhpe_of_mem_ball hm hF_sc hpstar_ball hpstar_min).2,
   isStrictLocalMinOn_mhpe_of_mem_ball hm hF_sc hpstar_ball hpstar_min,
   isIsolatedLocalMinOn_mhpe_of_mem_ball hm hF_sc hpstar_ball hpstar_min⟩

/-- **Repaired Proposition 4.3 (`prop:existence_uniqueness`)**: combining
`exists_lipschitzBound_strongConvex_and_unique_mhpe_minimizer` with
`isStrictLocalMin_cumulativeError_of_mem_ball`, there exists $K(M, \nu) \ge 0$ non-decreasing
in $\nu$ such that whenever $K(M, \nu)\nu < \bar{\delta}$, `cumulativeError` is
$(\bar{\delta} - K(M, \nu)\nu)$-strongly convex on $\widebar{B}(\bar{p}, \nu)$ and admits a
unique constrained minimizer $p^*_{t,\nu} \in \widebar{B}(\bar{p}, \nu)$, and whenever any
constrained minimizer $p^*$ lies in the interior $B(\bar{p}, \nu)$ (in particular $p^*_{t,\nu}$),
it satisfies `IsLocalMin`, strict minimality on $B(\bar{p}, \nu)$,
`Optimization.IsStrictLocalMinOn ... Set.univ`, and
`Optimization.IsIsolatedLocalMinOn ... Set.univ`. -/
theorem prop_existence_uniqueness_repaired {nx nu np ny : ℕ}
    (dyn : ParamDynamics nx nu np ny) (θ : PenaltyFunction np dyn.paramSet) (L : ℕ) :
    ∃ (K : ℝ → ℝ → ℝ),
      (∀ M ν, 0 ≤ K M ν) ∧
      (∀ M ν₁ ν₂, ν₁ ≤ ν₂ → K M ν₁ ≤ K M ν₂) ∧
      ∀ {M δbar ν : ℝ}, 0 < δbar → 0 < ν → K M ν * ν < δbar →
        ∀ {xInit : EuclideanSpace ℝ (Fin nx)}, ‖xInit‖ ≤ M →
        ∀ {uSeq : Fin L → EuclideanSpace ℝ (Fin nu)}, (∀ j, uSeq j ∈ dyn.ctrlSet) →
        (observabilityGramian dyn xInit uSeq dyn.trueParam -
          δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef →
        ∀ {vSeq : Fin L → EuclideanSpace ℝ (Fin ny)}, ‖vSeq‖ ≤ ν →
        StrongConvexOn (Metric.closedBall dyn.trueParam ν) (δbar - K M ν * ν)
          (cumulativeError dyn θ xInit uSeq vSeq) ∧
        (∃! pstar : EuclideanSpace ℝ (Fin np),
          pstar ∈ Metric.closedBall dyn.trueParam ν ∧
          IsMinOn (cumulativeError dyn θ xInit uSeq vSeq)
            (Metric.closedBall dyn.trueParam ν) pstar) ∧
        ∀ pstar : EuclideanSpace ℝ (Fin np),
          pstar ∈ Metric.ball dyn.trueParam ν →
          IsMinOn (cumulativeError dyn θ xInit uSeq vSeq)
            (Metric.closedBall dyn.trueParam ν) pstar →
          IsLocalMin (cumulativeError dyn θ xInit uSeq vSeq) pstar ∧
          (∀ q ∈ Metric.ball dyn.trueParam ν, q ≠ pstar →
            cumulativeError dyn θ xInit uSeq vSeq pstar <
              cumulativeError dyn θ xInit uSeq vSeq q) ∧
          Optimization.IsStrictLocalMinOn (cumulativeError dyn θ xInit uSeq vSeq) Set.univ
            pstar ∧
          Optimization.IsIsolatedLocalMinOn (cumulativeError dyn θ xInit uSeq vSeq) Set.univ
            pstar := by
  obtain ⟨K, hK_nonneg, hK_mono, hK_res⟩ :=
    exists_lipschitzBound_strongConvex_and_unique_mhpe_minimizer dyn θ L
  refine ⟨K, hK_nonneg, hK_mono, ?_⟩
  intro M δbar ν hδ hν hK xInit hx uSeq hu hgram vSeq hv
  obtain ⟨h_sc, h_uniq⟩ := hK_res (M := M) hδ hν hK hx hu hgram hv
  exact ⟨h_sc, h_uniq, fun pstar hpstar_ball hpstar_min ↦
    isStrictLocalMin_cumulativeError_of_mem_ball dyn θ xInit uSeq vSeq (sub_pos.mpr hK)
      h_sc hpstar_ball hpstar_min⟩

end RepairedInteriorOptimality

/-! ### 3. Fast Estimation Algorithm (Section 4.2) -/

section FastEstimationAlgorithm

variable {nx nu np ny : ℕ}

/-- **Assumption 4.2 (`as:opti_algo`, `eq:opti_algo_convergence`)**: there exist $\bar{r} > 0$ and
$\gamma > 0$ such that for any $t \ge L - 1$, whenever $\Vert v_{t,L} \Vert \le \nu$ and a local
MHPE minimizer $p^*_t \in \widebar{B}(\bar{p}, \nu)$ exists, the iterative optimization update
$\psi_t$ contracts toward $p^*_t$ on $\widebar{B}(\bar{p}, \bar{r})$:
$\Vert \psi_t(p) - p^*_t \Vert \le \gamma \Vert p - p^*_t \Vert$. -/
def FastOptimizerAssump (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) (L : ℕ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin L → EuclideanSpace ℝ (Fin nu)) →
      (Fin L → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (rbar γ ν : ℝ) : Prop :=
  0 < rbar ∧ 0 < γ ∧
  ∀ (t : ℕ), L - 1 ≤ t →
    ∀ (xInit : EuclideanSpace ℝ (Fin nx))
      (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
      (vSeq : Fin L → EuclideanSpace ℝ (Fin ny))
      (pstar : EuclideanSpace ℝ (Fin np)),
      ‖vSeq‖ ≤ ν →
      pstar ∈ Metric.closedBall dyn.trueParam ν →
      IsMinOn (cumulativeError dyn θ xInit uSeq vSeq)
        (Metric.closedBall dyn.trueParam ν) pstar →
      ∀ p ∈ Metric.closedBall dyn.trueParam rbar,
        ‖ψ t xInit uSeq vSeq p - pstar‖ ≤ γ * ‖p - pstar‖

/-- Definitional characterization of `FastOptimizerAssump`. -/
theorem fastOptimizerAssump_def (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) (L : ℕ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin L → EuclideanSpace ℝ (Fin nu)) →
      (Fin L → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (rbar γ ν : ℝ) :
    FastOptimizerAssump dyn θ L ψ rbar γ ν =
      (0 < rbar ∧ 0 < γ ∧
      ∀ (t : ℕ), L - 1 ≤ t →
        ∀ (xInit : EuclideanSpace ℝ (Fin nx))
          (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
          (vSeq : Fin L → EuclideanSpace ℝ (Fin ny))
          (pstar : EuclideanSpace ℝ (Fin np)),
          ‖vSeq‖ ≤ ν →
          pstar ∈ Metric.closedBall dyn.trueParam ν →
          IsMinOn (cumulativeError dyn θ xInit uSeq vSeq)
            (Metric.closedBall dyn.trueParam ν) pstar →
          ∀ p ∈ Metric.closedBall dyn.trueParam rbar,
            ‖ψ t xInit uSeq vSeq p - pstar‖ ≤ γ * ‖p - pstar‖) := rfl

/-- **Equation `eq:online_estimate`**: recursive online parameter estimate $\hat{p}_t$ defined
without requiring $p^*_t$ to exist, initialized at $\hat{p}_{L-1} = \hat{p}_{\mathrm{init}}$ and
updated via $\hat{p}_{t+1} = \psi_t(\hat{p}_t)$ for $t \ge L - 1$. -/
def fastMHPEEstimate {L : ℕ}
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin L → EuclideanSpace ℝ (Fin nu)) →
      (Fin L → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInit : ℕ → EuclideanSpace ℝ (Fin nx))
    (uSeq : ℕ → Fin L → EuclideanSpace ℝ (Fin nu))
    (vSeq : ℕ → Fin L → EuclideanSpace ℝ (Fin ny))
    (pHatInit : EuclideanSpace ℝ (Fin np)) : ℕ → EuclideanSpace ℝ (Fin np)
  | 0 => pHatInit
  | t + 1 =>
    if L - 1 ≤ t then
      ψ t (xInit t) (uSeq t) (vSeq t)
        (fastMHPEEstimate ψ xInit uSeq vSeq pHatInit t)
    else
      pHatInit

/-- For any $t \le L - 1$ (in particular $t = L - 1$), `fastMHPEEstimate` equals `pHatInit`. -/
theorem fastMHPEEstimate_eq_init {L : ℕ}
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin L → EuclideanSpace ℝ (Fin nu)) →
      (Fin L → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInit : ℕ → EuclideanSpace ℝ (Fin nx))
    (uSeq : ℕ → Fin L → EuclideanSpace ℝ (Fin nu))
    (vSeq : ℕ → Fin L → EuclideanSpace ℝ (Fin ny))
    (pHatInit : EuclideanSpace ℝ (Fin np)) {t : ℕ} (ht : t ≤ L - 1) :
    fastMHPEEstimate ψ xInit uSeq vSeq pHatInit t = pHatInit := by
  cases t with
  | zero => rfl
  | succ s =>
    have hns : ¬ L - 1 ≤ s := by omega
    simp [fastMHPEEstimate, hns]

/-- One-step recursion $\hat{p}_{t+1} = \psi_t(\hat{p}_t)$ for $t \ge L - 1$
(`eq:online_estimate`). -/
theorem fastMHPEEstimate_succ_of_ge {L : ℕ}
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin L → EuclideanSpace ℝ (Fin nu)) →
      (Fin L → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInit : ℕ → EuclideanSpace ℝ (Fin nx))
    (uSeq : ℕ → Fin L → EuclideanSpace ℝ (Fin nu))
    (vSeq : ℕ → Fin L → EuclideanSpace ℝ (Fin ny))
    (pHatInit : EuclideanSpace ℝ (Fin np)) {t : ℕ} (ht : L - 1 ≤ t) :
    fastMHPEEstimate ψ xInit uSeq vSeq pHatInit (t + 1) =
      ψ t (xInit t) (uSeq t) (vSeq t)
        (fastMHPEEstimate ψ xInit uSeq vSeq pHatInit t) := by
  simp [fastMHPEEstimate, ht]

end FastEstimationAlgorithm

end Papers.arxiv_2303_13993

end
