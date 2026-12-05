module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.Algorithm
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Convergence Support Identification and Asymptotic Unit Step Size

Formalizes the first part of Section 5 of Wu–Pan–Yang (`arXiv:2312.15718v1`),
establishing:

- **Lemma 5.1** (`lemma_Fxk_i`, `lemma_Fxk_ii`, `lemma_Fxk_iii`): piecewise sufficient descent
  `\eqref{sufficient-descent}` (`main.tex:740`), vanishing step residuals `‖x^k - x̄^k‖ → 0` and
  `‖d^k‖ → 0` on Newton steps, and nonemptiness, compactness, and `L`-stationarity of the cluster
  set `Γ(x⁰) = Optimization.clusterSet x`.
- **Proposition 5.1** (`prop_supp`): finite-time support stabilization (`T_k = T̄_k = T`,
  `S_k = S̄_k = S`, hence `SwitchCond` holds for all `k > k̄` and `Π_k = Π_*`), plus limit support
  and first-order optimality `-∇f(x*) ∈ N_{Π_*}(x*)` on `clusterSet x`.
- **Assumption 5.1 & Lemma 5.2** (`HessianLipAssm`, `unit_step`, `unit_step_hessApprox1`,
  `unit_step_hessApprox2`, `unit_step_hessApprox3`): under local Lipschitz continuity of `∇²f` on
  an open neighborhood of `clusterSet x` (and `G_k ⪰ ∇²f(x^k)`, which holds for all three
  Hessian approximations `G_k^1, G_k^2, G_k^3`), the Newton line-search step size satisfies
  `α_k = 1` (`t_k = 0`, `x^{k+1} = y^k`) for all sufficiently large `k`.

## Source correspondence

Formalizes Lemma `\ref{lemma-Fxk}`, Proposition `\ref{prop-supp}`, `\eqref{def-psi}`,
Assumption `\ref{ass-Lip}`, and Lemma `\ref{unit-step}` from `main.tex` (L732–852).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream Section 5 notes.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_15718

/-! ### Shared Section 5 Variational, Matrix, and Polyhedral Helpers -/

section Section5Helpers

private theorem l0Norm_le_of_supp_subset_s5 {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (h : suppFinset x ⊆ suppFinset y) :
    (EuclideanSpace.l0Norm x : ℝ) ≤ (EuclideanSpace.l0Norm y : ℝ) := by
  exact_mod_cast (by rw [← card_suppFinset, ← card_suppFinset]; exact Finset.card_le_card h)

private theorem eventually_suppFinset_subset_self_s5 {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ∀ᶠ y in 𝓝 z, suppFinset z ⊆ suppFinset y := by
  have hcoord : ∀ i : Fin m, ∀ᶠ y in 𝓝 z, z i ≠ 0 → y i ≠ 0 := fun i ↦
    if hzi : z i = 0 then Eventually.of_forall fun _ h ↦ False.elim (h hzi)
    else ((EuclideanSpace.proj i).continuous.continuousAt.eventually_ne hzi).mono fun _ h _ ↦ h
  exact (Filter.eventually_all.mpr hcoord).mono fun y hy i hi ↦
    mem_suppFinset_iff.mpr (hy i (mem_suppFinset_iff.mp hi))

private theorem eventually_suppFinset_subset_s5 {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ y in 𝓝 z,
      suppFinset z ⊆ suppFinset y ∧
        suppFinset (matMulLin B z) ⊆ suppFinset (matMulLin B y) :=
  (eventually_suppFinset_subset_self_s5 z).and
    ((matMulLin B).continuous.continuousAt.eventually
      (eventually_suppFinset_subset_self_s5 (matMulLin B z)))

private theorem coord_abs_sub_le_norm {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |x i - y i| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

/-- Spectral-norm operator bound `‖Matrix.toEuclideanLin G v‖ ≤ ‖G‖ * ‖v‖`. -/
theorem norm_toEuclideanLin_le_opNorm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin G v‖ ≤ ‖G‖ * ‖v‖ := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) G v, ← Matrix.l2_opNorm_toEuclideanCLM G]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) G).le_opNorm v

/-- Normal-cone characterization of `ζ ∈ innerLimitingSubdiff (ThetaFun f PiSet xk Gk) z` when
`PiSet = PiMap B l u xk` and `Gk` is symmetric. -/
theorem mem_normalCone_of_mem_innerLimitingSubdiff_thetaFun {p n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u xk : EuclideanSpace ℝ (Fin n)) {Gk : Matrix (Fin n) (Fin n) ℝ} (hGk : Gk.IsSymm)
    {z ζ : EuclideanSpace ℝ (Fin n)}
    (hζ : ζ ∈ VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk) z) :
    ζ - (gradMap f xk + (Matrix.toEuclideanLin Gk) (z - xk)) ∈
      Optimization.normalCone (PiMap B l u xk) z := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    f xk + ⟪gradMap f xk, w - xk⟫_ℝ +
      (1 / 2 : ℝ) * ⟪w - xk, (Matrix.toEuclideanLin Gk) (w - xk)⟫_ℝ
  have hfd : ∀ w, HasFDerivAt q
      (innerSL ℝ (gradMap f xk + (Matrix.toEuclideanLin Gk) (w - xk))) w := fun w ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hGk)
    have hrem : ∀ h, q (w + h) - q w -
        (innerSL ℝ (gradMap f xk + (Matrix.toEuclideanLin Gk) (w - xk))) h =
        (1 / 2 : ℝ) * ⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ := fun h ↦ by
      simp only [q, show (w + h) - xk = (w - xk) + h by abel, map_add, inner_add_left,
        inner_add_right, add_apply, innerSL_apply_apply ℝ]
      rw [real_inner_comm ((Matrix.toEuclideanLin Gk) (w - xk)) h, hsym (w - xk) h]; ring
    simp_rw [hrem]; rw [Asymptotics.isLittleO_iff]; intro c hc
    let C : ℝ := (1 / 2 : ℝ) * (‖Gk‖ + 1)
    refine Metric.eventually_nhds_iff_ball.mpr ⟨c / C, div_pos hc (by positivity), fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcs : |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ| ≤ ‖Gk‖ * ‖h‖ * ‖h‖ := calc
      |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ|
          ≤ ‖h‖ * (‖Gk‖ * ‖h‖) := (abs_real_inner_le_norm h _).trans
              (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm Gk h) (norm_nonneg h))
      _ = ‖Gk‖ * ‖h‖ * ‖h‖ := by ring
    calc (1 / 2 : ℝ) * |⟪h, (Matrix.toEuclideanLin Gk) h⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖Gk‖ * ‖h‖ * ‖h‖) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ C * (‖h‖ * ‖h‖) := by dsimp [C]; nlinarith [sq_nonneg ‖h‖]
      _ ≤ C * (c / C * ‖h‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)) (by positivity)
      _ = c * ‖h‖ := by field_simp [show C ≠ 0 by positivity]
  have hcont : ContinuousAt (fderiv ℝ q) z := by
    have hfd_eq : fderiv ℝ q = fun w ↦ (innerSL ℝ) (gradMap f xk +
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Gk (w - xk)) := by
      ext1 w; rw [(hfd w).fderiv, Matrix.toEuclideanCLM_apply (𝕜 := ℝ) Gk (w - xk)]
    rw [hfd_eq]
    exact ((innerSL ℝ).continuous.comp (continuous_const.add
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Gk).continuous.comp
        (continuous_id.sub continuous_const)))).continuousAt
  rw [show ThetaFun f (PiMap B l u xk) xk Gk =
      fun w ↦ VariationalAnalysis.charIndicator (PiMap B l u xk) w + (q w : EReal) from
      funext fun w ↦ by rw [thetaFun_def, add_comm],
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hfd z)
      (Filter.Eventually.of_forall fun w ↦ (hfd w).differentiableAt) hcont, ← map_sub,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
      (isClosed_PiMap B l u xk),
    ← VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    mem_innerLimitingNormalCone_PiMap_iff] at hζ
  exact hζ

/-- Public step-size and gradient-Lipschitz bounds along any `IsPGiPNSeq`: yields `L₁ > 0` for
`gradMap f` on `boxSet l u` and `μBar k ∈ [μMin, max μMax (τ * (L₁ + α))]` for all `k`. -/
theorem isPGiPNSeq_bounds {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G) :
    ∃ L₁ > (0 : ℝ),
      (∀ a ∈ boxSet l u, ∀ b ∈ boxSet l u, ‖gradMap f a - gradMap f b‖ ≤ L₁ * ‖a - b‖) ∧
      μMin < max μMax (τ * (L₁ + α)) ∧
      ∀ k : ℕ, μBar k ∈ Set.Icc μMin (max μMax (τ * (L₁ + α))) := by
  have hbox := hseq.mem_boxSet hlam1 hlam2
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, hμ_lt, hτ, _, _⟩
  obtain ⟨L₁, hL₁, hLip⟩ := exists_lipschitzGrad_on_boxSet hf l u
  refine ⟨L₁, hL₁, hLip, lt_of_lt_of_le hμ_lt (le_max_left _ _), fun k ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hls, hμBar_eq, _⟩ := hstep k; rw [isPGLineSearchStep_def] at hls
    have hpow : (1 : ℝ) ≤ τ ^ m k := one_le_pow₀ (by linarith)
    calc μMin ≤ μ k * 1 := by linarith [hls.1.1]
      _ ≤ μ k * τ ^ m k := mul_le_mul_of_nonneg_left hpow (by linarith [hls.1.1])
      _ = μBar k := hμBar_eq.symm
  · obtain ⟨hls, hμBar_eq, _⟩ := hstep k
    exact (pg_lineSearch_muBar_sharp_bound hf B hlam1 hlam2 hLip hμMin hτ (hbox k) hls
      hμBar_eq).2

/-- Support-stabilized polyhedron `Π_* = {z ∈ Ω | supp(z) ⊆ S, supp(Bz) ⊆ T}`. -/
def stablePi {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (T : Finset (Fin p)) (S : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z ∈ boxSet l u | suppFinset z ⊆ S ∧ suppFinset (matMulLin B z) ⊆ T}

/-- Definitional unfolding of `stablePi`. -/
theorem stablePi_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (T : Finset (Fin p)) (S : Finset (Fin n)) :
    stablePi B l u T S =
      {z ∈ boxSet l u | suppFinset z ⊆ S ∧ suppFinset (matMulLin B z) ⊆ T} := by rfl

/-- Membership characterization for `stablePi`. -/
@[simp]
theorem mem_stablePi_iff {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u z : EuclideanSpace ℝ (Fin n)} {T : Finset (Fin p)} {S : Finset (Fin n)} :
    z ∈ stablePi B l u T S ↔
      z ∈ boxSet l u ∧ suppFinset z ⊆ S ∧ suppFinset (matMulLin B z) ⊆ T := by
  rw [stablePi_def]; rfl

/-- Whenever `suppFinset z = S` and `suppFinset (matMulLin B z) = T`, `PiMap B l u z` coincides
with `stablePi B l u T S`. -/
theorem PiMap_eq_stablePi_of_supp {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) {T : Finset (Fin p)} {S : Finset (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hzS : suppFinset z = S)
    (hzT : suppFinset (matMulLin B z) = T) :
    PiMap B l u z = stablePi B l u T S := by
  ext y; rw [mem_PiMap_iff, mem_stablePi_iff, hzS, hzT]

/-- `stablePi B l u T S` is closed. -/
theorem isClosed_stablePi {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin p)) (S : Finset (Fin n)) :
    IsClosed (stablePi B l u T S) := by
  have heq : stablePi B l u T S =
      boxSet l u ∩ (⋂ i ∈ Sᶜ, {x : EuclideanSpace ℝ (Fin n) | x i = 0}) ∩
        (⋂ j ∈ Tᶜ, {x : EuclideanSpace ℝ (Fin n) | (matMulLin B x) j = 0}) := by
    ext x
    simp only [mem_stablePi_iff, mem_inter_iff, mem_iInter, Finset.mem_compl, mem_suppFinset_iff,
      Set.mem_ofPred_eq, Finset.subset_iff]
    refine ⟨fun ⟨hx, hS, hT⟩ ↦ ⟨⟨hx, fun i hi ↦ not_not.mp fun hne ↦ hi (hS hne)⟩,
      fun j hj ↦ not_not.mp fun hne ↦ hj (hT hne)⟩,
      fun ⟨⟨hx, hS⟩, hT⟩ ↦ ⟨hx, fun i hi ↦ by_contra fun hnin ↦ hi (hS i hnin),
        fun j hj ↦ by_contra fun hnin ↦ hj (hT j hnin)⟩⟩
  rw [heq]
  refine ((isClosed_boxSet l u).inter (isClosed_biInter fun i _ ↦ ?_)).inter
    (isClosed_biInter fun j _ ↦ ?_)
  · exact isClosed_eq (EuclideanSpace.proj i).continuous continuous_const
  · exact isClosed_eq
      ((EuclideanSpace.proj j).continuous.comp (matMulLin B).continuous) continuous_const

/-- `stablePi B l u T S` is convex. -/
theorem convex_stablePi {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin p)) (S : Finset (Fin n)) :
    Convex ℝ (stablePi B l u T S) := by
  intro x hx y hy a b ha hb hab
  rw [mem_stablePi_iff] at hx hy ⊢
  refine ⟨convex_boxSet l u hx.1 hy.1 ha hb hab, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · contrapose hi
    simp only [mem_suppFinset_iff, not_not] at hi ⊢
    have hx0 : x i = 0 := by_contra fun hxi ↦ hi (hx.2.1 (mem_suppFinset_iff.mpr hxi))
    have hy0 : y i = 0 := by_contra fun hyi ↦ hi (hy.2.1 (mem_suppFinset_iff.mpr hyi))
    simp [PiLp.add_apply, PiLp.smul_apply, hx0, hy0]
  · contrapose hj
    simp only [mem_suppFinset_iff, not_not] at hj ⊢
    have hBx0 : (matMulLin B x) j = 0 :=
      by_contra fun hxi ↦ hj (hx.2.2 (mem_suppFinset_iff.mpr hxi))
    have hBy0 : (matMulLin B y) j = 0 :=
      by_contra fun hyi ↦ hj (hy.2.2 (mem_suppFinset_iff.mpr hyi))
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      hBx0, hBy0, smul_zero, smul_zero, add_zero]

end Section5Helpers

/-! ### Lemma 5.1: Sufficient Descent, Vanishing Steps, and Cluster L-Stationarity -/

section Lemma51

/-- **Lemma 5.1(i)** (`\ref{lemma-Fxk}(i)`, `\eqref{sufficient-descent}`, `main.tex:739-747`):
along any `IsPGiPNSeq` with `ContDiff ℝ 2 f`, `0 ≤ lam1, 0 ≤ lam2`, and uniformly bounded
`‖G k‖ ≤ cBar` on Newton steps, there exists `γ > 0` giving piecewise sufficient descent at every
iteration `k`. -/
theorem lemma_Fxk_i {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar) :
    ∃ γ > (0 : ℝ), ∀ k : ℕ,
      (¬ SwitchCond B (x k) (xBar k) →
        objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k) ≤
          -γ * ‖x k - xBar k‖ ^ 2) ∧
      (SwitchCond B (x k) (xBar k) → αSeq k = 1 →
        objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k) ≤
          -γ * ‖x k - xBar k‖ ^ (2 + σ)) ∧
      (SwitchCond B (x k) (xBar k) → αSeq k ≠ 1 →
        objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k) ≤
          -γ * ‖x k - xBar k‖ ^ (2 + 2 * σ)) := by
  have hbox := hseq.mem_boxSet hlam1 hlam2
  obtain ⟨L₁, hL₁, hLip, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1 hlam2 hseq
  obtain ⟨c₁, _, hc₁, _, hprop3⟩ := xk_prop_iii hf B hlam1 hlam2 hseq hcBar
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with
    ⟨_, hμMin, _, _, hα, hb₁, _, hϱ0, hϱ1, hσ0, _, _, _, hβ0, hβ1⟩
  let γ₁ : ℝ := α / 2
  let γ₂ : ℝ := ϱ * c₁ ^ 2 * b₁ * μMin ^ (2 + σ) / 2
  let γ₃ : ℝ := β * (1 - ϱ) * ϱ * c₁ ^ 2 * b₁ ^ 2 * μMin ^ (2 + 2 * σ) / (2 * L₁)
  let γ : ℝ := min γ₁ (min γ₂ γ₃)
  have hγ₁ : 0 < γ₁ := half_pos hα
  have hγ₂ : 0 < γ₂ := by positivity
  have hγ₃ : 0 < γ₃ := by
    have h1 : 0 < 1 - ϱ := by linarith
    positivity
  have hγ : 0 < γ := lt_min hγ₁ (lt_min hγ₂ hγ₃)
  refine ⟨γ, hγ, fun k ↦ ?_⟩
  obtain ⟨hls, hμBar_eq, hne, hsw_imp, hnsw_imp⟩ := hstep k
  have hsw_base : SwitchCond B (x k) (xBar k) →
      0 < ‖x k - xBar k‖ ∧
      objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k) ≤
        -(ϱ * c₁ ^ 2 * b₁ * αSeq k / 2) * (μMin * ‖x k - xBar k‖) ^ (2 + σ) ∧
      (αSeq k ≠ 1 → (1 - ϱ) * b₁ * β / L₁ * (μMin * ‖x k - xBar k‖) ^ σ ≤ αSeq k) := by
    intro hsw
    obtain ⟨hnewt, hnt, hα_eq, hx_next⟩ := hsw_imp hsw
    have hμBar_pos : 0 < μBar k := lt_of_lt_of_le hμMin (hμBar_mem k).1
    have hxBar_prox := hμBar_eq ▸ ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
      hls).2.1
    obtain ⟨hgrad_le, _, _, hg_le⟩ := remark_hybrid_ii B hlam1 hlam2 hb₁ hμBar_pos (hbox k) hne
      hsw hxBar_prox hnewt
    have hα_pos : 0 < αSeq k := by rw [hα_eq]; exact pow_pos hβ0 (t k)
    have hα_Icc : αSeq k ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hα_pos.le, hα_eq ▸ pow_le_one₀ hβ0.le hβ1.le⟩
    have hnt_d := (isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt
    have hf_arm : f (x (k + 1)) - f (x k) ≤ ϱ * αSeq k * ⟪gradMap f (x k), d k⟫_ℝ := by
      have h1 := hnt_d.2.1
      rw [← hα_eq, ← hx_next] at h1
      linarith
    have hrk_eq : KKTResidual f (PiMap B l u (x k)) (μBar k) (x k) =
        μBar k • (x k - xBar k) := (remark_hybrid_iii B hlam1 hlam2 (hbox k) hsw hμBar_pos
      hxBar_prox).2
    have hrk_norm : ‖μBar k • (x k - xBar k)‖ = μBar k * ‖x k - xBar k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hμBar_pos.le]
    have hdk_ge : c₁ * (μBar k * ‖x k - xBar k‖) ≤ ‖d k‖ := by
      have h3 := (hprop3 k hsw).1
      rwa [hrk_eq, hrk_norm] at h3
    have hd_grad : ⟪gradMap f (x k), d k⟫_ℝ ≤
        -(b₁ / 2) * (μBar k * ‖x k - xBar k‖) ^ σ * ‖d k‖ ^ 2 := by
      rwa [← hnt_d.1, hrk_norm] at hgrad_le
    have hdx_pos : 0 < ‖x k - xBar k‖ := norm_sub_pos_iff.mpr hne
    have hμ_ge_min : μMin ≤ μBar k := (hμBar_mem k).1
    have hpow_ge : μMin * ‖x k - xBar k‖ ≤ μBar k * ‖x k - xBar k‖ :=
      mul_le_mul_of_nonneg_right hμ_ge_min hdx_pos.le
    have hf_step1 : f (x (k + 1)) - f (x k) ≤
        -(ϱ * αSeq k * b₁ / 2) * (μBar k * ‖x k - xBar k‖) ^ σ * ‖d k‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hd_grad (mul_pos hϱ0 hα_pos).le
      linarith [show ϱ * αSeq k * (-(b₁ / 2) * (μBar k * ‖x k - xBar k‖) ^ σ * ‖d k‖ ^ 2) =
        -(ϱ * αSeq k * b₁ / 2) * (μBar k * ‖x k - xBar k‖) ^ σ * ‖d k‖ ^ 2 by ring]
    have hdk_sq_ge : c₁ ^ 2 * (μBar k * ‖x k - xBar k‖) ^ (2 : ℝ) ≤ ‖d k‖ ^ 2 := by
      have hsq : (c₁ * (μBar k * ‖x k - xBar k‖)) ^ 2 ≤ ‖d k‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdk_ge 2
      simpa only [mul_pow, Real.rpow_two] using hsq
    have hprod_ge : (μBar k * ‖x k - xBar k‖) ^ σ * (c₁ ^ 2 * (μBar k * ‖x k - xBar k‖) ^ (2 : ℝ)) =
        c₁ ^ 2 * (μBar k * ‖x k - xBar k‖) ^ (2 + σ) := by
      rw [← mul_assoc, mul_comm ((μBar k * ‖x k - xBar k‖) ^ σ) (c₁ ^ 2), mul_assoc,
        ← Real.rpow_add (mul_pos hμBar_pos hdx_pos), add_comm σ 2]
    have hf_step2 : f (x (k + 1)) - f (x k) ≤
        -(ϱ * c₁ ^ 2 * b₁ * αSeq k / 2) * (μMin * ‖x k - xBar k‖) ^ (2 + σ) := by
      have hc0 : 0 ≤ ϱ * αSeq k * b₁ / 2 := by positivity
      have hrp : (μMin * ‖x k - xBar k‖) ^ (2 + σ) ≤ (μBar k * ‖x k - xBar k‖) ^ (2 + σ) :=
        Real.rpow_le_rpow (by positivity) hpow_ge (by positivity)
      have h1 : (ϱ * αSeq k * b₁ / 2) * (c₁ ^ 2 * (μMin * ‖x k - xBar k‖) ^ (2 + σ)) ≤
          (ϱ * αSeq k * b₁ / 2) * ((μBar k * ‖x k - xBar k‖) ^ σ * ‖d k‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        calc c₁ ^ 2 * (μMin * ‖x k - xBar k‖) ^ (2 + σ)
            ≤ c₁ ^ 2 * (μBar k * ‖x k - xBar k‖) ^ (2 + σ) :=
              mul_le_mul_of_nonneg_left hrp (by positivity)
          _ = (μBar k * ‖x k - xBar k‖) ^ σ * (c₁ ^ 2 * (μBar k * ‖x k - xBar k‖) ^ (2 : ℝ)) :=
              hprod_ge.symm
          _ ≤ (μBar k * ‖x k - xBar k‖) ^ σ * ‖d k‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hdk_sq_ge (Real.rpow_nonneg (by positivity) _)
      linarith [show (ϱ * αSeq k * b₁ / 2) * (c₁ ^ 2 * (μMin * ‖x k - xBar k‖) ^ (2 + σ)) =
        (ϱ * c₁ ^ 2 * b₁ * αSeq k / 2) * (μMin * ‖x k - xBar k‖) ^ (2 + σ) by ring]
    have hreg_le : regFun B lam1 lam2 l u (x (k + 1)) ≤ regFun B lam1 lam2 l u (x k) := by
      have h := hg_le (αSeq k) hα_Icc
      rwa [← hnt_d.1, ← hx_next] at h
    rw [regFun_of_mem B lam1 lam2 (hbox (k + 1)), regFun_of_mem B lam1 lam2 (hbox k),
      EReal.coe_le_coe_iff] at hreg_le
    have hF_le : objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k) ≤
        f (x (k + 1)) - f (x k) := by
      rw [objReal_def, objReal_def]; linarith
    refine ⟨hdx_pos, hF_le.trans hf_step2, fun hα1 ↦ ?_⟩
    obtain ⟨tk', hnt', hα_min⟩ := well_defined_ii hf B hlam1 hlam2 hLip hL₁ hparam hμBar_pos
      (hbox k) hne hsw hxBar_prox hnewt
    have htk_eq : tk' = t k := by
      have ht1 := ((isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt).2
      have ht2 := ((isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt').2
      exact le_antisymm
        (le_of_not_gt fun hlt ↦ ht2.2 (t k) hlt (by rw [← hnt_d.1]; exact ht1.1))
        (le_of_not_gt fun hlt ↦ ht1.2 tk' hlt (by rw [hnt_d.1]; exact ht2.1))
    rw [htk_eq, ← hα_eq] at hα_min
    have hmin_eq : min 1 (((1 - ϱ) * b₁ * β / L₁) * ‖μBar k • (x k - xBar k)‖ ^ σ) =
        ((1 - ϱ) * b₁ * β / L₁) * ‖μBar k • (x k - xBar k)‖ ^ σ := by
      by_contra hne_min
      have h1 : 1 ≤ αSeq k := (min_eq_left (by
        by_contra hlt; push Not at hlt
        exact hne_min (min_eq_right hlt.le))).symm ▸ hα_min
      linarith [lt_of_le_of_ne hα_Icc.2 hα1]
    rw [hmin_eq, hrk_norm] at hα_min
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hpow_ge hσ0.le) (by
        have h1 : 0 ≤ 1 - ϱ := by linarith
        positivity)) hα_min
  refine ⟨fun hnsw ↦ ?_, fun hsw hα1 ↦ ?_, fun hsw hα1 ↦ ?_⟩
  · have hx_next := hnsw_imp hnsw
    have hdec := ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hls).2.2.1
    rw [objFun_of_mem f B lam1 lam2 (hbox k),
      objFun_of_mem f B lam1 lam2 (hx_next ▸ hbox (k + 1)), ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hdec
    have hγ_le : γ ≤ γ₁ := min_le_left _ _
    have hdec2 : objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k) ≤
        -γ₁ * ‖x k - xBar k‖ ^ 2 := by rw [hx_next]; dsimp [γ₁]; linarith
    exact hdec2.trans (mul_le_mul_of_nonneg_right (neg_le_neg hγ_le) (sq_nonneg _))
  · obtain ⟨hdx_pos, hstep2, _⟩ := hsw_base hsw
    have hγ_le : γ ≤ γ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hmul_pow : (μMin * ‖x k - xBar k‖) ^ (2 + σ) =
        μMin ^ (2 + σ) * ‖x k - xBar k‖ ^ (2 + σ) :=
      Real.mul_rpow hμMin.le hdx_pos.le
    rw [hα1, mul_one, hmul_pow] at hstep2
    calc objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k)
        ≤ -(ϱ * c₁ ^ 2 * b₁ / 2) * (μMin ^ (2 + σ) * ‖x k - xBar k‖ ^ (2 + σ)) := hstep2
      _ = -γ₂ * ‖x k - xBar k‖ ^ (2 + σ) := by dsimp [γ₂]; ring
      _ ≤ -γ * ‖x k - xBar k‖ ^ (2 + σ) :=
            mul_le_mul_of_nonneg_right (neg_le_neg hγ_le) (Real.rpow_nonneg hdx_pos.le _)
  · obtain ⟨hdx_pos, hstep2, hα_ge⟩ := hsw_base hsw
    have hα_ge' := hα_ge hα1
    have hγ_le : γ ≤ γ₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hmul_pow2 : (μMin * ‖x k - xBar k‖) ^ (2 + σ) * (μMin * ‖x k - xBar k‖) ^ σ =
        μMin ^ (2 + 2 * σ) * ‖x k - xBar k‖ ^ (2 + 2 * σ) := by
      rw [← Real.rpow_add (mul_pos hμMin hdx_pos), Real.mul_rpow hμMin.le hdx_pos.le]
      ring_nf
    have hstep3 : objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k) ≤
        -γ₃ * ‖x k - xBar k‖ ^ (2 + 2 * σ) := by
      have h1 : γ₃ * ‖x k - xBar k‖ ^ (2 + 2 * σ) ≤
          (ϱ * c₁ ^ 2 * b₁ * αSeq k / 2) * (μMin * ‖x k - xBar k‖) ^ (2 + σ) := by
        calc γ₃ * ‖x k - xBar k‖ ^ (2 + 2 * σ)
            = (ϱ * c₁ ^ 2 * b₁ * ((1 - ϱ) * b₁ * β / L₁) / 2) *
                (μMin ^ (2 + 2 * σ) * ‖x k - xBar k‖ ^ (2 + 2 * σ)) := by
                dsimp [γ₃]; ring
          _ = (ϱ * c₁ ^ 2 * b₁ * ((1 - ϱ) * b₁ * β / L₁ *
                (μMin * ‖x k - xBar k‖) ^ σ) / 2) *
                (μMin * ‖x k - xBar k‖) ^ (2 + σ) := by
                rw [← hmul_pow2]; ring
          _ ≤ (ϱ * c₁ ^ 2 * b₁ * αSeq k / 2) * (μMin * ‖x k - xBar k‖) ^ (2 + σ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
              gcongr
      linarith
    exact hstep3.trans
      (mul_le_mul_of_nonneg_right (neg_le_neg hγ_le) (Real.rpow_nonneg hdx_pos.le _))

/-- **Lemma 5.1(ii)** (`\ref{lemma-Fxk}(ii)`, `main.tex:749`): along any `IsPGiPNSeq` with
`ContDiff ℝ 2 f`, `0 ≤ lam1, 0 ≤ lam2`, and uniformly bounded `‖G k‖ ≤ cBar` on Newton steps,
`‖x^k - x̄^k‖ → 0` as `k → ∞` and `‖d^k‖ → 0` along `K₂ = {k | SwitchCond B (x k) (xBar k)}`. -/
theorem lemma_Fxk_ii {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar) :
    Tendsto (fun k ↦ ‖x k - xBar k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖d k‖) (atTop ⊓ 𝓟 {k : ℕ | SwitchCond B (x k) (xBar k)}) (𝓝 0) := by
  classical
  obtain ⟨γ, hγ, hdesc⟩ := lemma_Fxk_i hf B hlam1 hlam2 hseq hcBar
  obtain ⟨_, _, FStar, hFlim⟩ := xk_prop_i hf B hlam1 hlam2 hseq
  obtain ⟨L₁, _, _, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1 hlam2 hseq
  obtain ⟨_, c₂, _, hc₂, hprop3⟩ := xk_prop_iii hf B hlam1 hlam2 hseq hcBar
  have hseq' := hseq
  rw [isPGiPNSeq_def] at hseq'
  rcases hseq' with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, _, _, _, _, _, _, hσ0, hσ1, _⟩
  let w : ℕ → ℝ := fun k ↦
    if ¬ SwitchCond B (x k) (xBar k) then ‖x k - xBar k‖ ^ 2
    else if αSeq k = 1 then ‖x k - xBar k‖ ^ (2 + σ)
    else ‖x k - xBar k‖ ^ (2 + 2 * σ)
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by dsimp only [w]; split_ifs <;> positivity
  have hbound : ∀ k, objReal f B lam1 lam2 (x (k + 1)) - objReal f B lam1 lam2 (x k) ≤
      -γ * w k := fun k ↦ by
    have hk := hdesc k
    by_cases hsw : SwitchCond B (x k) (xBar k)
    · by_cases hα : αSeq k = 1
      · simp only [w, hsw, hα, not_true_eq_false, ↓reduceIte]; exact hk.2.1 hsw hα
      · simp only [w, hsw, hα, not_true_eq_false, ↓reduceIte]; exact hk.2.2 hsw hα
    · simp only [w, hsw, not_false_eq_true, ↓reduceIte]; exact hk.1 hsw
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, w k ≤
      (objReal f B lam1 lam2 (x 0) - FStar) / γ := fun N ↦ by
    have htele : ∑ k ∈ Finset.range N,
        (objReal f B lam1 lam2 (x k) - objReal f B lam1 lam2 (x (k + 1))) =
        objReal f B lam1 lam2 (x 0) - objReal f B lam1 lam2 (x N) := by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_w : γ * ∑ k ∈ Finset.range N, w k ≤
        objReal f B lam1 lam2 (x 0) - objReal f B lam1 lam2 (x N) := by
      rw [← htele, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ by linarith [hbound k]
    have hFN : FStar ≤ objReal f B lam1 lam2 (x N) :=
      le_of_tendsto hFlim (eventually_atTop.mpr ⟨N, fun m hm ↦
        (xk_prop_i hf B hlam1 hlam2 hseq).2.1.antitone hm⟩)
    rw [le_div_iff₀ hγ]; linarith
  have hw_sum : Summable w := summable_of_sum_range_le hw_nonneg hsum_le
  have hw_lim : Tendsto w atTop (𝓝 0) := hw_sum.tendsto_atTop_zero
  have hmin_pow : ∀ k, min (‖x k - xBar k‖ ^ 2)
      (min (‖x k - xBar k‖ ^ (2 + σ)) (‖x k - xBar k‖ ^ (2 + 2 * σ))) ≤ w k := fun k ↦ by
    by_cases hsw : SwitchCond B (x k) (xBar k)
    · by_cases hα : αSeq k = 1
      · simp only [w, hsw, hα, not_true_eq_false, ↓reduceIte]
        exact (min_le_right _ _).trans (min_le_left _ _)
      · simp only [w, hsw, hα, not_true_eq_false, ↓reduceIte]
        exact (min_le_right _ _).trans (min_le_right _ _)
    · simp only [w, hsw, not_false_eq_true, ↓reduceIte]
      exact min_le_left _ _
  have hx_lim : Tendsto (fun k ↦ ‖x k - xBar k‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (ε ^ 2) (min (ε ^ (2 + σ)) (ε ^ (2 + 2 * σ)))
    have hδ : 0 < δ := lt_min (sq_pos_of_pos hε)
      (lt_min (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw_lim δ hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    have hwk : w k < δ := by simpa [Real.dist_eq, abs_of_nonneg (hw_nonneg k)] using hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra hge; push Not at hge
    have h1 : ε ^ 2 ≤ ‖x k - xBar k‖ ^ 2 := pow_le_pow_left₀ hε.le hge 2
    have h2 : ε ^ (2 + σ) ≤ ‖x k - xBar k‖ ^ (2 + σ) :=
      Real.rpow_le_rpow hε.le hge (by positivity)
    have h3 : ε ^ (2 + 2 * σ) ≤ ‖x k - xBar k‖ ^ (2 + 2 * σ) :=
      Real.rpow_le_rpow hε.le hge (by positivity)
    linarith [(min_le_min h1 (min_le_min h2 h3)).trans (hmin_pow k)]
  refine ⟨hx_lim, ?_⟩
  let μTil : ℝ := max μMax (τ * (L₁ + α))
  have hupper : Tendsto (fun k ↦ c₂ * (μTil * ‖x k - xBar k‖) ^ (1 - σ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ μTil * ‖x k - xBar k‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hx_lim
    have hrpow : Tendsto (fun k ↦ (μTil * ‖x k - xBar k‖) ^ (1 - σ)) atTop (𝓝 0) := by
      have hcomp := (Real.continuousAt_rpow_const 0 (1 - σ)
        (Or.inr (by linarith : 0 ≤ 1 - σ))).tendsto.comp hmul
      rw [Real.zero_rpow (by linarith : (1 - σ : ℝ) ≠ 0)] at hcomp
      exact hcomp
    simpa using tendsto_const_nhds.mul hrpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hupper.mono_left inf_le_left) (Eventually.of_forall fun k ↦ norm_nonneg _) ?_
  refine Filter.eventually_inf_principal.mpr (Eventually.of_forall fun k hsw ↦ ?_)
  have hμBar_pos : 0 < μBar k := lt_of_lt_of_le hμMin (hμBar_mem k).1
  have hxBar_prox := (hstep k).2.1 ▸ ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    (hstep k).1).2.1
  have hrk_eq := (remark_hybrid_iii B hlam1 hlam2 (hseq.mem_boxSet hlam1 hlam2 k) hsw hμBar_pos
    hxBar_prox).2
  have hdk_le := (hprop3 k hsw).2
  rw [hrk_eq, norm_smul, Real.norm_of_nonneg hμBar_pos.le] at hdk_le
  exact hdk_le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right (hμBar_mem k).2 (norm_nonneg _)) (by linarith)) hc₂.le)

/-- **Lemma 5.1(iii)** (`\ref{lemma-Fxk}(iii)`, `main.tex:751`): along any `IsPGiPNSeq` with
`ContDiff ℝ 2 f`, `0 ≤ lam1, 0 ≤ lam2`, and uniformly bounded `‖G k‖ ≤ cBar` on Newton steps,
the accumulation point set `Optimization.clusterSet x` is nonempty, compact, contained in
`boxSet l u`, and every `x* ∈ Optimization.clusterSet x` is an `L`-stationary point. -/
theorem lemma_Fxk_iii {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {l u : EuclideanSpace ℝ (Fin n)}
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar) :
    (Optimization.clusterSet x).Nonempty ∧
      IsCompact (Optimization.clusterSet x) ∧
      Optimization.clusterSet x ⊆ boxSet l u ∧
      ∀ xStar ∈ Optimization.clusterSet x, IsLStationary f (regFun B lam1 lam2 l u) xStar := by
  have hbox := hseq.mem_boxSet hlam1 hlam2
  have hxBar_box := hseq.xBar_mem_boxSet hlam1 hlam2
  have hcompact := isCompact_boxSet l u
  have hclosed := isClosed_boxSet l u
  have hne := Optimization.clusterSet_nonempty_of_isCompact hcompact (Eventually.of_forall hbox)
  have hcomp := Optimization.isCompact_clusterSet_of_isCompact hcompact (Eventually.of_forall hbox)
  have hsub := Optimization.clusterSet_subset_of_eventually_mem hclosed (Eventually.of_forall hbox)
  refine ⟨hne, hcomp, hsub, fun xStar hxStar ↦ ?_⟩
  have hcluster : MapClusterPt xStar atTop x := Optimization.mem_clusterSet_iff.mp hxStar
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcluster.tendsto_subseq
  have hx_diff_lim : Tendsto (fun m ↦ x (φ m) - xBar (φ m)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (lemma_Fxk_ii hf B hlam1 hlam2 hseq hcBar).1.comp hφ_mono.tendsto_atTop
  have hxBar_lim : Tendsto (fun m ↦ xBar (φ m)) atTop (𝓝 xStar) := by
    have heq : (fun m ↦ xBar (φ m)) = fun m ↦ x (φ m) - (x (φ m) - xBar (φ m)) := by
      funext m; abel
    rw [heq]; simpa using hφ_lim.sub hx_diff_lim
  obtain ⟨L₁, _, _, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1 hlam2 hseq
  let μTil : ℝ := max μMax (τ * (L₁ + α))
  obtain ⟨μStar, hμStar_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc μMin μTil)).tendsto_subseq (fun m ↦ hμBar_mem (φ m))
  have hμMin_pos : 0 < μMin := by
    rw [isPGiPNSeq_def] at hseq; exact (PGiPNParam_iff.mp hseq.1).2.1
  have hμStar_pos : 0 < μStar := lt_of_lt_of_le hμMin_pos hμStar_mem.1
  let idx : ℕ → ℕ := φ ∘ ψ
  have hx_sub : Tendsto (fun k ↦ x (idx k)) atTop (𝓝 xStar) :=
    hφ_lim.comp hψ_mono.tendsto_atTop
  have hxBar_sub : Tendsto (fun k ↦ xBar (idx k)) atTop (𝓝 xStar) :=
    hxBar_lim.comp hψ_mono.tendsto_atTop
  have hz_lim : Tendsto
      (fun k ↦ x (idx k) - (μBar (idx k))⁻¹ • gradMap f (x (idx k))) atTop
      (𝓝 (xStar - μStar⁻¹ • gradMap f xStar)) := by
    have hgrad_lim : Tendsto (fun k ↦ gradMap f (x (idx k))) atTop (𝓝 (gradMap f xStar)) :=
      (continuous_gradMap (hf.of_le (by decide))).continuousAt.tendsto.comp hx_sub
    have hinv_lim : Tendsto (fun k ↦ (μBar (idx k))⁻¹) atTop (𝓝 μStar⁻¹) :=
      hψ_lim.inv₀ hμStar_pos.ne'
    exact hx_sub.sub (hinv_lim.smul hgrad_lim)
  have hxStar_box : xStar ∈ boxSet l u := hsub hxStar
  rw [isLStationary_iff]
  refine ⟨μStar, hμStar_pos, (mem_proxMap_iff (inv_pos.mpr hμStar_pos)).mpr fun y ↦ ?_⟩
  by_cases hy_box : y ∈ boxSet l u
  · have hev_supp : ∀ᶠ k in atTop,
        suppFinset xStar ⊆ suppFinset (xBar (idx k)) ∧
        suppFinset (matMulLin B xStar) ⊆ suppFinset (matMulLin B (xBar (idx k))) :=
      hxBar_sub.eventually (eventually_suppFinset_subset_s5 B xStar)
    have hseq' := hseq
    rw [isPGiPNSeq_def] at hseq'
    have hprox_k : ∀ k : ℕ,
        (regFun B lam1 lam2 l u (xBar (idx k))).toReal +
          ‖xBar (idx k) - (x (idx k) - (μBar (idx k))⁻¹ • gradMap f (x (idx k)))‖ ^ 2 /
            (2 * (μBar (idx k))⁻¹) ≤
        (regFun B lam1 lam2 l u y).toReal +
          ‖y - (x (idx k) - (μBar (idx k))⁻¹ • gradMap f (x (idx k)))‖ ^ 2 /
            (2 * (μBar (idx k))⁻¹) := fun k ↦ by
      have hk := hseq'.2.2 (idx k)
      have hμk_pos : 0 < μBar (idx k) := lt_of_lt_of_le hμMin_pos (hμBar_mem (idx k)).1
      have hpr := hk.2.1 ▸ ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hk.1).2.1
      have hmem := (mem_proxMap_iff (inv_pos.mpr hμk_pos)).mp hpr y
      have hxB_eq : regFun B lam1 lam2 l u (xBar (idx k)) =
          ((regFun B lam1 lam2 l u (xBar (idx k))).toReal : EReal) := by
        rw [regFun_of_mem B lam1 lam2 (hxBar_box (idx k)), EReal.toReal_coe]
      have hy_eq : regFun B lam1 lam2 l u y = ((regFun B lam1 lam2 l u y).toReal : EReal) := by
        rw [regFun_of_mem B lam1 lam2 hy_box, EReal.toReal_coe]
      rw [hxB_eq, hy_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmem
      exact hmem
    have hle_k : ∀ᶠ k in atTop,
        (regFun B lam1 lam2 l u xStar).toReal +
          ‖xBar (idx k) - (x (idx k) - (μBar (idx k))⁻¹ • gradMap f (x (idx k)))‖ ^ 2 /
            (2 * (μBar (idx k))⁻¹) ≤
        (regFun B lam1 lam2 l u y).toReal +
          ‖y - (x (idx k) - (μBar (idx k))⁻¹ • gradMap f (x (idx k)))‖ ^ 2 /
            (2 * (μBar (idx k))⁻¹) := by
      refine hev_supp.mono fun k ⟨hs1, hs2⟩ ↦ ?_
      have hg_le : (regFun B lam1 lam2 l u xStar).toReal ≤
          (regFun B lam1 lam2 l u (xBar (idx k))).toReal := by
        rw [regFun_of_mem B lam1 lam2 hxStar_box, regFun_of_mem B lam1 lam2 (hxBar_box (idx k)),
          EReal.toReal_coe, EReal.toReal_coe]
        have h1 := l0Norm_le_of_supp_subset_s5 hs1
        have h2 := l0Norm_le_of_supp_subset_s5 hs2
        nlinarith
      linarith [hprox_k k]
    have hinv_lim : Tendsto (fun k ↦ (2 * (μBar (idx k))⁻¹ : ℝ)) atTop (𝓝 (2 * μStar⁻¹)) :=
      tendsto_const_nhds.mul (hψ_lim.inv₀ hμStar_pos.ne')
    have hden_ne : (2 * μStar⁻¹ : ℝ) ≠ 0 := by positivity
    have hlhs_lim : Tendsto
        (fun k ↦ (regFun B lam1 lam2 l u xStar).toReal +
          ‖xBar (idx k) - (x (idx k) - (μBar (idx k))⁻¹ • gradMap f (x (idx k)))‖ ^ 2 /
            (2 * (μBar (idx k))⁻¹))
        atTop (𝓝 ((regFun B lam1 lam2 l u xStar).toReal +
          ‖xStar - (xStar - μStar⁻¹ • gradMap f xStar)‖ ^ 2 / (2 * μStar⁻¹))) :=
      tendsto_const_nhds.add (((hxBar_sub.sub hz_lim).norm.pow 2).div hinv_lim hden_ne)
    have hrhs_lim : Tendsto
        (fun k ↦ (regFun B lam1 lam2 l u y).toReal +
          ‖y - (x (idx k) - (μBar (idx k))⁻¹ • gradMap f (x (idx k)))‖ ^ 2 /
            (2 * (μBar (idx k))⁻¹))
        atTop (𝓝 ((regFun B lam1 lam2 l u y).toReal +
          ‖y - (xStar - μStar⁻¹ • gradMap f xStar)‖ ^ 2 / (2 * μStar⁻¹))) :=
      tendsto_const_nhds.add ((((tendsto_const_nhds.sub hz_lim).norm).pow 2).div hinv_lim hden_ne)
    have hlim_le := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hle_k
    have h1 := regFun_of_mem B lam1 lam2 hxStar_box
    have h2 := regFun_of_mem B lam1 lam2 hy_box
    rw [h1, h2, EReal.toReal_coe, EReal.toReal_coe] at hlim_le
    rw [h1, h2, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hlim_le
  · rw [regFun_of_notMem B lam1 lam2 hy_box, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

end Lemma51

/-! ### Proposition 5.1: Finite-Time Support Stabilization and Limit Inclusion -/

section Prop51

/-- **Proposition 5.1** (`\ref{prop-supp}`, `main.tex:800-832`): under `IsPGiPNSeq`,
`ContDiff ℝ 2 f`, `0 < lam1, 0 < lam2`, `l ≤ 0 ≤ u`, and `‖G k‖ ≤ cBar` on Newton steps, there
exist support sets `T ⊆ Fin p`, `S ⊆ Fin n`, and an index `kBar : ℕ` such that for all `k > kBar`:
`supp(B x^k) = supp(B x̄^k) = T`, `supp(x^k) = supp(x̄^k) = S`, `SwitchCond B (x k) (xBar k)` holds,
and `Π(x^k) = stablePi B l u T S`. Moreover, every cluster point `x* ∈ clusterSet x` satisfies
`supp(B x*) = T`, `supp(x*) = S`, `Π(x*) = stablePi B l u T S`, and `-∇f(x*) ∈ N_{Π_*}(x*)`. -/
theorem prop_supp {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar) :
    ∃ (T : Finset (Fin p)) (S : Finset (Fin n)) (kBar : ℕ),
      (∀ k > kBar,
        suppFinset (matMulLin B (x k)) = T ∧
        suppFinset (matMulLin B (xBar k)) = T ∧
        suppFinset (x k) = S ∧
        suppFinset (xBar k) = S ∧
        SwitchCond B (x k) (xBar k) ∧
        PiMap B l u (x k) = stablePi B l u T S) ∧
      ∀ xStar ∈ Optimization.clusterSet x,
        suppFinset (matMulLin B xStar) = T ∧
        suppFinset xStar = S ∧
        PiMap B l u xStar = stablePi B l u T S ∧
        -gradMap f xStar ∈ Optimization.normalCone (stablePi B l u T S) xStar := by
  have hbox := hseq.mem_boxSet hlam1.le hlam2.le
  obtain ⟨ν, hν, hnz_bar⟩ := xk_prop_ii hf B hlam1 hlam2 hl hu hseq
  obtain ⟨hx_lim, hd_lim⟩ := lemma_Fxk_ii hf B hlam1.le hlam2.le hseq hcBar
  obtain ⟨_, _, _, hstat_lim⟩ := lemma_Fxk_iii hf B hlam1.le hlam2.le hseq hcBar
  obtain ⟨_, _, _, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1.le hlam2.le hseq
  have hseq' := hseq
  rw [isPGiPNSeq_def] at hseq'
  rcases hseq' with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, _, _, hb₁, _, _, _, _, _, _, _, hβ0, hβ1⟩
  let Cnorm : ℝ := max ‖matMulLin B‖ 1
  have hCnorm : 0 < Cnorm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hev_diff : ∀ᶠ m in atTop, Cnorm * ‖x m - xBar m‖ < ν / 4 := by
    have hmul : Tendsto (fun m ↦ Cnorm * ‖x m - xBar m‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hx_lim
    exact hmul.eventually (Iio_mem_nhds (by positivity))
  have hev_d : ∀ᶠ m in atTop,
      SwitchCond B (x m) (xBar m) → Cnorm * ‖d m‖ < ν / 4 := by
    have hmul : Tendsto (fun m ↦ Cnorm * ‖d m‖)
        (atTop ⊓ 𝓟 {m : ℕ | SwitchCond B (x m) (xBar m)}) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hd_lim
    exact Filter.eventually_inf_principal.mp (hmul.eventually (Iio_mem_nhds (by positivity)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_diff.and hev_d)
  have hBx_diff : ∀ m ≥ N₀, ‖matMulLin B (x m) - matMulLin B (xBar m)‖ < ν / 4 ∧
      ‖x m - xBar m‖ < ν / 4 := fun m hm ↦ by
    have h1 := (hN₀ m hm).1
    refine ⟨?_, ?_⟩
    · calc ‖matMulLin B (x m) - matMulLin B (xBar m)‖
          = ‖matMulLin B (x m - xBar m)‖ := by rw [map_sub]
        _ ≤ ‖matMulLin B‖ * ‖x m - xBar m‖ := (matMulLin B).le_opNorm _
        _ ≤ Cnorm * ‖x m - xBar m‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ < ν / 4 := h1
    · calc ‖x m - xBar m‖ = 1 * ‖x m - xBar m‖ := (one_mul _).symm
        _ ≤ Cnorm * ‖x m - xBar m‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ < ν / 4 := h1
  have hBx_step : ∀ m ≥ N₀, SwitchCond B (x m) (xBar m) →
      ‖matMulLin B (x (m + 1)) - matMulLin B (x m)‖ < ν / 4 ∧
      ‖x (m + 1) - x m‖ < ν / 4 := fun m hm hsw ↦ by
    obtain ⟨_, hnt, hα_eq, hx_next⟩ := (hstep m).2.2.2.1 hsw
    have hα_pos : 0 < αSeq m := by rw [hα_eq]; exact pow_pos hβ0 (t m)
    have hα_le1 : αSeq m ≤ 1 := by rw [hα_eq]; exact pow_le_one₀ hβ0.le hβ1.le
    have hx_sub : x (m + 1) - x m = αSeq m • d m := by rw [hx_next]; abel
    have hdx_le : ‖x (m + 1) - x m‖ ≤ ‖d m‖ := by
      rw [hx_sub, norm_smul, Real.norm_of_nonneg hα_pos.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hα_le1
    have h2 := (hN₀ m hm).2 hsw
    refine ⟨?_, ?_⟩
    · calc ‖matMulLin B (x (m + 1)) - matMulLin B (x m)‖
          = ‖matMulLin B (x (m + 1) - x m)‖ := by rw [map_sub]
        _ ≤ ‖matMulLin B‖ * ‖x (m + 1) - x m‖ := (matMulLin B).le_opNorm _
        _ ≤ Cnorm * ‖d m‖ := mul_le_mul (le_max_left _ _) hdx_le (norm_nonneg _) hCnorm.le
        _ < ν / 4 := h2
    · calc ‖x (m + 1) - x m‖ ≤ ‖d m‖ := hdx_le
        _ = 1 * ‖d m‖ := (one_mul _).symm
        _ ≤ Cnorm * ‖d m‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ < ν / 4 := h2
  have hclaim1_B : ∀ k > N₀, ∀ i : Fin p, (matMulLin B (x k)) i ≠ 0 →
      ν / 2 ≤ |(matMulLin B (x k)) i| := fun k hk i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm : N₀ ≤ m := by omega
    by_cases hsw : SwitchCond B (x m) (xBar m)
    · have hprev : ∀ j : Fin p, (matMulLin B (x m)) j ≠ 0 →
          3 * ν / 4 ≤ |(matMulLin B (x m)) j| := fun j hj ↦ by
        have hj_bar : (matMulLin B (xBar m)) j ≠ 0 := by
          rw [← mem_suppFinset_iff, ← (switchCond_iff.mp hsw).2, mem_suppFinset_iff]; exact hj
        have hbar_ge := (hnz_bar m).2.2.1 j hj_bar
        have hcoord : |(matMulLin B (xBar m)) j - (matMulLin B (x m)) j| ≤
            ‖matMulLin B (x m) - matMulLin B (xBar m)‖ := by
          rw [abs_sub_comm]
          exact coord_abs_sub_le_norm (matMulLin B (x m)) (matMulLin B (xBar m)) j
        linarith [(hBx_diff m hm).1, abs_sub_abs_le_abs_sub ((matMulLin B (xBar m)) j)
          ((matMulLin B (x m)) j)]
      have hi_prev : (matMulLin B (x m)) i ≠ 0 := by
        obtain ⟨hnewt, hnt, hα_eq, hx_next⟩ := (hstep m).2.2.2.1 hsw
        have hα_pos : 0 < αSeq m := by rw [hα_eq]; exact pow_pos hβ0 (t m)
        have hα_le1 : αSeq m ≤ 1 := by rw [hα_eq]; exact pow_le_one₀ hβ0.le hβ1.le
        have hμBar_pos : 0 < μBar m := lt_of_lt_of_le hμMin (hμBar_mem m).1
        have hxBark_prox := (hstep m).2.1 ▸ ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
          (hstep m).1).2.1
        have hseg := (remark_hybrid_ii B hlam1.le hlam2.le hb₁ hμBar_pos (hbox m) (hstep m).2.2.1
          hsw hxBark_prox hnewt).2.2.1
        have hx1_Pi : x (m + 1) ∈ PiMap B l u (x m) := by
          rw [hx_next, (isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt |>.1]
          exact hseg (αSeq m) ⟨hα_pos.le, hα_le1⟩
        exact mem_suppFinset_iff.mp ((mem_PiMap_iff.mp hx1_Pi).2.2 (mem_suppFinset_iff.mpr hi))
      have hcoord : |(matMulLin B (x m)) i - (matMulLin B (x (m + 1))) i| ≤
          ‖matMulLin B (x (m + 1)) - matMulLin B (x m)‖ := by
        rw [abs_sub_comm]; exact coord_abs_sub_le_norm _ _ i
      linarith [hprev i hi_prev, (hBx_step m hm hsw).1,
        abs_sub_abs_le_abs_sub ((matMulLin B (x m)) i) ((matMulLin B (x (m + 1))) i)]
    · rw [(hstep m).2.2.2.2 hsw] at hi ⊢
      linarith [(hnz_bar m).2.2.1 i hi, hν]
  have hclaim1_x : ∀ k > N₀, ∀ i : Fin n, (x k) i ≠ 0 → ν / 2 ≤ |(x k) i| := fun k hk i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm : N₀ ≤ m := by omega
    by_cases hsw : SwitchCond B (x m) (xBar m)
    · have hprev : ∀ j : Fin n, (x m) j ≠ 0 → 3 * ν / 4 ≤ |(x m) j| := fun j hj ↦ by
        have hj_bar : (xBar m) j ≠ 0 := by
          rw [← mem_suppFinset_iff, ← (switchCond_iff.mp hsw).1, mem_suppFinset_iff]; exact hj
        have hbar_ge := (hnz_bar m).2.2.2 j hj_bar
        have hcoord : |(xBar m) j - (x m) j| ≤ ‖x m - xBar m‖ := by
          rw [abs_sub_comm]; exact coord_abs_sub_le_norm (x m) (xBar m) j
        linarith [(hBx_diff m hm).2, abs_sub_abs_le_abs_sub ((xBar m) j) ((x m) j)]
      have hi_prev : (x m) i ≠ 0 := by
        obtain ⟨hnewt, hnt, hα_eq, hx_next⟩ := (hstep m).2.2.2.1 hsw
        have hα_pos : 0 < αSeq m := by rw [hα_eq]; exact pow_pos hβ0 (t m)
        have hα_le1 : αSeq m ≤ 1 := by rw [hα_eq]; exact pow_le_one₀ hβ0.le hβ1.le
        have hμBar_pos : 0 < μBar m := lt_of_lt_of_le hμMin (hμBar_mem m).1
        have hxBark_prox := (hstep m).2.1 ▸ ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
          (hstep m).1).2.1
        have hseg := (remark_hybrid_ii B hlam1.le hlam2.le hb₁ hμBar_pos (hbox m) (hstep m).2.2.1
          hsw hxBark_prox hnewt).2.2.1
        have hx1_Pi : x (m + 1) ∈ PiMap B l u (x m) := by
          rw [hx_next, (isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt |>.1]
          exact hseg (αSeq m) ⟨hα_pos.le, hα_le1⟩
        exact mem_suppFinset_iff.mp ((mem_PiMap_iff.mp hx1_Pi).2.1 (mem_suppFinset_iff.mpr hi))
      have hcoord : |(x m) i - (x (m + 1)) i| ≤ ‖x (m + 1) - x m‖ := by
        rw [abs_sub_comm]; exact coord_abs_sub_le_norm (x (m + 1)) (x m) i
      linarith [hprev i hi_prev, (hBx_step m hm hsw).2,
        abs_sub_abs_le_abs_sub ((x m) i) ((x (m + 1)) i)]
    · rw [(hstep m).2.2.2.2 hsw] at hi ⊢
      linarith [(hnz_bar m).2.2.2 i hi, hν]
  have hclaim2_B : ∀ k > N₀, suppFinset (matMulLin B (x k)) = suppFinset (matMulLin B (xBar k)) :=
    fun k hk ↦ by
    ext i; simp only [mem_suppFinset_iff]
    have hdiff := (hBx_diff k hk.le).1
    have hcoord := coord_abs_sub_le_norm (matMulLin B (x k)) (matMulLin B (xBar k)) i
    constructor
    · intro hi hxB0
      rw [hxB0, sub_zero] at hcoord
      linarith [hclaim1_B k hk i hi]
    · intro hi hx0
      have hge := (hnz_bar k).2.2.1 i hi
      rw [hx0, zero_sub, abs_neg] at hcoord
      linarith
  have hclaim2_x : ∀ k > N₀, suppFinset (x k) = suppFinset (xBar k) := fun k hk ↦ by
    ext i; simp only [mem_suppFinset_iff]
    have hdiff := (hBx_diff k hk.le).2
    have hcoord := coord_abs_sub_le_norm (x k) (xBar k) i
    constructor
    · intro hi hxB0
      have hge := hclaim1_x k hk i hi
      rw [hxB0, sub_zero] at hcoord
      linarith
    · intro hi hx0
      have hge := (hnz_bar k).2.2.2 i hi
      rw [hx0, zero_sub, abs_neg] at hcoord
      linarith
  have hsw_after : ∀ k > N₀, SwitchCond B (x k) (xBar k) := fun k hk ↦
    switchCond_iff.mpr ⟨hclaim2_x k hk, hclaim2_B k hk⟩
  have hclaim3_B : ∀ k > N₀,
      suppFinset (matMulLin B (x k)) = suppFinset (matMulLin B (x (k + 1))) := fun k hk ↦ by
    have hstep_b := (hBx_step k hk.le (hsw_after k hk)).1
    ext i; simp only [mem_suppFinset_iff]
    have hci := coord_abs_sub_le_norm (matMulLin B (x (k + 1))) (matMulLin B (x k)) i
    constructor
    · intro hi hx1
      rw [hx1, zero_sub, abs_neg] at hci
      linarith [hclaim1_B k hk i hi]
    · intro hi hx0
      rw [hx0, sub_zero] at hci
      linarith [hclaim1_B (k + 1) (by omega) i hi]
  have hclaim3_x : ∀ k > N₀, suppFinset (x k) = suppFinset (x (k + 1)) := fun k hk ↦ by
    have hstep_x := (hBx_step k hk.le (hsw_after k hk)).2
    ext i; simp only [mem_suppFinset_iff]
    have hci := coord_abs_sub_le_norm (x (k + 1)) (x k) i
    constructor
    · intro hi hx1
      rw [hx1, zero_sub, abs_neg] at hci
      linarith [hclaim1_x k hk i hi]
    · intro hi hx0
      rw [hx0, sub_zero] at hci
      linarith [hclaim1_x (k + 1) (by omega) i hi]
  let T : Finset (Fin p) := suppFinset (matMulLin B (x (N₀ + 1)))
  let S : Finset (Fin n) := suppFinset (x (N₀ + 1))
  have hconst_B : ∀ k > N₀, suppFinset (matMulLin B (x k)) = T := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ + 1 ≤ k by omega)
    induction m with
    | zero => simp [T]
    | succ m ih =>
      rw [← Nat.add_assoc, ← hclaim3_B (N₀ + 1 + m) (by omega)]
      exact ih (by omega)
  have hconst_x : ∀ k > N₀, suppFinset (x k) = S := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ + 1 ≤ k by omega)
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [← Nat.add_assoc, ← hclaim3_x (N₀ + 1 + m) (by omega)]
      exact ih (by omega)
  refine ⟨T, S, N₀, fun k hk ↦ ⟨hconst_B k hk, (hclaim2_B k hk).symm.trans (hconst_B k hk),
    hconst_x k hk, (hclaim2_x k hk).symm.trans (hconst_x k hk), hsw_after k hk,
    PiMap_eq_stablePi_of_supp B l u (hconst_x k hk) (hconst_B k hk)⟩, fun xStar hxStar ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (Optimization.mem_clusterSet_iff.mp hxStar).tendsto_subseq
  have hx_sub_lim : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 xStar) := hφ_lim
  have hBx_sub_lim : Tendsto (fun m ↦ matMulLin B (x (φ m))) atTop (𝓝 (matMulLin B xStar)) :=
    (matMulLin B).continuous.continuousAt.tendsto.comp hφ_lim
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_ge_atTop (N₀ + 1))
  have hsub_all : ∃ K : ℕ, ∀ m ≥ K, N₀ < φ m ∧
      ‖matMulLin B (x (φ m)) - matMulLin B xStar‖ < ν / 4 ∧ ‖x (φ m) - xStar‖ < ν / 4 := by
    have hev1 : ∀ᶠ m in atTop, N₀ < φ m :=
      hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop N₀)
    have hev2 : ∀ᶠ m in atTop, ‖matMulLin B (x (φ m)) - matMulLin B xStar‖ < ν / 4 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hBx_sub_lim).eventually (Iio_mem_nhds (by positivity))
    have hev3 : ∀ᶠ m in atTop, ‖x (φ m) - xStar‖ < ν / 4 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hx_sub_lim).eventually (Iio_mem_nhds (by positivity))
    exact eventually_atTop.mp (hev1.and (hev2.and hev3))
  obtain ⟨K, hK⟩ := hsub_all
  obtain ⟨hK_gt, hK_B, hK_x⟩ := hK K le_rfl
  have hxStar_B : suppFinset (matMulLin B xStar) = T := by
    rw [← hconst_B (φ K) hK_gt]
    ext i; simp only [mem_suppFinset_iff]
    have hci := coord_abs_sub_le_norm (matMulLin B (x (φ K))) (matMulLin B xStar) i
    constructor
    · intro hne hx0
      have hev_nz : ∀ᶠ m in atTop, (matMulLin B (x (φ m))) i ≠ 0 :=
        hBx_sub_lim.eventually
          ((EuclideanSpace.proj i).continuous.continuousAt.eventually_ne (by simpa using hne))
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hev_nz.and
        (hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop N₀)))
      have hm_eq := hconst_B (φ m₀) (hm₀ m₀ le_rfl).2
      rw [← hconst_B (φ K) hK_gt] at hm_eq
      have hmem : i ∈ suppFinset (matMulLin B (x (φ K))) := by
        rw [← hm_eq, mem_suppFinset_iff]; exact (hm₀ m₀ le_rfl).1
      exact mem_suppFinset_iff.mp hmem hx0
    · intro hne hxStar0
      rw [hxStar0, sub_zero] at hci
      linarith [hclaim1_B (φ K) hK_gt i hne]
  have hxStar_x : suppFinset xStar = S := by
    rw [← hconst_x (φ K) hK_gt]
    ext i; simp only [mem_suppFinset_iff]
    have hci := coord_abs_sub_le_norm (x (φ K)) xStar i
    constructor
    · intro hne hx0
      have hev_nz : ∀ᶠ m in atTop, (x (φ m)) i ≠ 0 :=
        hφ_lim.eventually
          ((EuclideanSpace.proj i).continuous.continuousAt.eventually_ne (by simpa using hne))
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hev_nz.and
        (hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop N₀)))
      have hm_eq := hconst_x (φ m₀) (hm₀ m₀ le_rfl).2
      rw [← hconst_x (φ K) hK_gt] at hm_eq
      have hmem : i ∈ suppFinset (x (φ K)) := by
        rw [← hm_eq, mem_suppFinset_iff]; exact (hm₀ m₀ le_rfl).1
      exact mem_suppFinset_iff.mp hmem hx0
    · intro hne hxStar0
      rw [hxStar0, sub_zero] at hci
      linarith [hclaim1_x (φ K) hK_gt i hne]
  have hPi_eq : PiMap B l u xStar = stablePi B l u T S :=
    PiMap_eq_stablePi_of_supp B l u hxStar_x hxStar_B
  have hxStar_box : xStar ∈ boxSet l u :=
    (lemma_Fxk_iii hf B hlam1.le hlam2.le hseq hcBar).2.2.1 hxStar
  have hstat := (isStationary_objFun_iff_isLStationary B hlam1 hlam2 ⟨x 0, hbox 0⟩
    (hf.of_le (by decide)).contDiffAt).mpr (hstat_lim xStar hxStar)
  rw [isStationary_iff, (innerLimitingSubdiff_objFun_eq B hlam1 hlam2
    (hf.of_le (by decide)).contDiffAt hxStar_box).2] at hstat
  rcases hstat with ⟨v, hv, hv_eq⟩
  have hv_neg : v = -gradMap f xStar := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hv_eq
  rw [hv_neg, mem_innerLimitingNormalCone_PiMap_iff, hPi_eq] at hv
  exact ⟨hxStar_B, hxStar_x, hPi_eq, hv⟩

end Prop51

/-! ### Second-Order Taylor Bounds, Assumption 5.1, and Lemma 5.2 -/

section Lemma52

private theorem hasDerivAt_gradMap_line {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ gradMap f (x + s • d))
      ((Matrix.toEuclideanLin (hessMat f (x + t • d))) d) t := by
  let dualSymm : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcd : ContDiffAt ℝ 2 f (x + t • d) := hf.contDiffAt
  have hfd_grad : HasFDerivAt (gradMap f)
      (dualSymm.comp (fderiv ℝ (fderiv ℝ f) (x + t • d))) (x + t • d) := by
    have h1 := dualSymm.hasFDerivAt.comp (x + t • d) (hcd.hasFDerivAt_fderiv le_rfl)
    have heq : ⇑dualSymm ∘ fderiv ℝ f = gradMap f := funext fun z ↦ (gradMap_def f z).symm
    rwa [heq] at h1
  have hline : HasDerivAt (fun s ↦ x + s • d) d t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • d) (0 + (1 : ℝ) • d) t :=
      (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const d)
    rwa [zero_add, one_smul] at h1
  have hcomp := hfd_grad.comp_hasDerivAt t hline
  refine hcomp.congr_deriv ?_
  change (dualSymm.comp (fderiv ℝ (fderiv ℝ f) (x + t • d))) d =
    (Matrix.toEuclideanLin (hessMat f (x + t • d))) d
  rw [toEuclideanLin_hessMat, hfd_grad.fderiv]; rfl

/-- First-order Lipschitz error bound for `gradMap f` on a convex set `U` where `hessMat f` is
`L₂`-Lipschitz in spectral norm. -/
theorem norm_gradMap_sub_hessMat_le_on_convex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip : ∀ a ∈ U, ∀ b ∈ U, ‖hessMat f a - hessMat f b‖ ≤ L₂ * ‖a - b‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    ‖gradMap f y - gradMap f x - (Matrix.toEuclideanLin (hessMat f x)) (y - x)‖ ≤
      (L₂ / 2) * ‖y - x‖ ^ 2 := by
  let d : EuclideanSpace ℝ (Fin n) := y - x
  let err : EuclideanSpace ℝ (Fin n) :=
    gradMap f y - gradMap f x - (Matrix.toEuclideanLin (hessMat f x)) d
  have hdir : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪err, v⟫_ℝ ≤ (L₂ / 2) * ‖d‖ ^ 2 * ‖v‖ := fun v ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • d
    let ψ : ℝ → ℝ := fun t ↦
      ⟪gradMap f (γ t) - gradMap f x - t • (Matrix.toEuclideanLin (hessMat f x)) d, v⟫_ℝ -
        (L₂ / 2) * t ^ 2 * ‖d‖ ^ 2 * ‖v‖
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
      simpa only [γ, d] using hU.add_smul_sub_mem hx hy ht
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ
        (⟪(Matrix.toEuclideanLin (hessMat f (γ t) - hessMat f x)) d, v⟫_ℝ -
          L₂ * t * ‖d‖ ^ 2 * ‖v‖) (Set.Icc (0 : ℝ) 1) t := fun t _ ↦ by
      have hg := hasDerivAt_gradMap_line hf x d t
      have hterm1 : HasDerivAt
          (fun s ↦ gradMap f (γ s) - gradMap f x - s • (Matrix.toEuclideanLin (hessMat f x)) d)
          ((Matrix.toEuclideanLin (hessMat f (γ t))) d -
            (Matrix.toEuclideanLin (hessMat f x)) d) t := by
        have h1 : HasDerivAt
            (fun s : ℝ ↦
              gradMap f (γ s) - gradMap f x - s • (Matrix.toEuclideanLin (hessMat f x)) d)
            ((Matrix.toEuclideanLin (hessMat f (γ t))) d - 0 -
              (1 : ℝ) • (Matrix.toEuclideanLin (hessMat f x)) d) t :=
          (hg.sub (hasDerivAt_const t (gradMap f x))).sub
            ((hasDerivAt_id' t).smul_const ((Matrix.toEuclideanLin (hessMat f x)) d))
        rwa [sub_zero, one_smul] at h1
      have hin : HasDerivAt
          (fun s ↦ ⟪gradMap f (γ s) - gradMap f x - s • (Matrix.toEuclideanLin (hessMat f x)) d,
            v⟫_ℝ)
          ⟪(Matrix.toEuclideanLin (hessMat f (γ t))) d -
            (Matrix.toEuclideanLin (hessMat f x)) d, v⟫_ℝ t := by
        simpa only [inner_zero_right, inner_zero_left, add_zero, zero_add] using
          hterm1.inner ℝ (hasDerivAt_const t v)
      have hquad : HasDerivAt (fun s : ℝ ↦ (L₂ / 2) * s ^ 2 * ‖d‖ ^ 2 * ‖v‖)
          (L₂ * t * ‖d‖ ^ 2 * ‖v‖) t := by
        have hp := (((hasDerivAt_pow 2 t).const_mul (L₂ / 2)).mul_const (‖d‖ ^ 2)).mul_const ‖v‖
        convert hp using 1; ring
      refine (hin.sub hquad).hasDerivWithinAt.congr_deriv ?_
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
    have hnonpos : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ⟪(Matrix.toEuclideanLin (hessMat f (γ t) - hessMat f x)) d, v⟫_ℝ -
          L₂ * t * ‖d‖ ^ 2 * ‖v‖ ≤ 0 := fun t ht ↦ by
      have hcs := real_inner_le_norm
        ((Matrix.toEuclideanLin (hessMat f (γ t) - hessMat f x)) d) v
      have hop := norm_toEuclideanLin_le_opNorm (hessMat f (γ t) - hessMat f x) d
      have hlip := hLip (γ t) (hγ_mem t (Ico_subset_Icc_self ht)) x hx
      have hsub : γ t - x = t • d := by dsimp [γ]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
      have hbd : ‖(Matrix.toEuclideanLin (hessMat f (γ t) - hessMat f x)) d‖ ≤
          L₂ * t * ‖d‖ ^ 2 := by
        calc ‖(Matrix.toEuclideanLin (hessMat f (γ t) - hessMat f x)) d‖
            ≤ ‖hessMat f (γ t) - hessMat f x‖ * ‖d‖ := hop
          _ ≤ (L₂ * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
          _ = L₂ * t * ‖d‖ ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_right hbd (norm_nonneg v)]
    have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hderiv t ht).continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact hnonpos t ⟨ht.1.le, ht.2⟩)
    have hle := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    have h0 : ψ 0 = 0 := by simp [ψ, γ]
    have h1 : ψ 1 = ⟪err, v⟫_ℝ - (L₂ / 2) * ‖d‖ ^ 2 * ‖v‖ := by
      simp [ψ, γ, err, d]
    linarith
  have hself := hdir err
  rw [real_inner_self_eq_norm_sq] at hself
  by_cases herr : ‖err‖ = 0
  · change ‖err‖ ≤ (L₂ / 2) * ‖d‖ ^ 2; rw [herr]; positivity
  · have herr_pos : 0 < ‖err‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm herr)
    exact le_of_mul_le_mul_right (by simpa only [sq] using hself) herr_pos

/-- Second-order Taylor upper bound for `f` on a convex set `U` where `hessMat f` is
`L₂`-Lipschitz in spectral norm. -/
theorem taylor2_sub_le_on_convex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip : ∀ a ∈ U, ∀ b ∈ U, ‖hessMat f a - hessMat f b‖ ≤ L₂ * ‖a - b‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    f y - f x - ⟪gradMap f x, y - x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y - x, (Matrix.toEuclideanLin (hessMat f x)) (y - x)⟫_ℝ ≤
      (L₂ / 6) * ‖y - x‖ ^ 3 := by
  let d : EuclideanSpace ℝ (Fin n) := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • d
  let χ : ℝ → ℝ := fun t ↦
    f (γ t) - f x - t * ⟪gradMap f x, d⟫_ℝ -
      (t ^ 2 / 2) * ⟪d, (Matrix.toEuclideanLin (hessMat f x)) d⟫_ℝ -
      (L₂ / 6) * t ^ 3 * ‖d‖ ^ 3
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    simpa only [γ, d] using hU.add_smul_sub_mem hx hy ht
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt χ
      (⟪gradMap f (γ t) - gradMap f x -
        (Matrix.toEuclideanLin (hessMat f x)) (γ t - x), d⟫_ℝ -
        (L₂ / 2) * t ^ 2 * ‖d‖ ^ 3) (Set.Icc (0 : ℝ) 1) t := fun t _ ↦ by
    have hline : HasDerivAt γ d t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • d) (0 + (1 : ℝ) • d) t :=
        (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const d)
      rwa [zero_add, one_smul] at h1
    have hfγ : HasDerivAt (fun s ↦ f (γ s)) ⟪gradMap f (γ t), d⟫_ℝ t := by
      have hfd := (hasFDerivAt_gradMap (hf.differentiable (by norm_num) (γ t))).comp_hasDerivAt
        t hline
      simpa only [Function.comp_def, innerSL_apply_apply ℝ] using hfd
    have h1 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradMap f x, d⟫_ℝ) ⟪gradMap f x, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradMap f x, d⟫_ℝ
    have h2 : HasDerivAt
        (fun s : ℝ ↦ (s ^ 2 / 2) * ⟪d, (Matrix.toEuclideanLin (hessMat f x)) d⟫_ℝ)
        (t * ⟪d, (Matrix.toEuclideanLin (hessMat f x)) d⟫_ℝ) t := by
      have hp := ((hasDerivAt_pow 2 t).div_const 2).mul_const
        ⟪d, (Matrix.toEuclideanLin (hessMat f x)) d⟫_ℝ
      convert hp using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ (L₂ / 6) * s ^ 3 * ‖d‖ ^ 3)
        ((L₂ / 2) * t ^ 2 * ‖d‖ ^ 3) t := by
      have hp := ((hasDerivAt_pow 3 t).const_mul (L₂ / 6)).mul_const (‖d‖ ^ 3)
      convert hp using 1; ring
    refine ((((hfγ.sub_const (f x)).sub h1).sub h2).sub h3).hasDerivWithinAt.congr_deriv ?_
    have hγx : γ t - x = t • d := by dsimp [γ]; abel
    have hsym : ⟪(Matrix.toEuclideanLin (hessMat f x)) d, d⟫_ℝ =
        ⟪d, (Matrix.toEuclideanLin (hessMat f x)) d⟫_ℝ := real_inner_comm _ _
    rw [hγx, map_smul]
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hsym]
  have hnonpos : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ⟪gradMap f (γ t) - gradMap f x - (Matrix.toEuclideanLin (hessMat f x)) (γ t - x), d⟫_ℝ -
        (L₂ / 2) * t ^ 2 * ‖d‖ ^ 3 ≤ 0 := fun t ht ↦ by
    have hcs := real_inner_le_norm
      (gradMap f (γ t) - gradMap f x - (Matrix.toEuclideanLin (hessMat f x)) (γ t - x)) d
    have hbd := norm_gradMap_sub_hessMat_le_on_convex hf hU hL₂ hLip hx
      (hγ_mem t (Ico_subset_Icc_self ht))
    have hγx : γ t - x = t • d := by dsimp [γ]; abel
    have hnorm_sq : ‖γ t - x‖ ^ 2 = t ^ 2 * ‖d‖ ^ 2 := by
      rw [hγx, norm_smul, Real.norm_of_nonneg ht.1, mul_pow]
    rw [hnorm_sq] at hbd
    have hmul := mul_le_mul_of_nonneg_right hbd (norm_nonneg d)
    have hpow : (L₂ / 2) * (t ^ 2 * ‖d‖ ^ 2) * ‖d‖ = (L₂ / 2) * t ^ 2 * ‖d‖ ^ 3 := by ring
    linarith [hcs, hmul, hpow]
  have hanti : AntitoneOn χ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact hnonpos t ⟨ht.1.le, ht.2⟩)
  have hle := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : χ 0 = 0 := by simp [χ, γ]
  have h1 : χ 1 = f y - f x - ⟪gradMap f x, d⟫_ℝ -
      (1 / 2 : ℝ) * ⟪d, (Matrix.toEuclideanLin (hessMat f x)) d⟫_ℝ -
      (L₂ / 6) * ‖d‖ ^ 3 := by
    simp [χ, γ, d]
  linarith

/-- **Assumption 5.1** (`\ref{ass-Lip}`, `main.tex:842-844`): the Hessian `hessMat f` is locally
Lipschitz continuous (in spectral norm) on an open set `O` containing `Optimization.clusterSet x`.
-/
def HessianLipAssm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ O : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen O ∧ Optimization.clusterSet x ⊆ O ∧ LocallyLipschitzOn O (hessMat f)

/-- Definitional unfolding of `HessianLipAssm`. -/
theorem hessianLipAssm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    HessianLipAssm f x = (∃ O : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen O ∧ Optimization.clusterSet x ⊆ O ∧ LocallyLipschitzOn O (hessMat f)) := by rfl

/-- Characterization of `HessianLipAssm`. -/
@[simp]
theorem hessianLipAssm_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    HessianLipAssm f x ↔ ∃ O : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen O ∧ Optimization.clusterSet x ⊆ O ∧ LocallyLipschitzOn O (hessMat f) := by
  rw [hessianLipAssm_def]

/-- Uniform local Lipschitz constant and radius near a nonempty compact cluster set under
`HessianLipAssm f x`. -/
theorem exists_uniform_hessMat_lipschitz_near_clusterSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcomp : IsCompact (Optimization.clusterSet x)) (hne : (Optimization.clusterSet x).Nonempty)
    (hLipAssm : HessianLipAssm f x) :
    ∃ r₀ > (0 : ℝ), ∃ L₂ > (0 : ℝ), ∀ z d : EuclideanSpace ℝ (Fin n),
      Metric.infDist z (Optimization.clusterSet x) < r₀ → ‖d‖ < r₀ →
      ∃ B : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ B ∧ z ∈ B ∧ z + d ∈ B ∧
        ∀ a ∈ B, ∀ b ∈ B, ‖hessMat f a - hessMat f b‖ ≤ L₂ * ‖a - b‖ := by
  classical
  rcases hessianLipAssm_iff.mp hLipAssm with ⟨O, hO, hsub, hLoc⟩
  have hex : ∀ w : Optimization.clusterSet x, ∃ (r : ℝ) (K : ℝ≥0),
      0 < r ∧ Metric.ball w.1 r ⊆ O ∧ LipschitzOnWith K (hessMat f) (Metric.ball w.1 r) := by
    intro w
    have hwO : w.1 ∈ O := hsub w.2
    obtain ⟨K, t, ht_mem, hK⟩ := hLoc hwO
    have ht_nhds : t ∈ 𝓝 w.1 := by rwa [hO.nhdsWithin_eq hwO] at ht_mem
    obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hO.mem_nhds hwO) ht_nhds)
    exact ⟨r, K, hr, fun y hy ↦ (hr_ball hy).1, hK.mono fun y hy ↦ (hr_ball hy).2⟩
  choose r K hr_pos _ hr_lip using hex
  have hcover : Optimization.clusterSet x ⊆
      ⋃ w : Optimization.clusterSet x, Metric.ball w.1 (r w / 3) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by positivity [hr_pos ⟨z, hz⟩])⟩
  obtain ⟨t, ht_cover⟩ := hcomp.elim_finite_subcover
    (fun w : Optimization.clusterSet x ↦ Metric.ball w.1 (r w / 3))
    (fun w ↦ Metric.isOpen_ball) hcover
  obtain ⟨w₀, hw₀⟩ := id hne
  have ht_ne : t.Nonempty := by
    obtain ⟨w, hw_t, _⟩ := Set.mem_iUnion₂.mp (ht_cover hw₀)
    exact ⟨w, hw_t⟩
  let r₀ : ℝ := t.inf' ht_ne fun w ↦ r w / 3
  let L₂ : ℝ := max (t.sup' ht_ne fun w ↦ (K w : ℝ)) 1
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff ht_ne).mpr fun w _ ↦ div_pos (hr_pos w) three_pos
  refine ⟨r₀, hr₀_pos, L₂, by positivity, fun z d hz_inf hd ↦ ?_⟩
  obtain ⟨w_near, hw_near, hdist_zw⟩ := (Metric.infDist_lt_iff hne).mp hz_inf
  obtain ⟨w, hw_t, hmem_w⟩ := Set.mem_iUnion₂.mp (ht_cover hw_near)
  have hr₀_le : r₀ ≤ r w / 3 := Finset.inf'_le _ hw_t
  have hL₂_ge : (K w : ℝ) ≤ L₂ := (Finset.le_sup' (fun u ↦ (K u : ℝ)) hw_t).trans (le_max_left _ _)
  have hz_ball : z ∈ Metric.ball w.1 (r w) := by
    rw [Metric.mem_ball] at hmem_w ⊢
    calc dist z w.1 ≤ dist z w_near + dist w_near w.1 := dist_triangle _ _ _
      _ < r₀ + r w / 3 := add_lt_add hdist_zw hmem_w
      _ ≤ r w / 3 + r w / 3 := by linarith [hr₀_le]
      _ < r w := by linarith [hr_pos w]
  have hzd_ball : z + d ∈ Metric.ball w.1 (r w) := by
    rw [Metric.mem_ball] at hz_ball ⊢
    calc dist (z + d) w.1 ≤ dist (z + d) z + dist z w.1 := dist_triangle _ _ _
      _ = ‖d‖ + dist z w.1 := by rw [dist_eq_norm, add_sub_cancel_left]
      _ < r₀ + (r w / 3 + r w / 3) := by
          have hzw : dist z w.1 < r w / 3 + r w / 3 := by
            rw [Metric.mem_ball] at hmem_w
            linarith [dist_triangle z w_near w.1]
          exact add_lt_add hd hzw
      _ ≤ r w / 3 + (r w / 3 + r w / 3) := by linarith [hr₀_le]
      _ = r w := by ring
  refine ⟨Metric.ball w.1 (r w), convex_ball w.1 (r w), hz_ball, hzd_ball, fun a ha b hb ↦ ?_⟩
  have hdist := (hr_lip w).dist_le_mul a ha b hb
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right hL₂_ge (norm_nonneg _))

/-- **Lemma 5.2** (`\ref{unit-step}`, `main.tex:848-850`): under `IsPGiPNSeq`, `ContDiff ℝ 2 f`,
`0 < lam1, 0 < lam2`, `l ≤ 0 ≤ u`, uniform spectral-norm bound `‖G k‖ ≤ cBar` on `K₂`,
`MatrixGe (G k) (hessMat f (x k))` eventually on `K₂`, and Assumption 5.1 (`HessianLipAssm f x`),
the Newton line-search step size satisfies `α_k = 1` (`t_k = 0`, `x^{k+1} = y^k`) for all
sufficiently large `k`. -/
theorem unit_step {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    (hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)))
    (hLipAssm : HessianLipAssm f x) :
    ∀ᶠ k in atTop, αSeq k = 1 ∧ t k = 0 ∧ x (k + 1) = y k := by
  have hbox := hseq.mem_boxSet hlam1.le hlam2.le
  obtain ⟨hne_cl, hcomp_cl, _, _⟩ := lemma_Fxk_iii hf B hlam1.le hlam2.le hseq hcBar
  obtain ⟨r₀, hr₀, L₂, hL₂, hloc_lip⟩ :=
    exists_uniform_hessMat_lipschitz_near_clusterSet hcomp_cl hne_cl hLipAssm
  obtain ⟨T, S, kBar, hstab, _⟩ := prop_supp hf B hlam1 hlam2 hl hu hseq hcBar
  obtain ⟨c₁, c₂, hc₁, hc₂, hprop3⟩ := xk_prop_iii hf B hlam1.le hlam2.le hseq hcBar
  obtain ⟨hx_diff_lim, hd_lim⟩ := lemma_Fxk_ii hf B hlam1.le hlam2.le hseq hcBar
  obtain ⟨L₁, _, _, _, hμBar_mem⟩ := isPGiPNSeq_bounds hf B hlam1.le hlam2.le hseq
  have hseq' := hseq
  rw [isPGiPNSeq_def] at hseq'
  rcases hseq' with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, _, _, hb₁, _, _, hϱ1, hσ0, hσ1, hσς, _, _, _⟩
  let μTil : ℝ := max μMax (τ * (L₁ + α))
  have hrk_lim : Tendsto (fun k ↦ ‖μBar k • (x k - xBar k)‖) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ μTil * ‖x k - xBar k‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hx_diff_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun k ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (lt_of_lt_of_le hμMin (hμBar_mem k).1).le]
        exact mul_le_mul_of_nonneg_right (hμBar_mem k).2 (norm_nonneg _))
  have hinf_lim : Tendsto (fun k ↦ Metric.infDist (x k) (Optimization.clusterSet x))
      atTop (𝓝 0) :=
    Optimization.tendsto_infDist_clusterSet_zero_of_isCompact (isCompact_boxSet l u)
      (Eventually.of_forall hbox)
  have hd_full_lim : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 0) := by
    have hsw_ev : ∀ᶠ k in atTop, k ∈ {j : ℕ | SwitchCond B (x j) (xBar j)} :=
      eventually_atTop.mpr ⟨kBar + 1, fun k hk ↦ (hstab k hk).2.2.2.2.1⟩
    rw [← inf_eq_left.mpr (Filter.le_principal_iff.mpr hsw_ev)]
    exact hd_lim
  let err1 : ℕ → ℝ := fun k ↦
    ((1 - ϱ) / (2 * c₁)) * ‖μBar k • (x k - xBar k)‖ ^ (ς - σ)
  let err2 : ℕ → ℝ := fun k ↦ (L₂ * c₂ / 6) * ‖μBar k • (x k - xBar k)‖ ^ (1 - 2 * σ)
  have herr1_lim : Tendsto err1 atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k ↦ ‖μBar k • (x k - xBar k)‖ ^ (ς - σ)) atTop (𝓝 0) := by
      have hcomp := (Real.continuousAt_rpow_const 0 (ς - σ)
        (Or.inr (by linarith : 0 ≤ ς - σ))).tendsto.comp hrk_lim
      rw [Real.zero_rpow (by linarith : (ς - σ : ℝ) ≠ 0)] at hcomp; exact hcomp
    simpa [err1] using tendsto_const_nhds.mul hrpow
  have herr2_lim : Tendsto err2 atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k ↦ ‖μBar k • (x k - xBar k)‖ ^ (1 - 2 * σ)) atTop (𝓝 0) := by
      have hcomp := (Real.continuousAt_rpow_const 0 (1 - 2 * σ)
        (Or.inr (by linarith : 0 ≤ 1 - 2 * σ))).tendsto.comp hrk_lim
      rw [Real.zero_rpow (by linarith : (1 - 2 * σ : ℝ) ≠ 0)] at hcomp; exact hcomp
    simpa [err2] using tendsto_const_nhds.mul hrpow
  have hc_pos : 0 < (1 / 2 - ϱ) * b₁ := mul_pos (by linarith) hb₁
  have hev_err : ∀ᶠ k in atTop, err1 k + err2 k ≤ (1 / 2 - ϱ) * b₁ :=
    (herr1_lim.add herr2_lim).eventually (Iic_mem_nhds (by simpa using hc_pos))
  filter_upwards [eventually_gt_atTop kBar, hG_hess, hinf_lim.eventually (Iio_mem_nhds hr₀),
    hd_full_lim.eventually (Iio_mem_nhds hr₀), hev_err] with
      k hk_gt hk_hess hinf_lt hd_lt herr_le
  have hsw : SwitchCond B (x k) (xBar k) := (hstab k hk_gt).2.2.2.2.1
  have hG_ge : MatrixGe (G k) (hessMat f (x k)) := hk_hess hsw
  obtain ⟨hls, hμBar_eq, hne, hsw_imp, _⟩ := hstep k
  obtain ⟨hnewt, hnt, hα_eq, hx_next⟩ := hsw_imp hsw
  have hμBar_pos : 0 < μBar k := lt_of_lt_of_le hμMin (hμBar_mem k).1
  have hxBar_prox := hμBar_eq ▸
    ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hls).2.1
  have hrk_eq : KKTResidual f (PiMap B l u (x k)) (μBar k) (x k) = μBar k • (x k - xBar k) :=
    (remark_hybrid_iii B hlam1.le hlam2.le (hbox k) hsw hμBar_pos hxBar_prox).2
  have hrk_pos : 0 < ‖μBar k • (x k - xBar k)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμBar_pos.le]
    exact mul_pos hμBar_pos (norm_sub_pos_iff.mpr hne)
  have hnt_d := (isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt
  have hdk_eq : y k = x k + d k := by rw [hnt_d.1]; abel
  obtain ⟨U_ball, hU_conv, hxk_U, hyk_U, hU_lip⟩ :=
    hloc_lip (x k) (d k) hinf_lt (by simpa using hd_lt)
  have htay := taylor2_sub_le_on_convex hf hU_conv hL₂.le hU_lip hxk_U (hdk_eq ▸ hyk_U)
  rw [show y k - x k = d k from hnt_d.1.symm] at htay
  have hnewt' := hnewt; rw [isInexactNewtonCond_def] at hnewt'
  rcases hnewt' with ⟨hGk_sc, _, ζ, hζ_mem, hζ_bd⟩
  have hζ_nc := mem_normalCone_of_mem_innerLimitingSubdiff_thetaFun f B l u (x k) hGk_sc.isSymm
    hζ_mem
  have hvi := (Optimization.mem_normalCone_iff.mp hζ_nc).2 (x k) (self_mem_PiMap (hbox k))
  rw [show x k - y k = -d k by rw [hnt_d.1]; abel, inner_neg_right,
    show y k - x k = d k from hnt_d.1.symm] at hvi
  have hgrad_bd : ⟪gradMap f (x k), d k⟫_ℝ ≤
      -⟪d k, (Matrix.toEuclideanLin (G k)) (d k)⟫_ℝ + ⟪ζ, d k⟫_ℝ := by
    rw [inner_sub_left, inner_add_left] at hvi
    linarith [real_inner_comm ((Matrix.toEuclideanLin (G k)) (d k)) (d k)]
  have hG_hess_inner : 0 ≤ ⟪d k, (Matrix.toEuclideanLin (G k - hessMat f (x k))) (d k)⟫_ℝ := by
    rw [matrixGe_def] at hG_ge
    have hq : 0 ≤ (d k).ofLp ⬝ᵥ (G k - hessMat f (x k)) *ᵥ (d k).ofLp := by
      simpa using hG_ge.dotProduct_mulVec_nonneg (d k).ofLp
    have hi : ⟪d k, (Matrix.toEuclideanLin (G k - hessMat f (x k))) (d k)⟫_ℝ =
        (d k).ofLp ⬝ᵥ (G k - hessMat f (x k)) *ᵥ (d k).ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
      exact dotProduct_comm _ _
    linarith
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hG_hess_inner
  have hquad_main : (1 - ϱ) * (-⟪d k, (Matrix.toEuclideanLin (G k)) (d k)⟫_ℝ) +
      (1 / 2 : ℝ) * ⟪d k, (Matrix.toEuclideanLin (hessMat f (x k))) (d k)⟫_ℝ ≤
      -(1 / 2 - ϱ) * b₁ * ‖μBar k • (x k - xBar k)‖ ^ σ * ‖d k‖ ^ 2 := by
    have hsc := hGk_sc.le_inner (d k)
    have h1 : (1 / 2 - ϱ) * (b₁ * ‖μBar k • (x k - xBar k)‖ ^ σ * ‖d k‖ ^ 2) ≤
        (1 / 2 - ϱ) * ⟪d k, (Matrix.toEuclideanLin (G k)) (d k)⟫_ℝ :=
      mul_le_mul_of_nonneg_left hsc (by linarith)
    linarith
  have hζ_le : ‖ζ‖ ≤ (1 / 2 : ℝ) * ‖μBar k • (x k - xBar k)‖ ^ (1 + ς) :=
    hζ_bd.trans (mul_le_mul (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      (min_le_right _ _) (le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (by norm_num))
  have hdk_prop := hprop3 k hsw
  rw [hrk_eq] at hdk_prop
  have hrk_le_dk : ‖μBar k • (x k - xBar k)‖ ≤ (1 / c₁) * ‖d k‖ := by
    have h1 := div_le_div_of_nonneg_right hdk_prop.1 hc₁.le
    rw [mul_div_cancel_left₀ _ hc₁.ne'] at h1
    simpa [div_eq_mul_inv, mul_comm] using h1
  have hpow_1ς : ‖μBar k • (x k - xBar k)‖ ^ (1 + ς) =
      ‖μBar k • (x k - xBar k)‖ ^ (ς - σ) * ‖μBar k • (x k - xBar k)‖ ^ σ *
        ‖μBar k • (x k - xBar k)‖ := by
    rw [← Real.rpow_add hrk_pos, show (ς - σ) + σ = ς by ring,
      show ‖μBar k • (x k - xBar k)‖ ^ (1 + ς) =
        ‖μBar k • (x k - xBar k)‖ ^ ς * ‖μBar k • (x k - xBar k)‖ ^ (1 : ℝ) by
        rw [← Real.rpow_add hrk_pos, add_comm ς 1], Real.rpow_one]
  have hζ_term : (1 - ϱ) * ⟪ζ, d k⟫_ℝ ≤
      err1 k * ‖μBar k • (x k - xBar k)‖ ^ σ * ‖d k‖ ^ 2 := by
    have hcs := real_inner_le_norm ζ (d k)
    have h1 : ⟪ζ, d k⟫_ℝ ≤ (1 / (2 * c₁)) * ‖μBar k • (x k - xBar k)‖ ^ (ς - σ) *
        ‖μBar k • (x k - xBar k)‖ ^ σ * ‖d k‖ ^ 2 := calc
      ⟪ζ, d k⟫_ℝ ≤ ‖ζ‖ * ‖d k‖ := hcs
      _ ≤ ((1 / 2 : ℝ) * ‖μBar k • (x k - xBar k)‖ ^ (1 + ς)) * ‖d k‖ :=
            mul_le_mul_of_nonneg_right hζ_le (norm_nonneg _)
      _ = (1 / 2 : ℝ) * (‖μBar k • (x k - xBar k)‖ ^ (ς - σ) *
            ‖μBar k • (x k - xBar k)‖ ^ σ) * ‖μBar k • (x k - xBar k)‖ * ‖d k‖ := by
            rw [hpow_1ς]; ring
      _ ≤ (1 / 2 : ℝ) * (‖μBar k • (x k - xBar k)‖ ^ (ς - σ) *
            ‖μBar k • (x k - xBar k)‖ ^ σ) * ((1 / c₁) * ‖d k‖) * ‖d k‖ := by
            gcongr
      _ = (1 / (2 * c₁)) * ‖μBar k • (x k - xBar k)‖ ^ (ς - σ) *
            ‖μBar k • (x k - xBar k)‖ ^ σ * ‖d k‖ ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - ϱ)
    convert hmul using 1; dsimp [err1]; ring
  have hpow_1mσ : ‖μBar k • (x k - xBar k)‖ ^ (1 - σ) =
      ‖μBar k • (x k - xBar k)‖ ^ (1 - 2 * σ) * ‖μBar k • (x k - xBar k)‖ ^ σ := by
    rw [← Real.rpow_add hrk_pos]; congr 1; ring
  have hcub_term : (L₂ / 6) * ‖d k‖ ^ 3 ≤
      err2 k * ‖μBar k • (x k - xBar k)‖ ^ σ * ‖d k‖ ^ 2 := by
    calc (L₂ / 6) * ‖d k‖ ^ 3 = (L₂ / 6) * ‖d k‖ * ‖d k‖ ^ 2 := by ring
      _ ≤ (L₂ / 6) * (c₂ * ‖μBar k • (x k - xBar k)‖ ^ (1 - σ)) * ‖d k‖ ^ 2 := by
            gcongr; exact hdk_prop.2
      _ = err2 k * ‖μBar k • (x k - xBar k)‖ ^ σ * ‖d k‖ ^ 2 := by
            rw [hpow_1mσ]; dsimp [err2]; ring
  have harm0 : f (x k + (β ^ (0 : ℕ)) • d k) ≤
      f (x k) + ϱ * (β ^ (0 : ℕ)) * ⟪gradMap f (x k), d k⟫_ℝ := by
    rw [pow_zero, one_smul, mul_one, ← hdk_eq]
    have hstep_neg : (-(1 / 2 - ϱ) * b₁ + err1 k + err2 k) *
        ‖μBar k • (x k - xBar k)‖ ^ σ * ‖d k‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hrk_pos.le _))
        (sq_nonneg _)
    have h1 : f (y k) - f (x k) - ϱ * ⟪gradMap f (x k), d k⟫_ℝ ≤
        (1 - ϱ) * ⟪gradMap f (x k), d k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪d k, (Matrix.toEuclideanLin (hessMat f (x k))) (d k)⟫_ℝ +
          (L₂ / 6) * ‖d k‖ ^ 3 := by linarith
    have h2 : (1 - ϱ) * ⟪gradMap f (x k), d k⟫_ℝ ≤
        (1 - ϱ) * (-⟪d k, (Matrix.toEuclideanLin (G k)) (d k)⟫_ℝ) + (1 - ϱ) * ⟪ζ, d k⟫_ℝ := by
      have h := mul_le_mul_of_nonneg_left hgrad_bd (by linarith : 0 ≤ 1 - ϱ)
      linarith
    linarith
  have ht0 : t k = 0 := by
    by_contra hne0
    exact hnt_d.2.2 0 (Nat.pos_of_ne_zero hne0) harm0
  have hα1 : αSeq k = 1 := by rw [hα_eq, ht0, pow_zero]
  refine ⟨hα1, ht0, ?_⟩
  rw [hx_next, hα1, one_smul, hdk_eq]

/-- **Lemma 5.2 for `G_k^1`** (`\ref{unit-step}`, `\eqref{rnm_liu}`): under `HessianLipAssm f x`,
`f(x) = h(Ax - b)` with `ContDiff ℝ 2 h`, and `[NeZero m]`, `α_k = 1` holds eventually without an
external `hG_hess` hypothesis. -/
theorem unit_step_hessApprox1 {m p n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) :
    ∀ᶠ k in atTop, αSeq k = 1 ∧ t k = 0 ∧ x (k + 1) = y k := by
  have hcBar := exists_hessApprox1_norm_bound_of_seq A b hf_eq hf hh B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, hb₂, _⟩
  exact unit_step hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox1_cond A b hf_eq hh hb₁.le hb₂ σ (μBar k) (x k) (xBar k)).2)
    hLipAssm

/-- **Lemma 5.2 for `G_k^2`** (`\ref{unit-step}`, `\eqref{rnm_new}`): under `HessianLipAssm f x`
and `f(x) = h(Ax - b)` with `ContDiff ℝ 2 h`, `α_k = 1` holds eventually without an external
`hG_hess` hypothesis. -/
theorem unit_step_hessApprox2 {m p n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox2 h A b b₁ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) :
    ∀ᶠ k in atTop, αSeq k = 1 ∧ t k = 0 ∧ x (k + 1) = y k := by
  have hcBar := exists_hessApprox2_norm_bound_of_seq A b hf_eq hf hh B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, _⟩
  exact unit_step hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox2_cond A b hf_eq hh hb₁.le σ (μBar k) (x k) (xBar k)).2)
    hLipAssm

/-- **Lemma 5.2 for `G_k^3`** (`\ref{unit-step}`, `\eqref{rnm_old}`): under `HessianLipAssm f x`
and `[NeZero n]`, `α_k = 1` holds eventually without an external `hG_hess` hypothesis. -/
theorem unit_step_hessApprox3 {p n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox3 f b₁ b₂ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) :
    ∀ᶠ k in atTop, αSeq k = 1 ∧ t k = 0 ∧ x (k + 1) = y k := by
  have hcBar := exists_hessApprox3_norm_bound_of_seq hf B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, hb₂, _⟩
  exact unit_step hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox3_cond hf hb₁.le hb₂ σ (μBar k) (x k) (xBar k)).2)
    hLipAssm

end Lemma52
end Papers.arxiv_2312_15718
