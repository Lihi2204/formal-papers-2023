module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Gao, Yunfei Qu, Chunfeng Cui, Deren
   Han, "Improving the generalization via coupled tensor norm regularization", arXiv:2302.11780
   (v1), https://arxiv.org/abs/2302.11780v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2302_11780.DeepNeuralNetwork

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local ReLU Clarke Regularity and Unbounded-Iterate Counterexample for Alternating Minimization

This module formalizes Remark 3.2 (local epigraphical Clarke regularity of the quadratic-penalty
coupled-norm objective for two-layer ReLU neural networks on open non-zero pre-activation chambers,
together with an explicit nonsmooth yet locally Clarke-regular cross-entropy witness) and the
unbounded-iterate counterexample for Theorem 3.4 from Subsection 3.2 of Ying Gao, Yunfei Qu,
Chunfeng Cui, and Deren Han, *"Improving the generalization via coupled tensor norm
regularization"*, `arXiv:2302.11780v1`. All declarations in this module are proved in Lean with
standard Lean axioms.

## Main declarations

- **Neighborhood invariance of epigraphical Clarke regularity**:
  `IsClarkeRegularFunAt.congr_nhds`.
- **Two-layer ReLU parameter Hilbert carrier and local Clarke regularity (Remark 3.2)**:
  `ReLUTwoLayerParam`, `reluTwoLayerNet`, `reluTwoLayerNet_def`, `reluTwoLayerNet_apply`,
  `eventually_isClarkeRegularFunAt_dnnPenaltyObj_reluTwoLayerNet`,
  `eventually_isClarkeRegularFunAt_dnnPenaltyObj_crossEntropy_reluTwoLayerNet`,
  `exists_reluTwoLayerNet_nonsmooth_clarkeRegular_nhds`.
- **Unbounded-iterate counterexample for Theorem 3.4**:
  `erratum_thm34_unbounded_theta_counterexample`.

## Source correspondence

- **Subsection 3.2, Remark 3.2 (`Manuscript.tex`, lines 751–753)**:
  `IsClarkeRegularFunAt.congr_nhds`, `ReLUTwoLayerParam`, `reluTwoLayerNet`,
  `eventually_isClarkeRegularFunAt_dnnPenaltyObj_reluTwoLayerNet`,
  `eventually_isClarkeRegularFunAt_dnnPenaltyObj_crossEntropy_reluTwoLayerNet`,
  `exists_reluTwoLayerNet_nonsmooth_clarkeRegular_nhds`.
- **Subsection 3.2, Theorem 3.4 (, `Manuscript.tex`, line 605)**:
  `erratum_thm34_unbounded_theta_counterexample`.

## Formalization Notes

- **Subsection 3.2, Theorem 3.4 (`arXiv:2302.11780v1`, `Manuscript.tex`, line 605)**:
  Theorem 3.4 omits boundedness of the parameter iterates $\{\theta^k\}_{k \ge 0}$ from its
  hypotheses, although line 609 of the proof invokes a *bounded* approximate gradient-like descent
  sequence. `erratum_thm34_unbounded_theta_counterexample` constructs an explicit globally
  real-analytic model satisfying `SatisfiesDnnAssumptions` and `IsDnnAltMinSeq` globally with a
  nonnegative smooth quadratic loss for which `‖θ k‖ → +∞`, `∑ ‖ξ (k + 1) - ξ k‖ = +∞`, and
  `{ξ k}_{k ≥ 0}` fails to converge.
-/

public section

namespace Papers.arxiv_2302_11780

open Filter Matrix Set Topology
open scoped ContDiff InnerProductSpace NNReal Matrix.Norms.Frobenius

/-! ### 1. Local Agreement Invariance of Epigraphical Clarke Regularity -/

section LocalCongr

private lemma nhdsWithin_congr_of_nhds_inter {X : Type*} [TopologicalSpace X] {S₁ S₂ W : Set X}
    {p : X} (hW : W ∈ 𝓝 p) (heq : W ∩ S₁ = W ∩ S₂) : 𝓝[S₁] p = 𝓝[S₂] p := by
  rw [(nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hW)).symm, heq,
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hW)]

private lemma frechetNormalCone_congr_of_nhds_inter {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ W : Set E} {p : E} (hW : W ∈ 𝓝 p) (heq : W ∩ S₁ = W ∩ S₂) :
    VariationalAnalysis.frechetNormalCone S₁ p = VariationalAnalysis.frechetNormalCone S₂ p := by
  have hpW : p ∈ W := mem_of_mem_nhds hW
  have hp_iff : p ∈ S₁ ↔ p ∈ S₂ :=
    ⟨fun h1 ↦ ((Set.ext_iff.mp heq p).mp ⟨hpW, h1⟩).2,
      fun h2 ↦ ((Set.ext_iff.mp heq p).mpr ⟨hpW, h2⟩).2⟩
  ext ξ
  simp only [VariationalAnalysis.mem_frechetNormalCone_iff, hp_iff,
    nhdsWithin_congr_of_nhds_inter hW heq]

private lemma limitingNormalCone_congr_of_nhds_inter {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ W : Set E} {p : E} (hW : W ∈ 𝓝 p) (heq : W ∩ S₁ = W ∩ S₂) :
    VariationalAnalysis.limitingNormalCone S₁ p = VariationalAnalysis.limitingNormalCone S₂ p := by
  obtain ⟨W₀, hW₀_sub, hW₀_open, hpW₀⟩ := mem_nhds_iff.mp hW
  have heq₀ : W₀ ∩ S₁ = W₀ ∩ S₂ := Set.ext fun z ↦
    ⟨fun ⟨hz0, hz1⟩ ↦ ⟨hz0, ((Set.ext_iff.mp heq z).mp ⟨hW₀_sub hz0, hz1⟩).2⟩,
      fun ⟨hz0, hz2⟩ ↦ ⟨hz0, ((Set.ext_iff.mp heq z).mpr ⟨hW₀_sub hz0, hz2⟩).2⟩⟩
  have hsub : ∀ {A B : Set E}, W₀ ∩ A = W₀ ∩ B →
      VariationalAnalysis.limitingNormalCone A p ⊆
        VariationalAnalysis.limitingNormalCone B p := fun hAB ξ hξ ↦ by
    rw [VariationalAnalysis.mem_limitingNormalCone_iff] at hξ ⊢
    obtain ⟨u, η, hmem, hu, hη⟩ := hξ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (hW₀_open.mem_nhds hpW₀))
    exact ⟨fun k ↦ u (k + N), fun k ↦ η (k + N),
      fun k ↦ (frechetNormalCone_congr_of_nhds_inter
        (hW₀_open.mem_nhds (hN (k + N) (Nat.le_add_left N k))) hAB) ▸ hmem (k + N),
      hu.comp (tendsto_add_atTop_nat N), hη.comp (tendsto_add_atTop_nat N)⟩
  exact Subset.antisymm (hsub heq₀) (hsub heq₀.symm)

/-- Epigraphical Clarke regularity is a purely local property: if `f₁ =ᶠ[𝓝 x] f₂` and `f₁` is
epigraphically Clarke regular at `x`, then `f₂` is epigraphically Clarke regular at `x`. -/
theorem IsClarkeRegularFunAt.congr_nhds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → EReal} {x : E} (h : f₁ =ᶠ[𝓝 x] f₂) (hf₁ : IsClarkeRegularFunAt f₁ x) :
    IsClarkeRegularFunAt f₂ x := by
  have hx_eq : f₁ x = f₂ x := h.eq_of_nhds
  rcases isClarkeRegularFunAt_iff.mp hf₁ with ⟨hbot, htop, hnorm⟩
  rcases VariationalAnalysis.isNormallyRegularAt_iff.mp hnorm with ⟨hmem, hcone⟩
  rw [isClarkeRegularFunAt_iff, ← hx_eq, VariationalAnalysis.isNormallyRegularAt_iff]
  let W : Set (E × ℝ) := {y | f₁ y = f₂ y} ×ˢ Set.univ
  have hW : W ∈ 𝓝 (x, (f₁ x).toReal) := prod_mem_nhds h univ_mem
  have hepi_eq : W ∩ VariationalAnalysis.epigraph f₁ = W ∩ VariationalAnalysis.epigraph f₂ := by
    ext ⟨y, r⟩
    simp only [Set.mem_inter_iff, VariationalAnalysis.mem_epigraph_iff, W, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_univ, and_true]
    exact ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, hy ▸ hle⟩, fun ⟨hy, hle⟩ ↦ ⟨hy, hy.symm ▸ hle⟩⟩
  refine ⟨hbot, htop, ?_, ?_⟩
  · rw [VariationalAnalysis.mem_epigraph_iff] at hmem ⊢; rwa [← hx_eq]
  · rw [← limitingNormalCone_congr_of_nhds_inter hW hepi_eq, hcone,
      frechetNormalCone_congr_of_nhds_inter hW hepi_eq]

end LocalCongr

/-! ### 2. Remark 3.2: Local Epigraphical Clarke Regularity of Two-Layer ReLU Networks -/

section ReLULocalRegularity

noncomputable section

/-- Two-layer ReLU parameter space `Θ = W₁ × b₁ × W₂` equipped with the canonical `ℓ₂`/Frobenius
Euclidean product norm so that `InnerProductSpace ℝ` and `FiniteDimensional ℝ` are synthesized
directly. -/
abbrev ReLUTwoLayerParam (m h c : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin h × Fin m) ×
    WithLp 2 (EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin c × Fin h)))

/-- Evaluation map of a two-layer ReLU neural network on `ReLUTwoLayerParam m h c`, bridged
directly to `reluTwoLayerFeature` via `matrixFrobEquiv`. -/
def reluTwoLayerNet {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ : ReLUTwoLayerParam m h c) : Matrix (Fin n) (Fin c) ℝ :=
  reluTwoLayerFeature X ((matrixFrobEquiv (Fin h) (Fin m)).symm θ.fst,
    θ.snd.fst.ofLp, (matrixFrobEquiv (Fin c) (Fin h)).symm θ.snd.snd)

/-- Definitional expansion of `reluTwoLayerNet` in terms of `reluTwoLayerFeature`. -/
theorem reluTwoLayerNet_def {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ : ReLUTwoLayerParam m h c) :
    reluTwoLayerNet X θ = reluTwoLayerFeature X ((matrixFrobEquiv (Fin h) (Fin m)).symm θ.fst,
      θ.snd.fst.ofLp, (matrixFrobEquiv (Fin c) (Fin h)).symm θ.snd.snd) := by
  rfl

/-- Entrywise evaluation of `reluTwoLayerNet`. -/
@[simp, grind =]
theorem reluTwoLayerNet_apply {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ : ReLUTwoLayerParam m h c) (i : Fin n) (k : Fin c) :
    reluTwoLayerNet X θ i k = ∑ l : Fin h,
      relu (∑ j : Fin m, X i j * θ.fst.ofLp (l, j) + θ.snd.fst.ofLp l) *
        θ.snd.snd.ofLp (k, l) := by
  rfl

private def reluW1CoordCLM (m h c : ℕ) (l : Fin h) (j : Fin m) :
    ReLUTwoLayerParam m h c →L[ℝ] ℝ :=
  (EuclideanSpace.proj (l, j)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin h × Fin m))
    (WithLp 2 (EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin c × Fin h))))

private def reluBiasCoordCLM (m h c : ℕ) (l : Fin h) : ReLUTwoLayerParam m h c →L[ℝ] ℝ :=
  (EuclideanSpace.proj l).comp ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin h))
    (EuclideanSpace ℝ (Fin c × Fin h))).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin h × Fin m))
      (WithLp 2 (EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin c × Fin h)))))

private def reluW2CoordCLM (m h c : ℕ) (k : Fin c) (l : Fin h) :
    ReLUTwoLayerParam m h c →L[ℝ] ℝ :=
  (EuclideanSpace.proj (k, l)).comp ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin h))
    (EuclideanSpace ℝ (Fin c × Fin h))).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin h × Fin m))
      (WithLp 2 (EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin c × Fin h)))))

private def reluPreAct {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (l : Fin h)
    (θ : ReLUTwoLayerParam m h c) : ℝ :=
  ∑ j : Fin m, X i j * reluW1CoordCLM m h c l j θ + reluBiasCoordCLM m h c l θ

private lemma contDiff_reluPreAct {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (l : Fin h) : ContDiff ℝ 1 (reluPreAct (c := c) X i l) :=
  (ContDiff.sum fun j _ ↦ contDiff_const.mul (reluW1CoordCLM m h c l j).contDiff).add
    (reluBiasCoordCLM m h c l).contDiff

private def smoothChamberNet {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ_star θ : ReLUTwoLayerParam m h c) : Matrix (Fin n) (Fin c) ℝ :=
  Matrix.of fun i k ↦ ∑ l : Fin h,
    (if 0 < reluPreAct (c := c) X i l θ_star then reluPreAct (c := c) X i l θ else 0) *
      reluW2CoordCLM m h c k l θ

private lemma contDiff_smoothChamberNet {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ_star : ReLUTwoLayerParam m h c) : ContDiff ℝ 1 (smoothChamberNet X θ_star) := by
  let toMat : (Fin n → Fin c → ℝ) →L[ℝ] Matrix (Fin n) (Fin c) ℝ :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_matrix fun i k ↦ (continuous_apply k).comp (continuous_apply i) }
  have hpi : ContDiff ℝ 1
      (fun (θ : ReLUTwoLayerParam m h c) (i : Fin n) (k : Fin c) ↦
        ∑ l : Fin h,
          (if 0 < reluPreAct (c := c) X i l θ_star then reluPreAct (c := c) X i l θ else 0) *
            reluW2CoordCLM m h c k l θ) := by
    refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun k ↦ ContDiff.sum fun l _ ↦ ?_
    by_cases hpos : 0 < reluPreAct (c := c) X i l θ_star
    · simp only [ite_eq_left hpos]
      exact (contDiff_reluPreAct X i l).mul (reluW2CoordCLM m h c k l).contDiff
    · simp only [ite_eq_right hpos, zero_mul]; exact contDiff_const
  exact toMat.contDiff.comp hpi

private lemma isOpen_chamberSet {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ_star : ReLUTwoLayerParam m h c) :
    IsOpen {θ : ReLUTwoLayerParam m h c |
      ∀ (i : Fin n) (l : Fin h),
        0 < reluPreAct (c := c) X i l θ_star * reluPreAct (c := c) X i l θ} := by
  have heq : {θ : ReLUTwoLayerParam m h c | ∀ (i : Fin n) (l : Fin h),
      0 < reluPreAct (c := c) X i l θ_star * reluPreAct (c := c) X i l θ} =
      ⋂ i : Fin n, ⋂ l : Fin h,
        {θ | 0 < reluPreAct (c := c) X i l θ_star * reluPreAct (c := c) X i l θ} := by
    ext θ; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun l ↦
    isOpen_lt continuous_const (continuous_const.mul (contDiff_reluPreAct X i l).continuous)

private lemma reluTwoLayerNet_eq_smoothChamberNet_of_same_sign {n m h c : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) {θ_star θ : ReLUTwoLayerParam m h c}
    (hsign : ∀ (i : Fin n) (l : Fin h),
      0 < reluPreAct (c := c) X i l θ_star * reluPreAct (c := c) X i l θ) :
    reluTwoLayerNet X θ = smoothChamberNet X θ_star θ := by
  ext i k
  simp only [reluTwoLayerNet_apply, smoothChamberNet, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hprod := hsign i l
  change relu (reluPreAct (c := c) X i l θ) * _ = _
  by_cases hpos : 0 < reluPreAct (c := c) X i l θ_star
  · rw [ite_eq_left hpos, relu_of_nonneg (pos_of_mul_pos_right hprod hpos.le).le]; rfl
  · have hstar_neg : reluPreAct (c := c) X i l θ_star < 0 := by
      rcases lt_trichotomy (reluPreAct (c := c) X i l θ_star) 0 with hlt | heq | hgt
      · exact hlt
      · rw [heq, zero_mul] at hprod; exact False.elim (lt_irrefl 0 hprod)
      · exact False.elim (hpos hgt)
    rw [ite_eq_right hpos, relu_of_nonpos (neg_of_mul_pos_right hprod hstar_neg.le).le]; rfl

private lemma isClarkeRegularFunAt_comp_cle {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : B → EReal} (e : A ≃L[ℝ] B) {a : A} :
    IsClarkeRegularFunAt (g ∘ e) a ↔ IsClarkeRegularFunAt g (e a) := by
  let E : (A × ℝ) ≃L[ℝ] (B × ℝ) := e.prodCongr (.refl ℝ ℝ)
  let EL : (A × ℝ) →L[ℝ] (B × ℝ) := E.toContinuousLinearMap
  let EL_inv : (B × ℝ) →L[ℝ] (A × ℝ) := E.symm.toContinuousLinearMap
  have hepi_pre : E ⁻¹' VariationalAnalysis.epigraph g = VariationalAnalysis.epigraph (g ∘ e) := rfl
  have hfrech : ∀ (S : Set (B × ℝ)) (x : A × ℝ) (Φ : (B × ℝ) →L[ℝ] ℝ),
      Φ.comp EL ∈ VariationalAnalysis.frechetNormalCone (E ⁻¹' S) x ↔
        Φ ∈ VariationalAnalysis.frechetNormalCone S (E x) := fun S x Φ ↦ by
    rw [← VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
      ← VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone]
    have hchar : VariationalAnalysis.charIndicator (E ⁻¹' S) =
        VariationalAnalysis.charIndicator S ∘ E := by
      ext z; by_cases hz : E z ∈ S <;>
        simp [VariationalAnalysis.charIndicator_of_mem,
          VariationalAnalysis.charIndicator_of_notMem, hz]
    rw [hchar]
    exact VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv E
  have hlim : ∀ (S : Set (B × ℝ)) (x : A × ℝ) (Φ : (B × ℝ) →L[ℝ] ℝ),
      Φ.comp EL ∈ VariationalAnalysis.limitingNormalCone (E ⁻¹' S) x ↔
        Φ ∈ VariationalAnalysis.limitingNormalCone S (E x) := fun S x Φ ↦ by
    refine ⟨fun ⟨u, η, hmem, hu, hη⟩ ↦ ?_, fun ⟨u, η, hmem, hu, hη⟩ ↦ ?_⟩
    · let preInv := (ContinuousLinearMap.compL ℝ (B × ℝ) (A × ℝ) ℝ).flip EL_inv
      refine ⟨fun k ↦ E (u k), fun k ↦ (η k).comp EL_inv, fun k ↦ (hfrech S (u k) _).mp ?_,
        (E.continuous.tendsto x).comp hu, ?_⟩
      · convert hmem k using 1; apply DFunLike.ext; intro z; simp [EL, EL_inv]
      · have htarget : (Φ.comp EL).comp EL_inv = Φ := by
          apply DFunLike.ext; intro z; simp [EL, EL_inv]
        simpa [preInv, htarget, Function.comp_def] using (preInv.continuous.tendsto _).comp hη
    · let preFwd := (ContinuousLinearMap.compL ℝ (A × ℝ) (B × ℝ) ℝ).flip EL
      refine ⟨fun k ↦ E.symm (u k), fun k ↦ (η k).comp EL,
        fun k ↦ (hfrech S (E.symm (u k)) (η k)).mpr (by simpa using hmem k),
        by simpa [Function.comp_def] using (E.symm.continuous.tendsto (E x)).comp hu,
        by simpa [preFwd, Function.comp_def] using (preFwd.continuous.tendsto Φ).comp hη⟩
  simp only [isClarkeRegularFunAt_iff, Function.comp_apply,
    VariationalAnalysis.isNormallyRegularAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpt : E (a, (g (e a)).toReal) = (e a, (g (e a)).toReal) := rfl
  rw [← hepi_pre, ← hpt]
  refine ⟨fun ⟨hmem, heq⟩ ↦ ⟨hmem, Set.ext fun Φ ↦ by rw [← hlim, ← hfrech, heq]⟩,
    fun ⟨hmem, heq⟩ ↦ ⟨hmem, Set.ext fun Ψ ↦ ?_⟩⟩
  have hΨ : Ψ = (Ψ.comp EL_inv).comp EL := by apply DFunLike.ext; intro z; simp [EL, EL_inv]
  rw [hΨ, hlim, hfrech, heq]

private lemma isClarkeRegularFunAt_dnnPenaltyObj_of_contDiff {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] {n m c : ℕ}
    {ℓ : Matrix (Fin n) (Fin c) ℝ → ℝ} (hℓ : ContDiff ℝ 1 ℓ)
    (X : Matrix (Fin n) (Fin m) ℝ) {F : Θ → Matrix (Fin n) (Fin c) ℝ} (hF : ContDiff ℝ 1 F)
    {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ) (u : WithLp 2 (Θ × Matrix (Fin n) (Fin c) ℝ)) :
    IsClarkeRegularFunAt (fun w ↦ (dnnPenaltyObj (ℓ ∘ F) X F lam mu w : EReal)) u := by
  let H := WithLp 2 (Θ × EuclideanSpace ℝ (Fin n × Fin c))
  let em := matrixFrobEquiv (Fin n) (Fin c)
  let J := (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ Θ) em).toContinuousLinearEquiv
  let g_sm : H → ℝ := fun v ↦ ℓ (F v.fst) + (mu / 2) * ‖em (F v.fst) - v.snd‖ ^ 2
  let g_cv : H → ℝ := fun v ↦ lam * concatNuclearFun X (em.symm v.snd)
  have hF_fst : ContDiff ℝ 1 (fun v : H ↦ F v.fst) :=
    hF.comp (WithLp.fstL 2 ℝ Θ (EuclideanSpace ℝ (Fin n × Fin c))).contDiff
  have hem_cd : ContDiff ℝ 1 (em.toLinearEquiv.toContinuousLinearEquiv :
      Matrix (Fin n) (Fin c) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n × Fin c)) :=
    (em.toLinearEquiv.toContinuousLinearEquiv :
      Matrix (Fin n) (Fin c) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n × Fin c)).contDiff
  have hg_sm_cd : ContDiff ℝ 1 g_sm :=
    (hℓ.comp hF_fst).add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
      ((hem_cd.comp hF_fst).sub (WithLp.sndL 2 ℝ Θ (EuclideanSpace ℝ (Fin n × Fin c))).contDiff)))
  have hg_cv_conv : ConvexOn ℝ Set.univ g_cv :=
    ((convexOn_concatNuclearFun X).comp_affineMap
      (em.symm.toLinearMap.comp
        (WithLp.sndL 2 ℝ Θ (EuclideanSpace ℝ (Fin n × Fin c))).toLinearMap).toAffineMap).smul hlam
  have hg_cv_cont : Continuous g_cv :=
    continuous_const.mul ((continuous_concatNuclearFun X).comp
      (em.symm.continuous.comp (WithLp.sndL 2 ℝ Θ (EuclideanSpace ℝ (Fin n × Fin c))).continuous))
  have hg_sm_lip : VariationalAnalysis.IsLocallyLipschitzAt g_sm (J u) := by
    obtain ⟨K, U, hU, hlip⟩ :=
      (hg_sm_cd.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
    exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨U, hU, hlip⟩⟩
  have hg_cv_lip : VariationalAnalysis.IsLocallyLipschitzAt g_cv (J u) :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      hg_cv_conv hg_cv_cont.continuousAt
  let terms : Fin 2 → H → ℝ := ![g_sm, g_cv]
  have hsum_reg : IsClarkeRegularFunAt (fun v : H ↦ ((∑ i : Fin 2, terms i v : ℝ) : EReal))
      (J u) :=
    isClarkeRegularFunAt_coe_sum Finset.univ
      (fun i _ ↦ by fin_cases i; exacts [hg_sm_lip, hg_cv_lip])
      (fun i _ ↦ by
        fin_cases i
        exacts [isClarkeRegularFunAt_coe_of_contDiffAt hg_sm_cd.contDiffAt,
          isClarkeRegularFunAt_coe_of_convexOn hg_cv_conv (J u)])
  have hpull := (isClarkeRegularFunAt_comp_cle
    (g := fun v : H ↦ ((∑ i : Fin 2, terms i v : ℝ) : EReal)) J (a := u)).mpr hsum_reg
  convert hpull using 1
  ext w
  simp only [Function.comp_apply, Fin.sum_univ_two, terms, Matrix.cons_val_zero,
    Matrix.cons_val_one, g_sm, g_cv, dnnPenaltyObj_def]
  congr 1
  have hfst : (J w).fst = w.fst := rfl
  have hsnd : (J w).snd = em w.snd := rfl
  rw [hfst, hsnd, em.symm_apply_apply, ← map_sub, em.norm_map]
  ring

/-- Local epigraphical Clarke regularity of two-layer ReLU networks: for any data matrix
`X : Matrix (Fin n) (Fin m) ℝ` (including rank-deficient `X` where `concatNuclearFun X` is
nonsmooth), any `C^1` output loss `ℓ`, any `0 ≤ lam` and `mu : ℝ`, any auxiliary matrix `ξ_star`,
and any parameter `θ_star` in the open chamber of non-zero hidden pre-activations
(`∀ i l, ∑ j, X i j * θ_star.fst.ofLp (l, j) + θ_star.snd.fst.ofLp l ≠ 0`), the quadratic-penalty
objective `dnnPenaltyObj (ℓ ∘ reluTwoLayerNet X) X (reluTwoLayerNet X) lam mu` is epigraphically
Clarke regular on an entire neighborhood of `WithLp.toLp 2 (θ_star, ξ_star)`. -/
theorem eventually_isClarkeRegularFunAt_dnnPenaltyObj_reluTwoLayerNet {n m h c : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) {ℓ : Matrix (Fin n) (Fin c) ℝ → ℝ} (hℓ : ContDiff ℝ 1 ℓ)
    {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ) (θ_star : ReLUTwoLayerParam m h c)
    (ξ_star : Matrix (Fin n) (Fin c) ℝ)
    (hpre : ∀ (i : Fin n) (l : Fin h),
      ∑ j : Fin m, X i j * θ_star.fst.ofLp (l, j) + θ_star.snd.fst.ofLp l ≠ 0) :
    ∀ᶠ u in 𝓝 (WithLp.toLp 2 (θ_star, ξ_star)),
      IsClarkeRegularFunAt
        (fun w ↦ (dnnPenaltyObj (ℓ ∘ reluTwoLayerNet X) X (reluTwoLayerNet X) lam mu w : EReal))
        u := by
  let U : Set (WithLp 2 (ReLUTwoLayerParam m h c × Matrix (Fin n) (Fin c) ℝ)) :=
    (WithLp.fstL 2 ℝ (ReLUTwoLayerParam m h c) (Matrix (Fin n) (Fin c) ℝ)) ⁻¹'
      {θ | ∀ (i : Fin n) (l : Fin h),
        0 < reluPreAct (c := c) X i l θ_star * reluPreAct (c := c) X i l θ}
  have hU_open : IsOpen U :=
    (isOpen_chamberSet X θ_star).preimage
      (WithLp.fstL 2 ℝ (ReLUTwoLayerParam m h c) (Matrix (Fin n) (Fin c) ℝ)).continuous
  have hu_mem : WithLp.toLp 2 (θ_star, ξ_star) ∈ U := fun i l ↦ mul_self_pos.mpr (hpre i l)
  filter_upwards [hU_open.mem_nhds hu_mem] with u hu
  refine (isClarkeRegularFunAt_dnnPenaltyObj_of_contDiff hℓ X
    (contDiff_smoothChamberNet X θ_star) hlam mu u).congr_nhds ?_
  filter_upwards [hU_open.mem_nhds hu] with w hw
  have hFw : reluTwoLayerNet X w.fst = smoothChamberNet X θ_star w.fst :=
    reluTwoLayerNet_eq_smoothChamberNet_of_same_sign X hw
  simp only [dnnPenaltyObj_def, Function.comp_apply, hFw]

/-- Specialization of `eventually_isClarkeRegularFunAt_dnnPenaltyObj_reluTwoLayerNet` to the
multi-class cross-entropy loss `crossEntropyMatrixLoss Y` for nonempty output classes. -/
theorem eventually_isClarkeRegularFunAt_dnnPenaltyObj_crossEntropy_reluTwoLayerNet
    {n m h c : ℕ} [NeZero c] (X : Matrix (Fin n) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin c) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ) (θ_star : ReLUTwoLayerParam m h c)
    (ξ_star : Matrix (Fin n) (Fin c) ℝ)
    (hpre : ∀ (i : Fin n) (l : Fin h),
      ∑ j : Fin m, X i j * θ_star.fst.ofLp (l, j) + θ_star.snd.fst.ofLp l ≠ 0) :
    ∀ᶠ u in 𝓝 (WithLp.toLp 2 (θ_star, ξ_star)),
      IsClarkeRegularFunAt
        (fun w ↦ (dnnPenaltyObj (crossEntropyMatrixLoss Y ∘ reluTwoLayerNet X) X
          (reluTwoLayerNet X) lam mu w : EReal)) u :=
  eventually_isClarkeRegularFunAt_dnnPenaltyObj_reluTwoLayerNet X
    ((analyticOnNhd_crossEntropyMatrixLoss Y).contDiff) hlam mu θ_star ξ_star hpre

/-- Concrete `2 × 2` two-layer ReLU cross-entropy nonsmooth regularity witness: on the
rank-deficient data matrix `X = ![![1, 0], ![0, 0]]` with simplex/one-hot target rows
`Y = ![![1, 0], ![0, 1]]`, there exists `(θ_star, ξ_star)` at which `dnnPenaltyObj` is **not**
Fréchet differentiable (due to the nonsmooth coupled nuclear penalty at `ξ_star = 0`), yet
`dnnPenaltyObj` is epigraphically Clarke regular on an entire neighborhood of
`WithLp.toLp 2 (θ_star, ξ_star)`. -/
theorem exists_reluTwoLayerNet_nonsmooth_clarkeRegular_nhds :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := crossEntropyMatrixLoss Y
    (∀ i : Fin 2, Finset.univ.IsSimplexWeightOn (Y i)) ∧
      X.rank < 2 ∧
      ∃ (θ_star : ReLUTwoLayerParam 2 2 2) (ξ_star : Matrix (Fin 2) (Fin 2) ℝ),
        ¬ DifferentiableAt ℝ (dnnPenaltyObj (ℓ ∘ reluTwoLayerNet X) X (reluTwoLayerNet X) 1 1)
            (WithLp.toLp 2 (θ_star, ξ_star)) ∧
          ∀ᶠ u in 𝓝 (WithLp.toLp 2 (θ_star, ξ_star)),
            IsClarkeRegularFunAt
              (fun w ↦ (dnnPenaltyObj (ℓ ∘ reluTwoLayerNet X) X (reluTwoLayerNet X) 1 1 w : EReal))
              u := by
  intro X Y ℓ
  have hY_simplex : ∀ i : Fin 2, Finset.univ.IsSimplexWeightOn (Y i) := fun i ↦ by
    rw [Finset.isSimplexWeightOn_iff]
    fin_cases i <;> exact ⟨fun j _ ↦ by fin_cases j <;> norm_num [Y],
      by norm_num [Y, Fin.sum_univ_two]⟩
  have hX_rank : X.rank < 2 := by
    have hle : X.rank ≤ 1 := by
      let u : Fin 2 → ℝ := ![1, 0]
      have hX_eq : X = Matrix.of (fun i j ↦ u i * u j) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, u]
      rw [hX_eq]; exact Matrix.rank_vecMulVec_le u u
    omega
  let θ_star : ReLUTwoLayerParam 2 2 2 :=
    WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0))
  let ξ_star : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hpre : ∀ (i : Fin 2) (l : Fin 2),
      ∑ j : Fin 2, X i j * θ_star.fst.ofLp (l, j) + θ_star.snd.fst.ofLp l ≠ 0 := fun i l ↦ by
    have h0 : ∀ j : Fin 2, θ_star.fst.ofLp (l, j) = 0 := fun _ ↦ rfl
    have hb : θ_star.snd.fst.ofLp l = 1 := rfl
    simp [h0, hb]
  refine ⟨hY_simplex, hX_rank, θ_star, ξ_star, ?_,
    eventually_isClarkeRegularFunAt_dnnPenaltyObj_crossEntropy_reluTwoLayerNet X Y
      zero_le_one 1 θ_star ξ_star hpre⟩
  intro hdiff
  have hemb_diff : DifferentiableAt ℝ
      (fun ξ : Matrix (Fin 2) (Fin 2) ℝ ↦ WithLp.toLp 2 (θ_star, ξ)) 0 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (ReLUTwoLayerParam 2 2 2) (Matrix (Fin 2) (Fin 2) ℝ)).symm.differentiableAt.comp 0
      ((differentiableAt_const θ_star).prodMk differentiableAt_id)
  have hslice_diff := hdiff.comp 0 hemb_diff
  let em := matrixFrobEquiv (Fin 2) (Fin 2)
  have hem_cd : ContDiff ℝ 1 (em.toLinearEquiv.toContinuousLinearEquiv :
      Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
    (em.toLinearEquiv.toContinuousLinearEquiv :
      Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2)).contDiff
  have hquad_cd : ContDiff ℝ 1 (fun ξ : Matrix (Fin 2) (Fin 2) ℝ ↦
      ℓ (reluTwoLayerNet X θ_star) + (1 / 2 : ℝ) * ‖reluTwoLayerNet X θ_star - ξ‖ ^ 2) := by
    have heq : (fun ξ : Matrix (Fin 2) (Fin 2) ℝ ↦
        ℓ (reluTwoLayerNet X θ_star) + (1 / 2 : ℝ) * ‖reluTwoLayerNet X θ_star - ξ‖ ^ 2) =
        fun ξ ↦ ℓ (reluTwoLayerNet X θ_star) +
          (1 / 2 : ℝ) * ‖em (reluTwoLayerNet X θ_star) - em ξ‖ ^ 2 := by
      ext ξ; rw [← map_sub, em.norm_map]
    rw [heq]
    exact contDiff_const.add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_const.sub hem_cd)))
  have hnuc_diff : DifferentiableAt ℝ (concatNuclearFun (c := Fin 2) X) 0 := by
    have hq_diff := hquad_cd.differentiable one_ne_zero 0
    refine (hslice_diff.sub hq_diff).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.sub_apply, Function.comp_apply]
    rw [dnnPenaltyObj_toLp]
    simp only [Function.comp_apply, one_mul]; ring
  exact not_differentiableAt_concatNuclearFun_zero_of_rank_lt (c := Fin 2) X
    (by simpa using hX_rank) hnuc_diff

end

end ReLULocalRegularity

/-! ### 3. Unbounded-Iterate Counterexample for Theorem 3.4 -/

section UnboundedThetaCounterexample

noncomputable section

private def row1x2CLM : (ℝ × ℝ) →L[ℝ] Matrix (Fin 1) (Fin 2) ℝ where
  toFun p := Matrix.of fun _ j ↦ if j = 0 then p.1 else p.2
  map_add' p q := by ext i j; fin_cases i; fin_cases j <;> simp
  map_smul' r p := by ext i j; fin_cases i; fin_cases j <;> simp [smul_eq_mul]
  cont := continuous_matrix fun _ j ↦ by
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd

private lemma row1x2CLM_eq_of (a b : ℝ) : row1x2CLM (a, b) = Matrix.of ![![a, b]] := by
  ext i j; fin_cases i; fin_cases j <;> rfl

private lemma norm_sq_fin1_fin2 (Z : Matrix (Fin 1) (Fin 2) ℝ) :
    ‖Z‖ ^ 2 = Z 0 0 ^ 2 + Z 0 1 ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq]
  simp only [Matrix.frobeniusBilin_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, sq]

private lemma concatNuclearFun_one_fin1_fin2 (ξ : Matrix (Fin 1) (Fin 2) ℝ) :
    concatNuclearFun (Matrix.of ![![(1 : ℝ)]]) ξ = Real.sqrt (1 + ξ 0 0 ^ 2 + ξ 0 1 ^ 2) := by
  let X₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let a : ℝ := 1 + ξ 0 0 ^ 2 + ξ 0 1 ^ 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hgram : Matrix.fromCols X₁ ξ * (Matrix.fromCols X₁ ξ)ᵀ = Matrix.of ![![a]] := by
    rw [fromCols_mul_transpose]
    ext i j; fin_cases i; fin_cases j
    simp only [X₁, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]
    dsimp [a]; ring
  rw [concatNuclearFun_def, nuclearNorm_eq_trace_psdSqrt_mul_transpose, hgram]
  let S := psdSqrt (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ)
  have hpsd_a : (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![Real.sqrt a]]
    have hBB : B * Bᴴ = Matrix.of ![![a]] := by
      ext i j; fin_cases i; fin_cases j
      simp [B, Matrix.mul_apply, Real.mul_self_sqrt ha_pos.le]
    rw [← hBB]; exact Matrix.posSemidef_self_mul_conjTranspose B
  have hS00_sq : S 0 0 * S 0 0 = a := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using
      congrFun (congrFun (psdSqrt_mul_self hpsd_a) 0) 0
  have hS00 : Real.sqrt a = S 0 0 :=
    (Real.sqrt_eq_iff_mul_self_eq ha_pos.le (posSemidef_psdSqrt _).diag_nonneg).mpr hS00_sq.symm
  simpa [Matrix.trace, Fin.sum_univ_one, S] using hS00.symm

private lemma analyticOnNhd_concatNuclearFun_one_fin1_fin2 :
    AnalyticOnNhd ℝ (concatNuclearFun (c := Fin 2) (Matrix.of ![![(1 : ℝ)]])) Set.univ := by
  let p₀ : Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply 0).comp (continuous_apply 0) }
  let p₁ : Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M 0 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply 1).comp (continuous_apply 0) }
  have hfn : concatNuclearFun (c := Fin 2) (Matrix.of ![![(1 : ℝ)]]) = fun ξ ↦
      Real.exp ((1 / 2 : ℝ) * Real.log (1 + p₀ ξ ^ 2 + p₁ ξ ^ 2)) := by
    ext ξ; rw [concatNuclearFun_one_fin1_fin2, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity), mul_comm]; rfl
  rw [hfn]
  intro ξ _
  have hq : AnalyticAt ℝ (fun W : Matrix (Fin 1) (Fin 2) ℝ ↦ 1 + p₀ W ^ 2 + p₁ W ^ 2) ξ :=
    (analyticAt_const.add ((p₀.analyticAt ξ).pow 2)).add ((p₁.analyticAt ξ).pow 2)
  exact (analyticAt_const.mul (AnalyticAt.comp (g := Real.log)
    (analyticAt_log (by positivity)) hq)).rexp'

private def gammaPlateau (θ : ℝ) : ℝ := θ - Real.sin θ
private def radProfile (t : ℝ) : ℝ := 2 + (Real.sqrt (1 + t ^ 2))⁻¹
private def angProfile (t : ℝ) : ℝ := (1 / 100 : ℝ) * Real.log (1 + t ^ 2)

private def spiralFeature (θ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  row1x2CLM (radProfile (gammaPlateau θ) * Real.cos (angProfile (gammaPlateau θ)),
    radProfile (gammaPlateau θ) * Real.sin (angProfile (gammaPlateau θ)))

private lemma analyticAt_one_add_sq (t : ℝ) :
    AnalyticAt ℝ (fun x : ℝ ↦ 1 + x ^ 2) t :=
  analyticAt_const.add ((ContinuousLinearMap.id ℝ ℝ).analyticAt t |>.pow 2)

private lemma analyticAt_sqrt_one_add_sq (t : ℝ) :
    AnalyticAt ℝ (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) t := by
  have hfn : (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) =
      fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * Real.log (1 + x ^ 2)) := by
    ext x; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]
  rw [hfn]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  exact (analyticAt_const.mul (AnalyticAt.comp (g := Real.log) (f := fun x : ℝ ↦ 1 + x ^ 2)
    (analyticAt_log hpos) (analyticAt_one_add_sq t))).rexp'

private lemma analyticAt_angProfile (t : ℝ) : AnalyticAt ℝ angProfile t :=
  analyticAt_const.mul (AnalyticAt.comp (g := Real.log) (f := fun x : ℝ ↦ 1 + x ^ 2)
    (analyticAt_log (by positivity)) (analyticAt_one_add_sq t))

private lemma analyticOnNhd_spiralFeature : AnalyticOnNhd ℝ spiralFeature Set.univ := fun θ _ ↦ by
  have hγ : AnalyticAt ℝ gammaPlateau θ := analyticAt_id.sub Real.analyticAt_sin
  have hR : AnalyticAt ℝ (radProfile ∘ gammaPlateau) θ :=
    (analyticAt_const.add ((analyticAt_sqrt_one_add_sq (gammaPlateau θ)).inv
      (Real.sqrt_pos.mpr (by positivity)).ne')).comp hγ
  have hΦ : AnalyticAt ℝ (angProfile ∘ gammaPlateau) θ :=
    (analyticAt_angProfile (gammaPlateau θ)).comp hγ
  exact (row1x2CLM.analyticAt _).comp
    ((hR.mul (Real.analyticAt_cos.comp hΦ)).prod (hR.mul (Real.analyticAt_sin.comp hΦ)))

private lemma hasDerivAt_radProfile (t : ℝ) :
    HasDerivAt radProfile (-t / (Real.sqrt (1 + t ^ 2) * (1 + t ^ 2))) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  refine (((hsq.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne').const_add (2 : ℝ)).congr_deriv ?_
  have hsq_rt : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  have hrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hrt_ne, hpos.ne']
  rw [hsq_rt]

private lemma hasDerivAt_angProfile (t : ℝ) :
    HasDerivAt angProfile ((1 / 100 : ℝ) * (2 * t / (1 + t ^ 2))) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ((2 * t) / (1 + t ^ 2)) t :=
    hsq.log hpos.ne'
  refine (hlog.const_mul (1 / 100 : ℝ)).congr_deriv ?_
  ring

private lemma radProfile_bounds (t : ℝ) : 2 < radProfile t ∧ radProfile t ≤ 3 := by
  have hrt_ge : 1 ≤ Real.sqrt (1 + t ^ 2) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg t])
  have hinv_pos : 0 < (Real.sqrt (1 + t ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hinv_le : (Real.sqrt (1 + t ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrt_ge
  exact ⟨by dsimp [radProfile]; linarith, by dsimp [radProfile]; linarith⟩

private lemma lipschitzWith_spiralFeature : LipschitzWith 20 spiralFeature := by
  let g₀ : ℝ → ℝ := fun θ ↦ radProfile (gammaPlateau θ) * Real.cos (angProfile (gammaPlateau θ))
  let g₁ : ℝ → ℝ := fun θ ↦ radProfile (gammaPlateau θ) * Real.sin (angProfile (gammaPlateau θ))
  have hγ_d : ∀ θ : ℝ, HasDerivAt gammaPlateau (1 - Real.cos θ) θ := fun θ ↦
    (hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)
  have hγ_bd : ∀ θ : ℝ, |1 - Real.cos θ| ≤ 2 := fun θ ↦ by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one θ])]; linarith [Real.neg_one_le_cos θ]
  have hR'_bd : ∀ t : ℝ, |-t / (Real.sqrt (1 + t ^ 2) * (1 + t ^ 2))| ≤ 1 := fun t ↦ by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      abs_of_pos (by positivity : 0 < 1 + t ^ 2), div_le_one (by positivity)]
    have h1 : |t| ≤ Real.sqrt (1 + t ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [abs_nonneg t, sq_nonneg t]
  have hΦ'_bd : ∀ t : ℝ, |(1 / 100 : ℝ) * (2 * t / (1 + t ^ 2))| ≤ 1 := fun t ↦ by
    have h2t : |2 * t| ≤ 1 + t ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩
    have hdiv : |2 * t / (1 + t ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2), div_le_one (by positivity)]
      exact h2t
    have hc : |(1 / 100 : ℝ)| = 1 / 100 := by norm_num
    rw [abs_mul, hc]; linarith
  have hg₀_d : ∀ θ : ℝ, HasDerivAt g₀
      ((-gammaPlateau θ / (Real.sqrt (1 + gammaPlateau θ ^ 2) * (1 + gammaPlateau θ ^ 2)) *
          (1 - Real.cos θ)) * Real.cos (angProfile (gammaPlateau θ)) +
        radProfile (gammaPlateau θ) * (-Real.sin (angProfile (gammaPlateau θ)) *
          ((1 / 100 : ℝ) * (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2)) *
            (1 - Real.cos θ)))) θ := fun θ ↦
    ((hasDerivAt_radProfile _).comp θ (hγ_d θ)).mul
      ((Real.hasDerivAt_cos _).comp θ ((hasDerivAt_angProfile _).comp θ (hγ_d θ)))
  have hg₁_d : ∀ θ : ℝ, HasDerivAt g₁
      ((-gammaPlateau θ / (Real.sqrt (1 + gammaPlateau θ ^ 2) * (1 + gammaPlateau θ ^ 2)) *
          (1 - Real.cos θ)) * Real.sin (angProfile (gammaPlateau θ)) +
        radProfile (gammaPlateau θ) * (Real.cos (angProfile (gammaPlateau θ)) *
          ((1 / 100 : ℝ) * (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2)) *
            (1 - Real.cos θ)))) θ := fun θ ↦
    ((hasDerivAt_radProfile _).comp θ (hγ_d θ)).mul
      ((Real.hasDerivAt_sin _).comp θ ((hasDerivAt_angProfile _).comp θ (hγ_d θ)))
  have hg₀_lip : LipschitzWith 8 g₀ := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun θ ↦ (hg₀_d θ).differentiableAt) fun θ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hg₀_d θ).deriv]
    have hR := (radProfile_bounds (gammaPlateau θ)).2
    have hR_pos := (radProfile_bounds (gammaPlateau θ)).1
    have hR_abs : |radProfile (gammaPlateau θ)| ≤ 3 := by rw [abs_of_pos (by linarith)]; exact hR
    have hterm1 : |(-gammaPlateau θ / (Real.sqrt (1 + gammaPlateau θ ^ 2) *
        (1 + gammaPlateau θ ^ 2)) * (1 - Real.cos θ)) *
        Real.cos (angProfile (gammaPlateau θ))| ≤ 2 := by
      rw [abs_mul, abs_mul]
      have h12 : |-gammaPlateau θ / (Real.sqrt (1 + gammaPlateau θ ^ 2) *
          (1 + gammaPlateau θ ^ 2))| * |1 - Real.cos θ| ≤ 2 := by
        nlinarith [hR'_bd (gammaPlateau θ), hγ_bd θ, abs_nonneg (1 - Real.cos θ)]
      nlinarith [Real.abs_cos_le_one (angProfile (gammaPlateau θ)),
        abs_nonneg (Real.cos (angProfile (gammaPlateau θ)))]
    have hterm2 : |radProfile (gammaPlateau θ) * (-Real.sin (angProfile (gammaPlateau θ)) *
        ((1 / 100 : ℝ) * (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2)) *
          (1 - Real.cos θ)))| ≤ 6 := by
      rw [abs_mul, abs_mul, abs_neg, abs_mul]
      have h23 : |(1 / 100 : ℝ) * (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2))| *
          |1 - Real.cos θ| ≤ 2 := by
        nlinarith [hΦ'_bd (gammaPlateau θ), hγ_bd θ, abs_nonneg (1 - Real.cos θ)]
      have h123 : |Real.sin (angProfile (gammaPlateau θ))| *
          (|(1 / 100 : ℝ) * (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2))| *
            |1 - Real.cos θ|) ≤ 2 := by
        nlinarith [Real.abs_sin_le_one (angProfile (gammaPlateau θ)),
          abs_nonneg (Real.sin (angProfile (gammaPlateau θ))),
          mul_nonneg (abs_nonneg ((1 / 100 : ℝ) *
            (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2)))) (abs_nonneg (1 - Real.cos θ))]
      nlinarith [abs_nonneg (radProfile (gammaPlateau θ)),
        mul_nonneg (abs_nonneg (Real.sin (angProfile (gammaPlateau θ))))
          (mul_nonneg (abs_nonneg ((1 / 100 : ℝ) *
            (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2)))) (abs_nonneg (1 - Real.cos θ)))]
    exact (abs_add_le _ _).trans (by push_cast; linarith)
  have hg₁_lip : LipschitzWith 8 g₁ := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun θ ↦ (hg₁_d θ).differentiableAt) fun θ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hg₁_d θ).deriv]
    have hR := (radProfile_bounds (gammaPlateau θ)).2
    have hR_pos := (radProfile_bounds (gammaPlateau θ)).1
    have hR_abs : |radProfile (gammaPlateau θ)| ≤ 3 := by rw [abs_of_pos (by linarith)]; exact hR
    have hterm1 : |(-gammaPlateau θ / (Real.sqrt (1 + gammaPlateau θ ^ 2) *
        (1 + gammaPlateau θ ^ 2)) * (1 - Real.cos θ)) *
        Real.sin (angProfile (gammaPlateau θ))| ≤ 2 := by
      rw [abs_mul, abs_mul]
      have h12 : |-gammaPlateau θ / (Real.sqrt (1 + gammaPlateau θ ^ 2) *
          (1 + gammaPlateau θ ^ 2))| * |1 - Real.cos θ| ≤ 2 := by
        nlinarith [hR'_bd (gammaPlateau θ), hγ_bd θ, abs_nonneg (1 - Real.cos θ)]
      nlinarith [Real.abs_sin_le_one (angProfile (gammaPlateau θ)),
        abs_nonneg (Real.sin (angProfile (gammaPlateau θ)))]
    have hterm2 : |radProfile (gammaPlateau θ) * (Real.cos (angProfile (gammaPlateau θ)) *
        ((1 / 100 : ℝ) * (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2)) *
          (1 - Real.cos θ)))| ≤ 6 := by
      rw [abs_mul, abs_mul, abs_mul]
      have h23 : |(1 / 100 : ℝ) * (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2))| *
          |1 - Real.cos θ| ≤ 2 := by
        nlinarith [hΦ'_bd (gammaPlateau θ), hγ_bd θ, abs_nonneg (1 - Real.cos θ)]
      have h123 : |Real.cos (angProfile (gammaPlateau θ))| *
          (|(1 / 100 : ℝ) * (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2))| *
            |1 - Real.cos θ|) ≤ 2 := by
        nlinarith [Real.abs_cos_le_one (angProfile (gammaPlateau θ)),
          abs_nonneg (Real.cos (angProfile (gammaPlateau θ))),
          mul_nonneg (abs_nonneg ((1 / 100 : ℝ) *
            (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2)))) (abs_nonneg (1 - Real.cos θ))]
      nlinarith [abs_nonneg (radProfile (gammaPlateau θ)),
        mul_nonneg (abs_nonneg (Real.cos (angProfile (gammaPlateau θ))))
          (mul_nonneg (abs_nonneg ((1 / 100 : ℝ) *
            (2 * gammaPlateau θ / (1 + gammaPlateau θ ^ 2)))) (abs_nonneg (1 - Real.cos θ)))]
    exact (abs_add_le _ _).trans (by push_cast; linarith)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h0 : |g₀ x - g₀ y| ≤ 8 * |x - y| := by simpa [Real.dist_eq] using hg₀_lip.dist_le_mul x y
  have h1 : |g₁ x - g₁ y| ≤ 8 * |x - y| := by simpa [Real.dist_eq] using hg₁_lip.dist_le_mul x y
  rw [dist_eq_norm, Real.dist_eq]
  have hsq : ‖spiralFeature x - spiralFeature y‖ ^ 2 ≤ ((20 : ℝ≥0) * |x - y|) ^ 2 := by
    rw [norm_sq_fin1_fin2]
    have he0 : (spiralFeature x - spiralFeature y) 0 0 = g₀ x - g₀ y := rfl
    have he1 : (spiralFeature x - spiralFeature y) 0 1 = g₁ x - g₁ y := rfl
    rw [he0, he1, ← sq_abs (g₀ x - g₀ y), ← sq_abs (g₁ x - g₁ y)]
    push_cast
    nlinarith [abs_nonneg (g₀ x - g₀ y), abs_nonneg (g₁ x - g₁ y), abs_nonneg (x - y)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma gammaPlateau_two_pi_nat (k : ℕ) :
    gammaPlateau (2 * Real.pi * (k : ℝ)) = 2 * Real.pi * (k : ℝ) := by
  dsimp [gammaPlateau]
  have h2 : 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [h2, Real.sin_nat_mul_pi, sub_zero]

private lemma hasDerivAt_spiralFeature_two_pi_nat (k : ℕ) :
    HasDerivAt spiralFeature 0 (2 * Real.pi * (k : ℝ)) := by
  let θ₀ := 2 * Real.pi * (k : ℝ)
  have hcos1 : Real.cos θ₀ = 1 := by
    have h2 : θ₀ = (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    rw [h2, Real.cos_nat_mul_two_pi]
  have hγ0 : HasDerivAt gammaPlateau 0 θ₀ :=
    ((hasDerivAt_id θ₀).sub (Real.hasDerivAt_sin θ₀)).congr_deriv (by rw [hcos1, sub_self])
  have hR0 : HasDerivAt (radProfile ∘ gammaPlateau) 0 θ₀ :=
    ((hasDerivAt_radProfile (gammaPlateau θ₀)).comp θ₀ hγ0).congr_deriv (mul_zero _)
  have hΦ0 : HasDerivAt (angProfile ∘ gammaPlateau) 0 θ₀ :=
    ((hasDerivAt_angProfile (gammaPlateau θ₀)).comp θ₀ hγ0).congr_deriv (mul_zero _)
  have hc0 : HasDerivAt (fun x ↦ Real.cos (angProfile (gammaPlateau x))) 0 θ₀ :=
    ((Real.hasDerivAt_cos _).comp θ₀ hΦ0).congr_deriv (mul_zero _)
  have hs0 : HasDerivAt (fun x ↦ Real.sin (angProfile (gammaPlateau x))) 0 θ₀ :=
    ((Real.hasDerivAt_sin _).comp θ₀ hΦ0).congr_deriv (mul_zero _)
  have h1 : HasDerivAt (fun x ↦ radProfile (gammaPlateau x) *
      Real.cos (angProfile (gammaPlateau x))) 0 θ₀ :=
    (hR0.mul hc0).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ radProfile (gammaPlateau x) *
      Real.sin (angProfile (gammaPlateau x))) 0 θ₀ :=
    (hR0.mul hs0).congr_deriv (by ring)
  have hpair : HasFDerivAt (fun x ↦ (radProfile (gammaPlateau x) *
      Real.cos (angProfile (gammaPlateau x)),
      radProfile (gammaPlateau x) * Real.sin (angProfile (gammaPlateau x))))
      (0 : ℝ →L[ℝ] ℝ × ℝ) θ₀ := by
    have hp := h1.hasFDerivAt.prodMk h2.hasFDerivAt
    refine hp.congr_fderiv ?_
    ext <;> simp
  have hcomp := (row1x2CLM.hasFDerivAt.comp θ₀ hpair).congr_fderiv
    (ContinuousLinearMap.comp_zero _)
  exact hcomp.hasDerivAt

private lemma zero_mem_clarkeSubdiff_dnnThetaSubproblem_two_pi_nat
    (ξ : Matrix (Fin 1) (Fin 2) ℝ) (k : ℕ) :
    (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.clarkeSubdiff
      (dnnThetaSubproblem ((fun Z : Matrix (Fin 1) (Fin 2) ℝ ↦ (1 / 2 : ℝ) * ‖Z‖ ^ 2) ∘
        spiralFeature) spiralFeature 1 ξ) (2 * Real.pi * (k : ℝ)) := by
  let ℓ : Matrix (Fin 1) (Fin 2) ℝ → ℝ := fun Z ↦ (1 / 2 : ℝ) * ‖Z‖ ^ 2
  let em := matrixFrobEquiv (Fin 1) (Fin 2)
  let outer : Matrix (Fin 1) (Fin 2) ℝ → ℝ := fun Z ↦ ℓ Z + (1 / 2 : ℝ) * ‖Z - ξ‖ ^ 2
  have hem_cd : ContDiff ℝ 1 (em.toLinearEquiv.toContinuousLinearEquiv :
      Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1 × Fin 2)) :=
    (em.toLinearEquiv.toContinuousLinearEquiv :
      Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1 × Fin 2)).contDiff
  have houter_cd : ContDiff ℝ 1 outer := by
    have heq : outer = fun Z ↦ (1 / 2 : ℝ) * ‖em Z‖ ^ 2 + (1 / 2 : ℝ) * ‖em Z - em ξ‖ ^ 2 := by
      ext Z; dsimp [outer, ℓ]; rw [← map_sub, em.norm_map, em.norm_map]
    rw [heq]
    exact (contDiff_const.mul ((contDiff_norm_sq ℝ).comp hem_cd)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (hem_cd.sub contDiff_const)))
  let θ₀ := 2 * Real.pi * (k : ℝ)
  have hsub_cd : ContDiff ℝ 1 (outer ∘ spiralFeature) :=
    houter_cd.comp analyticOnNhd_spiralFeature.contDiff
  have hstrict : HasStrictFDerivAt (outer ∘ spiralFeature)
      (fderiv ℝ (outer ∘ spiralFeature) θ₀) θ₀ :=
    hsub_cd.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  have hf_fderiv0 : HasFDerivAt spiralFeature (0 : ℝ →L[ℝ] Matrix (Fin 1) (Fin 2) ℝ) θ₀ :=
    (hasDerivAt_spiralFeature_two_pi_nat k).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.toSpanSingleton_zero ℝ)
  have hcomp0 : HasFDerivAt (outer ∘ spiralFeature) (0 : ℝ →L[ℝ] ℝ) θ₀ :=
    ((houter_cd.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp θ₀
      hf_fderiv0).congr_fderiv (ContinuousLinearMap.comp_zero _)
  have heq_fn : dnnThetaSubproblem (ℓ ∘ spiralFeature) spiralFeature 1 ξ = outer ∘ spiralFeature :=
    rfl
  rw [heq_fn, hstrict.clarkeSubdiff_eq_singleton, hcomp0.fderiv]
  exact Set.mem_singleton _

private lemma radial_dnnXiExactUpdate {R u₀ u₁ : ℝ} (hR : 2 < R) (hu : u₀ ^ 2 + u₁ ^ 2 = 1) :
    ∃ s : ℝ, 1 < s ∧ s < R ∧ s + s / Real.sqrt (1 + s ^ 2) = R ∧
      dnnXiExactUpdate (Matrix.of ![![(1 : ℝ)]]) 1 1 (Matrix.of ![![R * u₀, R * u₁]]) =
        Matrix.of ![![s * u₀, s * u₁]] := by
  let X₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let Z : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![R * u₀, R * u₁]]
  let ψ : ℝ → ℝ := fun r ↦ r + r / Real.sqrt (1 + r ^ 2)
  have hψ_cont : ContinuousOn ψ (Icc 1 R) :=
    continuousOn_id.add (continuousOn_id.div
      (continuous_const.add (continuous_id.pow 2)).sqrt.continuousOn
      fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hψ1 : ψ 1 < R := by
    dsimp [ψ]
    have hrt2 : 1 < Real.sqrt (1 + (1 : ℝ) ^ 2) := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hdiv : 1 / Real.sqrt (1 + (1 : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).mpr hrt2
    linarith
  have hψR : R < ψ R := by
    dsimp [ψ]
    linarith [div_pos (by linarith : 0 < R) (Real.sqrt_pos.mpr (by positivity : 0 < 1 + R ^ 2))]
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ R) hψ_cont
    ⟨hψ1.le, hψR.le⟩
  have hs_gt1 : 1 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by subst h; exact hψ1.ne hs_eq
  have hs_ltR : s < R := lt_of_le_of_ne hs_mem.2 fun h ↦ by subst h; exact hψR.ne hs_eq.symm
  let ξ_s : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![s * u₀, s * u₁]]
  refine ⟨s, hs_gt1, hs_ltR, hs_eq, ?_⟩
  symm
  rw [← isMinOn_dnnXiSubproblem_iff_eq_dnnXiExactUpdate X₁ zero_le_one zero_lt_one Z ξ_s]
  intro ξ _
  let r : ℝ := Real.sqrt (ξ 0 0 ^ 2 + ξ 0 1 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ξ 0 0 ^ 2 + ξ 0 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : u₀ * ξ 0 0 + u₁ * ξ 0 1 ≤ r := by
    by_cases hneg : u₀ * ξ 0 0 + u₁ * ξ 0 1 ≤ 0
    · exact hneg.trans hr_nn
    · push Not at hneg
      refine le_of_sq_le_sq ?_ hr_nn
      have hid : r ^ 2 - (u₀ * ξ 0 0 + u₁ * ξ 0 1) ^ 2 = (u₀ * ξ 0 1 - u₁ * ξ 0 0) ^ 2 := by
        rw [hr_sq]
        calc ξ 0 0 ^ 2 + ξ 0 1 ^ 2 - (u₀ * ξ 0 0 + u₁ * ξ 0 1) ^ 2
            = (u₀ ^ 2 + u₁ ^ 2) * (ξ 0 0 ^ 2 + ξ 0 1 ^ 2) - (u₀ * ξ 0 0 + u₁ * ξ 0 1) ^ 2 := by
                rw [hu, one_mul]
          _ = (u₀ * ξ 0 1 - u₁ * ξ 0 0) ^ 2 := by ring
      nlinarith [sq_nonneg (u₀ * ξ 0 1 - u₁ * ξ 0 0)]
  have hZ_sub_ξ : ‖Z - ξ‖ ^ 2 ≥ (R - r) ^ 2 := by
    rw [norm_sq_fin1_fin2]
    have h00 : (Z - ξ) 0 0 = R * u₀ - ξ 0 0 := rfl
    have h01 : (Z - ξ) 0 1 = R * u₁ - ξ 0 1 := rfl
    rw [h00, h01]
    have hexp : (R * u₀ - ξ 0 0) ^ 2 + (R * u₁ - ξ 0 1) ^ 2 =
        R ^ 2 * (u₀ ^ 2 + u₁ ^ 2) - 2 * R * (u₀ * ξ 0 0 + u₁ * ξ 0 1) +
          (ξ 0 0 ^ 2 + ξ 0 1 ^ 2) := by ring
    rw [hexp, hu, mul_one, ← hr_sq]; nlinarith
  have hZ_sub_ξs : ‖Z - ξ_s‖ ^ 2 = (R - s) ^ 2 := by
    rw [norm_sq_fin1_fin2]
    have h00 : (Z - ξ_s) 0 0 = (R - s) * u₀ := by change R * u₀ - s * u₀ = _; ring
    have h01 : (Z - ξ_s) 0 1 = (R - s) * u₁ := by change R * u₁ - s * u₁ = _; ring
    rw [h00, h01]
    calc ((R - s) * u₀) ^ 2 + ((R - s) * u₁) ^ 2
        = (R - s) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by ring
      _ = (R - s) ^ 2 := by rw [hu, mul_one]
  have hnuc_ξ : concatNuclearFun X₁ ξ = Real.sqrt (1 + r ^ 2) := by
    rw [concatNuclearFun_one_fin1_fin2, add_assoc, ← hr_sq]
  have hnuc_ξs : concatNuclearFun X₁ ξ_s = Real.sqrt (1 + s ^ 2) := by
    rw [concatNuclearFun_one_fin1_fin2, add_assoc]
    have hs_sq_u : ξ_s 0 0 ^ 2 + ξ_s 0 1 ^ 2 = s ^ 2 := by
      change (s * u₀) ^ 2 + (s * u₁) ^ 2 = s ^ 2
      calc (s * u₀) ^ 2 + (s * u₁) ^ 2 = s ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by ring
        _ = s ^ 2 := by rw [hu, mul_one]
    rw [hs_sq_u]
  have h1d : Real.sqrt (1 + s ^ 2) + (1 / 2 : ℝ) * (R - s) ^ 2 ≤
      Real.sqrt (1 + r ^ 2) + (1 / 2 : ℝ) * (R - r) ^ 2 := by
    let U : ℝ := Real.sqrt (1 + s ^ 2)
    let V : ℝ := Real.sqrt (1 + r ^ 2)
    have hU_pos : 0 < U := Real.sqrt_pos.mpr (by positivity)
    have hU_sq : U ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hV_sq : V ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    have hUV : 1 + s * r ≤ U * V := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hU_pos.le (Real.sqrt_nonneg _))
      have hdiff_uv : U ^ 2 * V ^ 2 - (1 + s * r) ^ 2 = (r - s) ^ 2 := by
        rw [hU_sq, hV_sq]; ring
      nlinarith [sq_nonneg (r - s), mul_pow U V 2]
    have hsqrt_sub : (s / U) * (r - s) ≤ V - U := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hU_pos]
      calc s * (r - s) = (1 + s * r) - U ^ 2 := by rw [hU_sq]; ring
        _ ≤ U * V - U ^ 2 := by linarith
        _ = (V - U) * U := by ring
    have hR_eq : R - s = s / U := by
      have h := hs_eq; dsimp [ψ] at h; dsimp [U]; linarith
    have hquad_id : (1 / 2 : ℝ) * (R - r) ^ 2 - (1 / 2 : ℝ) * (R - s) ^ 2 =
        -(s / U) * (r - s) + (1 / 2 : ℝ) * (r - s) ^ 2 := by rw [← hR_eq]; ring
    have hneg_cancel : -(s / U) * (r - s) = -((s / U) * (r - s)) := by ring
    have hsum_ge : 0 ≤ (V - U) + ((1 / 2 : ℝ) * (R - r) ^ 2 - (1 / 2 : ℝ) * (R - s) ^ 2) := by
      rw [hquad_id, hneg_cancel]
      linarith [sq_nonneg (r - s)]
    dsimp [U, V] at hsum_ge; linarith
  change dnnXiSubproblem X₁ 1 1 Z ξ_s ≤ dnnXiSubproblem X₁ 1 1 Z ξ
  rw [dnnXiSubproblem_def, dnnXiSubproblem_def, one_mul, one_mul, hnuc_ξs, hnuc_ξ, hZ_sub_ξs]
  linarith

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h2 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hc := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hc
    linarith [Real.cos_sq_add_sin_sq (x / 2)]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact sq_le_sq.mpr (by simpa using Real.abs_sin_le_abs (x := x / 2))
  linarith

private lemma radProfile_step_dominates_angle (t₁ t₂ : ℝ) (ht₁ : 6 ≤ t₁) (hstep : t₁ < t₂)
    (ht₂ : t₂ ≤ t₁ + 10) :
    2 * (radProfile t₁ - radProfile t₂) ≥ (9 / 2 : ℝ) * (angProfile t₂ - angProfile t₁) ^ 2 := by
  let a : ℝ := 1 + t₁ ^ 2
  let b : ℝ := 1 + t₂ ^ 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hab : a < b := by dsimp [a, b]; nlinarith
  let ra : ℝ := Real.sqrt a
  let rb : ℝ := Real.sqrt b
  have hra_pos : 0 < ra := Real.sqrt_pos.mpr ha_pos
  have hrb_pos : 0 < rb := Real.sqrt_pos.mpr hb_pos
  have hra_sq : ra ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hrb_sq : rb ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hrab : ra < rb := Real.sqrt_lt_sqrt ha_pos.le hab
  have hra_gt6 : 6 < ra := by dsimp [ra, a]; rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hrb_sub_ra : rb - ra ≤ 10 := by
    have hra_ge : t₁ ≤ ra := by
      dsimp [ra, a]; rw [Real.le_sqrt (by linarith) (by positivity)]; nlinarith
    have hrb_ge : t₂ ≤ rb := by
      dsimp [rb, b]; rw [Real.le_sqrt (by linarith) (by positivity)]; nlinarith
    have hprod : (rb - ra) * (t₁ + t₂) ≤ 10 * (t₁ + t₂) := by
      calc (rb - ra) * (t₁ + t₂)
          ≤ (rb - ra) * (ra + rb) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hrab.le)
        _ = rb ^ 2 - ra ^ 2 := by ring
        _ = (t₂ - t₁) * (t₁ + t₂) := by rw [hra_sq, hrb_sq]; dsimp [a, b]; ring
        _ ≤ 10 * (t₁ + t₂) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact le_of_mul_le_mul_right hprod (by linarith)
  have hlog_le : Real.log (rb / ra) ≤ (rb - ra) / ra := by
    have h := Real.log_le_sub_one_of_pos (div_pos hrb_pos hra_pos)
    have heq : rb / ra - 1 = (rb - ra) / ra := by field_simp [hra_pos.ne']
    linarith
  have hang_eq : angProfile t₂ - angProfile t₁ = (1 / 50 : ℝ) * Real.log (rb / ra) := by
    dsimp [angProfile, a, b, ra, rb]
    have hl1 : Real.log (1 + t₁ ^ 2) = 2 * Real.log (Real.sqrt (1 + t₁ ^ 2)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    have hl2 : Real.log (1 + t₂ ^ 2) = 2 * Real.log (Real.sqrt (1 + t₂ ^ 2)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    rw [Real.log_div hrb_pos.ne' hra_pos.ne']; linarith
  have hang_nonneg : 0 ≤ angProfile t₂ - angProfile t₁ := by
    rw [hang_eq]
    exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hra_pos).mpr hrab.le))
  have hang_le : angProfile t₂ - angProfile t₁ ≤ (rb - ra) / (50 * ra) := by
    rw [hang_eq]
    calc (1 / 50 : ℝ) * Real.log (rb / ra) ≤ (1 / 50 : ℝ) * ((rb - ra) / ra) := by linarith
      _ = (rb - ra) / (50 * ra) := by ring
  have hang_sq : (angProfile t₂ - angProfile t₁) ^ 2 ≤ (rb - ra) ^ 2 / (2500 * ra ^ 2) := by
    calc (angProfile t₂ - angProfile t₁) ^ 2
        = (angProfile t₂ - angProfile t₁) * (angProfile t₂ - angProfile t₁) := sq _
      _ ≤ ((rb - ra) / (50 * ra)) * ((rb - ra) / (50 * ra)) :=
          mul_self_le_mul_self hang_nonneg hang_le
      _ = (rb - ra) ^ 2 / (2500 * ra ^ 2) := by ring
  have hrad_eq : radProfile t₁ - radProfile t₂ = (rb - ra) / (ra * rb) := by
    dsimp [radProfile, ra, rb, a, b]
    change 2 + ra⁻¹ - (2 + rb⁻¹) = (rb - ra) / (ra * rb)
    rw [show 2 + ra⁻¹ - (2 + rb⁻¹) = ra⁻¹ - rb⁻¹ by ring]
    field_simp [hra_pos.ne', hrb_pos.ne']
  have hkey : (9 / 2 : ℝ) * ((rb - ra) ^ 2 / (2500 * ra ^ 2)) ≤ 2 * ((rb - ra) / (ra * rb)) := by
    have hrb_le : rb ≤ 3 * ra := by linarith
    have hprod_le : 9 * ((rb - ra) * rb) ≤ 10000 * ra := by
      calc 9 * ((rb - ra) * rb) ≤ 9 * (10 * (3 * ra)) := by nlinarith [sub_pos.mpr hrab, hrb_pos]
        _ ≤ 10000 * ra := by linarith
    have hfrac : (9 * (rb - ra) ^ 2) / (5000 * ra ^ 2) ≤ (2 * (rb - ra)) / (ra * rb) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 9 * (rb - ra) ^ 2 * (ra * rb)
          = (rb - ra) * ra * (9 * ((rb - ra) * rb)) := by ring
        _ ≤ (rb - ra) * ra * (10000 * ra) :=
            mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (sub_nonneg.mpr hrab.le) hra_pos.le)
        _ = 2 * (rb - ra) * (5000 * ra ^ 2) := by ring
    calc (9 / 2 : ℝ) * ((rb - ra) ^ 2 / (2500 * ra ^ 2))
        = (9 * (rb - ra) ^ 2) / (5000 * ra ^ 2) := by ring
      _ ≤ (2 * (rb - ra)) / (ra * rb) := hfrac
      _ = 2 * ((rb - ra) / (ra * rb)) := by ring
  linarith

private lemma angProfile_step_bounds (k : ℕ) (hk : 1 ≤ k) :
    0 < angProfile (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) - angProfile (2 * Real.pi * (k : ℝ)) ∧
      angProfile (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) - angProfile (2 * Real.pi * (k : ℝ)) ≤
        (1 / 25 : ℝ) := by
  let t₁ := 2 * Real.pi * (k : ℝ)
  let t₂ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ)
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have ht₁_pos : 6 < t₁ := by dsimp [t₁]; nlinarith [Real.pi_gt_three]
  have ht₂_eq : t₂ = t₁ + 2 * Real.pi := by dsimp [t₁, t₂]; push_cast; ring
  have ht₁₂ : t₁ < t₂ := by linarith [Real.pi_gt_three]
  have hpos : 0 < angProfile t₂ - angProfile t₁ := by
    dsimp [angProfile]
    linarith [Real.log_lt_log (by positivity) (by nlinarith : 1 + t₁ ^ 2 < 1 + t₂ ^ 2)]
  have hratio : (1 + t₂ ^ 2) / (1 + t₁ ^ 2) ≤ 5 := by
    rw [div_le_iff₀ (by positivity), ht₂_eq]
    nlinarith [Real.pi_lt_four, Real.pi_gt_three]
  have hlog5 : Real.log ((1 + t₂ ^ 2) / (1 + t₁ ^ 2)) ≤ 4 := by
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : 0 < 1 + t₂ ^ 2) (by positivity : 0 < 1 + t₁ ^ 2))
    linarith
  have heq : angProfile t₂ - angProfile t₁ =
      (1 / 100 : ℝ) * Real.log ((1 + t₂ ^ 2) / (1 + t₁ ^ 2)) := by
    dsimp [angProfile]; rw [Real.log_div (by positivity) (by positivity)]; ring
  exact ⟨hpos, by rw [heq]; linarith⟩

private lemma monotone_angProfile_two_pi :
    Monotone (fun k : ℕ ↦ angProfile (2 * Real.pi * (k : ℝ))) := fun a b hab ↦ by
  dsimp [angProfile]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
  have hle : 2 * Real.pi * (a : ℝ) ≤ 2 * Real.pi * (b : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (by linarith [Real.pi_gt_three])
  have hsq : (2 * Real.pi * (a : ℝ)) ^ 2 ≤ (2 * Real.pi * (b : ℝ)) ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (by positivity) hle
  linarith

private lemma tendsto_angProfile_two_pi_atTop :
    Tendsto (fun k : ℕ ↦ angProfile (2 * Real.pi * (k : ℝ))) atTop atTop := by
  have hquad : Tendsto (fun k : ℕ ↦ 1 + (2 * Real.pi * (k : ℝ)) ^ 2) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 1)
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hk_gt : max B 1 < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hk)
    have hk1 : 1 < (k : ℝ) := (le_max_right B 1).trans_lt hk_gt
    have hkB : B < (k : ℝ) := (le_max_left B 1).trans_lt hk_gt
    have h2pi_k : (k : ℝ) ≤ 2 * Real.pi * (k : ℝ) := by nlinarith [Real.pi_gt_three]
    have hsq : (k : ℝ) ≤ (2 * Real.pi * (k : ℝ)) ^ 2 := by nlinarith
    linarith
  exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 100)
    (Real.tendsto_log_atTop.comp hquad)

private lemma exists_gt_and_cos_gt_half (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ (1 / 2 : ℝ) ≤ Real.cos (angProfile (2 * Real.pi * (k : ℝ))) := by
  classical
  let φ : ℕ → ℝ := fun k ↦ angProfile (2 * Real.pi * (k : ℝ))
  let N₀ := max N 1
  obtain ⟨m, hm⟩ := exists_nat_gt (φ N₀ / (2 * Real.pi) + 1)
  let target : ℝ := (m : ℝ) * (2 * Real.pi)
  have hφ_lt : φ N₀ < target := by
    dsimp [target]
    have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    linarith [(div_lt_iff₀ hpi_pos).mp (lt_trans (by linarith) hm)]
  obtain ⟨M, hM⟩ :=
    (tendsto_angProfile_two_pi_atTop.eventually (eventually_ge_atTop target)).exists
  have hex : ∃ j : ℕ, target ≤ φ (N₀ + j) := by
    by_cases hMN : N₀ ≤ M
    · exact ⟨M - N₀, by rw [Nat.add_sub_cancel' hMN]; exact hM⟩
    · exact ⟨0, hM.trans (monotone_angProfile_two_pi (by omega))⟩
  let j₀ := Nat.find hex
  have hj₀_spec : target ≤ φ (N₀ + j₀) := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have hj0 : j₀ = 0 := by omega
    rw [hj0, Nat.add_zero] at hj₀_spec; linarith
  have hj₀_prev : φ (N₀ + (j₀ - 1)) < target := by
    by_contra hge; push Not at hge
    exact Nat.find_min hex (Nat.sub_lt hj₀_pos zero_lt_one) hge
  have hstep_bd : φ (N₀ + j₀) - φ (N₀ + (j₀ - 1)) ≤ 1 / 25 := by
    have heq_idx : N₀ + j₀ = (N₀ + (j₀ - 1)) + 1 := by omega
    rw [heq_idx]; exact (angProfile_step_bounds (N₀ + (j₀ - 1)) (by omega)).2
  let δ := φ (N₀ + j₀) - target
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hj₀_spec
  have hδ_le : δ ≤ Real.pi / 3 := by dsimp [δ]; linarith [Real.pi_gt_three]
  have hcos_eq : Real.cos (φ (N₀ + j₀)) = Real.cos δ := by
    have hsplit : φ (N₀ + j₀) = δ + (m : ℝ) * (2 * Real.pi) := by dsimp [δ, target]; ring
    rw [hsplit, Real.cos_add_nat_mul_two_pi]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos δ := by
    rw [← Real.cos_pi_div_three]
    rcases eq_or_lt_of_le hδ_le with heq | hlt
    · rw [heq]
    · exact (Real.strictAntiOn_cos ⟨hδ_nn, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ hlt).le
  exact ⟨N₀ + j₀, (le_max_left N 1).trans (Nat.le_add_right N₀ j₀), by omega,
    hcos_eq ▸ hcos_ge⟩

private lemma exists_gt_and_cos_lt_neg_half (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ Real.cos (angProfile (2 * Real.pi * (k : ℝ))) ≤ -(1 / 2 : ℝ) := by
  classical
  let φ : ℕ → ℝ := fun k ↦ angProfile (2 * Real.pi * (k : ℝ))
  let N₀ := max N 1
  obtain ⟨m, hm⟩ := exists_nat_gt (φ N₀ / (2 * Real.pi) + 1)
  let target : ℝ := Real.pi + (m : ℝ) * (2 * Real.pi)
  have hφ_lt : φ N₀ < target := by
    dsimp [target]
    have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    linarith [(div_lt_iff₀ hpi_pos).mp (lt_trans (by linarith) hm), Real.pi_gt_three]
  obtain ⟨M, hM⟩ :=
    (tendsto_angProfile_two_pi_atTop.eventually (eventually_ge_atTop target)).exists
  have hex : ∃ j : ℕ, target ≤ φ (N₀ + j) := by
    by_cases hMN : N₀ ≤ M
    · exact ⟨M - N₀, by rw [Nat.add_sub_cancel' hMN]; exact hM⟩
    · exact ⟨0, hM.trans (monotone_angProfile_two_pi (by omega))⟩
  let j₀ := Nat.find hex
  have hj₀_spec : target ≤ φ (N₀ + j₀) := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have hj0 : j₀ = 0 := by omega
    rw [hj0, Nat.add_zero] at hj₀_spec; linarith
  have hj₀_prev : φ (N₀ + (j₀ - 1)) < target := by
    by_contra hge; push Not at hge
    exact Nat.find_min hex (Nat.sub_lt hj₀_pos zero_lt_one) hge
  have hstep_bd : φ (N₀ + j₀) - φ (N₀ + (j₀ - 1)) ≤ 1 / 25 := by
    have heq_idx : N₀ + j₀ = (N₀ + (j₀ - 1)) + 1 := by omega
    rw [heq_idx]; exact (angProfile_step_bounds (N₀ + (j₀ - 1)) (by omega)).2
  let δ := φ (N₀ + j₀) - target
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hj₀_spec
  have hδ_le : δ ≤ Real.pi / 3 := by dsimp [δ]; linarith [Real.pi_gt_three]
  have hcos_eq : Real.cos (φ (N₀ + j₀)) = -Real.cos δ := by
    have hsplit : φ (N₀ + j₀) = (Real.pi + δ) + (m : ℝ) * (2 * Real.pi) := by
      dsimp [δ, target]; ring
    rw [hsplit, Real.cos_add_nat_mul_two_pi, add_comm Real.pi δ, Real.cos_add_pi]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos δ := by
    rw [← Real.cos_pi_div_three]
    rcases eq_or_lt_of_le hδ_le with heq | hlt
    · rw [heq]
    · exact (Real.strictAntiOn_cos ⟨hδ_nn, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ hlt).le
  exact ⟨N₀ + j₀, (le_max_left N 1).trans (Nat.le_add_right N₀ j₀), by omega,
    by rw [hcos_eq]; linarith⟩

/-- Unbounded-parameter counterexample for quadratic-penalty alternating minimization: without
boundedness of the parameter sequence `{θ^k}_{k ≥ 0}`, finite-length convergence of `{ξ^k}_{k ≥ 0}`
fails even when `ℓ` is smooth and nonnegative (`0 ≤ ℓ Z`), all global conditions of
`SatisfiesDnnAssumptions` hold on `Set.univ`, and `(θ, ξ)` is an exact alternating-minimization
sequence (`IsDnnAltMinSeq`): `‖θ k‖ → +∞`, the step-difference series `∑ ‖ξ (k + 1) - ξ k‖`
diverges, and `{ξ k}_{k ≥ 0}` has no limit in `Matrix (Fin 1) (Fin 2) ℝ`. -/
theorem erratum_thm34_unbounded_theta_counterexample :
    ∃ (ℓ : Matrix (Fin 1) (Fin 2) ℝ → ℝ) (X₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (f : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (ρ : ℝ) (θ : ℕ → ℝ)
      (ξ : ℕ → Matrix (Fin 1) (Fin 2) ℝ),
      (∀ Z, 0 ≤ ℓ Z) ∧
      SatisfiesDnnAssumptions ℓ X₁ f 1 1 ρ ∧
      IsDnnAltMinSeq ℓ X₁ f 1 1 θ ξ ∧
      Tendsto (fun k ↦ ‖θ k‖) atTop atTop ∧
      ¬ Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ¬ ∃ ξ_star : Matrix (Fin 1) (Fin 2) ℝ, Tendsto ξ atTop (𝓝 ξ_star) := by
  let ℓ : Matrix (Fin 1) (Fin 2) ℝ → ℝ := fun Z ↦ (1 / 2 : ℝ) * ‖Z‖ ^ 2
  let X₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let f : ℝ → Matrix (Fin 1) (Fin 2) ℝ := spiralFeature
  let θ : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ)
  let ξ : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦
    match k with
    | 0 => 0
    | k + 1 => dnnXiExactUpdate X₁ 1 1 (f (θ (k + 1)))
  have hℓ_an : AnalyticOnNhd ℝ ℓ Set.univ := by
    let p₀ : Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := (continuous_apply 0).comp (continuous_apply 0) }
    let p₁ : Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M 0 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := (continuous_apply 1).comp (continuous_apply 0) }
    have hfn : ℓ = fun Z ↦ (1 / 2 : ℝ) * (p₀ Z ^ 2 + p₁ Z ^ 2) := by
      ext Z; dsimp [ℓ]; rw [norm_sq_fin1_fin2]; rfl
    rw [hfn]; intro Z _
    exact analyticAt_const.mul (((p₀.analyticAt Z).pow 2).add ((p₁.analyticAt Z).pow 2))
  have hass : SatisfiesDnnAssumptions ℓ X₁ f 1 1 20 :=
    satisfiesDnnAssumptions_of_analyticOnNhd hℓ_an analyticOnNhd_concatNuclearFun_one_fin1_fin2
      analyticOnNhd_spiralFeature lipschitzWith_spiralFeature (by norm_num) (by norm_num)
  have hf_θ : ∀ k : ℕ, f (θ k) = Matrix.of
      ![![radProfile (θ k) * Real.cos (angProfile (θ k)),
          radProfile (θ k) * Real.sin (angProfile (θ k))]] := fun k ↦ by
    dsimp [f, spiralFeature, θ]; rw [gammaPlateau_two_pi_nat k, row1x2CLM_eq_of]
  have hf_norm_sq : ∀ k : ℕ, ‖f (θ k)‖ ^ 2 = radProfile (θ k) ^ 2 := fun k ↦ by
    rw [hf_θ k, norm_sq_fin1_fin2]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (radProfile (θ k) * Real.cos (angProfile (θ k))) ^ 2 +
          (radProfile (θ k) * Real.sin (angProfile (θ k))) ^ 2
        = radProfile (θ k) ^ 2 *
            (Real.cos (angProfile (θ k)) ^ 2 + Real.sin (angProfile (θ k)) ^ 2) := by ring
      _ = radProfile (θ k) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hξ_radial : ∀ k : ℕ, ∃ s : ℝ, 1 < s ∧ s < radProfile (θ (k + 1)) ∧
      s + s / Real.sqrt (1 + s ^ 2) = radProfile (θ (k + 1)) ∧
      ξ (k + 1) = Matrix.of ![![s * Real.cos (angProfile (θ (k + 1))),
        s * Real.sin (angProfile (θ (k + 1)))]] := fun k ↦ by
    obtain ⟨s, hs1, hsR, hseq, hupd⟩ :=
      radial_dnnXiExactUpdate (radProfile_bounds (θ (k + 1))).1 (Real.cos_sq_add_sin_sq _)
    refine ⟨s, hs1, hsR, hseq, ?_⟩
    change dnnXiExactUpdate X₁ 1 1 (f (θ (k + 1))) = _
    rw [hf_θ]; exact hupd
  choose s_rad hs_gt1 hs_ltR _ hξ_succ using hξ_radial
  have hseq : IsDnnAltMinSeq ℓ X₁ f 1 1 θ ξ := by
    refine ⟨rfl, fun k ↦ ?_,
      fun k ↦ zero_mem_clarkeSubdiff_dnnThetaSubproblem_two_pi_nat (ξ k) (k + 1),
      fun k ↦ isMinOn_dnnXiExactUpdate X₁ zero_le_one zero_lt_one (f (θ (k + 1)))⟩
    cases k with
    | zero =>
      change dnnThetaSubproblem (ℓ ∘ f) f 1 0 (θ 1) ≤ dnnThetaSubproblem (ℓ ∘ f) f 1 0 (θ 0)
      rw [dnnThetaSubproblem_def, dnnThetaSubproblem_def]
      simp only [Function.comp_apply, ℓ, sub_zero, hf_norm_sq 1, hf_norm_sq 0]
      have hR0 : radProfile (θ 0) = 3 := by dsimp [θ, radProfile]; norm_num
      have hR1_lt : radProfile (θ 1) < 3 := by
        dsimp [θ, radProfile]
        have hgt1 : 1 < Real.sqrt (1 + (2 * Real.pi * 1) ^ 2) := by
          rw [Real.lt_sqrt zero_le_one]; nlinarith [Real.pi_gt_three]
        linarith [inv_lt_one_of_one_lt₀ hgt1]
      nlinarith [(radProfile_bounds (θ 1)).1]
    | succ m =>
      rw [dnnThetaSubproblem_def, dnnThetaSubproblem_def]
      simp only [Function.comp_apply, ℓ]
      let R₁ := radProfile (θ (m + 1))
      let R₂ := radProfile (θ (m + 2))
      let Φ₁ := angProfile (θ (m + 1))
      let Φ₂ := angProfile (θ (m + 2))
      let sm := s_rad m
      have hnorm1 : ‖f (θ (m + 1)) - ξ (m + 1)‖ ^ 2 = (R₁ - sm) ^ 2 := by
        rw [hf_θ (m + 1), hξ_succ m, norm_sq_fin1_fin2]
        have h00 : (Matrix.of ![![R₁ * Real.cos Φ₁, R₁ * Real.sin Φ₁]] -
            Matrix.of ![![sm * Real.cos Φ₁, sm * Real.sin Φ₁]]) 0 0 =
            (R₁ - sm) * Real.cos Φ₁ := by change R₁ * _ - sm * _ = _; ring
        have h01 : (Matrix.of ![![R₁ * Real.cos Φ₁, R₁ * Real.sin Φ₁]] -
            Matrix.of ![![sm * Real.cos Φ₁, sm * Real.sin Φ₁]]) 0 1 =
            (R₁ - sm) * Real.sin Φ₁ := by change R₁ * _ - sm * _ = _; ring
        change (Matrix.of ![![R₁ * Real.cos Φ₁, R₁ * Real.sin Φ₁]] - _) 0 0 ^ 2 +
          (Matrix.of ![![R₁ * Real.cos Φ₁, R₁ * Real.sin Φ₁]] - _) 0 1 ^ 2 = _
        rw [h00, h01]
        calc ((R₁ - sm) * Real.cos Φ₁) ^ 2 + ((R₁ - sm) * Real.sin Φ₁) ^ 2
            = (R₁ - sm) ^ 2 * (Real.cos Φ₁ ^ 2 + Real.sin Φ₁ ^ 2) := by ring
          _ = (R₁ - sm) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hnorm2 : ‖f (θ (m + 2)) - ξ (m + 1)‖ ^ 2 =
          R₂ ^ 2 + sm ^ 2 - 2 * R₂ * sm * Real.cos (Φ₂ - Φ₁) := by
        rw [hf_θ (m + 2), hξ_succ m, norm_sq_fin1_fin2, Real.cos_sub]
        have h00 : (Matrix.of ![![R₂ * Real.cos Φ₂, R₂ * Real.sin Φ₂]] -
            Matrix.of ![![sm * Real.cos Φ₁, sm * Real.sin Φ₁]]) 0 0 =
            R₂ * Real.cos Φ₂ - sm * Real.cos Φ₁ := rfl
        have h01 : (Matrix.of ![![R₂ * Real.cos Φ₂, R₂ * Real.sin Φ₂]] -
            Matrix.of ![![sm * Real.cos Φ₁, sm * Real.sin Φ₁]]) 0 1 =
            R₂ * Real.sin Φ₂ - sm * Real.sin Φ₁ := rfl
        change (Matrix.of ![![R₂ * Real.cos Φ₂, R₂ * Real.sin Φ₂]] - _) 0 0 ^ 2 +
          (Matrix.of ![![R₂ * Real.cos Φ₂, R₂ * Real.sin Φ₂]] - _) 0 1 ^ 2 = _
        rw [h00, h01]
        calc (R₂ * Real.cos Φ₂ - sm * Real.cos Φ₁) ^ 2 +
              (R₂ * Real.sin Φ₂ - sm * Real.sin Φ₁) ^ 2
            = R₂ ^ 2 * (Real.cos Φ₂ ^ 2 + Real.sin Φ₂ ^ 2) +
                sm ^ 2 * (Real.cos Φ₁ ^ 2 + Real.sin Φ₁ ^ 2) -
                2 * R₂ * sm * (Real.cos Φ₂ * Real.cos Φ₁ + Real.sin Φ₂ * Real.sin Φ₁) := by ring
          _ = R₂ ^ 2 + sm ^ 2 -
                2 * R₂ * sm * (Real.cos Φ₂ * Real.cos Φ₁ + Real.sin Φ₂ * Real.sin Φ₁) := by
              rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one]
      rw [hf_norm_sq (m + 2), hf_norm_sq (m + 1), hnorm1, hnorm2]
      have ht₁ : 6 ≤ θ (m + 1) := by
        dsimp [θ]; push_cast; nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) m]
      have hstep : θ (m + 1) < θ (m + 2) := by dsimp [θ]; push_cast; nlinarith [Real.pi_gt_three]
      have ht₂ : θ (m + 2) ≤ θ (m + 1) + 10 := by dsimp [θ]; push_cast; nlinarith [Real.pi_lt_four]
      have hdom := radProfile_step_dominates_angle (θ (m + 1)) (θ (m + 2)) ht₁ hstep ht₂
      have hR₁_gt_R₂ : R₂ < R₁ := by
        have hpos_sq : 0 < (9 / 2 : ℝ) * (Φ₂ - Φ₁) ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_pos (angProfile_step_bounds (m + 1) (by omega)).1)
        dsimp [R₁, R₂, Φ₁, Φ₂] at hpos_sq ⊢; linarith
      have hR₂_bd := radProfile_bounds (θ (m + 2))
      have hsm_lt : sm < R₁ := hs_ltR m
      have hcos_bd : R₂ * sm * (1 - Real.cos (Φ₂ - Φ₁)) ≤ (9 / 2 : ℝ) * (Φ₂ - Φ₁) ^ 2 := by
        have h1 := one_sub_cos_le_half_sq (Φ₂ - Φ₁)
        have hsm_le3 : sm ≤ 3 := hsm_lt.le.trans (radProfile_bounds (θ (m + 1))).2
        have hprod_le9 : R₂ * sm ≤ 9 := by nlinarith [hR₂_bd.1, hR₂_bd.2]
        calc R₂ * sm * (1 - Real.cos (Φ₂ - Φ₁))
            ≤ 9 * ((Φ₂ - Φ₁) ^ 2 / 2) :=
              mul_le_mul hprod_le9 h1 (by linarith [Real.cos_le_one (Φ₂ - Φ₁)]) (by norm_num)
          _ = (9 / 2 : ℝ) * (Φ₂ - Φ₁) ^ 2 := by ring
      have hlhs_ge : (R₁ - R₂) * (R₁ + R₂ - sm) ≥ 2 * (R₁ - R₂) := by
        have hsum_ge2 : 2 ≤ R₁ + R₂ - sm := by linarith [hR₂_bd.1]
        nlinarith
      dsimp [R₁, R₂, Φ₁, Φ₂] at hlhs_ge hcos_bd ⊢; nlinarith
  have hθ_unbdd : Tendsto (fun k ↦ ‖θ k‖) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 0)
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hk_gt : B < (k : ℝ) := (le_max_left B 0).trans_lt (hN.trans_le (Nat.cast_le.mpr hk))
    rw [Real.norm_of_nonneg (by dsimp [θ]; positivity)]
    dsimp [θ]; nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]
  have hstep_lower : ∀ m : ℕ,
      (1 / 2 : ℝ) * (angProfile (θ (m + 2)) - angProfile (θ (m + 1))) ≤
        ‖ξ (m + 2) - ξ (m + 1)‖ := fun m ↦ by
    let s₁ := s_rad m
    let s₂ := s_rad (m + 1)
    let Φ₁ := angProfile (θ (m + 1))
    let Φ₂ := angProfile (θ (m + 2))
    let α := Φ₂ - Φ₁
    have hα_bd := angProfile_step_bounds (m + 1) (by omega)
    have hα_pos : 0 < α := hα_bd.1
    have hα_le : α ≤ 1 / 25 := hα_bd.2
    have hnorm_diff : ‖ξ (m + 2) - ξ (m + 1)‖ ^ 2 =
        s₂ ^ 2 + s₁ ^ 2 - 2 * s₂ * s₁ * Real.cos α := by
      rw [hξ_succ (m + 1), hξ_succ m, norm_sq_fin1_fin2]
      have h00 : (Matrix.of ![![s₂ * Real.cos Φ₂, s₂ * Real.sin Φ₂]] -
          Matrix.of ![![s₁ * Real.cos Φ₁, s₁ * Real.sin Φ₁]]) 0 0 =
          s₂ * Real.cos Φ₂ - s₁ * Real.cos Φ₁ := rfl
      have h01 : (Matrix.of ![![s₂ * Real.cos Φ₂, s₂ * Real.sin Φ₂]] -
          Matrix.of ![![s₁ * Real.cos Φ₁, s₁ * Real.sin Φ₁]]) 0 1 =
          s₂ * Real.sin Φ₂ - s₁ * Real.sin Φ₁ := rfl
      change (Matrix.of ![![s₂ * Real.cos Φ₂, s₂ * Real.sin Φ₂]] - _) 0 0 ^ 2 +
        (Matrix.of ![![s₂ * Real.cos Φ₂, s₂ * Real.sin Φ₂]] - _) 0 1 ^ 2 = _
      rw [h00, h01, show Real.cos α = Real.cos Φ₂ * Real.cos Φ₁ + Real.sin Φ₂ * Real.sin Φ₁ from
        Real.cos_sub Φ₂ Φ₁]
      calc (s₂ * Real.cos Φ₂ - s₁ * Real.cos Φ₁) ^ 2 +
            (s₂ * Real.sin Φ₂ - s₁ * Real.sin Φ₁) ^ 2
          = s₂ ^ 2 * (Real.cos Φ₂ ^ 2 + Real.sin Φ₂ ^ 2) +
              s₁ ^ 2 * (Real.cos Φ₁ ^ 2 + Real.sin Φ₁ ^ 2) -
              2 * s₂ * s₁ * (Real.cos Φ₂ * Real.cos Φ₁ + Real.sin Φ₂ * Real.sin Φ₁) := by ring
        _ = s₂ ^ 2 + s₁ ^ 2 -
              2 * s₂ * s₁ * (Real.cos Φ₂ * Real.cos Φ₁ + Real.sin Φ₂ * Real.sin Φ₁) := by
            rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one]
    have h1_sub_cos : α ^ 2 / 4 ≤ 1 - Real.cos α := by
      have h2 : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
        have hc := Real.cos_two_mul (α / 2)
        rw [show 2 * (α / 2) = α by ring] at hc
        linarith [Real.cos_sq_add_sin_sq (α / 2)]
      have hsin_ge := Real.sin_ge_sub_cube (half_pos hα_pos).le
      have hsq_α : (α / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have hcube_le : (α / 2) ^ 3 / 6 ≤ α / 8 := by
        have h3 : (α / 2) ^ 3 = (α / 2) ^ 2 * (α / 2) := by ring
        rw [h3]; nlinarith
      have hsin_lower : 3 * α / 8 ≤ Real.sin (α / 2) := by linarith
      have hsq_sin : (3 * α / 8) ^ 2 ≤ Real.sin (α / 2) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (by positivity) hsin_lower
      nlinarith
    have hsq_ge : ((1 / 2 : ℝ) * α) ^ 2 ≤ ‖ξ (m + 2) - ξ (m + 1)‖ ^ 2 := by
      rw [hnorm_diff, show s₂ ^ 2 + s₁ ^ 2 - 2 * s₂ * s₁ * Real.cos α =
        (s₂ - s₁) ^ 2 + 2 * s₂ * s₁ * (1 - Real.cos α) by ring]
      have hprod_gt1 : 1 ≤ s₂ * s₁ := by nlinarith [hs_gt1 m, hs_gt1 (m + 1)]
      nlinarith [sq_nonneg (s₂ - s₁), Real.cos_le_one α]
    exact le_of_sq_le_sq hsq_ge (norm_nonneg _)
  have hnot_summable : ¬ Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) := by
    intro hsum
    have hsum_shift : Summable (fun m ↦ ‖ξ (m + 2) - ξ (m + 1)‖) :=
      (summable_nat_add_iff 1).mpr hsum
    have hdiv : ¬ Summable (fun m ↦ ‖ξ (m + 2) - ξ (m + 1)‖) := by
      rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ norm_nonneg _),
        Filter.tendsto_atTop]
      intro B
      have hlim_tele : Tendsto (fun N : ℕ ↦
          (1 / 2 : ℝ) * (angProfile (θ (N + 1)) - angProfile (θ 1))) atTop atTop := by
        have hsub : Tendsto (fun N : ℕ ↦ angProfile (θ (N + 1)) - angProfile (θ 1)) atTop atTop :=
          (tendsto_angProfile_two_pi_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
            tendsto_const_nhds
        exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hsub
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_tele.eventually (eventually_ge_atTop B))
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
      have htele : ∑ m ∈ Finset.range n,
          (1 / 2 : ℝ) * (angProfile (θ (m + 2)) - angProfile (θ (m + 1))) =
          (1 / 2 : ℝ) * (angProfile (θ (n + 1)) - angProfile (θ 1)) := by
        rw [← Finset.mul_sum]; congr 1
        simpa only [Nat.add_assoc] using Finset.sum_range_sub (fun m ↦ angProfile (θ (m + 1))) n
      rw [← htele]; exact Finset.sum_le_sum fun m _ ↦ hstep_lower m
    exact hdiv hsum_shift
  have hnot_conv : ¬ ∃ ξ_star : Matrix (Fin 1) (Fin 2) ℝ, Tendsto ξ atTop (𝓝 ξ_star) := by
    rintro ⟨ξ_star, hlim⟩
    let p₀ : Matrix (Fin 1) (Fin 2) ℝ → ℝ := fun M ↦ M 0 0
    have hp₀_cont : Continuous p₀ := (continuous_apply 0).comp (continuous_apply 0)
    have h00_lim : Tendsto (fun k ↦ ξ k 0 0) atTop (𝓝 (ξ_star 0 0)) :=
      (hp₀_cont.tendsto ξ_star).comp hlim
    by_cases hsign : ξ_star 0 0 ≤ 0
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        (h00_lim.eventually (Iio_mem_nhds (by linarith : ξ_star 0 0 < 1 / 2)))
      obtain ⟨k, hkN, hk1, hcos_ge⟩ := exists_gt_and_cos_gt_half (N + 1)
      have hk_pred : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      have hval : (1 / 2 : ℝ) < ξ k 0 0 := by
        rw [hk_pred, hξ_succ (k - 1), ← hk_pred]
        change (1 / 2 : ℝ) < s_rad (k - 1) * Real.cos (angProfile (θ k))
        nlinarith [hs_gt1 (k - 1)]
      exact lt_irrefl _ (hval.trans (hN k (by omega)))
    · push Not at hsign
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (h00_lim.eventually (Ioi_mem_nhds (by linarith : -(1 / 2 : ℝ) < ξ_star 0 0)))
      obtain ⟨k, hkN, hk1, hcos_le⟩ := exists_gt_and_cos_lt_neg_half (N + 1)
      have hk_pred : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      have hval : ξ k 0 0 < -(1 / 2 : ℝ) := by
        rw [hk_pred, hξ_succ (k - 1), ← hk_pred]
        change s_rad (k - 1) * Real.cos (angProfile (θ k)) < -(1 / 2 : ℝ)
        nlinarith [hs_gt1 (k - 1)]
      exact lt_irrefl _ ((hN k (by omega)).trans hval)
  exact ⟨ℓ, X₁, f, 20, θ, ξ, fun Z ↦ by dsimp [ℓ]; positivity,
    hass, hseq, hθ_unbdd, hnot_summable, hnot_conv⟩

end

end UnboundedThetaCounterexample

end Papers.arxiv_2302_11780
