module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Le Peng, Ju Sun, "Federated
   Learning with Convex Global and Local Constraints", arXiv:2310.10117 (v3),
   https://arxiv.org/abs/2310.10117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10117.ConvexDual

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Lipschitz Continuity of Subproblem Merit Gradients

Adjoint Jacobian local-Lipschitz equivalence, quantitative Lipschitz bounds for the local merit
gradients on convex sets, local Lipschitz continuity of $\nabla P_{i,k}$ on $\mathbb{R}^d$, the
quadratic-constraint counterexample showing failure of global Lipschitz continuity, regularity of
`FiniteSumComposite.ofConstrainedFL`, and compact-set uniform Lipschitz continuity of model
subproblem gradients under standard Lean axioms.

## Main declarations

- `ConstrainedFLProblem.locallyLipschitz_adjoint_fderiv_iff`: equivalence between local Lipschitz
  continuity of `w ↦ (fderiv ℝ (P.c i) w).adjoint` and `fderiv ℝ (P.c i)`.
- `ConstrainedFLProblem.norm_gradient_merit_sub_le_of_bounds`: quantitative Lipschitz modulus bound
  for `gradient (P.merit β wPrev μPrev i)` on any convex set `K`.
- `ConstrainedFLProblem.locallyLipschitz_gradient_merit`: local Lipschitz continuity of
  `gradient (P.merit β wPrev μPrev i)` on `PrimalSpace d`.
- `ConstrainedFLProblem.exists_globallyLipschitz_constraint_not_globallyLipschitz_meritServer`:
  smooth convex instance with globally Lipschitz objective gradients and constraint Jacobians whose
  server merit gradient is not globally Lipschitz.
- `FiniteSumComposite.ofConstrainedFL_isRegular`: regularity of the finite-sum composite problem
  induced by an outer proximal augmented Lagrangian subproblem.
- `FiniteSumComposite.uniformLipOn_grad`: uniform Lipschitz bound across all block gradients
  `gradient (F.P i)` on any compact set `K`.

## Source correspondence

- `main.tex:179, 218`:
  `ConstrainedFLProblem.locallyLipschitz_adjoint_fderiv_iff`.
- `main.tex:325-327, 804-819`:
  `ConstrainedFLProblem.locallyLipschitz_gradient_merit`.
- `main.tex:329-335`:
  `ConstrainedFLProblem.exists_globallyLipschitz_constraint_not_globallyLipschitz_meritServer`.
- `main.tex:336-349`:
  `FiniteSumComposite.ofConstrainedFL_isRegular`.
- `main.tex:810-817, 1086-1096, 1123-1130`:
  `ConstrainedFLProblem.norm_gradient_merit_sub_le_of_bounds`.
- `main.tex:949-959`:
  `FiniteSumComposite.uniformLipOn_grad`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_10117

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ConstrainedFLProblem

section LocalLipschitzMerit

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

private lemma norm_adjoint_apply_le {k : ℕ}
    (T : PrimalSpace d →L[ℝ] EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) : ‖T.adjoint v‖ ≤ ‖T‖ * ‖v‖ := by
  calc ‖T.adjoint v‖ ≤ ‖T.adjoint‖ * ‖v‖ := T.adjoint.le_opNorm v
    _ = ‖T‖ * ‖v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]

private lemma adjoint_sub_adjoint_norm_le {k : ℕ}
    (T₁ T₂ : PrimalSpace d →L[ℝ] EuclideanSpace ℝ (Fin k))
    (v₁ v₂ : EuclideanSpace ℝ (Fin k)) :
    ‖T₁.adjoint v₁ - T₂.adjoint v₂‖ ≤ ‖v₁‖ * ‖T₁ - T₂‖ + ‖T₂‖ * ‖v₁ - v₂‖ := by
  have hsplit : T₁.adjoint v₁ - T₂.adjoint v₂ = (T₁ - T₂).adjoint v₁ + T₂.adjoint (v₁ - v₂) := by
    rw [map_sub ContinuousLinearMap.adjoint, sub_apply, map_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_adjoint_apply_le T₂ (v₁ - v₂)))
  calc ‖(T₁ - T₂).adjoint v₁‖ ≤ ‖T₁ - T₂‖ * ‖v₁‖ := norm_adjoint_apply_le (T₁ - T₂) v₁
    _ = ‖v₁‖ * ‖T₁ - T₂‖ := mul_comm _ _

/-- Equivalence between local Lipschitz continuity of the transposed Jacobian
`w ↦ (fderiv ℝ (P.c i) w).adjoint` and of the Fréchet derivative `fderiv ℝ (P.c i)`. -/
theorem locallyLipschitz_adjoint_fderiv_iff (i : Fin (n + 1)) :
    LocallyLipschitz (fun w ↦ (fderiv ℝ (P.c i) w).adjoint) ↔
      LocallyLipschitz (fderiv ℝ (P.c i)) := by
  simp only [LocallyLipschitz, LipschitzOnWith, ContinuousLinearMap.adjoint.isometry.edist_eq]

/-- Quantitative Lipschitz bound on `gradient (P.merit β wPrev μPrev i)` over any convex set `K`
given uniform Lipschitz and norm bounds on `gradient (P.f j)`, `P.c i`, and `fderiv ℝ (P.c i)`. -/
theorem norm_gradient_merit_sub_le_of_bounds {K : Set (PrimalSpace d)} (hK : Convex ℝ K)
    (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    {Lf Lc Uc Udc : ℝ} (hLf : 0 ≤ Lf)
    (hLip_f : ∀ j : Fin n, ∀ u ∈ K, ∀ v ∈ K,
      ‖gradient (P.f j) u - gradient (P.f j) v‖ ≤ Lf * ‖u - v‖)
    (hLip_c : ∀ i : Fin (n + 1), ∀ u ∈ K, ∀ v ∈ K,
      ‖fderiv ℝ (P.c i) u - fderiv ℝ (P.c i) v‖ ≤ Lc * ‖u - v‖)
    (hBdd_c : ∀ i : Fin (n + 1), ∀ w ∈ K, ‖P.c i w‖ ≤ Uc)
    (hBdd_dc : ∀ i : Fin (n + 1), ∀ w ∈ K, ‖fderiv ℝ (P.c i) w‖ ≤ Udc)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m)
    (i : Fin (n + 1)) {u v : PrimalSpace d} (hu : u ∈ K) (hv : v ∈ K) :
    ‖gradient (P.merit β wPrev μPrev i) u - gradient (P.merit β wPrev μPrev i) v‖ ≤
      (Lf + (‖μPrev‖ + β * Uc) * Lc + β * Udc ^ 2 + 1 / ((n + 1 : ℝ) * β)) * ‖u - v‖ := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  have hpos_uv : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
  have hUc_nn : 0 ≤ Uc := (norm_nonneg _).trans (hBdd_c i u hu)
  have hUdc_nn : 0 ≤ Udc := (norm_nonneg _).trans (hBdd_dc i v hv)
  have hLc_nn : 0 ≤ Lc := by
    have h0 : 0 ≤ Lc * ‖u - v‖ := (norm_nonneg _).trans (hLip_c i u hu v hv)
    nlinarith
  have hpen_lip : ∀ k : Fin (n + 1),
      ‖(fderiv ℝ (P.c k) u).adjoint (posPart (μPrev k + β • P.c k u)) -
        (fderiv ℝ (P.c k) v).adjoint (posPart (μPrev k + β • P.c k v))‖ ≤
        ((‖μPrev‖ + β * Uc) * Lc + β * Udc ^ 2) * ‖u - v‖ := fun k ↦ by
    have hnorm_u : ‖P.c k u‖ ≤ Uc := hBdd_c k u hu
    have hnorm_dv : ‖fderiv ℝ (P.c k) v‖ ≤ Udc := hBdd_dc k v hv
    have hμk : ‖μPrev k‖ ≤ ‖μPrev‖ := PiLp.norm_apply_le μPrev k
    have hpos_u : ‖posPart (μPrev k + β • P.c k u)‖ ≤ ‖μPrev‖ + β * Uc := by
      calc ‖posPart (μPrev k + β • P.c k u)‖
          ≤ ‖μPrev k + β • P.c k u‖ := norm_posPart_le _
        _ ≤ ‖μPrev k‖ + ‖β • P.c k u‖ := norm_add_le _ _
        _ = ‖μPrev k‖ + β * ‖P.c k u‖ := by rw [norm_smul, Real.norm_of_nonneg hβ.le]
        _ ≤ ‖μPrev‖ + β * Uc := add_le_add hμk (mul_le_mul_of_nonneg_left hnorm_u hβ.le)
    have hpos_diff : ‖posPart (μPrev k + β • P.c k u) - posPart (μPrev k + β • P.c k v)‖ ≤
        β * Udc * ‖u - v‖ := by
      have h1 := norm_posPart_sub_le (μPrev k + β • P.c k u) (μPrev k + β • P.c k v)
      rw [show (μPrev k + β • P.c k u) - (μPrev k + β • P.c k v) = β • (P.c k u - P.c k v) by
        rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg hβ.le] at h1
      have hmv := hK.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ P.differentiable_c hP k z)
        (fun z hz ↦ hBdd_dc k z hz) hv hu
      have hcu : ‖P.c k u - P.c k v‖ ≤ Udc * ‖u - v‖ := by
        simpa only [norm_sub_rev] using hmv
      calc ‖posPart (μPrev k + β • P.c k u) - posPart (μPrev k + β • P.c k v)‖
          ≤ β * ‖P.c k u - P.c k v‖ := h1
        _ ≤ β * (Udc * ‖u - v‖) := mul_le_mul_of_nonneg_left hcu hβ.le
        _ = β * Udc * ‖u - v‖ := by ring
    have hdf_lip : ‖fderiv ℝ (P.c k) u - fderiv ℝ (P.c k) v‖ ≤ Lc * ‖u - v‖ :=
      hLip_c k u hu v hv
    have hadj := adjoint_sub_adjoint_norm_le (fderiv ℝ (P.c k) u) (fderiv ℝ (P.c k) v)
      (posPart (μPrev k + β • P.c k u)) (posPart (μPrev k + β • P.c k v))
    have hterm1 : ‖posPart (μPrev k + β • P.c k u)‖ * ‖fderiv ℝ (P.c k) u - fderiv ℝ (P.c k) v‖ ≤
        (‖μPrev‖ + β * Uc) * (Lc * ‖u - v‖) :=
      mul_le_mul hpos_u hdf_lip (norm_nonneg _) (by positivity)
    have hterm2 : ‖fderiv ℝ (P.c k) v‖ *
        ‖posPart (μPrev k + β • P.c k u) - posPart (μPrev k + β • P.c k v)‖ ≤
        Udc * (β * Udc * ‖u - v‖) :=
      mul_le_mul hnorm_dv hpos_diff (norm_nonneg _) hUdc_nn
    linarith
  have hq : ‖(1 / ((n + 1 : ℝ) * β)) • (u - v)‖ = (1 / ((n + 1 : ℝ) * β)) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine Fin.cases ?_ ?_ i
  · rw [P.gradient_merit_zero hP hβ, P.gradient_merit_zero hP hβ]
    have hdiff : ((fderiv ℝ (P.c 0) u).adjoint (posPart (μPrev 0 + β • P.c 0 u)) +
          (1 / ((n + 1 : ℝ) * β)) • (u - wPrev)) -
        ((fderiv ℝ (P.c 0) v).adjoint (posPart (μPrev 0 + β • P.c 0 v)) +
          (1 / ((n + 1 : ℝ) * β)) • (v - wPrev)) =
        ((fderiv ℝ (P.c 0) u).adjoint (posPart (μPrev 0 + β • P.c 0 u)) -
          (fderiv ℝ (P.c 0) v).adjoint (posPart (μPrev 0 + β • P.c 0 v))) +
          (1 / ((n + 1 : ℝ) * β)) • (u - v) := by
      rw [smul_sub, smul_sub, smul_sub]; abel
    rw [hdiff]
    have hnorm := (norm_add_le _ _).trans (add_le_add (hpen_lip 0) hq.le)
    have hle0 : 0 ≤ Lf * ‖u - v‖ := mul_nonneg hLf hpos_uv.le
    linarith
  · intro j
    rw [P.gradient_merit_succ hP hβ, P.gradient_merit_succ hP hβ]
    have hdiff : (gradient (P.f j) u +
          (fderiv ℝ (P.c j.succ) u).adjoint (posPart (μPrev j.succ + β • P.c j.succ u)) +
          (1 / ((n + 1 : ℝ) * β)) • (u - wPrev)) -
        (gradient (P.f j) v +
          (fderiv ℝ (P.c j.succ) v).adjoint (posPart (μPrev j.succ + β • P.c j.succ v)) +
          (1 / ((n + 1 : ℝ) * β)) • (v - wPrev)) =
        (gradient (P.f j) u - gradient (P.f j) v) +
        ((fderiv ℝ (P.c j.succ) u).adjoint (posPart (μPrev j.succ + β • P.c j.succ u)) -
          (fderiv ℝ (P.c j.succ) v).adjoint (posPart (μPrev j.succ + β • P.c j.succ v))) +
        (1 / ((n + 1 : ℝ) * β)) • (u - v) := by
      rw [smul_sub, smul_sub, smul_sub]; abel
    rw [hdiff]
    have hf_j := hLip_f j u hu v hv
    have hnorm := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hf_j (hpen_lip j.succ))) hq.le)
    linarith

/-- Under standing convexity and locally Lipschitz objective gradients and constraint Jacobians,
each local merit gradient `gradient (P.merit β wPrev μPrev i)` (`0 ≤ i ≤ n`, `0 < β`) is locally
Lipschitz continuous on `PrimalSpace d`. -/
theorem locallyLipschitz_gradient_merit (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) (i : Fin (n + 1)) :
    LocallyLipschitz (gradient (P.merit β wPrev μPrev i)) := by
  classical
  obtain ⟨hLip_f_all, hLip_c_all⟩ := P.hasLocallyLipschitzGrads_iff.mp hLip
  intro x₀
  obtain ⟨K, hK_conv, hK_comp, hx₀_nhd, hx₀_mem⟩ :
      ∃ K : Set (PrimalSpace d), Convex ℝ K ∧ IsCompact K ∧ K ∈ 𝓝 x₀ ∧ x₀ ∈ K :=
    ⟨Metric.closedBall x₀ 1, convex_closedBall x₀ 1, isCompact_closedBall x₀ 1,
      Metric.closedBall_mem_nhds x₀ one_pos, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨Lf, hLf_nn, hLf⟩ : ∃ Lf ≥ 0, ∀ j : Fin n, ∀ u ∈ K, ∀ v ∈ K,
      ‖gradient (P.f j) u - gradient (P.f j) v‖ ≤ Lf * ‖u - v‖ := by
    choose M _ hM using fun j ↦
      exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact (hLip_f_all j) hK_comp
    refine ⟨∑ j, (M j : ℝ), Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _, fun j u hu v hv ↦ ?_⟩
    have hj := (hM j).dist_le_mul u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)) (norm_nonneg _))
  obtain ⟨Lc, hLc_nn, hLc⟩ : ∃ Lc ≥ 0, ∀ k : Fin (n + 1), ∀ u ∈ K, ∀ v ∈ K,
      ‖fderiv ℝ (P.c k) u - fderiv ℝ (P.c k) v‖ ≤ Lc * ‖u - v‖ := by
    choose M _ hM using fun k ↦
      exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact (hLip_c_all k) hK_comp
    refine ⟨∑ k, (M k : ℝ), Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _, fun k u hu v hv ↦ ?_⟩
    have hk := (hM k).dist_le_mul u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ k)) (norm_nonneg _))
  obtain ⟨Uc, hUc_nn, hUc⟩ : ∃ Uc ≥ 0, ∀ k : Fin (n + 1), ∀ w ∈ K, ‖P.c k w‖ ≤ Uc := by
    choose U hU using fun k ↦
      hK_comp.bddAbove_image (P.differentiable_c hP k).continuous.norm.continuousOn
    refine ⟨Finset.univ.sup' Finset.univ_nonempty U,
      ((norm_nonneg _).trans (hU 0 (mem_image_of_mem _ hx₀_mem))).trans
        (Finset.le_sup' U (Finset.mem_univ 0)),
      fun k w hw ↦ (hU k (mem_image_of_mem _ hw)).trans (Finset.le_sup' U (Finset.mem_univ k))⟩
  obtain ⟨Udc, hUdc⟩ : ∃ Udc : ℝ, ∀ k : Fin (n + 1), ∀ w ∈ K, ‖fderiv ℝ (P.c k) w‖ ≤ Udc := by
    choose U hU using fun k ↦
      hK_comp.bddAbove_image (hLip_c_all k).continuous.norm.continuousOn
    exact ⟨Finset.univ.sup' Finset.univ_nonempty U,
      fun k w hw ↦ (hU k (mem_image_of_mem _ hw)).trans (Finset.le_sup' U (Finset.mem_univ k))⟩
  obtain ⟨L_merit, hL_eq⟩ : ∃ L_merit : ℝ≥0,
      (L_merit : ℝ) = Lf + (‖μPrev‖ + β * Uc) * Lc + β * Udc ^ 2 + 1 / ((n + 1 : ℝ) * β) :=
    ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨L_merit, K, hx₀_nhd, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hL_eq]
  exact P.norm_gradient_merit_sub_le_of_bounds hK_conv hP hβ hLf_nn hLf hLc hUc hUdc
    wPrev μPrev i hu hv

/-- Even when all objective gradients `gradient (P.f j)` and constraint Jacobians `fderiv ℝ (P.c i)`
are globally Lipschitz on `PrimalSpace d` (`d > 0`), the server merit gradient
`gradient (P.meritServer β wPrev μPrev0)` for the convex quadratic constraint
`c_0(w) = ‖w‖^2 - 1` fails to be globally Lipschitz for any `0 < β`, `wPrev`, and `μPrev0`. -/
theorem exists_globallyLipschitz_constraint_not_globallyLipschitz_meritServer
    {d n : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (wPrev : PrimalSpace d)
    (μPrev0 : EuclideanSpace ℝ (Fin 1)) :
    ∃ P : ConstrainedFLProblem d n (fun _ ↦ 1),
      P.SatisfiesStandingConvex ∧
      (∀ j : Fin n, ∃ Lf : ℝ≥0, LipschitzWith Lf (gradient (P.f j))) ∧
      (∀ i : Fin (n + 1), ∃ Lc : ℝ≥0, LipschitzWith Lc (fderiv ℝ (P.c i))) ∧
      ¬ ∃ L : ℝ≥0, LipschitzWith L (gradient (P.meritServer β wPrev μPrev0)) := by
  let P : ConstrainedFLProblem d n (fun _ ↦ 1) :=
    { f := fun _ _ ↦ 0
      c := Fin.cases (fun w ↦ WithLp.toLp 2 (fun _ ↦ ‖w‖ ^ 2 - 1)) (fun _ _ ↦ 0)
      h := fun _ ↦ 0 }
  have hP_conv : P.SatisfiesStandingConvex := by
    rw [P.satisfiesStandingConvex_iff]
    refine ⟨fun _ ↦ ⟨convexOn_const 0 convex_univ, contDiff_const⟩, ?_,
      ⟨fun _ ↦ by simp [P], ⟨0, by simp [P]⟩⟩, continuous_const.lowerSemicontinuous, ?_⟩
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine ⟨?_, ?_⟩
        · have hfn : (fun w : PrimalSpace d ↦ (P.c 0 w).ofLp j) = fun w ↦ ‖w‖ ^ 2 - 1 := rfl
          rw [hfn]
          have hweak : PaperLib.Optimization.IsWeaklyConvexOn 0
              (fun _ : PrimalSpace d ↦ (-1 : ℝ)) Set.univ :=
            PaperLib.Optimization.isWeaklyConvexOn_of_convexOn
              (convexOn_const (-1 : ℝ) convex_univ)
          exact (hweak.convexOn_add_mul_norm_sub_sq (μ := 1) (by norm_num)
            (0 : PrimalSpace d)).congr fun w _ ↦ by simp [sub_eq_add_neg, add_comm]
        · have hfn : (fun w : PrimalSpace d ↦ (P.c 0 w).ofLp j) = fun w ↦ ‖w‖ ^ 2 - 1 := rfl
          rw [hfn]
          have hsq : ContDiff ℝ 1 (fun w : PrimalSpace d ↦ ‖w‖ ^ 2) := by
            have hid : ContDiff ℝ 1 (id : PrimalSpace d → PrimalSpace d) := contDiff_id
            simpa [real_inner_self_eq_norm_sq] using hid.inner ℝ hid
          exact hsq.sub contDiff_const
      · intro k
        have hfn : (fun w : PrimalSpace d ↦ (P.c k.succ w).ofLp j) = fun _ ↦ 0 := rfl
        rw [hfn]
        exact ⟨convexOn_const 0 convex_univ, contDiff_const⟩
    · intro p hp q hq a b ha hb hab
      rw [Set.mem_ofPred] at hp hq ⊢
      change (0 : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
      change (0 : EReal) ≤ (p.2 : EReal) at hp
      change (0 : EReal) ≤ (q.2 : EReal) at hq
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
      nlinarith
  have hgrad_c0 : ∀ w : PrimalSpace d,
      fderiv ℝ (P.c 0) w = ContinuousLinearMap.smulRight (innerSL ℝ ((2 : ℝ) • w))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := fun w ↦ by
    have hfd_norm : HasFDerivAt (fun z : PrimalSpace d ↦ ‖z‖ ^ 2 - 1)
        (innerSL ℝ ((2 : ℝ) • w)) w := by
      have h2 :=
        (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := PrimalSpace d) w).const_mul 2
      dsimp only [id_eq] at h2
      have hfn : (fun z : PrimalSpace d ↦ 2 * (‖z‖ ^ 2 / 2)) = fun z ↦ ‖z‖ ^ 2 :=
        funext fun z ↦ by ring
      have hlin : (2 : ℝ) • innerSL ℝ w = innerSL ℝ ((2 : ℝ) • w) := by ext v; simp
      rw [hfn, hlin] at h2
      exact h2.sub_const 1
    let e1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hfn : P.c 0 = fun z ↦ (‖z‖ ^ 2 - 1) • e1 := by
      ext z _; simp [P, e1]
    rw [hfn]
    exact (hfd_norm.smul_const e1).fderiv
  have hLip_f : ∀ j : Fin n, ∃ Lf : ℝ≥0, LipschitzWith Lf (gradient (P.f j)) := fun j ↦ by
    refine ⟨0, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    have hfn : P.f j = fun _ ↦ 0 := rfl
    simp [hfn]
  have hLip_c : ∀ i : Fin (n + 1), ∃ Lc : ℝ≥0, LipschitzWith Lc (fderiv ℝ (P.c i)) := fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · refine ⟨2, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm, hgrad_c0 u, hgrad_c0 v]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have h1norm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))]
      rw [h1norm, mul_one, ← inner_sub_left, ← smul_sub]
      calc |⟪(2 : ℝ) • (u - v), x⟫_ℝ| ≤ ‖(2 : ℝ) • (u - v)‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = ((2 : ℝ) * ‖u - v‖) * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        _ = 2 * ‖u - v‖ * ‖x‖ := by ring
    · intro k
      refine ⟨0, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
      have hfn : P.c k.succ = fun _ ↦ 0 := rfl
      simp [hfn]
  refine ⟨P, hP_conv, hLip_f, hLip_c, ?_⟩
  rintro ⟨L, hL⟩
  let j0 : Fin d := ⟨0, hd⟩
  let e : PrimalSpace d := EuclideanSpace.single j0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let c0_mu : ℝ := μPrev0.ofLp 0
  let α : ℝ := 1 / ((n + 1 : ℝ) * β)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hgrad_eval : ∀ w : PrimalSpace d,
      gradient (P.meritServer β wPrev μPrev0) w =
        (2 * max (c0_mu + β * (‖w‖ ^ 2 - 1)) 0 + α) • w - α • wPrev := fun w ↦ by
    rw [(P.hasGradientAt_meritServer hP_conv hβ wPrev μPrev0 w).gradient]
    have hadj : (fderiv ℝ (P.c 0) w).adjoint (posPart (μPrev0 + β • P.c 0 w)) =
        (2 * max (c0_mu + β * (‖w‖ ^ 2 - 1)) 0) • w := by
      apply ext_inner_right ℝ
      intro x
      rw [ContinuousLinearMap.adjoint_inner_left, hgrad_c0 w,
        ContinuousLinearMap.smulRight_apply, PiLp.inner_apply (posPart _)]
      simp only [Fin.sum_univ_one, innerSL_apply_apply, PiLp.smul_apply, posPart_apply,
        PiLp.add_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, real_inner_smul_left]
      have hc0 : (P.c 0 w).ofLp 0 = ‖w‖ ^ 2 - 1 := rfl
      rw [hc0]; dsimp [c0_mu]; ring
    rw [hadj]
    dsimp [α]
    rw [smul_sub, add_smul]
    abel
  let g0 : PrimalSpace d := gradient (P.meritServer β wPrev μPrev0) 0
  let M : ℝ := ‖α • wPrev + g0‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  let t : ℝ := max 2 (max ((|c0_mu| + β) / β + 1) (((L : ℝ) + M + 1) / β + 1))
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_mu : (|c0_mu| + β) / β + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_L : ((L : ℝ) + M + 1) / β + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have ht_pos : 0 < t := by linarith
  have hmu_bound : |c0_mu| + β ≤ β * t := by
    have := mul_le_mul_of_nonneg_left ht_mu hβ.le
    field_simp [hβ.ne'] at this
    linarith
  have hL_bound : (L : ℝ) + M + 1 ≤ β * t := by
    have := mul_le_mul_of_nonneg_left ht_L hβ.le
    field_simp [hβ.ne'] at this
    linarith
  have habs_mu : -|c0_mu| ≤ c0_mu := neg_abs_le c0_mu
  have h2t_sq : 2 * t ≤ t ^ 2 := by nlinarith [ht2]
  have hbt2_step : 2 * (β * t) ≤ β * t ^ 2 :=
    calc 2 * (β * t) = β * (2 * t) := by ring
      _ ≤ β * t ^ 2 := mul_le_mul_of_nonneg_left h2t_sq hβ.le
  have harg_ge : (β / 2) * t ^ 2 ≤ c0_mu + β * (t ^ 2 - 1) := by
    have hexp : c0_mu + β * (t ^ 2 - 1) - (β / 2) * t ^ 2 =
        c0_mu - β + (1 / 2) * (β * t ^ 2) := by ring
    linarith [habs_mu, hmu_bound, hbt2_step, hexp]
  have harg_nn : 0 ≤ c0_mu + β * (t ^ 2 - 1) := by
    have : 0 ≤ (β / 2) * t ^ 2 := by positivity
    linarith
  let coeff : ℝ := 2 * (c0_mu + β * (t ^ 2 - 1)) + α
  have hcoeff_ge : β * t ^ 2 ≤ coeff := by
    have hexp : 2 * ((β / 2) * t ^ 2) = β * t ^ 2 := by ring
    dsimp [coeff]; linarith [harg_ge, hα_pos, hexp]
  have hcoeff_nn : 0 ≤ coeff := le_trans (by positivity) hcoeff_ge
  have hte : gradient (P.meritServer β wPrev μPrev0) (t • e) - g0 =
      (coeff * t) • e - (α • wPrev + g0) := by
    rw [hgrad_eval (t • e), norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one,
      max_eq_left harg_nn, smul_smul]
    dsimp [coeff]
    abel
  have hrev : coeff * t - M ≤ ‖gradient (P.meritServer β wPrev μPrev0) (t • e) - g0‖ := by
    have htri := norm_add_le
      (gradient (P.meritServer β wPrev μPrev0) (t • e) - g0) (α • wPrev + g0)
    have hsum : (gradient (P.meritServer β wPrev μPrev0) (t • e) - g0) + (α • wPrev + g0) =
        (coeff * t) • e := by
      rw [hte]; abel
    rw [hsum, norm_smul, Real.norm_of_nonneg (mul_nonneg hcoeff_nn ht_pos.le), he_norm,
      mul_one] at htri
    dsimp [M]; linarith
  have hineq := hL.dist_le_mul (t • e) 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm,
    mul_one] at hineq
  have hcomb : coeff * t - M ≤ (L : ℝ) * t := hrev.trans hineq
  have hbt3 : ((L : ℝ) + M + 1) * t ≤ coeff * t := by
    have hbt_pos : 0 < β * t := mul_pos hβ ht_pos
    have hbt2 : (L : ℝ) + M + 1 ≤ β * t ^ 2 := by linarith [hL_bound, hbt2_step, hbt_pos]
    exact mul_le_mul_of_nonneg_right (hbt2.trans hcoeff_ge) ht_pos.le
  nlinarith [ht2, hM_nn]

end LocalLipschitzMerit

end ConstrainedFLProblem

namespace FiniteSumComposite

section RegularAndUniformLip

/-- Converting an outer subproblem of `ConstrainedFLProblem` via `ofConstrainedFL` produces a
`FiniteSumComposite` instance satisfying `IsRegular (1 / ((n + 1) * β))`. -/
theorem ofConstrainedFL_isRegular {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (P : ConstrainedFLProblem d n m) (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) :
    (ofConstrainedFL P β wPrev μPrev).IsRegular (1 / ((n + 1 : ℝ) * β)) := by
  obtain ⟨_, _, hh_prop, hh_lsc, hh_conv⟩ := P.satisfiesStandingConvex_iff.mp hP
  rw [isRegular_iff]
  simp only [ofConstrainedFL_h]
  refine ⟨by positivity, fun i ↦ ⟨?_, ?_, ?_⟩, hh_prop, hh_lsc, hh_conv⟩
  · simp only [ofConstrainedFL_P]
    have hgrad : ∀ w : PrimalSpace d, HasGradientAt (P.merit β wPrev μPrev i)
        (gradient (P.merit β wPrev μPrev i) w) w :=
      fun w ↦ P.hasGradientAt_merit hP hβ wPrev μPrev i w
    have hcont_g : Continuous (gradient (P.merit β wPrev μPrev i)) :=
      (P.locallyLipschitz_gradient_merit hP hLip hβ wPrev μPrev i).continuous
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w ↦ (hgrad w).differentiableAt, ?_⟩
    have hfderiv : fderiv ℝ (P.merit β wPrev μPrev i) =
        fun w ↦ innerSL ℝ (gradient (P.merit β wPrev μPrev i) w) := funext fun w ↦
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad w)).fderiv
    rw [hfderiv]
    exact (innerSL ℝ (E := PrimalSpace d)).continuous.comp hcont_g
  · simpa only [ofConstrainedFL_P] using
      P.locallyLipschitz_gradient_merit hP hLip hβ wPrev μPrev i
  · simpa only [ofConstrainedFL_P] using P.strongConvexOn_merit hP hβ wPrev μPrev i

/-- For any regular `FiniteSumComposite` problem `F` and compact set `K`, there exists a positive
constant `L > 0` such that every smooth component gradient `gradient (F.P i)` (`0 ≤ i ≤ n`) is
`L`-Lipschitz on `K`. -/
theorem uniformLipOn_grad {d n : ℕ} (F : FiniteSumComposite d n) {σ : ℝ}
    (hF : F.IsRegular σ) {K : Set (PrimalSpace d)} (hK : IsCompact K) :
    ∃ L > 0, ∀ (i : Fin (n + 1)), ∀ u ∈ K, ∀ v ∈ K,
      ‖gradient (F.P i) u - gradient (F.P i) v‖ ≤ L * ‖u - v‖ := by
  classical
  obtain ⟨_, hP_reg, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  have hex : ∀ i : Fin (n + 1),
      ∃ M : ℝ≥0, 0 < (M : ℝ) ∧ LipschitzOnWith M (gradient (F.P i)) K :=
    fun i ↦ exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact (hP_reg i).2.1 hK
  let M : Fin (n + 1) → ℝ := fun i ↦ ((hex i).choose : ℝ)
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty M
  have hL_pos : 0 < L := lt_of_lt_of_le (hex 0).choose_spec.1
    (Finset.le_sup' M (Finset.mem_univ (0 : Fin (n + 1))))
  refine ⟨L, hL_pos, fun i u hu v hv ↦ ?_⟩
  have hMi := (hex i).choose_spec.2.dist_le_mul u hu v hv
  rw [dist_eq_norm, dist_eq_norm] at hMi
  exact hMi.trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' M (Finset.mem_univ i)) (norm_nonneg _))

end RegularAndUniformLip

end FiniteSumComposite

end Papers.arxiv_2310_10117
