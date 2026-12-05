module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionysis Kalogerias, Spyridon Pougkakiotis,
   "Strong Duality Relations in Nonconvex Risk-Constrained Learning", arXiv:2312.01110 (v1),
   https://arxiv.org/abs/2312.01110. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.VectorMeasure.Lyapunov
public import PaperLib.MeasureTheory.VectorMeasure.UhlLyapunov
public import PaperLib.Optimization.Conic.ImageSpaceDuality
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Papers.arxiv_2312_01110.CanonicalRiskMeasures
public import Papers.arxiv_2312_01110.RiskMeasuresAndProgram

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Strong Duality in Risk-Constrained Functional Programming (Theorem 1)

This module formalizes Theorem 1 (`\label{thm:Main}`, `article.tex:235–240`) of Section II of
Dionysis Kalogerias and Spyridon Pougkakiotis, *"Strong Duality Relations in
Nonconvex Risk-Constrained Learning"* (`arXiv:2312.01110v1`,
`article.tex`):

1. **Euclidean coordinate bridge (`not_mem_interior_closure_of_le_opt`,
   `exists_nonneg_multipliers_of_convex_closure`, `exists_nonneg_multipliers_of_convex`)**:
   finite-dimensional supporting-hyperplane extraction of nonnegative Lagrange multipliers from
   Slater's strict feasibility and closure convexity.
2. **Theorem 1 from closure convexity (`primalOptTuple_not_mem_interior_closure`,
   `thm_main_of_convex_closure`)**: under `Assumption1`, whenever $\mathrm{cl}(\mathcal{C})$ is
   convex, problem `(RCP)` has zero duality gap ($\mathsf{P}^* = \mathsf{D}^*$) and optimal dual
   variables $\boldsymbol{\lambda}^* \ge \mathbf{0}$, $\boldsymbol{\mu}^* \ge \mathbf{0}$.
3. **Uhl's theorem and repaired Theorem 1 (`RiskEnvelopesL1Compact`,
   `convex_closure_range_netVectorMeasure`, `exists_policy_approx_risk_concave_of_decomposable`,
   `exists_policy_approx_risk_concave`, `convex_closure_utilityConstraintSet`,
   `thm_main_repaired`)**: via Uhl's and Lyapunov's convexity theorems, $\varepsilon$-approximate
   risk-concavity and convexity of $\mathrm{cl}(\mathcal{C})$ hold under `RiskEnvelopesL1Compact`
   (and unconditionally for singleton and expectation risk envelopes:
   `thm_main_of_singleton_envelopes`, `thm_main_expectation`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2312_01110

section EuclideanCoordinateBridge

private def toEuclFun (ng N : ℕ) (w : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)) :
    Fin (1 + ng + N) → ℝ := fun k ↦
  if h0 : k.1 = 0 then w.1
  else if h1 : k.1 < 1 + ng then w.2.1 ⟨k.1 - 1, by omega⟩
  else w.2.2 ⟨k.1 - (1 + ng), by omega⟩

private noncomputable def prodToEuclideanLinearEquiv (ng N : ℕ) :
    (ℝ × (Fin ng → ℝ) × (Fin N → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (1 + ng + N)) where
  toFun w := WithLp.toLp 2 (toEuclFun ng N w)
  invFun v :=
    (v.ofLp ⟨0, by omega⟩, fun j ↦ v.ofLp ⟨1 + j.1, by omega⟩,
     fun i ↦ v.ofLp ⟨1 + ng + i.1, by omega⟩)
  left_inv := fun ⟨w0, w1, w2⟩ ↦ by
    ext
    · simp [toEuclFun]
    · rename_i j; simp [toEuclFun, show 1 + j.1 < 1 + ng by omega]
    · rename_i i; simp [toEuclFun, show ¬(1 + ng + i.1 < 1 + ng) by omega]
  right_inv v := by
    ext k; dsimp only [toEuclFun]
    split_ifs <;> exact congrArg v.ofLp (Fin.ext (by dsimp only; omega))
  map_add' u v := by
    ext k; simp only [WithLp.ofLp_add, Pi.add_apply, toEuclFun]; split_ifs <;> rfl
  map_smul' c w := by
    ext k; simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, toEuclFun]
    split_ifs <;> rfl

private noncomputable def prodToEuclideanCLE (ng N : ℕ) :
    (ℝ × (Fin ng → ℝ) × (Fin N → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + ng + N)) :=
  (prodToEuclideanLinearEquiv ng N).toContinuousLinearEquiv

private theorem inner_prodToEuclideanCLE (ng N : ℕ)
    (u w : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)) :
    inner ℝ (prodToEuclideanCLE ng N u) (prodToEuclideanCLE ng N w) =
      u.1 * w.1 + (∑ j : Fin ng, u.2.1 j * w.2.1 j) + ∑ i : Fin N, u.2.2 i * w.2.2 i := by
  have hinner : inner ℝ (prodToEuclideanCLE ng N u) (prodToEuclideanCLE ng N w) =
      ∑ k : Fin (1 + ng + N), toEuclFun ng N w k * toEuclFun ng N u k := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]; rfl
  rw [hinner, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  congr 1
  · congr 1
    · simp [toEuclFun, mul_comm]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [toEuclFun, mul_comm]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [toEuclFun, mul_comm]

private theorem nonneg_coord_of_ray_le {m : ℕ} {a y : Fin m → ℝ} {k : Fin m} {B : ℝ}
    (hray : ∀ s : ℝ, 0 < s →
      (∑ k' : Fin m, a k' * (if k' = k then y k - s else y k')) ≤ B) :
    0 ≤ a k := by
  by_contra hneg
  push Not at hneg
  let base := ∑ k' : Fin m, a k' * y k'
  let s := (|base - B| + 1) / (-a k)
  have hle := hray s (div_pos (by positivity) (neg_pos.mpr hneg))
  have hsum : (∑ k' : Fin m, a k' * (if k' = k then y k - s else y k')) = base - a k * s := by
    have hterm : ∀ k', a k' * (if k' = k then y k - s else y k') =
        a k' * y k' - if k' = k then a k * s else 0 := fun k' ↦ by
      split_ifs with h <;> [subst h; skip] <;> ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  rw [hsum] at hle
  have hks : -a k * s = |base - B| + 1 := mul_div_cancel₀ _ (neg_ne_zero.mpr hneg.ne)
  linarith [neg_abs_le (base - B)]

/-- **Boundary / shell lemma for perturbed utility-constraint sets**: if `Pstar` bounds `w.1`
above for every `w ∈ C` satisfying `0 ≤ w.2.1` and `0 ≤ w.2.2`, then `(Pstar, 0, 0)` cannot lie in
`interior (closure C)`. -/
theorem not_mem_interior_closure_of_le_opt {ng N : ℕ}
    {C : Set (ℝ × (Fin ng → ℝ) × (Fin N → ℝ))} {Pstar : ℝ}
    (hopt : ∀ w ∈ C, (∀ j, 0 ≤ w.2.1 j) → (∀ i, 0 ≤ w.2.2 i) → w.1 ≤ Pstar) :
    (Pstar, (0 : Fin ng → ℝ), (0 : Fin N → ℝ)) ∉ interior (closure C) := by
  intro hinter
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hinter)
  let zTarget : ℝ × (Fin ng → ℝ) × (Fin N → ℝ) :=
    (Pstar + δ / 2, fun _ ↦ δ / 2, fun _ ↦ δ / 2)
  have hz_ball : zTarget ∈ Metric.ball (Pstar, (0 : Fin ng → ℝ), (0 : Fin N → ℝ)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
      dist_pi_lt_iff (by positivity), dist_pi_lt_iff (by positivity)]
    refine ⟨?_, ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩ <;>
      · simp only [zTarget, Pi.zero_apply, Real.dist_eq, add_sub_cancel_left, sub_zero,
          abs_of_pos (half_pos hδ_pos)]
        linarith
  obtain ⟨w, hw_mem, hdist⟩ := Metric.mem_closure_iff.mp (hball hz_ball) (δ / 4) (by positivity)
  rw [dist_comm, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
  rcases hdist with ⟨hd0, hd1, hd2⟩
  have hw21 : ∀ j : Fin ng, 0 ≤ w.2.1 j := fun j ↦ by
    have h := (dist_le_pi_dist w.2.1 zTarget.2.1 j).trans_lt hd1
    simp only [zTarget, Real.dist_eq, abs_lt] at h; linarith [h.1]
  have hw22 : ∀ i : Fin N, 0 ≤ w.2.2 i := fun i ↦ by
    have h := (dist_le_pi_dist w.2.2 zTarget.2.2 i).trans_lt hd2
    simp only [zTarget, Real.dist_eq, abs_lt] at h; linarith [h.1]
  simp only [zTarget, Real.dist_eq, abs_lt] at hd0
  linarith [hd0.1, hopt w hw_mem hw21 hw22]

/-- **Supporting-hyperplane multiplier extraction**: given a downward-closed set
`C ⊆ ℝ × (Fin ng → ℝ) × (Fin N → ℝ)` with convex closure, an upper bound `Pstar` on `w.1` over
`{w ∈ C | 0 ≤ w.2.1 ∧ 0 ≤ w.2.2}`, and a Slater point `wS ∈ C` with strictly positive constraint
slacks, there exist nonnegative multipliers `lam ≥ 0` and `mu ≥ 0` separating `C` from
`(Pstar, 0, 0)`. -/
theorem exists_nonneg_multipliers_of_convex_closure {ng N : ℕ}
    {C : Set (ℝ × (Fin ng → ℝ) × (Fin N → ℝ))} {Pstar : ℝ}
    (hdown : ∀ ⦃w w' : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)⦄,
      w ∈ C → w'.1 ≤ w.1 → (∀ j, w'.2.1 j ≤ w.2.1 j) → (∀ i, w'.2.2 i ≤ w.2.2 i) → w' ∈ C)
    (hopt : ∀ w ∈ C, (∀ j, 0 ≤ w.2.1 j) → (∀ i, 0 ≤ w.2.2 i) → w.1 ≤ Pstar)
    {wS : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)} (hwS_mem : wS ∈ C)
    (hSg : ∀ j : Fin ng, 0 < wS.2.1 j) (hSr : ∀ i : Fin N, 0 < wS.2.2 i)
    (hconv : Convex ℝ (closure C)) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      ∀ w ∈ C, w.1 + (∑ i : Fin N, lam i * w.2.2 i) + (∑ j : Fin ng, mu j * w.2.1 j) ≤ Pstar := by
  let e := prodToEuclideanCLE ng N
  let S_eucl : Set (EuclideanSpace ℝ (Fin (1 + ng + N))) := e '' closure C
  have hS_conv : Convex ℝ S_eucl := hconv.linear_image e.toLinearMap
  have hS_ne : S_eucl.Nonempty := ⟨e wS, ⟨wS, subset_closure hwS_mem, rfl⟩⟩
  let pOpt : ℝ × (Fin ng → ℝ) × (Fin N → ℝ) := (Pstar, 0, 0)
  have hpOpt_not_int : e pOpt ∉ interior S_eucl := by
    change e.toHomeomorph pOpt ∉ interior (e.toHomeomorph '' closure C)
    rw [← e.toHomeomorph.image_interior]
    rintro ⟨z, hz_int, hz_eq⟩
    have hz_eq' : z = pOpt := e.toHomeomorph.injective hz_eq
    rw [hz_eq'] at hz_int
    exact not_mem_interior_closure_of_le_opt hopt hz_int
  obtain ⟨v, hv_ne, hv_sep⟩ :=
    hS_conv.exists_ne_zero_forall_inner_le_of_notMem_interior hS_ne hpOpt_not_int
  let η : ℝ × (Fin ng → ℝ) × (Fin N → ℝ) := e.symm v
  have hη_ne : η ≠ 0 := fun h0 ↦ hv_ne (by
    rw [← e.apply_symm_apply v]; change e η = 0; simp [h0])
  have hsep_C : ∀ w ∈ C,
      η.1 * w.1 + (∑ j, η.2.1 j * w.2.1 j) + (∑ i, η.2.2 i * w.2.2 i) ≤ η.1 * Pstar := by
    intro w hw
    have h1 := hv_sep (e w) ⟨w, subset_closure hw, rfl⟩
    rw [(e.apply_symm_apply v).symm, inner_prodToEuclideanCLE, inner_prodToEuclideanCLE] at h1
    simpa [pOpt] using h1
  have hη0_nonneg : 0 ≤ η.1 := by
    by_contra hneg
    push Not at hneg
    let B := (∑ j, η.2.1 j * wS.2.1 j) + (∑ i, η.2.2 i * wS.2.2 i) - η.1 * Pstar
    let t := min wS.1 ((-B + 1) / η.1)
    have hsep := hsep_C _ (hdown hwS_mem (w' := (t, wS.2.1, wS.2.2)) (min_le_left _ _)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl))
    have hmul : η.1 * ((-B + 1) / η.1) ≤ η.1 * t :=
      mul_le_mul_of_nonpos_left (min_le_right _ _) hneg.le
    rw [mul_div_cancel₀ _ hneg.ne] at hmul
    change η.1 * t + (∑ j, η.2.1 j * wS.2.1 j) + (∑ i, η.2.2 i * wS.2.2 i) ≤ η.1 * Pstar at hsep
    linarith
  have hη1_nonneg : ∀ j : Fin ng, 0 ≤ η.2.1 j := fun j ↦ by
    refine nonneg_coord_of_ray_le (y := wS.2.1)
      (B := η.1 * Pstar - η.1 * wS.1 - ∑ i, η.2.2 i * wS.2.2 i) fun s hs ↦ ?_
    have hw' : (wS.1, fun j' ↦ if j' = j then wS.2.1 j - s else wS.2.1 j', wS.2.2) ∈ C :=
      hdown hwS_mem le_rfl
        (fun j' ↦ by dsimp; split_ifs with h <;> [subst h; skip] <;> linarith) (fun _ ↦ le_rfl)
    linarith [hsep_C _ hw']
  have hη2_nonneg : ∀ i : Fin N, 0 ≤ η.2.2 i := fun i ↦ by
    refine nonneg_coord_of_ray_le (y := wS.2.2)
      (B := η.1 * Pstar - η.1 * wS.1 - ∑ j, η.2.1 j * wS.2.1 j) fun s hs ↦ ?_
    have hw' : (wS.1, wS.2.1, fun i' ↦ if i' = i then wS.2.2 i - s else wS.2.2 i') ∈ C :=
      hdown hwS_mem le_rfl (fun _ ↦ le_rfl)
        (fun i' ↦ by dsimp; split_ifs with h <;> [subst h; skip] <;> linarith)
    linarith [hsep_C _ hw']
  have hη0_pos : 0 < η.1 := by
    rcases lt_or_eq_of_le hη0_nonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hsepS := hsep_C wS hwS_mem
      rw [← hzero, zero_mul, zero_add] at hsepS
      have hs1 : ∀ j, 0 ≤ η.2.1 j * wS.2.1 j := fun j ↦ mul_nonneg (hη1_nonneg j) (hSg j).le
      have hs2 : ∀ i, 0 ≤ η.2.2 i * wS.2.2 i := fun i ↦ mul_nonneg (hη2_nonneg i) (hSr i).le
      have hs1_sum : 0 ≤ ∑ j, η.2.1 j * wS.2.1 j := Finset.sum_nonneg fun j _ ↦ hs1 j
      have hs2_sum : 0 ≤ ∑ i, η.2.2 i * wS.2.2 i := Finset.sum_nonneg fun i _ ↦ hs2 i
      have hsum1 : ∑ j, η.2.1 j * wS.2.1 j = 0 := by linarith
      have hsum2 : ∑ i, η.2.2 i * wS.2.2 i = 0 := by linarith
      have h1z : η.2.1 = 0 := funext fun j ↦
        (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hs1 j').mp
          hsum1 j (Finset.mem_univ j))).resolve_right (hSg j).ne'
      have h2z : η.2.2 = 0 := funext fun i ↦
        (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hs2 i').mp
          hsum2 i (Finset.mem_univ i))).resolve_right (hSr i).ne'
      exact hη_ne (Prod.ext hzero.symm (Prod.ext h1z h2z))
  refine ⟨fun i ↦ η.2.2 i / η.1, fun j ↦ η.2.1 j / η.1,
    fun i ↦ div_nonneg (hη2_nonneg i) hη0_pos.le,
    fun j ↦ div_nonneg (hη1_nonneg j) hη0_pos.le, fun w hw ↦ ?_⟩
  have hmul : η.1 * (w.1 + (∑ i, η.2.2 i / η.1 * w.2.2 i) +
      (∑ j, η.2.1 j / η.1 * w.2.1 j)) =
      η.1 * w.1 + (∑ j, η.2.1 j * w.2.1 j) + (∑ i, η.2.2 i * w.2.2 i) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← mul_assoc, mul_div_cancel₀ _ hη0_pos.ne']; ring
  exact le_of_mul_le_mul_left (hmul ▸ hsep_C w hw) hη0_pos

/-- Supporting-hyperplane multiplier extraction when the set `C` itself is convex. -/
theorem exists_nonneg_multipliers_of_convex {ng N : ℕ}
    {C : Set (ℝ × (Fin ng → ℝ) × (Fin N → ℝ))} {Pstar : ℝ}
    (hdown : ∀ ⦃w w' : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)⦄,
      w ∈ C → w'.1 ≤ w.1 → (∀ j, w'.2.1 j ≤ w.2.1 j) → (∀ i, w'.2.2 i ≤ w.2.2 i) → w' ∈ C)
    (hopt : ∀ w ∈ C, (∀ j, 0 ≤ w.2.1 j) → (∀ i, 0 ≤ w.2.2 i) → w.1 ≤ Pstar)
    {wS : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)} (hwS_mem : wS ∈ C)
    (hSg : ∀ j : Fin ng, 0 < wS.2.1 j) (hSr : ∀ i : Fin N, 0 < wS.2.2 i)
    (hconv : Convex ℝ C) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      ∀ w ∈ C, w.1 + (∑ i : Fin N, lam i * w.2.2 i) + (∑ j : Fin ng, mu j * w.2.1 j) ≤ Pstar :=
  exists_nonneg_multipliers_of_convex_closure hdown hopt hwS_mem hSg hSr hconv.closure

end EuclideanCoordinateBridge

namespace RiskConstrainedProgram

variable {nH np N ng : ℕ} (prob : RiskConstrainedProgram nH np N ng)

private theorem utilityConstraintSet_le_primalOptVal (hassu : prob.Assumption1) :
    ∀ w ∈ prob.utilityConstraintSet,
      (∀ j, 0 ≤ w.2.1 j) → (∀ i, 0 ≤ w.2.2 i) → w.1 ≤ prob.primalOptVal := by
  intro w hw hw21 hw22
  rw [prob.mem_utilityConstraintSet_iff] at hw
  rcases hw with ⟨x, hxX, p, hpP, hw1, hwg, hwr⟩
  have hfeas : prob.IsPrimalFeasible x p :=
    (prob.isPrimalFeasible_iff).mpr
      ⟨hxX, hpP, fun i ↦ by linarith [hw22 i, hwr i], fun j ↦ (hw21 j).trans (hwg j)⟩
  rw [prob.primalOptVal_def]
  exact hw1.trans (le_csSup hassu.bddAbove_primalObjSet
    ((prob.mem_primalObjSet_iff).mpr ⟨x, p, hfeas, rfl⟩))

/-- Under `Assumption1`, $(\mathsf{P}^*, \mathbf{0}, \mathbf{0}) \notin
\mathrm{int}(\mathrm{cl}(\mathcal{C}))$. -/
theorem primalOptTuple_not_mem_interior_closure (hassu : prob.Assumption1) :
    (prob.primalOptVal, (0 : Fin ng → ℝ), (0 : Fin N → ℝ)) ∉
      interior (closure prob.utilityConstraintSet) :=
  not_mem_interior_closure_of_le_opt (prob.utilityConstraintSet_le_primalOptVal hassu)

/-- **Theorem 1 from Closure Convexity (`\label{thm:Main}`, `article.tex:235–240, 407`)**:
Under `Assumption1`, if $\mathrm{cl}(\mathcal{C})$ is convex, `(RCP)` has zero duality gap
($\mathsf{P}^* = \mathsf{D}^*$) and optimal dual multipliers
$\boldsymbol{\lambda}^* \ge \mathbf{0}, \boldsymbol{\mu}^* \ge \mathbf{0}$. -/
theorem thm_main_of_convex_closure (hassu : prob.Assumption1)
    (hconv : Convex ℝ (closure prob.utilityConstraintSet)) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ prob.serviceSet, ∀ p ∈ prob.policySet,
        prob.lagrangian x p lam mu ≤ prob.primalOptVal) ∧
      prob.dualFun lam mu = prob.primalOptVal ∧
      prob.primalOptVal = prob.dualOptVal := by
  obtain ⟨xS, hxS, pS, hpS, hSr, hSg⟩ := hassu.slater
  have hwS_mem : (prob.g0 xS, prob.g xS, fun i ↦ prob.negRiskNegF pS i - xS i) ∈
      prob.utilityConstraintSet :=
    (prob.mem_utilityConstraintSet_iff).mpr
      ⟨xS, hxS, pS, hpS, le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  obtain ⟨lam, mu, hlam_nonneg, hmu_nonneg, hsep⟩ :=
    exists_nonneg_multipliers_of_convex_closure
      (fun _ _ hw h1 h21 h22 ↦ prob.mem_utilityConstraintSet_of_le hw h1 h21 h22)
      (prob.utilityConstraintSet_le_primalOptVal hassu)
      hwS_mem hSg (fun i ↦ sub_pos.mpr (hSr i)) hconv
  have hlag_le : ∀ x ∈ prob.serviceSet, ∀ p ∈ prob.policySet,
      prob.lagrangian x p lam mu ≤ prob.primalOptVal := fun x hxX p hpP ↦ by
    have hw_mem : (prob.g0 x, prob.g x, fun i ↦ prob.negRiskNegF p i - x i) ∈
        prob.utilityConstraintSet :=
      (prob.mem_utilityConstraintSet_iff).mpr
        ⟨x, hxX, p, hpP, le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    simpa [prob.lagrangian_def] using hsep _ hw_mem
  have hlag_bdd : ∀ v ∈ prob.lagrangianSet lam mu, v ≤ prob.primalOptVal := fun v hv ↦ by
    rw [prob.mem_lagrangianSet_iff] at hv; rcases hv with ⟨x, hxX, p, hpP, rfl⟩
    exact hlag_le x hxX p hpP
  have hbdd_lag : BddAbove (prob.lagrangianSet lam mu) := ⟨prob.primalOptVal, hlag_bdd⟩
  have hfeasS : prob.IsPrimalFeasible xS pS :=
    (prob.isPrimalFeasible_iff).mpr ⟨hxS, hpS, fun i ↦ (hSr i).le, fun j ↦ (hSg j).le⟩
  have hdual_le : prob.dualFun lam mu ≤ prob.primalOptVal := by
    rw [prob.dualFun_def]
    exact csSup_le ⟨prob.lagrangian xS pS lam mu,
      (prob.mem_lagrangianSet_iff).mpr ⟨xS, hxS, pS, hpS, rfl⟩⟩ hlag_bdd
  have hdual_eq : prob.dualFun lam mu = prob.primalOptVal :=
    le_antisymm hdual_le (prob.primalOptVal_le_dualFun hfeasS hlam_nonneg hmu_nonneg hbdd_lag)
  have hdualObj_mem : prob.dualFun lam mu ∈ prob.dualObjSet :=
    (prob.mem_dualObjSet_iff).mpr ⟨lam, mu, hlam_nonneg, hmu_nonneg, hbdd_lag, rfl⟩
  have hopt_le_dual : prob.dualOptVal ≤ prob.dualFun lam mu := by
    rw [prob.dualOptVal_def]
    refine csInf_le ⟨prob.primalOptVal, fun d hd ↦ ?_⟩ hdualObj_mem
    rw [prob.mem_dualObjSet_iff] at hd; rcases hd with ⟨lam', mu', hlam', hmu', hbdd', rfl⟩
    exact prob.primalOptVal_le_dualFun hfeasS hlam' hmu' hbdd'
  exact ⟨lam, mu, hlam_nonneg, hmu_nonneg, hlag_le, hdual_eq,
    le_antisymm (prob.primalOptVal_le_dualOptVal hfeasS ⟨prob.dualFun lam mu, hdualObj_mem⟩)
      (hopt_le_dual.trans_eq hdual_eq)⟩

end RiskConstrainedProgram

section TruncationTailBound

/-- Uniform $L^1$ truncation bound for products with uniformly bounded densities. -/
theorem exists_truncation_bound_integrable_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : α → ℝ} (hF : Integrable F μ) {γ : ℝ} (hγ : 0 < γ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧
      ∀ ⦃ζ lam : α → ℝ⦄, Measurable ζ → Measurable lam →
        (∀ᵐ x ∂μ, |ζ x| ≤ γ) → (∀ᵐ x ∂μ, |lam x| ≤ γ) →
        ∫ x, |ζ x - lam x| * |F x| ∂μ ≤ R * (∫ x, |ζ x - lam x| ∂μ) + η := by
  let gNorm : α → ℝ := hF.norm.aemeasurable.mk (fun y ↦ ‖F y‖)
  have hgNorm_m : Measurable gNorm := hF.norm.aemeasurable.measurable_mk
  have hgNorm_ae : (fun y ↦ ‖F y‖) =ᵐ[μ] gNorm := hF.norm.aemeasurable.ae_eq_mk
  let tail : ℕ → α → ℝ := fun k x ↦ if (k : ℝ) < |F x| then |F x| else 0
  have htail_int : ∀ k : ℕ, Integrable (tail k) μ := fun k ↦ by
    refine (hF.norm.indicator
      (measurableSet_lt (measurable_const (a := (k : ℝ))) hgNorm_m)).congr ?_
    filter_upwards [hgNorm_ae] with x hx
    simp only [Real.norm_eq_abs] at hx
    by_cases hlt : (k : ℝ) < |F x| <;> simp [tail, indicator, hlt, ← hx]
  have htail_lim : Tendsto (fun k : ℕ ↦ ∫ x, tail k x ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun x ↦ |F x|)
      (fun k ↦ (htail_int k).aestronglyMeasurable) hF.abs
      (fun k ↦ Eventually.of_forall fun x ↦ by dsimp [tail]; split_ifs <;> simp [abs_nonneg])
      (Eventually.of_forall fun x ↦ by
        rw [tendsto_atTop_nhds]; intro U h0U _; obtain ⟨N, hN⟩ := exists_nat_gt |F x|
        exact ⟨N, fun k hk ↦ by
          simpa [tail, not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hk))] using h0U⟩)
    simpa using hdom
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_nhds.mp htail_lim (η / (2 * γ)) (div_pos hη (by positivity))).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ by
    dsimp [tail]; split_ifs <;> simp [abs_nonneg])] at hN
  let R : ℝ := (N : ℝ) + 1
  refine ⟨R, by positivity, fun ζ lam hζm hlamm hζb hlamb ↦ ?_⟩
  have hsub_ae : ∀ᵐ x ∂μ, |ζ x - lam x| ≤ 2 * γ := by
    filter_upwards [hζb, hlamb] with x hx1 hx2; linarith [abs_sub (ζ x) (lam x)]
  have hdiff_int : Integrable (fun x ↦ |ζ x - lam x|) μ :=
    Integrable.mono' (integrable_const (2 * γ)) (hζm.sub hlamm).norm.aestronglyMeasurable
      (hsub_ae.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hprod_int : Integrable (fun x ↦ |ζ x - lam x| * |F x|) μ :=
    Integrable.mono' (hF.abs.const_mul (2 * γ))
      ((hζm.sub hlamm).norm.aestronglyMeasurable.mul hF.norm.aestronglyMeasurable)
      (hsub_ae.mono fun x hx ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have hrhs_int : Integrable (fun x ↦ R * |ζ x - lam x| + 2 * γ * tail N x) μ :=
    (hdiff_int.const_mul R).add ((htail_int N).const_mul (2 * γ))
  have hpt : ∀ᵐ x ∂μ, |ζ x - lam x| * |F x| ≤ R * |ζ x - lam x| + 2 * γ * tail N x := by
    filter_upwards [hsub_ae] with x hsub_le
    dsimp only [tail]; split_ifs with hgt
    · linarith [mul_le_mul_of_nonneg_right hsub_le (abs_nonneg (F x)),
        mul_nonneg (by positivity : 0 ≤ R) (abs_nonneg (ζ x - lam x))]
    · rw [mul_zero, add_zero]
      have hleR : |F x| ≤ R := (not_lt.mp hgt).trans (by dsimp [R]; linarith)
      linarith [mul_le_mul_of_nonneg_left hleR (abs_nonneg (ζ x - lam x))]
  calc ∫ x, |ζ x - lam x| * |F x| ∂μ
      ≤ ∫ x, (R * |ζ x - lam x| + 2 * γ * tail N x) ∂μ :=
        integral_mono_ae hprod_int hrhs_int hpt
    _ = R * (∫ x, |ζ x - lam x| ∂μ) + 2 * γ * ∫ x, tail N x ∂μ := by
        rw [integral_add (hdiff_int.const_mul R) ((htail_int N).const_mul (2 * γ)),
          integral_const_mul, integral_const_mul]
    _ ≤ R * (∫ x, |ζ x - lam x| ∂μ) + 2 * γ * (η / (2 * γ)) := by gcongr
    _ = R * (∫ x, |ζ x - lam x| ∂μ) + η := by rw [mul_div_cancel₀ _ (by positivity)]

end TruncationTailBound

namespace RiskConstrainedProgram

variable {nH np N ng : ℕ} (prob : RiskConstrainedProgram nH np N ng)

/-- **$L^1(\mathrm{P})$-Precompactness of Dual Risk Envelopes**: every component risk measure
$\rho_i$ ($i \in \mathrm{Fin}\,N$) admits an $L^1(\mathrm{P})$-precompact dual risk envelope
representing it. -/
def RiskEnvelopesL1Compact : Prop :=
  ∀ i : Fin N, (prob.ρ i).HasL1PrecompactDualEnvelope

/-- Definitional equality for `RiskEnvelopesL1Compact`. -/
theorem riskEnvelopesL1Compact_def :
    prob.RiskEnvelopesL1Compact =
      (∀ i : Fin N, (prob.ρ i).HasL1PrecompactDualEnvelope) := by rfl

/-- Characterization of `RiskEnvelopesL1Compact`. -/
@[simp]
theorem riskEnvelopesL1Compact_iff :
    prob.RiskEnvelopesL1Compact ↔ ∀ i : Fin N, (prob.ρ i).HasL1PrecompactDualEnvelope :=
  Iff.rfl

/-- **Uhl's Convexity Theorem for the Policy-Net Vector Measure (`\cite[Theorem 1]{Uhl1969}`,
`article.tex:146, 398`)**: for any finite density net $\lambda$ and policy $\boldsymbol{p} \in
\Pi$, the closure of the range of $E \mapsto \int_E (\lambda_k f_i(\boldsymbol{p}))_{k,i}\,d
\mathrm{P}$ is convex. -/
theorem convex_closure_range_netVectorMeasure (hassu : prob.Assumption1)
    {M : ℕ} (lam : Fin M → (Fin nH → ℝ) → ℝ) (hlam_m : ∀ k, Measurable (lam k))
    {γ : ℝ} (hlam_b : ∀ k, ∀ᵐ h ∂prob.P, |lam k h| ≤ γ)
    {p : (Fin nH → ℝ) → (Fin np → ℝ)} (hp : p ∈ prob.policySet) :
    Convex ℝ (closure ((fun A ↦ prob.P.withDensityᵥ
      (fun h (ki : Fin M × Fin N) ↦ lam ki.1 h * prob.f (p h) h ki.2) A) ''
      {A | MeasurableSet A})) := by
  have : IsProbabilityMeasure prob.P := hassu.isProbabilityMeasure
  have : IsAtomless prob.P := hassu.isAtomless_P
  have hint : Integrable
      (fun h (ki : Fin M × Fin N) ↦ lam ki.1 h * prob.f (p h) h ki.2) prob.P := by
    rw [integrable_pi_iff]
    rintro ⟨k, i⟩
    have hfi : Integrable (fun h ↦ prob.f (p h) h i) prob.P :=
      (integrable_pi_iff.mp (hassu.integrable_f hp)) i
    refine Integrable.mono' (hfi.norm.const_mul (max γ 1))
      ((hlam_m k).aestronglyMeasurable.mul hfi.aestronglyMeasurable) ?_
    filter_upwards [hlam_b k] with h hh
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hh.trans (le_max_left _ _)) (abs_nonneg _)
  have : VectorMeasure.IsNonatomic (prob.P.withDensityᵥ
      (fun h (ki : Fin M × Fin N) ↦ lam ki.1 h * prob.f (p h) h ki.2)) :=
    IsAtomless.isNonatomic_withDensityᵥ hint
  exact VectorMeasure.convex_closure_range_withDensityᵥ hint

/-- **$\varepsilon$-Approximate Risk-Concavity on Decomposable Policy Spaces**: under atomless
`prob.P`, decomposable `prob.policySet`, integrable `prob.f`, and `prob.RiskEnvelopesL1Compact`,
every $\alpha \in [0, 1]$, $\varepsilon > 0$, and $\boldsymbol{p}, \boldsymbol{p}' \in \Pi$
admit $\hat{\boldsymbol{p}} \in \Pi$ with
$\alpha(-\rho_i(-f_i(\boldsymbol{p}))) + (1 - \alpha)(-\rho_i(-f_i(\boldsymbol{p}')))
  - \varepsilon < -\rho_i(-f_i(\hat{\boldsymbol{p}}))$ for all $i$. -/
theorem exists_policy_approx_risk_concave_of_decomposable
    [IsProbabilityMeasure prob.P] [IsAtomless prob.P]
    (hdecomp : IsDecomposablePolicySet prob.policySet)
    (hint_f : ∀ ⦃p⦄, p ∈ prob.policySet → Integrable (fun h ↦ prob.f (p h) h) prob.P)
    (hl1 : prob.RiskEnvelopesL1Compact)
    {p p' : (Fin nH → ℝ) → (Fin np → ℝ)} (hp : p ∈ prob.policySet) (hp' : p' ∈ prob.policySet)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ pHat ∈ prob.policySet, ∀ i : Fin N,
      α * prob.negRiskNegF p i + (1 - α) * prob.negRiskNegF p' i - ε <
        prob.negRiskNegF pHat i := by
  classical
  have hl1' : ∀ i : Fin N,
      ∃ env : RiskEnvelopeMeasure prob.P,
        (∀ Z, Integrable Z prob.P → env.risk Z = (prob.ρ i).eval Z) ∧ env.IsL1Precompact :=
    fun i ↦ ((prob.ρ i).hasL1PrecompactDualEnvelope_iff).mp
      ((prob.riskEnvelopesL1Compact_iff.mp hl1) i)
  choose env henv_rep henv_l1 using hl1'
  have hp_int : ∀ i, Integrable (fun h ↦ prob.f (p h) h i) prob.P :=
    fun i ↦ (integrable_pi_iff.mp (hint_f hp)) i
  have hp'_int : ∀ i, Integrable (fun h ↦ prob.f (p' h) h i) prob.P :=
    fun i ↦ (integrable_pi_iff.mp (hint_f hp')) i
  let F : Fin N → (Fin nH → ℝ) → ℝ := fun i h ↦ |prob.f (p h) h i| + |prob.f (p' h) h i|
  have hF_int : ∀ i, Integrable (F i) prob.P := fun i ↦ (hp_int i).abs.add (hp'_int i).abs
  have hexR : ∀ i : Fin N, ∃ R : ℝ, 0 < R ∧
      ∀ ⦃ζ lam : (Fin nH → ℝ) → ℝ⦄, Measurable ζ → Measurable lam →
        (∀ᵐ h ∂prob.P, |ζ h| ≤ (env i).bound) → (∀ᵐ h ∂prob.P, |lam h| ≤ (env i).bound) →
        ∫ h, |ζ h - lam h| * |F i h| ∂prob.P ≤ R * (∫ h, |ζ h - lam h| ∂prob.P) + ε / 3 :=
    fun i ↦ exists_truncation_bound_integrable_mul (hF_int i) (env i).bound_pos (by positivity)
  choose R hR_pos hR_bound using hexR
  have hexNet : ∀ i : Fin N, ∃ (M : ℕ) (lam : Fin M → (Fin nH → ℝ) → ℝ),
      (∀ k, lam k ∈ (env i).envelope) ∧
      ∀ ⦃ζ⦄, ζ ∈ (env i).envelope →
        ∃ k : Fin M, ∫ h, |ζ h - lam k h| ∂prob.P < (ε / 3) / R i :=
    fun i ↦ (RiskEnvelopeMeasure.isL1Precompact_iff _).mp (henv_l1 i)
      (div_pos (by positivity) (hR_pos i))
  choose M lam hlam_mem hlam_net using hexNet
  let Idx := Σ i : Fin N, Fin (M i) × Bool
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let gIdx : Fin (Fintype.card Idx) → (Fin nH → ℝ) → ℝ := fun idx h ↦
    if (eIdx.symm idx).2.2 then
      lam (eIdx.symm idx).1 (eIdx.symm idx).2.1 h * prob.f (p h) h (eIdx.symm idx).1
    else
      lam (eIdx.symm idx).1 (eIdx.symm idx).2.1 h * prob.f (p' h) h (eIdx.symm idx).1
  have hgIdx_int : ∀ idx, Integrable (gIdx idx) prob.P := fun idx ↦ by
    dsimp [gIdx]; split_ifs
    · exact (env _).integrable_mul_of_mem (hlam_mem _ _) (hp_int _)
    · exact (env _).integrable_mul_of_mem (hlam_mem _ _) (hp'_int _)
  let ν : Fin (Fintype.card Idx) → SignedMeasure (Fin nH → ℝ) :=
    fun idx ↦ prob.P.withDensityᵥ (gIdx idx)
  have hν_null : ∀ idx E, MeasurableSet E → prob.P E = 0 → ν idx E = 0 := fun idx E hE hPE ↦ by
    simp only [ν, withDensityᵥ_apply (hgIdx_int idx) hE, Measure.restrict_eq_zero.mpr hPE,
      integral_zero_measure]
  obtain ⟨E, hEm, hE_eq⟩ :=
    SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless_of_null ν hν_null hα0 hα1
  let pHat : (Fin nH → ℝ) → (Fin np → ℝ) := switchPolicy E p p'
  have hpHat : pHat ∈ prob.policySet := (isDecomposablePolicySet_iff.mp hdecomp) hp hp' hEm
  refine ⟨pHat, hpHat, fun i ↦ ?_⟩
  have hpHat_int : Integrable (fun h ↦ prob.f (pHat h) h i) prob.P :=
    (integrable_pi_iff.mp (hint_f hpHat)) i
  have hneg_eq : ∀ {q : (Fin nH → ℝ) → (Fin np → ℝ)},
      Integrable (fun h ↦ prob.f (q h) h i) prob.P →
      prob.negRiskNegF q i = -(env i).risk (fun h ↦ -prob.f (q h) h i) := fun hq ↦ by
    rw [prob.negRiskNegF_def, ← henv_rep i (fun h ↦ -prob.f _ h i) hq.neg]
  have hnet_split : ∀ k : Fin (M i),
      ∫ h, lam i k h * prob.f (pHat h) h i ∂prob.P =
        α * (∫ h, lam i k h * prob.f (p h) h i ∂prob.P) +
          (1 - α) * (∫ h, lam i k h * prob.f (p' h) h i ∂prob.P) := fun k ↦ by
    have h1 := hE_eq (eIdx ⟨i, (k, true)⟩)
    have h2 := hE_eq (eIdx ⟨i, (k, false)⟩)
    dsimp [ν] at h1 h2
    rw [show gIdx (eIdx ⟨i, (k, true)⟩) = fun h ↦ lam i k h * prob.f (p h) h i from
      funext fun h ↦ by dsimp [gIdx]; rw [Equiv.symm_apply_apply]; rfl] at h1
    rw [show gIdx (eIdx ⟨i, (k, false)⟩) = fun h ↦ lam i k h * prob.f (p' h) h i from
      funext fun h ↦ by dsimp [gIdx]; rw [Equiv.symm_apply_apply]; rfl] at h2
    have hint_p := (env i).integrable_mul_of_mem (hlam_mem i k) (hp_int i)
    have hint_p' := (env i).integrable_mul_of_mem (hlam_mem i k) (hp'_int i)
    rw [withDensityᵥ_apply hint_p hEm, withDensityᵥ_apply hint_p MeasurableSet.univ,
      Measure.restrict_univ] at h1
    rw [withDensityᵥ_apply hint_p' hEm, withDensityᵥ_apply hint_p' MeasurableSet.univ,
      Measure.restrict_univ] at h2
    have hcompl : ∫ h in Eᶜ, lam i k h * prob.f (p' h) h i ∂prob.P =
        (1 - α) * ∫ h, lam i k h * prob.f (p' h) h i ∂prob.P := by
      linarith [integral_add_compl hEm hint_p']
    have hpiece_int : ∫ h, lam i k h * prob.f (pHat h) h i ∂prob.P =
        (∫ h in E, lam i k h * prob.f (p h) h i ∂prob.P) +
          (∫ h in Eᶜ, lam i k h * prob.f (p' h) h i ∂prob.P) := by
      rw [← integral_add_compl hEm ((env i).integrable_mul_of_mem (hlam_mem i k) hpHat_int)]
      refine congrArg₂ (· + ·) (setIntegral_congr_fun hEm fun h hh ↦ by simp [pHat, hh])
        (setIntegral_congr_fun hEm.compl fun h hh ↦ by simp [pHat, show h ∉ E from hh])
    rw [hpiece_int, h1, hcompl]
  have hzeta_bound : ∀ ⦃ζ⦄, ζ ∈ (env i).envelope →
      α * prob.negRiskNegF p i + (1 - α) * prob.negRiskNegF p' i - 2 * (ε / 3) ≤
        ∫ h, ζ h * prob.f (pHat h) h i ∂prob.P := by
    intro ζ hζ
    obtain ⟨k, hk⟩ := hlam_net i hζ
    have hk_mem := hlam_mem i k
    have hdiff_le : |(∫ h, ζ h * prob.f (pHat h) h i ∂prob.P) -
        (∫ h, lam i k h * prob.f (pHat h) h i ∂prob.P)| ≤ 2 * (ε / 3) := by
      have hint1 := (env i).integrable_mul_of_mem hζ hpHat_int
      have hint2 := (env i).integrable_mul_of_mem hk_mem hpHat_int
      have hprod_F : Integrable (fun h ↦ |ζ h - lam i k h| * |F i h|) prob.P := by
        refine Integrable.mono' ((hF_int i).abs.const_mul (2 * (env i).bound))
          ((((env i).measurable_of_mem hζ).sub
            ((env i).measurable_of_mem hk_mem)).norm.aestronglyMeasurable.mul
            (hF_int i).abs.aestronglyMeasurable) ?_
        filter_upwards [(env i).ae_abs_le_of_mem hζ, (env i).ae_abs_le_of_mem hk_mem]
          with h hx1 hx2
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (ζ h) (lam i k h)]) (abs_nonneg _)
      rw [← integral_sub hint1 hint2]
      calc |∫ h, (ζ h * prob.f (pHat h) h i - lam i k h * prob.f (pHat h) h i) ∂prob.P|
          ≤ ∫ h, |ζ h * prob.f (pHat h) h i - lam i k h * prob.f (pHat h) h i| ∂prob.P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ h, |ζ h - lam i k h| * |F i h| ∂prob.P := by
            refine integral_mono (hint1.sub hint2).abs hprod_F fun h ↦ ?_
            rw [← sub_mul, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            dsimp [F, pHat]; by_cases hh : h ∈ E
            · rw [switchPolicy_of_mem _ _ hh]
              exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)
            · rw [switchPolicy_of_notMem _ _ hh]
              exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)
        _ ≤ R i * (∫ h, |ζ h - lam i k h| ∂prob.P) + ε / 3 :=
            hR_bound i ((env i).measurable_of_mem hζ) ((env i).measurable_of_mem hk_mem)
              ((env i).ae_abs_le_of_mem hζ) ((env i).ae_abs_le_of_mem hk_mem)
        _ ≤ R i * ((ε / 3) / R i) + ε / 3 := by
            linarith [mul_le_mul_of_nonneg_left hk.le (hR_pos i).le]
        _ = 2 * (ε / 3) := by rw [mul_div_cancel₀ _ (hR_pos i).ne']; ring
    have hcomb_ge : α * prob.negRiskNegF p i + (1 - α) * prob.negRiskNegF p' i ≤
        ∫ h, lam i k h * prob.f (pHat h) h i ∂prob.P := by
      rw [hnet_split k]
      nlinarith [(hneg_eq (hp_int i)).symm ▸ (env i).neg_risk_neg_le_integral (hp_int i) hk_mem,
        (hneg_eq (hp'_int i)).symm ▸ (env i).neg_risk_neg_le_integral (hp'_int i) hk_mem,
        hα0, hα1]
    rw [abs_le] at hdiff_le; linarith [hdiff_le.1, hcomb_ge]
  have hsInf_ge : α * prob.negRiskNegF p i + (1 - α) * prob.negRiskNegF p' i - 2 * (ε / 3) ≤
      prob.negRiskNegF pHat i := by
    rw [hneg_eq hpHat_int, (env i).neg_risk_neg_eq_sInf]
    obtain ⟨ζ₀, hζ₀⟩ := (env i).envelope_nonempty
    exact le_csInf ⟨_, ζ₀, hζ₀, rfl⟩ fun _ ⟨ζ, hζ, hy⟩ ↦ hy ▸ hzeta_bound hζ
  linarith

/-- **$\varepsilon$-Approximate Risk-Concavity**: under `Assumption1` and
`RiskEnvelopesL1Compact`, $\boldsymbol{p}, \boldsymbol{p}' \in \Pi$, $\alpha \in [0, 1]$, and
$\varepsilon > 0$ admit $\hat{\boldsymbol{p}} \in \Pi$ satisfying $\varepsilon$-concavity of
$-\boldsymbol{\rho}(-\boldsymbol{f}(\cdot))$. -/
theorem exists_policy_approx_risk_concave (hassu : prob.Assumption1)
    (hl1 : prob.RiskEnvelopesL1Compact)
    {p p' : (Fin nH → ℝ) → (Fin np → ℝ)} (hp : p ∈ prob.policySet) (hp' : p' ∈ prob.policySet)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ pHat ∈ prob.policySet, ∀ i : Fin N,
      α * prob.negRiskNegF p i + (1 - α) * prob.negRiskNegF p' i - ε <
        prob.negRiskNegF pHat i := by
  have : IsProbabilityMeasure prob.P := hassu.isProbabilityMeasure
  have : IsAtomless prob.P := hassu.isAtomless_P
  exact prob.exists_policy_approx_risk_concave_of_decomposable hassu.decomposable_policySet
    hassu.integrable_f hl1 hp hp' hα0 hα1 hε

/-- Under `Assumption1` and `RiskEnvelopesL1Compact`, $\mathrm{cl}(\mathcal{C})$ is convex. -/
theorem convex_closure_utilityConstraintSet (hassu : prob.Assumption1)
    (hl1 : prob.RiskEnvelopesL1Compact) :
    Convex ℝ (closure prob.utilityConstraintSet) := by
  refine Convex.closure_of_forall_segment_subset_closure ?_
  intro u hu v hv α β hα0 hβ0 hαβ
  have hα1 : α ≤ 1 := by linarith
  obtain rfl : β = 1 - α := by linarith
  obtain ⟨x, hxX, p, hpP, hu0, hu1, hu2⟩ := (prob.mem_utilityConstraintSet_iff).mp hu
  obtain ⟨x', hx'X, p', hp'P, hv0, hv1, hv2⟩ := (prob.mem_utilityConstraintSet_iff).mp hv
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨pHat, hpHat, hpHat_risk⟩ :=
    prob.exists_policy_approx_risk_concave hassu hl1 hpP hp'P hα0 hα1 (half_pos hε)
  let xHat : Fin N → ℝ := α • x + (1 - α) • x'
  have hxHat : xHat ∈ prob.serviceSet :=
    hassu.convex_serviceSet hxX hx'X hα0 (sub_nonneg.mpr hα1) (by ring)
  let w : ℝ × (Fin ng → ℝ) × (Fin N → ℝ) :=
    (α * u.1 + (1 - α) * v.1,
     fun j ↦ α * u.2.1 j + (1 - α) * v.2.1 j,
     fun i ↦ α * u.2.2 i + (1 - α) * v.2.2 i - ε / 2)
  have hw_mem : w ∈ prob.utilityConstraintSet := by
    rw [prob.mem_utilityConstraintSet_iff]
    refine ⟨xHat, hxHat, pHat, hpHat, ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · have hconc := hassu.concave_g0.2 hxX hx'X hα0 (sub_nonneg.mpr hα1) (by ring)
      change α * prob.g0 x + (1 - α) * prob.g0 x' ≤ prob.g0 xHat at hconc
      dsimp only [w]; nlinarith [hu0, hv0, hconc, hα0, hα1]
    · have hconc := (hassu.concave_g j).2 hxX hx'X hα0 (sub_nonneg.mpr hα1) (by ring)
      change α * prob.g x j + (1 - α) * prob.g x' j ≤ prob.g xHat j at hconc
      dsimp only [w]; nlinarith [hu1 j, hv1 j, hconc, hα0, hα1]
    · change α * u.2.2 i + (1 - α) * v.2.2 i - ε / 2 ≤
        prob.negRiskNegF pHat i - (α * x i + (1 - α) * x' i)
      nlinarith [hu2 i, hv2 i, hpHat_risk i, hα0, hα1]
  refine ⟨w, hw_mem, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
  refine ⟨by simpa [w] using hε, ⟨fun _ ↦ by simpa [w] using hε, fun i ↦ ?_⟩⟩
  change |(α * u.2.2 i + (1 - α) * v.2.2 i) - (α * u.2.2 i + (1 - α) * v.2.2 i - ε / 2)| < ε
  rw [sub_sub_cancel, abs_of_pos (half_pos hε)]; linarith

/-- **Repaired Theorem 1 (`\label{thm:Main}`, `article.tex:235–240`; see
`README.md#formalization-notes`)**:
Under `Assumption1` and `RiskEnvelopesL1Compact`, `(RCP)` has zero duality gap
($\mathsf{P}^* = \mathsf{D}^*$) and optimal dual multipliers $(\boldsymbol{\lambda}^*,
\boldsymbol{\mu}^*) \ge \mathbf{0}$. -/
theorem thm_main_repaired (hassu : prob.Assumption1) (hl1 : prob.RiskEnvelopesL1Compact) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ prob.serviceSet, ∀ p ∈ prob.policySet,
        prob.lagrangian x p lam mu ≤ prob.primalOptVal) ∧
      prob.dualFun lam mu = prob.primalOptVal ∧
      prob.primalOptVal = prob.dualOptVal :=
  prob.thm_main_of_convex_closure hassu (prob.convex_closure_utilityConstraintSet hassu hl1)

/-- **Unconditional Theorem 1 for Singleton Dual Risk Envelopes (`article.tex:216`)**:
when every $\rho_i$ has a singleton dual risk envelope, `Assumption1` implies strong duality. -/
theorem thm_main_of_singleton_envelopes (hassu : prob.Assumption1)
    (hsing : ∀ i : Fin N, (prob.ρ i).HasSingletonDualEnvelope) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ prob.serviceSet, ∀ p ∈ prob.policySet,
        prob.lagrangian x p lam mu ≤ prob.primalOptVal) ∧
      prob.dualFun lam mu = prob.primalOptVal ∧
      prob.primalOptVal = prob.dualOptVal :=
  prob.thm_main_repaired hassu
    ((prob.riskEnvelopesL1Compact_iff).mpr fun i ↦ (hsing i).hasL1PrecompactDualEnvelope)

/-- **Unconditional Theorem 1 in the Risk-Neutral Expectation Setting (`article.tex:216`)**:
when $\rho_i = \mathbb{E}_{\mathrm{P}}$ for all $i$, `Assumption1` implies strong duality. -/
theorem thm_main_expectation (hassu : prob.Assumption1)
    (hexp : ∀ i : Fin N, prob.ρ i = expectationRisk prob.P) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ prob.serviceSet, ∀ p ∈ prob.policySet,
        prob.lagrangian x p lam mu ≤ prob.primalOptVal) ∧
      prob.dualFun lam mu = prob.primalOptVal ∧
      prob.primalOptVal = prob.dualOptVal :=
  prob.thm_main_of_singleton_envelopes hassu fun i ↦
    (hexp i).symm ▸ hasSingletonDualEnvelope_expectationRisk prob.P

end RiskConstrainedProgram

end Papers.arxiv_2312_01110
