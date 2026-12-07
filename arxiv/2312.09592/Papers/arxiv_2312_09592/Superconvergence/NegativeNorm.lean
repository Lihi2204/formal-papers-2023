module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_09592.BSplineKernel.DividedDiff
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.Spaces
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.SpatialRK
public import Papers.arxiv_2312_09592.Superconvergence.Projection
public import Papers.arxiv_2312_09592.Superconvergence.SemiDiscreteError
public import Papers.arxiv_2312_09592.Superconvergence.InterfaceTraces

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Divided-Difference DG Commutation and Dual Negative-Order Error Bounds

This module proves unconditionally under standard Lean axioms the uniform-mesh divided-difference
invariance of periodic linear advection discontinuous Galerkin solutions and the $O(h^{2p+1})$
backward-dual pairing estimate (`abs_integral_linearAdvection_dg_error_mul_le`) supporting
Theorem 3.1 (`\label{thm:pp}`) of Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial
Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v2`).

## Main declarations

- `sub_meshWidth_mem_periodicDGSpace`, `add_meshWidth_mem_periodicDGSpace`,
  `isSemiDiscreteLinearDGSolution_iterate_backwardStepDiff`,
  `linearAdvectionSol_iterate_backwardStepDiff`.
- `periodic_iterate_backwardStepDiff`, `contDiff_iterate_backwardStepDiff`,
  `iteratedDeriv_iterate_backwardStepDiff`.
- `dgDualErrorConst`, `dgDualErrorConst_nonneg`, `abs_integral_linearAdvection_dg_error_mul_le`.

## Source correspondence

- `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Section 3
  `\label{thm:pp}`, lines 180–185; Cockburn–Luskin–Shu–Süli 2003).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial Filter Set
open scoped Topology ContDiff Function Interval

namespace Papers.arxiv_2312_09592

/-! ### 1. Mesh-Step Translation and Divided-Difference Commutation for Semi-Discrete DG -/

lemma intervalIntegrable_dgSpace {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {q : ℝ → ℝ} (hq : q ∈ dgSpace a b N p) : IntervalIntegrable q volume a b := by
  have hone : (fun _ : ℝ ↦ (1 : ℝ)) ∈ dgSpace a b N 0 :=
    fun _ ↦ ⟨1, Polynomial.mem_degreeLE.mpr (by simp), fun _ _ ↦ by simp⟩
  exact (intervalIntegrable_dgSpace_mul hab hN hq hone).congr fun _ _ ↦ mul_one _

private lemma intervalIntegrable_sub_dgSpace_sq {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {w q : ℝ → ℝ} (hw : Continuous w) (hq : q ∈ dgSpace a b N p) :
    IntervalIntegrable (fun x ↦ (w x - q x) ^ 2) volume a b := by
  have h1 : Continuous (fun x ↦ (w x) ^ 2) := hw.pow 2
  have h2 := intervalIntegrable_mul_dgSpace hab hN (hw.intervalIntegrable a b) hq
  have h3 : IntervalIntegrable (fun x ↦ (q x) ^ 2) volume a b := by
    simpa [sq] using intervalIntegrable_dgSpace_mul hab hN hq hq
  exact (((h1.intervalIntegrable a b).sub (h2.const_mul 2)).add h3).congr fun _ _ ↦ by ring

private lemma leftTrace_add_const (u : ℝ → ℝ) (d x : ℝ) :
    leftTrace (fun y ↦ u (y + d)) x = leftTrace u (x + d) := by
  have hmap : Filter.map (fun y : ℝ ↦ y + d) (𝓝[<] x) = 𝓝[<] (x + d) := by
    have hpre : (Homeomorph.addRight d) '' Set.Iio x = Set.Iio (x + d) := by
      ext z; simp only [Set.mem_image, Homeomorph.coe_addRight, Set.mem_Iio]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by linarith, fun hz ↦ ⟨z - d, by linarith, sub_add_cancel z d⟩⟩
    have hm := (Homeomorph.addRight d).isEmbedding.map_nhdsWithin_eq (Set.Iio x) x
    rwa [hpre] at hm
  rw [leftTrace_def, leftTrace_def]
  dsimp only [Filter.limUnder]; rw [← hmap, Filter.map_map]; rfl

private lemma rightTrace_add_const (u : ℝ → ℝ) (d x : ℝ) :
    rightTrace (fun y ↦ u (y + d)) x = rightTrace u (x + d) := by
  have hmap : Filter.map (fun y : ℝ ↦ y + d) (𝓝[>] x) = 𝓝[>] (x + d) := by
    have hpre : (Homeomorph.addRight d) '' Set.Ioi x = Set.Ioi (x + d) := by
      ext z; simp only [Set.mem_image, Homeomorph.coe_addRight, Set.mem_Ioi]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by linarith, fun hz ↦ ⟨z - d, by linarith, sub_add_cancel z d⟩⟩
    have hm := (Homeomorph.addRight d).isEmbedding.map_nhdsWithin_eq (Set.Ioi x) x
    rwa [hpre] at hm
  rw [rightTrace_def, rightTrace_def]
  dsimp only [Filter.limUnder]; rw [← hmap, Filter.map_map]; rfl

private lemma comp_linear_mem_degreeLE {p : ℕ} {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ p)
    (d : ℝ) : P.comp (Polynomial.X + Polynomial.C d) ∈ Polynomial.degreeLE ℝ p := by
  rw [Polynomial.mem_degreeLE] at hP ⊢
  have hnd : P.natDegree ≤ p := Polynomial.natDegree_le_of_degree_le hP
  have hlin : (Polynomial.X + Polynomial.C d : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hcomp := Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left P.natDegree hlin).trans (by simpa using hnd))
  exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hcomp)

private lemma exists_pred_cell_shift {a b : ℝ} {N : ℕ} (hN : 0 < N) (j : Fin N) :
    ∃ (k : Fin N) (d : ℝ),
      meshNode a b N j.1 + d = meshNode a b N k.1 ∧
      meshNode a b N (j.1 + 1) + d = meshNode a b N (k.1 + 1) ∧
      (∀ {g : ℝ → ℝ}, Function.Periodic g (b - a) → ∀ x, g (x - meshWidth a b N) = g (x + d)) ∧
      (∀ {g : ℝ → ℝ}, Function.Periodic g (b - a) →
        ∀ x, g (x + d + meshWidth a b N) = g x) := by
  let h : ℝ := meshWidth a b N
  have hNh : (N : ℝ) * h = b - a := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [h]; rw [meshWidth_def, mul_div_cancel₀ _ hN0]
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · let k : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub hN
    refine ⟨k, (b - a) - h, ?_, ?_, fun hg x ↦ ?_, fun hg x ↦ ?_⟩
    · rw [hj0, meshNode_zero, meshNode_def]; dsimp only [k]; rw [hcast, sub_mul, hNh, one_mul]
    · rw [hj0, zero_add, meshNode_succ, meshNode_zero]; dsimp only [k]
      rw [Nat.sub_add_cancel hN, meshNode_self a b hN]; ring
    · simpa [h, show (x - meshWidth a b N) + (b - a) = x + ((b - a) - meshWidth a b N) by ring]
        using (hg (x - meshWidth a b N)).symm
    · dsimp only [h]; rw [show x + ((b - a) - meshWidth a b N) + meshWidth a b N =
        x + (b - a) by ring, hg x]
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    refine ⟨⟨m, by omega⟩, -h, ?_, ?_, fun _ x ↦ by dsimp only [h]; ring_nf,
      fun _ x ↦ by dsimp only [h]; ring_nf⟩
    · rw [hm_eq, meshNode_succ]; ring
    · rw [hm_eq, meshNode_succ a b N (m + 1)]; ring

lemma sub_meshWidth_mem_periodicDGSpace {a b : ℝ} {N p : ℕ} (hN : 0 < N)
    {w : ℝ → ℝ} (hw : w ∈ periodicDGSpace a b N p) :
    (fun x ↦ w (x - meshWidth a b N)) ∈ periodicDGSpace a b N p := by
  refine ⟨fun x ↦ by
      dsimp only; rw [show x + (b - a) - meshWidth a b N = (x - meshWidth a b N) + (b - a) by ring,
        hw.1], fun j ↦ ?_⟩
  obtain ⟨k, d, hn0, hn1, hper, _⟩ := exists_pred_cell_shift (a := a) (b := b) hN j
  refine ⟨(cellPoly hw.2 k).comp (Polynomial.X + Polynomial.C d),
    comp_linear_mem_degreeLE (cellPoly_mem_degreeLE hw.2 k) d, fun x hx ↦ ?_⟩
  rw [meshCellIco_def] at hx
  have hxk : x + d ∈ meshCellIco a b N k := by
    rw [meshCellIco_def, ← hn0, ← hn1]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  dsimp only; rw [hper hw.1 x, eqOn_cellPoly_meshCellIco hw.2 k hxk]; simp

lemma add_meshWidth_mem_periodicDGSpace {a b : ℝ} {N p : ℕ} (hN : 0 < N)
    {w : ℝ → ℝ} (hw : w ∈ periodicDGSpace a b N p) :
    (fun x ↦ w (x + meshWidth a b N)) ∈ periodicDGSpace a b N p := by
  let h : ℝ := meshWidth a b N
  let S : (ℝ → ℝ) → (ℝ → ℝ) := fun f x ↦ f (x - h)
  have hS : ∀ k : ℕ, S^[k] w ∈ periodicDGSpace a b N p ∧ ∀ x : ℝ, S^[k] w x = w (x - k * h) := by
    intro k; induction k with
    | zero => exact ⟨hw, fun x ↦ by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨sub_meshWidth_mem_periodicDGSpace hN ih.1, fun x ↦ ?_⟩
      dsimp only [S]; rw [ih.2 (x - h)]; congr 1; push_cast; ring
  obtain ⟨hm, heq⟩ := hS (N - 1)
  have hfn : (fun x ↦ w (x + h)) = S^[N - 1] w := by
    ext x; rw [heq x]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hNh : (N : ℝ) * h = b - a := by dsimp only [h]; rw [meshWidth_def, mul_div_cancel₀ _ hN0]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub hN
    rw [show x - ((N - 1 : ℕ) : ℝ) * h = (x + h) - (b - a) by rw [hcast, sub_mul, hNh]; ring]
    simpa [sub_add_cancel] using hw.1 (x + h - (b - a))
  rwa [hfn]

private lemma dgL2Proj_sub_meshWidth {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    {u₀ : ℝ → ℝ} (hu₀_per : Function.Periodic u₀ (b - a)) (hu₀ : Continuous u₀) :
    (dgL2Proj hab hN p (fun x ↦ u₀ (x - meshWidth a b N)) : ℝ → ℝ) =
      fun x ↦ (dgL2Proj hab hN p u₀ : ℝ → ℝ) (x - meshWidth a b N) := by
  let h : ℝ := meshWidth a b N
  let u_s : ℝ → ℝ := fun x ↦ u₀ (x - h)
  let q₁ : ℝ → ℝ := (dgL2Proj hab hN p u_s : ℝ → ℝ)
  let q₂ : ℝ → ℝ := fun x ↦ (dgL2Proj hab hN p u₀ : ℝ → ℝ) (x - h)
  have hq₁ : q₁ ∈ periodicDGSpace a b N p := (dgL2Proj hab hN p u_s).2
  have hq₂ : q₂ ∈ periodicDGSpace a b N p :=
    sub_meshWidth_mem_periodicDGSpace hN (dgL2Proj hab hN p u₀).2
  let δ : ℝ → ℝ := q₁ - q₂
  have hδ : δ ∈ periodicDGSpace a b N p := Submodule.sub_mem _ hq₁ hq₂
  have hus_c : Continuous u_s := hu₀.comp (continuous_id.sub continuous_const)
  have horth₁ := integral_sub_dgL2Proj_mul_eq_zero hab hN p (hus_c.intervalIntegrable a b) hδ
  have horth₂ : (∫ x in a..b, (u_s x - q₂ x) * δ x) = 0 := by
    let δ_p : ℝ → ℝ := fun y ↦ δ (y + h)
    have hδp : δ_p ∈ periodicDGSpace a b N p := add_meshWidth_mem_periodicDGSpace hN hδ
    let g : ℝ → ℝ := fun y ↦ (u₀ y - (dgL2Proj hab hN p u₀ : ℝ → ℝ) y) * δ_p y
    have hg_per : Function.Periodic g (b - a) := fun y ↦ by
      dsimp only [g]; rw [hu₀_per y, (dgL2Proj hab hN p u₀).2.1 y, hδp.1 y]
    have hfn : (fun x ↦ (u_s x - q₂ x) * δ x) = fun x ↦ g (x + -h) := by
      ext x; dsimp only [u_s, q₂, g, δ_p]
      rw [show x + -h + h = x by ring, show x - h = x + -h by ring]
    rw [hfn, intervalIntegral_periodic_shift_eq hg_per (-h)]
    exact integral_sub_dgL2Proj_mul_eq_zero hab hN p (hu₀.intervalIntegrable a b) hδp
  have hi₁ := intervalIntegrable_mul_dgSpace hab hN
    ((hus_c.intervalIntegrable a b).sub (intervalIntegrable_dgSpace hab hN hq₁.2)) hδ.2
  have hi₂ := intervalIntegrable_mul_dgSpace hab hN
    ((hus_c.intervalIntegrable a b).sub (intervalIntegrable_dgSpace hab hN hq₂.2)) hδ.2
  have hδ_sq : (∫ x in a..b, (δ x) ^ 2) = 0 := by
    have hsub := intervalIntegral.integral_sub hi₂ hi₁
    rw [horth₂, horth₁, sub_zero] at hsub
    exact (intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [δ, Pi.sub_apply]; ring).trans hsub
  let d := (dgModalEquiv hab hN p).symm ⟨δ, hδ⟩
  have hd_eq : (dgModalEquiv hab hN p d : ℝ → ℝ) = δ :=
    congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply ⟨δ, hδ⟩)
  have hd_norm : ‖d‖ ^ 2 = 0 := by rw [← integral_dgModalEquiv_sq hab hN p d, hd_eq, hδ_sq]
  have hδ0 : δ = 0 := by
    rw [← hd_eq, norm_eq_zero.mp (sq_eq_zero_iff.mp hd_norm), map_zero, Submodule.coe_zero]
  ext x; exact sub_eq_zero.mp (congrFun hδ0 x)

private lemma dgCellSpatialForm_shift_eq {c a b : ℝ} {N : ℕ} {u v : ℝ → ℝ} (s : ℝ)
    (j k : Fin N) (hj0 : meshNode a b N j.1 + s = meshNode a b N k.1)
    (hj1 : meshNode a b N (j.1 + 1) + s = meshNode a b N (k.1 + 1)) :
    dgCellSpatialForm (fun z ↦ c * z) |c| a b N (fun x ↦ u (x + s)) (fun x ↦ v (x + s)) j =
      dgCellSpatialForm (fun z ↦ c * z) |c| a b N u v k := by
  simp only [dgCellSpatialForm_def]
  simp_rw [fun x ↦ deriv_comp_add_right_eq v s x]
  have hint := intervalIntegral.integral_comp_add_right (fun y ↦ c * u y * deriv v y) s
    (a := meshNode a b N j.1) (b := meshNode a b N (j.1 + 1))
  rw [hj0, hj1] at hint
  rw [hint, leftTrace_add_const, rightTrace_add_const, leftTrace_add_const,
    leftTrace_add_const, rightTrace_add_const, rightTrace_add_const, hj0, hj1]

private lemma satisfiesDGWeakForm_sub_meshWidth {c a b : ℝ} {N p : ℕ}
    (hN : 0 < N) {u du : ℝ → ℝ}
    (hwf : SatisfiesDGWeakForm (fun z ↦ c * z) |c| a b N p u du) :
    SatisfiesDGWeakForm (fun z ↦ c * z) |c| a b N p
      (fun x ↦ u (x - meshWidth a b N)) (fun x ↦ du (x - meshWidth a b N)) := by
  let h : ℝ := meshWidth a b N
  refine ⟨sub_meshWidth_mem_periodicDGSpace hN hwf.1,
    sub_meshWidth_mem_periodicDGSpace hN hwf.2.1, fun v hv j ↦ ?_⟩
  let v_p : ℝ → ℝ := fun y ↦ v (y + h)
  have hvp : v_p ∈ periodicDGSpace a b N p := add_meshWidth_mem_periodicDGSpace hN hv
  obtain ⟨k, d, hn0, hn1, hper, hper_inv⟩ := exists_pred_cell_shift (a := a) (b := b) hN j
  have hu_eq : (fun x ↦ u (x - h)) = fun x ↦ u (x + d) := funext (hper hwf.1.1)
  have hdu_eq : (fun x ↦ du (x - h)) = fun x ↦ du (x + d) := funext (hper hwf.2.1.1)
  have hv_eq : v = fun x ↦ v_p (x + d) := funext fun x ↦ (hper_inv hv.1 x).symm
  rw [hu_eq, hdu_eq]
  have hlhs : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), du (x + d) * v x) =
      ∫ y in (meshNode a b N k.1)..(meshNode a b N (k.1 + 1)), du y * v_p y := by
    have hfn : (fun x ↦ du (x + d) * v x) = fun x ↦ du (x + d) * v_p (x + d) := by
      ext x; rw [← congrFun hv_eq x]
    rw [hfn, intervalIntegral.integral_comp_add_right (fun y ↦ du y * v_p y) d, hn0, hn1]
  have hrhs : dgCellSpatialForm (fun z ↦ c * z) |c| a b N (fun x ↦ u (x + d)) v j =
      dgCellSpatialForm (fun z ↦ c * z) |c| a b N u v_p k := by
    conv_lhs => rw [hv_eq]
    exact dgCellSpatialForm_shift_eq d j k hn0 hn1
  rw [hlhs, hrhs]; exact hwf.2.2 v_p hvp k

private lemma isSemiDiscreteLinearDGSolution_sub_meshWidth {c a b : ℝ} {hab : a < b}
    {N : ℕ} {hN : 0 < N} {p : ℕ} {T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_per : Function.Periodic u₀ (b - a)) (hu₀ : Continuous u₀) {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    IsSemiDiscreteLinearDGSolution c a b hab N hN p T
      (fun x ↦ u₀ (x - meshWidth a b N)) (fun x t ↦ u_h (x - meshWidth a b N) t) := by
  rcases hsol with ⟨hT, hu0, du_h, hweak⟩
  refine ⟨hT, fun x ↦ ?_, fun x t ↦ du_h (x - meshWidth a b N) t, fun t ht ↦
    ⟨fun x ↦ (hweak t ht).1 (x - meshWidth a b N), satisfiesDGWeakForm_sub_meshWidth hN
      (hweak t ht).2⟩⟩
  rw [dgL2Proj_sub_meshWidth hab hN p hu₀_per hu₀]; exact hu0 (x - meshWidth a b N)

private lemma isSemiDiscreteLinearDGSolution_backwardStepDiff {c a b : ℝ} {hab : a < b}
    {N : ℕ} {hN : 0 < N} {p : ℕ} {T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_per : Function.Periodic u₀ (b - a)) (hu₀ : Continuous u₀) {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    IsSemiDiscreteLinearDGSolution c a b hab N hN p T
      (backwardStepDiff (meshWidth a b N) u₀)
      (fun x t ↦ backwardStepDiff (meshWidth a b N) (fun y ↦ u_h y t) x) := by
  let h : ℝ := meshWidth a b N
  have hsol_s := isSemiDiscreteLinearDGSolution_sub_meshWidth hu₀_per hu₀ hsol
  rcases hsol with ⟨hT, hu0, du_h, hweak⟩
  rcases hsol_s with ⟨_, hu0_s, du_s, hweak_s⟩
  refine ⟨hT, fun x ↦ ?_, fun x t ↦ (du_h x t - du_s x t) / h, fun t ht ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · dsimp only [h] at hu0_s ⊢
    rw [backwardStepDiff_apply, hu0 x, hu0_s x, dgL2Proj_apply, dgL2Proj_apply, dgL2Proj_apply,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    have hus_c : Continuous (fun y ↦ u₀ (y - h)) := hu₀.comp (continuous_id.sub continuous_const)
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hm := (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2
    have hi₁ := intervalIntegrable_mul_dgSpace hab hN (hu₀.intervalIntegrable a b) hm
    have hi₂ := intervalIntegrable_mul_dgSpace hab hN (hus_c.intervalIntegrable a b) hm
    have hfn : (fun y ↦ backwardStepDiff h u₀ y * dgModalBasisFun a b N p hN idx y) =
        fun y ↦ (1 / h) * (u₀ y * dgModalBasisFun a b N p hN idx y -
          u₀ (y - h) * dgModalBasisFun a b N p hN idx y) := by
      ext y; rw [backwardStepDiff_apply]; ring
    rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi₁ hi₂]; ring
  · exact (((hweak t ht).1 x).sub ((hweak_s t ht).1 x)).div_const h
  · obtain ⟨_, hu₁, hdu₁, hwf₁⟩ := hweak t ht
    obtain ⟨_, hu₂, hdu₂, hwf₂⟩ := hweak_s t ht
    have hu_eq : (fun x ↦ backwardStepDiff h (fun y ↦ u_h y t) x) =
        (1 / h) • ((fun x ↦ u_h x t) - fun x ↦ u_h (x - h) t) := by
      ext x; rw [backwardStepDiff_apply]
      dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hdu_eq : (fun x ↦ (du_h x t - du_s x t) / h) =
        (1 / h) • ((fun x ↦ du_h x t) - fun x ↦ du_s x t) := by
      ext x; dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hu_eq, hdu_eq]
    refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hu₁ hu₂),
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hdu₁ hdu₂), fun v hv j ↦ ?_⟩
    have hi₁ := intervalIntegrable_dgSpace_mul_on_cell hab hdu₁.2 hv.2 j
    have hi₂ := intervalIntegrable_dgSpace_mul_on_cell hab hdu₂.2 hv.2 j
    have hfn : (fun x ↦ ((1 / h) • ((fun y ↦ du_h y t) - fun y ↦ du_s y t)) x * v x) =
        fun x ↦ (1 / h) * (du_h x t * v x - du_s x t * v x) := by
      ext x; dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi₁ hi₂,
      hwf₁ v hv j, hwf₂ v hv j]
    have hdv := intervalIntegrable_deriv_dgSpace_on_cell hab hv.2 j
    have hj_i₁ : IntervalIntegrable (fun x ↦ c * u_h x t * deriv v x) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (intervalIntegrable_mul_dgSpace_on_cell hab j hdv hu₁.2).const_mul c
    have hj_i₂ : IntervalIntegrable (fun x ↦ c * u_h (x - h) t * deriv v x) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (intervalIntegrable_mul_dgSpace_on_cell hab j hdv hu₂.2).const_mul c
    have htr₁ := hasMeshNodeTraces_of_mem_periodicDGSpace hab hN hu₁
    have htr₂ := hasMeshNodeTraces_of_mem_periodicDGSpace hab hN hu₂
    rw [dgCellSpatialForm_linear_smul_left (1 / h) j (hasMeshNodeTraces_sub htr₁ htr₂),
      dgCellSpatialForm_linear_sub_left j htr₁ htr₂ hj_i₁ hj_i₂]

/-! ### 2. Iterated Divided-Difference Regularity and Commutation -/

lemma periodic_iterate_backwardStepDiff (α : ℕ) (h : ℝ) {g : ℝ → ℝ} {L : ℝ}
    (hg : Function.Periodic g L) : Function.Periodic ((backwardStepDiff h)^[α] g) L := by
  induction α with
  | zero => exact hg
  | succ α ih =>
    intro x
    rw [Function.iterate_succ_apply', backwardStepDiff_apply, backwardStepDiff_apply,
      show x + L - h = (x - h) + L by ring, ih x, ih (x - h)]

lemma contDiff_iterate_backwardStepDiff (α : ℕ) (h : ℝ) {k : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ k g) : ContDiff ℝ k ((backwardStepDiff h)^[α] g) := by
  induction α with
  | zero => exact hg
  | succ α ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.sub (ih.comp (contDiff_id.sub contDiff_const))).div_const h

lemma linearAdvectionSol_iterate_backwardStepDiff (α : ℕ) (c h : ℝ) (u₀ : ℝ → ℝ) (t : ℝ) :
    (backwardStepDiff h)^[α] (fun x ↦ linearAdvectionSol c u₀ x t) =
      fun x ↦ linearAdvectionSol c ((backwardStepDiff h)^[α] u₀) x t := by
  induction α with
  | zero => rfl
  | succ α ih =>
    ext x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', backwardStepDiff_apply,
      ih]
    simp only [linearAdvectionSol_apply, backwardStepDiff_apply,
      show x - h - c * t = x - c * t - h by ring]

/-- Uniform-mesh commutation of `IsSemiDiscreteLinearDGSolution` with any iterate
`(backwardStepDiff (meshWidth a b N))^[α]`. -/
theorem isSemiDiscreteLinearDGSolution_iterate_backwardStepDiff (α : ℕ) {c a b : ℝ} {hab : a < b}
    {N : ℕ} {hN : 0 < N} {p : ℕ} {T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_per : Function.Periodic u₀ (b - a)) (hu₀ : Continuous u₀) {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    IsSemiDiscreteLinearDGSolution c a b hab N hN p T
      ((backwardStepDiff (meshWidth a b N))^[α] u₀)
      (fun x t ↦ (backwardStepDiff (meshWidth a b N))^[α] (fun y ↦ u_h y t) x) := by
  induction α with
  | zero => exact hsol
  | succ α ih =>
    have hc : Continuous ((backwardStepDiff (meshWidth a b N))^[α] u₀) :=
      (contDiff_iterate_backwardStepDiff α _ (contDiff_zero.mpr hu₀)).continuous
    simpa only [Function.iterate_succ_apply'] using isSemiDiscreteLinearDGSolution_backwardStepDiff
      (periodic_iterate_backwardStepDiff α (meshWidth a b N) hu₀_per) hc ih

private lemma deriv_iterate_backwardStepDiff (α : ℕ) (h : ℝ) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) :
    deriv ((backwardStepDiff h)^[α] g) = (backwardStepDiff h)^[α] (deriv g) ∧
      Differentiable ℝ ((backwardStepDiff h)^[α] g) := by
  induction α with
  | zero => exact ⟨rfl, hg⟩
  | succ α ih =>
    obtain ⟨ih_eq, ih_diff⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih_eq]
    refine ⟨funext fun x ↦ ?_, fun x ↦ ((ih_diff x).sub
      ((ih_diff (x - h)).comp x (differentiableAt_id.sub (differentiableAt_const h)))).div_const h⟩
    have hd2 : HasDerivAt (fun y ↦ (backwardStepDiff h)^[α] g (y - h))
        (deriv ((backwardStepDiff h)^[α] g) (x - h)) x := by
      simpa [Function.comp_def] using
        (ih_diff (x - h)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const h)
    exact (((ih_diff x).hasDerivAt.sub hd2).div_const h).deriv

lemma iteratedDeriv_iterate_backwardStepDiff (α : ℕ) (h : ℝ) :
    ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiff ℝ k g →
      iteratedDeriv k ((backwardStepDiff h)^[α] g) =
        (backwardStepDiff h)^[α] (iteratedDeriv k g)
  | 0, _, _ => rfl
  | k + 1, g, hg => by
    have hg_succ : ContDiff ℝ ((k : ℕ) + 1) g := by simpa using hg
    have hg_diff : Differentiable ℝ g := hg_succ.differentiable (by positivity)
    have hdg : ContDiff ℝ k (deriv g) := ((contDiff_succ_iff_deriv (n := k)).mp hg_succ).2.2
    rw [iteratedDeriv_succ', iteratedDeriv_succ', (deriv_iterate_backwardStepDiff α h hg_diff).1,
      iteratedDeriv_iterate_backwardStepDiff α h k hdg]

/-! ### 3. Backward Dual Advection $O(h^{2p+1})$ Pairing Estimate -/

private lemma integral_sub_dgL2Proj_sq_le_of_contDiff_deg {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) (p : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ (p : ℕ) w) :
    (∫ x in a..b, (w x - (dgL2Proj hab hN p w : ℝ → ℝ) x) ^ 2) ≤
      (meshWidth a b N) ^ (2 * p) * ∫ x in a..b, (iteratedDeriv p w x) ^ 2 := by
  rcases p with _ | m
  · simp only [Nat.mul_zero, pow_zero, one_mul, iteratedDeriv_zero]
    have hw_c : Continuous w := contDiff_zero.mp hw
    let q : ℝ → ℝ := (dgL2Proj hab hN 0 w : ℝ → ℝ)
    have hq_mem := (dgL2Proj hab hN 0 w).2
    have hq_sq : IntervalIntegrable (fun x ↦ (q x) ^ 2) volume a b := by
      simpa [sq] using intervalIntegrable_dgSpace_mul hab hN hq_mem.2 hq_mem.2
    have hwq := intervalIntegrable_mul_dgSpace hab hN (hw_c.intervalIntegrable a b) hq_mem.2
    have horth := integral_sub_dgL2Proj_mul_eq_zero hab hN 0 (hw_c.intervalIntegrable a b) hq_mem
    have hdiff_sq := intervalIntegrable_sub_dgSpace_sq hab hN hw_c hq_mem.2
    have horth_i : IntervalIntegrable (fun x ↦ (w x - q x) * q x) volume a b :=
      (hwq.sub hq_sq).congr fun _ _ ↦ by ring
    have hpyth : (∫ x in a..b, (w x) ^ 2) =
        (∫ x in a..b, (w x - q x) ^ 2) + ∫ x in a..b, (q x) ^ 2 := by
      have hfn : (fun x ↦ (w x) ^ 2) =
          fun x ↦ ((w x - q x) ^ 2 + 2 * ((w x - q x) * q x)) + (q x) ^ 2 := by ext x; ring
      rw [hfn, intervalIntegral.integral_add (hdiff_sq.add (horth_i.const_mul 2)) hq_sq,
        intervalIntegral.integral_add hdiff_sq (horth_i.const_mul 2),
        intervalIntegral.integral_const_mul, horth, mul_zero, add_zero]
    have hnn : 0 ≤ ∫ x in a..b, (q x) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg (q x)
    change (∫ x in a..b, (w x - q x) ^ 2) ≤ _; linarith
  · have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
    have hcd_iter : Continuous (fun x ↦ (iteratedDeriv (m + 1) w x) ^ 2) :=
      (hw.continuous_iteratedDeriv (m + 1) (by exact_mod_cast le_rfl)).pow 2
    have hdiff_sq := intervalIntegrable_sub_dgSpace_sq hab hN hw.continuous
      (dgL2Proj hab hN (m + 1) w).2.2
    rw [intervalIntegral_add_cells a b hN
        (fun j ↦ intervalIntegrable_on_cell_of_ab hab hN hdiff_sq j),
      intervalIntegral_add_cells a b hN (fun j ↦ hcd_iter.intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdeg_m : cellTaylorPoly m w (meshNode a b N j.1) ∈ Polynomial.degreeLE ℝ (m + 1) :=
      Polynomial.degreeLE_mono (WithBot.coe_le_coe.mpr (Nat.le_succ m))
        (cellTaylorPoly_mem_degreeLE m w (meshNode a b N j.1))
    have hbest := (cell_integral_sub_dgL2Proj_sq_le_poly hab hN (m + 1) hw.continuous j hdeg_m).1
    have htay := integral_sub_cellTaylorPoly_sq_le m hw hdx.le (x₀ := meshNode a b N j.1)
    rw [← meshNode_succ] at htay; exact hbest.trans htay

/-- Explicit degree-dependent constant for the $O(h^{2p+1})$ backward-dual superconvergence
estimate. -/
def dgDualErrorConst (p : ℕ) : ℝ :=
  Real.sqrt (dgAdvectionErrorConst p) * (2 + Real.sqrt (2 * (1 + legendreDerivConst p))) +
    2 * Real.sqrt (dgAdvectionTraceConst p * (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)))

lemma dgDualErrorConst_nonneg (p : ℕ) : 0 ≤ dgDualErrorConst p := by
  have := legendreDerivConst_nonneg p
  dsimp only [dgDualErrorConst]; positivity

private lemma hasDerivAt_modal_dgL2Proj_shift {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (α β t₀ : ℝ) :
    HasDerivAt
      (fun s ↦ (dgModalEquiv hab hN p).symm (dgL2Proj hab hN p (fun x ↦ w (x + α * s + β))))
      ((dgModalEquiv hab hN p).symm
        (dgL2Proj hab hN p (fun x ↦ α * deriv w (x + α * t₀ + β)))) t₀ := by
  have hdw_c : Continuous (deriv w) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp (by simpa using hw)).2.2.continuous
  refine hasDerivAt_euclidean_of_coord fun idx ↦ ?_
  let jk := finProdFinEquiv.symm idx
  have hcoord : ∀ g : ℝ → ℝ, Continuous g →
      ((dgModalEquiv hab hN p).symm (dgL2Proj hab hN p g)) idx =
        ∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
          g x * (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x := fun g hg ↦ by
    have hsymm : ((dgModalEquiv hab hN p).symm (dgL2Proj hab hN p g)) idx =
        ∫ x in a..b, g x * dgModalBasisFun a b N p hN idx x := by
      rw [dgL2Proj_def, (dgModalEquiv hab hN p).symm_apply_apply]
    rw [hsymm]
    have hm := (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2
    have hi := intervalIntegrable_mul_dgSpace hab hN (hg.intervalIntegrable a b) hm
    rw [intervalIntegral_add_cells a b hN (fun j ↦ intervalIntegrable_on_cell_of_ab hab hN hi j),
      Finset.sum_eq_single jk.1]
    · rw [intervalIntegral_eq_eval_cellPoly hab hm jk.1 (fun x y ↦ g x * y)]
      have hcp := cellPoly_dgModalBasisFun hab hN idx jk.1
      simp only [jk, ↓reduceIte] at hcp; rw [hcp]
    · intro i _ hij
      rw [intervalIntegral_eq_eval_cellPoly hab hm i (fun x y ↦ g x * y)]
      have hcp := cellPoly_dgModalBasisFun hab hN idx i
      simp only [jk, hij, ↓reduceIte] at hcp; rw [hcp]; simp
    · intro hj; exact absurd (Finset.mem_univ jk.1) hj
  have hfun : (fun s ↦ ((dgModalEquiv hab hN p).symm
        (dgL2Proj hab hN p (fun x ↦ w (x + α * s + β)))) idx) =
      fun s ↦ ∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
        w (x + α * s + β) * (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x :=
    funext fun s ↦ hcoord _ (by fun_prop)
  rw [hfun, hcoord (fun x ↦ α * deriv w (x + α * t₀ + β)) (by fun_prop)]
  exact hasDerivAt_cell_integral_shift hw (dgCellLegendrePoly a b N jk.1 jk.2.1).continuous
    α β (meshNode a b N jk.1.1) (meshNode a b N (jk.1.1 + 1)) t₀

private lemma fin_sum_mul_le_sqrt_mul {n : ℕ} (A B : Fin n → ℝ)
    (hAB : ∀ j, 0 ≤ A j * B j) {CA CB K : ℝ} (hCA : 0 ≤ CA) (hK : 0 ≤ K)
    (hA : ∑ j, (A j) ^ 2 ≤ CA) (hB : ∑ j, (B j) ^ 2 ≤ CB) (hsq : K ^ 2 = CA * CB) :
    ∑ j, A j * B j ≤ K := by
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ hAB j), ← Real.sqrt_sq hK]
  refine Real.sqrt_le_sqrt ?_; rw [hsq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B).trans
    (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hCA)

private lemma sqrt_le_of_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y := by
  rw [← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt h

/-- Backward-dual $O(h^{2p+1})$ superconvergence pairing estimate: for any $(b - a)$-periodic
$w_0 \in C^{p+2}$, semi-discrete DG solution $w_h$ on $[0, T]$, and $(b - a)$-periodic test function
$\varphi_T \in C^{p+1}$,
$\bigl|\int_a^b (u(x, T) - w_h(x, T)) \varphi_T(x)\,dx\bigr| \le
  C_{\mathrm{dual}}(p)\,(b - a + |c|\,T)\, h^{2p+1}
  \bigl(\|w_0^{(p+1)}\|_{L^2}^2 + c^2 T^2 \|w_0^{(p+2)}\|_{L^2}^2\bigr)^{1/2}
  \|\varphi_T^{(p+1)}\|_{L^2}$. -/
theorem abs_integral_linearAdvection_dg_error_mul_le (c : ℝ) {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (p : ℕ) {T : ℝ} {w₀ : ℝ → ℝ}
    (hw₀_per : Function.Periodic w₀ (b - a)) (hw₀ : ContDiff ℝ ((p + 2 : ℕ)) w₀)
    {w_h : ℝ → ℝ → ℝ} (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T w₀ w_h)
    {φ_T : ℝ → ℝ} (hφ_per : Function.Periodic φ_T (b - a))
    (hφ : ContDiff ℝ ((p + 1 : ℕ)) φ_T) :
    |∫ x in a..b, (linearAdvectionSol c w₀ x T - w_h x T) * φ_T x| ≤
      dgDualErrorConst p * (b - a + |c| * T) * (meshWidth a b N) ^ (2 * p + 1) *
        Real.sqrt ((∫ x in a..b, (iteratedDeriv (p + 1) w₀ x) ^ 2) +
          c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (p + 2) w₀ x) ^ 2) *
        Real.sqrt (∫ x in a..b, (iteratedDeriv (p + 1) φ_T x) ^ 2) := by
  have hT : 0 ≤ T := hsol.1
  obtain ⟨cm, hcm0, hw_h_eq, hcm_ode⟩ :=
    exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  let h : ℝ := meshWidth a b N
  have hh : 0 < h := meshWidth_pos hab hN
  have hh_le_L : h ≤ b - a := div_le_self (sub_pos.mpr hab).le (by exact_mod_cast hN)
  have hw₀_1 : ContDiff ℝ 1 w₀ := hw₀.of_le (by exact_mod_cast (show 1 ≤ p + 2 by omega))
  have hφ_1 : ContDiff ℝ 1 φ_T := hφ.of_le (by exact_mod_cast (show 1 ≤ p + 1 by omega))
  have hdφ_p : ContDiff ℝ (p : ℕ) (deriv φ_T) :=
    ((contDiff_succ_iff_deriv (n := p)).mp (by simpa using hφ)).2.2
  have hper_it : Function.Periodic (fun z ↦ (iteratedDeriv (p + 1) φ_T z) ^ 2) (b - a) :=
    fun z ↦ congrArg (· ^ 2) (periodic_iteratedDeriv (p + 1) hφ_per z)
  let E_w : ℝ := (∫ x in a..b, (iteratedDeriv (p + 1) w₀ x) ^ 2) +
    c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (p + 2) w₀ x) ^ 2
  let E_φ : ℝ := ∫ x in a..b, (iteratedDeriv (p + 1) φ_T x) ^ 2
  have hEw_nn : 0 ≤ E_w := add_nonneg
    (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _))
  have hEφ_nn : 0 ≤ E_φ := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  let R_w : ℝ := Real.sqrt E_w
  let R_φ : ℝ := Real.sqrt E_φ
  let u : ℝ → ℝ → ℝ := fun x s ↦ w₀ (x + (-c) * s + 0)
  let u_dot : ℝ → ℝ → ℝ := fun x s ↦ (-c) * deriv w₀ (x + (-c) * s + 0)
  let ψ : ℝ → ℝ → ℝ := fun x s ↦ φ_T (x + (-c) * s + c * T)
  let ψ_dot : ℝ → ℝ → ℝ := fun x s ↦ (-c) * deriv φ_T (x + (-c) * s + c * T)
  let π_u := fun s ↦ (dgModalEquiv hab hN p).symm (dgL2Proj hab hN p (fun x ↦ u x s))
  let π_u_dot := fun s ↦ (dgModalEquiv hab hN p).symm (dgL2Proj hab hN p (fun x ↦ u_dot x s))
  let π_ψ := fun s ↦ (dgModalEquiv hab hN p).symm (dgL2Proj hab hN p (fun x ↦ ψ x s))
  let π_ψ_dot := fun s ↦ (dgModalEquiv hab hN p).symm (dgL2Proj hab hN p (fun x ↦ ψ_dot x s))
  let H : ℝ → ℝ := fun s ↦ inner ℝ (π_u s - cm s) (π_ψ s)
  have hH0 : H 0 = 0 := by
    have hu0_fn : (fun x ↦ u x 0) = w₀ := by ext x; simp [u]
    have hπ0 : π_u 0 = cm 0 := by rw [hcm0]; dsimp only [π_u]; rw [hu0_fn]; rfl
    simp [H, hπ0]
  have hinner_proj : ∀ (g : ℝ → ℝ), Continuous g → ∀ d : EuclideanSpace ℝ (Fin (N * (p + 1))),
      inner ℝ ((dgModalEquiv hab hN p).symm (dgL2Proj hab hN p g)) d =
        ∫ x in a..b, g x * (dgModalEquiv hab hN p d : ℝ → ℝ) x := fun g hg d ↦ by
    rw [← integral_dgModalEquiv_mul hab hN p _ d, (dgModalEquiv hab hN p).apply_symm_apply]
    have hvd := (dgModalEquiv hab hN p d).2
    have horth := integral_sub_dgL2Proj_mul_eq_zero hab hN p (hg.intervalIntegrable a b) hvd
    have hi₁ := intervalIntegrable_mul_dgSpace hab hN (hg.intervalIntegrable a b) hvd.2
    have hi₂ := intervalIntegrable_dgSpace_mul hab hN (dgL2Proj hab hN p g).2.2 hvd.2
    rw [show (fun x ↦ (g x - (dgL2Proj hab hN p g : ℝ → ℝ) x) *
          (dgModalEquiv hab hN p d : ℝ → ℝ) x) =
        fun x ↦ g x * (dgModalEquiv hab hN p d : ℝ → ℝ) x -
          (dgL2Proj hab hN p g : ℝ → ℝ) x * (dgModalEquiv hab hN p d : ℝ → ℝ) x by ext x; ring,
      intervalIntegral.integral_sub hi₁ hi₂] at horth
    linarith
  have hHT : H T = ∫ x in a..b,
      (linearAdvectionSol c w₀ x T - w_h x T) * (dgL2Proj hab hN p φ_T : ℝ → ℝ) x := by
    have hψT : (fun x ↦ ψ x T) = φ_T := by ext x; dsimp only [ψ]; ring_nf
    have huT : ∀ x, u x T = linearAdvectionSol c w₀ x T := fun x ↦ by
      rw [linearAdvectionSol_apply]; dsimp only [u]; ring_nf
    have hπψT : (dgModalEquiv hab hN p (π_ψ T) : ℝ → ℝ) = (dgL2Proj hab hN p φ_T : ℝ → ℝ) := by
      dsimp only [π_ψ]; rw [hψT, (dgModalEquiv hab hN p).apply_symm_apply]
    have huT_c : Continuous (fun x ↦ u x T) := by dsimp only [u]; fun_prop
    dsimp only [H]
    rw [inner_sub_left, hinner_proj (fun x ↦ u x T) huT_c (π_ψ T),
      ← integral_dgModalEquiv_mul hab hN p (cm T) (π_ψ T), hπψT,
      ← intervalIntegral.integral_sub (intervalIntegrable_mul_dgSpace hab hN
        (huT_c.intervalIntegrable a b) (dgL2Proj hab hN p φ_T).2.2)
        (intervalIntegrable_dgSpace_mul hab hN (dgModalEquiv hab hN p (cm T)).2.2
          (dgL2Proj hab hN p φ_T).2.2)]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [huT x, ← hw_h_eq T ⟨hT, le_rfl⟩ x]; ring
  let M_rate : ℝ := dgDualErrorConst p * |c| * h ^ (2 * p + 1) * R_w * R_φ
  have hH_deriv_bound : ∀ s ∈ Set.Icc 0 T,
      ∃ dHs : ℝ, HasDerivAt H dHs s ∧ |dHs| ≤ M_rate := fun s hs ↦ by
    have hd_u := hasDerivAt_modal_dgL2Proj_shift hab hN p hw₀_1 (-c) 0 s
    have hd_ψ := hasDerivAt_modal_dgL2Proj_shift hab hN p hφ_1 (-c) (c * T) s
    refine ⟨_, (hd_u.sub (hcm_ode s hs)).inner ℝ hd_ψ, ?_⟩
    let d_s : ℝ := (-c) * s + c * T
    let u_s : ℝ → ℝ := fun x ↦ linearAdvectionSol c w₀ x s
    let uh_s : ℝ → ℝ := (dgModalEquiv hab hN p (cm s) : ℝ → ℝ)
    let e_s : ℝ → ℝ := fun x ↦ u_s x - uh_s x
    let ψ_s : ℝ → ℝ := fun x ↦ φ_T (x + d_s)
    let ψd_s : ℝ → ℝ := fun x ↦ (-c) * deriv φ_T (x + d_s)
    have hψ_fn : (fun x ↦ ψ x s) = ψ_s := by ext x; dsimp only [ψ, ψ_s, d_s]; ring_nf
    have hψd_fn : (fun x ↦ ψ_dot x s) = ψd_s := by ext x; dsimp only [ψ_dot, ψd_s, d_s]; ring_nf
    let vh_s : ℝ → ℝ := (dgL2Proj hab hN p ψ_s : ℝ → ℝ)
    let vhd_s : ℝ → ℝ := (dgL2Proj hab hN p ψd_s : ℝ → ℝ)
    have hus_c : Continuous u_s := by
      have : u_s = fun x ↦ w₀ (x - c * s) := funext fun x ↦ linearAdvectionSol_apply c w₀ x s
      rw [this]; exact hw₀.continuous.comp (continuous_id.sub continuous_const)
    have hus_eq : ∀ x, u x s = u_s x := fun x ↦ by
      dsimp only [u, u_s]; rw [linearAdvectionSol_apply]; ring_nf
    have he_eq : ∀ x, e_s x = linearAdvectionSol c w₀ x s - w_h x s := fun x ↦ by
      dsimp only [e_s, u_s, uh_s]; rw [hw_h_eq s hs x]
    have hπψ_eq : (dgModalEquiv hab hN p (π_ψ s) : ℝ → ℝ) = vh_s := by
      dsimp only [π_ψ, vh_s]; rw [hψ_fn, (dgModalEquiv hab hN p).apply_symm_apply]
    have hπψd_eq : (dgModalEquiv hab hN p (π_ψ_dot s) : ℝ → ℝ) = vhd_s := by
      dsimp only [π_ψ_dot, vhd_s]; rw [hψd_fn, (dgModalEquiv hab hN p).apply_symm_apply]
    have hudot_c : Continuous (fun x ↦ u_dot x s) := by
      have := ((contDiff_succ_iff_deriv (n := 0)).mp (by simpa using hw₀_1)).2.2.continuous
      dsimp only [u_dot]; fun_prop
    have h1_eq : inner ℝ (π_u_dot s - dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm s))
          (π_ψ s) = ∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N e_s vh_s j := by
      rw [inner_sub_left, hinner_proj (fun x ↦ u_dot x s) hudot_c (π_ψ s),
        inner_dgSpatialOp_eq_sum_dgCellSpatialForm (f := fun w ↦ c * w)
          (continuous_const.mul continuous_id) hab hN p, hπψ_eq]
      have hus_c1 : ContDiff ℝ 1 u_s := hw₀_1.comp (contDiff_id.sub contDiff_const)
      have hudot_eq : ∀ x, u_dot x s = -c * deriv u_s x := fun x ↦ by
        dsimp only [u_dot]
        have hfn : u_s = fun y ↦ w₀ (y + -(c * s)) := by
          ext y; simp only [u_s, linearAdvectionSol_apply, sub_eq_add_neg]
        rw [hfn, deriv_comp_add_right_eq]; ring_nf
      have hi_ud := intervalIntegrable_mul_dgSpace hab hN (hudot_c.intervalIntegrable a b)
        (dgL2Proj hab hN p ψ_s).2.2
      rw [intervalIntegral_add_cells a b hN
        (fun j ↦ intervalIntegrable_on_cell_of_ab hab hN hi_ud j), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [hudot_eq]
      rw [cell_integral_timeDeriv_eq_dgCellSpatialForm hab hus_c1 (dgL2Proj hab hN p ψ_s).2.2 j]
      have hdv := intervalIntegrable_deriv_dgSpace_on_cell hab (dgL2Proj hab hN p ψ_s).2.2 j
      have hi₁ : IntervalIntegrable (fun x ↦ c * u_s x * deriv vh_s x) volume
          (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (hdv.mul_continuousOn hus_c.continuousOn).const_mul c
      have hi₂ : IntervalIntegrable (fun x ↦ c * uh_s x * deriv vh_s x) volume
          (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
        simpa [uh_s, mul_assoc, mul_comm, mul_left_comm] using
          (intervalIntegrable_mul_dgSpace_on_cell hab j hdv
            (dgModalEquiv hab hN p (cm s)).2.2).const_mul c
      exact (dgCellSpatialForm_linear_sub_left j (hasMeshNodeTraces_of_continuous hus_c)
        (hasMeshNodeTraces_of_mem_periodicDGSpace hab hN (dgModalEquiv hab hN p (cm s)).2)
        hi₁ hi₂).symm
    have hu_sc : Continuous (fun x ↦ u x s) := by dsimp only [u]; fun_prop
    have h2_eq : inner ℝ (π_u s - cm s) (π_ψ_dot s) = ∫ x in a..b, e_s x * vhd_s x := by
      rw [inner_sub_left, hinner_proj (fun x ↦ u x s) hu_sc (π_ψ_dot s),
        ← integral_dgModalEquiv_mul hab hN p (cm s) (π_ψ_dot s), hπψd_eq,
        ← intervalIntegral.integral_sub
          (intervalIntegrable_mul_dgSpace hab hN (hu_sc.intervalIntegrable a b)
            (dgL2Proj hab hN p ψd_s).2.2)
          (intervalIntegrable_dgSpace_mul hab hN
            (dgModalEquiv hab hN p (cm s)).2.2 (dgL2Proj hab hN p ψd_s).2.2)]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [hus_eq x]; dsimp only [e_s, uh_s]; ring
    have he_int : IntervalIntegrable e_s volume a b :=
      (hus_c.intervalIntegrable a b).sub
        (intervalIntegrable_dgSpace hab hN (dgModalEquiv hab hN p (cm s)).2.2)
    have hψ_cont : Continuous ψ_s := by dsimp only [ψ_s]; fun_prop
    have hψd_cont : Continuous ψd_s := by have := hdφ_p.continuous; dsimp only [ψd_s]; fun_prop
    have hdψ_c : Continuous (deriv ψ_s) := by
      have hfn : deriv ψ_s = fun x ↦ deriv φ_T (x + d_s) :=
        funext fun x ↦ deriv_comp_add_right_eq φ_T d_s x
      rw [hfn]; have := hdφ_p.continuous; fun_prop
    have hderiv_ψs : ∀ x, c * deriv ψ_s x = -ψd_s x := fun x ↦ by
      rw [show deriv ψ_s x = deriv φ_T (x + d_s) from deriv_comp_add_right_eq φ_T d_s x]
      dsimp only [ψd_s]; ring
    have hzero_id : (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N e_s ψ_s j) +
        (∫ x in a..b, e_s x * ψd_s x) = 0 := by
      have he_per : Function.Periodic e_s (b - a) :=
        (periodic_linearAdvectionSol hw₀_per s).sub (dgModalEquiv hab hN p (cm s)).2.1
      have hψ_per : Function.Periodic ψ_s (b - a) := fun x ↦ by
        dsimp only [ψ_s]; rw [show x + (b - a) + d_s = (x + d_s) + (b - a) by ring]; exact hφ_per _
      let F_node : ℕ → ℝ := fun k ↦
        laxFriedrichsFlux (fun w ↦ c * w) |c|
          (leftTrace e_s (meshNode a b N k)) (rightTrace e_s (meshNode a b N k)) *
          ψ_s (meshNode a b N k)
      have htel : (∑ j : Fin N, (-F_node (j.1 + 1) + F_node j.1)) = 0 := by
        have ht := Finset.sum_range_sub F_node N
        have hFN : F_node N = F_node 0 := by
          dsimp only [F_node]
          rw [meshNode_self a b hN, meshNode_zero, show b = a + (b - a) by ring,
            leftTrace_periodic he_per a, rightTrace_periodic he_per a, hψ_per a]
        rw [hFN, sub_self] at ht
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ -F_node (k + 1) + F_node k) N,
          show (∑ k ∈ Finset.range N, (-F_node (k + 1) + F_node k)) =
            -(∑ k ∈ Finset.range N, (F_node (k + 1) - F_node k)) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          ht, neg_zero]
      have hcell_eq : ∀ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N e_s ψ_s j =
          -(∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), e_s x * ψd_s x) +
            (-F_node (j.1 + 1) + F_node j.1) := fun j ↦ by
        rw [dgCellSpatialForm_def, leftTrace_of_continuousAt hψ_cont.continuousAt,
          rightTrace_of_continuousAt hψ_cont.continuousAt]
        have hfn : (fun x ↦ c * e_s x * deriv ψ_s x) = fun x ↦ -(e_s x * ψd_s x) :=
          funext fun x ↦ by linear_combination e_s x * hderiv_ψs x
        rw [hfn, intervalIntegral.integral_neg]; dsimp only [F_node]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hcell_eq j, Finset.sum_add_distrib, htel, add_zero,
        Finset.sum_neg_distrib, ← intervalIntegral_add_cells a b hN
          (fun j ↦ intervalIntegrable_on_cell_of_ab hab hN
            (he_int.mul_continuousOn hψd_cont.continuousOn) j)]; ring
    let V_s : ℝ := ∑ j : Fin N,
      ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        c * e_s x * (deriv ψ_s x - (cellPoly (dgL2Proj hab hN p ψ_s).2.2 j).derivative.eval x)
    let B_s : ℝ := ∑ j : Fin N,
      (-laxFriedrichsFlux (fun w ↦ c * w) |c|
          (leftTrace e_s (meshNode a b N (j.1 + 1))) (rightTrace e_s (meshNode a b N (j.1 + 1))) *
          (ψ_s (meshNode a b N (j.1 + 1)) - leftTrace vh_s (meshNode a b N (j.1 + 1))) +
        laxFriedrichsFlux (fun w ↦ c * w) |c|
          (leftTrace e_s (meshNode a b N j.1)) (rightTrace e_s (meshNode a b N j.1)) *
          (ψ_s (meshNode a b N j.1) - rightTrace vh_s (meshNode a b N j.1)))
    let W_s : ℝ := ∫ x in a..b, e_s x * (ψd_s x - vhd_s x)
    have hdHs_eq : inner ℝ (π_u s - cm s) (π_ψ_dot s) +
        inner ℝ (π_u_dot s - dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm s)) (π_ψ s) =
        -(V_s + B_s + W_s) := by
      rw [h1_eq, h2_eq]
      have hdiff_form : (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N e_s ψ_s j) -
          (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N e_s vh_s j) = V_s + B_s := by
        dsimp only [V_s, B_s]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dgCellSpatialForm_def, dgCellSpatialForm_def,
          leftTrace_of_continuousAt hψ_cont.continuousAt,
          rightTrace_of_continuousAt hψ_cont.continuousAt,
          intervalIntegral_deriv_eq_cellPoly hab (dgL2Proj hab hN p ψ_s).2.2 j
            (fun x y ↦ c * e_s x * y)]
        have he_cell := intervalIntegrable_on_cell_of_ab hab hN he_int j
        have hi₁ : IntervalIntegrable (fun x ↦ c * e_s x * deriv ψ_s x) volume
            (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
          simpa [mul_assoc] using (he_cell.mul_continuousOn hdψ_c.continuousOn).const_mul c
        have hi₂ : IntervalIntegrable
            (fun x ↦ c * e_s x * (cellPoly (dgL2Proj hab hN p ψ_s).2.2 j).derivative.eval x)
            volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
          simpa [mul_assoc] using (he_cell.mul_continuousOn
            (cellPoly (dgL2Proj hab hN p ψ_s).2.2 j).derivative.continuous.continuousOn
            ).const_mul c
        have hsub_int :
            (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), c * e_s x * deriv ψ_s x) -
              (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
                c * e_s x * (cellPoly (dgL2Proj hab hN p ψ_s).2.2 j).derivative.eval x) =
              ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
                c * e_s x * (deriv ψ_s x -
                  (cellPoly (dgL2Proj hab hN p ψ_s).2.2 j).derivative.eval x) :=
          ((intervalIntegral.integral_sub hi₁ hi₂).symm).trans
            (intervalIntegral.integral_congr fun x _ ↦ by ring)
        linarith
      have hdiff_W : (∫ x in a..b, e_s x * ψd_s x) - (∫ x in a..b, e_s x * vhd_s x) = W_s :=
        ((intervalIntegral.integral_sub (he_int.mul_continuousOn hψd_cont.continuousOn)
          (intervalIntegrable_mul_dgSpace hab hN he_int (dgL2Proj hab hN p ψd_s).2.2)).symm).trans
          (intervalIntegral.integral_congr fun x _ ↦ by ring)
      linarith
    change |inner ℝ (π_u s - cm s) (π_ψ_dot s) +
      inner ℝ (π_u_dot s - dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm s)) (π_ψ s)| ≤ _
    rw [hdHs_eq, abs_neg]
    have he_sq_int := intervalIntegrable_sub_dgSpace_sq hab hN hus_c
      (dgModalEquiv hab hN p (cm s)).2.2
    have he_l2_le : (∫ x in a..b, (e_s x) ^ 2) ≤
        dgAdvectionErrorConst p * h ^ (2 * p + 2) * E_w := by
      simpa only [he_eq] using linearAdvection_dg_l2_error_le c hab hN p hw₀_per hw₀ hsol hs
    have hψ_E : (∫ x in a..b, (iteratedDeriv (p + 1) ψ_s x) ^ 2) = E_φ := by
      have hfn : (fun x ↦ (iteratedDeriv (p + 1) ψ_s x) ^ 2) =
          fun x ↦ (iteratedDeriv (p + 1) φ_T (x + d_s)) ^ 2 :=
        funext fun x ↦ by dsimp only [ψ_s]; rw [iteratedDeriv_comp_add_right_eq]
      rw [hfn]; exact intervalIntegral_periodic_shift_eq hper_it d_s
    have hψs_cd : ContDiff ℝ ((p + 1 : ℕ)) ψ_s := hφ.comp (contDiff_id.add contDiff_const)
    have hcd_it : Continuous (fun ξ ↦ (iteratedDeriv (p + 1) ψ_s ξ) ^ 2) :=
      (hψs_cd.continuous_iteratedDeriv (p + 1) (by exact_mod_cast le_rfl)).pow 2
    -- 1. Volume projection error |V_s|
    have hV_le : |V_s| ≤ |c| * Real.sqrt (dgAdvectionErrorConst p) *
        Real.sqrt (2 * (1 + legendreDerivConst p)) * h ^ (2 * p + 1) * R_w * R_φ := by
      let dη : Fin N → ℝ → ℝ := fun j x ↦
        deriv ψ_s x - (cellPoly (dgL2Proj hab hN p ψ_s).2.2 j).derivative.eval x
      have hdη_c : ∀ j : Fin N, Continuous (dη j) := fun j ↦
        hdψ_c.sub (cellPoly (dgL2Proj hab hN p ψ_s).2.2 j).derivative.continuous
      let A_v : Fin N → ℝ := fun j ↦
        Real.sqrt (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (e_s x) ^ 2)
      let B_v : Fin N → ℝ := fun j ↦
        Real.sqrt (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (dη j x) ^ 2)
      have hV_tri : |V_s| ≤ |c| * ∑ j : Fin N, A_v j * B_v j := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [show (fun x ↦ c * e_s x * dη j x) = fun x ↦ c * (e_s x * dη j x) by ext x; ring,
          intervalIntegral.integral_const_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_intervalIntegral_mul_le_sqrt
          (meshNode_lt_succ hab hN j.1).le
          ((intervalIntegrable_on_cell_of_ab hab hN he_int j).mul_continuousOn
            (hdη_c j).continuousOn)
          (intervalIntegrable_on_cell_of_ab hab hN he_sq_int j)
          (((hdη_c j).pow 2).intervalIntegrable _ _)) (abs_nonneg c)
      have hsum_A : ∑ j, (A_v j) ^ 2 ≤ dgAdvectionErrorConst p * h ^ (2 * p + 2) * E_w := by
        rw [show ∑ j, (A_v j) ^ 2 = ∫ x in a..b, (e_s x) ^ 2 by
          rw [intervalIntegral_add_cells a b hN
            (fun j ↦ intervalIntegrable_on_cell_of_ab hab hN he_sq_int j)]
          exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt
            (intervalIntegral.integral_nonneg (meshNode_lt_succ hab hN j.1).le
              fun _ _ ↦ sq_nonneg _)]
        exact he_l2_le
      have hsum_B : ∑ j, (B_v j) ^ 2 ≤ (2 * (1 + legendreDerivConst p)) * h ^ (2 * p) * E_φ := by
        rw [show ∑ j, (B_v j) ^ 2 =
            ∑ j : Fin N, ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (dη j x) ^ 2 from
          Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt
            (intervalIntegral.integral_nonneg (meshNode_lt_succ hab hN j.1).le
              fun _ _ ↦ sq_nonneg _),
          ← hψ_E, intervalIntegral_add_cells a b hN (fun j ↦ hcd_it.intervalIntegrable _ _),
          Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ cell_deriv_sub_dgL2Proj_sq_le hab hN p hψs_cd j
      have hsum_le := fin_sum_mul_le_sqrt_mul A_v B_v (fun _ ↦ by positivity)
        (by have := dgAdvectionErrorConst_nonneg p; positivity)
        (K := Real.sqrt (dgAdvectionErrorConst p) * Real.sqrt (2 * (1 + legendreDerivConst p)) *
          h ^ (2 * p + 1) * R_w * R_φ) (by positivity) hsum_A hsum_B (by
          have hc1 := dgAdvectionErrorConst_nonneg p
          have hc2 := legendreDerivConst_nonneg p
          dsimp only [R_w, R_φ]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc1, Real.sq_sqrt (by positivity),
            Real.sq_sqrt hEw_nn, Real.sq_sqrt hEφ_nn, ← pow_mul,
            show (2 * p + 1) * 2 = (2 * p + 2) + 2 * p by ring, pow_add]
          ring)
      exact (hV_tri.trans (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg c))).trans_eq (by ring)
    -- 2. Interface boundary error |B_s|
    have hB_le : |B_s| ≤ 2 * |c| *
        Real.sqrt (dgAdvectionTraceConst p * (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2))) *
        h ^ (2 * p + 1) * R_w * R_φ := by
      have hflux_le : ∀ uL uR : ℝ, |laxFriedrichsFlux (fun w ↦ c * w) |c| uL uR| ≤
          |c| * Real.sqrt (uL ^ 2 + uR ^ 2) := fun uL uR ↦ by
        rcases le_or_gt 0 c with hc | hc
        · rw [laxFriedrichsFlux_linear_nonneg hc, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg uR])
        · rw [laxFriedrichsFlux_linear_nonpos hc.le, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg uL])
      let trL : Fin N → ℝ := fun j ↦ Real.sqrt ((leftTrace e_s (meshNode a b N (j.1 + 1))) ^ 2 +
        (rightTrace e_s (meshNode a b N (j.1 + 1))) ^ 2)
      let trR : Fin N → ℝ := fun j ↦ Real.sqrt ((leftTrace e_s (meshNode a b N j.1)) ^ 2 +
        (rightTrace e_s (meshNode a b N j.1)) ^ 2)
      let erL : Fin N → ℝ := fun j ↦
        |ψ_s (meshNode a b N (j.1 + 1)) - leftTrace vh_s (meshNode a b N (j.1 + 1))|
      let erR : Fin N → ℝ := fun j ↦
        |ψ_s (meshNode a b N j.1) - rightTrace vh_s (meshNode a b N j.1)|
      have hB_tri : |B_s| ≤ |c| * (∑ j, trL j * erL j) + |c| * (∑ j, trR j * erR j) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [neg_mul, abs_neg, abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hflux_le _ _) (abs_nonneg _)
        · rw [abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hflux_le _ _) (abs_nonneg _)
      have htr_all := linearAdvection_dg_traces_sq_le c hab hN p hw₀_per hw₀ hsol hs
      simp_rw [← he_eq] at htr_all
      have htrL : ∑ j, (trL j) ^ 2 ≤ dgAdvectionTraceConst p * h ^ (2 * p + 1) * E_w :=
        (Finset.sum_le_sum fun j _ ↦ by
          dsimp only [trL]; rw [Real.sq_sqrt (by positivity)]
          linarith [sq_nonneg (leftTrace e_s (meshNode a b N j.1)),
            sq_nonneg (rightTrace e_s (meshNode a b N j.1))]).trans htr_all
      have htrR : ∑ j, (trR j) ^ 2 ≤ dgAdvectionTraceConst p * h ^ (2 * p + 1) * E_w :=
        (Finset.sum_le_sum fun j _ ↦ by
          dsimp only [trR]; rw [Real.sq_sqrt (by positivity)]
          linarith [sq_nonneg (leftTrace e_s (meshNode a b N (j.1 + 1))),
            sq_nonneg (rightTrace e_s (meshNode a b N (j.1 + 1)))]).trans htr_all
      have herL : ∑ j, (erL j) ^ 2 ≤ (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)) * h ^ (2 * p + 1) * E_φ := by
        rw [← hψ_E, intervalIntegral_add_cells a b hN (fun j ↦ hcd_it.intervalIntegrable _ _),
          Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ by
          dsimp only [erL]; rw [sq_abs]; exact (cell_traces_sub_dgL2Proj_sq_le hab hN p hψs_cd j).2
      have herR : ∑ j, (erR j) ^ 2 ≤ (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)) * h ^ (2 * p + 1) * E_φ := by
        rw [← hψ_E, intervalIntegral_add_cells a b hN (fun j ↦ hcd_it.intervalIntegrable _ _),
          Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ by
          dsimp only [erR]; rw [sq_abs]; exact (cell_traces_sub_dgL2Proj_sq_le hab hN p hψs_cd j).1
      let K_tr : ℝ := Real.sqrt (dgAdvectionTraceConst p * (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2))) *
        h ^ (2 * p + 1) * R_w * R_φ
      have hK_sq : K_tr ^ 2 = (dgAdvectionTraceConst p * h ^ (2 * p + 1) * E_w) *
          ((2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)) * h ^ (2 * p + 1) * E_φ) := by
        have := dgAdvectionTraceConst_nonneg p; dsimp only [K_tr, R_w, R_φ]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hEw_nn,
          Real.sq_sqrt hEφ_nn]; ring
      have hCA_nn : 0 ≤ dgAdvectionTraceConst p * h ^ (2 * p + 1) * E_w := by
        have := dgAdvectionTraceConst_nonneg p; positivity
      have hL_cs := fin_sum_mul_le_sqrt_mul trL erL (fun _ ↦ by positivity) hCA_nn
        (by dsimp only [K_tr]; positivity) htrL herL hK_sq
      have hR_cs := fin_sum_mul_le_sqrt_mul trR erR (fun _ ↦ by positivity) hCA_nn
        (by dsimp only [K_tr]; positivity) htrR herR hK_sq
      exact (hB_tri.trans (add_le_add (mul_le_mul_of_nonneg_left hL_cs (abs_nonneg c))
        (mul_le_mul_of_nonneg_left hR_cs (abs_nonneg c)))).trans_eq (by dsimp only [K_tr]; ring)
    -- 3. Time-derivative projection residual |W_s|
    have hW_le : |W_s| ≤ |c| * Real.sqrt (dgAdvectionErrorConst p) *
        h ^ (2 * p + 1) * R_w * R_φ := by
      have hψd_cd : ContDiff ℝ (p : ℕ) ψd_s :=
        contDiff_const.mul (hdφ_p.comp (contDiff_id.add contDiff_const))
      have hψd_l2 := integral_sub_dgL2Proj_sq_le_of_contDiff_deg hab hN p hψd_cd
      have hψd_E : (∫ x in a..b, (iteratedDeriv p ψd_s x) ^ 2) = c ^ 2 * E_φ := by
        have hfn : (fun x ↦ (iteratedDeriv p ψd_s x) ^ 2) =
            fun x ↦ c ^ 2 * (iteratedDeriv (p + 1) φ_T (x + d_s)) ^ 2 := funext fun x ↦ by
          dsimp only [ψd_s]
          rw [iteratedDeriv_const_mul_eq, iteratedDeriv_comp_add_right_eq,
            (congrFun (iteratedDeriv_succ' (f := φ_T) (n := p)) _).symm]; ring
        rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral_periodic_shift_eq hper_it]
      rw [hψd_E] at hψd_l2
      have hdiff_sq := intervalIntegrable_sub_dgSpace_sq hab hN hψd_cont
        (dgL2Proj hab hN p ψd_s).2.2
      have hmul_int : IntervalIntegrable (fun x ↦ e_s x * (ψd_s x - vhd_s x)) volume a b :=
        ((he_int.mul_continuousOn hψd_cont.continuousOn).sub
          (intervalIntegrable_mul_dgSpace hab hN he_int (dgL2Proj hab hN p ψd_s).2.2)).congr
          fun _ _ ↦ by ring
      have hcs := abs_intervalIntegral_mul_le_sqrt hab.le hmul_int he_sq_int hdiff_sq
      have h1 := sqrt_le_of_le_sq
        (by positivity : 0 ≤ Real.sqrt (dgAdvectionErrorConst p) * h ^ (p + 1) * R_w)
        (he_l2_le.trans_eq (by
          rw [mul_pow, mul_pow, Real.sq_sqrt (dgAdvectionErrorConst_nonneg p), Real.sq_sqrt hEw_nn,
            ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring]))
      have h2 := sqrt_le_of_le_sq (by positivity : 0 ≤ |c| * h ^ p * R_φ)
        (hψd_l2.trans_eq (by
          rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hEφ_nn, ← pow_mul, mul_comm p 2]; ring))
      refine (hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))).trans_eq ?_
      have hp_pow : h ^ (p + 1) * h ^ p = h ^ (2 * p + 1) := by
        rw [← pow_add, show p + 1 + p = 2 * p + 1 by ring]
      linear_combination |c| * Real.sqrt (dgAdvectionErrorConst p) * R_w * R_φ * hp_pow
    have htri : |V_s + B_s + W_s| ≤ |V_s| + |B_s| + |W_s| := by
      linarith [abs_add_le (V_s + B_s) W_s, abs_add_le V_s B_s]
    refine htri.trans ((add_le_add (add_le_add hV_le hB_le) hW_le).trans ?_)
    have hextra : 0 ≤ |c| * Real.sqrt (dgAdvectionErrorConst p) * h ^ (2 * p + 1) * R_w * R_φ := by
      positivity
    dsimp only [M_rate, dgDualErrorConst]
    linarith [show (Real.sqrt (dgAdvectionErrorConst p) *
        (2 + Real.sqrt (2 * (1 + legendreDerivConst p))) +
        2 * Real.sqrt (dgAdvectionTraceConst p * (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)))) *
        |c| * h ^ (2 * p + 1) * R_w * R_φ =
        |c| * Real.sqrt (dgAdvectionErrorConst p) *
          Real.sqrt (2 * (1 + legendreDerivConst p)) * h ^ (2 * p + 1) * R_w * R_φ +
        2 * |c| * Real.sqrt (dgAdvectionTraceConst p * (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2))) *
          h ^ (2 * p + 1) * R_w * R_φ +
        2 * (|c| * Real.sqrt (dgAdvectionErrorConst p) * h ^ (2 * p + 1) * R_w * R_φ) by ring]
  have hHT_le : |H T| ≤ M_rate * T := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc 0 T) (f := H)
      (C := M_rate) (fun s hs ↦ (hH_deriv_bound s hs).choose_spec.1.differentiableAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, (hH_deriv_bound s hs).choose_spec.1.deriv]
        exact (hH_deriv_bound s hs).choose_spec.2)
      (convex_Icc 0 T) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
    simpa [hH0, Real.norm_eq_abs, abs_of_nonneg hT] using hmvt
  -- Final-time residual at t = T
  let e_T : ℝ → ℝ := fun x ↦ linearAdvectionSol c w₀ x T - w_h x T
  let q_φ : ℝ → ℝ := (dgL2Proj hab hN p φ_T : ℝ → ℝ)
  have huT_c : Continuous (fun x ↦ linearAdvectionSol c w₀ x T) :=
    hw₀.continuous.comp (continuous_id.sub continuous_const)
  have hwT_eq : (fun x ↦ w_h x T) = (dgModalEquiv hab hN p (cm T) : ℝ → ℝ) :=
    funext fun x ↦ hw_h_eq T ⟨hT, le_rfl⟩ x
  have heT_int : IntervalIntegrable e_T volume a b := by
    refine (huT_c.intervalIntegrable a b).sub ?_
    rw [hwT_eq]; exact intervalIntegrable_dgSpace hab hN (dgModalEquiv hab hN p (cm T)).2.2
  have heT_sq : IntervalIntegrable (fun x ↦ (e_T x) ^ 2) volume a b :=
    (intervalIntegrable_sub_dgSpace_sq hab hN huT_c
      (dgModalEquiv hab hN p (cm T)).2.2).congr fun x _ ↦ by
      dsimp only [e_T]; rw [hw_h_eq T ⟨hT, le_rfl⟩ x]
  have hφ_sub_sq := intervalIntegrable_sub_dgSpace_sq hab hN hφ.continuous
    (dgL2Proj hab hN p φ_T).2.2
  have hi_rem : IntervalIntegrable (fun x ↦ e_T x * (φ_T x - q_φ x)) volume a b :=
    ((heT_int.mul_continuousOn hφ.continuous.continuousOn).sub
      (intervalIntegrable_mul_dgSpace hab hN heT_int (dgL2Proj hab hN p φ_T).2.2)).congr
      fun _ _ ↦ by ring
  have hsplit : (∫ x in a..b, e_T x * φ_T x) =
      (∫ x in a..b, e_T x * (φ_T x - q_φ x)) + H T := by
    rw [hHT, ← intervalIntegral.integral_add hi_rem
      (intervalIntegrable_mul_dgSpace hab hN heT_int (dgL2Proj hab hN p φ_T).2.2)]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [e_T, q_φ]; ring
  have hIT_le : |∫ x in a..b, e_T x * (φ_T x - q_φ x)| ≤
      dgDualErrorConst p * (b - a) * h ^ (2 * p + 1) * R_w * R_φ := by
    have hcs := abs_intervalIntegral_mul_le_sqrt hab.le hi_rem heT_sq hφ_sub_sq
    have heT_b := linearAdvection_dg_l2_error_le c hab hN p hw₀_per hw₀ hsol ⟨hT, le_rfl⟩
    have hφ_b := integral_sub_dgL2Proj_sq_le_of_contDiff hab hN p hφ
    have h1 := sqrt_le_of_le_sq
      (by positivity : 0 ≤ Real.sqrt (dgAdvectionErrorConst p) * h ^ (p + 1) * R_w)
      (heT_b.trans_eq (by
        rw [mul_pow, mul_pow, Real.sq_sqrt (dgAdvectionErrorConst_nonneg p), Real.sq_sqrt hEw_nn,
          ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring]))
    have h2 := sqrt_le_of_le_sq (by positivity : 0 ≤ h ^ (p + 1) * R_φ)
      (hφ_b.trans_eq (by
        rw [mul_pow, Real.sq_sqrt hEφ_nn, ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring]))
    refine (hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))).trans ?_
    have hpow : h ^ (p + 1) * h ^ (p + 1) = h * h ^ (2 * p + 1) := by
      rw [← pow_add, show p + 1 + (p + 1) = 1 + (2 * p + 1) by ring, pow_add, pow_one]
    have hc_le : Real.sqrt (dgAdvectionErrorConst p) ≤ dgDualErrorConst p := by
      have := legendreDerivConst_nonneg p
      have h1' : 0 ≤ Real.sqrt (dgAdvectionErrorConst p) *
          (1 + Real.sqrt (2 * (1 + legendreDerivConst p))) := by positivity
      have h2' : 0 ≤ 2 * Real.sqrt (dgAdvectionTraceConst p *
          (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2))) := by positivity
      dsimp only [dgDualErrorConst]; linarith
    calc (Real.sqrt (dgAdvectionErrorConst p) * h ^ (p + 1) * R_w) * (h ^ (p + 1) * R_φ)
        = Real.sqrt (dgAdvectionErrorConst p) * h * (h ^ (2 * p + 1) * R_w * R_φ) := by
          linear_combination Real.sqrt (dgAdvectionErrorConst p) * R_w * R_φ * hpow
      _ ≤ dgDualErrorConst p * (b - a) * (h ^ (2 * p + 1) * R_w * R_φ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hc_le hh_le_L hh.le (dgDualErrorConst_nonneg p)) (by positivity)
      _ = dgDualErrorConst p * (b - a) * h ^ (2 * p + 1) * R_w * R_φ := by ring
  change |∫ x in a..b, e_T x * φ_T x| ≤ _
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hIT_le hHT_le).trans_eq (by dsimp only [M_rate]; ring))

end Papers.arxiv_2312_09592
