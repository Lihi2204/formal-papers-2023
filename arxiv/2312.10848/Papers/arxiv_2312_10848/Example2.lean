module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaru Qian, Qingna Li, Alain Zemkoho,
   "Global relaxation-based LP-Newton method for multiple hyperparameter selection in support
   vector classification with feature selection", arXiv:2312.10848,
   https://arxiv.org/abs/2312.10848. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.LPNewton
public import PaperLib.Optimization.Complementarity.MPEC
public import Papers.arxiv_2312_10848.Formulation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Three-Dimensional MPEC Benchmark Example for LP-Newton (`τ = 0.02`)

Formalization of Example 2 (`\eqref{eg1}`–`\eqref{eg2}`, `main.tex:1030–1054`) of Qian, Li, and
Zemkoho (`arXiv:2312.10848`) under standard Lean axioms:

1. **Benchmark MPEC `example2MPEC`**: unique global optimality (`isUniqueGlobalOpt_example2MPEC`)
   and unrelaxed MPEC-MFCQ (`hasMPECMFCQ_example2MPEC_zero`) at the origin `0 : Fin 3 → ℝ`.
2. **Scholtes relaxation KKT system (`τ = 0.02`)**: `Example2KKTVar`, `Example2KKTCodomain`,
   `example2OmegaTilde`, `example2Lagrangian`, `example2GradVLagrangian`,
   `example2KKTSystemF`, `example2SelectionPiece`, and KKT verification at
   `example2ZStar = ((0, 0, 0), (1, 1, 1, 0), 0.02)`.
3. **Full-rank active Jacobian and local Q-quadratic convergence**: singleton active selection
   `activeSelection_example2ZStar`, trivial kernel `ker_fderiv_example2_activePiece` (and full
   row rank `range_fderiv_example2_activePiece`), and local Q-quadratic LP-Newton convergence
   `tendsto_example2_lpNewton_quadratic`.
4. **Sign slip witness for `\eqref{eg2}`**: `example2_signSlip_witness` showing that
   `\eqref{eg2}` (`main.tex:1047`) prints `min(λ₁, v₃)` instead of `min(λ₁, -v₃)` for the
   inequality `g(v) = -v₃ ≥ 0`.

## Main declarations

- `Papers.arxiv_2312_10848.example2MPEC`
- `Papers.arxiv_2312_10848.isUniqueGlobalOpt_example2MPEC`
- `Papers.arxiv_2312_10848.hasMPECMFCQ_example2MPEC_zero`
- `Papers.arxiv_2312_10848.example2KKTSystemF_zStar`
- `Papers.arxiv_2312_10848.activeSelection_example2ZStar`
- `Papers.arxiv_2312_10848.ker_fderiv_example2_activePiece`
- `Papers.arxiv_2312_10848.range_fderiv_example2_activePiece`
- `Papers.arxiv_2312_10848.tendsto_example2_lpNewton_quadratic`
- `Papers.arxiv_2312_10848.example2_signSlip_witness`

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.10848`, lines 1030–1054):

- `\eqref{eg1}`: `example2MPEC`, `isUniqueGlobalOpt_example2MPEC`, `hasMPECMFCQ_example2MPEC_zero`.
- `\eqref{eg2}`: `Example2KKTVar`, `Example2KKTCodomain`, `example2OmegaTilde`,
  `example2Lagrangian`, `example2GradVLagrangian`, `example2Lagrangian_eq_scholtesRelaxation`,
  `fderiv_example2Lagrangian`, `example2KKTSystemF`, `example2SelectionPiece`, `example2ZStar`,
  `example2KKTSystemF_zStar`, `activeSelection_example2ZStar`, `fderiv_example2_activePiece_apply`,
  `ker_fderiv_example2_activePiece`, `range_fderiv_example2_activePiece`,
  `tendsto_example2_lpNewton_quadratic`, `example2_signSlip_witness`.

In `\eqref{eg2}` (`main.tex:1047`), the third block prints `\min\{\lambda_1, v_3\}` instead of
`\min\{\lambda_1, -v_3\}` for the inequality `g(v) = -v_3 ≥ 0` (`v_3 ≤ 0`). At `z*` (`v_3* = 0`),
both coincide; on feasible points with `v_3 < 0` and `λ_1 = 0`, `\min\{\lambda_1, v_3\} < 0`
whereas `\min\{\lambda_1, -v_3\} = 0` (`example2_signSlip_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Filter Set Metric Optimization
open scoped Topology

section Example2

/-- Three-dimensional MPEC benchmark example:
minimize `v₁ + v₂ - v₃` subject to `g(v) = -v₃ ≥ 0` (`v₃ ≤ 0`), `G(v) = v₁ ≥ 0`, `H(v) = v₂ ≥ 0`,
and `v₁ * v₂ = 0`. -/
def example2MPEC : Optimization.MPEC (Fin 3 → ℝ) (Fin 1) (Fin 1) where
  obj v := v 0 + v 1 - v 2
  ineqCon _ v := -v 2
  compG _ v := v 0
  compH _ v := v 1

/-- The origin `0 : Fin 3 → ℝ` is feasible and is the unique global optimal solution of
`example2MPEC`. -/
theorem isUniqueGlobalOpt_example2MPEC :
    example2MPEC.IsFeasible 0 ∧
      ∀ v : Fin 3 → ℝ, example2MPEC.IsFeasible v →
        example2MPEC.obj 0 ≤ example2MPEC.obj v ∧
          (example2MPEC.obj v ≤ example2MPEC.obj 0 → v = 0) := by
  refine ⟨⟨fun _ ↦ by simp [example2MPEC], fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun _ ↦ by simp [example2MPEC]⟩, fun v hv ↦ ?_⟩
  have hv2 : 0 ≤ -v 2 := hv.1 0
  have hv0 : 0 ≤ v 0 := hv.2.1 0
  have hv1 : 0 ≤ v 1 := hv.2.2.1 0
  simp only [example2MPEC, Pi.zero_apply]
  refine ⟨by linarith, fun hle ↦ ?_⟩
  ext j; fin_cases j <;> simp <;> linarith

private lemma sum_fin1_subtype {S : Set (Fin 1)} [Fintype S] (f : S → ℝ) (i : S) :
    (∑ x : S, f x) = f i :=
  Finset.sum_eq_single i (fun x _ hne ↦ absurd (Subtype.ext (Subsingleton.elim x.1 i.1)) hne)
    (fun h ↦ absurd (Finset.mem_univ i) h)

/-- `example2MPEC` satisfies `Optimization.MPEC.HasMPECMFCQ` at the origin `0 : Fin 3 → ℝ`. -/
theorem hasMPECMFCQ_example2MPEC_zero : example2MPEC.HasMPECMFCQ 0 := by
  classical
  rw [MPEC.hasMPECMFCQ_iff, positiveLinearIndependent_iff_fintype]
  have hd_ineq : ∀ j : example2MPEC.igSet 0, fderiv ℝ (example2MPEC.ineqCon j.1) 0 =
      -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) := fun _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
      (x := 0)).neg).fderiv
  have hd_G : ∀ i : (example2MPEC.iGSet 0 ∪ example2MPEC.iGHSet 0 : Set (Fin 1)),
      fderiv ℝ (example2MPEC.compG i.1) 0 =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 := fun _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt (x := 0)).fderiv
  have hd_H : ∀ i : (example2MPEC.iHSet 0 ∪ example2MPEC.iGHSet 0 : Set (Fin 1)),
      fderiv ℝ (example2MPEC.compH i.1) 0 =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 := fun _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt (x := 0)).fderiv
  intro a b _ hsum
  have heval : ∀ k : Fin 3,
      ((∑ i, a i • fderiv ℝ (example2MPEC.ineqCon i.1) 0) +
        ∑ j, b j • Sum.elim
          (fun i : (example2MPEC.iGSet 0 ∪ example2MPEC.iGHSet 0 : Set (Fin 1)) ↦
            fderiv ℝ (example2MPEC.compG i.1) 0)
          (fun i : (example2MPEC.iHSet 0 ∪ example2MPEC.iGHSet 0 : Set (Fin 1)) ↦
            fderiv ℝ (example2MPEC.compH i.1) 0) j) (Pi.single k 1) = 0 :=
    fun k ↦ by rw [hsum]; rfl
  have ha0 : a = 0 := funext fun i ↦ by
    have h2 := heval 2
    simp only [add_apply, sum_apply, smul_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      hd_ineq, hd_G, hd_H, neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, Finset.sum_const_zero,
      add_zero] at h2
    rw [sum_fin1_subtype _ i] at h2
    change a i = 0
    linarith
  refine ⟨ha0, funext fun k ↦ ?_⟩
  rcases k with i | i
  · have h0 := heval 0
    simp only [ha0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hd_G, hd_H, add_apply, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), mul_zero, add_zero, mul_one] at h0
    change b (.inl i) = 0
    rwa [sum_fin1_subtype _ i] at h0
  · have h1 := heval 1
    simp only [ha0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hd_G, hd_H, add_apply, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), mul_zero, mul_one] at h1
    change b (.inr i) = 0
    rwa [sum_fin1_subtype _ i] at h1

/-- Primal-dual-slack KKT variable space `(v, λ, u) ∈ ℝ³ × ℝ⁴ × ℝ` for the three-dimensional
benchmark MPEC relaxation. -/
abbrev Example2KKTVar : Type := (Fin 3 → ℝ) × (Fin 4 → ℝ) × ℝ

/-- Codomain space `ℝ³ × ℝ × ℝ⁴` for the slack-augmented KKT equation system of the
three-dimensional benchmark MPEC relaxation. -/
abbrev Example2KKTCodomain : Type := (Fin 3 → ℝ) × ℝ × (Fin 4 → ℝ)

/-- Nonnegativity feasible domain `Ω̃` for the three-dimensional benchmark MPEC relaxation:
`λ ≥ 0`, `u ≥ 0`, `-v₃ ≥ 0`, `v₁ ≥ 0`, and `v₂ ≥ 0`. -/
def example2OmegaTilde : Set Example2KKTVar :=
  {z | (∀ k : Fin 4, 0 ≤ z.2.1 k) ∧ 0 ≤ z.2.2 ∧ 0 ≤ -z.1 2 ∧ 0 ≤ z.1 0 ∧ 0 ≤ z.1 1}

/-- Scholtes relaxation Lagrangian `L(v, λ)` for `example2MPEC` at parameter `τ`. -/
def example2Lagrangian (τ : ℝ) (v : Fin 3 → ℝ) (lam : Fin 4 → ℝ) : ℝ :=
  v 0 + v 1 - v 2 + lam 0 * v 2 - lam 1 * v 0 - lam 2 * v 1 + lam 3 * (v 0 * v 1 - τ)

/-- Primal gradient `∇_v L(v, λ)` of `example2Lagrangian`. -/
def example2GradVLagrangian (v : Fin 3 → ℝ) (lam : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![1 - lam 1 + lam 3 * v 1, 1 - lam 2 + lam 3 * v 0, -1 + lam 0]

/-- `example2Lagrangian τ v lam` agrees identically with the canonical Scholtes Lagrangian of
`example2MPEC.scholtesRelaxation τ`. -/
theorem example2Lagrangian_eq_scholtesRelaxation (τ : ℝ) (v : Fin 3 → ℝ) (lam : Fin 4 → ℝ) :
    example2Lagrangian τ v lam =
      (example2MPEC.scholtesRelaxation τ).lagrangian v Empty.elim
        (Sum.elim (fun _ ↦ lam 0)
          (Sum.elim (fun _ ↦ lam 1)
            (Sum.elim (fun _ ↦ lam 2) (fun _ ↦ lam 3)))) := by
  rw [MPEC.lagrangian_scholtesRelaxation]
  simp only [example2Lagrangian, example2MPEC, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The primal Fréchet derivative of `example2Lagrangian τ` equals
`dotDual (example2GradVLagrangian v lam)`. -/
theorem fderiv_example2Lagrangian (τ : ℝ) (v : Fin 3 → ℝ) (lam : Fin 4 → ℝ) :
    fderiv ℝ (fun w : Fin 3 → ℝ ↦ example2Lagrangian τ w lam) v =
      dotDual (example2GradVLagrangian v lam) := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hp0 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 0) p0 v := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 1) p1 v := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 2) p2 v := p2.hasFDerivAt
  have hd : HasFDerivAt (fun w : Fin 3 → ℝ ↦ example2Lagrangian τ w lam)
      (((p0 + p1 - p2) + lam 0 • p2 - lam 1 • p0 - lam 2 • p1) +
        lam 3 • (v 0 • p1 + v 1 • p0)) v :=
    (((((hp0.fun_add hp1).fun_sub hp2).fun_add (hp2.const_mul (lam 0))).fun_sub
      (hp0.const_mul (lam 1))).fun_sub (hp1.const_mul (lam 2))).fun_add
      (((hp0.fun_mul hp1).sub_const τ).const_mul (lam 3))
  rw [hd.fderiv]
  ext d
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, p0, p1, p2,
    smul_eq_mul, dotDual_apply, dotProduct, Fin.sum_univ_three, example2GradVLagrangian,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Slack-augmented KKT equation map `F_τ(v, λ, u)` for `example2MPEC`. -/
def example2KKTSystemF (τ : ℝ) (z : Example2KKTVar) : Example2KKTCodomain :=
  (example2GradVLagrangian z.1 z.2.1,
   z.2.2 + z.1 0 * z.1 1 - τ,
   ![min (z.2.1 0) (-z.1 2), min (z.2.1 1) (z.1 0), min (z.2.1 2) (z.1 1),
     min (z.2.1 3) z.2.2])

/-- Smooth quadratic selection piece `F_τ^p(v, λ, u)` for `example2KKTSystemF` indexed by
`p : Fin 4 → Bool` (`false` selects `λ_i`, `true` selects the primal/slack branch). -/
def example2SelectionPiece (τ : ℝ) (p : Fin 4 → Bool) (z : Example2KKTVar) :
    Example2KKTCodomain :=
  (example2GradVLagrangian z.1 z.2.1,
   z.2.2 + z.1 0 * z.1 1 - τ,
   ![if p 0 then -z.1 2 else z.2.1 0,
     if p 1 then z.1 0 else z.2.1 1,
     if p 2 then z.1 1 else z.2.1 2,
     if p 3 then z.2.2 else z.2.1 3])

/-- Exact KKT solution `z* = ((0, 0, 0), (1, 1, 1, 0), 0.02)` at `τ = 0.02` (`1 / 50`). -/
def example2ZStar : Example2KKTVar :=
  (![0, 0, 0], ![1, 1, 1, 0], (0.02 : ℝ))

/-- Unique active selection mask `![true, true, true, false]` at `example2ZStar`. -/
def example2ActiveMask : Fin 4 → Bool :=
  ![true, true, true, false]

/-- `example2ZStar` belongs to `example2OmegaTilde`. -/
theorem mem_omegaTilde_example2ZStar : example2ZStar ∈ example2OmegaTilde := by
  refine ⟨fun k ↦ ?_, by norm_num [example2ZStar], by norm_num [example2ZStar],
    by norm_num [example2ZStar], by norm_num [example2ZStar]⟩
  fin_cases k <;> norm_num [example2ZStar]

/-- `example2ZStar = ((0, 0, 0), (1, 1, 1, 0), 0.02)` solves `example2KKTSystemF 0.02 z* = 0`. -/
theorem example2KKTSystemF_zStar : example2KKTSystemF 0.02 example2ZStar = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j; fin_cases j <;> norm_num [example2KKTSystemF, example2GradVLagrangian, example2ZStar]
  · norm_num [example2KKTSystemF, example2ZStar]
  · ext k; fin_cases k <;> norm_num [example2KKTSystemF, example2ZStar]

/-- At `z = ((0, 0, -1), (0, 1, 1, 0), 0.02) ∈ example2OmegaTilde`, `λ₁ * (-v₃) = 0` holds and
`min (λ₁, -v₃) = 0`, whereas the raw positive sign `min (λ₁, v₃) = -1 ≠ 0` fails. -/
theorem example2_signSlip_witness :
    let z : Example2KKTVar := (![0, 0, -1], ![0, 1, 1, 0], (0.02 : ℝ))
    z ∈ example2OmegaTilde ∧
      z.2.1 0 * (-z.1 2) = 0 ∧
      min (z.2.1 0) (-z.1 2) = 0 ∧
      min (z.2.1 0) (z.1 2) = -1 := by
  refine ⟨⟨fun k ↦ ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num⟩
  fin_cases k <;> norm_num

/-- The active selection set at `example2ZStar` is the singleton `{example2ActiveMask}`. -/
theorem activeSelection_example2ZStar :
    activeSelection (example2KKTSystemF 0.02) (example2SelectionPiece 0.02) example2ZStar =
      {example2ActiveMask} := by
  ext p
  simp only [mem_activeSelection_iff, Set.mem_singleton_iff]
  constructor
  · intro hp
    have h3 : ∀ k : Fin 4,
        (example2KKTSystemF 0.02 example2ZStar).2.2 k =
          (example2SelectionPiece 0.02 p example2ZStar).2.2 k :=
      fun k ↦ congrFun (congrArg (fun y ↦ y.2.2) hp) k
    ext k; fin_cases k
    · have h := h3 0
      cases hp0 : p 0 <;> simp [example2KKTSystemF, example2SelectionPiece, example2ZStar,
        example2ActiveMask, hp0] at h ⊢
    · have h := h3 1
      cases hp1 : p 1 <;> simp [example2KKTSystemF, example2SelectionPiece, example2ZStar,
        example2ActiveMask, hp1] at h ⊢
    · have h := h3 2
      cases hp2 : p 2 <;> simp [example2KKTSystemF, example2SelectionPiece, example2ZStar,
        example2ActiveMask, hp2] at h ⊢
    · have h := h3 3
      cases hp3 : p 3
      · simp [example2ActiveMask, hp3]
      · norm_num [example2KKTSystemF, example2SelectionPiece, example2ZStar, hp3] at h
  · rintro rfl
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext k; fin_cases k <;> norm_num [example2KKTSystemF, example2SelectionPiece, example2ZStar,
      example2ActiveMask]

private lemma contDiff_example2SelectionPiece (τ : ℝ) (p : Fin 4 → Bool) :
    ContDiff ℝ ⊤ (example2SelectionPiece τ p) := by
  have hv : ∀ j : Fin 3, ContDiff ℝ ⊤ (fun z : Example2KKTVar ↦ z.1 j) := fun j ↦
    contDiff_pi.mp contDiff_fst j
  have hlam : ∀ k : Fin 4, ContDiff ℝ ⊤ (fun z : Example2KKTVar ↦ z.2.1 k) := fun k ↦
    contDiff_pi.mp (contDiff_fst.comp contDiff_snd) k
  have hu : ContDiff ℝ ⊤ (fun z : Example2KKTVar ↦ z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have h1 : ContDiff ℝ ⊤ (fun z : Example2KKTVar ↦ example2GradVLagrangian z.1 z.2.1) := by
    rw [contDiff_pi]; intro j; fin_cases j
    · exact (contDiff_const.sub (hlam 1)).add ((hlam 3).mul (hv 1))
    · exact (contDiff_const.sub (hlam 2)).add ((hlam 3).mul (hv 0))
    · exact contDiff_const.add (hlam 0)
  have h2 : ContDiff ℝ ⊤ (fun z : Example2KKTVar ↦ z.2.2 + z.1 0 * z.1 1 - τ) :=
    (hu.add ((hv 0).mul (hv 1))).sub contDiff_const
  have h3 : ContDiff ℝ ⊤ (fun z : Example2KKTVar ↦ (example2SelectionPiece τ p z).2.2) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · cases hp0 : p 0 <;> simp only [example2SelectionPiece, hp0] <;>
        [exact hlam 0; exact (hv 2).neg]
    · cases hp1 : p 1 <;> simp only [example2SelectionPiece, hp1] <;> [exact hlam 1; exact hv 0]
    · cases hp2 : p 2 <;> simp only [example2SelectionPiece, hp2] <;> [exact hlam 2; exact hv 1]
    · cases hp3 : p 3 <;> simp only [example2SelectionPiece, hp3] <;> [exact hlam 3; exact hu]
  exact h1.prodMk (h2.prodMk h3)

/-- Explicit action of the Jacobian of the unique active selection piece at `example2ZStar`:
it maps `(δv, δλ, δu)` to `(![-δλ₂, -δλ₃, δλ₁], δu, ![-δv₃, δv₁, δv₂, δλ₄])`. -/
theorem fderiv_example2_activePiece_apply (δz : Example2KKTVar) :
    fderiv ℝ (example2SelectionPiece 0.02 example2ActiveMask) example2ZStar δz =
      (![-δz.2.1 1, -δz.2.1 2, δz.2.1 0],
       δz.2.2,
       ![-δz.1 2, δz.1 0, δz.1 1, δz.2.1 3]) := by
  let lv : Fin 3 → Example2KKTVar →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  let llam : Fin 4 → Example2KKTVar →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let lu : Example2KKTVar →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hlv : ∀ j, HasFDerivAt (fun z : Example2KKTVar ↦ z.1 j) (lv j) example2ZStar :=
    fun j ↦ (lv j).hasFDerivAt
  have hllam : ∀ k, HasFDerivAt (fun z : Example2KKTVar ↦ z.2.1 k) (llam k) example2ZStar :=
    fun k ↦ (llam k).hasFDerivAt
  have hlu : HasFDerivAt (fun z : Example2KKTVar ↦ z.2.2) lu example2ZStar := lu.hasFDerivAt
  have hd1 : HasFDerivAt (fun z : Example2KKTVar ↦ example2GradVLagrangian z.1 z.2.1)
      (ContinuousLinearMap.pi ![-(llam 1), -(llam 2), llam 0]) example2ZStar := by
    rw [hasFDerivAt_pi]; intro j; fin_cases j
    · have h := ((hasFDerivAt_const (1 : ℝ) example2ZStar).fun_sub (hllam 1)).fun_add
        ((hllam 3).fun_mul (hlv 1))
      simpa [example2GradVLagrangian, example2ZStar] using h
    · have h := ((hasFDerivAt_const (1 : ℝ) example2ZStar).fun_sub (hllam 2)).fun_add
        ((hllam 3).fun_mul (hlv 0))
      simpa [example2GradVLagrangian, example2ZStar] using h
    · have h := (hasFDerivAt_const (-1 : ℝ) example2ZStar).fun_add (hllam 0)
      simpa [example2GradVLagrangian] using h
  have hd2 : HasFDerivAt (fun z : Example2KKTVar ↦ z.2.2 + z.1 0 * z.1 1 - (0.02 : ℝ))
      lu example2ZStar := by
    have h := (hlu.fun_add ((hlv 0).fun_mul (hlv 1))).sub_const (0.02 : ℝ)
    simpa [example2ZStar] using h
  have hd3 : HasFDerivAt
      (fun z : Example2KKTVar ↦
        ![if example2ActiveMask 0 then -z.1 2 else z.2.1 0,
          if example2ActiveMask 1 then z.1 0 else z.2.1 1,
          if example2ActiveMask 2 then z.1 1 else z.2.1 2,
          if example2ActiveMask 3 then z.2.2 else z.2.1 3])
      (ContinuousLinearMap.pi ![-(lv 2), lv 0, lv 1, llam 3]) example2ZStar := by
    rw [hasFDerivAt_pi]; intro k; fin_cases k
    exacts [(hlv 2).neg, hlv 0, hlv 1, hllam 3]
  have htot : HasFDerivAt (example2SelectionPiece 0.02 example2ActiveMask) _ example2ZStar :=
    hd1.prodMk (hd2.prodMk hd3)
  rw [htot.fderiv]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · ext j; fin_cases j <;> simp [llam]
  · ext k; fin_cases k <;> simp [lv, llam]

/-- The Jacobian of the unique active selection piece at `example2ZStar` has trivial kernel. -/
theorem ker_fderiv_example2_activePiece :
    LinearMap.ker
      (fderiv ℝ (example2SelectionPiece 0.02 example2ActiveMask) example2ZStar :
        Example2KKTVar →ₗ[ℝ] Example2KKTCodomain) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro δz h0
  change fderiv ℝ (example2SelectionPiece 0.02 example2ActiveMask) example2ZStar δz = 0 at h0
  rw [fderiv_example2_activePiece_apply] at h0
  have h1 : ∀ j : Fin 3, (![-δz.2.1 1, -δz.2.1 2, δz.2.1 0] : Fin 3 → ℝ) j = 0 :=
    fun j ↦ congrFun (congrArg Prod.fst h0) j
  have h2 : δz.2.2 = 0 := congrArg (fun y ↦ y.2.1) h0
  have h3 : ∀ k : Fin 4, (![-δz.1 2, δz.1 0, δz.1 1, δz.2.1 3] : Fin 4 → ℝ) k = 0 :=
    fun k ↦ congrFun (congrArg (fun y ↦ y.2.2) h0) k
  refine Prod.ext ?_ (Prod.ext ?_ h2)
  · ext j; fin_cases j <;> [simpa using h3 1; simpa using h3 2; simpa using h3 0]
  · ext k; fin_cases k <;>
      [simpa using h1 2; simpa using h1 0; simpa using h1 1; simpa using h3 3]

/-- The Jacobian of the unique active selection piece at `example2ZStar` is surjective (full row
rank on `ℝ⁸`). -/
theorem range_fderiv_example2_activePiece :
    LinearMap.range
      (fderiv ℝ (example2SelectionPiece 0.02 example2ActiveMask) example2ZStar :
        Example2KKTVar →ₗ[ℝ] Example2KKTCodomain) = ⊤ := by
  have hfin : Module.finrank ℝ Example2KKTVar = Module.finrank ℝ Example2KKTCodomain := by
    simp only [Example2KKTVar, Example2KKTCodomain, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_self, Fintype.card_fin]
  rw [LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin,
    ← LinearMap.ker_eq_bot]
  exact ker_fderiv_example2_activePiece

/-- Local Q-quadratic convergence and unit-step acceptance for LP-Newton trajectories on the
three-dimensional benchmark MPEC relaxation around `example2ZStar`. -/
theorem tendsto_example2_lpNewton_quadratic {σ₁ θ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁_lt : σ₁ < 1) :
    ∃ r > 0, ∃ C > 0,
      ∀ {z : ℕ → Example2KKTVar} {p : ℕ → (Fin 4 → Bool)}
        {η : ℕ → ℝ} {d : ℕ → Example2KKTVar} {m : ℕ → ℕ},
        IsLPNewtonTrajectory (example2KKTSystemF 0.02) (example2SelectionPiece 0.02)
          example2OmegaTilde σ₁ θ z p η d m →
        z 0 ∈ Metric.ball example2ZStar r →
          Tendsto z atTop (𝓝 example2ZStar) ∧ ConvergesQSuperlinearlyTo z example2ZStar ∧
            (∀ k, m k = 0) ∧
            (∀ k, ‖z (k + 1) - example2ZStar‖ ≤ C * ‖z k - example2ZStar‖ ^ 2) := by
  have hmin : ∀ a b : ℝ, min a b = if b ≤ a then b else a := fun a b ↦ by
    split_ifs with h <;> [exact min_eq_right h; exact min_eq_left (le_of_not_ge h)]
  have hselect : ∀ z ∈ example2OmegaTilde, ∃ p : Fin 4 → Bool,
      example2KKTSystemF 0.02 z = example2SelectionPiece 0.02 p z := fun z _ ↦ by
    classical
    refine ⟨![decide (-z.1 2 ≤ z.2.1 0), decide (z.1 0 ≤ z.2.1 1),
      decide (z.1 1 ≤ z.2.1 2), decide (z.2.2 ≤ z.2.1 3)], Prod.ext rfl (Prod.ext rfl ?_)⟩
    ext k; fin_cases k <;> simp [example2KKTSystemF, example2SelectionPiece, hmin]
  have hF_cont : Continuous (example2KKTSystemF 0.02) := by
    have hv : ∀ j : Fin 3, Continuous (fun z : Example2KKTVar ↦ z.1 j) :=
      fun j ↦ (continuous_apply j).comp continuous_fst
    have hlam : ∀ k : Fin 4, Continuous (fun z : Example2KKTVar ↦ z.2.1 k) :=
      fun k ↦ (continuous_apply k).comp (continuous_fst.comp continuous_snd)
    have hu : Continuous (fun z : Example2KKTVar ↦ z.2.2) :=
      continuous_snd.comp continuous_snd
    have hc0 := (contDiff_example2SelectionPiece 0.02 (fun _ ↦ false)).continuous
    refine (continuous_fst.comp hc0).prodMk
      ((continuous_fst.comp (continuous_snd.comp hc0)).prodMk (continuous_pi fun k ↦ ?_))
    fin_cases k
    exacts [(hlam 0).min (hv 2).neg, (hlam 1).min (hv 0), (hlam 2).min (hv 1), (hlam 3).min hu]
  refine tendsto_lpNewton_quadratic_of_contDiffAt mem_omegaTilde_example2ZStar
    example2KKTSystemF_zStar hselect hF_cont.continuousAt
    (fun p ↦ (contDiff_example2SelectionPiece 0.02 p).continuous.continuousAt)
    (fun p _ ↦ ((contDiff_example2SelectionPiece 0.02 p).of_le le_top).contDiffAt)
    (fun p hp ↦ ?_) hσ₁ hσ₁_lt
  rw [activeSelection_example2ZStar, Set.mem_singleton_iff] at hp
  rw [hp]
  exact ker_fderiv_example2_activePiece

/-- The polyhedral feasible domain `example2OmegaTilde` is convex over `ℝ`. -/
theorem convex_example2OmegaTilde : Convex ℝ example2OmegaTilde := by
  intro x hx y hy a b ha hb _
  simp only [example2OmegaTilde, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_,
    add_nonneg (mul_nonneg ha hx.2.2.2.1) (mul_nonneg hb hy.2.2.2.1),
    add_nonneg (mul_nonneg ha hx.2.2.2.2) (mul_nonneg hb hy.2.2.2.2)⟩
  rw [neg_add, ← mul_neg, ← mul_neg]
  exact add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1)

private noncomputable def example2DeltaSeq : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => example2DeltaSeq k ^ 2 / (1 + example2DeltaSeq k)

private lemma example2DeltaSeq_bounds (k : ℕ) :
    0 < example2DeltaSeq k ∧ example2DeltaSeq k ≤ 1 / 2 := by
  induction k with
  | zero => simp [example2DeltaSeq]
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := ih
    dsimp only [example2DeltaSeq]
    have hden : 0 < 1 + example2DeltaSeq k := by linarith
    refine ⟨div_pos (sq_pos_of_pos hpos) hden, ?_⟩
    rw [div_le_iff₀ hden]
    nlinarith

private lemma example2DeltaSeq_succ_le_sq (k : ℕ) :
    example2DeltaSeq (k + 1) ≤ example2DeltaSeq k ^ 2 := by
  obtain ⟨hpos, _⟩ := example2DeltaSeq_bounds k
  dsimp only [example2DeltaSeq]
  exact div_le_self (sq_nonneg _) (by linarith)

private lemma example2DeltaSeq_le_pow (k : ℕ) :
    example2DeltaSeq k ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [example2DeltaSeq]
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := example2DeltaSeq_bounds k
    calc example2DeltaSeq (k + 1)
        ≤ example2DeltaSeq k ^ 2 := example2DeltaSeq_succ_le_sq k
      _ ≤ (1 / 2 : ℝ) * example2DeltaSeq k := by nlinarith
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) := by ring

private noncomputable def example2TrajZ (k : ℕ) : Example2KKTVar :=
  (![0, 0, 0], ![1, 1, 1, 0], 0.02 + example2DeltaSeq k)

private noncomputable def example2TrajEta (k : ℕ) : ℝ :=
  1 / (1 + example2DeltaSeq k)

private noncomputable def example2TrajD (k : ℕ) : Example2KKTVar :=
  (![0, 0, 0], ![0, 0, 0, 0], -example2DeltaSeq k / (1 + example2DeltaSeq k))

private lemma mem_omegaTilde_example2TrajZ (k : ℕ) :
    example2TrajZ k ∈ example2OmegaTilde := by
  have hpos := (example2DeltaSeq_bounds k).1
  refine ⟨fun j ↦ ?_, by dsimp [example2TrajZ]; linarith,
    by norm_num [example2TrajZ], by norm_num [example2TrajZ], by norm_num [example2TrajZ]⟩
  fin_cases j <;> norm_num [example2TrajZ]

private lemma example2TrajZ_add_d (k : ℕ) :
    example2TrajZ k + example2TrajD k = example2TrajZ (k + 1) := by
  have hpos := (example2DeltaSeq_bounds k).1
  have hden : (1 + example2DeltaSeq k : ℝ) ≠ 0 := by linarith
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j; fin_cases j <;> simp [example2TrajZ, example2TrajD]
  · ext j; fin_cases j <;> simp [example2TrajZ, example2TrajD]
  · simp only [Prod.snd_add, example2TrajZ, example2TrajD, example2DeltaSeq]
    field_simp
    ring

private lemma example2KKTSystemF_trajZ (k : ℕ) :
    example2KKTSystemF 0.02 (example2TrajZ k) =
      ((0 : Fin 3 → ℝ), example2DeltaSeq k, (0 : Fin 4 → ℝ)) := by
  have hpos := (example2DeltaSeq_bounds k).1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j; fin_cases j <;>
      norm_num [example2KKTSystemF, example2GradVLagrangian, example2TrajZ]
  · dsimp [example2KKTSystemF, example2TrajZ]
    ring
  · ext j; fin_cases j <;> simp [example2KKTSystemF, example2TrajZ,
      show (0 : ℝ) ≤ 0.02 + example2DeltaSeq k by linarith]

private lemma activeSelection_trajZ (k : ℕ) :
    example2ActiveMask ∈
      activeSelection (example2KKTSystemF 0.02) (example2SelectionPiece 0.02)
        (example2TrajZ k) := by
  rw [mem_activeSelection_iff, example2KKTSystemF_trajZ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j; fin_cases j <;>
      norm_num [example2SelectionPiece, example2GradVLagrangian, example2TrajZ]
  · dsimp [example2SelectionPiece, example2TrajZ]
    ring
  · ext j; fin_cases j <;>
      simp [example2SelectionPiece, example2ActiveMask, example2TrajZ]

private lemma fderiv_example2_activePiece_of_zero {z : Example2KKTVar}
    (hv0 : z.1 0 = 0) (hv1 : z.1 1 = 0) (hlam3 : z.2.1 3 = 0) (δz : Example2KKTVar) :
    fderiv ℝ (example2SelectionPiece 0.02 example2ActiveMask) z δz =
      (![-δz.2.1 1, -δz.2.1 2, δz.2.1 0],
       δz.2.2,
       ![-δz.1 2, δz.1 0, δz.1 1, δz.2.1 3]) := by
  let lv : Fin 3 → Example2KKTVar →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  let llam : Fin 4 → Example2KKTVar →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let lu : Example2KKTVar →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hlv : ∀ j, HasFDerivAt (fun w : Example2KKTVar ↦ w.1 j) (lv j) z :=
    fun j ↦ (lv j).hasFDerivAt
  have hllam : ∀ k, HasFDerivAt (fun w : Example2KKTVar ↦ w.2.1 k) (llam k) z :=
    fun k ↦ (llam k).hasFDerivAt
  have hlu : HasFDerivAt (fun w : Example2KKTVar ↦ w.2.2) lu z := lu.hasFDerivAt
  have hd1 : HasFDerivAt (fun w : Example2KKTVar ↦ example2GradVLagrangian w.1 w.2.1)
      (ContinuousLinearMap.pi ![-(llam 1), -(llam 2), llam 0]) z := by
    rw [hasFDerivAt_pi]; intro j; fin_cases j
    · have h := ((hasFDerivAt_const (1 : ℝ) z).fun_sub (hllam 1)).fun_add
        ((hllam 3).fun_mul (hlv 1))
      simpa [example2GradVLagrangian, hv1, hlam3] using h
    · have h := ((hasFDerivAt_const (1 : ℝ) z).fun_sub (hllam 2)).fun_add
        ((hllam 3).fun_mul (hlv 0))
      simpa [example2GradVLagrangian, hv0, hlam3] using h
    · have h := (hasFDerivAt_const (-1 : ℝ) z).fun_add (hllam 0)
      simpa [example2GradVLagrangian] using h
  have hd2 : HasFDerivAt (fun w : Example2KKTVar ↦ w.2.2 + w.1 0 * w.1 1 - (0.02 : ℝ))
      lu z := by
    have h := (hlu.fun_add ((hlv 0).fun_mul (hlv 1))).sub_const (0.02 : ℝ)
    simpa [hv0, hv1] using h
  have hd3 : HasFDerivAt
      (fun w : Example2KKTVar ↦
        ![if example2ActiveMask 0 then -w.1 2 else w.2.1 0,
          if example2ActiveMask 1 then w.1 0 else w.2.1 1,
          if example2ActiveMask 2 then w.1 1 else w.2.1 2,
          if example2ActiveMask 3 then w.2.2 else w.2.1 3])
      (ContinuousLinearMap.pi ![-(lv 2), lv 0, lv 1, llam 3]) z := by
    rw [hasFDerivAt_pi]; intro k; fin_cases k
    exacts [(hlv 2).neg, hlv 0, hlv 1, hllam 3]
  have htot : HasFDerivAt (example2SelectionPiece 0.02 example2ActiveMask) _ z :=
    hd1.prodMk (hd2.prodMk hd3)
  rw [htot.fderiv]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · ext j; fin_cases j <;> simp [llam]
  · ext k; fin_cases k <;> simp [lv, llam]

private lemma norm_codomain_mid {b : ℝ} (hb : 0 ≤ b) :
    ‖((0 : Fin 3 → ℝ), b, (0 : Fin 4 → ℝ))‖ = b := by
  simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hb, hb]

private lemma norm_var_last (c : ℝ) :
    ‖((0 : Fin 3 → ℝ), (0 : Fin 4 → ℝ), c)‖ = |c| := by
  simp [Prod.norm_def, Real.norm_eq_abs]

private lemma abs_snd_fst_le_norm (y : Example2KKTCodomain) : |y.2.1| ≤ ‖y‖ := by
  rw [Prod.norm_def, Prod.norm_def, ← Real.norm_eq_abs]
  exact (le_max_left _ _).trans (le_max_right _ _)

private lemma abs_snd_snd_le_norm (w : Example2KKTVar) : |w.2.2| ≤ ‖w‖ := by
  rw [Prod.norm_def, Prod.norm_def, ← Real.norm_eq_abs]
  exact (le_max_right _ _).trans (le_max_right _ _)

private lemma isLPNewtonSubproblemSol_traj (k : ℕ) :
    IsLPNewtonSubproblemSol (example2KKTSystemF 0.02) example2OmegaTilde
      (example2TrajZ k)
      (fderiv ℝ (example2SelectionPiece 0.02 example2ActiveMask) (example2TrajZ k))
      (example2TrajEta k) (example2TrajD k) := by
  set δ := example2DeltaSeq k
  have hδ : example2DeltaSeq k = δ := rfl
  obtain ⟨hpos, _⟩ := example2DeltaSeq_bounds k
  have hden : 0 < 1 + δ := by linarith
  have hF_eq : example2KKTSystemF 0.02 (example2TrajZ k) =
      ((0 : Fin 3 → ℝ), δ, (0 : Fin 4 → ℝ)) := example2KKTSystemF_trajZ k
  have hF_norm : ‖example2KKTSystemF 0.02 (example2TrajZ k)‖ = δ := by
    rw [hF_eq, norm_codomain_mid hpos.le]
  have hJ_apply : ∀ δz : Example2KKTVar,
      fderiv ℝ (example2SelectionPiece 0.02 example2ActiveMask) (example2TrajZ k) δz =
        (![-δz.2.1 1, -δz.2.1 2, δz.2.1 0],
         δz.2.2,
         ![-δz.1 2, δz.1 0, δz.1 1, δz.2.1 3]) :=
    fun δz ↦ fderiv_example2_activePiece_of_zero
      (by simp [example2TrajZ]) (by simp [example2TrajZ]) (by simp [example2TrajZ]) δz
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hF_norm]
    have hres : example2KKTSystemF 0.02 (example2TrajZ k) +
        (fderiv ℝ (example2SelectionPiece 0.02 example2ActiveMask) (example2TrajZ k))
          (example2TrajD k) =
        ((0 : Fin 3 → ℝ), δ ^ 2 / (1 + δ), (0 : Fin 4 → ℝ)) := by
      rw [hF_eq, hJ_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext j; fin_cases j <;> simp [example2TrajD]
      · simp only [Prod.snd_add, Prod.fst_add, example2TrajD, hδ]
        field_simp
        ring
      · ext j; fin_cases j <;> simp [example2TrajD]
    rw [hres, norm_codomain_mid (div_nonneg (sq_nonneg δ) hden.le)]
    simp only [example2TrajEta, hδ, one_div_mul_eq_div]
    rfl
  · rw [hF_norm]
    have hd_eq : example2TrajD k =
        ((0 : Fin 3 → ℝ), (0 : Fin 4 → ℝ), -δ / (1 + δ)) := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · ext j; fin_cases j <;> simp [example2TrajD]
      · ext j; fin_cases j <;> simp [example2TrajD]
    rw [hd_eq, norm_var_last, abs_div, abs_neg, abs_of_pos hpos, abs_of_pos hden]
    simp only [example2TrajEta, hδ, one_div_mul_eq_div]
    rfl
  · rw [example2TrajZ_add_d]
    exact mem_omegaTilde_example2TrajZ (k + 1)
  · intro η' d' ⟨h1, h2, _⟩
    rw [hF_norm, hF_eq, hJ_apply] at h1
    rw [hF_norm] at h2
    have hres_comp : |δ + d'.2.2| ≤ η' * δ ^ 2 := by
      have hcomp := abs_snd_fst_le_norm
        (((0 : Fin 3 → ℝ), δ, (0 : Fin 4 → ℝ)) +
          (![-d'.2.1 1, -d'.2.1 2, d'.2.1 0], d'.2.2,
            ![-d'.1 2, d'.1 0, d'.1 1, d'.2.1 3]))
      simpa using hcomp.trans h1
    have hd_comp : |d'.2.2| ≤ η' * δ := (abs_snd_snd_le_norm d').trans h2
    have hsum : δ ≤ η' * δ * (1 + δ) := by
      have hle1 : δ + d'.2.2 ≤ η' * δ ^ 2 := (le_abs_self _).trans hres_comp
      have hle2 : -d'.2.2 ≤ η' * δ := (neg_le_abs _).trans hd_comp
      linarith [show η' * δ * (1 + δ) = η' * δ ^ 2 + η' * δ by ring]
    have hdiv : 1 ≤ η' * (1 + δ) := by
      have hmul : 1 * δ ≤ (η' * (1 + δ)) * δ := by
        linarith [show (η' * (1 + δ)) * δ = η' * δ * (1 + δ) by ring]
      exact le_of_mul_le_mul_right hmul hpos
    exact (div_le_iff₀ hden).mpr (by simpa [example2TrajEta, hδ] using hdiv)

private lemma isMinArmijoStep_traj (k : ℕ) :
    IsMinArmijoStep (example2KKTSystemF 0.02) (example2TrajZ k) (example2TrajD k)
      (example2TrajEta k) (1 / 2) (1 / 2) 0 := by
  rw [isMinArmijoStep_zero_iff, satisfiesArmijoCondition_zero_iff, example2TrajZ_add_d]
  set δ := example2DeltaSeq k
  have hδ : example2DeltaSeq k = δ := rfl
  obtain ⟨hpos, _⟩ := example2DeltaSeq_bounds k
  have hpos1 := (example2DeltaSeq_bounds (k + 1)).1
  have hden : (1 + δ : ℝ) ≠ 0 := by linarith
  rw [lpNewtonDelta_def, example2KKTSystemF_trajZ (k + 1), norm_codomain_mid hpos1.le,
    example2KKTSystemF_trajZ k, norm_codomain_mid hpos.le]
  simp only [example2TrajEta, example2DeltaSeq, hδ]
  have hident :
      δ ^ 2 / (1 + δ) + δ / (2 * (1 + δ)) =
        δ + (1 / 2 : ℝ) * -(δ * (1 - 1 / (1 + δ) * δ)) := by
    field_simp
    ring
  have hgap : 0 ≤ δ / (2 * (1 + δ)) := by positivity
  linarith

private lemma norm_example2TrajZ_sub_zStar (k : ℕ) :
    ‖example2TrajZ k - example2ZStar‖ = example2DeltaSeq k := by
  have hpos := (example2DeltaSeq_bounds k).1
  have hsub : example2TrajZ k - example2ZStar =
      ((0 : Fin 3 → ℝ), (0 : Fin 4 → ℝ), example2DeltaSeq k) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j; fin_cases j <;> simp [example2TrajZ, example2ZStar]
    · ext j; fin_cases j <;> simp [example2TrajZ, example2ZStar]
    · simp only [Prod.snd_sub, example2TrajZ, example2ZStar]
      ring
  rw [hsub, norm_var_last, abs_of_pos hpos]

/-- Explicit LP-Newton trajectory witness for `\eqref{eg2}` (`τ = 0.02`) starting from
`((0, 0, 0), (1, 1, 1, 0), 0.52) ∈ example2OmegaTilde`, taking unit Armijo steps `m k = 0`
at every iteration and converging Q-quadratically (and Q-superlinearly) to `example2ZStar`. -/
theorem exists_example2_lpNewton_trajectory :
    ∃ (z : ℕ → Example2KKTVar) (p : ℕ → (Fin 4 → Bool))
      (η : ℕ → ℝ) (d : ℕ → Example2KKTVar) (m : ℕ → ℕ),
      IsLPNewtonTrajectory (example2KKTSystemF 0.02) (example2SelectionPiece 0.02)
        example2OmegaTilde (1 / 2) (1 / 2) z p η d m ∧
      Tendsto z atTop (𝓝 example2ZStar) ∧
      ConvergesQSuperlinearlyTo z example2ZStar ∧
      (∀ k, m k = 0) ∧
      (∀ k, z k ≠ example2ZStar) := by
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hdelta_lim : Tendsto example2DeltaSeq atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (example2DeltaSeq_bounds k).1.le) example2DeltaSeq_le_pow hpow_lim
  have hlim : Tendsto example2TrajZ atTop (𝓝 example2ZStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (by simpa [norm_example2TrajZ_sub_zStar] using hdelta_lim)
  refine ⟨example2TrajZ, fun _ ↦ example2ActiveMask, example2TrajEta, example2TrajD,
    fun _ ↦ 0, ?_, hlim, ?_, fun _ ↦ rfl, ?_⟩
  · intro k
    refine ⟨mem_omegaTilde_example2TrajZ k, activeSelection_trajZ k,
      isLPNewtonSubproblemSol_traj k, isMinArmijoStep_traj k, ?_⟩
    rw [pow_zero, one_smul, example2TrajZ_add_d]
  · exact convergesQSuperlinearlyTo_of_eventually_le_mul_sq (C := 1) hlim
      (Eventually.of_forall fun k ↦ by
        simpa [dist_eq_norm, norm_example2TrajZ_sub_zStar] using
          example2DeltaSeq_succ_le_sq k)
  · intro k heq
    have hpos := (example2DeltaSeq_bounds k).1
    have h2 : (example2TrajZ k).2.2 = example2ZStar.2.2 :=
      congrArg (fun w : Example2KKTVar ↦ w.2.2) heq
    simp only [example2TrajZ, example2ZStar] at h2
    linarith

end Example2

end Papers.arxiv_2312_10848
