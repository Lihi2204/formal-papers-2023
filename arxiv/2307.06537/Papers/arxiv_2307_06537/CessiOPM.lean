module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, James C.
   McWilliams, "Optimal Parameterizing Manifolds for Anticipating Tipping Points and
   Higher-order Critical Transitions", arXiv:2307.06537v2, https://arxiv.org/abs/2307.06537v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06537.Defs
public import Papers.arxiv_2307_06537.BackwardForward
public import Papers.arxiv_2307_06537.ExplicitFormulas
public import Papers.arxiv_2307_06537.Models
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-!
# Stommel–Cessi OPM Specialization and 9D Rayleigh–Bénard Conductive Eigenbasis

This module formalizes the remaining Stommel–Cessi OPM derivations from Section 4 and the
explicit 9-dimensional Rayleigh–Bénard conductive biorthogonal eigenbasis witness from Section 5
of M. D. Chekroun, H. Liu, and J. C. McWilliams, *Optimal Parameterizing Manifolds for
Anticipating Tipping Points and Higher-order Critical Transitions* (`arXiv:2307.06537v2`,
compiled from `OPM_transitions_arXiv_v2.tex`), under standard Lean axioms:

1. **Complex CLM and multilinear packaging of the Stommel–Cessi system**
   (Eqs. `Eq_Cessi_eig`, `Eq_Gk_eigen_TJmodel`): continuous linear operator `cessiLinearCLM` and
   symmetric continuous multilinear maps `cessiG2CLM`, `cessiG3CLM` on `EuclideanSpace ℂ (Fin 2)`
   agreeing with `cessiLinearMat`, `cessiG2`, `cessiG3` on real vectors, together with the
   biorthogonal eigenbasis projection identity `cessi_eigenbasis_system_eq`.
2. **Stommel–Cessi 1D OPM specialization and memory ODE** (Eqs. `Eq_OPM_Cessi`, `Eq_Z_term`,
   and the differential relation at line 752): specialization `opmTimeDepParam_cessi` of
   `opmTimeDepParam` to `mc = 1`, `ζ = 0`, and the memory integral ODE `hasDerivAt_cessiMemory`.
3. **Slow-manifold baseline and parameter-drift splitting** (Eqs. `Eq_F_drift`,
   `Cessi_model_v3`, `Eq_Cessi_reduced4`, `Eq_slow`): slow-manifold vector field `cessiSlowRHS`,
   its agreement with `cessiRHS` at `z = 1` (`cessiSlowRHS_eq_cessiRHS_fst`), and the exact drift
   decomposition `cessiRHS_drift_split` with its projection identity `cessiRHS_drift_proj`.
4. **9D Rayleigh–Bénard conductive biorthogonal eigenbasis** (Eqs. `RB_Linear_part_perturbed`,
   `Eq_RBC_eigenbasis`): explicit diagonalization `rbConductive_isBiorthogonalEigenbasis` of the
   non-self-adjoint conductive operator `rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0`.

## Main declarations

- `Papers.arxiv_2307_06537.cessiLinearCLM`, `cessiG2CLM`, `cessiG3CLM`
- `Papers.arxiv_2307_06537.cessi_eigenbasis_system_eq`
- `Papers.arxiv_2307_06537.opmTimeDepParam_cessi`
- `Papers.arxiv_2307_06537.hasDerivAt_cessiMemory`
- `Papers.arxiv_2307_06537.cessiSlowRHS`, `cessiSlowRHS_eq_cessiRHS_fst`
- `Papers.arxiv_2307_06537.cessiRHS_drift_split`, `cessiRHS_drift_proj`
- `Papers.arxiv_2307_06537.rbConductiveLam`, `rbConductiveEigenvector`,
  `rbConductiveDualEigenvector`, `rbConductive_isBiorthogonalEigenbasis`
-/

public section

open scoped InnerProductSpace
open Set

noncomputable section

namespace Papers.arxiv_2307_06537

/-! ### Part 1: Stommel–Cessi Complex Operators and Eigenbasis Projection -/

section StommelCessiComplex

private lemma euclideanSpace_fin2_norm_le (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ≤ ‖x 0‖ + ‖x 1‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h0 : 0 ≤ ‖x 0‖ := norm_nonneg _
  have h1 : 0 ≤ ‖x 1‖ := norm_nonneg _
  nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, mul_nonneg h0 h1]

private lemma euclideanSpace_apply_norm_le {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ‖x i‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x i

/-- The continuous linear operator on `EuclideanSpace ℂ (Fin 2)` induced by the Stommel–Cessi
Jacobian matrix `cessiLinearMat μ ε yb zb`. -/
def cessiLinearCLM (μ ε yb zb : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦
        WithLp.toLp 2 (((cessiLinearMat μ ε yb zb).map ((↑) : ℝ → ℂ)).mulVec δ.ofLp)
      map_add' := fun δ₁ δ₂ ↦ by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_add _ δ₁.ofLp δ₂.ofLp
      map_smul' := fun c δ ↦ by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_smul _ c δ.ofLp }

/-- Evaluation lemma for `cessiLinearCLM` on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp]
lemma cessiLinearCLM_apply (μ ε yb zb : ℝ) (δ : EuclideanSpace ℂ (Fin 2)) :
    (cessiLinearCLM μ ε yb zb δ).ofLp =
      ((cessiLinearMat μ ε yb zb).map ((↑) : ℝ → ℂ)).mulVec δ.ofLp := by
  rfl

/-- Agreement of `cessiLinearCLM` with `cessiLinearMat` on embedded real vectors. -/
theorem cessiLinearCLM_real (μ ε yb zb : ℝ) (v : Fin 2 → ℝ) :
    cessiLinearCLM μ ε yb zb (WithLp.toLp 2 (fun i ↦ ((v i : ℝ) : ℂ))) =
      WithLp.toLp 2 (fun i ↦ (((cessiLinearMat μ ε yb zb).mulVec v i : ℝ) : ℂ)) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [cessiLinearCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def cessiG2Fun (μ yb zb : ℝ) (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    Fin 2 → ℂ := fun i ↦
  let d0 : ℂ := u 0 1 - u 0 0
  let d1 : ℂ := u 1 1 - u 1 0
  match i with
  | 0 => -(μ : ℂ) * (yb : ℂ) * d0 * d1 -
      (μ : ℂ) * ((zb : ℂ) - (yb : ℂ)) * (u 0 0 * d1 + u 1 0 * d0)
  | 1 => -(μ : ℂ) * (zb : ℂ) * d0 * d1 -
      (μ : ℂ) * ((zb : ℂ) - (yb : ℂ)) * (u 0 1 * d1 + u 1 1 * d0)

private def cessiG2Multilinear (μ yb zb : ℝ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) where
  toFun u := WithLp.toLp 2 (cessiG2Fun μ yb zb u)
  map_update_add' u p x y := by
    fin_cases p <;> apply WithLp.ofLp_injective 2 <;> ext i <;> fin_cases i <;>
      simp [cessiG2Fun] <;> ring
  map_update_smul' u p c x := by
    fin_cases p <;> apply WithLp.ofLp_injective 2 <;> ext i <;> fin_cases i <;>
      simp [cessiG2Fun, RingHom.id_apply] <;> ring

private lemma cessiG2_comp_bound (a b : ℝ) (c d e f : ℂ) (u0 u1 : ℝ)
    (hc : ‖c‖ ≤ u0) (hd : ‖d‖ ≤ 2 * u1) (he : ‖e‖ ≤ u1) (hf : ‖f‖ ≤ 2 * u0) :
    ‖-(a : ℂ) * f * d - (b : ℂ) * (c * d + e * f)‖ ≤
      (4 * |a| + 4 * |b|) * (u0 * u1) := by
  have hu0 : 0 ≤ u0 := (norm_nonneg c).trans hc
  have hu1 : 0 ≤ u1 := (norm_nonneg e).trans he
  have h1 : ‖-(a : ℂ) * f * d‖ ≤ 4 * |a| * (u0 * u1) := by
    have ha : ‖-(a : ℂ)‖ = |a| := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, ha]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) hd (norm_nonneg _)
      (by positivity)).trans (by ring_nf; rfl)
  have h2 : ‖(b : ℂ) * (c * d + e * f)‖ ≤ 4 * |b| * (u0 * u1) := by
    have hb : ‖(b : ℂ)‖ = |b| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hcd : ‖c * d‖ ≤ 2 * (u0 * u1) := by
      rw [norm_mul]
      exact (mul_le_mul hc hd (norm_nonneg _) hu0).trans (by ring_nf; rfl)
    have hef : ‖e * f‖ ≤ 2 * (u0 * u1) := by
      rw [norm_mul]
      exact (mul_le_mul he hf (norm_nonneg _) hu1).trans (by ring_nf; rfl)
    rw [norm_mul, hb]
    have hsum : ‖c * d + e * f‖ ≤ 4 * (u0 * u1) :=
      (norm_add_le _ _).trans ((add_le_add hcd hef).trans (by ring_nf; rfl))
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans (by ring_nf; rfl)
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (by ring_nf; rfl))

private lemma cessiG2Multilinear_bound (μ yb zb : ℝ)
    (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    ‖cessiG2Multilinear μ yb zb u‖ ≤
      (4 * |μ * yb| + 4 * |μ * zb| + 8 * |μ * (zb - yb)|) * ∏ p : Fin 2, ‖u p‖ := by
  have hc : ∀ p i : Fin 2, ‖u p i‖ ≤ ‖u p‖ := fun p i ↦ euclideanSpace_apply_norm_le (u p) i
  have hd : ∀ p : Fin 2, ‖u p 1 - u p 0‖ ≤ 2 * ‖u p‖ := fun p ↦
    (norm_sub_le _ _).trans (by linarith [hc p 0, hc p 1])
  have h0 : ‖(cessiG2Multilinear μ yb zb u) 0‖ ≤
      (4 * |μ * yb| + 4 * |μ * (zb - yb)|) * (‖u 0‖ * ‖u 1‖) := by
    change ‖cessiG2Fun μ yb zb u 0‖ ≤ _
    simpa [cessiG2Fun, mul_assoc] using
      cessiG2_comp_bound (μ * yb) (μ * (zb - yb)) (u 0 0) (u 1 1 - u 1 0) (u 1 0)
        (u 0 1 - u 0 0) ‖u 0‖ ‖u 1‖ (hc 0 0) (hd 1) (hc 1 0) (hd 0)
  have h1 : ‖(cessiG2Multilinear μ yb zb u) 1‖ ≤
      (4 * |μ * zb| + 4 * |μ * (zb - yb)|) * (‖u 0‖ * ‖u 1‖) := by
    change ‖cessiG2Fun μ yb zb u 1‖ ≤ _
    simpa [cessiG2Fun, mul_assoc] using
      cessiG2_comp_bound (μ * zb) (μ * (zb - yb)) (u 0 1) (u 1 1 - u 1 0) (u 1 1)
        (u 0 1 - u 0 0) ‖u 0‖ ‖u 1‖ (hc 0 1) (hd 1) (hc 1 1) (hd 0)
  calc ‖cessiG2Multilinear μ yb zb u‖
      ≤ ‖(cessiG2Multilinear μ yb zb u) 0‖ + ‖(cessiG2Multilinear μ yb zb u) 1‖ :=
        euclideanSpace_fin2_norm_le _
    _ ≤ (4 * |μ * yb| + 4 * |μ * zb| + 8 * |μ * (zb - yb)|) * ∏ p : Fin 2, ‖u p‖ := by
        rw [Fin.prod_univ_two]; linarith

/-- The symmetric continuous bilinear map on `EuclideanSpace ℂ (Fin 2)` polarizing the quadratic
Stommel–Cessi nonlinearity `cessiG2 μ yb zb`. -/
def cessiG2CLM (μ yb zb : ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  (cessiG2Multilinear μ yb zb).mkContinuous
    (4 * |μ * yb| + 4 * |μ * zb| + 8 * |μ * (zb - yb)|) (cessiG2Multilinear_bound μ yb zb)

/-- Evaluation lemma for `cessiG2CLM` on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp]
lemma cessiG2CLM_apply (μ yb zb : ℝ) (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    cessiG2CLM μ yb zb u i =
      let d0 : ℂ := u 0 1 - u 0 0
      let d1 : ℂ := u 1 1 - u 1 0
      match i with
      | 0 => -(μ : ℂ) * (yb : ℂ) * d0 * d1 -
          (μ : ℂ) * ((zb : ℂ) - (yb : ℂ)) * (u 0 0 * d1 + u 1 0 * d0)
      | 1 => -(μ : ℂ) * (zb : ℂ) * d0 * d1 -
          (μ : ℂ) * ((zb : ℂ) - (yb : ℂ)) * (u 0 1 * d1 + u 1 1 * d0) := by
  rfl

/-- Agreement of `cessiG2CLM` on the diagonal with `cessiG2` on embedded real vectors. -/
theorem cessiG2CLM_real (μ yb zb : ℝ) (v : Fin 2 → ℝ) :
    cessiG2CLM μ yb zb (fun _ ↦ WithLp.toLp 2 (fun i ↦ ((v i : ℝ) : ℂ))) =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        match i with
        | 0 => ((cessiG2 μ yb zb (v 0) (v 1)).1 : ℂ)
        | 1 => ((cessiG2 μ yb zb (v 0) (v 1)).2 : ℂ)) := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [cessiG2CLM_apply, cessiG2_apply] <;> ring

private def cessiG3Fun (μ : ℝ) (u : Fin 3 → EuclideanSpace ℂ (Fin 2)) : Fin 2 → ℂ := fun i ↦
  let d0 : ℂ := u 0 1 - u 0 0
  let d1 : ℂ := u 1 1 - u 1 0
  let d2 : ℂ := u 2 1 - u 2 0
  (-((μ : ℂ) / 3) * (u 0 i * d1 * d2 + u 1 i * d0 * d2 + u 2 i * d0 * d1))

private lemma fin3_cases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by
  fin_cases p <;> simp

private lemma fin3_update_eq_0 [DecidableEq (Fin 3)] {α : Type*} (u : Fin 3 → α) :
    (∀ v, Function.update u 0 v 0 = v) ∧
    (∀ v, Function.update u 0 v 1 = u 1) ∧
    (∀ v, Function.update u 0 v 2 = u 2) :=
  ⟨fun v ↦ Function.update_self 0 v u,
   fun v ↦ Function.update_of_ne (Fin.ne_of_val_ne (by omega)) v u,
   fun v ↦ Function.update_of_ne (Fin.ne_of_val_ne (by omega)) v u⟩

private lemma fin3_update_eq_1 [DecidableEq (Fin 3)] {α : Type*} (u : Fin 3 → α) :
    (∀ v, Function.update u 1 v 0 = u 0) ∧
    (∀ v, Function.update u 1 v 1 = v) ∧
    (∀ v, Function.update u 1 v 2 = u 2) :=
  ⟨fun v ↦ Function.update_of_ne (Fin.ne_of_val_ne (by omega)) v u,
   fun v ↦ Function.update_self 1 v u,
   fun v ↦ Function.update_of_ne (Fin.ne_of_val_ne (by omega)) v u⟩

private lemma fin3_update_eq_2 [DecidableEq (Fin 3)] {α : Type*} (u : Fin 3 → α) :
    (∀ v, Function.update u 2 v 0 = u 0) ∧
    (∀ v, Function.update u 2 v 1 = u 1) ∧
    (∀ v, Function.update u 2 v 2 = v) :=
  ⟨fun v ↦ Function.update_of_ne (Fin.ne_of_val_ne (by omega)) v u,
   fun v ↦ Function.update_of_ne (Fin.ne_of_val_ne (by omega)) v u,
   fun v ↦ Function.update_self 2 v u⟩

private def cessiG3Multilinear (μ : ℝ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) where
  toFun u := WithLp.toLp 2 (cessiG3Fun μ u)
  map_update_add' u p x y := by
    rcases fin3_cases p with rfl | rfl | rfl
    · obtain ⟨h0, h1, h2⟩ := fin3_update_eq_0 u
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        (simp only [cessiG3Fun, h0, h1, h2, PiLp.add_apply]; ring)
    · obtain ⟨h0, h1, h2⟩ := fin3_update_eq_1 u
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        (simp only [cessiG3Fun, h0, h1, h2, PiLp.add_apply]; ring)
    · obtain ⟨h0, h1, h2⟩ := fin3_update_eq_2 u
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        (simp only [cessiG3Fun, h0, h1, h2, PiLp.add_apply]; ring)
  map_update_smul' u p c x := by
    rcases fin3_cases p with rfl | rfl | rfl
    · obtain ⟨h0, h1, h2⟩ := fin3_update_eq_0 u
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        (simp only [cessiG3Fun, h0, h1, h2, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring)
    · obtain ⟨h0, h1, h2⟩ := fin3_update_eq_1 u
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        (simp only [cessiG3Fun, h0, h1, h2, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring)
    · obtain ⟨h0, h1, h2⟩ := fin3_update_eq_2 u
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        (simp only [cessiG3Fun, h0, h1, h2, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring)

private lemma cessiG3Multilinear_bound (μ : ℝ) (u : Fin 3 → EuclideanSpace ℂ (Fin 2)) :
    ‖cessiG3Multilinear μ u‖ ≤ (8 * |μ|) * ∏ p : Fin 3, ‖u p‖ := by
  have hc : ∀ p : Fin 3, ∀ i : Fin 2, ‖u p i‖ ≤ ‖u p‖ := fun p i ↦
    euclideanSpace_apply_norm_le (u p) i
  have hd : ∀ p : Fin 3, ‖u p 1 - u p 0‖ ≤ 2 * ‖u p‖ := fun p ↦
    (norm_sub_le _ _).trans (by linarith [hc p 0, hc p 1])
  have hcomp : ∀ i : Fin 2, ‖(cessiG3Multilinear μ u) i‖ ≤
      4 * |μ| * (‖u 0‖ * ‖u 1‖ * ‖u 2‖) := fun i ↦ by
    change ‖cessiG3Fun μ u i‖ ≤ _
    dsimp only [cessiG3Fun]
    have hcoef : ‖-((μ : ℂ) / 3)‖ = |μ| / 3 := by
      rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hmul3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        ∀ a' b' c' : ℝ, a ≤ a' → b ≤ b' → c ≤ c' → a * b * c ≤ a' * b' * c' :=
      fun a b c ha hb hc' a' b' c' ha' hb' hc'' ↦
        mul_le_mul (mul_le_mul ha' hb' hb (ha.trans ha')) hc'' hc'
          (mul_nonneg (ha.trans ha') (hb.trans hb'))
    have ht0 : ‖u 0 i * (u 1 1 - u 1 0) * (u 2 1 - u 2 0)‖ ≤
        4 * (‖u 0‖ * ‖u 1‖ * ‖u 2‖) := by
      simpa only [norm_mul] using (hmul3 _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        ‖u 0‖ (2 * ‖u 1‖) (2 * ‖u 2‖) (hc 0 i) (hd 1) (hd 2)).trans (by ring_nf; rfl)
    have ht1 : ‖u 1 i * (u 0 1 - u 0 0) * (u 2 1 - u 2 0)‖ ≤
        4 * (‖u 0‖ * ‖u 1‖ * ‖u 2‖) := by
      simpa only [norm_mul] using (hmul3 _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        ‖u 1‖ (2 * ‖u 0‖) (2 * ‖u 2‖) (hc 1 i) (hd 0) (hd 2)).trans (by ring_nf; rfl)
    have ht2 : ‖u 2 i * (u 0 1 - u 0 0) * (u 1 1 - u 1 0)‖ ≤
        4 * (‖u 0‖ * ‖u 1‖ * ‖u 2‖) := by
      simpa only [norm_mul] using (hmul3 _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        ‖u 2‖ (2 * ‖u 0‖) (2 * ‖u 1‖) (hc 2 i) (hd 0) (hd 1)).trans (by ring_nf; rfl)
    have hsum : ‖u 0 i * (u 1 1 - u 1 0) * (u 2 1 - u 2 0) +
          u 1 i * (u 0 1 - u 0 0) * (u 2 1 - u 2 0) +
          u 2 i * (u 0 1 - u 0 0) * (u 1 1 - u 1 0)‖ ≤
        12 * (‖u 0‖ * ‖u 1‖ * ‖u 2‖) :=
      (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))
    rw [norm_mul, hcoef]
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg _) (by norm_num))).trans
      (by ring_nf; rfl)
  calc ‖cessiG3Multilinear μ u‖
      ≤ ‖(cessiG3Multilinear μ u) 0‖ + ‖(cessiG3Multilinear μ u) 1‖ :=
        euclideanSpace_fin2_norm_le _
    _ ≤ (8 * |μ|) * ∏ p : Fin 3, ‖u p‖ := by
        rw [Fin.prod_univ_three]
        linarith [hcomp 0, hcomp 1]

/-- The symmetric continuous trilinear map on `EuclideanSpace ℂ (Fin 2)` polarizing the cubic
Stommel–Cessi nonlinearity `cessiG3 μ`. -/
def cessiG3CLM (μ : ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  (cessiG3Multilinear μ).mkContinuous (8 * |μ|) (cessiG3Multilinear_bound μ)

/-- Evaluation lemma for `cessiG3CLM` on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp]
lemma cessiG3CLM_apply (μ : ℝ) (u : Fin 3 → EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    cessiG3CLM μ u i =
      let d0 : ℂ := u 0 1 - u 0 0
      let d1 : ℂ := u 1 1 - u 1 0
      let d2 : ℂ := u 2 1 - u 2 0
      (-((μ : ℂ) / 3) * (u 0 i * d1 * d2 + u 1 i * d0 * d2 + u 2 i * d0 * d1)) := by
  rfl

/-- Agreement of `cessiG3CLM` on the diagonal with `cessiG3` on embedded real vectors. -/
theorem cessiG3CLM_real (μ : ℝ) (v : Fin 2 → ℝ) :
    cessiG3CLM μ (fun _ ↦ WithLp.toLp 2 (fun i ↦ ((v i : ℝ) : ℂ))) =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        match i with
        | 0 => ((cessiG3 μ (v 0) (v 1)).1 : ℂ)
        | 1 => ((cessiG3 μ (v 0) (v 1)).2 : ℂ)) := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [cessiG3CLM_apply, cessiG3_apply] <;> ring

private lemma multilinear_eigenbasis_proj {N m : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hexp : ∀ x : EuclideanSpace ℂ (Fin N), x = ∑ k : Fin N, inner ℂ (eStar k) x • e k)
    (δ : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    inner ℂ (eStar j) (Gk (fun _ ↦ δ)) =
      ∑ idx : Fin m → Fin N,
        interactionCoeff Gk e eStar idx j * ∏ p : Fin m, inner ℂ (eStar (idx p)) δ := by
  conv_lhs => rw [hexp δ]
  have hmulti := Gk.toMultilinearMap.map_sum_finset
    (g := fun (_ : Fin m) (k : Fin N) ↦ inner ℂ (eStar k) δ • e k)
    (A := fun _ : Fin m ↦ (Finset.univ : Finset (Fin N)))
  simp only [ContinuousMultilinearMap.coe_coe, ContinuousMultilinearMap.map_smul_univ,
    Fintype.piFinset_univ] at hmulti
  rw [hmulti, inner_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [inner_smul_right, interactionCoeff_def, mul_comm]

/-- Eigenbasis projection of the Stommel–Cessi fluctuation system onto a biorthogonal eigenmode
`eStar j`. -/
theorem cessi_eigenbasis_system_eq (μ ε yb zb : ℝ) {lam : Fin 2 → ℂ}
    {e eStar : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hEig : IsBiorthogonalEigenbasis (cessiLinearCLM μ ε yb zb) lam e eStar)
    (σVec δ : EuclideanSpace ℂ (Fin 2)) (j : Fin 2) :
    inner ℂ (eStar j)
        (cessiLinearCLM μ ε yb zb δ + cessiG2CLM μ yb zb (fun _ ↦ δ) +
          cessiG3CLM μ (fun _ ↦ δ) + σVec) =
      lam j * inner ℂ (eStar j) δ +
      (∑ k : Fin 2, ∑ l : Fin 2,
        interactionCoeff (cessiG2CLM μ yb zb) e eStar ![k, l] j *
          inner ℂ (eStar k) δ * inner ℂ (eStar l) δ) +
      (∑ k : Fin 2, ∑ l : Fin 2, ∑ m : Fin 2,
        interactionCoeff (cessiG3CLM μ) e eStar ![k, l, m] j *
          inner ℂ (eStar k) δ * inner ℂ (eStar l) δ * inner ℂ (eStar m) δ) +
      inner ℂ (eStar j) σVec := by
  rw [isBiorthogonalEigenbasis_iff] at hEig
  rcases hEig with ⟨hA, hBiorth, hExpand⟩
  rw [inner_add_right, inner_add_right, inner_add_right]
  have hlin : inner ℂ (eStar j) (cessiLinearCLM μ ε yb zb δ) =
      lam j * inner ℂ (eStar j) δ := by
    conv_lhs => rw [hExpand δ]
    rw [map_sum, inner_sum]
    have hterm : ∀ k : Fin 2,
        inner ℂ (eStar j) (cessiLinearCLM μ ε yb zb (inner ℂ (eStar k) δ • e k)) =
          if k = j then lam j * inner ℂ (eStar j) δ else 0 := fun k ↦ by
      rw [map_smul, hA k, inner_smul_right, inner_smul_right, hBiorth k j]
      split_ifs with hkj
      · subst hkj; ring
      · simp
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    simp
  have hg2 : inner ℂ (eStar j) (cessiG2CLM μ yb zb (fun _ ↦ δ)) =
      ∑ k : Fin 2, ∑ l : Fin 2,
        interactionCoeff (cessiG2CLM μ yb zb) e eStar ![k, l] j *
          inner ℂ (eStar k) δ * inner ℂ (eStar l) δ := by
    rw [multilinear_eigenbasis_proj (cessiG2CLM μ yb zb) hExpand δ j]
    rw [Fintype.sum_equiv (piFinTwoEquiv (fun _ ↦ Fin 2)) _
      (fun p ↦ interactionCoeff (cessiG2CLM μ yb zb) e eStar ![p.1, p.2] j *
        inner ℂ (eStar p.1) δ * inner ℂ (eStar p.2) δ) ?_]
    · exact Fintype.sum_prod_type _
    · intro idx
      have hidx : idx = ![idx 0, idx 1] := by
        ext q
        fin_cases q <;> rfl
      conv_lhs => rw [hidx]
      simp [Fin.prod_univ_two, mul_assoc]
  have hg3 : inner ℂ (eStar j) (cessiG3CLM μ (fun _ ↦ δ)) =
      ∑ k : Fin 2, ∑ l : Fin 2, ∑ m : Fin 2,
        interactionCoeff (cessiG3CLM μ) e eStar ![k, l, m] j *
          inner ℂ (eStar k) δ * inner ℂ (eStar l) δ * inner ℂ (eStar m) δ := by
    rw [multilinear_eigenbasis_proj (cessiG3CLM μ) hExpand δ j]
    let e3 : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun f ↦ (f 0, f 1, f 2)
        invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        left_inv := fun f ↦ by ext q; fin_cases q <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e3 _
      (fun p ↦ interactionCoeff (cessiG3CLM μ) e eStar ![p.1, p.2.1, p.2.2] j *
        inner ℂ (eStar p.1) δ * inner ℂ (eStar p.2.1) δ * inner ℂ (eStar p.2.2) δ) ?_]
    · simp only [Fintype.sum_prod_type]
    · intro idx
      have hidx : idx = ![idx 0, idx 1, idx 2] := by
        ext q
        fin_cases q <;> rfl
      have he3 : ∀ f : Fin 3 → Fin 2, e3 f = (f 0, f 1, f 2) := fun _ ↦ rfl
      conv_lhs => rw [hidx]
      simp [he3, Fin.prod_univ_three, mul_assoc]
  rw [hlin, hg2, hg3]

end StommelCessiComplex

/-! ### Part 2: Stommel–Cessi 1D OPM Specialization and Memory ODE -/

section StommelCessiOPM

/-- Specialization of the general time-dependent OPM parameterization `opmTimeDepParam` to the
one-dimensional coarse mode of the Stommel–Cessi model with zero initial value. -/
theorem opmTimeDepParam_cessi (lam : Fin 2 → ℂ) (B11_2 σ2 : ℂ) (fn : ℝ → ℂ) (τ : ℝ)
    (X : Fin 1 → ℂ) (t : ℝ) :
    opmTimeDepParam (fun _ : Fin 1 ↦ lam 0) (lam 1) (fun _ _ : Fin 1 ↦ B11_2) σ2 0 fn τ X t =
      opmCoeffD τ (lam 0) (lam 0) (lam 1) * B11_2 * X 0 * X 0 +
        σ2 * exogenousMemoryIntegral (lam 1) fn τ t := by
  rw [opmTimeDepParam_def]
  simp
  ring

/-- Differential equation satisfied by the Stommel–Cessi memory process `Z` driven by a
continuous forcing path `wdot`. -/
theorem hasDerivAt_cessiMemory (lam2 σ2 : ℂ) {wdot : ℝ → ℂ} (hwdot : Continuous wdot)
    (τ t : ℝ) :
    let Z : ℝ → ℂ := fun s ↦ σ2 * exogenousMemoryIntegral lam2 wdot τ s
    HasDerivAt Z
      (lam2 * Z t + σ2 * wdot t - σ2 * Complex.exp (lam2 * (τ : ℂ)) * wdot (t - τ)) t := by
  intro Z
  have h := (hasDerivAt_exogenousMemoryIntegral lam2 hwdot τ t).const_mul σ2
  convert h using 1
  simp only [Z]
  ring

end StommelCessiOPM

/-! ### Part 3: Stommel–Cessi Slow Manifold Baseline and Drift Split -/

section StommelCessiDriftSlow

/-- Right-hand side of the slow-manifold reduced Stommel–Cessi equation obtained by fixing the
temperature coordinate to `1`. -/
def cessiSlowRHS (F μ y : ℝ) : ℝ :=
  F - y * (1 + μ * (1 - y) ^ 2)

/-- Definitional equality for `cessiSlowRHS`. -/
lemma cessiSlowRHS_def (F μ : ℝ) :
    cessiSlowRHS F μ = fun y ↦ F - y * (1 + μ * (1 - y) ^ 2) := by
  rfl

/-- Evaluation lemma for `cessiSlowRHS`. -/
@[simp]
lemma cessiSlowRHS_apply (F μ y : ℝ) :
    cessiSlowRHS F μ y = F - y * (1 + μ * (1 - y) ^ 2) := by
  rfl

/-- At `z = 1`, the first component of the full Stommel–Cessi vector field `cessiRHS` equals
`cessiSlowRHS`. -/
theorem cessiSlowRHS_eq_cessiRHS_fst (F μ ε y : ℝ) :
    (cessiRHS F μ ε y 1).1 = cessiSlowRHS F μ y := by
  simp [cessiRHS_apply, cessiSlowRHS_apply]

/-- Drift decomposition of the forced Stommel–Cessi vector field relative to a fixed reference
flux `F_ref`. -/
theorem cessiRHS_drift_split (F : ℝ → ℝ) (F_ref μ ε y z t : ℝ) :
    cessiRHS (F t) μ ε y z =
      ((cessiRHS F_ref μ ε y z).1 + (F t - F_ref), (cessiRHS F_ref μ ε y z).2) := by
  apply Prod.ext <;> simp [cessiRHS_apply]

/-- Projection of the drifted Stommel–Cessi vector field onto the leading dual eigenvector
`e1Star` splits into the reference-flux projection plus the scalar drift forcing term. -/
theorem cessiRHS_drift_proj (F : ℝ → ℝ) (F_ref μ ε y z t : ℝ)
    (e1Star : EuclideanSpace ℂ (Fin 2)) :
    let toLpC : ℝ × ℝ → EuclideanSpace ℂ (Fin 2) := fun p ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => (p.1 : ℂ) | 1 => (p.2 : ℂ))
    inner ℂ e1Star (toLpC (cessiRHS (F t) μ ε y z)) =
      inner ℂ e1Star (toLpC (cessiRHS F_ref μ ε y z)) +
        ((F t - F_ref : ℝ) : ℂ) * inner ℂ e1Star (toLpC (1, 0)) := by
  intro toLpC
  have hv : toLpC (cessiRHS (F t) μ ε y z) =
      toLpC (cessiRHS F_ref μ ε y z) + ((F t - F_ref : ℝ) : ℂ) • toLpC (1, 0) := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [cessiRHS_drift_split F F_ref μ ε y z t]
    fin_cases i <;> simp [toLpC]
  rw [hv, inner_add_right, inner_smul_right]

end StommelCessiDriftSlow

/-! ### Part 4: 9D Rayleigh–Bénard Conductive Biorthogonal Eigenbasis -/

section RayleighBenardConductive

/-- Eigenvalues of the conductive 9D Rayleigh–Bénard linear operator
`rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0`. -/
def rbConductiveLam (j : Fin 9) : ℂ :=
  match j with
  | 0 => -(1 / 2 : ℂ)
  | 1 => -(1 / 2 : ℂ)
  | 2 => -(2 / 3 : ℂ)
  | 3 => -1
  | 4 => -(5 / 3 : ℂ)
  | 5 => -(5 / 3 : ℂ)
  | 6 => -(8 / 3 : ℂ)
  | 7 => -(10 / 3 : ℂ)
  | 8 => -(10 / 3 : ℂ)

/-- Definitional equality for `rbConductiveLam`. -/
lemma rbConductiveLam_def :
    rbConductiveLam = fun j : Fin 9 ↦
      match j with
      | 0 => -(1 / 2 : ℂ)
      | 1 => -(1 / 2 : ℂ)
      | 2 => -(2 / 3 : ℂ)
      | 3 => -1
      | 4 => -(5 / 3 : ℂ)
      | 5 => -(5 / 3 : ℂ)
      | 6 => -(8 / 3 : ℂ)
      | 7 => -(10 / 3 : ℂ)
      | 8 => -(10 / 3 : ℂ) := by
  rfl

/-- Evaluation lemma for `rbConductiveLam`. -/
@[simp]
lemma rbConductiveLam_apply (j : Fin 9) :
    rbConductiveLam j =
      match j with
      | 0 => -(1 / 2 : ℂ)
      | 1 => -(1 / 2 : ℂ)
      | 2 => -(2 / 3 : ℂ)
      | 3 => -1
      | 4 => -(5 / 3 : ℂ)
      | 5 => -(5 / 3 : ℂ)
      | 6 => -(8 / 3 : ℂ)
      | 7 => -(10 / 3 : ℂ)
      | 8 => -(10 / 3 : ℂ) := by
  rfl

/-- Right eigenvectors of the conductive 9D Rayleigh–Bénard linear operator
`rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0`. -/
def rbConductiveEigenvector (j : Fin 9) : EuclideanSpace ℂ (Fin 9) :=
  match j with
  | 0 => EuclideanSpace.single 1 1
  | 1 => EuclideanSpace.single 3 1
  | 2 => EuclideanSpace.single 4 1
  | 3 => (1 / 2 : ℂ) • EuclideanSpace.single 1 1 -
      (1 / 2 : ℂ) • EuclideanSpace.single 3 1 + EuclideanSpace.single 8 1
  | 4 => EuclideanSpace.single 0 1
  | 5 => EuclideanSpace.single 2 1
  | 6 => EuclideanSpace.single 5 1
  | 7 => (9 / 50 : ℂ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 6 1
  | 8 => -((9 / 50 : ℂ) • EuclideanSpace.single 2 1) + EuclideanSpace.single 7 1

/-- Definitional equality for `rbConductiveEigenvector`. -/
lemma rbConductiveEigenvector_def :
    rbConductiveEigenvector = fun j : Fin 9 ↦
      match j with
      | 0 => EuclideanSpace.single 1 1
      | 1 => EuclideanSpace.single 3 1
      | 2 => EuclideanSpace.single 4 1
      | 3 => (1 / 2 : ℂ) • EuclideanSpace.single 1 1 -
          (1 / 2 : ℂ) • EuclideanSpace.single 3 1 + EuclideanSpace.single 8 1
      | 4 => EuclideanSpace.single 0 1
      | 5 => EuclideanSpace.single 2 1
      | 6 => EuclideanSpace.single 5 1
      | 7 => (9 / 50 : ℂ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 6 1
      | 8 => -((9 / 50 : ℂ) • EuclideanSpace.single 2 1) + EuclideanSpace.single 7 1 := by
  rfl

/-- Evaluation lemma for `rbConductiveEigenvector`. -/
@[simp]
lemma rbConductiveEigenvector_apply (j : Fin 9) :
    rbConductiveEigenvector j =
      match j with
      | 0 => EuclideanSpace.single 1 1
      | 1 => EuclideanSpace.single 3 1
      | 2 => EuclideanSpace.single 4 1
      | 3 => (1 / 2 : ℂ) • EuclideanSpace.single 1 1 -
          (1 / 2 : ℂ) • EuclideanSpace.single 3 1 + EuclideanSpace.single 8 1
      | 4 => EuclideanSpace.single 0 1
      | 5 => EuclideanSpace.single 2 1
      | 6 => EuclideanSpace.single 5 1
      | 7 => (9 / 50 : ℂ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 6 1
      | 8 => -((9 / 50 : ℂ) • EuclideanSpace.single 2 1) + EuclideanSpace.single 7 1 := by
  rfl

/-- Biorthogonal dual eigenvectors of the conductive 9D Rayleigh–Bénard linear operator
`rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0`. -/
def rbConductiveDualEigenvector (j : Fin 9) : EuclideanSpace ℂ (Fin 9) :=
  match j with
  | 0 => EuclideanSpace.single 1 1 - (1 / 2 : ℂ) • EuclideanSpace.single 8 1
  | 1 => EuclideanSpace.single 3 1 + (1 / 2 : ℂ) • EuclideanSpace.single 8 1
  | 2 => EuclideanSpace.single 4 1
  | 3 => EuclideanSpace.single 8 1
  | 4 => EuclideanSpace.single 0 1 - (9 / 50 : ℂ) • EuclideanSpace.single 6 1
  | 5 => EuclideanSpace.single 2 1 + (9 / 50 : ℂ) • EuclideanSpace.single 7 1
  | 6 => EuclideanSpace.single 5 1
  | 7 => EuclideanSpace.single 6 1
  | 8 => EuclideanSpace.single 7 1

/-- Definitional equality for `rbConductiveDualEigenvector`. -/
lemma rbConductiveDualEigenvector_def :
    rbConductiveDualEigenvector = fun j : Fin 9 ↦
      match j with
      | 0 => EuclideanSpace.single 1 1 - (1 / 2 : ℂ) • EuclideanSpace.single 8 1
      | 1 => EuclideanSpace.single 3 1 + (1 / 2 : ℂ) • EuclideanSpace.single 8 1
      | 2 => EuclideanSpace.single 4 1
      | 3 => EuclideanSpace.single 8 1
      | 4 => EuclideanSpace.single 0 1 - (9 / 50 : ℂ) • EuclideanSpace.single 6 1
      | 5 => EuclideanSpace.single 2 1 + (9 / 50 : ℂ) • EuclideanSpace.single 7 1
      | 6 => EuclideanSpace.single 5 1
      | 7 => EuclideanSpace.single 6 1
      | 8 => EuclideanSpace.single 7 1 := by
  rfl

/-- Evaluation lemma for `rbConductiveDualEigenvector`. -/
@[simp]
lemma rbConductiveDualEigenvector_apply (j : Fin 9) :
    rbConductiveDualEigenvector j =
      match j with
      | 0 => EuclideanSpace.single 1 1 - (1 / 2 : ℂ) • EuclideanSpace.single 8 1
      | 1 => EuclideanSpace.single 3 1 + (1 / 2 : ℂ) • EuclideanSpace.single 8 1
      | 2 => EuclideanSpace.single 4 1
      | 3 => EuclideanSpace.single 8 1
      | 4 => EuclideanSpace.single 0 1 - (9 / 50 : ℂ) • EuclideanSpace.single 6 1
      | 5 => EuclideanSpace.single 2 1 + (9 / 50 : ℂ) • EuclideanSpace.single 7 1
      | 6 => EuclideanSpace.single 5 1
      | 7 => EuclideanSpace.single 6 1
      | 8 => EuclideanSpace.single 7 1 := by
  rfl

private lemma rbPerturbedLinear_zero_eq (σ r a : ℝ) (δ : Fin 9 → ℂ) :
    rbPerturbedLinear σ r a 0 δ = (rbLinearMat σ r a).mulVec δ := by
  have hL : rbBilinear a 0 δ = 0 := by
    funext i
    fin_cases i <;> simp [rbBilinear_apply]
  have hR : rbBilinear a δ 0 = 0 := by
    funext i
    fin_cases i <;> simp [rbBilinear_apply]
  simp [rbPerturbedLinear_apply, hL, hR]

private lemma fin9_sum {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ j : Fin 9, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ]
  abel

private lemma rbConductive_mulVec (δ : Fin 9 → ℂ) (k : Fin 9) :
    (rbLinearMat (1 / 2) 0 (1 / 2)).mulVec δ k =
      match k with
      | 0 => -(5 / 3 : ℂ) * δ 0 - (3 / 10 : ℂ) * δ 6
      | 1 => -(1 / 2 : ℂ) * δ 1 - (1 / 4 : ℂ) * δ 8
      | 2 => -(5 / 3 : ℂ) * δ 2 + (3 / 10 : ℂ) * δ 7
      | 3 => -(1 / 2 : ℂ) * δ 3 + (1 / 4 : ℂ) * δ 8
      | 4 => -(2 / 3 : ℂ) * δ 4
      | 5 => -(8 / 3 : ℂ) * δ 5
      | 6 => -(10 / 3 : ℂ) * δ 6
      | 7 => -(10 / 3 : ℂ) * δ 7
      | 8 => -δ 8 := by
  obtain ⟨hb1, hb2, _, _, hb5, hb6⟩ := rbCoeffs_at_half
  have hb1c : (rbB1 (1 / 2) : ℂ) = 10 / 3 := by
    simpa using congrArg Complex.ofReal hb1
  have hb2c : (rbB2 (1 / 2) : ℂ) = 3 / 5 := by
    simpa using congrArg Complex.ofReal hb2
  have hb5c : (rbB5 (1 / 2) : ℂ) = 4 / 3 := by
    simpa using congrArg Complex.ofReal hb5
  have hb6c : (rbB6 (1 / 2) : ℂ) = 8 / 3 := by
    simpa using congrArg Complex.ofReal hb6
  fin_cases k <;>
    (rw [Matrix.mulVec, dotProduct, fin9_sum]
     simp only [rbLinearMat_apply, hb1c, hb2c, hb5c, hb6c]
     push_cast
     ring)

private lemma rbConductive_apply_single (k : Fin 9) :
    rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0 (EuclideanSpace.single k (1 : ℂ)) =
      match k with
      | 0 => -(5 / 3 : ℂ) • EuclideanSpace.single 0 1
      | 1 => -(1 / 2 : ℂ) • EuclideanSpace.single 1 1
      | 2 => -(5 / 3 : ℂ) • EuclideanSpace.single 2 1
      | 3 => -(1 / 2 : ℂ) • EuclideanSpace.single 3 1
      | 4 => -(2 / 3 : ℂ) • EuclideanSpace.single 4 1
      | 5 => -(8 / 3 : ℂ) • EuclideanSpace.single 5 1
      | 6 => -(3 / 10 : ℂ) • EuclideanSpace.single 0 1 -
          (10 / 3 : ℂ) • EuclideanSpace.single 6 1
      | 7 => (3 / 10 : ℂ) • EuclideanSpace.single 2 1 -
          (10 / 3 : ℂ) • EuclideanSpace.single 7 1
      | 8 => -(1 / 4 : ℂ) • EuclideanSpace.single 1 1 +
          (1 / 4 : ℂ) • EuclideanSpace.single 3 1 - EuclideanSpace.single 8 1 := by
  fin_cases k <;>
    (apply WithLp.ofLp_injective 2
     ext m
     rw [rbPerturbedLinearCLM_apply]
     change rbPerturbedLinear (1 / 2) 0 (1 / 2) 0
       (EuclideanSpace.single _ (1 : ℂ)).ofLp m = _
     rw [rbPerturbedLinear_zero_eq, rbConductive_mulVec]
     fin_cases m <;> simp)

private lemma rbConductive_inner_dual (j : Fin 9) (x : EuclideanSpace ℂ (Fin 9)) :
    inner ℂ (rbConductiveDualEigenvector j) x =
      match j with
      | 0 => x 1 - (1 / 2 : ℂ) * x 8
      | 1 => x 3 + (1 / 2 : ℂ) * x 8
      | 2 => x 4
      | 3 => x 8
      | 4 => x 0 - (9 / 50 : ℂ) * x 6
      | 5 => x 2 + (9 / 50 : ℂ) * x 7
      | 6 => x 5
      | 7 => x 6
      | 8 => x 7 := by
  have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have h950 : (starRingEnd ℂ) (9 / 50 : ℂ) = 9 / 50 := by
    rw [show (9 / 50 : ℂ) = ((9 / 50 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  fin_cases j <;>
    simp only [rbConductiveDualEigenvector_apply, inner_sub_left, inner_add_left,
      inner_smul_left, EuclideanSpace.inner_single_left, h12, h950, map_one, one_mul]

private lemma euclideanSpace_fin9_sum_single (x : EuclideanSpace ℂ (Fin 9)) :
    x = ∑ k : Fin 9, x k • EuclideanSpace.single k (1 : ℂ) := by
  apply WithLp.ofLp_injective 2
  ext m
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single m]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- The conductive 9D Rayleigh–Bénard linear operator `rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0`
is genuinely non-self-adjoint diagonalizable with biorthogonal spectral decomposition
`(rbConductiveLam, rbConductiveEigenvector, rbConductiveDualEigenvector)`. -/
theorem rbConductive_isBiorthogonalEigenbasis :
    IsBiorthogonalEigenbasis (rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0)
      rbConductiveLam rbConductiveEigenvector rbConductiveDualEigenvector := by
  rw [isBiorthogonalEigenbasis_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      simp only [rbConductiveEigenvector_apply, rbConductiveLam_apply,
        map_add, map_sub, map_neg, map_smul, rbConductive_apply_single] <;>
      module
  · intro i j
    rw [rbConductive_inner_dual]
    fin_cases j <;> fin_cases i <;>
      simp [rbConductiveEigenvector_apply]
  · intro x
    conv_lhs => rw [euclideanSpace_fin9_sum_single x]
    rw [fin9_sum, fin9_sum]
    simp only [rbConductive_inner_dual, rbConductiveEigenvector_apply]
    module

end RayleighBenardConductive

end Papers.arxiv_2307_06537

end
