module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.PoissonMap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Non-Canonical Magnetic Poisson Flows and Charged Particle Test Case

Section 5.3 (`Main_Elsarticle.tex` lines 1109–1321, Eqs. 48–59) of Eldred, Gay-Balmaz, Huraka,
and Putkaradze (`arXiv:2308.15349v1`) under standard Lean axioms: `magneticPoisson6D`,
`magneticPoisson4D`, `rpow_three_halves_eq_sqrt_pow_three`, `benchmarkCanonicalMomentum`,
`magIntegratedPhi`, `magT1`, `magT2`, `magT2_comp_magT1_eq_iff`, and discrepancy counterexamples
`magT1Printed_zero_ne_id`, `not_hasDerivAt_magT1Printed_hamiltonianVec`,
`not_isPoissonMap_magT1Printed`, and `planarAngMom_lieDeriv_ne_printed_of_mass_two`.

## Source correspondence

- `Main_Elsarticle.tex` (`arXiv:2308.15349v1`, lines 1109–1321):
  Section 5.3, Eqs. (48)–(59).

## Formalization Notes

- Eq. (52) (`Main_Elsarticle.tex:1176`): under Eq. (48) (`Main_Elsarticle.tex:1111-1134`) and
  Eq. (49) (`Main_Elsarticle.tex:1139-1141`), radial planar motion satisfies
  $\dot{M}_3 = -(q / m) B_3(r) r \dot{r}$ rather than $-q B_3(r) r \dot{r}$ when $m \neq 1$
  (`planarAngMom_lieDeriv_ne_printed_of_mass_two`, `hasDerivAt_planarAngMom_radial`).
- Eqs. (56) and (58) (`Main_Elsarticle.tex:1225-1237,1279-1281`): in $\mathbf{T}_1$, row 4
  prints $x_1(0)$ instead of $x_2(0)$ and rows 1–2 omit the $\alpha_2, \alpha_1$ weights on
  $\Delta\Phi$ (`magT1Printed_zero_ne_id`, `not_hasDerivAt_magT1Printed_hamiltonianVec`,
  `not_isPoissonMap_magT1Printed`, `magT1`, `magT2_comp_magT1_eq_iff`).
-/

public section
noncomputable section
namespace Papers.arxiv_2308_15349
open PaperLib PaperLib.Dynamics Dynamics Filter Function Matrix MeasureTheory TauCeti
open scoped ContDiff Matrix Topology

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | 0 => h0 | 1 => h1
private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2
private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
private lemma deriv_congr {f g : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt g d t)
    (heq : ∀ s, f s = g s := by intro _; rfl) : HasDerivAt f d t :=
  h.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
@[simp] private lemma fderiv_coord_single {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ ↦ y j) x (Pi.single i 1) = if i = j then 1 else 0 := by
  rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]; simp [Pi.single_apply, eq_comm]
private lemma partialDeriv_sq {n : ℕ} (k i : Fin n) (x : Fin n → ℝ) :
    partialDeriv k (fun y : Fin n → ℝ ↦ y i ^ 2) x = if k = i then 2 * x i else 0 := by
  rw [show (fun y : Fin n → ℝ ↦ y i ^ 2) = fun y ↦ y i * y i from funext fun y ↦ sq (y i),
    partialDeriv_mul k (differentiableAt_apply i x) (differentiableAt_apply i x)]
  by_cases h : k = i <;> simp [h]; ring
private lemma partialDeriv_coord_add {n : ℕ} (k i : Fin n) {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g y) :
    partialDeriv k (fun z ↦ z i + g z) y = (if k = i then 1 else 0) + partialDeriv k g y := by
  rw [partialDeriv_add k (differentiableAt_apply i y) hg]; simp
private lemma partialDeriv_add_const_coord {n : ℕ} (j i : Fin n) (c : ℝ) (y : Fin n → ℝ) :
    partialDeriv j (fun z : Fin n → ℝ ↦ z i + c) y = if j = i then 1 else 0 := by
  rw [partialDeriv_coord_add j i (differentiableAt_const c), partialDeriv_const, add_zero]
private lemma grad_affine4 (a0 a1 a2 a3 c : ℝ) (y : Fin 4 → ℝ) :
    grad (fun z : Fin 4 → ℝ ↦ a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + c) y =
      ![a0, a1, a2, a3] := by
  ext k; rw [grad_apply]; iterate 4 rw [partialDeriv_add k (by fun_prop) (by fun_prop)]
  (iterate 4 rw [partialDeriv_const_mul]); rw [partialDeriv_const]; fin_cases k <;> simp
private lemma hasDerivAt_comp_line {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact hf0.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
private lemma partialDeriv_indep {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {b : Fin n}
    (h : ∀ t : ℝ, f (x + t • Pi.single b 1) = f x) : partialDeriv b f x = 0 := by
  rw [partialDeriv_apply]; by_cases hf : DifferentiableAt ℝ f x
  · have hc := hasDerivAt_comp_line (v := Pi.single b 1) hf
    simp_rw [h] at hc; exact hc.unique (hasDerivAt_const 0 (f x))
  · rw [fderiv_zero_of_not_differentiableAt hf, zero_apply]
private lemma sum3_rot {α : Type*} [Fintype α] (F : α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
private lemma isPoissonOperatorField_of_schouten {n : ℕ}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hskew : IsSkewSymmetricOperatorField J)
    (hdiff : ∀ i j, Differentiable ℝ (fun x ↦ J x i j))
    (hsch : ∀ x a c d, (∑ b, J x a b * partialDeriv b (fun y ↦ J y c d) x) +
      (∑ b, J x c b * partialDeriv b (fun y ↦ J y d a) x) +
      (∑ b, J x d b * partialDeriv b (fun y ↦ J y a c) x) = 0) : IsPoissonOperatorField J := by
  let Jf (i j : Fin n) (y : Fin n → ℝ) : ℝ := J y i j; let dp := @partialDeriv n
  refine ⟨hskew, fun f g h hf hg hh x ↦ ?_⟩
  let S (u v w : (Fin n → ℝ) → ℝ) :=
    ∑ a, ∑ c, ∑ d, (∑ b, J x a b * dp b (Jf c d) x) * dp a u x * dp c v x * dp d w x
  let H (u v w : (Fin n → ℝ) → ℝ) :=
    ∑ a, ∑ b, ∑ c, ∑ d, J x a b * J x c d * dp a u x * dp b (dp c v) x * dp d w x
  let K (u v w : (Fin n → ℝ) → ℝ) :=
    ∑ a, ∑ b, ∑ c, ∑ d, J x a b * J x c d * dp a u x * dp c v x * dp b (dp d w) x
  have hHK (u v w : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ 2 v) : H u v w + K w u v = 0 := by
    have hanti (i j : Fin n) : J x j i = -J x i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hskew x) i) j
    dsimp only [H, K]; rw [(Finset.sum_congr rfl fun a _ ↦ sum3_rot fun b c d ↦ J x a b *
      J x c d * dp a w x * dp c u x * dp b (dp d v) x).trans <| (sum3_rot _).trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
        dsimp only [dp]; rw [hanti c d, partialDeriv_comm (hv.contDiffAt (x := x)) c b]; ring
  have hexp (u v w : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
      noncanonicalBracket J u (noncanonicalBracket J v w) x = S u v w + H u v w + K u v w := by
    have hbr : noncanonicalBracket J v w = fun y ↦ ∑ c, ∑ d, Jf c d y * (dp c v y * dp d w y) :=
      funext fun y ↦ by simp only [Jf, dp, noncanonicalBracket_apply, dotProduct, Matrix.mulVec,
        grad_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdv := fun c ↦ differentiableAt_partialDeriv (hv.contDiffAt (x := x)) c
    have hdw := fun d ↦ differentiableAt_partialDeriv (hw.contDiffAt (x := x)) d
    have ht (c d : Fin n) := (hdiff c d x).fun_mul ((hdv c).fun_mul (hdw d))
    have hpd (b : Fin n) : dp b (noncanonicalBracket J v w) x = ∑ c, ∑ d,
        (dp b (Jf c d) x * (dp c v x * dp d w x) +
          Jf c d x * (dp b (dp c v) x * dp d w x + dp c v x * dp b (dp d w) x)) := by
      dsimp only [dp]; rw [hbr, partialDeriv_finset_sum _ b fun c _ ↦ .fun_sum fun d _ ↦ ht c d]
      refine Finset.sum_congr rfl fun c _ ↦ (partialDeriv_finset_sum _ b fun d _ ↦ ht c d).trans
        (Finset.sum_congr rfl fun d _ ↦ ?_); rw [partialDeriv_mul b (hdiff c d x)
          ((hdv c).fun_mul (hdw d)), partialDeriv_mul b (hdv c) (hdw d)]
    symm; dsimp only [S, H, K]; simp only [Finset.sum_mul]
    rw [show (∑ a, ∑ c, ∑ d, ∑ b, J x a b * dp b (Jf c d) x * dp a u x * dp c v x * dp d w x) =
      ∑ a, ∑ b, ∑ c, ∑ d, J x a b * dp b (Jf c d) x * dp a u x * dp c v x * dp d w x from
      Finset.sum_congr rfl fun a _ ↦ (sum3_rot _).symm]
    simp only [← Finset.sum_add_distrib, noncanonicalBracket_apply, dotProduct, Matrix.mulVec,
      grad_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show partialDeriv b (noncanonicalBracket J v w) x = dp b (noncanonicalBracket J v w) x
      from rfl, hpd b, ← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by dsimp only [Jf, dp]; ring
  have hS0 : S f g h + S g h f + S h f g = 0 := by
    dsimp only [S]; rw [(sum3_rot fun a c d ↦ (∑ b, J x a b * dp b (Jf c d) x) * dp a g x *
        dp c h x * dp d f x).trans (sum3_rot _),
      sum3_rot fun a c d ↦ (∑ b, J x a b * dp b (Jf c d) x) * dp a h x * dp c f x * dp d g x]
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
        have hz := hsch x a c d; dsimp only [Jf, dp]
        linear_combination partialDeriv a f x * partialDeriv c g x * partialDeriv d h x * hz
  rw [jacobiator_apply, hexp f g h hg hh, hexp g h f hh hf, hexp h f g hf hg]
  linarith [hHK f g h hg, hHK g h f hh, hHK h f g hf]

/-! ### 1. 6D Magnetic Poisson Structure, Lorentz Equations, and Non-Degeneracy -/

/-- Momentum projection `(p₁, p₂, p₃)` from `(p₁, p₂, p₃, x₁, x₂, x₃) ∈ ℝ⁶`. -/
def magMom (u : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ u ⟨i, by omega⟩
@[simp, grind =] theorem magMom_apply (u : Fin 6 → ℝ) (i : Fin 3) :
    magMom u i = u ⟨i, by omega⟩ := by rfl
/-- Position projection `(x₁, x₂, x₃)` from `(p₁, p₂, p₃, x₁, x₂, x₃) ∈ ℝ⁶`. -/
def magPos (u : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ u ⟨i + 3, by omega⟩
@[simp, grind =] theorem magPos_apply (u : Fin 6 → ℝ) (i : Fin 3) :
    magPos u i = u ⟨i + 3, by omega⟩ := by rfl
/-- 6D phase-space state vector `(p₁, p₂, p₃, x₁, x₂, x₃)` assembled from `p, x : Fin 3 → ℝ`. -/
def magState (p x : Fin 3 → ℝ) : Fin 6 → ℝ :=
  fun k ↦ if hk : (k : ℕ) < 3 then p ⟨k, hk⟩ else x ⟨(k : ℕ) - 3, by omega⟩
@[simp] theorem magMom_magState (p x : Fin 3 → ℝ) : magMom (magState p x) = p :=
  funext fun i ↦ by fin_cases i <;> rfl
@[simp] theorem magPos_magState (p x : Fin 3 → ℝ) : magPos (magState p x) = x :=
  funext fun i ↦ by fin_cases i <;> rfl
@[simp] theorem magState_magMom_magPos (u : Fin 6 → ℝ) : magState (magMom u) (magPos u) = u :=
  funext fun k ↦ by fin_cases k <;> rfl
/-- The hat matrix of `B x` acts on vectors by `B x ⨯₃ v`. -/
theorem hatMap_mulVec_magneticField (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (x v : Fin 3 → ℝ) :
    crossProductMatrix ℝ (B x) *ᵥ v = B x ⨯₃ v := crossProductMatrix_mulVec (B x) v
/-- The $6 \times 6$ magnetic Poisson operator on `(p, x) ∈ ℝ⁶`. -/
def magneticPoisson6D (q m : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (u : Fin 6 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
  if hi : (i : ℕ) < 3 then if hj : (j : ℕ) < 3 then
    -(q / m) * crossProductMatrix ℝ (B (magPos u)) ⟨i, hi⟩ ⟨j, hj⟩
    else if (i : ℕ) + 3 = (j : ℕ) then -1 else 0 else if (i : ℕ) = (j : ℕ) + 3 then 1 else 0
@[simp, grind =] theorem magneticPoisson6D_apply (q m : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u : Fin 6 → ℝ) (i j : Fin 6) : magneticPoisson6D q m B u i j =
      if hi : (i : ℕ) < 3 then if hj : (j : ℕ) < 3 then
        -(q / m) * crossProductMatrix ℝ (B (magPos u)) ⟨i, hi⟩ ⟨j, hj⟩
        else if (i : ℕ) + 3 = (j : ℕ) then -1 else 0
      else if (i : ℕ) = (j : ℕ) + 3 then 1 else 0 := by rfl
/-- Momentum components of `(magneticPoisson6D q m B u).mulVec v`. -/
theorem magMom_magneticPoisson6D_mulVec (q m : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u v : Fin 6 → ℝ) : magMom ((magneticPoisson6D q m B u).mulVec v) =
      -(q / m) • (B (magPos u) ⨯₃ magMom v) - magPos v := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, crossProductMatrix_apply] <;> ring
/-- Position components of `(magneticPoisson6D q m B u).mulVec v`. -/
theorem magPos_magneticPoisson6D_mulVec (q m : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u v : Fin 6 → ℝ) : magPos ((magneticPoisson6D q m B u).mulVec v) = magMom v := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
/-- `magneticPoisson6D q m B` is pointwise skew-symmetric. -/
theorem isSkewSymmetricOperatorField_magneticPoisson6D (q m : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    IsSkewSymmetricOperatorField (magneticPoisson6D q m B) := fun u ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [crossProductMatrix_apply]
/-- `magneticPoisson6D q m B u` has unit determinant everywhere on `ℝ⁶`. -/
theorem det_magneticPoisson6D (q m : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (u : Fin 6 → ℝ) :
    (magneticPoisson6D q m B u).det = 1 := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
    ⟨Sum.elim (fun i ↦ ⟨i, by omega⟩) (fun i ↦ ⟨i + 3, by omega⟩),
     fun k ↦ if hk : (k : ℕ) < 3 then .inl ⟨k, hk⟩ else .inr ⟨(k : ℕ) - 3, by omega⟩,
     fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl, fun k ↦ by fin_cases k <;> rfl⟩
  let A := -(q / m) • crossProductMatrix ℝ (B (magPos u))
  have hsub : (magneticPoisson6D q m B u).submatrix e e = Matrix.fromBlocks A (-1) 1 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [e, A]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, show Matrix.fromBlocks A (-1) 1 0 =
    Matrix.fromBlocks 1 (A - 1) 0 1 * Matrix.fromBlocks 1 (-1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 by
    simp [Matrix.fromBlocks_multiply], Matrix.det_mul]; simp [Matrix.det_fromBlocks_one₁₁]
/-- Non-degeneracy of `magneticPoisson6D`: its kernel at every point `u` is `{0}`. -/
theorem magneticPoisson6D_mulVec_eq_zero_iff (q m : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u v : Fin 6 → ℝ) : (magneticPoisson6D q m B u).mulVec v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, Matrix.mulVec_zero]⟩
  have hmom : magMom v = 0 := by rw [← magPos_magneticPoisson6D_mulVec q m B u v, hv]; rfl
  have hm := magMom_magneticPoisson6D_mulVec q m B u v
  rw [hv, hmom, LinearMap.map_zero, smul_zero, zero_sub] at hm
  rw [← magState_magMom_magPos v, hmom, neg_eq_zero.mp hm.symm]; ext k; fin_cases k <;> rfl
/-- Every Casimir invariant of `magneticPoisson6D` has vanishing gradient everywhere. -/
theorem grad_eq_zero_of_isCasimirInvariant_magneticPoisson6D {q m : ℝ}
    {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {C : (Fin 6 → ℝ) → ℝ}
    (hC : IsCasimirInvariant (magneticPoisson6D q m B) C) (u : Fin 6 → ℝ) : grad C u = 0 := by
  rw [← magneticPoisson6D_mulVec_eq_zero_iff q m B u]; ext j; have h0 := hC (fun w ↦ w j) u
  rw [(isSkewSymmetricOperatorField_magneticPoisson6D q m B).noncanonicalBracket_swap,
    noncanonicalBracket_apply, grad_coord, neg_eq_zero] at h0
  simpa [dotProduct, Pi.single_apply] using h0
/-- Every differentiable Casimir invariant of `magneticPoisson6D` is constant on `ℝ⁶`. -/
theorem eq_const_of_isCasimirInvariant_magneticPoisson6D {q m : ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {C : (Fin 6 → ℝ) → ℝ} (hC : IsCasimirInvariant (magneticPoisson6D q m B) C)
    (hCd : Differentiable ℝ C) (u₁ u₂ : Fin 6 → ℝ) : C u₁ = C u₂ :=
  is_const_of_fderiv_eq_zero hCd (fun u ↦ by ext v; rw [fderiv_apply_eq_dotProduct_grad,
    grad_eq_zero_of_isCasimirInvariant_magneticPoisson6D hC u, zero_dotProduct, zero_apply]) u₁ u₂
private lemma partialDeriv_comp_magPos {f : (Fin 3 → ℝ) → ℝ} {u : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f (magPos u)) (b : Fin 6) : partialDeriv b (fun w ↦ f (magPos w)) u =
      if hb : 3 ≤ (b : ℕ) then partialDeriv ⟨(b : ℕ) - 3, by omega⟩ f (magPos u) else 0 := by
  change partialDeriv b (f ∘ magPos) u = _; rw [partialDeriv_comp_vec hf
    (differentiableAt_pi.mpr fun k ↦ differentiableAt_apply ⟨k + 3, by omega⟩ u) b]
  fin_cases b <;> simp [Fin.sum_univ_three]
/-- Whenever `B` is `C^1` and divergence-free, `magneticPoisson6D q m B` is Poisson on `ℝ⁶`. -/
theorem isPoissonOperatorField_magneticPoisson6D (q m : ℝ) {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hB : ContDiff ℝ 1 B) (hdiv : ∀ x, Dynamics.divergence B x = 0) :
    IsPoissonOperatorField (magneticPoisson6D q m B) := by
  have hmp : Differentiable ℝ magPos :=
    differentiable_pi.mpr fun (k : Fin 3) ↦ differentiable_apply (⟨k + 3, by omega⟩ : Fin 6)
  have hBi (r : Fin 3) := (differentiable_apply r).comp (hB.differentiable one_ne_zero)
  let cM (x : Fin 3 → ℝ) := crossProductMatrix ℝ (B x)
  have hcM (x : Fin 3 → ℝ) : cM x 0 0 = 0 ∧ cM x 0 1 = -B x 2 ∧ cM x 0 2 = B x 1 ∧
      cM x 1 0 = B x 2 ∧ cM x 1 1 = 0 ∧ cM x 1 2 = -B x 0 ∧ cM x 2 0 = -B x 1 ∧
      cM x 2 1 = B x 0 ∧ cM x 2 2 = 0 := by simp [cM, crossProductMatrix_apply]
  have hBM : ∀ r s : Fin 3, Differentiable ℝ (fun u ↦ cM (magPos u) r s) := by
    refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;> simp only [hcM] <;>
      first | exact differentiable_const _ | exact (hBi _).comp hmp | exact ((hBi _).comp hmp).neg
  have hdiff (i j : Fin 6) : Differentiable ℝ (fun u ↦ magneticPoisson6D q m B u i j) := by
    by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3
    · have heq : (fun u ↦ magneticPoisson6D q m B u i j) =
          fun u ↦ -(q / m) * cM (magPos u) ⟨i, hi⟩ ⟨j, hj⟩ :=
        funext fun u ↦ by simp [magneticPoisson6D_apply, hi, hj, cM]
      rw [heq]; exact (hBM ⟨i, hi⟩ ⟨j, hj⟩).const_mul _
    all_goals
      have heq : (fun u ↦ magneticPoisson6D q m B u i j) = fun _ ↦ magneticPoisson6D q m B 0 i j :=
        funext fun u ↦ by simp [magneticPoisson6D_apply, hi, hj]
      rw [heq]; exact differentiable_const _
  refine isPoissonOperatorField_of_schouten
    (isSkewSymmetricOperatorField_magneticPoisson6D q m B) hdiff fun u a c d ↦ ?_
  have hBM_at : ∀ r s : Fin 3, DifferentiableAt ℝ (fun x ↦ cM x r s) (magPos u) := by
    refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;> simp only [hcM] <;>
      first | exact differentiableAt_const _ | exact hBi _ (magPos u) | exact (hBi _ (magPos u)).neg
  have hS (p r s : Fin 6) : (∑ b, magneticPoisson6D q m B u p b *
      partialDeriv b (fun y ↦ magneticPoisson6D q m B y r s) u) =
      if hp : (p : ℕ) < 3 then if hr : (r : ℕ) < 3 then if hs : (s : ℕ) < 3 then
        (q / m) * partialDeriv ⟨p, hp⟩ (fun x ↦ cM x ⟨r, hr⟩ ⟨s, hs⟩) (magPos u)
      else 0 else 0 else 0 := by
    by_cases hr : (r : ℕ) < 3 <;> by_cases hs : (s : ℕ) < 3
    · have hg : DifferentiableAt ℝ (fun x ↦ cM x ⟨r, hr⟩ ⟨s, hs⟩) (magPos u) :=
        hBM_at ⟨r, hr⟩ ⟨s, hs⟩
      rw [show (fun y ↦ magneticPoisson6D q m B y r s) =
        fun y ↦ -(q / m) * cM (magPos y) ⟨r, hr⟩ ⟨s, hs⟩ from
        funext fun y ↦ by simp [hr, hs, cM], Fin.sum_univ_six]
      simp only [partialDeriv_const_mul, partialDeriv_comp_magPos hg]
      fin_cases p <;> simp [hr, hs]
    all_goals rw [show (fun y ↦ magneticPoisson6D q m B y r s) =
      fun _ ↦ magneticPoisson6D q m B 0 r s from funext fun y ↦ by simp [hr, hs]]
    all_goals simp only [partialDeriv_const]; simp [hr, hs]
  rw [hS a c d, hS c d a, hS d a c]
  by_cases ha : (a : ℕ) < 3 <;> by_cases hc : (c : ℕ) < 3 <;> by_cases hd : (d : ℕ) < 3
  · simp only [ha, hc, hd, ↓reduceDIte]; rw [← mul_add, ← mul_add]
    have hdiv_u := hdiv (magPos u); rw [divergence_def, Fin.sum_univ_three] at hdiv_u
    generalize (⟨a, ha⟩ : Fin 3) = a', (⟨c, hc⟩ : Fin 3) = c', (⟨d, hd⟩ : Fin 3) = d'
    suffices partialDeriv a' (fun x ↦ cM x c' d') (magPos u) +
        partialDeriv c' (fun x ↦ cM x d' a') (magPos u) +
        partialDeriv d' (fun x ↦ cM x a' c') (magPos u) = 0 by rw [this, mul_zero]
    revert a' c' d'; refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
      refine forall_fin_three ?_ ?_ ?_
    all_goals simp only [hcM]; repeat (first | rw [partialDeriv_const] | rw [partialDeriv_neg])
    all_goals linarith
  all_goals simp [ha, hc, hd]
/-- Charged-particle Hamiltonian $H(p, x) = \frac{1}{2m}|p|^2 + q \varphi(x)$ on `ℝ⁶`. -/
def chargedParticleHamiltonian6D (q m : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (u : Fin 6 → ℝ) : ℝ :=
  (1 / (2 * m)) * (magMom u 0 ^ 2 + magMom u 1 ^ 2 + magMom u 2 ^ 2) + q * φ (magPos u)
/-- Explicit 6D Lorentz Hamiltonian vector field for `chargedParticleHamiltonian6D`. -/
theorem noncanonicalHamiltonianVec_chargedParticle6D {q m : ℝ} (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    {φ : (Fin 3 → ℝ) → ℝ} {u : Fin 6 → ℝ} (hφ : DifferentiableAt ℝ φ (magPos u)) :
    noncanonicalHamiltonianVec (magneticPoisson6D q m B) (chargedParticleHamiltonian6D q m φ) u =
      magState (-(q / m) • (B (magPos u) ⨯₃ ((1 / m) • magMom u)) - q • grad φ (magPos u))
        ((1 / m) • magMom u) := by
  have hmp : DifferentiableAt ℝ (fun w ↦ φ (magPos w)) u :=
    hφ.comp u (differentiableAt_pi.mpr fun i ↦ differentiableAt_apply ⟨i + 3, by omega⟩ u)
  have hgrad : grad (chargedParticleHamiltonian6D q m φ) u =
      magState ((1 / m) • magMom u) (q • grad φ (magPos u)) := by
    ext k; rw [grad_apply, show chargedParticleHamiltonian6D q m φ =
      fun w ↦ (1 / (2 * m)) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) + q * φ (magPos w) from rfl,
      partialDeriv_add k (by fun_prop) (hmp.const_mul q)]; (iterate 2 rw [partialDeriv_const_mul])
    iterate 2 rw [partialDeriv_add k (by fun_prop) (by fun_prop)]
    (iterate 3 rw [partialDeriv_sq]); rw [partialDeriv_comp_magPos hφ k]
    fin_cases k <;> simp [magState] <;> ring
  rw [← magState_magMom_magPos (noncanonicalHamiltonianVec _ _ u)]
  simp only [noncanonicalHamiltonianVec_def, hgrad, magMom_magneticPoisson6D_mulVec,
    magPos_magneticPoisson6D_mulVec, magMom_magState, magPos_magState]
/-- Cylindrical radius $\sqrt{x_1^2 + x_2^2}$ on `ℝ³`. -/
def planarRadius (x : Fin 3 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
/-- Benchmark vertical magnetic field component $B_3(x) = \sqrt{x_1^2 + x_2^2}$ on `ℝ³`. -/
def benchmarkB3 (x : Fin 3 → ℝ) : ℝ := planarRadius x
/-- Benchmark electric potential $\varphi(x) = (100 \sqrt{x_1^2 + x_2^2})^{-1}$ on `ℝ³`. -/
def benchmarkPhi (x : Fin 3 → ℝ) : ℝ := 1 / (100 * planarRadius x)
/-- Every `z`-independent vertical magnetic field on `ℝ³` is divergence-free. -/
theorem divergence_verticalMagneticField (B3 : (Fin 2 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    Dynamics.divergence (fun y : Fin 3 → ℝ ↦ ![0, 0, B3 ![y 0, y 1]]) x = 0 := by
  rw [divergence_def, Fin.sum_univ_three]
  change partialDeriv 0 (fun _ ↦ 0) x + partialDeriv 1 (fun _ ↦ 0) x +
    partialDeriv 2 (fun y : Fin 3 → ℝ ↦ B3 ![y 0, y 1]) x = 0
  rw [partialDeriv_const, partialDeriv_const, partialDeriv_indep fun t ↦ by simp]; ring
/-- For every `C^1` planar profile `B3`, the vertical 6D magnetic bracket is Poisson. -/
theorem isPoissonOperatorField_magneticPoisson6D_vertical (q m : ℝ) {B3 : (Fin 2 → ℝ) → ℝ}
    (hB3 : ContDiff ℝ 1 B3) : IsPoissonOperatorField
      (magneticPoisson6D q m (fun y : Fin 3 → ℝ ↦ ![0, 0, B3 ![y 0, y 1]])) :=
  isPoissonOperatorField_magneticPoisson6D q m (contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> first | exact contDiff_const | exact hB3.comp (contDiff_pi.mpr <|
      forall_fin_two (contDiff_apply ℝ _ 0) (contDiff_apply ℝ _ 1)))
    (divergence_verticalMagneticField B3)

/-! ### 2. Planar 4D Reduction and Exact Conservation of `H` and `I` -/

/-- Planar momentum `(p₁, p₂)` extracted from `y = (p₁, p₂, x₁, x₂) ∈ ℝ⁴`. -/
def planarMom (y : Fin 4 → ℝ) : Fin 2 → ℝ := ![y 0, y 1]
@[simp, grind =] theorem planarMom_zero (y : Fin 4 → ℝ) : planarMom y 0 = y 0 := by rfl
@[simp, grind =] theorem planarMom_one (y : Fin 4 → ℝ) : planarMom y 1 = y 1 := by rfl
/-- Planar position `(x₁, x₂)` extracted from `y = (p₁, p₂, x₁, x₂) ∈ ℝ⁴`. -/
def planarPos (y : Fin 4 → ℝ) : Fin 2 → ℝ := ![y 2, y 3]
@[simp, grind =] theorem planarPos_zero (y : Fin 4 → ℝ) : planarPos y 0 = y 2 := by rfl
@[simp, grind =] theorem planarPos_one (y : Fin 4 → ℝ) : planarPos y 1 = y 3 := by rfl
private lemma differentiable_planarPos : Differentiable ℝ planarPos :=
  differentiable_pi.mpr <| forall_fin_two (differentiable_apply 2) (differentiable_apply 3)
/-- Planar embedding `(p₁, p₂, x₁, x₂) ↦ (p₁, p₂, 0, x₁, x₂, 0)` from `ℝ⁴` into `ℝ⁶`. -/
def planarEmbed (y : Fin 4 → ℝ) : Fin 6 → ℝ := ![y 0, y 1, 0, y 2, y 3, 0]
/-- Euclidean radius $r(x) = \sqrt{x_1^2 + x_2^2}$ on `Fin 2 → ℝ`. -/
def planarRadius2D (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
/-- The reduced $4 \times 4$ magnetic Poisson operator on `(p₁, p₂, x₁, x₂) ∈ ℝ⁴`. -/
def magneticPoisson4D (q m : ℝ) (B3 : (Fin 2 → ℝ) → ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
  match i, j with
  | 0, 1 => (q / m) * B3 (planarPos y)
  | 1, 0 => -((q / m) * B3 (planarPos y))
  | 0, 2 => -1 | 1, 3 => -1 | 2, 0 => 1 | 3, 1 => 1
  | _, _ => 0
/-- `magneticPoisson4D q m B3` is pointwise skew-symmetric for every scalar function `B3`. -/
theorem isSkewSymmetricOperatorField_magneticPoisson4D (q m : ℝ) (B3 : (Fin 2 → ℝ) → ℝ) :
    IsSkewSymmetricOperatorField (magneticPoisson4D q m B3) := fun y ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [magneticPoisson4D]
/-- `magneticPoisson4D q m B3 y` has unit determinant everywhere on `ℝ⁴`. -/
theorem det_magneticPoisson4D (q m : ℝ) (B3 : (Fin 2 → ℝ) → ℝ) (y : Fin 4 → ℝ) :
    (magneticPoisson4D q m B3 y).det = 1 := by rw [Matrix.det_fin_four]; simp [magneticPoisson4D]
/-- For every `C^1` function `B3`, `magneticPoisson4D q m B3` is a Poisson operator field. -/
theorem isPoissonOperatorField_magneticPoisson4D (q m : ℝ) {B3 : (Fin 2 → ℝ) → ℝ}
    (hB3 : ContDiff ℝ 1 B3) : IsPoissonOperatorField (magneticPoisson4D q m B3) := by
  let π : (Fin 6 → ℝ) → Fin 4 → ℝ := fun u ↦ ![u 0, u 1, u 3, u 4]
  have hpp : ContDiff ℝ 1 planarPos := contDiff_pi.mpr <|
    forall_fin_two (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2) (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3)
  exact (isPoissonOperatorField_magneticPoisson6D_vertical q m hB3)
    |>.of_coordJacobianMatrixOf_surjective (φ := π)
    (contDiff_pi.mpr <| forall_fin_four (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 0)
      (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 1) (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 3)
      (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 4))
    (fun y ↦ ⟨planarEmbed y, funext fun i ↦ by fin_cases i <;> rfl⟩)
    (fun u ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [π, Matrix.mul_apply,
      Fin.sum_univ_six, magneticPoisson4D, planarPos, crossProductMatrix_apply])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp only [magneticPoisson4D] <;>
      simp only [Matrix.of_apply] <;>
      first | exact contDiff_const | exact contDiff_const.mul (hB3.comp hpp)
            | exact (contDiff_const.mul (hB3.comp hpp)).neg)
/-- Planar charged-particle Hamiltonian $H(y) = \frac{1}{2m}(p_1^2 + p_2^2) + q \varphi(x)$. -/
def chargedParticleHamiltonian4D (q m : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (1 / (2 * m)) * (y 0 ^ 2 + y 1 ^ 2) + q * φ (planarPos y)
private lemma grad_chargedParticleHamiltonian4D {q m : ℝ} {φ : (Fin 2 → ℝ) → ℝ} {y : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ (planarPos y)) : grad (chargedParticleHamiltonian4D q m φ) y =
      ![(1 / m) * y 0, (1 / m) * y 1,
        q * partialDeriv 0 φ (planarPos y), q * partialDeriv 1 φ (planarPos y)] := by
  have hφp : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ φ (planarPos z)) y :=
    hφ.comp y (differentiable_planarPos y)
  ext k; rw [grad_apply, show chargedParticleHamiltonian4D q m φ =
    fun z ↦ (1 / (2 * m)) * (z 0 ^ 2 + z 1 ^ 2) + q * φ (planarPos z) from rfl,
    partialDeriv_add (f := fun z : Fin 4 → ℝ ↦ (1 / (2 * m)) * (z 0 ^ 2 + z 1 ^ 2))
      (g := fun z ↦ q * φ (planarPos z)) k (by fun_prop) (hφp.const_mul q),
    partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_add k (by fun_prop) (by fun_prop), partialDeriv_sq, partialDeriv_sq,
    show (fun z ↦ φ (planarPos z)) = φ ∘ planarPos from rfl,
    partialDeriv_comp_vec hφ (differentiable_planarPos y) k, Fin.sum_univ_two]
  fin_cases k <;> simp [planarPos] <;> ring
/-- Planar invariance: `planarEmbed` intertwines the 4D and 6D Lorentz vector fields. -/
theorem planarEmbed_hamiltonianVec_chargedParticle (q m : ℝ) (B3 : (Fin 2 → ℝ) → ℝ)
    {φ : (Fin 3 → ℝ) → ℝ} {y : Fin 4 → ℝ} (hφ : DifferentiableAt ℝ φ ![y 2, y 3, 0])
    (hφz : partialDeriv 2 φ ![y 2, y 3, 0] = 0) :
    noncanonicalHamiltonianVec (magneticPoisson6D q m (fun x ↦ ![0, 0, B3 ![x 0, x 1]]))
      (chargedParticleHamiltonian6D q m φ) (planarEmbed y) =
      planarEmbed (noncanonicalHamiltonianVec (magneticPoisson4D q m B3)
        (chargedParticleHamiltonian4D q m (fun x ↦ φ ![x 0, x 1, 0])) y) := by
  let e2 : (Fin 2 → ℝ) → Fin 3 → ℝ := fun x ↦ ![x 0, x 1, 0]
  have hpos : magPos (planarEmbed y) = ![y 2, y 3, 0] := funext fun i ↦ by fin_cases i <;> rfl
  have he2 : e2 (planarPos y) = ![y 2, y 3, 0] := funext fun i ↦ by fin_cases i <;> rfl
  have hin : Differentiable ℝ e2 := differentiable_pi.mpr fun i ↦ by
    fin_cases i; exacts [differentiable_apply 0, differentiable_apply 1, differentiable_const 0]
  have hpd (j : Fin 2) : partialDeriv j (φ ∘ e2) (planarPos y) =
      partialDeriv ⟨j, by omega⟩ φ ![y 2, y 3, 0] := by
    rw [partialDeriv_comp_vec (he2.symm ▸ hφ) (hin _) j, he2, Fin.sum_univ_three]
    fin_cases j <;> simp [e2]
  rw [partialDeriv_apply] at hφz; rw [noncanonicalHamiltonianVec_chargedParticle6D _ (hpos ▸ hφ),
    show (fun x : Fin 2 → ℝ ↦ φ ![x 0, x 1, 0]) = φ ∘ e2 from rfl, noncanonicalHamiltonianVec_def,
    grad_chargedParticleHamiltonian4D ((he2.symm ▸ hφ).comp _ (hin _)), hpd 0, hpd 1, hpos]
  ext k; fin_cases k <;> simp [planarEmbed, magState, magMom, magneticPoisson4D, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, grad_apply, hφz, planarPos] <;> ring
/-- Vertical angular momentum $M_3(p_1, p_2, x_1, x_2) = x_1 p_2 - x_2 p_1$ on `ℝ⁴`. -/
def planarAngMom (y : Fin 4 → ℝ) : ℝ := y 2 * y 1 - y 3 * y 0
private lemma planarRadius2D_pos_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < planarRadius2D x := by
  refine Real.sqrt_pos.mpr ?_; by_contra hle; push Not at hle
  apply hx; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
private lemma differentiableAt_planarRadius2D {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ planarRadius2D x :=
  (((differentiableAt_apply 0 x).pow 2).fun_add ((differentiableAt_apply 1 x).pow 2)).sqrt
    (Real.sqrt_pos.mp (planarRadius2D_pos_of_ne_zero hx)).ne'
private lemma partialDeriv_planarRadius2D {x : Fin 2 → ℝ} (hx : x ≠ 0) (j : Fin 2) :
    partialDeriv j planarRadius2D x = x j / planarRadius2D x := by
  have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := (Real.sqrt_pos.mp (planarRadius2D_pos_of_ne_zero hx)).ne'
  let e : Fin 2 → ℝ := Pi.single j 1
  have hq : HasDerivAt (fun s : ℝ ↦ (x + s • e) 0 ^ 2 + (x + s • e) 1 ^ 2) (2 * x j) 0 := by
    fin_cases j
    · simpa [e] using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).pow 2).add_const (x 1 ^ 2)
    · simpa [e] using (((hasDerivAt_id (0 : ℝ)).const_add (x 1)).pow 2).const_add (x 0 ^ 2)
  rw [partialDeriv_apply, (hasDerivAt_comp_line (differentiableAt_planarRadius2D hx)).unique
    (hq.sqrt (by simpa [e] using hne))]; simp only [e, zero_smul, add_zero]
  change 2 * x j / (2 * planarRadius2D x) = _
  have hr := (planarRadius2D_pos_of_ne_zero hx).ne'; field_simp [hr]
/-- Evolution of `planarAngMom` along a radial planar charged-particle trajectory outside `0`. -/
theorem hasDerivAt_planarAngMom_radial {q m : ℝ} {B3_rad φ_rad : ℝ → ℝ} {γ : ℝ → Fin 4 → ℝ}
    {t : ℝ} (hx : planarPos (γ t) ≠ 0)
    (hφ : DifferentiableAt ℝ φ_rad (planarRadius2D (planarPos (γ t))))
    (hγ : HasDerivAt γ (noncanonicalHamiltonianVec
      (magneticPoisson4D q m (B3_rad ∘ planarRadius2D))
      (chargedParticleHamiltonian4D q m (φ_rad ∘ planarRadius2D)) (γ t)) t) :
    let p := planarPos (γ t); let x' := (1 / m) • planarMom (γ t)
    let r := fun s ↦ planarRadius2D (planarPos (γ s)); let r' := dotProduct p x' / r t
    HasDerivAt (fun s ↦ planarPos (γ s)) x' t ∧ HasDerivAt r r' t ∧
      HasDerivAt (planarAngMom ∘ γ) (-(q / m) * B3_rad (r t) * dotProduct p x') t ∧
      -(q / m) * B3_rad (r t) * dotProduct p x' = -(q / m) * B3_rad (r t) * r t * r' := by
  intro p x' r r'; have hr_pos : 0 < r t := planarRadius2D_pos_of_ne_zero hx
  have hr_ne := hr_pos.ne'; have hdr := differentiableAt_planarRadius2D hx; let y := γ t
  let V : Fin 4 → ℝ :=
    ![(q / m) * B3_rad (r t) * ((1 / m) * y 1) - q * (deriv φ_rad (r t) * (y 2 / r t)),
      -((q / m) * B3_rad (r t)) * ((1 / m) * y 0) - q * (deriv φ_rad (r t) * (y 3 / r t)),
      (1 / m) * y 0, (1 / m) * y 1]
  have hvec : noncanonicalHamiltonianVec (magneticPoisson4D q m (B3_rad ∘ planarRadius2D))
      (chargedParticleHamiltonian4D q m (φ_rad ∘ planarRadius2D)) y = V := by
    rw [noncanonicalHamiltonianVec_def, grad_chargedParticleHamiltonian4D (hφ.comp _ hdr),
      partialDeriv_comp_real 0 hφ hdr, partialDeriv_comp_real 1 hφ hdr,
      partialDeriv_planarRadius2D hx 0, partialDeriv_planarRadius2D hx 1]
    ext k; fin_cases k <;>
      simp [V, y, magneticPoisson4D, Matrix.mulVec, dotProduct, Fin.sum_univ_four, planarPos, r]
      <;> ring
  have hγi := hasDerivAt_pi.mp (hvec ▸ hγ)
  have hsq : HasDerivAt (fun s ↦ γ s 2 ^ 2 + γ s 3 ^ 2)
      (2 * y 2 * ((1 / m) * y 0) + 2 * y 3 * ((1 / m) * y 1)) t :=
    deriv_congr ((((hγi 2).pow 2).add ((hγi 3).pow 2)).congr_deriv (by simp [V, y]))
  exact ⟨hasDerivAt_pi.mpr <| forall_fin_two (hγi 2) (hγi 3),
    (hsq.sqrt (Real.sqrt_pos.mp hr_pos).ne').congr_deriv (by
      simp [r', r, p, y, planarRadius2D, planarPos, x', planarMom, dotProduct, Fin.sum_univ_two]
      field_simp [hr_ne]),
    deriv_congr ((((hγi 2).mul (hγi 1)).sub ((hγi 3).mul (hγi 0))).congr_deriv
      (by simp [V, p, y, planarPos, x', planarMom, dotProduct, Fin.sum_univ_two]; ring)),
    by simp only [r']; field_simp [hr_ne]⟩
/-- Unit-mass (`m = 1`) specialization of `hasDerivAt_planarAngMom_radial`. -/
theorem hasDerivAt_planarAngMom_radial_unitMass {q : ℝ} {B3_rad φ_rad : ℝ → ℝ}
    {γ : ℝ → Fin 4 → ℝ} {t : ℝ} (hx : planarPos (γ t) ≠ 0)
    (hφ : DifferentiableAt ℝ φ_rad (planarRadius2D (planarPos (γ t))))
    (hγ : HasDerivAt γ (noncanonicalHamiltonianVec
      (magneticPoisson4D q 1 (B3_rad ∘ planarRadius2D))
      (chargedParticleHamiltonian4D q 1 (φ_rad ∘ planarRadius2D)) (γ t)) t) :
    let p := planarPos (γ t); let x' := planarMom (γ t)
    let r := fun s ↦ planarRadius2D (planarPos (γ s)); let r' := dotProduct p x' / r t
    HasDerivAt (planarAngMom ∘ γ) (-q * B3_rad (r t) * dotProduct p x') t ∧
      -q * B3_rad (r t) * dotProduct p x' = -q * B3_rad (r t) * r t * r' := by
  obtain ⟨_, _, hM, hrr⟩ := hasDerivAt_planarAngMom_radial hx hφ hγ; dsimp only at hM hrr ⊢
  simp only [div_one, one_smul] at hM hrr; exact ⟨hM, hrr⟩
/-- For `m = 2`, the Lie derivative of `planarAngMom` at `(2, 0, 1, 0)` is `-1/2 ≠ -1`. -/
theorem planarAngMom_lieDeriv_ne_printed_of_mass_two :
    hamiltonianLieDeriv (magneticPoisson4D 1 2 (fun _ ↦ 1))
      (chargedParticleHamiltonian4D 1 2 (fun _ ↦ 0)) planarAngMom ![2, 0, 1, 0] = -1 / 2 ∧
      (-1 / 2 : ℝ) ≠ -1 := by
  have hgradM : grad planarAngMom ![2, 0, 1, 0] = ![0, 1, 0, -2] := by
    ext k; rw [grad_apply, show planarAngMom = fun z : Fin 4 → ℝ ↦ z 2 * z 1 - z 3 * z 0 from rfl,
      partialDeriv_sub k (by fun_prop) (by fun_prop)]
    (iterate 2 rw [partialDeriv_mul k (by fun_prop) (by fun_prop)]); fin_cases k <;> simp
  refine ⟨?_, by norm_num⟩; rw [hamiltonianLieDeriv_apply, noncanonicalHamiltonianVec_def, hgradM,
    grad_chargedParticleHamiltonian4D (differentiableAt_const 0)]
  simp [magneticPoisson4D, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
/-- Planar benchmark Hamiltonian $H(y) = \frac{1}{2}(p_1^2 + p_2^2) + (100 r(x))^{-1}$. -/
def benchmarkHamiltonian4D (y : Fin 4 → ℝ) : ℝ :=
  chargedParticleHamiltonian4D 1 1 (fun x ↦ 1 / (100 * planarRadius2D x)) y
/-- Conserved canonical angular momentum $I(y) = x_1 p_2 - x_2 p_1 + \frac{1}{3} r(x)^3$. -/
def benchmarkCanonicalMomentum (y : Fin 4 → ℝ) : ℝ :=
  y 2 * y 1 - y 3 * y 0 + (1 / 3 : ℝ) * (y 2 ^ 2 + y 3 ^ 2) ^ ((3 : ℝ) / 2)
/-- Equivalence of $(x_1^2 + x_2^2)^{3/2}$ and $(\sqrt{x_1^2 + x_2^2})^3$. -/
theorem rpow_three_halves_eq_sqrt_pow_three (y : Fin 4 → ℝ) :
    (y 2 ^ 2 + y 3 ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (y 2 ^ 2 + y 3 ^ 2)) ^ 3 := by
  simpa using (Real.pow_sqrt_eq_rpow (by positivity : 0 ≤ y 2 ^ 2 + y 3 ^ 2) 3).symm
/-- Pointwise zero time derivatives of the benchmark invariants outside `(x₁, x₂) = 0`. -/
theorem hasDerivAt_benchmark_invariants_eq_zero {γ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hx : planarPos (γ t) ≠ 0) (hγ : HasDerivAt γ (noncanonicalHamiltonianVec
      (magneticPoisson4D 1 1 planarRadius2D) benchmarkHamiltonian4D (γ t)) t) :
    HasDerivAt (benchmarkHamiltonian4D ∘ γ) 0 t ∧
      HasDerivAt (benchmarkCanonicalMomentum ∘ γ) 0 t := by
  have hr_pos : 0 < planarRadius2D (planarPos (γ t)) := planarRadius2D_pos_of_ne_zero hx
  have hφ : DifferentiableAt ℝ (fun r : ℝ ↦ 1 / (100 * r)) (planarRadius2D (planarPos (γ t))) :=
    (differentiableAt_const (1 : ℝ)).div (differentiableAt_id.const_mul 100) (by positivity)
  let da (k : Fin 4) := differentiableAt_apply (𝕜 := ℝ) k (γ t)
  have hHd : DifferentiableAt ℝ benchmarkHamiltonian4D (γ t) :=
    ((((da 0).pow 2).fun_add ((da 1).pow 2)).const_mul _).fun_add
      (((hφ.comp (planarPos (γ t)) (differentiableAt_planarRadius2D hx)).comp (γ t)
        (differentiable_planarPos (γ t))).const_mul _)
  obtain ⟨_, hr', hM, hrr⟩ := hasDerivAt_planarAngMom_radial (B3_rad := id)
    (φ_rad := fun r ↦ 1 / (100 * r)) hx hφ hγ
  dsimp only [id] at hr' hM hrr; rw [hrr] at hM
  have hH0 : HasDerivAt (benchmarkHamiltonian4D ∘ γ) 0 t := by
    simpa only [(isSkewSymmetricOperatorField_magneticPoisson4D 1 1
      planarRadius2D).noncanonicalBracket_self] using
      hasDerivAt_comp_noncanonicalHamiltonianVec hHd hγ
  have hI0 : HasDerivAt (benchmarkCanonicalMomentum ∘ γ) 0 t :=
    deriv_congr ((hM.add ((hr'.pow 3).const_mul (1 / 3 : ℝ))).congr_deriv (by ring))
      (heq := fun s ↦ by simp [benchmarkCanonicalMomentum, rpow_three_halves_eq_sqrt_pow_three,
        planarAngMom, planarRadius2D, planarPos])
  exact ⟨hH0, hI0⟩
/-- Conservation of `benchmarkHamiltonian4D` and `benchmarkCanonicalMomentum` outside `0`. -/
theorem benchmarkHamiltonian4D_and_canonicalMomentum_conserved {γ : ℝ → Fin 4 → ℝ}
    (hx : ∀ t, planarPos (γ t) ≠ 0) (hγ : ∀ t, HasDerivAt γ (noncanonicalHamiltonianVec
      (magneticPoisson4D 1 1 planarRadius2D) benchmarkHamiltonian4D (γ t)) t) (t : ℝ) :
    benchmarkHamiltonian4D (γ t) = benchmarkHamiltonian4D (γ 0) ∧
      benchmarkCanonicalMomentum (γ t) = benchmarkCanonicalMomentum (γ 0) := by
  have hd := fun s ↦ hasDerivAt_benchmark_invariants_eq_zero (hx s) (hγ s)
  exact ⟨is_const_of_deriv_eq_zero (fun s ↦ (hd s).1.differentiableAt)
      (fun s ↦ (hd s).1.deriv) t 0,
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).2.differentiableAt) (fun s ↦ (hd s).2.deriv) t 0⟩

/-! ### 3. Quadrature `Φ`, Elementary Antiderivative, Repaired Flows, and 2-Step Inversion -/

/-- Magnetic line-segment quadrature $\Phi(t; X, \alpha) = \int_0^t B_3(X + s\alpha)\,ds$. -/
def magQuadrature (B3 : (Fin 2 → ℝ) → ℝ) (t : ℝ) (X α : Fin 2 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, B3 (X + s • α)
@[simp] theorem magQuadrature_zero (B3 : (Fin 2 → ℝ) → ℝ) (X α : Fin 2 → ℝ) :
    magQuadrature B3 0 X α = 0 := intervalIntegral.integral_same
/-- Time derivative of `magQuadrature` for continuous `B3`. -/
theorem hasDerivAt_magQuadrature {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : Continuous B3) (t : ℝ)
    (X α : Fin 2 → ℝ) : HasDerivAt (fun s ↦ magQuadrature B3 s X α) (B3 (X + t • α)) t := by
  have hc : Continuous (fun s : ℝ ↦ B3 (X + s • α)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
/-- Additive cocycle identity for `magQuadrature` along affine rays $X + t\alpha$. -/
theorem magQuadrature_add {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : Continuous B3) (s t : ℝ)
    (X α : Fin 2 → ℝ) :
    magQuadrature B3 t X α + magQuadrature B3 s (X + t • α) α = magQuadrature B3 (s + t) X α := by
  have hc : Continuous (fun u : ℝ ↦ B3 (X + u • α)) := by fun_prop
  have h2 : magQuadrature B3 s (X + t • α) α = ∫ u in t..(s + t), B3 (X + u • α) := by
    simpa [magQuadrature, show ∀ u : ℝ, (X + t • α) + u • α = X + (u + t) • α from fun u ↦ by
      ext i; simp [add_smul]; ring] using
      intervalIntegral.integral_comp_add_right (fun u ↦ B3 (X + u • α)) t (a := (0 : ℝ)) (b := s)
  exact h2 ▸ intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
    (hc.intervalIntegrable t (s + t))
/-- Closed-form elementary antiderivative for $\int \sqrt{|X + s\alpha|^2}\,ds$. -/
def magIntegratedPhi (t : ℝ) (X α : Fin 2 → ℝ) : ℝ :=
  let A := Real.sqrt (α 0 ^ 2 + α 1 ^ 2); let x0 := X 0 + α 0 * t; let x1 := X 1 + α 1 * t
  (1 / (2 * A ^ 3)) * (A * (X 0 * α 0 + X 1 * α 1 + A ^ 2 * t) * Real.sqrt (x0 ^ 2 + x1 ^ 2) +
    (X 0 * α 1 - X 1 * α 0) ^ 2 *
      Real.log (A * Real.sqrt (x0 ^ 2 + x1 ^ 2) + (X 0 * α 0 + X 1 * α 1 + A ^ 2 * t)))
/-- Positivity of `A`, `R(t)`, and `log` argument when $X_1 \alpha_2 - X_2 \alpha_1 \neq 0$. -/
theorem magIntegratedPhi_pos_of_cross_ne_zero {X α : Fin 2 → ℝ}
    (hcross : X 0 * α 1 - X 1 * α 0 ≠ 0) (t : ℝ) :
    let A := Real.sqrt (α 0 ^ 2 + α 1 ^ 2)
    let R := Real.sqrt ((X 0 + α 0 * t) ^ 2 + (X 1 + α 1 * t) ^ 2)
    0 < A ∧ 0 < R ∧ 0 < A * R + (X 0 * α 0 + X 1 * α 1 + A ^ 2 * t) := by
  intro A R; have hC2 : 0 < (X 0 * α 1 - X 1 * α 0) ^ 2 := sq_pos_of_ne_zero hcross
  have hA2 : 0 < α 0 ^ 2 + α 1 ^ 2 := by
    by_contra hle; push Not at hle; apply hcross
    simp [show α 0 = 0 by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)],
      show α 1 = 0 by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)]]
  have hA := Real.sqrt_pos.mpr hA2; let L := X 0 * α 0 + X 1 * α 1 + A ^ 2 * t
  have hlag : A ^ 2 * ((X 0 + α 0 * t) ^ 2 + (X 1 + α 1 * t) ^ 2) =
      L ^ 2 + (X 0 * α 1 - X 1 * α 0) ^ 2 := by simp only [L, A, Real.sq_sqrt hA2.le]; ring
  have hQ : 0 < (X 0 + α 0 * t) ^ 2 + (X 1 + α 1 * t) ^ 2 := by
    by_contra hle; push Not at hle; nlinarith [sq_nonneg L]
  have hR := Real.sqrt_pos.mpr hQ
  have hAR : (A * R) ^ 2 = L ^ 2 + (X 0 * α 1 - X 1 * α 0) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQ.le, hlag]
  exact ⟨hA, hR, by have := mul_nonneg hA.le hR.le; by_contra hle; push Not at hle
                    nlinarith [show (A * R) ^ 2 ≤ (-L) ^ 2 by nlinarith]⟩
/-- Derivative of `s ↦ magIntegratedPhi s X α` when $X_1 \alpha_2 - X_2 \alpha_1 \neq 0$. -/
theorem hasDerivAt_magIntegratedPhi {X α : Fin 2 → ℝ} (hcross : X 0 * α 1 - X 1 * α 0 ≠ 0)
    (t : ℝ) : HasDerivAt (fun s ↦ magIntegratedPhi s X α)
      (Real.sqrt ((X 0 + α 0 * t) ^ 2 + (X 1 + α 1 * t) ^ 2)) t := by
  obtain ⟨hA_pos, hR_pos, hW_pos⟩ := magIntegratedPhi_pos_of_cross_ne_zero hcross t
  let A := Real.sqrt (α 0 ^ 2 + α 1 ^ 2); let C := X 0 * α 1 - X 1 * α 0
  let R := fun s : ℝ ↦ Real.sqrt ((X 0 + α 0 * s) ^ 2 + (X 1 + α 1 * s) ^ 2)
  let L := fun s : ℝ ↦ X 0 * α 0 + X 1 * α 1 + A ^ 2 * s; let dId := hasDerivAt_id t
  have hAsq : A ^ 2 = α 0 ^ 2 + α 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hQ_pos := Real.sqrt_pos.mp hR_pos
  have hlag : A ^ 2 * R t ^ 2 = L t ^ 2 + C ^ 2 := by
    rw [Real.sq_sqrt hQ_pos.le]; simp only [L, C, hAsq]; ring
  have hL : HasDerivAt L (A ^ 2) t := ((dId.const_mul _).const_add _).congr_deriv (mul_one _)
  have hQ : HasDerivAt (fun s ↦ (X 0 + α 0 * s) ^ 2 + (X 1 + α 1 * s) ^ 2) (2 * L t) t :=
    deriv_congr (((((dId.const_mul (α 0)).const_add (X 0)).pow 2).add
      (((dId.const_mul (α 1)).const_add (X 1)).pow 2)).congr_deriv
      (by simp only [L, hAsq, id]; ring))
  have hRt : R t ≠ 0 := hR_pos.ne'; have hWt : A * R t + L t ≠ 0 := hW_pos.ne'
  have hAt : A ≠ 0 := hA_pos.ne'
  have hR : HasDerivAt R (L t / R t) t :=
    (hQ.sqrt hQ_pos.ne').congr_deriv (by change 2 * L t / (2 * R t) = L t / R t; field_simp [hRt])
  have hW : HasDerivAt (fun s ↦ A * R s + L s) (A * (A * R t + L t) / R t) t :=
    deriv_congr (((hR.const_mul A).add hL).congr_deriv (by field_simp [hRt]; ring))
  have hlog : HasDerivAt (fun s ↦ Real.log (A * R s + L s)) (A / R t) t :=
    (hW.log hWt).congr_deriv (by field_simp [hRt, hWt])
  have hinner : HasDerivAt (fun s ↦ A * L s * R s + C ^ 2 * Real.log (A * R s + L s))
      (2 * A ^ 3 * R t) t :=
    deriv_congr ((((hL.const_mul A).mul hR).add (hlog.const_mul (C ^ 2))).congr_deriv
      (by rw [show C ^ 2 = A ^ 2 * R t ^ 2 - L t ^ 2 by linarith]; field_simp [hRt]; ring))
  change HasDerivAt (fun s ↦ (1 / (2 * A ^ 3)) *
    (A * L s * R s + C ^ 2 * Real.log (A * R s + L s))) (R t) t
  exact (hinner.const_mul (1 / (2 * A ^ 3))).congr_deriv (by field_simp [hAt])
/-- Evaluation of `magQuadrature` for `planarRadius2D` via `magIntegratedPhi`. -/
theorem magQuadrature_planarRadius2D_eq_sub_magIntegratedPhi {X α : Fin 2 → ℝ}
    (hcross : X 0 * α 1 - X 1 * α 0 ≠ 0) (t : ℝ) :
    magQuadrature planarRadius2D t X α = magIntegratedPhi t X α - magIntegratedPhi 0 X α := by
  rw [magQuadrature, show (fun s : ℝ ↦ planarRadius2D (X + s • α)) =
    fun s ↦ Real.sqrt ((X 0 + α 0 * s) ^ 2 + (X 1 + α 1 * s) ^ 2) by
    ext s; simp [planarRadius2D, mul_comm]]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_magIntegratedPhi
    hcross s) ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt _).intervalIntegrable 0 t)
/-- Linear momentum test Hamiltonian $H_1(y) = \alpha_1 p_1 + \alpha_2 p_2$ on `ℝ⁴`. -/
def magTestH1 (α : Fin 2 → ℝ) (y : Fin 4 → ℝ) : ℝ := α 0 * y 0 + α 1 * y 1
/-- Linear position test Hamiltonian $H_2(y) = \beta_1 x_1 + \beta_2 x_2$ on `ℝ⁴`. -/
def magTestH2 (β : Fin 2 → ℝ) (y : Fin 4 → ℝ) : ℝ := β 0 * y 2 + β 1 * y 3
private lemma grad_magTestH1 (α : Fin 2 → ℝ) (y : Fin 4 → ℝ) :
    grad (magTestH1 α) y = ![α 0, α 1, 0, 0] := by
  rw [show magTestH1 α = fun z ↦ α 0 * z 0 + α 1 * z 1 + 0 * z 2 + 0 * z 3 + 0 by
    ext z; simp [magTestH1]]
  exact grad_affine4 (α 0) (α 1) 0 0 0 y
private lemma grad_magTestH2 (β : Fin 2 → ℝ) (y : Fin 4 → ℝ) :
    grad (magTestH2 β) y = ![0, 0, β 0, β 1] := by
  rw [show magTestH2 β = fun z ↦ 0 * z 0 + 0 * z 1 + β 0 * z 2 + β 1 * z 3 + 0 by
    ext z; simp [magTestH2]]
  exact grad_affine4 0 0 (β 0) (β 1) 0 y
/-- Verbatim printed map `T₁` (`x₁(0)` in row 4 and unweighted `∓ΔΦ` in rows 1–2). -/
def magT1Printed (B3 : (Fin 2 → ℝ) → ℝ) (t : ℝ) (α : Fin 2 → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-magQuadrature B3 t (planarPos y) α + y 0, magQuadrature B3 t (planarPos y) α + y 1,
    α 0 * t + y 2, α 1 * t + y 2]
/-- Discrepancy counterexample 1: at `t = 0` with `x₀ = (0, 1)`, `magT1Printed` ≠ `id`. -/
theorem magT1Printed_zero_ne_id (B3 : (Fin 2 → ℝ) → ℝ) (α p₀ : Fin 2 → ℝ) :
    magT1Printed B3 0 α ![p₀ 0, p₀ 1, 0, 1] = ![p₀ 0, p₀ 1, 0, 0] ∧
      magT1Printed B3 0 α ![p₀ 0, p₀ 1, 0, 1] ≠ ![p₀ 0, p₀ 1, 0, 1] := by
  have heval : magT1Printed B3 0 α ![p₀ 0, p₀ 1, 0, 1] = ![p₀ 0, p₀ 1, 0, 0] := by
    ext i; fin_cases i <;> simp [magT1Printed]
  exact ⟨heval, fun h ↦ by have h3 := congrFun (heval.symm.trans h) 3; norm_num at h3⟩
/-- Discrepancy counterexample 2a: at `y₀ = 0`, `α = (1, 0)`, `B₃ = 1`, `magT1Printed` fails ODE. -/
theorem not_hasDerivAt_magT1Printed_hamiltonianVec :
    ¬ HasDerivAt (fun t ↦ magT1Printed (fun _ ↦ 1) t ![1, 0] 0)
      (noncanonicalHamiltonianVec (magneticPoisson4D 1 1 (fun _ ↦ 1))
        (magTestH1 ![1, 0]) 0) 0 := by
  intro hd; have hd0 := (hasDerivAt_pi.mp hd) 0
  rw [show (fun t : ℝ ↦ magT1Printed (fun _ ↦ 1) t ![1, 0] 0 0) = fun t ↦ -t by
      ext t; simp [magT1Printed, magQuadrature],
    show noncanonicalHamiltonianVec (magneticPoisson4D 1 1 (fun _ ↦ 1))
      (magTestH1 ![1, 0]) 0 0 = 0 by rw [noncanonicalHamiltonianVec_apply, grad_magTestH1]; simp
      [magneticPoisson4D, Matrix.mulVec, dotProduct, Fin.sum_univ_four]] at hd0
  have hneg1 : (-1 : ℝ) = 0 := (hasDerivAt_id (0 : ℝ)).neg.unique hd0; norm_num at hneg1
/-- Discrepancy counterexample 2b: for `B₃(x) = x₁`, `t = 1`, `α = (1, 0)`, not a Poisson map. -/
theorem not_isPoissonMap_magT1Printed :
    ¬ Dynamics.IsPoissonMap (magneticPoisson4D 1 1 (fun x ↦ x 0))
      (magneticPoisson4D 1 1 (fun x ↦ x 0)) (magT1Printed (fun x ↦ x 0) 1 ![1, 0]) := by
  intro hP; let F := magT1Printed (fun x ↦ x 0) 1 ![1, 0]
  have hbr := hP (fun y ↦ y 0) (fun y ↦ y 1) (differentiable_apply 0) (differentiable_apply 1) 0
  have hq (y : Fin 4 → ℝ) :
      magQuadrature (fun x ↦ x 0) 1 (planarPos y) ![1, 0] = y 2 + 1 / 2 := by
    have ha (s : ℝ) : HasDerivAt (fun u : ℝ ↦ y 2 * u + u ^ 2 / 2) (y 2 + s) s :=
      deriv_congr ((((hasDerivAt_id s).const_mul (y 2)).add
        (((hasDerivAt_id s).pow 2).div_const 2)).congr_deriv (by dsimp only [id]; ring))
    rw [magQuadrature, show (fun s : ℝ ↦ (planarPos y + s • (![1, 0] : Fin 2 → ℝ)) 0) =
      fun s ↦ y 2 + s by ext s; simp [planarPos], intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ha s) ((continuous_const.add continuous_id).intervalIntegrable 0 1)]; ring
  have hg0 : grad ((fun y : Fin 4 → ℝ ↦ y 0) ∘ F) 0 = ![1, 0, -1, 0] := by
    rw [show ((fun y : Fin 4 → ℝ ↦ y 0) ∘ F) = fun z ↦ 1 * z 0 + 0 * z 1 + (-1) * z 2 +
      0 * z 3 + (-1 / 2) by ext z; simp [F, magT1Printed, hq]; ring]
    exact grad_affine4 _ _ _ _ _ 0
  have hg1 : grad ((fun y : Fin 4 → ℝ ↦ y 1) ∘ F) 0 = ![0, 1, 1, 0] := by
    rw [show ((fun y : Fin 4 → ℝ ↦ y 1) ∘ F) = fun z ↦ 0 * z 0 + 1 * z 1 + 1 * z 2 +
      0 * z 3 + 1 / 2 by ext z; simp [F, magT1Printed, hq]; ring]
    exact grad_affine4 _ _ _ _ _ 0
  rw [noncanonicalBracket_coord, noncanonicalBracket_apply, hg0, hg1] at hbr
  simp [magneticPoisson4D, magT1Printed, planarPos, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four] at hbr; norm_num at hbr
/-- Sharp repaired magnetic flow `T₁` for $H_1(y) = \alpha_1 p_1 + \alpha_2 p_2$ (`q = m = 1`). -/
def magT1 (B3 : (Fin 2 → ℝ) → ℝ) (t : ℝ) (α : Fin 2 → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![y 0 + α 1 * magQuadrature B3 t (planarPos y) α,
    y 1 - α 0 * magQuadrature B3 t (planarPos y) α, y 2 + α 0 * t, y 3 + α 1 * t]
/-- Exact magnetic flow `T₂` for $H_2(y) = \beta_1 x_1 + \beta_2 x_2$. -/
def magT2 (t : ℝ) (β : Fin 2 → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-β 0 * t + y 0, -β 1 * t + y 1, y 2, y 3]
@[simp] private lemma planarPos_magT1 (B3 : (Fin 2 → ℝ) → ℝ) (t : ℝ) (α : Fin 2 → ℝ)
    (y : Fin 4 → ℝ) : planarPos (magT1 B3 t α y) = planarPos y + t • α := by
  ext j; fin_cases j <;> simp [planarPos, magT1, mul_comm]
@[simp] theorem magT1_zero (B3 : (Fin 2 → ℝ) → ℝ) (α : Fin 2 → ℝ) (y : Fin 4 → ℝ) :
    magT1 B3 0 α y = y := by ext i; fin_cases i <;> simp [magT1]
@[simp] theorem magT2_zero (β : Fin 2 → ℝ) (y : Fin 4 → ℝ) :
    magT2 0 β y = y := by ext i; fin_cases i <;> simp [magT2]
/-- Group law for `magT1` when `B3` is continuous. -/
theorem magT1_add {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : Continuous B3) (s t : ℝ) (α : Fin 2 → ℝ)
    (y : Fin 4 → ℝ) : magT1 B3 s α (magT1 B3 t α y) = magT1 B3 (s + t) α y := by
  have hq := magQuadrature_add hB3 s t (planarPos y) α
  have hp : planarPos (magT1 B3 t α y) = planarPos y + t • α := planarPos_magT1 B3 t α y
  ext i; fin_cases i
  · change magT1 B3 t α y 0 + α 1 * magQuadrature B3 s (planarPos (magT1 B3 t α y)) α = _
    rw [hp]; dsimp only [magT1]; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    linear_combination α 1 * hq
  · change magT1 B3 t α y 1 - α 0 * magQuadrature B3 s (planarPos (magT1 B3 t α y)) α = _
    rw [hp]; dsimp only [magT1]; simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]; linear_combination -(α 0 * hq)
  all_goals simp [magT1]; ring
/-- Group law for `magT2`. -/
theorem magT2_add (s t : ℝ) (β : Fin 2 → ℝ) (y : Fin 4 → ℝ) :
    magT2 s β (magT2 t β y) = magT2 (s + t) β y := by ext i; fin_cases i <;> simp [magT2] <;> ring
/-- Exact invertibility of `magT1 B3 t α` by `magT1 B3 (-t) α` when `B3` is continuous. -/
theorem magT1_neg_comp_self {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : Continuous B3) (t : ℝ) (α : Fin 2 → ℝ)
    (y : Fin 4 → ℝ) : magT1 B3 (-t) α (magT1 B3 t α y) = y := by
  rw [magT1_add hB3, neg_add_cancel, magT1_zero]
/-- `magT1 B3 t α` is a bijection on `ℝ⁴` for every continuous `B3`. -/
theorem bijective_magT1 {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : Continuous B3) (t : ℝ) (α : Fin 2 → ℝ) :
    Function.Bijective (magT1 B3 t α) :=
  Function.bijective_iff_has_inverse.mpr ⟨magT1 B3 (-t) α, magT1_neg_comp_self hB3 t α,
    fun y ↦ by simpa using magT1_neg_comp_self hB3 (-t) α y⟩
/-- `magT2 t β` is a bijection on `ℝ⁴` with inverse `magT2 (-t) β`. -/
theorem bijective_magT2 (t : ℝ) (β : Fin 2 → ℝ) : Function.Bijective (magT2 t β) :=
  Function.bijective_iff_has_inverse.mpr ⟨magT2 (-t) β,
    fun y ↦ by rw [magT2_add, neg_add_cancel, magT2_zero],
    fun y ↦ by rw [magT2_add, add_neg_cancel, magT2_zero]⟩
/-- For continuous `B3`, `s ↦ magT1 B3 s α y` solves the 4D magnetic Hamilton equations. -/
theorem hasDerivAt_magT1 {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : Continuous B3) (t : ℝ) (α : Fin 2 → ℝ)
    (y : Fin 4 → ℝ) : HasDerivAt (fun s ↦ magT1 B3 s α y)
      (noncanonicalHamiltonianVec (magneticPoisson4D 1 1 B3)
        (magTestH1 α) (magT1 B3 t α y)) t := by
  have hvec : noncanonicalHamiltonianVec (magneticPoisson4D 1 1 B3) (magTestH1 α)
      (magT1 B3 t α y) = ![α 1 * B3 (planarPos y + t • α),
        0 - α 0 * B3 (planarPos y + t • α), α 0, α 1] := by
    rw [noncanonicalHamiltonianVec_def, grad_magTestH1]; ext i; fin_cases i <;>
      simp [magneticPoisson4D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hQ := hasDerivAt_magQuadrature hB3 t (planarPos y) α; let dId := hasDerivAt_id t
  rw [hvec, hasDerivAt_pi]; exact forall_fin_four ((hQ.const_mul (α 1)).const_add (y 0))
    (deriv_congr ((hasDerivAt_const t (y 1)).sub (hQ.const_mul (α 0))))
    (((dId.const_mul (α 0)).const_add (y 2)).congr_deriv (mul_one _))
    (((dId.const_mul (α 1)).const_add (y 3)).congr_deriv (mul_one _))
/-- `s ↦ magT2 s β y` solves the exact 4D magnetic Hamilton equations for `magTestH2 β`. -/
theorem hasDerivAt_magT2 (B3 : (Fin 2 → ℝ) → ℝ) (t : ℝ) (β : Fin 2 → ℝ) (y : Fin 4 → ℝ) :
    HasDerivAt (fun s ↦ magT2 s β y)
      (noncanonicalHamiltonianVec (magneticPoisson4D 1 1 B3) (magTestH2 β) (magT2 t β y)) t := by
  let dId := hasDerivAt_id t
  rw [show noncanonicalHamiltonianVec (magneticPoisson4D 1 1 B3) (magTestH2 β) (magT2 t β y) =
    ![-β 0, -β 1, 0, 0] by rw [noncanonicalHamiltonianVec_def, grad_magTestH2]; ext i; fin_cases i
      <;> simp [magneticPoisson4D, Matrix.mulVec, dotProduct, Fin.sum_univ_four], hasDerivAt_pi]
  exact forall_fin_four (((dId.const_mul (-β 0)).add_const (y 0)).congr_deriv (mul_one _))
    (((dId.const_mul (-β 1)).add_const (y 1)).congr_deriv (mul_one _))
    (hasDerivAt_const t (y 2)) (hasDerivAt_const t (y 3))
private lemma differentiable_magQuadrature {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : ContDiff ℝ 1 B3)
    (t : ℝ) (α : Fin 2 → ℝ) : Differentiable ℝ (fun Z ↦ magQuadrature B3 t Z α) :=
  ((hB3.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))).parametric_intervalIntegral)
    |>.differentiable one_ne_zero
private lemma directional_deriv_magQuadrature {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : ContDiff ℝ 1 B3)
    (t : ℝ) (X α : Fin 2 → ℝ) : α 0 * partialDeriv 0 (fun Z ↦ magQuadrature B3 t Z α) X +
      α 1 * partialDeriv 1 (fun Z ↦ magQuadrature B3 t Z α) X = B3 (X + t • α) - B3 X := by
  have hd1 := hasDerivAt_comp_line (v := α) (differentiable_magQuadrature hB3 t α X)
  have ht1 : HasDerivAt (fun r : ℝ ↦ magQuadrature B3 (t + r) X α) (B3 (X + t • α)) 0 :=
    ((hasDerivAt_magQuadrature hB3.continuous (t + 0) X α).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add t)).congr_deriv (by simp)
  have ht0 : HasDerivAt (fun r : ℝ ↦ magQuadrature B3 r X α) (B3 X) 0 :=
    (hasDerivAt_magQuadrature hB3.continuous 0 X α).congr_deriv (by simp)
  have heq := hd1.unique (deriv_congr (ht1.sub ht0)
    (heq := fun r ↦ eq_sub_iff_add_eq'.mpr (magQuadrature_add hB3.continuous t r X α)))
  rw [fderiv_apply_eq_dotProduct_grad, dotProduct, Fin.sum_univ_two, grad_apply,
    grad_apply] at heq; linear_combination heq
/-- For every `C^1` scalar field `B3`, `magT1 B3 t α` is an exact magnetic Poisson map. -/
theorem isPoissonMap_magT1 {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : ContDiff ℝ 1 B3) (t : ℝ)
    (α : Fin 2 → ℝ) :
    Dynamics.IsPoissonMap (magneticPoisson4D 1 1 B3) (magneticPoisson4D 1 1 B3)
      (magT1 B3 t α) := by
  let Ψ : (Fin 2 → ℝ) → ℝ := fun X ↦ magQuadrature B3 t X α
  have hΨd : Differentiable ℝ Ψ := differentiable_magQuadrature hB3 t α
  have hd : Differentiable ℝ (magT1 B3 t α) := differentiable_pi.mpr <| forall_fin_four
    ((differentiable_apply 0).add ((hΨd.comp differentiable_planarPos).const_mul (α 1)))
    ((differentiable_apply 1).sub ((hΨd.comp differentiable_planarPos).const_mul (α 0)))
    ((differentiable_apply 2).add_const (α 0 * t)) ((differentiable_apply 3).add_const (α 1 * t))
  rw [isPoissonMap_iff_coordJacobianMatrix hd]; intro y
  set ψ0 := partialDeriv 0 Ψ (planarPos y)
  set ψ1 := partialDeriv 1 Ψ (planarPos y)
  let dΨ := (hΨd _).comp y (differentiable_planarPos y)
  have hcomp (k : Fin 4) : partialDeriv k (Ψ ∘ planarPos) y =
      if k = 2 then ψ0 else if k = 3 then ψ1 else 0 := by
    rw [partialDeriv_comp_vec (hΨd _) (differentiable_planarPos y) k, Fin.sum_univ_two]
    fin_cases k <;> simp [planarPos, ψ0, ψ1]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 2 => α 1 * ψ0 | 0, 3 => α 1 * ψ1
    | 1, 1 => 1 | 1, 2 => -α 0 * ψ0 | 1, 3 => -α 0 * ψ1
    | 2, 2 => 1 | 3, 3 => 1 | _, _ => 0
  have hjac : coordJacobianMatrix (magT1 B3 t α) y = M := by
    ext i j; rw [coordJacobianMatrix_apply]; revert i; refine forall_fin_four ?_ ?_ ?_ ?_
    · change partialDeriv j (fun z : Fin 4 → ℝ ↦ z 0 + α 1 * (Ψ ∘ planarPos) z) y = _
      rw [partialDeriv_coord_add j 0 (dΨ.const_mul _), partialDeriv_const_mul, hcomp j]
      fin_cases j <;> simp [M]
    · change partialDeriv j (fun z : Fin 4 → ℝ ↦ z 1 - α 0 * (Ψ ∘ planarPos) z) y = _
      rw [show (fun z : Fin 4 → ℝ ↦ z 1 - α 0 * (Ψ ∘ planarPos) z) =
          fun z ↦ z 1 + (-α 0) * (Ψ ∘ planarPos) z by ext z; ring,
        partialDeriv_coord_add j 1 (dΨ.const_mul _), partialDeriv_const_mul, hcomp j]
      fin_cases j <;> simp [M]
    · change partialDeriv j (fun z : Fin 4 → ℝ ↦ z 2 + α 0 * t) y = _
      rw [partialDeriv_add_const_coord]; fin_cases j <;> simp [M]
    · change partialDeriv j (fun z : Fin 4 → ℝ ↦ z 3 + α 1 * t) y = _
      rw [partialDeriv_add_const_coord]; fin_cases j <;> simp [M]
  have hdir : α 0 * ψ0 + α 1 * ψ1 = B3 (planarPos y + t • α) - B3 (planarPos y) :=
    directional_deriv_magQuadrature hB3 t (planarPos y) α
  have hp : planarPos (magT1 B3 t α y) = planarPos y + t • α := planarPos_magT1 B3 t α y
  clear_value ψ0 ψ1
  rw [hjac]; ext i j; revert i j
  refine forall_fin_four ?_ ?_ ?_ ?_ <;> refine forall_fin_four ?_ ?_ ?_ ?_ <;>
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four,
      Fin.isValue, magneticPoisson4D, hp, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    <;> linarith
private lemma differentiable_magT2 (t : ℝ) (β : Fin 2 → ℝ) : Differentiable ℝ (magT2 t β) :=
  differentiable_pi.mpr <| forall_fin_four ((differentiable_apply 0).const_add _)
    ((differentiable_apply 1).const_add _) (differentiable_apply 2) (differentiable_apply 3)
/-- `magT2 t β` is an exact coordinate Poisson map for `magneticPoisson4D 1 1 B3`. -/
theorem isPoissonMap_magT2 (B3 : (Fin 2 → ℝ) → ℝ) (t : ℝ) (β : Fin 2 → ℝ) :
    Dynamics.IsPoissonMap (magneticPoisson4D 1 1 B3) (magneticPoisson4D 1 1 B3) (magT2 t β) := by
  rw [isPoissonMap_iff_coordJacobianMatrix (differentiable_magT2 t β)]; intro y
  have hjac : coordJacobianMatrix (magT2 t β) y = 1 := by
    ext i j; rw [coordJacobianMatrix_apply, Matrix.one_apply]; fin_cases i
    · change partialDeriv j (fun z : Fin 4 → ℝ ↦ -β 0 * t + z 0) y = _
      rw [show (fun z : Fin 4 → ℝ ↦ -β 0 * t + z 0) = fun z ↦ z 0 + (-β 0 * t) by ext z; ring,
        partialDeriv_add_const_coord]; fin_cases j <;> simp
    · change partialDeriv j (fun z : Fin 4 → ℝ ↦ -β 1 * t + z 1) y = _
      rw [show (fun z : Fin 4 → ℝ ↦ -β 1 * t + z 1) = fun z ↦ z 1 + (-β 1 * t) by ext z; ring,
        partialDeriv_add_const_coord]; fin_cases j <;> simp
    · change partialDeriv j (fun z : Fin 4 → ℝ ↦ z 2) y = _
      fin_cases j <;> simp
    · change partialDeriv j (fun z : Fin 4 → ℝ ↦ z 3) y = _
      fin_cases j <;> simp
  have hpos : planarPos (magT2 t β y) = planarPos y := funext fun k ↦ by fin_cases k <;> rfl
  rw [hjac, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]; simp [magneticPoisson4D, hpos]
/-- For every `C^1` field `B3`, `magT2 ∘ magT1` is a bijective magnetic coordinate Poisson map. -/
theorem isPoissonMap_magT2_comp_magT1 {B3 : (Fin 2 → ℝ) → ℝ} (hB3 : ContDiff ℝ 1 B3) (h : ℝ)
    (α β : Fin 2 → ℝ) :
    Dynamics.IsPoissonMap (magneticPoisson4D 1 1 B3) (magneticPoisson4D 1 1 B3)
      (magT2 (h / 2) β ∘ magT1 B3 (h / 2) α) ∧
      Function.Bijective (magT2 (h / 2) β ∘ magT1 B3 (h / 2) α) :=
  ⟨(isPoissonMap_magT2 B3 (h / 2) β).comp (isPoissonMap_magT1 hB3 (h / 2) α)
    (differentiable_magT2 (h / 2) β),
    (bijective_magT2 (h / 2) β).comp (bijective_magT1 hB3.continuous (h / 2) α)⟩
/-- Explicit parameter inversion for `α` on a step of size `h`. -/
def magSolveAlpha (h : ℝ) (y yf : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![(2 / h) * (yf 2 - y 2), (2 / h) * (yf 3 - y 3)]
/-- Repaired intermediate momentum $p^*$ produced by `magT1 B3 (h / 2) α y`. -/
def magIntermediateMom (B3 : (Fin 2 → ℝ) → ℝ) (h : ℝ) (y : Fin 4 → ℝ) (α : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ![y 0 + α 1 * magQuadrature B3 (h / 2) (planarPos y) α,
    y 1 - α 0 * magQuadrature B3 (h / 2) (planarPos y) α]
/-- Explicit parameter inversion for `β` from intermediate momentum `pStar` and target `yf`. -/
def magSolveBeta (h : ℝ) (pStar : Fin 2 → ℝ) (yf : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![(2 / h) * (pStar 0 - yf 0), (2 / h) * (pStar 1 - yf 1)]
/-- Exact 2-step transition theorem: `magSolveAlpha` and `magSolveBeta` steer `y` to `yf`. -/
theorem magT2_comp_magT1_eq_target (B3 : (Fin 2 → ℝ) → ℝ) {h : ℝ} (hh : h ≠ 0)
    (y yf : Fin 4 → ℝ) :
    magT2 (h / 2) (magSolveBeta h (magIntermediateMom B3 h y (magSolveAlpha h y yf)) yf)
      (magT1 B3 (h / 2) (magSolveAlpha h y yf) y) = yf := by
  ext i; fin_cases i <;>
    simp [magT2, magT1, magSolveAlpha, magIntermediateMom, magSolveBeta] <;> field_simp [hh] <;>
    ring
/-- Existence and uniqueness of the root-free 2-step parameter inversion for `h ≠ 0`. -/
theorem magT2_comp_magT1_eq_iff (B3 : (Fin 2 → ℝ) → ℝ) {h : ℝ} (hh : h ≠ 0)
    (y yf : Fin 4 → ℝ) (α β : Fin 2 → ℝ) : magT2 (h / 2) β (magT1 B3 (h / 2) α y) = yf ↔
      α = magSolveAlpha h y yf ∧ β = magSolveBeta h (magIntermediateMom B3 h y α) yf := by
  refine ⟨fun heq ↦ ?_, fun ⟨hα, hβ⟩ ↦ by
    rw [hβ, hα]; exact magT2_comp_magT1_eq_target B3 hh y yf⟩
  have h0 := congrFun heq 0; have h1 := congrFun heq 1
  have h2 := congrFun heq 2; have h3 := congrFun heq 3; simp [magT2, magT1] at h0 h1 h2 h3
  exact ⟨by ext j; fin_cases j <;> simp [magSolveAlpha] <;> field_simp [hh] <;> linarith,
    by ext j; fin_cases j <;> simp [magSolveBeta, magIntermediateMom] <;> field_simp [hh] <;>
      linarith⟩

end Papers.arxiv_2308_15349
