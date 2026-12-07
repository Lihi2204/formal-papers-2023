module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15210.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import PaperLib.Analysis.ODE.LaxPair

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lax Pairs, Explicit Conserved Charges, and Poisson Involution for $A_n$-CMS Models

Formalization of Section 2 (`Calogero.tex:80–159`) of `arXiv:2307.15210v1`, using standard Lean
axioms:

* Explicit $A_2$ trace formulas $Q_1, \dots, Q_5$ from `anLaxMatrix`, including $Q_4$ and $Q_5$
  via the Hermitian spectral theorem (`Matrix.IsHermitian.spectral_theorem`).
* Symplectic gradients, Hamiltonian vector fields (`TauCeti.stdSymplecticForm`), and Poisson
  involution $\{Q_i, Q_j\} = 0$ for $1 \le i, j \le 3$ from `IsCalogeroFactorization` and for
  the rational, hyperbolic, and trigonometric models.
* General $A_n$ center-of-mass Poisson bracket $\{\chi, Q_{m+1}\} = m Q_m$ for all $n \ge 0$
  and $m \ge 1$.
* Equivalence of the $Q_2$-flow Lax pair (`a2LaxM2`) and repaired $Q_3$-flow Lax pairs
  (`a2LaxM3Calogero`, `a2LaxM3CM`) with Hamilton's equations (on relative coordinates
  unconditionally from the Lax equation, and on full coordinates together with the center-of-mass
  velocity).

## Source correspondence

* `Calogero.tex:84–105`: `A2Q2FlowODE`, `A2Q2RelFlowODE`, `isLaxPairAt_a2LaxM2_of_flow`,
  `isLaxPairAt_a2LaxM2_iff_relFlow`, `isLaxPairAt_a2LaxM2_iff_gaugeFlow`, `isLaxPairAt_a2LaxM2_iff`.
* `Calogero.tex:107–117`: `anCharge_one_eq_sum`, `a2Charge_one_eq_a2Q1`–`a2Charge_five_eq_a2Q5`.
* `Calogero.tex:118–131`: `hamiltonianVectorField_a2Q2`, `hamiltonianVectorField_a2Q3`,
  `poissonBracket_a2Q1_a2Q2`, `poissonBracket_a2Q1_a2Q3`, `poissonBracket_a2Q2_a2Q3_eq`,
  `poissonBracket_comCoord_anCharge`.
* `Calogero.tex:132–156`: `A2Q3FlowODE`, `A2Q3RelFlowODE`, `isLaxPairAt_a2LaxM3Calogero_iff`,
  `isLaxPairAt_a2LaxM3Calogero_iff_gaugeFlow`, `isLaxPairAt_a2LaxM3CM_iff`,
  `isLaxPairAt_a2LaxM3CM_iff_gaugeFlow`.
-/

public section

namespace Papers.arxiv_2307_15210

open scoped ComplexConjugate InnerProductSpace Matrix Real

/-! ### Helper Lemmas and Eigenvalue Power-Trace Representation -/

private theorem hasDerivAt_euclideanSpace_iff {n : ℕ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt q v t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ q s i) (v i) t := by
  refine ⟨fun h i ↦ by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, q s i • EuclideanSpace.basisFun (Fin n) ℝ i)
      (∑ i : Fin n, v i • EuclideanSpace.basisFun (Fin n) ℝ i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (h i).smul_const (EuclideanSpace.basisFun (Fin n) ℝ i)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · ext k; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  · ext k; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

private theorem hasDerivAt_prod_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f₁ : ℝ → E₁} {f₂ : ℝ → E₂}
    {v₁ : E₁} {v₂ : E₂} {t : ℝ} :
    HasDerivAt (fun s ↦ (f₁ s, f₂ s)) (v₁, v₂) t ↔ HasDerivAt f₁ v₁ t ∧ HasDerivAt f₂ v₂ t :=
  ⟨fun h ↦ ⟨hasDerivAt_iff_hasFDerivAt.mpr (h.hasFDerivAt.fst.congr_fderiv (by ext; simp)),
    hasDerivAt_iff_hasFDerivAt.mpr (h.hasFDerivAt.snd.congr_fderiv (by ext; simp))⟩,
    fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

/-- For any Hermitian matrix `A : Matrix ι ι ℂ`, `tr(A^k) = ∑ i, (eigenvalues i : ℂ)^k`. -/
theorem isHermitian_trace_pow_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : ι, ((hA.eigenvalues i : ℝ) : ℂ) ^ k := by
  let U := hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hpow : A ^ k = (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U) (D ^ k) := by
    rw [map_pow]; exact congrArg (· ^ k) hA.spectral_theorem
  rw [hpow, Unitary.conjStarAlgAut_apply]
  have hU : (star (U : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  calc
    ((U : Matrix ι ι ℂ) * D ^ k * star (U : Matrix ι ι ℂ)).trace
        = ((U : Matrix ι ι ℂ) * (D ^ k * star (U : Matrix ι ι ℂ))).trace := by rw [Matrix.mul_assoc]
    _ = ((D ^ k * star (U : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ)).trace := Matrix.trace_mul_comm _ _
    _ = (D ^ k * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ))).trace := by rw [Matrix.mul_assoc]
    _ = (D ^ k).trace := by rw [hU, Matrix.mul_one]
    _ = ∑ i : ι, ((hA.eigenvalues i : ℝ) : ℂ) ^ k := by
          simp [D, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply]

/-- For every `n` and `m`, `anCharge f g (m + 1) x` equals `(1 / (m + 1)) * ∑ i, λ_i^(m + 1)`
where `λ_i` are the eigenvalues of the Hermitian Lax matrix `anLaxMatrix f g x.1 x.2`. -/
theorem anCharge_eq_sum_eigenvalues_pow {n : ℕ} (f : ℝ → ℝ) (g : ℝ) (m : ℕ)
    (x : PhaseSpace (n + 1)) :
    anCharge f g (m + 1) x =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (n + 1), (isHermitian_anLaxMatrix f g x.1 x.2).eigenvalues i ^ (m + 1) := by
  rw [anCharge_succ, isHermitian_trace_pow_eq_sum (isHermitian_anLaxMatrix f g x.1 x.2) (m + 1)]
  congr 1; norm_cast

/-! ### Explicit $A_2$ Trace Formulas $Q_1, \dots, Q_5$ (`Calogero.tex:107–117`) -/

/-- The first charge `Q_1` of the $A_n$ CMS model equals the total momentum `∑ i, p_i`. -/
theorem anCharge_one_eq_sum {n : ℕ} (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace (n + 1)) :
    anCharge f g 1 x = ∑ i : Fin (n + 1), x.2 i := by
  rw [anCharge_succ, pow_one]
  simp [Matrix.trace, Matrix.diag_apply, anLaxMatrix_diag]

/-- For $A_2$, `anCharge f g 1 x = a2Q1 x`. -/
theorem a2Charge_one_eq_a2Q1 (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    anCharge f g 1 x = a2Q1 x := by
  rw [anCharge_one_eq_sum, Fin.sum_univ_three, a2Q1_def]

/-- For $A_2$ and `0 ≤ g`, `anCharge f g 2 x = a2Q2 f g x`. -/
theorem a2Charge_two_eq_a2Q2 (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g) (x : PhaseSpace 3) :
    anCharge f g 2 x = a2Q2 f g x := by
  rw [anCharge_succ, a2Q2_def, pow_two, Matrix.trace]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, one_div, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.isValue, anLaxMatrix_diag, zero_lt_one, anLaxMatrix_gt, neg_mul,
    mul_neg, Fin.reduceLT, anLaxMatrix_lt, neg_neg, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, Complex.I_re,
    zero_mul, Complex.I_im, sub_self, Complex.mul_im, one_mul, zero_add, zero_sub,
    a2Root_zero, inner_typeAPosRoot, a2Root_one, a2Root_two]
  ring_nf; rw [Real.sq_sqrt hg]; ring

/-- For $A_2$ and `0 ≤ g`, `anCharge f g 3 x = a2Q3 f g x`. -/
theorem a2Charge_three_eq_a2Q3 (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g) (x : PhaseSpace 3) :
    anCharge f g 3 x = a2Q3 f g x := by
  rw [anCharge_succ, a2Q3_def, pow_succ, pow_two, Matrix.trace]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, one_div, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.isValue, anLaxMatrix_diag, zero_lt_one, anLaxMatrix_gt, neg_mul,
    mul_neg, Fin.reduceLT, anLaxMatrix_lt, neg_neg, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, Complex.I_re,
    zero_mul, Complex.I_im, sub_self, Complex.mul_im, one_mul, zero_add, zero_sub,
    Complex.add_im, add_zero, Complex.neg_im, neg_zero, a2Root_zero, inner_typeAPosRoot,
    a2Root_one, a2Root_two]
  ring_nf; rw [Real.sq_sqrt hg]; ring

/-- For $A_2$ and `0 ≤ g`, `anCharge f g 4 x = a2Q4 f g x` via the spectral power sums. -/
theorem a2Charge_four_eq_a2Q4 (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g) (x : PhaseSpace 3) :
    anCharge f g 4 x = a2Q4 f g x := by
  rw [a2Q4_def, ← a2Charge_one_eq_a2Q1 f g x, ← a2Charge_two_eq_a2Q2 f hg x,
    ← a2Charge_three_eq_a2Q3 f hg x, anCharge_eq_sum_eigenvalues_pow f g 3 x,
    anCharge_eq_sum_eigenvalues_pow f g 0 x, anCharge_eq_sum_eigenvalues_pow f g 1 x,
    anCharge_eq_sum_eigenvalues_pow f g 2 x]
  simp only [Nat.reduceAdd, Fin.sum_univ_three]; norm_num; ring

/-- For $A_2$ and `0 ≤ g`, `anCharge f g 5 x = a2Q5 f g x` via the spectral power sums. -/
theorem a2Charge_five_eq_a2Q5 (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g) (x : PhaseSpace 3) :
    anCharge f g 5 x = a2Q5 f g x := by
  rw [a2Q5_def, ← a2Charge_one_eq_a2Q1 f g x, ← a2Charge_two_eq_a2Q2 f hg x,
    ← a2Charge_three_eq_a2Q3 f hg x, ← a2Charge_four_eq_a2Q4 f hg x,
    anCharge_eq_sum_eigenvalues_pow f g 4 x, anCharge_eq_sum_eigenvalues_pow f g 0 x,
    anCharge_eq_sum_eigenvalues_pow f g 1 x, anCharge_eq_sum_eigenvalues_pow f g 2 x,
    anCharge_eq_sum_eigenvalues_pow f g 3 x]
  simp only [Nat.reduceAdd, Fin.sum_univ_three]; norm_num; ring

/-! ### Symplectic Gradients, Hamiltonian Vector Fields, and Poisson Brackets -/

/-- Position gradient $\nabla_q Q_2(q, p)$ for $A_2$-CMS (`Calogero.tex:104`). -/
noncomputable def a2Q2GradQ (f fp : ℝ → ℝ) (g : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 * g) • ∑ j : Fin 3, (f ⟪a2Root j, q⟫_ℝ * fp ⟪a2Root j, q⟫_ℝ) • a2Root j

theorem a2Q2GradQ_def (f fp : ℝ → ℝ) (g : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    a2Q2GradQ f fp g q =
      (2 * g) • ∑ j : Fin 3, (f ⟪a2Root j, q⟫_ℝ * fp ⟪a2Root j, q⟫_ℝ) • a2Root j := by
  rfl

@[simp]
theorem a2Q2GradQ_apply (f fp : ℝ → ℝ) (g : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    a2Q2GradQ f fp g q i =
      2 * g * ∑ j : Fin 3, a2Root j i * f ⟪a2Root j, q⟫_ℝ * fp ⟪a2Root j, q⟫_ℝ := by
  rw [a2Q2GradQ_def]
  simp only [Fin.sum_univ_three, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Pairwise momentum sums `(p_0 + p_1, p_1 + p_2, p_0 + p_2)` indexed by the $A_2$ positive
roots (`Calogero.tex:112–114, 130`). -/
noncomputable def a2PairMom (p : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ
  | 0 => p 0 + p 1 | 1 => p 1 + p 2 | 2 => p 0 + p 2

theorem a2PairMom_def (p : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    a2PairMom p j = match j with
      | 0 => p 0 + p 1 | 1 => p 1 + p 2 | 2 => p 0 + p 2 := by
  fin_cases j <;> rfl

@[simp] theorem a2PairMom_zero (p : EuclideanSpace ℝ (Fin 3)) : a2PairMom p 0 = p 0 + p 1 := by rfl
@[simp] theorem a2PairMom_one (p : EuclideanSpace ℝ (Fin 3)) : a2PairMom p 1 = p 1 + p 2 := by rfl
@[simp] theorem a2PairMom_two (p : EuclideanSpace ℝ (Fin 3)) : a2PairMom p 2 = p 0 + p 2 := by rfl

/-- Momentum gradient $\nabla_p Q_3(q, p)$ for $A_2$-CMS (`Calogero.tex:129`). -/
noncomputable def a2Q3GradP (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => x.2 0 ^ 2 + g * (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 + f ⟪a2Root 2, x.1⟫_ℝ ^ 2)
    | 1 => x.2 1 ^ 2 + g * (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 + f ⟪a2Root 1, x.1⟫_ℝ ^ 2)
    | 2 => x.2 2 ^ 2 + g * (f ⟪a2Root 1, x.1⟫_ℝ ^ 2 + f ⟪a2Root 2, x.1⟫_ℝ ^ 2)

theorem a2Q3GradP_def (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q3GradP f g x = WithLp.toLp 2 fun i ↦ match i with
      | 0 => x.2 0 ^ 2 + g * (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 + f ⟪a2Root 2, x.1⟫_ℝ ^ 2)
      | 1 => x.2 1 ^ 2 + g * (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 + f ⟪a2Root 1, x.1⟫_ℝ ^ 2)
      | 2 => x.2 2 ^ 2 + g * (f ⟪a2Root 1, x.1⟫_ℝ ^ 2 + f ⟪a2Root 2, x.1⟫_ℝ ^ 2) := by
  rfl

@[simp] theorem a2Q3GradP_zero (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q3GradP f g x 0 = x.2 0 ^ 2 + g * (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 + f ⟪a2Root 2, x.1⟫_ℝ ^ 2) := by
  rfl

@[simp] theorem a2Q3GradP_one (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q3GradP f g x 1 = x.2 1 ^ 2 + g * (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 + f ⟪a2Root 1, x.1⟫_ℝ ^ 2) := by
  rfl

@[simp] theorem a2Q3GradP_two (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q3GradP f g x 2 = x.2 2 ^ 2 + g * (f ⟪a2Root 1, x.1⟫_ℝ ^ 2 + f ⟪a2Root 2, x.1⟫_ℝ ^ 2) := by
  rfl

theorem sum_a2Q3GradP (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    ∑ i : Fin 3, a2Q3GradP f g x i = 2 * a2Q2 f g x := by
  rw [Fin.sum_univ_three, a2Q2_def]; simp only [a2Q3GradP_zero, a2Q3GradP_one, a2Q3GradP_two]; ring

/-- Position gradient $\nabla_q Q_3(q, p)$ for $A_2$-CMS (`Calogero.tex:130`). -/
noncomputable def a2Q3GradQ (f fp : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 * g) • ∑ j : Fin 3,
    (a2PairMom x.2 j * f ⟪a2Root j, x.1⟫_ℝ * fp ⟪a2Root j, x.1⟫_ℝ) • a2Root j

theorem a2Q3GradQ_def (f fp : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2Q3GradQ f fp g x =
      (2 * g) • ∑ j : Fin 3,
        (a2PairMom x.2 j * f ⟪a2Root j, x.1⟫_ℝ * fp ⟪a2Root j, x.1⟫_ℝ) • a2Root j := by
  rfl

@[simp]
theorem a2Q3GradQ_apply (f fp : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) (i : Fin 3) :
    a2Q3GradQ f fp g x i =
      2 * g * ∑ j : Fin 3,
        a2Root j i * a2PairMom x.2 j * f ⟪a2Root j, x.1⟫_ℝ * fp ⟪a2Root j, x.1⟫_ℝ := by
  rw [a2Q3GradQ_def]
  simp only [Fin.sum_univ_three, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Fréchet derivative of the center-of-mass coordinate `comCoord` on `PhaseSpace n`. -/
theorem hasFDerivAt_comCoord {n : ℕ} (x : PhaseSpace n) :
    HasFDerivAt comCoord
      ((innerSL ℝ (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))).coprod (innerSL ℝ 0)) x := by
  have hfn : (comCoord : PhaseSpace n → ℝ) =
      ((innerSL ℝ (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))).coprod (innerSL ℝ 0)) := by
    ext y; simp [comCoord_def, PiLp.inner_apply]
  rw [hfn]; exact ContinuousLinearMap.hasFDerivAt _

/-- Fréchet derivative of `a2Q1` on `PhaseSpace 3`. -/
theorem hasFDerivAt_a2Q1 (x : PhaseSpace 3) :
    HasFDerivAt a2Q1
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod
        (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))))) x := by
  have hfn : a2Q1 =
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod
        (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))))) := by
    ext y; simp [a2Q1_def, PiLp.inner_apply, Fin.sum_univ_three]
  rw [hfn]; exact ContinuousLinearMap.hasFDerivAt _

private noncomputable def pProj (i : Fin 3) : PhaseSpace 3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem hasFDerivAt_f_sq_root {f fp : ℝ → ℝ} {x : PhaseSpace 3} {j : Fin 3}
    (hf : HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    HasFDerivAt (fun y : PhaseSpace 3 ↦ f ⟪a2Root j, y.1⟫_ℝ ^ 2)
      ((innerSL ℝ ((2 * f ⟪a2Root j, x.1⟫_ℝ * fp ⟪a2Root j, x.1⟫_ℝ) • a2Root j)).coprod
        (innerSL ℝ 0)) x := by
  let Lq : PhaseSpace 3 →L[ℝ] ℝ := (innerSL ℝ (a2Root j)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hf1 : HasFDerivAt (fun y : PhaseSpace 3 ↦ f ⟪a2Root j, y.1⟫_ℝ)
      (fp ⟪a2Root j, x.1⟫_ℝ • Lq) x := hf.comp_hasFDerivAt x (ContinuousLinearMap.hasFDerivAt Lq)
  refine (hf1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [Lq]; ring)

/-- Fréchet derivative of `a2Q2 f g` when `f` is differentiable at each $A_2$ root inner product.
-/
theorem hasFDerivAt_a2Q2 {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    HasFDerivAt (a2Q2 f g) ((innerSL ℝ (a2Q2GradQ f fp g x.1)).coprod (innerSL ℝ x.2)) x := by
  have hp : HasFDerivAt (fun y : PhaseSpace 3 ↦ (1 / 2 : ℝ) * (y.2 0 ^ 2 + y.2 1 ^ 2 + y.2 2 ^ 2))
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod (innerSL ℝ x.2)) x :=
    (((((pProj 0).hasFDerivAt.pow 2).add ((pProj 1).hasFDerivAt.pow 2)).add
      ((pProj 2).hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp [pProj, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have hsum : HasFDerivAt (fun y : PhaseSpace 3 ↦
      g * (f ⟪a2Root 0, y.1⟫_ℝ ^ 2 + f ⟪a2Root 1, y.1⟫_ℝ ^ 2 + f ⟪a2Root 2, y.1⟫_ℝ ^ 2))
      ((innerSL ℝ (a2Q2GradQ f fp g x.1)).coprod (innerSL ℝ 0)) x :=
    ((((hasFDerivAt_f_sq_root (hf 0)).add (hasFDerivAt_f_sq_root (hf 1))).add
      (hasFDerivAt_f_sq_root (hf 2))).const_mul g).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [a2Q2GradQ_def, Fin.sum_univ_three]; ring)
  refine ((hp.add hsum).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (a2Q2_def f g))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.coprod_apply, coe_innerSL_apply, inner_zero_left]
  ring

/-- Hamiltonian vector field of `a2Q2 f g` under `TauCeti.stdSymplecticForm` (`Calogero.tex:104`).
-/
theorem hamiltonianVectorField_a2Q2 {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      (a2Q2 f g) x = (x.2, -a2Q2GradQ f fp g x.1) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_a2Q2 g hf)

/-- Fréchet derivative of `a2Q3 f g` when `f` is differentiable at each $A_2$ root inner product.
-/
theorem hasFDerivAt_a2Q3 {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    HasFDerivAt (a2Q3 f g)
      ((innerSL ℝ (a2Q3GradQ f fp g x)).coprod (innerSL ℝ (a2Q3GradP f g x))) x := by
  have hkin : HasFDerivAt (fun y : PhaseSpace 3 ↦ (1 / 3 : ℝ) * (y.2 0 ^ 3 + y.2 1 ^ 3 + y.2 2 ^ 3))
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod
        (innerSL ℝ (WithLp.toLp 2 fun i ↦ x.2 i ^ 2))) x :=
    (((((pProj 0).hasFDerivAt.pow 3).add ((pProj 1).hasFDerivAt.pow 3)).add
      ((pProj 2).hasFDerivAt.pow 3)).const_mul (1 / 3 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp [pProj, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have hterm : ∀ j i₁ i₂ : Fin 3,
      HasFDerivAt (fun y : PhaseSpace 3 ↦ (y.2 i₁ + y.2 i₂) * f ⟪a2Root j, y.1⟫_ℝ ^ 2)
        (((x.2 i₁ + x.2 i₂) • ((innerSL ℝ ((2 * f ⟪a2Root j, x.1⟫_ℝ *
          fp ⟪a2Root j, x.1⟫_ℝ) • a2Root j)).coprod (innerSL ℝ 0))) +
        (f ⟪a2Root j, x.1⟫_ℝ ^ 2) • (pProj i₁ + pProj i₂)) x := fun j i₁ i₂ ↦
    ((ContinuousLinearMap.hasFDerivAt (pProj i₁ + pProj i₂)).mul
      (hasFDerivAt_f_sq_root (hf j)))
  have hpot := (((hterm 0 0 1).add (hterm 1 1 2)).add (hterm 2 0 2)).const_mul g
  refine ((hkin.add hpot).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (a2Q3_def f g))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.coprod_apply, smul_apply, smul_eq_mul, pProj,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply,
    coe_innerSL_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Fin.sum_univ_three, Fin.isValue, a2Q3GradQ_apply, a2Q3GradP_zero, a2Q3GradP_one,
    a2Q3GradP_two, a2PairMom_zero, a2PairMom_one, a2PairMom_two, inner_a2Root_zero,
    inner_a2Root_one, inner_a2Root_two]
  simp only [Fin.isValue, a2Root_zero, a2Root_one, a2Root_two, typeAPosRoot_apply]
  norm_num; ring_nf

/-- Hamiltonian vector field of `a2Q3 f g` under `TauCeti.stdSymplecticForm` (`Calogero.tex:129`).
-/
theorem hamiltonianVectorField_a2Q3 {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      (a2Q3 f g) x = (a2Q3GradP f g x, -a2Q3GradQ f fp g x) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_a2Q3 g hf)

private theorem hasDerivAt_calogero_roots {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 - q 1 ≠ 0) (h1 : q 1 - q 2 ≠ 0) (h2 : q 0 - q 2 ≠ 0) :
    ∀ j : Fin 3, HasDerivAt calogeroF (calogeroFp ⟪a2Root j, q⟫_ℝ) ⟪a2Root j, q⟫_ℝ := by
  intro j; fin_cases j <;> exact hasDerivAt_calogeroF (by simpa using ‹_›)

private theorem calogeroFp_roots_ne_zero {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 - q 1 ≠ 0) (h1 : q 1 - q 2 ≠ 0) (h2 : q 0 - q 2 ≠ 0) :
    ∀ j : Fin 3, calogeroFp ⟪a2Root j, q⟫_ℝ ≠ 0 := by
  intro j; fin_cases j <;> simp [h0, h1, h2]

private theorem hasDerivAt_cm_roots {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 - q 1 ≠ 0) (h1 : q 1 - q 2 ≠ 0) (h2 : q 0 - q 2 ≠ 0) :
    ∀ j : Fin 3, HasDerivAt calogeroMoserF (calogeroMoserFp ⟪a2Root j, q⟫_ℝ) ⟪a2Root j, q⟫_ℝ := by
  intro j; fin_cases j <;> exact hasDerivAt_calogeroMoserF (by simpa using ‹_›)

private theorem cmFp_roots_ne_zero {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 - q 1 ≠ 0) (h1 : q 1 - q 2 ≠ 0) (h2 : q 0 - q 2 ≠ 0) :
    ∀ j : Fin 3, calogeroMoserFp ⟪a2Root j, q⟫_ℝ ≠ 0 := by
  intro j; fin_cases j
  · simp [(Real.cosh_pos _).ne', Real.sinh_ne_zero.mpr h0]
  · simp [(Real.cosh_pos _).ne', Real.sinh_ne_zero.mpr h1]
  · simp [(Real.cosh_pos _).ne', Real.sinh_ne_zero.mpr h2]

private theorem hasDerivAt_suth_roots {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : Real.sin (q 0 - q 1) ≠ 0) (h1 : Real.sin (q 1 - q 2) ≠ 0)
    (h2 : Real.sin (q 0 - q 2) ≠ 0) :
    ∀ j : Fin 3, HasDerivAt sutherlandF (sutherlandFp ⟪a2Root j, q⟫_ℝ) ⟪a2Root j, q⟫_ℝ := by
  intro j; fin_cases j <;> exact hasDerivAt_sutherlandF (by simpa using ‹_›)

/-- Poisson involution `{Q_1, Q_2} = 0` (`Calogero.tex:120`). -/
theorem poissonBracket_a2Q1_a2Q2 {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      a2Q1 (a2Q2 f g) x = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_a2Q1 x) (hasFDerivAt_a2Q2 g hf)]
  simp only [inner_zero_left, zero_sub, neg_eq_zero, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, a2Q2GradQ_apply, a2Root_zero, a2Root_one, a2Root_two,
    typeAPosRoot_apply]
  norm_num; ring

/-- Poisson involution `{Q_1, Q_3} = 0` (`Calogero.tex:120`). -/
theorem poissonBracket_a2Q1_a2Q3 {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      a2Q1 (a2Q3 f g) x = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_a2Q1 x) (hasFDerivAt_a2Q3 g hf)]
  simp only [inner_zero_left, zero_sub, neg_eq_zero, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, a2Q3GradQ_apply, a2Root_zero, a2Root_one, a2Root_two,
    typeAPosRoot_apply]
  norm_num; ring

/-- Exact three-body expansion of the Poisson bracket `{Q_2, Q_3}`. -/
theorem poissonBracket_a2Q2_a2Q3_eq {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 f g) (a2Q3 f g) x =
      2 * g ^ 2 *
        (f ⟪a2Root 0, x.1⟫_ℝ * fp ⟪a2Root 0, x.1⟫_ℝ *
            (f ⟪a2Root 2, x.1⟫_ℝ ^ 2 - f ⟪a2Root 1, x.1⟫_ℝ ^ 2) +
          f ⟪a2Root 1, x.1⟫_ℝ * fp ⟪a2Root 1, x.1⟫_ℝ *
            (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 - f ⟪a2Root 2, x.1⟫_ℝ ^ 2) +
          f ⟪a2Root 2, x.1⟫_ℝ * fp ⟪a2Root 2, x.1⟫_ℝ *
            (f ⟪a2Root 0, x.1⟫_ℝ ^ 2 - f ⟪a2Root 1, x.1⟫_ℝ ^ 2)) := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_a2Q2 g hf) (hasFDerivAt_a2Q3 g hf)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Fin.sum_univ_three, Fin.isValue, a2Q2GradQ_apply, a2Q3GradQ_apply, a2Q3GradP_zero,
    a2Q3GradP_one, a2Q3GradP_two, a2PairMom_zero, a2PairMom_one, a2PairMom_two, inner_a2Root_zero,
    inner_a2Root_one, inner_a2Root_two]
  simp only [Fin.isValue, a2Root_zero, a2Root_one, a2Root_two, typeAPosRoot_apply]
  norm_num; ring_nf

/-- The three-body identity needed for `{Q_2, Q_3} = 0` follows from `IsCalogeroFactorization`
when the three potential values are pairwise distinct. -/
theorem threeBodyIdentity_of_isCalogeroFactorization {f fp V : ℝ → ℝ} {D : Set ℝ}
    (hcal : IsCalogeroFactorization f fp V D) (hodd : Function.Odd f)
    (heven : ∀ u ∈ D, fp (-u) = fp u) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (hxy : x + y ∈ D)
    (hV12 : V x ≠ V y) (hV13 : V (x + y) ≠ V x) (hV23 : V (x + y) ≠ V y) :
    f x * fp x * (f (x + y) ^ 2 - f y ^ 2) +
      f y * fp y * (f x ^ 2 - f (x + y) ^ 2) +
      f (x + y) * fp (x + y) * (f x ^ 2 - f y ^ 2) = 0 := by
  rcases (isCalogeroFactorization_iff f fp V D).mp hcal with ⟨hV, hadd⟩
  have hsq : ∀ u ∈ D, V u = f u ^ 2 ∧ V (-u) = V u := fun u hu ↦ by
    have hu1 := (hV u hu).2
    have hu2 := (hV (-u) (hV u hu).1).2
    rw [hodd u] at hu1
    rw [neg_neg, hodd u] at hu2
    exact ⟨by linarith [hu1], by linarith⟩
  have h1 : f (x + y) * (V x - V y) = f x * fp y - fp x * f y := by
    rw [hadd x hx y hy hxy hV12]; field_simp [sub_ne_zero.mpr hV12]
  have h2 : f x * (V (x + y) - V y) = f (x + y) * fp y + fp (x + y) * f y := by
    have h := hadd (x + y) hxy (-y) (hV y hy).1 (by simpa using hx)
      (by rw [(hsq y hy).2]; exact hV23)
    rw [add_neg_cancel_right, (hsq y hy).2, heven y hy, hodd y] at h
    rw [h]; field_simp [sub_ne_zero.mpr hV23]; ring
  have h3 : f y * (V (x + y) - V x) = f (x + y) * fp x + fp (x + y) * f x := by
    have h := hadd (x + y) hxy (-x) (hV x hx).1 (by simpa [add_comm] using hy)
      (by rw [(hsq x hx).2]; exact hV13)
    rw [add_neg_cancel_comm, (hsq x hx).2, heven x hx, hodd x] at h
    rw [h]; field_simp [sub_ne_zero.mpr hV13]; ring
  rw [← (hsq x hx).1, ← (hsq y hy).1, ← (hsq (x + y) hxy).1]
  linear_combination fp x * h2 - fp y * h3 + fp (x + y) * h1

/-- Rational Calogero three-body identity on `x ≠ 0, y ≠ 0, x + y ≠ 0`. -/
theorem threeBodyIdentity_calogero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    calogeroF x * calogeroFp x * (calogeroF (x + y) ^ 2 - calogeroF y ^ 2) +
      calogeroF y * calogeroFp y * (calogeroF x ^ 2 - calogeroF (x + y) ^ 2) +
      calogeroF (x + y) * calogeroFp (x + y) * (calogeroF x ^ 2 - calogeroF y ^ 2) = 0 := by
  simp only [calogeroF_apply, calogeroFp_apply]; field_simp [hx, hy, hxy]; ring

/-- Hyperbolic Calogero–Moser three-body identity on `x ≠ 0, y ≠ 0, x + y ≠ 0`. -/
theorem threeBodyIdentity_calogeroMoser {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    calogeroMoserF x * calogeroMoserFp x *
        (calogeroMoserF (x + y) ^ 2 - calogeroMoserF y ^ 2) +
      calogeroMoserF y * calogeroMoserFp y *
        (calogeroMoserF x ^ 2 - calogeroMoserF (x + y) ^ 2) +
      calogeroMoserF (x + y) * calogeroMoserFp (x + y) *
        (calogeroMoserF x ^ 2 - calogeroMoserF y ^ 2) = 0 := by
  simp only [calogeroMoserF_apply, calogeroMoserFp_apply]
  field_simp [Real.sinh_ne_zero.mpr hx, Real.sinh_ne_zero.mpr hy, Real.sinh_ne_zero.mpr hxy]
  rw [Real.sinh_add, Real.cosh_add]
  have hc3 : ∀ t : ℝ, Real.cosh t ^ 3 = Real.cosh t * (Real.sinh t ^ 2 + 1) := fun t ↦ by
    rw [pow_succ, Real.cosh_sq]; ring
  have hc4 : ∀ t : ℝ, Real.cosh t ^ 4 = (Real.sinh t ^ 2 + 1) ^ 2 := fun t ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.cosh_sq]
  ring_nf; rw [hc4 x, hc4 y, hc3 x, hc3 y, Real.cosh_sq x, Real.cosh_sq y]; ring

/-- Trigonometric Sutherland three-body identity on `sin x ≠ 0, sin y ≠ 0, sin (x + y) ≠ 0`. -/
theorem threeBodyIdentity_sutherland {x y : ℝ} (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0)
    (hxy : Real.sin (x + y) ≠ 0) :
    sutherlandF x * sutherlandFp x * (sutherlandF (x + y) ^ 2 - sutherlandF y ^ 2) +
      sutherlandF y * sutherlandFp y * (sutherlandF x ^ 2 - sutherlandF (x + y) ^ 2) +
      sutherlandF (x + y) * sutherlandFp (x + y) * (sutherlandF x ^ 2 - sutherlandF y ^ 2) = 0 := by
  simp only [sutherlandF_apply, sutherlandFp_apply]
  field_simp [hx, hy, hxy]; rw [Real.sin_add, Real.cos_add]
  have hs3 : ∀ t : ℝ, Real.cos t ^ 3 = Real.cos t * (1 - Real.sin t ^ 2) := fun t ↦ by
    rw [pow_succ, Real.cos_sq']; ring
  have hs4 : ∀ t : ℝ, Real.cos t ^ 4 = (1 - Real.sin t ^ 2) ^ 2 := fun t ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.cos_sq']
  ring_nf; rw [hs4 x, hs4 y, hs3 x, hs3 y, Real.cos_sq' x, Real.cos_sq' y]; ring

/-- Poisson involution `{Q_2, Q_3} = 0` from `IsCalogeroFactorization` (`Calogero.tex:120`). -/
theorem poissonBracket_a2Q2_a2Q3_of_isCalogeroFactorization {f fp V : ℝ → ℝ} {D : Set ℝ}
    (hcal : IsCalogeroFactorization f fp V D) (hodd : Function.Odd f)
    (heven : ∀ u ∈ D, fp (-u) = fp u) (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ)
    (h0 : ⟪a2Root 0, x.1⟫_ℝ ∈ D) (h1 : ⟪a2Root 1, x.1⟫_ℝ ∈ D) (h2 : ⟪a2Root 2, x.1⟫_ℝ ∈ D)
    (hV01 : V ⟪a2Root 0, x.1⟫_ℝ ≠ V ⟪a2Root 1, x.1⟫_ℝ)
    (hV02 : V ⟪a2Root 2, x.1⟫_ℝ ≠ V ⟪a2Root 0, x.1⟫_ℝ)
    (hV12 : V ⟪a2Root 2, x.1⟫_ℝ ≠ V ⟪a2Root 1, x.1⟫_ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 f g) (a2Q3 f g) x = 0 := by
  rw [poissonBracket_a2Q2_a2Q3_eq g hf]
  have hadd : ⟪a2Root 2, x.1⟫_ℝ = ⟪a2Root 0, x.1⟫_ℝ + ⟪a2Root 1, x.1⟫_ℝ := by
    rw [a2Root_two_eq_add, inner_add_left]
  rw [hadd] at h2 hV02 hV12 ⊢
  rw [threeBodyIdentity_of_isCalogeroFactorization hcal hodd heven h0 h1 h2 hV01 hV02 hV12,
    mul_zero]

/-- Poisson involution `{Q_2, Q_3} = 0` for the rational Calogero model. -/
theorem poissonBracket_a2Q2_a2Q3_calogero (g : ℝ) {x : PhaseSpace 3}
    (h0 : x.1 0 - x.1 1 ≠ 0) (h1 : x.1 1 - x.1 2 ≠ 0) (h2 : x.1 0 - x.1 2 ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 calogeroF g) (a2Q3 calogeroF g) x = 0 := by
  rw [poissonBracket_a2Q2_a2Q3_eq g (hasDerivAt_calogero_roots h0 h1 h2)]
  have hadd : ⟪a2Root 2, x.1⟫_ℝ = ⟪a2Root 0, x.1⟫_ℝ + ⟪a2Root 1, x.1⟫_ℝ := by
    rw [a2Root_two_eq_add, inner_add_left]
  rw [hadd, threeBodyIdentity_calogero (by simpa using h0) (by simpa using h1)
    (by simpa [← hadd] using h2), mul_zero]

/-- Poisson involution `{Q_2, Q_3} = 0` for the hyperbolic Calogero–Moser model. -/
theorem poissonBracket_a2Q2_a2Q3_calogeroMoser (g : ℝ) {x : PhaseSpace 3}
    (h0 : x.1 0 - x.1 1 ≠ 0) (h1 : x.1 1 - x.1 2 ≠ 0) (h2 : x.1 0 - x.1 2 ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 calogeroMoserF g) (a2Q3 calogeroMoserF g) x = 0 := by
  rw [poissonBracket_a2Q2_a2Q3_eq g (hasDerivAt_cm_roots h0 h1 h2)]
  have hadd : ⟪a2Root 2, x.1⟫_ℝ = ⟪a2Root 0, x.1⟫_ℝ + ⟪a2Root 1, x.1⟫_ℝ := by
    rw [a2Root_two_eq_add, inner_add_left]
  rw [hadd, threeBodyIdentity_calogeroMoser (by simpa using h0) (by simpa using h1)
    (by simpa [← hadd] using h2), mul_zero]

/-- Poisson involution `{Q_2, Q_3} = 0` for the trigonometric Sutherland model. -/
theorem poissonBracket_a2Q2_a2Q3_sutherland (g : ℝ) {x : PhaseSpace 3}
    (h0 : Real.sin (x.1 0 - x.1 1) ≠ 0) (h1 : Real.sin (x.1 1 - x.1 2) ≠ 0)
    (h2 : Real.sin (x.1 0 - x.1 2) ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 sutherlandF g) (a2Q3 sutherlandF g) x = 0 := by
  rw [poissonBracket_a2Q2_a2Q3_eq g (hasDerivAt_suth_roots h0 h1 h2)]
  have hadd : ⟪a2Root 2, x.1⟫_ℝ = ⟪a2Root 0, x.1⟫_ℝ + ⟪a2Root 1, x.1⟫_ℝ := by
    rw [a2Root_two_eq_add, inner_add_left]
  rw [hadd, threeBodyIdentity_sutherland (by simpa using h0) (by simpa using h1)
    (by simpa [← hadd] using h2), mul_zero]

/-- Shift invariance of `anLaxMatrix` under uniform position translations `q ↦ q + t • 1`. -/
theorem anLaxMatrix_add_shift_pos {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    anLaxMatrix f g (q + t • WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) p = anLaxMatrix f g q p := by
  ext i j; rw [anLaxMatrix_def, anLaxMatrix_def]
  simp only [Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
    add_sub_add_right_eq_sub]

/-- Momentum translation `p ↦ p + t • 1` shifts `anLaxMatrix` by `(t : ℂ) • 1`. -/
theorem anLaxMatrix_add_shift_mom {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    anLaxMatrix f g q (p + t • WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) =
      anLaxMatrix f g q p + (t : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  ext i j; rw [anLaxMatrix_def, anLaxMatrix_def]
  by_cases hij : i = j
  · subst hij; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [hij]

/-- Center-of-mass Poisson bracket with `Q_1`: `{χ, Q_1} = n + 1`. -/
theorem poissonBracket_comCoord_anCharge_one {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    (x : PhaseSpace (n + 1)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (n + 1)))).poissonBracket
      comCoord (anCharge f g 1) x = (n + 1 : ℝ) := by
  have hq1 : HasFDerivAt (anCharge f g 1)
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin (n + 1)))).coprod
        (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))))) x := by
    have hfn : anCharge f g 1 =
        ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin (n + 1)))).coprod
          (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))))) := by
      ext y; rw [anCharge_one_eq_sum]; simp [PiLp.inner_apply]
    rw [hfn]; exact ContinuousLinearMap.hasFDerivAt _
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_comCoord x) hq1,
    inner_zero_left, sub_zero, PiLp.inner_apply]
  simp

private theorem differentiableAt_anLaxMatrix_entry {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    {x : PhaseSpace (n + 1)}
    (hf : ∀ i j : Fin (n + 1), i < j → DifferentiableAt ℝ f (x.1 i - x.1 j))
    (i j : Fin (n + 1)) :
    DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦ anLaxMatrix f g y.1 y.2 i j) x := by
  let qProj : Fin (n + 1) → PhaseSpace (n + 1) →L[ℝ] ℝ := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.fst ℝ _ _)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [show (fun y : PhaseSpace (n + 1) ↦ anLaxMatrix f g y.1 y.2 i j) =
        fun y ↦ Complex.I * (Real.sqrt g : ℂ) * (f (y.1 i - y.1 j) : ℂ) from
        funext fun y ↦ anLaxMatrix_lt f g y.1 y.2 hlt]
    exact (Complex.ofRealCLM.differentiableAt.comp x
      ((hf i j hlt).comp x (qProj i - qProj j).differentiableAt)).const_mul _
  · rw [show (fun y : PhaseSpace (n + 1) ↦ anLaxMatrix f g y.1 y.2 i i) =
        fun y ↦ (y.2 i : ℂ) from funext fun y ↦ anLaxMatrix_diag f g y.1 y.2 i]
    let pProjN : PhaseSpace (n + 1) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)
    exact Complex.ofRealCLM.differentiableAt.comp x pProjN.differentiableAt
  · rw [show (fun y : PhaseSpace (n + 1) ↦ anLaxMatrix f g y.1 y.2 i j) =
        fun y ↦ -Complex.I * (Real.sqrt g : ℂ) * (f (y.1 j - y.1 i) : ℂ) from
        funext fun y ↦ anLaxMatrix_gt f g y.1 y.2 hgt]
    exact (Complex.ofRealCLM.differentiableAt.comp x
      ((hf j i hgt).comp x (qProj j - qProj i).differentiableAt)).const_mul _

private theorem differentiableAt_anLaxMatrix_pow_entry {n : ℕ} (f : ℝ → ℝ) (g : ℝ)
    {x : PhaseSpace (n + 1)}
    (hf : ∀ i j : Fin (n + 1), i < j → DifferentiableAt ℝ f (x.1 i - x.1 j))
    (k : ℕ) (i j : Fin (n + 1)) :
    DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦ (anLaxMatrix f g y.1 y.2 ^ k) i j) x := by
  induction k generalizing i j with
  | zero => simp only [pow_zero]; exact differentiableAt_const _
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ ↦
      (ih i l).mul (differentiableAt_anLaxMatrix_entry f g hf l j)

/-- General center-of-mass Poisson bracket for the $A_n$-CMS hierarchy (`Calogero.tex:124`):
for every `n : ℕ`, every `m ≥ 1`, and any `f` differentiable at the pairwise differences
`x.1 i - x.1 j`, $\{\chi, Q_{m+1}\} = m Q_m$. -/
theorem poissonBracket_comCoord_anCharge {n m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (g : ℝ)
    {x : PhaseSpace (n + 1)}
    (hf : ∀ i j : Fin (n + 1), i < j → DifferentiableAt ℝ f (x.1 i - x.1 j)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (n + 1)))).poissonBracket
      comCoord (anCharge f g (m + 1)) x = (m : ℝ) * anCharge f g m x := by
  have htr : DifferentiableAt ℝ
      (fun y : PhaseSpace (n + 1) ↦ ((anLaxMatrix f g y.1 y.2 ^ (m + 1)).trace).re) x :=
    Complex.reCLM.differentiableAt.comp x (by
      simpa only [Matrix.trace, Matrix.diag_apply] using DifferentiableAt.fun_sum fun i _ ↦
        differentiableAt_anLaxMatrix_pow_entry f g hf (m + 1) i i)
  have hdiff : DifferentiableAt ℝ (anCharge f g (m + 1)) x := by
    rw [show anCharge f g (m + 1) = fun y : PhaseSpace (n + 1) ↦
        (1 / ((m + 1 : ℕ) : ℝ)) * ((anLaxMatrix f g y.1 y.2 ^ (m + 1)).trace).re from
        funext (anCharge_succ f g m)]
    exact htr.const_mul _
  let L := fderiv ℝ (anCharge f g (m + 1)) x
  let c := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm
    (L.comp (ContinuousLinearMap.inl ℝ _ _))
  let d := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm
    (L.comp (ContinuousLinearMap.inr ℝ _ _))
  have hfd : HasFDerivAt (anCharge f g (m + 1)) ((innerSL ℝ c).coprod (innerSL ℝ d)) x := by
    have hL : ((innerSL ℝ c).coprod (innerSL ℝ d)) = L := ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.coprod_apply, coe_innerSL_apply, c, d,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [← L.map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact hL ▸ hdiff.hasFDerivAt
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_comCoord x) hfd,
    inner_zero_left, sub_zero]
  let ones : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hgamma1 : HasDerivAt (fun _ : ℝ ↦ x.1) (0 : EuclideanSpace ℝ (Fin (n + 1))) (0 : ℝ) :=
    hasDerivAt_const (0 : ℝ) x.1
  have hgamma2 : HasDerivAt (fun t : ℝ ↦ x.2 + t • ones) ones (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • ones) ((1 : ℝ) • ones) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const ones
    convert h1.const_add x.2 using 1; rw [one_smul]
  have hgamma : HasDerivAt (fun t : ℝ ↦ (x.1, x.2 + t • ones)) (0, ones) 0 :=
    hgamma1.prodMk hgamma2
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ anCharge f g (m + 1) (x.1, x.2 + t • ones))
      ⟪ones, d⟫_ℝ 0 := by
    have hfd0 : HasFDerivAt (anCharge f g (m + 1)) ((innerSL ℝ c).coprod (innerSL ℝ d))
        (x.1, x.2 + (0 : ℝ) • ones) := by simpa only [zero_smul, add_zero] using hfd
    simpa [Function.comp_def, real_inner_comm] using hfd0.comp_hasDerivAt 0 hgamma
  let L0 := anLaxMatrix f g x.1 x.2
  have hmat : Matrix.HasEntryDerivAt
      (fun t : ℝ ↦ L0 + (t : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 0 := by
    rw [Matrix.hasEntryDerivAt_iff]; intro i j
    have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j)).const_add (L0 i j)
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h1
  have hderivmat :
      (∑ j ∈ Finset.range (m + 1),
        (L0 + (0 : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ^ j *
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
          (L0 + (0 : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ^ (m + 1 - 1 - j)) =
      ((m + 1 : ℕ) : ℂ) • L0 ^ m := by
    simp only [zero_smul, add_zero, Matrix.mul_one, Nat.add_sub_cancel]
    have hsum : ∑ j ∈ Finset.range (m + 1), L0 ^ j * L0 ^ (m - j) =
        ∑ _j ∈ Finset.range (m + 1), L0 ^ m := Finset.sum_congr rfl fun j hj ↦ by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [hsum, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have htrd : HasDerivAt
      (fun t : ℝ ↦ ((L0 + (t : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ^
        (m + 1)).trace) (((m + 1 : ℕ) : ℂ) * (L0 ^ m).trace) 0 := by
    simpa [Matrix.trace_smul, smul_eq_mul] using ((hmat.pow (m + 1)).congr_deriv hderivmat).trace
  have hred : HasDerivAt
      (fun t : ℝ ↦ (((L0 + (t : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ^
        (m + 1)).trace).re) (((m + 1 : ℕ) : ℝ) * ((L0 ^ m).trace).re) 0 := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 htrd
  have hchargd : HasDerivAt (fun t : ℝ ↦ anCharge f g (m + 1) (x.1, x.2 + t • ones))
      ((L0 ^ m).trace).re 0 := by
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [show (fun t : ℝ ↦ anCharge f g (m + 1) (x.1, x.2 + t • ones)) = fun t : ℝ ↦
        (1 / ((m + 1 : ℕ) : ℝ)) *
          (((L0 + (t : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ^ (m + 1)).trace).re from
        funext fun t ↦ by rw [anCharge_succ, anLaxMatrix_add_shift_mom]]
    exact (hred.const_mul (1 / ((m + 1 : ℕ) : ℝ))).congr_deriv (by field_simp [hm0])
  rw [hderiv1.unique hchargd]
  rcases m with _ | k
  · omega
  · rw [anCharge_succ]
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk0]; rfl

/-- Center-of-mass Poisson bracket `{χ, a2Q2} = a2Q1` on `PhaseSpace 3`. -/
theorem poissonBracket_comCoord_a2Q2 {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      comCoord (a2Q2 f g) x = a2Q1 x := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_comCoord x) (hasFDerivAt_a2Q2 g hf)]
  simp [PiLp.inner_apply, Fin.sum_univ_three, a2Q1_def]

/-- Center-of-mass Poisson bracket `{χ, a2Q3} = 2 * a2Q2` on `PhaseSpace 3`. -/
theorem poissonBracket_comCoord_a2Q3 {f fp : ℝ → ℝ} (g : ℝ) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      comCoord (a2Q3 f g) x = 2 * a2Q2 f g x := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_comCoord x) (hasFDerivAt_a2Q3 g hf)]
  simp only [inner_zero_left, sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, mul_one, a2Q3GradP_zero, a2Q3GradP_one, a2Q3GradP_two, a2Q2_def]
  ring

/-! ### $Q_2$-Flow and Repaired $Q_3$-Flow Lax Pair Equivalences (`Calogero.tex:84–105, 132–156`) -/

/-- Hamilton's equations for the $A_2$ $Q_2$-flow (`Calogero.tex:104`). -/
def A2Q2FlowODE (f fp : ℝ → ℝ) (g : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  HasDerivAt q (p t) t ∧
    ∀ i : Fin 3, HasDerivAt (fun s ↦ p s i)
      (-2 * g * ∑ j : Fin 3, a2Root j i * f ⟪a2Root j, q t⟫_ℝ * fp ⟪a2Root j, q t⟫_ℝ) t

/-- Relative-coordinate and momentum equations for the $A_2$ $Q_2$-flow (`Calogero.tex:104`). -/
def A2Q2RelFlowODE (f fp : ℝ → ℝ) (g : ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  (∀ j : Fin 3, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) ⟪a2Root j, p t⟫_ℝ t) ∧
    (∀ i : Fin 3, HasDerivAt (fun s ↦ p s i)
      (-2 * g * ∑ j : Fin 3, a2Root j i * f ⟪a2Root j, q t⟫_ℝ * fp ⟪a2Root j, q t⟫_ℝ) t)

/-- `A2Q2FlowODE` is equivalent to `(q', p') = hamiltonianVectorField (a2Q2 f g) (q t, p t)`. -/
theorem a2Q2FlowODE_iff_hamiltonianVectorField {f fp : ℝ → ℝ} (g : ℝ)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ) :
    A2Q2FlowODE f fp g q p t ↔
      HasDerivAt (fun s ↦ (q s, p s))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
          (a2Q2 f g) (q t, p t)) t := by
  rw [hamiltonianVectorField_a2Q2 g hf, A2Q2FlowODE, hasDerivAt_prod_iff]
  simp_rw [hasDerivAt_euclideanSpace_iff]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have hneg : (-a2Q2GradQ f fp g (q t, p t).1) i =
      -2 * g * ∑ j : Fin 3, a2Root j i * f ⟪a2Root j, q t⟫_ℝ * fp ⟪a2Root j, q t⟫_ℝ := by
    simp only [PiLp.neg_apply, a2Q2GradQ_apply]; ring
  rw [hneg]

/-- The $Q_2$-flow compatibility identity for `[a2LaxL, a2LaxM2]`, equivalent to vanishing of the
`(0, 2)` off-diagonal momentum-independent error term (`Calogero.tex:92–100`). -/
def a2M2Compat (f fp : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  let a1 := f ⟪a2Root 0, q⟫_ℝ; let a2 := f ⟪a2Root 1, q⟫_ℝ; let a3 := f ⟪a2Root 2, q⟫_ℝ
  let ap1 := fp ⟪a2Root 0, q⟫_ℝ; let ap2 := fp ⟪a2Root 1, q⟫_ℝ; let ap3 := fp ⟪a2Root 2, q⟫_ℝ
  a3 * (a3 * ap1 + a1 * ap3) / a2 - a3 * (a3 * ap2 + a2 * ap3) / a1 + a1 * ap2 - a2 * ap1 = 0

/-- `a2M2Compat` holds whenever `(f, fp, V)` satisfies `IsCalogeroFactorization` and `f` is odd
(with `fp` even) and the root values and differences are nonvanishing. -/
theorem a2M2Compat_of_isCalogeroFactorization {f fp V : ℝ → ℝ} {D : Set ℝ}
    (hcal : IsCalogeroFactorization f fp V D) (hodd : Function.Odd f)
    (heven : ∀ u ∈ D, fp (-u) = fp u) {q : EuclideanSpace ℝ (Fin 3)}
    (h0D : ⟪a2Root 0, q⟫_ℝ ∈ D) (h1D : ⟪a2Root 1, q⟫_ℝ ∈ D) (h2D : ⟪a2Root 2, q⟫_ℝ ∈ D)
    (ha1 : f ⟪a2Root 0, q⟫_ℝ ≠ 0) (ha2 : f ⟪a2Root 1, q⟫_ℝ ≠ 0)
    (hV01 : V ⟪a2Root 0, q⟫_ℝ ≠ V ⟪a2Root 1, q⟫_ℝ)
    (hV02 : V ⟪a2Root 2, q⟫_ℝ ≠ V ⟪a2Root 0, q⟫_ℝ)
    (hV12 : V ⟪a2Root 2, q⟫_ℝ ≠ V ⟪a2Root 1, q⟫_ℝ) :
    a2M2Compat f fp q := by
  have hadd : ⟪a2Root 2, q⟫_ℝ = ⟪a2Root 0, q⟫_ℝ + ⟪a2Root 1, q⟫_ℝ := by
    rw [a2Root_two_eq_add, inner_add_left]
  rw [hadd] at h2D hV02 hV12
  have h3b := threeBodyIdentity_of_isCalogeroFactorization hcal hodd heven
    h0D h1D h2D hV01 hV02 hV12
  dsimp only [a2M2Compat]; rw [hadd]; field_simp [ha1, ha2]; linear_combination h3b

theorem a2M2Compat_calogero {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 - q 1 ≠ 0) (h1 : q 1 - q 2 ≠ 0) (h2 : q 0 - q 2 ≠ 0) :
    a2M2Compat calogeroF calogeroFp q := by
  simp only [a2M2Compat, inner_a2Root_zero, inner_a2Root_one, inner_a2Root_two,
    calogeroF_apply, calogeroFp_apply]
  field_simp [h0, h1, h2]; ring

theorem a2M2Compat_calogeroMoser {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 - q 1 ≠ 0) (h1 : q 1 - q 2 ≠ 0) (h2 : q 0 - q 2 ≠ 0) :
    a2M2Compat calogeroMoserF calogeroMoserFp q := by
  have hadd : (q 0 - q 1) + (q 1 - q 2) = q 0 - q 2 := by ring
  have h3b := threeBodyIdentity_calogeroMoser h0 h1 (by simpa [hadd] using h2)
  rw [hadd] at h3b
  simp only [a2M2Compat, inner_a2Root_zero, inner_a2Root_one, inner_a2Root_two]
  have hf0 : calogeroMoserF (q 0 - q 1) ≠ 0 := by simp [Real.sinh_ne_zero.mpr h0]
  have hf1 : calogeroMoserF (q 1 - q 2) ≠ 0 := by simp [Real.sinh_ne_zero.mpr h1]
  field_simp [hf0, hf1]; linear_combination h3b

theorem a2M2Compat_sutherland {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : Real.sin (q 0 - q 1) ≠ 0) (h1 : Real.sin (q 1 - q 2) ≠ 0)
    (h2 : Real.sin (q 0 - q 2) ≠ 0) :
    a2M2Compat sutherlandF sutherlandFp q := by
  have hadd : (q 0 - q 1) + (q 1 - q 2) = q 0 - q 2 := by ring
  have h3b := threeBodyIdentity_sutherland h0 h1 (by simpa [hadd] using h2)
  rw [hadd] at h3b
  simp only [a2M2Compat, inner_a2Root_zero, inner_a2Root_one, inner_a2Root_two]
  have hf0 : sutherlandF (q 0 - q 1) ≠ 0 := by simp [h0]
  have hf1 : sutherlandF (q 1 - q 2) ≠ 0 := by simp [h1]
  field_simp [hf0, hf1]; linear_combination h3b

private noncomputable def laxMat33 (s a1 a2 a3 p0 p1 p2 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let sg : ℂ := Complex.I * (s : ℂ)
  Matrix.of fun r c : Fin 3 ↦ match r, c with
    | 0, 0 => (p0 : ℂ) | 0, 1 => sg * (a1 : ℂ) | 0, 2 => sg * (a3 : ℂ)
    | 1, 0 => -(sg * (a1 : ℂ)) | 1, 1 => (p1 : ℂ) | 1, 2 => sg * (a2 : ℂ)
    | 2, 0 => -(sg * (a3 : ℂ)) | 2, 1 => -(sg * (a2 : ℂ)) | 2, 2 => (p2 : ℂ)

private noncomputable def m2Mat33 (s ap1 ap2 ap3 d0 d2 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let sg : ℂ := Complex.I * (s : ℂ)
  Matrix.of fun r c : Fin 3 ↦ match r, c with
    | 0, 0 => sg * (d0 : ℂ) | 0, 1 => sg * (ap1 : ℂ) | 0, 2 => sg * (ap3 : ℂ)
    | 1, 0 => sg * (ap1 : ℂ) | 1, 1 => 0 | 1, 2 => sg * (ap2 : ℂ)
    | 2, 0 => sg * (ap3 : ℂ) | 2, 1 => sg * (ap2 : ℂ) | 2, 2 => sg * (d2 : ℂ)

private noncomputable def m3Mat33 (s m0 m1 m2 u01 u02 u12 z01 z02 z12 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let sg : ℂ := Complex.I * (s : ℂ); let Z : ℂ := -sg
  Matrix.of fun r c : Fin 3 ↦ match r, c with
    | 0, 0 => sg * (m0 : ℂ) | 0, 1 => sg * ((u01 : ℂ) - Z * (z01 : ℂ))
    | 0, 2 => sg * ((u02 : ℂ) + Z * (z02 : ℂ)) | 1, 0 => sg * ((u01 : ℂ) + Z * (z01 : ℂ))
    | 1, 1 => sg * (m1 : ℂ) | 1, 2 => sg * ((u12 : ℂ) - Z * (z12 : ℂ))
    | 2, 0 => sg * ((u02 : ℂ) - Z * (z02 : ℂ)) | 2, 1 => sg * ((u12 : ℂ) + Z * (z12 : ℂ))
    | 2, 2 => sg * (m2 : ℂ)

private noncomputable def rhsMat33 (s w0 w1 w2 c01 c02 c12 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let sg : ℂ := Complex.I * (s : ℂ)
  Matrix.of fun r c : Fin 3 ↦ match r, c with
    | 0, 0 => (w0 : ℂ) | 0, 1 => sg * (c01 : ℂ) | 0, 2 => sg * (c02 : ℂ)
    | 1, 0 => -(sg * (c01 : ℂ)) | 1, 1 => (w1 : ℂ) | 1, 2 => sg * (c12 : ℂ)
    | 2, 0 => -(sg * (c02 : ℂ)) | 2, 1 => -(sg * (c12 : ℂ)) | 2, 2 => (w2 : ℂ)

private theorem a2LaxL_eq_laxMat33 (f : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    a2LaxL f g x = laxMat33 (Real.sqrt g) (f (x.1 0 - x.1 1)) (f (x.1 1 - x.1 2))
      (f (x.1 0 - x.1 2)) (x.2 0) (x.2 1) (x.2 2) := by
  ext r c; change anLaxMatrix f g x.1 x.2 r c = _; fin_cases r <;> fin_cases c <;> simp [laxMat33]

private theorem adCommutator_a2LaxL_a2LaxM2 {f fp : ℝ → ℝ} (g : ℝ) (hg : 0 ≤ g)
    (x : PhaseSpace 3) (ha1 : f ⟪a2Root 0, x.1⟫_ℝ ≠ 0) (ha2 : f ⟪a2Root 1, x.1⟫_ℝ ≠ 0)
    (hcompat : a2M2Compat f fp x.1) :
    Matrix.adCommutator (a2LaxL f g x) (a2LaxM2 f fp g x.1) =
      rhsMat33 (Real.sqrt g)
        (-2 * g * ∑ k : Fin 3, a2Root k 0 * f ⟪a2Root k, x.1⟫_ℝ * fp ⟪a2Root k, x.1⟫_ℝ)
        (-2 * g * ∑ k : Fin 3, a2Root k 1 * f ⟪a2Root k, x.1⟫_ℝ * fp ⟪a2Root k, x.1⟫_ℝ)
        (-2 * g * ∑ k : Fin 3, a2Root k 2 * f ⟪a2Root k, x.1⟫_ℝ * fp ⟪a2Root k, x.1⟫_ℝ)
        (fp ⟪a2Root 0, x.1⟫_ℝ * (x.2 0 - x.2 1))
        (fp ⟪a2Root 2, x.1⟫_ℝ * (x.2 0 - x.2 2))
        (fp ⟪a2Root 1, x.1⟫_ℝ * (x.2 1 - x.2 2)) := by
  have ha1' : f (x.1 0 - x.1 1) ≠ 0 := by simpa using ha1
  have ha2' : f (x.1 1 - x.1 2) ≠ 0 := by simpa using ha2
  have hcompatC : f (x.1 0 - x.1 2) * (f (x.1 0 - x.1 2) * fp (x.1 0 - x.1 1) +
      f (x.1 0 - x.1 1) * fp (x.1 0 - x.1 2)) / f (x.1 1 - x.1 2) -
      f (x.1 0 - x.1 2) * (f (x.1 0 - x.1 2) * fp (x.1 1 - x.1 2) +
      f (x.1 1 - x.1 2) * fp (x.1 0 - x.1 2)) / f (x.1 0 - x.1 1) +
      f (x.1 0 - x.1 1) * fp (x.1 1 - x.1 2) -
      f (x.1 1 - x.1 2) * fp (x.1 0 - x.1 1) = 0 := by simpa [a2M2Compat] using hcompat
  have haux : ∀ (s a1 a2 a3 ap1 ap2 ap3 p0 p1 p2 : ℝ), a1 ≠ 0 → a2 ≠ 0 →
      a3 * (a3 * ap1 + a1 * ap3) / a2 - a3 * (a3 * ap2 + a2 * ap3) / a1 +
        a1 * ap2 - a2 * ap1 = 0 →
      Matrix.adCommutator (laxMat33 s a1 a2 a3 p0 p1 p2)
        (m2Mat33 s ap1 ap2 ap3 ((a3 * ap2 + a2 * ap3) / a1) ((a3 * ap1 + a1 * ap3) / a2)) =
      rhsMat33 s (-2 * s ^ 2 * (a1 * ap1 + a3 * ap3)) (-2 * s ^ 2 * (-a1 * ap1 + a2 * ap2))
        (-2 * s ^ 2 * (-a2 * ap2 - a3 * ap3))
        (ap1 * (p0 - p1)) (ap3 * (p0 - p2)) (ap2 * (p1 - p2)) := by
    intro s a1 a2 a3 ap1 ap2 ap3 p0 p1 p2 h1 h2 hc
    field_simp [h1, h2] at hc; rw [mul_zero] at hc
    ext i j
    rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp only [laxMat33, m2Mat33, rhsMat33, Matrix.of_apply] <;>
      apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, one_mul,
        add_zero, zero_add, neg_zero] <;> ring_nf
    all_goals
      field_simp [h1, h2]
      first | linear_combination (-s ^ 2) * hc | linear_combination (s ^ 2) * hc | ring
  have hM : a2LaxM2 f fp g x.1 =
      m2Mat33 (Real.sqrt g) (fp (x.1 0 - x.1 1)) (fp (x.1 1 - x.1 2)) (fp (x.1 0 - x.1 2))
        ((f (x.1 0 - x.1 2) * fp (x.1 1 - x.1 2) +
          f (x.1 1 - x.1 2) * fp (x.1 0 - x.1 2)) / f (x.1 0 - x.1 1))
        ((f (x.1 0 - x.1 2) * fp (x.1 0 - x.1 1) +
          f (x.1 0 - x.1 1) * fp (x.1 0 - x.1 2)) / f (x.1 1 - x.1 2)) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [a2LaxM2_apply, m2Mat33]
  rw [a2LaxL_eq_laxMat33, hM, haux _ _ _ _ _ _ _ _ _ _ ha1' ha2' hcompatC]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rhsMat33, Matrix.of_apply, Fin.sum_univ_three, a2Root_zero, a2Root_one,
      a2Root_two, typeAPosRoot_apply, inner_typeAPosRoot, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      neg_mul, Real.sq_sqrt hg]
  all_goals congr 1; ring

private theorem hasDerivAt_ofReal_iff {u : ℝ → ℝ} {v t : ℝ} :
    HasDerivAt (fun s ↦ (u s : ℂ)) (v : ℂ) t ↔ HasDerivAt u v t :=
  ⟨fun h ↦ by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h,
    fun h ↦ h.ofReal_comp⟩

private theorem hasDerivAt_const_mul_complex_iff {c : ℂ} (hc : c ≠ 0) {u : ℝ → ℝ} {v t : ℝ} :
    HasDerivAt (fun s ↦ c * (u s : ℂ)) (c * (v : ℂ)) t ↔ HasDerivAt u v t := by
  refine ⟨fun h ↦ hasDerivAt_ofReal_iff.mp ?_, fun h ↦ h.ofReal_comp.const_mul c⟩
  refine (h.const_mul c⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    |>.congr_deriv ?_
  · change (u s : ℂ) = c⁻¹ * (c * (u s : ℂ)); rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private theorem isLaxPairAt_of_comm_rhs_mpr {f fp : ℝ → ℝ}
    {M : ℝ → PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℂ} {g : ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (v w : EuclideanSpace ℝ (Fin 3))
    (hcomm : Matrix.adCommutator (a2LaxL f g (q t, p t)) (M g (q t, p t)) =
      rhsMat33 (Real.sqrt g) (w 0) (w 1) (w 2)
        (fp ⟪a2Root 0, q t⟫_ℝ * (v 0 - v 1))
        (fp ⟪a2Root 2, q t⟫_ℝ * (v 0 - v 2))
        (fp ⟪a2Root 1, q t⟫_ℝ * (v 1 - v 2)))
    (hrel : ∀ j : Fin 3, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) ⟪a2Root j, v⟫_ℝ t)
    (hdiag : ∀ i : Fin 3, HasDerivAt (fun s ↦ p s i) (w i) t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) (fun s ↦ M g (q s, p s)) t := by
  have hfnL : (fun s ↦ a2LaxL f g (q s, p s)) = fun s ↦ anLaxMatrix f g (q s) (p s) := rfl
  rw [Matrix.isLaxPairAt_iff, hcomm, hfnL, Matrix.hasEntryDerivAt_iff]
  have hd : ∀ j : Fin 3, HasDerivAt (fun s ↦ f ⟪a2Root j, q s⟫_ℝ)
      (fp ⟪a2Root j, q t⟫_ℝ * ⟪a2Root j, v⟫_ℝ) t := fun j ↦
    ((hf j).comp t (hrel j)).congr_deriv (by ring)
  have h01 : HasDerivAt (fun s ↦ f (q s 0 - q s 1)) (fp ⟪a2Root 0, q t⟫_ℝ * (v 0 - v 1)) t := by
    simpa only [inner_a2Root_zero] using hd 0
  have h12 : HasDerivAt (fun s ↦ f (q s 1 - q s 2)) (fp ⟪a2Root 1, q t⟫_ℝ * (v 1 - v 2)) t := by
    simpa only [inner_a2Root_one] using hd 1
  have h02 : HasDerivAt (fun s ↦ f (q s 0 - q s 2)) (fp ⟪a2Root 2, q t⟫_ℝ * (v 0 - v 2)) t := by
    simpa only [inner_a2Root_two] using hd 2
  intro i j; fin_cases i <;> fin_cases j <;> simp only [rhsMat33, Matrix.of_apply]
  · simpa [anLaxMatrix_diag] using (hdiag 0).ofReal_comp
  · simpa [anLaxMatrix_lt] using h01.ofReal_comp.const_mul (Complex.I * (Real.sqrt g : ℂ))
  · simpa [anLaxMatrix_lt] using h02.ofReal_comp.const_mul (Complex.I * (Real.sqrt g : ℂ))
  · simpa [anLaxMatrix_gt, mul_assoc] using
      h01.ofReal_comp.const_mul (-Complex.I * (Real.sqrt g : ℂ))
  · simpa [anLaxMatrix_diag] using (hdiag 1).ofReal_comp
  · simpa [anLaxMatrix_lt] using h12.ofReal_comp.const_mul (Complex.I * (Real.sqrt g : ℂ))
  · simpa [anLaxMatrix_gt, mul_assoc] using
      h02.ofReal_comp.const_mul (-Complex.I * (Real.sqrt g : ℂ))
  · simpa [anLaxMatrix_gt, mul_assoc] using
      h12.ofReal_comp.const_mul (-Complex.I * (Real.sqrt g : ℂ))
  · simpa [anLaxMatrix_diag] using (hdiag 2).ofReal_comp

private theorem isLaxPairAt_of_comm_rhs {f fp : ℝ → ℝ}
    {M : ℝ → PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℂ} {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (hfp : ∀ j : Fin 3, fp ⟪a2Root j, q t⟫_ℝ ≠ 0)
    (v w : EuclideanSpace ℝ (Fin 3))
    (hcomm : Matrix.adCommutator (a2LaxL f g (q t, p t)) (M g (q t, p t)) =
      rhsMat33 (Real.sqrt g) (w 0) (w 1) (w 2)
        (fp ⟪a2Root 0, q t⟫_ℝ * (v 0 - v 1))
        (fp ⟪a2Root 2, q t⟫_ℝ * (v 0 - v 2))
        (fp ⟪a2Root 1, q t⟫_ℝ * (v 1 - v 2))) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) (fun s ↦ M g (q s, p s)) t ↔
      (∀ j : Fin 3, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) ⟪a2Root j, v⟫_ℝ t) ∧
        (∀ i : Fin 3, HasDerivAt (fun s ↦ p s i) (w i) t) := by
  refine ⟨fun hlax ↦ ?_, fun ⟨hr, hd⟩ ↦ isLaxPairAt_of_comm_rhs_mpr hf v w hcomm hr hd⟩
  rw [Matrix.isLaxPairAt_iff, hcomm, Matrix.hasEntryDerivAt_iff] at hlax
  have hdiag : ∀ i : Fin 3, HasDerivAt (fun s ↦ p s i) (w i) t := fun i ↦ by
    have hi := hlax i i
    fin_cases i <;> exact hasDerivAt_ofReal_iff.mp (by
      change HasDerivAt (fun s ↦ anLaxMatrix f g (q s) (p s) _ _) _ t at hi
      simpa [rhsMat33, anLaxMatrix_diag] using hi)
  have hsg : Complex.I * (Real.sqrt g : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, ne_of_gt (Real.sqrt_pos.mpr hg)]
  refine ⟨fun j ↦ ?_, hdiag⟩
  rcases hq j with ⟨u, hu⟩
  have hfd := ((hf j).comp t hu).congr_deriv (mul_comm _ _)
  have hcomp :
      HasDerivAt (fun s ↦ f ⟪a2Root j, q s⟫_ℝ) (fp ⟪a2Root j, q t⟫_ℝ * ⟪a2Root j, v⟫_ℝ) t := by
    fin_cases j
    · simpa [inner_a2Root_zero] using (hasDerivAt_const_mul_complex_iff hsg).mp (by
        convert hlax 0 1 using 1
        · ext s; exact (anLaxMatrix_lt f g (q s) (p s) (by decide)).symm
        · simp [rhsMat33])
    · simpa [inner_a2Root_one] using (hasDerivAt_const_mul_complex_iff hsg).mp (by
        convert hlax 1 2 using 1
        · ext s; exact (anLaxMatrix_lt f g (q s) (p s) (by decide)).symm
        · simp [rhsMat33])
    · simpa [inner_a2Root_two] using (hasDerivAt_const_mul_complex_iff hsg).mp (by
        convert hlax 0 2 using 1
        · ext s; exact (anLaxMatrix_lt f g (q s) (p s) (by decide)).symm
        · simp [rhsMat33])
  exact (mul_left_cancel₀ (hfp j) (by simpa [mul_comm] using hfd.unique hcomp)) ▸ hu

private theorem hasDerivAt_of_rel_and_com {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hrel : ∀ j : Fin 3, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) ⟪a2Root j, v⟫_ℝ t)
    (hcom : HasDerivAt (fun s ↦ q s 0 + q s 1 + q s 2) (v 0 + v 1 + v 2) t) :
    HasDerivAt q v t := by
  rw [hasDerivAt_euclideanSpace_iff]
  have h01 : HasDerivAt (fun s ↦ q s 0 - q s 1) (v 0 - v 1) t := by
    simpa [inner_a2Root_zero] using hrel 0
  have h12 : HasDerivAt (fun s ↦ q s 1 - q s 2) (v 1 - v 2) t := by
    simpa [inner_a2Root_one] using hrel 1
  intro i; fin_cases i
  · exact ((((hcom.add (h01.const_mul 2)).add h12).const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by simp; ring)
  · exact ((((hcom.sub h01).add h12).const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by simp; ring)
  · exact ((((hcom.sub h01).sub (h12.const_mul 2)).const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by simp; ring)

private theorem a2Q2FlowODE_implies_rel {f fp : ℝ → ℝ} {g : ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : A2Q2FlowODE f fp g q p t) :
    A2Q2RelFlowODE f fp g q p t :=
  ⟨fun j ↦ (innerSL ℝ (a2Root j)).hasFDerivAt.comp_hasDerivAt t h.1, h.2⟩

private theorem a2Q2FlowODE_of_rel_and_com {f fp : ℝ → ℝ} {g : ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hrel : A2Q2RelFlowODE f fp g q p t)
    (hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (a2Q1 (q t, p t)) t) :
    A2Q2FlowODE f fp g q p t :=
  ⟨hasDerivAt_of_rel_and_com hrel.1
    (by simpa [comCoord_def, Fin.sum_univ_three, a2Q1_def, add_assoc] using hcom), hrel.2⟩

/-- Unconditional $Q_2$-flow Lax pair implication (`Calogero.tex:84–105`): any `A2Q2RelFlowODE`
(and hence any `A2Q2FlowODE`) solution with `0 ≤ g` and `a2M2Compat` solves the Lax equation
`(a2LaxL, a2LaxM2)`. -/
theorem isLaxPairAt_a2LaxM2_of_relFlow {f fp : ℝ → ℝ} {g : ℝ} (hg : 0 ≤ g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (ha1 : f ⟪a2Root 0, q t⟫_ℝ ≠ 0) (ha2 : f ⟪a2Root 1, q t⟫_ℝ ≠ 0)
    (hcompat : a2M2Compat f fp (q t)) (hflow : A2Q2RelFlowODE f fp g q p t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) (fun s ↦ a2LaxM2 f fp g (q s)) t :=
  isLaxPairAt_of_comm_rhs_mpr (M := fun g x ↦ a2LaxM2 f fp g x.1) hf (p t)
    (WithLp.toLp 2 fun i ↦
      -2 * g * ∑ j : Fin 3, a2Root j i * f ⟪a2Root j, q t⟫_ℝ * fp ⟪a2Root j, q t⟫_ℝ)
    (by simpa using adCommutator_a2LaxL_a2LaxM2 g hg (q t, p t) ha1 ha2 hcompat)
    hflow.1 (fun i ↦ by simpa using hflow.2 i)

/-- Any `A2Q2FlowODE` solution with `0 ≤ g` and `a2M2Compat` solves the Lax equation
`(a2LaxL, a2LaxM2)`. -/
theorem isLaxPairAt_a2LaxM2_of_flow {f fp : ℝ → ℝ} {g : ℝ} (hg : 0 ≤ g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (ha1 : f ⟪a2Root 0, q t⟫_ℝ ≠ 0) (ha2 : f ⟪a2Root 1, q t⟫_ℝ ≠ 0)
    (hcompat : a2M2Compat f fp (q t)) (hflow : A2Q2FlowODE f fp g q p t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) (fun s ↦ a2LaxM2 f fp g (q s)) t :=
  isLaxPairAt_a2LaxM2_of_relFlow hg hf ha1 ha2 hcompat (a2Q2FlowODE_implies_rel hflow)

/-- Lax pair equivalence on relative coordinates (`Calogero.tex:84–105`): when `0 < g`, `f'`
is nonzero at each positive root, and `a2M2Compat` holds, `(a2LaxL, a2LaxM2)` is a Lax pair
at `t` iff `A2Q2RelFlowODE` holds at `t`. -/
theorem isLaxPairAt_a2LaxM2_iff_relFlow {f fp : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (ha1 : f ⟪a2Root 0, q t⟫_ℝ ≠ 0) (ha2 : f ⟪a2Root 1, q t⟫_ℝ ≠ 0)
    (hfp : ∀ j : Fin 3, fp ⟪a2Root j, q t⟫_ℝ ≠ 0)
    (hcompat : a2M2Compat f fp (q t)) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) (fun s ↦ a2LaxM2 f fp g (q s)) t ↔
      A2Q2RelFlowODE f fp g q p t := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦
    -2 * g * ∑ j : Fin 3, a2Root j i * f ⟪a2Root j, q t⟫_ℝ * fp ⟪a2Root j, q t⟫_ℝ
  have heqv := isLaxPairAt_of_comm_rhs (M := fun g x ↦ a2LaxM2 f fp g x.1) hg hq hf hfp
    (p t) w (adCommutator_a2LaxL_a2LaxM2 g hg.le (q t, p t) ha1 ha2 hcompat)
  exact heqv.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by simpa [w] using h2 i⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by simpa [w] using h2 i⟩⟩

/-- Full-coordinate $Q_2$-flow Lax pair equivalence (`Calogero.tex:84–105`): together with the
center-of-mass velocity `d/dt χ = Q_1`, `(a2LaxL, a2LaxM2)` is a Lax pair at `t` iff
`A2Q2FlowODE` holds at `t` (equivalently `(q, p)` is tangent to `hamiltonianVectorField a2Q2`). -/
theorem isLaxPairAt_a2LaxM2_iff {f fp : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (ha1 : f ⟪a2Root 0, q t⟫_ℝ ≠ 0) (ha2 : f ⟪a2Root 1, q t⟫_ℝ ≠ 0)
    (hfp : ∀ j : Fin 3, fp ⟪a2Root j, q t⟫_ℝ ≠ 0)
    (hcompat : a2M2Compat f fp (q t))
    (hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (a2Q1 (q t, p t)) t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) (fun s ↦ a2LaxM2 f fp g (q s)) t ↔
      A2Q2FlowODE f fp g q p t := by
  rw [isLaxPairAt_a2LaxM2_iff_relFlow hg hq hf ha1 ha2 hfp hcompat]
  exact ⟨fun h ↦ a2Q2FlowODE_of_rel_and_com h hcom, a2Q2FlowODE_implies_rel⟩

/-- Rational Calogero specialization of the $Q_2$-flow Lax pair equivalence. -/
theorem isLaxPairAt_a2LaxM2_calogero_iff {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (h0 : q t 0 - q t 1 ≠ 0) (h1 : q t 1 - q t 2 ≠ 0) (h2 : q t 0 - q t 2 ≠ 0)
    (hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (a2Q1 (q t, p t)) t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF g (q s, p s))
        (fun s ↦ a2LaxM2 calogeroF calogeroFp g (q s)) t ↔
      A2Q2FlowODE calogeroF calogeroFp g q p t :=
  isLaxPairAt_a2LaxM2_iff hg hq (hasDerivAt_calogero_roots h0 h1 h2) (by simp [h0]) (by simp [h1])
    (calogeroFp_roots_ne_zero h0 h1 h2) (a2M2Compat_calogero h0 h1 h2) hcom

/-- Hyperbolic Calogero–Moser specialization of the $Q_2$-flow Lax pair equivalence. -/
theorem isLaxPairAt_a2LaxM2_calogeroMoser_iff {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (h0 : q t 0 - q t 1 ≠ 0) (h1 : q t 1 - q t 2 ≠ 0) (h2 : q t 0 - q t 2 ≠ 0)
    (hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (a2Q1 (q t, p t)) t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF g (q s, p s))
        (fun s ↦ a2LaxM2 calogeroMoserF calogeroMoserFp g (q s)) t ↔
      A2Q2FlowODE calogeroMoserF calogeroMoserFp g q p t :=
  isLaxPairAt_a2LaxM2_iff hg hq (hasDerivAt_cm_roots h0 h1 h2)
    (by simp [Real.sinh_ne_zero.mpr h0]) (by simp [Real.sinh_ne_zero.mpr h1])
    (cmFp_roots_ne_zero h0 h1 h2) (a2M2Compat_calogeroMoser h0 h1 h2) hcom

/-- Trigonometric Sutherland specialization of the $Q_2$-flow Lax pair equivalence. -/
theorem isLaxPairAt_a2LaxM2_sutherland_iff {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (hs0 : Real.sin (q t 0 - q t 1) ≠ 0) (hs1 : Real.sin (q t 1 - q t 2) ≠ 0)
    (hs2 : Real.sin (q t 0 - q t 2) ≠ 0)
    (hc0 : Real.cos (q t 0 - q t 1) ≠ 0) (hc1 : Real.cos (q t 1 - q t 2) ≠ 0)
    (hc2 : Real.cos (q t 0 - q t 2) ≠ 0)
    (hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (a2Q1 (q t, p t)) t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL sutherlandF g (q s, p s))
        (fun s ↦ a2LaxM2 sutherlandF sutherlandFp g (q s)) t ↔
      A2Q2FlowODE sutherlandF sutherlandFp g q p t :=
  isLaxPairAt_a2LaxM2_iff hg hq (hasDerivAt_suth_roots hs0 hs1 hs2) (by simp [hs0]) (by simp [hs1])
    (fun j ↦ by fin_cases j <;> simp [hc0, hc1, hc2, hs0, hs1, hs2])
    (a2M2Compat_sutherland hs0 hs1 hs2) hcom

/-! ### Repaired $Q_3$-Flow Lax Pairs (`Calogero.tex:127–156`) -/

/-- Hamilton's equations for the $A_2$ $Q_3$-flow (`Calogero.tex:129–130`). -/
def A2Q3FlowODE (f fp : ℝ → ℝ) (g : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  HasDerivAt q (a2Q3GradP f g (q t, p t)) t ∧ HasDerivAt p (-a2Q3GradQ f fp g (q t, p t)) t

/-- Relative-coordinate and momentum equations for the $A_2$ $Q_3$-flow (`Calogero.tex:129–130`).
-/
def A2Q3RelFlowODE (f fp : ℝ → ℝ) (g : ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  (∀ j : Fin 3, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ)
      ⟪a2Root j, a2Q3GradP f g (q t, p t)⟫_ℝ t) ∧
    (∀ i : Fin 3, HasDerivAt (fun s ↦ p s i) (-a2Q3GradQ f fp g (q t, p t) i) t)

/-- `A2Q3FlowODE` is equivalent to `(q', p') = hamiltonianVectorField (a2Q3 f g) (q t, p t)`. -/
theorem a2Q3FlowODE_iff_hamiltonianVectorField {f fp : ℝ → ℝ} (g : ℝ)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ) :
    A2Q3FlowODE f fp g q p t ↔
      HasDerivAt (fun s ↦ (q s, p s))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
          (a2Q3 f g) (q t, p t)) t := by
  rw [hamiltonianVectorField_a2Q3 g hf, A2Q3FlowODE, hasDerivAt_prod_iff]

private theorem a2Q3FlowODE_implies_rel {f fp : ℝ → ℝ} {g : ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : A2Q3FlowODE f fp g q p t) :
    A2Q3RelFlowODE f fp g q p t :=
  ⟨fun j ↦ (innerSL ℝ (a2Root j)).hasFDerivAt.comp_hasDerivAt t h.1,
    fun i ↦ hasDerivAt_euclideanSpace_iff.mp h.2 i⟩

private theorem a2Q3FlowODE_of_rel_and_com {f fp : ℝ → ℝ} {g : ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hrel : A2Q3RelFlowODE f fp g q p t)
    (hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (2 * a2Q2 f g (q t, p t)) t) :
    A2Q3FlowODE f fp g q p t := by
  refine ⟨hasDerivAt_of_rel_and_com hrel.1 ?_, hasDerivAt_euclideanSpace_iff.mpr hrel.2⟩
  have hs := sum_a2Q3GradP f g (q t, p t)
  rw [Fin.sum_univ_three] at hs
  rw [show a2Q3GradP f g (q t, p t) 0 + a2Q3GradP f g (q t, p t) 1 +
    a2Q3GradP f g (q t, p t) 2 = 2 * a2Q2 f g (q t, p t) by linarith]
  simpa [comCoord_def, Fin.sum_univ_three, add_assoc] using hcom

private theorem adCommutator_a2LaxL_a2LaxM3Calogero {g : ℝ} (hg : 0 ≤ g) (x : PhaseSpace 3)
    (h0 : x.1 0 - x.1 1 ≠ 0) (h1 : x.1 1 - x.1 2 ≠ 0) (h2 : x.1 0 - x.1 2 ≠ 0) :
    Matrix.adCommutator (a2LaxL calogeroF g x) (a2LaxM3Calogero g x) =
      let v := a2Q3GradP calogeroF g x; let w := -a2Q3GradQ calogeroF calogeroFp g x
      rhsMat33 (Real.sqrt g) (w 0) (w 1) (w 2) (calogeroFp ⟪a2Root 0, x.1⟫_ℝ * (v 0 - v 1))
        (calogeroFp ⟪a2Root 2, x.1⟫_ℝ * (v 0 - v 2))
        (calogeroFp ⟪a2Root 1, x.1⟫_ℝ * (v 1 - v 2)) := by
  have haux : ∀ (s d1 d2 d3 p0 p1 p2 : ℝ), d1 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 → d1 + d2 = d3 →
      let f1 := 1 / d1; let f2 := 1 / d2; let f3 := 1 / d3
      let fp1 := -1 / d1 ^ 2; let fp2 := -1 / d2 ^ 2; let fp3 := -1 / d3 ^ 2
      let Z : ℝ := f1 * f2 * f3
      let v0 := p0 ^ 2 + s ^ 2 * (f1 ^ 2 + f3 ^ 2); let v1 := p1 ^ 2 + s ^ 2 * (f1 ^ 2 + f2 ^ 2)
      let v2 := p2 ^ 2 + s ^ 2 * (f2 ^ 2 + f3 ^ 2)
      let w0 : ℝ := -2 * s ^ 2 * ((p0 + p1) * f1 * fp1 + (p0 + p2) * f3 * fp3)
      let w1 : ℝ := -2 * s ^ 2 * (-(p0 + p1) * f1 * fp1 + (p1 + p2) * f2 * fp2)
      let w2 : ℝ := -2 * s ^ 2 * (-(p1 + p2) * f2 * fp2 - (p0 + p2) * f3 * fp3)
      Matrix.adCommutator (laxMat33 s f1 f2 f3 p0 p1 p2)
        (m3Mat33 s (f1 ^ 2 * (p0 + p1) + f3 ^ 2 * (p0 + p2))
          (f1 ^ 2 * (p0 + p1) + f2 ^ 2 * (p1 + p2)) (f3 ^ 2 * (p0 + p2) + f2 ^ 2 * (p1 + p2))
          (fp1 * (p0 + p1)) (fp3 * (p0 + p2)) (fp2 * (p1 + p2)) Z Z Z) =
      rhsMat33 s w0 w1 w2 (fp1 * (v0 - v1)) (fp3 * (v0 - v2)) (fp2 * (v1 - v2)) := by
    intro s d1 d2 d3 p0 p1 p2 hd1 hd2 hd3 hsum; subst hsum; ext i j
    rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp only [laxMat33, m3Mat33, rhsMat33, Matrix.of_apply] <;>
      apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, one_mul,
        add_zero, zero_add, neg_zero] <;> (field_simp [hd1, hd2, hd3]; ring)
  have hM : a2LaxM3Calogero g x =
      let f1 := 1 / (x.1 0 - x.1 1); let f2 := 1 / (x.1 1 - x.1 2); let f3 := 1 / (x.1 0 - x.1 2)
      let fp1 := -1 / (x.1 0 - x.1 1) ^ 2; let fp2 := -1 / (x.1 1 - x.1 2) ^ 2
      let fp3 := -1 / (x.1 0 - x.1 2) ^ 2; let Z := f1 * f2 * f3
      m3Mat33 (Real.sqrt g)
        (f1 ^ 2 * (x.2 0 + x.2 1) + f3 ^ 2 * (x.2 0 + x.2 2))
        (f1 ^ 2 * (x.2 0 + x.2 1) + f2 ^ 2 * (x.2 1 + x.2 2))
        (f3 ^ 2 * (x.2 0 + x.2 2) + f2 ^ 2 * (x.2 1 + x.2 2))
        (fp1 * (x.2 0 + x.2 1)) (fp3 * (x.2 0 + x.2 2)) (fp2 * (x.2 1 + x.2 2)) Z Z Z := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [a2LaxM3Calogero_apply, m3Mat33, mul_add]
  have hL := a2LaxL_eq_laxMat33 calogeroF g x; simp only [calogeroF_apply] at hL
  rw [hL, hM, haux (Real.sqrt g) (x.1 0 - x.1 1) (x.1 1 - x.1 2) (x.1 0 - x.1 2)
    (x.2 0) (x.2 1) (x.2 2) h0 h1 h2 (by ring)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rhsMat33, Matrix.of_apply, PiLp.neg_apply, a2Q3GradP_zero, a2Q3GradP_one,
      a2Q3GradP_two, a2Q3GradQ_apply, Fin.sum_univ_three, a2Root_zero, a2Root_one, a2Root_two,
      typeAPosRoot_apply, inner_typeAPosRoot, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      a2PairMom_zero, a2PairMom_one, a2PairMom_two, calogeroF_apply, calogeroFp_apply,
      Real.sq_sqrt hg] <;> (congr 1; ring)

private theorem cm_comm_alg (s s1 s2 s3 c1 c2 c3 p0 p1 p2 : ℝ) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
    (hs3 : s3 ≠ 0) (hs3_def : s3 = s1 * c2 + c1 * s2) (hc3_def : c3 = c1 * c2 + s1 * s2)
    (hc1 : c1 ^ 2 = s1 ^ 2 + 1) (hc2 : c2 ^ 2 = s2 ^ 2 + 1) :
    let f1 := 1 / s1; let f2 := 1 / s2; let f3 := 1 / s3
    let fp1 := -c1 / s1 ^ 2; let fp2 := -c2 / s2 ^ 2; let fp3 := -c3 / s3 ^ 2
    let Z : ℝ := f1 * f2 * f3
    let m0 : ℝ := (fp3 / f3) ^ 2 * p0 - (fp2 / f2) ^ 2 * p1 + (f3 ^ 2 - f2 ^ 2) * p2
    let m2 : ℝ := (fp3 / f3) ^ 2 * p2 - (fp1 / f1) ^ 2 * p1 + (f3 ^ 2 - f1 ^ 2) * p0
    let v0 := p0 ^ 2 + s ^ 2 * (f1 ^ 2 + f3 ^ 2); let v1 := p1 ^ 2 + s ^ 2 * (f1 ^ 2 + f2 ^ 2)
    let v2 := p2 ^ 2 + s ^ 2 * (f2 ^ 2 + f3 ^ 2)
    let w0 : ℝ := -2 * s ^ 2 * ((p0 + p1) * f1 * fp1 + (p0 + p2) * f3 * fp3)
    let w1 : ℝ := -2 * s ^ 2 * (-(p0 + p1) * f1 * fp1 + (p1 + p2) * f2 * fp2)
    let w2 : ℝ := -2 * s ^ 2 * (-(p1 + p2) * f2 * fp2 - (p0 + p2) * f3 * fp3)
    Matrix.adCommutator (laxMat33 s f1 f2 f3 p0 p1 p2)
      (m3Mat33 s m0 0 m2 (fp1 * (p0 + p1)) (fp3 * (p0 + p2)) (fp2 * (p1 + p2))
        (Z * (c3 * c2)) (Z * (c1 * c2)) (Z * (c1 * c3))) =
    rhsMat33 s w0 w1 w2 (fp1 * (v0 - v1)) (fp3 * (v0 - v2)) (fp2 * (v1 - v2)) := by
  have hspec :
      let f1 := 1 / s1; let f2 := 1 / s2; let f3 := 1 / s3
      let fp1 := -c1 / s1 ^ 2; let fp2 := -c2 / s2 ^ 2; let fp3 := -c3 / s3 ^ 2
      let m0 : ℝ := (fp3 / f3) ^ 2 * p0 - (fp2 / f2) ^ 2 * p1 + (f3 ^ 2 - f2 ^ 2) * p2
      let m2 : ℝ := (fp3 / f3) ^ 2 * p2 - (fp1 / f1) ^ 2 * p1 + (f3 ^ 2 - f1 ^ 2) * p0
      m0 = (c3 / s3) ^ 2 * p0 - (c2 / s2) ^ 2 * p1 + ((1 / s3) ^ 2 - (1 / s2) ^ 2) * p2 ∧
        m2 = (c3 / s3) ^ 2 * p2 - (c1 / s1) ^ 2 * p1 + ((1 / s3) ^ 2 - (1 / s1) ^ 2) * p0 :=
    ⟨by field_simp [hs2, hs3], by field_simp [hs1, hs3]⟩
  rcases hspec with ⟨hm0, hm2⟩
  change Matrix.adCommutator (laxMat33 s (1 / s1) (1 / s2) (1 / s3) p0 p1 p2)
      (m3Mat33 s _ 0 _ _ _ _ ((1 / s1 * (1 / s2) * (1 / s3)) * (c3 * c2))
        ((1 / s1 * (1 / s2) * (1 / s3)) * (c1 * c2))
        ((1 / s1 * (1 / s2) * (1 / s3)) * (c1 * c3))) = _
  rw [hm0, hm2]
  ext i j
  rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp only [laxMat33, m3Mat33, rhsMat33, Matrix.of_apply] <;>
    apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, one_mul,
      add_zero, zero_add, neg_zero]
  all_goals try ring1
  all_goals (field_simp [hs1, hs2, hs3]; rw [hs3_def, hc3_def])
  · linear_combination (-p2 * s ^ 2 * s2 ^ 2) * hc1 +
      (-s ^ 2 * s1 * (c1 * c2 * p0 * s2 + c1 * c2 * p1 * s2 + c2 ^ 2 * p1 * s1 +
        p0 * s1 * s2 ^ 2)) * hc2
  · linear_combination (-c1 * s ^ 3 * s1 ^ 2 * s2 ^ 2) * hc1
  · linear_combination (-s ^ 2 * s2 ^ 2 * (c1 ^ 2 * p0 * s2 ^ 2 +
        2 * c1 * c2 * p0 * s1 * s2 + p0 * s1 ^ 2 * s2 ^ 2 + p2 * s1 ^ 2)) * hc1 +
      (s ^ 2 * s1 ^ 2 * (2 * c1 * c2 * p2 * s1 * s2 + c2 ^ 2 * p2 * s1 ^ 2 +
        p0 * s2 ^ 2 + p2 * s1 ^ 2 * s2 ^ 2)) * hc2
  · linear_combination (-s ^ 3 * s2 * (c1 ^ 3 * c2 * s2 ^ 3 + 2 * c1 ^ 2 * c2 ^ 2 * s1 * s2 ^ 2 +
        c1 ^ 2 * s1 * s2 ^ 4 + 3 * c1 * c2 * s1 ^ 2 * s2 ^ 3 + c1 * c2 * s1 ^ 2 * s2 -
        2 * c2 ^ 4 * s1 ^ 3 + 2 * c2 ^ 2 * s1 ^ 3 * s2 ^ 2 + 2 * c2 ^ 2 * s1 ^ 3 +
        s1 ^ 3 * s2 ^ 4 + s1 ^ 3 * s2 ^ 2)) * hc1 +
      (s ^ 3 * s1 ^ 2 * (c1 * c2 ^ 3 * s1 ^ 2 + 3 * c1 * c2 * s1 ^ 2 * s2 ^ 2 +
        c1 * c2 * s2 ^ 2 + 3 * c2 ^ 2 * s1 ^ 3 * s2 + 2 * c2 ^ 2 * s1 * s2 +
        s1 ^ 3 * s2 ^ 3 + s1 * s2 ^ 3)) * hc2
  · linear_combination (-p2 * s ^ 2 * s2 ^ 2) * hc1 +
      (-s ^ 2 * s1 * (c1 * c2 * p0 * s2 + c1 * c2 * p1 * s2 + c2 ^ 2 * p1 * s1 +
        p0 * s1 * s2 ^ 2)) * hc2
  · linear_combination (c1 * s ^ 3 * s1 ^ 2 * s2 ^ 2) * hc1
  · linear_combination (s ^ 2 * s2 * (c1 ^ 2 * p1 * s2 + c1 * c2 * p1 * s1 +
        c1 * c2 * p2 * s1 + p2 * s1 ^ 2 * s2)) * hc1 +
      (p0 * s ^ 2 * s1 ^ 2) * hc2
  · linear_combination (c2 * s ^ 3 * s1 ^ 2 * s2 ^ 2) * hc2
  · linear_combination (-s ^ 2 * s2 ^ 2 * (c1 ^ 2 * p0 * s2 ^ 2 +
        2 * c1 * c2 * p0 * s1 * s2 + p0 * s1 ^ 2 * s2 ^ 2 + p2 * s1 ^ 2)) * hc1 +
      (s ^ 2 * s1 ^ 2 * (2 * c1 * c2 * p2 * s1 * s2 + c2 ^ 2 * p2 * s1 ^ 2 +
        p0 * s2 ^ 2 + p2 * s1 ^ 2 * s2 ^ 2)) * hc2
  · linear_combination (s ^ 3 * s2 * (c1 ^ 3 * c2 * s2 ^ 3 + 2 * c1 ^ 2 * c2 ^ 2 * s1 * s2 ^ 2 +
        c1 ^ 2 * s1 * s2 ^ 4 + 3 * c1 * c2 * s1 ^ 2 * s2 ^ 3 + c1 * c2 * s1 ^ 2 * s2 -
        2 * c2 ^ 4 * s1 ^ 3 + 2 * c2 ^ 2 * s1 ^ 3 * s2 ^ 2 + 2 * c2 ^ 2 * s1 ^ 3 +
        s1 ^ 3 * s2 ^ 4 + s1 ^ 3 * s2 ^ 2)) * hc1 +
      (-s ^ 3 * s1 ^ 2 * (c1 * c2 ^ 3 * s1 ^ 2 + 3 * c1 * c2 * s1 ^ 2 * s2 ^ 2 +
        c1 * c2 * s2 ^ 2 + 3 * c2 ^ 2 * s1 ^ 3 * s2 + 2 * c2 ^ 2 * s1 * s2 +
        s1 ^ 3 * s2 ^ 3 + s1 * s2 ^ 3)) * hc2
  · linear_combination (s ^ 2 * s2 * (c1 ^ 2 * p1 * s2 + c1 * c2 * p1 * s1 +
        c1 * c2 * p2 * s1 + p2 * s1 ^ 2 * s2)) * hc1 +
      (p0 * s ^ 2 * s1 ^ 2) * hc2
  · linear_combination (-c2 * s ^ 3 * s1 ^ 2 * s2 ^ 2) * hc2

private theorem adCommutator_a2LaxL_a2LaxM3CM {g : ℝ} (hg : 0 ≤ g) (x : PhaseSpace 3)
    (h0 : x.1 0 - x.1 1 ≠ 0) (h1 : x.1 1 - x.1 2 ≠ 0) (h2 : x.1 0 - x.1 2 ≠ 0) :
    Matrix.adCommutator (a2LaxL calogeroMoserF g x) (a2LaxM3CM g x) =
      let v := a2Q3GradP calogeroMoserF g x; let w := -a2Q3GradQ calogeroMoserF calogeroMoserFp g x
      rhsMat33 (Real.sqrt g) (w 0) (w 1) (w 2) (calogeroMoserFp ⟪a2Root 0, x.1⟫_ℝ * (v 0 - v 1))
        (calogeroMoserFp ⟪a2Root 2, x.1⟫_ℝ * (v 0 - v 2))
        (calogeroMoserFp ⟪a2Root 1, x.1⟫_ℝ * (v 1 - v 2)) := by
  have hadd : (x.1 0 - x.1 1) + (x.1 1 - x.1 2) = x.1 0 - x.1 2 := by ring
  have hs3 : Real.sinh (x.1 0 - x.1 2) = Real.sinh (x.1 0 - x.1 1) * Real.cosh (x.1 1 - x.1 2) +
      Real.cosh (x.1 0 - x.1 1) * Real.sinh (x.1 1 - x.1 2) := by rw [← hadd, Real.sinh_add]
  have hc3 : Real.cosh (x.1 0 - x.1 2) = Real.cosh (x.1 0 - x.1 1) * Real.cosh (x.1 1 - x.1 2) +
      Real.sinh (x.1 0 - x.1 1) * Real.sinh (x.1 1 - x.1 2) := by rw [← hadd, Real.cosh_add]
  have hspec := cm_comm_alg (Real.sqrt g) (Real.sinh (x.1 0 - x.1 1))
    (Real.sinh (x.1 1 - x.1 2)) (Real.sinh (x.1 0 - x.1 2))
    (Real.cosh (x.1 0 - x.1 1)) (Real.cosh (x.1 1 - x.1 2)) (Real.cosh (x.1 0 - x.1 2))
    (x.2 0) (x.2 1) (x.2 2) (Real.sinh_ne_zero.mpr h0) (Real.sinh_ne_zero.mpr h1)
    (Real.sinh_ne_zero.mpr h2) hs3 hc3 (Real.cosh_sq _) (Real.cosh_sq _)
  have hL : a2LaxL calogeroMoserF g x = laxMat33 (Real.sqrt g) (1 / Real.sinh (x.1 0 - x.1 1))
      (1 / Real.sinh (x.1 1 - x.1 2)) (1 / Real.sinh (x.1 0 - x.1 2))
      (x.2 0) (x.2 1) (x.2 2) := by
    simpa only [calogeroMoserF_apply] using a2LaxL_eq_laxMat33 calogeroMoserF g x
  have hM : a2LaxM3CM g x =
      let s1 := Real.sinh (x.1 0 - x.1 1); let s2 := Real.sinh (x.1 1 - x.1 2)
      let s3 := Real.sinh (x.1 0 - x.1 2); let c1 := Real.cosh (x.1 0 - x.1 1)
      let c2 := Real.cosh (x.1 1 - x.1 2); let c3 := Real.cosh (x.1 0 - x.1 2)
      let f1 := 1 / s1; let f2 := 1 / s2; let f3 := 1 / s3
      let fp1 := -c1 / s1 ^ 2; let fp2 := -c2 / s2 ^ 2; let fp3 := -c3 / s3 ^ 2
      let Z := f1 * f2 * f3
      m3Mat33 (Real.sqrt g)
        ((fp3 / f3) ^ 2 * x.2 0 - (fp2 / f2) ^ 2 * x.2 1 + (f3 ^ 2 - f2 ^ 2) * x.2 2) 0
        ((fp3 / f3) ^ 2 * x.2 2 - (fp1 / f1) ^ 2 * x.2 1 + (f3 ^ 2 - f1 ^ 2) * x.2 0)
        (fp1 * (x.2 0 + x.2 1)) (fp3 * (x.2 0 + x.2 2)) (fp2 * (x.2 1 + x.2 2))
        (Z * (c3 * c2)) (Z * (c1 * c2)) (Z * (c1 * c3)) := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp only [a2LaxM3CM_apply, m3Mat33, Matrix.of_apply, calogeroMoserF_apply,
        calogeroMoserFp_apply]
    all_goals (push_cast; ring)
  rw [hL, hM, hspec]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rhsMat33, Matrix.of_apply, PiLp.neg_apply, a2Q3GradP_zero, a2Q3GradP_one,
      a2Q3GradP_two, a2Q3GradQ_apply, Fin.sum_univ_three, a2Root_zero, a2Root_one, a2Root_two,
      typeAPosRoot_apply, inner_typeAPosRoot, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      a2PairMom_zero, a2PairMom_one, a2PairMom_two, calogeroMoserF_apply, calogeroMoserFp_apply,
      Real.sq_sqrt hg]
  all_goals (congr 1; ring)

private theorem isLaxPairAt_a2LaxM3_iff_relFlow_of_comm {f fp : ℝ → ℝ}
    {M : ℝ → PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℂ} {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (hfp : ∀ j : Fin 3, fp ⟪a2Root j, q t⟫_ℝ ≠ 0)
    (hcomm : Matrix.adCommutator (a2LaxL f g (q t, p t)) (M g (q t, p t)) =
      let v := a2Q3GradP f g (q t, p t); let w := -a2Q3GradQ f fp g (q t, p t)
      rhsMat33 (Real.sqrt g) (w 0) (w 1) (w 2) (fp ⟪a2Root 0, q t⟫_ℝ * (v 0 - v 1))
        (fp ⟪a2Root 2, q t⟫_ℝ * (v 0 - v 2)) (fp ⟪a2Root 1, q t⟫_ℝ * (v 1 - v 2))) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) (fun s ↦ M g (q s, p s)) t ↔
      A2Q3RelFlowODE f fp g q p t :=
  isLaxPairAt_of_comm_rhs hg hq hf hfp (a2Q3GradP f g (q t, p t)) (-a2Q3GradQ f fp g (q t, p t))
    hcomm

/-- Repaired $Q_3$-flow Lax pair equivalence on relative coordinates for the rational Calogero
model (`Calogero.tex:132–147`). -/
theorem isLaxPairAt_a2LaxM3Calogero_iff_relFlow {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (h0 : q t 0 - q t 1 ≠ 0) (h1 : q t 1 - q t 2 ≠ 0) (h2 : q t 0 - q t 2 ≠ 0) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF g (q s, p s))
        (fun s ↦ a2LaxM3Calogero g (q s, p s)) t ↔
      A2Q3RelFlowODE calogeroF calogeroFp g q p t :=
  isLaxPairAt_a2LaxM3_iff_relFlow_of_comm hg hq (hasDerivAt_calogero_roots h0 h1 h2)
    (calogeroFp_roots_ne_zero h0 h1 h2)
    (adCommutator_a2LaxL_a2LaxM3Calogero hg.le (q t, p t) h0 h1 h2)

/-- Repaired $Q_3$-flow Lax pair equivalence for the rational Calogero model
(`Calogero.tex:132–147`): together with `d/dt χ = 2 Q_2`, `(a2LaxL, a2LaxM3Calogero)` is a Lax
pair at `t` iff `A2Q3FlowODE` holds at `t`. -/
theorem isLaxPairAt_a2LaxM3Calogero_iff {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (h0 : q t 0 - q t 1 ≠ 0) (h1 : q t 1 - q t 2 ≠ 0) (h2 : q t 0 - q t 2 ≠ 0)
    (hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (2 * a2Q2 calogeroF g (q t, p t)) t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF g (q s, p s))
        (fun s ↦ a2LaxM3Calogero g (q s, p s)) t ↔
      A2Q3FlowODE calogeroF calogeroFp g q p t := by
  rw [isLaxPairAt_a2LaxM3Calogero_iff_relFlow hg hq h0 h1 h2]
  exact ⟨fun h ↦ a2Q3FlowODE_of_rel_and_com h hcom, a2Q3FlowODE_implies_rel⟩

/-- Repaired $Q_3$-flow Lax pair equivalence on relative coordinates for the hyperbolic
Calogero–Moser model (`Calogero.tex:132–140, 148–155`). -/
theorem isLaxPairAt_a2LaxM3CM_iff_relFlow {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (h0 : q t 0 - q t 1 ≠ 0) (h1 : q t 1 - q t 2 ≠ 0) (h2 : q t 0 - q t 2 ≠ 0) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF g (q s, p s))
        (fun s ↦ a2LaxM3CM g (q s, p s)) t ↔
      A2Q3RelFlowODE calogeroMoserF calogeroMoserFp g q p t :=
  isLaxPairAt_a2LaxM3_iff_relFlow_of_comm hg hq (hasDerivAt_cm_roots h0 h1 h2)
    (cmFp_roots_ne_zero h0 h1 h2) (adCommutator_a2LaxL_a2LaxM3CM hg.le (q t, p t) h0 h1 h2)

/-- Repaired $Q_3$-flow Lax pair equivalence for the hyperbolic Calogero–Moser model
(`Calogero.tex:132–140, 148–155`): together with `d/dt χ = 2 Q_2`, `(a2LaxL, a2LaxM3CM)` is a Lax
pair at `t` iff `A2Q3FlowODE` holds at `t`. -/
theorem isLaxPairAt_a2LaxM3CM_iff {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∀ j : Fin 3, ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t)
    (h0 : q t 0 - q t 1 ≠ 0) (h1 : q t 1 - q t 2 ≠ 0) (h2 : q t 0 - q t 2 ≠ 0)
    (hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (2 * a2Q2 calogeroMoserF g (q t, p t)) t) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF g (q s, p s))
        (fun s ↦ a2LaxM3CM g (q s, p s)) t ↔
      A2Q3FlowODE calogeroMoserF calogeroMoserFp g q p t := by
  rw [isLaxPairAt_a2LaxM3CM_iff_relFlow hg hq h0 h1 h2]
  exact ⟨fun h ↦ a2Q3FlowODE_of_rel_and_com h hcom, a2Q3FlowODE_implies_rel⟩

private lemma inner_a2Root_ones (j : Fin 3) :
    ⟪a2Root j, (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
  fin_cases j <;> simp

private lemma a2Root_rel_derivs {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∃ w, HasDerivAt q w t) (j : Fin 3) :
    ∃ v : ℝ, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) v t :=
  let ⟨_, hw⟩ := hq; ⟨_, (innerSL ℝ (a2Root j)).hasFDerivAt.comp_hasDerivAt t hw⟩

private theorem relFlow_iff_exists_comShift {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hq : ∃ w, HasDerivAt q w t) :
    (∀ j : Fin 3, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) ⟪a2Root j, v⟫_ℝ t) ↔
      ∃ c : ℝ, HasDerivAt q (v + c • WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))) t := by
  refine ⟨fun hrel ↦ ?_, fun ⟨c, hqc⟩ j ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hq
    refine ⟨((w 0 + w 1 + w 2) - (v 0 + v 1 + v 2)) / 3, hasDerivAt_of_rel_and_com
      (fun j ↦ by simpa [inner_add_right, inner_smul_right, inner_a2Root_ones j] using hrel j)
      ?_⟩
    have hp := fun i : Fin 3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hw
    exact ((hp 0 |>.add (hp 1)).add (hp 2)).congr_deriv (by simp; ring)
  · refine ((innerSL ℝ (a2Root j)).hasFDerivAt.comp_hasDerivAt t hqc).congr_deriv ?_
    change ⟪a2Root j, _⟫_ℝ = _
    rw [inner_add_right, inner_smul_right, inner_a2Root_ones j, mul_zero, add_zero]

/-- Unconditional full-coordinate $Q_2$-flow Lax pair equivalence modulo center-of-mass velocity
gauge (`Calogero.tex:102`): `(a2LaxL, a2LaxM2)` is a Lax pair iff `q̇ = p + c • (1,1,1)` for some
`c : ℝ` and `ṗ = -∇_q Q_2`. -/
theorem isLaxPairAt_a2LaxM2_iff_gaugeFlow {f fp : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∃ w, HasDerivAt q w t)
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (ha1 : f ⟪a2Root 0, q t⟫_ℝ ≠ 0) (ha2 : f ⟪a2Root 1, q t⟫_ℝ ≠ 0)
    (hfp : ∀ j : Fin 3, fp ⟪a2Root j, q t⟫_ℝ ≠ 0)
    (hcompat : a2M2Compat f fp (q t)) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) (fun s ↦ a2LaxM2 f fp g (q s)) t ↔
      (∃ c : ℝ, HasDerivAt q (p t + c • WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))) t) ∧
        HasDerivAt p (-a2Q2GradQ f fp g (q t)) t := by
  rw [isLaxPairAt_a2LaxM2_iff_relFlow hg (a2Root_rel_derivs hq) hf ha1 ha2 hfp hcompat,
    A2Q2RelFlowODE, relFlow_iff_exists_comShift hq, hasDerivAt_euclideanSpace_iff]
  simp [a2Q2GradQ_apply]

/-- Unconditional full-coordinate $Q_3$-flow Lax pair equivalence modulo center-of-mass velocity
gauge for rational Calogero (`Calogero.tex:156`). -/
theorem isLaxPairAt_a2LaxM3Calogero_iff_gaugeFlow {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∃ w, HasDerivAt q w t)
    (h0 : q t 0 - q t 1 ≠ 0) (h1 : q t 1 - q t 2 ≠ 0) (h2 : q t 0 - q t 2 ≠ 0) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF g (q s, p s))
        (fun s ↦ a2LaxM3Calogero g (q s, p s)) t ↔
      (∃ c : ℝ, HasDerivAt q
          (a2Q3GradP calogeroF g (q t, p t) +
            c • WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))) t) ∧
        HasDerivAt p (-a2Q3GradQ calogeroF calogeroFp g (q t, p t)) t := by
  rw [isLaxPairAt_a2LaxM3Calogero_iff_relFlow hg (a2Root_rel_derivs hq) h0 h1 h2, A2Q3RelFlowODE,
    relFlow_iff_exists_comShift hq, hasDerivAt_euclideanSpace_iff]
  rfl

/-- Unconditional full-coordinate $Q_3$-flow Lax pair equivalence modulo center-of-mass velocity
gauge for hyperbolic Calogero–Moser (`Calogero.tex:156`). -/
theorem isLaxPairAt_a2LaxM3CM_iff_gaugeFlow {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ∃ w, HasDerivAt q w t)
    (h0 : q t 0 - q t 1 ≠ 0) (h1 : q t 1 - q t 2 ≠ 0) (h2 : q t 0 - q t 2 ≠ 0) :
    Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF g (q s, p s))
        (fun s ↦ a2LaxM3CM g (q s, p s)) t ↔
      (∃ c : ℝ, HasDerivAt q
          (a2Q3GradP calogeroMoserF g (q t, p t) +
            c • WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))) t) ∧
        HasDerivAt p (-a2Q3GradQ calogeroMoserF calogeroMoserFp g (q t, p t)) t := by
  rw [isLaxPairAt_a2LaxM3CM_iff_relFlow hg (a2Root_rel_derivs hq) h0 h1 h2, A2Q3RelFlowODE,
    relFlow_iff_exists_comShift hq, hasDerivAt_euclideanSpace_iff]
  rfl

end Papers.arxiv_2307_15210

