module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirco Ciallella, Stephane Clain, Elena Gaburro, Mario Ricchiuto, "Very high order treatment of
embedded curved boundaries in compressible flows: ADER discontinuous Galerkin with a space-time
Reconstruction for Off-site data", arXiv:2312.07170, https://arxiv.org/abs/2312.07170. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2312_07170.RodReconstruction
public import Papers.arxiv_2312_07170.SpatialDg

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Deriv
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Space-Time Taylor Modal Basis and Local Weak Space-Time ADER Predictor

Formalizes the space-time predictor formulation in Section 3.3 of Ciallella, Clain, Gaburro, and
Ricchiuto (arXiv:2312.07170):

1. **Space-time Taylor modal basis (`\eqref{eq:predictor0}`)**: the combinatorial dimension
   $\mathcal{L}(M, d) = \frac{1}{d!} \prod_{m=1}^d (M + m)$, the space-time Taylor basis
   $\theta_\alpha(\mathbf{x}, t)$ on `EuclideanSpace ℝ (Fin 2) × ℝ`, polynomial-degree membership,
   linear independence and full span of `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M`
   for any nonzero cell diameter `h ≠ 0`, and positive definiteness / unique $L^2$-projection of
   `spaceTimeGramMatrix` on `S.closedInterior × [t₀, t₁]`.
2. **Local weak space-time predictor (`\eqref{eq:predictor2}`)**: partial time derivative
   `timeDeriv` and its closure on `Module.polyFunSubmodule`, the predictor bilinear pairing
   `spaceTimePredictorBilin`, stiffness matrix `spaceTimePredictorMatrix`, initial-trace pairing
   `spaceTimeInitialPairing`, full residual `spaceTimeWeakPredictorResidual`, temporal integration
   by parts, exact weak consistency for smooth 2D compressible Euler solutions, the boundary energy
   identity, unconditional injectivity of the predictor bilinear pairing, and nonsingularity
   (`IsUnit`) of `spaceTimePredictorMatrix` on any cell with $t_0 < t_1$.

## Main declarations

* Space-time Taylor basis (`Section 1`): `spaceTimeBasisDim`,
  `factorial_mul_spaceTimeBasisDim_eq_prod`, `card_principalLattice_three`,
  `spaceTimeBasisDim_eq_finrank_spaceTime`, `spaceTimeTaylorBasis`, `spaceTimeTaylorBasisFin`,
  `spaceTimeTaylorBasis_mem_polyFunSubmodule`, `linearIndependent_spaceTimeTaylorBasis`,
  `span_spaceTimeTaylorBasis`, `posDef_spaceTimeGramMatrix_taylorBasis`,
  `existsUnique_spaceTimeL2Proj_taylorBasis`.
* Local weak predictor (`Section 2`): `timeDeriv`, `timeDeriv_polyFunSubmodule_mem`,
  `spaceTimePredictorBilin`, `spaceTimePredictorMatrix`, `spaceTimeInitialPairing`,
  `spaceTimeWeakPredictorResidual`, `spaceTimePredictorBilin_ibp`,
  `spaceTimeWeakPredictor_exact_of_satisfiesEuler2DAt`, `spaceTimePredictorBilin_self_eq`,
  `eq_zero_of_forall_spaceTimePredictorBilin_eq_zero`, `isUnit_spaceTimePredictorMatrix`,
  `isUnit_spaceTimePredictorMatrix_taylorBasis`.

## Source correspondence

Paper: `ms.tex` (Ciallella–Clain–Gaburro–Ricchiuto, 2023).
* Section 3.3, `\eqref{eq:predictor0}` (lines 395–408): Section 1.
* Section 3.3, `\eqref{eq:predictor2}` (lines 409–420): Section 2.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2312_07170

open Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### Private Coordinate and Analytic Helpers -/

private def spaceTimeCoordEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z := ![z.1 0, z.1 1, z.2]
  invFun v := (WithLp.toLp 2 ![v 0, v 1], v 2)
  left_inv z := by
    rcases z with ⟨x, t⟩
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' z w := by ext i; fin_cases i <;> rfl
  map_smul' c z := by ext i; fin_cases i <;> rfl

private lemma spaceTimeCoordEquiv_apply (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    spaceTimeCoordEquiv z = ![z.1 0, z.1 1, z.2] := rfl

private lemma poly_prod_continuous_of_mem {M : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M) :
    Continuous f :=
  (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf).1.continuous

private lemma deriv_apply_fin4 {g : ℝ → Fin 4 → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t)
    (c : Fin 4) : deriv (fun s ↦ g s c) t = deriv g t c := by
  let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c
  have hp := p.hasFDerivAt.comp t hg.hasFDerivAt
  rw [show (fun s ↦ g s c) = ⇑p ∘ g from rfl, hp.hasDerivAt.deriv]
  rfl

private lemma intervalIntegrable_setIntegral_of_continuousOn
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hg : ContinuousOn g (K ×ˢ Set.Icc t₀ t₁)) :
    IntervalIntegrable (fun t ↦ ∫ x in K, g (x, t)) volume t₀ t₁ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hcomp : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ g (p.2, p.1))
      (Set.Icc t₀ t₁ ×ˢ K) :=
    hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ g (p.2, p.1))
      ((volume.restrict (Set.Ioc t₀ t₁)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact (hcomp.integrableOn_compact (isCompact_Icc.prod hK)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)
  exact hint_prod.integral_prod_left

private lemma eq_zero_on_interior_of_integral_sq_eq_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {D : Set E} (hD_comp : IsCompact D) {f : E → ℝ} (hf_cont : Continuous f)
    (hint0 : ∫ x in D, f x ^ 2 ∂μ = 0) :
    ∀ x ∈ interior D, f x = 0 := by
  intro x hx_int
  by_contra hne
  let U : Set E := interior D ∩ {y | f x ^ 2 / 2 < f y ^ 2}
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const (hf_cont.pow 2))
  have hU_sub : U ⊆ D := Set.inter_subset_left.trans interior_subset
  have hU_fin : μ U ≠ ⊤ := ne_top_of_le_ne_top hD_comp.measure_lt_top.ne (measure_mono hU_sub)
  have hU_pos : 0 < μ.real U :=
    ENNReal.toReal_pos (hU_open.measure_pos μ
      ⟨x, hx_int, half_lt_self (sq_pos_of_ne_zero hne)⟩).ne' hU_fin
  have hint_sq : IntegrableOn (fun y ↦ f y ^ 2) D μ :=
    (hf_cont.pow 2).continuousOn.integrableOn_compact hD_comp
  have h1 : (f x ^ 2 / 2) * μ.real U ≤ ∫ y in U, f y ^ 2 ∂μ := by
    rw [show (f x ^ 2 / 2) * μ.real U = ∫ _ in U, f x ^ 2 / 2 ∂μ by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const hU_fin) (hint_sq.mono_set hU_sub)
      hU_open.measurableSet fun y hy ↦ le_of_lt hy.2
  have h2 : ∫ y in U, f y ^ 2 ∂μ ≤ ∫ y in D, f y ^ 2 ∂μ :=
    setIntegral_mono_set hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hU_sub.eventuallySubset
  have hpos : 0 < (f x ^ 2 / 2) * μ.real U := mul_pos (half_pos (sq_pos_of_ne_zero hne)) hU_pos
  linarith

/-! ### 1. Space-Time Taylor Modal Basis (`\eqref{eq:predictor0}`) -/

section SpaceTimeTaylorBasis

/-- Combinatorial polynomial basis dimension formula $\mathcal{L}(M, d) = \binom{d + M}{d}$
(`\eqref{eq:predictor0}`, `ms.tex` line 401). -/
def spaceTimeBasisDim (M d : ℕ) : ℕ :=
  (d + M).choose d

theorem spaceTimeBasisDim_def (M d : ℕ) :
    spaceTimeBasisDim M d = (d + M).choose d := rfl

/-- Exact product formula $d!\,\mathcal{L}(M, d) = \prod_{m=1}^d (M + m)$ (`ms.tex` line 401). -/
theorem factorial_mul_spaceTimeBasisDim_eq_prod (M d : ℕ) :
    d.factorial * spaceTimeBasisDim M d = ∏ m ∈ Finset.Icc 1 d, (M + m) := by
  induction d with
  | zero => simp [spaceTimeBasisDim_def]
  | succ d ih =>
    have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
    have hicc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hicc, Finset.prod_insert hnot, ← ih, spaceTimeBasisDim_def, spaceTimeBasisDim_def,
      Nat.factorial_succ]
    have hch := Nat.add_one_mul_choose_eq (d + M) d
    have heq1 : d + M + 1 = d + 1 + M := by omega
    rw [heq1] at hch
    calc (d + 1) * d.factorial * (d + 1 + M).choose (d + 1)
      _ = d.factorial * ((d + 1 + M).choose (d + 1) * (d + 1)) := by ring
      _ = d.factorial * ((d + 1 + M) * (d + M).choose d) := by rw [← hch]
      _ = (M + (d + 1)) * (d.factorial * (d + M).choose d) := by ring

/-- Space-time basis cardinality
$\mathcal{Q} = \mathcal{L}(M, 3) = \binom{M + 3}{3}$ (`\eqref{eq:predictor0}`, line 398). -/
theorem card_principalLattice_three (M : ℕ) :
    Fintype.card (MvPolynomial.PrincipalLattice 3 M) = spaceTimeBasisDim M 3 := by
  rw [MvPolynomial.card_principalLattice, spaceTimeBasisDim_def, add_comm 3 M,
    Nat.choose_symm_add]

/-- Equality between `spaceTimeBasisDim M 3` and the dimension of the space-time polynomial
function space `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M`. -/
theorem spaceTimeBasisDim_eq_finrank_spaceTime (M : ℕ) :
    spaceTimeBasisDim M 3 =
      Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M) := by
  rw [spaceTimeBasisDim_def, Module.finrank_polyFunSubmodule, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self, show (2 : ℕ) + 1 = 3 from rfl,
    add_comm 3 M, Nat.choose_symm_add]

/-- Scaled space-time Taylor modal basis function (`\eqref{eq:predictor0}`, line 404):
$\theta_\alpha(\mathbf{x}, t) = \frac{(x_0 - \bar{x}_0)^{\alpha_0}}{\alpha_0!\,h^{\alpha_0}}
\frac{(x_1 - \bar{x}_1)^{\alpha_1}}{\alpha_1!\,h^{\alpha_1}}
\frac{(t - t_0)^{\alpha_2}}{\alpha_2!\,h^{\alpha_2}}$. -/
def spaceTimeTaylorBasis (M : ℕ) (xBar : EuclideanSpace ℝ (Fin 2)) (t₀ h : ℝ)
    (α : MvPolynomial.PrincipalLattice 3 M) (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  ((z.1 0 - xBar 0) ^ (α.1 0) / ((α.1 0).factorial * h ^ (α.1 0))) *
    ((z.1 1 - xBar 1) ^ (α.1 1) / ((α.1 1).factorial * h ^ (α.1 1))) *
    ((z.2 - t₀) ^ (α.1 2) / ((α.1 2).factorial * h ^ (α.1 2)))

/-- `Fin`-indexed reindexing of `spaceTimeTaylorBasis` for `Matrix` and Gram-matrix operations. -/
def spaceTimeTaylorBasisFin (M : ℕ) (xBar : EuclideanSpace ℝ (Fin 2)) (t₀ h : ℝ) :
    Fin (Fintype.card (MvPolynomial.PrincipalLattice 3 M)) →
      EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
  spaceTimeTaylorBasis M xBar t₀ h ∘ (Fintype.equivFin (MvPolynomial.PrincipalLattice 3 M)).symm

theorem spaceTimeTaylorBasis_def (M : ℕ) (xBar : EuclideanSpace ℝ (Fin 2)) (t₀ h : ℝ)
    (α : MvPolynomial.PrincipalLattice 3 M) :
    spaceTimeTaylorBasis M xBar t₀ h α = fun z ↦
      ((z.1 0 - xBar 0) ^ (α.1 0) / ((α.1 0).factorial * h ^ (α.1 0))) *
        ((z.1 1 - xBar 1) ^ (α.1 1) / ((α.1 1).factorial * h ^ (α.1 1))) *
        ((z.2 - t₀) ^ (α.1 2) / ((α.1 2).factorial * h ^ (α.1 2))) := rfl

@[simp, grind =]
theorem spaceTimeTaylorBasis_apply (M : ℕ) (xBar : EuclideanSpace ℝ (Fin 2)) (t₀ h : ℝ)
    (α : MvPolynomial.PrincipalLattice 3 M) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    spaceTimeTaylorBasis M xBar t₀ h α z =
      ((z.1 0 - xBar 0) ^ (α.1 0) / ((α.1 0).factorial * h ^ (α.1 0))) *
        ((z.1 1 - xBar 1) ^ (α.1 1) / ((α.1 1).factorial * h ^ (α.1 1))) *
        ((z.2 - t₀) ^ (α.1 2) / ((α.1 2).factorial * h ^ (α.1 2))) := rfl

theorem spaceTimeTaylorBasisFin_def (M : ℕ) (xBar : EuclideanSpace ℝ (Fin 2)) (t₀ h : ℝ) :
    spaceTimeTaylorBasisFin M xBar t₀ h =
      spaceTimeTaylorBasis M xBar t₀ h ∘
        (Fintype.equivFin (MvPolynomial.PrincipalLattice 3 M)).symm := rfl

/-- Every space-time Taylor basis function lies in
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M`. -/
theorem spaceTimeTaylorBasis_mem_polyFunSubmodule (M : ℕ) (xBar : EuclideanSpace ℝ (Fin 2))
    (t₀ h : ℝ) (α : MvPolynomial.PrincipalLattice 3 M) :
    spaceTimeTaylorBasis M xBar t₀ h α ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M := by
  rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv spaceTimeCoordEquiv]
  let c : ℝ :=
    (((α.1 0).factorial : ℝ) * h ^ (α.1 0))⁻¹ *
      (((α.1 1).factorial : ℝ) * h ^ (α.1 1))⁻¹ *
      (((α.1 2).factorial : ℝ) * h ^ (α.1 2))⁻¹
  let lin : Fin 3 → ℝ → MvPolynomial (Fin 3) ℝ := fun i a ↦ MvPolynomial.X i - MvPolynomial.C a
  let P : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C c * lin 0 (xBar 0) ^ (α.1 0) * lin 1 (xBar 1) ^ (α.1 1) *
      lin 2 t₀ ^ (α.1 2)
  have hlin : ∀ (i : Fin 3) (a : ℝ), (lin i a).totalDegree ≤ 1 := fun i a ↦ by
    change (MvPolynomial.X i - MvPolynomial.C a).totalDegree ≤ 1
    rw [sub_eq_add_neg, ← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X i).le (by rw [MvPolynomial.totalDegree_C]; omega))
  have hpow : ∀ (i : Fin 3) (a : ℝ) (n : ℕ), (lin i a ^ n).totalDegree ≤ n := fun i a n ↦
    (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left n (hlin i a))
  have hP_deg : P.totalDegree ≤ M := by
    have h1 : (MvPolynomial.C c * lin 0 (xBar 0) ^ (α.1 0)).totalDegree ≤ α.1 0 :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hpow 0 (xBar 0) (α.1 0))
    have h2 : (MvPolynomial.C c * lin 0 (xBar 0) ^ (α.1 0) *
        lin 1 (xBar 1) ^ (α.1 1)).totalDegree ≤ α.1 0 + α.1 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 (hpow 1 (xBar 1) (α.1 1)))
    have h3 : P.totalDegree ≤ α.1 0 + α.1 1 + α.1 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h2 (hpow 2 t₀ (α.1 2)))
    have hsum : α.1 0 + α.1 1 + α.1 2 ≤ M := by
      have hα := α.2
      rw [Fin.sum_univ_three] at hα
      exact hα
    exact h3.trans hsum
  refine ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hP_deg, fun z ↦ ?_⟩
  have h0 : spaceTimeCoordEquiv z 0 = z.1 0 := rfl
  have h1 : spaceTimeCoordEquiv z 1 = z.1 1 := rfl
  have h2 : spaceTimeCoordEquiv z 2 = z.2 := rfl
  rw [spaceTimeTaylorBasis_apply]
  simp only [P, lin, map_mul, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    h0, h1, h2, c]
  ring

private noncomputable def scaledShiftedSpaceTimeEquiv (xBar : EuclideanSpace ℝ (Fin 2))
    (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun z := ![(z.1 0 - xBar 0) / h, (z.1 1 - xBar 1) / h, (z.2 - t₀) / h]
  invFun v := (WithLp.toLp 2 ![xBar 0 + h * v 0, xBar 1 + h * v 1], t₀ + h * v 2)
  left_inv z := by
    rcases z with ⟨x, t⟩
    apply Prod.ext
    · ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hh]
    · simp [mul_div_cancel₀ _ hh]
  right_inv v := by
    ext i
    fin_cases i <;> dsimp <;> field_simp [hh] <;> ring
  linear :=
    { toFun := fun z ↦ ![z.1 0 / h, z.1 1 / h, z.2 / h]
      invFun := fun v ↦ (WithLp.toLp 2 ![h * v 0, h * v 1], h * v 2)
      left_inv := fun ⟨x, t⟩ ↦ by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hh]
        · simp [mul_div_cancel₀ _ hh]
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp [hh]
      map_add' := fun z w ↦ by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp [mul_div_assoc] }
  map_vadd' p v := by
    rcases p with ⟨x, t⟩
    rcases v with ⟨y, s⟩
    ext i; fin_cases i <;> simp [vadd_eq_add] <;> ring

/-- For any nonzero cell size `h ≠ 0`, the space-time Taylor basis
`spaceTimeTaylorBasis M xBar t₀ h` is linearly independent over `ℝ`. -/
theorem linearIndependent_spaceTimeTaylorBasis {M : ℕ} (xBar : EuclideanSpace ℝ (Fin 2))
    (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    LinearIndependent ℝ (spaceTimeTaylorBasis M xBar t₀ h) := by
  let T := scaledShiftedSpaceTimeEquiv xBar t₀ hh
  refine Fintype.linearIndependent_iff.mpr fun g hg α ↦ ?_
  let ffact : MvPolynomial.PrincipalLattice 3 M → ℝ := fun β ↦
    (((β.1 0).factorial : ℝ) * ((β.1 1).factorial : ℝ) * ((β.1 2).factorial : ℝ))⁻¹
  have hffact_ne : ∀ β, ffact β ≠ 0 := fun β ↦
    inv_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  let P : MvPolynomial (Fin 3) ℝ :=
    ∑ β : MvPolynomial.PrincipalLattice 3 M,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β.1) (g β * ffact β)
  have heval : ∀ z : EuclideanSpace ℝ (Fin 2) × ℝ, MvPolynomial.eval (T z) P = 0 := fun z ↦ by
    have htz : (∑ β : MvPolynomial.PrincipalLattice 3 M,
        g β • spaceTimeTaylorBasis M xBar t₀ h β) z = 0 := congrFun hg z
    rw [Finset.sum_apply] at htz
    rw [← htz]
    simp only [P, map_sum, MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul,
      spaceTimeTaylorBasis_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    have hT0 : T z 0 = (z.1 0 - xBar 0) / h := rfl
    have hT1 : T z 1 = (z.1 1 - xBar 1) / h := rfl
    have hT2 : T z 2 = (z.2 - t₀) / h := rfl
    simp only [Finsupp.coe_equivFunOnFinite_symm, hT0, hT1, hT2, div_pow, ffact]
    ring
  have hP0 : P = 0 := MvPolynomial.funext fun y ↦ by
    simpa only [map_zero] using T.apply_symm_apply y ▸ heval (T.symm y)
  have hinj : Function.Injective
      (fun β : MvPolynomial.PrincipalLattice 3 M ↦ Finsupp.equivFunOnFinite.symm β.1) :=
    (Finsupp.equivFunOnFinite.symm).injective.comp Subtype.val_injective
  have hcoeff : (∑ β : MvPolynomial.PrincipalLattice 3 M,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β.1) (g β * ffact β)).coeff
        (Finsupp.equivFunOnFinite.symm α.1) = 0 :=
    congrArg (fun p : MvPolynomial (Fin 3) ℝ ↦
      p.coeff (Finsupp.equivFunOnFinite.symm α.1)) hP0
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α] at hcoeff
  · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right (hffact_ne α)
  · intro β _ hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ False.elim ((hinj.ne hne) h)]
  · intro habs; exact False.elim (habs (Finset.mem_univ α))

/-- For any nonzero cell size `h ≠ 0`, `spaceTimeTaylorBasis M xBar t₀ h` spans the entire
space-time polynomial space `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M`. -/
theorem span_spaceTimeTaylorBasis {M : ℕ} (xBar : EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    Submodule.span ℝ (Set.range (spaceTimeTaylorBasis M xBar t₀ h)) =
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr
      (spaceTimeTaylorBasis_mem_polyFunSubmodule M xBar t₀ h))) ?_
  rw [finrank_span_eq_card (linearIndependent_spaceTimeTaylorBasis xBar t₀ hh),
    card_principalLattice_three, spaceTimeBasisDim_eq_finrank_spaceTime]

/-- Positive definiteness of the space-time $L^2$ Gram matrix (`\eqref{eq:proj}`) in the space-time
Taylor basis `spaceTimeTaylorBasisFin M xBar t₀ h` on `S.closedInterior × [t₀, t₁]`. -/
theorem posDef_spaceTimeGramMatrix_taylorBasis (M : ℕ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (xBar : EuclideanSpace ℝ (Fin 2)) {t₀ t₁ h : ℝ} (ht : t₀ < t₁) (hh : h ≠ 0) :
    (spaceTimeGramMatrix (spaceTimeTaylorBasisFin M xBar t₀ h) S.closedInterior t₀ t₁).PosDef :=
  posDef_spaceTimeGramMatrix
    (fun _ ↦ spaceTimeTaylorBasis_mem_polyFunSubmodule M xBar t₀ h _)
    ((linearIndependent_spaceTimeTaylorBasis xBar t₀ hh).comp _
      (Fintype.equivFin (MvPolynomial.PrincipalLattice 3 M)).symm.injective)
    S.isCompact_closedInterior (nonempty_interior_simplex_closedInterior S) ht

/-- Unique solvability of the space-time $L^2$-projection `\eqref{eq:proj}` in the space-time
Taylor basis `spaceTimeTaylorBasisFin M xBar t₀ h` on `S.closedInterior × [t₀, t₁]`. -/
theorem existsUnique_spaceTimeL2Proj_taylorBasis (M : ℕ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (xBar : EuclideanSpace ℝ (Fin 2)) {t₀ t₁ h : ℝ} (ht : t₀ < t₁) (hh : h ≠ 0)
    (V : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    ∃! vHat : Fin (Fintype.card (MvPolynomial.PrincipalLattice 3 M)) → ℝ,
      spaceTimeGramMatrix (spaceTimeTaylorBasisFin M xBar t₀ h) S.closedInterior t₀ t₁ *ᵥ vHat =
        spaceTimeL2ProjRhs (spaceTimeTaylorBasisFin M xBar t₀ h) S.closedInterior t₀ t₁ V :=
  existsUnique_spaceTimeL2Proj
    (fun _ ↦ spaceTimeTaylorBasis_mem_polyFunSubmodule M xBar t₀ h _)
    ((linearIndependent_spaceTimeTaylorBasis xBar t₀ hh).comp _
      (Fintype.equivFin (MvPolynomial.PrincipalLattice 3 M)).symm.injective)
    S.isCompact_closedInterior (nonempty_interior_simplex_closedInterior S) ht V

end SpaceTimeTaylorBasis

/-! ### 2. Local Weak Space-Time Predictor (`\eqref{eq:predictor2}`) -/

section LocalWeakPredictor

/-- Partial time derivative $\partial_t f(\mathbf{x}, t)$ of a space-time scalar field. -/
def timeDeriv (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : ℝ :=
  deriv (fun s ↦ f (x, s)) t

theorem timeDeriv_def (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : timeDeriv f x t = deriv (fun s ↦ f (x, s)) t := rfl

/-- The time derivative `fun z ↦ timeDeriv f z.1 z.2` of any space-time polynomial
`f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M` lies in the same polynomial space
(with degree reduced by at least one). -/
theorem timeDeriv_polyFunSubmodule_mem {M : ℕ} {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M) :
    (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ timeDeriv f z.1 z.2) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M := by
  rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv spaceTimeCoordEquiv] at hf ⊢
  obtain ⟨p, hp, hfp⟩ := hf
  have hp_deg : (MvPolynomial.pderiv (2 : Fin 3) p).totalDegree ≤ M :=
    (MvPolynomial.totalDegree_pderiv_le 2 p).trans
      ((Nat.sub_le _ 1).trans ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp))
  refine ⟨MvPolynomial.pderiv 2 p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp_deg,
    fun z ↦ ?_⟩
  rcases z with ⟨x, t⟩
  have hup : ∀ w : ℝ, spaceTimeCoordEquiv (x, w) =
      Function.update (spaceTimeCoordEquiv (x, 0)) 2 w := fun w ↦ by
    ext i; fin_cases i <;> rfl
  have hfun : (fun w ↦ f (x, w)) =
      fun w ↦ MvPolynomial.eval (Function.update (spaceTimeCoordEquiv (x, 0)) 2 w) p :=
    funext fun w ↦ by rw [hfp (x, w), hup w]
  rw [timeDeriv_def, hfun, (MvPolynomial.hasDerivAt_eval_update p _ 2 t).deriv, ← hup t]

private lemma spaceTimeSlice_mem_polyFunSubmodule {M : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M) (t₀ : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x, t₀)) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) M := by
  rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv spaceTimeCoordEquiv] at hf
  obtain ⟨p, hp, hfp⟩ := hf
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  let sub : Fin 3 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C t₀]
  have hsub : ∀ i : Fin 3, (sub i).totalDegree ≤ 1 := fun i ↦ by
    fin_cases i
    · exact (MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 2)).le
    · exact (MvPolynomial.totalDegree_X (R := ℝ) (1 : Fin 2)).le
    · change (MvPolynomial.C t₀ : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
      rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
  refine ⟨MvPolynomial.aeval sub p, MvPolynomial.aeval_mem_restrictTotalDegree hsub hp, fun x ↦ ?_⟩
  rw [hfp (x, t₀), ← MvPolynomial.aeval_eq_eval x.ofLp, MvPolynomial.comp_aeval_apply]
  simp_rw [MvPolynomial.aeval_eq_eval]
  have hv : spaceTimeCoordEquiv (x, t₀) = fun i ↦ MvPolynomial.eval x.ofLp (sub i) := by
    ext i
    fin_cases i <;> simp [sub, spaceTimeCoordEquiv_apply]
  rw [hv]

/-- Linear left-hand side space-time predictor bilinear pairing (`\eqref{eq:predictor2}`, line 412):
$\int_K \theta(\mathbf{x}, t_1)\, q(\mathbf{x}, t_1)\,\mathrm{d}\mathbf{x} -
\int_{t_0}^{t_1} \int_K \partial_t \theta(\mathbf{x}, t)\, q(\mathbf{x}, t)\,
\mathrm{d}\mathbf{x}\,\mathrm{d}t$. -/
def spaceTimePredictorBilin (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ)
    (θ q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : ℝ :=
  (∫ x in K, θ (x, t₁) * q (x, t₁)) -
    ∫ t in t₀..t₁, ∫ x in K, timeDeriv θ x t * q (x, t)

/-- Space-time predictor stiffness matrix $(K_1 - K_\tau)_{k, \ell} =
\mathrm{spaceTimePredictorBilin}\, K\, t_0\, t_1\, \theta_k\, \theta_\ell$ associated with
`\eqref{eq:predictor2}`. -/
def spaceTimePredictorMatrix {ι : Type*} (θ : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ spaceTimePredictorBilin K t₀ t₁ (θ k) (θ l)

/-- Initial-time trace pairing $\int_K \theta(\mathbf{x}, t_0)
u_0(\mathbf{x})\,\mathrm{d}\mathbf{x}$ in `\eqref{eq:predictor2}`. -/
def spaceTimeInitialPairing (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (u0 : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in K, θ (x, t₀) * u0 x

/-- Full local space-time weak predictor residual for conservative component `c`
(`\eqref{eq:predictor2}`, line 412):
$\langle \theta, q_c \rangle_{\mathrm{pred}} - \langle \theta(\cdot, t_0), u_{0,c} \rangle_K +
\int_{t_0}^{t_1} \int_K \theta (\nabla \cdot \mathcal{F}(q))_c -
\int_{t_0}^{t_1} \int_K \theta \mathcal{S}_c$. -/
def spaceTimeWeakPredictorResidual (γ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (q u0 src : EuclideanSpace ℝ (Fin 2) × ℝ → Fin 4 → ℝ) (c : Fin 4) : ℝ :=
  spaceTimePredictorBilin K t₀ t₁ θ (fun z ↦ q z c) -
    spaceTimeInitialPairing K t₀ θ (fun x ↦ u0 (x, t₀) c) +
    (∫ t in t₀..t₁, ∫ x in K, θ (x, t) *
      (fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, t))) x (EuclideanSpace.single 0 1) c +
        fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, t))) x (EuclideanSpace.single 1 1) c)) -
    ∫ t in t₀..t₁, ∫ x in K, θ (x, t) * src (x, t) c

theorem spaceTimePredictorBilin_def (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ)
    (θ q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    spaceTimePredictorBilin K t₀ t₁ θ q =
      (∫ x in K, θ (x, t₁) * q (x, t₁)) -
        ∫ t in t₀..t₁, ∫ x in K, timeDeriv θ x t * q (x, t) := rfl

theorem spaceTimePredictorMatrix_def {ι : Type*} (θ : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) :
    spaceTimePredictorMatrix θ K t₀ t₁ =
      Matrix.of fun k l ↦ spaceTimePredictorBilin K t₀ t₁ (θ k) (θ l) := rfl

@[simp, grind =]
theorem spaceTimePredictorMatrix_apply {ι : Type*} (θ : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) (k l : ι) :
    spaceTimePredictorMatrix θ K t₀ t₁ k l =
      spaceTimePredictorBilin K t₀ t₁ (θ k) (θ l) := rfl

theorem spaceTimeInitialPairing_def (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (u0 : EuclideanSpace ℝ (Fin 2) → ℝ) :
    spaceTimeInitialPairing K t₀ θ u0 = ∫ x in K, θ (x, t₀) * u0 x := rfl

theorem spaceTimeWeakPredictorResidual_def (γ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 2)))
    (t₀ t₁ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (q u0 src : EuclideanSpace ℝ (Fin 2) × ℝ → Fin 4 → ℝ) (c : Fin 4) :
    spaceTimeWeakPredictorResidual γ K t₀ t₁ θ q u0 src c =
      spaceTimePredictorBilin K t₀ t₁ θ (fun z ↦ q z c) -
        spaceTimeInitialPairing K t₀ θ (fun x ↦ u0 (x, t₀) c) +
        (∫ t in t₀..t₁, ∫ x in K, θ (x, t) *
          (fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, t))) x (EuclideanSpace.single 0 1) c +
            fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, t))) x (EuclideanSpace.single 1 1) c)) -
        ∫ t in t₀..t₁, ∫ x in K, θ (x, t) * src (x, t) c := rfl

private lemma hasDerivAt_slice_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hxt : (x, t) ∈ Ω) :
    HasDerivAt (fun w ↦ f (x, w)) (fderiv ℝ f (x, t) (0, 1)) t := by
  have hf_diff : DifferentiableAt ℝ f (x, t) :=
    ((hf (x, t) hxt).contDiffAt (hΩ.mem_nhds hxt)).differentiableAt one_ne_zero
  have hfd := hf_diff.hasFDerivAt.comp t
    ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))
  simpa [Function.comp_def] using hfd.hasDerivAt

private lemma continuousOn_timeDeriv_of_contDiffOn {K : Set (EuclideanSpace ℝ (Fin 2))}
    {t₀ t₁ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω)
    (hKΩ : K ×ˢ Set.Icc t₀ t₁ ⊆ Ω) {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ timeDeriv f p.2 p.1)
      (Set.Icc t₀ t₁ ×ˢ K) := by
  have hmap : Set.MapsTo Prod.swap (Set.Icc t₀ t₁ ×ˢ K) Ω := fun _ hp ↦ hKΩ ⟨hp.2, hp.1⟩
  have hfd_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ f (p.2, p.1) (0, 1)) (Set.Icc t₀ t₁ ×ˢ K) :=
    ((ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).continuous.comp_continuousOn
      ((hf.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).comp
        continuous_swap.continuousOn hmap)).congr fun p hp ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
      change fderiv ℝ f (p.2, p.1) (0, 1) = fderivWithin ℝ f Ω p.swap (0, 1)
      rw [Prod.swap, fderivWithin_of_isOpen hΩ (hKΩ ⟨hp.2, hp.1⟩)]
  refine hfd_cont.congr fun p hp ↦ ?_
  rw [timeDeriv_def, (hasDerivAt_slice_of_contDiffOn hΩ hf (hKΩ ⟨hp.2, hp.1⟩)).deriv]

/-- **Temporal integration by parts on `K × [t₀, t₁]`**: for any compact `K`, `t₀ ≤ t₁`, and
$C^1$ functions `θ, q` on an open neighborhood `Ω` of `K ×ˢ Set.Icc t₀ t₁`,
`spaceTimePredictorBilin K t₀ t₁ θ q - ∫_K θ(x, t₀) q(x, t₀) = ∫_{t₀}^{t₁} ∫_K θ ∂_t q`. -/
theorem spaceTimePredictorBilin_ibp {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω)
    (hKΩ : K ×ˢ Set.Icc t₀ t₁ ⊆ Ω) {θ q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hθ : ContDiffOn ℝ 1 θ Ω) (hq : ContDiffOn ℝ 1 q Ω) :
    spaceTimePredictorBilin K t₀ t₁ θ q -
        spaceTimeInitialPairing K t₀ θ (fun x ↦ q (x, t₀)) =
      ∫ t in t₀..t₁, ∫ x in K, θ (x, t) * timeDeriv q x t := by
  have hθ_d : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ K → ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun w ↦ θ (x, w)) (timeDeriv θ x s) s := fun x hx s hs ↦ by
    have h := hasDerivAt_slice_of_contDiffOn hΩ hθ (hKΩ ⟨hx, hs⟩)
    rwa [timeDeriv_def, h.deriv]
  have hq_d : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ K → ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun w ↦ q (x, w)) (timeDeriv q x s) s := fun x hx s hs ↦ by
    have h := hasDerivAt_slice_of_contDiffOn hΩ hq (hKΩ ⟨hx, hs⟩)
    rwa [timeDeriv_def, h.deriv]
  have hθ_dt_cont := continuousOn_timeDeriv_of_contDiffOn hΩ hKΩ hθ
  have hq_dt_cont := continuousOn_timeDeriv_of_contDiffOn hΩ hKΩ hq
  have hmapΩ : Set.MapsTo Prod.swap (Set.Icc t₀ t₁ ×ˢ K) Ω := fun _ hp ↦ hKΩ ⟨hp.2, hp.1⟩
  have hθ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ θ (p.2, p.1))
      (Set.Icc t₀ t₁ ×ˢ K) := hθ.continuousOn.comp continuous_swap.continuousOn hmapΩ
  have hq_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q (p.2, p.1))
      (Set.Icc t₀ t₁ ×ˢ K) := hq.continuousOn.comp continuous_swap.continuousOn hmapΩ
  have hftc : ∀ x ∈ K,
      (∫ t in t₀..t₁, timeDeriv θ x t * q (x, t)) +
        ∫ t in t₀..t₁, θ (x, t) * timeDeriv q x t =
      θ (x, t₁) * q (x, t₁) - θ (x, t₀) * q (x, t₀) := fun x hx ↦ by
    have hmap : Set.MapsTo (fun t : ℝ ↦ (t, x)) (Set.Icc t₀ t₁) (Set.Icc t₀ t₁ ×ˢ K) :=
      fun t ht_mem ↦ ⟨ht_mem, hx⟩
    have hi1 : IntervalIntegrable (fun t ↦ timeDeriv θ x t * q (x, t)) volume t₀ t₁ :=
      ((hθ_dt_cont.mul hq_cont).comp (continuous_id.prodMk continuous_const).continuousOn hmap
        ).intervalIntegrable_of_Icc ht
    have hi2 : IntervalIntegrable (fun t ↦ θ (x, t) * timeDeriv q x t) volume t₀ t₁ :=
      ((hθ_cont.mul hq_dt_cont).comp (continuous_id.prodMk continuous_const).continuousOn hmap
        ).intervalIntegrable_of_Icc ht
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht_mem ↦ (hθ_d x hx t (Set.uIcc_of_le ht ▸ ht_mem)).mul
        (hq_d x hx t (Set.uIcc_of_le ht ▸ ht_mem))) (hi1.add hi2)
  have hint1 : Integrable (Function.uncurry fun t x ↦ timeDeriv θ x t * q (x, t))
      ((volume.restrict (Set.Ioc t₀ t₁)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact ((hθ_dt_cont.mul hq_cont).integrableOn_compact (isCompact_Icc.prod hK)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)
  have hint2 : Integrable (Function.uncurry fun t x ↦ θ (x, t) * timeDeriv q x t)
      ((volume.restrict (Set.Ioc t₀ t₁)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact ((hθ_cont.mul hq_dt_cont).integrableOn_compact (isCompact_Icc.prod hK)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)
  have hswap1 : ∫ t in t₀..t₁, ∫ x in K, timeDeriv θ x t * q (x, t) =
      ∫ x in K, ∫ t in t₀..t₁, timeDeriv θ x t * q (x, t) := by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hint1
  have hswap2 : ∫ t in t₀..t₁, ∫ x in K, θ (x, t) * timeDeriv q x t =
      ∫ x in K, ∫ t in t₀..t₁, θ (x, t) * timeDeriv q x t := by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hint2
  have hk1 : IntegrableOn (fun x ↦ ∫ t in t₀..t₁, timeDeriv θ x t * q (x, t)) K := by
    simp_rw [intervalIntegral.integral_of_le ht]; exact hint1.integral_prod_right
  have hk2 : IntegrableOn (fun x ↦ ∫ t in t₀..t₁, θ (x, t) * timeDeriv q x t) K := by
    simp_rw [intervalIntegral.integral_of_le ht]; exact hint2.integral_prod_right
  have hk_end1 : IntegrableOn (fun x ↦ θ (x, t₁) * q (x, t₁)) K :=
    ((hθ_cont.mul hq_cont).comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨⟨ht, le_rfl⟩, hx⟩).integrableOn_compact hK
  have hk_end0 : IntegrableOn (fun x ↦ θ (x, t₀) * q (x, t₀)) K :=
    ((hθ_cont.mul hq_cont).comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨⟨le_rfl, ht⟩, hx⟩).integrableOn_compact hK
  rw [spaceTimePredictorBilin_def, spaceTimeInitialPairing_def, hswap1, hswap2]
  have hcomb : (∫ x in K, ∫ t in t₀..t₁, timeDeriv θ x t * q (x, t)) +
      (∫ x in K, ∫ t in t₀..t₁, θ (x, t) * timeDeriv q x t) =
      (∫ x in K, θ (x, t₁) * q (x, t₁)) - ∫ x in K, θ (x, t₀) * q (x, t₀) := by
    rw [← integral_add hk1 hk2, ← integral_sub hk_end1 hk_end0]
    exact setIntegral_congr_fun hK.measurableSet hftc
  linarith

private lemma contDiffOn_eulerFlux_st {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → Fin 4 → ℝ}
    (hU : ContDiffOn ℝ 1 U Ω) (hρ : ∀ z ∈ Ω, U z 0 ≠ 0) :
    ContDiffOn ℝ 1 (fun z ↦ eulerFluxX γ (U z)) Ω ∧
      ContDiffOn ℝ 1 (fun z ↦ eulerFluxY γ (U z)) Ω := by
  have hcomp : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun z ↦ U z i) Ω := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.comp_contDiffOn hU
  have h0 := hcomp 0
  have h1 := hcomp 1
  have h2 := hcomp 2
  have h3 := hcomp 3
  have hdiv : ∀ (f g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ),
      ContDiffOn ℝ 1 f Ω → ContDiffOn ℝ 1 g Ω → (∀ z ∈ Ω, g z ≠ 0) →
      ContDiffOn ℝ 1 (fun z ↦ f z / g z) Ω := fun f g hf hg hg0 ↦ by
    rw [show (fun z ↦ f z / g z) = fun z ↦ f z * (g z)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
    exact hf.mul (hg.fun_inv hg0)
  have hp : ContDiffOn ℝ 1 (fun z ↦ pressure γ (U z)) Ω := by
    have hke : ContDiffOn ℝ 1 (fun z ↦ kineticEnergy (U z)) Ω := by
      have hfun : (fun z ↦ kineticEnergy (U z)) =
          fun z ↦ ((U z 1) ^ 2 + (U z 2) ^ 2) / (2 * U z 0) :=
        funext fun z ↦ kineticEnergy_def (U z)
      rw [hfun]
      exact hdiv _ _ ((h1.pow 2).add (h2.pow 2)) (contDiffOn_const.mul h0)
        (fun z hz ↦ mul_ne_zero two_ne_zero (hρ z hz))
    have hpfun : (fun z ↦ pressure γ (U z)) =
        fun z ↦ (γ - 1) * (U z 3 - kineticEnergy (U z)) :=
      funext fun z ↦ pressure_def γ (U z)
    rw [hpfun]
    exact contDiffOn_const.mul (h3.sub hke)
  rw [contDiffOn_pi, contDiffOn_pi]
  constructor <;> intro c <;> fin_cases c
  · simpa [eulerFluxX_zero] using h1
  · simpa [eulerFluxX_one] using (hdiv _ _ (h1.mul h1) h0 hρ).add hp
  · simpa [eulerFluxX_two] using hdiv _ _ (h1.mul h2) h0 hρ
  · simpa [eulerFluxX_three] using hdiv _ _ ((h3.add hp).mul h1) h0 hρ
  · simpa [eulerFluxY_zero] using h2
  · simpa [eulerFluxY_one] using hdiv _ _ (h2.mul h1) h0 hρ
  · simpa [eulerFluxY_two] using (hdiv _ _ (h2.mul h2) h0 hρ).add hp
  · simpa [eulerFluxY_three] using hdiv _ _ ((h3.add hp).mul h2) h0 hρ

private lemma continuousOn_flux_partial_st {K : Set (EuclideanSpace ℝ (Fin 2))}
    {t₀ t₁ : ℝ} {Ω_st : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ_st : IsOpen Ω_st)
    (hsub : K ×ˢ Set.Icc t₀ t₁ ⊆ Ω_st)
    {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {U : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hF_cd : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F (U z.2 z.1)) Ω_st)
    (e : EuclideanSpace ℝ (Fin 2)) (c : Fin 4) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        fderiv ℝ (fun y ↦ F (U z.2 y)) z.1 e c)
      (K ×ˢ Set.Icc t₀ t₁) := by
  have hslice : ∀ x ∈ K, ∀ t ∈ Set.Icc t₀ t₁,
      fderiv ℝ (fun y ↦ F (U t y)) x e =
        fderiv ℝ (fun z ↦ F (U z.2 z.1)) (x, t) (e, 0) := fun x hx t ht_mem ↦ by
    have hfd : DifferentiableAt ℝ (fun z ↦ F (U z.2 z.1)) (x, t) :=
      ((hF_cd (x, t) (hsub ⟨hx, ht_mem⟩)).contDiffAt
        (hΩ_st.mem_nhds (hsub ⟨hx, ht_mem⟩))).differentiableAt one_ne_zero
    have hc := hfd.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
    rw [show (fun y ↦ F (U t y)) = (fun z ↦ F (U z.2 z.1)) ∘ (fun y ↦ (id y, t)) from rfl,
      hc.fderiv]
    rfl
  let ev := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c).comp
    (ContinuousLinearMap.apply ℝ (Fin 4 → ℝ) (e, (0 : ℝ)))
  have hfd_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      fderiv ℝ (fun w ↦ F (U w.2 w.1)) z (e, 0) c) (K ×ˢ Set.Icc t₀ t₁) :=
    (ev.continuous.comp_continuousOn
      (hF_cd.continuousOn_fderivWithin hΩ_st.uniqueDiffOn le_rfl)).mono hsub
      |>.congr fun z hz ↦ by
        simp only [ev, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
          fderivWithin_of_isOpen hΩ_st (hsub hz)]
  exact hfd_cont.congr fun z hz ↦ by rw [hslice z.1 hz.1 z.2 hz.2]

/-- **Exact consistency of the local space-time weak predictor `\eqref{eq:predictor2}`**: when
`(U, src)` solves `SatisfiesEuler2DAt γ U src t x` on `S.closedInterior × [t₀, t₁]` inside an open
space-time neighborhood `Ω_st` where `(x, t) ↦ U t x` is $C^1$ with nonzero density, the weak
predictor residual vanishes for every $C^1$ test function `θ`. -/
theorem spaceTimeWeakPredictor_exact_of_satisfiesEuler2DAt {γ : ℝ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Ω_st : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ_st : IsOpen Ω_st)
    (hsub : S.closedInterior ×ˢ Set.Icc t₀ t₁ ⊆ Ω_st)
    {U src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hU_cd : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ U z.2 z.1) Ω_st)
    (hρ : ∀ z ∈ Ω_st, U z.2 z.1 0 ≠ 0)
    (hpde : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ S.closedInterior, SatisfiesEuler2DAt γ U src t x)
    {θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hθ : ContDiffOn ℝ 1 θ Ω_st) (c : Fin 4) :
    spaceTimeWeakPredictorResidual γ S.closedInterior t₀ t₁ θ
        (fun z ↦ U z.2 z.1) (fun z ↦ U z.2 z.1) (fun z ↦ src z.2 z.1) c = 0 := by
  let q : EuclideanSpace ℝ (Fin 2) × ℝ → Fin 4 → ℝ := fun z ↦ U z.2 z.1
  have hqc_cd : ContDiffOn ℝ 1 (fun z ↦ q z c) Ω_st :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c).contDiff.comp_contDiffOn hU_cd
  have hibp := spaceTimePredictorBilin_ibp S.isCompact_closedInterior ht hΩ_st hsub hθ hqc_cd
  have hflux_cd := contDiffOn_eulerFlux_st (γ := γ) hU_cd hρ
  have hdt_cont : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ timeDeriv (fun w ↦ q w c) z.1 z.2)
      (S.closedInterior ×ˢ Set.Icc t₀ t₁) :=
    (continuousOn_timeDeriv_of_contDiffOn hΩ_st hsub hqc_cd).comp continuous_swap.continuousOn
      fun _ hz ↦ ⟨hz.2, hz.1⟩
  have hdivx_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, z.2))) z.1 (EuclideanSpace.single 0 1) c)
      (S.closedInterior ×ˢ Set.Icc t₀ t₁) :=
    continuousOn_flux_partial_st hΩ_st hsub hflux_cd.1 (EuclideanSpace.single 0 1) c
  have hdivy_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, z.2))) z.1 (EuclideanSpace.single 1 1) c)
      (S.closedInterior ×ˢ Set.Icc t₀ t₁) :=
    continuousOn_flux_partial_st hΩ_st hsub hflux_cd.2 (EuclideanSpace.single 1 1) c
  have hpde_pt : ∀ z ∈ S.closedInterior ×ˢ Set.Icc t₀ t₁,
      timeDeriv (fun w ↦ q w c) z.1 z.2 +
        (fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, z.2))) z.1 (EuclideanSpace.single 0 1) c +
          fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, z.2))) z.1 (EuclideanSpace.single 1 1) c) =
      src z.2 z.1 c := fun z hz ↦ by
    have hp := hpde z.2 hz.2 z.1 hz.1
    have hc := congrFun hp.2.2.2 c
    simp only [Pi.add_apply] at hc
    have hdt : timeDeriv (fun w ↦ q w c) z.1 z.2 = deriv (fun s ↦ U s z.1) z.2 c := by
      rw [timeDeriv_def, deriv_apply_fin4 hp.1 c]
    rw [hdt]
    linear_combination hc
  have hθ_cont : ContinuousOn θ (S.closedInterior ×ˢ Set.Icc t₀ t₁) := hθ.continuousOn.mono hsub
  have hsrc_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      θ z * src z.2 z.1 c) (S.closedInterior ×ˢ Set.Icc t₀ t₁) :=
    (hθ_cont.mul (hdt_cont.add (hdivx_cont.add hdivy_cont))).congr fun z hz ↦ by
      simp only [Pi.mul_apply, Pi.add_apply]
      rw [hpde_pt z hz]
  have hint_dt : IntervalIntegrable
      (fun t ↦ ∫ x in S.closedInterior, θ (x, t) * timeDeriv (fun w ↦ q w c) x t)
      volume t₀ t₁ :=
    intervalIntegrable_setIntegral_of_continuousOn S.isCompact_closedInterior ht
      (hθ_cont.mul hdt_cont)
  have hint_div : IntervalIntegrable
      (fun t ↦ ∫ x in S.closedInterior, θ (x, t) *
        (fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, t))) x (EuclideanSpace.single 0 1) c +
          fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, t))) x (EuclideanSpace.single 1 1) c))
      volume t₀ t₁ :=
    intervalIntegrable_setIntegral_of_continuousOn S.isCompact_closedInterior ht
      (hθ_cont.mul (hdivx_cont.add hdivy_cont))
  have hint_src : IntervalIntegrable
      (fun t ↦ ∫ x in S.closedInterior, θ (x, t) * src t x c) volume t₀ t₁ :=
    intervalIntegrable_setIntegral_of_continuousOn S.isCompact_closedInterior ht hsrc_cont
  rw [spaceTimeWeakPredictorResidual_def]
  change (spaceTimePredictorBilin S.closedInterior t₀ t₁ θ (fun z ↦ q z c) -
      spaceTimeInitialPairing S.closedInterior t₀ θ (fun x ↦ q (x, t₀) c)) +
      (∫ t in t₀..t₁, ∫ x in S.closedInterior, θ (x, t) *
        (fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, t))) x (EuclideanSpace.single 0 1) c +
          fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, t))) x (EuclideanSpace.single 1 1) c)) -
      ∫ t in t₀..t₁, ∫ x in S.closedInterior, θ (x, t) * src t x c = 0
  rw [hibp, ← intervalIntegral.integral_add hint_dt hint_div,
    ← intervalIntegral.integral_sub (hint_dt.add hint_div) hint_src]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
  intro t ht_mem
  have ht_icc : t ∈ Set.Icc t₀ t₁ := Set.uIcc_of_le ht ▸ ht_mem
  have h1 : IntegrableOn (fun x ↦ θ (x, t) * timeDeriv (fun w ↦ q w c) x t)
      S.closedInterior :=
    ((hθ_cont.mul hdt_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ht_icc⟩).integrableOn_compact S.isCompact_closedInterior
  have h2 : IntegrableOn (fun x ↦ θ (x, t) *
      (fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, t))) x (EuclideanSpace.single 0 1) c +
        fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, t))) x (EuclideanSpace.single 1 1) c))
      S.closedInterior :=
    ((hθ_cont.mul (hdivx_cont.add hdivy_cont)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ht_icc⟩).integrableOn_compact S.isCompact_closedInterior
  have h3 : IntegrableOn (fun x ↦ θ (x, t) * src t x c) S.closedInterior :=
    (hsrc_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ht_icc⟩).integrableOn_compact S.isCompact_closedInterior
  have h12 : IntegrableOn (fun x ↦ θ (x, t) * timeDeriv (fun w ↦ q w c) x t +
      θ (x, t) * (fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, t))) x (EuclideanSpace.single 0 1) c +
        fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, t))) x (EuclideanSpace.single 1 1) c))
      S.closedInterior := h1.add h2
  have hzero_x : ∀ x ∈ S.closedInterior,
      (θ (x, t) * timeDeriv (fun w ↦ q w c) x t +
        θ (x, t) * (fderiv ℝ (fun y ↦ eulerFluxX γ (q (y, t))) x (EuclideanSpace.single 0 1) c +
          fderiv ℝ (fun y ↦ eulerFluxY γ (q (y, t))) x (EuclideanSpace.single 1 1) c)) -
        θ (x, t) * src t x c = 0 := fun x hx ↦ by
    rw [← mul_add, hpde_pt (x, t) ⟨hx, ht_icc⟩, sub_self]
  dsimp only
  rw [← integral_add h1 h2, ← integral_sub h12 h3,
    setIntegral_congr_fun S.isCompact_closedInterior.measurableSet hzero_x, integral_zero]

/-- **Temporal boundary energy identity** for `spaceTimePredictorBilin`: for any compact `K`,
`t₀ ≤ t₁`, and $C^1$ `q` on an open neighborhood `Ω` of `K ×ˢ Set.Icc t₀ t₁`,
`spaceTimePredictorBilin K t₀ t₁ q q = (1 / 2) * (∫_K q(x, t₁)^2 + ∫_K q(x, t₀)^2)`. -/
theorem spaceTimePredictorBilin_self_eq {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω)
    (hKΩ : K ×ˢ Set.Icc t₀ t₁ ⊆ Ω) {q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q Ω) :
    spaceTimePredictorBilin K t₀ t₁ q q =
      (1 / 2 : ℝ) * ((∫ x in K, q (x, t₁) ^ 2) + ∫ x in K, q (x, t₀) ^ 2) := by
  have hibp := spaceTimePredictorBilin_ibp hK ht hΩ hKΩ hq hq
  rw [spaceTimePredictorBilin_def] at hibp ⊢
  rw [spaceTimeInitialPairing_def] at hibp
  have hcomm : (∫ t in t₀..t₁, ∫ x in K, timeDeriv q x t * q (x, t)) =
      ∫ t in t₀..t₁, ∫ x in K, q (x, t) * timeDeriv q x t :=
    intervalIntegral.integral_congr fun _ _ ↦
      setIntegral_congr_fun hK.measurableSet fun _ _ ↦ mul_comm _ _
  have hsq1 : (fun x ↦ q (x, t₁) * q (x, t₁)) = fun x ↦ q (x, t₁) ^ 2 :=
    funext fun x ↦ (sq (q (x, t₁))).symm
  have hsq0 : (fun x ↦ q (x, t₀) * q (x, t₀)) = fun x ↦ q (x, t₀) ^ 2 :=
    funext fun x ↦ (sq (q (x, t₀))).symm
  rw [hsq1, hsq0] at hibp
  rw [hsq1]
  linarith

/-- **Unconditional injectivity of `spaceTimePredictorBilin`**: on any compact spatial cell `K`
with nonempty interior and any nondegenerate time step `t₀ < t₁`, a space-time polynomial
`q ∈ Module.polyFunSubmodule _ M` orthogonal to all `θ ∈ Module.polyFunSubmodule _ M` under
`spaceTimePredictorBilin K t₀ t₁` must vanish identically. -/
theorem eq_zero_of_forall_spaceTimePredictorBilin_eq_zero {M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M)
    (hzero : ∀ θ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M,
      spaceTimePredictorBilin K t₀ t₁ θ q = 0) :
    q = 0 := by
  have hq_cd : ContDiffOn ℝ 1 q Set.univ :=
    ((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hq).contDiff.contDiffOn).of_le le_top
  have hself := spaceTimePredictorBilin_self_eq hK_comp ht.le isOpen_univ (Set.subset_univ _) hq_cd
  rw [hzero q hq] at hself
  have hnn1 : 0 ≤ ∫ x in K, q (x, t₁) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hnn0 : 0 ≤ ∫ x in K, q (x, t₀) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hint0_zero : ∫ x in K, q (x, t₀) ^ 2 = 0 := by linarith
  have hq_cont : Continuous q := poly_prod_continuous_of_mem hq
  have hq0_zero : ∀ x : EuclideanSpace ℝ (Fin 2), q (x, t₀) = 0 := by
    have hslice_mem := spaceTimeSlice_mem_polyFunSubmodule hq t₀
    have hq0_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ q (y, t₀)) :=
      hq_cont.comp (continuous_id.prodMk continuous_const)
    have hint_on_int := eq_zero_on_interior_of_integral_sq_eq_zero hK_comp hq0_cont hint0_zero
    exact fun x ↦ congrFun (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rwa [interior_interior]) hslice_mem hint_on_int) x
  let q_t : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ timeDeriv q z.1 z.2
  have hqt_mem : q_t ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M :=
    timeDeriv_polyFunSubmodule_mem hq
  have hqt_cd : ContDiffOn ℝ 1 q_t Set.univ :=
    ((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hqt_mem).contDiff.contDiffOn).of_le le_top
  have hibp_qt := spaceTimePredictorBilin_ibp hK_comp ht.le isOpen_univ (Set.subset_univ _)
    hqt_cd hq_cd
  have hinit0 : spaceTimeInitialPairing K t₀ q_t (fun x ↦ q (x, t₀)) = 0 := by
    rw [spaceTimeInitialPairing_def]
    simp_rw [hq0_zero, mul_zero, integral_zero]
  rw [hzero q_t hqt_mem, hinit0, sub_zero] at hibp_qt
  have hqt_int_zero : ∫ t in t₀..t₁, ∫ x in K, q_t (x, t) ^ 2 = 0 := by
    have hcongr : ∫ t in t₀..t₁, ∫ x in K, q_t (x, t) ^ 2 =
        ∫ t in t₀..t₁, ∫ x in K, q_t (x, t) * timeDeriv q x t :=
      intervalIntegral.integral_congr fun _ _ ↦
        setIntegral_congr_fun hK_comp.measurableSet fun _ _ ↦ sq _
    rw [hcongr, ← hibp_qt]
  have hqt_cont : Continuous q_t := poly_prod_continuous_of_mem hqt_mem
  have hqt_prod_zero : ∫ z in K ×ˢ Set.Icc t₀ t₁, q_t z ^ 2 ∂spaceTimeVolume = 0 := by
    have hint_st : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q_t (p.2, p.1) ^ 2)
        ((volume.restrict (Set.Ioc t₀ t₁)).prod (volume.restrict K)) := by
      rw [Measure.prod_restrict]
      exact (((hqt_cont.comp continuous_swap).pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod hK_comp)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)
    have hprod_eq : ∫ z in K ×ˢ Set.Ioc t₀ t₁, q_t z ^ 2 ∂spaceTimeVolume =
        ∫ t in t₀..t₁, ∫ x in K, q_t (x, t) ^ 2 := by
      rw [← Measure.prod_restrict,
        integral_prod_symm (fun z ↦ q_t z ^ 2) hint_st.swap,
        intervalIntegral.integral_of_le ht.le]
    have hnull : spaceTimeVolume (K ×ˢ {t₀}) = 0 := by
      change (volume.prod volume) (K ×ˢ {t₀}) = 0
      rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hset_ae : K ×ˢ Set.Ioc t₀ t₁ =ᵐ[spaceTimeVolume] K ×ˢ Set.Icc t₀ t₁ := by
      have hun : K ×ˢ Set.Icc t₀ t₁ = (K ×ˢ Set.Ioc t₀ t₁) ∪ (K ×ˢ {t₀}) := by
        ext ⟨x, t⟩
        simp only [Set.mem_prod, Set.mem_Icc, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, ht0, ht1⟩ ↦ by
            rcases eq_or_lt_of_le ht0 with rfl | hlt
            · exact Or.inr ⟨hx, rfl⟩
            · exact Or.inl ⟨hx, hlt, ht1⟩,
          fun h ↦ h.elim (fun ⟨hx, h0, h1⟩ ↦ ⟨hx, h0.le, h1⟩)
            (fun ⟨hx, heq⟩ ↦ ⟨hx, heq ▸ le_rfl, heq ▸ ht.le⟩)⟩
      rw [hun]
      exact (MeasureTheory.union_ae_eq_left_of_ae_eq_empty
        (MeasureTheory.ae_eq_empty.mpr hnull)).symm
    rw [← setIntegral_congr_set hset_ae, hprod_eq, hqt_int_zero]
  have hqt_zero : ∀ z : EuclideanSpace ℝ (Fin 2) × ℝ, q_t z = 0 := by
    let D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := K ×ˢ Set.Icc t₀ t₁
    have hD_comp : IsCompact D := hK_comp.prod isCompact_Icc
    have hD_int : (interior D).Nonempty := by
      rw [interior_prod_eq, interior_Icc]
      exact hK_int.prod ⟨(t₀ + t₁) / 2, by linarith, by linarith⟩
    have h_on_int := eq_zero_on_interior_of_integral_sq_eq_zero hD_comp hqt_cont hqt_prod_zero
    exact fun z ↦ congrFun (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rwa [interior_interior]) hqt_mem h_on_int) z
  ext ⟨x, t⟩
  have hderiv0 : ∀ s : ℝ, HasDerivAt (fun w ↦ q (x, w)) 0 s := fun s ↦ by
    have hd := hasDerivAt_slice_of_contDiffOn isOpen_univ hq_cd (Set.mem_univ (x, s))
    have hz : fderiv ℝ q (x, s) (0, 1) = 0 := by
      have ht0 := hqt_zero (x, s)
      rwa [show q_t (x, s) = timeDeriv q x s from rfl, timeDeriv_def, hd.deriv] at ht0
    rwa [hz] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv0 s) intervalIntegrable_const (a := t₀) (b := t)
  simp only [intervalIntegral.integral_zero] at hftc
  have hsub0 : q (x, t) - q (x, t₀) = 0 := hftc.symm
  rw [hq0_zero x, sub_zero] at hsub0
  exact hsub0

private lemma spaceTimePredictorBilin_sum_right {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hθ_cont : Continuous θ)
    (hdt_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ timeDeriv θ p.2 p.1)
    {q : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hq_cont : ∀ l : ι, Continuous (q l))
    (c : ι → ℝ) :
    spaceTimePredictorBilin K t₀ t₁ θ (∑ l : ι, c l • q l) =
      ∑ l : ι, c l * spaceTimePredictorBilin K t₀ t₁ θ (q l) := by
  let S : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := ∑ l : ι, c l • q l
  have hS_eq : ∀ z, S z = ∑ l : ι, c l * q l z := fun z ↦ by
    simp [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h_end : ∫ x in K, θ (x, t₁) * S (x, t₁) =
      ∑ l : ι, c l * ∫ x in K, θ (x, t₁) * q l (x, t₁) := by
    have hfun : (fun x ↦ θ (x, t₁) * S (x, t₁)) =
        fun x ↦ ∑ l : ι, c l * (θ (x, t₁) * q l (x, t₁)) := by
      ext x; rw [hS_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_l : ∀ l : ι, IntegrableOn (fun x ↦ c l * (θ (x, t₁) * q l (x, t₁))) K := fun l ↦
      ((continuous_const.mul ((hθ_cont.comp (continuous_id.prodMk continuous_const)).mul
        ((hq_cont l).comp (continuous_id.prodMk continuous_const)))).continuousOn
        ).integrableOn_compact hK_comp
    rw [hfun, integral_finsetSum _ fun l _ ↦ hint_l l]
    refine Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  have h_int : ∫ t in t₀..t₁, ∫ x in K, timeDeriv θ x t * S (x, t) =
      ∑ l : ι, c l * ∫ t in t₀..t₁, ∫ x in K, timeDeriv θ x t * q l (x, t) := by
    have hx_eq : ∀ t : ℝ, ∫ x in K, timeDeriv θ x t * S (x, t) =
        ∑ l : ι, c l * ∫ x in K, timeDeriv θ x t * q l (x, t) := fun t ↦ by
      have hfun : (fun x ↦ timeDeriv θ x t * S (x, t)) =
          fun x ↦ ∑ l : ι, c l * (timeDeriv θ x t * q l (x, t)) := by
        ext x; rw [hS_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hint_l : ∀ l : ι,
          IntegrableOn (fun x ↦ c l * (timeDeriv θ x t * q l (x, t))) K := fun l ↦
        ((continuous_const.mul ((hdt_cont.comp (continuous_const.prodMk continuous_id)).mul
          ((hq_cont l).comp (continuous_id.prodMk continuous_const)))).continuousOn
          ).integrableOn_compact hK_comp
      rw [hfun, integral_finsetSum _ fun l _ ↦ hint_l l]
      refine Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    simp_rw [hx_eq]
    have hi_t : ∀ l : ι, IntervalIntegrable
        (fun t ↦ c l * ∫ x in K, timeDeriv θ x t * q l (x, t)) volume t₀ t₁ := fun l ↦
      (intervalIntegrable_setIntegral_of_continuousOn hK_comp ht
        (((hdt_cont.comp continuous_swap).mul (hq_cont l)).continuousOn)).const_mul (c l)
    rw [intervalIntegral.integral_finsetSum fun l _ ↦ hi_t l]
    refine Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _
  rw [spaceTimePredictorBilin_def]
  change (∫ x in K, θ (x, t₁) * S (x, t₁)) -
      ∫ t in t₀..t₁, ∫ x in K, timeDeriv θ x t * S (x, t) = _
  rw [h_end, h_int, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [spaceTimePredictorBilin_def]; ring

private lemma spaceTimePredictorBilin_sum_left {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {θ : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hθ_cd : ∀ k : ι, ContDiff ℝ 1 (θ k))
    (hθ_cont : ∀ k : ι, Continuous (θ k))
    (hdt_cont : ∀ k : ι, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      timeDeriv (θ k) p.2 p.1)
    {q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hq_cont : Continuous q) (d : ι → ℝ) :
    spaceTimePredictorBilin K t₀ t₁ (∑ k : ι, d k • θ k) q =
      ∑ k : ι, d k * spaceTimePredictorBilin K t₀ t₁ (θ k) q := by
  let p : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := ∑ k : ι, d k • θ k
  have hp_eq : ∀ z, p z = ∑ k : ι, d k * θ k z := fun z ↦ by
    simp [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hp_dt : ∀ x t, timeDeriv p x t = ∑ k : ι, d k * timeDeriv (θ k) x t := fun x t ↦ by
    have hderiv : ∀ k : ι, HasDerivAt (fun s ↦ θ k (x, s)) (timeDeriv (θ k) x t) t := fun k ↦ by
      have hd := hasDerivAt_slice_of_contDiffOn isOpen_univ (hθ_cd k).contDiffOn
        (Set.mem_univ (x, t))
      rwa [timeDeriv_def, hd.deriv]
    have hsum_d : HasDerivAt (fun s ↦ p (x, s)) (∑ k : ι, d k * timeDeriv (θ k) x t) t := by
      have hfun : (fun s ↦ p (x, s)) = fun s ↦ ∑ k : ι, d k * θ k (x, s) :=
        funext fun s ↦ hp_eq (x, s)
      rw [hfun]
      exact HasDerivAt.fun_sum fun k _ ↦ (hderiv k).const_mul (d k)
    rw [timeDeriv_def, hsum_d.deriv]
  have h_end : ∫ x in K, p (x, t₁) * q (x, t₁) =
      ∑ k : ι, d k * ∫ x in K, θ k (x, t₁) * q (x, t₁) := by
    have hfun : (fun x ↦ p (x, t₁) * q (x, t₁)) =
        fun x ↦ ∑ k : ι, d k * (θ k (x, t₁) * q (x, t₁)) := by
      ext x; rw [hp_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_k : ∀ k : ι,
        IntegrableOn (fun x ↦ d k * (θ k (x, t₁) * q (x, t₁))) K := fun k ↦
      ((continuous_const.mul (((hθ_cont k).comp (continuous_id.prodMk continuous_const)).mul
        (hq_cont.comp (continuous_id.prodMk continuous_const)))).continuousOn
        ).integrableOn_compact hK_comp
    rw [hfun, integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have h_int : ∫ t in t₀..t₁, ∫ x in K, timeDeriv p x t * q (x, t) =
      ∑ k : ι, d k * ∫ t in t₀..t₁, ∫ x in K, timeDeriv (θ k) x t * q (x, t) := by
    have hx_eq : ∀ t : ℝ, ∫ x in K, timeDeriv p x t * q (x, t) =
        ∑ k : ι, d k * ∫ x in K, timeDeriv (θ k) x t * q (x, t) := fun t ↦ by
      have hfun : (fun x ↦ timeDeriv p x t * q (x, t)) =
          fun x ↦ ∑ k : ι, d k * (timeDeriv (θ k) x t * q (x, t)) := by
        ext x; rw [hp_dt, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hint_k : ∀ k : ι,
          IntegrableOn (fun x ↦ d k * (timeDeriv (θ k) x t * q (x, t))) K := fun k ↦
        ((continuous_const.mul (((hdt_cont k).comp (continuous_const.prodMk continuous_id)).mul
          (hq_cont.comp (continuous_id.prodMk continuous_const)))).continuousOn
          ).integrableOn_compact hK_comp
      rw [hfun, integral_finsetSum _ fun k _ ↦ hint_k k]
      refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    simp_rw [hx_eq]
    have hi_t : ∀ k : ι, IntervalIntegrable
        (fun t ↦ d k * ∫ x in K, timeDeriv (θ k) x t * q (x, t)) volume t₀ t₁ := fun k ↦
      (intervalIntegrable_setIntegral_of_continuousOn hK_comp ht
        ((((hdt_cont k).comp continuous_swap).mul hq_cont).continuousOn)).const_mul (d k)
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hi_t k]
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  rw [spaceTimePredictorBilin_def]
  change (∫ x in K, p (x, t₁) * q (x, t₁)) -
      ∫ t in t₀..t₁, ∫ x in K, timeDeriv p x t * q (x, t) = _
  rw [h_end, h_int, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spaceTimePredictorBilin_def]; ring

/-- **Nonsingularity (`IsUnit`) of the space-time predictor stiffness matrix**
`spaceTimePredictorMatrix θ K t₀ t₁` for any linearly independent spanning basis `θ` of
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M` on a compact cell `K` with nonempty
interior and `t₀ < t₁`. -/
theorem isUnit_spaceTimePredictorMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {θ : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hθ_mem : ∀ k : ι, θ k ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M)
    (hθ_li : LinearIndependent ℝ θ)
    (hθ_span : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M ≤
      Submodule.span ℝ (Set.range θ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsUnit (spaceTimePredictorMatrix θ K t₀ t₁) := by
  have hθ_cd : ∀ k : ι, ContDiff ℝ 1 (θ k) := fun k ↦
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule (hθ_mem k)).contDiff.of_le le_top
  have hθ_cont : ∀ k : ι, Continuous (θ k) := fun k ↦ poly_prod_continuous_of_mem (hθ_mem k)
  have hdt_cont : ∀ k : ι, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      timeDeriv (θ k) p.2 p.1) := fun k ↦ by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ timeDeriv (θ k) p.2 p.1) =
        fun p ↦ fderiv ℝ (θ k) (p.2, p.1) (0, 1) := by
      ext p
      rw [timeDeriv_def, (hasDerivAt_slice_of_contDiffOn isOpen_univ (hθ_cd k).contDiffOn
        (Set.mem_univ (p.2, p.1))).deriv]
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).continuous.comp
      (((hθ_cd k).continuous_fderiv one_ne_zero).comp (continuous_snd.prodMk continuous_fst)))
  have hinj : Function.Injective (spaceTimePredictorMatrix θ K t₀ t₁).mulVec := by
    change Function.Injective (Matrix.toLin' (spaceTimePredictorMatrix θ K t₀ t₁))
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hmul : spaceTimePredictorMatrix θ K t₀ t₁ *ᵥ c = 0 := by simpa using hc
    let q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := ∑ l : ι, c l • θ l
    have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M :=
      Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ (c l) (hθ_mem l)
    have hq_orth_basis : ∀ k : ι, spaceTimePredictorBilin K t₀ t₁ (θ k) q = 0 := fun k ↦ by
      rw [show spaceTimePredictorBilin K t₀ t₁ (θ k) q =
          ∑ l : ι, c l * spaceTimePredictorBilin K t₀ t₁ (θ k) (θ l) from
        spaceTimePredictorBilin_sum_right hK_comp ht.le (hθ_cont k) (hdt_cont k) hθ_cont c]
      have hrow : ∑ l : ι, c l * spaceTimePredictorBilin K t₀ t₁ (θ k) (θ l) =
          (spaceTimePredictorMatrix θ K t₀ t₁ *ᵥ c) k := by
        rw [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [spaceTimePredictorMatrix_apply, mul_comm]
      rw [hrow, hmul, Pi.zero_apply]
    have hq_orth : ∀ f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M,
        spaceTimePredictorBilin K t₀ t₁ f q = 0 := by
      intro f hf
      have hf_span : f ∈ Submodule.span ℝ (Set.range θ) := hθ_span hf
      rw [Submodule.mem_span_range_iff_exists_fun] at hf_span
      obtain ⟨d, rfl⟩ := hf_span
      rw [spaceTimePredictorBilin_sum_left hK_comp ht.le hθ_cd hθ_cont hdt_cont
        (poly_prod_continuous_of_mem hq_mem) d]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hq_orth_basis k, mul_zero]
    have hq0 : q = 0 :=
      eq_zero_of_forall_spaceTimePredictorBilin_eq_zero hK_comp hK_int ht hq_mem hq_orth
    exact funext (Fintype.linearIndependent_iff.mp hθ_li c hq0)
  have hker : LinearMap.ker
      ((Matrix.toLinAlgEquiv' (n := ι) (R := ℝ)) (spaceTimePredictorMatrix θ K t₀ t₁)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hunit_lin : IsUnit
      ((Matrix.toLinAlgEquiv' (n := ι) (R := ℝ)) (spaceTimePredictorMatrix θ K t₀ t₁)) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
  simpa using hunit_lin.map (Matrix.toLinAlgEquiv' (n := ι) (R := ℝ)).symm.toMonoidHom

/-- Invertibility (`IsUnit`) of `spaceTimePredictorMatrix` in the paper's space-time Taylor basis
`spaceTimeTaylorBasisFin M xBar t₀ h` on any triangle `S` with `t₀ < t₁` and `h ≠ 0`. -/
theorem isUnit_spaceTimePredictorMatrix_taylorBasis (M : ℕ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (xBar : EuclideanSpace ℝ (Fin 2)) {t₀ t₁ h : ℝ} (ht : t₀ < t₁) (hh : h ≠ 0) :
    IsUnit (spaceTimePredictorMatrix (spaceTimeTaylorBasisFin M xBar t₀ h)
      S.closedInterior t₀ t₁) := by
  have hrange : Set.range (spaceTimeTaylorBasisFin M xBar t₀ h) =
      Set.range (spaceTimeTaylorBasis M xBar t₀ h) := by
    rw [spaceTimeTaylorBasisFin_def, Set.range_comp,
      (Fintype.equivFin (MvPolynomial.PrincipalLattice 3 M)).symm.range_eq_univ, Set.image_univ]
  have hfn : (fun i ↦ spaceTimeTaylorBasis M xBar t₀ h
      ((Fintype.equivFin (MvPolynomial.PrincipalLattice 3 M)).symm i)) =
      spaceTimeTaylorBasisFin M xBar t₀ h := rfl
  refine isUnit_spaceTimePredictorMatrix
    (fun _ ↦ spaceTimeTaylorBasis_mem_polyFunSubmodule M xBar t₀ h _)
    ((linearIndependent_spaceTimeTaylorBasis xBar t₀ hh).comp _
      (Fintype.equivFin (MvPolynomial.PrincipalLattice 3 M)).symm.injective)
    (by rw [hfn, hrange, span_spaceTimeTaylorBasis xBar t₀ hh])
    S.isCompact_closedInterior (nonempty_interior_simplex_closedInterior S) ht

end LocalWeakPredictor

end Papers.arxiv_2312_07170
