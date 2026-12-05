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
public import Papers.arxiv_2307_06537.SpectralSplitting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Papers.arxiv_2307_06537.BackwardForward
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Explicit Counterexample Witnesses for Published Claims in `arXiv:2307.06537v2`

This module formalizes five explicit finite-dimensional counterexamples on
`EuclideanSpace ℂ (Fin N)` demonstrating exact mathematical obstructions to Theorem `Thm_BF`
(`OPM_transitions_arXiv_v2.tex`, lines 397–421, with eigenvalue ordering at line 187,
`Eq_h1_withforcing` and `Eq_p_soln` at lines 388–394, `Eq_NR` at lines 402–405, and
`Eq_PB_limit` at line 418) and to the unprojected limit equation `Eq_homological_NDS`
(`OPM_transitions_arXiv_v2.tex`, lines 354–361):

1. **Witness 1** (`k = 3`, `Π_c F ≠ 0`): satisfies all standing assumptions of `Thm_BF` on
   `EuclideanSpace ℂ (Fin 3)` (`λ = (5, -2, -3)`, `m_c = 2`, symmetric `G_3(y) = y_0 y_1^2 e_2`),
   yet the Lyapunov–Perron integrand is not integrable on `(-∞, 0]` and the finite-`τ`
   forward norm `‖q_{X,τ}(0)‖` diverges to `+∞` as `τ → ∞`.
2. **Witness 2** (`k = 2`, `F ≠ 0`, `Π_c F = 0`): satisfies all standing assumptions of `Thm_BF` on
   `EuclideanSpace ℂ (Fin 2)` (`λ = (1, -1)`, `m_c = 1`, symmetric `G_2(y) = y_1^2 e_1`,
   `F = (3/16) e_1`), yet `𝔍_F(0) = (3/16) e_1`, which differs from both the forced-equilibrium
   invariant manifold `h_eq(X) = (1/4) e_1` and the unforced invariant manifold `h_0(X) = 0`,
   disproving `‖𝔍_F(X) - h(X)‖ = o(‖X‖^2)` near `0` in `H_c` for both.
3. **Witness 3** (`k = 2`, `F = 0`, `m_c = 2`, `N = 3`): satisfies all standing assumptions of
   `Thm_BF` including `Eq_NR` (`λ = (-1, -2, -3)`, symmetric `G_2(y) = y_0^2 e_2`), yet the
   holomorphic `C^∞` invariant manifold `h(X) = (X_0^2 + X_0 X_1) e_2` satisfies the exact
   invariance PDE everywhere on `H_c` while differing from `𝔍_0(X) = X_0^2 e_2` along
   `t (e_0 + e_1)` by `t^2 e_2`, disproving `‖𝔍_0(X) - h(X)‖ = o(‖X‖^2)`.
4. **Witness 4** (missing `Π_s` in `Eq_homological_NDS`): on `EuclideanSpace ℂ (Fin 2)` with
   `λ = (1, -1)`, `m_c = 1`, `G_2(y) = y_0^2 e_0`, `F = 0`, the true limit of
   `(∂_t + 𝓛_A) Φ_τ(e_0, 0)` as `τ → ∞` is `Π_s G_2(e_0) = 0 ≠ e_0 = G_2(e_0)`.
5. **Witness 5** (non-resonance obstruction to `Eq_homological_NDS`): on
   `EuclideanSpace ℂ (Fin 2)` with `λ = (-2, -3)`, `m_c = 1`, `G_2(y) = y_0^2 e_1`, `F = 0`, all
   standing assumptions except `Eq_NR` hold and `Π_s G_2(e_0) = G_2(e_0) = e_1`, yet the boundary
   term `exp (τ A_s) G_s(exp (-τ A_c) e_0) = exp (τ) e_1` and `(∂_t + 𝓛_A) Φ_τ(e_0, t)` diverge
   as `τ → ∞`.

## Main declarations

- `Papers.arxiv_2307_06537.witness1_standing_hypotheses`
- `Papers.arxiv_2307_06537.witness1_not_integrableOn`
- `Papers.arxiv_2307_06537.witness1_forwardSol_norm_tendsto_atTop`
- `Papers.arxiv_2307_06537.witness2_standing_hypotheses`
- `Papers.arxiv_2307_06537.witness2_lyapunovPerronIntegral_eq`
- `Papers.arxiv_2307_06537.witness2_manifolds_properties`
- `Papers.arxiv_2307_06537.witness2_not_isLittleO`
- `Papers.arxiv_2307_06537.witness3_standing_hypotheses`
- `Papers.arxiv_2307_06537.witness3_manifold_invariant`
- `Papers.arxiv_2307_06537.witness3_lyapunovPerronIntegralUnforced_ray`
- `Papers.arxiv_2307_06537.witness3_not_isLittleO`
- `Papers.arxiv_2307_06537.witness4_standing_hypotheses`
- `Papers.arxiv_2307_06537.witness4_homological_rhs_mismatch`
- `Papers.arxiv_2307_06537.witness5_standing_hypotheses`
- `Papers.arxiv_2307_06537.witness5_homological_diverges`

## Source correspondence

Counterexample witnesses documented in `Papers/arxiv_2307_06537/README.md`
(`## Formalization Notes`) for `OPM_transitions_arXiv_v2.tex` (`arXiv:2307.06537v2`).
-/

public section

open scoped InnerProductSpace ContDiff Topology Asymptotics
open MeasureTheory Set Filter

noncomputable section

namespace Papers.arxiv_2307_06537

/-! ### Standard Orthonormal Basis, Diagonal Operators, and Monomial Helpers -/

section CommonHelpers

/-- The standard orthonormal basis vector `e_j` of `EuclideanSpace ℂ (Fin N)`. -/
def stdBasis (N : ℕ) (j : Fin N) : EuclideanSpace ℂ (Fin N) :=
  EuclideanSpace.single j (1 : ℂ)

/-- Definitional equality for `stdBasis`. -/
lemma stdBasis_def (N : ℕ) (j : Fin N) :
    stdBasis N j = EuclideanSpace.single j (1 : ℂ) := by rfl

/-- Coordinate evaluation of `stdBasis`. -/
@[simp]
lemma stdBasis_apply (N : ℕ) (j i : Fin N) :
    stdBasis N j i = if i = j then 1 else 0 := by
  rw [stdBasis_def, PiLp.single_apply]

private lemma inner_stdBasis_left (N : ℕ) (j : Fin N) (x : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (stdBasis N j) x = x j := by
  rw [stdBasis_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Diagonal bounded complex-linear operator on `EuclideanSpace ℂ (Fin N)` with eigenvalues
`lam`. -/
def diagOp {N : ℕ} (lam : Fin N → ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ∑ j : Fin N, (lam j • EuclideanSpace.proj (𝕜 := ℂ) j).smulRight (stdBasis N j)

/-- Definitional equality for `diagOp`. -/
lemma diagOp_def {N : ℕ} (lam : Fin N → ℂ) :
    diagOp lam =
      ∑ j : Fin N, (lam j • EuclideanSpace.proj (𝕜 := ℂ) j).smulRight (stdBasis N j) := by rfl

/-- Coordinate evaluation of `diagOp lam x`. -/
@[simp]
lemma diagOp_coord_apply {N : ℕ} (lam : Fin N → ℂ) (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    diagOp lam x i = lam i * x i := by
  rw [diagOp_def, ← inner_stdBasis_left N i, FunLike.coe_sum, Finset.sum_apply,
    inner_sum, Finset.sum_eq_single i]
  · rw [ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_stdBasis_left, stdBasis_apply]
    simp
  · intro j _ hji
    simp [inner_smul_right, inner_stdBasis_left, hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Action of `diagOp lam` on a standard basis vector `stdBasis N j`. -/
@[simp]
lemma diagOp_stdBasis {N : ℕ} (lam : Fin N → ℂ) (j : Fin N) :
    diagOp lam (stdBasis N j) = lam j • stdBasis N j := by
  ext i
  by_cases hij : i = j <;> simp [hij]

private lemma norm_stdBasis (N : ℕ) (j : Fin N) : ‖stdBasis N j‖ = 1 := by
  have hsq : ‖stdBasis N j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  nlinarith [norm_nonneg (stdBasis N j)]

private lemma stdBasis_ne_zero (N : ℕ) (j : Fin N) : stdBasis N j ≠ 0 := by
  intro h
  have h1 := norm_stdBasis N j
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma isBiorthogonalEigenbasis_diagOp {N : ℕ} (lam : Fin N → ℂ) :
    IsBiorthogonalEigenbasis (diagOp lam) lam (stdBasis N) (stdBasis N) := by
  rw [isBiorthogonalEigenbasis_iff]
  refine ⟨fun j ↦ diagOp_stdBasis lam j, fun i j ↦ ?_, fun x ↦ ?_⟩
  · rw [inner_stdBasis_left, stdBasis_apply]
    simp [eq_comm]
  · ext i
    conv_rhs => rw [← inner_stdBasis_left, inner_sum]
    rw [Finset.sum_eq_single i]
    · simp [inner_smul_right, inner_stdBasis_left, norm_stdBasis]
    · intro j _ hji
      simp [inner_smul_right, inner_stdBasis_left, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Coordinate monomial `k`-multilinear map `(u_0, ..., u_{k-1}) ↦ (∏ p, u_p (idx p)) • v`
on `EuclideanSpace ℂ (Fin N)`. -/
def coordMonomialMap {N k : ℕ} (idx : Fin k → Fin N)
    (v : EuclideanSpace ℂ (Fin N)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)) :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) v).compContinuousLinearMap
    (fun p ↦ EuclideanSpace.proj (𝕜 := ℂ) (idx p))

/-- Evaluation of `coordMonomialMap` on a tuple of vectors. -/
@[simp]
lemma coordMonomialMap_apply {N k : ℕ} (idx : Fin k → Fin N)
    (v : EuclideanSpace ℂ (Fin N)) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    coordMonomialMap idx v u = (∏ p : Fin k, u p (idx p)) • v := by rfl

private lemma perm_fin2 (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) h01

private lemma perm_fin3 (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ ((σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1))) ∨
    (σ 1 = 0 ∧ ((σ 0 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 2 ∧ σ 2 = 1))) ∨
    (σ 2 = 0 ∧ ((σ 0 = 1 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 1))) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hv0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by omega
  have hv1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by omega
  have hv2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by omega
  rcases hv0 with h0 | h0 | h0 <;> rcases hv1 with h1 | h1 | h1 <;>
    rcases hv2 with h2 | h2 | h2
  all_goals
    first
    | exact absurd (h0.trans h1.symm) h01
    | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | exact Or.inl ⟨h0, Or.inl ⟨h1, h2⟩⟩
    | exact Or.inl ⟨h0, Or.inr ⟨h1, h2⟩⟩
    | exact Or.inr (Or.inl ⟨h1, Or.inl ⟨h0, h2⟩⟩)
    | exact Or.inr (Or.inl ⟨h1, Or.inr ⟨h0, h2⟩⟩)
    | exact Or.inr (Or.inr ⟨h2, Or.inl ⟨h0, h1⟩⟩)
    | exact Or.inr (Or.inr ⟨h2, Or.inr ⟨h0, h1⟩⟩)

private lemma not_isLittleO_nhdsWithin_of_apply_ne_zero {E : Type*} [NormedAddCommGroup E]
    {s : Set E} (hs : (0 : E) ∈ s) {f : E → E} (hf0 : f 0 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (f =o[𝓝[s] 0] fun X ↦ ‖X‖ ^ k) := by
  intro h
  have hfilt : ∀ᶠ X in 𝓝[s] (0 : E), ‖f X‖ ≤ 1 * ‖‖X‖ ^ k‖ :=
    Asymptotics.isLittleO_iff.1 h one_pos
  have h0 : ‖f 0‖ ≤ 1 * ‖‖(0 : E)‖ ^ k‖ :=
    Filter.Eventually.filter_mono (pure_le_nhdsWithin hs) hfilt
  have hk0 : k ≠ 0 := by omega
  have h0' : ‖f 0‖ ≤ 0 := by simpa [hk0] using h0
  exact hf0 (norm_le_zero_iff.1 h0')

private lemma integrableOn_smul_exp_Iic {N : ℕ} (c : ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    IntegrableOn (fun s : ℝ ↦ (c * Complex.exp (s : ℂ)) • v) (Iic (0 : ℝ)) ∧
      (∫ s in Iic (0 : ℝ), (c * Complex.exp (s : ℂ)) • v) = c • v := by
  have hint_exp : IntegrableOn (fun s : ℝ ↦ Complex.exp ((1 : ℂ) * s)) (Iic (0 : ℝ)) :=
    integrableOn_exp_mul_complex_Iic (a := (1 : ℂ)) (by norm_num) 0
  have hint_c : IntegrableOn (fun s : ℝ ↦ c * Complex.exp (s : ℂ)) (Iic (0 : ℝ)) := by
    have h : IntegrableOn (fun s : ℝ ↦ c * Complex.exp ((1 : ℂ) * s)) (Iic (0 : ℝ)) :=
      hint_exp.const_mul c
    exact h.congr_fun (fun s _ ↦ by simp) measurableSet_Iic
  refine ⟨hint_c.smul_const v, ?_⟩
  rw [integral_smul_const, integral_const_mul]
  have heq : (∫ s in Iic (0 : ℝ), Complex.exp (s : ℂ)) = 1 := by
    simpa using integral_exp_mul_complex_Iic (a := (1 : ℂ)) (by norm_num) 0
  rw [heq, mul_one]

end CommonHelpers

/-! ### Witness 1: Divergence of `𝔍_F` for `k = 3` and `Π_c F ≠ 0` -/

section Witness1

/-- Eigenvalue spectrum `![5, -2, -3]` for Witness 1. -/
def witness1Lam : Fin 3 → ℂ := ![5, -2, -3]

/-- Definitional equality for `witness1Lam`. -/
lemma witness1Lam_def : witness1Lam = ![5, -2, -3] := by rfl

@[simp] private lemma witness1Lam_zero : witness1Lam 0 = 5 := by simp [witness1Lam_def]
@[simp] private lemma witness1Lam_one : witness1Lam 1 = -2 := by simp [witness1Lam_def]
@[simp] private lemma witness1Lam_two : witness1Lam 2 = -3 := by simp [witness1Lam_def]

/-- Diagonal linear operator for Witness 1. -/
def witness1Op : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  diagOp witness1Lam

/-- Definitional equality for `witness1Op`. -/
lemma witness1Op_def : witness1Op = diagOp witness1Lam := by rfl

/-- Symmetric cubic nonlinearity `G_3(y) = y_0 y_1^2 e_2` for Witness 1. -/
def witness1Poly :
    ContinuousMultilinearMap ℂ (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 3))
      (EuclideanSpace ℂ (Fin 3)) :=
  (1 / 3 : ℂ) •
    (coordMonomialMap ![0, 1, 1] (stdBasis 3 2) +
     coordMonomialMap ![1, 0, 1] (stdBasis 3 2) +
     coordMonomialMap ![1, 1, 0] (stdBasis 3 2))

/-- Evaluation of `witness1Poly` on a triple of vectors. -/
@[simp]
lemma witness1Poly_apply (u : Fin 3 → EuclideanSpace ℂ (Fin 3)) :
    witness1Poly u =
      ((1 / 3 : ℂ) *
        (u 0 0 * u 1 1 * u 2 1 + u 0 1 * u 1 0 * u 2 1 + u 0 1 * u 1 1 * u 2 0)) •
        stdBasis 3 2 := by
  change (1 / 3 : ℂ) •
      (coordMonomialMap ![0, 1, 1] (stdBasis 3 2) u +
       coordMonomialMap ![1, 0, 1] (stdBasis 3 2) u +
       coordMonomialMap ![1, 1, 0] (stdBasis 3 2) u) = _
  simp only [coordMonomialMap_apply, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  rw [← add_smul, ← add_smul, smul_smul]
  rfl

/-- Diagonal evaluation of `witness1Poly`. -/
lemma witness1Poly_diag (y : EuclideanSpace ℂ (Fin 3)) :
    witness1Poly (fun _ ↦ y) = (y 0 * y 1 ^ 2) • stdBasis 3 2 := by
  rw [witness1Poly_apply]; congr 1; ring

/-- Constant forcing `F = e_0` for Witness 1. -/
def witness1Forcing : EuclideanSpace ℂ (Fin 3) := stdBasis 3 0

/-- Definitional equality for `witness1Forcing`. -/
lemma witness1Forcing_def : witness1Forcing = stdBasis 3 0 := by rfl

/-- Coarse base point `X = e_1` for Witness 1. -/
def witness1Point : EuclideanSpace ℂ (Fin 3) := stdBasis 3 1

/-- Definitional equality for `witness1Point`. -/
lemma witness1Point_def : witness1Point = stdBasis 3 1 := by rfl

private lemma witness1_isBiorthogonal :
    IsBiorthogonalEigenbasis witness1Op witness1Lam (stdBasis 3) (stdBasis 3) := by
  rw [witness1Op_def]; exact isBiorthogonalEigenbasis_diagOp witness1Lam

private lemma witness1_symmetric (σ : Equiv.Perm (Fin 3))
    (u : Fin 3 → EuclideanSpace ℂ (Fin 3)) :
    witness1Poly (u ∘ σ) = witness1Poly u := by
  rw [witness1Poly_apply, witness1Poly_apply]
  congr 2
  rcases perm_fin3 σ with ⟨h0, h | h⟩ | ⟨h0, h | h⟩ | ⟨h0, h | h⟩ <;>
    simp [h0, h.1, h.2] <;> ring

private lemma witness1_nonResonance :
    SatisfiesNonResonance 2 witness1Lam witness1Poly (stdBasis 3) (stdBasis 3) := by
  rw [satisfiesNonResonance_def]
  intro j n hj hn hG
  rw [interactionCoeff_def, witness1Poly_apply, inner_smul_right, inner_stdBasis_left,
    stdBasis_apply] at hG
  fin_cases n
  · simp at hn
  · simp at hn
  · have hj0 : j 0 = 0 ∨ j 0 = 1 := by have := hj 0; omega
    have hj1 : j 1 = 0 ∨ j 1 = 1 := by have := hj 1; omega
    have hj2 : j 2 = 0 ∨ j 2 = 1 := by have := hj 2; omega
    rcases hj0 with h0 | h0 <;> rcases hj1 with h1 | h1 <;> rcases hj2 with h2 | h2
    all_goals
      try (exfalso; apply hG; simp [h0, h1, h2]; done)
    all_goals
      simp [Fin.sum_univ_three, h0, h1, h2]
      norm_num

/-- All standing hypotheses (biorthogonal eigenbasis, real-part ordering, spectral separation,
small-scale stability, non-resonance, symmetry, `Π_c F ≠ 0`, and `X ∈ H_c`) hold for
Witness 1. -/
theorem witness1_standing_hypotheses :
    IsBiorthogonalEigenbasis witness1Op witness1Lam (stdBasis 3) (stdBasis 3) ∧
    (∀ i j : Fin 3, i ≤ j → (witness1Lam j).re ≤ (witness1Lam i).re) ∧
    (witness1Lam ⟨2, by decide⟩).re < (witness1Lam ⟨1, by decide⟩).re ∧
    (∀ n : Fin 3, 2 ≤ n.val → (witness1Lam n).re < 0) ∧
    SatisfiesNonResonance 2 witness1Lam witness1Poly (stdBasis 3) (stdBasis 3) ∧
    (∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → EuclideanSpace ℂ (Fin 3)),
      witness1Poly (u ∘ σ) = witness1Poly u) ∧
    spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing ≠ 0 ∧
    spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Point = witness1Point := by
  have hA := witness1_isBiorthogonal
  refine ⟨hA, ?_, by simp; norm_num, ?_, witness1_nonResonance, witness1_symmetric, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp <;> norm_num
  · intro n hn
    fin_cases n <;> (try exact absurd hn (by decide))
    simp
  · rw [witness1Forcing_def, spectralCoarseProj_eigen_of_lt hA 2 (by decide)]
    exact stdBasis_ne_zero 3 0
  · rw [witness1Point_def, spectralCoarseProj_eigen_of_lt hA 2 (by decide)]

private lemma witness1_integrand_eq (s : ℝ) :
    opExp ((smallLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ) (-s)
        (smallPolyMap witness1Poly (stdBasis 3) (stdBasis 3) 2
          (bfBackwardSolConst
            ((coarseLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
            (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing)
            witness1Point s) +
          spectralSmallProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing) =
      ((1 / 5 : ℂ) * (Complex.exp (4 * (s : ℂ)) - Complex.exp (-(s : ℂ)))) • stdBasis 3 2 := by
  have hA := witness1_isBiorthogonal
  have hX : spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Point = witness1Point := by
    rw [witness1Point_def, spectralCoarseProj_eigen_of_lt hA 2 (by decide)]
  have hFs : spectralSmallProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing = 0 := by
    rw [witness1Forcing_def, spectralSmallProj_eigen_of_lt hA 2 (by decide)]
  have hp := bfBackwardSolConst_mode_expansion hA 2 witness1Forcing witness1Point hX s
  have hp0 :
      bfBackwardSolConst
        ((coarseLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
        (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing)
        witness1Point s 0 = (Complex.exp (5 * (s : ℂ)) - 1) / 5 := by
    rw [← inner_stdBasis_left 3 0, coarseLinearOp_def, hp, inner_sum,
      Finset.sum_eq_single (0 : Fin 3)]
    · simp [witness1Point_def, witness1Forcing_def, inner_smul_right, inner_stdBasis_left,
        norm_stdBasis, mul_comm]
    · intro j hj hj0
      have hj' : j.val < 2 := (Finset.mem_filter.1 hj).2
      have : j = 1 := by omega
      subst this; simp [inner_smul_right, inner_stdBasis_left]
    · intro h0; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ 0, by decide⟩) h0
  have hp1 :
      bfBackwardSolConst
        ((coarseLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
        (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing)
        witness1Point s 1 = Complex.exp (-2 * (s : ℂ)) := by
    rw [← inner_stdBasis_left 3 1, coarseLinearOp_def, hp, inner_sum,
      Finset.sum_eq_single (1 : Fin 3)]
    · simp [witness1Point_def, witness1Forcing_def, inner_smul_right, inner_stdBasis_left,
        norm_stdBasis, mul_comm]
    · intro j hj hj1
      have hj' : j.val < 2 := (Finset.mem_filter.1 hj).2
      have : j = 0 := by omega
      subst this; simp [inner_smul_right, inner_stdBasis_left]
    · intro h1; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ 1, by decide⟩) h1
  rw [hFs, add_zero, smallPolyMap_apply, witness1Poly_diag, hp0, hp1, map_smul,
    spectralSmallProj_eigen_of_ge hA 2 (by decide), smallLinearOp_def,
    opExp_restrictScalars_smul, opExp_smallOp_eigen_of_ge hA 2 (by decide), smul_smul]
  congr 1
  simp only [witness1Lam_two, Complex.ofReal_neg, mul_neg]
  rw [show -(-(s : ℂ) * 3) = (s : ℂ) * 3 by ring]
  have h1 : Complex.exp ((s : ℂ) * 3) *
      (Complex.exp (5 * (s : ℂ)) * Complex.exp (-2 * (s : ℂ)) ^ 2) =
      Complex.exp (4 * (s : ℂ)) := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp ((s : ℂ) * 3) * Complex.exp (-2 * (s : ℂ)) ^ 2 =
      Complex.exp (-(s : ℂ)) := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (1 / 5 : ℂ) * h1 - (1 / 5 : ℂ) * h2

/-- In Witness 1, the Lyapunov–Perron integrand fails to be integrable on `(-∞, 0]`. -/
theorem witness1_not_integrableOn :
    ¬ IntegrableOn
        (fun s : ℝ ↦
          opExp ((smallLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ) (-s)
            (smallPolyMap witness1Poly (stdBasis 3) (stdBasis 3) 2
              (bfBackwardSolConst
                ((coarseLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
                (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing)
                witness1Point s) +
              spectralSmallProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing))
        (Iic (0 : ℝ)) := by
  simp_rw [witness1_integrand_eq]
  intro hint
  let L : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ (stdBasis 3 2)).restrictScalars ℝ)
  have hre' : IntegrableOn
      (fun s : ℝ ↦ (1 / 5 : ℝ) * (Real.exp (4 * s) - Real.exp (-s))) (Iic (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (L.integrable_comp hint) (fun s _ ↦ ?_) measurableSet_Iic
    change (inner ℂ (stdBasis 3 2) (((1 / 5 : ℂ) *
      (Complex.exp (4 * (s : ℂ)) - Complex.exp (-(s : ℂ)))) • stdBasis 3 2)).re = _
    rw [inner_smul_right, inner_stdBasis_left, stdBasis_apply]
    have h4 : (Complex.exp (4 * (s : ℂ))).re = Real.exp (4 * s) := by
      rw [show (4 * (s : ℂ)) = ((4 * s : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
        Complex.ofReal_re]
    have h1 : (Complex.exp (-(s : ℂ))).re = Real.exp (-s) := by
      rw [show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
        Complex.ofReal_re]
    simp [Complex.sub_re, h4, h1]
  have hsub : IntegrableOn (fun s : ℝ ↦ Real.exp (4 * s) - Real.exp (-s)) (Iic (0 : ℝ)) :=
    IntegrableOn.congr_fun (hre'.const_mul 5) (fun s _ ↦ by ring) measurableSet_Iic
  have hexp4 : IntegrableOn (fun s : ℝ ↦ Real.exp (4 * s)) (Iic (0 : ℝ)) :=
    integrableOn_exp_mul_Iic (by norm_num) 0
  have hexp_neg : IntegrableOn (fun s : ℝ ↦ Real.exp ((-1 : ℝ) * s)) (Iic (0 : ℝ)) :=
    IntegrableOn.congr_fun (hexp4.sub hsub) (fun s _ ↦ by simp) measurableSet_Iic
  have hpos : (0 : ℝ) < -1 := (TauCeti.integrableOn_exp_mul_Iic_iff).1 hexp_neg
  norm_num at hpos

/-- In Witness 1, the finite-`τ` forward norm `‖q_{X,τ}(0)‖` diverges to `+∞` as `τ → ∞`. -/
theorem witness1_forwardSol_norm_tendsto_atTop :
    Tendsto
      (fun τ : ℝ ↦
        ‖bfForwardSol
          ((coarseLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
          ((smallLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
          (smallPolyMap witness1Poly (stdBasis 3) (stdBasis 3) 2)
          (fun _ ↦ spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing)
          (fun _ ↦ spectralSmallProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing)
          τ witness1Point 0‖)
      atTop atTop := by
  let Ac := (coarseLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ
  let As := (smallLinearOp witness1Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ
  let Gs := smallPolyMap witness1Poly (stdBasis 3) (stdBasis 3) 2
  let Fc := spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing
  let Fs := spectralSmallProj (stdBasis 3) (stdBasis 3) 2 witness1Forcing
  have heq_sol : ∀ τ : ℝ, bfForwardSol Ac As Gs (fun _ ↦ Fc) (fun _ ↦ Fs) τ witness1Point 0 =
      ((1 / 5 : ℂ) * ((1 - Complex.exp (-4 * (τ : ℂ))) / 4 - (Complex.exp (τ : ℂ) - 1))) •
        stdBasis 3 2 := by
    intro τ
    rw [bfForwardSol_eq_shift]
    have hcongr :
        (∫ s in (-τ)..(0 : ℝ), opExp As (-s)
          (Gs (opExp Ac s witness1Point - ∫ r in s..(0 : ℝ), opExp Ac (s - r) Fc) + Fs)) =
        ∫ s in (-τ)..(0 : ℝ),
          ((1 / 5 : ℂ) * (Complex.exp (4 * (s : ℂ)) - Complex.exp (-(s : ℂ)))) • stdBasis 3 2 := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simpa only [bfBackwardSolConst_apply] using witness1_integrand_eq s
    rw [hcongr, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
    congr 2
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp ((4 : ℂ) * s)) volume (-τ) 0 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-τ) 0
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp ((-1 : ℂ) * s)) volume (-τ) 0 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-τ) 0
    have hsub : ∀ s : ℝ, Complex.exp (4 * (s : ℂ)) - Complex.exp (-(s : ℂ)) =
        Complex.exp ((4 : ℂ) * s) - Complex.exp ((-1 : ℂ) * s) := fun s ↦ by simp
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub hi1 hi2,
      integral_exp_mul_complex (c := (4 : ℂ)) (by norm_num),
      integral_exp_mul_complex (c := (-1 : ℂ)) (by norm_num)]
    simp only [Complex.ofReal_zero, Complex.ofReal_neg, mul_zero, Complex.exp_zero, mul_neg,
      neg_mul, neg_neg, one_mul]
    ring
  have hnorm_eq : ∀ τ : ℝ,
      ‖bfForwardSol Ac As Gs (fun _ ↦ Fc) (fun _ ↦ Fs) τ witness1Point 0‖ =
        |(1 / 5 : ℝ) * ((1 - Real.exp (-4 * τ)) / 4 - (Real.exp τ - 1))| := by
    intro τ
    rw [heq_sol τ, norm_smul, norm_stdBasis 3 2, mul_one]
    have hcast :
        ((1 / 5 : ℂ) * ((1 - Complex.exp (-4 * (τ : ℂ))) / 4 - (Complex.exp (τ : ℂ) - 1))) =
          (((1 / 5 : ℝ) * ((1 - Real.exp (-4 * τ)) / 4 - (Real.exp τ - 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  change Tendsto (fun τ : ℝ ↦ ‖bfForwardSol Ac As Gs (fun _ ↦ Fc) (fun _ ↦ Fs) τ witness1Point 0‖)
    atTop atTop
  simp_rw [hnorm_eq]
  have hinner :
      Tendsto (fun τ : ℝ ↦ (1 / 5 : ℝ) * ((1 - Real.exp (-4 * τ)) / 4 - (Real.exp τ - 1)))
        atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    have hexp := Filter.tendsto_atTop.1 Real.tendsto_exp_atTop (5 / 4 - 5 * b)
    filter_upwards [hexp] with τ hτ
    have hpos : 0 < Real.exp (-4 * τ) := Real.exp_pos _
    linarith
  exact tendsto_abs_atBot_atTop.comp hinner

end Witness1

/-! ### Witness 2: Failure of `‖𝔍_F(X) - h(X)‖ = o(‖X‖^2)` when `F ≠ 0` -/

section Witness2

/-- Eigenvalue spectrum `![1, -1]` for Witness 2. -/
def witness2Lam : Fin 2 → ℂ := ![1, -1]

/-- Definitional equality for `witness2Lam`. -/
lemma witness2Lam_def : witness2Lam = ![1, -1] := by rfl

@[simp] private lemma witness2Lam_zero : witness2Lam 0 = 1 := by simp [witness2Lam_def]
@[simp] private lemma witness2Lam_one : witness2Lam 1 = -1 := by simp [witness2Lam_def]

/-- Diagonal linear operator for Witness 2. -/
def witness2Op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagOp witness2Lam

/-- Definitional equality for `witness2Op`. -/
lemma witness2Op_def : witness2Op = diagOp witness2Lam := by rfl

/-- Symmetric quadratic nonlinearity `G_2(y) = y_1^2 e_1` for Witness 2. -/
def witness2Poly :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  coordMonomialMap ![1, 1] (stdBasis 2 1)

/-- Evaluation of `witness2Poly` on a pair of vectors. -/
@[simp]
lemma witness2Poly_apply (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    witness2Poly u = (u 0 1 * u 1 1) • stdBasis 2 1 := by
  change coordMonomialMap ![1, 1] (stdBasis 2 1) u = _
  simp [coordMonomialMap_apply, Fin.prod_univ_two]

/-- Constant forcing `F = (3 / 16) e_1` for Witness 2. -/
def witness2Forcing : EuclideanSpace ℂ (Fin 2) := (3 / 16 : ℂ) • stdBasis 2 1

/-- Definitional equality for `witness2Forcing`. -/
lemma witness2Forcing_def : witness2Forcing = (3 / 16 : ℂ) • stdBasis 2 1 := by rfl

/-- Forced-equilibrium invariant manifold `h_eq(X) = (1 / 4) e_1` for Witness 2. -/
def witness2ManifoldEq : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
  fun _ ↦ (1 / 4 : ℂ) • stdBasis 2 1

/-- Definitional equality for `witness2ManifoldEq`. -/
lemma witness2ManifoldEq_def :
    witness2ManifoldEq = fun _ ↦ (1 / 4 : ℂ) • stdBasis 2 1 := by rfl

/-- Evaluation of `witness2ManifoldEq`. -/
@[simp]
lemma witness2ManifoldEq_apply (X : EuclideanSpace ℂ (Fin 2)) :
    witness2ManifoldEq X = (1 / 4 : ℂ) • stdBasis 2 1 := by rfl

/-- Unforced invariant manifold `h_0(X) = 0` for Witness 2. -/
def witness2ManifoldZero : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
  fun _ ↦ 0

/-- Definitional equality for `witness2ManifoldZero`. -/
lemma witness2ManifoldZero_def :
    witness2ManifoldZero = fun _ ↦ (0 : EuclideanSpace ℂ (Fin 2)) := by rfl

/-- Evaluation of `witness2ManifoldZero`. -/
@[simp]
lemma witness2ManifoldZero_apply (X : EuclideanSpace ℂ (Fin 2)) :
    witness2ManifoldZero X = 0 := by rfl

private lemma witness2_isBiorthogonal :
    IsBiorthogonalEigenbasis witness2Op witness2Lam (stdBasis 2) (stdBasis 2) := by
  rw [witness2Op_def]; exact isBiorthogonalEigenbasis_diagOp witness2Lam

/-- All standing hypotheses (biorthogonal eigenbasis, real-part ordering, spectral separation,
small-scale stability, non-resonance, symmetry, `F ≠ 0`, `Π_c F = 0`, and `Π_s F = F`) hold for
Witness 2. -/
theorem witness2_standing_hypotheses :
    IsBiorthogonalEigenbasis witness2Op witness2Lam (stdBasis 2) (stdBasis 2) ∧
    (∀ i j : Fin 2, i ≤ j → (witness2Lam j).re ≤ (witness2Lam i).re) ∧
    (witness2Lam ⟨1, by decide⟩).re < (witness2Lam ⟨0, by decide⟩).re ∧
    (∀ n : Fin 2, 1 ≤ n.val → (witness2Lam n).re < 0) ∧
    SatisfiesNonResonance 1 witness2Lam witness2Poly (stdBasis 2) (stdBasis 2) ∧
    (∀ (σ : Equiv.Perm (Fin 2)) (u : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      witness2Poly (u ∘ σ) = witness2Poly u) ∧
    witness2Forcing ≠ 0 ∧
    spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing = 0 ∧
    spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing = witness2Forcing := by
  have hA := witness2_isBiorthogonal
  refine ⟨hA, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp
  · intro n hn
    fin_cases n <;> (try exact absurd hn (by decide))
    simp
  · refine satisfiesNonResonance_of_re_nonneg (fun n hn ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases n <;> (try exact absurd hn (by decide))
      simp
    · fin_cases j <;> (try exact absurd hj (by decide))
      simp
  · intro σ u
    rw [witness2Poly_apply, witness2Poly_apply]
    rcases perm_fin2 σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, mul_comm]
  · rw [witness2Forcing_def]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
    simp at h1
  · rw [witness2Forcing_def, map_smul, spectralCoarseProj_eigen_of_ge hA 1 (by decide), smul_zero]
  · rw [witness2Forcing_def, map_smul, spectralSmallProj_eigen_of_ge hA 1 (by decide)]

private lemma witness2_coord_one_eq_zero {X : EuclideanSpace ℂ (Fin 2)}
    (hX : X ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1)) : X 1 = 0 := by
  have hA := witness2_isBiorthogonal
  have hX' : spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 X = X :=
    (mem_range_spectralCoarseProj_iff hA 1 X).1 hX
  rw [← inner_stdBasis_left 2 1, ← hX', inner_eStar_spectralCoarseProj hA 1 1 X]
  simp

private lemma witness2_integrand_eq {X : EuclideanSpace ℂ (Fin 2)}
    (hX : X ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1)) (s : ℝ) :
    opExp ((smallLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ) (-s)
        (smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1
          (bfBackwardSolConst
            ((coarseLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
            (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing)
            X s) +
          spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing) =
      ((3 / 16 : ℂ) * Complex.exp (s : ℂ)) • stdBasis 2 1 := by
  have hA := witness2_isBiorthogonal
  have hX' : spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 X = X :=
    (mem_range_spectralCoarseProj_iff hA 1 X).1 hX
  let p := bfBackwardSolConst
    ((coarseLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
    (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing) X s
  have hp_mem : p ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1) := by
    rw [mem_range_spectralCoarseProj_iff hA 1]
    dsimp only [p]
    rw [coarseLinearOp_def]
    exact spectralCoarseProj_bfBackwardSolConst hA 1 witness2Forcing X hX' s
  have hp1 : p 1 = 0 := witness2_coord_one_eq_zero hp_mem
  have hG0 : smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1 p = 0 := by
    rw [smallPolyMap_apply, witness2Poly_apply, hp1]
    simp
  have hFs : spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing =
      (3 / 16 : ℂ) • stdBasis 2 1 := by
    rw [witness2Forcing_def, map_smul, spectralSmallProj_eigen_of_ge hA 1 (by decide)]
  change opExp _ (-s) (smallPolyMap _ _ _ _ p + _) = _
  rw [hG0, zero_add, hFs, smallLinearOp_def, opExp_restrictScalars_smul,
    opExp_smallOp_eigen_of_ge hA 1 (by decide), smul_smul]
  simp

/-- In Witness 2, for every `X ∈ H_c`, the Lyapunov–Perron integrand is integrable on `(-∞, 0]`
and the Lyapunov–Perron integral evaluates identically to `(3 / 16) e_1`. -/
theorem witness2_lyapunovPerronIntegral_eq {X : EuclideanSpace ℂ (Fin 2)}
    (hX : X ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1)) :
    IntegrableOn
        (fun s : ℝ ↦
          opExp ((smallLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ) (-s)
            (smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1
              (bfBackwardSolConst
                ((coarseLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
                (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing) X s) +
              spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing))
        (Iic (0 : ℝ)) ∧
      lyapunovPerronIntegral
        ((coarseLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
        ((smallLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
        (smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1)
        (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing)
        (spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing) X =
        (3 / 16 : ℂ) • stdBasis 2 1 := by
  simp_rw [lyapunovPerronIntegral_apply, witness2_integrand_eq hX]
  exact integrableOn_smul_exp_Iic (3 / 16 : ℂ) (stdBasis 2 1)

/-- In Witness 2, both the forced-equilibrium manifold `h_eq(X) = (1 / 4) e_1` and the unforced
manifold `h_0(X) = 0` are `C^∞`, map `H_c` into `H_s`, and satisfy their respective exact
invariance PDEs everywhere on `H_c`. -/
theorem witness2_manifolds_properties :
    ContDiff ℂ ∞ witness2ManifoldEq ∧
    (∀ X ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1),
      witness2ManifoldEq X ∈ Set.range (spectralSmallProj (stdBasis 2) (stdBasis 2) 1)) ∧
    (∀ X ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1),
      fderiv ℂ witness2ManifoldEq X
        (coarseLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1 X +
          spectralCoarseProj (stdBasis 2) (stdBasis 2) 1
            (witness2Poly (fun _ ↦ X + witness2ManifoldEq X)) +
          spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing) =
      smallLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1 (witness2ManifoldEq X) +
        smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1 (X + witness2ManifoldEq X) +
        spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing) ∧
    ContDiff ℂ ∞ witness2ManifoldZero ∧
    (∀ X ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1),
      witness2ManifoldZero X ∈ Set.range (spectralSmallProj (stdBasis 2) (stdBasis 2) 1)) ∧
    (∀ X ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1),
      fderiv ℂ witness2ManifoldZero X
        (coarseLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1 X +
          spectralCoarseProj (stdBasis 2) (stdBasis 2) 1
            (witness2Poly (fun _ ↦ X + witness2ManifoldZero X))) =
      smallLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1 (witness2ManifoldZero X) +
        smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1 (X + witness2ManifoldZero X)) := by
  have hA := witness2_isBiorthogonal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness2ManifoldEq_def]
    exact contDiff_const
  · intro X _
    refine ⟨witness2ManifoldEq X, ?_⟩
    rw [witness2ManifoldEq_apply, map_smul, spectralSmallProj_eigen_of_ge hA 1 (by decide)]
  · intro X hX
    have hX1 : X 1 = 0 := witness2_coord_one_eq_zero hX
    have hder : fderiv ℂ witness2ManifoldEq X = 0 := by
      rw [witness2ManifoldEq_def]
      exact fderiv_const_apply ((1 / 4 : ℂ) • stdBasis 2 1)
    rw [hder, zero_apply]
    have hlin : smallLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1 (witness2ManifoldEq X) =
        (-(1 / 4 : ℂ)) • stdBasis 2 1 := by
      rw [witness2ManifoldEq_apply, smallLinearOp_def, map_smul,
        smallOp_eigen_of_ge hA 1 (by decide), smul_smul, witness2Lam_one]
      congr 1; ring
    have hpoly : smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1
        (X + witness2ManifoldEq X) = (1 / 16 : ℂ) • stdBasis 2 1 := by
      rw [smallPolyMap_apply, witness2Poly_apply, map_smul,
        spectralSmallProj_eigen_of_ge hA 1 (by decide)]
      congr 1
      simp [hX1]
      norm_num
    have hF : spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing =
        (3 / 16 : ℂ) • stdBasis 2 1 := by
      rw [witness2Forcing_def, map_smul, spectralSmallProj_eigen_of_ge hA 1 (by decide)]
    rw [hlin, hpoly, hF, ← add_smul, ← add_smul]
    have hzero : (-(1 / 4 : ℂ)) + (1 / 16 : ℂ) + (3 / 16 : ℂ) = 0 := by norm_num
    rw [hzero, zero_smul]
  · rw [witness2ManifoldZero_def]
    exact contDiff_const
  · intro X _
    exact ⟨0, map_zero _⟩
  · intro X hX
    have hX1 : X 1 = 0 := witness2_coord_one_eq_zero hX
    have hder : fderiv ℂ witness2ManifoldZero X = 0 := by
      rw [witness2ManifoldZero_def]
      exact fderiv_const_apply (0 : EuclideanSpace ℂ (Fin 2))
    rw [hder, witness2ManifoldZero_apply, map_zero, zero_add, add_zero, smallPolyMap_apply,
      witness2Poly_apply, hX1]
    simp

/-- In Witness 2, neither the forced-equilibrium invariant manifold `h_eq` nor the unforced
invariant manifold `h_0` satisfies `‖𝔍_F(X) - h(X)‖ = o(‖X‖^2)` near `0` in `H_c`. -/
theorem witness2_not_isLittleO :
    ¬ ((fun X : EuclideanSpace ℂ (Fin 2) ↦
        lyapunovPerronIntegral
          ((coarseLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          ((smallLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          (smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1)
          (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing)
          (spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing) X -
        witness2ManifoldEq X)
      =o[𝓝[Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1)]
        (0 : EuclideanSpace ℂ (Fin 2))]
      fun X ↦ ‖X‖ ^ 2) ∧
    ¬ ((fun X : EuclideanSpace ℂ (Fin 2) ↦
        lyapunovPerronIntegral
          ((coarseLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          ((smallLinearOp witness2Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          (smallPolyMap witness2Poly (stdBasis 2) (stdBasis 2) 1)
          (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing)
          (spectralSmallProj (stdBasis 2) (stdBasis 2) 1 witness2Forcing) X -
        witness2ManifoldZero X)
      =o[𝓝[Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1)]
        (0 : EuclideanSpace ℂ (Fin 2))]
      fun X ↦ ‖X‖ ^ 2) := by
  have h0_mem : (0 : EuclideanSpace ℂ (Fin 2)) ∈
      Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1) := ⟨0, map_zero _⟩
  have hJ0 := (witness2_lyapunovPerronIntegral_eq h0_mem).2
  refine ⟨not_isLittleO_nhdsWithin_of_apply_ne_zero h0_mem ?_ (by decide),
    not_isLittleO_nhdsWithin_of_apply_ne_zero h0_mem ?_ (by decide)⟩
  · rw [hJ0, witness2ManifoldEq_apply, ← sub_smul]
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
    simp at h1
    norm_num at h1
  · rw [hJ0, witness2ManifoldZero_apply, sub_zero]
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
    simp at h1

end Witness2

/-! ### Witness 3: Non-uniqueness of `o(‖X‖^2)` Taylor jet when `F = 0` under `Eq_NR` alone -/

section Witness3

/-- Eigenvalue spectrum `![-1, -2, -3]` for Witness 3. -/
def witness3Lam : Fin 3 → ℂ := ![-1, -2, -3]

/-- Definitional equality for `witness3Lam`. -/
lemma witness3Lam_def : witness3Lam = ![-1, -2, -3] := by rfl

@[simp] private lemma witness3Lam_zero : witness3Lam 0 = -1 := by simp [witness3Lam_def]
@[simp] private lemma witness3Lam_one : witness3Lam 1 = -2 := by simp [witness3Lam_def]
@[simp] private lemma witness3Lam_two : witness3Lam 2 = -3 := by simp [witness3Lam_def]

/-- Diagonal linear operator for Witness 3. -/
def witness3Op : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  diagOp witness3Lam

/-- Definitional equality for `witness3Op`. -/
lemma witness3Op_def : witness3Op = diagOp witness3Lam := by rfl

/-- Symmetric quadratic nonlinearity `G_2(y) = y_0^2 e_2` for Witness 3. -/
def witness3Poly :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 3))
      (EuclideanSpace ℂ (Fin 3)) :=
  coordMonomialMap ![0, 0] (stdBasis 3 2)

/-- Definitional equality for `witness3Poly`. -/
lemma witness3Poly_def : witness3Poly = coordMonomialMap ![0, 0] (stdBasis 3 2) := by rfl

/-- Evaluation of `witness3Poly` on a pair of vectors. -/
@[simp]
lemma witness3Poly_apply (u : Fin 2 → EuclideanSpace ℂ (Fin 3)) :
    witness3Poly u = (u 0 0 * u 1 0) • stdBasis 3 2 := by
  rw [witness3Poly_def]
  simp [coordMonomialMap_apply, Fin.prod_univ_two]

/-- Diagonal evaluation of `witness3Poly`. -/
lemma witness3Poly_diag (y : EuclideanSpace ℂ (Fin 3)) :
    witness3Poly (fun _ ↦ y) = (y 0 ^ 2) • stdBasis 3 2 := by
  rw [witness3Poly_apply, sq]

/-- Holomorphic invariant manifold `h(X) = (X_0^2 + X_0 X_1) e_2` for Witness 3. -/
def witness3Manifold (X : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  (X 0 ^ 2 + X 0 * X 1) • stdBasis 3 2

/-- Definitional equality for `witness3Manifold`. -/
lemma witness3Manifold_def :
    witness3Manifold = fun X : EuclideanSpace ℂ (Fin 3) ↦
      (X 0 ^ 2 + X 0 * X 1) • stdBasis 3 2 := by rfl

/-- Evaluation of `witness3Manifold`. -/
@[simp]
lemma witness3Manifold_apply (X : EuclideanSpace ℂ (Fin 3)) :
    witness3Manifold X = (X 0 ^ 2 + X 0 * X 1) • stdBasis 3 2 := by rfl

private lemma witness3_isBiorthogonal :
    IsBiorthogonalEigenbasis witness3Op witness3Lam (stdBasis 3) (stdBasis 3) := by
  rw [witness3Op_def]; exact isBiorthogonalEigenbasis_diagOp witness3Lam

private lemma witness3_nonResonance :
    SatisfiesNonResonance 2 witness3Lam witness3Poly (stdBasis 3) (stdBasis 3) := by
  rw [satisfiesNonResonance_def]
  intro j n hj hn hG
  rw [interactionCoeff_def, witness3Poly_apply, inner_smul_right, inner_stdBasis_left,
    stdBasis_apply] at hG
  fin_cases n
  · simp at hn
  · simp at hn
  · have hj0 : j 0 = 0 ∨ j 0 = 1 := by have := hj 0; omega
    have hj1 : j 1 = 0 ∨ j 1 = 1 := by have := hj 1; omega
    rcases hj0 with h0 | h0 <;> rcases hj1 with h1 | h1
    · simp [Fin.sum_univ_two, h0, h1]; norm_num
    · exfalso; apply hG; simp [h0, h1]
    · exfalso; apply hG; simp [h0, h1]
    · exfalso; apply hG; simp [h0, h1]

/-- All standing hypotheses (biorthogonal eigenbasis, real-part ordering, spectral separation,
small-scale stability, non-resonance `Eq_NR`, and symmetry of `G_2`) hold for Witness 3. -/
theorem witness3_standing_hypotheses :
    IsBiorthogonalEigenbasis witness3Op witness3Lam (stdBasis 3) (stdBasis 3) ∧
    (∀ i j : Fin 3, i ≤ j → (witness3Lam j).re ≤ (witness3Lam i).re) ∧
    (witness3Lam ⟨2, by decide⟩).re < (witness3Lam ⟨1, by decide⟩).re ∧
    (∀ n : Fin 3, 2 ≤ n.val → (witness3Lam n).re < 0) ∧
    SatisfiesNonResonance 2 witness3Lam witness3Poly (stdBasis 3) (stdBasis 3) ∧
    (∀ (σ : Equiv.Perm (Fin 2)) (u : Fin 2 → EuclideanSpace ℂ (Fin 3)),
      witness3Poly (u ∘ σ) = witness3Poly u) := by
  have hA := witness3_isBiorthogonal
  refine ⟨hA, ?_, by simp; norm_num, ?_, witness3_nonResonance, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp
    norm_num
  · intro n hn
    fin_cases n <;> (try exact absurd hn (by decide))
    simp
  · intro σ u
    rw [witness3Poly_apply, witness3Poly_apply]
    rcases perm_fin2 σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, mul_comm]

private lemma hasFDerivAt_witness3Manifold (X : EuclideanSpace ℂ (Fin 3)) :
    HasFDerivAt witness3Manifold
      (((2 * X 0 + X 1) • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3) +
        X 0 • EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 3)).smulRight (stdBasis 3 2)) X := by
  let p0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)
  let p1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 3)
  have hfun : witness3Manifold = fun Y : EuclideanSpace ℂ (Fin 3) ↦
      (p0 Y * p0 Y + p0 Y * p1 Y) • stdBasis 3 2 := by
    funext Y
    simp [witness3Manifold_apply, p0, p1, sq]
  rw [hfun]
  have hsq : HasFDerivAt (fun Y ↦ p0 Y * p0 Y) (p0 X • p0 + p0 X • p0) X :=
    p0.hasFDerivAt.mul p0.hasFDerivAt
  have hmul : HasFDerivAt (fun Y ↦ p0 Y * p1 Y) (p0 X • p1 + p1 X • p0) X :=
    p0.hasFDerivAt.mul p1.hasFDerivAt
  have hsum : HasFDerivAt (fun Y ↦ p0 Y * p0 Y + p0 Y * p1 Y)
      ((2 * X 0 + X 1) • p0 + X 0 • p1) X := by
    convert hsq.add hmul using 1
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, p0, p1,
      PiLp.proj_apply, smul_eq_mul]
    ring
  exact hsum.smul_const (stdBasis 3 2)

/-- In Witness 3, `witness3Manifold` is `C^∞`, vanishes to second order at `0`, maps `H_c` into
`H_s`, and satisfies the exact unforced invariance PDE everywhere on `H_c`. -/
theorem witness3_manifold_invariant :
    ContDiff ℂ ∞ witness3Manifold ∧
    witness3Manifold 0 = 0 ∧
    fderiv ℂ witness3Manifold 0 = 0 ∧
    (∀ X ∈ Set.range (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2),
      witness3Manifold X ∈ Set.range (spectralSmallProj (stdBasis 3) (stdBasis 3) 2)) ∧
    (∀ X ∈ Set.range (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2),
      fderiv ℂ witness3Manifold X
        (coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2 X +
          spectralCoarseProj (stdBasis 3) (stdBasis 3) 2
            (witness3Poly (fun _ ↦ X + witness3Manifold X))) =
      smallLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2 (witness3Manifold X) +
        smallPolyMap witness3Poly (stdBasis 3) (stdBasis 3) 2 (X + witness3Manifold X)) := by
  have hA := witness3_isBiorthogonal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let p0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)
    let p1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 3)
    have hfun : witness3Manifold = fun Y : EuclideanSpace ℂ (Fin 3) ↦
        (p0 Y ^ 2 + p0 Y * p1 Y) • stdBasis 3 2 := by
      funext Y; simp [witness3Manifold_apply, p0, p1]
    rw [hfun]
    exact (((p0.contDiff.pow 2).add (p0.contDiff.mul p1.contDiff)).smul contDiff_const)
  · simp [witness3Manifold_apply]
  · rw [(hasFDerivAt_witness3Manifold 0).fderiv]
    ext v
    simp
  · intro X _
    refine ⟨witness3Manifold X, ?_⟩
    rw [witness3Manifold_apply, map_smul, spectralSmallProj_eigen_of_ge hA 2 (by decide)]
  · intro X _
    have hGc0 : spectralCoarseProj (stdBasis 3) (stdBasis 3) 2
        (witness3Poly (fun _ ↦ X + witness3Manifold X)) = 0 := by
      rw [witness3Poly_diag, map_smul, spectralCoarseProj_eigen_of_ge hA 2 (by decide), smul_zero]
    have hAc0 : coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2 X 0 = -X 0 := by
      rw [← inner_stdBasis_left 3 0, coarseLinearOp_apply,
        inner_eStar_spectralCoarseProj hA 2 0]
      simp [inner_stdBasis_left, witness3Op_def]
    have hAc1 : coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2 X 1 = -2 * X 1 := by
      rw [← inner_stdBasis_left 3 1, coarseLinearOp_apply,
        inner_eStar_spectralCoarseProj hA 2 1]
      simp [inner_stdBasis_left, witness3Op_def]
    rw [hGc0, add_zero, (hasFDerivAt_witness3Manifold X).fderiv,
      ContinuousLinearMap.smulRight_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
      PiLp.proj_apply, PiLp.proj_apply, hAc0, hAc1, smul_eq_mul, smul_eq_mul]
    have hlin : smallLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2 (witness3Manifold X) =
        (-3 * (X 0 ^ 2 + X 0 * X 1)) • stdBasis 3 2 := by
      rw [witness3Manifold_apply, smallLinearOp_def, map_smul,
        smallOp_eigen_of_ge hA 2 (by decide), smul_smul, witness3Lam_two]
      congr 1; ring
    have hpoly : smallPolyMap witness3Poly (stdBasis 3) (stdBasis 3) 2
        (X + witness3Manifold X) = (X 0 ^ 2) • stdBasis 3 2 := by
      rw [smallPolyMap_apply, witness3Poly_diag, map_smul,
        spectralSmallProj_eigen_of_ge hA 2 (by decide)]
      congr 1
      simp [witness3Manifold_apply]
    rw [hlin, hpoly, ← add_smul]
    congr 1
    ring

/-- Along the coarse ray `X_t = t (e_0 + e_1)`, the unforced Lyapunov–Perron integrand in
Witness 3 is integrable on `(-∞, 0]`, `𝔍_0(X_t) = t^2 e_2`, while `h(X_t) = 2 t^2 e_2`. -/
theorem witness3_lyapunovPerronIntegralUnforced_ray (t : ℝ) :
    let Xt : EuclideanSpace ℂ (Fin 3) := (t : ℂ) • (stdBasis 3 0 + stdBasis 3 1)
    Xt ∈ Set.range (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2) ∧
    IntegrableOn
      (fun s : ℝ ↦
        opExp ((smallLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ) (-s)
          (smallPolyMap witness3Poly (stdBasis 3) (stdBasis 3) 2
            (opExp ((coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
              s Xt)))
      (Iic (0 : ℝ)) ∧
    lyapunovPerronIntegralUnforced
      ((coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
      ((smallLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
      (smallPolyMap witness3Poly (stdBasis 3) (stdBasis 3) 2) Xt =
      ((t : ℂ) ^ 2) • stdBasis 3 2 ∧
    witness3Manifold Xt = (2 * (t : ℂ) ^ 2) • stdBasis 3 2 := by
  intro Xt
  have hA := witness3_isBiorthogonal
  have hXt_proj : spectralCoarseProj (stdBasis 3) (stdBasis 3) 2 Xt = Xt := by
    simp only [Xt, map_smul, map_add,
      spectralCoarseProj_eigen_of_lt hA 2 (j := 0) (by decide),
      spectralCoarseProj_eigen_of_lt hA 2 (j := 1) (by decide)]
  have hXt_mem : Xt ∈ Set.range (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2) :=
    ⟨Xt, hXt_proj⟩
  have hint_eq : ∀ s : ℝ,
      opExp ((smallLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ) (-s)
        (smallPolyMap witness3Poly (stdBasis 3) (stdBasis 3) 2
          (opExp ((coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
            s Xt)) =
      (((t : ℂ) ^ 2) * Complex.exp (s : ℂ)) • stdBasis 3 2 := by
    intro s
    have hflow : opExp ((coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
        s Xt =
        ((t : ℂ) * Complex.exp (-(s : ℂ))) • stdBasis 3 0 +
          ((t : ℂ) * Complex.exp (-2 * (s : ℂ))) • stdBasis 3 1 := by
      simp only [Xt, coarseLinearOp_def, opExp_restrictScalars_smul, map_add,
        opExp_coarseOp_eigen_of_lt hA 2 (j := 0) (by decide),
        opExp_coarseOp_eigen_of_lt hA 2 (j := 1) (by decide), smul_add, smul_smul,
        witness3Lam_zero, witness3Lam_one]
      rw [show (s : ℂ) * (-1) = -(s : ℂ) by ring, show (s : ℂ) * (-2) = -2 * (s : ℂ) by ring]
    have hcoord0 :
        (opExp ((coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
          s Xt) 0 = (t : ℂ) * Complex.exp (-(s : ℂ)) := by
      rw [hflow]; simp
    rw [smallPolyMap_apply, witness3Poly_diag, hcoord0, map_smul,
      spectralSmallProj_eigen_of_ge hA 2 (by decide), smallLinearOp_def,
      opExp_restrictScalars_smul, opExp_smallOp_eigen_of_ge hA 2 (by decide), smul_smul]
    congr 1
    simp only [witness3Lam_two, Complex.ofReal_neg, mul_neg]
    rw [show -(-(s : ℂ) * 3) = (s : ℂ) * 3 by ring]
    calc ((t : ℂ) * Complex.exp (-(s : ℂ))) ^ 2 * Complex.exp ((s : ℂ) * 3)
        = (t : ℂ) ^ 2 * (Complex.exp (-(s : ℂ)) * Complex.exp (-(s : ℂ)) *
            Complex.exp ((s : ℂ) * 3)) := by ring
      _ = (t : ℂ) ^ 2 * Complex.exp (s : ℂ) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; ring
  have hlp := integrableOn_smul_exp_Iic ((t : ℂ) ^ 2) (stdBasis 3 2)
  have hman : witness3Manifold Xt = (2 * (t : ℂ) ^ 2) • stdBasis 3 2 := by
    rw [witness3Manifold_apply]
    congr 1
    simp only [Xt, PiLp.smul_apply, PiLp.add_apply, stdBasis_apply, smul_eq_mul]
    simp; ring
  refine ⟨hXt_mem, ?_, ?_, hman⟩
  · simp_rw [hint_eq]; exact hlp.1
  · simp_rw [lyapunovPerronIntegralUnforced_apply, hint_eq]; exact hlp.2

/-- In Witness 3, the difference `𝔍_0(X) - h(X)` is not `o(‖X‖^2)` as `X → 0` inside `H_c`. -/
theorem witness3_not_isLittleO :
    ¬ ((fun X : EuclideanSpace ℂ (Fin 3) ↦
        lyapunovPerronIntegralUnforced
          ((coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
          ((smallLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
          (smallPolyMap witness3Poly (stdBasis 3) (stdBasis 3) 2) X -
        witness3Manifold X)
      =o[𝓝[Set.range (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2)]
        (0 : EuclideanSpace ℂ (Fin 3))]
      fun X ↦ ‖X‖ ^ 2) := by
  intro ho
  have hfilt := Asymptotics.isLittleO_iff.1 ho (by norm_num : (0 : ℝ) < 1 / 4)
  let γ : ℝ → EuclideanSpace ℂ (Fin 3) := fun t ↦ (t : ℂ) • (stdBasis 3 0 + stdBasis 3 1)
  have hγ_cont : Continuous γ :=
    Complex.continuous_ofReal.smul continuous_const
  have hγ_zero : γ 0 = 0 := by simp [γ]
  have hγ_tendsto :
      Tendsto γ (𝓝[>] (0 : ℝ))
        (𝓝[Set.range (spectralCoarseProj (stdBasis 3) (stdBasis 3) 2)] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ ?_ ?_
    · have h0 : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (γ 0)) := hγ_cont.continuousAt.tendsto
      rw [hγ_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · exact Filter.Eventually.of_forall fun t ↦ (witness3_lyapunovPerronIntegralUnforced_ray t).1
  have hev := hγ_tendsto.eventually hfilt
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht_le, ht_pos⟩ := (hev.and hpos_ev).exists
  obtain ⟨_, _, hJ, hM⟩ := witness3_lyapunovPerronIntegralUnforced_ray t
  have hdiff_norm :
      ‖lyapunovPerronIntegralUnforced
          ((coarseLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
          ((smallLinearOp witness3Op (stdBasis 3) (stdBasis 3) 2).restrictScalars ℝ)
          (smallPolyMap witness3Poly (stdBasis 3) (stdBasis 3) 2) (γ t) -
        witness3Manifold (γ t)‖ = t ^ 2 := by
    dsimp only [γ]
    rw [hJ, hM, ← sub_smul, norm_smul, norm_stdBasis 3 2, mul_one]
    have hsub : (t : ℂ) ^ 2 - 2 * (t : ℂ) ^ 2 = -((t : ℂ) ^ 2) := by ring
    rw [hsub, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hγ_norm_sq : ‖γ t‖ ^ 2 = 2 * t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [γ, Real.norm_eq_abs, sq_abs]
    ring
  rw [hdiff_norm, hγ_norm_sq, Real.norm_of_nonneg (by positivity)] at ht_le
  nlinarith [sq_pos_of_pos ht_pos]

end Witness3

/-! ### Witness 4: Missing `Π_s` Projection in `Eq_homological_NDS` -/

section Witness4

/-- Eigenvalue spectrum `![1, -1]` for Witness 4. -/
def witness4Lam : Fin 2 → ℂ := ![1, -1]

/-- Definitional equality for `witness4Lam`. -/
lemma witness4Lam_def : witness4Lam = ![1, -1] := by rfl

@[simp] private lemma witness4Lam_zero : witness4Lam 0 = 1 := by simp [witness4Lam_def]
@[simp] private lemma witness4Lam_one : witness4Lam 1 = -1 := by simp [witness4Lam_def]

/-- Diagonal linear operator for Witness 4. -/
def witness4Op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagOp witness4Lam

/-- Definitional equality for `witness4Op`. -/
lemma witness4Op_def : witness4Op = diagOp witness4Lam := by rfl

/-- Symmetric quadratic nonlinearity `G_2(y) = y_0^2 e_0` for Witness 4. -/
def witness4Poly :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  coordMonomialMap ![0, 0] (stdBasis 2 0)

/-- Definitional equality for `witness4Poly`. -/
lemma witness4Poly_def : witness4Poly = coordMonomialMap ![0, 0] (stdBasis 2 0) := by rfl

/-- Evaluation of `witness4Poly` on a pair of vectors. -/
@[simp]
lemma witness4Poly_apply (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    witness4Poly u = (u 0 0 * u 1 0) • stdBasis 2 0 := by
  rw [witness4Poly_def]
  simp [coordMonomialMap_apply, Fin.prod_univ_two]

/-- Coarse base point `X = e_0` for Witness 4. -/
def witness4Point : EuclideanSpace ℂ (Fin 2) := stdBasis 2 0

/-- Definitional equality for `witness4Point`. -/
lemma witness4Point_def : witness4Point = stdBasis 2 0 := by rfl

private lemma witness4_isBiorthogonal :
    IsBiorthogonalEigenbasis witness4Op witness4Lam (stdBasis 2) (stdBasis 2) := by
  rw [witness4Op_def]; exact isBiorthogonalEigenbasis_diagOp witness4Lam

/-- All standing hypotheses hold for Witness 4, `witness4Point ∈ H_c`,
`Π_s G_2(witness4Point) = 0`, and `G_2(witness4Point) = e_0 ≠ 0`. -/
theorem witness4_standing_hypotheses :
    IsBiorthogonalEigenbasis witness4Op witness4Lam (stdBasis 2) (stdBasis 2) ∧
    (∀ i j : Fin 2, i ≤ j → (witness4Lam j).re ≤ (witness4Lam i).re) ∧
    (witness4Lam ⟨1, by decide⟩).re < (witness4Lam ⟨0, by decide⟩).re ∧
    (∀ n : Fin 2, 1 ≤ n.val → (witness4Lam n).re < 0) ∧
    SatisfiesNonResonance 1 witness4Lam witness4Poly (stdBasis 2) (stdBasis 2) ∧
    (∀ (σ : Equiv.Perm (Fin 2)) (u : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      witness4Poly (u ∘ σ) = witness4Poly u) ∧
    witness4Point ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1) ∧
    smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1 witness4Point = 0 ∧
    witness4Poly (fun _ ↦ witness4Point) = stdBasis 2 0 ∧
    witness4Poly (fun _ ↦ witness4Point) ≠ 0 := by
  have hA := witness4_isBiorthogonal
  have hG : witness4Poly (fun _ ↦ witness4Point) = stdBasis 2 0 := by
    rw [witness4Poly_apply, witness4Point_def]; simp
  refine ⟨hA, ?_, by simp, ?_, ?_, ?_, ?_, ?_, hG, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp
  · intro n hn
    fin_cases n <;> (try exact absurd hn (by decide))
    simp
  · refine satisfiesNonResonance_of_re_nonneg (fun n hn ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases n <;> (try exact absurd hn (by decide))
      simp
    · fin_cases j <;> (try exact absurd hj (by decide))
      simp
  · intro σ u
    rw [witness4Poly_apply, witness4Poly_apply]
    rcases perm_fin2 σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, mul_comm]
  · refine ⟨witness4Point, ?_⟩
    rw [witness4Point_def, spectralCoarseProj_eigen_of_lt hA 1 (by decide)]
  · rw [smallPolyMap_apply, hG, spectralSmallProj_eigen_of_lt hA 1 (by decide)]
  · rw [hG]; exact stdBasis_ne_zero 2 0

/-- In Witness 4 (with zero forcing `F = 0`), the perturbed homological PDE LHS and RHS converge
as `τ → ∞` to `Π_s G_2(e_0) = 0`, which is strictly unequal to the unprojected value
`G_2(e_0) = e_0` written in `Eq_homological_NDS`. -/
theorem witness4_homological_rhs_mismatch (t : ℝ) :
    Tendsto
      (fun τ : ℝ ↦
        deriv (fun s ↦ bfForwardSolZeroCoarse
          ((coarseLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          ((smallLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          (smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1)
          0 τ witness4Point s) t +
        homologicalOp
          ((coarseLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          ((smallLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          (fun Y ↦ bfForwardSolZeroCoarse
            ((coarseLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
            ((smallLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
            (smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1)
            0 τ Y t) witness4Point)
      atTop (𝓝 (smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1 witness4Point)) ∧
    smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1 witness4Point = 0 ∧
    smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1 witness4Point ≠
      witness4Poly (fun _ ↦ witness4Point) ∧
    ¬ Tendsto
      (fun τ : ℝ ↦
        deriv (fun s ↦ bfForwardSolZeroCoarse
          ((coarseLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          ((smallLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          (smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1)
          0 τ witness4Point s) t +
        homologicalOp
          ((coarseLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          ((smallLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          (fun Y ↦ bfForwardSolZeroCoarse
            ((coarseLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
            ((smallLinearOp witness4Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
            (smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1)
            0 τ Y t) witness4Point)
      atTop (𝓝 (witness4Poly (fun _ ↦ witness4Point))) := by
  obtain ⟨hA, _, _, hstable, hNR, _, hXmem, hGs0, _, hGne0⟩ := witness4_standing_hypotheses
  have hX : spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness4Point = witness4Point :=
    (mem_range_spectralCoarseProj_iff hA 1 witness4Point).1 hXmem
  have htend_all := lemma_foundation_homological_pde_tendsto hA 1 witness4Poly hstable hNR
    (Fs := fun _ ↦ 0) continuous_const ⟨0, fun _ ↦ by simp⟩ witness4Point hX t
  have hFzero : (fun _ : ℝ ↦ (0 : EuclideanSpace ℂ (Fin 2))) = 0 := rfl
  have hlim := htend_all.2.2.2
  simp only [map_zero, add_zero] at hlim
  rw [hFzero] at hlim
  have hne : smallPolyMap witness4Poly (stdBasis 2) (stdBasis 2) 1 witness4Point ≠
      witness4Poly (fun _ ↦ witness4Point) := by
    rw [hGs0]
    exact hGne0.symm
  refine ⟨hlim, hGs0, hne, fun hbad ↦ hne (tendsto_nhds_unique hlim hbad)⟩

end Witness4

/-! ### Witness 5: Non-Resonance Obstruction to `Eq_homological_NDS` -/

section Witness5

/-- Eigenvalue spectrum `![-2, -3]` for Witness 5. -/
def witness5Lam : Fin 2 → ℂ := ![-2, -3]

/-- Definitional equality for `witness5Lam`. -/
lemma witness5Lam_def : witness5Lam = ![-2, -3] := by rfl

@[simp] private lemma witness5Lam_zero : witness5Lam 0 = -2 := by simp [witness5Lam_def]
@[simp] private lemma witness5Lam_one : witness5Lam 1 = -3 := by simp [witness5Lam_def]

/-- Diagonal linear operator for Witness 5. -/
def witness5Op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagOp witness5Lam

/-- Definitional equality for `witness5Op`. -/
lemma witness5Op_def : witness5Op = diagOp witness5Lam := by rfl

/-- Symmetric quadratic nonlinearity `G_2(y) = y_0^2 e_1` for Witness 5. -/
def witness5Poly :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  coordMonomialMap ![0, 0] (stdBasis 2 1)

/-- Definitional equality for `witness5Poly`. -/
lemma witness5Poly_def : witness5Poly = coordMonomialMap ![0, 0] (stdBasis 2 1) := by rfl

/-- Evaluation of `witness5Poly` on a pair of vectors. -/
@[simp]
lemma witness5Poly_apply (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    witness5Poly u = (u 0 0 * u 1 0) • stdBasis 2 1 := by
  rw [witness5Poly_def]
  simp [coordMonomialMap_apply, Fin.prod_univ_two]

/-- Coarse base point `X = e_0` for Witness 5. -/
def witness5Point : EuclideanSpace ℂ (Fin 2) := stdBasis 2 0

/-- Definitional equality for `witness5Point`. -/
lemma witness5Point_def : witness5Point = stdBasis 2 0 := by rfl

private lemma witness5_isBiorthogonal :
    IsBiorthogonalEigenbasis witness5Op witness5Lam (stdBasis 2) (stdBasis 2) := by
  rw [witness5Op_def]; exact isBiorthogonalEigenbasis_diagOp witness5Lam

/-- All standing hypotheses of `Eq_homological_NDS` except non-resonance `Eq_NR` hold for
Witness 5 (`λ = (-2, -3)`, `m_c = 1`, `G_2(y) = y_0^2 e_1`), with `X = e_0 ∈ H_c` and
`Π_s G_2(X) = G_2(X) = e_1 ≠ 0`, while `(-3) - (-2 + -2) = 1 > 0` violates
`SatisfiesNonResonance`. -/
theorem witness5_standing_hypotheses :
    IsBiorthogonalEigenbasis witness5Op witness5Lam (stdBasis 2) (stdBasis 2) ∧
    (∀ i j : Fin 2, i ≤ j → (witness5Lam j).re ≤ (witness5Lam i).re) ∧
    (witness5Lam ⟨1, by decide⟩).re < (witness5Lam ⟨0, by decide⟩).re ∧
    (∀ n : Fin 2, 1 ≤ n.val → (witness5Lam n).re < 0) ∧
    (∀ (σ : Equiv.Perm (Fin 2)) (u : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      witness5Poly (u ∘ σ) = witness5Poly u) ∧
    witness5Point ∈ Set.range (spectralCoarseProj (stdBasis 2) (stdBasis 2) 1) ∧
    smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1 witness5Point =
      witness5Poly (fun _ ↦ witness5Point) ∧
    smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1 witness5Point ≠ 0 ∧
    ¬ SatisfiesNonResonance 1 witness5Lam witness5Poly (stdBasis 2) (stdBasis 2) := by
  have hA := witness5_isBiorthogonal
  have hG : witness5Poly (fun _ ↦ witness5Point) = stdBasis 2 1 := by
    rw [witness5Poly_apply, witness5Point_def]; simp
  have hGs : smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1 witness5Point =
      witness5Poly (fun _ ↦ witness5Point) := by
    rw [smallPolyMap_apply, hG, spectralSmallProj_eigen_of_ge hA 1 (by decide)]
  refine ⟨hA, ?_, by simp; norm_num, ?_, ?_, ?_, hGs, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp; norm_num
  · intro n hn
    fin_cases n <;> (try exact absurd hn (by decide))
    simp
  · intro σ u
    rw [witness5Poly_apply, witness5Poly_apply]
    rcases perm_fin2 σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, mul_comm]
  · refine ⟨witness5Point, ?_⟩
    rw [witness5Point_def, spectralCoarseProj_eigen_of_lt hA 1 (by decide)]
  · rw [hGs, hG]; exact stdBasis_ne_zero 2 1
  · intro hNR
    rw [satisfiesNonResonance_def] at hNR
    have hlt := hNR (fun _ ↦ (0 : Fin 2)) 1 (fun _ ↦ by decide) (by decide) ?_
    · simp at hlt; norm_num at hlt
    · rw [interactionCoeff_def, witness5Poly_apply, inner_smul_right, inner_stdBasis_left,
        stdBasis_apply]
      simp

/-- In Witness 5 (with zero forcing `F = 0`), the boundary term
`exp (τ A_s) G_s(exp (-τ A_c) e_0)` equals `exp (τ) e_1` for all `τ : ℝ`, so both this boundary
term and `(∂_t + 𝓛_A) Φ_τ(e_0, t)` fail to converge to any limit as `τ → ∞`. -/
theorem witness5_homological_diverges (t : ℝ) :
    (∀ τ : ℝ,
      opExp ((smallLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ) τ
        (smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1
          (opExp ((coarseLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
            (-τ) witness5Point)) =
        Complex.exp (τ : ℂ) • stdBasis 2 1) ∧
    (∀ L : EuclideanSpace ℂ (Fin 2), ¬ Tendsto
      (fun τ : ℝ ↦
        opExp ((smallLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ) τ
          (smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1
            (opExp ((coarseLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
              (-τ) witness5Point)))
      atTop (𝓝 L)) ∧
    (∀ L : EuclideanSpace ℂ (Fin 2), ¬ Tendsto
      (fun τ : ℝ ↦
        deriv (fun s ↦ bfForwardSolZeroCoarse
          ((coarseLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          ((smallLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          (smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1)
          0 τ witness5Point s) t +
        homologicalOp
          ((coarseLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          ((smallLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
          (fun Y ↦ bfForwardSolZeroCoarse
            ((coarseLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
            ((smallLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ)
            (smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1)
            0 τ Y t) witness5Point)
      atTop (𝓝 L)) := by
  have hA := witness5_isBiorthogonal
  have hX : spectralCoarseProj (stdBasis 2) (stdBasis 2) 1 witness5Point = witness5Point := by
    rw [witness5Point_def, spectralCoarseProj_eigen_of_lt hA 1 (by decide)]
  let Ac := (coarseLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ
  let As := (smallLinearOp witness5Op (stdBasis 2) (stdBasis 2) 1).restrictScalars ℝ
  let Gs := smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1
  let bdy : ℝ → EuclideanSpace ℂ (Fin 2) := fun τ ↦ opExp As τ (Gs (opExp Ac (-τ) witness5Point))
  have hboundary : ∀ τ : ℝ, bdy τ = Complex.exp (τ : ℂ) • stdBasis 2 1 := by
    intro τ
    have hcoarse : opExp Ac (-τ) witness5Point = Complex.exp (2 * (τ : ℂ)) • stdBasis 2 0 := by
      dsimp only [Ac]
      rw [coarseLinearOp_def, opExp_coarseOp_apply_coarse hA 1 witness5Point hX (-τ),
        Finset.sum_eq_single (0 : Fin 2)]
      · rw [witness5Point_def, inner_stdBasis_left, stdBasis_apply]
        simp only [↓reduceIte, mul_one, Complex.ofReal_neg, witness5Lam_zero]
        congr 1; ring
      · intro j hj hj0; have hj' : j.val < 1 := (Finset.mem_filter.1 hj).2; omega
      · exact fun h0 ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ 0, by decide⟩) h0
    dsimp only [bdy]
    rw [hcoarse]
    dsimp only [As, Gs]
    rw [smallLinearOp_def, smallPolyMap_apply, opExp_smallOp_apply_smallProj hA 1 τ,
      Finset.sum_eq_single (1 : Fin 2)]
    · rw [witness5Poly_apply, inner_smul_right, inner_stdBasis_left, stdBasis_apply]
      simp only [↓reduceIte, mul_one, PiLp.smul_apply, stdBasis_apply, smul_eq_mul,
        witness5Lam_one]
      congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    · intro n hn hn1; have hn' : 1 ≤ n.val := (Finset.mem_filter.1 hn).2; omega
    · exact fun h1 ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ 1, by decide⟩) h1
  have hdiv : ∀ L : EuclideanSpace ℂ (Fin 2), ¬ Tendsto bdy atTop (𝓝 L) := by
    intro L hL
    have hnorm : Tendsto Real.exp atTop (𝓝 ‖L‖) := by
      simpa [hboundary, norm_smul, Complex.norm_exp, norm_stdBasis] using hL.norm
    have h1 := Filter.tendsto_atTop.1 Real.tendsto_exp_atTop (‖L‖ + 1)
    have h2 := hnorm.eventually (Iio_mem_nhds (by linarith : ‖L‖ < ‖L‖ + 1))
    obtain ⟨τ, hτ1, hτ2⟩ := (h1.and h2).exists
    linarith
  refine ⟨hboundary, hdiv, fun L hL ↦ ?_⟩
  have hpde : ∀ τ : ℝ, deriv (fun s ↦ bfForwardSolZeroCoarse Ac As Gs 0 τ witness5Point s) t +
      homologicalOp Ac As (fun Y ↦ bfForwardSolZeroCoarse Ac As Gs 0 τ Y t) witness5Point =
      Gs witness5Point - bdy τ := fun τ ↦ by
    simpa only [Pi.zero_apply, map_zero, sub_zero, add_zero] using
      lemma_foundation_homological_pde Ac As
        (contDiff_smallPolyMap witness5Poly (stdBasis 2) (stdBasis 2) 1) continuous_zero
        τ witness5Point t
  have hsub : Tendsto bdy atTop (𝓝 (Gs witness5Point - L)) := by
    refine ((tendsto_const_nhds (x := Gs witness5Point)).sub hL).congr'
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    rw [hpde τ, sub_sub_cancel]
  exact hdiv _ hsub

end Witness5

end Papers.arxiv_2307_06537

end
