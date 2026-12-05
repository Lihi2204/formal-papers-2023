module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
   Michael J. Martin, Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
   Bose-Einstein Condensates", arXiv:2309.08807, https://arxiv.org/abs/2309.08807. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
Michael J. Martin, and Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
Bose-Einstein Condensates", arXiv:2309.08807 (v1), https://arxiv.org/abs/2309.08807.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See Papers/arxiv_2309_08807/README.md.
-/

public import Papers.arxiv_2309_08807.LegendreBasis
public import Papers.arxiv_2309_08807.RamanNathEnsemble

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Legendre Moment Dynamics and Spectral Truncation Bound for BEC Splitting

Formalizes Section IV.B (`\eqref{eq:BEC_moment}`–`\eqref{eq:BEC_moment_C}`) of de Lima, Harter,
Martin, and Zlotnik, *"Optimal Ensemble Control of Matter-Wave Splitting in Bose-Einstein
Condensates"*, `arXiv:2309.08807v1`, under standard Lean axioms.

## Main declarations
- **Moment state & dynamics**: `Papers.arxiv_2309_08807.momentBlock`,
  `Papers.arxiv_2309_08807.momentBlockEquiv`, `Papers.arxiv_2309_08807.flattenMomentState`,
  `Papers.arxiv_2309_08807.becMomentMatrix`, `Papers.arxiv_2309_08807.becMomentRHS`,
  `Papers.arxiv_2309_08807.trueBecMomentMatrix`,
  `Papers.arxiv_2309_08807.transpose_becMomentMatrix`,
  `Papers.arxiv_2309_08807.inner_becMomentRHS_self`,
  `Papers.arxiv_2309_08807.norm_eq_of_becMomentODE`, `Papers.arxiv_2309_08807.becRestMoment`.
- **Moment ODE & spectral bound**: `Papers.arxiv_2309_08807.becMomentCouplingBlock`,
  `Papers.arxiv_2309_08807.exactTruncatedMoment`,
  `Papers.arxiv_2309_08807.momentClosureRemainder`,
  `Papers.arxiv_2309_08807.hasDerivAt_vecLegendreMoment_becEnsemble`,
  `Papers.arxiv_2309_08807.hasDerivAt_exactTruncatedMoment_becEnsemble`,
  `Papers.arxiv_2309_08807.norm_exactTruncatedMoment_sub_le`,
  `Papers.arxiv_2309_08807.tendsto_norm_vecLegendreMoment_atTop`.

## Source correspondence
- Section IV.B (`\eqref{eq:BEC_moment}`–`\eqref{eq:BEC_moment_C}`): `becMomentMatrix`,
  `becMomentRHS`, `trueBecMomentMatrix`, `norm_eq_of_becMomentODE`, `becRestMoment`,
  `hasDerivAt_vecLegendreMoment_becEnsemble`, `hasDerivAt_exactTruncatedMoment_becEnsemble`,
  `norm_exactTruncatedMoment_sub_le`.

## Formalization Notes
See `README.md#formalization-notes`: Equation (`\eqref{eq:BEC_moment}`) inherits the $+J$
Kronecker sign convention of Equation (`\eqref{eq:BEC_ensemble_Real}`); direct realification gives
`trueBecMomentMatrix = -becMomentMatrix`, while coordinatewise complex conjugation intertwines the
complex BEC ODE with `paperRealRHS` and `becMomentRHS`, preserving diffraction-level moduli.
-/

@[expose] public section
open scoped Kronecker Matrix
namespace Papers.arxiv_2309_08807
noncomputable section
/-! ### 1. Moment State Space, Block Structure, and Kronecker Moment Dynamics -/
section MomentSpace

/-- Extraction of the $j$-th Legendre mode block $m_j \in \mathbb{R}^{(N^+ + 1) \times 2}$. -/
def momentBlock {N Nplus : ℕ} (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)))
    (j : Fin N) : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) := WithLp.toLp 2 (fun p ↦ m (j, p))
theorem momentBlock_def {N Nplus : ℕ} (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)))
    (j : Fin N) : momentBlock m j = WithLp.toLp 2 (fun p ↦ m (j, p)) := rfl
@[simp, grind =] theorem momentBlock_apply {N Nplus : ℕ}
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (j : Fin N)
    (p : Fin (Nplus + 1) × Fin 2) : momentBlock m j p = m (j, p) := rfl
@[simp] theorem momentBlock_zero {N Nplus : ℕ} (j : Fin N) :
    momentBlock (0 : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) j = 0 := by ext p; simp
theorem momentBlock_add {N Nplus : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (j : Fin N) :
    momentBlock (m₁ + m₂) j = momentBlock m₁ j + momentBlock m₂ j := by ext p; simp
theorem norm_sq_eq_sum_momentBlock {N Nplus : ℕ}
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    ‖m‖ ^ 2 = ∑ j : Fin N, ‖momentBlock m j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.norm_sq_eq_of_L2]; rfl
/-- Linear isometric equivalence between the $N$-mode moment space and the $L^2$-product of
$N$ realified state-space blocks. -/
def momentBlockEquiv (N Nplus : ℕ) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) where
  toFun m := WithLp.toLp 2 (momentBlock m); invFun b := WithLp.toLp 2 (fun qp ↦ b qp.1 qp.2)
  map_add' _ _ := by ext j p; simp
  map_smul' _ _ := by ext j p; simp
  left_inv _ := by ext ⟨j, p⟩; rfl
  right_inv _ := by ext j p; rfl
  norm_map' m := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_eq_sum_momentBlock]; rfl
@[simp] theorem momentBlockEquiv_apply (N Nplus : ℕ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (j : Fin N) :
    momentBlockEquiv N Nplus m j = momentBlock m j := rfl
/-- Row-major index bijection mapping $(j, (k, r))$ to $j \cdot 2(N^+ + 1) + (2k + r)$. -/
def momentIndexEquiv (N Nplus : ℕ) :
    Fin N × (Fin (Nplus + 1) × Fin 2) ≃ Fin (N * (2 * (Nplus + 1))) :=
  (Equiv.prodCongr (Equiv.refl (Fin N)) (realStateIndexEquiv Nplus)).trans finProdFinEquiv
/-- Linear isometric flattening onto `EuclideanSpace ℝ (Fin (N * (2 * (Nplus + 1))))`. -/
def flattenMomentState (N Nplus : ℕ) : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (N * (2 * (Nplus + 1)))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (momentIndexEquiv N Nplus)
theorem flattenMomentState_def (N Nplus : ℕ) : flattenMomentState N Nplus =
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (momentIndexEquiv N Nplus) := rfl
theorem norm_flattenMomentState (N Nplus : ℕ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    ‖flattenMomentState N Nplus m‖ = ‖m‖ := (flattenMomentState N Nplus).norm_map m
/-- Kronecker generator matrix of the truncated $N$-mode BEC Legendre moment system. -/
def becMomentMatrix (N Nplus : ℕ) (ωr δ Ω : ℝ) :
    Matrix (Fin N × (Fin (Nplus + 1) × Fin 2)) (Fin N × (Fin (Nplus + 1) × Fin 2)) ℝ :=
  ωr • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (becMatrix Nplus ωr 1 Ω ⊗ₖ symplecticJ) +
    legendreCouplingMatrix N ⊗ₖ ((becMatrix Nplus ωr δ Ω - becMatrix Nplus ωr δ 0) ⊗ₖ symplecticJ))
theorem becMomentMatrix_def (N Nplus : ℕ) (ωr δ Ω : ℝ) : becMomentMatrix N Nplus ωr δ Ω =
    ωr • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (becMatrix Nplus ωr 1 Ω ⊗ₖ symplecticJ) +
      legendreCouplingMatrix N ⊗ₖ
        ((becMatrix Nplus ωr δ Ω - becMatrix Nplus ωr δ 0) ⊗ₖ symplecticJ)) := rfl
theorem becMomentMatrix_apply (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (q₁ q₂ : Fin N × (Fin (Nplus + 1) × Fin 2)) : becMomentMatrix N Nplus ωr δ Ω q₁ q₂ =
      ωr * ((1 : Matrix (Fin N) (Fin N) ℝ) q₁.1 q₂.1 *
          (becMatrix Nplus ωr 1 Ω q₁.2.1 q₂.2.1 * symplecticJ q₁.2.2 q₂.2.2) +
        legendreCouplingMatrix N q₁.1 q₂.1 * ((becMatrix Nplus ωr δ Ω q₁.2.1 q₂.2.1 -
          becMatrix Nplus ωr δ 0 q₁.2.1 q₂.2.1) * symplecticJ q₁.2.2 q₂.2.2)) := rfl
/-- Vector field generated by `becMomentMatrix`. -/
def becMomentRHS (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  WithLp.toLp 2 (becMomentMatrix N Nplus ωr δ Ω *ᵥ m.ofLp)
theorem becMomentRHS_def (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) : becMomentRHS N Nplus ωr δ Ω m =
      WithLp.toLp 2 (becMomentMatrix N Nplus ωr δ Ω *ᵥ m.ofLp) := rfl
theorem becMomentRHS_apply (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)))
    (q : Fin N × (Fin (Nplus + 1) × Fin 2)) : becMomentRHS N Nplus ωr δ Ω m q =
      ∑ r : Fin N × (Fin (Nplus + 1) × Fin 2), becMomentMatrix N Nplus ωr δ Ω q r * m r := rfl
theorem becMomentRHS_sub (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    becMomentRHS N Nplus ωr δ Ω (m₁ - m₂) =
      becMomentRHS N Nplus ωr δ Ω m₁ - becMomentRHS N Nplus ωr δ Ω m₂ := by
  ext q; simp [becMomentRHS_apply, mul_sub, Finset.sum_sub_distrib]
/-- `becMomentRHS` bundled as a continuous $\mathbb{R}$-linear endomorphism. -/
def becMomentCLM (N Nplus : ℕ) (ωr δ Ω : ℝ) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := becMomentRHS N Nplus ωr δ Ω
      map_add' := fun _ _ ↦ by ext q; simp [becMomentRHS_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext q; simp only [becMomentRHS_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
@[simp, grind =] theorem becMomentCLM_apply (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    becMomentCLM N Nplus ωr δ Ω m = becMomentRHS N Nplus ωr δ Ω m := rfl
/-- Sign-repaired Kronecker moment generator matrix formed with $-J$. -/
def trueBecMomentMatrix (N Nplus : ℕ) (ωr δ Ω : ℝ) :
    Matrix (Fin N × (Fin (Nplus + 1) × Fin 2)) (Fin N × (Fin (Nplus + 1) × Fin 2)) ℝ :=
  ωr • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (becMatrix Nplus ωr 1 Ω ⊗ₖ (-symplecticJ)) +
    legendreCouplingMatrix N ⊗ₖ
      ((becMatrix Nplus ωr δ Ω - becMatrix Nplus ωr δ 0) ⊗ₖ (-symplecticJ)))
theorem trueBecMomentMatrix_def (N Nplus : ℕ) (ωr δ Ω : ℝ) : trueBecMomentMatrix N Nplus ωr δ Ω =
    ωr • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (becMatrix Nplus ωr 1 Ω ⊗ₖ (-symplecticJ)) +
      legendreCouplingMatrix N ⊗ₖ
        ((becMatrix Nplus ωr δ Ω - becMatrix Nplus ωr δ 0) ⊗ₖ (-symplecticJ))) := rfl
theorem trueBecMomentMatrix_apply (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (q₁ q₂ : Fin N × (Fin (Nplus + 1) × Fin 2)) : trueBecMomentMatrix N Nplus ωr δ Ω q₁ q₂ =
      ωr * ((1 : Matrix (Fin N) (Fin N) ℝ) q₁.1 q₂.1 *
          (becMatrix Nplus ωr 1 Ω q₁.2.1 q₂.2.1 * (-symplecticJ q₁.2.2 q₂.2.2)) +
        legendreCouplingMatrix N q₁.1 q₂.1 * ((becMatrix Nplus ωr δ Ω q₁.2.1 q₂.2.1 -
          becMatrix Nplus ωr δ 0 q₁.2.1 q₂.2.1) * (-symplecticJ q₁.2.2 q₂.2.2))) := rfl
/-- Vector field generated by `trueBecMomentMatrix`. -/
def trueBecMomentRHS (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  WithLp.toLp 2 (trueBecMomentMatrix N Nplus ωr δ Ω *ᵥ m.ofLp)
theorem trueBecMomentRHS_def (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    trueBecMomentRHS N Nplus ωr δ Ω m =
      WithLp.toLp 2 (trueBecMomentMatrix N Nplus ωr δ Ω *ᵥ m.ofLp) := rfl
theorem trueBecMomentRHS_apply (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)))
    (q : Fin N × (Fin (Nplus + 1) × Fin 2)) : trueBecMomentRHS N Nplus ωr δ Ω m q =
      ∑ r : Fin N × (Fin (Nplus + 1) × Fin 2), trueBecMomentMatrix N Nplus ωr δ Ω q r * m r := rfl
theorem trueBecMomentMatrix_eq_neg_becMomentMatrix (N Nplus : ℕ) (ωr δ Ω : ℝ) :
    trueBecMomentMatrix N Nplus ωr δ Ω = -becMomentMatrix N Nplus ωr δ Ω := by
  ext q₁ q₂; simp only [trueBecMomentMatrix_apply, becMomentMatrix_apply, Matrix.neg_apply]; ring
theorem trueBecMomentRHS_eq_neg_becMomentRHS (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    trueBecMomentRHS N Nplus ωr δ Ω m = -becMomentRHS N Nplus ωr δ Ω m := by
  ext q; simp [trueBecMomentRHS_apply, becMomentRHS_apply,
    trueBecMomentMatrix_eq_neg_becMomentMatrix, Finset.sum_neg_distrib]
/-- Skew-symmetry of the Kronecker moment generator: `becMomentMatrixᵀ = -becMomentMatrix`. -/
theorem transpose_becMomentMatrix (N Nplus : ℕ) (ωr δ Ω : ℝ) :
    (becMomentMatrix N Nplus ωr δ Ω)ᵀ = -becMomentMatrix N Nplus ωr δ Ω := by
  ext q₁ q₂
  have hI : (1 : Matrix (Fin N) (Fin N) ℝ) q₂.1 q₁.1 = (1 : Matrix (Fin N) (Fin N) ℝ) q₁.1 q₂.1 :=
    by simp [Matrix.one_apply, eq_comm]
  have hJ : symplecticJ q₂.2.2 q₁.2.2 = -symplecticJ q₁.2.2 q₂.2.2 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun transpose_symplecticJ q₁.2.2) q₂.2.2
  simp only [Matrix.transpose_apply, Matrix.neg_apply, becMomentMatrix_apply]
  rw [hI, legendreCouplingMatrix_symm N q₂.1 q₁.1,
    (isSymm_becMatrix Nplus ωr 1 Ω).apply q₁.2.1 q₂.2.1,
    (isSymm_becMatrix Nplus ωr δ Ω).apply q₁.2.1 q₂.2.1,
    (isSymm_becMatrix Nplus ωr δ 0).apply q₁.2.1 q₂.2.1, hJ]; ring
theorem transpose_trueBecMomentMatrix (N Nplus : ℕ) (ωr δ Ω : ℝ) :
    (trueBecMomentMatrix N Nplus ωr δ Ω)ᵀ = -trueBecMomentMatrix N Nplus ωr δ Ω := by
  rw [trueBecMomentMatrix_eq_neg_becMomentMatrix, Matrix.transpose_neg, transpose_becMomentMatrix,
    neg_neg]
private lemma inner_mulVec_self_eq_zero_of_transpose_eq_neg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : Mᵀ = -M) (v : EuclideanSpace ℝ ι) :
    inner ℝ v (WithLp.toLp 2 (M *ᵥ v.ofLp)) = 0 := by
  have hsum : (∑ i : ι, ∑ j : ι, M i j * v j * v i) = -(∑ i : ι, ∑ j : ι, M i j * v j * v i) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show M j i = -M i j by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM i) j]
    ring
  rw [PiLp.inner_apply]
  simpa [Matrix.mulVec, dotProduct, Finset.sum_mul] using (show _ = (0 : ℝ) by linarith)
/-- Orthogonality $\langle m, \mathrm{becMomentRHS}(m) \rangle = 0$. -/
theorem inner_becMomentRHS_self (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    inner ℝ m (becMomentRHS N Nplus ωr δ Ω m) = 0 :=
  inner_mulVec_self_eq_zero_of_transpose_eq_neg (transpose_becMomentMatrix N Nplus ωr δ Ω) m
theorem inner_trueBecMomentRHS_self (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    inner ℝ m (trueBecMomentRHS N Nplus ωr δ Ω m) = 0 :=
  inner_mulVec_self_eq_zero_of_transpose_eq_neg (transpose_trueBecMomentMatrix N Nplus ωr δ Ω) m
/-- Exact $L^2$ norm conservation along solutions of the truncated BEC moment ODE. -/
theorem norm_eq_of_becMomentODE {N Nplus : ℕ} {ωr δ : ℝ} {Ω : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀₁ : t₀ ≤ t₁) {m : ℝ → EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))}
    (hODE : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt m (becMomentRHS N Nplus ωr δ (Ω t) (m t)) t) :
    ∀ t ∈ Set.Icc t₀ t₁, ‖m t‖ = ‖m t₀‖ := by
  intro t ht; rcases ht₀₁.eq_or_lt with rfl | htlt
  · rw [Set.Icc_self, Set.mem_singleton_iff] at ht; rw [ht]
  · have hderiv_sq : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt (fun r ↦ ‖m r‖ ^ 2) 0 s := fun s hs ↦ by
      rw [show (fun r ↦ ‖m r‖ ^ 2) = fun r ↦ inner ℝ (m r) (m r) from
        funext fun r ↦ (real_inner_self_eq_norm_sq (m r)).symm]
      refine (HasDerivAt.inner ℝ (hODE s hs) (hODE s hs)).congr_deriv ?_
      have h0 := inner_becMomentRHS_self N Nplus ωr δ (Ω s) (m s)
      rw [real_inner_comm] at h0 ⊢; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
      (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hderiv_sq s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hderiv_sq s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc htlt s hs)]; ext; simp) ht (Set.left_mem_Icc.mpr ht₀₁)
/-- Initial Legendre moment vector of the uniform BEC rest ensemble $C^+(0, \varepsilon)$. -/
def becRestMoment (N Nplus : ℕ) : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  WithLp.toLp 2 (fun q ↦ if q.1.1 = 0 ∧ q.2 = (0, 0) then Real.sqrt 2 else 0)
theorem becRestMoment_def (N Nplus : ℕ) : becRestMoment N Nplus =
    WithLp.toLp 2 (fun q ↦ if q.1.1 = 0 ∧ q.2 = (0, 0) then Real.sqrt 2 else 0) := rfl
@[simp, grind =] theorem becRestMoment_apply (N Nplus : ℕ)
    (q : Fin N × (Fin (Nplus + 1) × Fin 2)) :
    becRestMoment N Nplus q = if q.1.1 = 0 ∧ q.2 = (0, 0) then Real.sqrt 2 else 0 := rfl
theorem momentBlock_becRestMoment (N Nplus : ℕ) (j : Fin N) :
    momentBlock (becRestMoment N Nplus) j =
      vecLegendreMoment (fun _ ↦ realifyState Nplus (becRestState Nplus)) j.1 := by
  by_cases hj0 : j.1 = 0
  · rw [hj0, vecLegendreMoment_const_zero, realifyState_becRestState]
    ext p; simp [hj0, PiLp.single_apply]
  · rw [vecLegendreMoment_const_of_pos _ (Nat.pos_of_ne_zero hj0)]; ext p; simp [hj0]
theorem momentBlock_becRestMoment_conjComplexState (N Nplus : ℕ) (j : Fin N) :
    momentBlock (becRestMoment N Nplus) j = vecLegendreMoment
      (fun _ ↦ realifyState Nplus (conjComplexState Nplus (becRestState Nplus))) j.1 := by
  rw [conjComplexState_becRestState]; exact momentBlock_becRestMoment N Nplus j
/-- For $N \ge 1$, `becRestMoment N Nplus` has Euclidean norm $\sqrt{2}$. -/
theorem norm_becRestMoment {N : ℕ} (hN : 1 ≤ N) (Nplus : ℕ) :
    ‖becRestMoment N Nplus‖ = Real.sqrt 2 := by
  let q₀ : Fin N × (Fin (Nplus + 1) × Fin 2) := (⟨0, hN⟩, (0, 0))
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single q₀]
    · simp [q₀]
    · intro q _ hne
      have hcond : ¬(q.1.1 = 0 ∧ q.2 = (0, 0)) := fun ⟨h1, h2⟩ ↦ hne <| Prod.ext (Fin.ext h1) h2
      simp [becRestMoment_apply, hcond]
    · intro habs; exact absurd (Finset.mem_univ q₀) habs

end MomentSpace
/-! ### 2. Exact Moment-ODE Derivation, Closure Remainder, and Gronwall Error Bound -/
section MomentDerivation
/-- Single-mode inhomogeneity coupling block $\omega_r ((A(\delta, \Omega) - A(\delta, 0))
\otimes J)$. -/
def becMomentCouplingBlock (Nplus : ℕ) (ωr δ Ω : ℝ) :
    Matrix (Fin (Nplus + 1) × Fin 2) (Fin (Nplus + 1) × Fin 2) ℝ :=
  ωr • ((becMatrix Nplus ωr δ Ω - becMatrix Nplus ωr δ 0) ⊗ₖ symplecticJ)
theorem becMomentCouplingBlock_def (Nplus : ℕ) (ωr δ Ω : ℝ) :
    becMomentCouplingBlock Nplus ωr δ Ω =
      ωr • ((becMatrix Nplus ωr δ Ω - becMatrix Nplus ωr δ 0) ⊗ₖ symplecticJ) := rfl
theorem becMomentCouplingBlock_apply (Nplus : ℕ) (ωr δ Ω : ℝ) (p q : Fin (Nplus + 1) × Fin 2) :
    becMomentCouplingBlock Nplus ωr δ Ω p q = ωr *
      ((becMatrix Nplus ωr δ Ω p.1 q.1 - becMatrix Nplus ωr δ 0 p.1 q.1) *
        symplecticJ p.2 q.2) := rfl
theorem paperRealMatrix_affineEnsembleParam (Nplus : ℕ) (ωr δ εStar Ω : ℝ) :
    paperRealMatrix Nplus ωr (affineEnsembleParam δ εStar) Ω =
      paperRealMatrix Nplus ωr 1 Ω + εStar • becMomentCouplingBlock Nplus ωr δ Ω := by
  ext p q
  have hA := congr_fun (congr_fun (becMatrix_affineEnsembleParam Nplus ωr δ εStar Ω) p.1) q.1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at hA
  simp only [paperRealMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    becMomentCouplingBlock_apply, hA]; ring
theorem paperRealRHS_affineEnsembleParam (Nplus : ℕ) (ωr δ εStar Ω : ℝ)
    (v : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    paperRealRHS Nplus ωr (affineEnsembleParam δ εStar) Ω v = paperRealRHS Nplus ωr 1 Ω v +
      WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ (εStar • v).ofLp) := by
  ext p; simp only [paperRealRHS_apply, paperRealMatrix_affineEnsembleParam, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, PiLp.add_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring
private lemma euclidean_sum_apply {ι α : Type*} (s : Finset α)
    (v : α → EuclideanSpace ℝ ι) (i : ι) : (∑ a ∈ s, v a) i = ∑ a ∈ s, v a i :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i) v s
theorem momentBlock_becMomentRHS (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (j : Fin N) :
    momentBlock (becMomentRHS N Nplus ωr δ Ω m) j = paperRealRHS Nplus ωr 1 Ω (momentBlock m j) +
      WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ
        (∑ k : Fin N, legendreCouplingMatrix N j k • momentBlock m k).ofLp) := by
  ext p; rw [momentBlock_apply, becMomentRHS_apply, Fintype.sum_prod_type, PiLp.add_apply,
    paperRealRHS_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hsplit : (∑ k : Fin N, ∑ q : Fin (Nplus + 1) × Fin 2,
      becMomentMatrix N Nplus ωr δ Ω (j, p) (k, q) * m (k, q)) =
    (∑ k : Fin N, ∑ q : Fin (Nplus + 1) × Fin 2,
      (1 : Matrix (Fin N) (Fin N) ℝ) j k * paperRealMatrix Nplus ωr 1 Ω p q * m (k, q)) +
    (∑ k : Fin N, ∑ q : Fin (Nplus + 1) × Fin 2,
      legendreCouplingMatrix N j k * becMomentCouplingBlock Nplus ωr δ Ω p q * m (k, q)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [becMomentMatrix_apply, paperRealMatrix_apply, becMomentCouplingBlock_apply]; ring
  rw [hsplit]; congr 1
  · rw [Finset.sum_eq_single j]
    · simp [momentBlock_apply]
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro habs; exact absurd (Finset.mem_univ j) habs
  · simp_rw [show ∀ q : Fin (Nplus + 1) × Fin 2,
        (∑ k : Fin N, legendreCouplingMatrix N j k • momentBlock m k).ofLp q =
          ∑ k : Fin N, legendreCouplingMatrix N j k * m (k, q) from fun q ↦ by
        rw [show (∑ k : Fin N, legendreCouplingMatrix N j k • momentBlock m k).ofLp q =
          (∑ k : Fin N, legendreCouplingMatrix N j k • momentBlock m k) q from rfl,
          euclidean_sum_apply]; rfl, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
private lemma norm_becCouplingMatrix_mulVec_le (Nplus : ℕ)
    (w : EuclideanSpace ℝ (Fin (Nplus + 1))) :
    ‖(WithLp.toLp 2 (becCouplingMatrix Nplus *ᵥ w.ofLp) :
        EuclideanSpace ℝ (Fin (Nplus + 1)))‖ ^ 2 ≤ 8 * ‖w‖ ^ 2 := by
  let S : Fin (Nplus + 1) → Finset (Fin (Nplus + 1)) :=
    fun i ↦ Finset.univ.filter (fun j ↦ j.1 = i.1 + 1 ∨ i.1 = j.1 + 1)
  have hS_card : ∀ i : Fin (Nplus + 1), (S i).card ≤ 2 := fun i ↦ by
    let T1 : Finset (Fin (Nplus + 1)) := if h1 : i.1 + 1 < Nplus + 1 then {⟨i.1 + 1, h1⟩} else ∅
    let T2 : Finset (Fin (Nplus + 1)) := if h0 : 0 < i.1 then {⟨i.1 - 1, by omega⟩} else ∅
    have hsub : S i ⊆ T1 ∪ T2 := fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_union]; rcases hj with h | h
      · left; have h1 : i.1 + 1 < Nplus + 1 := h ▸ j.isLt
        have hj1 : j = ⟨i.1 + 1, h1⟩ := Fin.ext h; simp [T1, h1, hj1]
      · right; have h0 : 0 < i.1 := by omega
        have hj2 : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by change j.1 = i.1 - 1; omega)
        simp [T2, h0, hj2]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans <| by
      have : T1.card ≤ 1 := by dsimp [T1]; split_ifs <;> simp
      have : T2.card ≤ 1 := by dsimp [T2]; split_ifs <;> simp
      omega)
  have hrow : ∀ i : Fin (Nplus + 1), ((becCouplingMatrix Nplus *ᵥ w.ofLp) i) ^ 2 ≤
      4 * ∑ j : Fin (Nplus + 1), if j ∈ S i then w j ^ 2 else 0 := fun i ↦ by
    have hzero : ∀ j ∉ S i, becCouplingMatrix Nplus i j = 0 := fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      rw [becCouplingMatrix_apply, ite_eq_right (fun h ↦ absurd h (by omega)),
        ite_eq_right (fun h ↦ absurd h (by omega))]
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (S i))
      (fun j _ hj ↦ by simp [hzero j hj])]
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := S i) (f := fun j ↦ becCouplingMatrix Nplus i j * w j)
    have h1 : ((S i).card : ℝ) * ∑ j ∈ S i, (becCouplingMatrix Nplus i j * w j) ^ 2 ≤
        2 * ∑ j ∈ S i, 2 * w j ^ 2 := mul_le_mul (by exact_mod_cast hS_card i)
      (Finset.sum_le_sum fun j _ ↦ by
        have hA : (becCouplingMatrix Nplus i j) ^ 2 ≤ 2 := by
          rw [becCouplingMatrix_apply]
          split_ifs <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hA (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.mul_sum] at h1; linarith [hcs, h1]
  have hsum_all : (∑ i : Fin (Nplus + 1), ∑ j : Fin (Nplus + 1),
      if j ∈ S i then w j ^ 2 else 0) ≤ 2 * ∑ j : Fin (Nplus + 1), w j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simp_rw [show ∀ i : Fin (Nplus + 1), (j ∈ S i) ↔ (i ∈ S j) from fun i ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, or_comm],
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card j) (sq_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  have hrow_sum : (∑ i : Fin (Nplus + 1), ((becCouplingMatrix Nplus *ᵥ w.ofLp) i) ^ 2) ≤
      4 * ∑ i : Fin (Nplus + 1), ∑ j : Fin (Nplus + 1), if j ∈ S i then w j ^ 2 else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hrow i
  linarith [hrow_sum, hsum_all]
private lemma norm_becMomentCouplingBlock_mulVec_le (Nplus : ℕ) (ωr δ Ω : ℝ)
    (v : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    ‖(WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ v.ofLp) :
        EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2))‖ ≤ 2 * |δ * Ω| * ‖v‖ := by
  by_cases hωr : ωr = 0
  · rw [show (WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ v.ofLp) :
        EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) = 0 by
      ext p; simp [becMomentCouplingBlock_apply, Matrix.mulVec, dotProduct, hωr], norm_zero]
    positivity
  have hvec : (WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ v.ofLp) :
      EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) =
      (δ * Ω / 2) • WithLp.toLp 2 ((becCouplingMatrix Nplus ⊗ₖ symplecticJ) *ᵥ v.ofLp) := by
    ext p; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsub := congr_fun (congr_fun (becMatrix_sub_zero_control Nplus ωr δ Ω) p.1) q.1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hsub
    rw [becMomentCouplingBlock_apply, hsub, Matrix.kroneckerMap_apply]; field_simp [hωr]
  let v₀ : EuclideanSpace ℝ (Fin (Nplus + 1)) := WithLp.toLp 2 (fun i ↦ v (i, 0))
  let v₁ : EuclideanSpace ℝ (Fin (Nplus + 1)) := WithLp.toLp 2 (fun i ↦ v (i, 1))
  have hv_sq : ‖v‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib]; rfl
  have hk_sq : ‖(WithLp.toLp 2 ((becCouplingMatrix Nplus ⊗ₖ symplecticJ) *ᵥ v.ofLp) :
      EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2))‖ ^ 2 ≤ 8 * ‖v‖ ^ 2 := by
    have hc0 : ∀ i, ((becCouplingMatrix Nplus ⊗ₖ symplecticJ) *ᵥ v.ofLp) (i, 0) =
        -(becCouplingMatrix Nplus *ᵥ v₁.ofLp) i := fun i ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.sum_univ_two]; simp [v₁, Matrix.kroneckerMap_apply]
    have hc1 : ∀ i, ((becCouplingMatrix Nplus ⊗ₖ symplecticJ) *ᵥ v.ofLp) (i, 1) =
        (becCouplingMatrix Nplus *ᵥ v₀.ofLp) i := fun i ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.sum_univ_two]; simp [v₀, Matrix.kroneckerMap_apply]
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hc0, hc1,
      neg_sq, Finset.sum_add_distrib]
    have h0 := norm_becCouplingMatrix_mulVec_le Nplus v₀
    have h1 := norm_becCouplingMatrix_mulVec_le Nplus v₁
    rw [PiLp.norm_sq_eq_of_L2] at h0 h1; simp only [Real.norm_eq_abs, sq_abs] at h0 h1; linarith
  have hk_norm : ‖(WithLp.toLp 2 ((becCouplingMatrix Nplus ⊗ₖ symplecticJ) *ᵥ v.ofLp) :
      EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2))‖ ≤ 4 * ‖v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hk_sq.trans (by nlinarith [sq_nonneg ‖v‖]))
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc (|δ * Ω| / 2) * ‖(WithLp.toLp 2 ((becCouplingMatrix Nplus ⊗ₖ symplecticJ) *ᵥ v.ofLp) :
          EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2))‖ ≤ (|δ * Ω| / 2) * (4 * ‖v‖) := by gcongr
    _ = 2 * |δ * Ω| * ‖v‖ := by ring
/-- Exact infinite-dimensional Legendre moment differential equation for the BEC ensemble. -/
theorem hasDerivAt_vecLegendreMoment_becEnsemble {Nplus : ℕ} {ωr δ : ℝ} {Ω : ℝ → ℝ}
    {x dx : ℝ → ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀) (hx_cont : ∀ t ∈ s, ContinuousOn (x t) (Set.Icc (-1 : ℝ) 1))
    (hdx_cont : ContinuousOn dx.uncurry (s ×ˢ Set.Icc (-1 : ℝ) 1))
    (hx_deriv : ∀ εStar ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ s,
      HasDerivAt (fun r ↦ x r εStar) (dx t εStar) t)
    (hx_ode : ∀ εStar ∈ Set.Icc (-1 : ℝ) 1,
      dx t₀ εStar = paperRealRHS Nplus ωr (affineEnsembleParam δ εStar) (Ω t₀) (x t₀ εStar))
    (k : ℕ) :
    HasDerivAt (fun t ↦ vecLegendreMoment (x t) k)
      (paperRealRHS Nplus ωr 1 (Ω t₀) (vecLegendreMoment (x t₀) k) +
        WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ (Ω t₀) *ᵥ
          ((if k = 0 then 0 else legendreRecC (k - 1) • vecLegendreMoment (x t₀) (k - 1)) +
            legendreRecC k • vecLegendreMoment (x t₀) (k + 1)).ofLp)) t₀ := by
  have ht₀ : t₀ ∈ s := mem_of_mem_nhds hs
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
  have hK_sub : Metric.closedBall t₀ (r / 2) ⊆ s := fun t ht ↦
    hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp ht) (half_lt_self hr_pos))
  obtain ⟨Mdx, hMdx⟩ :=
    ((isCompact_closedBall t₀ (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
      (hdx_cont.mono (Set.prod_mono hK_sub Set.Subset.rfl))
  obtain ⟨MP, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_normLegendre k (s := Set.Icc (-1 : ℝ) 1))
  have hcoord : ∀ p : Fin (Nplus + 1) × Fin 2, HasDerivAt (fun t ↦ vecLegendreMoment (x t) k p)
      (∫ εStar in (-1 : ℝ)..1, dx t₀ εStar p * normLegendre k εStar) t₀ := fun p ↦ by
    have hmeas : ∀ {g : ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)},
        ContinuousOn g (Set.Icc (-1 : ℝ) 1) →
        MeasureTheory.AEStronglyMeasurable (fun εStar ↦ g εStar p * normLegendre k εStar)
          (MeasureTheory.volume.restrict (Set.uIoc (-1) 1)) := fun hg ↦ by
      rw [Set.uIoc_of_le (by norm_num)]
      exact ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) p).comp_continuousOn hg).mul
        (continuousOn_normLegendre k)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    have hεIcc : ∀ {εStar : ℝ}, εStar ∈ Set.uIoc (-1 : ℝ) 1 → εStar ∈ Set.Icc (-1 : ℝ) 1 :=
      fun hε ↦ Set.Ioc_subset_Icc_self (Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hε)
    simpa only [vecLegendreMoment_apply] using
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t εStar ↦ x t εStar p * normLegendre k εStar)
        (F' := fun t εStar ↦ dx t εStar p * normLegendre k εStar)
        (Metric.closedBall_mem_nhds t₀ (half_pos hr_pos))
        (by filter_upwards [hs] with t ht; exact hmeas (hx_cont t ht))
        ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) p).comp_continuousOn (hx_cont t₀ ht₀)).mul
          (continuousOn_normLegendre k)).intervalIntegrable_of_Icc (by norm_num))
        (hmeas (hdx_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hε ↦ ⟨ht₀, hε⟩))
        (Filter.Eventually.of_forall fun εStar hε t ht ↦ by
          have hbd := (PiLp.norm_apply_le (dx t εStar) p).trans (hMdx (t, εStar) ⟨ht, hεIcc hε⟩)
          simpa [norm_mul] using mul_le_mul hbd (hMP εStar (hεIcc hε)) (norm_nonneg _)
            (le_trans (norm_nonneg _) hbd))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun εStar hε t ht ↦
          ((PiLp.proj 2 (fun _ ↦ ℝ) p).hasFDerivAt.comp_hasDerivAt t
            (hx_deriv εStar (hεIcc hε) t (hK_sub ht))).mul_const (normLegendre k εStar))).2
  have h_vec_deriv : HasDerivAt (fun t ↦ vecLegendreMoment (x t) k)
      (vecLegendreMoment (dx t₀) k) t₀ :=
    (((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun p ↦ vecLegendreMoment (x t₀) k p)).comp_hasDerivAt
      t₀ (hasDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by ext p; rfl)).congr_deriv
      (by ext p; simp [vecLegendreMoment_apply])
  refine h_vec_deriv.congr_deriv ?_
  have hx₀_cont : ContinuousOn (x t₀) (Set.Icc (-1 : ℝ) 1) := hx_cont t₀ ht₀
  have hmom_congr : vecLegendreMoment (dx t₀) k =
      vecLegendreMoment (fun εStar ↦ paperRealRHS Nplus ωr 1 (Ω t₀) (x t₀ εStar) +
        WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ (Ω t₀) *ᵥ
          (εStar • x t₀ εStar).ofLp)) k := by
    ext p; rw [vecLegendreMoment_apply, vecLegendreMoment_apply]
    refine intervalIntegral.integral_congr fun εStar hε ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hε; rw [hx_ode εStar hε, paperRealRHS_affineEnsembleParam]
  have hmulVec_cont : ∀ M : Matrix (Fin (Nplus + 1) × Fin 2) (Fin (Nplus + 1) × Fin 2) ℝ,
      Continuous (fun v : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) ↦
        WithLp.toLp 2 (M *ᵥ v.ofLp)) := fun M ↦
    ({ toFun := fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
       map_add' := fun u v ↦ by ext p; simp [Matrix.mulVec_add]
       map_smul' := fun c v ↦ by ext p; simp [Matrix.mulVec_smul] } :
      EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) →ₗ[ℝ] _).continuous_of_finiteDimensional
  have hc1 : ContinuousOn (fun εStar ↦ paperRealRHS Nplus ωr 1 (Ω t₀) (x t₀ εStar))
      (Set.Icc (-1 : ℝ) 1) :=
    (hmulVec_cont (paperRealMatrix Nplus ωr 1 (Ω t₀))).continuousOn.comp hx₀_cont
      (Set.mapsTo_univ _ _)
  have hc2 : ContinuousOn (fun εStar ↦ WithLp.toLp 2
      (becMomentCouplingBlock Nplus ωr δ (Ω t₀) *ᵥ (εStar • x t₀ εStar).ofLp))
      (Set.Icc (-1 : ℝ) 1) :=
    (hmulVec_cont (becMomentCouplingBlock Nplus ωr δ (Ω t₀))).continuousOn.comp
      (continuousOn_id.smul hx₀_cont) (Set.mapsTo_univ _ _)
  rw [hmom_congr, vecLegendreMoment_add hc1 hc2]; congr 1
  · rw [show (fun εStar ↦ paperRealRHS Nplus ωr 1 (Ω t₀) (x t₀ εStar)) =
      fun εStar ↦ WithLp.toLp 2 (paperRealMatrix Nplus ωr 1 (Ω t₀) *ᵥ (x t₀ εStar).ofLp) from
        funext fun εStar ↦ paperRealRHS_def Nplus ωr 1 (Ω t₀) (x t₀ εStar),
      vecLegendreMoment_mulVec (paperRealMatrix Nplus ωr 1 (Ω t₀)) hx₀_cont k, ← paperRealRHS_def]
  · have hmul := vecLegendreMoment_mulVec (becMomentCouplingBlock Nplus ωr δ (Ω t₀))
      (continuousOn_id.smul hx₀_cont) k
    have hsm : ((id : ℝ → ℝ) • x t₀) = fun εStar ↦ εStar • x t₀ εStar := rfl
    change vecLegendreMoment (fun εStar ↦ WithLp.toLp 2
      (becMomentCouplingBlock Nplus ωr δ (Ω t₀) *ᵥ
      (((id : ℝ → ℝ) • x t₀) εStar).ofLp)) k = _
    rw [hmul, hsm, vecLegendreMoment_mul_param hx₀_cont k]
/-- Assembled exact first-$N$ Legendre moment vector $t \mapsto [m_0(t), \dots, m_{N-1}(t)]$. -/
def exactTruncatedMoment {Nplus : ℕ} (N : ℕ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  WithLp.toLp 2 (fun ⟨j, p⟩ ↦ vecLegendreMoment (x t) j.1 p)
theorem exactTruncatedMoment_def {Nplus : ℕ} (N : ℕ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) (t : ℝ) :
    exactTruncatedMoment N x t = WithLp.toLp 2 (fun ⟨j, p⟩ ↦ vecLegendreMoment (x t) j.1 p) := rfl
@[simp, grind =] theorem exactTruncatedMoment_apply {Nplus : ℕ} (N : ℕ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) (t : ℝ)
    (q : Fin N × (Fin (Nplus + 1) × Fin 2)) :
    exactTruncatedMoment N x t q = vecLegendreMoment (x t) q.1.1 q.2 := rfl
@[simp] theorem momentBlock_exactTruncatedMoment {Nplus : ℕ} (N : ℕ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) (t : ℝ) (j : Fin N) :
    momentBlock (exactTruncatedMoment N x t) j = vecLegendreMoment (x t) j.1 := by ext p; simp
/-- Boundary closure defect vector at truncation order $N$. -/
def momentClosureRemainder (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (mN : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  WithLp.toLp 2 (fun ⟨j, p⟩ ↦ if j.1 + 1 = N then
      legendreRecC (N - 1) * (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ mN.ofLp) p else 0)
theorem momentClosureRemainder_def (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (mN : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    momentClosureRemainder N Nplus ωr δ Ω mN = WithLp.toLp 2 (fun ⟨j, p⟩ ↦ if j.1 + 1 = N then
        legendreRecC (N - 1) * (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ mN.ofLp) p else 0) := rfl
theorem momentBlock_momentClosureRemainder_of_lt {N Nplus : ℕ} (ωr δ Ω : ℝ)
    (mN : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) {j : Fin N} (hj : j.1 + 1 < N) :
    momentBlock (momentClosureRemainder N Nplus ωr δ Ω mN) j = 0 := by
  ext p; simp [momentClosureRemainder, hj.ne]
theorem momentBlock_momentClosureRemainder_last {N Nplus : ℕ} (ωr δ Ω : ℝ)
    (mN : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) {j : Fin N} (hj : j.1 + 1 = N) :
    momentBlock (momentClosureRemainder N Nplus ωr δ Ω mN) j =
      legendreRecC (N - 1) • WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ mN.ofLp) := by
  ext p; simp [momentClosureRemainder, hj]
/-- Norm bound on the boundary closure defect. -/
theorem norm_momentClosureRemainder_le (N Nplus : ℕ) (ωr δ Ω : ℝ)
    (mN : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    ‖momentClosureRemainder N Nplus ωr δ Ω mN‖ ≤ 2 * legendreRecC (N - 1) * |δ * Ω| * ‖mN‖ := by
  let w : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) :=
    WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ Ω *ᵥ mN.ofLp)
  by_cases hN : N = 0
  · subst hN; rw [show momentClosureRemainder 0 Nplus ωr δ Ω mN = 0 by ext ⟨j, _⟩; exact j.elim0,
      norm_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (legendreRecC_nonneg _))
      (abs_nonneg _)) (norm_nonneg _)
  · let jlast : Fin N := ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN) Nat.one_pos⟩
    have hsq : ‖momentClosureRemainder N Nplus ωr δ Ω mN‖ ^ 2 =
        ‖legendreRecC (N - 1) • w‖ ^ 2 := by
      rw [norm_sq_eq_sum_momentBlock, Finset.sum_eq_single jlast]
      · rw [momentBlock_momentClosureRemainder_last ωr δ Ω mN
          (Nat.sub_add_cancel (Nat.pos_of_ne_zero hN))]
      · intro j _ hjne; rw [momentBlock_momentClosureRemainder_of_lt ωr δ Ω mN
          (by have : j.1 ≠ N - 1 := fun h ↦ hjne (Fin.ext h); omega), norm_zero, sq, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ jlast) habs
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, norm_smul,
      Real.norm_of_nonneg (legendreRecC_nonneg _)]
    calc legendreRecC (N - 1) * ‖w‖ ≤ legendreRecC (N - 1) * (2 * |δ * Ω| * ‖mN‖) :=
          mul_le_mul_of_nonneg_left (norm_becMomentCouplingBlock_mulVec_le Nplus ωr δ Ω mN)
            (legendreRecC_nonneg _)
      _ = 2 * legendreRecC (N - 1) * |δ * Ω| * ‖mN‖ := by ring
/-- Exact truncated moment ODE with explicit mode-$(N - 1)$ closure defect. -/
theorem hasDerivAt_exactTruncatedMoment_becEnsemble {N Nplus : ℕ} {ωr δ : ℝ} {Ω : ℝ → ℝ}
    {x dx : ℝ → ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds t₀) (hx_cont : ∀ t ∈ s, ContinuousOn (x t) (Set.Icc (-1 : ℝ) 1))
    (hdx_cont : ContinuousOn dx.uncurry (s ×ˢ Set.Icc (-1 : ℝ) 1))
    (hx_deriv : ∀ εStar ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ s,
      HasDerivAt (fun r ↦ x r εStar) (dx t εStar) t)
    (hx_ode : ∀ εStar ∈ Set.Icc (-1 : ℝ) 1,
      dx t₀ εStar = paperRealRHS Nplus ωr (affineEnsembleParam δ εStar) (Ω t₀) (x t₀ εStar)) :
    HasDerivAt (exactTruncatedMoment N x)
      (becMomentRHS N Nplus ωr δ (Ω t₀) (exactTruncatedMoment N x t₀) +
        momentClosureRemainder N Nplus ωr δ (Ω t₀) (vecLegendreMoment (x t₀) N)) t₀ := by
  have hcoord : ∀ q : Fin N × (Fin (Nplus + 1) × Fin 2),
      HasDerivAt (fun t ↦ vecLegendreMoment (x t) q.1.1 q.2)
        ((becMomentRHS N Nplus ωr δ (Ω t₀) (exactTruncatedMoment N x t₀) +
          momentClosureRemainder N Nplus ωr δ (Ω t₀) (vecLegendreMoment (x t₀) N)) q) t₀ := by
    intro ⟨j, p⟩
    have hmode := hasDerivAt_vecLegendreMoment_becEnsemble hs hx_cont hdx_cont hx_deriv hx_ode j.1
    refine ((PiLp.proj 2 (fun _ ↦ ℝ) p).hasFDerivAt.comp_hasDerivAt t₀ hmode).congr_deriv ?_
    have hblock : momentBlock (becMomentRHS N Nplus ωr δ (Ω t₀) (exactTruncatedMoment N x t₀) +
        momentClosureRemainder N Nplus ωr δ (Ω t₀) (vecLegendreMoment (x t₀) N)) j =
      paperRealRHS Nplus ωr 1 (Ω t₀) (vecLegendreMoment (x t₀) j.1) +
        WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ (Ω t₀) *ᵥ
          ((if j.1 = 0 then 0 else legendreRecC (j.1 - 1) • vecLegendreMoment (x t₀) (j.1 - 1)) +
            legendreRecC j.1 • vecLegendreMoment (x t₀) (j.1 + 1)).ofLp) := by
      rw [momentBlock_add, momentBlock_becMomentRHS, momentBlock_exactTruncatedMoment]
      have hx₀_cont : ContinuousOn (x t₀) (Set.Icc (-1 : ℝ) 1) := hx_cont t₀ (mem_of_mem_nhds hs)
      have hsum_coup := (vecLegendreMoment_mul_param hx₀_cont j.1).symm.trans
        (vecLegendreMoment_mul_param_eq_sum_legendreCouplingMatrix hx₀_cont j) |>.symm
      simp_rw [← momentBlock_exactTruncatedMoment N x t₀] at hsum_coup
      by_cases hjN : j.1 + 1 = N
      · rw [momentBlock_momentClosureRemainder_last _ _ _ _ hjN, add_assoc]; congr 1
        rw [← show j.1 = N - 1 by omega, ← hsum_coup, ite_eq_left hjN]
        ext q'; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      · rw [momentBlock_momentClosureRemainder_of_lt _ _ _ _ (by omega), add_zero]; congr 1
        rw [← hsum_coup, ite_eq_right hjN, add_zero]
    have hp_blk := congr_arg (fun v : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) ↦ v p) hblock
    change (paperRealRHS Nplus ωr 1 (Ω t₀) (vecLegendreMoment (x t₀) j.1) +
        WithLp.toLp 2 (becMomentCouplingBlock Nplus ωr δ (Ω t₀) *ᵥ
          ((if j.1 = 0 then 0 else legendreRecC (j.1 - 1) • vecLegendreMoment (x t₀) (j.1 - 1)) +
            legendreRecC j.1 • vecLegendreMoment (x t₀) (j.1 + 1)).ofLp)) p = _
    simpa only [momentBlock_apply, PiLp.add_apply] using hp_blk.symm
  exact (((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun q : Fin N × (Fin (Nplus + 1) × Fin 2) ↦
    vecLegendreMoment (x t₀) q.1.1 q.2)).comp_hasDerivAt t₀
      (hasDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by ext q; rfl)).congr_deriv (by ext q; rfl)
/-- **Gronwall / Energy-Identity Spectral Approximation Error Bound**. -/
theorem norm_exactTruncatedMoment_sub_le {N Nplus : ℕ} {ωr δ T : ℝ} (hT : 0 ≤ T)
    {Ω : ℝ → ℝ} {x dx : ℝ → ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)}
    {m : ℝ → EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))}
    (hdx_cont : ∀ t₀ ∈ Set.Icc 0 T, ∃ s ∈ nhds t₀,
      (∀ t ∈ s, ContinuousOn (x t) (Set.Icc (-1 : ℝ) 1)) ∧
      ContinuousOn dx.uncurry (s ×ˢ Set.Icc (-1 : ℝ) 1) ∧
      (∀ εStar ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ s, HasDerivAt (fun r ↦ x r εStar) (dx t εStar) t))
    (hx_ode : ∀ t ∈ Set.Icc 0 T, ∀ εStar ∈ Set.Icc (-1 : ℝ) 1,
      dx t εStar = paperRealRHS Nplus ωr (affineEnsembleParam δ εStar) (Ω t) (x t εStar))
    (hm_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt m (becMomentRHS N Nplus ωr δ (Ω t) (m t)) t)
    (hm_init : m 0 = exactTruncatedMoment N x 0)
    (h_int_rem : IntervalIntegrable
      (fun t ↦ 2 * legendreRecC (N - 1) * |δ * Ω t| * ‖vecLegendreMoment (x t) N‖)
      MeasureTheory.volume 0 T) :
    ‖exactTruncatedMoment N x T - m T‖ ≤ ∫ t in (0 : ℝ)..T,
        2 * legendreRecC (N - 1) * |δ * Ω t| * ‖vecLegendreMoment (x t) N‖ := by
  let e := fun t ↦ exactTruncatedMoment N x t - m t
  let R := fun t ↦ momentClosureRemainder N Nplus ωr δ (Ω t) (vecLegendreMoment (x t) N)
  let g := fun t ↦ 2 * legendreRecC (N - 1) * |δ * Ω t| * ‖vecLegendreMoment (x t) N‖
  have hsq_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ ‖e s‖ ^ 2) (2 * inner ℝ (e t) (R t)) t :=
    fun t ht ↦ by
      obtain ⟨s, hs, hsx, hsdx, hsderiv⟩ := hdx_cont t ht
      have he_deriv : HasDerivAt e (becMomentRHS N Nplus ωr δ (Ω t) (e t) + R t) t :=
        ((hasDerivAt_exactTruncatedMoment_becEnsemble (N := N) hs hsx hsdx hsderiv
          (hx_ode t ht)).sub (hm_ode t ht)).congr_deriv (by rw [becMomentRHS_sub]; abel)
      rw [show (fun s ↦ ‖e s‖ ^ 2) = fun s ↦ inner ℝ (e s) (e s) from
        funext fun s ↦ (real_inner_self_eq_norm_sq (e s)).symm]
      refine (HasDerivAt.inner ℝ he_deriv he_deriv).congr_deriv ?_
      have h0 := inner_becMomentRHS_self N Nplus ωr δ (Ω t) (e t)
      rw [inner_add_left, inner_add_right, real_inner_comm (becMomentRHS N Nplus ωr δ (Ω t) (e t))
        (e t), real_inner_comm (e t) (becMomentRHS N Nplus ωr δ (Ω t) (e t)), h0,
        real_inner_comm (R t) (e t)]; linarith
  by_contra hlt; push Not at hlt
  set I := ∫ t in (0 : ℝ)..T, g t; set eps := (‖e T‖ - I) / 2
  have heps_pos : 0 < eps := half_pos (sub_pos.mpr hlt)
  let w : ℝ → ℝ := fun t ↦ Real.sqrt (‖e t‖ ^ 2 + eps ^ 2)
  have hw_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt w (inner ℝ (e t) (R t) / w t) t := fun t ht ↦
    (((hsq_deriv t ht).add_const (eps ^ 2)).sqrt (by positivity)).congr_deriv
      (by change (2 * inner ℝ (e t) (R t)) / (2 * w t) = inner ℝ (e t) (R t) / w t; ring)
  have hw_abs_deriv_le : ∀ t ∈ Set.Ioo 0 T, ‖deriv w t‖ ≤ g t := fun t ht ↦ by
    have hw_pos : 0 < w t := Real.sqrt_pos.mpr (by positivity)
    rw [(hw_deriv t (Set.Ioo_subset_Icc_self ht)).deriv, Real.norm_eq_abs, abs_div,
      abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    have he_le_w : ‖e t‖ ≤ w t :=
      (Real.sqrt_sq (norm_nonneg (e t))).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg eps])
    have hg_nn : 0 ≤ g t := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (legendreRecC_nonneg _)) (abs_nonneg _)) (norm_nonneg _)
    calc |inner ℝ (e t) (R t)| ≤ ‖e t‖ * ‖R t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖e t‖ * g t := mul_le_mul_of_nonneg_left
          (norm_momentClosureRemainder_le N Nplus ωr δ (Ω t) (vecLegendreMoment (x t) N))
          (norm_nonneg _)
      _ ≤ w t * g t := mul_le_mul_of_nonneg_right he_le_w hg_nn
      _ = g t * w t := mul_comm _ _
  have hw_cont : ContinuousOn (fun s ↦ ‖e s‖ ^ 2 + eps ^ 2) (Set.Icc 0 T) := ContinuousOn.add
    (fun t ht ↦ (hsq_deriv t ht).continuousAt.continuousWithinAt) continuousOn_const
  have hw_disp : ‖w T - w 0‖ ≤ I := norm_sub_le_integral_of_norm_deriv_le_of_le hT hw_cont.sqrt
    (fun t ht ↦ (hw_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall hw_abs_deriv_le) h_int_rem
  have hw0 : w 0 = eps := by simp [w, e, hm_init, Real.sqrt_sq heps_pos.le]
  have hwT_ge : ‖e T‖ ≤ w T :=
    (Real.sqrt_sq (norm_nonneg (e T))).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg eps])
  have hle : w T - w 0 ≤ ‖w T - w 0‖ := le_abs_self _
  have heps_def : 2 * eps = ‖e T‖ - I := by ring
  linarith
/-- Asymptotic decay $\lVert m_N \rVert \to 0$ as $N \to \infty$ for any continuous ensemble
profile. -/
theorem tendsto_norm_vecLegendreMoment_atTop {ι : Type*} [Fintype ι]
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    Filter.Tendsto (fun N : ℕ ↦ ‖vecLegendreMoment f N‖) Filter.atTop (nhds 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (summable_norm_sq_vecLegendreMoment hf).tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

end MomentDerivation

end
end Papers.arxiv_2309_08807
end
