module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Mozaffari, Sikan Li, Zhao Zhang,
   Maryam Mehri Dehnavi, "MKOR: Momentum-Enabled Kronecker-Factor-Based Optimizer Using Rank-1
   Updates", arXiv:2306.01685 (v1), https://arxiv.org/abs/2306.01685. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# MKOR Definitions, Kronecker Preconditioning, and Sherman–Morrison–Woodbury Identities

Core operators and exact algebraic derivations for *MKOR: Momentum-Enabled Kronecker-Factor-Based
Optimizer Using Rank-1 Updates* (`arXiv:2306.01685v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2306_01685` on canonical `Matrix` carriers:

1. **Natural Gradient Descent and KFAC (`src/background.tex`, `src/appendix.tex` §8.3)**:
   `ngdStep`, `kfacStep`, `kfacFactorUpdate`, `empiricalFim`, Kronecker rank-1 outer-product
   factorization (`kronecker_vecMulVec_self`), Kronecker inversion (`inv_kronecker_of_isUnit`), and
   the vectorization equivalence between KFAC matrix preconditioning and Kronecker NGD
   (`vec_kfacStep_eq_ngdStep`).
2. **Sherman–Morrison–Woodbury Natural Gradient Descent (`src/appendix.tex` §8.3)**:
   Hadamard Gram factorization `transpose_khatriRao_mul_self` on canonical `Matrix.khatriRao`,
   the damped SNGD inverse identities `sngd_woodbury_inv` and `sngd_empiricalFim_inv`, and the
   `Fin 2` counterexample `exists_sngd_eq13_ne_empiricalFim_inv`.
3. **The MKOR Algorithm (`src/formulation.tex` Algorithm 1)**:
   sample-mean rank-1 vectors `batchMean`, infinity-norm stabilizer `normStabilize`, scalar
   denominator `mkorDenom`, rank-1 inverse-factor update `mkorInvUpdate` and trajectories
   `mkorInvSeq` / `mkorStabilizedInvSeq`, Frobenius norm rescaling `rescaleToNorm`, and single-layer
   update `mkorLayerDelta`.
4. **Exact Rank-1 / Rank-`r` Sherman–Morrison Identities (`src/formulation.tex`,
   `src/experiments.tex`)**: exact rank-1 momentum inverse `exactMomentumInv_eq`, `Fin 2`
   counterexample `exists_mkorInvUpdate_ne_exactMomentumInv`, covariance rank bound
   `rank_mul_transpose_le_min`, and sequential rank-`r` Sherman–Morrison inversion
   `seqShermanMorrison_eq_inv`.

## Main declarations

* `Papers.arxiv_2306_01685.ngdStep`, `Papers.arxiv_2306_01685.kfacStep`,
  `Papers.arxiv_2306_01685.kfacFactorUpdate`, `Papers.arxiv_2306_01685.empiricalFim`
* `Papers.arxiv_2306_01685.kronecker_vecMulVec_self`,
  `Papers.arxiv_2306_01685.inv_kronecker_of_isUnit`,
  `Papers.arxiv_2306_01685.inv_kronecker_mulVec`,
  `Papers.arxiv_2306_01685.vec_kfacStep_eq_ngdStep`
* `Papers.arxiv_2306_01685.empiricalFim_khatriRao_eq`,
  `Papers.arxiv_2306_01685.transpose_khatriRao_mul_self`,
  `Papers.arxiv_2306_01685.sngd_woodbury_inv`,
  `Papers.arxiv_2306_01685.sngd_empiricalFim_inv`,
  `Papers.arxiv_2306_01685.exists_sngd_eq13_ne_empiricalFim_inv`
* `Papers.arxiv_2306_01685.batchMean`, `Papers.arxiv_2306_01685.normStabilize`,
  `Papers.arxiv_2306_01685.mkorDenom`, `Papers.arxiv_2306_01685.mkorInvUpdate`,
  `Papers.arxiv_2306_01685.mkorInvSeq`, `Papers.arxiv_2306_01685.mkorStabilizedInvSeq`,
  `Papers.arxiv_2306_01685.rescaleToNorm`, `Papers.arxiv_2306_01685.mkorLayerDelta`
* `Papers.arxiv_2306_01685.exactMomentumInv_eq`,
  `Papers.arxiv_2306_01685.exists_mkorInvUpdate_ne_exactMomentumInv`,
  `Papers.arxiv_2306_01685.rank_mul_transpose_le_min`,
  `Papers.arxiv_2306_01685.not_isUnit_transpose_mul_self_of_card_lt`,
  `Papers.arxiv_2306_01685.seqShermanMorrison`,
  `Papers.arxiv_2306_01685.seqShermanMorrison_eq_inv`

## Source correspondence

Formalizes `arXiv:2306.01685v1`:
* `src/background.tex` `\label{eq:ngd}`, `\label{eq:right_factor_momentum}`
* `src/formulation.tex` `\label{alg:mkor}`,
  `\label{eq:rank1_right_factor_inversion}`
* `src/numerical_stability.tex` line 5 (singularity of over-batched `b × b` Gram matrices)
* `src/experiments.tex` lines 231–233 (covariance rank bound and sequential rank-`r` SM extension)
* `src/appendix.tex` `\label{subsection:derivation}`, `\label{eq:sngd}`
-/

public section

namespace Papers.arxiv_2306_01685

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius

/-! ### 1. Natural Gradient Descent and Kronecker-Factored Preconditioning -/

section NgdAndKfac

variable {κ m n b : Type*}

/-- Natural gradient descent parameter update `w - α • (F⁻¹ *ᵥ grad)` on vectorized weights. -/
noncomputable def ngdStep [Fintype κ] [DecidableEq κ] (α : ℝ) (F : Matrix κ κ ℝ)
    (w grad : κ → ℝ) : κ → ℝ :=
  w - α • (F⁻¹ *ᵥ grad)

theorem ngdStep_def [Fintype κ] [DecidableEq κ] (α : ℝ) (F : Matrix κ κ ℝ) (w grad : κ → ℝ) :
    ngdStep α F w grad = w - α • (F⁻¹ *ᵥ grad) := by rfl

@[simp, grind =]
theorem ngdStep_apply [Fintype κ] [DecidableEq κ] (α : ℝ) (F : Matrix κ κ ℝ)
    (w grad : κ → ℝ) (i : κ) :
    ngdStep α F w grad i = w i - α * (F⁻¹ *ᵥ grad) i := by rfl

/-- KFAC matrix parameter update `W - α • (L⁻¹ * grad * R⁻¹)` using left and right factors. -/
noncomputable def kfacStep [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (α : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ) (W grad : Matrix m n ℝ) : Matrix m n ℝ :=
  W - α • (L⁻¹ * grad * R⁻¹)

theorem kfacStep_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (α : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ) (W grad : Matrix m n ℝ) :
    kfacStep α L R W grad = W - α • (L⁻¹ * grad * R⁻¹) := by rfl

@[simp, grind =]
theorem kfacStep_apply [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (α : ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ) (W grad : Matrix m n ℝ) (i : m) (j : n) :
    kfacStep α L R W grad i j = W i j - α * (L⁻¹ * grad * R⁻¹) i j := by rfl

/-- Exponential moving average (momentum) update `γ • M + (1 - γ) • C` for Kronecker factors. -/
def kfacFactorUpdate (γ : ℝ) (M C : Matrix m m ℝ) : Matrix m m ℝ :=
  γ • M + (1 - γ) • C

theorem kfacFactorUpdate_def (γ : ℝ) (M C : Matrix m m ℝ) :
    kfacFactorUpdate γ M C = γ • M + (1 - γ) • C := by rfl

@[simp, grind =]
theorem kfacFactorUpdate_apply (γ : ℝ) (M C : Matrix m m ℝ) (i j : m) :
    kfacFactorUpdate γ M C i j = γ * M i j + (1 - γ) * C i j := by rfl

/-- Empirical Fisher Information Matrix block `(card b)⁻¹ • (X * Xᵀ)` from a batch `X` whose
columns store per-sample gradients. -/
noncomputable def empiricalFim [Fintype b] (X : Matrix κ b ℝ) : Matrix κ κ ℝ :=
  (Fintype.card b : ℝ)⁻¹ • (X * Xᵀ)

theorem empiricalFim_def [Fintype b] (X : Matrix κ b ℝ) :
    empiricalFim X = (Fintype.card b : ℝ)⁻¹ • (X * Xᵀ) := by rfl

/-- Sum-of-outer-products representation `(card b)⁻¹ • ∑ i, vecMulVec (X.col i) (X.col i)` of
`empiricalFim X`. -/
theorem empiricalFim_eq_sum_vecMulVec [Fintype b] (X : Matrix κ b ℝ) :
    empiricalFim X = (Fintype.card b : ℝ)⁻¹ • ∑ i : b, vecMulVec (X.col i) (X.col i) := by
  rw [empiricalFim_def]
  congr 1
  ext p q
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- Mixed-product outer-product identity: the outer product of a Kronecker vector `g ⊗ a` with
itself factors as `(g gᵀ) ⊗ₖ (a aᵀ)`. -/
theorem kronecker_vecMulVec_self (g : m → ℝ) (a : n → ℝ) :
    vecMulVec (fun ij : m × n ↦ g ij.1 * a ij.2) (fun ij : m × n ↦ g ij.1 * a ij.2) =
      vecMulVec g g ⊗ₖ vecMulVec a a := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [vecMulVec_apply, kronecker_apply]
  ring

/-- Matrix mixed-product form `((g ⊗ₖ a) * (g ⊗ₖ a)ᵀ) = (g * gᵀ) ⊗ₖ (a * aᵀ)` on replicated single
columns. -/
theorem mul_transpose_kronecker_replicateCol (g : m → ℝ) (a : n → ℝ) :
    (replicateCol Unit g ⊗ₖ replicateCol Unit a) *
        (replicateCol Unit g ⊗ₖ replicateCol Unit a)ᵀ =
      vecMulVec g g ⊗ₖ vecMulVec a a := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, kronecker_apply,
    transpose_apply, replicateCol_apply, vecMulVec_apply]
  ring

/-- Inverse of a Kronecker product of invertible square matrices: `(L ⊗ₖ R)⁻¹ = L⁻¹ ⊗ₖ R⁻¹`. -/
theorem inv_kronecker_of_isUnit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {L : Matrix m m ℝ} {R : Matrix n n ℝ} (hL : IsUnit L) (hR : IsUnit R) :
    (L ⊗ₖ R)⁻¹ = L⁻¹ ⊗ₖ R⁻¹ := by
  have hLd : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hRd : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  refine inv_eq_right_inv ?_
  rw [← mul_kronecker_mul, mul_nonsing_inv L hLd, mul_nonsing_inv R hRd, one_kronecker_one]

/-- Action of `(L ⊗ₖ R)⁻¹` on any vector `w` factors as `(L⁻¹ ⊗ₖ R⁻¹) *ᵥ w` when `L` and `R` are
invertible. -/
theorem inv_kronecker_mulVec [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {L : Matrix m m ℝ} {R : Matrix n n ℝ} (hL : IsUnit L) (hR : IsUnit R) (w : m × n → ℝ) :
    (L ⊗ₖ R)⁻¹ *ᵥ w = (L⁻¹ ⊗ₖ R⁻¹) *ᵥ w := by
  rw [inv_kronecker_of_isUnit hL hR]

/-- Equivalence between the KFAC matrix update and natural gradient descent with Kronecker FIM
`R ⊗ₖ L` under column-stacking vectorization `Matrix.vec` when `R` is symmetric. -/
theorem vec_kfacStep_eq_ngdStep [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (α : ℝ) {L : Matrix m m ℝ} {R : Matrix n n ℝ} (hL : IsUnit L) (hR : IsUnit R)
    (hRsymm : R.IsSymm) (W grad : Matrix m n ℝ) :
    (kfacStep α L R W grad).vec = ngdStep α (R ⊗ₖ L) W.vec grad.vec := by
  have hRinv_symm : R⁻¹ᵀ = R⁻¹ := hRsymm.inv.eq
  rw [kfacStep_def, ngdStep_def, inv_kronecker_of_isUnit hR hL, vec_sub, vec_smul,
    kronecker_mulVec_vec, hRinv_symm]

end NgdAndKfac

/-! ### 2. SNGD Sherman–Morrison–Woodbury Derivation -/

section SngdWoodbury

variable {m n b : Type*}

/-- Empirical Fisher Information Matrix of a columnwise Khatri–Rao batch `G.khatriRao A` equals the
sample average of Kronecker products of per-sample gradient and activation outer products. -/
theorem empiricalFim_khatriRao_eq [Fintype b] (G : Matrix m b ℝ) (A : Matrix n b ℝ) :
    empiricalFim (G.khatriRao A) =
      (Fintype.card b : ℝ)⁻¹ •
        ∑ i : b, (vecMulVec (G.col i) (G.col i) ⊗ₖ vecMulVec (A.col i) (A.col i)) := by
  rw [empiricalFim_eq_sum_vecMulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (G.khatriRao A).col i = fun ij : m × n ↦ G.col i ij.1 * A.col i ij.2 := by
    ext ⟨r, s⟩
    simp [Matrix.khatriRao_apply]
  rw [hcol]
  exact kronecker_vecMulVec_self (G.col i) (A.col i)

/-- Hadamard Gram identity for the columnwise Khatri–Rao batch gradient matrix:
`(G.khatriRao A)ᵀ * G.khatriRao A = (Aᵀ * A) ⊙ (Gᵀ * G)`. -/
theorem transpose_khatriRao_mul_self [Fintype m] [Fintype n]
    (G : Matrix m b ℝ) (A : Matrix n b ℝ) :
    (G.khatriRao A)ᵀ * G.khatriRao A = (Aᵀ * A) ⊙ (Gᵀ * G) := by
  rw [Matrix.transpose_khatriRao_mul_khatriRao]
  ext i j
  simp [hadamard_apply, mul_comm]

/-- **Sherman–Morrison–Woodbury SNGD identity** (unnormalized Gram form): for any damping `0 < μ`,
`(U * Uᵀ + μ • 1)⁻¹ = μ⁻¹ • (1 - U * ((Aᵀ * A) ⊙ (Gᵀ * G) + μ • 1)⁻¹ * Uᵀ)` where
`U = G.khatriRao A`. -/
theorem sngd_woodbury_inv [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype b] [DecidableEq b] (G : Matrix m b ℝ) (A : Matrix n b ℝ) {μ : ℝ} (hμ : 0 < μ) :
    let U := G.khatriRao A
    (U * Uᵀ + μ • (1 : Matrix (m × n) (m × n) ℝ))⁻¹ =
      μ⁻¹ • ((1 : Matrix (m × n) (m × n) ℝ) -
        U * ((Aᵀ * A) ⊙ (Gᵀ * G) + μ • (1 : Matrix b b ℝ))⁻¹ * Uᵀ) := by
  intro U
  have hP : (μ • (1 : Matrix (m × n) (m × n) ℝ)).PosDef := (PosDef.one).smul hμ
  have hW := hP.woodbury_inv_add_div_smul_self_mul_conjTranspose (d := (1 : ℝ)) (μ := (1 : ℝ))
    zero_lt_one zero_le_one U
  have hPinv : (μ • (1 : Matrix (m × n) (m × n) ℝ))⁻¹ = μ⁻¹ • (1 : Matrix (m × n) (m × n) ℝ) := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hμ.ne', one_mul, one_smul]
  have hUH : Uᴴ = Uᵀ := rfl
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_one, one_smul, hUH, hPinv] at hW
  have hadd : U * Uᵀ + μ • (1 : Matrix (m × n) (m × n) ℝ) =
       μ • (1 : Matrix (m × n) (m × n) ℝ) + U * Uᵀ := add_comm _ _
  have hcap : (1 : Matrix b b ℝ) + Uᵀ * (μ⁻¹ • (1 : Matrix (m × n) (m × n) ℝ)) * U =
      μ⁻¹ • ((Aᵀ * A) ⊙ (Gᵀ * G) + μ • (1 : Matrix b b ℝ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, transpose_khatriRao_mul_self,
      smul_add, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, add_comm]
  have hcapPos : ((Aᵀ * A) ⊙ (Gᵀ * G) + μ • (1 : Matrix b b ℝ)).PosDef := by
    rw [← transpose_khatriRao_mul_self, add_comm]
    exact ((PosDef.one).smul hμ).add_posSemidef (posSemidef_conjTranspose_mul_self U)
  have hcapInv : (μ⁻¹ • ((Aᵀ * A) ⊙ (Gᵀ * G) + μ • (1 : Matrix b b ℝ)))⁻¹ =
      μ • ((Aᵀ * A) ⊙ (Gᵀ * G) + μ • (1 : Matrix b b ℝ))⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hμ.ne', one_smul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hcapPos.isUnit)]
  rw [hadd, hW, hcap, hcapInv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub,
    smul_smul]
  congr 2
  field_simp [hμ.ne']

/-- **Batch-averaged SNGD identity**: for `[Nonempty b]` and damping `0 < μ`,
`(empiricalFim U + μ • 1)⁻¹ =
  μ⁻¹ • (1 - U * ((Aᵀ * A) ⊙ (Gᵀ * G) + (card b * μ) • 1)⁻¹ * Uᵀ)` where `U = G.khatriRao A`. -/
theorem sngd_empiricalFim_inv [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype b] [DecidableEq b] [Nonempty b] (G : Matrix m b ℝ) (A : Matrix n b ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    let U := G.khatriRao A
    (empiricalFim U + μ • (1 : Matrix (m × n) (m × n) ℝ))⁻¹ =
      μ⁻¹ • ((1 : Matrix (m × n) (m × n) ℝ) -
        U * ((Aᵀ * A) ⊙ (Gᵀ * G) + ((Fintype.card b : ℝ) * μ) • (1 : Matrix b b ℝ))⁻¹ * Uᵀ) := by
  intro U
  have hb_pos : (0 : ℝ) < Fintype.card b := Nat.cast_pos.mpr Fintype.card_pos
  have hb_ne : (Fintype.card b : ℝ) ≠ 0 := hb_pos.ne'
  have hbμ : 0 < (Fintype.card b : ℝ) * μ := mul_pos hb_pos hμ
  have hscale : empiricalFim U + μ • (1 : Matrix (m × n) (m × n) ℝ) =
      (Fintype.card b : ℝ)⁻¹ •
        (U * Uᵀ + ((Fintype.card b : ℝ) * μ) • (1 : Matrix (m × n) (m × n) ℝ)) := by
    rw [empiricalFim_def, smul_add, smul_smul, inv_mul_cancel_left₀ hb_ne]
  have hMpos : (U * Uᵀ + ((Fintype.card b : ℝ) * μ) • (1 : Matrix (m × n) (m × n) ℝ)).PosDef := by
    rw [add_comm]
    exact ((PosDef.one).smul hbμ).add_posSemidef (posSemidef_self_mul_conjTranspose U)
  have hinv_smul :
      ((Fintype.card b : ℝ)⁻¹ •
        (U * Uᵀ + ((Fintype.card b : ℝ) * μ) • (1 : Matrix (m × n) (m × n) ℝ)))⁻¹ =
      (Fintype.card b : ℝ) •
        (U * Uᵀ + ((Fintype.card b : ℝ) * μ) • (1 : Matrix (m × n) (m × n) ℝ))⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hb_ne, one_smul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hMpos.isUnit)]
  rw [hscale, hinv_smul, sngd_woodbury_inv G A hbμ, smul_smul]
  congr 1
  field_simp [hb_ne, hμ.ne']

/-- **Concrete `Fin 2` counterexample** showing that the unscaled damping term `+ μ • 1` in
Equation (13) (`src/appendix.tex:131`) disagrees with the batch-averaged empirical FIM
`empiricalFim U` of Equation (10) (`src/appendix.tex:105`) when `card b = 2`, whereas
`sngd_empiricalFim_inv` proves the exact identity with `((Fintype.card b : ℝ) * μ) • 1`. -/
theorem exists_sngd_eq13_ne_empiricalFim_inv :
    ∃ (G A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℝ),
      0 < μ ∧
        let U := G.khatriRao A
        (empiricalFim U + μ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))⁻¹ ≠
          μ⁻¹ • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) -
            U * ((Aᵀ * A) ⊙ (Gᵀ * G) + μ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Uᵀ) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  refine ⟨G, G, 1, zero_lt_one, ?_⟩
  dsimp only
  intro heq
  rw [sngd_empiricalFim_inv G G zero_lt_one] at heq
  have hB : (Gᵀ * G) ⊙ (Gᵀ * G) = Matrix.of ![![(1 : ℝ), 1], ![1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_two, hadamard_apply]
  have hinv2 :
      ((Gᵀ * G) ⊙ (Gᵀ * G) + ((Fintype.card (Fin 2) : ℝ) * 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.of ![![(3 : ℝ) / 8, -1 / 8], ![-1 / 8, 3 / 8]] := by
    rw [hB]
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv1 :
      ((Gᵀ * G) ⊙ (Gᵀ * G) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.of ![![(2 : ℝ) / 3, -1 / 3], ![-1 / 3, 2 / 3]] := by
    rw [hB]
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hinv2, hinv1] at heq
  have h00 := congr_fun₂ heq (0, 0) (0, 0)
  simp [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.khatriRao_apply] at h00
  norm_num at h00

end SngdWoodbury

/-! ### 3. The MKOR Algorithm Operators -/

section MkorOperators

variable {m n b : Type*}

/-- Sample average `(card b)⁻¹ • ∑ j, X.col j` across the columns of a batch matrix `X`. -/
noncomputable def batchMean [Fintype b] (X : Matrix m b ℝ) : m → ℝ :=
  (Fintype.card b : ℝ)⁻¹ • ∑ j : b, X.col j

theorem batchMean_def [Fintype b] (X : Matrix m b ℝ) :
    batchMean X = (Fintype.card b : ℝ)⁻¹ • ∑ j : b, X.col j := by rfl

@[simp, grind =]
theorem batchMean_apply [Fintype b] (X : Matrix m b ℝ) (i : m) :
    batchMean X i = (Fintype.card b : ℝ)⁻¹ * ∑ j : b, X i j := by
  simp [batchMean_def, Finset.sum_apply]

/-- Norm-based inverse-factor stabilizer: replaces `X` by the convex combination
`ζ • X + (1 - ζ) • 1` towards the identity matrix whenever `ε < X.maxNorm`. -/
noncomputable def normStabilize [Fintype m] [DecidableEq m] (ε ζ : ℝ)
    (X : Matrix m m ℝ) : Matrix m m ℝ :=
  if ε < X.maxNorm then ζ • X + (1 - ζ) • 1 else X

theorem normStabilize_def [Fintype m] [DecidableEq m] (ε ζ : ℝ) (X : Matrix m m ℝ) :
    normStabilize ε ζ X = if ε < X.maxNorm then ζ • X + (1 - ζ) • 1 else X := by rfl

/-- Scalar denominator `1 + γ * (1 - γ) * (v ⬝ᵥ (X *ᵥ v))` in MKOR's rank-1 factor update. -/
def mkorDenom [Fintype m] (γ : ℝ) (X : Matrix m m ℝ) (v : m → ℝ) : ℝ :=
  1 + γ * (1 - γ) * (v ⬝ᵥ (X *ᵥ v))

theorem mkorDenom_def [Fintype m] (γ : ℝ) (X : Matrix m m ℝ) (v : m → ℝ) :
    mkorDenom γ X v = 1 + γ * (1 - γ) * (v ⬝ᵥ (X *ᵥ v)) := by rfl

@[simp, grind =]
theorem mkorDenom_zero_vec [Fintype m] (γ : ℝ) (X : Matrix m m ℝ) :
    mkorDenom γ X 0 = 1 := by
  simp [mkorDenom_def]

/-- MKOR additive rank-1 inverse-factor update
`γ • X + ((1 - γ) / (γ ^ 2 * (1 + γ * (1 - γ) * vᵀ X v))) • vecMulVec (X *ᵥ v) (X *ᵥ v)`. -/
noncomputable def mkorInvUpdate [Fintype m] (γ : ℝ) (X : Matrix m m ℝ) (v : m → ℝ) :
    Matrix m m ℝ :=
  γ • X + ((1 - γ) / (γ ^ 2 * mkorDenom γ X v)) • vecMulVec (X *ᵥ v) (X *ᵥ v)

theorem mkorInvUpdate_def [Fintype m] (γ : ℝ) (X : Matrix m m ℝ) (v : m → ℝ) :
    mkorInvUpdate γ X v =
      γ • X + ((1 - γ) / (γ ^ 2 * mkorDenom γ X v)) • vecMulVec (X *ᵥ v) (X *ᵥ v) := by rfl

@[simp, grind =]
theorem mkorInvUpdate_apply [Fintype m] (γ : ℝ) (X : Matrix m m ℝ) (v : m → ℝ) (i j : m) :
    mkorInvUpdate γ X v i j =
      γ * X i j + ((1 - γ) / (γ ^ 2 * mkorDenom γ X v)) * ((X *ᵥ v) i * (X *ᵥ v) j) := by rfl

/-- Matrix-product representation `X * vecMulVec v v * Xᵀ` of the rank-1 update term in
`mkorInvUpdate`. -/
theorem mkorInvUpdate_eq_mul_transpose [Fintype m] (γ : ℝ) (X : Matrix m m ℝ) (v : m → ℝ) :
    mkorInvUpdate γ X v =
      γ • X + ((1 - γ) / (γ ^ 2 * mkorDenom γ X v)) • (X * vecMulVec v v * Xᵀ) := by
  rw [mkorInvUpdate_def]
  congr 2
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Symmetric matrix-product representation `X * vecMulVec v v * X` of `mkorInvUpdate` whenever `X`
is symmetric. -/
theorem mkorInvUpdate_eq_mul_of_isSymm [Fintype m] (γ : ℝ) {X : Matrix m m ℝ}
    (hX : X.IsSymm) (v : m → ℝ) :
    mkorInvUpdate γ X v =
      γ • X + ((1 - γ) / (γ ^ 2 * mkorDenom γ X v)) • (X * vecMulVec v v * X) := by
  rw [mkorInvUpdate_eq_mul_transpose, hX.eq]

/-- Unstabilized MKOR inverse-factor trajectory initialized at the identity matrix `1` and updated
recursively via `mkorInvUpdate`. -/
noncomputable def mkorInvSeq [Fintype m] [DecidableEq m] (γ : ℝ) (v : ℕ → m → ℝ) :
    ℕ → Matrix m m ℝ
  | 0 => 1
  | t + 1 => mkorInvUpdate γ (mkorInvSeq γ v t) (v t)

@[simp, grind =]
theorem mkorInvSeq_zero [Fintype m] [DecidableEq m] (γ : ℝ) (v : ℕ → m → ℝ) :
    mkorInvSeq γ v 0 = 1 := by rfl

@[simp, grind =]
theorem mkorInvSeq_succ [Fintype m] [DecidableEq m] (γ : ℝ) (v : ℕ → m → ℝ) (t : ℕ) :
    mkorInvSeq γ v (t + 1) = mkorInvUpdate γ (mkorInvSeq γ v t) (v t) := by rfl

/-- Stabilized MKOR inverse-factor trajectory initialized at `1` and applying `normStabilize`
followed by `mkorInvUpdate` at each iteration. -/
noncomputable def mkorStabilizedInvSeq [Fintype m] [DecidableEq m] (ε ζ γ : ℝ)
    (v : ℕ → m → ℝ) : ℕ → Matrix m m ℝ
  | 0 => 1
  | t + 1 => mkorInvUpdate γ (normStabilize ε ζ (mkorStabilizedInvSeq ε ζ γ v t)) (v t)

@[simp, grind =]
theorem mkorStabilizedInvSeq_zero [Fintype m] [DecidableEq m] (ε ζ γ : ℝ) (v : ℕ → m → ℝ) :
    mkorStabilizedInvSeq ε ζ γ v 0 = 1 := by rfl

@[simp, grind =]
theorem mkorStabilizedInvSeq_succ [Fintype m] [DecidableEq m] (ε ζ γ : ℝ)
    (v : ℕ → m → ℝ) (t : ℕ) :
    mkorStabilizedInvSeq ε ζ γ v (t + 1) =
      mkorInvUpdate γ (normStabilize ε ζ (mkorStabilizedInvSeq ε ζ γ v t)) (v t) := by rfl

/-- Frobenius-norm rescaling `(‖target‖ / ‖P‖) • P`, scaling a preconditioned direction `P` to
match the Frobenius norm of `target`. -/
noncomputable def rescaleToNorm [Fintype m] [Fintype n] (target P : Matrix m n ℝ) :
    Matrix m n ℝ :=
  (‖target‖ / ‖P‖) • P

theorem rescaleToNorm_def [Fintype m] [Fintype n] (target P : Matrix m n ℝ) :
    rescaleToNorm target P = (‖target‖ / ‖P‖) • P := by rfl

@[simp, grind =]
theorem rescaleToNorm_zero_left [Fintype m] [Fintype n] (P : Matrix m n ℝ) :
    rescaleToNorm (0 : Matrix m n ℝ) P = 0 := by
  simp [rescaleToNorm_def]

@[simp, grind =]
theorem rescaleToNorm_zero_right [Fintype m] [Fintype n] (target : Matrix m n ℝ) :
    rescaleToNorm target (0 : Matrix m n ℝ) = 0 := by
  simp [rescaleToNorm_def]

/-- Single-layer MKOR preconditioned and rescaled gradient direction, returning
`rescaleToNorm grad (Linv * grad * Rinv)` on second-order layers and raw `grad` otherwise. -/
noncomputable def mkorLayerDelta [Fintype m] [Fintype n] (isSecondOrder : Bool)
    (Linv : Matrix m m ℝ) (Rinv : Matrix n n ℝ) (grad : Matrix m n ℝ) : Matrix m n ℝ :=
  if isSecondOrder then rescaleToNorm grad (Linv * grad * Rinv) else grad

theorem mkorLayerDelta_def [Fintype m] [Fintype n] (isSecondOrder : Bool)
    (Linv : Matrix m m ℝ) (Rinv : Matrix n n ℝ) (grad : Matrix m n ℝ) :
    mkorLayerDelta isSecondOrder Linv Rinv grad =
      if isSecondOrder then rescaleToNorm grad (Linv * grad * Rinv) else grad := by rfl

@[simp, grind =]
theorem mkorLayerDelta_true [Fintype m] [Fintype n]
    (Linv : Matrix m m ℝ) (Rinv : Matrix n n ℝ) (grad : Matrix m n ℝ) :
    mkorLayerDelta true Linv Rinv grad = rescaleToNorm grad (Linv * grad * Rinv) := by rfl

@[simp, grind =]
theorem mkorLayerDelta_false [Fintype m] [Fintype n]
    (Linv : Matrix m m ℝ) (Rinv : Matrix n n ℝ) (grad : Matrix m n ℝ) :
    mkorLayerDelta false Linv Rinv grad = grad := by rfl

end MkorOperators

/-! ### 4. Exact Rank-1 Momentum Sherman–Morrison, Covariance Rank, and Rank-`r` Extension -/

section ShermanMorrisonAndHigherRank

/-- **Exact Sherman–Morrison formula for the rank-1 momentum update**
`(γ • L + (1 - γ) • vecMulVec v v)⁻¹` when `L` is positive definite and `0 < γ ≤ 1`:
its leading term is `γ⁻¹ • L⁻¹` and its rank-1 correction carries a minus sign. -/
theorem exactMomentumInv_eq {m : Type*} [Fintype m] [DecidableEq m]
    {L : Matrix m m ℝ} (hL : L.PosDef) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (v : m → ℝ) :
    (kfacFactorUpdate γ L (vecMulVec v v))⁻¹ =
      γ⁻¹ • L⁻¹ -
        ((1 - γ) / (γ ^ 2 * (1 + ((1 - γ) / γ) * (v ⬝ᵥ (L⁻¹ *ᵥ v))))) •
          vecMulVec (L⁻¹ *ᵥ v) (L⁻¹ *ᵥ v) := by
  have hγL : (γ • L).PosDef := hL.smul hγ₀
  have hγLinv : (γ • L)⁻¹ = γ⁻¹ • L⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ₀.ne', one_smul,
      mul_nonsing_inv L ((isUnit_iff_isUnit_det L).mp hL.isUnit)]
  have hquad_nn : 0 ≤ v ⬝ᵥ (L⁻¹ *ᵥ v) := by
    simpa using hL.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hc_nn : 0 ≤ (1 - γ) / γ := div_nonneg (sub_nonneg.mpr hγ₁) hγ₀.le
  have hden : 1 + (1 - γ) * (v ⬝ᵥ ((γ • L)⁻¹ *ᵥ v)) ≠ 0 := by
    rw [hγLinv, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv]
    linarith [mul_nonneg hc_nn hquad_nn]
  rw [kfacFactorUpdate_def, sherman_morrison_inv_add_smul_vecMulVec hγL.isUnit (1 - γ) hden,
    hγLinv]
  have hsymm : v ᵥ* (γ⁻¹ • L⁻¹) = (γ⁻¹ • L⁻¹) *ᵥ v := by
    ext i
    simp only [vecMul, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hLi : L⁻¹ x i = L⁻¹ i x := congr_fun₂ hL.inv.isHermitian.eq i x
    rw [hLi]
    ring
  rw [hsymm, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hγne : γ ≠ 0 := hγ₀.ne'
  field_simp [hγne]

/-- **Concrete `Fin 2` counterexample** showing that `mkorInvUpdate γ L⁻¹ v` does not equal the
exact Sherman–Morrison inverse `(kfacFactorUpdate γ L (vecMulVec v v))⁻¹` of the rank-1 momentum
factor on `2 × 2` positive-definite matrices (`L = 1`, `γ = 1 / 2`, `v = ![1, 0]`). -/
theorem exists_mkorInvUpdate_ne_exactMomentumInv :
    ∃ (L : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) (v : Fin 2 → ℝ),
      L.PosDef ∧ 0 < γ ∧ γ < 1 ∧ v ≠ 0 ∧
        (kfacFactorUpdate γ L (vecMulVec v v))⁻¹ ≠ mkorInvUpdate γ L⁻¹ v := by
  refine ⟨1, 1 / 2, ![1, 0], PosDef.one, by norm_num, by norm_num, ?_, ?_⟩
  · intro hv
    have h0 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 = 0 := congr_fun hv 0
    norm_num at h0
  · intro heq
    have hmat : kfacFactorUpdate (1 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (vecMulVec ![1, 0] ![1, 0]) = diagonal ![1, 1 / 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kfacFactorUpdate_apply]
    have hinv : (diagonal ![(1 : ℝ), 1 / 2])⁻¹ = diagonal ![1, 2] := by
      refine inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmat, hinv, inv_one] at heq
    have h11 := congr_fun₂ heq 1 1
    simp [mkorInvUpdate_apply, mkorDenom_def, mulVec, dotProduct, Fin.sum_univ_two] at h11
    norm_num at h11

/-- **Covariance matrix rank bound**: for `X : Matrix d b ℝ`, `(X * Xᵀ).rank = X.rank` and
`(X * Xᵀ).rank ≤ min (Fintype.card b) (Fintype.card d)`. -/
theorem rank_mul_transpose_le_min {d b : Type*} [Fintype d] [Fintype b] (X : Matrix d b ℝ) :
    (X * Xᵀ).rank = X.rank ∧ (X * Xᵀ).rank ≤ min (Fintype.card b) (Fintype.card d) := by
  have heq : (X * Xᵀ).rank = X.rank := rank_self_mul_conjTranspose X
  refine ⟨heq, le_min ?_ ?_⟩
  · rw [heq]; exact X.rank_le_card_width
  · rw [heq]; exact X.rank_le_card_height

/-- **Singularity of over-batched Gram matrices** (`src/numerical_stability.tex:5`):
for `X : Matrix d b ℝ`, when the batch size exceeds the feature dimension
(`Fintype.card d < Fintype.card b`), the `b × b` Gram matrix `Xᵀ * X` has rank at most
`Fintype.card d < Fintype.card b` and is therefore singular (`¬ IsUnit (Xᵀ * X)` and
`(Xᵀ * X).det = 0`). -/
theorem not_isUnit_transpose_mul_self_of_card_lt {d b : Type*} [Fintype d] [Fintype b]
    [DecidableEq b] (X : Matrix d b ℝ) (hcard : Fintype.card d < Fintype.card b) :
    (Xᵀ * X).rank ≤ Fintype.card d ∧ ¬ IsUnit (Xᵀ * X) ∧ (Xᵀ * X).det = 0 := by
  have hrank : (Xᵀ * X).rank ≤ Fintype.card d := by
    rw [rank_transpose_mul_self]
    exact X.rank_le_card_height
  have hnot_unit : ¬ IsUnit (Xᵀ * X) := by
    intro hunit
    have hfull := rank_of_isUnit (Xᵀ * X) hunit
    omega
  refine ⟨hrank, hnot_unit, ?_⟩
  by_contra hdet
  exact hnot_unit ((isUnit_iff_isUnit_det (Xᵀ * X)).mpr (isUnit_iff_ne_zero.mpr hdet))

/-- Sequential rank-1 Sherman–Morrison inverse accumulator, applying `r` rank-1 Sherman–Morrison
updates starting from `Pinv`. -/
noncomputable def seqShermanMorrison {d : Type*} [Fintype d] :
    ∀ {r : ℕ}, Matrix d d ℝ → (Fin r → d → ℝ) → Matrix d d ℝ
  | 0, Pinv, _ => Pinv
  | _ + 1, Pinv, c =>
      let prev := seqShermanMorrison Pinv (fun i ↦ c i.castSucc)
      let u := c (Fin.last _)
      prev - (1 + u ⬝ᵥ (prev *ᵥ u))⁻¹ • vecMulVec (prev *ᵥ u) (u ᵥ* prev)

@[simp, grind =]
theorem seqShermanMorrison_zero {d : Type*} [Fintype d] (Pinv : Matrix d d ℝ)
    (c : Fin 0 → d → ℝ) :
    seqShermanMorrison Pinv c = Pinv := by rfl

@[simp, grind =]
theorem seqShermanMorrison_succ {d : Type*} [Fintype d] {r : ℕ} (Pinv : Matrix d d ℝ)
    (c : Fin (r + 1) → d → ℝ) :
    seqShermanMorrison Pinv c =
      let prev := seqShermanMorrison Pinv (fun i ↦ c i.castSucc)
      let u := c (Fin.last r)
      prev - (1 + u ⬝ᵥ (prev *ᵥ u))⁻¹ • vecMulVec (prev *ᵥ u) (u ᵥ* prev) := by rfl

/-- **Exactness of sequential rank-`r` Sherman–Morrison updates**: starting from `P⁻¹` for any
positive-definite `P`, `r` sequential rank-1 Sherman–Morrison steps preserve positive definiteness
of `P + ∑ i, c_i c_iᵀ` and compute its exact inverse. -/
theorem seqShermanMorrison_eq_inv {d : Type*} [Fintype d] [DecidableEq d]
    {P : Matrix d d ℝ} (hP : P.PosDef) :
    ∀ {r : ℕ} (c : Fin r → d → ℝ),
      (P + ∑ i : Fin r, vecMulVec (c i) (c i)).PosDef ∧
        seqShermanMorrison P⁻¹ c = (P + ∑ i : Fin r, vecMulVec (c i) (c i))⁻¹
  | 0, c => by simp [hP]
  | r + 1, c => by
      obtain ⟨hPr, hinv⟩ := seqShermanMorrison_eq_inv hP (fun i : Fin r ↦ c i.castSucc)
      have hsum : (∑ i : Fin (r + 1), vecMulVec (c i) (c i)) =
          (∑ i : Fin r, vecMulVec (c i.castSucc) (c i.castSucc)) +
            vecMulVec (c (Fin.last r)) (c (Fin.last r)) :=
        Fin.sum_univ_castSucc _
      rw [hsum, ← add_assoc]
      refine ⟨?_, ?_⟩
      · simpa using hPr.add_vecMulVec_self_star (c (Fin.last r))
      · rw [seqShermanMorrison_succ, hinv]
        simpa using (hPr.inv_add_vecMulVec_self_star (c (Fin.last r))).symm

end ShermanMorrisonAndHigherRank

end Papers.arxiv_2306_01685
