module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, Azin Shahiri, "The tilted
   CHSH games: an operator algebraic classification", arXiv:2302.08475 (v1),
   https://arxiv.org/abs/2302.08475. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08475.BinaryGames
public import Papers.arxiv_2302_08475.TiltedCHSHState
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Normed.Module.HahnBanach

/-!
# End-to-End Operator-Algebraic Classification of Tilted CHSH Games

This module wires the fiberwise quantum value (`TiltedCHSHValue.lean`) and unique optimal state
classification (`TiltedCHSHState.lean`) back to the canonical two-player $C^*$-algebra
`TwoPlayerCStarAlgebra` $= C^*(\mathbb{Z}/2 * \mathbb{Z}/2) \otimes_{\min}
C^*(\mathbb{Z}/2 * \mathbb{Z}/2)$ of Alexander Frei and Azin Shahiri, *The tilted CHSH games:
an operator algebraic classification*, `arXiv:2302.08475v1`, verified under standard Lean axioms.

## Main declarations

- `tiltedCHSH`, `twoPlayerEmbedding_tiltedCHSH`, `tiltedCHSH_isSelfAdjoint`,
  `norm_tiltedCHSH_eq`, `tiltedCHSH_norm_sq_global`, `tiltedCHSH_norm_quantum`,
  `tiltedCHSH_norm_neg_alpha`, `tiltedCHSH_norm_neg_beta`,
  `tiltedCHSH_not_inv_alpha_symmetric_algebra`, `spectrum_tiltedCHSHContinuous_neg`:
  canonical tilted CHSH operator in `TwoPlayerCStarAlgebra`, global norm classification, sign
  symmetries, non-symmetry under $\alpha \mapsto \alpha^{-1}$, and continuous spectrum reflection.
- `tiltedCHSH_maximisingSet_local_one`, `tiltedCHSH_maximisingSet_local_alpha`:
  complete maximising-locus classification in both classical regions (`Quantum-state.tex:198–206`).
- `exists_state_extension_twoPlayer`, `optimalTwoPlayerState`, `optimalTwoPlayerState_apply`,
  `optimalTwoPlayerState_mem_stateSpace`, `optimalTwoPlayerState_tiltedCHSH`,
  `tiltedCHSH_unique_optimal_twoPlayerState`, `tiltedCHSH_twoPlayer_moment_table`,
  `tiltedCHSH_twoPlayer_higher_moment_v_uvu`, `tiltedCHSH_twoPlayer_anticomm_obstruction`:
  Hahn–Banach state extension, unique optimal state on `TwoPlayerCStarAlgebra`, complete 4 × 4
  correlation table, higher-order moment, and anticommutator GNS obstruction.
- `optimalVector_schmidt_decomp`, `fiber_word_reduction`, `fiber_word_span_eq_top`,
  `counterexample_twoPlayer_uv_4uv`, `counterexample_higher_moment_v_uvu`,
  `quantum_region_nonempty`: explicit Schmidt decomposition, finite word span on $M_2(\mathbb{C})$,
  algebra-level errata counterexamples at $(\alpha, \beta) = (1, 0)$, and non-vacuity witness.
-/

public noncomputable section

namespace Papers.arxiv_2302_08475

open CStarAlgebra Complex Matrix
open scoped CStarAlgebra ComplexConjugate ComplexOrder Kronecker Matrix.Norms.L2Operator
  Pointwise ZeroAtInfty

/-- Local spectral partial order on $M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$. -/
local instance instPartialOrderMatrix4Class :
    PartialOrder (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := CStarAlgebra.spectralOrder _
/-- Local spectral star-ordered ring instance on $M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$. -/
local instance instStarOrderedRingMatrix4Class :
    StarOrderedRing (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := CStarAlgebra.spectralOrderedRing _
/-- Local spectral partial order on `TwoPlayerFiberSpace`. -/
local instance instPartialOrderTwoPlayerFiber :
    PartialOrder TwoPlayerFiberSpace := CStarAlgebra.spectralOrder _
/-- Local spectral star-ordered ring instance on `TwoPlayerFiberSpace`. -/
local instance instStarOrderedRingTwoPlayerFiber :
    StarOrderedRing TwoPlayerFiberSpace := CStarAlgebra.spectralOrderedRing _

private lemma abs_mul_le_one_of_quantum {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hLa : α ^ 2 * β ^ 2 < 1) : |α * β| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ]

private lemma norm_liftZeroAtInfty_eq_self (f : TwoPlayerFiberSpace) :
    ‖ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f‖ = ‖f‖ :=
  le_antisymm
    (by rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg _)]
        exact fun x ↦ ContinuousMap.norm_coe_le_norm f x)
    (by rw [ContinuousMap.norm_le f (norm_nonneg _)]
        exact fun x ↦ BoundedContinuousFunction.norm_coe_le_norm
          (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f).toBCF x)

/-! ### Section 1: Canonical Tilted CHSH Operator in `TwoPlayerCStarAlgebra` -/

/-- The canonical tilted CHSH bias operator
$\alpha\, u_A (u_B + v_B) + v_A (u_B - v_B) + 2\beta\, u_A$ in `TwoPlayerCStarAlgebra`
(`Quantum-value.tex`, Eq. (1)). -/
def tiltedCHSH (α β : ℝ) : TwoPlayerCStarAlgebra :=
  (α : ℂ) • (gameGenUA * (gameGenUB + gameGenVB)) +
    (gameGenVA * (gameGenUB - gameGenVB)) +
    ((2 * β : ℝ) : ℂ) • gameGenUA

/-- The faithful embedding `twoPlayerEmbedding` maps `tiltedCHSH α β` to
`tiltedCHSHContinuous α β`. -/
theorem twoPlayerEmbedding_tiltedCHSH (α β : ℝ) :
    twoPlayerEmbedding (tiltedCHSH α β) = tiltedCHSHContinuous α β := by
  ext p ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [tiltedCHSH, tiltedCHSHContinuous_apply, map_add, map_smul, map_mul,
    map_sub, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
    ContinuousMap.sub_apply, twoPlayerEmbedding_gameGenUA, twoPlayerEmbedding_gameGenVA,
    twoPlayerEmbedding_gameGenUB, twoPlayerEmbedding_gameGenVB]
  have h1 : (canonicalGenU p.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ canonicalGenU p.2 +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ canonicalGenV p.2) =
      pauliU p.1 ⊗ₖ (pauliU p.2 + pauliV p.2) := by
    rw [← Matrix.kronecker_add, ← Matrix.mul_kronecker_mul, mul_one, one_mul]; rfl
  have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ canonicalGenU p.2 -
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ canonicalGenV p.2 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (canonicalGenU p.2 - canonicalGenV p.2) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
  have h2 : (canonicalGenV p.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ canonicalGenU p.2 -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ canonicalGenV p.2) =
      pauliV p.1 ⊗ₖ (pauliU p.2 - pauliV p.2) := by
    rw [hsub, ← Matrix.mul_kronecker_mul, mul_one, one_mul]; rfl
  rw [tiltedCHSHFiber_eq, h1, h2]; rfl

/-- `tiltedCHSH α β` is self-adjoint in `TwoPlayerCStarAlgebra`. -/
theorem tiltedCHSH_isSelfAdjoint (α β : ℝ) : IsSelfAdjoint (tiltedCHSH α β) := by
  change star (tiltedCHSH α β) = tiltedCHSH α β
  apply twoPlayerEmbedding_injective
  rw [map_star, twoPlayerEmbedding_tiltedCHSH]
  ext p : 1
  exact isHermitian_tiltedCHSHFiber α β p.1 p.2

/-- Norm preservation: `‖tiltedCHSH α β‖ = ‖tiltedCHSHContinuous α β‖`. -/
theorem norm_tiltedCHSH_eq (α β : ℝ) : ‖tiltedCHSH α β‖ = ‖tiltedCHSHContinuous α β‖ := by
  rw [← norm_twoPlayerEmbedding, twoPlayerEmbedding_tiltedCHSH]

/-- **Theorem 4.1 / Intro Theorem B (global norm formula on `TwoPlayerCStarAlgebra`)**:
exact squared operator norm of `tiltedCHSH α β` for all `α, β ≥ 0`. -/
theorem tiltedCHSH_norm_sq_global (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖tiltedCHSH α β‖ ^ 2 =
      if |α * β| ≤ 1 then max (4 * (1 + α ^ 2) * (1 + β ^ 2)) (4 * (1 + β) ^ 2)
      else max (4 * (1 + β) ^ 2) (4 * (α + β) ^ 2) := by
  rw [norm_tiltedCHSH_eq]; exact tiltedCHSH_global_sup_norm_sq α β hα hβ

/-- **Quantum value on `TwoPlayerCStarAlgebra`**: in the strict quantum region,
`‖tiltedCHSH α β‖ = 2√(1 + α²)√(1 + β²)`. -/
theorem tiltedCHSH_norm_quantum (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1) :
    ‖tiltedCHSH α β‖ = 2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2) := by
  rw [norm_tiltedCHSH_eq]; exact norm_tiltedCHSHContinuous_quantum α β hα hβ hL1 hLa

/-- Sign symmetry in `α` on `TwoPlayerCStarAlgebra`. -/
theorem tiltedCHSH_norm_neg_alpha (α β : ℝ) : ‖tiltedCHSH (-α) β‖ = ‖tiltedCHSH α β‖ := by
  simp only [norm_tiltedCHSH_eq, norm_tiltedCHSHContinuous_neg_alpha]

/-- Sign symmetry in `β` on `TwoPlayerCStarAlgebra`. -/
theorem tiltedCHSH_norm_neg_beta (α β : ℝ) : ‖tiltedCHSH α (-β)‖ = ‖tiltedCHSH α β‖ := by
  simp only [norm_tiltedCHSH_eq, norm_tiltedCHSHContinuous_neg_beta]

/-- Failure of `α ↦ α⁻¹` norm symmetry on `TwoPlayerCStarAlgebra`. -/
theorem tiltedCHSH_not_inv_alpha_symmetric_algebra :
    ¬ ∀ α β : ℝ, ‖tiltedCHSH α β‖ = ‖tiltedCHSH α⁻¹ β‖ := by
  simpa only [norm_tiltedCHSH_eq] using tiltedCHSH_not_inv_alpha_symmetric

/-- Global spectrum reflection symmetry of `tiltedCHSHContinuous α β` in `TwoPlayerFiberSpace`
(`Quantum-value.tex`, line 22): conjugation by constant $Y \otimes 1$ negates the element. -/
theorem spectrum_tiltedCHSHContinuous_neg (α β : ℝ) :
    spectrum ℂ (tiltedCHSHContinuous α β) = -spectrum ℂ (tiltedCHSHContinuous α β) := by
  let W₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    TauCeti.pauli ![0, 1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hY_sq : TauCeti.pauli ![0, 1, 0] * TauCeti.pauli ![0, 1, 0] = 1 := by
    rw [TauCeti.pauli_mul_self]
    have hdot : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hdot, Complex.ofReal_one, one_smul]
  have hW₀_sq : W₀ * W₀ = 1 := by
    dsimp [W₀]; rw [← Matrix.mul_kronecker_mul, hY_sq, one_mul, Matrix.one_kronecker_one]
  let W : TwoPlayerFiberSpace := ContinuousMap.const _ W₀
  have hW_sq : W * W = 1 := by ext p : 1; exact hW₀_sq
  have hY_conj : ∀ x : Fin 3 → ℝ, x 1 = 0 →
      TauCeti.pauli ![0, 1, 0] * TauCeti.pauli x * TauCeti.pauli ![0, 1, 0] =
        -TauCeti.pauli x := fun x hx ↦ by
    have hanti : TauCeti.pauli ![0, 1, 0] * TauCeti.pauli x +
        TauCeti.pauli x * TauCeti.pauli ![0, 1, 0] = 0 := by
      rw [TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, dotProduct_comm x ![0, 1, 0],
        ← cross_anticomm, map_neg]
      have hdot : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ x = 0 := by
        simp [dotProduct, Fin.sum_univ_three, hx]
      rw [hdot]; simp
    calc TauCeti.pauli ![0, 1, 0] * TauCeti.pauli x * TauCeti.pauli ![0, 1, 0]
        = (TauCeti.pauli ![0, 1, 0] * TauCeti.pauli x +
            TauCeti.pauli x * TauCeti.pauli ![0, 1, 0]) * TauCeti.pauli ![0, 1, 0] -
            TauCeti.pauli x * (TauCeti.pauli ![0, 1, 0] * TauCeti.pauli ![0, 1, 0]) := by
            noncomm_ring
      _ = -TauCeti.pauli x := by rw [hanti, zero_mul, hY_sq, mul_one, zero_sub]
  have hneg : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (-A) ⊗ₖ B = -(A ⊗ₖ B) := fun A B ↦ by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  have hconj : W * tiltedCHSHContinuous α β * W = -tiltedCHSHContinuous α β := by
    ext p : 1
    change W₀ * tiltedCHSHFiber α β p.1 p.2 * W₀ = -tiltedCHSHFiber α β p.1 p.2
    have hYU : TauCeti.pauli ![0, 1, 0] * pauliU p.1 * TauCeti.pauli ![0, 1, 0] = -pauliU p.1 :=
      hY_conj ![0, 0, 1] rfl
    have hYV : TauCeti.pauli ![0, 1, 0] * pauliV p.1 * TauCeti.pauli ![0, 1, 0] = -pauliV p.1 :=
      hY_conj ![Real.sqrt (1 - (p.1 : ℝ) ^ 2), 0, (p.1 : ℝ)] rfl
    dsimp [W₀]
    rw [tiltedCHSHFiber_eq, mul_add, mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hYU, hYV]
    simp only [one_mul, mul_one, hneg, smul_neg]; module
  let φ : TwoPlayerFiberSpace ≃ₐ[ℂ] TwoPlayerFiberSpace :=
    { toFun := fun f ↦ W * f * W
      invFun := fun f ↦ W * f * W
      left_inv := fun f ↦ by
        dsimp only; rw [← mul_assoc, ← mul_assoc, hW_sq, one_mul, mul_assoc, hW_sq, mul_one]
      right_inv := fun f ↦ by
        dsimp only; rw [← mul_assoc, ← mul_assoc, hW_sq, one_mul, mul_assoc, hW_sq, mul_one]
      map_mul' := fun f g ↦ by simp only [mul_assoc]; rw [← mul_assoc W W, hW_sq, one_mul]
      map_add' := fun _ _ ↦ by noncomm_ring
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hW_sq] }
  have hspec := AlgEquiv.spectrum_eq φ (tiltedCHSHContinuous α β)
  change spectrum ℂ (W * tiltedCHSHContinuous α β * W) = _ at hspec
  rw [hconj, ← spectrum.neg_eq] at hspec; exact hspec.symm

/-! ### Section 2: Complete Maximising-Locus Classification (`Quantum-state.tex:198–206`) -/

private lemma fiber_norm_sq_convex (α β : ℝ) (sA sB : Set.Icc (-1 : ℝ) 1) :
    ‖tiltedCHSHFiber α β sA sB‖ ^ 2 =
      4 * ((α * Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 +
        (1 - (Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2) + β ^ 2 +
        2 * Real.sqrt ((sA : ℝ) ^ 2 *
          (β ^ 2 * ((α * Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 +
            (1 - (Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2))) +
          (1 - (sA : ℝ) ^ 2) *
            ((α * Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 *
              ((1 - (Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2) + β ^ 2)))) := by
  rw [norm_tiltedCHSHFiber_sq]
  have hx2 : (Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 = (1 + (sB : ℝ)) / 2 :=
    Real.sq_sqrt (by linarith [sB.2.1])
  have hy2 : (Real.sqrt ((1 - (sB : ℝ)) / 2)) ^ 2 = (1 - (sB : ℝ)) / 2 :=
    Real.sq_sqrt (by linarith [sB.2.2])
  simp only [mul_pow, hx2, hy2]
  have hy_sub : (1 - (sB : ℝ)) / 2 = 1 - (1 + (sB : ℝ)) / 2 := by ring
  have hrad :
      α ^ 2 * β ^ 2 * ((1 + (sB : ℝ)) / 2) +
        β ^ 2 * ((1 - (sB : ℝ)) / 2) * (sA : ℝ) ^ 2 +
        α ^ 2 * ((1 + (sB : ℝ)) / 2) * ((1 - (sB : ℝ)) / 2) * (1 - (sA : ℝ) ^ 2) =
      (sA : ℝ) ^ 2 * (β ^ 2 * (α ^ 2 * ((1 + (sB : ℝ)) / 2) + (1 - (1 + (sB : ℝ)) / 2))) +
        (1 - (sA : ℝ) ^ 2) *
          (α ^ 2 * ((1 + (sB : ℝ)) / 2) * (1 - (1 + (sB : ℝ)) / 2 + β ^ 2)) := by ring
  rw [hrad, hy_sub]

private lemma convex_sqrt_lt {s u v C M : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : C + 2 * Real.sqrt u < M) (h2 : C + 2 * Real.sqrt v < M) :
    C + 2 * Real.sqrt (s * u + (1 - s) * v) < M := by
  have hrad_le : s * u + (1 - s) * v ≤ max u v := by
    nlinarith [le_max_left u v, le_max_right u v]
  have hsqrt_le : Real.sqrt (s * u + (1 - s) * v) ≤ max (Real.sqrt u) (Real.sqrt v) := by
    refine le_trans (Real.sqrt_le_sqrt hrad_le) ?_
    rcases le_total u v with huv | huv
    · rw [max_eq_right huv]; exact le_max_right _ _
    · rw [max_eq_left huv]; exact le_max_left _ _
  rcases le_total (Real.sqrt u) (Real.sqrt v) with huv | huv
  · rw [max_eq_right huv] at hsqrt_le; linarith
  · rw [max_eq_left huv] at hsqrt_le; linarith

private lemma local_alpha_branch2_lt {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hx0 : 0 ≤ x)
    (hx1 : x < 1) (hLa : 1 < α * β) :
    (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 +
      2 * Real.sqrt ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)) < (α + β) ^ 2 := by
  have hyβ : 0 ≤ 1 - x ^ 2 + β ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - x ^ 2 + β ^ 2) ^ 2 = 1 - x ^ 2 + β ^ 2 := Real.sq_sqrt hyβ
  have hv_eq : Real.sqrt ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)) =
      α * x * Real.sqrt (1 - x ^ 2 + β ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hα hx0)]
  have hlhs : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 +
      2 * Real.sqrt ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)) =
      (α * x + Real.sqrt (1 - x ^ 2 + β ^ 2)) ^ 2 := by
    rw [hv_eq]; linear_combination -hsq
  have hfac : (α * (1 - x) + β) ^ 2 - (1 - x ^ 2 + β ^ 2) =
      (1 - x) * (α ^ 2 * (1 - x) + 2 * α * β - (1 + x)) := by ring
  have hdiff_pos : 0 < (α * (1 - x) + β) ^ 2 - (1 - x ^ 2 + β ^ 2) := by
    rw [hfac]; exact mul_pos (by linarith) (by nlinarith [sq_nonneg α])
  have hroot_lt : Real.sqrt (1 - x ^ 2 + β ^ 2) < α * (1 - x) + β := by
    rw [Real.sqrt_lt' (by nlinarith)]; linarith
  rw [hlhs]
  have hsum_lt : α * x + Real.sqrt (1 - x ^ 2 + β ^ 2) < α + β := by linarith
  have hsum_nn : 0 ≤ α * x + Real.sqrt (1 - x ^ 2 + β ^ 2) :=
    add_nonneg (mul_nonneg hα hx0) (Real.sqrt_nonneg _)
  nlinarith

/-- **Maximising locus in the first classical region (`Quantum-state.tex`, lines 198–202)**:
when `α² < 2β / (1 + β²)`, the maximising set consists solely of the two corner points
`{(-1, -1), (1, -1)}`. -/
theorem tiltedCHSH_maximisingSet_local_one (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : α ^ 2 < 2 * β / (1 + β ^ 2)) :
    maximisingSet
        (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (tiltedCHSHContinuous α β)) =
      {(⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩), (⟨1, by norm_num⟩, ⟨-1, by norm_num⟩)} := by
  have hmul : α ^ 2 * (1 + β ^ 2) < 2 * β := (lt_div_iff₀ (by positivity)).mp hL1
  have hβ_pos : 0 < β := by nlinarith [sq_nonneg α, sq_nonneg β]
  have hα_sq_lt : α ^ 2 < 1 := by nlinarith [sq_nonneg (1 - β), sq_nonneg α]
  have hQ_lt : (1 + α ^ 2) * (1 + β ^ 2) < (1 + β) ^ 2 := by nlinarith
  have hLa_lt : (α + β) ^ 2 < (1 + β) ^ 2 := by nlinarith [show α < 1 by nlinarith]
  have hsup : ‖tiltedCHSHContinuous α β‖ ^ 2 = 4 * (1 + β) ^ 2 := by
    rw [tiltedCHSH_global_sup_norm_sq α β hα hβ]
    split_ifs
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by linarith)
  ext ⟨sA, sB⟩
  rw [mem_maximisingSet_iff]
  change ‖tiltedCHSHFiber α β sA sB‖ =
      ‖ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (tiltedCHSHContinuous α β)‖ ↔ _
  rw [norm_liftZeroAtInfty_eq_self, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsup]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Subtype.ext_iff]
  refine ⟨fun hmax ↦ ?_, fun hmem ↦ ?_⟩
  · rw [fiber_norm_sq_convex] at hmax
    set x : ℝ := Real.sqrt ((1 + (sB : ℝ)) / 2)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = (1 + (sB : ℝ)) / 2 := Real.sq_sqrt (by linarith [sB.2.1])
    have hx1 : x ^ 2 ≤ 1 := by linarith [sB.2.2]
    have hsA1 : (sA : ℝ) ^ 2 ≤ 1 := by nlinarith [sA.2.1, sA.2.2]
    set A : ℝ := (α * x) ^ 2 + (1 - x ^ 2)
    set u : ℝ := β ^ 2 * A
    set v : ℝ := (α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)
    have hx0 : x = 0 := by
      by_contra hx_ne
      have hx_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
      have hA_lt : A < 1 := by dsimp [A]; nlinarith
      have hsqrtA_lt : Real.sqrt A < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
      have hb1 : A + β ^ 2 + 2 * Real.sqrt u < (1 + β) ^ 2 := by
        have hu_eq : Real.sqrt u = β * Real.sqrt A := by
          dsimp [u]; rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
        rw [hu_eq]; nlinarith
      have hb2 : A + β ^ 2 + 2 * Real.sqrt v < (1 + β) ^ 2 := by
        have hsq := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 + β ^ 2 by nlinarith)
        have hv_eq : Real.sqrt v = α * x * Real.sqrt (1 - x ^ 2 + β ^ 2) := by
          dsimp [v]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hα hx_nn)]
        have hid : A + β ^ 2 + 2 * Real.sqrt v =
            (1 + α ^ 2) * (1 + β ^ 2) - (α * Real.sqrt (1 - x ^ 2 + β ^ 2) - x) ^ 2 := by
          rw [hv_eq]; dsimp [A]; linear_combination α ^ 2 * hsq
        nlinarith [sq_nonneg (α * Real.sqrt (1 - x ^ 2 + β ^ 2) - x)]
      linarith [convex_sqrt_lt (sq_nonneg (sA : ℝ)) hsA1 hb1 hb2]
    have hsB_eq : (sB : ℝ) = -1 := by
      have : x ^ 2 = 0 := by rw [hx0]; norm_num
      linarith
    have hrad0 : (sA : ℝ) ^ 2 * u + (1 - (sA : ℝ) ^ 2) * v = (β * |(sA : ℝ)|) ^ 2 := by
      dsimp [u, v, A]; rw [hx0]; simp [mul_pow, sq_abs]; ring
    have hA0 : A = 1 := by dsimp [A]; rw [hx0]; ring
    rw [hA0, hrad0, Real.sqrt_sq (mul_nonneg hβ (abs_nonneg _))] at hmax
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (by nlinarith : |(sA : ℝ)| = 1) with h1 | h2
    · exact Or.inr ⟨h1, hsB_eq⟩
    · exact Or.inl ⟨h2, hsB_eq⟩
  · rcases hmem with ⟨hsA, hsB⟩ | ⟨hsA, hsB⟩ <;>
    · have hsB' : sB = ⟨-1, by norm_num⟩ := Subtype.ext hsB
      rw [hsB']; exact tiltedCHSH_localValue_one α β hβ sA (by rw [hsA]; norm_num)

/-- **Maximising locus in the second classical region (`Quantum-state.tex`, lines 202–206)**:
when `1 < α` and `1 < αβ`, the maximising set is the entire top edge `{p | (p.2 : ℝ) = 1}`. -/
theorem tiltedCHSH_maximisingSet_local_alpha (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hα1 : 1 < α) (hLa : 1 < α * β) :
    maximisingSet
        (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (tiltedCHSHContinuous α β)) =
      {p | (p.2 : ℝ) = 1} := by
  have hab_gt : ¬ |α * β| ≤ 1 := by rw [abs_of_nonneg (mul_nonneg hα hβ)]; linarith
  have hβ_pos : 0 < β := by nlinarith
  have hsup : ‖tiltedCHSHContinuous α β‖ ^ 2 = 4 * (α + β) ^ 2 := by
    rw [tiltedCHSH_global_sup_norm_sq α β hα hβ,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hab_gt), max_eq_right (by nlinarith)]
  ext ⟨sA, sB⟩
  rw [mem_maximisingSet_iff]
  change ‖tiltedCHSHFiber α β sA sB‖ =
      ‖ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (tiltedCHSHContinuous α β)‖ ↔
    (sB : ℝ) = 1
  rw [norm_liftZeroAtInfty_eq_self, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsup]
  refine ⟨fun hmax ↦ ?_, fun hsB ↦ ?_⟩
  · by_contra hsB_ne
    have hsB_lt : (sB : ℝ) < 1 := lt_of_le_of_ne sB.2.2 hsB_ne
    rw [fiber_norm_sq_convex] at hmax
    set x : ℝ := Real.sqrt ((1 + (sB : ℝ)) / 2)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = (1 + (sB : ℝ)) / 2 := Real.sq_sqrt (by linarith [sB.2.1])
    have hx_lt : x < 1 := by nlinarith [show x ^ 2 < 1 by linarith]
    have hsA1 : (sA : ℝ) ^ 2 ≤ 1 := by nlinarith [sA.2.1, sA.2.2]
    set A : ℝ := (α * x) ^ 2 + (1 - x ^ 2)
    have hA_lt : A < α ^ 2 := by dsimp [A]; nlinarith [show 1 < α ^ 2 by nlinarith]
    have hb1 : A + β ^ 2 + 2 * Real.sqrt (β ^ 2 * A) < (α + β) ^ 2 := by
      have hu_eq : Real.sqrt (β ^ 2 * A) = β * Real.sqrt A := by
        rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
      have hsqrtA_lt : Real.sqrt A < α := by rw [Real.sqrt_lt' (by linarith)]; exact hA_lt
      rw [hu_eq]; nlinarith
    have hb2 : A + β ^ 2 + 2 * Real.sqrt ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)) < (α + β) ^ 2 :=
      local_alpha_branch2_lt hα hβ_pos hx_nn hx_lt hLa
    linarith [convex_sqrt_lt (sq_nonneg (sA : ℝ)) hsA1 hb1 hb2]
  · have hsB' : sB = ⟨1, by norm_num⟩ := Subtype.ext hsB
    rw [hsB']; exact tiltedCHSH_localValue_alpha α β hα hβ sA

/-! ### Section 3: Hahn–Banach State Extension and End-to-End Uniqueness -/

private lemma twoPlayerTmul_one_one_mul (x : TwoPlayerCStarAlgebra) :
    twoPlayerTmul 1 1 * x = x := by
  apply twoPlayerEmbedding_injective
  ext p : 1
  rw [map_mul, ContinuousMap.mul_apply, twoPlayerTmul_one_one, twoPlayerEmbedding_one, one_mul]

private lemma norm_twoPlayerTmul_one_one : ‖(twoPlayerTmul 1 1 : TwoPlayerCStarAlgebra)‖ = 1 := by
  have : Nonempty (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :=
    ⟨(⟨0, by norm_num⟩, ⟨0, by norm_num⟩)⟩
  rw [← norm_twoPlayerEmbedding, ContinuousMap.norm_eq_iSup_norm]
  simp only [twoPlayerTmul_one_one, twoPlayerEmbedding_one, norm_one]; exact ciSup_const

private lemma state_twoPlayerTmul_one_one_eq_one {ω : WeakDual ℂ TwoPlayerCStarAlgebra}
    (hω : ω ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra) : ω (twoPlayerTmul 1 1) = 1 := by
  let e : TwoPlayerCStarAlgebra := twoPlayerTmul 1 1
  have hprod : star e * e = e := by
    dsimp only [e]; rw [star_twoPlayerTmul, star_one, twoPlayerTmul_mul_tmul, one_mul]
  have hωe_nonneg : 0 ≤ ω e :=
    TauCeti.map_nonneg_of_mem_stateSpace hω (by rw [← hprod]; exact star_mul_self_nonneg e)
  have hωe_le_one : (ω e).re ≤ 1 := (Complex.re_le_norm (ω e)).trans
    (norm_twoPlayerTmul_one_one ▸ TauCeti.norm_apply_le_of_mem_stateSpace hω e)
  let ψ := TauCeti.StarPositiveFunctional.ofPositiveLinearMap
    (.mk₀ (WeakDual.toStrongDual ω : TwoPlayerCStarAlgebra →ₗ[ℂ] ℂ)
      fun _ ↦ TauCeti.map_nonneg_of_mem_stateSpace hω)
  have hop_le : ‖WeakDual.toStrongDual ω‖ ≤ Real.sqrt (ω e).re := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (ψ.toPreGNS e) (ψ.toPreGNS x)
    rw [ψ.inner_toPreGNS, show star e = e by dsimp only [e]; rw [star_twoPlayerTmul, star_one],
      twoPlayerTmul_one_one_mul, TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply] at hcs
    change ‖ω x‖ ≤ ‖ψ.toPreGNS e‖ * ‖ψ.toPreGNS x‖ at hcs
    have he_norm : ‖ψ.toPreGNS e‖ ^ 2 = (ω e).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ψ.inner_toPreGNS, hprod,
        TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply]; rfl
    have hx_norm : ‖ψ.toPreGNS x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ψ.inner_toPreGNS,
        TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply, sq,
        ← CStarRing.norm_star_mul_self]
      exact (Complex.re_le_norm _).trans (TauCeti.norm_apply_le_of_mem_stateSpace hω _)
    have hcs_sq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, he_norm] at hcs_sq
    have hgoal_sq : ‖ω x‖ ^ 2 ≤ (Real.sqrt (ω e).re * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hωe_nonneg.1]
      nlinarith [hωe_nonneg.1, sq_nonneg ‖ψ.toPreGNS x‖]
    change ‖ω x‖ ≤ Real.sqrt (ω e).re * ‖x‖
    nlinarith [norm_nonneg (ω x), mul_nonneg (Real.sqrt_nonneg (ω e).re) (norm_nonneg x)]
  rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hω] at hop_le
  exact Complex.ext (le_antisymm hωe_le_one (by
    have hsq := pow_le_pow_left₀ zero_le_one hop_le 2
    rw [one_pow, Real.sq_sqrt hωe_nonneg.1] at hsq; exact hsq)) hωe_nonneg.2.symm

/-- **Hahn–Banach state extension (`Quantum-state.tex`, lines 20–28)**: every state `φ` on
`TwoPlayerCStarAlgebra` extends along `twoPlayerEmbedding` to a state `Φ` on
`TwoPlayerFiberSpace`. -/
theorem exists_state_extension_twoPlayer {φ : WeakDual ℂ TwoPlayerCStarAlgebra}
    (hφ : φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra) :
    ∃ Φ ∈ TauCeti.stateSpace TwoPlayerFiberSpace,
      ∀ x : TwoPlayerCStarAlgebra, Φ (twoPlayerEmbedding x) = φ x := by
  let embLI : TwoPlayerCStarAlgebra →ₗᵢ[ℂ] TwoPlayerFiberSpace :=
    { toFun := twoPlayerEmbedding
      map_add' := map_add twoPlayerEmbedding
      map_smul' := map_smul twoPlayerEmbedding
      norm_map' := norm_twoPlayerEmbedding }
  obtain ⟨g, hg_comp, hg_norm⟩ :=
    LinearIsometry.exists_extension_norm_eq embLI (WeakDual.toStrongDual φ)
  have h1_emb : twoPlayerEmbedding (twoPlayerTmul 1 1) = (1 : TwoPlayerFiberSpace) := by
    ext p : 1; rw [twoPlayerTmul_one_one, twoPlayerEmbedding_one, ContinuousMap.one_apply]
  have hg_apply : ∀ x : TwoPlayerCStarAlgebra, g (twoPlayerEmbedding x) = φ x := fun x ↦
    DFunLike.congr_fun hg_comp x
  refine ⟨StrongDual.toWeakDual g, ?_, hg_apply⟩
  rw [TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one]
  refine ⟨?_, ?_⟩
  · change ‖g‖ = 1; rw [hg_norm, TauCeti.norm_toStrongDual_of_mem_stateSpace hφ]
  · change g 1 = 1; rw [← h1_emb, hg_apply, state_twoPlayerTmul_one_one_eq_one hφ]

/-- Canonical optimal state on `TwoPlayerCStarAlgebra` induced by pulling back
`optimalVectorState α β` through point evaluation at `(0, s_B*(α, β))` and `twoPlayerEmbedding`. -/
def optimalTwoPlayerState (α β : ℝ) (hab : |α * β| ≤ 1) : WeakDual ℂ TwoPlayerCStarAlgebra :=
  TauCeti.pullbackFunctional TwoPlayerCStarAlgebra
    ((fiberEvalStarAlgHom (⟨0, by norm_num⟩,
      ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩)).toNonUnitalStarAlgHom.comp
      twoPlayerEmbedding)
    (optimalVectorState α β)

/-- Pointwise evaluation formula for `optimalTwoPlayerState`. -/
@[simp]
theorem optimalTwoPlayerState_apply (α β : ℝ) (hab : |α * β| ≤ 1) (x : TwoPlayerCStarAlgebra) :
    optimalTwoPlayerState α β hab x =
      optimalVectorState α β (twoPlayerEmbedding x (⟨0, by norm_num⟩,
        ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩)) :=
  TauCeti.pullbackFunctional_apply _ _ _

/-- `optimalTwoPlayerState α β hab` belongs to `TauCeti.stateSpace TwoPlayerCStarAlgebra`. -/
theorem optimalTwoPlayerState_mem_stateSpace (α β : ℝ) (hab : |α * β| ≤ 1) :
    optimalTwoPlayerState α β hab ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra := by
  let p₀ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
    (⟨0, by norm_num⟩, ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩)
  let f : TwoPlayerCStarAlgebra →⋆ₙₐ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (fiberEvalStarAlgHom p₀).toNonUnitalStarAlgHom.comp twoPlayerEmbedding
  have hvec := optimalVectorState_mem_stateSpace α β hab
  rw [TauCeti.mem_stateSpace_iff]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [optimalTwoPlayerState_apply]
    change 0 ≤ optimalVectorState α β (f (star b * b))
    rw [map_mul, map_star]
    exact TauCeti.map_nonneg_of_mem_stateSpace hvec (star_mul_self_nonneg (f b))
  · refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      change ‖optimalTwoPlayerState α β hab x‖ ≤ ‖x‖
      rw [optimalTwoPlayerState_apply]
      exact (TauCeti.norm_apply_le_of_mem_stateSpace hvec _).trans
        ((ContinuousMap.norm_coe_le_norm (twoPlayerEmbedding x) p₀).trans
          (norm_twoPlayerEmbedding x).le)
    · have he : optimalTwoPlayerState α β hab (twoPlayerTmul 1 1) = 1 := by
        rw [optimalTwoPlayerState_apply, twoPlayerTmul_one_one, twoPlayerEmbedding_one]
        exact TauCeti.map_one_of_mem_stateSpace hvec
      have hle := (WeakDual.toStrongDual (optimalTwoPlayerState α β hab)).le_opNorm
        (twoPlayerTmul 1 1)
      change ‖optimalTwoPlayerState α β hab (twoPlayerTmul 1 1)‖ ≤ _ at hle
      rw [he, norm_one, norm_twoPlayerTmul_one_one, mul_one] at hle; exact hle

/-- `optimalTwoPlayerState` attains the operator norm of `tiltedCHSH α β` in the strict
quantum region. -/
theorem optimalTwoPlayerState_tiltedCHSH (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1) :
    optimalTwoPlayerState α β
        (by rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ])
        (tiltedCHSH α β) =
      ((‖tiltedCHSH α β‖ : ℝ) : ℂ) := by
  have hab := abs_mul_le_one_of_quantum hα hβ hLa
  rw [optimalTwoPlayerState_apply, twoPlayerEmbedding_tiltedCHSH, tiltedCHSHContinuous_apply,
    optimalVectorState_tiltedCHSHFiber α β hα hab, tiltedCHSH_norm_quantum α β hα hβ hL1 hLa]

/-- **End-to-End Uniqueness Theorem on `TwoPlayerCStarAlgebra` (`Quantum-state.tex:217–290` &
`Introduction.tex:192–223`)**: in the strict quantum region, `optimalTwoPlayerState α β` is the
unique state on `TwoPlayerCStarAlgebra` attaining `φ (tiltedCHSH α β) = ‖tiltedCHSH α β‖`. -/
theorem tiltedCHSH_unique_optimal_twoPlayerState (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1)
    {φ : WeakDual ℂ TwoPlayerCStarAlgebra}
    (hφ : φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra)
    (hval : φ (tiltedCHSH α β) = ((‖tiltedCHSH α β‖ : ℝ) : ℂ)) :
    φ = optimalTwoPlayerState α β
      (by rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ]) := by
  have hab := abs_mul_le_one_of_quantum hα hβ hLa
  let p₀ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
    (⟨0, by norm_num⟩, ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩)
  obtain ⟨Φ, hΦ, hΦ_ext⟩ := exists_state_extension_twoPlayer hφ
  have hΦ_val : Φ (tiltedCHSHContinuous α β) = ((‖tiltedCHSHContinuous α β‖ : ℝ) : ℂ) := by
    conv_lhs => rw [← twoPlayerEmbedding_tiltedCHSH]
    rw [hΦ_ext, hval, norm_tiltedCHSH_eq]
  have hΦ_max : ‖Φ (tiltedCHSHContinuous α β)‖ = ‖tiltedCHSHContinuous α β‖ := by
    rw [hΦ_val, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  obtain ⟨ψ, ⟨hψ, hψ_pull⟩, _⟩ :=
    tiltedCHSH_continuous_state_factors_through_optimalFiber α β hα hβ hL1 hLa hΦ hΦ_max
  have hψ_val : ψ (tiltedCHSHFiber α β p₀.1 p₀.2) =
      ((2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) := by
    have h1 := DFunLike.congr_fun hψ_pull (tiltedCHSHContinuous α β)
    rw [TauCeti.pullbackFunctional_apply, fiberEvalStarAlgHom_apply, tiltedCHSHContinuous_apply]
      at h1
    rw [h1, hΦ_val, norm_tiltedCHSHContinuous_quantum α β hα hβ hL1 hLa]
  have hψ_eq : ψ = optimalVectorState α β :=
    tiltedCHSH_unique_optimal_state α β hα hβ hL1 hLa hψ hψ_val
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [← hΦ_ext x, ← hψ_pull, TauCeti.pullbackFunctional_apply, fiberEvalStarAlgHom_apply, hψ_eq,
    optimalTwoPlayerState_apply]

/-- **Full 4 × 4 correlation table on `TwoPlayerCStarAlgebra` (`Quantum-state.tex:250–257` &
`Introduction.tex:207–215`)**: holds for EVERY optimal state `φ` in the strict quantum region. -/
theorem tiltedCHSH_twoPlayer_moment_table (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1)
    {φ : WeakDual ℂ TwoPlayerCStarAlgebra}
    (hφ : φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra)
    (hval : φ (tiltedCHSH α β) = ((‖tiltedCHSH α β‖ : ℝ) : ℂ)) :
    let a := schmidtA α β; let d := schmidtD α β
    let wp := wPlusNorm α β; let wm := wMinusNorm α β
    (φ (twoPlayerTmul 1 1) = ((a ^ 2 + d ^ 2 : ℝ) : ℂ) ∧
      φ ((2 : ℂ) • gameGenUB) = (((a ^ 2 - d ^ 2) * wp : ℝ) : ℂ) ∧
      φ ((2 : ℂ) • gameGenVB) = (((a ^ 2 - d ^ 2) * wp : ℝ) : ℂ) ∧
      φ ((4 : ℂ) • (gameGenUB * gameGenVB)) = (((a ^ 2 + d ^ 2) * (wp ^ 2 - wm ^ 2) : ℝ) : ℂ)) ∧
    (φ gameGenUA = ((a ^ 2 - d ^ 2 : ℝ) : ℂ) ∧
      φ (gameGenUA * ((2 : ℂ) • gameGenUB)) = (((a ^ 2 + d ^ 2) * wp : ℝ) : ℂ) ∧
      φ (gameGenUA * ((2 : ℂ) • gameGenVB)) = (((a ^ 2 + d ^ 2) * wp : ℝ) : ℂ) ∧
      φ (gameGenUA * ((4 : ℂ) • (gameGenUB * gameGenVB))) =
        (((a ^ 2 - d ^ 2) * (wp ^ 2 - wm ^ 2) : ℝ) : ℂ)) ∧
    (φ gameGenVA = 0 ∧
      φ (gameGenVA * ((2 : ℂ) • gameGenUB)) = ((2 * a * d * wm : ℝ) : ℂ) ∧
      φ (gameGenVA * ((2 : ℂ) • gameGenVB)) = ((-2 * a * d * wm : ℝ) : ℂ) ∧
      φ (gameGenVA * ((4 : ℂ) • (gameGenUB * gameGenVB))) = 0) ∧
    (φ (gameGenUA * gameGenVA) = 0 ∧
      φ ((gameGenUA * gameGenVA) * ((2 : ℂ) • gameGenUB)) = 0 ∧
      φ ((gameGenUA * gameGenVA) * ((2 : ℂ) • gameGenVB)) = 0 ∧
      φ ((gameGenUA * gameGenVA) * ((4 : ℂ) • (gameGenUB * gameGenVB))) =
        ((-4 * a * d * wp * wm : ℝ) : ℂ)) := by
  have hab := abs_mul_le_one_of_quantum hα hβ hLa
  have hk_smul : ∀ (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ), c • (A ⊗ₖ B) = A ⊗ₖ (c • B) := by
    intro c A B; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_left_comm]
  dsimp only
  rw [tiltedCHSH_unique_optimal_twoPlayerState α β hα hβ hL1 hLa hφ hval]
  simp only [optimalTwoPlayerState_apply]
  simp only [map_smul twoPlayerEmbedding, map_mul twoPlayerEmbedding, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, twoPlayerTmul_one_one, twoPlayerEmbedding_one,
    twoPlayerEmbedding_gameGenUA, twoPlayerEmbedding_gameGenVA, twoPlayerEmbedding_gameGenUB,
    twoPlayerEmbedding_gameGenVB, mul_smul_comm, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    hk_smul, ← Matrix.one_kronecker_one]
  exact tiltedCHSH_moment_table α β hα hab

/-- **Higher-order moment on `TwoPlayerCStarAlgebra` (`Quantum-state.tex`, line 444)**:
for every optimal state `φ` in the strict quantum region,
`φ(v_A (u_B v_B u_B)) = a d |w_-| (1 + 2 s_B*(α, β))`. -/
theorem tiltedCHSH_twoPlayer_higher_moment_v_uvu (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1)
    {φ : WeakDual ℂ TwoPlayerCStarAlgebra}
    (hφ : φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra)
    (hval : φ (tiltedCHSH α β) = ((‖tiltedCHSH α β‖ : ℝ) : ℂ)) :
    φ (gameGenVA * (gameGenUB * gameGenVB * gameGenUB)) =
      ((schmidtA α β * schmidtD α β * wMinusNorm α β * (1 + 2 * optimalSBob α β) : ℝ) : ℂ) := by
  have hab := abs_mul_le_one_of_quantum hα hβ hLa
  rw [tiltedCHSH_unique_optimal_twoPlayerState α β hα hβ hL1 hLa hφ hval,
    optimalTwoPlayerState_apply]
  have hemb : ∀ p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      twoPlayerEmbedding (gameGenVA * (gameGenUB * gameGenVB * gameGenUB)) p =
        (pauliV p.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauliU p.2 * pauliV p.2 * pauliU p.2)) := fun p ↦ by
    simp only [map_mul, ContinuousMap.mul_apply, twoPlayerEmbedding_gameGenVA,
      twoPlayerEmbedding_gameGenUB, twoPlayerEmbedding_gameGenVB, ← Matrix.mul_kronecker_mul,
      one_mul, mul_one]; rfl
  rw [hemb]; exact tiltedCHSH_higher_moment_v_uvu α β hα hab

/-- **Anticommutator GNS obstruction on `TwoPlayerCStarAlgebra` (`Quantum-state.tex:187–204`)**:
any optimal state in the strict quantum region annihilates `aA* aA` and `aB* aB`, where
`aA = {u_A, v_A}` and `aB = {u_B, v_B} - 2 s_B*(α, β) · 1`. -/
theorem tiltedCHSH_twoPlayer_anticomm_obstruction (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1)
    {φ : WeakDual ℂ TwoPlayerCStarAlgebra}
    (hφ : φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra)
    (hval : φ (tiltedCHSH α β) = ((‖tiltedCHSH α β‖ : ℝ) : ℂ)) :
    let aA : TwoPlayerCStarAlgebra := gameGenUA * gameGenVA + gameGenVA * gameGenUA
    let aB : TwoPlayerCStarAlgebra := gameGenUB * gameGenVB + gameGenVB * gameGenUB -
      ((2 * optimalSBob α β : ℝ) : ℂ) • twoPlayerTmul 1 1
    φ (star aA * aA) = 0 ∧ φ (star aB * aB) = 0 := by
  have hab := abs_mul_le_one_of_quantum hα hβ hLa
  let p₀ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
    (⟨0, by norm_num⟩, ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩)
  dsimp only
  rw [tiltedCHSH_unique_optimal_twoPlayerState α β hα hβ hL1 hLa hφ hval]
  refine ⟨?_, ?_⟩
  · rw [optimalTwoPlayerState_apply]
    have haA : twoPlayerEmbedding (gameGenUA * gameGenVA + gameGenVA * gameGenUA) p₀ = 0 := by
      rw [map_add, ContinuousMap.add_apply, map_mul, map_mul, ContinuousMap.mul_apply,
        ContinuousMap.mul_apply, fiber_anticomm_left p₀]
      simp [p₀]
    change optimalVectorState α β (twoPlayerEmbedding _ p₀) = 0
    rw [map_mul, map_star, ContinuousMap.mul_apply, ContinuousMap.star_apply, haA, mul_zero,
      map_zero]
  · rw [optimalTwoPlayerState_apply]
    have haB : twoPlayerEmbedding (gameGenUB * gameGenVB + gameGenVB * gameGenUB -
        ((2 * optimalSBob α β : ℝ) : ℂ) • twoPlayerTmul 1 1) p₀ = 0 := by
      rw [map_sub, map_add, map_mul, map_mul, map_smul, ContinuousMap.sub_apply,
        ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
        ContinuousMap.smul_apply, fiber_anticomm_right p₀, twoPlayerTmul_one_one,
        twoPlayerEmbedding_one]
      simp [p₀]
    change optimalVectorState α β (twoPlayerEmbedding _ p₀) = 0
    rw [map_mul, map_star, ContinuousMap.mul_apply, ContinuousMap.star_apply, haB, mul_zero,
      map_zero]

/-! ### Section 4: Explicit Schmidt Decomposition, Finite Word Span, Errata & Non-Vacuity -/

/-- **Explicit Schmidt decomposition (`Quantum-state.tex`, lines 263–268)**:
`optimalVector α β = a · (φ₁ ⊗ ψ₁) + d · (φ₂ ⊗ ψ₂)` where `(φ₁, φ₂)` is an orthonormal eigenbasis
of `pauliU 0` (eigenvalues `+1, -1`) and `(ψ₁, ψ₂)` is an orthonormal eigenbasis of
`|w_+|⁻¹ w_+(s_B*)` (eigenvalues `+1, -1`). -/
theorem optimalVector_schmidt_decomp (α β : ℝ) (hα : 0 < α) (hab : |α * β| ≤ 1) :
    ∃ (φ₁ φ₂ ψ₁ ψ₂ : Fin 2 → ℂ),
      star φ₁ ⬝ᵥ φ₁ = 1 ∧ star φ₂ ⬝ᵥ φ₂ = 1 ∧ star φ₁ ⬝ᵥ φ₂ = 0 ∧
      pauliU ⟨0, by norm_num⟩ *ᵥ φ₁ = φ₁ ∧ pauliU ⟨0, by norm_num⟩ *ᵥ φ₂ = -φ₂ ∧
      star ψ₁ ⬝ᵥ ψ₁ = 1 ∧ star ψ₂ ⬝ᵥ ψ₂ = 1 ∧ star ψ₁ ⬝ᵥ ψ₂ = 0 ∧
      (((wPlusNorm α β : ℂ)⁻¹) •
          wPlus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩) *ᵥ ψ₁ = ψ₁ ∧
      (((wPlusNorm α β : ℂ)⁻¹) •
          wPlus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩) *ᵥ ψ₂ = -ψ₂ ∧
      ∀ i j : Fin 2, optimalVector α β (i, j) =
        (schmidtA α β : ℂ) * φ₁ i * ψ₁ j + (schmidtD α β : ℂ) * φ₂ i * ψ₂ j := by
  let φ₁ : Fin 2 → ℂ := ![1, 0]; let φ₂ : Fin 2 → ℂ := ![0, 1]
  let ψ₁ : Fin 2 → ℂ := ![(bobCos α β : ℂ), (bobSin α β : ℂ)]
  let ψ₂ : Fin 2 → ℂ := ![(bobSin α β : ℂ), -(bobCos α β : ℂ)]
  have hs := (valid_sBob_range_iff α β).mpr hab
  have hwp_pos : 0 < wPlusNorm α β := wPlusNorm_pos hα
  have hx2 : 2 * bobX α β ^ 2 = 1 + optimalSBob α β := bobX_sq_eq hab
  have hy2 : 2 * bobY α β ^ 2 = 1 - optimalSBob α β := bobY_sq_eq hab
  have hx_eq : 2 * bobX α β = wPlusNorm α β := by linarith [bobX_eq_half_wPlusNorm hα.le hab]
  have hxy2 : bobX α β ^ 2 + bobY α β ^ 2 = 1 := bobX_sq_add_bobY_sq hab
  have h2xy : 2 * bobX α β * bobY α β = Real.sqrt (1 - optimalSBob α β ^ 2) := two_bobX_bobY hab
  have hbx_nn : 0 ≤ bobX α β := bobX_nonneg α β
  have hbx_le : bobX α β ≤ 1 := by nlinarith [hbx_nn, sq_nonneg (bobY α β)]
  have hcs_add : bobCos α β ^ 2 + bobSin α β ^ 2 = 1 := bobCos_sq_add_sin_sq hab
  have hcs_sub : bobCos α β ^ 2 - bobSin α β ^ 2 = bobX α β := bobCos_sq_sub_sin_sq hab
  have h2cs : 2 * bobCos α β * bobSin α β = bobY α β := two_bobCos_bobSin hab
  have hw_eq : ((wPlusNorm α β : ℂ)⁻¹) •
      wPlus ⟨optimalSBob α β, hs⟩ = TauCeti.pauli ![bobY α β, 0, bobX α β] := by
    rw [wPlus_optimal_eq_pauli hα.le hab, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hwp_pos.ne'), one_smul]
  refine ⟨φ₁, φ₂, ψ₁, ψ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [φ₁, dotProduct, Fin.sum_univ_two]
  · simp [φ₂, dotProduct, Fin.sum_univ_two]
  · simp [φ₁, φ₂, dotProduct, Fin.sum_univ_two]
  · rw [pauliU_eq]; ext i; fin_cases i <;>
      simp [φ₁, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [pauliU_eq]; ext i; fin_cases i <;>
      simp [φ₂, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [ψ₁, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal]
    exact_mod_cast (by linear_combination hcs_add : bobCos α β * bobCos α β +
      bobSin α β * bobSin α β = 1)
  · simp only [ψ₂, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, Complex.conj_ofReal]
    exact_mod_cast (by linear_combination hcs_add : bobSin α β * bobSin α β +
      -bobCos α β * -bobCos α β = 1)
  · simp only [ψ₁, ψ₂, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal]; ring
  · rw [hw_eq]; ext i; fin_cases i <;>
      simp only [ψ₁, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;> apply Complex.ext <;> simp
    · linear_combination -bobCos α β * hcs_sub - bobSin α β * h2cs + bobCos α β * hcs_add
    · linear_combination -bobCos α β * h2cs + bobSin α β * hcs_sub + bobSin α β * hcs_add
  · rw [hw_eq]; ext i; fin_cases i <;>
      simp only [ψ₂, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply,
          Fin.isValue] <;> apply Complex.ext <;> simp
    · linear_combination -bobSin α β * hcs_sub + bobCos α β * h2cs - bobSin α β * hcs_add
    · linear_combination -bobSin α β * h2cs - bobCos α β * hcs_sub + bobCos α β * hcs_add
  · intro i j; fin_cases i <;> fin_cases j <;> simp [optimalVector_eq, φ₁, φ₂, ψ₁, ψ₂]

/-- Word-length reduction in each $M_2(\mathbb{C})$ fiber: $u(s) v(s) u(s) = 2s\,u(s) - v(s)$. -/
theorem fiber_word_reduction (s : Set.Icc (-1 : ℝ) 1) :
    pauliU s * pauliV s * pauliU s = ((2 * (s : ℝ) : ℝ) : ℂ) • pauliU s - pauliV s := by
  have huv := eq_sub_of_add_eq (pauliU_anticomm_pauliV s)
  calc pauliU s * pauliV s * pauliU s
      = (((2 * (s : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliV s * pauliU s) *
          pauliU s := by rw [huv]
    _ = ((2 * (s : ℝ) : ℝ) : ℂ) • pauliU s - pauliV s := by
          rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc, pauliU_sq s, mul_one]

/-- Finite word span on $M_2(\mathbb{C})$: for $s \in (-1, 1)$, the four words
`{1, u(s), v(s), u(s) v(s)}` span all of `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem fiber_word_span_eq_top {s : Set.Icc (-1 : ℝ) 1} (hs : (s : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) :
    Submodule.span ℂ
      ({1, pauliU s, pauliV s, pauliU s * pauliV s} : Set (Matrix (Fin 2) (Fin 2) ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  let r : ℝ := Real.sqrt (1 - (s : ℝ) ^ 2)
  have hr_ne : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])).ne'
  let c1 : ℂ := (M 0 0 + M 1 1) / 2 - ((s : ℝ) : ℂ) * (M 0 1 - M 1 0) / (2 * (r : ℂ))
  let c2 : ℂ := (M 0 0 - M 1 1) / 2 - ((s : ℝ) : ℂ) * (M 0 1 + M 1 0) / (2 * (r : ℂ))
  let c3 : ℂ := (M 0 1 + M 1 0) / (2 * (r : ℂ))
  let c4 : ℂ := (M 0 1 - M 1 0) / (2 * (r : ℂ))
  have hM : M = c1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c2 • pauliU s +
      c3 • pauliV s + c4 • (pauliU s * pauliV s) := by
    rw [pauliU_eq, pauliV_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [c1, c2, c3, c4, TauCeti.pauli_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two, Fin.reduceEq,
        ↓reduceIte, smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_one] <;>
      dsimp only [r] at hr_ne ⊢ <;> field_simp [hr_ne] <;> ring
  rw [hM]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **Algebra-level errata counterexample for cell `(4, 4)` (`Quantum-state.tex`, line 254)**:
at `(α, β) = (1, 0)` (in the strict quantum region), an optimal state on `TwoPlayerCStarAlgebra`
exists, and EVERY optimal state gives `-4 ≠ 4 a d |w_+| |w_-|`. -/
theorem counterexample_twoPlayer_uv_4uv :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (2 * (0 : ℝ) / (1 + 0 ^ 2) < 1 ^ 2) ∧
      ((1 : ℝ) ^ 2 * 0 ^ 2 < 1) ∧
    (∃ φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra,
      φ (tiltedCHSH 1 0) = ((‖tiltedCHSH 1 0‖ : ℝ) : ℂ)) ∧
    ∀ φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra,
      φ (tiltedCHSH 1 0) = ((‖tiltedCHSH 1 0‖ : ℝ) : ℂ) →
      φ ((gameGenUA * gameGenVA) * ((4 : ℂ) • (gameGenUB * gameGenVB))) = -4 ∧
        φ ((gameGenUA * gameGenVA) * ((4 : ℂ) • (gameGenUB * gameGenVB))) ≠
          ((4 * schmidtA 1 0 * schmidtD 1 0 * wPlusNorm 1 0 * wMinusNorm 1 0 : ℝ) : ℂ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨optimalTwoPlayerState 1 0 (by norm_num),
      optimalTwoPlayerState_mem_stateSpace 1 0 (by norm_num),
      optimalTwoPlayerState_tiltedCHSH 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · intro φ hφ hval
    have hk_smul : ∀ (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ), c • (A ⊗ₖ B) = A ⊗ₖ (c • B) := by
      intro c A B; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_left_comm]
    obtain ⟨hneg, _, hne⟩ := counterexample_table_entry_uv_4uv
    rw [tiltedCHSH_unique_optimal_twoPlayerState 1 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hφ hval, optimalTwoPlayerState_apply]
    simp only [map_smul twoPlayerEmbedding, map_mul twoPlayerEmbedding, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, twoPlayerEmbedding_gameGenUA, twoPlayerEmbedding_gameGenVA,
      twoPlayerEmbedding_gameGenUB, twoPlayerEmbedding_gameGenVB, mul_smul_comm,
      ← Matrix.mul_kronecker_mul, one_mul, mul_one, hk_smul]
    exact ⟨hneg, hne⟩

/-- **Algebra-level errata counterexample for the higher moment `v ⊗ uvu`
(`Quantum-state.tex`, line 444)**: at `(α, β) = (1, 0)`, EVERY optimal state on
`TwoPlayerCStarAlgebra` gives `√2 / 2 ≠ 2 a d |w_+| (1 + 2 s_B*)`. -/
theorem counterexample_higher_moment_v_uvu :
    ∀ φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra,
      φ (tiltedCHSH 1 0) = ((‖tiltedCHSH 1 0‖ : ℝ) : ℂ) →
      φ (gameGenVA * (gameGenUB * gameGenVB * gameGenUB)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) ∧
        φ (gameGenVA * (gameGenUB * gameGenVB * gameGenUB)) ≠
          ((2 * schmidtA 1 0 * schmidtD 1 0 * wPlusNorm 1 0 *
            (1 + 2 * optimalSBob 1 0) : ℝ) : ℂ) := by
  intro φ hφ hval
  have hmom := tiltedCHSH_twoPlayer_higher_moment_v_uvu 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hφ hval
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsB : optimalSBob 1 0 = 0 := by rw [optimalSBob_eq]; norm_num
  have had : schmidtA 1 0 * schmidtD 1 0 = 1 / 2 := by
    have h2 := two_mul_schmidtA_mul_schmidtD 1 0 (by norm_num)
    norm_num at h2; linarith
  have hwp : wPlusNorm 1 0 = Real.sqrt 2 := by
    rw [wPlusNorm_eq]; norm_num [Real.sqrt_inv]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith
  have hwm : wMinusNorm 1 0 = Real.sqrt 2 := by
    rw [wMinusNorm_eq]; norm_num [Real.sqrt_inv]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith
  have hval_eq : schmidtA 1 0 * schmidtD 1 0 * wMinusNorm 1 0 * (1 + 2 * optimalSBob 1 0) =
      Real.sqrt 2 / 2 := by rw [had, hwm, hsB]; ring
  have herr_eq : 2 * schmidtA 1 0 * schmidtD 1 0 * wPlusNorm 1 0 * (1 + 2 * optimalSBob 1 0) =
      Real.sqrt 2 := by rw [show 2 * schmidtA 1 0 * schmidtD 1 0 = 1 by linarith, hwp, hsB]; ring
  rw [hmom, hval_eq, herr_eq]
  refine ⟨rfl, fun h ↦ ?_⟩
  have hreal : Real.sqrt 2 / 2 = Real.sqrt 2 := Complex.ofReal_injective h
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Non-vacuity witness for the strict quantum region and optimal state on
`TwoPlayerCStarAlgebra`, witnessed at `(α, β) = (1, 0)`. -/
theorem quantum_region_nonempty :
    ∃ (α β : ℝ) (φ : WeakDual ℂ TwoPlayerCStarAlgebra),
      0 ≤ α ∧ 0 ≤ β ∧ 2 * β / (1 + β ^ 2) < α ^ 2 ∧ α ^ 2 * β ^ 2 < 1 ∧
      φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra ∧
      φ (tiltedCHSH α β) = ((‖tiltedCHSH α β‖ : ℝ) : ℂ) :=
  ⟨1, 0, optimalTwoPlayerState 1 0 (by norm_num), by norm_num, by norm_num, by norm_num,
    by norm_num, optimalTwoPlayerState_mem_stateSpace 1 0 (by norm_num),
    optimalTwoPlayerState_tiltedCHSH 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2302_08475
