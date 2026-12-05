module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08097.RashbaSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isospectral Bi-orthogonality, Spinor Projections, Associated States, and Kramers Analogue

This module formalizes the second half of Section 5 (Proposition 1, bi-orthogonal spinor
projection operators $\Pi_1^+, \Pi_2^+$, negative-momentum plane-wave eigenspinors
$|\phi_\pm^{\pm\gamma}\rangle\!\rangle$, and Remark 9 on Brody's associated state, lines 445–514)
together with Section 6.1 Inference 1 (`\label{inf}`, bi-orthogonal analogue of Kramers' theorem,
lines 611–623) of Arindam Chakraborty, *Bi-orthogonal spinors associated to
$\mathcal{T}$-pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
$Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry* (`arXiv:2304.08097v1`), under standard Lean axioms.

## Main declarations

- `biorthogonal_of_isospectral_adjoint`, `biorthogonal_of_isospectral_matrix`: Proposition 1,
  establishing bi-orthogonality of eigenvectors of mutually adjoint
  isospectral operators with split real eigenvalues $E_0 \pm \delta$ ($\delta \neq 0$).
- `rashbaProj1`, `rashbaProj2`, `exp_varphi_sum_ne_zero`, `rashbaProj_eq_outerProduct`,
  `rashbaProj_add_eq_one`, `rashbaProj_algebra`, `rashbaProj1_mul_rashbaProj2`,
  `rashbaSymbolPlus_spectral_decomp`: bi-orthogonal spinor projection operators $\Pi_1^+, \Pi_2^+$,
  completeness $\Pi_1^+ + \Pi_2^+ = \mathbf{1}_2$, mutual orthogonality, idempotency, and spectral
  resolution of $R^+_\gamma(\mathbf{p})$.
- `counterexample_phi_printed_signs`, `phiSpinorPlus`, `phiSpinorMinus`, `phiSpinorAdjPlus`,
  `phiSpinorAdjMinus`, `phiSpinor_eigen_and_biorthogonal`: sign repair and eigenvalue/bi-orthogonal
  properties for the $e^{-i\mathbf{p}\cdot\mathbf{x}}$ plane-wave ansatz.
- `brodyAssociatedExpectation`, `brodyAssociatedExpectation_diag`: Remark 9 expectation value in
  Brody's associated state.
- `not_comm_timeRev_rashbaSymbolPlus`, `inference1_pseudoHermitian_eigen`,
  `inference1_timeRev_psiSpinor`, `inference1_timeRev_psiWave`: Section 6.1 Inference 1.
-/

public section

open Matrix Complex
open scoped ComplexConjugate

namespace Papers.arxiv_2304_08097

/-! ### Proposition 1: Bi-orthogonality of isospectral `H` and `H†` -/

/-- Proposition 1: on any complex inner product space `E`, if `H` and `Hdag`
are mutually adjoint (`⟨u | H v⟩ = ⟨Hdag u | v⟩`) with real split eigenvalues `E₀ ± δ` (`δ ≠ 0`),
then `⟨ζ_- | ξ_+⟩ = 0` and `⟨ζ_+ | ξ_-⟩ = 0`. -/
theorem biorthogonal_of_isospectral_adjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H Hdag : E →ₗ[ℂ] E) (hadj : ∀ u v, inner ℂ u (H v) = inner ℂ (Hdag u) v)
    {E₀ δ : ℝ} (hδ : δ ≠ 0)
    {ξp ξm ζp ζm : E}
    (hξp : H ξp = ((E₀ + δ : ℝ) : ℂ) • ξp)
    (hξm : H ξm = ((E₀ - δ : ℝ) : ℂ) • ξm)
    (hζp : Hdag ζp = ((E₀ + δ : ℝ) : ℂ) • ζp)
    (hζm : Hdag ζm = ((E₀ - δ : ℝ) : ℂ) • ζm) :
    inner ℂ ζm ξp = 0 ∧ inner ℂ ζp ξm = 0 := by
  have h2δ : ((2 * δ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hδ)
  constructor
  · have h1 : inner ℂ ζm (H ξp) = ((E₀ + δ : ℝ) : ℂ) * inner ℂ ζm ξp := by
      rw [hξp, inner_smul_right]
    have h2 : inner ℂ ζm (H ξp) = ((E₀ - δ : ℝ) : ℂ) * inner ℂ ζm ξp := by
      rw [hadj, hζm, inner_smul_left, Complex.conj_ofReal]
    have hdiff : ((2 * δ : ℝ) : ℂ) * inner ℂ ζm ξp = 0 := by
      push_cast at h1 h2 ⊢; linear_combination h2 - h1
    exact (mul_eq_zero.mp hdiff).resolve_left h2δ
  · have h1 : inner ℂ ζp (H ξm) = ((E₀ - δ : ℝ) : ℂ) * inner ℂ ζp ξm := by
      rw [hξm, inner_smul_right]
    have h2 : inner ℂ ζp (H ξm) = ((E₀ + δ : ℝ) : ℂ) * inner ℂ ζp ξm := by
      rw [hadj, hζp, inner_smul_left, Complex.conj_ofReal]
    have hdiff : ((2 * δ : ℝ) : ℂ) * inner ℂ ζp ξm = 0 := by
      push_cast at h1 h2 ⊢; linear_combination h1 - h2
    exact (mul_eq_zero.mp hdiff).resolve_left h2δ

/-- Matrix specialization of Proposition 1 on `EuclideanSpace ℂ (Fin 2)`. -/
theorem biorthogonal_of_isospectral_matrix (H : Matrix (Fin 2) (Fin 2) ℂ)
    {E₀ δ : ℝ} (hδ : δ ≠ 0)
    {ξp ξm ζp ζm : EuclideanSpace ℂ (Fin 2)}
    (hξp : applyMat H ξp = ((E₀ + δ : ℝ) : ℂ) • ξp)
    (hξm : applyMat H ξm = ((E₀ - δ : ℝ) : ℂ) • ξm)
    (hζp : applyMat Hᴴ ζp = ((E₀ + δ : ℝ) : ℂ) • ζp)
    (hζm : applyMat Hᴴ ζm = ((E₀ - δ : ℝ) : ℂ) • ζm) :
    inner ℂ ζm ξp = 0 ∧ inner ℂ ζp ξm = 0 := by
  let linOf := fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
    ({ toFun := applyMat M
       map_add' := fun u v ↦ by ext i; simp [applyMat_apply, Matrix.mulVec_add]
       map_smul' := fun c u ↦ by ext i; simp [applyMat_apply, Matrix.mulVec_smul] } :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  exact biorthogonal_of_isospectral_adjoint (linOf H) (linOf Hᴴ)
    (fun u v ↦ inner_applyMat_right H u v) hδ hξp hξm hζp hζm

/-! ### Bi-orthogonal spinor projection operators `Π₁^+` and `Π₂^+` (lines 470–487) -/

/-- Upper bi-orthogonal spinor projection matrix `Π₁^+` (Section 5, lines 472–476). -/
noncomputable def rashbaProj1 (φp φm : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Complex.exp (I * (φp : ℂ)) + Complex.exp (I * (φm : ℂ)))⁻¹) •
    !![Complex.exp (I * (φp : ℂ)), Complex.exp (I * ((φp + φm : ℝ) : ℂ));
       1, Complex.exp (I * (φm : ℂ))]

/-- Lower bi-orthogonal spinor projection matrix `Π₂^+` (Section 5, lines 480–484). -/
noncomputable def rashbaProj2 (φp φm : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Complex.exp (I * (φp : ℂ)) + Complex.exp (I * (φm : ℂ)))⁻¹) •
    !![Complex.exp (I * (φm : ℂ)), -Complex.exp (I * ((φp + φm : ℝ) : ℂ));
       -1, Complex.exp (I * (φp : ℂ))]

/-- For angles in `(-π/2, π/2)` (hence unconditionally for `varphiPlus`, `varphiMinus`), the
bi-orthogonal normalization `exp(i φ_+) + exp(i φ_-)` is strictly nonzero. -/
theorem exp_varphi_sum_ne_zero {φp φm : ℝ}
    (hp : φp ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hm : φm ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Complex.exp (I * (φp : ℂ)) + Complex.exp (I * (φm : ℂ)) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [add_re, mul_comm I, Complex.exp_ofReal_mul_I_re,
    mul_comm I, Complex.exp_ofReal_mul_I_re, zero_re] at hre
  linarith [Real.cos_pos_of_mem_Ioo hp, Real.cos_pos_of_mem_Ioo hm]

/-- Outer-product derivation of `Π₁^+` and `Π₂^+` from `psiSpinor*` and `psiSpinorAdj*`. -/
theorem rashbaProj_eq_outerProduct (p : Fin 2 → ℝ) (γ : ℝ) :
    let u1 := psiSpinorPlus p γ
    let v1 := psiSpinorAdjPlus p γ
    let u2 := psiSpinorMinus p γ
    let v2 := psiSpinorAdjMinus p γ
    rashbaProj1 (varphiPlus p γ) (varphiMinus p γ) =
      (inner ℂ v1 u1)⁻¹ • Matrix.of (fun a b ↦ u1 a * conj (v1 b)) ∧
    rashbaProj2 (varphiPlus p γ) (varphiMinus p γ) =
      (inner ℂ v2 u2)⁻¹ • Matrix.of (fun a b ↦ u2 a * conj (v2 b)) := by
  have hc_m : conj (Complex.exp (-(I * (varphiMinus p γ : ℂ)))) =
      Complex.exp (I * (varphiMinus p γ : ℂ)) := by rw [← Complex.exp_conj]; simp
  have hc_p : conj (Complex.exp (-(I * (varphiPlus p γ : ℂ)))) =
      Complex.exp (I * (varphiPlus p γ : ℂ)) := by rw [← Complex.exp_conj]; simp
  have hexp_add : Complex.exp (I * (varphiPlus p γ : ℂ)) *
      Complex.exp (I * (varphiMinus p γ : ℂ)) =
      Complex.exp (I * ((varphiPlus p γ + varphiMinus p γ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_add' : Complex.exp (I * (varphiMinus p γ : ℂ)) *
      Complex.exp (I * (varphiPlus p γ : ℂ)) =
      Complex.exp (I * ((varphiPlus p γ + varphiMinus p γ : ℝ) : ℂ)) := by
    rw [mul_comm, hexp_add]
  constructor
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [rashbaProj1, psiSpinorPlus_def, psiSpinorAdjPlus_def, inner_euclidean2, hc_m,
        hexp_add]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [rashbaProj2, psiSpinorMinus_def, psiSpinorAdjMinus_def, inner_euclidean2, hc_p,
        hexp_add', add_comm]

/-- Completeness `Π₁^+ + Π₂^+ = I₂` (Section 5, line 487). -/
theorem rashbaProj_add_eq_one {φp φm : ℝ}
    (hne : Complex.exp (I * (φp : ℂ)) + Complex.exp (I * (φm : ℂ)) ≠ 0) :
    rashbaProj1 φp φm + rashbaProj2 φp φm = 1 := by
  ext a b; fin_cases a <;> fin_cases b
  · simp [rashbaProj1, rashbaProj2]; field_simp [hne]
  · simp [rashbaProj1, rashbaProj2]
  · simp [rashbaProj1, rashbaProj2]
  · simp [rashbaProj1, rashbaProj2]; field_simp [hne]; ring

/-- Mutual orthogonality `Π₁^+ Π₂^+ = 0 = Π₂^+ Π₁^+` and idempotency `(Π_k^+)² = Π_k^+`
(Section 5, line 487). -/
theorem rashbaProj_algebra {φp φm : ℝ}
    (hne : Complex.exp (I * (φp : ℂ)) + Complex.exp (I * (φm : ℂ)) ≠ 0) :
    rashbaProj1 φp φm * rashbaProj2 φp φm = 0 ∧
    rashbaProj2 φp φm * rashbaProj1 φp φm = 0 ∧
    rashbaProj1 φp φm * rashbaProj1 φp φm = rashbaProj1 φp φm ∧
    rashbaProj2 φp φm * rashbaProj2 φp φm = rashbaProj2 φp φm := by
  have hexp_add : Complex.exp (I * ((φp + φm : ℝ) : ℂ)) =
      Complex.exp (I * (φp : ℂ)) * Complex.exp (I * (φm : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rashbaProj1, rashbaProj2, hexp_add]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [rashbaProj1, rashbaProj2, hexp_add]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [rashbaProj1, hexp_add, Matrix.smul_mul, Matrix.mul_smul]
    have hM1 :
        !![Complex.exp (I * (φp : ℂ)),
           Complex.exp (I * (φp : ℂ)) * Complex.exp (I * (φm : ℂ));
           (1 : ℂ), Complex.exp (I * (φm : ℂ))] *
        !![Complex.exp (I * (φp : ℂ)),
           Complex.exp (I * (φp : ℂ)) * Complex.exp (I * (φm : ℂ));
           (1 : ℂ), Complex.exp (I * (φm : ℂ))] =
        (Complex.exp (I * (φp : ℂ)) + Complex.exp (I * (φm : ℂ))) •
          !![Complex.exp (I * (φp : ℂ)),
             Complex.exp (I * (φp : ℂ)) * Complex.exp (I * (φm : ℂ));
             (1 : ℂ), Complex.exp (I * (φm : ℂ))] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hM1, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · rw [rashbaProj2, hexp_add, Matrix.smul_mul, Matrix.mul_smul]
    have hM2 :
        !![Complex.exp (I * (φm : ℂ)),
           -(Complex.exp (I * (φp : ℂ)) * Complex.exp (I * (φm : ℂ)));
           (-1 : ℂ), Complex.exp (I * (φp : ℂ))] *
        !![Complex.exp (I * (φm : ℂ)),
           -(Complex.exp (I * (φp : ℂ)) * Complex.exp (I * (φm : ℂ)));
           (-1 : ℂ), Complex.exp (I * (φp : ℂ))] =
        (Complex.exp (I * (φp : ℂ)) + Complex.exp (I * (φm : ℂ))) •
          !![Complex.exp (I * (φm : ℂ)),
             -(Complex.exp (I * (φp : ℂ)) * Complex.exp (I * (φm : ℂ)));
             (-1 : ℂ), Complex.exp (I * (φp : ℂ))] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hM2, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]

theorem rashbaProj1_mul_rashbaProj2 (p : Fin 2 → ℝ) (γ : ℝ) :
    rashbaProj1 (varphiPlus p γ) (varphiMinus p γ) *
      rashbaProj2 (varphiPlus p γ) (varphiMinus p γ) = 0 :=
  (rashbaProj_algebra
    (exp_varphi_sum_ne_zero (varphiPlus_mem_Ioo p γ) (varphiMinus_mem_Ioo p γ))).1

/-- Spectral decomposition `R^+_γ(p) = λ_+ Π₁^+ + λ_- Π₂^+` on `p₂ > 0`, `|γ| < 1`. -/
theorem rashbaSymbolPlus_spectral_decomp {p : Fin 2 → ℝ} {γ : ℝ}
    (hγ : |γ| < 1) (hp1 : 0 < p 1) (β : ℝ) :
    rashbaSymbolPlus γ β p =
      (rashbaEigenvaluePlus β p : ℂ) • rashbaProj1 (varphiPlus p γ) (varphiMinus p γ) +
      (rashbaEigenvalueMinus β p : ℂ) • rashbaProj2 (varphiPlus p γ) (varphiMinus p γ) := by
  obtain ⟨he1, he2, _, _⟩ := psiSpinor_eigen hγ hp1 β
  set P1 := rashbaProj1 (varphiPlus p γ) (varphiMinus p γ)
  set P2 := rashbaProj2 (varphiPlus p γ) (varphiMinus p γ)
  set u1 := psiSpinorPlus p γ
  set u2 := psiSpinorMinus p γ
  have hne := exp_varphi_sum_ne_zero (varphiPlus_mem_Ioo p γ) (varphiMinus_mem_Ioo p γ)
  have hexp_add : Complex.exp (I * ((varphiPlus p γ + varphiMinus p γ : ℝ) : ℂ)) =
      Complex.exp (I * (varphiPlus p γ : ℂ)) * Complex.exp (I * (varphiMinus p γ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hP1u1 : applyMat P1 u1 = u1 := by
    dsimp only [P1, u1]
    ext i
    rw [applyMat_apply, rashbaProj1, psiSpinorPlus_def, hexp_add, Matrix.smul_mulVec]
    have hv :
        !![Complex.exp (I * (varphiPlus p γ : ℂ)),
           Complex.exp (I * (varphiPlus p γ : ℂ)) * Complex.exp (I * (varphiMinus p γ : ℂ));
           (1 : ℂ), Complex.exp (I * (varphiMinus p γ : ℂ))] *ᵥ
        ![Complex.exp (I * (varphiPlus p γ : ℂ)), 1] =
        (Complex.exp (I * (varphiPlus p γ : ℂ)) + Complex.exp (I * (varphiMinus p γ : ℂ))) •
          ![Complex.exp (I * (varphiPlus p γ : ℂ)), 1] := by
      ext j; fin_cases j
      · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
    change (_ • (_ *ᵥ ![Complex.exp (I * (varphiPlus p γ : ℂ)), 1])) i =
      (![Complex.exp (I * (varphiPlus p γ : ℂ)), 1] : Fin 2 → ℂ) i
    rw [hv, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hP2u1 : applyMat P2 u1 = 0 := by
    dsimp only [P2, u1]
    rw [rashbaProj2, psiSpinorPlus_def, hexp_add]
    ext i; fin_cases i
    · simp [applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hP1u2 : applyMat P1 u2 = 0 := by
    dsimp only [P1, u2]
    rw [rashbaProj1, psiSpinorMinus_def, hexp_add]
    ext i; fin_cases i
    · simp [applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hP2u2 : applyMat P2 u2 = u2 := by
    dsimp only [P2, u2]
    ext i
    rw [applyMat_apply, rashbaProj2, psiSpinorMinus_def, hexp_add, Matrix.smul_mulVec]
    have hv :
        !![Complex.exp (I * (varphiMinus p γ : ℂ)),
           -(Complex.exp (I * (varphiPlus p γ : ℂ)) * Complex.exp (I * (varphiMinus p γ : ℂ)));
           (-1 : ℂ), Complex.exp (I * (varphiPlus p γ : ℂ))] *ᵥ
        ![-Complex.exp (I * (varphiMinus p γ : ℂ)), 1] =
        (Complex.exp (I * (varphiPlus p γ : ℂ)) + Complex.exp (I * (varphiMinus p γ : ℂ))) •
          ![-Complex.exp (I * (varphiMinus p γ : ℂ)), 1] := by
      ext j; fin_cases j
      · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    change (_ • (_ *ᵥ ![-Complex.exp (I * (varphiMinus p γ : ℂ)), 1])) i =
      (![-Complex.exp (I * (varphiMinus p γ : ℂ)), 1] : Fin 2 → ℂ) i
    rw [hv, smul_smul, inv_mul_cancel₀ hne, one_smul]
  set D := rashbaSymbolPlus γ β p -
    ((rashbaEigenvaluePlus β p : ℂ) • P1 + (rashbaEigenvalueMinus β p : ℂ) • P2)
  have hDu1 : D *ᵥ u1.ofLp = 0 := by
    ext i
    have h1i := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) he1
    have hp1i := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hP1u1
    have hp2i := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hP2u1
    simp only [applyMat_apply, PiLp.smul_apply, PiLp.zero_apply] at h1i hp1i hp2i
    simp only [D, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, h1i, hp1i, hp2i,
      smul_zero, add_zero, sub_self]
  have hDu2 : D *ᵥ u2.ofLp = 0 := by
    ext i
    have h2i := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) he2
    have hp1i := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hP1u2
    have hp2i := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hP2u2
    simp only [applyMat_apply, PiLp.smul_apply, PiLp.zero_apply] at h2i hp1i hp2i
    simp only [D, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, h2i, hp1i, hp2i,
      smul_zero, zero_add, sub_self]
  suffices hD : D = 0 from sub_eq_zero.mp hD
  ext a b
  have ha1 := congrFun hDu1 a
  have ha2 := congrFun hDu2 a
  simp only [u1, u2, psiSpinorPlus_def, psiSpinorMinus_def, mulVec,
    dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg,
    Pi.zero_apply] at ha1 ha2
  fin_cases b
  · have hsub : D a 0 * (Complex.exp (I * (varphiPlus p γ : ℂ)) +
        Complex.exp (I * (varphiMinus p γ : ℂ))) = 0 := by linear_combination ha1 - ha2
    exact (mul_eq_zero.mp hsub).resolve_right hne
  · have hcol0 : D a 0 = 0 := by
      have hsub : D a 0 * (Complex.exp (I * (varphiPlus p γ : ℂ)) +
          Complex.exp (I * (varphiMinus p γ : ℂ))) = 0 := by linear_combination ha1 - ha2
      exact (mul_eq_zero.mp hsub).resolve_right hne
    rw [hcol0, zero_mul, zero_add] at ha1
    exact ha1

/-! ### Negative-momentum plane-wave ansatz `|φ_±^{±γ}⟩⟩` (lines 488–504) -/

/-- Counterexample showing that at `γ = 0, β = 1, p = (0, 1)`, the printed `|φ_+^γ⟩` vector
`(exp(i φ_-), 1)ᵀ` (missing the minus sign on the `+` branch) fails the `μ_+` eigenvalue equation
for `R^+_0(-p)` (and likewise `(-1, exp(-i φ_-))ᵀ` fails the `μ_-` equation for `R^+_0(-p)`). -/
theorem counterexample_phi_printed_signs :
    let p : Fin 2 → ℝ := ![0, 1]
    applyMat (rashbaSymbolPlus 0 1 (-p))
        (WithLp.toLp 2 ![Complex.exp (I * (varphiMinus p 0 : ℂ)), 1]) ≠
      (rashbaEigenvaluePlus 1 p : ℂ) •
        (WithLp.toLp 2 ![Complex.exp (I * (varphiMinus p 0 : ℂ)), 1]) ∧
    applyMat (rashbaSymbolPlus 0 1 (-p))
        (WithLp.toLp 2 ![-1, Complex.exp (-I * (varphiMinus p 0 : ℂ))]) ≠
      (rashbaEigenvalueMinus 1 p : ℂ) •
        (WithLp.toLp 2 ![-1, Complex.exp (-I * (varphiMinus p 0 : ℂ))]) := by
  intro p
  have hφ : varphiMinus p 0 = 0 := by simp [p, varphiMinus_def, rashbaPhaseRatioMinus_def]
  have hn : momNorm2D p = 1 := by simp [p, momNorm2D_def]
  constructor <;> intro h <;>
    (have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h;
     simp only [p, hφ, hn, applyMat_apply, rashbaSymbolPlus_zero_gamma,
       rashbaEigenvaluePlus_def, rashbaEigenvalueMinus_def, mulVec, dotProduct,
       Fin.sum_univ_two, pauliMat_zero, pauliMat_one,
       Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply] at h0;
     norm_num at h0)

/-- Sign-repaired finite-part eigenspinor `(-exp(i φ_-), 1)ᵀ` of `R^+_γ(-p)` for `μ_+^γ`. -/
noncomputable def phiSpinorPlus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-Complex.exp (I * (varphiMinus p γ : ℂ)), 1]

/-- Sign-repaired finite-part eigenspinor `(exp(i φ_+), 1)ᵀ` of `R^+_γ(-p)` for `μ_-^γ`. -/
noncomputable def phiSpinorMinus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![Complex.exp (I * (varphiPlus p γ : ℂ)), 1]

/-- Sign-repaired finite-part eigenspinor `(-1, exp(-i φ_+))ᵀ` of `R^+_{-γ}(-p)` for `μ_+^{-γ}`. -/
noncomputable def phiSpinorAdjPlus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-1, Complex.exp (-I * (varphiPlus p γ : ℂ))]

/-- Sign-repaired finite-part eigenspinor `(1, exp(-i φ_-))ᵀ` of `R^+_{-γ}(-p)` for `μ_-^{-γ}`. -/
noncomputable def phiSpinorAdjMinus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, Complex.exp (-I * (varphiMinus p γ : ℂ))]

/-- Eigenvalue and bi-orthogonality relations for the `e^{-i p · x}` eigenspinors (`p₂ > 0`,
`|γ| < 1`). -/
theorem phiSpinor_eigen_and_biorthogonal {p : Fin 2 → ℝ} {γ : ℝ}
    (hγ : |γ| < 1) (hp1 : 0 < p 1) (β : ℝ) :
    applyMat (rashbaSymbolPlus γ β (-p)) (phiSpinorPlus p γ) =
      (rashbaEigenvaluePlus β p : ℂ) • phiSpinorPlus p γ ∧
    applyMat (rashbaSymbolPlus γ β (-p)) (phiSpinorMinus p γ) =
      (rashbaEigenvalueMinus β p : ℂ) • phiSpinorMinus p γ ∧
    applyMat (rashbaSymbolPlus (-γ) β (-p)) (phiSpinorAdjPlus p γ) =
      (rashbaEigenvaluePlus β p : ℂ) • phiSpinorAdjPlus p γ ∧
    applyMat (rashbaSymbolPlus (-γ) β (-p)) (phiSpinorAdjMinus p γ) =
      (rashbaEigenvalueMinus β p : ℂ) • phiSpinorAdjMinus p γ ∧
    inner ℂ (phiSpinorPlus p γ) (phiSpinorAdjMinus p γ) = 0 ∧
    inner ℂ (phiSpinorMinus p γ) (phiSpinorAdjPlus p γ) = 0 := by
  have hp : p ≠ 0 := fun h ↦ by subst h; simp at hp1
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  obtain ⟨e1, e2⟩ := exp_varphi_eq_unitPhase hγ hp1
  have hz1 : -Complex.exp (I * (varphiMinus p γ : ℂ)) = unitPhasePlus (-p) γ := by
    rw [e2]; simp only [unitPhasePlus_def, unitPhaseMinus_def, Pi.neg_apply, momNorm2D_neg,
      Complex.ofReal_mul, Complex.ofReal_neg]
    rw [← neg_div_neg_eq]; ring
  have hz2 : Complex.exp (I * (varphiPlus p γ : ℂ)) = -unitPhaseMinus (-p) γ := by
    rw [e1]; simp only [unitPhasePlus_def, unitPhaseMinus_def, Pi.neg_apply, momNorm2D_neg,
      Complex.ofReal_mul, Complex.ofReal_neg]
    rw [← div_neg]; ring
  have hcz1 : Complex.exp (-(I * (varphiPlus p γ : ℂ))) = -conj (unitPhaseMinus (-p) γ) := by
    have := congrArg conj hz2
    rwa [← Complex.exp_conj, map_neg, show conj (I * (varphiPlus p γ : ℂ)) =
      -(I * (varphiPlus p γ : ℂ)) by simp] at this
  have hcz2 : Complex.exp (-(I * (varphiMinus p γ : ℂ))) = -conj (unitPhasePlus (-p) γ) := by
    have := congrArg conj hz1
    rw [map_neg, ← Complex.exp_conj, show conj (I * (varphiMinus p γ : ℂ)) =
      -(I * (varphiMinus p γ : ℂ)) by simp] at this
    linear_combination -this
  have hg := globalSpinor_eigen hγ hnp β
  have hlp : rashbaEigenvaluePlus β (-p) = rashbaEigenvaluePlus β p := by
    simp [rashbaEigenvaluePlus_def]
  have hlm : rashbaEigenvalueMinus β (-p) = rashbaEigenvalueMinus β p := by
    simp [rashbaEigenvalueMinus_def]
  rw [hlp, hlm] at hg
  have eq1 : phiSpinorPlus p γ = globalSpinorPlus (-p) γ := by
    ext i; fin_cases i <;> simp [phiSpinorPlus, globalSpinorPlus_def, hz1]
  have eq2 : phiSpinorMinus p γ = globalSpinorMinus (-p) γ := by
    ext i; fin_cases i <;> simp [phiSpinorMinus, globalSpinorMinus_def, hz2]
  have eq3 : phiSpinorAdjPlus p γ = -globalSpinorAdjPlus (-p) γ := by
    ext i; fin_cases i <;> simp [phiSpinorAdjPlus, globalSpinorAdjPlus_def, hcz1]
  have eq4 : phiSpinorAdjMinus p γ = -globalSpinorAdjMinus (-p) γ := by
    ext i; fin_cases i <;> simp [phiSpinorAdjMinus, globalSpinorAdjMinus_def, hcz2]
  have lin_neg : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      applyMat M (-v) = -applyMat M v := fun M v ↦ by
    ext i; simp [applyMat_apply, Matrix.mulVec_neg]
  refine ⟨by rw [eq1]; exact hg.1, by rw [eq2]; exact hg.2.1,
    by rw [eq3, lin_neg, hg.2.2.1, smul_neg], by rw [eq4, lin_neg, hg.2.2.2, smul_neg],
    ?_, ?_⟩
  · rw [eq1, eq4, inner_neg_right, (globalSpinor_biorthogonal (-p) γ).1, neg_zero]
  · rw [eq2, eq3, inner_neg_right, (globalSpinor_biorthogonal (-p) γ).2, neg_zero]

/-! ### Remark 9: Brody associated state and bi-orthogonal expectation value -/

/-- Remark 9 (lines 506–512): bi-orthogonal expectation value `⟨⟨ψ̃ | K | ψ⟩⟩ / ⟨⟨ψ̃ | ψ⟩⟩` for a
superposition `ψ = c_+ u_+ + c_- u_-` and its associated state `ψ̃ = c_+ v_+ + c_- v_-`. -/
noncomputable def brodyAssociatedExpectation {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : E →ₗ[ℂ] E) (up um vp vm : E) (cp cm : ℂ) : ℂ :=
  let ψ := cp • up + cm • um
  let ψb := cp • vp + cm • vm
  inner ℂ ψb (K ψ) / inner ℂ ψb ψ

/-- For bi-orthogonal eigenstates `H u_± = λ_± u_±` with `⟨v_- | u_+⟩ = 0 = ⟨v_+ | u_-⟩`, the
Brody expectation value eliminates off-diagonal interference terms and reduces to the weighted
eigenvalue average
`(|c_+|² ⟨v_+|u_+⟩ λ_+ + |c_-|² ⟨v_-|u_-⟩ λ_-) / (|c_+|² ⟨v_+|u_+⟩ + |c_-|² ⟨v_-|u_-⟩)`. -/
theorem brodyAssociatedExpectation_diag {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) {up um vp vm : E} {μp μm : ℂ} (cp cm : ℂ)
    (hup : H up = μp • up) (hum : H um = μm • um)
    (hbi1 : inner ℂ vp um = 0) (hbi2 : inner ℂ vm up = 0) :
    brodyAssociatedExpectation H up um vp vm cp cm =
      (conj cp * cp * inner ℂ vp up * μp + conj cm * cm * inner ℂ vm um * μm) /
        (conj cp * cp * inner ℂ vp up + conj cm * cm * inner ℂ vm um) := by
  unfold brodyAssociatedExpectation
  simp only [map_add, map_smul, hup, hum, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hbi1, hbi2, mul_zero, add_zero, zero_add]
  congr 1 <;> ring

/-! ### Section 6.1 Inference 1: Analogue of Kramers' theorem -/

/-- For `0 < |γ| < 1`, `β ≠ 0`, and `p₂ ≠ 0`, fermionic time reversal does not commute with
`R^+_γ` (`T R^+_γ(p) ≠ R^+_γ(-p) T`), prohibiting conventional Kramers degeneracy (Section 6.1,
line 611). -/
theorem not_comm_timeRev_rashbaSymbolPlus {γ β : ℝ} {p : Fin 2 → ℝ}
    (hγ : |γ| < 1) (hγ0 : γ ≠ 0) (hβ : β ≠ 0) (hp1 : p 1 ≠ 0) :
    ∃ v : EuclideanSpace ℂ (Fin 2),
      timeRevSpinor (applyMat (rashbaSymbolPlus γ β p) v) ≠
        applyMat (rashbaSymbolPlus γ β (-p)) (timeRevSpinor v) := by
  refine ⟨WithLp.toLp 2 ![1, 0], fun h ↦ ?_⟩
  have hval : conj (rashbaSymbolPlus γ β p 0 0) = rashbaSymbolPlus γ β (-p) 1 1 := by
    have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) h
    simpa [timeRevSpinor_apply_one, timeRevSpinor_apply_zero, applyMat_apply, mulVec,
      dotProduct, Fin.sum_univ_two] using h1
  have hzero : (conj (rashbaSymbolPlus γ β p 0 0) - rashbaSymbolPlus γ β (-p) 1 1).im = 0 := by
    rw [hval, sub_self, zero_im]
  have hcalc : (conj (rashbaSymbolPlus γ β p 0 0) - rashbaSymbolPlus γ β (-p) 1 1).im =
      2 * (β * p 1 * γ * (omega γ)⁻¹) := by
    rw [rashbaSymbolPlus_explicit hγ β p, rashbaSymbolPlus_explicit hγ β (-p)]
    simp [← Complex.ofReal_inv, map_ofNat]; ring
  rw [hcalc] at hzero
  exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hβ hp1) hγ0) (inv_ne_zero (omega_ne_zero hγ))) hzero

/-- General `T`-pseudo-Hermitian Kramers partner theorem (Inference 1.1): if `Hdag ∘ T = T ∘ H`
for an anti-unitary anti-involution `T` (`T² = -1`) and `H ψ = μ ψ` with real `μ ∈ ℝ`, then
`T ψ` is an eigenvector of `Hdag` with the same real eigenvalue `μ` and `⟨T ψ | ψ⟩ = 0`. -/
theorem inference1_pseudoHermitian_eigen {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ⋆[ℂ] E) (hanti : ∀ u v, inner ℂ (T u) (T v) = inner ℂ v u)
    (hsq : ∀ u, T (T u) = -u)
    (H Hdag : E →ₗ[ℂ] E) (hpseudo : ∀ u, Hdag (T u) = T (H u))
    {ψ : E} {μ : ℝ} (heig : H ψ = (μ : ℂ) • ψ) :
    Hdag (T ψ) = (μ : ℂ) • T ψ ∧ inner ℂ (T ψ) ψ = 0 := by
  refine ⟨?_, antiunitary_orthogonal_of_sq_neg T hanti hsq ψ⟩
  rw [hpseudo, heig, map_smulₛₗ, Complex.conj_ofReal]

/-- Inference 1.2 (line 619) on finite spinor parts: `T|ψ_+^γ⟩ = (-1)^0 |ψ_-^{-γ}⟩` and
`T|ψ_-^γ⟩ = (-1)^1 |ψ_+^{-γ}⟩` (and correspondingly `T(phiSpinorPlus) = -phiSpinorAdjMinus`,
`T(phiSpinorMinus) = phiSpinorAdjPlus`). -/
theorem inference1_timeRev_psiSpinor (p : Fin 2 → ℝ) (γ : ℝ) :
    timeRevSpinor (psiSpinorPlus p γ) = psiSpinorAdjMinus p γ ∧
    timeRevSpinor (psiSpinorMinus p γ) = -psiSpinorAdjPlus p γ ∧
    inner ℂ (timeRevSpinor (psiSpinorPlus p γ)) (psiSpinorPlus p γ) = 0 ∧
    inner ℂ (timeRevSpinor (psiSpinorMinus p γ)) (psiSpinorMinus p γ) = 0 := by
  have hc1 : conj (Complex.exp (I * (varphiPlus p γ : ℂ))) =
      Complex.exp (-(I * (varphiPlus p γ : ℂ))) := by rw [← Complex.exp_conj]; simp
  have hc2 : conj (Complex.exp (I * (varphiMinus p γ : ℂ))) =
      Complex.exp (-(I * (varphiMinus p γ : ℂ))) := by rw [← Complex.exp_conj]; simp
  refine ⟨?_, ?_, timeRevSpinor_orthogonal _, timeRevSpinor_orthogonal _⟩
  · ext i; fin_cases i <;> simp [psiSpinorPlus_def, psiSpinorAdjMinus_def, hc1]
  · ext i; fin_cases i <;> simp [psiSpinorMinus_def, psiSpinorAdjPlus_def, hc2]

/-- Inference 1.1 & 1.2 on full coordinate plane-wave spinors (`p₂ > 0`, `|γ| < 1`):
`T|ψ_±^γ⟩⟩` are eigenfunctions of `(R^+_γ)† = R^+_{-γ}` with eigenvalues `E ± δ` (matching
`phiSpinorAdjPlus` and `-phiSpinorAdjMinus` on `e^{-i p · x}`), so `|ψ_±^γ⟩⟩` and `T|ψ_∓^γ⟩⟩`
are eigenfunctions of `R^+_γ` and `(R^+_γ)†` with eigenvalues `E ± δ` and `E ∓ δ`. -/
theorem inference1_timeRev_psiWave {p : Fin 2 → ℝ} {γ : ℝ}
    (hγ : |γ| < 1) (hp1 : 0 < p 1) (β : ℝ) (x : Fin 2 → ℝ) :
    let Tψp : (Fin 2 → ℝ) → (Fin 2 → ℂ) :=
      fun y ↦ (timeRevSpinor (WithLp.toLp 2 (psiWavePlus p γ y))).ofLp
    let Tψm : (Fin 2 → ℝ) → (Fin 2 → ℂ) :=
      fun y ↦ (timeRevSpinor (WithLp.toLp 2 (psiWaveMinus p γ y))).ofLp
    rashba2DPlus (-γ) β Tψp x = (rashbaEigenvaluePlus β p : ℂ) • Tψp x ∧
    rashba2DPlus (-γ) β Tψm x = (rashbaEigenvalueMinus β p : ℂ) • Tψm x := by
  intro Tψp Tψm
  obtain ⟨_, _, ha1, ha2, _, _⟩ := phiSpinor_eigen_and_biorthogonal hγ hp1 β
  obtain ⟨ht1, ht2, _, _⟩ := inference1_timeRev_psiSpinor p γ
  have hadj1 : psiSpinorAdjMinus p γ = phiSpinorAdjPlus p γ := by
    rw [psiSpinorAdjMinus_def, phiSpinorAdjPlus]
  have hadj2 : psiSpinorAdjPlus p γ = phiSpinorAdjMinus p γ := by
    rw [psiSpinorAdjPlus_def, phiSpinorAdjMinus]
  have h1 : Tψp = fun y ↦ Complex.exp (I * (((-p) 0 * y 0 + (-p) 1 * y 1 : ℝ) : ℂ)) •
      (((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) • (phiSpinorAdjPlus p γ).ofLp) := by
    ext y i
    have hpw : WithLp.toLp 2 (psiWavePlus p γ y) =
        ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
          (Complex.exp (I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) • psiSpinorPlus p γ) := by
      ext j; simp [psiWavePlus_def]
    have htr : timeRevSpinor (WithLp.toLp 2 (psiWavePlus p γ y)) =
        ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
          (Complex.exp (-I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) • phiSpinorAdjPlus p γ) := by
      rw [hpw, map_smulₛₗ, Complex.conj_ofReal, timeRevSpinor_planeWave, ht1, hadj1]
    have heq : Tψp y i = timeRevSpinor (WithLp.toLp 2 (psiWavePlus p γ y)) i := rfl
    rw [heq, htr]
    simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, Pi.neg_apply]
    have hexp : Complex.exp (-I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) =
        Complex.exp (I * ((-p 0 * y 0 + -p 1 * y 1 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]; ring
  have h2 : Tψm = fun y ↦ Complex.exp (I * (((-p) 0 * y 0 + (-p) 1 * y 1 : ℝ) : ℂ)) •
      ((-(1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) • (phiSpinorAdjMinus p γ).ofLp) := by
    ext y i
    have hpw : WithLp.toLp 2 (psiWaveMinus p γ y) =
        ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
          (Complex.exp (I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) • psiSpinorMinus p γ) := by
      ext j; simp [psiWaveMinus_def]
    have htr : timeRevSpinor (WithLp.toLp 2 (psiWaveMinus p γ y)) =
        ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
          (Complex.exp (-I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) • (-phiSpinorAdjMinus p γ)) := by
      rw [hpw, map_smulₛₗ, Complex.conj_ofReal, timeRevSpinor_planeWave, ht2, hadj2]
    have heq : Tψm y i = timeRevSpinor (WithLp.toLp 2 (psiWaveMinus p γ y)) i := rfl
    rw [heq, htr]
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Pi.smul_apply, Pi.neg_apply]
    have hexp : Complex.exp (-I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) =
        Complex.exp (I * ((-p 0 * y 0 + -p 1 * y 1 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]; ring
  constructor
  · rw [h1, rashba2DPlus_planeWave, Matrix.mulVec_smul]
    have ha1' : rashbaSymbolPlus (-γ) β (-p) *ᵥ (phiSpinorAdjPlus p γ).ofLp =
        (rashbaEigenvaluePlus β p : ℂ) • (phiSpinorAdjPlus p γ).ofLp :=
      funext fun i ↦ by
        simpa [applyMat_apply] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) ha1
    rw [ha1']; ext i; simp; ring
  · rw [h2, rashba2DPlus_planeWave, Matrix.mulVec_smul]
    have ha2' : rashbaSymbolPlus (-γ) β (-p) *ᵥ (phiSpinorAdjMinus p γ).ofLp =
        (rashbaEigenvalueMinus β p : ℂ) • (phiSpinorAdjMinus p γ).ofLp :=
      funext fun i ↦ by
        simpa [applyMat_apply] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) ha2
    rw [ha2']; ext i; simp; ring

end Papers.arxiv_2304_08097
