module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qu Luo, Zilong Liu, Gaojie Chen, Pei Xiao,
   "Enhancing Signal Space Diversity for SCMA Over Rayleigh Fading Channels", arXiv:2308.13330
   (v1), https://arxiv.org/abs/2308.13330v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13330.CodebookEgam

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# SCMA Overloading, IPM/BFGS Codebook Optimization, Basic Constellations, and Parameter Tables

This module formalizes the remaining codebook-design definitions, optimization formulations,
basic constellations, and numerical parameter tables of `arXiv:2308.13330v1`:

1. **Overloading factor and binary SCMA mapping (`Section II-A`, Eq. (1))**:
   `overloadingFactor`, `factorGraph4x6_overloadingFactor` (`λ = 3/2`), `binaryScmaEncode`, and
   `binaryScmaEncode_eq_sparseCodeword`.
2. **IPM & BFGS optimization formulation (`Section V-B`, Eqs. (46)–(49))**:
   `AmiOptParams`, `AmiOptFeasible`, the perturbed KKT block matrix `ipmKktMatrix` with
   `ipmKktMatrix_mulVec`, and the BFGS Hessian update `bfgsUpdate` with symmetry preservation
   `bfgsUpdate_isSymm` and the secant equation `bfgsUpdate_secant`.
3. **Basic constellations and reported parameters (`Section VI`, Fig. 4, Table I)**:
   `minEuclidDist`, `qpskBasic`, `tri4Basic`, `nsQam8Basic`, `tri8Basic`, P-CB rotation angle
   vectors `pcb1Angles`–`pcb4Angles`, and AMI-CB parameter vectors `amiCB1Params`, `amiCB2Params`
   with verified bounds and feasible witnesses.
4. **Appendix A `AMI-CB1` and E-GAM power-constraint verification**:
   exact total trace energy `amiCB1Codebook_totalTraceEnergy_eq` (`599962883 / 25000000 ≈ 24`),
   single-user I/Q coordinate distinctness `amiCB1Codebook_singleUser_iqDistinct`, and a concrete
   power-constrained E-GAM codebook witness `egam4x6WitnessCodebook`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13330

open Real Set
open scoped BigOperators Matrix

/-! ### 1. Overloading Factor and Binary SCMA Mapping -/

/-- SCMA system overloading factor `λ = J / K` (`Section II-A`). -/
def overloadingFactor (K J : ℕ) : ℝ :=
  (J : ℝ) / (K : ℝ)

/-- Definitional unfolding of `overloadingFactor`. -/
theorem overloadingFactor_def (K J : ℕ) :
    overloadingFactor K J = (J : ℝ) / (K : ℝ) := by
  rfl

/-- `overloadingFactor` is always nonnegative. -/
theorem overloadingFactor_nonneg (K J : ℕ) : 0 ≤ overloadingFactor K J := by
  rw [overloadingFactor_def]
  positivity

/-- The canonical `(4 × 6)` SCMA system has overloading factor `3 / 2` (`150%`). -/
theorem factorGraph4x6_overloadingFactor : overloadingFactor 4 6 = 3 / 2 := by
  rw [overloadingFactor_def]
  norm_num

/-- Binary-input SCMA encoding map `f_j(b_j) = V_j g_j(b_j)` from `b`-bit vectors to `K`-symbol
sparse complex codewords (`Section II-A`, Eq. (1)). -/
def binaryScmaEncode {K J N b : ℕ} (G : ScmaFactorGraph K J N)
    (g : Fin J → (Fin b → Bool) → (Fin N → ℂ)) (j : Fin J) (bits : Fin b → Bool) :
    Fin K → ℂ :=
  ((G.mappingMatrix j).map Complex.ofReal) *ᵥ (g j bits)

/-- Definitional unfolding of `binaryScmaEncode`. -/
theorem binaryScmaEncode_def {K J N b : ℕ} (G : ScmaFactorGraph K J N)
    (g : Fin J → (Fin b → Bool) → (Fin N → ℂ)) (j : Fin J) (bits : Fin b → Bool) :
    binaryScmaEncode G g j bits = ((G.mappingMatrix j).map Complex.ofReal) *ᵥ (g j bits) := by
  rfl

/-- When `g j (B.label j m) = B.userCode j m`, `binaryScmaEncode` agrees with `sparseCodeword`. -/
theorem binaryScmaEncode_eq_sparseCodeword {K J N M b : ℕ} (B : BitCodebookSystem K J N M b)
    (g : Fin J → (Fin b → Bool) → (Fin N → ℂ))
    (hg : ∀ j m, g j (B.label j m) = B.userCode j m) (j : Fin J) (m : Fin M) :
    binaryScmaEncode B.graph g j (B.label j m) = B.sparseCodeword j m := by
  rw [binaryScmaEncode_def, hg j m, ScmaCodebookSystem.sparseCodeword_def]

/-! ### 2. IPM & BFGS Optimization Formulation -/

/-- Parameter tuple `(θ, ξ, ψ)` for the AMI-CB optimization problem (`Section V-B`, Eq. (46)). -/
@[expose] def AmiOptParams (df : ℕ) : Type :=
  (Fin df → ℝ) × ℝ × ℝ

/-- Feasibility constraints of Eq. (46) (`Section V-B`): `θ_i ∈ [0, π]`, `ξ ∈ [-M/2, M/2]`, and
`ψ ∈ [-π/M, π/M]`. Note that the reported numerical parameters `amiCB1Params` (`M = 4`) and
`amiCB2Params` (`M = 8`) in Section VI-C-2 satisfy the `ξ` bounds (and `ψ` for `M = 4`) while
taking `θ_0 < 0` in `[-π, π]` (and `ψ = -0.452 < -π/8` for `M = 8`). -/
def AmiOptFeasible (df M : ℕ) (p : AmiOptParams df) : Prop :=
  (∀ i : Fin df, 0 ≤ p.1 i ∧ p.1 i ≤ Real.pi) ∧
  (-(M : ℝ) / 2 ≤ p.2.1 ∧ p.2.1 ≤ (M : ℝ) / 2) ∧
  (-Real.pi / (M : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ Real.pi / (M : ℝ))

/-- Definitional unfolding of `AmiOptFeasible`. -/
theorem AmiOptFeasible_def (df M : ℕ) (p : AmiOptParams df) :
    AmiOptFeasible df M p ↔
      (∀ i : Fin df, 0 ≤ p.1 i ∧ p.1 i ≤ Real.pi) ∧
      (-(M : ℝ) / 2 ≤ p.2.1 ∧ p.2.1 ≤ (M : ℝ) / 2) ∧
      (-Real.pi / (M : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ Real.pi / (M : ℝ)) := by
  rfl

/-- Primal-dual interior-point method KKT block matrix (`Section V-B`, Eq. (48)) of size
`(df + 2) + (df + 2)` formed from Hessian `Hes`, constraint Jacobian `Jv`, dual multipliers `u`,
and constraint values `v`. -/
def ipmKktMatrix {df : ℕ} (Hes Jv : Matrix (Fin (df + 2)) (Fin (df + 2)) ℝ)
    (u v : Fin (df + 2) → ℝ) :
    Matrix (Fin (df + 2) ⊕ Fin (df + 2)) (Fin (df + 2) ⊕ Fin (df + 2)) ℝ :=
  Matrix.fromBlocks Hes Jv (-(Matrix.diagonal u) * Jv) (-(Matrix.diagonal v))

/-- Definitional unfolding of `ipmKktMatrix`. -/
theorem ipmKktMatrix_def {df : ℕ} (Hes Jv : Matrix (Fin (df + 2)) (Fin (df + 2)) ℝ)
    (u v : Fin (df + 2) → ℝ) :
    ipmKktMatrix Hes Jv u v =
      Matrix.fromBlocks Hes Jv (-(Matrix.diagonal u) * Jv) (-(Matrix.diagonal v)) := by
  rfl

/-- Block matrix-vector action of `ipmKktMatrix` on primal-dual search steps `(Δθ, Δu)`. -/
theorem ipmKktMatrix_mulVec {df : ℕ} (Hes Jv : Matrix (Fin (df + 2)) (Fin (df + 2)) ℝ)
    (u v Δθ Δu : Fin (df + 2) → ℝ) :
    ipmKktMatrix Hes Jv u v *ᵥ Sum.elim Δθ Δu =
      Sum.elim (Hes *ᵥ Δθ + Jv *ᵥ Δu)
        ((-(Matrix.diagonal u) * Jv) *ᵥ Δθ + (-(Matrix.diagonal v)) *ᵥ Δu) := by
  rw [ipmKktMatrix_def, Matrix.fromBlocks_mulVec]
  rfl

/-- Symmetric BFGS Hessian update `H + (y y^T)/(s^T y) - (H s (H s)^T)/(s^T H s)`
(`Section V-B`, Eq. (49)), where `s = ΔΘ^{(t)}` and `y = q^{(t)}`. -/
def bfgsUpdate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  H + (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec y y -
    (1 / (s ⬝ᵥ (H *ᵥ s))) • Matrix.vecMulVec (H *ᵥ s) (H *ᵥ s)

/-- Definitional unfolding of `bfgsUpdate`. -/
theorem bfgsUpdate_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ) :
    bfgsUpdate H s y =
      H + (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec y y -
        (1 / (s ⬝ᵥ (H *ᵥ s))) • Matrix.vecMulVec (H *ᵥ s) (H *ᵥ s) := by
  rfl

private theorem vecMulVec_self_transpose {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- `bfgsUpdate` preserves matrix symmetry whenever `H.IsSymm`. -/
theorem bfgsUpdate_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (s y : Fin n → ℝ) :
    (bfgsUpdate H s y).IsSymm := by
  rw [Matrix.IsSymm, bfgsUpdate_def, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, hH.eq, vecMulVec_self_transpose,
    vecMulVec_self_transpose]

/-- The BFGS update satisfies the secant equation `(bfgsUpdate H s y) *ᵥ s = y` whenever
`s ⬝ᵥ y ≠ 0` and `s ⬝ᵥ (H *ᵥ s) ≠ 0`. -/
theorem bfgsUpdate_secant {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) {s y : Fin n → ℝ}
    (hsy : s ⬝ᵥ y ≠ 0) (hsHs : s ⬝ᵥ (H *ᵥ s) ≠ 0) :
    bfgsUpdate H s y *ᵥ s = y := by
  rw [bfgsUpdate_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  have h1 : (MulOpposite.op (y ⬝ᵥ s) : ℝᵐᵒᵖ) • y = (s ⬝ᵥ y) • y := by
    ext i
    simp [dotProduct_comm, mul_comm]
  have h2 : (MulOpposite.op ((H *ᵥ s) ⬝ᵥ s) : ℝᵐᵒᵖ) • (H *ᵥ s) =
      (s ⬝ᵥ (H *ᵥ s)) • (H *ᵥ s) := by
    ext i
    simp [dotProduct_comm, mul_comm]
  rw [h1, h2, smul_smul, smul_smul, one_div_mul_cancel hsy, one_div_mul_cancel hsHs,
    one_smul, one_smul, add_sub_cancel_left]

/-! ### 3. Basic Constellations, P-CB Angles, and AMI-CB Parameters -/

/-- Minimum Euclidean distance `d_{\min}` over distinct constellation points `m₁ ≠ m₂`. -/
def minEuclidDist {M : ℕ} (p : Fin M → ℂ) : ℝ :=
  if h : (Finset.univ.offDiag : Finset (Fin M × Fin M)).Nonempty then
    Finset.inf' Finset.univ.offDiag h fun q ↦ ‖p q.1 - p q.2‖
  else
    0

/-- `minEuclidDist` is nonnegative. -/
theorem minEuclidDist_nonneg {M : ℕ} (p : Fin M → ℂ) : 0 ≤ minEuclidDist p := by
  unfold minEuclidDist
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro q _
    exact norm_nonneg _
  · exact le_rfl

/-- Upper bound on `minEuclidDist` from any pair `m₁ ≠ m₂`. -/
theorem minEuclidDist_le {M : ℕ} (p : Fin M → ℂ) {m₁ m₂ : Fin M} (hm : m₁ ≠ m₂) :
    minEuclidDist p ≤ ‖p m₁ - p m₂‖ := by
  have hmem : (m₁, m₂) ∈ (Finset.univ.offDiag : Finset (Fin M × Fin M)) := by simp [hm]
  have hne : (Finset.univ.offDiag : Finset (Fin M × Fin M)).Nonempty := ⟨(m₁, m₂), hmem⟩
  unfold minEuclidDist
  split_ifs
  exact Finset.inf'_le _ hmem

/-- Lower bound criterion for `minEuclidDist`. -/
theorem le_minEuclidDist {M : ℕ} (p : Fin M → ℂ) {d : ℝ} (hne : ∃ m₁ m₂ : Fin M, m₁ ≠ m₂)
    (hd : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → d ≤ ‖p m₁ - p m₂‖) :
    d ≤ minEuclidDist p := by
  rcases hne with ⟨m₁, m₂, hm⟩
  have hne' : (Finset.univ.offDiag : Finset (Fin M × Fin M)).Nonempty := ⟨(m₁, m₂), by simp [hm]⟩
  unfold minEuclidDist
  split_ifs
  rw [Finset.le_inf'_iff]
  intro q hq
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq
  exact hd q.1 q.2 hq

/-- Unit-power QPSK basic constellation `(±1 ± i)/√2` (`Fig. 4(a)`). -/
@[expose] def qpskBasic : Fin 4 → ℂ
  | 0 => ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  | 1 => ⟨-1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  | 2 => ⟨-1 / Real.sqrt 2, -1 / Real.sqrt 2⟩
  | 3 => ⟨1 / Real.sqrt 2, -1 / Real.sqrt 2⟩

/-- Total squared norm of `qpskBasic` equals `4` (`= M`). -/
theorem qpskBasic_totalEnergy : ∑ m : Fin 4, ‖qpskBasic m‖ ^ 2 = 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_four, qpskBasic, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  field_simp
  linarith [h2]

/-- Minimum Euclidean distance of `qpskBasic` equals `√2` (`Fig. 4(a)`). -/
theorem qpskBasic_minEuclidDist_eq : minEuclidDist qpskBasic = Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : ∃ m₁ m₂ : Fin 4, m₁ ≠ m₂ := ⟨0, 1, by decide⟩
  apply le_antisymm
  · refine (minEuclidDist_le qpskBasic (by decide : (0 : Fin 4) ≠ 1)).trans_eq ?_
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [qpskBasic, Complex.sub_re, Complex.sub_im, ← sq]
    rw [show (1 / Real.sqrt 2 - -1 / Real.sqrt 2) ^ 2 +
        (1 / Real.sqrt 2 - 1 / Real.sqrt 2) ^ 2 = 2 by field_simp; linarith [h2]]
  · refine le_minEuclidDist qpskBasic hne fun m₁ m₂ hm ↦ ?_
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases m₁ <;> fin_cases m₂ <;> simp only [qpskBasic, Complex.sub_re, Complex.sub_im] at *
    all_goals first
      | exact absurd rfl hm
      | (field_simp; nlinarith [h2])

/-- `qpskBasic` is injective. -/
theorem qpskBasic_injective : Function.Injective qpskBasic := by
  intro m₁ m₂ h
  by_contra hm
  have hle : Real.sqrt 2 ≤ ‖qpskBasic m₁ - qpskBasic m₂‖ := by
    rw [← qpskBasic_minEuclidDist_eq]
    exact minEuclidDist_le qpskBasic hm
  rw [h, sub_self, norm_zero] at hle
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Unit-power `4`-TRI constellation `{±1/√2, ±i√(3/2)}` (`Fig. 4(b)`). -/
@[expose] def tri4Basic : Fin 4 → ℂ
  | 0 => ⟨1 / Real.sqrt 2, 0⟩
  | 1 => ⟨-1 / Real.sqrt 2, 0⟩
  | 2 => ⟨0, Real.sqrt (3 / 2)⟩
  | 3 => ⟨0, -Real.sqrt (3 / 2)⟩

/-- Total squared norm of `tri4Basic` equals `4` (`= M`). -/
theorem tri4Basic_totalEnergy : ∑ m : Fin 4, ‖tri4Basic m‖ ^ 2 = 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h32 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_four, tri4Basic, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  field_simp
  nlinarith [h2, h32]

/-- Minimum Euclidean distance of `tri4Basic` equals `√2` (`Fig. 4(b)`). -/
theorem tri4Basic_minEuclidDist_eq : minEuclidDist tri4Basic = Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h32 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hne : ∃ m₁ m₂ : Fin 4, m₁ ≠ m₂ := ⟨0, 1, by decide⟩
  apply le_antisymm
  · refine (minEuclidDist_le tri4Basic (by decide : (0 : Fin 4) ≠ 1)).trans_eq ?_
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [tri4Basic, Complex.sub_re, Complex.sub_im, ← sq]
    rw [show (1 / Real.sqrt 2 - -1 / Real.sqrt 2) ^ 2 + (0 - 0) ^ 2 = 2 by
      field_simp; linarith [h2]]
  · refine le_minEuclidDist tri4Basic hne fun m₁ m₂ hm ↦ ?_
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases m₁ <;> fin_cases m₂ <;> simp only [tri4Basic, Complex.sub_re, Complex.sub_im] at *
    all_goals first
      | exact absurd rfl hm
      | (field_simp; nlinarith [h2, h32])

/-- `tri4Basic` is injective. -/
theorem tri4Basic_injective : Function.Injective tri4Basic := by
  intro m₁ m₂ h
  by_contra hm
  have hle : Real.sqrt 2 ≤ ‖tri4Basic m₁ - tri4Basic m₂‖ := by
    rw [← tri4Basic_minEuclidDist_eq]
    exact minEuclidDist_le tri4Basic hm
  rw [h, sub_self, norm_zero] at hle
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Scaled integer coordinates `(40 * re, 40 * im)` for `nsQam8Basic` (`Fig. 4(c)`). -/
@[expose] def nsQam8Int : Fin 8 → ℤ × ℤ
  | 0 => (-27, 27)
  | 1 => (-27, -9)
  | 2 => (-9, 9)
  | 3 => (-9, -27)
  | 4 => (9, 27)
  | 5 => (9, -9)
  | 6 => (27, 9)
  | 7 => (27, -27)

private theorem nsQam8Int_inj : Function.Injective nsQam8Int := by decide

/-- `8`-NS-QAM basic constellation (`Fig. 4(c)`, `fig/MC3.pdf`, Table I). -/
@[expose] def nsQam8Basic (m : Fin 8) : ℂ :=
  ⟨((nsQam8Int m).1 : ℝ) / 40, ((nsQam8Int m).2 : ℝ) / 40⟩

/-- `nsQam8Basic` has distinct constellation points. -/
theorem nsQam8Basic_injective : Function.Injective nsQam8Basic := by
  intro m₁ m₂ h
  apply nsQam8Int_inj
  have hre : (((nsQam8Int m₁).1 : ℝ) / 40) = ((nsQam8Int m₂).1 : ℝ) / 40 := congrArg Complex.re h
  have him : (((nsQam8Int m₁).2 : ℝ) / 40) = ((nsQam8Int m₂).2 : ℝ) / 40 := congrArg Complex.im h
  exact Prod.ext (Int.cast_injective (α := ℝ) (by linarith))
    (Int.cast_injective (α := ℝ) (by linarith))

/-- Total squared norm of `nsQam8Basic` equals `81 / 20`. -/
theorem nsQam8Basic_totalEnergy : ∑ m : Fin 8, ‖nsQam8Basic m‖ ^ 2 = 81 / 20 := by
  simp only [Fin.sum_univ_eight, nsQam8Basic, nsQam8Int, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  norm_num

/-- Scaled integer coordinates `(100 * re, 100 * im)` for `tri8Basic` (`Fig. 4(d)`). -/
@[expose] def tri8Int : Fin 8 → ℤ × ℤ
  | 0 => (0, 102)
  | 1 => (-34, 43)
  | 2 => (34, 43)
  | 3 => (-68, -15)
  | 4 => (0, -15)
  | 5 => (68, -15)
  | 6 => (-34, -73)
  | 7 => (34, -73)

private theorem tri8Int_inj : Function.Injective tri8Int := by decide

/-- `8`-TRI basic constellation (`Fig. 4(d)`, `fig/MC4.pdf`, Table I). -/
@[expose] def tri8Basic (m : Fin 8) : ℂ :=
  ⟨((tri8Int m).1 : ℝ) / 100, ((tri8Int m).2 : ℝ) / 100⟩

/-- `tri8Basic` has distinct constellation points. -/
theorem tri8Basic_injective : Function.Injective tri8Basic := by
  intro m₁ m₂ h
  apply tri8Int_inj
  have hre : (((tri8Int m₁).1 : ℝ) / 100) = ((tri8Int m₂).1 : ℝ) / 100 := congrArg Complex.re h
  have him : (((tri8Int m₁).2 : ℝ) / 100) = ((tri8Int m₂).2 : ℝ) / 100 := congrArg Complex.im h
  exact Prod.ext (Int.cast_injective (α := ℝ) (by linarith))
    (Int.cast_injective (α := ℝ) (by linarith))

/-- Rotation angles `[θ₁, θ₂, θ₃]` for `P-CB1` (`Table I`, `main.tex:1322`). -/
def pcb1Angles : Fin 3 → ℝ :=
  ![0.172 * Real.pi, -0.172 * Real.pi, 0.068 * Real.pi]

/-- Rotation angles `[θ₁, θ₂, θ₃]` for `P-CB2` (`Table I`, `main.tex:1323`). -/
def pcb2Angles : Fin 3 → ℝ :=
  ![0.083 * Real.pi, -0.083 * Real.pi, 0.336 * Real.pi]

/-- Rotation angles `[θ₁, θ₂, θ₃]` for `P-CB3` (`Table I`, `main.tex:1324`). -/
def pcb3Angles : Fin 3 → ℝ :=
  ![0.072 * Real.pi, -0.072 * Real.pi, 0.125 * Real.pi]

/-- Rotation angles `[θ₁, θ₂, θ₃]` for `P-CB4` (`Table I`, `main.tex:1325`). -/
def pcb4Angles : Fin 3 → ℝ :=
  ![0.075 * Real.pi, -0.075 * Real.pi, 0.378 * Real.pi]

/-- The angles of `pcb1Angles` satisfy `θ₁ ∈ (0, π/2]`, `θ₂ ∈ (-π/2, 0]`, and `θ₃ ∈ [-π, π]`
(`Algorithm 3`, lines 3–4). -/
theorem pcb1Angles_bounds :
    0 < pcb1Angles 0 ∧ pcb1Angles 0 ≤ Real.pi / 2 ∧
    -Real.pi / 2 < pcb1Angles 1 ∧ pcb1Angles 1 ≤ 0 ∧
    -Real.pi ≤ pcb1Angles 2 ∧ pcb1Angles 2 ≤ Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [pcb1Angles, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Reported optimized parameters `[θ₁, θ₂, θ₃], ξ, ψ` for `AMI-CB1` (`M = 4`,
`Section VI-C-2`, `main.tex:1410`, where `[ψ, ξ, θ₁, θ₂, θ₃] =
  [-0.525, 0.659, -0.109, 0.272, 0.555]`). -/
@[expose] def amiCB1Params : AmiOptParams 3 :=
  (![-0.109, 0.272, 0.555], 0.659, -0.525)

/-- Reported optimized parameters `[θ₁, θ₂, θ₃], ξ, ψ` for `AMI-CB2` (`M = 8`,
`Section VI-C-2`, `main.tex:1410`, where `[ψ, ξ, θ₁, θ₂, θ₃] =
  [-0.452, 0.700, -0.131, 0.152, 0.455]`). -/
@[expose] def amiCB2Params : AmiOptParams 3 :=
  (![-0.131, 0.152, 0.455], 0.700, -0.452)

/-- `amiCB1Params` satisfies the Eq. (46) bounds on `ξ` (`[-2, 2]`) and `ψ` (`[-π/4, π/4]`),
with all `θ_i ∈ [-π, π]`. -/
theorem amiCB1Params_xi_psi_bounds :
    (-(4 : ℝ) / 2 ≤ amiCB1Params.2.1 ∧ amiCB1Params.2.1 ≤ (4 : ℝ) / 2) ∧
    (-Real.pi / 4 ≤ amiCB1Params.2.2 ∧ amiCB1Params.2.2 ≤ Real.pi / 4) ∧
    (∀ i : Fin 3, -Real.pi ≤ amiCB1Params.1 i ∧ amiCB1Params.1 i ≤ Real.pi) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨⟨by norm_num [amiCB1Params], by norm_num [amiCB1Params]⟩,
    ⟨by norm_num [amiCB1Params]; linarith, by norm_num [amiCB1Params]; linarith⟩, fun i ↦ ?_⟩
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
    exact ⟨by norm_num [amiCB1Params]; linarith, by norm_num [amiCB1Params]; linarith⟩

/-- `amiCB2Params` satisfies the Eq. (46) bound on `ξ` (`[-4, 4]`) and `θ_i ∈ [-π, π]`, while
its reported `ψ = -0.452` falls strictly below `-π / 8`. -/
theorem amiCB2Params_xi_theta_bounds :
    (-(8 : ℝ) / 2 ≤ amiCB2Params.2.1 ∧ amiCB2Params.2.1 ≤ (8 : ℝ) / 2) ∧
    (∀ i : Fin 3, -Real.pi ≤ amiCB2Params.1 i ∧ amiCB2Params.1 i ≤ Real.pi) ∧
    amiCB2Params.2.2 < -Real.pi / 8 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  refine ⟨⟨by norm_num [amiCB2Params], by norm_num [amiCB2Params]⟩, fun i ↦ ?_,
    by norm_num [amiCB2Params]; linarith⟩
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
    exact ⟨by norm_num [amiCB2Params]; linarith, by norm_num [amiCB2Params]; linarith⟩

/-- `amiCB1Params` lies outside the `0 ≤ θ_0` box of `AmiOptFeasible 3 4` (`θ_0 = -0.109 < 0`). -/
theorem not_amiOptFeasible_amiCB1Params : ¬ AmiOptFeasible 3 4 amiCB1Params := by
  intro h
  have h0 : 0 ≤ amiCB1Params.1 0 := (h.1 0).1
  norm_num [amiCB1Params] at h0

/-- `amiCB2Params` lies outside `AmiOptFeasible 3 8` (`θ_0 = -0.131 < 0` and
`ψ = -0.452 < -π / 8`). -/
theorem not_amiOptFeasible_amiCB2Params : ¬ AmiOptFeasible 3 8 amiCB2Params := by
  intro h
  have h0 : 0 ≤ amiCB2Params.1 0 := (h.1 0).1
  norm_num [amiCB2Params] at h0

/-- Non-degenerate parameter witness satisfying `AmiOptFeasible 3 4`. -/
def amiOptWitnessM4 : AmiOptParams 3 :=
  (![0.109, 0.272, 0.555], 0.659, -0.525)

/-- Non-degenerate parameter witness satisfying `AmiOptFeasible 3 8`. -/
def amiOptWitnessM8 : AmiOptParams 3 :=
  (![0.131, 0.152, 0.455], 0.700, -0.35)

/-- `amiOptWitnessM4` satisfies all constraints of `AmiOptFeasible 3 4`. -/
theorem amiOptWitnessM4_feasible : AmiOptFeasible 3 4 amiOptWitnessM4 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨fun i ↦ ?_, ⟨by norm_num [amiOptWitnessM4], by norm_num [amiOptWitnessM4]⟩,
    ⟨by norm_num [amiOptWitnessM4]; linarith, by norm_num [amiOptWitnessM4]; linarith⟩⟩
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
    exact ⟨by norm_num [amiOptWitnessM4], by norm_num [amiOptWitnessM4]; linarith⟩

/-- `amiOptWitnessM8` satisfies all constraints of `AmiOptFeasible 3 8`. -/
theorem amiOptWitnessM8_feasible : AmiOptFeasible 3 8 amiOptWitnessM8 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨fun i ↦ ?_, ⟨by norm_num [amiOptWitnessM8], by norm_num [amiOptWitnessM8]⟩,
    ⟨by norm_num [amiOptWitnessM8]; linarith, by norm_num [amiOptWitnessM8]; linarith⟩⟩
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
    exact ⟨by norm_num [amiOptWitnessM8], by norm_num [amiOptWitnessM8]; linarith⟩

/-! ### 4. Appendix A `AMI-CB1` Energy, I/Q Distinctness, and E-GAM Witness -/

private def amiCB1IntNormSqSum : ℤ :=
  ∑ j : Fin 6, ∑ m : Fin 4, ∑ n : Fin 2,
    ((amiCB1Int j m n).1 ^ 2 + (amiCB1Int j m n).2 ^ 2)

private theorem amiCB1IntNormSqSum_eq : amiCB1IntNormSqSum = 2399851532 := by
  decide

/-- Exact rational total trace energy of Appendix A codebook `amiCB1Codebook`:
`599962883 / 25000000` (`= 23.99851532`, matching `M * J = 24` up to 4-decimal rounding). -/
theorem amiCB1Codebook_totalTraceEnergy_eq :
    amiCB1Codebook.totalTraceEnergy = 599962883 / 25000000 := by
  rw [ScmaCodebookSystem.totalTraceEnergy_def]
  have hterm : ∀ j m n,
      ‖amiCB1Codebook.userCode j m n‖ ^ 2 =
        (((amiCB1Int j m n).1 ^ 2 + (amiCB1Int j m n).2 ^ 2 : ℤ) : ℝ) / 100000000 := by
    intro j m n
    rw [amiCB1Codebook_userCode_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      intPairToComplex_re, intPairToComplex_im]
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum]
  change ((amiCB1IntNormSqSum : ℤ) : ℝ) / 100000000 = 599962883 / 25000000
  rw [amiCB1IntNormSqSum_eq]
  norm_num

/-- `amiCB1Codebook.totalTraceEnergy` is within `1 / 500` of the normalized target `M * J = 24`. -/
theorem amiCB1Codebook_totalTraceEnergy_approx :
    |amiCB1Codebook.totalTraceEnergy - 24| < 1 / 500 := by
  rw [amiCB1Codebook_totalTraceEnergy_eq]
  norm_num

/-- For every user `j : Fin 6`, distinct messages `m₁ ≠ m₂`, and active dimension `n : Fin 2`,
both the in-phase (real) and quadrature (imaginary) coordinates of `amiCB1Codebook.userCode`
differ, giving full single-user signal-space diversity (`2N = 4`). -/
theorem amiCB1Codebook_singleUser_iqDistinct (j : Fin 6) {m₁ m₂ : Fin 4} (hm : m₁ ≠ m₂)
    (n : Fin 2) :
    (amiCB1Codebook.userCode j m₁ n).re ≠ (amiCB1Codebook.userCode j m₂ n).re ∧
    (amiCB1Codebook.userCode j m₁ n).im ≠ (amiCB1Codebook.userCode j m₂ n).im := by
  have h1 : (amiCB1Int j m₁ n).1 ≠ (amiCB1Int j m₂ n).1 := by
    revert j m₁ m₂ hm n
    decide
  have h2 : (amiCB1Int j m₁ n).2 ≠ (amiCB1Int j m₂ n).2 := by
    revert j m₁ m₂ hm n
    decide
  refine ⟨fun hre ↦ h1 ?_, fun him ↦ h2 ?_⟩
  · rw [amiCB1Codebook_userCode_apply, amiCB1Codebook_userCode_apply,
      intPairToComplex_re, intPairToComplex_re] at hre
    exact Int.cast_injective (α := ℝ) (by linarith)
  · rw [amiCB1Codebook_userCode_apply, amiCB1Codebook_userCode_apply,
      intPairToComplex_im, intPairToComplex_im] at him
    exact Int.cast_injective (α := ℝ) (by linarith)

/-- Non-degenerate `(4 × 6)` `4`-ary E-GAM user codebook witness constructed with normalized
`cNorm`, `ξ = 0`, `ψ = -0.525`, and `pcb1Angles` over `factorGraph4x6`. -/
def egam4x6WitnessCodebook : ScmaCodebookSystem 4 6 2 4 :=
  egamUserCodebook factorGraph4x6
    (signatureAngles4x6 (pcb1Angles 0) (pcb1Angles 1) (pcb1Angles 2))
    (egamMotherConstellation (Real.sqrt (2 * (2 : ℝ)⁻¹ / ((2 * 2 : ℕ) + 1 : ℝ)))
      0 (-0.525) 2 2 fun _ ↦ Equiv.refl _)

/-- `egam4x6WitnessCodebook` satisfies `SatisfiesPowerConstraint` (`totalTraceEnergy = 24`). -/
theorem egam4x6WitnessCodebook_satisfiesPowerConstraint :
    SatisfiesPowerConstraint egam4x6WitnessCodebook :=
  egamUserCodebook_satisfiesPowerConstraint (by omega) factorGraph4x6
    (signatureAngles4x6 (pcb1Angles 0) (pcb1Angles 1) (pcb1Angles 2)) (-0.525)
    (fun _ ↦ Equiv.refl _)

end Papers.arxiv_2308_13330
