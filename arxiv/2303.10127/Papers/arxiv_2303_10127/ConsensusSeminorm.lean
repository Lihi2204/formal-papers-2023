module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Francesco Bullo,
   "Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks",
   arXiv:2303.10127 (v2), https://arxiv.org/abs/2303.10127, DOI:
   https://doi.org/10.1109/LCSYS.2023.3275169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Contraction
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2303_10127.Model

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Consensus Projection, $(\ell_2, \Pi_n)$ Seminorm, and Consensus Logarithmic Seminorm

Formalizes Section III (`\label{sec:semic-recap}`) of Delabays and Bullo
(`arXiv:2303.10127v2`):

1. **Consensus orthogonal projection and basis matrix**: `consensusProj V`
   (`\Pi_n = I_n - n^{-1} 1_n 1_nᵀ`) and `ConsensusBasisMatrix V m` (`R` with `R * Rᵀ = 1` and
   `Rᵀ * R = \Pi_n`), including `Matrix.IsMoorePenroseInverse R Rᵀ` (`R† = Rᵀ`), `R *ᵥ 1 = 0`,
   `‖R *ᵥ x‖₂ = ‖\Pi_n *ᵥ x‖₂`, and explicit construction `defaultConsensusBasisMatrix` on any
   finite type with `2 ≤ |V|`.
2. **The $(\ell_2, \Pi_n)$ consensus seminorm**: `ConsensusSpace V` (dedicated seminormed vector
   space carrier over `V → ℝ` with seminorm `‖\Pi_n *ᵥ x‖₂` and kernel `span(1)`),
   `consensusNorm`, and induced continuous linear endomorphisms `toConsensusCLM` for zero-row-sum
   matrices.
3. **Consensus logarithmic seminorm $\mu_{2,\Pi_n}$**: `consensusLogNorm`, subadditivity
   (`\label{eq:subadd}`), positive homogeneity (`\label{eq:logsemi-prop}`), Euclidean reduction
   `\mu_{2,\Pi_n}(A) = \mu_2(R A Rᵀ)` (`\label{eq:n2sn}`), spectral formula
   `\mu_{2,\Pi_n}(A) = \lambda_{\max}(R \frac{A + Aᵀ}{2} Rᵀ)` (`\label{eq:l2-log-seminorm1}`),
   LMI characterization (`\label{eq:l2-log-seminorm2}`), operator-log-norm bridge on
   `ConsensusSpace V`, and the Laplacian identity
   `\mu_{2,\Pi_n}(-L_G) = -\lambda_2(L_G)` (`\label{eq:muL}`).

## Main declarations

- `consensusProj`, `isHermitian_consensusProj`, `consensusProj_mul_self`,
  `consensusProj_mulVec_one`, `ConsensusBasisMatrix`, `ConsensusBasisMatrix.isMoorePenroseInverse`,
  `ConsensusBasisMatrix.mulVec_one`, `defaultConsensusBasisMatrix`.
- `ConsensusSpace`, `consensusNorm`, `consensusNorm_eq_zero_iff`, `toConsensusCLM`.
- `consensusLogNorm`, `consensusLogNorm_eq_lpLogNorm`, `consensusLogNorm_eq_half_maxEigenvalue`,
  `consensusLogNorm_le_iff_posSemidef`, `consensusLogNorm_add_le`,
  `consensusLogNorm_smul_of_nonneg`, `logNorm_toConsensusCLM_eq`,
  `consensusLogNorm_neg_weightedLaplacian`.

## Source correspondence

- `\label{sec:semic-recap}`: `consensusProj`, `ConsensusBasisMatrix`, `ConsensusSpace`,
  `consensusNorm`, `consensusLogNorm`.
- `\label{eq:n2sn}`: `consensusLogNorm_eq_lpLogNorm`.
- `\label{eq:l2-log-seminorm1}`: `consensusLogNorm_eq_half_maxEigenvalue`.
- `\label{eq:l2-log-seminorm2}`: `consensusLogNorm_le_iff_posSemidef`.
- `\label{eq:muL}`: `consensusLogNorm_neg_weightedLaplacian`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2303_10127

private lemma mulVec_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### 1. Consensus Orthogonal Projection and Orthonormal Basis Matrix -/

section ConsensusProjection

/-- Orthogonal projection `Π_n = I_n - n⁻¹ 1_n 1_nᵀ` onto the zero-sum subspace `1_n⊥`. -/
noncomputable def consensusProj (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) - ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ : V ↦ (1 : ℝ))

/-- Entrywise formula for `consensusProj V`. -/
theorem consensusProj_apply {V : Type*} [Fintype V] [DecidableEq V] (i j : V) :
    consensusProj V i j = (if i = j then 1 else 0) - (Fintype.card V : ℝ)⁻¹ := by
  simp [consensusProj, Matrix.one_apply]

/-- `consensusProj V` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_consensusProj (V : Type*) [Fintype V] [DecidableEq V] :
    (consensusProj V).IsHermitian := by
  ext i j
  simp [consensusProj_apply, eq_comm]

/-- Transpose of `consensusProj V` equals itself. -/
theorem transpose_consensusProj (V : Type*) [Fintype V] [DecidableEq V] :
    (consensusProj V)ᵀ = consensusProj V := by
  simpa using (isHermitian_consensusProj V).eq

/-- Action of `consensusProj V` on a vector `x : V → ℝ`: subtracts the mean of `x`. -/
theorem consensusProj_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) (i : V) :
    (consensusProj V *ᵥ x) i = x i - (Fintype.card V : ℝ)⁻¹ * ∑ j : V, x j := by
  simp only [consensusProj_apply, Matrix.mulVec, dotProduct, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]

/-- `consensusProj V` annihilates the all-ones vector `1` on any nonempty vertex set. -/
theorem consensusProj_mulVec_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    consensusProj V *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [consensusProj_mulVec_apply]

/-- `consensusProj V` fixes every vector orthogonal to `1`. -/
theorem consensusProj_mulVec_eq_self_of_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ℝ} (hx : ∑ j : V, x j = 0) :
    consensusProj V *ᵥ x = x := by
  ext i
  simp [consensusProj_mulVec_apply, hx]

/-- `consensusProj V` is idempotent: `Π_n * Π_n = Π_n`. -/
theorem consensusProj_mul_self (V : Type*) [Fintype V] [DecidableEq V] :
    consensusProj V * consensusProj V = consensusProj V := by
  ext i j
  simp only [Matrix.mul_apply, consensusProj_apply, sub_mul, mul_sub, ite_mul, mul_ite,
    one_mul, zero_mul, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  by_cases hcard : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact IsEmpty.elim ‹IsEmpty V› i
  · have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    by_cases hij : i = j <;> simp [hij] <;> field_simp [hc] <;> ring

/-- A full-row-rank matrix `R : Matrix m V ℝ` whose rows form an orthonormal basis of `1_n⊥`,
satisfying `R * Rᵀ = 1`, `Rᵀ * R = Π_n`, and `|m| + 1 = |V|`. -/
structure ConsensusBasisMatrix (V : Type*) (m : Type*)
    [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m] where
  /-- Matrix `R` of size `(n - 1) × n`. -/
  R : Matrix m V ℝ
  /-- Orthonormality of rows: `R * Rᵀ = I_{n-1}`. -/
  orthonormal_rows : R * Rᵀ = 1
  /-- Projection factorization: `Rᵀ * R = Π_n`. -/
  proj_eq : Rᵀ * R = consensusProj V
  /-- Row count equals `|V| - 1`. -/
  card_eq : Fintype.card m + 1 = Fintype.card V

namespace ConsensusBasisMatrix

variable {V m : Type*} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]
  (b : ConsensusBasisMatrix V m)

/-- `Rᵀ` is the Moore–Penrose pseudoinverse of `R` (`R† = Rᵀ`). -/
theorem isMoorePenroseInverse : Matrix.IsMoorePenroseInverse b.R b.Rᵀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc b.R * b.Rᵀ * b.R = (1 : Matrix m m ℝ) * b.R := by rw [b.orthonormal_rows]
      _ = b.R := Matrix.one_mul b.R
  · calc b.Rᵀ * b.R * b.Rᵀ = b.Rᵀ * (b.R * b.Rᵀ) := Matrix.mul_assoc _ _ _
      _ = b.Rᵀ * (1 : Matrix m m ℝ) := by rw [b.orthonormal_rows]
      _ = b.Rᵀ := Matrix.mul_one b.Rᵀ
  · rw [b.orthonormal_rows]
    exact Matrix.isHermitian_one
  · rw [b.proj_eq]
    exact isHermitian_consensusProj V

/-- `R *ᵥ 1 = 0`: every row of `R` sums to zero. -/
theorem mulVec_one : b.R *ᵥ (1 : V → ℝ) = 0 := by
  have hcard : 0 < Fintype.card V := by have := b.card_eq; omega
  have : Nonempty V := Fintype.card_pos_iff.mp hcard
  have hsq : (b.R *ᵥ (1 : V → ℝ)) ⬝ᵥ (b.R *ᵥ (1 : V → ℝ)) = 0 := by
    calc (b.R *ᵥ (1 : V → ℝ)) ⬝ᵥ (b.R *ᵥ (1 : V → ℝ))
      _ = (1 : V → ℝ) ⬝ᵥ (b.Rᵀ *ᵥ (b.R *ᵥ (1 : V → ℝ))) := mulVec_dotProduct b.R _ _
      _ = (1 : V → ℝ) ⬝ᵥ ((b.Rᵀ * b.R) *ᵥ (1 : V → ℝ)) := by rw [Matrix.mulVec_mulVec]
      _ = (1 : V → ℝ) ⬝ᵥ (consensusProj V *ᵥ (1 : V → ℝ)) := by rw [b.proj_eq]
      _ = 0 := by simp [consensusProj_mulVec_one]
  ext k
  have hle : (b.R *ᵥ (1 : V → ℝ)) k ^ 2 ≤
      ∑ i : m, (b.R *ᵥ (1 : V → ℝ)) i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hsum0 : ∑ i : m, (b.R *ᵥ (1 : V → ℝ)) i ^ 2 = 0 := by
    simpa [dotProduct, sq] using hsq
  have hsq_k : (b.R *ᵥ (1 : V → ℝ)) k ^ 2 = 0 :=
    le_antisymm (hle.trans_eq hsum0) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq_k

/-- `Rᵀ * R * A * Rᵀ * R = Π_n * A * Π_n`. -/
theorem transpose_mul_conj_mul (A : Matrix V V ℝ) :
    b.Rᵀ * (b.R * A * b.Rᵀ) * b.R = consensusProj V * A * consensusProj V := by
  calc b.Rᵀ * (b.R * A * b.Rᵀ) * b.R
    _ = (b.Rᵀ * b.R) * A * (b.Rᵀ * b.R) := by simp only [Matrix.mul_assoc]
    _ = consensusProj V * A * consensusProj V := by rw [b.proj_eq]

/-- Euclidean norm invariance `‖R *ᵥ x‖₂ = ‖Π_n *ᵥ x‖₂`. -/
theorem norm_mulVec_eq (x : V → ℝ) :
    ‖WithLp.toLp 2 (b.R *ᵥ x)‖ = ‖WithLp.toLp 2 (consensusProj V *ᵥ x)‖ := by
  have hsq1 : ‖WithLp.toLp 2 (b.R *ᵥ x)‖ ^ 2 = x ⬝ᵥ (consensusProj V *ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : ∑ i : m, ‖(b.R *ᵥ x) i‖ ^ 2 = (b.R *ᵥ x) ⬝ᵥ (b.R *ᵥ x) := by
      simp [dotProduct, sq]
    rw [hdot, mulVec_dotProduct b.R, Matrix.mulVec_mulVec, b.proj_eq]
  have hsq2 : ‖WithLp.toLp 2 (consensusProj V *ᵥ x)‖ ^ 2 = x ⬝ᵥ (consensusProj V *ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : ∑ i : V, ‖(consensusProj V *ᵥ x) i‖ ^ 2 =
        (consensusProj V *ᵥ x) ⬝ᵥ (consensusProj V *ᵥ x) := by
      simp [dotProduct, sq]
    rw [hdot, mulVec_dotProduct (consensusProj V), transpose_consensusProj,
      Matrix.mulVec_mulVec, consensusProj_mul_self]
  nlinarith [norm_nonneg (WithLp.toLp 2 (b.R *ᵥ x)),
    norm_nonneg (WithLp.toLp 2 (consensusProj V *ᵥ x))]

end ConsensusBasisMatrix

/-- Explicit construction of a `ConsensusBasisMatrix V (Fin (Fintype.card V - 1))` for any finite
vertex type `V` with `2 ≤ Fintype.card V`, using an orthonormal basis of `(ℝ ∙ 1)ᗮ`. -/
noncomputable def defaultConsensusBasisMatrix (V : Type*) [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    ConsensusBasisMatrix V (Fin (Fintype.card V - 1)) := by
  let u₁ : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have hu₁ : u₁ ≠ 0 := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    intro h
    exact one_ne_zero (congrFun (congrArg WithLp.ofLp h) v₀)
  let K : Submodule ℝ (EuclideanSpace ℝ V) := ℝ ∙ u₁
  have hfinK : Module.finrank ℝ K = 1 := finrank_span_singleton hu₁
  have hadd := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace, hfinK] at hadd
  have hfinKorth : Module.finrank ℝ Kᗮ = Fintype.card V - 1 := by omega
  let e : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ Kᗮ :=
    (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hfinKorth)
  let R : Matrix (Fin (Fintype.card V - 1)) V ℝ :=
    Matrix.of fun k i ↦ ((e k : EuclideanSpace ℝ V).ofLp i)
  have horth : R * Rᵀ = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Matrix.one_apply]
    have hinner : ⟪(e k : EuclideanSpace ℝ V), (e l : EuclideanSpace ℝ V)⟫_ℝ =
        ∑ i : V, ((e k : EuclideanSpace ℝ V).ofLp i) * ((e l : EuclideanSpace ℝ V).ofLp i) := by
      rw [PiLp.inner_apply]
      simp [mul_comm]
    rw [← hinner]
    change ⟪e k, e l⟫_ℝ = _
    rw [orthonormal_iff_ite.mp e.orthonormal]
  have hproj : Rᵀ * R = consensusProj V := by
    have hsymm : ∀ x : EuclideanSpace ℝ V,
        WithLp.toLp 2 ((Rᵀ * R) *ᵥ x.ofLp) = WithLp.toLp 2 (consensusProj V *ᵥ x.ofLp) := fun x ↦ by
      let x₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (consensusProj V *ᵥ x.ofLp)
      have hx₀_mem : x₀ ∈ Kᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [PiLp.inner_apply]
        have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsum0 : ∑ i : V, (x.ofLp i - (Fintype.card V : ℝ)⁻¹ * ∑ j : V, x.ofLp j) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]
        simp [x₀, consensusProj_mulVec_apply, u₁, ← Finset.sum_mul, hsum0]
      have hx_decomp : x = (((Fintype.card V : ℝ)⁻¹ * ∑ j : V, x.ofLp j) • u₁) + x₀ := by
        ext i; simp [x₀, u₁, consensusProj_mulVec_apply]
      have hinner_eq : ∀ k : Fin (Fintype.card V - 1),
          ⟪(e k : EuclideanSpace ℝ V), x⟫_ℝ = ⟪e k, ⟨x₀, hx₀_mem⟩⟫_ℝ := fun k ↦ by
        have horth_u₁ : ⟪(e k : EuclideanSpace ℝ V), u₁⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal
            (Submodule.mem_span_singleton_self u₁) (e k).2
        rw [hx_decomp, inner_add_right, real_inner_smul_right, horth_u₁, mul_zero, zero_add]
        rfl
      have hrepr : (∑ k : Fin (Fintype.card V - 1),
          ⟪e k, ⟨x₀, hx₀_mem⟩⟫_ℝ • (e k : EuclideanSpace ℝ V)) = x₀ := by
        have h1 := congrArg Subtype.val (e.sum_repr ⟨x₀, hx₀_mem⟩)
        simpa only [e.repr_apply_apply, Submodule.coe_sum, Submodule.coe_smul] using h1
      change WithLp.toLp 2 ((Rᵀ * R) *ᵥ x.ofLp) = x₀
      conv_rhs => rw [← hrepr]
      ext i
      have hsum_ofLp :
          (∑ k : Fin (Fintype.card V - 1),
            ⟪e k, ⟨x₀, hx₀_mem⟩⟫_ℝ • (e k : EuclideanSpace ℝ V)).ofLp i =
          ∑ k : Fin (Fintype.card V - 1),
            ⟪e k, ⟨x₀, hx₀_mem⟩⟫_ℝ * ((e k : EuclideanSpace ℝ V).ofLp i) := by
        simp [WithLp.ofLp_sum]
      rw [hsum_ofLp]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, R,
        Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hinner_eq k, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    ext i j
    have hvec := congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp i)
      (hsymm (WithLp.toLp 2 (Pi.single j 1)))
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hvec
    exact hvec
  refine ⟨R, horth, hproj, ?_⟩
  rw [Fintype.card_fin]
  omega

end ConsensusProjection

/-! ### 2. The `(ℓ₂, Π_n)` Consensus Seminorm and Seminormed Carrier -/

section ConsensusNorm

/-- Dedicated seminormed vector space carrier over `V → ℝ` equipped with the `(ℓ₂, Π_n)`
consensus seminorm `‖Π_n x‖₂`, whose kernel is `span(1)`. -/
@[ext]
structure ConsensusSpace (V : Type*) where
  /-- Underlying phase/state vector in `V → ℝ`. -/
  val : V → ℝ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `(ℓ₂, Π_n)` consensus seminorm `‖x‖_{2,Π_n} = ‖Π_n x‖₂` on `V → ℝ`. -/
noncomputable def consensusNorm (x : V → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (consensusProj V *ᵥ x)‖

instance instZeroConsensusSpace : Zero (ConsensusSpace V) := ⟨⟨0⟩⟩
instance instAddConsensusSpace : Add (ConsensusSpace V) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNegConsensusSpace : Neg (ConsensusSpace V) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSubConsensusSpace : Sub (ConsensusSpace V) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulConsensusSpace {R : Type*} [SMul R (V → ℝ)] :
    SMul R (ConsensusSpace V) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance instAddCommGroupConsensusSpace : AddCommGroup (ConsensusSpace V) :=
  Function.Injective.addCommGroup ConsensusSpace.val
    (fun _ _ ↦ ConsensusSpace.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleConsensusSpace : Module ℝ (ConsensusSpace V) :=
  Function.Injective.module ℝ
    { toFun := ConsensusSpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ConsensusSpace.ext) (fun _ _ ↦ rfl)

/-- Linear map `x ↦ WithLp.toLp 2 (consensusProj W *ᵥ x.val)` inducing the consensus seminorm. -/
noncomputable def consensusProjLinearMap (W : Type*) [Fintype W] [DecidableEq W] :
    ConsensusSpace W →ₗ[ℝ] EuclideanSpace ℝ W where
  toFun x := WithLp.toLp 2 (consensusProj W *ᵥ x.val)
  map_add' x y := by
    have hval : (x + y).val = x.val + y.val := rfl
    ext i; simp [hval, Matrix.mulVec_add]
  map_smul' r x := by
    have hval : (r • x).val = r • x.val := rfl
    ext i; simp [hval, Matrix.mulVec_smul]

noncomputable instance instSeminormedAddCommGroupConsensusSpace :
    SeminormedAddCommGroup (ConsensusSpace V) :=
  { instAddCommGroupConsensusSpace with
    norm := fun x ↦ consensusNorm x.val
    dist := fun x y ↦ consensusNorm (x.val - y.val)
    dist_self := fun x ↦ by
      change ‖WithLp.toLp 2 (consensusProj V *ᵥ (x.val - x.val))‖ = 0
      simp
    dist_comm := fun x y ↦ by
      change ‖WithLp.toLp 2 (consensusProj V *ᵥ (x.val - y.val))‖ =
        ‖WithLp.toLp 2 (consensusProj V *ᵥ (y.val - x.val))‖
      rw [← neg_sub, Matrix.mulVec_neg]
      exact norm_neg (WithLp.toLp 2 (consensusProj V *ᵥ (y.val - x.val)))
    dist_triangle := fun x y z ↦ by
      change ‖consensusProjLinearMap V (x - z)‖ ≤
        ‖consensusProjLinearMap V (x - y)‖ + ‖consensusProjLinearMap V (y - z)‖
      rw [show x - z = (x - y) + (y - z) by abel, map_add]
      exact norm_add_le _ _
    edist_dist := fun x y ↦ by
      dsimp only [consensusNorm]
      exact (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm
    dist_eq := fun x y ↦ by
      change ‖WithLp.toLp 2 (consensusProj V *ᵥ (x.val - y.val))‖ =
        ‖WithLp.toLp 2 (consensusProj V *ᵥ (-x.val + y.val))‖
      rw [show x.val - y.val = -(-x.val + y.val) by abel, Matrix.mulVec_neg]
      exact norm_neg (WithLp.toLp 2 (consensusProj V *ᵥ (-x.val + y.val))) }

noncomputable instance instNormedSpaceConsensusSpace :
    NormedSpace ℝ (ConsensusSpace V) :=
  { instModuleConsensusSpace with
    norm_smul_le := fun r x ↦ by
      change ‖consensusProjLinearMap V (r • x)‖ ≤ ‖r‖ * ‖consensusProjLinearMap V x‖
      rw [map_smul]
      exact norm_smul_le r _ }

/-- Norm on `ConsensusSpace V` equals `consensusNorm x.val`. -/
theorem norm_consensusSpace_eq (x : ConsensusSpace V) :
    ‖x‖ = consensusNorm x.val := rfl

/-- Kernel characterization: `consensusNorm x = 0` if and only if `x` is a uniform shift `c • 1`. -/
theorem consensusNorm_eq_zero_iff [Nonempty V] (x : V → ℝ) :
    consensusNorm x = 0 ↔ ∃ c : ℝ, x = c • (1 : V → ℝ) := by
  rw [consensusNorm, norm_eq_zero]
  constructor
  · intro h
    refine ⟨(Fintype.card V : ℝ)⁻¹ * ∑ j : V, x j, ?_⟩
    ext i
    have hi : (consensusProj V *ᵥ x) i = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) i
    rw [consensusProj_mulVec_apply, sub_eq_zero] at hi
    simpa [mul_comm] using hi
  · rintro ⟨c, rfl⟩
    ext i
    simp [Matrix.mulVec_smul, consensusProj_mulVec_one]

/-- For any `b : ConsensusBasisMatrix V m`, `consensusNorm x = ‖R *ᵥ x‖₂`. -/
theorem consensusNorm_eq_norm_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (b : ConsensusBasisMatrix V m) (x : V → ℝ) :
    consensusNorm x = ‖WithLp.toLp 2 (b.R *ᵥ x)‖ :=
  (b.norm_mulVec_eq x).symm

private lemma consensusNorm_mulVec_le
    (A : Matrix V V ℝ) (hA1 : A *ᵥ (1 : V → ℝ) = 0) (v : V → ℝ) :
    consensusNorm (A *ᵥ v) ≤ ‖Matrix.toLpCLM 2 A‖ * consensusNorm v := by
  rw [consensusNorm, consensusNorm]
  have hcomm : consensusProj V *ᵥ (A *ᵥ v) =
      consensusProj V *ᵥ (A *ᵥ (consensusProj V *ᵥ v)) := by
    have hdecomp : v = consensusProj V *ᵥ v +
        ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, v j) • (1 : V → ℝ) := by
      ext j; simp [consensusProj_mulVec_apply]
    conv_lhs => rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, hA1, smul_zero, add_zero]
  have hproj_le : ∀ y : V → ℝ,
      ‖WithLp.toLp 2 (consensusProj V *ᵥ y)‖ ≤ ‖WithLp.toLp 2 y‖ := fun y ↦ by
    have hproj_sq : (consensusProj V *ᵥ y) ⬝ᵥ (consensusProj V *ᵥ y) =
        y ⬝ᵥ (consensusProj V *ᵥ y) := by
      rw [mulVec_dotProduct (consensusProj V), transpose_consensusProj,
        Matrix.mulVec_mulVec, consensusProj_mul_self]
    have hsq1 : ‖WithLp.toLp 2 (consensusProj V *ᵥ y)‖ ^ 2 =
        y ⬝ᵥ (consensusProj V *ᵥ y) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hdot : ∑ i : V, ‖(consensusProj V *ᵥ y) i‖ ^ 2 =
          (consensusProj V *ᵥ y) ⬝ᵥ (consensusProj V *ᵥ y) := by simp [dotProduct, sq]
      rw [hdot, hproj_sq]
    have hrem : 0 ≤ (y - consensusProj V *ᵥ y) ⬝ᵥ (y - consensusProj V *ᵥ y) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hrem_expand : (y - consensusProj V *ᵥ y) ⬝ᵥ (y - consensusProj V *ᵥ y) =
        y ⬝ᵥ y - y ⬝ᵥ (consensusProj V *ᵥ y) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hproj_sq]
      have hsymm : (consensusProj V *ᵥ y) ⬝ᵥ y = y ⬝ᵥ (consensusProj V *ᵥ y) :=
        dotProduct_comm _ _
      linarith
    have hysq : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (consensusProj V *ᵥ y)),
      norm_nonneg (WithLp.toLp 2 y)]
  rw [hcomm]
  have hop : ‖WithLp.toLp 2 (A *ᵥ (consensusProj V *ᵥ v))‖ ≤
      ‖Matrix.toLpCLM 2 A‖ * ‖WithLp.toLp 2 (consensusProj V *ᵥ v)‖ := by
    simpa [Matrix.toLpCLM_apply] using
      (Matrix.toLpCLM 2 A).le_opNorm (WithLp.toLp 2 (consensusProj V *ᵥ v))
  exact (hproj_le _).trans hop

/-- Continuous linear endomorphism on `ConsensusSpace V` induced by a matrix `A` satisfying
`A *ᵥ 1 = 0`. -/
noncomputable def toConsensusCLM (A : Matrix V V ℝ) (hA1 : A *ᵥ (1 : V → ℝ) = 0) :
    ConsensusSpace V →L[ℝ] ConsensusSpace V :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨A *ᵥ x.val⟩
      map_add' := fun x y ↦ by
        have hval : (x + y).val = x.val + y.val := rfl
        ext i; simp [hval, Matrix.mulVec_add]; rfl
      map_smul' := fun r x ↦ by
        have hval : (r • x).val = r • x.val := rfl
        ext i; simp [hval, Matrix.mulVec_smul]; rfl }
    ‖Matrix.toLpCLM 2 A‖
    (fun x ↦ consensusNorm_mulVec_le A hA1 x.val)

end ConsensusNorm

/-! ### 3. Consensus Logarithmic Seminorm `μ_{2,Π_n}` -/

section ConsensusLogNorm

variable {V m : Type*} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]

/-- The `(ℓ₂, Π_n)` consensus logarithmic seminorm `μ_{2,Π_n}(A)`, defined variationally as
`inf {c : ℝ | (2c Π_n - (Π_n A Π_n + Π_n Aᵀ Π_n)) ⪰ 0}` (`\label{eq:l2-log-seminorm2}`). -/
noncomputable def consensusLogNorm (A : Matrix V V ℝ) : ℝ :=
  sInf {c : ℝ | ((2 * c) • consensusProj V -
    (consensusProj V * A * consensusProj V + consensusProj V * Aᵀ * consensusProj V)).PosSemidef}

/-- Bridge between `PosSemidef` of `(2c) • 1 - (R A Rᵀ + (R A Rᵀ)ᵀ)` and
`(2c) • Π_n - (Π_n A Π_n + Π_n Aᵀ Π_n)` for any `b : ConsensusBasisMatrix V m`. -/
theorem ConsensusBasisMatrix.posSemidef_reduced_iff (b : ConsensusBasisMatrix V m)
    (A : Matrix V V ℝ) (c : ℝ) :
    ((2 * c) • (1 : Matrix m m ℝ) - (b.R * A * b.Rᵀ + (b.R * A * b.Rᵀ)ᵀ)).PosSemidef ↔
      ((2 * c) • consensusProj V -
        (consensusProj V * A * consensusProj V +
          consensusProj V * Aᵀ * consensusProj V)).PosSemidef := by
  let M : Matrix m m ℝ := (2 * c) • (1 : Matrix m m ℝ) - (b.R * A * b.Rᵀ + (b.R * A * b.Rᵀ)ᵀ)
  have hHermM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [M, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add, add_comm]
  have hconj : b.Rᵀ * M * b.R = (2 * c) • consensusProj V -
      (consensusProj V * A * consensusProj V + consensusProj V * Aᵀ * consensusProj V) := by
    simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, b.proj_eq]
    have h1 : b.Rᵀ * (b.R * A * b.Rᵀ) * b.R = consensusProj V * A * consensusProj V :=
      b.transpose_mul_conj_mul A
    have h2 : b.Rᵀ * (b.R * A * b.Rᵀ)ᵀ * b.R = consensusProj V * Aᵀ * consensusProj V := by
      have htr : (b.R * A * b.Rᵀ)ᵀ = b.R * Aᵀ * b.Rᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [htr, b.transpose_mul_conj_mul Aᵀ]
    rw [h1, h2]
  have hHermR : (b.Rᵀ * M * b.R).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      show Mᵀ = M by simpa using hHermM.eq, Matrix.mul_assoc]
  have hquad_id : ∀ v : V → ℝ,
      v ⬝ᵥ ((b.Rᵀ * M * b.R) *ᵥ v) = (b.R *ᵥ v) ⬝ᵥ (M *ᵥ (b.R *ᵥ v)) := fun v ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← mulVec_dotProduct b.R]
  rw [← hconj, Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    and_iff_right hHermM, and_iff_right hHermR]
  constructor
  · intro hM v
    simpa only [star_trivial, hquad_id v] using hM (b.R *ᵥ v)
  · intro hR y
    have hy : b.R *ᵥ (b.Rᵀ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, b.orthonormal_rows, Matrix.one_mulVec]
    have hq := hR (b.Rᵀ *ᵥ y)
    simp only [star_trivial, hquad_id, hy] at hq
    exact hq

/-- **Reduction to Euclidean logarithmic norm (`\label{eq:n2sn}`)**:
`μ_{2,Π_n}(A) = μ_2(R A Rᵀ)` for any orthonormal basis matrix `R` of `1_n⊥`. -/
theorem consensusLogNorm_eq_lpLogNorm [Nonempty m] (b : ConsensusBasisMatrix V m)
    (A : Matrix V V ℝ) :
    consensusLogNorm A = Matrix.lpLogNorm 2 (b.R * A * b.Rᵀ) := by
  rw [consensusLogNorm, ← Matrix.weightedLogNorm_one_eq_lpLogNorm_two]
  have hset :
      {c : ℝ | ((2 * c) • consensusProj V -
        (consensusProj V * A * consensusProj V +
          consensusProj V * Aᵀ * consensusProj V)).PosSemidef} =
      {c : ℝ | ((2 * c) • (1 : Matrix m m ℝ) -
        (b.R * A * b.Rᵀ + (b.R * A * b.Rᵀ)ᵀ)).PosSemidef} := by
    ext c; exact (b.posSemidef_reduced_iff A c).symm
  rw [hset]
  have hleast := Matrix.PosDef.isLeast_weightedLogNorm (Matrix.PosDef.one (n := m)) (b.R * A * b.Rᵀ)
  have hset2 :
      {c : ℝ | ((2 * c) • (1 : Matrix m m ℝ) - (b.R * A * b.Rᵀ + (b.R * A * b.Rᵀ)ᵀ)).PosSemidef} =
      {c : ℝ | (1 : Matrix m m ℝ) * (b.R * A * b.Rᵀ) + (b.R * A * b.Rᵀ)ᵀ * (1 : Matrix m m ℝ) ≤
        (2 * c) • (1 : Matrix m m ℝ)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Matrix.one_mul, Matrix.mul_one]
    exact (Matrix.le_iff).symm
  rw [hset2]
  exact hleast.csInf_eq

/-- **Largest eigenvalue characterization (`\label{eq:l2-log-seminorm1}`)**:
`μ_{2,Π_n}(A) = λ_{\max}(R \frac{A + Aᵀ}{2} Rᵀ)`. -/
theorem consensusLogNorm_eq_half_maxEigenvalue [Nonempty m] (b : ConsensusBasisMatrix V m)
    (A : Matrix V V ℝ) :
    consensusLogNorm A =
      (1 / 2 : ℝ) * (Matrix.isHermitian_add_transpose (b.R * A * b.Rᵀ)).maxEigenvalue := by
  rw [consensusLogNorm_eq_lpLogNorm b A, Matrix.lpLogNorm_two_eq_half_maxEigenvalue]

/-- **LMI characterization for zero-row-sum matrices (`\label{eq:l2-log-seminorm2}`)**:
when `A *ᵥ 1 = 0`, `μ_{2,Π_n}(A) ≤ c ↔ ((2c) Π_n - (Π_n A + Aᵀ Π_n)) ⪰ 0`. -/
theorem consensusLogNorm_le_iff_posSemidef (hcard : 2 ≤ Fintype.card V)
    {A : Matrix V V ℝ} (hA1 : A *ᵥ (1 : V → ℝ) = 0) (c : ℝ) :
    consensusLogNorm A ≤ c ↔
      ((2 * c) • consensusProj V - (consensusProj V * A + Aᵀ * consensusProj V)).PosSemidef := by
  let b := defaultConsensusBasisMatrix V hcard
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  have hproj_A : consensusProj V * A * consensusProj V = consensusProj V * A := by
    ext i j
    have hrow : ∑ k : V, (consensusProj V * A) i k = 0 := by
      have h1 : ((consensusProj V * A) *ᵥ (1 : V → ℝ)) i = 0 := by
        rw [← Matrix.mulVec_mulVec, hA1, Matrix.mulVec_zero, Pi.zero_apply]
      simpa [Matrix.mulVec, dotProduct] using h1
    rw [Matrix.mul_apply]
    simp only [consensusProj_apply, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum : ∑ x : V, (consensusProj V * A) i x * (Fintype.card V : ℝ)⁻¹ =
        (∑ x : V, (consensusProj V * A) i x) * (Fintype.card V : ℝ)⁻¹ :=
      (Finset.sum_mul _ _ _).symm
    rw [hsum, hrow, zero_mul, sub_zero]
  have hproj_AT : consensusProj V * Aᵀ * consensusProj V = Aᵀ * consensusProj V := by
    have htr := congrArg Matrix.transpose hproj_A
    simpa [Matrix.transpose_mul, transpose_consensusProj, Matrix.mul_assoc] using htr
  rw [consensusLogNorm_eq_lpLogNorm b A, ← Matrix.weightedLogNorm_one_eq_lpLogNorm_two,
    Matrix.PosDef.one.weightedLogNorm_le_iff_posSemidef]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [b.posSemidef_reduced_iff, hproj_A, hproj_AT]

/-- **Subadditivity (`\label{eq:subadd}`)**: `μ_{2,Π_n}(A + B) ≤ μ_{2,Π_n}(A) + μ_{2,Π_n}(B)`. -/
theorem consensusLogNorm_add_le (hcard : 2 ≤ Fintype.card V) (A B : Matrix V V ℝ) :
    consensusLogNorm (A + B) ≤ consensusLogNorm A + consensusLogNorm B := by
  let b := defaultConsensusBasisMatrix V hcard
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  rw [consensusLogNorm_eq_lpLogNorm b, consensusLogNorm_eq_lpLogNorm b,
    consensusLogNorm_eq_lpLogNorm b, Matrix.mul_add, Matrix.add_mul, Matrix.lpLogNorm_def,
    Matrix.lpLogNorm_def, Matrix.lpLogNorm_def, Matrix.toLpCLM_add]
  exact ContinuousLinearMap.logNorm_add_le _ _

/-- **Positive homogeneity (`\label{eq:logsemi-prop}`)**: `μ_{2,Π_n}(α • A) = α * μ_{2,Π_n}(A)`
for `0 ≤ α`. -/
theorem consensusLogNorm_smul_of_nonneg (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix V V ℝ) :
    consensusLogNorm (α • A) = α * consensusLogNorm A := by
  let b := defaultConsensusBasisMatrix V hcard
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  rw [consensusLogNorm_eq_lpLogNorm b, consensusLogNorm_eq_lpLogNorm b, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.lpLogNorm_def, Matrix.lpLogNorm_def, Matrix.toLpCLM_smul]
  exact ContinuousLinearMap.logNorm_smul_of_nonneg hα _

/-- Operator seminorm identity `‖I + h A‖_{2,Π_n} = ‖I + h (R A Rᵀ)‖₂` for zero-row-sum `A`. -/
theorem opNorm_one_add_smul_toConsensusCLM_eq (hcard : 2 ≤ Fintype.card V)
    {A : Matrix V V ℝ} (hA1 : A *ᵥ (1 : V → ℝ) = 0) (h : ℝ) :
    ‖(1 : ConsensusSpace V →L[ℝ] ConsensusSpace V) + h • toConsensusCLM A hA1‖ =
    ‖(1 : EuclideanSpace ℝ (Fin (Fintype.card V - 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card V - 1))) +
      h • Matrix.toLpCLM 2 ((defaultConsensusBasisMatrix V hcard).R * A *
        (defaultConsensusBasisMatrix V hcard).Rᵀ)‖ := by
  let b := defaultConsensusBasisMatrix V hcard
  have hkey : ∀ x : ConsensusSpace V,
      ‖((1 : ConsensusSpace V →L[ℝ] ConsensusSpace V) + h • toConsensusCLM A hA1) x‖ =
      ‖((1 : EuclideanSpace ℝ (Fin (Fintype.card V - 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (Fintype.card V - 1))) +
        h • Matrix.toLpCLM 2 (b.R * A * b.Rᵀ)) (WithLp.toLp 2 (b.R *ᵥ x.val))‖ := fun x ↦ by
    rw [norm_consensusSpace_eq, consensusNorm_eq_norm_mulVec b]
    congr 1
    ext k
    have hdecomp : x.val = b.Rᵀ *ᵥ (b.R *ᵥ x.val) +
        ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, x.val j) • (1 : V → ℝ) := by
      rw [Matrix.mulVec_mulVec, b.proj_eq]
      ext j; simp [consensusProj_mulVec_apply]
    have hAx : A *ᵥ x.val = A *ᵥ (b.Rᵀ *ᵥ (b.R *ᵥ x.val)) := by
      conv_lhs => rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, hA1, smul_zero, add_zero]
    have hval_lhs :
        (((1 : ConsensusSpace V →L[ℝ] ConsensusSpace V) + h • toConsensusCLM A hA1) x).val =
        x.val + h • (A *ᵥ x.val) := rfl
    rw [hval_lhs, Matrix.mulVec_add, Matrix.mulVec_smul, hAx, Matrix.mulVec_mulVec]
    simp [Matrix.toLpCLM_apply, Matrix.mul_assoc]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hkey x, norm_consensusSpace_eq, consensusNorm_eq_norm_mulVec b]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    let x : ConsensusSpace V := ⟨b.Rᵀ *ᵥ y.ofLp⟩
    have hRx : WithLp.toLp 2 (b.R *ᵥ x.val) = y := by
      ext k; simp [x, Matrix.mulVec_mulVec, b.orthonormal_rows]
    have hnx : ‖x‖ = ‖WithLp.toLp 2 (b.R *ᵥ x.val)‖ := by
      rw [norm_consensusSpace_eq, consensusNorm_eq_norm_mulVec b]
    rw [← hRx, ← hkey x, ← hnx]
    exact (1 + h • toConsensusCLM A hA1).le_opNorm x

/-- Bridge to `ContinuousLinearMap.logNorm` on `ConsensusSpace V` when `A *ᵥ 1 = 0`. -/
theorem logNorm_toConsensusCLM_eq (hcard : 2 ≤ Fintype.card V)
    {A : Matrix V V ℝ} (hA1 : A *ᵥ (1 : V → ℝ) = 0) :
    (toConsensusCLM A hA1).logNorm = consensusLogNorm A := by
  let b := defaultConsensusBasisMatrix V hcard
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  rw [consensusLogNorm_eq_lpLogNorm b A, Matrix.lpLogNorm_def,
    ContinuousLinearMap.logNorm_eq_sInf, ContinuousLinearMap.logNorm_eq_sInf]
  have h0 := opNorm_one_add_smul_toConsensusCLM_eq hcard hA1 0
  simp only [zero_smul, add_zero] at h0
  congr 1; ext r; simp only [Set.mem_image]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  rw [opNorm_one_add_smul_toConsensusCLM_eq hcard hA1 h, h0]

/-- **Right-derivative definition (`\label{eq:logseminorm}`, Eq. 13)**:
`μ_{2,Π_n}(A) = lim_{h → 0⁺} (‖I + h A‖_{2,Π_n} - 1) / h` when `A *ᵥ 1 = 0` and `2 ≤ |V|`. -/
theorem tendsto_div_norm_one_add_smul_sub_one_consensusLogNorm (hcard : 2 ≤ Fintype.card V)
    {A : Matrix V V ℝ} (hA1 : A *ᵥ (1 : V → ℝ) = 0) :
    Filter.Tendsto
      (fun h : ℝ ↦ (‖(1 : ConsensusSpace V →L[ℝ] ConsensusSpace V) +
        h • toConsensusCLM A hA1‖ - 1) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (consensusLogNorm A)) := by
  let b := defaultConsensusBasisMatrix V hcard
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  rw [consensusLogNorm_eq_lpLogNorm b A, Matrix.lpLogNorm_def]
  have hlim := ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT
    (Matrix.toLpCLM 2 (b.R * A * b.Rᵀ))
  refine hlim.congr fun h ↦ ?_
  rw [opNorm_one_add_smul_toConsensusCLM_eq hcard hA1 h]

/-- **Operator-seminorm upper bound (`main.tex:321`, Eq. 16)**:
`μ_{2,Π_n}(A) ≤ ‖A‖_{2,Π_n}` for any zero-row-sum matrix `A` when `2 ≤ |V|`. -/
theorem consensusLogNorm_le_opNorm (hcard : 2 ≤ Fintype.card V)
    {A : Matrix V V ℝ} (hA1 : A *ᵥ (1 : V → ℝ) = 0) :
    consensusLogNorm A ≤ ‖toConsensusCLM A hA1‖ := by
  let T := toConsensusCLM A hA1
  rw [← logNorm_toConsensusCLM_eq hcard hA1]
  exact ContinuousLinearMap.logNorm_le_norm T

/-- **Exact LMI minimum characterization (`\label{eq:l2-log-seminorm2}`, Eq. 19)**:
`μ_{2,Π_n}(A)` is the least `b : ℝ` such that `Π_n A + Aᵀ Π_n ≤ (2 b) Π_n` when `A *ᵥ 1 = 0`. -/
theorem consensusLogNorm_isLeast_lmi (hcard : 2 ≤ Fintype.card V)
    {A : Matrix V V ℝ} (hA1 : A *ᵥ (1 : V → ℝ) = 0) :
    IsLeast
      {b : ℝ | consensusProj V * A + Aᵀ * consensusProj V ≤ (2 * b) • consensusProj V}
      (consensusLogNorm A) := by
  refine ⟨?_, ?_⟩
  · change ((2 * consensusLogNorm A) • consensusProj V -
      (consensusProj V * A + Aᵀ * consensusProj V)).PosSemidef
    exact (consensusLogNorm_le_iff_posSemidef hcard hA1 (consensusLogNorm A)).mp le_rfl
  · intro b hb
    exact (consensusLogNorm_le_iff_posSemidef hcard hA1 b).mpr hb

/-- **Laplacian consensus logarithmic seminorm identity (`\label{eq:muL}`)**:
`μ_{2,Π_n}(-L_G) = -λ_2(L_G)` for any connected positively weighted graph on at least two
vertices. -/
theorem consensusLogNorm_neg_weightedLaplacian {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    consensusLogNorm (-weightedLaplacian w) = -algebraicConnectivity hw hcard := by
  have hHermL : (weightedLaplacian w).IsHermitian := isHermitian_weightedLaplacian hw
  have hL1 : (-weightedLaplacian w) *ᵥ (1 : V → ℝ) = 0 := by
    rw [Matrix.neg_mulVec, weightedLaplacian_mulVec_one hw, neg_zero]
  have hLT : (weightedLaplacian w)ᵀ = weightedLaplacian w := by simpa using hHermL.eq
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
  let r₀ : V := e i₀.rev
  let r₁ : V := e i₁.rev
  have heig0 : Matrix.IsHermitian.eigenvalues hHermL r₀ = 0 := by
    rw [show r₀ = e i₀.rev from rfl, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hHermL,
      ← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ hHermL, Fin.rev_rev]
    exact eigenvaluesInc_weightedLaplacian_zero hw (by omega)
  have heig1 : Matrix.IsHermitian.eigenvalues hHermL r₁ = algebraicConnectivity hw hcard := by
    rw [show r₁ = e i₁.rev from rfl, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hHermL,
      ← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ hHermL, Fin.rev_rev]
    rfl
  let eigB := Matrix.IsHermitian.eigenvectorBasis hHermL
  have heigB_apply : ∀ r : V,
      Matrix.toEuclideanLin (weightedLaplacian w) (eigB r) =
        Matrix.IsHermitian.eigenvalues hHermL r • eigB r := fun r ↦ by
    ext j
    simpa [eigB, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrFun (Matrix.IsHermitian.mulVec_eigenvectorBasis hHermL r) j
  have hv₀_const : ∀ i j : V, (eigB r₀).ofLp i = (eigB r₀).ofLp j := by
    have hLv0 : weightedLaplacian w *ᵥ (eigB r₀).ofLp = 0 := by
      simpa [eigB, heig0] using Matrix.IsHermitian.mulVec_eigenvectorBasis hHermL r₀
    exact (weightedLaplacian_mulVec_eq_zero_iff_const hw hconn _).mp hLv0
  refine le_antisymm ?_ ?_
  · rw [consensusLogNorm_le_iff_posSemidef hcard hL1]
    have hHerm : ((2 * -algebraicConnectivity hw hcard) • consensusProj V -
        (consensusProj V * -weightedLaplacian w +
          (-weightedLaplacian w)ᵀ * consensusProj V)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
        transpose_consensusProj, add_comm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
    intro v
    set u := consensusProj V *ᵥ v
    have hu_sum : ∑ j : V, u j = 0 := by
      have hdot : u ⬝ᵥ (1 : V → ℝ) = 0 := by
        rw [mulVec_dotProduct (consensusProj V), transpose_consensusProj,
          consensusProj_mulVec_one, dotProduct_zero]
      simpa [dotProduct] using hdot
    have hu_proj : consensusProj V *ᵥ u = u := consensusProj_mulVec_eq_self_of_sum_eq_zero hu_sum
    have hquad : star v ⬝ᵥ (((2 * -algebraicConnectivity hw hcard) • consensusProj V -
        (consensusProj V * -weightedLaplacian w +
          (-weightedLaplacian w)ᵀ * consensusProj V)) *ᵥ v) =
        2 * (u ⬝ᵥ (weightedLaplacian w *ᵥ u) - algebraicConnectivity hw hcard * (u ⬝ᵥ u)) := by
      have h1 : v ⬝ᵥ (consensusProj V *ᵥ v) = u ⬝ᵥ u := by
        calc v ⬝ᵥ (consensusProj V *ᵥ v)
          _ = v ⬝ᵥ (consensusProj V *ᵥ u) := by rw [hu_proj]
          _ = (consensusProj V *ᵥ v) ⬝ᵥ u := by
              rw [mulVec_dotProduct (consensusProj V), transpose_consensusProj]
          _ = u ⬝ᵥ u := rfl
      have hLu : weightedLaplacian w *ᵥ u = weightedLaplacian w *ᵥ v := by
        have hdecomp : v = u + ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, v j) • (1 : V → ℝ) := by
          ext j; simp [u, consensusProj_mulVec_apply]
        conv_rhs => rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul,
          weightedLaplacian_mulVec_one hw, smul_zero, add_zero]
      have h2 : v ⬝ᵥ ((consensusProj V * -weightedLaplacian w) *ᵥ v) =
          -(u ⬝ᵥ (weightedLaplacian w *ᵥ u)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg,
          dotProduct_comm, mulVec_dotProduct (consensusProj V), transpose_consensusProj, ← hLu,
          dotProduct_comm]
      have h3 : v ⬝ᵥ (((-weightedLaplacian w)ᵀ * consensusProj V) *ᵥ v) =
          -(u ⬝ᵥ (weightedLaplacian w *ᵥ u)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.transpose_neg, hLT, Matrix.neg_mulVec,
          dotProduct_neg, dotProduct_comm, mulVec_dotProduct (weightedLaplacian w), hLT, ← hLu,
          dotProduct_comm]
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, h1, h2, h3]
      ring
    rw [hquad]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have horth_r₀ : ⟪eigB r₀, WithLp.toLp 2 u⟫_ℝ = 0 := by
      have hsum : ∑ j : V, ⟪(eigB r₀).ofLp j, u j⟫_ℝ =
          (eigB r₀).ofLp v₀ * ∑ j : V, u j := by
        simp only [RCLike.inner_apply, conj_trivial, hv₀_const _ v₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [PiLp.inner_apply]
      change ∑ j : V, ⟪(eigB r₀).ofLp j, u j⟫_ℝ = 0
      rw [hsum, hu_sum, mul_zero]
    have hparseval_u : ∑ r : V, ⟪eigB r, WithLp.toLp 2 u⟫_ℝ ^ 2 = u ⬝ᵥ u := by
      have hp : ‖eigB.repr (WithLp.toLp 2 u)‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 :=
        congrArg (· ^ 2) (eigB.repr.norm_map (WithLp.toLp 2 u))
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hp
      simp only [Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply] at hp
      have hrhs : ∑ i : V, (WithLp.toLp 2 u).ofLp i ^ 2 = u ⬝ᵥ u := by
        simp [dotProduct, sq]
      linarith
    have hparseval_Lu :
        ∑ r : V, Matrix.IsHermitian.eigenvalues hHermL r * ⟪eigB r, WithLp.toLp 2 u⟫_ℝ ^ 2 =
          u ⬝ᵥ (weightedLaplacian w *ᵥ u) := by
      have hlin : ⟪WithLp.toLp 2 u,
          Matrix.toEuclideanLin (weightedLaplacian w) (WithLp.toLp 2 u)⟫_ℝ =
          u ⬝ᵥ (weightedLaplacian w *ᵥ u) := by
        rw [PiLp.inner_apply]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
          dotProduct, mul_comm]
      rw [← hlin]
      have hrepr := eigB.sum_repr (WithLp.toLp 2 u)
      have hLrepr : Matrix.toEuclideanLin (weightedLaplacian w) (WithLp.toLp 2 u) =
          ∑ r : V, (eigB.repr (WithLp.toLp 2 u)).ofLp r •
            (Matrix.IsHermitian.eigenvalues hHermL r • eigB r) := by
        conv_lhs => rw [← hrepr, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, heigB_apply r]
      rw [hLrepr, inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (eigB r),
        OrthonormalBasis.repr_apply_apply]
      ring
    rw [← hparseval_Lu, ← hparseval_u, Finset.mul_sum]
    have hsum_le : ∑ r : V,
        algebraicConnectivity hw hcard * ⟪eigB r, WithLp.toLp 2 u⟫_ℝ ^ 2 ≤
        ∑ r : V, Matrix.IsHermitian.eigenvalues hHermL r * ⟪eigB r, WithLp.toLp 2 u⟫_ℝ ^ 2 := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      by_cases hr : r = r₀
      · subst hr; simp [horth_r₀]
      · have hk_ne : (e.symm r).rev ≠ i₀ := by
          intro h
          apply hr
          have h1 : e.symm r = e.symm r₀ := by
            have h2 := congrArg Fin.rev h
            simpa [r₀] using h2
          exact e.symm.injective h1
        have hk_ge : (1 : ℕ) ≤ (e.symm r).rev.1 := by
          have hne0 : (e.symm r).rev.1 ≠ 0 := fun h ↦ hk_ne (Fin.ext h)
          omega
        have heig_ge :
            algebraicConnectivity hw hcard ≤ Matrix.IsHermitian.eigenvalues hHermL r := by
          have hr_eq : r = e (e.symm r) := (e.apply_symm_apply r).symm
          rw [hr_eq, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hHermL,
            ← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ hHermL]
          exact Matrix.IsHermitian.eigenvaluesInc_mono hHermL (Fin.mk_le_mk.mpr hk_ge)
        exact mul_le_mul_of_nonneg_right heig_ge (sq_nonneg _)
    linarith
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    let v₁ : V → ℝ := (eigB r₁).ofLp
    have hv₁_norm : v₁ ⬝ᵥ v₁ = 1 := by
      have hn := eigB.norm_eq_one r₁
      have hsq : ‖eigB r₁‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [v₁, dotProduct, sq] using hsq
    have hv₀_ne : (eigB r₀).ofLp v₀ ≠ 0 := by
      intro h0
      have hn := eigB.norm_eq_one r₀
      have hzero : eigB r₀ = 0 := by ext j; simp [hv₀_const j v₀, h0]
      rw [hzero, norm_zero] at hn
      exact zero_ne_one hn
    have hv₁_sum : ∑ j : V, v₁ j = 0 := by
      have horth := orthonormal_iff_ite.mp eigB.orthonormal r₀ r₁
      have hne : r₀ ≠ r₁ := by
        intro h
        have hidx := congrArg Fin.val (e.injective h)
        simp only [Fin.val_rev, i₀, i₁] at hidx
        omega
      simp only [hne, ↓reduceIte] at horth
      have hsum : ∑ j : V, ⟪(eigB r₀).ofLp j, v₁ j⟫_ℝ =
          (eigB r₀).ofLp v₀ * ∑ j : V, v₁ j := by
        simp only [RCLike.inner_apply, conj_trivial, hv₀_const _ v₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [PiLp.inner_apply] at horth
      change ∑ j : V, ⟪(eigB r₀).ofLp j, v₁ j⟫_ℝ = 0 at horth
      rw [hsum, mul_eq_zero] at horth
      exact horth.resolve_left hv₀_ne
    have hpsd := (consensusLogNorm_le_iff_posSemidef hcard hL1
      (consensusLogNorm (-weightedLaplacian w))).mp le_rfl
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have hq := hpsd.2 v₁
    have hproj_v₁ : consensusProj V *ᵥ v₁ = v₁ :=
      consensusProj_mulVec_eq_self_of_sum_eq_zero hv₁_sum
    have hLv₁ : weightedLaplacian w *ᵥ v₁ = algebraicConnectivity hw hcard • v₁ := by
      simpa [v₁, eigB, heig1] using Matrix.IsHermitian.mulVec_eigenvectorBasis hHermL r₁
    have hexpand : star v₁ ⬝ᵥ (((2 * consensusLogNorm (-weightedLaplacian w)) • consensusProj V -
        (consensusProj V * -weightedLaplacian w +
          (-weightedLaplacian w)ᵀ * consensusProj V)) *ᵥ v₁) =
        2 * (consensusLogNorm (-weightedLaplacian w) + algebraicConnectivity hw hcard) := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, hproj_v₁]
      have h1 : v₁ ⬝ᵥ ((consensusProj V * -weightedLaplacian w) *ᵥ v₁) =
          -algebraicConnectivity hw hcard := by
        rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, hLv₁, Matrix.mulVec_smul,
          hproj_v₁, dotProduct_neg, dotProduct_smul, smul_eq_mul, hv₁_norm]
        ring
      have h2 : v₁ ⬝ᵥ (((-weightedLaplacian w)ᵀ * consensusProj V) *ᵥ v₁) =
          -algebraicConnectivity hw hcard := by
        rw [← Matrix.mulVec_mulVec, hproj_v₁, Matrix.transpose_neg, hLT, Matrix.neg_mulVec, hLv₁,
          dotProduct_neg, dotProduct_smul, smul_eq_mul, hv₁_norm]
        ring
      rw [hv₁_norm, h1, h2]
      ring
    rw [hexpand] at hq
    linarith

end ConsensusLogNorm

end Papers.arxiv_2303_10127
