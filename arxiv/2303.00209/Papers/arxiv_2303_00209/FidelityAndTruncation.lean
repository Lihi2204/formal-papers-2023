module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00209.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance

/-!
# Generalized Fuchs–van de Graaf Inequality and Quantum Truncation

This module formalizes Appendix B (`appendix_missing_proof.tex:28-73`) and Section 4.1
(`main.tex:397-461`) of `arXiv:2303.00209`:

* `squaredFidelity` and `lem_variant_FG` (Lemma B.1, `appendix_missing_proof.tex:31-36`),
  together with `variant_FG_unsquared_counterexample` documenting that the unsquared fidelity
  printed at `appendix_missing_proof.tex:30` violates Lemma B.1 whereas the squared fidelity used
  throughout the proof (`appendix_missing_proof.tex:57, 63-71`) makes Lemma B.1 hold.
* `prop_distance_weight` (Proposition 4.2, `main.tex:437-440`):
  `‖ρ - Π ρ Π‖_Tr² ≤ 4 Tr[ρ]² - 4 Tr[Π ρ]²` for positive semidefinite `ρ` and orthogonal
  projection `Π`.
* `traceNorm_condXOfVecBip_le`: compressing a bipartite matrix `Δ` on `X × V` by a unit vector
  `v ∈ ℂ^V` contracts the trace norm.
* `TruncationWitness`, `truncateBip`, `truncateCQ`, `lemma_id_dist` (Lemma 4.1,
  `main.tex:412-415`), `lemma_traced` (Lemma 4.3, `main.tex:441-444`), and `cor_traced`
  (Corollary 4.4, `main.tex:458-461`).
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Generalized Fuchs–van de Graaf Inequality (Lemma B.1) and Proposition 4.2 -/

section FidelityAndProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared fidelity `F(ρ, σ) = (Tr[√(√ρ σ √ρ)])² = (rootFidelity ρ σ)²`
(as used in Uhlmann's theorem at `appendix_missing_proof.tex:57` and Proposition 4.2 at
`appendix_missing_proof.tex:63-71`). -/
noncomputable def squaredFidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  rootFidelity ρ σ ^ 2

/-- An orthogonal projection matrix: Hermitian and idempotent. -/
structure IsOrthProj (P : Matrix ι ι ℂ) : Prop where
  /-- Hermiticity `Pᴴ = P`. -/
  herm : Pᴴ = P
  /-- Idempotence `P * P = P`. -/
  idemp : P * P = P

omit [DecidableEq ι] in
theorem IsOrthProj.posSemidef {P : Matrix ι ι ℂ} (hP : IsOrthProj P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.herm, hP.idemp]
  rw [h]
  exact posSemidef_conjTranspose_mul_self P

theorem IsOrthProj.one_sub {P : Matrix ι ι ℂ} (hP : IsOrthProj P) : IsOrthProj (1 - P) := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_one, hP.herm]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hP.idemp]
    abel

omit [DecidableEq ι] in
theorem IsOrthProj.kronecker {κ : Type*} [Fintype κ]
    {P₁ : Matrix ι ι ℂ} {P₂ : Matrix κ κ ℂ} (h₁ : IsOrthProj P₁) (h₂ : IsOrthProj P₂) :
    IsOrthProj (P₁ ⊗ₖ P₂) := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_kronecker, h₁.herm, h₂.herm]
  · rw [← mul_kronecker_mul, h₁.idemp, h₂.idemp]

theorem isOrthProj_one : IsOrthProj (1 : Matrix ι ι ℂ) :=
  ⟨conjTranspose_one, Matrix.one_mul 1⟩

omit [DecidableEq ι] in
private theorem re_trace_mul_conjTranspose_le_aux (A B : Matrix ι ι ℂ) :
    (A * Bᴴ).trace.re ≤
      Real.sqrt (A * Aᴴ).trace.re * Real.sqrt (B * Bᴴ).trace.re := by
  let a : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij => A ij.1 ij.2
  let b : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij => B ij.1 ij.2
  have ha : coefficients a = A := rfl
  have hb : coefficients b = B := rfl
  have hn (x : EuclideanSpace ℂ (ι × ι)) :
      ‖x‖ = Real.sqrt ((coefficients x) * (coefficients x)ᴴ).trace.re := by
    rw [trace_mul_comm, ← inner_eq_trace_coefficients]
    change ‖x‖ = Real.sqrt (RCLike.re (inner ℂ x x))
    rw [← norm_sq_eq_re_inner]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have h := re_inner_le_norm (𝕜 := ℂ) b a
  change (inner ℂ b a).re ≤ _ at h
  rw [inner_eq_trace_coefficients, ha, hb, trace_mul_comm, hn b, hn a, ha, hb] at h
  exact h.trans_eq (mul_comm _ _)

private theorem re_trace_unitary_mul_conjTranspose_le_aux (U A B : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) :
    (Uᴴ * (A * Bᴴ)).trace.re ≤
      Real.sqrt (A * Aᴴ).trace.re * Real.sqrt (B * Bᴴ).trace.re := by
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hgram : ((Uᴴ * A) * (Uᴴ * A)ᴴ).trace = (A * Aᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc A Aᴴ, trace_mul_comm Uᴴ, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [← Matrix.mul_assoc]
  simpa only [hgram] using re_trace_mul_conjTranspose_le_aux (Uᴴ * A) B

private theorem traceNorm_gram_sub_le_aux (A B : Matrix ι ι ℂ) :
    (A * Aᴴ - B * Bᴴ).traceNorm ≤
      Real.sqrt (((A - B) * (A - B)ᴴ).trace.re) *
        Real.sqrt (((A + B) * (A + B)ᴴ).trace.re) := by
  obtain ⟨U, hU, h, _⟩ := traceNorm_eq_max_re_trace (A * Aᴴ - B * Bᴴ)
  have h₁ := re_trace_unitary_mul_conjTranspose_le_aux U (A - B) (A + B) hU
  have h₂ := (re_trace_unitary_mul_conjTranspose_le_aux U (A + B) (A - B) hU).trans_eq
    (mul_comm _ _)
  have he : Uᴴ * ((A - B) * (A + B)ᴴ) + Uᴴ * ((A + B) * (A - B)ᴴ) =
      Uᴴ * (A * Aᴴ - B * Bᴴ) + Uᴴ * (A * Aᴴ - B * Bᴴ) := by
    rw [conjTranspose_add, conjTranspose_sub]
    noncomm_ring
  have hr := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) he
  simp only [trace_add, Complex.add_re] at hr
  linarith

/-- **Lemma B.1** (`lem:variant-FG`, `appendix_missing_proof.tex:31-36`):
Generalized Fuchs–van de Graaf inequality for positive semidefinite operators `ρ, σ` with
`Tr[ρ] ≥ Tr[σ]`, using the squared fidelity `squaredFidelity ρ σ = (rootFidelity ρ σ)²`. -/
theorem lem_variant_FG {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (htr : σ.trace.re ≤ ρ.trace.re) :
    (ρ - σ).traceNorm / 2 ≤
        Real.sqrt ((ρ.trace.re + σ.trace.re) ^ 2 / 4 - squaredFidelity ρ σ) ∧
      Real.sqrt ((ρ.trace.re + σ.trace.re) ^ 2 / 4 - squaredFidelity ρ σ) ≤
        Real.sqrt (ρ.trace.re ^ 2 - squaredFidelity ρ σ) := by
  let P := CFC.sqrt ρ
  let Q := CFC.sqrt σ
  have hP : Pᴴ = P := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQ : Qᴴ = Q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  obtain ⟨U, hU, hF, _⟩ := traceNorm_eq_max_re_trace (P * Q)
  change (Uᴴ * (P * Q)).trace.re = rootFidelity ρ σ at hF
  let A := P * U
  have hA : A * Aᴴ = ρ := by
    have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    dsimp only [A]
    rw [conjTranspose_mul, hP, ← Matrix.mul_assoc, Matrix.mul_assoc P, hUU, Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hB : Q * Qᴴ = σ := by
    rw [hQ]
    exact CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hf : (Q * Aᴴ).trace.re = rootFidelity ρ σ := by
    rw [trace_mul_comm]
    simpa only [A, conjTranspose_mul, hP, Matrix.mul_assoc] using hF
  have h'f : (A * Qᴴ).trace.re = rootFidelity ρ σ := by
    rw [← conjTranspose_conjTranspose (A * Qᴴ), trace_conjTranspose,
      Complex.star_def, Complex.conj_re, conjTranspose_mul, conjTranspose_conjTranspose, hf]
  have hsub : ((A - Q) * (A - Q)ᴴ).trace.re =
      ρ.trace.re + σ.trace.re - 2 * rootFidelity ρ σ := by
    simp only [conjTranspose_sub, sub_mul, mul_sub, trace_sub, Complex.sub_re,
      hA, hB, hf, h'f]
    ring
  have hadd : ((A + Q) * (A + Q)ᴴ).trace.re =
      ρ.trace.re + σ.trace.re + 2 * rootFidelity ρ σ := by
    simp only [conjTranspose_add, add_mul, mul_add, trace_add, Complex.add_re,
      hA, hB, hf, h'f]
    ring
  have hnonneg : 0 ≤ ρ.trace.re + σ.trace.re - 2 * rootFidelity ρ σ :=
    hsub ▸ (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (A - Q)).trace_nonneg).1
  have h := traceNorm_gram_sub_le_aux A Q
  rw [hA, hB, hsub, hadd, ← Real.sqrt_mul hnonneg,
    show (ρ.trace.re + σ.trace.re - 2 * rootFidelity ρ σ) *
        (ρ.trace.re + σ.trace.re + 2 * rootFidelity ρ σ) =
      2 ^ 2 * ((ρ.trace.re + σ.trace.re) ^ 2 / 4 - squaredFidelity ρ σ) by
      unfold squaredFidelity; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h
  constructor
  · linarith
  · refine Real.sqrt_le_sqrt ?_
    have hσ_nn : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
    have hρ_nn : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
    nlinarith

/-- Counterexample showing that if `F(ρ, σ)` is taken to be the unsquared `rootFidelity` as printed
at `appendix_missing_proof.tex:30` (rather than the squared fidelity used at
`appendix_missing_proof.tex:57, 63-71`), then Lemma B.1 fails even on `1 × 1` partial density
matrices `ρ = 1/2`, `σ = 1/4`. -/
theorem variant_FG_unsquared_counterexample :
    ∃ (ρ σ : Matrix (Fin 1) (Fin 1) ℂ),
      IsPartialDensityMatrix ρ ∧ IsPartialDensityMatrix σ ∧
      σ.trace.re ≤ ρ.trace.re ∧
      (ρ.trace.re + σ.trace.re) ^ 2 / 4 - rootFidelity ρ σ < 0 ∧
      Real.sqrt ((ρ.trace.re + σ.trace.re) ^ 2 / 4 - rootFidelity ρ σ) <
        (ρ - σ).traceNorm / 2 := by
  let ρ : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  let σ : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hρ_psd : ρ.PosSemidef := PosSemidef.one.smul (by norm_num)
  have hσ_psd : σ.PosSemidef := PosSemidef.one.smul (by norm_num)
  have hρ_tr : ρ.trace.re = 1 / 2 := by
    simp [ρ, Matrix.trace, Complex.real_smul]
  have hσ_tr : σ.trace.re = 1 / 4 := by
    simp [σ, Matrix.trace, Complex.real_smul]
  have hdiff : (ρ - σ).traceNorm = 1 / 4 := by
    have hsub : ρ - σ = ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      ext i j; simp [ρ, σ, Complex.real_smul]; ring
    rw [hsub, traceNorm_of_posSemidef (PosSemidef.one.smul (by norm_num))]
    simp [Matrix.trace, Complex.real_smul]
  have hsqrt_smul (c : ℝ) (hc : 0 ≤ c) :
      CFC.sqrt (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        Real.sqrt c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply CFC.sqrt_unique _ (PosSemidef.one.smul (Real.sqrt_nonneg c)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc, Matrix.one_mul]
  have hF : rootFidelity ρ σ = Real.sqrt (1 / 8) := by
    unfold rootFidelity
    rw [show ρ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) from rfl,
      show σ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) from rfl,
      hsqrt_smul (1 / 2) (by norm_num), hsqrt_smul (1 / 4) (by norm_num),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      ← Real.sqrt_mul (by norm_num), show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num,
      traceNorm_of_posSemidef (PosSemidef.one.smul (Real.sqrt_nonneg _))]
    simp only [one_div, Real.sqrt_inv, trace_smul, trace_one, Fintype.card_unique, Nat.cast_one,
      Complex.real_smul, Complex.ofReal_inv, mul_one, Complex.inv_re, Complex.ofReal_re,
      Complex.normSq_ofReal, Nat.ofNat_nonneg, Real.mul_self_sqrt]
    have h8 : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [div_eq_iff (by norm_num : (8 : ℝ) ≠ 0), eq_comm, inv_mul_eq_iff_eq_mul₀ h8,
      Real.mul_self_sqrt (by norm_num)]
  have hneg : (ρ.trace.re + σ.trace.re) ^ 2 / 4 - rootFidelity ρ σ < 0 := by
    rw [hρ_tr, hσ_tr, hF]
    have hsq : ((9 : ℝ) / 64) ^ 2 < 1 / 8 := by norm_num
    have hlt : (9 : ℝ) / 64 < Real.sqrt (1 / 8) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 64)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  refine ⟨ρ, σ, ⟨hρ_psd, by linarith⟩, ⟨hσ_psd, by linarith⟩, by linarith, hneg, ?_⟩
  rw [Real.sqrt_eq_zero_of_nonpos hneg.le, hdiff]
  norm_num

/-- **Proposition 4.2** (`prop:distance_weight`, `main.tex:437-440`):
for every positive semidefinite `ρ` and orthogonal projection `P`,
`‖ρ - P ρ P‖_Tr² ≤ 4 Tr[ρ]² - 4 Tr[P ρ]²`. -/
theorem prop_distance_weight {ρ P : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hP : IsOrthProj P) :
    (ρ - P * ρ * P).traceNorm ^ 2 ≤ 4 * ρ.trace.re ^ 2 - 4 * (P * ρ).trace.re ^ 2 := by
  let σ := P * ρ * P
  have hσ : σ.PosSemidef := by
    have heq : σ = P * ρ * Pᴴ := by simp [σ, hP.1]
    rw [heq]
    exact hρ.mul_mul_conjTranspose_same P
  have htr_σ : σ.trace = (P * ρ).trace := by
    dsimp only [σ]
    rw [trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc, hP.2]
  have htr_nonneg : 0 ≤ (P * ρ).trace.re := by
    rw [← htr_σ]
    exact (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  have htr_le : σ.trace.re ≤ ρ.trace.re := by
    rw [htr_σ]
    have hcomp : 0 ≤ ((1 - P) * ρ).trace.re :=
      (Complex.nonneg_iff.mp (hP.one_sub.posSemidef.trace_mul_nonneg hρ)).1
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hcomp
    linarith
  -- Lower bound `rootFidelity ρ σ ≥ (P * ρ).trace.re` via canonical purification and Uhlmann.
  let S := CFC.sqrt ρ
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hS_sq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  let ψ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun pq => S pq.1 pq.2
  let φ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun pq => (P * S) pq.1 pq.2
  have hψ : partialTraceRight (pureState ψ) = ρ := by
    rw [partialTraceRight_pureState_eq_coefficients]
    change S * Sᴴ = ρ
    rw [hS_herm, hS_sq]
  have hφ : partialTraceRight (pureState φ) = σ := by
    rw [partialTraceRight_pureState_eq_coefficients]
    change (P * S) * (P * S)ᴴ = P * ρ * P
    rw [conjTranspose_mul, hS_herm, hP.1, Matrix.mul_assoc, ← Matrix.mul_assoc S S P, hS_sq,
      Matrix.mul_assoc]
  have huhl := inner_localUnitary_re_le_rootFidelity ψ φ 1 (one_mem _)
  rw [hψ, hφ] at huhl
  have h1vec : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ ψ.ofLp) = ψ := by
    rw [one_kronecker_one, one_mulVec]
  rw [h1vec, inner_eq_trace_coefficients] at huhl
  have hinner : ((coefficients ψ)ᴴ * coefficients φ).trace = (P * ρ).trace := by
    change (Sᴴ * (P * S)).trace = (P * ρ).trace
    rw [hS_herm, trace_mul_comm S (P * S), Matrix.mul_assoc, hS_sq]
  rw [hinner] at huhl
  have hfg := lem_variant_FG hρ hσ htr_le
  have hle : (ρ - σ).traceNorm / 2 ≤ Real.sqrt (ρ.trace.re ^ 2 - squaredFidelity ρ σ) :=
    hfg.1.trans hfg.2
  have hsq_rad : 0 ≤ ρ.trace.re ^ 2 - squaredFidelity ρ σ := by
    have hF_le : rootFidelity ρ σ ≤ ρ.trace.re := by
      have h1 : rootFidelity ρ σ ≤ (ρ.trace.re + σ.trace.re) / 2 := by
        obtain ⟨U, hU, hF, _⟩ := traceNorm_eq_max_re_trace (S * CFC.sqrt σ)
        change (Uᴴ * (S * CFC.sqrt σ)).trace.re = rootFidelity ρ σ at hF
        have hQ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
        have hSsq' : S * Sᴴ = ρ := by rw [hS_herm, hS_sq]
        have hub := re_trace_unitary_mul_conjTranspose_le_aux U S (CFC.sqrt σ) hU
        rw [hQ, hSsq', CFC.sqrt_mul_sqrt_self σ hσ.nonneg, hF] at hub
        have hρ_nn : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
        have hσ_nn : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
        nlinarith [Real.sq_sqrt hρ_nn, Real.sq_sqrt hσ_nn,
          sq_nonneg (Real.sqrt ρ.trace.re - Real.sqrt σ.trace.re)]
      linarith
    have hF_nn : 0 ≤ rootFidelity ρ σ := traceNorm_nonneg _
    unfold squaredFidelity
    nlinarith
  have hsq := pow_le_pow_left₀ (div_nonneg (traceNorm_nonneg _) (by norm_num)) hle 2
  rw [Real.sq_sqrt hsq_rad] at hsq
  have hfid_sq : (P * ρ).trace.re ^ 2 ≤ squaredFidelity ρ σ := by
    unfold squaredFidelity
    exact pow_le_pow_left₀ htr_nonneg huhl 2
  nlinarith

/-- Compressing a bipartite matrix `Δ` on `X × V` by a unit vector `v ∈ ℂ^V` contracts the
trace norm (`‖(I_X ⊗ ⟨v|) Δ (I_X ⊗ |v⟩)‖_Tr ≤ ‖Δ‖_Tr`, used in `main.tex:792`). -/
theorem traceNorm_condXOfVecBip_le {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] (Δ : Matrix (X × V) (X × V) ℂ)
    {v : EuclideanSpace ℂ V} (hv : ‖v‖ = 1) :
    (condXOfVecBip Δ v).traceNorm ≤ Δ.traceNorm := by
  let P : Matrix V V ℂ := pureState v
  have hP_herm : Pᴴ = P := (posSemidef_pureState v).isHermitian.eq
  have hP_sq : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, pureState_apply]
    have hnorm : ∑ k : V, star (v.ofLp k) * v.ofLp k = 1 := by
      have hsq : ∑ k : V, ‖v.ofLp k‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
      have hterm (k : V) : star (v.ofLp k) * v.ofLp k = ((‖v.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    calc ∑ k : V, v.ofLp i * star (v.ofLp k) * (v.ofLp k * star (v.ofLp j))
        = v.ofLp i * (∑ k : V, star (v.ofLp k) * v.ofLp k) * star (v.ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = v.ofLp i * star (v.ofLp j) := by rw [hnorm, mul_one]
  have hP : IsOrthProj P := ⟨hP_herm, hP_sq⟩
  obtain ⟨W, hW, hW_eq, _⟩ := traceNorm_eq_max_re_trace (condXOfVecBip Δ v)
  have hWW : Wᴴ * W = 1 := (mem_unitaryGroup_iff').mp hW
  let U₁ : Matrix (X × V) (X × V) ℂ := W ⊗ₖ P + (1 : Matrix X X ℂ) ⊗ₖ (1 - P)
  let U₂ : Matrix (X × V) (X × V) ℂ := W ⊗ₖ P - (1 : Matrix X X ℂ) ⊗ₖ (1 - P)
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP_sq, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP_sq, sub_self]
  have hU₁ : U₁ ∈ unitaryGroup (X × V) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    dsimp only [U₁]
    rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      hP_herm, hP.one_sub.1, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hWW, hP_sq, hPQ, hQP, hP.one_sub.2, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      kronecker_zero, kronecker_zero, add_zero, zero_add, ← kronecker_add, add_sub_cancel,
      one_kronecker_one]
  have hU₂ : U₂ ∈ unitaryGroup (X × V) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    dsimp only [U₂]
    rw [conjTranspose_sub, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      hP_herm, hP.one_sub.1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hWW, hP_sq, hPQ, hQP, hP.one_sub.2, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      kronecker_zero, kronecker_zero, sub_zero, zero_sub, sub_neg_eq_add, ← kronecker_add,
      add_sub_cancel, one_kronecker_one]
  have hsumU : U₁ᴴ + U₂ᴴ = (2 : ℂ) • (Wᴴ ⊗ₖ P) := by
    dsimp only [U₁, U₂]
    rw [conjTranspose_add, conjTranspose_sub, conjTranspose_kronecker, hP_herm]
    ext p q
    simp [two_mul]
  have hpair : ((Wᴴ ⊗ₖ P) * Δ).trace = (Wᴴ * condXOfVecBip Δ v).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, P, pureState_apply, condXOfVecBip_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ i : V, ∑ x' : X, ∑ j : V, Wᴴ x x' * (v.ofLp i * star (v.ofLp j)) * Δ (x', j) (x, i)
        = ∑ x' : X, ∑ i : V, ∑ j : V,
            Wᴴ x x' * (v.ofLp i * star (v.ofLp j)) * Δ (x', j) (x, i) := Finset.sum_comm
      _ = ∑ x' : X, ∑ j : V, ∑ i : V,
            Wᴴ x x' * (star (v.ofLp j) * Δ (x', j) (x, i) * v.ofLp i) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h1 := re_trace_conjTranspose_mul_le_traceNorm Δ U₁ hU₁
  have h2 := re_trace_conjTranspose_mul_le_traceNorm Δ U₂ hU₂
  have hadd : (U₁ᴴ * Δ).trace + (U₂ᴴ * Δ).trace = (2 : ℂ) * (Wᴴ * condXOfVecBip Δ v).trace := by
    rw [← trace_add, ← Matrix.add_mul, hsumU, Matrix.smul_mul, trace_smul, smul_eq_mul, hpair]
  have hadd_re := congrArg Complex.re hadd
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hadd_re
  linarith

end FidelityAndProjection

/-! ### Truncated Classical–Quantum Systems (Section 4.1) -/

section Truncation

variable {X V W : Type*}

/-- Projection matrix onto the orthogonal complement of a list of vectors in `ℂ^V`:
`Π = I_V - ∑ i, |v_i⟩⟨v_i|`. -/
noncomputable def orthCompProj [DecidableEq V]
    (vecs : List (EuclideanSpace ℂ V)) : Matrix V V ℂ :=
  1 - ∑ i : Fin vecs.length, pureState vecs[i]

theorem isOrthProj_orthCompProj [Fintype V] [DecidableEq V]
    (vecs : List (EuclideanSpace ℂ V))
    (horth : ∀ i : Fin vecs.length, ‖vecs[i]‖ = 1 ∧
      ∀ j : Fin vecs.length, i ≠ j → inner ℂ vecs[i] vecs[j] = 0) :
    IsOrthProj (orthCompProj vecs) := by
  have hsum_herm : (∑ i : Fin vecs.length, pureState vecs[i])ᴴ =
      ∑ i : Fin vecs.length, pureState vecs[i] := by
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (posSemidef_pureState vecs[i]).isHermitian.eq
  have hpure_mul : ∀ i j : Fin vecs.length,
      pureState vecs[i] * pureState vecs[j] = if i = j then pureState vecs[i] else 0 := by
    intro i j
    ext a b
    simp only [Matrix.mul_apply, pureState_apply]
    have hinner : ∑ k : V, star (vecs[i].ofLp k) * vecs[j].ofLp k =
        inner ℂ vecs[i] vecs[j] := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    calc ∑ k : V, vecs[i].ofLp a * star (vecs[i].ofLp k) * (vecs[j].ofLp k * star (vecs[j].ofLp b))
        = vecs[i].ofLp a * (∑ k : V, star (vecs[i].ofLp k) * vecs[j].ofLp k) *
            star (vecs[j].ofLp b) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = vecs[i].ofLp a * inner ℂ vecs[i] vecs[j] * star (vecs[j].ofLp b) := by rw [hinner]
      _ = (if i = j then pureState vecs[i] else 0) a b := by
          by_cases hij : i = j
          · subst hij
            rw [inner_self_eq_norm_sq_to_K, (horth i).1]
            simp [pureState_apply]
          · simp only [hij, ite_false, (horth i).2 j hij, mul_zero, zero_mul, Matrix.zero_apply]
  have hsum_sq : (∑ i : Fin vecs.length, pureState vecs[i]) *
      (∑ j : Fin vecs.length, pureState vecs[j]) =
      ∑ i : Fin vecs.length, pureState vecs[i] := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    simp_rw [hpure_mul]
    simp
  exact IsOrthProj.one_sub ⟨hsum_herm, hsum_sq⟩

/-- Outcome of the iterative truncation procedure (`main.tex:399-407`) on a bipartite system
`τ_{XV}` with respect to a property `G` on unit vectors in `ℂ^V`: an orthonormal list of removed
vectors violating `G` such that every remaining orthogonal unit vector with positive trace
satisfies `G`. -/
structure TruncationWitness (X V : Type*) [Fintype X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) (G : EuclideanSpace ℂ V → Prop) where
  /-- Orthonormal vectors picked and projected out during truncation. -/
  vecs : List (EuclideanSpace ℂ V)
  /-- The removed vectors are orthonormal. -/
  orthonormal : ∀ i : Fin vecs.length, ‖vecs[i]‖ = 1 ∧
    ∀ j : Fin vecs.length, i ≠ j → inner ℂ vecs[i] vecs[j] = 0
  /-- Each removed vector had positive trace and violated `G`. -/
  violated : ∀ i : Fin vecs.length,
    0 < (condXOfVecBip τ vecs[i]).trace.re ∧ ¬ G vecs[i]
  /-- Termination: every unit vector orthogonal to all removed vectors with positive trace
  satisfies `G`. -/
  complete : ∀ v : EuclideanSpace ℂ V, ‖v‖ = 1 →
    (∀ i : Fin vecs.length, inner ℂ vecs[i] v = 0) →
    0 < (condXOfVecBip τ v).trace.re → G v

theorem TruncationWitness.length_le_card [Fintype X] [Fintype V]
    {τ : Matrix (X × V) (X × V) ℂ} {G : EuclideanSpace ℂ V → Prop}
    (W : TruncationWitness X V τ G) : W.vecs.length ≤ Fintype.card V := by
  have horth : Orthonormal ℂ (fun i : Fin W.vecs.length => W.vecs[i]) :=
    ⟨fun i => (W.orthonormal i).1, fun {i j} h => (W.orthonormal i).2 j h⟩
  have hli := horth.linearIndependent
  have hle := hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace] using hle

/-- The iterative truncation procedure always terminates in at most `|V|` steps (`main.tex:406`). -/
theorem exists_truncationWitness [Fintype X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) (G : EuclideanSpace ℂ V → Prop) :
    Nonempty (TruncationWitness X V τ G) := by
  classical
  -- Strong induction on the remaining dimension `k = |V| - vecs.length`.
  suffices ∀ (k : ℕ) (vecs : List (EuclideanSpace ℂ V)),
      Fintype.card V - vecs.length ≤ k →
      (∀ i : Fin vecs.length, ‖vecs[i]‖ = 1 ∧
        ∀ j : Fin vecs.length, i ≠ j → inner ℂ vecs[i] vecs[j] = 0) →
      (∀ i : Fin vecs.length, 0 < (condXOfVecBip τ vecs[i]).trace.re ∧ ¬ G vecs[i]) →
      Nonempty (TruncationWitness X V τ G) by
    exact this (Fintype.card V) [] (by simp) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  intro k
  induction k with
  | zero =>
    intro vecs hk horth hviol
    have hlen : Fintype.card V ≤ vecs.length := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hk)
    refine ⟨⟨vecs, horth, hviol, ?_⟩⟩
    intro v hv hvorth hpos
    -- Since `vecs` has `≥ |V|` orthonormal vectors, `v` orthogonal to all of them must be 0.
    exfalso
    let f : Fin (vecs.length + 1) → EuclideanSpace ℂ V :=
      Fin.cons v (fun i => vecs[i])
    have hf_orth : Orthonormal ℂ f := by
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases hv (fun j => (horth j).1) i
      · intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
          change inner ℂ v vecs[j'] = 0
          rw [← inner_conj_symm, hvorth j', map_zero]
        · refine Fin.cases (fun _ => hvorth i') (fun j' hne => ?_) j
          exact (horth i').2 j' (fun heq => hne (congrArg Fin.succ heq))
    have hcard := hf_orth.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace] at hcard
    omega
  | succ k ih =>
    intro vecs hk horth hviol
    by_cases hcomp : ∀ v : EuclideanSpace ℂ V, ‖v‖ = 1 →
        (∀ i : Fin vecs.length, inner ℂ vecs[i] v = 0) →
        0 < (condXOfVecBip τ v).trace.re → G v
    · exact ⟨⟨vecs, horth, hviol, hcomp⟩⟩
    · push Not at hcomp
      obtain ⟨v, hv, hvorth, hpos, hng⟩ := hcomp
      have hvecs_le : vecs.length < Fintype.card V := by
        have h2 : Orthonormal ℂ (Fin.cons v (fun i : Fin vecs.length => vecs[i])) := by
          refine ⟨Fin.cases hv (fun j => (horth j).1), fun {i j} hij => ?_⟩
          revert hij
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
            change inner ℂ v vecs[j'] = 0
            rw [← inner_conj_symm, hvorth j', map_zero]
          · refine Fin.cases (fun _ => hvorth i') (fun j' hne => ?_) j
            exact (horth i').2 j' (fun heq => hne (congrArg Fin.succ heq))
        have hcard := h2.linearIndependent.fintype_card_le_finrank
        simp only [Fintype.card_fin, finrank_euclideanSpace] at hcard
        omega
      refine ih (v :: vecs) (by simp; omega) ?_ ?_
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine ⟨hv, fun j hij => ?_⟩
          revert hij
          refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
          change inner ℂ v vecs[j'] = 0
          rw [← inner_conj_symm, hvorth j', map_zero]
        · refine ⟨(horth i').1, fun j hij => ?_⟩
          revert hij
          refine Fin.cases (fun _ => hvorth i') (fun j' hne => ?_) j
          exact (horth i').2 j' (fun heq => hne (congrArg Fin.succ heq))
      · intro i
        exact Fin.cases ⟨hpos, hng⟩ (fun i' => hviol i') i

/-- Canonical truncation witness chosen for a bipartite system `τ` and predicate `G`. -/
noncomputable def chosenTruncationWitness [Fintype X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) (G : EuclideanSpace ℂ V → Prop) :
    TruncationWitness X V τ G :=
  Classical.choice (exists_truncationWitness τ G)

/-- Projection operator on `V` produced by a truncation witness. -/
noncomputable def TruncationWitness.projV [Fintype X] [Fintype V] [DecidableEq V]
    {τ : Matrix (X × V) (X × V) ℂ} {G : EuclideanSpace ℂ V → Prop}
    (wt : TruncationWitness X V τ G) : Matrix V V ℂ :=
  orthCompProj wt.vecs

theorem TruncationWitness.projV_eq [Fintype X] [Fintype V] [DecidableEq V]
    {τ : Matrix (X × V) (X × V) ℂ} {G : EuclideanSpace ℂ V → Prop}
    (wt : TruncationWitness X V τ G) : wt.projV = orthCompProj wt.vecs := by rfl

theorem orthCompProj_nil [DecidableEq V] :
    orthCompProj ([] : List (EuclideanSpace ℂ V)) = 1 := by
  simp [orthCompProj]

theorem TruncationWitness.isOrthProj_projV [Fintype X] [Fintype V] [DecidableEq V]
    {τ : Matrix (X × V) (X × V) ℂ} {G : EuclideanSpace ℂ V → Prop}
    (wt : TruncationWitness X V τ G) : IsOrthProj wt.projV :=
  isOrthProj_orthCompProj wt.vecs wt.orthonormal

/-- Truncated bipartite system `τ^{|G}_{XV} = (I_X ⊗ Π) τ_{XV} (I_X ⊗ Π)`. -/
noncomputable def truncateBipOfWitness [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    {τ : Matrix (X × V) (X × V) ℂ} {G : EuclideanSpace ℂ V → Prop}
    (wt : TruncationWitness X V τ G) : Matrix (X × V) (X × V) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ wt.projV) * τ * ((1 : Matrix X X ℂ) ⊗ₖ wt.projV)

theorem truncateBipOfWitness_eq [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    {τ : Matrix (X × V) (X × V) ℂ} {G : EuclideanSpace ℂ V → Prop}
    (wt : TruncationWitness X V τ G) :
    truncateBipOfWitness wt =
      ((1 : Matrix X X ℂ) ⊗ₖ wt.projV) * τ * ((1 : Matrix X X ℂ) ⊗ₖ wt.projV) := by rfl

/-- Truncated classical–quantum system `ρ^{|G}_{XVW}` (`main.tex:406`), obtained by truncating
each `w`-block `ρ_{XV|w}` with respect to `v ↦ G v w`. -/
noncomputable def truncateCQ [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (G : EuclideanSpace ℂ V → W → Prop) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  cqOfXVBlocks fun w =>
    truncateBipOfWitness (chosenTruncationWitness (condXV ρ w) (fun v => G v w))

theorem condXV_truncateCQ [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (G : EuclideanSpace ℂ V → W → Prop) (w : W) :
    condXV (truncateCQ ρ G) w =
      truncateBipOfWitness (chosenTruncationWitness (condXV ρ w) (fun v => G v w)) := by
  ext p q
  simp only [condXV_apply, truncateCQ, cqOfXVBlocks_apply, ite_true]

/-- Action of `condXOfVecBip` on a projected system `((1 ⊗ P) τ (1 ⊗ P))`: equals
`condXOfVecBip τ (P v)`. -/
theorem condXOfVecBip_proj [Fintype X] [DecidableEq X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) {P : Matrix V V ℂ} (hP : Pᴴ = P) (v : EuclideanSpace ℂ V) :
    condXOfVecBip (((1 : Matrix X X ℂ) ⊗ₖ P) * τ * ((1 : Matrix X X ℂ) ⊗ₖ P)) v =
      condXOfVecBip τ (WithLp.toLp 2 (P *ᵥ v.ofLp)) := by
  ext x x'
  simp only [condXOfVecBip_apply, mulVec, dotProduct]
  have h1 : ∀ i j : V,
      (((1 : Matrix X X ℂ) ⊗ₖ P) * τ * ((1 : Matrix X X ℂ) ⊗ₖ P)) (x, i) (x', j) =
        ∑ a : V, ∑ b : V, P i a * τ (x, a) (x', b) * P b j := by
    intro i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x']
    · simp only [ite_true, one_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      rw [Finset.sum_eq_single x]
      · simp only [ite_true, one_mul, Finset.sum_mul]
      · intro y _ hy
        simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  have hstar : ∀ a : V, star (∑ i : V, P a i * v.ofLp i) = ∑ i : V, star (v.ofLp i) * P i a := by
    intro a
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul', show star (P a i) = P i a by
      simpa only [conjTranspose_apply] using congrFun (congrFun hP i) a, mul_comm]
  let F : V × V × V × V → ℂ := fun ⟨i, j, a, b⟩ =>
    star (v.ofLp i) * (P i a * τ (x, a) (x', b) * P b j) * v.ofLp j
  have hL : (∑ i : V, ∑ j : V, star (v.ofLp i) *
      (∑ a : V, ∑ b : V, P i a * τ (x, a) (x', b) * P b j) * v.ofLp j) =
      ∑ t : V × V × V × V, F t := by
    simp only [Fintype.sum_prod_type, F, Finset.mul_sum, Finset.sum_mul]
  have hR : (∑ a : V, ∑ b : V, star (∑ i : V, P a i * v.ofLp i) * τ (x, a) (x', b) *
      (∑ j : V, P b j * v.ofLp j)) =
      ∑ t : V × V × V × V, F t := by
    let e : (V × V × V × V) ≃ (V × V × V × V) :=
      { toFun := fun ⟨a, b, j, i⟩ => ⟨i, j, a, b⟩
        invFun := fun ⟨i, j, a, b⟩ => ⟨a, b, j, i⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← Fintype.sum_equiv e (fun s => F (e s)) F (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, F, e, Equiv.coe_fn_mk, hstar, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  exact hL.trans hR.symm

/-- `P *ᵥ v` is orthogonal to every removed vector `vecs[i]`. -/
theorem inner_vecs_orthCompProj_mulVec [Fintype V] [DecidableEq V]
    (vecs : List (EuclideanSpace ℂ V))
    (horth : ∀ i : Fin vecs.length, ‖vecs[i]‖ = 1 ∧
      ∀ j : Fin vecs.length, i ≠ j → inner ℂ vecs[i] vecs[j] = 0)
    (v : EuclideanSpace ℂ V) (i : Fin vecs.length) :
    inner ℂ vecs[i] (WithLp.toLp 2 (orthCompProj vecs *ᵥ v.ofLp)) = 0 := by
  have hact : orthCompProj vecs *ᵥ v.ofLp =
      v.ofLp - ∑ j : Fin vecs.length, inner ℂ vecs[j] v • vecs[j].ofLp := by
    funext a
    simp only [orthCompProj, Matrix.sub_mulVec, one_mulVec, Matrix.sum_mulVec, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mulVec, dotProduct, pureState_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hvec : (WithLp.toLp 2 (orthCompProj vecs *ᵥ v.ofLp) : EuclideanSpace ℂ V) =
      v - ∑ j : Fin vecs.length, inner ℂ vecs[j] v • vecs[j] := by
    ext a
    simpa [Finset.sum_apply] using congrFun hact a
  rw [hvec, inner_sub_right, inner_sum]
  have hterm : ∀ j : Fin vecs.length,
      inner ℂ vecs[i] (inner ℂ vecs[j] v • vecs[j]) =
        if i = j then inner ℂ vecs[i] v else 0 := by
    intro j
    rw [inner_smul_right]
    by_cases hij : i = j
    · subst hij
      rw [inner_self_eq_norm_sq_to_K, (horth i).1]
      simp
    · simp only [hij, ite_false, (horth i).2 j hij, mul_zero]
  simp_rw [hterm]
  simp

/-- If `v` is orthogonal to every removed vector, then `orthCompProj vecs *ᵥ v = v`. -/
theorem orthCompProj_mulVec_of_orth [Fintype V] [DecidableEq V]
    (vecs : List (EuclideanSpace ℂ V)) (v : EuclideanSpace ℂ V)
    (hv : ∀ i : Fin vecs.length, inner ℂ vecs[i] v = 0) :
    orthCompProj vecs *ᵥ v.ofLp = v.ofLp := by
  funext a
  simp only [orthCompProj, Matrix.sub_mulVec, one_mulVec, Matrix.sum_mulVec, Pi.sub_apply,
    Finset.sum_apply]
  have hzero : ∑ j : Fin vecs.length, (pureState vecs[j] *ᵥ v.ofLp) a = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : (pureState vecs[j] *ᵥ v.ofLp) a = vecs[j].ofLp a * inner ℂ vecs[j] v := by
      simp only [mulVec, dotProduct, pureState_apply, EuclideanSpace.inner_eq_star_dotProduct,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1, hv j, mul_zero]
  exact (sub_eq_self.mpr hzero)

/-- Truncation preserves `IsCQSystem` and never increases the trace on any `w`-block. -/
theorem truncateCQ_isCQSystem [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : IsCQSystem ρ)
    (G : EuclideanSpace ℂ V → W → Prop) :
    IsCQSystem (truncateCQ ρ G) := by
  have hblk_psd : ∀ w : W, (condXV (truncateCQ ρ G) w).PosSemidef := by
    intro w
    rw [condXV_truncateCQ]
    let wt := chosenTruncationWitness (condXV ρ w) (fun v => G v w)
    have hP := wt.isOrthProj_projV
    have heq : truncateBipOfWitness wt =
        ((1 : Matrix X X ℂ) ⊗ₖ wt.projV) * condXV ρ w *
          ((1 : Matrix X X ℂ) ⊗ₖ wt.projV)ᴴ := by
      simp [truncateBipOfWitness, conjTranspose_kronecker, conjTranspose_one, hP.1]
    rw [heq]
    exact (posSemidef_condXV hρ.partialDensity.posSemidef w).mul_mul_conjTranspose_same _
  have hblk_tr : ∀ w : W, (condXV (truncateCQ ρ G) w).trace.re ≤ (condXV ρ w).trace.re := by
    intro w
    rw [condXV_truncateCQ]
    let wt := chosenTruncationWitness (condXV ρ w) (fun v => G v w)
    let P := (1 : Matrix X X ℂ) ⊗ₖ wt.projV
    have hP : IsOrthProj P := isOrthProj_one.kronecker wt.isOrthProj_projV
    have htr_eq : (P * condXV ρ w * P).trace = (P * condXV ρ w).trace := by
      rw [trace_mul_comm (P * condXV ρ w) P, ← Matrix.mul_assoc, hP.2]
    have hdiff : 0 ≤ ((1 - P) * condXV ρ w).trace.re :=
      (Complex.nonneg_iff.mp (hP.one_sub.posSemidef.trace_mul_nonneg
        (posSemidef_condXV hρ.partialDensity.posSemidef w))).1
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hdiff
    change (P * condXV ρ w * P).trace.re ≤ _
    rw [htr_eq]
    linarith
  refine ⟨⟨?_, ?_⟩, IsClassicalOnXW.of_forall ?_⟩
  · let e : (X × V) × W ≃ X × (V × W) := Equiv.prodAssoc X V W
    have hre : Matrix.reindex e.symm e.symm (truncateCQ ρ G) =
        blockDiagonal (condXV (truncateCQ ρ G)) := by
      ext ⟨⟨x, v⟩, w⟩ ⟨⟨x', v'⟩, w'⟩
      simp only [reindex_apply, submatrix_apply, blockDiagonal_apply, condXV_apply, truncateCQ,
        cqOfXVBlocks_apply, e, Equiv.prodAssoc]
      by_cases hw : w = w'
      · subst hw; simp
      · simp [hw]
    have hpsd : (Matrix.reindex e.symm e.symm (truncateCQ ρ G)).PosSemidef := by
      rw [hre]
      exact posSemidef_blockDiagonal hblk_psd
    simpa [Matrix.reindex_apply] using hpsd.submatrix e.symm
  · calc (truncateCQ ρ G).trace.re
        = ∑ w : W, (condXV (truncateCQ ρ G) w).trace.re := by
          rw [trace_eq_sum_condXV, Complex.re_sum]
      _ ≤ ∑ w : W, (condXV ρ w).trace.re := Finset.sum_le_sum fun w _ => hblk_tr w
      _ = ρ.trace.re := by rw [trace_eq_sum_condXV, Complex.re_sum]
      _ ≤ 1 := hρ.partialDensity.trace_le_one
  · intro x x' v v' w w' hne
    rcases hne with hx | hw
    · by_cases hww : w = w'
      · subst hww
        simp only [truncateCQ, cqOfXVBlocks_apply, ite_true, truncateBipOfWitness,
          Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hy : y = x'
        · subst hy
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun a _ =>
            ?_) _
          by_cases hz : x = z
          · subst hz
            simp [condXV_apply, hρ.classicalXW.apply_eq_zero (Or.inl hx)]
          · simp [hz]
        · simp [hy]
      · simp [truncateCQ, cqOfXVBlocks_apply, hww]
    · simp [truncateCQ, cqOfXVBlocks_apply, hw]

/-- **Lemma 4.1** (`lemma:id_dist`, `main.tex:412-415`):
for every unit `|v⟩ ∈ V` and `w ∈ W` with `Tr[ρ^{|G}_{X|v,w}] > 0`, there exists a unit vector
`|v'⟩` in the remaining subspace `V_w` (orthogonal to all removed vectors) such that
`P^{ρ^{|G}}_{X|v,w} = P^ρ_{X|v',w} = P^{ρ^{|G}}_{X|v',w}` (and in particular `G v' w` holds). -/
theorem lemma_id_dist [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (G : EuclideanSpace ℂ V → W → Prop)
    (v : EuclideanSpace ℂ V) (w : W)
    (hpos : 0 < (condXOfVec (truncateCQ ρ G) v w).trace.re) :
    let wt := chosenTruncationWitness (condXV ρ w) (fun u => G u w)
    ∃ v' : EuclideanSpace ℂ V,
      ‖v'‖ = 1 ∧
      (∀ i : Fin wt.vecs.length, inner ℂ wt.vecs[i] v' = 0) ∧
      0 < (condXOfVec ρ v' w).trace.re ∧
      G v' w ∧
      inducedDist (truncateCQ ρ G) v w = inducedDist ρ v' w ∧
      inducedDist ρ v' w = inducedDist (truncateCQ ρ G) v' w := by
  intro wt
  let u : EuclideanSpace ℂ V := WithLp.toLp 2 (wt.projV *ᵥ v.ofLp)
  have hcond_eq : condXOfVec (truncateCQ ρ G) v w = condXOfVec ρ u w := by
    rw [condXOfVec_eq_condXOfVecBip, condXOfVec_eq_condXOfVecBip, condXV_truncateCQ]
    exact condXOfVecBip_proj (condXV ρ w) wt.isOrthProj_projV.1 v
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hcond_eq, hu0, condXOfVec_zero, trace_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let v' : EuclideanSpace ℂ V := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hv'_norm : ‖v'‖ = 1 := by
    simp only [v', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
    exact inv_mul_cancel₀ hu_pos.ne'
  have hv'_orth : ∀ i : Fin wt.vecs.length, inner ℂ wt.vecs[i] v' = 0 := by
    intro i
    dsimp only [v', u, TruncationWitness.projV]
    rw [inner_smul_right, inner_vecs_orthCompProj_mulVec wt.vecs wt.orthonormal v i, mul_zero]
  have hc_ne : ((‖u‖⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hu_pos.ne'
  have htr_v' : 0 < (condXOfVec ρ v' w).trace.re := by
    have hsm : condXOfVec ρ v' w = (((‖u‖⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) • condXOfVec ρ u w := by
      dsimp only [v']
      rw [condXOfVec_smul]
      congr 1
      simp only [Complex.star_def, Complex.conj_ofReal, sq]
      push_cast; ring
    have htr : (condXOfVec ρ v' w).trace.re = (‖u‖⁻¹) ^ 2 * (condXOfVec ρ u w).trace.re := by
      rw [hsm, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [htr, ← hcond_eq]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hu_pos)) hpos
  have hGv' : G v' w := wt.complete v' hv'_norm hv'_orth (by rwa [← condXOfVec_eq_condXOfVecBip])
  have hdist1 : inducedDist (truncateCQ ρ G) v w = inducedDist ρ v' w := by
    rw [inducedDist_eq_inducedDistBip, inducedDist_eq_inducedDistBip,
      show inducedDistBip (condXV (truncateCQ ρ G) w) v = inducedDistBip (condXV ρ w) u by
        funext x; simp only [inducedDistBip_apply, ← condXOfVec_eq_condXOfVecBip, hcond_eq]]
    exact (inducedDistBip_smul (condXV ρ w) u hc_ne).symm
  have hcond_v' : condXOfVec (truncateCQ ρ G) v' w = condXOfVec ρ v' w := by
    rw [condXOfVec_eq_condXOfVecBip, condXOfVec_eq_condXOfVecBip, condXV_truncateCQ]
    dsimp only [truncateBipOfWitness]
    rw [condXOfVecBip_proj (condXV ρ w) wt.isOrthProj_projV.1 v']
    have hfix : (WithLp.toLp 2 (wt.projV *ᵥ v'.ofLp) : EuclideanSpace ℂ V) = v' := by
      ext a
      exact congrFun (orthCompProj_mulVec_of_orth wt.vecs v' hv'_orth) a
    rw [hfix]
  have hdist2 : inducedDist ρ v' w = inducedDist (truncateCQ ρ G) v' w := by
    funext x
    simp only [inducedDist_apply, hcond_v']
  exact ⟨v', hv'_norm, hv'_orth, htr_v', hGv', hdist1, hdist2⟩

/-- Direct corollary of Lemma 4.1 (`main.tex:434`): if `G` depends only on `P^ρ_{X|v,w}`, then `G`
holds for every vector `v` in `ρ^{|G}` with positive trace. -/
theorem lemma_id_dist_of_distProp [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (P : (X → ℝ) → W → Prop)
    (v : EuclideanSpace ℂ V) (w : W)
    (hpos : 0 < (condXOfVec (truncateCQ ρ (fun u w => P (inducedDist ρ u w) w)) v w).trace.re) :
    P (inducedDist (truncateCQ ρ (fun u w => P (inducedDist ρ u w) w)) v w) w := by
  obtain ⟨v', _, _, _, hGv', hdist1, _⟩ :=
    lemma_id_dist ρ (fun u w => P (inducedDist ρ u w) w) v w hpos
  rwa [hdist1]

/-- Sharper pre-Cauchy-Schwarz form of Lemma 4.3 (`main.tex:453`):
`‖ρ_{XV|w} - ρ^{|G}_{XV|w}‖_Tr ≤ √(8 (∑_i Tr[ρ_{X|v_i,w}]) Tr[ρ_{XV|w}])`. -/
theorem lemma_traced_sqrt [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    {τ : Matrix (X × V) (X × V) ℂ} (hτ : τ.PosSemidef)
    {G : EuclideanSpace ℂ V → Prop} (wt : TruncationWitness X V τ G) :
    (τ - truncateBipOfWitness wt).traceNorm ≤
      Real.sqrt (8 * (∑ i : Fin wt.vecs.length, (condXOfVecBip τ wt.vecs[i]).trace.re) *
        τ.trace.re) := by
  let P := (1 : Matrix X X ℂ) ⊗ₖ wt.projV
  have hP : IsOrthProj P := isOrthProj_one.kronecker wt.isOrthProj_projV
  have hdw := prop_distance_weight hτ hP
  have htr_diff : τ.trace.re - (P * τ).trace.re =
      ∑ i : Fin wt.vecs.length, (condXOfVecBip τ wt.vecs[i]).trace.re := by
    have h1 : (1 - P) = (1 : Matrix X X ℂ) ⊗ₖ (∑ i : Fin wt.vecs.length, pureState wt.vecs[i]) := by
      ext ⟨x, a⟩ ⟨x', b⟩
      simp only [P, TruncationWitness.projV, orthCompProj, Matrix.sub_apply, Matrix.one_apply,
        kroneckerMap_apply, Prod.mk.injEq]
      by_cases hx : x = x'
      · subst hx; simp
      · simp [hx]
    have h2 : τ.trace - (P * τ).trace = ((1 - P) * τ).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]
    have h3 : ((1 - P) * τ).trace =
        ∑ i : Fin wt.vecs.length, (condXOfVecBip τ wt.vecs[i]).trace := by
      rw [h1]
      have hkr_sum : (1 : Matrix X X ℂ) ⊗ₖ (∑ i : Fin wt.vecs.length, pureState wt.vecs[i]) =
          ∑ i : Fin wt.vecs.length, (1 : Matrix X X ℂ) ⊗ₖ pureState wt.vecs[i] := by
        ext ⟨x, a⟩ ⟨x', b⟩
        simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [hkr_sum, Finset.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, pureState_apply, condXOfVecBip_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single x]
      · simp only [ite_true, one_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · intro y _ hy
        simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hre := congrArg Complex.re (h2.trans h3)
    simpa only [Complex.sub_re, Complex.re_sum] using hre
  have htr_nonneg : 0 ≤ (P * τ).trace.re :=
    (Complex.nonneg_iff.mp (hP.posSemidef.trace_mul_nonneg hτ)).1
  have hτ_nn : 0 ≤ τ.trace.re := (Complex.nonneg_iff.mp hτ.trace_nonneg).1
  have htr_le : (P * τ).trace.re ≤ τ.trace.re := by
    have hsum_nn : 0 ≤ ∑ i : Fin wt.vecs.length, (condXOfVecBip τ wt.vecs[i]).trace.re :=
      Finset.sum_nonneg fun i _ => trace_condXOfVecBip_nonneg hτ wt.vecs[i]
    linarith
  have hbound : 4 * τ.trace.re ^ 2 - 4 * (P * τ).trace.re ^ 2 ≤
      8 * (∑ i : Fin wt.vecs.length, (condXOfVecBip τ wt.vecs[i]).trace.re) * τ.trace.re := by
    have hfac : 4 * τ.trace.re ^ 2 - 4 * (P * τ).trace.re ^ 2 =
        4 * (τ.trace.re - (P * τ).trace.re) * (τ.trace.re + (P * τ).trace.re) := by ring
    rw [hfac, htr_diff]
    have hsum_nn : 0 ≤ ∑ i : Fin wt.vecs.length, (condXOfVecBip τ wt.vecs[i]).trace.re :=
      Finset.sum_nonneg fun i _ => trace_condXOfVecBip_nonneg hτ wt.vecs[i]
    nlinarith
  have hsq : (τ - truncateBipOfWitness wt).traceNorm ^ 2 ≤
      8 * (∑ i : Fin wt.vecs.length, (condXOfVecBip τ wt.vecs[i]).trace.re) * τ.trace.re :=
    hdw.trans hbound
  exact Real.le_sqrt_of_sq_le hsq

private theorem sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 : Real.sqrt (f a + ∑ i ∈ s, f i) ≤ Real.sqrt (f a) + Real.sqrt (∑ i ∈ s, f i) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hfa, Real.sq_sqrt hfs,
        Real.sqrt_nonneg (f a), Real.sqrt_nonneg (∑ i ∈ s, f i)]
    exact h2.trans (add_le_add_right (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) _)

/-- **Lemma 4.3** (`lemma:traced`, `main.tex:441-444`):
for each `w ∈ W`, if `v_1, ..., v_d` are the states picked in step 2 within `V_w`, then
`‖ρ_{XV|w} - ρ^{|G}_{XV|w}‖_Tr ≤ 3 ∑_{i=1}^d √(Tr[ρ_{X|v_i,w}] Tr[ρ_{XV|w}])`. -/
theorem lemma_traced [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : IsCQSystem ρ)
    (G : EuclideanSpace ℂ V → W → Prop) (w : W) :
    let wt := chosenTruncationWitness (condXV ρ w) (fun v => G v w)
    (condXV ρ w - condXV (truncateCQ ρ G) w).traceNorm ≤
      3 * ∑ i : Fin wt.vecs.length,
        Real.sqrt ((condXOfVec ρ wt.vecs[i] w).trace.re * (condXV ρ w).trace.re) := by
  intro wt
  rw [condXV_truncateCQ]
  have hpsd := posSemidef_condXV hρ.partialDensity.posSemidef w
  have htr_nn : 0 ≤ (condXV ρ w).trace.re := (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  have h1 := lemma_traced_sqrt hpsd wt
  have hsum_nn : 0 ≤ ∑ i : Fin wt.vecs.length, (condXOfVecBip (condXV ρ w) wt.vecs[i]).trace.re :=
    Finset.sum_nonneg fun i _ => trace_condXOfVecBip_nonneg hpsd wt.vecs[i]
  calc (condXV ρ w - truncateBipOfWitness wt).traceNorm
      ≤ Real.sqrt (8 * (∑ i : Fin wt.vecs.length,
          (condXOfVecBip (condXV ρ w) wt.vecs[i]).trace.re) * (condXV ρ w).trace.re) := h1
    _ = Real.sqrt 8 * Real.sqrt (∑ i : Fin wt.vecs.length,
          (condXOfVec ρ wt.vecs[i] w).trace.re * (condXV ρ w).trace.re) := by
        rw [mul_assoc, Real.sqrt_mul (by norm_num), Finset.sum_mul]
        simp_rw [← condXOfVec_eq_condXOfVecBip]
    _ ≤ 3 * ∑ i : Fin wt.vecs.length,
          Real.sqrt ((condXOfVec ρ wt.vecs[i] w).trace.re * (condXV ρ w).trace.re) := by
        have h8 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hss := sqrt_sum_le_sum_sqrt Finset.univ
          (fun i : Fin wt.vecs.length =>
            (condXOfVec ρ wt.vecs[i] w).trace.re * (condXV ρ w).trace.re)
          (fun i _ => mul_nonneg (trace_condXOfVec_nonneg hρ.partialDensity.posSemidef _ w) htr_nn)
        exact mul_le_mul h8 hss (Real.sqrt_nonneg _) (by norm_num)

/-- **Corollary 4.4** (`cor:traced`, `main.tex:458-461`):
summing Lemma 4.3 over all `w ∈ W` (using `Tr[ρ_{XV|w}] ≤ 1`),
`‖ρ_{XVW} - ρ^{|G}_{XVW}‖_Tr ≤ 3 ∑_{w, i} √(Tr[ρ_{X|v_{w,i}, w}])`. -/
theorem cor_traced [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : IsCQSystem ρ)
    (G : EuclideanSpace ℂ V → W → Prop) :
    (ρ - truncateCQ ρ G).traceNorm ≤
      3 * ∑ w : W, ∑ i : Fin (chosenTruncationWitness (condXV ρ w) (fun v => G v w)).vecs.length,
        Real.sqrt ((condXOfVec ρ
          (chosenTruncationWitness (condXV ρ w) (fun v => G v w)).vecs[i] w).trace.re) := by
  have htrunc := truncateCQ_isCQSystem hρ G
  have hdiagW : ∀ x x' v v' w w', w ≠ w' → (ρ - truncateCQ ρ G) (x, v, w) (x', v', w') = 0 := by
    intro x x' v v' w w' hne
    simp only [Matrix.sub_apply, hρ.classicalXW.apply_eq_zero (Or.inr hne),
      htrunc.classicalXW.apply_eq_zero (Or.inr hne), sub_self]
  rw [traceNorm_eq_sum_condXV hdiagW, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [condXV_sub]
  refine (lemma_traced hρ G w).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  have htr_le_one : (condXV ρ w).trace.re ≤ 1 := by
    have hle : (condXV ρ w).trace.re ≤ ρ.trace.re := by
      rw [trace_eq_sum_condXV, Complex.re_sum]
      exact Finset.single_le_sum (f := fun u => (condXV ρ u).trace.re)
        (fun u _ => (Complex.nonneg_iff.mp
          (posSemidef_condXV hρ.partialDensity.posSemidef u).trace_nonneg).1)
        (Finset.mem_univ w)
    exact hle.trans hρ.partialDensity.trace_le_one
  refine Real.sqrt_le_sqrt ?_
  have hv_nn : 0 ≤ (condXOfVec ρ
      (chosenTruncationWitness (condXV ρ w) (fun v => G v w)).vecs[i] w).trace.re :=
    trace_condXOfVec_nonneg hρ.partialDensity.posSemidef _ w
  nlinarith

end Truncation

end Papers.arxiv_2303_00209
