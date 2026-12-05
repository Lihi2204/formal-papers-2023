module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11077.Defs
public import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Semi-Oblivious Amplitude Amplification (Appendix B)

Formalization of **Appendix B** (`\label{apx:amplitude-amplification}`, `main.tex:734-754`) of
Lorenzo Laneve, *"Quantum Signal Processing, Phase Extraction, and Proportional Sampling"*
(`arXiv:2303.11077`):

- The initial state `|Ψ⟩ = |00⟩ ⊗ |+⟩`, projectors `Π = |Ψ⟩⟨Ψ|` and `Π' = |00⟩⟨00| ⊗ I`, and the
  rank-1 singular value decomposition `Π' S Π = σ |w⟩⟨Ψ|` (`semiOblivious_svd`);
- The unitary amplitude amplification iterate `Q = S (I - 2Π) S† (2Π' - I)` and exact 2D invariant
  subspace rotation `Q^k S |Ψ⟩ = sin((2k+1)θ) |w⟩ + cos((2k+1)θ) |w⊥⟩`
  (`amplitude_amplification_iterate`);
- Constant-probability amplification (`≥ 5/8`) in `2k + 1 ≤ π/(2σ) + 1 = O(1/σ)` calls to `S`/`S†`,
  preserving the exact conditioned measurement distribution via `Cslib.Quantum.measureProb` and
  `Cslib.Quantum.measure` (`amplitude_amplification_success_and_queries`).
-/

open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2303_11077

public section

/-- The uniform superposition state `|+⟩ = (1/√N) ∑_{x : Fin N} |x⟩` on
`EuclideanSpace ℂ (Fin N)`. -/
@[expose] noncomputable def uniformSuperposition (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun _ : Fin N ↦ (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ))

/-- Coordinate evaluation of `uniformSuperposition N`. -/
theorem uniformSuperposition_ofLp (N : ℕ) (x : Fin N) :
    (uniformSuperposition N).ofLp x = (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) :=
  rfl

/-- The initial ancilla-system state `|Ψ⟩ = |00⟩ ⊗ |+⟩` on
`EuclideanSpace ℂ ((Bool × Bool) × Fin N)` (`main.tex:743`). -/
@[expose] noncomputable def initialAmpState (N : ℕ) :
    EuclideanSpace ℂ ((Bool × Bool) × Fin N) :=
  WithLp.toLp 2 (fun p : (Bool × Bool) × Fin N ↦
    if p.1 = (false, false) then (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) else 0)

/-- The good-ancilla measurement outcome set `{(false, false)} × Fin N`. -/
@[expose] def ancillaGoodSet (N : ℕ) : Finset ((Bool × Bool) × Fin N) :=
  Finset.univ.filter (fun p : (Bool × Bool) × Fin N ↦ p.1 = (false, false))

/-- The good-ancilla projector `Π' = |00⟩⟨00| ⊗ I` (`main.tex:743`). -/
@[expose] def ancillaGoodProj (N : ℕ) :
    Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ :=
  Matrix.diagonal (fun p : (Bool × Bool) × Fin N ↦ if p.1 = (false, false) then (1 : ℂ) else 0)

/-- The initial-state rank-1 projector `Π = |Ψ⟩⟨Ψ|` (`main.tex:743`). -/
@[expose] noncomputable def initialStateProj (N : ℕ) :
    Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ :=
  Matrix.of fun p q ↦ (initialAmpState N).ofLp p * starRingEnd ℂ ((initialAmpState N).ofLp q)

/-- Reflection about the good-ancilla subspace `R_{Π'} = 2 Π' - I`. -/
@[expose] def aaReflectGood (N : ℕ) :
    Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ :=
  (2 : ℂ) • ancillaGoodProj N - 1

/-- Reflection about the initial state `R_Π = I - 2 Π`. -/
@[expose] noncomputable def aaReflectInitial (N : ℕ) :
    Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ :=
  1 - (2 : ℂ) • initialStateProj N

/-- One step of semi-oblivious amplitude amplification `Q = S (I - 2 Π) S† (2 Π' - I)`, using one
call to `S` and one call to `S†`. -/
@[expose] noncomputable def aaIterate {N : ℕ}
    (S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ) :
    Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ :=
  S * aaReflectInitial N * star S * aaReflectGood N

/-- The singular value / initial good-branch amplitude `σ = ‖Π' S |Ψ⟩‖ = ‖H_c |+⟩‖`
(`main.tex:745-746`). -/
@[expose] noncomputable def aaAmplitude {N : ℕ}
    (S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
    (ancillaGoodProj N * S) (initialAmpState N)‖

/-- The normalized target state `|w⟩ = σ⁻¹ Π' S |Ψ⟩` (`main.tex:743`). -/
@[expose] noncomputable def targetAmpState {N : ℕ}
    (S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ) :
    EuclideanSpace ℂ ((Bool × Bool) × Fin N) :=
  (((aaAmplitude S)⁻¹ : ℝ) : ℂ) •
    Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
      (ancillaGoodProj N * S) (initialAmpState N)

/-- The normalized orthogonal complement state `|w⊥⟩ = (√(1 - σ²))⁻¹ (I - Π') S |Ψ⟩`. -/
@[expose] noncomputable def badAmpState {N : ℕ}
    (S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ) :
    EuclideanSpace ℂ ((Bool × Bool) × Fin N) :=
  (((Real.sqrt (1 - aaAmplitude S ^ 2))⁻¹ : ℝ) : ℂ) •
    Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
      ((1 - ancillaGoodProj N) * S) (initialAmpState N)

private lemma unitary_toEuclideanCLM_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v‖ = ‖v‖ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v

private lemma toEuclideanCLM_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A * B) v =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B v) := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec_mulVec]

private lemma ancillaGoodProj_sq (N : ℕ) :
    ancillaGoodProj N * ancillaGoodProj N = ancillaGoodProj N := by
  ext p q
  simp only [ancillaGoodProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; by_cases h0 : p.1 = (false, false) <;> simp [h0]
  · simp [hpq]

theorem norm_uniformSuperposition {N : ℕ} (hN : 0 < N) :
    ‖uniformSuperposition N‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp only [uniformSuperposition, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN.ne')

theorem norm_initialAmpState {N : ℕ} (hN : 0 < N) :
    ‖initialAmpState N‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp only [initialAmpState, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq,
    Bool.true_eq_false, false_and, and_false, and_self, ↓reduceIte, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_zero, zero_add]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN.ne')

theorem aaReflectGood_mem_unitaryGroup (N : ℕ) :
    aaReflectGood N ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (aaReflectGood N) = aaReflectGood N := by
    ext p q
    simp only [aaReflectGood, ancillaGoodProj, Matrix.star_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, RCLike.star_def]
    by_cases hpq : p = q
    · subst hpq; by_cases h0 : p.1 = (false, false) <;> simp [h0, map_ofNat]
    · simp [hpq, Ne.symm hpq]
  rw [hstar]
  simp only [aaReflectGood, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ancillaGoodProj_sq]
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma initialStateProj_apply {N : ℕ} (v : EuclideanSpace ℂ ((Bool × Bool) × Fin N)) :
    Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) (initialStateProj N) v =
      ⟪initialAmpState N, v⟫_ℂ • initialAmpState N := by
  ext p
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [initialStateProj, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, RCLike.star_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma initialStateProj_star (N : ℕ) :
    star (initialStateProj N) = initialStateProj N := by
  ext p q
  simp only [initialStateProj, Matrix.star_apply, Matrix.of_apply, RCLike.star_def, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma initialStateProj_sq {N : ℕ} (hN : 0 < N) :
    initialStateProj N * initialStateProj N = initialStateProj N := by
  have hnorm := norm_initialAmpState hN
  have hinner : ⟪initialAmpState N, initialAmpState N⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
  have hsum : ∑ r : (Bool × Bool) × Fin N,
      starRingEnd ℂ ((initialAmpState N).ofLp r) * (initialAmpState N).ofLp r = 1 := by
    simpa only [Pi.star_apply, RCLike.star_def, mul_comm] using hinner
  ext p q
  simp only [initialStateProj, Matrix.mul_apply, Matrix.of_apply]
  calc
    ∑ r, (initialAmpState N).ofLp p * starRingEnd ℂ ((initialAmpState N).ofLp r) *
        ((initialAmpState N).ofLp r * starRingEnd ℂ ((initialAmpState N).ofLp q))
      = (initialAmpState N).ofLp p * starRingEnd ℂ ((initialAmpState N).ofLp q) *
          ∑ r, starRingEnd ℂ ((initialAmpState N).ofLp r) * (initialAmpState N).ofLp r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    _ = (initialAmpState N).ofLp p * starRingEnd ℂ ((initialAmpState N).ofLp q) := by
          rw [hsum, mul_one]

theorem aaReflectInitial_mem_unitaryGroup {N : ℕ} (hN : 0 < N) :
    aaReflectInitial N ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (aaReflectInitial N) = aaReflectInitial N := by
    simp only [aaReflectInitial, star_sub, star_one, star_smul, initialStateProj_star]
    simp
  rw [hstar]
  simp only [aaReflectInitial, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, initialStateProj_sq hN]
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem aaIterate_mem_unitaryGroup {N : ℕ} (hN : 0 < N)
    {S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ) :
    aaIterate S ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ hS (aaReflectInitial_mem_unitaryGroup hN))
      (Unitary.star_mem hS))
    (aaReflectGood_mem_unitaryGroup N)

/-- **Appendix B singular value decomposition (`main.tex:744-750`)**:
`Π' S Π = σ |w⟩⟨Ψ|`, where `σ = aaAmplitude S = ‖Π' S |Ψ⟩‖`. -/
theorem semiOblivious_svd {N : ℕ}
    {S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ}
    (hσ : 0 < aaAmplitude S) (ψ : EuclideanSpace ℂ ((Bool × Bool) × Fin N)) :
    Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
        (ancillaGoodProj N * S * initialStateProj N) ψ =
      ((aaAmplitude S : ℂ) * ⟪initialAmpState N, ψ⟫_ℂ) • targetAmpState S := by
  rw [toEuclideanCLM_mul_apply, initialStateProj_apply, map_smul]
  simp only [targetAmpState, smul_smul]
  congr 1
  have hne : (aaAmplitude S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  simp only [Complex.ofReal_inv]
  field_simp [hne]

/-- The good-branch vector `Π' S |Ψ⟩` on `((false, false), x)` coincides with the ancilla block
`⟨00| S |00⟩` applied to `|+⟩`. -/
theorem ancillaGoodProj_mul_initialAmpState_apply {N : ℕ}
    (S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ)
    (a : Bool × Bool) (x : Fin N) :
    (Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
      (ancillaGoodProj N * S) (initialAmpState N)).ofLp (a, x) =
      if a = (false, false) then
        (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock S (false, false))
          (uniformSuperposition N)).ofLp x
      else 0 := by
  rw [toEuclideanCLM_mul_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM, ancillaGoodProj, Matrix.mulVec_diagonal]
  by_cases ha : a = (false, false)
  · subst ha
    simp only [↓reduceIte, one_mul, Matrix.mulVec, dotProduct, ancillaBlock_apply,
      initialAmpState, uniformSuperposition, Fintype.sum_prod_type, Fintype.sum_bool,
      Prod.mk.injEq, Bool.true_eq_false, false_and, and_false, and_self, mul_zero,
      Finset.sum_const_zero, zero_add]
  · simp [ha]

/-- `aaAmplitude S ^ 2 = ‖⟨00| S |00⟩ |+⟩‖ ^ 2` (`main.tex:393, 745`). -/
theorem aaAmplitude_sq_eq_ancillaBlock_norm_sq {N : ℕ}
    (S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ) :
    aaAmplitude S ^ 2 =
      ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock S (false, false))
        (uniformSuperposition N)‖ ^ 2 := by
  simp only [aaAmplitude, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ancillaGoodProj_mul_initialAmpState_apply, ↓reduceIte, Prod.mk.injEq,
    Bool.true_eq_false, false_and, and_false, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    Finset.sum_const_zero, add_zero, zero_add]

private lemma ancillaGoodProj_mul_eq {N : ℕ}
    (v : EuclideanSpace ℂ ((Bool × Bool) × Fin N)) :
    (Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) (ancillaGoodProj N) v) +
      (Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
        (1 - ancillaGoodProj N) v) = v := by
  ext p
  rw [PiLp.add_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply]
  ring

private lemma ancillaGoodProj_orth {N : ℕ}
    (u v : EuclideanSpace ℂ ((Bool × Bool) × Fin N)) :
    ⟪Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) (ancillaGoodProj N) u,
      Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
        (1 - ancillaGoodProj N) v⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Matrix.ofLp_toEuclideanCLM, Pi.star_apply, Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply]
  simp only [ancillaGoodProj, Matrix.mulVec_diagonal]
  by_cases hp : p.1 = (false, false) <;> simp [hp]

/-- **2D Invariant-Subspace Rotation of Amplitude Amplification (`main.tex:743-753`)**:
For unitary `S` with `0 < σ < 1` (`σ = aaAmplitude S`, `θ = Real.arcsin σ`), every iterate `k`
satisfies `Q^k S |Ψ⟩ = sin((2k + 1) θ) |w⟩ + cos((2k + 1) θ) |w⊥⟩`. -/
theorem amplitude_amplification_iterate {N : ℕ} (hN : 0 < N)
    {S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ)
    (hσ0 : 0 < aaAmplitude S) (hσ1 : aaAmplitude S < 1) (k : ℕ) :
    let θ : ℝ := Real.arcsin (aaAmplitude S)
    Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
        (aaIterate S ^ k * S) (initialAmpState N) =
      ((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • targetAmpState S +
      ((Real.cos ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • badAmpState S := by
  intro θ
  set σ : ℝ := aaAmplitude S
  set w : EuclideanSpace ℂ ((Bool × Bool) × Fin N) := targetAmpState S
  set wb : EuclideanSpace ℂ ((Bool × Bool) × Fin N) := badAmpState S
  set sψ : EuclideanSpace ℂ ((Bool × Bool) × Fin N) :=
    Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) S (initialAmpState N)
  set gvec : EuclideanSpace ℂ ((Bool × Bool) × Fin N) :=
    Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) (ancillaGoodProj N * S)
      (initialAmpState N)
  set bvec : EuclideanSpace ℂ ((Bool × Bool) × Fin N) :=
    Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) ((1 - ancillaGoodProj N) * S)
      (initialAmpState N)
  have hsin : Real.sin θ = σ := Real.sin_arcsin (by linarith) (by linarith)
  have h1sub_pos : 0 < 1 - σ ^ 2 := by nlinarith
  have hcos : Real.cos θ = Real.sqrt (1 - σ ^ 2) := Real.cos_arcsin _
  have hsψ_norm : ‖sψ‖ = 1 := by
    rw [unitary_toEuclideanCLM_norm hS, norm_initialAmpState hN]
  have hsψ_split : sψ = gvec + bvec := by
    have h := ancillaGoodProj_mul_eq sψ
    simp only [gvec, bvec, sψ, toEuclideanCLM_mul_apply]
    exact h.symm
  have hgb_orth : ⟪gvec, bvec⟫_ℂ = 0 := by
    simp only [gvec, bvec, toEuclideanCLM_mul_apply]
    exact ancillaGoodProj_orth sψ sψ
  have hbvec_norm : ‖bvec‖ = Real.sqrt (1 - σ ^ 2) := by
    have hpyth : ‖sψ‖ ^ 2 = ‖gvec‖ ^ 2 + ‖bvec‖ ^ 2 := by
      rw [hsψ_split, norm_add_sq (𝕜 := ℂ), hgb_orth, map_zero, mul_zero, add_zero]
    have hg_norm : ‖gvec‖ = σ := rfl
    rw [hsψ_norm, one_pow, hg_norm] at hpyth
    have hsq : ‖bvec‖ ^ 2 = 1 - σ ^ 2 := by linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, targetAmpState, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr hσ0)]
    exact inv_mul_cancel₀ hσ0.ne'
  have hwb_norm : ‖wb‖ = 1 := by
    simp only [wb, badAmpState, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr h1sub_pos))]
    change (Real.sqrt (1 - σ ^ 2))⁻¹ * ‖bvec‖ = 1
    rw [hbvec_norm]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr h1sub_pos).ne'
  have hwwb_orth : ⟪w, wb⟫_ℂ = 0 := by
    simp only [w, wb, targetAmpState, badAmpState, inner_smul_left, inner_smul_right]
    change _ * (_ * ⟪gvec, bvec⟫_ℂ) = 0
    rw [hgb_orth, mul_zero, mul_zero]
  have hwbw_orth : ⟪wb, w⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hwwb_orth, map_zero]
  have hsψ_decomp : sψ = ((Real.sin θ : ℝ) : ℂ) • w + ((Real.cos θ : ℝ) : ℂ) • wb := by
    rw [hsψ_split, hsin, hcos]
    simp only [w, wb, targetAmpState, badAmpState, smul_smul]
    have h1 : (σ : ℂ) * (((σ⁻¹ : ℝ) : ℂ)) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hσ0.ne'
    have h2 : (Real.sqrt (1 - σ ^ 2) : ℂ) * (((Real.sqrt (1 - σ ^ 2))⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr h1sub_pos).ne'
    rw [h1, h2, one_smul, one_smul]
  -- Action of aaReflectGood on w and wb via projector identities
  have hRg_proj : aaReflectGood N * ancillaGoodProj N = ancillaGoodProj N := by
    simp only [aaReflectGood, sub_mul, Matrix.smul_mul, one_mul, ancillaGoodProj_sq]
    ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hRg_comp : aaReflectGood N * (1 - ancillaGoodProj N) = -(1 - ancillaGoodProj N) := by
    simp only [aaReflectGood, sub_mul, mul_sub, Matrix.smul_mul, mul_one,
      one_mul, ancillaGoodProj_sq]
    ext p q; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hRg_w :
      Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) (aaReflectGood N) w = w := by
    simp only [w, targetAmpState, map_smul]
    congr 1
    rw [← toEuclideanCLM_mul_apply, ← Matrix.mul_assoc, hRg_proj]
  have hRg_wb :
      Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) (aaReflectGood N) wb = -wb := by
    simp only [wb, badAmpState, map_smul, ← smul_neg]
    congr 1
    rw [← toEuclideanCLM_mul_apply, ← Matrix.mul_assoc, hRg_comp, Matrix.neg_mul, map_neg,
      neg_apply]
  -- Action of S (I - 2Π) S† = I - 2 |sψ⟩⟨sψ| on any vector v
  have hRsψ : ∀ v : EuclideanSpace ℂ ((Bool × Bool) × Fin N),
      Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
          (S * aaReflectInitial N * star S) v =
        v - ((2 : ℂ) * ⟪sψ, v⟫_ℂ) • sψ := by
    intro v
    have hSS : S * star S = 1 := Matrix.mem_unitaryGroup_iff.mp hS
    have hinner_eq : ⟪initialAmpState N,
        Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) (star S) v⟫_ℂ =
        ⟪sψ, v⟫_ℂ := by
      simp only [sψ]
      rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM]
      simp [Matrix.star_eq_conjTranspose]
    have hmat : S * aaReflectInitial N * star S =
        1 - (2 : ℂ) • (S * initialStateProj N * star S) := by
      simp only [aaReflectInitial, mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, hSS]
    rw [hmat, map_sub, map_one, map_smul, sub_apply,
      smul_apply, toEuclideanCLM_mul_apply, toEuclideanCLM_mul_apply,
      initialStateProj_apply, hinner_eq, map_smul, smul_smul]
    rfl
  -- One step of Q on sin α • w + cos α • wb
  have hQ_step : ∀ α : ℝ,
      Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) (aaIterate S)
          (((Real.sin α : ℝ) : ℂ) • w + ((Real.cos α : ℝ) : ℂ) • wb) =
        ((Real.sin (α + 2 * θ) : ℝ) : ℂ) • w + ((Real.cos (α + 2 * θ) : ℝ) : ℂ) • wb := by
    intro α
    rw [aaIterate, toEuclideanCLM_mul_apply, map_add, map_smul, map_smul,
      hRg_w, hRg_wb, smul_neg, hRsψ]
    have hinner_val : ⟪sψ, ((Real.sin α : ℝ) : ℂ) • w + -(((Real.cos α : ℝ) : ℂ) • wb)⟫_ℂ =
        ((-Real.cos (α + θ) : ℝ) : ℂ) := by
      rw [hsψ_decomp, inner_add_left, inner_add_right, inner_add_right, inner_neg_right,
        inner_neg_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hwwb_orth, hwbw_orth, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hw_norm, hwb_norm]
      simp only [Complex.conj_ofReal, mul_zero, add_zero, zero_add, neg_zero,
        Real.cos_add, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul]
      simp [one_pow]; ring
    rw [hinner_val, hsψ_decomp]
    have hsin_id : Real.sin (α + 2 * θ) =
        Real.sin α + 2 * Real.cos (α + θ) * Real.sin θ := by
      have h1 : Real.sin (α + 2 * θ) = Real.sin ((α + θ) + θ) := by ring_nf
      have h2 : Real.sin α = Real.sin ((α + θ) - θ) := by ring_nf
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    have hcos_id : Real.cos (α + 2 * θ) =
        -Real.cos α + 2 * Real.cos (α + θ) * Real.cos θ := by
      have h1 : Real.cos (α + 2 * θ) = Real.cos ((α + θ) + θ) := by ring_nf
      have h2 : Real.cos α = Real.cos ((α + θ) - θ) := by ring_nf
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    rw [hsin_id, hcos_id]
    ext p
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, one_mul]
    exact hsψ_decomp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, toEuclideanCLM_mul_apply, ih, hQ_step]
    have harg : (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
      push_cast; ring
    rw [harg]

/-- **Appendix B constant-probability amplitude amplification and query bound**
(`main.tex:743-753`):
For any unitary `S` on `(Bool × Bool) × Fin N` (`N > 0`) with `0 < σ` and `σ² ≤ 3/8`
(`σ = aaAmplitude S`), setting `θ = arcsin σ` and `k = ⌊π / (4 θ)⌋`, the unitary circuit
`U_amp = Q^k S` uses `2k + 1 ≤ π / (2σ) + 1 = O(1/σ)` calls to `S`/`S†`, yields ancilla success
probability `Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N) ≥ 5/8`, and produces the exact
conditioned distribution `‖(⟨00| S |00⟩ |+⟩)_x‖² / σ²` on `Fin N` (both via `measureProb` and
`Cslib.Quantum.measure`). -/
theorem amplitude_amplification_success_and_queries {N : ℕ} (hN : 0 < N)
    {S : Matrix ((Bool × Bool) × Fin N) ((Bool × Bool) × Fin N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ)
    (hσ0 : 0 < aaAmplitude S) (hσ_sq : aaAmplitude S ^ 2 ≤ 3 / 8) :
    let θ : ℝ := Real.arcsin (aaAmplitude S)
    let k : ℕ := Nat.floor (Real.pi / (4 * θ))
    let U_amp := aaIterate S ^ k * S
    let ψ_k :=
      Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) U_amp (initialAmpState N)
    U_amp ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ ∧
    (∃ hnorm : ‖ψ_k‖ = 1,
      ((2 * k + 1 : ℕ) : ℝ) ≤ Real.pi / (2 * aaAmplitude S) + 1 ∧
      (5 / 8 : ℝ) ≤ Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N) ∧
      (∀ x : Fin N,
        ‖ψ_k.ofLp ((false, false), x)‖ ^ 2 / Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N) =
          ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock S (false, false))
            (uniformSuperposition N)).ofLp x‖ ^ 2 / aaAmplitude S ^ 2) ∧
      (∀ x : Fin N,
        (Cslib.Quantum.measure ψ_k hnorm ((false, false), x)).toReal /
          ((Cslib.Quantum.measure ψ_k hnorm).toOuterMeasure
            (ancillaGoodSet N : Set ((Bool × Bool) × Fin N))).toReal =
          ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock S (false, false))
            (uniformSuperposition N)).ofLp x‖ ^ 2 / aaAmplitude S ^ 2)) := by
  intro θ k U_amp ψ_k
  set σ : ℝ := aaAmplitude S
  have hσ1 : σ < 1 := by nlinarith
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hσ0
  have hθ_lt : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hσ1
  have hsin_θ : Real.sin θ = σ := Real.sin_arcsin (by linarith) (by linarith)
  have hσ_le_θ : σ ≤ θ := by
    rw [← hsin_θ]
    exact Real.sin_le hθ_pos.le
  have hU_u : U_amp ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ :=
    Submonoid.mul_mem _ (Submonoid.pow_mem _ (aaIterate_mem_unitaryGroup hN hS) k) hS
  have hnorm : ‖ψ_k‖ = 1 := by
    rw [unitary_toEuclideanCLM_norm hU_u, norm_initialAmpState hN]
  have hqueries : ((2 * k + 1 : ℕ) : ℝ) ≤ Real.pi / (2 * σ) + 1 := by
    have hk_le : (k : ℝ) ≤ Real.pi / (4 * θ) :=
      Nat.floor_le (div_nonneg Real.pi_pos.le (by positivity))
    have hdiv_le : Real.pi / (2 * θ) ≤ Real.pi / (2 * σ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    push_cast
    linarith [show 2 * (Real.pi / (4 * θ)) = Real.pi / (2 * θ) by ring]
  have hψ_eq := amplitude_amplification_iterate hN hS hσ0 hσ1 k
  -- Coordinate expression of ψ_k on ((false, false), x)
  have hψ_good_coord : ∀ x : Fin N,
      ψ_k.ofLp ((false, false), x) =
        ((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) *
          (((σ⁻¹ : ℝ) : ℂ) *
            (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock S (false, false))
              (uniformSuperposition N)).ofLp x) := by
    intro x
    have hcoord := congrArg (fun v : EuclideanSpace ℂ ((Bool × Bool) × Fin N) ↦
      v.ofLp ((false, false), x)) hψ_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, targetAmpState, badAmpState] at hcoord
    have hbad0 : (Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
        ((1 - ancillaGoodProj N) * S) (initialAmpState N)).ofLp ((false, false), x) = 0 := by
      rw [toEuclideanCLM_mul_apply, Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec,
        Matrix.one_mulVec, Pi.sub_apply]
      simp [ancillaGoodProj, Matrix.mulVec_diagonal]
    have hgood := ancillaGoodProj_mul_initialAmpState_apply S (false, false) x
    simp only [↓reduceIte] at hgood
    rw [hbad0, mul_zero, mul_zero, add_zero, hgood] at hcoord
    exact hcoord
  have hprob_eq : Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N) =
      Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
    simp only [Cslib.Quantum.measureProb, ancillaGoodSet]
    have hfilter : Finset.univ.filter (fun p : (Bool × Bool) × Fin N ↦ p.1 = (false, false)) =
        Finset.univ.image (fun x : Fin N ↦ ((false, false), x)) := by
      ext ⟨a, x⟩; simp [eq_comm]
    rw [hfilter, Finset.sum_image (fun _ _ _ _ h ↦ by simpa using h)]
    have hterm : ∀ x : Fin N,
        ‖ψ_k.ofLp ((false, false), x)‖ ^ 2 =
          Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 * σ⁻¹ ^ 2 *
            ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock S (false, false))
              (uniformSuperposition N)).ofLp x‖ ^ 2 := by
      intro x
      rw [hψ_good_coord x, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum]
    have hsum_eq : ∑ x : Fin N,
        ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock S (false, false))
          (uniformSuperposition N)).ofLp x‖ ^ 2 = σ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, ← aaAmplitude_sq_eq_ancillaBlock_norm_sq]
    rw [hsum_eq, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ0.ne'), mul_one]
  -- Lower bound sin²((2k+1)θ) ≥ cos²(θ) = 1 - σ² ≥ 5/8
  have hsin_lb : (5 / 8 : ℝ) ≤ Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
    have hk_le : (k : ℝ) ≤ Real.pi / (4 * θ) :=
      Nat.floor_le (div_nonneg Real.pi_pos.le (by positivity))
    have hk_gt : Real.pi / (4 * θ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have hdiff_abs : |(2 * (k : ℝ) + 1) * θ - Real.pi / 2| ≤ θ := by
      rw [abs_le]
      have h4 : 4 * (Real.pi / (4 * θ)) * θ = Real.pi := by field_simp [hθ_pos.ne']
      constructor <;> nlinarith
    have hsin_eq_cos : Real.sin ((2 * (k : ℝ) + 1) * θ) =
        Real.cos ((2 * (k : ℝ) + 1) * θ - Real.pi / 2) := by
      rw [Real.cos_sub_pi_div_two]
    have hcos_ge : Real.cos θ ≤ Real.cos ((2 * (k : ℝ) + 1) * θ - Real.pi / 2) := by
      rw [← Real.cos_abs ((2 * (k : ℝ) + 1) * θ - Real.pi / 2)]
      exact Real.antitoneOn_cos
        ⟨abs_nonneg _, le_trans hdiff_abs (by linarith)⟩
        ⟨hθ_pos.le, by linarith⟩
        hdiff_abs
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_lt.le⟩
    have hsq_ge : Real.cos θ ^ 2 ≤ Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
      rw [hsin_eq_cos]
      exact pow_le_pow_left₀ hcos_nn hcos_ge 2
    have hcos_sq : Real.cos θ ^ 2 = 1 - σ ^ 2 := by
      rw [← hsin_θ]; linarith [Real.sin_sq_add_cos_sq θ]
    linarith
  have hprob_lb : (5 / 8 : ℝ) ≤ Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N) := by
    rwa [hprob_eq]
  have hprob_pos : 0 < Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N) := by linarith
  have hcond : ∀ x : Fin N,
      ‖ψ_k.ofLp ((false, false), x)‖ ^ 2 / Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N) =
        ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock S (false, false))
          (uniformSuperposition N)).ofLp x‖ ^ 2 / σ ^ 2 := by
    intro x
    rw [hprob_eq, hψ_good_coord x, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inv_pow]
    have hsin_ne : Real.sin ((2 * (k : ℝ) + 1) * θ) ≠ 0 := by
      intro h0; rw [h0] at hsin_lb; norm_num at hsin_lb
    field_simp [hsin_ne, hσ0.ne']
  refine ⟨hU_u, hnorm, hqueries, hprob_lb, hcond, ?_⟩
  intro x
  rw [Cslib.Quantum.measure_apply, Cslib.Quantum.measure_toOuterMeasure_apply,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hprob_pos.le]
  exact hcond x

end

end Papers.arxiv_2303_11077
