module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongkang Ni, Haoya Li, Lexing Ying, "On
   low-depth algorithms for quantum phase estimation", arXiv:2302.02454,
   https://arxiv.org/abs/2302.02454, DOI: https://doi.org/10.22331/q-2023-11-06-1165. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Overlaps, Hadamard Test Circuits, and Strict Bernoulli Concentration

This module formalizes the quantum state setting, the 1-ancilla Hadamard test circuits
(Figure 1 of Ni–Li–Ying, `arXiv:2302.02454`), and the strict Hoeffding concentration inequality
for the empirical Hadamard test estimator `Z_j` of `⟨ψ | U^{2^j} | ψ⟩`.

## Main definitions

* `Papers.arxiv_2302_02454.overlap`: squared overlap `p₀ = |⟨ψ₀ | ψ⟩|²` between two states.
* `Papers.arxiv_2302_02454.hadamardTestRealUnitary`, `hadamardTestImagUnitary`: the explicit
  unitary operators on `Bool × ι` (1 ancilla qubit plus system register `ι`) implementing the
  Hadamard test circuits with `I` and `S†`, respectively.
* `Papers.arxiv_2302_02454.hadamardTestRealPMF`, `hadamardTestImagPMF`: ancilla measurement
  distributions derived from `Cslib.Quantum.measure`.
* `Papers.arxiv_2302_02454.hadamardEstimate`, `hadamardLevelPMF`: the empirical complex
  estimator `Z` from `m` real-part and `m` imaginary-part independent Hadamard test executions.

## Main results

* `Papers.arxiv_2302_02454.inner_unitaryPow_sub_overlap_le`: for any unit eigenstate `ψ₀` of a
  unitary `U` with eigenvalue `e^{i λ₀}` and any unit state `ψ`,
  `‖⟨ψ | U^k | ψ⟩ - p₀ e^{i k λ₀}‖ ≤ 1 - p₀`.
* `Papers.arxiv_2302_02454.inner_unitaryPow_eq_sum_eigenbasis`: spectral expansion
  `⟨ψ | U^k | ψ⟩ = ∑_m p_m e^{i k λ_m}` in any orthonormal eigenbasis of `U`.
* `Papers.arxiv_2302_02454.hadamardTestRealPMF_expect`, `hadamardTestImagPMF_expect`: exact
  unbiasedness of the real and imaginary Hadamard test outcomes.
* `Papers.arxiv_2302_02454.hadamardLevelPMF_prob_ge_lt`: strict Hoeffding tail bound
  `ℙ(‖Z - ⟨ψ | V | ψ⟩‖ ≥ α) < 4 exp(-m α² / 4)` for `m ≥ 1` and `α > 0`.
-/

public section

namespace Papers.arxiv_2302_02454

open Matrix Finset
open scoped BigOperators ENNReal

section SpectralOverlap

variable {ι : Type*} [Fintype ι]

/-- Squared overlap `p = |⟨ψ₀ | ψ⟩|²` between a quantum state `ψ` and an eigenstate `ψ₀`. -/
noncomputable def overlap (ψ ψ₀ : EuclideanSpace ℂ ι) : ℝ :=
  ‖@inner ℂ _ _ ψ₀ ψ‖ ^ 2

/-- Overlap is always nonnegative. -/
theorem overlap_nonneg (ψ ψ₀ : EuclideanSpace ℂ ι) : 0 ≤ overlap ψ ψ₀ :=
  sq_nonneg _

/-- For normalized quantum states `‖ψ‖ = 1` and `‖ψ₀‖ = 1`, the overlap lies in `[0, 1]`. -/
theorem overlap_le_one {ψ ψ₀ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1) :
    overlap ψ ψ₀ ≤ 1 := by
  unfold overlap
  have hcs : ‖@inner ℂ _ _ ψ₀ ψ‖ ≤ 1 := by
    calc
      ‖@inner ℂ _ _ ψ₀ ψ‖ ≤ ‖ψ₀‖ * ‖ψ‖ := norm_inner_le_norm ψ₀ ψ
      _ = 1 := by rw [hψ₀, hψ, mul_one]
  nlinarith [norm_nonneg (@inner ℂ _ _ ψ₀ ψ)]

/-- Parseval identity for overlaps with an orthonormal basis: `∑_m |⟨b_m | ψ⟩|² = ‖ψ‖²`. -/
theorem sum_overlap_eigenbasis (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (ψ : EuclideanSpace ℂ ι) :
    ∑ m, overlap ψ (b m) = ‖ψ‖ ^ 2 := by
  have h := b.sum_sq_norm_inner_right ψ
  simpa [overlap] using h

variable [DecidableEq ι]

/-- Overlap of a state `ψ` with a computational basis state `|x⟩` equals `‖ψ_x‖²`. -/
theorem overlap_ket (ψ : EuclideanSpace ℂ ι) (x : ι) :
    overlap ψ (Cslib.Quantum.ket x) = ‖ψ.ofLp x‖ ^ 2 := by
  unfold overlap
  rw [PiLp.inner_apply, Finset.sum_eq_single x]
  · simp [Cslib.Quantum.ket_apply]
  · intro y _ hy
    simp [Cslib.Quantum.ket_apply, hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Action of a unitary power `U ^ k` on an eigenvector `ψ₀` with eigenvalue `e^{i λ₀}`. -/
theorem unitaryEquiv_pow_eigenvector (U : unitaryGroup ι ℂ) {ψ₀ : EuclideanSpace ℂ ι} {lam₀ : ℝ}
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀) (k : ℕ) :
    Cslib.Quantum.unitaryEquiv (U ^ k) ψ₀ = Complex.exp (Complex.I * (k : ℝ) * lam₀) • ψ₀ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', Cslib.Quantum.unitaryEquiv_mul, ih, map_smul, heig, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Core spectral perturbation bound: for any unitary `U`, unit eigenstate `ψ₀` with eigenvalue
`e^{i λ₀}`, and unit state `ψ`, the expectation `⟨ψ | U^k | ψ⟩` lies within `1 - p₀` of
`p₀ e^{i k λ₀}`. -/
theorem inner_unitaryPow_sub_overlap_le (U : unitaryGroup ι ℂ)
    {ψ ψ₀ : EuclideanSpace ℂ ι} {lam₀ : ℝ}
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀) (k : ℕ) :
    ‖@inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ k) ψ) -
      (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * (k : ℝ) * lam₀)‖ ≤ 1 - overlap ψ ψ₀ := by
  set c : ℂ := @inner ℂ _ _ ψ₀ ψ
  set φ : EuclideanSpace ℂ ι := ψ - c • ψ₀
  set Uk := Cslib.Quantum.unitaryEquiv (U ^ k)
  set phase : ℂ := Complex.exp (Complex.I * (k : ℝ) * lam₀)
  have hUk_eig : Uk ψ₀ = phase • ψ₀ := unitaryEquiv_pow_eigenvector U heig k
  have hinner_ψ₀ : @inner ℂ _ _ ψ₀ ψ₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ₀]
    simp
  have horth : @inner ℂ _ _ ψ₀ φ = 0 := by
    simp [φ, inner_sub_right, inner_smul_right, hψ₀, c]
  have horth' : @inner ℂ _ _ φ ψ₀ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have horth_Uk : @inner ℂ _ _ ψ₀ (Uk φ) = 0 := by
    have hiso : @inner ℂ _ _ (Uk ψ₀) (Uk φ) = @inner ℂ _ _ ψ₀ φ := Uk.inner_map_map ψ₀ φ
    rw [hUk_eig, inner_smul_left, horth] at hiso
    have hphase_ne : (starRingEnd ℂ) phase ≠ 0 := by
      simp [phase, Complex.exp_ne_zero]
    exact (mul_eq_zero.mp hiso).resolve_left hphase_ne
  have hdecomp : ψ = c • ψ₀ + φ := by simp [φ]
  have hnorm_φ : ‖φ‖ ^ 2 = 1 - overlap ψ ψ₀ := by
    have hsq : ‖c • ψ₀ + φ‖ ^ 2 = ‖c • ψ₀‖ ^ 2 + ‖φ‖ ^ 2 := by
      have hre : (@inner ℂ _ _ (c • ψ₀) φ).re = 0 := by
        rw [inner_smul_left, horth, mul_zero, Complex.zero_re]
      have h := norm_add_sq (𝕜 := ℂ) (c • ψ₀) φ
      simp only [RCLike.re_to_complex, hre, mul_zero, add_zero] at h
      exact h
    rw [← hdecomp, hψ, one_pow, norm_smul, hψ₀, mul_one] at hsq
    unfold overlap
    linarith
  have hexp : @inner ℂ _ _ ψ (Uk ψ) =
      (overlap ψ ψ₀ : ℂ) * phase + @inner ℂ _ _ φ (Uk φ) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, hUk_eig, smul_smul, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, hinner_ψ₀, horth', horth_Uk,
      mul_zero, add_zero, zero_add, mul_one]
    have hcc : c * phase * (starRingEnd ℂ) c = (overlap ψ ψ₀ : ℂ) * phase := by
      have hmul : (starRingEnd ℂ) c * c = (overlap ψ ψ₀ : ℂ) := by
        unfold overlap
        rw [RCLike.conj_mul]
        simp [c]
      calc
        c * phase * (starRingEnd ℂ) c = ((starRingEnd ℂ) c * c) * phase := by ring
        _ = (overlap ψ ψ₀ : ℂ) * phase := by rw [hmul]
    rw [hcc]
  rw [hexp, add_sub_cancel_left]
  calc
    ‖@inner ℂ _ _ φ (Uk φ)‖ ≤ ‖φ‖ * ‖Uk φ‖ := norm_inner_le_norm φ (Uk φ)
    _ = ‖φ‖ ^ 2 := by rw [Uk.norm_map, sq]
    _ = 1 - overlap ψ ψ₀ := hnorm_φ

/-- Spectral expansion of `⟨ψ | U^k | ψ⟩` in an orthonormal eigenbasis `{|ψ_m⟩}` of `U` with
eigenvalues `{e^{i λ_m}}` (Section 1 & proof of Lemma 1 of `arXiv:2302.02454`). -/
theorem inner_unitaryPow_eq_sum_eigenbasis (U : unitaryGroup ι ℂ)
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (heig : ∀ m, Cslib.Quantum.unitaryEquiv U (b m) = Complex.exp (Complex.I * lam m) • b m)
    (ψ : EuclideanSpace ℂ ι) (k : ℕ) :
    @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ k) ψ) =
      ∑ m, (overlap ψ (b m) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * lam m) := by
  set Uk := Cslib.Quantum.unitaryEquiv (U ^ k)
  have hUk_b (m : ι) : Uk (b m) = Complex.exp (Complex.I * (k : ℝ) * lam m) • b m :=
    unitaryEquiv_pow_eigenvector U (heig m) k
  have hparse : @inner ℂ _ _ ψ (Uk ψ) =
      ∑ m, @inner ℂ _ _ (b m) (Uk ψ) * @inner ℂ _ _ ψ (b m) := by
    have h := b.sum_inner_mul_inner ψ (Uk ψ)
    rw [← h]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [hparse]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hrepr : @inner ℂ _ _ (b m) (Uk ψ) =
      Complex.exp (Complex.I * (k : ℝ) * lam m) * @inner ℂ _ _ (b m) ψ := by
    have hsum := (b.sum_repr' ψ).symm
    conv_lhs => rw [hsum]
    rw [map_sum, inner_sum]
    rw [Finset.sum_eq_single m]
    · rw [map_smul, hUk_b m, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        b.orthonormal.1 m]
      simp [mul_comm]
    · intro j _ hjm
      rw [map_smul, hUk_b j, inner_smul_right, inner_smul_right, b.orthonormal.2 hjm.symm]
      simp
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  have hconj : @inner ℂ _ _ ψ (b m) = (starRingEnd ℂ) (@inner ℂ _ _ (b m) ψ) :=
    (inner_conj_symm ψ (b m)).symm
  rw [hrepr, hconj]
  have hprod : (starRingEnd ℂ) (@inner ℂ _ _ (b m) ψ) * @inner ℂ _ _ (b m) ψ =
      (overlap ψ (b m) : ℂ) := by
    unfold overlap
    rw [RCLike.conj_mul]
    simp
  calc
    Complex.exp (Complex.I * (k : ℝ) * lam m) * @inner ℂ _ _ (b m) ψ *
        (starRingEnd ℂ) (@inner ℂ _ _ (b m) ψ)
        = ((starRingEnd ℂ) (@inner ℂ _ _ (b m) ψ) * @inner ℂ _ _ (b m) ψ) *
          Complex.exp (Complex.I * (k : ℝ) * lam m) := by ring
    _ = (overlap ψ (b m) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * lam m) := by rw [hprod]

end SpectralOverlap

section HadamardCircuit

/-- Unitary `H ⊗ I` applying the Hadamard gate to the single ancilla qubit. -/
noncomputable def ancillaHadamard (ι : Type*) [Fintype ι] [DecidableEq ι] :
    unitaryGroup (Bool × ι) ℂ :=
  ⟨Matrix.of (fun p q : Bool × ι ↦
      if p.2 = q.2 then Cslib.Quantum.Gate.hadamardMatrix p.1 q.1 else 0), by
    have hH2' : Cslib.Quantum.Gate.hadamardMatrix * star Cslib.Quantum.Gate.hadamardMatrix = 1 :=
      Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup.2
    rw [mem_unitaryGroup_iff]
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.mul_apply, star_apply, Fintype.sum_prod_type,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hx : x₁ = x₂
    · subst hx
      have hsum : ∀ b : Bool,
          ∑ x : ι, (if x₁ = x then Cslib.Quantum.Gate.hadamardMatrix b₁ b else 0) *
            star (if x₁ = x then Cslib.Quantum.Gate.hadamardMatrix b₂ b else 0) =
          Cslib.Quantum.Gate.hadamardMatrix b₁ b *
            star (Cslib.Quantum.Gate.hadamardMatrix b₂ b) := by
        intro b
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro x _ hne
          simp [Ne.symm hne]
        · intro hx1
          exact absurd (Finset.mem_univ x₁) hx1
      simp only [hsum, and_true]
      have hentry := congrFun (congrFun hH2' b₁) b₂
      simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply]
        using hentry
    · simp only [hx, and_false, ite_false]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : x₁ = x
      · subst h1
        simp [Ne.symm hx]
      · simp [h1]⟩

/-- Unitary `S† ⊗ I` applying the adjoint phase gate `S† = diag(1, -i)` to the ancilla qubit
(Figure 1(a) of `arXiv:2302.02454`). -/
noncomputable def ancillaPhaseAdj (ι : Type*) [Fintype ι] [DecidableEq ι] :
    unitaryGroup (Bool × ι) ℂ :=
  ⟨Matrix.of (fun p q : Bool × ι ↦ if p = q then (if p.1 then -Complex.I else 1) else 0), by
    rw [mem_unitaryGroup_iff]
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.mul_apply, star_apply, Fintype.sum_prod_type,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single x₁]
      · by_cases hb : b₁ = b₂
        · subst hb
          by_cases hx : x₁ = x₂
          · subst hx
            cases b₁ <;> simp
          · simp [hx, Ne.symm hx]
        · simp [hb, Ne.symm hb]
      · intro x _ hx
        simp [hx.symm]
      · intro hx
        exact absurd (Finset.mem_univ x₁) hx
    · intro b _ hb
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hb.symm]
    · intro hb
      exact absurd (Finset.mem_univ b₁) hb⟩

variable {ι : Type*} [Fintype ι]

/-- Initial product state `|0⟩ ⊗ |ψ⟩` on the composite register `Bool × ι` (1 ancilla qubit in
`|0⟩ = false` tensored with the system state `ψ`). -/
noncomputable def ancillaZeroState (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Bool × ι) :=
  WithLp.toLp 2 (fun p : Bool × ι ↦ if p.1 then 0 else ψ.ofLp p.2)

/-- Norm of `|0⟩ ⊗ |ψ⟩` equals `‖ψ‖`. -/
theorem norm_ancillaZeroState (ψ : EuclideanSpace ℂ ι) :
    ‖ancillaZeroState ψ‖ = ‖ψ‖ := by
  have hsq : ‖ancillaZeroState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [ancillaZeroState]
  nlinarith [norm_nonneg (ancillaZeroState ψ), norm_nonneg ψ]

private theorem map_fst_measure_toReal (Φ : EuclideanSpace ℂ (Bool × ι)) (hΦ : ‖Φ‖ = 1) (b : Bool) :
    (((Cslib.Quantum.measure Φ hΦ).map Prod.fst) b).toReal = ∑ x : ι, ‖Φ.ofLp (b, x)‖ ^ 2 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [Cslib.Quantum.measure_apply, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  · intro c _ hc
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [hc.symm]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

variable [DecidableEq ι]

/-- Controlled unitary `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` acting on `Bool × ι` (Figure 1 of
`arXiv:2302.02454`). -/
noncomputable def controlledUnitary (V : unitaryGroup ι ℂ) : unitaryGroup (Bool × ι) ℂ :=
  ⟨Matrix.of (fun p q : Bool × ι ↦
      if p.1 = q.1 then
        if p.1 then (V : Matrix ι ι ℂ) p.2 q.2 else if p.2 = q.2 then 1 else 0
      else 0), by
    have hV2 : (V : Matrix ι ι ℂ) * star (V : Matrix ι ι ℂ) = 1 := V.2.2
    rw [mem_unitaryGroup_iff]
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.mul_apply, star_apply, Fintype.sum_prod_type,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [Finset.sum_eq_single b₁]
      · cases b₁
        · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
          rw [Finset.sum_eq_single x₁]
          · by_cases hx : x₁ = x₂
            · subst hx; simp
            · simp [hx, Ne.symm hx]
          · intro x _ hx; simp [hx.symm]
          · intro hx; exact absurd (Finset.mem_univ x₁) hx
        · simp only [↓reduceIte, true_and]
          have hentry := congrFun (congrFun hV2 x₁) x₂
          simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply]
            using hentry
      · intro b _ hne
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [hne.symm]
      · intro hb1
        exact absurd (Finset.mem_univ b₁) hb1
    · simp only [hb, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : b₁ = b
      · subst h1; simp [Ne.symm hb]
      · simp [h1]⟩

/-- Full Hadamard test circuit unitary `(H ⊗ I) · ctrl(V) · (H ⊗ I)` for the real part of
`⟨ψ | V | ψ⟩` (Figure 1(a) with gate `I`). -/
noncomputable def hadamardTestRealUnitary (V : unitaryGroup ι ℂ) : unitaryGroup (Bool × ι) ℂ :=
  ancillaHadamard ι * controlledUnitary V * ancillaHadamard ι

/-- Full Hadamard test circuit unitary `(H ⊗ I) · ctrl(V) · (S† ⊗ I) · (H ⊗ I)` for the
imaginary part of `⟨ψ | V | ψ⟩` (Figure 1(a) with gate `S†`). -/
noncomputable def hadamardTestImagUnitary (V : unitaryGroup ι ℂ) : unitaryGroup (Bool × ι) ℂ :=
  ancillaHadamard ι * controlledUnitary V * ancillaPhaseAdj ι * ancillaHadamard ι

/-- Output state of the real-part Hadamard test circuit on `|0⟩ ⊗ |ψ⟩`. -/
noncomputable def hadamardTestRealState (V : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι) :=
  Cslib.Quantum.unitaryEquiv (hadamardTestRealUnitary V) (ancillaZeroState ψ)

/-- Output state of the imaginary-part Hadamard test circuit on `|0⟩ ⊗ |ψ⟩`. -/
noncomputable def hadamardTestImagState (V : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι) :=
  Cslib.Quantum.unitaryEquiv (hadamardTestImagUnitary V) (ancillaZeroState ψ)

/-- Output states of the real-part Hadamard test preserve norm. -/
theorem norm_hadamardTestRealState (V : unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : ‖hadamardTestRealState V ψ‖ = 1 := by
  rw [hadamardTestRealState, (Cslib.Quantum.unitaryEquiv _).norm_map, norm_ancillaZeroState, hψ]

/-- Output states of the imaginary-part Hadamard test preserve norm. -/
theorem norm_hadamardTestImagState (V : unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : ‖hadamardTestImagState V ψ‖ = 1 := by
  rw [hadamardTestImagState, (Cslib.Quantum.unitaryEquiv _).norm_map, norm_ancillaZeroState, hψ]

private theorem ancillaHadamard_apply (φ : EuclideanSpace ℂ (Bool × ι)) (b : Bool) (x : ι) :
    (Cslib.Quantum.unitaryEquiv (ancillaHadamard ι) φ).ofLp (b, x) =
      ((Real.sqrt 2)⁻¹ : ℂ) * (φ.ofLp (false, x) + (if b then -1 else 1) * φ.ofLp (true, x)) := by
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hcol (c : Bool) :
      ∑ y : ι, (ancillaHadamard ι : Matrix (Bool × ι) (Bool × ι) ℂ) (b, x) (c, y) *
        φ.ofLp (c, y) =
      Cslib.Quantum.Gate.hadamardMatrix b c * φ.ofLp (c, x) := by
    rw [Finset.sum_eq_single x]
    · simp [ancillaHadamard]
    · intro y _ hy; simp [ancillaHadamard, hy.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [Fintype.sum_bool, hcol true, hcol false]
  cases b <;> simp [Cslib.Quantum.Gate.hadamardMatrix] <;> ring

private theorem ancillaPhaseAdj_apply (φ : EuclideanSpace ℂ (Bool × ι)) (b : Bool) (x : ι) :
    (Cslib.Quantum.unitaryEquiv (ancillaPhaseAdj ι) φ).ofLp (b, x) =
      (if b then -Complex.I else 1) * φ.ofLp (b, x) := by
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single x]
    · simp [ancillaPhaseAdj]
    · intro y _ hy; simp [ancillaPhaseAdj, hy.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro c _ hc
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [ancillaPhaseAdj, hc.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private theorem controlledUnitary_apply (V : unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ (Bool × ι)) (b : Bool) (x : ι) :
    (Cslib.Quantum.unitaryEquiv (controlledUnitary V) φ).ofLp (b, x) =
      if b then
        ∑ y : ι, (V : Matrix ι ι ℂ) x y * φ.ofLp (true, y)
      else φ.ofLp (false, x) := by
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp [controlledUnitary]
      · intro y _ hy; simp [controlledUnitary, hy.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [controlledUnitary]
  · intro c _ hc
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [controlledUnitary, hc.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private theorem hadamardTestRealState_apply (V : unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (b : Bool) (x : ι) :
    (hadamardTestRealState V ψ).ofLp (b, x) =
      (2 : ℂ)⁻¹ * (ψ.ofLp x + (if b then -1 else 1) * (Cslib.Quantum.unitaryEquiv V ψ).ofLp x) := by
  have hsq2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold hadamardTestRealState hadamardTestRealUnitary
  rw [Cslib.Quantum.unitaryEquiv_mul, Cslib.Quantum.unitaryEquiv_mul, ancillaHadamard_apply,
    controlledUnitary_apply, controlledUnitary_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ancillaHadamard_apply]
  have hsum :
      ∑ y : ι, (V : Matrix ι ι ℂ) x y *
        (Cslib.Quantum.unitaryEquiv (ancillaHadamard ι) (ancillaZeroState ψ)).ofLp (true, y) =
      ((Real.sqrt 2)⁻¹ : ℂ) * (Cslib.Quantum.unitaryEquiv V ψ).ofLp x := by
    simp only [ancillaHadamard_apply, ancillaZeroState, Bool.false_eq_true, ↓reduceIte,
      mul_zero, add_zero, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hsum]
  simp only [ancillaZeroState, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  set a : ℂ := ψ.ofLp x
  set c : ℂ := (Cslib.Quantum.unitaryEquiv V ψ).ofLp x
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    calc
      s * (s * a + s * c) = (s * s) * (a + c) := by ring
      _ = (2 : ℂ)⁻¹ * (a + c) := by rw [hsq2]
  · simp only [↓reduceIte]
    calc
      s * (s * a + -1 * (s * c)) = (s * s) * (a + -1 * c) := by ring
      _ = (2 : ℂ)⁻¹ * (a + -1 * c) := by rw [hsq2]

private theorem hadamardTestImagState_apply (V : unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (b : Bool) (x : ι) :
    (hadamardTestImagState V ψ).ofLp (b, x) =
      (2 : ℂ)⁻¹ *
        (ψ.ofLp x + (if b then Complex.I else -Complex.I) *
          (Cslib.Quantum.unitaryEquiv V ψ).ofLp x) := by
  have hsq2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold hadamardTestImagState hadamardTestImagUnitary
  rw [Cslib.Quantum.unitaryEquiv_mul, Cslib.Quantum.unitaryEquiv_mul,
    Cslib.Quantum.unitaryEquiv_mul, ancillaHadamard_apply, controlledUnitary_apply,
    controlledUnitary_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ancillaPhaseAdj_apply, ancillaHadamard_apply]
  have hsum :
      ∑ y : ι, (V : Matrix ι ι ℂ) x y *
        (Cslib.Quantum.unitaryEquiv (ancillaPhaseAdj ι)
          (Cslib.Quantum.unitaryEquiv (ancillaHadamard ι) (ancillaZeroState ψ))).ofLp (true, y) =
      (-Complex.I) * ((Real.sqrt 2)⁻¹ : ℂ) * (Cslib.Quantum.unitaryEquiv V ψ).ofLp x := by
    simp only [ancillaPhaseAdj_apply, ancillaHadamard_apply, ancillaZeroState,
      Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, Cslib.Quantum.unitaryEquiv_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hsum]
  simp only [ancillaZeroState, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, one_mul]
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  set a : ℂ := ψ.ofLp x
  set c : ℂ := (Cslib.Quantum.unitaryEquiv V ψ).ofLp x
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    calc
      s * (s * a + -Complex.I * s * c) = (s * s) * (a + -Complex.I * c) := by ring
      _ = (2 : ℂ)⁻¹ * (a + -Complex.I * c) := by rw [hsq2]
  · simp only [↓reduceIte]
    calc
      s * (s * a + -1 * (-Complex.I * s * c)) = (s * s) * (a + Complex.I * c) := by ring
      _ = (2 : ℂ)⁻¹ * (a + Complex.I * c) := by rw [hsq2]

/-- Distribution of the ancilla qubit measurement in the real-part Hadamard test circuit. -/
noncomputable def hadamardTestRealPMF (V : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) : PMF Bool :=
  (Cslib.Quantum.measure (hadamardTestRealState V ψ) (norm_hadamardTestRealState V hψ)).map
    Prod.fst

/-- Distribution of the ancilla qubit measurement in the imaginary-part Hadamard test circuit. -/
noncomputable def hadamardTestImagPMF (V : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) : PMF Bool :=
  (Cslib.Quantum.measure (hadamardTestImagState V ψ) (norm_hadamardTestImagState V hψ)).map
    Prod.fst

private theorem sum_norm_half_add_smul_sq (V : unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (α : ℂ) (hα : ‖α‖ = 1) :
    ∑ x : ι, ‖(2 : ℂ)⁻¹ * (ψ.ofLp x + α * (Cslib.Quantum.unitaryEquiv V ψ).ofLp x)‖ ^ 2 =
      (1 + (α * @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv V ψ)).re) / 2 := by
  set v : EuclideanSpace ℂ ι := Cslib.Quantum.unitaryEquiv V ψ
  have hv : ‖v‖ = 1 := by rw [(Cslib.Quantum.unitaryEquiv V).norm_map, hψ]
  have hsum :
      ∑ x : ι, ‖(2 : ℂ)⁻¹ * (ψ.ofLp x + α * v.ofLp x)‖ ^ 2 =
        (1 / 4 : ℝ) * ‖ψ + α • v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [norm_mul, mul_pow]
    have hinv : ‖(2 : ℂ)⁻¹‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hinv]
    rfl
  rw [hsum]
  have hexpand := norm_add_sq (𝕜 := ℂ) ψ (α • v)
  simp only [RCLike.re_to_complex, inner_smul_right, norm_smul, hψ, hα, hv,
    one_pow, mul_one] at hexpand
  linarith

/-- Exact Born-rule probability of ancilla outcome `b` in the real-part Hadamard test. -/
theorem hadamardTestRealPMF_toReal (V : unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (b : Bool) :
    (hadamardTestRealPMF V ψ hψ b).toReal =
      (1 + (if b then -1 else 1) * (@inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv V ψ)).re) / 2 := by
  unfold hadamardTestRealPMF
  rw [map_fst_measure_toReal]
  have hpt :
      ∑ x : ι, ‖(hadamardTestRealState V ψ).ofLp (b, x)‖ ^ 2 =
        ∑ x : ι, ‖(2 : ℂ)⁻¹ *
          (ψ.ofLp x + (if b then (-1 : ℂ) else 1) *
            (Cslib.Quantum.unitaryEquiv V ψ).ofLp x)‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hadamardTestRealState_apply]
  rw [hpt, sum_norm_half_add_smul_sq V hψ (if b then (-1 : ℂ) else 1) (by cases b <;> simp)]
  cases b <;> simp

/-- Exact Born-rule probability of ancilla outcome `b` in the imaginary-part Hadamard test. -/
theorem hadamardTestImagPMF_toReal (V : unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (b : Bool) :
    (hadamardTestImagPMF V ψ hψ b).toReal =
      (1 + (if b then -1 else 1) * (@inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv V ψ)).im) / 2 := by
  unfold hadamardTestImagPMF
  rw [map_fst_measure_toReal]
  have hpt :
      ∑ x : ι, ‖(hadamardTestImagState V ψ).ofLp (b, x)‖ ^ 2 =
        ∑ x : ι, ‖(2 : ℂ)⁻¹ *
          (ψ.ofLp x + (if b then Complex.I else -Complex.I) *
            (Cslib.Quantum.unitaryEquiv V ψ).ofLp x)‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hadamardTestImagState_apply]
  rw [hpt, sum_norm_half_add_smul_sq V hψ (if b then Complex.I else -Complex.I)
    (by cases b <;> simp)]
  cases b <;> simp

/-- Real-valued readout of a single Hadamard test ancilla measurement: `+1` for `|0⟩` (`false`)
and `-1` for `|1⟩` (`true`). -/
def hadamardOutcome (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Unbiasedness of the real-part Hadamard test outcome. -/
theorem hadamardTestRealPMF_expect (V : unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    ∑ b : Bool, (hadamardTestRealPMF V ψ hψ b).toReal * hadamardOutcome b =
      (@inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv V ψ)).re := by
  rw [Fintype.sum_bool, hadamardTestRealPMF_toReal, hadamardTestRealPMF_toReal]
  simp only [hadamardOutcome, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Unbiasedness of the imaginary-part Hadamard test outcome. -/
theorem hadamardTestImagPMF_expect (V : unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    ∑ b : Bool, (hadamardTestImagPMF V ψ hψ b).toReal * hadamardOutcome b =
      (@inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv V ψ)).im := by
  rw [Fintype.sum_bool, hadamardTestImagPMF_toReal, hadamardTestImagPMF_toReal]
  simp only [hadamardOutcome, Bool.false_eq_true, ↓reduceIte]
  ring

end HadamardCircuit

section StrictHoeffding

/-- Strict Hoeffding MGF bound for a centered `{+1, -1}`-valued Bernoulli variable:
for every `p ∈ [0, 1]` and `t > 0`, `p e^{2(1-p)t} + (1-p) e^{-2pt} < e^{t²/2}`. -/
private theorem bernoulli_mgf_lt_exp {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) :
    p * Real.exp (2 * (1 - p) * t) + (1 - p) * Real.exp (-2 * p * t) < Real.exp (t ^ 2 / 2) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have h0 : (-2 : ℝ) * 0 * t = 0 := by ring
    rw [h0]
    simp only [zero_mul, sub_zero, Real.exp_zero, zero_add, one_mul]
    exact Real.one_lt_exp_iff.mpr (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · have h0 : (2 : ℝ) * (1 - 1) * t = 0 := by ring
    rw [h0]
    simp only [sub_self, zero_mul, Real.exp_zero, mul_one, add_zero]
    exact Real.one_lt_exp_iff.mpr (by positivity)
  set d : ℝ → ℝ := fun y ↦ p * Real.exp y + (1 - p)
  have hd_pos (y : ℝ) : 0 < d y := by
    have h1 : 0 < p * Real.exp y := mul_pos hp_pos (Real.exp_pos y)
    dsimp only [d]
    linarith
  set q : ℝ → ℝ := fun y ↦ p * Real.exp y / d y
  set f : ℝ → ℝ := fun y ↦ y ^ 2 / 8 - (Real.log (d y) - p * y)
  set f' : ℝ → ℝ := fun y ↦ y / 4 - (q y - p)
  have hd_deriv (y : ℝ) : HasDerivAt d (p * Real.exp y) y := by
    have h1 : HasDerivAt (fun z ↦ p * Real.exp z) (p * Real.exp y) y :=
      (Real.hasDerivAt_exp y).const_mul p
    simpa [d] using h1.add_const (1 - p)
  have hq_deriv (y : ℝ) : HasDerivAt q (q y * (1 - q y)) y := by
    have hnum : HasDerivAt (fun z ↦ p * Real.exp z) (p * Real.exp y) y :=
      (Real.hasDerivAt_exp y).const_mul p
    have hdiv := hnum.div (hd_deriv y) (ne_of_gt (hd_pos y))
    have hval : (p * Real.exp y * d y - p * Real.exp y * (p * Real.exp y)) / d y ^ 2 =
        q y * (1 - q y) := by
      have hne : d y ≠ 0 := ne_of_gt (hd_pos y)
      dsimp only [q, d] at hne ⊢
      field_simp
    rwa [hval] at hdiv
  have hf_deriv (y : ℝ) : HasDerivAt f (f' y) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 8) (y / 4) y := by
      have := (hasDerivAt_pow 2 y).div_const (8 : ℝ)
      convert this using 1
      ring
    have h2 : HasDerivAt (fun z ↦ Real.log (d z)) (q y) y := by
      simpa [q] using (hd_deriv y).log (ne_of_gt (hd_pos y))
    have h3 : HasDerivAt (fun z ↦ p * z) p y := by
      simpa using (hasDerivAt_id y).const_mul p
    exact h1.sub (h2.sub h3)
  have hf'_deriv (y : ℝ) : HasDerivAt f' ((q y - 1 / 2) ^ 2) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z / 4) (1 / 4) y := by
      simpa using (hasDerivAt_id y).div_const (4 : ℝ)
    have h2 : HasDerivAt (fun z ↦ q z - p) (q y * (1 - q y)) y :=
      (hq_deriv y).sub_const p
    have h3 := h1.sub h2
    have hval : 1 / 4 - q y * (1 - q y) = (q y - 1 / 2) ^ 2 := by ring
    rwa [hval] at h3
  have hf'_mono : Monotone f' := by
    apply monotone_of_deriv_nonneg (fun y ↦ (hf'_deriv y).differentiableAt)
    intro y
    rw [(hf'_deriv y).deriv]
    exact sq_nonneg _
  have hf'_zero : f' 0 = 0 := by
    dsimp only [f', q, d]
    rw [Real.exp_zero, mul_one]
    have hsum : p + (1 - p) = 1 := by ring
    rw [hsum, div_one]
    ring
  have hf'_pos : ∀ y : ℝ, 0 < y → 0 < f' y := by
    intro y hy
    have hge : 0 ≤ f' y := by
      rw [← hf'_zero]
      exact hf'_mono (le_of_lt hy)
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      have hconst : ∀ z ∈ Set.Ioo (0 : ℝ) y, f' z = 0 := by
        intro z hz
        have hlo : 0 ≤ f' z := by rw [← hf'_zero]; exact hf'_mono (le_of_lt hz.1)
        have hhi : f' z ≤ 0 := by rw [heq]; exact hf'_mono (le_of_lt hz.2)
        linarith
      have hderiv_zero : ∀ z ∈ Set.Ioo (0 : ℝ) y, deriv f' z = 0 := by
        intro z hz
        have hev : f' =ᶠ[nhds z] fun _ ↦ (0 : ℝ) :=
          Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2) hconst
        rw [hev.deriv_eq, deriv_const]
      have hz1 : y / 3 ∈ Set.Ioo (0 : ℝ) y := ⟨by linarith, by linarith⟩
      have hz2 : 2 * y / 3 ∈ Set.Ioo (0 : ℝ) y := ⟨by linarith, by linarith⟩
      have hq1 : q (y / 3) = 1 / 2 := by
        have h := hderiv_zero (y / 3) hz1
        rw [(hf'_deriv (y / 3)).deriv] at h
        nlinarith [sq_eq_zero_iff.mp h]
      have hq2 : q (2 * y / 3) = 1 / 2 := by
        have h := hderiv_zero (2 * y / 3) hz2
        rw [(hf'_deriv (2 * y / 3)).deriv] at h
        nlinarith [sq_eq_zero_iff.mp h]
      have he1 : p * Real.exp (y / 3) = 1 - p := by
        have hne : d (y / 3) ≠ 0 := ne_of_gt (hd_pos (y / 3))
        dsimp only [q, d] at hq1 hne
        have := (div_eq_iff hne).mp hq1
        linarith
      have he2 : p * Real.exp (2 * y / 3) = 1 - p := by
        have hne : d (2 * y / 3) ≠ 0 := ne_of_gt (hd_pos (2 * y / 3))
        dsimp only [q, d] at hq2 hne
        have := (div_eq_iff hne).mp hq2
        linarith
      have hexp_eq : Real.exp (y / 3) = Real.exp (2 * y / 3) :=
        mul_left_cancel₀ (ne_of_gt hp_pos) (by linarith)
      have := Real.exp_injective hexp_eq
      linarith
  have hf_strict : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun y _ ↦ (hf_deriv y).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf_deriv y).deriv]
      exact hf'_pos y hy
  have hf0 : f 0 = 0 := by
    dsimp only [f, d]
    rw [Real.exp_zero, mul_one]
    have hsum : p + (1 - p) = 1 := by ring
    rw [hsum, Real.log_one]
    ring
  have hf_pos : 0 < f (2 * t) := by
    rw [← hf0]
    exact hf_strict (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (show 2 * t ∈ Set.Ici 0 by simp; linarith) (by linarith)
  have hlog_lt : Real.log (d (2 * t)) - 2 * p * t < t ^ 2 / 2 := by
    dsimp only [f] at hf_pos
    linarith
  have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
  have hlhs : Real.exp (Real.log (d (2 * t)) - 2 * p * t) =
      p * Real.exp (2 * (1 - p) * t) + (1 - p) * Real.exp (-2 * p * t) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hd_pos (2 * t))]
    dsimp only [d]
    rw [add_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · congr 1; ring
    · congr 1; ring
  rwa [hlhs] at hexp_lt

private theorem pi_bernoulli_upper_tail_lt (p : PMF Bool) {m : ℕ} (hm : 1 ≤ m)
    {γ : ℝ} (hγ : 0 < γ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ p).toOuterMeasure
      {ω | (∑ b : Bool, (p b).toReal * hadamardOutcome b) + γ ≤
        (∑ i : Fin m, hadamardOutcome (ω i)) / m}).toReal <
      Real.exp (-(m * γ ^ 2) / 2) := by
  set P := Cslib.Probability.PMF.pi fun _ : Fin m ↦ p
  set μ : ℝ := ∑ b : Bool, (p b).toReal * hadamardOutcome b
  set p₀ : ℝ := (p false).toReal
  set p₁ : ℝ := (p true).toReal
  have hp_sum : p₀ + p₁ = 1 := by
    have h := PMF.tsum_coe p
    rw [tsum_fintype, Fintype.sum_bool] at h
    have hreal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top p true) (PMF.apply_ne_top p false),
      ENNReal.toReal_one] at hreal
    linarith
  have hp0 : 0 ≤ p₀ := ENNReal.toReal_nonneg
  have hp1 : p₀ ≤ 1 := by linarith [show 0 ≤ p₁ from ENNReal.toReal_nonneg]
  have hp1_eq : p₁ = 1 - p₀ := by linarith
  have hμ : μ = 2 * p₀ - 1 := by
    dsimp only [μ]
    rw [Fintype.sum_bool]
    simp only [hadamardOutcome, Bool.false_eq_true, ↓reduceIte]
    change p₁ * (-1) + p₀ * 1 = 2 * p₀ - 1
    linarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmgf_one :
      ∑ b : Bool, (p b).toReal * Real.exp (γ * (hadamardOutcome b - μ)) <
        Real.exp (γ ^ 2 / 2) := by
    rw [Fintype.sum_bool]
    simp only [hadamardOutcome, Bool.false_eq_true, ↓reduceIte]
    have h1 : γ * (1 - μ) = 2 * (1 - p₀) * γ := by rw [hμ]; ring
    have h2 : γ * (-1 - μ) = -2 * p₀ * γ := by rw [hμ]; ring
    rw [h1, h2]
    change p₁ * Real.exp (-2 * p₀ * γ) + p₀ * Real.exp (2 * (1 - p₀) * γ) < _
    rw [hp1_eq, add_comm]
    exact bernoulli_mgf_lt_exp hp0 hp1 hγ
  have hmgf_nonneg :
      0 ≤ ∑ b : Bool, (p b).toReal * Real.exp (γ * (hadamardOutcome b - μ)) :=
    Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.exp_pos _))
  have hmgf_pow :
      (∑ b : Bool, (p b).toReal * Real.exp (γ * (hadamardOutcome b - μ))) ^ m <
        Real.exp (m * (γ ^ 2 / 2)) := by
    calc
      (∑ b : Bool, (p b).toReal * Real.exp (γ * (hadamardOutcome b - μ))) ^ m
          < (Real.exp (γ ^ 2 / 2)) ^ m :=
            pow_lt_pow_left₀ hmgf_one hmgf_nonneg (Nat.ne_of_gt hm)
      _ = Real.exp (m * (γ ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
  have hmgf_eq :
      ∑ ω : Fin m → Bool, (P ω).toReal *
          Real.exp (γ * ∑ i : Fin m, (hadamardOutcome (ω i) - μ)) =
        (∑ b : Bool, (p b).toReal * Real.exp (γ * (hadamardOutcome b - μ))) ^ m := by
    have hprod :
        ∏ _i : Fin m, (∑ b : Bool, (p b).toReal * Real.exp (γ * (hadamardOutcome b - μ))) =
          ∑ ω : Fin m → Bool, ∏ i : Fin m,
            ((p (ω i)).toReal * Real.exp (γ * (hadamardOutcome (ω i) - μ))) :=
      Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦
        (p b).toReal * Real.exp (γ * (hadamardOutcome b - μ)))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    rw [hprod]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    simp only [P, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  set E : Set (Fin m → Bool) := {ω | μ + γ ≤ (∑ i : Fin m, hadamardOutcome (ω i)) / m}
  have hmarkov :
      Real.exp (m * γ ^ 2) * (P.toOuterMeasure E).toReal ≤
        ∑ ω : Fin m → Bool, (P ω).toReal *
          Real.exp (γ * ∑ i : Fin m, (hadamardOutcome (ω i) - μ)) := by
    classical
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    split_ifs with hω
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      have hdiv : μ + γ ≤ (∑ i : Fin m, hadamardOutcome (ω i)) / m := hω
      have hmul := (le_div_iff₀ hmR).mp hdiv
      have hsum_sub :
          ∑ i : Fin m, (hadamardOutcome (ω i) - μ) =
            (∑ i : Fin m, hadamardOutcome (ω i)) - m * μ := by
        simp [Finset.sum_sub_distrib]
      rw [hsum_sub]
      nlinarith
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.exp_pos _))
  have hlt : Real.exp (m * γ ^ 2) * (P.toOuterMeasure E).toReal <
      Real.exp (m * (γ ^ 2 / 2)) := by
    linarith [hmarkov, hmgf_eq, hmgf_pow]
  have hexp_pos : 0 < Real.exp (m * γ ^ 2) := Real.exp_pos _
  have hdiv := (lt_div_iff₀' hexp_pos).mpr hlt
  have hrew : Real.exp (m * (γ ^ 2 / 2)) / Real.exp (m * γ ^ 2) =
      Real.exp (-(m * γ ^ 2) / 2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rwa [hrew] at hdiv

private theorem pi_bernoulli_lower_tail_lt (p : PMF Bool) {m : ℕ} (hm : 1 ≤ m)
    {γ : ℝ} (hγ : 0 < γ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ p).toOuterMeasure
      {ω | (∑ i : Fin m, hadamardOutcome (ω i)) / m ≤
        (∑ b : Bool, (p b).toReal * hadamardOutcome b) - γ}).toReal <
      Real.exp (-(m * γ ^ 2) / 2) := by
  set q : PMF Bool := p.map (!·)
  have hq_apply (b : Bool) : q b = p (!b) := by
    simp only [q, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;> simp
  have hmean : ∑ b : Bool, (q b).toReal * hadamardOutcome b =
      -(∑ b : Bool, (p b).toReal * hadamardOutcome b) := by
    rw [Fintype.sum_bool, Fintype.sum_bool, hq_apply true, hq_apply false]
    simp only [Bool.not_true, Bool.not_false, hadamardOutcome, Bool.false_eq_true, ↓reduceIte]
    ring
  have hmap_pi : (Cslib.Probability.PMF.pi fun _ : Fin m ↦ q) =
      (Cslib.Probability.PMF.pi fun _ : Fin m ↦ p).map (fun ω i ↦ !(ω i)) :=
    Cslib.Probability.PMF.pi_map (fun _ : Fin m ↦ p) (fun _ b ↦ !b)
  have hpre :
      (Cslib.Probability.PMF.pi fun _ : Fin m ↦ p).toOuterMeasure
        {ω | (∑ i : Fin m, hadamardOutcome (ω i)) / m ≤
          (∑ b : Bool, (p b).toReal * hadamardOutcome b) - γ} =
      (Cslib.Probability.PMF.pi fun _ : Fin m ↦ q).toOuterMeasure
        {ω | (∑ b : Bool, (q b).toReal * hadamardOutcome b) + γ ≤
          (∑ i : Fin m, hadamardOutcome (ω i)) / m} := by
    rw [hmap_pi, PMF.toOuterMeasure_map_apply]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmean]
    have hneg : ∑ i : Fin m, hadamardOutcome (!(ω i)) =
        -(∑ i : Fin m, hadamardOutcome (ω i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases ω i <;> simp [hadamardOutcome]
    rw [hneg, neg_div]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact pi_bernoulli_upper_tail_lt q hm hγ

/-- Strict two-sided Hoeffding inequality for the empirical mean of `m ≥ 1` independent
`{±1}`-valued Hadamard test outcomes: for any `γ > 0`, the failure probability is strictly
less than `2 exp(-m γ² / 2)`. -/
theorem pi_bernoulli_abs_sub_ge_lt (p : PMF Bool) {m : ℕ} (hm : 1 ≤ m)
    {γ : ℝ} (hγ : 0 < γ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ p).toOuterMeasure
      {ω | γ ≤ |(∑ i : Fin m, hadamardOutcome (ω i)) / m -
        ∑ b : Bool, (p b).toReal * hadamardOutcome b|}).toReal <
      2 * Real.exp (-(m * γ ^ 2) / 2) := by
  have hle := Cslib.Probability.PMF.toOuterMeasure_abs_sub_ge_toReal_le
    (Cslib.Probability.PMF.pi fun _ : Fin m ↦ p)
    (fun ω ↦ (∑ i : Fin m, hadamardOutcome (ω i)) / m)
    (∑ b : Bool, (p b).toReal * hadamardOutcome b) γ
  have hup := pi_bernoulli_upper_tail_lt p hm hγ
  have hlo := pi_bernoulli_lower_tail_lt p hm hγ
  linarith

section LevelEstimator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Empirical complex estimator `Z` built from `m` real-part and `m` imaginary-part Hadamard
test outcomes (`Algorithms 1 and 2` of `arXiv:2302.02454`). -/
noncomputable def hadamardEstimate (m : ℕ)
    (ω : (Fin m → Bool) × (Fin m → Bool)) : ℂ :=
  ⟨(∑ i : Fin m, hadamardOutcome (ω.1 i)) / m,
    (∑ i : Fin m, hadamardOutcome (ω.2 i)) / m⟩

/-- Joint distribution of `m` independent real-part and `m` independent imaginary-part Hadamard
test executions for a unitary `V` and normalized state `ψ`. -/
noncomputable def hadamardLevelPMF (V : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (m : ℕ) : PMF ((Fin m → Bool) × (Fin m → Bool)) :=
  (Cslib.Probability.PMF.pi fun _ : Fin m ↦ hadamardTestRealPMF V ψ hψ).bind fun r ↦
    (Cslib.Probability.PMF.pi fun _ : Fin m ↦ hadamardTestImagPMF V ψ hψ).map fun i ↦ (r, i)

private theorem hadamardLevelPMF_map_fst (V : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (m : ℕ) :
    (hadamardLevelPMF V ψ hψ m).map Prod.fst =
      Cslib.Probability.PMF.pi fun _ : Fin m ↦ hadamardTestRealPMF V ψ hψ := by
  simp only [hadamardLevelPMF, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
    PMF.bind_const, PMF.bind_pure]

private theorem hadamardLevelPMF_map_snd (V : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (m : ℕ) :
    (hadamardLevelPMF V ψ hψ m).map Prod.snd =
      Cslib.Probability.PMF.pi fun _ : Fin m ↦ hadamardTestImagPMF V ψ hψ := by
  simp only [hadamardLevelPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id _

/-- Strict Hoeffding concentration bound for a single level of the Hadamard test:
with `m = N_s / 2 ≥ 1` real and `m` imaginary samples, `Z` fails to lie within `α > 0` of
`⟨ψ | V | ψ⟩` with probability strictly less than `4 exp(-m α² / 4)`. -/
theorem hadamardLevelPMF_prob_ge_lt (V : unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) :
    ((hadamardLevelPMF V ψ hψ m).toOuterMeasure
      {ω | α ≤ ‖hadamardEstimate m ω -
        @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv V ψ)‖}).toReal <
      4 * Real.exp (-(m * α ^ 2) / 4) := by
  set μ : ℂ := @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv V ψ)
  set P := hadamardLevelPMF V ψ hψ m
  set γ : ℝ := α / Real.sqrt 2
  have hγ : 0 < γ := div_pos hα (Real.sqrt_pos.mpr (by norm_num))
  set A : Set ((Fin m → Bool) × (Fin m → Bool)) :=
    {ω | γ ≤ |(hadamardEstimate m ω).re - μ.re|}
  set B : Set ((Fin m → Bool) × (Fin m → Bool)) :=
    {ω | γ ≤ |(hadamardEstimate m ω).im - μ.im|}
  have hsub : {ω | α ≤ ‖hadamardEstimate m ω - μ‖} ⊆ A ∪ B := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, A, B, Set.mem_ofPred_eq, not_le] at hnot
    have hsq1 : ((hadamardEstimate m ω).re - μ.re) ^ 2 < γ ^ 2 := by
      have := pow_lt_pow_left₀ hnot.1 (abs_nonneg _) two_ne_zero
      rwa [sq_abs] at this
    have hsq2 : ((hadamardEstimate m ω).im - μ.im) ^ 2 < γ ^ 2 := by
      have := pow_lt_pow_left₀ hnot.2 (abs_nonneg _) two_ne_zero
      rwa [sq_abs] at this
    have hγsq : γ ^ 2 = α ^ 2 / 2 := by
      dsimp only [γ]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hnorm_sq : ‖hadamardEstimate m ω - μ‖ ^ 2 < α ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, ← sq]
      linarith
    have hge_sq : α ^ 2 ≤ ‖hadamardEstimate m ω - μ‖ ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hα) hω 2
    linarith
  have hunion : (P.toOuterMeasure {ω | α ≤ ‖hadamardEstimate m ω - μ‖}).toReal ≤
      (P.toOuterMeasure A).toReal + (P.toOuterMeasure B).toReal := by
    have h1 : P.toOuterMeasure {ω | α ≤ ‖hadamardEstimate m ω - μ‖} ≤
        P.toOuterMeasure A + P.toOuterMeasure B :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le A B)
    exact ENNReal.toReal_le_add h1
      (Cslib.Probability.PMF.toOuterMeasure_ne_top P A)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top P B)
  have hA : (P.toOuterMeasure A).toReal < 2 * Real.exp (-(m * γ ^ 2) / 2) := by
    have heq : P.toOuterMeasure A =
        (Cslib.Probability.PMF.pi fun _ : Fin m ↦ hadamardTestRealPMF V ψ hψ).toOuterMeasure
          {r | γ ≤ |(∑ i : Fin m, hadamardOutcome (r i)) / m -
            ∑ b : Bool, (hadamardTestRealPMF V ψ hψ b).toReal * hadamardOutcome b|} := by
      rw [← hadamardLevelPMF_map_fst V ψ hψ m, PMF.toOuterMeasure_map_apply]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, hadamardEstimate, μ]
      rw [hadamardTestRealPMF_expect V hψ]
    rw [heq]
    exact pi_bernoulli_abs_sub_ge_lt (hadamardTestRealPMF V ψ hψ) hm hγ
  have hB : (P.toOuterMeasure B).toReal < 2 * Real.exp (-(m * γ ^ 2) / 2) := by
    have heq : P.toOuterMeasure B =
        (Cslib.Probability.PMF.pi fun _ : Fin m ↦ hadamardTestImagPMF V ψ hψ).toOuterMeasure
          {r | γ ≤ |(∑ i : Fin m, hadamardOutcome (r i)) / m -
            ∑ b : Bool, (hadamardTestImagPMF V ψ hψ b).toReal * hadamardOutcome b|} := by
      rw [← hadamardLevelPMF_map_snd V ψ hψ m, PMF.toOuterMeasure_map_apply]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, hadamardEstimate, μ]
      rw [hadamardTestImagPMF_expect V hψ]
    rw [heq]
    exact pi_bernoulli_abs_sub_ge_lt (hadamardTestImagPMF V ψ hψ) hm hγ
  have hexp_eq : -(m * γ ^ 2) / 2 = -(m * α ^ 2) / 4 := by
    dsimp only [γ]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hexp_eq] at hA hB
  linarith

/-- Union bound over `Fin (J + 1)` independent coordinates of a product PMF: if each coordinate's
bad event has real probability strictly less than `c`, the union has real probability strictly
less than `(J + 1) * c`. -/
theorem pi_exists_bad_toReal_lt {J : ℕ} {α : Fin (J + 1) → Type*} [∀ j, Finite (α j)]
    (p : ∀ j : Fin (J + 1), PMF (α j)) (B : ∀ j : Fin (J + 1), Set (α j)) {c : ℝ}
    (hB : ∀ j : Fin (J + 1), ((p j).toOuterMeasure (B j)).toReal < c) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | ∃ j, ω j ∈ B j}).toReal <
      ((J : ℝ) + 1) * c := by
  set P := Cslib.Probability.PMF.pi p
  have hset : {ω : ∀ j, α j | ∃ j, ω j ∈ B j} =
      ⋃ j ∈ (Finset.univ : Finset (Fin (J + 1))), (fun ω : ∀ k, α k ↦ ω j) ⁻¹' B j := by
    ext ω
    simp
  have hle_enn : P.toOuterMeasure {ω | ∃ j, ω j ∈ B j} ≤
      ∑ j : Fin (J + 1), (p j).toOuterMeasure (B j) := by
    rw [hset]
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
  have hle_real : (P.toOuterMeasure {ω | ∃ j, ω j ∈ B j}).toReal ≤
      ∑ j : Fin (J + 1), ((p j).toOuterMeasure (B j)).toReal := by
    have hfin : ∑ j : Fin (J + 1), (p j).toOuterMeasure (B j) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top (p j) (B j)
    calc
      (P.toOuterMeasure {ω | ∃ j, ω j ∈ B j}).toReal
          ≤ (∑ j : Fin (J + 1), (p j).toOuterMeasure (B j)).toReal :=
            ENNReal.toReal_mono hfin hle_enn
      _ = ∑ j : Fin (J + 1), ((p j).toOuterMeasure (B j)).toReal :=
            ENNReal.toReal_sum fun j _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top (p j) (B j)
  have hsum_lt : ∑ j : Fin (J + 1), ((p j).toOuterMeasure (B j)).toReal <
      ∑ _j : Fin (J + 1), c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hB j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum_lt
  linarith

end LevelEstimator

end StrictHoeffding

end Papers.arxiv_2302_02454
