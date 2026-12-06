module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Jie Liu, Yong Xu, James C. N. Yang,
   Wen-Bin Yu, Lian-Hua Chi, "Privacy-Preserving Quantum Two-Party Geometric Intersection",
   arXiv:2309.12605v1, https://arxiv.org/abs/2309.12605, DOI:
   https://doi.org/10.32604/cmc.2019.03551. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Papers.arxiv_2309_12605.Protocol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security Analysis, Holevo Bounds, and Privacy Refutations (`arXiv:2309.12605v1`)

This module formalizes Section 3.2 of Wen-Jie Liu, Yong Xu, James C. N. Yang, Wen-Bin Yu, and
Lian-Hua Chi, *Privacy-Preserving Quantum Two-Party Geometric Intersection* (`arXiv:2309.12605v1`,
`paper.md:191-225`), covering:

1. **Holevo's bound analysis (Section 3.2.1, Eqs. (10)–(14), `paper.md:197-220`)**: verifies
   Holevo's inequality (Eq. (12)), pure-state entropy `S(ρ(i)) = 0`, the upper bound
   `H(B:A) ≤ log₂(M R)` (Eq. (14)), and the general `(m + r)`-qubit Holevo bound over any prior
   on Alice's secret grid set; also proves that the ensemble average entropy equals `log₂ M`
   (refuting the equality `S(ρ) = log₂(M R)` in Eq. (13) whenever `R > 1`).
2. **Refutation of Alice's privacy / Bob's cheating detection (Section 3.2.1,
   `paper.md:59, 222`)**: proves that when Bob measures `|ψ_A'⟩` in the computational basis to
   obtain `(τ, a_τ)` and forwards `O_f(|τ⟩|a_τ⟩ ⊗ |ψ_B'⟩)`, Alice's Step 3 check `O_A ⊗ I`
   uncomputes `|τ⟩|a_τ⟩ ↦ |τ⟩|0⟩`, so her `D_a`-measurement returns `|0⟩^{⊗ r}` with probability
   `1` (zero detection probability). The same holds for any Step 3 operator satisfying Eq. (4) and
   for Bob's coherent CNOT-copy attack built explicitly via `cnotCopyOp` and
   `xorOracleWithAncilla`.
3. **Refutation of Bob's privacy (Section 3.2.2, `paper.md:60, 223-225`)**: proves that
   from `|ψ_AB⟩` (and even after Step 3 from `|ψ_AB'⟩`), Alice deterministically recovers Bob's
   secret element `b_j` with probability `1` via computational-basis measurement (`da ⊕ db = b_j`),
   and by applying the public involutive XOR oracle `O_f` recovers Bob's exact unmasked state
   `O_f |ψ_AB⟩ = |ψ_A'⟩ ⊗ |ψ_B'⟩`.

## Main definitions

* `aliceEnsemblePMF`, `aliceBasisDensity`, `aliceEnsembleAvg`: the Section 3.2.1 ensemble.
* `bobAttackJointState`, `cnotCopyOp`, `xorOracleWithAncilla`, `bobCnotCopyPreCheck`,
  `checkOpWithAncilla`, `bobCnotCopyPostCheck`: Bob's measurement and unitary CNOT-copy attack
  operators and states, together with Alice's extended Step 3 check.
* `aliceRecoveredBobElem`, `aliceRecoverySuccessSet`, `aliceRecoveredAfterStep3`: Alice's
  deterministic recovery functions against Bob's privacy.

## Main results

* `vonNeumannEntropy_aliceEnsembleAvg`: `S(ρ̄) = log₂ M`.
* `eq13_ensemble_entropy_lt_logb_mul`: refutes `S(ρ̄) = log₂(M R)` (`paper.md:213`) for `R > 1`.
* `eq12_holevo_bound_aliceEnsemble`, `eq14_mutualInfo_le_logb_mul`,
  `holevo_bound_arbitrary_secret_prior`: verified Holevo bounds (`paper.md:207, 219`).
* `refute_alice_privacy_cheating_detection`, `refute_alice_privacy_any_step3_operator`,
  `refute_alice_privacy_cnot_copy_attack`: disproofs of §3.2.1 (`paper.md:59, 222`).
* `refute_bob_privacy_measurement_attack`, `refute_bob_privacy_after_step3`,
  `refute_bob_privacy_unitary_unmasking`: disproofs of §3.2.2 (`paper.md:60, 223-225`).
* `pqgi_standing_hypotheses_nonvacuous`: non-degenerate witness showing all standing hypotheses
  are jointly inhabited.
-/

public section

namespace Papers.arxiv_2309_12605

open scoped BigOperators Kronecker
open Cslib Cslib.BitString Cslib.Probability.PMF Cslib.Quantum Finset Matrix

/-! ### Section 3.2.1 (Part 1): Holevo Bound and Von Neumann Entropy (Eqs. (10)–(14)) -/

/-- The uniform distribution `P_i = 1 / M` over Alice's `M` grid indices (`paper.md:197`). -/
noncomputable def aliceEnsemblePMF {M : ℕ} (hM : 0 < M) : PMF (Fin M) :=
  @Cslib.Probability.PMF.uniformOfFintype (Fin M) _ ⟨⟨0, hM⟩⟩

/-- Each probability weight in `aliceEnsemblePMF hM` equals `1 / M`. -/
theorem aliceEnsemblePMF_toReal {M : ℕ} (hM : 0 < M) (i : Fin M) :
    (aliceEnsemblePMF hM i).toReal = (M : ℝ)⁻¹ := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [aliceEnsemblePMF, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_fin, ENNReal.toReal_natCast]

/-- Pure basis-state density matrix `ρ(i) = |i⟩|a_i⟩⟨i|⟨a_i|` (`paper.md:201, 216`). -/
noncomputable def aliceBasisDensity {M r : ℕ} (a : Fin M → BitString r) (i : Fin M) :
    Matrix (PartyReg M r) (PartyReg M r) ℂ :=
  pureState (ket (indexBits i, a i))

/-- Ensemble-average density matrix `ρ̄ = (1 / M) ∑_{i=0}^{M-1} |i⟩|a_i⟩⟨i|⟨a_i|`
(`paper.md:197-213`). -/
noncomputable def aliceEnsembleAvg {M r : ℕ} (hM : 0 < M) (a : Fin M → BitString r) :
    Matrix (PartyReg M r) (PartyReg M r) ℂ :=
  ∑ i : Fin M, (aliceEnsemblePMF hM i).toReal • aliceBasisDensity a i

/-- Each ensemble state `ρ(i) = |i⟩|a_i⟩⟨i|⟨a_i|` is a valid density matrix. -/
theorem isDensityMatrix_aliceBasisDensity {M r : ℕ} (a : Fin M → BitString r) (i : Fin M) :
    IsDensityMatrix (aliceBasisDensity a i) :=
  isDensityMatrix_pureState (norm_ket (indexBits i, a i))

/-- **Pure-state entropy (`paper.md:216`)**: `S(ρ(i)) = S(|i⟩|a_i⟩⟨i|⟨a_i|) = 0`. -/
theorem vonNeumannEntropy_aliceBasisDensity_eq_zero {M r : ℕ}
    (a : Fin M → BitString r) (i : Fin M) :
    vonNeumannEntropy (aliceBasisDensity a i) = 0 :=
  vonNeumannEntropy_pureState (norm_ket (indexBits i, a i))

/-- The ensemble average `ρ̄` is diagonal in the computational basis with `M` entries equal to
`1 / M` on `{(indexBits i, a i)}` and `0` elsewhere. -/
theorem aliceEnsembleAvg_eq_diagonal {M r : ℕ} (hM : 0 < M) (a : Fin M → BitString r) :
    aliceEnsembleAvg hM a =
      Matrix.diagonal fun p : PartyReg M r =>
        ((if ∃ i : Fin M, (indexBits i, a i) = p then (M : ℝ)⁻¹ else 0 : ℝ) : ℂ) := by
  ext p q
  rw [aliceEnsembleAvg, Matrix.sum_apply]
  simp only [Matrix.smul_apply, aliceEnsemblePMF_toReal, aliceBasisDensity, pureState_apply,
    ket_apply, Complex.real_smul, apply_ite, star_one, star_zero, mul_one, mul_zero]
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.diagonal_apply_eq]
    by_cases h : ∃ i : Fin M, (indexBits i, a i) = p
    · rcases h with ⟨i, hi⟩
      have hex : ∃ k : Fin M, (indexBits k, a k) = p := ⟨i, hi⟩
      simp only [hex, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ hki
        have hne : p ≠ (indexBits k, a k) := by
          intro heq
          apply hki
          exact indexBits_injective (congrArg Prod.fst (heq.symm.trans hi.symm))
        simp [hne]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : p ≠ (indexBits i, a i) := fun heq => h ⟨i, heq.symm⟩
      simp [hne]
  · rw [Matrix.diagonal_apply_ne _ hpq]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hpi : p = (indexBits i, a i)
    · have hqi : q ≠ (indexBits i, a i) := fun hq => hpq (hpi.trans hq.symm)
      simp [hqi]
    · simp [hpi]

/-- **Exact von Neumann entropy of the ensemble average**: because the `M` states `|i⟩|a_i⟩` are
mutually orthogonal, `S((1 / M) ∑_{i=0}^{M-1} |i⟩|a_i⟩⟨i|⟨a_i|) = log₂ M`. -/
theorem vonNeumannEntropy_aliceEnsembleAvg {M r : ℕ} (hM : 0 < M) (a : Fin M → BitString r) :
    vonNeumannEntropy (aliceEnsembleAvg hM a) = Real.logb 2 M := by
  rw [aliceEnsembleAvg_eq_diagonal hM a, vonNeumannEntropy_diagonal]
  let f : Fin M → PartyReg M r := fun i => (indexBits i, a i)
  have hf_inj : Function.Injective f := fun i j hij =>
    indexBits_injective (congrArg Prod.fst hij)
  have hsum :
      (∑ p : PartyReg M r,
          Real.negMulLog (if ∃ i : Fin M, (indexBits i, a i) = p then (M : ℝ)⁻¹ else 0)) =
        ∑ p ∈ Finset.univ.image f, Real.negMulLog ((M : ℝ)⁻¹) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      dsimp only [f]
      have hex : ∃ k : Fin M, (indexBits k, a k) = (indexBits i, a i) := ⟨i, rfl⟩
      simp only [hex, ↓reduceIte]
    · intro p _ hp
      have hnot : ¬∃ i : Fin M, (indexBits i, a i) = p := by
        rintro ⟨i, hi⟩
        exact hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      simp only [hnot, ↓reduceIte, Real.negMulLog_zero]
  rw [hsum, Finset.sum_const, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Real.negMulLog, Real.log_inv, Real.logb]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]

/-- **Formalization note disproof of Eq. (13) (`paper.md:213`)**: for every `M ≥ 1` and `R > 1`,
`S(ρ̄) = log₂ M < log₂(M R)`, so the claimed equality `S(ρ̄) = log₂(M R)` fails for all `R > 1`. -/
theorem eq13_ensemble_entropy_lt_logb_mul {M R r : ℕ} (hM : 0 < M) (hR : 1 < R)
    (a : Fin M → BitString r) :
    vonNeumannEntropy (aliceEnsembleAvg hM a) < Real.logb 2 ((M : ℝ) * R) := by
  rw [vonNeumannEntropy_aliceEnsembleAvg hM a]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hRgt : (1 : ℝ) < R := by exact_mod_cast hR
  exact Real.logb_lt_logb (by norm_num) hMpos (by nlinarith)

/-- **Pure-state entropy of `|ψ_A'⟩` (`paper.md:200`)**: the pure state density matrix
`|ψ_A'⟩⟨ψ_A'|` has zero von Neumann entropy (hence also strictly less than `log₂(M R)` whenever
`1 < M * R`). -/
theorem eq10_pureState_entropy_eq_zero {M r : ℕ} (hM : 0 < M) (a : Fin M → BitString r) :
    vonNeumannEntropy (pureState (encodedState a)) = 0 :=
  vonNeumannEntropy_pureState (norm_encodedState hM a)

/-- The Holevo information `χ(ε)` of Alice's uniform basis ensemble equals `log₂ M`. -/
theorem holevoInformation_aliceEnsemble {M r : ℕ} (hM : 0 < M) (a : Fin M → BitString r) :
    holevoInformation (aliceEnsemblePMF hM) (aliceBasisDensity a) = Real.logb 2 M := by
  rw [holevoInformation]
  have havg :
      (∑ i : Fin M, (aliceEnsemblePMF hM i).toReal • aliceBasisDensity a i) =
        aliceEnsembleAvg hM a := rfl
  rw [havg, vonNeumannEntropy_aliceEnsembleAvg hM a]
  simp [vonNeumannEntropy_aliceBasisDensity_eq_zero]

/-- **Eq. (12) Holevo's bound (`paper.md:207`)**: for any POVM `P` performed by Bob on Alice's
ensemble `ε = {1 / M, |i⟩|a_i⟩⟨i|⟨a_i|}`, the classical mutual information `I(A : B)` is at most
`χ(ε) = S(ρ̄) - (1 / M) ∑_i S(ρ(i)) = log₂ M`. -/
theorem eq12_holevo_bound_aliceEnsemble {M r : ℕ} {Y : Type*} [Fintype Y]
    (hM : 0 < M) (a : Fin M → BitString r) (P : POVM Y (PartyReg M r)) :
    mutualInfo ((aliceEnsemblePMF hM).bind fun i =>
        (P.measureDensity (aliceBasisDensity a i)
          (isDensityMatrix_aliceBasisDensity a i)).map (i, ·)) ≤
      holevoInformation (aliceEnsemblePMF hM) (aliceBasisDensity a) :=
  mutualInfo_measureDensity_le_holevoInformation (aliceEnsemblePMF hM)
    (isDensityMatrix_aliceBasisDensity a) P

/-- **Eq. (14) Upper bound (`paper.md:219`)**: for `M ≥ 1` and `R ≥ 1`, Bob's accessible
information from the Section 3.2.1 ensemble satisfies `I(A : B) ≤ log₂ M ≤ log₂(M R)`. -/
theorem eq14_mutualInfo_le_logb_mul {M R r : ℕ} {Y : Type*} [Fintype Y]
    (hM : 0 < M) (hR : 1 ≤ R) (a : Fin M → BitString r) (P : POVM Y (PartyReg M r)) :
    mutualInfo ((aliceEnsemblePMF hM).bind fun i =>
        (P.measureDensity (aliceBasisDensity a i)
          (isDensityMatrix_aliceBasisDensity a i)).map (i, ·)) ≤
      Real.logb 2 ((M : ℝ) * R) := by
  have h1 := eq12_holevo_bound_aliceEnsemble hM a P
  rw [holevoInformation_aliceEnsemble hM a] at h1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hRge : (1 : ℝ) ≤ R := by exact_mod_cast hR
  exact h1.trans (Real.logb_le_logb_of_le (by norm_num) hMpos (by nlinarith))

/-- **General `(m + r)`-qubit Holevo bound over arbitrary priors on Alice's secret set `S_A`**:
when Alice draws her entire private grid list `a : Fin M → BitString r` from any distribution `p`
and sends the `(⌈log₂ M⌉ + r)`-qubit pure state `|ψ_A'(a)⟩`, any POVM `P` performed by Bob yields
at most `⌈log₂ M⌉ + r` bits of mutual information (which equals `log₂(M R)` when `M = 2 ^ m` and
`R = 2 ^ r`). -/
theorem holevo_bound_arbitrary_secret_prior {M r : ℕ} {Y : Type*} [Fintype Y]
    (hM : 0 < M) (p : PMF (Fin M → BitString r)) (P : POVM Y (PartyReg M r)) :
    mutualInfo (p.bind fun a =>
        (P.measureDensity (pureState (encodedState a))
          (isDensityMatrix_pureState (norm_encodedState hM a))).map (a, ·)) ≤
      (Nat.clog 2 M + r : ℝ) := by
  have h := mutualInfo_measureDensity_le_logb_card p
    (fun a => isDensityMatrix_pureState (norm_encodedState hM a)) P
  refine h.trans_eq ?_
  rw [card_partyReg, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),
    mul_one, Nat.cast_add]

/-! ### Section 3.2.1 (Part 2): Refutation of Alice's Privacy / Bob's Cheating Detection -/

/-- When Bob measures `|ψ_A'⟩` in the computational basis, each secret pair `(τ, a_τ)` is
obtained with probability `1 / M`. -/
theorem bobMeasureAliceState_prob_single {M r : ℕ}
    (a : Fin M → BitString r) (τ : Fin M) :
    measureProb (encodedState a) {(indexBits τ, a τ)} = (M : ℝ)⁻¹ := by
  have hex : ∃ i : Fin M, indexBits i = indexBits τ ∧ a i = a τ := ⟨τ, rfl, rfl⟩
  rw [measureProb, Finset.sum_singleton, encodedState_apply]
  simp only [hex, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg M)]

/-- Computational-basis measurement of `|ψ_A'⟩` yields a valid secret coordinate `(τ, a_τ)` of
Alice's graph with probability `1`. -/
theorem bobMeasureAliceState_prob_valid_eq_one {M r : ℕ} (hM : 0 < M)
    (a : Fin M → BitString r) :
    measureProb (encodedState a)
        (Finset.univ.image fun τ : Fin M => (indexBits τ, a τ)) = 1 := by
  rw [measureProb,
    Finset.sum_image (fun i _ j _ hij => indexBits_injective (congrArg Prod.fst hij))]
  have hterm : ∀ τ ∈ (Finset.univ : Finset (Fin M)),
      ‖(encodedState a).ofLp (indexBits τ, a τ)‖ ^ 2 = (M : ℝ)⁻¹ := by
    intro τ _
    simpa [measureProb] using bobMeasureAliceState_prob_single a τ
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')]

/-- The state Bob constructs in Section 3.2.1 (`paper.md:222`) after collapsing `|ψ_A'⟩` to
`|τ⟩|a_τ⟩` via computational-basis measurement and applying `O_f` with `|ψ_B'⟩`. -/
noncomputable def bobAttackJointState {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) (τ : Fin M) :
    EuclideanSpace ℂ (JointReg M N r) :=
  xorOracleOp M N r (prodState (ket (indexBits τ, a τ)) (encodedState b))

/-- Explicit superposition formula for `bobAttackJointState a b τ`:
`|τ⟩|a_τ⟩ ⊗ (1 / √N) ∑_{j=0}^{N-1} |j⟩|a_τ ⊕ b_j⟩` (`paper.md:222`). -/
theorem bobAttackJointState_eq_sum {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) (τ : Fin M) :
    bobAttackJointState a b τ =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin N, ket ((indexBits τ, a τ), (indexBits j, a τ + b j)) := by
  have hprod :
      prodState (ket (indexBits τ, a τ)) (encodedState b) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin N, ket ((indexBits τ, a τ), (indexBits j, b j)) := by
    ext ⟨pa, pb⟩
    rw [prodState_apply, ket_apply, encodedState_apply]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
    by_cases h : pa = (indexBits τ, a τ) ∧ ∃ j : Fin N, indexBits j = pb.1 ∧ b j = pb.2
    · rcases h with ⟨hpa, ⟨j, hj1, hj2⟩⟩
      have hex : ∃ j : Fin N, indexBits j = pb.1 ∧ b j = pb.2 := ⟨j, hj1, hj2⟩
      simp only [hpa, hex, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single j]
      · simp [hj1, hj2]
      · intro j' _ hj'
        have hne : ((indexBits τ, a τ), pb) ≠ ((indexBits τ, a τ), (indexBits j', b j')) := by
          intro heq
          apply hj'
          exact indexBits_injective ((congrArg (fun q => q.2.1) heq).symm.trans hj1.symm)
        simp [hne]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    · have hlhs :
          (if pa = (indexBits τ, a τ) then (1 : ℂ) else 0) *
            (if ∃ j : Fin N, indexBits j = pb.1 ∧ b j = pb.2 then (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
              else 0) = 0 := by
        by_cases hpa : pa = (indexBits τ, a τ)
        · have hnb : ¬∃ j : Fin N, indexBits j = pb.1 ∧ b j = pb.2 := fun hb => h ⟨hpa, hb⟩
          simp [hpa, hnb]
        · simp [hpa]
      rw [hlhs]
      have hsum :
          (∑ j : Fin N, if (pa, pb) = ((indexBits τ, a τ), (indexBits j, b j)) then (1 : ℂ)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (pa, pb) ≠ ((indexBits τ, a τ), (indexBits j, b j)) := by
          intro heq
          apply h
          exact ⟨congrArg Prod.fst heq,
            ⟨j, (congrArg (fun q => q.2.1) heq).symm, (congrArg (fun q => q.2.2) heq).symm⟩⟩
        simp [hne]
      rw [hsum, mul_zero]
  rw [bobAttackJointState, hprod, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact xorOracleOp_ket (indexBits τ) (a τ) (indexBits j) (b j)

/-- `bobAttackJointState a b τ` has unit norm whenever `0 < N`. -/
theorem norm_bobAttackJointState {M N r : ℕ} (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) (τ : Fin M) :
    ‖bobAttackJointState a b τ‖ = 1 := by
  rw [bobAttackJointState, LinearIsometryEquiv.norm_map, norm_prodState, norm_ket,
    norm_encodedState hN, one_mul]

/-- **Refutation of §3.2.1 Alice's Privacy / Bob's Cheating Detection
(`paper.md:59, 222`)**: after Bob collapses `|ψ_A'⟩` to `|τ⟩|a_τ⟩` (learning Alice's secret
element `a_τ`) and forwards `bobAttackJointState a b τ`, Alice's Step 3 operation `O_A ⊗ I`
uncomputes `|τ⟩|a_τ⟩` to `|τ⟩|0⟩`. Consequently:
1. Alice measures `D_a = |0⟩^{⊗ r}` with **probability `1`** (pass probability `1`), and
2. Alice's cheating-detection probability (`D_a ≠ |0⟩^{⊗ r}`) is **identically `0`**.

This directly refutes the claim in Section 3.2.1 (`paper.md:222`) that measuring `D_a` after
applying `O_A` yields `|a_τ⟩ ≠ |0⟩` and detects Bob's measurement attack. -/
theorem refute_alice_privacy_cheating_detection {M N r : ℕ} (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) (τ : Fin M) :
    checkOp a N (bobAttackJointState a b τ) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin N, ket ((indexBits τ, (0 : BitString r)), (indexBits j, a τ + b j)) ∧
      measureProb (checkOp a N (bobAttackJointState a b τ)) (dataAZeroSet M N r) = 1 ∧
      measureProb (checkOp a N (bobAttackJointState a b τ)) (dataAZeroSet M N r)ᶜ = 0 := by
  have hstate :
      checkOp a N (bobAttackJointState a b τ) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin N, ket ((indexBits τ, (0 : BitString r)), (indexBits j, a τ + b j)) := by
    rw [bobAttackJointState_eq_sum, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [checkOp_ket, addrLookup_indexBits, BitString.add_self]
  have hcompl :
      measureProb (checkOp a N (bobAttackJointState a b τ)) (dataAZeroSet M N r)ᶜ = 0 := by
    rw [hstate, measureProb]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp0 : p.1.2 ≠ 0 := fun h0 => (Finset.mem_compl.mp hp) ((mem_dataAZeroSet p).mpr h0)
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
    have hsum :
        (∑ j : Fin N,
          if p = ((indexBits τ, (0 : BitString r)), (indexBits j, a τ + b j)) then (1 : ℂ)
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : p ≠ ((indexBits τ, (0 : BitString r)), (indexBits j, a τ + b j)) := fun heq =>
        hp0 (congrArg (fun q => q.1.2) heq)
      simp [hne]
    rw [hsum, mul_zero, norm_zero, zero_pow two_ne_zero]
  have hpass :
      measureProb (checkOp a N (bobAttackJointState a b τ)) (dataAZeroSet M N r) = 1 := by
    have hc := measureProb_compl (checkOp a N (bobAttackJointState a b τ)) (dataAZeroSet M N r)
    rw [hcompl, LinearIsometryEquiv.norm_map, norm_bobAttackJointState hN, one_pow] at hc
    linarith
  exact ⟨hstate, hpass, hcompl⟩

/-- **Stronger arbitrary-Bob-state refutation of §3.2.1 (`paper.md:222`)**: for **any** unit
state `φ` placed by Bob in `(A_b, D_b)`, sending `|τ⟩|a_τ⟩ ⊗ φ` passes Alice's Step 3 check with
probability `1` (detection probability `0`). -/
theorem refute_alice_privacy_any_bob_state {M N r : ℕ}
    (a : Fin M → BitString r) (τ : Fin M)
    (φ : EuclideanSpace ℂ (PartyReg N r)) (hφ : ‖φ‖ = 1) :
    checkOp a N (prodState (ket (indexBits τ, a τ)) φ) =
        prodState (ket (indexBits τ, (0 : BitString r))) φ ∧
      measureProb (checkOp a N (prodState (ket (indexBits τ, a τ)) φ))
        (dataAZeroSet M N r) = 1 := by
  have hstate :
      checkOp a N (prodState (ket (indexBits τ, a τ)) φ) =
        prodState (ket (indexBits τ, (0 : BitString r))) φ := by
    rw [checkOp_prodState, oracleOp_ket_self]
  refine ⟨hstate, ?_⟩
  have hcompl :
      measureProb (checkOp a N (prodState (ket (indexBits τ, a τ)) φ))
        (dataAZeroSet M N r)ᶜ = 0 := by
    rw [hstate, measureProb]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp0 : p.1.2 ≠ 0 := fun h0 => (Finset.mem_compl.mp hp) ((mem_dataAZeroSet p).mpr h0)
    have hne : p.1 ≠ (indexBits τ, (0 : BitString r)) := fun heq => hp0 (congrArg Prod.snd heq)
    rw [prodState_apply, ket_apply]
    simp only [hne, ↓reduceIte, zero_mul, norm_zero, zero_pow two_ne_zero]
  have hnorm : ‖checkOp a N (prodState (ket (indexBits τ, a τ)) φ)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, hφ, mul_one]
  have hc := measureProb_compl (checkOp a N (prodState (ket (indexBits τ, a τ)) φ))
    (dataAZeroSet M N r)
  rw [hcompl, hnorm, one_pow] at hc
  linarith

/-- **Operator-independent impossibility of detecting Bob's measurement via Eq. (4)**: *any*
linear operator `U` on `(A_a, D_a)` that implements Eq. (4)'s componentwise uncomputation
`U(|i⟩|a_i⟩) = |i⟩|0⟩` for all `i : Fin M` necessarily maps Bob's post-measurement state
`|τ⟩|a_τ⟩` to `|τ⟩|0⟩`, so Alice's `D_a`-check cannot distinguish Bob's measurement attack. -/
theorem refute_alice_privacy_any_step3_operator {M r : ℕ}
    (a : Fin M → BitString r)
    (U : EuclideanSpace ℂ (PartyReg M r) →ₗ[ℂ] EuclideanSpace ℂ (PartyReg M r))
    (hEq4 : ∀ i : Fin M, U (ket (indexBits i, a i)) = ket (indexBits i, (0 : BitString r)))
    (τ : Fin M) :
    U (ket (indexBits τ, a τ)) = ket (indexBits τ, (0 : BitString r)) :=
  hEq4 τ

/-- Basis involution for Bob's coherent CNOT-copy gate copying `(A_a, D_a)` into a private
ancilla register `PartyReg M r`: `((ia, da), pb), (ea, ed) ↦ ((ia, da), pb), (ea ⊕ ia, ed ⊕ da)`.
-/
def cnotCopyPerm (M N r : ℕ) : Equiv.Perm (JointReg M N r × PartyReg M r) where
  toFun p := (p.1, (p.2.1 + p.1.1.1, p.2.2 + p.1.1.2))
  invFun p := (p.1, (p.2.1 + p.1.1.1, p.2.2 + p.1.1.2))
  left_inv p := by simp
  right_inv p := by simp

theorem cnotCopyPerm_apply (M N r : ℕ) (p : JointReg M N r × PartyReg M r) :
    cnotCopyPerm M N r p = (p.1, (p.2.1 + p.1.1.1, p.2.2 + p.1.1.2)) := by
  rfl

/-- Bob's unitary coherent CNOT-copy operator copying `(A_a, D_a)` into his private ancilla
register `PartyReg M r`. -/
noncomputable def cnotCopyOp (M N r : ℕ) :
    EuclideanSpace ℂ (JointReg M N r × PartyReg M r) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (JointReg M N r × PartyReg M r) :=
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  unitaryEquiv (permUnitary (cnotCopyPerm M N r))

theorem cnotCopyOp_ket (M N r : ℕ) (p : JointReg M N r × PartyReg M r) :
    let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
    cnotCopyOp M N r (ket p) = ket (cnotCopyPerm M N r p) := by
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  exact unitaryEquiv_permUnitary_ket (cnotCopyPerm M N r) p

/-- The Step 2 XOR oracle `O_f ⊗ I_anc` extended identically to Bob's private ancilla register. -/
noncomputable def xorOracleWithAncilla (M N r : ℕ) :
    EuclideanSpace ℂ (JointReg M N r × PartyReg M r) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (JointReg M N r × PartyReg M r) :=
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  unitaryEquiv (permUnitary
    { toFun := fun p => (xorOraclePerm M N r p.1, p.2)
      invFun := fun p => (xorOraclePerm M N r p.1, p.2)
      left_inv := fun p => Prod.ext (xorOraclePerm_involutive M N r p.1) rfl
      right_inv := fun p => Prod.ext (xorOraclePerm_involutive M N r p.1) rfl })

theorem xorOracleWithAncilla_ket (M N r : ℕ) (p : JointReg M N r × PartyReg M r) :
    let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
    xorOracleWithAncilla M N r (ket p) = ket (xorOraclePerm M N r p.1, p.2) := by
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  exact unitaryEquiv_permUnitary_ket _ p

/-- Bob's coherent CNOT-copy attack state *before* Alice's Step 3 check: starting from
`|ψ_A'⟩ ⊗ |ψ_B'⟩ ⊗ |0⟩_anc`, Bob applies the unitary CNOT-copy gate `cnotCopyOp` to copy
`(A_a, D_a)` into his private ancilla register and applies `O_f ⊗ I_anc`
(`xorOracleWithAncilla`), returning `JointReg M N r` to Alice while retaining the ancilla. -/
noncomputable def bobCnotCopyPreCheck {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    EuclideanSpace ℂ (JointReg M N r × PartyReg M r) :=
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  xorOracleWithAncilla M N r
    (cnotCopyOp M N r
      (prodState (prodState (encodedState a) (encodedState b))
        (ket ((0 : BitString (Nat.clog 2 M)), (0 : BitString r)))))

/-- Explicit superposition expansion of `bobCnotCopyPreCheck a b`. -/
theorem bobCnotCopyPreCheck_eq_sum {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    bobCnotCopyPreCheck a b =
      let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
      (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin M, ∑ j : Fin N,
          ket (((indexBits i, a i), (indexBits j, a i + b j)), (indexBits i, a i)) := by
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  have hinit :
      prodState (prodState (encodedState a) (encodedState b))
          (ket ((0 : BitString (Nat.clog 2 M)), (0 : BitString r))) =
        (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ) •
          ∑ i : Fin M, ∑ j : Fin N,
            ket (((indexBits i, a i), (indexBits j, b j)),
              ((0 : BitString (Nat.clog 2 M)), (0 : BitString r))) := by
    rw [step2_prodState_eq_sum]
    ext ⟨p₁, p₂⟩
    simp only [prodState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      ket_apply, Prod.mk.injEq]
    by_cases hp2 : p₂ = (0, 0)
    · simp only [hp2, ↓reduceIte, mul_one, and_true]
    · simp [hp2]
  rw [bobCnotCopyPreCheck, hinit, map_smul, map_smul, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cnotCopyOp, unitaryEquiv_permUnitary_ket, xorOracleWithAncilla,
    unitaryEquiv_permUnitary_ket]
  simp [cnotCopyPerm, xorOraclePerm_apply]

/-- Alice's Step 3 unitary `O_A ⊗ I_B ⊗ I_anc` extended identically to Bob's private ancilla. -/
noncomputable def checkOpWithAncilla {M r : ℕ} (a : Fin M → BitString r) (N : ℕ) :
    EuclideanSpace ℂ (JointReg M N r × PartyReg M r) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (JointReg M N r × PartyReg M r) :=
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  unitaryEquiv (permUnitary
    { toFun := fun p => (checkPerm a N p.1, p.2)
      invFun := fun p => (checkPerm a N p.1, p.2)
      left_inv := fun p => Prod.ext (checkPerm_involutive a N p.1) rfl
      right_inv := fun p => Prod.ext (checkPerm_involutive a N p.1) rfl })

/-- Bob's coherent CNOT-copy attack state *after* Alice applies `O_A ⊗ I_B ⊗ I_anc`. -/
noncomputable def bobCnotCopyPostCheck {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    EuclideanSpace ℂ (JointReg M N r × PartyReg M r) :=
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin M, ∑ j : Fin N,
      ket (((indexBits i, (0 : BitString r)), (indexBits j, a i + b j)), (indexBits i, a i))

/-- Applying Alice's Step 3 unitary `O_A ⊗ I_B ⊗ I_anc` to `bobCnotCopyPreCheck a b` uncomputes
`D_a` to `|0⟩^{⊗ r}` while leaving Bob's private ancilla copy `(i, a_i)` intact. -/
theorem checkOpWithAncilla_bobCnotCopyPreCheck {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    checkOpWithAncilla a N (bobCnotCopyPreCheck a b) = bobCnotCopyPostCheck a b := by
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  rw [bobCnotCopyPreCheck_eq_sum, bobCnotCopyPostCheck, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [checkOpWithAncilla, unitaryEquiv_permUnitary_ket]
  simp [checkPerm_apply, oraclePerm_apply]

/-- **Coherent CNOT-copy attack refutation of §3.2.1 (`paper.md:59, 222`)**: if Bob coherently
copies `(A_a, D_a)` into a private ancilla register via CNOT before applying `O_f`, then after
Alice's Step 3 uncomputation `O_A ⊗ I_B ⊗ I_anc` applied to `bobCnotCopyPreCheck a b`:
1. The global state has unit norm;
2. Alice measures `D_a = |0⟩^{⊗ r}` with probability `1` (detection probability `0`); and
3. Bob measures his private ancilla and obtains a valid secret coordinate `(τ, a_τ)` of Alice's
   graph with probability `1`. -/
theorem refute_alice_privacy_cnot_copy_attack {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    ‖checkOpWithAncilla a N (bobCnotCopyPreCheck a b)‖ = 1 ∧
      measureProb (checkOpWithAncilla a N (bobCnotCopyPreCheck a b))
        (Finset.univ.filter fun p : JointReg M N r × PartyReg M r => p.1.1.2 = 0) = 1 ∧
      measureProb (checkOpWithAncilla a N (bobCnotCopyPreCheck a b))
        (Finset.univ.filter fun p : JointReg M N r × PartyReg M r =>
          ∃ τ : Fin M, p.2 = (indexBits τ, a τ)) = 1 := by
  rw [checkOpWithAncilla_bobCnotCopyPreCheck]
  classical
  let _ : DecidableEq (JointReg M N r × PartyReg M r) := instDecidableEqProd
  let g : Fin M × Fin N → JointReg M N r × PartyReg M r :=
    fun q => (((indexBits q.1, (0 : BitString r)), (indexBits q.2, a q.1 + b q.2)),
      (indexBits q.1, a q.1))
  have hg_inj : Function.Injective g := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    exact Prod.ext
      (indexBits_injective (congrArg (fun p => p.1.1.1) h))
      (indexBits_injective (congrArg (fun p => p.1.2.1) h))
  have hamp : ∀ p : JointReg M N r × PartyReg M r,
      (bobCnotCopyPostCheck a b).ofLp p =
        if ∃ q : Fin M × Fin N, g q = p then (((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ) else 0 := by
    intro p
    rw [bobCnotCopyPostCheck]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
    by_cases h : ∃ q : Fin M × Fin N, g q = p
    · rcases h with ⟨⟨i, j⟩, hij⟩
      have hex : ∃ q : Fin M × Fin N, g q = p := ⟨(i, j), hij⟩
      simp only [hex, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [g] at hij
          simp [hij]
        · intro j' _ hj'
          have hne : p ≠ g (i, j') :=
            fun heq => hj' (Prod.mk.inj (hg_inj (heq.symm.trans hij.symm))).2
          simpa [g] using hne
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        have hne : p ≠ g (i', j') :=
          fun heq => hi' (Prod.mk.inj (hg_inj (heq.symm.trans hij.symm))).1
        simpa [g] using hne
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    · simp only [h, ↓reduceIte]
      have hsum :
          (∑ i : Fin M, ∑ j : Fin N, if p = g (i, j) then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hne : p ≠ g (i, j) := fun heq => h ⟨(i, j), heq.symm⟩
        simp [hne]
      simpa [g] using congrArg ((((Real.sqrt (M * N))⁻¹ : ℝ) : ℂ) * ·) hsum
  have hnorm_sq : ‖bobCnotCopyPostCheck a b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsub : Finset.univ.image g ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x _ y _ h => hg_inj h)]
      have hterm : ∀ q ∈ (Finset.univ : Finset (Fin M × Fin N)),
          ‖(bobCnotCopyPostCheck a b).ofLp (g q)‖ ^ 2 = ((M : ℝ) * N)⁻¹ := by
        intro q _
        have hex : ∃ q' : Fin M × Fin N, g q' = g q := ⟨q, rfl⟩
        rw [hamp]
        simp only [hex, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (M : ℝ) * N)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        mul_inv_cancel₀ (by positivity : (M : ℝ) * N ≠ 0)]
    · intro p _ hp
      have hnot : ¬∃ q : Fin M × Fin N, g q = p := by
        rintro ⟨q, hq⟩
        exact hp (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩)
      rw [hamp]
      simp only [hnot, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  have hnorm : ‖bobCnotCopyPostCheck a b‖ = 1 := by
    nlinarith [norm_nonneg (bobCnotCopyPostCheck a b)]
  have hcheck :
      measureProb (bobCnotCopyPostCheck a b)
        (Finset.univ.filter fun p : JointReg M N r × PartyReg M r => p.1.1.2 = 0) = 1 := by
    have hc := measureProb_compl (bobCnotCopyPostCheck a b)
      (Finset.univ.filter fun p : JointReg M N r × PartyReg M r => p.1.1.2 = 0)
    have hzero :
        measureProb (bobCnotCopyPostCheck a b)
          (Finset.univ.filter fun p : JointReg M N r × PartyReg M r => p.1.1.2 = 0)ᶜ = 0 := by
      rw [measureProb]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp0 : p.1.1.2 ≠ 0 := by
        intro h0
        exact (Finset.mem_compl.mp hp) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hnot : ¬∃ q : Fin M × Fin N, g q = p := by
        rintro ⟨q, hq⟩
        exact hp0 (by rw [← hq])
      rw [hamp]
      simp only [hnot, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    rw [hzero, hnorm, one_pow] at hc
    linarith
  have hbob :
      measureProb (bobCnotCopyPostCheck a b)
        (Finset.univ.filter fun p : JointReg M N r × PartyReg M r =>
          ∃ τ : Fin M, p.2 = (indexBits τ, a τ)) = 1 := by
    have hc := measureProb_compl (bobCnotCopyPostCheck a b)
      (Finset.univ.filter fun p : JointReg M N r × PartyReg M r =>
        ∃ τ : Fin M, p.2 = (indexBits τ, a τ))
    have hzero :
        measureProb (bobCnotCopyPostCheck a b)
          (Finset.univ.filter fun p : JointReg M N r × PartyReg M r =>
            ∃ τ : Fin M, p.2 = (indexBits τ, a τ))ᶜ = 0 := by
      rw [measureProb]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : ¬∃ q : Fin M × Fin N, g q = p := by
        rintro ⟨⟨i, j⟩, hq⟩
        apply Finset.mem_compl.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, by rw [← hq]⟩⟩
      rw [hamp]
      simp only [hnot, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    rw [hzero, hnorm, one_pow] at hc
    linarith
  exact ⟨hnorm, hcheck, hbob⟩

/-! ### Section 3.2.2: Refutation of Bob's Privacy -/

/-- Alice's classical recovery function applied to a computational-basis measurement outcome
`p = ((ia, da), (ib, db))` of `|ψ_AB⟩`: she computes `da ⊕ db = a_i ⊕ (a_i ⊕ b_j) = b_j`. -/
def aliceRecoveredBobElem {M N r : ℕ} (p : JointReg M N r) : BitString r :=
  p.1.2 + p.2.2

/-- Event that Alice's computational-basis measurement of `|ψ_AB⟩` yields an exact secret grid
element `(j, b_j)` of Bob's graph via `aliceRecoveredBobElem`. -/
def aliceRecoverySuccessSet {M N r : ℕ} (b : Fin N → BitString r) : Finset (JointReg M N r) :=
  Finset.univ.filter fun p : JointReg M N r =>
    ∃ j : Fin N, indexBits j = p.2.1 ∧ aliceRecoveredBobElem p = b j

/-- Alice's classical recovery function applied even *after* Step 3 on `|ψ_AB'⟩`: using her own
known grid table `a` indexed by register `A_a`, she computes `a[ia] ⊕ db = a_i ⊕ (a_i ⊕ b_j) = b_j`.
-/
def aliceRecoveredAfterStep3 {M N r : ℕ} (a : Fin M → BitString r) (p : JointReg M N r) :
    BitString r :=
  addrLookup a p.1.1 + p.2.2

/-- **Refutation of §3.2.2 Bob's Privacy — Measurement Attack on `|ψ_AB⟩`
(`paper.md:60, 223-225`)**: by measuring `|ψ_AB⟩` in the computational basis and XORing registers
`D_a` and `D_b` (`da ⊕ db`), Alice deterministically recovers an exact secret grid element
`(j, b_j)` of Bob's graph with **probability `1`**, and recovers each specific `(j, b_j)` with
probability `1 / N > 0`. Since Alice sends no quantum state back to Bob after Step 2, Bob cannot
detect this attack. -/
theorem refute_bob_privacy_measurement_attack {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    measureProb (psiAB a b) (aliceRecoverySuccessSet b) = 1 ∧
      ∀ j : Fin N,
        measureProb (psiAB a b)
          (Finset.univ.filter fun p : JointReg M N r =>
            indexBits j = p.2.1 ∧ aliceRecoveredBobElem p = b j) = (N : ℝ)⁻¹ := by
  have hcompl : measureProb (psiAB a b) (aliceRecoverySuccessSet b)ᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hnot : ¬∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ a i = p.1.2 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 := by
      rintro ⟨i, j, _, hi2, hj1, hxor⟩
      apply Finset.mem_compl.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj1, ?_⟩⟩
      rw [aliceRecoveredBobElem, ← hi2, ← hxor, BitString.add_cancel_left]
    rw [psiAB_apply]
    simp only [hnot, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  have htot : measureProb (psiAB a b) (aliceRecoverySuccessSet b) = 1 := by
    have hc := measureProb_compl (psiAB a b) (aliceRecoverySuccessSet b)
    rw [hcompl, norm_psiAB hM hN, one_pow] at hc
    linarith
  refine ⟨htot, fun j => ?_⟩
  let f : Fin M → JointReg M N r := fun i => ((indexBits i, a i), (indexBits j, a i + b j))
  have hf_inj : Function.Injective f := fun i₁ i₂ h =>
    indexBits_injective (congrArg (fun p => p.1.1) h)
  have hsub :
      Finset.univ.image f ⊆
        Finset.univ.filter fun p : JointReg M N r =>
          indexBits j = p.2.1 ∧ aliceRecoveredBobElem p = b j := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
    simp [aliceRecoveredBobElem, f]
  rw [measureProb, ← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        ‖(psiAB a b).ofLp (f i)‖ ^ 2 = ((M : ℝ) * N)⁻¹ := by
      intro i _
      have hex : ∃ i' : Fin M, ∃ j' : Fin N,
          indexBits i' = (f i).1.1 ∧ a i' = (f i).1.2 ∧ indexBits j' = (f i).2.1 ∧
          a i' + b j' = (f i).2.2 := ⟨i, j, rfl, rfl, rfl, rfl⟩
      rw [psiAB_apply]
      simp only [hex, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (M : ℝ) * N)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hM0, hN0]
  · intro p hp hnot
    have hpj : indexBits j = p.2.1 := (Finset.mem_filter.mp hp).2.1
    have hzero : ¬∃ i : Fin M, ∃ j' : Fin N,
        indexBits i = p.1.1 ∧ a i = p.1.2 ∧ indexBits j' = p.2.1 ∧ a i + b j' = p.2.2 := by
      rintro ⟨i, j', hi1, hi2, hj', hxor⟩
      have hjj : j' = j := indexBits_injective (hj'.trans hpj.symm)
      subst hjj
      apply hnot
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
        Prod.ext (Prod.ext hi1 hi2) (Prod.ext hj' hxor)⟩
    rw [psiAB_apply]
    simp only [hzero, ↓reduceIte, norm_zero, zero_pow two_ne_zero]

/-- **Refutation of §3.2.2 Bob's Privacy — Even After Step 3 on `|ψ_AB'⟩`
(`paper.md:60, 225`)**: measuring `|ψ_AB'⟩` in the computational basis and XORing Alice's own
`a[ia]` with `db` still recovers an exact secret element `(j, b_j)` of Bob's graph with
probability `1`. -/
theorem refute_bob_privacy_after_step3 {M N r : ℕ} (hM : 0 < M) (hN : 0 < N)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    measureProb (psiAB' a b)
      (Finset.univ.filter fun p : JointReg M N r =>
        ∃ j : Fin N, indexBits j = p.2.1 ∧ aliceRecoveredAfterStep3 a p = b j) = 1 := by
  let S := Finset.univ.filter fun p : JointReg M N r =>
    ∃ j : Fin N, indexBits j = p.2.1 ∧ aliceRecoveredAfterStep3 a p = b j
  have hcompl : measureProb (psiAB' a b) Sᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hnot : ¬∃ i : Fin M, ∃ j : Fin N,
        indexBits i = p.1.1 ∧ p.1.2 = 0 ∧ indexBits j = p.2.1 ∧ a i + b j = p.2.2 := by
      rintro ⟨i, j, hi1, _, hj1, hxor⟩
      apply Finset.mem_compl.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj1, ?_⟩⟩
      rw [aliceRecoveredAfterStep3, ← hi1, addrLookup_indexBits, ← hxor, BitString.add_cancel_left]
    rw [psiAB'_apply]
    simp only [hnot, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  have hc := measureProb_compl (psiAB' a b) S
  rw [hcompl, norm_psiAB' hM hN, one_pow] at hc
  linarith

/-- **Refutation of §3.2.2 Bob's Privacy — Exact Unitary Unmasking via `O_f`
(`paper.md:60, 223-225`)**: because the XOR oracle `O_f` is public, input-independent, and
involutive (`O_f² = I`), Alice can apply `O_f` directly to `|ψ_AB⟩` to recover the exact product
state `|ψ_A'⟩ ⊗ |ψ_B'⟩`, and tracing out Alice's register yields Bob's exact unmasked secret pure
state `|ψ_B'⟩⟨ψ_B'|`. -/
theorem refute_bob_privacy_unitary_unmasking {M N r : ℕ} (hM : 0 < M)
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    xorOracleOp M N r (psiAB a b) = prodState (encodedState a) (encodedState b) ∧
      partialTraceLeft (pureState (xorOracleOp M N r (psiAB a b))) =
        pureState (encodedState b) := by
  have hunmask :
      xorOracleOp M N r (psiAB a b) = prodState (encodedState a) (encodedState b) := by
    rw [psiAB_eq_xorOracle, xorOracleOp_involutive]
  refine ⟨hunmask, ?_⟩
  rw [hunmask]
  have hkron :
      pureState (prodState (encodedState a) (encodedState b)) =
        pureState (encodedState a) ⊗ₖ pureState (encodedState b) := by
    ext ⟨ia, ib⟩ ⟨ja, jb⟩
    simp only [pureState_apply, prodState_apply, Matrix.kroneckerMap_apply, star_mul']
    ring
  rw [hkron, partialTraceLeft_kronecker, trace_pureState, norm_encodedState hM]
  simp

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- **Non-degenerate intended-domain joint-hypothesis witness**: the paper's Section 3.1 instance
(`M = 4, N = 4, R = 16, r = 4`, `S_A = (1, 2, 5, 6)`, `S_B = (6, 7, 10, 11)`) jointly satisfies
all standing protocol hypotheses (`M ≥ 2`, `N ≥ 2`, `R ≥ 2`, distinct nonzero grid serial numbers
in `[1, R]`), and simultaneously exhibits both privacy attacks (zero cheating-detection
probability against Bob and unit secret-recovery probability for Alice). -/
theorem pqgi_standing_hypotheses_nonvacuous :
    ∃ (M N R r : ℕ) (a : Fin M → BitString r) (b : Fin N → BitString r),
      2 ≤ M ∧ 2 ≤ N ∧ 2 ≤ R ∧ r = Nat.clog 2 R ∧
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i, 1 ≤ (BitString.equivFin r (a i) : ℕ) ∧ (BitString.equivFin r (a i) : ℕ) ≤ R) ∧
      (∀ j, 1 ≤ (BitString.equivFin r (b j) : ℕ) ∧ (BitString.equivFin r (b j) : ℕ) ≤ R) ∧
      0 < gridIntersectionCount a b ∧
      (∀ τ : Fin M,
        measureProb (checkOp a N (bobAttackJointState a b τ)) (dataAZeroSet M N r) = 1) ∧
      measureProb (psiAB a b) (aliceRecoverySuccessSet b) = 1 := by
  refine ⟨4, 4, 16, 4, exampleA, exampleB, by decide, by decide, by decide, by decide, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact example_standing_hypotheses.1
  · exact example_standing_hypotheses.2.1
  · exact example_standing_hypotheses.2.2.1
  · exact example_standing_hypotheses.2.2.2
  · rw [example_count_eq_one]
    decide
  · intro τ
    exact (refute_alice_privacy_cheating_detection (by decide) exampleA exampleB τ).2.1
  · exact (refute_bob_privacy_measurement_attack (by decide) (by decide) exampleA exampleB).1

end Papers.arxiv_2309_12605
