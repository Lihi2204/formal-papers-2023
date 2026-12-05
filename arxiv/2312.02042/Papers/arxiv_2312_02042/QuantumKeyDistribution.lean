module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ertugrul Basar, "Kirchhoff Meets Johnson:
   In Pursuit of Unconditionally Secure Communication", arXiv:2312.02042 (v1),
   https://arxiv.org/abs/2312.02042, DOI: https://doi.org/10.1002/eng2.12958. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Quantum Key Distribution Protocols and Security Analysis

This module formalizes the quantum key distribution (QKD) protocols and attack analyses presented
in Section V and Figure 6 of Ertugrul Basar, *"Kirchhoff Meets Johnson: In Pursuit of
Unconditionally Secure Communication"* (`arXiv:2312.02042v1`):

1. **Qubit Polarization States and Born Measurement Probabilities**: Single-photon polarization
   states on `EuclideanSpace ℂ (Fin 2)` in the rectilinear (`↔`, `↕`) and diagonal (`↖↘`, `↙↗`)
   bases, orthonormality within each basis, and Born-rule detection probabilities (`1` for
   matching bit in the same basis, `0` for opposite bit in the same basis, and `1 / 2` across
   conjugate bases).
2. **BB84 Key Sifting and 14-Photon Witness**: Classical basis reconciliation
   (`bb84MatchingIndices`, `bb84Sift`), agreement of sifted keys over noiseless quantum channels
   (`bb84Sift_eq_of_noiseless`), and verification of the 14-photon BB84 transmission run
   (`bb84_fig6_witness`).
3. **Intercept-Resend (IR) Eavesdropping Attack**: Joint probability mass function
   `bb84InterceptResendPMF` modeling uniform random basis/bit choices for Alice, Eve, and Bob
   coupled through Born-rule projective measurements, proving a sifted-key retention rate of
   `1 / 2`, a joint sifted error probability of `1 / 8`, a sifted quantum bit error rate (QBER)
   of `1 / 4`, and Eve's sifted-bit accuracy of `3 / 4`.
4. **B92 and SARG04 Protocols**: Non-orthogonal two-state encoding (`b92State`) with zero false
   conclusions and `1 / 2` conclusive detection probability, together with the four-state SARG04
   basis-encoded protocol achieving `1 / 4` unambiguous basis-identification probability and zero
   false-basis errors.
5. **Photon Number Splitting (PNS) Attack and Poisson Statistics**: Multi-photon emission
   probability `1 - exp (-α) * (1 + α)` for coherent weak laser pulses modeled by
   `ProbabilityTheory.poissonMeasure α`, proving positivity for `α > 0` and strict monotonicity on
   `[0, ∞)`.

## Main declarations

- `Papers.arxiv_2312_02042.bb84State`, `Papers.arxiv_2312_02042.orthonormal_bb84State`,
  `Papers.arxiv_2312_02042.norm_bb84State`, `Papers.arxiv_2312_02042.bb84BornProb`,
  `Papers.arxiv_2312_02042.bb84BornProb_same_basis_eq`,
  `Papers.arxiv_2312_02042.bb84BornProb_same_basis_ne`,
  `Papers.arxiv_2312_02042.bb84BornProb_diff_basis`,
  `Papers.arxiv_2312_02042.bb84BornProb_sum_eq_one`.
- `Papers.arxiv_2312_02042.bb84MatchingIndices`, `Papers.arxiv_2312_02042.bb84Sift`,
  `Papers.arxiv_2312_02042.bb84Sift_eq_of_noiseless`,
  `Papers.arxiv_2312_02042.bb84_fig6_witness`.
- `Papers.arxiv_2312_02042.bb84OutcomePMF`,
  `Papers.arxiv_2312_02042.bb84InterceptResendPMF`,
  `Papers.arxiv_2312_02042.bb84InterceptResend_sift_prob`,
  `Papers.arxiv_2312_02042.bb84InterceptResend_joint_error_prob`,
  `Papers.arxiv_2312_02042.bb84InterceptResend_sifted_qber`,
  `Papers.arxiv_2312_02042.bb84InterceptResend_eve_sifted_accuracy`.
- `Papers.arxiv_2312_02042.b92State`, `Papers.arxiv_2312_02042.b92OrthState`,
  `Papers.arxiv_2312_02042.b92DetectorState`, `Papers.arxiv_2312_02042.b92_nonorthogonal`,
  `Papers.arxiv_2312_02042.b92_zero_false_conclusion`,
  `Papers.arxiv_2312_02042.b92_conclusive_detection_prob`,
  `Papers.arxiv_2312_02042.sarg04AnnouncedPair`, `Papers.arxiv_2312_02042.sarg04InferBasis`,
  `Papers.arxiv_2312_02042.sarg04PMF`, `Papers.arxiv_2312_02042.sarg04OutcomeBasis`,
  `Papers.arxiv_2312_02042.sarg04_unambiguous_prob`.
- `Papers.arxiv_2312_02042.pnsMultiPhotonProb`,
  `Papers.arxiv_2312_02042.poissonMeasure_multiPhoton_eq`,
  `Papers.arxiv_2312_02042.pnsMultiPhotonProb_pos`,
  `Papers.arxiv_2312_02042.pnsMultiPhotonProb_strictMonoOn`.

## Source correspondence

Corresponds to `nsr_sample.tex` (`arXiv:2312.02042v1`), Section V
(*Quantum Key Distribution: Game Over for Codebreakers?*) and Section VI (*Clash Of the Titans: KLJN
vs QKD*, lines 442–464), together with Figure 6 (`QKD_New.pdf`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02042

open scoped NNReal ENNReal Nat

/-! ### 1. Qubit Polarization States on `EuclideanSpace ℂ (Fin 2)` -/

/-- Single-photon polarization states for the BB84 protocol in `EuclideanSpace ℂ (Fin 2)`:
- `(false, false)` (horizontal `↔`, bit `0`): `(1, 0)`,
- `(false, true)` (vertical `↕`, bit `1`): `(0, 1)`,
- `(true, false)` (`-45°` diagonal `↖↘`, bit `0`): `(1 / √2, 1 / √2)`,
- `(true, true)` (`+45°` diagonal `↙↗`, bit `1`): `(1 / √2, -1 / √2)`. -/
noncomputable def bb84State (basis bit : Bool) : EuclideanSpace ℂ (Fin 2) :=
  match basis, bit with
  | false, false => WithLp.toLp 2 ![1, 0]
  | false, true => WithLp.toLp 2 ![0, 1]
  | true, false => WithLp.toLp 2 ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]
  | true, true => WithLp.toLp 2 ![1 / (Real.sqrt 2 : ℂ), -(1 / (Real.sqrt 2 : ℂ))]

/-- Definitional unfolding of `bb84State`. -/
theorem bb84State_def (basis bit : Bool) :
    bb84State basis bit =
      match basis, bit with
      | false, false => WithLp.toLp 2 ![1, 0]
      | false, true => WithLp.toLp 2 ![0, 1]
      | true, false => WithLp.toLp 2 ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]
      | true, true => WithLp.toLp 2 ![1 / (Real.sqrt 2 : ℂ), -(1 / (Real.sqrt 2 : ℂ))] :=
  rfl

private lemma inner_bb84State_eq (basis₁ bit₁ basis₂ bit₂ : Bool) :
    inner ℂ (bb84State basis₁ bit₁) (bb84State basis₂ bit₂) =
      match basis₁, bit₁, basis₂, bit₂ with
      | false, false, false, false => 1
      | false, false, false, true => 0
      | false, true, false, false => 0
      | false, true, false, true => 1
      | true, false, true, false => 1
      | true, false, true, true => 0
      | true, true, true, false => 0
      | true, true, true, true => 1
      | false, false, true, false => (Real.sqrt 2 : ℂ)⁻¹
      | false, false, true, true => (Real.sqrt 2 : ℂ)⁻¹
      | false, true, true, false => (Real.sqrt 2 : ℂ)⁻¹
      | false, true, true, true => -(Real.sqrt 2 : ℂ)⁻¹
      | true, false, false, false => (Real.sqrt 2 : ℂ)⁻¹
      | true, false, false, true => (Real.sqrt 2 : ℂ)⁻¹
      | true, true, false, false => (Real.sqrt 2 : ℂ)⁻¹
      | true, true, false, true => -(Real.sqrt 2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  cases basis₁ <;> cases bit₁ <;> cases basis₂ <;> cases bit₂ <;>
    simp only [bb84State_def, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_zero, map_one,
      map_div₀, map_neg, Complex.conj_ofReal,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg] <;>
    ring_nf <;>
    simp [hsq]

/-- Every BB84 polarization state has unit norm in `EuclideanSpace ℂ (Fin 2)`. -/
theorem norm_bb84State (basis bit : Bool) : ‖bb84State basis bit‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_sq_eq_re_inner (𝕜 := ℂ) (bb84State basis bit), inner_bb84State_eq]
  cases basis <;> cases bit <;> simp

/-- For each basis (`false` = rectilinear, `true` = diagonal), the two BB84 states form an
orthonormal family in `EuclideanSpace ℂ (Fin 2)`. -/
theorem orthonormal_bb84State (basis : Bool) : Orthonormal ℂ (bb84State basis) := by
  refine ⟨fun bit ↦ norm_bb84State basis bit, fun bit₁ bit₂ hne ↦ ?_⟩
  dsimp only
  rw [inner_bb84State_eq]
  cases basis <;> cases bit₁ <;> cases bit₂ <;> simp_all

/-- Born-rule probability `|⟨ψ(basis₁, bit₁), ψ(basis₂, bit₂)⟩|^2` of obtaining outcome `bit₂`
when measuring state `bb84State basis₁ bit₁` in basis `basis₂`. -/
noncomputable def bb84BornProb (basis₁ bit₁ basis₂ bit₂ : Bool) : ℝ :=
  ‖inner ℂ (bb84State basis₁ bit₁) (bb84State basis₂ bit₂)‖ ^ 2

/-- Definitional unfolding of `bb84BornProb`. -/
theorem bb84BornProb_def (basis₁ bit₁ basis₂ bit₂ : Bool) :
    bb84BornProb basis₁ bit₁ basis₂ bit₂ =
      ‖inner ℂ (bb84State basis₁ bit₁) (bb84State basis₂ bit₂)‖ ^ 2 :=
  rfl

/-- Measuring a BB84 state in the preparation basis yields the prepared bit with probability `1`. -/
theorem bb84BornProb_same_basis_eq (basis bit : Bool) :
    bb84BornProb basis bit basis bit = 1 := by
  rw [bb84BornProb_def, inner_bb84State_eq]
  cases basis <;> cases bit <;> simp

/-- Measuring a BB84 state in the preparation basis yields the opposite bit with probability `0`. -/
theorem bb84BornProb_same_basis_ne (basis : Bool) {bit₁ bit₂ : Bool} (h : bit₁ ≠ bit₂) :
    bb84BornProb basis bit₁ basis bit₂ = 0 := by
  rw [bb84BornProb_def, inner_bb84State_eq]
  cases basis <;> cases bit₁ <;> cases bit₂ <;> simp_all

/-- Measuring a BB84 state in the conjugate basis yields each outcome with probability `1 / 2`. -/
theorem bb84BornProb_diff_basis {basis₁ basis₂ : Bool} (h : basis₁ ≠ basis₂) (bit₁ bit₂ : Bool) :
    bb84BornProb basis₁ bit₁ basis₂ bit₂ = 1 / 2 := by
  rw [bb84BornProb_def, inner_bb84State_eq]
  cases basis₁ <;> cases bit₁ <;> cases basis₂ <;> cases bit₂ <;> simp_all

/-- The Born-rule outcome probabilities over `b₂ : Bool` sum to `1` for any input state and
measurement basis. -/
theorem bb84BornProb_sum_eq_one (basis₁ bit₁ basis₂ : Bool) :
    (∑ b₂ : Bool, bb84BornProb basis₁ bit₁ basis₂ b₂) = 1 := by
  rw [Fintype.sum_bool, bb84BornProb_def, bb84BornProb_def, inner_bb84State_eq,
    inner_bb84State_eq]
  cases basis₁ <;> cases bit₁ <;> cases basis₂ <;> simp <;> norm_num

/-! ### 2. BB84 Key Sifting and Figure 6 14-Photon Witness -/

/-- Recursive helper collecting zero-based matching indices starting from index `i`. -/
def bb84MatchingIndicesAux : ℕ → List Bool → List Bool → List ℕ
  | _, [], _ => []
  | _, _, [] => []
  | i, a :: as, b :: bs =>
    if a = b then i :: bb84MatchingIndicesAux (i + 1) as bs
    else bb84MatchingIndicesAux (i + 1) as bs

/-- Definitional unfolding of `bb84MatchingIndicesAux`. -/
theorem bb84MatchingIndicesAux_def (i : ℕ) (aliceBases bobBases : List Bool) :
    bb84MatchingIndicesAux i aliceBases bobBases =
      match aliceBases, bobBases with
      | [], _ => []
      | _, [] => []
      | a :: as, b :: bs =>
        if a = b then i :: bb84MatchingIndicesAux (i + 1) as bs
        else bb84MatchingIndicesAux (i + 1) as bs := by
  cases aliceBases <;> cases bobBases <;> rfl

/-- Zero-based indices at which Alice's and Bob's basis lists coincide. -/
def bb84MatchingIndices (aliceBases bobBases : List Bool) : List ℕ :=
  bb84MatchingIndicesAux 0 aliceBases bobBases

/-- Definitional unfolding of `bb84MatchingIndices`. -/
theorem bb84MatchingIndices_def (aliceBases bobBases : List Bool) :
    bb84MatchingIndices aliceBases bobBases =
      bb84MatchingIndicesAux 0 aliceBases bobBases :=
  rfl

/-- Sifted bit sequence obtained by retaining bits at indices where `aliceBases` and `bobBases`
coincide. -/
def bb84Sift (aliceBases bits bobBases : List Bool) : List Bool :=
  match aliceBases, bits, bobBases with
  | a :: as, x :: xs, b :: bs =>
    if a = b then x :: bb84Sift as xs bs else bb84Sift as xs bs
  | _, _, _ => []

/-- Definitional unfolding of `bb84Sift`. -/
theorem bb84Sift_def (aliceBases bits bobBases : List Bool) :
    bb84Sift aliceBases bits bobBases =
      match aliceBases, bits, bobBases with
      | a :: as, x :: xs, b :: bs =>
        if a = b then x :: bb84Sift as xs bs else bb84Sift as xs bs
      | _, _, _ => [] := by
  cases aliceBases <;> cases bits <;> cases bobBases <;> rfl

@[simp, grind =]
theorem bb84Sift_nil_left (bits bobBases : List Bool) :
    bb84Sift [] bits bobBases = [] :=
  rfl

@[simp, grind =]
theorem bb84Sift_nil_mid (aliceBases bobBases : List Bool) :
    bb84Sift aliceBases [] bobBases = [] := by
  cases aliceBases <;> rfl

@[simp, grind =]
theorem bb84Sift_nil_right (aliceBases bits : List Bool) :
    bb84Sift aliceBases bits [] = [] := by
  cases aliceBases <;> cases bits <;> rfl

@[simp, grind =]
theorem bb84Sift_cons (a x b : Bool) (as xs bs : List Bool) :
    bb84Sift (a :: as) (x :: xs) (b :: bs) =
      if a = b then x :: bb84Sift as xs bs else bb84Sift as xs bs :=
  rfl

/-- Over a noiseless quantum channel where Bob's measured bits agree with Alice's prepared bits at
every position where their bases coincide, Alice's and Bob's sifted keys are identical. -/
theorem bb84Sift_eq_of_noiseless (aliceBases aliceBits bobBases bobBits : List Bool)
    (hA : aliceBases.length = aliceBits.length) (hB : bobBases.length = bobBits.length)
    (hMatch : ∀ i : ℕ, aliceBases[i]? = bobBases[i]? → aliceBits[i]? = bobBits[i]?) :
    bb84Sift aliceBases aliceBits bobBases = bb84Sift aliceBases bobBits bobBases := by
  induction aliceBases generalizing aliceBits bobBases bobBits with
  | nil => simp
  | cons a as ih =>
    cases aliceBits with
    | nil => simp at hA
    | cons x xs =>
      cases bobBases with
      | nil => simp
      | cons b bs =>
        cases bobBits with
        | nil => simp at hB
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hA hB
          have ih' : bb84Sift as xs bs = bb84Sift as ys bs :=
            ih xs bs ys hA hB fun i hi ↦ hMatch (i + 1) hi
          rw [bb84Sift_cons, bb84Sift_cons]
          split_ifs with hab
          · have hxy : x = y := by
              have h0 := hMatch 0 (by simp [hab])
              simpa using h0
            rw [hxy, ih']
          · exact ih'

/-- Verification of the 14-photon BB84 example in Figure 6 (`QKD_New.pdf`):
matching 0-based indices `[0, 3, 4, 5, 7, 8, 9, 11, 13]` (1-based `1, 4, 5, 6, 8, 9, 10, 12, 14`),
sifted length `9`, and sifted key `110010010`
(`[true, true, false, false, true, false, false, true, false]`). -/
theorem bb84_fig6_witness :
    let aliceBases :=
      [false, false, true, false, true, true, true, false, true, false, false, true, true, false]
    let aliceBits :=
      [true, false, true, true, false, false, true, true, false, false, true, true, true, false]
    let bobBases :=
      [false, true, false, false, true, true, false, false, true, false, true, true, false, false]
    let bobBits :=
      [true, true, false, true, false, false, true, true, false, false, true, true, false, false]
    bb84MatchingIndices aliceBases bobBases = [0, 3, 4, 5, 7, 8, 9, 11, 13] ∧
      (bb84MatchingIndices aliceBases bobBases).map (· + 1) = [1, 4, 5, 6, 8, 9, 10, 12, 14] ∧
      (bb84Sift aliceBases aliceBits bobBases).length = 9 ∧
      bb84Sift aliceBases aliceBits bobBases =
        [true, true, false, false, true, false, false, true, false] ∧
      bb84Sift aliceBases bobBits bobBases =
        [true, true, false, false, true, false, false, true, false] := by
  decide

/-! ### 3. BB84 Intercept-Resend (IR) Attack (`QBER = 1 / 4`) -/

/-- Uniform probability mass function on `Bool` assigning `1 / 2` to each Boolean value. -/
noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- Definitional unfolding of `uniformBoolPMF`. -/
theorem uniformBoolPMF_def :
    uniformBoolPMF =
      PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
        rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]) :=
  rfl

@[simp, grind =]
theorem uniformBoolPMF_apply (b : Bool) : uniformBoolPMF b = 2⁻¹ :=
  rfl

/-- Born-rule measurement outcome distribution on `Bool` when measuring `bb84State basis₁ bit₁`
in basis `basis₂`. -/
noncomputable def bb84OutcomePMF (basis₁ bit₁ basis₂ : Bool) : PMF Bool :=
  PMF.ofFintype (fun b₂ ↦ ENNReal.ofReal (bb84BornProb basis₁ bit₁ basis₂ b₂)) (by
    rw [Fintype.sum_bool,
      ← ENNReal.ofReal_add (by rw [bb84BornProb_def]; positivity)
        (by rw [bb84BornProb_def]; positivity)]
    have hsum := bb84BornProb_sum_eq_one basis₁ bit₁ basis₂
    rw [Fintype.sum_bool] at hsum
    rw [hsum, ENNReal.ofReal_one])

/-- Definitional unfolding of `bb84OutcomePMF`. -/
theorem bb84OutcomePMF_def (basis₁ bit₁ basis₂ : Bool) :
    bb84OutcomePMF basis₁ bit₁ basis₂ =
      PMF.ofFintype (fun b₂ ↦ ENNReal.ofReal (bb84BornProb basis₁ bit₁ basis₂ b₂)) (by
        rw [Fintype.sum_bool,
          ← ENNReal.ofReal_add (by rw [bb84BornProb_def]; positivity)
            (by rw [bb84BornProb_def]; positivity)]
        have hsum := bb84BornProb_sum_eq_one basis₁ bit₁ basis₂
        rw [Fintype.sum_bool] at hsum
        rw [hsum, ENNReal.ofReal_one]) :=
  rfl

@[simp, grind =]
theorem bb84OutcomePMF_apply (basis₁ bit₁ basis₂ b₂ : Bool) :
    bb84OutcomePMF basis₁ bit₁ basis₂ b₂ =
      ENNReal.ofReal (bb84BornProb basis₁ bit₁ basis₂ b₂) :=
  rfl

/-- Joint probability mass function `((β_A, b_A), (β_E, b_E), (β_B, b_B))` of the BB84
intercept-resend attack: Alice's `(β_A, b_A)`, Eve's basis `β_E`, and Bob's basis `β_B` are
independent uniform bits, Eve measures in `β_E` obtaining `b_E` and resends `bb84State β_E b_E`,
and Bob measures in `β_B` obtaining `b_B`. -/
noncomputable def bb84InterceptResendPMF :
    PMF ((Bool × Bool) × (Bool × Bool) × (Bool × Bool)) := do
  let βA ← uniformBoolPMF
  let bA ← uniformBoolPMF
  let βE ← uniformBoolPMF
  let bE ← bb84OutcomePMF βA bA βE
  let βB ← uniformBoolPMF
  let bB ← bb84OutcomePMF βE bE βB
  pure ((βA, bA), (βE, bE), (βB, bB))

/-- Definitional unfolding of `bb84InterceptResendPMF`. -/
theorem bb84InterceptResendPMF_def :
    bb84InterceptResendPMF = (do
      let βA ← uniformBoolPMF
      let bA ← uniformBoolPMF
      let βE ← uniformBoolPMF
      let bE ← bb84OutcomePMF βA bA βE
      let βB ← uniformBoolPMF
      let bB ← bb84OutcomePMF βE bE βB
      pure ((βA, bA), (βE, bE), (βB, bB))) :=
  rfl

private lemma bind_bool_apply {α : Type*} (p : PMF Bool) (f : Bool → PMF α) (y : α) :
    (p.bind f) y = p false * f false y + p true * f true y := by
  rw [PMF.bind_apply, tsum_eq_sum (s := Finset.univ) (fun b hb ↦ (hb (Finset.mem_univ b)).elim),
    Fintype.sum_bool, add_comm]

private lemma bb84InterceptResendPMF_apply
    (ω : (Bool × Bool) × (Bool × Bool) × (Bool × Bool)) :
    bb84InterceptResendPMF ω =
      (2⁻¹ : ℝ≥0∞) ^ 4 *
        bb84OutcomePMF ω.1.1 ω.1.2 ω.2.1.1 ω.2.1.2 *
        bb84OutcomePMF ω.2.1.1 ω.2.1.2 ω.2.2.1 ω.2.2.2 := by
  rcases ω with ⟨⟨βA₀, bA₀⟩, ⟨βE₀, bE₀⟩, ⟨βB₀, bB₀⟩⟩
  rw [bb84InterceptResendPMF_def]
  simp only [Bind.bind, Pure.pure, bind_bool_apply, PMF.pure_apply, Prod.mk.injEq,
    uniformBoolPMF_apply]
  cases βA₀ <;> cases bA₀ <;> cases βE₀ <;> cases bE₀ <;> cases βB₀ <;> cases bB₀ <;>
    simp <;> ring

private def bb84BornProbRat (basis₁ bit₁ basis₂ bit₂ : Bool) : ℚ :=
  if basis₁ = basis₂ then (if bit₁ = bit₂ then 1 else 0) else 1 / 2

private lemma bb84BornProbRat_def (basis₁ bit₁ basis₂ bit₂ : Bool) :
    bb84BornProbRat basis₁ bit₁ basis₂ bit₂ =
      if basis₁ = basis₂ then (if bit₁ = bit₂ then 1 else 0) else 1 / 2 :=
  rfl

private lemma bb84BornProbRat_nonneg (basis₁ bit₁ basis₂ bit₂ : Bool) :
    0 ≤ bb84BornProbRat basis₁ bit₁ basis₂ bit₂ := by
  cases basis₁ <;> cases bit₁ <;> cases basis₂ <;> cases bit₂ <;> simp [bb84BornProbRat_def]

private lemma bb84BornProb_eq_rat (basis₁ bit₁ basis₂ bit₂ : Bool) :
    bb84BornProb basis₁ bit₁ basis₂ bit₂ = (bb84BornProbRat basis₁ bit₁ basis₂ bit₂ : ℝ) := by
  cases basis₁ <;> cases bit₁ <;> cases basis₂ <;> cases bit₂ <;>
    simp [bb84BornProbRat_def, bb84BornProb_same_basis_eq, bb84BornProb_same_basis_ne,
      bb84BornProb_diff_basis]

private lemma bb84OutcomePMF_eq_rat (basis₁ bit₁ basis₂ bit₂ : Bool) :
    bb84OutcomePMF basis₁ bit₁ basis₂ bit₂ =
      ENNReal.ofReal (bb84BornProbRat basis₁ bit₁ basis₂ bit₂ : ℝ) := by
  rw [bb84OutcomePMF_apply, bb84BornProb_eq_rat]

private lemma inv_two_pow_four_eq_ofReal :
    (2⁻¹ : ℝ≥0∞) ^ 4 = ENNReal.ofReal ((1 / 16 : ℚ) : ℝ) := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [h2, ← ENNReal.ofReal_pow (by norm_num)]
  norm_num

private lemma bb84InterceptResendPMF_measureReal
    (P : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) → Prop) [DecidablePred P] :
    bb84InterceptResendPMF.toMeasure.real {ω | P ω} =
      ((∑ ω : (Bool × Bool) × (Bool × Bool) × (Bool × Bool),
        if P ω then
          (1 / 16 : ℚ) *
            bb84BornProbRat ω.1.1 ω.1.2 ω.2.1.1 ω.2.1.2 *
            bb84BornProbRat ω.2.1.1 ω.2.1.2 ω.2.2.1 ω.2.2.2
        else 0 : ℚ) : ℝ) := by
  rw [MeasureTheory.measureReal_def, bb84InterceptResendPMF.toMeasure_apply .of_discrete,
    tsum_eq_sum (s := Finset.univ) (fun x hx ↦ (hx (Finset.mem_univ x)).elim)]
  let f : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) → ℚ := fun ω ↦
    if P ω then
      (1 / 16 : ℚ) *
        bb84BornProbRat ω.1.1 ω.1.2 ω.2.1.1 ω.2.1.2 *
        bb84BornProbRat ω.2.1.1 ω.2.1.2 ω.2.2.1 ω.2.2.2
    else 0
  have hf_nonneg : ∀ ω, 0 ≤ f ω := by
    intro ω
    dsimp [f]
    split_ifs
    · have h1 := bb84BornProbRat_nonneg ω.1.1 ω.1.2 ω.2.1.1 ω.2.1.2
      have h2 := bb84BornProbRat_nonneg ω.2.1.1 ω.2.1.2 ω.2.2.1 ω.2.2.2
      positivity
    · exact le_rfl
  have hterm : ∀ ω, ({ω | P ω} : Set _).indicator bb84InterceptResendPMF ω =
      ENNReal.ofReal (f ω : ℝ) := by
    intro ω
    by_cases hP : P ω
    · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hP)]
      dsimp [f]
      split_ifs
      rw [bb84InterceptResendPMF_apply, bb84OutcomePMF_eq_rat, bb84OutcomePMF_eq_rat,
        inv_two_pow_four_eq_ofReal]
      have hr1 : 0 ≤ (bb84BornProbRat ω.1.1 ω.1.2 ω.2.1.1 ω.2.1.2 : ℝ) :=
        Rat.cast_nonneg.mpr (bb84BornProbRat_nonneg _ _ _ _)
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hr1)]
      push_cast
      rfl
    · rw [Set.indicator_of_notMem (Set.mem_ofPred.not.mpr hP)]
      dsimp [f]
      split_ifs
      simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ Rat.cast_nonneg.mpr (hf_nonneg ω)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω _ ↦ Rat.cast_nonneg.mpr (hf_nonneg ω))]
  push_cast
  rfl

/-- Under the BB84 intercept-resend attack, Alice's and Bob's bases coincide with probability
`1 / 2`. -/
theorem bb84InterceptResend_sift_prob :
    bb84InterceptResendPMF.toMeasure.real {ω | ω.1.1 = ω.2.2.1} = 1 / 2 := by
  rw [bb84InterceptResendPMF_measureReal (fun ω ↦ ω.1.1 = ω.2.2.1)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bb84BornProbRat_def]
  norm_num

/-- Under the BB84 intercept-resend attack, the joint probability that Alice and Bob choose the
same basis and Bob obtains the wrong bit is `1 / 8`. -/
theorem bb84InterceptResend_joint_error_prob :
    bb84InterceptResendPMF.toMeasure.real {ω | ω.1.1 = ω.2.2.1 ∧ ω.2.2.2 ≠ ω.1.2} = 1 / 8 := by
  rw [bb84InterceptResendPMF_measureReal (fun ω ↦ ω.1.1 = ω.2.2.1 ∧ ω.2.2.2 ≠ ω.1.2)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bb84BornProbRat_def]
  norm_num

/-- Under the BB84 intercept-resend attack, the conditional quantum bit error rate (QBER) on the
sifted key is `1 / 4`. -/
theorem bb84InterceptResend_sifted_qber :
    bb84InterceptResendPMF.toMeasure.real {ω | ω.1.1 = ω.2.2.1 ∧ ω.2.2.2 ≠ ω.1.2} /
      bb84InterceptResendPMF.toMeasure.real {ω | ω.1.1 = ω.2.2.1} = 1 / 4 := by
  rw [bb84InterceptResend_joint_error_prob, bb84InterceptResend_sift_prob]
  norm_num

/-- Under the BB84 intercept-resend attack, Eve recovers Alice's sifted bit with conditional
probability `3 / 4`. -/
theorem bb84InterceptResend_eve_sifted_accuracy :
    bb84InterceptResendPMF.toMeasure.real {ω | ω.1.1 = ω.2.2.1 ∧ ω.2.1.2 = ω.1.2} /
      bb84InterceptResendPMF.toMeasure.real {ω | ω.1.1 = ω.2.2.1} = 3 / 4 := by
  have heve : bb84InterceptResendPMF.toMeasure.real {ω | ω.1.1 = ω.2.2.1 ∧ ω.2.1.2 = ω.1.2} =
      3 / 8 := by
    rw [bb84InterceptResendPMF_measureReal (fun ω ↦ ω.1.1 = ω.2.2.1 ∧ ω.2.1.2 = ω.1.2)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bb84BornProbRat_def]
    norm_num
  rw [heve, bb84InterceptResend_sift_prob]
  norm_num

/-! ### 4. B92 and SARG04 Protocols -/

/-- The two non-orthogonal polarization states used in the B92 protocol:
- bit `0` (`false`): horizontal state `bb84State false false`,
- bit `1` (`true`): `-45°` diagonal state `bb84State true false`. -/
noncomputable def b92State (b : Bool) : EuclideanSpace ℂ (Fin 2) :=
  match b with
  | false => bb84State false false
  | true => bb84State true false

/-- Definitional unfolding of `b92State`. -/
theorem b92State_def (b : Bool) :
    b92State b =
      match b with
      | false => bb84State false false
      | true => bb84State true false :=
  rfl

/-- Orthogonal complement state `b92OrthState b` to `b92State b`:
- `false`: vertical state `bb84State false true` (orthogonal to `b92State false`),
- `true`: `+45°` diagonal state `bb84State true true` (orthogonal to `b92State true`). -/
noncomputable def b92OrthState (b : Bool) : EuclideanSpace ℂ (Fin 2) :=
  match b with
  | false => bb84State false true
  | true => bb84State true true

/-- Definitional unfolding of `b92OrthState`. -/
theorem b92OrthState_def (b : Bool) :
    b92OrthState b =
      match b with
      | false => bb84State false true
      | true => bb84State true true :=
  rfl

/-- Bob's projective detector state in B92 when testing for bit `guess`:
to conclude bit `guess`, Bob projects onto `b92OrthState (!guess)` (`+45°` diagonal for `false`,
vertical for `true`), which has zero overlap with `b92State (!guess)`. -/
noncomputable def b92DetectorState (guess : Bool) : EuclideanSpace ℂ (Fin 2) :=
  b92OrthState (!guess)

/-- Definitional unfolding of `b92DetectorState`. -/
theorem b92DetectorState_def (guess : Bool) :
    b92DetectorState guess = b92OrthState (!guess) :=
  rfl

/-- The two B92 signal states are non-orthogonal with squared overlap `1 / 2`. -/
theorem b92_nonorthogonal :
    ‖inner ℂ (b92State false) (b92State true)‖ ^ 2 = 1 / 2 := by
  have h := bb84BornProb_diff_basis Bool.false_ne_true false false
  rw [bb84BornProb_def] at h
  simpa only [b92State_def] using h

/-- In B92, `b92State b` has zero detection probability along its orthogonal state `b92OrthState b`.
-/
theorem b92_zero_false_conclusion :
    ∀ b : Bool, ‖inner ℂ (b92State b) (b92OrthState b)‖ ^ 2 = 0 := by
  intro b
  cases b
  · have h := bb84BornProb_same_basis_ne false Bool.false_ne_true
    rw [bb84BornProb_def] at h
    simpa only [b92State_def, b92OrthState_def] using h
  · have h := bb84BornProb_same_basis_ne true Bool.false_ne_true
    rw [bb84BornProb_def] at h
    simpa only [b92State_def, b92OrthState_def] using h

/-- In B92, `b92State b` clicks the orthogonal complement `b92OrthState (!b)` of the opposite bit
with probability `1 / 2`, yielding a conclusive bit identification. -/
theorem b92_conclusive_detection_prob :
    ∀ b : Bool, ‖inner ℂ (b92State b) (b92OrthState (!b))‖ ^ 2 = 1 / 2 := by
  intro b
  cases b
  · have h := bb84BornProb_diff_basis Bool.false_ne_true false true
    rw [bb84BornProb_def] at h
    simpa only [b92State_def, b92OrthState_def, Bool.not_false] using h
  · have h := bb84BornProb_diff_basis Bool.false_ne_true.symm false true
    rw [bb84BornProb_def] at h
    simpa only [b92State_def, b92OrthState_def, Bool.not_true] using h

/-- Bob's B92 detector state `b92DetectorState b` never clicks when Alice sends the opposite bit
`!b`. -/
theorem b92DetectorState_zero_error :
    ∀ b : Bool, ‖inner ℂ (b92State (!b)) (b92DetectorState b)‖ ^ 2 = 0 := by
  intro b
  rw [b92DetectorState_def]
  exact b92_zero_false_conclusion (!b)

/-- Bob's B92 detector state `b92DetectorState b` clicks with probability `1 / 2` when Alice sends
bit `b`. -/
theorem b92DetectorState_conclusive :
    ∀ b : Bool, ‖inner ℂ (b92State b) (b92DetectorState b)‖ ^ 2 = 1 / 2 := by
  intro b
  rw [b92DetectorState_def]
  exact b92_conclusive_detection_prob b

/-- Public pair `(ψ_rect, ψ_diag)` announced by Alice in SARG04 given her prepared basis `basisA`,
prepared state index `bitA`, and decoy bit `decoy`: one rectilinear state and one diagonal state,
containing `bb84State basisA bitA`. -/
noncomputable def sarg04AnnouncedPair (basisA bitA decoy : Bool) :
    EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) :=
  match basisA with
  | false => (bb84State false bitA, bb84State true decoy)
  | true => (bb84State false decoy, bb84State true bitA)

/-- Definitional unfolding of `sarg04AnnouncedPair`. -/
theorem sarg04AnnouncedPair_def (basisA bitA decoy : Bool) :
    sarg04AnnouncedPair basisA bitA decoy =
      match basisA with
      | false => (bb84State false bitA, bb84State true decoy)
      | true => (bb84State false decoy, bb84State true bitA) :=
  rfl

/-- Bob's unambiguous basis-identification rule in SARG04 from an announced pair `(ψRect, ψDiag)`
and Bob's post-measurement state `meas`: if `meas` is orthogonal to `ψRect` (and not `ψDiag`),
Bob concludes the diagonal basis (`some true`); if `meas` is orthogonal to `ψDiag` (and not
`ψRect`), Bob concludes the rectilinear basis (`some false`); otherwise `none`. -/
noncomputable def sarg04InferBasis (ψRect ψDiag meas : EuclideanSpace ℂ (Fin 2)) : Option Bool :=
  if inner ℂ ψRect meas = 0 then
    if inner ℂ ψDiag meas = 0 then none else some true
  else
    if inner ℂ ψDiag meas = 0 then some false else none

/-- Definitional unfolding of `sarg04InferBasis`. -/
theorem sarg04InferBasis_def (ψRect ψDiag meas : EuclideanSpace ℂ (Fin 2)) :
    sarg04InferBasis ψRect ψDiag meas =
      if inner ℂ ψRect meas = 0 then
        if inner ℂ ψDiag meas = 0 then none else some true
      else
        if inner ℂ ψDiag meas = 0 then some false else none :=
  rfl

private def sarg04InferBits (basisA bitA decoy basisB bitB : Bool) : Option Bool :=
  match basisA with
  | false =>
    if basisB = false then (if bitB ≠ bitA then some true else none)
    else (if bitB ≠ decoy then some false else none)
  | true =>
    if basisB = false then (if bitB ≠ decoy then some true else none)
    else (if bitB ≠ bitA then some false else none)

private lemma sarg04InferBits_def (basisA bitA decoy basisB bitB : Bool) :
    sarg04InferBits basisA bitA decoy basisB bitB =
      match basisA with
      | false =>
        if basisB = false then (if bitB ≠ bitA then some true else none)
        else (if bitB ≠ decoy then some false else none)
      | true =>
        if basisB = false then (if bitB ≠ decoy then some true else none)
        else (if bitB ≠ bitA then some false else none) :=
  rfl

private lemma sarg04InferBasis_eq_bits (basisA bitA decoy basisB bitB : Bool) :
    let pair := sarg04AnnouncedPair basisA bitA decoy
    sarg04InferBasis pair.1 pair.2 (bb84State basisB bitB) =
      sarg04InferBits basisA bitA decoy basisB bitB := by
  have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
    simp [Real.sqrt_eq_zero]
  cases basisA <;> cases bitA <;> cases decoy <;> cases basisB <;> cases bitB <;>
    · dsimp only
      rw [sarg04AnnouncedPair_def, sarg04InferBasis_def, sarg04InferBits_def,
        inner_bb84State_eq, inner_bb84State_eq]
      simp [hne]

/-- Joint probability mass function `((β_A, b_A), decoy, (β_B, b_B))` of the SARG04 protocol
under uniform random state choice `(β_A, b_A)`, uniform decoy pairing `decoy`, uniform Bob
measurement basis `β_B`, and Born-rule measurement outcome `b_B`. -/
noncomputable def sarg04PMF : PMF ((Bool × Bool) × Bool × (Bool × Bool)) := do
  let βA ← uniformBoolPMF
  let bA ← uniformBoolPMF
  let decoy ← uniformBoolPMF
  let βB ← uniformBoolPMF
  let bB ← bb84OutcomePMF βA bA βB
  pure ((βA, bA), decoy, (βB, bB))

/-- Definitional unfolding of `sarg04PMF`. -/
theorem sarg04PMF_def :
    sarg04PMF = (do
      let βA ← uniformBoolPMF
      let bA ← uniformBoolPMF
      let decoy ← uniformBoolPMF
      let βB ← uniformBoolPMF
      let bB ← bb84OutcomePMF βA bA βB
      pure ((βA, bA), decoy, (βB, bB))) :=
  rfl

/-- Bob's inferred SARG04 basis outcome on a sample `((β_A, b_A), decoy, (β_B, b_B))` of
`sarg04PMF`. -/
noncomputable def sarg04OutcomeBasis (ω : (Bool × Bool) × Bool × (Bool × Bool)) : Option Bool :=
  let pair := sarg04AnnouncedPair ω.1.1 ω.1.2 ω.2.1
  sarg04InferBasis pair.1 pair.2 (bb84State ω.2.2.1 ω.2.2.2)

/-- Definitional unfolding of `sarg04OutcomeBasis`. -/
theorem sarg04OutcomeBasis_def (ω : (Bool × Bool) × Bool × (Bool × Bool)) :
    sarg04OutcomeBasis ω =
      let pair := sarg04AnnouncedPair ω.1.1 ω.1.2 ω.2.1
      sarg04InferBasis pair.1 pair.2 (bb84State ω.2.2.1 ω.2.2.2) :=
  rfl

private lemma sarg04PMF_apply (ω : (Bool × Bool) × Bool × (Bool × Bool)) :
    sarg04PMF ω =
      (2⁻¹ : ℝ≥0∞) ^ 4 * bb84OutcomePMF ω.1.1 ω.1.2 ω.2.2.1 ω.2.2.2 := by
  rcases ω with ⟨⟨βA₀, bA₀⟩, decoy₀, ⟨βB₀, bB₀⟩⟩
  rw [sarg04PMF_def]
  simp only [Bind.bind, Pure.pure, bind_bool_apply, PMF.pure_apply, Prod.mk.injEq,
    uniformBoolPMF_apply]
  cases βA₀ <;> cases bA₀ <;> cases decoy₀ <;> cases βB₀ <;> cases bB₀ <;>
    simp <;> ring

private lemma sarg04PMF_measureReal (P : (Bool × Bool) × Bool × (Bool × Bool) → Prop)
    [DecidablePred P] :
    sarg04PMF.toMeasure.real {ω | P ω} =
      ((∑ ω : (Bool × Bool) × Bool × (Bool × Bool),
        if P ω then
          (1 / 16 : ℚ) * bb84BornProbRat ω.1.1 ω.1.2 ω.2.2.1 ω.2.2.2
        else 0 : ℚ) : ℝ) := by
  rw [MeasureTheory.measureReal_def, sarg04PMF.toMeasure_apply .of_discrete,
    tsum_eq_sum (s := Finset.univ) (fun x hx ↦ (hx (Finset.mem_univ x)).elim)]
  let f : (Bool × Bool) × Bool × (Bool × Bool) → ℚ := fun ω ↦
    if P ω then
      (1 / 16 : ℚ) * bb84BornProbRat ω.1.1 ω.1.2 ω.2.2.1 ω.2.2.2
    else 0
  have hf_nonneg : ∀ ω, 0 ≤ f ω := by
    intro ω
    dsimp [f]
    split_ifs
    · have h1 := bb84BornProbRat_nonneg ω.1.1 ω.1.2 ω.2.2.1 ω.2.2.2
      positivity
    · exact le_rfl
  have hterm : ∀ ω, ({ω | P ω} : Set _).indicator sarg04PMF ω =
      ENNReal.ofReal (f ω : ℝ) := by
    intro ω
    by_cases hP : P ω
    · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hP)]
      dsimp [f]
      split_ifs
      rw [sarg04PMF_apply, bb84OutcomePMF_eq_rat, inv_two_pow_four_eq_ofReal,
        ← ENNReal.ofReal_mul (by norm_num)]
      push_cast
      rfl
    · rw [Set.indicator_of_notMem (Set.mem_ofPred.not.mpr hP)]
      dsimp [f]
      split_ifs
      simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ Rat.cast_nonneg.mpr (hf_nonneg ω)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω _ ↦ Rat.cast_nonneg.mpr (hf_nonneg ω))]
  push_cast
  rfl

/-- In the SARG04 protocol, under uniform random basis and bit choices and pair announcements
`(ψ_rect, ψ_diag)`, Bob unambiguously identifies Alice's basis with probability `1 / 4` and incurs
zero false-basis errors. -/
theorem sarg04_unambiguous_prob :
    sarg04PMF.toMeasure.real {ω | sarg04OutcomeBasis ω = some ω.1.1} = 1 / 4 ∧
      sarg04PMF.toMeasure.real {ω | ∃ b, sarg04OutcomeBasis ω = some b ∧ b ≠ ω.1.1} = 0 := by
  have hset1 : {ω | sarg04OutcomeBasis ω = some ω.1.1} =
      {ω | sarg04InferBits ω.1.1 ω.1.2 ω.2.1 ω.2.2.1 ω.2.2.2 = some ω.1.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [sarg04OutcomeBasis_def]
    dsimp only
    rw [sarg04InferBasis_eq_bits]
  have hset2 : {ω | ∃ b, sarg04OutcomeBasis ω = some b ∧ b ≠ ω.1.1} =
      {ω | ∃ b, sarg04InferBits ω.1.1 ω.1.2 ω.2.1 ω.2.2.1 ω.2.2.2 = some b ∧ b ≠ ω.1.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [sarg04OutcomeBasis_def]
    dsimp only
    rw [sarg04InferBasis_eq_bits]
  rw [hset1, hset2,
    sarg04PMF_measureReal (fun ω ↦ sarg04InferBits ω.1.1 ω.1.2 ω.2.1 ω.2.2.1 ω.2.2.2 = some ω.1.1),
    sarg04PMF_measureReal
      (fun ω ↦ ∃ b, sarg04InferBits ω.1.1 ω.1.2 ω.2.1 ω.2.2.1 ω.2.2.2 = some b ∧ b ≠ ω.1.1)]
  constructor
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, sarg04InferBits_def, bb84BornProbRat_def]
    norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, sarg04InferBits_def, bb84BornProbRat_def]
    norm_num

/-! ### 5. Photon Number Splitting (PNS) Attack and Poisson Photon Statistics -/

/-- Multi-photon emission probability `1 - exp (-α) * (1 + α)` for a coherent laser pulse with
mean photon number `α`. -/
noncomputable def pnsMultiPhotonProb (α : ℝ) : ℝ :=
  1 - Real.exp (-α) * (1 + α)

/-- Definitional unfolding of `pnsMultiPhotonProb`. -/
theorem pnsMultiPhotonProb_def (α : ℝ) :
    pnsMultiPhotonProb α = 1 - Real.exp (-α) * (1 + α) :=
  rfl

/-- For any Poisson rate `α : ℝ≥0`, the probability under `ProbabilityTheory.poissonMeasure α` of
emitting two or more photons (`2 ≤ n`) equals `pnsMultiPhotonProb α`. -/
theorem poissonMeasure_multiPhoton_eq (α : ℝ≥0) :
    (ProbabilityTheory.poissonMeasure α).real {n : ℕ | 2 ≤ n} = pnsMultiPhotonProb α := by
  have hset : {n : ℕ | 2 ≤ n} = (({0, 1} : Finset ℕ) : Set ℕ)ᶜ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  rw [hset, MeasureTheory.measureReal_compl (Finset.measurableSet _),
    MeasureTheory.probReal_univ]
  have hunion : (({0, 1} : Finset ℕ) : Set ℕ) = ({0} : Set ℕ) ∪ ({1} : Set ℕ) := by
    ext n
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
    tauto
  rw [hunion, MeasureTheory.measureReal_union (by simp) (measurableSet_singleton 1),
    ProbabilityTheory.poissonMeasure_real_singleton,
    ProbabilityTheory.poissonMeasure_real_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_one,
    Nat.factorial_one]
  rw [pnsMultiPhotonProb_def]
  ring

/-- For any positive mean photon number `0 < α`, the multi-photon emission probability
`pnsMultiPhotonProb α` is strictly positive, enabling photon number splitting (PNS) attacks. -/
theorem pnsMultiPhotonProb_pos {α : ℝ} (hα : 0 < α) : 0 < pnsMultiPhotonProb α := by
  have hexp : 1 + α < Real.exp α := by
    simpa [add_comm] using Real.add_one_lt_exp (ne_of_gt hα)
  have hprod : Real.exp (-α) * (1 + α) < 1 := by
    calc
      Real.exp (-α) * (1 + α) < Real.exp (-α) * Real.exp α :=
        mul_lt_mul_of_pos_left hexp (Real.exp_pos (-α))
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [pnsMultiPhotonProb_def]
  linarith

/-- The multi-photon emission probability `pnsMultiPhotonProb` is strictly increasing on `[0, ∞)`.
-/
theorem pnsMultiPhotonProb_strictMonoOn :
    StrictMonoOn pnsMultiPhotonProb (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hδ : 0 < y - x := sub_pos.mpr hxy
  have hexp : 1 + (y - x) < Real.exp (y - x) := by
    simpa [add_comm] using Real.add_one_lt_exp (ne_of_gt hδ)
  have h1 : 1 + y ≤ (1 + (y - x)) * (1 + x) := by
    nlinarith
  have h2 : (1 + (y - x)) * (1 + x) < Real.exp (y - x) * (1 + x) :=
    mul_lt_mul_of_pos_right hexp (by linarith)
  have h3 : Real.exp (-y) * (1 + y) < Real.exp (-x) * (1 + x) := by
    calc
      Real.exp (-y) * (1 + y)
          < Real.exp (-y) * (Real.exp (y - x) * (1 + x)) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) (Real.exp_pos (-y))
      _ = Real.exp (-x) * (1 + x) := by
        rw [← mul_assoc, ← Real.exp_add]
        have heq : -y + (y - x) = -x := by ring
        rw [heq]
  rw [pnsMultiPhotonProb_def, pnsMultiPhotonProb_def]
  linarith

end Papers.arxiv_2312_02042
