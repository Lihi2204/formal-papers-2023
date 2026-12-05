module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjia Quan, "Enhancing Ethereum's Security
   with LUMEN, a Novel Zero-Knowledge Protocol Generating Transparent and Efficient zk-SNARKs",
   arXiv:2312.14159 (v1), https://arxiv.org/abs/2312.14159. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14159.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# LUMEN Framework and Polynomial Commitment Scheme Construction

This module formalizes Section 3 (`\section{Framework}\label{3}`) and Section 4
(`\section{PCS Construction}\label{4}`) of `arXiv:2312.14159v1`:

1. **LUMEN Compilation Framework (Section 3, Figure 1)**:
   `fiatShamirVerifier`, `fiatShamirProver`, `isComplete_fiatShamir`, `LumenCompiledArchitecture`
   (bundling the 5 PCS operations, 5 PIOP phases, Figure 1 cross-phase wiring, and Fiat–Shamir
   compilation), and `isComplete_lumenCompiledArchitecture`.
2. **Polynomial Commitment Scheme Algorithms (Section 4.1, lines 200–264)**:
   - Setup & Commit: `generatorPowers`, `commitAuxPoly`, `commitNumeratorPoly`, `commitEval`,
     `IsCommittedPoly`, `lumenCommitQ`, and `lumenCommitC`.
   - Open & VerifyPoly: `OpenCongruence`, `openCongruence_commit_discrepancy_counterexample`,
     `repairedOpenCongruence_of_isCommittedPoly`, `encodingProduct`, `verifyPolyR`, `verifyPolyS`,
     `verifyPolyT`, `verifyPolyConstraint`, `verifyPolyA`, `verifyPolyB`, `verifyPolyD`,
     `verifyPolyE`, `verifyPolyVerifierCheck`, and `verifyPolyVerifierCheck_counterexample`.
   - VerifyEval & PCS Disproofs: `challengeMod`, `evalDecompose`, `maskedEval`,
     `verifyEvalHonestH1`, `verifyEvalHonestH2`, `evalCommitPrime`, `verifyEvalCheck`,
     `lumenOpenVerbatim`, `lumenOpenRepaired`, `lumenVerifyEval`, `lumenCommitmentSchemeVerbatim`,
     `lumenCommitmentSchemeRepaired`, `lumenPCSVerbatim`, `lumenPCSRepaired`, and formal
     refutations (`lumenCommitmentSchemeVerbatim_not_isCorrect`,
     `lumenCommitmentSchemeVerbatim_not_isBinding`, `lumenCommitmentSchemeRepaired_not_isBinding`,
     `lumenPCS_verifyEval_not_isEvalComplete`, `lumenPCS_verifyEval_not_isEvalSound`).
3. **Recursive Proof Composition Protocol (Section 4.2, lines 266–282)**:
   `recursiveStepLinearComb`, `IsRecursiveStepRelation`, `recursiveGroupState`,
   `recursiveCommitmentChain`, `LumenRecursiveRelation`, and `lumenRecursiveRelation_nonempty`.
4. **Witness-Extended Emulation (Section 4.3, Theorem 4.1, lines 283–335)**:
   `emulationT1`, `emulationT2`, `extractedR1`–`extractedR4AtY1`, `emulationTPrime`,
   `emulationCommit`, and the formal refutation `theorem4_1_not_witnessExtendedEmulation`.
-/

public section

namespace Papers.arxiv_2312_14159

open Finset Polynomial

/-! ### Section 3: Fiat–Shamir Compilation Framework -/

section FiatShamir

variable {PublicInput PrivateInput Challenge Transcript : Type*}

/-- Non-interactive Fiat–Shamir verifier derived from an `InteractiveOracleProof` by computing the
verifier challenge as $c = H(y)$ via a public hash oracle `hashChallenge`. -/
@[expose]
def fiatShamirVerifier
    (I : InteractiveOracleProof PublicInput PrivateInput Challenge Transcript)
    (hashChallenge : PublicInput → Challenge) (y : PublicInput) (τ : Transcript) : Bool :=
  I.verifier y (hashChallenge y) τ

/-- Non-interactive Fiat–Shamir prover derived from an `InteractiveOracleProof` by evaluating the
interactive prover at the hashed challenge $c = H(y)$. -/
@[expose]
def fiatShamirProver
    (I : InteractiveOracleProof PublicInput PrivateInput Challenge Transcript)
    (hashChallenge : PublicInput → Challenge) (y : PublicInput) (x : PrivateInput) : Transcript :=
  I.prover y x (hashChallenge y)

/-- Completeness is preserved under the Fiat–Shamir transformation (Section 3, line 189). -/
theorem isComplete_fiatShamir
    {I : InteractiveOracleProof PublicInput PrivateInput Challenge Transcript}
    (hComp : I.IsComplete) (hashChallenge : PublicInput → Challenge)
    (y : PublicInput) (x : PrivateInput) (hRel : I.relation y x) :
    fiatShamirVerifier I hashChallenge y (fiatShamirProver I hashChallenge y x) = true :=
  hComp y x (hashChallenge y) hRel

/-- LUMEN compiled zk-SNARK architecture (Section 3, Figure 1, `Framework.png`): bundles the 5 PCS
operations (`setup`, `commit`, `openCheck`, `verifyPoly`, `verifyEval`), the 5 PIOP phases
(`offline`, `round1`, `round2`, `round3`, `decision`), Figure 1 cross-phase wiring
(`setup` → `offline` & `round2`; `commit` → `round1` & `round3`; `openCheck`/`verifyPoly`/
`verifyEval` → `decision`), and the Fiat–Shamir hash oracle. -/
structure LumenCompiledArchitecture
    (SecParam PP Comm Opening Poly EvalPoint Challenge
      OfflineOut R1Out R2Out R3Out PublicInput PrivateInput : Type*) where
  /-- PCS parameter generation algorithm. -/
  setup : SecParam → PP
  /-- PCS polynomial commitment algorithm. -/
  commit : PP → Poly → Opening → Comm
  /-- PCS opening verification algorithm. -/
  openCheck : PP → Comm → Poly → Opening → Bool
  /-- PCS polynomial relation check. -/
  verifyPoly : PP → Comm → Opening → Bool
  /-- PCS point-evaluation verification algorithm. -/
  verifyEval : PP → Comm → EvalPoint → Challenge → Opening → Bool
  /-- PIOP offline preprocessing phase. -/
  offline : PublicInput → PP → OfflineOut
  /-- PIOP online round 1. -/
  round1 : OfflineOut → Comm → R1Out
  /-- PIOP online round 2. -/
  round2 : R1Out → PP → Challenge → R2Out
  /-- PIOP online round 3. -/
  round3 : R2Out → Comm → R3Out
  /-- PIOP final decision phase combining round 3 output with PCS checks. -/
  decision : R3Out → Bool → Bool → Bool → Bool
  /-- Underlying NP relation verified by the compiled argument. -/
  relation : PublicInput → PrivateInput → Prop
  /-- Security parameter extracted from public input. -/
  secParam : PublicInput → SecParam
  /-- Honest prover witness polynomial, opening, and evaluation point map. -/
  proverWitness : PublicInput → PrivateInput → Poly × Opening × EvalPoint
  /-- Fiat–Shamir random-oracle challenge derivation map. -/
  hashChallenge : PublicInput → Challenge

namespace LumenCompiledArchitecture

variable {SecParam PP Comm Opening Poly EvalPoint Challenge
  OfflineOut R1Out R2Out R3Out PublicInput PrivateInput : Type*}

/-- Interactive oracle proof induced by the Figure 1 cross-phase wiring of
`LumenCompiledArchitecture`. -/
@[expose]
def toInteractiveOracleProof
    (A : LumenCompiledArchitecture SecParam PP Comm Opening Poly EvalPoint Challenge
      OfflineOut R1Out R2Out R3Out PublicInput PrivateInput) :
    InteractiveOracleProof PublicInput PrivateInput Challenge
      (Comm × Poly × Opening × EvalPoint) where
  relation := A.relation
  prover y x _ :=
    let pp := A.setup (A.secParam y)
    let w := A.proverWitness y x
    (A.commit pp w.1 w.2.1, w.1, w.2.1, w.2.2)
  verifier y c τ :=
    let pp := A.setup (A.secParam y)
    let off := A.offline y pp
    let r1 := A.round1 off τ.1
    let r2 := A.round2 r1 pp c
    let r3 := A.round3 r2 τ.1
    A.decision r3
      (A.openCheck pp τ.1 τ.2.1 τ.2.2.1)
      (A.verifyPoly pp τ.1 τ.2.2.1)
      (A.verifyEval pp τ.1 τ.2.2.2 c τ.2.2.1)

/-- Non-interactive prover obtained by compiling `toInteractiveOracleProof` via Fiat–Shamir. -/
@[expose]
def compiledProver
    (A : LumenCompiledArchitecture SecParam PP Comm Opening Poly EvalPoint Challenge
      OfflineOut R1Out R2Out R3Out PublicInput PrivateInput)
    (y : PublicInput) (x : PrivateInput) : Comm × Poly × Opening × EvalPoint :=
  fiatShamirProver A.toInteractiveOracleProof A.hashChallenge y x

/-- Non-interactive verifier obtained by compiling `toInteractiveOracleProof` via Fiat–Shamir. -/
@[expose]
def compiledVerifier
    (A : LumenCompiledArchitecture SecParam PP Comm Opening Poly EvalPoint Challenge
      OfflineOut R1Out R2Out R3Out PublicInput PrivateInput)
    (y : PublicInput) (τ : Comm × Poly × Opening × EvalPoint) : Bool :=
  fiatShamirVerifier A.toInteractiveOracleProof A.hashChallenge y τ

end LumenCompiledArchitecture

/-- Completeness of the Fiat–Shamir compiled `LumenCompiledArchitecture` (Section 3, Figure 1). -/
theorem isComplete_lumenCompiledArchitecture
    {SecParam PP Comm Opening Poly EvalPoint Challenge
      OfflineOut R1Out R2Out R3Out PublicInput PrivateInput : Type*}
    (A : LumenCompiledArchitecture SecParam PP Comm Opening Poly EvalPoint Challenge
      OfflineOut R1Out R2Out R3Out PublicInput PrivateInput)
    (hOpen : ∀ y x, A.relation y x →
      let pp := A.setup (A.secParam y)
      let w := A.proverWitness y x
      A.openCheck pp (A.commit pp w.1 w.2.1) w.1 w.2.1 = true)
    (hVerifyPoly : ∀ y x, A.relation y x →
      let pp := A.setup (A.secParam y)
      let w := A.proverWitness y x
      A.verifyPoly pp (A.commit pp w.1 w.2.1) w.2.1 = true)
    (hVerifyEval : ∀ y x c, A.relation y x →
      let pp := A.setup (A.secParam y)
      let w := A.proverWitness y x
      A.verifyEval pp (A.commit pp w.1 w.2.1) w.2.2 c w.2.1 = true)
    (hDecision : ∀ y x c, A.relation y x →
      let pp := A.setup (A.secParam y)
      let comm := A.commit pp (A.proverWitness y x).1 (A.proverWitness y x).2.1
      let r3 := A.round3 (A.round2 (A.round1 (A.offline y pp) comm) pp c) comm
      A.decision r3 true true true = true) :
    A.toInteractiveOracleProof.IsComplete ∧
      ∀ y x, A.relation y x → A.compiledVerifier y (A.compiledProver y x) = true := by
  have hComp : A.toInteractiveOracleProof.IsComplete := by
    intro y x c hRel
    dsimp only [LumenCompiledArchitecture.toInteractiveOracleProof]
    rw [hOpen y x hRel, hVerifyPoly y x hRel, hVerifyEval y x c hRel]
    exact hDecision y x c hRel
  exact ⟨hComp, fun y x hRel ↦ isComplete_fiatShamir hComp A.hashChallenge y x hRel⟩

end FiatShamir

/-! ### Section 4.1: Polynomial Commitment Scheme Algorithms -/

section PCSConstruction

variable {R : Type*} [CommRing R]

/-- The generator power sequence $u = (g^1, g^2, \dots, g^\alpha)$ (`Setup`, line 206). -/
@[expose]
def generatorPowers {G : Type*} [Monoid G] (g : G) (α : ℕ) (i : Fin α) : G :=
  g ^ (i.val + 1)

@[simp]
theorem generatorPowers_apply {G : Type*} [Monoid G] (g : G) (α : ℕ) (i : Fin α) :
    generatorPowers g α i = g ^ (i.val + 1) :=
  rfl

theorem PolyModEq.refl (d : ℕ) (a : R[X]) : PolyModEq d a a := by
  rw [polyModEq_iff, sub_self]
  exact dvd_zero _

theorem PolyModEq.symm {d : ℕ} {a b : R[X]} (h : PolyModEq d a b) : PolyModEq d b a := by
  rw [polyModEq_iff] at h ⊢
  rw [← neg_sub]
  exact dvd_neg.mpr h

theorem PolyModEq.trans {d : ℕ} {a b c : R[X]}
    (hab : PolyModEq d a b) (hbc : PolyModEq d b c) : PolyModEq d a c := by
  rw [polyModEq_iff] at *
  have hsub : a - c = (a - b) + (b - c) := by ring
  rw [hsub]
  exact dvd_add hab hbc

/-- Auxiliary polynomial $q(x) = \sum_{i} v_i p_1(x) + p_2(x)^g$ (`Commit`, line 213). -/
@[expose]
noncomputable def commitAuxPoly {α : ℕ} (v : Fin α → R) (p₁ p₂ : R[X]) (g : ℕ) : R[X] :=
  C (∑ i : Fin α, v i) * p₁ + p₂ ^ g

theorem commitAuxPoly_def {α : ℕ} (v : Fin α → R) (p₁ p₂ : R[X]) (g : ℕ) :
    commitAuxPoly v p₁ p₂ g = C (∑ i : Fin α, v i) * p₁ + p₂ ^ g :=
  rfl

@[simp]
theorem eval_commitAuxPoly {α : ℕ} (v : Fin α → R) (p₁ p₂ : R[X]) (g : ℕ) (x : R) :
    (commitAuxPoly v p₁ p₂ g).eval x = (∑ i : Fin α, v i) * p₁.eval x + p₂.eval x ^ g := by
  simp [commitAuxPoly, eval_finsetSum]

/-- Numerator polynomial $\sum_{g \in u} g \cdot f(x) + p_1(x)$ (`Commit`, line 215). -/
@[expose]
noncomputable def commitNumeratorPoly {α : ℕ} (u : Fin α → R) (f p₁ : R[X]) : R[X] :=
  C (∑ i : Fin α, u i) * f + p₁

theorem commitNumeratorPoly_def {α : ℕ} (u : Fin α → R) (f p₁ : R[X]) :
    commitNumeratorPoly u f p₁ = C (∑ i : Fin α, u i) * f + p₁ :=
  rfl

@[simp]
theorem eval_commitNumeratorPoly {α : ℕ} (u : Fin α → R) (f p₁ : R[X]) (x : R) :
    (commitNumeratorPoly u f p₁).eval x = (∑ i : Fin α, u i) * f.eval x + p₁.eval x := by
  simp [commitNumeratorPoly, eval_finsetSum]

/-- Pointwise rational evaluation of the commitment $c(x)$ (`Commit`, line 215). -/
noncomputable def commitEval {F : Type*} [Field F] {α : ℕ}
    (u : Fin α → F) (f p₁ : F[X]) (ε : F) (q : F[X]) (x : F) : F :=
  ((commitNumeratorPoly u f p₁).eval x) / (ε * q.eval x)

theorem commitEval_mul_denom {F : Type*} [Field F] {α : ℕ}
    (u : Fin α → F) (f p₁ : F[X]) {ε : F} (hε : ε ≠ 0) {q : F[X]} {x : F}
    (hq : q.eval x ≠ 0) :
    ε * q.eval x * commitEval u f p₁ ε q x =
      (∑ i : Fin α, u i) * f.eval x + p₁.eval x := by
  rw [commitEval, mul_div_cancel₀ _ (mul_ne_zero hε hq), eval_commitNumeratorPoly]

/-- Cleared-denominator polynomial commitment relation (`Commit`, line 215):
$\epsilon \cdot q(x) \cdot c(x) = \sum_{g \in u} g \cdot f(x) + p_1(x)$. -/
@[expose]
def IsCommittedPoly {α : ℕ} (u : Fin α → R) (f p₁ : R[X]) (ε : R) (q c : R[X]) : Prop :=
  C ε * q * c = commitNumeratorPoly u f p₁

@[simp]
theorem isCommittedPoly_iff {α : ℕ} (u : Fin α → R) (f p₁ : R[X]) (ε : R) (q c : R[X]) :
    IsCommittedPoly u f p₁ ε q c ↔ C ε * q * c = commitNumeratorPoly u f p₁ :=
  Iff.rfl

/-- Verbatim opening congruence check from `Open` (line 221):
$\epsilon \cdot q(x) \cdot c(x) \equiv p_2(x) \pmod{x^d - 1}$. -/
@[expose]
def OpenCongruence (d : ℕ) (ε : R) (q c p₂ : R[X]) : Prop :=
  PolyModEq d (C ε * q * c) p₂

@[simp]
theorem openCongruence_iff (d : ℕ) (ε : R) (q c p₂ : R[X]) :
    OpenCongruence d ε q c p₂ ↔ PolyModEq d (C ε * q * c) p₂ :=
  Iff.rfl

/-- Characterization of `OpenCongruence` under `IsCommittedPoly`. -/
theorem openCongruence_iff_of_isCommittedPoly {α : ℕ} {u : Fin α → R} {f p₁ : R[X]}
    {ε : R} {q c : R[X]} (hCommit : IsCommittedPoly u f p₁ ε q c) (d : ℕ) (p₂ : R[X]) :
    OpenCongruence d ε q c p₂ ↔ PolyModEq d (commitNumeratorPoly u f p₁) p₂ := by
  rw [OpenCongruence, hCommit]

/-- **Counterexample to Unconditional `Commit`–`Open` Compatibility** (lines 215 and 221):
for a valid `setup : LumenPCSSetup ℚ 1` (`d = 2`, `g = 1`, `v = ![1]`, `p₂ = 1`) and
`witness : LumenPCSWitness ℚ setup.d` (`f = 1`, `p₁ = X + 1`, `gExp = 1`), with `ε = 1 ≠ 0` and
`c = 1`, we have `q = X + 2 ≠ 0` and `IsCommittedPoly u witness.f witness.p₁ ε q c`, yet
`¬ OpenCongruence setup.d ε q c setup.p₂`. -/
theorem openCongruence_commit_discrepancy_counterexample :
    ∃ (setup : LumenPCSSetup ℚ 1) (witness : LumenPCSWitness ℚ setup.d) (ε : ℚ) (c : ℚ[X]),
      let u := generatorPowers setup.g 1
      let q := commitAuxPoly (fun i ↦ (setup.v i : ℚ)) witness.p₁ setup.p₂ witness.gExp
      ε ≠ 0 ∧ q ≠ 0 ∧
        IsCommittedPoly u witness.f witness.p₁ ε q c ∧
        ¬ OpenCongruence setup.d ε q c setup.p₂ := by
  let setup : LumenPCSSetup ℚ 1 :=
    { g := 1, v := fun _ ↦ 1, d := 2, hd := by decide, p₂ := 1, hp₂ := by simp }
  let witness : LumenPCSWitness ℚ setup.d :=
    { f := 1, hf := by simp [setup], p₁ := X + C 1, hp₁_monic := monic_X_add_C 1,
      hp₁_deg := by simp [setup], gExp := 1 }
  refine ⟨setup, witness, 1, 1, one_ne_zero, ?_, ?_, ?_⟩
  · intro hq
    have heval := congrArg (Polynomial.eval (0 : ℚ)) hq
    simp [setup, witness] at heval
  · simp [IsCommittedPoly, commitNumeratorPoly, commitAuxPoly, setup, witness]
    ring
  · intro hOpen
    rcases hOpen with ⟨k, hk⟩
    have h1 := congrArg (Polynomial.eval (1 : ℚ)) hk
    simp [setup, witness, commitAuxPoly] at h1

/-- Repaired opening congruence (matching `Commit` in line 215 and Section 6.1, line 528). -/
theorem repairedOpenCongruence_of_isCommittedPoly {α : ℕ} {u : Fin α → R} {f p₁ : R[X]}
    {ε : R} {q c : R[X]} (hCommit : IsCommittedPoly u f p₁ ε q c) (d : ℕ)
    (hf : PolyModEq d (C (∑ i : Fin α, u i) * f) 0) :
    PolyModEq d (C ε * q * c) p₁ := by
  rw [polyModEq_iff, hCommit, commitNumeratorPoly, add_sub_cancel_right]
  rw [polyModEq_iff, sub_zero] at hf
  exact hf

/-! ### VerifyPoly Equations (Section 4.1, lines 224–248) -/

/-- Componentwise encoding vector product $w_i = u_i \cdot v_i$ (Section 4.1, line 227). -/
@[expose]
def encodingProduct {α : ℕ} (u v : Fin α → R) (i : Fin α) : R :=
  u i * v i

@[simp]
theorem encodingProduct_apply {α : ℕ} (u v : Fin α → R) (i : Fin α) :
    encodingProduct u v i = u i * v i :=
  rfl

/-- Polynomial family $r_i(x) = \prod_{j=1}^d f(u_i) \cdot x^j$ (`VerifyPoly`, line 236). -/
noncomputable def verifyPolyR {α : ℕ} (d : ℕ) (f : R[X]) (u : Fin α → R) (i : Fin α) : R[X] :=
  ∏ j ∈ Finset.Icc 1 d, C (f.eval (u i)) * X ^ j

/-- Polynomial family $s_i(x) = \prod_{j=1}^d p_1(v_i) \cdot x^j$ (`VerifyPoly`, line 236). -/
noncomputable def verifyPolyS {α : ℕ} (d : ℕ) (p₁ : R[X]) (v : Fin α → R) (i : Fin α) : R[X] :=
  ∏ j ∈ Finset.Icc 1 d, C (p₁.eval (v i)) * X ^ j

/-- Polynomial family $t_i(x) = \prod_{j=1}^d p_2(v_i) \cdot x^j$ (`VerifyPoly`, line 236). -/
noncomputable def verifyPolyT {α : ℕ} (d : ℕ) (p₂ : R[X]) (v : Fin α → R) (i : Fin α) : R[X] :=
  ∏ j ∈ Finset.Icc 1 d, C (p₂.eval (v i)) * X ^ j

/-- The constraint sum in `VerifyPoly` (Section 4.1, line 231). -/
def verifyPolyConstraint {F : Type*} [Field F] {α : ℕ}
    (u v r s t : Fin α → F) (vr x : F) : F :=
  let w := encodingProduct u v
  (∑ i : Fin α, u i * r i) + (∑ i : Fin α, v i * s i) +
    (∑ i : Fin α, w i * (x ^ α * t i - (x ^ (i.val + 1) + (x ^ (i.val + 1))⁻¹))) +
    (∑ i : Fin α, (u i * t i) / (vr * x ^ α))

/-- Bivariate function $a(x, y)$ in `VerifyPoly` (Section 4.1, line 240). -/
def verifyPolyA {F : Type*} [Field F] {α : ℕ}
    (u v w : Fin α → F → F) (x y : F) : F :=
  (∑ i : Fin α, u i x * x ^ (i.val + 1) * (y ^ (i.val + 1))⁻¹) +
    y ^ α * (∑ i : Fin α, v i (x ^ (i.val + 1)) * (x ^ (i.val + 1))⁻¹) -
    x ^ α * (∑ i : Fin α, w i y * y)

/-- Bivariate function $b(x, y)$ in `VerifyPoly` (Section 4.1, line 241). -/
def verifyPolyB {F : Type*} [Field F] {α : ℕ}
    (u v w : Fin α → F → F) (x y : F) : F :=
  x ^ α * (∑ i : Fin α, u i (y ^ (i.val + 1))) -
    (∑ i : Fin α, v i x * ((y ^ α)⁻¹ - x ^ (i.val + 1))) -
    (∑ i : Fin α, w i (y ^ (i.val + 1)) * ((x ^ (i.val + 1))⁻¹ - x ^ (i.val + 1)))

/-- Bivariate function $d(x, y)$ in `VerifyPoly` (Section 4.1, line 242). -/
def verifyPolyD {F : Type*} [Field F] {α : ℕ}
    (u v w r : Fin α → F) (x y : F) : F :=
  (∑ i : Fin α, ((x ^ (i.val + 1))⁻¹ - y ^ (i.val + 1)) * u i * r i) -
    (x ^ α)⁻¹ * (∑ i : Fin α, v i * w i) +
    (∏ i : Fin α, w i * (x ^ (i.val + 1 + α))⁻¹)

/-- Bivariate function $e(x, y) = a(x, 1) + b(1, y) - d(x, y)$ (`VerifyPoly`, line 243). -/
@[expose]
def verifyPolyE {F : Type*} [Field F] (a b d : F → F → F) (x y : F) : F :=
  a x 1 + b 1 y - d x y

@[simp]
theorem verifyPolyE_apply {F : Type*} [Field F] (a b d : F → F → F) (x y : F) :
    verifyPolyE a b d x y = a x 1 + b 1 y - d x y :=
  rfl

/-- Verifier check equation $r = p (d(m, n) + n) - q$ in `VerifyPoly` (lines 246–247). -/
@[expose]
def verifyPolyVerifierCheck {F : Type*} [Field F] (d : F → F → F) (p q m n r : F) : Prop :=
  r = p * (d m n + n) - q

@[simp]
theorem verifyPolyVerifierCheck_iff {F : Type*} [Field F]
    (d : F → F → F) (p q m n r : F) :
    verifyPolyVerifierCheck d p q m n r ↔ r = p * (d m n + n) - q :=
  Iff.rfl

/-- **Refutation of the `VerifyPoly` Verifier Equation** (Section 4.1, line 247): for
all-nonzero inputs $u_0 = 1, v_0 = 1, w_0 = u_0 v_0 = 1, r_0 = 1, p = 1, q = 1$ over $\mathbb{Q}$,
with $m = a(1, q)$, $n = b(p, 1)$, and $r = e(p, q)$, we have $r = 2 \neq 0 = p (d(m, n) + n) - q$,
so `verifyPolyVerifierCheck d p q m n r` fails. -/
theorem verifyPolyVerifierCheck_counterexample :
    let u₀ : Fin 1 → ℚ := fun _ ↦ 1
    let v₀ : Fin 1 → ℚ := fun _ ↦ 1
    let w₀ : Fin 1 → ℚ := encodingProduct u₀ v₀
    let r₀ : Fin 1 → ℚ := fun _ ↦ 1
    let a := verifyPolyA (fun i _ ↦ u₀ i) (fun i _ ↦ v₀ i) (fun i _ ↦ w₀ i)
    let b := verifyPolyB (fun i _ ↦ u₀ i) (fun i _ ↦ v₀ i) (fun i _ ↦ w₀ i)
    let d := verifyPolyD u₀ v₀ w₀ r₀
    let e := verifyPolyE a b d
    let p : ℚ := 1
    let q : ℚ := 1
    let m := a 1 q
    let n := b p 1
    let r := e p q
    u₀ 0 ≠ 0 ∧ v₀ 0 ≠ 0 ∧ w₀ 0 ≠ 0 ∧ r₀ 0 ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧
      r = 2 ∧ p * (d m n + n) - q = 0 ∧ ¬ verifyPolyVerifierCheck d p q m n r := by
  dsimp only
  refine ⟨one_ne_zero, one_ne_zero, by simp [encodingProduct], one_ne_zero,
    one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
  · norm_num [verifyPolyE, verifyPolyA, verifyPolyB, verifyPolyD, encodingProduct]
  · norm_num [verifyPolyA, verifyPolyB, verifyPolyD, encodingProduct]
  · intro hCheck
    simp only [verifyPolyVerifierCheck, verifyPolyE] at hCheck
    norm_num [verifyPolyA, verifyPolyB, verifyPolyD, encodingProduct] at hCheck

/-- For constant coefficient vectors $u_i$ and vanishing $v_i = w_i = 0$, the leading sum
$\sum_{i=1}^\alpha u_i x^i y^{-i}$ of $a(x, y)$ satisfies $a(x, y) = a(x y^{-1}, 1)$. -/
theorem verifyPolyA_first_term_scale {F : Type*} [Field F] {α : ℕ}
    (u₀ : Fin α → F) (x y : F) :
    verifyPolyA (fun i _ ↦ u₀ i) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x y =
      verifyPolyA (fun i _ ↦ u₀ i) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (x * y⁻¹) 1 := by
  simp only [verifyPolyA, zero_mul, sum_const_zero, mul_zero, add_zero, sub_zero,
    one_pow, inv_one, mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, inv_pow, mul_assoc]

/-- **Counterexample to Unconditional $a(x, y) = a(xy, 1)$** (Section 4.1, line 246). -/
theorem verifyPolyA_mul_one_counterexample :
    let u : Fin 1 → ℚ → ℚ := fun _ _ ↦ 1
    let v : Fin 1 → ℚ → ℚ := fun _ _ ↦ 0
    let w : Fin 1 → ℚ → ℚ := fun _ _ ↦ 0
    verifyPolyA u v w 1 2 ≠ verifyPolyA u v w (1 * 2) 1 := by
  norm_num [verifyPolyA]

/-! ### VerifyEval Protocol and Concrete LUMEN PCS Construction (Section 4.1, lines 204–264) -/

/-- Step 1 of `VerifyEval` (line 256): verifier modular reduction $\hat{b} = b \bmod d$. -/
@[expose]
def challengeMod (b d : ℕ) : ℕ :=
  b % d

@[simp]
theorem challengeMod_apply (b d : ℕ) : challengeMod b d = b % d :=
  rfl

/-- Step 2 of `VerifyEval` (line 257): prover decomposition $f(x) = h_1(x) \cdot b - h_2(x)$. -/
@[expose]
noncomputable def evalDecompose (h₁ h₂ : R[X]) (b : R) : R[X] :=
  C b * h₁ - h₂

@[simp]
theorem eval_evalDecompose (h₁ h₂ : R[X]) (b x : R) :
    (evalDecompose h₁ h₂ b).eval x = b * h₁.eval x - h₂.eval x := by
  simp [evalDecompose]

/-- Step 3 of `VerifyEval` (line 258): masked evaluation $z' = p(z) + \alpha \cdot z$. -/
@[expose]
noncomputable def maskedEval (p : R[X]) (α z : R) : R :=
  p.eval z + α * z

@[simp]
theorem maskedEval_apply (p : R[X]) (α z : R) :
    maskedEval p α z = p.eval z + α * z :=
  rfl

/-- Honest prover polynomial $h_1(X) = p_1(X) + \alpha \cdot X$ (`VerifyEval`, lines 257–258). -/
@[expose]
noncomputable def verifyEvalHonestH1 (p₁ : R[X]) (α : R) : R[X] :=
  p₁ + C α * X

@[simp]
theorem eval_verifyEvalHonestH1 (p₁ : R[X]) (α v : R) :
    (verifyEvalHonestH1 p₁ α).eval v = maskedEval p₁ α v := by
  simp [verifyEvalHonestH1, maskedEval]

/-- Honest prover polynomial $h_2(X) = \hat{b} \cdot (p_1(X) + \alpha X) - f(X)$
(`VerifyEval`, line 257). -/
@[expose]
noncomputable def verifyEvalHonestH2 (f p₁ : R[X]) (α bHat : R) : R[X] :=
  C bHat * verifyEvalHonestH1 p₁ α - f

@[simp]
theorem evalDecompose_verifyEvalHonest (f p₁ : R[X]) (α bHat : R) :
    evalDecompose (verifyEvalHonestH1 p₁ α) (verifyEvalHonestH2 f p₁ α bHat) bHat = f := by
  simp [evalDecompose, verifyEvalHonestH2]

/-- Step 4 of `VerifyEval` (line 260). -/
noncomputable def evalCommitPrime {F : Type*} [Field F] {αCount : ℕ}
    (u : Fin αCount → F) (f p₁ q : F[X]) (α v x : F) : F :=
  ((∑ i : Fin αCount, u i) * f.eval x + p₁.eval v) / (α * q.eval v)

/-- Step 6 of `VerifyEval` (line 262): verifier check $f(v) = \hat{b} \cdot v' - u' \cdot |v|$. -/
@[expose]
def verifyEvalCheck (f : R[X]) (v bHat vPrime uPrime cardV : R) : Prop :=
  f.eval v = bHat * vPrime - uPrime * cardV

@[simp]
theorem verifyEvalCheck_iff (f : R[X]) (v bHat vPrime uPrime cardV : R) :
    verifyEvalCheck f v bHat vPrime uPrime cardV ↔ f.eval v = bHat * vPrime - uPrime * cardV :=
  Iff.rfl

/-- Forward implication from Step 2 of `VerifyEval` (`f = C (b : R) * h₁ - h₂`): if $b < d$,
$h_1(v) = v'$, and $h_2(v) = u' \cdot |v|$, then $f(v) = \hat{b} \cdot v' - u' \cdot |v|$ where
$\hat{b} = b \bmod d$. -/
theorem verifyEvalCheck_honest_steps (f h₁ h₂ : R[X]) (v vPrime uPrime cardV : R)
    (b d : ℕ) (hf : f = C (b : R) * h₁ - h₂) (hbd : b < d)
    (hh₁ : h₁.eval v = vPrime) (hh₂ : h₂.eval v = uPrime * cardV) :
    verifyEvalCheck f v ((challengeMod b d : ℕ) : R) vPrime uPrime cardV := by
  rw [verifyEvalCheck, challengeMod, Nat.mod_eq_of_lt hbd, hf]
  simp [hh₁, hh₂]

end PCSConstruction

/-- Opening randomness $(p_1, \epsilon, g_{\mathrm{exp}})$ for LUMEN's Section 4.1 commitment
scheme (`main.tex:204-217`), with monic masking polynomial $p_1$ and $\epsilon \neq 0$. -/
@[ext]
structure LumenOpening (F : Type*) [CommRing F] where
  /-- Monic masking polynomial $p_1(x)$. -/
  p₁ : F[X]
  /-- Monicity of $p_1(x)$. -/
  hp₁_monic : p₁.Monic
  /-- Nonzero scalar blinding challenge $\epsilon$. -/
  ε : F
  /-- Nonvanishing of $\epsilon$. -/
  hε : ε ≠ 0
  /-- Exponent $g_{\mathrm{exp}}$ in $q(x) = \sum_i v_i p_1(x) + p_2(x)^g$. -/
  gExp : ℕ

/-- Auxiliary polynomial $q(x) = \sum_{i \in |v|} v_i p_1(x) + p_2(x)^g$ generated by LUMEN
`Commit` (`main.tex:213`). -/
@[expose]
noncomputable def lumenCommitQ {F : Type*} [CommRing F] {α : ℕ}
    (pp : LumenPCSSetup F α) (w : LumenPCSWitness F pp.d) : F[X] :=
  commitAuxPoly (fun i ↦ (pp.v i : F)) w.p₁ pp.p₂ w.gExp

@[simp]
theorem lumenCommitQ_apply {F : Type*} [CommRing F] {α : ℕ}
    (pp : LumenPCSSetup F α) (w : LumenPCSWitness F pp.d) :
    lumenCommitQ pp w = commitAuxPoly (fun i ↦ (pp.v i : F)) w.p₁ pp.p₂ w.gExp :=
  rfl

/-- Rational commitment $c(x) = \frac{(\sum_{g \in u} g) f(x) + p_1(x)}{\epsilon \cdot q(x)}$
in `RatFunc F` generated by LUMEN `Commit` (`main.tex:215`). -/
@[expose]
noncomputable def lumenCommitC {F : Type*} [Field F] {α : ℕ}
    (pp : LumenPCSSetup F α) (ε : F) (w : LumenPCSWitness F pp.d) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (commitNumeratorPoly (generatorPowers pp.g α) w.f w.p₁) /
    algebraMap F[X] (RatFunc F) (C ε * lumenCommitQ pp w)

@[simp]
theorem lumenCommitC_apply {F : Type*} [Field F] {α : ℕ}
    (pp : LumenPCSSetup F α) (ε : F) (w : LumenPCSWitness F pp.d) :
    lumenCommitC pp ε w =
      algebraMap F[X] (RatFunc F) (commitNumeratorPoly (generatorPowers pp.g α) w.f w.p₁) /
        algebraMap F[X] (RatFunc F) (C ε * lumenCommitQ pp w) :=
  rfl

/-- Verbatim LUMEN `Open` predicate (`main.tex:221`): $\epsilon \cdot q(x) \cdot c(x)$ equals a
polynomial `prod` satisfying $\mathrm{prod} \equiv p_2(x) \pmod{x^d - 1}$. -/
@[expose]
def lumenOpenVerbatim {F : Type*} [Field F] {α : ℕ}
    (pp : LumenPCSSetup F α) (ε : F) (comm : RatFunc F × F[X]) : Prop :=
  ∃ prod : F[X],
    algebraMap F[X] (RatFunc F) (C ε * comm.2) * comm.1 = algebraMap F[X] (RatFunc F) prod ∧
      PolyModEq pp.d prod pp.p₂

@[simp]
theorem lumenOpenVerbatim_iff {F : Type*} [Field F] {α : ℕ}
    (pp : LumenPCSSetup F α) (ε : F) (comm : RatFunc F × F[X]) :
    lumenOpenVerbatim pp ε comm ↔
      ∃ prod : F[X],
        algebraMap F[X] (RatFunc F) (C ε * comm.2) * comm.1 = algebraMap F[X] (RatFunc F) prod ∧
          PolyModEq pp.d prod pp.p₂ :=
  Iff.rfl

/-- Repaired LUMEN `Open` predicate (matching `Commit` in `main.tex:215`):
$\epsilon \cdot q(x) \cdot c(x)$ equals a polynomial `prod` congruent modulo $x^d - 1$ to
$(\sum_{g \in u} g) f(x) + p_1(x)$. -/
@[expose]
def lumenOpenRepaired {F : Type*} [Field F] {α : ℕ}
    (pp : LumenPCSSetup F α) (ε : F) (comm : RatFunc F × F[X]) (f p₁ : F[X]) : Prop :=
  ∃ prod : F[X],
    algebraMap F[X] (RatFunc F) (C ε * comm.2) * comm.1 = algebraMap F[X] (RatFunc F) prod ∧
      PolyModEq pp.d prod (commitNumeratorPoly (generatorPowers pp.g α) f p₁)

@[simp]
theorem lumenOpenRepaired_iff {F : Type*} [Field F] {α : ℕ}
    (pp : LumenPCSSetup F α) (ε : F) (comm : RatFunc F × F[X]) (f p₁ : F[X]) :
    lumenOpenRepaired pp ε comm f p₁ ↔
      ∃ prod : F[X],
        algebraMap F[X] (RatFunc F) (C ε * comm.2) * comm.1 = algebraMap F[X] (RatFunc F) prod ∧
          PolyModEq pp.d prod (commitNumeratorPoly (generatorPowers pp.g α) f p₁) :=
  Iff.rfl

/-- LUMEN `VerifyEval` decision predicate (`main.tex:256-263`). -/
@[expose]
def lumenVerifyEval {F : Type*} [CommRing F] (d α : ℕ) (y : F) (b : Fin 2)
    (π : ℕ × F × F × F) : Prop :=
  π.1 = challengeMod b.val d ∧
    y = ((challengeMod b.val d : ℕ) : F) * π.2.1 - π.2.2.1 * (α : F)

@[simp]
theorem lumenVerifyEval_iff {F : Type*} [CommRing F] (d α : ℕ) (y : F) (b : Fin 2)
    (π : ℕ × F × F × F) :
    lumenVerifyEval d α y b π ↔
      π.1 = challengeMod b.val d ∧
        y = ((challengeMod b.val d : ℕ) : F) * π.2.1 - π.2.2.1 * (α : F) :=
  Iff.rfl

/-- Faithful Section 4.1 LUMEN `CommitmentScheme` with verbatim `Open` (`main.tex:204-222`). -/
@[expose]
noncomputable def lumenCommitmentSchemeVerbatim (F : Type*) [Field F] (α : ℕ) :
    CommitmentScheme (LumenPCSSetup F α) (LumenPCSSetup F α) F[X] (RatFunc F × F[X])
      (LumenOpening F) :=
  { setup := id
    commit pp f r :=
      let q := commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp
      let c := algebraMap F[X] (RatFunc F)
        (commitNumeratorPoly (generatorPowers pp.g α) f r.p₁) /
        algebraMap F[X] (RatFunc F) (C r.ε * q)
      (c, q)
    openCommit pp comm _ r :=
      @decide (lumenOpenVerbatim pp r.ε comm) (Classical.propDecidable _) }

@[simp]
theorem lumenCommitmentSchemeVerbatim_setup {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) :
    (lumenCommitmentSchemeVerbatim F α).setup pp = pp :=
  rfl

@[simp]
theorem lumenCommitmentSchemeVerbatim_commit {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (f : F[X]) (r : LumenOpening F) :
    (lumenCommitmentSchemeVerbatim F α).commit pp f r =
      (algebraMap F[X] (RatFunc F) (commitNumeratorPoly (generatorPowers pp.g α) f r.p₁) /
        algebraMap F[X] (RatFunc F)
          (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp),
        commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp) :=
  rfl

@[simp]
theorem lumenCommitmentSchemeVerbatim_openCommit {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (comm : RatFunc F × F[X]) (f : F[X]) (r : LumenOpening F) :
    (lumenCommitmentSchemeVerbatim F α).openCommit pp comm f r =
      @decide (lumenOpenVerbatim pp r.ε comm) (Classical.propDecidable _) :=
  rfl

/-- Repaired Section 4.1 LUMEN `CommitmentScheme` checking congruence to `commitNumeratorPoly`
(`main.tex:215`). -/
@[expose]
noncomputable def lumenCommitmentSchemeRepaired (F : Type*) [Field F] (α : ℕ) :
    CommitmentScheme (LumenPCSSetup F α) (LumenPCSSetup F α) F[X] (RatFunc F × F[X])
      (LumenOpening F) :=
  { setup := id
    commit pp f r :=
      let q := commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp
      let c := algebraMap F[X] (RatFunc F)
        (commitNumeratorPoly (generatorPowers pp.g α) f r.p₁) /
        algebraMap F[X] (RatFunc F) (C r.ε * q)
      (c, q)
    openCommit pp comm f r :=
      @decide (lumenOpenRepaired pp r.ε comm f r.p₁) (Classical.propDecidable _) }

@[simp]
theorem lumenCommitmentSchemeRepaired_setup {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) :
    (lumenCommitmentSchemeRepaired F α).setup pp = pp :=
  rfl

@[simp]
theorem lumenCommitmentSchemeRepaired_commit {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (f : F[X]) (r : LumenOpening F) :
    (lumenCommitmentSchemeRepaired F α).commit pp f r =
      (algebraMap F[X] (RatFunc F) (commitNumeratorPoly (generatorPowers pp.g α) f r.p₁) /
        algebraMap F[X] (RatFunc F)
          (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp),
        commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp) :=
  rfl

@[simp]
theorem lumenCommitmentSchemeRepaired_openCommit {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (comm : RatFunc F × F[X]) (f : F[X]) (r : LumenOpening F) :
    (lumenCommitmentSchemeRepaired F α).openCommit pp comm f r =
      @decide (lumenOpenRepaired pp r.ε comm f r.p₁) (Classical.propDecidable _) :=
  rfl

/-- Faithful Section 4.1 LUMEN `PolynomialCommitmentScheme` with verbatim `Open` and
`VerifyEval` (`main.tex:204-264`). -/
@[expose]
noncomputable def lumenPCSVerbatim (F : Type*) [Field F] (α : ℕ) :
    PolynomialCommitmentScheme (LumenPCSSetup F α) (LumenPCSSetup F α) F
      (RatFunc F × F[X]) (LumenOpening F) (Fin 2) (ℕ × F × F × F) :=
  { toCommitmentScheme := lumenCommitmentSchemeVerbatim F α
    evalProver pp f r z b :=
      let q := commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp
      (challengeMod b.val pp.d, maskedEval r.p₁ (α : F) z, maskedEval pp.p₂ (α : F) pp.g,
        evalCommitPrime (generatorPowers pp.g α) f r.p₁ q (α : F) z z)
    evalVerifier pp _ _ y b π :=
      @decide (lumenVerifyEval pp.d α y b π) (Classical.propDecidable _) }

@[simp]
theorem lumenPCSVerbatim_commit {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (f : F[X]) (r : LumenOpening F) :
    (lumenPCSVerbatim F α).commit pp f r =
      (algebraMap F[X] (RatFunc F) (commitNumeratorPoly (generatorPowers pp.g α) f r.p₁) /
        algebraMap F[X] (RatFunc F)
          (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp),
        commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp) :=
  rfl

@[simp]
theorem lumenPCSVerbatim_evalProver {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (f : F[X]) (r : LumenOpening F) (z : F) (b : Fin 2) :
    (lumenPCSVerbatim F α).evalProver pp f r z b =
      (challengeMod b.val pp.d, maskedEval r.p₁ (α : F) z, maskedEval pp.p₂ (α : F) pp.g,
        evalCommitPrime (generatorPowers pp.g α) f r.p₁
          (commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp) (α : F) z z) :=
  rfl

theorem lumenPCSVerbatim_evalVerifier_def {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (comm : RatFunc F × F[X]) (z y : F) (b : Fin 2)
    (π : ℕ × F × F × F) :
    (lumenPCSVerbatim F α).evalVerifier pp comm z y b π =
      @decide (lumenVerifyEval pp.d α y b π) (Classical.propDecidable _) :=
  rfl

@[simp]
theorem lumenPCSVerbatim_evalVerifier_eq_true {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (comm : RatFunc F × F[X]) (z y : F) (b : Fin 2)
    (π : ℕ × F × F × F) :
    (lumenPCSVerbatim F α).evalVerifier pp comm z y b π = true ↔
      lumenVerifyEval pp.d α y b π :=
  @decide_eq_true_iff (lumenVerifyEval pp.d α y b π) (Classical.propDecidable _)

/-- Repaired-Open Section 4.1 LUMEN `PolynomialCommitmentScheme` with faithful `VerifyEval`
(`main.tex:204-264`). -/
@[expose]
noncomputable def lumenPCSRepaired (F : Type*) [Field F] (α : ℕ) :
    PolynomialCommitmentScheme (LumenPCSSetup F α) (LumenPCSSetup F α) F
      (RatFunc F × F[X]) (LumenOpening F) (Fin 2) (ℕ × F × F × F) :=
  { toCommitmentScheme := lumenCommitmentSchemeRepaired F α
    evalProver pp f r z b :=
      let q := commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp
      (challengeMod b.val pp.d, maskedEval r.p₁ (α : F) z, maskedEval pp.p₂ (α : F) pp.g,
        evalCommitPrime (generatorPowers pp.g α) f r.p₁ q (α : F) z z)
    evalVerifier pp _ _ y b π :=
      @decide (lumenVerifyEval pp.d α y b π) (Classical.propDecidable _) }

@[simp]
theorem lumenPCSRepaired_commit {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (f : F[X]) (r : LumenOpening F) :
    (lumenPCSRepaired F α).commit pp f r =
      (algebraMap F[X] (RatFunc F) (commitNumeratorPoly (generatorPowers pp.g α) f r.p₁) /
        algebraMap F[X] (RatFunc F)
          (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp),
        commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp) :=
  rfl

@[simp]
theorem lumenPCSRepaired_evalProver {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (f : F[X]) (r : LumenOpening F) (z : F) (b : Fin 2) :
    (lumenPCSRepaired F α).evalProver pp f r z b =
      (challengeMod b.val pp.d, maskedEval r.p₁ (α : F) z, maskedEval pp.p₂ (α : F) pp.g,
        evalCommitPrime (generatorPowers pp.g α) f r.p₁
          (commitAuxPoly (fun i ↦ (pp.v i : F)) r.p₁ pp.p₂ r.gExp) (α : F) z z) :=
  rfl

theorem lumenPCSRepaired_evalVerifier_def {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (comm : RatFunc F × F[X]) (z y : F) (b : Fin 2)
    (π : ℕ × F × F × F) :
    (lumenPCSRepaired F α).evalVerifier pp comm z y b π =
      @decide (lumenVerifyEval pp.d α y b π) (Classical.propDecidable _) :=
  rfl

@[simp]
theorem lumenPCSRepaired_evalVerifier_eq_true {F : Type*} [Field F] (α : ℕ)
    (pp : LumenPCSSetup F α) (comm : RatFunc F × F[X]) (z y : F) (b : Fin 2)
    (π : ℕ × F × F × F) :
    (lumenPCSRepaired F α).evalVerifier pp comm z y b π = true ↔
      lumenVerifyEval pp.d α y b π :=
  @decide_eq_true_iff (lumenVerifyEval pp.d α y b π) (Classical.propDecidable _)

private lemma ratFunc_algebraMap_inj {F : Type*} [Field F] :
    Function.Injective (algebraMap F[X] (RatFunc F)) :=
  IsFractionRing.injective F[X] (RatFunc F)

/-- **Refutation 1 (PCS Correctness)**: `lumenCommitmentSchemeVerbatim` is not `IsCorrect` under
valid
`LumenPCSSetup` and `LumenPCSWitness` hypotheses (`main.tex:215, 221`). -/
theorem lumenCommitmentSchemeVerbatim_not_isCorrect :
    ¬ (lumenCommitmentSchemeVerbatim ℚ 1).IsCorrect := by
  classical
  intro hCorr
  let pp : LumenPCSSetup ℚ 1 :=
    { g := 1, v := fun _ ↦ 1, d := 2, hd := by decide, p₂ := 1, hp₂ := by simp }
  let w : LumenPCSWitness ℚ pp.d :=
    { f := 1, hf := by simp [pp], p₁ := X + C 1, hp₁_monic := monic_X_add_C 1,
      hp₁_deg := by simp [pp], gExp := 1 }
  let r : LumenOpening ℚ := ⟨w.p₁, w.hp₁_monic, 1, one_ne_zero, w.gExp⟩
  have hOpen := hCorr pp w.f r
  simp only [lumenCommitmentSchemeVerbatim, id_eq] at hOpen
  replace hOpen := of_decide_eq_true hOpen
  simp only [lumenOpenVerbatim] at hOpen
  rcases hOpen with ⟨prod, hProd, hMod⟩
  have hq : commitAuxPoly (fun i ↦ (pp.v i : ℚ)) r.p₁ pp.p₂ r.gExp ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp [pp, r, w] at he
  have hden : algebraMap ℚ[X] (RatFunc ℚ)
      (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : ℚ)) r.p₁ pp.p₂ r.gExp) ≠ 0 :=
    (map_ne_zero_iff _ ratFunc_algebraMap_inj).mpr (mul_ne_zero (C_ne_zero.mpr r.hε) hq)
  rw [mul_div_cancel₀ _ hden] at hProd
  have hEq : commitNumeratorPoly (generatorPowers pp.g 1) w.f r.p₁ = prod :=
    ratFunc_algebraMap_inj hProd
  rw [← hEq] at hMod
  rcases hMod with ⟨k, hk⟩
  have hev := congrArg (Polynomial.eval (1 : ℚ)) hk
  simp [pp, r, w, commitNumeratorPoly] at hev

/-- **Refutation 2a (Verbatim PCS Binding)**: `lumenCommitmentSchemeVerbatim` is not `IsBinding`
(`main.tex:221`). -/
theorem lumenCommitmentSchemeVerbatim_not_isBinding :
    ¬ (lumenCommitmentSchemeVerbatim ℚ 1).IsBinding := by
  classical
  intro hBind
  let pp : LumenPCSSetup ℚ 1 :=
    { g := 1, v := fun _ ↦ 1, d := 2, hd := by decide, p₂ := 1, hp₂ := by simp }
  let r : LumenOpening ℚ := ⟨1, monic_one, 1, one_ne_zero, 1⟩
  let q : ℚ[X] := 1
  let c : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) 1
  have hOpen : lumenOpenVerbatim pp r.ε (c, q) := by
    refine ⟨1, ?_, PolyModEq.refl pp.d 1⟩
    simp [c, q, r]
  have hf : (0 : ℚ[X]) = 1 :=
    hBind pp (c, q) 0 1 r r (by simpa [lumenCommitmentSchemeVerbatim] using hOpen)
      (by simpa [lumenCommitmentSchemeVerbatim] using hOpen)
  exact zero_ne_one hf

section ZMod5Counterexamples

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Refutation 2b (Repaired PCS Binding)**: `lumenCommitmentSchemeRepaired` is not `IsBinding`
(`main.tex:215`). -/
theorem lumenCommitmentSchemeRepaired_not_isBinding :
    ¬ (lumenCommitmentSchemeRepaired (ZMod 5) 4).IsBinding := by
  classical
  intro hBind
  let pp : LumenPCSSetup (ZMod 5) 4 :=
    { g := 2, v := ![1, 1, 1, 1], d := 2, hd := by decide, p₂ := 1, hp₂ := by simp }
  let r : LumenOpening (ZMod 5) := ⟨X, monic_X, 1, one_ne_zero, 1⟩
  let comm := (lumenCommitmentSchemeRepaired (ZMod 5) 4).commit pp 0 r
  have hsum : ∑ i : Fin 4, generatorPowers pp.g 4 i = 0 := by decide
  have hq : commitAuxPoly (fun i ↦ (pp.v i : ZMod 5)) r.p₁ pp.p₂ r.gExp ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ZMod 5)) h0
    simp [pp, r] at he
  have hden : algebraMap (ZMod 5)[X] (RatFunc (ZMod 5))
      (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : ZMod 5)) r.p₁ pp.p₂ r.gExp) ≠ 0 :=
    (map_ne_zero_iff _ ratFunc_algebraMap_inj).mpr (mul_ne_zero (C_ne_zero.mpr r.hε) hq)
  have h0 : (lumenCommitmentSchemeRepaired (ZMod 5) 4).openCommit pp comm 0 r = true := by
    simp only [lumenCommitmentSchemeRepaired]
    refine decide_eq_true ?_
    simp only [lumenOpenRepaired]
    refine ⟨commitNumeratorPoly (generatorPowers pp.g 4) 0 r.p₁, ?_, PolyModEq.refl _ _⟩
    simp only [comm, lumenCommitmentSchemeRepaired]
    rw [mul_div_cancel₀ _ hden]
  have h1 : (lumenCommitmentSchemeRepaired (ZMod 5) 4).openCommit pp comm X r = true := by
    simp only [lumenCommitmentSchemeRepaired]
    refine decide_eq_true ?_
    simp only [lumenOpenRepaired]
    refine ⟨commitNumeratorPoly (generatorPowers pp.g 4) 0 r.p₁, ?_, ?_⟩
    · simp only [comm, lumenCommitmentSchemeRepaired]
      rw [mul_div_cancel₀ _ hden]
    · simp only [commitNumeratorPoly, hsum, map_zero, zero_mul, zero_add]
      exact PolyModEq.refl _ _
  have hEq : (0 : (ZMod 5)[X]) = X := hBind pp comm 0 X r r h0 h1
  have hC := congrArg (fun p : (ZMod 5)[X] ↦ p.eval 1) hEq
  simp at hC

end ZMod5Counterexamples

/-- **Refutation 3 (`VerifyEval` Completeness)**: `lumenPCSVerbatim` and `lumenPCSRepaired` fail
`IsEvalComplete`
(`main.tex:256-264`). -/
theorem lumenPCS_verifyEval_not_isEvalComplete :
    ¬ (lumenPCSVerbatim ℚ 1).IsEvalComplete ∧
      ¬ (lumenPCSRepaired ℚ 1).IsEvalComplete := by
  classical
  let pp : LumenPCSSetup ℚ 1 :=
    { g := 1, v := fun _ ↦ 1, d := 2, hd := by decide, p₂ := 1, hp₂ := by simp }
  let w : LumenPCSWitness ℚ pp.d :=
    { f := 1, hf := by simp [pp], p₁ := X, hp₁_monic := monic_X,
      hp₁_deg := by simp [pp], gExp := 1 }
  let r : LumenOpening ℚ := ⟨w.p₁, w.hp₁_monic, 1, one_ne_zero, w.gExp⟩
  have hFail :
      ¬ lumenVerifyEval pp.d 1 (w.f.eval 0) 0
          ((lumenPCSVerbatim ℚ 1).evalProver pp w.f r 0 0) := by
    intro hV
    rcases hV with ⟨_, hEq⟩
    simp [lumenPCSVerbatim, challengeMod, maskedEval, pp, r, w] at hEq
    norm_num at hEq
  constructor <;> intro hComp
  · have hAcc := hComp pp w.f r 0 0
    simp only [lumenPCSVerbatim, lumenCommitmentSchemeVerbatim, id_eq, decide_eq_true_eq] at hAcc
    exact hFail hAcc
  · have hAcc := hComp pp w.f r 0 0
    simp only [lumenPCSRepaired, lumenCommitmentSchemeRepaired, id_eq, decide_eq_true_eq] at hAcc
    exact hFail hAcc

/-- **Refutation 4 (`VerifyEval` Soundness)**: `lumenPCSVerbatim` and `lumenPCSRepaired` fail
`IsEvalSound`
(`main.tex:256-264`): for any valid `pp : LumenPCSSetup ℚ α` (`α ≥ 1`) and valid witness `w`
with `w.f = 0`, the false claim `y = 1 ≠ 0 = w.f.eval v` is accepted for every challenge bit
`b : Fin 2`. -/
theorem lumenPCS_verifyEval_not_isEvalSound {α : ℕ} (hα : 1 ≤ α)
    (pp : LumenPCSSetup ℚ α) (w : LumenPCSWitness ℚ pp.d) (hw : w.f = 0)
    {ε : ℚ} (hε : ε ≠ 0) (v : ℚ) :
    let r : LumenOpening ℚ := ⟨w.p₁, w.hp₁_monic, ε, hε, w.gExp⟩
    let comm := (lumenPCSRepaired ℚ α).commit pp w.f r
    let π : Fin 2 → ℕ × ℚ × ℚ × ℚ := fun b ↦ (challengeMod b.val pp.d, 0, -(α : ℚ)⁻¹, 0)
    (1 : ℚ) ≠ w.f.eval v ∧
      (∀ b : Fin 2, (lumenPCSVerbatim ℚ α).evalVerifier pp comm v 1 b (π b) = true) ∧
      (∀ b : Fin 2, (lumenPCSRepaired ℚ α).evalVerifier pp comm v 1 b (π b) = true) := by
  classical
  have hα0 : (α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨by simp [hw], fun b ↦ ?_, fun b ↦ ?_⟩
  · simp [lumenPCSVerbatim, lumenVerifyEval, hα0]
  · simp [lumenPCSRepaired, lumenVerifyEval, hα0]

/-- Standing-hypothesis non-vacuity witness for `LumenPCSSetup ℚ 2` and `LumenPCSWitness ℚ 3`
(`α = 2`, `d = 3`, `g = 2`, nontrivial polynomials `f, p₁, p₂`, and `q ≠ 0`). -/
theorem lumenPCSSetup_witness_nonempty :
    ∃ (setup : LumenPCSSetup ℚ 2) (w : LumenPCSWitness ℚ setup.d),
      setup.g = 2 ∧ setup.d = 3 ∧ w.f ≠ 0 ∧ w.p₁ ≠ 0 ∧ setup.p₂ ≠ 0 ∧
        lumenCommitQ setup w ≠ 0 := by
  let setup : LumenPCSSetup ℚ 2 :=
    { g := 2, v := ![1, 2], d := 3, hd := by decide, p₂ := X + 1, hp₂ := by compute_degree! }
  let w : LumenPCSWitness ℚ setup.d :=
    { f := X ^ 2 + 1
      hf := by dsimp only [setup]; compute_degree!
      p₁ := X ^ 2 + X + 1
      hp₁_monic := by rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
      hp₁_deg := by dsimp only [setup]; compute_degree!
      gExp := 1 }
  refine ⟨setup, w, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro h; have he := congrArg (Polynomial.eval (0 : ℚ)) h; simp [w] at he
  · intro h; have he := congrArg (Polynomial.eval (0 : ℚ)) h; simp [w] at he
  · intro h; have he := congrArg (Polynomial.eval (0 : ℚ)) h; simp [setup] at he
  · intro h
    have he := congrArg (Polynomial.eval (0 : ℚ)) h
    simp [lumenCommitQ, commitAuxPoly, setup, w] at he
    norm_num at he

/-! ### Section 4.2: Recursive Proof Composition Protocol -/

section RecursiveProtocol

variable {R : Type*} [CommRing R]

/-- The polynomial linear combination in the recursive relation $R$ (Section 4.2, line 273). -/
@[expose]
noncomputable def recursiveStepLinearComb {α : ℕ}
    (u v w : Fin α → R) (r s t : Fin α → R[X]) : R[X] :=
  (∑ i : Fin α, C (u i) * r i) + (∑ i : Fin α, C (v i) * s i) +
    (∑ i : Fin α, C (w i) * t i)

@[simp]
theorem eval_recursiveStepLinearComb {α : ℕ}
    (u v w : Fin α → R) (r s t : Fin α → R[X]) (x : R) :
    (recursiveStepLinearComb u v w r s t).eval x =
      (∑ i : Fin α, u i * (r i).eval x) + (∑ i : Fin α, v i * (s i).eval x) +
        (∑ i : Fin α, w i * (t i).eval x) := by
  simp [recursiveStepLinearComb, eval_finsetSum]

/-- The recursive step relation $\sum_i u_i r_i(x) + \sum_i v_i s_i(x) + \sum_i w_i t_i(x) = g^k$
(Section 4.2, line 273). -/
@[expose]
def IsRecursiveStepRelation {α : ℕ}
    (u v w : Fin α → R) (r s t : Fin α → R[X]) (g : R) (k : ℕ) : Prop :=
  recursiveStepLinearComb u v w r s t = C (g ^ k)

/-- Aggregated group state $G_t = \sum_{i=0}^n H(\mathrm{Agg}_i)$ (Section 4.2, line 274). -/
@[expose]
def recursiveGroupState {Agg : Type*} (H : Agg → R) (aggStep : ℕ → Agg) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), H (aggStep i)

@[simp]
theorem recursiveGroupState_zero {Agg : Type*} (H : Agg → R) (aggStep : ℕ → Agg) :
    recursiveGroupState H aggStep 0 = H (aggStep 0) := by
  simp [recursiveGroupState]

theorem recursiveGroupState_succ {Agg : Type*} (H : Agg → R) (aggStep : ℕ → Agg) (n : ℕ) :
    recursiveGroupState H aggStep (n + 1) =
      recursiveGroupState H aggStep n + H (aggStep (n + 1)) := by
  simp [recursiveGroupState, Finset.sum_range_succ]

/-- Recursive commitment chain $C_t(x) = c_n(H(c_{n-1}(x))) + c_{n-1}(H(c_{n-2}(x))) + \cdots$
across recursion levels $1, \dots, n$ (Section 4.2, line 275). -/
@[expose]
noncomputable def recursiveCommitmentChain (H : R → R) (c : ℕ → R[X]) : ℕ → R → R
  | 0, _ => 0
  | n + 1, x => (c (n + 1)).eval (H ((c n).eval x)) + recursiveCommitmentChain H c n x

@[simp]
theorem recursiveCommitmentChain_zero (H : R → R) (c : ℕ → R[X]) (x : R) :
    recursiveCommitmentChain H c 0 x = 0 :=
  rfl

@[simp]
theorem recursiveCommitmentChain_succ (H : R → R) (c : ℕ → R[X]) (n : ℕ) (x : R) :
    recursiveCommitmentChain H c (n + 1) x =
      (c (n + 1)).eval (H ((c n).eval x)) + recursiveCommitmentChain H c n x :=
  rfl

/-- Closed-form sum representation of `recursiveCommitmentChain` (Section 4.2, line 275). -/
theorem recursiveCommitmentChain_eq_sum (H : R → R) (c : ℕ → R[X]) (n : ℕ) (x : R) :
    recursiveCommitmentChain H c n x =
      ∑ k ∈ Finset.range n, (c (k + 1)).eval (H ((c k).eval x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [recursiveCommitmentChain_succ, ih, Finset.sum_range_succ, add_comm]

/-- Amortized aggregation across $n$ recursion levels preserves the sum of step relations. -/
theorem sum_recursiveStepLinearComb_of_isRecursiveStepRelation {α : ℕ}
    (u v w : ℕ → Fin α → R) (r s t : ℕ → Fin α → R[X]) (g : R) (k : ℕ → ℕ) (n : ℕ)
    (hSteps : ∀ m < n, IsRecursiveStepRelation (u m) (v m) (w m) (r m) (s m) (t m) g (k m)) :
    ∑ m ∈ Finset.range n, recursiveStepLinearComb (u m) (v m) (w m) (r m) (s m) (t m) =
      C (∑ m ∈ Finset.range n, g ^ k m) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact hSteps m (Finset.mem_range.mp hm)

end RecursiveProtocol

/-- Complete 4-clause recursive relation $R$ (`main.tex:271-276`): bundles the tuple
$(f_0, (p_1)_0, (p_2)_0, k, u, v, w, r, s, t)$ with (1) $k \in [1, \alpha]$,
(2) `IsRecursiveStepRelation u v w r s t g k`, (3) $G_t = \sum_{i=0}^n H(\mathrm{Agg}_i)$, and
(4) $C_t(x) = \sum_{k=0}^{n-1} c_{k+1}(H(c_k(x)))$. Note that `f₀`, `p₁₀`, and `p₂₀` record
the initial instance polynomials carried in the tuple of `main.tex:272`, which are not further
constrained by the four clauses of $R$ as stated in Section 4.2. -/
structure LumenRecursiveRelation (R Agg : Type*) [CommRing R] (α n : ℕ) where
  /-- Base group element $g$. -/
  g : R
  /-- Recursion exponent $k \in [1, \alpha]$. -/
  k : ℕ
  /-- Initial witness polynomial $f_0(x)$. -/
  f₀ : R[X]
  /-- Initial masking polynomial $(p_1)_0(x)$. -/
  p₁₀ : R[X]
  /-- Initial witness polynomial $(p_2)_0(x)$. -/
  p₂₀ : R[X]
  /-- Public parameter generator vector $u$. -/
  u : Fin α → R
  /-- Public parameter integer vector $v$. -/
  v : Fin α → R
  /-- Hadamard product vector $w = u \odot v$. -/
  w : Fin α → R
  /-- Encoded polynomial vector $r$. -/
  r : Fin α → R[X]
  /-- Encoded polynomial vector $s$. -/
  s : Fin α → R[X]
  /-- Encoded polynomial vector $t$. -/
  t : Fin α → R[X]
  /-- Hash function $H$ aggregating group state elements. -/
  HGroup : Agg → R
  /-- Aggregation state sequence $\mathrm{Agg}_i$. -/
  aggStep : ℕ → Agg
  /-- Aggregated group state $G_t = \sum_{i=0}^n H(\mathrm{Agg}_i)$. -/
  G_t : R
  /-- Hash function $H$ evaluated on commitment polynomials. -/
  HPoly : R → R
  /-- Level-$k$ commitment polynomials $c_k(x)$. -/
  c : ℕ → R[X]
  /-- Recursive commitment chain $C_t(x)$. -/
  C_t : R → R
  /-- Exponent bounds $1 \le k \le \alpha$. -/
  hk_bounds : 1 ≤ k ∧ k ≤ α
  /-- Step linear combination identity $\sum u_i r_i + \sum v_i s_i + \sum w_i t_i = g^k$. -/
  hStep : IsRecursiveStepRelation u v w r s t g k
  /-- Group state aggregation equation $G_t = \sum_{i=0}^n H(\mathrm{Agg}_i)$. -/
  hGroupState : G_t = recursiveGroupState HGroup aggStep n
  /-- Commitment chain evaluation equation $C_t(x) = \sum_{k=0}^{n-1} c_{k+1}(H(c_k(x)))$. -/
  hCommitChain : ∀ x : R, C_t x = recursiveCommitmentChain HPoly c n x

/-- Non-vacuity witness for `LumenRecursiveRelation ℚ ℚ 2 2`. -/
theorem lumenRecursiveRelation_nonempty :
    ∃ rel : LumenRecursiveRelation ℚ ℚ 2 2,
      rel.g ≠ 0 ∧ rel.f₀ ≠ 0 ∧ rel.G_t ≠ 0 ∧ rel.C_t 1 ≠ 0 := by
  let HPoly : ℚ → ℚ := fun x ↦ x + 1
  let c : ℕ → ℚ[X] := fun _ ↦ X
  let rel : LumenRecursiveRelation ℚ ℚ 2 2 :=
    { g := 2
      k := 1
      f₀ := X
      p₁₀ := X + 1
      p₂₀ := 1
      u := ![1, 1]
      v := ![1, 1]
      w := encodingProduct ![1, 1] ![1, 1]
      r := ![1, 0]
      s := ![1, 0]
      t := ![0, 0]
      HGroup := id
      aggStep := fun i ↦ (i : ℚ) + 1
      G_t := 6
      HPoly := HPoly
      c := c
      C_t := recursiveCommitmentChain HPoly c 2
      hk_bounds := by decide
      hStep := by
        simp [IsRecursiveStepRelation, recursiveStepLinearComb, Fin.sum_univ_two, map_ofNat]
        norm_num
      hGroupState := by
        simp [recursiveGroupState, Finset.sum_range_succ]
        norm_num
      hCommitChain := fun _ ↦ rfl }
  refine ⟨rel, by norm_num [rel], X_ne_zero, by norm_num [rel], ?_⟩
  simp [rel, recursiveCommitmentChain, HPoly, c]

/-! ### Section 4.3: Witness-Extended Emulation (Theorem 4.1) -/

section WitnessExtendedEmulation

variable {F : Type*} [Field F]

/-- First rational expression for $t(x, y)$ in the proof of Witness-Extended Emulation
(Section 4.3, lines 292–293). -/
def emulationT1
    (v₁ v₂ v₃ v₄ v₈ v₉ v₁₀ v₁₁ v₁₂ v₁₃ z₁ z₂ z₃ z₄ z₆ y₀ y₁ x y : F) : F :=
  ((v₁ + z₁ * v₁₀ + z₁ ^ 2 * v₉ + z₁ ^ 3 * v₈ + z₁ ^ 4 * v₄ + z₁ ^ 5 * v₃) - v₁₁) /
      (z₆ - x) +
    z₄ * (((v₈ + z₂ * v₄) - v₃) / (z₄ - y)) +
    z₂ ^ 3 * ((v₁₂ - v₉) / (z₃ - x * y)) +
    z₂ ^ 3 * ((v₁₃ - v₂) / (z₃ - y₀)) +
    z₂ ^ 4 * ((v₁₃ - v₄) / (z₃ - y₁))

/-- Second rational expression for $t(x, y)$ after substituting $r_1, r_2, r_3, r_4, c'$
(Section 4.3, lines 298–299). -/
def emulationT2
    (r₁ r₂ r₃ r₄ cPrime : F → F)
    (v₁ v₃ v₄ v₇ v₈ v₁₀ v₁₂ z₁ z₂ z₃ y₀ y₁ x y : F) : F :=
  (r₁ x - (v₁₀ + z₂ * v₇ + z₂ ^ 2 * v₄ + z₂ ^ 3 * v₁)) / (x - y⁻¹) +
    z₃ * ((r₂ x - (v₈ + z₁ * v₃)) / (x - y)) +
    z₃ ^ 2 * ((r₃ x - v₃) / (x - y ^ 2)) +
    z₃ ^ 3 * ((v₁₀ - cPrime x) / (x - y₀)) +
    z₃ ^ 4 * ((r₄ x - v₁₂) / (x - y₁))

/-- Extracted value $r_1(x)$ (Section 4.3, line 305). -/
@[expose]
def extractedR1 (v₁ v₃ v₄ v₈ v₉ v₁₀ z₁ : F) : F :=
  v₁ + z₁ * v₁₀ + z₁ ^ 2 * v₉ + z₁ ^ 3 * v₈ + z₁ ^ 4 * v₄ + z₁ ^ 5 * v₃

/-- Extracted value $r_2(y) = v_8 + z_2 v_4 + z_2^2 v_5$ (Section 4.3, line 306). -/
def extractedR2 (v₄ v₅ v₈ z₂ : F) : F :=
  v₈ + z₂ * v₄ + z₂ ^ 2 * v₅

/-- Extracted value $r_3(x y) = v_3 - v_{10} \cdot v_7$ (Section 4.3, line 306). -/
def extractedR3 (v₃ v₇ v₁₀ : F) : F :=
  v₃ - v₁₀ * v₇

/-- Extracted value $r_4(y) = \frac{v_5 \cdot v_8}{v_1} + v_9$ (Section 4.3, line 311). -/
def extractedR4AtY (v₁ v₅ v₈ v₉ : F) : F :=
  (v₅ * v₈) / v₁ + v₉

/-- Extracted value $r_4(y_0) = v_2 - v_4$ (Section 4.3, line 311). -/
def extractedR4AtY0 (v₂ v₄ : F) : F :=
  v₂ - v₄

/-- Extracted value $r_4(y_1) = (v_1 - v_7) v_2$ (Section 4.3, line 311). -/
def extractedR4AtY1 (v₁ v₂ v₇ : F) : F :=
  (v₁ - v₇) * v₂

/-- Substituting $r_1(x) = \mathrm{extractedR1}$ into the first numerator of `emulationT1`. -/
theorem emulationT1_first_numerator_eq_extractedR1
    (v₁ v₃ v₄ v₈ v₉ v₁₀ v₁₁ z₁ : F) :
    (v₁ + z₁ * v₁₀ + z₁ ^ 2 * v₉ + z₁ ^ 3 * v₈ + z₁ ^ 4 * v₄ + z₁ ^ 5 * v₃) - v₁₁ =
      extractedR1 v₁ v₃ v₄ v₈ v₉ v₁₀ z₁ - v₁₁ :=
  rfl

/-- Consistency condition between $r_4(y) = \frac{v_5 \cdot v_8}{v_1} + v_9$ (line 311) and
$r_4(y) = v_5$ (line 320). -/
theorem extractedR4AtY_eq_v5_iff {v₁ v₅ v₈ v₉ : F} (hv₁ : v₁ ≠ 0) :
    extractedR4AtY v₁ v₅ v₈ v₉ = v₅ ↔ v₅ * (v₁ - v₈) = v₁ * v₉ := by
  rw [extractedR4AtY, div_add' _ _ _ hv₁, div_eq_iff hv₁]
  constructor <;> intro h
  · linear_combination -h
  · linear_combination -h

/-- The polynomial $t'(x, y)$ in the final step of Witness-Extended Emulation (line 331). -/
def emulationTPrime (α : ℕ) (r₁ r₂ r₃ r₄ : F → F) (x y : F) : F :=
  (r₃ x - r₁ x) * x ^ (2 * α) * r₁ (x * y) +
    r₂ y * (∑ i ∈ Finset.Icc 1 α, (x ^ i - (x ^ i)⁻¹)) * y ^ α -
    r₄ (x * y)

/-- Evaluating $t'(x y, 1)$ (line 334) yields a function depending solely on $x \cdot y$. -/
theorem emulationTPrime_mul_one_eq_of_mul_eq (α : ℕ) (r₁ r₂ r₃ r₄ : F → F)
    {x₁ y₁ x₂ y₂ : F} (hmul : x₁ * y₁ = x₂ * y₂) :
    emulationTPrime α r₁ r₂ r₃ r₄ (x₁ * y₁) 1 =
      emulationTPrime α r₁ r₂ r₃ r₄ (x₂ * y₂) 1 := by
  rw [hmul]

/-- **Counterexample to Unconditional $t(x, y) = t'(xy, 1)$** (lines 292–293 and 334). -/
theorem emulationT1_ne_emulationTPrime_counterexample :
    emulationT1 (1 : ℚ) 0 0 0 0 0 0 0 0 0 0 0 1 1 3 0 0 1 2 ≠
      emulationT1 (1 : ℚ) 0 0 0 0 0 0 0 0 0 0 0 1 1 3 0 0 2 1 := by
  norm_num [emulationT1]

/-- Extracted commitment polynomial $\mathrm{Commit}(v, z, r_1(x), r_2(x), r_3(x))$
(lines 316–327). -/
noncomputable def emulationCommit (v z : F) (r₁ r₂ r₃ : F[X]) : F[X] :=
  C v * r₁ + C z * r₂ + r₃

end WitnessExtendedEmulation

section Theorem41Disproof

local instance instFactPrimeFiveWEE : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Refutation of Theorem 4.1 (`Witness-Extended Emulation`, `main.tex:285-335`)**:
under all standing `LumenPCSSetup` and `LumenPCSWitness` hypotheses over `ZMod 5` (`g = 2`,
`α = 4`, `d = 2`, `v = ![1, 1, 1, 1]`, `p₂ = 1`, `p₁ = X`), two distinct valid witnesses
`w₀.f = 0` and `w₁.f = X` (`w₀.f ≠ w₁.f`, `w₀.f.eval 1 ≠ w₁.f.eval 1`) yield the exact same
commitment `(c, q)`, satisfy identical `IsCommittedPoly` predicates, and yield identical
verifier-accepted `VerifyEval` transcripts across all challenges `b : Fin 2`, so no extractor can
recover the committed polynomial. -/
theorem theorem4_1_not_witnessExtendedEmulation :
    ∃ (setup : LumenPCSSetup (ZMod 5) 4)
      (w₀ w₁ : LumenPCSWitness (ZMod 5) setup.d)
      (τ : Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5),
      let u := generatorPowers setup.g 4
      w₀.f ≠ w₁.f ∧ w₀.f.eval 1 ≠ w₁.f.eval 1 ∧
        lumenCommitC setup 1 w₀ = lumenCommitC setup 1 w₁ ∧
        lumenCommitQ setup w₀ = lumenCommitQ setup w₁ ∧
        (∀ ε q c, IsCommittedPoly u w₀.f w₀.p₁ ε q c ↔ IsCommittedPoly u w₁.f w₁.p₁ ε q c) ∧
        (∀ b : Fin 2,
          (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
            (lumenCommitC setup 1 w₀, lumenCommitQ setup w₀) 1 0 b (τ b) = true) ∧
        (∀ b : Fin 2,
          (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
            (lumenCommitC setup 1 w₁, lumenCommitQ setup w₁) 1 0 b (τ b) = true) ∧
        ¬ ∃ ext : (RatFunc (ZMod 5) × (ZMod 5)[X]) →
            (Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5) → (ZMod 5)[X],
          (∀ w : LumenPCSWitness (ZMod 5) setup.d,
            (∀ b : Fin 2,
              (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
                (lumenCommitC setup 1 w, lumenCommitQ setup w) 1 0 b (τ b) = true) →
            ext (lumenCommitC setup 1 w, lumenCommitQ setup w) τ = w.f) := by
  let setup : LumenPCSSetup (ZMod 5) 4 :=
    { g := 2, v := ![1, 1, 1, 1], d := 2, hd := by decide, p₂ := 1, hp₂ := by simp }
  let w₀ : LumenPCSWitness (ZMod 5) setup.d :=
    { f := 0, hf := by simp [setup], p₁ := X, hp₁_monic := monic_X,
      hp₁_deg := by dsimp only [setup]; compute_degree!, gExp := 1 }
  let w₁ : LumenPCSWitness (ZMod 5) setup.d :=
    { f := X, hf := by dsimp only [setup]; compute_degree!, p₁ := X, hp₁_monic := monic_X,
      hp₁_deg := by dsimp only [setup]; compute_degree!, gExp := 1 }
  let u := generatorPowers setup.g 4
  let τ : Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5 :=
    fun b ↦ (challengeMod b.val setup.d, 0, 0, 0)
  have hsum : ∑ i : Fin 4, generatorPowers setup.g 4 i = 0 := by decide
  have hwf : w₀.f ≠ w₁.f := by
    intro h
    have he := congrArg (fun p : (ZMod 5)[X] ↦ p.eval 1) h
    simp [w₀, w₁] at he
  have heval : w₀.f.eval 1 ≠ w₁.f.eval 1 := by simp [w₀, w₁]
  have hc : lumenCommitC setup 1 w₀ = lumenCommitC setup 1 w₁ := by
    simp only [lumenCommitC, lumenCommitQ, commitNumeratorPoly, hsum, map_zero, zero_mul,
      zero_add, w₀, w₁]
  have hq : lumenCommitQ setup w₀ = lumenCommitQ setup w₁ := rfl
  have hAcc₀ : ∀ b : Fin 2,
      (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
        (lumenCommitC setup 1 w₀, lumenCommitQ setup w₀) 1 0 b (τ b) = true := by
    intro b
    simp [lumenPCSRepaired, lumenVerifyEval, τ]
  have hAcc₁ : ∀ b : Fin 2,
      (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
        (lumenCommitC setup 1 w₁, lumenCommitQ setup w₁) 1 0 b (τ b) = true := by
    intro b
    simp [lumenPCSRepaired, lumenVerifyEval, τ]
  refine ⟨setup, w₀, w₁, τ, hwf, heval, hc, hq, fun ε q c ↦ ?_, hAcc₀, hAcc₁, ?_⟩
  · simp only [IsCommittedPoly, commitNumeratorPoly]
    change C ε * q * c = C (∑ i : Fin 4, generatorPowers setup.g 4 i) * w₀.f + w₀.p₁ ↔
      C ε * q * c = C (∑ i : Fin 4, generatorPowers setup.g 4 i) * w₁.f + w₁.p₁
    rw [hsum]
    simp only [map_zero, zero_mul, zero_add, w₀, w₁]
  · rintro ⟨ext, hext⟩
    have e₀ := hext w₀ hAcc₀
    have e₁ := hext w₁ hAcc₁
    rw [hc, hq] at e₀
    exact hwf (e₀.symm.trans e₁)

end Theorem41Disproof

end Papers.arxiv_2312_14159
