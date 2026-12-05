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

public import Mathlib.Algebra.Polynomial.Div

/-!
# Shared Definitions for LUMEN (`arXiv:2312.14159v1`)

Cryptographic primitive interfaces from Section 2 (`\label{2}`, lines 128–147) and Section 4.1
LUMEN PCS modulus, setup parameters, and witness types (`\label{4}`, lines 204–221):
`CommitmentScheme`, `PolynomialCommitmentScheme`, `InteractiveOracleProof`,
`cyclotomicModulus`, `PolyModEq`, `LumenPCSSetup`, and `LumenPCSWitness`.
-/

public section

namespace Papers.arxiv_2312_14159

open Polynomial

/-- A commitment scheme $\Gamma = (\mathbf{Setup}, \mathbf{Commit}, \mathbf{Open})$ over
`SecParam`, `PP`, `Message`, `Commitment`, and `Opening` (Section 2, lines 128–135). -/
@[ext]
structure CommitmentScheme (SecParam PP Message Commitment Opening : Type*) where
  /-- Parameter generation $\mathbf{Setup}(1^\gamma) \to \mathrm{pp}$. -/
  setup : SecParam → PP
  /-- Commitment generation $\mathbf{Commit}(\mathrm{pp}; x, r) \to C$. -/
  commit : PP → Message → Opening → Commitment
  /-- Opening verification $\mathbf{Open}(\mathrm{pp}, C, x, r) \to b \in \{0, 1\}$. -/
  openCommit : PP → Commitment → Message → Opening → Bool

namespace CommitmentScheme

variable {SecParam PP Message Commitment Opening : Type*}

/-- Completeness of a commitment scheme: every honest commitment opens to `true`. -/
@[expose]
def IsCorrect (Γ : CommitmentScheme SecParam PP Message Commitment Opening) : Prop :=
  ∀ (γ : SecParam) (x : Message) (r : Opening),
    Γ.openCommit (Γ.setup γ) (Γ.commit (Γ.setup γ) x r) x r = true

@[simp]
theorem isCorrect_iff (Γ : CommitmentScheme SecParam PP Message Commitment Opening) :
    Γ.IsCorrect ↔
      ∀ (γ : SecParam) (x : Message) (r : Opening),
        Γ.openCommit (Γ.setup γ) (Γ.commit (Γ.setup γ) x r) x r = true :=
  Iff.rfl

/-- Binding property: no commitment can be validly opened to two distinct messages. -/
@[expose]
def IsBinding (Γ : CommitmentScheme SecParam PP Message Commitment Opening) : Prop :=
  ∀ (pp : PP) (c : Commitment) (x₁ x₂ : Message) (r₁ r₂ : Opening),
    Γ.openCommit pp c x₁ r₁ = true → Γ.openCommit pp c x₂ r₂ = true → x₁ = x₂

@[simp]
theorem isBinding_iff (Γ : CommitmentScheme SecParam PP Message Commitment Opening) :
    Γ.IsBinding ↔
      ∀ (pp : PP) (c : Commitment) (x₁ x₂ : Message) (r₁ r₂ : Opening),
        Γ.openCommit pp c x₁ r₁ = true → Γ.openCommit pp c x₂ r₂ = true → x₁ = x₂ :=
  Iff.rfl

end CommitmentScheme

/-- A polynomial commitment scheme (PCS) $(\mathbf{Setup}, \mathbf{Commit}, \mathbf{Open},
\mathbf{Eval})$ over `R[X]` (Section 2, lines 139–141). -/
@[ext]
structure PolynomialCommitmentScheme
    (SecParam PP R Commitment Opening Challenge EvalProof : Type*) [CommSemiring R] extends
    CommitmentScheme SecParam PP R[X] Commitment Opening where
  /-- Public-coin evaluation prover generating a proof for the claim $f(z) = y$. -/
  evalProver : PP → R[X] → Opening → R → Challenge → EvalProof
  /-- Public-coin evaluation verifier checking that commitment $C$ opens to $f(z) = y$. -/
  evalVerifier : PP → Commitment → R → R → Challenge → EvalProof → Bool

namespace PolynomialCommitmentScheme

variable {SecParam PP R Commitment Opening Challenge EvalProof : Type*} [CommSemiring R]

/-- Evaluation completeness: for all $f, z, r, \alpha$, the verifier accepts $y = f(z)$. -/
@[expose]
def IsEvalComplete
    (P : PolynomialCommitmentScheme SecParam PP R Commitment Opening Challenge EvalProof) :
    Prop :=
  ∀ (γ : SecParam) (f : R[X]) (r : Opening) (z : R) (α : Challenge),
    let pp := P.setup γ
    P.evalVerifier pp (P.commit pp f r) z (f.eval z) α (P.evalProver pp f r z α) = true

@[simp]
theorem isEvalComplete_iff
    (P : PolynomialCommitmentScheme SecParam PP R Commitment Opening Challenge EvalProof) :
    P.IsEvalComplete ↔
      ∀ (γ : SecParam) (f : R[X]) (r : Opening) (z : R) (α : Challenge),
        let pp := P.setup γ
        P.evalVerifier pp (P.commit pp f r) z (f.eval z) α (P.evalProver pp f r z α) = true :=
  Iff.rfl

/-- Evaluation soundness: accepted evaluation at $(z, y)$ implies $y = f(z)$. -/
@[expose]
def IsEvalSound
    (P : PolynomialCommitmentScheme SecParam PP R Commitment Opening Challenge EvalProof) :
    Prop :=
  ∀ (pp : PP) (f : R[X]) (r : Opening) (z y : R) (α : Challenge) (π : EvalProof),
    P.evalVerifier pp (P.commit pp f r) z y α π = true → y = f.eval z

@[simp]
theorem isEvalSound_iff
    (P : PolynomialCommitmentScheme SecParam PP R Commitment Opening Challenge EvalProof) :
    P.IsEvalSound ↔
      ∀ (pp : PP) (f : R[X]) (r : Opening) (z y : R) (α : Challenge) (π : EvalProof),
        P.evalVerifier pp (P.commit pp f r) z y α π = true → y = f.eval z :=
  Iff.rfl

/-- Validity of a PCS: correct, binding, eval-complete, and eval-sound (Section 2, line 140). -/
@[expose]
def IsValid
    (P : PolynomialCommitmentScheme SecParam PP R Commitment Opening Challenge EvalProof) :
    Prop :=
  P.IsCorrect ∧ P.IsBinding ∧ P.IsEvalComplete ∧ P.IsEvalSound

@[simp]
theorem isValid_iff
    (P : PolynomialCommitmentScheme SecParam PP R Commitment Opening Challenge EvalProof) :
    P.IsValid ↔ P.IsCorrect ∧ P.IsBinding ∧ P.IsEvalComplete ∧ P.IsEvalSound :=
  Iff.rfl

end PolynomialCommitmentScheme

/-- An Interactive Oracle Proof (IOP) for a relation $\mathcal{R} \subseteq Y \times X$
(Section 2, lines 145–147). -/
@[ext]
structure InteractiveOracleProof
    (PublicInput PrivateInput Challenge Transcript : Type*) where
  /-- The underlying NP relation $\mathcal{R}(y, x)$. -/
  relation : PublicInput → PrivateInput → Prop
  /-- Prover algorithm $\mathcal{P}(y, x, c) \to \tau$. -/
  prover : PublicInput → PrivateInput → Challenge → Transcript
  /-- Verifier decision algorithm $\mathcal{V}(y, c, \tau) \to \{0, 1\}$. -/
  verifier : PublicInput → Challenge → Transcript → Bool

namespace InteractiveOracleProof

variable {PublicInput PrivateInput Challenge Transcript : Type*}

/-- Completeness of an IOP: verifier accepts honest transcript when $(y, x) \in \mathcal{R}$. -/
@[expose]
def IsComplete (I : InteractiveOracleProof PublicInput PrivateInput Challenge Transcript) :
    Prop :=
  ∀ (y : PublicInput) (x : PrivateInput) (c : Challenge),
    I.relation y x → I.verifier y c (I.prover y x c) = true

@[simp]
theorem isComplete_iff (I : InteractiveOracleProof PublicInput PrivateInput Challenge Transcript) :
    I.IsComplete ↔
      ∀ (y : PublicInput) (x : PrivateInput) (c : Challenge),
        I.relation y x → I.verifier y c (I.prover y x c) = true :=
  Iff.rfl

/-- Knowledge soundness: accepted transcripts yield a witness $E(y, \tau)$ in $\mathcal{R}$. -/
@[expose]
def HasExtractor (I : InteractiveOracleProof PublicInput PrivateInput Challenge Transcript)
    (extractor : PublicInput → (Challenge → Transcript) → PrivateInput) : Prop :=
  ∀ (y : PublicInput) (τ : Challenge → Transcript),
    (∀ c : Challenge, I.verifier y c (τ c) = true) → I.relation y (extractor y τ)

@[simp]
theorem hasExtractor_iff (I : InteractiveOracleProof PublicInput PrivateInput Challenge Transcript)
    (extractor : PublicInput → (Challenge → Transcript) → PrivateInput) :
    I.HasExtractor extractor ↔
      ∀ (y : PublicInput) (τ : Challenge → Transcript),
        (∀ c : Challenge, I.verifier y c (τ c) = true) → I.relation y (extractor y τ) :=
  Iff.rfl

end InteractiveOracleProof

section CyclotomicModulus

variable {R : Type*} [CommRing R]

/-- The cyclotomic modulus polynomial $X^d - 1 \in R[X]$ (Section 4.1, lines 207 and 221). -/
@[expose]
noncomputable def cyclotomicModulus (d : ℕ) : R[X] :=
  X ^ d - 1

theorem cyclotomicModulus_def (d : ℕ) : cyclotomicModulus (R := R) d = X ^ d - 1 :=
  rfl

@[simp]
theorem eval_cyclotomicModulus (d : ℕ) (x : R) : (cyclotomicModulus d).eval x = x ^ d - 1 := by
  simp [cyclotomicModulus]

/-- Polynomial congruence modulo $X^d - 1$: $a(X) \equiv b(X) \pmod{X^d - 1}$. -/
@[expose]
def PolyModEq (d : ℕ) (a b : R[X]) : Prop :=
  cyclotomicModulus d ∣ a - b

@[simp]
theorem polyModEq_iff (d : ℕ) (a b : R[X]) :
    PolyModEq d a b ↔ cyclotomicModulus d ∣ a - b :=
  Iff.rfl

end CyclotomicModulus

/-- Public parameters $(g, v, d, p_2)$ from Section 4.1 Setup (`main.tex:204-210`). -/
@[ext]
structure LumenPCSSetup (F : Type*) [CommRing F] (α : ℕ) where
  /-- Generator element $g$. -/
  g : F
  /-- Integer vector $v \in \mathbb{Z}^\alpha$. -/
  v : Fin α → ℤ
  /-- Modulus degree $d > 0$. -/
  d : ℕ
  /-- Positivity of the modulus degree $d$. -/
  hd : 0 < d
  /-- Witness polynomial $p_2(x)$ of degree $< d$. -/
  p₂ : F[X]
  /-- Degree bound $\deg(p_2) < d$. -/
  hp₂ : p₂.natDegree < d

/-- Secret polynomials $(f, p_1, g)$ from Section 4.1 Setup (`main.tex:204-210`). -/
@[ext]
structure LumenPCSWitness (F : Type*) [CommRing F] (d : ℕ) where
  /-- Secret polynomial $f(x)$ of degree $< d$. -/
  f : F[X]
  /-- Degree bound $\deg(f) < d$. -/
  hf : f.natDegree < d
  /-- Monic masking polynomial $p_1(x)$ of degree $< d$. -/
  p₁ : F[X]
  /-- Monicity of $p_1(x)$. -/
  hp₁_monic : p₁.Monic
  /-- Degree bound $\deg(p_1) < d$. -/
  hp₁_deg : p₁.natDegree < d
  /-- Exponent $g$ in $q(x) = \sum_i v_i p_1(x) + p_2(x)^g$. -/
  gExp : ℕ

end Papers.arxiv_2312_14159
