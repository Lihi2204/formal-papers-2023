module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Mishra, Kanaka Raju Pandiri, Anupama
   Arjun Pandit, Lucy Sharma, "Non Deterministic Pseudorandom Generator for Quantum Key
   Distribution", arXiv:2311.03024, https://arxiv.org/abs/2311.03024. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# The LWE-Hiding Problem and Reduction to Decision-LWE (`arXiv:2311.03024`, Section 3.1–3.2)

This module formalizes Section 3.1 (*LWE-Hiding Problem* and *LWE-Hiding Problem Security*,
`main.tex:149-186`) and Section 3.2 (*Hiding Seed With Learning With Errors*,
`main.tex:188-197`, Algorithm 3) of `arXiv:2311.03024`:

* **LWE-Hiding Construction (Definition 3, Eq. (2), Algorithm 3, `main.tex:152-195`)**:
  Given `A ∈ R^{m × n}`, secret `s ∈ R^n`, error `e ∈ R^m`, binary seed `r ∈ {0, 1}^m`, and
  half-modulus scalar `half` (specifically `⌊q / 2⌋ mod q` in `ZMod q`), the LWE-Hiding output
  is `b = A *ᵥ s + e + r · half`.
* **Exact Finite-Instance Reduction (`lweHidingAdvantage_eq_lweAdvantage`)**: Over any finite
  commutative ring `R`, any secret distribution, any error distribution, and any seed sampler,
  the Decision-LWE-Hiding advantage of any distinguisher `D` equals the Decision-LWE advantage
  of the shifted distinguisher `(A, b) ↦ D(A, b + r · half)` with zero advantage loss. We also
  prove the exact specialization for Module-LWE (`moduleLWEHidingAdvantage_eq_moduleLWEAdvantage`)
  over `ℤ_q[X]/(X^d + 1)`.
* **Main Theorem (`decisionLWEHiding_of_decisionLWE`, generalizing Theorem 1 at
  `main.tex:165-168`)**: For any prime modulus family `q` computable in polynomial time, any
  secret distribution `secretLaw`, any integer error distribution `χ`, and any PPT-sampleable
  seed distribution (including uniform binary seeds and fixed polytime seeds), Decision-LWE
  implies uniform strict PPT Decision-LWE-Hiding on `Cslib.Crypto.PrimeLWE` encodings (without
  requiring `B`-boundedness or `q > B · n^{ω(1)}`, hence strictly generalizing Theorem 1). We
  also derive the uniform-secret corollary directly from `Cslib.Crypto.PrimeLWE.DecisionLWE`,
  the two-way equivalence for fixed seeds, and computational indistinguishability between
  LWE-Hiding and LWE samples via the uniform hybrid (`lweHiding_indistinguishable_from_lwe`).
* **Formalization Note 2 (`main.tex:174-185`)**: The proof in `main.tex:174-185` defines
  Algorithms 1 and 2 as returning `(A, s, B)` (exposing the secret `s`) and claims that
  `r · (q / 2)` is negligible. We prove (`exposedSecret_advantage_ge`,
  `exposedSecret_not_negligible`, `exposedSecret_concrete_advantage_one`) that when `s` is
  exposed and `r ≠ 0`, under the theorem's own `B`-bounded and `q > B · n^{ω(1)}` hypotheses,
  a simple linear-algebraic distinguisher separates Algorithm 1 from Algorithm 2 with advantage
  at least `1 - 2 · Pr[|e| > B]` (and exactly `1` at `q = 8380417`, `B = 1`). Our proof of
  Theorem 1 instead uses translational invariance of the uniform distribution on `(A, b)` without
  exposing `s`.

## Main definitions

* `Papers.arxiv_2311_03024.halfMod`, `seedShiftVec`, `lweHidingFunc`, `lweHidingPublicMatrix`
* `Papers.arxiv_2311_03024.lweHidingRealGame`, `lweHidingAdvantage`, `shiftDistinguisher`
* `Papers.arxiv_2311_03024.tailExceedProb`, `IsBBounded`, `SuperpolyModulusRatio`
* `Papers.arxiv_2311_03024.DecisionLWEWithSecret`, `DecisionLWEHiding`, `shiftWordBySeed`
* `Papers.arxiv_2311_03024.alg1ExposedGame`, `alg2ExposedGame`, `exposedSecretTest`

## Main results

* `Papers.arxiv_2311_03024.lweHidingAdvantage_eq_lweAdvantage`
* `Papers.arxiv_2311_03024.moduleLWEHidingAdvantage_eq_moduleLWEAdvantage`
* `Papers.arxiv_2311_03024.decisionLWEHiding_of_decisionLWE`
* `Papers.arxiv_2311_03024.decisionLWEHiding_uniformSeed_of_decisionLWE`
* `Papers.arxiv_2311_03024.decisionLWEHiding_of_primeLWE_ensembles`
* `Papers.arxiv_2311_03024.decisionLWE_iff_decisionLWEHiding_fixedSeed`
* `Papers.arxiv_2311_03024.lweHiding_indistinguishable_from_lwe`
* `Papers.arxiv_2311_03024.exposedSecret_advantage_ge`, `exposedSecret_not_negligible`,
  `exposedSecret_concrete_advantage_one`
* `Papers.arxiv_2311_03024.exists_bBounded_superpoly_prime_family`
-/

public section

namespace Papers.arxiv_2311_03024

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped Matrix NNReal ENNReal

/-! ### Core LWE-Hiding Definitions (`main.tex:152-195`) -/

/-- The integer half-modulus `⌊q / 2⌋` embedded into `ZMod q` (`q / 2` in `main.tex:181, 192`). -/
@[expose]
public def halfMod (q : ℕ) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q)

/-- Embed a binary seed vector `r : Fin m → Bool` as `r · half` over a ring `R`
(`r · (q / 2)` in `main.tex:181, 192`). -/
@[expose]
public def seedShiftVec {m : ℕ} {R : Type*} [Zero R] (half : R) (r : Fin m → Bool) : Fin m → R :=
  fun i ↦ if r i then half else 0

/-- Algorithm 3 / Equation (2) (`main.tex:181, 194-195`): the LWE-Hiding function
`b = A *ᵥ s + e + r · half`. -/
@[expose]
public def lweHidingFunc {n m : ℕ} {R : Type*} [CommRing R] (half : R)
    (A : Matrix (Fin m) (Fin n) R) (s : Fin n → R) (e : Fin m → R) (r : Fin m → Bool) :
    Fin m → R :=
  A *ᵥ s + e + seedShiftVec half r

/-- Augmented public matrix `[A *ᵥ s + e + r · half | A]` of an LWE-Hiding sample. -/
@[expose]
public def lweHidingPublicMatrix {n m : ℕ} {R : Type} [CommRing R] (half : R)
    (A : Matrix (Fin m) (Fin n) R) (s : Fin n → R) (e : Fin m → R) (r : Fin m → Bool) :
    Matrix (Fin m) (Fin (n + 1)) R :=
  LWE.publicMatrix A s (e + seedShiftVec half r)

/-- Shift column `0` of an augmented matrix `[b | A]` by `v`, yielding `[b + v | A]`. -/
@[expose]
public def shiftFirstCol {n m : ℕ} {R : Type*} [Add R] (v : Fin m → R)
    (M : Matrix (Fin m) (Fin (n + 1)) R) : Matrix (Fin m) (Fin (n + 1)) R :=
  fun i ↦ Fin.cons (M i 0 + v i) (fun j ↦ M i j.succ)

/-- Shifting column `0` of an LWE public matrix `[A *ᵥ s + e | A]` by `r · half` produces
the exact LWE-Hiding public matrix `[A *ᵥ s + e + r · half | A]`. -/
public theorem shiftFirstCol_publicMatrix {n m : ℕ} {R : Type} [CommRing R] (half : R)
    (A : Matrix (Fin m) (Fin n) R) (s : Fin n → R) (e : Fin m → R) (r : Fin m → Bool) :
    shiftFirstCol (seedShiftVec half r) (LWE.publicMatrix A s e) =
      lweHidingPublicMatrix half A s e r := by
  funext i j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp only [shiftFirstCol, lweHidingPublicMatrix, LWE.publicMatrix, Fin.cons_zero, Pi.add_apply,
      add_assoc]
  · simp only [shiftFirstCol, lweHidingPublicMatrix, LWE.publicMatrix, Fin.cons_succ]

/-- Adding a fixed vector `v` to column `0` is a bijection on `m × (n + 1)` matrices over a ring. -/
@[expose, simps]
public def shiftFirstColEquiv {n m : ℕ} {R : Type*} [AddCommGroup R] (v : Fin m → R) :
    Matrix (Fin m) (Fin (n + 1)) R ≃ Matrix (Fin m) (Fin (n + 1)) R where
  toFun := shiftFirstCol v
  invFun := shiftFirstCol (-v)
  left_inv M := by
    funext i j
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [shiftFirstCol]
  right_inv M := by
    funext i j
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [shiftFirstCol]

/-- Shifting column `0` of a uniform matrix by any fixed vector preserves uniformity. -/
public theorem uniform_map_shiftFirstCol {n m : ℕ} {R : Type*} [AddCommGroup R] [Fintype R]
    (v : Fin m → R) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) R)).map (shiftFirstCol v) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) R) :=
  PMF.uniformOfFintype_map_equiv (shiftFirstColEquiv v)

/-! ### Finite-Instance Exact Reductions (Arbitrary Finite Commutative Ring & Module-LWE) -/

section FiniteReduction

variable {R : Type} [CommRing R] [Fintype R] {n m : ℕ}

/-- Real Decision-LWE-Hiding game over a finite commutative ring `R` for arbitrary secret law,
error law, seed law, and shift scalar `half`. -/
public noncomputable def lweHidingRealGame (secretLaw : PMF (Fin n → R))
    (errorLaw : PMF (Fin m → R)) (seedLaw : PMF (Fin m → Bool)) (half : R)
    (D : Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool) : Game := do
  let s ← secretLaw
  let e ← errorLaw
  let r ← seedLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)
  ProbComp.eval (D A (lweHidingFunc half A s e r))

/-- Decision-LWE-Hiding distinguishing advantage against the uniform game `LWE.randomGame`. -/
public noncomputable def lweHidingAdvantage (secretLaw : PMF (Fin n → R))
    (errorLaw : PMF (Fin m → R)) (seedLaw : PMF (Fin m → Bool)) (half : R)
    (D : Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage (lweHidingRealGame secretLaw errorLaw seedLaw half D) (LWE.randomGame D)

/-- Reduction distinguisher: given an LWE challenge `(A, b)`, sample `r ← seedSampler` and run
`D` on `(A, b + r · half)`. -/
public def shiftDistinguisher (seedSampler : ProbComp (Fin m → Bool)) (half : R)
    (D : Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool) :
    Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool :=
  fun A b ↦ do
    let r ← seedSampler
    D A (b + seedShiftVec half r)

/-- Inverse reduction distinguisher for a fixed seed `r`: subtract `r · half` from `b`. -/
public def unshiftDistinguisher (r : Fin m → Bool) (half : R)
    (D : Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool) :
    Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool :=
  fun A b ↦ D A (b - seedShiftVec half r)

/-- **Exact Finite-Instance Reduction (Theorem 1, finite form)**: For any finite commutative ring
`R`, any secret law, any error law, any seed sampler, and any distinguisher `D`, the
Decision-LWE-Hiding advantage of `D` equals the Decision-LWE advantage of `shiftDistinguisher`
with zero advantage loss. -/
public theorem lweHidingAdvantage_eq_lweAdvantage (secretLaw : PMF (Fin n → R))
    (errorLaw : PMF (Fin m → R)) (seedSampler : ProbComp (Fin m → Bool)) (half : R)
    (D : Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool) :
    lweHidingAdvantage secretLaw errorLaw (ProbComp.eval seedSampler) half D =
      LWE.advantage secretLaw errorLaw (shiftDistinguisher seedSampler half D) := by
  have hreal :
      LWE.realGame secretLaw errorLaw (shiftDistinguisher seedSampler half D) =
        lweHidingRealGame secretLaw errorLaw (ProbComp.eval seedSampler) half D := by
    simp only [LWE.realGame, LWE.eval_realExperiment, lweHidingRealGame, shiftDistinguisher,
      lweHidingFunc, ProbComp.eval_bind, PMF.monad_bind_eq_bind]
    refine congrArg (PMF.bind secretLaw) (funext fun s ↦ ?_)
    refine congrArg (PMF.bind errorLaw) (funext fun e ↦ ?_)
    exact PMF.bind_comm _ _ _
  have hrand :
      LWE.randomGame (shiftDistinguisher seedSampler half D) = LWE.randomGame D := by
    simp only [LWE.randomGame, LWE.eval_randomExperiment, shiftDistinguisher, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
    rw [PMF.bind_comm]
    refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval seedSampler) _)
    refine congrArg (PMF.bind (ProbComp.eval seedSampler)) (funext fun r ↦ ?_)
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addRight (seedShiftVec half r))
      fun b ↦ ProbComp.eval (D A b)
  rw [lweHidingAdvantage, LWE.advantage, hreal, hrand]

/-- **Exact Converse Reduction for a Fixed Seed**: Subtracting `r · half` reduces Decision-LWE to
Decision-LWE-Hiding with exact equality of advantages. -/
public theorem lweAdvantage_eq_lweHidingAdvantage_fixedSeed (secretLaw : PMF (Fin n → R))
    (errorLaw : PMF (Fin m → R)) (r : Fin m → Bool) (half : R)
    (D : Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool) :
    LWE.advantage secretLaw errorLaw D =
      lweHidingAdvantage secretLaw errorLaw (PMF.pure r) half
        (unshiftDistinguisher r half D) := by
  have hreal :
      lweHidingRealGame secretLaw errorLaw (PMF.pure r) half (unshiftDistinguisher r half D) =
        LWE.realGame secretLaw errorLaw D := by
    simp only [lweHidingRealGame, LWE.realGame, LWE.eval_realExperiment, unshiftDistinguisher,
      lweHidingFunc, PMF.monad_bind_eq_bind, PMF.pure_bind, add_sub_cancel_right]
  have hrand :
      LWE.randomGame (unshiftDistinguisher r half D) = LWE.randomGame D := by
    simp only [LWE.randomGame, LWE.eval_randomExperiment, unshiftDistinguisher]
    refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
    exact PMF.uniformOfFintype_bind_equiv (Equiv.subRight (seedShiftVec half r))
      fun b ↦ ProbComp.eval (D A b)
  rw [lweHidingAdvantage, LWE.advantage, hreal, hrand]

end FiniteReduction

section ModuleLWEReduction

variable {m d deg q : ℕ} [NeZero q]

/-- Real Decision-Module-LWE-Hiding game over `ℤ_q[X]/(X^deg + 1)` (`main.tex:212, 226, 330`),
adding a seed-dependent shift polynomial vector `shift` to `ModuleLWE.sample A s e`. -/
public noncomputable def moduleLWEHidingRealGame
    (secretLaw : PMF (Fin d → Fin deg → ZMod q))
    (errorLaw : PMF (Fin m → Fin deg → ZMod q))
    (shiftLaw : PMF (Fin m → Fin deg → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin deg → ZMod q) →
      (Fin m → Fin deg → ZMod q) → ProbComp Bool) : Game := do
  let s ← secretLaw
  let e ← errorLaw
  let shift ← shiftLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin deg → ZMod q))
  ProbComp.eval (D A (ModuleLWE.sample A s e + shift))

/-- Decision-Module-LWE-Hiding distinguishing advantage over `ℤ_q[X]/(X^deg + 1)`. -/
public noncomputable def moduleLWEHidingAdvantage
    (secretLaw : PMF (Fin d → Fin deg → ZMod q))
    (errorLaw : PMF (Fin m → Fin deg → ZMod q))
    (shiftLaw : PMF (Fin m → Fin deg → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin deg → ZMod q) →
      (Fin m → Fin deg → ZMod q) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage (moduleLWEHidingRealGame secretLaw errorLaw shiftLaw D)
    (ModuleLWE.randomGame D)

/-- **Module-LWE-Hiding Exact Reduction (`main.tex:212, 226, 330`)**: Adding any independently
sampled polynomial seed shift preserves exact distinguishing advantage against `ModuleLWE`. -/
public theorem moduleLWEHidingAdvantage_eq_moduleLWEAdvantage
    (secretLaw : PMF (Fin d → Fin deg → ZMod q))
    (errorLaw : PMF (Fin m → Fin deg → ZMod q))
    (shiftSampler : ProbComp (Fin m → Fin deg → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin deg → ZMod q) →
      (Fin m → Fin deg → ZMod q) → ProbComp Bool) :
    moduleLWEHidingAdvantage secretLaw errorLaw (ProbComp.eval shiftSampler) D =
      ModuleLWE.advantage secretLaw errorLaw
        (fun A b ↦ do let shift ← shiftSampler; D A (b + shift)) := by
  have hreal :
      ModuleLWE.realGame secretLaw errorLaw
          (fun A b ↦ do let shift ← shiftSampler; D A (b + shift)) =
        moduleLWEHidingRealGame secretLaw errorLaw (ProbComp.eval shiftSampler) D := by
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, moduleLWEHidingRealGame,
      ProbComp.eval_bind, PMF.monad_bind_eq_bind]
    refine congrArg (PMF.bind secretLaw) (funext fun s ↦ ?_)
    refine congrArg (PMF.bind errorLaw) (funext fun e ↦ ?_)
    exact PMF.bind_comm _ _ _
  have hrand :
      ModuleLWE.randomGame (fun A b ↦ do let shift ← shiftSampler; D A (b + shift)) =
        ModuleLWE.randomGame D := by
    simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
    rw [PMF.bind_comm]
    refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval shiftSampler) _)
    refine congrArg (PMF.bind (ProbComp.eval shiftSampler)) (funext fun shift ↦ ?_)
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addRight shift)
      fun b ↦ ProbComp.eval (D A b)
  rw [moduleLWEHidingAdvantage, ModuleLWE.advantage, hreal, hrand]

end ModuleLWEReduction

/-! ### B-Bounded Distributions and Superpolynomial Modulus Ratio (`main.tex:163-167`) -/

/-- Tail probability `Pr_{x ← χ}[|x| > B]` for an integer distribution `χ : PMF ℤ`
(`main.tex:164`). -/
public noncomputable def tailExceedProb (B : ℕ) (χ : PMF ℤ) : ℝ≥0 :=
  (χ.toOuterMeasure {x : ℤ | B < x.natAbs}).toNNReal

/-- A family of integer distributions `χ` is `B`-bounded if `Pr_{x ← χ κ}[|x| > B κ]` is
negligible in `κ` (`main.tex:163-164`). -/
public def IsBBounded (B : ℕ → ℕ) (χ : ℕ → PMF ℤ) : Prop :=
  Negligible fun κ ↦ tailExceedProb (B κ) (χ κ)

/-- Superpolynomial modulus-to-bound ratio `q > B · n^{ω(1)}` (`main.tex:167`): for every
exponent `c : ℕ`, eventually `B κ * (n κ) ^ c < q κ`. -/
public def SuperpolyModulusRatio (n B q : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∀ᶠ κ in Filter.atTop, B κ * (n κ) ^ c < q κ

/-- Under `q > B · n^{ω(1)}` with `n κ ≥ 2` and `q κ ≥ 3` eventually, we have `4 * B κ + 2 < q κ`
eventually. -/
public theorem eventually_four_mul_add_two_lt_of_superpoly {n B q : ℕ → ℕ}
    (hsuper : SuperpolyModulusRatio n B q)
    (hn : ∀ᶠ κ in Filter.atTop, 2 ≤ n κ)
    (hq3 : ∀ᶠ κ in Filter.atTop, 3 ≤ q κ) :
    ∀ᶠ κ in Filter.atTop, 4 * B κ + 2 < q κ := by
  filter_upwards [hsuper 3, hn, hq3] with κ hq h2 h3
  have hcube : 8 ≤ (n κ) ^ 3 := by
    have : 2 ^ 3 ≤ (n κ) ^ 3 := Nat.pow_le_pow_left h2 3
    omega
  have hmul : 8 * B κ ≤ B κ * (n κ) ^ 3 := by
    rw [mul_comm 8]
    exact Nat.mul_le_mul_left (B κ) hcube
  by_cases hB0 : B κ = 0
  · omega
  · omega

/-! ### Asymptotic Uniform Strict PPT Reduction for Prime Modulus (Theorem 1, `main.tex:152-186`) -/

/-- Prime-modulus LWE real ensemble for an arbitrary secret distribution `secretLaw κ` and
integer error distribution `χ κ` (`main.tex:156, 167`). -/
public noncomputable def primeLWERealEnsembleWithSecret (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    (χ : ℕ → PMF ℤ) (κ : ℕ) : PMF (List Bool) := do
  let s ← secretLaw κ
  let A ← PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)))
  let e ← PMF.pi (fun _ : Fin (m κ) ↦ (χ κ).map (Int.cast : ℤ → ZMod (q κ)))
  return PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ) (LWE.publicMatrix A s e)

/-- Prime-modulus Decision-LWE assumption for an arbitrary secret distribution `secretLaw`
(`main.tex:167`). -/
public def DecisionLWEWithSecret (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))) (χ : ℕ → PMF ℤ) : Prop :=
  ComputationallyIndistinguishable
    (primeLWERealEnsembleWithSecret n m q secretLaw χ)
    (PrimeLWE.uniformEnsemble n m q)

/-- For a uniform secret, `primeLWERealEnsembleWithSecret` coincides identically with
`Cslib.Crypto.PrimeLWE.realEnsemble`. -/
public theorem primeLWERealEnsembleWithSecret_uniform_eq (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (χ : ℕ → PMF ℤ) :
    primeLWERealEnsembleWithSecret n m q (fun _ ↦ PMF.uniformOfFintype _) χ =
      PrimeLWE.realEnsemble n m q (fun κ ↦ (χ κ).map (Int.cast : ℤ → ZMod (q κ))) := by
  funext κ
  simp only [primeLWERealEnsembleWithSecret, PrimeLWE.realEnsemble, LWE.publicMatrixLaw,
    PMF.map, PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    Function.comp_def]

/-- Prime-modulus LWE-Hiding real ensemble for arbitrary secret law `secretLaw`, integer noise
`χ`, and binary seed law `seedLaw` (`main.tex:152-157, 181, 192`). -/
public noncomputable def primeLWEHidingEnsemble (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    (χ : ℕ → PMF ℤ)
    (seedLaw : (κ : ℕ) → PMF (BitString (m κ))) (κ : ℕ) : PMF (List Bool) := do
  let s ← secretLaw κ
  let A ← PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)))
  let e ← PMF.pi (fun _ : Fin (m κ) ↦ (χ κ).map (Int.cast : ℤ → ZMod (q κ)))
  let r ← seedLaw κ
  return PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ)
    (lweHidingPublicMatrix (halfMod (q κ)) A s e r)

/-- Definition 3 (`main.tex:152-157`): uniform strict PPT Decision-LWE-Hiding problem for prime
modulus `q`, secret distribution `secretLaw`, error distribution `χ`, and seed law `seedLaw`. -/
public def DecisionLWEHiding (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    (χ : ℕ → PMF ℤ)
    (seedLaw : (κ : ℕ) → PMF (BitString (m κ))) : Prop :=
  ComputationallyIndistinguishable
    (primeLWEHidingEnsemble n m q secretLaw χ seedLaw)
    (PrimeLWE.uniformEnsemble n m q)

/-- Shift column `0` of an encoded `ZMod q` matrix word by adding `⌊q / 2⌋` (if `sign = true`)
or subtracting `⌊q / 2⌋` (if `sign = false`) modulo `q` on rows where `r` has bit `true`. -/
public def shiftWordBySeed (sign : Bool) (q : ℕ) (r : List Bool) (word : List Bool) : List Bool :=
  let rows : List (List ℤ) := (Decoder.list (Decoder.list Decoder.intBin)).decode word
  let delta : ℤ := if sign then ((q / 2 : ℕ) : ℤ) else -((q / 2 : ℕ) : ℤ)
  let shifted : List (List ℤ) := rows.zipIdx.map fun p ↦
    if r.getD p.2 false then
      if p.1.isEmpty then []
      else ((((p.1.headD 0 + delta) % (q : ℤ)).toNat : ℕ) : ℤ) :: p.1.tail
    else p.1
  encList (encList encIntBin) shifted

/-- Polynomial-time computability of `shiftWordBySeed` on `(q, r, word)` with binary `q`,
raw-bit `r`, and raw-bit `word`. -/
public theorem computableInPolyTime_shiftWordBySeed (sign : Bool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool ↦ shiftWordBySeed sign x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encBits) encBits) encBits := by
  let encIn := encPair (encPair encNat encBits) encBits
  have hq : ComputableInPolyTime (fun x : (ℕ × List Bool) × List Bool ↦ x.1.1) encIn encNat := by
    fun_prop
  have hr : ComputableInPolyTime (fun x : (ℕ × List Bool) × List Bool ↦ x.1.2) encIn encBits := by
    fun_prop
  have hword : ComputableInPolyTime (fun x : (ℕ × List Bool) × List Bool ↦ x.2) encIn encBits := by
    fun_prop
  have hrows : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool ↦
        (Decoder.list (Decoder.list Decoder.intBin)).decode x.2)
      encIn (encList (encList encIntBin)) :=
    (Decoder.list (Decoder.list Decoder.intBin)).computableInPolyTime.comp hword
  have hzip : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool ↦
        ((Decoder.list (Decoder.list Decoder.intBin)).decode x.2).zipIdx)
      encIn (encList (encPair (encList encIntBin) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encIntBin)).comp hrows
  have hbody : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦
        if p.1.1.2.getD p.2.2 false then
          if p.2.1.isEmpty then ([] : List ℤ)
          else ((((p.2.1.headD 0 +
            (if sign then ((p.1.1.1 / 2 : ℕ) : ℤ) else -((p.1.1.1 / 2 : ℕ) : ℤ))) %
              (p.1.1.1 : ℤ)).toNat : ℕ) : ℤ) :: p.2.1.tail
        else p.2.1)
      (encPair encIn (encPair (encList encIntBin) encUnary)) (encList encIntBin) := by
    let encP := encPair encIn (encPair (encList encIntBin) encUnary)
    have hpq : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.1.1.1) encP encNat := by
      fun_prop
    have hpr : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.1.1.2) encP encBits := by
      fun_prop
    have hrow : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.2.1)
        encP (encList encIntBin) := by
      fun_prop
    have hidx : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.2.2) encP encUnary := by
      fun_prop
    have hbit : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.1.1.2.getD p.2.2 false)
        encP encBool :=
      ComputableInPolyTime.bitsGetDWithInput hpr hidx false
    have hempty : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.2.1.isEmpty) encP encBool :=
      (ComputableInPolyTime.listIsEmpty' encIntBin).comp hrow
    have hhead : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.2.1.headD 0) encP encIntBin :=
      ComputableInPolyTime.listHeadDWithInput hrow (ComputableInPolyTime.const 0)
    have htail : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.2.1.tail)
        encP (encList encIntBin) :=
      (ComputableInPolyTime.listTail encIntBin).comp hrow
    have hhalfNat : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ p.1.1.1 / 2) encP encNat :=
      ComputableInPolyTime.binary_div' hpq (ComputableInPolyTime.const 2)
    have hhalfInt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦ ((p.1.1.1 / 2 : ℕ) : ℤ))
        encP encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp hhalfNat
    have hdelta : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦
          if sign then ((p.1.1.1 / 2 : ℕ) : ℤ) else -((p.1.1.1 / 2 : ℕ) : ℤ))
        encP encIntBin := by
      cases sign
      · exact ComputableInPolyTime.intBin_neg.comp hhalfInt
      · exact hhalfInt
    have hsum : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦
          p.2.1.headD 0 + (if sign then ((p.1.1.1 / 2 : ℕ) : ℤ) else -((p.1.1.1 / 2 : ℕ) : ℤ)))
        encP encIntBin :=
      ComputableInPolyTime.intBin_add' hhead hdelta
    have hmodNat : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦
          ((p.2.1.headD 0 +
            (if sign then ((p.1.1.1 / 2 : ℕ) : ℤ) else -((p.1.1.1 / 2 : ℕ) : ℤ))) %
              (p.1.1.1 : ℤ)).toNat)
        encP encNat :=
      ComputableInPolyTime.intBin_emodNat' hsum hpq
    have hmodInt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦
          ((((p.2.1.headD 0 +
            (if sign then ((p.1.1.1 / 2 : ℕ) : ℤ) else -((p.1.1.1 / 2 : ℕ) : ℤ))) %
              (p.1.1.1 : ℤ)).toNat : ℕ) : ℤ))
        encP encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp hmodNat
    have hcons : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × (List ℤ × ℕ) ↦
          ((((p.2.1.headD 0 +
            (if sign then ((p.1.1.1 / 2 : ℕ) : ℤ) else -((p.1.1.1 / 2 : ℕ) : ℤ))) %
              (p.1.1.1 : ℤ)).toNat : ℕ) : ℤ) :: p.2.1.tail)
        encP (encList encIntBin) :=
      ComputableInPolyTime.cons' hmodInt htail
    have hinner := hempty.ite' (ComputableInPolyTime.const ([] : List ℤ)) hcons
    exact hbit.ite' hinner hrow
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (x : (ℕ × List Bool) × List Bool) (p : List ℤ × ℕ) ↦
      if x.1.2.getD p.2 false then
        if p.1.isEmpty then ([] : List ℤ)
        else ((((p.1.headD 0 +
          (if sign then ((x.1.1 / 2 : ℕ) : ℤ) else -((x.1.1 / 2 : ℕ) : ℤ))) %
            (x.1.1 : ℤ)).toNat : ℕ) : ℤ) :: p.1.tail
      else p.1) hzip hbody
  exact hmap.of_enc_eq fun _ ↦ rfl

private theorem primeLWE_encMatrix_eq_encList_intBin {m k q : ℕ}
    (M : Matrix (Fin m) (Fin k) (ZMod q)) :
    PrimeLWE.encMatrix m k q M =
      encList (encList encIntBin)
        (List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin k ↦ (ZMod.cast (M i j) : ℤ)) := by
  have hrow : ∀ i : Fin m,
      encList (PrimeLWE.encZMod q) (List.ofFn fun j : Fin k ↦ M i j) =
        encList encIntBin (List.ofFn fun j : Fin k ↦ (ZMod.cast (M i j) : ℤ)) := by
    intro i
    rw [encList_eq_encList_bits_map (PrimeLWE.encZMod q), encList_eq_encList_bits_map encIntBin]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj _
    simp [PrimeLWE.encZMod]
  change encList (encList (PrimeLWE.encZMod q))
      (List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin k ↦ M i j) = _
  rw [encList_eq_encList_bits_map (encList (PrimeLWE.encZMod q)),
    encList_eq_encList_bits_map (encList encIntBin)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_ofFn]
  exact hrow ⟨i, by simpa using hi⟩

private theorem cast_add_sub_halfMod {q : ℕ} [NeZero q] (sign : Bool) (x : ZMod q) :
    (((((ZMod.cast x : ℤ) +
        if sign then ((q / 2 : ℕ) : ℤ) else -((q / 2 : ℕ) : ℤ)) % (q : ℤ)).toNat : ℕ) : ℤ) =
      ZMod.cast (if sign then x + halfMod q else x - halfMod q) := by
  have hqpos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hcast : ∀ y : ZMod q, (ZMod.cast y : ℤ) = (y.val : ℤ) := fun y ↦ ZMod.cast_eq_val y
  rw [hcast x, hcast]
  have hrem_nonneg :
      0 ≤ ((x.val : ℤ) + if sign then ((q / 2 : ℕ) : ℤ) else -((q / 2 : ℕ) : ℤ)) % (q : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt hqpos)
  rw [Int.toNat_of_nonneg hrem_nonneg]
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, halfMod]
    have hval : (x - ((q / 2 : ℕ) : ZMod q)) =
        Int.cast ((x.val : ℤ) + -((q / 2 : ℕ) : ℤ)) := by
      rw [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_eq_add_neg]
    rw [hval, ZMod.val_intCast]
  · simp only [↓reduceIte, halfMod]
    have hval : (x + ((q / 2 : ℕ) : ZMod q)) =
        Int.cast ((x.val : ℤ) + ((q / 2 : ℕ) : ℤ)) := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hval, ZMod.val_intCast]

/-- On every encoded `m × (n + 1)` matrix over `ZMod q`, `shiftWordBySeed` shifts column `0`
by `± r · ⌊q / 2⌋` identically inside `PrimeLWE.encMatrix`. -/
public theorem shiftWordBySeed_encMatrix {m n q : ℕ} [NeZero q] (sign : Bool) (r : List Bool)
    (M : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :
    shiftWordBySeed sign q r (PrimeLWE.encMatrix m (n + 1) q M) =
      PrimeLWE.encMatrix m (n + 1) q
        (shiftFirstCol
          (seedShiftVec (if sign then halfMod q else -halfMod q) (BitString.ofList m r)) M) := by
  rw [primeLWE_encMatrix_eq_encList_intBin M, primeLWE_encMatrix_eq_encList_intBin]
  unfold shiftWordBySeed
  rw [(Decoder.list (Decoder.list Decoder.intBin)).decode_enc]
  apply congrArg (encList (encList encIntBin))
  apply List.ext_getElem
  · simp
  · intro i hi _
    have him : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add]
    have hbit : r.getD i false = BitString.ofList m r ⟨i, him⟩ := by
      simp [BitString.ofList]
    rw [hbit]
    cases hri : BitString.ofList m r ⟨i, him⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.getElem_ofFn, shiftFirstCol, seedShiftVec, hri, Bool.false_eq_true,
        ↓reduceIte]
      refine Fin.cases ?_ (fun j' ↦ ?_) (⟨j, by simpa using hj⟩ : Fin (n + 1))
      · simp
      · simp
    · simp only [↓reduceIte, List.ofFn_succ, List.isEmpty_cons, Bool.false_eq_true,
        List.headD_cons, List.tail_cons, shiftFirstCol, seedShiftVec, hri, Fin.cons_zero,
        Fin.cons_succ]
      congr 1
      have hgoal := cast_add_sub_halfMod (q := q) sign (M ⟨i, him⟩ 0)
      cases sign <;> simpa [sub_eq_add_neg] using hgoal

/-- **Main Theorem 1 (General Prime-Modulus PPT Reduction, `main.tex:165-168`)**: For any
polytime-computable prime modulus family `q`, any secret distribution `secretLaw`, any integer
error distribution `χ`, and any PPT-sampleable seed distribution `seedSampler`, solving
`DecisionLWEHiding` is at least as hard as solving `DecisionLWEWithSecret` (strictly
generalizing Theorem 1 by not requiring `B`-boundedness or `q > B · n^{ω(1)}`). -/
public theorem decisionLWEHiding_of_decisionLWE {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    (χ : ℕ → PMF ℤ)
    (seedSampler : ℕ → ProbComp (List Bool))
    (hseed : IsPPTOn encUnary encBits seedSampler)
    (hLWE : DecisionLWEWithSecret n m q secretLaw χ) :
    DecisionLWEHiding n m q secretLaw χ
      (fun κ ↦ (ProbComp.eval (seedSampler κ)).map (BitString.ofList (m κ))) := by
  let process : ℕ → List Bool → ProbComp (List Bool) := fun κ word ↦ do
    let r ← seedSampler κ
    pure (shiftWordBySeed true (q κ) r word)
  have hproc : IsPPT encBits process := by
    have hshift : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦ shiftWordBySeed true (q p.1.1) p.2 p.1.2)
        (encPair (encPair encUnary encBits) encBits) encBits := by
      have harg : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool ↦ ((q p.1.1, p.2), p.1.2))
          (encPair (encPair encUnary encBits) encBits)
          (encPair (encPair encNat encBits) encBits) := by
        have h1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ q p.1.1)
            (encPair (encPair encUnary encBits) encBits) encNat :=
          hq.comp ((ComputableInPolyTime.fst encUnary encBits).comp
            (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
        have h2 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.2)
            (encPair (encPair encUnary encBits) encBits) encBits := by fun_prop
        have h3 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.2)
            (encPair (encPair encUnary encBits) encBits) encBits := by fun_prop
        exact (h1.prod h2).prod h3
      exact (computableInPolyTime_shiftWordBySeed true).comp harg
    have hseed' : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool ↦ seedSampler p.1) :=
      hseed.preprocess (ComputableInPolyTime.fst encUnary encBits)
    have hpair : IsPPTOn (encPair encUnary encBits)
        (encPair (encPair encUnary encBits) encBits)
        (fun p : ℕ × List Bool ↦ (fun r ↦ (p, r)) <$> seedSampler p.1) := by
      ppt
    have hmap : IsPPTOn (encPair encUnary encBits) encBits
        (fun input ↦ process input.1 input.2) := by
      refine (hpair.map hshift).congr fun ⟨κ, word⟩ ↦ ?_
      simp [process, ProbComp.eval_map, PMF.map]
    exact hmap.isPPT
  have hbind := hLWE.bind hproc
  have hreal_eq :
      (fun κ ↦ (primeLWERealEnsembleWithSecret n m q secretLaw χ κ).bind
          (fun word ↦ ProbComp.eval (process κ word))) =
        primeLWEHidingEnsemble n m q secretLaw χ
          (fun κ ↦ (ProbComp.eval (seedSampler κ)).map (BitString.ofList (m κ))) := by
    funext κ
    simp only [primeLWERealEnsembleWithSecret, primeLWEHidingEnsemble, process, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind (secretLaw κ)) (funext fun s ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun e ↦ ?_)
    refine congrArg (PMF.bind (ProbComp.eval (seedSampler κ))) (funext fun r ↦ ?_)
    simp only [shiftWordBySeed_encMatrix true r (LWE.publicMatrix A s e), ↓reduceIte,
      shiftFirstCol_publicMatrix]
  have hunif_eq :
      (fun κ ↦ (PrimeLWE.uniformEnsemble n m q κ).bind
          (fun word ↦ ProbComp.eval (process κ word))) =
        PrimeLWE.uniformEnsemble n m q := by
    funext κ
    simp only [PrimeLWE.uniformEnsemble, process, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval (seedSampler κ)) _)
    refine congrArg (PMF.bind (ProbComp.eval (seedSampler κ))) (funext fun r ↦ ?_)
    have hshift :
        (PMF.uniformOfFintype
            (Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (q κ)))).bind
            (fun M ↦ PMF.pure (shiftWordBySeed true (q κ) r (PrimeLWE.encMatrix _ _ _ M))) =
          ((PMF.uniformOfFintype
              (Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (q κ)))).map
              (shiftFirstCol (seedShiftVec (halfMod (q κ)) (BitString.ofList (m κ) r)))).map
              (PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ)) := by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun M ↦ ?_)
      simp only [shiftWordBySeed_encMatrix true r M, ↓reduceIte]
    rw [hshift, uniform_map_shiftFirstCol]
  rw [hreal_eq, hunif_eq] at hbind
  exact hbind

private theorem decode_primeLWE_encMatrix_length {m k q : ℕ}
    (M : Matrix (Fin m) (Fin k) (ZMod q)) :
    ((Decoder.list (Decoder.list Decoder.intBin)).decode
      (PrimeLWE.encMatrix m k q M)).length = m := by
  rw [primeLWE_encMatrix_eq_encList_intBin, (Decoder.list (Decoder.list Decoder.intBin)).decode_enc]
  simp

/-- **Theorem 1 (Uniform Binary Seed Corollary, `main.tex:165-168, 192`)**: When the seed
`r ← U({0, 1}^{m κ})` is drawn uniformly at random and `q` is computable in polynomial time,
Decision-LWE implies Decision-LWE-Hiding for every secret distribution `secretLaw` and every
error distribution `χ` (without requiring `m` to be separately computable, since the row count
is read directly from the encoded sample). -/
public theorem decisionLWEHiding_uniformSeed_of_decisionLWE {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    (χ : ℕ → PMF ℤ)
    (hLWE : DecisionLWEWithSecret n m q secretLaw χ) :
    DecisionLWEHiding n m q secretLaw χ (fun κ ↦ PMF.uniformOfFintype (BitString (m κ))) := by
  let count : ℕ × List Bool → ℕ :=
    fun p ↦ ((Decoder.list (Decoder.list Decoder.intBin)).decode p.2).length
  let process : ℕ → List Bool → ProbComp (List Bool) := fun κ word ↦ do
    let r ← BitString.sampleList (count (κ, word))
    pure (shiftWordBySeed true (q κ) r word)
  have hproc : IsPPT encBits process := by
    have hword : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2)
        (encPair encUnary encBits) encBits := by fun_prop
    have hrows : ComputableInPolyTime
        (fun p : ℕ × List Bool ↦ (Decoder.list (Decoder.list Decoder.intBin)).decode p.2)
        (encPair encUnary encBits) (encList (encList encIntBin)) :=
      (Decoder.list (Decoder.list Decoder.intBin)).computableInPolyTime.comp hword
    have hcount : ComputableInPolyTime count (encPair encUnary encBits) encUnary :=
      (ComputableInPolyTime.length_list (encList encIntBin)).comp hrows
    have hsample : IsPPTOn (encPair encUnary encBits) encBits
        (fun p ↦ BitString.sampleList (count p)) :=
      ComputableInPolyTime.sampleList hcount
    have hshift : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦ shiftWordBySeed true (q p.1.1) p.2 p.1.2)
        (encPair (encPair encUnary encBits) encBits) encBits := by
      have harg : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool ↦ ((q p.1.1, p.2), p.1.2))
          (encPair (encPair encUnary encBits) encBits)
          (encPair (encPair encNat encBits) encBits) := by
        have h1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ q p.1.1)
            (encPair (encPair encUnary encBits) encBits) encNat :=
          hq.comp ((ComputableInPolyTime.fst encUnary encBits).comp
            (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
        have h2 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.2)
            (encPair (encPair encUnary encBits) encBits) encBits := by fun_prop
        have h3 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.2)
            (encPair (encPair encUnary encBits) encBits) encBits := by fun_prop
        exact (h1.prod h2).prod h3
      exact (computableInPolyTime_shiftWordBySeed true).comp harg
    have hpair : IsPPTOn (encPair encUnary encBits)
        (encPair (encPair encUnary encBits) encBits)
        (fun p : ℕ × List Bool ↦ (fun r ↦ (p, r)) <$> BitString.sampleList (count p)) := by
      ppt
    have hmap : IsPPTOn (encPair encUnary encBits) encBits
        (fun input ↦ process input.1 input.2) := by
      refine (hpair.map hshift).congr fun ⟨κ, word⟩ ↦ ?_
      simp [process, ProbComp.eval_map, PMF.map]
    exact hmap.isPPT
  have hbind := hLWE.bind hproc
  have hunif_m : ∀ κ,
      (ProbComp.eval (BitString.sampleList (m κ))).map (BitString.ofList (m κ)) =
        PMF.uniformOfFintype (BitString (m κ)) := fun κ ↦ by
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
    have hid : BitString.ofList (m κ) ∘ List.ofFn = id := by
      funext r
      exact BitString.ofList_ofFn r
    rw [hid, PMF.map_id]
  have hreal_eq :
      (fun κ ↦ (primeLWERealEnsembleWithSecret n m q secretLaw χ κ).bind
          (fun word ↦ ProbComp.eval (process κ word))) =
        primeLWEHidingEnsemble n m q secretLaw χ
          (fun κ ↦ PMF.uniformOfFintype (BitString (m κ))) := by
    funext κ
    simp only [primeLWERealEnsembleWithSecret, primeLWEHidingEnsemble, process, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine congrArg (PMF.bind (secretLaw κ)) (funext fun s ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun e ↦ ?_)
    have hcnt :
        count (κ, PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ) (LWE.publicMatrix A s e)) = m κ :=
      decode_primeLWE_encMatrix_length (LWE.publicMatrix A s e)
    rw [hcnt, ← hunif_m κ, PMF.map, PMF.bind_bind]
    refine congrArg (PMF.bind (ProbComp.eval (BitString.sampleList (m κ)))) (funext fun r ↦ ?_)
    simp only [PMF.pure_bind, Function.comp_def, shiftWordBySeed_encMatrix true r, ↓reduceIte,
      shiftFirstCol_publicMatrix]
  have hunif_eq :
      (fun κ ↦ (PrimeLWE.uniformEnsemble n m q κ).bind
          (fun word ↦ ProbComp.eval (process κ word))) =
        PrimeLWE.uniformEnsemble n m q := by
    funext κ
    simp only [PrimeLWE.uniformEnsemble, process, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def]
    have hinner :
        (PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (q κ)))).bind
            (fun M ↦ (ProbComp.eval (BitString.sampleList
              (count (κ, PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ) M)))).bind
                (fun r ↦ PMF.pure (shiftWordBySeed true (q κ) r
                  (PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ) M)))) =
          (PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (q κ)))).bind
            (fun M ↦ (ProbComp.eval (BitString.sampleList (m κ))).bind
              (fun r ↦ PMF.pure (shiftWordBySeed true (q κ) r
                (PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ) M)))) := by
      refine congrArg (PMF.bind _) (funext fun M ↦ ?_)
      dsimp only [count]
      rw [decode_primeLWE_encMatrix_length M]
    rw [hinner, PMF.bind_comm]
    refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval (BitString.sampleList (m κ))) _)
    refine congrArg (PMF.bind (ProbComp.eval (BitString.sampleList (m κ)))) (funext fun r ↦ ?_)
    have hshift' :
        (PMF.uniformOfFintype
            (Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (q κ)))).bind
            (fun M ↦ PMF.pure (shiftWordBySeed true (q κ) r (PrimeLWE.encMatrix _ _ _ M))) =
          ((PMF.uniformOfFintype
              (Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (q κ)))).map
              (shiftFirstCol (seedShiftVec (halfMod (q κ)) (BitString.ofList (m κ) r)))).map
              (PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ)) := by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun M ↦ ?_)
      simp only [shiftWordBySeed_encMatrix true r M, ↓reduceIte]
    rw [hshift', uniform_map_shiftFirstCol]
  rw [hreal_eq, hunif_eq] at hbind
  exact hbind

/-- **Theorem 1 (`PrimeLWE` Real/Uniform Ensemble Specialization, `main.tex:165-168`)**: Direct
implication from computational indistinguishability of `PrimeLWE.realEnsemble` and
`PrimeLWE.uniformEnsemble` to uniform-secret, uniform-seed `DecisionLWEHiding`. -/
public theorem decisionLWEHiding_of_primeLWE_ensembles {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (χ : ℕ → PMF ℤ)
    (hLWE : ComputationallyIndistinguishable
      (PrimeLWE.realEnsemble n m q (fun κ ↦ (χ κ).map (Int.cast : ℤ → ZMod (q κ))))
      (PrimeLWE.uniformEnsemble n m q)) :
    DecisionLWEHiding n m q (fun _ ↦ PMF.uniformOfFintype _) χ
      (fun κ ↦ PMF.uniformOfFintype (BitString (m κ))) := by
  refine decisionLWEHiding_uniformSeed_of_decisionLWE hq _ χ ?_
  rw [DecisionLWEWithSecret, primeLWERealEnsembleWithSecret_uniform_eq]
  exact hLWE

/-- **Two-Way Equivalence for Fixed Polytime Seeds (`main.tex:165-168`)**: For any polynomial-time
computable seed family `r : ℕ → List Bool`, Decision-LWE and Decision-LWE-Hiding are
computationally equivalent. -/
public theorem decisionLWE_iff_decisionLWEHiding_fixedSeed {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    (χ : ℕ → PMF ℤ)
    (r : ℕ → List Bool)
    (hr : ComputableInPolyTime r encUnary encBits) :
    DecisionLWEWithSecret n m q secretLaw χ ↔
      DecisionLWEHiding n m q secretLaw χ
        (fun κ ↦ PMF.pure (BitString.ofList (m κ) (r κ))) := by
  constructor
  · intro hLWE
    have hrPPT : IsPPTOn encUnary encBits (fun κ ↦ pure (r κ)) := by ppt
    have h := decisionLWEHiding_of_decisionLWE hq secretLaw χ
      (fun κ ↦ pure (r κ)) hrPPT hLWE
    have hmap_pure :
        (fun κ ↦ (ProbComp.eval (pure (r κ))).map (BitString.ofList (m κ))) =
          fun κ ↦ PMF.pure (BitString.ofList (m κ) (r κ)) := by
      funext κ
      simp [PMF.map, ProbComp.eval_pure, PMF.pure_bind]
    rw [hmap_pure] at h
    exact h
  · intro hHide
    let f : ℕ → List Bool → List Bool := fun κ word ↦ shiftWordBySeed false (q κ) (r κ) word
    have hf : ComputableInPolyTime (fun p : ℕ × List Bool ↦ f p.1 p.2)
        (encPair encUnary encBits) encBits := by
      have harg : ComputableInPolyTime
          (fun p : ℕ × List Bool ↦ ((q p.1, r p.1), p.2))
          (encPair encUnary encBits) (encPair (encPair encNat encBits) encBits) := by
        have h1 : ComputableInPolyTime (fun p : ℕ × List Bool ↦ q p.1)
            (encPair encUnary encBits) encNat := hq.comp (ComputableInPolyTime.fst encUnary encBits)
        have h2 : ComputableInPolyTime (fun p : ℕ × List Bool ↦ r p.1)
            (encPair encUnary encBits) encBits :=
          hr.comp (ComputableInPolyTime.fst encUnary encBits)
        have h3 : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2)
            (encPair encUnary encBits) encBits := by fun_prop
        exact (h1.prod h2).prod h3
      exact (computableInPolyTime_shiftWordBySeed false).comp harg
    have hmap := hHide.map hf
    have hreal_eq :
        (fun κ ↦ (primeLWEHidingEnsemble n m q secretLaw χ
            (fun κ ↦ PMF.pure (BitString.ofList (m κ) (r κ))) κ).map (f κ)) =
          primeLWERealEnsembleWithSecret n m q secretLaw χ := by
      funext κ
      simp only [primeLWEHidingEnsemble, primeLWERealEnsembleWithSecret, f, PMF.map,
        PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        Function.comp_def]
      refine congrArg (PMF.bind (secretLaw κ)) (funext fun s ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun e ↦ ?_)
      rw [shiftWordBySeed_encMatrix false (r κ)]
      congr 2
      funext i j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [shiftFirstCol, lweHidingPublicMatrix, LWE.publicMatrix, seedShiftVec,
          Fin.cons_zero, Pi.add_apply, Bool.false_eq_true, ↓reduceIte]
        cases BitString.ofList (m κ) (r κ) i <;> simp [add_assoc]
      · simp only [shiftFirstCol, lweHidingPublicMatrix, LWE.publicMatrix, Fin.cons_succ]
    have hunif_eq :
        (fun κ ↦ (PrimeLWE.uniformEnsemble n m q κ).map (f κ)) =
          PrimeLWE.uniformEnsemble n m q := by
      funext κ
      simp only [PrimeLWE.uniformEnsemble, f, PMF.map_comp]
      have hfun : (fun M : Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (q κ)) ↦
            shiftWordBySeed false (q κ) (r κ) (PrimeLWE.encMatrix _ _ _ M)) =
          fun M ↦ PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ)
            (shiftFirstCol
              (seedShiftVec (-halfMod (q κ)) (BitString.ofList (m κ) (r κ))) M) := by
        funext M
        simpa only [Bool.false_eq_true, ↓reduceIte] using shiftWordBySeed_encMatrix false (r κ) M
      change (PMF.uniformOfFintype _).map
          (fun M ↦ shiftWordBySeed false (q κ) (r κ) (PrimeLWE.encMatrix _ _ _ M)) = _
      rw [hfun]
      change (PMF.uniformOfFintype _).map
          (PrimeLWE.encMatrix (m κ) (n κ + 1) (q κ) ∘
            shiftFirstCol
              (seedShiftVec (-halfMod (q κ)) (BitString.ofList (m κ) (r κ)))) = _
      rw [← PMF.map_comp, uniform_map_shiftFirstCol]
    rw [hreal_eq, hunif_eq] at hmap
    exact hmap

/-- **Hiding-vs-LWE Indistinguishability (`main.tex:184`)**: Under Decision-LWE, the LWE-Hiding
and LWE ensembles are computationally indistinguishable (proved soundly via the uniform hybrid,
without the flawed exposed-secret step of `main.tex:174-185`). -/
public theorem lweHiding_indistinguishable_from_lwe {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    (χ : ℕ → PMF ℤ)
    (seedSampler : ℕ → ProbComp (List Bool))
    (hseed : IsPPTOn encUnary encBits seedSampler)
    (hLWE : DecisionLWEWithSecret n m q secretLaw χ) :
    ComputationallyIndistinguishable
      (primeLWEHidingEnsemble n m q secretLaw χ
        (fun κ ↦ (ProbComp.eval (seedSampler κ)).map (BitString.ofList (m κ))))
      (primeLWERealEnsembleWithSecret n m q secretLaw χ) :=
  (decisionLWEHiding_of_decisionLWE hq secretLaw χ seedSampler hseed hLWE).trans hLWE.symm

/-! ### Formalization Note 2: Exposed-Secret Proof Counterexample (`main.tex:174-185`) -/

/-- Threshold decoder test on `(A, s, b)` for coordinate `i₀`: checks whether `b i₀ - (A *ᵥ s) i₀`
is closer to `q / 2` than to `0` (`q ≤ 4 * |valMinAbs|`). -/
public def exposedSecretTest {n m q : ℕ} (i₀ : Fin m)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (b : Fin m → ZMod q) : Bool :=
  decide (q ≤ 4 * (b i₀ - (A *ᵥ s) i₀).valMinAbs.natAbs)

/-- Exposed-secret game for Algorithm 1 (`main.tex:174, 178`), returning
`(A, s, A *ᵥ s + e + r · ⌊q/2⌋)` to `exposedSecretTest i₀`. -/
public noncomputable def alg1ExposedGame {n m q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin n → ZMod q)) (χ : PMF ℤ) (r : Fin m → Bool) (i₀ : Fin m) : Game := do
  let s ← secretLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let e ← PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))
  return exposedSecretTest i₀ A s (lweHidingFunc (halfMod q) A s e r)

/-- Exposed-secret game for Algorithm 2 (`main.tex:176, 178`), returning `(A, s, A *ᵥ s + e)`
to `exposedSecretTest i₀`. -/
public noncomputable def alg2ExposedGame {n m q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin n → ZMod q)) (χ : PMF ℤ) (i₀ : Fin m) : Game := do
  let s ← secretLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let e ← PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))
  return exposedSecretTest i₀ A s (A *ᵥ s + e)

/-- Small integer error `4 * |e| < q` stays strictly inside the `0`-region (`valMinAbs` bound). -/
private theorem exposedSecretTest_small_zero {q : ℕ} [NeZero q] (e : ℤ)
    (he : 4 * e.natAbs < q) :
    4 * ((e : ZMod q).valMinAbs).natAbs < q := by
  set v : ℤ := (e : ZMod q).valMinAbs
  have hv_le : 2 * v.natAbs ≤ q := by
    have h := ZMod.natAbs_valMinAbs_le (e : ZMod q)
    omega
  have hdvd : (q : ℤ) ∣ v - e :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub e v q).mp (ZMod.coe_valMinAbs (e : ZMod q)).symm
  obtain ⟨k, hk⟩ := hdvd
  have hve : v = e := by
    by_cases hk0 : k = 0
    · subst hk0; omega
    · have hk1 : 1 ≤ k.natAbs := by omega
      have hqle : (q : ℤ) ≤ (q : ℤ) * (k.natAbs : ℤ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg q) (by exact_mod_cast hk1)
      have habs : (v - e).natAbs = q * k.natAbs := by
        have := congrArg Int.natAbs hk
        simpa [Int.natAbs_mul] using this
      omega
  rw [hve]
  exact he

/-- Adding `⌊q / 2⌋` to a small error `4 * |e| + 2 < q` moves its centered residue
to distance at least `q / 4` from `0`. -/
private theorem exposedSecretTest_small_half {q : ℕ} [NeZero q] (e : ℤ)
    (he : 4 * e.natAbs + 2 < q) :
    q ≤ 4 * (((e : ZMod q) + halfMod q).valMinAbs).natAbs := by
  set v : ℤ := ((e : ZMod q) + halfMod q).valMinAbs
  have hcast : ((e + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q) = (v : ZMod q) := by
    rw [ZMod.coe_valMinAbs, Int.cast_add, Int.cast_natCast, halfMod]
  have hdvd : (q : ℤ) ∣ v - (e + ((q / 2 : ℕ) : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
  obtain ⟨k, hk⟩ := hdvd
  have hv_le : 2 * v.natAbs ≤ q := by
    have h := ZMod.natAbs_valMinAbs_le ((e : ZMod q) + halfMod q)
    omega
  have hhalf_lo : (q : ℤ) - 1 ≤ 2 * ((q / 2 : ℕ) : ℤ) := by omega
  have hhalf_hi : 2 * ((q / 2 : ℕ) : ℤ) ≤ (q : ℤ) := by omega
  have he_lo : -((q : ℤ) - 3) ≤ 4 * e := by omega
  have he_hi : 4 * e ≤ (q : ℤ) - 3 := by omega
  have hk_cases : k = 0 ∨ k = -1 ∨ k ≤ -2 ∨ 1 ≤ k := by omega
  rcases hk_cases with rfl | rfl | hkneg | hkpos
  · omega
  · omega
  · have : (q : ℤ) * k ≤ -2 * (q : ℤ) := by nlinarith
    omega
  · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
    omega

/-- **Formalization Note 2 (Finite Exposed-Secret Disproof, `main.tex:174-185`)**: Whenever
`4 * B + 2 < q` and `r i₀ = true`, the simple linear test `exposedSecretTest i₀` distinguishes
the exposed-secret outputs `(A, s, B)` of Algorithm 1 and Algorithm 2 with advantage at least
`1 - 2 * Pr[|e| > B]`, contradicting the claim at `main.tex:184` that `r · (q / 2)` is
negligible. -/
public theorem exposedSecret_advantage_ge {n m q B : ℕ} [NeZero q]
    (hBq : 4 * B + 2 < q)
    (secretLaw : PMF (Fin n → ZMod q)) (χ : PMF ℤ) (r : Fin m → Bool)
    (i₀ : Fin m) (hri₀ : r i₀ = true) :
    (1 : ℝ) - 2 * (tailExceedProb B χ : ℝ) ≤
      (Game.advantage (alg1ExposedGame secretLaw χ r i₀)
        (alg2ExposedGame secretLaw χ i₀) : ℝ) := by
  let test1 : ZMod q → Bool := fun z ↦ decide (q ≤ 4 * (z + halfMod q).valMinAbs.natAbs)
  let test2 : ZMod q → Bool := fun z ↦ decide (q ≤ 4 * z.valMinAbs.natAbs)
  have h1_eq : alg1ExposedGame secretLaw χ r i₀ = χ.map (fun e : ℤ ↦ test1 (e : ZMod q)) := by
    simp only [alg1ExposedGame, exposedSecretTest, lweHidingFunc, seedShiftVec, hri₀, ↓reduceIte,
      Pi.add_apply, add_assoc, add_sub_cancel_left, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hcoord :
        (PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))).bind
          (fun e ↦ PMF.pure (test1 (e i₀))) =
        χ.map (fun e : ℤ ↦ test1 (e : ZMod q)) := by
      have hproj :
          (PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))).map (fun e ↦ e i₀) =
            χ.map (Int.cast : ℤ → ZMod q) := PMF.pi_map_eval _ i₀
      calc
        (PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))).bind
            (fun e ↦ PMF.pure (test1 (e i₀)))
            = ((PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))).map
                (fun e ↦ e i₀)).map test1 := by
              simp [PMF.map, PMF.bind_bind, Function.comp_def]
        _ = (χ.map (Int.cast : ℤ → ZMod q)).map test1 := by rw [hproj]
        _ = χ.map (fun e : ℤ ↦ test1 (e : ZMod q)) := by
              rw [PMF.map_comp]
              rfl
    change (secretLaw.bind fun _ ↦ (PMF.uniformOfFintype _).bind fun _ ↦
        (PMF.pi fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q)).bind
          fun e ↦ PMF.pure (test1 (e i₀))) = _
    simp only [hcoord, PMF.bind_const]
  have h2_eq : alg2ExposedGame secretLaw χ i₀ = χ.map (fun e : ℤ ↦ test2 (e : ZMod q)) := by
    simp only [alg2ExposedGame, exposedSecretTest, Pi.add_apply, add_sub_cancel_left,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hcoord :
        (PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))).bind
          (fun e ↦ PMF.pure (test2 (e i₀))) =
        χ.map (fun e : ℤ ↦ test2 (e : ZMod q)) := by
      have hproj :
          (PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))).map (fun e ↦ e i₀) =
            χ.map (Int.cast : ℤ → ZMod q) := PMF.pi_map_eval _ i₀
      calc
        (PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))).bind
            (fun e ↦ PMF.pure (test2 (e i₀)))
            = ((PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))).map
                (fun e ↦ e i₀)).map test2 := by
              simp [PMF.map, PMF.bind_bind, Function.comp_def]
        _ = (χ.map (Int.cast : ℤ → ZMod q)).map test2 := by rw [hproj]
        _ = χ.map (fun e : ℤ ↦ test2 (e : ZMod q)) := by
              rw [PMF.map_comp]
              rfl
    change (secretLaw.bind fun _ ↦ (PMF.uniformOfFintype _).bind fun _ ↦
        (PMF.pi fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q)).bind
          fun e ↦ PMF.pure (test2 (e i₀))) = _
    simp only [hcoord, PMF.bind_const]
  let bad : Set ℤ := {x : ℤ | B < x.natAbs}
  have hgood1 : ∀ x ∈ badᶜ, test1 (x : ZMod q) = true := by
    intro x hx
    have hle : x.natAbs ≤ B := not_lt.mp hx
    exact decide_eq_true (exposedSecretTest_small_half x (by omega))
  have hgood2 : ∀ x ∈ badᶜ, test2 (x : ZMod q) = false := by
    intro x hx
    have hle : x.natAbs ≤ B := not_lt.mp hx
    exact decide_eq_false (not_le.mpr (exposedSecretTest_small_zero x (by omega)))
  have hp1_ge :
      (χ.toOuterMeasure badᶜ).toReal ≤ (alg1ExposedGame secretLaw χ r i₀ true).toReal := by
    rw [h1_eq]
    have hle : χ.toOuterMeasure badᶜ ≤ (χ.map fun e : ℤ ↦ test1 (e : ZMod q)) true := by
      rw [PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_le_tsum fun x ↦ ?_
      by_cases hx : x ∈ badᶜ
      · simp [Set.indicator_of_mem hx, hgood1 x hx]
      · simp [Set.indicator_of_notMem hx]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
  have hp2_le : (alg2ExposedGame secretLaw χ i₀ true).toReal ≤ (χ.toOuterMeasure bad).toReal := by
    rw [h2_eq]
    have hle : (χ.map fun e : ℤ ↦ test2 (e : ZMod q)) true ≤ χ.toOuterMeasure bad := by
      rw [PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_le_tsum fun x ↦ ?_
      by_cases hx : x ∈ bad
      · by_cases ht : true = test2 (x : ZMod q) <;> simp [Set.indicator_of_mem hx, ht]
      · have hxc : x ∈ badᶜ := hx
        have hf : test2 (x : ZMod q) = false := hgood2 x hxc
        simp [Set.indicator_of_notMem hx, hf]
    exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top χ bad) hle
  have hcompl := PMF.toOuterMeasure_toReal_add_compl χ bad
  have htail_eq : (tailExceedProb B χ : ℝ) = (χ.toOuterMeasure bad).toReal := rfl
  have hadv : (Game.advantage (alg1ExposedGame secretLaw χ r i₀)
      (alg2ExposedGame secretLaw χ i₀) : ℝ) =
      |(alg1ExposedGame secretLaw χ r i₀ true).toReal -
        (alg2ExposedGame secretLaw χ i₀ true).toReal| := by
    rw [Game.advantage, coe_nndist, NNReal.dist_eq]
    rfl
  rw [hadv, htail_eq]
  have hdiff : 1 - 2 * (χ.toOuterMeasure bad).toReal ≤
      (alg1ExposedGame secretLaw χ r i₀ true).toReal -
        (alg2ExposedGame secretLaw χ i₀ true).toReal := by
    linarith
  exact hdiff.trans (le_abs_self _)

/-- **Formalization Note 2 (Asymptotic Disproof, `main.tex:174-185`)**: Under Theorem 1's own
`B`-bounded and `q > B · n^{ω(1)}` hypotheses (with `n κ ≥ 2`, `q κ ≥ 3`, and a nonzero seed
bit `r κ (i₀ κ) = true`), the exposed-secret distinguishing advantage between Algorithms 1 and 2
is not negligible. -/
public theorem exposedSecret_not_negligible {n m q B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] {χ : ℕ → PMF ℤ}
    (hB : IsBBounded B χ)
    (hsuper : SuperpolyModulusRatio n B q)
    (hn : ∀ᶠ κ in Filter.atTop, 2 ≤ n κ)
    (hq3 : ∀ᶠ κ in Filter.atTop, 3 ≤ q κ)
    (secretLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    (r : (κ : ℕ) → Fin (m κ) → Bool)
    (i₀ : (κ : ℕ) → Fin (m κ))
    (hri₀ : ∀ κ, r κ (i₀ κ) = true) :
    ¬ Negligible fun κ ↦
        Game.advantage (alg1ExposedGame (secretLaw κ) (χ κ) (r κ) (i₀ κ))
          (alg2ExposedGame (secretLaw κ) (χ κ) (i₀ κ)) := by
  intro hneg
  have h4B := eventually_four_mul_add_two_lt_of_superpoly hsuper hn hq3
  obtain ⟨m₁, hm₁⟩ := (negligible_iff _).mp hB 0 (1 / 4 : ℝ≥0) (by norm_num)
  obtain ⟨m₂, hm₂⟩ := (negligible_iff _).mp hneg 0 (1 / 2 : ℝ≥0) (by norm_num)
  have hcomb : ∀ᶠ κ in Filter.atTop,
      m₁ ≤ κ ∧ m₂ ≤ κ ∧ 4 * B κ + 2 < q κ := by
    filter_upwards [Filter.eventually_ge_atTop m₁, Filter.eventually_ge_atTop m₂, h4B]
      with κ h1 h2 h4
    exact ⟨h1, h2, h4⟩
  obtain ⟨κ, h1, h2, h4⟩ := hcomb.exists
  have htail : (tailExceedProb (B κ) (χ κ) : ℝ) < 1 / 4 := by
    have hlt := hm₁ κ h1
    simp only [pow_zero, one_mul] at hlt
    exact_mod_cast hlt
  have hadv_lt :
      (Game.advantage (alg1ExposedGame (secretLaw κ) (χ κ) (r κ) (i₀ κ))
        (alg2ExposedGame (secretLaw κ) (χ κ) (i₀ κ)) : ℝ) < 1 / 2 := by
    have hlt := hm₂ κ h2
    simp only [pow_zero, one_mul] at hlt
    exact_mod_cast hlt
  have hadv_ge := exposedSecret_advantage_ge h4 (secretLaw κ) (χ κ) (r κ) (i₀ κ) (hri₀ κ)
  linarith

/-- **Formalization Note 2 (Concrete Witness at `q = 8380417, B = 1`)**: At the paper's exact
parameters `m = 4, n = 4, q = 8380417` with error `χ` supported on `{-1, 0, 1}` (`main.tex:224`)
and nonzero seed `r`, Algorithms 1 and 2 are distinguished with exact advantage `1`. -/
public theorem exposedSecret_concrete_advantage_one :
    let q := 8380417
    let χ : PMF ℤ := PMF.pure 1
    let r : Fin 4 → Bool := fun i ↦ decide (i = 0)
    let sLaw : PMF (Fin 4 → ZMod q) := PMF.uniformOfFintype _
    Game.advantage (alg1ExposedGame sLaw χ r (0 : Fin 4))
      (alg2ExposedGame sLaw χ (0 : Fin 4)) = 1 := by
  intro q χ r sLaw
  have htail : tailExceedProb 1 χ = 0 := by
    have hzero : χ.toOuterMeasure {x : ℤ | 1 < x.natAbs} = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      by_cases hx : x = 1
      · subst hx
        simp
      · simp [χ, PMF.pure_apply, hx]
    simp [tailExceedProb, hzero]
  have hge := exposedSecret_advantage_ge (n := 4) (m := 4) (q := q) (B := 1)
    (by decide) sLaw χ r (0 : Fin 4) rfl
  simp only [htail, NNReal.coe_zero, mul_zero, sub_zero] at hge
  have hle : (Game.advantage (alg1ExposedGame sLaw χ r (0 : Fin 4))
      (alg2ExposedGame sLaw χ (0 : Fin 4)) : ℝ) ≤ 1 := by
    exact_mod_cast Game.advantage_le_one _ _
  have heq : (Game.advantage (alg1ExposedGame sLaw χ r (0 : Fin 4))
      (alg2ExposedGame sLaw χ (0 : Fin 4)) : ℝ) = 1 := by
    linarith
  exact_mod_cast heq

/-! ### Joint Non-Vacuity Witness for Theorem 1's Hypotheses -/

/-- Joint non-vacuity witness showing that `IsBBounded`, `SuperpolyModulusRatio`, prime moduli,
and `n κ ≥ 2` are simultaneously inhabited by a non-degenerate growing prime family. -/
public theorem exists_bBounded_superpoly_prime_family :
    ∃ (n B q : ℕ → ℕ) (χ : ℕ → PMF ℤ),
      (∀ κ, 2 ≤ n κ) ∧
      (∀ κ, Nat.Prime (q κ)) ∧
      IsBBounded B χ ∧
      SuperpolyModulusRatio n B q := by
  let n : ℕ → ℕ := fun κ ↦ κ + 4
  let B : ℕ → ℕ := fun _ ↦ 1
  let q : ℕ → ℕ := fun κ ↦ (Nat.exists_infinite_primes ((κ + 4) ^ (κ + 1) + 1)).choose
  let χ : ℕ → PMF ℤ := fun _ ↦ PMF.pure 1
  refine ⟨n, B, q, χ, fun κ ↦ by dsimp [n]; omega,
    fun κ ↦ (Nat.exists_infinite_primes ((κ + 4) ^ (κ + 1) + 1)).choose_spec.2, ?_, ?_⟩
  · have hzero : ∀ κ, tailExceedProb (B κ) (χ κ) = 0 := fun κ ↦ by
      have hz : (χ κ).toOuterMeasure {x : ℤ | B κ < x.natAbs} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun x ↦ ?_
        by_cases hx : x = 1
        · subst hx
          simp [B]
        · simp [χ, PMF.pure_apply, hx]
      simp [tailExceedProb, hz]
    simp [IsBBounded, hzero]
  · intro c
    refine Filter.eventually_atTop.mpr ⟨c, fun κ hκ ↦ ?_⟩
    have hqge := (Nat.exists_infinite_primes ((κ + 4) ^ (κ + 1) + 1)).choose_spec.1
    have hpow : (κ + 4) ^ c ≤ (κ + 4) ^ (κ + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [n, B, q]
    omega

end Papers.arxiv_2311_03024
