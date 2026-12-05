module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
public import CslibFrontier.Logics.Propositional.SigmaThree
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Core definitions for $\Sigma_3^2$-circuits and inner product (`lipics-mfcs-2023-51`)

This module sets up the formal definitions for "Depth-3 Circuits for Inner Product"
(`lipics-mfcs-2023-51`, LIPIcs MFCS 2023):

* `ipFun`: the $2n$-bit inner product function $\mathrm{IP}_n(x, y) = \langle x, y \rangle \bmod 2$.
* `IsTwoCNF`, `SmallClause`, `CanonTwoCNF`, `sigmaThreeGateSize`: 2-CNFs, canonical finite
  representation of 2-CNFs over `Fin N`, and $\Sigma_3^2$ gate/formula complexity.
* `IsFracCover`, `fracCoverOpt`, `intCoverOpt`, `IsDualDist`: covering LP and dual LP over
  consistent 2-CNFs.
* `patternCount`, `patternFrac`, `binEntropy2`, `xPatternPMF`, `partialWarmupFun`, `phiBF`,
  `phiColl`: pattern statistics, base-2 entropy, and upper-bound CNF constructions.
* `binomDist`, `ConsistentSigned2CNF`, `maxFormulaColl`, `maxFormulaNand`, `maxProbFormula`,
  `IPSymmetry`, `StructuredType`, `StructuredTemplate`, `StructuredFamily`: lower-bound binomial
  distribution, max-probability formulas, symmetries of $\mathrm{IP}_n$, and structured family
  $\mathcal{S}_n$.
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Finset

/-! ### 1. Inner product, 2-CNFs, and $\Sigma_3^2$ complexity -/

/-- The $2n$-bit Boolean inner product function
$\mathrm{IP}_n(x, y) = \langle x, y \rangle \bmod 2$. -/
def ipFun (n : ℕ) (z : BitString (n + n)) : Bool :=
  fstBits z ⬝ᵥ sndBits z

/-- On `Fin.append x y`, `ipFun n` evaluates to the Boolean dot product `x ⬝ᵥ y`. -/
@[simp] theorem ipFun_append {n : ℕ} (x y : BitString n) :
    ipFun n (Fin.append x y) = x ⬝ᵥ y := by
  simp [ipFun]

/-- `ipFun n z` is `true` iff an odd number of coordinate pairs
`(x_i, y_i)` equal `(true, true)`. -/
theorem ipFun_eq_decide_odd {n : ℕ} (z : BitString (n + n)) :
    ipFun n z = decide (Odd #{i : Fin n | fstBits z i = true ∧ sndBits z i = true}) := by
  rw [ipFun, dotProduct_eq_parityOn, parityOn]
  have hcard : #{i ∈ univ.filter (fun i : Fin n => sndBits z i = true) | fstBits z i = true} =
      #{i : Fin n | fstBits z i = true ∧ sndBits z i = true} := by
    congr 1
    ext i
    simp [and_comm]
  rw [hcard, Bool.eq_iff_iff]
  simp [Nat.odd_iff]

/-- A CNF formula is a 2-CNF when every clause has at most two literals. -/
def IsTwoCNF {V : Type*} (φ : CNF V) : Prop :=
  ∀ c ∈ φ, c.length ≤ 2

/-- `IsTwoCNF` is preserved by list append. -/
theorem IsTwoCNF.append {V : Type*} {φ ψ : CNF V} (hφ : IsTwoCNF φ) (hψ : IsTwoCNF ψ) :
    IsTwoCNF (φ ++ ψ) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hφ c h
  · exact hψ c h

/-- `IsTwoCNF` is preserved by `List.flatten`. -/
theorem isTwoCNF_flatten {V : Type*} {L : List (CNF V)} (hL : ∀ φ ∈ L, IsTwoCNF φ) :
    IsTwoCNF L.flatten := by
  intro c hc
  obtain ⟨φ, hφ, hcφ⟩ := List.mem_flatten.mp hc
  exact hL φ hφ c hcφ

/-- A CNF `φ` is consistent with a Boolean function `f` when `φ(z) = true → f(z) = true`. -/
def IsConsistentWith {N : ℕ} (f : BitString N → Bool) (φ : CNF (Fin N)) : Prop :=
  ∀ z : BitString N, φ.eval z = true → f z = true

/-- Canonical clause of at most two literals over `Fin N`. -/
abbrev SmallClause (N : ℕ) : Type :=
  {C : Finset (Literal (Fin N)) // C.card ≤ 2}

/-- Canonical 2-CNF over `Fin N`, represented as a finite set of `SmallClause N`. -/
abbrev CanonTwoCNF (N : ℕ) : Type :=
  Finset (SmallClause N)

/-- Evaluation of a canonical clause at `z : BitString N`. -/
def SmallClause.eval {N : ℕ} (C : SmallClause N) (z : BitString N) : Bool :=
  decide (∃ l ∈ C.1, z l.1 = l.2)

/-- Evaluation of a canonical 2-CNF at `z : BitString N`. -/
def CanonTwoCNF.eval {N : ℕ} (φ : CanonTwoCNF N) (z : BitString N) : Bool :=
  decide (∀ C ∈ φ, C.eval z = true)

/-- Evaluation characterization for `SmallClause.eval`. -/
theorem SmallClause.eval_eq_true_iff {N : ℕ} (C : SmallClause N) (z : BitString N) :
    C.eval z = true ↔ ∃ l ∈ C.1, z l.1 = l.2 := by
  simp [SmallClause.eval]

/-- Evaluation characterization for `CanonTwoCNF.eval`. -/
theorem CanonTwoCNF.eval_eq_true_iff {N : ℕ} (φ : CanonTwoCNF N) (z : BitString N) :
    φ.eval z = true ↔ ∀ C ∈ φ, C.eval z = true := by
  simp [CanonTwoCNF.eval]

/-- Total gate count of a `Σ₃^k` formula: top OR gate, one AND gate per CNF, and one OR gate
per clause across all CNFs (`AltFormula` gate count with root `.or`). -/
noncomputable def sigmaThreeGateSize (k : ℕ) {N : ℕ} (f : BitString N → Bool) : ℕ :=
  sInf {t : ℕ | ∃ Fs : List (CNF (Fin N)),
    IsSigmaThree k f Fs ∧
      Cslib.Circuits.Boolean.AltFormula.size (d := 3) (n := N) Fs = t}

/-! ### 2. Covering LP and Dual LP over canonical 2-CNFs -/

/-- The subtype of canonical 2-CNFs consistent with `accept : Set` (`φ(z) = true → z ∈ T`). -/
abbrev ConsistentTwoCNF {N : ℕ} (T : Finset (BitString N)) : Type :=
  {φ : CanonTwoCNF N // ∀ z : BitString N, φ.eval z = true → z ∈ T}

/-- A fractional cover of `U` by canonical 2-CNFs consistent with `T` (`w_φ ∈ [0, 1]`). -/
def IsFracCover {N : ℕ} (U T : Finset (BitString N))
    (w : ConsistentTwoCNF T → ℝ) : Prop :=
  (∀ φ, 0 ≤ w φ ∧ w φ ≤ 1) ∧
    ∀ z ∈ U, 1 ≤ ∑ φ : ConsistentTwoCNF T with φ.1.eval z = true, w φ

/-- An integral cover of `U` by canonical 2-CNFs consistent with `T`. -/
def IsIntCover {N : ℕ} (U T : Finset (BitString N))
    (G : Finset (ConsistentTwoCNF T)) : Prop :=
  ∀ z ∈ U, ∃ φ ∈ G, φ.1.eval z = true

/-- Total fractional weight of `w`. -/
noncomputable def fracCoverCost {N : ℕ} {T : Finset (BitString N)}
    (w : ConsistentTwoCNF T → ℝ) : ℝ :=
  ∑ φ : ConsistentTwoCNF T, w φ

/-- Optimal fractional value `Opt` of the covering LP for `(U, T)`. -/
noncomputable def fracCoverOpt {N : ℕ} (U T : Finset (BitString N)) : ℝ :=
  sInf {c : ℝ | ∃ w, IsFracCover U T w ∧ fracCoverCost w = c}

/-- Optimal integral value `Opt^ℤ` of the covering LP for `(U, T)`. -/
noncomputable def intCoverOpt {N : ℕ} (U T : Finset (BitString N)) : ℕ :=
  sInf {m : ℕ | ∃ G : Finset (ConsistentTwoCNF T), IsIntCover U T G ∧ G.card = m}

/-- A feasible distribution for `(Dual LP)` with parameter `p` over `U`. -/
def IsDualDist {N : ℕ} (U T : Finset (BitString N)) (p : ℝ) (D : BitString N → ℝ) : Prop :=
  (∀ z ∈ U, 0 ≤ D z ∧ D z ≤ 1) ∧
    (∑ z ∈ U, D z = 1) ∧
    ∀ φ : ConsistentTwoCNF T, (∑ z ∈ U with φ.1.eval z = true, D z) ≤ p

/-! ### 3. Section 2 (Upper bound): patterns, entropies, and CNF gadgets -/

/-- Number of coordinates `i : Fin n` where `(x i, y i) = s`. -/
def patternCount (s : Bool × Bool) {n : ℕ} (x y : BitString n) : ℕ :=
  #{i : Fin n | (x i, y i) = s}

/-- Fraction `p_s(x, y)` of coordinates `i : Fin n` where `(x i, y i) = s`. -/
noncomputable def patternFrac (s : Bool × Bool) {n : ℕ} (x y : BitString n) : ℝ :=
  (patternCount s x y : ℝ) / n

/-- Binary entropy function `H(p)` measured in bits (`log₂`). -/
noncomputable def binEntropy2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- The 2-bit distribution `X_p` with `Pr[X_p = (true, true)] = p` and `(1 - p) / 3` elsewhere. -/
noncomputable def xPatternPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun s : Bool × Bool =>
      if s = (true, true) then ENNReal.ofReal p else ENNReal.ofReal ((1 - p) / 3))
    (by
      have h1p : 0 ≤ (1 - p) / 3 := by linarith
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Prod.mk.injEq, and_self, Bool.false_eq_true, and_false,
        false_and, ↓reduceIte]
      have h1 : (ENNReal.ofReal p + ENNReal.ofReal ((1 - p) / 3)) +
          (ENNReal.ofReal ((1 - p) / 3) + ENNReal.ofReal ((1 - p) / 3)) =
          ENNReal.ofReal ((p + (1 - p) / 3) + ((1 - p) / 3 + (1 - p) / 3)) := by
        rw [← ENNReal.ofReal_add hp0 h1p, ← ENNReal.ofReal_add h1p h1p,
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
      rw [h1]
      ring_nf
      exact ENNReal.ofReal_one)

/-- Base-2 Shannon entropy of `xPatternPMF p` as a direct function of `p : ℝ`. -/
noncomputable def xPatternEntropy2 (p : ℝ) : ℝ :=
  Real.qaryEntropy 4 (1 - p) / Real.log 2

/-- Partial function `fₙ` from Section 2.2: `some false` when `n p₁₁` is odd, `some true` when
every `n p_s` is even and `p ≤ p₁₁`, and `none` (`*`) otherwise. -/
noncomputable def partialWarmupFun (p : ℝ) {n : ℕ} (x y : BitString n) : Option Bool :=
  if Odd (patternCount (true, true) x y) then some false
  else if (∀ s : Bool × Bool, Even (patternCount s x y)) ∧
      p ≤ patternFrac (true, true) x y then some true
  else none

/-- The brute-force 2-CNF `φ_BF^(I)` accepting `(x, y)` iff `{i | x_i = true ∧ y_i = true} = I`. -/
noncomputable def phiBF {n : ℕ} (I : Finset (Fin n)) : CNF (Fin (n + n)) :=
  (I.toList.flatMap fun i => [[(Fin.castAdd n i, true)], [(Fin.natAdd n i, true)]]) ++
    ((univ \ I).toList.map fun i => [(Fin.castAdd n i, false), (Fin.natAdd n i, false)])

/-- Equivalence clause pair `ℓ₁ ↔ ℓ₂` as a 2-CNF `[(¬ℓ₁ ∨ ℓ₂), (¬ℓ₂ ∨ ℓ₁)]`. -/
def equivCNF {V : Type*} (ℓ₁ ℓ₂ : Literal V) : CNF V :=
  [[ℓ₁.negate, ℓ₂], [ℓ₂.negate, ℓ₁]]

/-- The collision 2-CNF `φ_Coll^(M)` associated with a perfect matching `M` of `Fin n`. -/
def phiColl {n : ℕ} (M : TauCeti.PerfectMatching (Fin n)) : CNF (Fin (n + n)) :=
  (List.finRange n).flatMap fun i =>
    equivCNF (Fin.castAdd n i, true) (Fin.castAdd n (M.val i), true) ++
      equivCNF (Fin.natAdd n i, true) (Fin.natAdd n (M.val i), true)

/-! ### 4. Section 3 (Lower bound): binomial distribution, max-formulas, symmetries, and `S_n` -/

/-- The binomial distribution `D_p` on `2n` i.i.d. `Bernoulli(p)` bits. -/
noncomputable def binomDist (n : ℕ) (p : unitInterval) : PMF (BitString (n + n)) :=
  Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin p) (n + n)

/-- Acceptance probability `Pr_{D_p}[φ(X, Y) = 1]` of a CNF `φ` under `D_p`. -/
noncomputable def cnfProb {n : ℕ} (p : unitInterval) (φ : CNF (Fin (n + n))) : ℝ :=
  ((binomDist n p).toOuterMeasure {z | φ.eval z = true}).toReal

/-- Set `Φ_n` of 2-CNFs consistent with `IP_n` or `¬IP_n`. -/
def ConsistentSigned2CNF (n : ℕ) (φ : CNF (Fin (n + n))) : Prop :=
  IsTwoCNF φ ∧
    (IsConsistentWith (ipFun n) φ ∨ IsConsistentWith (fun z => !ipFun n z) φ)

/-- First max-probability formula `φ_Coll^(n)` (for both even and odd `n`). -/
def maxFormulaColl (n : ℕ) : CNF (Fin (n + n)) :=
  ((List.finRange (n / 2)).flatMap fun j =>
    let i₁ : Fin n := ⟨2 * j.1, by omega⟩
    let i₂ : Fin n := ⟨2 * j.1 + 1, by omega⟩
    equivCNF (Fin.castAdd n i₁, true) (Fin.castAdd n i₂, true) ++
      equivCNF (Fin.natAdd n i₁, true) (Fin.natAdd n i₂, true)) ++
    if hodd : n % 2 = 1 then
      let ilast : Fin n := ⟨n - 1, by omega⟩
      equivCNF (Fin.castAdd n ilast, true) (Fin.natAdd n ilast, true)
    else []

/-- Second max-probability formula `φ_Nand^(n) := ⋀_i (¬x_i ∨ ¬y_i)`. -/
def maxFormulaNand (n : ℕ) : CNF (Fin (n + n)) :=
  (List.finRange n).map fun i => [(Fin.castAdd n i, false), (Fin.natAdd n i, false)]

/-- Maximum probability `M_p^(n) := max {Pr[φ_Coll^(n)], Pr[φ_Nand^(n)]}`. -/
noncomputable def maxProbFormula (p : unitInterval) (n : ℕ) : ℝ :=
  max (cnfProb p (maxFormulaColl n)) (cnfProb p (maxFormulaNand n))

/-- Symmetries of `IP_n`: a coordinate permutation `π` of `Fin n` and per-coordinate
transpositions `swap : Fin n → Bool` exchanging `x_i` and `y_i`. -/
structure IPSymmetry (n : ℕ) where
  /-- Permutation of the `n` coordinate pairs. -/
  perm : Equiv.Perm (Fin n)
  /-- Whether to swap `(x_i, y_i)` within coordinate `i`. -/
  swap : Fin n → Bool

/-- Underlying permutation on `Fin (n + n)` induced by an `IPSymmetry n`. -/
def IPSymmetry.toPerm {n : ℕ} (g : IPSymmetry n) : Equiv.Perm (Fin (n + n)) :=
  let e : Fin (n + n) ≃ Fin n × Bool :=
    { toFun := fun k =>
        if h : k.1 < n then (⟨k.1, h⟩, false)
        else (⟨k.1 - n, by omega⟩, true)
      invFun := fun (i, b) => if b then Fin.natAdd n i else Fin.castAdd n i
      left_inv := fun k => by
        by_cases h : k.1 < n
        · simp [h]
        · simp [h, Fin.ext_iff]; omega
      right_inv := fun (i, b) => by
        cases b
        · simp [i.isLt]
        · simp [Fin.natAdd] }
  e.symm.permCongr
    { toFun := fun (i, b) => (g.perm i, xor b (g.swap i))
      invFun := fun (i, b) => (g.perm.symm i, xor b (g.swap (g.perm.symm i)))
      left_inv := fun (i, b) => by cases b <;> cases g.swap i <;> simp
      right_inv := fun (i, b) => by
        cases b <;> cases g.swap (g.perm.symm i) <;> simp }

/-- Three types of structured formulas in `S_n`. -/
inductive StructuredType where
  | nand
  | matching
  | ladder
  deriving DecidableEq

/-- Terminal constraint type (`B` = back-edge, `P` = positive implication). -/
inductive TerminalType where
  | back
  | pos
  deriving DecidableEq

/-- Templates for structured 2-CNF formulas over the first `k ≤ n` coordinates. -/
inductive StructuredTemplate (n : ℕ) : Type where
  /-- Type 1: `φ_Nand^(1) = (¬x_0 ∨ ¬y_0)` (when `1 ≤ n`). -/
  | nand (hn : 1 ≤ n) : StructuredTemplate n
  /-- Type 2: `φ_Match^(k)` relative to polarities on `2k` literals and a perfect matching. -/
  | matching (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (pol : Fin k ⊕ Fin k → Bool)
      (M : TauCeti.PerfectMatching (Fin k ⊕ Fin k)) : StructuredTemplate n
  /-- Type 3: `φ_{LR}^(k)` ladder formula over `2 ≤ k ≤ n` coordinates. -/
  | ladder (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) (L R : TerminalType)
      (xPol yPol : Fin k → Bool)
      (lTerm : Fin k ⊕ Fin k) (hlNe : lTerm ≠ Sum.inl ⟨0, by omega⟩)
      (rTerm : Fin k ⊕ Fin k) (hrNe : rTerm ≠ Sum.inr ⟨k - 1, by omega⟩) :
      StructuredTemplate n

/-- Number of coordinates `k` involved in a `StructuredTemplate n`. -/
def StructuredTemplate.width {n : ℕ} : StructuredTemplate n → ℕ
  | .nand _ => 1
  | .matching k _ _ _ _ => k
  | .ladder k _ _ _ _ _ _ _ _ _ _ => k

/-- Map a literal index `(Fin k ⊕ Fin k)` with polarity function into `Literal (Fin (n + n))`. -/
def templateLit {n k : ℕ} (hkn : k ≤ n) (pol : Fin k ⊕ Fin k → Bool)
    (v : Fin k ⊕ Fin k) : Literal (Fin (n + n)) :=
  match v with
  | Sum.inl i => (Fin.castAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩, pol (Sum.inl i))
  | Sum.inr i => (Fin.natAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩, pol (Sum.inr i))

/-- Canonical 2-CNF realized by a `StructuredTemplate n` before applying an `IPSymmetry n`. -/
def StructuredTemplate.toCNF {n : ℕ} : StructuredTemplate n → CNF (Fin (n + n))
  | .nand hn =>
    let x0 : Fin n := ⟨0, hn⟩
    [[(Fin.castAdd n x0, false), (Fin.natAdd n x0, false)]]
  | .matching k _ hkn pol M =>
    (List.finRange k).flatMap fun i =>
      equivCNF (templateLit hkn pol (Sum.inl i))
          (templateLit hkn pol (M.val (Sum.inl i))) ++
        equivCNF (templateLit hkn pol (Sum.inr i))
          (templateLit hkn pol (M.val (Sum.inr i)))
  | .ladder k hk2 hkn L R xPol yPol lTerm _ rTerm _ =>
    let pol : Fin k ⊕ Fin k → Bool := Sum.elim xPol yPol
    let psi : CNF (Fin (n + n)) := (List.finRange (k - 1)).flatMap fun i =>
      equivCNF
        (templateLit hkn pol (Sum.inr ⟨i.1, by omega⟩))
        (templateLit hkn pol (Sum.inl ⟨i.1 + 1, by omega⟩))
    let x0 : Fin n := ⟨0, by omega⟩
    let xk : Fin n := ⟨k - 1, by omega⟩
    let leftTerm : CNF (Fin (n + n)) := match L with
      | .back => equivCNF (templateLit hkn pol (Sum.inl ⟨0, by omega⟩))
          (templateLit hkn pol lTerm)
      | .pos => [[(Fin.natAdd n x0, false), (Fin.castAdd n x0, true)]]
    let rightTerm : CNF (Fin (n + n)) := match R with
      | .back => equivCNF (templateLit hkn pol (Sum.inr ⟨k - 1, by omega⟩))
          (templateLit hkn pol rTerm)
      | .pos => [[(Fin.castAdd n xk, false), (Fin.natAdd n xk, true)]]
    psi ++ leftTerm ++ rightTerm

/-- The type of a `StructuredTemplate n`. -/
def StructuredTemplate.kind {n : ℕ} : StructuredTemplate n → StructuredType
  | .nand _ => .nand
  | .matching _ _ _ _ _ => .matching
  | .ladder _ _ _ _ _ _ _ _ _ _ _ => .ladder

/-- A structured formula in `mathcal{S}_n`: a template `t` relabeled by an `IPSymmetry n`. -/
structure StructuredFormula (n : ℕ) where
  /-- Symmetry of `IP_n` applied to the template. -/
  sym : IPSymmetry n
  /-- Underlying template from `nand`, `matching`, or `ladder`. -/
  template : StructuredTemplate n

/-- Underlying 2-CNF of a `StructuredFormula n`. -/
def StructuredFormula.toCNF {n : ℕ} (φ : StructuredFormula n) : CNF (Fin (n + n)) :=
  φ.template.toCNF.relabel φ.sym.toPerm

/-- `StructuredFormula.toCNF` is always a 2-CNF. -/
theorem StructuredFormula.isTwoCNF {n : ℕ} (φ : StructuredFormula n) : IsTwoCNF φ.toCNF := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rw [Clause.length_relabel]
  cases ht : φ.template with
  | nand hn =>
    rw [ht, StructuredTemplate.toCNF] at hc₀
    simp only [List.mem_singleton] at hc₀
    subst hc₀; simp
  | matching k hk1 hkn pol M =>
    rw [ht, StructuredTemplate.toCNF, List.mem_flatMap] at hc₀
    obtain ⟨i, -, hci⟩ := hc₀
    rcases List.mem_append.mp hci with h | h <;>
    · simp only [equivCNF, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
  | ladder k hk2 hkn L R xPol yPol lTerm hlNe rTerm hrNe =>
    simp only [ht, StructuredTemplate.toCNF, List.mem_append] at hc₀
    rcases hc₀ with (hc₁ | hc₁) | hc₁
    · rw [List.mem_flatMap] at hc₁
      obtain ⟨i, -, hci⟩ := hc₁
      simp only [equivCNF, List.mem_cons, List.not_mem_nil, or_false] at hci
      rcases hci with rfl | rfl <;> simp
    · cases L <;> simp only [equivCNF, List.mem_cons, List.not_mem_nil, or_false] at hc₁
      · rcases hc₁ with rfl | rfl <;> simp
      · subst hc₁; simp
    · cases R <;> simp only [equivCNF, List.mem_cons, List.not_mem_nil, or_false] at hc₁
      · rcases hc₁ with rfl | rfl <;> simp
      · subst hc₁; simp

/-! ### 5. Semantic API lemmas -/

/-- Evaluation of `ipFun` as a Boolean dot product. -/
theorem ipFun_eq_dotProduct {n : ℕ} (z : BitString (n + n)) :
    ipFun n z = dotProduct (fstBits z) (sndBits z) := rfl

/-- Total cost of a fractional cover as a sum over consistent canonical 2-CNFs. -/
theorem fracCoverCost_eq_sum {N : ℕ} {T : Finset (BitString N)}
    (w : ConsistentTwoCNF T → ℝ) :
    fracCoverCost w = ∑ φ : ConsistentTwoCNF T, w φ := rfl

/-- Optimal fractional cover value as an infimum of cover costs. -/
theorem fracCoverOpt_eq_sInf {N : ℕ} (U T : Finset (BitString N)) :
    fracCoverOpt U T = sInf {c : ℝ | ∃ w, IsFracCover U T w ∧ fracCoverCost w = c} := rfl

/-- Cardinality formula for `patternCount`. -/
theorem patternCount_eq_card (s : Bool × Bool) {n : ℕ} (x y : BitString n) :
    patternCount s x y = #{i : Fin n | (x i, y i) = s} := rfl

/-- Ratio formula for `patternFrac`. -/
theorem patternFrac_eq_div (s : Bool × Bool) {n : ℕ} (x y : BitString n) :
    patternFrac s x y = (patternCount s x y : ℝ) / n := rfl

/-- Base-2 binary entropy formula. -/
theorem binEntropy2_eq_div (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := rfl

/-- Base-2 pattern entropy formula. -/
theorem xPatternEntropy2_eq_div (p : ℝ) :
    xPatternEntropy2 p = Real.qaryEntropy 4 (1 - p) / Real.log 2 := rfl

/-- Explicit branch formula for `partialWarmupFun`. -/
theorem partialWarmupFun_eq_ite (p : ℝ) {n : ℕ} (x y : BitString n) :
    partialWarmupFun p x y =
      if Odd (patternCount (true, true) x y) then some false
      else if (∀ s : Bool × Bool, Even (patternCount s x y)) ∧
          p ≤ patternFrac (true, true) x y then some true
      else none := rfl

/-- Clause-list formula for `phiBF`. -/
theorem phiBF_eq_append {n : ℕ} (I : Finset (Fin n)) :
    phiBF I =
      (I.toList.flatMap fun i => [[(Fin.castAdd n i, true)], [(Fin.natAdd n i, true)]]) ++
        ((univ \ I).toList.map fun i => [(Fin.castAdd n i, false), (Fin.natAdd n i, false)]) := rfl

/-- Two-clause formula for `equivCNF`. -/
theorem equivCNF_eq_clauses {V : Type*} (ℓ₁ ℓ₂ : Literal V) :
    equivCNF ℓ₁ ℓ₂ = [[ℓ₁.negate, ℓ₂], [ℓ₂.negate, ℓ₁]] := rfl

/-- Clause-list formula for `phiColl`. -/
theorem phiColl_eq_flatMap {n : ℕ} (M : TauCeti.PerfectMatching (Fin n)) :
    phiColl M =
      (List.finRange n).flatMap fun i =>
        equivCNF (Fin.castAdd n i, true) (Fin.castAdd n (M.val i), true) ++
          equivCNF (Fin.natAdd n i, true) (Fin.natAdd n (M.val i), true) := rfl

/-- IID product representation of `binomDist`. -/
theorem binomDist_eq_iid (n : ℕ) (p : unitInterval) :
    binomDist n p = Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin p) (n + n) := rfl

/-- Outer-measure formula for `cnfProb`. -/
theorem cnfProb_eq_toReal {n : ℕ} (p : unitInterval) (φ : CNF (Fin (n + n))) :
    cnfProb p φ = ((binomDist n p).toOuterMeasure {z | φ.eval z = true}).toReal := rfl

/-- Clause-list formula for `maxFormulaColl`. -/
theorem maxFormulaColl_eq_append (n : ℕ) :
    maxFormulaColl n =
      ((List.finRange (n / 2)).flatMap fun j =>
        let i₁ : Fin n := ⟨2 * j.1, by omega⟩
        let i₂ : Fin n := ⟨2 * j.1 + 1, by omega⟩
        equivCNF (Fin.castAdd n i₁, true) (Fin.castAdd n i₂, true) ++
          equivCNF (Fin.natAdd n i₁, true) (Fin.natAdd n i₂, true)) ++
        if hodd : n % 2 = 1 then
          let ilast : Fin n := ⟨n - 1, by omega⟩
          equivCNF (Fin.castAdd n ilast, true) (Fin.natAdd n ilast, true)
        else [] := rfl

/-- Maximum formula for `maxProbFormula`. -/
theorem maxProbFormula_eq_max (p : unitInterval) (n : ℕ) :
    maxProbFormula p n =
      max (cnfProb p (maxFormulaColl n)) (cnfProb p (maxFormulaNand n)) := rfl

/-- Action of `IPSymmetry.toPerm` on `Fin.castAdd n i`. -/
theorem IPSymmetry.toPerm_castAdd {n : ℕ} (g : IPSymmetry n) (i : Fin n) :
    g.toPerm (Fin.castAdd n i) =
      if g.swap i then Fin.natAdd n (g.perm i) else Fin.castAdd n (g.perm i) := by
  simp [IPSymmetry.toPerm, i.isLt]

/-- Action of `IPSymmetry.toPerm` on `Fin.natAdd n i`. -/
theorem IPSymmetry.toPerm_natAdd {n : ℕ} (g : IPSymmetry n) (i : Fin n) :
    g.toPerm (Fin.natAdd n i) =
      if g.swap i then Fin.castAdd n (g.perm i) else Fin.natAdd n (g.perm i) := by
  have hlt : ¬ n + i.1 < n := by omega
  simp only [IPSymmetry.toPerm, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, Fin.val_natAdd, hlt, ↓reduceDIte, Bool.true_xor]
  have hi : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by simp)
  rw [hi]
  cases g.swap i <;> rfl

/-- Width of a `.nand` template. -/
theorem StructuredTemplate.width_nand {n : ℕ} (hn : 1 ≤ n) :
    (StructuredTemplate.nand hn).width = 1 := rfl

/-- Width of a `.matching` template. -/
theorem StructuredTemplate.width_matching {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (pol : Fin k ⊕ Fin k → Bool) (M : TauCeti.PerfectMatching (Fin k ⊕ Fin k)) :
    (StructuredTemplate.matching k hk1 hkn pol M).width = k := rfl

/-- Width of a `.ladder` template. -/
theorem StructuredTemplate.width_ladder {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (L R : TerminalType) (xPol yPol : Fin k → Bool)
    (lTerm : Fin k ⊕ Fin k) (hlNe : lTerm ≠ Sum.inl ⟨0, by omega⟩)
    (rTerm : Fin k ⊕ Fin k) (hrNe : rTerm ≠ Sum.inr ⟨k - 1, by omega⟩) :
    (StructuredTemplate.ladder k hk2 hkn L R xPol yPol lTerm hlNe rTerm hrNe).width = k := rfl

/-- Evaluation of `templateLit` on a left coordinate `Sum.inl i`. -/
theorem templateLit_inl {n k : ℕ} (hkn : k ≤ n) (pol : Fin k ⊕ Fin k → Bool) (i : Fin k) :
    templateLit hkn pol (Sum.inl i) =
      (Fin.castAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩, pol (Sum.inl i)) := rfl

/-- Evaluation of `templateLit` on a right coordinate `Sum.inr i`. -/
theorem templateLit_inr {n k : ℕ} (hkn : k ≤ n) (pol : Fin k ⊕ Fin k → Bool) (i : Fin k) :
    templateLit hkn pol (Sum.inr i) =
      (Fin.natAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩, pol (Sum.inr i)) := rfl

/-- CNF formula of a `.nand` template. -/
theorem StructuredTemplate.toCNF_nand {n : ℕ} (hn : 1 ≤ n) :
    (StructuredTemplate.nand hn).toCNF =
      [[(Fin.castAdd n ⟨0, hn⟩, false), (Fin.natAdd n ⟨0, hn⟩, false)]] := rfl

/-- CNF formula of a `.matching` template. -/
theorem StructuredTemplate.toCNF_matching {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (pol : Fin k ⊕ Fin k → Bool) (M : TauCeti.PerfectMatching (Fin k ⊕ Fin k)) :
    (StructuredTemplate.matching k hk1 hkn pol M).toCNF =
      (List.finRange k).flatMap fun i =>
        equivCNF (templateLit hkn pol (Sum.inl i))
            (templateLit hkn pol (M.val (Sum.inl i))) ++
          equivCNF (templateLit hkn pol (Sum.inr i))
            (templateLit hkn pol (M.val (Sum.inr i))) := rfl

/-- CNF formula of a `.ladder` template. -/
theorem StructuredTemplate.toCNF_ladder {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (L R : TerminalType) (xPol yPol : Fin k → Bool)
    (lTerm : Fin k ⊕ Fin k) (hlNe : lTerm ≠ Sum.inl ⟨0, by omega⟩)
    (rTerm : Fin k ⊕ Fin k) (hrNe : rTerm ≠ Sum.inr ⟨k - 1, by omega⟩) :
    (StructuredTemplate.ladder k hk2 hkn L R xPol yPol lTerm hlNe rTerm hrNe).toCNF =
      ((List.finRange (k - 1)).flatMap fun i =>
        equivCNF
          (templateLit hkn (Sum.elim xPol yPol) (Sum.inr ⟨i.1, by omega⟩))
          (templateLit hkn (Sum.elim xPol yPol) (Sum.inl ⟨i.1 + 1, by omega⟩))) ++
        (TerminalType.rec
          (equivCNF (templateLit hkn (Sum.elim xPol yPol) (Sum.inl ⟨0, by omega⟩))
            (templateLit hkn (Sum.elim xPol yPol) lTerm))
          [[(Fin.natAdd n ⟨0, by omega⟩, false),
            (Fin.castAdd n ⟨0, by omega⟩, true)]] L) ++
        (TerminalType.rec
          (equivCNF (templateLit hkn (Sum.elim xPol yPol) (Sum.inr ⟨k - 1, by omega⟩))
            (templateLit hkn (Sum.elim xPol yPol) rTerm))
          [[(Fin.castAdd n ⟨k - 1, by omega⟩, false),
            (Fin.natAdd n ⟨k - 1, by omega⟩, true)]] R) := by
  cases L <;> cases R <;> rfl

/-- Relabeling characterization of `StructuredFormula.toCNF`. -/
theorem StructuredFormula.toCNF_eq_relabel {n : ℕ} (φ : StructuredFormula n) :
    φ.toCNF = φ.template.toCNF.relabel φ.sym.toPerm := rfl

end Papers.lipics_mfcs_2023_51
