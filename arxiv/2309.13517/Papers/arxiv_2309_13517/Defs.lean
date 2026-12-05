module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Lifting
   Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness",
   arXiv:2309.13517, https://arxiv.org/abs/2309.13517. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Core definitions for lifting theorems, information complexity, and set-disjointness

This module defines the communication models and unique-disjointness problems studied in
*Lifting Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness*
(`arXiv:2309.13517`):

- Multi-party number-in-hand (NIH) deterministic communication protocols (`NIHProtocol`),
  their leaf rectangles (`NIHProtocol.leaf`, `NIHProtocol.leafRect`), and public-coin
  randomized NIH protocols (`NIHPublicCoin`) instantiating `Cslib.RandomizedCost` for
  Yao's averaging principle and majority error amplification.
- Multi-party unique-disjointness `k-UDISJ` on a coordinate subset `I` (`kNoInstances`,
  `kYesInstancesAt`, `kYesInstances`, `kUDISJRel`, `kUDISJFun`), corresponding to
  Section 3 (`kdeter.tex`, Definition `def: kdisj`).
- Two-party `s`-sparse unique-disjointness `s-UDISJ` (`sUDISJNo`, `sUDISJYes`, `sUDISJRel`)
  and `s`-unique-equality `s-UEQUAL` (`sUEQUALNo`, `sUEQUALYes`, `sUEQUALRel`), together with
  the canonical reduction from `s-UEQUAL` to `s-UDISJ` (Section 5, `deterministic.tex`).
-/

public section

namespace Papers.arxiv_2309_13517

open Cslib Cslib.Communication Finset

/-! ## Multi-party number-in-hand communication protocols -/

universe u v w

/-- A deterministic multi-party number-in-hand (NIH) communication protocol for players indexed
by `ι` with private inputs `X j` and output in `Z`. Each internal node is owned by a player `j`
who broadcasts one bit depending only on their private input `x j`. -/
inductive NIHProtocol {ι : Type u} (X : ι → Type v) (Z : Type w) : Type (max u v w) where
  /-- Leaf terminating with output `z`. -/
  | output (z : Z)
  /-- Player `j` broadcasts `send (x j)` and the protocol branches to `ifFalse` or `ifTrue`. -/
  | speak (j : ι) (send : X j → Bool) (ifFalse ifTrue : NIHProtocol X Z)

namespace NIHProtocol

variable {ι : Type u} {X : ι → Type v} {Z Z' : Type w}

/-- The output of an NIH protocol on input tuple `x : ∀ j, X j`. -/
def run : NIHProtocol X Z → (∀ j, X j) → Z
  | output z, _ => z
  | speak j send p₀ p₁, x => cond (send (x j)) (p₁.run x) (p₀.run x)

/-- Worst-case number of bits broadcast (tree depth). -/
def depth : NIHProtocol X Z → ℕ
  | output _ => 0
  | speak _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Number of leaves of an NIH protocol tree. Exposed so `Fin p.leafCount` reduces structurally. -/
@[expose] def leafCount : NIHProtocol X Z → ℕ
  | output _ => 1
  | speak _ _ p₀ p₁ => p₀.leafCount + p₁.leafCount

/-- The leaf index reached on input `x`, ordered left-to-right. -/
def leaf : (p : NIHProtocol X Z) → (∀ j, X j) → Fin p.leafCount
  | output _, _ => ⟨0, Nat.one_pos⟩
  | speak j send p₀ p₁, x =>
    cond (send (x j)) (Fin.natAdd p₀.leafCount (p₁.leaf x))
      (Fin.castAdd p₁.leafCount (p₀.leaf x))

/-- Output label attached to each leaf. -/
def leafOutput : (p : NIHProtocol X Z) → Fin p.leafCount → Z
  | output z => fun _ ↦ z
  | speak _ _ p₀ p₁ => Fin.append p₀.leafOutput p₁.leafOutput

/-- The `j`-th player's side of the combinatorial rectangle corresponding to leaf `ℓ`. -/
def leafSide [DecidableEq ι] : (p : NIHProtocol X Z) → Fin p.leafCount → (j : ι) → Set (X j)
  | output _ => fun _ _ ↦ Set.univ
  | speak r send p₀ p₁ =>
    Fin.append
      (fun ℓ j ↦ (if h : j = r then {a | send (h ▸ a) = false} else Set.univ) ∩ p₀.leafSide ℓ j)
      (fun ℓ j ↦ (if h : j = r then {a | send (h ▸ a) = true} else Set.univ) ∩ p₁.leafSide ℓ j)

@[simp] theorem run_output (z : Z) (x : ∀ j, X j) :
    (output z : NIHProtocol X Z).run x = z := by rw [run]

@[simp] theorem run_speak (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z)
    (x : ∀ i, X i) :
    (speak j send p₀ p₁).run x = cond (send (x j)) (p₁.run x) (p₀.run x) := by rw [run]

@[simp] theorem depth_output (z : Z) : (output z : NIHProtocol X Z).depth = 0 := by rw [depth]

@[simp] theorem depth_speak (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z) :
    (speak j send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := by rw [depth]

@[simp] theorem leafCount_output (z : Z) : (output z : NIHProtocol X Z).leafCount = 1 := rfl

@[simp] theorem leafCount_speak (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z) :
    (speak j send p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := rfl

@[simp] theorem leaf_output (z : Z) (x : ∀ j, X j) :
    (output z : NIHProtocol X Z).leaf x = ⟨0, Nat.one_pos⟩ := by rw [leaf]

@[simp] theorem leaf_speak (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z)
    (x : ∀ i, X i) :
    (speak j send p₀ p₁).leaf x =
      cond (send (x j)) (Fin.natAdd p₀.leafCount (p₁.leaf x))
        (Fin.castAdd p₁.leafCount (p₀.leaf x)) := by
  rw [leaf]
  cases send (x j) <;> rfl

@[simp] theorem leafOutput_output (z : Z) (ℓ : Fin (output z : NIHProtocol X Z).leafCount) :
    (output z : NIHProtocol X Z).leafOutput ℓ = z := by rw [leafOutput]

@[simp] theorem leafOutput_speak_castAdd (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z)
    (ℓ : Fin p₀.leafCount) :
    (speak j send p₀ p₁).leafOutput (Fin.castAdd p₁.leafCount ℓ) = p₀.leafOutput ℓ :=
  Fin.append_left _ _ ℓ

@[simp] theorem leafOutput_speak_natAdd (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z)
    (ℓ : Fin p₁.leafCount) :
    (speak j send p₀ p₁).leafOutput (Fin.natAdd p₀.leafCount ℓ) = p₁.leafOutput ℓ :=
  Fin.append_right _ _ ℓ

/-- Every NIH protocol has at least one leaf. -/
theorem leafCount_pos (p : NIHProtocol X Z) : 0 < p.leafCount := by
  induction p with
  | output _ => exact Nat.one_pos
  | speak _ _ _ _ ih₀ _ => exact Nat.add_pos_left ih₀ _

/-- An NIH protocol of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (p : NIHProtocol X Z) : p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp
  | speak _ _ _ _ ih₀ ih₁ => exact Nat.add_le_two_pow_max_succ ih₀ ih₁

/-- An input reaches leaf `ℓ` if and only if every player's component lies in `leafSide ℓ`. -/
theorem leaf_eq_iff [DecidableEq ι] {p : NIHProtocol X Z} {x : ∀ j, X j}
    {ℓ : Fin p.leafCount} :
    p.leaf x = ℓ ↔ ∀ j, x j ∈ p.leafSide ℓ j := by
  induction p with
  | output _ =>
    simp only [leaf, leafSide, Set.mem_univ, implies_true, iff_true]
    exact Subsingleton.elim (α := Fin 1) _ _
  | speak r send p₀ p₁ ih₀ ih₁ =>
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) ℓ
    · have hside : (speak r send p₀ p₁).leafSide (Fin.castAdd p₁.leafCount i) =
          fun j ↦ (if h : j = r then {a | send (h ▸ a) = false} else Set.univ) ∩
            p₀.leafSide i j := Fin.append_left _ _ i
      rw [hside]
      cases h : send (x r)
      · rw [leaf_speak, h, Bool.cond_false]
        refine ⟨fun heq j ↦ ⟨?_, (ih₀.mp (Fin.castAdd_injective _ _ heq)) j⟩,
          fun hall ↦ congrArg (Fin.castAdd p₁.leafCount) (ih₀.mpr fun j ↦ (hall j).2)⟩
        split_ifs with hj
        · subst hj; simpa using h
        · trivial
      · rw [leaf_speak, h, Bool.cond_true]
        have hne : Fin.natAdd p₀.leafCount (p₁.leaf x) ≠ Fin.castAdd p₁.leafCount i :=
          fun heq ↦ by
            have hv := congrArg Fin.val heq
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
        refine ⟨fun heq ↦ (hne heq).elim, fun hall ↦ ?_⟩
        have hr : send (x r) = false := by
          have := (hall r).1
          simpa using this
        rw [h] at hr
        exact False.elim (Bool.noConfusion hr)
    · have hside : (speak r send p₀ p₁).leafSide (Fin.natAdd p₀.leafCount i) =
          fun j ↦ (if h : j = r then {a | send (h ▸ a) = true} else Set.univ) ∩
            p₁.leafSide i j := Fin.append_right _ _ i
      rw [hside]
      cases h : send (x r)
      · rw [leaf_speak, h, Bool.cond_false]
        have hne : Fin.castAdd p₁.leafCount (p₀.leaf x) ≠ Fin.natAdd p₀.leafCount i :=
          fun heq ↦ by
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
        refine ⟨fun heq ↦ (hne heq).elim, fun hall ↦ ?_⟩
        have hr : send (x r) = true := by
          have := (hall r).1
          simpa using this
        rw [h] at hr
        exact False.elim (Bool.noConfusion hr)
      · rw [leaf_speak, h, Bool.cond_true]
        refine ⟨fun heq j ↦ ⟨?_, (ih₁.mp (Fin.natAdd_injective _ _ heq)) j⟩,
          fun hall ↦ congrArg (Fin.natAdd p₀.leafCount) (ih₁.mpr fun j ↦ (hall j).2)⟩
        split_ifs with hj
        · subst hj; simpa using h
        · trivial

/-- The output of `p` on `x` is the label of the leaf `p.leaf x`. -/
theorem run_eq_leafOutput_leaf (p : NIHProtocol X Z) (x : ∀ j, X j) :
    p.run x = p.leafOutput (p.leaf x) := by
  induction p with
  | output _ => rfl
  | speak j send p₀ p₁ ih₀ ih₁ =>
    cases h : send (x j) <;> simp [h, ih₀, ih₁]

/-- Every leaf rectangle is monochromatic under `p.run`. -/
theorem run_eq_leafOutput [DecidableEq ι] {p : NIHProtocol X Z} {x : ∀ j, X j}
    {ℓ : Fin p.leafCount} (hx : ∀ j, x j ∈ p.leafSide ℓ j) :
    p.run x = p.leafOutput ℓ := by
  rw [run_eq_leafOutput_leaf, leaf_eq_iff.mpr hx]

/-- Sequential composition of NIH protocols. -/
def bind : NIHProtocol X Z → (Z → NIHProtocol X Z') → NIHProtocol X Z'
  | output z, cont => cont z
  | speak j send p₀ p₁, cont => speak j send (p₀.bind cont) (p₁.bind cont)

/-- Run `m` NIH protocols sequentially and combine their outputs via `combine`. -/
def runAll : {m : ℕ} → (Fin m → NIHProtocol X Z) → ((Fin m → Z) → Z') → NIHProtocol X Z'
  | 0, _, combine => output (combine Fin.elim0)
  | _ + 1, ps, combine =>
    (ps 0).bind fun z₀ ↦ runAll (fun t ↦ ps t.succ) fun rest ↦ combine (Fin.cons z₀ rest)

theorem run_bind (p : NIHProtocol X Z) (cont : Z → NIHProtocol X Z') (x : ∀ j, X j) :
    (p.bind cont).run x = (cont (p.run x)).run x := by
  induction p with
  | output z => rfl
  | speak j send p₀ p₁ ih₀ ih₁ =>
    cases h : send (x j) <;> simp [bind, h, ih₀, ih₁]

theorem depth_bind_le (p : NIHProtocol X Z) (cont : Z → NIHProtocol X Z') {d : ℕ}
    (hd : ∀ z, (cont z).depth ≤ d) :
    (p.bind cont).depth ≤ p.depth + d := by
  induction p with
  | output z => simpa [bind] using hd z
  | speak j send p₀ p₁ ih₀ ih₁ =>
    simp only [bind, depth_speak]
    omega

/-- Running `runAll ps combine` evaluates each protocol on `x` and applies `combine`. -/
theorem run_runAll : ∀ {m : ℕ} (ps : Fin m → NIHProtocol X Z) (combine : (Fin m → Z) → Z')
    (x : ∀ j, X j), (runAll ps combine).run x = combine fun t ↦ (ps t).run x
  | 0, _, combine, _ => congrArg combine (Subsingleton.elim _ _)
  | _ + 1, ps, combine, x => by
    simp only [runAll, run_bind, run_runAll]
    congr 1
    funext t
    refine Fin.cases rfl (fun _ ↦ rfl) t

/-- The depth of `runAll ps combine` is at most the sum of the component depths. -/
theorem depth_runAll_le : ∀ {m : ℕ} (ps : Fin m → NIHProtocol X Z) (combine : (Fin m → Z) → Z'),
    (runAll ps combine).depth ≤ ∑ t, (ps t).depth
  | 0, _, _ => by simp [runAll]
  | _ + 1, ps, combine => by
    rw [Fin.sum_univ_succ]
    exact depth_bind_le (ps 0) _ fun z₀ ↦ depth_runAll_le (fun t ↦ ps t.succ) _

/-- If every protocol in `ps` has depth at most `d`, then `runAll ps combine` has depth at most
`m * d`. -/
theorem depth_runAll_le_mul {m d : ℕ} {ps : Fin m → NIHProtocol X Z}
    (combine : (Fin m → Z) → Z') (h : ∀ t, (ps t).depth ≤ d) :
    (runAll ps combine).depth ≤ m * d :=
  (depth_runAll_le ps combine).trans <|
    calc ∑ t, (ps t).depth ≤ ∑ _ : Fin m, d := Finset.sum_le_sum fun t _ ↦ h t
      _ = m * d := by simp

/-- A deterministic NIH protocol solves relation `R` on promise set `A`. -/
def Solves (p : NIHProtocol X Z) (R : (∀ j, X j) → Z → Prop) (A : Set (∀ j, X j)) : Prop :=
  ∀ x ∈ A, R x (p.run x)

theorem solves_iff {p : NIHProtocol X Z} {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)} :
    p.Solves R A ↔ ∀ x ∈ A, R x (p.run x) := by rw [Solves]

theorem solves_apply {p : NIHProtocol X Z} {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)}
    (hp : p.Solves R A) {x : ∀ j, X j} (hx : x ∈ A) : R x (p.run x) :=
  solves_iff.mp hp x hx

/-- Deterministic NIH communication complexity of relation `R` on promise set `A`. -/
noncomputable def ecomplexity (R : (∀ j, X j) → Z → Prop) (A : Set (∀ j, X j)) : ℕ∞ :=
  ⨅ p : {p : NIHProtocol X Z // p.Solves R A}, (p.1.depth : ℕ∞)

/-- Lower bounds on NIH deterministic communication complexity reduce to bounding the depth
of every solving protocol. -/
theorem le_ecomplexity_iff {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)} {d : ℕ∞} :
    d ≤ ecomplexity R A ↔ ∀ p : NIHProtocol X Z, p.Solves R A → d ≤ p.depth :=
  ENat.le_iInf_subtype_natCast_iff

/-- Deterministic NIH protocols as a `Cslib.RandomizedCost` model. -/
def randomizedCost (X : ι → Type v) (Z : Type w) :
    RandomizedCost (NIHProtocol X Z) (∀ j, X j) Z where
  eval := NIHProtocol.run
  cost := NIHProtocol.depth

/-- Distributional error of a deterministic NIH protocol on input distribution `ν`. -/
noncomputable def distributionalError (p : NIHProtocol X Z) (ν : PMF (∀ j, X j))
    (R : (∀ j, X j) → Z → Prop) : ℝ :=
  (randomizedCost X Z).distributionalError p ν R

theorem distributionalError_eq (p : NIHProtocol X Z) (ν : PMF (∀ j, X j))
    (R : (∀ j, X j) → Z → Prop) :
    p.distributionalError ν R = (ν.toOuterMeasure {x | ¬R x (p.run x)}).toReal := by
  rw [distributionalError, RandomizedCost.distributionalError, randomizedCost,
    Probability.PMF.errorProb]

/-- Distributional NIH communication complexity under input distribution `ν`. -/
noncomputable def distributionalComplexity (ε : ℝ) (R : (∀ j, X j) → Z → Prop)
    (ν : PMF (∀ j, X j)) : ℕ∞ :=
  (randomizedCost X Z).distributionalComplexity ε R ν

theorem le_distributionalComplexity_iff {ε : ℝ} {R : (∀ j, X j) → Z → Prop}
    {ν : PMF (∀ j, X j)} {d : ℕ∞} :
    d ≤ distributionalComplexity ε R ν ↔
      ∀ p : NIHProtocol X Z, p.distributionalError ν R ≤ ε → d ≤ p.depth :=
  RandomizedCost.le_distributionalComplexity_iff

end NIHProtocol

/-- A public-coin randomized NIH protocol is a distribution over deterministic NIH protocols. -/
abbrev NIHPublicCoin {ι : Type u} (X : ι → Type v) (Z : Type w) : Type (max u v w) :=
  PMF (NIHProtocol X Z)

namespace NIHPublicCoin

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- Worst-case communication depth of a public-coin NIH protocol. -/
noncomputable def depth (μ : NIHPublicCoin X Z) : ℕ∞ :=
  Probability.PMF.maxCost NIHProtocol.depth μ

/-- Per-input error probability of a public-coin NIH protocol. -/
noncomputable def errorProb (μ : NIHPublicCoin X Z) (R : (∀ j, X j) → Z → Prop)
    (x : ∀ j, X j) : ℝ :=
  (NIHProtocol.randomizedCost X Z).errorProb μ R x

/-- A public-coin NIH protocol solves `R` on promise set `A` with error at most `ε`. -/
def Solves (μ : NIHPublicCoin X Z) (ε : ℝ) (R : (∀ j, X j) → Z → Prop)
    (A : Set (∀ j, X j)) : Prop :=
  (NIHProtocol.randomizedCost X Z).Solves μ ε R A

/-- Public-coin randomized NIH communication complexity of `R` on promise set `A` with error `ε`. -/
noncomputable def ecomplexity (ε : ℝ) (R : (∀ j, X j) → Z → Prop) (A : Set (∀ j, X j)) : ℕ∞ :=
  (NIHProtocol.randomizedCost X Z).ecomplexity ε R A

/-- Yao's averaging principle for public-coin NIH protocols: distributional complexity under any
distribution supported on `A` lower-bounds public-coin communication complexity on `A`. -/
theorem distributionalComplexity_le_ecomplexity {ε : ℝ} {R : (∀ j, X j) → Z → Prop}
    {A : Set (∀ j, X j)} {ν : PMF (∀ j, X j)} (hν : ∀ x ∈ ν.support, x ∈ A) :
    NIHProtocol.distributionalComplexity ε R ν ≤ ecomplexity ε R A :=
  RandomizedCost.distributionalComplexity_le_ecomplexity hν

/-- Majority error amplification for Boolean public-coin NIH protocols: reducing error `ε ≤ 1 / 2`
to `(4 * ε * (1 - ε)) ^ r` multiplies complexity by at most `2 * r`. -/
theorem ecomplexity_le_two_mul_mul {ε : ℝ} {f : (∀ j, X j) → Bool} {A : Set (∀ j, X j)}
    (hε : ε ≤ 1 / 2) (r : ℕ) :
    ecomplexity ((4 * ε * (1 - ε)) ^ r) (fun x b ↦ f x = b) A ≤
      2 * r * ecomplexity ε (fun x b ↦ f x = b) A :=
  @RandomizedCost.ecomplexity_le_two_mul_mul _ _ (NIHProtocol.randomizedCost X Bool)
    NIHProtocol.runAll f A ε NIHProtocol.run_runAll
    (fun h ↦ NIHProtocol.depth_runAll_le_mul _ h)
    ⟨.output true, @NIHProtocol.depth_output _ X Bool true⟩ hε r

/-- Error monotonicity: larger error budget cannot increase public-coin NIH complexity. -/
theorem ecomplexity_anti {ε ε' : ℝ} {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)}
    (hε : ε ≤ ε') :
    ecomplexity ε' R A ≤ ecomplexity ε R A :=
  RandomizedCost.ecomplexity_anti hε

/-- Any deterministic NIH protocol solving `R` on `A` gives an upper bound on `ecomplexity ε` for
any `0 ≤ ε`. -/
theorem ecomplexity_le_depth_of_solves {p : NIHProtocol X Z} {ε : ℝ}
    {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)} (hp : p.Solves R A) (hε : 0 ≤ ε) :
    ecomplexity ε R A ≤ p.depth := by
  have hsol : (NIHProtocol.randomizedCost X Z).Solves (PMF.pure p) ε R A :=
    RandomizedCost.solves_pure (fun x hx ↦ NIHProtocol.solves_apply hp hx) hε
  exact (RandomizedCost.ecomplexity_le_maxCost hsol).trans (by
    rw [Probability.PMF.maxCost_pure]; rfl)

end NIHPublicCoin

/-! ## Multi-party unique-disjointness (`k-UDISJ`) -/

section KUDISJ

/-- Number of parties holding `true` at coordinate `i` in a `k`-party Boolean input tuple `x`. -/
def coordOnes {ι : Type*} {k : ℕ} (x : Fin k → ι → Bool) (i : ι) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ x j i = true).card

theorem coordOnes_eq {ι : Type*} {k : ℕ} (x : Fin k → ι → Bool) (i : ι) :
    coordOnes x i = (Finset.univ.filter fun j : Fin k ↦ x j i = true).card := by rw [coordOnes]

/-- `No` instances `D₀^I` of `k-UDISJ` on coordinate set `I`: at every coordinate `i ∈ I`, at
most one party holds `1`. -/
def kNoInstances (k : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : Finset (Fin k → I → Bool) :=
  Finset.univ.filter fun x ↦ ∀ i : I, coordOnes x i ≤ 1

/-- `Yes` instances `D_i^I` of `k-UDISJ` witnessed at coordinate `i`: all `k` parties hold `1` at
`i`, and at most one party holds `1` at every other coordinate `i' ≠ i`. -/
def kYesInstancesAt (k : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    Finset (Fin k → I → Bool) :=
  Finset.univ.filter fun x ↦ (∀ j : Fin k, x j i = true) ∧ ∀ i' : I, i' ≠ i → coordOnes x i' ≤ 1

/-- `Yes` instances `D_*^I` of `k-UDISJ` on coordinate set `I`: there is a coordinate `i` where
all `k` parties hold `1`, and at most one party holds `1` at every other coordinate. -/
def kYesInstances (k : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : Finset (Fin k → I → Bool) :=
  Finset.univ.filter fun x ↦
    ∃ i : I, (∀ j : Fin k, x j i = true) ∧ ∀ i' : I, i' ≠ i → coordOnes x i' ≤ 1

/-- Membership characterization for `kNoInstances`. -/
theorem mem_kNoInstances {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {x : Fin k → I → Bool} :
    x ∈ kNoInstances k I ↔ ∀ i : I, coordOnes x i ≤ 1 := by
  simp only [kNoInstances, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `kYesInstancesAt`. -/
theorem mem_kYesInstancesAt {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {i : I}
    {x : Fin k → I → Bool} :
    x ∈ kYesInstancesAt k i ↔
      (∀ j : Fin k, x j i = true) ∧ ∀ i' : I, i' ≠ i → coordOnes x i' ≤ 1 := by
  simp only [kYesInstancesAt, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `kYesInstances`. -/
theorem mem_kYesInstances {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {x : Fin k → I → Bool} :
    x ∈ kYesInstances k I ↔ ∃ i : I, x ∈ kYesInstancesAt k i := by
  simp only [kYesInstances, mem_kYesInstancesAt, Finset.mem_filter, Finset.mem_univ, true_and]

/-- If all `k` parties hold `1` at `i`, then `coordOnes x i = k`. -/
theorem coordOnes_eq_of_forall_true {k : ℕ} {I : Type*} {x : Fin k → I → Bool}
    {i : I} (h : ∀ j : Fin k, x j i = true) :
    coordOnes x i = k := by
  simp only [coordOnes, Finset.filter_eq_self.mpr fun j _ ↦ h j, Finset.card_univ,
    Fintype.card_fin]

/-- For `k ≥ 2`, `D₀^I` and `D_*^I` are disjoint. -/
theorem disjoint_kNoInstances_kYesInstances {k : ℕ} (hk : 2 ≤ k) (I : Type*) [Fintype I]
    [DecidableEq I] :
    Disjoint (kNoInstances k I) (kYesInstances k I) := by
  rw [Finset.disjoint_left]
  intro x hx0 hxs
  obtain ⟨i, hi⟩ := mem_kYesInstances.mp hxs
  have hle := mem_kNoInstances.mp hx0 i
  have heq := coordOnes_eq_of_forall_true (mem_kYesInstancesAt.mp hi).1
  omega

/-- For `k ≥ 2`, the `D_i^I` slices are pairwise disjoint. -/
theorem disjoint_kYesInstancesAt {k : ℕ} (hk : 2 ≤ k) {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) :
    Disjoint (kYesInstancesAt k i₁) (kYesInstancesAt k i₂) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  have hle := (mem_kYesInstancesAt.mp h1).2 i₂ hne.symm
  have heq := coordOnes_eq_of_forall_true (mem_kYesInstancesAt.mp h2).1
  omega

/-- The single-coordinate `no` configurations: Boolean `k`-vectors of weight at most `1`. -/
private def oneCoordNo (k : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun v ↦ (Finset.univ.filter fun j : Fin k ↦ v j = true).card ≤ 1

private theorem card_oneCoordNo (k : ℕ) : (oneCoordNo k).card = k + 1 := by
  classical
  let e : Option (Fin k) → (Fin k → Bool) := fun o j ↦ match o with
    | none => false
    | some m => decide (j = m)
  have hcard : (oneCoordNo k).card = (Finset.univ : Finset (Option (Fin k))).card := by
    refine (Finset.card_bij (fun o _ ↦ e o) ?_ ?_ ?_).symm
    · intro o _
      simp only [oneCoordNo, Finset.mem_filter, Finset.mem_univ, true_and, e]
      cases o with
      | none => simp
      | some m =>
        have hflt : (Finset.univ.filter fun j : Fin k ↦ decide (j = m) = true) = {m} := by
          ext j; simp
        rw [hflt]; simp
    · intro o₁ _ o₂ _ heq
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some m =>
          have h := congrFun heq m
          simp [e] at h
      | some m₁ =>
        cases o₂ with
        | none =>
          have h := congrFun heq m₁
          simp [e] at h
        | some m₂ =>
          have h := congrFun heq m₁
          have hm : m₁ = m₂ := by simpa [e] using h
          exact congrArg some hm
    · intro v hv
      simp only [oneCoordNo, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      set s := Finset.univ.filter fun j : Fin k ↦ v j = true
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with h0 | h1
      · refine ⟨none, Finset.mem_univ _, funext fun j ↦ ?_⟩
        have hfalse : v j ≠ true := fun htrue ↦ by
          have : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩
          rw [Finset.card_eq_zero.mp h0] at this
          exact Finset.notMem_empty j this
        cases hvj : v j <;> simp_all [e]
      · obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
        refine ⟨some m, Finset.mem_univ _, funext fun j ↦ ?_⟩
        by_cases hjm : j = m
        · subst hjm
          have : j ∈ s := by rw [hm]; exact Finset.mem_singleton_self j
          simpa [e] using (Finset.mem_filter.mp this).2.symm
        · have : j ∉ s := by rw [hm]; exact Finset.notMem_singleton.mpr hjm
          have hfalse : v j ≠ true :=
            fun htrue ↦ this (Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩)
          cases hvj : v j <;> simp_all [e]
  rw [hcard, Finset.card_univ, Fintype.card_option, Fintype.card_fin]

/-- Exact cardinality of `D₀^I`: `|D₀^I| = (k + 1) ^ |I|`. -/
theorem card_kNoInstances (k : ℕ) (I : Type*) [Fintype I] [DecidableEq I] :
    (kNoInstances k I).card = (k + 1) ^ Fintype.card I := by
  classical
  have hbij : (kNoInstances k I).card =
      (Fintype.piFinset fun _ : I ↦ oneCoordNo k).card := by
    refine Finset.card_bij (fun x _ i j ↦ x j i) ?_ ?_ ?_
    · intro x hx
      rw [Fintype.mem_piFinset]
      intro i
      simpa [oneCoordNo, coordOnes] using mem_kNoInstances.mp hx i
    · intro x₁ _ x₂ _ heq
      funext j i
      exact congrFun (congrFun heq i) j
    · intro y hy
      refine ⟨fun j i ↦ y i j, ?_, rfl⟩
      rw [mem_kNoInstances]
      intro i
      have hi := Fintype.mem_piFinset.mp hy i
      simpa [oneCoordNo, coordOnes] using hi
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_oneCoordNo]

/-- Promise set `D₀ ∪ D_*` of `k-UDISJ` on `Fin n`. -/
def kUDISJDomain (k n : ℕ) : Set (Fin k → Fin n → Bool) :=
  (kNoInstances k (Fin n) : Set _) ∪ (kYesInstances k (Fin n) : Set _)

theorem mem_kUDISJDomain_iff {k n : ℕ} {x : Fin k → Fin n → Bool} :
    x ∈ kUDISJDomain k n ↔ x ∈ kNoInstances k (Fin n) ∨ x ∈ kYesInstances k (Fin n) := by
  rw [kUDISJDomain]; rfl

/-- Target Boolean function of `k-UDISJ`: `false` on `D₀`, `true` on `D_*`. -/
def kUDISJFun (k n : ℕ) (x : Fin k → Fin n → Bool) : Bool :=
  decide (x ∈ kYesInstances k (Fin n))

/-- Relation formulation of `k-UDISJ` on `Fin n`: `false` on `D₀` and `true` on `D_*`. -/
def kUDISJRel (k n : ℕ) (x : Fin k → Fin n → Bool) (b : Bool) : Prop :=
  kUDISJFun k n x = b

theorem kUDISJRel_iff {k n : ℕ} {x : Fin k → Fin n → Bool} {b : Bool} :
    kUDISJRel k n x b ↔ kUDISJFun k n x = b := by rw [kUDISJRel]

/-- On `D₀`, `kUDISJFun` evaluates to `false` (for `k ≥ 2`). -/
theorem kUDISJFun_eq_false {k n : ℕ} (hk : 2 ≤ k) {x : Fin k → Fin n → Bool}
    (hx : x ∈ kNoInstances k (Fin n)) :
    kUDISJFun k n x = false := by
  simp only [kUDISJFun, decide_eq_false_iff_not]
  exact Finset.disjoint_left.mp (disjoint_kNoInstances_kYesInstances hk (Fin n)) hx

/-- On `D_*`, `kUDISJFun` evaluates to `true`. -/
theorem kUDISJFun_eq_true {k n : ℕ} {x : Fin k → Fin n → Bool}
    (hx : x ∈ kYesInstances k (Fin n)) :
    kUDISJFun k n x = true := by
  simp only [kUDISJFun, decide_eq_true_eq]
  exact hx

end KUDISJ

/-! ## Two-party sparse unique-disjointness (`s-UDISJ`) and unique-equality (`s-UEQUAL`) -/

section SparseDisj

/-- Hamming weight of a Boolean string `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).card

theorem hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  rw [hammingWeight]

/-- `s`-sparse Boolean strings in `{0, 1}^n` (weight at most `s`). -/
def sparseStrings (s n : ℕ) : Set (Fin n → Bool) :=
  {x | hammingWeight x ≤ s}

/-- `No` instances `D₀^(s)` of `s-UDISJ`: pairs of `s`-sparse strings with disjoint supports. -/
def sUDISJNo (s n : ℕ) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {p | hammingWeight p.1 ≤ s ∧ hammingWeight p.2 ≤ s ∧ ∀ i : Fin n, ¬(p.1 i = true ∧ p.2 i = true)}

/-- `Yes` instances `D_*^(s)` of `s-UDISJ`: pairs of `s`-sparse strings intersecting at a unique
coordinate. -/
def sUDISJYes (s n : ℕ) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {p | hammingWeight p.1 ≤ s ∧ hammingWeight p.2 ≤ s ∧
    ∃ ℓ : Fin n, (p.1 ℓ = true ∧ p.2 ℓ = true) ∧
      ∀ i : Fin n, i ≠ ℓ → ¬(p.1 i = true ∧ p.2 i = true)}

/-- Promise relation for `s-UDISJ` on `sparseStrings s n × sparseStrings s n`: `false` is required
on `D₀^(s)` and `true` on `D_*^(s)` (unconstrained outside the promise). -/
def sUDISJRel (s n : ℕ) (x y : Fin n → Bool) (b : Bool) : Prop :=
  ((x, y) ∈ sUDISJNo s n → b = false) ∧ ((x, y) ∈ sUDISJYes s n → b = true)

/-- `No` instances `B₀^(s)` of `s-UEQUAL` on alphabet `B`: coordinatewise distinct tuples. -/
def sUEQUALNo (s : ℕ) (B : Type*) : Set ((Fin s → B) × (Fin s → B)) :=
  {p | ∀ i : Fin s, p.1 i ≠ p.2 i}

/-- `Yes` instances `B_*^(s)` of `s-UEQUAL` on alphabet `B`: tuples agreeing at a unique
coordinate. -/
def sUEQUALYes (s : ℕ) (B : Type*) : Set ((Fin s → B) × (Fin s → B)) :=
  {p | ∃ ℓ : Fin s, p.1 ℓ = p.2 ℓ ∧ ∀ i : Fin s, i ≠ ℓ → p.1 i ≠ p.2 i}

/-- Promise relation for `s-UEQUAL` on `B^s × B^s`: `false` on `B₀^(s)` and `true` on `B_*^(s)`. -/
def sUEQUALRel (s : ℕ) (B : Type*) (x y : Fin s → B) (b : Bool) : Prop :=
  ((x, y) ∈ sUEQUALNo s B → b = false) ∧ ((x, y) ∈ sUEQUALYes s B → b = true)

theorem mem_sparseStrings_iff {s n : ℕ} {x : Fin n → Bool} :
    x ∈ sparseStrings s n ↔ hammingWeight x ≤ s := by rw [sparseStrings]; rfl

theorem mem_sUDISJNo_iff {s n : ℕ} {p : (Fin n → Bool) × (Fin n → Bool)} :
    p ∈ sUDISJNo s n ↔
      hammingWeight p.1 ≤ s ∧ hammingWeight p.2 ≤ s ∧
        ∀ i : Fin n, ¬(p.1 i = true ∧ p.2 i = true) := by rw [sUDISJNo]; rfl

theorem mem_sUDISJYes_iff {s n : ℕ} {p : (Fin n → Bool) × (Fin n → Bool)} :
    p ∈ sUDISJYes s n ↔
      hammingWeight p.1 ≤ s ∧ hammingWeight p.2 ≤ s ∧
        ∃ ℓ : Fin n, (p.1 ℓ = true ∧ p.2 ℓ = true) ∧
          ∀ i : Fin n, i ≠ ℓ → ¬(p.1 i = true ∧ p.2 i = true) := by rw [sUDISJYes]; rfl

theorem sUDISJRel_iff {s n : ℕ} {x y : Fin n → Bool} {b : Bool} :
    sUDISJRel s n x y b ↔
      ((x, y) ∈ sUDISJNo s n → b = false) ∧ ((x, y) ∈ sUDISJYes s n → b = true) := by
  rw [sUDISJRel]

theorem mem_sUEQUALNo_iff {s : ℕ} {B : Type*} {p : (Fin s → B) × (Fin s → B)} :
    p ∈ sUEQUALNo s B ↔ ∀ i : Fin s, p.1 i ≠ p.2 i := by rw [sUEQUALNo]; rfl

theorem mem_sUEQUALYes_iff {s : ℕ} {B : Type*} {p : (Fin s → B) × (Fin s → B)} :
    p ∈ sUEQUALYes s B ↔
      ∃ ℓ : Fin s, p.1 ℓ = p.2 ℓ ∧ ∀ i : Fin s, i ≠ ℓ → p.1 i ≠ p.2 i := by rw [sUEQUALYes]; rfl

theorem sUEQUALRel_iff {s : ℕ} {B : Type*} {x y : Fin s → B} {b : Bool} :
    sUEQUALRel s B x y b ↔
      ((x, y) ∈ sUEQUALNo s B → b = false) ∧ ((x, y) ∈ sUEQUALYes s B → b = true) := by
  rw [sUEQUALRel]

/-- Canonical blockwise one-hot embedding `Fin s → Fin b` into `Fin n → Bool` when `s * b ≤ n`. -/
def embedUEQUAL {s b n : ℕ} (_h : s * b ≤ n) (x : Fin s → Fin b) : Fin n → Bool :=
  fun k ↦
    if hk : k.val < s * b then
      decide (x ⟨k.val / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ =
        ⟨k.val % b, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hb ↦ by simp [hb] at hk)⟩)
    else false

private theorem embedUEQUAL_at {s b n : ℕ} (h : s * b ≤ n) (x : Fin s → Fin b)
    (i : Fin s) (v : Fin b) :
    embedUEQUAL h x ⟨i.val * b + v.val, by
      have h1 : i.val * b + v.val < (i.val + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left v.isLt _
      have h2 : (i.val + 1) * b ≤ s * b := Nat.mul_le_mul_right b i.isLt
      omega⟩ = decide (x i = v) := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by have := v.isLt; omega
  have hlt : i.val * b + v.val < s * b := by
    have h1 : i.val * b + v.val < (i.val + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left v.isLt _
    have h2 : (i.val + 1) * b ≤ s * b := Nat.mul_le_mul_right b i.isLt
    omega
  simp only [embedUEQUAL, hlt, dite_true]
  have h1 :
      (⟨(i.val * b + v.val) / b, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b s]; exact hlt)⟩ :
        Fin s) = i := by
    apply Fin.ext
    change (i.val * b + v.val) / b = i.val
    rw [Nat.mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have h2 : (⟨(i.val * b + v.val) % b, Nat.mod_lt _ hb⟩ : Fin b) = v := by
    apply Fin.ext
    change (i.val * b + v.val) % b = v.val
    rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  rw [h1, h2]

/-- The blockwise embedding maps every tuple `x : Fin s → Fin b` to a string of weight `s`. -/
theorem hammingWeight_embedUEQUAL {s b n : ℕ} (h : s * b ≤ n) (x : Fin s → Fin b) :
    hammingWeight (embedUEQUAL h x) = s := by
  by_cases hb : b = 0
  · subst hb
    by_cases hs : s = 0
    · subst hs
      simp [hammingWeight, embedUEQUAL]
    · exact False.elim (Fin.elim0 (x ⟨0, Nat.pos_of_ne_zero hs⟩))
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb
  let f : Fin s → Fin n := fun i ↦ ⟨i.val * b + (x i).val, by
    have h1 : i.val * b + (x i).val < (i.val + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left (x i).isLt _
    have h2 : (i.val + 1) * b ≤ s * b := Nat.mul_le_mul_right b i.isLt
    omega⟩
  have hflt : (Finset.univ.filter fun k : Fin n ↦ embedUEQUAL h x k = true) =
      Finset.univ.image f := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk
      by_cases hlt : k.val < s * b
      · simp only [embedUEQUAL, hlt, dite_true, decide_eq_true_eq] at hk
        refine ⟨⟨k.val / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩, ?_⟩
        apply Fin.ext
        have hval : (x ⟨k.val / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩).val =
            k.val % b := congrArg Fin.val hk
        change k.val / b * b + _ = k.val
        rw [hval, Nat.mul_comm]
        exact Nat.div_add_mod k.val b
      · simp [embedUEQUAL, hlt] at hk
    · rintro ⟨i, rfl⟩
      simpa [f] using embedUEQUAL_at h x i (x i)
  rw [hammingWeight, hflt, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ heq
    have hval := congrArg Fin.val heq
    simp only [f] at hval
    have hdiv := congrArg (· / b) hval
    rw [Nat.mul_comm i₁.val b, Nat.mul_comm i₂.val b, Nat.mul_add_div hbpos,
      Nat.mul_add_div hbpos, Nat.div_eq_of_lt (x i₁).isLt, Nat.div_eq_of_lt (x i₂).isLt,
      Nat.add_zero, Nat.add_zero] at hdiv
    exact Fin.ext hdiv

/-- Reduction from `s-UEQUAL` to `s-UDISJ` (`deterministic.tex:24`): any deterministic protocol
solving `s-UDISJ` yields one of the same depth solving `s-UEQUAL` on `Fin b` for `s * b ≤ n`. -/
theorem sUEQUAL_ecomplexity_le_sUDISJ {s b n : ℕ} (h : s * b ≤ n) :
    Protocol.ecomplexity (sUEQUALRel s (Fin b)) Set.univ Set.univ ≤
      Protocol.ecomplexity (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) := by
  rw [Protocol.le_ecomplexity_iff]
  intro p hp
  have hsol : (p.comap (embedUEQUAL h) (embedUEQUAL h)).Solves (sUEQUALRel s (Fin b))
      Set.univ Set.univ := by
    intro x _ y _
    have hx : embedUEQUAL h x ∈ sparseStrings s n := by
      simp [sparseStrings, hammingWeight_embedUEQUAL]
    have hy : embedUEQUAL h y ∈ sparseStrings s n := by
      simp [sparseStrings, hammingWeight_embedUEQUAL]
    have hrel := hp (embedUEQUAL h x) hx (embedUEQUAL h y) hy
    rw [Protocol.run_comap]
    refine ⟨fun hno ↦ hrel.1 ⟨hx, hy, fun k ⟨hkx, hky⟩ ↦ ?_⟩, fun hyes ↦ hrel.2 ⟨hx, hy, ?_⟩⟩
    · by_cases hlt : k.val < s * b
      · simp only [embedUEQUAL, hlt, dite_true, decide_eq_true_eq] at hkx hky
        exact hno ⟨k.val / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ (hkx.trans hky.symm)
      · simp [embedUEQUAL, hlt] at hkx
    · obtain ⟨ℓ, hℓeq, hℓuniq⟩ := hyes
      have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by have := (x ℓ).isLt; omega
      let k₀ : Fin n := ⟨ℓ.val * b + (x ℓ).val, by
        have h1 : ℓ.val * b + (x ℓ).val < (ℓ.val + 1) * b := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left (x ℓ).isLt _
        have h2 : (ℓ.val + 1) * b ≤ s * b := Nat.mul_le_mul_right b ℓ.isLt
        omega⟩
      refine ⟨k₀, ⟨?_, ?_⟩, fun k hne ⟨hkx, hky⟩ ↦ ?_⟩
      · simpa [k₀] using embedUEQUAL_at h x ℓ (x ℓ)
      · have hyat := embedUEQUAL_at h y ℓ (x ℓ)
        dsimp only at hℓeq
        rw [← hℓeq] at hyat
        simpa [k₀] using hyat
      · by_cases hlt : k.val < s * b
        · simp only [embedUEQUAL, hlt, dite_true, decide_eq_true_eq] at hkx hky
          let i : Fin s := ⟨k.val / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          have hi : i = ℓ := by
            by_contra hne'
            exact hℓuniq i hne' (hkx.trans hky.symm)
          apply hne
          apply Fin.ext
          have hdiv : k.val / b = ℓ.val := congrArg Fin.val hi
          have hmod : k.val % b = (x ℓ).val := by
            have := congrArg Fin.val hkx
            simpa [i, hi] using this.symm
          change k.val = ℓ.val * b + (x ℓ).val
          rw [← hdiv, ← hmod, Nat.mul_comm]
          exact (Nat.div_add_mod k.val b).symm
        · simp [embedUEQUAL, hlt] at hkx
  calc Protocol.ecomplexity (sUEQUALRel s (Fin b)) Set.univ Set.univ
      ≤ (p.comap (embedUEQUAL h) (embedUEQUAL h)).depth := Protocol.ecomplexity_le_depth hsol
    _ = p.depth := by simp

end SparseDisj

end Papers.arxiv_2309_13517
