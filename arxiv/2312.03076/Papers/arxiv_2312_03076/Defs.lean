module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.Product
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for Marginal Information

This module defines the fundamental objects and preliminary identities from Sections 1 and 2
(`main.tex`, `defs.tex`) of Iyer and Rao, *XOR Lemmas for Communication via Marginal Information*
(arXiv:2312.03076):

* Protocol round complexity, worst-case and average-case advantage (`adv`, `advDist`, `advRounds`,
  `advDistRounds`) and success probability (`suc`, `sucDist`, `sucRounds`, `sucDistRounds`),
  $n$-fold XOR `xorPow` and $n$-fold tuple `tuplePow`, and product distributions `prodDistPow`.
* Rectangular sets (`IsRectangularSet`) and rectangular distributions (`IsRectangularDist`).
* Protocol distributions (`IsProtocolDist`) over dependent finite message alphabets
  `M : Fin (r + 1) → Type*`, together with the sequential constructor `mkProtocolDist`.
* Marginal information (`marginalInfoDist`, `marginalInfo`) and external marginal information
  (`extMarginalInfoDist`, `extMarginalInfo`) with $\delta = 1/15$.
* Base-2 Kullback–Leibler divergence (`klDivBits`), its non-negativity (`klDivBits_nonneg`), and
  Pinsker's inequality (`pinsker_l1_bits`), derived from `Cslib.Probability.PMF`.
* Multiplicativity of rectangular distributions (`cor_multiplicativity`), ceiling bound
  (`int_sub_one_lt_ceil`), and equality of marginal and external marginal information on product
  input distributions (`extMarginalInfo_eq_marginalInfo_of_prod`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Boolean sign, $n$-fold XOR, $n$-fold tuple, and product input distributions -/

/-- Sign encoding $(-1)^b \in \{-1, 1\}$ of a Boolean value (`false ↦ 1`, `true ↦ -1`). -/
@[expose] def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp] theorem boolSign_false : boolSign false = 1 := by simp [boolSign]
@[simp] theorem boolSign_true : boolSign true = -1 := by simp [boolSign]

theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp [boolSign]

theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

theorem boolSign_eq_two_mul_indicator_sub_one (a b : Bool) :
    boolSign (xor a b) = 2 * (if a = b then (1 : ℝ) else 0) - 1 := by
  cases a <;> cases b <;> norm_num [boolSign]

theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

theorem pmf_toReal_pos_iff {α : Type*} (p : PMF α) (a : α) :
    0 < (p a).toReal ↔ a ∈ p.support :=
  ⟨fun h => (PMF.mem_support_iff p a).mpr fun h0 => by simp [h0] at h,
   fun h => ENNReal.toReal_pos ((PMF.mem_support_iff p a).mp h) (PMF.apply_ne_top p a)⟩

theorem int_sub_one_lt_ceil (x : ℝ) : (Int.ceil x : ℝ) - 1 < x := by
  linarith [Int.ceil_lt_add_one x]

/-- The $n$-fold tuple function $f^n : X^n \times Y^n \to \mathrm{Bool}^n$. -/
@[expose] def tuplePow {X Y : Type*} (f : X → Y → Bool) (n : ℕ) :
    (Fin n → X) → (Fin n → Y) → (Fin n → Bool) :=
  fun x y i => f (x i) (y i)

/-- The $n$-fold XOR function $f^{\oplus n} : X^n \times Y^n \to \mathrm{Bool}$. -/
@[expose] def xorPow {X Y : Type*} (f : X → Y → Bool) (n : ℕ) :
    (Fin n → X) → (Fin n → Y) → Bool :=
  fun x y => (List.ofFn fun i : Fin n => f (x i) (y i)).foldl xor false

theorem xorPow_zero {X Y : Type*} (f : X → Y → Bool) (x : Fin 0 → X) (y : Fin 0 → Y) :
    xorPow f 0 x y = false := by simp [xorPow]

theorem boolSign_foldl_xor (l : List Bool) (init : Bool) :
    boolSign (l.foldl xor init) = boolSign init * (l.map boolSign).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, boolSign_xor]
    ring

theorem boolSign_xorPow {X Y : Type*} (f : X → Y → Bool) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    boolSign (xorPow f n x y) = ∏ i : Fin n, boolSign (f (x i) (y i)) := by
  rw [xorPow, boolSign_foldl_xor, boolSign_false, one_mul, List.map_ofFn, List.prod_ofFn]
  rfl

/-- The $n$-fold product distribution $\mu^n$ on $X^n \times Y^n$. -/
@[expose] noncomputable def prodDistPow {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (n : ℕ) : PMF ((Fin n → X) × (Fin n → Y)) :=
  (PMF.pi (fun _ : Fin n => μ)).map fun z => (fun i => (z i).1, fun i => (z i).2)

theorem prodDistPow_apply {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    prodDistPow μ n (x, y) = ∏ i : Fin n, μ (x i, y i) := by
  classical
  have hinj : Function.Injective
      (fun z : Fin n → X × Y => (fun i => (z i).1, fun i => (z i).2)) := by
    intro z₁ z₂ h
    ext i
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) i
  have heq : (x, y) = (fun z : Fin n → X × Y => (fun i => (z i).1, fun i => (z i).2))
      (fun i => (x i, y i)) := rfl
  rw [prodDistPow, heq, PMF.map_apply_of_injective _ hinj, PMF.pi_apply]

theorem prodDistPow_apply_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    (prodDistPow μ n (x, y)).toReal = ∏ i : Fin n, (μ (x i, y i)).toReal := by
  rw [prodDistPow_apply, ENNReal.toReal_prod]

/-- A distribution $\mu$ on $X \times Y$ is a product distribution if
$\mu(x, y) = \mu_X(x) \mu_Y(y)$. -/
@[expose] def IsProductDist {X Y : Type*} (μ : PMF (X × Y)) : Prop :=
  ∀ x y, μ (x, y) = μ.map Prod.fst x * μ.map Prod.snd y

theorem isProductDist_toReal_iff {X Y : Type*} (μ : PMF (X × Y)) :
    IsProductDist μ ↔ ∀ x y, (μ (x, y)).toReal = (μ.map Prod.fst x).toReal *
      (μ.map Prod.snd y).toReal := by
  constructor
  · intro h x y
    rw [h x y, ENNReal.toReal_mul]
  · intro h x y
    have h1 := h x y
    rw [← ENNReal.toReal_mul] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top μ (x, y))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))).mp h1

/-! ### Bounded-round protocols, advantage, and success probability -/

/-- Auxiliary round counter tracking the previous speaker (`none` = start, `some false` = Alice,
`some true` = Bob). -/
@[expose] def protocolRoundsAux {X Y Z : Type*} : Option Bool → Protocol X Y Z → ℕ
  | _, .output _ => 0
  | some false, .alice _ p₀ p₁ =>
    max (protocolRoundsAux (some false) p₀) (protocolRoundsAux (some false) p₁)
  | _, .alice _ p₀ p₁ =>
    max (protocolRoundsAux (some false) p₀) (protocolRoundsAux (some false) p₁) + 1
  | some true, .bob _ p₀ p₁ =>
    max (protocolRoundsAux (some true) p₀) (protocolRoundsAux (some true) p₁)
  | _, .bob _ p₀ p₁ =>
    max (protocolRoundsAux (some true) p₀) (protocolRoundsAux (some true) p₁) + 1

/-- Number of alternating message rounds of a deterministic communication protocol. -/
@[expose] def protocolRounds {X Y Z : Type*} (p : Protocol X Y Z) : ℕ :=
  protocolRoundsAux none p

@[simp] theorem protocolRounds_output {X Y Z : Type*} (z : Z) :
    protocolRounds (Protocol.output z : Protocol X Y Z) = 0 := by
  simp [protocolRounds, protocolRoundsAux]

theorem protocolRoundsAux_le_depth {X Y Z : Type*} (last : Option Bool) (p : Protocol X Y Z) :
    protocolRoundsAux last p ≤ p.depth := by
  induction p generalizing last with
  | output _ => simp [protocolRoundsAux]
  | alice _ p₀ p₁ ih₀ ih₁ =>
    have h₀ := ih₀ (some false)
    have h₁ := ih₁ (some false)
    cases last with
    | none =>
      simp only [protocolRoundsAux, Protocol.depth_alice]
      omega
    | some b =>
      cases b <;> simp only [protocolRoundsAux, Protocol.depth_alice] <;> omega
  | bob _ p₀ p₁ ih₀ ih₁ =>
    have h₀ := ih₀ (some true)
    have h₁ := ih₁ (some true)
    cases last with
    | none =>
      simp only [protocolRoundsAux, Protocol.depth_bob]
      omega
    | some b =>
      cases b <;> simp only [protocolRoundsAux, Protocol.depth_bob] <;> omega

theorem protocolRounds_le_depth {X Y Z : Type*} (p : Protocol X Y Z) :
    protocolRounds p ≤ p.depth :=
  protocolRoundsAux_le_depth none p

/-- Round complexity of a public-coin communication protocol. -/
@[expose] noncomputable def publicCoinRounds {X Y Z : Type*} (π : PublicCoin X Y Z) : ℕ∞ :=
  PMF.maxCost protocolRounds π

theorem publicCoinRounds_le_iff {X Y Z : Type*} {π : PublicCoin X Y Z} {r : ℕ∞} :
    publicCoinRounds π ≤ r ↔ ∀ p ∈ π.support, (protocolRounds p : ℕ∞) ≤ r :=
  PMF.maxCost_le_iff

/-- Whether a public-coin protocol has communication cost at most `C : ℝ`. -/
@[expose] def PublicCoinHasCost {X Y Z : Type*} (π : PublicCoin X Y Z) (C : ℝ) : Prop :=
  ∀ p ∈ π.support, (p.depth : ℝ) ≤ C

/-- Whether a public-coin protocol has communication cost at most `C : ℝ` and at most `r` rounds.
-/
@[expose]
def PublicCoinHasCostRounds {X Y Z : Type*} (π : PublicCoin X Y Z) (C : ℝ) (r : ℕ) : Prop :=
  PublicCoinHasCost π C ∧ ∀ p ∈ π.support, protocolRounds p ≤ r

/-- Pointwise success probability of a public-coin protocol $\pi$ computing $f$ on $(x, y)$. -/
@[expose] noncomputable def protoSuccessAt {X Y Z : Type*} (π : PublicCoin X Y Z) (f : X → Y → Z)
    (x : X) (y : Y) : ℝ :=
  1 - π.errorProb (fun a b z => f a b = z) x y

/-- Pointwise advantage $\mathbb{E}[(-1)^{\pi(xy) + f(xy)}]$ of a public-coin protocol. -/
@[expose] noncomputable def protoAdvAt {X Y : Type*} (π : PublicCoin X Y Bool) (f : X → Y → Bool)
    (x : X) (y : Y) : ℝ :=
  1 - 2 * π.errorProb (fun a b z => f a b = z) x y

/-- Average-case success probability of $\pi$ for computing $f$ under input distribution $\mu$. -/
@[expose] noncomputable def protoSuccessDist {X Y Z : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) : ℝ :=
  ∑ xy : X × Y, (μ xy).toReal * protoSuccessAt π f xy.1 xy.2

/-- Average-case advantage $\mathbb{E}_{xy \sim \mu}[(-1)^{\pi(xy) + f(xy)}]$ of $\pi$. -/
@[expose] noncomputable def protoAdvDist {X Y : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Bool) (μ : PMF (X × Y)) (f : X → Y → Bool) : ℝ :=
  ∑ xy : X × Y, (μ xy).toReal * protoAdvAt π f xy.1 xy.2

theorem protoAdvAt_eq_two_mul_success_sub_one {X Y : Type*} (π : PublicCoin X Y Bool)
    (f : X → Y → Bool) (x : X) (y : Y) :
    protoAdvAt π f x y = 2 * protoSuccessAt π f x y - 1 := by
  simp only [protoAdvAt, protoSuccessAt]
  ring

theorem protoAdvDist_eq_two_mul_success_sub_one {X Y : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Bool) (μ : PMF (X × Y)) (f : X → Y → Bool) :
    protoAdvDist π μ f = 2 * protoSuccessDist π μ f - 1 := by
  simp only [protoAdvDist, protoSuccessDist, protoAdvAt_eq_two_mul_success_sub_one]
  rw [Finset.sum_congr rfl (fun xy _ => by ring : ∀ xy ∈ Finset.univ,
    (μ xy).toReal * (2 * protoSuccessAt π f xy.1 xy.2 - 1) =
    2 * ((μ xy).toReal * protoSuccessAt π f xy.1 xy.2) - (μ xy).toReal)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, PMF.sum_toReal]

theorem protoAdvAt_le_one {X Y : Type*} (π : PublicCoin X Y Bool) (f : X → Y → Bool)
    (x : X) (y : Y) : protoAdvAt π f x y ≤ 1 := by
  have h := π.errorProb_nonneg (R := fun a b z => f a b = z) (x := x) (y := y)
  unfold protoAdvAt
  linarith

theorem neg_one_le_protoAdvAt {X Y : Type*} (π : PublicCoin X Y Bool) (f : X → Y → Bool)
    (x : X) (y : Y) : -1 ≤ protoAdvAt π f x y := by
  have h := π.errorProb_le_one (R := fun a b z => f a b = z) (x := x) (y := y)
  unfold protoAdvAt
  linarith

theorem protoSuccessAt_nonneg {X Y Z : Type*} (π : PublicCoin X Y Z) (f : X → Y → Z)
    (x : X) (y : Y) : 0 ≤ protoSuccessAt π f x y := by
  have h := π.errorProb_le_one (R := fun a b z => f a b = z) (x := x) (y := y)
  unfold protoSuccessAt
  linarith

theorem protoSuccessAt_le_one {X Y Z : Type*} (π : PublicCoin X Y Z) (f : X → Y → Z)
    (x : X) (y : Y) : protoSuccessAt π f x y ≤ 1 := by
  have h := π.errorProb_nonneg (R := fun a b z => f a b = z) (x := x) (y := y)
  unfold protoSuccessAt
  linarith

theorem protoAdvDist_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Bool) (μ : PMF (X × Y)) (f : X → Y → Bool) :
    protoAdvDist π μ f ≤ 1 := by
  have h := PMF.sum_mul_le μ (fun xy => protoAdvAt π f xy.1 xy.2) 1
    (fun xy => protoAdvAt_le_one π f xy.1 xy.2)
  exact h

theorem protoSuccessDist_le_one {X Y Z : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) :
    protoSuccessDist π μ f ≤ 1 := by
  have h := PMF.sum_mul_le μ (fun xy => protoSuccessAt π f xy.1 xy.2) 1
    (fun xy => protoSuccessAt_le_one π f xy.1 xy.2)
  exact h

/-- Worst-case advantage $\mathsf{adv}(C, f)$ (`main.tex:31`). -/
@[expose] noncomputable def adv {X Y : Type*}
    (C : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
    ∀ x y, v ≤ protoAdvAt π f x y }

/-- Average-case advantage $\mathsf{adv}_\mu(C, f)$ (`main.tex:128`). -/
@[expose] noncomputable def advDist {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧ v = protoAdvDist π μ f }

/-- Bounded-round worst-case advantage $\mathsf{adv}^r(C, f)$ (`main.tex:133`). -/
@[expose] noncomputable def advRounds {X Y : Type*}
    (r : ℕ) (C : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
    ∀ x y, v ≤ protoAdvAt π f x y }

/-- Bounded-round average-case advantage $\mathsf{adv}^r_\mu(C, f)$ (`main.tex:134`). -/
@[expose] noncomputable def advDistRounds {X Y : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
    v = protoAdvDist π μ f }

/-- Worst-case success probability $\mathsf{suc}(C, f)$ (`main.tex:188`). -/
@[expose] noncomputable def suc {X Y Z : Type*}
    (C : ℝ) (f : X → Y → Z) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧
    ∀ x y, v ≤ protoSuccessAt π f x y }

/-- Average-case success probability $\mathsf{suc}_\mu(C, f)$ (`main.tex:190`). -/
@[expose] noncomputable def sucDist {X Y Z : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Z) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧ v = protoSuccessDist π μ f }

/-- Bounded-round worst-case success probability $\mathsf{suc}^r(C, f)$ (`main.tex:189`). -/
@[expose] noncomputable def sucRounds {X Y Z : Type*}
    (r : ℕ) (C : ℝ) (f : X → Y → Z) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCostRounds π C r ∧
    ∀ x y, v ≤ protoSuccessAt π f x y }

/-- Bounded-round average-case success probability $\mathsf{suc}^r_\mu(C, f)$ (`main.tex:191`). -/
@[expose] noncomputable def sucDistRounds {X Y Z : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Z) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCostRounds π C r ∧
    v = protoSuccessDist π μ f }

theorem protoAdvDist_le_advDist {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {C : ℝ} {f : X → Y → Bool} {π : PublicCoin X Y Bool}
    (hπ : PublicCoinHasCost π C) : protoAdvDist π μ f ≤ advDist μ C f := by
  refine le_csSup ⟨1, ?_⟩ ⟨π, hπ, rfl⟩
  rintro v ⟨π', _, rfl⟩
  exact protoAdvDist_le_one π' μ f

theorem protoAdvDist_le_advDistRounds {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {μ : PMF (X × Y)} {C : ℝ} {f : X → Y → Bool} {π : PublicCoin X Y Bool}
    (hπ : PublicCoinHasCostRounds π C r) : protoAdvDist π μ f ≤ advDistRounds r μ C f := by
  refine le_csSup ⟨1, ?_⟩ ⟨π, hπ, rfl⟩
  rintro v ⟨π', _, rfl⟩
  exact protoAdvDist_le_one π' μ f

theorem advDist_le_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {C : ℝ} (hC : 0 ≤ C) {f : X → Y → Bool} {b : ℝ} :
    advDist μ C f ≤ b ↔ ∀ π : PublicCoin X Y Bool, PublicCoinHasCost π C →
      protoAdvDist π μ f ≤ b := by
  constructor
  · intro h π hπ
    exact (protoAdvDist_le_advDist hπ).trans h
  · intro h
    have hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
        v = protoAdvDist π μ f }.Nonempty := by
      refine ⟨protoAdvDist (PMF.pure (Protocol.output false)) μ f,
        PMF.pure (Protocol.output false), ?_, rfl⟩
      intro p hp
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      simpa using hC
    exact csSup_le hne (by rintro v ⟨π, hπ, rfl⟩; exact h π hπ)

theorem advDistRounds_le_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {μ : PMF (X × Y)} {C : ℝ} (hC : 0 ≤ C) {f : X → Y → Bool} {b : ℝ} :
    advDistRounds r μ C f ≤ b ↔ ∀ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r →
      protoAdvDist π μ f ≤ b := by
  constructor
  · intro h π hπ
    exact (protoAdvDist_le_advDistRounds hπ).trans h
  · intro h
    have hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
        v = protoAdvDist π μ f }.Nonempty := by
      refine ⟨protoAdvDist (PMF.pure (Protocol.output false)) μ f,
        PMF.pure (Protocol.output false), ⟨?_, ?_⟩, rfl⟩
      · intro p hp
        rw [PMF.mem_support_pure_iff] at hp
        subst hp
        simpa using hC
      · intro p hp
        rw [PMF.mem_support_pure_iff] at hp
        subst hp
        simp
    exact csSup_le hne (by rintro v ⟨π, hπ, rfl⟩; exact h π hπ)

/-! ### Marginals, conditionals, rectangular sets, and rectangular distributions -/

section JointDist

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]

/-- Input marginal $p(xy)$ of a joint distribution $p(xym)$. -/
@[expose] noncomputable def margXY (p : PMF (X × Y × M)) : PMF (X × Y) :=
  p.map fun t => (t.1, t.2.1)

/-- Alice-input marginal $p(x)$ of a joint distribution $p(xym)$. -/
@[expose] noncomputable def margX (p : PMF (X × Y × M)) : PMF X :=
  p.map Prod.fst

/-- Bob-input marginal $p(y)$ of a joint distribution $p(xym)$. -/
@[expose] noncomputable def margY (p : PMF (X × Y × M)) : PMF Y :=
  p.map fun t => t.2.1

/-- Transcript marginal $p(m)$ of a joint distribution $p(xym)$. -/
@[expose] noncomputable def margM (p : PMF (X × Y × M)) : PMF M :=
  p.map fun t => t.2.2

/-- Alice-input-and-transcript marginal $p(xm)$ of a joint distribution $p(xym)$. -/
@[expose] noncomputable def margXM (p : PMF (X × Y × M)) : PMF (X × M) :=
  p.map fun t => (t.1, t.2.2)

/-- Bob-input-and-transcript marginal $p(ym)$ of a joint distribution $p(xym)$. -/
@[expose] noncomputable def margYM (p : PMF (X × Y × M)) : PMF (Y × M) :=
  p.map fun t => (t.2.1, t.2.2)

private theorem pmf_map_apply_toReal_of_fiber {α β γ : Type*} [Fintype γ]
    (p : PMF α) (f : α → β) (b : β) (g : γ → α) (hg : Function.Injective g)
    (hmem : ∀ c, f (g c) = b) (honly : ∀ a, f a = b → ∃ c, g c = a) :
    (p.map f b).toReal = ∑ c : γ, (p (g c)).toReal := by
  classical
  have htsum : p.map f b = ∑ c : γ, p (g c) := by
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ.image g)]
    · rw [Finset.sum_image (fun _ _ _ _ h => hg h)]
      exact Finset.sum_congr rfl fun c _ => by simp [hmem c]
    · intro a ha
      have hne : b ≠ f a := fun h => by
        obtain ⟨c, rfl⟩ := honly a h.symm
        exact ha (Finset.mem_image_of_mem g (Finset.mem_univ c))
      simp [hne]
  rw [htsum, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top p _)]

omit [Fintype X] [Fintype Y] in
theorem margXY_apply_toReal (p : PMF (X × Y × M)) (x : X) (y : Y) :
    (margXY p (x, y)).toReal = ∑ m : M, (p (x, y, m)).toReal :=
  pmf_map_apply_toReal_of_fiber p _ (x, y) (fun m => (x, y, m))
    (fun _ _ h => by injection h with _ h'; injection h') (fun _ => rfl)
    (fun ⟨_, _, m⟩ h => ⟨m, by injection h with hx hy; subst hx; subst hy; rfl⟩)

omit [Fintype X] [Fintype M] in
theorem margXM_apply_toReal (p : PMF (X × Y × M)) (x : X) (m : M) :
    (margXM p (x, m)).toReal = ∑ y : Y, (p (x, y, m)).toReal :=
  pmf_map_apply_toReal_of_fiber p _ (x, m) (fun y => (x, y, m))
    (fun _ _ h => by injection h with _ h'; injection h') (fun _ => rfl)
    (fun ⟨_, y, _⟩ h => ⟨y, by injection h with hx hm; subst hx; subst hm; rfl⟩)

omit [Fintype Y] [Fintype M] in
theorem margYM_apply_toReal (p : PMF (X × Y × M)) (y : Y) (m : M) :
    (margYM p (y, m)).toReal = ∑ x : X, (p (x, y, m)).toReal :=
  pmf_map_apply_toReal_of_fiber p _ (y, m) (fun x => (x, y, m))
    (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ⟨x, _, _⟩ h => ⟨x, by injection h with hy hm; subst hy; subst hm; rfl⟩)

omit [Fintype M] in
theorem margM_apply_toReal (p : PMF (X × Y × M)) (m : M) :
    (margM p m).toReal = ∑ x : X, ∑ y : Y, (p (x, y, m)).toReal :=
  (pmf_map_apply_toReal_of_fiber p _ m (fun xy : X × Y => (xy.1, xy.2, m))
    (fun _ _ h => by injection h with h1 h2; injection h2 with h2' _; exact Prod.ext h1 h2')
    (fun _ => rfl) (fun ⟨x, y, _⟩ h => ⟨(x, y), by subst h; rfl⟩)).trans (Fintype.sum_prod_type _)

omit [Fintype X] in
theorem margX_apply_toReal (p : PMF (X × Y × M)) (x : X) :
    (margX p x).toReal = ∑ y : Y, ∑ m : M, (p (x, y, m)).toReal :=
  (pmf_map_apply_toReal_of_fiber p _ x (fun ym : Y × M => (x, ym.1, ym.2))
    (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ⟨_, y, m⟩ h => ⟨(y, m), by subst h; rfl⟩)).trans (Fintype.sum_prod_type _)

omit [Fintype Y] in
theorem margY_apply_toReal (p : PMF (X × Y × M)) (y : Y) :
    (margY p y).toReal = ∑ x : X, ∑ m : M, (p (x, y, m)).toReal :=
  (pmf_map_apply_toReal_of_fiber p _ y (fun xm : X × M => (xm.1, y, xm.2))
    (fun _ _ h => by injection h with h1 h2; injection h2 with _ h3'; exact Prod.ext h1 h3')
    (fun _ => rfl) (fun ⟨x, _, m⟩ h => ⟨(x, m), by subst h; rfl⟩)).trans (Fintype.sum_prod_type _)

/-- Conditional probability $p(x \mid y, m)$. -/
@[expose] noncomputable def condXGivenYM (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) : ℝ :=
  (p (x, y, m)).toReal / (margYM p (y, m)).toReal

/-- Conditional probability $p(y \mid x, m)$. -/
@[expose] noncomputable def condYGivenXM (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) : ℝ :=
  (p (x, y, m)).toReal / (margXM p (x, m)).toReal

/-- Conditional probability $p(x, y \mid m)$. -/
@[expose] noncomputable def condXYGivenM (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) : ℝ :=
  (p (x, y, m)).toReal / (margM p m).toReal

/-- Conditional probability $p(m \mid x, y)$. -/
@[expose] noncomputable def condMGivenXY (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) : ℝ :=
  (p (x, y, m)).toReal / (margXY p (x, y)).toReal

/-- Conditional probability $\mu(x \mid y)$ for an input distribution $\mu(xy)$. -/
@[expose] noncomputable def condXGivenY (μ : PMF (X × Y)) (x : X) (y : Y) : ℝ :=
  (μ (x, y)).toReal / (μ.map Prod.snd y).toReal

/-- Conditional probability $\mu(y \mid x)$ for an input distribution $\mu(xy)$. -/
@[expose] noncomputable def condYGivenX (μ : PMF (X × Y)) (x : X) (y : Y) : ℝ :=
  (μ (x, y)).toReal / (μ.map Prod.fst x).toReal

/-- Conditional advantage $\mathbb{E}_{q(xy \mid m)}[(-1)^{f(xy)}]$. -/
@[expose] noncomputable def condAdv (q : PMF (X × Y × M)) (f : X → Y → Bool) (m : M) : ℝ :=
  ∑ x : X, ∑ y : Y, condXYGivenM q x y m * boolSign (f x y)

/-- Expected conditional advantage $\mathbb{E}_{q(m)}|\mathbb{E}_{q(xy \mid m)}[(-1)^{f(xy)}]|$.
-/
@[expose] noncomputable def expectedCondAdv (q : PMF (X × Y × M)) (f : X → Y → Bool) : ℝ :=
  ∑ m : M, (margM q m).toReal * |condAdv q f m|

omit [Fintype M] in
theorem abs_condAdv_le_one (q : PMF (X × Y × M)) (f : X → Y → Bool) (m : M) :
    |condAdv q f m| ≤ 1 := by
  unfold condAdv
  calc
    |∑ x : X, ∑ y : Y, condXYGivenM q x y m * boolSign (f x y)|
      ≤ ∑ x : X, |∑ y : Y, condXYGivenM q x y m * boolSign (f x y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, ∑ y : Y, |condXYGivenM q x y m * boolSign (f x y)| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, ∑ y : Y, condXYGivenM q x y m := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_boolSign, mul_one]
        unfold condXYGivenM
        exact abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = (∑ x : X, ∑ y : Y, (q (x, y, m)).toReal) / (margM q m).toReal := by
        simp only [condXYGivenM, ← Finset.sum_div]
    _ = (margM q m).toReal / (margM q m).toReal := by rw [margM_apply_toReal]
    _ ≤ 1 := by
        by_cases h : (margM q m).toReal = 0
        · simp [h]
        · rw [div_self h]

/-- A set $Q \subseteq X \times Y \times M$ is rectangular if $\mathbf{1}_Q(xym) =
\mathbf{1}_A(xm) \cdot \mathbf{1}_B(ym)$ (`main.tex:92-94`). -/
@[expose] def IsRectangularSet (Q : Set (X × Y × M)) : Prop :=
  ∃ (A : Set (X × M)) (B : Set (Y × M)), ∀ x y m, (x, y, m) ∈ Q ↔ (x, m) ∈ A ∧ (y, m) ∈ B

/-- A distribution $q(xym)$ is rectangular with respect to $\mu(xy)$ if
$q(xym) = \mu(xy) \cdot A(xm) \cdot B(ym)$ for nonnegative $A, B$ (`main.tex:95-98`). -/
@[expose] def IsRectangularDist (μ : PMF (X × Y)) (q : PMF (X × Y × M)) : Prop :=
  ∃ (A : X → M → ℝ) (B : Y → M → ℝ),
    (∀ x m, 0 ≤ A x m) ∧ (∀ y m, 0 ≤ B y m) ∧
    ∀ x y m, (q (x, y, m)).toReal = (μ (x, y)).toReal * A x m * B y m

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem isRectangularDist_iff_exists_real (μ : PMF (X × Y)) (q : PMF (X × Y × M)) :
    IsRectangularDist μ q ↔
      ∃ (A : X → M → ℝ) (B : Y → M → ℝ),
        ∀ x y m, (q (x, y, m)).toReal = (μ (x, y)).toReal * A x m * B y m := by
  constructor
  · rintro ⟨A, B, _, _, h⟩
    exact ⟨A, B, h⟩
  · rintro ⟨A, B, h⟩
    refine ⟨fun x m => |A x m|, fun y m => |B y m|, fun _ _ => abs_nonneg _,
      fun _ _ => abs_nonneg _, fun x y m => ?_⟩
    have hq : 0 ≤ (q (x, y, m)).toReal := ENNReal.toReal_nonneg
    have hμ : 0 ≤ (μ (x, y)).toReal := ENNReal.toReal_nonneg
    calc
      (q (x, y, m)).toReal = |(q (x, y, m)).toReal| := (abs_of_nonneg hq).symm
      _ = |(μ (x, y)).toReal * A x m * B y m| := by rw [h x y m]
      _ = (μ (x, y)).toReal * |A x m| * |B y m| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hμ]

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem isRectangularSet_univ : IsRectangularSet (Set.univ : Set (X × Y × M)) :=
  ⟨Set.univ, Set.univ, fun _ _ _ => by simp⟩

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem isRectangularSet_inter {Q₁ Q₂ : Set (X × Y × M)}
    (h₁ : IsRectangularSet Q₁) (h₂ : IsRectangularSet Q₂) :
    IsRectangularSet (Q₁ ∩ Q₂) := by
  obtain ⟨A₁, B₁, h₁⟩ := h₁
  obtain ⟨A₂, B₂, h₂⟩ := h₂
  refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, fun x y m => ?_⟩
  simp only [Set.mem_inter_iff, h₁, h₂]
  tauto

omit [Fintype X] [Fintype Y] [Fintype M] in
/-- Conditioning a rectangular distribution on a rectangular set with positive mass produces
a rectangular distribution. -/
theorem isRectangularDist_filter {μ : PMF (X × Y)} {q : PMF (X × Y × M)}
    (hq : IsRectangularDist μ q) {Q : Set (X × Y × M)} (hQ : IsRectangularSet Q)
    (hne : ∃ t ∈ Q, t ∈ q.support) :
    IsRectangularDist μ (q.filter Q hne) := by
  classical
  obtain ⟨A, B, hA, hB, hq⟩ := hq
  obtain ⟨AQ, BQ, hQ⟩ := hQ
  have hpos : 0 < (q.toOuterMeasure Q).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff q Q).mpr hne
  refine ⟨fun x m => if (x, m) ∈ AQ then A x m / (q.toOuterMeasure Q).toReal else 0,
    fun y m => if (y, m) ∈ BQ then B y m else 0,
    fun x m => by dsimp only; split_ifs <;> [exact div_nonneg (hA x m) hpos.le; exact le_rfl],
    fun y m => by dsimp only; split_ifs <;> [exact hB y m; exact le_rfl],
    fun x y m => ?_⟩
  dsimp only
  rw [PMF.filter_apply_toReal q Q hne (x, y, m), hQ x y m, hq x y m]
  by_cases h1 : (x, m) ∈ AQ <;> by_cases h2 : (y, m) ∈ BQ <;> simp [h1, h2]
  ring

end JointDist

/-! ### Protocol distributions (`defs.tex:53-55`) -/

section ProtocolDist

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Full transcript type $m = (m_0, m_1, \dots, m_r)$ for message alphabets `M`. -/
abbrev Transcript {r : ℕ} (M : Fin (r + 1) → Type*) : Type _ :=
  ∀ j : Fin (r + 1), M j

/-- Strict prefix $m_{< i}$ of a transcript before coordinate $i$. -/
abbrev PrefixLT {r : ℕ} (M : Fin (r + 1) → Type*) (i : Fin (r + 1)) : Type _ :=
  ∀ j : {j : Fin (r + 1) // j.val < i.val}, M j.1

/-- Non-strict prefix $m_{\le i}$ of a transcript up to coordinate $i$. -/
abbrev PrefixLE {r : ℕ} (M : Fin (r + 1) → Type*) (i : Fin (r + 1)) : Type _ :=
  ∀ j : {j : Fin (r + 1) // j.val ≤ i.val}, M j.1

/-- Extract the strict prefix $m_{< i}$ from a full transcript $m$. -/
@[expose] def prefixLT {r : ℕ} {M : Fin (r + 1) → Type*} (m : Transcript M) (i : Fin (r + 1)) :
    PrefixLT M i :=
  fun j => m j.1

/-- Extract the non-strict prefix $m_{\le i}$ from a full transcript $m$. -/
@[expose] def prefixLE {r : ℕ} {M : Fin (r + 1) → Type*} (m : Transcript M) (i : Fin (r + 1)) :
    PrefixLE M i :=
  fun j => m j.1

/-- Marginal distribution of the $0$-th message (public randomness) $m_0$. -/
@[expose] noncomputable def margM0 {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) : PMF (M 0) :=
  p.map fun t => t.2.2 0

/-- Marginal distribution of $(x, m_{< i})$. -/
@[expose] noncomputable def margXPrefixLT {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) : PMF (X × PrefixLT M i) :=
  p.map fun t => (t.1, prefixLT t.2.2 i)

/-- Marginal distribution of $(x, m_{\le i})$. -/
@[expose] noncomputable def margXPrefixLE {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) : PMF (X × PrefixLE M i) :=
  p.map fun t => (t.1, prefixLE t.2.2 i)

/-- Marginal distribution of $(y, m_{< i})$. -/
@[expose] noncomputable def margYPrefixLT {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) : PMF (Y × PrefixLT M i) :=
  p.map fun t => (t.2.1, prefixLT t.2.2 i)

/-- Marginal distribution of $(y, m_{\le i})$. -/
@[expose] noncomputable def margYPrefixLE {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) : PMF (Y × PrefixLE M i) :=
  p.map fun t => (t.2.1, prefixLE t.2.2 i)

/-- Marginal distribution of $(x, y, m_{< i})$. -/
@[expose] noncomputable def margXYPrefixLT {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) : PMF (X × Y × PrefixLT M i) :=
  p.map fun t => (t.1, t.2.1, prefixLT t.2.2 i)

/-- Marginal distribution of $(x, y, m_{\le i})$. -/
@[expose] noncomputable def margXYPrefixLE {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) : PMF (X × Y × PrefixLE M i) :=
  p.map fun t => (t.1, t.2.1, prefixLE t.2.2 i)

/-- Marginal distribution of $m_{< i}$. -/
@[expose] noncomputable def margPrefixLT {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) : PMF (PrefixLT M i) :=
  p.map fun t => prefixLT t.2.2 i

/-- Marginal distribution of $m_{\le i}$. -/
@[expose] noncomputable def margPrefixLE {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) : PMF (PrefixLE M i) :=
  p.map fun t => prefixLE t.2.2 i

/-- Conditional probability $p(m_i \mid x, m_{< i})$. -/
@[expose] noncomputable def condMsgGivenX {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (x : X) (m : Transcript M) : ℝ :=
  (margXPrefixLE p i (x, prefixLE m i)).toReal / (margXPrefixLT p i (x, prefixLT m i)).toReal

/-- Conditional probability $p(m_i \mid y, m_{< i})$. -/
@[expose] noncomputable def condMsgGivenY {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (y : Y) (m : Transcript M) : ℝ :=
  (margYPrefixLE p i (y, prefixLE m i)).toReal / (margYPrefixLT p i (y, prefixLT m i)).toReal

/-- Conditional probability $p(m_i \mid x, y, m_{< i})$. -/
@[expose] noncomputable def condMsgGivenXY {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (x : X) (y : Y) (m : Transcript M) : ℝ :=
  (margXYPrefixLE p i (x, y, prefixLE m i)).toReal /
    (margXYPrefixLT p i (x, y, prefixLT m i)).toReal

/-- Conditional probability $p(m_i \mid m_{< i})$. -/
@[expose]
noncomputable def condMsgGivenPrefix {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (m : Transcript M) : ℝ :=
  (margPrefixLE p i (prefixLE m i)).toReal / (margPrefixLT p i (prefixLT m i)).toReal

/-- A joint distribution $p(xym)$ is a *protocol distribution* (`defs.tex:53-55`) if
$$p(xym) = p(xy) \cdot p(m_0) \cdot \prod_{i=1,3,5,\dots} p(m_i \mid x m_{< i})
  \cdot \prod_{i=2,4,6,\dots} p(m_i \mid y m_{< i}).$$ -/
@[expose] def IsProtocolDist {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) : Prop :=
  ∀ (x : X) (y : Y) (m : Transcript M),
    (p (x, y, m)).toReal =
      (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
      ∏ i : {i : Fin (r + 1) // 0 < i.val},
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m

omit [Fintype X] [Fintype Y] in
/-- Every protocol distribution is rectangular with respect to its input distribution $p(xy)$. -/
theorem IsProtocolDist.isRectangularDist {r : ℕ} {M : Fin (r + 1) → Type*}
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p) :
    IsRectangularDist (margXY p) p := by
  classical
  refine ⟨fun x m => (margM0 p (m 0)).toReal *
      ∏ i : {i : Fin (r + 1) // 0 < i.val},
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else 1,
    fun y m => ∏ i : {i : Fin (r + 1) // 0 < i.val},
        if i.1.val % 2 = 1 then 1 else condMsgGivenY p i.1 y m,
    fun x m => mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ => by
      split_ifs
      · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · exact zero_le_one),
    fun y m => Finset.prod_nonneg fun i _ => by
      split_ifs
      · exact zero_le_one
      · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    fun x y m => ?_⟩
  dsimp only
  rw [hp x y m, mul_assoc, mul_assoc]
  congr 1
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- Communication complexity bound for a protocol distribution `p`: for every public-coin
value `m₀ : M 0`, the number of supported transcripts `m` with `m 0 = m₀` is at most `2 ^ C`.
This holds both for fixed-alphabet protocols with `∏_{j ≥ 1} |M_j| ≤ 2^C` and for
variable-length `r`-round protocols of depth at most `C` (which have at most `2^C` leaves per `m₀`).
-/
@[expose] def ProtocolCommBound {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (C : ℕ) : Prop :=
  ∀ m0 : M 0, (@Finset.filter _ (fun m : Transcript M =>
    m 0 = m0 ∧ (margM p m).toReal ≠ 0) (Classical.decPred _) Finset.univ).card ≤ 2 ^ C

omit [Fintype X] [Fintype Y] in
theorem ProtocolCommBound.of_card_le {r C : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M))
    (h : (∏ i : {i : Fin (r + 1) // 0 < i.val}, Fintype.card (M i.1)) ≤ 2 ^ C) :
    ProtocolCommBound p C := by
  classical
  intro m0
  let e : { m : Transcript M // m 0 = m0 } ≃
      (∀ i : {i : Fin (r + 1) // 0 < i.val}, M i.1) :=
    { toFun := fun m i => m.1 i.1
      invFun := fun ms => ⟨fun j => if hj : 0 < j.val then ms ⟨j, hj⟩ else
        (show j = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)) ▸ m0, by simp⟩
      left_inv := fun ⟨m, hm⟩ => Subtype.ext (funext fun j => by
        by_cases hj : 0 < j.val
        · simp [hj]
        · have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          subst hj0; simp [hm])
      right_inv := fun ms => funext fun i => by simp [i.2] }
  have hsub : (@Finset.filter _ (fun m : Transcript M => m 0 = m0 ∧ (margM p m).toReal ≠ 0)
      (Classical.decPred _) Finset.univ).card ≤
      (Finset.univ.filter fun m : Transcript M => m 0 = m0).card :=
    Finset.card_le_card (fun _ hm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm.1)
  have hcard : (Finset.univ.filter fun m : Transcript M => m 0 = m0).card =
      ∏ i : {i : Fin (r + 1) // 0 < i.val}, Fintype.card (M i.1) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  omega

end ProtocolDist

/-! ### Marginal information and external marginal information (`main.tex:104-122`) -/

section MarginalInfo

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]

/-- The fixed constant $\delta = 1/15$ used in the definition of marginal information
(`main.tex:105`). -/
@[expose] noncomputable def deltaConst : ℝ := 1 / 15

/-- Pointwise marginal information cost at a triple `(x, y, m)` in the support of `q`. -/
@[expose] noncomputable def marginalInfoTerm (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool)
    (x : X) (y : Y) (m : M) : EReal :=
  if (p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0 then ⊤
  else
    ((Real.logb 2
      ((condXGivenYM q x y m / condXGivenY (margXY p) x y) *
       (condYGivenXM q x y m / condYGivenX (margXY p) x y) *
       ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
       |condAdv q f m| ^ (-12 * I / deltaConst))) : ℝ)

/-- Marginal information cost $\mathsf{M}_I(q, p, f)$ of a specific rectangular distribution `q`
relative to `p` and `f` (`subadd.tex:38-39`). -/
@[expose]
noncomputable def marginalInfoDist (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool) : EReal :=
  ⨆ (t : X × Y × M) (_ : t ∈ q.support), marginalInfoTerm I q p f t.1 t.2.1 t.2.2

/-- Marginal information $\mathsf{M}_I(p, f)$ of a protocol distribution `p` for computing `f`
(`main.tex:104-110`). -/
@[expose] noncomputable def marginalInfo (I : ℝ) (p : PMF (X × Y × M)) (f : X → Y → Bool) : EReal :=
  sInf { v : EReal | ∃ q : PMF (X × Y × M),
    IsRectangularDist (margXY p) q ∧ v = marginalInfoDist I q p f }

/-- Pointwise external marginal information cost at a triple `(x, y, m)` in the support of `q`. -/
@[expose] noncomputable def extMarginalInfoTerm (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool)
    (x : X) (y : Y) (m : M) : EReal :=
  if (p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0 then ⊤
  else
    ((Real.logb 2
      ((condXYGivenM q x y m / (margXY p (x, y)).toReal) *
       ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
       |condAdv q f m| ^ (-12 * I / deltaConst))) : ℝ)

/-- External marginal information cost $\mathsf{M}^{\mathsf{ext}}_I(q, p, f)$ of a specific
rectangular distribution `q`. -/
@[expose] noncomputable def extMarginalInfoDist (I : ℝ) (q p : PMF (X × Y × M))
    (f : X → Y → Bool) : EReal :=
  ⨆ (t : X × Y × M) (_ : t ∈ q.support), extMarginalInfoTerm I q p f t.1 t.2.1 t.2.2

/-- External marginal information $\mathsf{M}^{\mathsf{ext}}_I(p, f)$ of a protocol distribution `p`
for computing `f` (`main.tex:116-122`). -/
@[expose]
noncomputable def extMarginalInfo (I : ℝ) (p : PMF (X × Y × M)) (f : X → Y → Bool) : EReal :=
  sInf { v : EReal | ∃ q : PMF (X × Y × M),
    IsRectangularDist (margXY p) q ∧ v = extMarginalInfoDist I q p f }

omit [Fintype M] in
theorem marginalInfo_le_marginalInfoDist {I : ℝ} {q p : PMF (X × Y × M)}
    {f : X → Y → Bool} (hq : IsRectangularDist (margXY p) q) :
    marginalInfo I p f ≤ marginalInfoDist I q p f :=
  sInf_le ⟨q, hq, rfl⟩

omit [Fintype M] in
theorem extMarginalInfo_le_extMarginalInfoDist {I : ℝ} {q p : PMF (X × Y × M)}
    {f : X → Y → Bool} (hq : IsRectangularDist (margXY p) q) :
    extMarginalInfo I p f ≤ extMarginalInfoDist I q p f :=
  sInf_le ⟨q, hq, rfl⟩

omit [Fintype M] in
theorem marginalInfoTerm_le_marginalInfoDist {I : ℝ} {q p : PMF (X × Y × M)}
    {f : X → Y → Bool} {x : X} {y : Y} {m : M} (h : (x, y, m) ∈ q.support) :
    marginalInfoTerm I q p f x y m ≤ marginalInfoDist I q p f :=
  le_iSup₂ (f := fun (t : X × Y × M) (_ : t ∈ q.support) =>
    marginalInfoTerm I q p f t.1 t.2.1 t.2.2) (x, y, m) h

omit [Fintype M] in
theorem extMarginalInfoTerm_le_extMarginalInfoDist {I : ℝ} {q p : PMF (X × Y × M)}
    {f : X → Y → Bool} {x : X} {y : Y} {m : M} (h : (x, y, m) ∈ q.support) :
    extMarginalInfoTerm I q p f x y m ≤ extMarginalInfoDist I q p f :=
  le_iSup₂ (f := fun (t : X × Y × M) (_ : t ∈ q.support) =>
    extMarginalInfoTerm I q p f t.1 t.2.1 t.2.2) (x, y, m) h

end MarginalInfo

/-! ### Base-2 KL divergence, Gibbs' inequality, and Pinsker's inequality (`defs.tex:131-142`) -/

section Divergence

variable {U : Type*} [Fintype U]

/-- Base-2 Kullback–Leibler divergence $\mathbb{E}_{a(u)}[\log_2 (a(u) / b(u))]$
(`defs.tex:131-134`). -/
@[expose] noncomputable def klDivBits (a b : PMF U) : ℝ :=
  ∑ u : U, (a u).toReal * Real.logb 2 ((a u).toReal / (b u).toReal)

/-- Non-negativity of base-2 KL divergence (`eq:div-non-neg`, `defs.tex:139`). -/
theorem klDivBits_nonneg {a b : PMF U} (h : a.support ⊆ b.support) :
    0 ≤ klDivBits a b := by
  have hsum : klDivBits a b =
      (∑ u : U, (a u).toReal * Real.log ((a u).toReal / (b u).toReal)) / Real.log 2 := by
    unfold klDivBits
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Real.logb, mul_div_assoc]
  rw [hsum]
  exact div_nonneg (PMF.sum_mul_log_div_nonneg h) (Real.log_nonneg (by norm_num))

/-- The $\ell_1$ distance $\|a - b\|_1 = \sum_u |a(u) - b(u)|$ between finite PMFs. -/
@[expose] noncomputable def l1Dist (a b : PMF U) : ℝ :=
  ∑ u : U, |(a u).toReal - (b u).toReal|

/-- Pinsker's inequality in base-2 bits (`eq:pinsker-inequality`, `defs.tex:140`):
$\sqrt{\mathbb{E}_{a}[\log_2 (a(u) / b(u))]} \ge \|a - b\|_1 / 2$. -/
theorem pinsker_l1_bits {a b : PMF U} (h : a.support ⊆ b.support) :
    l1Dist a b / 2 ≤ Real.sqrt (klDivBits a b) := by
  have hkl : klDivBits a b =
      (∑ u : U, (a u).toReal * Real.log ((a u).toReal / (b u).toReal)) / Real.log 2 := by
    unfold klDivBits
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Real.logb, mul_div_assoc]
  have hdist : dist a b = l1Dist a b / 2 := by
    rw [Cslib.Probability.PMF.dist_eq]
    simp [l1Dist]
  have hpinsker := PMF.two_mul_dist_sq_le_sum_mul_log_div h
  rw [hdist] at hpinsker
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hsq : (l1Dist a b / 2) ^ 2 ≤ klDivBits a b := by
    rw [hkl, le_div_iff₀ hlog2_pos]
    have hl1_nonneg : 0 ≤ (l1Dist a b / 2) ^ 2 := sq_nonneg _
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq

end Divergence

/-! ### Multiplicativity of rectangular distributions (`cor:multiplicativity`, `defs.tex:76-84`) -/

section Multiplicativity

variable {X₁ X₂ Y₁ Y₂ M : Type*}
  [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype M]

/-- Product-input rectangular distribution on $(X_1 \times X_2) \times (Y_1 \times Y_2) \times M$
with respect to $\mu(x_1 y_1 x_2 y_2) = \mu_1(x_1 y_1) \mu_2(x_2 y_2)$. -/
@[expose] noncomputable def prodInputDist (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂)) :
    PMF ((X₁ × X₂) × (Y₁ × Y₂)) :=
  (μ₁.bind fun z₁ => μ₂.map fun z₂ => ((z₁.1, z₂.1), (z₁.2, z₂.2)))

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] in
theorem prodInputDist_apply (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂))
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    prodInputDist μ₁ μ₂ ((x₁, x₂), (y₁, y₂)) = μ₁ (x₁, y₁) * μ₂ (x₂, y₂) := by
  classical
  let e : (X₁ × Y₁) × (X₂ × Y₂) ≃ (X₁ × X₂) × (Y₁ × Y₂) :=
    { toFun := fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
      invFun := fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
      left_inv := fun z => by cases z with | mk a b => cases a; cases b; rfl
      right_inv := fun z => by cases z with | mk a b => cases a; cases b; rfl }
  have h1 : prodInputDist μ₁ μ₂ =
      (μ₁.bind fun z₁ => μ₂.map (z₁, ·)).map e := by
    simp only [prodInputDist, PMF.map_bind, PMF.map_comp]
    rfl
  rw [h1, PMF.map_equiv_apply, PMF.bind_map_prodMk_apply]
  rfl

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] in
theorem prodInputDist_apply_toReal (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂))
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    (prodInputDist μ₁ μ₂ ((x₁, x₂), (y₁, y₂))).toReal =
      (μ₁ (x₁, y₁)).toReal * (μ₂ (x₂, y₂)).toReal := by
  rw [prodInputDist_apply, ENNReal.toReal_mul]

/-- The marginal distribution of $w = (x_1, y_2, m)$. -/
@[expose] noncomputable def margW (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) : PMF (X₁ × Y₂ × M) :=
  v.map fun t => (t.1.1, t.2.1.2, t.2.2)

/-- The marginal distribution of $(y_1, w) = (x_1, y_1, y_2, m)$. -/
@[expose]
noncomputable def margYW (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) : PMF (Y₁ × (X₁ × Y₂ × M)) :=
  v.map fun t => (t.2.1.1, (t.1.1, t.2.1.2, t.2.2))

/-- The marginal distribution of $(x_2, w) = (x_1, x_2, y_2, m)$. -/
@[expose]
noncomputable def margXW (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) : PMF (X₂ × (X₁ × Y₂ × M)) :=
  v.map fun t => (t.1.2, (t.1.1, t.2.1.2, t.2.2))

omit [Fintype X₁] [Fintype Y₂] [Fintype M] in
theorem margW_apply_toReal (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (x₁ : X₁) (y₂ : Y₂) (m : M) :
    (margW v (x₁, y₂, m)).toReal =
      ∑ x₂ : X₂, ∑ y₁ : Y₁, (v ((x₁, x₂), (y₁, y₂), m)).toReal := by
  classical
  have htsum : margW v (x₁, y₂, m) =
      ∑ p : X₂ × Y₁, v ((x₁, p.1), (p.2, y₂), m) := by
    rw [margW, PMF.map_apply]
    rw [tsum_eq_sum (s := Finset.univ.image
      (fun p : X₂ × Y₁ => ((x₁, p.1), (p.2, y₂), m)))]
    · rw [Finset.sum_image (fun a _ b _ h => by
        injection h with h1 h2; injection h1 with _ hx2
        injection h2 with h21 _; injection h21 with hy1 _
        exact Prod.ext hx2 hy1)]
      simp
    · intro ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩, m'⟩ ht
      have hne : ¬((x₁, y₂, m) = (x₁', y₂', m')) := fun h => by
        injection h with hx1 hrest; injection hrest with hy2 hm
        subst hx1; subst hy2; subst hm
        exact ht (Finset.mem_image_of_mem _ (Finset.mem_univ (x₂', y₁')))
      simp [hne]
  rw [htsum, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top v _), Fintype.sum_prod_type]

omit [Fintype X₁] [Fintype Y₁] [Fintype Y₂] [Fintype M] in
theorem margYW_apply_toReal (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (x₁ : X₁) (y₁ : Y₁) (y₂ : Y₂) (m : M) :
    (margYW v (y₁, (x₁, y₂, m))).toReal = ∑ x₂ : X₂, (v ((x₁, x₂), (y₁, y₂), m)).toReal := by
  classical
  have htsum : margYW v (y₁, (x₁, y₂, m)) =
      ∑ x₂ : X₂, v ((x₁, x₂), (y₁, y₂), m) := by
    rw [margYW, PMF.map_apply]
    rw [tsum_eq_sum (s := Finset.univ.image
      (fun x₂ : X₂ => ((x₁, x₂), (y₁, y₂), m)))]
    · rw [Finset.sum_image (fun _ _ _ _ h => by
        injection h with h1 _; injection h1)]
      simp
    · intro ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩, m'⟩ ht
      have hne : ¬((y₁, (x₁, y₂, m)) = (y₁', (x₁', y₂', m'))) := fun h => by
        injection h with hy1 hrest; injection hrest with hx1 hrest2
        injection hrest2 with hy2 hm
        subst hy1; subst hx1; subst hy2; subst hm
        exact ht (Finset.mem_image_of_mem _ (Finset.mem_univ x₂'))
      simp [hne]
  rw [htsum, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top v _)]

omit [Fintype X₁] [Fintype X₂] [Fintype Y₂] [Fintype M] in
theorem margXW_apply_toReal (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (x₁ : X₁) (x₂ : X₂) (y₂ : Y₂) (m : M) :
    (margXW v (x₂, (x₁, y₂, m))).toReal = ∑ y₁ : Y₁, (v ((x₁, x₂), (y₁, y₂), m)).toReal := by
  classical
  have htsum : margXW v (x₂, (x₁, y₂, m)) =
      ∑ y₁ : Y₁, v ((x₁, x₂), (y₁, y₂), m) := by
    rw [margXW, PMF.map_apply]
    rw [tsum_eq_sum (s := Finset.univ.image
      (fun y₁ : Y₁ => ((x₁, x₂), (y₁, y₂), m)))]
    · rw [Finset.sum_image (fun _ _ _ _ h => by
        injection h with _ h2; injection h2 with h21 _; injection h21)]
      simp
    · intro ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩, m'⟩ ht
      have hne : ¬((x₂, (x₁, y₂, m)) = (x₂', (x₁', y₂', m'))) := fun h => by
        injection h with hx2 hrest; injection hrest with hx1 hrest2
        injection hrest2 with hy2 hm
        subst hx2; subst hx1; subst hy2; subst hm
        exact ht (Finset.mem_image_of_mem _ (Finset.mem_univ y₁'))
      simp [hne]
  rw [htsum, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top v _)]

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype M] in
/-- **Proposition (`cor:multiplicativity`, `defs.tex:76-84`)**:
For any distribution $v$ that is rectangular with respect to a product input distribution
$\mu_1(x_1 y_1) \mu_2(x_2 y_2)$ and any $w = (x_1, y_2, m)$:
1. $v(xy \mid w) = v(y_1 \mid w) \cdot v(x_2 \mid w)$,
2. $v(xw) \cdot v(yw) = v(xym) \cdot v(w)$,
3. $v(x_1 \mid y_1 m^{(1)}) \cdot v(x_2 \mid y_2 m^{(2)}) = v(x \mid ym)$,
4. $v(y_1 \mid x_1 m^{(1)}) \cdot v(y_2 \mid x_2 m^{(2)}) = v(y \mid xm)$. -/
theorem cor_multiplicativity [Finite X₂] [Finite Y₁] {μ₁ : PMF (X₁ × Y₁)} {μ₂ : PMF (X₂ × Y₂)}
    {v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)}
    (hv : IsRectangularDist (prodInputDist μ₁ μ₂) v)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) (m : M) :
    ((v ((x₁, x₂), (y₁, y₂), m)).toReal / (margW v (x₁, y₂, m)).toReal =
      ((margYW v (y₁, (x₁, y₂, m))).toReal / (margW v (x₁, y₂, m)).toReal) *
      ((margXW v (x₂, (x₁, y₂, m))).toReal / (margW v (x₁, y₂, m)).toReal)) ∧
    ((margXW v (x₂, (x₁, y₂, m))).toReal * (margYW v (y₁, (x₁, y₂, m))).toReal =
      (v ((x₁, x₂), (y₁, y₂), m)).toReal * (margW v (x₁, y₂, m)).toReal) ∧
    (((margYW v (y₁, (x₁, y₂, m))).toReal / (margYM v ((y₁, y₂), m)).toReal) *
      ((v ((x₁, x₂), (y₁, y₂), m)).toReal / (margYW v (y₁, (x₁, y₂, m))).toReal) =
      condXGivenYM v (x₁, x₂) (y₁, y₂) m) ∧
    (((margXW v (x₂, (x₁, y₂, m))).toReal / (margXM v ((x₁, x₂), m)).toReal) *
      ((v ((x₁, x₂), (y₁, y₂), m)).toReal / (margXW v (x₂, (x₁, y₂, m))).toReal) =
      condYGivenXM v (x₁, x₂) (y₁, y₂) m) := by
  have := Fintype.ofFinite X₂
  have := Fintype.ofFinite Y₁
  obtain ⟨A, B, _, _, hv⟩ := hv
  have h2 : (margXW v (x₂, (x₁, y₂, m))).toReal * (margYW v (y₁, (x₁, y₂, m))).toReal =
      (v ((x₁, x₂), (y₁, y₂), m)).toReal * (margW v (x₁, y₂, m)).toReal := by
    rw [margXW_apply_toReal, margYW_apply_toReal, margW_apply_toReal]
    simp only [hv, prodInputDist_apply_toReal]
    rw [Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂' _ => Finset.sum_congr rfl fun y₁' _ => ?_
    ring
  refine ⟨?_, h2, ?_, ?_⟩
  · by_cases hw : (margW v (x₁, y₂, m)).toReal = 0
    · simp [hw]
    · field_simp [hw]
      linarith
  · -- Part 3: note `v(x₁ | y₁ m⁽¹⁾) = v(y₁ w) / v(y m)` and `v(x₂ | y₂ m⁽²⁾) = v(xym) / v(y₁ w)`
    by_cases hyw : (margYW v (y₁, (x₁, y₂, m))).toReal = 0
    · have hv0 : (v ((x₁, x₂), (y₁, y₂), m)).toReal = 0 := by
        have hle : (v ((x₁, x₂), (y₁, y₂), m)).toReal ≤ (margYW v (y₁, (x₁, y₂, m))).toReal := by
          rw [margYW_apply_toReal]
          exact Finset.single_le_sum (f := fun a : X₂ => (v ((x₁, a), (y₁, y₂), m)).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x₂)
        linarith [ENNReal.toReal_nonneg (a := v ((x₁, x₂), (y₁, y₂), m))]
      simp [hyw, hv0, condXGivenYM]
    · unfold condXGivenYM
      field_simp [hyw]
  · -- Part 4: symmetric
    by_cases hxw : (margXW v (x₂, (x₁, y₂, m))).toReal = 0
    · have hv0 : (v ((x₁, x₂), (y₁, y₂), m)).toReal = 0 := by
        have hle : (v ((x₁, x₂), (y₁, y₂), m)).toReal ≤ (margXW v (x₂, (x₁, y₂, m))).toReal := by
          rw [margXW_apply_toReal]
          exact Finset.single_le_sum (f := fun b : Y₁ => (v ((x₁, x₂), (b, y₂), m)).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y₁)
        linarith [ENNReal.toReal_nonneg (a := v ((x₁, x₂), (y₁, y₂), m))]
      simp [hxw, hv0, condYGivenXM]
    · unfold condYGivenXM
      field_simp [hxw]

end Multiplicativity

/-! ### External equals internal marginal information on product inputs (`extproduct`) -/

section ExtProduct

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]

omit [Fintype X] [Fintype Y] [Fintype M] in
/-- For a distribution `q` rectangular with respect to a product distribution `μ`,
the conditional law `q(xy | m)` is a product distribution (`defs.tex:116-123`). -/
theorem condXYGivenM_eq_mul_of_rect_prod [Finite X] [Finite Y]
    {μ : PMF (X × Y)} {q : PMF (X × Y × M)}
    (hμ : IsProductDist μ) (hq : IsRectangularDist μ q) (x : X) (y : Y) (m : M) :
    condXYGivenM q x y m =
      ((margXM q (x, m)).toReal / (margM q m).toReal) *
      ((margYM q (y, m)).toReal / (margM q m).toReal) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨A, B, _, _, hq⟩ := hq
  have hμR := (isProductDist_toReal_iff μ).mp hμ
  have hprod : (margXM q (x, m)).toReal * (margYM q (y, m)).toReal =
      (q (x, y, m)).toReal * (margM q m).toReal := by
    rw [margXM_apply_toReal, margYM_apply_toReal, margM_apply_toReal]
    simp only [hq, hμR]
    rw [Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
    ring
  unfold condXYGivenM
  by_cases hm : (margM q m).toReal = 0
  · simp [hm]
  · field_simp [hm]
    linarith

omit [Fintype M] in
/-- **Lemma (`extproduct`, `defs.tex:112-114`)**: If the input distribution $p(xy) = \mu(xy)$ is a
product distribution, then $\mathsf{M}^{\mathsf{ext}}_I(p, f) = \mathsf{M}_I(p, f)$. -/
theorem extMarginalInfo_eq_marginalInfo_of_prod {p : PMF (X × Y × M)}
    (hprod : IsProductDist (margXY p)) (I : ℝ) (f : X → Y → Bool) :
    extMarginalInfo I p f = marginalInfo I p f := by
  have hterm : ∀ q : PMF (X × Y × M), IsRectangularDist (margXY p) q →
      extMarginalInfoDist I q p f = marginalInfoDist I q p f := by
    intro q hq
    unfold extMarginalInfoDist marginalInfoDist
    refine iSup_congr fun t => iSup_congr fun ht => ?_
    rcases t with ⟨x, y, m⟩
    unfold extMarginalInfoTerm marginalInfoTerm
    by_cases hzero : (p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0
    · simp [hzero]
    · simp only [hzero, ↓reduceIte]
      have hqpos : 0 < (q (x, y, m)).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff q (x, y, m)).mp ht) (PMF.apply_ne_top q _)
      have hxm_pos : 0 < (margXM q (x, m)).toReal := by
        rw [margXM_apply_toReal]
        exact lt_of_lt_of_le hqpos
          (Finset.single_le_sum (f := fun b : Y => (q (x, b, m)).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y))
      have hym_pos : 0 < (margYM q (y, m)).toReal := by
        rw [margYM_apply_toReal]
        exact lt_of_lt_of_le hqpos
          (Finset.single_le_sum (f := fun a : X => (q (a, y, m)).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x))
      have hm_pos : 0 < (margM q m).toReal := by
        rw [margM_apply_toReal]
        have hxm_eq : (margXM q (x, m)).toReal = ∑ y' : Y, (q (x, y', m)).toReal :=
          margXM_apply_toReal q x m
        exact lt_of_lt_of_le hxm_pos (by
          rw [hxm_eq]
          exact Finset.single_le_sum (f := fun a : X => ∑ y' : Y, (q (a, y', m)).toReal)
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
            (Finset.mem_univ x))
      have hppos : 0 < (p (x, y, m)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (not_or.mp hzero).1)
      have hpxy_pos : 0 < (margXY p (x, y)).toReal := by
        have hle : (p (x, y, m)).toReal ≤ (margXY p (x, y)).toReal :=
          ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply p (fun t => (t.1, t.2.1)) (x, y, m))
        exact lt_of_lt_of_le hppos hle
      have hpx_pos : 0 < ((margXY p).map Prod.fst x).toReal := by
        have hle : (margXY p (x, y)).toReal ≤ ((margXY p).map Prod.fst x).toReal :=
          ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.le_map_apply (margXY p) Prod.fst (x, y))
        exact lt_of_lt_of_le hpxy_pos hle
      have hpy_pos : 0 < ((margXY p).map Prod.snd y).toReal := by
        have hle : (margXY p (x, y)).toReal ≤ ((margXY p).map Prod.snd y).toReal :=
          ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.le_map_apply (margXY p) Prod.snd (x, y))
        exact lt_of_lt_of_le hpxy_pos hle
      have hratio : condXYGivenM q x y m / (margXY p (x, y)).toReal =
          (condXGivenYM q x y m / condXGivenY (margXY p) x y) *
          (condYGivenXM q x y m / condYGivenX (margXY p) x y) := by
        have hqxy := condXYGivenM_eq_mul_of_rect_prod hprod hq x y m
        have hpxy := (isProductDist_toReal_iff (margXY p)).mp hprod x y
        have hq_eq : (q (x, y, m)).toReal * (margM q m).toReal =
            (margXM q (x, m)).toReal * (margYM q (y, m)).toReal := by
          unfold condXYGivenM at hqxy
          field_simp [hm_pos.ne'] at hqxy
          linarith
        unfold condXGivenYM condYGivenXM condXGivenY condYGivenX condXYGivenM
        rw [hpxy]
        field_simp [hm_pos.ne', hxm_pos.ne', hym_pos.ne', hpx_pos.ne', hpy_pos.ne']
        nlinarith [hq_eq]
      rw [hratio]
  unfold extMarginalInfo marginalInfo
  congr 1
  ext v
  constructor <;> rintro ⟨q, hq, rfl⟩ <;> exact ⟨q, hq, (hterm q hq).symm ▸ rfl⟩

end ExtProduct

/-! ### Public Semantic API Lemmas -/

section DefsAPI

theorem boolSign_eq_ite (b : Bool) : boolSign b = if b then -1 else 1 := rfl

theorem tuplePow_apply {X Y : Type*} (f : X → Y → Bool) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) (i : Fin n) : tuplePow f n x y i = f (x i) (y i) := rfl

theorem xorPow_eq_foldl {X Y : Type*} (f : X → Y → Bool) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    xorPow f n x y = (List.ofFn fun i : Fin n => f (x i) (y i)).foldl xor false := rfl

@[simp] theorem protocolRoundsAux_output {X Y Z : Type*} (last : Option Bool) (z : Z) :
    protocolRoundsAux last (.output z : Protocol X Y Z) = 0 := rfl

@[simp] theorem protocolRoundsAux_alice_none {X Y Z : Type*} (a : X → Bool)
    (p₀ p₁ : Protocol X Y Z) :
    protocolRoundsAux none (.alice a p₀ p₁) =
      max (protocolRoundsAux (some false) p₀) (protocolRoundsAux (some false) p₁) + 1 := rfl

@[simp] theorem protocolRoundsAux_alice_false {X Y Z : Type*} (a : X → Bool)
    (p₀ p₁ : Protocol X Y Z) :
    protocolRoundsAux (some false) (.alice a p₀ p₁) =
      max (protocolRoundsAux (some false) p₀) (protocolRoundsAux (some false) p₁) := rfl

@[simp] theorem protocolRoundsAux_alice_true {X Y Z : Type*} (a : X → Bool)
    (p₀ p₁ : Protocol X Y Z) :
    protocolRoundsAux (some true) (.alice a p₀ p₁) =
      max (protocolRoundsAux (some false) p₀) (protocolRoundsAux (some false) p₁) + 1 := rfl

@[simp] theorem protocolRoundsAux_bob_none {X Y Z : Type*} (b : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    protocolRoundsAux none (.bob b p₀ p₁) =
      max (protocolRoundsAux (some true) p₀) (protocolRoundsAux (some true) p₁) + 1 := rfl

@[simp] theorem protocolRoundsAux_bob_false {X Y Z : Type*} (b : Y → Bool)
    (p₀ p₁ : Protocol X Y Z) :
    protocolRoundsAux (some false) (.bob b p₀ p₁) =
      max (protocolRoundsAux (some true) p₀) (protocolRoundsAux (some true) p₁) + 1 := rfl

@[simp] theorem protocolRoundsAux_bob_true {X Y Z : Type*} (b : Y → Bool)
    (p₀ p₁ : Protocol X Y Z) :
    protocolRoundsAux (some true) (.bob b p₀ p₁) =
      max (protocolRoundsAux (some true) p₀) (protocolRoundsAux (some true) p₁) := rfl

theorem protocolRounds_eq_aux {X Y Z : Type*} (p : Protocol X Y Z) :
    protocolRounds p = protocolRoundsAux none p := rfl

theorem protoSuccessAt_eq_sub {X Y Z : Type*} (π : PublicCoin X Y Z) (f : X → Y → Z)
    (x : X) (y : Y) :
    protoSuccessAt π f x y = 1 - π.errorProb (fun a b z => f a b = z) x y := rfl

theorem protoAdvAt_eq_sub {X Y : Type*} (π : PublicCoin X Y Bool) (f : X → Y → Bool)
    (x : X) (y : Y) :
    protoAdvAt π f x y = 1 - 2 * π.errorProb (fun a b z => f a b = z) x y := rfl

theorem protoSuccessDist_eq_sum {X Y Z : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) :
    protoSuccessDist π μ f = ∑ xy : X × Y, (μ xy).toReal * protoSuccessAt π f xy.1 xy.2 := rfl

theorem protoAdvDist_eq_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Bool) (μ : PMF (X × Y)) (f : X → Y → Bool) :
    protoAdvDist π μ f = ∑ xy : X × Y, (μ xy).toReal * protoAdvAt π f xy.1 xy.2 := rfl

theorem adv_eq_sSup {X Y : Type*} (C : ℝ) (f : X → Y → Bool) :
    adv C f = sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
      ∀ x y, v ≤ protoAdvAt π f x y } := rfl

theorem advDist_eq_sSup {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) :
    advDist μ C f = sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
      v = protoAdvDist π μ f } := rfl

theorem advRounds_eq_sSup {X Y : Type*} (r : ℕ) (C : ℝ) (f : X → Y → Bool) :
    advRounds r C f = sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
      ∀ x y, v ≤ protoAdvAt π f x y } := rfl

theorem advDistRounds_eq_sSup {X Y : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) :
    advDistRounds r μ C f = sSup { v : ℝ | ∃ π : PublicCoin X Y Bool,
      PublicCoinHasCostRounds π C r ∧ v = protoAdvDist π μ f } := rfl

theorem suc_eq_sSup {X Y Z : Type*} (C : ℝ) (f : X → Y → Z) :
    suc C f = sSup { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧
      ∀ x y, v ≤ protoSuccessAt π f x y } := rfl

theorem sucDist_eq_sSup {X Y Z : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Z) :
    sucDist μ C f = sSup { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧
      v = protoSuccessDist π μ f } := rfl

theorem sucRounds_eq_sSup {X Y Z : Type*} (r : ℕ) (C : ℝ) (f : X → Y → Z) :
    sucRounds r C f = sSup { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCostRounds π C r ∧
      ∀ x y, v ≤ protoSuccessAt π f x y } := rfl

theorem sucDistRounds_eq_sSup {X Y Z : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Z) :
    sucDistRounds r μ C f = sSup { v : ℝ | ∃ π : PublicCoin X Y Z,
      PublicCoinHasCostRounds π C r ∧ v = protoSuccessDist π μ f } := rfl

theorem margXY_eq_map {X Y M : Type*} (p : PMF (X × Y × M)) :
    margXY p = p.map fun t => (t.1, t.2.1) := rfl

theorem margX_eq_map {X Y M : Type*} (p : PMF (X × Y × M)) : margX p = p.map Prod.fst := rfl

theorem margY_eq_map {X Y M : Type*} (p : PMF (X × Y × M)) : margY p = p.map fun t => t.2.1 := rfl

theorem margM_eq_map {X Y M : Type*} (p : PMF (X × Y × M)) : margM p = p.map fun t => t.2.2 := rfl

theorem margXM_eq_map {X Y M : Type*} (p : PMF (X × Y × M)) :
    margXM p = p.map fun t => (t.1, t.2.2) := rfl

theorem margYM_eq_map {X Y M : Type*} (p : PMF (X × Y × M)) :
    margYM p = p.map fun t => (t.2.1, t.2.2) := rfl

theorem margXY_map_fst {X Y M : Type*} (p : PMF (X × Y × M)) :
    (margXY p).map Prod.fst = margX p := by simp [margXY, margX, PMF.map_comp, Function.comp_def]

theorem margXY_map_snd {X Y M : Type*} (p : PMF (X × Y × M)) :
    (margXY p).map Prod.snd = margY p := by simp [margXY, margY, PMF.map_comp, Function.comp_def]

theorem condXGivenYM_eq_div {X Y M : Type*} (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) :
    condXGivenYM p x y m = (p (x, y, m)).toReal / (margYM p (y, m)).toReal := rfl

theorem condYGivenXM_eq_div {X Y M : Type*} (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) :
    condYGivenXM p x y m = (p (x, y, m)).toReal / (margXM p (x, m)).toReal := rfl

theorem condXYGivenM_eq_div {X Y M : Type*} (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) :
    condXYGivenM p x y m = (p (x, y, m)).toReal / (margM p m).toReal := rfl

theorem condMGivenXY_eq_div {X Y M : Type*} (p : PMF (X × Y × M)) (x : X) (y : Y) (m : M) :
    condMGivenXY p x y m = (p (x, y, m)).toReal / (margXY p (x, y)).toReal := rfl

theorem condXGivenY_eq_div {X Y : Type*} (μ : PMF (X × Y)) (x : X) (y : Y) :
    condXGivenY μ x y = (μ (x, y)).toReal / (μ.map Prod.snd y).toReal := rfl

theorem condYGivenX_eq_div {X Y : Type*} (μ : PMF (X × Y)) (x : X) (y : Y) :
    condYGivenX μ x y = (μ (x, y)).toReal / (μ.map Prod.fst x).toReal := rfl

theorem condAdv_eq_sum {X Y M : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y × M)) (f : X → Y → Bool) (m : M) :
    condAdv q f m = ∑ x : X, ∑ y : Y, condXYGivenM q x y m * boolSign (f x y) := rfl

theorem expectedCondAdv_eq_sum {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]
    (q : PMF (X × Y × M)) (f : X → Y → Bool) :
    expectedCondAdv q f = ∑ m : M, (margM q m).toReal * |condAdv q f m| := rfl

theorem prefixLT_apply {r : ℕ} {M : Fin (r + 1) → Type*} (m : Transcript M) (i : Fin (r + 1))
    (j : {j : Fin (r + 1) // j.val < i.val}) : prefixLT m i j = m j.1 := rfl

theorem prefixLE_apply {r : ℕ} {M : Fin (r + 1) → Type*} (m : Transcript M) (i : Fin (r + 1))
    (j : {j : Fin (r + 1) // j.val ≤ i.val}) : prefixLE m i j = m j.1 := rfl

theorem margM0_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) : margM0 p = p.map fun t => t.2.2 0 := rfl

theorem margXPrefixLT_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) :
    margXPrefixLT p i = p.map fun t => (t.1, prefixLT t.2.2 i) := rfl

theorem margXPrefixLE_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) :
    margXPrefixLE p i = p.map fun t => (t.1, prefixLE t.2.2 i) := rfl

theorem margYPrefixLT_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) :
    margYPrefixLT p i = p.map fun t => (t.2.1, prefixLT t.2.2 i) := rfl

theorem margYPrefixLE_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) :
    margYPrefixLE p i = p.map fun t => (t.2.1, prefixLE t.2.2 i) := rfl

theorem margXYPrefixLT_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) :
    margXYPrefixLT p i = p.map fun t => (t.1, t.2.1, prefixLT t.2.2 i) := rfl

theorem margXYPrefixLE_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) :
    margXYPrefixLE p i = p.map fun t => (t.1, t.2.1, prefixLE t.2.2 i) := rfl

theorem margPrefixLT_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) :
    margPrefixLT p i = p.map fun t => prefixLT t.2.2 i := rfl

theorem margPrefixLE_eq_map {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) :
    margPrefixLE p i = p.map fun t => prefixLE t.2.2 i := rfl

theorem condMsgGivenX_eq_div {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (x : X) (m : Transcript M) :
    condMsgGivenX p i x m =
      (margXPrefixLE p i (x, prefixLE m i)).toReal /
        (margXPrefixLT p i (x, prefixLT m i)).toReal := rfl

theorem condMsgGivenY_eq_div {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (y : Y) (m : Transcript M) :
    condMsgGivenY p i y m =
      (margYPrefixLE p i (y, prefixLE m i)).toReal /
        (margYPrefixLT p i (y, prefixLT m i)).toReal := rfl

theorem condMsgGivenXY_eq_div {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (x : X) (y : Y) (m : Transcript M) :
    condMsgGivenXY p i x y m =
      (margXYPrefixLE p i (x, y, prefixLE m i)).toReal /
        (margXYPrefixLT p i (x, y, prefixLT m i)).toReal := rfl

theorem condMsgGivenPrefix_eq_div {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (m : Transcript M) :
    condMsgGivenPrefix p i m =
      (margPrefixLE p i (prefixLE m i)).toReal /
        (margPrefixLT p i (prefixLT m i)).toReal := rfl

theorem deltaConst_eq_val : deltaConst = 1 / 15 := rfl

theorem marginalInfoTerm_eq_ite {X Y M : Type*} [Fintype X] [Fintype Y]
    (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool) (x : X) (y : Y) (m : M) :
    marginalInfoTerm I q p f x y m =
      if (p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0 then (⊤ : EReal)
      else ((Real.logb 2
        ((condXGivenYM q x y m / condXGivenY (margXY p) x y) *
         (condYGivenXM q x y m / condYGivenX (margXY p) x y) *
         ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
         |condAdv q f m| ^ (-12 * I / deltaConst))) : ℝ) := rfl

theorem marginalInfoDist_eq_iSup {X Y M : Type*} [Fintype X] [Fintype Y]
    (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool) :
    marginalInfoDist I q p f =
      ⨆ (t : X × Y × M) (_ : t ∈ q.support), marginalInfoTerm I q p f t.1 t.2.1 t.2.2 := rfl

theorem marginalInfo_eq_sInf {X Y M : Type*} [Fintype X] [Fintype Y]
    (I : ℝ) (p : PMF (X × Y × M)) (f : X → Y → Bool) :
    marginalInfo I p f = sInf { v : EReal | ∃ q : PMF (X × Y × M),
      IsRectangularDist (margXY p) q ∧ v = marginalInfoDist I q p f } := rfl

theorem extMarginalInfoTerm_eq_ite {X Y M : Type*} [Fintype X] [Fintype Y]
    (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool) (x : X) (y : Y) (m : M) :
    extMarginalInfoTerm I q p f x y m =
      if (p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0 then (⊤ : EReal)
      else ((Real.logb 2
        ((condXYGivenM q x y m / (margXY p (x, y)).toReal) *
         ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
         |condAdv q f m| ^ (-12 * I / deltaConst))) : ℝ) := rfl

theorem extMarginalInfoDist_eq_iSup {X Y M : Type*} [Fintype X] [Fintype Y]
    (I : ℝ) (q p : PMF (X × Y × M)) (f : X → Y → Bool) :
    extMarginalInfoDist I q p f =
      ⨆ (t : X × Y × M) (_ : t ∈ q.support), extMarginalInfoTerm I q p f t.1 t.2.1 t.2.2 := rfl

theorem klDivBits_eq_sum {U : Type*} [Fintype U] (a b : PMF U) :
    klDivBits a b = ∑ u : U, (a u).toReal * Real.logb 2 ((a u).toReal / (b u).toReal) := rfl

theorem l1Dist_eq_sum {U : Type*} [Fintype U] (a b : PMF U) :
    l1Dist a b = ∑ u : U, |(a u).toReal - (b u).toReal| := rfl

theorem margW_eq_map {X₁ X₂ Y₁ Y₂ M : Type*} (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) :
    margW v = v.map fun t => (t.1.1, t.2.1.2, t.2.2) := rfl

theorem margYW_eq_map {X₁ X₂ Y₁ Y₂ M : Type*} (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) :
    margYW v = v.map fun t => (t.2.1.1, (t.1.1, t.2.1.2, t.2.2)) := rfl

theorem margXW_eq_map {X₁ X₂ Y₁ Y₂ M : Type*} (v : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) :
    margXW v = v.map fun t => (t.1.2, (t.1.1, t.2.1.2, t.2.2)) := rfl

end DefsAPI

end Papers.arxiv_2312_03076
