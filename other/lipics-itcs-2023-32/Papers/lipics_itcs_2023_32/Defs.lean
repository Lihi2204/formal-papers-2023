module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Defs
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate Games: Core Definitions and Non-Signaling Characterization

This module formalizes the core definitions and Proposition 3 from Section 2 of *Certificate Games*
(Chakraborty, Gál, Laplante, Mittal, Sunny, ITCS 2023):

- **Definition 1**: Certificate games for (possibly partial) Boolean functions
  (`PartialBooleanFunction`, `ZeroInputs`, `OneInputs`, `DetStrategy`, `IsCorrect`).
- **Definition 2**: Non-signaling strategies (`IsNonSignaling`).
- **Proposition 3**: Affine-combination characterization of non-signaling strategies
  (`isNonSignaling_iff_exists_affine`).
- **Definition 4**: Private-coin certificate game complexity (`privateWinProb`, `privateCG`).
- **Definition 5**: Public-coin certificate game complexity (`publicWinProb`, `publicCG`).
- **Section 2.2**: Shared-entanglement (quantum) certificate game complexity (`quantumWinProb`,
  `quantumCG`), built on `Cslib.PCP.QuantumStrategy`.
- **Definition 6**: Non-signaling certificate game complexity (`nonSignalingWinProb`,
  `nonSignalingCG`).
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Cslib.BitString Finset Function
open scoped BigOperators

/-! ## Partial Boolean functions and certificate games (Definition 1) -/

/-- A (possibly partial) Boolean function on `n` bits: `some false` is `0`, `some true` is `1`,
and `none` is undefined. -/
abbrev PartialBooleanFunction (n : ℕ) : Type :=
  BitString n → Option Bool

/-- Embed a total Boolean function as a partial Boolean function. -/
@[expose] def ofTotal {n : ℕ} (f : BooleanFunction n) : PartialBooleanFunction n :=
  fun x => some (f x)

/-- A partial Boolean function is nonconstant when both `f⁻¹(0)` and `f⁻¹(1)` are nonempty. -/
@[expose] def IsNonconstant {n : ℕ} (f : PartialBooleanFunction n) : Prop :=
  (∃ x, f x = some false) ∧ (∃ y, f y = some true)

/-- The `0`-inputs `f⁻¹(0)` of a partial Boolean function `f`. -/
abbrev ZeroInputs {n : ℕ} (f : PartialBooleanFunction n) : Type :=
  {x : BitString n // f x = some false}

/-- The `1`-inputs `f⁻¹(1)` of a partial Boolean function `f`. -/
abbrev OneInputs {n : ℕ} (f : PartialBooleanFunction n) : Type :=
  {y : BitString n // f y = some true}

/-- The defined inputs `f⁻¹(0) ∪ f⁻¹(1)` of a partial Boolean function `f`. -/
abbrev DefinedInputs {n : ℕ} (f : PartialBooleanFunction n) : Type :=
  {z : BitString n // (f z).isSome}

/-- For a nonconstant total Boolean function, `ofTotal f` is nonconstant. -/
theorem isNonconstant_ofTotal {n : ℕ} {f : BooleanFunction n} (h : ∃ x y, f x ≠ f y) :
    IsNonconstant (ofTotal f) := by
  obtain ⟨x, y, hxy⟩ := h
  cases hx : f x <;> cases hy : f y
  · exact absurd (hx.trans hy.symm) hxy
  · exact ⟨⟨x, by simp [ofTotal, hx]⟩, ⟨y, by simp [ofTotal, hy]⟩⟩
  · exact ⟨⟨y, by simp [ofTotal, hy]⟩, ⟨x, by simp [ofTotal, hx]⟩⟩
  · exact absurd (hx.trans hy.symm) hxy

theorem nonempty_zeroInputs {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    Nonempty (ZeroInputs f) :=
  ⟨⟨hf.1.choose, hf.1.choose_spec⟩⟩

theorem nonempty_oneInputs {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    Nonempty (OneInputs f) :=
  ⟨⟨hf.2.choose, hf.2.choose_spec⟩⟩

theorem exists_ne_of_zero_one {n : ℕ} {f : PartialBooleanFunction n}
    (x : ZeroInputs f) (y : OneInputs f) : ∃ i : Fin n, x.1 i ≠ y.1 i := by
  by_contra h
  push Not at h
  have hxy : x.1 = y.1 := funext h
  have h0 := x.2
  rw [hxy, y.2] at h0
  cases h0

theorem pos_of_isNonconstant {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    0 < n := by
  obtain ⟨x⟩ := nonempty_zeroInputs hf
  obtain ⟨y⟩ := nonempty_oneInputs hf
  obtain ⟨i, _⟩ := exists_ne_of_zero_one x y
  exact i.pos

/-- A pair of deterministic strategies `(A, B)` for the certificate game of `f`: Alice maps
`f⁻¹(0)` to `Fin n`, and Bob maps `f⁻¹(1)` to `Fin n`. -/
abbrev DetStrategy {n : ℕ} (f : PartialBooleanFunction n) : Type :=
  (ZeroInputs f → Fin n) × (OneInputs f → Fin n)

/-- A deterministic strategy pair `(A, B)` is correct on `(x, y)` iff `A(x) = B(y)` and `x` and
`y` differ at that coordinate. -/
@[expose] def IsCorrect {n : ℕ} {f : PartialBooleanFunction n}
    (S : DetStrategy f) (x : ZeroInputs f) (y : OneInputs f) : Prop :=
  S.1 x = S.2 y ∧ x.1 (S.1 x) ≠ y.1 (S.1 x)

instance {n : ℕ} {f : PartialBooleanFunction n} (S : DetStrategy f)
    (x : ZeroInputs f) (y : OneInputs f) : Decidable (IsCorrect S x y) :=
  inferInstanceAs (Decidable (S.1 x = S.2 y ∧ x.1 (S.1 x) ≠ y.1 (S.1 x)))

/-! ## Non-signaling strategies (Definition 2 and Proposition 3) -/

/-- **Definition 2 (Non-signaling strategy)**: a family of distributions `p x y a b` over `A × B`
whose Alice and Bob marginals are independent of the other player's input. -/
@[expose] def IsNonSignaling {X Y A B : Type*} [Fintype A] [Fintype B]
    (p : X → Y → A → B → ℝ) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧
  (∀ x y, ∑ a, ∑ b, p x y a b = 1) ∧
  (∀ x y y' a, ∑ b, p x y a b = ∑ b, p x y' a b) ∧
  (∀ x x' y b, ∑ a, p x y a b = ∑ a, p x' y a b)

/-- The correlation induced by an affine combination `lam` of deterministic strategy pairs. -/
@[expose] def affineCorr {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (lam : (X → A) × (Y → B) → ℝ) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  ∑ S : (X → A) × (Y → B), if S.1 x = a ∧ S.2 y = b then lam S else 0

theorem sum_affineCorr_snd {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (lam : (X → A) × (Y → B) → ℝ) (x : X) (y : Y) (a : A) :
    ∑ b, affineCorr lam x y a b =
      ∑ S : (X → A) × (Y → B), if S.1 x = a then lam S else 0 := by
  simp only [affineCorr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.1 x = a <;> simp [h]

theorem sum_affineCorr_fst {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (lam : (X → A) × (Y → B) → ℝ) (x : X) (y : Y) (b : B) :
    ∑ a, affineCorr lam x y a b =
      ∑ S : (X → A) × (Y → B), if S.2 y = b then lam S else 0 := by
  simp only [affineCorr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.2 y = b <;> simp [h]

theorem sum_sum_affineCorr {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (lam : (X → A) × (Y → B) → ℝ) (x : X) (y : Y) :
    ∑ a, ∑ b, affineCorr lam x y a b = ∑ S : (X → A) × (Y → B), lam S := by
  simp_rw [sum_affineCorr_snd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp

private theorem affineCorr_add {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (f g : (X → A) × (Y → B) → ℝ) (x : X) (y : Y) (a : A) (b : B) :
    affineCorr (fun S => f S + g S) x y a b =
      affineCorr f x y a b + affineCorr g x y a b := by
  simp only [affineCorr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

private theorem affineCorr_sub {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (f g : (X → A) × (Y → B) → ℝ) (x : X) (y : Y) (a : A) (b : B) :
    affineCorr (fun S => f S - g S) x y a b =
      affineCorr f x y a b - affineCorr g x y a b := by
  simp only [affineCorr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

private theorem affineCorr_const_mul {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (c : ℝ) (f : (X → A) × (Y → B) → ℝ) (x : X) (y : Y) (a : A) (b : B) :
    affineCorr (fun S => c * f S) x y a b = c * affineCorr f x y a b := by
  simp only [affineCorr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

private theorem affineCorr_sum {X Y A B ι : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (s : Finset ι) (f : ι → (X → A) × (Y → B) → ℝ) (x : X) (y : Y) (a : A) (b : B) :
    affineCorr (fun S => ∑ i ∈ s, f i S) x y a b =
      ∑ i ∈ s, affineCorr (f i) x y a b := by
  simp only [affineCorr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp

private theorem affineCorr_single {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (S₀ : (X → A) × (Y → B)) (x : X) (y : Y) (a : A) (b : B) :
    affineCorr (fun S => if S = S₀ then (1 : ℝ) else 0) x y a b =
      if S₀.1 x = a ∧ S₀.2 y = b then 1 else 0 := by
  unfold affineCorr
  rw [Finset.sum_eq_single S₀]
  · simp
  · intro S _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition 3 (Characterization of non-signaling strategies)**: a correlation `p` is
non-signaling if and only if it is induced by an affine combination `lam` of deterministic
strategy pairs summing to `1` whose induced correlations are nonnegative. -/
theorem isNonSignaling_iff_exists_affine {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (p : X → Y → A → B → ℝ) :
    IsNonSignaling p ↔
      ∃ lam : (X → A) × (Y → B) → ℝ,
        (∑ S, lam S = 1) ∧
        (∀ x y a b, 0 ≤ affineCorr lam x y a b) ∧
        (∀ x y a b, p x y a b = affineCorr lam x y a b) := by
  constructor
  · rintro ⟨hnn, hsum, hnsA, hnsB⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let A₀ : X → A := fun _ => a₀
    let B₀ : Y → B := fun _ => b₀
    let S₀ : (X → A) × (Y → B) := (A₀, B₀)
    let δ : (X → A) × (Y → B) → ((X → A) × (Y → B) → ℝ) :=
      fun T S => if S = T then 1 else 0
    have hsum_δ : ∀ T, ∑ S : (X → A) × (Y → B), δ T S = 1 := fun T => by simp [δ]
    by_cases hX : Nonempty X
    · by_cases hY : Nonempty Y
      · obtain ⟨x₀⟩ := hX
        obtain ⟨y₀⟩ := hY
        let pA : X → A → ℝ := fun x a => ∑ b, p x y₀ a b
        let pB : Y → B → ℝ := fun y b => ∑ a, p x₀ y a b
        let Aupd : X → A → (X → A) := fun x a => Function.update A₀ x a
        let Bupd : Y → B → (Y → B) := fun y b => Function.update B₀ y b
        let eA : X → A → ((X → A) × (Y → B) → ℝ) :=
          fun x a S => δ (Aupd x a, B₀) S - δ S₀ S
        let eB : Y → B → ((X → A) × (Y → B) → ℝ) :=
          fun y b S => δ (A₀, Bupd y b) S - δ S₀ S
        let eAB : X → Y → A → B → ((X → A) × (Y → B) → ℝ) :=
          fun x y a b S =>
            δ (Aupd x a, Bupd y b) S - δ (Aupd x a, B₀) S - δ (A₀, Bupd y b) S + δ S₀ S
        let lam : (X → A) × (Y → B) → ℝ := fun S =>
          δ S₀ S
          + ∑ x : X, ∑ a ∈ Finset.univ.erase a₀, pA x a * eA x a S
          + ∑ y : Y, ∑ b ∈ Finset.univ.erase b₀, pB y b * eB y b S
          + ∑ x : X, ∑ y : Y, ∑ a ∈ Finset.univ.erase a₀, ∑ b ∈ Finset.univ.erase b₀,
              p x y a b * eAB x y a b S
        -- Total sum of `lam` is `1`.
        have hlam_sum : ∑ S, lam S = 1 := by
          have heA_sum : ∀ x a, ∑ S, eA x a S = 0 := fun x a => by
            simp [eA, Finset.sum_sub_distrib, hsum_δ]
          have heB_sum : ∀ y b, ∑ S, eB y b S = 0 := fun y b => by
            simp [eB, Finset.sum_sub_distrib, hsum_δ]
          have heAB_sum : ∀ x y a b, ∑ S, eAB x y a b S = 0 := fun x y a b => by
            simp only [eAB, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_δ]; ring
          simp only [lam, Finset.sum_add_distrib]
          have h1 : ∑ S, δ S₀ S = 1 := hsum_δ S₀
          have h2 : ∑ S, ∑ x : X, ∑ a ∈ Finset.univ.erase a₀, pA x a * eA x a S = 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun x _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ => ?_
            rw [← Finset.mul_sum, heA_sum, mul_zero]
          have h3 : ∑ S, ∑ y : Y, ∑ b ∈ Finset.univ.erase b₀, pB y b * eB y b S = 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ => ?_
            rw [← Finset.mul_sum, heB_sum, mul_zero]
          have h4 : ∑ S, ∑ x : X, ∑ y : Y, ∑ a ∈ Finset.univ.erase a₀,
              ∑ b ∈ Finset.univ.erase b₀, p x y a b * eAB x y a b S = 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun x _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ => ?_
            rw [← Finset.mul_sum, heAB_sum, mul_zero]
          linarith
        -- Evaluate `affineCorr` of `eA`, `eB`, `eAB` using linearity.
        have hAupd : ∀ x a x' a', a' ≠ a₀ → (Aupd x a x' = a' ↔ x = x' ∧ a = a') := by
          intro x a x' a' ha'
          simp only [Aupd, A₀]
          constructor
          · intro h
            by_cases hx : x' = x
            · subst hx; simp only [Function.update_self] at h; exact ⟨rfl, h⟩
            · rw [Function.update_of_ne hx] at h; exact absurd h.symm ha'
          · rintro ⟨rfl, rfl⟩; simp
        have hBupd : ∀ y b y' b', b' ≠ b₀ → (Bupd y b y' = b' ↔ y = y' ∧ b = b') := by
          intro y b y' b' hb'
          simp only [Bupd, B₀]
          constructor
          · intro h
            by_cases hy : y' = y
            · subst hy; simp only [Function.update_self] at h; exact ⟨rfl, h⟩
            · rw [Function.update_of_ne hy] at h; exact absurd h.symm hb'
          · rintro ⟨rfl, rfl⟩; simp
        have hδ : ∀ T x' y' a' b', affineCorr (δ T) x' y' a' b' =
            if T.1 x' = a' ∧ T.2 y' = b' then 1 else 0 := fun T x' y' a' b' =>
          affineCorr_single T x' y' a' b'
        have hcorr_expand : ∀ x' y' a' b',
            affineCorr lam x' y' a' b' =
              affineCorr (δ S₀) x' y' a' b'
              + ∑ x : X, ∑ a ∈ Finset.univ.erase a₀, pA x a * affineCorr (eA x a) x' y' a' b'
              + ∑ y : Y, ∑ b ∈ Finset.univ.erase b₀, pB y b * affineCorr (eB y b) x' y' a' b'
              + ∑ x : X, ∑ y : Y, ∑ a ∈ Finset.univ.erase a₀, ∑ b ∈ Finset.univ.erase b₀,
                  p x y a b * affineCorr (eAB x y a b) x' y' a' b' := by
          intro x' y' a' b'
          simp only [lam, affineCorr_add, affineCorr_sum, affineCorr_const_mul]
        -- Case 1: `a' ≠ a₀` and `b' ≠ b₀`.
        have hcorr_eval : ∀ x' y' a' b', a' ≠ a₀ → b' ≠ b₀ →
            affineCorr lam x' y' a' b' = p x' y' a' b' := by
          intro x' y' a' b' ha' hb'
          rw [hcorr_expand]
          have h1 : affineCorr (δ S₀) x' y' a' b' = 0 := by
            rw [hδ]; simp [S₀, A₀, B₀, ha'.symm, hb'.symm]
          have h2 : ∀ x a, affineCorr (eA x a) x' y' a' b' = 0 := fun x a => by
            simp only [eA, affineCorr_sub, hδ, S₀, B₀, hb'.symm, and_false, ↓reduceIte, sub_self]
          have h3 : ∀ y b, affineCorr (eB y b) x' y' a' b' = 0 := fun y b => by
            simp only [eB, affineCorr_sub, hδ, S₀, A₀, ha'.symm, false_and, ↓reduceIte, sub_self]
          have h4 : ∀ x y a b, affineCorr (eAB x y a b) x' y' a' b' =
              if x = x' ∧ y = y' ∧ a = a' ∧ b = b' then 1 else 0 := fun x y a b => by
            simp only [eAB, affineCorr_add, affineCorr_sub, hδ, S₀, A₀, B₀,
              ha'.symm, hb'.symm, and_false, false_and, ↓reduceIte, sub_zero, add_zero,
              hAupd x a x' a' ha', hBupd y b y' b' hb']
            by_cases hc : x = x' ∧ y = y' ∧ a = a' ∧ b = b'
            · rcases hc with ⟨rfl, rfl, rfl, rfl⟩; simp
            · have hnc : ¬ ((x = x' ∧ a = a') ∧ y = y' ∧ b = b') := fun h =>
                hc ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩
              simp [hc, hnc]
          simp only [h1, h2, h3, h4, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
          rw [Finset.sum_eq_single x']
          · rw [Finset.sum_eq_single y']
            · rw [Finset.sum_eq_single a']
              · rw [Finset.sum_eq_single b']
                · simp
                · intro b _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_erase.2 ⟨hb', Finset.mem_univ _⟩) h
              · intro a _ ha; simp [ha]
              · intro h; exact absurd (Finset.mem_erase.2 ⟨ha', Finset.mem_univ _⟩) h
            · intro y _ hy; simp [hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        -- Case 2: Alice marginal for `a' ≠ a₀`.
        have hmargA : ∀ x' y' a', a' ≠ a₀ → ∑ b', affineCorr lam x' y' a' b' = pA x' a' := by
          intro x' y' a' ha'
          simp_rw [hcorr_expand]
          simp only [Finset.sum_add_distrib]
          have h1 : ∑ b', affineCorr (δ S₀) x' y' a' b' = 0 := by
            refine Finset.sum_eq_zero fun b' _ => ?_
            rw [hδ]; simp [S₀, A₀, ha'.symm]
          have h2 : ∑ b', ∑ x : X, ∑ a ∈ Finset.univ.erase a₀,
              pA x a * affineCorr (eA x a) x' y' a' b' = pA x' a' := by
            rw [Finset.sum_comm]
            have hstep : ∀ x, ∑ b', ∑ a ∈ Finset.univ.erase a₀,
                pA x a * affineCorr (eA x a) x' y' a' b' =
                ∑ a ∈ Finset.univ.erase a₀, if x = x' ∧ a = a' then pA x' a' else 0 := by
              intro x
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.mul_sum]
              have hs : ∑ b', affineCorr (eA x a) x' y' a' b' =
                  if x = x' ∧ a = a' then 1 else 0 := by
                simp only [eA, affineCorr_sub, Finset.sum_sub_distrib, sum_affineCorr_snd]
                have hd : ∀ T : (X → A) × (Y → B),
                    (∑ S : (X → A) × (Y → B), if S.1 x' = a' then δ T S else 0) =
                      if T.1 x' = a' then 1 else 0 := fun T => by
                  rw [Finset.sum_eq_single T]
                  · simp [δ]
                  · intro S _ hne; simp [δ, hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hd, hd]
                simp [S₀, A₀, ha'.symm, hAupd x a x' a' ha']
              rw [hs]
              by_cases hc : x = x' ∧ a = a'
              · rcases hc with ⟨rfl, rfl⟩; simp
              · simp [hc]
            simp_rw [hstep]
            rw [Finset.sum_eq_single x']
            · rw [Finset.sum_eq_single a']
              · simp
              · intro a _ ha; simp [ha]
              · intro h; exact absurd (Finset.mem_erase.2 ⟨ha', Finset.mem_univ _⟩) h
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h3 : ∑ b', ∑ y : Y, ∑ b ∈ Finset.univ.erase b₀,
              pB y b * affineCorr (eB y b) x' y' a' b' = 0 := by
            refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun y _ =>
              Finset.sum_eq_zero fun b _ => ?_
            simp only [eB, affineCorr_sub, hδ, S₀, A₀, ha'.symm, false_and,
              ↓reduceIte, sub_self, mul_zero]
          have h4 : ∑ b', ∑ x : X, ∑ y : Y, ∑ a ∈ Finset.univ.erase a₀,
              ∑ b ∈ Finset.univ.erase b₀, p x y a b * affineCorr (eAB x y a b) x' y' a' b' = 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun x _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ => ?_
            rw [← Finset.mul_sum]
            have hs : ∑ b', affineCorr (eAB x y a b) x' y' a' b' = 0 := by
              simp only [eAB, affineCorr_add, affineCorr_sub, Finset.sum_add_distrib,
                Finset.sum_sub_distrib, sum_affineCorr_snd]
              have hd : ∀ T : (X → A) × (Y → B),
                  (∑ S : (X → A) × (Y → B), if S.1 x' = a' then δ T S else 0) =
                    if T.1 x' = a' then 1 else 0 := fun T => by
                rw [Finset.sum_eq_single T]
                · simp [δ]
                · intro S _ hne; simp [δ, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hd, hd, hd, hd]; simp [S₀]
            rw [hs, mul_zero]
          linarith
        -- Case 3: Bob marginal for `b' ≠ b₀`.
        have hmargB : ∀ x' y' b', b' ≠ b₀ → ∑ a', affineCorr lam x' y' a' b' = pB y' b' := by
          intro x' y' b' hb'
          simp_rw [hcorr_expand]
          simp only [Finset.sum_add_distrib]
          have h1 : ∑ a', affineCorr (δ S₀) x' y' a' b' = 0 := by
            refine Finset.sum_eq_zero fun a' _ => ?_
            rw [hδ]; simp [S₀, B₀, hb'.symm]
          have h2 : ∑ a', ∑ x : X, ∑ a ∈ Finset.univ.erase a₀,
              pA x a * affineCorr (eA x a) x' y' a' b' = 0 := by
            refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun x _ =>
              Finset.sum_eq_zero fun a _ => ?_
            simp only [eA, affineCorr_sub, hδ, S₀, B₀, hb'.symm, and_false,
              ↓reduceIte, sub_self, mul_zero]
          have h3 : ∑ a', ∑ y : Y, ∑ b ∈ Finset.univ.erase b₀,
              pB y b * affineCorr (eB y b) x' y' a' b' = pB y' b' := by
            rw [Finset.sum_comm]
            have hstep : ∀ y, ∑ a', ∑ b ∈ Finset.univ.erase b₀,
                pB y b * affineCorr (eB y b) x' y' a' b' =
                ∑ b ∈ Finset.univ.erase b₀, if y = y' ∧ b = b' then pB y' b' else 0 := by
              intro y
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← Finset.mul_sum]
              have hs : ∑ a', affineCorr (eB y b) x' y' a' b' =
                  if y = y' ∧ b = b' then 1 else 0 := by
                simp only [eB, affineCorr_sub, Finset.sum_sub_distrib, sum_affineCorr_fst]
                have hd : ∀ T : (X → A) × (Y → B),
                    (∑ S : (X → A) × (Y → B), if S.2 y' = b' then δ T S else 0) =
                      if T.2 y' = b' then 1 else 0 := fun T => by
                  rw [Finset.sum_eq_single T]
                  · simp [δ]
                  · intro S _ hne; simp [δ, hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hd, hd]
                simp [S₀, B₀, hb'.symm, hBupd y b y' b' hb']
              rw [hs]
              by_cases hc : y = y' ∧ b = b'
              · rcases hc with ⟨rfl, rfl⟩; simp
              · simp [hc]
            simp_rw [hstep]
            rw [Finset.sum_eq_single y']
            · rw [Finset.sum_eq_single b']
              · simp
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_erase.2 ⟨hb', Finset.mem_univ _⟩) h
            · intro y _ hy; simp [hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h4 : ∑ a', ∑ x : X, ∑ y : Y, ∑ a ∈ Finset.univ.erase a₀,
              ∑ b ∈ Finset.univ.erase b₀, p x y a b * affineCorr (eAB x y a b) x' y' a' b' = 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun x _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ => ?_
            rw [← Finset.mul_sum]
            have hs : ∑ a', affineCorr (eAB x y a b) x' y' a' b' = 0 := by
              simp only [eAB, affineCorr_add, affineCorr_sub, Finset.sum_add_distrib,
                Finset.sum_sub_distrib, sum_affineCorr_fst]
              have hd : ∀ T : (X → A) × (Y → B),
                  (∑ S : (X → A) × (Y → B), if S.2 y' = b' then δ T S else 0) =
                    if T.2 y' = b' then 1 else 0 := fun T => by
                rw [Finset.sum_eq_single T]
                · simp [δ]
                · intro S _ hne; simp [δ, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hd, hd, hd, hd]; simp [S₀]
            rw [hs, mul_zero]
          linarith
        -- Deduce equality for all `(x, y, a, b)`.
        have heq_all : ∀ x y a b, p x y a b = affineCorr lam x y a b := by
          intro x y a b
          by_cases ha : a = a₀
          · by_cases hb : b = b₀
            · rw [ha, hb]
              have h1 := hsum x y
              have h2 : ∑ a', ∑ b', affineCorr lam x y a' b' = 1 := by
                rw [sum_sum_affineCorr, hlam_sum]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at h1 h2
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)] at h1 h2
              have ha_eq : ∑ a' ∈ Finset.univ.erase a₀, ∑ b', p x y a' b' =
                  ∑ a' ∈ Finset.univ.erase a₀, ∑ b', affineCorr lam x y a' b' := by
                refine Finset.sum_congr rfl fun a' ha' => ?_
                rw [hmargA x y a' (Finset.ne_of_mem_erase ha'), hnsA x y y₀ a']
              have hb_eq : ∑ b' ∈ Finset.univ.erase b₀, p x y a₀ b' =
                  ∑ b' ∈ Finset.univ.erase b₀, affineCorr lam x y a₀ b' := by
                refine Finset.sum_congr rfl fun b' hb' => ?_
                have hB1 : ∑ a', p x y a' b' = pB y b' := hnsB x x₀ y b'
                have hB2 : ∑ a', affineCorr lam x y a' b' = pB y b' :=
                  hmargB x y b' (Finset.ne_of_mem_erase hb')
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at hB1 hB2
                have hrest : ∑ a' ∈ Finset.univ.erase a₀, p x y a' b' =
                    ∑ a' ∈ Finset.univ.erase a₀, affineCorr lam x y a' b' :=
                  Finset.sum_congr rfl fun a' ha' =>
                    (hcorr_eval x y a' b' (Finset.ne_of_mem_erase ha')
                      (Finset.ne_of_mem_erase hb')).symm
                linarith
              linarith
            · rw [ha]
              have hB1 : ∑ a', p x y a' b = pB y b := hnsB x x₀ y b
              have hB2 : ∑ a', affineCorr lam x y a' b = pB y b := hmargB x y b hb
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at hB1 hB2
              have hrest : ∑ a' ∈ Finset.univ.erase a₀, p x y a' b =
                  ∑ a' ∈ Finset.univ.erase a₀, affineCorr lam x y a' b :=
                Finset.sum_congr rfl fun a' ha' =>
                  (hcorr_eval x y a' b (Finset.ne_of_mem_erase ha') hb).symm
              linarith
          · by_cases hb : b = b₀
            · rw [hb]
              have hA1 : ∑ b', p x y a b' = pA x a := hnsA x y y₀ a
              have hA2 : ∑ b', affineCorr lam x y a b' = pA x a := hmargA x y a ha
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)] at hA1 hA2
              have hrest : ∑ b' ∈ Finset.univ.erase b₀, p x y a b' =
                  ∑ b' ∈ Finset.univ.erase b₀, affineCorr lam x y a b' :=
                Finset.sum_congr rfl fun b' hb' =>
                  (hcorr_eval x y a b' ha (Finset.ne_of_mem_erase hb')).symm
              linarith
            · exact (hcorr_eval x y a b ha hb).symm
        exact ⟨lam, hlam_sum, fun x y a b => heq_all x y a b ▸ hnn x y a b, heq_all⟩
      · exact ⟨δ S₀, hsum_δ S₀, fun _ y => absurd ⟨y⟩ hY, fun _ y => absurd ⟨y⟩ hY⟩
    · exact ⟨δ S₀, hsum_δ S₀, fun x => absurd ⟨x⟩ hX, fun x => absurd ⟨x⟩ hX⟩
  · rintro ⟨lam, hsum, hnn, heq⟩
    refine ⟨fun x y a b => heq x y a b ▸ hnn x y a b, ?_, ?_, ?_⟩
    · intro x y; simp_rw [heq]; rw [sum_sum_affineCorr, hsum]
    · intro x y y' a; simp_rw [heq, sum_affineCorr_snd]
    · intro x x' y b; simp_rw [heq, sum_affineCorr_fst]

/-! ## Certificate game models and winning probabilities (Definitions 4, 5, 6 and Section 2.2) -/

/-- A private-coin strategy for `f` assigns a probability distribution over `Fin n` to every
defined input `z ∈ f⁻¹(0) ∪ f⁻¹(1)`. -/
@[expose] def IsPrivateStrategy {n : ℕ} (f : PartialBooleanFunction n)
    (p : DefinedInputs f → Fin n → ℝ) : Prop :=
  (∀ z i, 0 ≤ p z i) ∧ (∀ z, ∑ i : Fin n, p z i = 1)

/-- Embed a `0`-input into `DefinedInputs f`. -/
@[expose] def zeroToDefined {n : ℕ} {f : PartialBooleanFunction n}
    (x : ZeroInputs f) : DefinedInputs f :=
  ⟨x.1, by simp [x.2]⟩

/-- Embed a `1`-input into `DefinedInputs f`. -/
@[expose] def oneToDefined {n : ℕ} {f : PartialBooleanFunction n}
    (y : OneInputs f) : DefinedInputs f :=
  ⟨y.1, by simp [y.2]⟩

/-- The winning probability `ω(p; x, y)` of a private-coin strategy `p` on `(x, y)`. -/
@[expose] def privatePairWin {n : ℕ} {f : PartialBooleanFunction n}
    (p : DefinedInputs f → Fin n → ℝ) (x : ZeroInputs f) (y : OneInputs f) : ℝ :=
  ∑ i : Fin n, if x.1 i ≠ y.1 i then p (zeroToDefined x) i * p (oneToDefined y) i else 0

/-- The optimal worst-case winning probability `ω(f)` in the private-coin model. -/
@[expose] noncomputable def privateWinProb {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y}

/-- **Definition 4 (Private coin certificate game complexity)**: `CG(f) = 1 / ω(f)`. -/
@[expose] noncomputable def privateCG {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  (privateWinProb f)⁻¹

/-- A public-coin strategy is a probability distribution over deterministic strategy pairs. -/
@[expose] def IsPublicStrategy {n : ℕ} (f : PartialBooleanFunction n)
    (p : DetStrategy f → ℝ) : Prop :=
  (∀ S, 0 ≤ p S) ∧ ∑ S : DetStrategy f, p S = 1

/-- The winning probability `ω^pub(p; x, y)` of a public-coin strategy `p` on `(x, y)`. -/
@[expose] def publicPairWin {n : ℕ} {f : PartialBooleanFunction n}
    (p : DetStrategy f → ℝ) (x : ZeroInputs f) (y : OneInputs f) : ℝ :=
  ∑ S : DetStrategy f, if IsCorrect S x y then p S else 0

/-- The optimal worst-case winning probability `ω^pub(f)` in the public-coin model. -/
@[expose] noncomputable def publicWinProb {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ p, IsPublicStrategy f p ∧ ∀ x y, ω ≤ publicPairWin p x y}

/-- **Definition 5 (Public coin certificate game complexity)**: `CG^pub(f) = 1 / ω^pub(f)`. -/
@[expose] noncomputable def publicCG {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  (publicWinProb f)⁻¹

/-- The winning probability of a quantum strategy `Q` (from `Cslib.PCP.QuantumStrategy`) on
`(x, y)`. -/
@[expose] noncomputable def quantumPairWin {n : ℕ} {f : PartialBooleanFunction n}
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : PCP.QuantumStrategy (ZeroInputs f) (OneInputs f) (Fin n) (Fin n) ι κ)
    (x : ZeroInputs f) (y : OneInputs f) : ℝ :=
  ∑ i : Fin n, if x.1 i ≠ y.1 i then Q.prob x y i i else 0

/-- The optimal worst-case winning probability `ω*(f)` in the shared-entanglement quantum model,
quantified over finite-dimensional tensor-product strategies `ℂ^{d₁} ⊗ ℂ^{d₂}`. -/
@[expose] noncomputable def quantumWinProb {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ (d₁ d₂ : ℕ)
    (Q : PCP.QuantumStrategy (ZeroInputs f) (OneInputs f) (Fin n) (Fin n) (Fin d₁) (Fin d₂)),
    ∀ x y, ω ≤ quantumPairWin Q x y}

/-- **Section 2.2 (Quantum certificate game complexity)**: `CG*(f) = 1 / ω*(f)`. -/
@[expose] noncomputable def quantumCG {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  (quantumWinProb f)⁻¹

/-- A valid affine representation `lam` of a non-signaling strategy for `f` (Proposition 3 and
Definition 6). -/
@[expose] def IsNonSignalingAffine {n : ℕ} (f : PartialBooleanFunction n)
    (lam : DetStrategy f → ℝ) : Prop :=
  (∑ S : DetStrategy f, lam S = 1) ∧
  (∀ x y a b, 0 ≤ affineCorr lam x y a b)

/-- The winning probability `ω^ns(lam; x, y)` of a non-signaling strategy `lam` on `(x, y)`. -/
@[expose] def nonSignalingPairWin {n : ℕ} {f : PartialBooleanFunction n}
    (lam : DetStrategy f → ℝ) (x : ZeroInputs f) (y : OneInputs f) : ℝ :=
  ∑ S : DetStrategy f, if IsCorrect S x y then lam S else 0

/-- The optimal worst-case winning probability `ω^ns(f)` in the non-signaling model. -/
@[expose] noncomputable def nonSignalingWinProb {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ lam, IsNonSignalingAffine f lam ∧ ∀ x y, ω ≤ nonSignalingPairWin lam x y}

/-- **Definition 6 (Non-signaling certificate game complexity)**: `CG^ns(f) = 1 / ω^ns(f)`. -/
@[expose] noncomputable def nonSignalingCG {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  (nonSignalingWinProb f)⁻¹

theorem nonSignalingPairWin_eq_sum_affineCorr {n : ℕ} {f : PartialBooleanFunction n}
    (lam : DetStrategy f → ℝ) (x : ZeroInputs f) (y : OneInputs f) :
    nonSignalingPairWin lam x y =
      ∑ i : Fin n, if x.1 i ≠ y.1 i then affineCorr lam x y i i else 0 := by
  simp only [nonSignalingPairWin, affineCorr]
  have h1 : (∑ i : Fin n, if x.1 i ≠ y.1 i then
      ∑ S : DetStrategy f, if S.1 x = i ∧ S.2 y = i then lam S else 0 else 0) =
      ∑ i : Fin n, ∑ S : DetStrategy f,
        if x.1 i ≠ y.1 i ∧ S.1 x = i ∧ S.2 y = i then lam S else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x.1 i ≠ y.1 i <;> simp [h]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hc : IsCorrect S x y
  · rcases hc with ⟨heq, hne⟩
    rw [ite_eq_left ⟨heq, hne⟩, Finset.sum_eq_single (S.1 x)]
    · rw [← heq]; simp [hne]
    · intro i _ hi; simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hc]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · exfalso; exact hc ⟨h.2.1.trans h.2.2.symm, h.2.1.symm ▸ h.1⟩
    · rfl

theorem nonSignalingPairWin_le_one {n : ℕ} {f : PartialBooleanFunction n}
    {lam : DetStrategy f → ℝ} (hlam : IsNonSignalingAffine f lam)
    (x : ZeroInputs f) (y : OneInputs f) :
    nonSignalingPairWin lam x y ≤ 1 := by
  rw [nonSignalingPairWin_eq_sum_affineCorr]
  calc ∑ i : Fin n, (if x.1 i ≠ y.1 i then affineCorr lam x y i i else 0)
      ≤ ∑ i : Fin n, affineCorr lam x y i i :=
        Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact le_rfl
          · exact hlam.2 x y i i
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, affineCorr lam x y i j :=
        Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun j _ => hlam.2 x y i j) (Finset.mem_univ i)
    _ = 1 := by rw [sum_sum_affineCorr, hlam.1]

/-- A uniform private-coin strategy achieves winning probability at least `1 / n^2`. -/
theorem privateWinProb_pos {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    0 < privateWinProb f := by
  have hn : 0 < n := pos_of_isNonconstant hf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  let p : DefinedInputs f → Fin n → ℝ := fun _ _ => (n : ℝ)⁻¹
  have hp : IsPrivateStrategy f p :=
    ⟨fun _ _ => inv_nonneg.2 hn_pos.le, fun _ => by simp [p, hn_pos.ne']⟩
  have hmem : ((n : ℝ) ^ 2)⁻¹ ∈
      {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y} := by
    refine ⟨p, hp, fun x y => ?_⟩
    obtain ⟨i, hi⟩ := exists_ne_of_zero_one x y
    calc ((n : ℝ) ^ 2)⁻¹ = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by ring
      _ = if x.1 i ≠ y.1 i then p (zeroToDefined x) i * p (oneToDefined y) i else 0 := by
          simp [p, hi]
      _ ≤ privatePairWin p x y :=
          Finset.single_le_sum (f := fun j =>
            if x.1 j ≠ y.1 j then p (zeroToDefined x) j * p (oneToDefined y) j else 0)
            (fun j _ => by
              split_ifs
              · exact mul_nonneg (hp.1 (zeroToDefined x) j) (hp.1 (oneToDefined y) j)
              · exact le_rfl)
            (Finset.mem_univ i)
  have hbdd : BddAbove
      {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨q, hq, hle⟩
    calc ω ≤ privatePairWin q x₀ y₀ := hle x₀ y₀
      _ ≤ ∑ i : Fin n, q (zeroToDefined x₀) i * q (oneToDefined y₀) i :=
          Finset.sum_le_sum fun i _ => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hq.1 _ _) (hq.1 _ _)
      _ ≤ ∑ i : Fin n, q (zeroToDefined x₀) i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (fun j _ => hq.1 (oneToDefined y₀) j)
              (Finset.mem_univ i)).trans_eq (hq.2 _)) (hq.1 _ _)
      _ = 1 := by simp [hq.2]
  exact lt_of_lt_of_le (by positivity) (le_csSup hbdd hmem)

theorem nonSignalingWinProb_le_one {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    nonSignalingWinProb f ≤ 1 := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  unfold nonSignalingWinProb
  by_cases hne : {ω : ℝ | ∃ lam, IsNonSignalingAffine f lam ∧
      ∀ x y, ω ≤ nonSignalingPairWin lam x y}.Nonempty
  · exact csSup_le hne fun ω ⟨lam, hlam, hle⟩ =>
      (hle x₀ y₀).trans (nonSignalingPairWin_le_one hlam x₀ y₀)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact zero_le_one

/-! ## Semantic API lemmas -/

@[simp]
theorem ofTotal_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ofTotal f x = some (f x) := rfl

@[simp]
theorem zeroToDefined_val {n : ℕ} {f : PartialBooleanFunction n} (x : ZeroInputs f) :
    (zeroToDefined x).1 = x.1 := rfl

@[simp]
theorem oneToDefined_val {n : ℕ} {f : PartialBooleanFunction n} (y : OneInputs f) :
    (oneToDefined y).1 = y.1 := rfl

theorem isCorrect_iff {n : ℕ} {f : PartialBooleanFunction n}
    (S : DetStrategy f) (x : ZeroInputs f) (y : OneInputs f) :
    IsCorrect S x y ↔ S.1 x = S.2 y ∧ x.1 (S.1 x) ≠ y.1 (S.1 x) := Iff.rfl

theorem affineCorr_eq_sum {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (lam : (X → A) × (Y → B) → ℝ) (x : X) (y : Y) (a : A) (b : B) :
    affineCorr lam x y a b =
      ∑ S : (X → A) × (Y → B), if S.1 x = a ∧ S.2 y = b then lam S else 0 := rfl

theorem privatePairWin_eq_sum {n : ℕ} {f : PartialBooleanFunction n}
    (p : DefinedInputs f → Fin n → ℝ) (x : ZeroInputs f) (y : OneInputs f) :
    privatePairWin p x y =
      ∑ i : Fin n, if x.1 i ≠ y.1 i then p (zeroToDefined x) i * p (oneToDefined y) i else 0 :=
  rfl

theorem privateWinProb_eq_sSup {n : ℕ} (f : PartialBooleanFunction n) :
    privateWinProb f =
      sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y} := rfl

theorem publicPairWin_eq_sum {n : ℕ} {f : PartialBooleanFunction n}
    (p : DetStrategy f → ℝ) (x : ZeroInputs f) (y : OneInputs f) :
    publicPairWin p x y =
      ∑ S : DetStrategy f, if IsCorrect S x y then p S else 0 := rfl

theorem publicWinProb_eq_sSup {n : ℕ} (f : PartialBooleanFunction n) :
    publicWinProb f =
      sSup {ω : ℝ | ∃ p, IsPublicStrategy f p ∧ ∀ x y, ω ≤ publicPairWin p x y} := rfl

theorem quantumPairWin_eq_sum {n : ℕ} {f : PartialBooleanFunction n}
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : PCP.QuantumStrategy (ZeroInputs f) (OneInputs f) (Fin n) (Fin n) ι κ)
    (x : ZeroInputs f) (y : OneInputs f) :
    quantumPairWin Q x y =
      ∑ i : Fin n, if x.1 i ≠ y.1 i then Q.prob x y i i else 0 := rfl

theorem quantumWinProb_eq_sSup {n : ℕ} (f : PartialBooleanFunction n) :
    quantumWinProb f =
      sSup {ω : ℝ | ∃ (d₁ d₂ : ℕ)
        (Q : PCP.QuantumStrategy (ZeroInputs f) (OneInputs f) (Fin n) (Fin n) (Fin d₁) (Fin d₂)),
        ∀ x y, ω ≤ quantumPairWin Q x y} := rfl

theorem nonSignalingPairWin_eq_sum {n : ℕ} {f : PartialBooleanFunction n}
    (lam : DetStrategy f → ℝ) (x : ZeroInputs f) (y : OneInputs f) :
    nonSignalingPairWin lam x y =
      ∑ S : DetStrategy f, if IsCorrect S x y then lam S else 0 := rfl

theorem nonSignalingWinProb_eq_sSup {n : ℕ} (f : PartialBooleanFunction n) :
    nonSignalingWinProb f =
      sSup {ω : ℝ | ∃ lam, IsNonSignalingAffine f lam ∧
        ∀ x y, ω ≤ nonSignalingPairWin lam x y} := rfl

theorem nonSignalingCG_eq_inv {n : ℕ} (f : PartialBooleanFunction n) :
    nonSignalingCG f = (nonSignalingWinProb f)⁻¹ := rfl

end Papers.lipics_itcs_2023_32
