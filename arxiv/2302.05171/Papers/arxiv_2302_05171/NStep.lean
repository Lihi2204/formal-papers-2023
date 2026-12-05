module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Bez, "The Coxeter symmetries of
   high-level general sequential computation in the invertible-digital and quantum domains",
   arXiv:2302.05171, https://arxiv.org/abs/2302.05171. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2302_05171.Defs

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# General `n`-Step Invertible Sequential Computation and Section 5 Coxeter Analysis

This module formalizes Section 5 of H. E. Bez (`arXiv:2302.05171`, `main.tex`, ):

* For arbitrary `n`-step chains `𝔹^{d₀} → 𝔹^{d₁} → ⋯ → 𝔹^{dₙ}` (`main.tex:520–562`), we define
  the extended involutions `φᵢ` (`nStepGen`), prove the invertible sequential evaluation identity
  `(φₙ ∘ ⋯ ∘ φ₁)(x, 0, …, 0) = (x, f₁(x), …, (fₙ ∘ ⋯ ∘ f₁)(x))`, prove all three Coxeter
  relation families `R₁` (`φᵢ² = e`), `R₂` (`(φₖ ∘ φₖ₊₁)⁴ = e`), and `R₃`
  (`(φₚ ∘ φ_q)² = e` for `|p - q| ≠ 1`), and construct the canonical surjective homomorphism from
  the Coxeter group `(nStepCoxeterMatrix n).Group` onto `G_{ns}`.
* For `3` steps (`main.tex:477–519`), we formalize `φ, γ, ρ`, the computation formula
  `(ρ ∘ γ ∘ φ)(x, 0, 0, 0) = (x, f(x), g(f(x)), h(g(f(x))))`, all six pairwise relations, the
  universal extra identity `(ρ ∘ γ ∘ φ ∘ γ)⁴ = e`, and the sharp universal order bound
  `|G_{3s}| ≤ 128` (achieved with equality on concrete non-invertible maps).
* **Refutation of the Section 5 Coxeter presentation claims (`main.tex:514–518` and
  `main.tex:541–561`)**: For every `n ≥ 3`, the Coxeter group `(nStepCoxeterMatrix n).Group`
  contains the affine Coxeter group `C̃₂` and is **infinite** (`infinite_nStepCoxeterGroup`),
  whereas `G_{3s}` and `G_{ns}` are subgroups of finite symmetric groups and hence always
  **finite** (with `|G_{3s}| ≤ 128`). Consequently, `G_{3s}` is never isomorphic to
  `(nStepCoxeterMatrix 3).Group` (`refute_threeStep_coxeterPresentation`), and `G_{ns}` is never
  isomorphic to `(nStepCoxeterMatrix n).Group` for any `n ≥ 3`, any register widths, and any
  Boolean functions (`refute_nStep_coxeterPresentation`).

## Main definitions

* `Papers.arxiv_2302_05171.NStepState`, `Papers.arxiv_2302_05171.nStepStateEquiv`: the
  `(n + 1)`-register Boolean state space and its bijection with `BitString (∑ j, d j)`.
* `Papers.arxiv_2302_05171.nStepGen`, `Papers.arxiv_2302_05171.nStepGroup`,
  `Papers.arxiv_2302_05171.nStepFullProd`: the `n`-step involutions `φ₁, …, φₙ`, their generated
  subgroup `G_{ns}`, and the sequential product `φₙ ∘ ⋯ ∘ φ₁`.
* `Papers.arxiv_2302_05171.nStepCoxeterMatrix`: the `n × n` Coxeter matrix with `1` on the
  diagonal, `4` on the super- and sub-diagonals, and `2` elsewhere.
* `Papers.arxiv_2302_05171.phi3`, `Papers.arxiv_2302_05171.gamma3`,
  `Papers.arxiv_2302_05171.rho3`, `Papers.arxiv_2302_05171.threeStepGroup`: explicit `3`-step
  generators and subgroup `G_{3s}` on `𝔹^{n₀} × 𝔹^{n₁} × 𝔹^{n₂} × 𝔹^{n₃}`.

## Main results

* `Papers.arxiv_2302_05171.nStepFullProd_initState`: invertible evaluation of `fₙ ∘ ⋯ ∘ f₁`.
* `Papers.arxiv_2302_05171.nStepGen_mul_self`, `Papers.arxiv_2302_05171.nStepGen_adj_pow_four`,
  `Papers.arxiv_2302_05171.nStepGen_nonadj_pow_two`: the relation families `R₁, R₂, R₃`.
* `Papers.arxiv_2302_05171.nStepCoxeterToGroup_surjective`: surjective Coxeter quotient map.
* `Papers.arxiv_2302_05171.natCard_threeStepGroup_le_128`: universal bound `|G_{3s}| ≤ 128`.
* `Papers.arxiv_2302_05171.infinite_nStepCoxeterGroup`: infinitude of the Coxeter group for
  all `n ≥ 3`.
* `Papers.arxiv_2302_05171.refute_threeStep_coxeterPresentation`,
  `Papers.arxiv_2302_05171.refute_nStep_coxeterPresentation`: disproofs of the Section 5.1 and
  Section 5.2 Coxeter presentation claims.
* `Papers.arxiv_2302_05171.witness_threeStep_sharp_128`: standing-hypothesis non-vacuity and
  sharpness witness (`|G_{3s}| = 128` on non-invertible, non-constant `f, g, h`).
-/

public section

namespace Papers.arxiv_2302_05171

open Cslib

/-! ### Section 5.2: General `n`-step state space, generators, and evaluation -/

/-- The `(n + 1)`-register Boolean state space `∏_{j=0}^n 𝔹^{d_j}` for an `n`-step sequential
computation (`main.tex`, Section 5.2). -/
abbrev NStepState {n : ℕ} (d : Fin (n + 1) → ℕ) : Type :=
  ∀ j : Fin (n + 1), BitString (d j)

/-- Canonical bijection identifying the `(n + 1)`-register state space `NStepState d` with the
single flat bit-string register `BitString (∑ j, d j)`. -/
def nStepStateEquiv {n : ℕ} (d : Fin (n + 1) → ℕ) :
    NStepState d ≃ BitString (∑ j : Fin (n + 1), d j) :=
  (Equiv.piCurry (fun (j : Fin (n + 1)) (_ : Fin (d j)) ↦ Bool)).symm.trans
    (Equiv.arrowCongr finSigmaFinEquiv (Equiv.refl Bool))

/-- Underlying map of the `i`-th extended involution `φᵢ` (`i : Fin n`), adding `F i (s i)` into
register `i + 1` (`main.tex`, Section 5.2). -/
private def nStepGenFun {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i : Fin n) (s : NStepState d) : NStepState d :=
  fun j ↦ if h : j = i.succ then h ▸ (s i.succ + F i (s i.castSucc)) else s j

private lemma nStepGenFun_apply_succ {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i : Fin n) (s : NStepState d) :
    nStepGenFun F i s i.succ = s i.succ + F i (s i.castSucc) := by
  simp only [nStepGenFun, ↓reduceDIte]

private lemma nStepGenFun_apply_ne {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i : Fin n) (s : NStepState d) {j : Fin (n + 1)} (hj : j ≠ i.succ) :
    nStepGenFun F i s j = s j := by
  simp only [nStepGenFun, hj, ↓reduceDIte]

private lemma nStepGenFun_involutive {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) (i : Fin n) :
    Function.Involutive (nStepGenFun F i) := by
  intro s
  funext j
  by_cases hj : j = i.succ
  · subst hj
    have hne : i.castSucc ≠ i.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
    rw [nStepGenFun_apply_succ, nStepGenFun_apply_succ, nStepGenFun_apply_ne F i s hne,
      BitString.add_cancel_right]
  · rw [nStepGenFun_apply_ne F i _ hj, nStepGenFun_apply_ne F i s hj]

/-- The `i`-th extended invertible generator `φᵢ ∈ Equiv.Perm (NStepState d)` for an `n`-step
digital sequence (`main.tex`, Section 5.2). -/
def nStepGen {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i : Fin n) : Equiv.Perm (NStepState d) :=
  (nStepGenFun_involutive F i).toPerm (nStepGenFun F i)

@[simp]
theorem nStepGen_apply_succ {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i : Fin n) (s : NStepState d) :
    nStepGen F i s i.succ = s i.succ + F i (s i.castSucc) := by
  exact nStepGenFun_apply_succ F i s

theorem nStepGen_apply_ne {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i : Fin n) (s : NStepState d) {j : Fin (n + 1)} (hj : j ≠ i.succ) :
    nStepGen F i s j = s j := by
  exact nStepGenFun_apply_ne F i s hj

/-- The `i`-th extended generator `φᵢ` transported to `G(𝔹^{∑ d_j})`. -/
def nStepGenBitString {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i : Fin n) : Equiv.Perm (BitString (∑ j : Fin (n + 1), d j)) :=
  Equiv.permCongr (nStepStateEquiv d) (nStepGen F i)

/-- The subgroup `G_{ns} = ⟨φ₁, …, φₙ⟩ ≤ Equiv.Perm (NStepState d)` generated by the `n`-step
involutions (`main.tex`, Section 5.2). -/
def nStepGroup {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) :
    Subgroup (Equiv.Perm (NStepState d)) :=
  Subgroup.closure (Set.range (nStepGen F))

/-- Initial state `(x, 0, …, 0)` for `n`-step invertible evaluation. -/
def nStepInitState {n : ℕ} {d : Fin (n + 1) → ℕ} (x : BitString (d 0)) : NStepState d :=
  fun j ↦ if h : j = 0 then h ▸ x else 0

@[simp]
theorem nStepInitState_zero {n : ℕ} {d : Fin (n + 1) → ℕ} (x : BitString (d 0)) :
    nStepInitState x 0 = x := by
  simp only [nStepInitState, ↓reduceDIte]

theorem nStepInitState_of_ne_zero {n : ℕ} {d : Fin (n + 1) → ℕ} (x : BitString (d 0))
    {j : Fin (n + 1)} (hj : j ≠ 0) :
    nStepInitState x j = 0 := by
  simp only [nStepInitState, hj, ↓reduceDIte]

/-- The `k`-th sequential composition value `(f_k ∘ ⋯ ∘ f₁)(x)` for `0 ≤ k ≤ n`. -/
def nStepSeqValue {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (x : BitString (d 0)) : (k : ℕ) → (hk : k ≤ n) → BitString (d ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => x
  | k + 1, hk => F ⟨k, hk⟩ (nStepSeqValue F x k (Nat.le_of_succ_le hk))

/-- The prefix product `φ_k ∘ ⋯ ∘ φ₁` for `0 ≤ k ≤ n`. -/
def nStepPrefixProd {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) :
    (k : ℕ) → k ≤ n → Equiv.Perm (NStepState d)
  | 0, _ => 1
  | k + 1, hk => nStepGen F ⟨k, hk⟩ * nStepPrefixProd F k (Nat.le_of_succ_le hk)

/-- The full `n`-step sequential composition operator `φₙ ∘ φₙ₋₁ ∘ ⋯ ∘ φ₁`
(`main.tex:532`). -/
def nStepFullProd {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) :
    Equiv.Perm (NStepState d) :=
  nStepPrefixProd F n le_rfl

private lemma nStepPrefixProd_initState {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (x : BitString (d 0)) (k : ℕ) (hk : k ≤ n) :
    (∀ (m : ℕ) (hm : m ≤ k),
      nStepPrefixProd F k hk (nStepInitState x) ⟨m, Nat.lt_succ_of_le (Nat.le_trans hm hk)⟩ =
        nStepSeqValue F x m (Nat.le_trans hm hk)) ∧
    (∀ j : Fin (n + 1), k < j.val → nStepPrefixProd F k hk (nStepInitState x) j = 0) := by
  induction k with
  | zero =>
    constructor
    · intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      exact nStepInitState_zero x
    · intro j hj
      have hjne : j ≠ 0 := by
        intro h; subst h; simp at hj
      exact nStepInitState_of_ne_zero x hjne
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    obtain ⟨ih_le, ih_gt⟩ := ih hk'
    constructor
    · intro m hm
      by_cases hmk : m = k + 1
      · subst hmk
        change nStepGen F ⟨k, hk⟩ (nStepPrefixProd F k hk' (nStepInitState x))
            (⟨k, hk⟩ : Fin n).succ =
          F ⟨k, hk⟩ (nStepSeqValue F x k hk')
        rw [nStepGen_apply_succ, ih_gt (⟨k, hk⟩ : Fin n).succ (by simp), zero_add]
        exact congrArg (F ⟨k, hk⟩) (ih_le k le_rfl)
      · have hmle : m ≤ k := by omega
        have hjne : (⟨m, Nat.lt_succ_of_le (Nat.le_trans hm hk)⟩ : Fin (n + 1)) ≠
            (⟨k, hk⟩ : Fin n).succ := fun h ↦ hmk (congrArg Fin.val h)
        rw [nStepPrefixProd, Equiv.Perm.mul_apply, nStepGen_apply_ne F ⟨k, hk⟩ _ hjne]
        exact ih_le m hmle
    · intro j hj
      have hjne : j ≠ (⟨k, hk⟩ : Fin n).succ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [nStepPrefixProd, Equiv.Perm.mul_apply, nStepGen_apply_ne F ⟨k, hk⟩ _ hjne]
      exact ih_gt j (by omega)

/-- **Section 5.2 invertible evaluation (`main.tex:529–540`)**: applying `φₙ ∘ ⋯ ∘ φ₁` to
`(x, 0, …, 0)` places `(f_j ∘ ⋯ ∘ f₁)(x)` in register `j` for every `j : Fin (n + 1)`. -/
theorem nStepFullProd_initState {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (x : BitString (d 0)) (j : Fin (n + 1)) :
    nStepFullProd F (nStepInitState x) j =
      nStepSeqValue F x j.val (Nat.le_of_lt_succ j.isLt) := by
  exact (nStepPrefixProd_initState F x n le_rfl).1 j.val (Nat.le_of_lt_succ j.isLt)

/-! ### Section 5.2: All three Coxeter relation families `R₁`, `R₂`, `R₃` -/

/-- **Relation family `R₁` (`main.tex:556`)**: every generator `φᵢ` is self-inverse (`φᵢ² = e`). -/
@[simp]
theorem nStepGen_mul_self {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) (i : Fin n) :
    nStepGen F i * nStepGen F i = 1 := by
  ext1 s
  exact nStepGenFun_involutive F i s

/-- **Relation family `R₃` (commutativity)**: non-adjacent generators `φₚ` and `φ_q`
(`|p - q| ≠ 1`) commute. -/
theorem nStepGen_nonadj_comm {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (p q : Fin n) (h1 : p.val + 1 ≠ q.val) (h2 : q.val + 1 ≠ p.val) :
    Commute (nStepGen F p) (nStepGen F q) := by
  by_cases hpq : p = q
  · subst hpq; exact Commute.refl _
  · rw [commute_iff_eq]
    ext1 s
    funext r
    have hps_ne_qs : p.succ ≠ q.succ := fun h ↦ hpq (Fin.succ_injective _ h)
    have hps_ne_qc : p.succ ≠ q.castSucc := fun h ↦ h1 (congrArg Fin.val h)
    have hqs_ne_pc : q.succ ≠ p.castSucc := fun h ↦ h2 (congrArg Fin.val h)
    by_cases hrp : r = p.succ
    · subst hrp
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, nStepGen_apply_succ,
        nStepGen_apply_ne F q s hps_ne_qs, nStepGen_apply_ne F q s hqs_ne_pc.symm,
        nStepGen_apply_ne F q _ hps_ne_qs, nStepGen_apply_succ]
    · by_cases hrq : r = q.succ
      · subst hrq
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, nStepGen_apply_ne F p _ hps_ne_qs.symm,
          nStepGen_apply_succ, nStepGen_apply_succ, nStepGen_apply_ne F p s hps_ne_qs.symm,
          nStepGen_apply_ne F p s hps_ne_qc.symm]
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, nStepGen_apply_ne F p _ hrp,
          nStepGen_apply_ne F q _ hrq, nStepGen_apply_ne F q _ hrq, nStepGen_apply_ne F p _ hrp]

/-- **Relation family `R₃` (`main.tex:560`)**: `(φₚ ∘ φ_q)² = e` whenever `|p - q| ≠ 1`. -/
theorem nStepGen_nonadj_pow_two {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (p q : Fin n) (h1 : p.val + 1 ≠ q.val) (h2 : q.val + 1 ≠ p.val) :
    (nStepGen F p * nStepGen F q) ^ 2 = 1 := by
  rw [(nStepGen_nonadj_comm F p q h1 h2).mul_pow, pow_two, pow_two,
    nStepGen_mul_self, nStepGen_mul_self, mul_one]

private lemma nStepState_eq_cast {n : ℕ} {d : Fin (n + 1) → ℕ}
    {a b : Fin (n + 1)} (h : a = b) (s : NStepState d) :
    s b = h ▸ s a := by
  subst h; rfl

/-- Helper computing `(φ_{k+1} ∘ φ_k)²` coordinatewise for adjacent generators `i, j`
(`i.val + 1 = j.val`). -/
private lemma nStepGen_adj_sq_apply {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i j : Fin n) (hij : i.val + 1 = j.val) (s : NStepState d) :
    (∀ r : Fin (n + 1), r ≠ j.succ → ((nStepGen F j * nStepGen F i) ^ 2) s r = s r) ∧
    ((nStepGen F j * nStepGen F i) ^ 2) s j.succ =
      s j.succ + F j ((Fin.ext hij : i.succ = j.castSucc) ▸ (s i.succ + F i (s i.castSucc))) +
        F j (s j.castSucc) := by
  have hcast_eq : i.succ = j.castSucc := Fin.ext hij
  have his_ne_js : i.succ ≠ j.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hic_ne_js : i.castSucc ≠ j.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hic_ne_is : i.castSucc ≠ i.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  have hstep1_is : (nStepGen F j * nStepGen F i) s i.succ = s i.succ + F i (s i.castSucc) := by
    rw [Equiv.Perm.mul_apply, nStepGen_apply_ne F j _ his_ne_js, nStepGen_apply_succ]
  have hstep1_ic : (nStepGen F j * nStepGen F i) s i.castSucc = s i.castSucc := by
    rw [Equiv.Perm.mul_apply, nStepGen_apply_ne F j _ hic_ne_js,
      nStepGen_apply_ne F i _ hic_ne_is]
  have hstep1_js : (nStepGen F j * nStepGen F i) s j.succ =
      s j.succ + F j (hcast_eq ▸ (s i.succ + F i (s i.castSucc))) := by
    rw [Equiv.Perm.mul_apply, nStepGen_apply_succ, nStepGen_apply_ne F i _ his_ne_js.symm,
      nStepState_eq_cast hcast_eq (nStepGen F i s), nStepGen_apply_succ]
  constructor
  · intro r hr
    by_cases hri : r = i.succ
    · subst hri
      rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        nStepGen_apply_ne F j _ his_ne_js, nStepGen_apply_succ, hstep1_is, hstep1_ic,
        BitString.add_cancel_right]
    · rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, nStepGen_apply_ne F j _ hr,
        nStepGen_apply_ne F i _ hri, Equiv.Perm.mul_apply, nStepGen_apply_ne F j _ hr,
        nStepGen_apply_ne F i _ hri]
  · rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, nStepGen_apply_succ,
      nStepGen_apply_ne F i _ his_ne_js.symm, hstep1_js,
      nStepState_eq_cast hcast_eq (nStepGen F i ((nStepGen F j * nStepGen F i) s)),
      nStepGen_apply_succ, hstep1_is, hstep1_ic, BitString.add_cancel_right,
      ← nStepState_eq_cast hcast_eq s]

/-- **Relation family `R₂` (`main.tex:558`)**: adjacent generators satisfy
`(φ_i ∘ φ_j)⁴ = e` whenever `i.val + 1 = j.val`. -/
theorem nStepGen_adj_pow_four {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i j : Fin n) (hij : i.val + 1 = j.val) :
    (nStepGen F i * nStepGen F j) ^ 4 = 1 := by
  have hji4 : (nStepGen F j * nStepGen F i) ^ 4 = 1 := by
    have his_ne_js : i.succ ≠ j.succ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hic_ne_js : i.castSucc ≠ j.succ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hjc_ne_js : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
    ext1 s
    funext r
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    obtain ⟨h1_ne, h1_js⟩ := nStepGen_adj_sq_apply F i j hij s
    obtain ⟨h2_ne, h2_js⟩ := nStepGen_adj_sq_apply F i j hij (((nStepGen F j * nStepGen F i) ^ 2) s)
    by_cases hr : r = j.succ
    · subst hr
      rw [h2_js, h1_js, h1_ne i.succ his_ne_js, h1_ne i.castSucc hic_ne_js,
        h1_ne j.castSucc hjc_ne_js]
      set a := F j ((Fin.ext hij : i.succ = j.castSucc) ▸ (s i.succ + F i (s i.castSucc)))
      set b := F j (s j.castSucc)
      rw [add_assoc (s j.succ) a b, add_assoc (s j.succ) (a + b) a,
        add_assoc (s j.succ) ((a + b) + a) b]
      have hcancel : (a + b) + a + b = 0 := by
        rw [add_comm a b, add_assoc b a a, BitString.add_self, add_zero, BitString.add_self]
      rw [hcancel, add_zero]
    · rw [h2_ne r hr, h1_ne r hr]
  have hinv : (nStepGen F i * nStepGen F j)⁻¹ = nStepGen F j * nStepGen F i := by
    rw [mul_inv_rev,
      (eq_inv_of_mul_eq_one_right (nStepGen_mul_self F i)).symm,
      (eq_inv_of_mul_eq_one_right (nStepGen_mul_self F j)).symm]
  rw [← inv_eq_one, ← inv_pow, hinv, hji4]

/-- Adjacent generators also satisfy `(φ_j ∘ φ_i)⁴ = e` when `i.val + 1 = j.val`. -/
theorem nStepGen_adj_pow_four' {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))
    (i j : Fin n) (hij : i.val + 1 = j.val) :
    (nStepGen F j * nStepGen F i) ^ 4 = 1 := by
  have hinv : (nStepGen F j * nStepGen F i)⁻¹ = nStepGen F i * nStepGen F j := by
    rw [mul_inv_rev,
      (eq_inv_of_mul_eq_one_right (nStepGen_mul_self F i)).symm,
      (eq_inv_of_mul_eq_one_right (nStepGen_mul_self F j)).symm]
  rw [← inv_eq_one, ← inv_pow, hinv, nStepGen_adj_pow_four F i j hij]

/-! ### The paper's claimed `n`-step Coxeter matrix and canonical quotient homomorphism -/

/-- The `n × n` Coxeter matrix corresponding to the relations `R₁ ∪ R₂ ∪ R₃` of Section 5
(`main.tex:517, 544–561`): `m_{ii} = 1`, `m_{i, i+1} = m_{i+1, i} = 4`, and `m_{pq} = 2` for
`|p - q| ≥ 2`. -/
def nStepCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦
    if i = j then 1
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 4
    else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, or_comm]
  diagonal i := by simp
  off_diagonal i j hij := by
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    split_ifs <;> decide

/-- For `n = 2`, `nStepCoxeterMatrix 2` coincides with Mathlib's `CoxeterMatrix.I 2` (`m₁₂ = 4`). -/
theorem nStepCoxeterMatrix_two : nStepCoxeterMatrix 2 = CoxeterMatrix.I 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The `n`-step generators `φ₁, …, φₙ` satisfy all defining Coxeter relations of
`nStepCoxeterMatrix n`. -/
theorem isLiftable_nStepGen {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) :
    (nStepCoxeterMatrix n).IsLiftable (nStepGen F) := by
  intro i j
  change (nStepGen F i * nStepGen F j) ^
      (if i = j then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 4 else 2) = 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, pow_one, nStepGen_mul_self]
  · simp only [hij, ↓reduceIte]
    by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · simp only [hadj, ↓reduceIte]
      rcases hadj with h | h
      · exact nStepGen_adj_pow_four F i j h
      · exact nStepGen_adj_pow_four' F j i h
    · simp only [hadj, ↓reduceIte]
      push Not at hadj
      exact nStepGen_nonadj_pow_two F i j hadj.1 hadj.2

/-- Canonical homomorphism from the Coxeter group `(nStepCoxeterMatrix n).Group` onto `G_{ns}`,
sending the simple reflection `sᵢ` to `φᵢ`. -/
noncomputable def nStepCoxeterToGroup {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) :
    (nStepCoxeterMatrix n).Group →* nStepGroup F :=
  (nStepCoxeterMatrix n).toCoxeterSystem.lift
    ⟨fun i ↦ ⟨nStepGen F i, Subgroup.subset_closure ⟨i, rfl⟩⟩, by
      intro i j
      apply Subtype.ext
      simpa using isLiftable_nStepGen F i j⟩

/-- `nStepCoxeterToGroup F` sends each simple reflection `sᵢ` to `φᵢ`. -/
@[simp]
theorem nStepCoxeterToGroup_simple {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) (i : Fin n) :
    ((nStepCoxeterToGroup F ((nStepCoxeterMatrix n).simple i) : nStepGroup F) :
      Equiv.Perm (NStepState d)) = nStepGen F i := by
  have h := (nStepCoxeterMatrix n).toCoxeterSystem.lift_apply_simple
    (f := fun i ↦ (⟨nStepGen F i, Subgroup.subset_closure ⟨i, rfl⟩⟩ : nStepGroup F))
    (fun i j ↦ Subtype.ext (by simpa using isLiftable_nStepGen F i j)) i
  exact congrArg Subtype.val h

/-- `nStepCoxeterToGroup F` is unconditionally surjective onto `G_{ns}`. -/
theorem nStepCoxeterToGroup_surjective {n : ℕ} {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) :
    Function.Surjective (nStepCoxeterToGroup F) := by
  have hmem : ∀ (σ : Equiv.Perm (NStepState d)) (hσ : σ ∈ nStepGroup F),
      (⟨σ, hσ⟩ : nStepGroup F) ∈ (nStepCoxeterToGroup F).range := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      refine ⟨(nStepCoxeterMatrix n).simple i, Subtype.ext ?_⟩
      exact nStepCoxeterToGroup_simple F i
    | one => exact one_mem _
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
    | inv x hx ihx => exact inv_mem ihx
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  rintro ⟨σ, hσ⟩ _
  exact hmem σ hσ

/-! ### Section 5.1: Explicit `3`-step construction, extra relation, and `|G_{3s}| ≤ 128` -/

section ThreeStep

/-- The `3`-step generator `φ(x, y, z, t) = (x, y ⊕ f(x), z, t)` (`main.tex:482`). -/
def phi3 {n₀ n₁ : ℕ} (f : BitString n₀ → BitString n₁) (n₂ n₃ : ℕ) :
    Equiv.Perm (BitString n₀ × BitString n₁ × BitString n₂ × BitString n₃) where
  toFun p := (p.1, p.2.1 + f p.1, p.2.2.1, p.2.2.2)
  invFun p := (p.1, p.2.1 + f p.1, p.2.2.1, p.2.2.2)
  left_inv p := Prod.ext rfl (Prod.ext (BitString.add_cancel_right p.2.1 (f p.1)) rfl)
  right_inv p := Prod.ext rfl (Prod.ext (BitString.add_cancel_right p.2.1 (f p.1)) rfl)

/-- The `3`-step generator `γ(x, y, z, t) = (x, y, z ⊕ g(y), t)` (`main.tex:484`). -/
def gamma3 (n₀ : ℕ) {n₁ n₂ : ℕ} (g : BitString n₁ → BitString n₂) (n₃ : ℕ) :
    Equiv.Perm (BitString n₀ × BitString n₁ × BitString n₂ × BitString n₃) where
  toFun p := (p.1, p.2.1, p.2.2.1 + g p.2.1, p.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.1 + g p.2.1, p.2.2.2)
  left_inv p :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext (BitString.add_cancel_right p.2.2.1 (g p.2.1)) rfl))
  right_inv p :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext (BitString.add_cancel_right p.2.2.1 (g p.2.1)) rfl))

/-- The `3`-step generator `ρ(x, y, z, t) = (x, y, z, t ⊕ h(z))` (`main.tex:486`). -/
def rho3 (n₀ n₁ : ℕ) {n₂ n₃ : ℕ} (h : BitString n₂ → BitString n₃) :
    Equiv.Perm (BitString n₀ × BitString n₁ × BitString n₂ × BitString n₃) where
  toFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2 + h p.2.2.1)
  invFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2 + h p.2.2.1)
  left_inv p :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (BitString.add_cancel_right p.2.2.2 (h p.2.2.1))))
  right_inv p :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (BitString.add_cancel_right p.2.2.2 (h p.2.2.1))))

variable {n₀ n₁ n₂ n₃ : ℕ}

@[simp]
theorem phi3_apply (f : BitString n₀ → BitString n₁)
    (x : BitString n₀) (y : BitString n₁) (z : BitString n₂) (t : BitString n₃) :
    phi3 f n₂ n₃ (x, y, z, t) = (x, y + f x, z, t) := by
  rfl

@[simp]
theorem gamma3_apply (g : BitString n₁ → BitString n₂)
    (x : BitString n₀) (y : BitString n₁) (z : BitString n₂) (t : BitString n₃) :
    gamma3 n₀ g n₃ (x, y, z, t) = (x, y, z + g y, t) := by
  rfl

@[simp]
theorem rho3_apply (h : BitString n₂ → BitString n₃)
    (x : BitString n₀) (y : BitString n₁) (z : BitString n₂) (t : BitString n₃) :
    rho3 n₀ n₁ h (x, y, z, t) = (x, y, z, t + h z) := by
  rfl

/-- The `3`-step subgroup `G_{3s} = ⟨φ, γ, ρ⟩` (`main.tex`, Section 5.1). -/
def threeStepGroup (f : BitString n₀ → BitString n₁) (g : BitString n₁ → BitString n₂)
    (h : BitString n₂ → BitString n₃) :
    Subgroup (Equiv.Perm (BitString n₀ × BitString n₁ × BitString n₂ × BitString n₃)) :=
  Subgroup.closure {phi3 f n₂ n₃, gamma3 n₀ g n₃, rho3 n₀ n₁ h}

/-- Section 5.1 composition formula (`main.tex:491–497`). -/
theorem rho3_mul_gamma3_mul_phi3_apply (f : BitString n₀ → BitString n₁)
    (g : BitString n₁ → BitString n₂) (h : BitString n₂ → BitString n₃)
    (x : BitString n₀) (y : BitString n₁) (z : BitString n₂) (t : BitString n₃) :
    (rho3 n₀ n₁ h * gamma3 n₀ g n₃ * phi3 f n₂ n₃) (x, y, z, t) =
      (x, y + f x, z + g (y + f x), t + h (z + g (y + f x))) := by
  simp only [Equiv.Perm.mul_apply, phi3_apply, gamma3_apply, rho3_apply]

/-- Section 5.1 computation of `h(g(f(x)))` (`main.tex:502`). -/
theorem rho3_mul_gamma3_mul_phi3_zero (f : BitString n₀ → BitString n₁)
    (g : BitString n₁ → BitString n₂) (h : BitString n₂ → BitString n₃) (x : BitString n₀) :
    (rho3 n₀ n₁ h * gamma3 n₀ g n₃ * phi3 f n₂ n₃) (x, 0, 0, 0) =
      (x, f x, g (f x), h (g (f x))) := by
  rw [rho3_mul_gamma3_mul_phi3_apply, zero_add, zero_add, zero_add]

/-- Section 5.1 defining relations (`main.tex:511`):
`φ² = γ² = ρ² = e`, `(φ ∘ γ)⁴ = e`, `(γ ∘ ρ)⁴ = e`, and `(φ ∘ ρ)² = e`. -/
theorem threeStep_relations (f : BitString n₀ → BitString n₁) (g : BitString n₁ → BitString n₂)
    (h : BitString n₂ → BitString n₃) :
    phi3 f n₂ n₃ * phi3 f n₂ n₃ = 1 ∧
    gamma3 n₀ g n₃ * gamma3 n₀ g n₃ = 1 ∧
    rho3 n₀ n₁ h * rho3 n₀ n₁ h = 1 ∧
    (phi3 f n₂ n₃ * gamma3 n₀ g n₃) ^ 4 = 1 ∧
    (gamma3 n₀ g n₃ * rho3 n₀ n₁ h) ^ 4 = 1 ∧
    (phi3 f n₂ n₃ * rho3 n₀ n₁ h) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext1 ⟨x, y, z, t⟩
    simp only [Equiv.Perm.mul_apply, phi3_apply, Equiv.Perm.one_apply, BitString.add_cancel_right]
  · ext1 ⟨x, y, z, t⟩
    simp only [Equiv.Perm.mul_apply, gamma3_apply, Equiv.Perm.one_apply, BitString.add_cancel_right]
  · ext1 ⟨x, y, z, t⟩
    simp only [Equiv.Perm.mul_apply, rho3_apply, Equiv.Perm.one_apply, BitString.add_cancel_right]
  · have hsq : ∀ x y z t,
        ((phi3 f n₂ n₃ * gamma3 n₀ g n₃) ^ 2) (x, y, z, t) =
          (x, y, z + g y + g (y + f x), t) := by
      intro x y z t
      simp only [pow_two, Equiv.Perm.mul_apply, gamma3_apply, phi3_apply,
        BitString.add_cancel_right]
    ext1 ⟨x, y, z, t⟩
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Equiv.Perm.mul_apply, hsq, hsq,
      Equiv.Perm.one_apply]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    rw [add_assoc z (g y) (g (y + f x)), add_assoc z (g y + g (y + f x)) (g y),
      add_assoc z ((g y + g (y + f x)) + g y) (g (y + f x))]
    have hc : (g y + g (y + f x)) + g y + g (y + f x) = 0 := by
      rw [add_comm (g y) (g (y + f x)), add_assoc (g (y + f x)) (g y) (g y),
        BitString.add_self, add_zero, BitString.add_self]
    rw [hc, add_zero]
  · have hsq : ∀ x y z t,
        ((gamma3 n₀ g n₃ * rho3 n₀ n₁ h) ^ 2) (x, y, z, t) =
          (x, y, z, t + h z + h (z + g y)) := by
      intro x y z t
      simp only [pow_two, Equiv.Perm.mul_apply, rho3_apply, gamma3_apply,
        BitString.add_cancel_right]
    ext1 ⟨x, y, z, t⟩
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Equiv.Perm.mul_apply, hsq, hsq,
      Equiv.Perm.one_apply]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    rw [add_assoc t (h z) (h (z + g y)), add_assoc t (h z + h (z + g y)) (h z),
      add_assoc t ((h z + h (z + g y)) + h z) (h (z + g y))]
    have hc : (h z + h (z + g y)) + h z + h (z + g y) = 0 := by
      rw [add_comm (h z) (h (z + g y)), add_assoc (h (z + g y)) (h z) (h z),
        BitString.add_self, add_zero, BitString.add_self]
    rw [hc, add_zero]
  · ext1 ⟨x, y, z, t⟩
    simp only [pow_two, Equiv.Perm.mul_apply, phi3_apply, rho3_apply, Equiv.Perm.one_apply,
      BitString.add_cancel_right]

/-- Universal extra relation satisfied by every `3`-step group `G_{3s}` (not implied by the
Coxeter relations `R₁ ∪ R₂ ∪ R₃`, where `s₃ s₂ s₁ s₂` has infinite order):
`(ρ ∘ γ ∘ φ ∘ γ)⁴ = e`. -/
theorem threeStep_extra_relation (f : BitString n₀ → BitString n₁) (g : BitString n₁ → BitString n₂)
    (h : BitString n₂ → BitString n₃) :
    (rho3 n₀ n₁ h * gamma3 n₀ g n₃ * phi3 f n₂ n₃ * gamma3 n₀ g n₃) ^ 4 = 1 := by
  have hsq : ∀ x y z t,
      ((rho3 n₀ n₁ h * gamma3 n₀ g n₃ * phi3 f n₂ n₃ * gamma3 n₀ g n₃) ^ 2) (x, y, z, t) =
        (x, y, z, t + h (z + g y + g (y + f x)) + h z) := by
    intro x y z t
    simp only [pow_two, Equiv.Perm.mul_apply, gamma3_apply, phi3_apply, rho3_apply,
      BitString.add_cancel_right]
  ext1 ⟨x, y, z, t⟩
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Equiv.Perm.mul_apply, hsq, hsq, Equiv.Perm.one_apply]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  set a := h (z + g y + g (y + f x))
  set b := h z
  rw [add_assoc t a b, add_assoc t (a + b) a, add_assoc t ((a + b) + a) b]
  have hc : (a + b) + a + b = 0 := by
    rw [add_comm a b, add_assoc b a a, BitString.add_self, add_zero, BitString.add_self]
  rw [hc, add_zero]

/-- Helper constructing the `t`-shift involution `(x, y, z, t) ↦ (x, y, z, t + u x y z)`. -/
private def tShift (u : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃) :
    Equiv.Perm (BitString n₀ × BitString n₁ × BitString n₂ × BitString n₃) where
  toFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2 + u p.1 p.2.1 p.2.2.1)
  invFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2 + u p.1 p.2.1 p.2.2.1)
  left_inv p :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (BitString.add_cancel_right p.2.2.2 _)))
  right_inv p :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (BitString.add_cancel_right p.2.2.2 _)))

private lemma tShift_apply (u : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃)
    (x : BitString n₀) (y : BitString n₁) (z : BitString n₂) (t : BitString n₃) :
    tShift u (x, y, z, t) = (x, y, z, t + u x y z) :=
  rfl

private lemma tShift_mul_tShift
    (u v : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃) :
    tShift u * tShift v = tShift (fun x y z ↦ v x y z + u x y z) := by
  ext1 ⟨x, y, z, t⟩
  simp only [Equiv.Perm.mul_apply, tShift_apply, add_assoc]

private lemma tShift_comm (u v : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃) :
    tShift u * tShift v = tShift v * tShift u := by
  rw [tShift_mul_tShift, tShift_mul_tShift]
  congr 1; funext x y z; exact add_comm _ _

private lemma tShift_mul_self (u : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃) :
    tShift u * tShift u = 1 := by
  ext1 ⟨x, y, z, t⟩
  simp only [Equiv.Perm.mul_apply, tShift_apply, Equiv.Perm.one_apply, BitString.add_cancel_right]

/-- **Universal order bound for `3`-step computation**: for *every* choice of register widths
`n₀, n₁, n₂, n₃` and *every* triple of Boolean functions `f, g, h`, the generated subgroup
`G_{3s}` is a quotient of the wreath product `C₂ ≀ D₈` and satisfies `|G_{3s}| ≤ 128`. -/
theorem natCard_threeStepGroup_le_128 (f : BitString n₀ → BitString n₁)
    (g : BitString n₁ → BitString n₂) (h : BitString n₂ → BitString n₃) :
    Nat.card (threeStepGroup f g h) ≤ 128 := by
  obtain ⟨hφ2, hγ2, hρ2, hφγ4, -, -⟩ := threeStep_relations f g h
  let u₀ : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃ := fun _ _ z ↦ h z
  let u₁ : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃ := fun _ y z ↦ h (z + g y)
  let u₂ : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃ :=
    fun x y z ↦ h (z + g (y + f x))
  let u₃ : BitString n₀ → BitString n₁ → BitString n₂ → BitString n₃ :=
    fun x y z ↦ h (z + g y + g (y + f x))
  let e₀ := tShift u₀
  let e₁ := tShift u₁
  let e₂ := tShift u₂
  let e₃ := tShift u₃
  let dHom : DihedralGroup 4 →*
      Equiv.Perm (BitString n₀ × BitString n₁ × BitString n₂ × BitString n₃) :=
    TauCeti.dihedralHom hφ2 hγ2 hφγ4
  let param : (Bool × Bool × Bool × Bool) × DihedralGroup 4 →
      Equiv.Perm (BitString n₀ × BitString n₁ × BitString n₂ × BitString n₃) :=
    fun ⟨⟨b₀, b₁, b₂, b₃⟩, d⟩ ↦
      (if b₀ then e₀ else 1) * (if b₁ then e₁ else 1) *
        (if b₂ then e₂ else 1) * (if b₃ then e₃ else 1) * dHom d
  have hρ_eq : rho3 n₀ n₁ h = e₀ := by
    ext1 ⟨x, y, z, t⟩; rfl
  have hφ_conj : phi3 f n₂ n₃ * e₀ = e₀ * phi3 f n₂ n₃ ∧ phi3 f n₂ n₃ * e₁ = e₂ * phi3 f n₂ n₃ ∧
      phi3 f n₂ n₃ * e₂ = e₁ * phi3 f n₂ n₃ ∧ phi3 f n₂ n₃ * e₃ = e₃ * phi3 f n₂ n₃ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext1 ⟨x, y, z, t⟩
      simp only [Equiv.Perm.mul_apply, e₀, u₀, tShift_apply, phi3_apply]
    · ext1 ⟨x, y, z, t⟩
      simp only [Equiv.Perm.mul_apply, e₁, e₂, u₁, u₂, tShift_apply, phi3_apply,
        BitString.add_cancel_right]
    · ext1 ⟨x, y, z, t⟩
      simp only [Equiv.Perm.mul_apply, e₁, e₂, u₁, u₂, tShift_apply, phi3_apply]
    · ext1 ⟨x, y, z, t⟩
      simp only [Equiv.Perm.mul_apply, e₃, u₃, tShift_apply, phi3_apply,
        BitString.add_cancel_right]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      congr 2
      rw [add_assoc z (g (y + f x)) (g y), add_comm (g (y + f x)) (g y), ← add_assoc]
  have hγ_conj : gamma3 n₀ g n₃ * e₀ = e₁ * gamma3 n₀ g n₃ ∧
      gamma3 n₀ g n₃ * e₁ = e₀ * gamma3 n₀ g n₃ ∧
      gamma3 n₀ g n₃ * e₂ = e₃ * gamma3 n₀ g n₃ ∧
      gamma3 n₀ g n₃ * e₃ = e₂ * gamma3 n₀ g n₃ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext1 ⟨x, y, z, t⟩
      simp only [Equiv.Perm.mul_apply, e₀, e₁, u₀, u₁, tShift_apply, gamma3_apply,
        BitString.add_cancel_right]
    · ext1 ⟨x, y, z, t⟩
      simp only [Equiv.Perm.mul_apply, e₀, e₁, u₀, u₁, tShift_apply, gamma3_apply]
    · ext1 ⟨x, y, z, t⟩
      simp only [Equiv.Perm.mul_apply, e₂, e₃, u₂, u₃, tShift_apply, gamma3_apply,
        BitString.add_cancel_right]
    · ext1 ⟨x, y, z, t⟩
      simp only [Equiv.Perm.mul_apply, e₂, e₃, u₂, u₃, tShift_apply, gamma3_apply]
  have hd_sr0 : dHom (DihedralGroup.sr 0) = phi3 f n₂ n₃ := by
    simp [dHom]
  have hd_sr1 : dHom (DihedralGroup.sr 1) = gamma3 n₀ g n₃ := by
    rw [TauCeti.dihedralHom_sr]
    have hcast : (ZMod.cast (1 : ZMod 4) : ℤ) = 1 := rfl
    rw [hcast, zpow_one, ← mul_assoc, hφ2, one_mul]
  have hφ_param : ∀ b₀ b₁ b₂ b₃ d,
      phi3 f n₂ n₃ * param ((b₀, b₁, b₂, b₃), d) =
        param ((b₀, b₂, b₁, b₃), DihedralGroup.sr 0 * d) := by
    intro b₀ b₁ b₂ b₃ d
    have hcomm12 : (if b₁ then e₂ else 1) * (if b₂ then e₁ else 1) =
        (if b₂ then e₁ else 1) * (if b₁ then e₂ else 1) := by
      cases b₁ <;> cases b₂ <;> simp [e₁, e₂, tShift_comm]
    have hm : ∀ (b : Bool) (a a' : _), phi3 f n₂ n₃ * a = a' * phi3 f n₂ n₃ →
        phi3 f n₂ n₃ * (if b then a else 1) = (if b then a' else 1) * phi3 f n₂ n₃ := by
      intro b a a' hma; cases b <;> simp [hma]
    dsimp only [param]
    rw [map_mul, hd_sr0]
    calc
      phi3 f n₂ n₃ * ((if b₀ then e₀ else 1) * (if b₁ then e₁ else 1) *
          (if b₂ then e₂ else 1) * (if b₃ then e₃ else 1) * dHom d)
        = (phi3 f n₂ n₃ * (if b₀ then e₀ else 1)) * (if b₁ then e₁ else 1) *
            (if b₂ then e₂ else 1) * (if b₃ then e₃ else 1) * dHom d := by simp only [mul_assoc]
      _ = (if b₀ then e₀ else 1) * (phi3 f n₂ n₃ * (if b₁ then e₁ else 1)) *
            (if b₂ then e₂ else 1) * (if b₃ then e₃ else 1) * dHom d := by
          rw [hm b₀ e₀ e₀ hφ_conj.1]; simp only [mul_assoc]
      _ = (if b₀ then e₀ else 1) * (if b₁ then e₂ else 1) *
            (phi3 f n₂ n₃ * (if b₂ then e₂ else 1)) * (if b₃ then e₃ else 1) * dHom d := by
          rw [hm b₁ e₁ e₂ hφ_conj.2.1]; simp only [mul_assoc]
      _ = (if b₀ then e₀ else 1) * (if b₁ then e₂ else 1) * (if b₂ then e₁ else 1) *
            (phi3 f n₂ n₃ * (if b₃ then e₃ else 1)) * dHom d := by
          rw [hm b₂ e₂ e₁ hφ_conj.2.2.1]; simp only [mul_assoc]
      _ = (if b₀ then e₀ else 1) * ((if b₁ then e₂ else 1) * (if b₂ then e₁ else 1)) *
            (if b₃ then e₃ else 1) * (phi3 f n₂ n₃ * dHom d) := by
          rw [hm b₃ e₃ e₃ hφ_conj.2.2.2]; simp only [mul_assoc]
      _ = (if b₀ then e₀ else 1) * (if b₂ then e₁ else 1) * (if b₁ then e₂ else 1) *
            (if b₃ then e₃ else 1) * (phi3 f n₂ n₃ * dHom d) := by
          rw [hcomm12]; simp only [mul_assoc]
  have hγ_param : ∀ b₀ b₁ b₂ b₃ d,
      gamma3 n₀ g n₃ * param ((b₀, b₁, b₂, b₃), d) =
        param ((b₁, b₀, b₃, b₂), DihedralGroup.sr 1 * d) := by
    intro b₀ b₁ b₂ b₃ d
    have hcomm01 : (if b₀ then e₁ else 1) * (if b₁ then e₀ else 1) =
        (if b₁ then e₀ else 1) * (if b₀ then e₁ else 1) := by
      cases b₀ <;> cases b₁ <;> simp [e₀, e₁, tShift_comm]
    have hcomm23 : (if b₂ then e₃ else 1) * (if b₃ then e₂ else 1) =
        (if b₃ then e₂ else 1) * (if b₂ then e₃ else 1) := by
      cases b₂ <;> cases b₃ <;> simp [e₂, e₃, tShift_comm]
    have hm : ∀ (b : Bool) (a a' : _), gamma3 n₀ g n₃ * a = a' * gamma3 n₀ g n₃ →
        gamma3 n₀ g n₃ * (if b then a else 1) = (if b then a' else 1) * gamma3 n₀ g n₃ := by
      intro b a a' hma; cases b <;> simp [hma]
    dsimp only [param]
    rw [map_mul, hd_sr1]
    calc
      gamma3 n₀ g n₃ * ((if b₀ then e₀ else 1) * (if b₁ then e₁ else 1) *
          (if b₂ then e₂ else 1) * (if b₃ then e₃ else 1) * dHom d)
        = (gamma3 n₀ g n₃ * (if b₀ then e₀ else 1)) * (if b₁ then e₁ else 1) *
            (if b₂ then e₂ else 1) * (if b₃ then e₃ else 1) * dHom d := by simp only [mul_assoc]
      _ = (if b₀ then e₁ else 1) * (gamma3 n₀ g n₃ * (if b₁ then e₁ else 1)) *
            (if b₂ then e₂ else 1) * (if b₃ then e₃ else 1) * dHom d := by
          rw [hm b₀ e₀ e₁ hγ_conj.1]; simp only [mul_assoc]
      _ = (if b₀ then e₁ else 1) * (if b₁ then e₀ else 1) *
            (gamma3 n₀ g n₃ * (if b₂ then e₂ else 1)) * (if b₃ then e₃ else 1) * dHom d := by
          rw [hm b₁ e₁ e₀ hγ_conj.2.1]; simp only [mul_assoc]
      _ = (if b₀ then e₁ else 1) * (if b₁ then e₀ else 1) * (if b₂ then e₃ else 1) *
            (gamma3 n₀ g n₃ * (if b₃ then e₃ else 1)) * dHom d := by
          rw [hm b₂ e₂ e₃ hγ_conj.2.2.1]; simp only [mul_assoc]
      _ = ((if b₀ then e₁ else 1) * (if b₁ then e₀ else 1)) *
            ((if b₂ then e₃ else 1) * (if b₃ then e₂ else 1)) * (gamma3 n₀ g n₃ * dHom d) := by
          rw [hm b₃ e₃ e₂ hγ_conj.2.2.2]; simp only [mul_assoc]
      _ = (if b₁ then e₀ else 1) * (if b₀ then e₁ else 1) * (if b₃ then e₂ else 1) *
            (if b₂ then e₃ else 1) * (gamma3 n₀ g n₃ * dHom d) := by
          rw [hcomm01, hcomm23]; simp only [mul_assoc]
  have hρ_param : ∀ b₀ b₁ b₂ b₃ d,
      rho3 n₀ n₁ h * param ((b₀, b₁, b₂, b₃), d) = param ((!b₀, b₁, b₂, b₃), d) := by
    intro b₀ b₁ b₂ b₃ d
    dsimp only [param]
    rw [hρ_eq]
    cases b₀
    · simp [mul_assoc]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, ← mul_assoc]
      rw [show e₀ * e₀ = 1 from tShift_mul_self u₀, one_mul]
  have hsub : (threeStepGroup f g h : Set _) ⊆ Set.range param := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction_left with
    | one =>
      exact ⟨((false, false, false, false), DihedralGroup.r 0), by simp [param]⟩
    | mul_left x hx y hy ihy =>
      rcases ihy with ⟨⟨⟨b₀, b₁, b₂, b₃⟩, d⟩, rfl⟩
      rcases hx with rfl | rfl | rfl
      · exact ⟨((b₀, b₂, b₁, b₃), DihedralGroup.sr 0 * d), (hφ_param b₀ b₁ b₂ b₃ d).symm⟩
      · exact ⟨((b₁, b₀, b₃, b₂), DihedralGroup.sr 1 * d), (hγ_param b₀ b₁ b₂ b₃ d).symm⟩
      · exact ⟨((!b₀, b₁, b₂, b₃), d), (hρ_param b₀ b₁ b₂ b₃ d).symm⟩
    | inv_mul_cancel x hx y hy ihy =>
      rcases ihy with ⟨⟨⟨b₀, b₁, b₂, b₃⟩, d⟩, rfl⟩
      rcases hx with rfl | rfl | rfl
      · rw [(eq_inv_of_mul_eq_one_right hφ2).symm]
        exact ⟨((b₀, b₂, b₁, b₃), DihedralGroup.sr 0 * d), (hφ_param b₀ b₁ b₂ b₃ d).symm⟩
      · rw [(eq_inv_of_mul_eq_one_right hγ2).symm]
        exact ⟨((b₁, b₀, b₃, b₂), DihedralGroup.sr 1 * d), (hγ_param b₀ b₁ b₂ b₃ d).symm⟩
      · rw [(eq_inv_of_mul_eq_one_right hρ2).symm]
        exact ⟨((!b₀, b₁, b₂, b₃), d), (hρ_param b₀ b₁ b₂ b₃ d).symm⟩
  have hle : Nat.card (threeStepGroup f g h) ≤
      Nat.card ((Bool × Bool × Bool × Bool) × DihedralGroup 4) := by
    have h1 : Nat.card (threeStepGroup f g h) ≤ Nat.card (Set.range param) :=
      Nat.card_le_card_of_injective
        (fun x : threeStepGroup f g h ↦ (⟨x.1, hsub x.2⟩ : Set.range param))
        (fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : Set.range param → _) hab))
    have h2 : Nat.card (Set.range param) ≤
        Nat.card ((Bool × Bool × Bool × Bool) × DihedralGroup 4) :=
      Nat.card_le_card_of_surjective (Set.rangeFactorization param)
        (fun ⟨_, ⟨a, ha⟩⟩ ↦ ⟨a, Subtype.ext ha⟩)
    exact le_trans h1 h2
  have hcard : Nat.card ((Bool × Bool × Bool × Bool) × DihedralGroup 4) = 128 := by
    rw [Nat.card_eq_fintype_card]
    simp [DihedralGroup.card]
  exact hcard ▸ hle

end ThreeStep

/-! ### Case 2 Refutations: Infinitude of `(nStepCoxeterMatrix n).Group` for `n ≥ 3` -/

private def affRefl1 : Equiv.Perm (ℤ × ℤ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def affRefl2 : Equiv.Perm (ℤ × ℤ) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

private def affRefl3 : Equiv.Perm (ℤ × ℤ) where
  toFun p := (2 - p.1, p.2)
  invFun p := (2 - p.1, p.2)
  left_inv p := Prod.ext (by dsimp; omega) rfl
  right_inv p := Prod.ext (by dsimp; omega) rfl

private def affGen (n : ℕ) (i : Fin n) : Equiv.Perm (ℤ × ℤ) :=
  if i.val = 0 then affRefl1
  else if i.val = 1 then affRefl2
  else if i.val = 2 then affRefl3
  else 1

private lemma isLiftable_affGen (n : ℕ) : (nStepCoxeterMatrix n).IsLiftable (affGen n) := by
  have h11 : affRefl1 * affRefl1 = 1 := by
    ext ⟨a, b⟩ <;> simp [affRefl1]
  have h22 : affRefl2 * affRefl2 = 1 := by
    ext ⟨a, b⟩ <;> simp [affRefl2]
  have h33 : affRefl3 * affRefl3 = 1 := by
    ext1 ⟨a, b⟩
    exact Prod.ext (by simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, affRefl3,
      Equiv.coe_fn_mk]; omega) rfl
  have h12 : (affRefl1 * affRefl2) ^ 4 = 1 := by
    ext ⟨a, b⟩ <;> simp [pow_succ, affRefl1, affRefl2]
  have h21 : (affRefl2 * affRefl1) ^ 4 = 1 := by
    ext ⟨a, b⟩ <;> simp [pow_succ, affRefl1, affRefl2]
  have h23 : (affRefl2 * affRefl3) ^ 4 = 1 := by
    ext ⟨a, b⟩ <;>
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
        affRefl2, affRefl3, Equiv.coe_fn_mk] <;> omega
  have h32 : (affRefl3 * affRefl2) ^ 4 = 1 := by
    ext ⟨a, b⟩ <;>
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
        affRefl2, affRefl3, Equiv.coe_fn_mk] <;> omega
  have h13 : (affRefl1 * affRefl3) ^ 2 = 1 := by
    ext ⟨a, b⟩ <;>
      simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
        affRefl1, affRefl3, Equiv.coe_fn_mk] <;> omega
  have h31 : (affRefl3 * affRefl1) ^ 2 = 1 := by
    ext ⟨a, b⟩ <;>
      simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
        affRefl1, affRefl3, Equiv.coe_fn_mk] <;> omega
  have hsq_all : ∀ k : Fin n, affGen n k * affGen n k = 1 := by
    intro k
    unfold affGen
    split_ifs
    · exact h11
    · exact h22
    · exact h33
    · exact mul_one 1
  have hpow4_self : ∀ k : Fin n, affGen n k ^ 4 = 1 := by
    intro k
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_two, pow_two, hsq_all k, mul_one]
  intro i j
  change (affGen n i * affGen n j) ^
      (if i = j then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 4 else 2) = 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, pow_one]
    exact hsq_all i
  · simp only [hij, ↓reduceIte]
    have hval_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases hi3 : 3 ≤ i.val
    · have hgi : affGen n i = 1 := by
        have h0 : i.val ≠ 0 := by omega
        have h1 : i.val ≠ 1 := by omega
        have h2 : i.val ≠ 2 := by omega
        simp only [affGen, h0, h1, h2, ↓reduceIte]
      rw [hgi, one_mul]
      split_ifs
      · exact hpow4_self j
      · rw [pow_two]; exact hsq_all j
    · by_cases hj3 : 3 ≤ j.val
      · have hgj : affGen n j = 1 := by
          have h0 : j.val ≠ 0 := by omega
          have h1 : j.val ≠ 1 := by omega
          have h2 : j.val ≠ 2 := by omega
          simp only [affGen, h0, h1, h2, ↓reduceIte]
        rw [hgj, mul_one]
        split_ifs
        · exact hpow4_self i
        · rw [pow_two]; exact hsq_all i
      · interval_cases hi : i.val <;> interval_cases hj : j.val
        · exact absurd rfl hval_ne
        · have hgi : affGen n i = affRefl1 := by simp [affGen, hi]
          have hgj : affGen n j = affRefl2 := by simp [affGen, hj]
          simpa [hgi, hgj] using h12
        · have hgi : affGen n i = affRefl1 := by simp [affGen, hi]
          have hgj : affGen n j = affRefl3 := by simp [affGen, hj]
          simpa [hgi, hgj] using h13
        · have hgi : affGen n i = affRefl2 := by simp [affGen, hi]
          have hgj : affGen n j = affRefl1 := by simp [affGen, hj]
          simpa [hgi, hgj] using h21
        · exact absurd rfl hval_ne
        · have hgi : affGen n i = affRefl2 := by simp [affGen, hi]
          have hgj : affGen n j = affRefl3 := by simp [affGen, hj]
          simpa [hgi, hgj] using h23
        · have hgi : affGen n i = affRefl3 := by simp [affGen, hi]
          have hgj : affGen n j = affRefl1 := by simp [affGen, hj]
          simpa [hgi, hgj] using h31
        · have hgi : affGen n i = affRefl3 := by simp [affGen, hi]
          have hgj : affGen n j = affRefl2 := by simp [affGen, hj]
          simpa [hgi, hgj] using h32
        · exact absurd rfl hval_ne

/-- **Infinitude of the Section 5 Coxeter group for all `n ≥ 3`**: the Coxeter group
`⟨s₁, …, sₙ | R₁ ∪ R₂ ∪ R₃⟩` (`(nStepCoxeterMatrix n).Group`) is infinite for every `n ≥ 3`,
because the affine `C̃₂` reflection representation sends `s₂ s₁ s₀ s₁` to the infinite-order
translation `(a, b) ↦ (a + 2, b)` on `ℤ × ℤ`. -/
theorem infinite_nStepCoxeterGroup {n : ℕ} (hn : 3 ≤ n) :
    Infinite (nStepCoxeterMatrix n).Group := by
  let cs := (nStepCoxeterMatrix n).toCoxeterSystem
  let affHom : (nStepCoxeterMatrix n).Group →* Equiv.Perm (ℤ × ℤ) :=
    cs.lift ⟨affGen n, isLiftable_affGen n⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let w : (nStepCoxeterMatrix n).Group := cs.simple i2 * cs.simple i1 * cs.simple i0 * cs.simple i1
  have hw : ∀ a b : ℤ, affHom w (a, b) = (a + 2, b) := by
    intro a b
    have h0 : affHom (cs.simple i0) = affRefl1 := by
      rw [cs.lift_apply_simple]; simp [affGen, i0]
    have h1 : affHom (cs.simple i1) = affRefl2 := by
      rw [cs.lift_apply_simple]; simp [affGen, i1]
    have h2 : affHom (cs.simple i2) = affRefl3 := by
      rw [cs.lift_apply_simple]; simp [affGen, i2]
    simp only [w, map_mul, h0, h1, h2, Equiv.Perm.mul_apply, affRefl1, affRefl2, affRefl3,
      Equiv.coe_fn_mk]
    exact Prod.ext (by omega) (by omega)
  have hw_pow : ∀ k : ℕ, affHom (w ^ k) (0, 0) = (2 * (k : ℤ), 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, hw]
      exact Prod.ext (by push_cast; omega) rfl
  refine Infinite.of_injective (fun k : ℕ ↦ w ^ k) ?_
  intro k₁ k₂ heq
  have hpt := congrArg (fun g ↦ affHom g (0, 0)) heq
  rw [hw_pow k₁, hw_pow k₂] at hpt
  have hfst := congrArg Prod.fst hpt
  dsimp at hfst
  omega

/-- **Refutation of Section 5.1 (`main.tex:514–518`)**: for *every* choice of register widths
`n₀, n₁, n₂, n₃` and *every* triple of Boolean functions `f, g, h`, the `3`-step group
`G_{3s}` is finite (`|G_{3s}| ≤ 128`) and therefore is *never* isomorphic to the Coxeter group
`⟨φ, γ, ρ | φ² = γ² = ρ² = (φ ∘ γ)⁴ = (γ ∘ ρ)⁴ = (φ ∘ ρ)² = e⟩`. -/
theorem refute_threeStep_coxeterPresentation {n₀ n₁ n₂ n₃ : ℕ}
    (f : BitString n₀ → BitString n₁) (g : BitString n₁ → BitString n₂)
    (h : BitString n₂ → BitString n₃) :
    IsEmpty (threeStepGroup f g h ≃* (nStepCoxeterMatrix 3).Group) := by
  refine ⟨fun e ↦ ?_⟩
  have hinf3 : Infinite (nStepCoxeterMatrix 3).Group := infinite_nStepCoxeterGroup (by omega)
  have hinfG : Infinite (threeStepGroup f g h) :=
    @Infinite.of_surjective _ _ hinf3 e e.surjective
  exact @not_finite _ hinfG inferInstance

/-- **Refutation of Section 5.2 (`main.tex:541–561`)**: for *every* `n ≥ 3`, *every* choice of
register widths `d : Fin (n + 1) → ℕ`, and *every* sequence of Boolean functions `F`, the `n`-step
group `G_{ns}` is finite and therefore is *never* isomorphic to the Coxeter group
`⟨φ₁, …, φₙ | R₁ ∪ R₂ ∪ R₃⟩` (`(nStepCoxeterMatrix n).Group`). -/
theorem refute_nStep_coxeterPresentation {n : ℕ} (hn : 3 ≤ n) {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) :
    IsEmpty (nStepGroup F ≃* (nStepCoxeterMatrix n).Group) := by
  refine ⟨fun e ↦ ?_⟩
  have hinfn : Infinite (nStepCoxeterMatrix n).Group := infinite_nStepCoxeterGroup hn
  have hinfG : Infinite (nStepGroup F) :=
    @Infinite.of_surjective _ _ hinfn e e.surjective
  exact @not_finite _ hinfG inferInstance

/-- For every `n ≥ 3`, the canonical quotient homomorphism `nStepCoxeterToGroup F` from the
Coxeter group `(nStepCoxeterMatrix n).Group` onto `G_{ns}` is never injective. -/
theorem not_injective_nStepCoxeterToGroup {n : ℕ} (hn : 3 ≤ n) {d : Fin (n + 1) → ℕ}
    (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ)) :
    ¬ Function.Injective (nStepCoxeterToGroup F) := by
  intro hinj
  have hinfn : Infinite (nStepCoxeterMatrix n).Group := infinite_nStepCoxeterGroup hn
  have hinfG : Infinite (nStepGroup F) :=
    @Infinite.of_injective _ _ hinfn _ hinj
  exact @not_finite _ hinfG inferInstance

/-! ### Standing-hypothesis non-vacuity and sharpness witness for Section 5 -/

/-- **Standing-hypothesis non-vacuity and sharpness witness for Section 5.1**:
There exist non-invertible, non-constant Boolean maps `f, g, h : 𝔹² → 𝔹²` with non-invertible
composite `h ∘ g ∘ f` such that the three generators `φ, γ, ρ` achieve the exact Coxeter orders
`orderOf (φ ∘ γ) = 4`, `orderOf (γ ∘ ρ) = 4`, `orderOf (φ ∘ ρ) = 2`, the generated subgroup
`G_{3s}` achieves the sharp universal maximum order `|G_{3s}| = 128`, and yet
`IsEmpty (threeStepGroup f g h ≃* (nStepCoxeterMatrix 3).Group)`. -/
theorem witness_threeStep_sharp_128 :
    ∃ (f g h : BitString 2 → BitString 2),
      ¬ Function.Bijective f ∧ ¬ Function.Bijective g ∧ ¬ Function.Bijective h ∧
      ¬ Function.Bijective (h ∘ g ∘ f) ∧
      orderOf (phi3 f 2 2 * gamma3 2 g 2) = 4 ∧
      orderOf (gamma3 2 g 2 * rho3 2 2 h) = 4 ∧
      orderOf (phi3 f 2 2 * rho3 2 2 h) = 2 ∧
      Nat.card (threeStepGroup f g h) = 128 ∧
      IsEmpty (threeStepGroup f g h ≃* (nStepCoxeterMatrix 3).Group) := by
  let f : BitString 2 → BitString 2 := fun x i ↦ if i = 0 then x 0 else false
  let g : BitString 2 → BitString 2 := fun y i ↦ if i = 0 then y 0 else !y 0
  let h : BitString 2 → BitString 2 :=
    fun z i ↦ if i = 0 then (!z 0 && !z 1) else false
  let z0 : BitString 2 := fun _ ↦ false
  let x1 : BitString 2 := fun i ↦ i = 0
  let z01 : BitString 2 := fun i ↦ i = 1
  let z11 : BitString 2 := fun _ ↦ true
  have hf_nb : ¬ Function.Bijective f := by
    intro hb
    have h01 : f z0 = f z01 := by funext i; fin_cases i <;> rfl
    have h1 := congrFun (hb.1 h01) 1; simp [z0, z01] at h1
  have hg_nb : ¬ Function.Bijective g := by
    intro hb
    have h01 : g z0 = g z01 := by funext i; fin_cases i <;> rfl
    have h1 := congrFun (hb.1 h01) 1; simp [z0, z01] at h1
  have hh_nb : ¬ Function.Bijective h := by
    intro hb
    have h01 : h x1 = h z01 := by funext i; fin_cases i <;> rfl
    have h0 := congrFun (hb.1 h01) 0; simp [x1, z01] at h0
  have hcomp_nb : ¬ Function.Bijective (h ∘ g ∘ f) := by
    intro hb
    have h01 : (h ∘ g ∘ f) z0 = (h ∘ g ∘ f) z01 := by funext i; fin_cases i <;> rfl
    have h1 := congrFun (hb.1 h01) 1; simp [z0, z01] at h1
  obtain ⟨hφ2, hγ2, hρ2, hφγ4, hγρ4, hφρ2⟩ := threeStep_relations f g h
  have hord_φγ : orderOf (phi3 f 2 2 * gamma3 2 g 2) = 4 := by
    have hsq_ne : (phi3 f 2 2 * gamma3 2 g 2) ^ 2 ≠ 1 := by
      intro heq
      have hpt := congrArg (fun σ : Equiv.Perm _ ↦ σ (x1, 0, 0, 0)) heq
      have hz0 := congrFun (congrArg (fun p ↦ p.2.2.1) hpt) 0
      simp [pow_two, Equiv.Perm.mul_apply, f, g, x1] at hz0
    have hdvd := orderOf_dvd_of_pow_eq_one hφγ4
    have hpos : 0 < orderOf (phi3 f 2 2 * gamma3 2 g 2) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, hφγ4⟩)
    have hne1 : orderOf (phi3 f 2 2 * gamma3 2 g 2) ≠ 1 := by
      intro h1; rw [orderOf_eq_one_iff] at h1; exact hsq_ne (by rw [h1, one_pow])
    have hne2 : orderOf (phi3 f 2 2 * gamma3 2 g 2) ≠ 2 := by
      intro h2
      have hpow := pow_orderOf_eq_one (phi3 f 2 2 * gamma3 2 g 2)
      rw [h2] at hpow
      exact hsq_ne hpow
    have hle := Nat.le_of_dvd (by omega) hdvd
    interval_cases ho : orderOf (phi3 f 2 2 * gamma3 2 g 2)
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · exfalso; omega
    · rfl
  have hord_γρ : orderOf (gamma3 2 g 2 * rho3 2 2 h) = 4 := by
    have hsq_ne : (gamma3 2 g 2 * rho3 2 2 h) ^ 2 ≠ 1 := by
      intro heq
      have hpt := congrArg (fun σ : Equiv.Perm _ ↦ σ (0, 0, 0, 0)) heq
      have ht0 := congrFun (congrArg (fun p ↦ p.2.2.2) hpt) 0
      have hlhs : (((gamma3 2 g 2 * rho3 2 2 h) ^ 2) (0, 0, 0, 0)).2.2.2 0 = true := by
        rw [pow_two]; rfl
      have hrhs : ((1 : Equiv.Perm (BitString 2 × BitString 2 × BitString 2 × BitString 2))
          (0, 0, 0, 0)).2.2.2 0 = false := rfl
      rw [hlhs, hrhs] at ht0
      cases ht0
    have hdvd := orderOf_dvd_of_pow_eq_one hγρ4
    have hpos : 0 < orderOf (gamma3 2 g 2 * rho3 2 2 h) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, hγρ4⟩)
    have hne1 : orderOf (gamma3 2 g 2 * rho3 2 2 h) ≠ 1 := by
      intro h1; rw [orderOf_eq_one_iff] at h1; exact hsq_ne (by rw [h1, one_pow])
    have hne2 : orderOf (gamma3 2 g 2 * rho3 2 2 h) ≠ 2 := by
      intro h2
      have hpow := pow_orderOf_eq_one (gamma3 2 g 2 * rho3 2 2 h)
      rw [h2] at hpow
      exact hsq_ne hpow
    have hle := Nat.le_of_dvd (by omega) hdvd
    interval_cases ho : orderOf (gamma3 2 g 2 * rho3 2 2 h)
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · exfalso; omega
    · rfl
  have hord_φρ : orderOf (phi3 f 2 2 * rho3 2 2 h) = 2 := by
    have hne1 : phi3 f 2 2 * rho3 2 2 h ≠ 1 := by
      intro heq
      have hpt := congrArg (fun σ : Equiv.Perm _ ↦ σ (x1, 0, 0, 0)) heq
      have hy0 := congrFun (congrArg (fun p ↦ p.2.1) hpt) 0
      simp [Equiv.Perm.mul_apply, f, h, x1] at hy0
    have hdvd := orderOf_dvd_of_pow_eq_one hφρ2
    have hpos : 0 < orderOf (phi3 f 2 2 * rho3 2 2 h) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, hφρ2⟩)
    have hle := Nat.le_of_dvd (by omega) hdvd
    have ho1 : orderOf (phi3 f 2 2 * rho3 2 2 h) ≠ 1 := by
      rwa [ne_eq, orderOf_eq_one_iff]
    omega
  -- Prove `|threeStepGroup f g h| = 128` via injectivity of the 128-element parametrization
  have hcard128 : Nat.card (threeStepGroup f g h) = 128 := by
    let φ' : threeStepGroup f g h := ⟨phi3 f 2 2, Subgroup.subset_closure (by simp)⟩
    let γ' : threeStepGroup f g h := ⟨gamma3 2 g 2, Subgroup.subset_closure (by simp)⟩
    let ρ' : threeStepGroup f g h := ⟨rho3 2 2 h, Subgroup.subset_closure (by simp)⟩
    let e₀' : threeStepGroup f g h := ρ'
    let e₁' : threeStepGroup f g h := γ' * ρ' * γ'
    let e₂' : threeStepGroup f g h := φ' * γ' * ρ' * γ' * φ'
    let e₃' : threeStepGroup f g h := γ' * φ' * γ' * ρ' * γ' * φ' * γ'
    let dHom' : DihedralGroup 4 →* threeStepGroup f g h :=
      TauCeti.dihedralHom (s := φ') (t := γ') (Subtype.ext hφ2) (Subtype.ext hγ2)
        (Subtype.ext (by simpa [φ', γ'] using hφγ4))
    let param' : (Bool × Bool × Bool × Bool) × DihedralGroup 4 → threeStepGroup f g h :=
      fun ⟨⟨b₀, b₁, b₂, b₃⟩, d⟩ ↦
        (if b₀ then e₀' else 1) * (if b₁ then e₁' else 1) *
          (if b₂ then e₂' else 1) * (if b₃ then e₃' else 1) * dHom' d
    have hproj : ∀ b₀ b₁ b₂ b₃ d (x y z t : BitString 2),
        let p := (param' ((b₀, b₁, b₂, b₃), d)).1 (x, y, z, t)
        let q := (dHom' d).1 (x, y, z, t)
        p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 ∧
          p.2.2.2 = q.2.2.2 +
            (if b₀ then h q.2.2.1 else 0) +
            (if b₁ then h (q.2.2.1 + g q.2.1) else 0) +
            (if b₂ then h (q.2.2.1 + g (q.2.1 + f q.1)) else 0) +
            (if b₃ then h (q.2.2.1 + g q.2.1 + g (q.2.1 + f q.1)) else 0) := by
      intro b₀ b₁ b₂ b₃ d x y z t
      have he0 : ∀ a b c w : BitString 2, e₀'.1 (a, b, c, w) = (a, b, c, w + h c) := by
        intro a b c w; rfl
      have he1 : ∀ a b c w : BitString 2, e₁'.1 (a, b, c, w) = (a, b, c, w + h (c + g b)) := by
        intro a b c w
        simp [e₁', γ', ρ', Equiv.Perm.mul_apply, BitString.add_cancel_right]
      have he2 : ∀ a b c w : BitString 2,
          e₂'.1 (a, b, c, w) = (a, b, c, w + h (c + g (b + f a))) := by
        intro a b c w
        simp [e₂', φ', γ', ρ', Equiv.Perm.mul_apply, BitString.add_cancel_right]
      have he3 : ∀ a b c w : BitString 2,
          e₃'.1 (a, b, c, w) = (a, b, c, w + h (c + g b + g (b + f a))) := by
        intro a b c w
        simp only [e₃', φ', γ', ρ', Subgroup.coe_mul, Equiv.Perm.mul_apply, phi3_apply,
          gamma3_apply, rho3_apply, BitString.add_cancel_right]
      have hite : ∀ (bb : Bool) (σ : threeStepGroup f g h)
          (u : BitString 2 → BitString 2 → BitString 2 → BitString 2),
          (∀ a b c w : BitString 2, σ.1 (a, b, c, w) = (a, b, c, w + u a b c)) →
          ∀ a b c w : BitString 2, (if bb then σ else 1).1 (a, b, c, w) =
            (a, b, c, w + if bb then u a b c else 0) := by
        intro bb σ u hσ a b c w
        cases bb
        · simp
        · simpa using hσ a b c w
      change let p := ((if b₀ then e₀' else 1) * (if b₁ then e₁' else 1) *
          (if b₂ then e₂' else 1) * (if b₃ then e₃' else 1) * dHom' d).1 (x, y, z, t)
        let q := (dHom' d).1 (x, y, z, t)
        p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 ∧
          p.2.2.2 = q.2.2.2 +
            (if b₀ then h q.2.2.1 else 0) +
            (if b₁ then h (q.2.2.1 + g q.2.1) else 0) +
            (if b₂ then h (q.2.2.1 + g (q.2.1 + f q.1)) else 0) +
            (if b₃ then h (q.2.2.1 + g q.2.1 + g (q.2.1 + f q.1)) else 0)
      set q := (dHom' d).1 (x, y, z, t)
      have hmul : ((if b₀ then e₀' else 1) * (if b₁ then e₁' else 1) *
          (if b₂ then e₂' else 1) * (if b₃ then e₃' else 1) * dHom' d).1 (x, y, z, t) =
          (q.1, q.2.1, q.2.2.1,
            q.2.2.2 +
              (if b₃ then h (q.2.2.1 + g q.2.1 + g (q.2.1 + f q.1)) else 0) +
              (if b₂ then h (q.2.2.1 + g (q.2.1 + f q.1)) else 0) +
              (if b₁ then h (q.2.2.1 + g q.2.1) else 0) +
              (if b₀ then h q.2.2.1 else 0)) := by
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [hite b₃ e₃' (fun a b c ↦ h (c + g b + g (b + f a))) he3 q.1 q.2.1 q.2.2.1 q.2.2.2,
          hite b₂ e₂' (fun a b c ↦ h (c + g (b + f a))) he2,
          hite b₁ e₁' (fun a b c ↦ h (c + g b)) he1,
          hite b₀ e₀' (fun _ _ c ↦ h c) he0]
      rw [hmul]
      refine ⟨rfl, rfl, rfl, ?_⟩
      ac_rfl
    have hd_inj : ∀ d₁ d₂ : DihedralGroup 4,
        (∀ x y z t : BitString 2,
          let q₁ := (dHom' d₁).1 (x, y, z, t)
          let q₂ := (dHom' d₂).1 (x, y, z, t)
          q₁.1 = q₂.1 ∧ q₁.2.1 = q₂.2.1 ∧ q₁.2.2.1 = q₂.2.2.1) → d₁ = d₂ := by
      intro d₁ d₂ hq
      have hact : ∀ d : DihedralGroup 4, ∀ x y z t : BitString 2,
          ((dHom' d).1 (x, y, z, t)).2.2.2 = t := by
        have hstep : ∀ d : DihedralGroup 4, dHom' d ∈ Subgroup.closure {φ', γ'} := by
          intro d
          have hmem : dHom' d ∈ dHom'.range := ⟨d, rfl⟩
          rw [TauCeti.range_dihedralHom] at hmem
          exact hmem
        have hact_mem : ∀ σ ∈ Subgroup.closure ({φ', γ'} : Set (threeStepGroup f g h)),
            ∀ x y z t : BitString 2, (σ.1 (x, y, z, t)).2.2.2 = t := by
          intro σ hσ
          induction hσ using Subgroup.closure_induction with
          | mem u hu =>
            intro x y z t
            rcases hu with rfl | rfl <;> rfl
          | one => intro x y z t; rfl
          | mul u v hu hv ihu ihv =>
            intro x y z t
            simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
            rw [ihu, ihv]
          | inv u hu ihu =>
            intro x y z t
            have hinv : (u⁻¹.1 (x, y, z, t)).2.2.2 = (u.1 (u⁻¹.1 (x, y, z, t))).2.2.2 :=
              (ihu _ _ _ _).symm
            rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel] at hinv
            exact hinv
        intro d x y z t
        exact hact_mem _ (hstep d) x y z t
      have hd_eq : dHom' d₁ = dHom' d₂ := by
        apply Subtype.ext
        ext1 ⟨x, y, z, t⟩
        exact Prod.ext (hq x y z t).1 (Prod.ext (hq x y z t).2.1
          (Prod.ext (hq x y z t).2.2 (by rw [hact d₁, hact d₂])))
      have hφ_ne : φ' ≠ 1 := by
        intro h1
        have hpt := congrArg (fun σ : threeStepGroup f g h ↦ σ.1 (x1, 0, 0, 0)) h1
        have hy0 := congrFun (congrArg (fun p ↦ p.2.1) hpt) 0
        simp [φ', f, x1] at hy0
      have hγ_ne : γ' ≠ 1 := by
        intro h1
        have hpt := congrArg (fun σ : threeStepGroup f g h ↦ σ.1 (0, 0, 0, 0)) h1
        have hz1 := congrFun (congrArg (fun p ↦ p.2.2.1) hpt) 1
        simp [γ', g] at hz1
      have hord' : orderOf (φ' * γ') = 4 := by
        rw [← orderOf_injective (threeStepGroup f g h).subtype Subtype.val_injective]
        exact hord_φγ
      exact TauCeti.dihedralHom_injective (s := φ') (t := γ') (Subtype.ext hφ2) (Subtype.ext hγ2)
        hφ_ne hγ_ne hord' hd_eq
    have hparam_inj : Function.Injective param' := by
      rintro ⟨⟨a₀, a₁, a₂, a₃⟩, d₁⟩ ⟨⟨b₀, b₁, b₂, b₃⟩, d₂⟩ heq
      have hq : ∀ x y z t : BitString 2,
          let q₁ := (dHom' d₁).1 (x, y, z, t)
          let q₂ := (dHom' d₂).1 (x, y, z, t)
          q₁.1 = q₂.1 ∧ q₁.2.1 = q₂.2.1 ∧ q₁.2.2.1 = q₂.2.2.1 := by
        intro x y z t
        have h1 := hproj a₀ a₁ a₂ a₃ d₁ x y z t
        have h2 := hproj b₀ b₁ b₂ b₃ d₂ x y z t
        have hpt : (param' ((a₀, a₁, a₂, a₃), d₁)).1 (x, y, z, t) =
            (param' ((b₀, b₁, b₂, b₃), d₂)).1 (x, y, z, t) :=
          congrArg (fun σ : threeStepGroup f g h ↦ σ.1 (x, y, z, t)) heq
        rw [hpt] at h1
        exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.1.symm.trans h2.2.2.1⟩
      have hd : d₁ = d₂ := hd_inj d₁ d₂ hq
      subst hd
      have hbits : ∀ z : BitString 2,
          (if a₀ then h z else 0) + (if a₁ then h (z + g 0) else 0) +
            (if a₂ then h (z + g (0 + f x1)) else 0) +
            (if a₃ then h (z + g 0 + g (0 + f x1)) else 0) =
          (if b₀ then h z else 0) + (if b₁ then h (z + g 0) else 0) +
            (if b₂ then h (z + g (0 + f x1)) else 0) +
            (if b₃ then h (z + g 0 + g (0 + f x1)) else 0) := by
        intro z
        obtain ⟨⟨x', y', z', t'⟩, hinv⟩ := (dHom' d₁).1.surjective (x1, 0, z, 0)
        have h1 := (hproj a₀ a₁ a₂ a₃ d₁ x' y' z' t').2.2.2
        have h2 := (hproj b₀ b₁ b₂ b₃ d₁ x' y' z' t').2.2.2
        have hpt : (param' ((a₀, a₁, a₂, a₃), d₁)).1 (x', y', z', t') =
            (param' ((b₀, b₁, b₂, b₃), d₁)).1 (x', y', z', t') :=
          congrArg (fun σ : threeStepGroup f g h ↦ σ.1 (x', y', z', t')) heq
        rw [hpt] at h1
        have h12 := h1.symm.trans h2
        rw [hinv] at h12
        simpa only [zero_add] using h12
      have hg0 : g 0 = z01 := by funext i; fin_cases i <;> rfl
      have hgfx : g (0 + f x1) = x1 := by funext i; fin_cases i <;> rfl
      have hgsum : g 0 + g (0 + f x1) = z11 := by funext i; fin_cases i <;> rfl
      have hh0 : h z0 = x1 := by funext i; fin_cases i <;> rfl
      have hh1 : h z01 = 0 := by funext i; fin_cases i <;> rfl
      have hh2 : h x1 = 0 := by funext i; fin_cases i <;> rfl
      have hh3 : h z11 = 0 := by funext i; fin_cases i <;> rfl
      have hbits' : ∀ z : BitString 2,
          (if a₀ then h z else 0) + (if a₁ then h (z + z01) else 0) +
            (if a₂ then h (z + x1) else 0) + (if a₃ then h (z + z11) else 0) =
          (if b₀ then h z else 0) + (if b₁ then h (z + z01) else 0) +
            (if b₂ then h (z + x1) else 0) + (if b₃ then h (z + z11) else 0) := by
        intro z
        have hz := hbits z
        rw [add_assoc z (g 0) (g (0 + f x1)), hgsum, hg0, hgfx] at hz
        exact hz
      have hite_x1 : ∀ c₁ c₂ : Bool,
          (if c₁ then x1 else 0) = (if c₂ then x1 else 0) → c₁ = c₂ := by
        intro c₁ c₂ hc
        have h0 := congrFun hc 0
        cases c₁ <;> cases c₂ <;> simp [x1] at h0 ⊢
      have ha0 : a₀ = b₀ := by
        have h0 := hbits' z0
        have s1 : z0 + z01 = z01 := by funext i; fin_cases i <;> rfl
        have s2 : z0 + x1 = x1 := by funext i; fin_cases i <;> rfl
        have s3 : z0 + z11 = z11 := by funext i; fin_cases i <;> rfl
        simp only [s1, s2, s3, hh0, hh1, hh2, hh3, ite_self, add_zero] at h0
        exact hite_x1 a₀ b₀ h0
      have ha1 : a₁ = b₁ := by
        have h1 := hbits' z01
        have s1 : z01 + z01 = z0 := by funext i; fin_cases i <;> rfl
        have s2 : z01 + x1 = z11 := by funext i; fin_cases i <;> rfl
        have s3 : z01 + z11 = x1 := by funext i; fin_cases i <;> rfl
        simp only [s1, s2, s3, hh0, hh1, hh2, hh3, ite_self, zero_add, add_zero] at h1
        exact hite_x1 a₁ b₁ h1
      have ha2 : a₂ = b₂ := by
        have h2 := hbits' x1
        have s1 : x1 + z01 = z11 := by funext i; fin_cases i <;> rfl
        have s2 : x1 + x1 = z0 := by funext i; fin_cases i <;> rfl
        have s3 : x1 + z11 = z01 := by funext i; fin_cases i <;> rfl
        simp only [s1, s2, s3, hh0, hh1, hh2, hh3, ite_self, zero_add, add_zero] at h2
        exact hite_x1 a₂ b₂ h2
      have ha3 : a₃ = b₃ := by
        have h3 := hbits' z11
        have s1 : z11 + z01 = x1 := by funext i; fin_cases i <;> rfl
        have s2 : z11 + x1 = z01 := by funext i; fin_cases i <;> rfl
        have s3 : z11 + z11 = z0 := by funext i; fin_cases i <;> rfl
        simp only [s1, s2, s3, hh0, hh1, hh2, hh3, ite_self, zero_add, add_zero] at h3
        exact hite_x1 a₃ b₃ h3
      subst ha0; subst ha1; subst ha2; subst ha3; rfl
    have hge : 128 ≤ Nat.card (threeStepGroup f g h) := by
      have hcard : Nat.card ((Bool × Bool × Bool × Bool) × DihedralGroup 4) = 128 := by
        rw [Nat.card_eq_fintype_card]; simp [DihedralGroup.card]
      exact hcard ▸ Nat.card_le_card_of_injective param' hparam_inj
    exact le_antisymm (natCard_threeStepGroup_le_128 f g h) hge
  exact ⟨f, g, h, hf_nb, hg_nb, hh_nb, hcomp_nb, hord_φγ, hord_γρ, hord_φρ, hcard128,
    refute_threeStep_coxeterPresentation f g h⟩

end Papers.arxiv_2302_05171
