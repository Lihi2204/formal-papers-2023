module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevin George, "ALMA: Automata Learner using
   Modulo 2 Multiplicity Automata", arXiv:2301.04077, https://arxiv.org/abs/2301.04077. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.ToNA
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Semantics.LTS.Execution
public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Data.ZMod.Basic
import Cslib.Foundations.Data.OmegaSequence.Flatten
import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Semantics.LTS.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Core Definitions for ALMA (`arXiv:2301.04077`)

This module formalizes Section 2 of
Nevin George, *ALMA: Automata Learner using Modulo 2 Multiplicity Automata* (`arXiv:2301.04077`),
building directly on canonical upstream automata carriers from `Cslib` (`NA.FinAcc`, `NA.Buchi`,
`DA.FinAcc`, `DA.Buchi`, `ωSequence`, `ωLanguage`) and `CslibFrontier` (`Weighted.Rep`).

## Main definitions

* `FinAcc.IsFinalRun`, `FinAcc.IsAcceptingRun`, `IsUFA`: finite runs and unambiguous finite
  automata (Section 2.1, `main.tex:64-66`).
* `Buchi.IsFinalRun`, `Buchi.IsAcceptingRun`, `IsUBA`, `IsSUBA`: infinite runs, unambiguous
  Büchi automata, and strongly unambiguous Büchi automata (Section 2.1, `main.tex:64-66`).
* `M2MA`, `wordMatrix`, `stateVec`, `reachableStates`, `m2maLanguage`: modulo 2 multiplicity
  automata over `GF(2) = ZMod 2` via `Cslib.Automata.Weighted.Rep` (Section 2.2, `main.tex:68-70`).
* `ultimatelyPeriodic`, `dollarWord`, `dollarLanguage`: ultimately periodic words `u v^ω` and
  the finite representation `L_$ = {u $ v | u v^ω ∈ L}` (Section 2.3, `main.tex:104-106`).

## Main results

* `finAcc_mem_language_iff_exists_isAcceptingRun`, `buchi_mem_language_iff_exists_isAcceptingRun`:
  equivalence between run-based acceptance and upstream `Acceptor`/`ωAcceptor` acceptance.
* `IsSUBA.isUBA`, `da_finAcc_isUFA`, `da_buchi_isUBA`: inclusion hierarchy among deterministic,
  strongly unambiguous, and unambiguous automata.
* `series_eq_stateVec_dotProduct`, `series_append_eq_stateVec_dotProduct_tail`: matrix-product
  semantics `f_A(w) = v_Iᵀ μ(w) v_F` of multiplicity automata.
* `dollarWord_injective`, `mem_dollarLanguage_dollarWord_iff`: exact encoding of `L_$`.
-/

public section

namespace Papers.arxiv_2301_04077

open Cslib Cslib.Automata Filter

/-! ### Section 2.1: Finite and Büchi Automata -/

section Automata

variable {Q Sym : Type*}

/-- A finite run `ss` on an NFA `A` for a finite word `w` is *final* if it is a valid
execution ending in a final state (`main.tex:64`). -/
def FinAcc.IsFinalRun (A : NA.FinAcc Q Sym) (w : List Sym) (ss : List Q) : Prop :=
  ∃ q₀ qf, qf ∈ A.accept ∧ A.Execution q₀ w qf ss

/-- A finite run `ss` on an NFA `A` for a finite word `w` is *accepting* if it begins at an
initial state and ends in a final state (`main.tex:64`). -/
def FinAcc.IsAcceptingRun (A : NA.FinAcc Q Sym) (w : List Sym) (ss : List Q) : Prop :=
  ∃ q₀ ∈ A.start, ∃ qf ∈ A.accept, A.Execution q₀ w qf ss

/-- Semantic characterization of `FinAcc.IsAcceptingRun`. -/
theorem FinAcc.isAcceptingRun_iff (A : NA.FinAcc Q Sym) (w : List Sym) (ss : List Q) :
    FinAcc.IsAcceptingRun A w ss ↔ ∃ q₀ ∈ A.start, ∃ qf ∈ A.accept, A.Execution q₀ w qf ss := by
  rfl

/-- Every accepting finite run is a final finite run. -/
theorem FinAcc.IsAcceptingRun.isFinalRun {A : NA.FinAcc Q Sym} {w : List Sym} {ss : List Q}
    (h : FinAcc.IsAcceptingRun A w ss) : FinAcc.IsFinalRun A w ss := by
  obtain ⟨q₀, _, qf, hqf, hex⟩ := h
  exact ⟨q₀, qf, hqf, hex⟩

/-- An NFA accepts a finite word `w` iff there exists an accepting run for `w` (`main.tex:64`). -/
theorem finAcc_mem_language_iff_exists_isAcceptingRun (A : NA.FinAcc Q Sym) (w : List Sym) :
    w ∈ Acceptor.language A ↔ ∃ ss, FinAcc.IsAcceptingRun A w ss := by
  constructor
  · intro h
    obtain ⟨q₀, hq₀, qf, hqf, hmtr⟩ := h
    obtain ⟨ss, hex⟩ := LTS.Execution.of_mTr hmtr
    exact ⟨ss, q₀, hq₀, qf, hqf, hex⟩
  · rintro ⟨ss, q₀, hq₀, qf, hqf, hex⟩
    exact ⟨q₀, hq₀, qf, hqf, hex.to_mTr⟩

/-- An NFA is an *unambiguous finite automaton* (UFA) if every finite word has at most one
accepting run (`main.tex:66`). -/
def IsUFA (A : NA.FinAcc Q Sym) : Prop :=
  ∀ w ss₁ ss₂, FinAcc.IsAcceptingRun A w ss₁ → FinAcc.IsAcceptingRun A w ss₂ → ss₁ = ss₂

/-- Semantic characterization of `IsUFA`. -/
theorem isUFA_iff (A : NA.FinAcc Q Sym) :
    IsUFA A ↔
      ∀ w ss₁ ss₂, FinAcc.IsAcceptingRun A w ss₁ → FinAcc.IsAcceptingRun A w ss₂ → ss₁ = ss₂ := by
  rfl

/-- An infinite run `ss` on an NBA `A` for an infinite word `w` is *final* if it is an
`OmegaExecution` passing infinitely often through `A.accept` (`main.tex:64`). -/
def Buchi.IsFinalRun (A : NA.Buchi Q Sym) (w : ωSequence Sym) (ss : ωSequence Q) : Prop :=
  A.OmegaExecution ss w ∧ ∃ᶠ k in atTop, ss k ∈ A.accept

/-- Semantic characterization of `Buchi.IsFinalRun`. -/
theorem Buchi.isFinalRun_iff (A : NA.Buchi Q Sym) (w : ωSequence Sym) (ss : ωSequence Q) :
    Buchi.IsFinalRun A w ss ↔ A.OmegaExecution ss w ∧ ∃ᶠ k in atTop, ss k ∈ A.accept := by
  rfl

/-- An infinite run `ss` on an NBA `A` for an infinite word `w` is *accepting* if it is a
final run beginning at an initial state (`main.tex:64`). -/
def Buchi.IsAcceptingRun (A : NA.Buchi Q Sym) (w : ωSequence Sym) (ss : ωSequence Q) : Prop :=
  A.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ A.accept

/-- Semantic characterization of `Buchi.IsAcceptingRun`. -/
theorem Buchi.isAcceptingRun_iff (A : NA.Buchi Q Sym) (w : ωSequence Sym) (ss : ωSequence Q) :
    Buchi.IsAcceptingRun A w ss ↔ A.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ A.accept := by
  rfl

/-- Every accepting infinite run is a final infinite run. -/
theorem Buchi.IsAcceptingRun.isFinalRun {A : NA.Buchi Q Sym} {w : ωSequence Sym}
    {ss : ωSequence Q} (h : Buchi.IsAcceptingRun A w ss) : Buchi.IsFinalRun A w ss :=
  ⟨h.1.trans, h.2⟩

/-- An NBA accepts an infinite word `w` iff there exists an accepting run for `w`
(`main.tex:64`). -/
theorem buchi_mem_language_iff_exists_isAcceptingRun (A : NA.Buchi Q Sym) (w : ωSequence Sym) :
    w ∈ ωAcceptor.language A ↔ ∃ ss, Buchi.IsAcceptingRun A w ss := by
  rfl

/-- An NBA is an *unambiguous Büchi automaton* (UBA) if every infinite word has at most one
accepting run (`main.tex:66`). -/
def IsUBA (A : NA.Buchi Q Sym) : Prop :=
  ∀ w ss₁ ss₂, Buchi.IsAcceptingRun A w ss₁ → Buchi.IsAcceptingRun A w ss₂ → ss₁ = ss₂

/-- Semantic characterization of `IsUBA`. -/
theorem isUBA_iff (A : NA.Buchi Q Sym) :
    IsUBA A ↔
      ∀ w ss₁ ss₂, Buchi.IsAcceptingRun A w ss₁ → Buchi.IsAcceptingRun A w ss₂ → ss₁ = ss₂ := by
  rfl

/-- An NBA is a *strongly unambiguous Büchi automaton* (SUBA) if every infinite word has at
most one final run (`main.tex:66`). -/
def IsSUBA (A : NA.Buchi Q Sym) : Prop :=
  ∀ w ss₁ ss₂, Buchi.IsFinalRun A w ss₁ → Buchi.IsFinalRun A w ss₂ → ss₁ = ss₂

/-- Semantic characterization of `IsSUBA`. -/
theorem isSUBA_iff (A : NA.Buchi Q Sym) :
    IsSUBA A ↔
      ∀ w ss₁ ss₂, Buchi.IsFinalRun A w ss₁ → Buchi.IsFinalRun A w ss₂ → ss₁ = ss₂ := by
  rfl

/-- Every SUBA is a UBA (`main.tex:66`). -/
theorem IsSUBA.isUBA {A : NA.Buchi Q Sym} (h : IsSUBA A) : IsUBA A :=
  fun w ss₁ ss₂ h₁ h₂ => h w ss₁ ss₂ h₁.isFinalRun h₂.isFinalRun

/-- Deterministic transitions uniquely determine finite executions from a fixed start state. -/
theorem execution_unique_of_deterministic {lts : LTS Q Sym} [lts.Deterministic]
    {q₀ q₁ q₂ : Q} {w : List Sym} {ss₁ ss₂ : List Q}
    (h₁ : lts.Execution q₀ w q₁ ss₁) (h₂ : lts.Execution q₀ w q₂ ss₂) : ss₁ = ss₂ := by
  induction w generalizing q₀ ss₁ ss₂ with
  | nil =>
    cases h₁
    cases h₂
    rfl
  | cons a w ih =>
    cases h₁ with
    | stepL htr₁ hex₁ =>
      cases h₂ with
      | stepL htr₂ hex₂ =>
        have hmid := LTS.Deterministic.eq_of_tr htr₁ htr₂
        subst hmid
        congr 1
        exact ih hex₁ hex₂

/-- A deterministic NFA with at most one initial state is a UFA (`main.tex:66`). -/
theorem isUFA_of_deterministic {A : NA.FinAcc Q Sym} (hdet : A.Deterministic)
    (hstart : A.start.Subsingleton) : IsUFA A := by
  intro w ss₁ ss₂ ⟨q₁, hq₁, _, _, hex₁⟩ ⟨q₂, hq₂, _, _, hex₂⟩
  have hq : q₁ = q₂ := hstart hq₁ hq₂
  subst hq
  exact execution_unique_of_deterministic (lts := A.toLTS) hex₁ hex₂

/-- Every DFA (`DA.FinAcc`) viewed as an NFA via `toNAFinAcc` is a UFA (`main.tex:66`). -/
theorem da_finAcc_isUFA (D : DA.FinAcc Q Sym) : IsUFA D.toNAFinAcc := by
  have hdet : D.toNAFinAcc.Deterministic := ⟨fun _ _ _ _ h₁ h₂ => h₁.symm.trans h₂⟩
  exact isUFA_of_deterministic hdet Set.subsingleton_singleton

/-- Every DBA (`DA.Buchi`) viewed as an NBA via `toNABuchi` is a UBA (`main.tex:66`). -/
theorem da_buchi_isUBA (D : DA.Buchi Q Sym) : IsUBA D.toNABuchi := by
  intro w ss₁ ss₂ h₁ h₂
  have hs₁ : D.run w = ss₁ := (DA.toNA_run (a := D.toDA)).mp h₁.1
  have hs₂ : D.run w = ss₂ := (DA.toNA_run (a := D.toDA)).mp h₂.1
  exact hs₁.symm.trans hs₂

end Automata

/-! ### Section 2.2: Multiplicity Automata and Modulo 2 Multiplicity Automata -/

section MultiplicityAutomata

/-- A *multiplicity automaton* of dimension `d` over a field/ring `K` with alphabet `Sym` is
represented directly by `Cslib.Automata.Weighted.Rep K Sym (Fin d)` (`main.tex:69`). -/
abbrev MultiplicityAutomaton (K Sym : Type*) (d : ℕ) :=
  Cslib.Automata.Weighted.Rep K Sym (Fin d)

/-- A *modulo 2 multiplicity automaton* (M2MA) of dimension `d` over alphabet `Sym` is a
multiplicity automaton over `GF(2) = ZMod 2` (`main.tex:69`). -/
abbrev M2MA (Sym : Type*) (d : ℕ) :=
  MultiplicityAutomaton (ZMod 2) Sym d

open Matrix

variable {K Sym Q : Type*}

/-- Every element of `GF(2) = ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx : x.val < 2 := x.val_lt
  match h : x.val with
  | 0 =>
    have h0 : (0 : ZMod 2).val = 0 := rfl
    exact Or.inl (ZMod.val_injective 2 (h.trans h0.symm))
  | 1 =>
    have h1 : (1 : ZMod 2).val = 1 := rfl
    exact Or.inr (ZMod.val_injective 2 (h.trans h1.symm))
  | _ + 2 => omega

/-- The transition matrix product `μ(w) = μ_{σ₁} μ_{σ₂} ... μ_{σₙ}` associated with a word `w`
(`main.tex:69`). -/
def wordMatrix [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) : List Sym → Matrix Q Q K
  | [] => 1
  | a :: w => A.mu a * wordMatrix A w

@[simp]
theorem wordMatrix_nil [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) : wordMatrix A [] = 1 := by
  rfl

@[simp]
theorem wordMatrix_cons [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (a : Sym) (w : List Sym) :
    wordMatrix A (a :: w) = A.mu a * wordMatrix A w := by
  rfl

/-- `wordMatrix` is a monoid homomorphism from `(List Sym, ++)` to `(Matrix Q Q K, *)`. -/
theorem wordMatrix_append [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (u v : List Sym) :
    wordMatrix A (u ++ v) = wordMatrix A u * wordMatrix A v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Matrix.mul_assoc]

/-- `wordMatrix` of a single-letter word `[a]` is `A.mu a`. -/
theorem wordMatrix_singleton [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (a : Sym) :
    wordMatrix A [a] = A.mu a := by
  simp

/-- The row state vector `v_Iᵀ μ(w)` reached after reading `w` (`main.tex:69`). -/
def stateVec [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (w : List Sym) : Q → K :=
  A.lam ᵥ* wordMatrix A w

/-- Semantic formula relating `stateVec A w` to `A.lam ᵥ* wordMatrix A w`. -/
theorem stateVec_eq_vecMul_wordMatrix [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (w : List Sym) :
    stateVec A w = A.lam ᵥ* wordMatrix A w := by
  rfl

@[simp]
theorem stateVec_nil [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) : stateVec A [] = A.lam := by
  simp [stateVec]

/-- Reading `u ++ v` multiplies the state vector after `u` on the right by `μ(v)`. -/
theorem stateVec_append [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (u v : List Sym) :
    stateVec A (u ++ v) = stateVec A u ᵥ* wordMatrix A v := by
  simp [stateVec, wordMatrix_append, Matrix.vecMul_vecMul]

/-- Reading one additional letter `a` multiplies the current state vector by `μ_a`. -/
theorem stateVec_append_singleton [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (w : List Sym) (a : Sym) :
    stateVec A (w ++ [a]) = stateVec A w ᵥ* A.mu a := by
  rw [stateVec_append, wordMatrix_singleton]

/-- The set of reachable state vectors `{v_Iᵀ μ(w) | w ∈ Σ*}` (`main.tex:69`). -/
def reachableStates [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) : Set (Q → K) :=
  Set.range (stateVec A)

/-- Membership characterization for `reachableStates`. -/
theorem mem_reachableStates_iff [Semiring K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (v : Q → K) :
    v ∈ reachableStates A ↔ ∃ w, stateVec A w = v := by
  rfl

/-- `A.tail w` equals the column vector `μ(w) v_F`. -/
theorem tail_eq_wordMatrix_mulVec [CommRing K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (w : List Sym) :
    A.tail w = wordMatrix A w *ᵥ A.gam := by
  induction w with
  | nil => simp [Cslib.Automata.Weighted.Rep.tail]
  | cons a w ih =>
    simp [Cslib.Automata.Weighted.Rep.tail, ih, Matrix.mulVec_mulVec]

/-- The series value `A.series w` equals `v_Iᵀ μ(w) v_F = stateVec A w ⬝ᵥ v_F`
(`main.tex:69`). -/
theorem series_eq_stateVec_dotProduct [CommRing K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (w : List Sym) :
    A.series w = stateVec A w ⬝ᵥ A.gam := by
  rw [Cslib.Automata.Weighted.Rep.series, tail_eq_wordMatrix_mulVec, stateVec,
    Matrix.dotProduct_mulVec]

/-- Factorization of the Hankel entry `f_A(u v) = (v_Iᵀ μ(u)) · (μ(v) v_F)`. -/
theorem series_append_eq_stateVec_dotProduct_tail [CommRing K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (u v : List Sym) :
    A.series (u ++ v) = stateVec A u ⬝ᵥ A.tail v := by
  rw [series_eq_stateVec_dotProduct, stateVec_append, tail_eq_wordMatrix_mulVec,
    Matrix.dotProduct_mulVec]

/-- One-letter Hankel entry factorization `f_A(u a v) = (stateVec A u ᵥ* μ_a) · tail v`. -/
theorem series_append_cons [CommRing K] [Fintype Q] [DecidableEq Q]
    (A : Cslib.Automata.Weighted.Rep K Sym Q) (u : List Sym) (a : Sym) (v : List Sym) :
    A.series (u ++ a :: v) = (stateVec A u ᵥ* A.mu a) ⬝ᵥ A.tail v := by
  have h : u ++ a :: v = (u ++ [a]) ++ v := by simp
  rw [h, series_append_eq_stateVec_dotProduct_tail, stateVec_append_singleton]

/-- The language accepted by a modulo 2 multiplicity automaton: `w` is accepted iff
`f_A(w) = 1` in `GF(2)` (`main.tex:69`). -/
def m2maLanguage [Fintype Q] (A : Cslib.Automata.Weighted.Rep (ZMod 2) Sym Q) : Language Sym :=
  { w | A.series w = 1 }

/-- Membership characterization for `m2maLanguage`. -/
theorem mem_m2maLanguage_iff [Fintype Q] (A : Cslib.Automata.Weighted.Rep (ZMod 2) Sym Q)
    (w : List Sym) : w ∈ m2maLanguage A ↔ A.series w = 1 := by
  rfl

/-- Two M2MAs accept the same language iff they compute the same `ZMod 2`-valued series. -/
theorem m2maLanguage_eq_iff_series_eq {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (A : Cslib.Automata.Weighted.Rep (ZMod 2) Sym Q₁)
    (B : Cslib.Automata.Weighted.Rep (ZMod 2) Sym Q₂) :
    m2maLanguage A = m2maLanguage B ↔ A.series = B.series := by
  constructor
  · intro h
    funext w
    have hw : A.series w = 1 ↔ B.series w = 1 := Set.ext_iff.mp h w
    rcases zmod2_eq_zero_or_one (A.series w) with hA | hA <;>
      rcases zmod2_eq_zero_or_one (B.series w) with hB | hB <;>
      simp_all
  · intro h
    ext w
    simp [m2maLanguage, h]

end MultiplicityAutomata

/-! ### Section 2.3: Ultimately Periodic Words and the `$L_\$$` Language -/

section DollarLanguage

variable {Sym : Type*}

/-- The ultimately periodic infinite word `u v^ω` for `u, v ∈ Σ*` with `v ≠ []`
(`main.tex:106`). -/
def ultimatelyPeriodic (u v : List Sym) (hv : v ≠ []) : ωSequence Sym :=
  ⟨fun n =>
    if h : n < u.length then u[n]
    else v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv))⟩

/-- Prefix indexing of `ultimatelyPeriodic u v hv`. -/
theorem ultimatelyPeriodic_get_lt (u v : List Sym) (hv : v ≠ []) {n : ℕ} (hn : n < u.length) :
    ultimatelyPeriodic u v hv n = u[n] := by
  simp [ultimatelyPeriodic, hn]

/-- Periodic-tail indexing of `ultimatelyPeriodic u v hv`. -/
theorem ultimatelyPeriodic_get_ge (u v : List Sym) (hv : v ≠ []) {n : ℕ} (hn : u.length ≤ n) :
    ultimatelyPeriodic u v hv n =
      v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv)) := by
  have hnot : ¬ n < u.length := Nat.not_lt.mpr hn
  simp [ultimatelyPeriodic, hnot]

/-- Dropping the prefix `u` of `u v^ω` yields the purely periodic word `v^ω`. -/
theorem ultimatelyPeriodic_drop_prefix (u v : List Sym) (hv : v ≠ []) :
    (ultimatelyPeriodic u v hv).drop u.length = ultimatelyPeriodic [] v hv := by
  ext n
  simp [ultimatelyPeriodic_get_ge]

/-- Shifting a purely periodic word `v^ω` by `|v|` leaves it unchanged. -/
theorem ultimatelyPeriodic_drop_period (v : List Sym) (hv : v ≠ []) :
    (ultimatelyPeriodic [] v hv).drop v.length = ultimatelyPeriodic [] v hv := by
  ext n
  simp [ultimatelyPeriodic_get_ge]

/-- Shifting `u v^ω` by `|u| + k * |v|` always yields `v^ω`. -/
theorem ultimatelyPeriodic_drop_prefix_add_mul (u v : List Sym) (hv : v ≠ []) (k : ℕ) :
    (ultimatelyPeriodic u v hv).drop (u.length + k * v.length) = ultimatelyPeriodic [] v hv := by
  ext n
  have hge : u.length ≤ u.length + k * v.length + n := by omega
  have hsub : u.length + k * v.length + n - u.length = n + k * v.length := by omega
  simp [ωSequence.get_drop, ultimatelyPeriodic_get_ge, hge, hsub, Nat.add_mul_mod_self_right]

/-- Extracting the first `|u|` letters of `u v^ω` recovers `u`. -/
theorem ultimatelyPeriodic_extract_prefix (u v : List Sym) (hv : v ≠ []) :
    (ultimatelyPeriodic u v hv).extract 0 u.length = u := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hlt : i < u.length - 0 := by omega
    rw [ωSequence.get_extract hlt, Nat.zero_add, ultimatelyPeriodic_get_lt u v hv hi₂]

/-- Extracting the first `|v|` letters of `v^ω` recovers `v`. -/
theorem ultimatelyPeriodic_extract_period (v : List Sym) (hv : v ≠ []) :
    (ultimatelyPeriodic [] v hv).extract 0 v.length = v := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hlt : i < v.length - 0 := by omega
    rw [ωSequence.get_extract hlt, Nat.zero_add,
      ultimatelyPeriodic_get_ge [] v hv (Nat.zero_le i)]
    simp [Nat.mod_eq_of_lt hi₂]

/-- When `Sym` is inhabited, `ultimatelyPeriodic u v hv` coincides with
`u ++ω (const v).flatten`. -/
theorem ultimatelyPeriodic_eq_append_flatten [Inhabited Sym] (u v : List Sym) (hv : v ≠ []) :
    ultimatelyPeriodic u v hv = u ++ω (ωSequence.const v).flatten := by
  have hpos : ∀ k : ℕ, 0 < ((ωSequence.const v) k).length := fun _ => List.length_pos_iff.mpr hv
  have hcum : ∀ k : ℕ, (ωSequence.const v).cumLen k = k * v.length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [ωSequence.cumLen_succ, ih, Nat.succ_mul]
  ext n
  by_cases hn : n < u.length
  · rw [ultimatelyPeriodic_get_lt u v hv hn, ωSequence.get_append_left _ _ _ hn]
  · have hge : u.length ≤ n := Nat.le_of_not_lt hn
    rw [ultimatelyPeriodic_get_ge u v hv hge, ωSequence.get_append_right' hge]
    set m := n - u.length
    have hdiv : m = (ωSequence.const v).cumLen (m / v.length) + m % v.length := by
      rw [hcum, Nat.mul_comm]
      exact (Nat.div_add_mod m v.length).symm
    have hmod : m % v.length < ((ωSequence.const v) (m / v.length)).length :=
      Nat.mod_lt _ (List.length_pos_iff.mpr hv)
    conv_rhs => rw [hdiv]
    rw [ωSequence.flatten_get_add (ωSequence.const v) hmod hpos]
    rfl

/-- Encode the pair `(u, v)` as the finite word `u $ v` over `Option Sym`, where `none`
represents the delimiter `$` (`main.tex:106`). -/
def dollarWord (u v : List Sym) : List (Option Sym) :=
  u.map some ++ [none] ++ v.map some

/-- `dollarWord u v` equals `u.map some ++ none :: v.map some`. -/
theorem dollarWord_eq_append_cons (u v : List Sym) :
    dollarWord u v = u.map some ++ none :: v.map some := by
  simp [dollarWord]

@[simp]
theorem dollarWord_nil (v : List Sym) : dollarWord [] v = none :: v.map some := by
  simp [dollarWord]

@[simp]
theorem dollarWord_cons (a : Sym) (u v : List Sym) :
    dollarWord (a :: u) v = some a :: dollarWord u v := by
  simp [dollarWord]

/-- The encoding `(u, v) ↦ u $ v` is injective. -/
theorem dollarWord_injective {u₁ v₁ u₂ v₂ : List Sym}
    (h : dollarWord u₁ v₁ = dollarWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 : u₁.map some ++ (none :: v₁.map some) = u₂.map some ++ (none :: v₂.map some) := by
    simpa [dollarWord, List.append_assoc] using h
  have hlen : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hidx : (u₁.map some ++ (none :: v₁.map some))[u₁.length]? =
          (u₂.map some ++ (none :: v₂.map some))[u₁.length]? := congrArg (·[u₁.length]?) h1
      rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [hlt])] at hidx
      simp at hidx
    · have hidx : (u₁.map some ++ (none :: v₁.map some))[u₂.length]? =
          (u₂.map some ++ (none :: v₂.map some))[u₂.length]? := congrArg (·[u₂.length]?) h1
      rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_append_right (by simp)] at hidx
      simp at hidx
  have hmlen : (u₁.map some).length = (u₂.map some).length := by simp [hlen]
  have ⟨hu, hv⟩ := List.append_inj h1 hmlen
  refine ⟨List.map_injective_iff.mpr (Option.some_injective Sym) hu, ?_⟩
  exact List.map_injective_iff.mpr (Option.some_injective Sym) (List.cons.inj hv).2

/-- The `$L_\$$` language associated with an `ω`-language `L`:
`L_$ = {u $ v | v ≠ [] ∧ u v^ω ∈ L}` (`main.tex:106`). -/
def dollarLanguage (L : ωLanguage Sym) : Language (Option Sym) :=
  { w | ∃ (u v : List Sym) (hv : v ≠ []), w = dollarWord u v ∧ ultimatelyPeriodic u v hv ∈ L }

/-- Membership characterization for `dollarLanguage`. -/
theorem mem_dollarLanguage_iff (L : ωLanguage Sym) (w : List (Option Sym)) :
    w ∈ dollarLanguage L ↔
      ∃ (u v : List Sym) (hv : v ≠ []), w = dollarWord u v ∧ ultimatelyPeriodic u v hv ∈ L := by
  rfl

/-- Membership in `dollarLanguage L` on a well-formed word `u $ v`. -/
theorem mem_dollarLanguage_dollarWord_iff (L : ωLanguage Sym) (u v : List Sym) :
    dollarWord u v ∈ dollarLanguage L ↔ ∃ hv : v ≠ [], ultimatelyPeriodic u v hv ∈ L := by
  constructor
  · rintro ⟨u', v', hv', heq, hmem⟩
    obtain ⟨rfl, rfl⟩ := dollarWord_injective heq
    exact ⟨hv', hmem⟩
  · rintro ⟨hv, hmem⟩
    exact ⟨u, v, hv, rfl, hmem⟩

end DollarLanguage

attribute [nolint defsWithUnderscore]
  FinAcc.IsFinalRun FinAcc.IsAcceptingRun IsUFA
  Buchi.IsFinalRun Buchi.IsAcceptingRun IsUBA IsSUBA
  MultiplicityAutomaton M2MA wordMatrix stateVec reachableStates m2maLanguage
  ultimatelyPeriodic dollarWord dollarLanguage

end Papers.arxiv_2301_04077
