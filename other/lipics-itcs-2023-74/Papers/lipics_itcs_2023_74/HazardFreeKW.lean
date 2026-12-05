module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_74.Basic
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Hazard-Free Karchmer-Wigderson Games

This module formalizes:
* **Theorem 4**: classical and monotone Karchmer-Wigderson characterizations for both depth
  and formula leaf size (`classical_kw_depth`, `classical_kw_size`, `monotone_kw_depth`,
  `monotone_kw_size`).
* **Definition 5**: the hazard-free Karchmer-Wigderson game `KW_f^u` (`DiffersStableAt`).
* **Lemmas 29 & 30**: mutual reductions between hazard-free De Morgan formulas and protocols
  for `KW_f^u` preserving both depth and leaf count.
* **Proposition 32**: characterization of limited hazard-free formulas on `A ∪ B`.
* **Theorem 7**: `depth^u(f) = CC(KW_f^u)` and `size^u(f) = monorect(KW_f^u)`.
* **Theorem 10**: equivalence of `KW_f^u` with its restriction to prime implicants and prime
  implicates.
* **Theorem 11**: equivalence of `KW_f^u` and `KW_f^+` for monotone Boolean functions.
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits Cslib.Communication

/-! ### Theorem 4: Classical and Monotone Karchmer-Wigderson Theorems (Depth and Size) -/

public theorem leafCount_kwProtocol {n : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (onAlice : Bool) :
    (F.kwProtocol onAlice).leafCount = deMorganLeafCount F := by
  induction F generalizing onAlice with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | not => exact ih 0 (!onAlice)
    | and =>
      cases onAlice <;>
        simp [Formula.kwProtocol, deMorganLeafCount_gate_and, ih 0, ih 1]
    | or =>
      cases onAlice <;>
        simp [Formula.kwProtocol, deMorganLeafCount_gate_or, ih 0, ih 1, Nat.add_comm]

public theorem deMorganLeafCount_kwFormula {n : ℕ} (p : KWProtocol (Fin n))
    (A B : Set (BitString n)) :
    deMorganLeafCount (p.kwFormula A B) = p.leafCount := by
  induction p generalizing A B with
  | output i =>
    simp only [Protocol.kwFormula]
    split_ifs <;> rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
    simp [Protocol.kwFormula, ih₀, ih₁]
  | bob _ p₀ p₁ ih₀ ih₁ =>
    simp [Protocol.kwFormula, ih₀, ih₁]

public theorem leafCount_monotoneKWProtocol {n : ℕ} [NeZero n]
    (F : Formula Monotone.signature n) :
    F.monotoneKWProtocol.leafCount = monotoneLeafCount F := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | and => simp [Formula.monotoneKWProtocol, monotoneLeafCount_gate_and, ih 0, ih 1]
    | or => simp [Formula.monotoneKWProtocol, monotoneLeafCount_gate_or, ih 0, ih 1, Nat.add_comm]

public theorem monotoneLeafCount_monotoneKWFormula {n : ℕ} (p : KWProtocol (Fin n))
    (A B : Set (BitString n)) :
    monotoneLeafCount (p.monotoneKWFormula A B) = p.leafCount := by
  induction p generalizing A B with
  | output i =>
    simp only [Protocol.monotoneKWFormula]
    split_ifs <;> rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
    simp [Protocol.monotoneKWFormula, ih₀, ih₁]
  | bob _ p₀ p₁ ih₀ ih₁ =>
    simp [Protocol.monotoneKWFormula, ih₀, ih₁]

/-- **Theorem 4 (Classical depth)**: `depth(f) = CC(KW_f)` (via `CslibFrontier`). -/
public theorem thm4_classical_kw_depth {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    deMorganFormulaDepth f =
      Protocol.ecomplexity DiffersAt {x | f x = true} {y | f y = false} := by
  rw [← Boolean.formulaDepth_eq_ecomplexity f]
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hd⟩ := Boolean.exists_computes_depthWith_eq_formulaDepth f
    exact (deMorganFormulaDepth_le hF).trans (by exact_mod_cast hd.le)
  · refine le_deMorganFormulaDepth_iff.mpr fun F hF => ?_
    exact_mod_cast Boolean.formulaDepth_le hF

/-- **Theorem 4 (Classical size)**: `size(f) = monorect(KW_f)`. -/
public theorem thm4_classical_kw_size {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    deMorganFormulaSize f =
      emonorect DiffersAt {x | f x = true} {y | f y = false} := by
  refine le_antisymm ?_ ?_
  · refine le_emonorect_iff.mpr fun p hp => ?_
    have hcomp : (p.kwFormula {x | f x = true} {y | f y = false}).Computes
        Boolean.interpretation f := fun x => by
      cases h : f x
      exacts [Protocol.eval_kwFormula_of_mem_right hp h,
        Protocol.eval_kwFormula_of_mem_left hp h]
    exact (deMorganFormulaSize_le hcomp).trans
      (by rw [deMorganLeafCount_kwFormula])
  · refine le_deMorganFormulaSize_iff.mpr fun F hF => ?_
    have hp : (F.kwProtocol true).Solves DiffersAt {x | f x = true} {y | f y = false} :=
      fun x hx y hy => F.differsAt_run_kwProtocol true ((hF x).trans hx) ((hF y).trans hy)
    exact (emonorect_le_leafCount hp).trans (by rw [leafCount_kwProtocol])

/-- **Theorem 4 (Monotone depth)**: `depth⁺(f) = CC(KW_f⁺)` (via `CslibFrontier`). -/
public theorem thm4_monotone_kw_depth {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    Monotone.eformulaDepth f =
      Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false} :=
  Monotone.eformulaDepth_eq_ecomplexity f

/-- **Theorem 4 (Monotone size)**: `size⁺(f) = monorect(KW_f⁺)`. -/
public theorem thm4_monotone_kw_size {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    monotoneFormulaSize f =
      emonorect ExceedsAt {x | f x = true} {y | f y = false} := by
  refine le_antisymm ?_ ?_
  · refine le_emonorect_iff.mpr fun p hp => ?_
    have hcomp : (p.monotoneKWFormula {x | f x = true} {y | f y = false}).Computes
        Monotone.interpretation f := fun x => by
      cases h : f x
      exacts [Protocol.eval_monotoneKWFormula_of_mem_right hp h,
        Protocol.eval_monotoneKWFormula_of_mem_left hp h]
    exact (monotoneFormulaSize_le hcomp).trans
      (by rw [monotoneLeafCount_monotoneKWFormula])
  · refine le_monotoneFormulaSize_iff.mpr fun F hF => ?_
    have hp : F.monotoneKWProtocol.Solves ExceedsAt {x | f x = true} {y | f y = false} :=
      fun x hx y hy => F.exceedsAt_run_monotoneKWProtocol ((hF x).trans hx) ((hF y).trans hy)
    exact (emonorect_le_leafCount hp).trans (by rw [leafCount_monotoneKWProtocol])

/-! ### Definition 5: The Hazard-Free Karchmer-Wigderson Game -/

/-- **Definition 5**: Two ternary strings `α` and `β` differ stably at coordinate `i` if
`α i ≠ β i`, `α i ≠ u`, and `β i ≠ u` (equivalently `α i ⊕ β i = 1`). -/
@[expose] public def DiffersStableAt {n : ℕ} (α β : TernaryString n) (i : Fin n) : Prop :=
  α i ≠ β i ∧ α i ≠ none ∧ β i ≠ none

public theorem differsStableAt_iff {n : ℕ} {α β : TernaryString n} {i : Fin n} :
    DiffersStableAt α β i ↔
      (α i = some true ∧ β i = some false) ∨ (α i = some false ∧ β i = some true) := by
  unfold DiffersStableAt
  rcases hα : α i with _ | (_ | _) <;> rcases hβ : β i with _ | (_ | _) <;> simp

public theorem differsStableAt_symm {n : ℕ} {α β : TernaryString n} {i : Fin n}
    (h : DiffersStableAt α β i) : DiffersStableAt β α i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

public theorem differsStableAt_mono {n : ℕ} {α α' β β' : TernaryString n} {i : Fin n}
    (hα : InstabLe α α') (hβ : InstabLe β β') (h : DiffersStableAt α β i) :
    DiffersStableAt α' β' i := by
  rw [differsStableAt_iff] at h ⊢
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨hα i true ha, hβ i false hb⟩
  · exact Or.inr ⟨hα i false ha, hβ i true hb⟩

/-- Protocol type for the hazard-free Karchmer-Wigderson game on `n` variables. -/
public abbrev HFKWProtocol (n : ℕ) : Type :=
  Protocol (TernaryString n) (TernaryString n) (Fin n)

/-! ### Lemmas 29 & 30: Formula-Protocol Correspondence for Hazard-Free Computation -/

/-- The protocol for `KW_f^u` induced by a De Morgan formula `F`, with `onAlice` indicating
whether `F` evaluates to `some true` (`true`) or `some false` (`false`) on Alice's input. -/
@[expose] public def hfKWProtocol {n : ℕ} [NeZero n] :
    Formula Boolean.signature n → Bool → HFKWProtocol n
  | .input i, _ => .output i
  | .gate op args, onAlice =>
    match op, args with
    | .const _, _ => .output 0
    | .not, args => hfKWProtocol (args 0) (!onAlice)
    | .and, args =>
      cond onAlice
        (.bob (fun β => decide ((args 0).eval kleeneInterpretation β ≠ some false))
          (hfKWProtocol (args 0) onAlice) (hfKWProtocol (args 1) onAlice))
        (.alice (fun α => decide ((args 0).eval kleeneInterpretation α ≠ some false))
          (hfKWProtocol (args 0) onAlice) (hfKWProtocol (args 1) onAlice))
    | .or, args =>
      cond onAlice
        (.alice (fun α => decide ((args 0).eval kleeneInterpretation α = some true))
          (hfKWProtocol (args 1) onAlice) (hfKWProtocol (args 0) onAlice))
        (.bob (fun β => decide ((args 0).eval kleeneInterpretation β = some true))
          (hfKWProtocol (args 1) onAlice) (hfKWProtocol (args 0) onAlice))

public theorem differsStableAt_run_hfKWProtocol {n : ℕ} [NeZero n]
    (F : Formula Boolean.signature n) (onAlice : Bool)
    {α β : TernaryString n}
    (hα : F.eval kleeneInterpretation α = some onAlice)
    (hβ : F.eval kleeneInterpretation β = some (!onAlice)) :
    DiffersStableAt α β ((hfKWProtocol F onAlice).run α β) := by
  induction F generalizing onAlice with
  | input i =>
    simp only [Formula.eval_input] at hα hβ
    rw [hfKWProtocol, Protocol.run_output, differsStableAt_iff]
    cases onAlice
    · exact Or.inr ⟨hα, hβ⟩
    · exact Or.inl ⟨hα, hβ⟩
  | gate op args ih =>
    cases op with
    | const c =>
      rw [eval_kleene_gate_const] at hα hβ
      cases onAlice <;> simp_all
    | not =>
      rw [eval_kleene_gate_not, kleeneNot_eq_some_iff] at hα hβ
      exact ih 0 (!onAlice) hα (by simpa using hβ)
    | and =>
      rw [eval_kleene_gate_and] at hα hβ
      cases onAlice
      · rw [kleeneAnd_eq_false_iff] at hα
        rw [Bool.not_false, kleeneAnd_eq_true_iff] at hβ
        by_cases h0 : (args 0).eval kleeneInterpretation α = some false
        · simpa [hfKWProtocol, h0] using ih 0 false h0 hβ.1
        · simpa [hfKWProtocol, h0] using ih 1 false (hα.resolve_left h0) hβ.2
      · rw [kleeneAnd_eq_true_iff] at hα
        rw [Bool.not_true, kleeneAnd_eq_false_iff] at hβ
        by_cases h0 : (args 0).eval kleeneInterpretation β = some false
        · simpa [hfKWProtocol, h0] using ih 0 true hα.1 h0
        · simpa [hfKWProtocol, h0] using ih 1 true hα.2 (hβ.resolve_left h0)
    | or =>
      rw [eval_kleene_gate_or] at hα hβ
      cases onAlice
      · rw [kleeneOr_eq_false_iff] at hα
        rw [Bool.not_false, kleeneOr_eq_true_iff] at hβ
        by_cases h0 : (args 0).eval kleeneInterpretation β = some true
        · simpa [hfKWProtocol, h0] using ih 0 false hα.1 h0
        · simpa [hfKWProtocol, h0] using ih 1 false hα.2 (hβ.resolve_left h0)
      · rw [kleeneOr_eq_true_iff] at hα
        rw [Bool.not_true, kleeneOr_eq_false_iff] at hβ
        by_cases h0 : (args 0).eval kleeneInterpretation α = some true
        · simpa [hfKWProtocol, h0] using ih 0 true h0 hβ.1
        · simpa [hfKWProtocol, h0] using ih 1 true (hα.resolve_left h0) hβ.2

public theorem depth_hfKWProtocol_le {n : ℕ} [NeZero n]
    (F : Formula Boolean.signature n) (onAlice : Bool) :
    (hfKWProtocol F onAlice).depth ≤ deMorganDepth F := by
  induction F generalizing onAlice with
  | input i => simp [hfKWProtocol]
  | gate op args ih =>
    cases op with
    | const _ => simp [hfKWProtocol]
    | not => exact (ih 0 _).trans (le_of_eq (deMorganDepth_gate_not args).symm)
    | and =>
      have h0 := ih 0 onAlice
      have h1 := ih 1 onAlice
      rw [deMorganDepth_gate_and]
      cases onAlice <;> simp only [hfKWProtocol, Bool.cond_false, Bool.cond_true,
        Protocol.depth_alice, Protocol.depth_bob]
      · exact Nat.add_le_add_right (max_le_max h0 h1) 1
      · exact Nat.add_le_add_right (max_le_max h0 h1) 1
    | or =>
      have h0 := ih 0 onAlice
      have h1 := ih 1 onAlice
      rw [deMorganDepth_gate_or]
      cases onAlice <;> simp only [hfKWProtocol, Bool.cond_false, Bool.cond_true,
        Protocol.depth_alice, Protocol.depth_bob]
      · exact Nat.add_le_add_right
          (max_le (h1.trans (le_max_right _ _)) (h0.trans (le_max_left _ _))) 1
      · exact Nat.add_le_add_right
          (max_le (h1.trans (le_max_right _ _)) (h0.trans (le_max_left _ _))) 1

public theorem leafCount_hfKWProtocol {n : ℕ} [NeZero n]
    (F : Formula Boolean.signature n) (onAlice : Bool) :
    (hfKWProtocol F onAlice).leafCount = deMorganLeafCount F := by
  induction F generalizing onAlice with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | not => exact ih 0 (!onAlice)
    | and => cases onAlice <;> simp [hfKWProtocol, deMorganLeafCount_gate_and, ih 0, ih 1]
    | or =>
      cases onAlice <;>
        simp [hfKWProtocol, deMorganLeafCount_gate_or, ih 0, ih 1, Nat.add_comm]

/-- The De Morgan formula induced by a protocol solving `DiffersStableAt` on `A × B`:
OR at Alice's nodes, AND at Bob's nodes, and a separating literal (or constant if one side is
empty) at each leaf. -/
@[expose] public noncomputable def hfKWFormula {n : ℕ} :
    HFKWProtocol n → Set (TernaryString n) → Set (TernaryString n) →
      Formula Boolean.signature n
  | .output i, A, B =>
    @ite _ (A = ∅) (Classical.propDecidable _) (.const false)
      (@ite _ (B = ∅) (Classical.propDecidable _) (.const true)
        (@ite _ (∃ α ∈ A, α i = some true) (Classical.propDecidable _)
          (.input i) (Formula.input i).not))
  | .alice send p₀ p₁, A, B =>
    (hfKWFormula p₀ {α ∈ A | send α = false} B).or
      (hfKWFormula p₁ {α ∈ A | send α = true} B)
  | .bob send p₀ p₁, A, B =>
    (hfKWFormula p₀ A {β ∈ B | send β = false}).and
      (hfKWFormula p₁ A {β ∈ B | send β = true})

private theorem eval_hfKWFormula {n : ℕ} (p : HFKWProtocol n)
    {A B : Set (TernaryString n)} (hp : p.Solves DiffersStableAt A B) :
    (∀ α ∈ A, (hfKWFormula p A B).eval kleeneInterpretation α = some true) ∧
      (∀ β ∈ B, (hfKWFormula p A B).eval kleeneInterpretation β = some false) := by
  induction p generalizing A B with
  | output i =>
    simp only [Protocol.Solves, Communication.Solves, Protocol.run_output] at hp
    by_cases hA : A = ∅
    · simp [hfKWFormula, hA]
    by_cases hB : B = ∅
    · simp [hfKWFormula, hA, hB]
    obtain ⟨α₀, hα₀⟩ := Set.nonempty_iff_ne_empty.2 hA
    obtain ⟨β₀, hβ₀⟩ := Set.nonempty_iff_ne_empty.2 hB
    by_cases h : ∃ α ∈ A, α i = some true
    · obtain ⟨α₁, hα₁, hα₁i⟩ := h
      have hβ₀i : β₀ i = some false := by
        have hd := (differsStableAt_iff).mp (hp α₁ hα₁ β₀ hβ₀)
        rcases hd with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb
        · rw [hα₁i] at ha; cases ha
      simp only [hfKWFormula, hA, hB, ↓reduceIte,
        show ∃ α ∈ A, α i = some true from ⟨α₁, hα₁, hα₁i⟩, Formula.eval_input]
      refine ⟨fun α hα => ?_, fun β hβ => ?_⟩
      · rcases (differsStableAt_iff).mp (hp α hα β₀ hβ₀) with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha
        · rw [hβ₀i] at hb; cases hb
      · rcases (differsStableAt_iff).mp (hp α₁ hα₁ β hβ) with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb
        · rw [hα₁i] at ha; cases ha
    · have hα₀i : α₀ i = some false := by
        rcases (differsStableAt_iff).mp (hp α₀ hα₀ β₀ hβ₀) with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact absurd ⟨α₀, hα₀, ha⟩ h
        · exact ha
      have hβ₀i : β₀ i = some true := by
        rcases (differsStableAt_iff).mp (hp α₀ hα₀ β₀ hβ₀) with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact absurd ⟨α₀, hα₀, ha⟩ h
        · exact hb
      simp only [hfKWFormula, hA, hB, ↓reduceIte, h, eval_kleene_not, Formula.eval_input]
      refine ⟨fun α hα => ?_, fun β hβ => ?_⟩
      · rcases (differsStableAt_iff).mp (hp α hα β₀ hβ₀) with ⟨_, hb⟩ | ⟨ha, _⟩
        · rw [hβ₀i] at hb; cases hb
        · simp [ha, kleeneNot_some]
      · rcases (differsStableAt_iff).mp (hp α₀ hα₀ β hβ) with ⟨ha, _⟩ | ⟨_, hb⟩
        · rw [hα₀i] at ha; cases ha
        · simp [hb, kleeneNot_some]
  | alice send p₀ p₁ ih₀ ih₁ =>
    have h₀ := ih₀ (A := {α ∈ A | send α = false}) (B := B) fun α hα β hβ => by
      simpa [hα.2] using hp α hα.1 β hβ
    have h₁ := ih₁ (A := {α ∈ A | send α = true}) (B := B) fun α hα β hβ => by
      simpa [hα.2] using hp α hα.1 β hβ
    refine ⟨fun α hα => ?_, fun β hβ => ?_⟩
    · cases hs : send α
      · rw [hfKWFormula, eval_kleene_or, kleeneOr_eq_true_iff]
        exact Or.inl (h₀.1 α ⟨hα, hs⟩)
      · rw [hfKWFormula, eval_kleene_or, kleeneOr_eq_true_iff]
        exact Or.inr (h₁.1 α ⟨hα, hs⟩)
    · rw [hfKWFormula, eval_kleene_or, kleeneOr_eq_false_iff]
      exact ⟨h₀.2 β hβ, h₁.2 β hβ⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
    have h₀ := ih₀ (A := A) (B := {β ∈ B | send β = false}) fun α hα β hβ => by
      simpa [hβ.2] using hp α hα β hβ.1
    have h₁ := ih₁ (A := A) (B := {β ∈ B | send β = true}) fun α hα β hβ => by
      simpa [hβ.2] using hp α hα β hβ.1
    refine ⟨fun α hα => ?_, fun β hβ => ?_⟩
    · rw [hfKWFormula, eval_kleene_and, kleeneAnd_eq_true_iff]
      exact ⟨h₀.1 α hα, h₁.1 α hα⟩
    · cases hs : send β
      · rw [hfKWFormula, eval_kleene_and, kleeneAnd_eq_false_iff]
        exact Or.inl (h₀.2 β ⟨hβ, hs⟩)
      · rw [hfKWFormula, eval_kleene_and, kleeneAnd_eq_false_iff]
        exact Or.inr (h₁.2 β ⟨hβ, hs⟩)

public theorem depth_hfKWFormula_le {n : ℕ} (p : HFKWProtocol n)
    (A B : Set (TernaryString n)) :
    deMorganDepth (hfKWFormula p A B) ≤ p.depth := by
  induction p generalizing A B with
  | output i =>
    simp only [hfKWFormula]
    split_ifs <;> first
      | (rw [deMorganDepth_const]; simp)
      | (rw [deMorganDepth_not]; simp)
      | simp
  | alice _ p₀ p₁ ih₀ ih₁ =>
    rw [hfKWFormula, deMorganDepth_or, Protocol.depth_alice]
    exact Nat.add_le_add_right (max_le_max (ih₀ _ _) (ih₁ _ _)) 1
  | bob _ p₀ p₁ ih₀ ih₁ =>
    rw [hfKWFormula, deMorganDepth_and, Protocol.depth_bob]
    exact Nat.add_le_add_right (max_le_max (ih₀ _ _) (ih₁ _ _)) 1

public theorem leafCount_hfKWFormula {n : ℕ} (p : HFKWProtocol n)
    (A B : Set (TernaryString n)) :
    deMorganLeafCount (hfKWFormula p A B) = p.leafCount := by
  induction p generalizing A B with
  | output i =>
    simp only [hfKWFormula]
    split_ifs <;> rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
    simp [hfKWFormula, ih₀, ih₁]
  | bob _ p₀ p₁ ih₀ ih₁ =>
    simp [hfKWFormula, ih₀, ih₁]

/-- **Lemma 29 (General/Limited)**: Any De Morgan formula hazard-free for `f` on `A ∪ B`
(where `A ⊆ f̃⁻¹(1)` and `B ⊆ f̃⁻¹(0)`) gives a protocol solving `DiffersStableAt` on `A × B`
with depth at most `depth(F)` and leaf count equal to `size(F)`. -/
public theorem lemma29_limited {n : ℕ} [NeZero n] {f : BooleanFunction n}
    {A B : Set (TernaryString n)}
    (hA : A ⊆ {α | IsImplicant f α}) (hB : B ⊆ {β | IsImplicate f β})
    {F : Formula Boolean.signature n} (hF : IsHazardFreeOn F f (A ∪ B)) :
    ∃ p : HFKWProtocol n, p.Solves DiffersStableAt A B ∧
      p.depth ≤ deMorganDepth F ∧ p.leafCount ≤ deMorganLeafCount F := by
  refine ⟨hfKWProtocol F true, ?_, depth_hfKWProtocol_le F true,
    (leafCount_hfKWProtocol F true).le⟩
  intro α hα β hβ
  have h1 : F.eval kleeneInterpretation α = some true :=
    (hF.2 α (Or.inl hα)).trans (hA hα)
  have h0 : F.eval kleeneInterpretation β = some false :=
    (hF.2 β (Or.inr hβ)).trans (hB hβ)
  exact differsStableAt_run_hfKWProtocol F true h1 h0

/-- **Lemma 29**: A hazard-free De Morgan formula `F` computing `f` yields bounds
`CC(KW_f^u) ≤ depth(F)` and `monorect(KW_f^u) ≤ size(F)`. -/
public theorem lemma29 {n : ℕ} [NeZero n] {f : BooleanFunction n}
    {F : Formula Boolean.signature n} (hF : IsHazardFree F f) :
    Protocol.ecomplexity DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β} ≤
        deMorganDepth F ∧
      emonorect DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β} ≤
        deMorganLeafCount F := by
  obtain ⟨p, hp, hd, hs⟩ := lemma29_limited (f := f) Set.Subset.rfl Set.Subset.rfl
    ⟨((isHazardFree_iff_isHazardFreeOn_univ F f).mp hF).1, fun α _ => hF α⟩
  exact ⟨(Protocol.ecomplexity_le_depth hp).trans (by exact_mod_cast hd),
    (emonorect_le_leafCount hp).trans (by exact_mod_cast hs)⟩

/-- **Lemma 30 (General/Limited)**: Any protocol solving `DiffersStableAt` on `A × B`
(where `f⁻¹(1) ⊆ A ⊆ f̃⁻¹(1)` and `f⁻¹(0) ⊆ B ⊆ f̃⁻¹(0)`) yields a De Morgan formula
hazard-free for `f` on `A ∪ B` of depth `≤ CC(p)` and leaf count `= monorect(p)`. -/
public theorem lemma30_limited {n : ℕ} {f : BooleanFunction n}
    {A B : Set (TernaryString n)}
    (hA₁ : ofBitString '' {a | f a = true} ⊆ A) (hA₂ : A ⊆ {α | IsImplicant f α})
    (hB₁ : ofBitString '' {b | f b = false} ⊆ B) (hB₂ : B ⊆ {β | IsImplicate f β})
    {p : HFKWProtocol n} (hp : p.Solves DiffersStableAt A B) :
    ∃ F : Formula Boolean.signature n, IsHazardFreeOn F f (A ∪ B) ∧
      deMorganDepth F ≤ p.depth ∧ deMorganLeafCount F ≤ p.leafCount := by
  refine ⟨hfKWFormula p A B, ?_, depth_hfKWFormula_le p A B, (leafCount_hfKWFormula p A B).le⟩
  have hev := eval_hfKWFormula p hp
  refine ⟨fun a => ?_, fun γ hγ => ?_⟩
  · cases hfa : f a with
    | true =>
      have h := hev.1 (ofBitString a) (hA₁ ⟨a, hfa, rfl⟩)
      rw [eval_kleene_ofBitString] at h
      exact Option.some.inj h
    | false =>
      have h := hev.2 (ofBitString a) (hB₁ ⟨a, hfa, rfl⟩)
      rw [eval_kleene_ofBitString] at h
      exact Option.some.inj h
  · rcases hγ with hα | hβ
    · exact (hev.1 γ hα).trans (hA₂ hα).symm
    · exact (hev.2 γ hβ).trans (hB₂ hβ).symm

/-- **Lemma 30**: A protocol `p` for `KW_f^u` yields `depth^u(f) ≤ CC(p)` and
`size^u(f) ≤ monorect(p)`. -/
public theorem lemma30 {n : ℕ} {f : BooleanFunction n} {p : HFKWProtocol n}
    (hp : p.Solves DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β}) :
    hazardFreeDepth f ≤ p.depth ∧ hazardFreeSize f ≤ p.leafCount := by
  have hev := eval_hfKWFormula p hp
  have hhf : IsHazardFree (hfKWFormula p {α | IsImplicant f α} {β | IsImplicate f β}) f :=
    (isHazardFree_iff_implicants_implicates _ f).mpr ⟨hev.1, hev.2⟩
  exact ⟨(hazardFreeDepth_le hhf).trans (by exact_mod_cast depth_hfKWFormula_le p _ _),
    (hazardFreeSize_le hhf).trans (by rw [leafCount_hfKWFormula])⟩

/-- **Proposition 32**: For sets `f⁻¹(1) ⊆ A ⊆ f̃⁻¹(1)` and `f⁻¹(0) ⊆ B ⊆ f̃⁻¹(0)`,
the hazard-free KW-game on `A × B` characterizes both depth and leaf size of formulas
hazard-free on `A ∪ B`. -/
public theorem prop32_limited_hf_kw {n : ℕ} [NeZero n] {f : BooleanFunction n}
    {A B : Set (TernaryString n)}
    (hA₁ : ofBitString '' {a | f a = true} ⊆ A) (hA₂ : A ⊆ {α | IsImplicant f α})
    (hB₁ : ofBitString '' {b | f b = false} ⊆ B) (hB₂ : B ⊆ {β | IsImplicate f β}) :
    limitedHazardFreeDepth f (A ∪ B) = Protocol.ecomplexity DiffersStableAt A B ∧
    limitedHazardFreeSize f (A ∪ B) = emonorect DiffersStableAt A B := by
  constructor
  · refine le_antisymm ?_ ?_
    · refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
      obtain ⟨F, hF, hd, _⟩ := lemma30_limited hA₁ hA₂ hB₁ hB₂ hp
      exact (limitedHazardFreeDepth_le hF).trans (by exact_mod_cast hd)
    · refine le_limitedHazardFreeDepth_iff.mpr fun F hF => ?_
      obtain ⟨p, hp, hd, _⟩ := lemma29_limited hA₂ hB₂ hF
      exact (Protocol.ecomplexity_le_depth hp).trans (by exact_mod_cast hd)
  · refine le_antisymm ?_ ?_
    · refine le_emonorect_iff.mpr fun p hp => ?_
      obtain ⟨F, hF, _, hs⟩ := lemma30_limited hA₁ hA₂ hB₁ hB₂ hp
      exact (limitedHazardFreeSize_le hF).trans (by exact_mod_cast hs)
    · refine le_limitedHazardFreeSize_iff.mpr fun F hF => ?_
      obtain ⟨p, hp, _, hs⟩ := lemma29_limited hA₂ hB₂ hF
      exact (emonorect_le_leafCount hp).trans (by exact_mod_cast hs)

/-- **Theorem 7**: For any Boolean function `f : {0, 1}^n → {0, 1}` (`n ≥ 1`),
`depth^u(f) = CC(KW_f^u)` and `size^u(f) = monorect(KW_f^u)`. -/
public theorem thm7_hazardFree_kw {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    hazardFreeDepth f =
      Protocol.ecomplexity DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β} ∧
    hazardFreeSize f =
      emonorect DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β} := by
  constructor
  · refine le_antisymm ?_ ?_
    · exact Protocol.le_ecomplexity_iff.mpr fun p hp => (lemma30 hp).1
    · exact le_hazardFreeDepth_iff.mpr fun F hF => (lemma29 hF).1
  · refine le_antisymm ?_ ?_
    · exact le_emonorect_iff.mpr fun p hp => (lemma30 hp).2
    · exact le_hazardFreeSize_iff.mpr fun F hF => (lemma29 hF).2

/-! ### Theorem 10: Restriction to Prime Implicants and Prime Implicates -/

/-- **Theorem 10**: Restricting Alice's input to prime implicants and Bob's input to prime
implicates leaves both `CC(KW_f^u)` and `monorect(KW_f^u)` unchanged. -/
public theorem thm10_prime_restriction {n : ℕ} (f : BooleanFunction n) :
    Protocol.ecomplexity DiffersStableAt
        {α | IsPrimeImplicant f α} {β | IsPrimeImplicate f β} =
      Protocol.ecomplexity DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β} ∧
    emonorect DiffersStableAt
        {α | IsPrimeImplicant f α} {β | IsPrimeImplicate f β} =
      emonorect DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β} := by
  classical
  let fa : TernaryString n → TernaryString n := fun α =>
    if h : IsImplicant f α then (exists_isPrimeImplicant_le f h).choose else α
  let fb : TernaryString n → TernaryString n := fun β =>
    if h : IsImplicate f β then (exists_isPrimeImplicate_le f h).choose else β
  have hfa_prime' : ∀ α, IsImplicant f α → IsPrimeImplicant f (fa α) := fun α h => by
    simp only [fa, h, ↓reduceDIte]
    exact (exists_isPrimeImplicant_le f h).choose_spec.1
  have hfa_le : ∀ α, IsImplicant f α → InstabLe (fa α) α := fun α h => by
    simp only [fa, h, ↓reduceDIte]
    exact (exists_isPrimeImplicant_le f h).choose_spec.2
  have hfb_prime : ∀ β, IsImplicate f β → IsPrimeImplicate f (fb β) := fun β h => by
    simp only [fb, h, ↓reduceDIte]
    exact (exists_isPrimeImplicate_le f h).choose_spec.1
  have hfb_le : ∀ β, IsImplicate f β → InstabLe (fb β) β := fun β h => by
    simp only [fb, h, ↓reduceDIte]
    exact (exists_isPrimeImplicate_le f h).choose_spec.2
  constructor
  · refine le_antisymm ?_ ?_
    · exact Protocol.ecomplexity_mono (fun _ h => h.1) (fun _ h => h.1)
    · exact ecomplexity_comap_le fa fb hfa_prime' hfb_prime fun α hα β hβ i hi =>
        differsStableAt_mono (hfa_le α hα) (hfb_le β hβ) hi
  · refine le_antisymm ?_ ?_
    · exact emonorect_mono (fun _ h => h.1) (fun _ h => h.1)
    · exact emonorect_comap_le fa fb hfa_prime' hfb_prime fun α hα β hβ i hi =>
        differsStableAt_mono (hfa_le α hα) (hfb_le β hβ) hi

/-! ### Theorem 11: Equivalence with the Monotone KW Game for Monotone Functions -/

public theorem primeImplicant_ne_false_of_monotone {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) {α : TernaryString n} (hα : IsPrimeImplicant f α) (i : Fin n) :
    α i ≠ some false := by
  intro hfalse
  let α' : TernaryString n := Function.update α i none
  have hle : InstabLe α' α := by
    intro j b hb
    by_cases hij : j = i
    · subst hij
      simp [α'] at hb
    · simpa [α', hij] using hb
  have himp : IsImplicant f α' := by
    rw [isImplicant_iff, hazardFreeExt_eq_some_iff]
    intro a ha
    let a' : BitString n := Function.update a i false
    have ha'res : IsResolution α a' := by
      intro j b hb
      by_cases hij : j = i
      · subst hij
        rw [hfalse] at hb
        cases hb
        simp [a']
      · simpa [a', hij] using ha j b (by simpa [α', hij] using hb)
    have hfa' : f a' = true := (hazardFreeExt_eq_some_iff f α true).mp hα.1 a' ha'res
    have hle_a : a' ≤ a := by
      intro j
      by_cases hij : j = i
      · subst hij; simp [a']
      · simp [a', hij]
    exact Bool.eq_true_of_true_le (hfa' ▸ hf hle_a)
  have heq := hα.2 α' himp hle
  have h0 := congrFun heq i
  simp [α', hfalse] at h0

public theorem primeImplicate_ne_true_of_monotone {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) {β : TernaryString n} (hβ : IsPrimeImplicate f β) (i : Fin n) :
    β i ≠ some true := by
  intro htrue
  let β' : TernaryString n := Function.update β i none
  have hle : InstabLe β' β := by
    intro j b hb
    by_cases hij : j = i
    · subst hij
      simp [β'] at hb
    · simpa [β', hij] using hb
  have himp : IsImplicate f β' := by
    rw [isImplicate_iff, hazardFreeExt_eq_some_iff]
    intro b hb
    let b' : BitString n := Function.update b i true
    have hb'res : IsResolution β b' := by
      intro j c hc
      by_cases hij : j = i
      · subst hij
        rw [htrue] at hc
        cases hc
        simp [b']
      · simpa [b', hij] using hb j c (by simpa [β', hij] using hc)
    have hfb' : f b' = false := (hazardFreeExt_eq_some_iff f β false).mp hβ.1 b' hb'res
    have hle_b : b ≤ b' := by
      intro j
      by_cases hij : j = i
      · subst hij; simp [b']
      · simp [b', hij]
    exact Bool.eq_false_of_le_false (hfb' ▸ hf hle_b)
  have heq := hβ.2 β' himp hle
  have h0 := congrFun heq i
  simp [β', htrue] at h0

/-- **Theorem 11**: For any monotone Boolean function `f : {0, 1}^n → {0, 1}`, the hazard-free
KW game `KW_f^u` and the monotone KW game `KW_f^+` have identical communication complexity and
monochromatic rectangle complexity. -/
public theorem thm11_monotone_equiv {n : ℕ} {f : BooleanFunction n} (hf : Monotone f) :
    Protocol.ecomplexity DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β} =
      Protocol.ecomplexity ExceedsAt {a | f a = true} {b | f b = false} ∧
    emonorect DiffersStableAt {α | IsImplicant f α} {β | IsImplicate f β} =
      emonorect ExceedsAt {a | f a = true} {b | f b = false} := by
  let toBitA : TernaryString n → BitString n := fun α i => (α i).getD false
  let toBitB : TernaryString n → BitString n := fun β i => (β i).getD true
  let toTernA : BitString n → TernaryString n := fun a i => if a i then some true else none
  let toTernB : BitString n → TernaryString n := fun b i => if b i then none else some false
  have htoBitA : ∀ α, IsPrimeImplicant f α → f (toBitA α) = true := fun α hα =>
    (hazardFreeExt_eq_some_iff f α true).mp hα.1 (toBitA α) (isResolution_defaultResolution α)
  have htoBitB : ∀ β, IsPrimeImplicate f β → f (toBitB β) = false := fun β hβ => by
    refine (hazardFreeExt_eq_some_iff f β false).mp hβ.1 (toBitB β) fun i c hc => ?_
    simp [toBitB, hc]
  have hrel1 : ∀ α, IsPrimeImplicant f α → ∀ β, IsPrimeImplicate f β → ∀ i,
      ExceedsAt (toBitA α) (toBitB β) i → DiffersStableAt α β i := by
    intro α hα β hβ i hi
    rcases hi with ⟨ha, hb⟩
    have hαi : α i = some true := by
      rcases h : α i with _ | (_ | _)
      · simp [toBitA, h] at ha
      · exact absurd h (primeImplicant_ne_false_of_monotone hf hα i)
      · rfl
    have hβi : β i = some false := by
      rcases h : β i with _ | (_ | _)
      · simp [toBitB, h] at hb
      · rfl
      · exact absurd h (primeImplicate_ne_true_of_monotone hf hβ i)
    exact differsStableAt_iff.mpr (Or.inl ⟨hαi, hβi⟩)
  have htoTernA : ∀ a, f a = true → IsImplicant f (toTernA a) := by
    intro a ha
    rw [isImplicant_iff, hazardFreeExt_eq_some_iff]
    intro a' ha'
    have hle : a ≤ a' := fun i => by
      cases hai : a i
      · simp
      · have := ha' i true (by simp [toTernA, hai])
        simp [this]
    exact Bool.eq_true_of_true_le (ha ▸ hf hle)
  have htoTernB : ∀ b, f b = false → IsImplicate f (toTernB b) := by
    intro b hb
    rw [isImplicate_iff, hazardFreeExt_eq_some_iff]
    intro b' hb'
    have hle : b' ≤ b := fun i => by
      cases hbi : b i
      · have := hb' i false (by simp [toTernB, hbi])
        simp [this]
      · simp
    exact Bool.eq_false_of_le_false (hb ▸ hf hle)
  have hrel2 : ∀ a, f a = true → ∀ b, f b = false → ∀ i,
      DiffersStableAt (toTernA a) (toTernB b) i → ExceedsAt a b i := by
    intro a _ b _ i hi
    rw [differsStableAt_iff] at hi
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨?_, ?_⟩
      · cases hai : a i <;> simp [toTernA, hai] at ha; rfl
      · cases hbi : b i <;> simp [toTernB, hbi] at hb; rfl
    · cases hai : a i <;> simp [toTernA, hai] at ha
  have hprime := thm10_prime_restriction f
  constructor
  · refine le_antisymm ?_ ?_
    · rw [← hprime.1]
      exact ecomplexity_comap_le toBitA toBitB htoBitA htoBitB hrel1
    · exact ecomplexity_comap_le toTernA toTernB htoTernA htoTernB hrel2
  · refine le_antisymm ?_ ?_
    · rw [← hprime.2]
      exact emonorect_comap_le toBitA toBitB htoBitA htoBitB hrel1
    · exact emonorect_comap_le toTernA toTernB htoTernA htoTernB hrel2

end Papers.lipics_itcs_2023_74

end
