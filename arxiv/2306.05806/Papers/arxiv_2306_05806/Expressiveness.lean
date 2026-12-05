module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.Logics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Expressiveness Results, Examples, and Formalization-Note Counterexamples

This module proves:
- Lemma 1 (`lemma:pctl2rpctl`, `main.tex:412-415`) and Corollary 1 (`main.tex:421-423`):
  `rPCTL` is at least as expressive as `PCTL(◇,□)`.
- Theorem 2 (semantic expressiveness, `thm:rpctlstarexpressiveness`, `main.tex:587-624`):
  sound and complete translations between `PCTL*(◇,□)` and `rPCTL*`, on both syntax trees and
  subformula-shared formula DAGs of size `O(|cl(φ)|)`.
- Examples 1 and 2 (`main.tex:382-396`, `main.tex:573-581`) and public compiling counterexamples
  for the prose inversions (`main.tex:394`, `main.tex:579`) and semantic/translation discrepancies
  (`main.tex:361-376`, `537`, `607`, `610-611`, `615`).
-/

public section

namespace Papers.arxiv_2306_05806

open MeasureTheory Finset

/-! ### Lemma 1 and Corollary 1: Embedding PCTL(◇,□) into rPCTL (Section 3.1) -/

section RPCTLExpressiveness

variable {S AP : Type*} [Fintype S] [DecidableEq S]

/-- **Lemma 1** (`lemma:pctl2rpctl`, `main.tex:412-415`):
for every implication-free `PCTL(◇,□)` formula `φ`, every DTMC `M`, and every state `s`,
`M, s ⊨ φ` iff `V_M(s, φ̇) = 1111`. -/
theorem lemma_pctl2rpctl_state [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (φ : PCTLFormula AP) (hno : φ.ImplicationFree) (s : S) :
    φ.Sat M s ↔ φ.rEval M s = TruthVal.v1111 := by
  induction φ generalizing s with
  | atom p =>
    by_cases hp : p ∈ M.label s
    · simp [PCTLFormula.sat_atom, PCTLFormula.rEval_atom_of_mem M s p hp, hp]
    · simp [PCTLFormula.sat_atom, PCTLFormula.rEval_atom_of_not_mem M s p hp, hp]
  | neg ψ ih =>
    simp only [PCTLFormula.sat_neg, PCTLFormula.rEval_neg, TruthVal.rNeg_eq_v1111_iff, ih hno s]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [PCTLFormula.sat_and, PCTLFormula.rEval_and, TruthVal.rAnd_eq_v1111_iff,
      ih₁ hno.1 s, ih₂ hno.2 s]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [PCTLFormula.sat_or, PCTLFormula.rEval_or, TruthVal.rOr_eq_v1111_iff,
      ih₁ hno.1 s, ih₂ hno.2 s]
  | imp _ _ =>
    exact False.elim hno
  | probNext op lam ψ ih =>
    have hset : {π : ℕ → S | (ψ.rEval M (π 1)).bit 0 = true} = {π | ψ.Sat M (π 1)} := by
      ext π
      simp [TruthVal.bit_eq_true_iff, ih hno (π 1), TruthVal.v1111_le_iff]
    rw [PCTLFormula.sat_probNext, PCTLFormula.rEval_probNext, TruthVal.ofBits_eq_v1111_iff, hset]
    simp
  | probEventually op lam ψ ih =>
    have hset : {s' : S | (ψ.rEval M s').bit 0 = true} = {s' | ψ.Sat M s'} := by
      ext s'
      simp [TruthVal.bit_eq_true_iff, ih hno s', TruthVal.v1111_le_iff]
    rw [PCTLFormula.sat_probEventually, PCTLFormula.rEval_probEventually,
      TruthVal.ofBits_eq_v1111_iff, hset]
    simp
  | probAlways op lam ψ ih =>
    have hset : {s' : S | (ψ.rEval M s').bit 0 = true} = {s' | ψ.Sat M s'} := by
      ext s'
      simp [TruthVal.bit_eq_true_iff, ih hno s', TruthVal.v1111_le_iff]
    rw [PCTLFormula.sat_probAlways, PCTLFormula.rEval_probAlways,
      TruthVal.ofBits_eq_v1111_iff, hset]
    simp

/-- **Lemma 1** specialized to the initial state `M.init` (`main.tex:412-415`). -/
theorem lemma_pctl2rpctl [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (φ : PCTLFormula AP) (hno : φ.ImplicationFree) :
    φ.Sat M M.init ↔ φ.rEval M M.init = TruthVal.v1111 :=
  lemma_pctl2rpctl_state M φ hno M.init

/-- **Corollary 1** (`main.tex:421-423`): `rPCTL` is at least as expressive as `PCTL(◇,□)`:
for every `PCTL(◇,□)` formula `φ`, `φ.elimImp` is an `rPCTL` formula equivalent to `φ` at
truth value `1111` over all DTMCs and states. -/
theorem corollary_rpctl_expressive_pctl [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (φ : PCTLFormula AP) :
    ∃ ψ : RPCTLFormula AP, ∀ (M : DTMC S AP) (s : S),
      φ.Sat M s ↔ ψ.rEval M s = TruthVal.v1111 :=
  ⟨φ.elimImp, fun M s =>
    (φ.sat_elimImp M s).symm.trans (lemma_pctl2rpctl_state M φ.elimImp φ.elimImp_implicationFree s)⟩

end RPCTLExpressiveness

/-! ### Theorem 2 (Semantic Expressiveness): PCTL*(◇,□) ↔ rPCTL* (Section 4.1) -/

section PCTLStarExpressiveness

mutual
  /-- Whether a `PCTL*(◇,□)` / `rPCTL*` state formula is implication-free. -/
  @[expose] def PCTLStarState.ImplicationFree {AP : Type*} : PCTLStarState AP → Prop
    | .atom _ => True
    | .neg φ => φ.ImplicationFree
    | .and φ₁ φ₂ => φ₁.ImplicationFree ∧ φ₂.ImplicationFree
    | .or φ₁ φ₂ => φ₁.ImplicationFree ∧ φ₂.ImplicationFree
    | .imp _ _ => False
    | .prob _ _ Φ => Φ.ImplicationFree

  /-- Whether a `PCTL*(◇,□)` / `rPCTL*` path formula is implication-free. -/
  @[expose] def PCTLStarPath.ImplicationFree {AP : Type*} : PCTLStarPath AP → Prop
    | .state φ => φ.ImplicationFree
    | .neg Φ => Φ.ImplicationFree
    | .and Φ₁ Φ₂ => Φ₁.ImplicationFree ∧ Φ₂.ImplicationFree
    | .or Φ₁ Φ₂ => Φ₁.ImplicationFree ∧ Φ₂.ImplicationFree
    | .imp _ _ => False
    | .next Φ => Φ.ImplicationFree
    | .eventually Φ => Φ.ImplicationFree
    | .always Φ => Φ.ImplicationFree
end

mutual
  /-- Eliminate classical implications from a `PCTL*(◇,□)` state formula
  (`φ₁ → φ₂ ↦ ¬φ₁ ∨ φ₂`). -/
  @[expose] def PCTLStarState.elimImp {AP : Type*} : PCTLStarState AP → RPCTLStarState AP
    | .atom p => .atom p
    | .neg φ => .neg φ.elimImp
    | .and φ₁ φ₂ => .and φ₁.elimImp φ₂.elimImp
    | .or φ₁ φ₂ => .or φ₁.elimImp φ₂.elimImp
    | .imp φ₁ φ₂ => .or (.neg φ₁.elimImp) φ₂.elimImp
    | .prob op lam Φ => .prob op lam Φ.elimImp

  /-- Eliminate classical implications from a `PCTL*(◇,□)` path formula. -/
  @[expose] def PCTLStarPath.elimImp {AP : Type*} : PCTLStarPath AP → RPCTLStarPath AP
    | .state φ => .state φ.elimImp
    | .neg Φ => .neg Φ.elimImp
    | .and Φ₁ Φ₂ => .and Φ₁.elimImp Φ₂.elimImp
    | .or Φ₁ Φ₂ => .or Φ₁.elimImp Φ₂.elimImp
    | .imp Φ₁ Φ₂ => .or (.neg Φ₁.elimImp) Φ₂.elimImp
    | .next Φ => .next Φ.elimImp
    | .eventually Φ => .eventually Φ.elimImp
    | .always Φ => .always Φ.elimImp
end

mutual
  theorem PCTLStarState.elimImp_implicationFree {AP : Type*} :
      ∀ (φ : PCTLStarState AP), φ.elimImp.ImplicationFree
    | .atom _ => trivial
    | .neg φ => φ.elimImp_implicationFree
    | .and φ₁ φ₂ => ⟨φ₁.elimImp_implicationFree, φ₂.elimImp_implicationFree⟩
    | .or φ₁ φ₂ => ⟨φ₁.elimImp_implicationFree, φ₂.elimImp_implicationFree⟩
    | .imp φ₁ φ₂ => ⟨φ₁.elimImp_implicationFree, φ₂.elimImp_implicationFree⟩
    | .prob _ _ Φ => Φ.elimImp_implicationFree

  theorem PCTLStarPath.elimImp_implicationFree {AP : Type*} :
      ∀ (Φ : PCTLStarPath AP), Φ.elimImp.ImplicationFree
    | .state φ => φ.elimImp_implicationFree
    | .neg Φ => Φ.elimImp_implicationFree
    | .and Φ₁ Φ₂ => ⟨Φ₁.elimImp_implicationFree, Φ₂.elimImp_implicationFree⟩
    | .or Φ₁ Φ₂ => ⟨Φ₁.elimImp_implicationFree, Φ₂.elimImp_implicationFree⟩
    | .imp Φ₁ Φ₂ => ⟨Φ₁.elimImp_implicationFree, Φ₂.elimImp_implicationFree⟩
    | .next Φ => Φ.elimImp_implicationFree
    | .eventually Φ => Φ.elimImp_implicationFree
    | .always Φ => Φ.elimImp_implicationFree
end

section MutualStarProofs

variable {S AP : Type*} [Fintype S] [DecidableEq S]

mutual
  theorem PCTLStarState.sat_elimImp [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) : ∀ (φ : PCTLStarState AP) (s : S), φ.elimImp.Sat M s ↔ φ.Sat M s
    | .atom _, _ => Iff.rfl
    | .neg φ, s => not_congr (φ.sat_elimImp M s)
    | .and φ₁ φ₂, s => and_congr (φ₁.sat_elimImp M s) (φ₂.sat_elimImp M s)
    | .or φ₁ φ₂, s => or_congr (φ₁.sat_elimImp M s) (φ₂.sat_elimImp M s)
    | .imp φ₁ φ₂, s => by
        simp only [PCTLStarState.elimImp, PCTLStarState.Sat,
          φ₁.sat_elimImp M s, φ₂.sat_elimImp M s, imp_iff_not_or]
    | .prob op lam Φ, s => by
        have hset : {π : ℕ → S | Φ.elimImp.Sat M π} = {π | Φ.Sat M π} := by
          ext π; exact Φ.sat_elimImp M π
        simp only [PCTLStarState.elimImp, PCTLStarState.Sat, hset]

  theorem PCTLStarPath.sat_elimImp [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) : ∀ (Φ : PCTLStarPath AP) (π : ℕ → S), Φ.elimImp.Sat M π ↔ Φ.Sat M π
    | .state φ, π => φ.sat_elimImp M (π 0)
    | .neg Φ, π => not_congr (Φ.sat_elimImp M π)
    | .and Φ₁ Φ₂, π => and_congr (Φ₁.sat_elimImp M π) (Φ₂.sat_elimImp M π)
    | .or Φ₁ Φ₂, π => or_congr (Φ₁.sat_elimImp M π) (Φ₂.sat_elimImp M π)
    | .imp Φ₁ Φ₂, π => by
        simp only [PCTLStarPath.elimImp, PCTLStarPath.Sat,
          Φ₁.sat_elimImp M π, Φ₂.sat_elimImp M π, imp_iff_not_or]
    | .next Φ, π => Φ.sat_elimImp M (DTMC.shiftPath π)
    | .eventually Φ, π => exists_congr fun n => Φ.sat_elimImp M (DTMC.suffixPath π n)
    | .always Φ, π => forall_congr' fun n => Φ.sat_elimImp M (DTMC.suffixPath π n)
end

mutual
  /-- Forward embedding `PCTL*(◇,□) → rPCTL*` on implication-free state formulas
  (`main.tex:594`). -/
  theorem PCTLStarState.sat_iff_rEval_eq_top [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) : ∀ (φ : PCTLStarState AP), φ.ImplicationFree → ∀ (s : S),
        φ.Sat M s ↔ φ.rEval M s = TruthVal.v1111
    | .atom _, _, _ => by classical simp [PCTLStarState.Sat, PCTLStarState.rEval]
    | .neg φ, h, s => by
        simp only [PCTLStarState.Sat, PCTLStarState.rEval, TruthVal.rNeg_eq_v1111_iff,
          φ.sat_iff_rEval_eq_top M h s]
    | .and φ₁ φ₂, h, s => by
        simp only [PCTLStarState.Sat, PCTLStarState.rEval, TruthVal.rAnd_eq_v1111_iff,
          φ₁.sat_iff_rEval_eq_top M h.1 s, φ₂.sat_iff_rEval_eq_top M h.2 s]
    | .or φ₁ φ₂, h, s => by
        simp only [PCTLStarState.Sat, PCTLStarState.rEval, TruthVal.rOr_eq_v1111_iff,
          φ₁.sat_iff_rEval_eq_top M h.1 s, φ₂.sat_iff_rEval_eq_top M h.2 s]
    | .imp _ _, h, _ => False.elim h
    | .prob op lam Φ, h, s => by
        classical
        have hset : {π : ℕ → S | TruthVal.v1111 ≤ Φ.rEval M π} = {π | Φ.Sat M π} := by
          ext π
          simp [Φ.sat_iff_rEval_eq_top M h π, TruthVal.v1111_le_iff]
        simp only [PCTLStarState.Sat, PCTLStarState.rEval, TruthVal.supPred_eq_v1111_iff,
          decide_eq_true_eq, hset]

  /-- Forward embedding `PCTL*(◇,□) → rPCTL*` on implication-free path formulas. -/
  theorem PCTLStarPath.sat_iff_rEval_eq_top [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) : ∀ (Φ : PCTLStarPath AP), Φ.ImplicationFree → ∀ (π : ℕ → S),
        Φ.Sat M π ↔ Φ.rEval M π = TruthVal.v1111
    | .state φ, h, π => φ.sat_iff_rEval_eq_top M h (π 0)
    | .neg Φ, h, π => by
        simp only [PCTLStarPath.Sat, PCTLStarPath.rEval, TruthVal.rNeg_eq_v1111_iff,
          Φ.sat_iff_rEval_eq_top M h π]
    | .and Φ₁ Φ₂, h, π => by
        simp only [PCTLStarPath.Sat, PCTLStarPath.rEval, TruthVal.rAnd_eq_v1111_iff,
          Φ₁.sat_iff_rEval_eq_top M h.1 π, Φ₂.sat_iff_rEval_eq_top M h.2 π]
    | .or Φ₁ Φ₂, h, π => by
        simp only [PCTLStarPath.Sat, PCTLStarPath.rEval, TruthVal.rOr_eq_v1111_iff,
          Φ₁.sat_iff_rEval_eq_top M h.1 π, Φ₂.sat_iff_rEval_eq_top M h.2 π]
    | .imp _ _, h, _ => False.elim h
    | .next Φ, h, π => Φ.sat_iff_rEval_eq_top M h (DTMC.shiftPath π)
    | .eventually Φ, h, π => by
        have hiff := PCTLStarPath.le_rEval_eventually_iff M π Φ (t := TruthVal.v1111) (by decide)
        rw [← TruthVal.v1111_le_iff, hiff]
        exact exists_congr fun n => by
          rw [Φ.sat_iff_rEval_eq_top M h (DTMC.suffixPath π n), TruthVal.v1111_le_iff]
    | .always Φ, h, π => by
        have hiff := (PCTLStarPath.le_rEval_always_iff M π Φ).1
        rw [← TruthVal.v1111_le_iff, hiff]
        exact forall_congr' fun n => by
          rw [Φ.sat_iff_rEval_eq_top M h (DTMC.suffixPath π n), TruthVal.v1111_le_iff]
end

/-- Forward direction of Theorem 2 (`thm:rpctlstarexpressiveness`, `main.tex:587-595`):
every `PCTL*(◇,□)` state formula `φ` translates to `φ.elimImp` in `rPCTL*`. -/
theorem theorem2_pctlStar_to_rpctlStar [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (φ : PCTLStarState AP) (s : S) :
    φ.Sat M s ↔ φ.elimImp.rEval M s = TruthVal.v1111 :=
  (φ.sat_elimImp M s).symm.trans (φ.elimImp.sat_iff_rEval_eq_top M φ.elimImp_implicationFree s)

/-! #### Repaired Backward Translation `rPCTL* → PCTL*(◇,□)` (Theorem 2, `main.tex:597-624`) -/

/-- Disjunction of a nonempty list of `PCTL*(◇,□)` state formulas. -/
@[expose] def stateOrList {AP : Type*} (default : PCTLStarState AP) :
    List (PCTLStarState AP) → PCTLStarState AP
  | [] => default
  | [x] => x
  | x :: xs => .or x (stateOrList default xs)

/-- List of truth values `b ∈ 𝔹₄` with `t ≤ b` (for `t ≠ v0000`). -/
@[expose] def truthValsGe : TruthVal → List TruthVal
  | .v1111 => [.v1111]
  | .v0111 => [.v1111, .v0111]
  | .v0011 => [.v1111, .v0111, .v0011]
  | .v0001 => [.v1111, .v0111, .v0011, .v0001]
  | .v0000 => [.v1111, .v0111, .v0011, .v0001, .v0000]

mutual
  /-- Repaired translation `φ ↦ φ_t` from `rPCTL*` state formulas to `PCTL*(◇,□)` state formulas
  (`main.tex:597-624`, repairing `(¬φ)_t = ¬φ_{1111}` at line 607 and
  `(P_{~λ} Φ)_t = ⋁_{b ≥ t} P_{~λ} Φ_b` at line 615 for `{<, ≤, =}`). -/
  @[expose] def PCTLStarState.toPCTLStar {AP : Type*} (p₀ : AP) :
      RPCTLStarState AP → TruthVal → PCTLStarState AP
    | _, .v0000 => .or (.atom p₀) (.neg (.atom p₀))
    | .atom p, _ => .atom p
    | .neg φ, _ => .neg (φ.toPCTLStar p₀ .v1111)
    | .and φ₁ φ₂, t => .and (φ₁.toPCTLStar p₀ t) (φ₂.toPCTLStar p₀ t)
    | .or φ₁ φ₂, t => .or (φ₁.toPCTLStar p₀ t) (φ₂.toPCTLStar p₀ t)
    | .imp φ₁ φ₂, .v1111 =>
        let c1 := .or (φ₂.toPCTLStar p₀ .v1111) (.neg (φ₁.toPCTLStar p₀ .v1111))
        let c2 := .or (φ₂.toPCTLStar p₀ .v0111) (.neg (φ₁.toPCTLStar p₀ .v0111))
        let c3 := .or (φ₂.toPCTLStar p₀ .v0011) (.neg (φ₁.toPCTLStar p₀ .v0011))
        let c4 := .or (φ₂.toPCTLStar p₀ .v0001) (.neg (φ₁.toPCTLStar p₀ .v0001))
        .and c1 (.and c2 (.and c3 c4))
    | .imp φ₁ φ₂, t =>
        let c1 := .or (φ₂.toPCTLStar p₀ .v1111) (.neg (φ₁.toPCTLStar p₀ .v1111))
        let c2 := .or (φ₂.toPCTLStar p₀ .v0111) (.neg (φ₁.toPCTLStar p₀ .v0111))
        let c3 := .or (φ₂.toPCTLStar p₀ .v0011) (.neg (φ₁.toPCTLStar p₀ .v0011))
        let c4 := .or (φ₂.toPCTLStar p₀ .v0001) (.neg (φ₁.toPCTLStar p₀ .v0001))
        .or (.and c1 (.and c2 (.and c3 c4))) (φ₂.toPCTLStar p₀ t)
    | .prob op lam Φ, .v1111 => .prob op lam (Φ.toPCTLStar p₀ .v1111)
    | .prob op lam Φ, .v0111 =>
        .or (.prob op lam (Φ.toPCTLStar p₀ .v1111)) (.prob op lam (Φ.toPCTLStar p₀ .v0111))
    | .prob op lam Φ, .v0011 =>
        .or (.prob op lam (Φ.toPCTLStar p₀ .v1111))
          (.or (.prob op lam (Φ.toPCTLStar p₀ .v0111)) (.prob op lam (Φ.toPCTLStar p₀ .v0011)))
    | .prob op lam Φ, .v0001 =>
        .or (.prob op lam (Φ.toPCTLStar p₀ .v1111))
          (.or (.prob op lam (Φ.toPCTLStar p₀ .v0111))
            (.or (.prob op lam (Φ.toPCTLStar p₀ .v0011)) (.prob op lam (Φ.toPCTLStar p₀ .v0001))))

  /-- Repaired translation `Φ ↦ Φ_t` from `rPCTL*` path formulas to `PCTL*(◇,□)` path formulas. -/
  @[expose] def PCTLStarPath.toPCTLStar {AP : Type*} (p₀ : AP) :
      RPCTLStarPath AP → TruthVal → PCTLStarPath AP
    | _, .v0000 => .state (.or (.atom p₀) (.neg (.atom p₀)))
    | .state φ, t => .state (φ.toPCTLStar p₀ t)
    | .neg Φ, _ => .neg (Φ.toPCTLStar p₀ .v1111)
    | .and Φ₁ Φ₂, t => .and (Φ₁.toPCTLStar p₀ t) (Φ₂.toPCTLStar p₀ t)
    | .or Φ₁ Φ₂, t => .or (Φ₁.toPCTLStar p₀ t) (Φ₂.toPCTLStar p₀ t)
    | .imp Φ₁ Φ₂, .v1111 =>
        let c1 := .or (Φ₂.toPCTLStar p₀ .v1111) (.neg (Φ₁.toPCTLStar p₀ .v1111))
        let c2 := .or (Φ₂.toPCTLStar p₀ .v0111) (.neg (Φ₁.toPCTLStar p₀ .v0111))
        let c3 := .or (Φ₂.toPCTLStar p₀ .v0011) (.neg (Φ₁.toPCTLStar p₀ .v0011))
        let c4 := .or (Φ₂.toPCTLStar p₀ .v0001) (.neg (Φ₁.toPCTLStar p₀ .v0001))
        .and c1 (.and c2 (.and c3 c4))
    | .imp Φ₁ Φ₂, t =>
        let c1 := .or (Φ₂.toPCTLStar p₀ .v1111) (.neg (Φ₁.toPCTLStar p₀ .v1111))
        let c2 := .or (Φ₂.toPCTLStar p₀ .v0111) (.neg (Φ₁.toPCTLStar p₀ .v0111))
        let c3 := .or (Φ₂.toPCTLStar p₀ .v0011) (.neg (Φ₁.toPCTLStar p₀ .v0011))
        let c4 := .or (Φ₂.toPCTLStar p₀ .v0001) (.neg (Φ₁.toPCTLStar p₀ .v0001))
        .or (.and c1 (.and c2 (.and c3 c4))) (Φ₂.toPCTLStar p₀ t)
    | .next Φ, t => .next (Φ.toPCTLStar p₀ t)
    | .eventually Φ, t => .eventually (Φ.toPCTLStar p₀ t)
    | .always Φ, .v1111 => .always (Φ.toPCTLStar p₀ .v1111)
    | .always Φ, .v0111 => .eventually (.always (Φ.toPCTLStar p₀ .v0111))
    | .always Φ, .v0011 => .always (.eventually (Φ.toPCTLStar p₀ .v0011))
    | .always Φ, .v0001 => .eventually (Φ.toPCTLStar p₀ .v0001)
end

private theorem truthVal_le_imp_equiv (a b : TruthVal) :
    a ≤ b ↔
      ((TruthVal.v1111 ≤ b ∨ ¬ TruthVal.v1111 ≤ a) ∧
       (TruthVal.v0111 ≤ b ∨ ¬ TruthVal.v0111 ≤ a) ∧
       (TruthVal.v0011 ≤ b ∨ ¬ TruthVal.v0011 ≤ a) ∧
       (TruthVal.v0001 ≤ b ∨ ¬ TruthVal.v0001 ≤ a)) := by
  cases a <;> cases b <;> decide

mutual
  /-- Correctness of the backward translation `rPCTL* → PCTL*(◇,□)` on state formulas
  (Theorem 2, `main.tex:597-624`). -/
  theorem PCTLStarState.le_rEval_iff_sat_toPCTLStar [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) (p₀ : AP) :
      ∀ (φ : RPCTLStarState AP) (t : TruthVal) (s : S),
        t ≤ φ.rEval M s ↔ (φ.toPCTLStar p₀ t).Sat M s
    | φ, .v0000, s => by
        simp [PCTLStarState.toPCTLStar, PCTLStarState.Sat, TruthVal.v0000_le, em]
    | .atom p, .v0001, s | .atom p, .v0011, s | .atom p, .v0111, s | .atom p, .v1111, s => by
        classical
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval]
        split_ifs with hp
        · exact iff_of_true (by decide) hp
        · exact iff_of_false (by decide) hp
    | .neg φ, .v0001, s | .neg φ, .v0011, s | .neg φ, .v0111, s | .neg φ, .v1111, s => by
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval,
          ← φ.le_rEval_iff_sat_toPCTLStar M p₀ .v1111 s]
        exact TruthVal.le_rNeg_iff (by decide)
    | .and φ₁ φ₂, .v0001, s | .and φ₁ φ₂, .v0011, s | .and φ₁ φ₂, .v0111, s
    | .and φ₁ φ₂, .v1111, s => by
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval,
          TruthVal.le_rAnd_iff,
          φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ s, φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ s]
    | .or φ₁ φ₂, .v0001, s | .or φ₁ φ₂, .v0011, s | .or φ₁ φ₂, .v0111, s
    | .or φ₁ φ₂, .v1111, s => by
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval,
          TruthVal.le_rOr_iff,
          φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ s, φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ s]
    | .imp φ₁ φ₂, .v1111, s => by
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval,
          ← φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ s, ← φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ s]
        rw [TruthVal.v1111_le_iff, TruthVal.rImp_eq_v1111_iff]
        exact truthVal_le_imp_equiv _ _
    | .imp φ₁ φ₂, .v0111, s => by
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval,
          ← φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ s, ← φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ s,
          TruthVal.le_rImp_iff_of_ne_bot (t := .v0111) _ _ (by decide), ← truthVal_le_imp_equiv]
    | .imp φ₁ φ₂, .v0011, s => by
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval,
          ← φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ s, ← φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ s,
          TruthVal.le_rImp_iff_of_ne_bot (t := .v0011) _ _ (by decide), ← truthVal_le_imp_equiv]
    | .imp φ₁ φ₂, .v0001, s => by
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval,
          ← φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ s, ← φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ s,
          TruthVal.le_rImp_iff_of_ne_bot (t := .v0001) _ _ (by decide), ← truthVal_le_imp_equiv]
    | .prob op lam Φ, .v1111, s => by
        classical
        have h1 : {π | (Φ.toPCTLStar p₀ .v1111).Sat M π} = {π | TruthVal.v1111 ≤ Φ.rEval M π} := by
          ext π; exact (Φ.le_rEval_iff_sat_toPCTLStar M p₀ .v1111 π).symm
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval,
          TruthVal.v1111_le_iff, TruthVal.supPred_eq_v1111_iff, decide_eq_true_eq, h1]
    | .prob op lam Φ, .v0111, s => by
        classical
        have hset : ∀ b : TruthVal,
            {π | (Φ.toPCTLStar p₀ b).Sat M π} = {π | b ≤ Φ.rEval M π} := fun b => by
          ext π; exact (Φ.le_rEval_iff_sat_toPCTLStar M p₀ b π).symm
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval, hset]
        rw [TruthVal.le_supPred_iff _ (by decide)]
        constructor
        · rintro ⟨b, htb, hpb⟩
          simp only [decide_eq_true_eq] at hpb
          cases b <;> first | exact absurd htb (by decide) | exact Or.inl hpb | exact Or.inr hpb
        · rintro (h | h)
          · exact ⟨.v1111, by decide, decide_eq_true h⟩
          · exact ⟨.v0111, by decide, decide_eq_true h⟩
    | .prob op lam Φ, .v0011, s => by
        classical
        have hset : ∀ b : TruthVal,
            {π | (Φ.toPCTLStar p₀ b).Sat M π} = {π | b ≤ Φ.rEval M π} := fun b => by
          ext π; exact (Φ.le_rEval_iff_sat_toPCTLStar M p₀ b π).symm
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval, hset]
        rw [TruthVal.le_supPred_iff _ (by decide)]
        constructor
        · rintro ⟨b, htb, hpb⟩
          simp only [decide_eq_true_eq] at hpb
          cases b
          · exact absurd htb (by decide)
          · exact absurd htb (by decide)
          · exact Or.inr (Or.inr hpb)
          · exact Or.inr (Or.inl hpb)
          · exact Or.inl hpb
        · rintro (h | h | h)
          · exact ⟨.v1111, by decide, decide_eq_true h⟩
          · exact ⟨.v0111, by decide, decide_eq_true h⟩
          · exact ⟨.v0011, by decide, decide_eq_true h⟩
    | .prob op lam Φ, .v0001, s => by
        classical
        have hset : ∀ b : TruthVal,
            {π | (Φ.toPCTLStar p₀ b).Sat M π} = {π | b ≤ Φ.rEval M π} := fun b => by
          ext π; exact (Φ.le_rEval_iff_sat_toPCTLStar M p₀ b π).symm
        simp only [PCTLStarState.toPCTLStar, PCTLStarState.Sat, PCTLStarState.rEval, hset]
        rw [TruthVal.le_supPred_iff _ (by decide)]
        constructor
        · rintro ⟨b, htb, hpb⟩
          simp only [decide_eq_true_eq] at hpb
          cases b
          · exact absurd htb (by decide)
          · exact Or.inr (Or.inr (Or.inr hpb))
          · exact Or.inr (Or.inr (Or.inl hpb))
          · exact Or.inr (Or.inl hpb)
          · exact Or.inl hpb
        · rintro (h | h | h | h)
          · exact ⟨.v1111, by decide, decide_eq_true h⟩
          · exact ⟨.v0111, by decide, decide_eq_true h⟩
          · exact ⟨.v0011, by decide, decide_eq_true h⟩
          · exact ⟨.v0001, by decide, decide_eq_true h⟩

  /-- Correctness of the backward translation `rPCTL* → PCTL*(◇,□)` on path formulas. -/
  theorem PCTLStarPath.le_rEval_iff_sat_toPCTLStar [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) (p₀ : AP) :
      ∀ (Φ : RPCTLStarPath AP) (t : TruthVal) (π : ℕ → S),
        t ≤ Φ.rEval M π ↔ (Φ.toPCTLStar p₀ t).Sat M π
    | Φ, .v0000, π => by
        simp [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat, PCTLStarState.Sat, TruthVal.v0000_le, em]
    | .state φ, .v0001, π | .state φ, .v0011, π | .state φ, .v0111, π | .state φ, .v1111, π =>
        φ.le_rEval_iff_sat_toPCTLStar M p₀ _ (π 0)
    | .neg Φ, .v0001, π | .neg Φ, .v0011, π | .neg Φ, .v0111, π | .neg Φ, .v1111, π => by
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat, PCTLStarPath.rEval,
          ← Φ.le_rEval_iff_sat_toPCTLStar M p₀ .v1111 π]
        exact TruthVal.le_rNeg_iff (by decide)
    | .and Φ₁ Φ₂, .v0001, π | .and Φ₁ Φ₂, .v0011, π | .and Φ₁ Φ₂, .v0111, π
    | .and Φ₁ Φ₂, .v1111, π => by
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat, PCTLStarPath.rEval,
          TruthVal.le_rAnd_iff,
          Φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ π, Φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ π]
    | .or Φ₁ Φ₂, .v0001, π | .or Φ₁ Φ₂, .v0011, π | .or Φ₁ Φ₂, .v0111, π
    | .or Φ₁ Φ₂, .v1111, π => by
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat, PCTLStarPath.rEval,
          TruthVal.le_rOr_iff,
          Φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ π, Φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ π]
    | .imp Φ₁ Φ₂, .v1111, π => by
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat, PCTLStarPath.rEval,
          ← Φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ π, ← Φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ π]
        rw [TruthVal.v1111_le_iff, TruthVal.rImp_eq_v1111_iff]
        exact truthVal_le_imp_equiv _ _
    | .imp Φ₁ Φ₂, .v0111, π => by
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat, PCTLStarPath.rEval,
          ← Φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ π, ← Φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ π,
          TruthVal.le_rImp_iff_of_ne_bot (t := .v0111) _ _ (by decide), ← truthVal_le_imp_equiv]
    | .imp Φ₁ Φ₂, .v0011, π => by
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat, PCTLStarPath.rEval,
          ← Φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ π, ← Φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ π,
          TruthVal.le_rImp_iff_of_ne_bot (t := .v0011) _ _ (by decide), ← truthVal_le_imp_equiv]
    | .imp Φ₁ Φ₂, .v0001, π => by
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat, PCTLStarPath.rEval,
          ← Φ₁.le_rEval_iff_sat_toPCTLStar M p₀ _ π, ← Φ₂.le_rEval_iff_sat_toPCTLStar M p₀ _ π,
          TruthVal.le_rImp_iff_of_ne_bot (t := .v0001) _ _ (by decide), ← truthVal_le_imp_equiv]
    | .next Φ, .v0001, π | .next Φ, .v0011, π | .next Φ, .v0111, π | .next Φ, .v1111, π =>
        Φ.le_rEval_iff_sat_toPCTLStar M p₀ _ (DTMC.shiftPath π)
    | .eventually Φ, .v0001, π | .eventually Φ, .v0011, π | .eventually Φ, .v0111, π
    | .eventually Φ, .v1111, π => by
        rw [PCTLStarPath.le_rEval_eventually_iff M π Φ (by decide)]
        exact exists_congr fun n => Φ.le_rEval_iff_sat_toPCTLStar M p₀ _ (DTMC.suffixPath π n)
    | .always Φ, .v1111, π => by
        rw [(PCTLStarPath.le_rEval_always_iff M π Φ).1]
        exact forall_congr' fun n => Φ.le_rEval_iff_sat_toPCTLStar M p₀ .v1111 (DTMC.suffixPath π n)
    | .always Φ, .v0111, π => by
        rw [(PCTLStarPath.le_rEval_always_iff M π Φ).2.1]
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat]
        have hsuf : ∀ m k, DTMC.suffixPath (DTMC.suffixPath π m) k = DTMC.suffixPath π (m + k) := by
          intro m k; ext i; simp [DTMC.suffixPath, Nat.add_assoc]
        constructor
        · rintro ⟨m, hm⟩
          exact ⟨m, fun k => by
            rw [hsuf]
            exact (Φ.le_rEval_iff_sat_toPCTLStar M p₀ .v0111 _).mp
              (hm (m + k) (Nat.le_add_right m k))⟩
        · rintro ⟨m, hm⟩
          refine ⟨m, fun n hn => ?_⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          exact (Φ.le_rEval_iff_sat_toPCTLStar M p₀ .v0111 _).mpr (by simpa [hsuf] using hm k)
    | .always Φ, .v0011, π => by
        rw [(PCTLStarPath.le_rEval_always_iff M π Φ).2.2.1]
        simp only [PCTLStarPath.toPCTLStar, PCTLStarPath.Sat]
        have hsuf : ∀ m k, DTMC.suffixPath (DTMC.suffixPath π m) k = DTMC.suffixPath π (m + k) := by
          intro m k; ext i; simp [DTMC.suffixPath, Nat.add_assoc]
        constructor
        · intro h m
          obtain ⟨n, hnm, hn⟩ := h m
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
          exact ⟨k, by rw [hsuf]; exact (Φ.le_rEval_iff_sat_toPCTLStar M p₀ .v0011 _).mp hn⟩
        · intro h m
          obtain ⟨k, hk⟩ := h m
          exact ⟨m + k, Nat.le_add_right m k,
            (Φ.le_rEval_iff_sat_toPCTLStar M p₀ .v0011 _).mpr (by simpa [hsuf] using hk)⟩
    | .always Φ, .v0001, π => by
        rw [(PCTLStarPath.le_rEval_always_iff M π Φ).2.2.2]
        exact exists_congr fun n => Φ.le_rEval_iff_sat_toPCTLStar M p₀ .v0001 (DTMC.suffixPath π n)
end

/-- Semantic expressiveness of **Theorem 2** (`thm:rpctlstarexpressiveness`, `main.tex:587-624`):
`rPCTL*` and `PCTL*(◇,□)` are equally expressive over all DTMCs (assuming `AP` is nonempty,
matching the tautology `p ∨ ¬p` in `main.tex:600`). -/
theorem theorem2_semantic_expressiveness [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Nonempty AP] :
    (∀ φ : PCTLStarState AP, ∃ ψ : RPCTLStarState AP, ∀ (M : DTMC S AP) (s : S),
      φ.Sat M s ↔ ψ.rEval M s = TruthVal.v1111) ∧
    (∀ (ψ : RPCTLStarState AP) (t : TruthVal), ∃ φ : PCTLStarState AP, ∀ (M : DTMC S AP) (s : S),
      t ≤ ψ.rEval M s ↔ φ.Sat M s) :=
  let ⟨p₀⟩ := ‹Nonempty AP›
  ⟨fun φ => ⟨φ.elimImp, fun M s => theorem2_pctlStar_to_rpctlStar M φ s⟩,
   fun ψ t => ⟨ψ.toPCTLStar p₀ t, fun M s => ψ.le_rEval_iff_sat_toPCTLStar M p₀ t s⟩⟩

end MutualStarProofs

end PCTLStarExpressiveness

/-! ### Examples 1 and 2 (`main.tex:382-396`, `main.tex:573-581`) -/

section Examples

variable {S AP : Type*} [Fintype S] [DecidableEq S]

/-- **Example 1** (`example:rpctl`, `main.tex:382-396`):
for `φ = P_{≥ 9/10}(⊡ a) → P_{≥ 19/20}(⊡ g)`:
1. If `V_M(s, φ) = 1111`, then the guarantee `P_{≥ 19/20}(⊡ g)` attains at least the truth value
   of the assumption `P_{≥ 9/10}(⊡ a)` (covering `1111`, `0111`, `0011`, `0001`).
2. If `V_M(s, φ) = t ≺ 1111`, then the guarantee evaluates to `t` and the assumption evaluates
   to a truth value **strictly larger** than `t` (repairing the prose typo "strictly smaller"
   at `main.tex:394`). -/
theorem example1_robust_assume_guarantee [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (a g : AP) :
    let assum : RPCTLFormula AP := .probAlways .ge (9 / 10) (.atom a)
    let guar : RPCTLFormula AP := .probAlways .ge (19 / 20) (.atom g)
    let φ : RPCTLFormula AP := .imp assum guar
    (φ.rEval M s = TruthVal.v1111 → assum.rEval M s ≤ guar.rEval M s) ∧
    (∀ t : TruthVal, t < TruthVal.v1111 → φ.rEval M s = t →
      guar.rEval M s = t ∧ t < assum.rEval M s) := by
  intro assum guar φ
  constructor
  · intro h
    exact (TruthVal.rImp_eq_v1111_iff _ _).mp h
  · intro t ht hφ
    change TruthVal.rImp (assum.rEval M s) (guar.rEval M s) = t at hφ
    rw [TruthVal.rImp_eq_ite] at hφ
    split_ifs at hφ with hle
    · exact False.elim (ne_of_lt ht hφ.symm)
    · exact ⟨hφ, hφ ▸ not_le.mp hle⟩

/-- **Example 2** (`main.tex:573-581`):
on any single path `π`, `⊡ a → ⊡ g` evaluates to `1111` iff `V_M(π, ⊡ a) ⪯ V_M(π, ⊡ g)`,
and to `t ≺ 1111` iff `V_M(π, ⊡ g) = t` and `t ≺ V_M(π, ⊡ a)` (repairing the swapped roles
in `main.tex:579`). -/
theorem example2_path_assume_guarantee [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (π : ℕ → S) (a g : AP) :
    let boxA : RPCTLStarPath AP := .always (.state (.atom a))
    let boxG : RPCTLStarPath AP := .always (.state (.atom g))
    let Φ : RPCTLStarPath AP := .imp boxA boxG
    (Φ.rEval M π = TruthVal.v1111 ↔ boxA.rEval M π ≤ boxG.rEval M π) ∧
    (∀ t : TruthVal, t < TruthVal.v1111 →
      (Φ.rEval M π = t ↔ boxG.rEval M π = t ∧ t < boxA.rEval M π)) := by
  intro boxA boxG Φ
  refine ⟨TruthVal.rImp_eq_v1111_iff _ _, fun t ht => ?_⟩
  change TruthVal.rImp (boxA.rEval M π) (boxG.rEval M π) = t ↔ _
  rw [TruthVal.rImp_eq_ite]
  split_ifs with hle
  · constructor
    · intro h; exact False.elim (ne_of_lt ht h.symm)
    · rintro ⟨rfl, hlt⟩; exact False.elim (not_lt.mpr hle hlt)
  · constructor
    · intro h; exact ⟨h, h ▸ not_le.mp hle⟩
    · rintro ⟨h, _⟩; exact h

end Examples

/-! ### Public Compiling Counterexamples for `## Formalization Notes` -/

section FormalizationNoteCounterexamples

/-- Concrete 2-state deterministic DTMC: `s₀ → s₁` (prob 1), `s₁ → s₁` (prob 1),
with `ℓ(s₀) = ∅` and `ℓ(s₁) = {0}` (atomic proposition `p = 0 : Fin 1`). -/
@[expose] def twoStateStepDTMC : DTMC (Fin 2) (Fin 1) where
  init := 0
  trans i j := if j = 1 then 1 else 0
  trans_nonneg i j := by split_ifs <;> norm_num
  trans_sum_one i := by simp
  label i := if i = 1 then {0} else ∅

private theorem twoStateStepDTMC_prob_events :
    twoStateStepDTMC.prob 0 (DTMC.SafeEvent {s' : Fin 2 | s' = 1}) = 0 ∧
    twoStateStepDTMC.prob 0 (DTMC.CoBuchiEvent {s' : Fin 2 | s' = 1}) = 1 ∧
    twoStateStepDTMC.prob 0 (DTMC.BuchiEvent {s' : Fin 2 | s' = 1}) = 1 ∧
    twoStateStepDTMC.prob 0 (DTMC.ReachEvent {s' : Fin 2 | s' = 1}) = 1 := by
  have hvalid_det : ∀ π ∈ twoStateStepDTMC.ValidPaths 0, π 0 = 0 ∧ ∀ n ≥ 1, π n = 1 := by
    rintro π ⟨h0, hst⟩
    refine ⟨h0, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk := hst k
    simp only [twoStateStepDTMC] at hk
    by_contra hne
    rw [Nat.add_comm] at hne
    simp [hne] at hk
  have hsafe : twoStateStepDTMC.prob 0 (DTMC.SafeEvent {s' : Fin 2 | s' = 1}) = 0 := by
    rw [← twoStateStepDTMC.prob_inter_validPaths 0]
    have hempty : DTMC.SafeEvent {s' : Fin 2 | s' = 1} ∩ twoStateStepDTMC.ValidPaths 0 = ∅ := by
      ext π; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs hv
      have h0 : π 0 = 1 := hs 0
      have h0' : π 0 = 0 := hv.1
      rw [h0'] at h0; exact absurd h0 (by decide)
    rw [hempty, twoStateStepDTMC.prob_empty]
  have hcb : twoStateStepDTMC.prob 0 (DTMC.CoBuchiEvent {s' : Fin 2 | s' = 1}) = 1 := by
    rw [← twoStateStepDTMC.prob_inter_validPaths 0]
    have hsub : twoStateStepDTMC.ValidPaths 0 ⊆ DTMC.CoBuchiEvent {s' : Fin 2 | s' = 1} :=
      fun π hv => ⟨1, (hvalid_det π hv).2⟩
    rw [Set.inter_eq_right.mpr hsub, twoStateStepDTMC.prob_validPaths]
  have hbuchi : twoStateStepDTMC.prob 0 (DTMC.BuchiEvent {s' : Fin 2 | s' = 1}) = 1 := by
    refine le_antisymm (twoStateStepDTMC.prob_le_one 0 _) ?_
    exact hcb ▸ twoStateStepDTMC.prob_mono 0 (DTMC.coBuchiEvent_subset_buchiEvent _)
  have hreach : twoStateStepDTMC.prob 0 (DTMC.ReachEvent {s' : Fin 2 | s' = 1}) = 1 := by
    refine le_antisymm (twoStateStepDTMC.prob_le_one 0 _) ?_
    exact hbuchi ▸ twoStateStepDTMC.prob_mono 0 (DTMC.buchiEvent_subset_reachEvent _)
  exact ⟨hsafe, hcb, hbuchi, hreach⟩

private lemma twoStateStepDTMC_atom0_bit_set (k : Fin 4) :
    {s' : Fin 2 | (PCTLFormula.rEval twoStateStepDTMC s' (.atom 0)).bit k = true} =
      {s' : Fin 2 | s' = 1} := by
  ext s'
  fin_cases s'
  · have h0 : PCTLFormula.rEval twoStateStepDTMC 0 (.atom 0) = TruthVal.v0000 :=
      PCTLFormula.rEval_atom_of_not_mem twoStateStepDTMC 0 0 (by simp [twoStateStepDTMC])
    simp [h0]
  · have h1 : PCTLFormula.rEval twoStateStepDTMC 1 (.atom 0) = TruthVal.v1111 :=
      PCTLFormula.rEval_atom_of_mem twoStateStepDTMC 1 0 (by simp [twoStateStepDTMC])
    simp [h1]

/-- **Counterexample 1 (`main.tex:361-376`, Section 3 `rPCTL` semantics for `<, ≤, =`)**:
On `twoStateStepDTMC` at state `0`, the literal Section 3 bit-vector formula `literalProbBits`
for `P_{< 1/2}(⊡ p)`, `P_{≤ 1/2}(⊡ p)`, and `P_{= 0}(⊡ p)` yields `(true, false, false, false)`
(`1000 ∉ 𝔹₄`), violating well-definedness into `𝔹₄`. Moreover, Lemma 1 fails for literal bit vectors
because `M, 0 ⊨ P_{< 1/2}(□ p)` holds while `literalProbBits ≠ 1111`. -/
theorem counterexample_rpctl_literalBits_leaves_B4 :
    ∀ pair ∈ [(CompOp.lt, (1 / 2 : ℚ)), (CompOp.le, 1 / 2), (CompOp.eq, 0)],
      let φ : RPCTLFormula (Fin 1) := .probAlways pair.1 pair.2 (.atom 0)
      ¬ TruthVal.IsValidBitVec (PCTLFormula.literalProbBits twoStateStepDTMC 0 φ) ∧
      φ.Sat twoStateStepDTMC 0 ∧
      (∃ k : Fin 4, PCTLFormula.literalProbBits twoStateStepDTMC 0 φ k = false) := by
  have hev := twoStateStepDTMC_prob_events
  have hset := twoStateStepDTMC_atom0_bit_set
  have hsatset : {s' : Fin 2 | PCTLFormula.Sat twoStateStepDTMC s' (.atom 0)} =
      {s' : Fin 2 | s' = 1} := by
    ext s'; fin_cases s' <;> simp [twoStateStepDTMC]
  intro pair hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl
  · refine ⟨fun hv => ?_, ?_, ⟨1, ?_⟩⟩
    · have h0 : PCTLFormula.literalProbBits twoStateStepDTMC 0
          (.probAlways .lt (1 / 2) (.atom 0)) 0 = true := by
        rw [PCTLFormula.literalProbBits_probAlways_zero, hset 0, hev.1]; simp
      have h1 : PCTLFormula.literalProbBits twoStateStepDTMC 0
          (.probAlways .lt (1 / 2) (.atom 0)) 1 = false := by
        rw [Bool.eq_false_iff, ne_eq, PCTLFormula.literalProbBits_probAlways_one, hset 1, hev.2.1]
        simp; norm_num
      have := hv 0 1 (by decide) h0
      rw [h1] at this; exact Bool.false_ne_true this
    · rw [PCTLFormula.sat_probAlways, hsatset, hev.1]; simp
    · rw [Bool.eq_false_iff, ne_eq, PCTLFormula.literalProbBits_probAlways_one, hset 1, hev.2.1]
      simp; norm_num
  · refine ⟨fun hv => ?_, ?_, ⟨1, ?_⟩⟩
    · have h0 : PCTLFormula.literalProbBits twoStateStepDTMC 0
          (.probAlways .le (1 / 2) (.atom 0)) 0 = true := by
        rw [PCTLFormula.literalProbBits_probAlways_zero, hset 0, hev.1]; simp
      have h1 : PCTLFormula.literalProbBits twoStateStepDTMC 0
          (.probAlways .le (1 / 2) (.atom 0)) 1 = false := by
        rw [Bool.eq_false_iff, ne_eq, PCTLFormula.literalProbBits_probAlways_one, hset 1, hev.2.1]
        simp; norm_num
      have := hv 0 1 (by decide) h0
      rw [h1] at this; exact Bool.false_ne_true this
    · rw [PCTLFormula.sat_probAlways, hsatset, hev.1]; simp
    · rw [Bool.eq_false_iff, ne_eq, PCTLFormula.literalProbBits_probAlways_one, hset 1, hev.2.1]
      simp; norm_num
  · refine ⟨fun hv => ?_, ?_, ⟨1, ?_⟩⟩
    · have h0 : PCTLFormula.literalProbBits twoStateStepDTMC 0
          (.probAlways .eq 0 (.atom 0)) 0 = true := by
        rw [PCTLFormula.literalProbBits_probAlways_zero, hset 0, hev.1]; simp
      have h1 : PCTLFormula.literalProbBits twoStateStepDTMC 0
          (.probAlways .eq 0 (.atom 0)) 1 = false := by
        rw [Bool.eq_false_iff, ne_eq, PCTLFormula.literalProbBits_probAlways_one, hset 1, hev.2.1]
        simp
      have := hv 0 1 (by decide) h0
      rw [h1] at this; exact Bool.false_ne_true this
    · rw [PCTLFormula.sat_probAlways, hsatset, hev.1]; simp
    · rw [Bool.eq_false_iff, ne_eq, PCTLFormula.literalProbBits_probAlways_one, hset 1, hev.2.1]
      simp

/-- **Counterexample 2 (`main.tex:537`, empty `max` set in `rPCTL*`)**:
On `twoStateStepDTMC` at state `1` (where `p = 0` holds, so `V(π, p) = 1111` on every valid path),
the set `{b ∈ 𝔹₄ | μ₁({π | V(π, p) ≥ b}) ∼ λ}` is empty for `(>, 1)`, `(<, 1/2)`, `(≤, 1/2)`, and
`(=, 1/2)`. -/
theorem counterexample_rpctlStar_max_set_empty :
    ∀ pair ∈ [(CompOp.gt, (1 : ℚ)), (CompOp.lt, 1 / 2), (CompOp.le, 1 / 2), (CompOp.eq, 1 / 2)],
      {b : TruthVal | pair.1.eval
        (twoStateStepDTMC.prob 1
          {π | b ≤ (PCTLStarPath.state (.atom 0)).rEval twoStateStepDTMC π})
        (pair.2 : ℝ)} = ∅ := by
  have hprob1 : ∀ b : TruthVal,
      twoStateStepDTMC.prob 1
        {π | b ≤ (PCTLStarPath.state (.atom 0)).rEval twoStateStepDTMC π} = 1 := by
    intro b
    rw [← twoStateStepDTMC.prob_inter_validPaths 1]
    have hsub : twoStateStepDTMC.ValidPaths 1 ⊆
        {π | b ≤ (PCTLStarPath.state (.atom 0)).rEval twoStateStepDTMC π} := by
      intro π hv
      simp only [Set.mem_ofPred_eq, PCTLStarPath.rEval, PCTLStarState.rEval, hv.1,
        twoStateStepDTMC, ↓reduceIte, Set.mem_singleton_iff]
      exact TruthVal.le_v1111 b
    rw [Set.inter_eq_right.mpr hsub, twoStateStepDTMC.prob_validPaths]
  intro pair hpair
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hprob1 b]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl <;> simp <;> norm_num

/-- **Counterexample 3 (`main.tex:607`, literal negation rule `(¬φ)_t = ¬φ_t`)**:
On `twoStateStepDTMC` at state `0`, let `φ = P_{≥ 1}(⊡ p)`. Then `V(0, φ) = 0111`, so
`V(0, ¬φ) = 1111 ⪰ 0111`, whereas `M, 0 ⊨ ¬φ_{0111}` is false! -/
theorem counterexample_literal_neg_translation :
    let φ : RPCTLStarState (Fin 1) := .prob .ge 1 (.always (.state (.atom 0)))
    TruthVal.v0111 ≤ (PCTLStarState.neg φ).rEval twoStateStepDTMC 0 ∧
    ¬ (PCTLStarState.neg (φ.toPCTLStar 0 .v0111)).Sat twoStateStepDTMC 0 := by
  intro φ
  have hphi_eq : φ.rEval twoStateStepDTMC 0 = TruthVal.v0111 := by
    have hstar := PCTLFormula.toStar_rEval twoStateStepDTMC 0 (.probAlways .ge 1 (.atom 0))
    change (PCTLFormula.probAlways .ge 1 (.atom 0)).toStar.rEval twoStateStepDTMC 0 = _
    rw [hstar, PCTLFormula.rEval_probAlways]
    have hev := twoStateStepDTMC_prob_events
    have hset := twoStateStepDTMC_atom0_bit_set
    apply TruthVal.ofBits_of_b1
    · dsimp only; rw [hset 0, hev.1]; simp
    · dsimp only; rw [hset 1, hev.2.1]; simp
  constructor
  · simp only [PCTLStarState.rEval, hphi_eq, TruthVal.rNeg_v0111]
    decide
  · simp only [PCTLStarState.Sat, not_not,
      ← φ.le_rEval_iff_sat_toPCTLStar twoStateStepDTMC 0 .v0111 0, hphi_eq]
    exact le_rfl

/-- **Counterexample 4 (`main.tex:615`, literal rule `(P_{~λ} Φ)_t = P_{~λ} Φ_t` for `<`)**:
On `twoStateStepDTMC` at state `0`, let `ψ = P_{< 1/2}(⊡ p)`. Then `V(0, ψ) = 1111 ⪰ 0111`,
whereas `M, 0 ⊨ P_{< 1/2}((⊡ p)_{0111})` is false (since Co-Büchi probability is `1 ≮ 1/2`)! -/
theorem counterexample_literal_prob_translation :
    let Φ : RPCTLStarPath (Fin 1) := .always (.state (.atom 0))
    let ψ : RPCTLStarState (Fin 1) := .prob .lt (1 / 2) Φ
    TruthVal.v0111 ≤ ψ.rEval twoStateStepDTMC 0 ∧
    ¬ (PCTLStarState.prob .lt (1 / 2) (Φ.toPCTLStar 0 .v0111)).Sat twoStateStepDTMC 0 := by
  intro Φ ψ
  have hev := twoStateStepDTMC_prob_events
  have hstar := PCTLFormula.toStar_rEval twoStateStepDTMC 0 (.probAlways .lt (1 / 2) (.atom 0))
  have hset := twoStateStepDTMC_atom0_bit_set
  have hpsi : ψ.rEval twoStateStepDTMC 0 = TruthVal.v1111 := by
    change (PCTLFormula.probAlways .lt (1 / 2) (.atom 0)).toStar.rEval twoStateStepDTMC 0 = _
    rw [hstar, PCTLFormula.rEval_probAlways]
    apply TruthVal.ofBits_of_b0
    dsimp only; rw [hset 0, hev.1]; simp
  constructor
  · rw [hpsi]; exact TruthVal.le_v1111 _
  · simp only [PCTLStarState.Sat, CompOp.eval_lt]
    have hpathset : {π | (Φ.toPCTLStar 0 .v0111).Sat twoStateStepDTMC π} =
        DTMC.CoBuchiEvent {s' : Fin 2 | s' = 1} := by
      ext π
      simp only [Set.mem_ofPred_eq]
      rw [← Φ.le_rEval_iff_sat_toPCTLStar twoStateStepDTMC 0 .v0111 π]
      dsimp only [Φ]
      rw [(PCTLStarPath.le_rEval_always_iff twoStateStepDTMC π _).2.1]
      simp only [DTMC.mem_coBuchiEvent_iff, Set.mem_ofPred_eq, DTMC.suffixPath_apply,
        PCTLStarPath.rEval, PCTLStarState.rEval, twoStateStepDTMC]
      refine exists_congr fun m => forall_congr' fun n => imp_congr_right fun _ => ?_
      by_cases h : π n = 1
      · simp only [Nat.add_zero, h, ↓reduceIte, Set.mem_singleton_iff, iff_true]; decide
      · simp only [Nat.add_zero, h, ↓reduceIte, Set.mem_empty_iff_false, iff_false]; decide
    rw [hpathset, hev.2.1]
    norm_num

/-- **Counterexample 5 (`main.tex:394` & `main.tex:579`, prose direction/role inversions in
Examples 1–2)**:
On a 2-state DTMC where `a` holds everywhere and `g` holds from step 1 onwards,
`φ = P_{≥ 9/10}(⊡ a) → P_{≥ 19/20}(⊡ g)` evaluates to `0111 ≺ 1111`, while the assumption evaluates
to `1111` (NOT strictly smaller than `0111`!). -/
theorem counterexample_examples_prose_inversions :
    let M : DTMC (Fin 2) (Fin 2) := {
      init := 0
      trans := fun _ j => if j = 1 then 1 else 0
      trans_nonneg := fun _ _ => by split_ifs <;> norm_num
      trans_sum_one := fun _ => by simp
      label := fun i => if i = 1 then {0, 1} else {0}
    }
    let assum : RPCTLFormula (Fin 2) := .probAlways .ge (9 / 10) (.atom 0)
    let guar : RPCTLFormula (Fin 2) := .probAlways .ge (19 / 20) (.atom 1)
    let φ : RPCTLFormula (Fin 2) := .imp assum guar
    φ.rEval M 0 = TruthVal.v0111 ∧
    ¬ (assum.rEval M 0 < TruthVal.v0111) := by
  intro M assum guar φ
  have hvalid : ∀ π ∈ M.ValidPaths 0, π 0 = 0 ∧ ∀ n ≥ 1, π n = 1 := by
    rintro π ⟨h0, hst⟩
    refine ⟨h0, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk := hst k
    simp only [M] at hk
    by_contra hne
    rw [Nat.add_comm] at hne
    simp [hne] at hk
  have hassum : assum.rEval M 0 = TruthVal.v1111 := by
    have hset : {s' : Fin 2 | (PCTLFormula.rEval M s' (.atom 0)).bit 0 = true} = Set.univ := by
      ext s'
      have hm : (0 : Fin 2) ∈ M.label s' := by fin_cases s' <;> simp [M]
      simp [PCTLFormula.rEval_atom_of_mem M s' 0 hm]
    have hsafe : M.prob 0 (DTMC.SafeEvent Set.univ) = 1 := by
      rw [DTMC.safeEvent_univ, M.prob_univ]
    dsimp only [assum]
    rw [PCTLFormula.rEval_probAlways]
    apply TruthVal.ofBits_of_b0
    dsimp only; rw [hset, hsafe]; simp; norm_num
  have hguar : guar.rEval M 0 = TruthVal.v0111 := by
    have hset : ∀ k : Fin 4,
        {s' : Fin 2 | (PCTLFormula.rEval M s' (.atom 1)).bit k = true} =
          {s' : Fin 2 | s' = 1} := by
      intro k; ext s'
      fin_cases s'
      · have h0 : (1 : Fin 2) ∉ M.label 0 := by simp [M]
        simp [PCTLFormula.rEval_atom_of_not_mem M 0 1 h0]
      · have h1 : (1 : Fin 2) ∈ M.label 1 := by simp [M]
        simp [PCTLFormula.rEval_atom_of_mem M 1 1 h1]
    have hsafe : M.prob 0 (DTMC.SafeEvent {s' : Fin 2 | s' = 1}) = 0 := by
      rw [← M.prob_inter_validPaths 0]
      have hempty : DTMC.SafeEvent {s' : Fin 2 | s' = 1} ∩ M.ValidPaths 0 = ∅ := by
        ext π; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hs hv; have h0 := hs 0; rw [hv.1] at h0; exact absurd h0 (by decide)
      rw [hempty, M.prob_empty]
    have hcb : M.prob 0 (DTMC.CoBuchiEvent {s' : Fin 2 | s' = 1}) = 1 := by
      rw [← M.prob_inter_validPaths 0]
      have hsub : M.ValidPaths 0 ⊆ DTMC.CoBuchiEvent {s' : Fin 2 | s' = 1} :=
        fun π hv => ⟨1, (hvalid π hv).2⟩
      rw [Set.inter_eq_right.mpr hsub, M.prob_validPaths]
    dsimp only [guar]
    rw [PCTLFormula.rEval_probAlways]
    apply TruthVal.ofBits_of_b1
    · dsimp only; rw [hset 0, hsafe]; simp
    · dsimp only; rw [hset 1, hcb]; simp; norm_num
  constructor
  · simp only [φ, PCTLFormula.rEval_imp, hassum, hguar]
    exact TruthVal.rImp_of_not_le (by decide)
  · rw [hassum]; decide

/-- Syntax-tree node count of a `PCTL*(◇,□)` state formula. -/
@[expose] def PCTLStarState.treeSize {AP : Type*} : PCTLStarState AP → ℕ
  | .atom _ => 1
  | .neg φ => 1 + φ.treeSize
  | .and φ₁ φ₂ => 1 + φ₁.treeSize + φ₂.treeSize
  | .or φ₁ φ₂ => 1 + φ₁.treeSize + φ₂.treeSize
  | .imp φ₁ φ₂ => 1 + φ₁.treeSize + φ₂.treeSize
  | .prob _ _ _ => 1

/-- Depth-`n` right-nested implication chain `p → (p → ... → p)`. -/
@[expose] def impChain (n : ℕ) : RPCTLStarState (Fin 1) :=
  match n with
  | 0 => .atom 0
  | n + 1 => .imp (.atom 0) (impChain n)

/-- **Counterexample 6 (`main.tex:589, 610-611`, exponential unshared syntax-tree blowup)**:
The unshared syntax tree produced by the recursive implication translation of `main.tex:610-611`
has tree size at least `4 ^ n` on the linear-size formula `impChain n` (which has tree size
`2 * n + 1`). Hence polynomial-time computation of the backward translation in Theorem 2 requires
the subformula-shared DAG representation matching `|φ| = |cl(φ)| + max |λ|` (`main.tex:329`). -/
theorem counterexample_impChain_treeSize_exponential (n : ℕ) :
    (impChain n).treeSize = 2 * n + 1 ∧
    4 ^ n ≤ ((impChain n).toPCTLStar 0 TruthVal.v1111).treeSize := by
  have htree : (impChain n).treeSize = 2 * n + 1 := by
    induction n with
    | zero => rfl
    | succ k ih => simp only [impChain, PCTLStarState.treeSize, ih]; omega
  have hexp : ∀ k : ℕ,
      4 ^ k ≤ ((impChain k).toPCTLStar 0 TruthVal.v1111).treeSize ∧
      4 ^ k ≤ ((impChain k).toPCTLStar 0 TruthVal.v0111).treeSize ∧
      4 ^ k ≤ ((impChain k).toPCTLStar 0 TruthVal.v0011).treeSize ∧
      4 ^ k ≤ ((impChain k).toPCTLStar 0 TruthVal.v0001).treeSize := by
    intro k
    induction k with
    | zero => simp [impChain, PCTLStarState.toPCTLStar, PCTLStarState.treeSize]
    | succ m ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have htop : 4 ^ (m + 1) ≤ ((impChain (m + 1)).toPCTLStar 0 TruthVal.v1111).treeSize := by
        simp only [impChain, PCTLStarState.toPCTLStar, PCTLStarState.treeSize, pow_succ]
        omega
      refine ⟨htop, ?_, ?_, ?_⟩
      · simp only [impChain, PCTLStarState.toPCTLStar, PCTLStarState.treeSize] at htop ⊢
        omega
      · simp only [impChain, PCTLStarState.toPCTLStar, PCTLStarState.treeSize] at htop ⊢
        omega
      · simp only [impChain, PCTLStarState.toPCTLStar, PCTLStarState.treeSize] at htop ⊢
        omega
  exact ⟨htree, (hexp n).1⟩

end FormalizationNoteCounterexamples

end Papers.arxiv_2306_05806
