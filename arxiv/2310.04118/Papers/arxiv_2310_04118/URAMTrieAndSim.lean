module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.Complexity
public import Papers.arxiv_2310_04118.FreeConnexSplit

import Mathlib.Tactic.Linarith

/-!
# Semiring Lockstep Simulation, Constant-Disjoint Projection, and Linear-Time Trie Deduplication

Reusable `URAM` infrastructure for the Section 6 and Appendices B–C lower bounds:

1. **Zero-sum-free prime-subsemiring simulation (`RelZSF`,
   `prop_enumeration_of_bool_using_zsf_semiring`)**: lockstep 1-for-1 simulation of any `URAM`
   program with `ops.extraBin = []` over a nontrivial semiring `K` with
   `HasZeroSumFreePrimeSubsemiring K` on `URAMOps.standard BoolSemiring`.
2. **Constant-disjoint CQ projection (`prop_ineq_enum_implies_relational_enum`)**:
   Reduces `Eval(Qrel, Voc, 𝔹)` to `Eval(Q, Voc, 𝔹)` in `CDoLin` by scanning the maximum active
   domain value `M`, assigning `M` to covered-inequality constants and `1` to all other constants.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Lockstep `RelZSF` Simulation (`prop:enumeration-of-bool-using-zsf-semiring`) -/

section ZSFSim

/-- Lift a `BoolSemiring` database into any `CommSemiring K` via `BoolSemiring.toSemiring K`. -/
@[expose] public noncomputable def Database.liftBool {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database BoolSemiring Voc) (K : Type*) [CommSemiring K] : Database K Voc where
  relVal r hr :=
    Finsupp.onFinset (db.relVal r hr).support
      (fun d => BoolSemiring.toSemiring K (db.relVal r hr d))
      (fun d hd => by
        by_contra h
        rw [Finsupp.mem_support_iff, not_not] at h
        simp [h, BoolSemiring.toSemiring_eq] at hd)
  constVal := db.constVal
  constVal_one := db.constVal_one

public theorem Database.liftBool_apply {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database BoolSemiring Voc) (K : Type*) [CommSemiring K]
    (r : R) (hr : r ∈ Voc.rels) (d : Fin (arity r) → ℕ+) :
    (db.liftBool K).relVal r hr d = BoolSemiring.toSemiring K (db.relVal r hr d) := rfl

public theorem Database.liftBool_support {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database BoolSemiring Voc) {K : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) (r : R) (hr : r ∈ Voc.rels) :
    ((db.liftBool K).relVal r hr).support = (db.relVal r hr).support := by
  have h10 : (1 : K) ≠ 0 := by
    have h := (hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero.mp hzsf) 1 one_ne_zero
    rw [Nat.cast_one] at h; exact h
  ext d
  simp only [Finsupp.mem_support_iff, Database.liftBool_apply]
  rcases BoolSemiring.eq_zero_or_eq_one (db.relVal r hr d) with h | h <;>
    simp [h, BoolSemiring.toSemiring_eq, h10]

public theorem Database.liftBool_size {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database BoolSemiring Voc) {K : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) :
    (db.liftBool K).size = db.size := by
  rw [Database.size_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [Database.liftBool_support db hzsf r.1 r.2]

public theorem Database.liftBool_maxVal {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database BoolSemiring Voc) {K : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) :
    (db.liftBool K).maxVal = db.maxVal := by
  rw [Database.maxVal_eq, Database.maxVal_eq]
  congr 1
  apply congrArg (fun f => Finset.fold max 1 f Voc.rels.attach)
  funext r
  rw [Database.liftBool_support db hzsf r.1 r.2]

/-- Evaluating any safe formula `φ` on `db.liftBool K` yields `(n : K)` for some `n : ℕ` with
`n ≠ 0 ↔ φ.eval db ν = 1`. -/
public theorem FOFormula.eval_liftBool {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {K : Type*} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    (db : Database BoolSemiring Voc) :
    ∀ (φ : FOFormula arity C), φ.IsSafe → ∀ (ν : Var → ℕ+),
      ∃ n : ℕ, φ.eval (db.liftBool K) ν = (n : K) ∧ (φ.eval db ν = 1 ↔ n ≠ 0)
  | .rel r args, _, ν => by
    by_cases hr : r ∈ Voc.rels
    · simp only [FOFormula.eval, hr, ↓reduceDIte, Database.liftBool_apply]
      rcases BoolSemiring.eq_zero_or_eq_one (db.relVal r hr (ν ∘ args)) with h | h
      · exact ⟨0, by simp [h, BoolSemiring.toSemiring], by simp [h]⟩
      · exact ⟨1, by simp [h, BoolSemiring.toSemiring], by simp [h]⟩
    · exact ⟨0, by simp [FOFormula.eval, hr], by simp [FOFormula.eval, hr]⟩
  | .le x c, _, ν => by
    by_cases hc : c ∈ Voc.consts
    · by_cases hle : ν x ≤ db.constVal c hc
      · exact ⟨1, by simp [FOFormula.eval, hc, hle, Database.liftBool],
          by simp [FOFormula.eval, hc, hle]⟩
      · exact ⟨0, by simp [FOFormula.eval, hc, hle, Database.liftBool],
          by simp [FOFormula.eval, hc, hle]⟩
    · exact ⟨0, by simp [FOFormula.eval, hc], by simp [FOFormula.eval, hc]⟩
  | .and φ₁ φ₂, hs, ν => by
    rcases FOFormula.eval_liftBool hzsf db φ₁ hs.1 ν with ⟨n₁, hK₁, hB₁⟩
    rcases FOFormula.eval_liftBool hzsf db φ₂ hs.2 ν with ⟨n₂, hK₂, hB₂⟩
    refine ⟨n₁ * n₂, ?_, ?_⟩
    · simp only [FOFormula.eval, hK₁, hK₂, Nat.cast_mul]
    · simp only [FOFormula.eval]
      rcases BoolSemiring.eq_zero_or_eq_one (φ₁.eval db ν) with h1 | h1 <;>
        rcases BoolSemiring.eq_zero_or_eq_one (φ₂.eval db ν) with h2 | h2
      · simp only [h1, h2, mul_zero, zero_ne_one, false_iff, ne_eq, not_not] at hB₁ hB₂ ⊢
        simp [hB₁]
      · simp only [h1, h2, zero_mul, zero_ne_one, false_iff, true_iff, ne_eq, not_not] at hB₁ hB₂ ⊢
        simp [hB₁]
      · simp only [h1, h2, mul_zero, zero_ne_one, false_iff, true_iff, ne_eq, not_not] at hB₁ hB₂ ⊢
        simp [hB₂]
      · simp only [h1, h2, one_mul, true_iff, ne_eq, Nat.mul_eq_zero, not_or] at hB₁ hB₂ ⊢
        exact ⟨hB₁, hB₂⟩
  | .or φ₁ φ₂, hs, ν => by
    rcases FOFormula.eval_liftBool hzsf db φ₁ hs.1 ν with ⟨n₁, hK₁, hB₁⟩
    rcases FOFormula.eval_liftBool hzsf db φ₂ hs.2.1 ν with ⟨n₂, hK₂, hB₂⟩
    refine ⟨n₁ + n₂, ?_, ?_⟩
    · simp only [FOFormula.eval, hK₁, hK₂, Nat.cast_add]
    · simp only [FOFormula.eval]
      rcases BoolSemiring.eq_zero_or_eq_one (φ₁.eval db ν) with h1 | h1 <;>
        rcases BoolSemiring.eq_zero_or_eq_one (φ₂.eval db ν) with h2 | h2
      · simp [h1, h2] at hB₁ hB₂ ⊢; omega
      · simp [h1, h2] at hB₁ hB₂ ⊢; omega
      · simp [h1, h2] at hB₁ hB₂ ⊢; omega
      · have h11 : (1 : BoolSemiring) + 1 = 1 := rfl
        simp [h1, h2, h11] at hB₁ hB₂ ⊢; omega
  | .ex x φ, hs, ν => by
    classical
    have hsφ : φ.IsSafe := hs
    by_cases hx : x ∈ φ.freeVars
    · have hex_n : ∀ d : Fin db.maxVal, ∃ n : ℕ,
          φ.eval (db.liftBool K) (Function.update ν x ⟨d.val + 1, Nat.succ_pos _⟩) = (n : K) ∧
          (φ.eval db (Function.update ν x ⟨d.val + 1, Nat.succ_pos _⟩) = 1 ↔ n ≠ 0) :=
        fun d => FOFormula.eval_liftBool hzsf db φ hsφ _
      choose nf hnfK hnfB using hex_n
      refine ⟨∑ d : Fin db.maxVal, nf d, ?_, ?_⟩
      · rw [FOFormula.eval_ex_eq_sum (db.liftBool K) hsφ hx ν, Database.liftBool_maxVal db hzsf]
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun d _ => hnfK d
      · rw [FOFormula.eval_ex_eq_sum db hsφ hx ν, ← BoolSemiring.ne_zero_iff_eq_one,
          BoolSemiring.sum_ne_zero_iff]
        constructor
        · rintro ⟨d, _, hne⟩
          have hnd : nf d ≠ 0 := (hnfB d).mp ((BoolSemiring.ne_zero_iff_eq_one _).mp hne)
          intro hsum0
          exact hnd ((Finset.sum_eq_zero_iff.mp hsum0) d (Finset.mem_univ d))
        · intro hsum_ne
          have hex : ∃ d : Fin db.maxVal, nf d ≠ 0 := by
            by_contra hall; push Not at hall
            exact hsum_ne (Finset.sum_eq_zero fun d _ => hall d)
          rcases hex with ⟨d, hnd⟩
          exact ⟨d, Finset.mem_univ d, (BoolSemiring.ne_zero_iff_eq_one _).mpr ((hnfB d).mpr hnd)⟩
    · rcases FOFormula.eval_liftBool hzsf db φ hsφ ν with ⟨n, hK, hB⟩
      refine ⟨n, ?_, ?_⟩
      · simp only [
        FOFormula.eval_ex, hx, ↓reduceIte, hK]
      · simp only [
        FOFormula.eval_ex, hx, ↓reduceIte, hB]

/-- Lockstep simulation relation between a `BoolSemiring` `URAMState` and a `K` `URAMState`
(where `K` has a zero-sum-free prime subsemiring): `nReg` and `nMem` agree identically, and every
`K`-register / `K`-cell holds `(n : K)` for some `n : ℕ` with `n ≠ 0 ↔ boolCell = 1`. -/
@[expose] public def RelZSF {K : Type*} [CommSemiring K]
    (σB : URAMState BoolSemiring) (σK : URAMState K) : Prop :=
  σB.nReg = σK.nReg ∧
  σB.nMem = σK.nMem ∧
  (∀ r, ∃ n : ℕ, σK.kReg r = (n : K) ∧ (σB.kReg r = 1 ↔ n ≠ 0)) ∧
  (∀ b a, ∃ n : ℕ, σK.kMem b a = (n : K) ∧ (σB.kMem b a = 1 ↔ n ≠ 0))

/-- Single-step lockstep simulation under `RelZSF` when `ops.extraBin = []`. -/
public theorem RelZSF.step {K : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) (ops : URAMOps K) (hextra : ops.extraBin = [])
    {i : URAMInstr} (hval : i.Valid ops) {σB : URAMState BoolSemiring} {σK : URAMState K}
    (hrel : RelZSF σB σK) :
    i.Valid (URAMOps.standard BoolSemiring) ∧
    RelZSF (i.step (URAMOps.standard BoolSemiring) σB) (i.step ops σK) := by
  have hnat := hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero.mp hzsf
  rcases hrel with ⟨hnR, hnM, hkR, hkM⟩
  cases i with
  | nConst d v =>
    exact ⟨trivial, by simp [URAMInstr.step_eq, URAMState.setNReg_eq, hnR], hnM, hkR, hkM⟩
  | nCopy d s =>
    exact ⟨trivial, by simp [URAMInstr.step_eq, URAMState.setNReg_eq, hnR], hnM, hkR, hkM⟩
  | nBin op d r₁ r₂ =>
    exact ⟨trivial, by simp [URAMInstr.step_eq, URAMState.setNReg_eq, hnR], hnM, hkR, hkM⟩
  | nLoad d b idx =>
    exact ⟨trivial, by simp [URAMInstr.step_eq, URAMState.setNReg_eq, hnR, hnM], hnM, hkR, hkM⟩
  | nStore b idx val =>
    exact ⟨trivial, hnR, by simp [URAMInstr.step_eq, URAMState.setNMem_eq, hnR, hnM], hkR, hkM⟩
  | kZero d =>
    refine ⟨trivial, hnR, hnM, fun r => ?_, hkM⟩
    by_cases hr : r = d
    · subst hr; exact ⟨0, by simp [URAMInstr.step_eq, URAMState.setKReg_eq],
        by simp [URAMInstr.step_eq, URAMState.setKReg_eq]⟩
    · simpa [URAMInstr.step_eq, URAMState.setKReg_eq, hr] using hkR r
  | kOne d =>
    refine ⟨trivial, hnR, hnM, fun r => ?_, hkM⟩
    by_cases hr : r = d
    · subst hr; exact ⟨1, by simp [URAMInstr.step_eq, URAMState.setKReg_eq],
        by simp [URAMInstr.step_eq, URAMState.setKReg_eq]⟩
    · simpa [URAMInstr.step_eq, URAMState.setKReg_eq, hr] using hkR r
  | kCopy d s =>
    refine ⟨trivial, hnR, hnM, fun r => ?_, hkM⟩
    by_cases hr : r = d
    · subst hr; simpa [URAMInstr.step_eq, URAMState.setKReg_eq] using hkR s
    · simpa [URAMInstr.step_eq, URAMState.setKReg_eq, hr] using hkR r
  | kAdd d r₁ r₂ =>
    refine ⟨trivial, hnR, hnM, fun r => ?_, hkM⟩
    by_cases hr : r = d
    · subst hr
      rcases hkR r₁ with ⟨n₁, hK₁, hB₁⟩
      rcases hkR r₂ with ⟨n₂, hK₂, hB₂⟩
      refine ⟨n₁ + n₂, by simp [URAMInstr.step_eq, URAMState.setKReg_eq, hK₁, hK₂], ?_⟩
      simp only [URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self]
      rcases BoolSemiring.eq_zero_or_eq_one (σB.kReg r₁) with h1 | h1 <;>
        rcases BoolSemiring.eq_zero_or_eq_one (σB.kReg r₂) with h2 | h2
      · simp [h1, h2] at hB₁ hB₂ ⊢; omega
      · simp [h1, h2] at hB₁ hB₂ ⊢; omega
      · simp [h1, h2] at hB₁ hB₂ ⊢; omega
      · have h11 : (1 : BoolSemiring) + 1 = 1 := rfl
        simp [h1, h2, h11] at hB₁ hB₂ ⊢; omega
    · simpa [URAMInstr.step_eq, URAMState.setKReg_eq, hr] using hkR r
  | kMul d r₁ r₂ =>
    refine ⟨trivial, hnR, hnM, fun r => ?_, hkM⟩
    by_cases hr : r = d
    · subst hr
      rcases hkR r₁ with ⟨n₁, hK₁, hB₁⟩
      rcases hkR r₂ with ⟨n₂, hK₂, hB₂⟩
      refine ⟨n₁ * n₂, by simp [URAMInstr.step_eq, URAMState.setKReg_eq, hK₁, hK₂], ?_⟩
      simp only [URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self]
      rcases BoolSemiring.eq_zero_or_eq_one (σB.kReg r₁) with h1 | h1 <;>
        rcases BoolSemiring.eq_zero_or_eq_one (σB.kReg r₂) with h2 | h2
      · simp only [h1, h2, mul_zero, zero_ne_one, false_iff, ne_eq, not_not] at hB₁ hB₂ ⊢
        simp [hB₁]
      · simp only [h1, h2, zero_mul, zero_ne_one, false_iff, true_iff, ne_eq, not_not] at hB₁ hB₂ ⊢
        simp [hB₁]
      · simp only [h1, h2, mul_zero, zero_ne_one, false_iff, true_iff, ne_eq, not_not] at hB₁ hB₂ ⊢
        simp [hB₂]
      · simp only [h1, h2, one_mul, true_iff, ne_eq, Nat.mul_eq_zero, not_or] at hB₁ hB₂ ⊢
        exact ⟨hB₁, hB₂⟩
    · simpa [URAMInstr.step_eq, URAMState.setKReg_eq, hr] using hkR r
  | kIsZero nd ks =>
    rcases hkR ks with ⟨n, hK, hB⟩
    have hiff : σB.kReg ks = 0 ↔ σK.kReg ks = 0 := by
      rw [hK]
      constructor
      · intro h0
        have hne1 : σB.kReg ks ≠ 1 := by rw [h0]; exact zero_ne_one
        have hn0 : n = 0 := by by_contra h; exact hne1 (hB.mpr h)
        simp [hn0]
      · intro h0
        have hn0 : n = 0 := by by_contra h; exact hnat n h h0
        rcases BoolSemiring.eq_zero_or_eq_one (σB.kReg ks) with hb | hb
        · exact hb
        · exact absurd hn0 (hB.mp hb)
    refine ⟨trivial, ?_, hnM, hkR, hkM⟩
    funext r
    simp only [URAMInstr.step_eq, URAMState.setNReg_eq, hnR]
    by_cases h0 : σK.kReg ks = 0
    · simp [h0, hiff.mpr h0]
    · have h0B : σB.kReg ks ≠ 0 := fun h => h0 (hiff.mp h)
      simp [h0, h0B]
  | kLoad d b idx =>
    refine ⟨trivial, hnR, hnM, fun r => ?_, hkM⟩
    by_cases hr : r = d
    · subst hr; simpa [URAMInstr.step_eq, URAMState.setKReg_eq, hnR] using hkM b (σK.nReg idx)
    · simpa [URAMInstr.step_eq, URAMState.setKReg_eq, hr] using hkR r
  | kStore b idx val =>
    refine ⟨trivial, hnR, hnM, hkR, fun b' a' => ?_⟩
    by_cases hb : b' = b
    · subst hb
      by_cases ha : a' = σK.nReg idx
      · subst ha; simpa [URAMInstr.step_eq, URAMState.setKMem_eq, hnR] using hkR val
      · simpa [URAMInstr.step_eq, URAMState.setKMem_eq, hnR, ha] using hkM b' a'
    · simpa [URAMInstr.step_eq, URAMState.setKMem_eq, hb] using hkM b' a'
  | kNatCast kd ns =>
    refine ⟨rfl, hnR, hnM, fun r => ?_, hkM⟩
    by_cases hr : r = kd
    · subst hr
      refine ⟨σK.nReg ns, by simp [URAMInstr.step_eq, URAMState.setKReg_eq], ?_⟩
      simp only [URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self, hnR]
      by_cases h0 : σK.nReg ns = 0
      · simp [h0]
      · simp [h0, BoolSemiring.natCast_eq_one h0]
    · simpa [URAMInstr.step_eq, URAMState.setKReg_eq, hr] using hkR r
  | kExtra idx _ _ _ =>
    simp [URAMInstr.Valid_eq, hextra] at hval

/-- Any `URAMStmt` valid for `ops` with `ops.extraBin = []` is valid for
`URAMOps.standard BoolSemiring`. -/
public theorem URAMStmt.valid_to_bool {K : Type*} [CommSemiring K]
    (ops : URAMOps K) (hextra : ops.extraBin = []) {s : URAMStmt}
    (h : s.Valid ops) : s.Valid (URAMOps.standard BoolSemiring) := by
  induction s with
  | skip => trivial
  | instr i =>
    cases i with
    | kNatCast _ _ => rfl
    | kExtra _ _ _ _ => simp [URAMInstr.Valid_eq, hextra] at h
    | _ => trivial
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ifnz _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | whileNz _ _ ih => exact ih h

/-- Multi-step lockstep `URAMExec` simulation under `RelZSF`. -/
public theorem RelZSF.exec {K : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) (ops : URAMOps K) (hextra : ops.extraBin = [])
    {s : URAMStmt} {σK σK' : URAMState K} {t : ℕ}
    (hex : URAMExec ops s σK σK' t) (hval : s.Valid ops)
    {σB : URAMState BoolSemiring} (hrel : RelZSF σB σK) :
    ∃ σB', URAMExec (URAMOps.standard BoolSemiring) s σB σB' t ∧ RelZSF σB' σK' := by
  induction hex generalizing σB with
  | skip => exact ⟨σB, .skip _, hrel⟩
  | instr i _ =>
    exact ⟨i.step (URAMOps.standard BoolSemiring) σB, .instr _ _,
      (RelZSF.step hzsf ops hextra hval hrel).2⟩
  | seq _ _ ih1 ih2 =>
    rcases ih1 hval.1 hrel with ⟨σB₁, hex1, hrel1⟩
    rcases ih2 hval.2 hrel1 with ⟨σB₂, hex2, hrel2⟩
    exact ⟨σB₂, .seq hex1 hex2, hrel2⟩
  | ifnz_true hnz _ ih =>
    rcases ih hval.1 hrel with ⟨σB', hex', hrel'⟩
    exact ⟨σB', .ifnz_true (by rw [hrel.1]; exact hnz) hex', hrel'⟩
  | ifnz_false hz _ ih =>
    rcases ih hval.2 hrel with ⟨σB', hex', hrel'⟩
    exact ⟨σB', .ifnz_false (by rw [hrel.1]; exact hz) hex', hrel'⟩
  | while_false hz =>
    exact ⟨σB, .while_false (by rw [hrel.1]; exact hz), hrel⟩
  | while_true hnz _ _ ih1 ih2 =>
    rcases ih1 hval hrel with ⟨σB₁, hex1, hrel1⟩
    rcases ih2 hval hrel1 with ⟨σB₂, hex2, hrel2⟩
    exact ⟨σB₂, .while_true (by rw [hrel.1]; exact hnz) hex1 hex2, hrel2⟩

/-- Lockstep simulation of `EnumTrace` under `RelZSF`. -/
public theorem RelZSF.enumTrace {K : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) (ops : URAMOps K) (hextra : ops.extraBin = [])
    {outAr : ℕ} {next : URAMStmt} (hval : next.Valid ops)
    {doneReg : ℕ} {outRegs : Fin outAr → ℕ} {outKReg delayBound : ℕ}
    {σK : URAMState K} {outsK : List ((Fin outAr → ℕ+) × K)}
    (htr : EnumTrace ops next doneReg outRegs outKReg delayBound σK outsK)
    {σB : URAMState BoolSemiring} (hrel : RelZSF σB σK) :
    ∃ (outsB : List ((Fin outAr → ℕ+) × BoolSemiring)) (hlen : outsB.length = outsK.length),
      EnumTrace (URAMOps.standard BoolSemiring) next doneReg outRegs outKReg delayBound σB outsB ∧
      ∀ idx : Fin outsK.length,
        (outsB[idx.val]'(by rw [hlen]; exact idx.isLt)).1 = outsK[idx].1 ∧
        ((outsB[idx.val]'(by rw [hlen]; exact idx.isLt)).2 = 1 ↔ outsK[idx].2 ≠ 0) := by
  have hnat := hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero.mp hzsf
  induction htr generalizing σB with
  | stop hex ht hdone =>
    rcases RelZSF.exec hzsf ops hextra hex hval hrel with ⟨σB', hexB, hrel'⟩
    exact ⟨[], rfl, .stop hexB ht (by rw [hrel'.1]; exact hdone), fun idx => nomatch idx⟩
  | @emit σ σ' t rest hex ht hnot hpos _ ih =>
    rcases RelZSF.exec hzsf ops hextra hex hval hrel with ⟨σB', hexB, hrel'⟩
    rcases ih hrel' with ⟨restB, hlen, htrB, hidx⟩
    have hposB : ∀ j : Fin outAr, 0 < σB'.nReg (outRegs j) := fun j => by
      rw [hrel'.1]; exact hpos j
    refine ⟨(fun j => ⟨σB'.nReg (outRegs j), hposB j⟩, σB'.kReg outKReg) :: restB,
      by simp [hlen], .emit hexB ht (by rw [hrel'.1]; exact hnot) hposB htrB, fun idx => ?_⟩
    rcases idx with ⟨k, hk⟩
    cases k with
    | zero =>
      refine ⟨funext fun j => PNat.eq (congrFun hrel'.1 (outRegs j)), ?_⟩
      rcases hrel'.2.2.1 outKReg with ⟨n, hK, hB⟩
      change σB'.kReg outKReg = 1 ↔ σ'.kReg outKReg ≠ 0
      rw [hB, hK]
      exact ⟨fun hn => hnat n hn, fun hK0 hn0 => hK0 (by simp [hn0])⟩
    | succ k' =>
      exact hidx ⟨k', Nat.lt_of_succ_lt_succ hk⟩

/-- **Proposition (`prop:enumeration-of-bool-using-zsf-semiring`)**: Let `K` be any nontrivial
commutative semiring whose prime subsemiring is zero-sum-free (`HasZeroSumFreePrimeSubsemiring K`),
and let `ops : URAMOps K` have `ops.extraBin = []`. If `Eval(Q, Voc, K) ∈ CDoLin` over `ops`, then
`Eval(Q, Voc, 𝔹) ∈ CDoLin` over `URAMOps.standard BoolSemiring`. -/
public theorem prop_enumeration_of_bool_using_zsf_semiring
    {K R C : Type} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (hextra : ops.extraBin = [])
    (L : VocLayout Voc) (Q : CQ arity C Voc)
    (hK : CQEvalInCDOLIN ops L Q) :
    CQEvalInCDOLIN (URAMOps.standard BoolSemiring) L Q := by
  have hnat := hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero.mp hzsf
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  rcases hK with ⟨A, C_p, C_d, hA⟩
  refine ⟨{
    preproc := A.preproc
    next := A.next
    preproc_valid := URAMStmt.valid_to_bool ops hextra A.preproc_valid
    next_valid := URAMStmt.valid_to_bool ops hextra A.next_valid
    doneReg := A.doneReg
    outRegs := A.outRegs
    outKReg := A.outKReg }, C_p, C_d, fun db σB hEncB => ?_⟩
  rcases hEncB with ⟨hnR, hkR, hhi, hconsts, hrels⟩
  let dbK : Database K Voc := db.liftBool K
  let σK : URAMState K := {
    nReg := σB.nReg
    kReg := fun r => BoolSemiring.toSemiring K (σB.kReg r)
    nMem := σB.nMem
    kMem := fun b a => BoolSemiring.toSemiring K (σB.kMem b a)
  }
  have hrel0 : RelZSF σB σK := by
    refine ⟨rfl, rfl, fun r => ?_, fun b a => ?_⟩
    · rcases BoolSemiring.eq_zero_or_eq_one (σB.kReg r) with h | h
      · exact ⟨0, by simp [σK, h, BoolSemiring.toSemiring_eq], by simp [h]⟩
      · exact ⟨1, by simp [σK, h, BoolSemiring.toSemiring_eq], by simp [h]⟩
    · rcases BoolSemiring.eq_zero_or_eq_one (σB.kMem b a) with h | h
      · exact ⟨0, by simp [σK, h, BoolSemiring.toSemiring_eq], by simp [h]⟩
      · exact ⟨1, by simp [σK, h, BoolSemiring.toSemiring_eq], by simp [h]⟩
  have hEncK : (Database.sparseEncoding L).Encodes dbK σK := by
    refine ⟨hnR, fun r => by simp [σK, hkR r, BoolSemiring.toSemiring_eq],
      fun b hb a => ⟨(hhi b hb a).1, by simp [σK, (hhi b hb a).2, BoolSemiring.toSemiring_eq]⟩,
      hconsts, fun ri => ?_⟩
    rcases hrels ri with ⟨ts, hnd, hmem, hlen, hcell⟩
    let hr : L.rels[ri] ∈ Voc.rels := (L.rels_mem _).mp (List.getElem_mem ri.isLt)
    refine ⟨ts, hnd, fun d => ?_, hlen, fun t => ⟨?_, (hcell t).2⟩⟩
    · dsimp only [dbK]
      rw [Database.liftBool_apply, hmem]
      change db.relVal L.rels[ri] hr d ≠ 0 ↔
        BoolSemiring.toSemiring K (db.relVal L.rels[ri] hr d) ≠ 0
      generalize db.relVal L.rels[ri] hr d = x
      rcases BoolSemiring.eq_zero_or_eq_one x with rfl | rfl
      · simp [BoolSemiring.toSemiring_eq]
      · simp [BoolSemiring.toSemiring_eq, h10]
    · change BoolSemiring.toSemiring K (σB.kMem (10 + ri.val) t.val) =
        BoolSemiring.toSemiring K (db.relVal L.rels[ri] hr ts[t])
      rw [(hcell t).1]
  rcases hA dbK σK hEncK with ⟨σK₀, t_p, outsK, hexK, htp, htrK, hndK, hiffK⟩
  rcases RelZSF.exec hzsf ops hextra hexK A.preproc_valid hrel0 with ⟨σB₀, hexB, hrel₀⟩
  rcases RelZSF.enumTrace hzsf ops hextra A.next_valid htrK hrel₀ with
    ⟨outsB, hlenB, htrB, hidxB⟩
  have heval_iff : ∀ d : Fin (arity Q.head) → ℕ+,
      Q.toFOQuery.evalHead dbK d ≠ 0 ↔ Q.toFOQuery.evalHead db d = 1 := fun d => by
    rw [FOQuery.evalHead_apply Q.toFOQuery dbK d, FOQuery.evalHead_apply Q.toFOQuery db d]
    split_ifs with htm
    · rcases FOFormula.eval_liftBool hzsf db Q.toFOQuery.body Q.toFOQuery.safe
          (valuationOfTuple Q.toFOQuery.headVars d) with ⟨n, hK_eq, hB_iff⟩
      rw [hK_eq, hB_iff]
      exact ⟨fun h hn0 => h (by simp [hn0]), fun hn => hnat n hn⟩
    · simp
  have hndB : outsB.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i₁ i₂ heq
    have h1' : i₁.val < outsK.length := hlenB ▸ i₁.isLt
    have h2' : i₂.val < outsK.length := hlenB ▸ i₂.isLt
    have hfst : outsK[i₁.val].1 = outsK[i₂.val].1 := by
      have a1 := (hidxB ⟨i₁.val, h1'⟩).1
      have a2 := (hidxB ⟨i₂.val, h2'⟩).1
      have hheq := congrArg Prod.fst heq
      exact a1.symm.trans (hheq.trans a2)
    have hmem1 := (hiffK outsK[i₁.val]).mp (List.getElem_mem h1')
    have hmem2 := (hiffK outsK[i₂.val]).mp (List.getElem_mem h2')
    have hsnd : outsK[i₁.val].2 = outsK[i₂.val].2 := by
      rw [← hmem1.1, ← hmem2.1, hfst]
    have hpair : outsK[i₁.val] = outsK[i₂.val] := Prod.ext hfst hsnd
    have hfin := (List.nodup_iff_injective_getElem.mp hndK)
      (a₁ := ⟨i₁.val, h1'⟩) (a₂ := ⟨i₂.val, h2'⟩) hpair
    exact Fin.ext (Fin.mk.inj hfin)
  have htpB : t_p ≤ C_p * ((Database.sparseEncoding L).size db + 1) := by
    dsimp only [Database.sparseEncoding_size, dbK] at htp ⊢
    rwa [Database.liftBool_size db hzsf] at htp
  have htrB' : EnumTrace (URAMOps.standard BoolSemiring) A.next A.doneReg A.outRegs A.outKReg
      (C_d * (1 + 1)) σB₀ outsB := htrB
  refine ⟨σB₀, t_p, outsB, hexB, htpB, htrB', hndB, fun ⟨d, v⟩ => ?_⟩
  constructor
  · intro hmem
    rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
    have hk' : k < outsK.length := hlenB ▸ hk
    have h1 := (hidxB ⟨k, hk'⟩).1
    have h2 := (hidxB ⟨k, hk'⟩).2
    have hget1 : (outsB[k]'hk).1 = d := congrArg Prod.fst hget
    have hget2 : (outsB[k]'hk).2 = v := congrArg Prod.snd hget
    have hmemK := (hiffK outsK[k]).mp (List.getElem_mem hk')
    have hv1 : v = 1 := hget2 ▸ h2.mpr hmemK.2
    have hd_eq : outsK[k].1 = d := h1.symm.trans hget1
    have hQ1 : Q.toFOQuery.evalHead db d = 1 :=
      (heval_iff d).mp (by rw [← hd_eq, hmemK.1]; exact hmemK.2)
    exact ⟨by rw [hQ1, hv1], by rw [hv1]; exact one_ne_zero⟩
  · rintro ⟨hev, hvne⟩
    have hv1 : v = 1 := (BoolSemiring.ne_zero_iff_eq_one v).mp hvne
    have hQ1 : Q.toFOQuery.evalHead db d = 1 := hev.trans hv1
    have hQKne : Q.toFOQuery.evalHead dbK d ≠ 0 := (heval_iff d).mpr hQ1
    have hmemK : (d, Q.toFOQuery.evalHead dbK d) ∈ outsK :=
      (hiffK (d, Q.toFOQuery.evalHead dbK d)).mpr ⟨rfl, hQKne⟩
    rcases List.getElem_of_mem hmemK with ⟨k, hk, hget⟩
    have hkB : k < outsB.length := hlenB.symm ▸ hk
    have h1 := (hidxB ⟨k, hk⟩).1
    have h2 := (hidxB ⟨k, hk⟩).2
    have hdB : (outsB[k]'hkB).1 = d := h1.trans (congrArg Prod.fst hget)
    have hget2 : (outsK[k]'hk).2 = Q.toFOQuery.evalHead dbK d := congrArg Prod.snd hget
    have hvB : (outsB[k]'hkB).2 = 1 := h2.mpr (by simpa [hget2] using hQKne)
    have hpair : outsB[k]'hkB = (d, v) := Prod.ext hdB (hvB.trans hv1.symm)
    rw [← hpair]
    exact List.getElem_mem hkB

end ZSFSim

/-! ## 2. Constant-Disjoint CQs & Relational Projection
(`prop:ineq-enum-implies-relational-enum`) -/

section ConstantDisjoint

/-- Helper: scan a single relation bank `10 + ri` of arity `ar` to update running maximum in
`nReg 0` (using scratch `nReg 1..5`). -/
@[expose] public def maxRelBankProg (ri ar : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 1 ri),
    .instr (.nLoad 2 2 1),       -- nReg 2 = card
    .instr (.nConst 1 ar),
    .instr (.nBin .mul 2 2 1),   -- nReg 2 = card * ar
    .instr (.nConst 3 0),        -- idx = 0
    .instr (.nBin .lt 4 3 2),    -- cond = idx < total
    .whileNz 4 (URAMStmt.seqList [
      .instr (.nLoad 5 (10 + ri) 3),
      .instr (.nBin .lt 1 0 5),  -- nReg 0 < val?
      .ifnz 1 (.instr (.nCopy 0 5)) .skip,
      .instr (.nConst 1 1),
      .instr (.nBin .add 3 3 1),
      .instr (.nBin .lt 4 3 2)
    ])
  ]

private theorem maxRelBankProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K) (ri ar : ℕ) :
    (maxRelBankProg ri ar).Valid ops := by
  repeat constructor

private theorem maxRelBankProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K) (ri ar : ℕ)
    (σ : URAMState K) :
    let m := σ.nMem 2 ri * ar
    ∃ σ' t, URAMExec ops (maxRelBankProg ri ar) σ σ' t ∧
      t ≤ 9 * m + 10 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r ≥ 6, σ'.nReg r = σ.nReg r) ∧
      σ.nReg 0 ≤ σ'.nReg 0 ∧
      ∀ a < m, σ.nMem (10 + ri) a ≤ σ'.nReg 0 := by
  intro m
  let σ₁ := (URAMInstr.nConst 1 ri).step ops σ
  let σ₂ := (URAMInstr.nLoad 2 2 1).step ops σ₁
  let σ₃ := (URAMInstr.nConst 1 ar).step ops σ₂
  let σ₄ := (URAMInstr.nBin .mul 2 2 1).step ops σ₃
  let σ₅ := (URAMInstr.nConst 3 0).step ops σ₄
  let σ₆ := (URAMInstr.nBin .lt 4 3 2).step ops σ₅
  have hσ₆_mem : σ₆.nMem = σ.nMem ∧ σ₆.kMem = σ.kMem ∧ σ₆.kReg = σ.kReg := ⟨rfl, rfl, rfl⟩
  have hσ₆_0 : σ₆.nReg 0 = σ.nReg 0 := by
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
  have hσ₆_2 : σ₆.nReg 2 = m := by
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, m]
  have hσ₆_3 : σ₆.nReg 3 = 0 := by
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
  have hσ₆_4 : σ₆.nReg 4 = if 0 < m then 1 else 0 := by
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, m]
  have hσ₆_hi : ∀ r ≥ 6, σ₆.nReg r = σ.nReg r := fun r hr => by
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      show r ≠ 1 by omega, show r ≠ 2 by omega, show r ≠ 3 by omega, show r ≠ 4 by omega]
  let body := URAMStmt.seqList [
    .instr (.nLoad 5 (10 + ri) 3),
    .instr (.nBin .lt 1 0 5),
    .ifnz 1 (.instr (.nCopy 0 5)) .skip,
    .instr (.nConst 1 1),
    .instr (.nBin .add 3 3 1),
    .instr (.nBin .lt 4 3 2)
  ]
  have hloop : ∀ (rem : ℕ) (s : URAMState K),
      s.nMem = σ.nMem → s.kMem = σ.kMem → s.kReg = σ.kReg →
      s.nReg 2 = m → s.nReg 3 + rem = m →
      s.nReg 4 = (if s.nReg 3 < m then 1 else 0) →
      ∃ s' t, URAMExec ops (.whileNz 4 body) s s' t ∧
        t ≤ 9 * rem + 1 ∧
        s'.nMem = σ.nMem ∧ s'.kMem = σ.kMem ∧ s'.kReg = σ.kReg ∧
        (∀ r ≥ 6, s'.nReg r = s.nReg r) ∧
        s.nReg 0 ≤ s'.nReg 0 ∧
        ∀ a, s.nReg 3 ≤ a → a < m → σ.nMem (10 + ri) a ≤ s'.nReg 0 := by
    intro rem
    induction rem with
    | zero =>
      intro s hnm hkm hkr h2 h3 h4
      have h40 : s.nReg 4 = 0 := by rw [h4]; simp [show ¬ s.nReg 3 < m by omega]
      exact ⟨s, 1, .while_false h40, by omega, hnm, hkm, hkr, fun _ _ => rfl, le_rfl,
        fun a ha1 ha2 => by omega⟩
    | succ rem ih =>
      intro s hnm hkm hkr h2 h3 h4
      have hlt : s.nReg 3 < m := by omega
      have h41 : s.nReg 4 ≠ 0 := by rw [h4]; simp only [hlt, ↓reduceIte]; exact one_ne_zero
      let s1 := (URAMInstr.nLoad 5 (10 + ri) 3).step ops s
      let s2 := (URAMInstr.nBin .lt 1 0 5).step ops s1
      have hval5 : s2.nReg 5 = σ.nMem (10 + ri) (s.nReg 3) := by
        simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hnm]
      have h0_s2 : s2.nReg 0 = s.nReg 0 := by
        simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
      have h1_s2 : s2.nReg 1 = if s.nReg 0 < σ.nMem (10 + ri) (s.nReg 3) then 1 else 0 := by
        simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hnm]
      have hif : ∃ s3 t_if, URAMExec ops (.ifnz 1 (.instr (.nCopy 0 5)) .skip) s2 s3 t_if ∧
          t_if ≤ 2 ∧ s3.nMem = σ.nMem ∧ s3.kMem = σ.kMem ∧ s3.kReg = σ.kReg ∧
          (∀ r ≥ 6, s3.nReg r = s.nReg r) ∧
          s3.nReg 2 = m ∧ s3.nReg 3 = s.nReg 3 ∧
          s.nReg 0 ≤ s3.nReg 0 ∧ σ.nMem (10 + ri) (s.nReg 3) ≤ s3.nReg 0 := by
        by_cases hlt0 : s.nReg 0 < σ.nMem (10 + ri) (s.nReg 3)
        · let s3 := (URAMInstr.nCopy 0 5).step ops s2
          refine ⟨s3, 2, .ifnz_true (by rw [h1_s2]; simp only [hlt0, ↓reduceIte]; exact one_ne_zero)
            (.instr _ _), by omega, hnm, hkm, hkr, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
          · simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
              show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 5 by omega]
          · simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h2]
          · simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
          · simp [s3, URAMInstr.step_eq, URAMState.setNReg_eq, hval5]; omega
          · simp [s3, URAMInstr.step_eq, URAMState.setNReg_eq, hval5]
        · refine ⟨s2, 1, .ifnz_false (by rw [h1_s2]; simp only [hlt0, ↓reduceIte]) (.skip _),
            by omega, hnm, hkm, hkr, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
          · simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
              show r ≠ 1 by omega, show r ≠ 5 by omega]
          · simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h2]
          · simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
          · rw [h0_s2]
          · rw [h0_s2]; omega
      rcases hif with ⟨s3, t_if, hex_if, htif, hnm3, hkm3, hkr3, hhi3, h23, h33, hge0, hgeCur⟩
      let s4 := (URAMInstr.nConst 1 1).step ops s3
      let s5 := (URAMInstr.nBin .add 3 3 1).step ops s4
      let s6 := (URAMInstr.nBin .lt 4 3 2).step ops s5
      have hbody : URAMExec ops body s s6 (2 + t_if + 3) := by
        have hstep1 : URAMExec ops body s s6 (1 + (1 + (t_if + (1 + (1 + 1))))) :=
          .seq (.instr _ _) (.seq (.instr _ _) (.seq hex_if
            (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))
        have heq : 1 + (1 + (t_if + (1 + (1 + 1)))) = 2 + t_if + 3 := by omega
        exact heq ▸ hstep1
      have hs6_0 : s6.nReg 0 = s3.nReg 0 := by
        simp [s6, s5, s4, URAMInstr.step_eq, URAMState.setNReg_eq]
      have hs6_2 : s6.nReg 2 = m := by
        simp [s6, s5, s4, URAMInstr.step_eq, URAMState.setNReg_eq, h23]
      have hs6_3 : s6.nReg 3 = s.nReg 3 + 1 := by
        simp [s6, s5, s4, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h33]
      have hs6_4 : s6.nReg 4 = if s6.nReg 3 < m then 1 else 0 := by
        simp [s6, s5, s4, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h23, h33]
      have hs6_hi : ∀ r ≥ 6, s6.nReg r = s.nReg r := fun r hr => by
        simp [s6, s5, s4, URAMInstr.step_eq, URAMState.setNReg_eq,
          show r ≠ 1 by omega, show r ≠ 3 by omega, show r ≠ 4 by omega, hhi3 r hr]
      rcases ih s6 hnm3 hkm3 hkr3 hs6_2 (by omega) hs6_4 with
        ⟨s', t_rest, hex_rest, ht_rest, hnm', hkm', hkr', hhi', hge', hall'⟩
      refine ⟨s', (2 + t_if + 3) + t_rest + 1, .while_true h41 hbody hex_rest, by omega,
        hnm', hkm', hkr', fun r hr => (hhi' r hr).trans (hs6_hi r hr),
        le_trans hge0 (hs6_0 ▸ hge'), fun a ha1 ha2 => ?_⟩
      by_cases haeq : a = s.nReg 3
      · subst haeq; exact le_trans hgeCur (hs6_0 ▸ hge')
      · exact hall' a (by omega) ha2
  rcases hloop m σ₆ hσ₆_mem.1 hσ₆_mem.2.1 hσ₆_mem.2.2 hσ₆_2 (by omega) hσ₆_4 with
    ⟨σ', t_l, hex_l, htl, hnm', hkm', hkr', hhi', hge0, hall⟩
  have hfull : URAMExec ops (maxRelBankProg ri ar) σ σ' (6 + t_l) := by
    have h1 : URAMExec ops (maxRelBankProg ri ar) σ σ' (1 + (1 + (1 + (1 + (1 + (1 + t_l)))))) :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_l)))))
    have heq : 1 + (1 + (1 + (1 + (1 + (1 + t_l))))) = 6 + t_l := by omega
    exact heq ▸ h1
  exact ⟨σ', 6 + t_l, hfull, by omega, hnm', hkm', hkr',
    fun r hr => (hhi' r hr).trans (hσ₆_hi r hr), hσ₆_0 ▸ hge0,
    fun a ha => hall a (by omega) ha⟩

/-- Scan all relations in `L` to put `max(1, max entry in db)` in `nReg 0`, then set bank `1`
constants according to `isCovConst`, and finally clear `nReg 0..5` back to `0`. -/
@[expose] public noncomputable def prepConstDisjointProg {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) (isCovConst : ConstSym C → Bool) : URAMStmt :=
  URAMStmt.seqList (
    [.instr (.nConst 0 1)] ++
    (List.finRange L.rels.length).map (fun ri => maxRelBankProg ri.val (arity L.rels[ri])) ++
    (List.finRange L.consts.length).map (fun ci =>
      if isCovConst L.consts[ci] then
        URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nStore 1 1 0)]
      else
        URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nConst 2 1),
          .instr (.nStore 1 1 2)]) ++
    [.instr (.nConst 0 0), .instr (.nConst 1 0), .instr (.nConst 2 0),
     .instr (.nConst 3 0), .instr (.nConst 4 0), .instr (.nConst 5 0)]
  )

private theorem prepConstDisjointProg_valid {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc) (isCovConst : ConstSym C → Bool) :
    (prepConstDisjointProg L isCovConst).Valid ops := by
  apply URAMStmt.seqList_valid
  intro s hs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hs
  rcases hs with (((rfl | ⟨ri, _, rfl⟩) | ⟨ci, _, rfl⟩) | hclr)
  · trivial
  · exact maxRelBankProg_valid ops _ _
  · split_ifs <;> repeat constructor
  · rcases hclr with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- **Proposition (`prop:ineq-enum-implies-relational-enum`)**: Let `Q` be a constant-disjoint CQ
with relational part `Qrel`. If `Eval(Q, Voc, 𝔹) ∈ CDoLin`, then `Eval(Qrel, Voc, 𝔹) ∈ CDoLin`. -/
public theorem prop_ineq_enum_implies_relational_enum
    {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) (Q Qrel : CQ arity C Voc)
    (hrel : IsRelPart Q Qrel) (hcd : Q.IsConstantDisjoint)
    (hQ : CQEvalInCDOLIN (URAMOps.standard BoolSemiring) L Q) :
    CQEvalInCDOLIN (URAMOps.standard BoolSemiring) L Qrel := by
  classical
  let ops := URAMOps.standard BoolSemiring
  let isCovConst : ConstSym C → Bool := fun c =>
    decide (∃ x, CQAtom.le x c ∈ Q.atoms ∧ Q.IsCoveredVar x)
  have hrel_mem : ∀ a, a ∈ Qrel.atoms ↔ a ∈ Q.atoms ∧ a.isRel = true := fun a =>
    hrel.1.mem_iff.trans List.mem_filter
  -- For each head position of `Qrel`, find a head position of `Q` with the same variable
  have hexPos : ∀ i : Fin (arity Qrel.head), ∃ j : Fin (arity Q.head),
      Q.headVars j = Qrel.headVars i := fun i => by
    have hm : Qrel.headVars i ∈ Q.freeVars :=
      ((hrel.2 (Qrel.headVars i)).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).1
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let posOf : Fin (arity Qrel.head) → Fin (arity Q.head) := fun i => Classical.choose (hexPos i)
  have hposOf : ∀ i, Q.headVars (posOf i) = Qrel.headVars i := fun i =>
    Classical.choose_spec (hexPos i)
  rcases hQ with ⟨A, C_p, C_d, hA⟩
  let prep := URAMStmt.seq (prepConstDisjointProg L isCovConst) A.preproc
  let C_prep := 9 + 10 * L.rels.length + 3 * L.consts.length + 20
  refine ⟨{
    preproc := prep
    next := A.next
    preproc_valid := ⟨prepConstDisjointProg_valid ops L isCovConst, A.preproc_valid⟩
    next_valid := A.next_valid
    doneReg := A.doneReg
    outRegs := fun i => A.outRegs (posOf i)
    outKReg := A.outKReg }, C_prep + C_p, C_d, fun db σ_in hEnc => ?_⟩
  rcases hEnc with ⟨hnR0, hkR0, hhi0, hconsts0, hrels0⟩
  -- Stage 1: `nReg 0 := 1`
  let σ1 := (URAMInstr.nConst 0 1).step ops σ_in
  have hσ1_hi : ∀ r ≥ 6, σ1.nReg r = 0 := fun r hr => by
    simp [σ1, URAMInstr.step_eq, URAMState.setNReg_eq, show r ≠ 0 by omega, hnR0 r]
  -- Stage 2: scan all relation banks
  have hscan : ∀ (rs : List (Fin L.rels.length)) (s : URAMState BoolSemiring),
      s.nMem = σ_in.nMem → s.kMem = σ_in.kMem → s.kReg = σ_in.kReg →
      (∀ r ≥ 6, s.nReg r = 0) →
      ∃ s' t, URAMExec ops (URAMStmt.seqList (rs.map fun ri =>
          maxRelBankProg ri.val (arity L.rels[ri]))) s s' t ∧
        t ≤ 9 * (rs.map fun ri => σ_in.nMem 2 ri.val * arity L.rels[ri]).sum +
          10 * rs.length + 1 ∧
        s'.nMem = σ_in.nMem ∧ s'.kMem = σ_in.kMem ∧ s'.kReg = σ_in.kReg ∧
        (∀ r ≥ 6, s'.nReg r = 0) ∧
        s.nReg 0 ≤ s'.nReg 0 ∧
        ∀ ri ∈ rs, ∀ a < σ_in.nMem 2 ri.val * arity L.rels[ri],
          σ_in.nMem (10 + ri.val) a ≤ s'.nReg 0 := by
    intro rs
    induction rs with
    | nil =>
      intro s hnm hkm hkr hhi
      exact ⟨s, 0, .skip _, by omega, hnm, hkm, hkr, hhi, le_rfl, fun _ h => nomatch h⟩
    | cons ri rest ih =>
      intro s hnm hkm hkr hhi
      rcases maxRelBankProg_exec ops ri.val (arity L.rels[ri]) s with
        ⟨s1, t1, hex1, ht1, hnm1, hkm1, hkr1, hhi1, hge1, hall1⟩
      rw [hnm] at ht1 hall1
      have hhi1' : ∀ r ≥ 6, s1.nReg r = 0 := fun r hr => (hhi1 r hr).trans (hhi r hr)
      cases rest with
      | nil =>
        refine ⟨s1, t1, hex1, by
          simp only [List.map_singleton, List.sum_singleton, List.length_singleton]; omega,
          hnm1.trans hnm, hkm1.trans hkm, hkr1.trans hkr,
          hhi1', hge1, fun ri' hmem => ?_⟩
        simp only [List.mem_singleton] at hmem; subst hmem; exact hall1
      | cons r2 rs' =>
        rcases ih s1 (hnm1.trans hnm) (hkm1.trans hkm) (hkr1.trans hkr) hhi1' with
          ⟨s2, t2, hex2, ht2, hnm2, hkm2, hkr2, hhi2, hge2, hall2⟩
        refine ⟨s2, t1 + t2, .seq hex1 hex2, ?_, hnm2, hkm2, hkr2, hhi2, le_trans hge1 hge2,
          fun ri' hmem => ?_⟩
        · simp only [List.map_cons, List.sum_cons, List.length_cons] at ht2 ⊢; omega
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · exact fun a ha => le_trans (hall1 a ha) hge2
          · exact hall2 ri' hrest
  rcases hscan (List.finRange L.rels.length) σ1 rfl rfl rfl hσ1_hi with
    ⟨σ2, t_sc, hex_sc, ht_sc, hnm2, hkm2, hkr2, hhi2, hgeM1, hallM⟩
  have hMpos : 0 < σ2.nReg 0 := by
    have h1 : σ1.nReg 0 = 1 := by simp [σ1, URAMInstr.step_eq, URAMState.setNReg_eq]
    omega
  let M : ℕ+ := ⟨σ2.nReg 0, hMpos⟩
  -- Bound the sum of `card * arity` by `db.size`
  have hsum_le_sz : ((List.finRange L.rels.length).map fun ri =>
      σ_in.nMem 2 ri.val * arity L.rels[ri]).sum ≤ db.size := by
    have hterm : ∀ ri : Fin L.rels.length,
        σ_in.nMem 2 ri.val * arity L.rels[ri] =
          arity L.rels[ri] * (db.relVal L.rels[ri]
            ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card := fun ri => by
      rcases hrels0 ri with ⟨ts, hnd, hmem, hlen, _⟩
      rw [hlen, Nat.mul_comm]
      congr 1
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext d; simp [hmem, Finsupp.mem_support_iff]
    have hlist_sum : ∀ (l : List (Fin L.rels.length)) (f : Fin L.rels.length → ℕ),
        l.Nodup → (l.map f).sum = l.toFinset.sum f := by
      intro l f hnd; induction l with
      | nil => simp
      | cons a r ih =>
        rcases List.nodup_cons.mp hnd with ⟨hnm, hnd'⟩
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.mpr hnm), ih hnd']
    have h1 : ((List.finRange L.rels.length).map fun ri =>
        σ_in.nMem 2 ri.val * arity L.rels[ri]).sum =
        ∑ ri : Fin L.rels.length, arity L.rels[ri] * (db.relVal L.rels[ri]
          ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card := by
      rw [hlist_sum _ _ (List.nodup_finRange _)]
      have huniv : (List.finRange L.rels.length).toFinset = Finset.univ := by ext i; simp
      rw [huniv]
      exact Finset.sum_congr rfl fun ri _ => hterm ri
    rw [h1]
    have h2 : ∑ ri : Fin L.rels.length, arity L.rels[ri] * (db.relVal L.rels[ri]
          ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card ≤
        ∑ ri : Fin L.rels.length, (arity L.rels[ri] + 1) * (db.relVal L.rels[ri]
          ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card :=
      Finset.sum_le_sum fun ri _ => Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hbij : ∑ ri : Fin L.rels.length, (arity L.rels[ri] + 1) * (db.relVal L.rels[ri]
          ((L.rels_mem _).mp (List.getElem_mem ri.isLt))).support.card =
        Voc.rels.attach.sum (fun r => (arity r.1 + 1) * (db.relVal r.1 r.2).support.card) := by
      refine Finset.sum_nbij (fun ri : Fin L.rels.length =>
        (⟨L.rels[ri], (L.rels_mem _).mp (List.getElem_mem ri.isLt)⟩ : { r // r ∈ Voc.rels }))
        (fun _ _ => Finset.mem_attach _ _)
        (fun i _ j _ heq => Fin.ext ((List.Nodup.getElem_inj_iff L.rels_nodup).mp
          (congrArg Subtype.val heq)))
        (fun ⟨r, hr⟩ _ => by
          rcases List.getElem_of_mem ((L.rels_mem r).mpr hr) with ⟨k, hk, rfl⟩
          exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    exact le_trans h2 (by rw [hbij]; exact Nat.le_add_right _ _)
  -- Stage 3: set constants in bank `1`
  have hsetC : ∀ (cs : List (Fin L.consts.length)) (s : URAMState BoolSemiring),
      s.nReg 0 = M.val → s.kMem = σ_in.kMem → s.kReg = σ_in.kReg →
      (∀ r ≥ 6, s.nReg r = 0) →
      (∀ b ≠ 1, s.nMem b = σ_in.nMem b) →
      ∃ s' t, URAMExec ops (URAMStmt.seqList (cs.map fun ci =>
          if isCovConst L.consts[ci] then
            URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nStore 1 1 0)]
          else
            URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nConst 2 1),
              .instr (.nStore 1 1 2)])) s s' t ∧
        t ≤ 3 * cs.length + 1 ∧
        s'.nReg 0 = M.val ∧ s'.kMem = σ_in.kMem ∧ s'.kReg = σ_in.kReg ∧
        (∀ r ≥ 6, s'.nReg r = 0) ∧
        (∀ b ≠ 1, s'.nMem b = σ_in.nMem b) ∧
        (∀ ci ∈ cs, s'.nMem 1 ci.val = if isCovConst L.consts[ci] then M.val else 1) ∧
        (∀ a, (∀ ci ∈ cs, ci.val ≠ a) → s'.nMem 1 a = s.nMem 1 a) := by
    intro cs
    induction cs with
    | nil =>
      intro s h0 hkm hkr hhi hnb
      exact ⟨s, 0, .skip _, by omega, h0, hkm, hkr, hhi, hnb,
        fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
    | cons ci rest ih =>
      intro s h0 hkm hkr hhi hnb
      have hstep : ∃ s1 t1, URAMExec ops (if isCovConst L.consts[ci] then
            URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nStore 1 1 0)]
          else
            URAMStmt.seqList [.instr (.nConst 1 ci.val), .instr (.nConst 2 1),
              .instr (.nStore 1 1 2)]) s s1 t1 ∧
          t1 ≤ 3 ∧ s1.nReg 0 = M.val ∧ s1.kMem = σ_in.kMem ∧ s1.kReg = σ_in.kReg ∧
          (∀ r ≥ 6, s1.nReg r = 0) ∧
          (∀ b ≠ 1, s1.nMem b = σ_in.nMem b) ∧
          s1.nMem 1 ci.val = (if isCovConst L.consts[ci] then M.val else 1) ∧
          ∀ a, a ≠ ci.val → s1.nMem 1 a = s.nMem 1 a := by
        cases hc : isCovConst L.consts[ci] with
        | true =>
          simp only [↓reduceIte]
          let sa := (URAMInstr.nConst 1 ci.val).step ops s
          let sb := (URAMInstr.nStore 1 1 0).step ops sa
          refine ⟨sb, 2, .seq (.instr _ _) (.instr _ _), by omega, ?_, hkm, hkr,
            fun r hr => ?_, ?_, ?_, ?_⟩
          · simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h0]
          · simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
              show r ≠ 1 by omega, hhi r hr]
          · intro b hb; simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
              hb, hnb b hb]
          · simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h0]
          · intro a ha; simp [sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq,
            URAMState.setNReg_eq, ha]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          let sa := (URAMInstr.nConst 1 ci.val).step ops s
          let sb := (URAMInstr.nConst 2 1).step ops sa
          let sc := (URAMInstr.nStore 1 1 2).step ops sb
          refine ⟨sc, 3, .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)), by omega,
            ?_, hkm, hkr, fun r hr => ?_, ?_, ?_, ?_⟩
          · simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h0]
          · simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
              show r ≠ 1 by omega, show r ≠ 2 by omega, hhi r hr]
          · intro b hb; simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq,
            URAMState.setNReg_eq,
              hb, hnb b hb]
          · simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
          · intro a ha; simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq,
            URAMState.setNReg_eq, ha]
      rcases hstep with ⟨s1, t1, hex1, ht1, h01, hkm1, hkr1, hhi1, hnb1, hci1, hoth1⟩
      cases rest with
      | nil =>
        refine ⟨s1, t1, hex1, by simp; omega, h01, hkm1, hkr1, hhi1, hnb1,
          fun ci' hm => by simp only [List.mem_singleton] at hm; subst hm; exact hci1,
          fun a ha => hoth1 a (fun h => ha ci (List.mem_singleton_self _) h.symm)⟩
      | cons c2 cs' =>
        rcases ih s1 h01 hkm1 hkr1 hhi1 hnb1 with
          ⟨s2, t2, hex2, ht2, h02, hkm2, hkr2, hhi2, hnb2, hall2, hoth2⟩
        refine ⟨s2, t1 + t2, .seq hex1 hex2, by simp only [List.length_cons] at ht2 ⊢; omega,
          h02, hkm2, hkr2, hhi2, hnb2, fun ci' hm => ?_, fun a ha => ?_⟩
        · by_cases hcc : ci' = ci
          · subst hcc
            by_cases hin : ci' ∈ c2 :: cs'
            · exact hall2 ci' hin
            · rw [hoth2 ci'.val (fun c' hc' heq => hin (Fin.ext heq ▸ hc')), hci1]
          · exact hall2 ci' ((List.mem_cons.mp hm).resolve_left hcc)
        · rw [hoth2 a (fun c' hc' => ha c' (List.mem_cons_of_mem _ hc')),
            hoth1 a (fun h => ha ci List.mem_cons_self h.symm)]
  rcases hsetC (List.finRange L.consts.length) σ2 rfl hkm2 hkr2 hhi2
      (fun b _ => congrFun hnm2 b) with
    ⟨σ3, t_scC, hex_scC, ht_scC, _, hkm3, hkr3, hclr_writes, hnb3, hconsts3, _⟩
  -- Stage 4: clear registers 0..5 back to 0
  let clrStmt := URAMStmt.seqList [.instr (.nConst 0 0), .instr (.nConst 1 0),
    .instr (.nConst 2 0), .instr (.nConst 3 0), .instr (.nConst 4 0), .instr (.nConst 5 0)]
  let σ4a := (URAMInstr.nConst 0 0).step ops σ3
  let σ4b := (URAMInstr.nConst 1 0).step ops σ4a
  let σ4c := (URAMInstr.nConst 2 0).step ops σ4b
  let σ4d := (URAMInstr.nConst 3 0).step ops σ4c
  let σ4e := (URAMInstr.nConst 4 0).step ops σ4d
  let σ4 := (URAMInstr.nConst 5 0).step ops σ4e
  have hclr_exec : URAMExec ops clrStmt σ3 σ4 6 :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))
  -- Combine all 4 stages into `prepConstDisjointProg`
  have hseq_append : ∀ {s₁ s₂ : List URAMStmt} {a b c : URAMState BoolSemiring} {t₁ t₂},
      URAMExec ops (URAMStmt.seqList s₁) a b t₁ →
      URAMExec ops (URAMStmt.seqList s₂) b c t₂ →
      URAMExec ops (URAMStmt.seqList (s₁ ++ s₂)) a c (t₁ + t₂) := by
    intro s₁
    induction s₁ with
    | nil =>
      intro s₂ a b c t₁ t₂ h1 h2
      cases h1; simpa using h2
    | cons x xs ih =>
      intro s₂ a b c t₁ t₂ h1 h2
      cases xs with
      | nil =>
        cases s₂ with
        | nil => cases h2; simpa using h1
        | cons y ys => exact .seq h1 h2
      | cons y ys =>
        cases h1 with
        | seq ha hb =>
          have hcomb := ih hb h2
          simpa [Nat.add_assoc] using URAMExec.seq ha hcomb
  have hprep_exec : URAMExec ops (prepConstDisjointProg L isCovConst) σ_in σ4
      (1 + t_sc + t_scC + 6) := by
    have h1 : URAMExec ops (URAMStmt.seqList [.instr (.nConst 0 1)]) σ_in σ1 1 := .instr _ _
    have h12 := hseq_append h1 hex_sc
    have h123 := hseq_append h12 hex_scC
    exact hseq_append h123 hclr_exec
  -- Build `db'` agreeing with `db` on all relations, with `M` on covered-ineq consts and `1` else
  let db' : Database BoolSemiring Voc := {
    relVal := db.relVal
    constVal := fun c _ => if isCovConst c then M else 1
    constVal_one := by
      have hfalse : isCovConst ConstSym.one = false := by
        simp only [isCovConst, decide_eq_false_iff_not, not_exists, not_and]
        intro x hmem hcov
        exact absurd rfl (hcd.1 x ConstSym.one hmem hcov)
      change (if isCovConst ConstSym.one = true then M else 1) = 1
      rw [hfalse]; simp
  }
  have hdb'_sz : db'.size = db.size := rfl
  have hEnc' : (Database.sparseEncoding L).Encodes db' σ4 := by
    refine ⟨fun r => ?_, fun r => by
        change σ3.kReg r = 0; rw [hkr3]; exact hkR0 r,
      fun b hb a => ⟨?_, by change σ3.kMem b a = 0; rw [hkm3]; exact (hhi0 b hb a).2⟩,
      fun ci => ?_, fun ri => ?_⟩
    · rcases eq_or_ne r 0 with rfl | h0
      · simp [σ4, σ4e, σ4d, σ4c, σ4b, σ4a, URAMInstr.step_eq, URAMState.setNReg_eq]
      rcases eq_or_ne r 1 with rfl | h1
      · simp [σ4, σ4e, σ4d, σ4c, σ4b, σ4a, URAMInstr.step_eq, URAMState.setNReg_eq]
      rcases eq_or_ne r 2 with rfl | h2
      · simp [σ4, σ4e, σ4d, σ4c, σ4b, σ4a, URAMInstr.step_eq, URAMState.setNReg_eq]
      rcases eq_or_ne r 3 with rfl | h3
      · simp [σ4, σ4e, σ4d, σ4c, σ4b, σ4a, URAMInstr.step_eq, URAMState.setNReg_eq]
      rcases eq_or_ne r 4 with rfl | h4
      · simp [σ4, σ4e, σ4d, σ4c, σ4b, σ4a, URAMInstr.step_eq, URAMState.setNReg_eq]
      rcases eq_or_ne r 5 with rfl | h5
      · simp [σ4, σ4e, σ4d, σ4c, σ4b, σ4a, URAMInstr.step_eq, URAMState.setNReg_eq]
      simp [σ4, σ4e, σ4d, σ4c, σ4b, σ4a, URAMInstr.step_eq, URAMState.setNReg_eq,
        h0, h1, h2, h3, h4, h5, hclr_writes r (by omega)]
    · have hb1 : b ≠ 1 := by omega
      change σ3.nMem b a = 0
      rw [congrFun (hnb3 b hb1) a]; exact (hhi0 b hb a).1
    · change σ3.nMem 1 ci.val = (if isCovConst L.consts[ci] then M else 1).val
      rw [hconsts3 ci (List.mem_finRange ci)]
      split_ifs <;> rfl
    · rcases hrels0 ri with ⟨ts, hnd, hmem, hlen, hcell⟩
      refine ⟨ts, hnd, hmem, ?_, fun t => ⟨?_, fun j => ?_⟩⟩
      · change σ3.nMem 2 ri.val = ts.length
        rw [congrFun (hnb3 2 (by omega)) ri.val]; exact hlen
      · change σ3.kMem (10 + ri.val) t.val = db.relVal L.rels[ri] _ ts[t]
        rw [hkm3]; exact (hcell t).1
      · change σ3.nMem (10 + ri.val) (t.val * arity L.rels[ri] + j.val) = (ts[t] j).val
        rw [congrFun (hnb3 (10 + ri.val) (by omega)) _]; exact (hcell t).2 j
  -- Every value appearing in any relation tuple of `db` is `≤ M`
  have hleM : ∀ (r : R) (hr : r ∈ Voc.rels) (d : Fin (arity r) → ℕ+),
      db.relVal r hr d ≠ 0 → ∀ j : Fin (arity r), d j ≤ M := by
    intro r hr d hne j
    rcases List.getElem_of_mem ((L.rels_mem r).mpr hr) with ⟨k, hk, rfl⟩
    let ri : Fin L.rels.length := ⟨k, hk⟩
    rcases hrels0 ri with ⟨ts, _, hmem, hlen, hcell⟩
    rcases List.getElem_of_mem ((hmem d).mpr hne) with ⟨t, ht, rfl⟩
    have hlt : t * arity L.rels[ri] + j.val < σ_in.nMem 2 ri.val * arity L.rels[ri] := by
      rw [hlen]
      have hj : j.val < arity L.rels[ri] := j.isLt
      have h1 : t * arity L.rels[ri] + j.val < (t + 1) * arity L.rels[ri] := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by omega))
    have hge := hallM ri (List.mem_finRange ri) _ hlt
    rw [(hcell ⟨t, ht⟩).2 j] at hge
    exact hge
  -- Run `A` on `(db', σ4)`
  rcases hA db' σ4 hEnc' with ⟨σ₀, t_A, outs, hexA, htA, htr, hnd, hiff⟩
  -- Project `EnumTrace` using `outRegs' i = A.outRegs (posOf i)`
  have htr_proj : ∀ {s : URAMState BoolSemiring}
      {l : List ((Fin (arity Q.head) → ℕ+) × BoolSemiring)},
      EnumTrace ops A.next A.doneReg A.outRegs A.outKReg (C_d * (1 + 1)) s l →
      EnumTrace ops A.next A.doneReg (fun i => A.outRegs (posOf i)) A.outKReg (C_d * (1 + 1)) s
        (l.map fun p => (fun i => p.1 (posOf i), p.2)) := by
    intro s l ht'
    induction ht' with
    | stop hx htl hdn => exact .stop hx htl hdn
    | emit hx htl hdn hpos _ ih => exact .emit hx htl hdn (fun i => hpos (posOf i)) ih
  have hmem_bv : ∀ (Q₀ : CQ arity C Voc) (x : Var),
      x ∈ Q₀.bodyVars ↔ ∃ a ∈ Q₀.atoms, x ∈ a.vars := fun Q₀ x => by
    rw [CQ.bodyVars_eq]
    induction Q₀.atoms with
    | nil => simp
    | cons a rest ih => simp [ih]
  -- Semantics equivalence on `db'`: uncovered free vars are `1` and covered vars match `Qrel`
  have hQ_eval_iff : ∀ d : Fin (arity Q.head) → ℕ+,
      Q.toFOQuery.evalHead db' d = 1 ↔
        TupleMatchesVars d Q.headVars ∧
        (∀ j, ¬ Q.IsCoveredVar (Q.headVars j) → d j = 1) ∧
        Qrel.toFOQuery.evalHead db (fun i => d (posOf i)) = 1 := by
    have hbody_iff : ∀ ν : Var → ℕ+,
        Q.bodyFormula.eval db' ν = 1 ↔
          (∀ y ∈ Q.freeVars, ¬ Q.IsCoveredVar y → ν y = 1) ∧
          Qrel.bodyFormula.eval db ν = 1 := by
      have hex_bool : ∀ (db0 : Database BoolSemiring Voc) (ys : List Var) (φ : FOFormula arity C),
          φ.IsSafe → ∀ ν,
          (FOFormula.exList ys φ).eval db0 ν = 1 ↔
            ∃ μ : Var → ℕ+, (∀ x, x ∉ ys → μ x = ν x) ∧ φ.eval db0 μ = 1 := by
        intro db0 ys φ hs
        induction ys with
        | nil =>
          intro ν; simp only [FOFormula.exList_nil, List.not_mem_nil,
            not_false_eq_true, forall_const]
          exact ⟨fun h => ⟨ν, fun _ => rfl, h⟩, fun ⟨μ, hμ, h⟩ => by
            have : μ = ν := funext hμ; rwa [← this]⟩
        | cons y ys ih =>
          intro ν
          by_cases hy : y ∈ (FOFormula.exList ys φ).freeVars
          · simp only [FOFormula.exList_cons]
            rw [FOFormula.eval_ex_eq_sum db0 (FOFormula.exList_isSafe hs) hy ν,
              ← BoolSemiring.ne_zero_iff_eq_one, BoolSemiring.sum_ne_zero_iff]
            constructor
            · rintro ⟨d, _, hdne⟩
              rcases (ih (Function.update ν y ⟨d.val + 1, Nat.succ_pos _⟩)).mp
                  ((BoolSemiring.ne_zero_iff_eq_one _).mp hdne) with ⟨μ, hμ, hφ⟩
              refine ⟨μ, fun x hx => ?_, hφ⟩
              simp only [List.mem_cons, not_or] at hx
              exact (hμ x hx.2).trans (Function.update_of_ne hx.1 _ _)
            · rintro ⟨μ, hμ, hφ⟩
              have h1 : (FOFormula.exList ys φ).eval db0 (Function.update ν y (μ y)) = 1 :=
                (ih _).mpr ⟨μ, fun x hx => by
                  by_cases hxy : x = y
                  · subst hxy; simp
                  · rw [Function.update_of_ne hxy, hμ x (by simp [hxy, hx])], hφ⟩
              have hle : μ y ≤ db0.maxVal := by
                by_contra hgt; push Not at hgt
                have h0 := FOFormula.eval_eq_zero_of_gt_maxVal db0
                  (FOFormula.exList_isSafe hs) hy (ν := Function.update ν y (μ y))
                  (by simpa using hgt)
                exact zero_ne_one (h0.symm.trans h1)
              have hlt : (μ y).val - 1 < db0.maxVal := by
                have hp := (μ y).pos; have hle' : ((μ y) : ℕ) ≤ db0.maxVal := hle; omega
              let d0 : Fin db0.maxVal := ⟨(μ y).val - 1, hlt⟩
              have hd0 : (⟨d0.val + 1, Nat.succ_pos _⟩ : ℕ+) = μ y :=
                PNat.eq (by have hp := (μ y).pos; change (μ y).val - 1 + 1 = (μ y).val; omega)
              exact ⟨d0, Finset.mem_univ _, by rw [hd0, h1]; exact one_ne_zero⟩
          · simp only [FOFormula.exList_cons,
            FOFormula.eval_ex, hy,
            ↓reduceIte]
            rw [ih ν]
            constructor
            · rintro ⟨μ, hμ, hφ⟩
              exact ⟨μ, fun x hx => hμ x (fun h => hx (List.mem_cons_of_mem _ h)), hφ⟩
            · rintro ⟨μ, hμ, hφ⟩
              have hcongr : (FOFormula.exList ys φ).eval db0 (Function.update ν y (μ y)) =
                  (FOFormula.exList ys φ).eval db0 ν := by
                apply FOFormula.eval_congr db0
                intro x hx
                have hxy : x ≠ y := fun h => hy (h ▸ hx)
                exact Function.update_of_ne hxy _ _
              have h1 : (FOFormula.exList ys φ).eval db0 (Function.update ν y (μ y)) = 1 :=
                (ih _).mpr ⟨μ, fun x hx => by
                  by_cases hxy : x = y
                  · subst hxy; simp
                  · rw [Function.update_of_ne hxy, hμ x (by simp [hxy, hx])], hφ⟩
              exact (ih ν).mp (hcongr.symm.trans h1)
      have hatoms_bool : ∀ (db0 : Database BoolSemiring Voc) (as : List (CQAtom arity C)),
          as ≠ [] → ∀ μ,
          (CQ.atomsFormula as).eval db0 μ = 1 ↔ ∀ a ∈ as, a.eval db0 μ = 1 := by
        intro db0 as hne μ
        rw [CQ.eval_atomsFormula_eq_prod db0 hne]
        have hprod : ∀ l : List (CQAtom arity C),
            (l.map fun a => a.eval db0 μ).prod = 1 ↔
              ∀ a ∈ l, a.eval db0 μ = 1 := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.prod_cons, List.mem_cons, forall_eq_or_imp]
            rcases BoolSemiring.eq_zero_or_eq_one (x.eval db0 μ) with h1 | h1 <;>
              rcases BoolSemiring.eq_zero_or_eq_one ((xs.map fun a => a.eval db0 μ).prod) with
                h2 | h2
            · simp [h1, h2]
            · simp [h1, h2]
            · simp only [h1, h2, mul_zero, zero_ne_one, false_iff, true_and]
              exact fun hall => zero_ne_one (h2.symm.trans (ih.mpr hall))
            · simp only [h1, h2, mul_one, true_iff, true_and]
              exact ih.mp h2
        exact hprod as
      intro ν
      rw [CQ.bodyFormula_eq, CQ.bodyFormula_eq,
        hex_bool db' Q.boundVars _ (CQ.atomsFormula_isConj Q.atoms).isSafe ν,
        hex_bool db Qrel.boundVars _ (CQ.atomsFormula_isConj Qrel.atoms).isSafe ν]
      constructor
      · rintro ⟨μ, hμ, hat⟩
        rw [hatoms_bool db' Q.atoms Q.atoms_nonempty μ] at hat
        refine ⟨fun y hyF hnc => ?_, ?_⟩
        · have hyF' : y ∈ Q.bodyVars \ Q.boundVars.toFinset := by
            rwa [CQ.freeVars_eq, Q.headVars_eq_free] at hyF
          have hyB : y ∈ Q.bodyVars := (Finset.mem_sdiff.mp hyF').1
          have hex_a : ∃ a ∈ Q.atoms, y ∈ a.vars := (hmem_bv Q y).mp hyB
          rcases hex_a with ⟨a, ha, hya⟩
          cases a with
          | rel r args => exact absurd ⟨.rel r args, ha, rfl, hya⟩ hnc
          | le y' c =>
            have hy_eq : y = y' := by simpa [CQAtom.vars_eq] using hya
            subst hy_eq
            have hcov_false : isCovConst c = false := by
              simp only [isCovConst, decide_eq_false_iff_not, not_exists, not_and]
              intro x hx hxcov
              exact hcd.2 x c y c hx hxcov ha hnc rfl hyF
            have heva := hat (.le y c) ha
            have hcVoc : c ∈ Voc.consts := Q.atoms_overVoc _ ha
            simp only [CQAtom.eval_eq, hcVoc, ↓reduceDIte, db', hcov_false, Bool.false_eq_true,
              ↓reduceIte] at heva
            split_ifs at heva with hle
            · have hμy : μ y = ν y := hμ y (fun hb =>
                (Finset.mem_sdiff.mp hyF').2 (List.mem_toFinset.mpr hb))
              rw [hμy] at hle
              exact PNat.eq (by
                have hpos := (ν y).pos
                have h1 : (ν y).val ≤ 1 := hle
                change (ν y).val = 1
                omega)
            · exact absurd heva zero_ne_one
        · let μ' : Var → ℕ+ := fun x => if x ∈ Qrel.boundVars then μ x else ν x
          refine ⟨μ', fun x hx => by simp [μ', hx], ?_⟩
          rw [hatoms_bool db Qrel.atoms Qrel.atoms_nonempty μ']
          intro a ha
          have ha_rel : a.isRel = true := ((hrel_mem a).mp ha).2
          have haQ : a ∈ Q.atoms := ((hrel_mem a).mp ha).1
          cases a with
          | le _ _ => simp [CQAtom.isRel_eq] at ha_rel
          | rel r args =>
            have heva := hat (.rel r args) haQ
            have harg_eq : μ' ∘ args = μ ∘ args := by
              funext j
              change μ' (args j) = μ (args j)
              by_cases hjb : args j ∈ Qrel.boundVars
              · simp [μ', hjb]
              · have hbody : args j ∈ Qrel.bodyVars :=
                  (hmem_bv Qrel _).mpr
                    ⟨.rel r args, ha, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
                have hfvR : args j ∈ Qrel.freeVars := by
                  rw [CQ.freeVars_eq, Qrel.headVars_eq_free]
                  exact Finset.mem_sdiff.mpr ⟨hbody, fun hm => hjb (List.mem_toFinset.mp hm)⟩
                have hfvQ : args j ∈ Q.freeVars := ((hrel.2 _).mp hfvR).1
                have hnbQ : args j ∉ Q.boundVars := fun hm => by
                  rw [CQ.freeVars_eq, Q.headVars_eq_free] at hfvQ
                  exact (Finset.mem_sdiff.mp hfvQ).2 (List.mem_toFinset.mpr hm)
                simp [μ', hjb, hμ _ hnbQ]
            simpa [CQAtom.eval_eq, db', harg_eq] using heva
      · rintro ⟨huncov, μ, hμ, hat⟩
        rw [hatoms_bool db Qrel.atoms Qrel.atoms_nonempty μ] at hat
        let μ' : Var → ℕ+ := fun x =>
          if x ∈ Qrel.boundVars ∧ x ∈ Qrel.bodyVars then μ x
          else if x ∈ Q.boundVars then 1 else ν x
        have hμ'_out : ∀ x, x ∉ Q.boundVars → μ' x = ν x := fun x hx => by
          have hnot_and : ¬ (x ∈ Qrel.boundVars ∧ x ∈ Qrel.bodyVars) := by
            rintro ⟨h1, h2⟩
            rcases (hmem_bv Qrel x).mp h2 with ⟨a, ha, hxa⟩
            have haQ : a ∈ Q.atoms := ((hrel_mem a).mp ha).1
            have ha_rel : a.isRel = true := ((hrel_mem a).mp ha).2
            have hcov : Q.IsCoveredVar x := ⟨a, haQ, ha_rel, hxa⟩
            have hxbQ : x ∈ Q.bodyVars := (hmem_bv Q x).mpr ⟨a, haQ, hxa⟩
            have hfvQ : x ∈ Q.freeVars := by
              rw [CQ.freeVars_eq, Q.headVars_eq_free]
              exact Finset.mem_sdiff.mpr ⟨hxbQ, fun hm => hx (List.mem_toFinset.mp hm)⟩
            have hfvR : x ∈ Qrel.freeVars := (hrel.2 x).mpr ⟨hfvQ, hcov⟩
            rw [CQ.freeVars_eq, Qrel.headVars_eq_free] at hfvR
            exact (Finset.mem_sdiff.mp hfvR).2 (List.mem_toFinset.mpr h1)
          simp [μ', hnot_and, hx]
        have hμ'_rel : ∀ x ∈ Qrel.bodyVars, μ' x = μ x := fun x hxb => by
          by_cases hbr : x ∈ Qrel.boundVars
          · simp [μ', hbr, hxb]
          · have hfvR : x ∈ Qrel.freeVars := by
              rw [CQ.freeVars_eq, Qrel.headVars_eq_free]
              exact Finset.mem_sdiff.mpr ⟨hxb, fun hm => hbr (List.mem_toFinset.mp hm)⟩
            have hfvQ : x ∈ Q.freeVars := ((hrel.2 x).mp hfvR).1
            have hnbQ : x ∉ Q.boundVars := fun hm => by
              rw [CQ.freeVars_eq, Q.headVars_eq_free] at hfvQ
              exact (Finset.mem_sdiff.mp hfvQ).2 (List.mem_toFinset.mpr hm)
            rw [hμ'_out x hnbQ, hμ x hbr]
        refine ⟨μ', hμ'_out, ?_⟩
        rw [hatoms_bool db' Q.atoms Q.atoms_nonempty μ']
        intro a ha
        cases a with
        | rel r args =>
          have haR : CQAtom.rel r args ∈ Qrel.atoms := (hrel_mem _).mpr ⟨ha, rfl⟩
          have harg_eq : μ' ∘ args = μ ∘ args := funext fun j =>
            hμ'_rel (args j) ((hmem_bv Qrel _).mpr
              ⟨.rel r args, haR, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
          simpa [CQAtom.eval_eq, db', harg_eq] using hat (.rel r args) haR
        | le x c =>
          have hcVoc : c ∈ Voc.consts := Q.atoms_overVoc _ ha
          simp only [CQAtom.eval_eq, hcVoc, ↓reduceDIte, db']
          by_cases hcov : Q.IsCoveredVar x
          · have hisCov : isCovConst c = true := by
              simp only [isCovConst, decide_eq_true_eq]; exact ⟨x, ha, hcov⟩
            simp only [hisCov, ↓reduceIte]
            rcases hcov with ⟨a_r, hrat, har_rel, hxr⟩
            cases a_r with
            | le _ _ => simp [CQAtom.isRel_eq] at har_rel
            | rel r args =>
              have hrR : CQAtom.rel r args ∈ Qrel.atoms := (hrel_mem _).mpr ⟨hrat, rfl⟩
              have hrVoc : r ∈ Voc.rels := Q.atoms_overVoc _ hrat
              have hevr := hat (.rel r args) hrR
              simp only [CQAtom.eval_eq, hrVoc, ↓reduceDIte] at hevr
              have hne : db.relVal r hrVoc (μ ∘ args) ≠ 0 := by
                rw [hevr]; exact one_ne_zero
              rcases Finset.mem_image.mp hxr with ⟨j, _, hj⟩
              have hle : μ (args j) ≤ M := hleM r hrVoc (μ ∘ args) hne j
              have hxb : x ∈ Qrel.bodyVars :=
                (hmem_bv Qrel x).mpr ⟨.rel r args, hrR, hxr⟩
              have hμx : μ' x ≤ M := by rw [hμ'_rel x hxb, ← hj]; exact hle
              simp [hμx]
          · have hnotR : x ∉ Qrel.bodyVars := by
              intro hxb
              rcases (hmem_bv Qrel x).mp hxb with ⟨a', ha', hxa'⟩
              have haQ' := (hrel_mem a').mp ha'
              exact hcov ⟨a', haQ'.1, haQ'.2, hxa'⟩
            have hμx1 : μ' x = 1 := by
              by_cases hbq : x ∈ Q.boundVars
              · simp [μ', hnotR, hbq]
              · have hfvQ : x ∈ Q.freeVars := by
                  rw [CQ.freeVars_eq, Q.headVars_eq_free]
                  exact Finset.mem_sdiff.mpr
                    ⟨(hmem_bv Q x).mpr ⟨.le x c, ha, by simp [CQAtom.vars_eq]⟩,
                     fun hm => hbq (List.mem_toFinset.mp hm)⟩
                rw [hμ'_out x hbq, huncov x hfvQ hcov]
            rw [hμx1]
            have h1le : (1 : ℕ+) ≤ (if isCovConst c = true then M else 1) := by
              split_ifs <;> exact one_le
            simp [h1le]
    intro d
    constructor
    · intro hev
      have htm : TupleMatchesVars d Q.headVars := by
        by_contra hnt
        have h0 : Q.toFOQuery.evalHead db' d = 0 :=
          (FOQuery.evalHead_apply Q.toFOQuery db' d).trans
            (by change (if TupleMatchesVars d Q.headVars then _ else 0) = 0; simp [hnt])
        exact zero_ne_one (h0.symm.trans hev)
      have hbody : Q.bodyFormula.eval db' (valuationOfTuple Q.headVars d) = 1 := by
        have h1 := (FOQuery.evalHead_apply Q.toFOQuery db' d).symm.trans hev
        change (if TupleMatchesVars d Q.headVars then
          Q.bodyFormula.eval db' (valuationOfTuple Q.headVars d) else 0) = 1 at h1
        split_ifs at h1
        exact h1
      rcases (hbody_iff _).mp hbody with ⟨huncov, hrelBody⟩
      have hval_j : ∀ j : Fin (arity Q.head),
          valuationOfTuple Q.headVars d (Q.headVars j) = d j := fun j => by
        rw [valuationOfTuple_eq]
        have hex : ∃ j', Q.headVars j' = Q.headVars j := ⟨j, rfl⟩
        simp only [hex, ↓reduceDIte]
        exact htm _ _ (Classical.choose_spec hex)
      refine ⟨htm, fun j hnc => ?_, ?_⟩
      · rw [← hval_j j]
        exact huncov (Q.headVars j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hnc
      · have htmR : TupleMatchesVars (fun i => d (posOf i)) Qrel.headVars := fun i₁ i₂ heq =>
          htm (posOf i₁) (posOf i₂) ((hposOf i₁).trans (heq.trans (hposOf i₂).symm))
        refine (FOQuery.evalHead_apply Qrel.toFOQuery db _).trans ?_
        change (if TupleMatchesVars (fun i => d (posOf i)) Qrel.headVars then
          Qrel.bodyFormula.eval db (valuationOfTuple Qrel.headVars fun i => d (posOf i))
          else 0) = 1
        split_ifs
        have hcongr : Qrel.bodyFormula.eval db
            (valuationOfTuple Qrel.headVars (fun i => d (posOf i))) =
            Qrel.bodyFormula.eval db (valuationOfTuple Q.headVars d) := by
          apply FOFormula.eval_congr db
          intro x hx
          have hxR : x ∈ Qrel.freeVars := by
            have h' := Qrel.toFOQuery.headVars_eq_freeVars
            change x ∈ Qrel.toFOQuery.body.freeVars at hx; rw [← h'] at hx; exact hx
          rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
          have h1 : valuationOfTuple Qrel.headVars (fun k => d (posOf k)) (Qrel.headVars i) =
              d (posOf i) := by
            rw [valuationOfTuple_eq]
            have hex : ∃ i', Qrel.headVars i' = Qrel.headVars i := ⟨i, rfl⟩
            simp only [hex, ↓reduceDIte]
            exact htmR _ _ (Classical.choose_spec hex)
          rw [h1, ← hposOf i, hval_j (posOf i)]
        rw [hcongr, hrelBody]
    · rintro ⟨htm, huncov_d, hevR⟩
      have htmR : TupleMatchesVars (fun i => d (posOf i)) Qrel.headVars := fun i₁ i₂ heq =>
        htm (posOf i₁) (posOf i₂) ((hposOf i₁).trans (heq.trans (hposOf i₂).symm))
      have hrelBody : Qrel.bodyFormula.eval db
          (valuationOfTuple Qrel.headVars (fun i => d (posOf i))) = 1 := by
        have h1 := (FOQuery.evalHead_apply Qrel.toFOQuery db _).symm.trans hevR
        change (if TupleMatchesVars (fun i => d (posOf i)) Qrel.headVars then
          Qrel.bodyFormula.eval db (valuationOfTuple Qrel.headVars fun i => d (posOf i))
          else 0) = 1 at h1
        split_ifs at h1
        exact h1
      have hval_j : ∀ j : Fin (arity Q.head),
          valuationOfTuple Q.headVars d (Q.headVars j) = d j := fun j => by
        rw [valuationOfTuple_eq]
        have hex : ∃ j', Q.headVars j' = Q.headVars j := ⟨j, rfl⟩
        simp only [hex, ↓reduceDIte]
        exact htm _ _ (Classical.choose_spec hex)
      refine (FOQuery.evalHead_apply Q.toFOQuery db' d).trans ?_
      change (if TupleMatchesVars d Q.headVars then
        Q.bodyFormula.eval db' (valuationOfTuple Q.headVars d) else 0) = 1
      split_ifs
      refine (hbody_iff _).mpr ⟨fun y hyF hnc => ?_, ?_⟩
      · rcases Finset.mem_image.mp hyF with ⟨j, _, rfl⟩
        rw [hval_j j]; exact huncov_d j hnc
      · have hcongr : Qrel.bodyFormula.eval db (valuationOfTuple Q.headVars d) =
            Qrel.bodyFormula.eval db (valuationOfTuple Qrel.headVars (fun i => d (posOf i))) := by
          apply FOFormula.eval_congr db
          intro x hx
          have hxR : x ∈ Qrel.freeVars := by
            have h' := Qrel.toFOQuery.headVars_eq_freeVars
            change x ∈ Qrel.toFOQuery.body.freeVars at hx; rw [← h'] at hx; exact hx
          rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
          have h1 : valuationOfTuple Qrel.headVars (fun k => d (posOf k)) (Qrel.headVars i) =
              d (posOf i) := by
            rw [valuationOfTuple_eq]
            have hex : ∃ i', Qrel.headVars i' = Qrel.headVars i := ⟨i, rfl⟩
            simp only [hex, ↓reduceDIte]
            exact htmR _ _ (Classical.choose_spec hex)
          rw [h1, ← hposOf i, hval_j (posOf i)]
        rw [hcongr, hrelBody]
  -- Projection is injective on `outs` (hence projected list is Nodup!)
  have hnd_proj : (outs.map fun p => (fun i => p.1 (posOf i), p.2)).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    rintro ⟨d₁, v₁⟩ hm₁ ⟨d₂, v₂⟩ hm₂ heq
    have hp₁ := (hiff (d₁, v₁)).mp hm₁
    have hp₂ := (hiff (d₂, v₂)).mp hm₂
    have hv₁ : v₁ = 1 := (BoolSemiring.ne_zero_iff_eq_one v₁).mp hp₁.2
    have hv₂ : v₂ = 1 := (BoolSemiring.ne_zero_iff_eq_one v₂).mp hp₂.2
    have hq₁ := (hQ_eval_iff d₁).mp (hp₁.1.trans hv₁)
    have hq₂ := (hQ_eval_iff d₂).mp (hp₂.1.trans hv₂)
    have hproj : ∀ i, d₁ (posOf i) = d₂ (posOf i) := fun i => congrFun (congrArg Prod.fst heq) i
    refine Prod.ext (funext fun j => ?_) (hv₁.trans hv₂.symm)
    dsimp only
    by_cases hcov : Q.IsCoveredVar (Q.headVars j)
    · have hfvR : Q.headVars j ∈ Qrel.freeVars :=
        (hrel.2 _).mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hcov⟩
      rcases Finset.mem_image.mp hfvR with ⟨i, _, hi⟩
      have hj_eq : Q.headVars j = Q.headVars (posOf i) := hi.symm.trans (hposOf i).symm
      rw [hq₁.1 j (posOf i) hj_eq, hq₂.1 j (posOf i) hj_eq, hproj i]
    · rw [hq₁.2.1 j hcov, hq₂.2.1 j hcov]
  refine ⟨σ₀, (1 + t_sc + t_scC + 6) + t_A,
    outs.map (fun p => (fun i => p.1 (posOf i), p.2)),
    .seq hprep_exec hexA, ?_, htr_proj htr, hnd_proj, fun ⟨t, v⟩ => ?_⟩
  · dsimp only [C_prep]
    have ht_sc' : t_sc ≤ 9 * db.size + 10 * L.rels.length + 1 := by
      have hlen : (List.finRange L.rels.length).length = L.rels.length := List.length_finRange
      nlinarith
    have ht_scC' : t_scC ≤ 3 * L.consts.length + 1 := by
      have hlen : (List.finRange L.consts.length).length = L.consts.length := List.length_finRange
      omega
    have htA' : t_A ≤ C_p * (db.size + 1) := by
      dsimp only [Database.sparseEncoding_size] at htA
      rwa [hdb'_sz] at htA
    change 1 + t_sc + t_scC + 6 + t_A ≤
      (9 + 10 * L.rels.length + 3 * L.consts.length + 20 + C_p) * (db.size + 1)
    nlinarith
  · constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨d, v'⟩, hd_mem, hpeq⟩
      have hp := (hiff (d, v')).mp hd_mem
      have hv' : v' = 1 := (BoolSemiring.ne_zero_iff_eq_one v').mp hp.2
      have hq := (hQ_eval_iff d).mp (hp.1.trans hv')
      have ht_eq : (fun i => d (posOf i)) = t := congrArg Prod.fst hpeq
      have hv_eq : v' = v := congrArg Prod.snd hpeq
      refine ⟨by rw [← ht_eq, hq.2.2, ← hv_eq, hv'], by rw [← hv_eq, hv']; exact one_ne_zero⟩
    · rintro ⟨hevR, hvne⟩
      have hv1 : v = 1 := (BoolSemiring.ne_zero_iff_eq_one v).mp hvne
      have hQrel1 : Qrel.toFOQuery.evalHead db t = 1 := hevR.trans hv1
      have htmR : TupleMatchesVars t Qrel.headVars := by
        by_contra hnt
        have h0 : Qrel.toFOQuery.evalHead db t = 0 :=
          (FOQuery.evalHead_apply Qrel.toFOQuery db t).trans
            (by change (if TupleMatchesVars t Qrel.headVars then _ else 0) = 0; simp [hnt])
        exact zero_ne_one (h0.symm.trans hQrel1)
      -- Extend `t` to `d : Fin (arity Q.head) → ℕ+` by setting uncovered vars to `1`
      let d : Fin (arity Q.head) → ℕ+ := fun j =>
        if h : ∃ i : Fin (arity Qrel.head), Qrel.headVars i = Q.headVars j then
          t (Classical.choose h)
        else 1
      have hd_pos : (fun i => d (posOf i)) = t := funext fun i => by
        have hex : ∃ i', Qrel.headVars i' = Q.headVars (posOf i) := ⟨i, (hposOf i).symm⟩
        simp only [d, hex, ↓reduceDIte]
        exact htmR _ _ ((Classical.choose_spec hex).trans (hposOf i))
      have htm_d : TupleMatchesVars d Q.headVars := fun j₁ j₂ heq => by
        by_cases h1 : ∃ i, Qrel.headVars i = Q.headVars j₁
        · have h2 : ∃ i, Qrel.headVars i = Q.headVars j₂ := by
            rcases h1 with ⟨i, hi⟩; exact ⟨i, hi.trans heq⟩
          simp only [d, h1, h2, ↓reduceDIte]
          exact htmR _ _ ((Classical.choose_spec h1).trans
            (heq.trans (Classical.choose_spec h2).symm))
        · have h2 : ¬ ∃ i, Qrel.headVars i = Q.headVars j₂ := fun ⟨i, hi⟩ =>
            h1 ⟨i, hi.trans heq.symm⟩
          simp only [d, h1, h2, ↓reduceDIte]
      have huncov_d : ∀ j, ¬ Q.IsCoveredVar (Q.headVars j) → d j = 1 := fun j hnc => by
        have hno : ¬ ∃ i, Qrel.headVars i = Q.headVars j := by
          rintro ⟨i, hi⟩
          have hcov : Q.IsCoveredVar (Qrel.headVars i) :=
            ((hrel.2 _).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).2
          exact hnc (hi ▸ hcov)
        simp only [d, hno, ↓reduceDIte]
      have hQd1 : Q.toFOQuery.evalHead db' d = 1 :=
        (hQ_eval_iff d).mpr ⟨htm_d, huncov_d, hd_pos ▸ hQrel1⟩
      have hd_mem : (d, (1 : BoolSemiring)) ∈ outs :=
        (hiff (d, 1)).mpr ⟨hQd1, one_ne_zero⟩
      exact List.mem_map.mpr ⟨(d, 1), hd_mem, Prod.ext hd_pos hv1.symm⟩

end ConstantDisjoint

end

end Papers.arxiv_2310_04118
