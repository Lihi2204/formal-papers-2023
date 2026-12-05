module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Andreea-Iulia
   Lefterovici, Antonio F. Rotundo, "A simple quantum algorithm to efficiently prepare sparse
   states", arXiv:2310.19309, https://arxiv.org/abs/2310.19309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2310_19309.Gates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimizing Controlled Gates by Pattern Merging (Appendix A)

Formalization of Appendix A (`app:optimization`, `alg:optimize_angles`, `main.tex:444-516`)
of Ramacciotti, Lefterovici, and Rotundo (`arXiv:2310.19309`).

## Main definitions

* `ControlBit`, `ControlPattern`: ternary control patterns over `{0, 1, 'e'}` (`main.tex:461-466`).
* `patternCtrlUnitary`, `patternDictUnitary`: exact `(k + 1)`-qubit unitary of a
  pattern-controlled gate and of a pattern dictionary `D`.
* `mergeableOnce`, `optimizeAnglesLiteral`: literal single-merge `Mergeable` and `OptimizeAngles`
  from Algorithm 6 (`alg:optimize_angles`, `main.tex:473-504`).
* `batchMergePass`, `optimizeAnglesBatched`: level-by-level batched repair implementing the
  halving analysis of `main.tex:513-515`.

## Main results

* `patternCtrlUnitary_merge`: merging two patterns differing in a single non-`'e'` bit with the
  same gate `U` preserves the exact `(k + 1)`-qubit unitary while reducing the control count by `1`
  (`main.tex:445-448`).
* `optimizeAnglesLiteral_preserves_unitary`: literal Algorithm 6 preserves the exact layer unitary.
* `optimizeAnglesLiteral_iters_eq_sub`, `optimizeAnglesLiteral_counterexample_cube2`: formal
  counterexample showing that literal single-merge `OptimizeAngles` requires `d - 1` iterations
  when reducing to size `1` (e.g. `3 > ⌊log₂ 4⌋ = 2` on the 2-qubit full cube `{0, 1}²`),
  disproving the `≤ log d` iteration claim at `main.tex:513-515` for the literal pseudocode.
* `optimizeAnglesBatched_preserves_unitary`, `optimizeAnglesBatched_rounds_le_log`,
  `optimizeAnglesBatched_ops_le`: the batched repair preserves the exact layer unitary, runs in
  at most `⌊log₂ d⌋` merge rounds, and uses at most `2 * d * k^2` (`O(d n^2)`) classical work.
-/

public section

namespace Papers.arxiv_2310_19309

open Cslib.Quantum Matrix Finset

/-! ### Ternary control patterns `{0, 1, 'e'}` -/

/-- A control-pattern symbol: controlled on `0`, controlled on `1`, or merged wildcard `'e'`
(`main.tex:461-465`). -/
inductive ControlBit
  | zero
  | one
  | wildcard
  deriving DecidableEq, Repr

/-- Whether a bit `b : Bool` matches a `ControlBit`. -/
def ControlBit.matches : ControlBit → Bool → Bool
  | .zero, b => !b
  | .one, b => b
  | .wildcard, _ => true

/-- Flip `zero ↔ one`, leaving `wildcard` unchanged. -/
def ControlBit.flip : ControlBit → ControlBit
  | .zero => .one
  | .one => .zero
  | .wildcard => .wildcard

/-- A `k`-qubit control pattern in `{0, 1, 'e'}^k`. -/
abbrev ControlPattern (k : ℕ) := Fin k → ControlBit

/-- Embed a concrete `k`-bit control string into `ControlPattern k`. -/
def ControlPattern.ofBits {k : ℕ} (x : Fin k → Bool) : ControlPattern k :=
  fun i => if x i then .one else .zero

/-- Whether a basis bit string `x : Fin k → Bool` matches pattern `p`. -/
def ControlPattern.matches {k : ℕ} (p : ControlPattern k) (x : Fin k → Bool) : Bool :=
  decide (∀ i : Fin k, (p i).matches (x i) = true)

/-- Number of active (non-wildcard) control qubits in pattern `p`. -/
def ControlPattern.controlCount {k : ℕ} (p : ControlPattern k) : ℕ :=
  (Finset.univ.filter fun i : Fin k => p i ≠ .wildcard).card

/-- Flip bit `i` of pattern `p` (`k'` in Algorithm 6, `main.tex:491`). -/
def ControlPattern.flipAt {k : ℕ} (p : ControlPattern k) (i : Fin k) : ControlPattern k :=
  Function.update p i (p i).flip

/-- Set bit `i` of pattern `p` to `'e'` (`k''` in Algorithm 6, `main.tex:495`). -/
def ControlPattern.mergeAt {k : ℕ} (p : ControlPattern k) (i : Fin k) : ControlPattern k :=
  Function.update p i .wildcard

/-- Two patterns are disjoint if no bit string matches both simultaneously. -/
def ControlPattern.Disjoint {k : ℕ} (p₁ p₂ : ControlPattern k) : Prop :=
  ∀ x : Fin k → Bool, ¬(p₁.matches x = true ∧ p₂.matches x = true)

theorem ControlPattern.Disjoint.symm {k : ℕ} {p₁ p₂ : ControlPattern k}
    (h : p₁.Disjoint p₂) : p₂.Disjoint p₁ :=
  fun x ⟨h2, h1⟩ => h x ⟨h1, h2⟩

theorem ControlPattern.flipAt_disjoint {k : ℕ} (p : ControlPattern k) (i : Fin k)
    (hi : p i ≠ .wildcard) : p.Disjoint (p.flipAt i) := by
  intro x ⟨h1, h2⟩
  simp only [ControlPattern.matches, decide_eq_true_eq] at h1 h2
  have hm1 := h1 i
  have hm2 := h2 i
  simp only [ControlPattern.flipAt, Function.update_self] at hm2
  cases hpi : p i with
  | wildcard => exact hi hpi
  | zero =>
    rw [hpi] at hm1 hm2
    cases hx : x i <;> simp [ControlBit.matches, ControlBit.flip, hx] at hm1 hm2
  | one =>
    rw [hpi] at hm1 hm2
    cases hx : x i <;> simp [ControlBit.matches, ControlBit.flip, hx] at hm1 hm2

theorem ControlPattern.matches_mergeAt {k : ℕ} (p : ControlPattern k) (i : Fin k)
    (hi : p i ≠ .wildcard) (x : Fin k → Bool) :
    (p.mergeAt i).matches x = (p.matches x || (p.flipAt i).matches x) := by
  rw [Bool.eq_iff_iff]
  simp only [ControlPattern.matches, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hm
    have hrest : ∀ j : Fin k, j ≠ i → (p j).matches (x j) = true := by
      intro j hj
      have := hm j
      simpa [ControlPattern.mergeAt, Function.update_of_ne hj] using this
    cases hpi : p i with
    | wildcard => exact (hi hpi).elim
    | zero =>
      cases hx : x i
      · left; intro j; by_cases hj : j = i
        · subst hj; simp [hpi, hx, ControlBit.matches]
        · exact hrest j hj
      · right; intro j; by_cases hj : j = i
        · subst hj; simp [ControlPattern.flipAt, hpi, hx, ControlBit.matches, ControlBit.flip]
        · simpa [ControlPattern.flipAt, Function.update_of_ne hj] using hrest j hj
    | one =>
      cases hx : x i
      · right; intro j; by_cases hj : j = i
        · subst hj; simp [ControlPattern.flipAt, hpi, hx, ControlBit.matches, ControlBit.flip]
        · simpa [ControlPattern.flipAt, Function.update_of_ne hj] using hrest j hj
      · left; intro j; by_cases hj : j = i
        · subst hj; simp [hpi, hx, ControlBit.matches]
        · exact hrest j hj
  · rintro (h | h) j
    · by_cases hj : j = i
      · subst hj; simp [ControlPattern.mergeAt, ControlBit.matches]
      · simpa [ControlPattern.mergeAt, Function.update_of_ne hj] using h j
    · by_cases hj : j = i
      · subst hj; simp [ControlPattern.mergeAt, ControlBit.matches]
      · have := h j
        simpa [ControlPattern.mergeAt, ControlPattern.flipAt, Function.update_of_ne hj] using this

theorem ControlPattern.disjoint_mergeAt {k : ℕ} {p q : ControlPattern k} {i : Fin k}
    (hi : p i ≠ .wildcard) (h1 : p.Disjoint q) (h2 : (p.flipAt i).Disjoint q) :
    (p.mergeAt i).Disjoint q := by
  intro x ⟨hm, hq⟩
  rw [ControlPattern.matches_mergeAt p i hi x, Bool.or_eq_true] at hm
  rcases hm with hp | hp'
  · exact h1 x ⟨hp, hq⟩
  · exact h2 x ⟨hp', hq⟩

/-- Merging reduces the active control count by exactly `1` (`main.tex:448`). -/
theorem ControlPattern.controlCount_mergeAt {k : ℕ} (p : ControlPattern k) (i : Fin k)
    (hi : p i ≠ .wildcard) :
    (p.mergeAt i).controlCount + 1 = p.controlCount := by
  unfold ControlPattern.controlCount
  have hsub : (Finset.univ.filter fun j : Fin k => p.mergeAt i j ≠ .wildcard) =
      (Finset.univ.filter fun j : Fin k => p j ≠ .wildcard).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    unfold ControlPattern.mergeAt
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hsub]
  have hmem : i ∈ Finset.univ.filter fun j : Fin k => p j ≠ .wildcard := by
    simp [hi]
  exact Finset.card_erase_add_one hmem

/-! ### Exact unitary semantics of pattern-controlled gates and gate merging -/

/-- `(k + 1)`-qubit unitary applying `U : Gate 1` to the last qubit `Fin.last k` when the first
`k` qubits match control pattern `p : ControlPattern k`, and the identity otherwise. -/
noncomputable def patternCtrlUnitary {k : ℕ} (p : ControlPattern k) (U : Gate 1) : Gate (k + 1) :=
  ⟨Matrix.of fun y x =>
      if Fin.init y = Fin.init x then
        if p.matches (Fin.init x) then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (Fin.last k))
            (fun _ => x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU := Matrix.mem_unitaryGroup_iff.mp U.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun z => (Fin.init z, z (Fin.last k))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun z => Fin.snoc_init_self z
        right_inv := fun ⟨x, b⟩ => by simp }
    rw [Fintype.sum_equiv e _ (fun (q : (Fin k → Bool) × Bool) =>
        (if Fin.init y = q.1 then
          if p.matches q.1 then
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (Fin.last k)) (fun _ => q.2)
          else if y (Fin.last k) = q.2 then 1 else 0
        else 0) *
        star (if Fin.init x = q.1 then
          if p.matches q.1 then
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => x (Fin.last k)) (fun _ => q.2)
          else if x (Fin.last k) = q.2 then 1 else 0
        else 0))
      (fun z => by simp [e]), Fintype.sum_prod_type]
    have hyx_iff : y = x ↔ Fin.init y = Fin.init x ∧ y (Fin.last k) = x (Fin.last k) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, h1, h2]
    rw [if_congr hyx_iff rfl rfl]
    by_cases hinit : Fin.init y = Fin.init x
    · rw [Finset.sum_eq_single (Fin.init x)]
      · simp only [hinit, ↓reduceIte, true_and]
        by_cases hm : p.matches (Fin.init x) = true
        · simp only [hm, ↓reduceIte]
          have h1 := congrFun (congrFun hU (fun _ => y (Fin.last k))) (fun _ => x (Fin.last k))
          rw [Matrix.mul_apply, Matrix.one_apply] at h1
          simp only [Matrix.star_apply] at h1
          let e1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
          have hsum1 : (∑ b : Bool,
              (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (Fin.last k)) (fun _ => b) *
                star ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                  (fun _ => x (Fin.last k)) (fun _ => b))) =
              ∑ z : Fin 1 → Bool,
                (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (Fin.last k)) z *
                  star ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                    (fun _ => x (Fin.last k)) z) :=
            Fintype.sum_equiv e1 _ _ fun _ => rfl
          rw [hsum1, h1]
          have heq1 : ((fun _ : Fin 1 => y (Fin.last k)) = fun _ => x (Fin.last k)) ↔
              y (Fin.last k) = x (Fin.last k) :=
            ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
          exact if_congr heq1 rfl rfl
        · simp only [hm, Fintype.sum_bool]
          cases y (Fin.last k) <;> cases x (Fin.last k) <;> simp
      · intro z _ hz
        simp [hinit, Ne.symm hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hinit, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : Fin.init x = z
      · subst hzx; simp [hinit]
      · simp [hzx]⟩

theorem patternCtrlUnitary_apply {k : ℕ} (p : ControlPattern k) (U : Gate 1)
    (y x : Fin (k + 1) → Bool) :
    (patternCtrlUnitary p U : Matrix _ _ ℂ) y x =
      if Fin.init y = Fin.init x then
        if p.matches (Fin.init x) then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (Fin.last k))
            (fun _ => x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0 := by rfl

private lemma patternCtrlUnitary_mul_apply_of_disjoint {k : ℕ} {p₁ p₂ : ControlPattern k}
    (hdisj : p₁.Disjoint p₂) (U₁ U₂ : Gate 1) (y x : Fin (k + 1) → Bool) :
    ((patternCtrlUnitary p₁ U₁ * patternCtrlUnitary p₂ U₂ : Gate (k + 1)) : Matrix _ _ ℂ) y x =
      if Fin.init y = Fin.init x then
        if p₁.matches (Fin.init x) then
          (U₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (Fin.last k))
            (fun _ => x (Fin.last k))
        else if p₂.matches (Fin.init x) then
          (U₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y (Fin.last k))
            (fun _ => x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
    { toFun := fun z => (Fin.init z, z (Fin.last k))
      invFun := fun q => Fin.snoc q.1 q.2
      left_inv := fun z => Fin.snoc_init_self z
      right_inv := fun ⟨x, b⟩ => by simp }
  rw [Fintype.sum_equiv e _ (fun (q : (Fin k → Bool) × Bool) =>
      (patternCtrlUnitary p₁ U₁ : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ) y
          (Fin.snoc q.1 q.2) *
        (patternCtrlUnitary p₂ U₂ : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ)
          (Fin.snoc q.1 q.2) x)
    (fun z => by simp [e]), Fintype.sum_prod_type]
  by_cases hinit : Fin.init y = Fin.init x
  · rw [ite_eq_left hinit, Finset.sum_eq_single (Fin.init x)]
    · simp only [patternCtrlUnitary_apply, Fin.init_snoc, Fin.snoc_last, hinit, ↓reduceIte,
        Fintype.sum_bool]
      by_cases hm1 : p₁.matches (Fin.init x) = true
      · have hm2 : p₂.matches (Fin.init x) = false :=
          Bool.eq_false_iff.mpr fun h2 => hdisj (Fin.init x) ⟨hm1, h2⟩
        simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]
        cases x (Fin.last k) <;> simp
      · simp only [hm1]
        by_cases hm2 : p₂.matches (Fin.init x) = true
        · simp only [hm2, ↓reduceIte]
          cases y (Fin.last k) <;> simp
        · simp only [hm2]
          cases y (Fin.last k) <;> cases x (Fin.last k) <;> simp
    · intro z _ hz
      simp [patternCtrlUnitary_apply, Fin.init_snoc, hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hinit]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [patternCtrlUnitary_apply, Fin.init_snoc]
    by_cases hzx : z = Fin.init x
    · subst hzx; simp [hinit]
    · simp [hzx]

/-- Disjoint pattern-controlled gates commute. -/
theorem patternCtrlUnitary_comm_of_disjoint {k : ℕ} {p₁ p₂ : ControlPattern k}
    (hdisj : p₁.Disjoint p₂) (U₁ U₂ : Gate 1) :
    patternCtrlUnitary p₁ U₁ * patternCtrlUnitary p₂ U₂ =
      patternCtrlUnitary p₂ U₂ * patternCtrlUnitary p₁ U₁ := by
  apply Subtype.ext
  ext y x
  rw [patternCtrlUnitary_mul_apply_of_disjoint hdisj,
    patternCtrlUnitary_mul_apply_of_disjoint hdisj.symm]
  split_ifs with hinit h1 h2
  · exact (hdisj (Fin.init x) ⟨h1, h2⟩).elim
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **Gate-merging soundness theorem (Appendix A, `main.tex:445-448`)**:
merging two gates controlled on patterns `p` and `p.flipAt i` (`p i ≠ wildcard`) with the same
single-qubit gate `U` produces the exact unitary of `patternCtrlUnitary (p.mergeAt i) U` while
reducing the number of control qubits by `1`. -/
theorem patternCtrlUnitary_merge {k : ℕ} (p : ControlPattern k) (i : Fin k)
    (hi : p i ≠ .wildcard) (U : Gate 1) :
    patternCtrlUnitary p U * patternCtrlUnitary (p.flipAt i) U =
      patternCtrlUnitary (p.mergeAt i) U := by
  apply Subtype.ext
  ext y x
  rw [patternCtrlUnitary_mul_apply_of_disjoint (p.flipAt_disjoint i hi), patternCtrlUnitary_apply,
    ControlPattern.matches_mergeAt p i hi (Fin.init x)]
  by_cases hinit : Fin.init y = Fin.init x
  · simp only [hinit, ↓reduceIte]
    cases p.matches (Fin.init x) <;> cases (p.flipAt i).matches (Fin.init x) <;> simp
  · simp [hinit]

/-! ### Pattern dictionaries and exact unitary preservation under merging -/

/-- A pattern dictionary mapping ternary control patterns to `(θ, φ)` angle pairs. -/
abbrev PatternDict (k : ℕ) := List (ControlPattern k × ℝ × ℝ)

/-- Pairwise disjointness invariant on a pattern dictionary. -/
def PatternDict.Disjoint {k : ℕ} (D : PatternDict k) : Prop :=
  D.Pairwise fun a b => a.1.Disjoint b.1

/-- Layer unitary `∏_{(p, (θ, φ)) ∈ D} ctrl_p-(P(φ) · R_y(θ))` of a pattern dictionary `D`. -/
noncomputable def patternDictUnitary {k : ℕ} (D : PatternDict k) : Gate (k + 1) :=
  (D.map fun e => patternCtrlUnitary e.1 (gatePhaseRy e.2.1 e.2.2)).prod

@[simp] theorem patternDictUnitary_nil {k : ℕ} :
    patternDictUnitary ([] : PatternDict k) = 1 := by rfl

@[simp] theorem patternDictUnitary_cons {k : ℕ} (e : ControlPattern k × ℝ × ℝ)
    (D : PatternDict k) :
    patternDictUnitary (e :: D) =
      patternCtrlUnitary e.1 (gatePhaseRy e.2.1 e.2.2) * patternDictUnitary D := by rfl

@[simp] theorem patternDictUnitary_append {k : ℕ} (D₁ D₂ : PatternDict k) :
    patternDictUnitary (D₁ ++ D₂) = patternDictUnitary D₁ * patternDictUnitary D₂ := by
  simp [patternDictUnitary]

private lemma patternCtrlUnitary_comm_dict {k : ℕ} (e : ControlPattern k × ℝ × ℝ)
    (D : PatternDict k) (hdisj : ∀ e' ∈ D, e.1.Disjoint e'.1) :
    patternCtrlUnitary e.1 (gatePhaseRy e.2.1 e.2.2) * patternDictUnitary D =
      patternDictUnitary D * patternCtrlUnitary e.1 (gatePhaseRy e.2.1 e.2.2) := by
  induction D with
  | nil => simp
  | cons d rest ih =>
    rw [patternDictUnitary_cons, ← mul_assoc,
      patternCtrlUnitary_comm_of_disjoint (hdisj d List.mem_cons_self),
      mul_assoc, ih (fun e' he' => hdisj e' (List.mem_cons_of_mem _ he')), ← mul_assoc]

/-- Remove the first occurrence of entry `target` from `D`, returning `some D'` if found. -/
noncomputable def removeEntry {k : ℕ} (target : ControlPattern k × ℝ × ℝ) :
    PatternDict k → Option (PatternDict k)
  | [] => none
  | e :: rest =>
    if e = target then some rest
    else (removeEntry target rest).map (e :: ·)

private lemma removeEntry_length {k : ℕ} {target : ControlPattern k × ℝ × ℝ} {D D' : PatternDict k}
    (h : removeEntry target D = some D') : D'.length + 1 = D.length := by
  induction D generalizing D' with
  | nil => simp [removeEntry] at h
  | cons e rest ih =>
    simp only [removeEntry] at h
    split_ifs at h with heq
    · cases h; simp
    · cases hrem : removeEntry target rest with
      | none => rw [hrem] at h; simp at h
      | some rest' =>
        rw [hrem] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have := ih hrem
        simp; omega

private lemma removeEntry_subset {k : ℕ} {target : ControlPattern k × ℝ × ℝ} {D D' : PatternDict k}
    (h : removeEntry target D = some D') : ∀ e ∈ D', e ∈ D := by
  induction D generalizing D' with
  | nil => simp [removeEntry] at h
  | cons e rest ih =>
    simp only [removeEntry] at h
    split_ifs at h with heq
    · cases h; intro x hx; exact List.mem_cons_of_mem _ hx
    · cases hrem : removeEntry target rest with
      | none => rw [hrem] at h; simp at h
      | some rest' =>
        rw [hrem] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrem x htail)

private lemma removeEntry_mem {k : ℕ} {target : ControlPattern k × ℝ × ℝ} {D D' : PatternDict k}
    (h : removeEntry target D = some D') : target ∈ D := by
  induction D generalizing D' with
  | nil => simp [removeEntry] at h
  | cons y ys ih =>
    simp only [removeEntry] at h
    split_ifs at h with hy
    · exact hy ▸ List.mem_cons_self
    · cases hr : removeEntry target ys with
      | none => rw [hr] at h; simp at h
      | some ys' => exact List.mem_cons_of_mem _ (ih hr)

private lemma removeEntry_disjoint {k : ℕ} {target : ControlPattern k × ℝ × ℝ}
    {D D' : PatternDict k} (hD : D.Disjoint) (h : removeEntry target D = some D') :
    D'.Disjoint ∧ ∀ e ∈ D', target.1.Disjoint e.1 := by
  induction D generalizing D' with
  | nil => simp [removeEntry] at h
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := List.pairwise_cons.mp hD
    simp only [removeEntry] at h
    split_ifs at h with heq
    · cases h; subst heq; exact ⟨hrest, he⟩
    · cases hrem : removeEntry target rest with
      | none => rw [hrem] at h; simp at h
      | some rest' =>
        rw [hrem] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hih := ih hrest hrem
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => he x (removeEntry_subset hrem x hx), hih.1⟩,
          fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htail
        · exact (he target (removeEntry_mem hrem)).symm
        · exact hih.2 x htail

private lemma removeEntry_unitary {k : ℕ} {target : ControlPattern k × ℝ × ℝ}
    {D D' : PatternDict k} (hD : D.Disjoint) (h : removeEntry target D = some D') :
    patternDictUnitary D =
      patternCtrlUnitary target.1 (gatePhaseRy target.2.1 target.2.2) * patternDictUnitary D' := by
  induction D generalizing D' with
  | nil => simp [removeEntry] at h
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := List.pairwise_cons.mp hD
    simp only [removeEntry] at h
    split_ifs at h with heq
    · cases h; subst heq; rfl
    · cases hrem : removeEntry target rest with
      | none => rw [hrem] at h; simp at h
      | some rest' =>
        rw [hrem] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rw [patternDictUnitary_cons, ih hrest hrem, ← mul_assoc,
          patternCtrlUnitary_comm_of_disjoint (he target (removeEntry_mem hrem)), mul_assoc,
          patternDictUnitary_cons]

/-- Find the first non-wildcard coordinate `i` such that `(e.1.flipAt i, e.2)` is in `rest`,
returning `(i, rest')` where `rest'` has that partner removed. -/
noncomputable def findPartner {k : ℕ} (e : ControlPattern k × ℝ × ℝ) (rest : PatternDict k) :
    Option (Fin k × PatternDict k) :=
  (List.finRange k).findSome? fun i =>
    if e.1 i ≠ .wildcard then
      (removeEntry (e.1.flipAt i, e.2) rest).map (i, ·)
    else none

private lemma findPartner_spec {k : ℕ} {e : ControlPattern k × ℝ × ℝ} {rest rest' : PatternDict k}
    {i : Fin k} (h : findPartner e rest = some (i, rest')) :
    e.1 i ≠ .wildcard ∧ removeEntry (e.1.flipAt i, e.2) rest = some rest' := by
  unfold findPartner at h
  obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hj with hnw
  cases hrem : removeEntry (e.1.flipAt j, e.2) rest with
  | none => rw [hrem] at hj; simp at hj
  | some r =>
    rw [hrem] at hj
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, rfl⟩
    exact ⟨hnw, hrem⟩

/-! ### Literal Algorithm 6 (`OptimizeAngles`, `alg:optimize_angles`) and counterexample -/

/-- Literal single-merge `Mergeable` function of Algorithm 6 (`main.tex:485-502`): finds the
first mergeable pair `(k, k')` in `D`, replaces it with `k''`, and returns immediately. -/
noncomputable def mergeableOnce {k : ℕ} : PatternDict k → Option (PatternDict k)
  | [] => none
  | e :: rest =>
    match findPartner e rest with
    | some (i, rest') => some ((e.1.mergeAt i, e.2) :: rest')
    | none => (mergeableOnce rest).map (e :: ·)

theorem mergeableOnce_length {k : ℕ} {D D' : PatternDict k}
    (h : mergeableOnce D = some D') : D'.length + 1 = D.length := by
  induction D generalizing D' with
  | nil => simp [mergeableOnce] at h
  | cons e rest ih =>
    simp only [mergeableOnce] at h
    cases hf : findPartner e rest with
    | some p =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      have hrem := (findPartner_spec hf).2
      have := removeEntry_length hrem
      simp; omega
    | none =>
      rw [hf] at h
      cases hm : mergeableOnce rest with
      | none => rw [hm] at h; simp at h
      | some rest' =>
        rw [hm] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have := ih hm
        simp; omega

theorem mergeableOnce_preserves_unitary {k : ℕ} {D D' : PatternDict k}
    (hD : D.Disjoint) (h : mergeableOnce D = some D') :
    D'.Disjoint ∧ patternDictUnitary D' = patternDictUnitary D := by
  induction D generalizing D' with
  | nil => simp [mergeableOnce] at h
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := List.pairwise_cons.mp hD
    simp only [mergeableOnce] at h
    cases hf : findPartner e rest with
    | some p =>
      rcases p with ⟨i, rest'⟩
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hnw, hrem⟩ := findPartner_spec hf
      obtain ⟨hrest'_disj, hflip_disj⟩ := removeEntry_disjoint hrest hrem
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx =>
        ControlPattern.disjoint_mergeAt hnw (he x (removeEntry_subset hrem x hx))
          (hflip_disj x hx), hrest'_disj⟩, ?_⟩
      rw [patternDictUnitary_cons, patternDictUnitary_cons, removeEntry_unitary hrest hrem,
        ← mul_assoc, patternCtrlUnitary_merge e.1 i hnw (gatePhaseRy e.2.1 e.2.2)]
    | none =>
      rw [hf] at h
      cases hm : mergeableOnce rest with
      | none => rw [hm] at h; simp at h
      | some rest' =>
        rw [hm] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        -- Helper: every pattern in `rest'` is disjoint from `e.1` because merging only unions pairs
        -- from `rest`, each disjoint from `e.1`.
        have hdisj_e : ∀ D₁ D₂ : PatternDict k, (∀ x ∈ D₁, e.1.Disjoint x.1) →
            mergeableOnce D₁ = some D₂ → ∀ x ∈ D₂, e.1.Disjoint x.1 := by
          intro D₁
          induction D₁ with
          | nil => intro _ _ hm'; simp [mergeableOnce] at hm'
          | cons a as iha =>
            intro D₂ ha hm'
            simp only [mergeableOnce] at hm'
            cases hf' : findPartner a as with
            | some q =>
              rcases q with ⟨j, as'⟩
              rw [hf'] at hm'
              simp only [Option.some.injEq] at hm'
              subst hm'
              obtain ⟨hnw', hrem'⟩ := findPartner_spec hf'
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hxt
              · exact (ControlPattern.disjoint_mergeAt hnw' (ha a List.mem_cons_self).symm
                  (ha _ (List.mem_cons_of_mem _ (removeEntry_mem hrem'))).symm).symm
              · exact ha x (List.mem_cons_of_mem _ (removeEntry_subset hrem' x hxt))
            | none =>
              rw [hf'] at hm'
              cases hm'' : mergeableOnce as with
              | none => rw [hm''] at hm'; simp at hm'
              | some as' =>
                rw [hm''] at hm'
                simp only [Option.map_some, Option.some.injEq] at hm'
                subst hm'
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hxt
                · exact ha x List.mem_cons_self
                · exact iha as' (fun y hy => ha y (List.mem_cons_of_mem _ hy)) hm'' x hxt
        obtain ⟨hrest'_disj, hunit⟩ := ih hrest hm
        refine ⟨List.pairwise_cons.mpr ⟨hdisj_e rest rest' he hm, hrest'_disj⟩, ?_⟩
        rw [patternDictUnitary_cons, patternDictUnitary_cons, hunit]

/-- Literal Algorithm 6 (`alg:optimize_angles`, `main.tex:477-483`), returning `(finalDict, merges)`
where `merges` counts the number of successful `Mergeable` calls inside the `while` loop. -/
noncomputable def optimizeAnglesLiteral {k : ℕ} (D : PatternDict k) : PatternDict k × ℕ :=
  if hlen : 1 < D.length then
    match hm : mergeableOnce D with
    | some D' =>
      have hdec : D'.length < D.length := by have := mergeableOnce_length hm; omega
      let res := optimizeAnglesLiteral D'
      (res.1, res.2 + 1)
    | none => (D, 0)
  else (D, 0)
termination_by D.length

private lemma optimizeAnglesLiteral_step {k : ℕ} {D D' : PatternDict k}
    (hlen : 1 < D.length) (hm : mergeableOnce D = some D') :
    optimizeAnglesLiteral D =
      ((optimizeAnglesLiteral D').1, (optimizeAnglesLiteral D').2 + 1) := by
  rw [optimizeAnglesLiteral, dite_eq_left hlen]
  split
  · rename_i D'' heq; rw [hm] at heq; cases heq; rfl
  · rename_i heq; rw [hm] at heq; cases heq

private lemma optimizeAnglesLiteral_none {k : ℕ} {D : PatternDict k}
    (hlen : 1 < D.length) (hm : mergeableOnce D = none) :
    optimizeAnglesLiteral D = (D, 0) := by
  rw [optimizeAnglesLiteral, dite_eq_left hlen]
  split
  · rename_i D'' heq; rw [hm] at heq; cases heq
  · rfl

/-- Literal Algorithm 6 preserves the exact layer unitary. -/
theorem optimizeAnglesLiteral_preserves_unitary {k : ℕ} (D : PatternDict k) (hD : D.Disjoint) :
    (optimizeAnglesLiteral D).1.Disjoint ∧
      patternDictUnitary (optimizeAnglesLiteral D).1 = patternDictUnitary D := by
  induction hlen : D.length using Nat.strong_induction_on generalizing D with
  | ind m ih =>
    by_cases h1 : 1 < D.length
    · cases hm : mergeableOnce D with
      | none =>
        rw [optimizeAnglesLiteral_none h1 hm]
        exact ⟨hD, rfl⟩
      | some D' =>
        rw [optimizeAnglesLiteral_step h1 hm]
        have hlt : D'.length < D.length := by have := mergeableOnce_length hm; omega
        obtain ⟨hD', hu⟩ := mergeableOnce_preserves_unitary hD hm
        obtain ⟨hf, huf⟩ := ih D'.length (by omega) D' hD' rfl
        exact ⟨hf, huf.trans hu⟩
    · rw [optimizeAnglesLiteral, dite_eq_right h1]
      exact ⟨hD, rfl⟩

/-- Exact iteration count of literal Algorithm 6: since every call to single-merge `Mergeable`
decreases `D.length` by exactly `1`, the number of merge iterations equals
`D.length - (optimizeAnglesLiteral D).1.length`. -/
theorem optimizeAnglesLiteral_iters_eq_sub {k : ℕ} (D : PatternDict k) :
    (optimizeAnglesLiteral D).2 + (optimizeAnglesLiteral D).1.length = D.length := by
  induction hlen : D.length using Nat.strong_induction_on generalizing D with
  | ind m ih =>
    by_cases h1 : 1 < D.length
    · cases hm : mergeableOnce D with
      | none =>
        rw [optimizeAnglesLiteral_none h1 hm]
        simp [hlen]
      | some D' =>
        rw [optimizeAnglesLiteral_step h1 hm]
        have hlen' := mergeableOnce_length hm
        have hrec := ih D'.length (by omega) D' rfl
        dsimp only
        omega
    · rw [optimizeAnglesLiteral, dite_eq_right h1]
      simp [hlen]

/-- Formalization note counterexample (`app:optimization`, `alg:optimize_angles`,
`main.tex:473-516`): on the 4-entry 2-qubit cube `D = {00, 01, 10, 11}` with identical
angles `(θ, φ)`, literal Algorithm 6 reduces `D` to a single wildcard gate `'ee'` in
**3** `while`-loop iterations, strictly exceeding `⌊log₂ 4⌋ = 2` (disproving the `≤ log d`
iteration bound claimed at `main.tex:513-515` for literal single-merge `Mergeable`). -/
theorem optimizeAnglesLiteral_counterexample_cube2 (θ φ : ℝ) :
    let D : PatternDict 2 :=
      [ (ControlPattern.ofBits (natToBits 2 0), (θ, φ))
      , (ControlPattern.ofBits (natToBits 2 1), (θ, φ))
      , (ControlPattern.ofBits (natToBits 2 2), (θ, φ))
      , (ControlPattern.ofBits (natToBits 2 3), (θ, φ)) ]
    D.length = 4 ∧
      (optimizeAnglesLiteral D).1.length = 1 ∧
      (optimizeAnglesLiteral D).2 = 3 ∧
      Nat.log 2 D.length < (optimizeAnglesLiteral D).2 := by
  dsimp only
  set p0 := ControlPattern.ofBits (natToBits 2 0)
  set p1 := ControlPattern.ofBits (natToBits 2 1)
  set p2 := ControlPattern.ofBits (natToBits 2 2)
  set p3 := ControlPattern.ofBits (natToBits 2 3)
  set pe0 := p0.mergeAt 0
  set pe1 := p1.mergeAt 0
  set pee := pe0.mergeAt 1
  have hp0 : ∀ i : Fin 2, p0 i = .zero := by
    intro i; fin_cases i <;> simp [p0, ControlPattern.ofBits, Fin.snoc]
  have hp1_0 : p1 0 = .zero := by simp [p1, ControlPattern.ofBits, Fin.snoc]
  have hp1_1 : p1 1 = .one := by simp [p1, ControlPattern.ofBits, Fin.snoc]
  have hp2_0 : p2 0 = .one := by simp [p2, ControlPattern.ofBits, Fin.snoc]
  have hp2_1 : p2 1 = .zero := by simp [p2, ControlPattern.ofBits, Fin.snoc]
  have hp3 : ∀ i : Fin 2, p3 i = .one := by
    intro i; fin_cases i <;> simp [p3, ControlPattern.ofBits, Fin.snoc]
  have h0_f0 : p0.flipAt 0 = p2 := by
    funext i; fin_cases i <;>
      simp [ControlPattern.flipAt, ControlBit.flip, hp0, hp2_0, hp2_1]
  have h1_f0 : p1.flipAt 0 = p3 := by
    funext i; fin_cases i <;>
      simp [ControlPattern.flipAt, ControlBit.flip, hp1_0, hp1_1, hp3]
  have he0_f1 : pe0.flipAt 1 = pe1 := by
    funext i; fin_cases i <;>
      simp [pe0, pe1, ControlPattern.flipAt, ControlPattern.mergeAt, ControlBit.flip, hp0, hp1_1]
  have hne_12 : p1 ≠ p2 := fun h => by
    have := congrFun h 0; simp [hp1_0, hp2_0] at this
  have hne_e0_f1_1 : pe0.flipAt 1 ≠ p1 := fun h => by
    have := congrFun h 0; simp [pe0, ControlPattern.flipAt, ControlPattern.mergeAt, hp1_0] at this
  have hne_e0_f1_3 : pe0.flipAt 1 ≠ p3 := fun h => by
    have := congrFun h 0; simp [pe0, ControlPattern.flipAt, ControlPattern.mergeAt, hp3] at this
  have hp0_nw : p0 0 ≠ .wildcard := by simp [hp0]
  have hp1_nw : p1 0 ≠ .wildcard := by simp [hp1_0]
  have hpe0_0 : pe0 0 = .wildcard := by simp [pe0, ControlPattern.mergeAt]
  have hpe0_1 : pe0 1 ≠ .wildcard := by simp [pe0, ControlPattern.mergeAt, hp0]
  have hm1 : mergeableOnce [(p0, (θ, φ)), (p1, (θ, φ)), (p2, (θ, φ)), (p3, (θ, φ))] =
      some [(pe0, (θ, φ)), (p1, (θ, φ)), (p3, (θ, φ))] := by
    have hf : findPartner (p0, (θ, φ)) [(p1, (θ, φ)), (p2, (θ, φ)), (p3, (θ, φ))] =
        some (0, [(p1, (θ, φ)), (p3, (θ, φ))]) := by
      simp [findPartner, List.finRange, hp0_nw, h0_f0, removeEntry, hne_12]
    simp [mergeableOnce, hf, pe0]
  have hm2 : mergeableOnce [(pe0, (θ, φ)), (p1, (θ, φ)), (p3, (θ, φ))] =
      some [(pe0, (θ, φ)), (pe1, (θ, φ))] := by
    have hf1 : findPartner (pe0, (θ, φ)) [(p1, (θ, φ)), (p3, (θ, φ))] = none := by
      simp [findPartner, List.finRange, hpe0_0, hpe0_1, removeEntry, hne_e0_f1_1.symm,
        hne_e0_f1_3.symm]
    have hf2 : findPartner (p1, (θ, φ)) [(p3, (θ, φ))] = some (0, []) := by
      simp [findPartner, List.finRange, hp1_nw, h1_f0, removeEntry]
    simp [mergeableOnce, hf1, hf2, pe1]
  have hm3 : mergeableOnce [(pe0, (θ, φ)), (pe1, (θ, φ))] = some [(pee, (θ, φ))] := by
    have hf : findPartner (pe0, (θ, φ)) [(pe1, (θ, φ))] = some (1, []) := by
      simp [findPartner, List.finRange, hpe0_0, hpe0_1, he0_f1, removeEntry]
    simp [mergeableOnce, hf, pee]
  have hstep1 := optimizeAnglesLiteral_step (by simp) hm1
  have hstep2 := optimizeAnglesLiteral_step (by simp) hm2
  have hstep3 := optimizeAnglesLiteral_step (by simp) hm3
  have hstep4 : optimizeAnglesLiteral [(pee, (θ, φ))] = ([(pee, (θ, φ))], 0) := by
    rw [optimizeAnglesLiteral, dite_eq_right (by simp)]
  have hres : optimizeAnglesLiteral [(p0, (θ, φ)), (p1, (θ, φ)), (p2, (θ, φ)), (p3, (θ, φ))] =
      ([(pee, (θ, φ))], 3) := by
    rw [hstep1, hstep2, hstep3, hstep4]
  rw [hres]
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [List.length_cons, List.length_nil]
  decide

/-! ### Repaired level-by-level batched `OptimizeAngles` (`O(log d)` rounds, `O(d n^2)` work) -/

/-- One greedy matching pass (`batchMergePass`): greedily pairs disjoint mergeable entries in `D`,
returning `(merged, unmerged)`. Every merged entry consumes two distinct entries of `D`, so
`2 * merged.length + unmerged.length = D.length`. -/
noncomputable def batchMergePass {k : ℕ} : PatternDict k → PatternDict k × PatternDict k
  | [] => ([], [])
  | e :: rest =>
    match _hf : findPartner e rest with
    | some (i, rest') =>
      let res := batchMergePass rest'
      ((e.1.mergeAt i, e.2) :: res.1, res.2)
    | none =>
      let res := batchMergePass rest
      (res.1, e :: res.2)
termination_by D => D.length
decreasing_by
  · have := removeEntry_length (findPartner_spec _hf).2; simp; omega
  · simp

theorem batchMergePass_length_eq {k : ℕ} (D : PatternDict k) :
    2 * (batchMergePass D).1.length + (batchMergePass D).2.length = D.length := by
  induction hlen : D.length using Nat.strong_induction_on generalizing D with
  | ind m ih =>
    match D with
    | [] => simp [batchMergePass] at hlen ⊢; omega
    | e :: rest =>
      rw [batchMergePass]
      cases hf : findPartner e rest with
      | some p =>
        rcases p with ⟨i, rest'⟩
        dsimp only
        have hrem := removeEntry_length (findPartner_spec hf).2
        have hrec := ih rest'.length (by simp at hlen; omega) rest' rfl
        simp only [List.length_cons] at hlen ⊢; omega
      | none =>
        dsimp only
        have hrec := ih rest.length (by simp at hlen; omega) rest rfl
        simp only [List.length_cons] at hlen ⊢; omega

/-- Every batch merge pass at least halves the active dictionary size:
`(batchMergePass D).1.length ≤ D.length / 2` (`main.tex:513-514`). -/
theorem batchMergePass_merged_length_le {k : ℕ} (D : PatternDict k) :
    (batchMergePass D).1.length ≤ D.length / 2 := by
  have := batchMergePass_length_eq D
  omega

private lemma batchMergePass_disjoint_external {k : ℕ} (p : ControlPattern k) (D : PatternDict k)
    (hp : ∀ e ∈ D, p.Disjoint e.1) :
    ∀ e ∈ (batchMergePass D).1 ++ (batchMergePass D).2, p.Disjoint e.1 := by
  induction hlen : D.length using Nat.strong_induction_on generalizing D with
  | ind m ih =>
    match D with
    | [] => simp [batchMergePass]
    | e :: rest =>
      rw [batchMergePass]
      cases hf : findPartner e rest with
      | some q =>
        rcases q with ⟨i, rest'⟩
        obtain ⟨hnw, hrem⟩ := findPartner_spec hf
        have hrem_len := removeEntry_length hrem
        have hrec := ih rest'.length (by simp at hlen; omega) rest'
          (fun x hx => hp x (List.mem_cons_of_mem _ (removeEntry_subset hrem x hx))) rfl
        intro x hx
        simp only [List.cons_append, List.mem_cons] at hx
        rcases hx with rfl | htail
        · exact (ControlPattern.disjoint_mergeAt hnw (hp e List.mem_cons_self).symm
            (hp _ (List.mem_cons_of_mem _ (removeEntry_mem hrem))).symm).symm
        · exact hrec x htail
      | none =>
        have hrec := ih rest.length (by simp at hlen; omega) rest
          (fun x hx => hp x (List.mem_cons_of_mem _ hx)) rfl
        intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hm | rfl | hu
        · exact hrec x (List.mem_append_left _ hm)
        · exact hp x List.mem_cons_self
        · exact hrec x (List.mem_append_right _ hu)

/-- `batchMergePass` preserves both pairwise disjointness and the exact layer unitary. -/
theorem batchMergePass_preserves_unitary {k : ℕ} (D : PatternDict k) (hD : D.Disjoint) :
    ((batchMergePass D).1 ++ (batchMergePass D).2).Disjoint ∧
      patternDictUnitary ((batchMergePass D).1 ++ (batchMergePass D).2) =
        patternDictUnitary D := by
  induction hlen : D.length using Nat.strong_induction_on generalizing D with
  | ind m ih =>
    match D with
    | [] => simp [batchMergePass, PatternDict.Disjoint]
    | e :: rest =>
      obtain ⟨he, hrest⟩ := List.pairwise_cons.mp hD
      rw [batchMergePass]
      cases hf : findPartner e rest with
      | some q =>
        rcases q with ⟨i, rest'⟩
        obtain ⟨hnw, hrem⟩ := findPartner_spec hf
        have hrem_len := removeEntry_length hrem
        obtain ⟨hrest'_disj, hflip_disj⟩ := removeEntry_disjoint hrest hrem
        obtain ⟨hrec_disj, hrec_unit⟩ := ih rest'.length (by simp at hlen; omega) rest'
          hrest'_disj rfl
        have hme_disj : ∀ x ∈ (batchMergePass rest').1 ++ (batchMergePass rest').2,
            (e.1.mergeAt i).Disjoint x.1 :=
          batchMergePass_disjoint_external (e.1.mergeAt i) rest' fun x hx =>
            ControlPattern.disjoint_mergeAt hnw (he x (removeEntry_subset hrem x hx))
              (hflip_disj x hx)
        refine ⟨List.pairwise_cons.mpr ⟨hme_disj, hrec_disj⟩, ?_⟩
        rw [List.cons_append, patternDictUnitary_cons, hrec_unit, patternDictUnitary_cons,
          removeEntry_unitary hrest hrem, ← mul_assoc,
          patternCtrlUnitary_merge e.1 i hnw (gatePhaseRy e.2.1 e.2.2)]
      | none =>
        dsimp only
        obtain ⟨hrec_disj, hrec_unit⟩ := ih rest.length (by simp at hlen; omega) rest hrest rfl
        have he_disj := batchMergePass_disjoint_external e.1 rest he
        refine ⟨?_, ?_⟩
        · unfold PatternDict.Disjoint at hrec_disj ⊢
          rw [List.pairwise_append] at hrec_disj ⊢
          refine ⟨hrec_disj.1, List.pairwise_cons.mpr ⟨fun x hx =>
            he_disj x (List.mem_append_right _ hx), hrec_disj.2.1⟩, fun a ha b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hbt
          · exact (he_disj a (List.mem_append_left _ ha)).symm
          · exact hrec_disj.2.2 a ha b hbt
        · rw [patternDictUnitary_append, patternDictUnitary_cons,
            ← mul_assoc, ← patternCtrlUnitary_comm_dict e (batchMergePass rest).1
              (fun x hx => he_disj x (List.mem_append_left _ hx)),
            mul_assoc, ← patternDictUnitary_append, hrec_unit, patternDictUnitary_cons]

/-- Recursive level-by-level batched optimizer, tracking `(resultDict, rounds, classicalOps)`
where each round on active dictionary `active` accounts for `active.length * k^2` work
(`main.tex:508-516`). -/
noncomputable def optimizeAnglesBatchedAux {k : ℕ} (active done : PatternDict k) :
    PatternDict k × ℕ × ℕ :=
  if h1 : 1 < active.length then
    let res := batchMergePass active
    let passOps := active.length * k ^ 2
    if hne : res.1.length = 0 then
      (res.2 ++ done, 0, passOps)
    else
      have hdec : res.1.length < active.length := by
        have := batchMergePass_merged_length_le active; dsimp only [res]; omega
      let next := optimizeAnglesBatchedAux res.1 (res.2 ++ done)
      (next.1, next.2.1 + 1, passOps + next.2.2)
  else
    (active ++ done, 0, 0)
termination_by active.length

/-- Repaired batched `OptimizeAngles` (`app:optimization`, `main.tex:506-516`), returning
`(optimizedDict, mergeRounds, classicalWork)`. -/
noncomputable def optimizeAnglesBatched {k : ℕ} (D : PatternDict k) : PatternDict k × ℕ × ℕ :=
  optimizeAnglesBatchedAux D []

private lemma optimizeAnglesBatchedAux_preserves_unitary {k : ℕ}
    (active done : PatternDict k) (hdisj : (active ++ done).Disjoint) :
    (optimizeAnglesBatchedAux active done).1.Disjoint ∧
      patternDictUnitary (optimizeAnglesBatchedAux active done).1 =
        patternDictUnitary (active ++ done) := by
  induction hlen : active.length using Nat.strong_induction_on generalizing active done with
  | ind m ih =>
    by_cases h1 : 1 < active.length
    · rw [optimizeAnglesBatchedAux, dite_eq_left h1]
      dsimp only
      have hact_disj : active.Disjoint := (List.pairwise_append.mp hdisj).1
      have hdone_disj : done.Disjoint := (List.pairwise_append.mp hdisj).2.1
      have hcross : ∀ a ∈ active, ∀ b ∈ done, a.1.Disjoint b.1 :=
        (List.pairwise_append.mp hdisj).2.2
      obtain ⟨hp_disj, hp_unit⟩ := batchMergePass_preserves_unitary active hact_disj
      by_cases hne : (batchMergePass active).1.length = 0
      · rw [dite_eq_left hne]
        have hnil : (batchMergePass active).1 = [] := List.eq_nil_of_length_eq_zero hne
        rw [hnil, List.nil_append] at hp_disj hp_unit
        have hcross' : ∀ a ∈ (batchMergePass active).2, ∀ b ∈ done, a.1.Disjoint b.1 := by
          intro a ha b hb
          exact (batchMergePass_disjoint_external b.1 active
            (fun x hx => (hcross x hx b hb).symm) a (List.mem_append_right _ ha)).symm
        refine ⟨List.pairwise_append.mpr ⟨hp_disj, hdone_disj, hcross'⟩, ?_⟩
        rw [patternDictUnitary_append, patternDictUnitary_append, hp_unit]
      · rw [dite_eq_right hne]
        have hlt : (batchMergePass active).1.length < active.length := by
          have := batchMergePass_merged_length_le active; omega
        have hnew_disj :
            ((batchMergePass active).1 ++ ((batchMergePass active).2 ++ done)).Disjoint := by
          unfold PatternDict.Disjoint
          rw [← List.append_assoc, List.pairwise_append]
          refine ⟨hp_disj, hdone_disj, fun a ha b hb => ?_⟩
          exact (batchMergePass_disjoint_external b.1 active
            (fun x hx => (hcross x hx b hb).symm) a ha).symm
        obtain ⟨hf_disj, hf_unit⟩ := ih (batchMergePass active).1.length (by omega)
          (batchMergePass active).1 ((batchMergePass active).2 ++ done) hnew_disj rfl
        refine ⟨hf_disj, ?_⟩
        rw [hf_unit, ← List.append_assoc, patternDictUnitary_append, hp_unit,
          ← patternDictUnitary_append]
    · rw [optimizeAnglesBatchedAux, dite_eq_right h1]
      exact ⟨hdisj, rfl⟩

/-- **Unitary soundness of repaired batched `OptimizeAngles`**: preserves both disjointness and
the exact layer unitary `patternDictUnitary D`. -/
theorem optimizeAnglesBatched_preserves_unitary {k : ℕ} (D : PatternDict k) (hD : D.Disjoint) :
    (optimizeAnglesBatched D).1.Disjoint ∧
      patternDictUnitary (optimizeAnglesBatched D).1 = patternDictUnitary D := by
  simpa [optimizeAnglesBatched] using
    optimizeAnglesBatchedAux_preserves_unitary D [] (by simpa using hD)

private lemma optimizeAnglesBatchedAux_rounds_le_log {k : ℕ}
    (active done : PatternDict k) :
    (optimizeAnglesBatchedAux active done).2.1 ≤ Nat.log 2 active.length := by
  induction hlen : active.length using Nat.strong_induction_on generalizing active done with
  | ind m ih =>
    by_cases h1 : 1 < active.length
    · rw [optimizeAnglesBatchedAux, dite_eq_left h1]
      dsimp only
      by_cases hne : (batchMergePass active).1.length = 0
      · rw [dite_eq_left hne]; exact Nat.zero_le _
      · rw [dite_eq_right hne]
        have hhalf := batchMergePass_merged_length_le active
        have hrec := ih (batchMergePass active).1.length (by omega)
          (batchMergePass active).1 ((batchMergePass active).2 ++ done) rfl
        have hpos : 0 < (batchMergePass active).1.length := Nat.pos_of_ne_zero hne
        have hlog : Nat.log 2 (batchMergePass active).1.length + 1 ≤ Nat.log 2 active.length := by
          calc Nat.log 2 (batchMergePass active).1.length + 1
              ≤ Nat.log 2 (active.length / 2) + 1 :=
                Nat.add_le_add_right (Nat.log_mono_right hhalf) 1
            _ = Nat.log 2 active.length :=
                (Nat.log_of_one_lt_of_le (by norm_num) (by omega)).symm
        rw [← hlen]
        exact (Nat.add_le_add_right hrec 1).trans hlog
    · rw [optimizeAnglesBatchedAux, dite_eq_right h1]
      exact Nat.zero_le _

/-- **Logarithmic round bound for repaired batched `OptimizeAngles` (`main.tex:513-515`)**:
the batched optimizer executes at most `⌊log₂ d⌋` merge rounds. -/
theorem optimizeAnglesBatched_rounds_le_log {k : ℕ} (D : PatternDict k) :
    (optimizeAnglesBatched D).2.1 ≤ Nat.log 2 D.length :=
  optimizeAnglesBatchedAux_rounds_le_log D []

private lemma optimizeAnglesBatchedAux_ops_le {k : ℕ} (active done : PatternDict k) :
    (optimizeAnglesBatchedAux active done).2.2 ≤ 2 * active.length * k ^ 2 := by
  induction hlen : active.length using Nat.strong_induction_on generalizing active done with
  | ind m ih =>
    by_cases h1 : 1 < active.length
    · rw [optimizeAnglesBatchedAux, dite_eq_left h1]
      dsimp only
      by_cases hne : (batchMergePass active).1.length = 0
      · rw [dite_eq_left hne]; dsimp only; nlinarith
      · rw [dite_eq_right hne]
        have hhalf := batchMergePass_merged_length_le active
        have hrec := ih (batchMergePass active).1.length (by omega)
          (batchMergePass active).1 ((batchMergePass active).2 ++ done) rfl
        have h2 : 2 * (batchMergePass active).1.length ≤ active.length := by omega
        have hmul : 2 * (batchMergePass active).1.length * k ^ 2 ≤ active.length * k ^ 2 :=
          Nat.mul_le_mul_right (k ^ 2) h2
        dsimp only
        rw [← hlen, two_mul, add_mul]
        omega
    · rw [optimizeAnglesBatchedAux, dite_eq_right h1]
      exact Nat.zero_le _

/-- **Classical complexity bound for repaired batched `OptimizeAngles` (`main.tex:506`)**:
since active dictionary size halves each round, total classical work is bounded by
`2 * d * k^2` (`O(d n^2)`, hence a fortiori `O(d n^2 log d)`). -/
theorem optimizeAnglesBatched_ops_le {k : ℕ} (D : PatternDict k) :
    (optimizeAnglesBatched D).2.2 ≤ 2 * D.length * k ^ 2 :=
  optimizeAnglesBatchedAux_ops_le D []

end Papers.arxiv_2310_19309

