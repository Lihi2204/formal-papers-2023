/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Zak P. Tonks, Ali K.
   Uncu, "A Poly-algorithmic Approach to Quantifier Elimination", arXiv:2302.06814,
   https://arxiv.org/abs/2302.06814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06814.PointCurtainCAD
public import Papers.arxiv_2302_06814.VirtualTermSubstitution
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.RealAlgebraic.CAD.Lazard.Basic
import TauCeti.Geometry.RealAlgebraic.LazardInvariant

/-!
# Poly-Algorithmic Quantifier Elimination and the Piano Movers Problem

This module formalizes Section 4 (`main.tex:362-435`) and the worked
algebraic case study of Section 6.1 (`main.tex:471-484`, Piano Movers Problem) of
Davenport–Tonks–Uncu (`arXiv:2302.06814`):

* **VTS termination state and canonical Boolean distribution** (`eqn:vts-termination`,
  `main.tex:375`): homogeneous quantifier blocks distribute over their canonical Boolean
  operator (`∃` over `∨`, `∀` over `∧`, `homogeneousBlock_distrib_canonicalBool`,
  `homogeneousBlock_distrib_canonicalList`), enabling VTS to hand off remaining ineligible
  IQERs at their respective quantifier levels to CAD (`vtsTerminationFormula`,
  `vts_termination_distrib_iqers`).
* **Poly-algorithmic soundness, early termination, and incremental CAD extension**
  (`main.tex:380-422`):
  - `polyAlgorithm_sound` (Step 4, `main.tex:396`): combining simplified VTS leaf formulas with
    CAD quantifier-free equivalents of ineligible IQERs under the canonical operator `B` yields
    an exact QE solution.
  - `polyAlgorithm_early_termination_exists`, `polyAlgorithm_early_termination_forall`,
    `polyAlgorithm_fully_quantified_dichotomy` (Steps 2–3, `main.tex:384, 395, 405`): finding a
    single meaningful truth value terminates the poly-algorithm immediately.
  - `incremental_cad_extend_one`, `lazardProjDown`, `incremental_cad_extend_multi`,
    `incremental_cad_extend_multi_repurpose` (`sect:polyalg-var-strategy`, `main.tex:420-421`):
    extending an existing analytic CAD by newly quantified variables preserves all existing base
    cells without relifting while achieving Lazard-valuation and sign invariance on arbitrary
    polynomial families.
  - `polyAlgorithm_exists_qe`, `polyAlgorithm_exists_qe_tarski`: end-to-end poly-algorithmic QE
    existence combining VTS and CAD.
* **Section 6.1 Piano Movers Problem (`main.tex:471-484`, after Yang & Zeng 2006)**:
  - Exact prenex formula `pianoMoversFormula` / `pianoMoversPrenex` (`main.tex:476-477`).
  - Level-3 common polynomial `pianoMoversPoly` (`-a⁶ + a⁴r² + 2a⁵ - 2a³r² - 2a⁴ + a²r²`,
    `main.tex:482`) and its exact factorization `-(a² · pianoMoversQuartic)`
    (`pianoMoversPoly_factorization`, `pianoMoversPoly_associated`).
  - Irreducibility of `pianoMoversQuartic` in `ℝ[a, r]` (`pianoMoversQuartic_irreducible`) and
    exact degree `4 > 3` in `a` (`pianoMoversQuartic_degree_a`), confirming intraversibility
    for cubic VTS (`main.tex:483`).
  - Exact 3-variable VTS elimination equivalence (`pianoMoversFormula_elim_bcd`) and complete
    quantifier-free solution `pianoMoversFormula r ↔ 8 < r ^ 2` (`pianoMoversFormula_iff`,
    `pianoMoversPrenex_isQESolution`), with concrete positive and negative witnesses.

## Main results

* `Papers.arxiv_2302_06814.homogeneousBlock_distrib_canonicalBool`
* `Papers.arxiv_2302_06814.vts_termination_distrib_iqers`
* `Papers.arxiv_2302_06814.polyAlgorithm_sound`
* `Papers.arxiv_2302_06814.polyAlgorithm_early_termination_exists`
* `Papers.arxiv_2302_06814.polyAlgorithm_early_termination_forall`
* `Papers.arxiv_2302_06814.incremental_cad_extend_one`
* `Papers.arxiv_2302_06814.lazardProjDown`
* `Papers.arxiv_2302_06814.incremental_cad_extend_multi`
* `Papers.arxiv_2302_06814.incremental_cad_extend_multi_repurpose`
* `Papers.arxiv_2302_06814.polyAlgorithm_exists_qe`
* `Papers.arxiv_2302_06814.polyAlgorithm_exists_qe_tarski`
* `Papers.arxiv_2302_06814.pianoMoversPoly_factorization`
* `Papers.arxiv_2302_06814.pianoMoversQuartic_irreducible`
* `Papers.arxiv_2302_06814.pianoMoversQuartic_degree_a`
* `Papers.arxiv_2302_06814.pianoMoversFormula_elim_bcd`
* `Papers.arxiv_2302_06814.pianoMoversFormula_iff`
* `Papers.arxiv_2302_06814.pianoMoversPrenex_isQESolution`
-/

public section

namespace Papers.arxiv_2302_06814

open Function Set

/-! ### Canonical Boolean Connectives and Homogeneous Distribution (`main.tex:372-376`) -/

/-- Canonical binary Boolean formula connective corresponding to a quantifier symbol (`∨` for `∃`,
`∧` for `∀`, `eqn:vts-termination`, `main.tex:375`). -/
@[expose] def Quantifier.canonicalFormula {n : ℕ} :
    Quantifier → RealFormula n → RealFormula n → RealFormula n
  | .exists_, φ, ψ => RealFormula.or φ ψ
  | .forall_, φ, ψ => RealFormula.and φ ψ

/-- Semantic evaluation of `Quantifier.canonicalFormula`. -/
@[simp] theorem Quantifier.holds_canonicalFormula {n : ℕ} (Q : Quantifier)
    (φ ψ : RealFormula n) (x : Fin n → ℝ) :
    (Q.canonicalFormula φ ψ).Holds x ↔ Q.canonicalBool (φ.Holds x) (ψ.Holds x) := by
  cases Q <;> simp [Quantifier.canonicalFormula]

/-- Lift a quantifier-free formula in `n₀ + t` variables to `n₀ + m` variables (`t ≤ m`) by
embedding the first `n₀ + t` coordinates via `Fin.castLE`. -/
noncomputable def RealFormula.liftQuant {n₀ t m : ℕ} (h : t ≤ m) (φ : RealFormula (n₀ + t)) :
    RealFormula (n₀ + m) :=
  φ.rename (Fin.castLE (Nat.add_le_add_left h n₀))

/-- Evaluation of `RealFormula.liftQuant` reads only the first `n₀ + t` coordinates. -/
@[simp] theorem RealFormula.holds_liftQuant {n₀ t m : ℕ} (h : t ≤ m)
    (φ : RealFormula (n₀ + t)) (x : Fin (n₀ + m) → ℝ) :
    (φ.liftQuant h).Holds x ↔ φ.Holds (x ∘ Fin.castLE (Nat.add_le_add_left h n₀)) := by
  dsimp only [RealFormula.liftQuant]
  exact RealFormula.holds_rename _ _ _

/-- **Homogeneous quantifier distribution (`main.tex:372-375`)**:
A homogeneous block `Q x₁ … Q xₘ` distributes over the canonical binary Boolean operator `B` of
`Q` (`∃` over `∨`, `∀` over `∧`). -/
theorem homogeneousBlock_distrib_canonicalBool (Q : Quantifier) {n₀ : ℕ} :
    ∀ {m : ℕ} (P₁ P₂ : (Fin (n₀ + m) → ℝ) → Prop) (y : Fin n₀ → ℝ),
      evalQuantifiers (fun _ : Fin m ↦ Q) (fun z ↦ Q.canonicalBool (P₁ z) (P₂ z)) y ↔
        Q.canonicalBool
          (evalQuantifiers (fun _ : Fin m ↦ Q) P₁ y)
          (evalQuantifiers (fun _ : Fin m ↦ Q) P₂ y)
  | 0, _, _, _ => Iff.rfl
  | m + 1, P₁, P₂, y => by
    have hinit : Fin.init (fun _ : Fin (m + 1) ↦ Q) = fun _ : Fin m ↦ Q := by
      ext i; rfl
    have hlast : (fun _ : Fin (m + 1) ↦ Q) (Fin.last m) = Q := rfl
    have hstep : (fun z : Fin (n₀ + m) → ℝ ↦
        Q.apply (fun x ↦ Q.canonicalBool (P₁ (Fin.snoc z x)) (P₂ (Fin.snoc z x)))) =
        fun z ↦ Q.canonicalBool
          (Q.apply (fun x ↦ P₁ (Fin.snoc z x)))
          (Q.apply (fun x ↦ P₂ (Fin.snoc z x))) := by
      funext z
      apply propext
      cases Q with
      | exists_ => exact exists_or
      | forall_ => exact forall_and
    change evalQuantifiers (Fin.init (fun _ : Fin (m + 1) ↦ Q))
        (fun z ↦ ((fun _ : Fin (m + 1) ↦ Q) (Fin.last m)).apply
          (fun x ↦ Q.canonicalBool (P₁ (Fin.snoc z x)) (P₂ (Fin.snoc z x)))) y ↔ _
    rw [hinit, hlast, hstep]
    exact homogeneousBlock_distrib_canonicalBool Q
      (fun z ↦ Q.apply (fun x ↦ P₁ (Fin.snoc z x)))
      (fun z ↦ Q.apply (fun x ↦ P₂ (Fin.snoc z x))) y

/-- A homogeneous block of quantifiers applied to a constant predicate over `ℝ` returns that
predicate unchanged. -/
private theorem evalQuantifiers_const (Q : Quantifier) {n₀ : ℕ} :
    ∀ {m : ℕ} (P : Prop) (y : Fin n₀ → ℝ),
      evalQuantifiers (fun _ : Fin m ↦ Q) (fun _ ↦ P) y ↔ P
  | 0, _, _ => Iff.rfl
  | m + 1, P, y => by
    have hinit : Fin.init (fun _ : Fin (m + 1) ↦ Q) = fun _ : Fin m ↦ Q := by
      ext i; rfl
    have hinner : (fun _ : Fin (n₀ + m) → ℝ ↦ Q.apply (fun _ : ℝ ↦ P)) = fun _ ↦ P := by
      funext _
      apply propext
      cases Q with
      | exists_ => exact exists_const ℝ
      | forall_ => exact forall_const ℝ
    change evalQuantifiers (Fin.init (fun _ : Fin (m + 1) ↦ Q))
        (fun _ ↦ Q.apply (fun _ : ℝ ↦ P)) y ↔ P
    rw [hinit, hinner]
    exact evalQuantifiers_const Q P y

/-- Congruence of `evalQuantifiers` under pointwise equivalence of matrix predicates. -/
private theorem evalQuantifiers_congr {n₀ : ℕ} :
    ∀ {m : ℕ} (Q : Fin m → Quantifier) {P₁ P₂ : (Fin (n₀ + m) → ℝ) → Prop},
      (∀ z, P₁ z ↔ P₂ z) → ∀ y, evalQuantifiers Q P₁ y ↔ evalQuantifiers Q P₂ y
  | 0, _, _, _, h, y => h y
  | m + 1, Q, P₁, P₂, h, y => by
    refine evalQuantifiers_congr (Fin.init Q) (fun z ↦ ?_) y
    cases Q (Fin.last m) with
    | exists_ => exact exists_congr fun x ↦ h (Fin.snoc z x)
    | forall_ => exact forall_congr' fun x ↦ h (Fin.snoc z x)

/-- **List distribution for a homogeneous quantifier block**:
`Q x₁ … Q xₘ (B_{φ ∈ L} φ)` distributes `Q x₁ … Q xₘ` onto each member `φ ∈ L`. -/
theorem homogeneousBlock_distrib_canonicalList (Q : Quantifier) {n₀ m : ℕ}
    (L : List (RealFormula (n₀ + m))) (y : Fin n₀ → ℝ) :
    evalQuantifiers (fun _ : Fin m ↦ Q) (Q.canonicalList L).Holds y ↔
      match Q with
      | .exists_ => ∃ φ ∈ L, evalQuantifiers (fun _ : Fin m ↦ .exists_) φ.Holds y
      | .forall_ => ∀ φ ∈ L, evalQuantifiers (fun _ : Fin m ↦ .forall_) φ.Holds y := by
  induction L with
  | nil =>
    cases Q with
    | exists_ =>
      have hfalse : (RealFormula.false : RealFormula (n₀ + m)).Holds = fun _ ↦ False := rfl
      simp only [Quantifier.canonicalList_exists, RealFormula.bigOr_nil, hfalse, List.not_mem_nil,
        false_and, exists_false]
      exact evalQuantifiers_const .exists_ False y
    | forall_ =>
      have htrue : (RealFormula.true : RealFormula (n₀ + m)).Holds = fun _ ↦ True := rfl
      simp only [Quantifier.canonicalList_forall, RealFormula.bigAnd_nil, htrue, List.not_mem_nil,
        false_implies, implies_true]
      exact evalQuantifiers_const .forall_ True y
  | cons φ rest ih =>
    have hsplit : ∀ z : Fin (n₀ + m) → ℝ,
        (Q.canonicalList (φ :: rest)).Holds z ↔
          Q.canonicalBool (φ.Holds z) ((Q.canonicalList rest).Holds z) := by
      intro z
      cases Q <;> simp
    rw [evalQuantifiers_congr (fun _ : Fin m ↦ Q) hsplit y,
      homogeneousBlock_distrib_canonicalBool Q φ.Holds (Q.canonicalList rest).Holds y, ih]
    cases Q with
    | exists_ =>
      simp only [Quantifier.canonicalBool_exists, List.mem_cons, exists_eq_or_imp]
    | forall_ =>
      simp only [Quantifier.canonicalBool_forall, List.mem_cons, forall_eq_or_imp]

/-- Quantifying over dummy innermost variables leaves a lifted formula `φ.liftQuant h` invariant. -/
theorem evalQuantifiers_liftQuant (Q : Quantifier) {n₀ t : ℕ} :
    ∀ {m : ℕ} (h : t ≤ m) (φ : RealFormula (n₀ + t)) (y : Fin n₀ → ℝ),
      evalQuantifiers (fun _ : Fin m ↦ Q) (φ.liftQuant h).Holds y ↔
        evalQuantifiers (fun _ : Fin t ↦ Q) φ.Holds y
  | m, h, φ, y => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · refine evalQuantifiers_congr (fun _ : Fin t ↦ Q) (fun z ↦ ?_) y
      rw [RealFormula.holds_liftQuant]
      have hid : z ∘ Fin.castLE (Nat.add_le_add_left h n₀) = z := by
        ext i; rfl
      rw [hid]
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      have hle' : t ≤ m' := Nat.lt_succ_iff.mp hlt
      have hinit : Fin.init (fun _ : Fin (m' + 1) ↦ Q) = fun _ : Fin m' ↦ Q := by
        ext i; rfl
      have hlast : (fun _ : Fin (m' + 1) ↦ Q) (Fin.last m') = Q := rfl
      have hdrop : ∀ z : Fin (n₀ + m') → ℝ,
          Q.apply (fun x : ℝ ↦ (φ.liftQuant h).Holds (Fin.snoc z x)) ↔
            (φ.liftQuant hle').Holds z := by
        intro z
        have hconst : ∀ x : ℝ, (φ.liftQuant h).Holds (Fin.snoc z x) ↔
            (φ.liftQuant hle').Holds z := by
          intro x
          rw [RealFormula.holds_liftQuant, RealFormula.holds_liftQuant]
          have hcomp : Fin.snoc z x ∘ Fin.castLE (Nat.add_le_add_left h n₀) =
              z ∘ Fin.castLE (Nat.add_le_add_left hle' n₀) := by
            ext i
            simp only [Function.comp_apply]
            have hcast : Fin.castLE (Nat.add_le_add_left h n₀) i =
                (Fin.castLE (Nat.add_le_add_left hle' n₀) i).castSucc := by
              ext; rfl
            rw [hcast, Fin.snoc_castSucc]
          rw [hcomp]
        cases Q with
        | exists_ =>
          simpa only [Quantifier.apply_exists, hconst] using exists_const ℝ
        | forall_ =>
          simpa only [Quantifier.apply_forall, hconst] using forall_const ℝ
      change evalQuantifiers (Fin.init (fun _ : Fin (m' + 1) ↦ Q))
          (fun z ↦ ((fun _ : Fin (m' + 1) ↦ Q) (Fin.last m')).apply
            (fun x ↦ (φ.liftQuant h).Holds (Fin.snoc z x))) y ↔ _
      rw [hinit, hlast, evalQuantifiers_congr (fun _ : Fin m' ↦ Q) hdrop y]
      exact evalQuantifiers_liftQuant Q hle' φ y

/-! ### VTS Termination State and Poly-Algorithmic Soundness (`main.tex:375-406`) -/

/-- **VTS termination state (`eqn:vts-termination`, `main.tex:375`)**:
`Q x_{n-m+1} … Q x_n B(B_{j=1}^k I'_j, B_{j=1}^s I_j)`, combining quantifier-free VTS leaf
formulas `leaves` (`I'_1, …, I'_k`) with ineligible IQERs `ineligible` (`I_1, …, I_s`) at their
respective remaining quantifier levels `≤ m` under the canonical Boolean connective `B` of `Q`. -/
noncomputable def vtsTerminationFormula (Q : Quantifier) {n₀ m : ℕ}
    (leaves : List (RealFormula n₀)) (ineligible : List (IQER n₀ m)) : PrenexFormula n₀ m where
  quantifiers := fun _ ↦ Q
  matrix := Q.canonicalFormula
    (Q.canonicalList (leaves.map (RealFormula.liftQuant (Nat.zero_le m))))
    (Q.canonicalList (ineligible.map fun I ↦ I.formula.matrix.liftQuant I.remaining_le))

/-- **Distribution of the VTS termination state (`eqn:vts-termination`, `main.tex:375`)**:
If every ineligible IQER `I ∈ ineligible` is homogeneously quantified with `Q`, then the
quantified VTS termination formula holds at `y ∈ ℝ^{n₀}` iff the canonical Boolean combination
of the leaf formulas and the individually quantified ineligible IQERs holds at `y`. -/
theorem vts_termination_distrib_iqers (Q : Quantifier) {n₀ m : ℕ}
    (leaves : List (RealFormula n₀)) (ineligible : List (IQER n₀ m))
    (hhom : ∀ I ∈ ineligible, I.formula.quantifiers = fun _ ↦ Q) (y : Fin n₀ → ℝ) :
    (vtsTerminationFormula Q leaves ineligible).Holds y ↔
      Q.canonicalBool
        ((Q.canonicalList leaves).Holds y)
        (match Q with
         | .exists_ => ∃ I ∈ ineligible, I.formula.Holds y
         | .forall_ => ∀ I ∈ ineligible, I.formula.Holds y) := by
  rw [PrenexFormula.holds_iff]
  dsimp only [vtsTerminationFormula]
  have hmat : ∀ z : Fin (n₀ + m) → ℝ,
      (Q.canonicalFormula
        (Q.canonicalList (leaves.map (RealFormula.liftQuant (Nat.zero_le m))))
        (Q.canonicalList (ineligible.map fun I ↦ I.formula.matrix.liftQuant I.remaining_le))).Holds
          z ↔
      Q.canonicalBool
        ((Q.canonicalList (leaves.map (RealFormula.liftQuant (Nat.zero_le m)))).Holds z)
        ((Q.canonicalList (ineligible.map fun I ↦ I.formula.matrix.liftQuant I.remaining_le)).Holds
          z) := fun z ↦ Q.holds_canonicalFormula _ _ z
  rw [evalQuantifiers_congr (fun _ : Fin m ↦ Q) hmat y,
    homogeneousBlock_distrib_canonicalBool Q _ _ y,
    homogeneousBlock_distrib_canonicalList Q _ y,
    homogeneousBlock_distrib_canonicalList Q _ y]
  have hleaves :
      (match Q with
       | .exists_ => ∃ φ ∈ leaves.map (RealFormula.liftQuant (Nat.zero_le m)),
           evalQuantifiers (fun _ : Fin m ↦ .exists_) φ.Holds y
       | .forall_ => ∀ φ ∈ leaves.map (RealFormula.liftQuant (Nat.zero_le m)),
           evalQuantifiers (fun _ : Fin m ↦ .forall_) φ.Holds y) ↔
      (Q.canonicalList leaves).Holds y := by
    cases Q with
    | exists_ =>
      simp only [Quantifier.canonicalList_exists, RealFormula.holds_bigOr_iff, List.mem_map]
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, h⟩
        exact ⟨φ, hφ, (evalQuantifiers_liftQuant .exists_ (Nat.zero_le m) φ y).mp h⟩
      · rintro ⟨φ, hφ, h⟩
        exact ⟨φ.liftQuant (Nat.zero_le m), ⟨φ, hφ, rfl⟩,
          (evalQuantifiers_liftQuant .exists_ (Nat.zero_le m) φ y).mpr h⟩
    | forall_ =>
      simp only [Quantifier.canonicalList_forall, RealFormula.holds_bigAnd_iff, List.mem_map]
      constructor
      · intro h φ hφ
        exact (evalQuantifiers_liftQuant .forall_ (Nat.zero_le m) φ y).mp
          (h _ ⟨φ, hφ, rfl⟩)
      · rintro h _ ⟨φ, hφ, rfl⟩
        exact (evalQuantifiers_liftQuant .forall_ (Nat.zero_le m) φ y).mpr (h φ hφ)
  have hinel :
      (match Q with
       | .exists_ => ∃ φ ∈ ineligible.map (fun I ↦ I.formula.matrix.liftQuant I.remaining_le),
           evalQuantifiers (fun _ : Fin m ↦ .exists_) φ.Holds y
       | .forall_ => ∀ φ ∈ ineligible.map (fun I ↦ I.formula.matrix.liftQuant I.remaining_le),
           evalQuantifiers (fun _ : Fin m ↦ .forall_) φ.Holds y) ↔
      (match Q with
       | .exists_ => ∃ I ∈ ineligible, I.formula.Holds y
       | .forall_ => ∀ I ∈ ineligible, I.formula.Holds y) := by
    cases Q with
    | exists_ =>
      simp only [List.mem_map]
      constructor
      · rintro ⟨_, ⟨I, hI, rfl⟩, h⟩
        refine ⟨I, hI, ?_⟩
        rw [PrenexFormula.holds_iff, hhom I hI]
        exact (evalQuantifiers_liftQuant .exists_ I.remaining_le I.formula.matrix y).mp h
      · rintro ⟨I, hI, h⟩
        rw [PrenexFormula.holds_iff, hhom I hI] at h
        exact ⟨_, ⟨I, hI, rfl⟩,
          (evalQuantifiers_liftQuant .exists_ I.remaining_le I.formula.matrix y).mpr h⟩
    | forall_ =>
      simp only [List.mem_map]
      constructor
      · intro h I hI
        rw [PrenexFormula.holds_iff, hhom I hI]
        exact (evalQuantifiers_liftQuant .forall_ I.remaining_le I.formula.matrix y).mp
          (h _ ⟨I, hI, rfl⟩)
      · rintro h _ ⟨I, hI, rfl⟩
        have h' := h I hI
        rw [PrenexFormula.holds_iff, hhom I hI] at h'
        exact (evalQuantifiers_liftQuant .forall_ I.remaining_le I.formula.matrix y).mpr h'
  cases Q with
  | exists_ =>
    exact or_congr hleaves hinel
  | forall_ =>
    exact and_congr hleaves hinel

/-- **Poly-algorithmic QE soundness (Step 4, `main.tex:396`)**:
Replacing each VTS leaf `I'_j` by an equivalent simplified formula `leafOut I'_j` and each
ineligible IQER `I_j` by its quantifier-free CAD solution `cadOut I_j` under the canonical
connective `B` yields an exact quantifier-free QE solution of the termination state. -/
theorem polyAlgorithm_sound (Q : Quantifier) {n₀ m : ℕ}
    (leaves : List (RealFormula n₀)) (ineligible : List (IQER n₀ m))
    (hhom : ∀ I ∈ ineligible, I.formula.quantifiers = fun _ ↦ Q)
    (leafOut : RealFormula n₀ → RealFormula n₀)
    (hleaf : ∀ φ ∈ leaves, ∀ y : Fin n₀ → ℝ, (leafOut φ).Holds y ↔ φ.Holds y)
    (cadOut : IQER n₀ m → RealFormula n₀)
    (hcad : ∀ I ∈ ineligible, IsQESolution I.formula (cadOut I)) :
    IsQESolution (vtsTerminationFormula Q leaves ineligible)
      (Q.canonicalFormula
        (Q.canonicalList (leaves.map leafOut))
        (Q.canonicalList (ineligible.map cadOut))) := by
  rw [isQESolution_iff]
  intro y
  rw [Quantifier.holds_canonicalFormula, vts_termination_distrib_iqers Q leaves ineligible hhom y]
  have h1 : (Q.canonicalList (leaves.map leafOut)).Holds y ↔ (Q.canonicalList leaves).Holds y := by
    cases Q with
    | exists_ =>
      simp only [Quantifier.canonicalList_exists, RealFormula.holds_bigOr_iff, List.mem_map]
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, h⟩
        exact ⟨φ, hφ, (hleaf φ hφ y).mp h⟩
      · rintro ⟨φ, hφ, h⟩
        exact ⟨leafOut φ, ⟨φ, hφ, rfl⟩, (hleaf φ hφ y).mpr h⟩
    | forall_ =>
      simp only [Quantifier.canonicalList_forall, RealFormula.holds_bigAnd_iff, List.mem_map]
      constructor
      · intro h φ hφ
        exact (hleaf φ hφ y).mp (h _ ⟨φ, hφ, rfl⟩)
      · rintro h _ ⟨φ, hφ, rfl⟩
        exact (hleaf φ hφ y).mpr (h φ hφ)
  have h2 : (Q.canonicalList (ineligible.map cadOut)).Holds y ↔
      (match Q with
       | .exists_ => ∃ I ∈ ineligible, I.formula.Holds y
       | .forall_ => ∀ I ∈ ineligible, I.formula.Holds y) := by
    cases Q with
    | exists_ =>
      simp only [Quantifier.canonicalList_exists, RealFormula.holds_bigOr_iff, List.mem_map]
      constructor
      · rintro ⟨_, ⟨I, hI, rfl⟩, h⟩
        exact ⟨I, hI, ((isQESolution_iff _ _).mp (hcad I hI) y).mp h⟩
      · rintro ⟨I, hI, h⟩
        exact ⟨cadOut I, ⟨I, hI, rfl⟩, ((isQESolution_iff _ _).mp (hcad I hI) y).mpr h⟩
    | forall_ =>
      simp only [Quantifier.canonicalList_forall, RealFormula.holds_bigAnd_iff, List.mem_map]
      constructor
      · intro h I hI
        exact ((isQESolution_iff _ _).mp (hcad I hI) y).mp (h _ ⟨I, hI, rfl⟩)
      · rintro h _ ⟨I, hI, rfl⟩
        exact ((isQESolution_iff _ _).mp (hcad I hI) y).mpr (h I hI)
  cases Q with
  | exists_ => exact or_congr h1 h2
  | forall_ => exact and_congr h1 h2

/-- **Poly-algorithmic early termination for existential blocks (`main.tex:384, 395, 405`)**:
If a single ineligible IQER `I₀ ∈ ineligible` evaluates to `True` everywhere (`IsQESolution
I₀.formula .true`), then the entire existential termination state is equivalent to `.true` without
evaluating any other IQERs. -/
theorem polyAlgorithm_early_termination_exists {n₀ m : ℕ}
    (leaves : List (RealFormula n₀)) (ineligible : List (IQER n₀ m))
    (hhom : ∀ I ∈ ineligible, I.formula.quantifiers = fun _ ↦ .exists_)
    {I₀ : IQER n₀ m} (hI₀ : I₀ ∈ ineligible) (htrue : IsQESolution I₀.formula .true) :
    IsQESolution (vtsTerminationFormula .exists_ leaves ineligible) .true := by
  rw [isQESolution_iff]
  intro y
  rw [RealFormula.holds_true, vts_termination_distrib_iqers .exists_ leaves ineligible hhom y]
  simp only [Quantifier.canonicalBool_exists, true_iff]
  right
  exact ⟨I₀, hI₀, ((isQESolution_iff _ _).mp htrue y).mp trivial⟩

/-- **Poly-algorithmic early termination for universal blocks (`main.tex:384, 395, 405`)**:
If a single ineligible IQER `I₀ ∈ ineligible` evaluates to `False` everywhere (`IsQESolution
I₀.formula .false`), then the entire universal termination state is equivalent to `.false` without
evaluating any other IQERs. -/
theorem polyAlgorithm_early_termination_forall {n₀ m : ℕ}
    (leaves : List (RealFormula n₀)) (ineligible : List (IQER n₀ m))
    (hhom : ∀ I ∈ ineligible, I.formula.quantifiers = fun _ ↦ .forall_)
    {I₀ : IQER n₀ m} (hI₀ : I₀ ∈ ineligible) (hfalse : IsQESolution I₀.formula .false) :
    IsQESolution (vtsTerminationFormula .forall_ leaves ineligible) .false := by
  rw [isQESolution_iff]
  intro y
  rw [RealFormula.holds_false, vts_termination_distrib_iqers .forall_ leaves ineligible hhom y]
  simp only [Quantifier.canonicalBool_forall, false_iff, not_and, not_forall]
  intro _
  exact ⟨I₀, hI₀, fun h ↦ ((isQESolution_iff _ _).mp hfalse y).mpr h⟩

/-- **Fully quantified dichotomy (`main.tex:405`)**:
For a fully quantified formula (`n₀ = 0`), `.true` and `.false` are the only candidates for
quantifier-free equivalents. -/
theorem polyAlgorithm_fully_quantified_dichotomy {m : ℕ} (Φ : PrenexFormula 0 m) :
    IsQESolution Φ .true ∨ IsQESolution Φ .false := by
  by_cases h : Φ.Holds Fin.elim0
  · left
    rw [isQESolution_iff]
    intro y
    have hy : y = Fin.elim0 := Subsingleton.elim y Fin.elim0
    subst hy
    simp [h]
  · right
    rw [isQESolution_iff]
    intro y
    have hy : y = Fin.elim0 := Subsingleton.elim y Fin.elim0
    subst hy
    simp [h]

/-- **End-to-end poly-algorithmic QE existence (`main.tex:380-397`)**:
Given a homogeneous prenex formula `Φ` whose partial VTS reduction yields `vtsTerminationFormula Q
leaves ineligible` (with every `I ∈ ineligible` homogeneously quantified by `Q`), solving each
ineligible IQER via Lazard CAD (`exists_isQESolution_cad`) and recombining with `leaves` under the
canonical connective `B` produces an exact quantifier-free `IsQESolution Φ Ψ`. -/
theorem polyAlgorithm_exists_qe (Q : Quantifier) {n₀ m : ℕ}
    (Φ : PrenexFormula n₀ m)
    (leaves : List (RealFormula n₀)) (ineligible : List (IQER n₀ m))
    (hhom : ∀ I ∈ ineligible, I.formula.quantifiers = fun _ ↦ Q)
    (hvts : ∀ y : Fin n₀ → ℝ, Φ.Holds y ↔ (vtsTerminationFormula Q leaves ineligible).Holds y) :
    ∃ Ψ : RealFormula n₀, IsQESolution Φ Ψ := by
  classical
  choose cadOut hcad using fun I : IQER n₀ m ↦ exists_isQESolution_cad I.formula
  let Ψ : RealFormula n₀ :=
    Q.canonicalFormula
      (Q.canonicalList leaves)
      (Q.canonicalList (ineligible.map cadOut))
  refine ⟨Ψ, ?_⟩
  have hsound := polyAlgorithm_sound Q leaves ineligible hhom id (fun _ _ _ ↦ Iff.rfl) cadOut
    (fun I _ ↦ hcad I)
  rw [List.map_id] at hsound
  rw [isQESolution_iff] at hsound ⊢
  intro y
  exact (hsound y).trans (hvts y).symm

/-- **Tarski-preserving poly-algorithmic QE existence (`main.tex:380-402`)**:
When all VTS leaf formulas and ineligible IQER matrices are Tarski formulas
(`RealFormula.IsTarski`), the poly-algorithm produces a quantifier-free **Tarski** formula
`Ψ : RealFormula n₀` solving `Φ`. -/
theorem polyAlgorithm_exists_qe_tarski (Q : Quantifier) {n₀ m : ℕ}
    (Φ : PrenexFormula n₀ m)
    (leaves : List (RealFormula n₀)) (ineligible : List (IQER n₀ m))
    (hhom : ∀ I ∈ ineligible, I.formula.quantifiers = fun _ ↦ Q)
    (hleaves_tarski : ∀ φ ∈ leaves, φ.IsTarski)
    (hinel_tarski : ∀ I ∈ ineligible, I.formula.matrix.IsTarski)
    (hvts : ∀ y : Fin n₀ → ℝ, Φ.Holds y ↔ (vtsTerminationFormula Q leaves ineligible).Holds y) :
    ∃ Ψ : RealFormula n₀, Ψ.IsTarski ∧ IsQESolution Φ Ψ := by
  classical
  have hcad_exists : ∀ I : IQER n₀ m,
      ∃ Ψ : RealFormula n₀,
        (I.formula.matrix.IsTarski → Ψ.IsTarski) ∧ IsQESolution I.formula Ψ := by
    intro I
    by_cases hI : I.formula.matrix.IsTarski
    · obtain ⟨Ψ, hΨt, hΨs⟩ := exists_isQESolution_cad_tarski I.formula hI
      exact ⟨Ψ, fun _ ↦ hΨt, hΨs⟩
    · obtain ⟨Ψ, hΨs⟩ := exists_isQESolution_cad I.formula
      exact ⟨Ψ, fun h ↦ (hI h).elim, hΨs⟩
  choose cadOut hcad_t hcad using hcad_exists
  let Ψ : RealFormula n₀ :=
    Q.canonicalFormula
      (Q.canonicalList leaves)
      (Q.canonicalList (ineligible.map cadOut))
  refine ⟨Ψ, ?_, ?_⟩
  · have h1 : (Q.canonicalList leaves).IsTarski := by
      cases Q <;> simp only [Quantifier.canonicalList_exists, Quantifier.canonicalList_forall]
      · exact RealFormula.isTarski_bigOr hleaves_tarski
      · exact RealFormula.isTarski_bigAnd hleaves_tarski
    have h2 : (Q.canonicalList (ineligible.map cadOut)).IsTarski := by
      have hmem : ∀ φ ∈ ineligible.map cadOut, φ.IsTarski := by
        intro φ hφ
        rw [List.mem_map] at hφ
        obtain ⟨I, hI, rfl⟩ := hφ
        exact hcad_t I (hinel_tarski I hI)
      cases Q <;> simp only [Quantifier.canonicalList_exists, Quantifier.canonicalList_forall]
      · exact RealFormula.isTarski_bigOr hmem
      · exact RealFormula.isTarski_bigAnd hmem
    cases Q
    · exact RealFormula.isTarski_or h1 h2
    · exact RealFormula.isTarski_and h1 h2
  · have hsound := polyAlgorithm_sound Q leaves ineligible hhom id (fun _ _ _ ↦ Iff.rfl) cadOut
      (fun I _ ↦ hcad I)
    rw [List.map_id] at hsound
    rw [isQESolution_iff] at hsound ⊢
    intro y
    exact (hsound y).trans (hvts y).symm

/-! ### Incremental CAD Extension Without Relifting (`main.tex:407-422`) -/

/-- **One-step incremental CAD extension (`main.tex:420-421`)**:
Given an existing analytic CAD `𝒟` of `ℝʲ` and a finite set of polynomials `F` in `j + 1`
variables whose Lazard projection (with irreducible basis `B`) is already Lazard-valuation-invariant
on every cell of `𝒟` (in `Fin.revPerm` order), `𝒟` extends directly to an analytic CAD `𝒞` of
`ℝ^{j + 1}` with `Fin.tail '' 𝒞 = 𝒟` (preserving the existing base geometry without relifting) on
whose cells every `f ∈ F` (in reversed CAD coordinates) is Lazard-valuation-invariant and
sign-invariant. -/
theorem incremental_cad_extend_one {j : ℕ}
    {𝒟 : Set (Set (Fin j → ℝ))} (h𝒟 : TauCeti.IsCAD j 𝒟)
    (h𝒟_an : ∀ C ∈ 𝒟, ∃ d, TauCeti.IsAnalyticSubmanifold d C)
    (F : Finset (MvPolynomial (Fin (j + 1)) ℝ))
    {B : Finset (Polynomial (MvPolynomial (Fin j) ℝ))}
    (hB : (F.image (lastVarEquiv j)).IsIrreducibleBasis B)
    (hproj : ∀ q ∈ lazardProjectionMv (F.image (lastVarEquiv j)) B,
      ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
        (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm x =
          (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm y) :
    ∃ 𝒞 : Set (Set (Fin (j + 1) → ℝ)),
      TauCeti.IsCAD (j + 1) 𝒞 ∧
      Set.image Fin.tail '' 𝒞 = 𝒟 ∧
      (∀ E ∈ 𝒞, ∃ d, TauCeti.IsAnalyticSubmanifold d E) ∧
      (∀ f ∈ F, ∀ E ∈ 𝒞, ∀ x ∈ E, ∀ y ∈ E,
        (MvPolynomial.rename Fin.revPerm.symm f).lazardValuationReindex Fin.revPerm x =
          (MvPolynomial.rename Fin.revPerm.symm f).lazardValuationReindex Fin.revPerm y) ∧
      (∀ f ∈ F, ∀ E ∈ 𝒞,
        TauCeti.SignInvariant
          (fun x : Fin (j + 1) → ℝ ↦ MvPolynomial.eval x (MvPolynomial.rename Fin.revPerm.symm f))
          E) := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin j) ℝ) := mvPolyNormalizedGCDMonoid j
  let A := F.image (lastVarEquiv j)
  have hrev_inv : ∀ x : Fin j → ℝ, (x ∘ Fin.revPerm.symm) ∘ Fin.revPerm.symm = x := by
    intro x; ext i; simp [Function.comp_def]
  have hproj_S : ∀ q ∈ A.lazardProjection B, ∀ C ∈ 𝒟,
      ∀ x ∈ (fun x : Fin j → ℝ ↦ x ∘ Fin.revPerm.symm) ⁻¹' C,
      ∀ y ∈ (fun x : Fin j → ℝ ↦ x ∘ Fin.revPerm.symm) ⁻¹' C,
        q.lazardValuation x = q.lazardValuation y := by
    intro q hq C hC x hx y hy
    have h := hproj q (mem_lazardProjectionMv.mpr hq) C hC
      (x ∘ Fin.revPerm.symm) hx (y ∘ Fin.revPerm.symm) hy
    rw [MvPolynomial.lazardValuationReindex_rename_symm,
      MvPolynomial.lazardValuationReindex_rename_symm, hrev_inv, hrev_inv] at h
    exact h
  have hD : ∀ C ∈ 𝒟, Nonempty (TauCeti.LazardDelineation
      (fun f : A ↦ MvPolynomial.rename finSuccEquivLast.symm
        ((MvPolynomial.optionEquivLeft ℝ (Fin j)).symm f.1))
      ((fun x : Fin j → ℝ ↦ x ∘ Fin.revPerm.symm.symm) ⁻¹' C)) := by
    intro C hC
    obtain ⟨d, hd⟩ := h𝒟_an C hC
    refine TauCeti.nonempty_lazardDelineation_of_lazardProjection hB
      (hd.preimage_comp_equiv Fin.revPerm)
      ((Homeomorph.piCongrLeft (Y := fun _ : Fin j ↦ ℝ)
        Fin.revPerm.symm).symm.isPreconnected_preimage.2
        (h𝒟.isConnected hC).isPreconnected) fun q hq x hx y hy ↦ ?_
    have hrev : (Fin.revPerm : Equiv.Perm (Fin j)).symm = Fin.revPerm := by
      ext i; simp
    have hx' : x ∘ Fin.revPerm.symm ∈ C := by simpa [hrev] using hx
    have hy' : y ∘ Fin.revPerm.symm ∈ C := by simpa [hrev] using hy
    exact hproj_S q hq C hC x hx' y hy'
  obtain ⟨𝒞, h𝒞, htail, h𝒞_an, h𝒞_val⟩ :=
    h𝒟.exists_isCAD_lazardValuation_eq_of_lazardDelineation_reindex Fin.revPerm.symm h𝒟_an hD
  have hval : ∀ f ∈ F, ∀ E ∈ 𝒞, ∀ x ∈ E, ∀ y ∈ E,
      (MvPolynomial.rename Fin.revPerm.symm f).lazardValuationReindex Fin.revPerm x =
        (MvPolynomial.rename Fin.revPerm.symm f).lazardValuationReindex Fin.revPerm y := by
    intro f hf E hE x hx y hy
    have h := h𝒞_val ⟨lastVarEquiv j f, Finset.mem_image_of_mem _ hf⟩ E hE x hx y hy
    have hf_eq : MvPolynomial.rename finSuccEquivLast.symm
        ((MvPolynomial.optionEquivLeft ℝ (Fin j)).symm (lastVarEquiv j f)) = f := by
      rw [← lastVarEquiv_symm_eq, AlgEquiv.symm_apply_apply]
    have hrev_eq : ∀ k, (Fin.revPerm.symm : Fin k → Fin k) = Fin.rev := fun _ ↦ by ext i; simp
    rw [hf_eq, hrev_eq, Fin.snoc_tail_comp_rev, Fin.snoc_tail_comp_rev, ← hrev_eq] at h
    simpa only [MvPolynomial.lazardValuationReindex_rename_symm] using h
  refine ⟨𝒞, h𝒞, htail, h𝒞_an, hval, fun f hf E hE ↦ ?_⟩
  exact (h𝒞.isConnected hE).isPreconnected.signInvariant_eval_of_lazardValuationReindex_eq
    (hval f hf E hE)

/-- Drop the first `k` newly lifted coordinates of a tuple in `ℝ^{j + k}` (iterated `Fin.tail`),
projecting onto the base coordinates `ℝʲ`. -/
def dropLeading {j : ℕ} : (k : ℕ) → (Fin (j + k) → ℝ) → (Fin j → ℝ)
  | 0, x => x
  | k + 1, x => dropLeading k (Fin.tail x)

/-- Iterated `k`-fold Lazard projection of a polynomial family `F ⊆ ℝ[x₁, …, x_{j + k}]` down to
`ℝ[x₁, …, x_j]` (`main.tex:420-421`). -/
noncomputable def lazardProjDown {j : ℕ} :
    (k : ℕ) → Finset (MvPolynomial (Fin (j + k)) ℝ) → Finset (MvPolynomial (Fin j) ℝ)
  | 0, F => F
  | k + 1, F =>
    let _ := mvPolyNormalizedGCDMonoid (j + k)
    let A := F.image (lastVarEquiv (j + k))
    let B := Classical.choose A.exists_isIrreducibleBasis
    lazardProjDown k (lazardProjectionMv A B)

/-- **Multi-step incremental CAD extension (`main.tex:420-421`)**:
Given a base analytic CAD `𝒟` of `ℝʲ` and an incoming polynomial family `F` in `j + k` variables
whose `k`-fold Lazard projection `lazardProjDown k F` is already Lazard-valuation-invariant on every
cell of `𝒟` (in `Fin.revPerm` order), `𝒟` extends directly by `k` additional variables to an
analytic CAD `𝒞` of `ℝ^{j + k}` whose `k`-fold projection `dropLeading k '' 𝒞` equals `𝒟` —
preserving the existing base geometry without relifting — on whose cells every `f ∈ F` (in
reversed CAD coordinates) is both Lazard-valuation-invariant and `SignInvariant`. -/
theorem incremental_cad_extend_multi {j : ℕ} :
    ∀ (k : ℕ) {𝒟 : Set (Set (Fin j → ℝ))},
      TauCeti.IsCAD j 𝒟 →
      (∀ C ∈ 𝒟, ∃ d, TauCeti.IsAnalyticSubmanifold d C) →
      ∀ (F : Finset (MvPolynomial (Fin (j + k)) ℝ)),
        (∀ q ∈ lazardProjDown k F,
          ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
            (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm x =
              (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm y) →
        ∃ 𝒞 : Set (Set (Fin (j + k) → ℝ)),
          TauCeti.IsCAD (j + k) 𝒞 ∧
          Set.image (dropLeading k) '' 𝒞 = 𝒟 ∧
          (∀ E ∈ 𝒞, ∃ d, TauCeti.IsAnalyticSubmanifold d E) ∧
          (∀ f ∈ F, ∀ E ∈ 𝒞, ∀ x ∈ E, ∀ y ∈ E,
            (MvPolynomial.rename Fin.revPerm.symm f).lazardValuationReindex Fin.revPerm x =
              (MvPolynomial.rename Fin.revPerm.symm f).lazardValuationReindex Fin.revPerm y) ∧
          (∀ f ∈ F, ∀ E ∈ 𝒞,
            TauCeti.SignInvariant
              (fun x : Fin (j + k) → ℝ ↦
                MvPolynomial.eval x (MvPolynomial.rename Fin.revPerm.symm f))
              E)
  | 0, 𝒟, h𝒟, h𝒟_an, F, hproj => by
    refine ⟨𝒟, h𝒟, by simp [dropLeading], h𝒟_an, hproj, fun f hf E hE ↦ ?_⟩
    exact (h𝒟.isConnected hE).isPreconnected.signInvariant_eval_of_lazardValuationReindex_eq
      (hproj f hf E hE)
  | k + 1, 𝒟, h𝒟, h𝒟_an, F, hproj => by
    classical
    let _ : NormalizedGCDMonoid (MvPolynomial (Fin (j + k)) ℝ) := mvPolyNormalizedGCDMonoid (j + k)
    let A := F.image (lastVarEquiv (j + k))
    let B := Classical.choose A.exists_isIrreducibleBasis
    have hB : A.IsIrreducibleBasis B := Classical.choose_spec A.exists_isIrreducibleBasis
    let P := lazardProjectionMv A B
    have hproj_P : ∀ q ∈ lazardProjDown k P,
        ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
          (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm x =
            (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm y := by
      simpa [lazardProjDown, A, B, P] using hproj
    obtain ⟨𝒞_k, h𝒞_k, hproj_k, h𝒞_k_an, hP_val, -⟩ :=
      incremental_cad_extend_multi k h𝒟 h𝒟_an P hproj_P
    obtain ⟨𝒞, h𝒞, htail, h𝒞_an, hF_val, hF_si⟩ :=
      incremental_cad_extend_one h𝒞_k h𝒞_k_an F hB hP_val
    refine ⟨𝒞, h𝒞, ?_, h𝒞_an, hF_val, hF_si⟩
    have hcomp : Set.image (dropLeading (k + 1)) '' 𝒞 =
        Set.image (dropLeading k) '' (Set.image Fin.tail '' 𝒞) := by
      rw [← Set.image_comp]
      congr 1
      funext E
      rw [Function.comp_apply, ← Set.image_comp]
      rfl
    rw [hcomp, htail, hproj_k]

/-- **Repurposing the incrementally extended CAD for an incoming IQER formula
(`main.tex:420-421`)**:
If an incoming quantifier-free formula `Φ : RealFormula (j + k)` uses polynomials `F = Φ.polys`
whose `k`-fold Lazard projection is already valuation-invariant on `𝒟`, the extended CAD `𝒞`
preserves `𝒟` (`dropLeading k '' 𝒞 = 𝒟`) and is truth-invariant for `Φ` on every cell `E ∈ 𝒞`. -/
theorem incremental_cad_extend_multi_repurpose {j k : ℕ}
    {𝒟 : Set (Set (Fin j → ℝ))} (h𝒟 : TauCeti.IsCAD j 𝒟)
    (h𝒟_an : ∀ C ∈ 𝒟, ∃ d, TauCeti.IsAnalyticSubmanifold d C)
    (Φ : RealFormula (j + k))
    (hproj : ∀ q ∈ lazardProjDown k Φ.polys,
      ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C,
        (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm x =
          (MvPolynomial.rename Fin.revPerm.symm q).lazardValuationReindex Fin.revPerm y) :
    ∃ 𝒞 : Set (Set (Fin (j + k) → ℝ)),
      TauCeti.IsCAD (j + k) 𝒞 ∧
      Set.image (dropLeading k) '' 𝒞 = 𝒟 ∧
      (∀ E ∈ 𝒞, ∃ d, TauCeti.IsAnalyticSubmanifold d E) ∧
      ∀ E ∈ 𝒞, TruthInvariantOn (Φ.rename Fin.revPerm.symm).Holds E := by
  obtain ⟨𝒞, h𝒞, hdrop, h𝒞_an, -, hF_si⟩ :=
    incremental_cad_extend_multi k h𝒟 h𝒟_an Φ.polys hproj
  refine ⟨𝒞, h𝒞, hdrop, h𝒞_an, fun E hE ↦ truthInvariantOn_of_signInvariant_polys _ ?_⟩
  intro g hg
  obtain ⟨p, hp, rfl⟩ := (RealFormula.mem_polys_rename _ _ _).mp hg
  exact hF_si p hp E hE

/-! ### Section 6.1: The Piano Movers Problem (`main.tex:471-484`, Yang & Zeng 2006) -/

/-- **Piano Movers Problem (`main.tex:476-477`, Yang & Zeng 2006)**:
Existentially quantified real formula in free parameter `r : ℝ`:
`∃ a b c d, a² + b² = r² ∧ 0 ≤ a ∧ b < 0 ∧ 1 ≤ c ∧ d < -1 ∧
  c - (1 + b)(c - a) = 0 ∧ d - (1 - a)(d - b) = 0`. -/
def pianoMoversFormula (r : ℝ) : Prop :=
  ∃ a b c d : ℝ,
    a ^ 2 + b ^ 2 = r ^ 2 ∧
    0 ≤ a ∧
    b < 0 ∧
    1 ≤ c ∧
    d < -1 ∧
    c - (1 + b) * (c - a) = 0 ∧
    d - (1 - a) * (d - b) = 0

/-- Characterization of `pianoMoversFormula`. -/
theorem pianoMoversFormula_iff_exists (r : ℝ) :
    pianoMoversFormula r ↔
      ∃ a b c d : ℝ,
        a ^ 2 + b ^ 2 = r ^ 2 ∧ 0 ≤ a ∧ b < 0 ∧ 1 ≤ c ∧ d < -1 ∧
        c - (1 + b) * (c - a) = 0 ∧ d - (1 - a) * (d - b) = 0 :=
  Iff.rfl

/-- Exact `PrenexFormula 1 4` encoding of the Piano Movers Problem (`main.tex:476-477`), with
free variable `X 0 = r` and existentially quantified variables `X 1 = a`, `X 2 = b`, `X 3 = c`,
`X 4 = d`. -/
noncomputable def pianoMoversPrenex : PrenexFormula 1 4 where
  quantifiers := fun _ ↦ .exists_
  matrix := RealFormula.bigAnd
    [ RealFormula.atom (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 ^ 2) .eq,
      RealFormula.atom (MvPolynomial.X 1) .ge,
      RealFormula.atom (MvPolynomial.X 2) .lt,
      RealFormula.atom (MvPolynomial.X 3 - 1) .ge,
      RealFormula.atom (MvPolynomial.X 4 + 1) .lt,
      RealFormula.atom
        (MvPolynomial.X 3 - (1 + MvPolynomial.X 2) * (MvPolynomial.X 3 - MvPolynomial.X 1)) .eq,
      RealFormula.atom
        (MvPolynomial.X 4 - (1 - MvPolynomial.X 1) * (MvPolynomial.X 4 - MvPolynomial.X 2)) .eq ]

/-- Exact semantic agreement between `pianoMoversPrenex` and `pianoMoversFormula`. -/
theorem pianoMoversPrenex_holds_iff (r : ℝ) :
    pianoMoversPrenex.Holds ![r] ↔ pianoMoversFormula r := by
  rw [PrenexFormula.holds_iff, pianoMoversFormula_iff_exists]
  dsimp only [pianoMoversPrenex]
  simp only [evalQuantifiers_succ, evalQuantifiers_zero, Fin.init, Quantifier.apply_exists]
  refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun c ↦ exists_congr fun d ↦ ?_
  have hvec : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![r] a) b) c) d = ![r, a, b, c, d] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec]
  simp only [RealFormula.bigAnd_cons, RealFormula.bigAnd_nil, RealFormula.holds_and,
    RealFormula.holds_true, RealFormula.holds_atom, RelOp.holds_eq, RelOp.holds_ge,
    RelOp.holds_lt, and_true, map_sub, map_add, map_mul, map_pow, map_one,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨by linarith, h2, h3, by linarith, by linarith, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨by linarith, h2, h3, by linarith, by linarith, h6, h7⟩

/-- **Common level-3 VTS polynomial (`main.tex:482`)**:
`-a⁶ + a⁴r² + 2a⁵ - 2a³r² - 2a⁴ + a²r²` in `ℝ[a, r]` (`X 0 = a`, `X 1 = r`). -/
noncomputable def pianoMoversPoly : MvPolynomial (Fin 2) ℝ :=
  -MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
    2 * MvPolynomial.X 0 ^ 5 - 2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 -
    2 * MvPolynomial.X 0 ^ 4 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2

/-- **Irreducible quartic factor (`main.tex:483`)**:
`a⁴ - a²r² - 2a³ + 2ar² + 2a² - r²` in `ℝ[a, r]` (`X 0 = a`, `X 1 = r`). -/
noncomputable def pianoMoversQuartic : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 4 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 -
    2 * MvPolynomial.X 0 ^ 3 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
    2 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2

/-- **Exact factorization (`main.tex:482-483`)**:
`-a⁶ + a⁴r² + 2a⁵ - 2a³r² - 2a⁴ + a²r² = -a² (a⁴ - a²r² - 2a³ + 2ar² + 2a² - r²)`. -/
theorem pianoMoversPoly_factorization :
    pianoMoversPoly = -(MvPolynomial.X 0 ^ 2 * pianoMoversQuartic) := by
  dsimp only [pianoMoversPoly, pianoMoversQuartic]
  ring

/-- Up-to-unit factorization matching `main.tex:483`
(`a² · (a⁴ - a²r² - 2a³ + 2ar² + 2a² - r²)`). -/
theorem pianoMoversPoly_associated :
    Associated pianoMoversPoly (MvPolynomial.X 0 ^ 2 * pianoMoversQuartic) := by
  refine ⟨Units.mk (-1) (-1) (by ring) (by ring), ?_⟩
  rw [pianoMoversPoly_factorization]
  change -(MvPolynomial.X 0 ^ 2 * pianoMoversQuartic) * (-1) = _
  ring

/-- Evaluation formula for `pianoMoversPoly` at `![a, r]`. -/
theorem eval_pianoMoversPoly (a r : ℝ) :
    MvPolynomial.eval ![a, r] pianoMoversPoly =
      a ^ 2 * ((a - 1) ^ 2 * (r ^ 2 - a ^ 2) - a ^ 2) := by
  simp only [pianoMoversPoly, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Helper: `X² - 2 X + 2 : Polynomial ℝ` is irreducible over `ℝ`. -/
private theorem irreducible_quad_a :
    Irreducible (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℝ) := by
  let q : Polynomial ℝ := Polynomial.X ^ 2 - 2 * Polynomial.X + 2
  have hdeg : q.natDegree = 2 := by
    have hq : q = Polynomial.X ^ 2 + (-2 * Polynomial.X + 2) := by dsimp only [q]; ring
    rw [hq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · calc (-2 * Polynomial.X + 2 : Polynomial ℝ).natDegree
          ≤ max (-2 * Polynomial.X : Polynomial ℝ).natDegree (2 : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by
            refine max_le ?_ (by simp)
            calc (-2 * Polynomial.X : Polynomial ℝ).natDegree
                ≤ (-2 : Polynomial ℝ).natDegree + (Polynomial.X : Polynomial ℝ).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 1 := by simp
        _ < (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by simp
  have hno_root : ∀ x : ℝ, q.eval x ≠ 0 := by
    intro x
    have h1 : q.eval x = (x - 1) ^ 2 + 1 := by
      simp [q]
      ring
    rw [h1]
    positivity
  change Irreducible q
  refine ⟨?_, fun u v huv ↦ ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hq0 : q ≠ 0 := fun h ↦ hno_root 0 (by simp [h])
    have hu0 : u ≠ 0 := fun h ↦ hq0 (by simp [huv, h])
    have hv0 : v ≠ 0 := fun h ↦ hq0 (by simp [huv, h])
    have hsum : u.natDegree + v.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg]
    by_cases hu_deg : u.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
      have hc0 : u.coeff 0 ≠ 0 := fun h ↦
        hu0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg, h, map_zero])
      exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
    · by_cases hv_deg : v.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg]
        have hc0 : v.coeff 0 ≠ 0 := fun h ↦
          hv0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg, h, map_zero])
        exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
      · exfalso
        have hu1 : u.natDegree = 1 := by omega
        have hlin : u = Polynomial.C u.leadingCoeff * Polynomial.X + Polynomial.C (u.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp [Polynomial.leadingCoeff, hu1]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2)]
        have hlne : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu0
        let root : ℝ := -u.coeff 0 / u.leadingCoeff
        have huroot : u.eval root = 0 := by
          rw [hlin]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, root]
          field_simp [hlne]
          ring
        have hqroot : q.eval root = 0 := by
          rw [huv, Polynomial.eval_mul, huroot, zero_mul]
        exact hno_root root hqroot

/-- **Irreducibility of the quartic factor (`main.tex:483`)**:
`a⁴ - a²r² - 2a³ + 2ar² + 2a² - r²` is irreducible in `ℝ[a, r]`. -/
theorem pianoMoversQuartic_irreducible : Irreducible pianoMoversQuartic := by
  -- Reinterpret `pianoMoversQuartic` in `(ℝ[a])[r]` via `lastVarEquiv 1` and `finSuccEquiv`.
  let e1 : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ :=
    (MvPolynomial.finSuccEquiv ℝ 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)))
  let Φ : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
    (lastVarEquiv 1).trans (Polynomial.mapAlgEquiv e1)
  rw [← MulEquiv.irreducible_iff Φ.toMulEquiv]
  change Irreducible (Φ pianoMoversQuartic)
  let A : Polynomial ℝ := -((Polynomial.X - 1) ^ 2)
  let B : Polynomial ℝ := Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 2 * Polynomial.X + 2)
  have hΦX0 : Φ (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
    have i0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    dsimp only [Φ, e1]
    rw [AlgEquiv.trans_apply, i0, lastVarEquiv_X_castSucc]
    change Polynomial.map _ (Polynomial.C (MvPolynomial.X 0)) = Polynomial.C Polynomial.X
    rw [Polynomial.map_C]
    congr 1
    simp [MvPolynomial.finSuccEquiv_X_zero]
  have hΦX1 : Φ (MvPolynomial.X 1) = Polynomial.X := by
    have i1 : (1 : Fin 2) = Fin.last 1 := rfl
    dsimp only [Φ]
    rw [AlgEquiv.trans_apply, i1, lastVarEquiv_X_last]
    change Polynomial.map _ Polynomial.X = Polynomial.X
    rw [Polynomial.map_X]
  have hQ : Φ pianoMoversQuartic = Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B := by
    dsimp only [pianoMoversQuartic, A, B]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg, hΦX0, hΦX1]
    ring
  rw [hQ]
  have hA0 : A ≠ 0 := by
    intro h
    have h0 := congr_arg (Polynomial.eval (0 : ℝ)) h
    norm_num [A] at h0
  have hdegQ : (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul hA0, Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hA0, Polynomial.natDegree_X_pow]
      norm_num
  have hcopAB : ∀ p : Polynomial ℝ, p ∣ A → p ∣ B → IsUnit p := by
    intro p hpA hpB
    have hp_dvd : p ∣ (Polynomial.X - 1 : Polynomial ℝ) ^ 2 := by
      obtain ⟨k, hk⟩ := hpA
      exact ⟨-k, by dsimp only [A] at hk; linear_combination -hk⟩
    by_contra hnu
    have hdeg_p : 0 < p.natDegree := by
      by_contra h0
      have h0' : p.natDegree = 0 := by omega
      apply hnu
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0']
      have hc0 : p.coeff 0 ≠ 0 := by
        intro hc
        have hp0 : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0', hc, map_zero]
        rw [hp0, zero_dvd_iff] at hpA
        exact hA0 hpA
      exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
    have hp_X1 : p.eval 1 = 0 := by
      have hirr1 : Prime (Polynomial.X - 1 : Polynomial ℝ) :=
        (Polynomial.irreducible_X_sub_C (1 : ℝ)).prime
      obtain ⟨q, hq_irr, hq_dvd_p⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun hp0 ↦ hA0 (zero_dvd_iff.mp (hp0 ▸ hpA)))
      have hq_dvd_sq : q ∣ (Polynomial.X - 1 : Polynomial ℝ) ^ 2 := hq_dvd_p.trans hp_dvd
      have hq_dvd_lin : q ∣ Polynomial.X - 1 :=
        hq_irr.prime.dvd_of_dvd_pow hq_dvd_sq
      have hassoc : Associated (Polynomial.X - 1 : Polynomial ℝ) q := by
        have h1 := (Polynomial.irreducible_X_sub_C (1 : ℝ)).dvd_iff.mp hq_dvd_lin
        exact h1.resolve_left hq_irr.not_isUnit
      have hlin_dvd_p : Polynomial.X - 1 ∣ p := hassoc.dvd.trans hq_dvd_p
      obtain ⟨w, hw⟩ := hlin_dvd_p
      rw [hw]
      simp
    obtain ⟨w, hw⟩ := hpB
    have hB1 := congr_arg (Polynomial.eval (1 : ℝ)) hw
    simp [B, hp_X1] at hB1
  refine ⟨?_, fun u v huv ↦ ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hQ0 : Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B ≠ 0 := fun h ↦ by
      rw [h, Polynomial.natDegree_zero] at hdegQ; omega
    have hu0 : u ≠ 0 := fun h ↦ hQ0 (by simp [huv, h])
    have hv0 : v ≠ 0 := fun h ↦ hQ0 (by simp [huv, h])
    have hsum : u.natDegree + v.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdegQ]
    by_cases hu_deg : u.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg] at huv ⊢
      have hdA : u.coeff 0 ∣ A := by
        refine ⟨v.coeff 2, ?_⟩
        have hc := congr_arg (fun P : Polynomial (Polynomial ℝ) ↦ P.coeff 2) huv
        simpa [Polynomial.coeff_X_pow] using hc
      have hdB : u.coeff 0 ∣ B := by
        refine ⟨v.coeff 0, ?_⟩
        have hc := congr_arg (fun P : Polynomial (Polynomial ℝ) ↦ P.coeff 0) huv
        simpa [Polynomial.coeff_X_pow] using hc
      exact (hcopAB (u.coeff 0) hdA hdB).map Polynomial.C
    · by_cases hv_deg : v.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg] at huv ⊢
        rw [mul_comm u] at huv
        have hdA : v.coeff 0 ∣ A := by
          refine ⟨u.coeff 2, ?_⟩
          have hc := congr_arg (fun P : Polynomial (Polynomial ℝ) ↦ P.coeff 2) huv
          simpa [Polynomial.coeff_X_pow] using hc
        have hdB : v.coeff 0 ∣ B := by
          refine ⟨u.coeff 0, ?_⟩
          have hc := congr_arg (fun P : Polynomial (Polynomial ℝ) ↦ P.coeff 0) huv
          simpa [Polynomial.coeff_X_pow] using hc
        exact (hcopAB (v.coeff 0) hdA hdB).map Polynomial.C
      · exfalso
        have hu1 : u.natDegree = 1 := by omega
        have hv1 : v.natDegree = 1 := by omega
        have hlin_u : u = Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2)]
        have hlin_v : v = Polynomial.C (v.coeff 1) * Polynomial.X + Polynomial.C (v.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < k + 2)]
        rw [hlin_u, hlin_v] at huv
        have hmul : (Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0)) *
            (Polynomial.C (v.coeff 1) * Polynomial.X + Polynomial.C (v.coeff 0)) =
            Polynomial.C (u.coeff 1 * v.coeff 1) * Polynomial.X ^ 2 +
            Polynomial.C (u.coeff 1 * v.coeff 0 + u.coeff 0 * v.coeff 1) * Polynomial.X +
            Polynomial.C (u.coeff 0 * v.coeff 0) := by
          simp only [map_mul, map_add]; ring
        rw [hmul] at huv
        have hc2 : A = u.coeff 1 * v.coeff 1 := by
          have hc := congr_arg (fun P : Polynomial (Polynomial ℝ) ↦ P.coeff 2) huv
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C] at hc
          simpa using hc
        have hc1 : (0 : Polynomial ℝ) = u.coeff 1 * v.coeff 0 + u.coeff 0 * v.coeff 1 := by
          have hc := congr_arg (fun P : Polynomial (Polynomial ℝ) ↦ P.coeff 1) huv
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C] at hc
          simpa using hc
        have hc0 : B = u.coeff 0 * v.coeff 0 := by
          have hc := congr_arg (fun P : Polynomial (Polynomial ℝ) ↦ P.coeff 0) huv
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C] at hc
          simpa using hc
        have hsq : (u.coeff 1 * v.coeff 0) ^ 2 =
            (Polynomial.X - 1) ^ 2 * Polynomial.X ^ 2 *
              (Polynomial.X ^ 2 - 2 * Polynomial.X + 2) := by
          have h1 : -(u.coeff 1 * v.coeff 0) ^ 2 =
              (u.coeff 1 * v.coeff 1) * (u.coeff 0 * v.coeff 0) := by
            have h0v1 : u.coeff 0 * v.coeff 1 = -(u.coeff 1 * v.coeff 0) := by
              linear_combination -hc1
            calc -(u.coeff 1 * v.coeff 0) ^ 2
                = (u.coeff 1 * v.coeff 0) * -(u.coeff 1 * v.coeff 0) := by ring
              _ = (u.coeff 1 * v.coeff 0) * (u.coeff 0 * v.coeff 1) := by rw [← h0v1]
              _ = (u.coeff 1 * v.coeff 1) * (u.coeff 0 * v.coeff 0) := by ring
          rw [← hc2, ← hc0] at h1
          dsimp only [A, B] at h1
          linear_combination -h1
        let q : Polynomial ℝ := Polynomial.X ^ 2 - 2 * Polynomial.X + 2
        have hq_prime : Prime q := irreducible_quad_a.prime
        have hq_dvd_sq : q ∣ (u.coeff 1 * v.coeff 0) ^ 2 :=
          ⟨(Polynomial.X - 1) ^ 2 * Polynomial.X ^ 2, by rw [hsq, mul_comm]⟩
        have hq_dvd : q ∣ u.coeff 1 * v.coeff 0 := hq_prime.dvd_of_dvd_pow hq_dvd_sq
        obtain ⟨k, hk⟩ := hq_dvd
        have hq_dvd_prod : q ∣ (Polynomial.X - 1) ^ 2 * Polynomial.X ^ 2 := by
          refine ⟨k ^ 2, ?_⟩
          apply mul_right_cancel₀ hq_prime.ne_zero
          calc (Polynomial.X - 1) ^ 2 * Polynomial.X ^ 2 * q = (u.coeff 1 * v.coeff 0) ^ 2 :=
                hsq.symm
            _ = (q * k) ^ 2 := by rw [hk]
            _ = q * k ^ 2 * q := by ring
        have hq_dvd_lin : q ∣ Polynomial.X - 1 ∨ q ∣ Polynomial.X := by
          rcases hq_prime.dvd_or_dvd hq_dvd_prod with h1 | h2
          · exact Or.inl (hq_prime.dvd_of_dvd_pow h1)
          · exact Or.inr (hq_prime.dvd_of_dvd_pow h2)
        have hdeg_q : q.natDegree = 2 := by
          have hq : q = Polynomial.X ^ 2 + (-2 * Polynomial.X + 2) := by dsimp only [q]; ring
          rw [hq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow 2
          · calc (-2 * Polynomial.X + 2 : Polynomial ℝ).natDegree
                ≤ max (-2 * Polynomial.X : Polynomial ℝ).natDegree (2 : Polynomial ℝ).natDegree :=
                  Polynomial.natDegree_add_le _ _
              _ ≤ 1 := by
                  refine max_le ?_ (by simp)
                  calc (-2 * Polynomial.X : Polynomial ℝ).natDegree
                      ≤ (-2 : Polynomial ℝ).natDegree + (Polynomial.X : Polynomial ℝ).natDegree :=
                        Polynomial.natDegree_mul_le
                    _ ≤ 1 := by simp
              _ < (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by simp
        rcases hq_dvd_lin with h1 | h2
        · have hne : (Polynomial.X - 1 : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
          have hle := Polynomial.natDegree_le_of_dvd h1 hne
          have hd1 : (Polynomial.X - 1 : Polynomial ℝ).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C 1
          omega
        · have hne : (Polynomial.X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
          have hle := Polynomial.natDegree_le_of_dvd h2 hne
          have hd1 : (Polynomial.X : Polynomial ℝ).natDegree = 1 := Polynomial.natDegree_X
          omega

/-- **Degree 4 in `a` (`main.tex:483`)**:
`pianoMoversQuartic` has degree `4` (`> 3`) in `a = X 0`, making it intraversible for VTS. -/
theorem pianoMoversQuartic_degree_a :
    (MvPolynomial.finSuccEquiv ℝ 1 pianoMoversQuartic).natDegree = 4 := by
  let P : Polynomial (MvPolynomial (Fin 1) ℝ) := MvPolynomial.finSuccEquiv ℝ 1 pianoMoversQuartic
  have hP : P =
      Polynomial.X ^ 4 - Polynomial.C (MvPolynomial.X 0 ^ 2) * Polynomial.X ^ 2 -
        2 * Polynomial.X ^ 3 + Polynomial.C (2 * MvPolynomial.X 0 ^ 2) * Polynomial.X +
        2 * Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 0 ^ 2) := by
    have i1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    dsimp only [P, pianoMoversQuartic]
    rw [i1]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
      MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
    ring
  have hcoeff4 : P.coeff 4 = 1 := by
    rw [hP]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_ofNat_mul]
    norm_num
  have hle4 : P.natDegree ≤ 4 := by
    rw [hP]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · exact le_trans Polynomial.natDegree_mul_le (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans Polynomial.natDegree_mul_le (by simp)
  have hge4 : 4 ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff4]; exact one_ne_zero)
  exact le_antisymm hle4 hge4

/-- **Exact 3-variable VTS elimination of `b, c, d` (`main.tex:482`)**:
Eliminating `b`, `c`, `d` from the Piano Movers formula reduces it exactly to a single
existential quantifier in `a` governed by the level-3 common polynomial `pianoMoversPoly`:
`pianoMoversFormula r ↔ ∃ a : ℝ, 1 < a ∧ 0 < eval ![a, r] pianoMoversPoly`. -/
theorem pianoMoversFormula_elim_bcd (r : ℝ) :
    pianoMoversFormula r ↔ ∃ a : ℝ, 1 < a ∧ 0 < MvPolynomial.eval ![a, r] pianoMoversPoly := by
  rw [pianoMoversFormula_iff_exists]
  constructor
  · rintro ⟨a, b, c, d, hab, ha0, hb0, hc1, hd1, hce, hde⟩
    have hcb : b * c = a * (1 + b) := by linarith
    have hda : a * d = b * (a - 1) := by linarith
    have ha1 : 1 < a := by
      by_contra hle
      push Not at hle
      have h1 : b * c ≤ b := by nlinarith
      have h2 : a * (1 + b) ≤ b := by linarith
      have h3 : a + (a - 1) * b ≤ 0 := by linarith
      have h4 : 0 ≤ (a - 1) * b := by nlinarith
      have ha_zero : a = 0 := by linarith
      rw [ha_zero] at h2
      linarith
    have hba : b * (a - 1) < -a := by nlinarith
    have hsq : a ^ 2 < b ^ 2 * (a - 1) ^ 2 := by
      have hneg1 : 0 < -(b * (a - 1)) := by linarith
      have hneg2 : a < -(b * (a - 1)) := by linarith
      nlinarith
    refine ⟨a, ha1, ?_⟩
    rw [eval_pianoMoversPoly]
    have hb2 : r ^ 2 - a ^ 2 = b ^ 2 := by linarith
    rw [hb2]
    have ha2_pos : 0 < a ^ 2 := by positivity
    have hinner : 0 < (a - 1) ^ 2 * b ^ 2 - a ^ 2 := by linarith
    exact mul_pos ha2_pos hinner
  · rintro ⟨a, ha1, hpoly⟩
    rw [eval_pianoMoversPoly] at hpoly
    have ha_pos : 0 < a := by linarith
    have ha2_pos : 0 < a ^ 2 := by positivity
    have hinner : 0 < (a - 1) ^ 2 * (r ^ 2 - a ^ 2) - a ^ 2 :=
      pos_of_mul_pos_right hpoly (le_of_lt ha2_pos)
    have hsub_pos : 0 < r ^ 2 - a ^ 2 := by
      have h1 : a ^ 2 < (a - 1) ^ 2 * (r ^ 2 - a ^ 2) := by linarith
      have h2 : 0 < (a - 1) ^ 2 := by
        have : 0 < a - 1 := by linarith
        positivity
      nlinarith
    let b : ℝ := -Real.sqrt (r ^ 2 - a ^ 2)
    have hb_sq : b ^ 2 = r ^ 2 - a ^ 2 := by
      dsimp only [b]
      rw [neg_sq, Real.sq_sqrt (le_of_lt hsub_pos)]
    have hb_neg : b < 0 := by
      dsimp only [b]
      exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hsub_pos)
    have hba : b * (a - 1) < -a := by
      have hsq_gt : a ^ 2 < (-(b * (a - 1))) ^ 2 := by
        have : (-(b * (a - 1))) ^ 2 = (a - 1) ^ 2 * b ^ 2 := by ring
        rw [this, hb_sq]
        linarith
      have hpos_rhs : 0 < -(b * (a - 1)) := by
        have : 0 < a - 1 := by linarith
        nlinarith
      nlinarith
    let c : ℝ := a * (1 + b) / b
    let d : ℝ := b * (a - 1) / a
    refine ⟨a, b, c, d, ?_, by linarith, hb_neg, ?_, ?_, ?_, ?_⟩
    · linarith
    · dsimp only [c]
      rw [le_div_iff_of_neg hb_neg]
      linarith
    · dsimp only [d]
      rw [div_lt_iff₀ ha_pos]
      linarith
    · dsimp only [c]
      have hb_ne : b ≠ 0 := hb_neg.ne
      field_simp [hb_ne]
      ring
    · dsimp only [d]
      have ha_ne : a ≠ 0 := ha_pos.ne'
      field_simp [ha_ne]
      ring

/-- **Exact Quantifier Elimination solution for the Piano Movers Problem (`main.tex:476-484`)**:
`pianoMoversFormula r ↔ 8 < r ^ 2`. -/
theorem pianoMoversFormula_iff (r : ℝ) : pianoMoversFormula r ↔ 8 < r ^ 2 := by
  rw [pianoMoversFormula_elim_bcd]
  constructor
  · rintro ⟨a, ha1, hpoly⟩
    rw [eval_pianoMoversPoly] at hpoly
    have ha2_pos : 0 < a ^ 2 := by positivity
    have hinner : 0 < (a - 1) ^ 2 * (r ^ 2 - a ^ 2) - a ^ 2 :=
      pos_of_mul_pos_right hpoly (le_of_lt ha2_pos)
    have hident : a ^ 2 * ((a - 1) ^ 2 + 1) - 8 * (a - 1) ^ 2 =
        (a - 2) ^ 2 * (a ^ 2 + 2 * a - 2) := by ring
    have hquad_pos : 0 < a ^ 2 + 2 * a - 2 := by nlinarith
    have hge8 : 8 * (a - 1) ^ 2 ≤ a ^ 2 * ((a - 1) ^ 2 + 1) := by
      have : 0 ≤ (a - 2) ^ 2 * (a ^ 2 + 2 * a - 2) := by positivity
      linarith
    have hlt_r : a ^ 2 * ((a - 1) ^ 2 + 1) < (a - 1) ^ 2 * r ^ 2 := by linarith
    have hsq_pos : 0 < (a - 1) ^ 2 := by
      have : 0 < a - 1 := by linarith
      positivity
    nlinarith
  · intro hr
    refine ⟨2, by norm_num, ?_⟩
    rw [eval_pianoMoversPoly]
    linarith

/-- Quantifier-free `IsQESolution` certificate for `pianoMoversPrenex`:
`r² - 8 > 0` (`RealFormula.atom .gt (X 0 ^ 2 - 8)`). -/
theorem pianoMoversPrenex_isQESolution :
    IsQESolution pianoMoversPrenex (RealFormula.atom (MvPolynomial.X 0 ^ 2 - 8) .gt) := by
  rw [isQESolution_iff]
  intro y
  have hy : y = ![y 0] := by
    ext i
    fin_cases i
    rfl
  rw [hy, pianoMoversPrenex_holds_iff, pianoMoversFormula_iff]
  simp only [RealFormula.holds_atom, RelOp.holds_gt, map_sub, map_pow, map_ofNat,
    MvPolynomial.eval_X, Matrix.cons_val_zero]
  constructor <;> intro h <;> linarith

/-- Concrete positive witness for the Piano Movers Problem (`r = 3`, `3² = 9 > 8`). -/
theorem pianoMoversFormula_three : pianoMoversFormula 3 := by
  rw [pianoMoversFormula_iff]
  norm_num

/-- Concrete negative witness for the Piano Movers Problem (`r = 2`, `2² = 4 ≤ 8`). -/
theorem not_pianoMoversFormula_two : ¬ pianoMoversFormula 2 := by
  rw [pianoMoversFormula_iff]
  norm_num

end Papers.arxiv_2302_06814
