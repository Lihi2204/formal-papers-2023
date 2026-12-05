module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, Benjamin Siskind, "Part 1 of
   Martin’s Conjecture for order-preserving and measure-preserving functions", arXiv:2305.19646,
   https://arxiv.org/abs/2305.19646, DOI: https://doi.org/10.1090/jams/1046. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.Computability.TuringDegree.PostHierarchy
public import Mathlib.Topology.Instances.CantorSet

/-!
# Core Definitions for Martin's Conjecture on Order- and Measure-Preserving Functions

Foundational definitions and canonical-carrier bridges for Lutz and Siskind's
*Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions*
(`arXiv:2305.19646`, JAMS 2024):
- Cantor space `ℕ → Bool` and total Turing degrees `TotalTuringDegree`.
- Turing reducibility `turingLe`, equivalence `turingEquiv`, binary join `turingJoin`,
  countable uniform join `uniformJoin`, Turing jump `turingJump`, and arithmetic reducibility
  `arithLe`.
- Cones, cofinal sets, Turing-invariant functions, Martin order `MartinLe` / `MartinEquiv`,
  regressive, order-preserving, uniformly invariant, measure-preserving (`def:intro_mp`),
  and almost order-preserving functions, together with the characterization of measure-preserving
  functions as Martin upper bounds for all constants (Section 1.3).

## Main declarations
* `Papers.arxiv_2305_19646.TotalTuringDegree`, `degT`, `turingLe`, `turingEquiv`, `turingJoin`,
  `uniformJoin`, `turingJump`, `arithLe`, `arithEquiv`.
* `Papers.arxiv_2305_19646.turingCone`, `degCone`, `IsCofinal`, `IsCofinalDeg`,
  `IsTuringInvariant`, `inducedDegFun`, `MartinLe`, `MartinEquiv`, `IsConstOnCone`,
  `IsAboveIdOnCone`, `IsRegressive`, `IsOrderPreserving`, `IsUniformlyInvariant`,
  `IsMeasurePreserving`, `IsAlmostOrderPreserving`.
* `Papers.arxiv_2305_19646.isMeasurePreserving_iff_forall_martinLe_const`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 1.1–1.3: Turing-invariant functions, cones, Martin order, cofinal sets, regressive,
    order-preserving, uniformly invariant, measure-preserving (`def:intro_mp`), Proposition
    (L286).
  - Section 5.4 (L1686): almost order-preserving functions.
  - Section 6.1 (L1744): arithmetic reducibility and invariant functions.

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open PaperLib.Oracle.Single Set TauCeti.Oracle.Single

/-! ### Cantor space and total Turing degrees -/

/-- The canonical carrier of total Turing degrees $\mathcal{D}_T = 2^\omega / {\equiv_T}$. -/
abbrev TotalTuringDegree : Type := {d : TuringDegree // d.IsTotal}

/-- The subset of $\mathbb{N}$ whose indicator is `x : ℕ → Bool`. -/
def cantorToSet (x : ℕ → Bool) : Set ℕ := {n : ℕ | x n = true}

/-- Definitional unfolding of `cantorToSet`. -/
theorem cantorToSet_def (x : ℕ → Bool) : cantorToSet x = {n : ℕ | x n = true} := rfl

@[simp] theorem mem_cantorToSet_iff {x : ℕ → Bool} {n : ℕ} :
    n ∈ cantorToSet x ↔ x n = true := Iff.rfl

/-- Noncomputable inverse sending a subset `A : Set ℕ` to its characteristic real in `ℕ → Bool`. -/
noncomputable def setToCantor (A : Set ℕ) : ℕ → Bool :=
  fun n ↦ @decide (n ∈ A) (Classical.propDecidable _)

/-- Definitional unfolding of `setToCantor`. -/
theorem setToCantor_def (A : Set ℕ) :
    setToCantor A = fun n ↦ @decide (n ∈ A) (Classical.propDecidable _) := rfl

@[simp] theorem setToCantor_eq_true_iff {A : Set ℕ} {n : ℕ} :
    setToCantor A n = true ↔ n ∈ A := by
  simp [setToCantor]

@[simp] theorem cantorToSet_setToCantor (A : Set ℕ) : cantorToSet (setToCantor A) = A := by
  ext n; simp

@[simp] theorem setToCantor_cantorToSet (x : ℕ → Bool) : setToCantor (cantorToSet x) = x := by
  funext n; by_cases h : x n = true <;> simp [setToCantor, h]

/-- The total characteristic oracle `ℕ →. ℕ` of a real `x : ℕ → Bool`. -/
noncomputable def cantorOracle (x : ℕ → Bool) : ℕ →. ℕ := (cantorToSet x).oracle

/-- Definitional unfolding of `cantorOracle`. -/
theorem cantorOracle_def (x : ℕ → Bool) : cantorOracle x = (cantorToSet x).oracle := rfl

/-- Evaluating `cantorOracle x n` returns `Part.some (Bool.toNat (x n))`. -/
theorem cantorOracle_apply (x : ℕ → Bool) (n : ℕ) :
    cantorOracle x n = Part.some (Bool.toNat (x n)) := by
  rw [cantorOracle_def, Set.oracle_apply]
  cases hx : x n <;> simp [Set.indicator, hx]

/-- `Code.partAnswers` of `cantorOracle x` equals `fun n ↦ some (Bool.toNat (x n))`. -/
theorem partAnswers_cantorOracle (x : ℕ → Bool) :
    Code.partAnswers (cantorOracle x) = fun n ↦ some (Bool.toNat (x n)) := by
  funext n
  rw [Code.partAnswers_eq_some_iff, cantorOracle_apply]
  exact Part.mem_some _

/-- The total Turing degree $\mathrm{deg}_T(x)$ of `x : ℕ → Bool`. -/
noncomputable def degT (x : ℕ → Bool) : TotalTuringDegree :=
  ⟨TuringDegree.ofSet (cantorToSet x), TuringDegree.isTotal_ofSet _⟩

/-- Definitional unfolding of `degT`. -/
theorem degT_def (x : ℕ → Bool) :
    degT x = ⟨TuringDegree.ofSet (cantorToSet x), TuringDegree.isTotal_ofSet _⟩ := rfl

/-- Every total Turing degree is represented by a real in `ℕ → Bool`. -/
theorem degT_surjective : Function.Surjective degT := fun ⟨d, hd⟩ ↦ by
  obtain ⟨A, rfl⟩ := TuringDegree.isTotal_iff.mp hd
  exact ⟨setToCantor A, Subtype.ext (by simp [degT])⟩

/-- The computable total Turing degree $\mathbf{0}$. -/
noncomputable def botDeg : TotalTuringDegree := ⟨⊥, TuringDegree.isTotal_bot⟩

/-- Definitional unfolding of `botDeg`. -/
theorem botDeg_def : botDeg = ⟨⊥, TuringDegree.isTotal_bot⟩ := rfl

/-- The all-zero real `0 ∈ 2^ω`. -/
def zeroReal : ℕ → Bool := fun _ ↦ false

/-- Definitional unfolding of `zeroReal`. -/
theorem zeroReal_def : zeroReal = fun _ ↦ false := rfl

@[simp] theorem degT_zeroReal : degT zeroReal = botDeg := by
  apply Subtype.ext
  have hemp : cantorToSet zeroReal = ∅ := by ext n; simp [zeroReal]
  simp [degT, botDeg, hemp]

/-- Binary supremum of total Turing degrees. -/
noncomputable def supDeg (d₁ d₂ : TotalTuringDegree) : TotalTuringDegree :=
  ⟨d₁.1 ⊔ d₂.1, d₁.2.sup d₂.2⟩

/-- Definitional unfolding of `supDeg`. -/
theorem supDeg_def (d₁ d₂ : TotalTuringDegree) :
    supDeg d₁ d₂ = ⟨d₁.1 ⊔ d₂.1, d₁.2.sup d₂.2⟩ := rfl

theorem le_supDeg_left (d₁ d₂ : TotalTuringDegree) : d₁ ≤ supDeg d₁ d₂ :=
  show d₁.1 ≤ d₁.1 ⊔ d₂.1 from le_sup_left

theorem le_supDeg_right (d₁ d₂ : TotalTuringDegree) : d₂ ≤ supDeg d₁ d₂ :=
  show d₂.1 ≤ d₁.1 ⊔ d₂.1 from le_sup_right

theorem supDeg_le_iff {d₁ d₂ d₃ : TotalTuringDegree} :
    supDeg d₁ d₂ ≤ d₃ ↔ d₁ ≤ d₃ ∧ d₂ ≤ d₃ :=
  show d₁.1 ⊔ d₂.1 ≤ d₃.1 ↔ d₁.1 ≤ d₃.1 ∧ d₂.1 ≤ d₃.1 from sup_le_iff

theorem botDeg_le (d : TotalTuringDegree) : botDeg ≤ d :=
  show (⊥ : TuringDegree) ≤ d.1 from bot_le

/-- Turing reducibility $x \le_T y$ on Cantor space `ℕ → Bool`. -/
def turingLe (x y : ℕ → Bool) : Prop := degT x ≤ degT y

/-- Definitional unfolding of `turingLe`. -/
theorem turingLe_def (x y : ℕ → Bool) : turingLe x y = (degT x ≤ degT y) := rfl

/-- Turing reducibility on `ℕ → Bool` coincides with `TuringReducible` of characteristic oracles. -/
theorem turingLe_iff_oracle {x y : ℕ → Bool} :
    turingLe x y ↔ TuringReducible (cantorOracle x) (cantorOracle y) :=
  TuringDegree.ofSet_le_ofSet_iff

/-- Turing reducibility `x ≤_T y` is equivalent to `ComputableIn {cantorOracle y} x`. -/
theorem turingLe_iff_computableIn {x y : ℕ → Bool} :
    turingLe x y ↔ ComputableIn {cantorOracle y} x := by
  rw [turingLe_iff_oracle, cantorOracle_def, cantorOracle_def,
    Set.turingReducible_iff_computableIn_indicator]
  constructor
  · intro h
    have hdec : Computable (fun k : ℕ ↦ decide (k = 1)) :=
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
        (Primrec.const true) (Primrec.const false)).to_comp.of_eq fun k ↦ by
          by_cases hk : k = 1 <;> simp [hk]
    have hcomp : ComputableIn {(cantorToSet y).oracle}
        (fun n ↦ decide ((cantorToSet x).indicator 1 n = 1)) :=
      hdec.computableIn.comp h
    refine hcomp.of_eq fun n ↦ ?_
    cases hx : x n <;> simp [Set.indicator, hx]
  · intro h
    have hcomp : ComputableIn {(cantorToSet y).oracle} (fun n ↦ Bool.toNat (x n)) :=
      (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).to_comp.computableIn.comp h
        |>.of_eq fun n ↦ by cases x n <;> rfl
    refine hcomp.of_eq fun n ↦ ?_
    cases hx : x n <;> simp [Set.indicator, hx]

/-- Turing reducibility `x ≤_T y` is equivalent to existence of a `Single.Code` computing `x`
from `y`. -/
theorem turingLe_iff_exists_code {x y : ℕ → Bool} :
    turingLe x y ↔ ∃ c : Code, ∀ n : ℕ, Bool.toNat (x n) ∈ Code.eval (cantorOracle y) c n := by
  rw [turingLe_iff_oracle, Code.turingReducible_iff_exists_code]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun n ↦ by rw [hc, cantorOracle_apply]; exact Part.mem_some _⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, funext fun n ↦ ?_⟩
    rw [cantorOracle_apply]
    exact Part.eq_some_iff.mpr (hc n)

@[refl] theorem turingLe_refl (x : ℕ → Bool) : turingLe x x := le_rfl

theorem turingLe_trans {x y z : ℕ → Bool} (hxy : turingLe x y) (hyz : turingLe y z) :
    turingLe x z := le_trans hxy hyz

theorem zeroReal_turingLe (x : ℕ → Bool) : turingLe zeroReal x := by
  rw [turingLe_def, degT_zeroReal]; exact botDeg_le _

/-- Turing equivalence $x \equiv_T y$ on Cantor space `ℕ → Bool`. -/
def turingEquiv (x y : ℕ → Bool) : Prop := degT x = degT y

/-- Definitional unfolding of `turingEquiv`. -/
theorem turingEquiv_def (x y : ℕ → Bool) : turingEquiv x y = (degT x = degT y) := rfl

theorem turingEquiv_iff {x y : ℕ → Bool} :
    turingEquiv x y ↔ turingLe x y ∧ turingLe y x := le_antisymm_iff

@[refl] theorem turingEquiv_refl (x : ℕ → Bool) : turingEquiv x x := rfl

theorem turingEquiv_symm {x y : ℕ → Bool} (h : turingEquiv x y) : turingEquiv y x := h.symm

theorem turingEquiv_trans {x y z : ℕ → Bool} (hxy : turingEquiv x y) (hyz : turingEquiv y z) :
    turingEquiv x z := hxy.trans hyz

theorem turingEquiv_iff_oracle {x y : ℕ → Bool} :
    turingEquiv x y ↔ TuringEquivalent (cantorOracle x) (cantorOracle y) :=
  ⟨fun h ↦ TuringDegree.ofSet_eq_ofSet_iff.mp (congrArg Subtype.val h),
   fun h ↦ Subtype.ext (TuringDegree.ofSet_eq_ofSet_iff.mpr h)⟩

/-- Binary Turing join $x \oplus y$ on Cantor space `ℕ → Bool`. -/
def turingJoin (x y : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n.bodd then y n.div2 else x n.div2

/-- Definitional unfolding of `turingJoin`. -/
theorem turingJoin_def (x y : ℕ → Bool) :
    turingJoin x y = fun n ↦ if n.bodd then y n.div2 else x n.div2 := rfl

theorem cantorToSet_turingJoin (x y : ℕ → Bool) :
    cantorToSet (turingJoin x y) = (cantorToSet x).turingJoin (cantorToSet y) := by
  ext n
  rw [mem_cantorToSet_iff, Set.mem_turingJoin, turingJoin_def]
  cases hn : n.bodd <;> simp [hn]

@[simp] theorem degT_turingJoin (x y : ℕ → Bool) :
    degT (turingJoin x y) = supDeg (degT x) (degT y) := by
  apply Subtype.ext
  change TuringDegree.ofSet (cantorToSet (turingJoin x y)) =
    TuringDegree.ofSet (cantorToSet x) ⊔ TuringDegree.ofSet (cantorToSet y)
  rw [cantorToSet_turingJoin, TuringDegree.ofSet_turingJoin]

theorem turingLe_turingJoin_left (x y : ℕ → Bool) : turingLe x (turingJoin x y) := by
  rw [turingLe_def, degT_turingJoin]; exact le_supDeg_left _ _

theorem turingLe_turingJoin_right (x y : ℕ → Bool) : turingLe y (turingJoin x y) := by
  rw [turingLe_def, degT_turingJoin]; exact le_supDeg_right _ _

theorem turingJoin_turingLe_iff {x y z : ℕ → Bool} :
    turingLe (turingJoin x y) z ↔ turingLe x z ∧ turingLe y z := by
  rw [turingLe_def, degT_turingJoin, supDeg_le_iff]; rfl

theorem continuous_turingJoin :
    Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ turingJoin p.1 p.2) := by
  refine continuous_pi fun n ↦ ?_
  unfold turingJoin
  cases n.bodd
  · exact (continuous_apply n.div2).comp continuous_fst
  · exact (continuous_apply n.div2).comp continuous_snd

/-- Countable uniform Turing join $\bigoplus_{n \in \mathbb{N}} X_n$ on Cantor space. -/
def uniformJoin (X : ℕ → ℕ → Bool) : ℕ → Bool :=
  fun p ↦ X p.unpair.1 p.unpair.2

/-- Definitional unfolding of `uniformJoin`. -/
theorem uniformJoin_def (X : ℕ → ℕ → Bool) :
    uniformJoin X = fun p ↦ X p.unpair.1 p.unpair.2 := rfl

theorem cantorToSet_uniformJoin (X : ℕ → ℕ → Bool) :
    cantorToSet (uniformJoin X) = Set.uniformJoin (fun n ↦ cantorToSet (X n)) := by
  ext p
  rw [mem_cantorToSet_iff, Set.mem_uniformJoin, mem_cantorToSet_iff, uniformJoin_def]

theorem turingLe_uniformJoin (X : ℕ → ℕ → Bool) (n : ℕ) :
    turingLe (X n) (uniformJoin X) := by
  rw [turingLe_iff_oracle, cantorOracle_def, cantorOracle_def, cantorToSet_uniformJoin]
  exact Set.turingReducible_uniformJoin (fun k ↦ cantorToSet (X k)) n

/-- The Turing jump $x'$ on Cantor space `ℕ → Bool`. -/
noncomputable def turingJump (x : ℕ → Bool) : ℕ → Bool :=
  setToCantor (cantorToSet x).jump

/-- Definitional unfolding of `turingJump`. -/
theorem turingJump_def (x : ℕ → Bool) :
    turingJump x = setToCantor (cantorToSet x).jump := rfl

theorem degT_lt_degT_turingJump (x : ℕ → Bool) : degT x < degT (turingJump x) := by
  change TuringDegree.ofSet (cantorToSet x) < TuringDegree.ofSet (cantorToSet (turingJump x))
  rw [turingJump_def, cantorToSet_setToCantor]
  exact TuringDegree.ofSet_lt_ofSet_jump _

theorem turingLe_turingJump (x : ℕ → Bool) : turingLe x (turingJump x) :=
  (degT_lt_degT_turingJump x).le

theorem turingJump_turingEquiv {x y : ℕ → Bool} (h : turingEquiv x y) :
    turingEquiv (turingJump x) (turingJump y) := by
  rw [turingEquiv_iff_oracle, cantorOracle_def, cantorOracle_def, turingJump_def, turingJump_def,
    cantorToSet_setToCantor, cantorToSet_setToCantor]
  exact Set.turingEquivalent_jump_jump (turingEquiv_iff_oracle.mp h)

/-- Arithmetic reducibility $x \le_A y$ on Cantor space `ℕ → Bool`. -/
def arithLe (x y : ℕ → Bool) : Prop :=
  TauCeti.ArithmeticalHierarchy.IsArithmeticalIn (cantorToSet y) (· ∈ cantorToSet x)

/-- Definitional unfolding of `arithLe`. -/
theorem arithLe_def (x y : ℕ → Bool) :
    arithLe x y =
      TauCeti.ArithmeticalHierarchy.IsArithmeticalIn (cantorToSet y) (· ∈ cantorToSet x) := rfl

theorem arithLe_iff_exists_iterate_jump {x y : ℕ → Bool} :
    arithLe x y ↔ ∃ n : ℕ,
      TuringReducible (cantorOracle x) (Set.jump^[n] (cantorToSet y)).oracle :=
  TauCeti.ArithmeticalHierarchy.isArithmeticalIn_mem_iff_exists_turingReducible_iterate_jump

theorem turingLe_imp_arithLe {x y : ℕ → Bool} (h : turingLe x y) : arithLe x y :=
  arithLe_iff_exists_iterate_jump.mpr ⟨0, turingLe_iff_oracle.mp h⟩

@[refl] theorem arithLe_refl (x : ℕ → Bool) : arithLe x x :=
  turingLe_imp_arithLe (turingLe_refl x)

private theorem turingReducible_iterate_jump_mono {A B : Set ℕ}
    (h : TuringReducible A.oracle B.oracle) (n : ℕ) :
    TuringReducible (Set.jump^[n] A).oracle (Set.jump^[n] B).oracle := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact Set.turingReducible_jump_jump ih

private theorem turingReducible_iterate_jump_le {A : Set ℕ} {a b : ℕ} (hab : a ≤ b) :
    TuringReducible (Set.jump^[a] A).oracle (Set.jump^[b] A).oracle := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact TuringReducible.refl _
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (Set.turingReducible_jump _)

theorem arithLe_trans {x y z : ℕ → Bool} (hxy : arithLe x y) (hyz : arithLe y z) :
    arithLe x z := by
  obtain ⟨m, hm⟩ := arithLe_iff_exists_iterate_jump.mp hxy
  obtain ⟨n, hn⟩ := arithLe_iff_exists_iterate_jump.mp hyz
  refine arithLe_iff_exists_iterate_jump.mpr ⟨m + n, hm.trans ?_⟩
  rw [Function.iterate_add_apply]
  exact turingReducible_iterate_jump_mono hn m

theorem turingJoin_arithLe_iff {x y z : ℕ → Bool} :
    arithLe (turingJoin x y) z ↔ arithLe x z ∧ arithLe y z := by
  constructor
  · intro h
    exact ⟨arithLe_trans (turingLe_imp_arithLe (turingLe_turingJoin_left x y)) h,
      arithLe_trans (turingLe_imp_arithLe (turingLe_turingJoin_right x y)) h⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨m, hm⟩ := arithLe_iff_exists_iterate_jump.mp hx
    obtain ⟨n, hn⟩ := arithLe_iff_exists_iterate_jump.mp hy
    refine arithLe_iff_exists_iterate_jump.mpr ⟨max m n, ?_⟩
    rw [cantorOracle_def, cantorToSet_turingJoin, Set.oracle_turingJoin_turingReducible_iff]
    exact ⟨hm.trans (turingReducible_iterate_jump_le (le_max_left m n)),
      hn.trans (turingReducible_iterate_jump_le (le_max_right m n))⟩

/-- Arithmetic equivalence $x \equiv_A y$ on Cantor space `ℕ → Bool`. -/
def arithEquiv (x y : ℕ → Bool) : Prop := arithLe x y ∧ arithLe y x

/-- Definitional unfolding of `arithEquiv`. -/
theorem arithEquiv_def (x y : ℕ → Bool) : arithEquiv x y = (arithLe x y ∧ arithLe y x) := rfl

@[refl] theorem arithEquiv_refl (x : ℕ → Bool) : arithEquiv x x := ⟨arithLe_refl x, arithLe_refl x⟩

theorem arithEquiv_symm {x y : ℕ → Bool} (h : arithEquiv x y) : arithEquiv y x := ⟨h.2, h.1⟩

theorem arithEquiv_trans {x y z : ℕ → Bool} (hxy : arithEquiv x y) (hyz : arithEquiv y z) :
    arithEquiv x z := ⟨arithLe_trans hxy.1 hyz.1, arithLe_trans hyz.2 hxy.2⟩

/-! ### Cones, cofinality, Martin order, and classes of Turing-invariant functions -/

/-- The Turing cone above `a` in Cantor space: $\mathrm{Cone}(a) = \{x \mid x \ge_T a\}$. -/
def turingCone (a : ℕ → Bool) : Set (ℕ → Bool) := {x : ℕ → Bool | turingLe a x}

/-- Definitional unfolding of `turingCone`. -/
theorem turingCone_def (a : ℕ → Bool) : turingCone a = {x : ℕ → Bool | turingLe a x} := rfl

@[simp] theorem mem_turingCone_iff {a x : ℕ → Bool} : x ∈ turingCone a ↔ turingLe a x := Iff.rfl

/-- The cone above `d` in the total Turing degrees $\mathcal{D}_T$. -/
def degCone (d : TotalTuringDegree) : Set TotalTuringDegree := {e : TotalTuringDegree | d ≤ e}

/-- Definitional unfolding of `degCone`. -/
theorem degCone_def (d : TotalTuringDegree) : degCone d = {e : TotalTuringDegree | d ≤ e} := rfl

@[simp] theorem mem_degCone_iff {d e : TotalTuringDegree} : e ∈ degCone d ↔ d ≤ e := Iff.rfl

/-- A subset `A ⊆ 2^ω` is **cofinal in the Turing degrees** if every real is computed by some
element of `A`. -/
def IsCofinal (A : Set (ℕ → Bool)) : Prop := ∀ a : ℕ → Bool, ∃ x ∈ A, turingLe a x

/-- Definitional unfolding of `IsCofinal`. -/
theorem isCofinal_def (A : Set (ℕ → Bool)) :
    IsCofinal A = ∀ a : ℕ → Bool, ∃ x ∈ A, turingLe a x := rfl

/-- A set of total Turing degrees `A ⊆ D_T` is **cofinal** if every degree lies below an element
of `A`. -/
def IsCofinalDeg (A : Set TotalTuringDegree) : Prop := ∀ d : TotalTuringDegree, ∃ e ∈ A, d ≤ e

/-- Definitional unfolding of `IsCofinalDeg`. -/
theorem isCofinalDeg_def (A : Set TotalTuringDegree) :
    IsCofinalDeg A = ∀ d : TotalTuringDegree, ∃ e ∈ A, d ≤ e := rfl

/-- A set `A ⊆ 2^ω` is **Turing-invariant** if membership depends only on the Turing degree. -/
def IsTuringInvariantSet (A : Set (ℕ → Bool)) : Prop :=
  ∀ ⦃x y : ℕ → Bool⦄, turingEquiv x y → (x ∈ A ↔ y ∈ A)

/-- Definitional unfolding of `IsTuringInvariantSet`. -/
theorem isTuringInvariantSet_def (A : Set (ℕ → Bool)) :
    IsTuringInvariantSet A = ∀ ⦃x y : ℕ → Bool⦄, turingEquiv x y → (x ∈ A ↔ y ∈ A) := rfl

/-- A function `f : 2^ω → 2^ω` is **Turing-invariant** if `x ≡_T y → f x ≡_T f y`. -/
def IsTuringInvariant (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ ⦃x y : ℕ → Bool⦄, turingEquiv x y → turingEquiv (f x) (f y)

/-- Definitional unfolding of `IsTuringInvariant`. -/
theorem isTuringInvariant_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsTuringInvariant f = ∀ ⦃x y : ℕ → Bool⦄, turingEquiv x y → turingEquiv (f x) (f y) := rfl

/-- The function `D_T → D_T` induced by `f : 2^ω → 2^ω` (canonical when `f` is Turing-invariant). -/
noncomputable def inducedDegFun (f : (ℕ → Bool) → (ℕ → Bool)) (d : TotalTuringDegree) :
    TotalTuringDegree :=
  degT (f (degT_surjective d).choose)

/-- Definitional unfolding of `inducedDegFun`. -/
theorem inducedDegFun_def (f : (ℕ → Bool) → (ℕ → Bool)) (d : TotalTuringDegree) :
    inducedDegFun f d = degT (f (degT_surjective d).choose) := rfl

theorem inducedDegFun_degT {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsTuringInvariant f)
    (x : ℕ → Bool) : inducedDegFun f (degT x) = degT (f x) :=
  hf (degT_surjective (degT x)).choose_spec

/-- The **Martin order** $f \le_M g$: `f x ≤_T g x` on a cone. -/
def MartinLe (f g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ a : ℕ → Bool, ∀ x : ℕ → Bool, turingLe a x → turingLe (f x) (g x)

/-- Definitional unfolding of `MartinLe`. -/
theorem martinLe_def (f g : (ℕ → Bool) → (ℕ → Bool)) :
    MartinLe f g = ∃ a : ℕ → Bool, ∀ x : ℕ → Bool, turingLe a x → turingLe (f x) (g x) := rfl

theorem martinLe_refl (f : (ℕ → Bool) → (ℕ → Bool)) : MartinLe f f :=
  ⟨zeroReal, fun x _ ↦ turingLe_refl (f x)⟩

theorem martinLe_trans {f g h : (ℕ → Bool) → (ℕ → Bool)}
    (hfg : MartinLe f g) (hgh : MartinLe g h) : MartinLe f h := by
  obtain ⟨a, ha⟩ := hfg
  obtain ⟨b, hb⟩ := hgh
  exact ⟨turingJoin a b, fun x hx ↦
    turingLe_trans (ha x (turingLe_trans (turingLe_turingJoin_left a b) hx))
      (hb x (turingLe_trans (turingLe_turingJoin_right a b) hx))⟩

/-- **Martin equivalence** $f \equiv_M g$: `f x ≡_T g x` on a cone. -/
def MartinEquiv (f g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ a : ℕ → Bool, ∀ x : ℕ → Bool, turingLe a x → turingEquiv (f x) (g x)

/-- Definitional unfolding of `MartinEquiv`. -/
theorem martinEquiv_def (f g : (ℕ → Bool) → (ℕ → Bool)) :
    MartinEquiv f g =
      ∃ a : ℕ → Bool, ∀ x : ℕ → Bool, turingLe a x → turingEquiv (f x) (g x) := rfl

theorem martinEquiv_iff_martinLe {f g : (ℕ → Bool) → (ℕ → Bool)} :
    MartinEquiv f g ↔ MartinLe f g ∧ MartinLe g f := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, fun x hx ↦ (turingEquiv_iff.mp (ha x hx)).1⟩,
      ⟨a, fun x hx ↦ (turingEquiv_iff.mp (ha x hx)).2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨turingJoin a b, fun x hx ↦ turingEquiv_iff.mpr
      ⟨ha x (turingLe_trans (turingLe_turingJoin_left a b) hx),
       hb x (turingLe_trans (turingLe_turingJoin_right a b) hx)⟩⟩

/-- `f` is **constant on a cone** (up to Turing equivalence). -/
def IsConstOnCone (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ c : ℕ → Bool, MartinEquiv f (fun _ ↦ c)

/-- Definitional unfolding of `IsConstOnCone`. -/
theorem isConstOnCone_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsConstOnCone f = ∃ c : ℕ → Bool, MartinEquiv f (fun _ ↦ c) := rfl

/-- `f` is **above the identity on a cone**: $f(x) \ge_T x$ on a cone. -/
def IsAboveIdOnCone (f : (ℕ → Bool) → (ℕ → Bool)) : Prop := MartinLe id f

/-- Definitional unfolding of `IsAboveIdOnCone`. -/
theorem isAboveIdOnCone_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsAboveIdOnCone f = MartinLe id f := rfl

/-- `f` is **regressive** if $f(x) \le_T x$ for all $x$. -/
def IsRegressive (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ x : ℕ → Bool, turingLe (f x) x

/-- Definitional unfolding of `IsRegressive`. -/
theorem isRegressive_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsRegressive f = ∀ x : ℕ → Bool, turingLe (f x) x := rfl

/-- `f` is **order-preserving** if $x \le_T y \implies f(x) \le_T f(y)$. -/
def IsOrderPreserving (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ ⦃x y : ℕ → Bool⦄, turingLe x y → turingLe (f x) (f y)

/-- Definitional unfolding of `IsOrderPreserving`. -/
theorem isOrderPreserving_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsOrderPreserving f = ∀ ⦃x y : ℕ → Bool⦄, turingLe x y → turingLe (f x) (f y) := rfl

theorem IsOrderPreserving.isTuringInvariant {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsOrderPreserving f) : IsTuringInvariant f := fun _ _ hxy ↦
  turingEquiv_iff.mpr ⟨hf (turingEquiv_iff.mp hxy).1, hf (turingEquiv_iff.mp hxy).2⟩

/-- `f` is **uniformly Turing-invariant** if there is a map `u : ℕ × ℕ → ℕ × ℕ` transforming
indices witnessing $x \equiv_T y$ into indices witnessing $f(x) \equiv_T f(y)$. -/
def IsUniformlyInvariant (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ u : ℕ × ℕ → ℕ × ℕ, ∀ (x y : ℕ → Bool) (i j : ℕ),
    (∀ n, Bool.toNat (y n) ∈ Code.eval (cantorOracle x) (Denumerable.ofNat Code i) n) →
    (∀ n, Bool.toNat (x n) ∈ Code.eval (cantorOracle y) (Denumerable.ofNat Code j) n) →
    (∀ n, Bool.toNat (f y n) ∈
      Code.eval (cantorOracle (f x)) (Denumerable.ofNat Code (u (i, j)).1) n) ∧
    (∀ n, Bool.toNat (f x n) ∈
      Code.eval (cantorOracle (f y)) (Denumerable.ofNat Code (u (i, j)).2) n)

/-- Definitional unfolding of `IsUniformlyInvariant`. -/
theorem isUniformlyInvariant_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsUniformlyInvariant f =
      ∃ u : ℕ × ℕ → ℕ × ℕ, ∀ (x y : ℕ → Bool) (i j : ℕ),
        (∀ n, Bool.toNat (y n) ∈ Code.eval (cantorOracle x) (Denumerable.ofNat Code i) n) →
        (∀ n, Bool.toNat (x n) ∈ Code.eval (cantorOracle y) (Denumerable.ofNat Code j) n) →
        (∀ n, Bool.toNat (f y n) ∈
          Code.eval (cantorOracle (f x)) (Denumerable.ofNat Code (u (i, j)).1) n) ∧
        (∀ n, Bool.toNat (f x n) ∈
          Code.eval (cantorOracle (f y)) (Denumerable.ofNat Code (u (i, j)).2) n) := rfl

/-- `f` is **measure-preserving** (`def:intro_mp`, also used for non-invariant functions in §6.2)
if for every $a \in 2^\omega$, $f(x) \ge_T a$ on a cone. -/
def IsMeasurePreserving (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → turingLe a (f x)

/-- Definitional unfolding of `IsMeasurePreserving`. -/
theorem isMeasurePreserving_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsMeasurePreserving f =
      ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → turingLe a (f x) := rfl

/-- Proposition (Section 1.3, `main.tex:286`): `f` is measure-preserving if and only if `f` is
Martin above every constant function. -/
theorem isMeasurePreserving_iff_forall_martinLe_const {f : (ℕ → Bool) → (ℕ → Bool)} :
    IsMeasurePreserving f ↔ ∀ a : ℕ → Bool, MartinLe (fun _ ↦ a) f := Iff.rfl

/-- Every function above the identity on a cone is measure-preserving. -/
theorem IsAboveIdOnCone.isMeasurePreserving {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsAboveIdOnCone f) : IsMeasurePreserving f := by
  obtain ⟨c, hc⟩ := hf
  intro a
  exact ⟨turingJoin a c, fun x hx ↦
    turingLe_trans (turingLe_trans (turingLe_turingJoin_left a c) hx)
      (hc x (turingLe_trans (turingLe_turingJoin_right a c) hx))⟩

/-- A measure-preserving function is never constant on a cone. -/
theorem IsMeasurePreserving.not_isConstOnCone {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsMeasurePreserving f) : ¬ IsConstOnCone f := by
  rintro ⟨c, a, ha⟩
  obtain ⟨b, hb⟩ := hf (turingJump c)
  have h1 : turingLe (turingJump c) (f (turingJoin a b)) :=
    hb _ (turingLe_turingJoin_right a b)
  have h2 : turingEquiv (f (turingJoin a b)) c :=
    ha _ (turingLe_turingJoin_left a b)
  have hle : degT (turingJump c) ≤ degT c :=
    le_trans h1 (le_of_eq h2)
  exact (degT_lt_degT_turingJump c).not_ge hle

/-- `f` is **almost order-preserving** (Section 5.4, `main.tex:1686`) if for every `x`,
`f(y) ≥_T f(x)` on a cone. -/
def IsAlmostOrderPreserving (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ x : ℕ → Bool, ∃ b : ℕ → Bool, ∀ y : ℕ → Bool, turingLe b y → turingLe (f x) (f y)

/-- Definitional unfolding of `IsAlmostOrderPreserving`. -/
theorem isAlmostOrderPreserving_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsAlmostOrderPreserving f =
      ∀ x : ℕ → Bool, ∃ b : ℕ → Bool, ∀ y : ℕ → Bool, turingLe b y → turingLe (f x) (f y) := rfl

theorem IsOrderPreserving.isAlmostOrderPreserving {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsOrderPreserving f) : IsAlmostOrderPreserving f :=
  fun x ↦ ⟨x, fun _ hy ↦ hf hy⟩

end Papers.arxiv_2305_19646
