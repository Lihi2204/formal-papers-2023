module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Petros Maragos,
   "Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural
   Networks", arXiv:2306.15157 (v1), https://arxiv.org/abs/2306.15157v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.Analysis.AbstractConvexity.Basic
public import PaperLib.Geometry.Convex.Zonotope
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Lattice
import PaperLib.Data.EReal.Lattice

/-!
# Tropical Polynomials, Extended Newton Functions, and Tropical Division Foundations

Foundational definitions, canonical semiring and convex-analytic bridges, and order duality via
Extended Newton Functions for max-plus tropical polynomial division (`arXiv:2306.15157v1`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_15157.TropPoly`, `TropPoly.eval`, `TropPoly.evalEReal`,
  `TropPoly.evalReal`, `TropPoly.trop_eval_eq_sum`, `TropPoly.toTropicalPolynomial`,
  `TropPoly.ofTropicalPolynomial`, `TropPoly.sup`, `TropPoly.add`, `TropPoly.subTerms`,
  `TropPoly.finsetSup`, `TropPoly.finsetSum`.
* `TropPoly.newtonPolytope`, `TropPoly.extNewtonPolytope`, `TropPoly.enf`,
  `TropPoly.evalEReal_eq_iSup_enf`, `TropPoly.eval_le_iff_enf_le`.
* `Papers.arxiv_2306_15157.dotPairing`, `Papers.arxiv_2306_15157.convexConj`,
  `Papers.arxiv_2306_15157.convexBiconj`, `Papers.arxiv_2306_15157.IsQuotient`,
  `Papers.arxiv_2306_15157.IsRemainder`, `Papers.arxiv_2306_15157.IsDivisionPair`,
  `Papers.arxiv_2306_15157.IsNontrivialDivision`,
  `Papers.arxiv_2306_15157.IsEffectiveDivision`, `Papers.arxiv_2306_15157.polyDiff`,
  `Papers.arxiv_2306_15157.monomialBound`, `Papers.arxiv_2306_15157.newtonQuotientSet`.

## Source correspondence

* Section II: `TropPoly`,
  `TropPoly.newtonPolytope`, `TropPoly.extNewtonPolytope`, `TropPoly.enf`, `convexConj`, and
  Proposition 1 (`\label{LemmaBackground}`, `TropPoly.eval_le_iff_enf_le`, proved in Appendix
  `\label{monotonic_Prop}`).
* Section III: Definition 1 (`\label{QuotDef}`,
  `IsQuotient`, `IsRemainder`, `IsDivisionPair`), `monomialBound`,
  `convexBiconj`, `IsNontrivialDivision`, `IsEffectiveDivision`, and
  `newtonQuotientSet`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2306_15157

/-! ### 1. Tropical Polynomial Representation and Bridges -/

/-- Representation of an `n`-variate max-plus tropical polynomial by its finite list of real
affine monomial terms `x ↦ a_iᵀ x + b_i` (with `numTerms = 0` representing `-∞`). -/
structure TropPoly (n : ℕ) where
  /-- Number of finite affine monomial terms. -/
  numTerms : ℕ
  /-- Slope vector `a_i ∈ ℝ^n` of the `i`-th term. -/
  slope : Fin numTerms → Fin n → ℝ
  /-- Real intercept `b_i ∈ ℝ` of the `i`-th term. -/
  intercept : Fin numTerms → ℝ

namespace TropPoly

/-- The identically `-∞` (`⊥`) tropical polynomial in `n` variables, having zero finite terms. -/
@[expose] def bot (n : ℕ) : TropPoly n := ⟨0, Fin.elim0, Fin.elim0⟩

theorem bot_def (n : ℕ) : bot n = ⟨0, Fin.elim0, Fin.elim0⟩ := (rfl)

@[simp] theorem bot_numTerms (n : ℕ) : (bot n).numTerms = 0 := (rfl)

/-- Single-term tropical monomial `x ↦ aᵀ x + b` with real intercept `b`. -/
@[expose] def monomial {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : TropPoly n :=
  ⟨1, fun _ ↦ a, fun _ ↦ b⟩

theorem monomial_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    monomial a b = ⟨1, fun _ ↦ a, fun _ ↦ b⟩ := (rfl)

@[simp] theorem monomial_numTerms {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (monomial a b).numTerms = 1 := (rfl)

@[simp] theorem monomial_slope {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (i : Fin (monomial a b).numTerms) :
    (monomial a b).slope i = a := (rfl)

@[simp] theorem monomial_intercept {n : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (i : Fin (monomial a b).numTerms) : (monomial a b).intercept i = b := (rfl)

/-- Constant real tropical polynomial `x ↦ c` (slope `0`, intercept `c`). -/
@[expose] def const (n : ℕ) (c : ℝ) : TropPoly n := monomial 0 c

theorem const_def (n : ℕ) (c : ℝ) : const n c = monomial 0 c := (rfl)

@[simp] theorem const_numTerms (n : ℕ) (c : ℝ) : (const n c).numTerms = 1 := (rfl)

@[simp] theorem const_slope (n : ℕ) (c : ℝ) (i : Fin (const n c).numTerms) :
    (const n c).slope i = 0 := (rfl)

@[simp] theorem const_intercept (n : ℕ) (c : ℝ) (i : Fin (const n c).numTerms) :
    (const n c).intercept i = c := (rfl)

/-- The real zero tropical polynomial `x ↦ 0` (the multiplicative identity for max-plus `+`). -/
@[expose] def zeroConst (n : ℕ) : TropPoly n := const n 0

theorem zeroConst_def (n : ℕ) : zeroConst n = const n 0 := (rfl)

@[simp] theorem zeroConst_numTerms (n : ℕ) : (zeroConst n).numTerms = 1 := (rfl)

@[simp] theorem zeroConst_slope (n : ℕ) (i : Fin (zeroConst n).numTerms) :
    (zeroConst n).slope i = 0 := (rfl)

@[simp] theorem zeroConst_intercept (n : ℕ) (i : Fin (zeroConst n).numTerms) :
    (zeroConst n).intercept i = 0 := (rfl)

/-- Constructs a `TropPoly n` from slopes `a : Fin m → Fin n → ℝ` and extended intercepts
`b : Fin m → WithBot ℝ` by retaining the indices where `b i ≠ ⊥`. -/
noncomputable def ofWithBot {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → WithBot ℝ) :
    TropPoly n :=
  let S : Finset (Fin m) := @Finset.filter (Fin m) (fun i ↦ b i ≠ ⊥) (Classical.decPred _)
    Finset.univ
  ⟨S.card, fun k ↦ a (S.equivFin.symm k),
    fun k ↦ (b (S.equivFin.symm k)).unbot
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (S.equivFin.symm k).2).2⟩

/-- Evaluates a tropical polynomial `p` at `x ∈ ℝ^n` in `WithBot ℝ = ℝ ∪ {-∞}`. -/
def eval {n : ℕ} (p : TropPoly n) (x : Fin n → ℝ) : WithBot ℝ :=
  Finset.univ.sup fun i ↦ ((dotProduct (p.slope i) x + p.intercept i : ℝ) : WithBot ℝ)

theorem eval_def {n : ℕ} (p : TropPoly n) (x : Fin n → ℝ) :
    p.eval x = Finset.univ.sup fun i ↦
      ((dotProduct (p.slope i) x + p.intercept i : ℝ) : WithBot ℝ) := (rfl)

/-- Evaluates a tropical polynomial `p` at `x ∈ ℝ^n` in `EReal = ℝ ∪ {-∞, +∞}`. -/
noncomputable def evalEReal {n : ℕ} (p : TropPoly n) (x : Fin n → ℝ) : EReal :=
  (p.eval x).recBotCoe ⊥ fun r : ℝ ↦ (r : EReal)

theorem evalEReal_def {n : ℕ} (p : TropPoly n) (x : Fin n → ℝ) :
    p.evalEReal x = (p.eval x).recBotCoe ⊥ fun r : ℝ ↦ (r : EReal) := (rfl)

/-- Real-valued evaluation of a tropical polynomial `p` having at least one finite term. -/
def evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) (x : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin p.numTerms)).sup'
    (by
      have : Nonempty (Fin p.numTerms) := Fin.pos_iff_nonempty.mp hp
      exact Finset.univ_nonempty)
    (fun i ↦ dotProduct (p.slope i) x + p.intercept i)

theorem evalReal_def {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) (x : Fin n → ℝ) :
    p.evalReal hp x =
      (Finset.univ : Finset (Fin p.numTerms)).sup'
        (by
          have : Nonempty (Fin p.numTerms) := Fin.pos_iff_nonempty.mp hp
          exact Finset.univ_nonempty)
        (fun i ↦ dotProduct (p.slope i) x + p.intercept i) := (rfl)

@[simp] theorem eval_bot {n : ℕ} (x : Fin n → ℝ) : (bot n).eval x = ⊥ := by
  simp [eval_def, bot_def]

@[simp] theorem evalEReal_bot {n : ℕ} (x : Fin n → ℝ) : (bot n).evalEReal x = ⊥ := by
  simp [evalEReal_def]

@[simp] theorem eval_monomial {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    (monomial a b).eval x = ((dotProduct a x + b : ℝ) : WithBot ℝ) := by
  simp [eval_def, monomial_def]

@[simp] theorem eval_const {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    (const n c).eval x = (c : WithBot ℝ) := by simp [const_def]

@[simp] theorem eval_zeroConst {n : ℕ} (x : Fin n → ℝ) :
    (zeroConst n).eval x = ((0 : ℝ) : WithBot ℝ) := by simp [zeroConst_def]

/-- `TropPoly.ofWithBot a b` evaluates to `⋁_i (a_iᵀ x + b_i)` in `WithBot ℝ`. -/
@[simp]
theorem eval_ofWithBot {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → WithBot ℝ)
    (x : Fin n → ℝ) :
    (ofWithBot a b).eval x =
      Finset.univ.sup fun i ↦ ((dotProduct (a i) x : ℝ) : WithBot ℝ) + b i := by
  let S : Finset (Fin m) := @Finset.filter (Fin m) (fun i ↦ b i ≠ ⊥) (Classical.decPred _)
    Finset.univ
  let g : Fin S.card → WithBot ℝ := fun k ↦
    ((dotProduct (a (S.equivFin.symm k)) x +
      (b (S.equivFin.symm k)).unbot
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
          (S.equivFin.symm k).2).2 : ℝ) : WithBot ℝ)
  change (Finset.univ : Finset (Fin S.card)).sup g = _
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
  · let i : Fin m := S.equivFin.symm k
    have hi : b i ≠ ⊥ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (S.equivFin.symm k).2).2
    have hcoe : (((b i).unbot hi : ℝ) : WithBot ℝ) = b i := WithBot.coe_unbot (b i) hi
    calc g k = ((dotProduct (a i) x : ℝ) : WithBot ℝ) + (((b i).unbot hi : ℝ) : WithBot ℝ) := rfl
      _ = ((dotProduct (a i) x : ℝ) : WithBot ℝ) + b i := congrArg _ hcoe
      _ ≤ Finset.univ.sup fun j ↦ ((dotProduct (a j) x : ℝ) : WithBot ℝ) + b j :=
          Finset.le_sup (f := fun j ↦ ((dotProduct (a j) x : ℝ) : WithBot ℝ) + b j)
            (Finset.mem_univ i)
  · by_cases hi : b i = ⊥
    · simp [hi]
    · have hiS : i ∈ S :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i, hi⟩
      let k : Fin S.card := S.equivFin ⟨i, hiS⟩
      have hk : (S.equivFin.symm k : Fin m) = i := by simp [k]
      have hk_mem : b (S.equivFin.symm k) ≠ ⊥ :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (S.equivFin.symm k).2).2
      have hcoe : (((b i).unbot hi : ℝ) : WithBot ℝ) = b i := WithBot.coe_unbot (b i) hi
      have hcoe_k : (((b (S.equivFin.symm k)).unbot hk_mem : ℝ) : WithBot ℝ) = b i := by
        rw [WithBot.coe_unbot, hk]
      have hunbot : (b i).unbot hi = (b (S.equivFin.symm k)).unbot hk_mem :=
        WithBot.coe_inj.mp (hcoe.trans hcoe_k.symm)
      calc ((dotProduct (a i) x : ℝ) : WithBot ℝ) + b i
          = ((dotProduct (a i) x : ℝ) : WithBot ℝ) + (((b i).unbot hi : ℝ) : WithBot ℝ) :=
              congrArg _ hcoe.symm
        _ = g k := by
              change ((dotProduct (a i) x + (b i).unbot hi : ℝ) : WithBot ℝ) =
                ((dotProduct (a (S.equivFin.symm k)) x +
                  (b (S.equivFin.symm k)).unbot hk_mem : ℝ) : WithBot ℝ)
              exact congrArg WithBot.some
                (congrArg₂ (· + ·) (congrArg (fun v ↦ dotProduct (a v) x) hk.symm) hunbot)
        _ ≤ (Finset.univ : Finset (Fin S.card)).sup g :=
              Finset.le_sup (f := g) (Finset.mem_univ k)

/-- Each affine term of `p` is bounded above by `p.eval x`. -/
theorem term_le_eval {n : ℕ} (p : TropPoly n) (i : Fin p.numTerms) (x : Fin n → ℝ) :
    ((dotProduct (p.slope i) x + p.intercept i : ℝ) : WithBot ℝ) ≤ p.eval x :=
  Finset.le_sup (f := fun j ↦ ((dotProduct (p.slope j) x + p.intercept j : ℝ) : WithBot ℝ))
    (Finset.mem_univ i)

/-- Each affine term of `p` is bounded above by `p.evalReal hp x`. -/
theorem term_le_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) (i : Fin p.numTerms)
    (x : Fin n → ℝ) : dotProduct (p.slope i) x + p.intercept i ≤ p.evalReal hp x :=
  Finset.le_sup' (fun j ↦ dotProduct (p.slope j) x + p.intercept j) (Finset.mem_univ i)

/-- At every point `x ∈ ℝ^n`, some affine term of `p` attains `p.evalReal hp x`. -/
theorem exists_term_eq_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) (x : Fin n → ℝ) :
    ∃ i : Fin p.numTerms, dotProduct (p.slope i) x + p.intercept i = p.evalReal hp x := by
  have hne : (Finset.univ : Finset (Fin p.numTerms)).Nonempty := by
    have : Nonempty (Fin p.numTerms) := Fin.pos_iff_nonempty.mp hp
    exact Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' hne (fun j ↦ dotProduct (p.slope j) x + p.intercept j)
  exact ⟨i, hi.symm⟩

@[simp] theorem coe_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) (x : Fin n → ℝ) :
    ((p.evalReal hp x : ℝ) : WithBot ℝ) = p.eval x := by
  refine le_antisymm ?_
    (Finset.sup_le fun i _ ↦ WithBot.coe_le_coe.mpr (p.term_le_evalReal hp i x))
  obtain ⟨i, hi⟩ := p.exists_term_eq_evalReal hp x
  rw [← hi]
  exact p.term_le_eval i x

@[simp] theorem evalEReal_eq_coe_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms)
    (x : Fin n → ℝ) : p.evalEReal x = ((p.evalReal hp x : ℝ) : EReal) := by
  rw [evalEReal_def, ← p.coe_evalReal hp x]; rfl

@[simp] theorem eval_eq_bot_iff {n : ℕ} {p : TropPoly n} {x : Fin n → ℝ} :
    p.eval x = ⊥ ↔ p.numTerms = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    rw [← p.coe_evalReal (Nat.pos_of_ne_zero hne) x] at h
    exact WithBot.coe_ne_bot h
  · cases p with
    | mk m s c => subst h; simp [eval_def]

@[simp] theorem evalEReal_eq_bot_iff {n : ℕ} {p : TropPoly n} {x : Fin n → ℝ} :
    p.evalEReal x = ⊥ ↔ p.numTerms = 0 := by
  by_cases hp : p.numTerms = 0
  · simp [evalEReal_def, eval_eq_bot_iff.mpr hp, hp]
  · simp [p.evalEReal_eq_coe_evalReal (Nat.pos_of_ne_zero hp) x, hp]

@[simp] theorem evalEReal_ne_top {n : ℕ} (p : TropPoly n) (x : Fin n → ℝ) :
    p.evalEReal x ≠ ⊤ := by
  by_cases hp : p.numTerms = 0
  · rw [evalEReal_eq_bot_iff.mpr hp]; exact bot_ne_top
  · simp [p.evalEReal_eq_coe_evalReal (Nat.pos_of_ne_zero hp) x]

@[simp] theorem evalEReal_le_evalEReal_iff {n : ℕ} {p₁ p₂ : TropPoly n} {x : Fin n → ℝ} :
    p₁.evalEReal x ≤ p₂.evalEReal x ↔ p₁.eval x ≤ p₂.eval x := by
  rcases eq_or_ne p₁.numTerms 0 with h₁ | h₁
  · simp [eval_eq_bot_iff.mpr h₁, evalEReal_eq_bot_iff.mpr h₁]
  · have hp₁ : 0 < p₁.numTerms := Nat.pos_of_ne_zero h₁
    rcases eq_or_ne p₂.numTerms 0 with h₂ | h₂
    · rw [eval_eq_bot_iff.mpr h₂, evalEReal_eq_bot_iff.mpr h₂,
        ← p₁.coe_evalReal hp₁ x, p₁.evalEReal_eq_coe_evalReal hp₁ x]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
        fun h ↦ absurd h (not_le_of_gt (WithBot.bot_lt_coe _))⟩
    · have hp₂ : 0 < p₂.numTerms := Nat.pos_of_ne_zero h₂
      rw [← p₁.coe_evalReal hp₁ x, ← p₂.coe_evalReal hp₂ x,
        p₁.evalEReal_eq_coe_evalReal hp₁ x, p₂.evalEReal_eq_coe_evalReal hp₂ x,
        EReal.coe_le_coe_iff, WithBot.coe_le_coe]

theorem evalReal_monomial {n : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (hp : 0 < (monomial a b).numTerms) (x : Fin n → ℝ) :
    (monomial a b).evalReal hp x = dotProduct a x + b :=
  WithBot.coe_inj.mp (by simp)

theorem evalReal_const {n : ℕ} (c : ℝ) (hp : 0 < (const n c).numTerms) (x : Fin n → ℝ) :
    (const n c).evalReal hp x = c :=
  WithBot.coe_inj.mp (by simp)

theorem evalReal_zeroConst {n : ℕ} (hp : 0 < (zeroConst n).numTerms) (x : Fin n → ℝ) :
    (zeroConst n).evalReal hp x = 0 :=
  WithBot.coe_inj.mp (by simp)

/-- Real evaluation `p.evalReal hp` is continuous on `ℝ^n`. -/
theorem continuous_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) :
    Continuous (p.evalReal hp) := by
  have hne : (Finset.univ : Finset (Fin p.numTerms)).Nonempty := by
    have : Nonempty (Fin p.numTerms) := Fin.pos_iff_nonempty.mp hp
    exact Finset.univ_nonempty
  refine Continuous.finset_sup'_apply hne fun i _ ↦ ?_
  have hdot : Continuous fun x : Fin n → ℝ ↦ dotProduct (p.slope i) x := by
    simpa [dotProduct] using
      (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ k : Fin n, p.slope i k * x k)
  exact hdot.add continuous_const

/-- Real evaluation `p.evalReal hp` is convex on `Set.univ`. -/
theorem convexOn_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) :
    ConvexOn ℝ Set.univ (p.evalReal hp) := by
  have hne : (Finset.univ : Finset (Fin p.numTerms)).Nonempty := by
    have : Nonempty (Fin p.numTerms) := Fin.pos_iff_nonempty.mp hp
    exact Finset.univ_nonempty
  change ConvexOn ℝ Set.univ (fun x ↦ Finset.univ.sup' hne
    fun i ↦ dotProduct (p.slope i) x + p.intercept i)
  have hterm : ∀ i : Fin p.numTerms,
      ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ dotProduct (p.slope i) x + p.intercept i) := by
    intro i
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ dotProduct (p.slope i) x
        map_add' := fun x y ↦ dotProduct_add (p.slope i) x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul] }
    exact (φ.convexOn convex_univ).add_const (p.intercept i)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Finset.sup'_le_iff]
  intro i _
  calc dotProduct (p.slope i) (a • x + b • y) + p.intercept i
      ≤ a * (dotProduct (p.slope i) x + p.intercept i) +
          b * (dotProduct (p.slope i) y + p.intercept i) :=
        (hterm i).2 trivial trivial ha hb hab
    _ ≤ a * p.evalReal hp x + b * p.evalReal hp y :=
        add_le_add (mul_le_mul_of_nonneg_left (p.term_le_evalReal hp i x) ha)
          (mul_le_mul_of_nonneg_left (p.term_le_evalReal hp i y) hb)

private lemma untrop_finset_sum_trop {ι : Type*} (s : Finset ι) (g : ι → WithBot ℝ) :
    MaxTropical.untrop (∑ i ∈ s, MaxTropical.trop (g i)) = s.sup g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

/-- Bridge to `MaxTropical (WithBot ℝ)`: tropical evaluation equals the tropical semiring sum
of monomial products `trop b_i * trop (a_iᵀ x)`. -/
theorem trop_eval_eq_sum {n : ℕ} (p : TropPoly n) (x : Fin n → ℝ) :
    MaxTropical.trop (p.eval x) =
      ∑ i : Fin p.numTerms,
        MaxTropical.trop ((p.intercept i : ℝ) : WithBot ℝ) *
          MaxTropical.trop ((dotProduct (p.slope i) x : ℝ) : WithBot ℝ) := by
  apply MaxTropical.untrop_injective
  have hmul : ∀ i : Fin p.numTerms,
      MaxTropical.trop ((p.intercept i : ℝ) : WithBot ℝ) *
          MaxTropical.trop ((dotProduct (p.slope i) x : ℝ) : WithBot ℝ) =
        MaxTropical.trop ((dotProduct (p.slope i) x + p.intercept i : ℝ) : WithBot ℝ) := by
    intro i
    apply MaxTropical.untrop_injective
    simp [← WithBot.coe_add, add_comm]
  simp_rw [hmul]
  rw [untrop_finset_sum_trop, MaxTropical.untrop_trop, eval_def]

/-- Converts `p : TropPoly n` to a `TropicalPolynomial n` by grouping identical slopes and taking
the maximum intercept on each fiber. -/
noncomputable def toTropicalPolynomial {n : ℕ} (p : TropPoly n) : TropicalPolynomial n where
  support := @Finset.image _ _ (Classical.decEq _) p.slope Finset.univ
  coeff w :=
    let F := @Finset.filter (Fin p.numTerms) (fun i ↦ p.slope i = w) (Classical.decPred _)
      Finset.univ
    @dite ℝ F.Nonempty (Classical.propDecidable _) (fun h ↦ F.sup' h p.intercept) (fun _ ↦ 0)

@[simp] theorem mem_support_toTropicalPolynomial {n : ℕ} (p : TropPoly n) (w : Fin n → ℝ) :
    w ∈ p.toTropicalPolynomial.support ↔ ∃ i : Fin p.numTerms, p.slope i = w := by
  change w ∈ @Finset.image _ _ (Classical.decEq _) p.slope Finset.univ ↔ _
  simp [@Finset.mem_image _ _ (Classical.decEq _)]

@[simp] theorem coe_support_toTropicalPolynomial {n : ℕ} (p : TropPoly n) :
    (p.toTropicalPolynomial.support : Set (Fin n → ℝ)) = Set.range p.slope := by
  ext w; simp

/-- Converts `f : TropicalPolynomial n` to a `TropPoly n` by enumerating `f.support`. -/
noncomputable def ofTropicalPolynomial {n : ℕ} (f : TropicalPolynomial n) : TropPoly n where
  numTerms := f.support.card
  slope k := f.support.equivFin.symm k
  intercept k := f.coeff (f.support.equivFin.symm k)

@[simp] theorem numTerms_ofTropicalPolynomial {n : ℕ} (f : TropicalPolynomial n) :
    (ofTropicalPolynomial f).numTerms = f.support.card := (rfl)

/-- Evaluation of `p.toTropicalPolynomial` agrees with `p.evalReal hp` whenever `p` has at least
one finite term. -/
theorem eval_toTropicalPolynomial {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms)
    (x : Fin n → ℝ) : p.toTropicalPolynomial.eval x = p.evalReal hp x := by
  have hne_univ : (Finset.univ : Finset (Fin p.numTerms)).Nonempty := by
    have : Nonempty (Fin p.numTerms) := Fin.pos_iff_nonempty.mp hp
    exact Finset.univ_nonempty
  have hsup : p.toTropicalPolynomial.support.Nonempty :=
    ⟨p.slope ⟨0, hp⟩, (mem_support_toTropicalPolynomial p _).mpr ⟨⟨0, hp⟩, rfl⟩⟩
  rw [TropicalPolynomial.eval_eq_sup' hsup]
  refine le_antisymm (Finset.sup'_le hsup _ fun w hw ↦ ?_)
    (Finset.sup'_le hne_univ _ fun i _ ↦ ?_)
  · rcases (mem_support_toTropicalPolynomial p w).mp hw with ⟨i₀, rfl⟩
    let F := @Finset.filter (Fin p.numTerms) (fun j ↦ p.slope j = p.slope i₀)
      (Classical.decPred _) Finset.univ
    have hF : F.Nonempty := ⟨i₀,
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
    have hcoeff : p.toTropicalPolynomial.coeff (p.slope i₀) = F.sup' hF p.intercept := by
      change @dite ℝ F.Nonempty (Classical.propDecidable _)
        (fun h ↦ F.sup' h p.intercept) (fun _ ↦ 0) = _
      split_ifs; rfl
    obtain ⟨j, hjF, hjmax⟩ := Finset.exists_mem_eq_sup' hF p.intercept
    have hjslope : p.slope j = p.slope i₀ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hjF).2
    rw [hcoeff, hjmax, ← hjslope, dotProduct_comm x (p.slope j), add_comm]
    exact p.term_le_evalReal hp j x
  · let F := @Finset.filter (Fin p.numTerms) (fun j ↦ p.slope j = p.slope i)
      (Classical.decPred _) Finset.univ
    have hiF : i ∈ F :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i, rfl⟩
    have hF : F.Nonempty := ⟨i, hiF⟩
    have hcoeff : p.toTropicalPolynomial.coeff (p.slope i) = F.sup' hF p.intercept := by
      change @dite ℝ F.Nonempty (Classical.propDecidable _)
        (fun h ↦ F.sup' h p.intercept) (fun _ ↦ 0) = _
      split_ifs; rfl
    have hle : p.intercept i ≤ p.toTropicalPolynomial.coeff (p.slope i) := by
      rw [hcoeff]; exact Finset.le_sup' p.intercept hiF
    have hw : p.slope i ∈ p.toTropicalPolynomial.support :=
      (mem_support_toTropicalPolynomial p _).mpr ⟨i, rfl⟩
    calc dotProduct (p.slope i) x + p.intercept i
        = p.intercept i + dotProduct x (p.slope i) := by rw [dotProduct_comm, add_comm]
      _ ≤ p.toTropicalPolynomial.coeff (p.slope i) + dotProduct x (p.slope i) :=
          add_le_add hle le_rfl
      _ ≤ _ := Finset.le_sup' (fun w ↦ p.toTropicalPolynomial.coeff w + dotProduct x w) hw

/-- Evaluation of `TropPoly.ofTropicalPolynomial f` agrees with `↑(f.eval x)` whenever
`f.support.Nonempty`. -/
theorem eval_ofTropicalPolynomial {n : ℕ} {f : TropicalPolynomial n} (hf : f.support.Nonempty)
    (x : Fin n → ℝ) : (ofTropicalPolynomial f).eval x = ((f.eval x : ℝ) : WithBot ℝ) := by
  rw [TropicalPolynomial.eval_eq_sup' hf, eval_def]
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) ?_
  · change ((dotProduct (f.support.equivFin.symm k : Fin n → ℝ) x +
      f.coeff (f.support.equivFin.symm k) : ℝ) : WithBot ℝ) ≤ _
    rw [WithBot.coe_le_coe, dotProduct_comm, add_comm]
    exact Finset.le_sup' (fun w ↦ f.coeff w + dotProduct x w) (f.support.equivFin.symm k).2
  · obtain ⟨w, hw, hmax⟩ :=
      Finset.exists_mem_eq_sup' hf (fun w ↦ f.coeff w + dotProduct x w)
    rw [hmax]
    let k : Fin f.support.card := f.support.equivFin ⟨w, hw⟩
    have hk : (f.support.equivFin.symm k : Fin n → ℝ) = w := by simp [k]
    let term : Fin f.support.card → WithBot ℝ := fun j ↦
      ((dotProduct (f.support.equivFin.symm j : Fin n → ℝ) x +
        f.coeff (f.support.equivFin.symm j) : ℝ) : WithBot ℝ)
    calc ((f.coeff w + dotProduct x w : ℝ) : WithBot ℝ)
        = term k := by simp only [term, hk, dotProduct_comm, add_comm]
      _ ≤ (Finset.univ : Finset (Fin f.support.card)).sup term :=
          Finset.le_sup (f := term) (Finset.mem_univ k)

/-! ### 2. Pointwise Maximum `sup`, Sum `add`, Sub-Terms, and Finite Operations -/

/-- Pointwise maximum `p₁ ∨ p₂` of two tropical polynomials, concatenating their affine terms. -/
@[expose] def sup {n : ℕ} (p₁ p₂ : TropPoly n) : TropPoly n where
  numTerms := p₁.numTerms + p₂.numTerms
  slope := Fin.addCases (motive := fun _ ↦ Fin n → ℝ) p₁.slope p₂.slope
  intercept := Fin.addCases (motive := fun _ ↦ ℝ) p₁.intercept p₂.intercept

theorem sup_def {n : ℕ} (p₁ p₂ : TropPoly n) :
    p₁.sup p₂ = ⟨p₁.numTerms + p₂.numTerms,
      Fin.addCases (motive := fun _ ↦ Fin n → ℝ) p₁.slope p₂.slope,
      Fin.addCases (motive := fun _ ↦ ℝ) p₁.intercept p₂.intercept⟩ := (rfl)

@[simp] theorem sup_numTerms {n : ℕ} (p₁ p₂ : TropPoly n) :
    (p₁.sup p₂).numTerms = p₁.numTerms + p₂.numTerms := (rfl)

@[simp] theorem sup_slope_castAdd {n : ℕ} (p₁ p₂ : TropPoly n) (i : Fin p₁.numTerms) :
    (p₁.sup p₂).slope (Fin.castAdd p₂.numTerms i) = p₁.slope i := by
  dsimp only [sup]
  exact Fin.addCases_left i

@[simp] theorem sup_slope_natAdd {n : ℕ} (p₁ p₂ : TropPoly n) (j : Fin p₂.numTerms) :
    (p₁.sup p₂).slope (Fin.natAdd p₁.numTerms j) = p₂.slope j := by
  dsimp only [sup]
  exact Fin.addCases_right j

@[simp] theorem sup_intercept_castAdd {n : ℕ} (p₁ p₂ : TropPoly n) (i : Fin p₁.numTerms) :
    (p₁.sup p₂).intercept (Fin.castAdd p₂.numTerms i) = p₁.intercept i := by
  dsimp only [sup]
  exact Fin.addCases_left i

@[simp] theorem sup_intercept_natAdd {n : ℕ} (p₁ p₂ : TropPoly n) (j : Fin p₂.numTerms) :
    (p₁.sup p₂).intercept (Fin.natAdd p₁.numTerms j) = p₂.intercept j := by
  dsimp only [sup]
  exact Fin.addCases_right j

/-- Pointwise sum `p₁ + p₂` (tropical product) of two tropical polynomials, combining all pairs
of affine terms via `finProdFinEquiv`. -/
@[expose] def add {n : ℕ} (p₁ p₂ : TropPoly n) : TropPoly n where
  numTerms := p₁.numTerms * p₂.numTerms
  slope k := p₁.slope (finProdFinEquiv.symm k).1 + p₂.slope (finProdFinEquiv.symm k).2
  intercept k := p₁.intercept (finProdFinEquiv.symm k).1 + p₂.intercept (finProdFinEquiv.symm k).2

theorem add_def {n : ℕ} (p₁ p₂ : TropPoly n) :
    p₁.add p₂ = ⟨p₁.numTerms * p₂.numTerms,
      fun k ↦ p₁.slope (finProdFinEquiv.symm k).1 + p₂.slope (finProdFinEquiv.symm k).2,
      fun k ↦ p₁.intercept (finProdFinEquiv.symm k).1 +
        p₂.intercept (finProdFinEquiv.symm k).2⟩ := (rfl)

@[simp] theorem add_numTerms {n : ℕ} (p₁ p₂ : TropPoly n) :
    (p₁.add p₂).numTerms = p₁.numTerms * p₂.numTerms := (rfl)

@[simp] theorem add_slope {n : ℕ} (p₁ p₂ : TropPoly n) (k : Fin (p₁.add p₂).numTerms) :
    (p₁.add p₂).slope k =
      p₁.slope (finProdFinEquiv.symm k).1 + p₂.slope (finProdFinEquiv.symm k).2 := (rfl)

@[simp] theorem add_intercept {n : ℕ} (p₁ p₂ : TropPoly n) (k : Fin (p₁.add p₂).numTerms) :
    (p₁.add p₂).intercept k =
      p₁.intercept (finProdFinEquiv.symm k).1 + p₂.intercept (finProdFinEquiv.symm k).2 := (rfl)

/-- Extracts a tropical polynomial formed by reindexing a subset/tuple of terms of `p`. -/
@[expose] def subTerms {n m : ℕ} (p : TropPoly n) (idx : Fin m → Fin p.numTerms) : TropPoly n :=
  ⟨m, fun k ↦ p.slope (idx k), fun k ↦ p.intercept (idx k)⟩

theorem subTerms_def {n m : ℕ} (p : TropPoly n) (idx : Fin m → Fin p.numTerms) :
    p.subTerms idx = ⟨m, fun k ↦ p.slope (idx k), fun k ↦ p.intercept (idx k)⟩ := (rfl)

@[simp] theorem subTerms_numTerms {n m : ℕ} (p : TropPoly n) (idx : Fin m → Fin p.numTerms) :
    (p.subTerms idx).numTerms = m := (rfl)

@[simp] theorem subTerms_slope {n m : ℕ} (p : TropPoly n) (idx : Fin m → Fin p.numTerms)
    (k : Fin m) : (p.subTerms idx).slope k = p.slope (idx k) := (rfl)

@[simp] theorem subTerms_intercept {n m : ℕ} (p : TropPoly n) (idx : Fin m → Fin p.numTerms)
    (k : Fin m) : (p.subTerms idx).intercept k = p.intercept (idx k) := (rfl)

/-- Every `subTerms` polynomial of `p` is bounded above by `p`. -/
theorem eval_subTerms_le {n m : ℕ} (p : TropPoly n) (idx : Fin m → Fin p.numTerms)
    (x : Fin n → ℝ) : (p.subTerms idx).eval x ≤ p.eval x :=
  Finset.sup_le fun k _ ↦ p.term_le_eval (idx k) x

@[simp] theorem eval_sup {n : ℕ} (p₁ p₂ : TropPoly n) (x : Fin n → ℝ) :
    (p₁.sup p₂).eval x = p₁.eval x ⊔ p₂.eval x := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [eval_def]
    refine Finset.sup_le fun k _ ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [sup_slope_castAdd, sup_intercept_castAdd]
      exact le_sup_of_le_left (p₁.term_le_eval i x)
    · simp only [sup_slope_natAdd, sup_intercept_natAdd]
      exact le_sup_of_le_right (p₂.term_le_eval j x)
  · rw [eval_def]
    refine Finset.sup_le fun i _ ↦ ?_
    have h := (p₁.sup p₂).term_le_eval (Fin.castAdd p₂.numTerms i) x
    rwa [sup_slope_castAdd, sup_intercept_castAdd] at h
  · rw [eval_def]
    refine Finset.sup_le fun j _ ↦ ?_
    have h := (p₁.sup p₂).term_le_eval (Fin.natAdd p₁.numTerms j) x
    rwa [sup_slope_natAdd, sup_intercept_natAdd] at h

@[simp] theorem eval_add {n : ℕ} (p₁ p₂ : TropPoly n) (x : Fin n → ℝ) :
    (p₁.add p₂).eval x = p₁.eval x + p₂.eval x := by
  rcases eq_or_ne p₁.numTerms 0 with h₁ | h₁
  · have hmul : (p₁.add p₂).numTerms = 0 := by simp [h₁]
    rw [eval_eq_bot_iff.mpr hmul, eval_eq_bot_iff.mpr h₁, WithBot.bot_add]
  · rcases eq_or_ne p₂.numTerms 0 with h₂ | h₂
    · have hmul : (p₁.add p₂).numTerms = 0 := by simp [h₂]
      rw [eval_eq_bot_iff.mpr hmul, eval_eq_bot_iff.mpr h₂, WithBot.add_bot]
    · have hp₁ : 0 < p₁.numTerms := Nat.pos_of_ne_zero h₁
      have hp₂ : 0 < p₂.numTerms := Nat.pos_of_ne_zero h₂
      refine le_antisymm ?_ ?_
      · rw [eval_def]
        refine Finset.sup_le fun k _ ↦ ?_
        let i := (finProdFinEquiv.symm k).1
        let j := (finProdFinEquiv.symm k).2
        have hcalc : dotProduct ((p₁.add p₂).slope k) x + (p₁.add p₂).intercept k =
            (dotProduct (p₁.slope i) x + p₁.intercept i) +
              (dotProduct (p₂.slope j) x + p₂.intercept j) := by
          simp only [add_slope, add_intercept, add_dotProduct]; ring
        rw [hcalc, WithBot.coe_add]
        exact add_le_add (p₁.term_le_eval i x) (p₂.term_le_eval j x)
      · obtain ⟨i, hi⟩ := p₁.exists_term_eq_evalReal hp₁ x
        obtain ⟨j, hj⟩ := p₂.exists_term_eq_evalReal hp₂ x
        rw [← p₁.coe_evalReal hp₁ x, ← p₂.coe_evalReal hp₂ x, ← hi, ← hj, ← WithBot.coe_add]
        let k : Fin (p₁.add p₂).numTerms := finProdFinEquiv (i, j)
        have hk : finProdFinEquiv.symm k = (i, j) := finProdFinEquiv.symm_apply_apply (i, j)
        have hterm := (p₁.add p₂).term_le_eval k x
        have hcalc : dotProduct ((p₁.add p₂).slope k) x + (p₁.add p₂).intercept k =
            (dotProduct (p₁.slope i) x + p₁.intercept i) +
              (dotProduct (p₂.slope j) x + p₂.intercept j) := by
          simp only [add_slope, add_intercept, hk, add_dotProduct]; ring
        rwa [← hcalc]

theorem evalReal_sup {n : ℕ} (p₁ p₂ : TropPoly n) (hp₁ : 0 < p₁.numTerms)
    (hp₂ : 0 < p₂.numTerms) (hsup : 0 < (p₁.sup p₂).numTerms) (x : Fin n → ℝ) :
    (p₁.sup p₂).evalReal hsup x = max (p₁.evalReal hp₁ x) (p₂.evalReal hp₂ x) := by
  apply WithBot.coe_inj.mp
  rw [coe_evalReal, eval_sup, ← p₁.coe_evalReal hp₁ x, ← p₂.coe_evalReal hp₂ x, WithBot.coe_max]

theorem evalReal_add {n : ℕ} (p₁ p₂ : TropPoly n) (hp₁ : 0 < p₁.numTerms)
    (hp₂ : 0 < p₂.numTerms) (hadd : 0 < (p₁.add p₂).numTerms) (x : Fin n → ℝ) :
    (p₁.add p₂).evalReal hadd x = p₁.evalReal hp₁ x + p₂.evalReal hp₂ x := by
  apply WithBot.coe_inj.mp
  rw [coe_evalReal, eval_add, ← p₁.coe_evalReal hp₁ x, ← p₂.coe_evalReal hp₂ x, WithBot.coe_add]

private def finSupAux {n : ℕ} : ∀ {m : ℕ}, (Fin m → TropPoly n) → TropPoly n
  | 0, _ => bot n
  | _ + 1, g => (g 0).sup (finSupAux fun k ↦ g k.succ)

private def finSumAux {n : ℕ} : ∀ {m : ℕ}, (Fin m → TropPoly n) → TropPoly n
  | 0, _ => zeroConst n
  | _ + 1, g => (g 0).add (finSumAux fun k ↦ g k.succ)

private lemma eval_finSupAux {n : ℕ} :
    ∀ {m : ℕ} (g : Fin m → TropPoly n) (x : Fin n → ℝ),
      (finSupAux g).eval x = Finset.univ.sup fun k ↦ (g k).eval x
  | 0, _, x => by simp [finSupAux]
  | m + 1, g, x => by
    rw [finSupAux, eval_sup, eval_finSupAux]
    refine le_antisymm (sup_le ?_ (Finset.sup_le fun k _ ↦ ?_)) (Finset.sup_le fun k _ ↦ ?_)
    · exact Finset.le_sup (f := fun j ↦ (g j).eval x) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun j ↦ (g j).eval x) (Finset.mem_univ k.succ)
    · refine Fin.cases le_sup_left (fun j ↦ ?_) k
      exact le_sup_of_le_right
        (Finset.le_sup (f := fun i ↦ (g i.succ).eval x) (Finset.mem_univ j))

private lemma eval_finSumAux {n : ℕ} :
    ∀ {m : ℕ} (g : Fin m → TropPoly n) (x : Fin n → ℝ),
      (finSumAux g).eval x = ∑ k : Fin m, (g k).eval x
  | 0, _, x => by simp [finSumAux]
  | m + 1, g, x => by rw [finSumAux, eval_add, eval_finSumAux, Fin.sum_univ_succ]

/-- Finite pointwise maximum `⋁_{i ∈ s} f i` of a family of tropical polynomials. -/
noncomputable def finsetSup {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n) :
    TropPoly n :=
  finSupAux fun k : Fin s.card ↦ f (s.equivFin.symm k)

/-- Finite pointwise sum `∑_{i ∈ s} f i` (tropical product) of a family of tropical polynomials,
with empty sum `TropPoly.zeroConst n`. -/
noncomputable def finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n) :
    TropPoly n :=
  finSumAux fun k : Fin s.card ↦ f (s.equivFin.symm k)

@[simp] theorem eval_finsetSup {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n)
    (x : Fin n → ℝ) : (finsetSup s f).eval x = s.sup fun i ↦ (f i).eval x := by
  rw [finsetSup, eval_finSupAux]
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
  · exact Finset.le_sup (f := fun j ↦ (f j).eval x) (s.equivFin.symm k).2
  · let k := s.equivFin ⟨i, hi⟩
    have hk : (s.equivFin.symm k : ι) = i := by simp [k]
    rw [← hk]
    exact Finset.le_sup (f := fun j ↦ (f (s.equivFin.symm j)).eval x) (Finset.mem_univ k)

@[simp] theorem eval_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n)
    (x : Fin n → ℝ) : (finsetSum s f).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  rw [finsetSum, eval_finSumAux, ← Finset.sum_attach s fun i ↦ (f i).eval x]
  exact Fintype.sum_equiv s.equivFin.symm _ _ fun _ ↦ rfl

theorem eval_finsetSum_empty {n : ℕ} {ι : Type*} (f : ι → TropPoly n) (x : Fin n → ℝ) :
    (finsetSum (∅ : Finset ι) f).eval x = ((0 : ℝ) : WithBot ℝ) := by simp

/-! ### 3. Newton Polytope, Extended Newton Polytope, `enf`, and Order Equivalence -/

/-- The Newton polytope `conv {a_1, ..., a_m} ⊆ ℝ^n` of a tropical polynomial `p`. -/
def newtonPolytope {n : ℕ} (p : TropPoly n) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range p.slope)

theorem newtonPolytope_def {n : ℕ} (p : TropPoly n) :
    p.newtonPolytope = convexHull ℝ (Set.range p.slope) := (rfl)

/-- The extended Newton polytope `conv {(a_1, b_1), ..., (a_m, b_m)} ⊆ ℝ^n × ℝ` of `p`. -/
def extNewtonPolytope {n : ℕ} (p : TropPoly n) : Set ((Fin n → ℝ) × ℝ) :=
  convexHull ℝ (Set.range fun i ↦ (p.slope i, p.intercept i))

theorem extNewtonPolytope_def {n : ℕ} (p : TropPoly n) :
    p.extNewtonPolytope = convexHull ℝ (Set.range fun i ↦ (p.slope i, p.intercept i)) := (rfl)

/-- The Extended Newton Function `ENF_p(a) = sup {b ∈ ℝ : (a, b) ∈ ENewt(p)}` in `EReal`
(with `sup ∅ = ⊥`). -/
noncomputable def enf {n : ℕ} (p : TropPoly n) (a : Fin n → ℝ) : EReal :=
  sSup ((fun b : ℝ ↦ (b : EReal)) '' {b : ℝ | (a, b) ∈ p.extNewtonPolytope})

theorem enf_def {n : ℕ} (p : TropPoly n) (a : Fin n → ℝ) :
    p.enf a = sSup ((fun b : ℝ ↦ (b : EReal)) '' {b : ℝ | (a, b) ∈ p.extNewtonPolytope}) := (rfl)

theorem newtonPolytope_toTropicalPolynomial {n : ℕ} (p : TropPoly n) :
    p.toTropicalPolynomial.newtonPolytope = p.newtonPolytope := by
  rw [TropicalPolynomial.newtonPolytope_eq, coe_support_toTropicalPolynomial, newtonPolytope_def]

@[simp] theorem newtonPolytope_ofTropicalPolynomial {n : ℕ} (f : TropicalPolynomial n) :
    (ofTropicalPolynomial f).newtonPolytope = f.newtonPolytope := by
  rw [TropicalPolynomial.newtonPolytope_eq, newtonPolytope_def]
  congr 1; ext w
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (f.support.equivFin.symm k).2,
    fun hw ↦ ⟨f.support.equivFin ⟨w, hw⟩, by simp [ofTropicalPolynomial]⟩⟩

theorem slope_mem_newtonPolytope {n : ℕ} (p : TropPoly n) (i : Fin p.numTerms) :
    p.slope i ∈ p.newtonPolytope := subset_convexHull ℝ _ ⟨i, rfl⟩

theorem term_mem_extNewtonPolytope {n : ℕ} (p : TropPoly n) (i : Fin p.numTerms) :
    (p.slope i, p.intercept i) ∈ p.extNewtonPolytope := subset_convexHull ℝ _ ⟨i, rfl⟩

/-- `p.newtonPolytope` is a convex polytope in `ℝ^n`. -/
theorem isPolytope_newtonPolytope {n : ℕ} (p : TropPoly n) :
    Convex.IsPolytope p.newtonPolytope := by
  classical
  rw [Convex.isPolytope_iff]
  exact ⟨Finset.univ.image p.slope, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, newtonPolytope_def]⟩

theorem convex_newtonPolytope {n : ℕ} (p : TropPoly n) : Convex ℝ p.newtonPolytope :=
  convex_convexHull ℝ _

theorem isCompact_newtonPolytope {n : ℕ} (p : TropPoly n) : IsCompact p.newtonPolytope :=
  p.isPolytope_newtonPolytope.isCompact

@[simp] theorem newtonPolytope_nonempty_iff {n : ℕ} {p : TropPoly n} :
    p.newtonPolytope.Nonempty ↔ 0 < p.numTerms := by
  rw [newtonPolytope_def, convexHull_nonempty_iff, Set.range_nonempty_iff_nonempty,
    Fin.pos_iff_nonempty]

theorem convex_extNewtonPolytope {n : ℕ} (p : TropPoly n) : Convex ℝ p.extNewtonPolytope :=
  convex_convexHull ℝ _

theorem isCompact_extNewtonPolytope {n : ℕ} (p : TropPoly n) : IsCompact p.extNewtonPolytope := by
  rw [extNewtonPolytope_def]
  exact (Set.finite_range fun i ↦ (p.slope i, p.intercept i)).isCompact_convexHull (𝕜 := ℝ)

@[simp] theorem newtonPolytope_bot (n : ℕ) : (bot n).newtonPolytope = ∅ := by
  simp [newtonPolytope_def, bot_def]

@[simp] theorem extNewtonPolytope_bot (n : ℕ) : (bot n).extNewtonPolytope = ∅ := by
  simp [extNewtonPolytope_def, bot_def]

@[simp] theorem newtonPolytope_monomial {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (monomial a b).newtonPolytope = {a} := by
  have hr : Set.range (monomial a b).slope = {a} := by
    ext u
    simp only [Set.mem_range, monomial_slope, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hu⟩ ↦ hu.symm, fun hu ↦ ⟨⟨0, by simp⟩, hu.symm⟩⟩
  rw [newtonPolytope_def, hr, convexHull_singleton]

/-- Newton polytope of `p₁.sup p₂` is the convex hull of `p₁.newtonPolytope ∪ p₂.newtonPolytope`.
-/
theorem newtonPolytope_sup {n : ℕ} (p₁ p₂ : TropPoly n) :
    (p₁.sup p₂).newtonPolytope = convexHull ℝ (p₁.newtonPolytope ∪ p₂.newtonPolytope) := by
  have hr : Set.range (p₁.sup p₂).slope = Set.range p₁.slope ∪ Set.range p₂.slope := by
    ext u; simp only [Set.mem_range, Set.mem_union]; constructor
    · rintro ⟨k, rfl⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · exact Or.inl ⟨i, by simp⟩
      · exact Or.inr ⟨j, by simp⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd p₂.numTerms i, by simp⟩
      · exact ⟨Fin.natAdd p₁.numTerms j, by simp⟩
  rw [newtonPolytope_def, newtonPolytope_def, newtonPolytope_def, hr,
    convexHull_convexHull_union_left, convexHull_convexHull_union_right]

/-- Newton polytope of `p₁.add p₂` is the Minkowski sum `p₁.newtonPolytope + p₂.newtonPolytope`.
-/
theorem newtonPolytope_add {n : ℕ} (p₁ p₂ : TropPoly n) :
    (p₁.add p₂).newtonPolytope = p₁.newtonPolytope + p₂.newtonPolytope := by
  have hr : Set.range (p₁.add p₂).slope = Set.range p₁.slope + Set.range p₂.slope := by
    ext u; simp only [Set.mem_range, Set.mem_add, add_slope]; constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨(finProdFinEquiv.symm k).1, rfl⟩, _, ⟨(finProdFinEquiv.symm k).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨finProdFinEquiv (i, j), by simp⟩
  rw [newtonPolytope_def, newtonPolytope_def, newtonPolytope_def, hr, convexHull_add]

/-- Extended Newton polytope of `p₁.sup p₂` is the convex hull of the union. -/
theorem extNewtonPolytope_sup {n : ℕ} (p₁ p₂ : TropPoly n) :
    (p₁.sup p₂).extNewtonPolytope =
      convexHull ℝ (p₁.extNewtonPolytope ∪ p₂.extNewtonPolytope) := by
  have hr : (Set.range fun k ↦ ((p₁.sup p₂).slope k, (p₁.sup p₂).intercept k)) =
      (Set.range fun i ↦ (p₁.slope i, p₁.intercept i)) ∪
        (Set.range fun j ↦ (p₂.slope j, p₂.intercept j)) := by
    ext q; simp only [Set.mem_range, Set.mem_union]; constructor
    · rintro ⟨k, rfl⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · exact Or.inl ⟨i, by simp⟩
      · exact Or.inr ⟨j, by simp⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd p₂.numTerms i, by simp⟩
      · exact ⟨Fin.natAdd p₁.numTerms j, by simp⟩
  rw [extNewtonPolytope_def, extNewtonPolytope_def, extNewtonPolytope_def, hr,
    convexHull_convexHull_union_left, convexHull_convexHull_union_right]

/-- Extended Newton polytope of `p₁.add p₂` is the Minkowski sum of extended Newton polytopes. -/
theorem extNewtonPolytope_add {n : ℕ} (p₁ p₂ : TropPoly n) :
    (p₁.add p₂).extNewtonPolytope = p₁.extNewtonPolytope + p₂.extNewtonPolytope := by
  have hr : (Set.range fun k ↦ ((p₁.add p₂).slope k, (p₁.add p₂).intercept k)) =
      (Set.range fun i ↦ (p₁.slope i, p₁.intercept i)) +
        (Set.range fun j ↦ (p₂.slope j, p₂.intercept j)) := by
    ext q; simp only [Set.mem_range, Set.mem_add, add_slope, add_intercept]; constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨(finProdFinEquiv.symm k).1, rfl⟩, _, ⟨(finProdFinEquiv.symm k).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨finProdFinEquiv (i, j), by simp⟩
  rw [extNewtonPolytope_def, extNewtonPolytope_def, extNewtonPolytope_def, hr, convexHull_add]

@[simp] theorem extNewtonPolytope_monomial {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (monomial a b).extNewtonPolytope = {(a, b)} := by
  have hr : (Set.range fun i ↦ ((monomial a b).slope i, (monomial a b).intercept i)) =
      {(a, b)} := by
    ext q
    simp only [Set.mem_range, monomial_slope, monomial_intercept, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hq⟩ ↦ hq.symm, fun hq ↦ ⟨⟨0, by simp⟩, hq.symm⟩⟩
  rw [extNewtonPolytope_def, hr, convexHull_singleton]

private lemma newtonPolytope_finSumAux {n : ℕ} :
    ∀ {m : ℕ} (g : Fin m → TropPoly n),
      (finSumAux g).newtonPolytope = ∑ k : Fin m, (g k).newtonPolytope
  | 0, _ => by
    simp [finSumAux, zeroConst_def, const_def]; rfl
  | _ + 1, g => by
    rw [finSumAux, newtonPolytope_add, newtonPolytope_finSumAux, Fin.sum_univ_succ]

private lemma extNewtonPolytope_finSumAux {n : ℕ} :
    ∀ {m : ℕ} (g : Fin m → TropPoly n),
      (finSumAux g).extNewtonPolytope = ∑ k : Fin m, (g k).extNewtonPolytope
  | 0, _ => by
    simp [finSumAux, zeroConst_def, const_def]; rfl
  | _ + 1, g => by
    rw [finSumAux, extNewtonPolytope_add, extNewtonPolytope_finSumAux, Fin.sum_univ_succ]

/-- Newton polytope of `TropPoly.finsetSum s f` equals the Minkowski sum of
`(f i).newtonPolytope`. -/
theorem newtonPolytope_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n) :
    (finsetSum s f).newtonPolytope = ∑ i ∈ s, (f i).newtonPolytope := by
  classical
  rw [finsetSum, newtonPolytope_finSumAux, ← Finset.sum_attach s fun i ↦ (f i).newtonPolytope]
  exact Fintype.sum_equiv s.equivFin.symm _ _ fun _ ↦ rfl

/-- Extended Newton polytope of `TropPoly.finsetSum s f` equals the Minkowski sum of
`(f i).extNewtonPolytope`. -/
theorem extNewtonPolytope_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n) :
    (finsetSum s f).extNewtonPolytope = ∑ i ∈ s, (f i).extNewtonPolytope := by
  classical
  rw [finsetSum, extNewtonPolytope_finSumAux,
    ← Finset.sum_attach s fun i ↦ (f i).extNewtonPolytope]
  exact Fintype.sum_equiv s.equivFin.symm _ _ fun _ ↦ rfl

private lemma fin_union_iUnion_succ {α : Type*} {m : ℕ} (S : Fin (m + 1) → Set α) :
    S 0 ∪ (⋃ k : Fin m, S k.succ) = ⋃ k : Fin (m + 1), S k := by
  ext x; simp only [Set.mem_union, Set.mem_iUnion]
  exact ⟨by rintro (hx | ⟨k, hx⟩); exacts [⟨0, hx⟩, ⟨k.succ, hx⟩],
    fun ⟨k, hx⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) k hx⟩

private lemma newtonPolytope_finSupAux {n : ℕ} :
    ∀ {m : ℕ} (g : Fin m → TropPoly n),
      (finSupAux g).newtonPolytope = convexHull ℝ (⋃ k : Fin m, (g k).newtonPolytope)
  | 0, _ => by simp [finSupAux]
  | _ + 1, g => by
    rw [finSupAux, newtonPolytope_sup, newtonPolytope_finSupAux,
      convexHull_convexHull_union_right, fin_union_iUnion_succ (fun k ↦ (g k).newtonPolytope)]

private lemma extNewtonPolytope_finSupAux {n : ℕ} :
    ∀ {m : ℕ} (g : Fin m → TropPoly n),
      (finSupAux g).extNewtonPolytope = convexHull ℝ (⋃ k : Fin m, (g k).extNewtonPolytope)
  | 0, _ => by simp [finSupAux]
  | _ + 1, g => by
    rw [finSupAux, extNewtonPolytope_sup, extNewtonPolytope_finSupAux,
      convexHull_convexHull_union_right, fin_union_iUnion_succ (fun k ↦ (g k).extNewtonPolytope)]

/-- Newton polytope of `TropPoly.finsetSup s f` equals the convex hull of
`⋃ i ∈ s, (f i).newtonPolytope`. -/
theorem newtonPolytope_finsetSup {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n) :
    (finsetSup s f).newtonPolytope = convexHull ℝ (⋃ i ∈ s, (f i).newtonPolytope) := by
  rw [finsetSup, newtonPolytope_finSupAux]
  congr 1
  ext u
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨s.equivFin.symm k, (s.equivFin.symm k).2, hk⟩,
    fun ⟨i, hi, hu⟩ ↦ ⟨s.equivFin ⟨i, hi⟩, by simpa using hu⟩⟩

/-- Extended Newton polytope of `TropPoly.finsetSup s f` equals the convex hull of
`⋃ i ∈ s, (f i).extNewtonPolytope`. -/
theorem extNewtonPolytope_finsetSup {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n) :
    (finsetSup s f).extNewtonPolytope = convexHull ℝ (⋃ i ∈ s, (f i).extNewtonPolytope) := by
  rw [finsetSup, extNewtonPolytope_finSupAux]
  congr 1
  ext q
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨s.equivFin.symm k, (s.equivFin.symm k).2, hk⟩,
    fun ⟨i, hi, hq⟩ ↦ ⟨s.equivFin ⟨i, hi⟩, by simpa using hq⟩⟩

theorem fst_image_extNewtonPolytope {n : ℕ} (p : TropPoly n) :
    Prod.fst '' p.extNewtonPolytope = p.newtonPolytope := by
  change (LinearMap.fst ℝ (Fin n → ℝ) ℝ) '' p.extNewtonPolytope = p.newtonPolytope
  rw [extNewtonPolytope_def, newtonPolytope_def, LinearMap.image_convexHull]
  congr 1; ext a; simp

theorem mem_newtonPolytope_iff_exists_extNewtonPolytope {n : ℕ} {p : TropPoly n}
    {a : Fin n → ℝ} : a ∈ p.newtonPolytope ↔ ∃ b : ℝ, (a, b) ∈ p.extNewtonPolytope := by
  rw [← p.fst_image_extNewtonPolytope]; simp [Prod.exists]

theorem coe_le_enf_of_mem_extNewtonPolytope {n : ℕ} {p : TropPoly n} {a : Fin n → ℝ} {b : ℝ}
    (h : (a, b) ∈ p.extNewtonPolytope) : (b : EReal) ≤ p.enf a :=
  le_sSup ⟨b, h, rfl⟩

/-- Every point `(a, b) ∈ p.extNewtonPolytope` induces an affine minorant `aᵀ x + b ≤ p.eval x`.
-/
theorem affine_le_eval_of_mem_extNewtonPolytope {n : ℕ} {p : TropPoly n} {a : Fin n → ℝ} {b : ℝ}
    (hab : (a, b) ∈ p.extNewtonPolytope) (x : Fin n → ℝ) :
    ((dotProduct a x + b : ℝ) : WithBot ℝ) ≤ p.eval x := by
  have hp : 0 < p.numTerms := newtonPolytope_nonempty_iff.mp
    ⟨a, mem_newtonPolytope_iff_exists_extNewtonPolytope.mpr ⟨b, hab⟩⟩
  rw [← p.coe_evalReal hp x, WithBot.coe_le_coe]
  let φ : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ dotProduct q.1 x + q.2
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
      map_smul' := fun c q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, RingHom.id_apply]
        ring }
  have hconv : Convex ℝ {q : (Fin n → ℝ) × ℝ | φ q ≤ p.evalReal hp x} :=
    convex_halfSpace_le φ.isLinear (p.evalReal hp x)
  have hsub : (Set.range fun i ↦ (p.slope i, p.intercept i)) ⊆
      {q : (Fin n → ℝ) × ℝ | φ q ≤ p.evalReal hp x} := by
    rintro _ ⟨i, rfl⟩; exact p.term_le_evalReal hp i x
  exact convexHull_min hsub hconv hab

@[simp] theorem enf_eq_bot_iff {n : ℕ} {p : TropPoly n} {a : Fin n → ℝ} :
    p.enf a = ⊥ ↔ a ∉ p.newtonPolytope := by
  rw [enf_def, sSup_eq_bot, mem_newtonPolytope_iff_exists_extNewtonPolytope]; simp

@[simp] theorem enf_bot {n : ℕ} (a : Fin n → ℝ) : (bot n).enf a = ⊥ := by simp

/-- For every `a ∈ p.newtonPolytope`, the vertical fiber `{b | (a, b) ∈ p.extNewtonPolytope}`
attains its maximum `b`, so `(a, b) ∈ p.extNewtonPolytope` and `p.enf a = (b : EReal)`. -/
theorem exists_mem_extNewtonPolytope_of_mem_newtonPolytope {n : ℕ} {p : TropPoly n}
    {a : Fin n → ℝ} (ha : a ∈ p.newtonPolytope) :
    ∃ b : ℝ, (a, b) ∈ p.extNewtonPolytope ∧ p.enf a = (b : EReal) := by
  let S : Set ℝ := {b : ℝ | (a, b) ∈ p.extNewtonPolytope}
  have hSeq : S = Prod.snd '' (p.extNewtonPolytope ∩ Prod.fst ⁻¹' {a}) := by ext b; simp [S]
  have hScomp : IsCompact S := by
    rw [hSeq]
    exact (p.isCompact_extNewtonPolytope.inter_right
      (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  obtain ⟨b₀, hb₀S, hb₀max⟩ :=
    hScomp.exists_isMaxOn (mem_newtonPolytope_iff_exists_extNewtonPolytope.mp ha) continuousOn_id
  refine ⟨b₀, hb₀S, le_antisymm ?_ (coe_le_enf_of_mem_extNewtonPolytope hb₀S)⟩
  rw [enf_def]
  refine sSup_le ?_
  rintro _ ⟨b, hbS, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hb₀max hbS)

@[simp] theorem enf_ne_top {n : ℕ} (p : TropPoly n) (a : Fin n → ℝ) : p.enf a ≠ ⊤ := by
  by_cases ha : a ∈ p.newtonPolytope
  · obtain ⟨b, -, hb⟩ := exists_mem_extNewtonPolytope_of_mem_newtonPolytope ha
    rw [hb]; exact EReal.coe_ne_top b
  · rw [enf_eq_bot_iff.mpr ha]; exact bot_ne_top

/-- Supremum representation of `p.evalEReal x` over the Extended Newton Function `p.enf`. -/
theorem evalEReal_eq_iSup_enf {n : ℕ} (p : TropPoly n) (x : Fin n → ℝ) :
    p.evalEReal x = ⨆ a : Fin n → ℝ, (((dotProduct a x : ℝ) : EReal) + p.enf a) := by
  refine le_antisymm ?_ (iSup_le fun a ↦ ?_)
  · by_cases hp : p.numTerms = 0
    · rw [evalEReal_eq_bot_iff.mpr hp]; exact bot_le
    · have hpos : 0 < p.numTerms := Nat.pos_of_ne_zero hp
      rw [p.evalEReal_eq_coe_evalReal hpos x]
      obtain ⟨i, hi⟩ := p.exists_term_eq_evalReal hpos x
      rw [← hi, EReal.coe_add]
      refine le_iSup_of_le (p.slope i) ?_
      exact add_le_add le_rfl
        (coe_le_enf_of_mem_extNewtonPolytope (p.term_mem_extNewtonPolytope i))
  · by_cases ha : a ∈ p.newtonPolytope
    · obtain ⟨b, hab, hbenf⟩ := exists_mem_extNewtonPolytope_of_mem_newtonPolytope ha
      have hp : 0 < p.numTerms := newtonPolytope_nonempty_iff.mp ⟨a, ha⟩
      have hle : dotProduct a x + b ≤ p.evalReal hp x := by
        have h := affine_le_eval_of_mem_extNewtonPolytope hab x
        rwa [← p.coe_evalReal hp x, WithBot.coe_le_coe] at h
      rw [hbenf, ← EReal.coe_add, p.evalEReal_eq_coe_evalReal hp x]
      exact EReal.coe_le_coe_iff.mpr hle
    · rw [enf_eq_bot_iff.mpr ha, EReal.add_bot]; exact bot_le

/-- Pointwise inequality `∀ x, p₁.eval x ≤ p₂.eval x` between two tropical polynomials holds if
and only if `∀ a, p₁.enf a ≤ p₂.enf a` holds between their Extended Newton Functions. -/
theorem eval_le_iff_enf_le {n : ℕ} (p₁ p₂ : TropPoly n) :
    (∀ x : Fin n → ℝ, p₁.eval x ≤ p₂.eval x) ↔ ∀ a : Fin n → ℝ, p₁.enf a ≤ p₂.enf a := by
  constructor
  · intro h a₀
    by_cases ha₀ : a₀ ∈ p₁.newtonPolytope
    · obtain ⟨b₀, hab₀, hb₀enf⟩ := exists_mem_extNewtonPolytope_of_mem_newtonPolytope ha₀
      have hp₁ : 0 < p₁.numTerms := newtonPolytope_nonempty_iff.mp ⟨a₀, ha₀⟩
      have hp₂ : 0 < p₂.numTerms := by
        by_contra h₂
        have hbot : p₂.eval 0 = ⊥ := eval_eq_bot_iff.mpr (Nat.eq_zero_of_not_pos h₂)
        have hle := (affine_le_eval_of_mem_extNewtonPolytope hab₀ 0).trans (h 0)
        rw [hbot, le_bot_iff] at hle
        exact WithBot.coe_ne_bot hle
      let R : Set ((Fin n → ℝ) × ℝ) := ({0} : Set (Fin n → ℝ)) ×ˢ Set.Iic (0 : ℝ)
      let H : Set ((Fin n → ℝ) × ℝ) := p₂.extNewtonPolytope + R
      suffices hmem : (a₀, b₀) ∈ H by
        rcases Set.mem_add.mp hmem with ⟨⟨u, v⟩, huv, ⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, hsum⟩
        have hu : u = a₀ := by
          have hfst : u + w₁ = a₀ := congrArg Prod.fst hsum
          have hw₁0 : w₁ = 0 := hw₁
          rw [hw₁0, add_zero] at hfst
          exact hfst
        have hv : b₀ ≤ v := by
          have hsnd : v + w₂ = b₀ := congrArg Prod.snd hsum
          have hw₂' : w₂ ≤ 0 := hw₂
          linarith
        subst hu
        rw [hb₀enf]
        exact (EReal.coe_le_coe_iff.mpr hv).trans (coe_le_enf_of_mem_extNewtonPolytope huv)
      by_contra hnot
      have hH_conv : Convex ℝ H :=
        p₂.convex_extNewtonPolytope.add ((convex_singleton 0).prod (convex_Iic 0))
      have hH_closed : IsClosed H := (isClosed_singleton.prod isClosed_Iic).add_left_of_isCompact
        p₂.isCompact_extNewtonPolytope
      obtain ⟨L, u, hLu, huL⟩ := geometric_hahn_banach_closed_point hH_conv hH_closed hnot
      let cx : Fin n → ℝ := fun k ↦ L (Pi.single k 1, 0)
      let cz : ℝ := L (0, 1)
      have hL_eq : ∀ (a : Fin n → ℝ) (z : ℝ), L (a, z) = dotProduct cx a + cz * z := by
        intro a z
        have ha_sum : a = ∑ k : Fin n, a k • Pi.single k (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        have hdecomp : (a, z) =
            LinearMap.inl ℝ (Fin n → ℝ) ℝ a + z • ((0 : Fin n → ℝ), (1 : ℝ)) := by
          ext j <;> simp
        rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm z]
        congr 1
        conv_lhs => rw [ha_sum]
        rw [map_sum, map_sum]
        simp only [dotProduct, cx]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [LinearMap.map_smul, LinearMap.inl_apply, L.map_smul, smul_eq_mul, mul_comm]
      have hterm_mem : ∀ j : Fin p₂.numTerms, (p₂.slope j, p₂.intercept j) ∈ H := fun j ↦
        ⟨(p₂.slope j, p₂.intercept j), p₂.term_mem_extNewtonPolytope j, (0, 0),
          ⟨Set.mem_singleton 0, le_rfl⟩, by simp⟩
      have hcz_nonneg : 0 ≤ cz := by
        by_contra hcz_neg
        push Not at hcz_neg
        let j₀ : Fin p₂.numTerms := ⟨0, hp₂⟩
        let A : ℝ := dotProduct cx (p₂.slope j₀) + cz * p₂.intercept j₀
        let t : ℝ := (|u - A| + 1) / (-cz)
        have ht : 0 ≤ t := div_nonneg (by positivity) (neg_pos.mpr hcz_neg).le
        have hmem_t : (p₂.slope j₀, p₂.intercept j₀ - t) ∈ H :=
          ⟨(p₂.slope j₀, p₂.intercept j₀), p₂.term_mem_extNewtonPolytope j₀, (0, -t),
            ⟨Set.mem_singleton 0, neg_nonpos.mpr ht⟩, by ext <;> simp [sub_eq_add_neg]⟩
        have hlt := hLu _ hmem_t
        rw [hL_eq] at hlt
        have hmul : -cz * t = |u - A| + 1 := mul_div_cancel₀ _ (ne_of_gt (neg_pos.mpr hcz_neg))
        have habs : u - A ≤ |u - A| := le_abs_self (u - A)
        have hlin : dotProduct cx (p₂.slope j₀) + cz * (p₂.intercept j₀ - t) = A + (-cz * t) := by
          dsimp [A]; ring
        linarith
      rcases eq_or_lt_of_le hcz_nonneg with hcz_zero | hcz_pos
      · have hcz0 : cz = 0 := hcz_zero.symm
        have huL' : u < dotProduct cx a₀ := by simpa [hL_eq, hcz0] using huL
        have hLu' : ∀ j : Fin p₂.numTerms, dotProduct cx (p₂.slope j) < u := fun j ↦ by
          simpa [hL_eq, hcz0] using hLu _ (hterm_mem j)
        have hδ : 0 < dotProduct cx a₀ - u := sub_pos.mpr huL'
        have hne₂ : (Finset.univ : Finset (Fin p₂.numTerms)).Nonempty := by
          have : Nonempty (Fin p₂.numTerms) := Fin.pos_iff_nonempty.mp hp₂
          exact Finset.univ_nonempty
        let M : ℝ := Finset.univ.sup' hne₂ fun j ↦ p₂.intercept j - b₀
        let t : ℝ := (max M 0 + 1) / (dotProduct cx a₀ - u)
        have ht : 0 < t := div_pos (by positivity) hδ
        obtain ⟨j, hj⟩ := p₂.exists_term_eq_evalReal hp₂ (t • cx)
        have hjM : p₂.intercept j - b₀ ≤ M :=
          Finset.le_sup' (fun k ↦ p₂.intercept k - b₀) (Finset.mem_univ j)
        have htδ : t * (dotProduct cx a₀ - u) = max M 0 + 1 := div_mul_cancel₀ _ (ne_of_gt hδ)
        have hstrict : dotProduct (p₂.slope j) (t • cx) + p₂.intercept j <
            dotProduct a₀ (t • cx) + b₀ := by
          rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            dotProduct_comm (p₂.slope j) cx, dotProduct_comm a₀ cx]
          have htdiff : t * (dotProduct cx a₀ - u) <
              t * (dotProduct cx a₀ - dotProduct cx (p₂.slope j)) :=
            mul_lt_mul_of_pos_left (by linarith [hLu' j]) ht
          linarith [le_max_left M 0]
        have hp₁_le : dotProduct a₀ (t • cx) + b₀ ≤ p₂.evalReal hp₂ (t • cx) := by
          have h1 := (affine_le_eval_of_mem_extNewtonPolytope hab₀ (t • cx)).trans (h (t • cx))
          rwa [← p₂.coe_evalReal hp₂ (t • cx), WithBot.coe_le_coe] at h1
        linarith
      · let x₀ : Fin n → ℝ := cz⁻¹ • cx
        obtain ⟨j, hj⟩ := p₂.exists_term_eq_evalReal hp₂ x₀
        have hjL : dotProduct cx (p₂.slope j) + cz * p₂.intercept j <
            dotProduct cx a₀ + cz * b₀ := by
          simpa [hL_eq] using (hLu _ (hterm_mem j)).trans huL
        have hstrict : dotProduct (p₂.slope j) x₀ + p₂.intercept j < dotProduct a₀ x₀ + b₀ := by
          have hdiv := mul_lt_mul_of_pos_left hjL (inv_pos.mpr hcz_pos)
          have hcz_ne : cz ≠ 0 := ne_of_gt hcz_pos
          have lhs_eq : cz⁻¹ * (dotProduct cx (p₂.slope j) + cz * p₂.intercept j) =
              dotProduct (p₂.slope j) x₀ + p₂.intercept j := by
            dsimp [x₀]
            rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (p₂.slope j) cx, mul_add,
              ← mul_assoc, inv_mul_cancel₀ hcz_ne, one_mul]
          have rhs_eq : cz⁻¹ * (dotProduct cx a₀ + cz * b₀) = dotProduct a₀ x₀ + b₀ := by
            dsimp [x₀]
            rw [dotProduct_smul, smul_eq_mul, dotProduct_comm a₀ cx, mul_add,
              ← mul_assoc, inv_mul_cancel₀ hcz_ne, one_mul]
          linarith
        have hp₁_le : dotProduct a₀ x₀ + b₀ ≤ p₂.evalReal hp₂ x₀ := by
          have h1 := (affine_le_eval_of_mem_extNewtonPolytope hab₀ x₀).trans (h x₀)
          rwa [← p₂.coe_evalReal hp₂ x₀, WithBot.coe_le_coe] at h1
        linarith
    · rw [enf_eq_bot_iff.mpr ha₀]; exact bot_le
  · intro h x
    rw [← evalEReal_le_evalEReal_iff, evalEReal_eq_iSup_enf, evalEReal_eq_iSup_enf]
    exact iSup_mono fun a ↦ add_le_add le_rfl (h a)

end TropPoly

/-! ### 4. Fenchel Conjugation and Tropical Polynomial Division -/

/-- Standard bilinear dot-product pairing `(x, a) ↦ aᵀ x` on `ℝ^n`. -/
def dotPairing (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun a ↦ dotProduct a x
      map_add' := fun a₁ a₂ ↦ add_dotProduct a₁ a₂ x
      map_smul' := fun c a ↦ by simp [smul_dotProduct] }
  map_add' x₁ x₂ := LinearMap.ext fun a ↦ dotProduct_add a x₁ x₂
  map_smul' c x := LinearMap.ext fun a ↦ by simp [dotProduct_smul]

@[simp] theorem dotPairing_apply {n : ℕ} (x a : Fin n → ℝ) :
    dotPairing n x a = dotProduct a x := (rfl)

theorem dotPairing_flip_apply {n : ℕ} (a x : Fin n → ℝ) :
    (dotPairing n).flip a x = dotProduct a x := (rfl)

/-- Legendre–Fenchel conjugate `f^\star(a) = sup_{x ∈ ℝ^n} (aᵀ x - f(x))` on `ℝ^n`. -/
noncomputable def convexConj {n : ℕ} (f : (Fin n → ℝ) → EReal) : (Fin n → ℝ) → EReal :=
  TauCeti.fenchelConjugate (dotPairing n) f

theorem convexConj_def {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    convexConj f = TauCeti.fenchelConjugate (dotPairing n) f := (rfl)

theorem convexConj_apply {n : ℕ} (f : (Fin n → ℝ) → EReal) (a : Fin n → ℝ) :
    convexConj f a = ⨆ x : Fin n → ℝ, (((dotProduct a x : ℝ) : EReal) - f x) := by
  rw [convexConj_def, TauCeti.fenchelConjugate_apply]
  simp only [dotPairing_apply]

/-- Legendre–Fenchel biconjugate `f^{\star\star}(x) = sup_{a ∈ ℝ^n} (aᵀ x - f^\star(a))` on
`ℝ^n`. -/
noncomputable def convexBiconj {n : ℕ} (f : (Fin n → ℝ) → EReal) : (Fin n → ℝ) → EReal :=
  TauCeti.fenchelConjugate (dotPairing n).flip (convexConj f)

theorem convexBiconj_def {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    convexBiconj f = TauCeti.fenchelConjugate (dotPairing n).flip (convexConj f) := (rfl)

theorem convexBiconj_apply {n : ℕ} (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    convexBiconj f x = ⨆ a : Fin n → ℝ, (((dotProduct a x : ℝ) : EReal) - convexConj f a) := by
  rw [convexBiconj_def, TauCeti.fenchelConjugate_apply]
  simp only [dotPairing_flip_apply]

theorem sub_le_convexConj {n : ℕ} (f : (Fin n → ℝ) → EReal) (x a : Fin n → ℝ) :
    ((dotProduct a x : ℝ) : EReal) - f x ≤ convexConj f a :=
  TauCeti.sub_le_fenchelConjugate (dotPairing n) f x a

@[simp] theorem convexConj_le_iff {n : ℕ} {f : (Fin n → ℝ) → EReal} {a : Fin n → ℝ} {z : EReal} :
    convexConj f a ≤ z ↔ ∀ x : Fin n → ℝ, ((dotProduct a x : ℝ) : EReal) - f x ≤ z :=
  TauCeti.fenchelConjugate_le_iff (dotPairing n)

theorem convexConj_antitone {n : ℕ} : Antitone (convexConj (n := n)) :=
  TauCeti.fenchelConjugate_antitone (dotPairing n)

theorem convexBiconj_mono {n : ℕ} : Monotone (convexBiconj (n := n)) :=
  fun _ _ h ↦ TauCeti.fenchelConjugate_antitone (dotPairing n).flip (convexConj_antitone h)

/-- The biconjugate `convexBiconj f` never exceeds `f`. -/
theorem convexBiconj_le {n : ℕ} (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    convexBiconj f x ≤ f x :=
  TauCeti.fenchelConjugate_flip_fenchelConjugate_le (dotPairing n) f x

@[simp] theorem convexConj_convexBiconj {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    convexConj (convexBiconj f) = convexConj f :=
  TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate (dotPairing n) f

@[simp] theorem convexBiconj_idem {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    convexBiconj (convexBiconj f) = convexBiconj f :=
  congrArg (TauCeti.fenchelConjugate (dotPairing n).flip) (convexConj_convexBiconj f)

/-- Every real affine minorant `x ↦ aᵀ x + b ≤ f x` is bounded above by `convexBiconj f`. -/
theorem coe_affine_le_convexBiconj {n : ℕ} {f : (Fin n → ℝ) → EReal} {a : Fin n → ℝ} {b : ℝ}
    (h : ∀ x : Fin n → ℝ, ((dotProduct a x + b : ℝ) : EReal) ≤ f x) (x : Fin n → ℝ) :
    ((dotProduct a x + b : ℝ) : EReal) ≤ convexBiconj f x :=
  TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (dotPairing n) h x

theorem convex_epigraph_convexConj {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    Convex ℝ (Convex.epigraph (convexConj f)) :=
  TauCeti.convex_epigraph_fenchelConjugate (dotPairing n) f

theorem convex_epigraph_convexBiconj {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    Convex ℝ (Convex.epigraph (convexBiconj f)) :=
  TauCeti.convex_epigraph_fenchelConjugate (dotPairing n).flip (convexConj f)

/-- `q` is the tropical quotient of dividend `p` divided by divisor `d`: `q + d ≤ p` pointwise and
`q` is pointwise maximal among all tropical polynomials satisfying that inequality. -/
def IsQuotient {n : ℕ} (p d q : TropPoly n) : Prop :=
  (∀ x : Fin n → ℝ, q.eval x + d.eval x ≤ p.eval x) ∧
    ∀ q' : TropPoly n, (∀ x : Fin n → ℝ, q'.eval x + d.eval x ≤ p.eval x) →
      ∀ x : Fin n → ℝ, q'.eval x ≤ q.eval x

theorem isQuotient_def {n : ℕ} (p d q : TropPoly n) :
    IsQuotient p d q =
      ((∀ x : Fin n → ℝ, q.eval x + d.eval x ≤ p.eval x) ∧
        ∀ q' : TropPoly n, (∀ x : Fin n → ℝ, q'.eval x + d.eval x ≤ p.eval x) →
          ∀ x : Fin n → ℝ, q'.eval x ≤ q.eval x) := (rfl)

theorem isQuotient_iff {n : ℕ} {p d q : TropPoly n} :
    IsQuotient p d q ↔
      (∀ x : Fin n → ℝ, q.eval x + d.eval x ≤ p.eval x) ∧
        ∀ q' : TropPoly n, (∀ x : Fin n → ℝ, q'.eval x + d.eval x ≤ p.eval x) →
          ∀ x : Fin n → ℝ, q'.eval x ≤ q.eval x := (Iff.rfl)

/-- `r` is the tropical remainder of dividend `p` divided by divisor `d` with quotient `q`:
`(q + d) ∨ r = p` pointwise and `r` is pointwise minimal among all tropical polynomials satisfying
that equality. -/
def IsRemainder {n : ℕ} (p d q r : TropPoly n) : Prop :=
  (∀ x : Fin n → ℝ, (q.eval x + d.eval x) ⊔ r.eval x = p.eval x) ∧
    ∀ r' : TropPoly n, (∀ x : Fin n → ℝ, (q.eval x + d.eval x) ⊔ r'.eval x = p.eval x) →
      ∀ x : Fin n → ℝ, r.eval x ≤ r'.eval x

theorem isRemainder_def {n : ℕ} (p d q r : TropPoly n) :
    IsRemainder p d q r =
      ((∀ x : Fin n → ℝ, (q.eval x + d.eval x) ⊔ r.eval x = p.eval x) ∧
        ∀ r' : TropPoly n, (∀ x : Fin n → ℝ, (q.eval x + d.eval x) ⊔ r'.eval x = p.eval x) →
          ∀ x : Fin n → ℝ, r.eval x ≤ r'.eval x) := (rfl)

theorem isRemainder_iff {n : ℕ} {p d q r : TropPoly n} :
    IsRemainder p d q r ↔
      (∀ x : Fin n → ℝ, (q.eval x + d.eval x) ⊔ r.eval x = p.eval x) ∧
        ∀ r' : TropPoly n, (∀ x : Fin n → ℝ, (q.eval x + d.eval x) ⊔ r'.eval x = p.eval x) →
          ∀ x : Fin n → ℝ, r.eval x ≤ r'.eval x := (Iff.rfl)

/-- `(q, r)` is a quotient–remainder pair for the tropical division of `p` by `d`. -/
def IsDivisionPair {n : ℕ} (p d q r : TropPoly n) : Prop :=
  IsQuotient p d q ∧ IsRemainder p d q r

theorem isDivisionPair_def {n : ℕ} (p d q r : TropPoly n) :
    IsDivisionPair p d q r = (IsQuotient p d q ∧ IsRemainder p d q r) := (rfl)

@[simp] theorem isDivisionPair_iff {n : ℕ} {p d q r : TropPoly n} :
    IsDivisionPair p d q r ↔ IsQuotient p d q ∧ IsRemainder p d q r := (Iff.rfl)

/-- Pointwise evaluation of a tropical quotient is uniquely determined by `p` and `d`. -/
theorem IsQuotient.eval_eq {n : ℕ} {p d q₁ q₂ : TropPoly n} (hq₁ : IsQuotient p d q₁)
    (hq₂ : IsQuotient p d q₂) (x : Fin n → ℝ) : q₁.eval x = q₂.eval x :=
  le_antisymm (hq₂.2 q₁ hq₁.1 x) (hq₁.2 q₂ hq₂.1 x)

/-- Pointwise evaluation of a tropical remainder is uniquely determined by `p`, `d`, and `q`. -/
theorem IsRemainder.eval_eq {n : ℕ} {p d q r₁ r₂ : TropPoly n} (hr₁ : IsRemainder p d q r₁)
    (hr₂ : IsRemainder p d q r₂) (x : Fin n → ℝ) : r₁.eval x = r₂.eval x :=
  le_antisymm (hr₁.2 r₂ hr₂.1 x) (hr₂.2 r₁ hr₁.1 x)

/-- Pointwise evaluation of the remainder in an `IsDivisionPair` depends only on `p` and `d`. -/
theorem IsDivisionPair.eval_remainder_eq {n : ℕ} {p d q₁ r₁ q₂ r₂ : TropPoly n}
    (h₁ : IsDivisionPair p d q₁ r₁) (h₂ : IsDivisionPair p d q₂ r₂) (x : Fin n → ℝ) :
    r₁.eval x = r₂.eval x := by
  have hq : ∀ y, q₁.eval y = q₂.eval y := h₁.1.eval_eq h₂.1
  exact le_antisymm (h₁.2.2 r₂ (fun y ↦ by rw [hq y]; exact h₂.2.1 y) x)
    (h₂.2.2 r₁ (fun y ↦ by rw [← hq y]; exact h₁.2.1 y) x)

/-- Tropical division of `p` by `d` is nontrivial if its quotient satisfies `q(x) > -∞` at some
point `x ∈ ℝ^n`. -/
def IsNontrivialDivision {n : ℕ} (p d : TropPoly n) : Prop :=
  ∃ q : TropPoly n, IsQuotient p d q ∧ ∃ x : Fin n → ℝ, ⊥ < q.eval x

theorem isNontrivialDivision_def {n : ℕ} (p d : TropPoly n) :
    IsNontrivialDivision p d =
      (∃ q : TropPoly n, IsQuotient p d q ∧ ∃ x : Fin n → ℝ, ⊥ < q.eval x) := (rfl)

theorem isNontrivialDivision_iff {n : ℕ} {p d : TropPoly n} :
    IsNontrivialDivision p d ↔
      ∃ q : TropPoly n, IsQuotient p d q ∧ ∃ x : Fin n → ℝ, ⊥ < q.eval x := (Iff.rfl)

/-- Tropical division of `p` by `d` is effective if `r(x) ≠ p(x)` for some `x ∈ ℝ^n`. -/
def IsEffectiveDivision {n : ℕ} (p d : TropPoly n) : Prop :=
  ∃ q r : TropPoly n, IsDivisionPair p d q r ∧ ∃ x : Fin n → ℝ, r.eval x ≠ p.eval x

theorem isEffectiveDivision_def {n : ℕ} (p d : TropPoly n) :
    IsEffectiveDivision p d =
      (∃ q r : TropPoly n, IsDivisionPair p d q r ∧ ∃ x : Fin n → ℝ, r.eval x ≠ p.eval x) := (rfl)

theorem isEffectiveDivision_iff {n : ℕ} {p d : TropPoly n} :
    IsEffectiveDivision p d ↔
      ∃ q r : TropPoly n,
        IsDivisionPair p d q r ∧ ∃ x : Fin n → ℝ, r.eval x ≠ p.eval x := (Iff.rfl)

/-- Every effective tropical division is nontrivial. -/
theorem IsEffectiveDivision.isNontrivialDivision {n : ℕ} {p d : TropPoly n}
    (h : IsEffectiveDivision p d) : IsNontrivialDivision p d := by
  rcases h with ⟨q, r, ⟨hq, hr⟩, x₀, hne⟩
  refine ⟨q, hq, x₀, bot_lt_iff_ne_bot.mpr fun hqbot ↦ hne ?_⟩
  have heq := hr.1 x₀
  rw [hqbot, WithBot.bot_add, bot_sup_eq] at heq
  exact heq

/-- Extended-real difference function `f(x) = p(x) - d(x)` when `d` has at least one finite term.
-/
noncomputable def polyDiff {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) (x : Fin n → ℝ) :
    EReal :=
  p.evalEReal x - ((d.evalReal hd x : ℝ) : EReal)

theorem polyDiff_def {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) (x : Fin n → ℝ) :
    polyDiff p d hd x = p.evalEReal x - ((d.evalReal hd x : ℝ) : EReal) := (rfl)

/-- Real difference function `f(x) = p(x) - d(x)` when both `p` and `d` have finite terms. -/
def polyDiffReal {n : ℕ} (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (x : Fin n → ℝ) : ℝ :=
  p.evalReal hp x - d.evalReal hd x

theorem polyDiffReal_def {n : ℕ} (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (x : Fin n → ℝ) : polyDiffReal p d hp hd x = p.evalReal hp x - d.evalReal hd x := (rfl)

@[simp] theorem coe_polyDiffReal {n : ℕ} (p d : TropPoly n) (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) (x : Fin n → ℝ) :
    ((polyDiffReal p d hp hd x : ℝ) : EReal) = polyDiff p d hd x := by
  rw [polyDiffReal_def, polyDiff_def, p.evalEReal_eq_coe_evalReal hp x, EReal.coe_sub]

/-- Monomial intercept upper-bound function
`l(a) = sup {b ∈ ℝ : ∀ x, (aᵀ x + b) + d(x) ≤ p(x)}` in `EReal`. -/
noncomputable def monomialBound {n : ℕ} (p d : TropPoly n) (a : Fin n → ℝ) : EReal :=
  sSup ((fun b : ℝ ↦ (b : EReal)) ''
    {b : ℝ | ∀ x : Fin n → ℝ, ((dotProduct a x + b : ℝ) : WithBot ℝ) + d.eval x ≤ p.eval x})

theorem monomialBound_def {n : ℕ} (p d : TropPoly n) (a : Fin n → ℝ) :
    monomialBound p d a =
      sSup ((fun b : ℝ ↦ (b : EReal)) ''
        {b : ℝ | ∀ x : Fin n → ℝ,
          ((dotProduct a x + b : ℝ) : WithBot ℝ) + d.eval x ≤ p.eval x}) := (rfl)

private lemma sSup_coe_le_eq (z : EReal) :
    sSup ((fun b : ℝ ↦ (b : EReal)) '' {b : ℝ | (b : EReal) ≤ z}) = z := by
  cases z with
  | bot => simp
  | coe r =>
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨r, (le_rfl : (r : EReal) ≤ r), rfl⟩)
    rintro _ ⟨b, hb, rfl⟩; exact hb
  | top =>
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    exact lt_sSup_iff.mpr ⟨((r + 1 : ℝ) : EReal),
      ⟨r + 1, (le_top : ((r + 1 : ℝ) : EReal) ≤ ⊤), rfl⟩,
      EReal.coe_lt_coe_iff.mpr (lt_add_one r)⟩

/-- Infimum representation `l(a) = ⨅ x, (p(x) - d(x) - aᵀ x)` when `0 < d.numTerms`. -/
theorem monomialBound_eq_iInf {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (a : Fin n → ℝ) :
    monomialBound p d a =
      ⨅ x : Fin n → ℝ, (polyDiff p d hd x - ((dotProduct a x : ℝ) : EReal)) := by
  have hcond : ∀ b : ℝ,
      (∀ x : Fin n → ℝ, ((dotProduct a x + b : ℝ) : WithBot ℝ) + d.eval x ≤ p.eval x) ↔
        (b : EReal) ≤ ⨅ x : Fin n → ℝ, (polyDiff p d hd x - ((dotProduct a x : ℝ) : EReal)) := by
    intro b
    rw [le_iInf_iff]
    refine forall_congr' fun x ↦ ?_
    rw [← d.coe_evalReal hd x, ← WithBot.coe_add]
    by_cases hp : p.numTerms = 0
    · have hpbot : p.eval x = ⊥ := TropPoly.eval_eq_bot_iff.mpr hp
      have hpE : p.evalEReal x = ⊥ := TropPoly.evalEReal_eq_bot_iff.mpr hp
      have hbot_sub : polyDiff p d hd x - ((dotProduct a x : ℝ) : EReal) = ⊥ := by
        rw [polyDiff_def, hpE]; rfl
      rw [hpbot, hbot_sub]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (WithBot.bot_lt_coe _)),
        fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _))⟩
    · have hpos : 0 < p.numTerms := Nat.pos_of_ne_zero hp
      rw [← p.coe_evalReal hpos x, WithBot.coe_le_coe, ← coe_polyDiffReal p d hpos hd x,
        polyDiffReal_def, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
  rw [monomialBound_def]
  simp_rw [hcond]
  exact sSup_coe_le_eq _

/-- Conjugate representation `l(a) = -f^\star(a)` where `f(x) = p(x) - d(x)`. -/
theorem monomialBound_eq_neg_convexConj {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (a : Fin n → ℝ) : monomialBound p d a = -convexConj (polyDiff p d hd) a := by
  rw [monomialBound_eq_iInf p d hd a, convexConj_apply, EReal.neg_iSup]
  exact iInf_congr fun x ↦ (EReal.neg_coe_sub _ _).symm

/-- Biconjugate quotient formula `⨆ a, (aᵀ x + l(a)) = (p - d)^{\star\star}(x)` when
`0 < d.numTerms`. -/
theorem iSup_add_monomialBound_eq_convexBiconj {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (x : Fin n → ℝ) :
    (⨆ a : Fin n → ℝ, (((dotProduct a x : ℝ) : EReal) + monomialBound p d a)) =
      convexBiconj (polyDiff p d hd) x := by
  rw [convexBiconj_apply]
  exact iSup_congr fun a ↦ by rw [monomialBound_eq_neg_convexConj p d hd a]; rfl

/-- Set `C = {c ∈ ℝ^n : Newt(cᵀ x + d(x)) ⊆ Newt(p(x))}` of candidate quotient slopes. -/
def newtonQuotientSet {n : ℕ} (p d : TropPoly n) : Set (Fin n → ℝ) :=
  {c : Fin n → ℝ | ((TropPoly.monomial c 0).add d).newtonPolytope ⊆ p.newtonPolytope}

theorem newtonQuotientSet_def {n : ℕ} (p d : TropPoly n) :
    newtonQuotientSet p d =
      {c : Fin n → ℝ | ((TropPoly.monomial c 0).add d).newtonPolytope ⊆ p.newtonPolytope} := (rfl)

@[simp] theorem mem_newtonQuotientSet_iff {n : ℕ} {p d : TropPoly n} {c : Fin n → ℝ} :
    c ∈ newtonQuotientSet p d ↔ ∀ j : Fin d.numTerms, c + d.slope j ∈ p.newtonPolytope := by
  rw [newtonQuotientSet_def, Set.mem_ofPred_eq, TropPoly.newtonPolytope_add,
    TropPoly.newtonPolytope_monomial]
  constructor
  · intro h j
    exact h ⟨c, Set.mem_singleton c, d.slope j, d.slope_mem_newtonPolytope j, rfl⟩
  · intro h u hu
    rw [← TropPoly.newtonPolytope_monomial c 0, ← TropPoly.newtonPolytope_add] at hu
    refine convexHull_min ?_ p.convex_newtonPolytope hu
    rintro _ ⟨k, rfl⟩
    simpa [TropPoly.add_slope] using h (finProdFinEquiv.symm k).2

/-- `newtonQuotientSet p d` is convex. -/
theorem convex_newtonQuotientSet {n : ℕ} (p d : TropPoly n) :
    Convex ℝ (newtonQuotientSet p d) := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab
  rw [mem_newtonQuotientSet_iff] at hc₁ hc₂ ⊢
  intro j
  have hlin : (a • c₁ + b • c₂) + d.slope j = a • (c₁ + d.slope j) + b • (c₂ + d.slope j) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * c₁ k + b * c₂ k + d.slope j k
        = a * c₁ k + b * c₂ k + (a + b) * d.slope j k := by rw [hab, one_mul]
      _ = a * (c₁ k + d.slope j k) + b * (c₂ k + d.slope j k) := by ring
  rw [hlin]
  exact p.convex_newtonPolytope (hc₁ j) (hc₂ j) ha hb hab

/-- `newtonQuotientSet p d` is closed. -/
theorem isClosed_newtonQuotientSet {n : ℕ} (p d : TropPoly n) :
    IsClosed (newtonQuotientSet p d) := by
  have heq : newtonQuotientSet p d =
      ⋂ j : Fin d.numTerms, (fun c : Fin n → ℝ ↦ c + d.slope j) ⁻¹' p.newtonPolytope := by
    ext c; simp
  rw [heq]
  exact isClosed_iInter fun j ↦
    p.isCompact_newtonPolytope.isClosed.preimage (continuous_id.add continuous_const)

/-- `newtonQuotientSet p d` is compact whenever `0 < d.numTerms`. -/
theorem isCompact_newtonQuotientSet {n : ℕ} {p d : TropPoly n} (hd : 0 < d.numTerms) :
    IsCompact (newtonQuotientSet p d) := by
  let j₀ : Fin d.numTerms := ⟨0, hd⟩
  have hcomp : IsCompact ((fun u : Fin n → ℝ ↦ u - d.slope j₀) '' p.newtonPolytope) :=
    p.isCompact_newtonPolytope.image (continuous_id.sub continuous_const)
  refine hcomp.of_isClosed_subset (isClosed_newtonQuotientSet p d) fun c hc ↦ ?_
  exact ⟨c + d.slope j₀, mem_newtonQuotientSet_iff.mp hc j₀, add_sub_cancel_right c (d.slope j₀)⟩

end Papers.arxiv_2306_15157
