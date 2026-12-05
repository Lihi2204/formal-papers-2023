module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Papers.arxiv_2309_02982.ChartNormArrows
public import Papers.arxiv_2309_02982.JacobianLemmas
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Undeformed Moduli Charts, Hypersurface Presentation, and Smoothness

Formalizes the hypersurface coordinate ring presentation of Proposition 3.2
(`prop_hypersurfaces_chartEquiv`) for the standard basic open charts `V^1_{i,j}, V^2_{i,j},
V^3_{i,j}` on `moduliRecon k p hp`, together with scheme-theoretic smoothness of relative dimension
`p 0 + p 1 + p 2 + 1` in Corollary 3.3 (`cor_moduliRecon_smoothOfRelativeDimension` and
`cor_moduliRecon_smooth`) of `arXiv:2309.02982` over any commutative base ring `k`, under standard
Lean axioms.

## Main declarations

* `ChartSigma0`, `ChartSigma1`, `ChartSigma2`, `undeformedChartVarsEquiv`,
  `undeformedChartPoly`, `undeformedChartRing`, `card_undeformedChartVars`: non-tree variable
  blocks, hypersurface equations, and variable count `p 0 + p 1 + p 2 + 2`.
* `prop_hypersurfaces_chartEquiv`: `k`-algebra isomorphism between `reconChartAway k p hp c`
  and `undeformedChartRing k p c`.
* `algebraSmooth_reconChartAway`, `smoothOfRelativeDimension_reconChartAway`,
  `cor_moduliRecon_smoothOfRelativeDimension`, `cor_moduliRecon_smooth`: smoothness of the
  standard affine charts and of `moduliRecon k p hp ⟶ Spec k` of relative dimension
  `p 0 + p 1 + p 2 + 1`.

## Source correspondence

Compiled `main.tex` (`arXiv:2309.02982`):
* `\label{hypersurfaces}` (Proposition 3.2): `ChartSigma0`, `ChartSigma1`, `ChartSigma2`,
  `undeformedChartPoly`, `undeformedChartRing`, `prop_hypersurfaces_chartEquiv`.
* `\label{ModuliSmooth}` (Corollary 3.3): `algebraSmooth_reconChartAway`,
  `smoothOfRelativeDimension_reconChartAway`, `cor_moduliRecon_smoothOfRelativeDimension`,
  `cor_moduliRecon_smooth`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_02982

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

universe u

section LocalUnfoldAPI

private theorem dVar_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    dVar k s j = MvPolynomial.X (.inl ⟨s, j⟩) := rfl
private theorem uVar_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    uVar k s j = MvPolynomial.X (.inr ⟨s, j⟩) := rfl
private theorem downPoly_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) :
    downPoly k p s = ∏ j : Fin (p s), dVar k s j := rfl
private theorem monomialWeight_eq (p : Fin 3 → ℕ) (d : DoubledArrow p →₀ ℕ) :
    monomialWeight p d = Finsupp.weight (R := ℕ) (arrowWeight p) d := rfl
private theorem cutIdx_chart1 {p : Fin 3 → ℕ} (i : Fin (p 1)) (j : Fin (p 2)) (s : Fin 3) :
    (ChartIndex.chart1 i j : ChartIndex p).cutIdx s =
      if s = 0 then p 0 else if s = 1 then i.1 else j.1 := rfl
private theorem cutIdx_chart2 {p : Fin 3 → ℕ} (i : Fin (p 0)) (j : Fin (p 2)) (s : Fin 3) :
    (ChartIndex.chart2 i j : ChartIndex p).cutIdx s =
      if s = 0 then i.1 else if s = 1 then p 1 else j.1 := rfl
private theorem cutIdx_chart3 {p : Fin 3 → ℕ} (i : Fin (p 0)) (j : Fin (p 1)) (s : Fin 3) :
    (ChartIndex.chart3 i j : ChartIndex p).cutIdx s =
      if s = 0 then i.1 else if s = 1 then j.1 else p 2 := rfl

end LocalUnfoldAPI

/-! ### Non-Tree Variable Blocks and Hypersurface Charts (Proposition 3.2) -/

section HypersurfaceCharts

/-- First non-main arm index `s₁` for chart `c`. -/
@[expose] def undeformedChartNonMainArm1 {p : Fin 3 → ℕ} : ChartIndex p → Fin 3
  | .chart1 _ _ => 1 | .chart2 _ _ => 0 | .chart3 _ _ => 0

/-- Second non-main arm index `s₂` for chart `c`. -/
@[expose] def undeformedChartNonMainArm2 {p : Fin 3 → ℕ} : ChartIndex p → Fin 3
  | .chart1 _ _ => 2 | .chart2 _ _ => 2 | .chart3 _ _ => 1

/-- The first non-main arm of `c` is distinct from `c.mainArm`. -/
theorem undeformedChartNonMainArm1_ne_mainArm {p : Fin 3 → ℕ} (c : ChartIndex p) :
    undeformedChartNonMainArm1 c ≠ c.mainArm := by
  cases c <;> simp [undeformedChartNonMainArm1]

/-- The second non-main arm of `c` is distinct from `c.mainArm`. -/
theorem undeformedChartNonMainArm2_ne_mainArm {p : Fin 3 → ℕ} (c : ChartIndex p) :
    undeformedChartNonMainArm2 c ≠ c.mainArm := by
  cases c <;> simp [undeformedChartNonMainArm2]

/-- The two non-main arms of `c` are distinct. -/
theorem undeformedChartNonMainArm1_ne_two {p : Fin 3 → ℕ} (c : ChartIndex p) :
    undeformedChartNonMainArm1 c ≠ undeformedChartNonMainArm2 c := by
  cases c <;> simp [undeformedChartNonMainArm1, undeformedChartNonMainArm2]

/-- Every arm `s : Fin 3` equals `c.mainArm`, `undeformedChartNonMainArm1 c`, or
`undeformedChartNonMainArm2 c`. -/
theorem undeformedChartArm_trichotomy {p : Fin 3 → ℕ} (c : ChartIndex p) (s : Fin 3) :
    s = c.mainArm ∨ s = undeformedChartNonMainArm1 c ∨ s = undeformedChartNonMainArm2 c := by
  cases c <;> fin_cases s <;> simp [undeformedChartNonMainArm1, undeformedChartNonMainArm2]

/-- Constant coefficient `c₀` in the hypersurface relation on chart `c`. -/
@[expose] def undeformedChartC0 (k : Type u) [CommRing k] {p : Fin 3 → ℕ} : ChartIndex p → k
  | .chart1 _ _ => 1 | .chart2 _ _ => -1 | .chart3 _ _ => 1

/-- First product coefficient `c₁` in the hypersurface relation on chart `c`. -/
@[expose] def undeformedChartC1 (k : Type u) [CommRing k] {p : Fin 3 → ℕ} : ChartIndex p → k
  | .chart1 _ _ => -1 | .chart2 _ _ => 1 | .chart3 _ _ => 1

/-- Second product coefficient `c₂` in the hypersurface relation on chart `c`. -/
@[expose] def undeformedChartC2 (k : Type u) [CommRing k] {p : Fin 3 → ℕ} : ChartIndex p → k
  | .chart1 _ _ => 1 | .chart2 _ _ => 1 | .chart3 _ _ => -1

private theorem isUnit_undeformedChartC0 (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) : IsUnit (undeformedChartC0 k c) := by
  cases c <;> first | exact isUnit_one | exact isUnit_one.neg

/-- Remaining non-tree upward arrows `u_{s,r}` (`r ≤ c.cutIdx s`) on chart `c`. -/
@[ext] structure ChartSigma0 (p : Fin 3 → ℕ) (c : ChartIndex p) : Type where
  /-- Arm index `s : Fin 3`. -/ arm : Fin 3
  /-- Arrow index `r : Fin (p s)` along arm `s`. -/ idx : Fin (p arm)
  /-- Cut condition `r ≤ c.cutIdx s`. -/ idx_le : idx.1 ≤ c.cutIdx arm
  deriving DecidableEq

/-- Non-tree downward arrows on the first non-main arm (`c.cutIdx s₁ ≤ r`) on chart `c`. -/
@[ext] structure ChartSigma1 (p : Fin 3 → ℕ) (c : ChartIndex p) : Type where
  /-- Arrow index `r : Fin (p s₁)` along the first non-main arm. -/
  val : Fin (p (undeformedChartNonMainArm1 c))
  /-- Lower cut condition `c.cutIdx s₁ ≤ r`. -/
  le_val : c.cutIdx (undeformedChartNonMainArm1 c) ≤ val.1
  deriving DecidableEq

/-- Non-tree downward arrows on the second non-main arm (`c.cutIdx s₂ ≤ r`) on chart `c`. -/
@[ext] structure ChartSigma2 (p : Fin 3 → ℕ) (c : ChartIndex p) : Type where
  /-- Arrow index `r : Fin (p s₂)` along the second non-main arm. -/
  val : Fin (p (undeformedChartNonMainArm2 c))
  /-- Lower cut condition `c.cutIdx s₂ ≤ r`. -/
  le_val : c.cutIdx (undeformedChartNonMainArm2 c) ≤ val.1
  deriving DecidableEq

/-- Coordinate equivalence between `ChartSigma0 p c` and finite sigma indices. -/
def chartSigma0Equiv (p : Fin 3 → ℕ) (c : ChartIndex p) :
    ChartSigma0 p c ≃ Σ s : Fin 3, Fin (min (c.cutIdx s + 1) (p s)) where
  toFun x := ⟨x.arm, ⟨x.idx.1, lt_min (Nat.lt_succ_of_le x.idx_le) x.idx.isLt⟩⟩
  invFun y :=
    ⟨y.1, ⟨y.2.1, lt_of_lt_of_le y.2.isLt (min_le_right _ _)⟩,
      Nat.lt_succ_iff.mp (lt_of_lt_of_le y.2.isLt (min_le_left _ _))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate equivalence between `ChartSigma1 p c` and finite arm indices. -/
def chartSigma1Equiv (p : Fin 3 → ℕ) (c : ChartIndex p) :
    ChartSigma1 p c ≃
      Fin (p (undeformedChartNonMainArm1 c) - c.cutIdx (undeformedChartNonMainArm1 c)) where
  toFun x :=
    ⟨x.val.1 - c.cutIdx (undeformedChartNonMainArm1 c),
      by have := x.val.isLt; have := x.le_val; omega⟩
  invFun i :=
    ⟨⟨c.cutIdx (undeformedChartNonMainArm1 c) + i.1, by have := i.isLt; omega⟩, by simp⟩
  left_inv x := by ext; dsimp; have := x.le_val; omega
  right_inv i := by ext; dsimp; omega

/-- Coordinate equivalence between `ChartSigma2 p c` and finite arm indices. -/
def chartSigma2Equiv (p : Fin 3 → ℕ) (c : ChartIndex p) :
    ChartSigma2 p c ≃
      Fin (p (undeformedChartNonMainArm2 c) - c.cutIdx (undeformedChartNonMainArm2 c)) where
  toFun x :=
    ⟨x.val.1 - c.cutIdx (undeformedChartNonMainArm2 c),
      by have := x.val.isLt; have := x.le_val; omega⟩
  invFun i :=
    ⟨⟨c.cutIdx (undeformedChartNonMainArm2 c) + i.1, by have := i.isLt; omega⟩, by simp⟩
  left_inv x := by ext; dsimp; have := x.le_val; omega
  right_inv i := by ext; dsimp; omega

/-- Finite-type instance on `ChartSigma0 p c`. -/
instance instFintypeChartSigma0 (p : Fin 3 → ℕ) (c : ChartIndex p) :
    Fintype (ChartSigma0 p c) :=
  Fintype.ofEquiv _ (chartSigma0Equiv p c).symm

/-- Finite-type instance on `ChartSigma1 p c`. -/
instance instFintypeChartSigma1 (p : Fin 3 → ℕ) (c : ChartIndex p) :
    Fintype (ChartSigma1 p c) :=
  Fintype.ofEquiv _ (chartSigma1Equiv p c).symm

/-- Finite-type instance on `ChartSigma2 p c`. -/
instance instFintypeChartSigma2 (p : Fin 3 → ℕ) (c : ChartIndex p) :
    Fintype (ChartSigma2 p c) :=
  Fintype.ofEquiv _ (chartSigma2Equiv p c).symm

/-- `ChartSigma1 p c` is nonempty because `c.cutIdx s₁ < p s₁`. -/
instance instNonemptyChartSigma1 (p : Fin 3 → ℕ) (c : ChartIndex p) :
    Nonempty (ChartSigma1 p c) :=
  ⟨⟨⟨c.cutIdx (undeformedChartNonMainArm1 c),
      c.cutIdx_lt_of_ne_mainArm (undeformedChartNonMainArm1_ne_mainArm c)⟩, le_rfl⟩⟩

/-- `ChartSigma2 p c` is nonempty because `c.cutIdx s₂ < p s₂`. -/
instance instNonemptyChartSigma2 (p : Fin 3 → ℕ) (c : ChartIndex p) :
    Nonempty (ChartSigma2 p c) :=
  ⟨⟨⟨c.cutIdx (undeformedChartNonMainArm2 c),
      c.cutIdx_lt_of_ne_mainArm (undeformedChartNonMainArm2_ne_mainArm c)⟩, le_rfl⟩⟩

/-- Number of free chart coordinates on `undeformedChartRing k p c` equals `p 0 + p 1 + p 2 + 2`. -/
theorem card_undeformedChartVars (p : Fin 3 → ℕ) (c : ChartIndex p) :
    Fintype.card (ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) = p 0 + p 1 + p 2 + 2 := by
  have h0 : Fintype.card (ChartSigma0 p c) = ∑ s : Fin 3, min (c.cutIdx s + 1) (p s) := by
    rw [Fintype.card_congr (chartSigma0Equiv p c), Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have h1 : Fintype.card (ChartSigma1 p c) =
      p (undeformedChartNonMainArm1 c) - c.cutIdx (undeformedChartNonMainArm1 c) := by
    rw [Fintype.card_congr (chartSigma1Equiv p c), Fintype.card_fin]
  have h2 : Fintype.card (ChartSigma2 p c) =
      p (undeformedChartNonMainArm2 c) - c.cutIdx (undeformedChartNonMainArm2 c) := by
    rw [Fintype.card_congr (chartSigma2Equiv p c), Fintype.card_fin]
  rw [Fintype.card_sum, Fintype.card_sum, h0, h1, h2, Fin.sum_univ_three]
  cases c with
  | chart1 i j =>
    simp only [cutIdx_chart1, undeformedChartNonMainArm1, undeformedChartNonMainArm2,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hi := i.isLt; have hj := j.isLt; omega
  | chart2 i j =>
    simp only [cutIdx_chart2, undeformedChartNonMainArm1, undeformedChartNonMainArm2,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hi := i.isLt; have hj := j.isLt; omega
  | chart3 i j =>
    simp only [cutIdx_chart3, undeformedChartNonMainArm1, undeformedChartNonMainArm2,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hi := i.isLt; have hj := j.isLt; omega

/-- Bijection identifying `ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c` with the arrows
of `DoubledArrow p` outside the spanning tree `chartTreeArrows p c`. -/
@[expose] def undeformedChartVarsEquiv (p : Fin 3 → ℕ) (c : ChartIndex p) :
    ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c ≃
      {e : DoubledArrow p // e ∉ chartTreeArrows p c} where
  toFun
    | .inl a => ⟨.inr ⟨a.arm, a.idx⟩,
        by rw [mem_chartTreeArrows_inr]; exact not_lt_of_ge a.idx_le⟩
    | .inr (.inl r) => ⟨.inl ⟨undeformedChartNonMainArm1 c, r.val⟩, by
        rw [mem_chartTreeArrows_inl]; exact not_lt_of_ge r.le_val⟩
    | .inr (.inr r) => ⟨.inl ⟨undeformedChartNonMainArm2 c, r.val⟩, by
        rw [mem_chartTreeArrows_inl]; exact not_lt_of_ge r.le_val⟩
  invFun
    | ⟨.inr a, ha⟩ => .inl ⟨a.1, a.2, by
        rw [mem_chartTreeArrows_inr] at ha; exact le_of_not_gt ha⟩
    | ⟨.inl ⟨s, r⟩, ha⟩ =>
      if h1 : s = undeformedChartNonMainArm1 c then
        .inr (.inl ⟨h1 ▸ r, by
          rw [mem_chartTreeArrows_inl] at ha
          have hle : c.cutIdx s ≤ r.1 := le_of_not_gt ha
          subst h1; exact hle⟩)
      else if h2 : s = undeformedChartNonMainArm2 c then
        .inr (.inr ⟨h2 ▸ r, by
          rw [mem_chartTreeArrows_inl] at ha
          have hle : c.cutIdx s ≤ r.1 := le_of_not_gt ha
          subst h2; exact hle⟩)
      else
        False.elim (by
          rw [mem_chartTreeArrows_inl] at ha
          rcases undeformedChartArm_trichotomy c s with hm | h | h
          · subst hm; rw [ChartIndex.cutIdx_mainArm] at ha; exact ha r.isLt
          · exact h1 h
          · exact h2 h)
  left_inv
    | .inl _ => rfl
    | .inr (.inl _) => by dsimp only; rw [dite_eq_left rfl]
    | .inr (.inr _) => by
      dsimp only
      rw [dite_eq_right (undeformedChartNonMainArm1_ne_two c).symm, dite_eq_left rfl]
  right_inv
    | ⟨.inr _, _⟩ => rfl
    | ⟨.inl ⟨s, r⟩, ha⟩ => by
      dsimp only
      by_cases h1 : s = undeformedChartNonMainArm1 c
      · subst h1; simp
      · by_cases h2 : s = undeformedChartNonMainArm2 c
        · subst h2; simp [h1]
        · exfalso
          rw [mem_chartTreeArrows_inl] at ha
          rcases undeformedChartArm_trichotomy c s with hm | h | h
          · subst hm; rw [ChartIndex.cutIdx_mainArm] at ha; exact ha r.isLt
          · exact h1 h
          · exact h2 h

/-- Hypersurface defining polynomial for the affine chart `U_c`. -/
@[expose] noncomputable def undeformedChartPoly (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (c : ChartIndex p) :
    MvPolynomial (ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) k :=
  hypersurfacePoly k (ChartSigma0 p c) (ChartSigma1 p c) (ChartSigma2 p c)
    (undeformedChartC0 k c) (undeformedChartC1 k c) (undeformedChartC2 k c)

/-- Definitional unfolding of `undeformedChartPoly`. -/
theorem undeformedChartPoly_def (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (c : ChartIndex p) :
    undeformedChartPoly k p c =
      hypersurfacePoly k (ChartSigma0 p c) (ChartSigma1 p c) (ChartSigma2 p c)
        (undeformedChartC0 k c) (undeformedChartC1 k c) (undeformedChartC2 k c) := rfl

/-- Coordinate ring of the affine hypersurface chart `U_c`. -/
noncomputable abbrev undeformedChartRing (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (c : ChartIndex p) : Type u :=
  MvPolynomial (ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) k ⧸
    Ideal.span {undeformedChartPoly k p c}

private noncomputable def undeformedChartEvalArrow (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) : DoubledArrow p → undeformedChartRing k p c
  | .inl ⟨s, r⟩ =>
    if h : r.1 < c.cutIdx s then 1
    else Ideal.Quotient.mk _ (MvPolynomial.X
      ((undeformedChartVarsEquiv p c).symm ⟨.inl ⟨s, r⟩, by
        rw [mem_chartTreeArrows_inl]; exact h⟩))
  | .inr ⟨s, r⟩ =>
    if h : c.cutIdx s < r.1 then 1
    else Ideal.Quotient.mk _ (MvPolynomial.X
      ((undeformedChartVarsEquiv p c).symm ⟨.inr ⟨s, r⟩, by
        rw [mem_chartTreeArrows_inr]; exact h⟩))

private theorem undeformedChartEvalArrow_of_mem (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) {e : DoubledArrow p} (he : e ∈ chartTreeArrows p c) :
    undeformedChartEvalArrow k c e = 1 := by
  rcases e with ⟨s, r⟩ | ⟨s, r⟩
  · rw [mem_chartTreeArrows_inl] at he; exact dite_eq_left he
  · rw [mem_chartTreeArrows_inr] at he; exact dite_eq_left he

private theorem undeformedChartEvalArrow_of_notMem (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) {e : DoubledArrow p} (he : e ∉ chartTreeArrows p c) :
    undeformedChartEvalArrow k c e =
      Ideal.Quotient.mk _ (MvPolynomial.X ((undeformedChartVarsEquiv p c).symm ⟨e, he⟩)) := by
  rcases e with ⟨s, r⟩ | ⟨s, r⟩
  · rw [mem_chartTreeArrows_inl] at he; exact dite_eq_right he
  · rw [mem_chartTreeArrows_inr] at he; exact dite_eq_right he

private theorem undeformedChartEvalArrow_varsEquiv (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) (v : ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) :
    undeformedChartEvalArrow k c (undeformedChartVarsEquiv p c v).1 =
      Ideal.Quotient.mk _ (MvPolynomial.X v) := by
  rw [undeformedChartEvalArrow_of_notMem k c (undeformedChartVarsEquiv p c v).2,
    Subtype.coe_eta, Equiv.symm_apply_apply]

private noncomputable def undeformedChartEvalHom (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) : repCoordRing k p →ₐ[k] undeformedChartRing k p c :=
  MvPolynomial.aeval (undeformedChartEvalArrow k c)

private theorem undeformedChartEvalHom_downPoly_mainArm (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) :
    undeformedChartEvalHom k c (downPoly k p c.mainArm) = 1 := by
  rw [downPoly_eq, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [dVar_eq, undeformedChartEvalHom, MvPolynomial.aeval_X]
  exact undeformedChartEvalArrow_of_mem k c (by
    rw [mem_chartTreeArrows_inl, ChartIndex.cutIdx_mainArm]; exact j.isLt)

private theorem undeformedChartEvalHom_downPoly_arm1 (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) :
    undeformedChartEvalHom k c (downPoly k p (undeformedChartNonMainArm1 c)) =
      Ideal.Quotient.mk (Ideal.span {undeformedChartPoly k p c})
        (∏ r : ChartSigma1 p c, MvPolynomial.X (.inr (.inl r))) := by
  rw [downPoly_eq, map_prod]
  let s₁ := undeformedChartNonMainArm1 c
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin (p s₁) ↦ j.1 < c.cutIdx s₁)]
  have h1 :
      ∏ j ∈ Finset.univ.filter (fun j : Fin (p s₁) ↦ j.1 < c.cutIdx s₁),
          undeformedChartEvalHom k c (dVar k s₁ j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [dVar_eq, undeformedChartEvalHom, MvPolynomial.aeval_X]
    exact undeformedChartEvalArrow_of_mem k c ((Finset.mem_filter.mp hj).2)
  rw [h1, one_mul, map_prod]
  refine Finset.prod_bij (fun j hj ↦ ⟨j, le_of_not_gt (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg ChartSigma1.val h)
    (fun r _ ↦ ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_ge r.le_val⟩, rfl⟩)
    fun j hj ↦ ?_
  rw [dVar_eq, undeformedChartEvalHom, MvPolynomial.aeval_X,
    ← undeformedChartEvalArrow_varsEquiv k c
      (.inr (.inl ⟨j, le_of_not_gt (Finset.mem_filter.mp hj).2⟩))]
  rfl

private theorem undeformedChartEvalHom_downPoly_arm2 (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) :
    undeformedChartEvalHom k c (downPoly k p (undeformedChartNonMainArm2 c)) =
      Ideal.Quotient.mk (Ideal.span {undeformedChartPoly k p c})
        (∏ r : ChartSigma2 p c, MvPolynomial.X (.inr (.inr r))) := by
  rw [downPoly_eq, map_prod]
  let s₂ := undeformedChartNonMainArm2 c
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin (p s₂) ↦ j.1 < c.cutIdx s₂)]
  have h1 :
      ∏ j ∈ Finset.univ.filter (fun j : Fin (p s₂) ↦ j.1 < c.cutIdx s₂),
          undeformedChartEvalHom k c (dVar k s₂ j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [dVar_eq, undeformedChartEvalHom, MvPolynomial.aeval_X]
    exact undeformedChartEvalArrow_of_mem k c ((Finset.mem_filter.mp hj).2)
  rw [h1, one_mul, map_prod]
  refine Finset.prod_bij (fun j hj ↦ ⟨j, le_of_not_gt (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg ChartSigma2.val h)
    (fun r _ ↦ ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_ge r.le_val⟩, rfl⟩)
    fun j hj ↦ ?_
  rw [dVar_eq, undeformedChartEvalHom, MvPolynomial.aeval_X,
    ← undeformedChartEvalArrow_varsEquiv k c
      (.inr (.inr ⟨j, le_of_not_gt (Finset.mem_filter.mp hj).2⟩))]
  rfl

private theorem undeformedChartEvalHom_canonicalRelPoly (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (c : ChartIndex p) :
    undeformedChartEvalHom k c (canonicalRelPoly k p) = 0 := by
  rw [canonicalRelPoly_def, map_add, map_sub]
  have hmain := undeformedChartEvalHom_downPoly_mainArm k c
  have harm1 := undeformedChartEvalHom_downPoly_arm1 k c
  have harm2 := undeformedChartEvalHom_downPoly_arm2 k c
  have hzero :
      Ideal.Quotient.mk (Ideal.span {undeformedChartPoly k p c})
          (MvPolynomial.C (undeformedChartC0 k c) +
            MvPolynomial.C (undeformedChartC1 k c) *
              (∏ r : ChartSigma1 p c, MvPolynomial.X (.inr (.inl r))) +
            MvPolynomial.C (undeformedChartC2 k c) *
              (∏ r : ChartSigma2 p c, MvPolynomial.X (.inr (.inr r)))) =
        0 := by
    rw [← hypersurfacePoly_def, ← undeformedChartPoly_def]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  cases c with
  | chart1 i j =>
    simp only [ChartIndex.mainArm_chart1, undeformedChartNonMainArm1,
      undeformedChartNonMainArm2] at hmain harm1 harm2
    rw [hmain, harm1, harm2, ← hzero]
    simp only [undeformedChartC0, undeformedChartC1, undeformedChartC2, map_add, map_mul,
      map_neg, map_one]
    ring
  | chart2 i j =>
    simp only [ChartIndex.mainArm_chart2, undeformedChartNonMainArm1,
      undeformedChartNonMainArm2] at hmain harm1 harm2
    rw [hmain, harm1, harm2, ← hzero]
    simp only [undeformedChartC0, undeformedChartC1, undeformedChartC2, map_add, map_mul,
      map_neg, map_one]
    ring
  | chart3 i j =>
    simp only [ChartIndex.mainArm_chart3, undeformedChartNonMainArm1,
      undeformedChartNonMainArm2] at hmain harm1 harm2
    rw [hmain, harm1, harm2, ← hzero]
    simp only [undeformedChartC0, undeformedChartC1, undeformedChartC2, map_add, map_mul,
      map_neg, map_one]
    ring

private theorem undeformedChartEvalHom_chartTreeVertexPoly (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) (v : StarVertex p) :
    undeformedChartEvalHom k c (chartTreeVertexPoly k p hp c v) = 1 := by
  cases v with
  | top => rw [chartTreeVertexPoly_top, map_one]
  | bot => rw [chartTreeVertexPoly_bot]; exact undeformedChartEvalHom_downPoly_mainArm k c
  | arm s m =>
    by_cases hm : m.1 < c.cutIdx s
    · rw [chartTreeVertexPoly_arm_of_lt k p hp c s m hm, map_prod]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      rw [dVar_eq, undeformedChartEvalHom, MvPolynomial.aeval_X]
      exact undeformedChartEvalArrow_of_mem k c (by
        rw [mem_chartTreeArrows_inl]; have := (Finset.mem_filter.mp hr).2; omega)
    · rw [chartTreeVertexPoly_arm_of_le k p hp c s m (le_of_not_gt hm), map_mul,
        undeformedChartEvalHom_downPoly_mainArm k c, one_mul, map_prod]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      rw [uVar_eq, undeformedChartEvalHom, MvPolynomial.aeval_X]
      exact undeformedChartEvalArrow_of_mem k c (by
        rw [mem_chartTreeArrows_inr]; have := (Finset.mem_filter.mp hr).2; omega)

private theorem undeformedChartEvalHom_chartSectionPoly (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    undeformedChartEvalHom k c (chartSectionPoly k p hp c) = 1 := by
  rw [chartSectionPoly_def, map_prod]
  exact Finset.prod_eq_one fun v _ ↦ undeformedChartEvalHom_chartTreeVertexPoly k p hp c v

private theorem unit_pow_inv_val_eq_one {R : Type*} [CommRing R] {x : R} (hx : x = 1)
    {h : IsUnit x} (n : ℕ) : (((h.unit ^ n)⁻¹ : Rˣ) : R) = 1 := by
  rw [Units.val_eq_one, inv_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
    h.unit_spec, hx, one_pow]

private noncomputable def undeformedChartFwdEval (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    reconSemiInvRing k p hp →ₐ[k] undeformedChartRing k p c :=
  let ev1 : mathscrR k p →ₐ[k] undeformedChartRing k p c :=
    Ideal.Quotient.liftₐ _ (undeformedChartEvalHom k c) fun f hf ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      change undeformedChartEvalHom k c (canonicalRelPoly k p * q) = 0
      rw [map_mul (undeformedChartEvalHom k c), undeformedChartEvalHom_canonicalRelPoly, zero_mul]
  ev1.comp (reconSemiInvRing k p hp).val

private theorem undeformedChartFwdEval_chartSectionRecon (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    undeformedChartFwdEval k p hp c (chartSectionRecon k p hp c) = 1 :=
  undeformedChartEvalHom_chartSectionPoly k p hp c

private noncomputable def undeformedChartFwdHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    reconChartAway k p hp c →ₐ[k] undeformedChartRing k p c :=
  let ev2 := undeformedChartFwdEval k p hp c
  have hev2 : IsUnit (ev2 (chartSectionRecon k p hp c)) := by
    change IsUnit (undeformedChartEvalHom k c (chartSectionPoly k p hp c))
    rw [undeformedChartEvalHom_chartSectionPoly]
    exact isUnit_one
  { HomogeneousLocalization.Away.lift (reconSemiInvGrading k p hp) ev2.toRingHom hev2 with
    commutes' r := by
      change HomogeneousLocalization.Away.lift (reconSemiInvGrading k p hp) ev2.toRingHom hev2
          (algebraMap (↥(reconSemiInvGrading k p hp 0)) (reconChartAway k p hp c)
            (algebraMap k ↥(reconSemiInvGrading k p hp 0) r)) =
        algebraMap k (undeformedChartRing k p c) r
      rw [HomogeneousLocalization.Away.lift_algebraMap]
      exact ev2.commutes r }

private theorem reconNormArrow_prod_chartSigma1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (∏ r : ChartSigma1 p c,
        reconNormArrow k p hp c (undeformedChartVarsEquiv p c (.inr (.inl r))).1) =
      ∏ j : Fin (p (undeformedChartNonMainArm1 c)),
        reconNormArrow k p hp c (.inl ⟨undeformedChartNonMainArm1 c, j⟩) := by
  let s₁ := undeformedChartNonMainArm1 c
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin (p s₁) ↦ j.1 < c.cutIdx s₁)]
  have htree :
      ∏ j ∈ Finset.univ.filter (fun j : Fin (p s₁) ↦ j.1 < c.cutIdx s₁),
          reconNormArrow k p hp c (.inl ⟨s₁, j⟩) = 1 :=
    Finset.prod_eq_one fun j hj ↦
      reconNormArrow_of_mem_chartTreeArrows k p hp c ((Finset.mem_filter.mp hj).2)
  rw [htree, one_mul]
  refine Finset.prod_bij
    (fun j hj ↦ (⟨j, le_of_not_gt (Finset.mem_filter.mp hj).2⟩ : ChartSigma1 p c))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg ChartSigma1.val h)
    (fun r _ ↦ ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_ge r.le_val⟩, rfl⟩)
    fun _ _ ↦ rfl

private theorem reconNormArrow_prod_chartSigma2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (∏ r : ChartSigma2 p c,
        reconNormArrow k p hp c (undeformedChartVarsEquiv p c (.inr (.inr r))).1) =
      ∏ j : Fin (p (undeformedChartNonMainArm2 c)),
        reconNormArrow k p hp c (.inl ⟨undeformedChartNonMainArm2 c, j⟩) := by
  let s₂ := undeformedChartNonMainArm2 c
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin (p s₂) ↦ j.1 < c.cutIdx s₂)]
  have htree :
      ∏ j ∈ Finset.univ.filter (fun j : Fin (p s₂) ↦ j.1 < c.cutIdx s₂),
          reconNormArrow k p hp c (.inl ⟨s₂, j⟩) = 1 :=
    Finset.prod_eq_one fun j hj ↦
      reconNormArrow_of_mem_chartTreeArrows k p hp c ((Finset.mem_filter.mp hj).2)
  rw [htree, one_mul]
  refine Finset.prod_bij
    (fun j hj ↦ (⟨j, le_of_not_gt (Finset.mem_filter.mp hj).2⟩ : ChartSigma2 p c))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg ChartSigma2.val h)
    (fun r _ ↦ ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_ge r.le_val⟩, rfl⟩)
    fun _ _ ↦ rfl

private noncomputable def undeformedChartBwdPolyHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    MvPolynomial (ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) k →ₐ[k]
      reconChartAway k p hp c :=
  MvPolynomial.aeval fun v ↦ reconNormArrow k p hp c (undeformedChartVarsEquiv p c v).1

private theorem undeformedChartBwdPolyHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (x y : MvPolynomial (ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) k) :
    undeformedChartBwdPolyHom k p hp c (x + y) =
      undeformedChartBwdPolyHom k p hp c x + undeformedChartBwdPolyHom k p hp c y :=
  map_add (undeformedChartBwdPolyHom k p hp c) x y

private theorem undeformedChartBwdPolyHom_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (x y : MvPolynomial (ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) k) :
    undeformedChartBwdPolyHom k p hp c (x * y) =
      undeformedChartBwdPolyHom k p hp c x * undeformedChartBwdPolyHom k p hp c y :=
  map_mul (undeformedChartBwdPolyHom k p hp c) x y

private theorem undeformedChartBwdPolyHom_prod (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) k) :
    undeformedChartBwdPolyHom k p hp c (∏ i ∈ s, g i) =
      ∏ i ∈ s, undeformedChartBwdPolyHom k p hp c (g i) :=
  map_prod (undeformedChartBwdPolyHom k p hp c) g s

private theorem undeformedChartBwdPolyHom_C (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (r : k) :
    undeformedChartBwdPolyHom k p hp c (MvPolynomial.C r) =
      algebraMap k (reconChartAway k p hp c) r := MvPolynomial.aeval_C _ r

private theorem undeformedChartBwdPolyHom_X (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (v : ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) :
    undeformedChartBwdPolyHom k p hp c (MvPolynomial.X v) =
      reconNormArrow k p hp c (undeformedChartVarsEquiv p c v).1 := MvPolynomial.aeval_X _ v

private theorem reconChartAway_lin1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y z : reconChartAway k p hp c)
    (hcan : x - y + z = 0) (hx : x = 1) :
    (1 : reconChartAway k p hp c) + (-1 : reconChartAway k p hp c) * y +
      (1 : reconChartAway k p hp c) * z = 0 := by
  have hxy : (1 : reconChartAway k p hp c) - y + z = 0 := hx ▸ hcan
  exact (congrArg₂ (· + ·)
    (congrArg ((1 : reconChartAway k p hp c) + ·) (neg_one_mul y)) (one_mul z)).trans
    ((congrArg (· + z) (sub_eq_add_neg 1 y).symm).trans hxy)

private theorem reconChartAway_lin2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y z : reconChartAway k p hp c)
    (hcan : x - y + z = 0) (hy : y = 1) :
    (-1 : reconChartAway k p hp c) + (1 : reconChartAway k p hp c) * x +
      (1 : reconChartAway k p hp c) * z = 0 := by
  have hxy : x - (1 : reconChartAway k p hp c) + z = 0 := hy ▸ hcan
  have hcomm : (-1 : reconChartAway k p hp c) + x = x - 1 := by
    exact (add_comm (-1 : reconChartAway k p hp c) x).trans (sub_eq_add_neg x 1).symm
  exact (congrArg₂ (· + ·)
    (congrArg ((-1 : reconChartAway k p hp c) + ·) (one_mul x)) (one_mul z)).trans
    ((congrArg (· + z) hcomm).trans hxy)

private theorem reconChartAway_lin3 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y z : reconChartAway k p hp c)
    (hcan : x - y + z = 0) (hz : z = 1) :
    (1 : reconChartAway k p hp c) + (1 : reconChartAway k p hp c) * x +
      (-1 : reconChartAway k p hp c) * y = 0 := by
  have hxyz : x - y + (1 : reconChartAway k p hp c) = 0 := hz ▸ hcan
  have hcomm : (1 : reconChartAway k p hp c) + x + -y = x - y + 1 := by
    exact (add_assoc (1 : reconChartAway k p hp c) x (-y)).trans
      ((congrArg ((1 : reconChartAway k p hp c) + ·) (sub_eq_add_neg x y).symm).trans
        (add_comm 1 (x - y)))
  exact (congrArg₂ (· + ·)
    (congrArg ((1 : reconChartAway k p hp c) + ·) (one_mul x)) (neg_one_mul y)).trans
    (hcomm.trans hxyz)

private theorem undeformedChartBwdPolyHom_poly (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    undeformedChartBwdPolyHom k p hp c (undeformedChartPoly k p c) = 0 := by
  have hprod1 :
      undeformedChartBwdPolyHom k p hp c (∏ r : ChartSigma1 p c, MvPolynomial.X (.inr (.inl r))) =
        ∏ j : Fin (p (undeformedChartNonMainArm1 c)),
          reconNormArrow k p hp c (.inl ⟨undeformedChartNonMainArm1 c, j⟩) := by
    rw [undeformedChartBwdPolyHom_prod, Finset.prod_congr rfl fun (r : ChartSigma1 p c) _ ↦
      undeformedChartBwdPolyHom_X k p hp c (.inr (.inl r))]
    exact reconNormArrow_prod_chartSigma1 k p hp c
  have hprod2 :
      undeformedChartBwdPolyHom k p hp c (∏ r : ChartSigma2 p c, MvPolynomial.X (.inr (.inr r))) =
        ∏ j : Fin (p (undeformedChartNonMainArm2 c)),
          reconNormArrow k p hp c (.inl ⟨undeformedChartNonMainArm2 c, j⟩) := by
    rw [undeformedChartBwdPolyHom_prod, Finset.prod_congr rfl fun (r : ChartSigma2 p c) _ ↦
      undeformedChartBwdPolyHom_X k p hp c (.inr (.inr r))]
    exact reconNormArrow_prod_chartSigma2 k p hp c
  have hcan := reconNormArrow_canonicalRel k p hp c
  have hmain := reconNormArrow_downProd_mainArm k p hp c
  change undeformedChartBwdPolyHom k p hp c (undeformedChartPoly k p c) = 0
  rw [undeformedChartPoly_def, hypersurfacePoly_def, undeformedChartBwdPolyHom_add,
    undeformedChartBwdPolyHom_add, undeformedChartBwdPolyHom_mul, undeformedChartBwdPolyHom_mul,
    undeformedChartBwdPolyHom_C, undeformedChartBwdPolyHom_C, undeformedChartBwdPolyHom_C,
    hprod1, hprod2]
  have halg1 : algebraMap k (reconChartAway k p hp c) 1 = 1 :=
    (algebraMap k (reconChartAway k p hp c)).map_one
  have halgn1 : algebraMap k (reconChartAway k p hp c) (-1) = -1 :=
    ((algebraMap k (reconChartAway k p hp c)).map_neg (1 : k)).trans
      (congrArg Neg.neg halg1)
  cases c with
  | chart1 i j =>
    simp only [ChartIndex.mainArm_chart1, undeformedChartNonMainArm1, undeformedChartNonMainArm2,
      undeformedChartC0, undeformedChartC1, undeformedChartC2, halg1, halgn1] at hmain ⊢
    exact reconChartAway_lin1 k p hp _ _ _ _ hcan hmain
  | chart2 i j =>
    simp only [ChartIndex.mainArm_chart2, undeformedChartNonMainArm1, undeformedChartNonMainArm2,
      undeformedChartC0, undeformedChartC1, undeformedChartC2, halg1, halgn1] at hmain ⊢
    exact reconChartAway_lin2 k p hp _ _ _ _ hcan hmain
  | chart3 i j =>
    simp only [ChartIndex.mainArm_chart3, undeformedChartNonMainArm1, undeformedChartNonMainArm2,
      undeformedChartC0, undeformedChartC1, undeformedChartC2, halg1, halgn1] at hmain ⊢
    exact reconChartAway_lin3 k p hp _ _ _ _ hcan hmain

private noncomputable def undeformedChartBwdHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    undeformedChartRing k p c →ₐ[k] reconChartAway k p hp c :=
  Ideal.Quotient.liftₐ _ (undeformedChartBwdPolyHom k p hp c) fun f hf ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    change undeformedChartBwdPolyHom k p hp c (undeformedChartPoly k p c * q) = 0
    rw [undeformedChartBwdPolyHom_mul, undeformedChartBwdPolyHom_poly, zero_mul]

private theorem undeformedChartBwdHom_mk_X (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (v : ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) :
    undeformedChartBwdHom k p hp c (Ideal.Quotient.mk _ (MvPolynomial.X v)) =
      reconNormArrow k p hp c (undeformedChartVarsEquiv p c v).1 :=
  MvPolynomial.aeval_X _ v

private theorem undeformedChartFwdHom_reconNormArrow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (v : ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) :
    undeformedChartFwdHom k p hp c
        (reconNormArrow k p hp c (undeformedChartVarsEquiv p c v).1) =
      Ideal.Quotient.mk _ (MvPolynomial.X v) := by
  rw [reconNormArrow_def]
  change HomogeneousLocalization.Away.lift (reconSemiInvGrading k p hp)
      (undeformedChartFwdEval k p hp c).toRingHom _ _ = _
  rw [HomogeneousLocalization.Away.lift_mk]
  have heval :
      undeformedChartEvalHom k c
          (chartTreeVertexPoly k p hp c
              (doubledArrowTail p (undeformedChartVarsEquiv p c v).1) *
            MvPolynomial.X (undeformedChartVarsEquiv p c v).1 *
            undeformedChartCofactor k p hp c
              (doubledArrowHead p (undeformedChartVarsEquiv p c v).1)) =
        Ideal.Quotient.mk _ (MvPolynomial.X v) := by
    have hcof :
        undeformedChartEvalHom k c
            (undeformedChartCofactor k p hp c
              (doubledArrowHead p (undeformedChartVarsEquiv p c v).1)) = 1 := by
      rw [undeformedChartCofactor_def, map_prod (undeformedChartEvalHom k c)]
      exact Finset.prod_eq_one fun w _ ↦ undeformedChartEvalHom_chartTreeVertexPoly k p hp c w
    rw [map_mul (undeformedChartEvalHom k c), map_mul (undeformedChartEvalHom k c),
      undeformedChartEvalHom_chartTreeVertexPoly, hcof, one_mul, mul_one,
      undeformedChartEvalHom, MvPolynomial.aeval_X, undeformedChartEvalArrow_varsEquiv]
  change undeformedChartEvalHom k c _ * _ = _
  rw [unit_pow_inv_val_eq_one (undeformedChartFwdEval_chartSectionRecon k p hp c) 1, mul_one, heval]

private theorem undeformedChart_rightInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (undeformedChartFwdHom k p hp c).comp (undeformedChartBwdHom k p hp c) =
      AlgHom.id k (undeformedChartRing k p c) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro v
  dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
  change (undeformedChartFwdHom k p hp c)
      ((undeformedChartBwdHom k p hp c) (Ideal.Quotient.mk _ (MvPolynomial.X v))) =
    Ideal.Quotient.mk _ (MvPolynomial.X v)
  rw [undeformedChartBwdHom_mk_X, undeformedChartFwdHom_reconNormArrow]

private theorem undeformedChartFwdHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y : reconChartAway k p hp c) :
    undeformedChartFwdHom k p hp c (x + y) =
      undeformedChartFwdHom k p hp c x + undeformedChartFwdHom k p hp c y :=
  map_add (undeformedChartFwdHom k p hp c) x y

private theorem undeformedChartBwdHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y : undeformedChartRing k p c) :
    undeformedChartBwdHom k p hp c (x + y) =
      undeformedChartBwdHom k p hp c x + undeformedChartBwdHom k p hp c y :=
  map_add (undeformedChartBwdHom k p hp c) x y

private theorem undeformedChartBwdHom_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y : undeformedChartRing k p c) :
    undeformedChartBwdHom k p hp c (x * y) =
      undeformedChartBwdHom k p hp c x * undeformedChartBwdHom k p hp c y :=
  map_mul (undeformedChartBwdHom k p hp c) x y

private theorem undeformedChartBwdHom_pow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x : undeformedChartRing k p c) (m : ℕ) :
    undeformedChartBwdHom k p hp c (x ^ m) = undeformedChartBwdHom k p hp c x ^ m :=
  map_pow (undeformedChartBwdHom k p hp c) x m

private theorem undeformedChartBwdHom_prod (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) {ι : Type} (s : Finset ι)
    (g : ι → undeformedChartRing k p c) :
    undeformedChartBwdHom k p hp c (∏ i ∈ s, g i) =
      ∏ i ∈ s, undeformedChartBwdHom k p hp c (g i) :=
  map_prod (undeformedChartBwdHom k p hp c) g s

private noncomputable def reconChartAwayMk (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    reconChartAway k p hp c :=
  HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
    (chartSectionRecon_mem_one k p hp c) n (reconSemiInvMk k hp hP)
    (by rw [smul_eq_mul, mul_one]; exact reconSemiInvMk_mem k hp hP)

private theorem undeformedChartFwdHom_reconChartAwayMk (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    undeformedChartFwdHom k p hp c (reconChartAwayMk k p hp c n P hP) =
      undeformedChartEvalHom k c P := by
  rw [reconChartAwayMk]
  change HomogeneousLocalization.Away.lift (reconSemiInvGrading k p hp)
      (undeformedChartFwdEval k p hp c).toRingHom _ _ = _
  rw [HomogeneousLocalization.Away.lift_mk]
  change undeformedChartEvalHom k c P * _ = _
  rw [unit_pow_inv_val_eq_one (undeformedChartFwdEval_chartSectionRecon k p hp c) n, mul_one]

private theorem reconChartAway_smul_mk_monomial (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (d : DoubledArrow p →₀ ℕ) (r : k)
    (hmon1 : (MvPolynomial.monomial d (1 : k) : repCoordRing k p).IsWeightedHomogeneous
      (arrowWeight p) ((n • 1) • kingWeight p))
    (hmonR : (MvPolynomial.monomial d r : repCoordRing k p).IsWeightedHomogeneous
      (arrowWeight p) (n • kingWeight p)) :
    algebraMap k (reconChartAway k p hp c) r *
        HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
          (chartSectionRecon_mem_one k p hp c) n
          (reconSemiInvMk k hp hmon1) (reconSemiInvMk_mem k hp hmon1) =
      reconChartAwayMk k p hp c n (MvPolynomial.monomial d r : repCoordRing k p) hmonR := by
  apply HomogeneousLocalization.val_injective
  rw [reconChartAwayMk]
  refine (HomogeneousLocalization.val_mul _ _).trans ?_
  refine (congrArg₂ (· * ·) (HomogeneousLocalization.val_algebraMap _ _ r)
    (HomogeneousLocalization.Away.val_mk _ _ _ _ _)).trans ?_
  refine ((HomogeneousLocalization.Away.val_mk _ _ _ _ _).trans ?_).symm
  rw [IsScalarTower.algebraMap_apply k (reconSemiInvRing k p hp)
      (Localization (Submonoid.powers (chartSectionRecon k p hp c))),
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  congr 1; apply Subtype.ext
  rw [Subalgebra.coe_mul, reconSemiInvMk_val, reconSemiInvMk_val,
    show (algebraMap k (reconSemiInvRing k p hp) r : mathscrR k p) =
      mathscrRMk k p (MvPolynomial.C r) from ((mathscrRMk k p).commutes r).symm,
    ← map_mul (mathscrRMk k p), MvPolynomial.C_mul_monomial, mul_one]

private theorem undeformedChart_bwd_fwd_monomial (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (d : DoubledArrow p →₀ ℕ) (r : k)
    (hd : Finsupp.weight (arrowWeight p) d = n • kingWeight p)
    (hmonR : (MvPolynomial.monomial d r : repCoordRing k p).IsWeightedHomogeneous
      (arrowWeight p) (n • kingWeight p)) :
    undeformedChartBwdHom k p hp c
        (undeformedChartFwdHom k p hp c
          (reconChartAwayMk k p hp c n (MvPolynomial.monomial d r : repCoordRing k p) hmonR)) =
      reconChartAwayMk k p hp c n (MvPolynomial.monomial d r : repCoordRing k p) hmonR := by
  have h1 := undeformedChartFwdHom_reconChartAwayMk k p hp c n
    (MvPolynomial.monomial d r : repCoordRing k p) hmonR
  have hmon : (MvPolynomial.monomial d r : repCoordRing k p) =
      MvPolynomial.C r * ∏ e ∈ d.support, MvPolynomial.X e ^ d e := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  refine (congrArg (undeformedChartBwdHom k p hp c) h1).trans ?_
  have hbwd :
      ∏ e ∈ d.support,
          undeformedChartBwdHom k p hp c
            (undeformedChartEvalHom k c (MvPolynomial.X e ^ d e)) =
        d.prod fun e m ↦ reconNormArrow k p hp c e ^ m := by
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [map_pow (undeformedChartEvalHom k c), undeformedChartBwdHom_pow,
      undeformedChartEvalHom, MvPolynomial.aeval_X]
    congr 1
    by_cases he : e ∈ chartTreeArrows p c
    · rw [undeformedChartEvalArrow_of_mem k c he, map_one (undeformedChartBwdHom k p hp c),
        reconNormArrow_of_mem_chartTreeArrows k p hp c he]
    · rw [undeformedChartEvalArrow_of_notMem k c he, undeformedChartBwdHom_mk_X,
        Equiv.apply_symm_apply]
  have hleft :
      undeformedChartBwdHom k p hp c (undeformedChartEvalHom k c (MvPolynomial.C r)) =
        algebraMap k (reconChartAway k p hp c) r :=
    (congrArg (undeformedChartBwdHom k p hp c) (MvPolynomial.aeval_C _ r)).trans
      ((undeformedChartBwdHom k p hp c).commutes r)
  have hright :
      undeformedChartBwdHom k p hp c
          (undeformedChartEvalHom k c (∏ e ∈ d.support, MvPolynomial.X e ^ d e)) =
        HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
          (chartSectionRecon_mem_one k p hp c) n
          (reconSemiInvMk k hp (MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) d 1
            (by rw [smul_eq_mul, mul_one]; exact hd)))
          (reconSemiInvMk_mem k hp _) :=
    (congrArg (undeformedChartBwdHom k p hp c)
      (map_prod (undeformedChartEvalHom k c) (fun e ↦ MvPolynomial.X e ^ d e) d.support)).trans
      ((undeformedChartBwdHom_prod k p hp c d.support _).trans
        (hbwd.trans (reconNormArrow_prod_monomial k p hp c d n
          (by rw [monomialWeight_eq]; exact hd))))
  refine (congrArg (fun q ↦ undeformedChartBwdHom k p hp c (undeformedChartEvalHom k c q))
    hmon).trans ?_
  refine ((congrArg (undeformedChartBwdHom k p hp c)
    (map_mul (undeformedChartEvalHom k c) _ _)).trans
    (undeformedChartBwdHom_mul k p hp c _ _)).trans ?_
  exact (congrArg₂ (· * ·) hleft hright).trans
    (reconChartAway_smul_mk_monomial k p hp c n d r _ hmonR)

private theorem undeformedChart_bwd_fwd_mk (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    undeformedChartBwdHom k p hp c
        (undeformedChartFwdHom k p hp c (reconChartAwayMk k p hp c n P hP)) =
      reconChartAwayMk k p hp c n P hP := by
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    have hzero :
        reconChartAwayMk k p hp c n 0
          (MvPolynomial.isWeightedHomogeneous_zero k (arrowWeight p) (n • kingWeight p)) = 0 := by
      apply HomogeneousLocalization.val_injective
      rw [reconChartAwayMk, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero]
      have h0 :
          reconSemiInvMk k hp (MvPolynomial.isWeightedHomogeneous_zero k (arrowWeight p)
            (n • kingWeight p)) = 0 := by apply Subtype.ext; simp
      rw [h0, Localization.mk_zero]
    rw [hzero, map_zero (undeformedChartFwdHom k p hp c), map_zero (undeformedChartBwdHom k p hp c)]
  | add f g hf hg ihf ihg =>
    have hadd :
        reconChartAwayMk k p hp c n (f + g) (hf.add hg) =
          reconChartAwayMk k p hp c n f hf + reconChartAwayMk k p hp c n g hg := by
      have hnum :
          reconSemiInvMk k hp (hf.add hg) = reconSemiInvMk k hp hf + reconSemiInvMk k hp hg := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, reconSemiInvMk_val, map_add (mathscrRMk k p)]
      apply HomogeneousLocalization.val_injective
      rw [reconChartAwayMk, reconChartAwayMk, reconChartAwayMk, HomogeneousLocalization.val_add,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, Localization.add_mk_self, hnum]
    rw [hadd, undeformedChartFwdHom_add, undeformedChartBwdHom_add, ihf, ihg]
  | monomial d r hd => exact undeformedChart_bwd_fwd_monomial k p hp c n d r hd _

private theorem undeformedChart_leftInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (undeformedChartBwdHom k p hp c).comp (undeformedChartFwdHom k p hp c) =
      AlgHom.id k (reconChartAway k p hp c) := by
  apply AlgHom.ext
  intro x
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reconSemiInvGrading k p hp)
      (chartSectionRecon_mem_one k p hp c) x
  dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
  have ha' : a ∈ reconSemiInvGrading k p hp n := by simpa only [smul_eq_mul, mul_one] using ha
  obtain ⟨P, hP, hPeq⟩ := (mem_mathscrRGrading_iff k).mp ha'
  have hmk :
      HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
          (chartSectionRecon_mem_one k p hp c) n a ha =
        reconChartAwayMk k p hp c n P hP := by
    apply HomogeneousLocalization.val_injective
    rw [reconChartAwayMk, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
    congr 1; exact Subtype.ext hPeq.symm
  rw [hmk]
  exact undeformedChart_bwd_fwd_mk k p hp c n P hP

/-- The standard affine chart coordinate ring `reconChartAway k p hp c` is isomorphic as a
`k`-algebra to the affine hypersurface coordinate ring `undeformedChartRing k p c`. -/
noncomputable def prop_hypersurfaces_chartEquiv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    reconChartAway k p hp c ≃ₐ[k] undeformedChartRing k p c :=
  AlgEquiv.ofAlgHom (undeformedChartFwdHom k p hp c) (undeformedChartBwdHom k p hp c)
    (undeformedChart_rightInv k p hp c) (undeformedChart_leftInv k p hp c)

/-- Under `prop_hypersurfaces_chartEquiv`, each non-tree normalized arrow maps to the
corresponding hypersurface generator `X v`. -/
@[simp] theorem prop_hypersurfaces_chartEquiv_reconNormArrow (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (v : ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) :
    prop_hypersurfaces_chartEquiv k p hp c
        (reconNormArrow k p hp c (undeformedChartVarsEquiv p c v).1) =
      Ideal.Quotient.mk _ (MvPolynomial.X v) :=
  undeformedChartFwdHom_reconNormArrow k p hp c v

/-- Under `(prop_hypersurfaces_chartEquiv k p hp c).symm`, each generator `X v` maps to the
corresponding normalized arrow `reconNormArrow`. -/
@[simp] theorem prop_hypersurfaces_chartEquiv_symm_mk_X (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (v : ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) :
    (prop_hypersurfaces_chartEquiv k p hp c).symm (Ideal.Quotient.mk _ (MvPolynomial.X v)) =
      reconNormArrow k p hp c (undeformedChartVarsEquiv p c v).1 :=
  undeformedChartBwdHom_mk_X k p hp c v

end HypersurfaceCharts

/-! ### Smoothness of Charts and `moduliRecon` -/

section Smoothness

/-- Each standard affine chart coordinate ring `reconChartAway k p hp c` is smooth as a
`k`-algebra. -/
theorem algebraSmooth_reconChartAway (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    Algebra.Smooth k (reconChartAway k p hp c) := by
  have : Algebra.Smooth k (undeformedChartRing k p c) :=
    hypersurfacePoly_algebraSmooth k _ _ _ _ _ _ (isUnit_undeformedChartC0 k c)
  exact Algebra.Smooth.of_equiv (prop_hypersurfaces_chartEquiv k p hp c).symm

/-- Each standard affine chart `Spec (reconChartAway k p hp c) ⟶ Spec k` is smooth of relative
dimension `p 0 + p 1 + p 2 + 1`. -/
theorem smoothOfRelativeDimension_reconChartAway (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    SmoothOfRelativeDimension (p 0 + p 1 + p 2 + 1)
      (Spec.map (CommRingCat.ofHom (algebraMap k (reconChartAway k p hp c)))) := by
  have hsmooth := hypersurfacePoly_smoothOfRelativeDimension k (ChartSigma0 p c)
    (ChartSigma1 p c) (ChartSigma2 p c) (undeformedChartC0 k c) (undeformedChartC1 k c)
    (undeformedChartC2 k c) (isUnit_undeformedChartC0 k c)
  have hdim : Fintype.card (ChartSigma0 p c ⊕ ChartSigma1 p c ⊕ ChartSigma2 p c) - 1 =
      p 0 + p 1 + p 2 + 1 := by rw [card_undeformedChartVars]; omega
  rw [hdim] at hsmooth
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} (p 0 + p 1 + p 2 + 1))]
    at hsmooth ⊢
  let e := (prop_hypersurfaces_chartEquiv k p hp c).symm
  rw [← show e.toRingHom.comp (algebraMap k (undeformedChartRing k p c)) =
    algebraMap k (reconChartAway k p hp c) from RingHom.ext fun r ↦ e.commutes r]
  exact (HasRingHomProperty.isLocal_ringHomProperty
    (@SmoothOfRelativeDimension.{u} (p 0 + p 1 + p 2 + 1))).respectsIso.1 _ e.toRingEquiv hsmooth

/-- The undeformed GIT moduli scheme `moduliRecon k p hp` is smooth over `Spec k` of relative
dimension `p 0 + p 1 + p 2 + 1`. -/
theorem cor_moduliRecon_smoothOfRelativeDimension (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    SmoothOfRelativeDimension (p 0 + p 1 + p 2 + 1)
      (Proj.toSpecCoeff (reconSemiInvGrading k p hp)) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} (p 0 + p 1 + p 2 + 1)) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{u} (p 0 + p 1 + p 2 + 1))
    (fun c ↦ chartOpenRecon k p hp c) (lemma_cover_moduliRecon k p hp) fun c ↦ ?_
  rw [chartOpenRecon_def]
  have hι : (Proj.basicOpen (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)).ι =
      (Proj.basicOpenIsoSpec (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)
          (chartSectionRecon_mem_one k p hp c) one_pos).hom ≫
        Proj.awayι (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)
          (chartSectionRecon_mem_one k p hp c) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [hι, Category.assoc, Proj.awayι_toSpecCoeff]
  exact HasRingHomProperty.comp_of_isOpenImmersion
    (@SmoothOfRelativeDimension.{u} (p 0 + p 1 + p 2 + 1)) _ _
    (smoothOfRelativeDimension_reconChartAway k p hp c)

/-- The undeformed GIT moduli scheme `moduliRecon k p hp` is smooth over `Spec k`. -/
theorem cor_moduliRecon_smooth (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    Smooth (Proj.toSpecCoeff (reconSemiInvGrading k p hp)) :=
  have := cor_moduliRecon_smoothOfRelativeDimension k p hp
  SmoothOfRelativeDimension.smooth (p 0 + p 1 + p 2 + 1) _

end Smoothness

end Papers.arxiv_2309_02982
