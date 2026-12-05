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

public import Papers.arxiv_2309_02982.InvariantRing
public import Papers.arxiv_2309_02982.JacobianLemmas
public import Papers.arxiv_2309_02982.KingModuli
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Deformed Chart Model Rings and Forward Quiver Evaluation

Defines the explicit 4-variable 2-relator affine surface chart coordinate rings
`deformedChartModelRing R p γ c` and the forward quiver evaluation homomorphisms
`deformedChartEvalRep` / `deformedChartEvalMathscrR` for any commutative base ring `R` and
parameter tuple `γ : DeformParams R p` (`arXiv:2309.02982`, Proposition 3.8 & §4), under standard
Lean axioms.

## Main declarations

* `deformedArmPrefixSum`, `deformedChartArm1`, `deformedChartArm2`, `deformedChartCut1`,
  `deformedChartCut2`, `deformedChartC0`, `deformedChartC1`, `deformedChartC2`,
  `deformedChartDegN`, `deformedChartDegM`, `deformedChartAlpha0`, `deformedChartAlpha`,
  `deformedChartBeta`: unified chart parameters across all three chart families.
* `deformedChartIdeal`, `deformedChartModelRing`, `deformedChartAway`, `deformedChartX`:
  4-variable 2-relator chart coordinate rings and their coordinate generators.
* `deformedChartTwoCycleZeroVal`, `deformedChartTwoCycleVal`, `deformedChartArrowVal`,
  `deformedChartEvalRep`, `deformedChartEvalMathscrR`,
  `deformedChartEvalMathscrR_universal_piToMathscrR`: forward evaluation homomorphisms and their
  relations, including compatibility with `piToMathscrR` over `DeltaCoordRing k p`.

## Source correspondence

Compiled `DEFORMATIONS_AND_SIMULTANEOUS_RESOLUTION_OF_DETERMINANTAL_SURFACES.tex`
(`arXiv:2309.02982v2`):
* `\label{modulicoverDeformed}` (Proposition 3.8, model rings & forward evaluation):
  `deformedChartModelRing`, `deformedChartEvalRep`, `deformedChartEvalMathscrR`.
-/

namespace Papers.arxiv_2309_02982

open HomogeneousLocalization

universe u

section LocalUnfoldAPI

private theorem dVar_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3)
    (j : Fin (p s)) : dVar k s j = MvPolynomial.X (.inl ⟨s, j⟩) := rfl
private theorem uVar_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3)
    (j : Fin (p s)) : uVar k s j = MvPolynomial.X (.inr ⟨s, j⟩) := rfl
private theorem twoCycle_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3)
    (j : Fin (p s)) : twoCycle k s j = dVar k s j * uVar k s j := rfl
private theorem downPoly_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) :
    downPoly k p s = ∏ j : Fin (p s), dVar k s j := rfl

end LocalUnfoldAPI

/-! ### Unified Deformed Chart Parameters and Model Rings -/

@[expose] public section ChartParams

/-- Prefix sum `∑ l < n, γ_{s, l}` of interior deformation parameters along arm `s`, truncated
to `0` beyond `p s - 1`. -/
def deformedArmPrefixSum (R : Type u) [CommRing R] {p : Fin 3 → ℕ} (γ : DeformParams R p)
    (s : Fin 3) (n : ℕ) : R :=
  ∑ l : Fin n, if h : l.1 < p s - 1 then γ.arm s ⟨l.1, h⟩ else 0

/-- At `0`, `deformedArmPrefixSum` vanishes. -/
@[simp] theorem deformedArmPrefixSum_zero (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (s : Fin 3) : deformedArmPrefixSum R γ s 0 = 0 := by
  simp [deformedArmPrefixSum]

/-- Successor recurrence for `deformedArmPrefixSum`. -/
theorem deformedArmPrefixSum_succ_of_lt (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (s : Fin 3) {n : ℕ} (hn : n < p s - 1) :
    deformedArmPrefixSum R γ s (n + 1) = deformedArmPrefixSum R γ s n + γ.arm s ⟨n, hn⟩ := by
  rw [deformedArmPrefixSum, Fin.sum_univ_castSucc, deformedArmPrefixSum]
  simp [hn]

/-- Full prefix sum at `p s - 1` equals the total arm parameter sum. -/
theorem deformedArmPrefixSum_last (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (s : Fin 3) :
    deformedArmPrefixSum R γ s (p s - 1) = ∑ i : Fin (p s - 1), γ.arm s i :=
  Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

/-- Difference of prefix sums above and below a cut equals the shifted window sum. -/
theorem deformedArmPrefixSum_add_sub (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (s : Fin 3) (cut : ℕ) (t : ℕ) (ht : cut + t < p s - 1) :
    deformedArmPrefixSum R γ s (cut + t + 1) - deformedArmPrefixSum R γ s cut =
      ∑ l : Fin (t + 1), γ.arm s ⟨cut + l.1, by omega⟩ := by
  induction t with
  | zero =>
    rw [add_zero, deformedArmPrefixSum_succ_of_lt R γ s ht, Fin.sum_univ_one]
    simp
  | succ t ih =>
    have ih' := ih (by omega)
    rw [show cut + (t + 1) + 1 = (cut + t + 1) + 1 by omega,
      deformedArmPrefixSum_succ_of_lt R γ s (by omega), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linear_combination ih'

/-- The first non-main arm associated to chart `c`, carrying the free pair `(X 0, X 1)`. -/
def deformedChartArm1 {p : Fin 3 → ℕ} : ChartIndex p → Fin 3
  | .chart1 _ _ => 1 | .chart2 _ _ => 0 | .chart3 _ _ => 1

/-- Value of `deformedChartArm1` on `ChartIndex.chart1`. -/
@[simp] theorem deformedChartArm1_chart1 {p : Fin 3 → ℕ} (i : Fin (p 1)) (j : Fin (p 2)) :
    deformedChartArm1 (.chart1 i j) = 1 := rfl

/-- Value of `deformedChartArm1` on `ChartIndex.chart2`. -/
@[simp] theorem deformedChartArm1_chart2 {p : Fin 3 → ℕ} (i : Fin (p 0)) (j : Fin (p 2)) :
    deformedChartArm1 (.chart2 i j) = 0 := rfl

/-- Value of `deformedChartArm1` on `ChartIndex.chart3`. -/
@[simp] theorem deformedChartArm1_chart3 {p : Fin 3 → ℕ} (i : Fin (p 0)) (j : Fin (p 1)) :
    deformedChartArm1 (.chart3 i j) = 1 := rfl

/-- The second non-main arm associated to chart `c`, carrying the free pair `(X 2, X 3)`. -/
def deformedChartArm2 {p : Fin 3 → ℕ} : ChartIndex p → Fin 3
  | .chart1 _ _ => 2 | .chart2 _ _ => 2 | .chart3 _ _ => 0

/-- Value of `deformedChartArm2` on `ChartIndex.chart1`. -/
@[simp] theorem deformedChartArm2_chart1 {p : Fin 3 → ℕ} (i : Fin (p 1)) (j : Fin (p 2)) :
    deformedChartArm2 (.chart1 i j) = 2 := rfl

/-- Value of `deformedChartArm2` on `ChartIndex.chart2`. -/
@[simp] theorem deformedChartArm2_chart2 {p : Fin 3 → ℕ} (i : Fin (p 0)) (j : Fin (p 2)) :
    deformedChartArm2 (.chart2 i j) = 2 := rfl

/-- Value of `deformedChartArm2` on `ChartIndex.chart3`. -/
@[simp] theorem deformedChartArm2_chart3 {p : Fin 3 → ℕ} (i : Fin (p 0)) (j : Fin (p 1)) :
    deformedChartArm2 (.chart3 i j) = 0 := rfl

/-- Cut index on `deformedChartArm1 c` for chart `c`. -/
def deformedChartCut1 {p : Fin 3 → ℕ} : (c : ChartIndex p) → Fin (p (deformedChartArm1 c))
  | .chart1 i _ => i | .chart2 i _ => i | .chart3 _ j => j

/-- Cut index on `deformedChartArm2 c` for chart `c`. -/
def deformedChartCut2 {p : Fin 3 → ℕ} : (c : ChartIndex p) → Fin (p (deformedChartArm2 c))
  | .chart1 _ j => j | .chart2 _ j => j | .chart3 i _ => i

/-- The two non-main arms of `c` are distinct. -/
theorem deformedChartArm1_ne_arm2 {p : Fin 3 → ℕ} (c : ChartIndex p) :
    deformedChartArm1 c ≠ deformedChartArm2 c := by
  cases c <;> simp

/-- `c.cutIdx` on `deformedChartArm1 c` equals `(deformedChartCut1 c).1`. -/
theorem deformedChartCut1_val {p : Fin 3 → ℕ} (c : ChartIndex p) :
    c.cutIdx (deformedChartArm1 c) = (deformedChartCut1 c).1 := by
  cases c <;> rfl

/-- `c.cutIdx` on `deformedChartArm2 c` equals `(deformedChartCut2 c).1`. -/
theorem deformedChartCut2_val {p : Fin 3 → ℕ} (c : ChartIndex p) :
    c.cutIdx (deformedChartArm2 c) = (deformedChartCut2 c).1 := by
  cases c <;> rfl

/-- Every arm `s : Fin 3` equals `c.mainArm`, `deformedChartArm1 c`, or `deformedChartArm2 c`. -/
theorem deformedChartArm_trichotomy {p : Fin 3 → ℕ} (c : ChartIndex p) (s : Fin 3) :
    s = c.mainArm ∨ s = deformedChartArm1 c ∨ s = deformedChartArm2 c := by
  cases c <;> fin_cases s <;> simp

/-- Constant coefficient `c₀` (`1` or `-1`) in the second relation of chart `c`. -/
def deformedChartC0 (R : Type u) [CommRing R] {p : Fin 3 → ℕ} (c : ChartIndex p) : R :=
  if c.mainArm = 1 then -1 else 1

/-- Value of `deformedChartC0` on `ChartIndex.chart1`. -/
@[simp] theorem deformedChartC0_chart1 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (i : Fin (p 1)) (j : Fin (p 2)) : deformedChartC0 R (.chart1 i j) = 1 := by
  simp [deformedChartC0]

/-- Value of `deformedChartC0` on `ChartIndex.chart2`. -/
@[simp] theorem deformedChartC0_chart2 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (i : Fin (p 0)) (j : Fin (p 2)) : deformedChartC0 R (.chart2 i j) = -1 := by
  simp [deformedChartC0]

/-- Value of `deformedChartC0` on `ChartIndex.chart3`. -/
@[simp] theorem deformedChartC0_chart3 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (i : Fin (p 0)) (j : Fin (p 1)) : deformedChartC0 R (.chart3 i j) = 1 := by
  simp [deformedChartC0]

/-- First product coefficient `c₁` (`1` or `-1`) in the second relation of chart `c`. -/
def deformedChartC1 (R : Type u) [CommRing R] {p : Fin 3 → ℕ} (c : ChartIndex p) : R :=
  if deformedChartArm1 c = 1 then -1 else 1

/-- Value of `deformedChartC1` on `ChartIndex.chart1`. -/
@[simp] theorem deformedChartC1_chart1 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (i : Fin (p 1)) (j : Fin (p 2)) : deformedChartC1 R (.chart1 i j) = -1 := by
  simp [deformedChartC1]

/-- Value of `deformedChartC1` on `ChartIndex.chart2`. -/
@[simp] theorem deformedChartC1_chart2 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (i : Fin (p 0)) (j : Fin (p 2)) : deformedChartC1 R (.chart2 i j) = 1 := by
  simp [deformedChartC1]

/-- Value of `deformedChartC1` on `ChartIndex.chart3`. -/
@[simp] theorem deformedChartC1_chart3 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (i : Fin (p 0)) (j : Fin (p 1)) : deformedChartC1 R (.chart3 i j) = -1 := by
  simp [deformedChartC1]

/-- Second product coefficient `c₂` (`1`) in the second relation of chart `c`. -/
def deformedChartC2 (R : Type u) [CommRing R] {p : Fin 3 → ℕ} (c : ChartIndex p) : R :=
  if deformedChartArm2 c = 1 then -1 else 1

/-- `deformedChartC0 R c` is always a unit (`±1`). -/
theorem deformedChartC0_isUnit (R : Type u) [CommRing R] {p : Fin 3 → ℕ} (c : ChartIndex p) :
    IsUnit (deformedChartC0 R c) := by
  rw [deformedChartC0]; split_ifs <;> simp

/-- `deformedChartC2 R c` is identically `1`. -/
@[simp] theorem deformedChartC2_eq_one (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (c : ChartIndex p) : deformedChartC2 R c = 1 := by
  cases c <;> simp [deformedChartC2]

/-- `deformedChartC2 R c` is always a unit. -/
theorem deformedChartC2_isUnit (R : Type u) [CommRing R] {p : Fin 3 → ℕ} (c : ChartIndex p) :
    IsUnit (deformedChartC2 R c) := by
  rw [deformedChartC2_eq_one]; exact isUnit_one

/-- Number of factors below the cut on `deformedChartArm1 c`. -/
def deformedChartDegN (p : Fin 3 → ℕ) (c : ChartIndex p) : ℕ :=
  p (deformedChartArm1 c) - 1 - (deformedChartCut1 c).1

/-- Number of factors below the cut on `deformedChartArm2 c`. -/
def deformedChartDegM (p : Fin 3 → ℕ) (c : ChartIndex p) : ℕ :=
  p (deformedChartArm2 c) - 1 - (deformedChartCut2 c).1

/-- Constant offset `α₀` in the first relation `X₀ X₁ - X₂ X₃ + α₀` on chart `c`. -/
def deformedChartAlpha0 {R : Type u} [CommRing R] {p : Fin 3 → ℕ} (γ : DeformParams R p)
    (c : ChartIndex p) : R :=
  deformedArmPrefixSum R γ (deformedChartArm1 c) (deformedChartCut1 c).1 -
    deformedArmPrefixSum R γ (deformedChartArm2 c) (deformedChartCut2 c).1 -
    match c with | .chart1 _ _ => γ.b | .chart2 _ _ => γ.b - γ.a | .chart3 _ _ => γ.a

/-- Explicit unfolding equation for `deformedChartAlpha0`. -/
theorem deformedChartAlpha0_def {R : Type u} [CommRing R] {p : Fin 3 → ℕ} (γ : DeformParams R p)
    (c : ChartIndex p) :
    deformedChartAlpha0 γ c =
      deformedArmPrefixSum R γ (deformedChartArm1 c) (deformedChartCut1 c).1 -
        deformedArmPrefixSum R γ (deformedChartArm2 c) (deformedChartCut2 c).1 -
        match c with | .chart1 _ _ => γ.b | .chart2 _ _ => γ.b - γ.a | .chart3 _ _ => γ.a := rfl

/-- Shift sequence `α` for the first arm product in `deformedChartRel2` on chart `c`. -/
def deformedChartAlpha {R : Type u} [CommRing R] {p : Fin 3 → ℕ} (γ : DeformParams R p)
    (c : ChartIndex p) (t : Fin (deformedChartDegN p c)) : R :=
  ∑ l : Fin (t.1 + 1),
    γ.arm (deformedChartArm1 c) ⟨(deformedChartCut1 c).1 + l.1, by
      have ht : t.1 < p (deformedChartArm1 c) - 1 - (deformedChartCut1 c).1 := t.isLt
      omega⟩

/-- Explicit prefix-sum decomposition of `deformedArmPrefixSum` at `(cut₁ + t + 1)` via
`deformedChartAlpha`. -/
theorem deformedArmPrefixSum_add_cut1_succ (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (t : Fin (deformedChartDegN p c)) :
    deformedArmPrefixSum R γ (deformedChartArm1 c) ((deformedChartCut1 c).1 + t.1 + 1) =
      deformedArmPrefixSum R γ (deformedChartArm1 c) (deformedChartCut1 c).1 +
        deformedChartAlpha γ c t := by
  have ht : t.1 < p (deformedChartArm1 c) - 1 - (deformedChartCut1 c).1 := t.isLt
  have hadd := deformedArmPrefixSum_add_sub R γ (deformedChartArm1 c)
    (deformedChartCut1 c).1 t.1 (by omega)
  dsimp only [deformedChartAlpha]
  linear_combination hadd

/-- Shift sequence `β` for the second arm product in `deformedChartRel2` on chart `c`. -/
def deformedChartBeta {R : Type u} [CommRing R] {p : Fin 3 → ℕ} (γ : DeformParams R p)
    (c : ChartIndex p) (t : Fin (deformedChartDegM p c)) : R :=
  ∑ l : Fin (t.1 + 1),
    γ.arm (deformedChartArm2 c) ⟨(deformedChartCut2 c).1 + l.1, by
      have ht : t.1 < p (deformedChartArm2 c) - 1 - (deformedChartCut2 c).1 := t.isLt
      omega⟩

/-- Explicit prefix-sum decomposition of `deformedArmPrefixSum` at `(cut₂ + t + 1)` via
`deformedChartBeta`. -/
theorem deformedArmPrefixSum_add_cut2_succ (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (t : Fin (deformedChartDegM p c)) :
    deformedArmPrefixSum R γ (deformedChartArm2 c) ((deformedChartCut2 c).1 + t.1 + 1) =
      deformedArmPrefixSum R γ (deformedChartArm2 c) (deformedChartCut2 c).1 +
        deformedChartBeta γ c t := by
  have ht : t.1 < p (deformedChartArm2 c) - 1 - (deformedChartCut2 c).1 := t.isLt
  have hadd := deformedArmPrefixSum_add_sub R γ (deformedChartArm2 c)
    (deformedChartCut2 c).1 t.1 (by omega)
  dsimp only [deformedChartBeta]
  linear_combination hadd

/-- Defining ideal of `deformedChartModelRing R p γ c` in `MvPolynomial (Fin 4) R`. -/
noncomputable def deformedChartIdeal (R : Type u) [CommRing R] (p : Fin 3 → ℕ)
    (γ : DeformParams R p) (c : ChartIndex p) : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span
    {deformedRel1 R (deformedChartAlpha0 γ c),
     deformedChartRel2 R (deformedChartC0 R c) (deformedChartC1 R c) (deformedChartC2 R c)
       (deformedChartDegN p c) (deformedChartDegM p c)
       (deformedChartAlpha γ c) (deformedChartBeta γ c)}

/-- Explicit 4-variable 2-relator affine coordinate ring modeling chart `c` of the deformed
moduli space over `R`. -/
noncomputable abbrev deformedChartModelRing (R : Type u) [CommRing R] (p : Fin 3 → ℕ)
    (γ : DeformParams R p) (c : ChartIndex p) : Type u :=
  MvPolynomial (Fin 4) R ⧸ deformedChartIdeal R p γ c

/-- Homogeneous localization coordinate ring `((deformedSemiInvRing k p hp γ)_{s_c})₀` of the
basic open chart `chartOpenDeformed k p hp γ c`. -/
noncomputable abbrev deformedChartAway (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) : Type u :=
  HomogeneousLocalization.Away (deformedSemiInvGrading k p hp γ) (chartSectionDeformed k p hp γ c)

/-- Coordinate generator `X i` in `deformedChartModelRing R p γ c`. -/
noncomputable def deformedChartX (R : Type u) [CommRing R] {p : Fin 3 → ℕ} (γ : DeformParams R p)
    (c : ChartIndex p) (i : Fin 4) : deformedChartModelRing R p γ c :=
  Ideal.Quotient.mk (deformedChartIdeal R p γ c) (MvPolynomial.X i)

/-- Distinguished arrow in `DoubledArrow p` corresponding to generator `X i` (`i : Fin 4`) on
chart `c`. -/
def deformedChartGenArrow {p : Fin 3 → ℕ} (c : ChartIndex p) : Fin 4 → DoubledArrow p
  | 0 => .inl ⟨deformedChartArm1 c, deformedChartCut1 c⟩
  | 1 => .inr ⟨deformedChartArm1 c, deformedChartCut1 c⟩
  | 2 => .inl ⟨deformedChartArm2 c, deformedChartCut2 c⟩
  | 3 => .inr ⟨deformedChartArm2 c, deformedChartCut2 c⟩

/-- Splitting a finite product over `Fin n` at a cut index `m` when factors strictly before `m`
equal `1`. -/
theorem prod_fin_split_cut {M : Type*} [CommMonoid M] {n : ℕ} (m : Fin n)
    (f : Fin n → M) (hlt : ∀ r : Fin n, r.1 < m.1 → f r = 1) :
    ∏ r : Fin n, f r =
      f m * ∏ t : Fin (n - 1 - m.1), f ⟨m.1 + t.1 + 1, by
        have ht := t.isLt; have hm := m.isLt; omega⟩ := by
  have heq : (Finset.univ : Finset (Fin n)) =
      insert m (Finset.univ.filter (fun r : Fin n ↦ m.1 < r.1)) ∪
        Finset.univ.filter (fun r : Fin n ↦ r.1 < m.1) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
      true_and, Fin.ext_iff, true_iff]
    omega
  rw [heq, Finset.prod_union]
  · rw [Finset.prod_eq_one (fun r hr ↦ hlt r (Finset.mem_filter.mp hr).2), mul_one,
      Finset.prod_insert (by simp)]
    congr 1
    refine Finset.prod_bij (fun r hr ↦ ⟨r.1 - (m.1 + 1), by
        have h := (Finset.mem_filter.mp hr).2; have hl := r.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun t _ ↦ ⟨⟨m.1 + t.1 + 1, by have ht := t.isLt; have hm := m.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun r hr ↦ by
        have hm := (Finset.mem_filter.mp hr).2
        congr 1; exact Fin.ext (by dsimp only; omega))
  · rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff] at hr₁ hr₂
    omega

end ChartParams

/-! ### Forward Evaluation on Deformed Chart Models -/

public section ForwardEval

private theorem deformedChartX_rel1 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartX R γ c 0 * deformedChartX R γ c 1 -
      deformedChartX R γ c 2 * deformedChartX R γ c 3 +
      algebraMap R (deformedChartModelRing R p γ c) (deformedChartAlpha0 γ c) = 0 := by
  have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr
    (Ideal.subset_span (Set.mem_insert _ _) :
      deformedRel1 R (deformedChartAlpha0 γ c) ∈ deformedChartIdeal R p γ c)
  rw [deformedRel1_def, map_add, map_sub, map_mul, map_mul, ← MvPolynomial.algebraMap_eq] at h0
  exact h0

private theorem deformedChartX_rel2 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) :
    algebraMap R (deformedChartModelRing R p γ c) (deformedChartC0 R c) +
      algebraMap R (deformedChartModelRing R p γ c) (deformedChartC1 R c) *
        (deformedChartX R γ c 0 *
          ∏ t : Fin (deformedChartDegN p c),
            (deformedChartX R γ c 0 * deformedChartX R γ c 1 -
              algebraMap R _ (deformedChartAlpha γ c t))) +
      algebraMap R (deformedChartModelRing R p γ c) (deformedChartC2 R c) *
        (deformedChartX R γ c 2 *
          ∏ t : Fin (deformedChartDegM p c),
            (deformedChartX R γ c 2 * deformedChartX R γ c 3 -
              algebraMap R _ (deformedChartBeta γ c t))) = 0 := by
  have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl) :
      deformedChartRel2 R (deformedChartC0 R c) (deformedChartC1 R c) (deformedChartC2 R c)
        (deformedChartDegN p c) (deformedChartDegM p c)
        (deformedChartAlpha γ c) (deformedChartBeta γ c) ∈ deformedChartIdeal R p γ c)
  change (Ideal.Quotient.mkₐ R (deformedChartIdeal R p γ c)) _ = 0 at h0
  rw [deformedChartRel2_def] at h0
  simp only [map_add, map_mul, map_prod, map_sub, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes] at h0
  exact h0

/-- Value of the top 2-cycle `d_{s,0} u_{s,0}` in `deformedChartModelRing R p γ c`. -/
@[expose] noncomputable def deformedChartTwoCycleZeroVal (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (s : Fin 3) : deformedChartModelRing R p γ c :=
  if s = deformedChartArm1 c then
    deformedChartX R γ c 0 * deformedChartX R γ c 1 +
      algebraMap R _ (deformedArmPrefixSum R γ (deformedChartArm1 c) (deformedChartCut1 c).1)
  else if s = deformedChartArm2 c then
    deformedChartX R γ c 2 * deformedChartX R γ c 3 +
      algebraMap R _ (deformedArmPrefixSum R γ (deformedChartArm2 c) (deformedChartCut2 c).1)
  else
    deformedChartX R γ c 0 * deformedChartX R γ c 1 +
      algebraMap R _ (deformedArmPrefixSum R γ (deformedChartArm1 c) (deformedChartCut1 c).1 +
        match c with | .chart1 _ _ => -γ.a | .chart2 _ _ => γ.a | .chart3 _ _ => -γ.b)

/-- Top 2-cycle value on the first non-main arm `deformedChartArm1 c`. -/
theorem deformedChartTwoCycleZeroVal_arm1 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartTwoCycleZeroVal R γ c (deformedChartArm1 c) =
      deformedChartX R γ c 0 * deformedChartX R γ c 1 +
        algebraMap R _ (deformedArmPrefixSum R γ (deformedChartArm1 c) (deformedChartCut1 c).1) :=
  ite_eq_left rfl

/-- Top 2-cycle value on the second non-main arm `deformedChartArm2 c`. -/
theorem deformedChartTwoCycleZeroVal_arm2 (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartTwoCycleZeroVal R γ c (deformedChartArm2 c) =
      deformedChartX R γ c 2 * deformedChartX R γ c 3 +
        algebraMap R _
          (deformedArmPrefixSum R γ (deformedChartArm2 c) (deformedChartCut2 c).1) := by
  rw [deformedChartTwoCycleZeroVal.eq_def,
    ite_eq_right (deformedChartArm1_ne_arm2 c).symm, ite_eq_left rfl]

/-- Top 2-cycle value on the main arm `c.mainArm`. -/
theorem deformedChartTwoCycleZeroVal_mainArm (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartTwoCycleZeroVal R γ c c.mainArm =
      deformedChartX R γ c 0 * deformedChartX R γ c 1 +
        algebraMap R _ (deformedArmPrefixSum R γ (deformedChartArm1 c) (deformedChartCut1 c).1 +
          match c with | .chart1 _ _ => -γ.a | .chart2 _ _ => γ.a | .chart3 _ _ => -γ.b) := by
  have h1 : c.mainArm ≠ deformedChartArm1 c := by cases c <;> simp
  have h2 : c.mainArm ≠ deformedChartArm2 c := by cases c <;> simp
  rw [deformedChartTwoCycleZeroVal.eq_def, ite_eq_right h1, ite_eq_right h2]

/-- Value of the `n`-th 2-cycle `d_{s,n} u_{s,n}` in `deformedChartModelRing R p γ c`. -/
@[expose] noncomputable def deformedChartTwoCycleVal (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (s : Fin 3) (n : ℕ) :
    deformedChartModelRing R p γ c :=
  deformedChartTwoCycleZeroVal R γ c s - algebraMap R _ (deformedArmPrefixSum R γ s n)

/-- At `n = 0`, `deformedChartTwoCycleVal` reduces to `deformedChartTwoCycleZeroVal`. -/
@[simp] theorem deformedChartTwoCycleVal_zero (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (s : Fin 3) :
    deformedChartTwoCycleVal R γ c s 0 = deformedChartTwoCycleZeroVal R γ c s := by
  simp [deformedChartTwoCycleVal]

/-- Difference of consecutive 2-cycle values along arm `s` equals `γ.arm s i`. -/
theorem deformedChartTwoCycleVal_sub_succ (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (s : Fin 3) (i : Fin (p s - 1)) :
    deformedChartTwoCycleVal R γ c s i.1 - deformedChartTwoCycleVal R γ c s (i.1 + 1) =
      algebraMap R _ (γ.arm s i) := by
  rw [deformedChartTwoCycleVal, deformedChartTwoCycleVal,
    deformedArmPrefixSum_succ_of_lt R γ s i.isLt, map_add]
  ring

/-- Top-vertex relation `v_{1,0} - v_{0,0} = γ.a` on `deformedChartModelRing`. -/
theorem deformedChartTwoCycleZeroVal_a (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartTwoCycleZeroVal R γ c 1 - deformedChartTwoCycleZeroVal R γ c 0 =
      algebraMap R _ γ.a := by
  have h1 := deformedChartX_rel1 R γ c
  cases c with
  | chart1 i j =>
    simp only [deformedChartTwoCycleZeroVal, deformedChartArm1, deformedChartArm2,
      deformedChartCut1, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, map_add, map_neg]
    ring
  | chart2 i j =>
    simp only [deformedChartTwoCycleZeroVal, deformedChartArm1, deformedChartArm2,
      deformedChartCut1, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, map_add]
    ring
  | chart3 i j =>
    simp only [deformedChartTwoCycleZeroVal, deformedChartArm1, deformedChartArm2,
      deformedChartCut1, deformedChartCut2, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    simp only [deformedChartAlpha0, deformedChartArm1, deformedChartArm2, deformedChartCut1,
      deformedChartCut2, map_sub] at h1
    linear_combination h1

/-- Top-vertex relation `v_{1,0} - v_{2,0} = γ.b` on `deformedChartModelRing`. -/
theorem deformedChartTwoCycleZeroVal_b (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartTwoCycleZeroVal R γ c 1 - deformedChartTwoCycleZeroVal R γ c 2 =
      algebraMap R _ γ.b := by
  have h1 := deformedChartX_rel1 R γ c
  cases c with
  | chart1 i j =>
    simp only [deformedChartTwoCycleZeroVal, deformedChartArm1, deformedChartArm2,
      deformedChartCut1, deformedChartCut2, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    simp only [deformedChartAlpha0, deformedChartArm1, deformedChartArm2, deformedChartCut1,
      deformedChartCut2, map_sub] at h1
    linear_combination h1
  | chart2 i j =>
    simp only [deformedChartTwoCycleZeroVal, deformedChartArm1, deformedChartArm2,
      deformedChartCut1, deformedChartCut2, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, map_add]
    simp only [deformedChartAlpha0, deformedChartArm1, deformedChartArm2, deformedChartCut1,
      deformedChartCut2, map_sub] at h1
    linear_combination h1
  | chart3 i j =>
    simp only [deformedChartTwoCycleZeroVal, deformedChartArm1, deformedChartArm2,
      deformedChartCut1, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide,
      ↓reduceIte, map_add, map_neg]
    ring

/-- Bottom-vertex relation `v_{0, p₀-1} - v_{1, p₁-1} = γ.A` on `deformedChartModelRing` when
`γ ∈ deltaSubspace R p`. -/
theorem deformedChartTwoCycleVal_A (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    {γ : DeformParams R p} (hγ : γ ∈ deltaSubspace R p) (c : ChartIndex p) :
    deformedChartTwoCycleVal R γ c 0 (p 0 - 1) - deformedChartTwoCycleVal R γ c 1 (p 1 - 1) =
      algebraMap R _ γ.A := by
  have ha := deformedChartTwoCycleZeroVal_a R γ c
  have h1 := ((mem_deltaSubspace_iff R p γ).mp hγ).1
  rw [deltaEqOne_apply] at h1
  have h1' := congrArg (algebraMap R (deformedChartModelRing R p γ c)) h1
  simp only [map_add, map_sub, map_zero, ← deformedArmPrefixSum_last] at h1'
  rw [deformedChartTwoCycleVal, deformedChartTwoCycleVal]
  linear_combination -ha - h1'

/-- Bottom-vertex relation `v_{2, p₂-1} - v_{1, p₁-1} = γ.B` on `deformedChartModelRing` when
`γ ∈ deltaSubspace R p`. -/
theorem deformedChartTwoCycleVal_B (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    {γ : DeformParams R p} (hγ : γ ∈ deltaSubspace R p) (c : ChartIndex p) :
    deformedChartTwoCycleVal R γ c 2 (p 2 - 1) - deformedChartTwoCycleVal R γ c 1 (p 1 - 1) =
      algebraMap R _ γ.B := by
  have hb := deformedChartTwoCycleZeroVal_b R γ c
  have h2 := ((mem_deltaSubspace_iff R p γ).mp hγ).2
  rw [deltaEqTwo_apply] at h2
  have h2' := congrArg (algebraMap R (deformedChartModelRing R p γ c)) h2
  simp only [map_add, map_sub, map_zero, ← deformedArmPrefixSum_last] at h2'
  rw [deformedChartTwoCycleVal, deformedChartTwoCycleVal]
  linear_combination -hb - h2'

/-- Evaluation of each quiver arrow in `deformedChartModelRing R p γ c`. -/
@[expose] noncomputable def deformedChartArrowVal (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) :
    DoubledArrow p → deformedChartModelRing R p γ c
  | .inl ⟨s, r⟩ =>
    if r.1 < c.cutIdx s then 1
    else if s = deformedChartArm1 c ∧ r.1 = (deformedChartCut1 c).1 then deformedChartX R γ c 0
    else if s = deformedChartArm2 c ∧ r.1 = (deformedChartCut2 c).1 then deformedChartX R γ c 2
    else deformedChartTwoCycleVal R γ c s r.1
  | .inr ⟨s, r⟩ =>
    if c.cutIdx s < r.1 then 1
    else if s = deformedChartArm1 c ∧ r.1 = (deformedChartCut1 c).1 then deformedChartX R γ c 1
    else if s = deformedChartArm2 c ∧ r.1 = (deformedChartCut2 c).1 then deformedChartX R γ c 3
    else deformedChartTwoCycleVal R γ c s r.1

/-- Tree arrows evaluate to `1` in `deformedChartModelRing R p γ c`. -/
theorem deformedChartArrowVal_tree (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) {e : DoubledArrow p}
    (he : e ∈ chartTreeArrows p c) : deformedChartArrowVal R γ c e = 1 := by
  rcases e with ⟨s, r⟩ | ⟨s, r⟩
  · rw [mem_chartTreeArrows_inl] at he; simp [deformedChartArrowVal, he]
  · rw [mem_chartTreeArrows_inr] at he; simp [deformedChartArrowVal, he]

/-- Distinguished generator arrows evaluate to `deformedChartX R γ c i`. -/
theorem deformedChartArrowVal_genArrow (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (i : Fin 4) :
    deformedChartArrowVal R γ c (deformedChartGenArrow c i) = deformedChartX R γ c i := by
  fin_cases i
  · simp [deformedChartGenArrow, deformedChartArrowVal, deformedChartCut1_val]
  · simp [deformedChartGenArrow, deformedChartArrowVal, deformedChartCut1_val]
  · simp [deformedChartGenArrow, deformedChartArrowVal, deformedChartCut2_val,
      (deformedChartArm1_ne_arm2 c).symm]
  · simp [deformedChartGenArrow, deformedChartArrowVal, deformedChartCut2_val,
      (deformedChartArm1_ne_arm2 c).symm]

/-- Each 2-cycle evaluates to `deformedChartTwoCycleVal R γ c s r.1`. -/
theorem deformedChartArrowVal_twoCycle (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s)) :
    deformedChartArrowVal R γ c (.inl ⟨s, r⟩) * deformedChartArrowVal R γ c (.inr ⟨s, r⟩) =
      deformedChartTwoCycleVal R γ c s r.1 := by
  rcases lt_trichotomy r.1 (c.cutIdx s) with hlt | heq | hgt
  · have h1 : ¬ (s = deformedChartArm1 c ∧ r.1 = (deformedChartCut1 c).1) := by
      rintro ⟨rfl, hr⟩; rw [deformedChartCut1_val] at hlt; omega
    have h2 : ¬ (s = deformedChartArm2 c ∧ r.1 = (deformedChartCut2 c).1) := by
      rintro ⟨rfl, hr⟩; rw [deformedChartCut2_val] at hlt; omega
    simp [deformedChartArrowVal, hlt, show ¬ c.cutIdx s < r.1 by omega, h1, h2]
  · have hsne : s ≠ c.mainArm := by
      rintro rfl; rw [ChartIndex.cutIdx_mainArm] at heq; exact absurd heq (Nat.ne_of_lt r.isLt)
    rcases deformedChartArm_trichotomy c s with rfl | rfl | rfl
    · exact (hsne rfl).elim
    · rw [deformedChartCut1_val] at heq
      simp only [deformedChartArrowVal, deformedChartCut1_val, heq, lt_irrefl, and_self,
        ↓reduceIte, deformedChartTwoCycleVal, deformedChartTwoCycleZeroVal]
      ring
    · rw [deformedChartCut2_val] at heq
      simp only [deformedChartArrowVal, deformedChartCut2_val, heq, lt_irrefl, and_self,
        ↓reduceIte, (deformedChartArm1_ne_arm2 c).symm, false_and, deformedChartTwoCycleVal,
        deformedChartTwoCycleZeroVal]
      ring
  · have h1 : ¬ (s = deformedChartArm1 c ∧ r.1 = (deformedChartCut1 c).1) := by
      rintro ⟨rfl, hr⟩; rw [deformedChartCut1_val] at hgt; omega
    have h2 : ¬ (s = deformedChartArm2 c ∧ r.1 = (deformedChartCut2 c).1) := by
      rintro ⟨rfl, hr⟩; rw [deformedChartCut2_val] at hgt; omega
    simp [deformedChartArrowVal, hgt, show ¬ r.1 < c.cutIdx s by omega, h1, h2]

/-- Downward arrow strictly below the cut evaluates to `deformedChartTwoCycleVal R γ c s r.1`. -/
theorem deformedChartArrowVal_inl_of_gt (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s))
    (hgt : c.cutIdx s < r.1) :
    deformedChartArrowVal R γ c (.inl ⟨s, r⟩) = deformedChartTwoCycleVal R γ c s r.1 := by
  have h1 : ¬ (s = deformedChartArm1 c ∧ r.1 = (deformedChartCut1 c).1) := by
    rintro ⟨rfl, h⟩; rw [deformedChartCut1_val] at hgt; omega
  have h2 : ¬ (s = deformedChartArm2 c ∧ r.1 = (deformedChartCut2 c).1) := by
    rintro ⟨rfl, h⟩; rw [deformedChartCut2_val] at hgt; omega
  have hnot : ¬ r.1 < c.cutIdx s := by omega
  simp [deformedChartArrowVal, hnot, h1, h2]

/-- Upward arrow strictly above the cut evaluates to `deformedChartTwoCycleVal R γ c s r.1`. -/
theorem deformedChartArrowVal_inr_of_lt (R : Type u) [CommRing R] {p : Fin 3 → ℕ}
    (γ : DeformParams R p) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s))
    (hlt : r.1 < c.cutIdx s) :
    deformedChartArrowVal R γ c (.inr ⟨s, r⟩) = deformedChartTwoCycleVal R γ c s r.1 := by
  have h1 : ¬ (s = deformedChartArm1 c ∧ r.1 = (deformedChartCut1 c).1) := by
    rintro ⟨rfl, h⟩; rw [deformedChartCut1_val] at hlt; omega
  have h2 : ¬ (s = deformedChartArm2 c ∧ r.1 = (deformedChartCut2 c).1) := by
    rintro ⟨rfl, h⟩; rw [deformedChartCut2_val] at hlt; omega
  have hnot : ¬ c.cutIdx s < r.1 := by omega
  simp [deformedChartArrowVal, hnot, h1, h2]

/-- Polynomial evaluation `repCoordRing k p →ₐ[k] deformedChartModelRing R p γ c`. -/
@[expose] noncomputable def deformedChartEvalRep (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p) :
    repCoordRing k p →ₐ[k] deformedChartModelRing R p γ c :=
  MvPolynomial.aeval (deformedChartArrowVal R γ c)

/-- Unfolding equation for `deformedChartEvalRep`. -/
theorem deformedChartEvalRep_def (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartEvalRep k R γ c = MvPolynomial.aeval (deformedChartArrowVal R γ c) := rfl

/-- Evaluation of an indeterminate under `deformedChartEvalRep`. -/
@[simp] theorem deformedChartEvalRep_X (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p)
    (e : DoubledArrow p) :
    deformedChartEvalRep k R γ c (MvPolynomial.X e) = deformedChartArrowVal R γ c e :=
  MvPolynomial.aeval_X _ e

/-- Evaluation of `twoCycle` under `deformedChartEvalRep`. -/
theorem deformedChartEvalRep_twoCycle (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p) (s : Fin 3)
    (r : Fin (p s)) :
    deformedChartEvalRep k R γ c (twoCycle k s r) = deformedChartTwoCycleVal R γ c s r.1 := by
  rw [twoCycle_eq, dVar_eq, uVar_eq, map_mul, deformedChartEvalRep_X,
    deformedChartEvalRep_X, deformedChartArrowVal_twoCycle]

private theorem deformedChartEvalRep_downPoly_mainArm (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartEvalRep k R γ c (downPoly k p c.mainArm) = 1 := by
  rw [downPoly_eq, map_prod]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  rw [dVar_eq, deformedChartEvalRep, MvPolynomial.aeval_X]
  exact deformedChartArrowVal_tree R γ c (by simp)

private theorem deformedChartEvalRep_downPoly_arm1 (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartEvalRep k R γ c (downPoly k p (deformedChartArm1 c)) =
      deformedChartX R γ c 0 * ∏ t : Fin (deformedChartDegN p c),
        (deformedChartX R γ c 0 * deformedChartX R γ c 1 -
          algebraMap R _ (deformedChartAlpha γ c t)) := by
  rw [downPoly_eq, map_prod]
  rw [prod_fin_split_cut (deformedChartCut1 c)
    (fun r ↦ deformedChartEvalRep k R γ c (dVar k (deformedChartArm1 c) r)) fun r hr ↦ by
      rw [dVar_eq, deformedChartEvalRep, MvPolynomial.aeval_X]
      exact deformedChartArrowVal_tree R γ c (by
        rw [mem_chartTreeArrows_inl, deformedChartCut1_val]; exact hr)]
  congr 1
  · simp [dVar_eq, deformedChartEvalRep, deformedChartArrowVal, deformedChartCut1_val]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have ht : t.1 < p (deformedChartArm1 c) - 1 - (deformedChartCut1 c).1 := t.isLt
    have hgt : ¬ (deformedChartCut1 c).1 + t.1 + 1 < c.cutIdx (deformedChartArm1 c) := by
      rw [deformedChartCut1_val]; omega
    have hne : (deformedChartCut1 c).1 + t.1 + 1 ≠ (deformedChartCut1 c).1 := by omega
    rw [dVar_eq, deformedChartEvalRep, MvPolynomial.aeval_X]
    simp only [deformedChartArrowVal, hgt, hne, and_false, ↓reduceIte,
      deformedChartArm1_ne_arm2 c, false_and, deformedChartTwoCycleVal,
      deformedChartTwoCycleZeroVal]
    dsimp only [deformedChartAlpha]
    rw [← deformedArmPrefixSum_add_sub R γ (deformedChartArm1 c)
      (deformedChartCut1 c).1 t.1 (by omega), map_sub]
    ring

private theorem deformedChartEvalRep_downPoly_arm2 (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartEvalRep k R γ c (downPoly k p (deformedChartArm2 c)) =
      deformedChartX R γ c 2 * ∏ t : Fin (deformedChartDegM p c),
        (deformedChartX R γ c 2 * deformedChartX R γ c 3 -
          algebraMap R _ (deformedChartBeta γ c t)) := by
  rw [downPoly_eq, map_prod]
  rw [prod_fin_split_cut (deformedChartCut2 c)
    (fun r ↦ deformedChartEvalRep k R γ c (dVar k (deformedChartArm2 c) r)) fun r hr ↦ by
      rw [dVar_eq, deformedChartEvalRep, MvPolynomial.aeval_X]
      exact deformedChartArrowVal_tree R γ c (by
        rw [mem_chartTreeArrows_inl, deformedChartCut2_val]; exact hr)]
  congr 1
  · simp [dVar_eq, deformedChartEvalRep, deformedChartArrowVal, deformedChartCut2_val,
      (deformedChartArm1_ne_arm2 c).symm]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have ht : t.1 < p (deformedChartArm2 c) - 1 - (deformedChartCut2 c).1 := t.isLt
    have hgt : ¬ (deformedChartCut2 c).1 + t.1 + 1 < c.cutIdx (deformedChartArm2 c) := by
      rw [deformedChartCut2_val]; omega
    have hne : (deformedChartCut2 c).1 + t.1 + 1 ≠ (deformedChartCut2 c).1 := by omega
    rw [dVar_eq, deformedChartEvalRep, MvPolynomial.aeval_X]
    simp only [deformedChartArrowVal, hgt, hne, and_false, ↓reduceIte,
      (deformedChartArm1_ne_arm2 c).symm, false_and, deformedChartTwoCycleVal,
      deformedChartTwoCycleZeroVal]
    dsimp only [deformedChartBeta]
    rw [← deformedArmPrefixSum_add_sub R γ (deformedChartArm2 c)
      (deformedChartCut2 c).1 t.1 (by omega), map_sub]
    ring

/-- Canonical relation `D₁ - D₂ + D₃` vanishes under `deformedChartEvalRep`. -/
theorem deformedChartEvalRep_canonicalRelPoly (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p) :
    deformedChartEvalRep k R γ c (canonicalRelPoly k p) = 0 := by
  have h2 := deformedChartX_rel2 R γ c
  have hm := deformedChartEvalRep_downPoly_mainArm k R γ c
  have ha1 := deformedChartEvalRep_downPoly_arm1 k R γ c
  have ha2 := deformedChartEvalRep_downPoly_arm2 k R γ c
  rw [canonicalRelPoly_def, map_add, map_sub]
  cases c with
  | chart1 i j =>
    simp only [ChartIndex.mainArm_chart1, deformedChartArm1, deformedChartArm2] at hm ha1 ha2
    simp only [deformedChartC0, deformedChartC1, deformedChartC2, ChartIndex.mainArm_chart1,
      deformedChartArm1, deformedChartArm2, show (0 : Fin 3) ≠ 1 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, map_one, map_neg, one_mul, neg_one_mul] at h2
    rw [hm, ha1, ha2]; linear_combination h2
  | chart2 i j =>
    simp only [ChartIndex.mainArm_chart2, deformedChartArm1, deformedChartArm2] at hm ha1 ha2
    simp only [deformedChartC0, deformedChartC1, deformedChartC2, ChartIndex.mainArm_chart2,
      deformedChartArm1, deformedChartArm2, show (0 : Fin 3) ≠ 1 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, map_one, map_neg, one_mul] at h2
    rw [hm, ha1, ha2]; linear_combination h2
  | chart3 i j =>
    simp only [ChartIndex.mainArm_chart3, deformedChartArm1, deformedChartArm2] at hm ha1 ha2
    simp only [deformedChartC0, deformedChartC1, deformedChartC2, ChartIndex.mainArm_chart3,
      deformedChartArm1, deformedChartArm2, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, map_one, map_neg, one_mul, neg_one_mul] at h2
    rw [hm, ha1, ha2]; linear_combination h2

/-- Spanning-tree vertex polynomials evaluate to `1` under `deformedChartEvalRep`. -/
theorem deformedChartEvalRep_chartTreeVertexPoly (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (γ : DeformParams R p)
    (c : ChartIndex p) (v : StarVertex p) :
    deformedChartEvalRep k R γ c (chartTreeVertexPoly k p hp c v) = 1 := by
  cases v with
  | top => simp
  | bot => rw [chartTreeVertexPoly_bot]; exact deformedChartEvalRep_downPoly_mainArm k R γ c
  | arm s m =>
    by_cases hm : m.1 < c.cutIdx s
    · rw [chartTreeVertexPoly_arm_of_lt k p hp c s m hm, map_prod]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      rw [dVar_eq, deformedChartEvalRep, MvPolynomial.aeval_X]
      exact deformedChartArrowVal_tree R γ c (by
        rw [mem_chartTreeArrows_inl]; exact (Finset.mem_filter.mp hr).2.trans_lt hm)
    · rw [chartTreeVertexPoly_arm_of_le k p hp c s m (Nat.le_of_not_lt hm), map_mul,
        deformedChartEvalRep_downPoly_mainArm k R γ c, one_mul, map_prod]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      rw [uVar_eq, deformedChartEvalRep, MvPolynomial.aeval_X]
      exact deformedChartArrowVal_tree R γ c (by
        rw [mem_chartTreeArrows_inr]
        exact (Nat.le_of_not_lt hm).trans_lt (Finset.mem_filter.mp hr).2)

/-- The chart section polynomial evaluates to `1` under `deformedChartEvalRep`. -/
theorem deformedChartEvalRep_chartSectionPoly (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (γ : DeformParams R p)
    (c : ChartIndex p) :
    deformedChartEvalRep k R γ c (chartSectionPoly k p hp c) = 1 := by
  rw [chartSectionPoly_def, map_prod]
  exact Finset.prod_eq_one fun v _ ↦ deformedChartEvalRep_chartTreeVertexPoly k R hp γ c v

/-- Induced `k`-algebra map `mathscrR k p →ₐ[k] deformedChartModelRing R p γ c`. -/
@[expose] noncomputable def deformedChartEvalMathscrR (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] {p : Fin 3 → ℕ} (γ : DeformParams R p) (c : ChartIndex p) :
    mathscrR k p →ₐ[k] deformedChartModelRing R p γ c :=
  Ideal.Quotient.liftₐ _ (deformedChartEvalRep k R γ c) fun f hf ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    change deformedChartEvalRep k R γ c (canonicalRelPoly k p * q) = 0
    rw [map_mul (deformedChartEvalRep k R γ c), deformedChartEvalRep_canonicalRelPoly, zero_mul]

/-- Compatibility of `deformedChartEvalMathscrR` with `piToMathscrR` on the universal base
`DeltaCoordRing k p`. -/
theorem deformedChartEvalMathscrR_universal_piToMathscrR (k : Type u) [CommRing k]
    {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (c : ChartIndex p) (g : DeltaCoordRing k p) :
    deformedChartEvalMathscrR k (DeltaCoordRing k p) (deltaUniversalParams k p) c
        (piToMathscrR k p hp g) =
      algebraMap (DeltaCoordRing k p)
        (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) g := by
  let φ : DeltaCoordRing k p →ₐ[k]
      deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c :=
    (deformedChartEvalMathscrR k (DeltaCoordRing k p) (deltaUniversalParams k p) c).comp
      (piToMathscrR k p hp)
  let ψ : DeltaCoordRing k p →ₐ[k]
      deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c :=
    (Algebra.ofId (DeltaCoordRing k p)
      (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c)).restrictScalars
      k
  change φ g = ψ g
  suffices hφψ : φ = ψ by rw [hφψ]
  apply MvPolynomial.algHom_ext
  intro v
  dsimp only [φ, ψ, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply]
  cases v with
  | arm s i =>
    rw [piToMathscrR_X_arm]
    change deformedChartEvalRep k (DeltaCoordRing k p) (deltaUniversalParams k p) c
        (twoCycle k s ⟨i.1, by omega⟩ - twoCycle k s ⟨i.1 + 1, by omega⟩) = _
    rw [map_sub (deformedChartEvalRep k (DeltaCoordRing k p) (deltaUniversalParams k p) c),
      deformedChartEvalRep_twoCycle, deformedChartEvalRep_twoCycle]
    exact deformedChartTwoCycleVal_sub_succ (DeltaCoordRing k p) (deltaUniversalParams k p) c s i
  | a =>
    rw [piToMathscrR_X_a]
    change deformedChartEvalRep k (DeltaCoordRing k p) (deltaUniversalParams k p) c
        (twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 0 ⟨0, hp 0⟩) = _
    rw [map_sub (deformedChartEvalRep k (DeltaCoordRing k p) (deltaUniversalParams k p) c),
      deformedChartEvalRep_twoCycle, deformedChartEvalRep_twoCycle]
    simp only [deformedChartTwoCycleVal_zero, ← deltaUniversalParams_a]
    exact deformedChartTwoCycleZeroVal_a (DeltaCoordRing k p) (deltaUniversalParams k p) c
  | b =>
    rw [piToMathscrR_X_b]
    change deformedChartEvalRep k (DeltaCoordRing k p) (deltaUniversalParams k p) c
        (twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 2 ⟨0, hp 2⟩) = _
    rw [map_sub (deformedChartEvalRep k (DeltaCoordRing k p) (deltaUniversalParams k p) c),
      deformedChartEvalRep_twoCycle, deformedChartEvalRep_twoCycle]
    simp only [deformedChartTwoCycleVal_zero, ← deltaUniversalParams_b]
    exact deformedChartTwoCycleZeroVal_b (DeltaCoordRing k p) (deltaUniversalParams k p) c

end ForwardEval

end Papers.arxiv_2309_02982
