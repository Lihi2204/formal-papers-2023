module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Laky, Victor M. Zavala, "A Fast
   and Scalable Computational Topology Framework for the Euler Characteristic",
   arXiv:2311.11740, https://arxiv.org/abs/2311.11740, DOI: https://doi.org/10.1039/D3DD00226H.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11740.CubicalComplex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2D Vertex-Neighborhood Symmetry Classification, Table 1, and Global Decomposition

This module formalizes the 2D vertex contribution framework from Section 2 and Table 1
(`tab:2D_bitmap_contributions`) of Laky and Zavala (`arXiv:2311.11740`):

- The 16 positionally-different $2 \times 2$ binary vertex neighborhoods (`Neighborhood2D`) and
  the genuine action of the dihedral group $D_4$ (`DihedralGroup 4`), proving there are exactly 6
  unique symmetry classes (`Pattern2D`: $Q_0, Q_1, Q_2, Q_d, Q_3, Q_4$).
- Genuine local fractional cell contributions (`localV8`, `localE`, `localF`, `localEC8`,
  `localV4`, `localEC4`, `localPerimeter2D`, `localArea2D`), their $D_4$-invariance, and exact
  agreement with all entries of Table 1.
- The global 2D vertex-contribution additivity theorem: summing local contributions over all
  $(h + 1)(w + 1)$ grid vertices of any $h \times w$ 2D binary field recovers the exact global
  $V, E, F$, 8-connected Euler characteristic, primal and dual 4-connected Euler characteristic,
  boundary perimeter, and area.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_11740

/-! ## 2D Vertex Neighborhoods and $D_4$ Symmetry Classification -/

/-- A $2 \times 2$ binary neighborhood centered on a 2D grid vertex `(i, j)`.
Index `(0, 0)` corresponds to face `(i - 1, j - 1)`, `(0, 1)` to `(i - 1, j)`,
`(1, 0)` to `(i, j - 1)`, and `(1, 1)` to `(i, j)`. -/
@[ext]
structure Neighborhood2D where
  /-- Activity indicator of each of the four surrounding unit square faces. -/
  cell : Fin 2 × Fin 2 → Bool
  deriving DecidableEq

/-- Equivalence between `Neighborhood2D` and `Fin 2 × Fin 2 → Bool`. -/
def neighborhood2DEquiv : Neighborhood2D ≃ (Fin 2 × Fin 2 → Bool) where
  toFun N := N.cell
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Neighborhood2D :=
  Fintype.ofEquiv (Fin 2 × Fin 2 → Bool) neighborhood2DEquiv.symm

/-- There are exactly 16 positionally-different 2D vertex neighborhoods (`main.tex:215`). -/
theorem card_neighborhood2D : Fintype.card Neighborhood2D = 16 := by
  rw [Fintype.card_congr neighborhood2DEquiv]
  simp

/-- The $2 \times 2$ binary vertex neighborhood around grid vertex `v` in a 2D binary field `B`. -/
def vertexNeighborhood2D {h w : ℕ} (B : Fin h → Fin w → Bool)
    (v : Fin (h + 1) × Fin (w + 1)) : Neighborhood2D where
  cell p :=
    sampleField2D B ((v.1.val : ℤ) - 1 + p.1.val) ((v.2.val : ℤ) - 1 + p.2.val)

/-- Equation lemma for `vertexNeighborhood2D`. -/
theorem vertexNeighborhood2D_cell {h w : ℕ} (B : Fin h → Fin w → Bool)
    (v : Fin (h + 1) × Fin (w + 1)) (p : Fin 2 × Fin 2) :
    (vertexNeighborhood2D B v).cell p =
      sampleField2D B ((v.1.val : ℤ) - 1 + p.1.val) ((v.2.val : ℤ) - 1 + p.2.val) := by
  rfl

/-- $90^\circ$ rotation of the $2 \times 2$ quadrant coordinates. -/
private def rot90Square : Fin 2 × Fin 2 → Fin 2 × Fin 2
  | (r, c) => (c, 1 - r)

/-- Horizontal reflection of the $2 \times 2$ quadrant coordinates. -/
private def reflSquare : Fin 2 × Fin 2 → Fin 2 × Fin 2
  | (r, c) => (r, 1 - c)

/-- Action of `DihedralGroup 4` on the 4 quadrant indices `Fin 2 × Fin 2`. -/
def actSquare (g : DihedralGroup 4) (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  match g with
  | .r k => rot90Square^[k.val] p
  | .sr k => reflSquare (rot90Square^[k.val] p)

private theorem actSquare_one (p : Fin 2 × Fin 2) : actSquare 1 p = p := by
  change actSquare (.r 0) p = p
  rfl

private theorem actSquare_mul (g₁ g₂ : DihedralGroup 4) (p : Fin 2 × Fin 2) :
    actSquare (g₁ * g₂) p = actSquare g₁ (actSquare g₂ p) := by
  revert g₁ g₂ p
  decide

instance : MulAction (DihedralGroup 4) Neighborhood2D where
  smul g N := ⟨fun p ↦ N.cell (actSquare g⁻¹ p)⟩
  one_smul N := by
    ext p
    change N.cell (actSquare (1 : DihedralGroup 4)⁻¹ p) = N.cell p
    rw [inv_one, actSquare_one]
  mul_smul g₁ g₂ N := by
    ext p
    change N.cell (actSquare (g₁ * g₂)⁻¹ p) = N.cell (actSquare g₂⁻¹ (actSquare g₁⁻¹ p))
    rw [mul_inv_rev, actSquare_mul]

/-- The 6 unique 2D vertex contribution types subject to $D_4$ symmetry (Table 1,
`tab:2D_bitmap_contributions`). -/
inductive Pattern2D where
  /-- Empty neighborhood (0 active faces). -/
  | q0
  /-- Single active face (1 active face). -/
  | q1
  /-- Two edge-adjacent active faces. -/
  | q2
  /-- Two diagonally opposite active faces. -/
  | qd
  /-- Three active faces. -/
  | q3
  /-- Four active faces (full $2 \times 2$ block). -/
  | q4
  deriving DecidableEq, Repr

/-- Equivalence between `Pattern2D` and `Fin 6`. -/
def pattern2DEquivFin : Pattern2D ≃ Fin 6 where
  toFun
    | .q0 => 0
    | .q1 => 1
    | .q2 => 2
    | .qd => 3
    | .q3 => 4
    | .q4 => 5
  invFun
    | ⟨0, _⟩ => .q0
    | ⟨1, _⟩ => .q1
    | ⟨2, _⟩ => .q2
    | ⟨3, _⟩ => .qd
    | ⟨4, _⟩ => .q3
    | ⟨5, _⟩ => .q4
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Pattern2D := Fintype.ofEquiv (Fin 6) pattern2DEquivFin.symm

/-- Number of active faces in a $2 \times 2$ neighborhood. -/
def activeCount2D (N : Neighborhood2D) : ℕ :=
  (if N.cell (0, 0) then 1 else 0) + (if N.cell (0, 1) then 1 else 0) +
  (if N.cell (1, 0) then 1 else 0) + (if N.cell (1, 1) then 1 else 0)

/-- Predicate asserting that `N` is a diagonal 2-face configuration (`Q_d`). -/
def isDiagonal2D (N : Neighborhood2D) : Bool :=
  (N.cell (0, 0) && N.cell (1, 1) && !N.cell (0, 1) && !N.cell (1, 0)) ||
  (N.cell (0, 1) && N.cell (1, 0) && !N.cell (0, 0) && !N.cell (1, 1))

/-- Classify any $2 \times 2$ binary neighborhood into one of the 6 symmetry classes. -/
def classify2D (N : Neighborhood2D) : Pattern2D :=
  match activeCount2D N with
  | 0 => .q0
  | 1 => .q1
  | 2 => if isDiagonal2D N then .qd else .q2
  | 3 => .q3
  | _ => .q4

/-- Canonical representative neighborhood for each of the 6 symmetry classes (matching the TikZ
diagrams in Table 1). -/
def Pattern2D.rep : Pattern2D → Neighborhood2D
  | .q0 => ⟨fun _ ↦ false⟩
  | .q1 => ⟨fun p ↦ decide (p = (0, 0))⟩
  | .q2 => ⟨fun p ↦ decide (p = (0, 0) ∨ p = (1, 0))⟩
  | .qd => ⟨fun p ↦ decide (p = (0, 0) ∨ p = (1, 1))⟩
  | .q3 => ⟨fun p ↦ decide (p ≠ (0, 1))⟩
  | .q4 => ⟨fun _ ↦ true⟩

/-- Build a 2D neighborhood directly from its four corner booleans `(a, b, c, d)` at
`((0, 0), (0, 1), (1, 0), (1, 1))`. -/
private def mkNbhd2D (a b c d : Bool) : Neighborhood2D where
  cell
    | (0, 0) => a
    | (0, 1) => b
    | (1, 0) => c
    | (1, 1) => d

private theorem neighborhood2D_eq_mkNbhd2D (N : Neighborhood2D) :
    N = mkNbhd2D (N.cell (0, 0)) (N.cell (0, 1)) (N.cell (1, 0)) (N.cell (1, 1)) := by
  ext ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> rfl

/-- Every canonical representative classifies to its own pattern. -/
theorem classify2D_rep (p : Pattern2D) : classify2D p.rep = p := by
  cases p <;> decide

private theorem classify2D_smul_mk (g : DihedralGroup 4) (a b c d : Bool) :
    classify2D (g • mkNbhd2D a b c d) = classify2D (mkNbhd2D a b c d) := by
  revert g a b c d
  decide

/-- `classify2D` is invariant under the $D_4$ symmetry action. -/
theorem classify2D_smul (g : DihedralGroup 4) (N : Neighborhood2D) :
    classify2D (g • N) = classify2D N := by
  rw [neighborhood2D_eq_mkNbhd2D N]
  exact classify2D_smul_mk g _ _ _ _

private theorem exists_smul_eq_rep2D_mk (a b c d : Bool) :
    ∃ g : DihedralGroup 4, g • mkNbhd2D a b c d = (classify2D (mkNbhd2D a b c d)).rep := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact ⟨.r 0, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 2, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 1, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 1, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 3, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 2, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 1, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 1, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 0, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 0, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 0, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 0, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 3, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 2, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 3, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩
  · exact ⟨.r 0, by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide⟩

/-- Every 2D neighborhood lies in the $D_4$-orbit of its canonical representative. -/
theorem exists_smul_eq_rep2D (N : Neighborhood2D) :
    ∃ g : DihedralGroup 4, g • N = (classify2D N).rep := by
  rw [neighborhood2D_eq_mkNbhd2D N]
  exact exists_smul_eq_rep2D_mk _ _ _ _

/-- Two 2D neighborhoods lie in the same $D_4$-orbit if and only if they have the same
`classify2D` pattern. -/
theorem same_orbit2D_iff_classify2D_eq (N₁ N₂ : Neighborhood2D) :
    (∃ g : DihedralGroup 4, g • N₁ = N₂) ↔ classify2D N₁ = classify2D N₂ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact (classify2D_smul g N₁).symm
  · intro h
    obtain ⟨g₁, hg₁⟩ := exists_smul_eq_rep2D N₁
    obtain ⟨g₂, hg₂⟩ := exists_smul_eq_rep2D N₂
    refine ⟨g₂⁻¹ * g₁, ?_⟩
    rw [mul_smul, hg₁, h, ← hg₂, inv_smul_smul]

/-- Bijection between the $D_4$-orbits of `Neighborhood2D` and `Pattern2D`. -/
def orbit2DEquivPattern2D :
    MulAction.orbitRel.Quotient (DihedralGroup 4) Neighborhood2D ≃ Pattern2D where
  toFun := Quotient.lift classify2D fun N₁ N₂ h ↦ by
    rcases h with ⟨g, hg⟩
    rw [← hg, classify2D_smul]
  invFun p := Quotient.mk (MulAction.orbitRel (DihedralGroup 4) Neighborhood2D) p.rep
  left_inv q := by
    induction q using Quotient.ind with
    | _ N =>
      change Quotient.mk (MulAction.orbitRel (DihedralGroup 4) Neighborhood2D) (classify2D N).rep =
        Quotient.mk (MulAction.orbitRel (DihedralGroup 4) Neighborhood2D) N
      refine Quotient.sound ?_
      obtain ⟨g, hg⟩ := exists_smul_eq_rep2D N
      exact ⟨g, hg⟩
  right_inv p := classify2D_rep p

/-- Subject to $D_4$ symmetry, there are exactly 6 unique 2D vertex contribution types
(`main.tex:215`). -/
theorem card_orbits2D :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4) Neighborhood2D) = 6 := by
  rw [Nat.card_congr orbit2DEquivPattern2D, Nat.card_eq_fintype_card,
    Fintype.card_congr pattern2DEquivFin, Fintype.card_fin]

/-! ## Genuine Local 2D Cell Contributions and Table 1 Verification -/

/-- Local 8-connected vertex contribution: `1` if any surrounding face is active, else `0`. -/
def localV8 (N : Neighborhood2D) : ℚ :=
  if N.cell (0, 0) || N.cell (0, 1) || N.cell (1, 0) || N.cell (1, 1) then 1 else 0

/-- Local half-edge contribution: each of the 4 incident half-edges contributes $1/2$ if at least
one of its two adjacent faces is active. -/
def localE (N : Neighborhood2D) : ℚ :=
  ((if N.cell (0, 0) || N.cell (1, 0) then (1 : ℚ) else 0) +
   (if N.cell (0, 1) || N.cell (1, 1) then 1 else 0) +
   (if N.cell (0, 0) || N.cell (0, 1) then 1 else 0) +
   (if N.cell (1, 0) || N.cell (1, 1) then 1 else 0)) / 2

/-- Local quarter-face contribution: each active face contributes $1/4$. -/
def localF (N : Neighborhood2D) : ℚ :=
  ((if N.cell (0, 0) then (1 : ℚ) else 0) +
   (if N.cell (0, 1) then 1 else 0) +
   (if N.cell (1, 0) then 1 else 0) +
   (if N.cell (1, 1) then 1 else 0)) / 4

/-- Local 8-connected Euler characteristic contribution $V_{8\mathrm{C}} - E + F$. -/
def localEC8 (N : Neighborhood2D) : ℚ :=
  localV8 N - localE N + localF N

/-- Local 4-connected vertex contribution: `2` for a diagonal pinch (`Q_d`), else `localV8 N`. -/
def localV4 (N : Neighborhood2D) : ℚ :=
  localV8 N + if isDiagonal2D N then 1 else 0

/-- Local 4-connected Euler characteristic contribution $V_{4\mathrm{C}} - E + F$. -/
def localEC4 (N : Neighborhood2D) : ℚ :=
  localV4 N - localE N + localF N

/-- Local perimeter contribution: each of the 4 incident half-edges contributes $1/2$ if it
separates an active face from an inactive face (an exterior boundary edge). -/
def localPerimeter2D (N : Neighborhood2D) : ℚ :=
  ((if N.cell (0, 0) ≠ N.cell (1, 0) then (1 : ℚ) else 0) +
   (if N.cell (0, 1) ≠ N.cell (1, 1) then 1 else 0) +
   (if N.cell (0, 0) ≠ N.cell (0, 1) then 1 else 0) +
   (if N.cell (1, 0) ≠ N.cell (1, 1) then 1 else 0)) / 2

/-- Local interior half-edge contribution: each of the 4 incident half-edges contributes $1/2$ if
both adjacent faces are active. -/
def localInteriorE (N : Neighborhood2D) : ℚ :=
  ((if N.cell (0, 0) && N.cell (1, 0) then (1 : ℚ) else 0) +
   (if N.cell (0, 1) && N.cell (1, 1) then 1 else 0) +
   (if N.cell (0, 0) && N.cell (0, 1) then 1 else 0) +
   (if N.cell (1, 0) && N.cell (1, 1) then 1 else 0)) / 2

/-- Local area contribution, equal to the quarter-face sum `localF N`. -/
def localArea2D (N : Neighborhood2D) : ℚ :=
  localF N

/-- Table 1 (`tab:2D_bitmap_contributions`): 8-connected Euler characteristic weights. -/
def table1EC8 : Pattern2D → ℚ
  | .q0 => 0
  | .q1 => 1 / 4
  | .q2 => 0
  | .qd => -(1 / 2)
  | .q3 => -(1 / 4)
  | .q4 => 0

/-- Table 1 (`tab:2D_bitmap_contributions`): 4-connected Euler characteristic weights. -/
def table1EC4 : Pattern2D → ℚ
  | .q0 => 0
  | .q1 => 1 / 4
  | .q2 => 0
  | .qd => 1 / 2
  | .q3 => -(1 / 4)
  | .q4 => 0

/-- Table 1 (`tab:2D_bitmap_contributions`): perimeter weights. -/
def table1Perimeter : Pattern2D → ℚ
  | .q0 => 0
  | .q1 => 1
  | .q2 => 1
  | .qd => 2
  | .q3 => 1
  | .q4 => 0

/-- Table 1 (`tab:2D_bitmap_contributions`): area weights. -/
def table1Area : Pattern2D → ℚ
  | .q0 => 0
  | .q1 => 1 / 4
  | .q2 => 1 / 2
  | .qd => 1 / 2
  | .q3 => 3 / 4
  | .q4 => 1

/-- Table 1 (`tab:2D_bitmap_contributions`): 8-connected vertex weights. -/
def table1V8 : Pattern2D → ℚ
  | .q0 => 0
  | _ => 1

/-- Table 1 (`tab:2D_bitmap_contributions`): 4-connected vertex weights. -/
def table1V4 : Pattern2D → ℚ
  | .q0 => 0
  | .qd => 2
  | _ => 1

/-- Table 1 (`tab:2D_bitmap_contributions`): half-edge weights. -/
def table1E : Pattern2D → ℚ
  | .q0 => 0
  | .q1 => 1
  | .q2 => 3 / 2
  | .qd => 2
  | .q3 => 2
  | .q4 => 2

/-- Every local 2D geometric contribution equals the corresponding Table 1 entry evaluated on
`classify2D N`. -/
theorem localV8_eq_table1 (N : Neighborhood2D) : localV8 N = table1V8 (classify2D N) := by
  cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    simp [localV8, table1V8, classify2D, activeCount2D, isDiagonal2D, h00, h01, h10, h11]

/-- Local 4-connected vertex contribution agrees with Table 1 (`V (4-C)`). -/
theorem localV4_eq_table1 (N : Neighborhood2D) : localV4 N = table1V4 (classify2D N) := by
  cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    simp [localV4, localV8, table1V4, classify2D, activeCount2D, isDiagonal2D,
      h00, h01, h10, h11] <;>
    norm_num

/-- Local half-edge contribution agrees with Table 1 (`E (8-C)` and `E (4-C)`). -/
theorem localE_eq_table1 (N : Neighborhood2D) : localE N = table1E (classify2D N) := by
  cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    simp [localE, table1E, classify2D, activeCount2D, isDiagonal2D, h00, h01, h10, h11] <;>
    norm_num

/-- Local quarter-face contribution agrees with Table 1 (`F (8-C)`, `F (4-C)`, and `Area`). -/
theorem localF_eq_table1 (N : Neighborhood2D) : localF N = table1Area (classify2D N) := by
  cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    simp [localF, table1Area, classify2D, activeCount2D, isDiagonal2D, h00, h01, h10, h11] <;>
    norm_num

/-- Local 8-connected Euler characteristic contribution agrees with Table 1 (`EC (8-C)`). -/
theorem localEC8_eq_table1 (N : Neighborhood2D) : localEC8 N = table1EC8 (classify2D N) := by
  rw [localEC8, localV8_eq_table1, localE_eq_table1, localF_eq_table1]
  cases classify2D N <;> norm_num [table1V8, table1E, table1Area, table1EC8]

/-- Local 4-connected Euler characteristic contribution agrees with Table 1 (`EC (4-C)`). -/
theorem localEC4_eq_table1 (N : Neighborhood2D) : localEC4 N = table1EC4 (classify2D N) := by
  rw [localEC4, localV4_eq_table1, localE_eq_table1, localF_eq_table1]
  cases classify2D N <;> norm_num [table1V4, table1E, table1Area, table1EC4]

/-- Local perimeter contribution agrees with Table 1 (`Perimeter`). -/
theorem localPerimeter2D_eq_table1 (N : Neighborhood2D) :
    localPerimeter2D N = table1Perimeter (classify2D N) := by
  cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    simp [localPerimeter2D, table1Perimeter, classify2D, activeCount2D, isDiagonal2D,
      h00, h01, h10, h11] <;>
    norm_num

/-- Local area contribution agrees with Table 1 (`Area`). -/
theorem localArea2D_eq_table1 (N : Neighborhood2D) :
    localArea2D N = table1Area (classify2D N) :=
  localF_eq_table1 N

/-- Pointwise duality identity on every $2 \times 2$ neighborhood: the primal 4-connected EC
contribution equals the dual pixel-center EC contribution
`localF N - localInteriorE N + [N = Q₄]`. -/
theorem localEC4_eq_dual_local (N : Neighborhood2D) :
    localEC4 N = localF N - localInteriorE N +
      (if N.cell (0, 0) && N.cell (0, 1) && N.cell (1, 0) && N.cell (1, 1) then 1 else 0) := by
  cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    simp [localEC4, localV4, localV8, localE, localF, localInteriorE, isDiagonal2D,
      h00, h01, h10, h11] <;>
    norm_num

/-! ## Global 2D Vertex-Contribution Decomposition Theorems -/

/-- Shifted-sum helper for `Fin (n + 1)`: summing `f k` over `k : Fin n` equals summing over
`i : Fin (n + 1)` with `0` at `i = n`. -/
private theorem sum_fin_succ_right {n : ℕ} (f : ℕ → ℚ) (hzero : f n = 0) :
    (∑ i : Fin (n + 1), f i.val) = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_castSucc]
  simp [hzero]

/-- Shifted-sum helper for `Fin (n + 1)`: summing `f (i - 1)` for `i > 0` over `i : Fin (n + 1)`
equals summing `f k` over `k : Fin n`. -/
private theorem sum_fin_succ_left {n : ℕ} (f : ℕ → ℚ) :
    (∑ i : Fin (n + 1), if 0 < i.val then f (i.val - 1) else 0) = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_succ]
  simp

/-- Generic 2D half-edge double-counting identity: summing the 4 incident half-edge indicators
(divided by 2) over all $(h + 1)(w + 1)$ grid vertices equals the number of edges in `S`. -/
private theorem sum_halfEdge2D_eq_card {h w : ℕ} (S : Finset Edge2D)
    (hbounds : ∀ e ∈ S, match e with
      | .horiz i j => i < h + 1 ∧ j < w
      | .vert i j => i < h ∧ j < w + 1) :
    (∑ v : Fin (h + 1) × Fin (w + 1),
      ((if 0 < v.2.val ∧ Edge2D.horiz v.1.val (v.2.val - 1) ∈ S then (1 : ℚ) else 0) +
       (if Edge2D.horiz v.1.val v.2.val ∈ S then 1 else 0) +
       (if 0 < v.1.val ∧ Edge2D.vert (v.1.val - 1) v.2.val ∈ S then 1 else 0) +
       (if Edge2D.vert v.1.val v.2.val ∈ S then 1 else 0)) / 2) = (S.card : ℚ) := by
  have hL :
      (∑ v : Fin (h + 1) × Fin (w + 1),
        if 0 < v.2.val ∧ Edge2D.horiz v.1.val (v.2.val - 1) ∈ S then (1 : ℚ) else 0) =
      ∑ i : Fin (h + 1), ∑ j : Fin w,
        if Edge2D.horiz i.val j.val ∈ S then (1 : ℚ) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep := sum_fin_succ_left (n := w)
      (fun k ↦ if Edge2D.horiz i.val k ∈ S then (1 : ℚ) else 0)
    rw [← hstep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < j.val <;> simp [hj]
  have hR :
      (∑ v : Fin (h + 1) × Fin (w + 1),
        if Edge2D.horiz v.1.val v.2.val ∈ S then (1 : ℚ) else 0) =
      ∑ i : Fin (h + 1), ∑ j : Fin w,
        if Edge2D.horiz i.val j.val ∈ S then (1 : ℚ) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_fin_succ_right (n := w) (fun k ↦ if Edge2D.horiz i.val k ∈ S then (1 : ℚ) else 0)
      (by
        have hnot : Edge2D.horiz i.val w ∉ S := fun hmem ↦ by
          have := hbounds _ hmem
          omega
        simp [hnot])
  have hT :
      (∑ v : Fin (h + 1) × Fin (w + 1),
        if 0 < v.1.val ∧ Edge2D.vert (v.1.val - 1) v.2.val ∈ S then (1 : ℚ) else 0) =
      ∑ j : Fin (w + 1), ∑ i : Fin h,
        if Edge2D.vert i.val j.val ∈ S then (1 : ℚ) else 0 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep := sum_fin_succ_left (n := h)
      (fun k ↦ if Edge2D.vert k j.val ∈ S then (1 : ℚ) else 0)
    rw [← hstep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < i.val <;> simp [hi]
  have hB :
      (∑ v : Fin (h + 1) × Fin (w + 1),
        if Edge2D.vert v.1.val v.2.val ∈ S then (1 : ℚ) else 0) =
      ∑ j : Fin (w + 1), ∑ i : Fin h,
        if Edge2D.vert i.val j.val ∈ S then (1 : ℚ) else 0 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact sum_fin_succ_right (n := h) (fun k ↦ if Edge2D.vert k j.val ∈ S then (1 : ℚ) else 0)
      (by
        have hnot : Edge2D.vert h j.val ∉ S := fun hmem ↦ by
          have := hbounds _ hmem
          omega
        simp [hnot])
  have hsum_split :
      (∑ v : Fin (h + 1) × Fin (w + 1),
        ((if 0 < v.2.val ∧ Edge2D.horiz v.1.val (v.2.val - 1) ∈ S then (1 : ℚ) else 0) +
         (if Edge2D.horiz v.1.val v.2.val ∈ S then 1 else 0) +
         (if 0 < v.1.val ∧ Edge2D.vert (v.1.val - 1) v.2.val ∈ S then 1 else 0) +
         (if Edge2D.vert v.1.val v.2.val ∈ S then 1 else 0)) / 2) =
      (∑ i : Fin (h + 1), ∑ j : Fin w,
        if Edge2D.horiz i.val j.val ∈ S then (1 : ℚ) else 0) +
      (∑ j : Fin (w + 1), ∑ i : Fin h,
        if Edge2D.vert i.val j.val ∈ S then (1 : ℚ) else 0) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hL, hR, hT, hB]
    ring
  rw [hsum_split]
  have hS_eq :
      S =
        ((Finset.univ.filter (fun p : Fin (h + 1) × Fin w ↦
            Edge2D.horiz p.1.val p.2.val ∈ S)).image (fun p ↦ Edge2D.horiz p.1.val p.2.val)) ∪
        ((Finset.univ.filter (fun p : Fin h × Fin (w + 1) ↦
            Edge2D.vert p.1.val p.2.val ∈ S)).image (fun p ↦ Edge2D.vert p.1.val p.2.val)) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      have hb := hbounds e he
      cases e with
      | horiz i j =>
        left
        exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2⟩), he, rfl⟩
      | vert i j =>
        right
        exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2⟩), he, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> exact hp
  have hdisj :
      Disjoint
        ((Finset.univ.filter (fun p : Fin (h + 1) × Fin w ↦
            Edge2D.horiz p.1.val p.2.val ∈ S)).image (fun p ↦ Edge2D.horiz p.1.val p.2.val))
        ((Finset.univ.filter (fun p : Fin h × Fin (w + 1) ↦
            Edge2D.vert p.1.val p.2.val ∈ S)).image (fun p ↦ Edge2D.vert p.1.val p.2.val)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hcontra⟩
    cases hcontra
  have hcard :
      S.card =
        (Finset.univ.filter (fun p : Fin (h + 1) × Fin w ↦
          Edge2D.horiz p.1.val p.2.val ∈ S)).card +
        (Finset.univ.filter (fun p : Fin h × Fin (w + 1) ↦
          Edge2D.vert p.1.val p.2.val ∈ S)).card := by
    conv_lhs => rw [hS_eq]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective,
      Finset.card_image_of_injective]
    · intro p₁ p₂ hp
      injection hp with h1 h2
      ext <;> assumption
    · intro p₁ p₂ hp
      injection hp with h1 h2
      ext <;> assumption
  rw [hcard, Nat.cast_add]
  congr 1
  · have h1 :
        (∑ i : Fin (h + 1), ∑ j : Fin w,
          if Edge2D.horiz i.val j.val ∈ S then (1 : ℚ) else 0) =
        ∑ p : Fin (h + 1) × Fin w, if Edge2D.horiz p.1.val p.2.val ∈ S then (1 : ℚ) else 0 :=
      (Fintype.sum_prod_type (fun p : Fin (h + 1) × Fin w ↦
        if Edge2D.horiz p.1.val p.2.val ∈ S then (1 : ℚ) else 0)).symm
    rw [h1]
    simp
  · have h2 :
        (∑ j : Fin (w + 1), ∑ i : Fin h,
          if Edge2D.vert i.val j.val ∈ S then (1 : ℚ) else 0) =
        ∑ p : Fin h × Fin (w + 1), if Edge2D.vert p.1.val p.2.val ∈ S then (1 : ℚ) else 0 :=
      (Fintype.sum_prod_type_right (fun p : Fin h × Fin (w + 1) ↦
        if Edge2D.vert p.1.val p.2.val ∈ S then (1 : ℚ) else 0)).symm
    rw [h2]
    simp

private theorem vertexNeighborhood2D_cell_00 {h w : ℕ} (B : Fin h → Fin w → Bool)
    (v : Fin (h + 1) × Fin (w + 1)) :
    (vertexNeighborhood2D B v).cell (0, 0) =
      sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) := by
  simp [vertexNeighborhood2D_cell]

private theorem vertexNeighborhood2D_cell_01 {h w : ℕ} (B : Fin h → Fin w → Bool)
    (v : Fin (h + 1) × Fin (w + 1)) :
    (vertexNeighborhood2D B v).cell (0, 1) =
      sampleField2D B ((v.1.val : ℤ) - 1) v.2.val := by
  simp [vertexNeighborhood2D_cell]

private theorem vertexNeighborhood2D_cell_10 {h w : ℕ} (B : Fin h → Fin w → Bool)
    (v : Fin (h + 1) × Fin (w + 1)) :
    (vertexNeighborhood2D B v).cell (1, 0) =
      sampleField2D B v.1.val ((v.2.val : ℤ) - 1) := by
  simp [vertexNeighborhood2D_cell]

private theorem vertexNeighborhood2D_cell_11 {h w : ℕ} (B : Fin h → Fin w → Bool)
    (v : Fin (h + 1) × Fin (w + 1)) :
    (vertexNeighborhood2D B v).cell (1, 1) =
      sampleField2D B v.1.val v.2.val := by
  simp [vertexNeighborhood2D_cell]

/-- Summing `localV8` over all $(h + 1)(w + 1)$ grid vertices equals the global vertex count $V$. -/
theorem sum_localV8_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localV8 (vertexNeighborhood2D B v)) =
      ((complexOfField2D B).vertices.card : ℚ) := by
  have hV_eq :
      (complexOfField2D B).vertices =
        (Finset.univ.filter (fun v : Fin (h + 1) × Fin (w + 1) ↦
          (⟨v.1.val, v.2.val⟩ : Coord2D) ∈ (complexOfField2D B).vertices)).image
          (fun v ↦ ⟨v.1.val, v.2.val⟩) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      have hb := mem_complexOfField2D_vertices_bounds B hc
      exact ⟨(⟨c.row, hb.1⟩, ⟨c.col, hb.2⟩), hc, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  have hcard :
      (complexOfField2D B).vertices.card =
        (Finset.univ.filter (fun v : Fin (h + 1) × Fin (w + 1) ↦
          (⟨v.1.val, v.2.val⟩ : Coord2D) ∈ (complexOfField2D B).vertices)).card := by
    conv_lhs => rw [hV_eq]
    rw [Finset.card_image_of_injective]
    intro v₁ v₂ hv
    have h1 := congrArg Coord2D.row hv
    have h2 := congrArg Coord2D.col hv
    ext <;> simpa using ‹_›
  rw [hcard]
  have hpt : ∀ v : Fin (h + 1) × Fin (w + 1),
      localV8 (vertexNeighborhood2D B v) =
        if (⟨v.1.val, v.2.val⟩ : Coord2D) ∈ (complexOfField2D B).vertices then 1 else 0 := by
    intro v
    rw [localV8]
    have hiff :
        ((vertexNeighborhood2D B v).cell (0, 0) || (vertexNeighborhood2D B v).cell (0, 1) ||
         (vertexNeighborhood2D B v).cell (1, 0) || (vertexNeighborhood2D B v).cell (1, 1)) = true ↔
        (⟨v.1.val, v.2.val⟩ : Coord2D) ∈ (complexOfField2D B).vertices := by
      rw [mem_complexOfField2D_vertices_iff]
      simp only [vertexNeighborhood2D_cell_00, vertexNeighborhood2D_cell_01,
        vertexNeighborhood2D_cell_10, vertexNeighborhood2D_cell_11, Bool.or_eq_true]
      tauto
    simp only [hiff]
  simp_rw [hpt]
  simp

/-- Summing `localE` over all $(h + 1)(w + 1)$ grid vertices equals the global edge count $E$. -/
theorem sum_localE_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localE (vertexNeighborhood2D B v)) =
      ((complexOfField2D B).edges.card : ℚ) := by
  have hbounds : ∀ e ∈ (complexOfField2D B).edges, match e with
      | .horiz i j => i < h + 1 ∧ j < w
      | .vert i j => i < h ∧ j < w + 1 := by
    intro e he
    have hb := mem_complexOfField2D_edges_bounds B he
    cases e <;> exact hb
  rw [← sum_halfEdge2D_eq_card (complexOfField2D B).edges hbounds]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [localE]
  simp only [vertexNeighborhood2D_cell_00, vertexNeighborhood2D_cell_01,
    vertexNeighborhood2D_cell_10, vertexNeighborhood2D_cell_11, mem_complexOfField2D_edges_iff]
  have hL :
      (sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) ||
       sampleField2D B v.1.val ((v.2.val : ℤ) - 1)) = true ↔
      (0 < v.2.val ∧
       (sampleField2D B ((v.1.val : ℤ) - 1) (v.2.val - 1 : ℕ) = true ∨
        sampleField2D B v.1.val (v.2.val - 1 : ℕ) = true)) := by
    by_cases hj : 0 < v.2.val
    · have hcast : ((v.2.val - 1 : ℕ) : ℤ) = (v.2.val : ℤ) - 1 := by omega
      simp [hj, hcast, Bool.or_eq_true]
    · have hj0 : v.2.val = 0 := by omega
      simp [hj0, sampleField2D_of_neg_col]
  have hT :
      (sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) ||
       sampleField2D B ((v.1.val : ℤ) - 1) v.2.val) = true ↔
      (0 < v.1.val ∧
       (sampleField2D B (v.1.val - 1 : ℕ) ((v.2.val : ℤ) - 1) = true ∨
        sampleField2D B (v.1.val - 1 : ℕ) v.2.val = true)) := by
    by_cases hi : 0 < v.1.val
    · have hcast : ((v.1.val - 1 : ℕ) : ℤ) = (v.1.val : ℤ) - 1 := by omega
      simp [hi, hcast, Bool.or_eq_true]
    · have hi0 : v.1.val = 0 := by omega
      simp [hi0, sampleField2D_of_neg_row]
  simp only [hL, hT, Bool.or_eq_true]

/-- Generic shifted-sum identity for `Fin (n + 1)` indexed by `d : Fin 2`:
both `i ↦ f (i - 1)` (zero at `i = 0`) and `i ↦ f i` (zero at `i = n`) sum to `∑ k : Fin n, f k`.
-/
private theorem sum_fin_shift {n : ℕ} (g : ℤ → ℚ) (hneg : g (-1) = 0) (hhi : g n = 0)
    (d : Fin 2) :
    (∑ i : Fin (n + 1), g ((i.val : ℤ) - 1 + d.val)) = ∑ k : Fin n, g k.val := by
  fin_cases d
  · rw [Fin.sum_univ_succ]
    simp [hneg]
  · rw [Fin.sum_univ_castSucc]
    simp [hhi]

/-- Summing the indicator of `sampleField2D B` shifted by any quadrant `(dr, dc)` over all
$(h + 1)(w + 1)$ vertices counts every active face of `B` exactly once. -/
private theorem sum_sampleField2D_shifted {h w : ℕ} (B : Fin h → Fin w → Bool) (dr dc : Fin 2) :
    (∑ v : Fin (h + 1) × Fin (w + 1),
      if sampleField2D B ((v.1.val : ℤ) - 1 + dr.val) ((v.2.val : ℤ) - 1 + dc.val)
      then (1 : ℚ) else 0) =
    ∑ i : Fin h, ∑ j : Fin w, if B i j then (1 : ℚ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hrow := sum_fin_shift (n := h)
    (fun r ↦ ∑ j : Fin (w + 1),
      if sampleField2D B r ((j.val : ℤ) - 1 + dc.val) then (1 : ℚ) else 0)
    (by simp [sampleField2D_of_neg_row])
    (by simp [sampleField2D_of_ge_row]) dr
  rw [hrow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol := sum_fin_shift (n := w)
    (fun c ↦ if sampleField2D B i.val c then (1 : ℚ) else 0)
    (by simp [sampleField2D_of_neg_col])
    (by simp [sampleField2D_of_ge_col]) dc
  rw [hcol]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [sampleField2D_of_lt]

/-- Summing `localF` over all $(h + 1)(w + 1)$ grid vertices equals the global face count $F$. -/
theorem sum_localF_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localF (vertexNeighborhood2D B v)) =
      ((complexOfField2D B).faces.card : ℚ) := by
  have hsum :
      (∑ v : Fin (h + 1) × Fin (w + 1), localF (vertexNeighborhood2D B v)) =
      ∑ i : Fin h, ∑ j : Fin w, if B i j then (1 : ℚ) else 0 := by
    simp only [localF, vertexNeighborhood2D_cell]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have h00 := sum_sampleField2D_shifted B 0 0
    have h01 := sum_sampleField2D_shifted B 0 1
    have h10 := sum_sampleField2D_shifted B 1 0
    have h11 := sum_sampleField2D_shifted B 1 1
    rw [h00, h01, h10, h11]
    ring
  rw [hsum]
  have hF_eq :
      (complexOfField2D B).faces =
        (Finset.univ.filter (fun p : Fin h × Fin w ↦ B p.1 p.2 = true)).image
          (fun p ↦ ⟨p.1.val, p.2.val⟩) := by
    ext f
    rw [mem_complexOfField2D_faces_iff, Finset.mem_image, sampleField2D_eq_true_iff]
    constructor
    · rintro ⟨i, j, h1, h2, hB⟩
      refine ⟨(i, j), by simp [hB], ?_⟩
      ext <;> dsimp <;> omega
    · rintro ⟨⟨i, j⟩, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨i, j, rfl, rfl, hp⟩
  have hcard :
      (complexOfField2D B).faces.card =
        (Finset.univ.filter (fun p : Fin h × Fin w ↦ B p.1 p.2 = true)).card := by
    rw [hF_eq, Finset.card_image_of_injective]
    intro p₁ p₂ hp
    have h1 := congrArg Coord2D.row hp
    have h2 := congrArg Coord2D.col hp
    ext <;> simpa using ‹_›
  rw [hcard]
  have hprod :
      (∑ i : Fin h, ∑ j : Fin w, if B i j = true then (1 : ℚ) else 0) =
      ∑ p : Fin h × Fin w, if B p.1 p.2 = true then (1 : ℚ) else 0 :=
    (Fintype.sum_prod_type (fun p : Fin h × Fin w ↦ if B p.1 p.2 = true then (1 : ℚ) else 0)).symm
  rw [hprod]
  simp

/-- Global 2D 8-connected Euler characteristic decomposition theorem (`main.tex:241`):
summing `localEC8` over all $(h + 1)(w + 1)$ grid vertices equals `(complexOfField2D B).eulerChar`.
-/
theorem sum_localEC8_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localEC8 (vertexNeighborhood2D B v)) =
      ((complexOfField2D B).eulerChar : ℚ) := by
  simp only [localEC8, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_localV8_eq, sum_localE_eq, sum_localF_eq, CubicalComplex2D.eulerChar_eq]
  push_cast
  rfl

/-- Global 2D area decomposition theorem: summing `localArea2D` over all $(h + 1)(w + 1)$ grid
vertices equals `area2D B`. -/
theorem sum_localArea2D_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localArea2D (vertexNeighborhood2D B v)) =
      (area2D B : ℚ) := by
  rw [area2D_eq_faces_card]
  exact sum_localF_eq B

/-- Global 2D perimeter decomposition theorem (`main.tex:215`): summing `localPerimeter2D` over all
$(h + 1)(w + 1)$ grid vertices equals the global boundary perimeter `perimeter2D B`. -/
theorem sum_localPerimeter2D_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localPerimeter2D (vertexNeighborhood2D B v)) =
      (perimeter2D B : ℚ) := by
  rw [perimeter2D_eq_card]
  have hbounds : ∀ e ∈ boundaryEdges2D B, match e with
      | .horiz i j => i < h + 1 ∧ j < w
      | .vert i j => i < h ∧ j < w + 1 := by
    intro e he
    have he' : e ∈ (complexOfField2D B).edges := by
      rw [mem_boundaryEdges2D_iff] at he
      rw [mem_complexOfField2D_edges_iff]
      cases e with
      | horiz i j =>
        cases h1 : sampleField2D B ((i : ℤ) - 1) j <;> cases h2 : sampleField2D B i j <;>
          simp_all
      | vert i j =>
        cases h1 : sampleField2D B i ((j : ℤ) - 1) <;> cases h2 : sampleField2D B i j <;>
          simp_all
    have hb := mem_complexOfField2D_edges_bounds B he'
    cases e <;> exact hb
  rw [← sum_halfEdge2D_eq_card (boundaryEdges2D B) hbounds]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [localPerimeter2D]
  simp only [vertexNeighborhood2D_cell_00, vertexNeighborhood2D_cell_01,
    vertexNeighborhood2D_cell_10, vertexNeighborhood2D_cell_11, mem_boundaryEdges2D_iff]
  have hL :
      (sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) ≠
       sampleField2D B v.1.val ((v.2.val : ℤ) - 1)) ↔
      (0 < v.2.val ∧
       sampleField2D B ((v.1.val : ℤ) - 1) (v.2.val - 1 : ℕ) ≠
       sampleField2D B v.1.val (v.2.val - 1 : ℕ)) := by
    by_cases hj : 0 < v.2.val
    · have hcast : ((v.2.val - 1 : ℕ) : ℤ) = (v.2.val : ℤ) - 1 := by omega
      simp [hj, hcast]
    · have hj0 : v.2.val = 0 := by omega
      simp [hj0, sampleField2D_of_neg_col]
  have hT :
      (sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) ≠
       sampleField2D B ((v.1.val : ℤ) - 1) v.2.val) ↔
      (0 < v.1.val ∧
       sampleField2D B (v.1.val - 1 : ℕ) ((v.2.val : ℤ) - 1) ≠
       sampleField2D B (v.1.val - 1 : ℕ) v.2.val) := by
    by_cases hi : 0 < v.1.val
    · have hcast : ((v.1.val - 1 : ℕ) : ℤ) = (v.1.val : ℤ) - 1 := by omega
      simp [hi, hcast]
    · have hi0 : v.1.val = 0 := by omega
      simp [hi0, sampleField2D_of_neg_row]
  simp only [hL, hT]

/-- Summing `localInteriorE` over all $(h + 1)(w + 1)$ grid vertices equals the number of interior
edges shared by two active faces. -/
theorem sum_localInteriorE_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localInteriorE (vertexNeighborhood2D B v)) =
      ((interiorEdges2D B).card : ℚ) := by
  have hbounds : ∀ e ∈ interiorEdges2D B, match e with
      | .horiz i j => i < h + 1 ∧ j < w
      | .vert i j => i < h ∧ j < w + 1 := by
    intro e he
    have he' : e ∈ (complexOfField2D B).edges := by
      rw [mem_interiorEdges2D_iff] at he
      rw [mem_complexOfField2D_edges_iff]
      cases e with
      | horiz i j => exact Or.inl he.1
      | vert i j => exact Or.inl he.1
    have hb := mem_complexOfField2D_edges_bounds B he'
    cases e <;> exact hb
  rw [← sum_halfEdge2D_eq_card (interiorEdges2D B) hbounds]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [localInteriorE]
  simp only [vertexNeighborhood2D_cell_00, vertexNeighborhood2D_cell_01,
    vertexNeighborhood2D_cell_10, vertexNeighborhood2D_cell_11, mem_interiorEdges2D_iff]
  have hL :
      (sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) &&
       sampleField2D B v.1.val ((v.2.val : ℤ) - 1)) = true ↔
      (0 < v.2.val ∧
       (sampleField2D B ((v.1.val : ℤ) - 1) (v.2.val - 1 : ℕ) = true ∧
        sampleField2D B v.1.val (v.2.val - 1 : ℕ) = true)) := by
    by_cases hj : 0 < v.2.val
    · have hcast : ((v.2.val - 1 : ℕ) : ℤ) = (v.2.val : ℤ) - 1 := by omega
      simp [hj, hcast, Bool.and_eq_true]
    · have hj0 : v.2.val = 0 := by omega
      simp [hj0, sampleField2D_of_neg_col]
  have hT :
      (sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) &&
       sampleField2D B ((v.1.val : ℤ) - 1) v.2.val) = true ↔
      (0 < v.1.val ∧
       (sampleField2D B (v.1.val - 1 : ℕ) ((v.2.val : ℤ) - 1) = true ∧
        sampleField2D B (v.1.val - 1 : ℕ) v.2.val = true)) := by
    by_cases hi : 0 < v.1.val
    · have hcast : ((v.1.val - 1 : ℕ) : ℤ) = (v.1.val : ℤ) - 1 := by omega
      simp [hi, hcast, Bool.and_eq_true]
    · have hi0 : v.1.val = 0 := by omega
      simp [hi0, sampleField2D_of_neg_row]
  simp only [hL, hT, Bool.and_eq_true]

/-- Global 2D primal 4-connected Euler characteristic decomposition theorem. -/
theorem sum_localEC4_eq_primal {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localEC4 (vertexNeighborhood2D B v)) =
      (eulerChar4C B : ℚ) := by
  have hpinch :
      (∑ v : Fin (h + 1) × Fin (w + 1),
        if isDiagonal2D (vertexNeighborhood2D B v) then (1 : ℚ) else 0) =
      ((pinchVertices2D B).card : ℚ) := by
    have hpt : ∀ v : Fin (h + 1) × Fin (w + 1),
        isDiagonal2D (vertexNeighborhood2D B v) = true ↔ v ∈ pinchVertices2D B := by
      intro v
      rw [isDiagonal2D, mem_pinchVertices2D_iff]
      simp only [vertexNeighborhood2D_cell_00, vertexNeighborhood2D_cell_01,
        vertexNeighborhood2D_cell_10, vertexNeighborhood2D_cell_11]
      cases sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) <;>
        cases sampleField2D B ((v.1.val : ℤ) - 1) v.2.val <;>
        cases sampleField2D B v.1.val ((v.2.val : ℤ) - 1) <;>
        cases sampleField2D B v.1.val v.2.val <;> simp
    simp_rw [hpt]
    simp
  simp only [localEC4, localV4, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_localV8_eq, hpinch, sum_localE_eq, sum_localF_eq, eulerChar4C_eq]
  push_cast
  rfl

/-- Global 2D dual 4-connected Euler characteristic decomposition theorem. -/
theorem sum_localEC4_eq_dual {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1), localEC4 (vertexNeighborhood2D B v)) =
      (dualEulerChar4C B : ℚ) := by
  have hfull :
      (∑ v : Fin (h + 1) × Fin (w + 1),
        if (vertexNeighborhood2D B v).cell (0, 0) &&
           (vertexNeighborhood2D B v).cell (0, 1) &&
           (vertexNeighborhood2D B v).cell (1, 0) &&
           (vertexNeighborhood2D B v).cell (1, 1)
        then (1 : ℚ) else 0) = ((fullBlocks2D B).card : ℚ) := by
    have hpt : ∀ v : Fin (h + 1) × Fin (w + 1),
        ((vertexNeighborhood2D B v).cell (0, 0) &&
         (vertexNeighborhood2D B v).cell (0, 1) &&
         (vertexNeighborhood2D B v).cell (1, 0) &&
         (vertexNeighborhood2D B v).cell (1, 1)) = true ↔ v ∈ fullBlocks2D B := by
      intro v
      rw [mem_fullBlocks2D_iff]
      simp only [vertexNeighborhood2D_cell_00, vertexNeighborhood2D_cell_01,
        vertexNeighborhood2D_cell_10, vertexNeighborhood2D_cell_11, Bool.and_eq_true, and_assoc]
    simp_rw [hpt]
    simp
  simp_rw [localEC4_eq_dual_local]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_localF_eq,
    sum_localInteriorE_eq, hfull, dualEulerChar4C_eq]
  push_cast
  rfl

/-- Primal and dual definitions of the 4-connected 2D Euler characteristic coincide identically. -/
theorem eulerChar4C_eq_dualEulerChar4C {h w : ℕ} (B : Fin h → Fin w → Bool) :
    eulerChar4C B = dualEulerChar4C B := by
  have hq : (eulerChar4C B : ℚ) = (dualEulerChar4C B : ℚ) :=
    (sum_localEC4_eq_primal B).symm.trans (sum_localEC4_eq_dual B)
  exact_mod_cast hq

/-! ## Pattern-Count Aggregation and Back-Calculation -/

/-- Number of grid vertices of `B` whose $2 \times 2$ neighborhood has symmetry type `p`. -/
def patternCount2D {h w : ℕ} (B : Fin h → Fin w → Bool) (p : Pattern2D) : ℕ :=
  (Finset.univ.filter fun v : Fin (h + 1) × Fin (w + 1) ↦
    classify2D (vertexNeighborhood2D B v) = p).card

/-- Grouping a sum of any pattern-dependent weight function by the 6 symmetry classes. -/
theorem sum_weight_eq_sum_patternCount2D {h w : ℕ} (B : Fin h → Fin w → Bool)
    (weight : Pattern2D → ℚ) :
    (∑ v : Fin (h + 1) × Fin (w + 1), weight (classify2D (vertexNeighborhood2D B v))) =
      ∑ p : Pattern2D, (patternCount2D B p : ℚ) * weight p := by
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (h + 1) × Fin (w + 1))))
    (t := (Finset.univ : Finset Pattern2D))
    (g := fun v ↦ classify2D (vertexNeighborhood2D B v))
    (f := fun v ↦ weight (classify2D (vertexNeighborhood2D B v)))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hpart]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hconst :
      (∑ x ∈ Finset.univ.filter (fun v : Fin (h + 1) × Fin (w + 1) ↦
          classify2D (vertexNeighborhood2D B v) = p),
        weight (classify2D (vertexNeighborhood2D B x))) =
      ∑ _x ∈ Finset.univ.filter (fun v : Fin (h + 1) × Fin (w + 1) ↦
          classify2D (vertexNeighborhood2D B v) = p), weight p :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, patternCount2D]

/-- Back-calculation identity for the empty 2D pattern `Q₀` (`main.tex:295`):
the counts of all 6 patterns sum to the total number of grid vertices `(h + 1) * (w + 1)`. -/
theorem sum_patternCount2D_eq_total_vertices {h w : ℕ} (B : Fin h → Fin w → Bool) :
    ∑ p : Pattern2D, patternCount2D B p = (h + 1) * (w + 1) := by
  have hq := sum_weight_eq_sum_patternCount2D B (fun _ ↦ (1 : ℚ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at hq
  exact_mod_cast hq.symm

/-- Exact weighted-sum formula for 8-connected 2D Euler characteristic via `patternCount2D`. -/
theorem eulerChar8C_eq_weighted_patternCount2D {h w : ℕ} (B : Fin h → Fin w → Bool) :
    ((complexOfField2D B).eulerChar : ℚ) =
      ∑ p : Pattern2D, (patternCount2D B p : ℚ) * table1EC8 p := by
  rw [← sum_localEC8_eq]
  simp_rw [localEC8_eq_table1]
  exact sum_weight_eq_sum_patternCount2D B table1EC8

/-- Exact weighted-sum formula for 4-connected 2D Euler characteristic via `patternCount2D`. -/
theorem eulerChar4C_eq_weighted_patternCount2D {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (eulerChar4C B : ℚ) =
      ∑ p : Pattern2D, (patternCount2D B p : ℚ) * table1EC4 p := by
  rw [← sum_localEC4_eq_primal]
  simp_rw [localEC4_eq_table1]
  exact sum_weight_eq_sum_patternCount2D B table1EC4

/-- Exact weighted-sum formula for 2D perimeter via `patternCount2D`. -/
theorem perimeter2D_eq_weighted_patternCount2D {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (perimeter2D B : ℚ) =
      ∑ p : Pattern2D, (patternCount2D B p : ℚ) * table1Perimeter p := by
  rw [← sum_localPerimeter2D_eq]
  simp_rw [localPerimeter2D_eq_table1]
  exact sum_weight_eq_sum_patternCount2D B table1Perimeter

/-- Exact weighted-sum formula for 2D area via `patternCount2D`. -/
theorem area2D_eq_weighted_patternCount2D {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (area2D B : ℚ) =
      ∑ p : Pattern2D, (patternCount2D B p : ℚ) * table1Area p := by
  rw [← sum_localArea2D_eq]
  simp_rw [localArea2D_eq_table1]
  exact sum_weight_eq_sum_patternCount2D B table1Area

/-- `activeCount2D N` equals the number of active cells in `Fin 2 × Fin 2`. -/
theorem activeCount2D_eq_card (N : Neighborhood2D) :
    activeCount2D N = (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ N.cell p = true).card := by
  cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    rw [neighborhood2D_eq_mkNbhd2D N, h00, h01, h10, h11] <;> decide

/-- Characterization of `classify2D` by active count and diagonal adjacency. -/
theorem classify2D_eq_iff (N : Neighborhood2D) (p : Pattern2D) :
    classify2D N = p ↔
      match p with
      | .q0 => activeCount2D N = 0
      | .q1 => activeCount2D N = 1
      | .q2 => activeCount2D N = 2 ∧ isDiagonal2D N = false
      | .qd => activeCount2D N = 2 ∧ isDiagonal2D N = true
      | .q3 => activeCount2D N = 3
      | .q4 => activeCount2D N = 4 := by
  cases p <;>
    cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    simp [classify2D, activeCount2D, isDiagonal2D, h00, h01, h10, h11]

/-- Characterization of `isDiagonal2D N = true`: the active cells are a diagonally opposite pair.
-/
theorem isDiagonal2D_eq_true_iff (N : Neighborhood2D) :
    isDiagonal2D N = true ↔
      (N.cell (0, 0) = true ∧ N.cell (1, 1) = true ∧
       N.cell (0, 1) = false ∧ N.cell (1, 0) = false) ∨
      (N.cell (0, 1) = true ∧ N.cell (1, 0) = true ∧
       N.cell (0, 0) = false ∧ N.cell (1, 1) = false) := by
  cases h00 : N.cell (0, 0) <;> cases h01 : N.cell (0, 1) <;>
    cases h10 : N.cell (1, 0) <;> cases h11 : N.cell (1, 1) <;>
    simp [isDiagonal2D, h00, h01, h10, h11]

/-- Indicator-sum formula for `patternCount2D`. -/
theorem patternCount2D_eq_sum {h w : ℕ} (B : Fin h → Fin w → Bool) (p : Pattern2D) :
    (patternCount2D B p : ℤ) =
      ∑ v : Fin (h + 1) × Fin (w + 1),
        if classify2D (vertexNeighborhood2D B v) = p then (1 : ℤ) else 0 := by
  rw [patternCount2D]
  simp

/-- The empty pattern `q0` contributes zero to all Table 1 descriptors (`main.tex:295`). -/
theorem table1_q0_zero :
    table1EC8 .q0 = 0 ∧ table1EC4 .q0 = 0 ∧ table1Perimeter .q0 = 0 ∧ table1Area .q0 = 0 := by
  decide

end Papers.arxiv_2311_11740
