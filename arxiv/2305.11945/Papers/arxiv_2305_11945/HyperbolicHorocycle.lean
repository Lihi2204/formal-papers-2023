module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
public import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicMorse
public import PaperLib.NumberTheory.Modular.HorocycleDistance
public import PaperLib.NumberTheory.Modular.FordCircle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Upper Half-Plane, Cayley Transform, Horocycles, and Signed Distance

Formalization of the ideal boundary $\partial \mathbb{H}^2 = \mathrm{OnePoint}\,\mathbb{R}$,
strict counterclockwise cyclic order on triples and quadruples, the Cayley transform to the
Poincaré unit disk `TauCeti.PoincareDisc`, horocycles and closed horoballs in $\mathbb{H}^2$
and $\mathbb{D}$, signed horocycle distance with its complete tangency / intersection /
disjointness trichotomy, and the isometric action `MulAction SL(2, ℝ) Horocycle` in Section 2
of Manturov and Wan (`arXiv:2305.11945`).
-/

namespace Papers.arxiv_2305_11945

open Complex UpperHalfPlane OnePoint
open scoped MatrixGroups

public section

/-! ### Strict counterclockwise cyclic order on `IdealBoundary = OnePoint ℝ` -/

/-- Strict counterclockwise cyclic order on a triple of ideal boundary points in
`IdealBoundary = OnePoint ℝ`, keeping $\mathbb{H}^2$ on the left. -/
def CyclicOrder3 (A B C : IdealBoundary) : Prop :=
  match A, B, C with
  | (r₁ : ℝ), (r₂ : ℝ), (r₃ : ℝ) =>
      (r₁ < r₂ ∧ r₂ < r₃) ∨ (r₂ < r₃ ∧ r₃ < r₁) ∨ (r₃ < r₁ ∧ r₁ < r₂)
  | (r₁ : ℝ), (r₂ : ℝ), ∞ => r₁ < r₂
  | ∞, (r₂ : ℝ), (r₃ : ℝ) => r₂ < r₃
  | (r₁ : ℝ), ∞, (r₃ : ℝ) => r₃ < r₁
  | _, _, _ => False

/-- Strict counterclockwise cyclic order on a quadruple `(A, B, C, D)` of ideal boundary points
in `IdealBoundary = OnePoint ℝ`. -/
def CyclicOrder4 (A B C D : IdealBoundary) : Prop :=
  match A, B, C, D with
  | (r₁ : ℝ), (r₂ : ℝ), (r₃ : ℝ), (r₄ : ℝ) =>
      (r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄) ∨
      (r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₁) ∨
      (r₃ < r₄ ∧ r₄ < r₁ ∧ r₁ < r₂) ∨
      (r₄ < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃)
  | (r₁ : ℝ), (r₂ : ℝ), (r₃ : ℝ), ∞ => r₁ < r₂ ∧ r₂ < r₃
  | ∞, (r₂ : ℝ), (r₃ : ℝ), (r₄ : ℝ) => r₂ < r₃ ∧ r₃ < r₄
  | (r₁ : ℝ), ∞, (r₃ : ℝ), (r₄ : ℝ) => r₃ < r₄ ∧ r₄ < r₁
  | (r₁ : ℝ), (r₂ : ℝ), ∞, (r₄ : ℝ) => r₄ < r₁ ∧ r₁ < r₂
  | _, _, _, _ => False

/-- Unfolding lemma for `CyclicOrder3`. -/
theorem cyclicOrder3_def (A B C : IdealBoundary) :
    CyclicOrder3 A B C ↔
      match A, B, C with
      | (r₁ : ℝ), (r₂ : ℝ), (r₃ : ℝ) =>
          (r₁ < r₂ ∧ r₂ < r₃) ∨ (r₂ < r₃ ∧ r₃ < r₁) ∨ (r₃ < r₁ ∧ r₁ < r₂)
      | (r₁ : ℝ), (r₂ : ℝ), ∞ => r₁ < r₂
      | ∞, (r₂ : ℝ), (r₃ : ℝ) => r₂ < r₃
      | (r₁ : ℝ), ∞, (r₃ : ℝ) => r₃ < r₁
      | _, _, _ => False := Iff.rfl

@[simp]
theorem cyclicOrder3_coe_coe_coe (r₁ r₂ r₃ : ℝ) :
    CyclicOrder3 (r₁ : IdealBoundary) (r₂ : IdealBoundary) (r₃ : IdealBoundary) ↔
      (r₁ < r₂ ∧ r₂ < r₃) ∨ (r₂ < r₃ ∧ r₃ < r₁) ∨ (r₃ < r₁ ∧ r₁ < r₂) := Iff.rfl

@[simp]
theorem cyclicOrder3_coe_coe_infty (r₁ r₂ : ℝ) :
    CyclicOrder3 (r₁ : IdealBoundary) (r₂ : IdealBoundary) ∞ ↔ r₁ < r₂ := Iff.rfl

@[simp]
theorem cyclicOrder3_infty_coe_coe (r₂ r₃ : ℝ) :
    CyclicOrder3 ∞ (r₂ : IdealBoundary) (r₃ : IdealBoundary) ↔ r₂ < r₃ := Iff.rfl

@[simp]
theorem cyclicOrder3_coe_infty_coe (r₁ r₃ : ℝ) :
    CyclicOrder3 (r₁ : IdealBoundary) ∞ (r₃ : IdealBoundary) ↔ r₃ < r₁ := Iff.rfl

/-- Unfolding lemma for `CyclicOrder4`. -/
theorem cyclicOrder4_def (A B C D : IdealBoundary) :
    CyclicOrder4 A B C D ↔
      match A, B, C, D with
      | (r₁ : ℝ), (r₂ : ℝ), (r₃ : ℝ), (r₄ : ℝ) =>
          (r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄) ∨
          (r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₁) ∨
          (r₃ < r₄ ∧ r₄ < r₁ ∧ r₁ < r₂) ∨
          (r₄ < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃)
      | (r₁ : ℝ), (r₂ : ℝ), (r₃ : ℝ), ∞ => r₁ < r₂ ∧ r₂ < r₃
      | ∞, (r₂ : ℝ), (r₃ : ℝ), (r₄ : ℝ) => r₂ < r₃ ∧ r₃ < r₄
      | (r₁ : ℝ), ∞, (r₃ : ℝ), (r₄ : ℝ) => r₃ < r₄ ∧ r₄ < r₁
      | (r₁ : ℝ), (r₂ : ℝ), ∞, (r₄ : ℝ) => r₄ < r₁ ∧ r₁ < r₂
      | _, _, _, _ => False := Iff.rfl

@[simp]
theorem cyclicOrder4_coe_coe_coe_coe (r₁ r₂ r₃ r₄ : ℝ) :
    CyclicOrder4 (r₁ : IdealBoundary) (r₂ : IdealBoundary)
      (r₃ : IdealBoundary) (r₄ : IdealBoundary) ↔
      (r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄) ∨
      (r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₁) ∨
      (r₃ < r₄ ∧ r₄ < r₁ ∧ r₁ < r₂) ∨
      (r₄ < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃) := Iff.rfl

@[simp]
theorem cyclicOrder4_coe_coe_coe_infty (r₁ r₂ r₃ : ℝ) :
    CyclicOrder4 (r₁ : IdealBoundary) (r₂ : IdealBoundary) (r₃ : IdealBoundary) ∞ ↔
      r₁ < r₂ ∧ r₂ < r₃ := Iff.rfl

@[simp]
theorem cyclicOrder4_infty_coe_coe_coe (r₂ r₃ r₄ : ℝ) :
    CyclicOrder4 ∞ (r₂ : IdealBoundary) (r₃ : IdealBoundary) (r₄ : IdealBoundary) ↔
      r₂ < r₃ ∧ r₃ < r₄ := Iff.rfl

@[simp]
theorem cyclicOrder4_coe_infty_coe_coe (r₁ r₃ r₄ : ℝ) :
    CyclicOrder4 (r₁ : IdealBoundary) ∞ (r₃ : IdealBoundary) (r₄ : IdealBoundary) ↔
      r₃ < r₄ ∧ r₄ < r₁ := Iff.rfl

@[simp]
theorem cyclicOrder4_coe_coe_infty_coe (r₁ r₂ r₄ : ℝ) :
    CyclicOrder4 (r₁ : IdealBoundary) (r₂ : IdealBoundary) ∞ (r₄ : IdealBoundary) ↔
      r₄ < r₁ ∧ r₁ < r₂ := Iff.rfl

/-- Cyclic invariance of `CyclicOrder3` under one left shift. -/
theorem CyclicOrder3.rotate {A B C : IdealBoundary} (h : CyclicOrder3 A B C) :
    CyclicOrder3 B C A := by
  cases A <;> cases B <;> cases C <;> simp only [CyclicOrder3] at h ⊢ <;> tauto

private lemma not_cyclicOrder3_self_ab (A C : IdealBoundary) : ¬CyclicOrder3 A A C := by
  cases A <;> cases C <;> simp only [CyclicOrder3] <;>
    intro h <;> first | exact h | linarith | (rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)

/-- First and second vertices of a strictly cyclically ordered triple are distinct. -/
theorem CyclicOrder3.ne_ab {A B C : IdealBoundary} (h : CyclicOrder3 A B C) : A ≠ B :=
  fun hEq => not_cyclicOrder3_self_ab A C (hEq ▸ h)

/-- Second and third vertices of a strictly cyclically ordered triple are distinct. -/
theorem CyclicOrder3.ne_bc {A B C : IdealBoundary} (h : CyclicOrder3 A B C) : B ≠ C :=
  h.rotate.ne_ab

/-- First and third vertices of a strictly cyclically ordered triple are distinct. -/
theorem CyclicOrder3.ne_ac {A B C : IdealBoundary} (h : CyclicOrder3 A B C) : A ≠ C :=
  h.rotate.rotate.ne_ab.symm

/-- Cyclic invariance of `CyclicOrder4` under one left shift. -/
theorem CyclicOrder4.rotate {A B C D : IdealBoundary} (h : CyclicOrder4 A B C D) :
    CyclicOrder4 B C D A := by
  cases A <;> cases B <;> cases C <;> cases D <;> simp only [CyclicOrder4] at h ⊢ <;> tauto

private lemma not_cyclicOrder4_self_ab (A C D : IdealBoundary) : ¬CyclicOrder4 A A C D := by
  cases A <;> cases C <;> cases D <;> simp only [CyclicOrder4] <;>
    intro h <;> first | exact h | linarith |
      (rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith)

private lemma not_cyclicOrder4_self_ac (A B D : IdealBoundary) : ¬CyclicOrder4 A B A D := by
  cases A <;> cases B <;> cases D <;> simp only [CyclicOrder4] <;>
    intro h <;> first | exact h | linarith |
      (rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith)

/-- Distinctness of vertices of a strictly cyclically ordered quadruple. -/
theorem CyclicOrder4.ne_ab {A B C D : IdealBoundary} (h : CyclicOrder4 A B C D) : A ≠ B :=
  fun hEq => not_cyclicOrder4_self_ab A C D (hEq ▸ h)

theorem CyclicOrder4.ne_ac {A B C D : IdealBoundary} (h : CyclicOrder4 A B C D) : A ≠ C :=
  fun hEq => not_cyclicOrder4_self_ac A B D (hEq ▸ h)

theorem CyclicOrder4.ne_ad {A B C D : IdealBoundary} (h : CyclicOrder4 A B C D) : A ≠ D :=
  h.rotate.rotate.rotate.ne_ab.symm

theorem CyclicOrder4.ne_bc {A B C D : IdealBoundary} (h : CyclicOrder4 A B C D) : B ≠ C :=
  h.rotate.ne_ab

theorem CyclicOrder4.ne_bd {A B C D : IdealBoundary} (h : CyclicOrder4 A B C D) : B ≠ D :=
  h.rotate.ne_ac

theorem CyclicOrder4.ne_cd {A B C D : IdealBoundary} (h : CyclicOrder4 A B C D) : C ≠ D :=
  h.rotate.rotate.ne_ab

/-- Four ideal boundary points satisfy `CyclicOrder4` whenever every ordered triple satisfies
`CyclicOrder3`. -/
theorem cyclicOrder4_of_cyclicOrder3 {A B C D : IdealBoundary}
    (h123 : CyclicOrder3 A B C) (h124 : CyclicOrder3 A B D)
    (h134 : CyclicOrder3 A C D) (h234 : CyclicOrder3 B C D) :
    CyclicOrder4 A B C D := by
  cases A <;> cases B <;> cases C <;> cases D <;>
    simp only [CyclicOrder3, CyclicOrder4] at h123 h124 h134 h234 ⊢
  all_goals try exact ⟨by linarith, by linarith⟩
  rcases h123 with ⟨h12, h23⟩ | ⟨h23, h31⟩ | ⟨h31, h12⟩ <;>
    rcases h124 with ⟨_, h24⟩ | ⟨h24, h41⟩ | ⟨h41, _⟩ <;>
    rcases h134 with ⟨_, h34⟩ | ⟨h34, _⟩ | ⟨_, _⟩ <;>
    rcases h234 with ⟨_, _⟩ | ⟨_, h42⟩ | ⟨h42, _⟩
  all_goals first
    | exact Or.inl ⟨h12, h23, h34⟩
    | exact Or.inr (Or.inl ⟨h23, h34, h41⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨h34, h41, h12⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨h41, h12, h23⟩))
    | linarith

/-! ### Cayley transform and Poincaré disk connections -/

/-- The Cayley transform $z \mapsto (z - i)/(z + i)$ via
`UpperHalfPlane.discCoordinate UpperHalfPlane.I`. -/
noncomputable def cayleyToDisk (z : UpperHalfPlane) : ℂ :=
  UpperHalfPlane.discCoordinate UpperHalfPlane.I z

/-- Formula `cayleyToDisk z = (z - i) / (z + i)`. -/
theorem cayleyToDisk_eq_div (z : UpperHalfPlane) :
    cayleyToDisk z = ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) :=
  TauCeti.UpperHalfPlane.discCoordinate_I_eq z

/-- The Cayley transform maps `UpperHalfPlane` into the open unit disk. -/
theorem norm_cayleyToDisk_lt_one (z : UpperHalfPlane) : ‖cayleyToDisk z‖ < 1 :=
  UpperHalfPlane.norm_discCoordinate_lt_one UpperHalfPlane.I z

/-- The Cayley transform valued in `TauCeti.PoincareDisc`. -/
noncomputable def cayleyToPoincare (z : UpperHalfPlane) : TauCeti.PoincareDisc :=
  Complex.UnitDisc.toPoincare
    (Complex.UnitDisc.mk (cayleyToDisk z) (norm_cayleyToDisk_lt_one z))

/-- Inverse Cayley transform from the open unit disk to `UpperHalfPlane` via
`UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I`. -/
noncomputable def diskToUpperHalfPlane (w : ℂ) (hw : ‖w‖ < 1) : UpperHalfPlane :=
  (UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I).symm (Complex.UnitDisc.mk w hw)

/-- `diskToUpperHalfPlane` is a left inverse to `cayleyToDisk`. -/
theorem diskToUpperHalfPlane_cayleyToDisk (z : UpperHalfPlane) :
    diskToUpperHalfPlane (cayleyToDisk z) (norm_cayleyToDisk_lt_one z) = z := by
  have hsub : Complex.UnitDisc.mk (cayleyToDisk z) (norm_cayleyToDisk_lt_one z) =
      UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I z := by
    ext; rw [Complex.UnitDisc.coe_mk]
    exact (UpperHalfPlane.coe_discCoordinateHomeomorph_apply UpperHalfPlane.I z).symm
  dsimp [diskToUpperHalfPlane]; rw [hsub]
  exact (UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I).symm_apply_apply z

/-- `diskToUpperHalfPlane` is a right inverse to `cayleyToDisk`. -/
theorem cayleyToDisk_diskToUpperHalfPlane (w : ℂ) (hw : ‖w‖ < 1) :
    cayleyToDisk (diskToUpperHalfPlane w hw) = w :=
  (UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm
    UpperHalfPlane.I (Complex.UnitDisc.mk w hw)).trans (Complex.UnitDisc.coe_mk w hw)

/-- Boundary Cayley homeomorphism `IdealBoundary ≃ₜ Circle` via
`TauCeti.UpperHalfPlane.cayleyBoundary`. -/
noncomputable def boundaryCayleyMap : IdealBoundary ≃ₜ Circle :=
  TauCeti.UpperHalfPlane.cayleyBoundary

/-- On real boundary points `r : ℝ`, `boundaryCayleyMap` equals `(r - i) / (r + i)`. -/
theorem boundaryCayleyMap_coe (r : ℝ) :
    (boundaryCayleyMap (r : IdealBoundary) : ℂ) =
      ((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I) := by
  rw [boundaryCayleyMap, TauCeti.UpperHalfPlane.cayleyBoundary_coe, TauCeti.coe_boundaryCayley]

/-- At `∞`, `boundaryCayleyMap` equals `1`. -/
theorem boundaryCayleyMap_infty : boundaryCayleyMap ∞ = 1 :=
  TauCeti.UpperHalfPlane.cayleyBoundary_infty

/-! ### Horocycles, closed horoballs, and Poincaré disk circle characterization -/

/-- Closed horoball bounded by a horocycle `h` in $\mathbb{H}^2$. -/
def memClosedHoroball (h : Horocycle) (z : UpperHalfPlane) : Prop :=
  match h.center with
  | ∞ => h.param ≤ z.im
  | (r : ℝ) => Complex.normSq ((z : ℂ) - r) ≤ h.param * z.im

/-- Every point on a horocycle belongs to its closed horoball. -/
theorem memHorocycle_subset_memClosedHoroball {h : Horocycle} {z : UpperHalfPlane}
    (hz : memHorocycle h z) : memClosedHoroball h z := by
  rcases h with ⟨c, p, hp⟩
  cases c <;> simp only [memHorocycle_def, memClosedHoroball] at hz ⊢
  · exact le_of_eq hz.symm
  · exact le_of_eq hz

/-- Horocycle at $r \in \mathbb{R}$ with diameter $d > 0$ as Euclidean circle centered at
$r + i(d/2)$ of radius $d/2$. -/
theorem memHorocycle_coe_iff_circle (r : ℝ) {d : ℝ} (hd : 0 < d) (z : UpperHalfPlane) :
    memHorocycle ⟨(r : ℝ), d, hd⟩ z ↔
      dist (z : ℂ) ((r : ℂ) + (d / 2 : ℝ) * Complex.I) = d / 2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by linarith), Complex.dist_eq, Complex.sq_norm]
  simp only [memHorocycle_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> linarith [show (z.re - r) * (z.re - r) +
    (z.im - (0 + (d / 2 * 1 + 0 * 0))) * (z.im - (0 + (d / 2 * 1 + 0 * 0))) =
    (z.re - r) * (z.re - r) + z.im * z.im - d * z.im + d / 2 * (d / 2) by ring]

/-- Closed horoball at $r \in \mathbb{R}$ with diameter $d > 0$ as closed Euclidean disk centered at
$r + i(d/2)$ of radius $d/2$. -/
theorem memClosedHoroball_coe_iff_closedBall (r : ℝ) {d : ℝ} (hd : 0 < d) (z : UpperHalfPlane) :
    memClosedHoroball ⟨(r : ℝ), d, hd⟩ z ↔
      dist (z : ℂ) ((r : ℂ) + (d / 2 : ℝ) * Complex.I) ≤ d / 2 := by
  rw [← sq_le_sq₀ dist_nonneg (by linarith), Complex.dist_eq, Complex.sq_norm]
  simp only [memClosedHoroball, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> linarith [show (z.re - r) * (z.re - r) +
    (z.im - (0 + (d / 2 * 1 + 0 * 0))) * (z.im - (0 + (d / 2 * 1 + 0 * 0))) =
    (z.re - r) * (z.re - r) + z.im * z.im - d * z.im + d / 2 * (d / 2) by ring]

/-- Identification of `memHorocycle` at `∞` with `ModularGroup.inftyHorocycle`. -/
theorem memHorocycle_infty_iff_inftyHorocycle {y₀ : ℝ} (hy₀ : 0 < y₀) (z : UpperHalfPlane) :
    memHorocycle ⟨∞, y₀, hy₀⟩ z ↔ z ∈ ModularGroup.inftyHorocycle y₀ :=
  (ModularGroup.mem_inftyHorocycle_iff).symm

/-- Identification of `memHorocycle` at `r : ℝ` with `ModularGroup.realHorocycle`. -/
theorem memHorocycle_coe_iff_realHorocycle (r : ℝ) {d : ℝ} (hd : 0 < d) (z : UpperHalfPlane) :
    memHorocycle ⟨(r : ℝ), d, hd⟩ z ↔
      z ∈ ModularGroup.realHorocycle (r / Real.sqrt d) (1 / Real.sqrt d) := by
  rw [ModularGroup.mem_realHorocycle_iff]
  simp only [memHorocycle_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero]
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hid : (1 / Real.sqrt d * z.re - r / Real.sqrt d) *
      (1 / Real.sqrt d * z.re - r / Real.sqrt d) +
      1 / Real.sqrt d * z.im * (1 / Real.sqrt d * z.im) =
      ((z.re - r) * (z.re - r) + z.im * z.im) / d := by
    calc (1 / Real.sqrt d * z.re - r / Real.sqrt d) *
            (1 / Real.sqrt d * z.re - r / Real.sqrt d) +
            1 / Real.sqrt d * z.im * (1 / Real.sqrt d * z.im)
        = ((z.re - r) * (z.re - r) + z.im * z.im) / (Real.sqrt d ^ 2) := by
            field_simp [hsd]
      _ = ((z.re - r) * (z.re - r) + z.im * z.im) / d := by rw [Real.sq_sqrt hd.le]
  rw [hid, div_eq_iff hd.ne', mul_comm d z.im]

private lemma add_I_ne_zero_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) : w + Complex.I ≠ 0 := by
  intro h; have him := congr_arg Complex.im h; simp at him; linarith

/-- Under $w = (z - i)/(z + i)$, a horocycle at $\infty$ of height $y_0 > 0$ is the Euclidean
circle in $\mathbb{D}$ centered at $y_0 / (y_0 + 1)$ of radius $1 / (y_0 + 1)$. -/
theorem memHorocycle_cayleyToDisk_iff_infty {y₀ : ℝ} (hy₀ : 0 < y₀) (z : UpperHalfPlane) :
    memHorocycle ⟨∞, y₀, hy₀⟩ z ↔
      dist (cayleyToDisk z) ((y₀ / (y₀ + 1) : ℝ) : ℂ) = 1 / (y₀ + 1) := by
  have hy1 : 0 < y₀ + 1 := by linarith
  have hy1c : ((y₀ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy1.ne'
  have hden : (z : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hden_pos : 0 < Complex.normSq ((z : ℂ) + Complex.I) := Complex.normSq_pos.mpr hden
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), Complex.dist_eq, Complex.sq_norm,
    cayleyToDisk_eq_div]
  have hsub : ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) - ((y₀ / (y₀ + 1) : ℝ) : ℂ) =
      ((z : ℂ) - ((2 * y₀ + 1 : ℝ) : ℂ) * Complex.I) /
        (((y₀ + 1 : ℝ) : ℂ) * ((z : ℂ) + Complex.I)) := by
    rw [Complex.ofReal_div]; field_simp [hy1c, hden]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one]; ring
  rw [hsub, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
  have hnum : Complex.normSq ((z : ℂ) - ((2 * y₀ + 1 : ℝ) : ℂ) * Complex.I) =
      Complex.normSq ((z : ℂ) + Complex.I) - 4 * (y₀ + 1) * (z.im - y₀) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  rw [hnum, div_eq_iff (mul_ne_zero (mul_ne_zero hy1.ne' hy1.ne') hden_pos.ne')]
  simp only [memHorocycle_def]
  constructor
  · intro hz; rw [hz]; field_simp [hy1.ne']; ring
  · intro h
    have hmul : 4 * (y₀ + 1) * (z.im - y₀) = 0 := by
      linarith [show (1 / (y₀ + 1)) ^ 2 *
        ((y₀ + 1) * (y₀ + 1) * Complex.normSq ((z : ℂ) + Complex.I)) =
        Complex.normSq ((z : ℂ) + Complex.I) by field_simp [hy1.ne']]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))

/-- Under $w = (z - i)/(z + i)$, a horocycle at $r \in \mathbb{R}$ of diameter $d > 0$ is the
Euclidean circle in $\mathbb{D}$ tangent to $\partial\mathbb{D}$ at $\zeta = (r - i)/(r + i)$
with center $\frac{r^2 + 1}{d + r^2 + 1} \zeta$ and radius $\frac{d}{d + r^2 + 1}$. -/
theorem memHorocycle_cayleyToDisk_iff_coe (r : ℝ) {d : ℝ} (hd : 0 < d) (z : UpperHalfPlane) :
    memHorocycle ⟨(r : ℝ), d, hd⟩ z ↔
      dist (cayleyToDisk z)
        ((((r ^ 2 + 1) / (d + r ^ 2 + 1) : ℝ) : ℂ) *
          (((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I))) =
          d / (d + r ^ 2 + 1) := by
  have hden_r : (r : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg le_rfl
  have hden_z : (z : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hsum : 0 < d + r ^ 2 + 1 := by positivity
  have hsumc : ((d + r ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum.ne'
  have hr2 : 0 < r ^ 2 + 1 := by positivity
  have hnr : Complex.normSq ((r : ℂ) + Complex.I) = r ^ 2 + 1 := by
    simp [Complex.normSq_apply]; ring
  have hnz_pos : 0 < Complex.normSq ((z : ℂ) + Complex.I) := Complex.normSq_pos.mpr hden_z
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), Complex.dist_eq, Complex.sq_norm,
    cayleyToDisk_eq_div]
  let N : ℂ := ((r ^ 2 + 1 : ℝ) : ℂ) * (Complex.I * ((z : ℂ) - r) + Complex.I * ((z : ℂ) - r)) +
    ((d : ℝ) : ℂ) * (((z : ℂ) - Complex.I) * ((r : ℂ) + Complex.I))
  have hsub : ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) -
      (((r ^ 2 + 1) / (d + r ^ 2 + 1) : ℝ) : ℂ) *
        (((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I)) =
      N / (((d + r ^ 2 + 1 : ℝ) : ℂ) * (((z : ℂ) + Complex.I) * ((r : ℂ) + Complex.I))) := by
    dsimp [N]; rw [Complex.ofReal_div]; field_simp [hsumc, hden_z, hden_r]
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one]; ring
  rw [hsub, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, hnr]
  have hN : Complex.normSq N =
      d ^ 2 * Complex.normSq ((z : ℂ) + Complex.I) * (r ^ 2 + 1) +
        4 * (r ^ 2 + 1) * (d + r ^ 2 + 1) * (Complex.normSq ((z : ℂ) - r) - d * z.im) := by
    dsimp [N]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hden_pos : 0 < (d + r ^ 2 + 1) * (d + r ^ 2 + 1) *
      (Complex.normSq ((z : ℂ) + Complex.I) * (r ^ 2 + 1)) := by positivity
  rw [hN, div_eq_iff hden_pos.ne']
  simp only [memHorocycle_def]
  constructor
  · intro hz; rw [hz]; field_simp [hsum.ne']; ring
  · intro h
    have hmul : 4 * (r ^ 2 + 1) * (d + r ^ 2 + 1) *
        (Complex.normSq ((z : ℂ) - r) - d * z.im) = 0 := by
      linarith [show (d / (d + r ^ 2 + 1)) ^ 2 * ((d + r ^ 2 + 1) * (d + r ^ 2 + 1) *
        (Complex.normSq ((z : ℂ) + Complex.I) * (r ^ 2 + 1))) =
        d ^ 2 * Complex.normSq ((z : ℂ) + Complex.I) * (r ^ 2 + 1) by field_simp [hsum.ne']]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))

/-! ### Signed horocycle distance and complete trichotomy -/

/-- The signed hyperbolic distance $l_{AB}$ along the geodesic connecting `hA.center` and
`hB.center`: positive when closed horoballs are disjoint, zero when tangent, and negative
when intersecting. Defaults to `0` when `hA.center = hB.center`. -/
noncomputable def signedHorocycleDist (hA hB : Horocycle) : ℝ :=
  match hA.center, hB.center with
  | ∞, ∞ => 0
  | ∞, (_ : ℝ) => Real.log (hA.param / hB.param)
  | (_ : ℝ), ∞ => Real.log (hB.param / hA.param)
  | (r₁ : ℝ), (r₂ : ℝ) =>
      if r₁ = r₂ then 0 else Real.log ((r₁ - r₂) ^ 2 / (hA.param * hB.param))

/-- Unfolding lemma for `signedHorocycleDist`. -/
theorem signedHorocycleDist_def (hA hB : Horocycle) :
    signedHorocycleDist hA hB =
      match hA.center, hB.center with
      | ∞, ∞ => 0
      | ∞, (_ : ℝ) => Real.log (hA.param / hB.param)
      | (_ : ℝ), ∞ => Real.log (hB.param / hA.param)
      | (r₁ : ℝ), (r₂ : ℝ) =>
          if r₁ = r₂ then 0 else Real.log ((r₁ - r₂) ^ 2 / (hA.param * hB.param)) := by rfl

@[simp]
theorem signedHorocycleDist_infty_infty {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    signedHorocycleDist ⟨∞, p₁, hp₁⟩ ⟨∞, p₂, hp₂⟩ = 0 := by rfl

@[simp]
theorem signedHorocycleDist_infty_coe {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (r : ℝ) (hp₂ : 0 < p₂) :
    signedHorocycleDist ⟨∞, p₁, hp₁⟩ ⟨(r : IdealBoundary), p₂, hp₂⟩ =
      Real.log (p₁ / p₂) := by rfl

@[simp]
theorem signedHorocycleDist_coe_infty (r : ℝ) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    signedHorocycleDist ⟨(r : IdealBoundary), p₁, hp₁⟩ ⟨∞, p₂, hp₂⟩ =
      Real.log (p₂ / p₁) := by rfl

theorem signedHorocycleDist_coe_coe {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    signedHorocycleDist ⟨(r₁ : IdealBoundary), p₁, hp₁⟩ ⟨(r₂ : IdealBoundary), p₂, hp₂⟩ =
      Real.log ((r₁ - r₂) ^ 2 / (p₁ * p₂)) := by
  simp only [signedHorocycleDist, hr, ↓reduceIte]

/-- Symmetry of signed horocycle distance: $l_{AB} = l_{BA}$. -/
theorem signedHorocycleDist_symm (hA hB : Horocycle) :
    signedHorocycleDist hA hB = signedHorocycleDist hB hA := by
  rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
  induction cA using OnePoint.rec <;> induction cB using OnePoint.rec <;>
    simp only [signedHorocycleDist]
  rename_i r₁ r₂
  by_cases h1 : r₁ = r₂
  · subst h1; simp
  · have h2 : r₂ ≠ r₁ := Ne.symm h1
    simp only [h1, h2, ↓reduceIte]; congr 1; ring

/-- Membership of $z \in \mathbb{H}^2$ on the hyperbolic geodesic joining `A` and `B`. -/
def onIdealGeodesic (A B : IdealBoundary) (z : UpperHalfPlane) : Prop :=
  match A, B with
  | ∞, (r : ℝ) => z.re = r
  | (r : ℝ), ∞ => z.re = r
  | (r₁ : ℝ), (r₂ : ℝ) => r₁ ≠ r₂ ∧ (z.re - r₁) * (z.re - r₂) + z.im ^ 2 = 0
  | ∞, ∞ => False

/-- Intersection point in `UpperHalfPlane` of `hA` with the geodesic from `hA.center` to
`hB.center` (for `hA.center ≠ hB.center`). -/
noncomputable def geodesicHorocyclePoint (hA hB : Horocycle) : UpperHalfPlane :=
  match hA.center, hB.center with
  | ∞, (r : ℝ) => ⟨⟨r, hA.param⟩, hA.param_pos⟩
  | (r : ℝ), ∞ => ⟨⟨r, hA.param⟩, hA.param_pos⟩
  | (r₁ : ℝ), (r₂ : ℝ) =>
      if hu : r₂ - r₁ = 0 then UpperHalfPlane.I
      else
        ⟨⟨r₁ + hA.param ^ 2 * (r₂ - r₁) / ((r₂ - r₁) ^ 2 + hA.param ^ 2),
          hA.param * (r₂ - r₁) ^ 2 / ((r₂ - r₁) ^ 2 + hA.param ^ 2)⟩,
          div_pos (mul_pos hA.param_pos (sq_pos_of_ne_zero hu))
            (add_pos (sq_pos_of_ne_zero hu) (sq_pos_of_pos hA.param_pos))⟩
  | ∞, ∞ => UpperHalfPlane.I

/-- `geodesicHorocyclePoint hA hB` lies on `hA`. -/
theorem memHorocycle_geodesicHorocyclePoint {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    memHorocycle hA (geodesicHorocyclePoint hA hB) := by
  rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
  induction cA using OnePoint.rec <;> induction cB using OnePoint.rec
  · exact absurd rfl hne
  · simp [geodesicHorocyclePoint, memHorocycle_def]
  · simp [geodesicHorocyclePoint, memHorocycle_def, Complex.normSq_apply]
  · rename_i r₁ r₂
    have hr : r₁ ≠ r₂ := fun h => hne (by simp [h])
    have hu : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
    have hden : (r₂ - r₁) ^ 2 + pA ^ 2 ≠ 0 := by positivity
    simp only [geodesicHorocyclePoint]
    split_ifs with h_eq
    · exact absurd h_eq hu
    · simp only [memHorocycle_def, Complex.normSq_apply, UpperHalfPlane.mk_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      field_simp [hden]; ring

/-- `geodesicHorocyclePoint hA hB` lies on the ideal geodesic joining `hA.center` and
`hB.center`. -/
theorem onIdealGeodesic_geodesicHorocyclePoint {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    onIdealGeodesic hA.center hB.center (geodesicHorocyclePoint hA hB) := by
  rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
  induction cA using OnePoint.rec <;> induction cB using OnePoint.rec
  · exact absurd rfl hne
  · simp [geodesicHorocyclePoint, onIdealGeodesic]
  · simp [geodesicHorocyclePoint, onIdealGeodesic]
  · rename_i r₁ r₂
    have hr : r₁ ≠ r₂ := fun h => hne (by simp [h])
    have hu : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
    have hden : (r₂ - r₁) ^ 2 + pA ^ 2 ≠ 0 := by positivity
    refine ⟨hr, ?_⟩
    simp only [geodesicHorocyclePoint]
    split_ifs with h_eq
    · exact absurd h_eq hu
    · simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]; field_simp [hden]; ring

/-- `|signedHorocycleDist hA hB|` equals the hyperbolic distance between the geodesic
intersection points of `hA` and `hB`. -/
theorem abs_signedHorocycleDist_eq_dist {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    |signedHorocycleDist hA hB| =
      dist (geodesicHorocyclePoint hA hB) (geodesicHorocyclePoint hB hA) := by
  rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
  induction cA using OnePoint.rec <;> induction cB using OnePoint.rec
  · exact absurd rfl hne
  · rename_i r
    simp only [signedHorocycleDist, geodesicHorocyclePoint]
    have hre : (⟨⟨r, pA⟩, hpA⟩ : ℍ).re = (⟨⟨r, pB⟩, hpB⟩ : ℍ).re := rfl
    rw [UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, Real.log_div hpA.ne' hpB.ne']
    simp only [UpperHalfPlane.mk_im]
  · rename_i r
    simp only [signedHorocycleDist, geodesicHorocyclePoint]
    have hre : (⟨⟨r, pA⟩, hpA⟩ : ℍ).re = (⟨⟨r, pB⟩, hpB⟩ : ℍ).re := rfl
    rw [UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, Real.log_div hpB.ne' hpA.ne', abs_sub_comm]
    simp only [UpperHalfPlane.mk_im]
  · rename_i r₁ r₂
    have hr : r₁ ≠ r₂ := fun h => hne (by simp [h])
    have hu : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
    have hu' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
    have hden1 : (r₂ - r₁) ^ 2 + pA ^ 2 ≠ 0 := by positivity
    have hden2 : (r₁ - r₂) ^ 2 + pB ^ 2 ≠ 0 := by positivity
    have hq : 0 < (r₁ - r₂) ^ 2 / (pA * pB) := by positivity
    simp only [signedHorocycleDist, geodesicHorocyclePoint]
    split_ifs with h_eq
    · exact absurd h_eq hr
    · apply Real.cosh_strictMonoOn.injOn (abs_nonneg _) dist_nonneg
      rw [Real.cosh_abs, Real.cosh_eq, Real.exp_log hq, Real.exp_neg, Real.exp_log hq,
        UpperHalfPlane.cosh_dist']
      simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]
      field_simp [hq.ne', hden1, hden2, hpA.ne', hpB.ne', hu]; ring

private lemma two_circle_horocycle_elim {r₁ r₂ d₁ d₂ x y : ℝ} (hu : r₂ - r₁ ≠ 0) :
    ((x - r₁) ^ 2 + y ^ 2 = d₁ * y ∧ (x - r₂) ^ 2 + y ^ 2 = d₂ * y) ↔
      (x = r₁ + ((r₂ - r₁) ^ 2 + (d₁ - d₂) * y) / (2 * (r₂ - r₁)) ∧
        ((d₁ - d₂) ^ 2 + 4 * (r₂ - r₁) ^ 2) * y ^ 2 -
          2 * (r₂ - r₁) ^ 2 * (d₁ + d₂) * y + (r₂ - r₁) ^ 4 = 0) := by
  have h2u : 2 * (r₂ - r₁) ≠ 0 := mul_ne_zero two_ne_zero hu
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = r₁ + ((r₂ - r₁) ^ 2 + (d₁ - d₂) * y) / (2 * (r₂ - r₁)) := by
      apply mul_left_cancel₀ h2u; field_simp [h2u]; linear_combination h1 - h2
    refine ⟨hx, ?_⟩
    rw [hx] at h1
    have h1' : (2 * (r₂ - r₁)) ^ 2 *
        ((r₁ + ((r₂ - r₁) ^ 2 + (d₁ - d₂) * y) / (2 * (r₂ - r₁)) - r₁) ^ 2 + y ^ 2) =
        (2 * (r₂ - r₁)) ^ 2 * (d₁ * y) := congrArg ((2 * (r₂ - r₁)) ^ 2 * ·) h1
    field_simp [h2u] at h1'
    linarith [show ((d₁ - d₂) ^ 2 + 4 * (r₂ - r₁) ^ 2) * y ^ 2 -
        2 * (r₂ - r₁) ^ 2 * (d₁ + d₂) * y + (r₂ - r₁) ^ 4 =
      ((r₂ - r₁) ^ 2 + (d₁ - d₂) * y) ^ 2 + 4 * (r₂ - r₁) ^ 2 * y ^ 2 -
        4 * (r₂ - r₁) ^ 2 * (d₁ * y) by ring]
  · rintro ⟨hx, hy⟩
    have h1 : (x - r₁) ^ 2 + y ^ 2 = d₁ * y := by
      rw [hx]; apply mul_left_cancel₀ (pow_ne_zero 2 h2u); field_simp [h2u]
      linarith [show ((r₂ - r₁) ^ 2 + (d₁ - d₂) * y) ^ 2 + 4 * (r₂ - r₁) ^ 2 * y ^ 2 -
          4 * (r₂ - r₁) ^ 2 * (d₁ * y) =
        ((d₁ - d₂) ^ 2 + 4 * (r₂ - r₁) ^ 2) * y ^ 2 -
          2 * (r₂ - r₁) ^ 2 * (d₁ + d₂) * y + (r₂ - r₁) ^ 4 by ring]
    have h2 : (x - r₂) ^ 2 + y ^ 2 = d₂ * y := by
      have hdiff : ((x - r₁) ^ 2 + y ^ 2) - ((x - r₂) ^ 2 + y ^ 2) = (d₁ - d₂) * y := by
        rw [hx]; field_simp [h2u]; ring
      linarith
    exact ⟨h1, h2⟩

private lemma quadratic_ne_zero_of_lt {pA pB u y : ℝ} (hu : u ≠ 0) (hgt : pA * pB < u ^ 2) :
    ((pA - pB) ^ 2 + 4 * u ^ 2) * y ^ 2 - 2 * u ^ 2 * (pA + pB) * y + u ^ 4 ≠ 0 := by
  have hD : 0 < (pA - pB) ^ 2 + 4 * u ^ 2 := by positivity
  have hdisc : ((pA - pB) ^ 2 + 4 * u ^ 2) * y ^ 2 - 2 * u ^ 2 * (pA + pB) * y + u ^ 4 =
      (((pA - pB) ^ 2 + 4 * u ^ 2) * y - u ^ 2 * (pA + pB)) ^ 2 /
        ((pA - pB) ^ 2 + 4 * u ^ 2) +
      4 * u ^ 4 * (u ^ 2 - pA * pB) / ((pA - pB) ^ 2 + 4 * u ^ 2) := by
    field_simp [hD.ne']; ring
  have hpos : 0 < ((pA - pB) ^ 2 + 4 * u ^ 2) * y ^ 2 - 2 * u ^ 2 * (pA + pB) * y + u ^ 4 :=
    hdisc ▸ add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hD.le)
      (div_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (sub_pos.mpr hgt)) hD)
  exact hpos.ne'

private lemma exists_two_roots_of_disc_pos {pA pB u : ℝ} (hpA : 0 < pA) (hpB : 0 < pB)
    (hu : u ≠ 0) (hlt : u ^ 2 < pA * pB) :
    ∃ y₁ y₂ : ℝ, 0 < y₁ ∧ 0 < y₂ ∧ y₁ ≠ y₂ ∧
      ((pA - pB) ^ 2 + 4 * u ^ 2) * y₁ ^ 2 - 2 * u ^ 2 * (pA + pB) * y₁ + u ^ 4 = 0 ∧
      ((pA - pB) ^ 2 + 4 * u ^ 2) * y₂ ^ 2 - 2 * u ^ 2 * (pA + pB) * y₂ + u ^ 4 = 0 := by
  let s := Real.sqrt (pA * pB - u ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hs2 : s ^ 2 = pA * pB - u ^ 2 := Real.sq_sqrt (sub_pos.mpr hlt).le
  let D := (pA - pB) ^ 2 + 4 * u ^ 2
  have hD : 0 < D := by positivity
  have hsum_gt : 2 * s < pA + pB := by
    nlinarith [sq_nonneg (pA - pB), sq_pos_of_ne_zero hu, add_pos hpA hpB]
  let y₁ := (u ^ 2 * (pA + pB) - 2 * u ^ 2 * s) / D
  let y₂ := (u ^ 2 * (pA + pB) + 2 * u ^ 2 * s) / D
  refine ⟨y₁, y₂, div_pos (by nlinarith [sq_pos_of_ne_zero hu]) hD,
    div_pos (by nlinarith [sq_pos_of_ne_zero hu]) hD, ?_, ?_, ?_⟩
  · intro hEq
    have hdiff : y₂ - y₁ = 4 * u ^ 2 * s / D := by dsimp [y₁, y₂]; ring
    have hpos : 0 < y₂ - y₁ := by
      rw [hdiff]; exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hu)) hs) hD
    linarith
  · dsimp [y₁, D]; field_simp [hD.ne']; linear_combination 4 * u ^ 4 * hs2
  · dsimp [y₂, D]; field_simp [hD.ne']; linear_combination 4 * u ^ 4 * hs2

private lemma log_pos_div_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x / y) = 0 ↔ x = y := by
  rw [Real.log_eq_zero]
  constructor
  · rintro (h | h | h)
    · exact absurd h (div_pos hx hy).ne'
    · exact (div_eq_one_iff_eq hy.ne').mp h
    · linarith [div_pos hx hy]
  · rintro rfl; right; left; exact div_self hy.ne'

private lemma signedHorocycleDist_infty_coe_eq_zero_iff (y₀ r d : ℝ) (hy₀ : 0 < y₀) (hd : 0 < d) :
    signedHorocycleDist ⟨∞, y₀, hy₀⟩ ⟨(r : ℝ), d, hd⟩ = 0 ↔
      ∃! z : UpperHalfPlane, memHorocycle ⟨∞, y₀, hy₀⟩ z ∧ memHorocycle ⟨(r : ℝ), d, hd⟩ z := by
  simp only [signedHorocycleDist, log_pos_div_eq_zero_iff hy₀ hd, memHorocycle_def,
    Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← pow_two]
  constructor
  · rintro rfl
    refine ⟨⟨⟨r, y₀⟩, hy₀⟩, ⟨rfl, by simp [sq]⟩, ?_⟩
    rintro z ⟨hz1, hz2⟩
    apply UpperHalfPlane.ext_re_im _ hz1
    rw [hz1] at hz2; simp only [UpperHalfPlane.mk_re]
    nlinarith [sq_nonneg (z.re - r), show y₀ * y₀ = y₀ ^ 2 by ring]
  · rintro ⟨z, ⟨hz1, hz2⟩, huniq⟩
    rw [hz1] at hz2
    by_contra hne_p
    rcases lt_or_gt_of_ne hne_p with hlt | hgt
    · let s := Real.sqrt (y₀ * (d - y₀))
      have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hy₀ (sub_pos.mpr hlt))
      have hs2 : s ^ 2 = y₀ * (d - y₀) := Real.sq_sqrt (mul_pos hy₀ (sub_pos.mpr hlt)).le
      have h1 := huniq ⟨⟨r - s, y₀⟩, hy₀⟩
        ⟨rfl, by simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]; linarith [hs2]⟩
      have h2 := huniq ⟨⟨r + s, y₀⟩, hy₀⟩
        ⟨rfl, by simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]; linarith [hs2]⟩
      have hre := congrArg UpperHalfPlane.re (h1.trans h2.symm)
      simp only [UpperHalfPlane.mk_re] at hre; linarith
    · nlinarith [sq_nonneg (z.re - r), hy₀]

/-- Signed horocycle distance is `0` iff the two horocycles are tangent at a unique point of
$\mathbb{H}^2$. -/
theorem signedHorocycleDist_eq_zero_iff {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    signedHorocycleDist hA hB = 0 ↔
      ∃! z : UpperHalfPlane, memHorocycle hA z ∧ memHorocycle hB z := by
  rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
  induction cA using OnePoint.rec <;> induction cB using OnePoint.rec
  · exact absurd rfl hne
  · rename_i r; exact signedHorocycleDist_infty_coe_eq_zero_iff pA r pB hpA hpB
  · rename_i r
    rw [signedHorocycleDist_symm, signedHorocycleDist_infty_coe_eq_zero_iff pB r pA hpB hpA]
    simp only [and_comm]
  · rename_i r₁ r₂
    have hr : r₁ ≠ r₂ := fun h => hne (by simp [h])
    have hu : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
    have hnum : 0 < (r₁ - r₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr)
    simp only [signedHorocycleDist]
    split_ifs with h_eq
    · exact absurd h_eq hr
    · rw [log_pos_div_eq_zero_iff hnum (mul_pos hpA hpB)]
      simp only [memHorocycle_def, Complex.normSq_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, ← pow_two]
      have hD : 0 < (pA - pB) ^ 2 + 4 * (r₂ - r₁) ^ 2 := by positivity
      constructor
      · intro heq
        have hu2 : (r₂ - r₁) ^ 2 = pA * pB := by
          linarith [show (r₂ - r₁) ^ 2 = (r₁ - r₂) ^ 2 by ring]
        have hD' : (pA - pB) ^ 2 + 4 * (r₂ - r₁) ^ 2 = (pA + pB) ^ 2 := by
          linarith [show (pA - pB) ^ 2 + 4 * (pA * pB) = (pA + pB) ^ 2 by ring]
        let y₀ := (r₂ - r₁) ^ 2 / (pA + pB)
        let x₀ := r₁ + ((r₂ - r₁) ^ 2 + (pA - pB) * y₀) / (2 * (r₂ - r₁))
        have hy₀ : 0 < y₀ := div_pos (sq_pos_of_ne_zero hu) (add_pos hpA hpB)
        have hquad₀ : ((pA - pB) ^ 2 + 4 * (r₂ - r₁) ^ 2) * y₀ ^ 2 -
            2 * (r₂ - r₁) ^ 2 * (pA + pB) * y₀ + (r₂ - r₁) ^ 4 = 0 := by
          dsimp [y₀]; rw [hD']; field_simp [(add_pos hpA hpB).ne']; ring
        obtain ⟨h1, h2⟩ := (two_circle_horocycle_elim hu).mpr ⟨rfl, hquad₀⟩
        refine ⟨⟨⟨x₀, y₀⟩, hy₀⟩, ⟨h1, h2⟩, ?_⟩
        rintro z ⟨hz1, hz2⟩
        obtain ⟨hx, hquad⟩ := (two_circle_horocycle_elim hu).mp ⟨hz1, hz2⟩
        have hy : z.im = y₀ := by
          have hsq : (z.im - y₀) ^ 2 = 0 := by
            apply mul_left_cancel₀ hD.ne'
            have : ((pA - pB) ^ 2 + 4 * (r₂ - r₁) ^ 2) * (z.im - y₀) ^ 2 =
                (((pA - pB) ^ 2 + 4 * (r₂ - r₁) ^ 2) * z.im ^ 2 -
                  2 * (r₂ - r₁) ^ 2 * (pA + pB) * z.im + (r₂ - r₁) ^ 4) -
                (((pA - pB) ^ 2 + 4 * (r₂ - r₁) ^ 2) * y₀ ^ 2 -
                  2 * (r₂ - r₁) ^ 2 * (pA + pB) * y₀ + (r₂ - r₁) ^ 4) := by
              dsimp [y₀]; rw [hD']; field_simp [(add_pos hpA hpB).ne']; ring
            rw [this, hquad, hquad₀, sub_self, mul_zero]
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        exact UpperHalfPlane.ext_re_im (by dsimp [x₀]; rw [hx, hy]) hy
      · rintro ⟨z, ⟨hz1, hz2⟩, huniq⟩
        obtain ⟨_, hquad⟩ := (two_circle_horocycle_elim hu).mp ⟨hz1, hz2⟩
        by_contra hne_prod
        rcases lt_or_gt_of_ne hne_prod with hlt | hgt
        · have hlt' : (r₂ - r₁) ^ 2 < pA * pB := by
            linarith [show (r₂ - r₁) ^ 2 = (r₁ - r₂) ^ 2 by ring]
          obtain ⟨y₁, y₂, hy₁, hy₂, hy12, hq₁, hq₂⟩ := exists_two_roots_of_disc_pos hpA hpB hu hlt'
          let x₁ := r₁ + ((r₂ - r₁) ^ 2 + (pA - pB) * y₁) / (2 * (r₂ - r₁))
          let x₂ := r₁ + ((r₂ - r₁) ^ 2 + (pA - pB) * y₂) / (2 * (r₂ - r₁))
          obtain ⟨h1a, h1b⟩ := (two_circle_horocycle_elim hu).mpr ⟨(rfl : x₁ = _), hq₁⟩
          obtain ⟨h2a, h2b⟩ := (two_circle_horocycle_elim hu).mpr ⟨(rfl : x₂ = _), hq₂⟩
          exact hy12 (congrArg UpperHalfPlane.im
            ((huniq ⟨⟨x₁, y₁⟩, hy₁⟩ ⟨h1a, h1b⟩).trans (huniq ⟨⟨x₂, y₂⟩, hy₂⟩ ⟨h2a, h2b⟩).symm))
        · have hgt' : pA * pB < (r₂ - r₁) ^ 2 := by
            linarith [show (r₂ - r₁) ^ 2 = (r₁ - r₂) ^ 2 by ring]
          exact quadratic_ne_zero_of_lt hu hgt' hquad

/-- Signed horocycle distance is negative iff the two horocycles intersect at two distinct points
of $\mathbb{H}^2$. -/
theorem signedHorocycleDist_lt_zero_iff {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    signedHorocycleDist hA hB < 0 ↔
      ∃ z₁ z₂ : UpperHalfPlane, z₁ ≠ z₂ ∧
        memHorocycle hA z₁ ∧ memHorocycle hB z₁ ∧
        memHorocycle hA z₂ ∧ memHorocycle hB z₂ := by
  have htrich := lt_trichotomy (signedHorocycleDist hA hB) 0
  constructor
  · intro hlt
    rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
    induction cA using OnePoint.rec <;> induction cB using OnePoint.rec
    · exact absurd rfl hne
    · rename_i r
      have hlt' : pA < pB := (div_lt_one hpB).mp ((Real.log_neg_iff (div_pos hpA hpB)).mp hlt)
      let s := Real.sqrt (pA * (pB - pA))
      have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hpA (sub_pos.mpr hlt'))
      have hs2 : s ^ 2 = pA * (pB - pA) := Real.sq_sqrt (mul_pos hpA (sub_pos.mpr hlt')).le
      refine ⟨⟨⟨r - s, pA⟩, hpA⟩, ⟨⟨r + s, pA⟩, hpA⟩, ?_,
        rfl, by simp [memHorocycle_def, Complex.normSq_apply]; linarith [hs2],
        rfl, by simp [memHorocycle_def, Complex.normSq_apply]; linarith [hs2]⟩
      intro hEq; have hre := congrArg UpperHalfPlane.re hEq; simp at hre; linarith
    · rename_i r
      have hlt' : pB < pA := (div_lt_one hpA).mp ((Real.log_neg_iff (div_pos hpB hpA)).mp hlt)
      let s := Real.sqrt (pB * (pA - pB))
      have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hpB (sub_pos.mpr hlt'))
      have hs2 : s ^ 2 = pB * (pA - pB) := Real.sq_sqrt (mul_pos hpB (sub_pos.mpr hlt')).le
      refine ⟨⟨⟨r - s, pB⟩, hpB⟩, ⟨⟨r + s, pB⟩, hpB⟩, ?_,
        by simp [memHorocycle_def, Complex.normSq_apply]; linarith [hs2], rfl,
        by simp [memHorocycle_def, Complex.normSq_apply]; linarith [hs2], rfl⟩
      intro hEq; have hre := congrArg UpperHalfPlane.re hEq; simp at hre; linarith
    · rename_i r₁ r₂
      have hr : r₁ ≠ r₂ := fun h => hne (by simp [h])
      have hu : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
      have hq : 0 < (r₁ - r₂) ^ 2 / (pA * pB) := by positivity
      simp only [signedHorocycleDist] at hlt
      split_ifs at hlt with h_eq
      · exact absurd h_eq hr
      · rw [Real.log_neg_iff hq, div_lt_one (mul_pos hpA hpB)] at hlt
        have hlt' : (r₂ - r₁) ^ 2 < pA * pB := by
          linarith [show (r₂ - r₁) ^ 2 = (r₁ - r₂) ^ 2 by ring]
        obtain ⟨y₁, y₂, hy₁, hy₂, hy12, hq₁, hq₂⟩ := exists_two_roots_of_disc_pos hpA hpB hu hlt'
        let x₁ := r₁ + ((r₂ - r₁) ^ 2 + (pA - pB) * y₁) / (2 * (r₂ - r₁))
        let x₂ := r₁ + ((r₂ - r₁) ^ 2 + (pA - pB) * y₂) / (2 * (r₂ - r₁))
        obtain ⟨h1a, h1b⟩ := (two_circle_horocycle_elim hu).mpr ⟨(rfl : x₁ = _), hq₁⟩
        obtain ⟨h2a, h2b⟩ := (two_circle_horocycle_elim hu).mpr ⟨(rfl : x₂ = _), hq₂⟩
        refine ⟨⟨⟨x₁, y₁⟩, hy₁⟩, ⟨⟨x₂, y₂⟩, hy₂⟩, fun h => hy12 (congrArg UpperHalfPlane.im h),
          ?_, ?_, ?_, ?_⟩
        all_goals simpa only [memHorocycle_def, Complex.normSq_apply, UpperHalfPlane.coe_re,
          UpperHalfPlane.coe_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero, ← pow_two]
  · rintro ⟨z₁, z₂, hne12, h1a, h1b, h2a, h2b⟩
    rcases htrich with hlt | heq | hgt
    · exact hlt
    · obtain ⟨_, _, huniq⟩ := (signedHorocycleDist_eq_zero_iff hne).mp heq
      exact absurd ((huniq z₁ ⟨h1a, h1b⟩).trans (huniq z₂ ⟨h2a, h2b⟩).symm) hne12
    · exfalso
      rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
      induction cA using OnePoint.rec <;> induction cB using OnePoint.rec
      · exact absurd rfl hne
      · rename_i r
        have hgt' : pB < pA := (one_lt_div hpB).mp ((Real.log_pos_iff (div_pos hpA hpB).le).mp hgt)
        simp only [memHorocycle_def, Complex.normSq_apply, UpperHalfPlane.coe_re,
          UpperHalfPlane.coe_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero] at h1a h1b
        nlinarith [sq_nonneg (z₁.re - r)]
      · rename_i r
        have hgt' : pA < pB := (one_lt_div hpA).mp ((Real.log_pos_iff (div_pos hpB hpA).le).mp hgt)
        simp only [memHorocycle_def, Complex.normSq_apply, UpperHalfPlane.coe_re,
          UpperHalfPlane.coe_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero] at h1a h1b
        nlinarith [sq_nonneg (z₁.re - r)]
      · rename_i r₁ r₂
        have hr : r₁ ≠ r₂ := fun h => hne (by simp [h])
        have hu : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
        have hq : 0 < (r₁ - r₂) ^ 2 / (pA * pB) := by positivity
        simp only [signedHorocycleDist] at hgt
        split_ifs at hgt with h_eq
        · exact absurd h_eq hr
        · rw [Real.log_pos_iff hq.le, one_lt_div (mul_pos hpA hpB)] at hgt
          have hgt' : pA * pB < (r₂ - r₁) ^ 2 := by
            linarith [show (r₂ - r₁) ^ 2 = (r₁ - r₂) ^ 2 by ring]
          simp only [memHorocycle_def, Complex.normSq_apply, UpperHalfPlane.coe_re,
            UpperHalfPlane.coe_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
            Complex.ofReal_im, sub_zero, ← pow_two] at h1a h1b
          exact quadratic_ne_zero_of_lt hu hgt' ((two_circle_horocycle_elim hu).mp ⟨h1a, h1b⟩).2

/-- Signed horocycle distance is strictly positive iff the two closed horoballs are disjoint. -/
theorem signedHorocycleDist_gt_zero_iff {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    0 < signedHorocycleDist hA hB ↔
      Disjoint {z : UpperHalfPlane | memClosedHoroball hA z}
        {z : UpperHalfPlane | memClosedHoroball hB z} := by
  rw [Set.disjoint_left]
  rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
  induction cA using OnePoint.rec <;> induction cB using OnePoint.rec
  · exact absurd rfl hne
  · rename_i r
    simp only [signedHorocycleDist, Real.log_pos_iff (div_pos hpA hpB).le, one_lt_div hpB,
      Set.mem_ofPred_eq, memClosedHoroball, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    refine ⟨fun hgt z hzA hzB => by nlinarith [sq_nonneg (z.re - r), z.im_pos], fun hdisj => ?_⟩
    by_contra hle; push Not at hle
    exact hdisj (a := ⟨⟨r, pA⟩, hpA⟩) le_rfl (by simp; nlinarith)
  · rename_i r
    simp only [signedHorocycleDist, Real.log_pos_iff (div_pos hpB hpA).le, one_lt_div hpA,
      Set.mem_ofPred_eq, memClosedHoroball, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    refine ⟨fun hgt z hzA hzB => by nlinarith [sq_nonneg (z.re - r), z.im_pos], fun hdisj => ?_⟩
    by_contra hle; push Not at hle
    exact hdisj (a := ⟨⟨r, pB⟩, hpB⟩) (by simp; nlinarith) le_rfl
  · rename_i r₁ r₂
    have hr : r₁ ≠ r₂ := fun h => hne (by simp [h])
    have hq : 0 < (r₁ - r₂) ^ 2 / (pA * pB) := by positivity
    simp only [signedHorocycleDist, Set.mem_ofPred_eq]
    split_ifs with h_eq
    · exact absurd h_eq hr
    · rw [Real.log_pos_iff hq.le, one_lt_div (mul_pos hpA hpB)]
      let c₁ : ℂ := (r₁ : ℂ) + (pA / 2 : ℝ) * Complex.I
      let c₂ : ℂ := (r₂ : ℂ) + (pB / 2 : ℝ) * Complex.I
      have hdist_sq : dist c₁ c₂ ^ 2 = (r₁ - r₂) ^ 2 + ((pA - pB) / 2) ^ 2 := by
        rw [Complex.dist_eq, Complex.sq_norm]
        simp only [c₁, c₂, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      have hrad_sq : (pA / 2 + pB / 2) ^ 2 = pA * pB + ((pA - pB) / 2) ^ 2 := by ring
      constructor
      · intro hgt z hzA hzB
        rw [memClosedHoroball_coe_iff_closedBall] at hzA hzB
        have htri : dist c₁ c₂ ≤ pA / 2 + pB / 2 :=
          (dist_triangle_left c₁ c₂ (z : ℂ)).trans (add_le_add hzA hzB)
        have hsq : dist c₁ c₂ ^ 2 ≤ (pA / 2 + pB / 2) ^ 2 :=
          (sq_le_sq₀ dist_nonneg (by positivity)).mpr htri
        linarith
      · intro hdisj
        by_contra hle; push Not at hle
        have htri : dist c₁ c₂ ≤ pA / 2 + pB / 2 :=
          (sq_le_sq₀ dist_nonneg (by positivity)).mp (by linarith)
        let t : ℝ := pA / (pA + pB)
        have ht0 : 0 < t := div_pos hpA (add_pos hpA hpB)
        have ht1 : t < 1 := (div_lt_one (add_pos hpA hpB)).mpr (by linarith)
        let w : ℂ := ((1 - t : ℝ) : ℂ) * c₁ + ((t : ℝ) : ℂ) * c₂
        have hw_im : 0 < w.im := by
          have him : w.im = pA * pB / (pA + pB) := by
            simp only [w, c₁, c₂, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, t]
            field_simp [(add_pos hpA hpB).ne']; ring
          rw [him]; positivity
        let z₀ : UpperHalfPlane := ⟨w, hw_im⟩
        have hd1 : dist (z₀ : ℂ) c₁ ≤ pA / 2 := by
          have hsub : (z₀ : ℂ) - c₁ = ((t : ℝ) : ℂ) * (c₂ - c₁) := by dsimp [z₀, w]; push_cast; ring
          rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
            ← Complex.dist_eq, dist_comm]
          calc t * dist c₁ c₂ ≤ t * (pA / 2 + pB / 2) := mul_le_mul_of_nonneg_left htri ht0.le
            _ = pA / 2 := by dsimp [t]; field_simp [(add_pos hpA hpB).ne']
        have hd2 : dist (z₀ : ℂ) c₂ ≤ pB / 2 := by
          have hsub : (z₀ : ℂ) - c₂ = ((1 - t : ℝ) : ℂ) * (c₁ - c₂) := by
            dsimp [z₀, w]; push_cast; ring
          rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr ht1.le), ← Complex.dist_eq]
          calc (1 - t) * dist c₁ c₂ ≤ (1 - t) * (pA / 2 + pB / 2) :=
                mul_le_mul_of_nonneg_left htri (sub_nonneg.mpr ht1.le)
            _ = pB / 2 := by dsimp [t]; field_simp [(add_pos hpA hpB).ne']; ring
        exact hdisj ((memClosedHoroball_coe_iff_closedBall r₁ hpA z₀).mpr hd1)
          ((memClosedHoroball_coe_iff_closedBall r₂ hpB z₀).mpr hd2)

/-! ### Isometric action `MulAction SL(2, ℝ) Horocycle` -/

/-- Representative unimodular-normalized pair `(p, q) ≠ (0, 0)` of a horocycle `h`, so that
`memHorocycle h z ↔ z ∈ ModularGroup.realHorocycle p q`. -/
noncomputable def Horocycle.toPair (h : Horocycle) : ℝ × ℝ :=
  match h.center with
  | ∞ => (Real.sqrt h.param, 0)
  | (r : ℝ) => (r / Real.sqrt h.param, 1 / Real.sqrt h.param)

@[simp]
theorem Horocycle.toPair_infty {p : ℝ} (hp : 0 < p) :
    (Horocycle.mk ∞ p hp).toPair = (Real.sqrt p, 0) := by rfl

@[simp]
theorem Horocycle.toPair_coe (r : ℝ) {p : ℝ} (hp : 0 < p) :
    (Horocycle.mk (r : IdealBoundary) p hp).toPair =
      (r / Real.sqrt p, 1 / Real.sqrt p) := by rfl

/-- The representative pair `h.toPair` is always nonzero. -/
theorem Horocycle.toPair_ne_zero (h : Horocycle) : h.toPair ≠ (0, 0) := by
  rcases h with ⟨c, p, hp⟩
  induction c using OnePoint.rec <;> simp only [Horocycle.toPair, ne_eq, Prod.mk.injEq]
  · intro h1; exact (Real.sqrt_pos.mpr hp).ne' h1.1
  · intro h1; exact one_div_ne_zero (Real.sqrt_pos.mpr hp).ne' h1.2

/-- Construct a `Horocycle` from any nonzero pair `(p, q) ≠ (0, 0)`. -/
noncomputable def horocycleOfPair (p q : ℝ) (hpq : (p, q) ≠ (0, 0)) : Horocycle :=
  if hq : q = 0 then
    ⟨∞, p ^ 2, sq_pos_of_ne_zero (fun hp => hpq (Prod.ext hp hq))⟩
  else
    ⟨((p / q : ℝ) : IdealBoundary), 1 / q ^ 2, by positivity⟩

private lemma horocycleOfPair_neg (p q : ℝ) (hpq : (p, q) ≠ (0, 0))
    (hpq' : (-p, -q) ≠ (0, 0)) :
    horocycleOfPair (-p) (-q) hpq' = horocycleOfPair p q hpq := by
  simp only [horocycleOfPair, neg_eq_zero]
  split_ifs with hq
  · ext <;> simp
  · ext <;> simp [neg_div_neg_eq]

private lemma horocycleOfPair_toPair (h : Horocycle) :
    horocycleOfPair h.toPair.1 h.toPair.2 h.toPair_ne_zero = h := by
  rcases h with ⟨c, p, hp⟩
  induction c using OnePoint.rec
  · simp only [Horocycle.toPair, horocycleOfPair, ↓reduceDIte, Real.sq_sqrt hp.le]
  · rename_i r
    have hq : 1 / Real.sqrt p ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr hp).ne'
    simp only [Horocycle.toPair]
    rw [horocycleOfPair, dite_eq_right hq]
    ext
    · simp only; congr 1; field_simp [(Real.sqrt_pos.mpr hp).ne']
    · simp only [one_div, inv_pow, Real.sq_sqrt hp.le, inv_inv]

private lemma toPair_horocycleOfPair (p q : ℝ) (hpq : (p, q) ≠ (0, 0)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (horocycleOfPair p q hpq).toPair = (ε * p, ε * q) := by
  simp only [horocycleOfPair]
  split_ifs with hq
  · subst hq
    simp only [Horocycle.toPair, Real.sqrt_sq_eq_abs, mul_zero]
    rcases le_total 0 p with hp | hp
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg hp, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos hp, neg_one_mul]⟩
  · simp only [Horocycle.toPair, one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, inv_inv]
    rcases le_total 0 q with hq0 | hq0
    · refine ⟨1, Or.inl rfl, Prod.ext ?_ ?_⟩
      · simp only [abs_of_nonneg hq0, one_mul]; field_simp [hq]
      · simp only [abs_of_nonneg hq0, one_mul]
    · refine ⟨-1, Or.inr rfl, Prod.ext ?_ ?_⟩
      · simp only [abs_of_nonpos hq0]; field_simp [hq]
      · simp only [abs_of_nonpos hq0]; ring

private lemma horocycleOfPair_congr {p₁ q₁ p₂ q₂ : ℝ}
    (hp : p₁ = p₂) (hq : q₁ = q₂)
    (hpq₁ : (p₁, q₁) ≠ (0, 0)) (hpq₂ : (p₂, q₂) ≠ (0, 0)) :
    horocycleOfPair p₁ q₁ hpq₁ = horocycleOfPair p₂ q₂ hpq₂ := by
  subst hp hq; rfl

private lemma sl2R_pair_ne_zero (g : SL(2, ℝ)) {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) :
    (g 0 0 * p + g 0 1 * q, g 1 0 * p + g 1 1 * q) ≠ (0, 0) := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have hg := g.2; simp only [Matrix.det_fin_two] at hg; exact hg
  exact hpq (Prod.ext (by linear_combination g 1 1 * h1 - g 0 1 * h2 - p * hdet)
    (by linear_combination -g 1 0 * h1 + g 0 0 * h2 - q * hdet))

/-- Left action of `g : SL(2, ℝ)` on `Horocycle`. -/
noncomputable def Horocycle.smul (g : SL(2, ℝ)) (h : Horocycle) : Horocycle :=
  horocycleOfPair
    (g 0 0 * h.toPair.1 + g 0 1 * h.toPair.2)
    (g 1 0 * h.toPair.1 + g 1 1 * h.toPair.2)
    (sl2R_pair_ne_zero g h.toPair_ne_zero)

noncomputable instance : MulAction SL(2, ℝ) Horocycle where
  smul := Horocycle.smul
  one_smul h := by
    change Horocycle.smul 1 h = h
    unfold Horocycle.smul
    have hp1 : ((1 : SL(2, ℝ)) 0 0 * h.toPair.1 + (1 : SL(2, ℝ)) 0 1 * h.toPair.2) =
        h.toPair.1 := by simp
    have hq1 : ((1 : SL(2, ℝ)) 1 0 * h.toPair.1 + (1 : SL(2, ℝ)) 1 1 * h.toPair.2) =
        h.toPair.2 := by simp
    exact (horocycleOfPair_congr hp1 hq1 _ h.toPair_ne_zero).trans (horocycleOfPair_toPair h)
  mul_smul g₁ g₂ h := by
    change Horocycle.smul (g₁ * g₂) h = Horocycle.smul g₁ (Horocycle.smul g₂ h)
    unfold Horocycle.smul
    obtain ⟨ε, hε, hpair⟩ := toPair_horocycleOfPair
      (g₂ 0 0 * h.toPair.1 + g₂ 0 1 * h.toPair.2)
      (g₂ 1 0 * h.toPair.1 + g₂ 1 1 * h.toPair.2)
      (sl2R_pair_ne_zero g₂ h.toPair_ne_zero)
    have hp1 : (g₁ * g₂) 0 0 * h.toPair.1 + (g₁ * g₂) 0 1 * h.toPair.2 =
        g₁ 0 0 * (g₂ 0 0 * h.toPair.1 + g₂ 0 1 * h.toPair.2) +
          g₁ 0 1 * (g₂ 1 0 * h.toPair.1 + g₂ 1 1 * h.toPair.2) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hq1 : (g₁ * g₂) 1 0 * h.toPair.1 + (g₁ * g₂) 1 1 * h.toPair.2 =
        g₁ 1 0 * (g₂ 0 0 * h.toPair.1 + g₂ 0 1 * h.toPair.2) +
          g₁ 1 1 * (g₂ 1 0 * h.toPair.1 + g₂ 1 1 * h.toPair.2) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hf1 := congrArg Prod.fst hpair
    have hf2 := congrArg Prod.snd hpair
    rcases hε with rfl | rfl
    · simp only [one_mul] at hf1 hf2
      exact horocycleOfPair_congr (by rw [hp1, hf1, hf2]) (by rw [hq1, hf1, hf2]) _ _
    · simp only [neg_one_mul] at hf1 hf2
      let p₂ := g₂ 0 0 * h.toPair.1 + g₂ 0 1 * h.toPair.2
      let q₂ := g₂ 1 0 * h.toPair.1 + g₂ 1 1 * h.toPair.2
      have hpq₂ := sl2R_pair_ne_zero g₂ h.toPair_ne_zero
      have ha : (g₁ * g₂) 0 0 * h.toPair.1 + (g₁ * g₂) 0 1 * h.toPair.2 =
          -(g₁ 0 0 * (horocycleOfPair p₂ q₂ hpq₂).toPair.1 +
            g₁ 0 1 * (horocycleOfPair p₂ q₂ hpq₂).toPair.2) := by
        rw [hf1, hf2, hp1]; ring
      have hb : (g₁ * g₂) 1 0 * h.toPair.1 + (g₁ * g₂) 1 1 * h.toPair.2 =
          -(g₁ 1 0 * (horocycleOfPair p₂ q₂ hpq₂).toPair.1 +
            g₁ 1 1 * (horocycleOfPair p₂ q₂ hpq₂).toPair.2) := by
        rw [hf1, hf2, hq1]; ring
      have hneg :
          (-(g₁ 0 0 * (horocycleOfPair p₂ q₂ hpq₂).toPair.1 +
              g₁ 0 1 * (horocycleOfPair p₂ q₂ hpq₂).toPair.2),
            -(g₁ 1 0 * (horocycleOfPair p₂ q₂ hpq₂).toPair.1 +
              g₁ 1 1 * (horocycleOfPair p₂ q₂ hpq₂).toPair.2)) ≠ (0, 0) := by
        rw [← ha, ← hb]
        exact sl2R_pair_ne_zero (g₁ * g₂) h.toPair_ne_zero
      exact (horocycleOfPair_congr ha hb (sl2R_pair_ne_zero (g₁ * g₂) h.toPair_ne_zero) hneg).trans
        (horocycleOfPair_neg _ _
          (sl2R_pair_ne_zero g₁ (horocycleOfPair p₂ q₂ hpq₂).toPair_ne_zero) hneg)

private lemma horocycleOfPair_center (p q : ℝ) (hpq : (p, q) ≠ (0, 0)) :
    (horocycleOfPair p q hpq).center = ModularGroup.horocycleCenter p q := by
  simp only [horocycleOfPair, ModularGroup.horocycleCenter_def]; split_ifs <;> rfl

/-- The ideal center of `g • h` is `(g : PSL(2, ℝ)) • h.center`. -/
theorem Horocycle.center_smul (g : SL(2, ℝ)) (h : Horocycle) :
    (g • h).center = (g : PSL(2, ℝ)) • h.center := by
  change (Horocycle.smul g h).center = _
  unfold Horocycle.smul
  rw [horocycleOfPair_center,
    ← ModularGroup.smul_horocycleCenter g (p := h.toPair.1) (q := h.toPair.2) h.toPair_ne_zero,
    ← horocycleOfPair_center h.toPair.1 h.toPair.2 h.toPair_ne_zero, horocycleOfPair_toPair]

private lemma mem_realHorocycle_horocycleOfPair (p q : ℝ) (hpq : (p, q) ≠ (0, 0))
    (z : UpperHalfPlane) :
    memHorocycle (horocycleOfPair p q hpq) z ↔ z ∈ ModularGroup.realHorocycle p q := by
  simp only [horocycleOfPair]
  split_ifs with hq
  · subst hq; rw [ModularGroup.realHorocycle_zero, ModularGroup.mem_inftyHorocycle_iff]; rfl
  · rw [memHorocycle_coe_iff_realHorocycle]
    have hrt : Real.sqrt (1 / q ^ 2) = |q|⁻¹ := by
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · rw [← ModularGroup.realHorocycle_neg p q]
      have ha : p / q / Real.sqrt (1 / q ^ 2) = -p := by
        rw [hrt, abs_of_neg hneg]; field_simp [hq]
      have hb : 1 / Real.sqrt (1 / q ^ 2) = -q := by
        rw [hrt, abs_of_neg hneg]; field_simp [hq]
      rw [ha, hb]
    · have ha : p / q / Real.sqrt (1 / q ^ 2) = p := by
        rw [hrt, abs_of_pos hpos]; field_simp [hq]
      have hb : 1 / Real.sqrt (1 / q ^ 2) = q := by
        rw [hrt, abs_of_pos hpos]; field_simp [hq]
      rw [ha, hb]

/-- `SL(2, ℝ)` preserves horocycle incidence: `g • z` lies on `g • h` iff `z` lies on `h`. -/
theorem memHorocycle_smul (g : SL(2, ℝ)) (h : Horocycle) (z : UpperHalfPlane) :
    memHorocycle (g • h) (g • z) ↔ memHorocycle h z := by
  change memHorocycle (Horocycle.smul g h) (g • z) ↔ _
  unfold Horocycle.smul
  rw [mem_realHorocycle_horocycleOfPair, ← ModularGroup.smul_realHorocycle,
    Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul,
    ← mem_realHorocycle_horocycleOfPair h.toPair.1 h.toPair.2 h.toPair_ne_zero,
    horocycleOfPair_toPair]

private lemma signedHorocycleDist_of_center_eq {hA hB : Horocycle} (hEq : hA.center = hB.center) :
    signedHorocycleDist hA hB = 0 := by
  rcases hA with ⟨cA, _, _⟩; rcases hB with ⟨cB, _, _⟩
  induction cA using OnePoint.rec <;> induction cB using OnePoint.rec <;> simp at hEq
  · simp [signedHorocycleDist]
  · simp [signedHorocycleDist, hEq]

private lemma signedHorocycleDist_eq_log_det_sq {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    signedHorocycleDist hA hB =
      Real.log ((hA.toPair.1 * hB.toPair.2 - hB.toPair.1 * hA.toPair.2) ^ 2) := by
  rcases hA with ⟨cA, pA, hpA⟩; rcases hB with ⟨cB, pB, hpB⟩
  induction cA using OnePoint.rec <;> induction cB using OnePoint.rec
  · exact absurd rfl hne
  · rename_i r
    simp only [signedHorocycleDist, Horocycle.toPair, mul_zero, sub_zero]
    congr 1; rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hpA.le, Real.sq_sqrt hpB.le]; ring
  · rename_i r
    simp only [signedHorocycleDist, Horocycle.toPair, mul_zero, zero_sub, neg_sq]
    congr 1; rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hpB.le, Real.sq_sqrt hpA.le]; ring
  · rename_i r₁ r₂
    have hr : r₁ ≠ r₂ := fun h => hne (by simp [h])
    simp only [signedHorocycleDist]
    split_ifs with h_eq
    · exact absurd h_eq hr
    · simp only [Horocycle.toPair]
      congr 1
      have ha : Real.sqrt pA ≠ 0 := (Real.sqrt_pos.mpr hpA).ne'
      have hb : Real.sqrt pB ≠ 0 := (Real.sqrt_pos.mpr hpB).ne'
      calc (r₁ - r₂) ^ 2 / (pA * pB)
          = (r₁ - r₂) ^ 2 / (Real.sqrt pA ^ 2 * Real.sqrt pB ^ 2) := by
              rw [Real.sq_sqrt hpA.le, Real.sq_sqrt hpB.le]
        _ = (r₁ / Real.sqrt pA * (1 / Real.sqrt pB) -
            r₂ / Real.sqrt pB * (1 / Real.sqrt pA)) ^ 2 := by
              field_simp [ha, hb]

/-- `SL(2, ℝ)` preserves signed horocycle distance:
`signedHorocycleDist (g • hA) (g • hB) = signedHorocycleDist hA hB`. -/
theorem signedHorocycleDist_smul (g : SL(2, ℝ)) (hA hB : Horocycle) :
    signedHorocycleDist (g • hA) (g • hB) = signedHorocycleDist hA hB := by
  by_cases hEq : hA.center = hB.center
  · have hEq' : (g • hA).center = (g • hB).center := by
      rw [Horocycle.center_smul, Horocycle.center_smul, hEq]
    rw [signedHorocycleDist_of_center_eq hEq', signedHorocycleDist_of_center_eq hEq]
  · have hEq' : (g • hA).center ≠ (g • hB).center := by
      rw [Horocycle.center_smul, Horocycle.center_smul]
      exact fun h => hEq (MulAction.injective (g : PSL(2, ℝ)) h)
    rw [signedHorocycleDist_eq_log_det_sq hEq', signedHorocycleDist_eq_log_det_sq hEq]
    congr 1
    obtain ⟨εA, hεA, hpA⟩ := toPair_horocycleOfPair
      (g 0 0 * hA.toPair.1 + g 0 1 * hA.toPair.2)
      (g 1 0 * hA.toPair.1 + g 1 1 * hA.toPair.2)
      (sl2R_pair_ne_zero g hA.toPair_ne_zero)
    obtain ⟨εB, hεB, hpB⟩ := toPair_horocycleOfPair
      (g 0 0 * hB.toPair.1 + g 0 1 * hB.toPair.2)
      (g 1 0 * hB.toPair.1 + g 1 1 * hB.toPair.2)
      (sl2R_pair_ne_zero g hB.toPair_ne_zero)
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have hg := g.2; simp only [Matrix.det_fin_two] at hg; exact hg
    have hεA2 : εA ^ 2 = 1 := by rcases hεA with rfl | rfl <;> norm_num
    have hεB2 : εB ^ 2 = 1 := by rcases hεB with rfl | rfl <;> norm_num
    change ((Horocycle.smul g hA).toPair.1 * (Horocycle.smul g hB).toPair.2 -
        (Horocycle.smul g hB).toPair.1 * (Horocycle.smul g hA).toPair.2) ^ 2 = _
    rw [show (Horocycle.smul g hA).toPair.1 = _ from congrArg Prod.fst hpA,
      show (Horocycle.smul g hA).toPair.2 = _ from congrArg Prod.snd hpA,
      show (Horocycle.smul g hB).toPair.1 = _ from congrArg Prod.fst hpB,
      show (Horocycle.smul g hB).toPair.2 = _ from congrArg Prod.snd hpB]
    have hcross : (εA * (g 0 0 * hA.toPair.1 + g 0 1 * hA.toPair.2)) *
        (εB * (g 1 0 * hB.toPair.1 + g 1 1 * hB.toPair.2)) -
        (εB * (g 0 0 * hB.toPair.1 + g 0 1 * hB.toPair.2)) *
        (εA * (g 1 0 * hA.toPair.1 + g 1 1 * hA.toPair.2)) =
        (εA * εB) * (g 0 0 * g 1 1 - g 0 1 * g 1 0) *
          (hA.toPair.1 * hB.toPair.2 - hB.toPair.1 * hA.toPair.2) := by ring
    rw [hcross, hdet, mul_one, mul_pow, mul_pow, hεA2, hεB2, one_mul, one_mul]

end

end Papers.arxiv_2305_11945
