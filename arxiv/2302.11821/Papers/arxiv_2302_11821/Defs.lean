module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Han, Sanjeev Saxena, "Storage in
   Computational Geometry", arXiv:2302.11821, https://arxiv.org/abs/2302.11821. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.GenericRAM.Algebraic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for *Storage in Computational Geometry* (`arXiv:2302.11821`)

This module defines the canonical Euclidean-plane geometric objects and `Cslib.GenericRAM`
computational models used to formalize *Storage in Computational Geometry* by Yijie Han and
Sanjeev Saxena (`arXiv:2302.11821`).

## Main definitions

* `mkPt2`: constructor for planar points in `EuclideanSpace ℝ (Fin 2)`.
* `lineOfPointSlope` and `lineOfPointAngle`: planar lines through a point with a given slope
  or direction angle.
* `HasRationalCoord`: predicate stating that a planar point has at least one rational coordinate.
* `SixLineConfig` and `StoredSection2Code`: the combined six-line configuration of Section 2
  (Figs. 4–5, `main.tex:331-393`) and its stored 5-real, 2-rational code.
* `HasRealStorageBound`: real-storage bound for `Cslib.GenericRAM` memory (`ℕ → ℕ ⊕ ℝ`),
  allowing arbitrary `ℕ` words alongside at most `c` distinct real values.
* `realAlgebraicFloorModel` and `realGeomFloorModel`: `Cslib.GenericRAM.Model` extensions of
  `Cslib.GenericRAM.Algebraic.real` adding unit-cost integer floor, bitwise word operations,
  and elementary geometric/analytic operations (`sqrt`, `abs`, `sin`, `cos`, `tan`, `arcsin`,
  `arccos`, `arctan`, `exp`, `log`).
* `StripTriangulation`: a genuine `2 * (n + 1)`-triangle planar subdivision of `[0, 1]^2`
  determined by `n` strictly increasing split coordinates `xs : Fin n → ℝ` in `(0, 1)`, together
  with exact closed-triangle bounds (`StripTriangulation.mem_triangle_bounds`,
  `StripTriangulation.mem_triangle_of_closed_bounds`) and strict-interior face uniqueness
  (`StripTriangulation.eq_of_inStrictFace_of_mem_triangle`).
-/

public section

namespace Papers.arxiv_2302_11821

open Cslib.GenericRAM

/-! ### Planar geometry carriers in `EuclideanSpace ℝ (Fin 2)` -/

/-- Construct a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def mkPt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPt2_zero (x y : ℝ) : mkPt2 x y 0 = x := by rfl

@[simp]
theorem mkPt2_one (x y : ℝ) : mkPt2 x y 1 = y := by rfl

theorem mkPt2_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    mkPt2 x₁ y₁ = mkPt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem mkPt2_zero_zero : mkPt2 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> rfl

theorem mkPt2_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkPt2 x₁ y₁ + mkPt2 x₂ y₂ = mkPt2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

theorem mkPt2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPt2 x₁ y₁ - mkPt2 x₂ y₂ = mkPt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

theorem mkPt2_smul (c x y : ℝ) :
    c • mkPt2 x y = mkPt2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

theorem dist_mkPt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt2 x₁ y₁) (mkPt2 x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The planar line passing through `p` with finite slope `m`. -/
def lineOfPointSlope (p : EuclideanSpace ℝ (Fin 2)) (m : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 1 - p 1 = m * (q 0 - p 0)}

theorem mem_lineOfPointSlope_iff {p q : EuclideanSpace ℝ (Fin 2)} {m : ℝ} :
    q ∈ lineOfPointSlope p m ↔ q 1 - p 1 = m * (q 0 - p 0) :=
  by rfl

@[simp]
theorem self_mem_lineOfPointSlope (p : EuclideanSpace ℝ (Fin 2)) (m : ℝ) :
    p ∈ lineOfPointSlope p m := by
  simp [lineOfPointSlope]

/-- The planar line passing through `p` with direction angle `θ` (allowing vertical lines when
`Real.cos θ = 0`). -/
def lineOfPointAngle (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | (q 1 - p 1) * Real.cos θ = (q 0 - p 0) * Real.sin θ}

theorem mem_lineOfPointAngle_iff {p q : EuclideanSpace ℝ (Fin 2)} {θ : ℝ} :
    q ∈ lineOfPointAngle p θ ↔
      (q 1 - p 1) * Real.cos θ = (q 0 - p 0) * Real.sin θ :=
  by rfl

@[simp]
theorem self_mem_lineOfPointAngle (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    p ∈ lineOfPointAngle p θ := by
  simp [lineOfPointAngle]

theorem lineOfPointAngle_eq_lineOfPointSlope {p : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    lineOfPointAngle p θ = lineOfPointSlope p (Real.tan θ) := by
  ext q
  simp only [mem_lineOfPointAngle_iff, mem_lineOfPointSlope_iff, Real.tan_eq_sin_div_cos]
  constructor
  · intro h
    calc
      q 1 - p 1 = ((q 1 - p 1) * Real.cos θ) / Real.cos θ := by field_simp
      _ = ((q 0 - p 0) * Real.sin θ) / Real.cos θ := by rw [h]
      _ = Real.sin θ / Real.cos θ * (q 0 - p 0) := by ring
  · intro h
    rw [h]
    field_simp

/-- A planar point has at least one rational coordinate (`main.tex:375-386`). -/
def HasRationalCoord (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ q : ℚ, p 0 = q) ∨ (∃ q : ℚ, p 1 = q)

theorem hasRationalCoord_iff (p : EuclideanSpace ℝ (Fin 2)) :
    HasRationalCoord p ↔ (∃ q : ℚ, p 0 = q) ∨ (∃ q : ℚ, p 1 = q) := by rfl

/-- Which coordinate of a point is designated rational (`false` for `x`, `true` for `y`). -/
inductive CoordChoice where
  /-- The `x`-coordinate (`p 0`) is stored as a rational number and `p 1` as a real number. -/
  | xRational
  /-- The `y`-coordinate (`p 1`) is stored as a rational number and `p 0` as a real number. -/
  | yRational
  deriving DecidableEq

/-- A planar point represented by one rational coordinate, one real coordinate, and the axis
choice (`main.tex:385-386`). -/
@[ext]
structure RationalCoordPoint where
  /-- Which axis holds the rational coordinate. -/
  choice : CoordChoice
  /-- The rational coordinate value. -/
  ratVal : ℚ
  /-- The remaining real coordinate value. -/
  realVal : ℝ

/-- Decode a `RationalCoordPoint` back into a point of `EuclideanSpace ℝ (Fin 2)`. -/
def RationalCoordPoint.toPt (p : RationalCoordPoint) : EuclideanSpace ℝ (Fin 2) :=
  match p.choice with
  | .xRational => mkPt2 (p.ratVal : ℝ) p.realVal
  | .yRational => mkPt2 p.realVal (p.ratVal : ℝ)

@[simp]
theorem RationalCoordPoint.toPt_xRational (q : ℚ) (y : ℝ) :
    (RationalCoordPoint.mk .xRational q y).toPt = mkPt2 (q : ℝ) y := by rfl

@[simp]
theorem RationalCoordPoint.toPt_yRational (q : ℚ) (x : ℝ) :
    (RationalCoordPoint.mk .yRational q x).toPt = mkPt2 x (q : ℝ) := by rfl

theorem RationalCoordPoint.hasRationalCoord (p : RationalCoordPoint) :
    HasRationalCoord p.toPt := by
  cases p with
  | mk choice ratVal realVal =>
    cases choice
    · left; exact ⟨ratVal, by simp⟩
    · right; exact ⟨ratVal, by simp⟩

/-- The 5-real, 2-rational stored representation proposed in Section 2 (`main.tex:385-386`). -/
@[ext]
structure StoredSection2Code where
  /-- Angle `b₁` between `L₄` and `L₅` at apex `B`. -/
  angleB1 : ℝ
  /-- Angle `b₂` between `L₅` and `L₆` at apex `B`. -/
  angleB2 : ℝ
  /-- Transversal segment length ratio `dist a b / dist b c`. -/
  lengthRatio : ℝ
  /-- Apex `B = (i, j)` stored as 1 real number and 1 rational number. -/
  apexBCode : RationalCoordPoint
  /-- Auxiliary point `(x₀, y₀)` on `L` stored as 1 real number and 1 rational number. -/
  transversalPtCode : RationalCoordPoint

/-- A valid combined six-line geometric configuration from Section 2 (Figs. 4–5,
`main.tex:331-393`), with apex `A = (0, 0)`, apex `B = (i, j) ≠ 0`, six concurrent lines
`L₁..L₃` through `A` and `L₄..L₆` through `B` of finite slopes `slopes 0 .. slopes 5`, and
transversal `L` passing through `(x₀, y₀)` and intersecting the two triples at the common
collinear points `a, b, c` with `b` strictly between `a` and `c`. -/
@[ext]
structure SixLineConfig where
  /-- The 6 real numbers to be stored, realized as the finite slopes of `L₁, ..., L₆`. -/
  slopes : Fin 6 → ℝ
  /-- The second apex `B = (i, j)` coded with one rational and one real coordinate. -/
  apexBCode : RationalCoordPoint
  /-- A point `(x₀, y₀)` on `L` coded with one rational and one real coordinate. -/
  transversalPtCode : RationalCoordPoint
  /-- Direction angle `φ` of the combined transversal `L`. -/
  transversalAngle : ℝ
  /-- Common intersection point `a = L₁ ∩ L₄ ∩ L`. -/
  ptA : EuclideanSpace ℝ (Fin 2)
  /-- Common intersection point `b = L₂ ∩ L₅ ∩ L`. -/
  ptB : EuclideanSpace ℝ (Fin 2)
  /-- Common intersection point `c = L₃ ∩ L₆ ∩ L`. -/
  ptC : EuclideanSpace ℝ (Fin 2)
  /-- Angle `b₁ > 0` between `L₄` and `L₅` at `B`. -/
  angleB1 : ℝ
  /-- Angle `b₂ > 0` between `L₅` and `L₆` at `B`. -/
  angleB2 : ℝ
  /-- Relative angle `C > 0` from `L` to `L₄`. -/
  angleL4 : ℝ
  /-- `B ≠ A = (0, 0)`. -/
  apexB_ne_zero : apexBCode.toPt ≠ 0
  /-- `L` does not pass through `A = (0, 0)`. -/
  origin_not_mem_transversal :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ lineOfPointAngle transversalPtCode.toPt transversalAngle
  /-- `L` does not pass through `B`. -/
  apexB_not_mem_transversal :
    apexBCode.toPt ∉ lineOfPointAngle transversalPtCode.toPt transversalAngle
  /-- Slopes of `L₁, L₂, L₃` are pairwise distinct. -/
  slopes_left_inj :
    Function.Injective (fun i : Fin 3 ↦ slopes ⟨i.1, by omega⟩)
  /-- Slopes of `L₄, L₅, L₆` are pairwise distinct. -/
  slopes_right_inj :
    Function.Injective (fun i : Fin 3 ↦ slopes ⟨i.1 + 3, by omega⟩)
  /-- `a` lies on `L`. -/
  ptA_mem_transversal : ptA ∈ lineOfPointAngle transversalPtCode.toPt transversalAngle
  /-- `b` lies on `L`. -/
  ptB_mem_transversal : ptB ∈ lineOfPointAngle transversalPtCode.toPt transversalAngle
  /-- `c` lies on `L`. -/
  ptC_mem_transversal : ptC ∈ lineOfPointAngle transversalPtCode.toPt transversalAngle
  /-- `a` lies on `L₁` (through `A = 0` with slope `slopes 0`). -/
  ptA_mem_L1 : ptA ∈ lineOfPointSlope 0 (slopes 0)
  /-- `b` lies on `L₂` (through `A = 0` with slope `slopes 1`). -/
  ptB_mem_L2 : ptB ∈ lineOfPointSlope 0 (slopes 1)
  /-- `c` lies on `L₃` (through `A = 0` with slope `slopes 2`). -/
  ptC_mem_L3 : ptC ∈ lineOfPointSlope 0 (slopes 2)
  /-- `a` lies on `L₄` (through `B` with slope `slopes 3`). -/
  ptA_mem_L4 : ptA ∈ lineOfPointSlope apexBCode.toPt (slopes 3)
  /-- `b` lies on `L₅` (through `B` with slope `slopes 4`). -/
  ptB_mem_L5 : ptB ∈ lineOfPointSlope apexBCode.toPt (slopes 4)
  /-- `c` lies on `L₆` (through `B` with slope `slopes 5`). -/
  ptC_mem_L6 : ptC ∈ lineOfPointSlope apexBCode.toPt (slopes 5)
  /-- `b` lies strictly between `a` and `c` on `L`. -/
  ptB_between : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ptB = (1 - t) • ptA + t • ptC
  /-- `a ≠ c` (so `a, b, c` are pairwise distinct). -/
  ptA_ne_ptC : ptA ≠ ptC
  /-- Positivity of `b₁`. -/
  angleB1_pos : 0 < angleB1
  /-- Positivity of `b₂`. -/
  angleB2_pos : 0 < angleB2
  /-- Positivity of the relative angle `C = ∠(L, L₄)`. -/
  angleL4_pos : 0 < angleL4
  /-- All three rays from `B` lie in the open half-plane bounded by `L`. -/
  angle_sum_lt_pi : angleL4 + angleB1 + angleB2 < Real.pi
  /-- `L₄` is non-vertical and has direction angle `φ + C`. -/
  cos_L4_ne_zero : Real.cos (transversalAngle + angleL4) ≠ 0
  /-- Slope of `L₄` equals `tan (φ + C)`. -/
  slope3_eq : slopes 3 = Real.tan (transversalAngle + angleL4)
  /-- `L₅` is non-vertical and has direction angle `φ + C + b₁`. -/
  cos_L5_ne_zero : Real.cos (transversalAngle + angleL4 + angleB1) ≠ 0
  /-- Slope of `L₅` equals `tan (φ + C + b₁)`. -/
  slope4_eq : slopes 4 = Real.tan (transversalAngle + angleL4 + angleB1)
  /-- `L₆` is non-vertical and has direction angle `φ + C + b₁ + b₂`. -/
  cos_L6_ne_zero : Real.cos (transversalAngle + angleL4 + angleB1 + angleB2) ≠ 0
  /-- Slope of `L₆` equals `tan (φ + C + b₁ + b₂)`. -/
  slope5_eq : slopes 5 = Real.tan (transversalAngle + angleL4 + angleB1 + angleB2)
  /-- The Euclidean angle `∠ a B b` equals `b₁`. -/
  euclideanAngle_aBb : EuclideanGeometry.angle ptA apexBCode.toPt ptB = angleB1
  /-- The Euclidean angle `∠ b B c` equals `b₂`. -/
  euclideanAngle_bBc : EuclideanGeometry.angle ptB apexBCode.toPt ptC = angleB2

/-- The stored 5-real, 2-rational code extracted from a `SixLineConfig` (`main.tex:385-386`). -/
noncomputable def SixLineConfig.storedCode (cfg : SixLineConfig) : StoredSection2Code where
  angleB1 := cfg.angleB1
  angleB2 := cfg.angleB2
  lengthRatio := dist cfg.ptA cfg.ptB / dist cfg.ptB cfg.ptC
  apexBCode := cfg.apexBCode
  transversalPtCode := cfg.transversalPtCode

@[simp]
theorem SixLineConfig.storedCode_angleB1 (cfg : SixLineConfig) :
    cfg.storedCode.angleB1 = cfg.angleB1 := by rfl

@[simp]
theorem SixLineConfig.storedCode_angleB2 (cfg : SixLineConfig) :
    cfg.storedCode.angleB2 = cfg.angleB2 := by rfl

@[simp]
theorem SixLineConfig.storedCode_lengthRatio (cfg : SixLineConfig) :
    cfg.storedCode.lengthRatio = dist cfg.ptA cfg.ptB / dist cfg.ptB cfg.ptC := by rfl

@[simp]
theorem SixLineConfig.storedCode_apexBCode (cfg : SixLineConfig) :
    cfg.storedCode.apexBCode = cfg.apexBCode := by rfl

@[simp]
theorem SixLineConfig.storedCode_transversalPtCode (cfg : SixLineConfig) :
    cfg.storedCode.transversalPtCode = cfg.transversalPtCode := by rfl

theorem SixLineConfig.ptA_ne_ptB (cfg : SixLineConfig) : cfg.ptA ≠ cfg.ptB := by
  obtain ⟨t, ht0, _, hB⟩ := cfg.ptB_between
  intro h
  have h1 : t • (cfg.ptC - cfg.ptA) = 0 := by
    have : cfg.ptB - cfg.ptA = t • (cfg.ptC - cfg.ptA) := by
      rw [hB]
      module
    rw [← h, sub_self] at this
    exact this.symm
  rcases smul_eq_zero.mp h1 with ht | hca
  · linarith
  · exact cfg.ptA_ne_ptC (sub_eq_zero.mp hca).symm

theorem SixLineConfig.ptB_ne_ptC (cfg : SixLineConfig) : cfg.ptB ≠ cfg.ptC := by
  obtain ⟨t, _, ht1, hB⟩ := cfg.ptB_between
  intro h
  have h1 : (1 - t) • (cfg.ptA - cfg.ptC) = 0 := by
    have : cfg.ptB - cfg.ptC = (1 - t) • (cfg.ptA - cfg.ptC) := by
      rw [hB]
      module
    rw [h, sub_self] at this
    exact this.symm
  rcases smul_eq_zero.mp h1 with ht | hac
  · linarith
  · exact cfg.ptA_ne_ptC (sub_eq_zero.mp hac)

theorem SixLineConfig.lengthRatio_pos (cfg : SixLineConfig) :
    0 < cfg.storedCode.lengthRatio := by
  dsimp [SixLineConfig.storedCode]
  exact div_pos (dist_pos.mpr cfg.ptA_ne_ptB) (dist_pos.mpr cfg.ptB_ne_ptC)

/-! ### Real RAM storage bounds and extended `Cslib.GenericRAM.Model` instances -/

/-- A tagged memory `mem : ℕ → ℕ ⊕ ℝ` uses at most `c` real numbers of real storage (while
allowing arbitrary `ℕ` words in any other cells). -/
def HasRealStorageBound (c : ℕ) (mem : ℕ → ℕ ⊕ ℝ) : Prop :=
  ∃ z : Fin c → ℝ, ∀ a r, mem a = Sum.inr r → r ∈ Set.range z

theorem hasRealStorageBound_iff (c : ℕ) (mem : ℕ → ℕ ⊕ ℝ) :
    HasRealStorageBound c mem ↔
      ∃ z : Fin c → ℝ, ∀ a r, mem a = Sum.inr r → r ∈ Set.range z := by rfl

theorem HasRealStorageBound.mono {c₁ c₂ : ℕ} {mem : ℕ → ℕ ⊕ ℝ} (hle : c₁ ≤ c₂)
    (h : HasRealStorageBound c₁ mem) : HasRealStorageBound c₂ mem := by
  obtain ⟨z, hz⟩ := h
  cases c₁ with
  | zero =>
    refine ⟨fun _ ↦ 0, fun a r hr ↦ ?_⟩
    obtain ⟨i, _⟩ := hz a r hr
    exact Fin.elim0 i
  | succ k =>
    refine ⟨fun j ↦ if hj : j.1 < k + 1 then z ⟨j.1, hj⟩ else z 0, fun a r hr ↦ ?_⟩
    obtain ⟨i, hi⟩ := hz a r hr
    refine ⟨⟨i.1, lt_of_lt_of_le i.isLt hle⟩, ?_⟩
    simp [i.isLt, hi]

/-- Operations for the extended algebraic-plus-floor Real RAM model (strictly extending
`Cslib.GenericRAM.Algebraic.real` with unit-cost floor and bitwise word operations). -/
inductive AlgFloorOp where
  /-- Natural addition. -/
  | wordAdd
  /-- Natural subtraction (faults on underflow). -/
  | wordSub
  /-- Natural multiplication. -/
  | wordMul
  /-- Natural quotient (faults on zero divisor). -/
  | wordDiv
  /-- Natural remainder (faults on zero divisor). -/
  | wordMod
  /-- Bitwise AND on natural words. -/
  | wordAnd
  /-- Bitwise OR on natural words. -/
  | wordOr
  /-- Bitwise XOR on natural words. -/
  | wordXor
  /-- Left bit shift `a * 2 ^ b`. -/
  | wordShl
  /-- Right bit shift `a / 2 ^ b`. -/
  | wordShr
  /-- Exact real addition. -/
  | add
  /-- Exact real subtraction. -/
  | sub
  /-- Exact real multiplication. -/
  | mul
  /-- Exact real division (faults on zero divisor). -/
  | div
  /-- Exact real negation. -/
  | neg
  /-- Convert a natural word to a real number. -/
  | toReal
  /-- Integer floor of a real number returned as an integer-valued real number. -/
  | floorReal
  /-- Nonnegative integer floor `⌊x⌋₊` returned as a natural word. -/
  | natFloor
  deriving DecidableEq

/-- Arity of each `AlgFloorOp`. -/
abbrev AlgFloorOp.arity : AlgFloorOp → ℕ
  | .neg | .toReal | .floorReal | .natFloor => 1
  | _ => 2

/-- Operation signature for `realAlgebraicFloorModel`. -/
abbrev algFloorOperations : Cslib.Circuits.Signature :=
  ⟨AlgFloorOp, AlgFloorOp.arity⟩

/-- Evaluate an `AlgFloorOp` on tagged `ℕ ⊕ ℝ` operands. -/
noncomputable def evalAlgFloorOp :
    (op : AlgFloorOp) → (Fin op.arity → ℕ ⊕ ℝ) → Option (ℕ ⊕ ℝ)
  | .wordAdd, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a + b))
    | _, _ => none
  | .wordSub, xs => match xs 0, xs 1 with
    | .inl a, .inl b => if b ≤ a then some (.inl (a - b)) else none
    | _, _ => none
  | .wordMul, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a * b))
    | _, _ => none
  | .wordDiv, xs => match xs 0, xs 1 with
    | .inl a, .inl b => if b = 0 then none else some (.inl (a / b))
    | _, _ => none
  | .wordMod, xs => match xs 0, xs 1 with
    | .inl a, .inl b => if b = 0 then none else some (.inl (a % b))
    | _, _ => none
  | .wordAnd, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a &&& b))
    | _, _ => none
  | .wordOr, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a ||| b))
    | _, _ => none
  | .wordXor, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a ^^^ b))
    | _, _ => none
  | .wordShl, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a <<< b))
    | _, _ => none
  | .wordShr, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a >>> b))
    | _, _ => none
  | .add, xs => match xs 0, xs 1 with
    | .inr a, .inr b => some (.inr (a + b))
    | _, _ => none
  | .sub, xs => match xs 0, xs 1 with
    | .inr a, .inr b => some (.inr (a - b))
    | _, _ => none
  | .mul, xs => match xs 0, xs 1 with
    | .inr a, .inr b => some (.inr (a * b))
    | _, _ => none
  | .div, xs => match xs 0, xs 1 with
    | .inr a, .inr b => if b = 0 then none else some (.inr (a / b))
    | _, _ => none
  | .neg, xs => match xs 0 with
    | .inr a => some (.inr (-a))
    | _ => none
  | .toReal, xs => match xs 0 with
    | .inl a => some (.inr (a : ℝ))
    | _ => none
  | .floorReal, xs => match xs 0 with
    | .inr a => some (.inr ((Int.floor a : ℤ) : ℝ))
    | _ => none
  | .natFloor, xs => match xs 0 with
    | .inr a => some (.inl (Nat.floor a))
    | _ => none

@[simp]
theorem evalAlgFloorOp_wordAdd (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordAdd xs = match xs 0, xs 1 with
      | .inl a, .inl b => some (.inl (a + b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordSub (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordSub xs = match xs 0, xs 1 with
      | .inl a, .inl b => if b ≤ a then some (.inl (a - b)) else none | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordMul (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordMul xs = match xs 0, xs 1 with
      | .inl a, .inl b => some (.inl (a * b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordDiv (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordDiv xs = match xs 0, xs 1 with
      | .inl a, .inl b => if b = 0 then none else some (.inl (a / b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordMod (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordMod xs = match xs 0, xs 1 with
      | .inl a, .inl b => if b = 0 then none else some (.inl (a % b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordAnd (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordAnd xs = match xs 0, xs 1 with
      | .inl a, .inl b => some (.inl (a &&& b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordOr (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordOr xs = match xs 0, xs 1 with
      | .inl a, .inl b => some (.inl (a ||| b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordXor (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordXor xs = match xs 0, xs 1 with
      | .inl a, .inl b => some (.inl (a ^^^ b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordShl (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordShl xs = match xs 0, xs 1 with
      | .inl a, .inl b => some (.inl (a <<< b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_wordShr (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .wordShr xs = match xs 0, xs 1 with
      | .inl a, .inl b => some (.inl (a >>> b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_add (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .add xs = match xs 0, xs 1 with
      | .inr a, .inr b => some (.inr (a + b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_sub (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .sub xs = match xs 0, xs 1 with
      | .inr a, .inr b => some (.inr (a - b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_mul (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .mul xs = match xs 0, xs 1 with
      | .inr a, .inr b => some (.inr (a * b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_div (xs : Fin 2 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .div xs = match xs 0, xs 1 with
      | .inr a, .inr b => if b = 0 then none else some (.inr (a / b)) | _, _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_neg (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .neg xs = match xs 0 with | .inr a => some (.inr (-a)) | _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_toReal (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .toReal xs =
      match xs 0 with | .inl a => some (.inr (a : ℝ)) | _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_floorReal (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .floorReal xs = match xs 0 with
      | .inr a => some (.inr ((Int.floor a : ℤ) : ℝ)) | _ => none := by rfl

@[simp]
theorem evalAlgFloorOp_natFloor (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalAlgFloorOp .natFloor xs = match xs 0 with
      | .inr a => some (.inl (Nat.floor a)) | _ => none := by rfl

/-- Exact algebraic Real RAM extended with unit-cost floor (`⌊·⌋`) and arbitrary unbounded
integer/bitwise word operations, instantiated as a `Cslib.GenericRAM.Model`. -/
noncomputable abbrev realAlgebraicFloorModel : Model where
  Value := ℕ ⊕ ℝ
  Address := ℕ
  Config := Unit
  Const := Cslib.GenericRAM.Algebraic.Const
  operations := algFloorOperations
  tests := Cslib.GenericRAM.Algebraic.tests
  constant _ := Cslib.GenericRAM.Algebraic.constant
  evalOp _ := evalAlgFloorOp
  evalTest _ := Cslib.GenericRAM.Algebraic.evalTest (fun a b : ℝ ↦ some (decide (a < b)))
  admissible _ _ := true
  address _ v := match v with | .inl n => some n | .inr _ => none
  validMove _ _ := true
  validPC _ _ := true

/-- Operations for the full geometric-analytic Real RAM model (including all `AlgFloorOp`s
plus `sqrt`, `abs`, `sin`, `cos`, `tan`, `arcsin`, `arccos`, `arctan`, `exp`, `log`). -/
inductive GeomFloorOp where
  /-- Any algebraic, word, bitwise, or floor operation. -/
  | base (op : AlgFloorOp)
  /-- Square root `√x`. -/
  | sqrt
  /-- Absolute value `|x|`. -/
  | abs
  /-- Sine `sin x`. -/
  | sin
  /-- Cosine `cos x`. -/
  | cos
  /-- Tangent `tan x`. -/
  | tan
  /-- Arcsine `arcsin x`. -/
  | arcsin
  /-- Arccosine `arccos x`. -/
  | arccos
  /-- Arctangent `arctan x`. -/
  | arctan
  /-- Exponential `exp x`. -/
  | exp
  /-- Natural logarithm `log x`. -/
  | log
  deriving DecidableEq

/-- Arity of each `GeomFloorOp`. -/
abbrev GeomFloorOp.arity : GeomFloorOp → ℕ
  | .base op => op.arity
  | _ => 1

/-- Operation signature for `realGeomFloorModel`. -/
abbrev geomFloorOperations : Cslib.Circuits.Signature :=
  ⟨GeomFloorOp, GeomFloorOp.arity⟩

/-- Evaluate a `GeomFloorOp` on tagged `ℕ ⊕ ℝ` operands. -/
noncomputable def evalGeomFloorOp :
    (op : GeomFloorOp) → (Fin op.arity → ℕ ⊕ ℝ) → Option (ℕ ⊕ ℝ)
  | .base op, xs => evalAlgFloorOp op xs
  | .sqrt, xs => match xs 0 with | .inr a => some (.inr (Real.sqrt a)) | _ => none
  | .abs, xs => match xs 0 with | .inr a => some (.inr |a|) | _ => none
  | .sin, xs => match xs 0 with | .inr a => some (.inr (Real.sin a)) | _ => none
  | .cos, xs => match xs 0 with | .inr a => some (.inr (Real.cos a)) | _ => none
  | .tan, xs => match xs 0 with | .inr a => some (.inr (Real.tan a)) | _ => none
  | .arcsin, xs => match xs 0 with | .inr a => some (.inr (Real.arcsin a)) | _ => none
  | .arccos, xs => match xs 0 with | .inr a => some (.inr (Real.arccos a)) | _ => none
  | .arctan, xs => match xs 0 with | .inr a => some (.inr (Real.arctan a)) | _ => none
  | .exp, xs => match xs 0 with | .inr a => some (.inr (Real.exp a)) | _ => none
  | .log, xs => match xs 0 with | .inr a => some (.inr (Real.log a)) | _ => none

@[simp]
theorem evalGeomFloorOp_base (op : AlgFloorOp) (xs : Fin op.arity → ℕ ⊕ ℝ) :
    evalGeomFloorOp (.base op) xs = evalAlgFloorOp op xs := by rfl

@[simp]
theorem evalGeomFloorOp_sqrt (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .sqrt xs = match xs 0 with | .inr a => some (.inr (Real.sqrt a)) | _ => none :=
  by rfl

@[simp]
theorem evalGeomFloorOp_abs (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .abs xs = match xs 0 with | .inr a => some (.inr |a|) | _ => none := by rfl

@[simp]
theorem evalGeomFloorOp_sin (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .sin xs = match xs 0 with | .inr a => some (.inr (Real.sin a)) | _ => none :=
  by rfl

@[simp]
theorem evalGeomFloorOp_cos (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .cos xs = match xs 0 with | .inr a => some (.inr (Real.cos a)) | _ => none :=
  by rfl

@[simp]
theorem evalGeomFloorOp_tan (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .tan xs = match xs 0 with | .inr a => some (.inr (Real.tan a)) | _ => none :=
  by rfl

@[simp]
theorem evalGeomFloorOp_arcsin (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .arcsin xs = match xs 0 with
      | .inr a => some (.inr (Real.arcsin a)) | _ => none := by rfl

@[simp]
theorem evalGeomFloorOp_arccos (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .arccos xs = match xs 0 with
      | .inr a => some (.inr (Real.arccos a)) | _ => none := by rfl

@[simp]
theorem evalGeomFloorOp_arctan (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .arctan xs = match xs 0 with
      | .inr a => some (.inr (Real.arctan a)) | _ => none := by rfl

@[simp]
theorem evalGeomFloorOp_exp (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .exp xs = match xs 0 with | .inr a => some (.inr (Real.exp a)) | _ => none :=
  by rfl

@[simp]
theorem evalGeomFloorOp_log (xs : Fin 1 → ℕ ⊕ ℝ) :
    evalGeomFloorOp .log xs = match xs 0 with | .inr a => some (.inr (Real.log a)) | _ => none :=
  by rfl

/-- Full geometric-analytic Real RAM model (algebraic + floor + bitwise word ops + `sqrt`,
`abs`, trigonometric/inverse-trigonometric, `exp`, `log`) as a `Cslib.GenericRAM.Model`. -/
noncomputable abbrev realGeomFloorModel : Model where
  Value := ℕ ⊕ ℝ
  Address := ℕ
  Config := Unit
  Const := Cslib.GenericRAM.Algebraic.Const
  operations := geomFloorOperations
  tests := Cslib.GenericRAM.Algebraic.tests
  constant _ := Cslib.GenericRAM.Algebraic.constant
  evalOp _ := evalGeomFloorOp
  evalTest _ := Cslib.GenericRAM.Algebraic.evalTest (fun a b : ℝ ↦ some (decide (a < b)))
  admissible _ _ := true
  address _ v := match v with | .inl n => some n | .inr _ => none
  validMove _ _ := true
  validPC _ _ := true

/-! ### Planar triangular subdivisions for point location (Section 5, Theorem 2) -/

/-- A planar triangular subdivision of the unit square `[0, 1]^2` into `2 * (n + 1)` non-overlapping
closed Euclidean triangles determined by `n` strictly increasing vertical split lines
`0 < xs 0 < ... < xs (n - 1) < 1`. -/
@[ext]
structure StripTriangulation (n : ℕ) where
  /-- The `n` vertical strip boundary coordinates in `(0, 1)`. -/
  xs : Fin n → ℝ
  /-- The split coordinates are strictly increasing. -/
  strictMono : StrictMono xs
  /-- Every split coordinate lies strictly inside `(0, 1)`. -/
  mem_Ioo : ∀ i, xs i ∈ Set.Ioo (0 : ℝ) 1

/-- The `n + 2` ordered boundary coordinates `0 < xs 0 < ... < xs (n - 1) < 1`. -/
def StripTriangulation.boundary {n : ℕ} (T : StripTriangulation n) (k : Fin (n + 2)) : ℝ :=
  if h0 : k.1 = 0 then 0
  else if h1 : k.1 ≤ n then T.xs ⟨k.1 - 1, by omega⟩
  else 1

theorem StripTriangulation.boundary_zero {n : ℕ} (T : StripTriangulation n) :
    T.boundary 0 = 0 := by
  simp [StripTriangulation.boundary]

theorem StripTriangulation.boundary_last {n : ℕ} (T : StripTriangulation n) :
    T.boundary (Fin.last (n + 1)) = 1 := by
  simp [StripTriangulation.boundary]

theorem StripTriangulation.boundary_succ_castSucc {n : ℕ} (T : StripTriangulation n)
    (i : Fin n) :
    T.boundary ⟨i.1 + 1, by omega⟩ = T.xs i := by
  have hle : i.1 + 1 ≤ n := i.isLt
  simp [StripTriangulation.boundary, hle]

theorem StripTriangulation.boundary_strictMono {n : ℕ} (T : StripTriangulation n) :
    StrictMono T.boundary := by
  intro j k hjk
  change j.1 < k.1 at hjk
  dsimp [StripTriangulation.boundary]
  split_ifs with hj0 hk0 hj1 hk1 hj1' hk1'
  · omega
  · exact (T.mem_Ioo _).1
  · linarith
  · omega
  · exact T.strictMono (Fin.mk_lt_mk.mpr (by omega))
  · exact (T.mem_Ioo _).2
  · omega
  · omega
  · omega

/-- The three vertices of triangle `idx : Fin (2 * (n + 1))` in `StripTriangulation n`.
Even index `2k` is the lower-right triangle `{(b_k, 0), (b_{k+1}, 0), (b_{k+1}, 1)}`;
odd index `2k + 1` is the upper-left triangle `{(b_k, 0), (b_{k+1}, 1), (b_k, 1)}`. -/
def StripTriangulation.triangleVertices {n : ℕ} (T : StripTriangulation n)
    (idx : Fin (2 * (n + 1))) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  let k := idx.1 / 2
  let bk := T.boundary ⟨k, by omega⟩
  let bk1 := T.boundary ⟨k + 1, by omega⟩
  if idx.1 % 2 = 0 then
    ![mkPt2 bk 0, mkPt2 bk1 0, mkPt2 bk1 1]
  else
    ![mkPt2 bk 0, mkPt2 bk1 1, mkPt2 bk 1]

/-- The closed Euclidean triangle corresponding to face index `idx : Fin (2 * (n + 1))`. -/
def StripTriangulation.triangle {n : ℕ} (T : StripTriangulation n)
    (idx : Fin (2 * (n + 1))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range (T.triangleVertices idx))

/-- Strict interior membership predicate for face `idx` of `StripTriangulation n`. -/
def StripTriangulation.InStrictFace {n : ℕ} (T : StripTriangulation n)
    (idx : Fin (2 * (n + 1))) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  let k := idx.1 / 2
  let bk := T.boundary ⟨k, by omega⟩
  let bk1 := T.boundary ⟨k + 1, by omega⟩
  bk < p 0 ∧ p 0 < bk1 ∧ 0 < p 1 ∧ p 1 < 1 ∧
    if idx.1 % 2 = 0 then
      p 1 * (bk1 - bk) < p 0 - bk
    else
      p 0 - bk < p 1 * (bk1 - bk)

/-- Characterization of `StripTriangulation.InStrictFace` without unfolding across modules. -/
theorem StripTriangulation.inStrictFace_iff {n : ℕ} (T : StripTriangulation n)
    (idx : Fin (2 * (n + 1))) (p : EuclideanSpace ℝ (Fin 2)) :
    T.InStrictFace idx p ↔
      T.boundary ⟨idx.1 / 2, by omega⟩ < p 0 ∧
      p 0 < T.boundary ⟨idx.1 / 2 + 1, by omega⟩ ∧
      0 < p 1 ∧ p 1 < 1 ∧
      if idx.1 % 2 = 0 then
        p 1 * (T.boundary ⟨idx.1 / 2 + 1, by omega⟩ - T.boundary ⟨idx.1 / 2, by omega⟩) <
          p 0 - T.boundary ⟨idx.1 / 2, by omega⟩
      else
        p 0 - T.boundary ⟨idx.1 / 2, by omega⟩ <
          p 1 * (T.boundary ⟨idx.1 / 2 + 1, by omega⟩ - T.boundary ⟨idx.1 / 2, by omega⟩) :=
  by rfl

/-- Closed-triangle necessity: if `p ∈ T.triangle j`, then `p` satisfies the closed strip and
diagonal inequalities of triangle `j`. -/
theorem StripTriangulation.mem_triangle_bounds {n : ℕ} (T : StripTriangulation n)
    (j : Fin (2 * (n + 1))) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ T.triangle j) :
    let k := j.1 / 2
    let bk := T.boundary ⟨k, by omega⟩
    let bk1 := T.boundary ⟨k + 1, by omega⟩
    bk ≤ p 0 ∧ p 0 ≤ bk1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧
      if j.1 % 2 = 0 then
        p 1 * (bk1 - bk) ≤ p 0 - bk
      else
        p 0 - bk ≤ p 1 * (bk1 - bk) := by
  dsimp only
  set k := j.1 / 2
  set bk := T.boundary ⟨k, by omega⟩
  set bk1 := T.boundary ⟨k + 1, by omega⟩
  have hlt : bk < bk1 := T.boundary_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  dsimp [StripTriangulation.triangle, StripTriangulation.triangleVertices] at hp
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, w, hw_nonneg, hw_sum, hcomb⟩ := hp
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hcomb
  have hpx := congrFun (congrArg WithLp.ofLp hcomb.symm) 0
  have hpy := congrFun (congrArg WithLp.ofLp hcomb.symm) 1
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at hpx hpy
  by_cases heven : j.1 % 2 = 0
  · simp only [heven, ↓reduceIte] at hpx hpy ⊢
    let vs : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![mkPt2 bk 0, mkPt2 bk1 0, mkPt2 bk1 1]
    have hverts_x : ∀ i ∈ s, bk ≤ (vs i).ofLp 0 ∧ (vs i).ofLp 0 ≤ bk1 := by
      intro i _; fin_cases i <;> simp [vs, le_of_lt hlt]
    have hverts_y : ∀ i ∈ s, (0 : ℝ) ≤ (vs i).ofLp 1 ∧ (vs i).ofLp 1 ≤ 1 := by
      intro i _; fin_cases i <;> simp [vs]
    have hverts_diag : ∀ i ∈ s, (vs i).ofLp 1 * (bk1 - bk) ≤ (vs i).ofLp 0 - bk := by
      intro i _; fin_cases i <;> simp [vs, le_of_lt hlt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc
        bk = ∑ i ∈ s, w i * bk := by rw [← Finset.sum_mul, hw_sum, one_mul]
        _ ≤ ∑ i ∈ s, w i * (vs i).ofLp 0 :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_x i hi).1 (hw_nonneg i hi)
        _ = p.ofLp 0 := hpx.symm
    · calc
        p.ofLp 0 = ∑ i ∈ s, w i * (vs i).ofLp 0 := hpx
        _ ≤ ∑ i ∈ s, w i * bk1 :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_x i hi).2 (hw_nonneg i hi)
        _ = bk1 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    · calc
        (0 : ℝ) = ∑ i ∈ s, w i * 0 := by simp
        _ ≤ ∑ i ∈ s, w i * (vs i).ofLp 1 :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_y i hi).1 (hw_nonneg i hi)
        _ = p.ofLp 1 := hpy.symm
    · calc
        p.ofLp 1 = ∑ i ∈ s, w i * (vs i).ofLp 1 := hpy
        _ ≤ ∑ i ∈ s, w i * 1 :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_y i hi).2 (hw_nonneg i hi)
        _ = 1 := by simp [hw_sum]
    · calc
        p.ofLp 1 * (bk1 - bk) = ∑ i ∈ s, w i * ((vs i).ofLp 1 * (bk1 - bk)) := by
            rw [hpy, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i ∈ s, w i * ((vs i).ofLp 0 - bk) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_diag i hi) (hw_nonneg i hi)
        _ = p.ofLp 0 - bk := by
            have hsplit :
                ∑ i ∈ s, w i * ((vs i).ofLp 0 - bk) =
                  (∑ i ∈ s, w i * (vs i).ofLp 0) - (∑ i ∈ s, w i) * bk := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hsplit, ← hpx, hw_sum, one_mul]
  · simp only [heven, ↓reduceIte] at hpx hpy ⊢
    let vs : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![mkPt2 bk 0, mkPt2 bk1 1, mkPt2 bk 1]
    have hverts_x : ∀ i ∈ s, bk ≤ (vs i).ofLp 0 ∧ (vs i).ofLp 0 ≤ bk1 := by
      intro i _; fin_cases i <;> simp [vs, le_of_lt hlt]
    have hverts_y : ∀ i ∈ s, (0 : ℝ) ≤ (vs i).ofLp 1 ∧ (vs i).ofLp 1 ≤ 1 := by
      intro i _; fin_cases i <;> simp [vs]
    have hverts_diag : ∀ i ∈ s, (vs i).ofLp 0 - bk ≤ (vs i).ofLp 1 * (bk1 - bk) := by
      intro i _; fin_cases i <;> simp [vs, le_of_lt hlt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc
        bk = ∑ i ∈ s, w i * bk := by rw [← Finset.sum_mul, hw_sum, one_mul]
        _ ≤ ∑ i ∈ s, w i * (vs i).ofLp 0 :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_x i hi).1 (hw_nonneg i hi)
        _ = p.ofLp 0 := hpx.symm
    · calc
        p.ofLp 0 = ∑ i ∈ s, w i * (vs i).ofLp 0 := hpx
        _ ≤ ∑ i ∈ s, w i * bk1 :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_x i hi).2 (hw_nonneg i hi)
        _ = bk1 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    · calc
        (0 : ℝ) = ∑ i ∈ s, w i * 0 := by simp
        _ ≤ ∑ i ∈ s, w i * (vs i).ofLp 1 :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_y i hi).1 (hw_nonneg i hi)
        _ = p.ofLp 1 := hpy.symm
    · calc
        p.ofLp 1 = ∑ i ∈ s, w i * (vs i).ofLp 1 := hpy
        _ ≤ ∑ i ∈ s, w i * 1 :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_y i hi).2 (hw_nonneg i hi)
        _ = 1 := by simp [hw_sum]
    · calc
        p.ofLp 0 - bk = ∑ i ∈ s, w i * ((vs i).ofLp 0 - bk) := by
            have hsplit :
                ∑ i ∈ s, w i * ((vs i).ofLp 0 - bk) =
                  (∑ i ∈ s, w i * (vs i).ofLp 0) - (∑ i ∈ s, w i) * bk := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hsplit, ← hpx, hw_sum, one_mul]
        _ ≤ ∑ i ∈ s, w i * ((vs i).ofLp 1 * (bk1 - bk)) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hverts_diag i hi) (hw_nonneg i hi)
        _ = p.ofLp 1 * (bk1 - bk) := by
            rw [hpy, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Closed-triangle sufficiency: if `p` satisfies the closed strip and diagonal inequalities of
triangle `idx`, then `p ∈ T.triangle idx`. -/
theorem StripTriangulation.mem_triangle_of_closed_bounds {n : ℕ} (T : StripTriangulation n)
    (idx : Fin (2 * (n + 1))) {p : EuclideanSpace ℝ (Fin 2)}
    (hx0 : T.boundary ⟨idx.1 / 2, by omega⟩ ≤ p 0)
    (hx1 : p 0 ≤ T.boundary ⟨idx.1 / 2 + 1, by omega⟩)
    (hy0 : 0 ≤ p 1) (hy1 : p 1 ≤ 1)
    (hdiag :
      if idx.1 % 2 = 0 then
        p 1 * (T.boundary ⟨idx.1 / 2 + 1, by omega⟩ - T.boundary ⟨idx.1 / 2, by omega⟩) ≤
          p 0 - T.boundary ⟨idx.1 / 2, by omega⟩
      else
        p 0 - T.boundary ⟨idx.1 / 2, by omega⟩ ≤
          p 1 * (T.boundary ⟨idx.1 / 2 + 1, by omega⟩ - T.boundary ⟨idx.1 / 2, by omega⟩)) :
    p ∈ T.triangle idx := by
  set k := idx.1 / 2
  set bk := T.boundary ⟨k, by omega⟩
  set bk1 := T.boundary ⟨k + 1, by omega⟩
  have hlen : 0 < bk1 - bk :=
    sub_pos.mpr (T.boundary_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
  dsimp [StripTriangulation.triangle, StripTriangulation.triangleVertices]
  rw [convexHull_range_eq_exists_affineCombination]
  by_cases heven : idx.1 % 2 = 0
  · simp only [heven, ↓reduceIte] at hdiag ⊢
    set w0 := (bk1 - p 0) / (bk1 - bk)
    set w1 := (p 0 - bk) / (bk1 - bk) - p 1
    set w2 := p 1
    refine ⟨Finset.univ, ![w0, w1, w2], ?_, ?_, ?_⟩
    · intro i _
      fin_cases i
      · exact div_nonneg (by linarith) (le_of_lt hlen)
      · dsimp [w1]
        have : p 1 ≤ (p 0 - bk) / (bk1 - bk) := (le_div_iff₀ hlen).mpr hdiag
        linarith
      · exact hy0
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp [w0, w1, w2]; field_simp [hlen.ne']; ring
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp [w0, w1, w2]; field_simp [hlen.ne']; ring)]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mkPt2_smul, mkPt2_add]
      ext i
      fin_cases i
      · change w0 * bk + w1 * bk1 + w2 * bk1 = p 0
        dsimp [w0, w1, w2]
        field_simp [hlen.ne']
        ring
      · change w0 * 0 + w1 * 0 + w2 * 1 = p 1
        dsimp [w0, w1, w2]
        ring
  · simp only [heven, ↓reduceIte] at hdiag ⊢
    set w0 := 1 - p 1
    set w1 := (p 0 - bk) / (bk1 - bk)
    set w2 := p 1 - (p 0 - bk) / (bk1 - bk)
    refine ⟨Finset.univ, ![w0, w1, w2], ?_, ?_, ?_⟩
    · intro i _
      fin_cases i
      · exact sub_nonneg.mpr hy1
      · exact div_nonneg (by linarith) (le_of_lt hlen)
      · dsimp [w2]
        have : (p 0 - bk) / (bk1 - bk) ≤ p 1 := (div_le_iff₀ hlen).mpr hdiag
        linarith
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp [w0, w1, w2]; ring
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp [w0, w1, w2]; ring)]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mkPt2_smul, mkPt2_add]
      ext i
      fin_cases i
      · change w0 * bk + w1 * bk1 + w2 * bk = p 0
        dsimp [w0, w1, w2]
        field_simp [hlen.ne']
        ring
      · change w0 * 0 + w1 * 1 + w2 * 1 = p 1
        dsimp [w0, w1, w2]
        ring

/-- Every point strictly inside face `idx` belongs to the closed Euclidean triangle `idx`. -/
theorem StripTriangulation.inStrictFace_subset_triangle {n : ℕ} (T : StripTriangulation n)
    (idx : Fin (2 * (n + 1))) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : T.InStrictFace idx p) : p ∈ T.triangle idx := by
  obtain ⟨hx0, hx1, hy0, hy1, hdiag⟩ := (T.inStrictFace_iff idx p).mp hp
  refine T.mem_triangle_of_closed_bounds idx (le_of_lt hx0) (le_of_lt hx1)
    (le_of_lt hy0) (le_of_lt hy1) ?_
  split_ifs at hdiag ⊢ <;> exact le_of_lt hdiag

/-- A point strictly inside face `idx` belongs to no other closed triangle of
`StripTriangulation n`. -/
theorem StripTriangulation.eq_of_inStrictFace_of_mem_triangle {n : ℕ} (T : StripTriangulation n)
    {idx j : Fin (2 * (n + 1))} {p : EuclideanSpace ℝ (Fin 2)}
    (hstrict : T.InStrictFace idx p) (hmem : p ∈ T.triangle j) : j = idx := by
  have hcl := T.mem_triangle_bounds j hmem
  obtain ⟨hi0, hi1, _, _, hidiag⟩ := (T.inStrictFace_iff idx p).mp hstrict
  obtain ⟨hj0, hj1, _, _, hjdiag⟩ := hcl
  have hdiv : j.1 / 2 = idx.1 / 2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hb : T.boundary ⟨j.1 / 2 + 1, by omega⟩ ≤ T.boundary ⟨idx.1 / 2, by omega⟩ :=
        T.boundary_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · have hb : T.boundary ⟨idx.1 / 2 + 1, by omega⟩ ≤ T.boundary ⟨j.1 / 2, by omega⟩ :=
        T.boundary_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
  have hmod : j.1 % 2 = idx.1 % 2 := by
    have hb1 : T.boundary ⟨j.1 / 2, by omega⟩ = T.boundary ⟨idx.1 / 2, by omega⟩ := by
      congr 1; exact Fin.ext hdiv
    have hb2 : T.boundary ⟨j.1 / 2 + 1, by omega⟩ = T.boundary ⟨idx.1 / 2 + 1, by omega⟩ := by
      congr 1; exact Fin.ext (by dsimp; omega)
    by_cases hmi : idx.1 % 2 = 0 <;> by_cases hmj : j.1 % 2 = 0
    · omega
    · simp only [hmi, ↓reduceIte] at hidiag
      simp only [hmj, ↓reduceIte] at hjdiag
      rw [hb1, hb2] at hjdiag
      linarith
    · simp only [hmi, ↓reduceIte] at hidiag
      simp only [hmj, ↓reduceIte] at hjdiag
      rw [hb1, hb2] at hjdiag
      linarith
    · omega
  exact Fin.ext (by omega)

/-- Strict interior membership is unique across faces of `StripTriangulation n`. -/
theorem StripTriangulation.inStrictFace_unique {n : ℕ} (T : StripTriangulation n)
    {i j : Fin (2 * (n + 1))} {p : EuclideanSpace ℝ (Fin 2)}
    (hi : T.InStrictFace i p) (hj : T.InStrictFace j p) : i = j :=
  (T.eq_of_inStrictFace_of_mem_triangle hj (T.inStrictFace_subset_triangle i hi))

end Papers.arxiv_2302_11821
