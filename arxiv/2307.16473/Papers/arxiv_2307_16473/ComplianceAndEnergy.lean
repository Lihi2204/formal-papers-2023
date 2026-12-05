module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Ohsaki, Saku Aoyagi, Kazuki Hayashi,
   "Multiobjective optimization approach to shape and topology optimization of plane trusses
   with various aspect ratios", arXiv:2307.16473, https://arxiv.org/abs/2307.16473v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16473.ForceDensity
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Member Geometry, Structural Volume, Compliance, and Strain Energy

Member coordinate differences, Euclidean lengths, fully stressed cross-sectional areas, total
structural volume, volume-constraint stress adjustment, compliance and directional strain-energy
decomposition, Clapeyron's work–energy identity `2 * U = F`, and anisotropic coordinate scaling of
member lengths and compliance for plane trusses.

## Main declarations

- `Papers.arxiv_2307_16473.memberDx`, `Papers.arxiv_2307_16473.memberDy`,
  `Papers.arxiv_2307_16473.memberLengthSq`, `Papers.arxiv_2307_16473.memberLength`: member
  coordinate differences, squared lengths, and Euclidean lengths.
- `Papers.arxiv_2307_16473.memberArea`, `Papers.arxiv_2307_16473.totalVolume`,
  `Papers.arxiv_2307_16473.scaledMemberArea`, `Papers.arxiv_2307_16473.adjustedRefStress`,
  `Papers.arxiv_2307_16473.totalVolume_scaledMemberArea_eq`,
  `Papers.arxiv_2307_16473.complianceObj_adjustedRefStress_eq`,
  `Papers.arxiv_2307_16473.complianceObj_le_iff_adjustedCompliance_le`: fully stressed member
  areas, total structural volume, uniform area scaling / stress adjustment to target volume `V₀`,
  and equivalence between fixed-stress and volume-normalized compliance minimization.
- `Papers.arxiv_2307_16473.complianceObj`, `Papers.arxiv_2307_16473.complianceObjX`,
  `Papers.arxiv_2307_16473.complianceObjY`, `Papers.arxiv_2307_16473.memberStrainEnergy`,
  `Papers.arxiv_2307_16473.totalStrainEnergy`,
  `Papers.arxiv_2307_16473.two_mul_totalStrainEnergy_eq_complianceObj`,
  `Papers.arxiv_2307_16473.weightedSum_complianceObj_eq_scaled`: compliance objective,
  directional strain-energy decomposition `F = F_x + F_y`, volume proportionality, `2 * U = F`,
  and weighted-sum identity under `(Real.sqrt μx, Real.sqrt μy)` coordinate scaling.

## Source correspondence

Formalizes Section 2 (labels `obj` and volume-constraint stress adjustment), Section 3 (labels
`length`, directional decomposition of `obj`, and weighted-sum scaling), and the volume-scaling
step in Section 4 of `FDM.tex` (`arXiv:2307.16473`).

## Formalization Notes

None in this module (see `Papers.arxiv_2307_16473.DirectionalScaling` for the smoothed objective
and coordinate-scaling factor discrepancies).
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

/-! ### 1. Member Geometry and Coordinate Scaling -/

section MemberGeometry

variable {V_free V_fix E : Type*}

/-- Horizontal coordinate difference `x (T.endNode e) - x (T.startNode e)` of member `e`. -/
def memberDx (T : TrussTopology V_free V_fix E) (x : V_free ⊕ V_fix → ℝ) (e : E) : ℝ :=
  x (T.endNode e) - x (T.startNode e)

/-- Definitional equation for `memberDx`. -/
theorem memberDx_def (T : TrussTopology V_free V_fix E) (x : V_free ⊕ V_fix → ℝ) (e : E) :
    memberDx T x e = x (T.endNode e) - x (T.startNode e) := rfl

/-- Evaluation of `memberDx` as end-minus-start `x`-coordinate difference. -/
@[simp, grind =]
theorem memberDx_apply (T : TrussTopology V_free V_fix E) (x : V_free ⊕ V_fix → ℝ) (e : E) :
    memberDx T x e = x (T.endNode e) - x (T.startNode e) := rfl

/-- Vertical coordinate difference `y (T.endNode e) - y (T.startNode e)` of member `e`. -/
def memberDy (T : TrussTopology V_free V_fix E) (y : V_free ⊕ V_fix → ℝ) (e : E) : ℝ :=
  y (T.endNode e) - y (T.startNode e)

/-- Definitional equation for `memberDy`. -/
theorem memberDy_def (T : TrussTopology V_free V_fix E) (y : V_free ⊕ V_fix → ℝ) (e : E) :
    memberDy T y e = y (T.endNode e) - y (T.startNode e) := rfl

/-- Evaluation of `memberDy` as end-minus-start `y`-coordinate difference. -/
@[simp, grind =]
theorem memberDy_apply (T : TrussTopology V_free V_fix E) (y : V_free ⊕ V_fix → ℝ) (e : E) :
    memberDy T y e = y (T.endNode e) - y (T.startNode e) := rfl

/-- Squared Euclidean length `(memberDx T x e) ^ 2 + (memberDy T y e) ^ 2` of member `e`. -/
def memberLengthSq (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) : ℝ :=
  (memberDx T x e) ^ 2 + (memberDy T y e) ^ 2

/-- Definitional equation for `memberLengthSq`. -/
theorem memberLengthSq_def (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) :
    memberLengthSq T x y e = (memberDx T x e) ^ 2 + (memberDy T y e) ^ 2 := rfl

/-- Evaluation of `memberLengthSq` as the sum of squared directional coordinate differences. -/
@[simp, grind =]
theorem memberLengthSq_apply (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) :
    memberLengthSq T x y e = (memberDx T x e) ^ 2 + (memberDy T y e) ^ 2 := rfl

/-- Euclidean length `Real.sqrt (memberLengthSq T x y e)` of member `e`. -/
noncomputable def memberLength (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) : ℝ :=
  Real.sqrt (memberLengthSq T x y e)

/-- Definitional equation for `memberLength`. -/
theorem memberLength_def (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) :
    memberLength T x y e = Real.sqrt (memberLengthSq T x y e) := rfl

/-- Evaluation of `memberLength` as `Real.sqrt (memberLengthSq T x y e)`. -/
@[simp, grind =]
theorem memberLength_apply (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) :
    memberLength T x y e = Real.sqrt (memberLengthSq T x y e) := rfl

/-- Every member's squared length is nonnegative. -/
theorem memberLengthSq_nonneg (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) :
    0 ≤ memberLengthSq T x y e := by
  rw [memberLengthSq_apply]
  positivity

/-- Every member's Euclidean length is nonnegative. -/
theorem memberLength_nonneg (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) :
    0 ≤ memberLength T x y e := by
  rw [memberLength_apply]
  exact Real.sqrt_nonneg _

/-- Squaring `memberLength T x y e` recovers `memberLengthSq T x y e`. -/
theorem memberLength_sq (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (e : E) :
    memberLength T x y e ^ 2 = memberLengthSq T x y e := by
  rw [memberLength_apply, Real.sq_sqrt (memberLengthSq_nonneg T x y e)]

/-- A member whose endpoints have distinct planar coordinates has strictly positive length. -/
theorem memberLength_pos_of_ne {T : TrussTopology V_free V_fix E}
    {x y : V_free ⊕ V_fix → ℝ} {e : E}
    (h : (x (T.startNode e), y (T.startNode e)) ≠ (x (T.endNode e), y (T.endNode e))) :
    0 < memberLength T x y e := by
  rw [memberLength_apply, Real.sqrt_pos, memberLengthSq_apply]
  by_contra hle
  push Not at hle
  have hdx : memberDx T x e = 0 := by
    nlinarith [sq_nonneg (memberDx T x e), sq_nonneg (memberDy T y e)]
  have hdy : memberDy T y e = 0 := by
    nlinarith [sq_nonneg (memberDx T x e), sq_nonneg (memberDy T y e)]
  rw [memberDx_apply, sub_eq_zero] at hdx
  rw [memberDy_apply, sub_eq_zero] at hdy
  exact h (Prod.ext hdx.symm hdy.symm)

/-- Scaling `x`-coordinates by `α` scales `memberDx` by `α`. -/
theorem memberDx_scale (T : TrussTopology V_free V_fix E) (x : V_free ⊕ V_fix → ℝ)
    (α : ℝ) (e : E) :
    memberDx T (fun v ↦ α * x v) e = α * memberDx T x e := by
  simp only [memberDx_apply]
  ring

/-- Scaling `y`-coordinates by `β` scales `memberDy` by `β`. -/
theorem memberDy_scale (T : TrussTopology V_free V_fix E) (y : V_free ⊕ V_fix → ℝ)
    (β : ℝ) (e : E) :
    memberDy T (fun v ↦ β * y v) e = β * memberDy T y e := by
  simp only [memberDy_apply]
  ring

/-- Anisotropic coordinate scaling `(x, y) ↦ (α * x, β * y)` scales the directional terms of
`memberLengthSq` by `α ^ 2` and `β ^ 2`. -/
theorem memberLengthSq_scale (T : TrussTopology V_free V_fix E) (x y : V_free ⊕ V_fix → ℝ)
    (α β : ℝ) (e : E) :
    memberLengthSq T (fun v ↦ α * x v) (fun v ↦ β * y v) e =
      α ^ 2 * (memberDx T x e) ^ 2 + β ^ 2 * (memberDy T y e) ^ 2 := by
  simp only [memberLengthSq_apply, memberDx_scale, memberDy_scale]
  ring

end MemberGeometry

/-! ### 2. Fully Stressed Cross-Sectional Areas and Structural Volume -/

section AreaAndVolume

variable {V_free V_fix E : Type*}

/-- Fully stressed cross-sectional area `memberLength T x y e * |q e| / T.refStress` of member
`e`. -/
noncomputable def memberArea (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (e : E) : ℝ :=
  memberLength T x y e * |q e| / T.refStress

/-- Definitional equation for `memberArea`. -/
theorem memberArea_def (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (e : E) :
    memberArea T x y q e = memberLength T x y e * |q e| / T.refStress := rfl

/-- Evaluation of `memberArea` in terms of member length, force density, and reference stress. -/
@[simp, grind =]
theorem memberArea_apply (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (e : E) :
    memberArea T x y q e = memberLength T x y e * |q e| / T.refStress := rfl

/-- Total structural volume `∑ e, memberArea T x y q e * memberLength T x y e` of the truss. -/
noncomputable def totalVolume [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) : ℝ :=
  ∑ e : E, memberArea T x y q e * memberLength T x y e

/-- Definitional equation for `totalVolume`. -/
theorem totalVolume_def [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    totalVolume T x y q = ∑ e : E, memberArea T x y q e * memberLength T x y e := rfl

/-- Evaluation of `totalVolume` as the sum of member volumes `A e * L e`. -/
@[simp, grind =]
theorem totalVolume_apply [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    totalVolume T x y q = ∑ e : E, memberArea T x y q e * memberLength T x y e := rfl

/-- When the reference stress `T.refStress` is nonnegative, every member cross-sectional area is
nonnegative. -/
theorem memberArea_nonneg {T : TrussTopology V_free V_fix E}
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (e : E) (hσ : 0 ≤ T.refStress) :
    0 ≤ memberArea T x y q e := by
  rw [memberArea_apply]
  exact div_nonneg (mul_nonneg (memberLength_nonneg T x y e) (abs_nonneg (q e))) hσ

/-- When the reference stress `T.refStress` is nonnegative, the total structural volume is
nonnegative. -/
theorem totalVolume_nonneg [Fintype E] {T : TrussTopology V_free V_fix E}
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (hσ : 0 ≤ T.refStress) :
    0 ≤ totalVolume T x y q := by
  rw [totalVolume_apply]
  exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg (memberArea_nonneg x y q e hσ) (memberLength_nonneg T x y e)

/-- Expressing `totalVolume T x y q` in terms of squared member lengths `memberLengthSq T x y e`
when `T.refStress ≠ 0`. -/
theorem totalVolume_eq_sum_lengthSq [Fintype E] {T : TrussTopology V_free V_fix E}
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (hσ : T.refStress ≠ 0) :
    totalVolume T x y q = ∑ e : E, memberLengthSq T x y e * |q e| / T.refStress := by
  rw [totalVolume_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [memberArea_apply, ← memberLength_sq]
  field_simp [hσ]

/-- Uniformly scaled cross-sectional areas `(V₀ / totalVolume T x y q) * memberArea T x y q e`
achieving a target structural volume `V₀`. -/
noncomputable def scaledMemberArea [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (V₀ : ℝ) (e : E) : ℝ :=
  (V₀ / totalVolume T x y q) * memberArea T x y q e

/-- Definitional equation for `scaledMemberArea`. -/
theorem scaledMemberArea_def [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (V₀ : ℝ) (e : E) :
    scaledMemberArea T x y q V₀ e = (V₀ / totalVolume T x y q) * memberArea T x y q e := rfl

/-- Evaluation of `scaledMemberArea`. -/
@[simp, grind =]
theorem scaledMemberArea_apply [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (V₀ : ℝ) (e : E) :
    scaledMemberArea T x y q V₀ e = (V₀ / totalVolume T x y q) * memberArea T x y q e := rfl

/-- Adjusted reference stress `(∑ e, memberLengthSq T x y e * |q e|) / V₀` satisfying the total
structural volume constraint `totalVolume = V₀` with equality. -/
noncomputable def adjustedRefStress [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (V₀ : ℝ) : ℝ :=
  (∑ e : E, memberLengthSq T x y e * |q e|) / V₀

/-- Definitional equation for `adjustedRefStress`. -/
theorem adjustedRefStress_def [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (V₀ : ℝ) :
    adjustedRefStress T x y q V₀ = (∑ e : E, memberLengthSq T x y e * |q e|) / V₀ := rfl

/-- Evaluation of `adjustedRefStress`. -/
@[simp, grind =]
theorem adjustedRefStress_apply [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (V₀ : ℝ) :
    adjustedRefStress T x y q V₀ = (∑ e : E, memberLengthSq T x y e * |q e|) / V₀ := rfl

private lemma memberLengthSq_with_refStress {V_free V_fix E : Type*}
    (T : TrussTopology V_free V_fix E) (σ : ℝ) (x y : V_free ⊕ V_fix → ℝ) (e : E) :
    memberLengthSq { T with refStress := σ } x y e = memberLengthSq T x y e := rfl

/-- Uniformly scaling cross-sectional areas to target volume `V₀` coincides with evaluating
`memberArea` at the adjusted reference stress `adjustedRefStress T x y q V₀`. -/
theorem scaledMemberArea_eq_memberArea_adjusted [Fintype E]
    {T : TrussTopology V_free V_fix E} (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) {V₀ : ℝ}
    (hσ : 0 < T.refStress) (hV₀ : V₀ ≠ 0)
    (hS : ∑ e : E, memberLengthSq T x y e * |q e| ≠ 0) (e : E) :
    scaledMemberArea T x y q V₀ e =
      memberArea { T with refStress := adjustedRefStress T x y q V₀ } x y q e := by
  have hvol : totalVolume T x y q = (∑ e' : E, memberLengthSq T x y e' * |q e'|) / T.refStress := by
    rw [totalVolume_eq_sum_lengthSq x y q hσ.ne']
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hlen :
      memberLength { T with refStress := adjustedRefStress T x y q V₀ } x y e =
        memberLength T x y e := rfl
  rw [scaledMemberArea_apply, hvol, memberArea_apply, memberArea_apply, hlen,
    TrussTopology.refStress_mk, adjustedRefStress_apply]
  have hσne : T.refStress ≠ 0 := hσ.ne'
  field_simp [hσne, hV₀, hS]

/-- Uniformly scaling cross-sectional areas by `V₀ / totalVolume T x y q` produces exact total
structural volume `V₀`. -/
theorem totalVolume_scaledMemberArea_eq [Fintype E]
    {T : TrussTopology V_free V_fix E} (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (V₀ : ℝ)
    (hV : totalVolume T x y q ≠ 0) :
    ∑ e : E, scaledMemberArea T x y q V₀ e * memberLength T x y e = V₀ := by
  have hsum :
      (∑ e : E, scaledMemberArea T x y q V₀ e * memberLength T x y e) =
        (V₀ / totalVolume T x y q) * (∑ e : E, memberArea T x y q e * memberLength T x y e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [scaledMemberArea_apply]
    ring
  rw [hsum, ← totalVolume_apply, div_mul_cancel₀ _ hV]

end AreaAndVolume

/-! ### 3. Compliance Objective, Directional Decomposition, and Strain Energy -/

section ComplianceAndEnergy

variable {V_free V_fix E : Type*}

/-- Compliance objective `∑ e, T.refStress * memberLengthSq T x y e * |q e| / T.youngModulus`. -/
noncomputable def complianceObj [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) : ℝ :=
  ∑ e : E, T.refStress * memberLengthSq T x y e * |q e| / T.youngModulus

/-- Definitional equation for `complianceObj`. -/
theorem complianceObj_def [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    complianceObj T x y q =
      ∑ e : E, T.refStress * memberLengthSq T x y e * |q e| / T.youngModulus := rfl

/-- Evaluation of `complianceObj` as a sum over truss members. -/
@[simp, grind =]
theorem complianceObj_apply [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    complianceObj T x y q =
      ∑ e : E, T.refStress * memberLengthSq T x y e * |q e| / T.youngModulus := rfl

/-- Horizontal (`x`-directional) compliance component
`∑ e, T.refStress / T.youngModulus * (memberDx T x e) ^ 2 * |q e|`. -/
noncomputable def complianceObjX [Fintype E] (T : TrussTopology V_free V_fix E)
    (x : V_free ⊕ V_fix → ℝ) (q : E → ℝ) : ℝ :=
  ∑ e : E, T.refStress / T.youngModulus * (memberDx T x e) ^ 2 * |q e|

/-- Definitional equation for `complianceObjX`. -/
theorem complianceObjX_def [Fintype E] (T : TrussTopology V_free V_fix E)
    (x : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    complianceObjX T x q =
      ∑ e : E, T.refStress / T.youngModulus * (memberDx T x e) ^ 2 * |q e| := rfl

/-- Evaluation of `complianceObjX` as a sum over truss members. -/
@[simp, grind =]
theorem complianceObjX_apply [Fintype E] (T : TrussTopology V_free V_fix E)
    (x : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    complianceObjX T x q =
      ∑ e : E, T.refStress / T.youngModulus * (memberDx T x e) ^ 2 * |q e| := rfl

/-- Vertical (`y`-directional) compliance component
`∑ e, T.refStress / T.youngModulus * (memberDy T y e) ^ 2 * |q e|`. -/
noncomputable def complianceObjY [Fintype E] (T : TrussTopology V_free V_fix E)
    (y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) : ℝ :=
  ∑ e : E, T.refStress / T.youngModulus * (memberDy T y e) ^ 2 * |q e|

/-- Definitional equation for `complianceObjY`. -/
theorem complianceObjY_def [Fintype E] (T : TrussTopology V_free V_fix E)
    (y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    complianceObjY T y q =
      ∑ e : E, T.refStress / T.youngModulus * (memberDy T y e) ^ 2 * |q e| := rfl

/-- Evaluation of `complianceObjY` as a sum over truss members. -/
@[simp, grind =]
theorem complianceObjY_apply [Fintype E] (T : TrussTopology V_free V_fix E)
    (y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    complianceObjY T y q =
      ∑ e : E, T.refStress / T.youngModulus * (memberDy T y e) ^ 2 * |q e| := rfl

/-- Nonnegativity of `complianceObj` when Young's modulus and reference stress are nonnegative. -/
theorem complianceObj_nonneg [Fintype E] {T : TrussTopology V_free V_fix E}
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ)
    (hE : 0 ≤ T.youngModulus) (hσ : 0 ≤ T.refStress) :
    0 ≤ complianceObj T x y q := by
  rw [complianceObj_apply]
  exact Finset.sum_nonneg fun e _ ↦
    div_nonneg (mul_nonneg (mul_nonneg hσ (memberLengthSq_nonneg T x y e)) (abs_nonneg (q e))) hE

/-- Nonnegativity of `complianceObjX` when Young's modulus and reference stress are nonnegative. -/
theorem complianceObjX_nonneg [Fintype E] {T : TrussTopology V_free V_fix E}
    (x : V_free ⊕ V_fix → ℝ) (q : E → ℝ)
    (hE : 0 ≤ T.youngModulus) (hσ : 0 ≤ T.refStress) :
    0 ≤ complianceObjX T x q := by
  rw [complianceObjX_apply]
  exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg (mul_nonneg (div_nonneg hσ hE) (sq_nonneg _)) (abs_nonneg (q e))

/-- Nonnegativity of `complianceObjY` when Young's modulus and reference stress are nonnegative. -/
theorem complianceObjY_nonneg [Fintype E] {T : TrussTopology V_free V_fix E}
    (y : V_free ⊕ V_fix → ℝ) (q : E → ℝ)
    (hE : 0 ≤ T.youngModulus) (hσ : 0 ≤ T.refStress) :
    0 ≤ complianceObjY T y q := by
  rw [complianceObjY_apply]
  exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg (mul_nonneg (div_nonneg hσ hE) (sq_nonneg _)) (abs_nonneg (q e))

/-- Exact directional decomposition of compliance: `complianceObj T x y q` equals the sum
`complianceObjX T x q + complianceObjY T y q`. -/
theorem complianceObj_eq_add [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) :
    complianceObj T x y q = complianceObjX T x q + complianceObjY T y q := by
  rw [complianceObj_apply, complianceObjX_apply, complianceObjY_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [memberLengthSq_apply]
  ring

/-- Proportionality between compliance and total structural volume under uniform stress:
`complianceObj T x y q = (T.refStress ^ 2 / T.youngModulus) * totalVolume T x y q`. -/
theorem complianceObj_eq_volume_mul [Fintype E] {T : TrussTopology V_free V_fix E}
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ)
    (hE : T.youngModulus ≠ 0) (hσ : T.refStress ≠ 0) :
    complianceObj T x y q = (T.refStress ^ 2 / T.youngModulus) * totalVolume T x y q := by
  rw [totalVolume_eq_sum_lengthSq x y q hσ, complianceObj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  field_simp [hE, hσ]

/-- Inverse proportionality expressing total structural volume in terms of compliance:
`totalVolume T x y q = (T.youngModulus / T.refStress ^ 2) * complianceObj T x y q`. -/
theorem totalVolume_eq_compliance_mul [Fintype E] {T : TrussTopology V_free V_fix E}
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ)
    (hE : T.youngModulus ≠ 0) (hσ : T.refStress ≠ 0) :
    totalVolume T x y q = (T.youngModulus / T.refStress ^ 2) * complianceObj T x y q := by
  rw [complianceObj_eq_volume_mul x y q hE hσ, ← mul_assoc]
  have hinv : (T.youngModulus / T.refStress ^ 2) * (T.refStress ^ 2 / T.youngModulus) = 1 := by
    field_simp [hE, hσ]
  rw [hinv, one_mul]

/-- Volume-normalized compliance at `adjustedRefStress T x y q V₀` equals
`(∑ e, memberLengthSq T x y e * |q e|) ^ 2 / (T.youngModulus * V₀)`. -/
theorem complianceObj_adjustedRefStress_eq [Fintype E]
    (T : TrussTopology V_free V_fix E) (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (V₀ : ℝ) :
    complianceObj { T with refStress := adjustedRefStress T x y q V₀ } x y q =
      (∑ e : E, memberLengthSq T x y e * |q e|) ^ 2 / (T.youngModulus * V₀) := by
  rw [complianceObj_apply, TrussTopology.refStress_mk, TrussTopology.youngModulus_mk,
    adjustedRefStress_apply]
  simp only [memberLengthSq_with_refStress]
  have hsum :
      (∑ e : E,
        ((∑ e' : E, memberLengthSq T x y e' * |q e'|) / V₀) *
          memberLengthSq T x y e * |q e| / T.youngModulus) =
        ((∑ e' : E, memberLengthSq T x y e' * |q e'|) / (T.youngModulus * V₀)) *
          (∑ e : E, memberLengthSq T x y e * |q e|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Order equivalence between minimizing `complianceObj T` at any fixed positive tentative stress
`T.refStress > 0` and minimizing the volume-normalized compliance at `adjustedRefStress · V₀`. -/
theorem complianceObj_le_iff_adjustedCompliance_le [Fintype E]
    {T : TrussTopology V_free V_fix E}
    (x₁ y₁ : V_free ⊕ V_fix → ℝ) (q₁ : E → ℝ)
    (x₂ y₂ : V_free ⊕ V_fix → ℝ) (q₂ : E → ℝ) {V₀ : ℝ}
    (hE : 0 < T.youngModulus) (hσ : 0 < T.refStress) (hV₀ : 0 < V₀) :
    complianceObj T x₁ y₁ q₁ ≤ complianceObj T x₂ y₂ q₂ ↔
      complianceObj { T with refStress := adjustedRefStress T x₁ y₁ q₁ V₀ } x₁ y₁ q₁ ≤
        complianceObj { T with refStress := adjustedRefStress T x₂ y₂ q₂ V₀ } x₂ y₂ q₂ := by
  set S₁ : ℝ := ∑ e : E, memberLengthSq T x₁ y₁ e * |q₁ e|
  set S₂ : ℝ := ∑ e : E, memberLengthSq T x₂ y₂ e * |q₂ e|
  have hS₁ : 0 ≤ S₁ :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (memberLengthSq_nonneg T x₁ y₁ e) (abs_nonneg (q₁ e))
  have hS₂ : 0 ≤ S₂ :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (memberLengthSq_nonneg T x₂ y₂ e) (abs_nonneg (q₂ e))
  have h1 : complianceObj T x₁ y₁ q₁ = (T.refStress / T.youngModulus) * S₁ := by
    rw [complianceObj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  have h2 : complianceObj T x₂ y₂ q₂ = (T.refStress / T.youngModulus) * S₂ := by
    rw [complianceObj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [h1, h2, complianceObj_adjustedRefStress_eq T x₁ y₁ q₁ V₀,
    complianceObj_adjustedRefStress_eq T x₂ y₂ q₂ V₀]
  have hc : 0 < T.refStress / T.youngModulus := div_pos hσ hE
  have hd : 0 < T.youngModulus * V₀ := mul_pos hE hV₀
  rw [mul_le_mul_iff_right₀ hc, div_le_div_iff_of_pos_right hd, sq_le_sq,
    abs_of_nonneg hS₁, abs_of_nonneg hS₂]

/-- Elastic axial strain energy `N ^ 2 * L / (2 * E_mod * A)` of a single truss member. -/
noncomputable def memberStrainEnergy (E_mod A L N : ℝ) : ℝ :=
  N ^ 2 * L / (2 * E_mod * A)

/-- Definitional equation for `memberStrainEnergy`. -/
theorem memberStrainEnergy_def (E_mod A L N : ℝ) :
    memberStrainEnergy E_mod A L N = N ^ 2 * L / (2 * E_mod * A) := rfl

/-- Evaluation of `memberStrainEnergy` as `N ^ 2 * L / (2 * E_mod * A)`. -/
@[simp, grind =]
theorem memberStrainEnergy_apply (E_mod A L N : ℝ) :
    memberStrainEnergy E_mod A L N = N ^ 2 * L / (2 * E_mod * A) := rfl

/-- Total elastic strain energy `∑ e, memberStrainEnergy T.youngModulus (A e) L_e (N e)` of a
truss with cross-sectional areas `A` and axial forces `N`. -/
noncomputable def totalStrainEnergy [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (A N : E → ℝ) : ℝ :=
  ∑ e : E, memberStrainEnergy T.youngModulus (A e) (memberLength T x y e) (N e)

/-- Definitional equation for `totalStrainEnergy`. -/
theorem totalStrainEnergy_def [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (A N : E → ℝ) :
    totalStrainEnergy T x y A N =
      ∑ e : E, memberStrainEnergy T.youngModulus (A e) (memberLength T x y e) (N e) := rfl

/-- Evaluation of `totalStrainEnergy` as the sum of member elastic strain energies. -/
@[simp, grind =]
theorem totalStrainEnergy_apply [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (A N : E → ℝ) :
    totalStrainEnergy T x y A N =
      ∑ e : E, memberStrainEnergy T.youngModulus (A e) (memberLength T x y e) (N e) := rfl

/-- Clapeyron work–energy identity for a fully stressed truss: twice the total elastic strain
energy equals the compliance objective `complianceObj T x y q`. -/
theorem two_mul_totalStrainEnergy_eq_complianceObj [Fintype E]
    {T : TrussTopology V_free V_fix E} {x y : V_free ⊕ V_fix → ℝ} {q A N : E → ℝ}
    (hT : T.IsPhysical) (hL : ∀ e, 0 < memberLength T x y e) (hq : ∀ e, q e ≠ 0)
    (hN : ∀ e, N e = q e * memberLength T x y e)
    (hA : ∀ e, A e = memberArea T x y q e) :
    2 * totalStrainEnergy T x y A N = complianceObj T x y q := by
  rw [TrussTopology.isPhysical_iff] at hT
  rw [totalStrainEnergy_apply, complianceObj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [memberStrainEnergy_apply, hN e, hA e, memberArea_apply]
  have hLe : memberLength T x y e ≠ 0 := (hL e).ne'
  have hqe : |q e| ≠ 0 := abs_ne_zero.mpr (hq e)
  have hE : T.youngModulus ≠ 0 := hT.1.ne'
  have hσ : T.refStress ≠ 0 := hT.2.ne'
  rw [← memberLength_sq T x y e]
  calc
    2 * ((q e * memberLength T x y e) ^ 2 * memberLength T x y e /
        (2 * T.youngModulus * (memberLength T x y e * |q e| / T.refStress)))
        = 2 * ((|q e| ^ 2 * memberLength T x y e ^ 2) * memberLength T x y e /
            (2 * T.youngModulus * (memberLength T x y e * |q e| / T.refStress))) := by
          rw [mul_pow, sq_abs]
    _ = T.refStress * memberLength T x y e ^ 2 * |q e| / T.youngModulus := by
          field_simp [hLe, hqe, hE, hσ]

/-- For nonnegative weights `μx, μy ≥ 0`, the weighted sum `μx * complianceObjX T x q +
μy * complianceObjY T y q` equals the total compliance after scaling nodal coordinates by
`(Real.sqrt μx, Real.sqrt μy)`. -/
theorem weightedSum_complianceObj_eq_scaled [Fintype E] (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) {μx μy : ℝ} (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) :
    μx * complianceObjX T x q + μy * complianceObjY T y q =
      complianceObj T (fun v ↦ Real.sqrt μx * x v) (fun v ↦ Real.sqrt μy * y v) q := by
  rw [complianceObjX_apply, complianceObjY_apply, complianceObj_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [memberLengthSq_scale, Real.sq_sqrt hμx, Real.sq_sqrt hμy]
  ring

end ComplianceAndEnergy

end Papers.arxiv_2307_16473
