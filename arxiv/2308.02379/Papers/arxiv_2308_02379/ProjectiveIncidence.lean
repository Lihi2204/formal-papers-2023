module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meirav Amram, Michael Dettweiler, Stefan
   Reiter, "Monodromy of the Radon transform", arXiv:2308.02379,
   https://arxiv.org/abs/2308.02379. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Projective Incidence Geometry and `ℙ¹`-Bundle Trivialization

This module formalizes the projective plane incidence geometry, pencil trivialization, and
four-line arrangement geometry of Amram--Dettweiler--Reiter (`arXiv:2308.02379`, Sections 1, 2,
and 5) over an arbitrary field `k`, using Mathlib's `Projectivization k (Fin 3 → k)` (`ℙ²(k)`
and dual `ℙ̃²(k)`) and `Projectivization k (Fin 2 → k)` (`ℙ¹(k)`):

1. **Projective duality and incidence variety (Section 1)**: defines homogeneous point
   constructors `projPt` and `proj1Pt`, the dual line `dualLine pDual = {x | x · pDual = 0}`
   together with representative independence `mem_dualLine_mk_iff`, the dual pencil
   `dualPencilLine x`, the incidence variety `IncidenceVariety k ⊂ ℙ²(k) × ℙ̃²(k)` with canonical
   projections `incidenceProj₁` (`p_1`) and `incidenceProj₂` (`p_2`), and the duality involution
   `incidenceSymmEquiv`.
2. **Pencil `L_{p_0}` and `ℙ¹`-bundle trivialization (Section 2, Equation (2))**: defines the
   standard basepoints `basePointP0` (`p_0 = [1:0:0]`), `basePointP0Dual` (`p̃_0 = [0:1:0]`),
   `exceptionalPointYs` (`ỹ_s = [0:0:1]`), and `infinityPointP1` (`∞ = [1:0]`), the pencil
   subvariety `pencilSubvariety k` (`L_{p_0}`) and its open locus `pencilOpen k`
   (`L_{p_0} \ p_2⁻¹(ỹ_s)`), and the explicit `ℙ¹`-bundle isomorphism
   `pencilAffineIso : pencilOpen k ≃ Projectivization k (Fin 2 → k) × k` sending
   `([x_0:x_1:x_2], [0:1:t]) ↦ ([x_0:x_2], t)` with inverse
   `([x_0:x_2], t) ↦ ([x_0:-x_2*t:x_2], [0:1:t])`, commuting with the bundle projections to `k`
   and mapping the `p_0`-section `t ↦ ([1:0:0], [0:1:t])` to `(infinityPointP1 k, t)`.
3. **Four-line arrangement and six singularities (Section 5, Example 5.1)**: defines the four
   dual line points `ellipticArrangementDualPts k` (`x̃_1, ..., x̃_4`) and six intersection
   singularities `ellipticArrangementSingPts k` (`x_1, ..., x_6`), proving pairwise distinctness
   and the exact two-line incidence characterization for each singular point.

## Main declarations

* `Papers.arxiv_2308_02379.projPt`, `Papers.arxiv_2308_02379.proj1Pt`: homogeneous coordinate
  constructors for `ℙ²(k)` and `ℙ¹(k)`.
* `Papers.arxiv_2308_02379.dualLine`, `Papers.arxiv_2308_02379.mem_dualLine_mk_iff`,
  `Papers.arxiv_2308_02379.dualPencilLine`, `Papers.arxiv_2308_02379.mem_dualPencilLine_iff`:
  projective line-point duality and homogeneous representative invariance.
* `Papers.arxiv_2308_02379.IncidenceVariety`, `Papers.arxiv_2308_02379.incidenceProj₁`,
  `Papers.arxiv_2308_02379.incidenceProj₂`, `Papers.arxiv_2308_02379.incidenceSymmEquiv`:
  point-line incidence variety `H ⊂ ℙ²(k) × ℙ̃²(k)`, projections `p_1, p_2`, and symmetry.
* `Papers.arxiv_2308_02379.basePointP0`, `Papers.arxiv_2308_02379.basePointP0Dual`,
  `Papers.arxiv_2308_02379.exceptionalPointYs`, `Papers.arxiv_2308_02379.infinityPointP1`:
  standard basepoints `p_0 = [1:0:0]`, `p̃_0 = [0:1:0]`, `ỹ_s = [0:0:1]`, `∞ = [1:0]`.
* `Papers.arxiv_2308_02379.pencilSubvariety`, `Papers.arxiv_2308_02379.pencilOpen`,
  `Papers.arxiv_2308_02379.pencilOpenProj`, `Papers.arxiv_2308_02379.pencilAffineIso`,
  `Papers.arxiv_2308_02379.pencilAffineIso_basepointSection`: pencil `L_{p_0}`, open locus
  `L_{p_0} \ p_2⁻¹(ỹ_s)`, `ℙ¹`-bundle isomorphism `Λ`, and `p_0`-section at infinity.
* `Papers.arxiv_2308_02379.ellipticArrangementDualPts`,
  `Papers.arxiv_2308_02379.ellipticArrangementSingPts`,
  `Papers.arxiv_2308_02379.ellipticArrangementSingPts_injective`,
  `Papers.arxiv_2308_02379.ellipticArrangementSingPts_mem_dualLine`: four-line arrangement and
  six intersection singularities of Section 5.

## Source correspondence

- `main.tex` (`arXiv:2308.02379v1`):
  - Section 1: `projPt`, `proj1Pt`, `dualLine`, `mem_dualLine_mk_iff`,
    `dualPencilLine`, `mem_dualPencilLine_iff`, `IncidenceVariety`, `incidenceProj₁`,
    `incidenceProj₂`, `incidenceSymmEquiv`.
  - Section 2 (`\label{secfd}`, Equation (2) `\label{eqLambda}`): `basePointP0`,
    `basePointP0Dual`, `exceptionalPointYs`, `infinityPointP1`, `pencilSubvariety`, `pencilOpen`,
    `pencilDualChart`, `pencilOpenProj`, `pencilAffineIso`, `pencilAffineIso_basepointSection`.
  - Section 5 (Example 5.1): `ellipticArrangementDualPts`, `ellipticArrangementSingPts`,
    `ellipticArrangementDualPts_injective`, `ellipticArrangementSingPts_injective`,
    `ellipticArrangementSingPts_mem_dualLine`.

## Formalization Notes

- In Section 2 (Equation (2)), the formula for `Λ` is printed as
  `([x_0:x_1:x_2], [0:1:\tilde{x}_2]) ↦ ([x_0:x_1], \tilde{x}_2)`. Since the incidence condition on
  `[0:1:\tilde{x}_2]` is `x_1 + x_2 \tilde{x}_2 = 0`, at `\tilde{x}_2 = 0` the fiber is `{x_1 = 0}`,
  where `[x_0:x_1]` has a basepoint at `[0:0:1]`; the regular `ℙ¹`-bundle isomorphism is
  `([x_0:x_1:x_2], [0:1:\tilde{x}_2]) ↦ ([x_0:x_2], \tilde{x}_2)` with inverse
  `([x_0:x_2], t) ↦ ([x_0:-x_2 t:x_2], [0:1:t])`.
- In Section 5 (Example 5.1), the text states `char(k) ≠ 2` for the generic four-line
  arrangement `x̃_1, ..., x̃_4` and its six singular points `x_1, ..., x_6`. Over a field of
  characteristic `3` (such as `𝔽_3`), `x_1 = x_4 = x_5 = [1:2:1]` and `x_2 = [0:0:1]`, so
  pairwise distinctness of `x_1, ..., x_6` and the exact two-line incidence characterization
  require `[NeZero (2 : k)] [NeZero (3 : k)]` (`char(k) ∉ {2, 3}`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02379

/-! ### 1. Projective Coordinates, Duality, and Incidence Variety -/

section ProjectiveDuality

variable {k : Type*} [Field k]

/-- Construct a point `[v_0 : v_1 : v_2]` in `ℙ²(k)` from a nonzero vector `v : Fin 3 → k`. -/
def projPt (v : Fin 3 → k) (hv : v ≠ 0) : Projectivization k (Fin 3 → k) :=
  Projectivization.mk k v hv

/-- Construct a point `[v_0 : v_1]` in `ℙ¹(k)` from a nonzero vector `v : Fin 2 → k`. -/
def proj1Pt (v : Fin 2 → k) (hv : v ≠ 0) : Projectivization k (Fin 2 → k) :=
  Projectivization.mk k v hv

/-- Two nonzero vectors in `k³` define the same point in `ℙ²(k)` if and only if one is a unit
scalar multiple of the other. -/
theorem projPt_eq_iff (v w : Fin 3 → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    projPt v hv = projPt w hw ↔ ∃ a : kˣ, a • w = v :=
  Projectivization.mk_eq_mk_iff k v w hv hw

/-- Two nonzero vectors in `k³` define the same point in `ℙ²(k)` if and only if one is a scalar
multiple of the other. -/
theorem projPt_eq_iff' (v w : Fin 3 → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    projPt v hv = projPt w hw ↔ ∃ a : k, a • w = v :=
  Projectivization.mk_eq_mk_iff' k v w hv hw

/-- Two nonzero vectors in `k²` define the same point in `ℙ¹(k)` if and only if one is a unit
scalar multiple of the other. -/
theorem proj1Pt_eq_iff (v w : Fin 2 → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    proj1Pt v hv = proj1Pt w hw ↔ ∃ a : kˣ, a • w = v :=
  Projectivization.mk_eq_mk_iff k v w hv hw

/-- Two nonzero vectors in `k²` define the same point in `ℙ¹(k)` if and only if one is a scalar
multiple of the other. -/
theorem proj1Pt_eq_iff' (v w : Fin 2 → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    proj1Pt v hv = proj1Pt w hw ↔ ∃ a : k, a • w = v :=
  Projectivization.mk_eq_mk_iff' k v w hv hw

/-- The projective line `L_{p̃} ⊆ ℙ²(k)` determined by a dual point `pDual ∈ ℙ̃²(k)`, consisting
of all `x ∈ ℙ²(k)` with `x_0 pDual_0 + x_1 pDual_1 + x_2 pDual_2 = 0`. -/
noncomputable def dualLine (pDual : Projectivization k (Fin 3 → k)) :
    Set (Projectivization k (Fin 3 → k)) :=
  {x | dotProduct x.rep pDual.rep = 0}

/-- Membership in `dualLine pDual` unfolds to vanishing of the dot product of chosen homogeneous
representatives. -/
theorem mem_dualLine_iff (x pDual : Projectivization k (Fin 3 → k)) :
    x ∈ dualLine pDual ↔ dotProduct x.rep pDual.rep = 0 :=
  Iff.rfl

/-- Membership of `projPt v hv` in `dualLine pDual` is independent of the representative `v`. -/
theorem mem_dualLine_mk_left_iff (v : Fin 3 → k) (hv : v ≠ 0)
    (pDual : Projectivization k (Fin 3 → k)) :
    projPt v hv ∈ dualLine pDual ↔ dotProduct v pDual.rep = 0 := by
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff k _ _ (Projectivization.rep_ne_zero _) hv).1
      (Projectivization.mk_rep _)
  rw [mem_dualLine_iff, projPt, ← ha, smul_dotProduct, Units.smul_def, smul_eq_mul, mul_eq_zero,
    or_iff_right a.ne_zero]

/-- Membership of `x` in `dualLine (projPt w hw)` is independent of the representative `w`. -/
theorem mem_dualLine_mk_right_iff (x : Projectivization k (Fin 3 → k))
    (w : Fin 3 → k) (hw : w ≠ 0) :
    x ∈ dualLine (projPt w hw) ↔ dotProduct x.rep w = 0 := by
  obtain ⟨b, hb⟩ :=
    (Projectivization.mk_eq_mk_iff k _ _ (Projectivization.rep_ne_zero _) hw).1
      (Projectivization.mk_rep _)
  rw [mem_dualLine_iff, projPt, ← hb, dotProduct_smul, Units.smul_def, smul_eq_mul, mul_eq_zero,
    or_iff_right b.ne_zero]

/-- Membership `projPt v hv ∈ dualLine (projPt w hw)` is independent of homogeneous
representatives and holds if and only if `dotProduct v w = 0`. -/
theorem mem_dualLine_mk_iff (v w : Fin 3 → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    projPt v hv ∈ dualLine (projPt w hw) ↔ dotProduct v w = 0 := by
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff k _ _ (Projectivization.rep_ne_zero _) hv).1
      (Projectivization.mk_rep _)
  obtain ⟨b, hb⟩ :=
    (Projectivization.mk_eq_mk_iff k _ _ (Projectivization.rep_ne_zero _) hw).1
      (Projectivization.mk_rep _)
  rw [mem_dualLine_iff, projPt, projPt, ← ha, ← hb, smul_dotProduct, dotProduct_smul,
    Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero,
    or_iff_right a.ne_zero, or_iff_right b.ne_zero]

/-- Point-line incidence in `ℙ²(k) × ℙ̃²(k)` is symmetric. -/
theorem dualLine_symm_iff (x pDual : Projectivization k (Fin 3 → k)) :
    x ∈ dualLine pDual ↔ pDual ∈ dualLine x := by
  simp only [mem_dualLine_iff, dotProduct_comm]

/-- The dual pencil line `L̃_x ⊆ ℙ̃²(k)` of lines in `ℙ²(k)` passing through `x ∈ ℙ²(k)`. -/
noncomputable def dualPencilLine (x : Projectivization k (Fin 3 → k)) :
    Set (Projectivization k (Fin 3 → k)) :=
  {pDual | x ∈ dualLine pDual}

/-- Duality between `dualPencilLine x` and `dualLine pDual`: `pDual ∈ L̃_x ↔ x ∈ L_{pDual}`. -/
@[simp]
theorem mem_dualPencilLine_iff (x pDual : Projectivization k (Fin 3 → k)) :
    pDual ∈ dualPencilLine x ↔ x ∈ dualLine pDual :=
  Iff.rfl

variable (k) in
/-- The point-line incidence variety `H = {(x, pDual) ∈ ℙ²(k) × ℙ̃²(k) | x ∈ L_{pDual}}`. -/
def IncidenceVariety : Type _ :=
  {q : Projectivization k (Fin 3 → k) × Projectivization k (Fin 3 → k) // q.1 ∈ dualLine q.2}

/-- The first projection `p_1 : H → ℙ²(k)`. -/
def incidenceProj₁ (q : IncidenceVariety k) : Projectivization k (Fin 3 → k) :=
  q.1.1

/-- The second projection `p_2 : H → ℙ̃²(k)`. -/
def incidenceProj₂ (q : IncidenceVariety k) : Projectivization k (Fin 3 → k) :=
  q.1.2

/-- Construct a point of `IncidenceVariety k` from two orthogonal nonzero homogeneous vectors. -/
def mkIncidence (v w : Fin 3 → k) (hv : v ≠ 0) (hw : w ≠ 0) (hd : dotProduct v w = 0) :
    IncidenceVariety k :=
  ⟨(projPt v hv, projPt w hw), (mem_dualLine_mk_iff v w hv hw).2 hd⟩

@[simp]
theorem incidenceProj₁_mkIncidence (v w : Fin 3 → k) (hv : v ≠ 0) (hw : w ≠ 0)
    (hd : dotProduct v w = 0) :
    incidenceProj₁ (mkIncidence v w hv hw hd) = projPt v hv :=
  rfl

@[simp]
theorem incidenceProj₂_mkIncidence (v w : Fin 3 → k) (hv : v ≠ 0) (hw : w ≠ 0)
    (hd : dotProduct v w = 0) :
    incidenceProj₂ (mkIncidence v w hv hw hd) = projPt w hw :=
  rfl

variable (k) in
/-- The canonical duality symmetry `H ≃ H` swapping `(x, pDual) ↦ (pDual, x)`. -/
def incidenceSymmEquiv : IncidenceVariety k ≃ IncidenceVariety k where
  toFun q := ⟨(q.1.2, q.1.1), (dualLine_symm_iff q.1.1 q.1.2).1 q.2⟩
  invFun q := ⟨(q.1.2, q.1.1), (dualLine_symm_iff q.1.1 q.1.2).1 q.2⟩
  left_inv q := by
    apply Subtype.ext
    ext <;> rfl
  right_inv q := by
    apply Subtype.ext
    ext <;> rfl

@[simp]
theorem incidenceSymmEquiv_apply_proj₁ (q : IncidenceVariety k) :
    incidenceProj₁ (incidenceSymmEquiv k q) = incidenceProj₂ q :=
  rfl

@[simp]
theorem incidenceSymmEquiv_apply_proj₂ (q : IncidenceVariety k) :
    incidenceProj₂ (incidenceSymmEquiv k q) = incidenceProj₁ q :=
  rfl

@[simp]
theorem incidenceSymmEquiv_symm :
    (incidenceSymmEquiv k).symm = incidenceSymmEquiv k :=
  rfl

end ProjectiveDuality

/-! ### 2. Basepoints, Pencil `L_{p_0}`, and `ℙ¹`-Bundle Trivialization `Λ` -/

section PencilBundle

/-- Any vector in `k³` with `0`-th coordinate `1` is nonzero. -/
lemma vec3_ne_zero_of_zero {k : Type*} [Field k] (b c : k) : (![1, b, c] : Fin 3 → k) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_fun h 0)

/-- Any vector in `k³` with `1`-st coordinate `1` is nonzero. -/
lemma vec3_ne_zero_of_one {k : Type*} [Field k] (a c : k) : (![a, 1, c] : Fin 3 → k) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_fun h 1)

/-- Any vector in `k³` with `2`-nd coordinate `1` is nonzero. -/
lemma vec3_ne_zero_of_two {k : Type*} [Field k] (a b : k) : (![a, b, 1] : Fin 3 → k) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_fun h 2)

/-- Any vector in `k²` with `0`-th coordinate `1` is nonzero. -/
lemma vec2_ne_zero_of_zero {k : Type*} [Field k] (b : k) : (![1, b] : Fin 2 → k) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_fun h 0)

private lemma vec3_apply_zero {k : Type*} (a b c : k) : (![a, b, c] : Fin 3 → k) 0 = a := rfl
private lemma vec3_apply_one {k : Type*} (a b c : k) : (![a, b, c] : Fin 3 → k) 1 = b := rfl
private lemma vec3_apply_two {k : Type*} (a b c : k) : (![a, b, c] : Fin 3 → k) 2 = c := rfl

private lemma dotProduct_fin3 {k : Type*} [Field k] (v w : Fin 3 → k) :
    dotProduct v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

/-- The generic basepoint `p_0 = [1 : 0 : 0] ∈ ℙ²(k)`. -/
def basePointP0 (k : Type*) [Field k] : Projectivization k (Fin 3 → k) :=
  projPt ![1, 0, 0] (vec3_ne_zero_of_zero 0 0)

/-- The chosen transversal dual basepoint `p̃_0 = [0 : 1 : 0] ∈ ℙ̃²(k)`. -/
def basePointP0Dual (k : Type*) [Field k] : Projectivization k (Fin 3 → k) :=
  projPt ![0, 1, 0] (vec3_ne_zero_of_one 0 0)

/-- The exceptional point `ỹ_s = [0 : 0 : 1] ∈ L̃_{p_0} ⊆ ℙ̃²(k)` at infinity. -/
def exceptionalPointYs (k : Type*) [Field k] : Projectivization k (Fin 3 → k) :=
  projPt ![0, 0, 1] (vec3_ne_zero_of_two 0 0)

/-- The point at infinity `∞ = [1 : 0] ∈ ℙ¹(k)`. -/
def infinityPointP1 (k : Type*) [Field k] : Projectivization k (Fin 2 → k) :=
  proj1Pt ![1, 0] (vec2_ne_zero_of_zero 0)

/-- A dual point `pDual ∈ ℙ̃²(k)` lies on `L̃_{p_0}` if and only if its `0`-th coordinate
vanishes. -/
theorem mem_dualPencilLine_basePointP0_iff {k : Type*} [Field k]
    (pDual : Projectivization k (Fin 3 → k)) :
    pDual ∈ dualPencilLine (basePointP0 k) ↔ pDual.rep 0 = 0 := by
  rw [mem_dualPencilLine_iff, basePointP0, mem_dualLine_mk_left_iff, dotProduct_fin3]
  simp

/-- The dual basepoint `p̃_0 = [0:1:0]` belongs to the dual pencil `L̃_{p_0}`. -/
theorem basePointP0Dual_mem_dualPencilLine_basePointP0 (k : Type*) [Field k] :
    basePointP0Dual k ∈ dualPencilLine (basePointP0 k) := by
  rw [mem_dualPencilLine_iff, basePointP0, basePointP0Dual, mem_dualLine_mk_iff, dotProduct_fin3]
  simp

/-- The exceptional point `ỹ_s = [0:0:1]` belongs to the dual pencil `L̃_{p_0}`. -/
theorem exceptionalPointYs_mem_dualPencilLine_basePointP0 (k : Type*) [Field k] :
    exceptionalPointYs k ∈ dualPencilLine (basePointP0 k) := by
  rw [mem_dualPencilLine_iff, basePointP0, exceptionalPointYs, mem_dualLine_mk_iff, dotProduct_fin3]
  simp

/-- The dual basepoint `p̃_0 = [0:1:0]` is distinct from `ỹ_s = [0:0:1]`. -/
theorem basePointP0Dual_ne_exceptionalPointYs (k : Type*) [Field k] :
    basePointP0Dual k ≠ exceptionalPointYs k := by
  rw [basePointP0Dual, exceptionalPointYs, Ne, projPt_eq_iff']
  rintro ⟨a, ha⟩
  have h1 := congr_fun ha 1
  simp at h1

/-- The standard affine chart `t ↦ [0 : 1 : t]` on `L̃_{p_0} \ {ỹ_s}`. -/
def pencilDualChart (k : Type*) [Field k] (t : k) : Projectivization k (Fin 3 → k) :=
  projPt ![0, 1, t] (vec3_ne_zero_of_one 0 t)

@[simp]
theorem pencilDualChart_zero (k : Type*) [Field k] :
    pencilDualChart k 0 = basePointP0Dual k :=
  rfl

/-- Every point `[0 : 1 : t]` lies in `L̃_{p_0}`. -/
theorem pencilDualChart_mem_dualPencilLine {k : Type*} [Field k] (t : k) :
    pencilDualChart k t ∈ dualPencilLine (basePointP0 k) := by
  rw [mem_dualPencilLine_iff, basePointP0, pencilDualChart, mem_dualLine_mk_iff, dotProduct_fin3]
  simp

/-- No point `[0 : 1 : t]` equals `ỹ_s = [0 : 0 : 1]`. -/
theorem pencilDualChart_ne_exceptionalPointYs {k : Type*} [Field k] (t : k) :
    pencilDualChart k t ≠ exceptionalPointYs k := by
  rw [pencilDualChart, exceptionalPointYs, Ne, projPt_eq_iff']
  rintro ⟨a, ha⟩
  have h1 := congr_fun ha 1
  simp at h1

/-- The affine chart `t ↦ [0 : 1 : t]` is injective. -/
theorem pencilDualChart_injective (k : Type*) [Field k] :
    Function.Injective (pencilDualChart k) := by
  intro t₁ t₂ h
  rw [pencilDualChart, pencilDualChart, projPt_eq_iff'] at h
  rcases h with ⟨a, ha⟩
  have h1 : a = 1 := by simpa using congr_fun ha 1
  have h2 : a * t₂ = t₁ := by simpa using congr_fun ha 2
  rw [h1, one_mul] at h2
  exact h2.symm

/-- Every point `pDual ∈ L̃_{p_0} \ {ỹ_s}` is uniquely of the form `[0 : 1 : t]`. -/
theorem exists_pencilDualChart_eq {k : Type*} [Field k]
    {pDual : Projectivization k (Fin 3 → k)}
    (hp0 : pDual ∈ dualPencilLine (basePointP0 k))
    (hys : pDual ≠ exceptionalPointYs k) :
    ∃! t : k, pencilDualChart k t = pDual := by
  have h0 : pDual.rep 0 = 0 := (mem_dualPencilLine_basePointP0_iff pDual).1 hp0
  have h1 : pDual.rep 1 ≠ 0 := by
    intro h1
    apply hys
    dsimp [exceptionalPointYs, projPt]
    conv_lhs => rw [← Projectivization.mk_rep pDual]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨pDual.rep 2, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  have hchart : pencilDualChart k (pDual.rep 2 / pDual.rep 1) = pDual := by
    dsimp [pencilDualChart, projPt]
    conv_rhs => rw [← Projectivization.mk_rep pDual]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(pDual.rep 1)⁻¹, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · simp [inv_mul_cancel₀ h1]
    · simp [div_eq_inv_mul]
  exact ⟨pDual.rep 2 / pDual.rep 1, hchart,
    fun t ht ↦ pencilDualChart_injective k (ht.trans hchart.symm)⟩

/-- The pencil subvariety `L_{p_0} = p_2⁻¹(L̃_{p_0}) ⊆ H`. -/
def pencilSubvariety (k : Type*) [Field k] : Type _ :=
  {q : IncidenceVariety k // incidenceProj₂ q ∈ dualPencilLine (basePointP0 k)}

/-- The open pencil locus `L_{p_0} \ p_2⁻¹(ỹ_s)` over `L̃_{p_0} \ {ỹ_s} ≃ 𝔸¹(k)`. -/
def pencilOpen (k : Type*) [Field k] : Type _ :=
  {q : pencilSubvariety k // incidenceProj₂ q.1 ≠ exceptionalPointYs k}

/-- The bundle projection `L_{p_0} \ p_2⁻¹(ỹ_s) → k` sending `([x_0:x_1:x_2], [0:1:t]) ↦ t`. -/
noncomputable def pencilOpenProj (k : Type*) [Field k] (q : pencilOpen k) : k :=
  (incidenceProj₂ q.1.1).rep 2 / (incidenceProj₂ q.1.1).rep 1

/-- Recovering `incidenceProj₂ q.1.1` from `pencilOpenProj k q`. -/
theorem pencilDualChart_pencilOpenProj {k : Type*} [Field k] (q : pencilOpen k) :
    pencilDualChart k (pencilOpenProj k q) = incidenceProj₂ q.1.1 := by
  have h0 : (incidenceProj₂ q.1.1).rep 0 = 0 :=
    (mem_dualPencilLine_basePointP0_iff _).1 q.1.2
  have hne : incidenceProj₂ q.1.1 ≠ exceptionalPointYs k := q.2
  have h1 : (incidenceProj₂ q.1.1).rep 1 ≠ 0 := by
    intro hzero
    apply hne
    dsimp [exceptionalPointYs, projPt]
    conv_lhs => rw [← Projectivization.mk_rep (incidenceProj₂ q.1.1)]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(incidenceProj₂ q.1.1).rep 2, ?_⟩
    ext i
    fin_cases i <;> simp [h0, hzero]
  dsimp [pencilDualChart, pencilOpenProj, projPt]
  conv_rhs => rw [← Projectivization.mk_rep (incidenceProj₂ q.1.1)]
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨((incidenceProj₂ q.1.1).rep 1)⁻¹, ?_⟩
  ext i
  fin_cases i
  · simp [h0]
  · simp [inv_mul_cancel₀ h1]
  · simp [div_eq_inv_mul]

/-- Characterizes the bundle projection `pencilOpenProj k q = t` via `p_2(q) = [0 : 1 : t]`. -/
theorem pencilOpenProj_eq_iff {k : Type*} [Field k] (q : pencilOpen k) (t : k) :
    pencilOpenProj k q = t ↔ incidenceProj₂ q.1.1 = pencilDualChart k t := by
  constructor
  · rintro rfl
    exact (pencilDualChart_pencilOpenProj q).symm
  · intro h
    apply pencilDualChart_injective k
    rw [pencilDualChart_pencilOpenProj, h]

private lemma pencilOpen_x1_eq {k : Type*} [Field k] (q : pencilOpen k) :
    (incidenceProj₁ q.1.1).rep 1 =
      -((incidenceProj₁ q.1.1).rep 2 * pencilOpenProj k q) := by
  have hmem : incidenceProj₁ q.1.1 ∈ dualLine (pencilDualChart k (pencilOpenProj k q)) := by
    rw [pencilDualChart_pencilOpenProj]
    exact q.1.1.2
  rw [pencilDualChart, mem_dualLine_mk_right_iff, dotProduct_fin3] at hmem
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two, mul_zero, zero_add,
    mul_one] at hmem
  linear_combination hmem

/-- For any point `([x_0 : x_1 : x_2], [0 : 1 : t])` in `pencilOpen k`, the homogeneous
coordinates `(x_0, x_2)` do not both vanish. -/
lemma pencilOpen_fst_coords_ne_zero {k : Type*} [Field k] (q : pencilOpen k) :
    (![(incidenceProj₁ q.1.1).rep 0, (incidenceProj₁ q.1.1).rep 2] : Fin 2 → k) ≠ 0 := by
  intro h
  have h0 : (incidenceProj₁ q.1.1).rep 0 = 0 := by simpa using congr_fun h 0
  have h2 : (incidenceProj₁ q.1.1).rep 2 = 0 := by simpa using congr_fun h 1
  have h1 : (incidenceProj₁ q.1.1).rep 1 = 0 := by
    rw [pencilOpen_x1_eq q, h2, zero_mul, neg_zero]
  apply Projectivization.rep_ne_zero (incidenceProj₁ q.1.1)
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- The lifted vector `[u.rep 0, -(u.rep 1 * t), u.rep 1]` is nonzero for any `u ∈ ℙ¹(k)`. -/
lemma pencilOpen_inv_vec_ne_zero {k : Type*} [Field k]
    (u : Projectivization k (Fin 2 → k)) (t : k) :
    (![u.rep 0, -(u.rep 1 * t), u.rep 1] : Fin 3 → k) ≠ 0 := by
  intro h
  have h0 : u.rep 0 = 0 := by simpa using congr_fun h 0
  have h1 : u.rep 1 = 0 := by simpa using congr_fun h 2
  apply Projectivization.rep_ne_zero u
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Incidence of `([u.rep 0 : -(u.rep 1 * t) : u.rep 1], [0 : 1 : t])`. -/
lemma pencilOpen_inv_incidence {k : Type*} [Field k]
    (u : Projectivization k (Fin 2 → k)) (t : k) :
    projPt ![u.rep 0, -(u.rep 1 * t), u.rep 1] (pencilOpen_inv_vec_ne_zero u t) ∈
      dualLine (pencilDualChart k t) := by
  rw [pencilDualChart, mem_dualLine_mk_iff, dotProduct_fin3]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

/-- The explicit `ℙ¹`-bundle isomorphism `Λ : L_{p_0} \ p_2⁻¹(ỹ_s) ≃ ℙ¹(k) × k` of Equation (2),
sending `([x_0 : x_1 : x_2], [0 : 1 : t]) ↦ ([x_0 : x_2], t)` with inverse
`([x_0 : x_2], t) ↦ ([x_0 : -x_2 * t : x_2], [0 : 1 : t])`. -/
noncomputable def pencilAffineIso (k : Type*) [Field k] :
    pencilOpen k ≃ Projectivization k (Fin 2 → k) × k where
  toFun q :=
    (proj1Pt ![(incidenceProj₁ q.1.1).rep 0, (incidenceProj₁ q.1.1).rep 2]
      (pencilOpen_fst_coords_ne_zero q), pencilOpenProj k q)
  invFun p :=
    ⟨⟨⟨(projPt ![p.1.rep 0, -(p.1.rep 1 * p.2), p.1.rep 1] (pencilOpen_inv_vec_ne_zero p.1 p.2),
        pencilDualChart k p.2), pencilOpen_inv_incidence p.1 p.2⟩,
      pencilDualChart_mem_dualPencilLine p.2⟩,
      pencilDualChart_ne_exceptionalPointYs p.2⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · set u := proj1Pt ![(incidenceProj₁ q.1.1).rep 0, (incidenceProj₁ q.1.1).rep 2]
        (pencilOpen_fst_coords_ne_zero q)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k
        (![(incidenceProj₁ q.1.1).rep 0, (incidenceProj₁ q.1.1).rep 2] : Fin 2 → k)
        (pencilOpen_fst_coords_ne_zero q)
      have ha0 : (a : k) * (incidenceProj₁ q.1.1).rep 0 = u.rep 0 := by
        simpa [u, proj1Pt, Units.smul_def, smul_eq_mul] using congr_fun ha 0
      have ha2 : (a : k) * (incidenceProj₁ q.1.1).rep 2 = u.rep 1 := by
        simpa [u, proj1Pt, Units.smul_def, smul_eq_mul] using congr_fun ha 1
      change Projectivization.mk k ![u.rep 0, -(u.rep 1 * pencilOpenProj k q), u.rep 1] _ =
        incidenceProj₁ q.1.1
      conv_rhs => rw [← Projectivization.mk_rep (incidenceProj₁ q.1.1)]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨a, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Units.smul_def, smul_eq_mul,
          vec3_apply_zero]
        exact ha0
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Units.smul_def, smul_eq_mul,
          vec3_apply_one]
        rw [pencilOpen_x1_eq q, ← ha2]
        ring
      · simp only [Fin.reduceFinMk, Pi.smul_apply, Units.smul_def, smul_eq_mul, vec3_apply_two]
        exact ha2
    · exact pencilDualChart_pencilOpenProj q
  right_inv p := by
    rcases p with ⟨u, t⟩
    apply Prod.ext
    · set x := projPt ![u.rep 0, -(u.rep 1 * t), u.rep 1] (pencilOpen_inv_vec_ne_zero u t)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k
        (![u.rep 0, -(u.rep 1 * t), u.rep 1] : Fin 3 → k) (pencilOpen_inv_vec_ne_zero u t)
      have ha0 : (a : k) * u.rep 0 = x.rep 0 := by
        simpa [x, projPt, Units.smul_def, smul_eq_mul] using congr_fun ha 0
      have ha1 : (a : k) * u.rep 1 = x.rep 2 := by
        simpa [x, projPt, Units.smul_def, smul_eq_mul] using congr_fun ha 2
      refine ((Projectivization.mk_eq_mk_iff k _ u.rep _ (Projectivization.rep_ne_zero u)).2
        ⟨a, ?_⟩).trans (Projectivization.mk_rep u)
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Units.smul_def, smul_eq_mul,
          Matrix.cons_val_zero]
        exact ha0
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Units.smul_def, smul_eq_mul,
          Matrix.cons_val_one]
        exact ha1
    · exact (pencilOpenProj_eq_iff _ t).2 rfl

/-- `pencilAffineIso k` commutes with the bundle projections to `k`. -/
@[simp]
theorem pencilAffineIso_apply_snd {k : Type*} [Field k] (q : pencilOpen k) :
    (pencilAffineIso k q).2 = pencilOpenProj k q :=
  rfl

/-- The inverse of `pencilAffineIso k` maps `(u, t)` into the fiber over `t`. -/
@[simp]
theorem pencilOpenProj_pencilAffineIso_symm {k : Type*} [Field k]
    (u : Projectivization k (Fin 2 → k)) (t : k) :
    pencilOpenProj k ((pencilAffineIso k).symm (u, t)) = t :=
  (pencilOpenProj_eq_iff _ t).2 rfl

/-- Explicit homogeneous coordinate evaluation of `pencilAffineIso k` on
`([x_0 : x_1 : x_2], [0 : 1 : t])`. -/
theorem pencilAffineIso_mk {k : Type*} [Field k] (x₀ x₁ x₂ t : k)
    (hx : (![x₀, x₁, x₂] : Fin 3 → k) ≠ 0)
    (hx02 : (![x₀, x₂] : Fin 2 → k) ≠ 0)
    (hinc : dotProduct ![x₀, x₁, x₂] ![0, 1, t] = 0) :
    pencilAffineIso k
      ⟨⟨mkIncidence ![x₀, x₁, x₂] ![0, 1, t] hx (vec3_ne_zero_of_one 0 t) hinc,
        pencilDualChart_mem_dualPencilLine t⟩,
        pencilDualChart_ne_exceptionalPointYs t⟩ =
      (proj1Pt ![x₀, x₂] hx02, t) := by
  apply Prod.ext
  · set x := projPt ![x₀, x₁, x₂] hx
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k (![x₀, x₁, x₂] : Fin 3 → k) hx
    have ha0 : (a : k) * x₀ = x.rep 0 := by
      simpa [x, projPt, Units.smul_def, smul_eq_mul] using congr_fun ha 0
    have ha2 : (a : k) * x₂ = x.rep 2 := by
      simpa [x, projPt, Units.smul_def, smul_eq_mul] using congr_fun ha 2
    refine (Projectivization.mk_eq_mk_iff k _ ![x₀, x₂] _ hx02).2 ⟨a, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Units.smul_def, smul_eq_mul,
        Matrix.cons_val_zero]
      exact ha0
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Units.smul_def, smul_eq_mul,
        Matrix.cons_val_one]
      exact ha2
  · exact (pencilOpenProj_eq_iff _ t).2 rfl

/-- Incidence of `p_0 = [1 : 0 : 0]` on every line `[0 : 1 : t]` of the pencil. -/
lemma basepoint_incidence_pencilDualChart {k : Type*} [Field k] (t : k) :
    basePointP0 k ∈ dualLine (pencilDualChart k t) := by
  rw [basePointP0, pencilDualChart, mem_dualLine_mk_iff, dotProduct_fin3]
  simp

/-- The section `t ↦ ([1 : 0 : 0], [0 : 1 : t])` of `L_{p_0} \ p_2⁻¹(ỹ_s)` over `k`
corresponding to the basepoint `p_0 = [1 : 0 : 0]`. -/
def basepointSection (k : Type*) [Field k] (t : k) : pencilOpen k :=
  ⟨⟨⟨(basePointP0 k, pencilDualChart k t), basepoint_incidence_pencilDualChart t⟩,
    pencilDualChart_mem_dualPencilLine t⟩,
    pencilDualChart_ne_exceptionalPointYs t⟩

@[simp]
theorem pencilOpenProj_basepointSection {k : Type*} [Field k] (t : k) :
    pencilOpenProj k (basepointSection k t) = t :=
  (pencilOpenProj_eq_iff _ t).2 rfl

/-- Under `Λ = pencilAffineIso k`, the `p_0`-section `t ↦ ([1 : 0 : 0], [0 : 1 : t])` maps
to `(∞, t)` where `∞ = [1 : 0] ∈ ℙ¹(k)`. -/
@[simp]
theorem pencilAffineIso_basepointSection {k : Type*} [Field k] (t : k) :
    pencilAffineIso k (basepointSection k t) = (infinityPointP1 k, t) := by
  apply Prod.ext
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k
      (![(1 : k), 0, 0] : Fin 3 → k) (vec3_ne_zero_of_zero 0 0)
    have ha0 : (a : k) = (basePointP0 k).rep 0 := by
      simpa [basePointP0, projPt, Units.smul_def, smul_eq_mul] using congr_fun ha 0
    have ha2 : (basePointP0 k).rep 2 = 0 := by
      simpa [basePointP0, projPt, Units.smul_def, smul_eq_mul] using (congr_fun ha 2).symm
    refine (Projectivization.mk_eq_mk_iff k _ ![(1 : k), 0] _ (vec2_ne_zero_of_zero 0)).2 ⟨a, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Units.smul_def, smul_eq_mul,
        Matrix.cons_val_zero, mul_one]
      exact ha0
    · dsimp [incidenceProj₁, basepointSection]
      simp only [smul_zero]
      exact ha2.symm
  · exact pencilOpenProj_basepointSection t

end PencilBundle

/-! ### 3. Four-Line Arrangement and Six Singularities (Section 5, Example 5.1) -/

section EllipticArrangement

/-- Homogeneous coordinate vectors for the four dual points `x̃_1 = [2:-4:3]`, `x̃_2 = [1:-1:1]`,
`x̃_3 = [1:0:0]`, `x̃_4 = [1:0:-1]` of Section 5, Example 5.1. -/
def ellipticDualVec (k : Type*) [Field k] : Fin 4 → Fin 3 → k
  | 0 => ![2, -4, 3]
  | 1 => ![1, -1, 1]
  | 2 => ![1, 0, 0]
  | 3 => ![1, 0, -1]

/-- Each homogeneous vector `ellipticDualVec k i` is nonzero over any field `k`. -/
lemma ellipticDualVec_ne_zero (k : Type*) [Field k] (i : Fin 4) :
    ellipticDualVec k i ≠ 0 := by
  fin_cases i
  · intro h
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    simp only [ellipticDualVec, vec3_apply_one, vec3_apply_two, Pi.zero_apply] at h1 h2
    have h1' : (1 : k) = 0 := by linear_combination -h1 - h2
    exact one_ne_zero h1'
  · exact vec3_ne_zero_of_zero (-1) 1
  · exact vec3_ne_zero_of_zero 0 0
  · exact vec3_ne_zero_of_zero 0 (-1)

/-- The four dual points `x̃_1 = [2:-4:3]`, `x̃_2 = [1:-1:1]`, `x̃_3 = [1:0:0]`,
`x̃_4 = [1:0:-1]` in `ℙ̃²(k)` defining the four-line arrangement of Section 5, Example 5.1. -/
def ellipticArrangementDualPts (k : Type*) [Field k] :
    Fin 4 → Projectivization k (Fin 3 → k) :=
  fun i ↦ projPt (ellipticDualVec k i) (ellipticDualVec_ne_zero k i)

/-- Homogeneous coordinate vectors for the six singular points `x_1 = [-1/2:1/2:1]`,
`x_2 = [0:3/4:1]`, `x_3 = [0:1:1]`, `x_4 = [1:5/4:1]`, `x_5 = [1:2:1]`, `x_6 = [0:1:0]` of
Section 5, Example 5.1. -/
def ellipticSingVec (k : Type*) [Field k] : Fin 6 → Fin 3 → k
  | 0 => ![-(1 / 2), 1 / 2, 1]
  | 1 => ![0, 3 / 4, 1]
  | 2 => ![0, 1, 1]
  | 3 => ![1, 5 / 4, 1]
  | 4 => ![1, 2, 1]
  | 5 => ![0, 1, 0]

/-- Each homogeneous vector `ellipticSingVec k j` is nonzero over any field `k`. -/
lemma ellipticSingVec_ne_zero (k : Type*) [Field k] (j : Fin 6) :
    ellipticSingVec k j ≠ 0 := by
  fin_cases j
  · exact vec3_ne_zero_of_two (-(1 / 2)) (1 / 2)
  · exact vec3_ne_zero_of_two 0 (3 / 4)
  · exact vec3_ne_zero_of_two 0 1
  · exact vec3_ne_zero_of_two 1 (5 / 4)
  · exact vec3_ne_zero_of_two 1 2
  · exact vec3_ne_zero_of_one 0 0

/-- The six intersection singularities `x_1 = [-1/2:1/2:1]`, `x_2 = [0:3/4:1]`,
`x_3 = [0:1:1]`, `x_4 = [1:5/4:1]`, `x_5 = [1:2:1]`, `x_6 = [0:1:0]` in `ℙ²(k)` of the
four-line arrangement in Section 5, Example 5.1. -/
def ellipticArrangementSingPts (k : Type*) [Field k] :
    Fin 6 → Projectivization k (Fin 3 → k) :=
  fun j ↦ projPt (ellipticSingVec k j) (ellipticSingVec_ne_zero k j)

private lemma one_ne_zero' (k : Type*) [Field k] : (1 : k) ≠ 0 := zero_ne_one.symm

/-- The four dual points `x̃_1, ..., x̃_4` are pairwise distinct over any field `k`. -/
theorem ellipticArrangementDualPts_injective {k : Type*} [Field k] :
    Function.Injective (ellipticArrangementDualPts k) := by
  intro i₁ i₂ h
  by_contra hi
  rw [ellipticArrangementDualPts, ellipticArrangementDualPts, projPt_eq_iff'] at h
  rcases h with ⟨a, ha⟩
  have h0 := congr_fun ha 0
  have h1 := congr_fun ha 1
  have h2' := congr_fun ha 2
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp only [ellipticDualVec, Pi.smul_apply, smul_eq_mul, vec3_apply_zero,
      vec3_apply_one, vec3_apply_two, mul_one, mul_zero] at hi h0 h1 h2'
  · exact hi trivial
  · exfalso; apply one_ne_zero' k; linear_combination h0 - h2'
  · exfalso; apply one_ne_zero' k; linear_combination h1 + h2'
  · exfalso; apply one_ne_zero' k; linear_combination -h0 - h1 - h2'
  · exfalso; apply one_ne_zero' k; linear_combination -2 * h0 - h1
  · exact hi trivial
  · exfalso; apply one_ne_zero' k; linear_combination -h2'
  · exfalso; apply one_ne_zero' k; linear_combination h1
  · exfalso; apply one_ne_zero' k; linear_combination -h0 + h1 + 2 * h2'
  · exfalso; apply one_ne_zero' k; linear_combination h2' - h0
  · exact hi trivial
  · exfalso; apply one_ne_zero' k; linear_combination -h0 - h2'
  · exfalso; apply one_ne_zero' k; linear_combination h0 + 2 * h1 + 2 * h2'
  · exfalso; apply one_ne_zero' k; linear_combination -h0 - h1
  · exfalso; apply one_ne_zero' k; linear_combination h2'
  · exact hi trivial

private def ellipticSingIntVec (k : Type*) [Field k] : Fin 6 → Fin 3 → k
  | 0 => ![-1, 1, 2]
  | 1 => ![0, 3, 4]
  | 2 => ![0, 1, 1]
  | 3 => ![4, 5, 4]
  | 4 => ![1, 2, 1]
  | 5 => ![0, 1, 0]

private lemma four_ne_zero_of_two {k : Type*} [Field k] [NeZero (2 : k)] : (4 : k) ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  intro h
  apply h2
  have hsq : (2 : k) * 2 = 0 := by linear_combination h
  exact (mul_eq_zero.mp hsq).elim id id

private lemma ellipticSingIntVec_ne_zero (k : Type*) [Field k] [NeZero (2 : k)] (j : Fin 6) :
    ellipticSingIntVec k j ≠ 0 := by
  fin_cases j
  · exact vec3_ne_zero_of_one (-1) 2
  · intro h
    apply four_ne_zero_of_two (k := k)
    simpa [ellipticSingIntVec] using congr_fun h 2
  · exact vec3_ne_zero_of_two 0 1
  · intro h
    apply four_ne_zero_of_two (k := k)
    simpa [ellipticSingIntVec] using congr_fun h 0
  · exact vec3_ne_zero_of_two 1 2
  · exact vec3_ne_zero_of_one 0 0

private lemma ellipticArrangementSingPts_eq_intVec
    {k : Type*} [Field k] [NeZero (2 : k)] (j : Fin 6) :
    ellipticArrangementSingPts k j =
      projPt (ellipticSingIntVec k j) (ellipticSingIntVec_ne_zero k j) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have h4 : (4 : k) ≠ 0 := four_ne_zero_of_two
  rw [ellipticArrangementSingPts, projPt_eq_iff']
  fin_cases j
  · refine ⟨2⁻¹, ?_⟩
    ext i
    fin_cases i <;> simp [ellipticSingVec, ellipticSingIntVec, div_eq_inv_mul, inv_mul_cancel₀ h2]
  · refine ⟨4⁻¹, ?_⟩
    ext i
    fin_cases i <;> simp [ellipticSingVec, ellipticSingIntVec, div_eq_inv_mul, inv_mul_cancel₀ h4]
  · exact ⟨1, one_smul k _⟩
  · refine ⟨4⁻¹, ?_⟩
    ext i
    fin_cases i <;> simp [ellipticSingVec, ellipticSingIntVec, div_eq_inv_mul, inv_mul_cancel₀ h4]
  · exact ⟨1, one_smul k _⟩
  · exact ⟨1, one_smul k _⟩

/-- The six singular points `x_1, ..., x_6` are pairwise distinct over any field `k` with
`char(k) ∉ {2, 3}`. -/
theorem ellipticArrangementSingPts_injective
    {k : Type*} [Field k] [NeZero (2 : k)] [NeZero (3 : k)] :
    Function.Injective (ellipticArrangementSingPts k) := by
  have h3 : (3 : k) ≠ 0 := NeZero.ne (3 : k)
  have h4 : (4 : k) ≠ 0 := four_ne_zero_of_two
  intro j₁ j₂ h
  by_contra hj
  rw [ellipticArrangementSingPts_eq_intVec j₁, ellipticArrangementSingPts_eq_intVec j₂,
    projPt_eq_iff'] at h
  rcases h with ⟨a, ha⟩
  have c0 := congr_fun ha 0
  have c1 := congr_fun ha 1
  have c2 := congr_fun ha 2
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [ellipticSingIntVec, Pi.smul_apply, smul_eq_mul, vec3_apply_zero,
      vec3_apply_one, vec3_apply_two, mul_one, mul_zero] at hj c0 c1 c2
  · exact hj trivial
  · exfalso; apply one_ne_zero' k; linear_combination c0
  · exfalso; apply one_ne_zero' k; linear_combination c0
  · exfalso; apply h3; linear_combination c0 - c2
  · exfalso; apply h3; linear_combination c0 - c2
  · exfalso; apply one_ne_zero' k; linear_combination c0
  · exfalso; apply h3; linear_combination -c0 - c1
  · exact hj trivial
  · exfalso; apply one_ne_zero' k; linear_combination c1 - c2
  · exfalso; apply h4; linear_combination c0 - c2
  · exfalso; apply h3; linear_combination 2 * c0 - c1
  · exfalso; apply h4; linear_combination -c2
  · exfalso; apply one_ne_zero' k; linear_combination -c0 - c1
  · exfalso; apply one_ne_zero' k; linear_combination 3 * c2 - 4 * c1
  · exact hj trivial
  · exfalso; apply one_ne_zero' k; linear_combination c0 - c2
  · exfalso; apply one_ne_zero' k; linear_combination c0 - c2
  · exfalso; apply one_ne_zero' k; linear_combination -c2
  · exfalso; apply h3; linear_combination -c0 + c1 - c2
  · exfalso; apply h4; linear_combination -c0
  · exfalso; apply one_ne_zero' k; linear_combination c2 - c1
  · exact hj trivial
  · exfalso; apply h3; linear_combination c1 - 2 * c0
  · exfalso; apply h4; linear_combination -c0
  · exfalso; apply h3; linear_combination -c0 - c1
  · exfalso; apply one_ne_zero' k; linear_combination -c0
  · exfalso; apply one_ne_zero' k; linear_combination -c0
  · exfalso; apply h3; linear_combination 5 * c0 - 4 * c1
  · exact hj trivial
  · exfalso; apply one_ne_zero' k; linear_combination -c0
  · exfalso; apply one_ne_zero' k; linear_combination -c0 - c1
  · exfalso; apply h4; linear_combination 3 * c2 - 4 * c1
  · exfalso; apply one_ne_zero' k; linear_combination c2 - c1
  · exfalso; apply h4; linear_combination 5 * c0 - 4 * c1
  · exfalso; apply one_ne_zero' k; linear_combination 2 * c0 - c1
  · exact hj trivial

private lemma dotProduct_vec3 {k : Type*} [Field k] (a₀ a₁ a₂ b₀ b₁ b₂ : k) :
    dotProduct ![a₀, a₁, a₂] ![b₀, b₁, b₂] = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

/-- Each of the six singular points `x_1, ..., x_6` lies on its defining pair of lines from
`x̃_1, ..., x̃_4` over any field `k` with `char(k) ≠ 2`. -/
theorem ellipticArrangementSingPts_mem_dualLine_of_pair
    {k : Type*} [Field k] [NeZero (2 : k)]
    (j : Fin 6) (i : Fin 4)
    (hji : (j = 0 ∧ (i = 0 ∨ i = 1)) ∨
      (j = 1 ∧ (i = 0 ∨ i = 2)) ∨
      (j = 2 ∧ (i = 1 ∨ i = 2)) ∨
      (j = 3 ∧ (i = 0 ∨ i = 3)) ∨
      (j = 4 ∧ (i = 1 ∨ i = 3)) ∨
      (j = 5 ∧ (i = 2 ∨ i = 3))) :
    ellipticArrangementSingPts k j ∈ dualLine (ellipticArrangementDualPts k i) := by
  rw [ellipticArrangementSingPts_eq_intVec j, ellipticArrangementDualPts, mem_dualLine_mk_iff]
  fin_cases j <;> fin_cases i <;>
    simp only [ellipticSingIntVec, ellipticDualVec, dotProduct_vec3] at hji ⊢
  · ring
  · ring
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · ring
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · ring
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · ring
  · ring
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · ring
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · ring
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · ring
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · ring
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · exfalso; simp only [Fin.ext_iff] at hji; omega
  · ring
  · ring

/-- Exact incidence characterization for Section 5, Example 5.1: over any field `k` with
`char(k) ∉ {2, 3}`, each singular point `x_j` (`0 ≤ j ≤ 5`) lies on `L_{x̃_i}` (`0 ≤ i ≤ 3`)
if and only if `(j, i)` is one of the six intersecting pairs `{0,1}`, `{0,2}`, `{1,2}`,
`{0,3}`, `{1,3}`, `{2,3}` (in 0-indexed coordinates). -/
theorem ellipticArrangementSingPts_mem_dualLine
    {k : Type*} [Field k] [NeZero (2 : k)] [NeZero (3 : k)]
    (j : Fin 6) (i : Fin 4) :
    ellipticArrangementSingPts k j ∈ dualLine (ellipticArrangementDualPts k i) ↔
      (j = 0 ∧ (i = 0 ∨ i = 1)) ∨
      (j = 1 ∧ (i = 0 ∨ i = 2)) ∨
      (j = 2 ∧ (i = 1 ∨ i = 2)) ∨
      (j = 3 ∧ (i = 0 ∨ i = 3)) ∨
      (j = 4 ∧ (i = 1 ∨ i = 3)) ∨
      (j = 5 ∧ (i = 2 ∨ i = 3)) := by
  refine ⟨fun hmem ↦ ?_, ellipticArrangementSingPts_mem_dualLine_of_pair j i⟩
  have h3 : (3 : k) ≠ 0 := NeZero.ne (3 : k)
  have h4 : (4 : k) ≠ 0 := four_ne_zero_of_two
  rw [ellipticArrangementSingPts_eq_intVec j, ellipticArrangementDualPts,
    mem_dualLine_mk_iff] at hmem
  fin_cases j <;> fin_cases i <;>
    simp only [ellipticSingIntVec, ellipticDualVec, dotProduct_vec3] at hmem ⊢
  · simp
  · simp
  · exfalso; apply one_ne_zero' k; linear_combination -hmem
  · exfalso; apply h3; linear_combination -hmem
  · simp
  · exfalso; apply one_ne_zero' k; linear_combination hmem
  · simp
  · exfalso; apply h4; linear_combination -hmem
  · exfalso; apply one_ne_zero' k; linear_combination -hmem
  · simp
  · simp
  · exfalso; apply one_ne_zero' k; linear_combination -hmem
  · simp
  · exfalso; apply h3; linear_combination hmem
  · exfalso; apply h4; linear_combination hmem
  · simp
  · exfalso; apply h3; linear_combination -hmem
  · simp
  · exfalso; apply one_ne_zero' k; linear_combination hmem
  · simp
  · exfalso; apply h4; linear_combination -hmem
  · exfalso; apply one_ne_zero' k; linear_combination -hmem
  · simp
  · simp


/-- Erratum witness for Eq. (2): the point `([0 : 0 : 1], [0 : 1 : 0])` lies
in `pencilOpen k`, yet its first two homogeneous coordinates `(x_0, x_1) = (0, 0)` vanish, so the
printed formula `([x_0 : x_1 : x_2], [0 : 1 : \tilde{x}_2]) ↦ ([x_0 : x_1], \tilde{x}_2)` is not
well-defined at `\tilde{x}_2 = 0`. -/
theorem pencilOpen_basepoint_at_zero (k : Type*) [Field k] :
    ∃ q : pencilOpen k,
      (incidenceProj₁ q.1.1).rep 0 = 0 ∧ (incidenceProj₁ q.1.1).rep 1 = 0 := by
  have hv : (![0, 0, 1] : Fin 3 → k) ≠ 0 := by
    intro h
    exact one_ne_zero (congr_fun h 2)
  have hw : (![0, 1, 0] : Fin 3 → k) ≠ 0 := vec3_ne_zero_of_one 0 0
  have hd : dotProduct (![0, 0, 1] : Fin 3 → k) ![0, 1, 0] = 0 := by
    rw [dotProduct_fin3]
    simp
  refine ⟨⟨⟨mkIncidence ![0, 0, 1] ![0, 1, 0] hv hw hd,
    pencilDualChart_mem_dualPencilLine 0⟩,
    pencilDualChart_ne_exceptionalPointYs 0⟩, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k (![0, 0, 1] : Fin 3 → k) hv
    have ha0 : (a : k) * 0 = (projPt (![0, 0, 1] : Fin 3 → k) hv).rep 0 := by
      simpa [projPt, Units.smul_def, smul_eq_mul] using congr_fun ha 0
    simpa using ha0.symm
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k (![0, 0, 1] : Fin 3 → k) hv
    have ha1 : (a : k) * 0 = (projPt (![0, 0, 1] : Fin 3 → k) hv).rep 1 := by
      simpa [projPt, Units.smul_def, smul_eq_mul] using congr_fun ha 1
    simpa using ha1.symm

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : NeZero (2 : ZMod 3) := ⟨by decide⟩

/-- Erratum witness for Section 5, Example 5.1: over the field `ZMod 3` (which satisfies
`char(ZMod 3) ≠ 2`), the singular points `x_1` (`0`) and `x_4` (`3`) of the four-line arrangement
collapse to the same point `[1 : 2 : 1]`, so `ellipticArrangementSingPts (ZMod 3)` is not
injective when `char(k) = 3`. -/
theorem ellipticArrangementSingPts_char3_collapse :
    ellipticArrangementSingPts (ZMod 3) 0 = ellipticArrangementSingPts (ZMod 3) 3 := by
  rw [ellipticArrangementSingPts_eq_intVec 0, ellipticArrangementSingPts_eq_intVec 3,
    projPt_eq_iff']
  exact ⟨2, by decide⟩

end EllipticArrangement

end Papers.arxiv_2308_02379

end
