module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. S. Rakhimov, "Complete classification of
   two-dimensional associative and diassociative algebras over any basic field",
   arXiv:2307.09927v1, https://arxiv.org/abs/2307.09927v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09927.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characteristic-Independent GL(2) and Trace Invariants for Two-Dimensional Algebras

This module collects characteristic-independent `GL (Fin 2) F` basis-change helpers (`gLower`,
`changeBasis_gLower`), rank-2 trace normalization (`exists_rightTrace_1_0_leftTrace_0_1`,
`gl_eq_one_of_rightTrace_1_0_leftTrace_0_1`) built on `TwoDimAlgebra.StructMatrix.{leftTrace₁,
leftTrace₂, rightTrace₁, rightTrace₂, traceDet}`, the binary cubic determinant invariant
`detV2(v) = det(v, v^2)`, the traceless quadratic invariant `qForm` (`v * (v * v) = qForm(v) • v`),
and algebraic isomorphism invariants used across `Theorem \ref{Char0}`, `Theorem \ref{Char2}`, and
`Theorem \ref{Char3}` in `main.tex` (`arXiv:2307.09927v1`, lines
262–556).
-/

public section

namespace Papers.arxiv_2307_09927

open Matrix TwoDimAlgebra TwoDimAlgebra.StructMatrix

section GLConstructors

variable {F : Type*} [Field F]

/-- Lower-triangular basis change `[[1, 0], [c, d]]` for `d ≠ 0`. -/
noncomputable def gLower (c d : F) (hd : d ≠ 0) : GL (Fin 2) F :=
  gl2Mk (1 : F) 0 c d (by simpa using hd)

@[simp] theorem gLower_00 (c d : F) (hd : d ≠ 0) : (gLower c d hd) 0 0 = 1 :=
  gl2Mk_0_0 (1 : F) 0 c d _

@[simp] theorem gLower_01 (c d : F) (hd : d ≠ 0) : (gLower c d hd) 0 1 = 0 :=
  gl2Mk_0_1 (1 : F) 0 c d _

@[simp] theorem gLower_10 (c d : F) (hd : d ≠ 0) : (gLower c d hd) 1 0 = c :=
  gl2Mk_1_0 (1 : F) 0 c d _

@[simp] theorem gLower_11 (c d : F) (hd : d ≠ 0) : (gLower c d hd) 1 1 = d :=
  gl2Mk_1_1 (1 : F) 0 c d _

/-- Lower-triangular factor decomposition for `g ∈ GL (Fin 2) F` with top row `(1, 0)`. -/
theorem gl_eq_gLower (g : GL (Fin 2) F) (h00 : g 0 0 = 1) (h01 : g 0 1 = 0) :
    ∃ hd : g 1 1 ≠ 0, g = gLower (g 1 0) (g 1 1) hd := by
  have hdet := gl_det_ne_zero g
  rw [h00, h01] at hdet
  have hd : g 1 1 ≠ 0 := by simpa using hdet
  refine ⟨hd, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01]

/-- Change a nonzero covector `(v 0, v 1)` into `(1, 0)` by a `g : GL (Fin 2) F`. -/
theorem exists_gl_covec_eq_e0 {v : Fin 2 → F} (hv : v ≠ 0) :
    ∃ g : GL (Fin 2) F, v 0 * g 0 0 + v 1 * g 1 0 = 1 ∧
      v 0 * g 0 1 + v 1 * g 1 1 = 0 := by
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨gl2Mk (v 0)⁻¹ (-v 1) 0 (v 0) ?_, ?_, ?_⟩
    · rw [inv_mul_cancel₀ hv0, mul_zero, sub_zero]; exact one_ne_zero
    · simp [gl2Mk_0_0, gl2Mk_1_0, hv0]
    · simp [gl2Mk_0_1, gl2Mk_1_1]; ring
  · have hv0' : v 0 = 0 := not_ne_iff.mp hv0
    have hv1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i <;> simp [hv0', h1]
    refine ⟨gl2Mk 0 1 (v 1)⁻¹ 0 ?_, ?_, ?_⟩
    · simp [hv1]
    · simp [gl2Mk_0_0, gl2Mk_1_0, hv0', hv1]
    · simp [gl2Mk_0_1, gl2Mk_1_1, hv0']

/-- Construct `g : GL (Fin 2) F` with first column `(x, y)` whenever `(x, y) ≠ (0, 0)`. -/
theorem exists_gl_col0_eq {x y : F} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ g : GL (Fin 2) F, g 0 0 = x ∧ g 1 0 = y := by
  by_cases hx : x ≠ 0
  · exact ⟨gl2Mk x 0 y 1 (by simpa using hx), gl2Mk_0_0 .., gl2Mk_1_0 ..⟩
  · have hy : y ≠ 0 := h.resolve_left hx
    exact ⟨gl2Mk x 1 y 0 (by simpa using hy), gl2Mk_0_0 .., gl2Mk_1_0 ..⟩

/-- Explicit action of lower-triangular `gLower c d hd` on an arbitrary `StructMatrix F`. -/
theorem changeBasis_gLower (c d : F) (hd : d ≠ 0) (M : StructMatrix F) :
    let α₁' := M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄
    let β₁' := (M.β₁ + c * (M.β₂ + M.β₃) + c ^ 2 * M.β₄ - c * α₁') / d
    let α₂' := d * (M.α₂ + c * M.α₄)
    let β₂' := M.β₂ + c * M.β₄ - c * (M.α₂ + c * M.α₄)
    let α₃' := d * (M.α₃ + c * M.α₄)
    let β₃' := M.β₃ + c * M.β₄ - c * (M.α₃ + c * M.α₄)
    let α₄' := d ^ 2 * M.α₄
    let β₄' := d * (M.β₄ - c * M.α₄)
    M.changeBasis (gLower c d hd) = ⟨α₁', α₂', α₃', α₄', β₁', β₂', β₃', β₄'⟩ := by
  dsimp only
  rw [gLower]
  ext
  · rw [changeBasis_gl2Mk_α₁]
    simp only [one_mul, mul_one, zero_mul, sub_zero]; field_simp; ring
  · rw [changeBasis_gl2Mk_α₂]
    simp only [one_mul, mul_one, zero_mul, mul_zero, sub_zero]; field_simp; ring
  · rw [changeBasis_gl2Mk_α₃]
    simp only [one_mul, mul_one, zero_mul, mul_zero, sub_zero]; field_simp; ring
  · rw [changeBasis_gl2Mk_α₄]
    simp only [one_mul, zero_mul, mul_zero, sub_zero]; field_simp; ring
  · rw [changeBasis_gl2Mk_β₁]
    simp only [one_mul, mul_one, zero_mul, sub_zero]; field_simp; ring
  · rw [changeBasis_gl2Mk_β₂]
    simp only [one_mul, mul_one, zero_mul, mul_zero, sub_zero]; field_simp; ring
  · rw [changeBasis_gl2Mk_β₃]
    simp only [one_mul, mul_one, zero_mul, mul_zero, sub_zero]; field_simp; ring
  · rw [changeBasis_gl2Mk_β₄]
    simp only [one_mul, zero_mul, mul_zero, sub_zero]; field_simp; ring

end GLConstructors

section TraceForms

variable {F : Type*} [Field F]

/-- When `M.traceDet ≠ 0`, a unique basis change normalizes the right-multiplication trace form
`(rightTrace₁, rightTrace₂) = (tr R_{e₁}, tr R_{e₂})` to `(1, 0)` and the left-multiplication
trace form `(leftTrace₁, leftTrace₂) = (tr L_{e₁}, tr L_{e₂})` to `(0, 1)`. -/
theorem exists_rightTrace_1_0_leftTrace_0_1 {M : StructMatrix F} (hdet : M.traceDet ≠ 0) :
    ∃ g : GL (Fin 2) F,
      (M.changeBasis g).rightTrace₁ = 1 ∧
      (M.changeBasis g).rightTrace₂ = 0 ∧
      (M.changeBasis g).leftTrace₁ = 0 ∧
      (M.changeBasis g).leftTrace₂ = 1 := by
  have hdet' : M.rightTrace₁ * M.leftTrace₂ - M.rightTrace₂ * M.leftTrace₁ ≠ 0 := by
    rw [traceDet_def] at hdet
    intro h0
    apply hdet
    linear_combination -h0
  let h : GL (Fin 2) F := gl2Mk M.rightTrace₁ M.rightTrace₂ M.leftTrace₁ M.leftTrace₂ hdet'
  obtain ⟨h00, h01, h10, h11⟩ := TwoDimAlgebra.gl2_mul_inv_entries h
  simp only [h, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1] at h00 h01 h10 h11
  refine ⟨h⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [rightTrace₁_changeBasis]; linear_combination h00
  · rw [rightTrace₂_changeBasis]; linear_combination h01
  · rw [leftTrace₁_changeBasis]; linear_combination h10
  · rw [leftTrace₂_changeBasis]; linear_combination h11

/-- If `M` and `N` both have right-multiplication trace `(tr R_{e₁}, tr R_{e₂}) = (1, 0)` and
left-multiplication trace `(tr L_{e₁}, tr L_{e₂}) = (0, 1)`, then the only `g : GL (Fin 2) F`
satisfying `M.changeBasis g = N` is `g = 1`. -/
theorem gl_eq_one_of_rightTrace_1_0_leftTrace_0_1 {M N : StructMatrix F} {g : GL (Fin 2) F}
    (hr1M : M.rightTrace₁ = 1) (hr2M : M.rightTrace₂ = 0)
    (hl1M : M.leftTrace₁ = 0) (hl2M : M.leftTrace₂ = 1)
    (hr1N : N.rightTrace₁ = 1) (hr2N : N.rightTrace₂ = 0)
    (hl1N : N.leftTrace₁ = 0) (hl2N : N.leftTrace₂ = 1)
    (hg : M.changeBasis g = N) : g = 1 := by
  have hr1 := M.rightTrace₁_changeBasis g
  have hr2 := M.rightTrace₂_changeBasis g
  have hl1 := M.leftTrace₁_changeBasis g
  have hl2 := M.leftTrace₂_changeBasis g
  rw [hg, hr1N, hr1M, hr2M] at hr1
  rw [hg, hr2N, hr1M, hr2M] at hr2
  rw [hg, hl1N, hl1M, hl2M] at hl1
  rw [hg, hl2N, hl1M, hl2M] at hl2
  simp only [mul_one, mul_zero, add_zero, zero_add] at hr1 hr2 hl1 hl2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← hr1, ← hr2, ← hl1, ← hl2]

end TraceForms

section RankZeroInvariants

variable {F : Type*} [Field F]

private theorem gl_mulVec_ne_zero (h : GL (Fin 2) F) {x y : F} (hxy : x ≠ 0 ∨ y ≠ 0) :
    h 0 0 * x + h 0 1 * y ≠ 0 ∨ h 1 0 * x + h 1 1 * y ≠ 0 := by
  by_contra! hall
  rcases hall with ⟨h0, h1⟩
  have hdet := gl_det_ne_zero h
  rcases hxy with hx | hy
  · apply hdet
    have hlin : x * (h 0 0 * h 1 1 - h 0 1 * h 1 0) = 0 := by
      linear_combination h 1 1 * h0 - h 0 1 * h1
    exact (mul_eq_zero.mp hlin).resolve_left hx
  · apply hdet
    have hlin : y * (h 0 0 * h 1 1 - h 0 1 * h 1 0) = 0 := by
      linear_combination -h 1 0 * h0 + h 0 0 * h1
    exact (mul_eq_zero.mp hlin).resolve_left hy

/-- Determinant `det(v, v^2)` for `v = x e₁ + y e₂` in `M.Alg`. -/
def detV2 (M : StructMatrix F) (x y : F) : F :=
  x * (M.β₁ * x ^ 2 + (M.β₂ + M.β₃) * x * y + M.β₄ * y ^ 2) -
    y * (M.α₁ * x ^ 2 + (M.α₂ + M.α₃) * x * y + M.α₄ * y ^ 2)

theorem detV2_def (M : StructMatrix F) (x y : F) :
    detV2 M x y =
      x * (M.β₁ * x ^ 2 + (M.β₂ + M.β₃) * x * y + M.β₄ * y ^ 2) -
        y * (M.α₁ * x ^ 2 + (M.α₂ + M.α₃) * x * y + M.α₄ * y ^ 2) := by rfl

theorem detV2_eq_alg (M : StructMatrix F) (v : M.Alg) :
    detV2 M v.fst v.snd = v.fst * (v * v).snd - v.snd * (v * v).fst := by
  simp only [detV2_def, mul_fst, mul_snd]
  ring

/-- Structure-constant relations for a traceless algebra
(`leftTrace₁ = leftTrace₂ = rightTrace₁ = rightTrace₂ = 0`). -/
theorem traceless_entries {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    M.β₂ = -M.α₁ ∧ M.α₃ = -M.β₄ ∧ M.β₃ = -M.α₁ ∧ M.α₂ = -M.β₄ := by
  rw [leftTrace₁_def] at hl1
  rw [leftTrace₂_def] at hl2
  rw [rightTrace₁_def] at hr1
  rw [rightTrace₂_def] at hr2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hl1
  · linear_combination hl2
  · linear_combination hr1
  · linear_combination hr2

theorem detV2_eq_of_tr_zero {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) (x y : F) :
    detV2 M x y =
      M.β₁ * x ^ 3 - 3 * M.α₁ * x ^ 2 * y + 3 * M.β₄ * x * y ^ 2 - M.α₄ * y ^ 3 := by
  obtain ⟨hβ₂, hα₃, hβ₃, hα₂⟩ := traceless_entries hl1 hl2 hr1 hr2
  simp only [detV2_def, hβ₂, hα₃, hβ₃, hα₂]
  ring

theorem detV2_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) (x y : F) :
    detV2 (M.changeBasis g) x y * (g 0 0 * g 1 1 - g 0 1 * g 1 0) =
      detV2 M (g 0 0 * x + g 0 1 * y) (g 1 0 * x + g 1 1 * y) := by
  let e := (M.changeBasisAlgEquiv g).symm
  let w : (M.changeBasis g).Alg := ⟨x, y⟩
  have hew0 : (e w).fst = g 0 0 * x + g 0 1 * y :=
    M.changeBasisAlgEquiv_symm_apply_fst g w
  have hew1 : (e w).snd = g 1 0 * x + g 1 1 * y :=
    M.changeBasisAlgEquiv_symm_apply_snd g w
  have heww0 : (e w * e w).fst = g 0 0 * (w * w).fst + g 0 1 * (w * w).snd := by
    rw [← map_mul e w w]
    exact M.changeBasisAlgEquiv_symm_apply_fst g (w * w)
  have heww1 : (e w * e w).snd = g 1 0 * (w * w).fst + g 1 1 * (w * w).snd := by
    rw [← map_mul e w w]
    exact M.changeBasisAlgEquiv_symm_apply_snd g (w * w)
  have hLHS := detV2_eq_alg (M.changeBasis g) w
  have hRHS := detV2_eq_alg M (e w)
  rw [hew0, hew1, heww0, heww1] at hRHS
  rw [hLHS, hRHS]
  ring

/-- Quadratic invariant `-det(L_v)` for traceless algebras
(`leftTrace₁ = leftTrace₂ = rightTrace₁ = rightTrace₂ = 0`). -/
def qForm (M : StructMatrix F) (x y : F) : F :=
  (M.α₁ ^ 2 - M.β₁ * M.β₄) * x ^ 2 +
    (M.α₄ * M.β₁ - M.α₁ * M.β₄) * x * y +
    (M.β₄ ^ 2 - M.α₁ * M.α₄) * y ^ 2

theorem qForm_def (M : StructMatrix F) (x y : F) :
    qForm M x y =
      (M.α₁ ^ 2 - M.β₁ * M.β₄) * x ^ 2 +
        (M.α₄ * M.β₁ - M.α₁ * M.β₄) * x * y +
        (M.β₄ ^ 2 - M.α₁ * M.α₄) * y ^ 2 := by rfl

theorem mul_mul_self_eq_qForm_smul {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (v : M.Alg) : v * (v * v) = qForm M v.fst v.snd • v := by
  obtain ⟨hβ₂, hα₃, hβ₃, hα₂⟩ := traceless_entries hl1 hl2 hr1 hr2
  ext <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, qForm_def, hβ₂, hα₃, hβ₃, hα₂] <;> ring

theorem qForm_changeBasis {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (g : GL (Fin 2) F) (x y : F) :
    qForm (M.changeBasis g) x y =
      qForm M (g 0 0 * x + g 0 1 * y) (g 1 0 * x + g 1 1 * y) := by
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩
    simp [qForm_def]
  · obtain ⟨hl1g, hl2g, hr1g, hr2g⟩ :=
      (M.traces_eq_zero_iff_of_changeBasis g).mpr ⟨hl1, hl2, hr1, hr2⟩
    let e := (M.changeBasisAlgEquiv g).symm
    let w : (M.changeBasis g).Alg := ⟨x, y⟩
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hxy
      exact ⟨congrArg Alg.fst h0, congrArg Alg.snd h0⟩
    have hew_ne : e w ≠ 0 := by
      intro h0
      apply hw_ne
      exact e.injective (h0.trans (map_zero e).symm)
    have heq : qForm (M.changeBasis g) x y • e w = qForm M (e w).fst (e w).snd • e w := by
      calc qForm (M.changeBasis g) x y • e w
          = e (qForm (M.changeBasis g) w.fst w.snd • w) := by rw [map_smul]
        _ = e (w * (w * w)) := by rw [← mul_mul_self_eq_qForm_smul hl1g hl2g hr1g hr2g w]
        _ = e w * (e w * e w) := by rw [map_mul, map_mul]
        _ = qForm M (e w).fst (e w).snd • e w := mul_mul_self_eq_qForm_smul hl1 hl2 hr1 hr2 (e w)
    have hfst : qForm (M.changeBasis g) x y * (e w).fst =
        qForm M (e w).fst (e w).snd * (e w).fst := congrArg Alg.fst heq
    have hsnd : qForm (M.changeBasis g) x y * (e w).snd =
        qForm M (e w).fst (e w).snd * (e w).snd := congrArg Alg.snd heq
    have hew0 : (e w).fst = g 0 0 * x + g 0 1 * y := M.changeBasisAlgEquiv_symm_apply_fst g w
    have hew1 : (e w).snd = g 1 0 * x + g 1 1 * y := M.changeBasisAlgEquiv_symm_apply_snd g w
    rw [hew0, hew1] at hfst hsnd
    by_cases h0 : (e w).fst ≠ 0
    · rw [hew0] at h0
      exact mul_right_cancel₀ h0 hfst
    · have h1 : (e w).snd ≠ 0 := by
        intro h1'
        apply hew_ne
        ext
        · exact not_ne_iff.mp h0
        · exact h1'
      rw [hew1] at h1
      exact mul_right_cancel₀ h1 hsnd

/-- Invariant property that `det(v, v^2) ≠ 0` for all nonzero vectors `v`. -/
def NoNontrivDetV2 (M : StructMatrix F) : Prop :=
  ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → detV2 M x y ≠ 0

theorem noNontrivDetV2_iff (M : StructMatrix F) :
    NoNontrivDetV2 M ↔ ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → detV2 M x y ≠ 0 := by rfl

theorem noNontrivDetV2_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    NoNontrivDetV2 (M.changeBasis g) ↔ NoNontrivDetV2 M := by
  have fwd (h : GL (Fin 2) F) (N : StructMatrix F) (hn : NoNontrivDetV2 N) :
      NoNontrivDetV2 (N.changeBasis h) := by
    intro x y hxy hzero
    have hprod : detV2 (N.changeBasis h) x y * (h 0 0 * h 1 1 - h 0 1 * h 1 0) = 0 := by
      rw [hzero, zero_mul]
    rw [detV2_changeBasis h N x y] at hprod
    exact hn _ _ (gl_mulVec_ne_zero h hxy) hprod
  constructor
  · intro hg
    have h1 := fwd g⁻¹ (M.changeBasis g) hg
    rwa [changeBasis_mul, mul_inv_cancel, changeBasis_one] at h1
  · exact fwd g M

/-- Invariant property that `qForm M x y ≠ 0` for all `(x, y) ≠ (0, 0)`. -/
def NoNontrivQForm (M : StructMatrix F) : Prop :=
  ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → qForm M x y ≠ 0

theorem noNontrivQForm_iff (M : StructMatrix F) :
    NoNontrivQForm M ↔ ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → qForm M x y ≠ 0 := by rfl

theorem noNontrivQForm_changeBasis {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (g : GL (Fin 2) F) : NoNontrivQForm (M.changeBasis g) ↔ NoNontrivQForm M := by
  have fwd (h : GL (Fin 2) F) (N : StructMatrix F)
      (hl1N : N.leftTrace₁ = 0) (hl2N : N.leftTrace₂ = 0)
      (hr1N : N.rightTrace₁ = 0) (hr2N : N.rightTrace₂ = 0)
      (hn : NoNontrivQForm N) : NoNontrivQForm (N.changeBasis h) := by
    intro x y hxy hzero
    rw [qForm_changeBasis hl1N hl2N hr1N hr2N h x y] at hzero
    exact hn _ _ (gl_mulVec_ne_zero h hxy) hzero
  constructor
  · intro hg
    obtain ⟨hl1g, hl2g, hr1g, hr2g⟩ :=
      (M.traces_eq_zero_iff_of_changeBasis g).mpr ⟨hl1, hl2, hr1, hr2⟩
    have h1 := fwd g⁻¹ (M.changeBasis g) hl1g hl2g hr1g hr2g hg
    rwa [changeBasis_mul, mul_inv_cancel, changeBasis_one] at h1
  · exact fwd g M hl1 hl2 hr1 hr2

/-- Existence of a nonzero left annihilator in `M.Alg`. -/
def HasAnnihilator (M : StructMatrix F) : Prop :=
  ∃ v : M.Alg, v ≠ 0 ∧ ∀ w : M.Alg, v * w = 0

theorem hasAnnihilator_iff (M : StructMatrix F) :
    HasAnnihilator M ↔ ∃ v : M.Alg, v ≠ 0 ∧ ∀ w : M.Alg, v * w = 0 := by rfl

theorem hasAnnihilator_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    HasAnnihilator (M.changeBasis g) ↔ HasAnnihilator M := by
  let e := (M.changeBasisAlgEquiv g).symm
  constructor
  · rintro ⟨v, hv, hall⟩
    refine ⟨e v, fun h0 ↦ hv (EquivLike.injective e (h0.trans (map_zero e).symm)), fun w ↦ ?_⟩
    obtain ⟨u, rfl⟩ := EquivLike.surjective e w
    rw [← map_mul e, hall u, map_zero]
  · rintro ⟨v, hv, hall⟩
    refine ⟨e.symm v,
      fun h0 ↦ hv (EquivLike.injective e.symm (h0.trans (map_zero e.symm).symm)),
      fun w ↦ ?_⟩
    apply EquivLike.injective e
    rw [map_mul, e.apply_symm_apply, hall (e w), map_zero]

/-- Existence of a two-sided identity element in `M.Alg`. -/
def HasTwoSidedUnit (M : StructMatrix F) : Prop :=
  ∃ u : M.Alg, u ≠ 0 ∧ ∀ w : M.Alg, u * w = w ∧ w * u = w

theorem hasTwoSidedUnit_iff (M : StructMatrix F) :
    HasTwoSidedUnit M ↔ ∃ u : M.Alg, u ≠ 0 ∧ ∀ w : M.Alg, u * w = w ∧ w * u = w := by rfl

theorem hasTwoSidedUnit_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    HasTwoSidedUnit (M.changeBasis g) ↔ HasTwoSidedUnit M := by
  let e := (M.changeBasisAlgEquiv g).symm
  constructor
  · rintro ⟨u, hu, hunit⟩
    refine ⟨e u, fun h0 ↦ hu (EquivLike.injective e (h0.trans (map_zero e).symm)), fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := EquivLike.surjective e w
    exact ⟨by rw [← map_mul, (hunit v).1], by rw [← map_mul, (hunit v).2]⟩
  · rintro ⟨u, hu, hunit⟩
    refine ⟨e.symm u,
      fun h0 ↦ hu (EquivLike.injective e.symm (h0.trans (map_zero e.symm).symm)),
      fun w ↦ ?_⟩
    constructor
    · apply EquivLike.injective e
      rw [map_mul, e.apply_symm_apply, (hunit (e w)).1]
    · apply EquivLike.injective e
      rw [map_mul, e.apply_symm_apply, (hunit (e w)).2]

/-- Existence of a nonzero vector `v` with `det(v, v^2) = 0` and `v * v = 0`. -/
def HasRootSqZero (M : StructMatrix F) : Prop :=
  ∃ v : M.Alg, v ≠ 0 ∧ detV2 M v.fst v.snd = 0 ∧ v * v = 0

theorem hasRootSqZero_iff (M : StructMatrix F) :
    HasRootSqZero M ↔ ∃ v : M.Alg, v ≠ 0 ∧ detV2 M v.fst v.snd = 0 ∧ v * v = 0 := by rfl

theorem hasRootSqZero_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    HasRootSqZero (M.changeBasis g) ↔ HasRootSqZero M := by
  have fwd (h : GL (Fin 2) F) (N : StructMatrix F) (hn : HasRootSqZero N) :
      HasRootSqZero (N.changeBasis h) := by
    let eN := N.changeBasisAlgEquiv h
    rcases hn with ⟨v, hv, _, hsq⟩
    have hsq' : eN v * eN v = 0 := by rw [← map_mul, hsq, map_zero]
    refine ⟨eN v, fun h0 ↦ hv (EquivLike.injective eN (h0.trans (map_zero eN).symm)), ?_, hsq'⟩
    rw [detV2_eq_alg, hsq', zero_fst, zero_snd, mul_zero, mul_zero, sub_zero]
  constructor
  · intro hg
    have h1 := fwd g⁻¹ (M.changeBasis g) hg
    rwa [changeBasis_mul, mul_inv_cancel, changeBasis_one] at h1
  · exact fwd g M

/-- In a traceless algebra (`leftTrace₁ = leftTrace₂ = rightTrace₁ = rightTrace₂ = 0`), any vector
`v` with `det(v, v^2) ≠ 0` induces a basis `(v, v^2)` sending `M` to
`⟨0, q, q, α₄', 1, 0, 0, -q⟩` where `q = qForm M v.fst v.snd` and `α₄' ≠ 0` whenever
`NoNontrivDetV2 M`. -/
theorem changeBasis_of_basis_v_vsq {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (v : M.Alg) (hdet : detV2 M v.fst v.snd ≠ 0) :
    let q := qForm M v.fst v.snd
    let w := v * v
    let hdet' : v.fst * w.snd - w.fst * v.snd ≠ 0 := by
      rw [mul_comm w.fst v.snd, ← detV2_eq_alg]
      exact hdet
    let g := gl2Mk v.fst w.fst v.snd w.snd hdet'
    M.changeBasis g = ⟨0, q, q, (M.changeBasis g).α₄, 1, 0, 0, -q⟩ := by
  intro q w hdet' g
  let N := M.changeBasis g
  let e := (M.changeBasisAlgEquiv g).symm
  have he1 : e N.e₁ = v := by
    ext
    · rw [M.changeBasisAlgEquiv_symm_apply_fst g N.e₁, e₁_fst, e₁_snd, mul_one, mul_zero, add_zero]
      exact gl2Mk_0_0 v.fst w.fst v.snd w.snd hdet'
    · rw [M.changeBasisAlgEquiv_symm_apply_snd g N.e₁, e₁_fst, e₁_snd, mul_one, mul_zero, add_zero]
      exact gl2Mk_1_0 v.fst w.fst v.snd w.snd hdet'
  have he2 : e N.e₂ = w := by
    ext
    · rw [M.changeBasisAlgEquiv_symm_apply_fst g N.e₂, e₂_fst, e₂_snd, mul_zero, mul_one, zero_add]
      exact gl2Mk_0_1 v.fst w.fst v.snd w.snd hdet'
    · rw [M.changeBasisAlgEquiv_symm_apply_snd g N.e₂, e₂_fst, e₂_snd, mul_zero, mul_one, zero_add]
      exact gl2Mk_1_1 v.fst w.fst v.snd w.snd hdet'
  have hsq : N.e₁ * N.e₁ = N.e₂ := by
    apply EquivLike.injective e
    rw [map_mul, he1, he2]
  have hcube : N.e₁ * N.e₂ = q • N.e₁ := by
    apply EquivLike.injective e
    calc e (N.e₁ * N.e₂)
        = e N.e₁ * e N.e₂ := map_mul e _ _
      _ = v * w := by rw [he1, he2]
      _ = q • v := mul_mul_self_eq_qForm_smul hl1 hl2 hr1 hr2 v
      _ = q • e N.e₁ := by rw [he1]
      _ = e (q • N.e₁) := (map_smul e q _).symm
  have hNα₁ : N.α₁ = 0 := by
    have h := congrArg Alg.fst hsq
    simpa [e₁_mul_e₁] using h
  have hNβ₁ : N.β₁ = 1 := by
    have h := congrArg Alg.snd hsq
    simpa [e₁_mul_e₁] using h
  have hNα₂ : N.α₂ = q := by
    have h := congrArg Alg.fst hcube
    simpa [e₁_mul_e₂] using h
  have hNβ₂ : N.β₂ = 0 := by
    have h := congrArg Alg.snd hcube
    simpa [e₁_mul_e₂] using h
  obtain ⟨hl1N, hl2N, hr1N, hr2N⟩ :=
    (M.traces_eq_zero_iff_of_changeBasis g).mpr ⟨hl1, hl2, hr1, hr2⟩
  obtain ⟨_, hα₃, hβ₃, hα₂⟩ := traceless_entries hl1N hl2N hr1N hr2N
  have hNα₃ : N.α₃ = q := by rw [hα₃, ← hα₂, hNα₂]
  have hNβ₃ : N.β₃ = 0 := by rw [hβ₃, hNα₁, neg_zero]
  have hNβ₄ : N.β₄ = -q := by linear_combination hα₂ - hNα₂
  exact StructMatrix.ext hNα₁ hNα₂ hNα₃ rfl hNβ₁ hNβ₂ hNβ₃ hNβ₄

/-- Rescale `⟨0, q, q, a₄, 1, 0, 0, -q⟩` (`a₄ ≠ 0`, `q ≠ 0`) to
`⟨0, 1, 1, 1, a₄ ^ 2 / q ^ 3, 0, 0, -1⟩`. -/
theorem changeBasis_scale_A10_form (q a₄ : F) (hq : q ≠ 0) (ha₄ : a₄ ≠ 0) :
    let d1 : F := a₄ / q ^ 2
    let d2 : F := q⁻¹
    have hd : d1 * d2 - 0 * 0 ≠ 0 := by
      rw [mul_zero, sub_zero, mul_ne_zero_iff]
      exact ⟨div_ne_zero ha₄ (pow_ne_zero 2 hq), inv_ne_zero hq⟩
    (⟨0, q, q, a₄, 1, 0, 0, -q⟩ : StructMatrix F).changeBasis (gl2Mk d1 0 0 d2 hd) =
      ⟨0, 1, 1, 1, a₄ ^ 2 / q ^ 3, 0, 0, -1⟩ := by
  intro d1 d2 hd
  ext
  · rw [changeBasis_gl2Mk_α₁]; simp
  · rw [changeBasis_gl2Mk_α₂]; dsimp only [d1, d2]; simp only [zero_mul, mul_zero, sub_zero]
    field_simp [hq, ha₄]; ring
  · rw [changeBasis_gl2Mk_α₃]; dsimp only [d1, d2]; simp only [zero_mul, mul_zero, sub_zero]
    field_simp [hq, ha₄]; ring
  · rw [changeBasis_gl2Mk_α₄]; dsimp only [d1, d2]; simp only [zero_mul, mul_zero, sub_zero]
    field_simp [hq, ha₄]; ring
  · rw [changeBasis_gl2Mk_β₁]; dsimp only [d1, d2]; simp only [zero_mul, mul_zero, sub_zero]
    field_simp [hq, ha₄]; ring
  · rw [changeBasis_gl2Mk_β₂]; simp
  · rw [changeBasis_gl2Mk_β₃]; simp
  · rw [changeBasis_gl2Mk_β₄]; dsimp only [d1, d2]; simp only [zero_mul, mul_zero, sub_zero]
    field_simp [hq, ha₄]; ring

/-- Rescale `⟨0, 0, 0, a₄, 1, 0, 0, 0⟩` (`a₄ ≠ 0`) to `⟨0, 0, 0, 1, a₄ ^ 2, 0, 0, 0⟩`. -/
theorem changeBasis_scale_A11_form (a₄ : F) (ha₄ : a₄ ≠ 0) :
    have hd : a₄ * (1 : F) - 0 * 0 ≠ 0 := by simpa using ha₄
    (⟨0, 0, 0, a₄, 1, 0, 0, 0⟩ : StructMatrix F).changeBasis (gl2Mk a₄ 0 0 1 hd) =
      ⟨0, 0, 0, 1, a₄ ^ 2, 0, 0, 0⟩ := by
  intro hd
  ext
  · rw [changeBasis_gl2Mk_α₁]; simp
  · rw [changeBasis_gl2Mk_α₂]; simp
  · rw [changeBasis_gl2Mk_α₃]; simp
  · rw [changeBasis_gl2Mk_α₄]; simp only [mul_one, one_mul, zero_mul, mul_zero, sub_zero]
    field_simp [ha₄]; ring
  · rw [changeBasis_gl2Mk_β₁]; simp only [mul_one, one_mul, zero_mul, mul_zero, sub_zero]
    field_simp [ha₄]; ring
  · rw [changeBasis_gl2Mk_β₂]; simp
  · rw [changeBasis_gl2Mk_β₃]; simp
  · rw [changeBasis_gl2Mk_β₄]; simp

end RankZeroInvariants

end Papers.arxiv_2307_09927
