module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bin Chen and Yu Han, "Contractibility of the solution sets for set optimization problems",
arXiv:2311.15185 (v1), https://arxiv.org/abs/2311.15185v1. Original paper copyright (c) 2023
Bin Chen and Yu Han, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2311_15185/README.md. -/

public import Papers.arxiv_2311_15185.Preliminaries

/-!
# Contractibility of Lower Minimal and Weak Lower Minimal Solution Sets

Nonlinear scalarization and contractibility for `Papers.arxiv_2311_15185.lMinimalSolSet` and
`Papers.arxiv_2311_15185.lWeakMinimalSolSet` with respect to a regular proper cone `C` in a real
normed space:
pointwise, set, and lower-order scalarizations (`lPointScalarize`, `lSetScalarize`,
`lOrderScalarize`, `lObjScalarize`), sublinearity, monotonicity, sublevels, finiteness, attainment,
strict quasi-convexlikeness, joint continuity on `K ×ˢ K`, and contractibility on compact
starshaped domains.

## Main declarations

- `Papers.arxiv_2311_15185.lPointScalarize`, `Papers.arxiv_2311_15185.lSetScalarize`,
  `Papers.arxiv_2311_15185.lOrderScalarize`,
  `Papers.arxiv_2311_15185.lObjScalarize`, `Papers.arxiv_2311_15185.isLeast_lPointScalarize`,
  `Papers.arxiv_2311_15185.lPointScalarize_le_iff`,
  `Papers.arxiv_2311_15185.lPointScalarize_lt_iff`,
  `Papers.arxiv_2311_15185.lPointScalarize_smul`,
  `Papers.arxiv_2311_15185.lPointScalarize_add_le`,
  `Papers.arxiv_2311_15185.lPointScalarize_mono_of_sub_mem`,
  `Papers.arxiv_2311_15185.lPointScalarize_strictMono_of_sub_mem_interior`.
- `Papers.arxiv_2311_15185.lSetScalarize_lt_iff`,
  `Papers.arxiv_2311_15185.lSetScalarize_le_iff`,
  `Papers.arxiv_2311_15185.lSetScalarize_ne_top`,
  `Papers.arxiv_2311_15185.lSetScalarize_ne_bot`,
  `Papers.arxiv_2311_15185.lOrderScalarize_ne_top`,
  `Papers.arxiv_2311_15185.lOrderScalarize_ne_bot`,
  `Papers.arxiv_2311_15185.exists_mem_lSetScalarize_eq`,
  `Papers.arxiv_2311_15185.exists_mem_lOrderScalarize_eq`,
  `Papers.arxiv_2311_15185.lOrderScalarize_self`,
  `Papers.arxiv_2311_15185.lOrderScalarize_lt_left_of_setLtL`,
  `Papers.arxiv_2311_15185.lOrderScalarize_nonneg_of_not_setLtL`.
- `Papers.arxiv_2311_15185.exists_lt_combo_lObjScalarize_toReal`,
  `Papers.arxiv_2311_15185.exists_lt_combo_lObjScalarize`,
  `Papers.arxiv_2311_15185.continuousOn_lObjScalarize_toReal`,
  `Papers.arxiv_2311_15185.continuousOn_lObjScalarize`,
  `Papers.arxiv_2311_15185.isContractibleSet_lWeakMinimalSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_lMinimalSolSet`.
- `Papers.arxiv_2311_15185.lNonnegRayCone`, `Papers.arxiv_2311_15185.literalLPointSet`,
  `Papers.arxiv_2311_15185.not_exists_isLeast_literalLPointSet`,
  `Papers.arxiv_2311_15185.literalLSetScalarize`,
  `Papers.arxiv_2311_15185.literalLSetScalarize_eq_bot`,
  `Papers.arxiv_2311_15185.not_strictMono_literalLSetScalarize`.

## Source correspondence

Section 3 of `main.tex` (`arXiv:2311.15185v1`, lines 307–431):
- Lines 311–325 & : `lPointScalarize`, `lSetScalarize`, `lOrderScalarize`,
  `lObjScalarize`, `isLeast_lPointScalarize`, `lPointScalarize_smul`, `lPointScalarize_add_le`,
  `lPointScalarize_mono_of_sub_mem`, `lPointScalarize_strictMono_of_sub_mem_interior`.
- Hernández–Rodríguez-Marín (*J. Math. Anal. Appl.* 325 (2007), 1–18): `lSetScalarize_lt_iff`,
  `lSetScalarize_le_iff`, `lSetScalarize_ne_top`, `lSetScalarize_ne_bot`, `lOrderScalarize_ne_top`,
  `lOrderScalarize_ne_bot`, `exists_mem_lSetScalarize_eq`, `exists_mem_lOrderScalarize_eq`,
  `lOrderScalarize_self`, `lOrderScalarize_lt_left_of_setLtL`,
  `lOrderScalarize_nonneg_of_not_setLtL`.
- , , : `exists_lt_combo_lObjScalarize_toReal`,
  `exists_lt_combo_lObjScalarize`, `continuousOn_lObjScalarize_toReal`,
  `continuousOn_lObjScalarize`, `isContractibleSet_lWeakMinimalSolSet`,
  `isContractibleSet_lMinimalSolSet`.

## Formalization Notes

In `arXiv:2311.15185v1`, Section 3, lines 312 and 316 write `{t ∈ ℝ : y ∈ t e + a + C}` and
`{t ∈ ℝ : y ∈ t e + A + C}` rather than `{t ∈ ℝ : y ∈ -t e + a + C}` and
`{t ∈ ℝ : y ∈ -t e + A + C}` as in Göpfert–Riahi–Tammer–Zălinescu (*Variational Methods in
Partially Ordered Spaces*, 2003) and Hernández–Rodríguez-Marín (*J. Math. Anal. Appl.* 325 (2007),
1–18, Definitions 2.2 and 3.1). With `+ t e`, on `Y = ℝ`, `C = [0, ∞)` (`lNonnegRayCone`), and
`e = 1`, `literalLPointSet lNonnegRayCone 1 a y` has no least element
(`not_exists_isLeast_literalLPointSet`), `literalLSetScalarize lNonnegRayCone 1 A y = ⊥` for every
nonempty `A` (`literalLSetScalarize_eq_bot`), and strict monotonicity fails
(`not_strictMono_literalLSetScalarize`). All Section 3 results hold under the `-t • e` convention.-/

@[expose] public section
open scoped Pointwise Topology unitInterval
namespace Papers.arxiv_2311_15185

/-! ### Lower nonlinear scalarizing functions -/
section ScalarizationDefs
variable {X Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
/-- Pointwise Gerstewitz function `ϕ_{e,a}(y) = inf {t ∈ ℝ | y ∈ {-t • e} + {a} + C}`. -/
noncomputable def lPointScalarize (C : ProperCone ℝ Y) (e a y : Y) : ℝ :=
  sInf {t : ℝ | y ∈ {-(t • e)} + {a} + (C : Set Y)}
lemma lPointScalarize_def (C : ProperCone ℝ Y) (e a y : Y) :
    lPointScalarize C e a y = sInf {t : ℝ | y ∈ {-(t • e)} + {a} + (C : Set Y)} := rfl
/-- Set-indexed scalarization `ϕ_{e,A}(y) = inf {r ∈ ℝ | y ∈ {-r • e} + A + C}` in `EReal`. -/
noncomputable def lSetScalarize (C : ProperCone ℝ Y) (e : Y) (A : Set Y) (y : Y) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | y ∈ {-(r • e)} + A + (C : Set Y)})
lemma lSetScalarize_def (C : ProperCone ℝ Y) (e : Y) (A : Set Y) (y : Y) :
    lSetScalarize C e A y =
      sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | y ∈ {-(r • e)} + A + (C : Set Y)}) := rfl
/-- Lower set-less scalarizing function `G_e(A, B) = sup_{b ∈ B} ϕ_{e, A}(b)` in `EReal`. -/
noncomputable def lOrderScalarize (C : ProperCone ℝ Y) (e : Y) (A B : Set Y) : EReal :=
  sSup (lSetScalarize C e A '' B)
lemma lOrderScalarize_def (C : ProperCone ℝ Y) (e : Y) (A B : Set Y) :
    lOrderScalarize C e A B = sSup (lSetScalarize C e A '' B) := rfl
/-- Objective scalarizing function `ξ(x, y) = G_e(F(x), F(y))` in `EReal`. -/
noncomputable def lObjScalarize (C : ProperCone ℝ Y) (e : Y) (F : X → Set Y) (x y : X) : EReal :=
  lOrderScalarize C e (F x) (F y)
lemma lObjScalarize_def (C : ProperCone ℝ Y) (e : Y) (F : X → Set Y) (x y : X) :
    lObjScalarize C e F x y = lOrderScalarize C e (F x) (F y) := rfl
end ScalarizationDefs
section TranslateHelpers
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
private lemma mem_neg_smul_singleton_add_iff {S : Set Y} {r : ℝ} {e y : Y} :
    y ∈ {-(r • e)} + S ↔ r • e + y ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_add.mpr ⟨-(r • e), rfl, r • e + y, h, by abel⟩⟩
  rcases Set.mem_add.mp h with ⟨u, hu, s, hs, rfl⟩
  rw [Set.mem_singleton_iff.mp hu]; simpa [add_assoc] using hs
private lemma mem_neg_smul_add_set_iff {A S : Set Y} {r : ℝ} {e y : Y} :
    y ∈ {-(r • e)} + A + S ↔ r • e + y ∈ A + S := by
  rw [add_assoc, mem_neg_smul_singleton_add_iff]
private lemma mem_neg_smul_add_singleton_iff {S : Set Y} {t : ℝ} {e a y : Y} :
    y ∈ {-(t • e)} + {a} + S ↔ t • e + y - a ∈ S := by
  rw [mem_neg_smul_add_set_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_add.mpr ⟨a, rfl, t • e + y - a, h, by abel⟩⟩
  rcases Set.mem_add.mp h with ⟨u, hu, s, hs, hsum⟩
  rw [Set.mem_singleton_iff.mp hu] at hsum; rwa [← hsum, add_sub_cancel_left]
end TranslateHelpers

/-! ### Attainment and properties of the pointwise Gerstewitz functional -/
section PointwiseScalarization
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
private lemma smul_mem_interior_of_pos {C : ProperCone ℝ Y} {t : ℝ} (ht : 0 < t)
    {e : Y} (he : e ∈ interior (C : Set Y)) : t • e ∈ interior (C : Set Y) := by
  let φ : Y ≃ₜ Y := Homeomorph.smulOfNeZero t ht.ne'
  refine interior_mono ?_ (by rw [← φ.image_interior]; exact ⟨e, he, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem hz ht.le
private lemma exists_pos_norm_smul_lt {ε : ℝ} (hε : 0 < ε) (e : Y) :
    ∃ δ > (0 : ℝ), ‖δ • e‖ < ε := by
  let δ : ℝ := ε / (2 * (‖e‖ + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hδ.le]
  have hden : 0 < ‖e‖ + 1 := by positivity
  calc
    δ * ‖e‖ ≤ δ * (‖e‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ < ε := half_lt_self hε
private lemma exists_smul_add_mem_interior_cone {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) (z : Y) :
    ∃ t > (0 : ℝ), t • e + z ∈ interior (C : Set Y) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior e he
  let t : ℝ := 2 * ‖z‖ / r + 1
  have ht : 0 < t := by positivity
  have hmem : e + t⁻¹ • z ∈ interior (C : Set Y) := hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht]
    have htr : t * r = 2 * ‖z‖ + r := by dsimp [t]; field_simp
    linarith [norm_nonneg z])
  have hscaled := smul_mem_interior_of_pos ht hmem
  exact ⟨t, ht, by rwa [smul_add, smul_inv_smul₀ ht.ne'] at hscaled⟩

/-- In a nontrivial real normed space, for a regular proper cone `C` and `e ∈ interior C`,
`lPointScalarize C e a y` is the least element of `{t : ℝ | y ∈ {-(t • e)} + {a} + C}`. -/
theorem isLeast_lPointScalarize [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) (a y : Y) :
    IsLeast {t : ℝ | y ∈ {-(t • e)} + {a} + (C : Set Y)} (lPointScalarize C e a y) := by
  let S : Set ℝ := {t : ℝ | y ∈ {-(t • e)} + {a} + (C : Set Y)}
  have hS_eq : S = {t : ℝ | t • e + y - a ∈ C} := by ext t; exact mem_neg_smul_add_singleton_iff
  have hclosed : IsClosed S := by
    rw [hS_eq]; exact C.isClosed.preimage
      (((continuous_id.smul continuous_const).add continuous_const).sub continuous_const)
  have hne : S.Nonempty := by
    obtain ⟨t, _, ht⟩ := exists_smul_add_mem_interior_cone he (y - a)
    exact ⟨t, by rw [hS_eq, Set.mem_ofPred_eq, add_sub_assoc]; exact interior_subset ht⟩
  have hbdd : BddBelow S := by
    obtain ⟨f, hf⟩ := (isConeBase_dualBase hC he).1
    obtain ⟨hfC, hfe⟩ := mem_dualBase_iff.mp hf
    refine ⟨f a - f y, fun t ht ↦ ?_⟩
    rw [hS_eq, Set.mem_ofPred_eq] at ht
    have h0 : 0 ≤ f (t • e + y - a) := ProperCone.mem_strongDual.mp hfC ht
    rw [map_sub, map_add, map_smul, smul_eq_mul, hfe, mul_one] at h0; linarith
  rw [lPointScalarize_def]; exact ⟨hclosed.csInf_mem hne hbdd, fun t ht ↦ csInf_le hbdd ht⟩

private lemma lPointScalarize_mem_cone [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) (a y : Y) :
    lPointScalarize C e a y • e + y - a ∈ C :=
  mem_neg_smul_add_singleton_iff.mp (Set.mem_ofPred_eq.mp (isLeast_lPointScalarize hC he a y).1)
/-- Sublevel characterization: `lPointScalarize C e a y ≤ t ↔ y ∈ {-(t • e)} + {a} + C`. -/
theorem lPointScalarize_le_iff [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y} (hC : C.IsRegular)
    (he : e ∈ interior (C : Set Y)) {a y : Y} {t : ℝ} :
    lPointScalarize C e a y ≤ t ↔ y ∈ {-(t • e)} + {a} + (C : Set Y) := by
  refine ⟨fun hle ↦ mem_neg_smul_add_singleton_iff.mpr ?_,
    fun ht ↦ (isLeast_lPointScalarize hC he a y).2 ht⟩
  rw [show t • e + y - a =
    (lPointScalarize C e a y • e + y - a) + (t - lPointScalarize C e a y) • e by module]
  exact C.add_mem (lPointScalarize_mem_cone hC he a y)
    (C.smul_mem (interior_subset he) (sub_nonneg.mpr hle))
/-- Strict sublevel characterization:
`lPointScalarize C e a y < t ↔ y ∈ {-(t • e)} + {a} + interior C`. -/
theorem lPointScalarize_lt_iff [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y} (hC : C.IsRegular)
    (he : e ∈ interior (C : Set Y)) {a y : Y} {t : ℝ} :
    lPointScalarize C e a y < t ↔ y ∈ {-(t • e)} + {a} + interior (C : Set Y) := by
  rw [mem_neg_smul_add_singleton_iff]; refine ⟨fun hlt ↦ ?_, fun hint ↦ ?_⟩
  · rw [show t • e + y - a =
      (lPointScalarize C e a y • e + y - a) + (t - lPointScalarize C e a y) • e by module]
    exact add_interior_subset_interior (Set.add_mem_add (lPointScalarize_mem_cone hC he a y)
      (smul_mem_interior_of_pos (sub_pos.mpr hlt) he))
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨δ, hδ, hδ_norm⟩ := exists_pos_norm_smul_lt hr e
    have hsub : (t - δ) • e + y - a ∈ C := hball (by
      rw [show (t - δ) • e + y - a = (t • e + y - a) - δ • e by module,
        Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hδ_norm)
    linarith [(lPointScalarize_le_iff hC he).mpr (mem_neg_smul_add_singleton_iff.mpr hsub)]
/-- Nonnegative homogeneity: for `0 ≤ r`,
`lPointScalarize C e (r • a) (r • y) = r * lPointScalarize C e a y`. -/
theorem lPointScalarize_smul [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y} (hC : C.IsRegular)
    (he : e ∈ interior (C : Set Y)) {r : ℝ} (hr : 0 ≤ r) (a y : Y) :
    lPointScalarize C e (r • a) (r • y) = r * lPointScalarize C e a y := by
  refine le_antisymm ?_ ?_
  · rw [lPointScalarize_le_iff hC he, mem_neg_smul_add_singleton_iff]
    have hsmul := C.smul_mem (lPointScalarize_mem_cone hC he a y) hr
    rwa [smul_sub, smul_add, smul_smul] at hsmul
  · rcases hr.eq_or_lt with rfl | hr_pos
    · rw [zero_smul, zero_smul, zero_mul]; by_contra! hneg
      have hmem : lPointScalarize C e 0 0 • e ∈ C := by
        simpa using lPointScalarize_mem_cone hC he 0 0
      have h0 : (0 : Y) ∈ interior (C : Set Y) := by
        simpa [neg_smul] using add_interior_subset_interior
          (Set.add_mem_add hmem (smul_mem_interior_of_pos (neg_pos.mpr hneg) he))
      exact zero_notMem_interior_of_isRegular hC h0
    · have hsmul := C.smul_mem (lPointScalarize_mem_cone hC he (r • a) (r • y))
        (inv_nonneg.mpr hr_pos.le)
      rw [smul_sub, smul_add, smul_smul, inv_smul_smul₀ hr_pos.ne',
        inv_smul_smul₀ hr_pos.ne'] at hsmul
      exact (le_inv_mul_iff₀ hr_pos).mp
        ((lPointScalarize_le_iff hC he).mpr (mem_neg_smul_add_singleton_iff.mpr hsmul))

/-- Joint subadditivity of `lPointScalarize`. -/
theorem lPointScalarize_add_le [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) (a₁ a₂ y₁ y₂ : Y) :
    lPointScalarize C e (a₁ + a₂) (y₁ + y₂) ≤
      lPointScalarize C e a₁ y₁ + lPointScalarize C e a₂ y₂ := by
  rw [lPointScalarize_le_iff hC he, mem_neg_smul_add_singleton_iff,
    show (lPointScalarize C e a₁ y₁ + lPointScalarize C e a₂ y₂) • e + (y₁ + y₂) - (a₁ + a₂) =
      (lPointScalarize C e a₁ y₁ • e + y₁ - a₁) + (lPointScalarize C e a₂ y₂ • e + y₂ - a₂)
      by module]
  exact C.add_mem (lPointScalarize_mem_cone hC he a₁ y₁) (lPointScalarize_mem_cone hC he a₂ y₂)
/-- Monotonicity of `lPointScalarize` in the reference point when `a₂ - a₁ ∈ C`. -/
theorem lPointScalarize_mono_of_sub_mem [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {a₁ a₂ : Y} (ha : a₂ - a₁ ∈ C) (y : Y) :
    lPointScalarize C e a₁ y ≤ lPointScalarize C e a₂ y := by
  rw [lPointScalarize_le_iff hC he, mem_neg_smul_add_singleton_iff, show
    lPointScalarize C e a₂ y • e + y - a₁ = (lPointScalarize C e a₂ y • e + y - a₂) + (a₂ - a₁)
    by abel]
  exact C.add_mem (lPointScalarize_mem_cone hC he a₂ y) ha
/-- Strict monotonicity of `lPointScalarize` in the reference point when `a₂ - a₁ ∈ interior C`. -/
theorem lPointScalarize_strictMono_of_sub_mem_interior [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {a₁ a₂ : Y}
    (ha : a₂ - a₁ ∈ interior (C : Set Y)) (y : Y) :
    lPointScalarize C e a₁ y < lPointScalarize C e a₂ y := by
  rw [lPointScalarize_lt_iff hC he, mem_neg_smul_add_singleton_iff, show
    lPointScalarize C e a₂ y • e + y - a₁ = (lPointScalarize C e a₂ y • e + y - a₂) + (a₂ - a₁)
    by abel]
  exact add_interior_subset_interior (Set.add_mem_add (lPointScalarize_mem_cone hC he a₂ y) ha)
end PointwiseScalarization

/-! ### Sublevel characterizations, finiteness, attainment, and order properties -/

section SetAndOrderScalarization
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma lSetScalarize_le_of_mem {C : ProperCone ℝ Y} {e : Y} {A : Set Y} {y : Y} {r : ℝ}
    (hr : r • e + y ∈ A + (C : Set Y)) : lSetScalarize C e A y ≤ (r : EReal) := by
  rw [lSetScalarize_def]; exact sInf_le ⟨r, mem_neg_smul_add_set_iff.mpr hr, rfl⟩
private lemma lSetScalarize_le_lPointScalarize [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {A : Set Y} {a : Y} (ha : a ∈ A) (y : Y) :
    lSetScalarize C e A y ≤ (lPointScalarize C e a y : EReal) :=
  lSetScalarize_le_of_mem (Set.mem_add.mpr ⟨a, ha, lPointScalarize C e a y • e + y - a,
    lPointScalarize_mem_cone hC he a y, by abel⟩)

/-- Strict sublevel characterization: for `e ∈ interior C`,
`lSetScalarize C e A y < (r : EReal) ↔ y ∈ {-(r • e)} + A + interior C`. -/
theorem lSetScalarize_lt_iff {C : ProperCone ℝ Y} {e : Y} (he : e ∈ interior (C : Set Y))
    {A : Set Y} {y : Y} {r : ℝ} :
    lSetScalarize C e A y < (r : EReal) ↔ y ∈ {-(r • e)} + A + interior (C : Set Y) := by
  rw [lSetScalarize_def, sInf_lt_iff, mem_neg_smul_add_set_iff]; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hlt⟩; rw [EReal.coe_lt_coe_iff] at hlt
    rcases Set.mem_add.mp (mem_neg_smul_add_set_iff.mp (Set.mem_ofPred_eq.mp hs)) with
      ⟨a, ha, c, hc, hac⟩
    refine Set.mem_add.mpr ⟨a, ha, c + (r - s) • e, add_interior_subset_interior
      (Set.add_mem_add hc (smul_mem_interior_of_pos (sub_pos.mpr hlt) he)), ?_⟩
    calc
      a + (c + (r - s) • e) = (a + c) + (r - s) • e := (add_assoc a c _).symm
      _ = r • e + y := by rw [hac]; module
  · rcases Set.mem_add.mp h with ⟨a, ha, u, hu, hau⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    obtain ⟨δ, hδ, hδ_norm⟩ := exists_pos_norm_smul_lt hε e
    have huδ : u - δ • e ∈ C := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hδ_norm)
    refine ⟨((r - δ : ℝ) : EReal), ⟨r - δ, mem_neg_smul_add_set_iff.mpr ?_, rfl⟩,
      EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    refine Set.mem_add.mpr ⟨a, ha, u - δ • e, huδ, ?_⟩
    calc
      a + (u - δ • e) = (a + u) - δ • e := by abel
      _ = (r - δ) • e + y := by rw [hau]; module
/-- Closed sublevel characterization: for `e ∈ interior C`,
`lSetScalarize C e A y ≤ (r : EReal) ↔ y ∈ {-(r • e)} + closure (A + C)`. -/
theorem lSetScalarize_le_iff {C : ProperCone ℝ Y} {e : Y} (he : e ∈ interior (C : Set Y))
    {A : Set Y} {y : Y} {r : ℝ} :
    lSetScalarize C e A y ≤ (r : EReal) ↔ y ∈ {-(r • e)} + closure (A + (C : Set Y)) := by
  rw [mem_neg_smul_singleton_add_iff]
  refine ⟨fun hle ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hcl ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ_norm⟩ := exists_pos_norm_smul_lt hε e
    have hlt : lSetScalarize C e A y < ((r + δ : ℝ) : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    refine ⟨(r + δ) • e + y, Set.add_subset_add_left interior_subset
      (mem_neg_smul_add_set_iff.mp ((lSetScalarize_lt_iff he).mp hlt)), ?_⟩
    rw [dist_eq_norm, show (r • e + y) - ((r + δ) • e + y) = -(δ • e) by module, norm_neg]
    exact hδ_norm
  · by_contra! hgt
    obtain ⟨s, hrs, hslt⟩ := EReal.exists_between_coe_real hgt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp
      (smul_mem_interior_of_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hrs)) he))
    obtain ⟨w, hwAC, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
    rcases Set.mem_add.mp hwAC with ⟨a, ha, c₁, hc₁, rfl⟩
    have hc₂ : (s - r) • e + (r • e + y - (a + c₁)) ∈ C := hball (by
      rw [Metric.mem_ball, dist_self_add_left]; rwa [dist_eq_norm] at hdist)
    exact hslt.not_ge (lSetScalarize_le_of_mem (Set.mem_add.mpr ⟨a, ha,
      c₁ + ((s - r) • e + (r • e + y - (a + c₁))), C.add_mem hc₁ hc₂, by module⟩))
/-- For `e ∈ interior C` and nonempty `A ⊆ Y`, `lSetScalarize C e A y ≠ ⊤`. -/
theorem lSetScalarize_ne_top {C : ProperCone ℝ Y} {e : Y} (he : e ∈ interior (C : Set Y))
    {A : Set Y} (hA : A.Nonempty) (y : Y) : lSetScalarize C e A y ≠ ⊤ := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨t, _, ht⟩ := exists_smul_add_mem_interior_cone he (y - a)
  exact ((lSetScalarize_le_of_mem (Set.mem_add.mpr ⟨a, ha, t • e + (y - a),
    interior_subset ht, by abel⟩)).trans_lt (EReal.coe_lt_top t)).ne
/-- For `e ∈ interior C` and `C`-proper `A ⊆ Y`, `lSetScalarize C e A y ≠ ⊥`. -/
theorem lSetScalarize_ne_bot {C : ProperCone ℝ Y} {e : Y} (he : e ∈ interior (C : Set Y))
    {A : Set Y} (hA : IsConeProper C A) (y : Y) : lSetScalarize C e A y ≠ ⊥ := by
  obtain ⟨z₀, hz₀⟩ := Set.nonempty_compl.mpr (isConeProper_iff.mp hA)
  obtain ⟨t, _, ht⟩ := exists_smul_add_mem_interior_cone he (z₀ - y)
  have hlb : ((-t : ℝ) : EReal) ≤ lSetScalarize C e A y := by
    rw [lSetScalarize_def]; refine le_sInf ?_
    rintro _ ⟨r, hr, rfl⟩; rw [EReal.coe_le_coe_iff]; by_contra! hlt
    rcases Set.mem_add.mp (mem_neg_smul_add_set_iff.mp (Set.mem_ofPred_eq.mp hr)) with
      ⟨a, ha, c₁, hc₁, hac⟩
    refine hz₀ (Set.mem_add.mpr ⟨a, ha, c₁ + (-t - r) • e + (t • e + (z₀ - y)), C.add_mem
      (C.add_mem hc₁ (C.smul_mem (interior_subset he) (by linarith))) (interior_subset ht), ?_⟩)
    calc
      a + (c₁ + (-t - r) • e + (t • e + (z₀ - y)))
        = (a + c₁) + (-t - r) • e + (t • e + (z₀ - y)) := by abel
      _ = z₀ := by rw [hac]; module
  exact fun hbot ↦ EReal.coe_ne_bot (-t) (eq_bot_iff.mpr (hbot ▸ hlb))
private lemma lOrderScalarize_le_of_isConeBounded {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) {A B : Set Y} (hAne : A.Nonempty) (hBbdd : IsConeBounded C B) :
    ∃ M : ℝ, lOrderScalarize C e A B ≤ (M : EReal) := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  obtain ⟨t, ht, hBt⟩ := isConeBounded_iff.mp hBbdd (Metric.ball (0 : Y) r)
    (Metric.ball_mem_nhds 0 hr)
  obtain ⟨s, _, hs⟩ := exists_smul_add_mem_interior_cone he (-a₀)
  refine ⟨s + t, ?_⟩; rw [lOrderScalarize_def]; refine sSup_le ?_
  rintro _ ⟨b, hb, rfl⟩
  rcases Set.mem_add.mp (hBt hb) with ⟨w, hw, c₁, hc₁, rfl⟩
  rcases Set.mem_smul_set.mp hw with ⟨u, hu, rfl⟩
  have heu : e + u ∈ C := hball (by
    rw [Metric.mem_ball, dist_self_add_left]; simpa [Metric.mem_ball] using hu)
  exact lSetScalarize_le_of_mem (Set.mem_add.mpr ⟨a₀, ha₀, (s • e + -a₀) + t • (e + u) + c₁,
    C.add_mem (C.add_mem (interior_subset hs) (C.smul_mem heu ht.le)) hc₁, by module⟩)
private lemma lOrderScalarize_ne_bot_of_isConeProper {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) {A B : Set Y} (hAprop : IsConeProper C A) (hBne : B.Nonempty) :
    lOrderScalarize C e A B ≠ ⊥ := by
  obtain ⟨b, hb⟩ := hBne
  have hle : lSetScalarize C e A b ≤ lOrderScalarize C e A B := by
    rw [lOrderScalarize_def]; exact le_sSup ⟨b, hb, rfl⟩
  exact fun hbot ↦ lSetScalarize_ne_bot he hAprop b (eq_bot_iff.mpr (hbot ▸ hle))
/-- For `e ∈ interior C`, nonempty `A`, and `C`-compact `B`, `lOrderScalarize C e A B ≠ ⊤`. -/
theorem lOrderScalarize_ne_top {C : ProperCone ℝ Y} {e : Y} (he : e ∈ interior (C : Set Y))
    {A B : Set Y} (hAne : A.Nonempty) (hBcomp : IsConeCompact C B) :
    lOrderScalarize C e A B ≠ ⊤ := by
  obtain ⟨M, hM⟩ := lOrderScalarize_le_of_isConeBounded he hAne hBcomp.isConeBounded
  exact (hM.trans_lt (EReal.coe_lt_top M)).ne
/-- In a nontrivial real normed space, for regular `C`, `e ∈ interior C`, `C`-compact `A ⊆ Y`, and
nonempty `B ⊆ Y`, `lOrderScalarize C e A B ≠ ⊥`. -/
theorem lOrderScalarize_ne_bot [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y} (hC : C.IsRegular)
    (he : e ∈ interior (C : Set Y)) {A B : Set Y} (hAcomp : IsConeCompact C A) (hBne : B.Nonempty) :
    lOrderScalarize C e A B ≠ ⊥ :=
  lOrderScalarize_ne_bot_of_isConeProper he (hAcomp.isConeBounded.isConeProper hC) hBne
/-- Attainment for `lSetScalarize` on nonempty `C`-compact sets. -/
theorem exists_mem_lSetScalarize_eq [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y} (hC : C.IsRegular)
    (he : e ∈ interior (C : Set Y)) {A : Set Y} (hAne : A.Nonempty) (hAcomp : IsConeCompact C A)
    (y : Y) : ∃ a₀ ∈ A, lSetScalarize C e A y = (lPointScalarize C e a₀ y : EReal) := by
  let α : ℝ := (lSetScalarize C e A y).toReal
  have hα : (α : EReal) = lSetScalarize C e A y := EReal.coe_toReal (lSetScalarize_ne_top he hAne y)
    (lSetScalarize_ne_bot he (hAcomp.isConeBounded.isConeProper hC) y)
  have hmem_cl := (lSetScalarize_le_iff he).mp hα.symm.le
  rw [mem_neg_smul_singleton_add_iff, (isConeClosed_iff.mp hAcomp.isConeClosed).closure_eq]
    at hmem_cl
  rcases Set.mem_add.mp hmem_cl with ⟨a₀, ha₀, c, hc, hac⟩
  refine ⟨a₀, ha₀, le_antisymm (lSetScalarize_le_lPointScalarize hC he ha₀ y) ?_⟩
  rw [← hα, EReal.coe_le_coe_iff, lPointScalarize_le_iff hC he, mem_neg_smul_add_singleton_iff]
  rwa [← hac, add_sub_cancel_left]

/-- Attainment for `lOrderScalarize` on nonempty `C`-compact sets. -/
theorem exists_mem_lOrderScalarize_eq {C : ProperCone ℝ Y} {e : Y} (he : e ∈ interior (C : Set Y))
    {A B : Set Y} (hAne : A.Nonempty) (hAprop : IsConeProper C A) (hBne : B.Nonempty)
    (hBcomp : IsConeCompact C B) : ∃ b₀ ∈ B, lOrderScalarize C e A B = lSetScalarize C e A b₀ := by
  let β : ℝ := (lOrderScalarize C e A B).toReal
  have hβ : (β : EReal) = lOrderScalarize C e A B := EReal.coe_toReal
    (lOrderScalarize_ne_top he hAne hBcomp) (lOrderScalarize_ne_bot_of_isConeProper he hAprop hBne)
  by_contra! hno
  let rSeq : ℕ → ℝ := fun n ↦ β - 1 / ((n : ℝ) + 1)
  let W : ℕ → Set Y := fun n ↦ {-(rSeq n • e)} + A + interior (C : Set Y)
  have hWopen : ∀ n, IsOpen (W n) := fun n ↦ by
    dsimp [W]; rw [add_assoc]; exact isOpen_interior.add_left.add_left
  have hWC : ∀ n, W n + (C : Set Y) ⊆ W n := fun n ↦ by
    dsimp [W]; rw [add_assoc _ (interior (C : Set Y)) (C : Set Y)]
    exact Set.add_subset_add_left interior_add_subset_interior
  have hBcov : B ⊆ ⋃ n : ℕ, (W n + (C : Set Y)) := fun b hb ↦ by
    have hle_b : lSetScalarize C e A b ≤ (β : EReal) := by
      rw [hβ, lOrderScalarize_def]; exact le_sSup ⟨b, hb, rfl⟩
    have hlt_b := lt_of_le_of_ne hle_b (by rw [hβ]; exact (hno b hb).symm)
    let γ : ℝ := (lSetScalarize C e A b).toReal
    have hγ : (γ : EReal) = lSetScalarize C e A b :=
      EReal.coe_toReal (lSetScalarize_ne_top he hAne b) (lSetScalarize_ne_bot he hAprop b)
    have hpos : 0 < β - γ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp (hγ ▸ hlt_b))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (β - γ))
    have hinv_lt : 1 / ((n : ℝ) + 1) < β - γ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith [(div_lt_iff₀ hpos).mp hn |>.trans_eq (mul_comm _ _)]
    have hbW : b ∈ W n := (lSetScalarize_lt_iff he).mp
      (hγ ▸ EReal.coe_lt_coe_iff.mpr (by dsimp [rSeq]; linarith))
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_add.mpr ⟨b, hbW, 0, C.zero_mem, add_zero b⟩⟩
  obtain ⟨t, ht⟩ := hBcomp.elim_finite_subcover W hWopen hBcov
  let N : ℕ := t.sup id
  have hle_N : lOrderScalarize C e A B ≤ ((rSeq N : ℝ) : EReal) := by
    rw [lOrderScalarize_def]; refine sSup_le ?_
    rintro _ ⟨b, hb, rfl⟩
    rcases Set.mem_iUnion₂.mp (ht hb) with ⟨n, hnt, hbn⟩
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hnt
    have hr_le : rSeq n ≤ rSeq N := by
      dsimp [rSeq]; have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      gcongr
    exact ((lSetScalarize_lt_iff he).mpr (hWC n hbn)).le.trans (EReal.coe_le_coe_iff.mpr hr_le)
  rw [← hβ, EReal.coe_le_coe_iff] at hle_N
  have hN_pos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  dsimp [rSeq] at hle_N; linarith
/-- Vanishing on the diagonal: `lOrderScalarize C e A A = 0` for nonempty `C`-bounded `A`. -/
theorem lOrderScalarize_self [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y} (hC : C.IsRegular)
    (he : e ∈ interior (C : Set Y)) {A : Set Y} (hAne : A.Nonempty) (hAbdd : IsConeBounded C A) :
    lOrderScalarize C e A A = 0 := by
  refine le_antisymm ?_ ?_
  · rw [lOrderScalarize_def]; refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩; simpa using lSetScalarize_le_of_mem
      (Set.mem_add.mpr ⟨a, ha, 0, C.zero_mem, by simp⟩ : (0 : ℝ) • e + a ∈ A + (C : Set Y))
  · by_contra! hlt0
    obtain ⟨a₀, ha₀⟩ := hAne
    let α : ℝ := (lOrderScalarize C e A A).toReal
    have hα : (α : EReal) = lOrderScalarize C e A A := EReal.coe_toReal
      (hlt0.trans (EReal.coe_lt_top 0)).ne
      (lOrderScalarize_ne_bot_of_isConeProper he (hAbdd.isConeProper hC) ⟨a₀, ha₀⟩)
    let δ : ℝ := -α / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [EReal.coe_lt_coe_iff.mp (hα ▸ hlt0)]
    have hstep : ∀ a ∈ A, ∃ a' ∈ A, ∃ c ∈ C, a = δ • e + a' + c := fun a ha ↦ by
      have hle_a : lSetScalarize C e A a ≤ (α : EReal) := by
        rw [hα, lOrderScalarize_def]; exact le_sSup ⟨a, ha, rfl⟩
      have hlt_a : lSetScalarize C e A a < ((-δ : ℝ) : EReal) :=
        hle_a.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [δ] at hδ ⊢; linarith))
      rcases Set.mem_add.mp (mem_neg_smul_add_set_iff.mp ((lSetScalarize_lt_iff he).mp hlt_a)) with
        ⟨a', ha', c, hc, hac⟩
      refine ⟨a', ha', c, interior_subset hc, ?_⟩
      calc
        a = δ • e + ((-δ) • e + a) := by module
        _ = δ • e + a' + c := by rw [← hac]; abel
    have hiter : ∀ k : ℕ, ∃ a_k ∈ A, ∃ c_k ∈ C, a₀ = ((k : ℝ) * δ) • e + a_k + c_k := fun k ↦ by
      induction k with
      | zero => exact ⟨a₀, ha₀, 0, C.zero_mem, by simp⟩
      | succ k ih =>
        obtain ⟨a_k, ha_k, c_k, hc_k, heq⟩ := ih
        obtain ⟨a', ha', c', hc', heq'⟩ := hstep a_k ha_k
        refine ⟨a', ha', c' + c_k, C.add_mem hc' hc_k, ?_⟩
        rw [heq, heq', Nat.cast_succ]; module
    obtain ⟨f, hf⟩ := (isConeBase_dualBase hC he).1
    obtain ⟨hfC, hfe⟩ := mem_dualBase_iff.mp hf
    obtain ⟨t, _, hAt⟩ := isConeBounded_iff.mp hAbdd {v : Y | -1 < f v}
      ((isOpen_lt continuous_const f.continuous).mem_nhds (by simp))
    have hf_lb : ∀ a ∈ A, -t ≤ f a := fun a ha ↦ by
      rcases Set.mem_add.mp (hAt ha) with ⟨w, hw, c, hc, rfl⟩
      rcases Set.mem_smul_set.mp hw with ⟨v, hv, rfl⟩
      have hfv : -1 < f v := hv
      rw [map_add, map_smul, smul_eq_mul]; nlinarith [ProperCone.mem_strongDual.mp hfC hc]
    obtain ⟨k, hk⟩ := exists_nat_gt ((f a₀ + t) / δ)
    obtain ⟨a_k, ha_k, c_k, hc_k, heq⟩ := hiter k
    have hfa₀ : f a₀ = (k : ℝ) * δ + f a_k + f c_k := by
      rw [heq, map_add, map_add, map_smul, smul_eq_mul, hfe, mul_one]
    linarith [ProperCone.mem_strongDual.mp hfC hc_k, hf_lb a_k ha_k, (div_lt_iff₀ hδ).mp hk]
/-- Strict monotonicity of `lOrderScalarize` in its first set argument under `SetLtL`. -/
theorem lOrderScalarize_lt_left_of_setLtL [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {A₁ A₂ B : Set Y} (hlt : SetLtL C A₁ A₂)
    (hA₁ne : A₁.Nonempty) (hA₁comp : IsConeCompact C A₁) (hA₂ne : A₂.Nonempty)
    (hA₂comp : IsConeCompact C A₂) (hBne : B.Nonempty) (hBcomp : IsConeCompact C B) :
    lOrderScalarize C e A₁ B < lOrderScalarize C e A₂ B := by
  obtain ⟨b₀, hb₀, hb₀_eq⟩ := exists_mem_lOrderScalarize_eq he hA₁ne
    (hA₁comp.isConeBounded.isConeProper hC) hBne hBcomp
  obtain ⟨a₂, ha₂, ha₂_eq⟩ := exists_mem_lSetScalarize_eq hC he hA₂ne hA₂comp b₀
  rcases Set.mem_add.mp (setLtL_iff.mp hlt ha₂) with ⟨a₁, ha₁, u, hu, rfl⟩
  have hstrict : lPointScalarize C e a₁ b₀ < lPointScalarize C e (a₁ + u) b₀ :=
    lPointScalarize_strictMono_of_sub_mem_interior hC he (by simpa using hu) b₀
  calc
    lOrderScalarize C e A₁ B = lSetScalarize C e A₁ b₀ := hb₀_eq
    _ ≤ (lPointScalarize C e a₁ b₀ : EReal) := lSetScalarize_le_lPointScalarize hC he ha₁ b₀
    _ < (lPointScalarize C e (a₁ + u) b₀ : EReal) := EReal.coe_lt_coe_iff.mpr hstrict
    _ = lSetScalarize C e A₂ b₀ := ha₂_eq.symm
    _ ≤ lOrderScalarize C e A₂ B := by rw [lOrderScalarize_def]; exact le_sSup ⟨b₀, hb₀, rfl⟩
/-- If `¬ SetLtL C A B` and `e ∈ interior C`, then `0 ≤ lOrderScalarize C e A B`. -/
theorem lOrderScalarize_nonneg_of_not_setLtL {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) {A B : Set Y} (h : ¬ SetLtL C A B) :
    0 ≤ lOrderScalarize C e A B := by
  obtain ⟨b, hb, hb_not⟩ := Set.not_subset.mp (setLtL_iff.not.mp h)
  have h0_le : (0 : EReal) ≤ lSetScalarize C e A b := by
    by_contra! hlt
    have hmem := mem_neg_smul_add_set_iff.mp ((lSetScalarize_lt_iff he (r := 0)).mp hlt)
    rw [zero_smul, zero_add] at hmem; exact hb_not hmem
  exact h0_le.trans (by rw [lOrderScalarize_def]; exact le_sSup ⟨b, hb, rfl⟩)
end SetAndOrderScalarization

/-! ### Strict quasi-convexlikeness and joint continuity of the objective scalarization -/

section ObjectiveScalarization
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma lObjScalarize_ne_top {C : ProperCone ℝ Y} {e : Y} (he : e ∈ interior (C : Set Y))
    {F : X → Set Y} {K : Set X} (hne : ∀ x ∈ K, (F x).Nonempty)
    (hcomp : ∀ x ∈ K, IsConeCompact C (F x)) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    lObjScalarize C e F x y ≠ ⊤ := lOrderScalarize_ne_top he (hne x hx) (hcomp y hy)
private lemma lObjScalarize_ne_bot [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hne : ∀ x ∈ K, (F x).Nonempty) (hcomp : ∀ x ∈ K, IsConeCompact C (F x))
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : lObjScalarize C e F x y ≠ ⊥ :=
  lOrderScalarize_ne_bot hC he (hcomp x hx) (hne y hy)

/-- Real-valued strict quasi-convexlikeness of `x ↦ (lObjScalarize C e F x y₀).toReal` on `K`. -/
theorem exists_lt_combo_lObjScalarize_toReal [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X} {y₀ : X}
    (hy₀ : y₀ ∈ K) (hconv : IsStrictlyQuasiLConeConvexlikeOn C F K)
    (hne : ∀ x ∈ K, (F x).Nonempty) (hcomp : ∀ x ∈ K, IsConeCompact C (F x))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hxne : x₁ ≠ x₂) :
    ∃ x₃ ∈ K, ∃ t ∈ Set.Icc (0 : ℝ) 1, (lObjScalarize C e F x₃ y₀).toReal <
      t * (lObjScalarize C e F x₁ y₀).toReal + (1 - t) * (lObjScalarize C e F x₂ y₀).toReal := by
  obtain ⟨x₃, hx₃, t, ht, hlt⟩ :=
    isStrictlyQuasiLConeConvexlikeOn_iff.mp hconv x₁ hx₁ x₂ hx₂ hxne
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_mem_lOrderScalarize_eq he (hne x₃ hx₃)
    ((hcomp x₃ hx₃).isConeBounded.isConeProper hC) (hne y₀ hy₀) (hcomp y₀ hy₀)
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := exists_mem_lSetScalarize_eq hC he (hne x₁ hx₁) (hcomp x₁ hx₁) z₀
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := exists_mem_lSetScalarize_eq hC he (hne x₂ hx₂) (hcomp x₂ hx₂) z₀
  rcases Set.mem_add.mp (setLtL_iff.mp hlt
    (Set.add_mem_add (Set.smul_mem_smul_set hu₁) (Set.smul_mem_smul_set hu₂))) with
    ⟨u_t, hu_t, c, hc, huc⟩
  have hsub_int : (t • u₁ + (1 - t) • u₂) - u_t ∈ interior (C : Set Y) := by
    rwa [← huc, add_sub_cancel_left]
  have hpt_lt : lPointScalarize C e u_t z₀ <
      t * lPointScalarize C e u₁ z₀ + (1 - t) * lPointScalarize C e u₂ z₀ :=
    calc
      lPointScalarize C e u_t z₀ < lPointScalarize C e (t • u₁ + (1 - t) • u₂) z₀ :=
        lPointScalarize_strictMono_of_sub_mem_interior hC he hsub_int z₀
      _ = lPointScalarize C e (t • u₁ + (1 - t) • u₂) (t • z₀ + (1 - t) • z₀) := by
        rw [← add_smul, add_sub_cancel, one_smul]
      _ ≤ lPointScalarize C e (t • u₁) (t • z₀) +
            lPointScalarize C e ((1 - t) • u₂) ((1 - t) • z₀) :=
        lPointScalarize_add_le hC he _ _ _ _
      _ = t * lPointScalarize C e u₁ z₀ + (1 - t) * lPointScalarize C e u₂ z₀ := by
        rw [lPointScalarize_smul hC he ht.1 u₁ z₀,
          lPointScalarize_smul hC he (sub_nonneg.mpr ht.2) u₂ z₀]
  have hx₃_le : (lObjScalarize C e F x₃ y₀).toReal ≤ lPointScalarize C e u_t z₀ := by
    have hE : lObjScalarize C e F x₃ y₀ ≤ (lPointScalarize C e u_t z₀ : EReal) := by
      rw [lObjScalarize_def, hz₀_eq]; exact lSetScalarize_le_lPointScalarize hC he hu_t z₀
    exact (EReal.toReal_le_toReal hE (lObjScalarize_ne_bot hC he hne hcomp hx₃ hy₀)
      (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
  have hu₁_le : lPointScalarize C e u₁ z₀ ≤ (lObjScalarize C e F x₁ y₀).toReal := by
    have hE : (lPointScalarize C e u₁ z₀ : EReal) ≤ lObjScalarize C e F x₁ y₀ := by
      rw [← hu₁_eq, lObjScalarize_def, lOrderScalarize_def]; exact le_sSup ⟨z₀, hz₀, rfl⟩
    simpa using EReal.toReal_le_toReal hE (EReal.coe_ne_bot _)
      (lObjScalarize_ne_top he hne hcomp hx₁ hy₀)
  have hu₂_le : lPointScalarize C e u₂ z₀ ≤ (lObjScalarize C e F x₂ y₀).toReal := by
    have hE : (lPointScalarize C e u₂ z₀ : EReal) ≤ lObjScalarize C e F x₂ y₀ := by
      rw [← hu₂_eq, lObjScalarize_def, lOrderScalarize_def]; exact le_sSup ⟨z₀, hz₀, rfl⟩
    simpa using EReal.toReal_le_toReal hE (EReal.coe_ne_bot _)
      (lObjScalarize_ne_top he hne hcomp hx₂ hy₀)
  exact ⟨x₃, hx₃, t, ht, by linarith [mul_le_mul_of_nonneg_left hu₁_le ht.1,
    mul_le_mul_of_nonneg_left hu₂_le (sub_nonneg.mpr ht.2)]⟩
/-- `EReal`-valued strict quasi-convexlikeness of `x ↦ lObjScalarize C e F x y₀` on `K`. -/
theorem exists_lt_combo_lObjScalarize [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X} {y₀ : X}
    (hy₀ : y₀ ∈ K) (hconv : IsStrictlyQuasiLConeConvexlikeOn C F K)
    (hne : ∀ x ∈ K, (F x).Nonempty) (hcomp : ∀ x ∈ K, IsConeCompact C (F x))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hxne : x₁ ≠ x₂) :
    ∃ x₃ ∈ K, ∃ t ∈ Set.Icc (0 : ℝ) 1, lObjScalarize C e F x₃ y₀ <
      (t : EReal) * lObjScalarize C e F x₁ y₀ +
        ((1 - t : ℝ) : EReal) * lObjScalarize C e F x₂ y₀ := by
  obtain ⟨x₃, hx₃, t, ht, hlt⟩ :=
    exists_lt_combo_lObjScalarize_toReal hC he hy₀ hconv hne hcomp hx₁ hx₂ hxne
  refine ⟨x₃, hx₃, t, ht, ?_⟩
  rw [← EReal.coe_toReal (lObjScalarize_ne_top he hne hcomp hx₃ hy₀)
        (lObjScalarize_ne_bot hC he hne hcomp hx₃ hy₀),
      ← EReal.coe_toReal (lObjScalarize_ne_top he hne hcomp hx₁ hy₀)
        (lObjScalarize_ne_bot hC he hne hcomp hx₁ hy₀),
      ← EReal.coe_toReal (lObjScalarize_ne_top he hne hcomp hx₂ hy₀)
        (lObjScalarize_ne_bot hC he hne hcomp hx₂ hy₀),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_lt_coe_iff.mpr hlt
end ObjectiveScalarization

section ObjectiveContinuity
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma lSetScalarize_le_of_forall_gt {C : ProperCone ℝ Y} {e : Y} {A : Set Y} {b : Y}
    {r : ℝ} (h : ∀ s : ℝ, r < s → s • e + b ∈ A + (C : Set Y)) :
    lSetScalarize C e A b ≤ (r : EReal) := by
  by_contra! hgt
  obtain ⟨s, hrs, hslt⟩ := EReal.exists_between_coe_real hgt
  exact hslt.not_ge (lSetScalarize_le_of_mem (h s (EReal.coe_lt_coe_iff.mp hrs)))
private lemma lOrderScalarize_toReal_le_add_of_shift_left {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) {A₁ A₂ B : Set Y} {δ : ℝ}
    (hA₁ne : A₁.Nonempty) (hA₁prop : IsConeProper C A₁) (hA₂prop : IsConeProper C A₂)
    (hBne : B.Nonempty) (hBcomp : IsConeCompact C B) (hsub : {δ • e} + A₁ ⊆ A₂ + (C : Set Y)) :
    (lOrderScalarize C e A₂ B).toReal ≤ (lOrderScalarize C e A₁ B).toReal + δ := by
  have hE : lOrderScalarize C e A₂ B ≤ (((lOrderScalarize C e A₁ B).toReal + δ : ℝ) : EReal) := by
    rw [lOrderScalarize_def]; refine sSup_le ?_
    rintro _ ⟨b, hb, rfl⟩
    let α₁ : ℝ := (lSetScalarize C e A₁ b).toReal
    have hα₁ : (α₁ : EReal) = lSetScalarize C e A₁ b :=
      EReal.coe_toReal (lSetScalarize_ne_top he hA₁ne b) (lSetScalarize_ne_bot he hA₁prop b)
    have hα₁_le : α₁ ≤ (lOrderScalarize C e A₁ B).toReal := by
      have hsup : (α₁ : EReal) ≤ lOrderScalarize C e A₁ B := by
        rw [hα₁, lOrderScalarize_def]; exact le_sSup ⟨b, hb, rfl⟩
      simpa using EReal.toReal_le_toReal hsup (EReal.coe_ne_bot α₁)
        (lOrderScalarize_ne_top he hA₁ne hBcomp)
    refine (lSetScalarize_le_of_forall_gt (r := α₁ + δ) fun s hrs ↦ ?_).trans
      (EReal.coe_le_coe_iff.mpr (by linarith))
    have hlt₁ : lSetScalarize C e A₁ b < ((s - δ : ℝ) : EReal) :=
      hα₁ ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
    rcases Set.mem_add.mp (Set.add_subset_add_left interior_subset
      (mem_neg_smul_add_set_iff.mp ((lSetScalarize_lt_iff he).mp hlt₁))) with ⟨a₁, ha₁, c₁, hc₁, h₁⟩
    rcases Set.mem_add.mp (hsub (Set.mem_add.mpr ⟨δ • e, rfl, a₁, ha₁, rfl⟩)) with
      ⟨a₂, ha₂, c₂, hc₂, h₂⟩
    refine Set.mem_add.mpr ⟨a₂, ha₂, c₂ + c₁, C.add_mem hc₂ hc₁, ?_⟩
    calc
      a₂ + (c₂ + c₁) = (a₂ + c₂) + c₁ := (add_assoc a₂ c₂ c₁).symm
      _ = δ • e + (a₁ + c₁) := by rw [h₂]; abel
      _ = s • e + b := by rw [h₁]; module
  exact (EReal.toReal_le_toReal hE (lOrderScalarize_ne_bot_of_isConeProper he hA₂prop hBne)
    (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
private lemma lOrderScalarize_toReal_le_add_of_shift_right {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) {A B₁ B₂ : Set Y} {δ : ℝ}
    (hAne : A.Nonempty) (hAprop : IsConeProper C A)
    (hB₁ne : B₁.Nonempty) (hB₂comp : IsConeCompact C B₂) (hsub : {δ • e} + B₁ ⊆ B₂ + (C : Set Y)) :
    (lOrderScalarize C e A B₁).toReal ≤ (lOrderScalarize C e A B₂).toReal + δ := by
  have hE : lOrderScalarize C e A B₁ ≤ (((lOrderScalarize C e A B₂).toReal + δ : ℝ) : EReal) := by
    rw [lOrderScalarize_def]; refine sSup_le ?_
    rintro _ ⟨b₁, hb₁, rfl⟩
    rcases Set.mem_add.mp (hsub (Set.mem_add.mpr ⟨δ • e, rfl, b₁, hb₁, rfl⟩)) with
      ⟨b₂, hb₂, c, hc, hb₂eq⟩
    let α₂ : ℝ := (lSetScalarize C e A b₂).toReal
    have hα₂ : (α₂ : EReal) = lSetScalarize C e A b₂ :=
      EReal.coe_toReal (lSetScalarize_ne_top he hAne b₂) (lSetScalarize_ne_bot he hAprop b₂)
    have hα₂_le : α₂ ≤ (lOrderScalarize C e A B₂).toReal := by
      have hsup : (α₂ : EReal) ≤ lOrderScalarize C e A B₂ := by
        rw [hα₂, lOrderScalarize_def]; exact le_sSup ⟨b₂, hb₂, rfl⟩
      simpa using EReal.toReal_le_toReal hsup (EReal.coe_ne_bot α₂)
        (lOrderScalarize_ne_top he hAne hB₂comp)
    refine (lSetScalarize_le_of_forall_gt (r := α₂ + δ) fun s hrs ↦ ?_).trans
      (EReal.coe_le_coe_iff.mpr (by linarith))
    have hlt₂ : lSetScalarize C e A b₂ < ((s - δ : ℝ) : EReal) :=
      hα₂ ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
    rcases Set.mem_add.mp (Set.add_subset_add_left interior_subset
      (mem_neg_smul_add_set_iff.mp ((lSetScalarize_lt_iff he).mp hlt₂))) with ⟨a, ha, c', hc', hac⟩
    refine Set.mem_add.mpr ⟨a, ha, c' + c, C.add_mem hc' hc, ?_⟩
    calc
      a + (c' + c) = (a + c') + c := (add_assoc a c' c).symm
      _ = (s - δ) • e + (b₂ + c) := by rw [hac]; abel
      _ = s • e + b₁ := by rw [hb₂eq]; module
  exact (EReal.toReal_le_toReal hE (lOrderScalarize_ne_bot_of_isConeProper he hAprop hB₁ne)
    (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
private lemma eventually_shift_of_isConeContinuousOn {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hcont : IsConeContinuousOn C F K) (hcomp : ∀ x ∈ K, IsConeCompact C (F x))
    {u₀ : X} (hu₀ : u₀ ∈ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝[K] u₀,
      {δ • e} + F u ⊆ F u₀ + (C : Set Y) ∧ {δ • e} + F u₀ ⊆ F u + (C : Set Y) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  have hball_cone : ∀ w : Y, ‖w‖ < δ * r → δ • e + w ∈ C := fun w hw ↦ by
    have hmem : e + δ⁻¹ • w ∈ C := hball (by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact (inv_mul_lt_iff₀ hδ).mpr hw)
    simpa [smul_add, smul_inv_smul₀ hδ.ne'] using C.smul_mem hmem hδ.le
  obtain ⟨husc_on, hlsc_on⟩ := isConeContinuousOn_iff.mp hcont
  let V : Set Y := F u₀ + Metric.ball (0 : Y) (δ * r)
  have hV_nhds : V ∈ 𝓝ˢ (F u₀) := Metric.isOpen_ball.add_left.mem_nhdsSet.mpr fun y hy ↦
    Set.mem_add.mpr ⟨y, hy, 0, Metric.mem_ball_self (mul_pos hδ hr), add_zero y⟩
  have husc : ∀ᶠ u in 𝓝[K] u₀, {δ • e} + F u ⊆ F u₀ + (C : Set Y) := by
    refine ((isConeUSCWithinAt_iff.mp (isConeUSCOn_iff.mp husc_on u₀ hu₀)) V hV_nhds).mono
      fun u hu z hz ↦ ?_
    rcases Set.mem_add.mp hz with ⟨v, hv, y, hy, rfl⟩
    rw [Set.mem_singleton_iff.mp hv]
    rcases Set.mem_add.mp (hu hy) with ⟨w, hw, c₁, hc₁, rfl⟩
    rcases Set.mem_add.mp hw with ⟨a₀, ha₀, b, hb, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hb
    exact Set.mem_add.mpr ⟨a₀, ha₀, (δ • e + b) + c₁, C.add_mem (hball_cone b hb) hc₁, by abel⟩
  let ρ : ℝ := (δ / 2) * r
  have hρ : 0 < ρ := by positivity
  obtain ⟨t, ht⟩ := (hcomp u₀ hu₀).elim_finite_subcover (fun z : ↥(F u₀) ↦ Metric.ball z.1 ρ)
    (fun _ ↦ Metric.isOpen_ball) fun y hy ↦ Set.mem_iUnion.mpr
      ⟨⟨y, hy⟩, Set.mem_add.mpr ⟨y, Metric.mem_ball_self hρ, 0, C.zero_mem, add_zero y⟩⟩
  have hlsc_fin : ∀ᶠ u in 𝓝[K] u₀,
      ∀ z ∈ t, (F u ∩ (Metric.ball z.1 ρ - (C : Set Y))).Nonempty := by
    rw [Filter.eventually_all_finset]; intro z _
    exact (isConeLSCWithinAt_iff.mp (isConeLSCOn_iff.mp hlsc_on u₀ hu₀))
      z.1 z.2 (Metric.ball z.1 ρ) (Metric.ball_mem_nhds z.1 hρ)
  refine husc.and (hlsc_fin.mono fun u hu z hz ↦ ?_)
  rcases Set.mem_add.mp hz with ⟨v, hv, a₀, ha₀, rfl⟩
  rw [Set.mem_singleton_iff.mp hv]
  rcases Set.mem_iUnion₂.mp (ht ha₀) with ⟨z₀, hz₀t, ha₀z⟩
  rcases Set.mem_add.mp ha₀z with ⟨v₁, hv₁, c₁, hc₁, rfl⟩
  obtain ⟨a, haFu, ha_sub⟩ := hu z₀ hz₀t
  rcases Set.mem_sub.mp ha_sub with ⟨v₂, hv₂, c₂, hc₂, rfl⟩
  have hdiff_norm : ‖v₁ - v₂‖ < δ * r := by
    rw [Metric.mem_ball, dist_eq_norm] at hv₁ hv₂
    have htri : ‖v₁ - v₂‖ ≤ ‖v₁ - z₀.1‖ + ‖v₂ - z₀.1‖ := by
      rw [show v₁ - v₂ = (v₁ - z₀.1) - (v₂ - z₀.1) by abel]; exact norm_sub_le _ _
    dsimp [ρ] at hv₁ hv₂; linarith
  exact Set.mem_add.mpr ⟨v₂ - c₂, haFu, c₂ + (δ • e + (v₁ - v₂)) + c₁,
    C.add_mem (C.add_mem hc₂ (hball_cone _ hdiff_norm)) hc₁, by abel⟩

/-- Joint continuity on `K ×ˢ K` of `p ↦ (lObjScalarize C e F p.1 p.2).toReal` when `F` is
`C`-continuous on `K` with nonempty `C`-compact values. -/
theorem continuousOn_lObjScalarize_toReal [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hcont : IsConeContinuousOn C F K) (hne : ∀ x ∈ K, (F x).Nonempty)
    (hcomp : ∀ x ∈ K, IsConeCompact C (F x)) :
    ContinuousOn (fun p : X × X ↦ (lObjScalarize C e F p.1 p.2).toReal) (K ×ˢ K) := by
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / 3; have hδ : 0 < δ := by dsimp [δ]; positivity
  rw [nhdsWithin_prod_eq]
  refine (((eventually_shift_of_isConeContinuousOn he hcont hcomp hx₀ hδ).and
    self_mem_nhdsWithin).prod_mk ((eventually_shift_of_isConeContinuousOn he hcont hcomp hy₀
      hδ).and self_mem_nhdsWithin)).mono ?_
  rintro ⟨x, y⟩ ⟨⟨⟨hx_u, hx_l⟩, hxK⟩, ⟨⟨hy_u, hy_l⟩, hyK⟩⟩
  have hpx : IsConeProper C (F x) := (hcomp x hxK).isConeBounded.isConeProper hC
  have hpx₀ : IsConeProper C (F x₀) := (hcomp x₀ hx₀).isConeBounded.isConeProper hC
  have hle1 : (lObjScalarize C e F x y).toReal ≤ (lObjScalarize C e F x₀ y).toReal + δ :=
    lOrderScalarize_toReal_le_add_of_shift_left he (hne x₀ hx₀) hpx₀ hpx (hne y hyK) (hcomp y hyK)
      hx_l
  have hle2 : (lObjScalarize C e F x₀ y).toReal ≤ (lObjScalarize C e F x₀ y₀).toReal + δ :=
    lOrderScalarize_toReal_le_add_of_shift_right he (hne x₀ hx₀) hpx₀ (hne y hyK) (hcomp y₀ hy₀)
      hy_u
  have hle3 : (lObjScalarize C e F x₀ y₀).toReal ≤ (lObjScalarize C e F x y₀).toReal + δ :=
    lOrderScalarize_toReal_le_add_of_shift_left he (hne x hxK) hpx hpx₀ (hne y₀ hy₀) (hcomp y₀ hy₀)
      hx_u
  have hle4 : (lObjScalarize C e F x y₀).toReal ≤ (lObjScalarize C e F x y).toReal + δ :=
    lOrderScalarize_toReal_le_add_of_shift_right he (hne x hxK) hpx (hne y₀ hy₀) (hcomp y hyK) hy_l
  rw [Real.dist_eq, abs_lt]; dsimp [δ] at hle1 hle2 hle3 hle4; exact ⟨by linarith, by linarith⟩
/-- Joint continuity on `K ×ˢ K` of `p ↦ lObjScalarize C e F p.1 p.2` when `F` is `C`-continuous
on `K` with nonempty `C`-compact values. -/
theorem continuousOn_lObjScalarize [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hcont : IsConeContinuousOn C F K) (hne : ∀ x ∈ K, (F x).Nonempty)
    (hcomp : ∀ x ∈ K, IsConeCompact C (F x)) :
    ContinuousOn (fun p : X × X ↦ lObjScalarize C e F p.1 p.2) (K ×ˢ K) := by
  refine (continuous_coe_real_ereal.comp_continuousOn
    (continuousOn_lObjScalarize_toReal hC he hcont hne hcomp)).congr ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact (EReal.coe_toReal (lObjScalarize_ne_top he hne hcomp hx hy)
    (lObjScalarize_ne_bot hC he hne hcomp hx hy)).symm
end ObjectiveContinuity

/-! ### Contractibility of `l`-weak minimal and `l`-minimal solution sets -/

section ArgminContinuity
variable {X : Type*} [TopologicalSpace X]
private lemma continuous_of_closed_graph_compact {Z : Type*} [TopologicalSpace Z] {K : Set X}
    (hKcomp : IsCompact K) {g : Z → X} (hgK : ∀ z, g z ∈ K)
    (hgraph : IsClosed {p : Z × X | p.2 ∈ K ∧ g p.1 = p.2}) : Continuous g := by
  rw [continuous_iff_isClosed]; intro S hS
  have hsub_closed : IsClosed ({p : Z × X | p.2 ∈ K ∧ g p.1 = p.2} ∩ (Set.univ ×ˢ S)) :=
    hgraph.inter (isClosed_univ.prod hS)
  have hpre_eq : g ⁻¹' S =
      Prod.fst '' ({p : Z × X | p.2 ∈ K ∧ g p.1 = p.2} ∩ (Set.univ ×ˢ S)) := by
    ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_univ, true_and, Prod.exists]
    exact ⟨fun hz ↦ ⟨z, g z, ⟨⟨hgK z, rfl⟩, hz⟩, rfl⟩,
      by rintro ⟨_, x, ⟨⟨_, rfl⟩, hxS⟩, rfl⟩; exact hxS⟩
  rw [hpre_eq, ← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro z₀ hz₀
  have hex : ∀ x : ↥K, ∃ U : Set Z, ∃ V : Set X, IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ x.1 ∈ V ∧
      Disjoint (U ×ˢ V) ({p : Z × X | p.2 ∈ K ∧ g p.1 = p.2} ∩ (Set.univ ×ˢ S)) := fun x ↦ by
    obtain ⟨W, hWsub, hWopen, hzW⟩ := isOpen_iff_forall_mem_open.mp hsub_closed.isOpen_compl
      (z₀, x.1) fun hmem ↦ hz₀ ⟨(z₀, x.1), hmem, rfl⟩
    obtain ⟨U, V, hU, hV, hzU, hxV, hUV⟩ := isOpen_prod_iff.mp hWopen z₀ x.1 hzW
    exact ⟨U, V, hU, hV, hzU, hxV, Set.disjoint_left.mpr fun p hp hpS ↦ hWsub (hUV hp) hpS⟩
  choose U V hUo hVo hzU hxV hUV_disj using hex
  obtain ⟨t, ht⟩ := hKcomp.elim_finite_subcover V (fun x ↦ hVo x) fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  refine mem_nhds_iff.mpr ⟨⋂ x ∈ t, U x, fun z hz hzfst ↦ ?_,
    isOpen_biInter_finset fun x _ ↦ hUo x, Set.mem_iInter₂.mpr fun x _ ↦ hzU x⟩
  rcases hzfst with ⟨⟨z', y⟩, ⟨⟨hyK, hgeq⟩, hyS⟩, hfst⟩
  dsimp at hyK hgeq hfst; subst hfst
  rcases Set.mem_iUnion₂.mp (ht hyK) with ⟨x, hxt, hyVx⟩
  exact Set.disjoint_left.mp (hUV_disj x) ⟨Set.mem_iInter₂.mp hz x hxt, hyVx⟩ ⟨⟨hyK, hgeq⟩, hyS⟩
private lemma exists_continuous_argmin_on_compact [T2Space X] {K : Set X} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) {ξ : X → X → ℝ}
    (hξ_cont : ContinuousOn (fun p : X × X ↦ ξ p.1 p.2) (K ×ˢ K))
    (hξ_uniq : ∀ w ∈ K, ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      (∀ y ∈ K, ξ z₁ w ≤ ξ y w) → (∀ y ∈ K, ξ z₂ w ≤ ξ y w) → z₁ = z₂) :
    ∃ μ : ↥K → X, Continuous μ ∧ (∀ w : ↥K, μ w ∈ K) ∧
      (∀ w : ↥K, ∀ y ∈ K, ξ (μ w) w.1 ≤ ξ y w.1) ∧
      (∀ w : ↥K, ∀ v ∈ K, (∀ y ∈ K, ξ v w.1 ≤ ξ y w.1) → μ w = v) := by
  obtain ⟨k₀, hk₀⟩ := hKne
  have hmin_ex : ∀ w : ↥K, ∃ v ∈ K, ∀ y ∈ K, ξ v w.1 ≤ ξ y w.1 := fun w ↦ by
    have hcont_w : ContinuousOn (fun y : X ↦ ξ y w.1) K :=
      ContinuousOn.comp (g := fun p : X × X ↦ ξ p.1 p.2) (f := fun y : X ↦ (y, w.1))
        hξ_cont (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, w.2⟩
    obtain ⟨v, hvK, hv_min⟩ := hKcomp.exists_isMinOn ⟨k₀, hk₀⟩ hcont_w
    exact ⟨v, hvK, fun y hy ↦ hv_min hy⟩
  let μ : ↥K → X := fun w ↦ (hmin_ex w).choose
  have hμK : ∀ w : ↥K, μ w ∈ K := fun w ↦ (hmin_ex w).choose_spec.1
  have hμ_min : ∀ w : ↥K, ∀ y ∈ K, ξ (μ w) w.1 ≤ ξ y w.1 := fun w ↦ (hmin_ex w).choose_spec.2
  have hμ_eq : ∀ w : ↥K, ∀ v ∈ K, (∀ y ∈ K, ξ v w.1 ≤ ξ y w.1) → μ w = v :=
    fun w v hvK hv_min ↦ hξ_uniq w.1 w.2 (μ w) (hμK w) v hvK (hμ_min w) hv_min
  refine ⟨μ, continuous_of_closed_graph_compact hKcomp hμK ?_, hμK, hμ_min, hμ_eq⟩
  have heq_graph : {p : ↥K × X | p.2 ∈ K ∧ μ p.1 = p.2} =
      ⋂ y : ↥K, {p : ↥K × X | p.2 ∈ K ∧ ξ p.2 p.1.1 ≤ ξ y.1 p.1.1} := by
    ext ⟨w, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ⟨hvK, hμeq⟩ y ↦ ⟨hvK, hμeq ▸ hμ_min w y.1 y.2⟩, fun hall ↦
      ⟨(hall ⟨k₀, hk₀⟩).1, hμ_eq w v (hall ⟨k₀, hk₀⟩).1 fun y hy ↦ (hall ⟨y, hy⟩).2⟩⟩
  rw [heq_graph]; refine isClosed_iInter fun y ↦ ?_
  let S : Set (↥K × X) := Set.univ ×ˢ K
  have hcont_lhs : ContinuousOn (fun p : ↥K × X ↦ ξ p.2 p.1.1) S :=
    ContinuousOn.comp (g := fun q : X × X ↦ ξ q.1 q.2) (f := fun p : ↥K × X ↦ (p.2, p.1.1))
      hξ_cont (continuous_snd.continuousOn.prodMk
        (continuous_subtype_val.comp continuous_fst).continuousOn) fun p hp ↦ ⟨hp.2, p.1.2⟩
  have hcont_rhs : ContinuousOn (fun p : ↥K × X ↦ ξ y.1 p.1.1) S :=
    ContinuousOn.comp (g := fun q : X × X ↦ ξ q.1 q.2) (f := fun p : ↥K × X ↦ (y.1, p.1.1))
      hξ_cont (continuousOn_const.prodMk
        (continuous_subtype_val.comp continuous_fst).continuousOn) fun p _ ↦ ⟨y.2, p.1.2⟩
  rw [show {p : ↥K × X | p.2 ∈ K ∧ ξ p.2 p.1.1 ≤ ξ y.1 p.1.1} =
    S ∩ (fun p : ↥K × X ↦ ξ p.2 p.1.1 - ξ y.1 p.1.1) ⁻¹' Set.Iic 0 by ext p; simp [S]]
  exact (hcont_lhs.sub hcont_rhs).preimage_isClosed_of_isClosed
    (isClosed_univ.prod hKcomp.isClosed) isClosed_Iic
end ArgminContinuity
section ContractibilityTheorem
variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [ContinuousAdd X] [ContinuousSMul ℝ X] [T2Space X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- If `K ⊆ X` is nonempty, compact, and starshaped, `C ⊆ Y` is a regular proper cone in a
nontrivial real normed space, and `F : X → Set Y` is `C`-continuous and strictly quasi
`l`-`C`-convexlike on `K` with nonempty `C`-compact values, then `lWeakMinimalSolSet C F K` is
contractible. -/
theorem isContractibleSet_lWeakMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y} (hC : C.IsRegular)
    {F : X → Set Y} {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKstar : IsStarshaped K)
    (hFcont : IsConeContinuousOn C F K) (hFconv : IsStrictlyQuasiLConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFccomp : ∀ x ∈ K, IsConeCompact C (F x)) :
    IsContractibleSet (lWeakMinimalSolSet C F K) := by
  obtain ⟨e, he⟩ := ProperCone.isSolid_iff.mp hC.isSolid
  obtain ⟨x₀, hx₀_star⟩ := isStarshaped_iff.mp hKstar
  obtain ⟨hx₀K, hstar⟩ := mem_starKernel_iff.mp hx₀_star
  obtain ⟨μ, hμ_cont, hμK, hμ_min, hμ_eq⟩ := exists_continuous_argmin_on_compact hKne hKcomp
    (ξ := fun x y ↦ (lObjScalarize C e F x y).toReal)
    (continuousOn_lObjScalarize_toReal hC he hFcont hFne hFccomp)
    (fun w hwK z₁ hz₁K z₂ hz₂K hz₁_min hz₂_min ↦ by
      by_contra hne
      obtain ⟨z₃, hz₃K, t, ht, hlt⟩ :=
        exists_lt_combo_lObjScalarize_toReal hC he hwK hFconv hFne hFccomp hz₁K hz₂K hne
      linarith [mul_le_mul_of_nonneg_left (hz₁_min z₃ hz₃K) ht.1,
        mul_le_mul_of_nonneg_left (hz₂_min z₃ hz₃K) (sub_nonneg.mpr ht.2)])
  have hμ_sol : ∀ w : ↥K, μ w ∈ lWeakMinimalSolSet C F K := fun w ↦ by
    rw [mem_lWeakMinimalSolSet_iff hC.isSalient (hμK w) (hFne (μ w) (hμK w))
      (hFccomp (μ w) (hμK w))]
    rintro ⟨y₀, hy₀K, hlt⟩
    have hE_lt : lObjScalarize C e F y₀ w.1 < lObjScalarize C e F (μ w) w.1 :=
      lOrderScalarize_lt_left_of_setLtL hC he hlt (hFne y₀ hy₀K) (hFccomp y₀ hy₀K)
        (hFne (μ w) (hμK w)) (hFccomp (μ w) (hμK w)) (hFne w.1 w.2) (hFccomp w.1 w.2)
    rw [← EReal.coe_toReal (lObjScalarize_ne_top he hFne hFccomp hy₀K w.2)
          (lObjScalarize_ne_bot hC he hFne hFccomp hy₀K w.2),
        ← EReal.coe_toReal (lObjScalarize_ne_top he hFne hFccomp (hμK w) w.2)
          (lObjScalarize_ne_bot hC he hFne hFccomp (hμK w) w.2), EReal.coe_lt_coe_iff] at hE_lt
    exact hE_lt.not_ge (hμ_min w y₀ hy₀K)
  have hμ_fix : ∀ x ∈ lWeakMinimalSolSet C F K, ∀ hxK : x ∈ K, μ ⟨x, hxK⟩ = x := fun x hx hxK ↦
    hμ_eq ⟨x, hxK⟩ x hxK fun y hyK ↦ by
      have hno_lt : ¬ SetLtL C (F y) (F x) := fun hlt ↦
        (mem_lWeakMinimalSolSet_iff hC.isSalient hxK (hFne x hxK) (hFccomp x hxK)).mp hx
          ⟨y, hyK, hlt⟩
      have hnonneg : 0 ≤ (lObjScalarize C e F y x).toReal :=
        EReal.toReal_nonneg (lOrderScalarize_nonneg_of_not_setLtL he hno_lt)
      have hzero : (lObjScalarize C e F x x).toReal = 0 := by
        rw [lObjScalarize_def,
          lOrderScalarize_self hC he (hFne x hxK) (hFccomp x hxK).isConeBounded, EReal.toReal_zero]
      linarith
  let W : Set X := lWeakMinimalSolSet C F K
  let w₀ : ↥W := ⟨μ ⟨x₀, hx₀K⟩, hμ_sol ⟨x₀, hx₀K⟩⟩
  have hη_mem : ∀ p : ↥W × unitInterval,
      (p.2 : ℝ) • p.1.1 + (1 - (p.2 : ℝ)) • x₀ ∈ K := fun p ↦ by
    have hmem := hstar (1 - (p.2 : ℝ)) ⟨sub_nonneg.mpr p.2.2.2, sub_le_self 1 p.2.2.1⟩
      p.1.1 (mem_lWeakMinimalSolSet.mp p.1.2).1
    rwa [sub_sub_cancel, add_comm] at hmem
  let η : ↥W × unitInterval → ↥K := fun p ↦ ⟨(p.2 : ℝ) • p.1.1 + (1 - (p.2 : ℝ)) • x₀, hη_mem p⟩
  have hη_cont : Continuous η := Continuous.subtype_mk
    (((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul continuous_const))
    hη_mem
  let H : C(↥W × unitInterval, ↥W) :=
    ⟨fun p ↦ ⟨μ (η p), hμ_sol (η p)⟩, (hμ_cont.comp hη_cont).subtype_mk fun p ↦ hμ_sol (η p)⟩
  rw [isContractibleSet_iff]
  refine ⟨⟨w₀.1, w₀.2⟩, w₀, H, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
  · have hxK : x.1 ∈ K := (mem_lWeakMinimalSolSet.mp x.2).1
    have hη1 : η (x, 1) = ⟨x.1, hxK⟩ := Subtype.ext (by simp [η])
    change μ (η (x, 1)) = x.1; rw [hη1]; exact hμ_fix x.1 x.2 hxK
  · have hη0 : η (x, 0) = ⟨x₀, hx₀K⟩ := Subtype.ext (by simp [η])
    change μ (η (x, 0)) = w₀.1; rw [hη0]
/-- If `K ⊆ X` is nonempty, compact, and starshaped, `C ⊆ Y` is a regular proper cone in a
nontrivial real normed space, and `F : X → Set Y` is `C`-continuous and strictly quasi
`l`-`C`-convexlike on `K` with nonempty `C`-compact values, then `lMinimalSolSet C F K` is
contractible. -/
theorem isContractibleSet_lMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y} (hC : C.IsRegular)
    {F : X → Set Y} {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKstar : IsStarshaped K)
    (hFcont : IsConeContinuousOn C F K) (hFconv : IsStrictlyQuasiLConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty) (hFccomp : ∀ x ∈ K, IsConeCompact C (F x)) :
    IsContractibleSet (lMinimalSolSet C F K) := by
  rw [← lWeakMinimalSolSet_eq_lMinimalSolSet hC.isSalient hFconv hFne hFccomp]
  exact isContractibleSet_lWeakMinimalSolSet hC hKne hKcomp hKstar hFcont hFconv hFne hFccomp
end ContractibilityTheorem

/-! ### Source sign discrepancy witnesses on `[0, ∞) ⊆ ℝ` -/

section LiteralSignCounterexample
section LiteralDefs
variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
/-- Admissible real parameter set `{t : ℝ | y ∈ {t • e} + {a} + C}` with `+ t • e`. -/
def literalLPointSet (C : ProperCone ℝ Y) (e a y : Y) : Set ℝ :=
  {t : ℝ | y ∈ {t • e} + {a} + (C : Set Y)}
lemma literalLPointSet_def (C : ProperCone ℝ Y) (e a y : Y) :
    literalLPointSet C e a y = {t : ℝ | y ∈ {t • e} + {a} + (C : Set Y)} := rfl
@[simp, grind =] lemma mem_literalLPointSet_iff {C : ProperCone ℝ Y} {e a y : Y} {t : ℝ} :
    t ∈ literalLPointSet C e a y ↔ y ∈ {t • e} + {a} + (C : Set Y) := .rfl
/-- Set-indexed scalarization `inf {r ∈ ℝ | y ∈ {r • e} + A + C}` in `EReal` with `+ r • e`. -/
noncomputable def literalLSetScalarize (C : ProperCone ℝ Y) (e : Y) (A : Set Y) (y : Y) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | y ∈ {r • e} + A + (C : Set Y)})
lemma literalLSetScalarize_def (C : ProperCone ℝ Y) (e : Y) (A : Set Y) (y : Y) :
    literalLSetScalarize C e A y =
      sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | y ∈ {r • e} + A + (C : Set Y)}) := rfl
end LiteralDefs
/-- The nonnegative ray `[0, ∞)` in `ℝ` as a proper cone. -/
def lNonnegRayCone : ProperCone ℝ ℝ :=
  { carrier := Set.Ici 0, add_mem' ha hb := add_nonneg ha hb, zero_mem' := le_rfl,
    smul_mem' c _ ha := mul_nonneg c.2 ha, isClosed' := isClosed_Ici }
lemma lNonnegRayCone_def : (lNonnegRayCone : Set ℝ) = Set.Ici 0 := rfl
@[simp, grind =] lemma mem_lNonnegRayCone_iff {x : ℝ} : x ∈ lNonnegRayCone ↔ 0 ≤ x := .rfl
/-- `(1 : ℝ)` lies in the interior of `lNonnegRayCone`. -/
theorem one_mem_interior_lNonnegRayCone : (1 : ℝ) ∈ interior (lNonnegRayCone : Set ℝ) := by
  rw [lNonnegRayCone_def, interior_Ici]; exact zero_lt_one
/-- `lNonnegRayCone` is a regular proper cone in `ℝ`. -/
theorem isRegular_lNonnegRayCone : lNonnegRayCone.IsRegular := by
  rw [ProperCone.isRegular_iff]
  refine ⟨ProperCone.isSalient_iff.mpr fun x hx hnx ↦ ?_,
    ProperCone.isSolid_iff.mpr ⟨1, one_mem_interior_lNonnegRayCone⟩⟩
  rw [mem_lNonnegRayCone_iff] at hx hnx; linarith
/-- On `Y = ℝ` with `lNonnegRayCone = [0, ∞)` and `e = 1`, `literalLPointSet` has no minimum. -/
theorem not_exists_isLeast_literalLPointSet (a y : ℝ) :
    ¬ ∃ m : ℝ, IsLeast (literalLPointSet lNonnegRayCone 1 a y) m := by
  rintro ⟨m, _, hlb⟩
  let t : ℝ := min (m - 1) (y - a)
  have ht_mem : t ∈ literalLPointSet lNonnegRayCone 1 a y := by
    rw [mem_literalLPointSet_iff]
    refine Set.mem_add.mpr ⟨t • (1 : ℝ) + a, Set.mem_add.mpr ⟨t • (1 : ℝ), rfl, a, rfl, rfl⟩,
      y - a - t, ?_, by simp [smul_eq_mul]; ring⟩
    change 0 ≤ y - a - t; linarith [min_le_right (m - 1) (y - a)]
  linarith [hlb ht_mem, min_le_left (m - 1) (y - a)]
/-- On `Y = ℝ` with `lNonnegRayCone` and `e = 1`, `literalLSetScalarize lNonnegRayCone 1 A y = ⊥`
for every nonempty `A ⊆ ℝ`. -/
theorem literalLSetScalarize_eq_bot {A : Set ℝ} (hA : A.Nonempty) (y : ℝ) :
    literalLSetScalarize lNonnegRayCone 1 A y = ⊥ := by
  obtain ⟨a, ha⟩ := hA; rw [eq_bot_iff]
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  rcases eq_top_or_lt_top z with rfl | hz_top
  · exact le_top
  · let x : ℝ := z.toReal
    have hx : (x : EReal) = z := EReal.coe_toReal hz_top.ne hz.ne'
    let r : ℝ := min (x - 1) (y - a)
    have hr_mem : y ∈ {r • (1 : ℝ)} + A + (lNonnegRayCone : Set ℝ) := by
      refine Set.mem_add.mpr ⟨r • (1 : ℝ) + a, Set.mem_add.mpr ⟨r • (1 : ℝ), rfl, a, ha, rfl⟩,
        y - a - r, ?_, by simp [smul_eq_mul]; ring⟩
      change 0 ≤ y - a - r; linarith [min_le_right (x - 1) (y - a)]
    have hle_r : literalLSetScalarize lNonnegRayCone 1 A y ≤ (r : EReal) := by
      rw [literalLSetScalarize_def]; exact sInf_le ⟨r, hr_mem, rfl⟩
    exact hle_r.trans (hx ▸ EReal.coe_le_coe_iff.mpr ((min_le_left _ _).trans (by linarith)))
/-- Strict interior monotonicity fails for `literalLSetScalarize` on `{0}` and `{1}` in `ℝ`. -/
theorem not_strictMono_literalLSetScalarize :
    (1 : ℝ) - 0 ∈ interior (lNonnegRayCone : Set ℝ) ∧
      ¬ (literalLSetScalarize lNonnegRayCone 1 {0} 0 <
          literalLSetScalarize lNonnegRayCone 1 {1} 0) := by
  refine ⟨by simpa using one_mem_interior_lNonnegRayCone, ?_⟩
  rw [literalLSetScalarize_eq_bot (Set.singleton_nonempty 0) 0,
    literalLSetScalarize_eq_bot (Set.singleton_nonempty 1) 0]
  exact lt_irrefl ⊥
end LiteralSignCounterexample

end Papers.arxiv_2311_15185
