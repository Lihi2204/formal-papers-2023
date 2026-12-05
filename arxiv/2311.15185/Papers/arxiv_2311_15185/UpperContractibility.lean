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
# Contractibility of Upper Minimal and Weak Upper Minimal Solution Sets

This module formalizes the nonlinear scalarization calculus for the upper set less relation
`SetLeU` (`≤^u`) and weak upper set less relation `SetLtU` (`≪^u`), culminating in the
contractibility of both the weak `u`-minimal solution set `uWeakMinimalSolSet` (`W_u(F, K)`) and
the `u`-minimal solution set `uMinimalSolSet` (`E_u(F, K)`).

## Main declarations

- `Papers.arxiv_2311_15185.uPointScalarize`, `Papers.arxiv_2311_15185.isLeast_uPointScalarize`,
  `Papers.arxiv_2311_15185.uSetScalarize`, `Papers.arxiv_2311_15185.uOrderScalarize`,
  `Papers.arxiv_2311_15185.uObjScalarize`.
- `Papers.arxiv_2311_15185.uSetScalarize_lt_iff`,
  `Papers.arxiv_2311_15185.uSetScalarize_le_iff`,
  `Papers.arxiv_2311_15185.le_uSetScalarize_iff`,
  `Papers.arxiv_2311_15185.lt_uSetScalarize_iff`,
  `Papers.arxiv_2311_15185.uSetScalarize_eq_iff`.
- `Papers.arxiv_2311_15185.subset_smul_add_sub_interior_of_uOrderScalarize_lt`,
  `Papers.arxiv_2311_15185.setLtU_of_uOrderScalarize_lt_zero`,
  `Papers.arxiv_2311_15185.setLeU_of_uOrderScalarize_lt_zero`,
  `Papers.arxiv_2311_15185.uOrderScalarize_le_iff`.
- `Papers.arxiv_2311_15185.uSetScalarize_le_of_setLeU`,
  `Papers.arxiv_2311_15185.uSetScalarize_lt_of_setLtU`,
  `Papers.arxiv_2311_15185.uSetScalarize_mono_of_sub_mem`,
  `Papers.arxiv_2311_15185.uSetScalarize_strictMono_of_sub_mem_interior`.
- `Papers.arxiv_2311_15185.exists_mem_uOrderScalarize_eq`,
  `Papers.arxiv_2311_15185.uOrderScalarize_le_left_of_setLeU`,
  `Papers.arxiv_2311_15185.uOrderScalarize_ge_right_of_setLeU`,
  `Papers.arxiv_2311_15185.uOrderScalarize_lt_left_of_setLtU`,
  `Papers.arxiv_2311_15185.uOrderScalarize_gt_right_of_setLtU`.
- `Papers.arxiv_2311_15185.not_subset_sub_smul_sub_interior_of_isConeBounded`,
  `Papers.arxiv_2311_15185.uOrderScalarize_self`,
  `Papers.arxiv_2311_15185.continuousOn_uObjScalarize_toReal`,
  `Papers.arxiv_2311_15185.continuousOn_uObjScalarize`,
  `Papers.arxiv_2311_15185.exists_lt_combo_uObjScalarize_toReal`,
  `Papers.arxiv_2311_15185.exists_lt_combo_uObjScalarize`.
- `Papers.arxiv_2311_15185.isContractibleSet_uWeakMinimalSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_uMinimalSolSet`.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2311.15185v1`):
- Lines 435–445: `uPointScalarize`, `isLeast_uPointScalarize`, `uSetScalarize`, `uOrderScalarize`,
  `uObjScalarize`.
- : `uSetScalarize_ne_top`, `uSetScalarize_ne_bot`, `uSetScalarize_lt_iff`,
  `uSetScalarize_le_iff`, `le_uSetScalarize_iff`, `lt_uSetScalarize_iff`, `uSetScalarize_eq_iff`.
- : `subset_smul_add_sub_interior_of_uOrderScalarize_lt`,
  `setLtU_of_uOrderScalarize_lt_zero`, `setLeU_of_uOrderScalarize_lt_zero`.
- : `uOrderScalarize_le_iff`.
- : `uSetScalarize_le_of_setLeU`, `uSetScalarize_lt_of_setLtU`.
- : `uSetScalarize_mono_of_sub_mem`, `uSetScalarize_strictMono_of_sub_mem_interior`.
- : `uOrderScalarize_ne_top`, `uOrderScalarize_ne_bot`,
  `exists_mem_uOrderScalarize_eq`, `uOrderScalarize_le_left_of_setLeU`,
  `uOrderScalarize_ge_right_of_setLeU`, `uOrderScalarize_lt_left_of_setLtU`,
  `uOrderScalarize_gt_right_of_setLtU`.
- , : `not_subset_sub_smul_sub_interior_of_isConeBounded`,
  `uOrderScalarize_self`.
- : `continuousOn_uObjScalarize_toReal`, `continuousOn_uObjScalarize`.
- : `exists_lt_combo_uObjScalarize_toReal`, `exists_lt_combo_uObjScalarize`.
- : `isContractibleSet_uWeakMinimalSolSet`, `isContractibleSet_uMinimalSolSet`.

## Formalization Notes

None.-/

@[expose] public section

open scoped Pointwise Topology unitInterval

namespace Papers.arxiv_2311_15185

/-! ### Nonlinear scalarizing functions for the upper set less relation -/

section GroupHelpers
variable {Y : Type*} [AddCommGroup Y]

private lemma mem_singleton_add_iff {a y : Y} {S : Set Y} :
    y ∈ ({a} : Set Y) + S ↔ y - a ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_add.mpr ⟨a, rfl, y - a, h, add_sub_cancel a y⟩⟩
  rcases Set.mem_add.mp h with ⟨u, hu, s, hs, rfl⟩
  rw [Set.mem_singleton_iff.mp hu, add_sub_cancel_left]; exact hs

private lemma mem_singleton_add_sub_iff {a y : Y} {B K : Set Y} :
    y ∈ ({a} : Set Y) + B - K ↔ ∃ b ∈ B, ∃ c ∈ K, a + b - c = y := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, c, hc, hy⟩ ↦
    Set.mem_sub.mpr ⟨a + b, Set.add_mem_add rfl hb, c, hc, hy⟩⟩
  rcases Set.mem_sub.mp h with ⟨u, hu, c, hc, rfl⟩
  rcases Set.mem_add.mp hu with ⟨v, hv, b, hb, rfl⟩
  exact ⟨b, hb, c, hc, by rw [Set.mem_singleton_iff.mp hv]⟩

end GroupHelpers

section ScalarizationDefs
variable {X Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- Pointwise nonlinear scalarizing function
`φ_{w,b}(y) = sInf {t : ℝ | y ∈ {t • w} + {b} - C}` for the upper set less relation. -/
noncomputable def uPointScalarize (C : ProperCone ℝ Y) (w b y : Y) : ℝ :=
  sInf {t : ℝ | y ∈ {t • w} + {b} - (C : Set Y)}
lemma uPointScalarize_def (C : ProperCone ℝ Y) (w b y : Y) :
    uPointScalarize C w b y = sInf {t : ℝ | y ∈ {t • w} + {b} - (C : Set Y)} := rfl

/-- Set-parametrized nonlinear scalarizing function
`φ_{w,B}(y) = sInf ((↑) '' {t : ℝ | y ∈ {t • w} + B - C})` valued in `EReal`. -/
noncomputable def uSetScalarize (C : ProperCone ℝ Y) (w : Y) (B : Set Y) (y : Y) : EReal :=
  sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | y ∈ {t • w} + B - (C : Set Y)})
lemma uSetScalarize_def (C : ProperCone ℝ Y) (w : Y) (B : Set Y) (y : Y) :
    uSetScalarize C w B y =
      sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | y ∈ {t • w} + B - (C : Set Y)}) := rfl

/-- Nonlinear order scalarizing function `H_w(A, B) = sSup (φ_{w,B} '' A)` for the upper set less
relation, valued in `EReal`. -/
noncomputable def uOrderScalarize (C : ProperCone ℝ Y) (w : Y) (A B : Set Y) : EReal :=
  sSup (uSetScalarize C w B '' A)
lemma uOrderScalarize_def (C : ProperCone ℝ Y) (w : Y) (A B : Set Y) :
    uOrderScalarize C w A B = sSup (uSetScalarize C w B '' A) := rfl

/-- Objective scalarizing function `γ(x, y) = H_w(F(x), F(y))` induced by a set-valued map
`F : X → Set Y`. -/
noncomputable def uObjScalarize (C : ProperCone ℝ Y) (w : Y) (F : X → Set Y) (x y : X) : EReal :=
  uOrderScalarize C w (F x) (F y)
lemma uObjScalarize_def (C : ProperCone ℝ Y) (w : Y) (F : X → Set Y) (x y : X) :
    uObjScalarize C w F x y = uOrderScalarize C w (F x) (F y) := rfl

/-- If `SetLeU C A B`, then `uSetScalarize C w B y ≤ uSetScalarize C w A y`. -/
theorem uSetScalarize_le_of_setLeU {C : ProperCone ℝ Y} {w : Y} {A B : Set Y}
    (hAB : SetLeU C A B) (y : Y) : uSetScalarize C w B y ≤ uSetScalarize C w A y := by
  refine sInf_le_sInf (Set.image_mono fun t ht ↦ ?_)
  obtain ⟨a, ha, c₁, hc₁, rfl⟩ := mem_singleton_add_sub_iff.mp ht
  rcases Set.mem_sub.mp ((setLeU_iff.mp hAB) ha) with ⟨b, hb, c₂, hc₂, rfl⟩
  exact mem_singleton_add_sub_iff.mpr ⟨b, hb, c₂ + c₁, C.add_mem hc₂ hc₁, by abel⟩

/-- If `y₂ - y₁ ∈ C`, then `uSetScalarize C w B y₁ ≤ uSetScalarize C w B y₂`. -/
theorem uSetScalarize_mono_of_sub_mem {C : ProperCone ℝ Y} {w : Y} {B : Set Y} {y₁ y₂ : Y}
    (hy : y₂ - y₁ ∈ C) : uSetScalarize C w B y₁ ≤ uSetScalarize C w B y₂ := by
  refine sInf_le_sInf (Set.image_mono fun t ht ↦ ?_)
  obtain ⟨b, hb, c, hc, hy₂⟩ := mem_singleton_add_sub_iff.mp ht
  refine mem_singleton_add_sub_iff.mpr ⟨b, hb, c + (y₂ - y₁), C.add_mem hc hy, ?_⟩
  rw [show t • w + b - (c + (y₂ - y₁)) = (t • w + b - c) - (y₂ - y₁) by abel, hy₂, sub_sub_cancel]

/-- Left monotonicity of `uOrderScalarize` with respect to `SetLeU`. -/
theorem uOrderScalarize_le_left_of_setLeU {C : ProperCone ℝ Y} {w : Y} {D Q B : Set Y}
    (hDQ : SetLeU C D Q) : uOrderScalarize C w D B ≤ uOrderScalarize C w Q B := by
  refine sSup_le ?_; rintro _ ⟨d, hd, rfl⟩
  rcases Set.mem_sub.mp ((setLeU_iff.mp hDQ) hd) with ⟨q, hq, c, hc, rfl⟩
  have hqd : q - (q - c) ∈ C := by rw [sub_sub_cancel]; exact hc
  exact (uSetScalarize_mono_of_sub_mem hqd).trans (le_sSup (Set.mem_image_of_mem _ hq))

/-- Right antitonicity of `uOrderScalarize` with respect to `SetLeU`. -/
theorem uOrderScalarize_ge_right_of_setLeU {C : ProperCone ℝ Y} {w : Y} {A D Q : Set Y}
    (hDQ : SetLeU C D Q) : uOrderScalarize C w A Q ≤ uOrderScalarize C w A D := by
  refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
  exact (uSetScalarize_le_of_setLeU hDQ a).trans (le_sSup (Set.mem_image_of_mem _ ha))
end ScalarizationDefs

/-! ### Level-set characterizations, finiteness, and strict monotonicity in normed spaces -/

section ScalarizationNormed
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma smul_mem_interior_of_pos {C : ProperCone ℝ Y} {t : ℝ} (ht : 0 < t)
    {w : Y} (hw : w ∈ interior (C : Set Y)) : t • w ∈ interior (C : Set Y) := by
  let φ : Y ≃ₜ Y := Homeomorph.smulOfNeZero t ht.ne'
  refine interior_mono ?_ (by rw [← φ.image_interior]; exact ⟨w, hw, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩; exact C.smul_mem hy ht.le

private lemma subset_smul_add_sub_trans {C : ProperCone ℝ Y} {w : Y} {A₁ A₂ A₃ : Set Y}
    {t₁ t₂ : ℝ} (h₁ : A₁ ⊆ {t₁ • w} + A₂ - (C : Set Y))
    (h₂ : A₂ ⊆ {t₂ • w} + A₃ - (C : Set Y)) :
    A₁ ⊆ {(t₁ + t₂) • w} + A₃ - (C : Set Y) := by
  intro a₁ ha₁
  obtain ⟨a₂, ha₂, c₁, hc₁, rfl⟩ := mem_singleton_add_sub_iff.mp (h₁ ha₁)
  obtain ⟨a₃, ha₃, c₂, hc₂, rfl⟩ := mem_singleton_add_sub_iff.mp (h₂ ha₂)
  refine mem_singleton_add_sub_iff.mpr ⟨a₃, ha₃, c₂ + c₁, C.add_mem hc₂ hc₁, ?_⟩
  rw [add_smul]; abel

private lemma exists_real_mem_smul_sub_cone {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) (b y : Y) : ∃ t : ℝ, t • w + b - y ∈ C := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  let t : ℝ := ‖y - b‖ / r + 1
  have ht : 0 < t := by positivity
  have hmem : w - t⁻¹ • (y - b) ∈ C := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht, add_mul,
      div_mul_cancel₀ _ hr.ne', one_mul]; linarith)
  have hsmul := C.smul_mem hmem ht.le
  rw [smul_sub, smul_inv_smul₀ ht.ne', sub_sub_eq_add_sub] at hsmul
  exact ⟨t, hsmul⟩

/-- For a regular proper cone `C` in a nontrivial real normed space and `w ∈ interior C`, the
infimum defining `uPointScalarize C w b y` is attained as a minimum. -/
theorem isLeast_uPointScalarize [Nontrivial Y] {C : ProperCone ℝ Y} {w : Y}
    (hC : C.IsRegular) (hw : w ∈ interior (C : Set Y)) (b y : Y) :
    IsLeast {t : ℝ | y ∈ {t • w} + {b} - (C : Set Y)} (uPointScalarize C w b y) := by
  let S : Set ℝ := {t : ℝ | y ∈ {t • w} + {b} - (C : Set Y)}
  have hS_eq : S = (fun t : ℝ ↦ t • w + b - y) ⁻¹' (C : Set Y) := by
    ext t
    refine ⟨fun h ↦ ?_, fun h ↦ mem_singleton_add_sub_iff.mpr ⟨b, rfl, t • w + b - y, h,
      sub_sub_cancel _ _⟩⟩
    obtain ⟨b', hb', c, hc, rfl⟩ := mem_singleton_add_sub_iff.mp h
    rw [Set.mem_singleton_iff.mp hb']
    simpa only [Set.mem_preimage, sub_sub_cancel] using hc
  have hclosed : IsClosed S := hS_eq ▸ C.isClosed.preimage
    (((continuous_id.smul continuous_const).add continuous_const).sub continuous_const)
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := exists_real_mem_smul_sub_cone hw b y
    exact ⟨t, by rw [hS_eq]; exact ht⟩
  have hbdd : BddBelow S := by
    obtain ⟨f, hf⟩ := (isConeBase_dualBase hC hw).1
    rw [mem_dualBase_iff] at hf
    refine ⟨f (y - b), fun t ht ↦ ?_⟩
    rw [hS_eq] at ht
    have h0 : 0 ≤ f (t • w + b - y) := hf.1 ht
    rw [map_sub, map_add, map_smul, smul_eq_mul, hf.2, mul_one] at h0
    rw [map_sub]; linarith
  exact ⟨hclosed.csInf_mem hne hbdd, fun _ ht ↦ csInf_le hbdd ht⟩

/-- When `w ∈ interior C` and `B` is nonempty, `uSetScalarize C w B y` is bounded above (`≠ ⊤`). -/
theorem uSetScalarize_ne_top {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {B : Set Y} (hB : B.Nonempty) (y : Y) : uSetScalarize C w B y ≠ ⊤ := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨t, ht⟩ := exists_real_mem_smul_sub_cone hw b y
  have hmem : t ∈ {s : ℝ | y ∈ {s • w} + B - (C : Set Y)} :=
    mem_singleton_add_sub_iff.mpr ⟨b, hb, t • w + b - y, ht, sub_sub_cancel _ _⟩
  exact ((sInf_le (Set.mem_image_of_mem _ hmem)).trans_lt (EReal.coe_lt_top t)).ne

/-- When `w ∈ interior C` and `B` is `negCone C`-proper, `uSetScalarize C w B y` is bounded below
(`≠ ⊥`). -/
theorem uSetScalarize_ne_bot {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {B : Set Y} (hBprop : IsConeProper (negCone C) B) (y : Y) : uSetScalarize C w B y ≠ ⊥ := by
  rw [isConeProper_iff, coe_negCone C, ← sub_eq_add_neg] at hBprop
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Y, z₀ ∉ B - (C : Set Y) := by
    by_contra! hall; exact hBprop (Set.eq_univ_of_forall hall)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  let K : ℝ := ‖y - z₀‖ / δ + 1
  have hle : ((-K : ℝ) : EReal) ≤ uSetScalarize C w B y := by
    refine le_sInf ?_; rintro _ ⟨t, ht, rfl⟩
    rw [EReal.coe_le_coe_iff]; by_contra! hlt
    have hpos : 0 < -t := by linarith [show 0 < K by positivity]
    have hK_lt : K < -t := by linarith
    obtain ⟨b, hb, c₁, hc₁, hy⟩ := mem_singleton_add_sub_iff.mp ht
    have hw_mem : w + (-t)⁻¹ • (y - z₀) ∈ C := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_lt_iff₀ hpos]
      have h1 : K * δ < (-t) * δ := mul_lt_mul_of_pos_right hK_lt hδ
      have h2 : K * δ = ‖y - z₀‖ + δ := by dsimp [K]; field_simp
      linarith)
    have hbz : b - z₀ ∈ C := by
      have hsmul := C.smul_mem hw_mem hpos.le
      rw [smul_add, smul_inv_smul₀ hpos.ne', neg_smul] at hsmul
      rw [show b - z₀ = c₁ + (-(t • w) + (y - z₀)) by rw [← hy]; abel]
      exact C.add_mem hc₁ hsmul
    exact hz₀ (Set.mem_sub.mpr ⟨b, hb, b - z₀, hbz, sub_sub_cancel b z₀⟩)
  exact ((EReal.bot_lt_coe (-K)).trans_le hle).ne'

/-- Strict sublevel-set characterization of `uSetScalarize`:
`uSetScalarize C w B y < r ↔ y ∈ {r • w} + B - interior C`. -/
theorem uSetScalarize_lt_iff {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {B : Set Y} (r : ℝ) (y : Y) :
    uSetScalarize C w B y < (r : EReal) ↔ y ∈ {r • w} + B - interior (C : Set Y) := by
  rw [uSetScalarize_def, sInf_lt_iff]
  refine ⟨fun ⟨_, ⟨t, ht, rfl⟩, htr⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [EReal.coe_lt_coe_iff] at htr
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_singleton_add_sub_iff.mp ht
    refine mem_singleton_add_sub_iff.mpr ⟨b, hb, c + (r - t) • w,
      add_interior_subset_interior
        (Set.add_mem_add hc (smul_mem_interior_of_pos (sub_pos.mpr htr) hw)), ?_⟩
    rw [sub_smul]; abel
  · obtain ⟨b, hb, c, hc, rfl⟩ := mem_singleton_add_sub_iff.mp hy
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    let ε : ℝ := δ / (2 * (‖w‖ + 1))
    have hε : 0 < ε := by positivity
    have hc' : c - ε • w ∈ C := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hε.le]
      calc
        ε * ‖w‖ ≤ ε * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = δ / 2 := by dsimp [ε]; field_simp
        _ < δ := half_lt_self hδ)
    refine ⟨((r - ε : ℝ) : EReal), ⟨r - ε, ?_, rfl⟩, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    refine mem_singleton_add_sub_iff.mpr ⟨b, hb, c - ε • w, hc', ?_⟩
    rw [sub_smul]; abel

/-- Closed sublevel-set characterization of `uSetScalarize`:
`uSetScalarize C w B y ≤ r ↔ y ∈ {r • w} + closure (B - C)`. -/
theorem uSetScalarize_le_iff {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {B : Set Y} (r : ℝ) (y : Y) :
    uSetScalarize C w B y ≤ (r : EReal) ↔ y ∈ {r • w} + closure (B - (C : Set Y)) := by
  have hle_forall : ∀ x : EReal, x ≤ (r : EReal) ↔ ∀ s : ℝ, r < s → x < (s : EReal) := by
    intro x; induction x with
    | bot => simp
    | top =>
      exact ⟨fun h ↦ absurd (top_le_iff.mp h) (EReal.coe_ne_top r),
        fun h ↦ absurd (h (r + 1) (lt_add_one r)) not_top_lt⟩
    | coe a =>
      simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff]
      refine ⟨fun h s hrs ↦ h.trans_lt hrs, fun h ↦ ?_⟩
      by_contra! hgt; exact lt_irrefl a (h a hgt)
  rw [hle_forall, mem_singleton_add_iff, Metric.mem_closure_iff]
  simp_rw [uSetScalarize_lt_iff hw]
  refine ⟨fun h δ hδ ↦ ?_, fun h s hrs ↦ ?_⟩
  · let ε : ℝ := δ / (2 * (‖w‖ + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨b, hb, c, hc, hy⟩ := mem_singleton_add_sub_iff.mp (h (r + ε) (by linarith))
    refine ⟨b - c, Set.sub_mem_sub hb (interior_subset hc), ?_⟩
    rw [dist_eq_norm, show y - r • w - (b - c) = ε • w by rw [← hy, add_smul]; abel,
      norm_smul, Real.norm_of_nonneg hε.le]
    calc
      ε * ‖w‖ ≤ ε * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = δ / 2 := by dsimp [ε]; field_simp
      _ < δ := half_lt_self hδ
  · have hsw : (s - r) • w ∈ interior (C : Set Y) :=
      smul_mem_interior_of_pos (sub_pos.mpr hrs) hw
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ((s - r) • w) hsw
    obtain ⟨z, hz, hdist⟩ := h δ hδ
    rcases Set.mem_sub.mp hz with ⟨b, hb, c, hc, rfl⟩
    have hu_int : (s - r) • w + ((b - c) - (y - r • w)) ∈ interior (C : Set Y) := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [dist_comm, dist_eq_norm] at hdist)
    refine mem_singleton_add_sub_iff.mpr ⟨b, hb, c + ((s - r) • w + ((b - c) - (y - r • w))),
      add_interior_subset_interior (Set.add_mem_add hc hu_int), ?_⟩
    rw [sub_smul]; abel

/-- Closed superlevel-set characterization of `uSetScalarize`:
`r ≤ uSetScalarize C w B y ↔ y ∉ {r • w} + B - interior C`. -/
theorem le_uSetScalarize_iff {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {B : Set Y} (r : ℝ) (y : Y) :
    (r : EReal) ≤ uSetScalarize C w B y ↔ y ∉ {r • w} + B - interior (C : Set Y) := by
  rw [← not_lt, uSetScalarize_lt_iff hw]

/-- Strict superlevel-set characterization of `uSetScalarize`:
`r < uSetScalarize C w B y ↔ y ∉ {r • w} + closure (B - C)`. -/
theorem lt_uSetScalarize_iff {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {B : Set Y} (r : ℝ) (y : Y) :
    (r : EReal) < uSetScalarize C w B y ↔ y ∉ {r • w} + closure (B - (C : Set Y)) := by
  rw [← not_le, uSetScalarize_le_iff hw]

/-- Level-set characterization of `uSetScalarize`:
`uSetScalarize C w B y = r ↔ y ∈ {r • w} + frontier (B - C)`. -/
theorem uSetScalarize_eq_iff {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {B : Set Y} (r : ℝ) (y : Y) :
    uSetScalarize C w B y = (r : EReal) ↔ y ∈ {r • w} + frontier (B - (C : Set Y)) := by
  rw [le_antisymm_iff, uSetScalarize_le_iff hw, le_uSetScalarize_iff hw, add_sub_assoc,
    ← interior_sub_cone_eq B ⟨w, hw⟩, mem_singleton_add_iff, mem_singleton_add_iff,
    mem_singleton_add_iff]; rfl

/-- If `uOrderScalarize C w A B < r`, then `A ⊆ {r • w} + B - interior C`. -/
theorem subset_smul_add_sub_interior_of_uOrderScalarize_lt {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {A B : Set Y} {r : ℝ}
    (hlt : uOrderScalarize C w A B < (r : EReal)) :
    A ⊆ {r • w} + B - interior (C : Set Y) := fun a ha ↦
  (uSetScalarize_lt_iff hw r a).mp ((le_sSup (Set.mem_image_of_mem _ ha)).trans_lt hlt)

/-- If `uOrderScalarize C w A B < 0`, then `SetLtU C A B`. -/
theorem setLtU_of_uOrderScalarize_lt_zero {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {A B : Set Y} (hlt : uOrderScalarize C w A B < 0) :
    SetLtU C A B := by
  rw [setLtU_iff]
  have hsub := subset_smul_add_sub_interior_of_uOrderScalarize_lt hw (r := 0)
    (by simpa only [EReal.coe_zero] using hlt)
  simpa only [zero_smul, Set.singleton_zero, zero_add] using hsub

/-- If `uOrderScalarize C w A B < 0`, then `SetLeU C A B`. -/
theorem setLeU_of_uOrderScalarize_lt_zero {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {A B : Set Y} (hlt : uOrderScalarize C w A B < 0) :
    SetLeU C A B := by
  rw [setLeU_iff]
  exact ((setLtU_iff.mp (setLtU_of_uOrderScalarize_lt_zero hw hlt))).trans
    (Set.sub_subset_sub_left interior_subset)

/-- Sublevel characterization of `uOrderScalarize`:
`uOrderScalarize C w A B ≤ r ↔ A ⊆ {r • w} + closure (B - C)`. -/
theorem uOrderScalarize_le_iff {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {A B : Set Y} (r : ℝ) :
    uOrderScalarize C w A B ≤ (r : EReal) ↔ A ⊆ {r • w} + closure (B - (C : Set Y)) := by
  rw [uOrderScalarize_def, sSup_le_iff]
  refine ⟨fun h a ha ↦ (uSetScalarize_le_iff hw r a).mp (h _ (Set.mem_image_of_mem _ ha)), ?_⟩
  rintro h _ ⟨a, ha, rfl⟩
  exact (uSetScalarize_le_iff hw r a).mpr (h ha)

/-- Strict antitonicity of `uSetScalarize` in the set argument under `SetLtU` when `A` is nonempty,
`negCone C`-proper, and `negCone C`-closed. -/
theorem uSetScalarize_lt_of_setLtU {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {A B : Set Y} (hA : A.Nonempty)
    (hAprop : IsConeProper (negCone C) A) (hAclosed : IsConeClosed (negCone C) A)
    (hlt : SetLtU C A B) (y : Y) :
    uSetScalarize C w B y < uSetScalarize C w A y := by
  let α : ℝ := (uSetScalarize C w A y).toReal
  have hα : uSetScalarize C w A y = (α : EReal) :=
    (EReal.coe_toReal (uSetScalarize_ne_top hw hA y) (uSetScalarize_ne_bot hw hAprop y)).symm
  have hclosed : IsClosed (A - (C : Set Y)) := by
    rw [sub_eq_add_neg, ← coe_negCone C, ← isConeClosed_iff]; exact hAclosed
  have hyA : y ∈ {α • w} + A - (C : Set Y) := by
    have hmem := (uSetScalarize_le_iff hw α y).mp hα.le
    rwa [hclosed.closure_eq, ← add_sub_assoc] at hmem
  obtain ⟨a, ha, c₁, hc₁, hy_eq⟩ := mem_singleton_add_sub_iff.mp hyA
  rcases Set.mem_sub.mp ((setLtU_iff.mp hlt) ha) with ⟨b, hb, c₂, hc₂, rfl⟩
  exact hα ▸ (uSetScalarize_lt_iff hw α y).mpr (mem_singleton_add_sub_iff.mpr ⟨b, hb, c₂ + c₁,
    interior_add_subset_interior (Set.add_mem_add hc₂ hc₁), by rw [← hy_eq]; abel⟩)

/-- Strict monotonicity of `uSetScalarize C w B` along `interior C` when `B` is nonempty,
`negCone C`-proper, and `negCone C`-closed. -/
theorem uSetScalarize_strictMono_of_sub_mem_interior {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {B : Set Y} (hB : B.Nonempty)
    (hBprop : IsConeProper (negCone C) B) (hBclosed : IsConeClosed (negCone C) B)
    {y₁ y₂ : Y} (hy : y₂ - y₁ ∈ interior (C : Set Y)) :
    uSetScalarize C w B y₁ < uSetScalarize C w B y₂ := by
  let α : ℝ := (uSetScalarize C w B y₂).toReal
  have hα : uSetScalarize C w B y₂ = (α : EReal) :=
    (EReal.coe_toReal (uSetScalarize_ne_top hw hB y₂) (uSetScalarize_ne_bot hw hBprop y₂)).symm
  have hclosed : IsClosed (B - (C : Set Y)) := by
    rw [sub_eq_add_neg, ← coe_negCone C, ← isConeClosed_iff]; exact hBclosed
  have hy₂ : y₂ ∈ {α • w} + B - (C : Set Y) := by
    have hmem := (uSetScalarize_le_iff hw α y₂).mp hα.le
    rwa [hclosed.closure_eq, ← add_sub_assoc] at hmem
  obtain ⟨b, hb, c, hc, hy₂_eq⟩ := mem_singleton_add_sub_iff.mp hy₂
  refine hα ▸ (uSetScalarize_lt_iff hw α y₁).mpr (mem_singleton_add_sub_iff.mpr ⟨b, hb,
    c + (y₂ - y₁), add_interior_subset_interior (Set.add_mem_add hc hy), ?_⟩)
  rw [show α • w + b - (c + (y₂ - y₁)) = (α • w + b - c) - (y₂ - y₁) by abel, hy₂_eq,
    sub_sub_cancel]

/-! ### Attainment, strict set-order comparisons, and self-scalarization -/

private lemma isOpen_smul_add_sub_interior (C : ProperCone ℝ Y) (w : Y) (B : Set Y) (r : ℝ) :
    IsOpen ({r • w} + B - interior (C : Set Y)) := by
  rw [sub_eq_add_neg]; exact isOpen_interior.neg.add_left

private lemma smul_add_sub_interior_add_neg_subset (C : ProperCone ℝ Y) (w : Y) (B : Set Y)
    (r : ℝ) : ({r • w} + B - interior (C : Set Y)) + (negCone C : Set Y) ⊆
      {r • w} + B - interior (C : Set Y) := by
  intro z hz
  rcases Set.mem_add.mp hz with ⟨v, hv, d, hd, rfl⟩
  rcases Set.mem_sub.mp hv with ⟨u, hu, c, hc, rfl⟩
  exact Set.mem_sub.mpr ⟨u, hu, c + -d,
    interior_add_subset_interior (Set.add_mem_add hc (mem_negCone.mp hd)), by abel⟩

/-- When `w ∈ interior C`, `D` is `negCone C`-compact, and `B` is nonempty, `uOrderScalarize C w D
B`
 is
bounded above (`≠ ⊤`). -/
theorem uOrderScalarize_ne_top {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {D B : Set Y} (hDcomp : IsConeCompact (negCone C) D) (hB : B.Nonempty) :
    uOrderScalarize C w D B ≠ ⊤ := by
  let V : ℕ → Set Y := fun n ↦ {(n : ℝ) • w} + B - interior (C : Set Y)
  have hcov : D ⊆ ⋃ n : ℕ, (V n + (negCone C : Set Y)) := fun x _ ↦ by
    have htop := uSetScalarize_ne_top hw hB x
    have hex : ∃ n : ℕ, uSetScalarize C w B x < ((n : ℝ) : EReal) := by
      induction hval : uSetScalarize C w B x with
      | bot => exact ⟨0, by simp⟩
      | top => exact (htop hval).elim
      | coe r => obtain ⟨n, hn⟩ := exists_nat_gt r; exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩
    obtain ⟨n, hn⟩ := hex
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_add.mpr
      ⟨x, (uSetScalarize_lt_iff hw (n : ℝ) x).mp hn, 0, (negCone C).zero_mem, add_zero x⟩⟩
  obtain ⟨t, ht⟩ := hDcomp.elim_finite_subcover V
    (fun n ↦ isOpen_smul_add_sub_interior C w B n) hcov
  let N : ℕ := t.sup id
  have hle : uOrderScalarize C w D B ≤ ((N : ℝ) : EReal) := by
    refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp (ht hx) with ⟨n, hnt, hxn⟩
    have hxV : x ∈ V n := smul_add_sub_interior_add_neg_subset C w B n hxn
    have hnN : ((n : ℝ) : EReal) ≤ ((N : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by exact_mod_cast Finset.le_sup (f := id) hnt)
    exact ((uSetScalarize_lt_iff hw (n : ℝ) x).mpr hxV).le.trans hnN
  exact (hle.trans_lt (EReal.coe_lt_top N)).ne

/-- When `w ∈ interior C`, `D` is nonempty, and `B` is `negCone C`-proper, `uOrderScalarize C w D B`
is
bounded below (`≠ ⊥`). -/
theorem uOrderScalarize_ne_bot {C : ProperCone ℝ Y} {w : Y} (hw : w ∈ interior (C : Set Y))
    {D B : Set Y} (hD : D.Nonempty) (hBprop : IsConeProper (negCone C) B) :
    uOrderScalarize C w D B ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hD
  exact ((bot_lt_iff_ne_bot.mpr (uSetScalarize_ne_bot hw hBprop x₀)).trans_le
    (le_sSup (Set.mem_image_of_mem _ hx₀))).ne'

/-- When `w ∈ interior C`, `D` is nonempty and `negCone C`-compact, and `B` is nonempty and
`negCone C`-proper, the supremum defining `uOrderScalarize C w D B` is attained at some `x₀ ∈ D`. -/
theorem exists_mem_uOrderScalarize_eq {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {D B : Set Y} (hD : D.Nonempty)
    (hDcomp : IsConeCompact (negCone C) D) (hB : B.Nonempty) (hBprop : IsConeProper (negCone C) B) :
    ∃ x₀ ∈ D, uOrderScalarize C w D B = uSetScalarize C w B x₀ := by
  let m : ℝ := (uOrderScalarize C w D B).toReal
  have hm : uOrderScalarize C w D B = (m : EReal) :=
    (EReal.coe_toReal (uOrderScalarize_ne_top hw hDcomp hB)
      (uOrderScalarize_ne_bot hw hD hBprop)).symm
  by_contra! hno
  let W : ℕ → Set Y := fun n ↦ {(m - 1 / ((n : ℝ) + 1)) • w} + B - interior (C : Set Y)
  have hcov : D ⊆ ⋃ n : ℕ, (W n + (negCone C : Set Y)) := fun x hx ↦ by
    have hlt_m : uSetScalarize C w B x < (m : EReal) :=
      hm ▸ lt_of_le_of_ne (le_sSup (Set.mem_image_of_mem _ hx)) (hno x hx).symm
    let rx : ℝ := (uSetScalarize C w B x).toReal
    have hrx : uSetScalarize C w B x = (rx : EReal) :=
      (EReal.coe_toReal (uSetScalarize_ne_top hw hB x) (uSetScalarize_ne_bot hw hBprop x)).symm
    have hrx_lt : rx < m := EReal.coe_lt_coe_iff.mp (hrx ▸ hlt_m)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (m - rx))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 1) < m - rx := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < (n : ℝ) * (m - rx) := (div_lt_iff₀ (sub_pos.mpr hrx_lt)).mp hn
      nlinarith [sub_pos.mpr hrx_lt]
    have hxW : x ∈ W n := (uSetScalarize_lt_iff hw _ x).mp
      (hrx ▸ EReal.coe_lt_coe_iff.mpr (by linarith))
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_add.mpr ⟨x, hxW, 0, (negCone C).zero_mem, add_zero x⟩⟩
  obtain ⟨s, hs⟩ := hDcomp.elim_finite_subcover W
    (fun n ↦ isOpen_smul_add_sub_interior C w B _) hcov
  let K : ℕ := s.sup id
  have hle : uOrderScalarize C w D B ≤ ((m - 1 / ((K : ℝ) + 1) : ℝ) : EReal) := by
    refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp (hs hx) with ⟨n, hns, hxn⟩
    have hxW : x ∈ W n := smul_add_sub_interior_add_neg_subset C w B _ hxn
    have hnK : (n : ℝ) + 1 ≤ (K : ℝ) + 1 := by
      have h0 : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hns
      linarith
    have hstep : ((m - 1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤
        ((m - 1 / ((K : ℝ) + 1) : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) hnK]
    exact ((uSetScalarize_lt_iff hw _ x).mpr hxW).le.trans hstep
  rw [hm, EReal.coe_le_coe_iff] at hle
  linarith [show (0 : ℝ) < 1 / ((K : ℝ) + 1) by positivity]

/-- Strict left monotonicity of `uOrderScalarize` under `SetLtU C D Q` when `D` is nonempty and
`negCone C`-compact and `B` is nonempty, `negCone C`-proper, and `negCone C`-closed. -/
theorem uOrderScalarize_lt_left_of_setLtU {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {D Q B : Set Y} (hD : D.Nonempty)
    (hDcomp : IsConeCompact (negCone C) D) (hB : B.Nonempty) (hBprop : IsConeProper (negCone C) B)
    (hBclosed : IsConeClosed (negCone C) B) (hlt : SetLtU C D Q) :
    uOrderScalarize C w D B < uOrderScalarize C w Q B := by
  obtain ⟨x₀, hx₀, heq⟩ := exists_mem_uOrderScalarize_eq hw hD hDcomp hB hBprop
  rw [setLtU_iff] at hlt
  rcases Set.mem_sub.mp (hlt hx₀) with ⟨y₀, hy₀, c, hc, rfl⟩
  have hyx : y₀ - (y₀ - c) ∈ interior (C : Set Y) := by simpa only [sub_sub_cancel] using hc
  exact heq ▸ (uSetScalarize_strictMono_of_sub_mem_interior hw hB hBprop hBclosed hyx).trans_le
    (le_sSup (Set.mem_image_of_mem _ hy₀))

/-- Strict right antitonicity of `uOrderScalarize` under `SetLtU C D Q` when `A` is nonempty and
`negCone C`-compact, `D` is nonempty, `negCone C`-proper, and `negCone C`-closed, and `Q` is
nonempty and
`negCone C`-proper. -/
theorem uOrderScalarize_gt_right_of_setLtU {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {A D Q : Set Y} (hA : A.Nonempty)
    (hAcomp : IsConeCompact (negCone C) A) (hD : D.Nonempty) (hDprop : IsConeProper (negCone C) D)
    (hDclosed : IsConeClosed (negCone C) D) (hQ : Q.Nonempty) (hQprop : IsConeProper (negCone C) Q)
    (hlt : SetLtU C D Q) :
    uOrderScalarize C w A Q < uOrderScalarize C w A D := by
  obtain ⟨a₀, ha₀, heq⟩ := exists_mem_uOrderScalarize_eq hw hA hAcomp hQ hQprop
  exact heq ▸ (uSetScalarize_lt_of_setLtU hw hD hDprop hDclosed hlt a₀).trans_le
    (le_sSup (Set.mem_image_of_mem _ ha₀))

/-- No nonempty `negCone C`-bounded subset `A` of a nontrivial real normed space with regular cone
`C`
and `w ∈ interior C` satisfies `A ⊆ A - {r • w} - interior C` for `r > 0`. -/
theorem not_subset_sub_smul_sub_interior_of_isConeBounded [Nontrivial Y]
    {C : ProperCone ℝ Y} {w : Y} (hC : C.IsRegular) (hw : w ∈ interior (C : Set Y))
    {A : Set Y} (hA : A.Nonempty) (hbdd : IsConeBounded (negCone C) A) {r : ℝ} (hr : 0 < r) :
    ¬ (A ⊆ A - {r • w} - interior (C : Set Y)) := by
  intro hsub
  obtain ⟨y₀, hy₀⟩ := coneUpperSection_nonempty_of_isConeBounded_neg ⟨w, hw⟩ hbdd
  obtain ⟨f, hf⟩ := (isConeBase_dualBase hC hw).1
  rw [mem_dualBase_iff] at hf
  obtain ⟨a₀, ha₀⟩ := hA
  have hstep : ∀ n : ℕ, ∃ a ∈ A, f a₀ + (n : ℝ) * r ≤ f a := fun n ↦ by
    induction n with
    | zero => exact ⟨a₀, ha₀, by simp⟩
    | succ k ih =>
      obtain ⟨a, ha, hfa⟩ := ih
      rcases Set.mem_sub.mp (hsub ha) with ⟨u, hu, c, hc, ha_eq⟩
      rcases Set.mem_sub.mp hu with ⟨a', ha', v, hv, rfl⟩
      rw [Set.mem_singleton_iff.mp hv] at ha_eq
      have hfc : 0 ≤ f c := hf.1 (interior_subset hc)
      have hfa' : f a + r ≤ f a' := by
        have h := congrArg f ha_eq
        rw [map_sub, map_sub, map_smul, smul_eq_mul, hf.2, mul_one] at h
        linarith
      exact ⟨a', ha', by push_cast; linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((f y₀ - f a₀) / r)
  obtain ⟨a, ha, hfa⟩ := hstep n
  have hfy₀ : f a ≤ f y₀ := by
    have h0 : 0 ≤ f (y₀ - a) := hf.1 (mem_coneUpperSection_iff.mp hy₀ a ha)
    rw [map_sub] at h0; linarith
  linarith [(div_lt_iff₀ hr).mp hn]

/-- For any nonempty `negCone C`-bounded subset `A` of a nontrivial real normed space with regular
cone
`C` and `w ∈ interior C`, `uOrderScalarize C w A A = 0`. -/
theorem uOrderScalarize_self [Nontrivial Y] {C : ProperCone ℝ Y} {w : Y}
    (hC : C.IsRegular) (hw : w ∈ interior (C : Set Y))
    {A : Set Y} (hA : A.Nonempty) (hbdd : IsConeBounded (negCone C) A) :
    uOrderScalarize C w A A = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← EReal.coe_zero, uOrderScalarize_le_iff hw 0]
    intro a ha
    rw [zero_smul, Set.singleton_zero, zero_add]
    exact subset_closure (Set.mem_sub.mpr ⟨a, ha, 0, C.zero_mem, sub_zero a⟩)
  · by_contra! hlt
    have hex : ∃ β > (0 : ℝ), uOrderScalarize C w A A < ((-β : ℝ) : EReal) := by
      induction hval : uOrderScalarize C w A A with
      | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe (-1)⟩
      | top => rw [hval] at hlt; exact (not_top_lt hlt).elim
      | coe s =>
        rw [hval, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
        exact ⟨-s / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    obtain ⟨β, hβ, hβlt⟩ := hex
    have hsub := subset_smul_add_sub_interior_of_uOrderScalarize_lt hw hβlt
    have heq : {(-β) • w} + A = A - {β • w} := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases Set.mem_add.mp hz with ⟨v, hv, a, ha, rfl⟩
        rw [Set.mem_singleton_iff.mp hv, neg_smul]
        exact Set.mem_sub.mpr ⟨a, ha, β • w, rfl, by abel⟩
      · rcases Set.mem_sub.mp hz with ⟨a, ha, v, hv, rfl⟩
        rw [Set.mem_singleton_iff.mp hv]
        exact Set.mem_add.mpr ⟨(-β) • w, rfl, a, ha, by rw [neg_smul]; abel⟩
    rw [heq] at hsub
    exact not_subset_sub_smul_sub_interior_of_isConeBounded hC hw hA hbdd hβ hsub
end ScalarizationNormed

/-! ### Continuity and strict quasi-convexlikeness of `uObjScalarize` -/

section Continuity
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma eventually_finset_all {α β : Type*} {l : Filter α} (s : Finset β)
    {P : β → α → Prop} (h : ∀ b ∈ s, ∀ᶠ x in l, P b x) : ∀ᶠ x in l, ∀ b ∈ s, P b x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b₀ t _ ih =>
    filter_upwards [h b₀ (Finset.mem_insert_self b₀ t),
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)] with x hx₀ hxt b hb
    rcases Finset.mem_insert.mp hb with rfl | hbt; · exact hx₀
    exact hxt b hbt

private lemma eventually_subset_smul_add_sub_of_usc {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X} {u₀ : X}
    (husc : IsConeUSCWithinAt (negCone C) F K u₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝[K] u₀, F u ⊆ {δ • w} + F u₀ - (C : Set Y) := by
  let V : Set Y := {δ • w} + F u₀ - interior (C : Set Y)
  have hFu₀ : F u₀ ⊆ V := fun a ha ↦ mem_singleton_add_sub_iff.mpr
    ⟨a, ha, δ • w, smul_mem_interior_of_pos hδ hw, add_sub_cancel_left (δ • w) a⟩
  filter_upwards [(isConeUSCWithinAt_iff.mp husc) V
    ((isOpen_smul_add_sub_interior C w (F u₀) δ).mem_nhdsSet.mpr hFu₀)] with u hu
  exact hu.trans ((smul_add_sub_interior_add_neg_subset C w (F u₀) δ).trans
    (Set.sub_subset_sub_left interior_subset))

private lemma eventually_subset_smul_add_sub_of_lsc {C : ProperCone ℝ Y} {w : Y}
    (hw : w ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X} {u₀ : X}
    (hlsc : IsConeLSCWithinAt (negCone C) F K u₀) (hcomp : IsConeCompact (negCone C) (F u₀))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ u in 𝓝[K] u₀, F u₀ ⊆ {δ • w} + F u - (C : Set Y) := by
  have hw2 : (δ / 2) • w ∈ interior (C : Set Y) := smul_mem_interior_of_pos (half_pos hδ) hw
  let O : ↥(F u₀) → Set Y := fun b ↦ {(δ / 2) • w} + {b.1} - interior (C : Set Y)
  have hcov : F u₀ ⊆ ⋃ b : ↥(F u₀), (O b + (negCone C : Set Y)) := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Set.mem_add.mpr ⟨y,
      mem_singleton_add_sub_iff.mpr ⟨y, rfl, (δ / 2) • w, hw2, add_sub_cancel_left _ y⟩,
      0, (negCone C).zero_mem, add_zero y⟩⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover O
    (fun b ↦ isOpen_smul_add_sub_interior C w {b.1} (δ / 2)) hcov
  let N : ↥(F u₀) → Set Y := fun b ↦ {b.1 - (δ / 2) • w} + interior (C : Set Y)
  have hN : ∀ b ∈ s, ∀ᶠ u in 𝓝[K] u₀, (F u ∩ (N b - (negCone C : Set Y))).Nonempty := fun b _ ↦
    (isConeLSCWithinAt_iff.mp hlsc) b.1 b.2 (N b) (isOpen_interior.add_left.mem_nhds
      (Set.mem_add.mpr ⟨b.1 - (δ / 2) • w, rfl, (δ / 2) • w, hw2, sub_add_cancel _ _⟩))
  filter_upwards [eventually_finset_all s hN] with u hu y hy
  rcases Set.mem_iUnion₂.mp (hs hy) with ⟨b, hbs, hyO⟩
  obtain ⟨b', hb', c₁, hc₁, rfl⟩ := mem_singleton_add_sub_iff.mp
    (Set.sub_subset_sub_left interior_subset
      (smul_add_sub_interior_add_neg_subset C w {b.1} (δ / 2) hyO))
  rw [Set.mem_singleton_iff.mp hb']
  obtain ⟨z, hzFu, hzN⟩ := hu b hbs
  rcases Set.mem_sub.mp hzN with ⟨n, hn, d, hd, hz_eq⟩
  rcases Set.mem_add.mp hn with ⟨v₂, hv₂, c₂, hc₂, rfl⟩
  rw [Set.mem_singleton_iff.mp hv₂] at hz_eq
  refine mem_singleton_add_sub_iff.mpr ⟨z, hzFu, (c₂ + -d) + c₁,
    C.add_mem (C.add_mem (interior_subset hc₂) (mem_negCone.mp hd)) hc₁, ?_⟩
  rw [show δ • w = (δ / 2) • w + (δ / 2) • w by rw [← add_smul, add_halves], ← hz_eq]; abel

/-- If `F` is `negCone C`-continuous on `K` with nonempty `negCone C`-compact values, then the
 real-valued
objective scalarization `(x, y) ↦ (uObjScalarize C w F x y).toReal` is continuous on `K ×ˢ K`. -/
theorem continuousOn_uObjScalarize_toReal [Nontrivial Y] {C : ProperCone ℝ Y} {w : Y}
    (hC : C.IsRegular) (hw : w ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hcont : IsConeContinuousOn (negCone C) F K) (hne : ∀ x ∈ K, (F x).Nonempty)
    (hcomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    ContinuousOn (fun p : X × X ↦ (uObjScalarize C w F p.1 p.2).toReal) (K ×ˢ K) := by
  rw [isConeContinuousOn_iff, isConeUSCOn_iff, isConeLSCOn_iff] at hcont
  have hcoe : ∀ {x y : X}, x ∈ K → y ∈ K →
      uOrderScalarize C w (F x) (F y) = ((uObjScalarize C w F x y).toReal : EReal) := by
    intro x y hx hy
    have hprop := (hcomp y hy).isConeBounded.isConeProper (isRegular_negCone.mpr hC)
    exact (EReal.coe_toReal (uOrderScalarize_ne_top hw (hcomp x hx) (hne y hy))
      (uOrderScalarize_ne_bot hw (hne x hx) hprop)).symm
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hx_ev := ((eventually_subset_smul_add_sub_of_usc hw (hcont.1 x₀ hx₀) hδ).and
    (eventually_subset_smul_add_sub_of_lsc hw (hcont.2 x₀ hx₀) (hcomp x₀ hx₀) hδ)).and
    self_mem_nhdsWithin
  have hy_ev := ((eventually_subset_smul_add_sub_of_usc hw (hcont.1 y₀ hy₀) hδ).and
    (eventually_subset_smul_add_sub_of_lsc hw (hcont.2 y₀ hy₀) (hcomp y₀ hy₀) hδ)).and
    self_mem_nhdsWithin
  rw [nhdsWithin_prod_eq]
  filter_upwards [hx_ev.prod_mk hy_ev] with ⟨x, y⟩ ⟨⟨⟨hx_u, hx_l⟩, hxK⟩, ⟨⟨hy_u, hy_l⟩, hyK⟩⟩
  have hbound : ∀ {a₁ b₁ a₂ b₂ : X}, a₁ ∈ K → b₁ ∈ K → a₂ ∈ K → b₂ ∈ K →
      F a₁ ⊆ {δ • w} + F a₂ - (C : Set Y) → F b₂ ⊆ {δ • w} + F b₁ - (C : Set Y) →
      (uObjScalarize C w F a₁ b₁).toReal ≤ (uObjScalarize C w F a₂ b₂).toReal + 3 * δ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ ha hb
    let s₂ : ℝ := (uObjScalarize C w F a₂ b₂).toReal
    have hs₂ : uOrderScalarize C w (F a₂) (F b₂) = (s₂ : EReal) := hcoe ha₂ hb₂
    have h₀ : F a₂ ⊆ {(s₂ + δ) • w} + F b₂ - (C : Set Y) :=
      (subset_smul_add_sub_interior_of_uOrderScalarize_lt hw
        (hs₂ ▸ EReal.coe_lt_coe_iff.mpr (by linarith))).trans
        (Set.sub_subset_sub_left interior_subset)
    have hchain : F a₁ ⊆ {(s₂ + 3 * δ) • w} + F b₁ - (C : Set Y) := by
      have h123 := subset_smul_add_sub_trans (subset_smul_add_sub_trans ha h₀) hb
      rwa [show δ + (s₂ + δ) + δ = s₂ + 3 * δ by ring] at h123
    have hle : uOrderScalarize C w (F a₁) (F b₁) ≤ ((s₂ + 3 * δ : ℝ) : EReal) :=
      (uOrderScalarize_le_iff hw _).mpr
        (hchain.trans (by rw [add_sub_assoc]; exact Set.add_subset_add_left subset_closure))
    rwa [hcoe ha₁ hb₁, EReal.coe_le_coe_iff] at hle
  have h_upper := hbound hxK hyK hx₀ hy₀ hx_u hy_l
  have h_lower := hbound hx₀ hy₀ hxK hyK hx_l hy_u
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [δ] at h_upper h_lower ⊢ <;> linarith

/-- If `F` is `negCone C`-continuous on `K` with nonempty `negCone C`-compact values, then
`(x, y) ↦ uObjScalarize C w F x y` is continuous on `K ×ˢ K`. -/
theorem continuousOn_uObjScalarize [Nontrivial Y] {C : ProperCone ℝ Y} {w : Y}
    (hC : C.IsRegular) (hw : w ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    (hcont : IsConeContinuousOn (negCone C) F K) (hne : ∀ x ∈ K, (F x).Nonempty)
    (hcomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    ContinuousOn (fun p : X × X ↦ uObjScalarize C w F p.1 p.2) (K ×ˢ K) := by
  refine (continuous_coe_real_ereal.comp_continuousOn
    (continuousOn_uObjScalarize_toReal hC hw hcont hne hcomp)).congr fun p hp ↦ ?_
  have hprop := (hcomp p.2 hp.2).isConeBounded.isConeProper (isRegular_negCone.mpr hC)
  exact (EReal.coe_toReal (uOrderScalarize_ne_top hw (hcomp p.1 hp.1) (hne p.2 hp.2))
    (uOrderScalarize_ne_bot hw (hne p.1 hp.1) hprop)).symm
end Continuity

section Convexlikeness
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Real-valued strict quasi-convexlikeness of `x ↦ (uObjScalarize C w F x y₀).toReal` on `K` when
`F` is strictly quasi `u`-`C`-convexlike on `K` with nonempty, `negCone C`-convex, and `negCone
C`-compact
values. -/
theorem exists_lt_combo_uObjScalarize_toReal [Nontrivial Y] {C : ProperCone ℝ Y} {w : Y}
    (hC : C.IsRegular) (hw : w ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    {y₀ : X} (hy₀ : y₀ ∈ K) (hconv : IsStrictlyQuasiUConeConvexlikeOn C F K)
    (hne : ∀ x ∈ K, (F x).Nonempty) (hcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hcomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hxne : x₁ ≠ x₂) :
    ∃ x₃ ∈ K, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (uObjScalarize C w F x₃ y₀).toReal <
        t * (uObjScalarize C w F x₁ y₀).toReal +
          (1 - t) * (uObjScalarize C w F x₂ y₀).toReal := by
  obtain ⟨x₃, hx₃, t, ht, hlt⟩ := (isStrictlyQuasiUConeConvexlikeOn_iff.mp hconv) x₁ hx₁ x₂ hx₂ hxne
  let B : Set Y := F y₀
  have hB : B.Nonempty := hne y₀ hy₀
  have hBprop : IsConeProper (negCone C) B :=
    (hcomp y₀ hy₀).isConeBounded.isConeProper (isRegular_negCone.mpr hC)
  obtain ⟨u₃, hu₃, heq₃⟩ := exists_mem_uOrderScalarize_eq hw (hne x₃ hx₃) (hcomp x₃ hx₃) hB hBprop
  rcases Set.mem_sub.mp ((setLtU_iff.mp hlt) hu₃) with ⟨m, hm, c₀, hc₀, rfl⟩
  rcases Set.mem_add.mp hm with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rcases Set.mem_smul_set.mp hv₁ with ⟨u₁, hu₁, rfl⟩
  rcases Set.mem_smul_set.mp hv₂ with ⟨u₂, hu₂, rfl⟩
  have hstrict : uSetScalarize C w B (t • u₁ + (1 - t) • u₂ - c₀) <
      uSetScalarize C w B (t • u₁ + (1 - t) • u₂) :=
    uSetScalarize_strictMono_of_sub_mem_interior hw hB hBprop (hcomp y₀ hy₀).isConeClosed
      (by simpa only [sub_sub_cancel] using hc₀)
  have hcoe_pt : ∀ u : Y, uSetScalarize C w B u = ((uSetScalarize C w B u).toReal : EReal) :=
    fun u ↦ (EReal.coe_toReal (uSetScalarize_ne_top hw hB u)
      (uSetScalarize_ne_bot hw hBprop u)).symm
  let r₁ : ℝ := (uSetScalarize C w B u₁).toReal
  let r₂ : ℝ := (uSetScalarize C w B u₂).toReal
  have hconv_seg : uSetScalarize C w B (t • u₁ + (1 - t) • u₂) ≤
      ((t * r₁ + (1 - t) * r₂ : ℝ) : EReal) := by
    have hforall : ∀ ε > (0 : ℝ), uSetScalarize C w B (t • u₁ + (1 - t) • u₂) ≤
        ((t * r₁ + (1 - t) * r₂ + ε : ℝ) : EReal) := fun ε hε ↦ by
      have hsub_mem : ∀ {b c : Y}, b ∈ B → c ∈ C → b - c ∈ B + (negCone C : Set Y) := fun hb hc ↦
        Set.mem_add.mpr ⟨_, hb, _, mem_negCone.mpr (by simpa using hc),
          (sub_eq_add_neg _ _).symm⟩
      have hlt₁ : uSetScalarize C w B u₁ < ((r₁ + ε : ℝ) : EReal) := by
        rw [hcoe_pt u₁, EReal.coe_lt_coe_iff]; dsimp [r₁]; linarith
      have hlt₂ : uSetScalarize C w B u₂ < ((r₂ + ε : ℝ) : EReal) := by
        rw [hcoe_pt u₂, EReal.coe_lt_coe_iff]; dsimp [r₂]; linarith
      obtain ⟨b₁, hb₁, c₁, hc₁, hu₁_eq⟩ := mem_singleton_add_sub_iff.mp
        (Set.sub_subset_sub_left interior_subset ((uSetScalarize_lt_iff hw (r₁ + ε) u₁).mp hlt₁))
      obtain ⟨b₂, hb₂, c₂, hc₂, hu₂_eq⟩ := mem_singleton_add_sub_iff.mp
        (Set.sub_subset_sub_left interior_subset ((uSetScalarize_lt_iff hw (r₂ + ε) u₂).mp hlt₂))
      rcases Set.mem_add.mp ((isConeConvex_iff.mp (hcconv y₀ hy₀)) (hsub_mem hb₁ hc₁)
        (hsub_mem hb₂ hc₂) ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)) with
        ⟨b₃, hb₃, d₃, hd₃, hbc_eq⟩
      refine sInf_le (Set.mem_image_of_mem _ (mem_singleton_add_sub_iff.mpr
        ⟨b₃, hb₃, -d₃, mem_negCone.mp hd₃, ?_⟩))
      rw [← hu₁_eq, ← hu₂_eq]
      calc
        (t * r₁ + (1 - t) * r₂ + ε) • w + b₃ - -d₃
          = (t * (r₁ + ε) + (1 - t) * (r₂ + ε)) • w + (b₃ + d₃) := by
            rw [show t * r₁ + (1 - t) * r₂ + ε = t * (r₁ + ε) + (1 - t) * (r₂ + ε) by ring]; abel
        _ = t • (r₁ + ε) • w + (1 - t) • (r₂ + ε) • w + (t • (b₁ - c₁) + (1 - t) • (b₂ - c₂)) := by
            rw [add_smul, mul_smul, mul_smul, hbc_eq]
        _ = t • ((r₁ + ε) • w + b₁ - c₁) + (1 - t) • ((r₂ + ε) • w + b₂ - c₂) := by
            simp only [smul_sub, smul_add]; abel
    let α : ℝ := (uSetScalarize C w B (t • u₁ + (1 - t) • u₂)).toReal
    have hα : uSetScalarize C w B (t • u₁ + (1 - t) • u₂) = (α : EReal) := hcoe_pt _
    rw [hα, EReal.coe_le_coe_iff]; by_contra! hgt
    have hle := hforall ((α - (t * r₁ + (1 - t) * r₂)) / 2) (by linarith)
    rw [hα, EReal.coe_le_coe_iff] at hle; linarith
  have hcoe_ord : ∀ {x : X}, x ∈ K →
      uOrderScalarize C w (F x) B = ((uObjScalarize C w F x y₀).toReal : EReal) := fun {x} hx ↦
    (EReal.coe_toReal (uOrderScalarize_ne_top hw (hcomp x hx) hB)
      (uOrderScalarize_ne_bot hw (hne x hx) hBprop)).symm
  have hr₁_le : r₁ ≤ (uObjScalarize C w F x₁ y₀).toReal := EReal.coe_le_coe_iff.mp
    ((hcoe_pt u₁) ▸ (hcoe_ord hx₁) ▸ le_sSup (Set.mem_image_of_mem _ hu₁))
  have hr₂_le : r₂ ≤ (uObjScalarize C w F x₂ y₀).toReal := EReal.coe_le_coe_iff.mp
    ((hcoe_pt u₂) ▸ (hcoe_ord hx₂) ▸ le_sSup (Set.mem_image_of_mem _ hu₂))
  have hg₃_lt : (((uObjScalarize C w F x₃ y₀).toReal : ℝ) : EReal) <
      ((t * r₁ + (1 - t) * r₂ : ℝ) : EReal) :=
    ((hcoe_ord hx₃).symm.trans heq₃) ▸ hstrict.trans_le hconv_seg
  exact ⟨x₃, hx₃, t, ht, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mp hg₃_lt)
    (add_le_add (mul_le_mul_of_nonneg_left hr₁_le ht.1)
      (mul_le_mul_of_nonneg_left hr₂_le (sub_nonneg.mpr ht.2)))⟩

/-- Extended-real strict quasi-convexlikeness of `x ↦ uObjScalarize C w F x y₀` on `K` when `F` is
strictly quasi `u`-`C`-convexlike on `K` with nonempty, `negCone C`-convex, and `negCone C`-compact
values. -/
theorem exists_lt_combo_uObjScalarize [Nontrivial Y] {C : ProperCone ℝ Y} {w : Y}
    (hC : C.IsRegular) (hw : w ∈ interior (C : Set Y)) {F : X → Set Y} {K : Set X}
    {y₀ : X} (hy₀ : y₀ ∈ K) (hconv : IsStrictlyQuasiUConeConvexlikeOn C F K)
    (hne : ∀ x ∈ K, (F x).Nonempty) (hcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hcomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hxne : x₁ ≠ x₂) :
    ∃ x₃ ∈ K, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      uObjScalarize C w F x₃ y₀ <
        (t : EReal) * uObjScalarize C w F x₁ y₀ +
          ((1 - t : ℝ) : EReal) * uObjScalarize C w F x₂ y₀ := by
  obtain ⟨x₃, hx₃, t, ht, hlt⟩ :=
    exists_lt_combo_uObjScalarize_toReal hC hw hy₀ hconv hne hcconv hcomp hx₁ hx₂ hxne
  have hprop := (hcomp y₀ hy₀).isConeBounded.isConeProper (isRegular_negCone.mpr hC)
  have hcoe : ∀ {x : X}, x ∈ K →
      ((uObjScalarize C w F x y₀).toReal : EReal) = uObjScalarize C w F x y₀ := fun {x} hx ↦
    EReal.coe_toReal (uOrderScalarize_ne_top hw (hcomp x hx) (hne y₀ hy₀))
      (uOrderScalarize_ne_bot hw (hne x hx) hprop)
  refine ⟨x₃, hx₃, t, ht, ?_⟩
  have hlt' : ((uObjScalarize C w F x₃ y₀).toReal : EReal) <
      ((t * (uObjScalarize C w F x₁ y₀).toReal +
        (1 - t) * (uObjScalarize C w F x₂ y₀).toReal : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr hlt
  rwa [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, hcoe hx₃, hcoe hx₁, hcoe hx₂] at hlt'

end Convexlikeness

/-! ### Contractibility of weak `u`-minimal and `u`-minimal solution sets -/

section ArgminContraction
variable {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [ContinuousAdd X] [ContinuousSMul ℝ X] [T2Space X]

private lemma isContractibleSet_of_unique_argmin {K W : Set X} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKstar : IsStarshaped K) (hWK : W ⊆ K)
    (g : X → X → ℝ) (hg_cont : ContinuousOn (fun p : X × X ↦ g p.1 p.2) (K ×ˢ K))
    (hg_strict : ∀ q ∈ K, ∀ x₁ ∈ K, ∀ x₂ ∈ K, x₁ ≠ x₂ →
      ∃ x₃ ∈ K, ∃ t ∈ Set.Icc (0 : ℝ) 1, g x₃ q < t * g x₁ q + (1 - t) * g x₂ q)
    (h_min_mem : ∀ q ∈ K, ∀ v ∈ K, (∀ y ∈ K, g v q ≤ g y q) → v ∈ W)
    (h_self_min : ∀ x ∈ W, ∀ y ∈ K, g x x ≤ g y x) :
    IsContractibleSet W := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hKcomp
  let G : ↥K × ↥K → ℝ := fun p ↦ g p.1.1 p.2.1
  have hG_cont : Continuous G := hg_cont.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun p ↦ ⟨p.1.2, p.2.2⟩
  have hex_min : ∀ q : ↥K, ∃ v : ↥K, ∀ y : ↥K, G (v, q) ≤ G (y, q) := by
    intro q
    have : Nonempty ↥K := hKne.to_subtype
    have hslice : ContinuousOn (fun v : ↥K ↦ G (v, q)) Set.univ :=
      (hG_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨v, _, hvmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hslice
    exact ⟨v, fun y ↦ hvmin (Set.mem_univ y)⟩
  let m : ↥K → ↥K := fun q ↦ (hex_min q).choose
  have hm_min : ∀ q y : ↥K, G (m q, q) ≤ G (y, q) := fun q y ↦ (hex_min q).choose_spec y
  have hm_uniq : ∀ q v : ↥K, (∀ y : ↥K, G (v, q) ≤ G (y, q)) → v = m q := by
    intro q v hv
    by_contra hne_v
    obtain ⟨x₃, hx₃, t, ht, hlt⟩ :=
      hg_strict q.1 q.2 v.1 v.2 (m q).1 (m q).2 fun heq ↦ hne_v (Subtype.ext heq)
    have hle₁ : g v.1 q.1 ≤ g x₃ q.1 := hv ⟨x₃, hx₃⟩
    have hle₂ : g (m q).1 q.1 ≤ g x₃ q.1 := hm_min q ⟨x₃, hx₃⟩
    have hcomb : t * g v.1 q.1 + (1 - t) * g (m q).1 q.1 ≤ g x₃ q.1 :=
      (add_le_add (mul_le_mul_of_nonneg_left hle₁ ht.1)
        (mul_le_mul_of_nonneg_left hle₂ (sub_nonneg.mpr ht.2))).trans_eq (by ring)
    exact lt_irrefl _ (hlt.trans_le hcomb)
  have hm_cont : Continuous m := by
    let Γ : Set (↥K × ↥K) := ⋂ y : ↥K, {p : ↥K × ↥K | G (p.2, p.1) ≤ G (y, p.1)}
    have hΓ_closed : IsClosed Γ := isClosed_iInter fun y ↦ isClosed_le
      (hG_cont.comp continuous_swap) (hG_cont.comp (continuous_const.prodMk continuous_fst))
    have hΓ_iff : ∀ p : ↥K × ↥K, p ∈ Γ ↔ p.2 = m p.1 := fun p ↦
      ⟨fun hp ↦ hm_uniq p.1 p.2 fun y ↦ Set.mem_iInter.mp hp y,
       fun hp ↦ Set.mem_iInter.mpr fun y ↦ by dsimp; rw [hp]; exact hm_min p.1 y⟩
    rw [continuous_iff_isClosed]; intro S hS
    have hpre : m ⁻¹' S = Prod.fst '' (Γ ∩ (Set.univ ×ˢ S)) := by
      ext q
      refine ⟨fun hmq ↦ ⟨(q, m q), ⟨(hΓ_iff (q, m q)).mpr rfl, ⟨trivial, hmq⟩⟩, rfl⟩, ?_⟩
      rintro ⟨⟨p₁, v⟩, ⟨hpΓ, _, hvS⟩, rfl⟩
      rw [Set.mem_preimage, ← (hΓ_iff (p₁, v)).mp hpΓ]; exact hvS
    rw [hpre]
    exact ((hΓ_closed.inter (isClosed_univ.prod hS)).isCompact.image continuous_fst).isClosed
  have hm_mem : ∀ q : ↥K, (m q).1 ∈ W := fun q ↦
    h_min_mem q.1 q.2 (m q).1 (m q).2 fun y hy ↦ hm_min q ⟨y, hy⟩
  obtain ⟨x₀, hx₀⟩ := isStarshaped_iff.mp hKstar
  rw [mem_starKernel_iff] at hx₀
  let η : ↥W × unitInterval → ↥K := fun p ↦
    ⟨(1 - (p.2 : ℝ)) • x₀ + (p.2 : ℝ) • p.1.1, by
      have ht : 1 - (p.2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr p.2.2.2, sub_le_self 1 p.2.2.1⟩
      simpa only [sub_sub_cancel] using hx₀.2 (1 - (p.2 : ℝ)) ht p.1.1 (hWK p.1.2)⟩
  have hη_cont : Continuous η :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      continuous_const).add ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  let H_fun : ↥W × unitInterval → ↥W := fun p ↦ ⟨(m (η p)).1, hm_mem (η p)⟩
  have hH_cont : Continuous H_fun :=
    (continuous_subtype_val.comp (hm_cont.comp hη_cont)).subtype_mk _
  let w₀ : ↥W := ⟨(m ⟨x₀, hx₀.1⟩).1, hm_mem ⟨x₀, hx₀.1⟩⟩
  rw [isContractibleSet_iff]
  refine ⟨⟨w₀.1, w₀.2⟩, w₀, ⟨H_fun, hH_cont⟩, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
  · have hη1 : η (x, 1) = ⟨x.1, hWK x.2⟩ := by apply Subtype.ext; simp [η]
    have hid : m ⟨x.1, hWK x.2⟩ = ⟨x.1, hWK x.2⟩ :=
      (hm_uniq ⟨x.1, hWK x.2⟩ ⟨x.1, hWK x.2⟩ fun y ↦ h_self_min x.1 x.2 y.1 y.2).symm
    change (m (η (x, 1))).1 = x.1; rw [hη1, hid]
  · have hη0 : η (x, 0) = ⟨x₀, hx₀.1⟩ := by apply Subtype.ext; simp [η]
    change (m (η (x, 0))).1 = w₀.1; rw [hη0]
end ArgminContraction

section Contractibility
variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [ContinuousAdd X] [ContinuousSMul ℝ X] [T2Space X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `K` is a nonempty compact starshaped subset of `X` and `F` is `negCone C`-continuous and
strictly quasi `u`-`C`-convexlike on `K` with nonempty, `negCone C`-convex, and `negCone C`-compact
values
with respect to a regular proper cone `C` in a nontrivial normed space `Y`, then the weak
`u`-minimal solution set `uWeakMinimalSolSet C F K` is contractible. -/
theorem isContractibleSet_uWeakMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) {F : X → Set Y} {K : Set X} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKstar : IsStarshaped K)
    (hFcont : IsConeContinuousOn (negCone C) F K)
    (hFconv : IsStrictlyQuasiUConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty)
    (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    IsContractibleSet (uWeakMinimalSolSet C F K) := by
  obtain ⟨w, hw⟩ := hC.isSolid
  have hg_coe : ∀ {x y : X}, x ∈ K → y ∈ K →
      uOrderScalarize C w (F x) (F y) = ((uObjScalarize C w F x y).toReal : EReal) := by
    intro x y hx hy
    have hprop := (hFccomp y hy).isConeBounded.isConeProper (isRegular_negCone.mpr hC)
    exact (EReal.coe_toReal (uOrderScalarize_ne_top hw (hFccomp x hx) (hFne y hy))
      (uOrderScalarize_ne_bot hw (hFne x hx) hprop)).symm
  refine isContractibleSet_of_unique_argmin hKne hKcomp hKstar
    (fun _ hx ↦ (mem_uWeakMinimalSolSet.mp hx).1)
    (fun x y ↦ (uObjScalarize C w F x y).toReal)
    (continuousOn_uObjScalarize_toReal hC hw hFcont hFne hFccomp)
    (fun q hq x₁ hx₁ x₂ hx₂ hne ↦
      exists_lt_combo_uObjScalarize_toReal hC hw hq hFconv hFne hFcconv hFccomp hx₁ hx₂ hne)
    (fun q hq v hv hmin ↦ ?_) (fun x hxW y hyK ↦ ?_)
  · rw [mem_uWeakMinimalSolSet_iff hC.isSalient hv (hFne v hv) (hFccomp v hv)]
    rintro ⟨y, hyK, hlt⟩
    have hq_prop := (hFccomp q hq).isConeBounded.isConeProper (isRegular_negCone.mpr hC)
    have hstrict := uOrderScalarize_lt_left_of_setLtU hw (hFne y hyK) (hFccomp y hyK)
      (hFne q hq) hq_prop (hFccomp q hq).isConeClosed hlt
    rw [hg_coe hyK hq, hg_coe hv hq, EReal.coe_lt_coe_iff] at hstrict
    exact lt_irrefl _ (hstrict.trans_le (hmin y hyK))
  · have hxK : x ∈ K := (mem_uWeakMinimalSolSet.mp hxW).1
    have hself : (uObjScalarize C w F x x).toReal = 0 := by
      have h0 := uOrderScalarize_self hC hw (hFne x hxK) (hFccomp x hxK).isConeBounded
      rwa [hg_coe hxK hxK, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0
    rw [hself]; by_contra! hneg
    have hlt0 : uOrderScalarize C w (F y) (F x) < 0 := by
      rwa [hg_coe hyK hxK, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact (mem_uWeakMinimalSolSet_iff hC.isSalient hxK (hFne x hxK)
      (hFccomp x hxK)).mp hxW ⟨y, hyK, setLtU_of_uOrderScalarize_lt_zero hw hlt0⟩

/-- If `K` is a nonempty compact starshaped subset of `X` and `F` is `negCone C`-continuous and
strictly quasi `u`-`C`-convexlike on `K` with nonempty, `negCone C`-convex, and `negCone C`-compact
values
with respect to a regular proper cone `C` in a nontrivial normed space `Y`, then the `u`-minimal
solution set `uMinimalSolSet C F K` is contractible. -/
theorem isContractibleSet_uMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) {F : X → Set Y} {K : Set X} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKstar : IsStarshaped K)
    (hFcont : IsConeContinuousOn (negCone C) F K)
    (hFconv : IsStrictlyQuasiUConeConvexlikeOn C F K)
    (hFne : ∀ x ∈ K, (F x).Nonempty)
    (hFcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hFccomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    IsContractibleSet (uMinimalSolSet C F K) := by
  rw [← uWeakMinimalSolSet_eq_uMinimalSolSet hC.isSalient hFconv hFne hFcconv hFccomp]
  exact isContractibleSet_uWeakMinimalSolSet hC hKne hKcomp hKstar hFcont hFconv hFne hFcconv
    hFccomp
end Contractibility

end Papers.arxiv_2311_15185
