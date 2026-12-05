module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical modeling of heat process in a
   cylindrical domain with nonlinear thermal coefficients and a heat source on the axis",
   arXiv:2311.03086v1, https://arxiv.org/abs/2311.03086. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03086.SolidCrossAlpha
public import Papers.arxiv_2311_03086.Counterexamples

import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence of the Free-Boundary Parameter `α₀*` (Repaired Lemma 5 & Theorem 2)

Specializes Repaired Lemma 5 (`Phi1_le_Phi`, `Phi_le_Phi2` from `Counterexamples`) to the fixed
point solutions `(f1Sol α₀, f2Sol α₀)`, establishes continuity of
`α₀ ↦ Φ(α₀, f₁^{α₀}, f₂^{α₀})` on compact subintervals `[αmin, αmax] ⊆ (alpha01, alpha02)` via
`Phi_sol_lip_on_Icc` from `SolidCrossAlpha`, and proves Repaired Theorem 2 (`exists_alpha0_root`)
via the intermediate value theorem.

## Main declarations

* `Phi1_le_Phi_sol`, `Phi_sol_le_Phi2`: Repaired Lemma 5 specialized to `(f1Sol α₀, f2Sol α₀)`.
* `PhiOnIcc`, `continuousOn_PhiOnIcc`, `continuousOn_Phi_sol`: Continuity of `α₀ ↦ Φ(α₀)` on
  any compact subinterval `[αmin, αmax] ⊆ (alpha01, alpha02)`.
* `exists_alpha0_root_Ioo_of_Phi_sign`, `exists_alpha0_root_Icc`, `exists_alpha0_root`: Repaired
  Theorem 2 (`thmExistenciaalpha0`) yielding `α₀* ∈ (α₁, α₂)` solving `(ealpha0)`.

## Source correspondence

Formalizes Section 3.2, Lemma 5 and Theorem 2 of `BoBrKhNa-ArXiv-6-11-23.tex`
(`arXiv:2311.03086v1`).

## Formalization notes

See `Papers/arxiv_2311_03086/README.md#formalization-notes` for the omitted
`α₀^(μ - ν)/(μ - ν + 1)` exponent factor in `Phi1Paper`/`Phi2Paper` (`ePhi1`, `ePhi2`), the
reversed bracketing sign inequality in (`hipPhi1Phi2`), and the missing continuity proof for
`α₀ ↦ Φ(α₀, f₁^{α₀}, f₂^{α₀})`.
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section RepairedLemma5AndContinuity

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

/-- Repaired Lemma 5 lower bound specialized to the unique fixed points `f1Sol` and `f2Sol`. -/
theorem Phi1_le_Phi_sol (tc : ThermalConstants) {α₀ : ℝ}
    (hα₀_mem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hα₀_mem.1)) :
    Phi1 tc c α₀ ≤
      Phi tc L₁ N₁ L₂ N₂ α₀
        (Set.IccExtend (lt_trans (alpha01_pos tc c) hα₀_mem.1).le
          (f1Sol tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hα₀_mem.2 hb))
        (Set.IciExtend
          (f2Sol tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hα₀_mem.1 hb).1) :=
  Phi1_le_Phi tc c (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb
    (f1Sol tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hα₀_mem.2 hb)
    (f2Sol tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hα₀_mem.1 hb).2

/-- Repaired Lemma 5 upper bound specialized to the unique fixed points `f1Sol` and `f2Sol`. -/
theorem Phi_sol_le_Phi2 (tc : ThermalConstants) {α₀ : ℝ}
    (hα₀_mem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hα₀_mem.1)) :
    Phi tc L₁ N₁ L₂ N₂ α₀
        (Set.IccExtend (lt_trans (alpha01_pos tc c) hα₀_mem.1).le
          (f1Sol tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hα₀_mem.2 hb))
        (Set.IciExtend
          (f2Sol tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hα₀_mem.1 hb).1) ≤
      Phi2 tc c α₀ :=
  Phi_le_Phi2 tc c (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb
    (f1Sol tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hα₀_mem.2 hb)
    (f2Sol tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hα₀_mem.1 hb).2

/-- Interface balance function `α₀ ↦ Φ(α₀, f₁^{α₀}, f₂^{α₀})` restricted to `[αmin, αmax]`. -/
noncomputable def PhiOnIcc (tc : ThermalConstants) (c : GrowthExponents)
    (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) {αmin αmax : ℝ}
    (hmin_gt : alpha01 tc c < αmin) (hmax_lt : αmax < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax) (α₀ : ℝ) : ℝ :=
  if h : α₀ ∈ Set.Icc αmin αmax then
    let hα₀ : 0 < α₀ := lt_trans (alpha01_pos tc c) (hmin_gt.trans_le h.1)
    let hb := hInt.toFixed h hα₀
    Phi tc L₁ N₁ L₂ N₂ α₀
      (Set.IccExtend hα₀.le (f1Sol tc hα₀ (h.2.trans_lt hmax_lt) hb))
      (Set.IciExtend (f2Sol tc hα₀ (hmin_gt.trans_le h.1) hb).1)
  else 0

theorem PhiOnIcc_of_mem (tc : ThermalConstants) {αmin αmax α₀ : ℝ}
    (hmin_gt : alpha01 tc c < αmin) (hmax_lt : αmax < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem : α₀ ∈ Set.Icc αmin αmax) (hα₀ : 0 < α₀)
    (hlt : α₀ < alpha02 tc c) (hgt : alpha01 tc c < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    PhiOnIcc tc c L₁ N₁ L₂ N₂ hmin_gt hmax_lt hInt α₀ =
      Phi tc L₁ N₁ L₂ N₂ α₀
        (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
        (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) := by
  unfold PhiOnIcc
  exact dite_eq_left hmem

theorem PhiOnIcc_lip (tc : ThermalConstants) {αmin αmax x y : ℝ}
    (hmin_gt : alpha01 tc c < αmin) (hmax_lt : αmax < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hx : x ∈ Set.Icc αmin αmax) (hy : y ∈ Set.Icc αmin αmax) :
    |PhiOnIcc tc c L₁ N₁ L₂ N₂ hmin_gt hmax_lt hInt x -
        PhiOnIcc tc c L₁ N₁ L₂ N₂ hmin_gt hmax_lt hInt y| ≤
      (tc.DStar * B1Sharp tc c αmax + B2Sharp tc c αmin αmax) * |x - y| := by
  have hx0 : 0 < x := lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hx.1)
  have hy0 : 0 < y := lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hy.1)
  rw [PhiOnIcc_of_mem tc hmin_gt hmax_lt hInt hx hx0 (hx.2.trans_lt hmax_lt)
      (hmin_gt.trans_le hx.1) (hInt.toFixed hx hx0),
    PhiOnIcc_of_mem tc hmin_gt hmax_lt hInt hy hy0 (hy.2.trans_lt hmax_lt)
      (hmin_gt.trans_le hy.1) (hInt.toFixed hy hy0)]
  exact Phi_sol_lip_on_Icc tc hmin_gt hmax_lt hInt hx hy

theorem continuousOn_PhiOnIcc (tc : ThermalConstants) {αmin αmax : ℝ}
    (hmin_gt : alpha01 tc c < αmin) (hmax_lt : αmax < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax) :
    ContinuousOn (PhiOnIcc tc c L₁ N₁ L₂ N₂ hmin_gt hmax_lt hInt) (Set.Icc αmin αmax) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set K : ℝ := tc.DStar * B1Sharp tc c αmax + B2Sharp tc c αmin αmax
  have hmin : 0 < αmin := lt_trans (alpha01_pos tc c) hmin_gt
  have hmax : 0 < αmax := hmin.trans_le (hx.1.trans hx.2)
  have hK_nn : 0 ≤ K :=
    add_nonneg (mul_nonneg tc.DStar_pos.le (B1Sharp_nonneg tc c hmax.le hmax_lt))
      (B2Sharp_nonneg tc c hmin hmin_gt hmax.le)
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc
    |PhiOnIcc tc c L₁ N₁ L₂ N₂ hmin_gt hmax_lt hInt y -
        PhiOnIcc tc c L₁ N₁ L₂ N₂ hmin_gt hmax_lt hInt x| ≤ K * |y - x| :=
      PhiOnIcc_lip tc hmin_gt hmax_lt hInt hy hx
    _ ≤ (K + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Any function matching `α₀ ↦ Φ(α₀, f₁^{α₀}, f₂^{α₀})` on `[αmin, αmax] ⊆ (alpha01, alpha02)`
is continuous on `[αmin, αmax]`. -/
theorem continuousOn_Phi_sol (tc : ThermalConstants) {αmin αmax : ℝ}
    (hmin_gt : alpha01 tc c < αmin) (hmax_lt : αmax < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax) (g : ℝ → ℝ)
    (hg : ∀ α₀ (hmem : α₀ ∈ Set.Icc αmin αmax),
      let hα₀ : 0 < α₀ := lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem.1)
      let hb := hInt.toFixed hmem hα₀
      g α₀ = Phi tc L₁ N₁ L₂ N₂ α₀
        (Set.IccExtend hα₀.le (f1Sol tc hα₀ (hmem.2.trans_lt hmax_lt) hb))
        (Set.IciExtend (f2Sol tc hα₀ (hmin_gt.trans_le hmem.1) hb).1)) :
    ContinuousOn g (Set.Icc αmin αmax) := by
  refine (continuousOn_PhiOnIcc tc hmin_gt hmax_lt hInt).congr fun α₀ hmem => ?_
  have hα₀ : 0 < α₀ := lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem.1)
  rw [hg α₀ hmem, PhiOnIcc_of_mem tc hmin_gt hmax_lt hInt hmem hα₀
    (hmem.2.trans_lt hmax_lt) (hmin_gt.trans_le hmem.1) (hInt.toFixed hmem hα₀)]

end RepairedLemma5AndContinuity

section Theorem2

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

/-- Existence of an interior root `α₀* ∈ (α₁, α₂)` of `Φ(α₀) = M* α₀²` from continuous sign
change on `[α₁, α₂] ⊆ (alpha01, alpha02)`. -/
theorem exists_alpha0_root_Ioo_of_Phi_sign (tc : ThermalConstants) {α₁ α₂ : ℝ}
    (h1_gt : alpha01 tc c < α₁) (h12 : α₁ < α₂) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hleft : tc.MStar * α₁ ^ 2 <
      Phi tc L₁ N₁ L₂ N₂ α₁
        (Set.IccExtend (lt_trans (alpha01_pos tc c) h1_gt).le
          (f1Sol tc (lt_trans (alpha01_pos tc c) h1_gt) (h12.trans h2_lt)
            (hInt.toFixed (Set.left_mem_Icc.2 h12.le) (lt_trans (alpha01_pos tc c) h1_gt))))
        (Set.IciExtend (f2Sol tc (lt_trans (alpha01_pos tc c) h1_gt) h1_gt
          (hInt.toFixed (Set.left_mem_Icc.2 h12.le)
            (lt_trans (alpha01_pos tc c) h1_gt))).1))
    (hright :
      Phi tc L₁ N₁ L₂ N₂ α₂
        (Set.IccExtend (lt_trans (alpha01_pos tc c) (h1_gt.trans h12)).le
          (f1Sol tc (lt_trans (alpha01_pos tc c) (h1_gt.trans h12)) h2_lt
            (hInt.toFixed (Set.right_mem_Icc.2 h12.le)
              (lt_trans (alpha01_pos tc c) (h1_gt.trans h12)))))
        (Set.IciExtend (f2Sol tc (lt_trans (alpha01_pos tc c) (h1_gt.trans h12)) (h1_gt.trans h12)
          (hInt.toFixed (Set.right_mem_Icc.2 h12.le)
            (lt_trans (alpha01_pos tc c) (h1_gt.trans h12)))).1) <
      tc.MStar * α₂ ^ 2) :
    ∃ α₀Star ∈ Set.Ioo α₁ α₂,
      ∀ (hα₀ : 0 < α₀Star) (hlt : α₀Star < alpha02 tc c) (hgt : alpha01 tc c < α₀Star)
        (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀Star hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀Star
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
          (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) = tc.MStar * α₀Star ^ 2 := by
  let R : ℝ → ℝ := fun α₀ =>
    PhiOnIcc tc c L₁ N₁ L₂ N₂ h1_gt h2_lt hInt α₀ - tc.MStar * α₀ ^ 2
  have hcontR : ContinuousOn R (Set.Icc α₁ α₂) :=
    (continuousOn_PhiOnIcc tc h1_gt h2_lt hInt).sub
      (continuousOn_const.mul (continuousOn_pow 2))
  have hR1 : 0 < R α₁ := by
    dsimp only [R]
    have hα₁ : 0 < α₁ := lt_trans (alpha01_pos tc c) h1_gt
    rw [PhiOnIcc_of_mem tc h1_gt h2_lt hInt (Set.left_mem_Icc.2 h12.le) hα₁
      (h12.trans h2_lt) h1_gt (hInt.toFixed (Set.left_mem_Icc.2 h12.le) hα₁)]
    linarith
  have hR2 : R α₂ < 0 := by
    dsimp only [R]
    have hα₂ : 0 < α₂ := lt_trans (alpha01_pos tc c) (h1_gt.trans h12)
    rw [PhiOnIcc_of_mem tc h1_gt h2_lt hInt (Set.right_mem_Icc.2 h12.le) hα₂
      h2_lt (h1_gt.trans h12) (hInt.toFixed (Set.right_mem_Icc.2 h12.le) hα₂)]
    linarith
  obtain ⟨α₀Star, hmem, hroot⟩ := isPreconnected_Icc.intermediate_value
    (Set.right_mem_Icc.2 h12.le) (Set.left_mem_Icc.2 h12.le) hcontR ⟨hR2.le, hR1.le⟩
  have hne1 : α₁ < α₀Star := by
    rcases eq_or_lt_of_le hmem.1 with h | h
    · exfalso; rw [← h] at hroot; linarith
    · exact h
  have hne2 : α₀Star < α₂ := by
    rcases eq_or_lt_of_le hmem.2 with h | h
    · exfalso; rw [h] at hroot; linarith
    · exact h
  refine ⟨α₀Star, ⟨hne1, hne2⟩, fun hα₀ hlt hgt hb => ?_⟩
  have hPhi_eq : Phi tc L₁ N₁ L₂ N₂ α₀Star (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
      (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) =
      PhiOnIcc tc c L₁ N₁ L₂ N₂ h1_gt h2_lt hInt α₀Star :=
    (PhiOnIcc_of_mem tc h1_gt h2_lt hInt hmem hα₀ hlt hgt hb).symm
  dsimp only [R] at hroot
  linarith

/-- Non-strict endpoint version of Repaired Theorem 2 yielding `α₀* ∈ [α₁, α₂]`. -/
theorem exists_alpha0_root_Icc (tc : ThermalConstants) {α₁ α₂ : ℝ}
    (_hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (h1_gt : alpha01 tc c < α₁) (h12 : α₁ ≤ α₂) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hleft : tc.MStar * α₁ ^ 2 ≤ Phi1 tc c α₁)
    (hright : Phi2 tc c α₂ ≤ tc.MStar * α₂ ^ 2) :
    ∃ α₀Star ∈ Set.Icc α₁ α₂,
      ∀ (hα₀ : 0 < α₀Star) (hlt : α₀Star < alpha02 tc c) (hgt : alpha01 tc c < α₀Star)
        (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀Star hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀Star
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
          (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) = tc.MStar * α₀Star ^ 2 := by
  let R : ℝ → ℝ := fun α₀ =>
    PhiOnIcc tc c L₁ N₁ L₂ N₂ h1_gt h2_lt hInt α₀ - tc.MStar * α₀ ^ 2
  have hcontR : ContinuousOn R (Set.Icc α₁ α₂) :=
    (continuousOn_PhiOnIcc tc h1_gt h2_lt hInt).sub
      (continuousOn_const.mul (continuousOn_pow 2))
  have hR1 : 0 ≤ R α₁ := by
    dsimp only [R]
    have hα₁ : 0 < α₁ := lt_trans (alpha01_pos tc c) h1_gt
    have hmem1 : α₁ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c) := ⟨h1_gt, h12.trans_lt h2_lt⟩
    have hb1 := hInt.toFixed (Set.left_mem_Icc.2 h12) hα₁
    rw [PhiOnIcc_of_mem tc h1_gt h2_lt hInt (Set.left_mem_Icc.2 h12) hα₁
      (h12.trans_lt h2_lt) h1_gt hb1]
    linarith [Phi1_le_Phi_sol tc hmem1 hb1]
  have hR2 : R α₂ ≤ 0 := by
    dsimp only [R]
    have hα₂ : 0 < α₂ := lt_trans (alpha01_pos tc c) (h1_gt.trans_le h12)
    have hmem2 : α₂ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c) := ⟨h1_gt.trans_le h12, h2_lt⟩
    have hb2 := hInt.toFixed (Set.right_mem_Icc.2 h12) hα₂
    rw [PhiOnIcc_of_mem tc h1_gt h2_lt hInt (Set.right_mem_Icc.2 h12) hα₂
      h2_lt (h1_gt.trans_le h12) hb2]
    linarith [Phi_sol_le_Phi2 tc hmem2 hb2]
  obtain ⟨α₀Star, hmem, hroot⟩ := isPreconnected_Icc.intermediate_value
    (Set.right_mem_Icc.2 h12) (Set.left_mem_Icc.2 h12) hcontR ⟨hR2, hR1⟩
  refine ⟨α₀Star, hmem, fun hα₀ hlt hgt hb => ?_⟩
  have hPhi_eq : Phi tc L₁ N₁ L₂ N₂ α₀Star (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
      (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) =
      PhiOnIcc tc c L₁ N₁ L₂ N₂ h1_gt h2_lt hInt α₀Star :=
    (PhiOnIcc_of_mem tc h1_gt h2_lt hInt hmem hα₀ hlt hgt hb).symm
  dsimp only [R] at hroot
  linarith

/-- **Repaired Theorem 2 (`thmExistenciaalpha0`)**: assuming `(e36)`–(`e43`) on
`[α₁, α₂] ⊆ (α₀₁, α₀₂)`, `(hipQ0)`, and the corrected root-bracketing inequalities
`M* α₁² < Φ₁(α₁)` and `Φ₂(α₂) < M* α₂²`, there exists at least one root `α₀* ∈ (α₁, α₂)` of
`Φ(α₀, f₁^{α₀}, f₂^{α₀}) = M* α₀²`. -/
theorem exists_alpha0_root (tc : ThermalConstants) {α₁ α₂ : ℝ}
    (_hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (h1_gt : alpha01 tc c < α₁) (h12 : α₁ < α₂) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hleft : tc.MStar * α₁ ^ 2 < Phi1 tc c α₁)
    (hright : Phi2 tc c α₂ < tc.MStar * α₂ ^ 2) :
    ∃ α₀Star ∈ Set.Ioo α₁ α₂,
      ∀ (hα₀ : 0 < α₀Star) (hlt : α₀Star < alpha02 tc c) (hgt : alpha01 tc c < α₀Star)
        (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀Star hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀Star
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
          (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) = tc.MStar * α₀Star ^ 2 := by
  have h1_mem : α₁ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c) := ⟨h1_gt, h12.trans h2_lt⟩
  have h2_mem : α₂ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c) := ⟨h1_gt.trans h12, h2_lt⟩
  have hα₁ : 0 < α₁ := lt_trans (alpha01_pos tc c) h1_gt
  have hα₂ : 0 < α₂ := lt_trans (alpha01_pos tc c) (h1_gt.trans h12)
  have hL1 := lt_of_lt_of_le hleft
    (Phi1_le_Phi_sol tc h1_mem (hInt.toFixed (Set.left_mem_Icc.2 h12.le) hα₁))
  have hR2 := lt_of_le_of_lt
    (Phi_sol_le_Phi2 tc h2_mem (hInt.toFixed (Set.right_mem_Icc.2 h12.le) hα₂)) hright
  exact exists_alpha0_root_Ioo_of_Phi_sign tc h1_gt h12 h2_lt hInt hL1 hR2

end Theorem2

end Papers.arxiv_2311_03086

end
