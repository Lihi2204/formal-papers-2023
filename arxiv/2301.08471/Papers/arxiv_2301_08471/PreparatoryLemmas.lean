module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimosthenis Drivaliaris, Nikos Yannakakis,
   "A geometric characterization of range-kernel complementarity", arXiv:2301.08471,
   https://arxiv.org/abs/2301.08471v1, DOI: https://doi.org/10.1016/j.laa.2023.03.014.. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.ClosedRangeSplitting
public import Papers.arxiv_2301_08471.AmplitudeCalculus

import Mathlib.Analysis.PSeries

/-!
# Preparatory Lemmas for Range-Kernel Complementarity (`arXiv:2301.08471v1`, Section 2)

1. **Preparatory lemmas (`main.tex`, Section 2)**:
   - Lemma  (`exists_pos_mul_norm_le_norm_add_of_operatorAngle_lt_pi`),
   - Lemma  (`exists_pos_isUnit_add_of_operatorAngle_lt_pi`),
   - Lemma  (`disjoint_range_ker_of_operatorAngle_lt_pi`,
     `isClosed_sup_range_ker_of_operatorAngle_lt_pi`,
     `isClosed_sup_range_ker_iff_isClosed_range_of_operatorAngle_lt_pi`, and Note 1 disproof
     `exists_pencilClass_operatorAngle_lt_pi_not_isClosed_sup_range_ker`),
   - Lemma  (`isClosed_sup_range_ker_iff_isClosed_range_sq`, instantiating the
     general Banach-space Laursen--Mbekhta theorem from
     `PaperLib.Analysis.Normed.ClosedRangeSplitting` over `ℂ`),
   - Lemma  (`operatorAngle_one_lt_pi_of_isIdempotentElem` and Note 2
     disproof `exists_isIdempotentElem_operatorAngle_one_eq_pi`).
-/

public section

namespace Papers.arxiv_2301_08471

open Filter Metric Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal

section AngularCoercivityAndUniform

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Angular coercivity lemma** (Lemma ): if `operatorAngle A s T < π` for a
Lumer--Giles semi-inner product `s`, then there exists `c > 0` such that
`c * ‖A x‖ ≤ ‖(A + (t : ℂ) • T) x‖` for every `x : X` and every real `t ≥ 0`. -/
theorem exists_pos_mul_norm_le_norm_add_of_operatorAngle_lt_pi
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A T : X →L[ℂ] X} (hφ : operatorAngle A s T < Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : X) {t : ℝ}, 0 ≤ t → c * ‖A x‖ ≤ ‖(A + (t : ℂ) • T) x‖ := by
  obtain ⟨δ, hδ, hre⟩ := (operatorAngle_lt_pi_iff hs).mp hφ
  exact ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one,
    fun x _ ht ↦ hs.norm_add_smul_ge_of_re_ge hre x ht⟩

/-- **Uniform open-step invertibility from uniform lower bounds**: if `A` has closed range,
`A.ker = ⊥`, and `c * ‖A x‖ ≤ ‖(A + (t : ℂ) • T) x‖` for all `t ≥ 0`, then invertibility of
`A + (t₀ : ℂ) • T` (`t₀ > 0`) propagates to `|t - t₀| < μ` for a uniform `μ > 0`. -/
theorem exists_pos_isUnit_add_of_forall_norm_le [CompleteSpace X]
    {A T : X →L[ℂ] X} (hclosed : IsClosed (A.range : Set X)) (hker : A.ker = ⊥)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ (x : X) {t : ℝ}, 0 ≤ t → c * ‖A x‖ ≤ ‖(A + (t : ℂ) • T) x‖) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {t₀ : ℝ}, 0 < t₀ → IsUnit (A + (t₀ : ℂ) • T) →
        ∀ {t : ℝ}, |t - t₀| < μ → IsUnit (A + (t : ℂ) • T) := by
  obtain ⟨k, hk, hmk⟩ := A.exists_pos_mul_norm_mkQ_le_norm hclosed
  have hnorm_mk : ∀ x : X, ‖A.ker.mkQ x‖ = ‖x‖ := fun x ↦ le_antisymm
    (Submodule.Quotient.norm_mk_le A.ker x) (le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨m, hm_eq, hm_norm⟩ := Submodule.Quotient.norm_mk_lt (A.ker.mkQ x) hε
      have hsub : m - x ∈ A.ker := (Submodule.Quotient.mk_eq_zero A.ker).mp <| by
        rw [Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hm_eq
      rw [hker, Submodule.mem_bot, sub_eq_zero] at hsub
      exact hsub ▸ hm_norm.le)
  have hck_pos : 0 < c * k := mul_pos hc hk
  have hlow : ∀ (x : X) {s : ℝ}, 0 ≤ s → c * k * ‖x‖ ≤ ‖(A + (s : ℂ) • T) x‖ := fun x s hs ↦
    calc c * k * ‖x‖ = c * (k * ‖A.ker.mkQ x‖) := by rw [hnorm_mk x, mul_assoc]
      _ ≤ c * ‖A x‖ := mul_le_mul_of_nonneg_left (hmk x) hc.le
      _ ≤ ‖(A + (s : ℂ) • T) x‖ := hgap x hs
  refine ⟨c * k / (‖T‖ + 1), by positivity, fun {t₀} ht₀ hu₀ {t} hdiff ↦ ?_⟩
  obtain ⟨u, hu⟩ := hu₀
  let uInv : X →L[ℂ] X := ↑u⁻¹
  have hu_apply : ∀ y : X, (A + (t₀ : ℂ) • T) (uInv y) = y := fun y ↦ by
    have h := DFunLike.congr_fun u.mul_inv y
    change (u : X →L[ℂ] X) (uInv y) = y at h
    rwa [hu] at h
  have huInv_le : ‖uInv‖ ≤ (c * k)⁻¹ := by
    refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have h1 := hlow (uInv y) ht₀.le
    rw [hu_apply y] at h1
    calc ‖uInv y‖ = (c * k)⁻¹ * (c * k * ‖uInv y‖) := by field_simp [hck_pos.ne']
      _ ≤ (c * k)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hck_pos.le)
  have hfac : A + (t : ℂ) • T =
      (A + (t₀ : ℂ) • T) * (1 - (-(((t - t₀ : ℝ) : ℂ) • (uInv * T)))) := by
    ext x
    calc (A + (t : ℂ) • T) x = (A + (t₀ : ℂ) • T) x + ((t - t₀ : ℝ) : ℂ) • T x := by
          simp only [add_apply, smul_apply]; push_cast; rw [sub_smul]; abel
      _ = (A + (t₀ : ℂ) • T) x + ((t - t₀ : ℝ) : ℂ) • ((A + (t₀ : ℂ) • T) (uInv (T x))) := by
          rw [hu_apply (T x)]
      _ = ((A + (t₀ : ℂ) • T) * (1 - (-(((t - t₀ : ℝ) : ℂ) • (uInv * T))))) x := by
          simp [sub_neg_eq_add, mul_add]
  have hnorm_lt : ‖-(((t - t₀ : ℝ) : ℂ) • (uInv * T))‖ < 1 := by
    have hden : 0 < ‖T‖ + 1 := by positivity
    calc ‖-(((t - t₀ : ℝ) : ℂ) • (uInv * T))‖
        = |t - t₀| * ‖uInv * T‖ := by
            rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |t - t₀| * (‖uInv‖ * ‖T‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le uInv T) (abs_nonneg _)
      _ ≤ |t - t₀| * ((c * k)⁻¹ * ‖T‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huInv_le (norm_nonneg T))
            (abs_nonneg _)
      _ ≤ (c * k / (‖T‖ + 1)) * ((c * k)⁻¹ * ‖T‖) :=
          mul_le_mul_of_nonneg_right hdiff.le (by positivity)
      _ = ‖T‖ / (‖T‖ + 1) := by field_simp [hck_pos.ne', hden.ne']
      _ < 1 := (div_lt_one hden).mpr (by linarith)
  rw [hfac]
  have hu₀' : IsUnit (A + (t₀ : ℂ) • T) := ⟨u, hu⟩
  exact hu₀'.mul (isUnit_one_sub_of_norm_lt_one hnorm_lt)

/-- **Step-down continuation to `t = 0`**: if invertibility of `A + (t : ℂ) • T` propagates across
open intervals of uniform radius `μ > 0` for `t₀ > 0`, then `IsUnit (A + (t₀ : ℂ) • T)` for some
`t₀ > 0` implies `IsUnit A`. -/
theorem isUnit_of_exists_pos_step_down {A T : X →L[ℂ] X}
    {μ : ℝ} (hμ : 0 < μ)
    (hstep : ∀ {t₀ : ℝ}, 0 < t₀ → IsUnit (A + (t₀ : ℂ) • T) →
      ∀ {t : ℝ}, |t - t₀| < μ → IsUnit (A + (t : ℂ) • T))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hu₀ : IsUnit (A + (t₀ : ℂ) • T)) :
    IsUnit A := by
  have hind : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s ≤ (k : ℝ) * (μ / 2) →
      IsUnit (A + (s : ℂ) • T) → IsUnit A := by
    intro k
    induction k with
    | zero => intro s hs hle _; simp only [Nat.cast_zero, zero_mul] at hle; linarith
    | succ k ih =>
      intro s hs hle hu_s
      by_cases hlt : s < μ
      · have h0 : |(0 : ℝ) - s| < μ := by rwa [zero_sub, abs_neg, abs_of_pos hs]
        simpa using hstep hs hu_s h0
      · have hge : μ ≤ s := le_of_not_gt hlt
        let s' : ℝ := s - μ / 2
        have hs' : 0 < s' := by dsimp [s']; linarith
        have hs'_le : s' ≤ (k : ℝ) * (μ / 2) := by
          dsimp [s']; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hle; linarith
        have hdiff : |s' - s| < μ := by
          rw [show s' - s = -(μ / 2) from by dsimp [s']; ring, abs_neg, abs_of_pos (half_pos hμ)]
          linarith
        exact ih s' hs' hs'_le (hstep hs hu_s hdiff)
  obtain ⟨k, hk⟩ := exists_nat_ge (t₀ / (μ / 2))
  exact hind k t₀ ht₀ ((div_le_iff₀ (half_pos hμ)).mp hk) hu₀

/-- **Uniform open-step invertibility** (Lemma ): on a complex Banach space `X`,
if `A` has closed range, `A.ker = ⊥`, and `operatorAngle A s T < π`, then there exists `μ > 0`
independent of `t₀` such that whenever `t₀ > 0` and `A + (t₀ : ℂ) • T` is invertible,
`A + (t : ℂ) • T` is invertible for every `t : ℝ` with `|t - t₀| < μ`. -/
theorem exists_pos_isUnit_add_of_operatorAngle_lt_pi [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A T : X →L[ℂ] X} (hclosed : IsClosed (A.range : Set X))
    (hφ : operatorAngle A s T < Real.pi) (hker : A.ker = ⊥) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {t₀ : ℝ}, 0 < t₀ → IsUnit (A + (t₀ : ℂ) • T) →
        ∀ {t : ℝ}, |t - t₀| < μ → IsUnit (A + (t : ℂ) • T) := by
  obtain ⟨c, hc, hgap⟩ := exists_pos_mul_norm_le_norm_add_of_operatorAngle_lt_pi hs hφ
  exact exists_pos_isUnit_add_of_forall_norm_le hclosed hker hc hgap

end AngularCoercivityAndUniform

section ClosedSumAndNoteOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Range--kernel angular separation bound**: if `T ∈ pencilClass A` and
`operatorAngle A s T < π`, then there exists `c > 0` such that `c * ‖u‖ ≤ ‖u + v‖` for all
`u ∈ A.range` and `v ∈ A.ker`. -/
theorem exists_pos_gap_range_ker_of_operatorAngle_lt_pi
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A T : X →L[ℂ] X} (hT : T ∈ pencilClass A) (hφ : operatorAngle A s T < Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ A.range, ∀ v ∈ A.ker, c * ‖u‖ ≤ ‖u + v‖ := by
  obtain ⟨c, hc, hgap⟩ := exists_pos_mul_norm_le_norm_add_of_operatorAngle_lt_pi hs hφ
  obtain ⟨hmap, _⟩ := (mem_pencilClass_iff).mp hT
  refine ⟨c, hc, fun u ⟨x, hx⟩ v hv ↦ ?_⟩
  subst hx
  obtain ⟨w, hw, hTw⟩ := Submodule.mem_map.mp (hmap.symm ▸ hv : v ∈ A.ker.map (T : X →ₗ[ℂ] X))
  have hAw : A w = 0 := hw
  have hTw' : T w = v := hTw
  have hineq : ∀ t : ℝ, 0 < t → c * ‖A x‖ ≤ ‖A x + v‖ + t * ‖T x‖ := fun t ht ↦ by
    let z : X := x + ((t : ℂ)⁻¹) • w
    have hAz : A z = A x := by dsimp [z]; rw [map_add, map_smul, hAw, smul_zero, add_zero]
    have hsum : (A + (t : ℂ) • T) z = A x + v + (t : ℂ) • T x := by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hTz : T z = T x + ((t : ℂ)⁻¹) • v := by dsimp [z]; rw [map_add, map_smul, hTw']
      calc (A + (t : ℂ) • T) z = A z + (t : ℂ) • T z := rfl
        _ = A x + (t : ℂ) • (T x + ((t : ℂ)⁻¹) • v) := by rw [hAz, hTz]
        _ = A x + ((t : ℂ) • T x + ((t : ℂ) * (t : ℂ)⁻¹) • v) := by rw [smul_add, smul_smul]
        _ = A x + v + (t : ℂ) • T x := by rw [mul_inv_cancel₀ ht0, one_smul]; abel
    have hstep := hgap z ht.le
    rw [hAz, hsum] at hstep
    calc c * ‖A x‖ ≤ ‖A x + v + (t : ℂ) • T x‖ := hstep
      _ ≤ ‖A x + v‖ + ‖(t : ℂ) • T x‖ := norm_add_le _ _
      _ = ‖A x + v‖ + t * ‖T x‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hlim : Tendsto (fun n : ℕ ↦ ‖A x + v‖ + (1 / ((n : ℝ) + 1)) * ‖T x‖) atTop
      (𝓝 ‖A x + v‖) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := ‖A x + v‖)).add (h0.mul tendsto_const_nhds)
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hineq (1 / ((n : ℝ) + 1)) (by positivity))

/-- **Range-kernel disjointness under angle `< π`** (Lemma , part 1):
if `T ∈ pencilClass A` and `operatorAngle A s T < π`, then `Disjoint A.range A.ker` holds in any
complex normed space without requiring completeness or closedness of `A.range`. -/
theorem disjoint_range_ker_of_operatorAngle_lt_pi
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A T : X →L[ℂ] X} (hT : T ∈ pencilClass A) (hφ : operatorAngle A s T < Real.pi) :
    Disjoint A.range A.ker := by
  obtain ⟨_, hc, hgap⟩ := exists_pos_gap_range_ker_of_operatorAngle_lt_pi hs hT hφ
  exact Submodule.disjoint_of_forall_norm_le_norm_add hc hgap

/-- **Closed direct sum under angle `< π`** (repaired Lemma , part 2): on a complex
Banach space `X`, if `T ∈ pencilClass A`, `operatorAngle A s T < π`, and `A.range` is closed, then
`Disjoint A.range A.ker` and `A.range ⊔ A.ker` is closed. -/
theorem isClosed_sup_range_ker_of_operatorAngle_lt_pi [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A T : X →L[ℂ] X} (hT : T ∈ pencilClass A) (hφ : operatorAngle A s T < Real.pi)
    (hclosed : IsClosed (A.range : Set X)) :
    Disjoint A.range A.ker ∧ IsClosed ((A.range ⊔ A.ker : Submodule ℂ X) : Set X) := by
  obtain ⟨c, hc, hgap⟩ := exists_pos_gap_range_ker_of_operatorAngle_lt_pi hs hT hφ
  exact Submodule.isClosed_sup_of_forall_norm_le_norm_add hclosed A.isClosed_ker hc hgap

/-- **Sharpness of closed range for angle-separated direct sums**: when `T ∈ pencilClass A` and
`operatorAngle A s T < π` on a Banach space `X`, `A.range ⊔ A.ker` is closed if and only if
`A.range` is closed. -/
theorem isClosed_sup_range_ker_iff_isClosed_range_of_operatorAngle_lt_pi [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A T : X →L[ℂ] X} (hT : T ∈ pencilClass A) (hφ : operatorAngle A s T < Real.pi) :
    IsClosed ((A.range ⊔ A.ker : Submodule ℂ X) : Set X) ↔ IsClosed (A.range : Set X) :=
  ⟨fun hsup ↦ (isClosed_range_sq_of_disjoint_of_isClosed_sup A
    (disjoint_range_ker_of_operatorAngle_lt_pi hs hT hφ) hsup).1,
    fun hclosed ↦ (isClosed_sup_range_ker_of_operatorAngle_lt_pi hs hT hφ hclosed).2⟩

private lemma inner_lpTwoNat_eq {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    {s : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) : s x y = ⟪y, x⟫_ℂ := by
  let : NormedSpace ℝ (lp (fun _ : ℕ ↦ ℂ) 2) := NormedSpace.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := IsScalarTower.restrictScalars ℝ ℂ _
  let : NormedSpace.IsSmoothNorm (lp (fun _ : ℕ ↦ ℂ) 2) :=
    NormedSpace.isSmoothNorm_of_innerProductSpace ℂ
  rw [hs.eq_smoothSemiInnerProduct, NormedSpace.smoothSemiInnerProduct_eq_inner]

/-- **Counterexample omitting closed range (Note 1)**: on the infinite-dimensional Hilbert
space `lp (fun _ : ℕ ↦ ℂ) 2`, the positive compact diagonal operator `(A x) n = (n + 2)⁻¹ * x n`
has `1 ∈ pencilClass A`, `operatorAngle A s 1 ≤ π / 2 < π` for every semi-inner product `s`, and
`A.ker = ⊥`, yet `A.range ⊔ A.ker` is not closed (because `A.range` is not closed). -/
theorem exists_pencilClass_operatorAngle_lt_pi_not_isClosed_sup_range_ker :
    ∃ A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∈ pencilClass A ∧
      A.ker = ⊥ ∧
      ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ¬ IsClosed ((A.range ⊔ A.ker : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
        Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ∀ s : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 → ℂ,
        NormedSpace.IsSemiInnerProduct ℂ s →
          operatorAngle A s 1 ≤ Real.pi / 2 ∧ operatorAngle A s 1 < Real.pi := by
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨((n : ℝ) + 2)⁻¹, by positivity⟩
  have hc : Antitone c := fun m n hmn ↦ by
    change ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹
    exact inv_anti₀ (by positivity) (by gcongr)
  let A := lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc)
  have hA_apply : ∀ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ),
      (A x) n = ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x n := fun x n ↦ by
    dsimp only [A]
    rw [lp.diagonalCLM_apply, lp.ofAntitone_apply]
    rfl
  have hker : A.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro x hx; ext n
    have hxn : ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x n = 0 := by
      rw [← hA_apply x n]
      exact congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hx
    have hc_ne : ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)).ne'
    exact (mul_eq_zero.mp hxn).resolve_left hc_ne
  have hy_memℓp : Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) 2 := by
    refine (memℓp_gen_iff (by norm_num)).mpr
      (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        Nat.succ_injective).congr fun n ↦ ?_)
    have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
    rw [htoReal, Real.rpow_two, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    push_cast; rw [inv_pow, one_div]
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ), hy_memℓp⟩
  have hy_not_mem : y ∉ A.range := by
    rintro ⟨x, hx⟩
    have hnorm_ge : ∀ n : ℕ, 1 ≤ ‖x n‖ := fun n ↦ by
      have hxn : ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x n = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
        rw [← hA_apply x n]
        exact congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) hx
      have h1 : (((n : ℝ) + 2 : ℝ) : ℂ) * ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (by positivity : (n : ℝ) + 2 ≠ 0)
      have hx_eq : x n = ((((n : ℝ) + 2) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
        calc x n = (((n : ℝ) + 2 : ℝ) : ℂ) * (((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x n) := by
              rw [← mul_assoc, h1, one_mul]
          _ = (((n : ℝ) + 2 : ℝ) : ℂ) * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by rw [hxn]
          _ = ((((n : ℝ) + 2) / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hx_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (one_le_div (by positivity)).mpr (by linarith)
    have hsumm : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
      simpa using x.prop.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    obtain ⟨n, hn⟩ := (hsumm.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
    have hsq : 1 ≤ ‖x n‖ ^ 2 := by nlinarith [hnorm_ge n]
    linarith
  have hy_closure : y ∈ closure (A.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    have hsumm : Summable fun n : ℕ ↦ ‖y n‖ ^ 2 := by
      simpa using y.prop.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖y (n + N)‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun N : ℕ ↦ ∑' n : ℕ, ‖y (n + N)‖ ^ 2) =
          fun N : ℕ ↦ (∑' n : ℕ, ‖y n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖y n‖ ^ 2 := funext fun N ↦
        eq_sub_of_add_eq' (hsumm.sum_add_tsum_nat_add N)
      rw [heq]
      have hsub :=
        (tendsto_const_nhds (x := ∑' n : ℕ, ‖y n‖ ^ 2)).sub hsumm.tendsto_sum_tsum_nat
      rwa [sub_self] at hsub
    obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2))).exists
    let x : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ∑ n ∈ Finset.range N, lp.single 2 n ((((n : ℝ) + 2 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hAx_coord : ∀ m : ℕ, (A x) m = if m < N then y m else 0 := fun m ↦ by
      rw [hA_apply x m]
      change ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) * (∑ n ∈ Finset.range N,
        lp.single 2 n ((((n : ℝ) + 2 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) m = if m < N then y m else 0
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_congr rfl (fun n _ ↦ by
        rw [lp.coeFn_single, Pi.single_apply]), Finset.sum_ite_eq]
      by_cases hm : m < N
      · simp only [Finset.mem_range.mpr hm, hm, ↓reduceIte]
        have h1 : ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) * (((m : ℝ) + 2 : ℝ) : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ (by positivity : (m : ℝ) + 2 ≠ 0)
        calc ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) * ((((m : ℝ) + 2 : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ)
            = ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) * (((m : ℝ) + 2 : ℝ) : ℂ) *
                ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; ring
          _ = y m := by rw [h1, one_mul]
      · simp only [mt Finset.mem_range.mp hm, hm, ↓reduceIte, mul_zero]
    have hdiff_coord : ∀ m : ℕ, (A x - y) m = if m < N then 0 else -y m := fun m ↦ by
      change (A x) m - y m = _; rw [hAx_coord m]; split_ifs <;> simp
    have hnorm_diff : ‖A x - y‖ ^ 2 = ∑' n : ℕ, ‖y (n + N)‖ ^ 2 := by
      have hsq := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (A x - y)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hdiff_coord] at hsq
      have hsumm_d : Summable fun m : ℕ ↦ ‖if m < N then (0 : ℂ) else -y m‖ ^ 2 :=
        hsumm.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by split_ifs <;> simp
      rw [hsq, ← hsumm_d.sum_add_tsum_nat_add N,
        Finset.sum_eq_zero (fun m hm ↦ by simp [Finset.mem_range.mp hm]), zero_add]
      exact tsum_congr fun n ↦ by simp [show ¬ n + N < N by omega]
    refine ⟨A x, ⟨x, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hsq_lt : ‖A x - y‖ ^ 2 < ε ^ 2 := hnorm_diff ▸ hN
    nlinarith [norm_nonneg (A x - y), hε]
  have hnot_closed_range : ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := fun hcl ↦ by
    rw [hcl.closure_eq] at hy_closure; exact hy_not_mem hy_closure
  have hnot_closed_sup :
      ¬ IsClosed ((A.range ⊔ A.ker : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
        Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rwa [hker, sup_bot_eq]
  refine ⟨A, one_mem_pencilClass A, hker, hnot_closed_range, hnot_closed_sup, fun s hs ↦ ?_⟩
  have hle : operatorAngle A s 1 ≤ Real.pi / 2 := by
    refine operatorAngle_le_pi_div_two_of_re_nonneg hs fun x _ _ ↦ ?_
    rw [inner_lpTwoNat_eq hs, one_apply_eq_self]
    have hre_eq : ⟪x, A x⟫_ℂ = ∑' n : ℕ, star (x n) * (((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x n) := by
      rw [lp.inner_eq_tsum x (A x)]
      exact tsum_congr fun n ↦ by rw [RCLike.inner_apply, RCLike.star_def, mul_comm, hA_apply x n]
    have hsumm_real : Summable fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ * ‖x n‖ ^ 2 := by
      refine (x.prop.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ ?_
      simpa [Real.rpow_two] using
        mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (by linarith))
    have hterm : ∀ n : ℕ, star (x n) * (((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x n) =
        ((((n : ℝ) + 2)⁻¹ * ‖x n‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
      have hstar : star (x n) * x n = ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
      calc star (x n) * (((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x n)
          = ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * (star (x n) * x n) := by ring
        _ = ((((n : ℝ) + 2)⁻¹ * ‖x n‖ ^ 2 : ℝ) : ℂ) := by rw [hstar]; push_cast; ring
    simp_rw [hterm] at hre_eq
    have hofReal : ∑' n : ℕ, ((((n : ℝ) + 2)⁻¹ * ‖x n‖ ^ 2 : ℝ) : ℂ) =
        ((∑' n : ℕ, ((n : ℝ) + 2)⁻¹ * ‖x n‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.map_tsum hsumm_real).symm
    have hre : RCLike.re (((∑' n : ℕ, ((n : ℝ) + 2)⁻¹ * ‖x n‖ ^ 2 : ℝ) : ℂ)) =
        ∑' n : ℕ, ((n : ℝ) + 2)⁻¹ * ‖x n‖ ^ 2 :=
      Complex.ofReal_re _
    rw [hre_eq, hofReal, hre]
    exact tsum_nonneg fun _ ↦ by positivity
  exact ⟨hle, hle.trans_lt (by linarith [Real.pi_pos])⟩

/-- **Formal disproof of unguarded Lemma  (Note 1)**: omitting closedness of
`A.range` renders Lemma  false on complex Banach spaces. -/
theorem not_lemma_closed_without_closed_range :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (s : X → X → ℂ) (_ : NormedSpace.IsSemiInnerProduct ℂ s) (A T : X →L[ℂ] X),
      T ∈ pencilClass A → operatorAngle A s T < Real.pi →
      IsClosed ((A.range ⊔ A.ker : Submodule ℂ X) : Set X) ∧ Disjoint A.range A.ker) := by
  intro h
  obtain ⟨A, h1, _, _, hnot_closed, hs⟩ :=
    exists_pencilClass_operatorAngle_lt_pi_not_isClosed_sup_range_ker
  obtain ⟨s, hsemi⟩ := NormedSpace.exists_isSemiInnerProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  exact hnot_closed (h (lp (fun _ : ℕ ↦ ℂ) 2) s hsemi A 1 h1 (hs s hsemi).2).1

end ClosedSumAndNoteOne

section DescentLemma

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Laursen--Mbekhta closed-sum equivalence** (Lemma ): in a complex Banach
space `X`, if `Disjoint A.range A.ker`, then `A.range ⊔ A.ker` is closed if and only if
`range (A ^ 2)` is closed. -/
theorem isClosed_sup_range_ker_iff_isClosed_range_sq [CompleteSpace X] (A : X →L[ℂ] X)
    (hdisj : Disjoint A.range A.ker) :
    IsClosed ((A.range ⊔ A.ker : Submodule ℂ X) : Set X) ↔
      IsClosed (LinearMap.range (A.toLinearMap ^ 2) : Set X) :=
  ContinuousLinearMap.isClosed_sup_range_ker_iff_isClosed_range_sq A hdisj

end DescentLemma

section ProjectionAndNoteTwo

private lemma pi_fin_two_norm_eq {v : Fin 2 → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : ‖v 0‖ ≤ r) (h1 : ‖v 1‖ ≤ r) (heq : ‖v 0‖ = r ∨ ‖v 1‖ = r) : ‖v‖ = r :=
  le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ by fin_cases i <;> simpa)
    (heq.elim (fun h ↦ h ▸ by simpa using norm_le_pi_norm v 0)
      (fun h ↦ h ▸ by simpa using norm_le_pi_norm v 1))

private lemma unit_phase_norm_and_mul (a : ℂ) :
    let ζ : ℂ := if a = 0 then 1 else star a / (‖a‖ : ℂ)
    ‖ζ‖ = 1 ∧ ζ * a = (‖a‖ : ℂ) := by
  intro ζ
  by_cases ha : a = 0
  · simp [ζ, ha]
  · have hζ : ζ = star a / (‖a‖ : ℂ) := by simp [ζ, ha]
    have ha0 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    refine ⟨?_, ?_⟩
    · rw [hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a), norm_star,
        div_self (norm_ne_zero_iff.mpr ha)]
    · rw [hζ, div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul]
      field_simp [ha0]
      rfl

/-- The oblique continuous idempotent `P(z₀, z₁) = (z₀ - 3 z₁, 0)` on `(Fin 2 → ℂ, ‖·‖_∞)`. -/
noncomputable def finTwoObliqueIdempotent : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    if i = 0 then ContinuousLinearMap.proj 0 - (3 : ℂ) • ContinuousLinearMap.proj 1 else 0

/-- Defining formula for `finTwoObliqueIdempotent`. -/
theorem finTwoObliqueIdempotent_def :
    finTwoObliqueIdempotent = ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.proj 0 - (3 : ℂ) • ContinuousLinearMap.proj 1 else 0 :=
  by rfl

/-- Coordinate evaluation formula for `finTwoObliqueIdempotent`. -/
@[simp, grind =] theorem finTwoObliqueIdempotent_apply (v : Fin 2 → ℂ) (i : Fin 2) :
    finTwoObliqueIdempotent v i = if i = 0 then v 0 - 3 * v 1 else 0 := by
  fin_cases i <;> simp [finTwoObliqueIdempotent_def]

/-- `finTwoObliqueIdempotent` is an idempotent operator (`P * P = P`). -/
theorem isIdempotentElem_finTwoObliqueIdempotent :
    IsIdempotentElem finTwoObliqueIdempotent := by
  ext v i; fin_cases i <;> simp [finTwoObliqueIdempotent]

/-- Every pencil operator `T ∈ pencilClass finTwoObliqueIdempotent` satisfies
`operatorAngle finTwoObliqueIdempotent s T = π` for every semi-inner product `s`. -/
theorem finTwoObliqueIdempotent_operatorAngle_eq_pi
    {s : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)} (hT : T ∈ pencilClass finTwoObliqueIdempotent) :
    operatorAngle finTwoObliqueIdempotent s T = Real.pi := by
  let P := finTwoObliqueIdempotent
  let k₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 3 else 1
  let e₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 1
  have hk₀_ker : k₀ ∈ P.ker := by
    rw [LinearMap.mem_ker, coe_coe]; ext i; fin_cases i <;> simp [P, k₀]
  have hker_mem_span : ∀ v ∈ P.ker, ∃ a : ℂ, v = a • k₀ := fun v hv ↦ by
    have hv0 : v 0 - 3 * v 1 = 0 := by
      simpa [P] using congrArg (fun z : Fin 2 → ℂ ↦ z 0) hv
    refine ⟨v 1, ?_⟩
    ext i; fin_cases i
    · simp [k₀, sub_eq_zero.mp hv0, mul_comm]
    · simp [k₀]
  obtain ⟨hmap, _⟩ := (mem_pencilClass_iff).mp hT
  have hTk₀_ker : T k₀ ∈ P.ker := by
    rw [← hmap]
    exact Submodule.mem_map_of_mem hk₀_ker
  obtain ⟨c, hc_eq⟩ := hker_mem_span _ hTk₀_ker
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hk₀_map : k₀ ∈ P.ker.map (T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) := by rwa [hmap]
    obtain ⟨v, hv_ker, hTv⟩ := Submodule.mem_map.mp hk₀_map
    obtain ⟨a, rfl⟩ := hker_mem_span v hv_ker
    have hTv' : T (a • k₀) = k₀ := hTv
    rw [map_smul, hc_eq, hc0, zero_smul, smul_zero] at hTv'
    have h1 : (0 : ℂ) = 1 := congrArg (fun z : Fin 2 → ℂ ↦ z 1) hTv'
    norm_num at h1
  let α : ℂ := (T e₀) 0 - 3 * (T e₀) 1
  rw [operatorAngle_eq_pi_iff hs]
  refine le_antisymm ?_ (operatorCosine_mem_Icc hs P T).1
  have hlim : Tendsto (fun n : ℕ ↦ -1 + 2 * ‖α‖ / (3 * ((n : ℝ) + ‖α‖ + 1) - ‖α‖))
      atTop (𝓝 (-1 : ℝ)) := by
    have hlin : Tendsto (fun n : ℕ ↦ 3 * ((n : ℝ) + (‖α‖ + 1)) - ‖α‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := ‖α‖ + 1))).const_mul_atTop (by norm_num))
    have hadd := (tendsto_const_nhds (x := (-1 : ℝ))).add
      (by simpa using tendsto_const_nhds.div_atTop hlin :
        Tendsto (fun n : ℕ ↦ 2 * ‖α‖ / (3 * ((n : ℝ) + (‖α‖ + 1)) - ‖α‖)) atTop (𝓝 0))
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by ring
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_
  let r : ℝ := (n : ℝ) + ‖α‖ + 1
  have hr_ge : ‖α‖ + 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_pos : 0 < r := by linarith [norm_nonneg α]
  let coeff : ℂ := ((T e₀) 1 + (r : ℂ)) / c
  let x : Fin 2 → ℂ := e₀ - coeff • k₀
  have hPx : P x = e₀ := by ext i; fin_cases i <;> simp [P, x, coeff, e₀, k₀]; ring
  have hPx_ne : P x ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : Fin 2 → ℂ ↦ z 0) h0; simp [hPx, e₀] at h
  have hPx_norm : ‖P x‖ = 1 :=
    hPx ▸ pi_fin_two_norm_eq zero_le_one (by simp [e₀]) (by simp [e₀]) (Or.inl (by simp [e₀]))
  have hTx0 : (T x) 0 = α - 3 * (r : ℂ) := by
    have hTk0 : (T k₀) 0 = 3 * c := by
      simpa [k₀, mul_comm] using congrArg (fun z : Fin 2 → ℂ ↦ z 0) hc_eq
    calc (T x) 0 = (T e₀) 0 - coeff * (T k₀) 0 := by simp [x]
      _ = α - 3 * (r : ℂ) := by rw [hTk0]; dsimp [α, coeff]; field_simp [hc_ne]; ring
  have hTx1 : (T x) 1 = -(r : ℂ) := by
    have hTk1 : (T k₀) 1 = c := by
      simpa [k₀] using congrArg (fun z : Fin 2 → ℂ ↦ z 1) hc_eq
    calc (T x) 1 = (T e₀) 1 - coeff * (T k₀) 1 := by simp [x]
      _ = -(r : ℂ) := by rw [hTk1]; dsimp [coeff]; field_simp [hc_ne]; ring
  have hnorm_Tx0_lb : 3 * r - ‖α‖ ≤ ‖(T x) 0‖ := by
    have hsub : ‖(3 * (r : ℂ))‖ - ‖α‖ ≤ ‖3 * (r : ℂ) - α‖ := norm_sub_norm_le _ _
    have h3r : ‖(3 * (r : ℂ))‖ = 3 * r := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hsym : ‖(T x) 0‖ = ‖3 * (r : ℂ) - α‖ := by rw [hTx0, norm_sub_rev]
    linarith
  have hnorm_Tx1 : ‖(T x) 1‖ = r := by
    rw [hTx1, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hgap01 : ‖(T x) 1‖ < ‖(T x) 0‖ := by linarith [norm_nonneg α]
  have hTx_norm : ‖T x‖ = ‖(T x) 0‖ :=
    pi_fin_two_norm_eq (norm_nonneg _) le_rfl hgap01.le (Or.inl rfl)
  have hTx_pos : 0 < ‖T x‖ := by linarith
  have hTx_ne : T x ≠ 0 := norm_ne_zero_iff.mp hTx_pos.ne'
  let f : StrongDual ℂ (Fin 2 → ℂ) := hs.toStrongDual (T x)
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp (hs.mem_dualitySet (T x))
  let a : ℂ := f e₀; let b : ℂ := f e₁
  let ζ₀ : ℂ := if a = 0 then 1 else star a / (‖a‖ : ℂ)
  let ζ₁ : ℂ := if b = 0 then 1 else star b / (‖b‖ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := (unit_phase_norm_and_mul a).1
  have hζ₀a : ζ₀ * a = (‖a‖ : ℂ) := (unit_phase_norm_and_mul a).2
  have hζ₁_norm : ‖ζ₁‖ = 1 := (unit_phase_norm_and_mul b).1
  have hζ₁b : ζ₁ * b = (‖b‖ : ℂ) := (unit_phase_norm_and_mul b).2
  let w : Fin 2 → ℂ := ζ₀ • e₀ + ζ₁ • e₁
  have hw_norm : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    fin_cases i <;> simp [w, e₀, e₁, hζ₀_norm, hζ₁_norm]
  have hsum_le : ‖a‖ + ‖b‖ ≤ ‖T x‖ := by
    have hfw : f w = ((‖a‖ + ‖b‖ : ℝ) : ℂ) := by
      simp only [w, map_add, map_smul, smul_eq_mul]
      rw [hζ₀a, hζ₁b, ← Complex.ofReal_add]
    have hle := f.le_opNorm w
    rw [hfw, hfn, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hw_norm)
  have hTx_dec : T x = (T x 0) • e₀ + (T x 1) • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hfTx : f (T x) = T x 0 * a + T x 1 * b := by nth_rw 1 [hTx_dec]; simp [a, b]
  have hsq_le : ‖T x‖ ^ 2 ≤ ‖(T x) 0‖ * ‖a‖ + ‖(T x) 1‖ * ‖b‖ := by
    calc ‖T x‖ ^ 2 = ‖((‖T x‖ : ℂ) ^ 2)‖ := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      _ = ‖f (T x)‖ := congrArg norm hfx.symm
      _ = ‖T x 0 * a + T x 1 * b‖ := by rw [hfTx]
      _ ≤ ‖T x 0 * a‖ + ‖T x 1 * b‖ := norm_add_le _ _
      _ = ‖T x 0‖ * ‖a‖ + ‖T x 1‖ * ‖b‖ := by rw [norm_mul, norm_mul]
  have hb_zero : b = 0 := by
    have hprod_le : (‖(T x) 0‖ - ‖(T x) 1‖) * ‖b‖ ≤ 0 := by nlinarith [hTx_norm]
    exact norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hprod_le (sub_pos.mpr hgap01)) (norm_nonneg _))
  have ha_eq : a = star (T x 0) := by
    have heq : T x 0 * a = ((‖T x 0‖ : ℂ) ^ 2) := by
      calc T x 0 * a = f (T x) := by rw [hfTx, hb_zero, mul_zero, add_zero]
        _ = ((‖T x‖ : ℂ) ^ 2) := hfx
        _ = ((‖T x 0‖ : ℂ) ^ 2) := by rw [hTx_norm]
    have hTx0_ne : T x 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [← hTx_norm]; exact hTx_pos.ne')
    have hmul : T x 0 * star (T x 0) = ((‖T x 0‖ : ℂ) ^ 2) := by
      rw [RCLike.star_def, RCLike.mul_conj]; rfl
    exact mul_left_cancel₀ hTx0_ne (heq.trans hmul.symm)
  have hs_re : RCLike.re (s (P x) (T x)) = RCLike.re α - 3 * r := by
    rw [← hs.toStrongDual_apply (P x) (T x), hPx, show f e₀ = a from rfl, ha_eq, hTx0]
    simp [RCLike.star_def]
  have hcos := operatorCosine_le_div_norm hs hPx_ne hTx_ne
  rw [hs_re, hPx_norm, one_mul, hTx_norm, hTx0] at hcos
  have hnorm_ub : ‖α - 3 * (r : ℂ)‖ ≤ 3 * r + ‖α‖ := by
    calc ‖α - 3 * (r : ℂ)‖ ≤ ‖α‖ + ‖3 * (r : ℂ)‖ := norm_sub_le _ _
      _ = 3 * r + ‖α‖ := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; ring
  have hnorm_pos : 0 < ‖α - 3 * (r : ℂ)‖ := by rw [← hTx0, ← hTx_norm]; exact hTx_pos
  have hre_le : RCLike.re α ≤ ‖α‖ := (abs_le.mp (RCLike.abs_re_le_norm α)).2
  have hnum : RCLike.re α - 3 * r + ‖α - 3 * (r : ℂ)‖ ≤ 2 * ‖α‖ := by linarith
  have hden_pos : 0 < 3 * r - ‖α‖ := by linarith [norm_nonneg α]
  have hstep1 : (RCLike.re α - 3 * r) / ‖α - 3 * (r : ℂ)‖ ≤
      -1 + 2 * ‖α‖ / ‖α - 3 * (r : ℂ)‖ := by
    rw [← sub_le_iff_le_add', sub_neg_eq_add, add_comm ((RCLike.re α - 3 * r) / _)]
    have h1 : 1 + (RCLike.re α - 3 * r) / ‖α - 3 * (r : ℂ)‖ =
        (RCLike.re α - 3 * r + ‖α - 3 * (r : ℂ)‖) / ‖α - 3 * (r : ℂ)‖ := by
      field_simp [hnorm_pos.ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_right hnum hnorm_pos.le
  have hstep2 : 2 * ‖α‖ / ‖α - 3 * (r : ℂ)‖ ≤ 2 * ‖α‖ / (3 * r - ‖α‖) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos (by simpa [hTx0] using hnorm_Tx0_lb)
  linarith

/-- **Counterexample omitting uniform convexity for idempotents (Note 2)**: on the complex
Banach space `(Fin 2 → ℂ, ‖·‖_∞)` (which is finite-dimensional and reflexive, but not uniformly
convex), the oblique idempotent `P(z₀, z₁) = (z₀ - 3 z₁, 0)` satisfies `operatorAngle P s 1 = π`
for every compatible Lumer--Giles semi-inner product `s`. -/
theorem exists_isIdempotentElem_operatorAngle_one_eq_pi :
    ∃ P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ),
      IsIdempotentElem P ∧
      ∀ s : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ,
        NormedSpace.IsSemiInnerProduct ℂ s → operatorAngle P s 1 = Real.pi :=
  ⟨finTwoObliqueIdempotent, isIdempotentElem_finTwoObliqueIdempotent,
    fun _ hs ↦ finTwoObliqueIdempotent_operatorAngle_eq_pi hs
      (one_mem_pencilClass finTwoObliqueIdempotent)⟩

/-- **Formal disproof of unguarded Lemma  (Note 2)**: omitting uniform
convexity renders Lemma  false on complex Banach spaces. -/
theorem not_lemma_projection_without_uniformConvex :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (s : X → X → ℂ) (_ : NormedSpace.IsSemiInnerProduct ℂ s) (P : X →L[ℂ] X),
      IsIdempotentElem P → operatorAngle P s 1 < Real.pi) := by
  intro h
  obtain ⟨P, hP, hs⟩ := exists_isIdempotentElem_operatorAngle_one_eq_pi
  obtain ⟨s, hsemi⟩ := NormedSpace.exists_isSemiInnerProduct ℂ (Fin 2 → ℂ)
  exact (hs s hsemi).not_lt (h (Fin 2 → ℂ) s hsemi P hP)

/-- **Strict angle bound for idempotents in uniformly convex spaces** (repaired Lemma
): in a uniformly convex complex normed space `X`, every continuous idempotent
`P : X →L[ℂ] X` satisfies `operatorAngle P s 1 < π` for every Lumer--Giles semi-inner product
`s`. -/
theorem operatorAngle_one_lt_pi_of_isIdempotentElem
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [UniformConvexSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {P : X →L[ℂ] X} (hP : IsIdempotentElem P) :
    operatorAngle P s 1 < Real.pi := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  let : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
  obtain ⟨δ, hδ, hsep⟩ := hs.exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem hP
  refine (operatorAngle_lt_pi_iff hs).mpr ⟨δ, hδ, fun x hPx _ ↦ ?_⟩
  simpa using hsep x hPx

end ProjectionAndNoteTwo

end Papers.arxiv_2301_08471
