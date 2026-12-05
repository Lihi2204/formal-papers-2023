module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2303_06325.Defs
public import Papers.arxiv_2303_06325.FiniteSystem
public import Papers.arxiv_2303_06325.LocalParticleDensity

import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Banach Space Structure of Weighted Sequences and Global Existence of DNLS Solutions

Completeness of the weighted supremum sequence spaces `X_Φ` (`WeightedSeq Φ`), global existence of
infinite-lattice DNLS solutions for exponentially bounded initial data via Arzelà–Ascoli compactness
and Cantor diagonalization on periodic finite-box approximations, inherited weighted `U_q` and `X_p`
estimates, and continuity in weighted sequence spaces `C([0, T], X_Φ)`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_06325.IsPositiveWeight`, `Papers.arxiv_2303_06325.WeightedSeq`,
  `Papers.arxiv_2303_06325.WeightedSeq.toLpEquiv`,
  `Papers.arxiv_2303_06325.WeightedSeq.instCompleteSpace` — Banach space structure on the
  weighted sequence space `X_Φ` via an isometric equivalence to `ℓ^∞(ℤ^d, ℂ)`.
* `Papers.arxiv_2303_06325.finiteTruncTrajectory`,
  `Papers.arxiv_2303_06325.norm_finiteTruncTrajectory_le`,
  `Papers.arxiv_2303_06325.norm_finiteTruncTrajectory_sub_le` — periodic finite-box trajectories
  starting from truncated initial data, uniform pointwise bounds, and equicontinuity on `[0, T]`.
* `Papers.arxiv_2303_06325.exists_subseq_tendsto_isSolution`,
  `Papers.arxiv_2303_06325.existence_of_solutions`,
  `Papers.arxiv_2303_06325.exists_isSolution_of_mem_powerLawSpace` — global existence of
  infinite-lattice DNLS solutions as subsequential limits of finite periodic trajectories together
  with inherited `U_q` and `X_p` norm estimates.
* `Papers.arxiv_2303_06325.lipschitzOnWith_weightedSeq_of_cubeWeight`,
  `Papers.arxiv_2303_06325.continuousOn_weightedSeq_of_cubeWeight`,
  `Papers.arxiv_2303_06325.continuousOn_weightedSeq_expWeight_of_bounded`,
  `Papers.arxiv_2303_06325.continuousOn_weightedSeq_powerLawWeight_of_bounded` — continuity in
  `C([0, T], X_Φ)` under a uniform lattice-shift bound and `Φ^{1/3}`-weighted trajectory control.

## Source correspondence

* `arXiv:2303.06325v1`, Section 2 (`sec:setup-and-problem-statement`), lines 321–346: Banach space
  structure of weighted sequence spaces `X_Φ`, `U_q`, and `X_p`.
* `arXiv:2303.06325v1`, Section 4 (`sec:existence-of-dynamics`), lines 474–519: Lemma 4.1
  (`lemma:existence-of-solutions`), inherited weighted supremum norm bounds (lines 508–511), and
  Remark 4.2 (lines 513–519).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators BoundedContinuousFunction ComplexConjugate ENNReal Interval
  Topology lp
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2303_06325

/-! ### Banach space `WeightedSeq Φ` (`X_Φ`) -/

/-- Typeclass asserting that a lattice weight `Φ : ℤ^d → ℝ` is strictly positive everywhere. -/
class IsPositiveWeight {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) : Prop where
  pos : ∀ x : Fin d → ℤ, 0 < Φ x

theorem isPositiveWeight_iff {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) :
    IsPositiveWeight Φ ↔ ∀ x : Fin d → ℤ, 0 < Φ x :=
  ⟨fun h ↦ h.pos, fun h ↦ ⟨h⟩⟩

theorem IsPositiveWeight.nonneg {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} (hΦ : IsPositiveWeight Φ)
    (x : Fin d → ℤ) : 0 ≤ Φ x :=
  (hΦ.pos x).le

instance instIsPositiveWeight_expWeight (d : ℕ) (q : ℝ) : IsPositiveWeight (expWeight d q) :=
  ⟨expWeight_pos d q⟩

instance instIsPositiveWeight_powerLawWeight (d : ℕ) (p : ℝ) :
    IsPositiveWeight (powerLawWeight d p) :=
  ⟨powerLawWeight_pos d p⟩

theorem isPositiveWeight_rpow {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} (hΦ : ∀ x, 0 < Φ x) (r : ℝ) :
    IsPositiveWeight (fun x ↦ Φ x ^ r) :=
  ⟨fun x ↦ Real.rpow_pos_of_pos (hΦ x) r⟩

theorem mem_expSpace_iff_mem_weightedSpace {d : ℕ} {q : ℝ} {ψ : (Fin d → ℤ) → ℂ} :
    ψ ∈ expSpace d q ↔ ψ ∈ weightedSpace (expWeight d q) := by
  rw [mem_expSpace_iff, mem_weightedSpace_iff]

theorem mem_powerLawSpace_iff_mem_weightedSpace {d : ℕ} {p : ℝ} {ψ : (Fin d → ℤ) → ℂ} :
    ψ ∈ powerLawSpace d p ↔ ψ ∈ weightedSpace (powerLawWeight d p) := by
  rw [mem_powerLawSpace_iff, mem_weightedSpace_iff]

/-- Bundled elements of the weighted `ℓ^∞` sequence space `X_Φ` on `ℤ^d`. -/
structure WeightedSeq {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) : Type where
  /-- Underlying lattice function `ℤ^d → ℂ`. -/
  toFun : (Fin d → ℤ) → ℂ
  /-- Membership witness in the weighted supremum space `X_Φ`. -/
  mem_weightedSpace : toFun ∈ weightedSpace Φ

instance WeightedSeq.instFunLike {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) :
    FunLike (WeightedSeq Φ) (Fin d → ℤ) ℂ where
  coe ψ := ψ.toFun
  coe_injective ψ₁ ψ₂ h := by cases ψ₁; cases ψ₂; simp only at h; subst h; rfl

@[ext]
theorem WeightedSeq.ext {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} {ψ₁ ψ₂ : WeightedSeq Φ}
    (h : ∀ x, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h

@[simp]
theorem WeightedSeq.coe_mk {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) (f : (Fin d → ℤ) → ℂ)
    (hf : f ∈ weightedSpace Φ) :
    ((⟨f, hf⟩ : WeightedSeq Φ) : (Fin d → ℤ) → ℂ) = f := by rfl

theorem WeightedSeq.toFun_eq_coe {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} (ψ : WeightedSeq Φ) :
    ψ.toFun = ⇑ψ := by rfl

theorem WeightedSeq.coe_mem_weightedSpace {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} (ψ : WeightedSeq Φ) :
    (ψ : (Fin d → ℤ) → ℂ) ∈ weightedSpace Φ :=
  ψ.mem_weightedSpace

theorem add_mem_weightedSpace {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} (hΦ : ∀ x, 0 ≤ Φ x)
    {f g : (Fin d → ℤ) → ℂ} (hf : f ∈ weightedSpace Φ) (hg : g ∈ weightedSpace Φ) :
    f + g ∈ weightedSpace Φ := by
  rw [mem_weightedSpace_iff]
  refine ⟨weightedNorm Φ f + weightedNorm Φ g, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  calc ‖(f + g) x‖ * Φ x
      ≤ (‖f x‖ + ‖g x‖) * Φ x := mul_le_mul_of_nonneg_right (norm_add_le _ _) (hΦ x)
    _ = ‖f x‖ * Φ x + ‖g x‖ * Φ x := add_mul _ _ _
    _ ≤ weightedNorm Φ f + weightedNorm Φ g :=
        add_le_add (mul_weight_le_weightedNorm hf x) (mul_weight_le_weightedNorm hg x)

theorem neg_mem_weightedSpace {d : ℕ} {Φ : (Fin d → ℤ) → ℝ}
    {f : (Fin d → ℤ) → ℂ} (hf : f ∈ weightedSpace Φ) : -f ∈ weightedSpace Φ := by
  simpa [mem_weightedSpace_iff] using hf

theorem sub_mem_weightedSpace {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} (hΦ : ∀ x, 0 ≤ Φ x)
    {f g : (Fin d → ℤ) → ℂ} (hf : f ∈ weightedSpace Φ) (hg : g ∈ weightedSpace Φ) :
    f - g ∈ weightedSpace Φ := by
  rw [sub_eq_add_neg]; exact add_mem_weightedSpace hΦ hf (neg_mem_weightedSpace hg)

theorem smul_mem_weightedSpace {d : ℕ} {Φ : (Fin d → ℤ) → ℝ}
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (c : 𝕜) {f : (Fin d → ℤ) → ℂ} (hf : f ∈ weightedSpace Φ) :
    c • f ∈ weightedSpace Φ := by
  rw [mem_weightedSpace_iff]
  refine ⟨‖c‖ * weightedNorm Φ f, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  calc ‖(c • f) x‖ * Φ x
      = ‖c‖ * (‖f x‖ * Φ x) := by simp [norm_smul, mul_assoc]
    _ ≤ ‖c‖ * weightedNorm Φ f :=
        mul_le_mul_of_nonneg_left (mul_weight_le_weightedNorm hf x) (norm_nonneg c)

theorem nsmul_mem_weightedSpace {d : ℕ} {Φ : (Fin d → ℤ) → ℝ}
    (n : ℕ) {f : (Fin d → ℤ) → ℂ} (hf : f ∈ weightedSpace Φ) : n • f ∈ weightedSpace Φ := by
  have h : n • f = ((n : ℝ) • f) := by ext x; simp [nsmul_eq_mul]
  rw [h]; exact smul_mem_weightedSpace (n : ℝ) hf

theorem zsmul_mem_weightedSpace {d : ℕ} {Φ : (Fin d → ℤ) → ℝ}
    (n : ℤ) {f : (Fin d → ℤ) → ℂ} (hf : f ∈ weightedSpace Φ) : n • f ∈ weightedSpace Φ := by
  have h : n • f = ((n : ℝ) • f) := by ext x; simp [zsmul_eq_mul]
  rw [h]; exact smul_mem_weightedSpace (n : ℝ) hf

private lemma weightedNorm_add_le {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} (hΦ : ∀ x, 0 ≤ Φ x)
    {f g : (Fin d → ℤ) → ℂ} (hf : f ∈ weightedSpace Φ) (hg : g ∈ weightedSpace Φ) :
    weightedNorm Φ (f + g) ≤ weightedNorm Φ f + weightedNorm Φ g := by
  refine ((mem_weightedSpace_and_weightedNorm_le_iff hΦ (f + g) _).mpr
    ⟨add_nonneg (weightedNorm_nonneg hΦ hf) (weightedNorm_nonneg hΦ hg), fun x ↦ ?_⟩).2
  calc ‖(f + g) x‖ * Φ x
      ≤ (‖f x‖ + ‖g x‖) * Φ x := mul_le_mul_of_nonneg_right (norm_add_le _ _) (hΦ x)
    _ = ‖f x‖ * Φ x + ‖g x‖ * Φ x := add_mul _ _ _
    _ ≤ weightedNorm Φ f + weightedNorm Φ g :=
        add_le_add (mul_weight_le_weightedNorm hf x) (mul_weight_le_weightedNorm hg x)

noncomputable instance WeightedSeq.instNormedAddCommGroup {d : ℕ} (Φ : (Fin d → ℤ) → ℝ)
    [hΦ : IsPositiveWeight Φ] : NormedAddCommGroup (WeightedSeq Φ) where
  zero := ⟨0, zero_mem_weightedSpace Φ⟩
  add ψ₁ ψ₂ := ⟨⇑ψ₁ + ⇑ψ₂, add_mem_weightedSpace hΦ.nonneg ψ₁.2 ψ₂.2⟩
  neg ψ := ⟨-⇑ψ, neg_mem_weightedSpace ψ.2⟩
  sub ψ₁ ψ₂ := ⟨⇑ψ₁ - ⇑ψ₂, sub_mem_weightedSpace hΦ.nonneg ψ₁.2 ψ₂.2⟩
  nsmul n ψ := ⟨n • ⇑ψ, nsmul_mem_weightedSpace n ψ.2⟩
  zsmul n ψ := ⟨n • ⇑ψ, zsmul_mem_weightedSpace n ψ.2⟩
  norm ψ := weightedNorm Φ ⇑ψ
  dist ψ₁ ψ₂ := weightedNorm Φ (⇑ψ₁ - ⇑ψ₂)
  edist ψ₁ ψ₂ := ENNReal.ofReal (weightedNorm Φ (⇑ψ₁ - ⇑ψ₂))
  add_assoc _ _ _ := WeightedSeq.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := WeightedSeq.ext fun _ ↦ zero_add _
  add_zero _ := WeightedSeq.ext fun _ ↦ add_zero _
  nsmul_zero _ := WeightedSeq.ext fun x ↦ congr_fun (zero_nsmul _) x
  nsmul_succ n ψ := WeightedSeq.ext fun x ↦ congr_fun (succ_nsmul (⇑ψ) n) x
  zsmul_zero' _ := WeightedSeq.ext fun x ↦ congr_fun (zero_zsmul _) x
  zsmul_succ' n ψ := WeightedSeq.ext fun x ↦ by
    change (((n + 1 : ℕ) : ℤ) • (⇑ψ) x) = (n : ℤ) • (⇑ψ) x + ψ x
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n ψ := WeightedSeq.ext fun x ↦ by
    change (Int.negSucc n • (⇑ψ) x) = -((n.succ : ℤ) • (⇑ψ) x)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel _ := WeightedSeq.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := WeightedSeq.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := WeightedSeq.ext fun _ ↦ sub_eq_add_neg _ _
  dist_self ψ := by simp [weightedNorm_def]
  dist_comm ψ₁ ψ₂ := by simp [weightedNorm_def, norm_sub_rev]
  dist_triangle ψ₁ ψ₂ ψ₃ := by
    rw [show ⇑ψ₁ - ⇑ψ₃ = (⇑ψ₁ - ⇑ψ₂) + (⇑ψ₂ - ⇑ψ₃) by abel]
    exact weightedNorm_add_le hΦ.nonneg
      (sub_mem_weightedSpace hΦ.nonneg ψ₁.2 ψ₂.2)
      (sub_mem_weightedSpace hΦ.nonneg ψ₂.2 ψ₃.2)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {ψ₁ ψ₂} h := by
    change weightedNorm Φ (⇑ψ₁ - ⇑ψ₂) = 0 at h
    refine WeightedSeq.ext fun x ↦ ?_
    have hmem := sub_mem_weightedSpace hΦ.nonneg ψ₁.2 ψ₂.2
    have hmul0 : ‖ψ₁ x - ψ₂ x‖ * Φ x = 0 := le_antisymm
      ((mul_weight_le_weightedNorm hmem x).trans_eq h)
      (mul_nonneg (norm_nonneg _) (hΦ.nonneg x))
    exact sub_eq_zero.mp <| norm_eq_zero.mp <| (mul_eq_zero.mp hmul0).resolve_right (hΦ.pos x).ne'
  dist_eq ψ₁ ψ₂ := by
    change weightedNorm Φ (⇑ψ₁ - ⇑ψ₂) = weightedNorm Φ (-(⇑ψ₁) + ⇑ψ₂)
    simp only [weightedNorm_def]
    refine iSup_congr fun x ↦ ?_
    congr 1; simp [neg_add_eq_sub, norm_sub_rev]

noncomputable instance WeightedSeq.instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) [hΦ : IsPositiveWeight Φ] :
    NormedSpace 𝕜 (WeightedSeq Φ) where
  smul c ψ := ⟨c • ⇑ψ, smul_mem_weightedSpace c ψ.2⟩
  one_smul _ := WeightedSeq.ext fun _ ↦ one_smul 𝕜 _
  mul_smul _ _ _ := WeightedSeq.ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := WeightedSeq.ext fun _ ↦ smul_zero _
  smul_add _ _ _ := WeightedSeq.ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := WeightedSeq.ext fun _ ↦ add_smul _ _ _
  zero_smul _ := WeightedSeq.ext fun _ ↦ zero_smul 𝕜 _
  norm_smul_le c ψ := by
    change weightedNorm Φ (c • ⇑ψ) ≤ ‖c‖ * weightedNorm Φ ⇑ψ
    refine ((mem_weightedSpace_and_weightedNorm_le_iff hΦ.nonneg (c • ⇑ψ) _).mpr
      ⟨mul_nonneg (norm_nonneg c) (weightedNorm_nonneg hΦ.nonneg ψ.2), fun x ↦ ?_⟩).2
    calc ‖(c • ⇑ψ) x‖ * Φ x
        = ‖c‖ * (‖ψ x‖ * Φ x) := by simp [norm_smul, mul_assoc]
      _ ≤ ‖c‖ * weightedNorm Φ ⇑ψ :=
          mul_le_mul_of_nonneg_left (mul_weight_le_weightedNorm ψ.2 x) (norm_nonneg c)

@[simp, grind =]
theorem WeightedSeq.coe_zero {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) [IsPositiveWeight Φ] :
    ⇑(0 : WeightedSeq Φ) = 0 := by rfl

@[simp, grind =]
theorem WeightedSeq.coe_add {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ₁ ψ₂ : WeightedSeq Φ) : ⇑(ψ₁ + ψ₂) = ⇑ψ₁ + ⇑ψ₂ := by rfl

@[simp, grind =]
theorem WeightedSeq.coe_neg {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ : WeightedSeq Φ) : ⇑(-ψ) = -⇑ψ := by rfl

@[simp, grind =]
theorem WeightedSeq.coe_sub {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ₁ ψ₂ : WeightedSeq Φ) : ⇑(ψ₁ - ψ₂) = ⇑ψ₁ - ⇑ψ₂ := by rfl

@[simp, grind =]
theorem WeightedSeq.coe_nsmul {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (n : ℕ) (ψ : WeightedSeq Φ) : ⇑(n • ψ) = n • ⇑ψ := by rfl

@[simp, grind =]
theorem WeightedSeq.coe_zsmul {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (n : ℤ) (ψ : WeightedSeq Φ) : ⇑(n • ψ) = n • ⇑ψ := by rfl

@[simp, grind =]
theorem WeightedSeq.coe_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (c : 𝕜) (ψ : WeightedSeq Φ) : ⇑(c • ψ) = c • ⇑ψ := by rfl

@[grind =]
theorem WeightedSeq.zero_apply {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) [IsPositiveWeight Φ]
    (x : Fin d → ℤ) : (0 : WeightedSeq Φ) x = 0 := by rfl

@[grind =]
theorem WeightedSeq.add_apply {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ₁ ψ₂ : WeightedSeq Φ) (x : Fin d → ℤ) : (ψ₁ + ψ₂) x = ψ₁ x + ψ₂ x := by rfl

@[grind =]
theorem WeightedSeq.neg_apply {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ : WeightedSeq Φ) (x : Fin d → ℤ) : (-ψ) x = -ψ x := by rfl

@[grind =]
theorem WeightedSeq.sub_apply {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ₁ ψ₂ : WeightedSeq Φ) (x : Fin d → ℤ) : (ψ₁ - ψ₂) x = ψ₁ x - ψ₂ x := by rfl

@[grind =]
theorem WeightedSeq.smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (c : 𝕜) (ψ : WeightedSeq Φ) (x : Fin d → ℤ) : (c • ψ) x = c • ψ x := by rfl

theorem WeightedSeq.norm_def {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ : WeightedSeq Φ) : ‖ψ‖ = weightedNorm Φ ⇑ψ := by rfl

theorem WeightedSeq.dist_def {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ₁ ψ₂ : WeightedSeq Φ) : dist ψ₁ ψ₂ = weightedNorm Φ (⇑ψ₁ - ⇑ψ₂) := by rfl

theorem WeightedSeq.norm_mul_weight_le {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    (ψ : WeightedSeq Φ) (x : Fin d → ℤ) : ‖ψ x‖ * Φ x ≤ ‖ψ‖ :=
  mul_weight_le_weightedNorm ψ.2 x

theorem WeightedSeq.norm_le_of_forall_le {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [hΦ : IsPositiveWeight Φ]
    {ψ : WeightedSeq Φ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x : Fin d → ℤ, ‖ψ x‖ * Φ x ≤ M) :
    ‖ψ‖ ≤ M :=
  ((mem_weightedSpace_and_weightedNorm_le_iff hΦ.nonneg (⇑ψ) M).mpr ⟨hM, h⟩).2

/-- Canonical linear isometric equivalence between `WeightedSeq Φ` and `ℓ^∞(ℤ^d, ℂ)`. -/
noncomputable def WeightedSeq.toLpEquiv {d : ℕ} (Φ : (Fin d → ℤ) → ℝ)
    [hΦ : IsPositiveWeight Φ] : WeightedSeq Φ ≃ₗᵢ[ℂ] ℓ^∞(Fin d → ℤ, ℂ) where
  toFun ψ := ⟨(fun x ↦ Complex.ofReal (Φ x) * ψ x : PreLp fun _ ↦ ℂ), by
    change Memℓp (fun x ↦ Complex.ofReal (Φ x) * ψ x) ∞
    rw [memℓp_infty_iff]
    obtain ⟨M, hM⟩ := (mem_weightedSpace_iff Φ ⇑ψ).mp ψ.2
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΦ.nonneg x), mul_comm]
    exact hM ⟨x, rfl⟩⟩
  invFun f := ⟨fun x ↦ (Φ x : ℂ)⁻¹ * f x, by
    rw [mem_weightedSpace_iff]
    obtain ⟨M, hM⟩ := (lp.memℓp f).bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hnorm : ‖(Φ x : ℂ)⁻¹ * f x‖ * Φ x = ‖f x‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hΦ.nonneg x),
        mul_assoc, mul_comm ‖f x‖ (Φ x), ← mul_assoc, inv_mul_cancel₀ (hΦ.pos x).ne', one_mul]
    rw [hnorm]
    exact hM ⟨x, rfl⟩⟩
  left_inv ψ := WeightedSeq.ext fun x ↦ by
    change (Φ x : ℂ)⁻¹ * ((Φ x : ℂ) * ψ x) = ψ x
    have hne : (Φ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΦ.pos x).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  right_inv f := lp.ext <| funext fun x ↦ by
    change (Φ x : ℂ) * ((Φ x : ℂ)⁻¹ * f x) = f x
    have hne : (Φ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΦ.pos x).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  map_add' ψ₁ ψ₂ := lp.ext <| funext fun x ↦ by
    change (Φ x : ℂ) * (ψ₁ x + ψ₂ x) = (Φ x : ℂ) * ψ₁ x + (Φ x : ℂ) * ψ₂ x
    exact mul_add _ _ _
  map_smul' c ψ := lp.ext <| funext fun x ↦ by
    change (Φ x : ℂ) * (c * ψ x) = c * ((Φ x : ℂ) * ψ x); ring
  norm_map' ψ := by
    rw [lp.norm_eq_ciSup, WeightedSeq.norm_def, weightedNorm_def]
    refine iSup_congr fun x ↦ ?_
    change ‖(Φ x : ℂ) * ψ x‖ = ‖ψ x‖ * Φ x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΦ.nonneg x), mul_comm]

@[simp]
theorem WeightedSeq.toLpEquiv_apply {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) [IsPositiveWeight Φ]
    (ψ : WeightedSeq Φ) (x : Fin d → ℤ) :
    WeightedSeq.toLpEquiv Φ ψ x = (Φ x : ℂ) * ψ x := by rfl

@[simp]
theorem WeightedSeq.toLpEquiv_symm_apply {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) [IsPositiveWeight Φ]
    (f : ℓ^∞(Fin d → ℤ, ℂ)) (x : Fin d → ℤ) :
    (WeightedSeq.toLpEquiv Φ).symm f x = (Φ x : ℂ)⁻¹ * f x := by rfl

instance WeightedSeq.instCompleteSpace {d : ℕ} (Φ : (Fin d → ℤ) → ℝ)
    [IsPositiveWeight Φ] : CompleteSpace (WeightedSeq Φ) :=
  (WeightedSeq.toLpEquiv Φ).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Restrict a time-dependent field `ψ : ℝ → ℤ^d → ℂ` on `s ⊆ ℝ` into `WeightedSeq Φ`, returning
`0` outside `s`. -/
noncomputable def WeightedSeq.ofSet {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) [IsPositiveWeight Φ]
    (s : Set ℝ) (ψ : ℝ → (Fin d → ℤ) → ℂ) (hmem : ∀ t ∈ s, ψ t ∈ weightedSpace Φ) (t : ℝ) :
    WeightedSeq Φ :=
  @dite (WeightedSeq Φ) (t ∈ s) (Classical.propDecidable _)
    (fun ht ↦ ⟨ψ t, hmem t ht⟩) (fun _ ↦ 0)

theorem WeightedSeq.ofSet_def {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) [IsPositiveWeight Φ]
    (s : Set ℝ) (ψ : ℝ → (Fin d → ℤ) → ℂ) (hmem : ∀ t ∈ s, ψ t ∈ weightedSpace Φ) (t : ℝ) :
    WeightedSeq.ofSet Φ s ψ hmem t =
      @dite (WeightedSeq Φ) (t ∈ s) (Classical.propDecidable _)
        (fun ht ↦ ⟨ψ t, hmem t ht⟩) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem WeightedSeq.ofSet_of_mem {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    {s : Set ℝ} {ψ : ℝ → (Fin d → ℤ) → ℂ} {hmem : ∀ t ∈ s, ψ t ∈ weightedSpace Φ}
    {t : ℝ} (ht : t ∈ s) :
    WeightedSeq.ofSet Φ s ψ hmem t = ⟨ψ t, hmem t ht⟩ := by
  classical
  rw [WeightedSeq.ofSet_def, dite_eq_left_of_eq_true (eq_true ht)]

@[simp, grind =]
theorem WeightedSeq.ofSet_of_notMem {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    {s : Set ℝ} {ψ : ℝ → (Fin d → ℤ) → ℂ} {hmem : ∀ t ∈ s, ψ t ∈ weightedSpace Φ}
    {t : ℝ} (ht : t ∉ s) :
    WeightedSeq.ofSet Φ s ψ hmem t = 0 := by
  classical
  rw [WeightedSeq.ofSet_def, dite_eq_right_of_eq_false (eq_false ht)]

theorem WeightedSeq.ofSet_apply_of_mem {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} [IsPositiveWeight Φ]
    {s : Set ℝ} {ψ : ℝ → (Fin d → ℤ) → ℂ} {hmem : ∀ t ∈ s, ψ t ∈ weightedSpace Φ}
    {t : ℝ} (ht : t ∈ s) (x : Fin d → ℤ) :
    WeightedSeq.ofSet Φ s ψ hmem t x = ψ t x := by
  simp [ht]

/-! ### Finite-box trajectories, uniform bounds, and equicontinuity -/

/-- Periodic finite-box trajectory `Embed_L (ψ_t^L)` starting from the `L`-truncation
`Trunc_L(ψ₀)` of an infinite-lattice field `ψ₀ : ℤ^d → ℂ`. -/
noncomputable def finiteTruncTrajectory {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) : (Fin d → ℤ) → ℂ :=
  embedPeriodic d L (finiteFlow α lam L (truncPeriodic d L ψ₀) t)

theorem finiteTruncTrajectory_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) :
    finiteTruncTrajectory α lam ψ₀ L t =
      embedPeriodic d L (finiteFlow α lam L (truncPeriodic d L ψ₀) t) := by rfl

@[simp]
theorem finiteTruncTrajectory_apply {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) (x : Fin d → ℤ) :
    finiteTruncTrajectory α lam ψ₀ L t x =
      finiteFlow α lam L (truncPeriodic d L ψ₀) t (torusProj L x) := by
  rw [finiteTruncTrajectory_def, embedPeriodic_apply]

/-- Uniform-in-`L` exponential norm bound on `[0, T]` for `finiteTruncTrajectory` in `U_q`. -/
noncomputable def expTrajectoryBound (d ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) (q : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (T : ℝ) : ℝ :=
  expPropConst d ℓ q *
    Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * T) * expNorm d q ψ₀

theorem expTrajectoryBound_def (d ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) (q : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (T : ℝ) :
    expTrajectoryBound d ℓ α q ψ₀ T =
      expPropConst d ℓ q *
        Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * T) * expNorm d q ψ₀ := by rfl

private lemma expNorm_nonneg_of_mem {d : ℕ} {q : ℝ} {ψ : (Fin d → ℤ) → ℂ} (hψ : ψ ∈ expSpace d q) :
    0 ≤ expNorm d q ψ := by
  rw [expNorm_def]
  exact weightedNorm_nonneg (fun u ↦ (expWeight_pos d q u).le)
    (mem_expSpace_iff_mem_weightedSpace.mp hψ)

theorem expTrajectoryBound_nonneg {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {q : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) (T : ℝ) :
    0 ≤ expTrajectoryBound d ℓ α q ψ₀ T := by
  rw [expTrajectoryBound_def]
  exact mul_nonneg (mul_nonneg (expPropConst_nonneg d ℓ q) (Real.exp_pos _).le)
    (expNorm_nonneg_of_mem hψ₀)

private lemma expNorm_finiteTruncTrajectory_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) {T : ℝ}
    (L : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    finiteTruncTrajectory α lam ψ₀ L t ∈ expSpace d q ∧
      expNorm d q (finiteTruncTrajectory α lam ψ₀ L t) ≤ expTrajectoryBound d ℓ α q ψ₀ T := by
  have hsol := isFiniteSolution_finiteFlow hα_even lam L (truncPeriodic d L ψ₀)
  have hle := expNorm_embedPeriodic_le hα_even hα_range hℓ hsol hq hψ₀ ht.1
  rw [← finiteTruncTrajectory_def] at hle
  refine ⟨hle.1, hle.2.trans ?_⟩
  have hrate_nn : 0 ≤ localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) :=
    localGrowthRate_nonneg (add_nonneg hq.1.le (by positivity))
  have hexp_le : Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * t) ≤
      Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hrate_nn)
  rw [expTrajectoryBound_def]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (expPropConst_nonneg d ℓ q)) (expNorm_nonneg_of_mem hψ₀)

/-- Uniform-in-`L` pointwise bound on `[0, T]` at every site `x ∈ ℤ^d` for finite-box DNLS
trajectories starting from `U_q` initial data. -/
theorem norm_finiteTruncTrajectory_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) {T : ℝ}
    (L : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Fin d → ℤ) :
    ‖finiteTruncTrajectory α lam ψ₀ L t x‖ ≤
      expTrajectoryBound d ℓ α q ψ₀ T * Real.exp (q * (latticeInfNorm x : ℝ)) := by
  have htraj := expNorm_finiteTruncTrajectory_le hα_even hα_range hℓ lam hq hψ₀ L ht
  have hpt : ‖finiteTruncTrajectory α lam ψ₀ L t x‖ * expWeight d q x ≤
      expTrajectoryBound d ℓ α q ψ₀ T := by
    refine (mul_weight_le_weightedNorm (mem_expSpace_iff_mem_weightedSpace.mp htraj.1) x).trans ?_
    rw [← expNorm_def]; exact htraj.2
  rw [expWeight_apply] at hpt
  calc ‖finiteTruncTrajectory α lam ψ₀ L t x‖
      = (‖finiteTruncTrajectory α lam ψ₀ L t x‖ * Real.exp (-q * (latticeInfNorm x : ℝ))) *
          Real.exp (q * (latticeInfNorm x : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ expTrajectoryBound d ℓ α q ψ₀ T * Real.exp (q * (latticeInfNorm x : ℝ)) :=
        mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le

private lemma norm_finiteTruncTrajectory_ball_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) {T : ℝ}
    (L : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) {x y : Fin d → ℤ} (hy : y ∈ latticeBall d x ℓ) :
    ‖finiteTruncTrajectory α lam ψ₀ L t y‖ ≤
      expTrajectoryBound d ℓ α q ψ₀ T * Real.exp (q * ((latticeInfNorm x + ℓ : ℕ) : ℝ)) := by
  refine (norm_finiteTruncTrajectory_le hα_even hα_range hℓ lam hq hψ₀ L ht y).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (expTrajectoryBound_nonneg hψ₀ T))
  rw [mem_latticeBall_iff, latticeInfNorm_sub_comm] at hy
  have hy_norm : latticeInfNorm y ≤ latticeInfNorm x + ℓ := by
    have htri := latticeInfNorm_add_le x (y - x)
    rw [show x + (y - x) = y by abel] at htri
    exact htri.trans (Nat.add_le_add_left hy _)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy_norm) hq.1.le

private lemma norm_dnlsRHS_finiteTruncTrajectory_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) {T : ℝ} (x : Fin d → ℤ) :
    let B : ℝ := expTrajectoryBound d ℓ α q ψ₀ T *
      Real.exp (q * ((latticeInfNorm x + ℓ : ℕ) : ℝ))
    ∀ (L : ℕ) {t : ℝ}, t ∈ Icc 0 T →
      ‖-I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L t) x‖ ≤
        ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * B + |lam| * B ^ 3 := by
  intro B L t ht
  have hB_nn : 0 ≤ B := mul_nonneg (expTrajectoryBound_nonneg hψ₀ T) (Real.exp_pos _).le
  have hBx : ‖finiteTruncTrajectory α lam ψ₀ L t x‖ ≤ B :=
    norm_finiteTruncTrajectory_ball_le hα_even hα_range hℓ lam hq hψ₀ L ht
      (self_mem_latticeBall x ℓ)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, dnlsRHS_eq_sum hα_range]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * finiteTruncTrajectory α lam ψ₀ L t y‖
        ≤ ∑ y ∈ latticeBall d x ℓ,
            ‖(α (x - y) : ℂ) * finiteTruncTrajectory α lam ψ₀ L t y‖ := norm_sum_le _ _
      _ ≤ ∑ _y ∈ latticeBall d x ℓ, hoppingSupNorm ℓ α * B := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (abs_apply_le_hoppingSupNorm hα_range (x - y))
            (norm_finiteTruncTrajectory_ball_le hα_even hα_range hℓ lam hq hψ₀ L ht hy)
            (norm_nonneg _) (hoppingSupNorm_nonneg ℓ α)
      _ = ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * B := by simp [card_latticeBall, mul_assoc]
  · calc ‖(lam : ℂ) * (‖finiteTruncTrajectory α lam ψ₀ L t x‖ ^ 2 : ℝ) *
            finiteTruncTrajectory α lam ψ₀ L t x‖
        = |lam| * ‖finiteTruncTrajectory α lam ψ₀ L t x‖ ^ 3 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg _)]; ring
      _ ≤ |lam| * B ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBx 3) (abs_nonneg _)

private lemma finiteTruncTrajectory_continuousOn {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (lam : ℝ) (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (x : Fin d → ℤ) :
    ContinuousOn (fun t ↦ finiteTruncTrajectory α lam ψ₀ L t x) (Ici 0) := by
  have hsol := isFiniteSolution_finiteFlow hα_even lam L (truncPeriodic d L ψ₀)
  rcases (isFiniteSolution_iff α lam L (truncPeriodic d L ψ₀) _).mp hsol with ⟨_, hc1, _⟩
  have hpi : ContinuousOn (fun t ↦ finiteFlow α lam L (truncPeriodic d L ψ₀) t (torusProj L x))
      (Ici 0) := by
    convert continuousOn_pi.mp hc1.continuousOn (torusProj L x)
  simpa only [finiteTruncTrajectory_apply] using hpi

private lemma continuousOn_dnlsRHS_traj {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (lam : ℝ) {φ : ℝ → (Fin d → ℤ) → ℂ} {J : Set ℝ}
    (hcont : ∀ y : Fin d → ℤ, ContinuousOn (fun s ↦ φ s y) J) (x : Fin d → ℤ) :
    ContinuousOn (fun s ↦ -I * dnlsRHS α lam (φ s) x) J := by
  have heq : (fun s ↦ -I * dnlsRHS α lam (φ s) x) = fun s ↦
      -I * ((∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * φ s y) +
        (lam : ℂ) * (‖φ s x‖ ^ 2 : ℝ) * φ s x) := by
    ext s; rw [dnlsRHS_eq_sum hα_range]
  rw [heq]
  have hlin : ContinuousOn (fun s ↦ ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * φ s y) J :=
    continuousOn_finsetSum _ fun y _ ↦ continuousOn_const.mul (hcont y)
  have hnorm : ContinuousOn (fun s ↦ ((‖φ s x‖ ^ 2 : ℝ) : ℂ)) J :=
    Complex.continuous_ofReal.comp_continuousOn ((hcont x).norm.pow 2)
  exact continuousOn_const.mul (hlin.add ((continuousOn_const.mul hnorm).mul (hcont x)))

private lemma finiteTruncTrajectory_duhamel {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) {L : ℕ} {x : Fin d → ℤ} (hL : latticeInfNorm x + ℓ ≤ L)
    {t : ℝ} (ht : 0 ≤ t) :
    finiteTruncTrajectory α lam ψ₀ L t x =
      ψ₀ x + ∫ s in (0 : ℝ)..t, (-I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L s) x) := by
  have hsol := isFiniteSolution_finiteFlow hα_even lam L (truncPeriodic d L ψ₀)
  have h0 : truncPeriodic d L ψ₀ (torusProj L x) = ψ₀ x := by
    simpa using embedPeriodic_truncPeriodic_of_le ψ₀ ((Nat.le_add_right _ _).trans hL)
  rw [finiteTruncTrajectory_apply, hsol.duhamel_first_order t ht (torusProj L x), h0]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [finiteDnlsRHS_eq_dnlsRHS_embedPeriodic hα_range lam _ hL, finiteTruncTrajectory_def]

private lemma mem_Icc_of_mem_uIoc {s t T r : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hr : r ∈ Ι s t) : r ∈ Icc 0 T := by
  have hr' := Set.uIoc_subset_uIcc hr
  rcases le_total s t with hst | hts
  · rw [Set.uIcc_of_le hst] at hr'; exact ⟨hs.1.trans hr'.1, hr'.2.trans ht.2⟩
  · rw [Set.uIcc_of_ge hts] at hr'; exact ⟨ht.1.trans hr'.1, hr'.2.trans hs.2⟩

/-- Uniform-in-`L` Lipschitz estimate in time on `[0, T]` for `finiteTruncTrajectory` at site `x`
when `L ≥ |x|_∞ + ℓ`. -/
theorem norm_finiteTruncTrajectory_sub_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) {T : ℝ} (x : Fin d → ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℕ), latticeInfNorm x + ℓ ≤ L →
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖finiteTruncTrajectory α lam ψ₀ L t x - finiteTruncTrajectory α lam ψ₀ L s x‖ ≤
          M * |t - s| := by
  let B : ℝ := expTrajectoryBound d ℓ α q ψ₀ T *
    Real.exp (q * ((latticeInfNorm x + ℓ : ℕ) : ℝ))
  let M : ℝ := ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * B + |lam| * B ^ 3
  have hB_nn : 0 ≤ B := mul_nonneg (expTrajectoryBound_nonneg hψ₀ T) (Real.exp_pos _).le
  have hM_nn : 0 ≤ M := add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (hoppingSupNorm_nonneg ℓ α)) hB_nn)
    (mul_nonneg (abs_nonneg _) (pow_nonneg hB_nn 3))
  refine ⟨M, hM_nn, fun L hL s hs t ht ↦ ?_⟩
  let g : ℝ → ℂ := fun r ↦ -I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L r) x
  have hcont_g : ContinuousOn g (Ici 0) :=
    continuousOn_dnlsRHS_traj hα_range lam
      (fun y ↦ finiteTruncTrajectory_continuousOn hα_even lam ψ₀ L y) x
  have hdiff : finiteTruncTrajectory α lam ψ₀ L t x - finiteTruncTrajectory α lam ψ₀ L s x =
      ∫ r in s..t, g r := by
    rw [finiteTruncTrajectory_duhamel hα_even hα_range lam ψ₀ hL ht.1,
      finiteTruncTrajectory_duhamel hα_even hα_range lam ψ₀ hL hs.1, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      ((hcont_g.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)
      ((hcont_g.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
  rw [hdiff]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
    norm_dnlsRHS_finiteTruncTrajectory_le hα_even hα_range hℓ lam hq hψ₀ x L
      (mem_Icc_of_mem_uIoc hs ht hr)

/-! ### Arzelà–Ascoli, Cantor diagonalization, and Lemma 4.1 -/

private lemma continuousOn_Ici_of_Icc {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (h : ∀ T : ℕ, ContinuousOn f (Icc 0 (T : ℝ))) : ContinuousOn f (Ici 0) := by
  intro t ht
  obtain ⟨T : ℕ, hT⟩ := exists_nat_gt t
  have hnhds : Icc 0 (T : ℝ) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (T : ℝ), isOpen_Iio, hT, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
  exact (h T t ⟨ht, hT.le⟩).mono_of_mem_nhdsWithin hnhds

private lemma arzela_ascoli_subseq_Icc {T : ℝ} (hT : 0 ≤ T) {N₀ : ℕ}
    (g : ℕ → ℝ → ℂ) (B M : ℝ)
    (hcont : ∀ n ≥ N₀, ContinuousOn (g n) (Icc 0 T))
    (hbdd : ∀ n ≥ N₀, ∀ t ∈ Icc 0 T, ‖g n t‖ ≤ B)
    (hlip : ∀ n ≥ N₀, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖g n t - g n s‖ ≤ M * |t - s|) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℂ),
      StrictMono φ ∧ (∀ k, N₀ ≤ φ k) ∧ ContinuousOn f (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ g (φ k) t) f atTop (Icc 0 T) := by
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → (Icc (0 : ℝ) T →ᵇ ℂ) := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc (0 : ℝ) T ↦ g (k + N₀) t.1,
        (hcont (k + N₀) (Nat.le_add_left N₀ k)).domRestrict⟩
  let A : Set (Icc (0 : ℝ) T →ᵇ ℂ) := range F
  have hin : ∀ (f : Icc (0 : ℝ) T →ᵇ ℂ) (t : Icc (0 : ℝ) T),
      f ∈ A → f t ∈ Metric.closedBall (0 : ℂ) B := by
    rintro _ t ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbdd (k + N₀) (Nat.le_add_left N₀ k) t.1 t.2
  have hequi : Equicontinuous ((↑) : A → Icc (0 : ℝ) T → ℂ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ M * r) ?_ _ ?_
    · have hc : Continuous (fun r : ℝ ↦ M * r) := continuous_const.mul continuous_id
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    · rintro t₁ t₂ ⟨_, k, rfl⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      change dist (g (k + N₀) t₁.1) (g (k + N₀) t₂.1) ≤ M * |t₁.1 - t₂.1|
      rw [Complex.dist_eq]
      exact hlip (k + N₀) (Nat.le_add_left N₀ k) t₂.1 t₂.2 t₁.1 t₁.2
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 B) A hin hequi
  obtain ⟨fLim, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  have hunif : TendstoUniformly (fun k (t : Icc (0 : ℝ) T) ↦ F (ψ k) t) fLim atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hψ_lim
  let f : ℝ → ℂ := fun t ↦ fLim (Set.projIcc 0 T hT t)
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (fLim.continuous.comp (continuous_projIcc (h := hT))).continuousOn
  refine ⟨fun k ↦ ψ k + N₀, f, fun _ _ hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀,
    fun k ↦ Nat.le_add_left N₀ (ψ k), hf_cont, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with k hk t ht
  have hpt := hk ⟨t, ht⟩
  have hproj : Set.projIcc 0 T hT t = ⟨t, ht⟩ := Set.projIcc_of_mem hT ht
  dsimp [f]; rw [hproj]
  dsimp only [F] at hpt; exact hpt

private lemma cantor_diagonal_uniform_Icc {d : ℕ}
    (F : ℕ → (Fin d → ℤ) → ℝ → ℂ)
    (hextract : ∀ (T : ℕ) (x : Fin d → ℤ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ (φ : ℕ → ℕ) (f : ℝ → ℂ),
        StrictMono φ ∧ ContinuousOn f (Icc 0 (T : ℝ)) ∧
          TendstoUniformlyOn (fun k t ↦ F (τ (φ k)) x t) f atTop (Icc 0 (T : ℝ))) :
    ∃ (σ : ℕ → ℕ) (ψ : ℝ → (Fin d → ℤ) → ℂ),
      StrictMono σ ∧ (∀ x : Fin d → ℤ, ContinuousOn (fun t ↦ ψ t x) (Ici 0)) ∧
        (∀ (T : ℕ) (x : Fin d → ℤ),
          TendstoUniformlyOn (fun n t ↦ F (σ n) x t) (fun t ↦ ψ t x) atTop (Icc 0 (T : ℝ))) := by
  obtain ⟨instDen⟩ := nonempty_denumerable (ℕ × (Fin d → ℤ))
  let idx : ℕ ≃ ℕ × (Fin d → ℤ) := (@Denumerable.eqv _ instDen).symm
  let Step (k : ℕ) : Type :=
    { p : (ℕ → ℕ) × (ℝ → ℂ) //
      StrictMono p.1 ∧ ContinuousOn p.2 (Icc 0 ((idx k).1 : ℝ)) ∧
        TendstoUniformlyOn (fun n t ↦ F (p.1 n) (idx k).2 t) p.2 atTop
          (Icc 0 ((idx k).1 : ℝ)) }
  let step0 : Step 0 :=
    let h := hextract (idx 0).1 (idx 0).2 id strictMono_id
    ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩
  let advance (k : ℕ) (s : Step k) :
      { q : Step (k + 1) × (ℕ → ℕ) // StrictMono q.2 ∧ q.1.1.1 = s.1.1 ∘ q.2 } :=
    let h := hextract (idx (k + 1)).1 (idx (k + 1)).2 s.1.1 s.2.1
    let φ := h.choose
    let hf := h.choose_spec.choose_spec
    ⟨(⟨(s.1.1 ∘ φ, h.choose_spec.choose), s.2.1.comp hf.1, hf.2.1, hf.2.2⟩, φ), hf.1, rfl⟩
  let chain : (k : ℕ) → Step k := Nat.rec step0 (fun k s ↦ (advance k s).1.1)
  let link (k : ℕ) : ℕ → ℕ := (advance k (chain k)).1.2
  have hlink_mono : ∀ k, StrictMono (link k) := fun k ↦ (advance k (chain k)).2.1
  have hlink_comp : ∀ k, (chain (k + 1)).1.1 = (chain k).1.1 ∘ link k :=
    fun k ↦ (advance k (chain k)).2.2
  let σ : ℕ → ℕ := fun n ↦ (chain n).1.1 n
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hlt : (chain n).1.1 n < (chain n).1.1 (link n (n + 1)) :=
      (chain n).2.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) ((hlink_mono n).id_le (n + 1)))
    simpa [σ, hlink_comp n] using hlt
  have hsubseq : ∀ k m i : ℕ, ∃ j ≥ i, (chain (k + m)).1.1 i = (chain k).1.1 j := by
    intro k m
    induction m with
    | zero => exact fun i ↦ ⟨i, le_rfl, rfl⟩
    | succ m ih =>
      intro i
      obtain ⟨j, hj, hjeq⟩ := ih (link (k + m) i)
      refine ⟨j, ((hlink_mono (k + m)).id_le i).trans hj, ?_⟩
      rw [← Nat.add_assoc, hlink_comp (k + m)]
      exact hjeq
  have hunif_idx : ∀ k : ℕ, TendstoUniformlyOn (fun n t ↦ F (σ n) (idx k).2 t) (chain k).1.2
      atTop (Icc 0 ((idx k).1 : ℝ)) := by
    intro k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (chain k).2.2.2 ε hε)
    refine eventually_atTop.mpr ⟨max k J, fun n hn t ht ↦ ?_⟩
    obtain ⟨j, hj, hjeq⟩ := hsubseq k (n - k) n
    have hσ_eq : σ n = (chain k).1.1 j := by
      dsimp [σ]; rwa [Nat.add_sub_of_le ((le_max_left k J).trans hn)] at hjeq
    rw [hσ_eq]
    exact hJ j (((le_max_right k J).trans hn).trans hj) t ht
  let ψ : ℝ → (Fin d → ℤ) → ℂ :=
    fun t x ↦ (chain (idx.symm (Nat.ceil (max t 0), x))).1.2 t
  have hEqOn : ∀ (T : ℕ) (x : Fin d → ℤ),
      EqOn (fun t ↦ ψ t x) (chain (idx.symm (T, x))).1.2 (Icc 0 (T : ℝ)) := by
    intro T x t ht
    let k := idx.symm (T, x)
    let k₀ := idx.symm (Nat.ceil (max t 0), x)
    have hlim_k : Tendsto (fun n ↦ F (σ n) x t) atTop (𝓝 ((chain k).1.2 t)) := by
      have hu := (hunif_idx k).tendsto_at (by simpa [k] using ht); simpa [k] using hu
    have hlim_k₀ : Tendsto (fun n ↦ F (σ n) x t) atTop (𝓝 (ψ t x)) := by
      have hceil : t ≤ (Nat.ceil (max t 0) : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
      have hu := (hunif_idx k₀).tendsto_at (by simpa [k₀] using And.intro ht.1 hceil)
      simpa [ψ, k₀] using hu
    exact tendsto_nhds_unique hlim_k₀ hlim_k
  have hunif_all : ∀ (T : ℕ) (x : Fin d → ℤ),
      TendstoUniformlyOn (fun n t ↦ F (σ n) x t) (fun t ↦ ψ t x) atTop (Icc 0 (T : ℝ)) := by
    intro T x
    let k := idx.symm (T, x)
    have hu : TendstoUniformlyOn (fun n t ↦ F (σ n) x t) (chain k).1.2 atTop (Icc 0 (T : ℝ)) := by
      simpa [k, idx.apply_symm_apply (T, x)] using hunif_idx k
    exact hu.congr_right (hEqOn T x).symm
  have hcont_all : ∀ x : Fin d → ℤ, ContinuousOn (fun t ↦ ψ t x) (Ici 0) :=
    fun x ↦ continuousOn_Ici_of_Icc fun T ↦ by
      have hc : ContinuousOn (chain (idx.symm (T, x))).1.2 (Icc 0 (T : ℝ)) := by
        simpa [idx.apply_symm_apply (T, x)] using (chain (idx.symm (T, x))).2.2.1
      exact hc.congr (hEqOn T x)
  exact ⟨σ, ψ, hσ_mono, hcont_all, hunif_all⟩

/-- Construction of an infinite-lattice DNLS solution as a subsequential uniform-on-compacts
limit of truncated periodic finite-box trajectories, preserving all admissible `U_r` and `X_p`
bounds. -/
theorem exists_subseq_tendsto_isSolution {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) :
    ∃ (ψ : ℝ → (Fin d → ℤ) → ℂ) (σ : ℕ → ℕ),
      StrictMono σ ∧
        (∀ (T : ℕ) (x : Fin d → ℤ),
          TendstoUniformlyOn (fun n t ↦ finiteTruncTrajectory α lam ψ₀ (σ n) t x)
            (fun t ↦ ψ t x) atTop (Icc 0 (T : ℝ))) ∧
        IsSolution α lam ψ₀ ψ ∧
        (∀ r ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))), ψ₀ ∈ expSpace d r →
          ∀ t ≥ 0, ψ t ∈ expSpace d r ∧
            expNorm d r (ψ t) ≤
              expPropConst d ℓ r *
                Real.exp (localGrowthRate d ℓ α (r + 1 / (4 * (ℓ : ℝ))) * t) *
                expNorm d r ψ₀) ∧
        (∀ p : ℝ, ψ₀ ∈ powerLawSpace d p →
          ∀ t ≥ 0, ψ t ∈ powerLawSpace d p ∧
            powerLawNorm d p (ψ t) ≤
              powerLawPropConst d ℓ p *
                Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) *
                powerLawNorm d p ψ₀) := by
  have hextract : ∀ (T : ℕ) (x : Fin d → ℤ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ (φ : ℕ → ℕ) (f : ℝ → ℂ),
        StrictMono φ ∧ ContinuousOn f (Icc 0 (T : ℝ)) ∧
          TendstoUniformlyOn (fun k t ↦ finiteTruncTrajectory α lam ψ₀ (τ (φ k)) t x)
            f atTop (Icc 0 (T : ℝ)) := by
    intro T x τ hτ
    obtain ⟨M, _, hM⟩ :=
      norm_finiteTruncTrajectory_sub_le hα_even hα_range hℓ lam hq hψ₀ (T := (T : ℝ)) x
    let B : ℝ := expTrajectoryBound d ℓ α q ψ₀ (T : ℝ) *
      Real.exp (q * (latticeInfNorm x : ℝ))
    obtain ⟨φ, f, hφ_mono, _, hf_cont, hunif⟩ := arzela_ascoli_subseq_Icc (Nat.cast_nonneg T)
      (fun n t ↦ finiteTruncTrajectory α lam ψ₀ (τ n) t x) B M
      (fun n _ ↦ (finiteTruncTrajectory_continuousOn hα_even lam ψ₀ (τ n) x).mono
        Icc_subset_Ici_self)
      (fun n _ t ht ↦ norm_finiteTruncTrajectory_le hα_even hα_range hℓ lam hq hψ₀ (τ n) ht x)
      (fun n hn s hs t ht ↦ hM (τ n) (hn.trans (hτ.id_le n)) s hs t ht)
    exact ⟨φ, f, hφ_mono, hf_cont, hunif⟩
  obtain ⟨σ, ψ, hσ_mono, hψ_cont, hψ_unif⟩ :=
    cantor_diagonal_uniform_Icc (fun L x t ↦ finiteTruncTrajectory α lam ψ₀ L t x) hextract
  have hpt : ∀ (t : ℝ) (ht : 0 ≤ t) (x : Fin d → ℤ),
      Tendsto (fun n ↦ finiteTruncTrajectory α lam ψ₀ (σ n) t x) atTop (𝓝 (ψ t x)) := by
    intro t ht x
    obtain ⟨T : ℕ, hT⟩ := exists_nat_ge t
    exact (hψ_unif T x).tendsto_at ⟨ht, hT⟩
  have hduhamel : ∀ t ∈ Ici (0 : ℝ), ∀ x : Fin d → ℤ,
      ψ t x = ψ₀ x + ∫ s in (0 : ℝ)..t, (-I * dnlsRHS α lam (ψ s) x) := by
    intro t ht x
    obtain ⟨T : ℕ, hT⟩ := exists_nat_ge t
    let B : ℝ := expTrajectoryBound d ℓ α q ψ₀ (T : ℝ) *
      Real.exp (q * ((latticeInfNorm x + ℓ : ℕ) : ℝ))
    let M : ℝ := ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * B + |lam| * B ^ 3
    let F : ℕ → ℝ → ℂ := fun n s ↦ -I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ (σ n) s) x
    let f : ℝ → ℂ := fun s ↦ -I * dnlsRHS α lam (ψ s) x
    have hF_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) (volume.restrict (Ι 0 t)) := by
      refine Eventually.of_forall fun n ↦ ?_
      have hcont_F : ContinuousOn (F n) (Icc 0 t) :=
        (continuousOn_dnlsRHS_traj hα_range lam
          (fun y ↦ finiteTruncTrajectory_continuousOn hα_even lam ψ₀ (σ n) y) x).mono
          Icc_subset_Ici_self
      rw [Set.uIoc_of_le ht]
      exact (hcont_F.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_bound : ∀ᶠ n in atTop, ∀ᵐ s ∂volume, s ∈ Ι 0 t → ‖F n s‖ ≤ M := by
      refine Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht] at hs
      exact norm_dnlsRHS_finiteTruncTrajectory_le hα_even hα_range hℓ lam hq hψ₀ x (σ n)
        ⟨hs.1.le, hs.2.trans hT⟩
    have hF_lim : ∀ᵐ s ∂volume, s ∈ Ι 0 t → Tendsto (fun n ↦ F n s) atTop (𝓝 (f s)) := by
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht] at hs
      have hs0 : 0 ≤ s := hs.1.le
      simp_rw [F, f, dnlsRHS_eq_sum hα_range]
      refine tendsto_const_nhds.mul (Tendsto.add ?_ ?_)
      · exact tendsto_finsetSum _ fun y _ ↦ tendsto_const_nhds.mul (hpt s hs0 y)
      · have hnorm_sq : Tendsto
            (fun n ↦ ((‖finiteTruncTrajectory α lam ψ₀ (σ n) s x‖ ^ 2 : ℝ) : ℂ))
            atTop (𝓝 ((‖ψ s x‖ ^ 2 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp (((hpt s hs0 x).norm).pow 2)
        exact (tendsto_const_nhds.mul hnorm_sq).mul (hpt s hs0 x)
    have hint_lim : Tendsto (fun n ↦ ψ₀ x + ∫ s in (0 : ℝ)..t, F n s) atTop
        (𝓝 (ψ₀ x + ∫ s in (0 : ℝ)..t, f s)) :=
      tendsto_const_nhds.add <|
        intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
          hF_meas hF_bound intervalIntegrable_const hF_lim
    have hev_eq : ∀ᶠ n in atTop,
        finiteTruncTrajectory α lam ψ₀ (σ n) t x = ψ₀ x + ∫ s in (0 : ℝ)..t, F n s :=
      eventually_atTop.mpr ⟨latticeInfNorm x + ℓ, fun n hn ↦
        finiteTruncTrajectory_duhamel hα_even hα_range lam ψ₀ (hn.trans (hσ_mono.id_le n)) ht⟩
    exact tendsto_nhds_unique ((hpt t ht x).congr' hev_eq) hint_lim
  have hsol : IsSolution α lam ψ₀ ψ :=
    isSolution_of_duhamel_first_order hα_range hψ_cont hduhamel
  have hexp_est : ∀ r ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))), ψ₀ ∈ expSpace d r →
      ∀ t ≥ 0, ψ t ∈ expSpace d r ∧
        expNorm d r (ψ t) ≤
          expPropConst d ℓ r *
            Real.exp (localGrowthRate d ℓ α (r + 1 / (4 * (ℓ : ℝ))) * t) *
            expNorm d r ψ₀ := by
    intro r hr hψ₀r t ht
    let B_r : ℝ := expPropConst d ℓ r *
      Real.exp (localGrowthRate d ℓ α (r + 1 / (4 * (ℓ : ℝ))) * t) * expNorm d r ψ₀
    have hB_nn : 0 ≤ B_r :=
      mul_nonneg (mul_nonneg (expPropConst_nonneg d ℓ r) (Real.exp_pos _).le)
        (expNorm_nonneg_of_mem hψ₀r)
    rw [mem_expSpace_iff_mem_weightedSpace, expNorm_def,
      mem_weightedSpace_and_weightedNorm_le_iff (fun u ↦ (expWeight_pos d r u).le)]
    refine ⟨hB_nn, fun x ↦ ?_⟩
    have hlim : Tendsto (fun n ↦ ‖finiteTruncTrajectory α lam ψ₀ (σ n) t x‖ * expWeight d r x)
        atTop (𝓝 (‖ψ t x‖ * expWeight d r x)) := ((hpt t ht x).norm).mul tendsto_const_nhds
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hfin := expNorm_embedPeriodic_le hα_even hα_range hℓ
      (isFiniteSolution_finiteFlow hα_even lam (σ n) (truncPeriodic d (σ n) ψ₀)) hr hψ₀r ht
    have hfin_w : finiteTruncTrajectory α lam ψ₀ (σ n) t ∈ weightedSpace (expWeight d r) :=
      mem_expSpace_iff_mem_weightedSpace.mp (by rw [finiteTruncTrajectory_def]; exact hfin.1)
    refine (mul_weight_le_weightedNorm hfin_w x).trans ?_
    rw [finiteTruncTrajectory_def, ← expNorm_def]; exact hfin.2
  have hpow_est : ∀ p : ℝ, ψ₀ ∈ powerLawSpace d p →
      ∀ t ≥ 0, ψ t ∈ powerLawSpace d p ∧
        powerLawNorm d p (ψ t) ≤
          powerLawPropConst d ℓ p *
            Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) *
            powerLawNorm d p ψ₀ := by
    intro p hψ₀p t ht
    let B_p : ℝ := powerLawPropConst d ℓ p *
      Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) * powerLawNorm d p ψ₀
    have hnorm_nn : 0 ≤ powerLawNorm d p ψ₀ := by
      rw [powerLawNorm_def]
      exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d p u).le)
        (mem_powerLawSpace_iff_mem_weightedSpace.mp hψ₀p)
    have hB_nn : 0 ≤ B_p :=
      mul_nonneg (mul_nonneg (powerLawPropConst_nonneg d ℓ p) (Real.exp_pos _).le) hnorm_nn
    rw [mem_powerLawSpace_iff_mem_weightedSpace, powerLawNorm_def,
      mem_weightedSpace_and_weightedNorm_le_iff (fun u ↦ (powerLawWeight_pos d p u).le)]
    refine ⟨hB_nn, fun x ↦ ?_⟩
    have hlim : Tendsto
        (fun n ↦ ‖finiteTruncTrajectory α lam ψ₀ (σ n) t x‖ * powerLawWeight d p x)
        atTop (𝓝 (‖ψ t x‖ * powerLawWeight d p x)) := ((hpt t ht x).norm).mul tendsto_const_nhds
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨latticeInfNorm x, fun n hn ↦ ?_⟩)
    have htorus := powerLaw_torus_bound hα_even hα_range hℓ
      (isFiniteSolution_finiteFlow hα_even lam (σ n) (truncPeriodic d (σ n) ψ₀)) hψ₀p ht
      (torusProj (σ n) x)
    rwa [torusEmbed_torusProj_of_le (hn.trans (hσ_mono.id_le n)), ← finiteTruncTrajectory_apply]
      at htorus
  exact ⟨ψ, σ, hσ_mono, hψ_unif, hsol, hexp_est, hpow_est⟩

/-- Global existence of an infinite-lattice DNLS solution for `U_q` initial data
(`q ∈ (0, 1 / (4ℓ))`), together with inherited `U_q` and `X_p` weighted supremum estimates. -/
theorem existence_of_solutions {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) :
    ∃ ψ : ℝ → (Fin d → ℤ) → ℂ,
      IsSolution α lam ψ₀ ψ ∧
        (∀ t ≥ 0, ψ t ∈ expSpace d q ∧
          expNorm d q (ψ t) ≤
            expPropConst d ℓ q *
              Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * t) *
              expNorm d q ψ₀) ∧
        (∀ p : ℝ, ψ₀ ∈ powerLawSpace d p →
          ∀ t ≥ 0, ψ t ∈ powerLawSpace d p ∧
            powerLawNorm d p (ψ t) ≤
              powerLawPropConst d ℓ p *
                Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) *
                powerLawNorm d p ψ₀) := by
  obtain ⟨ψ, _, _, _, hsol, hexp, hpow⟩ :=
    exists_subseq_tendsto_isSolution hα_even hα_range hℓ lam hq hψ₀
  exact ⟨ψ, hsol, hexp q hq hψ₀, hpow⟩

/-- Global existence of an infinite-lattice DNLS solution for any power-law bounded initial datum
`ψ₀ ∈ X_p` (`p ∈ ℝ`), preserving `X_p` and every `U_r` (`r ∈ (0, 1 / (4ℓ))`). -/
theorem exists_isSolution_of_mem_powerLawSpace {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {p : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d p) :
    ∃ ψ : ℝ → (Fin d → ℤ) → ℂ,
      IsSolution α lam ψ₀ ψ ∧
        (∀ r ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))), ∀ t ≥ 0,
          ψ t ∈ expSpace d r ∧
            expNorm d r (ψ t) ≤
              expPropConst d ℓ r *
                Real.exp (localGrowthRate d ℓ α (r + 1 / (4 * (ℓ : ℝ))) * t) *
                expNorm d r ψ₀) ∧
        (∀ t ≥ 0, ψ t ∈ powerLawSpace d p ∧
          powerLawNorm d p (ψ t) ≤
            powerLawPropConst d ℓ p *
              Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) *
              powerLawNorm d p ψ₀) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let q₀ : ℝ := 1 / (8 * (ℓ : ℝ))
  have hq₀ : q₀ ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))) := by
    refine ⟨by positivity, ?_⟩
    dsimp [q₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  obtain ⟨ψ, _, _, _, hsol, hexp, hpow⟩ := exists_subseq_tendsto_isSolution hα_even hα_range hℓ lam
    hq₀ (powerLawSpace_subset_expSpace p hq₀.1 hψ₀)
  exact ⟨ψ, hsol, fun r hr t ht ↦ hexp r hr (powerLawSpace_subset_expSpace p hr.1 hψ₀) t ht,
    hpow p hψ₀⟩

/-! ### Continuity in weighted sequence spaces (Remark 4.2) -/

theorem mem_weightedSpace_of_cubeWeight_le_one {d : ℕ} {Φ : (Fin d → ℤ) → ℝ}
    (hΦ_pos : ∀ x, 0 < Φ x) (hΦ_le : ∀ x, Φ x ≤ 1)
    {φ : (Fin d → ℤ) → ℂ} (hφ : φ ∈ weightedSpace (fun x ↦ Φ x ^ (1 / 3 : ℝ))) :
    φ ∈ weightedSpace Φ := by
  rw [mem_weightedSpace_iff] at hφ ⊢
  obtain ⟨M, hM⟩ := hφ
  refine ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  have hpow : Φ x ≤ Φ x ^ (1 / 3 : ℝ) := by
    calc Φ x = Φ x ^ (1 : ℝ) := (Real.rpow_one (Φ x)).symm
      _ ≤ Φ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (hΦ_pos x) (hΦ_le x) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg (φ x))).trans (hM ⟨x, rfl⟩)

private lemma norm_dnlsRHS_mul_weight_le_of_cubeWeight {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (lam : ℝ) {Φ : (Fin d → ℤ) → ℝ}
    (hΦ_pos : ∀ x, 0 < Φ x) (hΦ_le : ∀ x, Φ x ≤ 1)
    {C_Φ : ℝ} (hΦ_shift : ∀ x y : Fin d → ℤ, latticeInfNorm y ≤ ℓ → Φ x ≤ C_Φ * Φ (x - y))
    {φ : (Fin d → ℤ) → ℂ} {M : ℝ}
    (hφ : φ ∈ weightedSpace (fun x ↦ Φ x ^ (1 / 3 : ℝ)))
    (hφ_le : weightedNorm (fun x ↦ Φ x ^ (1 / 3 : ℝ)) φ ≤ M) (x : Fin d → ℤ) :
    ‖-I * dnlsRHS α lam φ x‖ * Φ x ≤
      ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * max C_Φ 0 ^ (1 / 3 : ℝ) * M +
        |lam| * M ^ 3 := by
  have hC_nn : 0 ≤ max C_Φ 0 := le_max_right C_Φ 0
  have hCr_nn : 0 ≤ max C_Φ 0 ^ (1 / 3 : ℝ) := Real.rpow_nonneg hC_nn _
  have hpt : ∀ z : Fin d → ℤ, ‖φ z‖ * Φ z ^ (1 / 3 : ℝ) ≤ M :=
    fun z ↦ (mul_weight_le_weightedNorm hφ z).trans hφ_le
  have hcubic : ‖(lam : ℂ) * (‖φ x‖ ^ 2 : ℝ) * φ x‖ * Φ x ≤ |lam| * M ^ 3 := by
    have hΦ3 : (Φ x ^ (1 / 3 : ℝ)) ^ 3 = Φ x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hΦ_pos x).le]; norm_num
    calc ‖(lam : ℂ) * (‖φ x‖ ^ 2 : ℝ) * φ x‖ * Φ x
        = |lam| * (‖φ x‖ * Φ x ^ (1 / 3 : ℝ)) ^ 3 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg _)]
          conv_lhs => rw [← hΦ3]
          ring
      _ ≤ |lam| * M ^ 3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hΦ_pos x).le _))
            (hpt x) 3) (abs_nonneg _)
  have hlin : ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * φ y‖ * Φ x ≤
      ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * max C_Φ 0 ^ (1 / 3 : ℝ) * M := by
    calc ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * φ y‖ * Φ x
        ≤ (∑ y ∈ latticeBall d x ℓ, ‖(α (x - y) : ℂ) * φ y‖) * Φ x :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hΦ_pos x).le
      _ = ∑ y ∈ latticeBall d x ℓ, |α (x - y)| * (‖φ y‖ * Φ x) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      _ ≤ ∑ _y ∈ latticeBall d x ℓ, hoppingSupNorm ℓ α * (max C_Φ 0 ^ (1 / 3 : ℝ) * M) := by
          refine Finset.sum_le_sum fun y hy ↦ mul_le_mul
            (abs_apply_le_hoppingSupNorm hα_range (x - y)) ?_
            (mul_nonneg (norm_nonneg _) (hΦ_pos x).le) (hoppingSupNorm_nonneg ℓ α)
          rw [mem_latticeBall_iff] at hy
          have hshift : Φ x ≤ max C_Φ 0 * Φ y := by
            have h := hΦ_shift x (x - y) hy
            rw [show x - (x - y) = y by abel] at h
            exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C_Φ 0) (hΦ_pos y).le)
          have hpy_pos : 0 < Φ y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (hΦ_pos y) _
          have h13 : Φ x ^ (1 / 3 : ℝ) ≤ max C_Φ 0 ^ (1 / 3 : ℝ) * Φ y ^ (1 / 3 : ℝ) := by
            calc Φ x ^ (1 / 3 : ℝ)
                ≤ (max C_Φ 0 * Φ y) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow (hΦ_pos x).le hshift (by norm_num)
              _ = max C_Φ 0 ^ (1 / 3 : ℝ) * Φ y ^ (1 / 3 : ℝ) :=
                  Real.mul_rpow hC_nn (hΦ_pos y).le
          have hle1 : Φ x ≤ Φ x ^ (1 / 3 : ℝ) := by
            calc Φ x = Φ x ^ (1 : ℝ) := (Real.rpow_one (Φ x)).symm
              _ ≤ Φ x ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge (hΦ_pos x) (hΦ_le x) (by norm_num)
          have hdiv : Φ x / Φ y ^ (1 / 3 : ℝ) ≤ max C_Φ 0 ^ (1 / 3 : ℝ) :=
            (div_le_iff₀ hpy_pos).mpr (hle1.trans h13)
          calc ‖φ y‖ * Φ x
              = (Φ x / Φ y ^ (1 / 3 : ℝ)) * (‖φ y‖ * Φ y ^ (1 / 3 : ℝ)) := by
                field_simp [hpy_pos.ne']
            _ ≤ max C_Φ 0 ^ (1 / 3 : ℝ) * M :=
                mul_le_mul hdiv (hpt y) (mul_nonneg (norm_nonneg _) hpy_pos.le) hCr_nn
      _ = ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * max C_Φ 0 ^ (1 / 3 : ℝ) * M := by
          simp [card_latticeBall, mul_assoc]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, dnlsRHS_eq_sum hα_range]
  calc ‖(∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * φ y) +
          (lam : ℂ) * (‖φ x‖ ^ 2 : ℝ) * φ x‖ * Φ x
      ≤ (‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * φ y‖ +
          ‖(lam : ℂ) * (‖φ x‖ ^ 2 : ℝ) * φ x‖) * Φ x :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (hΦ_pos x).le
    _ = ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * φ y‖ * Φ x +
          ‖(lam : ℂ) * (‖φ x‖ ^ 2 : ℝ) * φ x‖ * Φ x := add_mul _ _ _
    _ ≤ ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * max C_Φ 0 ^ (1 / 3 : ℝ) * M +
          |lam| * M ^ 3 := add_le_add hlin hcubic

/-- Lipschitz continuity on `[0, T]` in the Banach space `WeightedSeq Φ` (`X_Φ`) for any DNLS
solution remaining bounded in the cube-root weight `Φ^{1/3}` on `[0, T]`, when `0 < Φ ≤ 1`
satisfies the uniform lattice-shift bound `Φ(x) ≤ C_Φ Φ(x - y)` for `|y|_∞ ≤ ℓ`. -/
theorem lipschitzOnWith_weightedSeq_of_cubeWeight {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    {Φ : (Fin d → ℤ) → ℝ} [hΦ : IsPositiveWeight Φ] (hΦ_le : ∀ x, Φ x ≤ 1)
    {C_Φ : ℝ} (hΦ_shift : ∀ x y : Fin d → ℤ, latticeInfNorm y ≤ ℓ → Φ x ≤ C_Φ * Φ (x - y))
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol : IsSolution α lam ψ₀ ψ) {T M : ℝ} (hM_nn : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 T,
      ψ t ∈ weightedSpace (fun x ↦ Φ x ^ (1 / 3 : ℝ)) ∧
        weightedNorm (fun x ↦ Φ x ^ (1 / 3 : ℝ)) (ψ t) ≤ M)
    (hmem : ∀ t ∈ Icc 0 T, ψ t ∈ weightedSpace Φ) :
    ∃ K : NNReal, LipschitzOnWith K (WeightedSeq.ofSet Φ (Icc 0 T) ψ hmem) (Icc 0 T) := by
  let Kℝ : ℝ :=
    ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * max C_Φ 0 ^ (1 / 3 : ℝ) * M + |lam| * M ^ 3
  have hK_nn : 0 ≤ Kℝ := by
    have hC_nn : 0 ≤ max C_Φ 0 := le_max_right C_Φ 0
    have hsup := hoppingSupNorm_nonneg ℓ α
    positivity
  let K : NNReal := ⟨Kℝ, hK_nn⟩
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun t ht s hs ↦ ?_⟩
  rw [WeightedSeq.ofSet_of_mem ht, WeightedSeq.ofSet_of_mem hs, dist_eq_norm]
  refine WeightedSeq.norm_le_of_forall_le (mul_nonneg hK_nn dist_nonneg) fun x ↦ ?_
  rw [WeightedSeq.sub_apply, WeightedSeq.coe_mk, WeightedSeq.coe_mk]
  let g : ℝ → ℂ := fun r ↦ -I * dnlsRHS α lam (ψ r) x
  have hcont_g : ContinuousOn g (Ici 0) :=
    continuousOn_dnlsRHS_traj hα_range lam
      (fun y ↦ ((isSolution_iff α lam ψ₀ ψ).mp hsol).2.1 y |>.continuousOn) x
  have hduh_diff : ψ t x - ψ s x = ∫ r in s..t, g r := by
    rw [hsol.duhamel_first_order hα_range t ht.1 x, hsol.duhamel_first_order hα_range s hs.1 x,
      add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      ((hcont_g.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)
      ((hcont_g.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
  have hΦx_pos : 0 < Φ x := hΦ.pos x
  have hint_le : ‖ψ t x - ψ s x‖ ≤ (Kℝ / Φ x) * |t - s| := by
    rw [hduh_diff]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
      (le_div_iff₀ hΦx_pos).mpr ?_
    have hr_Icc := mem_Icc_of_mem_uIoc hs ht hr
    exact norm_dnlsRHS_mul_weight_le_of_cubeWeight hα_range lam hΦ.pos hΦ_le hΦ_shift
      (hbound r hr_Icc).1 (hbound r hr_Icc).2 x
  calc ‖ψ t x - ψ s x‖ * Φ x
      ≤ ((Kℝ / Φ x) * |t - s|) * Φ x := mul_le_mul_of_nonneg_right hint_le hΦx_pos.le
    _ = Kℝ * |t - s| := by field_simp [hΦx_pos.ne']
    _ = (K : ℝ) * dist t s := by rw [Real.dist_eq]; rfl

/-- Continuity on `[0, T]` in the Banach space `WeightedSeq Φ` (`X_Φ`) for any DNLS solution
remaining bounded in the cube-root weight `Φ^{1/3}` on `[0, T]` under a uniform lattice-shift
bound on `Φ`. -/
theorem continuousOn_weightedSeq_of_cubeWeight {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    {Φ : (Fin d → ℤ) → ℝ} [hΦ : IsPositiveWeight Φ] (hΦ_le : ∀ x, Φ x ≤ 1)
    {C_Φ : ℝ} (hΦ_shift : ∀ x y : Fin d → ℤ, latticeInfNorm y ≤ ℓ → Φ x ≤ C_Φ * Φ (x - y))
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol : IsSolution α lam ψ₀ ψ) {T M : ℝ} (hM_nn : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 T,
      ψ t ∈ weightedSpace (fun x ↦ Φ x ^ (1 / 3 : ℝ)) ∧
        weightedNorm (fun x ↦ Φ x ^ (1 / 3 : ℝ)) (ψ t) ≤ M)
    (hmem : ∀ t ∈ Icc 0 T, ψ t ∈ weightedSpace Φ) :
    ContinuousOn (WeightedSeq.ofSet Φ (Icc 0 T) ψ hmem) (Icc 0 T) := by
  obtain ⟨_, hlip⟩ :=
    lipschitzOnWith_weightedSeq_of_cubeWeight hα_range lam hΦ_le hΦ_shift hsol hM_nn hbound hmem
  exact hlip.continuousOn

/-- Continuity in `WeightedSeq (expWeight d q)` (`U_q`) on `[0, T]` for any DNLS solution bounded
in `U_{q/3}` on `[0, T]`. -/
theorem continuousOn_weightedSeq_expWeight_of_bounded {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (lam : ℝ) {q : ℝ} (hq : 0 ≤ q)
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol : IsSolution α lam ψ₀ ψ) {T M : ℝ} (hM_nn : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 T, ψ t ∈ expSpace d (q / 3) ∧ expNorm d (q / 3) (ψ t) ≤ M)
    (hmem : ∀ t ∈ Icc 0 T, ψ t ∈ expSpace d q) :
    ContinuousOn
      (WeightedSeq.ofSet (expWeight d q) (Icc 0 T) ψ
        fun t ht ↦ mem_expSpace_iff_mem_weightedSpace.mp (hmem t ht))
      (Icc 0 T) := by
  have hΦ_le : ∀ x : Fin d → ℤ, expWeight d q x ≤ 1 := fun x ↦ by
    rw [expWeight_apply, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (Nat.cast_nonneg _)
  have hΦ_shift : ∀ x y : Fin d → ℤ, latticeInfNorm y ≤ ℓ →
      expWeight d q x ≤ Real.exp (q * (ℓ : ℝ)) * expWeight d q (x - y) := by
    intro x y hy
    simp only [expWeight_apply, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : latticeInfNorm (x - y) ≤ latticeInfNorm x + ℓ := by
      have h := latticeInfNorm_add_le x (-y)
      rw [latticeInfNorm_neg] at h
      exact h.trans (Nat.add_le_add_left hy _)
    have hcast : (latticeInfNorm (x - y) : ℝ) ≤ (latticeInfNorm x : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast htri
    nlinarith
  have hrpow_eq : (fun x : Fin d → ℤ ↦ expWeight d q x ^ (1 / 3 : ℝ)) = expWeight d (q / 3) := by
    ext x; rw [expWeight_apply, expWeight_apply, ← Real.exp_mul]; congr 1; ring
  have hbound' : ∀ t ∈ Icc 0 T,
      ψ t ∈ weightedSpace (fun x ↦ expWeight d q x ^ (1 / 3 : ℝ)) ∧
        weightedNorm (fun x ↦ expWeight d q x ^ (1 / 3 : ℝ)) (ψ t) ≤ M := by
    intro t ht; rw [hrpow_eq]
    exact ⟨mem_expSpace_iff_mem_weightedSpace.mp (hbound t ht).1,
      by rw [← expNorm_def]; exact (hbound t ht).2⟩
  exact continuousOn_weightedSeq_of_cubeWeight hα_range lam hΦ_le hΦ_shift hsol hM_nn hbound' _

/-- Global existence of a solution in `U_{q/3}` that is continuous as a curve in
`WeightedSeq (expWeight d q)` (`U_q`) on `[0, ∞)` when `q / 3 ∈ (0, 1 / (4ℓ))`. -/
theorem exists_isSolution_continuousOn_expWeight {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q / 3 ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d (q / 3)) :
    ∃ (ψ : ℝ → (Fin d → ℤ) → ℂ) (hmem : ∀ t ≥ 0, ψ t ∈ expSpace d q),
      IsSolution α lam ψ₀ ψ ∧
        ContinuousOn
          (WeightedSeq.ofSet (expWeight d q) (Ici 0) ψ
            fun t ht ↦ mem_expSpace_iff_mem_weightedSpace.mp (hmem t ht))
          (Ici 0) := by
  obtain ⟨ψ, hsol, hexp, _⟩ := existence_of_solutions hα_even hα_range hℓ lam hq hψ₀
  have hq_pos : 0 < q := by linarith [hq.1]
  have hmem : ∀ t ≥ 0, ψ t ∈ expSpace d q :=
    fun t ht ↦ expSpace_mono (by linarith) (hexp t ht).1
  refine ⟨ψ, hmem, hsol, continuousOn_Ici_of_Icc fun T ↦ ?_⟩
  let M : ℝ := expTrajectoryBound d ℓ α (q / 3) ψ₀ (T : ℝ)
  have hbound : ∀ t ∈ Icc 0 (T : ℝ), ψ t ∈ expSpace d (q / 3) ∧ expNorm d (q / 3) (ψ t) ≤ M := by
    intro t ht
    refine ⟨(hexp t ht.1).1, (hexp t ht.1).2.trans ?_⟩
    have hrate_nn : 0 ≤ localGrowthRate d ℓ α (q / 3 + 1 / (4 * (ℓ : ℝ))) :=
      localGrowthRate_nonneg (add_nonneg hq.1.le (by positivity))
    have hexp_le : Real.exp (localGrowthRate d ℓ α (q / 3 + 1 / (4 * (ℓ : ℝ))) * t) ≤
        Real.exp (localGrowthRate d ℓ α (q / 3 + 1 / (4 * (ℓ : ℝ))) * (T : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hrate_nn)
    dsimp only [M]; rw [expTrajectoryBound_def]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (expPropConst_nonneg d ℓ (q / 3)))
      (expNorm_nonneg_of_mem hψ₀)
  refine (continuousOn_weightedSeq_expWeight_of_bounded hα_range lam hq_pos.le hsol
    (expTrajectoryBound_nonneg hψ₀ (T : ℝ)) hbound fun t ht ↦ hmem t ht.1).congr fun t ht ↦ ?_
  rw [WeightedSeq.ofSet_of_mem ht, WeightedSeq.ofSet_of_mem ht.1]

/-- Continuity in `WeightedSeq (powerLawWeight d p)` (`X_p`, `p ≥ 0`) on `[0, T]` for any DNLS
solution bounded in `X_{p/3}` on `[0, T]`. -/
theorem continuousOn_weightedSeq_powerLawWeight_of_bounded {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol : IsSolution α lam ψ₀ ψ) {T M : ℝ} (hM_nn : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 T, ψ t ∈ powerLawSpace d (p / 3) ∧ powerLawNorm d (p / 3) (ψ t) ≤ M)
    (hmem : ∀ t ∈ Icc 0 T, ψ t ∈ powerLawSpace d p) :
    ContinuousOn
      (WeightedSeq.ofSet (powerLawWeight d p) (Icc 0 T) ψ
        fun t ht ↦ mem_powerLawSpace_iff_mem_weightedSpace.mp (hmem t ht))
      (Icc 0 T) := by
  have hΦ_le : ∀ x : Fin d → ℤ, powerLawWeight d p x ≤ 1 := fun x ↦ by
    rw [powerLawWeight_apply]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by linarith)
  have hΦ_shift : ∀ x y : Fin d → ℤ, latticeInfNorm y ≤ ℓ →
      powerLawWeight d p x ≤
        (1 + Real.sqrt d * (ℓ : ℝ)) ^ p * powerLawWeight d p (x - y) := by
    intro x y hy
    simp only [powerLawWeight_apply]
    have hjb : japaneseBracket (x - y) ≤ japaneseBracket x * (1 + Real.sqrt d * (ℓ : ℝ)) := by
      have h1 := japaneseBracket_add_le x (-y)
      rw [latticeInfNorm_neg] at h1
      have hy_cast : (latticeInfNorm y : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hy
      calc japaneseBracket (x - y)
          = japaneseBracket (x + (-y)) := by rw [sub_eq_add_neg]
        _ ≤ japaneseBracket x * (1 + Real.sqrt d * (latticeInfNorm y : ℝ)) := h1
        _ ≤ japaneseBracket x * (1 + Real.sqrt d * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left (by gcongr) (japaneseBracket_pos x).le
    have hpow : japaneseBracket (x - y) ^ p ≤
        japaneseBracket x ^ p * (1 + Real.sqrt d * (ℓ : ℝ)) ^ p :=
      (Real.rpow_le_rpow (japaneseBracket_pos _).le hjb hp).trans_eq
        (Real.mul_rpow (japaneseBracket_pos x).le (by positivity))
    have hp1 : 0 < japaneseBracket x ^ p := Real.rpow_pos_of_pos (japaneseBracket_pos x) p
    have hp2 : 0 < japaneseBracket (x - y) ^ p :=
      Real.rpow_pos_of_pos (japaneseBracket_pos (x - y)) p
    rw [Real.rpow_neg (japaneseBracket_pos x).le, Real.rpow_neg (japaneseBracket_pos (x - y)).le,
      ← one_div (japaneseBracket x ^ p), ← div_eq_mul_inv, div_le_div_iff₀ hp1 hp2]
    simpa [mul_comm] using hpow
  have hrpow_eq :
      (fun x : Fin d → ℤ ↦ powerLawWeight d p x ^ (1 / 3 : ℝ)) = powerLawWeight d (p / 3) := by
    ext x
    rw [powerLawWeight_apply, powerLawWeight_apply, ← Real.rpow_mul (japaneseBracket_pos x).le]
    congr 1; ring
  have hbound' : ∀ t ∈ Icc 0 T,
      ψ t ∈ weightedSpace (fun x ↦ powerLawWeight d p x ^ (1 / 3 : ℝ)) ∧
        weightedNorm (fun x ↦ powerLawWeight d p x ^ (1 / 3 : ℝ)) (ψ t) ≤ M := by
    intro t ht; rw [hrpow_eq]
    exact ⟨mem_powerLawSpace_iff_mem_weightedSpace.mp (hbound t ht).1,
      by rw [← powerLawNorm_def]; exact (hbound t ht).2⟩
  exact continuousOn_weightedSeq_of_cubeWeight hα_range lam hΦ_le hΦ_shift hsol hM_nn hbound' _

/-- Global existence of a solution from `ψ₀ ∈ X_{p/3}` (`p ≥ 0`) that is continuous as a curve in
`WeightedSeq (powerLawWeight d p)` (`X_p`) on `[0, ∞)`. -/
theorem exists_isSolution_continuousOn_powerLawWeight {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {p : ℝ} (hp : 0 ≤ p) {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (p / 3)) :
    ∃ (ψ : ℝ → (Fin d → ℤ) → ℂ) (hmem : ∀ t ≥ 0, ψ t ∈ powerLawSpace d p),
      IsSolution α lam ψ₀ ψ ∧
        ContinuousOn
          (WeightedSeq.ofSet (powerLawWeight d p) (Ici 0) ψ
            fun t ht ↦ mem_powerLawSpace_iff_mem_weightedSpace.mp (hmem t ht))
          (Ici 0) := by
  obtain ⟨ψ, hsol, _, hpow⟩ := exists_isSolution_of_mem_powerLawSpace hα_even hα_range hℓ lam hψ₀
  have hmem : ∀ t ≥ 0, ψ t ∈ powerLawSpace d p :=
    fun t ht ↦ powerLawSpace_mono (by linarith) (hpow t ht).1
  refine ⟨ψ, hmem, hsol, continuousOn_Ici_of_Icc fun T ↦ ?_⟩
  let M : ℝ := powerLawPropConst d ℓ (p / 3) *
    Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * (T : ℝ)) *
    powerLawNorm d (p / 3) ψ₀
  have hnorm_nn : 0 ≤ powerLawNorm d (p / 3) ψ₀ := by
    rw [powerLawNorm_def]
    exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d (p / 3) u).le)
      (mem_powerLawSpace_iff_mem_weightedSpace.mp hψ₀)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (powerLawPropConst_nonneg d ℓ (p / 3)) (Real.exp_pos _).le) hnorm_nn
  have hbound : ∀ t ∈ Icc 0 (T : ℝ),
      ψ t ∈ powerLawSpace d (p / 3) ∧ powerLawNorm d (p / 3) (ψ t) ≤ M := by
    intro t ht
    refine ⟨(hpow t ht.1).1, (hpow t ht.1).2.trans ?_⟩
    have hexp_le : Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) ≤
        Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * (T : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (localGrowthRate_nonneg (by positivity)))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (powerLawPropConst_nonneg d ℓ (p / 3))) hnorm_nn
  refine (continuousOn_weightedSeq_powerLawWeight_of_bounded hα_range lam hp hsol hM_nn hbound
    fun t ht ↦ hmem t ht.1).congr fun t ht ↦ ?_
  rw [WeightedSeq.ofSet_of_mem ht, WeightedSeq.ofSet_of_mem ht.1]

end Papers.arxiv_2303_06325
