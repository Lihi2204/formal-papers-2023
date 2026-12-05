module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05181.NonDissipativeBounds
public import Papers.arxiv_2311_05181.NonDissipativeFlocking

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples and Non-Vacuity Witnesses for Non-Dissipative Flocking

Formalizes counterexamples to the unguarded Section 5.2 statements of Dykhovychnyi and Panchenko
(`arXiv:2311.05181`), the continuity obstruction for `CdV < Kv`, and a joint non-vacuity witness
for the repaired theorems in `NonDissipativeFlocking.lean`, under standard Lean axioms. The
Theorem 6 counterexample (`counterexample_thm6_com_bound`) lives in
`NonDissipativeComExamples.lean`.

## Main declarations

- **Assumption 3 impossibility & counterexample**: `absorbing_radius_gt_r0`,
  `counterexample_assmp3_spatial_stabilization` (refuting `\label{non-diss:assmp:r0-lb}`).
- **Section 5.2 counterexamples**: `counterexample_lemma5_hat_reduced_decay`,
  `counterexample_thm5_and_corr2_part1`, and
  `counterexample_thm5_part2`.
- **Continuity obstruction & joint non-vacuity**: `kv_le_cdV_of_continuous_gGen`,
  `exists_joint_non_dissipative_flocking_witness`.

## Source correspondence

- `sections/05_non-dissipative.tex`: `\label{non-diss:assmp:r0-lb}`,
  `\label{non-diss:corr:flocking}`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology Set

public section

/-! ### 1. Basis vectors, smooth profiles, and shared constructors -/

private noncomputable def unitVec {d : ℕ} (hd : 0 < d) : AgentVec d :=
  EuclideanSpace.single ⟨0, hd⟩ 1

private noncomputable def unitVec2 : AgentVec 2 :=
  EuclideanSpace.single (1 : Fin 2) 1

private lemma norm_unitVec {d : ℕ} (hd : 0 < d) : ‖unitVec hd‖ = 1 := by
  simp [unitVec, PiLp.norm_single]

private lemma norm_unitVec2 : ‖unitVec2‖ = 1 := by
  simp [unitVec2, PiLp.norm_single]

private lemma norm_smul_unitVec {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) :
    ‖s • unitVec hd‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg hs, norm_unitVec, mul_one]

private lemma norm_neg_smul_unitVec {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) :
    ‖(-s) • unitVec hd‖ = s := by
  rw [neg_smul, norm_neg, norm_smul_unitVec hd hs]

private lemma inner_e1_e2 : inner ℝ (unitVec (by decide : 0 < 2)) unitVec2 = 0 := by
  rw [unitVec, unitVec2, EuclideanSpace.inner_single_left]
  simp

private lemma norm_sq_e1_e2 (a b : ℝ) :
    ‖a • unitVec (by decide : 0 < 2) + b • unitVec2‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_unitVec, norm_unitVec2, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    inner_e1_e2]
  ring

private lemma hasDerivAt_of_Iic_Ici_local {f : ℝ → ℝ} {d c : ℝ}
    (hle : HasDerivWithinAt f d (Iic c) c) (hge : HasDerivWithinAt f d (Ici c) c) :
    HasDerivAt f d c := by
  have hu := hle.union hge
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

private lemma hermiteBump_one_lt_one {s r₀ : ℝ} (hs : r₀ < s) :
    hermiteBump 1 (s - r₀) < 1 := by
  rw [hermiteBump_def]
  split_ifs with h1 h2
  · linarith
  · exact zero_lt_one
  · push Not at h1 h2
    linarith [mul_pos (sq_pos_of_pos h1) (show 0 < 3 - 2 * (s - r₀) by linarith),
      show 1 - (1 - 3 * ((s - r₀) / 1) ^ 2 + 2 * ((s - r₀) / 1) ^ 3) =
        (s - r₀) ^ 2 * (3 - 2 * (s - r₀)) by ring]

private lemma strictMonoOn_shiftedBump_k (r₀ : ℝ) (hr₀ : 0 ≤ r₀) :
    StrictMonoOn (fun s : ℝ ↦ s * (1 - hermiteBump 1 (s - r₀))) (Ioi r₀) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hs₁_pos : 0 < s₁ := lt_of_le_of_lt hr₀ hs₁
  have h1_pos : 0 < 1 - hermiteBump 1 (s₁ - r₀) :=
    sub_pos.mpr (hermiteBump_one_lt_one (mem_Ioi.mp hs₁))
  have hanti : hermiteBump 1 (s₂ - r₀) ≤ hermiteBump 1 (s₁ - r₀) :=
    hermiteBump_antitoneOn zero_lt_one (sub_nonneg.mpr (mem_Ioi.mp hs₁).le)
      (sub_nonneg.mpr (mem_Ioi.mp hs₂).le) (by linarith)
  calc s₁ * (1 - hermiteBump 1 (s₁ - r₀))
      < s₂ * (1 - hermiteBump 1 (s₁ - r₀)) := mul_lt_mul_of_pos_right h12 h1_pos
    _ ≤ s₂ * (1 - hermiteBump 1 (s₂ - r₀)) :=
        mul_le_mul_of_nonneg_left (by linarith) (lt_trans hs₁_pos h12).le

private lemma strictMonoOn_unitRational :
    StrictMonoOn (fun s : ℝ ↦ s ^ 3 / (1 + s ^ 2)) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have h1 : 0 < s₁ := hs₁
  have h2 : 0 < s₂ := hs₂
  have hdiff : s₂ ^ 3 / (1 + s₂ ^ 2) - s₁ ^ 3 / (1 + s₁ ^ 2) =
      (s₂ - s₁) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2 + s₁ ^ 2 * s₂ ^ 2) /
        ((1 + s₁ ^ 2) * (1 + s₂ ^ 2)) := by field_simp; ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (sub_pos.mpr h12) (by positivity)) (by positivity)

private lemma contDiff_smoothUnitRationalGen :
    ContDiff ℝ 1 (fun s : ℝ ↦ if s ≤ 0 then 0 else s ^ 3 / (1 + s ^ 2) / s) := by
  let d : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else 2 * s / (1 + s ^ 2) ^ 2
  have hrat : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2))
      (2 * s / (1 + s ^ 2) ^ 2) s := fun s ↦ by
    have hd : 0 < 1 + s ^ 2 := by positivity
    refine ((hasDerivAt_pow 2 s).div ((hasDerivAt_pow 2 s).const_add 1) hd.ne').congr_deriv ?_
    field_simp [hd.ne']; ring
  have hhas : ∀ s : ℝ, HasDerivAt
      (fun x : ℝ ↦ if x ≤ 0 then 0 else x ^ 3 / (1 + x ^ 2) / x) (d s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with h | rfl | h
    · rw [show d s = 0 by simp [d, h.le]]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with x hx; simp [hx.le]
    · rw [show d 0 = 0 by simp [d]]
      refine hasDerivAt_of_Iic_Ici_local
        ((hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
          (fun x hx ↦ by simp [mem_Iic.mp hx]) (by simp)) ?_
      have hr0 := ((hrat 0).congr_deriv
        (by ring : 2 * (0 : ℝ) / (1 + 0 ^ 2) ^ 2 = 0)).hasDerivWithinAt (s := Ici 0)
      refine hr0.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [self_mem_nhdsWithin] with x hx
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
      · simp
      · simp only [not_le.mpr hx_pos, ↓reduceIte]; field_simp [hx_pos.ne']
    · rw [show d s = 2 * s / (1 + s ^ 2) ^ 2 by simp [d, not_le.mpr h]]
      refine (hrat s).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with x hx
      simp only [not_le.mpr hx, ↓reduceIte]; field_simp [hx.ne']
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hhas s).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ if x ≤ 0 then 0 else x ^ 3 / (1 + x ^ 2) / x) = d from
    funext fun s ↦ (hhas s).deriv]
  exact continuous_if_le continuous_id continuous_const continuousOn_const
    (((continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun x ↦ by dsimp; positivity)).continuousOn) (fun x hx ↦ by subst hx; simp)

private noncomputable def mkShiftedHermiteLinearVelParams
    (M A rC B rD α r0 β : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC) (hB : 0 < B) (hrD : 0 < rD)
    (hα : 0 ≤ α) (hr0 : 0 ≤ r0) (hβ : 0 ≤ β)
    (wC : ℝ → ℝ) (hwC_nn : ∀ s ≥ 0, 0 ≤ wC s) (hwC_1 : ∀ s ≥ 0, wC s ≤ 1)
    (hwC_anti : AntitoneOn wC (Ici 0)) (hwC_c1 : ContDiff ℝ 1 wC)
    (hwC_supp : ∀ s ≥ rC, wC s = 0) : FlockingParams where
  M := M; hM := hM; A := A; hA := hA; rC := rC; hrC := hrC
  wC := wC; hwC_nonneg := hwC_nn; hwC_le_one := hwC_1
  hwC_anti := hwC_anti; hwC_c1 := hwC_c1; hwC_supp := hwC_supp
  B := B; hB := hB; rD := rD; hrD := hrD
  wD := hermiteBump rD; hwD_nonneg := fun s _ ↦ hermiteBump_nonneg rD s
  hwD_le_one := fun s _ ↦ hermiteBump_le_one rD s; hwD_anti := hermiteBump_antitoneOn hrD
  hwD_c1 := hermiteBump_contDiff hrD
  hwD_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge hrD hs
  α := α; hα := hα; r0 := r0; hr0 := hr0
  k := fun s ↦ s * (1 - hermiteBump 1 (s - r0))
  hk_pos := fun _ hs ↦
    mul_pos (lt_of_le_of_lt hr0 hs) (sub_pos.mpr (hermiteBump_one_lt_one hs))
  hk_mono := strictMonoOn_shiftedBump_k r0 hr0
  β := β; hβ := hβ; v0 := 0; hv0 := le_rfl
  p := id; hp_pos := fun _ hs ↦ hs; hp_mono := strictMono_id.strictMonoOn _

private lemma hGen_shiftedBump_eq (P : FlockingParams)
    (hk : P.k = fun s ↦ s * (1 - hermiteBump 1 (s - P.r0))) :
    hGen P = fun s ↦ P.α * (1 - hermiteBump 1 (s - P.r0)) := by
  ext s
  rw [hGen_def, hk]
  split_ifs with hs
  · have hb : hermiteBump 1 (s - P.r0) = 1 := by
      rw [hermiteBump_def]; simp [sub_nonpos.mpr hs]
    rw [hb]; ring
  · rw [mul_div_cancel_left₀ _ (lt_of_le_of_lt P.hr0 (not_le.mp hs)).ne']

private lemma contDiff_hGen_shiftedBump (P : FlockingParams)
    (hk : P.k = fun s ↦ s * (1 - hermiteBump 1 (s - P.r0))) :
    ContDiff ℝ 1 (hGen P) := by
  rw [hGen_shiftedBump_eq P hk]
  exact contDiff_const.mul (contDiff_const.sub
    ((hermiteBump_contDiff zero_lt_one).comp (contDiff_id.sub contDiff_const)))

private lemma isApproxLinear_pos_shiftedBump {d : ℕ} (P : FlockingParams)
    (hα : 0 < P.α) (hk : P.k = fun s ↦ s * (1 - hermiteBump 1 (s - P.r0))) :
    IsApproxLinear (posAlignmentForce (d := d) P) (-P.α) (P.α * (P.r0 + 1)) := by
  rw [isApproxLinear_iff]
  refine ⟨neg_ne_zero.mpr hα.ne', mul_pos hα (by linarith [P.hr0]), fun y ↦ ?_⟩
  have hh : posAlignmentForce P y = -(P.α * (1 - hermiteBump 1 (‖y‖ - P.r0))) • y := by
    rw [posAlignmentForce_def, hGen_shiftedBump_eq P hk]
  have hsub : posAlignmentForce P y - (-P.α) • y =
      (P.α * hermiteBump 1 (‖y‖ - P.r0)) • y := by
    rw [hh, neg_smul, neg_smul, sub_neg_eq_add, ← neg_smul, ← add_smul]
    congr 1; ring
  rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hα.le (hermiteBump_nonneg 1 _))]
  by_cases hy : ‖y‖ ≤ P.r0 + 1
  · calc P.α * hermiteBump 1 (‖y‖ - P.r0) * ‖y‖
        ≤ P.α * 1 * (P.r0 + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hermiteBump_le_one 1 _) hα.le) hy
            (norm_nonneg _) (mul_nonneg hα.le zero_le_one)
      _ = P.α * (P.r0 + 1) := by ring
  · push Not at hy
    rw [hermiteBump_eq_zero_of_ge zero_lt_one (by linarith), mul_zero, zero_mul]
    exact mul_nonneg hα.le (by linarith [P.hr0])

private lemma velAlignmentForce_linearVel {d : ℕ} (P : FlockingParams)
    (hv0 : P.v0 = 0) (hp : P.p = id) (y : AgentVec d) :
    velAlignmentForce P y = (-P.β) • y := by
  by_cases hy : y = 0
  · subst hy; simp [velAlignmentForce_def]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [velAlignmentForce_def, gGen_of_gt P (by linarith [hv0]), hp, id_eq,
      div_self hpos.ne', mul_one, neg_smul]

private lemma isApproxLinear_vel_linearVel {d : ℕ} (P : FlockingParams)
    (hβ : 0 < P.β) (hv0 : P.v0 = 0) (hp : P.p = id) {Cv : ℝ} (hCv : 0 < Cv) :
    IsApproxLinear (velAlignmentForce (d := d) P) (-P.β) Cv := by
  rw [isApproxLinear_iff]
  refine ⟨neg_ne_zero.mpr hβ.ne', hCv, fun y ↦ ?_⟩
  rw [velAlignmentForce_linearVel P hv0 hp y, sub_self, norm_zero]
  exact hCv.le

private lemma isBoundedVelNonlinJacobian_linearVel {d : ℕ} (P : FlockingParams)
    (hv0 : P.v0 = 0) (hp : P.p = id) (Kv : ℝ) :
    IsBoundedVelNonlinJacobian P d Kv |Kv - P.β| := by
  rw [isBoundedVelNonlinJacobian_iff]
  have hfn : velNonlinPart (d := d) P Kv = fun y ↦ (Kv - P.β) • y := by
    ext y
    rw [velNonlinPart_apply, velAlignmentForce_linearVel P hv0 hp y, neg_smul, add_comm,
      ← sub_eq_add_neg, ← sub_smul]
  have hderiv : ∀ y : AgentVec d,
      HasFDerivAt (velNonlinPart (d := d) P Kv)
        ((Kv - P.β) • ContinuousLinearMap.id ℝ (AgentVec d)) y := fun y ↦ by
    rw [hfn]; exact (hasFDerivAt_id y).const_smul (Kv - P.β)
  refine ⟨abs_nonneg _, fun y ↦ (hderiv y).differentiableAt, fun y ↦ ?_⟩
  rw [(hderiv y).fderiv]
  calc ‖(Kv - P.β) • ContinuousLinearMap.id ℝ (AgentVec d)‖
      ≤ ‖Kv - P.β‖ * ‖ContinuousLinearMap.id ℝ (AgentVec d)‖ := norm_smul_le _ _
    _ ≤ |Kv - P.β| * 1 := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
    _ = |Kv - P.β| := mul_one _

private noncomputable def mkUnitBumpLinearVelParams (r0 β : ℝ) (hr0 : 0 ≤ r0) (hβ : 0 ≤ β) :
    FlockingParams :=
  mkShiftedHermiteLinearVelParams 1 1 1 1 1 1 r0 β
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one hr0 hβ
    (hermiteBump 1) (fun s _ ↦ hermiteBump_nonneg 1 s) (fun s _ ↦ hermiteBump_le_one 1 s)
    (hermiteBump_antitoneOn zero_lt_one) (hermiteBump_contDiff zero_lt_one)
    (fun _ hs ↦ hermiteBump_eq_zero_of_ge zero_lt_one hs)

private lemma pair_e1_e2_forces_zero {P : FlockingParams} (hPrC : P.rC = 1) (hPrD : P.rD = 1)
    {x y : ℝ} (hy : 1 / 2 ≤ y) (hxy : x ^ 2 + y ^ 2 ≤ P.r0 ^ 2) (W : AgentConfig 2 2)
    (i : Fin 2) :
    let e1 := unitVec (by decide : 0 < 2)
    let X : AgentConfig 2 2 := ![x • e1 + y • unitVec2, x • e1 - y • unitVec2]
    conservativeForce P X i = 0 ∧ dissipativeForce P X W i = 0 ∧ ‖X i‖ ≤ P.r0 := by
  intro e1 X
  have hdiff : X 0 - X 1 = (2 * y) • unitVec2 := by
    simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [two_mul, add_smul]; abel
  have hdn : ‖X 0 - X 1‖ = 2 * y := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), norm_unitVec2, mul_one]
  have hge1 : ∀ k ∈ Finset.univ.erase i, 1 ≤ ‖X i - X k‖ := fun k hk ↦ by
    have hne := Finset.ne_of_mem_erase hk
    fin_cases i <;> fin_cases k <;> dsimp at hne ⊢
    · exact absurd rfl hne
    · linarith
    · rw [norm_sub_rev]; linarith
    · exact absurd rfl hne
  refine ⟨?_, ?_, ?_⟩
  · rw [conservativeForce_def]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [pairConservativeForce_def, P.hwC_supp _ (by rw [hPrC]; exact hge1 k hk), mul_zero,
        zero_smul]
  · rw [dissipativeForce_def]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [pairDissipativeForce_def, P.hwD_supp _ (by rw [hPrD]; exact hge1 k hk), mul_zero,
        neg_zero, zero_smul]
  · rw [← Real.sqrt_sq P.hr0]
    refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_
    fin_cases i <;> dsimp [X]
    · rwa [norm_sq_e1_e2]
    · rwa [sub_eq_add_neg, ← neg_smul, norm_sq_e1_e2, neg_sq]

/-! ### 2. Assumption 3 impossibility and counterexample -/

private lemma stationary_movingFrameSolution (N : ℕ) {d : ℕ} (hd : 0 < d) (P : FlockingParams)
    {s c : ℝ} (hs : 0 ≤ s) (heq : hGen P s * s = P.M * c) :
    IsMovingFrameSolution P (fun _ ↦ c • unitVec hd)
      (fun _ (_ : Fin N) ↦ (-s) • unitVec hd) (fun _ (_ : Fin N) ↦ 0) := by
  rw [isMovingFrameSolution_iff]
  intro t _ i
  refine ⟨hasDerivAt_const t ((-s) • unitVec hd), ?_⟩
  have hc : conservativeForce P (fun _ : Fin N ↦ (-s) • unitVec hd) i = 0 := by
    rw [conservativeForce_def]
    exact Finset.sum_eq_zero fun j _ ↦ pairConservativeForce_self P _
  have hd_f : dissipativeForce P (fun _ : Fin N ↦ (-s) • unitVec hd)
      (fun _ : Fin N ↦ (0 : AgentVec d)) i = 0 := by
    rw [dissipativeForce_def]
    exact Finset.sum_eq_zero fun j _ ↦ pairDissipativeForce_self P _ _
  have hv_f : velAlignmentForce P (0 : AgentVec d) = 0 :=
    velAlignmentForce_of_norm_le P (by simpa using P.hv0)
  have hp_f : posAlignmentForce P ((-s) • unitVec hd) = (P.M * c) • unitVec hd := by
    rw [posAlignmentForce_def, norm_neg_smul_unitVec hd hs, smul_smul]
    congr 1; linarith
  rw [hc, hd_f, hv_f, hp_f, zero_add, zero_add, add_zero, smul_smul,
    inv_mul_cancel_left₀ P.hM.ne', sub_self]
  exact hasDerivAt_const t (0 : AgentVec d)

private lemma exists_equilibrium_gt_r0 {d : ℕ} (hd : 0 < d) {P : FlockingParams}
    {Kp Cp Kv Cv Cl : ℝ} (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (hCl : 0 < Cl) (hcont : Continuous (hGen P)) :
    ∃ s_eq > P.r0, hGen P s_eq * s_eq = P.M * Cl := by
  rw [hasApproxLinearForces_iff, isApproxLinear_iff] at hal
  have hKp := hal.1
  let g : ℝ → ℝ := fun s ↦ hGen P s * s
  have hg_r0 : g P.r0 = 0 := by
    dsimp [g]; rw [hGen_of_le P le_rfl, zero_mul]
  let S : ℝ := max (P.r0 + 1) ((Cp + P.M * Cl + 1) / Kp)
  have hS_gt : P.r0 < S := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hg_S : P.M * Cl < g S := by
    have hlin := hal.2.2.1.2.2 (S • unitVec hd)
    have hS_pos : 0 < S := lt_of_le_of_lt P.hr0 hS_gt
    have hp : posAlignmentForce P (S • unitVec hd) = (-g S) • unitVec hd := by
      rw [posAlignmentForce_def, norm_smul_unitVec hd hS_pos.le, smul_smul]
      congr 1; simp [g]
    have hsub : (-g S) • unitVec hd - (-Kp) • (S • unitVec hd) =
        (Kp * S - g S) • unitVec hd := by
      rw [smul_smul, ← sub_smul]; congr 1; ring
    rw [hp, hsub, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs] at hlin
    have hKpS : Cp + P.M * Cl + 1 ≤ Kp * S :=
      (div_le_iff₀ hKp).mp (le_max_right _ _) |>.trans_eq (by ring)
    linarith [(le_abs_self _).trans hlin]
  obtain ⟨s_eq, hs_mem, hs_eq⟩ := intermediate_value_Icc hS_gt.le
    (hcont.continuousOn.mul continuousOn_id)
    ⟨by
      change hGen P P.r0 * P.r0 ≤ P.M * Cl
      rw [hGen_of_le P le_rfl, zero_mul]
      exact mul_nonneg P.hM.le hCl.le, hg_S.le⟩
  refine ⟨s_eq, lt_of_le_of_ne hs_mem.1 fun h ↦ ?_, hs_eq⟩
  have heq : g P.r0 = P.M * Cl := h ▸ hs_eq
  rw [hg_r0] at heq
  exact (mul_pos P.hM hCl).ne' heq.symm

/-- Impossibility of `Rx < P.r0` in Assumption 3:
for any `N, d ≥ 1`, stationary equilibria at radius `P.r0` (and `s_eq > P.r0` when `0 < Cl` and
`Continuous (hGen P)`) force both the Lyapunov radius bound and any universal absorbing radius
`Rx` in `global_absorbing_ball` to satisfy `P.r0 ≤ Rx` (and `P.r0 < Rx` under `2 ≤ N, 0 < P.r0`
or `0 < Cl, Continuous (hGen P)`). -/
theorem absorbing_radius_gt_r0 {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (P : FlockingParams)
    {Kp Cp Kv Cv Cl : ℝ} (hCl : 0 ≤ Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv) :
    let Rlyap := Real.sqrt ((4 / Kp) *
      (lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl) / lyapunovRate P Kp Kv))
    P.r0 ≤ Rlyap ∧
    ((2 ≤ N ∧ 0 < P.r0) ∨ (0 < Cl ∧ Continuous (hGen P)) → P.r0 < Rlyap) ∧
    ∀ Rx Rw : ℝ,
      (∀ R₀ ≥ 0, ∃ t₁ ≥ 0, ∀ (fL : ℝ → AgentVec d) (X W : ℝ → AgentConfig N d),
        IsBoundedLeaderAcc fL Cl → IsMovingFrameSolution P fL X W →
        (∀ i : Fin N, ‖X 0 i‖ ≤ R₀ ∧ ‖W 0 i‖ ≤ R₀) →
        ∀ t ≥ t₁, ∀ i : Fin N, ‖X t i‖ ≤ Rx ∧ ‖W t i‖ ≤ Rw) →
      P.r0 ≤ Rx ∧ (0 < Cl → Continuous (hGen P) → P.r0 < Rx) := by
  intro Rlyap
  have hal' := (hasApproxLinearForces_iff P d Kp Cp Kv Cv).mp hal
  have hKp := hal'.1
  have hμ_pos : 0 < lyapunovRate P Kp Kv := lyapunovRate_pos P hKp hal'.2.1
  have hR_nn : 0 ≤ (4 / Kp) *
      (lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl) / lyapunovRate P Kp Kv) :=
    mul_nonneg (div_nonneg (by norm_num) hKp.le)
      (div_nonneg (lyapunovConst_nonneg N P hKp hal'.2.1 _) hμ_pos.le)
  have hRsq : Rlyap ^ 2 = (4 / Kp) *
      (lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl) / lyapunovRate P Kp Kv) :=
    Real.sq_sqrt hR_nn
  have hstat_sq : ∀ {s c : ℝ}, 0 ≤ s → 0 ≤ c → c ≤ Cl → hGen P s * s = P.M * c →
      (N : ℝ) * s ^ 2 ≤ Rlyap ^ 2 := fun {s c} hs hc0 hcle heq ↦ by
    let fL : ℝ → AgentVec d := fun _ ↦ c • unitVec hd
    let X : ℝ → AgentConfig N d := fun _ _ ↦ (-s) • unitVec hd
    let W : ℝ → AgentConfig N d := fun _ _ ↦ 0
    have hL : IsBoundedLeaderAcc fL Cl :=
      (isBoundedLeaderAcc_iff fL Cl).mpr ⟨hCl, fun _ _ ↦ by
        simpa [fL, norm_smul_unitVec hd hc0] using hcle⟩
    have hsol := stationary_movingFrameSolution N hd P hs heq
    have hbd := full_system_lyapunov_eventual_bounds hsol hL hal
    have hsum_le : (N : ℝ) * s ^ 2 ≤
        (4 / Kp) * (lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl) /
          lyapunovRate P Kp Kv) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨t₀, _, huse⟩ := hbd (ε * Kp / 4) (by positivity)
      have hX := (huse t₀ le_rfl).1
      have hsum_eq : ∑ _i : Fin N, ‖(-s) • unitVec hd‖ ^ 2 = (N : ℝ) * s ^ 2 := by
        simp_rw [norm_neg_smul_unitVec hd hs]; simp
      rw [hsum_eq] at hX
      linarith [show (4 / Kp) * (lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl) /
        lyapunovRate P Kp Kv + ε * Kp / 4) = (4 / Kp) * (lyapunovConst N P Kp Kv
        (C1Const N P.M Cp Cv Cl) / lyapunovRate P Kp Kv) + ε by field_simp [hKp.ne']]
    rwa [hRsq]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hstat_r0 : (N : ℝ) * P.r0 ^ 2 ≤ Rlyap ^ 2 :=
    hstat_sq P.hr0 le_rfl hCl (by rw [hGen_of_le P le_rfl, zero_mul, mul_zero])
  have hr0_le : P.r0 ≤ Rlyap := (Real.le_sqrt P.hr0 hR_nn).mpr (by
    rw [← hRsq]; nlinarith [sq_nonneg P.r0])
  refine ⟨hr0_le, fun hcase ↦ ?_, fun Rx Rw hball ↦ ?_⟩
  · rcases hcase with ⟨hN2, hr0_pos⟩ | ⟨hCl_pos, hcont⟩
    · have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      exact (Real.lt_sqrt P.hr0).mpr (by rw [← hRsq]; nlinarith [sq_pos_of_pos hr0_pos])
    · obtain ⟨s_eq, hs_gt, hs_eq⟩ := exists_equilibrium_gt_r0 hd hal hCl_pos hcont
      have hs_pos : 0 < s_eq := lt_of_le_of_lt P.hr0 hs_gt
      have hs_sq := hstat_sq hs_pos.le hCl_pos.le le_rfl hs_eq
      exact (Real.lt_sqrt P.hr0).mpr
        (by rw [← hRsq]; nlinarith [pow_lt_pow_left₀ hs_gt P.hr0 (by norm_num : (2 : ℕ) ≠ 0)])
  · have hstat_ball : ∀ {s c : ℝ},
        0 ≤ s → 0 ≤ c → c ≤ Cl → hGen P s * s = P.M * c → s ≤ Rx :=
      fun {s c} hs hc0 hcle heq ↦ by
        let fL : ℝ → AgentVec d := fun _ ↦ c • unitVec hd
        let X : ℝ → AgentConfig N d := fun _ _ ↦ (-s) • unitVec hd
        let W : ℝ → AgentConfig N d := fun _ _ ↦ 0
        have hL : IsBoundedLeaderAcc fL Cl :=
          (isBoundedLeaderAcc_iff fL Cl).mpr ⟨hCl, fun _ _ ↦ by
            simpa [fL, norm_smul_unitVec hd hc0] using hcle⟩
        obtain ⟨t₁, _, huse⟩ := hball s hs
        have hbd := (huse fL X W hL (stationary_movingFrameSolution N hd P hs heq)
          (fun _ ↦ ⟨(norm_neg_smul_unitVec hd hs).le, by simpa [W]⟩)
          t₁ le_rfl ⟨0, hN⟩).1
        dsimp [X] at hbd
        rwa [norm_neg_smul_unitVec hd hs] at hbd
    refine ⟨hstat_ball P.hr0 le_rfl hCl (by rw [hGen_of_le P le_rfl, zero_mul, mul_zero]),
      fun hCl_pos hcont ↦ ?_⟩
    obtain ⟨s_eq, hs_gt, hs_eq⟩ := exists_equilibrium_gt_r0 hd hal hCl_pos hcont
    exact lt_of_lt_of_le hs_gt
      (hstat_ball (lt_of_le_of_lt P.hr0 hs_gt).le hCl_pos.le le_rfl hs_eq)

/-- Counterexample to Assumption 3: a genuine
`HasSmoothGeneratingFuncs` system (`N = 2, d = 2`, `P.α, P.β > 0`) satisfying Assumptions 1, 2,
and the literal Assumption 3 inequality in the underdamped regime (`4 (Kp / M) > 5 (Kv / M)^2`),
together with a `C^1` virtual leader and moving-frame solution that never stabilizes inside
`‖X t i‖ ≤ P.r0`. -/
theorem counterexample_assmp3_spatial_stabilization :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl : ℝ) (ql vl fL : ℝ → AgentVec 2)
      (X W : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧
      IsVirtualLeader ql vl fL ∧ IsBoundedLeaderAcc fL Cl ∧
      HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      4 * (Kp / P.M) > 5 * (Kv / P.M) ^ 2 ∧
      (2 * (Kv / P.M)) / ((Kp / P.M) * Real.sqrt |(Kv / P.M) ^ 2 - 4 * (Kp / P.M)|) *
        C2Paper 2 P Cp Kv Cv Cl < P.r0 ∧
      IsMovingFrameSolution P fL X W ∧
      ∀ t₁ ≥ 0, ¬ HasSpatialStabilization P X t₁ := by
  let P : FlockingParams :=
    { M := 1, hM := zero_lt_one, A := 1 / 100, hA := by norm_num
      rC := 1, hrC := zero_lt_one, wC := hermiteBump 1
      hwC_nonneg := fun s _ ↦ hermiteBump_nonneg 1 s
      hwC_le_one := fun s _ ↦ hermiteBump_le_one 1 s
      hwC_anti := hermiteBump_antitoneOn zero_lt_one
      hwC_c1 := hermiteBump_contDiff zero_lt_one
      hwC_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge zero_lt_one hs
      B := 1 / 100, hB := by norm_num, rD := 1, hrD := zero_lt_one
      wD := hermiteBump 1, hwD_nonneg := fun s _ ↦ hermiteBump_nonneg 1 s
      hwD_le_one := fun s _ ↦ hermiteBump_le_one 1 s
      hwD_anti := hermiteBump_antitoneOn zero_lt_one
      hwD_c1 := hermiteBump_contDiff zero_lt_one
      hwD_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge zero_lt_one hs
      α := 100, hα := by norm_num, r0 := 10, hr0 := by norm_num
      k := fun s ↦ s * (1 - hermiteBump 1 (s - 10))
      hk_pos := fun s hs ↦ mul_pos (by linarith) (sub_pos.mpr (hermiteBump_one_lt_one hs))
      hk_mono := strictMonoOn_shiftedBump_k 10 (by norm_num)
      β := 1, hβ := zero_le_one, v0 := 0, hv0 := le_rfl
      p := fun s ↦ s ^ 3 / (1 + s ^ 2), hp_pos := fun _ hs ↦ by positivity
      hp_mono := strictMonoOn_unitRational }
  have hsmooth : HasSmoothGeneratingFuncs P := by
    rw [hasSmoothGeneratingFuncs_iff]
    refine ⟨(contDiff_hGen_shiftedBump P rfl).contDiffOn, ?_⟩
    have hg_eq : gGen P = fun s ↦ if s ≤ 0 then 0 else s ^ 3 / (1 + s ^ 2) / s := by
      ext s; rw [gGen_def]
      change (if s ≤ 0 then 0 else 1 * (s ^ 3 / (1 + s ^ 2) / s)) = _
      split_ifs <;> simp
    rw [hg_eq]; exact contDiff_smoothUnitRationalGen.contDiffOn
  have hal_pos : IsApproxLinear (posAlignmentForce (d := 2) P) (-100) 1100 := by
    have hPα : P.α = 100 := rfl
    have hPr0 : P.r0 = 10 := rfl
    rw [show (-100 : ℝ) = -P.α by rw [hPα],
      show (1100 : ℝ) = P.α * (P.r0 + 1) by rw [hPα, hPr0]; norm_num]
    exact isApproxLinear_pos_shiftedBump (d := 2) P (by norm_num [P]) rfl
  have hal : HasApproxLinearForces P 2 100 1100 1 (1 / 2) := by
    rw [hasApproxLinearForces_iff]
    refine ⟨by norm_num, zero_lt_one, hal_pos, ?_⟩
    rw [isApproxLinear_iff]
    refine ⟨by norm_num, by norm_num, fun y ↦ ?_⟩
    have hv_eq : velAlignmentForce P y = -(‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) • y := by
      by_cases hy : y = 0
      · subst hy; simp [velAlignmentForce_def]
      · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        rw [velAlignmentForce_def, gGen_of_gt P hpos]
        change -(1 * (‖y‖ ^ 3 / (1 + ‖y‖ ^ 2) / ‖y‖)) • y = _
        congr 2; field_simp [hpos.ne']
    have hden : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hsub : velAlignmentForce P y - (-1 : ℝ) • y = (1 / (1 + ‖y‖ ^ 2)) • y := by
      rw [hv_eq, neg_smul, neg_smul, sub_neg_eq_add, ← neg_smul, ← add_smul]
      congr 1; field_simp [hden.ne']; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : 2 * ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖y‖)]
    calc 1 / (1 + ‖y‖ ^ 2) * ‖y‖ = ‖y‖ / (1 + ‖y‖ ^ 2) := by ring
      _ ≤ 1 / 2 := (div_le_div_iff₀ hden two_pos).mpr (by linarith)
  let Cl : ℝ := 1 / 10
  have hPM : P.M = 1 := rfl
  have hC1_le : C1Const 2 P.M 1100 (1 / 2) Cl ≤ 1600 := by
    rw [C1Const_def, hPM]
    have hsq2 : Real.sqrt 2 < 142 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hC2_le : C2Paper 2 P 1100 1 (1 / 2) Cl ≤ 1700 := by
    rw [C2Paper_def]
    have hsq2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hinv2 : (Real.sqrt (2 : ℝ))⁻¹ ≤ 1 := by
      rw [← Real.sqrt_inv]; exact Real.sqrt_le_one.mpr (by norm_num)
    have h1 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
    have h2 : ((2 ^ 2 - 2 : ℕ) : ℝ) = 2 := by norm_num
    change 1⁻¹ * (Real.sqrt ((2 - 1 : ℕ) : ℝ) * (1 / 100) * 1 +
      Real.sqrt ((2 ^ 2 - 2 : ℕ) : ℝ) * (1 / 100) * (C1Const 2 P.M 1100 (1 / 2) Cl / 1) +
      (Real.sqrt (2 : ℝ))⁻¹ * C1Const 2 P.M 1100 (1 / 2) Cl) ≤ 1700
    rw [h1, h2, Real.sqrt_one]
    nlinarith [mul_le_mul_of_nonneg_left hC1_le (Real.sqrt_nonneg 2),
      mul_le_mul_of_nonneg_left hC1_le (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hAssmp3 : (2 * (1 / P.M)) /
      ((100 / P.M) * Real.sqrt |(1 / P.M) ^ 2 - 4 * (100 / P.M)|) *
      C2Paper 2 P 1100 1 (1 / 2) Cl < P.r0 := by
    have h399 : (19 : ℝ) < Real.sqrt |(1 / P.M) ^ 2 - 4 * (100 / P.M)| := by
      rw [show |(1 / P.M) ^ 2 - 4 * (100 / P.M)| = 399 by rw [hPM]; norm_num,
        Real.lt_sqrt (by norm_num)]; norm_num
    have hfac : (2 * (1 / P.M)) /
        ((100 / P.M) * Real.sqrt |(1 / P.M) ^ 2 - 4 * (100 / P.M)|) < 2 / 1900 := by
      rw [hPM] at h399 ⊢
      simpa using div_lt_div_of_pos_left two_pos (by positivity)
        (by nlinarith [h399] : 1900 < 100 * Real.sqrt |(1 / (1 : ℝ)) ^ 2 - 4 * (100 / (1 : ℝ))|)
    have hC2_nn : 0 ≤ C2Paper 2 P 1100 1 (1 / 2) Cl := by rw [C2Paper_def, C1Const_def]; positivity
    calc (2 * (1 / P.M)) / ((100 / P.M) * Real.sqrt |(1 / P.M) ^ 2 - 4 * (100 / P.M)|) *
          C2Paper 2 P 1100 1 (1 / 2) Cl
        ≤ (2 / 1900) * 1700 := mul_le_mul hfac.le hC2_le hC2_nn (by norm_num)
      _ < P.r0 := by change (2 / 1900) * 1700 < 10; norm_num
  have hd2 : (0 : ℕ) < 2 := by norm_num
  obtain ⟨s_eq, hs_gt, hs_eq⟩ := exists_equilibrium_gt_r0 hd2 hal (by norm_num : (0 : ℝ) < Cl)
    (continuous_hGen_of_continuousOn ((hasSmoothGeneratingFuncs_iff P).mp hsmooth).1.continuousOn)
  have hs_pos : 0 < s_eq := lt_of_le_of_lt P.hr0 hs_gt
  let fL : ℝ → AgentVec 2 := fun _ ↦ Cl • unitVec hd2
  let vl : ℝ → AgentVec 2 := fun t ↦ (t * Cl) • unitVec hd2
  let ql : ℝ → AgentVec 2 := fun t ↦ (t ^ 2 / 2 * Cl) • unitVec hd2
  let X : ℝ → AgentConfig 2 2 := fun _ _ ↦ (-s_eq) • unitVec hd2
  let W : ℝ → AgentConfig 2 2 := fun _ _ ↦ 0
  have hL : IsVirtualLeader ql vl fL := by
    refine (isVirtualLeader_iff ql vl fL).mpr ⟨contDiff_const, fun t _ ↦ ⟨?_, ?_⟩⟩
    · exact ((((hasDerivAt_pow 2 t).div_const 2).mul_const Cl).smul_const
        (unitVec hd2)).congr_deriv (by congr 1; ring)
    · exact (((hasDerivAt_id' t).mul_const Cl).smul_const (unitVec hd2)).congr_deriv
        (by congr 1; ring)
  have hfL : IsBoundedLeaderAcc fL Cl :=
    (isBoundedLeaderAcc_iff fL Cl).mpr ⟨by norm_num, fun _ _ ↦ by
      simp [fL, norm_smul_unitVec hd2 (by norm_num : 0 ≤ Cl)]⟩
  refine ⟨P, 100, 1100, 1, 1 / 2, Cl, ql, vl, fL, X, W, by norm_num [P], by norm_num [P],
    hsmooth, hL, hfL, hal, by norm_num [P], hAssmp3,
    stationary_movingFrameSolution 2 hd2 P hs_pos.le hs_eq, fun t₁ _ hstab ↦ ?_⟩
  have hle := ((hasSpatialStabilization_iff P X t₁).mp hstab).2 t₁ le_rfl 0
  rw [show ‖X t₁ 0‖ = s_eq from norm_neg_smul_unitVec hd2 hs_pos.le] at hle
  linarith

/-! ### 3. Piecewise C¹ weight and shared y(t) = 2 - (1 + t)⁻¹ counterexample construction -/

private noncomputable def wCPiecewise (s : ℝ) : ℝ :=
  if s ≤ 0 then 1
  else if s ≤ 2 then 1 - s ^ 2 / 4 + s ^ 3 / 16
  else if s < 4 then (4 - s) ^ 2 * (s - 1) / (4 * s)
  else 0

private noncomputable def wCPiecewiseDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ 2 then -s / 2 + 3 * s ^ 2 / 16
  else if s < 4 then (s - 4) * (2 * s ^ 2 - s - 4) / (4 * s ^ 2)
  else 0

private lemma hasDerivAt_wCPiecewise (s : ℝ) :
    HasDerivAt wCPiecewise (wCPiecewiseDeriv s) s := by
  have hp1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 4 + t ^ 3 / 16)
      (-x / 2 + 3 * x ^ 2 / 16) x := fun x ↦
    (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 4)).add
      ((hasDerivAt_pow 3 x).div_const 16)).congr_deriv (by ring)
  have hp2 : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun t : ℝ ↦ (4 - t) ^ 2 * (t - 1) / (4 * t))
      ((x - 4) * (2 * x ^ 2 - x - 4) / (4 * x ^ 2)) x := fun x hx ↦ by
    have hrew : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4 - 9 * t / 4 + 6 - 4 * t⁻¹)
        (x / 2 - 9 / 4 + 4 / x ^ 2) x := by
      have hinv := (hasDerivAt_inv hx).const_mul (4 : ℝ)
      have h1 := ((hasDerivAt_pow 2 x).div_const 4).sub
        (((hasDerivAt_id' x).const_mul 9).div_const 4)
      refine ((h1.add_const 6).sub hinv).congr_deriv ?_
      field_simp [hx]; ring
    refine (hrew.congr_of_eventuallyEq ?_).congr_deriv (by field_simp [hx]; ring)
    filter_upwards [eventually_ne_nhds hx] with t ht
    field_simp [ht]; ring
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [show wCPiecewiseDeriv s = 0 by simp [wCPiecewiseDeriv, hs0.le]]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs0] with x hx; simp [wCPiecewise, hx.le]
  · rw [show wCPiecewiseDeriv 0 = 0 by simp [wCPiecewiseDeriv]]
    refine hasDerivAt_of_Iic_Ici_local
      ((hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (1 : ℝ)).congr
        (fun x hx ↦ by simp [wCPiecewise, mem_Iic.mp hx]) (by simp [wCPiecewise])) ?_
    have hright := ((hp1 0).congr_deriv
      (by ring : -(0 : ℝ) / 2 + 3 * 0 ^ 2 / 16 = 0)).hasDerivWithinAt (s := Ici 0)
    refine hright.congr_of_eventuallyEq ?_ (by simp [wCPiecewise])
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
      self_mem_nhdsWithin] with x hx2 hx0
    rcases eq_or_lt_of_le (mem_Ici.mp hx0) with rfl | hx_pos
    · simp [wCPiecewise]
    · simp [wCPiecewise, not_le.mpr hx_pos, hx2.le]
  · rcases lt_trichotomy s 2 with hs2 | rfl | hs2
    · rw [show wCPiecewiseDeriv s = -s / 2 + 3 * s ^ 2 / 16 by
        simp [wCPiecewiseDeriv, not_le.mpr hs0, hs2.le]]
      refine (hp1 s).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs0, gt_mem_nhds hs2] with x hx0 hx2
      simp [wCPiecewise, not_le.mpr hx0, hx2.le]
    · rw [show wCPiecewiseDeriv 2 = -1 / 4 by simp [wCPiecewiseDeriv]; norm_num]
      have hw2 : wCPiecewise 2 = 1 / 2 := by simp [wCPiecewise]; norm_num
      have hleft := ((hp1 2).congr_deriv
        (by ring : -(2 : ℝ) / 2 + 3 * 2 ^ 2 / 16 = -1 / 4)).hasDerivWithinAt (s := Iic 2)
      have hleft' : HasDerivWithinAt wCPiecewise (-1 / 4) (Iic 2) 2 := by
        refine hleft.congr_of_eventuallyEq ?_ (by rw [hw2]; norm_num)
        filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
          self_mem_nhdsWithin] with x hx0 hx2
        simp [wCPiecewise, not_le.mpr hx0, mem_Iic.mp hx2]
      have hright := ((hp2 2 two_ne_zero).congr_deriv
        (by norm_num : ((2 : ℝ) - 4) * (2 * 2 ^ 2 - 2 - 4) / (4 * 2 ^ 2) = -1 / 4)
        ).hasDerivWithinAt (s := Ici 2)
      have hright' : HasDerivWithinAt wCPiecewise (-1 / 4) (Ici 2) 2 := by
        refine hright.congr_of_eventuallyEq ?_ (by rw [hw2]; norm_num)
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (2 : ℝ) < 4)),
          self_mem_nhdsWithin] with x hx4 hx2
        rcases eq_or_lt_of_le (mem_Ici.mp hx2) with rfl | hx_gt
        · rw [hw2]; norm_num
        · simp [wCPiecewise, not_le.mpr (lt_trans (by norm_num : (0 : ℝ) < 2) hx_gt),
            not_le.mpr hx_gt, hx4]
      exact hasDerivAt_of_Iic_Ici_local hleft' hright'
    · rcases lt_trichotomy s 4 with hs4 | rfl | hs4
      · rw [show wCPiecewiseDeriv s = (s - 4) * (2 * s ^ 2 - s - 4) / (4 * s ^ 2) by
          simp [wCPiecewiseDeriv, not_le.mpr hs0, not_le.mpr hs2, hs4]]
        refine (hp2 s (by linarith)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds hs2, gt_mem_nhds hs4] with x hx2 hx4
        simp [wCPiecewise, not_le.mpr (lt_trans (by norm_num : (0 : ℝ) < 2) hx2),
          not_le.mpr hx2, hx4]
      · rw [show wCPiecewiseDeriv 4 = 0 by simp [wCPiecewiseDeriv]; norm_num]
        have hw4 : wCPiecewise 4 = 0 := by simp [wCPiecewise]; norm_num
        have hleft := ((hp2 4 (by norm_num)).congr_deriv
          (by norm_num : ((4 : ℝ) - 4) * (2 * 4 ^ 2 - 4 - 4) / (4 * 4 ^ 2) = 0)).hasDerivWithinAt
          (s := Iic 4)
        have hleft' : HasDerivWithinAt wCPiecewise 0 (Iic 4) 4 := by
          refine hleft.congr_of_eventuallyEq ?_ (by rw [hw4]; norm_num)
          filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (2 : ℝ) < 4)),
            self_mem_nhdsWithin] with x hx2 hx4
          rcases eq_or_lt_of_le (mem_Iic.mp hx4) with rfl | hx_lt
          · rw [hw4]; norm_num
          · simp [wCPiecewise, not_le.mpr (lt_trans (by norm_num : (0 : ℝ) < 2) hx2),
              not_le.mpr hx2, hx_lt]
        have hright := (hasDerivWithinAt_const (4 : ℝ) (Ici (4 : ℝ)) (0 : ℝ)).congr
          (fun x hx ↦ by
            have hx4 : 4 ≤ x := mem_Ici.mp hx
            simp [wCPiecewise, not_le.mpr (by linarith : (0 : ℝ) < x),
              not_le.mpr (by linarith : (2 : ℝ) < x), not_lt.mpr hx4])
          hw4
        exact hasDerivAt_of_Iic_Ici_local hleft' hright
      · rw [show wCPiecewiseDeriv s = 0 by
          simp [wCPiecewiseDeriv, not_le.mpr hs0, not_le.mpr hs2, not_lt.mpr hs4.le]]
        refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds hs4] with x hx
        simp [wCPiecewise, not_le.mpr (by linarith : (0 : ℝ) < x),
          not_le.mpr (by linarith : (2 : ℝ) < x), not_lt.mpr hx.le]

private lemma contDiff_wCPiecewise : ContDiff ℝ 1 wCPiecewise := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_wCPiecewise s).differentiableAt, ?_⟩
  rw [show deriv wCPiecewise = wCPiecewiseDeriv from
    funext fun s ↦ (hasDerivAt_wCPiecewise s).deriv]
  let frat : ℝ → ℝ := fun s ↦ (s - 4) * (2 * s ^ 2 - s - 4) / (4 * (max s 2) ^ 2)
  let d2 : ℝ → ℝ := fun s ↦ if 4 ≤ s then 0 else frat s
  let d1 : ℝ → ℝ := fun s ↦ if s ≤ 2 then -s / 2 + 3 * s ^ 2 / 16 else d2 s
  let d0 : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else d1 s
  have hfrat_cont : Continuous frat :=
    (((continuous_id.sub continuous_const).mul
      (((continuous_const.mul (continuous_id.pow 2)).sub continuous_id).sub
        continuous_const)).div
      (continuous_const.mul ((continuous_id.max continuous_const).pow 2))
      fun x ↦ by have : 2 ≤ max x 2 := le_max_right x 2; positivity)
  have hd2_cont : Continuous d2 :=
    continuous_if_le continuous_const continuous_id continuousOn_const hfrat_cont.continuousOn
      fun x hx ↦ by subst hx; simp [frat]
  have hd1_cont : Continuous d1 :=
    continuous_if_le continuous_id continuous_const
      ((continuous_id.neg.div_const 2).add
        ((continuous_const.mul (continuous_id.pow 2)).div_const 16)).continuousOn
      hd2_cont.continuousOn fun x hx ↦ by
        subst hx; simp [d2, frat, show ¬ (4 : ℝ) ≤ 2 by norm_num]; norm_num
  have hd0_cont : Continuous d0 :=
    continuous_if_le continuous_id continuous_const continuousOn_const hd1_cont.continuousOn
      fun x hx ↦ by subst hx; simp [d1]
  have heq : wCPiecewiseDeriv = d0 := by
    ext s
    by_cases h0 : s ≤ 0
    · simp [wCPiecewiseDeriv, d0, h0]
    · by_cases h2 : s ≤ 2
      · simp [wCPiecewiseDeriv, d0, d1, h0, h2]
      · by_cases h4 : s < 4
        · have hn4 : ¬ (4 ≤ s) := not_le.mpr h4
          have hmax : max s 2 = s := max_eq_left (lt_of_not_ge h2).le
          simp [wCPiecewiseDeriv, d0, d1, d2, frat, h0, h2, h4, hn4, hmax]
        · have hle4 : 4 ≤ s := le_of_not_gt h4
          simp [wCPiecewiseDeriv, d0, d1, d2, h0, h2, h4, hle4]
  rwa [heq]

private lemma antitone_wCPiecewise : Antitone wCPiecewise := by
  refine antitone_of_deriv_nonpos (fun s ↦ (hasDerivAt_wCPiecewise s).differentiableAt) fun s ↦ ?_
  rw [(hasDerivAt_wCPiecewise s).deriv]
  simp only [wCPiecewiseDeriv]
  split_ifs with h0 h2 h4
  · exact le_rfl
  · push Not at h0
    have : 3 * s ^ 2 ≤ 8 * s := by nlinarith
    linarith
  · push Not at h0 h2
    have hpoly : 0 ≤ 2 * s ^ 2 - s - 4 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpoly)
      (by positivity)
  · exact le_rfl

private lemma wCPiecewise_nonneg (s : ℝ) : 0 ≤ wCPiecewise s := by
  rcases le_or_gt s 4 with hle | hgt
  · have hw4 : wCPiecewise 4 = 0 := by simp [wCPiecewise]; norm_num
    linarith [antitone_wCPiecewise hle]
  · simp [wCPiecewise, not_le.mpr (lt_trans (by norm_num : (0 : ℝ) < 4) hgt),
      not_le.mpr (lt_trans (by norm_num : (2 : ℝ) < 4) hgt), not_lt.mpr hgt.le]

private lemma wCPiecewise_le_one (s : ℝ) : wCPiecewise s ≤ 1 := by
  rcases le_or_gt s 0 with hle | hgt
  · simp [wCPiecewise, hle]
  · have h := antitone_wCPiecewise hgt.le
    simpa [wCPiecewise] using h

private lemma wCPiecewise_supp {s : ℝ} (hs : 4 ≤ s) : wCPiecewise s = 0 := by
  simp [wCPiecewise, not_le.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hs),
    not_le.mpr (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 4) hs), not_lt.mpr hs]

private noncomputable def yDecay (t : ℝ) : ℝ := 2 - (1 + t)⁻¹
private noncomputable def yDecay' (t : ℝ) : ℝ := (1 + t)⁻¹ ^ 2
private noncomputable def yDecay'' (t : ℝ) : ℝ := -2 * (1 + t)⁻¹ ^ 3

private lemma wCPiecewise_two_yDecay_eq {t : ℝ} (ht : 0 ≤ t) :
    wCPiecewise (2 * yDecay t) * (2 * yDecay t) = 3 * (1 + t)⁻¹ ^ 2 - 2 * (1 + t)⁻¹ ^ 3 := by
  have h1t : 1 ≤ 1 + t := by linarith
  have hinv_le1 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1t
  have hinv_pos : 0 < (1 + t)⁻¹ := inv_pos.mpr (by linarith)
  have hy_ge : 1 ≤ yDecay t := by simp only [yDecay]; linarith
  have hy_lt : yDecay t < 2 := by simp only [yDecay]; linarith
  have h0 : ¬ (2 * yDecay t ≤ 0) := by linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hy1 : yDecay 0 = 1 := by simp [yDecay]; norm_num
    rw [hy1, mul_one]; simp [wCPiecewise]; norm_num
  · have h1t_gt : 1 < 1 + t := by linarith
    have hinv_lt1 : (1 + t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1t_gt
    have hy_gt : 1 < yDecay t := by simp only [yDecay]; linarith
    have h2 : ¬ (2 * yDecay t ≤ 2) := by linarith
    have h4 : 2 * yDecay t < 4 := by linarith
    rw [wCPiecewise, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_left_iff.mpr (fun h ↦ absurd h4 h)]
    have hy_ne : yDecay t ≠ 0 := by linarith
    have hsub1 : 4 - 2 * yDecay t = 2 * (1 + t)⁻¹ := by simp only [yDecay]; ring
    have hsub2 : 2 * yDecay t - 1 = 3 - 2 * (1 + t)⁻¹ := by simp only [yDecay]; ring
    calc (4 - 2 * yDecay t) ^ 2 * (2 * yDecay t - 1) / (4 * (2 * yDecay t)) * (2 * yDecay t)
        = (4 - 2 * yDecay t) ^ 2 * (2 * yDecay t - 1) / 4 := by field_simp [hy_ne]
      _ = (2 * (1 + t)⁻¹) ^ 2 * (3 - 2 * (1 + t)⁻¹) / 4 := by rw [hsub1, hsub2]
      _ = 3 * (1 + t)⁻¹ ^ 2 - 2 * (1 + t)⁻¹ ^ 3 := by ring

private lemma hasDerivAt_yDecay {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt yDecay (yDecay' t) t ∧ HasDerivAt yDecay' (yDecay'' t) t := by
  have hne : 1 + t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 t := (hasDerivAt_id' t).const_add 1
  have hinv : HasDerivAt (fun τ : ℝ ↦ (1 + τ)⁻¹) (-((1 + t)⁻¹ ^ 2)) t :=
    (h1.inv hne).congr_deriv (by rw [inv_pow, neg_div, one_div])
  refine ⟨((hasDerivAt_const t (2 : ℝ)).sub hinv).congr_deriv (by simp [yDecay']), ?_⟩
  rw [show yDecay' = fun τ : ℝ ↦ (1 + τ)⁻¹ ^ 2 from rfl]
  exact (hinv.pow 2).congr_deriv (by simp [yDecay'']; field_simp [hne])

private lemma yDecay_ode_data (P : FlockingParams) (hPM : P.M = 1) (hPA : P.A = 1)
    (hPrD : P.rD = 1) (hPwC : P.wC = wCPiecewise)
    (Xhat What : ℝ → AgentConfig 2 2)
    (hXhat : Xhat = fun t ↦ ![yDecay t • unitVec (by decide : 0 < 2),
      (-yDecay t) • unitVec (by decide : 0 < 2)])
    (hWhat : What = fun t ↦ ![yDecay' t • unitVec (by decide : 0 < 2),
      (-yDecay' t) • unitVec (by decide : 0 < 2)]) :
    (∀ t ≥ 0, ∑ i : Fin 2, What t i = 0) ∧
    IsReducedRelCenterSolution P 3 Xhat What 0 ∧
    (∀ t ≥ 0, ∀ i : Fin 2, ‖Xhat t i‖ < 2) := by
  let e1 : AgentVec 2 := unitVec (by decide : 0 < 2)
  have hd2 : (0 : ℕ) < 2 := by decide
  have hsum : ∀ t ≥ 0, ∑ i : Fin 2, What t i = 0 := fun t _ ↦ by
    rw [hWhat, Fin.sum_univ_two]; simp [neg_smul]
  have hbd : ∀ t ≥ 0, ∀ i : Fin 2, ‖Xhat t i‖ < 2 := fun t ht i ↦ by
    have h1t : 1 ≤ 1 + t := by linarith
    have hinv_le1 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1t
    have hinv_pos : 0 < (1 + t)⁻¹ := inv_pos.mpr (by linarith)
    have hy_nn : 0 ≤ yDecay t := by simp only [yDecay]; linarith
    have hy_lt : yDecay t < 2 := by simp only [yDecay]; linarith
    rw [hXhat]
    fin_cases i <;> dsimp
    · rwa [norm_smul_unitVec hd2 hy_nn]
    · rwa [norm_neg_smul_unitVec hd2 hy_nn]
  have hode : IsReducedRelCenterSolution P 3 Xhat What 0 := by
    rw [isReducedRelCenterSolution_iff]
    intro t ht i
    have h1t : 1 ≤ 1 + t := by linarith
    have hinv_le1 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1t
    have hinv_pos : 0 < (1 + t)⁻¹ := inv_pos.mpr (by linarith)
    have hy_ge1 : 1 ≤ yDecay t := by simp only [yDecay]; linarith
    have hdiff_vec0 : Xhat t 0 - Xhat t 1 = (2 * yDecay t) • e1 := by
      rw [hXhat]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; ring
    have hdiff_norm : ‖Xhat t 0 - Xhat t 1‖ = 2 * yDecay t := by
      rw [hdiff_vec0, norm_smul_unitVec hd2 (by linarith)]
    have hd_van : ∀ j : Fin 2, dissipativeForce P (Xhat t) (What t) j = 0 := fun j ↦ by
      rw [dissipativeForce_def]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_ne : m ≠ j := Finset.ne_of_mem_erase hm
      rw [pairDissipativeForce_def]
      have hwD0 : P.wD ‖Xhat t j - Xhat t m‖ = 0 := by
        refine P.hwD_supp _ ?_
        rw [hPrD]
        fin_cases j <;> fin_cases m <;> dsimp at hm_ne ⊢
        · exact absurd rfl hm_ne
        · rw [hdiff_norm]; linarith
        · rw [norm_sub_rev, hdiff_norm]; linarith
        · exact absurd rfl hm_ne
      rw [hwD0, mul_zero, neg_zero, zero_smul]
    have hc0 : conservativeForce P (Xhat t) 0 = (yDecay'' t + 3 * yDecay' t) • e1 := by
      rw [conservativeForce_def]
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton, pairConservativeForce_def, hdiff_norm, hdiff_vec0,
        hPA, hPwC, one_mul, smul_smul, wCPiecewise_two_yDecay_eq ht]
      congr 1; simp only [yDecay', yDecay'']; ring
    have hc1 : conservativeForce P (Xhat t) 1 = -(yDecay'' t + 3 * yDecay' t) • e1 := by
      rw [conservativeForce_def]
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [herase, Finset.sum_singleton, pairConservativeForce_skew]
      have h0eq : pairConservativeForce P (Xhat t 0) (Xhat t 1) =
          conservativeForce P (Xhat t) 0 := by
        rw [conservativeForce_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
          Finset.sum_singleton]
      rw [h0eq, hc0, neg_smul]
    obtain ⟨hd1, hd2'⟩ := hasDerivAt_yDecay ht
    have hW0 : What t 0 = yDecay' t • e1 := by rw [hWhat]; rfl
    have hW1 : What t 1 = (-yDecay' t) • e1 := by rw [hWhat]; rfl
    fin_cases i <;> dsimp
    · refine ⟨?_, ?_⟩
      · have hfn : (fun τ ↦ Xhat τ 0) = fun τ ↦ yDecay τ • e1 := by ext τ; rw [hXhat]; rfl
        rw [hfn, hW0]; exact hd1.smul_const e1
      · have hfn : (fun τ ↦ What τ 0) = fun τ ↦ yDecay' τ • e1 := by ext τ; rw [hWhat]; rfl
        rw [hfn, hd_van 0, hc0, hPM, inv_one, one_smul, hW0]
        refine (hd2'.smul_const e1).congr_deriv ?_
        module
    · refine ⟨?_, ?_⟩
      · have hfn : (fun τ ↦ Xhat τ 1) = fun τ ↦ (-yDecay τ) • e1 := by ext τ; rw [hXhat]; rfl
        rw [hfn, hW1]; exact hd1.neg.smul_const e1
      · have hfn : (fun τ ↦ What τ 1) = fun τ ↦ (-yDecay' τ) • e1 := by ext τ; rw [hWhat]; rfl
        rw [hfn, hd_van 1, hc1, hPM, inv_one, one_smul, hW1]
        refine (hd2'.neg.smul_const e1).congr_deriv ?_
        module
  exact ⟨hsum, hode, hbd⟩

private lemma reduced_yDecay_at_zero_and_four (What : ℝ → AgentConfig 2 2)
    (hWhat : What = fun t ↦ ![yDecay' t • unitVec (by decide : 0 < 2),
      (-yDecay' t) • unitVec (by decide : 0 < 2)]) :
    Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) = Real.sqrt 2 ∧
    ‖What 4 0‖ = 1 / 25 ∧
    Real.sqrt (∑ i : Fin 2, ‖What 4 i‖ ^ 2) = Real.sqrt 2 / 25 ∧
    Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) * Real.exp (-3 * 4) < ‖What 4 0‖ ∧
    Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) * Real.exp (-3 * 4) <
      Real.sqrt (∑ i : Fin 2, ‖What 4 i‖ ^ 2) := by
  have hd2 : (0 : ℕ) < 2 := by decide
  have hy'0 : yDecay' 0 = 1 := by simp [yDecay']
  have hy'4 : yDecay' 4 = 1 / 25 := by simp [yDecay']; norm_num
  have hS0 : Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) = Real.sqrt 2 := by
    rw [hWhat, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hy'0,
      norm_smul_unitVec hd2 zero_le_one, norm_neg_smul_unitVec hd2 zero_le_one]
    norm_num
  have hW40 : ‖What 4 0‖ = 1 / 25 := by
    rw [hWhat]; simp only [Matrix.cons_val_zero, hy'4]; exact norm_smul_unitVec hd2 (by norm_num)
  have hS4 : Real.sqrt (∑ i : Fin 2, ‖What 4 i‖ ^ 2) = Real.sqrt 2 / 25 := by
    rw [hWhat, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hy'4,
      norm_smul_unitVec hd2 (by norm_num : (0 : ℝ) ≤ 1 / 25),
      norm_neg_smul_unitVec hd2 (by norm_num : (0 : ℝ) ≤ 1 / 25)]
    rw [show (1 / 25 : ℝ) ^ 2 + (1 / 25 : ℝ) ^ 2 = 2 * (1 / 25 : ℝ) ^ 2 by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq (by norm_num)]
    ring
  have hexp6 : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have hexp12 : (49 : ℝ) ≤ Real.exp 12 := by
    have hsq : Real.exp 6 * Real.exp 6 = Real.exp 12 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hexp_neg12 : Real.exp (-3 * 4) ≤ 1 / 49 := by
    rw [show (-3 * 4 : ℝ) = -(12 : ℝ) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlt1 : Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) * Real.exp (-3 * 4) < ‖What 4 0‖ := by
    rw [hS0, hW40]
    calc Real.sqrt 2 * Real.exp (-3 * 4)
        < (3 / 2) * Real.exp (-3 * 4) := mul_lt_mul_of_pos_right hsq2_lt (Real.exp_pos _)
      _ ≤ (3 / 2) * (1 / 49) := mul_le_mul_of_nonneg_left hexp_neg12 (by norm_num)
      _ < 1 / 25 := by norm_num
  have hlt2 : Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) * Real.exp (-3 * 4) <
      Real.sqrt (∑ i : Fin 2, ‖What 4 i‖ ^ 2) := by
    rw [hS0, hS4]
    have hle : Real.sqrt 2 * Real.exp (-3 * 4) ≤ Real.sqrt 2 * (1 / 49) :=
      mul_le_mul_of_nonneg_left hexp_neg12 (Real.sqrt_nonneg _)
    have hlt : Real.sqrt 2 * (1 / 49) < Real.sqrt 2 / 25 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hS0, hW40, hS4, hlt1, hlt2⟩

/-! ### 4. Counterexamples to Lemma 5, Theorem 5, and Corollary 2 -/

/-- Counterexample to Lemma 5:
a `HasSmoothGeneratingFuncs` system (`N = 2, d = 2`, `M = 1, A = 1, rC = 4, α = 1, β = 3`,
`Kv = 3`) and a solution of the homogeneous reduced relative-to-CoM system whose relative
velocities violate the
exponential decay bound at `t = 4` because repulsive potential energy converts to kinetic
energy. -/
theorem counterexample_lemma5_hat_reduced_decay :
    ∃ (P : FlockingParams) (Kv : ℝ) (Xhat What : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ 0 < Kv ∧ HasSmoothGeneratingFuncs P ∧
      IsReducedRelCenterSolution P Kv Xhat What 0 ∧
      (∀ t ≥ 0, ∑ i : Fin 2, What t i = 0) ∧
      Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) * Real.exp (-(Kv / P.M) * (4 - 0)) <
        ‖What 4 0‖ ∧
      Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) * Real.exp (-(Kv / P.M) * (4 - 0)) <
        Real.sqrt (∑ i : Fin 2, ‖What 4 i‖ ^ 2) := by
  let P : FlockingParams :=
    { M := 1, hM := zero_lt_one, A := 1, hA := zero_lt_one, rC := 4, hrC := by norm_num
      wC := wCPiecewise, hwC_nonneg := fun s _ ↦ wCPiecewise_nonneg s
      hwC_le_one := fun s _ ↦ wCPiecewise_le_one s
      hwC_anti := antitone_wCPiecewise.antitoneOn (Ici 0), hwC_c1 := contDiff_wCPiecewise
      hwC_supp := fun _ hs ↦ wCPiecewise_supp hs
      B := 1, hB := zero_lt_one, rD := 1, hrD := zero_lt_one
      wD := hermiteBump 1, hwD_nonneg := fun s _ ↦ hermiteBump_nonneg 1 s
      hwD_le_one := fun s _ ↦ hermiteBump_le_one 1 s
      hwD_anti := hermiteBump_antitoneOn zero_lt_one
      hwD_c1 := hermiteBump_contDiff zero_lt_one
      hwD_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge zero_lt_one hs
      α := 1, hα := zero_le_one, r0 := 0, hr0 := le_rfl
      k := fun s ↦ s ^ 3 / (1 + s ^ 2), hk_pos := fun _ hs ↦ by positivity
      hk_mono := strictMonoOn_unitRational
      β := 3, hβ := by norm_num, v0 := 0, hv0 := le_rfl
      p := fun s ↦ s ^ 3 / (1 + s ^ 2), hp_pos := fun _ hs ↦ by positivity
      hp_mono := strictMonoOn_unitRational }
  have hsmooth : HasSmoothGeneratingFuncs P := by
    rw [hasSmoothGeneratingFuncs_iff]
    have hh : hGen P = fun s ↦ if s ≤ 0 then 0 else s ^ 3 / (1 + s ^ 2) / s := by
      ext s; rw [hGen_def]
      change (if s ≤ 0 then 0 else 1 * (s ^ 3 / (1 + s ^ 2) / s)) = _
      split_ifs <;> simp
    have hg : gGen P = fun s ↦ 3 * if s ≤ 0 then 0 else s ^ 3 / (1 + s ^ 2) / s := by
      ext s; rw [gGen_def]
      change (if s ≤ 0 then 0 else 3 * (s ^ 3 / (1 + s ^ 2) / s)) = _
      split_ifs <;> simp
    rw [hh, hg]
    exact ⟨contDiff_smoothUnitRationalGen.contDiffOn,
      (contDiff_const.mul contDiff_smoothUnitRationalGen).contDiffOn⟩
  let Xhat : ℝ → AgentConfig 2 2 := fun t ↦ ![yDecay t • unitVec (by decide : 0 < 2),
    (-yDecay t) • unitVec (by decide : 0 < 2)]
  let What : ℝ → AgentConfig 2 2 := fun t ↦ ![yDecay' t • unitVec (by decide : 0 < 2),
    (-yDecay' t) • unitVec (by decide : 0 < 2)]
  obtain ⟨hsum, hode, _⟩ := yDecay_ode_data P rfl rfl rfl rfl Xhat What rfl rfl
  obtain ⟨_, _, _, hlt1, hlt2⟩ := reduced_yDecay_at_zero_and_four What rfl
  refine ⟨P, 3, Xhat, What, zero_lt_one, by norm_num, by norm_num, hsmooth, hode, hsum, ?_, ?_⟩
  · simpa [P] using hlt1
  · simpa [P] using hlt2

private lemma shared_thm5_counterexample_witness :
    ∃ (P : FlockingParams) (fL ql vl : ℝ → AgentVec 2) (Q V : ℝ → AgentConfig 2 2),
      let Xhat : ℝ → AgentConfig 2 2 := fun t ↦ relCenterPos (fun i ↦ Q t i - ql t)
      let What : ℝ → AgentConfig 2 2 := fun t ↦ relCenterVel (fun i ↦ V t i - vl t)
      let wbar : ℝ → AgentVec 2 := fun t ↦ centerOfMassVel (fun i ↦ V t i - vl t)
      P.M = 1 ∧ P.A = 1 ∧ P.rC = 4 ∧ P.B = 1 / 100 ∧ P.r0 = 10 ∧
      0 < P.α ∧ 0 < P.β ∧ ContDiff ℝ 1 (hGen P) ∧ IsVirtualLeader ql vl fL ∧
      IsBoundedLeaderAcc fL 0 ∧ HasApproxLinearForces P 2 100 1100 3 1 ∧
      IsModelSolution P ql vl Q V ∧
      HasSpatialStabilization P (fun t i ↦ Q t i - ql t) 0 ∧
      IsRelCenterPostStabSolution P 3 0 wbar Xhat What ∧
      (∀ t ≥ 0, ∑ i : Fin 2, What t i = 0) ∧
      IsBoundedVelNonlinJacobian P 2 3 0 ∧ 0 < (3 : ℝ) - C3Const 2 0 ∧
      Xhat = (fun t ↦ ![yDecay t • unitVec (by decide : 0 < 2),
        (-yDecay t) • unitVec (by decide : 0 < 2)]) ∧
      What = (fun t ↦ ![yDecay' t • unitVec (by decide : 0 < 2),
        (-yDecay' t) • unitVec (by decide : 0 < 2)]) := by
  let P : FlockingParams := mkShiftedHermiteLinearVelParams 1 1 4 (1 / 100) 1 100 10 3
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) wCPiecewise
    (fun s _ ↦ wCPiecewise_nonneg s) (fun s _ ↦ wCPiecewise_le_one s)
    (antitone_wCPiecewise.antitoneOn (Ici 0))
    contDiff_wCPiecewise (fun _ hs ↦ wCPiecewise_supp hs)
  have hPα : P.α = 100 := rfl
  have hPβ : P.β = 3 := rfl
  have hPr0 : P.r0 = 10 := rfl
  let X0 : ℝ → AgentConfig 2 2 := fun t ↦ ![yDecay t • unitVec (by decide : 0 < 2),
    (-yDecay t) • unitVec (by decide : 0 < 2)]
  let W0 : ℝ → AgentConfig 2 2 := fun t ↦ ![yDecay' t • unitVec (by decide : 0 < 2),
    (-yDecay' t) • unitVec (by decide : 0 < 2)]
  obtain ⟨hsum, hred, hbd⟩ := yDecay_ode_data P rfl rfl rfl rfl X0 W0 rfl rfl
  have hh_cont : ContDiff ℝ 1 (hGen P) := contDiff_hGen_shiftedBump P rfl
  have hL : IsVirtualLeader (0 : ℝ → AgentVec 2) 0 0 := by
    rw [isVirtualLeader_iff]
    exact ⟨contDiff_const, fun t _ ↦ ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩⟩
  have hfL : IsBoundedLeaderAcc (0 : ℝ → AgentVec 2) 0 :=
    (isBoundedLeaderAcc_iff 0 0).mpr ⟨le_rfl, fun t _ ↦ by simp⟩
  have hal : HasApproxLinearForces P 2 100 1100 3 1 := by
    rw [hasApproxLinearForces_iff]
    have hp := isApproxLinear_pos_shiftedBump (d := 2) P (by rw [hPα]; norm_num) rfl
    have hv := isApproxLinear_vel_linearVel (d := 2) P (by rw [hPβ]; norm_num) rfl rfl zero_lt_one
    rw [hPα, hPr0] at hp
    rw [hPβ] at hv
    rw [show (100 : ℝ) * (10 + 1) = 1100 by norm_num] at hp
    exact ⟨by norm_num, by norm_num, hp, hv⟩
  have hstab : HasSpatialStabilization P (fun t i ↦ X0 t i - 0) 0 := by
    rw [hasSpatialStabilization_iff]
    refine ⟨le_rfl, fun t ht i ↦ ?_⟩
    rw [sub_zero, hPr0]
    exact (hbd t ht i).le.trans (by norm_num)
  have hJ : IsBoundedVelNonlinJacobian P 2 3 0 := by
    have h := isBoundedVelNonlinJacobian_linearVel (d := 2) P rfl rfl 3
    rw [hPβ, sub_self, abs_zero] at h
    exact h
  have hmov : IsMovingFrameSolution P 0 X0 W0 := by
    rw [isMovingFrameSolution_iff]
    rw [isReducedRelCenterSolution_iff] at hred
    intro t ht i
    obtain ⟨hx, hw⟩ := hred t ht i
    have hp0 : posAlignmentForce P (X0 t i) = 0 :=
      posAlignmentForce_of_norm_le P (by rw [hPr0]; exact (hbd t ht i).le.trans (by norm_num))
    have hv0 : velAlignmentForce P (W0 t i) = (-3 : ℝ) • W0 t i := by
      have h := velAlignmentForce_linearVel P rfl rfl (W0 t i)
      rwa [hPβ] at h
    refine ⟨hx, hw.congr_deriv ?_⟩
    rw [Pi.zero_apply, hp0, hv0, sub_zero]
    congr 1; module
  have hsol : IsModelSolution P 0 0 X0 W0 :=
    (isModelSolution_iff_isMovingFrameSolution P hL X0 W0).mpr (by simpa using hmov)
  have hpost : IsRelCenterPostStabSolution P 3 0 (fun _ ↦ 0) X0 W0 := by
    rw [isRelCenterPostStabSolution_iff]
    rw [isReducedRelCenterSolution_iff] at hred
    intro t ht i
    obtain ⟨hx, hw⟩ := hred t ht i
    have hnl0 : ∀ y : AgentVec 2, velNonlinPart P 3 y = 0 := fun y ↦ by
      rw [velNonlinPart_apply, velAlignmentForce_linearVel P rfl rfl y, hPβ, neg_smul,
        neg_add_cancel]
    refine ⟨hx, hw.congr_deriv ?_⟩
    simp_rw [hnl0]; simp
  have hKhat : 0 < (3 : ℝ) - C3Const 2 0 := by simp [C3Const_def]
  have hX0_com : ∀ t, centerOfMassPos (X0 t) = 0 := fun t ↦ by
    rw [centerOfMassPos_def, Fin.sum_univ_two]; simp [X0, neg_smul]
  have hW0_com : ∀ t, centerOfMassVel (W0 t) = 0 := fun t ↦ by
    rw [centerOfMassVel_def, Fin.sum_univ_two]; simp [W0, neg_smul]
  have hXrel : (fun t ↦ relCenterPos (fun i ↦ X0 t i - (0 : AgentVec 2))) = X0 := by
    ext t i; simp [relCenterPos_apply, hX0_com t]
  have hWrel : (fun t ↦ relCenterVel (fun i ↦ W0 t i - (0 : AgentVec 2))) = W0 := by
    ext t i; simp [relCenterVel_apply, hW0_com t]
  have hwbar : (fun t ↦ centerOfMassVel (fun i ↦ W0 t i - (0 : AgentVec 2))) = fun _ ↦ 0 :=
    funext fun t ↦ by simpa using hW0_com t
  have hpost' : IsRelCenterPostStabSolution P 3 0
      (fun t ↦ centerOfMassVel (fun i ↦ W0 t i - (0 : AgentVec 2)))
      (fun t ↦ relCenterPos (fun i ↦ X0 t i - (0 : AgentVec 2)))
      (fun t ↦ relCenterVel (fun i ↦ W0 t i - (0 : AgentVec 2))) := by
    rw [hwbar, hXrel, hWrel]; exact hpost
  have hsum' : ∀ t ≥ 0, ∑ i : Fin 2, relCenterVel (fun j ↦ W0 t j - (0 : AgentVec 2)) i = 0 :=
    fun t ht ↦ by rw [congrFun hWrel t]; exact hsum t ht
  exact ⟨P, 0, 0, 0, X0, W0, rfl, rfl, rfl, rfl, rfl,
    by rw [hPα]; norm_num, by rw [hPβ]; norm_num, hh_cont, hL, hfL,
    hal, hsol, hstab, hpost', hsum', hJ, hKhat, hXrel, hWrel⟩

/-- Counterexample to Theorem 5(i) and Corollary 2(i): an explicit full `IsModelSolution` (`P.α,
P.β > 0`)
satisfying Assumptions 1–4 (including Assumption 3, `CdV = 0 < 3 = Kv`), and
`HasSpatialStabilization` whose CoM-relative displacement `‖x̂_0(9) - x̂_0(0)‖` strictly exceeds
both unguarded bounds at `t = 9`. -/
theorem counterexample_thm5_and_corr2_part1 :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl CdV : ℝ) (fL ql vl : ℝ → AgentVec 2)
      (Q V : ℝ → AgentConfig 2 2),
      let Xhat : ℝ → AgentConfig 2 2 := fun t ↦ relCenterPos (fun i ↦ Q t i - ql t)
      let What : ℝ → AgentConfig 2 2 := fun t ↦ relCenterVel (fun i ↦ V t i - vl t)
      let wbar : ℝ → AgentVec 2 := fun t ↦ centerOfMassVel (fun i ↦ V t i - vl t)
      0 < P.α ∧ 0 < P.β ∧ 0 < Kv ∧ ContDiff ℝ 1 (hGen P) ∧ IsVirtualLeader ql vl fL ∧
      IsBoundedLeaderAcc fL Cl ∧ HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      (Kv / P.M) ^ 2 ≠ 4 * (Kp / P.M) ∧
      (2 * (Kv / P.M)) / ((Kp / P.M) * Real.sqrt |(Kv / P.M) ^ 2 - 4 * (Kp / P.M)|) *
        C2Paper 2 P Cp Kv Cv Cl < P.r0 ∧
      IsModelSolution P ql vl Q V ∧
      HasSpatialStabilization P (fun t i ↦ Q t i - ql t) 0 ∧
      IsRelCenterPostStabSolution P Kv 0 wbar Xhat What ∧
      (∀ t ≥ 0, ∑ i : Fin 2, What t i = 0) ∧
      IsBoundedVelNonlinJacobian P 2 Kv CdV ∧ 0 < Kv - C3Const 2 CdV ∧
      Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) *
          Real.sqrt ((P.M / (2 * (Kv - C3Const 2 CdV))) *
            (1 - Real.exp (-(2 * (Kv - C3Const 2 CdV) / P.M) * (9 - 0)))) <
        ‖Xhat 9 0 - Xhat 0 0‖ ∧
      Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) * Real.sqrt (P.M / (Kv - C3Const 2 CdV)) <
        ‖Xhat 9 0 - Xhat 0 0‖ := by
  obtain ⟨P, fL, ql, vl, Q, V, hPM, hPA, hPrC, hPB, hPr0, hα, hβ, hh, hL, hfL, hal, hsol, hstab,
    hpost, hsum, hJ, hKhat, hXeq, hWeq⟩ := shared_thm5_counterexample_witness
  dsimp only at hpost hsum hXeq hWeq
  have hd2 : (0 : ℕ) < 2 := by decide
  obtain ⟨hS0, _, _, _, _⟩ := reduced_yDecay_at_zero_and_four _ hWeq
  have hneq : ((3 : ℝ) / P.M) ^ 2 ≠ 4 * (100 / P.M) := by rw [hPM]; norm_num
  have hC2 : C2Paper 2 P 1100 3 1 0 = 1112.34 := by
    rw [C2Paper_def, C1Const_def, hPM, hPA, hPrC, hPB]
    have h1 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
    have h2 : ((2 ^ 2 - 2 : ℕ) : ℝ) = 2 := by norm_num
    have hN2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [h1, h2, hN2, Real.sqrt_one]
    calc (1 : ℝ)⁻¹ * (1 * 1 * 4 + Real.sqrt 2 * (1 / 100) *
            (Real.sqrt 2 * (1100 + 1 + 1 * 0) / 3) +
            (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * (1100 + 1 + 1 * 0)))
        = 4 + (Real.sqrt 2 * Real.sqrt 2) * (1 / 100) * (1101 / 3) +
            ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * 1101 := by ring
      _ = 4 + 2 * (1 / 100) * (1101 / 3) + 1 * 1101 := by
            rw [hsq2_sq, inv_mul_cancel₀ hsq2_ne]
      _ = 1112.34 := by norm_num
  have hAssmp3 : (2 * ((3 : ℝ) / P.M)) /
      ((100 / P.M) * Real.sqrt |((3 : ℝ) / P.M) ^ 2 - 4 * (100 / P.M)|) *
      C2Paper 2 P 1100 3 1 0 < P.r0 := by
    have h391 : (19 : ℝ) < Real.sqrt 391 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hfac : (2 * ((3 : ℝ) / P.M)) /
        ((100 / P.M) * Real.sqrt |((3 : ℝ) / P.M) ^ 2 - 4 * (100 / P.M)|) < 6 / 1900 := by
      rw [show |((3 : ℝ) / P.M) ^ 2 - 4 * (100 / P.M)| = 391 by rw [hPM]; norm_num, hPM]
      rw [show (2 * ((3 : ℝ) / 1)) = 6 by norm_num, show (100 : ℝ) / 1 = 100 by norm_num]
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith [h391])
    calc (2 * ((3 : ℝ) / P.M)) /
          ((100 / P.M) * Real.sqrt |((3 : ℝ) / P.M) ^ 2 - 4 * (100 / P.M)|) *
          C2Paper 2 P 1100 3 1 0
        < (6 / 1900) * 1112.34 := by
            rw [hC2]; exact mul_lt_mul_of_pos_right hfac (by norm_num)
      _ < P.r0 := by rw [hPr0]; norm_num
  have hdisp : ‖relCenterPos (fun i ↦ Q 9 i - ql 9) 0 - relCenterPos (fun i ↦ Q 0 i - ql 0) 0‖ =
      9 / 10 := by
    change ‖(fun t ↦ relCenterPos (fun i ↦ Q t i - ql t)) 9 0 -
      (fun t ↦ relCenterPos (fun i ↦ Q t i - ql t)) 0 0‖ = 9 / 10
    rw [hXeq]
    simp only [Matrix.cons_val_zero, yDecay]
    rw [show (2 - (1 + (9 : ℝ))⁻¹) • unitVec hd2 - (2 - (1 + (0 : ℝ))⁻¹) • unitVec hd2 =
        ((9 / 10 : ℝ)) • unitVec hd2 by rw [← sub_smul]; congr 1; norm_num]
    exact norm_smul_unitVec hd2 (by norm_num)
  have hC3 : C3Const 2 0 = 0 := by simp [C3Const_def]
  have hle_thm5 : Real.sqrt (∑ i : Fin 2, ‖relCenterVel (fun j ↦ V 0 j - vl 0) i‖ ^ 2) *
      Real.sqrt ((P.M / (2 * (3 - C3Const 2 0))) *
        (1 - Real.exp (-(2 * (3 - C3Const 2 0) / P.M) * (9 - 0)))) ≤
      Real.sqrt 2 * Real.sqrt (1 / 6) := by
    rw [hS0, hPM, hC3]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have hexp_pos : 0 ≤ Real.exp (-(2 * (3 - 0) / 1) * (9 - 0)) := (Real.exp_pos _).le
    nlinarith
  have hlt_thm5 : Real.sqrt 2 * Real.sqrt (1 / 6) < 9 / 10 := by
    rw [← Real.sqrt_mul zero_le_two]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlt_corr2 : Real.sqrt (∑ i : Fin 2, ‖relCenterVel (fun j ↦ V 0 j - vl 0) i‖ ^ 2) *
      Real.sqrt (P.M / (3 - C3Const 2 0)) < 9 / 10 := by
    rw [hS0, hPM, hC3, show (1 / (3 - 0) : ℝ) = 1 / 3 by norm_num, ← Real.sqrt_mul zero_le_two]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨P, 100, 1100, 3, 1, 0, 0, fL, ql, vl, Q, V, hα, hβ, by norm_num, hh, hL, hfL, hal,
    hneq, hAssmp3, hsol, hstab, hpost, hsum, hJ, hKhat,
    by rw [hdisp]; exact lt_of_le_of_lt hle_thm5 hlt_thm5,
    by rw [hdisp]; exact hlt_corr2⟩

/-- Counterexample to Theorem 5(ii): on the same full
`IsModelSolution` (`P.α, P.β > 0`), the CoM-relative velocities `‖ŵ_0(4)‖` and `‖Ŵ(4)‖`
strictly exceed `‖Ŵ(0)‖ e^{-(K̂/M)·4}` at `t = 4`. -/
theorem counterexample_thm5_part2 :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv Cl CdV : ℝ) (fL ql vl : ℝ → AgentVec 2)
      (Q V : ℝ → AgentConfig 2 2),
      let Xhat : ℝ → AgentConfig 2 2 := fun t ↦ relCenterPos (fun i ↦ Q t i - ql t)
      let What : ℝ → AgentConfig 2 2 := fun t ↦ relCenterVel (fun i ↦ V t i - vl t)
      let wbar : ℝ → AgentVec 2 := fun t ↦ centerOfMassVel (fun i ↦ V t i - vl t)
      0 < P.α ∧ 0 < P.β ∧ 0 < Kv ∧ ContDiff ℝ 1 (hGen P) ∧ IsVirtualLeader ql vl fL ∧
      IsBoundedLeaderAcc fL Cl ∧ HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      IsModelSolution P ql vl Q V ∧
      HasSpatialStabilization P (fun t i ↦ Q t i - ql t) 0 ∧
      IsRelCenterPostStabSolution P Kv 0 wbar Xhat What ∧
      (∀ t ≥ 0, ∑ i : Fin 2, What t i = 0) ∧
      IsBoundedVelNonlinJacobian P 2 Kv CdV ∧ 0 < Kv - C3Const 2 CdV ∧
      Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) *
          Real.exp (-((Kv - C3Const 2 CdV) / P.M) * (4 - 0)) < ‖What 4 0‖ ∧
      Real.sqrt (∑ i : Fin 2, ‖What 0 i‖ ^ 2) *
          Real.exp (-((Kv - C3Const 2 CdV) / P.M) * (4 - 0)) <
        Real.sqrt (∑ i : Fin 2, ‖What 4 i‖ ^ 2) := by
  obtain ⟨P, fL, ql, vl, Q, V, hPM, _, _, _, _, hα, hβ, hh, hL, hfL, hal, hsol, hstab, hpost,
    hsum, hJ, hKhat, _, hWeq⟩ := shared_thm5_counterexample_witness
  dsimp only at hpost hsum hWeq
  obtain ⟨_, _, _, hlt1, hlt2⟩ := reduced_yDecay_at_zero_and_four _ hWeq
  have hC3 : C3Const 2 0 = 0 := by simp [C3Const_def]
  refine ⟨P, 100, 1100, 3, 1, 0, 0, fL, ql, vl, Q, V, hα, hβ, by norm_num, hh, hL, hfL, hal,
    hsol, hstab, hpost, hsum, hJ, hKhat, ?_, ?_⟩
  · simpa [hPM, hC3] using hlt1
  · simpa [hPM, hC3] using hlt2

/-! ### 5. Continuity obstruction for `CdV < Kv` and joint non-vacuity witness -/

/-- Continuity obstruction for Assumption 4 (`CdV < Kv`): whenever `gGen P` is continuous at `0`,
the Fréchet derivative of `velNonlinPart P Kv` at `0` equals `Kv • id`, forcing `|Kv| ≤ CdV`
for any Jacobian bound `CdV`. Consequently, `CdV < Kv` in repaired Theorem 5, Corollary 2, and
Theorem 6 requires `gGen P` to be discontinuous at `0` (such as `v_0 = 0` with `p(s) = s`). -/
theorem kv_le_cdV_of_continuous_gGen {d : ℕ} (hd : 0 < d) {P : FlockingParams} {Kv CdV : ℝ}
    (hcont : Continuous (gGen P)) (hJ : IsBoundedVelNonlinJacobian P d Kv CdV) :
    |Kv| ≤ CdV := by
  rw [isBoundedVelNonlinJacobian_iff] at hJ
  have hg0 : gGen P 0 = 0 := gGen_of_le P P.hv0
  have hzero : velNonlinPart (d := d) P Kv 0 = 0 := by
    simp [velNonlinPart_apply, velAlignmentForce_def]
  have hder0 : HasFDerivAt (velNonlinPart (d := d) P Kv)
      (Kv • ContinuousLinearMap.id ℝ (AgentVec d)) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have htend : Tendsto (fun y : AgentVec d ↦ gGen P ‖y‖) (𝓝 0) (𝓝 0) := by
      have hcomp :
          Tendsto (fun y : AgentVec d ↦ gGen P ‖y‖) (𝓝 0) (𝓝 (gGen P ‖(0 : AgentVec d)‖)) :=
        (hcont.comp continuous_norm).tendsto 0
      simpa [norm_zero, hg0] using hcomp
    filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hc)] with y hy
    rw [zero_add, hzero, sub_zero, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, velNonlinPart_apply, velAlignmentForce_def]
    have hdiff : -(gGen P ‖y‖) • y + Kv • y - Kv • y = -(gGen P ‖y‖) • y := by abel
    rw [hdiff, norm_smul, norm_neg, Real.norm_eq_abs]
    have hy_lt : |gGen P ‖y‖| < c := by simpa [Real.dist_eq, sub_zero] using hy
    exact mul_le_mul_of_nonneg_right hy_lt.le (norm_nonneg y)
  have hle_op : ‖Kv • ContinuousLinearMap.id ℝ (AgentVec d)‖ ≤ CdV := by
    rw [← hder0.fderiv]; exact hJ.2.2 0
  have heval := ((Kv • ContinuousLinearMap.id ℝ (AgentVec d)).le_opNorm (unitVec hd)).trans
    (mul_le_mul_of_nonneg_right hle_op (norm_nonneg _))
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs, norm_unitVec hd, mul_one, mul_one] at heval
  exact heval

/-- Joint non-vacuity witness for Sections 5.1–5.3: constructs a genuine `N = 2, d = 2` model
with `P.α, P.β > 0`, smooth `hGen P`, non-constant `C^1` virtual leader (`fL 0 ≠ 0`,
`‖fL t‖ ≤ 3`), `HasApproxLinearForces`, `IsModelSolution`, `HasSpatialStabilization`,
`IsBoundedVelNonlinJacobian` with `0 < Kv - C3Const 2 CdV`, initially distinct velocities
(`V 0 0 ≠ V 0 1`), `ExhibitsExactFlocking`, and the Theorem 6 center-of-mass velocity bound. -/
theorem exists_joint_non_dissipative_flocking_witness :
    ∃ (P : FlockingParams) (ql vl fL : ℝ → AgentVec 2) (Q V : ℝ → AgentConfig 2 2),
      0 < P.α ∧ 0 < P.β ∧ ContDiff ℝ 1 (hGen P) ∧
      IsVirtualLeader ql vl fL ∧ fL 0 ≠ 0 ∧ IsBoundedLeaderAcc fL 3 ∧
      HasApproxLinearForces P 2 1 11 2 1 ∧
      IsModelSolution P ql vl Q V ∧
      HasSpatialStabilization P (fun t i ↦ Q t i - ql t) 0 ∧
      IsBoundedVelNonlinJacobian P 2 2 0 ∧
      0 < (2 : ℝ) - C3Const 2 0 ∧
      V 0 0 ≠ V 0 1 ∧
      ExhibitsExactFlocking ql vl Q V ∧
      ∀ ε₂ > 0, ∃ t₂ ≥ 0, ∀ t ≥ t₂,
        ‖centerOfMassVel (fun i ↦ V t i - vl t)‖ ≤ ε₂ + P.M * 3 / (2 - 0) := by
  let P : FlockingParams := mkUnitBumpLinearVelParams 10 2 (by norm_num) (by norm_num)
  have hPM : P.M = 1 := rfl
  have hPα : P.α = 1 := rfl
  have hPβ : P.β = 2 := rfl
  have hPr0 : P.r0 = 10 := rfl
  have hd2 : (0 : ℕ) < 2 := by decide
  let e1 : AgentVec 2 := unitVec hd2
  let e2 : AgentVec 2 := unitVec2
  let fL : ℝ → AgentVec 2 := fun t ↦ (Real.sin t - 2 * Real.cos t) • e1
  let vl : ℝ → AgentVec 2 := fun t ↦ (-Real.cos t - 2 * Real.sin t) • e1
  let ql : ℝ → AgentVec 2 := fun t ↦ (-Real.sin t + 2 * Real.cos t) • e1
  let yRel : ℝ → ℝ := fun t ↦ 2 - (1 / 2 : ℝ) * Real.exp (-2 * t)
  let X : ℝ → AgentConfig 2 2 := fun t ↦
    ![Real.sin t • e1 + yRel t • e2, Real.sin t • e1 - yRel t • e2]
  let W : ℝ → AgentConfig 2 2 := fun t ↦
    ![Real.cos t • e1 + Real.exp (-2 * t) • e2, Real.cos t • e1 - Real.exp (-2 * t) • e2]
  let Q : ℝ → AgentConfig 2 2 := fun t i ↦ ql t + X t i
  let V : ℝ → AgentConfig 2 2 := fun t i ↦ vl t + W t i
  have hh_cont : ContDiff ℝ 1 (hGen P) := contDiff_hGen_shiftedBump P rfl
  have hL : IsVirtualLeader ql vl fL := by
    refine (isVirtualLeader_iff ql vl fL).mpr
      ⟨(Real.contDiff_sin.sub (contDiff_const.mul Real.contDiff_cos)).smul contDiff_const,
        fun t _ ↦ ⟨?_, ?_⟩⟩
    · exact (((Real.hasDerivAt_sin t).neg.add
        ((Real.hasDerivAt_cos t).const_mul 2)).smul_const e1).congr_deriv (by congr 1; ring)
    · exact (((Real.hasDerivAt_cos t).neg.sub
        ((Real.hasDerivAt_sin t).const_mul 2)).smul_const e1).congr_deriv (by congr 1; ring)
  have hfL0 : fL 0 ≠ 0 := by
    intro h0
    have hnorm : ‖fL 0‖ = 2 := by
      simpa [fL, Real.sin_zero, Real.cos_zero] using
        norm_neg_smul_unitVec hd2 (by norm_num : (0 : ℝ) ≤ 2)
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hfL_bd : IsBoundedLeaderAcc fL 3 := (isBoundedLeaderAcc_iff fL 3).mpr ⟨by norm_num,
    fun t _ ↦ by
      change ‖(Real.sin t - 2 * Real.cos t) • e1‖ ≤ 3
      rw [norm_smul, Real.norm_eq_abs, norm_unitVec hd2, mul_one]
      calc |Real.sin t - 2 * Real.cos t|
          ≤ |Real.sin t| + |2 * Real.cos t| := abs_sub _ _
        _ = |Real.sin t| + 2 * |Real.cos t| := by
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ 1 + 2 * 1 := add_le_add (Real.abs_sin_le_one t)
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) zero_le_two)
        _ = 3 := by norm_num⟩
  have hal : HasApproxLinearForces P 2 1 11 2 1 := by
    rw [hasApproxLinearForces_iff]
    have hp := isApproxLinear_pos_shiftedBump (d := 2) P (by rw [hPα]; norm_num) rfl
    have hv := isApproxLinear_vel_linearVel (d := 2) P (by rw [hPβ]; norm_num) rfl rfl zero_lt_one
    rw [hPα, hPr0] at hp; rw [hPβ] at hv
    rw [show (1 : ℝ) * (10 + 1) = 11 by norm_num] at hp
    exact ⟨zero_lt_one, by norm_num, hp, hv⟩
  have hy_bds : ∀ t ≥ 0, 1 / 2 ≤ yRel t ∧ (Real.sin t) ^ 2 + (yRel t) ^ 2 ≤ P.r0 ^ 2 :=
    fun t ht ↦ by
      have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
      have hexp_le1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hy0 : 0 ≤ yRel t := by dsimp [yRel]; linarith
      have hy2 : yRel t ≤ 2 := by dsimp [yRel]; linarith
      rw [hPr0]
      exact ⟨by dsimp [yRel]; linarith,
        by nlinarith [Real.sin_sq_le_one t, sq_nonneg (2 - yRel t)]⟩
  have hmov : IsMovingFrameSolution P fL X W := by
    rw [isMovingFrameSolution_iff]
    intro t ht i
    have hforces : ∀ j : Fin 2, conservativeForce P (X t) j = 0 ∧
        dissipativeForce P (X t) (W t) j = 0 ∧ ‖X t j‖ ≤ P.r0 := fun j ↦
      pair_e1_e2_forces_zero rfl rfl (hy_bds t ht).1 (hy_bds t ht).2 (W t) j
    have hwp : ∀ j : Fin 2, velAlignmentForce P (W t j) = (-2 : ℝ) • W t j := fun j ↦ by
      simpa [hPβ] using velAlignmentForce_linearVel P rfl rfl (W t j)
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t :=
      (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
    have hy_d : HasDerivAt yRel (Real.exp (-2 * t)) t :=
      ((hasDerivAt_const t (2 : ℝ)).sub (hexp_d.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    fin_cases i <;> dsimp
    · refine ⟨?_, ?_⟩
      · rw [show (fun τ ↦ X τ 0) = fun τ ↦ Real.sin τ • e1 + yRel τ • e2 from rfl]
        exact ((Real.hasDerivAt_sin t).smul_const e1).add (hy_d.smul_const e2)
      · rw [show (fun τ ↦ W τ 0) = fun τ ↦ Real.cos τ • e1 + Real.exp (-2 * τ) • e2 from rfl,
          (hforces 0).1, (hforces 0).2.1, posAlignmentForce_of_norm_le P (hforces 0).2.2,
          hwp 0, hPM, inv_one, one_smul]
        refine (((Real.hasDerivAt_cos t).smul_const e1).add (hexp_d.smul_const e2)).congr_deriv ?_
        change -Real.sin t • e1 + (-2 * Real.exp (-2 * t)) • e2 = 0 + 0 + 0 +
          (-2 : ℝ) • (Real.cos t • e1 + Real.exp (-2 * t) • e2) - (Real.sin t - 2 * Real.cos t) • e1
        rw [smul_add, smul_smul, smul_smul, neg_smul, sub_smul]; module
    · refine ⟨?_, ?_⟩
      · rw [show (fun τ ↦ X τ 1) = fun τ ↦ Real.sin τ • e1 - yRel τ • e2 from rfl]
        exact ((Real.hasDerivAt_sin t).smul_const e1).sub (hy_d.smul_const e2)
      · rw [show (fun τ ↦ W τ 1) = fun τ ↦ Real.cos τ • e1 - Real.exp (-2 * τ) • e2 from rfl,
          (hforces 1).1, (hforces 1).2.1, posAlignmentForce_of_norm_le P (hforces 1).2.2,
          hwp 1, hPM, inv_one, one_smul]
        refine (((Real.hasDerivAt_cos t).smul_const e1).sub (hexp_d.smul_const e2)).congr_deriv ?_
        change -Real.sin t • e1 - (-2 * Real.exp (-2 * t)) • e2 = 0 + 0 + 0 +
          (-2 : ℝ) • (Real.cos t • e1 - Real.exp (-2 * t) • e2) - (Real.sin t - 2 * Real.cos t) • e1
        rw [smul_sub, smul_smul, smul_smul, neg_smul, sub_smul]; module
  have hsol : IsModelSolution P ql vl Q V :=
    (isModelSolution_iff_isMovingFrameSolution P hL Q V).mpr (by simpa [Q, V] using hmov)
  have hstabX : HasSpatialStabilization P X 0 :=
    (hasSpatialStabilization_iff P X 0).mpr ⟨le_rfl, fun t ht i ↦
      (pair_e1_e2_forces_zero rfl rfl (hy_bds t ht).1 (hy_bds t ht).2 (W t) i).2.2⟩
  have hstab : HasSpatialStabilization P (fun t i ↦ Q t i - ql t) 0 := by simpa [Q] using hstabX
  have hJ : IsBoundedVelNonlinJacobian P 2 2 0 := by
    have h := isBoundedVelNonlinJacobian_linearVel (d := 2) P rfl rfl 2
    rwa [hPβ, sub_self, abs_zero] at h
  have hKhat : 0 < (2 : ℝ) - C3Const 2 0 := by simp [C3Const_def]
  have hV_ne : V 0 0 ≠ V 0 1 := by
    intro heq
    have hdiff : V 0 0 - V 0 1 = (2 : ℝ) • e2 := by
      simp only [V, W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, Real.exp_zero, one_smul]; module
    have hnorm : ‖V 0 0 - V 0 1‖ = 2 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg zero_le_two, norm_unitVec2, mul_one]
    rw [heq, sub_self, norm_zero] at hnorm; norm_num at hnorm
  have hflock : ExhibitsExactFlocking ql vl Q V :=
    (repaired_corr2_exactFlocking_of_lt_C3Const (by decide : 2 ≤ 2) hL hsol hfL_bd hal hstab
      hJ hKhat).2.2
  have hcom_sol := centerOfMass_ode_after_stabilization (by decide : 0 < 2) 2 hmov hstabX
  have hrel_lim := tendsto_relVel_zero_of_spatialStabilization hmov hstabX hJ
    (by norm_num : (0 : ℝ) < 2)
  have hWhat_lim : ∀ i : Fin 2, Tendsto (fun t ↦ ‖relCenterVel (W t) i‖) atTop (𝓝 0) :=
    fun i ↦ (hrel_lim i).congr fun t ↦ by rw [relCenterVel_apply]
  have hthm6 := repaired_thm6_jacobian hfL_bd hJ (by norm_num : (0 : ℝ) < 2) hcom_sol hWhat_lim
  refine ⟨P, ql, vl, fL, Q, V, by rw [hPα]; norm_num, by rw [hPβ]; norm_num, hh_cont, hL, hfL0,
    hfL_bd, hal, hsol, hstab, hJ, hKhat, hV_ne, hflock, ?_⟩
  simpa [V] using hthm6

end

end Papers.arxiv_2311_05181
