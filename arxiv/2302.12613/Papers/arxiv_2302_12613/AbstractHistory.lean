module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import PaperLib.Analysis.Semigroups.Spectral

/-!
# Positive Operator Radius Lemma and Ordered Banach History Spaces

This module formalizes Lemma 3.1 (`gelfandRadius_pos_of_map_mem_interior`) and the ordered
Banach history space `C(Set.Icc (-τ) 0, X)` with constant-history embedding, constant evaluation,
zero-evaluation, ordered cone structure, and history segment extractors for Section 3 of
Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs*
(`arXiv:2302.12613`), under standard Lean axioms.

## Main declarations

* `gelfandRadius_pos_of_map_mem_interior`: Lemma 3.1
* `abstractConstHistory`, `abstractConstEval`, `abstractEvalZero`
* `instIsOrderedAddMonoidHistory`, `instPosSMulMonoHistory`, `instOrderClosedTopologyHistory`
  (scoped to `Papers.arxiv_2302_12613`)
* `isProperConvexCone_nonneg_of_orderClosed`, `isNormalCone_history`,
  `abstractConstHistory_mem_interior`
* `abstractHistorySegment`, `clampedHistorySegment`, `continuous_clampedHistorySegment`

## Source correspondence

* `main.tex`, Section 3 (lines 370–401):
  Lemma 3.1 and ordered Banach history space `E = C([-\tau, 0], X)`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

/-- Let `W` be a nontrivial ordered real normed space whose nonnegative cone `{w : W | 0 ≤ w}` is
closed and proper, and let `M : W →L[ℝ] W` be a positive bounded linear operator
(`IsPositiveLinearMap M`). If `e ∈ interior {w : W | 0 ≤ w}` and `M e ∈ interior {w : W | 0 ≤ w}`,
then `0 < gelfandRadius M` (`e ≫ 0` and `M e ≫ 0` require `W` nontrivial since `0 ∉ interior P`).
-/
theorem gelfandRadius_pos_of_map_mem_interior {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Nontrivial W] [PartialOrder W] [IsOrderedAddMonoid W]
    [PosSMulMono ℝ W] [OrderClosedTopology W]
    {M : W →L[ℝ] W} (hM : IsPositiveLinearMap M) {e : W}
    (he : e ∈ interior {w : W | 0 ≤ w}) (hMe : M e ∈ interior {w : W | 0 ≤ w}) :
    0 < gelfandRadius M := by
  have hK : IsProperConvexCone {w : W | 0 ≤ w} :=
    ⟨isClosed_Ici, fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy),
      le_rfl, fun _ hc _ hx ↦ smul_nonneg hc hx,
      fun _ hx hnx ↦ le_antisymm (neg_nonneg.mp hnx) hx⟩
  obtain ⟨δ, hδ, hsub⟩ := exists_pos_smul_sub_mem_of_mem_interior hMe e
  have hle : δ • e ≤ M e := sub_nonneg.mp hsub
  have hiter : ∀ n : ℕ, δ ^ n • e ≤ (M ^ n) e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc δ ^ (n + 1) • e = δ ^ n • (δ • e) := by rw [pow_succ, mul_smul]
        _ ≤ δ ^ n • M e := smul_le_smul_of_nonneg_left hle (by positivity)
        _ = M (δ ^ n • e) := (M.map_smul _ e).symm
        _ ≤ M ((M ^ n) e) := hM.monotone ih
        _ = (M ^ (n + 1)) e := by rw [pow_succ', mul_apply_eq_comp]
  have hr_ge : δ ≤ gelfandRadius M := by
    by_contra! hr_lt
    have hscale_lt : gelfandRadius (δ⁻¹ • M) < 1 := by
      rw [gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
      exact (inv_mul_lt_iff₀ hδ).mpr (by linarith)
    set q : ℝ := (gelfandRadius (δ⁻¹ • M) + 1) / 2
    have hq_gt : gelfandRadius (δ⁻¹ • M) < q := by dsimp only [q]; linarith
    have hq_nn : 0 ≤ q := (gelfandRadius_nonneg (δ⁻¹ • M)).trans hq_gt.le
    have hq_lt : q < 1 := by dsimp only [q]; linarith
    obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (δ⁻¹ • M) hq_gt
    have htend : Tendsto (fun n : ℕ ↦ C * q ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul C
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
    set n₀ : ℕ := max N 1
    let Mbar : W →L[ℝ] W := (δ⁻¹ • M) ^ n₀
    have hMbar_lt : ‖Mbar‖ < 1 := (hpow n₀).trans_lt (hN n₀ (le_max_left N 1))
    have hMbar_pos : IsPositiveLinearMap Mbar := by
      have h1 : IsPositiveLinearMap (δ⁻¹ • M) := fun x hx ↦
        smul_nonneg (inv_nonneg.mpr hδ.le) (hM hx)
      have hpow_pos : ∀ k : ℕ, IsPositiveLinearMap ((δ⁻¹ • M) ^ k) := fun k ↦ by
        induction k with
        | zero => intro x hx; simpa using hx
        | succ k ih =>
          intro x hx
          rw [pow_succ', mul_apply_eq_comp]
          exact h1 (ih hx)
      exact hpow_pos n₀
    have he_le_Mbar : e ≤ Mbar e := by
      dsimp only [Mbar]
      rw [smul_pow, inv_pow, smul_apply]
      have h := smul_le_smul_of_nonneg_left (hiter n₀) (inv_nonneg.mpr (pow_nonneg hδ.le n₀))
      rwa [inv_smul_smul₀ (pow_ne_zero n₀ hδ.ne')] at h
    let hvec : W := Mbar e - e
    have hh_nonneg : 0 ≤ hvec := sub_nonneg.mpr he_le_Mbar
    have hpow_h_nonneg : ∀ k : ℕ, 0 ≤ (Mbar ^ k) hvec := fun k ↦ by
      induction k with
      | zero => simpa using hh_nonneg
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hMbar_pos ih
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (Mbar ^ k) hvec = (Mbar ^ m) e - e := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : (Mbar ^ m) hvec = (Mbar ^ (m + 1)) e - (Mbar ^ m) e := by
          simp only [hvec, map_sub, pow_succ, mul_apply_eq_comp]
        rw [hstep]
        abel
    have hpow_tend : Tendsto (fun m : ℕ ↦ (Mbar ^ m) e) atTop (𝓝 0) :=
      squeeze_zero_norm
        (fun m ↦ ((Mbar ^ m).le_opNorm e).trans
          (mul_le_mul_of_nonneg_right (norm_pow_le Mbar m) (norm_nonneg e)))
        (by simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Mbar) hMbar_lt).mul_const ‖e‖)
    have hsum_tend :
        Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (Mbar ^ k) hvec) atTop (𝓝 (-e)) := by
      have hsub_tend : Tendsto (fun m : ℕ ↦ (Mbar ^ m) e - e) atTop (𝓝 (-e)) := by
        simpa only [zero_sub] using hpow_tend.sub (tendsto_const_nhds (x := e))
      exact hsub_tend.congr fun m ↦ (htel m).symm
    have hne_nonneg : 0 ≤ -e :=
      isClosed_Ici.mem_of_tendsto hsum_tend
        (Eventually.of_forall fun m ↦ Finset.sum_nonneg fun k _ ↦ hpow_h_nonneg k)
    have he0 : e = 0 := hK.eq_zero_of_neg_mem (interior_subset he) hne_nonneg
    exact hK.zero_notMem_interior (he0 ▸ he)
  exact hδ.trans_le hr_ge

/-! ### Ordered history Banach space, constant embedding, and constant evaluation -/

section HistorySpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The constant-history continuous linear embedding `x ↦ (θ ↦ x)` from `X` into the Banach space
`C(Set.Icc (-τ) 0, X)` (`x̂(θ) = x` for all `θ ∈ [-τ, 0]`). -/
def abstractConstHistory (τ : ℝ) : X →L[ℝ] C(Set.Icc (-τ) 0, X) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ContinuousMap.const (Set.Icc (-τ) 0) x
      map_add' := fun x y ↦ by ext θ; simp
      map_smul' := fun c x ↦ by ext θ; simp }
    1
    (fun x ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ ↦ le_rfl)

theorem abstractConstHistory_def (τ : ℝ) (x : X) :
    abstractConstHistory τ x = ContinuousMap.const (Set.Icc (-τ) 0) x := by
  rw [abstractConstHistory]; rfl

@[simp, grind =]
theorem abstractConstHistory_apply (τ : ℝ) (x : X) (θ : Set.Icc (-τ) 0) :
    abstractConstHistory τ x θ = x := by
  rw [abstractConstHistory_def]; rfl

/-- When `0 ≤ τ`, `abstractConstHistory τ` is an isometry (`‖x̂‖ = ‖x‖`). -/
theorem norm_abstractConstHistory {τ : ℝ} (hτ : 0 ≤ τ) (x : X) :
    ‖abstractConstHistory τ x‖ = ‖x‖ := by
  refine le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ ↦ le_rfl)
    (?_)
  simpa only [abstractConstHistory_apply] using
    (abstractConstHistory τ x).norm_coe_le_norm ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩

/-- The associated delay-free bounded linear operator `L̂ : X →L[ℝ] X` attached to
`L : C(Set.Icc (-τ) 0, X) →L[ℝ] X`, defined by `L̂ x = L(x̂)`. -/
def abstractConstEval {τ : ℝ} (L : C(Set.Icc (-τ) 0, X) →L[ℝ] X) : X →L[ℝ] X :=
  L.comp (abstractConstHistory τ)

theorem abstractConstEval_def {τ : ℝ} (L : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    abstractConstEval L = L.comp (abstractConstHistory τ) := by
  rw [abstractConstEval]

@[simp, grind =]
theorem abstractConstEval_apply {τ : ℝ} (L : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (x : X) :
    abstractConstEval L x = L (abstractConstHistory τ x) := by
  rw [abstractConstEval_def]; rfl

@[simp]
theorem abstractConstEval_zero (τ : ℝ) :
    abstractConstEval (0 : C(Set.Icc (-τ) 0, X) →L[ℝ] X) = 0 := by
  ext x; simp

@[simp]
theorem abstractConstEval_add {τ : ℝ} (L₁ L₂ : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    abstractConstEval (L₁ + L₂) = abstractConstEval L₁ + abstractConstEval L₂ := by
  ext x; simp

@[simp]
theorem abstractConstEval_sub {τ : ℝ} (L₁ L₂ : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    abstractConstEval (L₁ - L₂) = abstractConstEval L₁ - abstractConstEval L₂ := by
  ext x; simp

@[simp]
theorem abstractConstEval_neg {τ : ℝ} (L : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    abstractConstEval (-L) = -abstractConstEval L := by
  ext x; simp

@[simp]
theorem abstractConstEval_smul {τ : ℝ} (c : ℝ) (L : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    abstractConstEval (c • L) = c • abstractConstEval L := by
  ext x; simp

/-- Evaluation at `0 ∈ [-τ, 0]` as a bounded linear map `C(Set.Icc (-τ) 0, X) →L[ℝ] X`. -/
def abstractEvalZero {τ : ℝ} (hτ : 0 ≤ τ) : C(Set.Icc (-τ) 0, X) →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun φ ↦ by rw [one_mul]; exact φ.norm_coe_le_norm _)

theorem abstractEvalZero_def {τ : ℝ} (hτ : 0 ≤ τ) (φ : C(Set.Icc (-τ) 0, X)) :
    abstractEvalZero hτ φ = φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ := by
  rw [abstractEvalZero]; rfl

@[simp, grind =]
theorem abstractEvalZero_apply {τ : ℝ} (hτ : 0 ≤ τ) (φ : C(Set.Icc (-τ) 0, X)) :
    abstractEvalZero hτ φ = φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ := by
  rw [abstractEvalZero_def]

@[simp]
theorem abstractConstEval_evalZero {τ : ℝ} (hτ : 0 ≤ τ) :
    abstractConstEval (abstractEvalZero (X := X) hτ) = ContinuousLinearMap.id ℝ X := by
  ext x; simp

section OrderedHistory

section Instances

variable [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

scoped instance instIsOrderedAddMonoidHistory {α : Type*} [TopologicalSpace α] :
    IsOrderedAddMonoid C(α, X) where
  add_le_add_left _ _ hab h θ := add_le_add_left (hab θ) (h θ)

scoped instance instPosSMulMonoHistory {α : Type*} [TopologicalSpace α] :
    PosSMulMono ℝ C(α, X) where
  smul_le_smul_of_nonneg_left _ hc _ _ hab θ := smul_le_smul_of_nonneg_left (hab θ) hc

scoped instance instOrderClosedTopologyHistory {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [OrderClosedTopology X] : OrderClosedTopology C(α, X) := by
  rw [orderClosedTopology_iff_isClosed_nonneg]
  have heq : {φ : C(α, X) | 0 ≤ φ} = ⋂ a : α, {φ : C(α, X) | 0 ≤ φ a} := by
    ext φ; simp [ContinuousMap.le_def]
  rw [heq]
  refine isClosed_iInter fun a ↦ isClosed_le continuous_const ?_
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
  simpa [dist_eq_norm, one_mul] using (f - g).norm_coe_le_norm a

end Instances

theorem isProperConvexCone_nonneg_of_orderClosed {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [PartialOrder W] [IsOrderedAddMonoid W] [PosSMulMono ℝ W]
    [OrderClosedTopology W] : IsProperConvexCone {w : W | 0 ≤ w} :=
  ⟨isClosed_Ici, fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy),
    le_rfl, fun _ hc _ hx ↦ smul_nonneg hc hx,
    fun _ hx hnx ↦ le_antisymm (neg_nonneg.mp hnx) hx⟩

/-- If `X_+` is a normal cone in `X`, then `E_+ = C(Set.Icc (-τ) 0, X_+)` is a normal cone in
`C(Set.Icc (-τ) 0, X)` (`0 ≤ τ`). -/
theorem isNormalCone_history {W : Type*} [NormedAddCommGroup W] [PartialOrder W] {τ : ℝ}
    (hτ : 0 ≤ τ) (hW : IsNormalCone W) :
    IsNormalCone C(Set.Icc (-τ) 0, W) := by
  have : Nonempty (Set.Icc (-τ) 0) := ⟨⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩⟩
  obtain ⟨C, hC, hbound⟩ := hW
  refine ⟨C, hC, fun φ ψ hφ hφψ ↦ ?_⟩
  refine (ContinuousMap.norm_le _ (mul_nonneg hC.le (norm_nonneg ψ))).mpr fun θ ↦ ?_
  exact (hbound (φ θ) (ψ θ) (hφ θ) (hφψ θ)).trans
    (mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm θ) hC.le)

/-- If `e ∈ interior {x : X | 0 ≤ x}` and `0 ≤ τ`, then `x̂ = abstractConstHistory τ e` lies in
`interior {φ : C(Set.Icc (-τ) 0, X) | 0 ≤ φ}`. -/
theorem abstractConstHistory_mem_interior [PartialOrder X] {τ : ℝ} {e : X}
    (he : e ∈ interior {x : X | 0 ≤ x}) :
    abstractConstHistory τ e ∈ interior {φ : C(Set.Icc (-τ) 0, X) | 0 ≤ φ} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior e he
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun ψ hψ θ ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hψ
  have hθ : ψ θ ∈ ball e r := by
    rw [mem_ball, dist_eq_norm]
    exact ((ψ - abstractConstHistory τ e).norm_coe_le_norm θ).trans_lt hψ
  exact interior_subset (hball hθ)

/-- Positivity of `L : C(Set.Icc (-τ) 0, X) →L[ℝ] X` implies positivity of `abstractConstEval L`.
-/
theorem IsPositiveLinearMap.abstractConstEval [PartialOrder X] {τ : ℝ}
    {L : C(Set.Icc (-τ) 0, X) →L[ℝ] X} (hL : IsPositiveLinearMap L) :
    IsPositiveLinearMap (Papers.arxiv_2302_12613.abstractConstEval L) :=
  fun _ hx ↦ hL fun _ ↦ hx

/-- Positivity of `abstractEvalZero hτ`. -/
theorem isPositiveLinearMap_abstractEvalZero [PartialOrder X] {τ : ℝ} (hτ : 0 ≤ τ) :
    IsPositiveLinearMap (abstractEvalZero (X := X) hτ) :=
  fun _ hφ ↦ hφ _

end OrderedHistory

end HistorySpace

/-! ### History segments -/

section HistorySegments

variable {X : Type*} [NormedAddCommGroup X]

/-- The history segment `u_t ∈ C(Set.Icc (-τ) 0, X)` (`u_t(θ) = u(t + θ)`) extracted from a curve
`u : ℝ → X` that is continuous on `Set.Ici (-τ)` at nonnegative time `t ≥ 0`. -/
def abstractHistorySegment {τ : ℝ} {u : ℝ → X} (hu : ContinuousOn u (Set.Ici (-τ)))
    {t : ℝ} (ht : 0 ≤ t) : C(Set.Icc (-τ) 0, X) where
  toFun θ := u (t + (θ : ℝ))
  continuous_toFun := hu.comp_continuous (continuous_const.add continuous_subtype_val)
    fun θ ↦ mem_Ici.mpr (by have hθ := θ.2.1; linarith)

theorem abstractHistorySegment_def {τ : ℝ} {u : ℝ → X} (hu : ContinuousOn u (Set.Ici (-τ)))
    {t : ℝ} (ht : 0 ≤ t) :
    abstractHistorySegment hu ht =
      ⟨fun θ ↦ u (t + (θ : ℝ)),
        hu.comp_continuous (continuous_const.add continuous_subtype_val)
          fun θ ↦ mem_Ici.mpr (by have hθ := θ.2.1; linarith)⟩ := rfl

@[simp, grind =]
theorem abstractHistorySegment_apply {τ : ℝ} {u : ℝ → X} (hu : ContinuousOn u (Set.Ici (-τ)))
    {t : ℝ} (ht : 0 ≤ t) (θ : Set.Icc (-τ) 0) :
    abstractHistorySegment hu ht θ = u (t + (θ : ℝ)) := rfl

/-- Totalized history segment `u_t ∈ C(Set.Icc (-τ) 0, X)` clamped onto `Set.Ici (-τ)` via
`max (t + θ) (-τ)`, agreeing with `u(t + θ)` whenever `0 ≤ t` and continuous in `t` on all of `ℝ`
whenever `u` is continuous on `Set.Ici (-τ)`. -/
def clampedHistorySegment (τ : ℝ) (u : ℝ → X) (hu : ContinuousOn u (Set.Ici (-τ))) (t : ℝ) :
    C(Set.Icc (-τ) 0, X) where
  toFun θ := u (max (t + (θ : ℝ)) (-τ))
  continuous_toFun := hu.comp_continuous
    ((continuous_const.add continuous_subtype_val).max continuous_const)
    fun _ ↦ le_max_right _ _

theorem clampedHistorySegment_def (τ : ℝ) (u : ℝ → X) (hu : ContinuousOn u (Set.Ici (-τ)))
    (t : ℝ) :
    clampedHistorySegment τ u hu t =
      ⟨fun θ ↦ u (max (t + (θ : ℝ)) (-τ)),
        hu.comp_continuous ((continuous_const.add continuous_subtype_val).max continuous_const)
          fun _ ↦ le_max_right _ _⟩ := rfl

@[simp, grind =]
theorem clampedHistorySegment_apply_of_nonneg {τ : ℝ} {u : ℝ → X}
    (hu : ContinuousOn u (Set.Ici (-τ))) {t : ℝ} (ht : 0 ≤ t) (θ : Set.Icc (-τ) 0) :
    clampedHistorySegment τ u hu t θ = u (t + (θ : ℝ)) := by
  rw [clampedHistorySegment]
  change u (max (t + (θ : ℝ)) (-τ)) = u (t + (θ : ℝ))
  have hθ := θ.2.1
  rw [max_eq_left (by linarith)]

theorem clampedHistorySegment_eq_abstractHistorySegment {τ : ℝ} {u : ℝ → X}
    (hu : ContinuousOn u (Set.Ici (-τ))) {t : ℝ} (ht : 0 ≤ t) :
    clampedHistorySegment τ u hu t = abstractHistorySegment hu ht := by
  ext θ; rw [clampedHistorySegment_apply_of_nonneg hu ht θ, abstractHistorySegment_apply]

theorem continuous_clampedHistorySegment {τ : ℝ} (_hτ : 0 ≤ τ) {u : ℝ → X}
    (hu : ContinuousOn u (Set.Ici (-τ))) :
    Continuous (clampedHistorySegment τ u hu) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : Set ℝ := Set.Icc (-τ) (max (t₀ + 1) (-τ))
  have hK_cpt : IsCompact K := isCompact_Icc
  have hK_sub : K ⊆ Set.Ici (-τ) := fun s hs ↦ hs.1
  have huc : UniformContinuousOn u K := hK_cpt.uniformContinuousOn_of_continuous (hu.mono hK_sub)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr (fun θ ↦ ?_) |>.trans_lt (half_lt_self hε)
  have ht1 : |t - t₀| < min δ 1 := by simpa [Real.dist_eq] using ht
  have hθ0 : (θ : ℝ) ≤ 0 := θ.2.2
  have htt₀ : t < t₀ + 1 := by linarith [(abs_lt.mp (ht1.trans_le (min_le_right _ _))).2]
  have hs₁ : max (t + (θ : ℝ)) (-τ) ∈ K :=
    ⟨le_max_right _ _, max_le ((by linarith : t + (θ : ℝ) ≤ t₀ + 1).trans (le_max_left _ _))
      (le_max_right _ _)⟩
  have hs₂ : max (t₀ + (θ : ℝ)) (-τ) ∈ K :=
    ⟨le_max_right _ _, max_le ((by linarith : t₀ + (θ : ℝ) ≤ t₀ + 1).trans (le_max_left _ _))
      (le_max_right _ _)⟩
  have hdist_s : dist (max (t + (θ : ℝ)) (-τ)) (max (t₀ + (θ : ℝ)) (-τ)) < δ := by
    calc dist (max (t + (θ : ℝ)) (-τ)) (max (t₀ + (θ : ℝ)) (-τ))
        ≤ dist (t + (θ : ℝ)) (t₀ + (θ : ℝ)) := by
          simpa [Real.dist_eq] using abs_max_sub_max_le_abs (t + (θ : ℝ)) (t₀ + (θ : ℝ)) (-τ)
      _ = |t - t₀| := by simp [Real.dist_eq]
      _ < δ := ht1.trans_le (min_le_left _ _)
  change ‖u (max (t + (θ : ℝ)) (-τ)) - u (max (t₀ + (θ : ℝ)) (-τ))‖ ≤ ε / 2
  exact (dist_eq_norm (u _) (u _) ▸ hδ _ hs₁ _ hs₂ hdist_s).le

end HistorySegments

end Papers.arxiv_2302_12613

end
