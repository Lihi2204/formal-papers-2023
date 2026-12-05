/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Danlin Li, "Some
   primal-dual theory for subgradient methods for strongly convex optimization",
   arXiv:2305.17323, https://arxiv.org/abs/2305.17323, DOI:
   https://doi.org/10.1007/s10107-025-02201-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17323.Induction

/-!
# Dual Induction Lemma and Model Infimum Integrability (`arXiv:2305.17323`)

Formalizes the dual half of Section 3.2 of Grimmer–Li (*Some Primal-Dual Theory for Subgradient
Methods for Strongly Convex Optimization*):

1. **Measurability of primal regularizer subgradients & dual model infima**:
   `measurable_primalRegSubgrad`, `measurable_sInf_range_primalDualQuadModel`.
2. **Quadratic aggregation step identities (`lem:switching-proximal-dual-induction` pointwise)**:
   `dualQuadModel_primalIter_eq_quadAnchor`, `sInf_range_dualQuadModel_succ_eq_of_eq_zero`,
   `sInf_range_dualQuadModel_succ_ge_of_eq_zero`,
   `sInf_range_dualQuadModel_succ_ge_of_eq_zero_zero_reg`,
   `sInf_range_dualQuadModel_succ_eq_of_ne_zero`, and the combined pointwise residual step bounds
   `unnormDualResidual_pointwise_step` and `unnormDualResidual_pointwise_step_zero_reg`.
3. **Product-measure integrability of dual components and model infima**:
   `integrable_dualComponentModel_primalIter`, `integrable_unnormDualResidual_integrand`, and
   `integrable_sInf_range_primalDualQuadModel` over `Measure.infinitePi (fun _ : ℕ ↦ μ₀)`.
4. **Dual induction lemma (`lem:switching-proximal-dual-induction`)**:
   unified stochastic inequality `unnormDualResidual_succ_le` (covering sample-path-dependent
   switching maps `s (x_k ω)`) plus the explicit feasible/infeasible cases
   `dualInductionStep_of_eq_zero` and `dualInductionStep_of_ne_zero`, along with a
   `[Nontrivial H]` witness `exists_primalDual_induction_witness`.

## Main declarations
- `measurable_primalRegSubgrad`, `measurable_sInf_range_primalDualQuadModel`.
- `dualQuadModel_primalIter_eq_quadAnchor`, `sInf_range_dualQuadModel_succ_eq_of_eq_zero`,
  `sInf_range_dualQuadModel_succ_ge_of_eq_zero`,
  `sInf_range_dualQuadModel_succ_ge_of_eq_zero_zero_reg`,
  `sInf_range_dualQuadModel_succ_eq_of_ne_zero`, `unnormDualResidual_pointwise_step`,
  `unnormDualResidual_pointwise_step_zero_reg`.
- `integrable_dualComponentModel_primalIter`, `integrable_unnormDualResidual_integrand`,
  `integrable_sInf_range_primalDualQuadModel`.
- `unnormDualResidual_succ_le`, `dualInductionStep_of_eq_zero`, `dualInductionStep_of_ne_zero`,
  `exists_primalDual_induction_witness`.

## Source correspondence
Section 3.2 of `super-results.tex`: `(eq:Dk-definition)` and
`lem:switching-proximal-dual-induction`.

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17323

open Optimization

/-! ### 1. Measurability of `primalRegSubgrad` and dual model infima -/

section Measurability

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
  [MeasurableSpace Ω]

omit [SecondCountableTopology H] [CompleteSpace H] in
private lemma measurable_f_subdiff {μ₀ : Measure Ω}
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    (hg_sub : ∀ idx x,
      (∫ ξ, g idx x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (f idx w : EReal)) x)
    (idx : Fin (m + 1)) : Measurable (f idx) := by
  refine LowerSemicontinuous.measurable ?_
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have hpre : (f idx) ⁻¹' Set.Ioi c =
      ⋃ x : H, {z : H | c < f idx x + ⟪∫ ξ, g idx x ξ ∂μ₀, z - x⟫_ℝ} := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ⟨z, by simpa using hz⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    have hle := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f idx)).1 (hg_sub idx x) z
    rw [innerₗ_apply_apply, real_inner_comm] at hle
    exact hx.trans_le hle
  rw [hpre]
  exact isOpen_iUnion fun x ↦ isOpen_lt continuous_const
    (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))

private lemma measurable_eval_switch_dual {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {idx : α → Fin (m + 1)} (hidx : Measurable idx) {F : Fin (m + 1) → α → γ}
    (hF : ∀ i, Measurable (F i)) : Measurable (fun a ↦ F (idx a) a) := by
  intro s hs
  have hpre : (fun a ↦ F (idx a) a) ⁻¹' s =
      ⋃ i : Fin (m + 1), {a | idx a = i} ∩ (F i) ⁻¹' s := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx a, rfl, h⟩, fun ⟨i, hi, ha⟩ ↦ hi ▸ ha⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hidx (MeasurableSet.singleton i)).inter ((hF i) hs)

/-- Measurability of `ω ↦ primalRegSubgrad r g s α x₀ ω j` on `ℕ → Ω`. -/
theorem measurable_primalRegSubgrad {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {g : Fin (m + 1) → H → Ω → H} (hg : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    {s : H → Fin (m + 1)} (hs : Measurable s) {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (x₀ : H) (j : ℕ) : Measurable (fun ω : ℕ → Ω ↦ primalRegSubgrad r g s α x₀ ω j) := by
  cases j with
  | zero => simp [measurable_const]
  | succ i =>
    simp_rw [primalRegSubgrad_succ, primalSubgrad_def]
    have hX := measurable_primalIter hr hconv hlsc hg hs hα x₀ i
    have hX1 := measurable_primalIter hr hconv hlsc hg hs hα x₀ (i + 1)
    have hset : MeasurableSet {ω : ℕ → Ω | s (primalIter r g s α x₀ ω i) = 0} :=
      (hs.comp hX) (MeasurableSet.singleton 0)
    have hgsw : Measurable (fun ω : ℕ → Ω ↦
        g (s (primalIter r g s α x₀ ω i)) (primalIter r g s α x₀ ω i) (ω i)) :=
      measurable_eval_switch_dual (hs.comp hX) fun idx ↦
        (hg idx).comp (hX.prodMk (measurable_pi_apply i))
    have hg0 : Measurable (fun ω : ℕ → Ω ↦ g 0 (primalIter r g s α x₀ ω i) (ω i)) :=
      (hg 0).comp (hX.prodMk (measurable_pi_apply i))
    have hp : Measurable (fun ω : ℕ → Ω ↦ if s (primalIter r g s α x₀ ω i) = 0 then
        (α i)⁻¹ • (primalIter r g s α x₀ ω i - primalIter r g s α x₀ ω (i + 1)) else
        g (s (primalIter r g s α x₀ ω i)) (primalIter r g s α x₀ ω i) (ω i)) :=
      Measurable.ite hset ((hX.sub hX1).const_smul (α i)⁻¹) hgsw
    exact Measurable.ite hset (hp.sub hg0) measurable_const

/-- Measurability of `ω ↦ sInf (Set.range (dualQuadModel ... (primalIter ...) ... ω k))`. -/
theorem measurable_sInf_range_primalDualQuadModel {μ₀ : Measure Ω}
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ : H}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hs : Measurable s)
    (hg_meas : ∀ idx, Measurable (fun p : H × Ω ↦ g idx p.1 p.2))
    (hg_sub : ∀ idx x,
      (∫ ξ, g idx x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (f idx w : EReal)) x)
    (hα : ∀ k, 0 < α k) (k : ℕ) (hW : 0 < k → 0 < μ * totalDualWeight lam k) :
    Measurable (fun ω : ℕ → Ω ↦ sInf (Set.range (dualQuadModel f g r s lam μ
      (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω k))) :=
  measurable_sInf_range_dualQuadModel (measurable_f_subdiff hg_sub) hg_meas hlsc.measurable hs
    (measurable_primalIter hr hconv hlsc hg_meas hs hα x₀)
    (measurable_primalRegSubgrad hr hconv hlsc hg_meas hs hα x₀) k hW

end Measurability

/-! ### 2. Pointwise two-quadratic aggregation and dual step recurrences -/

section PointwiseDualRecurrence

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical `quadAnchor` identity for `dualQuadModel` evaluated at `(primalIter,
primalRegSubgrad)` for any `k : ℕ` (including `k = 0`). -/
theorem dualQuadModel_primalIter_eq_quadAnchor (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (lam α : ℕ → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t < k, 0 < α t) (hlam : ∀ t < k, 0 < lam t)
    (hstep : ∀ t < k, totalCurv lam μ (t + 1) * α t = lam t) (z : H) :
    dualQuadModel f g r s lam μ (primalIter r g s α x₀ ξ) (primalRegSubgrad r g s α x₀ ξ) ξ k z =
      quadAnchor (sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ξ)
        (primalRegSubgrad r g s α x₀ ξ) ξ k))) (totalCurv lam μ k)
        (primalIter r g s α x₀ ξ k) z := by
  cases k with
  | zero =>
    have h0 : dualQuadModel f g r s lam μ (primalIter r g s α x₀ ξ)
        (primalRegSubgrad r g s α x₀ ξ) ξ 0 = fun _ ↦ (0 : ℝ) :=
      funext fun w ↦ dualQuadModel_zero f g r s lam μ _ _ ξ w
    rw [h0, Set.range_const, csInf_singleton, totalCurv_zero, quadAnchor_zero_curv]
  | succ j =>
    have hW : ∀ t < j + 1, μ * (∑ i ∈ Finset.range (t + 1), lam i) ≠ 0 := fun t ht ↦ by
      have hpos := totalCurv_pos (Nat.succ_pos t) hμ fun i hi ↦
        hlam i (lt_of_lt_of_le hi ht)
      simpa only [totalCurv_def, totalDualWeight_def] using hpos.ne'
    have hstep' : ∀ t < j + 1, (μ * (∑ i ∈ Finset.range (t + 1), lam i)) * α t = lam t :=
      fun t ht ↦ by simpa only [totalCurv_def, totalDualWeight_def] using hstep t ht
    have hcong : dualQuadModel f g r s lam μ (dualIter g r s lam (fun _ ↦ 0) μ x₀ ξ)
          (dualRegSubgrad g r s lam (fun _ ↦ 0) μ x₀ ξ) ξ (j + 1) =
        dualQuadModel f g r s lam μ (primalIter r g s α x₀ ξ)
          (primalRegSubgrad r g s α x₀ ξ) ξ (j + 1) :=
      funext fun w ↦ dualQuadModel_dualIter_eq_primalIter f g r s lam α μ x₀ ξ hα hW hstep' w
    have hy_eq : dualIter g r s lam (fun _ ↦ 0) μ x₀ ξ (j + 1) =
        primalIter r g s α x₀ ξ (j + 1) :=
      dualIter_eq_primalIter_of_stepWeight g r s lam α (fun _ ↦ 0) μ 0 x₀ ξ (fun _ _ ↦ rfl) hα
        (fun t ht ↦ by simpa only [add_zero] using hW t ht)
        (fun t ht ↦ by simpa only [add_zero] using hstep' t ht)
    have hWj : 0 < μ * (∑ i ∈ Finset.range (j + 1), lam i) := by
      have hpos := totalCurv_pos (Nat.succ_pos j) hμ fun i hi ↦ hlam i hi
      simpa only [totalCurv_def, totalDualWeight_def] using hpos
    have hmin := dualQuadModel_succ_eq_sInf_add_half_mul_norm_sq_dualIter f g r s lam
      (fun _ ↦ 0) μ x₀ ξ (k := j) rfl hWj (fun _ ↦ (hlam j (Nat.lt_succ_self j)).ne') z
    dsimp only at hmin
    rw [hcong, hy_eq, ← totalDualWeight_def, ← totalCurv_def] at hmin
    rw [hmin, quadAnchor_def]

/-- Exact one-step identity for `sInf (Set.range (dualQuadModel ... (k + 1)))` when
`s (x_k) = 0`. -/
theorem sInf_range_dualQuadModel_succ_eq_of_eq_zero (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (lam α : ℕ → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t ≤ k, 0 < α t) (hlam : ∀ t ≤ k, 0 < lam t)
    (hstep : ∀ t ≤ k, totalCurv lam μ (t + 1) * α t = lam t)
    (hsk : s (primalIter r g s α x₀ ξ k) = 0) :
    let x := primalIter r g s α x₀ ξ
    let n := primalRegSubgrad r g s α x₀ ξ
    sInf (Set.range (dualQuadModel f g r s lam μ x n ξ (k + 1))) =
      sInf (Set.range (dualQuadModel f g r s lam μ x n ξ k)) +
        lam k * (f 0 (x k) + (r (x (k + 1))).toReal +
          α k * ⟪n (k + 1), g 0 (x k) (ξ k) + n (k + 1)⟫_ℝ -
          (α k / 2) * ‖g 0 (x k) (ξ k) + n (k + 1)‖ ^ 2) := by
  dsimp only
  set x := primalIter r g s α x₀ ξ
  set n := primalRegSubgrad r g s α x₀ ξ
  set v : H := g 0 (x k) (ξ k) + n (k + 1)
  have hdisp : x k - x (k + 1) = α k • v := by
    have hv_eq : primalSubgrad r g s α x₀ ξ k = v := by
      have hsk' : s (primalIter r g s α x₀ ξ k) = 0 := hsk
      simp only [v, n, primalRegSubgrad_succ, hsk', ↓reduceIte]; abel
    have hsucc := primalIter_succ_eq_sub_smul_primalSubgrad r g s α x₀ ξ (hα k le_rfl)
    change x (k + 1) = x k - α k • primalSubgrad r g s α x₀ ξ k at hsucc
    rw [hv_eq] at hsucc
    rw [hsucc, sub_sub_cancel]
  have hw_next_eq : totalCurv lam μ k + lam k * μ = totalCurv lam μ (k + 1) := by
    rw [totalCurv_succ, mul_comm μ (lam k)]
  have hw_next_pos : 0 < totalCurv lam μ k + lam k * μ := by
    rw [hw_next_eq]
    exact totalCurv_pos (Nat.succ_pos k) hμ fun i hi ↦ hlam i (Nat.lt_succ_iff.1 hi)
  let a₁ : ℝ := sInf (Set.range (dualQuadModel f g r s lam μ x n ξ k))
  let a₂ : ℝ := lam k * (f 0 (x k) + (r (x (k + 1))).toReal + ⟪n (k + 1), x k - x (k + 1)⟫_ℝ -
    ‖v‖ ^ 2 / (2 * μ))
  have hfun : dualQuadModel f g r s lam μ x n ξ (k + 1) =
      fun z : H ↦ quadAnchor a₁ (totalCurv lam μ k) (x k) z +
        quadAnchor a₂ (lam k * μ) (x k - μ⁻¹ • v) z := by
    ext z
    have hQ1 := dualQuadModel_primalIter_eq_quadAnchor f g r s lam α hμ x₀ ξ
      (fun t ht ↦ hα t ht.le) (fun t ht ↦ hlam t ht.le) (fun t ht ↦ hstep t ht.le) z
    have hQ2 : lam k * dualComponentModel f g s μ x ξ k z +
        (if s (x k) = 0 then lam k * ((r (x (k + 1))).toReal + ⟪n (k + 1), z - x (k + 1)⟫_ℝ)
          else 0) = quadAnchor a₂ (lam k * μ) (x k - μ⁻¹ • v) z := by
      simp only [hsk, ↓reduceIte, dualComponentModel_def]
      have hqt := quadMinorant_add_linear_eq_quadAnchor (c := f 0 (x k))
        (l := (r (x (k + 1))).toReal) hμ.ne' (x k) (x (k + 1)) (g 0 (x k) (ξ k)) (n (k + 1)) z
      rw [quadMinorant_def] at hqt
      have hmul := mul_quadAnchor (lam k) (f 0 (x k) + (r (x (k + 1))).toReal +
        ⟪n (k + 1), x k - x (k + 1)⟫_ℝ - ‖v‖ ^ 2 / (2 * μ)) μ (x k - μ⁻¹ • v) z
      rw [← mul_add, hqt]
      simpa only [a₂, v] using hmul
    rw [dualQuadModel_succ, add_assoc, hQ1, hQ2]
  rw [hfun, sInf_range_quadAnchor_add_quadAnchor hw_next_pos]
  have hnorm : ‖x k - (x k - μ⁻¹ • v)‖ ^ 2 = (μ⁻¹) ^ 2 * ‖v‖ ^ 2 := by
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le), mul_pow]
  have hip : ⟪n (k + 1), x k - x (k + 1)⟫_ℝ = α k * ⟪n (k + 1), v⟫_ℝ := by
    rw [hdisp, real_inner_smul_right]
  have hcurv_ne : totalCurv lam μ (k + 1) ≠ 0 := (hw_next_eq ▸ hw_next_pos).ne'
  have hα_eq : α k = lam k / totalCurv lam μ (k + 1) :=
    eq_div_of_mul_eq hcurv_ne (by rw [mul_comm]; exact hstep k le_rfl)
  have hw_prev_eq : totalCurv lam μ k = totalCurv lam μ (k + 1) - μ * lam k := by
    rw [totalCurv_succ]; ring
  rw [hnorm]
  dsimp only [a₁, a₂]
  rw [hip, hw_prev_eq, hα_eq]
  rw [show totalCurv lam μ (k + 1) - μ * lam k + lam k * μ = totalCurv lam μ (k + 1) by ring]
  field_simp [hμ.ne', hcurv_ne]
  ring

/-- Pointwise dual lower bound at feasible steps `s (x_k) = 0`:
`sInf M^{(k-1)} + λ_k (p⋆ + δ_k(xOpt)) - (λ_k α_k / 2) ‖g_0(x_k; ξ_k) + nOpt‖² ≤ sInf M^{(k)}`. -/
theorem sInf_range_dualQuadModel_succ_ge_of_eq_zero [CompleteSpace H]
    (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H) {r : H → EReal}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (s : H → Fin (m + 1)) (lam α : ℕ → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x₀ xOpt nOpt : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t ≤ k, 0 < α t) (hlam : ∀ t ≤ k, 0 < lam t)
    (hstep : ∀ t ≤ k, totalCurv lam μ (t + 1) * α t = lam t)
    (hnOpt : nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt)
    (hsk : s (primalIter r g s α x₀ ξ k) = 0) :
    let x := primalIter r g s α x₀ ξ
    let n := primalRegSubgrad r g s α x₀ ξ
    sInf (Set.range (dualQuadModel f g r s lam μ x n ξ k)) +
        lam k * (f 0 xOpt + (r xOpt).toReal + switchGap f r xOpt nOpt 0 (x k)) -
        (lam k * α k / 2) * ‖g 0 (x k) (ξ k) + nOpt‖ ^ 2 ≤
      sInf (Set.range (dualQuadModel f g r s lam μ x n ξ (k + 1))) := by
  dsimp only
  set x := primalIter r g s α x₀ ξ
  set n := primalRegSubgrad r g s α x₀ ξ
  set g₀ : H := g 0 (x k) (ξ k)
  set n₁ : H := n (k + 1)
  set v : H := g₀ + n₁
  have hr_next_ne_top : r (x (k + 1)) ≠ ⊤ :=
    apply_primalIter_succ_ne_top hr hconv hlsc g s α x₀ ξ (hα k le_rfl) hsk
  have hr_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hnOpt hr_next_ne_top
  rw [innerₗ_apply_apply, real_inner_comm] at hr_sub
  have hdisp : x (k + 1) - xOpt = (x k - xOpt) - α k • v := by
    have hv_eq : primalSubgrad r g s α x₀ ξ k = v := by
      have hsk' : s (primalIter r g s α x₀ ξ k) = 0 := hsk
      simp only [v, g₀, n₁, n, primalRegSubgrad_succ, hsk', ↓reduceIte]; abel
    have hsucc := primalIter_succ_eq_sub_smul_primalSubgrad r g s α x₀ ξ (hα k le_rfl)
    change x (k + 1) = x k - α k • primalSubgrad r g s α x₀ ξ k at hsucc
    rw [hsucc, hv_eq]; abel
  rw [hdisp, inner_sub_right, real_inner_smul_right] at hr_sub
  have hnorm_id : ‖g₀ + nOpt‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, n₁ - nOpt⟫_ℝ + ‖n₁ - nOpt‖ ^ 2 := by
    rw [show g₀ + nOpt = v - (n₁ - nOpt) by simp only [v]; abel, norm_sub_sq_real]
  have hip_id : ⟪n₁, v⟫_ℝ - ⟪nOpt, v⟫_ℝ = ⟪v, n₁ - nOpt⟫_ℝ := by
    rw [← inner_sub_left, real_inner_comm]
  have hgap : f 0 (x k) + (r xOpt).toReal + ⟪nOpt, x k - xOpt⟫_ℝ =
      f 0 xOpt + (r xOpt).toReal + switchGap f r xOpt nOpt 0 (x k) := by
    rw [switchGap_zero, relaxedObj_def, relaxedObj_self]; ring
  have hid := sInf_range_dualQuadModel_succ_eq_of_eq_zero f g r s lam α hμ x₀ ξ hα hlam hstep hsk
  change sInf (Set.range (dualQuadModel f g r s lam μ x n ξ (k + 1))) =
    sInf (Set.range (dualQuadModel f g r s lam μ x n ξ k)) +
      lam k * (f 0 (x k) + (r (x (k + 1))).toReal + α k * ⟪n₁, v⟫_ℝ - (α k / 2) * ‖v‖ ^ 2) at hid
  rw [hid]
  have hlamk : 0 ≤ lam k := (hlam k le_rfl).le
  have hαk : 0 ≤ α k := (hα k le_rfl).le
  have hquad_nn : 0 ≤ (lam k * α k / 2) * ‖n₁ - nOpt‖ ^ 2 := by positivity
  have hr_mul : lam k * ((r xOpt).toReal + ⟪nOpt, x k - xOpt⟫_ℝ - α k * ⟪nOpt, v⟫_ℝ) ≤
      lam k * (r (x (k + 1))).toReal := mul_le_mul_of_nonneg_left (by linarith) hlamk
  have hnorm_scaled : (lam k * α k / 2) * ‖g₀ + nOpt‖ ^ 2 =
      (lam k * α k / 2) * ‖v‖ ^ 2 - lam k * α k * ⟪n₁, v⟫_ℝ + lam k * α k * ⟪nOpt, v⟫_ℝ +
        (lam k * α k / 2) * ‖n₁ - nOpt‖ ^ 2 := by
    rw [hnorm_id, ← hip_id]; ring
  have hgap_scaled : lam k * (f 0 xOpt + (r xOpt).toReal + switchGap f r xOpt nOpt 0 (x k)) =
      lam k * f 0 (x k) + lam k * (r xOpt).toReal + lam k * ⟪nOpt, x k - xOpt⟫_ℝ := by
    rw [← hgap]; ring
  linarith [mul_sub (lam k) ((r xOpt).toReal + ⟪nOpt, x k - xOpt⟫_ℝ) (α k * ⟪nOpt, v⟫_ℝ),
    mul_add (lam k) (r xOpt).toReal ⟪nOpt, x k - xOpt⟫_ℝ,
    mul_add (lam k) (f 0 (x k)) ((r (x (k + 1))).toReal + α k * ⟪n₁, v⟫_ℝ - (α k / 2) * ‖v‖ ^ 2)]

/-- Exact one-step identity for `sInf (Set.range (dualQuadModel ... (k + 1)))` when
`s (x_k) ≠ 0`. -/
theorem sInf_range_dualQuadModel_succ_eq_of_ne_zero (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (lam α : ℕ → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x₀ xOpt nOpt : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t ≤ k, 0 < α t) (hlam : ∀ t ≤ k, 0 < lam t)
    (hstep : ∀ t ≤ k, totalCurv lam μ (t + 1) * α t = lam t)
    (hsk : s (primalIter r g s α x₀ ξ k) ≠ 0) :
    let x := primalIter r g s α x₀ ξ
    let n := primalRegSubgrad r g s α x₀ ξ
    sInf (Set.range (dualQuadModel f g r s lam μ x n ξ (k + 1))) =
      sInf (Set.range (dualQuadModel f g r s lam μ x n ξ k)) +
        lam k * (switchGap f r xOpt nOpt (s (x k)) (x k) + f (s (x k)) xOpt) -
        (lam k * α k / 2) * ‖g (s (x k)) (x k) (ξ k)‖ ^ 2 := by
  dsimp only
  set x := primalIter r g s α x₀ ξ
  set n := primalRegSubgrad r g s α x₀ ξ
  set gk : H := g (s (x k)) (x k) (ξ k)
  have hw_next_eq : totalCurv lam μ k + lam k * μ = totalCurv lam μ (k + 1) := by
    rw [totalCurv_succ, mul_comm μ (lam k)]
  have hw_next_pos : 0 < totalCurv lam μ k + lam k * μ := by
    rw [hw_next_eq]
    exact totalCurv_pos (Nat.succ_pos k) hμ fun i hi ↦ hlam i (Nat.lt_succ_iff.1 hi)
  let a₁ : ℝ := sInf (Set.range (dualQuadModel f g r s lam μ x n ξ k))
  let a₂ : ℝ := lam k * (f (s (x k)) (x k) - ‖gk‖ ^ 2 / (2 * μ))
  have hfun : dualQuadModel f g r s lam μ x n ξ (k + 1) =
      fun z : H ↦ quadAnchor a₁ (totalCurv lam μ k) (x k) z +
        quadAnchor a₂ (lam k * μ) (x k - μ⁻¹ • gk) z := by
    ext z
    have hQ1 := dualQuadModel_primalIter_eq_quadAnchor f g r s lam α hμ x₀ ξ
      (fun t ht ↦ hα t ht.le) (fun t ht ↦ hlam t ht.le) (fun t ht ↦ hstep t ht.le) z
    have hQ2 : lam k * dualComponentModel f g s μ x ξ k z +
        (if s (x k) = 0 then lam k * ((r (x (k + 1))).toReal + ⟪n (k + 1), z - x (k + 1)⟫_ℝ)
          else 0) = quadAnchor a₂ (lam k * μ) (x k - μ⁻¹ • gk) z := by
      simp only [hsk, ↓reduceIte, add_zero]
      rw [dualComponentModel_eq_quadAnchor f g s x ξ hμ.ne' k z,
        mul_quadAnchor (lam k) _ μ _ z]
    rw [dualQuadModel_succ, add_assoc, hQ1, hQ2]
  rw [hfun, sInf_range_quadAnchor_add_quadAnchor hw_next_pos]
  have hnorm : ‖x k - (x k - μ⁻¹ • gk)‖ ^ 2 = (μ⁻¹) ^ 2 * ‖gk‖ ^ 2 := by
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le), mul_pow]
  have hcurv_ne : totalCurv lam μ (k + 1) ≠ 0 := (hw_next_eq ▸ hw_next_pos).ne'
  have hα_eq : α k = lam k / totalCurv lam μ (k + 1) :=
    eq_div_of_mul_eq hcurv_ne (by rw [mul_comm]; exact hstep k le_rfl)
  have hw_prev_eq : totalCurv lam μ k = totalCurv lam μ (k + 1) - μ * lam k := by
    rw [totalCurv_succ]; ring
  have hgap : switchGap f r xOpt nOpt (s (x k)) (x k) + f (s (x k)) xOpt = f (s (x k)) (x k) := by
    rw [switchGap_of_ne_zero f r xOpt nOpt hsk]; ring
  rw [hnorm, hgap]
  dsimp only [a₁, a₂]
  rw [hw_prev_eq, hα_eq]
  rw [show totalCurv lam μ (k + 1) - μ * lam k + lam k * μ = totalCurv lam μ (k + 1) by ring]
  field_simp [hμ.ne', hcurv_ne]
  ring

/-- Unified pointwise dual residual one-step inequality valid for all sample paths `ω` and both
switching regimes (`s (x_k) = 0` and `s (x_k) ≠ 0`). -/
theorem unnormDualResidual_pointwise_step [CompleteSpace H]
    (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H) {r : H → EReal}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (s : H → Fin (m + 1)) (lam α : ℕ → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x₀ xOpt nOpt : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t ≤ k, 0 < α t) (hlam : ∀ t ≤ k, 0 < lam t)
    (hstep : ∀ t ≤ k, totalCurv lam μ (t + 1) * α t = lam t)
    (hnOpt : nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt) :
    let x := primalIter r g s α x₀ ξ
    let n := primalRegSubgrad r g s α x₀ ξ
    feasibleDualWeight s lam x (k + 1) * (f 0 xOpt + (r xOpt).toReal) -
        sInf (Set.range (dualQuadModel f g r s lam μ x n ξ (k + 1))) ≤
      (feasibleDualWeight s lam x k * (f 0 xOpt + (r xOpt).toReal) -
          sInf (Set.range (dualQuadModel f g r s lam μ x n ξ k))) -
        lam k * (switchGap f r xOpt nOpt (s (x k)) (x k) +
          if s (x k) = 0 then 0 else f (s (x k)) xOpt) +
        (lam k * α k / 2) * ‖g (s (x k)) (x k) (ξ k) +
          if s (x k) = 0 then nOpt else 0‖ ^ 2 := by
  dsimp only
  set x := primalIter r g s α x₀ ξ
  by_cases hsk : s (x k) = 0
  · have hge := sInf_range_dualQuadModel_succ_ge_of_eq_zero f g hr hconv hlsc s lam α hμ x₀ xOpt
      nOpt ξ hα hlam hstep hnOpt hsk
    dsimp only at hge
    rw [feasibleDualWeight_succ]
    simp only [hsk, ↓reduceIte, add_zero, add_mul]
    linarith
  · have heq := sInf_range_dualQuadModel_succ_eq_of_ne_zero f g r s lam α hμ x₀ xOpt nOpt ξ hα
      hlam hstep hsk
    dsimp only at heq
    rw [feasibleDualWeight_succ]
    simp only [hsk, ↓reduceIte, add_zero]
    rw [heq]
    linarith

/-- Pointwise dual lower bound at feasible steps `s (x_k) = 0` when `r = 0`, proved without
`[CompleteSpace H]`. -/
theorem sInf_range_dualQuadModel_succ_ge_of_eq_zero_zero_reg
    (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    (lam α : ℕ → ℝ) {μ : ℝ} (hμ : 0 < μ) (x₀ xOpt : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t ≤ k, 0 < α t) (hlam : ∀ t ≤ k, 0 < lam t)
    (hstep : ∀ t ≤ k, totalCurv lam μ (t + 1) * α t = lam t)
    (hsk : s (primalIter 0 g s α x₀ ξ k) = 0) :
    let x := primalIter 0 g s α x₀ ξ
    let n := primalRegSubgrad 0 g s α x₀ ξ
    sInf (Set.range (dualQuadModel f g 0 s lam μ x n ξ k)) +
        lam k * (f 0 xOpt + switchGap f 0 xOpt 0 0 (x k)) -
        (lam k * α k / 2) * ‖g 0 (x k) (ξ k)‖ ^ 2 ≤
      sInf (Set.range (dualQuadModel f g 0 s lam μ x n ξ (k + 1))) := by
  dsimp only
  have hid := sInf_range_dualQuadModel_succ_eq_of_eq_zero f g 0 s lam α hμ x₀ ξ hα hlam hstep hsk
  dsimp only at hid
  have hn : primalRegSubgrad 0 g s α x₀ ξ (k + 1) = 0 := by
    simp only [primalRegSubgrad_succ, hsk, ↓reduceIte,
      primalSubgrad_zero_reg g s α x₀ ξ (hα k le_rfl).ne', sub_self]
  have hr0 : ((0 : H → EReal) (primalIter 0 g s α x₀ ξ (k + 1))).toReal = 0 := by
    simp only [Pi.zero_apply, EReal.toReal_zero]
  have hsg : switchGap f 0 xOpt 0 0 (primalIter 0 g s α x₀ ξ k) =
      f 0 (primalIter 0 g s α x₀ ξ k) - f 0 xOpt := by
    rw [switchGap_zero, relaxedObj_zero_reg, relaxedObj_zero_reg]
  rw [hid, hn, hr0, hsg, inner_zero_left,
    show g 0 (primalIter 0 g s α x₀ ξ k) (ξ k) + 0 = g 0 (primalIter 0 g s α x₀ ξ k) (ξ k) from
      add_zero _]
  exact le_of_eq (by ring)

/-- Unified pointwise dual residual one-step inequality when `r = 0` (valid without
`[CompleteSpace H]`). -/
theorem unnormDualResidual_pointwise_step_zero_reg
    (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    (lam α : ℕ → ℝ) {μ : ℝ} (hμ : 0 < μ) (x₀ xOpt : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t ≤ k, 0 < α t) (hlam : ∀ t ≤ k, 0 < lam t)
    (hstep : ∀ t ≤ k, totalCurv lam μ (t + 1) * α t = lam t) :
    let x := primalIter 0 g s α x₀ ξ
    let n := primalRegSubgrad 0 g s α x₀ ξ
    feasibleDualWeight s lam x (k + 1) * f 0 xOpt -
        sInf (Set.range (dualQuadModel f g 0 s lam μ x n ξ (k + 1))) ≤
      (feasibleDualWeight s lam x k * f 0 xOpt -
          sInf (Set.range (dualQuadModel f g 0 s lam μ x n ξ k))) -
        lam k * (switchGap f 0 xOpt 0 (s (x k)) (x k) +
          if s (x k) = 0 then 0 else f (s (x k)) xOpt) +
        (lam k * α k / 2) * ‖g (s (x k)) (x k) (ξ k)‖ ^ 2 := by
  dsimp only
  set x := primalIter 0 g s α x₀ ξ
  by_cases hsk : s (x k) = 0
  · have hge := sInf_range_dualQuadModel_succ_ge_of_eq_zero_zero_reg f g s lam α hμ x₀ xOpt ξ
      hα hlam hstep hsk
    dsimp only at hge
    rw [feasibleDualWeight_succ]
    simp only [hsk, ↓reduceIte, add_zero, add_mul]
    linarith
  · have heq := sInf_range_dualQuadModel_succ_eq_of_ne_zero f g 0 s lam α hμ x₀ xOpt 0 ξ hα
      hlam hstep hsk
    dsimp only at heq
    rw [feasibleDualWeight_succ]
    simp only [hsk, ↓reduceIte, add_zero]
    rw [heq]
    linarith

end PointwiseDualRecurrence

/-! ### 3. Product-measure integrability of dual components and model infima -/

section DualIntegrability

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
  [MeasurableSpace Ω]

/-- Product-measure integrability of `ω ↦ lam i * dualComponentModel ... i y` over
`Measure.infinitePi (fun _ : ℕ ↦ μ₀)` under Assumptions A and C (without pathwise subgradient
containment). -/
theorem integrable_dualComponentModel_primalIter {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} (lam : ℕ → ℝ) {μ : ℝ} {x₀ y n_y : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ idx : Fin (m + 1), StrongConvexOn Set.univ μ (f idx))
    (hs_meas : Measurable s) (hg_meas : ∀ idx, Measurable (fun p : H × Ω ↦ g idx p.1 p.2))
    (hg_int : ∀ idx x, Integrable (g idx x) μ₀)
    (hg_sub : ∀ idx x,
      (∫ ξ, g idx x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (f idx w : EReal)) x)
    (hα : ∀ k, 0 < α k) (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (i : ℕ) :
    Integrable (fun ω ↦ lam i * dualComponentModel f g s μ (primalIter r g s α x₀ ω) ω i y)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hf_meas := measurable_f_subdiff hg_sub
  have hX := measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ i
  have hmeas : Measurable (fun ω : ℕ → Ω ↦
      lam i * dualComponentModel f g s μ (primalIter r g s α x₀ ω) ω i y) := by
    simp_rw [dualComponentModel_def]
    have hfi : Measurable (fun ω ↦ f (s (primalIter r g s α x₀ ω i)) (primalIter r g s α x₀ ω i)) :=
      measurable_eval_switch_dual (hs_meas.comp hX) fun idx ↦ (hf_meas idx).comp hX
    have hgi : Measurable (fun ω ↦
        g (s (primalIter r g s α x₀ ω i)) (primalIter r g s α x₀ ω i) (ω i)) :=
      measurable_eval_switch_dual (hs_meas.comp hX) fun idx ↦
        (hg_meas idx).comp (hX.prodMk (measurable_pi_apply i))
    have hdiff : Measurable (fun ω ↦ y - primalIter r g s α x₀ ω i) := measurable_const.sub hX
    have hinn : Measurable (fun ω ↦
        ⟪g (s (primalIter r g s α x₀ ω i)) (primalIter r g s α x₀ ω i) (ω i),
          y - primalIter r g s α x₀ ω i⟫_ℝ) :=
      continuous_inner.measurable2 hgi hdiff
    have hsq : Measurable (fun ω ↦ (μ / 2) * ‖y - primalIter r g s α x₀ ω i‖ ^ 2) :=
      (hdiff.norm.pow_const 2).const_mul (μ / 2)
    exact ((hfi.add hinn).add hsq).const_mul (lam i)
  have hδ := integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα hn
    hC i
  have h1 := integrable_primalIter_sub_norm hr hconv hlsc hμ.le hf hs_meas hg_meas hg_int hg_sub hα
    hn hC i
  have h2 := integrable_primalIter_sub_norm_sq hr hconv hlsc hμ.le hf hs_meas hg_meas hg_int hg_sub
    hα hn hC i
  have hg2 := integrable_g_norm_sq_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα
    hn hC i
  let Cf : ℝ := Finset.univ.sup' Finset.univ_nonempty fun idx : Fin (m + 1) ↦ |f idx y|
  let dom : (ℕ → Ω) → ℝ := fun ω ↦ |lam i| * (|switchGap f r y n_y (s (primalIter r g s α x₀ ω i))
      (primalIter r g s α x₀ ω i)| + Cf + ‖n_y‖ * ‖primalIter r g s α x₀ ω i - y‖ +
      (‖g (s (primalIter r g s α x₀ ω i)) (primalIter r g s α x₀ ω i) (ω i)‖ ^ 2 +
        ‖primalIter r g s α x₀ ω i - y‖ ^ 2) / 2 +
      (μ / 2) * ‖primalIter r g s α x₀ ω i - y‖ ^ 2)
  have hdom_int : Integrable dom P := by
    refine (((((hδ.abs.add (integrable_const Cf)).add (h1.const_mul _)).add
      ((hg2.add h2).div_const 2)).add (h2.const_mul _)).const_mul |lam i|)
  refine hdom_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  set xk := primalIter r g s α x₀ ω i
  set gk := g (s xk) xk (ω i)
  have hf_bd : |f (s xk) xk| ≤ |switchGap f r y n_y (s xk) xk| + Cf + ‖n_y‖ * ‖xk - y‖ := by
    have hCf : |f (s xk) y| ≤ Cf := Finset.le_sup' (fun idx ↦ |f idx y|) (Finset.mem_univ (s xk))
    by_cases hsk : s xk = 0
    · have hid : f 0 xk = switchGap f r y n_y 0 xk + f 0 y - ⟪n_y, xk - y⟫_ℝ := by
        rw [switchGap_zero, relaxedObj_def, relaxedObj_self]; ring
      have hCf0 : |f 0 y| ≤ Cf := hsk ▸ hCf
      have hcs : |⟪n_y, xk - y⟫_ℝ| ≤ ‖n_y‖ * ‖xk - y‖ := abs_real_inner_le_norm _ _
      have habs : |f 0 xk| ≤ |switchGap f r y n_y 0 xk| + |f 0 y| + |⟪n_y, xk - y⟫_ℝ| := by
        rw [hid]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [hsk]; linarith
    · have hid : f (s xk) xk = switchGap f r y n_y (s xk) xk + f (s xk) y := by
        rw [switchGap_of_ne_zero f r y n_y hsk]; ring
      have habs : |f (s xk) xk| ≤ |switchGap f r y n_y (s xk) xk| + |f (s xk) y| := by
        rw [hid]; exact abs_add_le _ _
      have hnn : 0 ≤ ‖n_y‖ * ‖xk - y‖ := by positivity
      linarith
  have hip_bd : |⟪gk, y - xk⟫_ℝ| ≤ (‖gk‖ ^ 2 + ‖xk - y‖ ^ 2) / 2 := by
    have hcs : |⟪gk, y - xk⟫_ℝ| ≤ ‖gk‖ * ‖xk - y‖ := by
      simpa only [norm_sub_rev y xk] using abs_real_inner_le_norm gk (y - xk)
    have hsq : 0 ≤ (‖gk‖ - ‖xk - y‖) ^ 2 := sq_nonneg _
    linarith
  have hcomp_bd : |dualComponentModel f g s μ (primalIter r g s α x₀ ω) ω i y| ≤
      |switchGap f r y n_y (s xk) xk| + Cf + ‖n_y‖ * ‖xk - y‖ +
        (‖gk‖ ^ 2 + ‖xk - y‖ ^ 2) / 2 + (μ / 2) * ‖xk - y‖ ^ 2 := by
    rw [dualComponentModel_def]
    change |f (s xk) xk + ⟪gk, y - xk⟫_ℝ + (μ / 2) * ‖y - xk‖ ^ 2| ≤ _
    have h3 : (μ / 2) * ‖y - xk‖ ^ 2 = (μ / 2) * ‖xk - y‖ ^ 2 := by rw [norm_sub_rev]
    have hnn3 : |(μ / 2) * ‖y - xk‖ ^ 2| = (μ / 2) * ‖xk - y‖ ^ 2 := by
      rw [h3, abs_of_nonneg (by positivity)]
    calc |f (s xk) xk + ⟪gk, y - xk⟫_ℝ + (μ / 2) * ‖y - xk‖ ^ 2|
        ≤ |f (s xk) xk + ⟪gk, y - xk⟫_ℝ| + |(μ / 2) * ‖y - xk‖ ^ 2| := abs_add_le _ _
      _ ≤ |f (s xk) xk| + |⟪gk, y - xk⟫_ℝ| + (μ / 2) * ‖xk - y‖ ^ 2 := by
          rw [hnn3]; exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hcomp_bd (abs_nonneg _)

/-- Product-measure integrability of the dual residual integrand
`ω ↦ feasibleDualWeight ... k * (f 0 xOpt + (r xOpt).toReal) - sInf (Set.range (dualQuadModel ...))`
over `Measure.infinitePi (fun _ : ℕ ↦ μ₀)`. -/
theorem integrable_unnormDualResidual_integrand {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hnOpt : nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt)
    (hC : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀) (k : ℕ) :
    Integrable (fun ω ↦ feasibleDualWeight s lam (primalIter r g s α x₀ ω) k *
        (f 0 xOpt + (r xOpt).toReal) -
      sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
        (primalRegSubgrad r g s α x₀ ω) ω k))) (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hX_meas : ∀ i, Measurable (fun ω ↦ primalIter r g s α x₀ ω i) :=
    measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀
  have hfeas_meas : Measurable (fun ω : ℕ → Ω ↦
      feasibleDualWeight s lam (primalIter r g s α x₀ ω) k) := by
    simp_rw [feasibleDualWeight_def]
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact (hs_meas.comp (hX_meas i)) (MeasurableSet.singleton 0)
  have hsInf_meas : Measurable (fun ω : ℕ → Ω ↦ sInf (Set.range (dualQuadModel f g r s lam μ
      (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω k))) :=
    measurable_sInf_range_primalDualQuadModel hr hconv hlsc hs_meas hg_meas hg_sub hα k fun hk ↦
      mul_pos hμ (totalDualWeight_pos hk fun i _ ↦ hlam i)
  have hmeas : Measurable (fun ω : ℕ → Ω ↦
      feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * (f 0 xOpt + (r xOpt).toReal) -
        sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
          (primalRegSubgrad r g s α x₀ ω) ω k))) :=
    (hfeas_meas.mul_const (f 0 xOpt + (r xOpt).toReal)).sub hsInf_meas
  let Cf : ℝ := Finset.univ.sup' Finset.univ_nonempty fun idx : Fin (m + 1) ↦ |f idx xOpt|
  let lowerBound : (ℕ → Ω) → ℝ := fun ω ↦ totalDualWeight lam k * |f 0 xOpt| +
    ∑ i ∈ Finset.range k, |lam i * dualComponentModel f g s μ (primalIter r g s α x₀ ω) ω i xOpt|
  let upperBound : ℕ → (ℕ → Ω) → ℝ := fun N ω ↦ ∑ i ∈ Finset.range N, (lam i *
      |switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω i)) (primalIter r g s α x₀ ω i)| +
      lam i * Cf + (lam i * α i / 2) * ‖g (s (primalIter r g s α x₀ ω i))
        (primalIter r g s α x₀ ω i) (ω i) +
        if s (primalIter r g s α x₀ ω i) = 0 then nOpt else 0‖ ^ 2)
  have hlow_int : Integrable lowerBound P := by
    refine (integrable_const _).add (integrable_finsetSum _ fun i _ ↦ ?_)
    exact (integrable_dualComponentModel_primalIter lam hr hconv hlsc hμ hf hs_meas hg_meas
      hg_int hg_sub hα hnOpt hC i).abs
  have hupp_int : Integrable (upperBound k) P := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hδ := integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub
      hα hnOpt hC i
    have hgn := integrable_g_add_norm_sq_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int
      hg_sub hα hnOpt hC i
    exact ((hδ.abs.const_mul _).add (integrable_const _)).add (hgn.const_mul _)
  refine (hlow_int.add hupp_int).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hxOpt_top : r xOpt ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hnOpt
  have hW : 0 < k → 0 < μ * totalDualWeight lam k := fun hk ↦
    mul_pos hμ (totalDualWeight_pos hk fun i _ ↦ hlam i)
  have hbdd := bddBelow_range_dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
    (primalRegSubgrad r g s α x₀ ω) ω hW
  have hsInf_le : sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
      (primalRegSubgrad r g s α x₀ ω) ω k)) ≤
      (∑ i ∈ Finset.range k, lam i * dualComponentModel f g s μ (primalIter r g s α x₀ ω) ω i
        xOpt) + feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * (r xOpt).toReal := by
    refine (csInf_le hbdd ⟨xOpt, rfl⟩).trans ?_
    rw [dualQuadModel_def, dualLinearizedRegModel_def]
    refine add_le_add_right ?_ _
    rw [feasibleDualWeight_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    by_cases hsi : s (primalIter r g s α x₀ ω i) = 0
    · simp only [hsi, ↓reduceIte]
      have hn_i : primalRegSubgrad r g s α x₀ ω (i + 1) ∈
          TauCeti.subdifferential (innerₗ H) r (primalIter r g s α x₀ ω (i + 1)) := by
        rw [primalRegSubgrad_succ]; simp only [hsi, ↓reduceIte]
        exact primalSubgrad_sub_mem_subdifferential hr hconv hlsc g s α x₀ ω (hα i) hsi
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hn_i hxOpt_top
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      exact mul_le_mul_of_nonneg_left hsub (hlam i).le
    · simp [hsi]
  have hlow_res : -lowerBound ω ≤ feasibleDualWeight s lam (primalIter r g s α x₀ ω) k *
      (f 0 xOpt + (r xOpt).toReal) - sInf (Set.range (dualQuadModel f g r s lam μ
        (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω k)) := by
    have hfeas_le : -(feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * f 0 xOpt) ≤
        totalDualWeight lam k * |f 0 xOpt| := by
      have h0 : 0 ≤ feasibleDualWeight s lam (primalIter r g s α x₀ ω) k :=
        feasibleDualWeight_nonneg fun i _ ↦ (hlam i).le
      have h1 : feasibleDualWeight s lam (primalIter r g s α x₀ ω) k ≤ totalDualWeight lam k :=
        feasibleDualWeight_le_totalDualWeight fun i _ ↦ (hlam i).le
      have h2 : |feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * f 0 xOpt| ≤
          totalDualWeight lam k * |f 0 xOpt| := by
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      exact (neg_le_abs _).trans h2
    have hsum_le : ∑ i ∈ Finset.range k, lam i * dualComponentModel f g s μ
          (primalIter r g s α x₀ ω) ω i xOpt ≤
        ∑ i ∈ Finset.range k, |lam i * dualComponentModel f g s μ
          (primalIter r g s α x₀ ω) ω i xOpt| :=
      Finset.sum_le_sum fun i _ ↦ le_abs_self _
    dsimp only [lowerBound]
    linarith
  have hupp_res_all : ∀ N : ℕ, feasibleDualWeight s lam (primalIter r g s α x₀ ω) N *
      (f 0 xOpt + (r xOpt).toReal) - sInf (Set.range (dualQuadModel f g r s lam μ
        (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω N)) ≤ upperBound N ω := by
    intro N
    induction N with
    | zero =>
      have h0 : dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
          (primalRegSubgrad r g s α x₀ ω) ω 0 = fun _ ↦ (0 : ℝ) :=
        funext fun w ↦ dualQuadModel_zero f g r s lam μ _ _ ω w
      simp [upperBound, h0]
    | succ N ih =>
      have hstep_N := unnormDualResidual_pointwise_step f g hr hconv hlsc s lam α hμ x₀ xOpt nOpt ω
        (k := N) (fun t _ ↦ hα t) (fun t _ ↦ hlam t) (fun t _ ↦ hstep t) hnOpt
      dsimp only at hstep_N
      have hlamN : 0 ≤ lam N := (hlam N).le
      have hf_N : -(if s (primalIter r g s α x₀ ω N) = 0 then 0 else
          f (s (primalIter r g s α x₀ ω N)) xOpt) ≤ Cf := by
        split_ifs
        · simp only [neg_zero]
          exact (abs_nonneg _).trans (Finset.le_sup' (fun idx ↦ |f idx xOpt|) (Finset.mem_univ 0))
        · exact (neg_le_abs _).trans
            (Finset.le_sup' (fun idx ↦ |f idx xOpt|) (Finset.mem_univ _))
      have hδ_N : -switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω N))
            (primalIter r g s α x₀ ω N) ≤
          |switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω N))
            (primalIter r g s α x₀ ω N)| := neg_le_abs _
      have hmul_N : -lam N * (switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω N))
            (primalIter r g s α x₀ ω N) +
          if s (primalIter r g s α x₀ ω N) = 0 then 0 else f (s (primalIter r g s α x₀ ω N)) xOpt) ≤
          lam N * |switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω N))
            (primalIter r g s α x₀ ω N)| + lam N * Cf := by
        nlinarith
      have hupp_succ : upperBound (N + 1) ω = upperBound N ω + (lam N *
          |switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω N)) (primalIter r g s α x₀ ω N)| +
          lam N * Cf + (lam N * α N / 2) * ‖g (s (primalIter r g s α x₀ ω N))
            (primalIter r g s α x₀ ω N) (ω N) +
            if s (primalIter r g s α x₀ ω N) = 0 then nOpt else 0‖ ^ 2) :=
        Finset.sum_range_succ _ N
      linarith
  have hupp_res := hupp_res_all k
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.add_apply]
  have hlow_nn : 0 ≤ lowerBound ω := by
    refine add_nonneg (mul_nonneg (totalDualWeight_nonneg fun i _ ↦ (hlam i).le) (abs_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  have hupp_nn : 0 ≤ upperBound k ω := by
    refine Finset.sum_nonneg fun i _ ↦ add_nonneg (add_nonneg (mul_nonneg (hlam i).le
      (abs_nonneg _)) (mul_nonneg (hlam i).le ((abs_nonneg _).trans
      (Finset.le_sup' (fun idx ↦ |f idx xOpt|) (Finset.mem_univ 0)))))
      (mul_nonneg (div_nonneg (mul_nonneg (hlam i).le (hα i).le) zero_le_two) (sq_nonneg _))
  exact ⟨by linarith, by linarith⟩

/-- Product-measure integrability of `ω ↦ sInf (Set.range (dualQuadModel ... (primalIter ...) ...))`
over `Measure.infinitePi (fun _ : ℕ ↦ μ₀)`. -/
theorem integrable_sInf_range_primalDualQuadModel {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hnOpt : nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt)
    (hC : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀) (k : ℕ) :
    Integrable (fun ω ↦ sInf (Set.range (dualQuadModel f g r s lam μ
      (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω k)))
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hX_meas : ∀ i, Measurable (fun ω ↦ primalIter r g s α x₀ ω i) :=
    measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀
  have hfeas_meas : Measurable (fun ω : ℕ → Ω ↦
      feasibleDualWeight s lam (primalIter r g s α x₀ ω) k) := by
    simp_rw [feasibleDualWeight_def]
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact (hs_meas.comp (hX_meas i)) (MeasurableSet.singleton 0)
  have hfeas_int : Integrable (fun ω ↦
      feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * (f 0 xOpt + (r xOpt).toReal)) P := by
    refine Integrable.of_bound (hfeas_meas.mul_const _).aestronglyMeasurable
      (totalDualWeight lam k * |f 0 xOpt + (r xOpt).toReal|) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (feasibleDualWeight_nonneg fun i _ ↦ (hlam i).le)]
    exact mul_le_mul_of_nonneg_right (feasibleDualWeight_le_totalDualWeight fun i _ ↦ (hlam i).le)
      (abs_nonneg _)
  have hres := integrable_unnormDualResidual_integrand hr hconv hlsc hμ hf hs_meas hg_meas hg_int
    hg_sub hα hlam hstep hnOpt hC k
  refine (hfeas_int.sub hres).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.sub_apply]
  ring

end DualIntegrability

/-! ### 4. Dual induction lemma (`lem:switching-proximal-dual-induction`) -/

section DualInduction

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω]

/-- **Unified stochastic dual induction lemma (`lem:switching-proximal-dual-induction`)**:
for any random or deterministic switching rule `s`,
`D_{k+1} ≤ D_k - (λ_k / 2) * ((2 - L₁ α_k) E[δ_k(xOpt)] + 2 E[1_{s≠0} f_s(xOpt)] - L₀² α_k)`. -/
theorem unnormDualResidual_succ_le {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hnOpt : nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt)
    (hC : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀) (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    unnormDualResidual P f g r s α lam μ x₀ xOpt (k + 1) ≤
      unnormDualResidual P f g r s α lam μ x₀ xOpt k - (lam k / 2) * ((2 - L₁ * α k) *
        (∫ ω, switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω k))
          (primalIter r g s α x₀ ω k) ∂P) +
        2 * (∫ ω, (if s (primalIter r g s α x₀ ω k) = 0 then (0 : ℝ) else
          f (s (primalIter r g s α x₀ ω k)) xOpt) ∂P) - L₀ ^ 2 * α k) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let X : (ℕ → Ω) → H := fun ω ↦ primalIter r g s α x₀ ω k
  have hX_meas : Measurable X := measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k
  have hX_dep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂ :=
    fun _ _ hξ ↦ primalIter_eq_of_eqOn_lt r g s α x₀ k hξ
  let Φ : H → Ω → ℝ := fun x ξ ↦ ‖g (s x) x ξ + if s x = 0 then nOpt else 0‖ ^ 2
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hsw : Measurable (fun p : H × Ω ↦ g (s p.1) p.1 p.2) :=
      measurable_eval_switch_dual (hs_meas.comp measurable_fst) hg_meas
    have hshift : Measurable (fun p : H × Ω ↦ if s p.1 = 0 then nOpt else 0) :=
      Measurable.ite ((hs_meas.comp measurable_fst) (MeasurableSet.singleton 0))
        measurable_const measurable_const
    exact (hsw.add hshift).norm.pow_const 2
  have h_res_next := integrable_unnormDualResidual_integrand hr hconv hlsc hμ hf hs_meas hg_meas
    hg_int hg_sub hα hlam hstep hnOpt hC (k + 1)
  have h_res_cur := integrable_unnormDualResidual_integrand hr hconv hlsc hμ hf hs_meas hg_meas
    hg_int hg_sub hα hlam hstep hnOpt hC k
  have hδ_int := integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int
    hg_sub hα hnOpt hC k
  have hg_sq_int := integrable_g_add_norm_sq_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int
    hg_sub hα hnOpt hC k
  let pen : (ℕ → Ω) → ℝ := fun ω ↦
    if s (X ω) = 0 then 0 else f (s (X ω)) xOpt
  have hpen_meas : Measurable pen := by
    have hfsw : Measurable (fun ω : ℕ → Ω ↦ f (s (X ω)) xOpt) :=
      measurable_eval_switch_dual (F := fun idx _ ↦ f idx xOpt) (hs_meas.comp hX_meas)
        fun _ ↦ measurable_const
    exact Measurable.ite ((hs_meas.comp hX_meas) (MeasurableSet.singleton 0)) measurable_const hfsw
  let Cf : ℝ := Finset.univ.sup' Finset.univ_nonempty fun idx : Fin (m + 1) ↦ |f idx xOpt|
  have hpen_int : Integrable pen P :=
    Integrable.of_bound hpen_meas.aestronglyMeasurable Cf (Eventually.of_forall fun ω ↦ by
      dsimp only [pen]
      split_ifs
      · simpa only [norm_zero] using (abs_nonneg _).trans
          (Finset.le_sup' (fun idx ↦ |f idx xOpt|) (Finset.mem_univ 0))
      · exact Finset.le_sup' (fun idx ↦ |f idx xOpt|) (Finset.mem_univ _))
  let rhs_pw : (ℕ → Ω) → ℝ := fun ω ↦
    (feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * (f 0 xOpt + (r xOpt).toReal) -
      sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
        (primalRegSubgrad r g s α x₀ ω) ω k))) -
    lam k * (switchGap f r xOpt nOpt (s (X ω)) (X ω) + pen ω) +
    (lam k * α k / 2) * Φ (X ω) (ω k)
  have hrhs_int : Integrable rhs_pw P :=
    (h_res_cur.sub ((hδ_int.add hpen_int).const_mul _)).add (hg_sq_int.const_mul _)
  have hint_mono := integral_mono h_res_next hrhs_int fun ω ↦
    unnormDualResidual_pointwise_step f g hr hconv hlsc s lam α hμ x₀ xOpt nOpt ω
      (fun t _ ↦ hα t) (fun t _ ↦ hlam t) (fun t _ ↦ hstep t) hnOpt
  have htower := integral_comp_eval_eq_of_eqOn_lt μ₀ hX_meas k hX_dep hΦ_meas hg_sq_int
  have hcond_int := integrable_integral_comp_eval_of_eqOn_lt μ₀ hX_meas k hX_dep hΦ_meas hg_sq_int
  have hcond_ub : ∫ ω, (∫ ξ, Φ (X ω) ξ ∂μ₀) ∂P ≤
      L₀ ^ 2 + L₁ * ∫ ω, switchGap f r xOpt nOpt (s (X ω)) (X ω) ∂P := by
    have hpw : ∀ ω, ∫ ξ, Φ (X ω) ξ ∂μ₀ ≤ L₀ ^ 2 + L₁ * switchGap f r xOpt nOpt (s (X ω)) (X ω) :=
      fun ω ↦ by
        have hCω := hC.at_iter k ω
        dsimp only [Φ]
        by_cases hs : s (X ω) = 0
        · simp only [hs, ↓reduceIte]; exact hCω.le_of_eq_zero hs
        · simp only [hs, ↓reduceIte, add_zero]; exact hCω.le_of_ne_zero hs
    have hle := integral_mono hcond_int ((integrable_const (L₀ ^ 2)).add (hδ_int.const_mul L₁)) hpw
    simp only [Pi.add_apply] at hle
    rw [integral_add (integrable_const _) (hδ_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hle
    exact hle
  have hrhs_eval : ∫ ω, rhs_pw ω ∂P =
      unnormDualResidual P f g r s α lam μ x₀ xOpt k -
        lam k * ((∫ ω, switchGap f r xOpt nOpt (s (X ω)) (X ω) ∂P) + ∫ ω, pen ω ∂P) +
        (lam k * α k / 2) * ∫ ω, Φ (X ω) (ω k) ∂P := by
    have ha : (∫ ω, rhs_pw ω ∂P) =
        (∫ ω, ((feasibleDualWeight s lam (primalIter r g s α x₀ ω) k * (f 0 xOpt + (r xOpt).toReal)
            - sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
              (primalRegSubgrad r g s α x₀ ω) ω k))) -
          lam k * (switchGap f r xOpt nOpt (s (X ω)) (X ω) + pen ω)) ∂P) +
        ∫ ω, (lam k * α k / 2) * Φ (X ω) (ω k) ∂P :=
      integral_add (h_res_cur.sub ((hδ_int.add hpen_int).const_mul (lam k)))
        (hg_sq_int.const_mul (lam k * α k / 2))
    have hb : (∫ ω, ((feasibleDualWeight s lam (primalIter r g s α x₀ ω) k *
            (f 0 xOpt + (r xOpt).toReal) -
          sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
            (primalRegSubgrad r g s α x₀ ω) ω k))) -
          lam k * (switchGap f r xOpt nOpt (s (X ω)) (X ω) + pen ω)) ∂P) =
        unnormDualResidual P f g r s α lam μ x₀ xOpt k -
          ∫ ω, lam k * (switchGap f r xOpt nOpt (s (X ω)) (X ω) + pen ω) ∂P :=
      integral_sub h_res_cur ((hδ_int.add hpen_int).const_mul (lam k))
    have hc : (∫ ω, (switchGap f r xOpt nOpt (s (X ω)) (X ω) + pen ω) ∂P) =
        (∫ ω, switchGap f r xOpt nOpt (s (X ω)) (X ω) ∂P) + ∫ ω, pen ω ∂P :=
      integral_add hδ_int hpen_int
    rw [ha, hb, integral_const_mul, integral_const_mul, hc]
  change unnormDualResidual P f g r s α lam μ x₀ xOpt (k + 1) ≤ ∫ ω, rhs_pw ω ∂P at hint_mono
  rw [hrhs_eval, htower] at hint_mono
  have hlamα : 0 ≤ lam k * α k / 2 := div_nonneg (mul_nonneg (hlam k).le (hα k).le) zero_le_two
  nlinarith

/-- **Dual induction lemma (`lem:switching-proximal-dual-induction`, feasible branch)**: when
`s (x_k ω) = 0` everywhere, `D_{k+1} ≤ D_k - (λ_k / 2) * ((2 - L₁ α_k) E[δ_k(xOpt)] - L₀² α_k)`. -/
theorem dualInductionStep_of_eq_zero {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hnOpt : nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt)
    (hC : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀) (k : ℕ)
    (hsk : ∀ ω, s (primalIter r g s α x₀ ω k) = 0) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    unnormDualResidual P f g r s α lam μ x₀ xOpt (k + 1) ≤
      unnormDualResidual P f g r s α lam μ x₀ xOpt k - (lam k / 2) * ((2 - L₁ * α k) *
        (∫ ω, switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω k))
          (primalIter r g s α x₀ ω k) ∂P) - L₀ ^ 2 * α k) := by
  have h := unnormDualResidual_succ_le hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα hlam
    hstep hnOpt hC k
  dsimp only at h ⊢
  simpa only [hsk, ↓reduceIte, integral_zero, mul_zero, add_zero] using h

/-- **Dual induction lemma (`lem:switching-proximal-dual-induction`, infeasible branch)**: when
`s (x_k ω) ≠ 0` everywhere,
`D_{k+1} ≤ D_k - (λ_k / 2) * ((2 - L₁ α_k) E[δ_k(xOpt)] + 2 E[f_{s(x_k)}(xOpt)] - L₀² α_k)`. -/
theorem dualInductionStep_of_ne_zero {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i))
    (hs_meas : Measurable s) (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hg_int : ∀ i x, Integrable (g i x) μ₀)
    (hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hnOpt : nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt)
    (hC : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀) (k : ℕ)
    (hsk : ∀ ω, s (primalIter r g s α x₀ ω k) ≠ 0) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    unnormDualResidual P f g r s α lam μ x₀ xOpt (k + 1) ≤
      unnormDualResidual P f g r s α lam μ x₀ xOpt k - (lam k / 2) * ((2 - L₁ * α k) *
        (∫ ω, switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω k))
          (primalIter r g s α x₀ ω k) ∂P) +
        2 * (∫ ω, f (s (primalIter r g s α x₀ ω k)) xOpt ∂P) - L₀ ^ 2 * α k) := by
  have h := unnormDualResidual_succ_le hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα hlam
    hstep hnOpt hC k
  dsimp only at h ⊢
  simpa only [hsk, ↓reduceIte] using h

end DualInduction

/-! ### 5. Non-vacuity and strictness witness on `[Nontrivial H]` -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H] [Nontrivial H]

/-- **`[Nontrivial H]` witness for `primalInductionStep` and `dualInductionStep_of_eq_zero`**:
for `f 0 x = (1 / 2) * ‖x‖ ^ 2` (`μ = 1 / 2`), `r = 0`, `λ_k = k + 1`, `α_k = 4 / (k + 2)`,
`L₀ = 0`, `L₁ = 2`, starting from `x₀ ≠ 0`, both `R_1` and `D_1` are strictly positive (`R_1 =
‖x₀‖ ^ 2 / 4`, `D_1 = ‖x₀‖ ^ 2 / 2`) while `R_1` satisfies strict inequality in
`primalInductionStep` and `D_1` satisfies `dualInductionStep_of_eq_zero`. -/
theorem exists_primalDual_induction_witness :
    let μ₀ : Measure Unit := Measure.dirac ()
    let f : Fin 1 → H → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : Fin 1 → H → Unit → H := fun _ x _ ↦ x
    let s : H → Fin 1 := fun _ ↦ 0
    let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 2)
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    ∃ x₀ : H, x₀ ≠ 0 ∧
      unnormDistSq P 0 g s α lam (1 / 2) x₀ 0 1 = ‖x₀‖ ^ 2 / 4 ∧
      unnormDistSq P 0 g s α lam (1 / 2) x₀ 0 1 <
        unnormDistSq P 0 g s α lam (1 / 2) x₀ 0 0 - (lam 0 / 2) * ((2 - 2 * α 0) *
          (∫ ω, switchGap f 0 0 0 (s (primalIter 0 g s α x₀ ω 0))
            (primalIter 0 g s α x₀ ω 0) ∂P) - 0 ^ 2 * α 0) ∧
      unnormDualResidual P f g 0 s α lam (1 / 2) x₀ 0 1 = ‖x₀‖ ^ 2 / 2 ∧
      unnormDualResidual P f g 0 s α lam (1 / 2) x₀ 0 1 ≤
        unnormDualResidual P f g 0 s α lam (1 / 2) x₀ 0 0 - (lam 0 / 2) * ((2 - 2 * α 0) *
          (∫ ω, switchGap f 0 0 0 (s (primalIter 0 g s α x₀ ω 0))
            (primalIter 0 g s α x₀ ω 0) ∂P) - 0 ^ 2 * α 0) := by
  dsimp only
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let μ₀ : Measure Unit := Measure.dirac ()
  let f : Fin 1 → H → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
  let g : Fin 1 → H → Unit → H := fun _ x _ ↦ x
  let s : H → Fin 1 := fun _ ↦ 0
  let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 2)
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hf_sc : ∀ i : Fin 1, StrongConvexOn Set.univ (1 / 2) (f i) := fun i ↦ by
    have heq : f i = quadAnchor (0 : ℝ) 1 (0 : H) := by ext x; simp [f, quadAnchor_def]; ring
    rw [heq]
    exact (strongConvexOn_quadAnchor (0 : ℝ) 1 (0 : H)).mono (by norm_num)
  have hr_prop : TauCeti.IsProper (0 : H → EReal) := TauCeti.isProper_coe (0 : H → ℝ)
  have hr_conv : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp₁ hp₂ ⊢
    exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)
  have hg_int : ∀ i x, Integrable (g i x) μ₀ := fun _ _ ↦ integrable_const _
  have hg_sub : ∀ i x,
      (∫ ξ, g i x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x :=
    fun i x ↦ (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f i)).2 fun z ↦ by
      simp only [μ₀, g, f, integral_dirac, innerₗ_apply_apply, real_inner_comm]
      have hsq : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real z x] at hsq
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have hcomm : ⟪x, z⟫_ℝ = ⟪z, x⟫_ℝ := real_inner_comm z x
      linarith
  have hC : HasSubgradQuadGrowth μ₀ f g 0 s 0 0 0 2 α x₀ := fun k ξ ↦ ⟨by norm_num, fun _ ↦
    ⟨by simp [g], by
      simp [μ₀, g, f, switchGap_zero, relaxedObj_def]
      linarith [sq_nonneg ‖primalIter 0 g s α x₀ ξ k‖]⟩,
    fun hs_ne ↦ absurd (Fin.eq_zero _) hs_ne⟩
  have hn0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (0 : H → EReal) 0 := by
    rw [TauCeti.mem_subdifferential_iff]; exact ⟨by simp, by simp, fun _ ↦ by simp⟩
  have hstep : ∀ t, totalCurv lam (1 / 2) (t + 1) * α t = lam t := fun t ↦ by
    rw [totalCurv_def, totalDualWeight_linear]
    simp only [α, lam]; push_cast
    field_simp [(by positivity : (t : ℝ) + 1 + 1 ≠ 0)]; ring
  have hdual := dualInductionStep_of_eq_zero hr_prop hr_conv lowerSemicontinuous_const
    (by norm_num : (0 : ℝ) < 1 / 2) hf_sc measurable_const (fun _ ↦ measurable_fst) hg_int
    hg_sub (fun _ ↦ by dsimp [α]; positivity) (fun _ ↦ by dsimp [lam]; positivity) hstep hn0 hC 0
    fun _ ↦ rfl
  have hx1 : ∀ ω, primalIter (0 : H → EReal) g s α x₀ ω 1 = -x₀ := fun ω ↦ by
    rw [primalIter_succ, primalStep_zero_reg, primalIter_zero]
    simp only [g, α, Nat.cast_zero, zero_add]
    rw [show (4 / 2 : ℝ) • x₀ = (2 : ℝ) • x₀ by norm_num, two_smul]
    abel
  have hR1 : unnormDistSq P 0 g s α lam (1 / 2) x₀ 0 1 = ‖x₀‖ ^ 2 / 4 := by
    rw [unnormDistSq_def]
    have hcurv1 : totalCurv lam (1 / 2) 1 = 1 / 2 := by
      simp [totalCurv_def, totalDualWeight_def, lam]
    simp_rw [hx1, sub_zero, norm_neg, integral_const, probReal_univ, one_smul]
    rw [hcurv1]; ring
  have hn_reg : ∀ ω : ℕ → Unit, primalRegSubgrad (0 : H → EReal) g s α x₀ ω = 0 := fun ω ↦ by
    ext j
    cases j with
    | zero => rfl
    | succ i =>
      simp only [primalRegSubgrad_succ,
        Fin.eq_zero (s (primalIter (0 : H → EReal) g s α x₀ ω i)), ↓reduceIte,
        primalSubgrad_zero_reg g s α x₀ ω (by dsimp [α]; positivity), sub_self]
      rfl
  have hD1 : unnormDualResidual P f g 0 s α lam (1 / 2) x₀ 0 1 = ‖x₀‖ ^ 2 / 2 := by
    have hM : ∀ ω : ℕ → Unit, dualQuadModel f g (0 : H → EReal) s lam (1 / 2)
          (primalIter 0 g s α x₀ ω) (primalRegSubgrad 0 g s α x₀ ω) ω 1 =
        quadAnchor (‖x₀‖ ^ 2 / 2 - ‖x₀‖ ^ 2) (1 / 2) (-x₀) := fun ω ↦ by
      ext z
      rw [hn_reg ω, dualQuadModel_succ_zero_reg, dualFunModel_zero,
        dualComponentModel_eq_quadAnchor f g s (primalIter 0 g s α x₀ ω) ω
          (by norm_num : (1 / 2 : ℝ) ≠ 0) 0 z,
        mul_quadAnchor]
      simp only [lam, Nat.cast_zero, zero_add, primalIter_zero, s, Fin.isValue, g, one_mul]
      have hc : (‖x₀‖ ^ 2 / 2 - ‖x₀‖ ^ 2 / (2 * (1 / 2))) = ‖x₀‖ ^ 2 / 2 - ‖x₀‖ ^ 2 := by ring
      have hz : x₀ - (1 / 2 : ℝ)⁻¹ • x₀ = -x₀ := by
        rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, two_smul]; abel
      rw [hc, hz]
    have hM' : ∀ ω : ℕ → Unit,
        sInf (Set.range (dualQuadModel f g (0 : H → EReal) s lam (1 / 2)
          (primalIter 0 g s α x₀ ω) (primalRegSubgrad 0 g s α x₀ ω) ω 1)) =
          -(‖x₀‖ ^ 2 / 2) := fun ω ↦ by
      rw [hM ω, sInf_range_quadAnchor (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    rw [unnormDualResidual_def]
    simp_rw [hM']
    simp [feasibleDualWeight_def, s, lam, f]
  have hgap : (∫ ω, switchGap f 0 0 0 (s (primalIter 0 g s α x₀ ω 0))
      (primalIter 0 g s α x₀ ω 0) ∂P) = ‖x₀‖ ^ 2 / 2 := by
    simp [s, switchGap_zero, f]
  have hx0_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀)
  refine ⟨x₀, hx₀, hR1, ?_, hD1, hdual⟩
  rw [hR1, unnormDistSq_zero, hgap]
  norm_num
  linarith

end Witnesses

end Papers.arxiv_2305_17323
end
end
