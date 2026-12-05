module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Chihara, "Proximal algorithm and
   calibrated cycles", arXiv:2312.11304, https://arxiv.org/abs/2312.11304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.CurrentDuality
public import PaperLib.Geometry.Riemannian.L2HodgeDecomposition
public import PaperLib.Optimization.VariationalAnalysis.ProximalPoint

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Proximal Algorithm and Total Variation Denoising for `L²` Differential Forms

This module formalizes Section 3 (`§3.1–3.2`) of Ryohei Chihara, *Proximal algorithm and
calibrated cycles* (`arXiv:2312.11304v1`) under standard Lean axioms:

1. **General Hilbert-space proximal algorithm (`§3.1`)**: variational characterization of
   `VariationalAnalysis.IsProximalStepSeq` via `IsMinOn` of the quadratic proximal subproblem and
   weak convergence `proximal_algorithm_weak_convergence` to a unique global minimizer. (Note on
   indexing: the paper writes `1`-indexed sequences `{z_k}` / `{ω_k}` starting at `k = 1`, whereas
   `VariationalAnalysis.IsProximalStepSeq` uses `0`-indexed `ℕ → H` with `seq 0` as the initial
   element.)
2. **Total variation energy for `L²` differential forms (`§3.2`)**: the bounded smooth test-form
   set `totalVariationTestForms`, the total variation functional `totalVariationEnergy`,
   properness, adjoint inner-product pairing `pairing_mextDeriv_eq_inner_hodgeStar`, convexity,
   weak and strong lower semicontinuity, non-constancy (`exists_totalVariationEnergy_pos`),
   and Proposition 3.2 (`proposition_tv_energy_props`).
3. **`L²` Hodge decomposition, zero-energy kernel, and translation invariance (`§3.2`)**:
   `theorem_l2_hodge_decomposition` (Theorem 3.3), `totalVariationEnergy_eq_zero_iff` and
   `isMinOn_totalVariationEnergy_iff` (Proposition 3.4), and `totalVariationEnergy_add_eq_of_mem`
   (Proposition 3.5).
4. **Proximal TV denoising flow (`§3.2`)**: conservation of inner products against
   `exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq`
   (`inner_proximalStepSeq_totalVariationEnergy_const`, Proposition 3.6) and weak convergence to
   the nearest zero-energy orthogonal projection (`theorem_tv_proximal_convergence`, Theorem 3.7).
5. **Cycle-energy equivalence and concrete sphere witness**:
   `totalVariationEnergy_eq_zero_iff_forall_pairing` and unconditional instantiation
   `exists_totalVariationEnergy_pos_sphereTwo` on the round unit sphere `S²`.

## Main declarations
All declarations reside in `namespace Papers.arxiv_2312_11304`:
* `isProximalStepSeq_iff_isMinOn_norm_sq`, `proximal_algorithm_weak_convergence`.
* `totalVariationTestForms`, `totalVariationEnergy`, `pairing_mextDeriv_eq_inner_hodgeStar`,
  `isProper_totalVariationEnergy`, `convex_epigraph_totalVariationEnergy`,
  `lowerSemicontinuous_totalVariationEnergy_weak`, `lowerSemicontinuous_totalVariationEnergy`,
  `exists_totalVariationEnergy_pos`, `proposition_tv_energy_props`.
* `theorem_l2_hodge_decomposition`, `totalVariationEnergy_eq_zero_iff`,
  `isMinOn_totalVariationEnergy_iff`, `totalVariationEnergy_add_eq_of_mem`.
* `inner_proximalStepSeq_totalVariationEnergy_const`, `theorem_tv_proximal_convergence`.
* `totalVariationEnergy_eq_zero_iff_forall_pairing`, `exists_totalVariationEnergy_pos_sphereTwo`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2312.11304v1`, Section 3,
`main.tex:161–230`):
* `main.tex:163–171` (§3.1): `isProximalStepSeq_iff_isMinOn_norm_sq`,
  `proximal_algorithm_weak_convergence`.
* `main.tex:175–191` (Definition & Proposition 3.2): `totalVariationTestForms`,
  `totalVariationEnergy`, `pairing_mextDeriv_eq_inner_hodgeStar`,
  `convex_epigraph_totalVariationEnergy`, `lowerSemicontinuous_totalVariationEnergy_weak`,
  `lowerSemicontinuous_totalVariationEnergy`, `exists_totalVariationEnergy_pos`,
  `proposition_tv_energy_props`.
* `main.tex:195–199` (Theorem 3.3): `theorem_l2_hodge_decomposition`.
* `main.tex:202–204` (Proposition 3.4): `totalVariationEnergy_eq_zero_iff`,
  `isMinOn_totalVariationEnergy_iff`.
* `main.tex:206–208` (Proposition 3.5): `totalVariationEnergy_add_eq_of_mem`.
* `main.tex:217–223` (Proposition 3.6): `inner_proximalStepSeq_totalVariationEnergy_const`.
* `main.tex:226–229` (Theorem 3.7): `theorem_tv_proximal_convergence`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11304

open Bundle DifferentialForm Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### Section 1: General Hilbert-Space Proximal Algorithm (`§3.1`) -/

section ProximalAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Equivalence between `VariationalAnalysis.IsProximalStepSeq f τ z` and the step-by-step
quadratic minimization condition `z (k + 1) ∈ argmin_w (f w + ‖w - z k‖^2 / (2 * τ))`. Here
`z 0` corresponds to the `1`-indexed initial iterate `z_1` in the paper. -/
theorem isProximalStepSeq_iff_isMinOn_norm_sq {f : H → EReal} {τ : ℝ≥0} (hτ : 0 < τ)
    (z : ℕ → H) :
    VariationalAnalysis.IsProximalStepSeq f τ z ↔
      ∀ k : ℕ, IsMinOn (fun w : H ↦ f w + ((‖w - z k‖ ^ 2 / (2 * τ) : ℝ) : EReal))
        Set.univ (z (k + 1)) := by
  rw [VariationalAnalysis.isProximalStepSeq_iff]
  refine forall_congr' fun k ↦ ?_
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev]

/-- **General Hilbert-space proximal algorithm convergence** (`§3.1`): for proper `f : H → EReal`
with convex real epigraph, lower semicontinuity, and a global minimizer, any proximal sequence
`z : ℕ → H` (`z 0` corresponding to `z₁`) with step `τ > 0` converges weakly to a unique global
minimizer `z_inf` of `f`. -/
theorem proximal_algorithm_weak_convergence {f : H → EReal} (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hmin : ∃ u : H, IsMinOn f Set.univ u) {τ : ℝ≥0} (hτ : 0 < τ) {z : ℕ → H}
    (hz : VariationalAnalysis.IsProximalStepSeq f τ z) :
    ∃! z_inf : H, IsMinOn f Set.univ z_inf ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) Filter.atTop
        (𝓝 (toWeakSpace ℝ H z_inf)) :=
  VariationalAnalysis.existsUnique_tendsto_toWeakSpace_proximalStepSeq hf hconv hlsc hτ hmin hz

end ProximalAlgorithm

/-! ### Section 2: Total Variation Energy for `L²` Differential Forms (`§3.2`) -/

section TestForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Smooth `r`-forms on `M` with pointwise Euclidean norm everywhere at most `1`:
`{γ ∈ Ω^r(M) | ∀ x, |γ(x)| ≤ 1}`. -/
def totalVariationTestForms (r : ℕ) : Set (TauCeti.SmoothForm I M ℝ r) :=
  {γ | ∀ x : M, DifferentialForm.fiberEuclidNorm (TangentSpace I x) (γ.1 x) ≤ 1}

/-- Definitional formula for `totalVariationTestForms`. -/
theorem totalVariationTestForms_def (r : ℕ) :
    totalVariationTestForms I M r =
      {γ | ∀ x : M, DifferentialForm.fiberEuclidNorm (TangentSpace I x) (γ.1 x) ≤ 1} := by
  rfl

/-- Membership characterization for `totalVariationTestForms`. -/
@[simp]
theorem mem_totalVariationTestForms_iff {r : ℕ} (γ : TauCeti.SmoothForm I M ℝ r) :
    γ ∈ totalVariationTestForms I M r ↔
      ∀ x : M, DifferentialForm.fiberEuclidNorm (TangentSpace I x) (γ.1 x) ≤ 1 :=
  Iff.rfl

variable {I M}

/-- The zero `r`-form belongs to `totalVariationTestForms I M r`. -/
theorem zero_mem_totalVariationTestForms (r : ℕ) :
    (0 : TauCeti.SmoothForm I M ℝ r) ∈ totalVariationTestForms I M r := fun x ↦ by
  rw [ZeroMemClass.coe_zero, Pi.zero_apply, DifferentialForm.fiberEuclidNorm_zero]
  exact zero_le_one

/-- `totalVariationTestForms I M r` is symmetric under negation. -/
theorem neg_mem_totalVariationTestForms {r : ℕ} {γ : TauCeti.SmoothForm I M ℝ r}
    (hγ : γ ∈ totalVariationTestForms I M r) :
    -γ ∈ totalVariationTestForms I M r := fun x ↦ by
  rw [Submodule.coe_neg, Pi.neg_apply, DifferentialForm.fiberEuclidNorm_neg]
  exact hγ x

/-- Scaling a test form by `c : ℝ` with `|c| ≤ 1` stays in `totalVariationTestForms I M r`. -/
theorem smul_mem_totalVariationTestForms_of_le_one {r : ℕ} {γ : TauCeti.SmoothForm I M ℝ r}
    (hγ : γ ∈ totalVariationTestForms I M r) {c : ℝ} (hc : |c| ≤ 1) :
    c • γ ∈ totalVariationTestForms I M r := fun x ↦ by
  rw [Submodule.coe_smul, Pi.smul_apply, DifferentialForm.fiberEuclidNorm_smul]
  calc |c| * DifferentialForm.fiberEuclidNorm (TangentSpace I x) (γ.1 x)
      ≤ 1 * 1 := mul_le_mul hc (hγ x) (DifferentialForm.fiberEuclidNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- On a compact manifold with a continuous Riemannian metric, every smooth `r`-form can be scaled
by a strictly positive scalar into `totalVariationTestForms I M r`. -/
theorem exists_pos_smul_mem_totalVariationTestForms
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
    {r : ℕ} (γ : TauCeti.SmoothForm I M ℝ r) :
    ∃ c : ℝ, 0 < c ∧ c • γ ∈ totalVariationTestForms I M r := by
  let C : ℝ := ‖DifferentialForm.ContinuousForm.ofSmoothForm γ‖
  have hC_nn : 0 ≤ C := norm_nonneg _
  have hc_pos : 0 < (C + 1)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨(C + 1)⁻¹, hc_pos, fun x ↦ ?_⟩
  rw [Submodule.coe_smul, Pi.smul_apply, DifferentialForm.fiberEuclidNorm_smul,
    abs_of_pos hc_pos]
  have hx : DifferentialForm.fiberEuclidNorm (TangentSpace I x) (γ.1 x) ≤ C := by
    simpa only [DifferentialForm.ContinuousForm.ofSmoothForm_apply] using
      DifferentialForm.ContinuousForm.fiberEuclidNorm_apply_le_norm
        (DifferentialForm.ContinuousForm.ofSmoothForm γ) x
  calc (C + 1)⁻¹ * DifferentialForm.fiberEuclidNorm (TangentSpace I x) (γ.1 x)
      ≤ (C + 1)⁻¹ * C := mul_le_mul_of_nonneg_left hx hc_pos.le
    _ ≤ (C + 1)⁻¹ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
    _ = 1 := inv_mul_cancel₀ (by linarith)

end TestForms

section TotalVariationEnergyDef

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m p q r : ℕ} [NeZero m]

/-- Canonical isometric reindexing of `TauCeti.HodgeL2` along a complementary-degree equality
`q₁ = q₂`. -/
def hodgeL2Cast (o : TauCeti.Manifold.Orientation I M (Fin m))
    {q₁ q₂ : ℕ} (hq : q₁ = q₂) (hpq₁ : p + q₁ = m) (hpq₂ : p + q₂ = m) :
    TauCeti.HodgeL2 o hpq₁ ≃ₗᵢ[ℝ] TauCeti.HodgeL2 o hpq₂ := by
  subst hq
  exact LinearIsometryEquiv.refl ℝ _

@[simp]
theorem hodgeL2Cast_rfl (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq₁ hpq₂ : p + q = m) (w : TauCeti.HodgeL2 o hpq₁) :
    hodgeL2Cast o rfl hpq₁ hpq₂ w = w := by
  rfl

@[simp]
theorem hodgeL2Cast_toH (o : TauCeti.Manifold.Orientation I M (Fin m))
    {q₁ q₂ : ℕ} (hq : q₁ = q₂) (hpq₁ : p + q₁ = m) (hpq₂ : p + q₂ = m)
    (α : TauCeti.SmoothForm I M ℝ p) :
    hodgeL2Cast o hq hpq₁ hpq₂ (TauCeti.toH o hpq₁ α) = TauCeti.toH o hpq₂ α := by
  subst hq
  rfl

/-- Total variation energy `E(w) = sup { ∫_M dγ ∧ w | γ ∈ Ω^r(M), ∀ x, |γ(x)| ≤ 1 }` for
`w ∈ TauCeti.HodgeL2 o hpq` (`r + 1 + p = m`, `p + q = m`). -/
def totalVariationEnergy (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) : EReal :=
  ⨆ γ : totalVariationTestForms I M r,
    ((DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
      (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ.1))
      (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega : p + (r + 1) = m) w) : ℝ) : EReal)

/-- Definitional formula for `totalVariationEnergy`. -/
theorem totalVariationEnergy_def (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq w =
      ⨆ γ : totalVariationTestForms I M r,
        ((DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
          (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ.1))
          (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega : p + (r + 1) = m) w) : ℝ) :
          EReal) := by
  rfl

/-- Definitional formula for `totalVariationEnergy` when the complementary degree is `r + 1`. -/
theorem totalVariationEnergy_def_succ (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpr : p + (r + 1) = m) (w : TauCeti.HodgeL2 o hpr) :
    totalVariationEnergy o hrp hpr w =
      ⨆ γ : totalVariationTestForms I M r,
        ((DifferentialForm.continuousFormHodgePairing o hrp hpr
          (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ.1))
          w : ℝ) : EReal) := by
  rw [totalVariationEnergy_def]
  simp only [hodgeL2Cast_rfl]

private lemma pairing_le_totalVariationEnergy (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq)
    (γ : totalVariationTestForms I M r) :
    ((DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
      (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ.1))
      (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega : p + (r + 1) = m) w) : ℝ) :
      EReal) ≤ totalVariationEnergy o hrp hpq w := by
  rw [totalVariationEnergy_def o hrp hpq w]
  exact le_iSup (fun η : totalVariationTestForms I M r ↦
    ((DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
      (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r η.1))
      (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega : p + (r + 1) = m) w) : ℝ) :
      EReal)) γ

/-- `totalVariationEnergy` is everywhere nonnegative (`0 ≤ E(w)`). -/
theorem totalVariationEnergy_nonneg (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    0 ≤ totalVariationEnergy o hrp hpq w := by
  rw [totalVariationEnergy_def]
  let γ0 : totalVariationTestForms I M r := ⟨0, zero_mem_totalVariationTestForms r⟩
  have hle := le_iSup (fun γ : totalVariationTestForms I M r ↦
    ((DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
      (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ.1))
      (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega : p + (r + 1) = m) w) : ℝ) :
      EReal)) γ0
  simpa only [γ0, map_zero, zero_apply, EReal.coe_zero] using hle

/-- `totalVariationEnergy` never takes the value `⊥`. -/
theorem totalVariationEnergy_ne_bot (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq w ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (totalVariationEnergy_nonneg o hrp hpq w)

/-- At `w = 0`, `totalVariationEnergy` vanishes. -/
theorem totalVariationEnergy_zero (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) :
    totalVariationEnergy o hrp hpq 0 = 0 := by
  refine le_antisymm ?_ (totalVariationEnergy_nonneg o hrp hpq 0)
  rw [totalVariationEnergy_def]
  refine iSup_le fun γ ↦ ?_
  simp only [map_zero, EReal.coe_zero, le_refl]

/-- At `w = 0`, `totalVariationEnergy` is finite (`≠ ⊤`). -/
theorem totalVariationEnergy_ne_top_zero (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) :
    totalVariationEnergy o hrp hpq 0 ≠ ⊤ := by
  rw [totalVariationEnergy_zero]
  exact EReal.zero_ne_top

/-- `totalVariationEnergy` is proper in the sense of `TauCeti.IsProper`. -/
theorem isProper_totalVariationEnergy (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) :
    TauCeti.IsProper (totalVariationEnergy o hrp hpq) :=
  TauCeti.isProper_iff.mpr
    ⟨totalVariationEnergy_ne_bot o hrp hpq, 0, totalVariationEnergy_ne_top_zero o hrp hpq⟩

/-- Adjoint identity expressing the wedge pairing `∫_M dγ ∧ w` as the `L²` inner product
`⟪toH (⋆ dγ), w⟫`. -/
theorem pairing_mextDeriv_eq_inner_hodgeStar (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp' : (r + 1) + p = m) (hpq' : p + (r + 1) = m)
    (γ : TauCeti.SmoothForm I M ℝ r) (w : TauCeti.HodgeL2 o hpq') :
    DifferentialForm.continuousFormHodgePairing o hrp' hpq'
        (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ)) w =
      ⟪TauCeti.toH o hpq' (TauCeti.SmoothForm.hodgeStar o hrp' (TauCeti.mextDerivₗ I r γ)),
        w⟫ := by
  rw [DifferentialForm.continuousFormHodgePairing_apply,
    DifferentialForm.ContinuousForm.hodgeStar_ofSmoothForm,
    DifferentialForm.ContinuousForm.toHodgeL2_ofSmoothForm]

/-- Subadditivity of `totalVariationEnergy`: `E(u + v) ≤ E(u) + E(v)`. -/
theorem totalVariationEnergy_add_le (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (u v : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq (u + v) ≤
      totalVariationEnergy o hrp hpq u + totalVariationEnergy o hrp hpq v := by
  rw [totalVariationEnergy_def o hrp hpq (u + v)]
  refine iSup_le fun γ ↦ ?_
  rw [map_add, map_add, EReal.coe_add]
  exact add_le_add (pairing_le_totalVariationEnergy o hrp hpq u γ)
    (pairing_le_totalVariationEnergy o hrp hpq v γ)

/-- Symmetry of `totalVariationEnergy` under negation: `E(-w) = E(w)`. -/
theorem totalVariationEnergy_neg (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq (-w) = totalVariationEnergy o hrp hpq w := by
  have hle : ∀ u : TauCeti.HodgeL2 o hpq,
      totalVariationEnergy o hrp hpq (-u) ≤ totalVariationEnergy o hrp hpq u := fun u ↦ by
    rw [totalVariationEnergy_def o hrp hpq, totalVariationEnergy_def o hrp hpq u]
    refine iSup_le fun γ ↦ ?_
    let γneg : totalVariationTestForms I M r := ⟨-γ.1, neg_mem_totalVariationTestForms γ.2⟩
    have heq : DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
        (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ.1))
        (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega) (-u)) =
      DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
        (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γneg.1))
        (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega) u) := by
      simp only [γneg, map_neg, neg_apply]
    rw [heq]
    exact le_iSup (fun η : totalVariationTestForms I M r ↦
      ((DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
        (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r η.1))
        (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega) u) : ℝ) : EReal)) γneg
  exact le_antisymm (hle w) (by simpa only [neg_neg] using hle (-w))

/-- Positive homogeneity of `totalVariationEnergy` for `0 ≤ c`: `E(c • w) = c * E(w)`. -/
theorem totalVariationEnergy_smul_of_nonneg (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) {c : ℝ} (hc : 0 ≤ c)
    (w : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq (c • w) = (c : EReal) * totalVariationEnergy o hrp hpq w := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [totalVariationEnergy_zero]
  · have hdir : ∀ {a : ℝ} (ha : 0 < a) (u : TauCeti.HodgeL2 o hpq),
        totalVariationEnergy o hrp hpq (a • u) ≤
          (a : EReal) * totalVariationEnergy o hrp hpq u := fun {a} ha u ↦ by
      rcases eq_or_ne (totalVariationEnergy o hrp hpq u) ⊤ with htop | hne_top
      · rw [htop, EReal.coe_mul_top_of_pos ha]
        exact le_top
      · have hne_bot := totalVariationEnergy_ne_bot o hrp hpq u
        have hcoe : totalVariationEnergy o hrp hpq u =
            (((totalVariationEnergy o hrp hpq u).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hne_top hne_bot).symm
        rw [totalVariationEnergy_def o hrp hpq (a • u), hcoe, ← EReal.coe_mul]
        refine iSup_le fun γ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul, EReal.coe_le_coe_iff]
        have hγ_le := pairing_le_totalVariationEnergy o hrp hpq u γ
        rw [hcoe, EReal.coe_le_coe_iff] at hγ_le
        exact mul_le_mul_of_nonneg_left hγ_le ha.le
    refine le_antisymm (hdir hc_pos w) ?_
    rcases eq_or_ne (totalVariationEnergy o hrp hpq (c • w)) ⊤ with htop | hne_top
    · rw [htop]
      exact le_top
    · have hne_bot := totalVariationEnergy_ne_bot o hrp hpq (c • w)
      have hM : totalVariationEnergy o hrp hpq (c • w) =
          (((totalVariationEnergy o hrp hpq (c • w)).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hne_top hne_bot).symm
      set M : ℝ := (totalVariationEnergy o hrp hpq (c • w)).toReal
      have hle_div : totalVariationEnergy o hrp hpq w ≤ ((M / c : ℝ) : EReal) := by
        rw [totalVariationEnergy_def o hrp hpq w]
        refine iSup_le fun γ ↦ ?_
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hc_pos, mul_comm]
        have hγ_le := pairing_le_totalVariationEnergy o hrp hpq (c • w) γ
        rw [hM, map_smul, map_smul, smul_eq_mul, EReal.coe_le_coe_iff] at hγ_le
        exact hγ_le
      calc (c : EReal) * totalVariationEnergy o hrp hpq w
          ≤ (c : EReal) * ((M / c : ℝ) : EReal) :=
            mul_le_mul_of_nonneg_left hle_div (EReal.coe_nonneg.mpr hc_pos.le)
        _ = ((c * (M / c) : ℝ) : EReal) := by rw [EReal.coe_mul]
        _ = (M : EReal) := by rw [mul_div_cancel₀ M hc_pos.ne']
        _ = totalVariationEnergy o hrp hpq (c • w) := hM.symm

/-- Convexity inequality for `totalVariationEnergy`. -/
theorem totalVariationEnergy_convex (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) {u v : TauCeti.HodgeL2 o hpq} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hab : a + b = 1) :
    totalVariationEnergy o hrp hpq (a • u + b • v) ≤
      (a : EReal) * totalVariationEnergy o hrp hpq u +
        (b : EReal) * totalVariationEnergy o hrp hpq v := by
  calc totalVariationEnergy o hrp hpq (a • u + b • v)
      ≤ totalVariationEnergy o hrp hpq (a • u) + totalVariationEnergy o hrp hpq (b • v) :=
        totalVariationEnergy_add_le o hrp hpq (a • u) (b • v)
    _ = (a : EReal) * totalVariationEnergy o hrp hpq u +
          (b : EReal) * totalVariationEnergy o hrp hpq v := by
        rw [totalVariationEnergy_smul_of_nonneg o hrp hpq ha,
          totalVariationEnergy_smul_of_nonneg o hrp hpq hb]

/-- Real epigraph convexity of `totalVariationEnergy`. -/
theorem convex_epigraph_totalVariationEnergy (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) :
    Convex ℝ {P : TauCeti.HodgeL2 o hpq × ℝ | totalVariationEnergy o hrp hpq P.1 ≤ P.2} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hP₁ hP₂ ⊢
  have hm₁ : (a : EReal) * totalVariationEnergy o hrp hpq P₁.1 ≤ (a : EReal) * (P₁.2 : EReal) :=
    mul_le_mul_of_nonneg_left hP₁ (EReal.coe_nonneg.mpr ha)
  have hm₂ : (b : EReal) * totalVariationEnergy o hrp hpq P₂.1 ≤ (b : EReal) * (P₂.2 : EReal) :=
    mul_le_mul_of_nonneg_left hP₂ (EReal.coe_nonneg.mpr hb)
  calc totalVariationEnergy o hrp hpq (a • P₁.1 + b • P₂.1)
      ≤ (a : EReal) * totalVariationEnergy o hrp hpq P₁.1 +
          (b : EReal) * totalVariationEnergy o hrp hpq P₂.1 :=
        totalVariationEnergy_convex o hrp hpq ha hb hab
    _ ≤ (a : EReal) * (P₁.2 : EReal) + (b : EReal) * (P₂.2 : EReal) := add_le_add hm₁ hm₂
    _ = ((a * P₁.2 + b * P₂.2 : ℝ) : EReal) := by norm_cast

/-- Weak lower semicontinuity of `totalVariationEnergy` on
`WeakSpace ℝ (TauCeti.HodgeL2 o hpq)`. -/
theorem lowerSemicontinuous_totalVariationEnergy_weak
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hrp : r + 1 + p = m) (hpq : p + q = m) :
    LowerSemicontinuous (fun z : WeakSpace ℝ (TauCeti.HodgeL2 o hpq) ↦
      totalVariationEnergy o hrp hpq ((toWeakSpace ℝ (TauCeti.HodgeL2 o hpq)).symm z)) := by
  simp_rw [totalVariationEnergy_def]
  refine lowerSemicontinuous_iSup fun γ ↦ Continuous.lowerSemicontinuous ?_
  let f : StrongDual ℝ (TauCeti.HodgeL2 o hpq) :=
    (DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
      (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ.1))).comp
      (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega : p + (r + 1) = m)
        ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf_cont : Continuous (fun z : WeakSpace ℝ (TauCeti.HodgeL2 o hpq) ↦
      f ((toWeakSpace ℝ (TauCeti.HodgeL2 o hpq)).symm z)) :=
    WeakBilin.eval_continuous ((topDualPairing ℝ (TauCeti.HodgeL2 o hpq)).flip) f
  exact continuous_coe_real_ereal.comp hf_cont

/-- Strong lower semicontinuity of `totalVariationEnergy` on `TauCeti.HodgeL2 o hpq`. -/
theorem lowerSemicontinuous_totalVariationEnergy
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hrp : r + 1 + p = m) (hpq : p + q = m) :
    LowerSemicontinuous (totalVariationEnergy o hrp hpq) :=
  VariationalAnalysis.lowerSemicontinuous_of_weakSpace
    (lowerSemicontinuous_totalVariationEnergy_weak o hrp hpq)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On every nonempty compact Hausdorff oriented Riemannian `m`-manifold with `r + 1 + p = m`,
there exists an `L²` `p`-form with strictly positive total variation energy. -/
theorem exists_totalVariationEnergy_pos [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hrp : r + 1 + p = m) (hpq : p + q = m) :
    ∃ w : TauCeti.HodgeL2 o hpq, 0 < totalVariationEnergy o hrp hpq w := by
  obtain rfl : q = r + 1 := by omega
  obtain ⟨γ₀, hγ₀_ne⟩ := DifferentialForm.exists_mextDerivₗ_ne_zero o hrp
  obtain ⟨c, hc_pos, hcγ₀⟩ := exists_pos_smul_mem_totalVariationTestForms γ₀
  let γ : totalVariationTestForms I M r := ⟨c • γ₀, hcγ₀⟩
  have hdγ_ne : TauCeti.mextDerivₗ I r γ.1 ≠ 0 := by
    change TauCeti.mextDerivₗ I r (c • γ₀) ≠ 0
    rw [map_smul]
    exact smul_ne_zero hc_pos.ne' hγ₀_ne
  let w : TauCeti.HodgeL2 o hpq :=
    TauCeti.toH o hpq (TauCeti.SmoothForm.hodgeStar o hrp (TauCeti.mextDerivₗ I r γ.1))
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hstar0 : TauCeti.SmoothForm.hodgeStar o hrp (TauCeti.mextDerivₗ I r γ.1) = 0 :=
      TauCeti.toH_injective o hpq (hw0.trans (map_zero (TauCeti.toH o hpq)).symm)
    exact hdγ_ne ((TauCeti.SmoothForm.hodgeStar_eq_zero_iff o hrp _).mp hstar0)
  have hpair :
      DifferentialForm.continuousFormHodgePairing o hrp hpq
        (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ.1)) w =
        ‖w‖ ^ 2 := by
    rw [pairing_mextDeriv_eq_inner_hodgeStar o hrp hpq γ.1 w, real_inner_self_eq_norm_sq]
  have hpos_real : (0 : ℝ) < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  refine ⟨w, lt_of_lt_of_le (EReal.coe_pos.mpr hpos_real) ?_⟩
  rw [totalVariationEnergy_def, ← hpair]
  simp only [hodgeL2Cast_rfl]
  exact le_iSup (fun η : totalVariationTestForms I M r ↦
    ((DifferentialForm.continuousFormHodgePairing o hrp hpq
      (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r η.1)) w : ℝ) :
      EReal)) γ

/-- **Proposition 3.2** (`main.tex:189–191`): the total variation energy `E` is non-constant,
convex (convex real epigraph), weakly lower semicontinuous, and strongly lower semicontinuous. -/
theorem proposition_tv_energy_props [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hrp : r + 1 + p = m) (hpq : p + q = m) :
    (∃ w₁ w₂ : TauCeti.HodgeL2 o hpq,
        totalVariationEnergy o hrp hpq w₁ ≠ totalVariationEnergy o hrp hpq w₂) ∧
      Convex ℝ {P : TauCeti.HodgeL2 o hpq × ℝ | totalVariationEnergy o hrp hpq P.1 ≤ P.2} ∧
      LowerSemicontinuous (fun z : WeakSpace ℝ (TauCeti.HodgeL2 o hpq) ↦
        totalVariationEnergy o hrp hpq ((toWeakSpace ℝ (TauCeti.HodgeL2 o hpq)).symm z)) ∧
      LowerSemicontinuous (totalVariationEnergy o hrp hpq) := by
  obtain ⟨w, hw⟩ := exists_totalVariationEnergy_pos o hrp hpq
  refine ⟨⟨0, w, ?_⟩, convex_epigraph_totalVariationEnergy o hrp hpq,
    lowerSemicontinuous_totalVariationEnergy_weak o hrp hpq,
    lowerSemicontinuous_totalVariationEnergy o hrp hpq⟩
  rw [totalVariationEnergy_zero]
  exact hw.ne

end TotalVariationEnergyDef

/-! ### Section 3: `L²` Hodge Decomposition, Zero-Energy Kernel, and Invariance (`§3.2`) -/

section HodgeKernelAndInvariance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {m p q r : ℕ} [NeZero m]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Theorem 3.3** (`main.tex:195–199`): `L²` Hodge orthogonal decomposition
`L²(M, ∧^p T*M) = B^p_{L²} ⊕ B^*_{p, L²} ⊕ ℋ^p_{L²}`, with pairwise orthogonality and unique
three-way decomposition of every `L²` `p`-form. -/
theorem theorem_l2_hodge_decomposition (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) :
    (DifferentialForm.exactL2Submodule o hpq ⊔ DifferentialForm.coexactL2Submodule o hpq ⊔
        DifferentialForm.harmonicL2Submodule o hpq = ⊤) ∧
      (∀ u ∈ DifferentialForm.exactL2Submodule o hpq,
        ∀ v ∈ DifferentialForm.coexactL2Submodule o hpq, ⟪u, v⟫ = 0) ∧
      (∀ u ∈ DifferentialForm.exactL2Submodule o hpq,
        ∀ v ∈ DifferentialForm.harmonicL2Submodule o hpq, ⟪u, v⟫ = 0) ∧
      (∀ u ∈ DifferentialForm.coexactL2Submodule o hpq,
        ∀ v ∈ DifferentialForm.harmonicL2Submodule o hpq, ⟪u, v⟫ = 0) ∧
      ∀ w : TauCeti.HodgeL2 o hpq,
        ∃! t : DifferentialForm.exactL2Submodule o hpq ×
            DifferentialForm.coexactL2Submodule o hpq ×
            DifferentialForm.harmonicL2Submodule o hpq,
          (t.1 : TauCeti.HodgeL2 o hpq) + t.2.1 + t.2.2 = w := by
  refine ⟨DifferentialForm.l2HodgeDecomposition_sup_eq_top o hpq,
    fun u hu v hv ↦ DifferentialForm.inner_eq_zero_of_mem_exact_of_mem_coexact o hpq hu hv,
    fun u hu v hv ↦ (real_inner_comm _ _).trans
      (DifferentialForm.inner_eq_zero_of_mem_harmonic_of_mem_exact o hpq hv hu),
    fun u hu v hv ↦ (real_inner_comm _ _).trans
      (DifferentialForm.inner_eq_zero_of_mem_harmonic_of_mem_coexact o hpq hv hu),
    DifferentialForm.existsUnique_l2HodgeDecomposition o hpq⟩

omit [BoundarylessManifold I M] [T2Space M] in
private lemma totalVariationEnergy_eq_zero_iff_forall_pairing_aux
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hrp : r + 1 + p = m) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq w = 0 ↔
      ∀ γ : TauCeti.SmoothForm I M ℝ r,
        DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
          (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ))
          (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega : p + (r + 1) = m) w) = 0 := by
  constructor
  · intro h0 γ
    obtain ⟨c, hc_pos, hcγ⟩ := exists_pos_smul_mem_totalVariationTestForms γ
    have hle_pos := pairing_le_totalVariationEnergy o hrp hpq w ⟨c • γ, hcγ⟩
    have hle_neg := pairing_le_totalVariationEnergy o hrp hpq w
      ⟨-(c • γ), neg_mem_totalVariationTestForms hcγ⟩
    rw [h0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle_pos hle_neg
    simp only [map_smul, map_neg, smul_apply, neg_apply, smul_eq_mul] at hle_pos hle_neg
    have hzero_mul : c * DifferentialForm.continuousFormHodgePairing o hrp
        (by omega : p + (r + 1) = m)
        (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ))
        (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega) w) = 0 :=
      le_antisymm hle_pos (by linarith)
    exact (mul_eq_zero.mp hzero_mul).resolve_left hc_pos.ne'
  · intro hall
    refine le_antisymm ?_ (totalVariationEnergy_nonneg o hrp hpq w)
    rw [totalVariationEnergy_def]
    refine iSup_le fun γ ↦ ?_
    rw [hall γ.1, EReal.coe_zero]

/-- **Proposition 3.4** (`main.tex:202–204`): `E(w) = 0` if and only if
`w ∈ exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq`. -/
theorem totalVariationEnergy_eq_zero_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq w = 0 ↔
      w ∈ DifferentialForm.exactL2Submodule o hpq ⊔
        DifferentialForm.harmonicL2Submodule o hpq := by
  obtain rfl : q = r + 1 := by omega
  rw [totalVariationEnergy_eq_zero_iff_forall_pairing_aux o hrp hpq w,
    ← DifferentialForm.orthogonal_coexactL2Submodule_eq_exact_sup_harmonic o hpq,
    DifferentialForm.coexactL2Submodule_def, Submodule.mem_orthogonal,
    ← Submodule.orthogonal_closure']
  simp only [Submodule.mem_map, ← TauCeti.SmoothForm.map_hodgeStar_exactForms o hrp hpq,
    TauCeti.exactForms_succ I r, LinearMap.mem_range, hodgeL2Cast_rfl]
  constructor
  · intro hall y hy
    rcases hy with ⟨β, ⟨α, ⟨γ, rfl⟩, rfl⟩, rfl⟩
    rw [← pairing_mextDeriv_eq_inner_hodgeStar o hrp hpq γ w]
    exact hall γ
  · intro hall γ
    rw [pairing_mextDeriv_eq_inner_hodgeStar o hrp hpq γ w]
    exact hall _ ⟨TauCeti.SmoothForm.hodgeStar o hrp (TauCeti.mextDerivₗ I r γ),
      ⟨TauCeti.mextDerivₗ I r γ, ⟨γ, rfl⟩, rfl⟩, rfl⟩

/-- Characterization of global minimizers of `totalVariationEnergy`: `w` globally minimizes `E`
if and only if `w ∈ exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq`. -/
theorem isMinOn_totalVariationEnergy_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    IsMinOn (totalVariationEnergy o hrp hpq) Set.univ w ↔
      w ∈ DifferentialForm.exactL2Submodule o hpq ⊔
        DifferentialForm.harmonicL2Submodule o hpq := by
  rw [← totalVariationEnergy_eq_zero_iff o hrp hpq w, isMinOn_univ_iff]
  refine ⟨fun hmin ↦ le_antisymm ?_ (totalVariationEnergy_nonneg o hrp hpq w), fun h0 z ↦ ?_⟩
  · simpa only [totalVariationEnergy_zero] using hmin 0
  · rw [h0]
    exact totalVariationEnergy_nonneg o hrp hpq z

/-- **Proposition 3.5** (`main.tex:206–208`): `totalVariationEnergy` is invariant under
translations by `exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq`. -/
theorem totalVariationEnergy_add_eq_of_mem (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrp : r + 1 + p = m) (hpq : p + q = m) {η : TauCeti.HodgeL2 o hpq}
    (hη : η ∈ DifferentialForm.exactL2Submodule o hpq ⊔
      DifferentialForm.harmonicL2Submodule o hpq)
    (w : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq (w + η) = totalVariationEnergy o hrp hpq w := by
  have hη0 := (totalVariationEnergy_eq_zero_iff o hrp hpq η).mpr hη
  have hpair := (totalVariationEnergy_eq_zero_iff_forall_pairing_aux o hrp hpq η).mp hη0
  rw [totalVariationEnergy_def o hrp hpq (w + η), totalVariationEnergy_def o hrp hpq w]
  refine iSup_congr fun γ ↦ ?_
  rw [map_add, map_add, hpair γ.1, add_zero]

end HodgeKernelAndInvariance

/-! ### Section 4: Proximal TV Denoising Flow (`§3.2`) -/

section ProximalTVFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {m p q r : ℕ} [NeZero m]

/-- **Proposition 3.6** (`main.tex:217–223`): along any proximal sequence `seq` for
`totalVariationEnergy` (`seq 0` corresponding to `ω₁`), `⟪η, seq k⟫` is constant in `k` for every
`η ∈ exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq`. -/
theorem inner_proximalStepSeq_totalVariationEnergy_const
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hrp : r + 1 + p = m) (hpq : p + q = m)
    {h : ℝ≥0} (hh : 0 < h) {seq : ℕ → TauCeti.HodgeL2 o hpq}
    (hseq : VariationalAnalysis.IsProximalStepSeq (totalVariationEnergy o hrp hpq) h seq)
    {η : TauCeti.HodgeL2 o hpq}
    (hη : η ∈ DifferentialForm.exactL2Submodule o hpq ⊔
      DifferentialForm.harmonicL2Submodule o hpq)
    (k : ℕ) :
    ⟪η, seq k⟫ = ⟪η, seq 0⟫ :=
  VariationalAnalysis.inner_proximalStepSeq_eq_of_add_eq
    (isProper_totalVariationEnergy o hrp hpq)
    (convex_epigraph_totalVariationEnergy o hrp hpq)
    (lowerSemicontinuous_totalVariationEnergy o hrp hpq) hh
    (fun u _ hη' ↦ totalVariationEnergy_add_eq_of_mem o hrp hpq hη' u)
    hseq hη k

/-- **Theorem 3.7** (`main.tex:226–229`): for any proximal sequence `seq` of
`totalVariationEnergy` with step `h > 0` (`seq 0` corresponding to `ω₁`), `seq k` converges weakly
to the orthogonal projection `w_inf` of `seq 0` onto
`exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq`, which satisfies `E(w_inf) = 0` and attains
the minimum `L²` distance from `seq 0` to `{w | E(w) = 0}`. -/
theorem theorem_tv_proximal_convergence
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hrp : r + 1 + p = m) (hpq : p + q = m)
    {h : ℝ≥0} (hh : 0 < h) {seq : ℕ → TauCeti.HodgeL2 o hpq}
    (hseq : VariationalAnalysis.IsProximalStepSeq (totalVariationEnergy o hrp hpq) h seq) :
    let K := DifferentialForm.exactL2Submodule o hpq ⊔ DifferentialForm.harmonicL2Submodule o hpq
    have _ := DifferentialForm.hasOrthogonalProjection_exactL2Submodule_sup_harmonicL2Submodule
      o hpq
    let w_inf := K.starProjection (seq 0)
    Filter.Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.HodgeL2 o hpq) (seq k)) Filter.atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.HodgeL2 o hpq) w_inf)) ∧
      totalVariationEnergy o hrp hpq w_inf = 0 ∧
      ‖seq 0 - w_inf‖ =
        sInf ((fun w ↦ ‖seq 0 - w‖) '' {w | totalVariationEnergy o hrp hpq w = 0}) := by
  intro K _ w_inf
  obtain ⟨htend, hmin⟩ := VariationalAnalysis.tendsto_toWeakSpace_proximalStepSeq_starProjection
    (isProper_totalVariationEnergy o hrp hpq)
    (convex_epigraph_totalVariationEnergy o hrp hpq)
    (lowerSemicontinuous_totalVariationEnergy o hrp hpq) hh K
    (fun u _ hη ↦ totalVariationEnergy_add_eq_of_mem o hrp hpq hη u)
    (isMinOn_totalVariationEnergy_iff o hrp hpq) hseq
  have hzero : totalVariationEnergy o hrp hpq w_inf = 0 :=
    (totalVariationEnergy_eq_zero_iff o hrp hpq w_inf).mpr
      ((isMinOn_totalVariationEnergy_iff o hrp hpq w_inf).mp hmin)
  have hset :
      {w : TauCeti.HodgeL2 o hpq | totalVariationEnergy o hrp hpq w = 0} = (K : Set _) := by
    ext w
    exact totalVariationEnergy_eq_zero_iff o hrp hpq w
  refine ⟨htend, hzero, ?_⟩
  rw [hset]
  exact VariationalAnalysis.norm_sub_starProjection_eq_sInf K (seq 0)

end ProximalTVFlow

/-! ### Section 5: Cycle-Energy Equivalence & Non-degenerate Concrete Witness -/

section CycleEquivalenceAndWitness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {m p q r : ℕ} [NeZero m]

omit [BoundarylessManifold I M] [T2Space M] in
/-- Weak cycle equivalence for `totalVariationEnergy`: `E(w) = 0` if and only if
`∫_M dγ ∧ w = 0` for every smooth `r`-form `γ`. -/
theorem totalVariationEnergy_eq_zero_iff_forall_pairing
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hrp : r + 1 + p = m) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) :
    totalVariationEnergy o hrp hpq w = 0 ↔
      ∀ γ : TauCeti.SmoothForm I M ℝ r,
        DifferentialForm.continuousFormHodgePairing o hrp (by omega : p + (r + 1) = m)
          (DifferentialForm.ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ))
          (hodgeL2Cast o (by omega : q = r + 1) hpq (by omega : p + (r + 1) = m) w) = 0 :=
  totalVariationEnergy_eq_zero_iff_forall_pairing_aux o hrp hpq w

/-- Non-degenerate concrete instantiation on the round unit `2`-sphere
`S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`: there exists an `L²` `1`-form `w` on `S²`
with strictly positive total variation energy (`0 < E(w)`), witnessing non-vacuity of
Proposition 3.2 and the surrounding `L²` Hodge / proximal theory on a compact boundaryless
oriented Riemannian manifold. -/
theorem exists_totalVariationEnergy_pos_sphereTwo :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let o : TauCeti.Manifold.Orientation (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2) :=
      ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin)).orientation.sphereOrientation
    ∃ w : TauCeti.HodgeL2 o (show 1 + 1 = 2 by rfl),
      0 < totalVariationEnergy o (show 0 + 1 + 1 = 2 by rfl) (show 1 + 1 = 2 by rfl) w := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let o : TauCeti.Manifold.Orientation (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2) :=
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin)).orientation.sphereOrientation
  exact exists_totalVariationEnergy_pos o (show 0 + 1 + 1 = 2 by rfl) (show 1 + 1 = 2 by rfl)

end CycleEquivalenceAndWitness

end Papers.arxiv_2312_11304

end

