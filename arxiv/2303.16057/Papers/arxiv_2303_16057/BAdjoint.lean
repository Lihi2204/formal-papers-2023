module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaimae Mezzat, Samir Kabbaj, Abdelkarim
   Bourouihia, "$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator",
   arXiv:2303.16057, https://arxiv.org/abs/2303.16057. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16057.FramePredicates

/-!
# The $b$-Adjoint Operator: Existence, Uniqueness, and Algebraic Properties

This module formalizes the core theory of Section 2.3 (*The $b$-adjoint operator*, `main.tex`
lines 665–736) of Chaimae Mezzat, Samir Kabbaj, and Abdelkarim Bourouihia, *"$K$-$b$-frames for
Hilbert spaces and the $b$-adjoint operator"* (`arXiv:2303.16057v1`), under standard Lean axioms;
concrete examples live in `Papers.arxiv_2303_16057.BAdjointExamples`.

## Main declarations

* **Closed span and standing assumptions**: `bClosedSpan`, `bClosedSpan_def`,
  `isClosed_bClosedSpan`, `mem_bClosedSpan_range`, `bClosedSpanElem`, `coe_bClosedSpanElem`,
  `norm_bClosedSpanElem`, `isBAdjointOn_bClosedSpan_iff`, incompatibility of `IsBOrthonormal b x`
  and `Summable (fun i ↦ ‖x i‖)` on infinite index types when `[Nontrivial H]`
  (`not_summable_norm_of_isBOrthonormal`, `not_summable_norm_nat_of_isBOrthonormal`), and
  automatic norm-summability on finite index types (`summable_norm_of_finite`).
* **Pre-adjoint operators**: `isBBesselWithBound_apply_of_summable_of_bound`,
  `isBBesselWithBound_apply_of_summable`, `isBBessel_apply_of_summable`, `bPreAdjoint`,
  `hasSum_bPreAdjoint_bDual`, `hasSum_bPreAdjoint`, `opNorm_bPreAdjoint_le`,
  `bPreAdjoint_apply_basis`, `bPreAdjointOfSummable`, `hasSum_bPreAdjointOfSummable`,
  `opNorm_bPreAdjointOfSummable_le`, `bPreAdjointOfSummable_eq_bPreAdjoint`, and
  `opNorm_bPreAdjointOfSummable_le_of_bound`.
* **Existence, uniqueness, canonical $b$-adjoints, and algebraic properties**:
  `bDual_adjoint_bPreAdjoint_apply`, `isBAdjointOn_adjoint_bPreAdjoint`,
  `eq_of_forall_bDual_eq_of_isBComplete`, `isBBesselWithBound_of_forall_bDual_eq`,
  `exists_bAdjoint_iff_isBBessel`, `exists_isBAdjointOn_iff_isBBessel`,
  `existsUnique_bAdjoint_apply_of_isBBessel`, `existsUnique_isBAdjointOn_of_isBBessel`,
  `existsUnique_bAdjoint_apply_of_summable`, `existsUnique_isBAdjointOn_of_summable`,
  `bAdjointOn`, `bAdjointOn_of_not_exists`, `isBAdjointOn_bAdjointOn`, `bDual_bAdjointOn_apply`,
  `eq_bAdjointOn_of_isBAdjointOn`, `bAdjointOn_eq_of_isBAdjointOn`,
  `bAdjointOn_bClosedSpan_eq_adjoint_bPreAdjoint`, `opNorm_bAdjointOn_bClosedSpan_le_of_summable`,
  `bAdjoint`, `bAdjoint_of_not_exists`, `isBAdjoint_bAdjoint`, `bDual_bAdjoint_apply`,
  `eq_bAdjoint_of_isBAdjoint`, `eq_bAdjoint_of_isBAdjoint_of_isBComplete`,
  `bAdjoint_eq_of_isBAdjoint`, and `IsBAdjoint.{id, zero, add, smul, comp}`.

## Source correspondence

* Section 2.3 setup (`main.tex` lines 665–670): `bClosedSpan`, `bClosedSpanElem`,
  `isBAdjointOn_bClosedSpan_iff`, `not_summable_norm_of_isBOrthonormal`, `summable_norm_of_finite`.
* Proposition 2.2 (`main.tex` lines 671–697): `isBBessel_apply_of_summable`, `bPreAdjoint`,
  `hasSum_bPreAdjoint`, `opNorm_bPreAdjoint_le`, `bPreAdjointOfSummable`,
  `hasSum_bPreAdjointOfSummable`, `opNorm_bPreAdjointOfSummable_le`.
* Theorem 2.5 (`\label{exstadj}`, `main.tex` lines 698–726) and Corollary 2.1 (`\label{bdu}`,
  `main.tex` lines 728–736): `exists_bAdjoint_iff_isBBessel`, `exists_isBAdjointOn_iff_isBBessel`,
  `existsUnique_isBAdjointOn_of_isBBessel`, `existsUnique_isBAdjointOn_of_summable`,
  `bAdjointOn`, `bAdjoint`, `IsBAdjoint.{id, zero, add, smul, comp}`.

## Formalization notes

* **Section 2.3 standing hypothesis (`arXiv:2303.16057v1`, `main.tex` line 668)**: When `H` is
  nontrivial and `ι` is infinite (`ι = ℕ`), `IsBOrthonormal b x` forces `‖b‖⁻¹ ≤ ‖x i‖`,
  contradicting `Summable (fun i : ℕ ↦ ‖x i‖)` (`not_summable_norm_nat_of_isBOrthonormal`).
  Replacing `Summable (fun i ↦ ‖x i‖)` with `IsBBessel` of `(U x_i)_i` yields the sharp necessary
  and sufficient characterization (`exists_bAdjoint_iff_isBBessel`).
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_16057

/-! ### Closed linear span and standing-assumption analysis -/

section ClosedSpanAndStanding

/-- The closed linear span $\mathcal{X} = \overline{\mathrm{span}}\{x_i \mid i \in \iota\}$ in `B`
of an indexed family `x : ι → B`. -/
def bClosedSpan (𝕜 : Type*) [RCLike 𝕜] {B ι : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (x : ι → B) : Submodule 𝕜 B :=
  (Submodule.span 𝕜 (Set.range x)).topologicalClosure

theorem bClosedSpan_def (𝕜 : Type*) [RCLike 𝕜] {B ι : Type*} [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (x : ι → B) :
    bClosedSpan 𝕜 x = (Submodule.span 𝕜 (Set.range x)).topologicalClosure := by rfl

/-- `bClosedSpan 𝕜 x` is a closed subset of `B`. -/
theorem isClosed_bClosedSpan (𝕜 : Type*) [RCLike 𝕜] {B ι : Type*} [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (x : ι → B) :
    IsClosed (bClosedSpan 𝕜 x : Set B) := Submodule.isClosed_topologicalClosure _

/-- Every vector `x i` of the family belongs to `bClosedSpan 𝕜 x`. -/
theorem mem_bClosedSpan_range {𝕜 B ι : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (x : ι → B) (i : ι) : x i ∈ bClosedSpan 𝕜 x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The `i`-th generator `x i` viewed as an element of `bClosedSpan 𝕜 x`. -/
def bClosedSpanElem {𝕜 B ι : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (x : ι → B) (i : ι) : bClosedSpan 𝕜 x :=
  ⟨x i, mem_bClosedSpan_range x i⟩

@[simp, grind =] theorem coe_bClosedSpanElem {𝕜 B ι : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (x : ι → B) (i : ι) :
    ((bClosedSpanElem x i : bClosedSpan 𝕜 x) : B) = x i := by rfl

@[grind =] theorem norm_bClosedSpanElem {𝕜 B ι : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (x : ι → B) (i : ι) :
    ‖(bClosedSpanElem x i : bClosedSpan 𝕜 x)‖ = ‖x i‖ := by rfl

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

private lemma dense_span_bClosedSpanElem (x : ι → B) :
    Dense (Submodule.span 𝕜 (Set.range (bClosedSpanElem (𝕜 := 𝕜) x)) : Set (bClosedSpan 𝕜 x)) := by
  let M₀ : Submodule 𝕜 (bClosedSpan 𝕜 x) :=
    Submodule.span 𝕜 (Set.range (bClosedSpanElem (𝕜 := 𝕜) x))
  have hmap : Submodule.map (bClosedSpan 𝕜 x).subtype M₀ = Submodule.span 𝕜 (Set.range x) := by
    rw [Submodule.map_span]; congr 1; ext w; simp [bClosedSpanElem]
  rw [Metric.dense_iff]; intro y ε hε
  obtain ⟨w, hw_span, hw_dist⟩ := Metric.mem_closure_iff.mp y.2 ε hε
  rw [← hmap] at hw_span
  obtain ⟨u, hu_M₀, rfl⟩ := hw_span
  rw [dist_comm] at hw_dist
  exact ⟨u, Metric.mem_ball.mpr hw_dist, hu_M₀⟩

/-- A bounded operator `V : Z →L[𝕜] Z` is a $b$-adjoint of
`U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x` on `bClosedSpan 𝕜 x` if and only if the $b$-adjoint
relation holds on every generator `x i`. -/
theorem isBAdjointOn_bClosedSpan_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x} {V : Z →L[𝕜] Z} :
    IsBAdjointOn b (bClosedSpan 𝕜 x) U V ↔
      ∀ (z : Z) (i : ι), bDual b (V z) (x i) = bDual b z (U (bClosedSpanElem x i) : B) := by
  rw [isBAdjointOn_iff]
  refine ⟨fun h z i ↦ h (bClosedSpanElem x i) z, fun h y z ↦ ?_⟩
  let S : Set (bClosedSpan 𝕜 x) := {u | bDual b (V z) (u : B) = bDual b z (U u : B)}
  have hclosed : IsClosed S :=
    isClosed_eq ((continuous_bDual_right b (V z)).comp continuous_subtype_val)
      ((continuous_bDual_right b z).comp (continuous_subtype_val.comp U.continuous))
  have hspan : ∀ u ∈ Submodule.span 𝕜 (Set.range (bClosedSpanElem (𝕜 := 𝕜) x)), u ∈ S :=
    fun u hu ↦ Submodule.span_induction
      (fun v ⟨i, hv⟩ ↦ by subst hv; exact h z i)
      (by change bDual b (V z) 0 = bDual b z (U 0 : B); simp)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by
        change bDual b (V z) ((u₁ : B) + (u₂ : B)) =
          bDual b z ((U (u₁ + u₂) : bClosedSpan 𝕜 x) : B)
        rw [map_add, Submodule.coe_add, bDual_add_right, bDual_add_right, h₁, h₂])
      (fun c u _ hu' ↦ by
        change bDual b (V z) (c • (u : B)) = bDual b z ((U (c • u) : bClosedSpan 𝕜 x) : B)
        rw [map_smul, Submodule.coe_smul, bDual_smul_right, bDual_smul_right, hu']) hu
  have hcl := closure_minimal (fun u hu ↦ hspan u hu) hclosed
  rw [(dense_span_bClosedSpanElem (𝕜 := 𝕜) x).closure_eq] at hcl
  exact hcl (Set.mem_univ y)

/-- On an infinite index type `ι` when `H` is nontrivial, no $b$-orthonormal family `x : ι → B`
can have summable norms `Summable (fun i ↦ ‖x i‖)`, since `‖b‖⁻¹ ≤ ‖x i‖` for every `i`. -/
theorem not_summable_norm_of_isBOrthonormal [Nontrivial H] [Infinite ι]
    {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBOrthonormal b x) :
    ¬ Summable (fun i : ι ↦ ‖x i‖) := by
  intro hsum
  obtain ⟨h, hh⟩ := exists_ne (0 : H)
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  let i₀ : ι := Classical.arbitrary ι
  have hb_pos : 0 < ‖b‖ := by
    by_contra hb_le; push Not at hb_le
    have hb0 : ‖b‖ = 0 := le_antisymm hb_le (norm_nonneg b)
    have hle := b.le_opNorm₂ h (x i₀)
    rw [hx.norm_apply h i₀, hb0, zero_mul, zero_mul] at hle; linarith
  have hlow : ∀ i : ι, ‖b‖⁻¹ ≤ ‖x i‖ := fun i ↦ by
    have h1 : 1 ≤ ‖x i‖ * ‖b‖ := by nlinarith [hx.norm_apply h i, b.le_opNorm₂ h (x i)]
    exact (inv_le_iff_one_le_mul₀ hb_pos).mpr h1
  have hfin : ({i : ι | ¬ ‖x i‖ < ‖b‖⁻¹} : Set ι).Finite :=
    hsum.tendsto_cofinite_zero (Iio_mem_nhds (inv_pos.mpr hb_pos))
  have huniv : ({i : ι | ¬ ‖x i‖ < ‖b‖⁻¹} : Set ι) = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ not_lt.mpr (hlow i)
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Specialization to `ℕ`: when `H` is nontrivial, no `ℕ`-indexed $b$-orthonormal sequence has
summable norms `∑ i, ‖x i‖ < ∞`. -/
theorem not_summable_norm_nat_of_isBOrthonormal [Nontrivial H]
    {b : H →L[𝕜] B →L[𝕜] Z} {x : ℕ → B} (hx : IsBOrthonormal b x) :
    ¬ Summable (fun i : ℕ ↦ ‖x i‖) := not_summable_norm_of_isBOrthonormal hx

/-- On any finite index type `ι`, `fun i : ι ↦ ‖x i‖` is automatically summable. -/
theorem summable_norm_of_finite [Finite ι] (x : ι → B) : Summable (fun i : ι ↦ ‖x i‖) :=
  Summable.of_finite

end ClosedSpanAndStanding

/-! ### Pre-adjoint operator on $b$-orthonormal bases -/

section PreAdjoint

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

private lemma summable_norm_sq_le_sq_tsum {f : ι → ℝ} (hnonneg : ∀ i, 0 ≤ f i) (hf : Summable f) :
    Summable (fun i ↦ f i ^ 2) ∧ (∑' i, f i ^ 2) ≤ (∑' i, f i) ^ 2 := by
  let S : ℝ := ∑' i, f i
  have hsq_le : ∀ i, f i ^ 2 ≤ S * f i := fun i ↦ by
    calc f i ^ 2 = f i * f i := sq (f i)
      _ ≤ S * f i := mul_le_mul_of_nonneg_right (hf.le_tsum i fun j _ ↦ hnonneg j) (hnonneg i)
  have hsum_sq : Summable (fun i ↦ f i ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ sq_nonneg (f i)) hsq_le (hf.mul_left S)
  exact ⟨hsum_sq,
    (hsum_sq.tsum_le_tsum hsq_le (hf.mul_left S)).trans_eq (by rw [tsum_mul_left, sq])⟩

/-- If `i ↦ ‖x i‖` is summable and `b` satisfies `‖b h y‖ ≤ M * ‖h‖ * ‖y‖` (`0 ≤ M`), then for any
`U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x` the image family `i ↦ (U (bClosedSpanElem x i) : B)` is
`(M * ‖U‖ * ∑' i, ‖x i‖) ^ 2`-$b$-Besselian. -/
theorem isBBesselWithBound_apply_of_summable_of_bound {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ (h : H) (y : B), ‖b h y‖ ≤ M * ‖h‖ * ‖y‖)
    (hsum : Summable (fun i : ι ↦ ‖x i‖)) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    IsBBesselWithBound b (fun i ↦ (U (bClosedSpanElem x i) : B))
      ((M * ‖U‖ * ∑' i, ‖x i‖) ^ 2) := by
  obtain ⟨hsum_sq, htsum_sq⟩ := summable_norm_sq_le_sq_tsum (fun i ↦ norm_nonneg (x i)) hsum
  rw [isBBesselWithBound_iff]
  refine ⟨sq_nonneg _, fun z ↦ ?_⟩
  let C : ℝ := M * ‖U‖ * ‖z‖
  have hterm : ∀ i : ι,
      ‖bDual b z (U (bClosedSpanElem x i) : B)‖ ^ 2 ≤ C ^ 2 * ‖x i‖ ^ 2 := fun i ↦ by
    have h1 : ‖bDual b z (U (bClosedSpanElem x i) : B)‖ ≤ C * ‖x i‖ := by
      calc ‖bDual b z (U (bClosedSpanElem x i) : B)‖
          ≤ M * ‖(U (bClosedSpanElem x i) : B)‖ * ‖z‖ := norm_bDual_le_of_bound hM₀ hM z _
        _ ≤ M * (‖U‖ * ‖bClosedSpanElem (𝕜 := 𝕜) x i‖) * ‖z‖ := by
            gcongr; exact U.le_opNorm (bClosedSpanElem x i)
        _ = C * ‖x i‖ := by rw [norm_bClosedSpanElem]; ring
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow C ‖x i‖ 2)
  have hsum_z : Summable (fun i ↦ ‖bDual b z (U (bClosedSpanElem x i) : B)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (hsum_sq.mul_left (C ^ 2))
  refine ⟨hsum_z, ?_⟩
  calc (∑' i, ‖bDual b z (U (bClosedSpanElem x i) : B)‖ ^ 2)
      ≤ ∑' i, C ^ 2 * ‖x i‖ ^ 2 := hsum_z.tsum_le_tsum hterm (hsum_sq.mul_left (C ^ 2))
    _ = C ^ 2 * ∑' i, ‖x i‖ ^ 2 := tsum_mul_left
    _ ≤ C ^ 2 * (∑' i, ‖x i‖) ^ 2 := mul_le_mul_of_nonneg_left htsum_sq (sq_nonneg C)
    _ = (M * ‖U‖ * ∑' i, ‖x i‖) ^ 2 * ‖z‖ ^ 2 := by dsimp [C]; ring

/-- Canonical operator-norm specialization: when `Summable (fun i ↦ ‖x i‖)`, the family
`i ↦ (U (bClosedSpanElem x i) : B)` is `(‖b‖ * ‖U‖ * ∑' i, ‖x i‖) ^ 2`-$b$-Besselian. -/
theorem isBBesselWithBound_apply_of_summable (b : H →L[𝕜] B →L[𝕜] Z) {x : ι → B}
    (hsum : Summable (fun i : ι ↦ ‖x i‖)) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    IsBBesselWithBound b (fun i ↦ (U (bClosedSpanElem x i) : B))
      ((‖b‖ * ‖U‖ * ∑' i, ‖x i‖) ^ 2) :=
  isBBesselWithBound_apply_of_summable_of_bound (norm_nonneg b) (fun h y ↦ b.le_opNorm₂ h y)
    hsum U

/-- When `Summable (fun i ↦ ‖x i‖)`, the image family `i ↦ (U (bClosedSpanElem x i) : B)` is
$b$-Besselian. -/
theorem isBBessel_apply_of_summable (b : H →L[𝕜] B →L[𝕜] Z) {x : ι → B}
    (hsum : Summable (fun i : ι ↦ ‖x i‖)) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B)) :=
  (isBBesselWithBound_apply_of_summable b hsum U).isBBessel

private def bAnalysisOfBound {b : H →L[𝕜] B →L[𝕜] Z} {y : ι → B} {B₀ : ℝ}
    (hy : IsBBesselWithBound b y B₀) : Z →L[𝕜] lp (fun _ : ι ↦ H) 2 :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨fun i ↦ bDual b z (y i),
        memℓp_gen (by
          have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
          simpa only [h2, Real.rpow_natCast] using hy.summable z)⟩
      map_add' := fun z₁ z₂ ↦ lp.ext <| funext fun i ↦ bDual_add_left b z₁ z₂ (y i)
      map_smul' := fun c z ↦ lp.ext <| funext fun i ↦ bDual_smul_left b c z (y i) }
    (Real.sqrt B₀) fun z ↦ by
      have hnonneg : 0 ≤ Real.sqrt B₀ * ‖z‖ := mul_nonneg (Real.sqrt_nonneg B₀) (norm_nonneg z)
      refine lp.norm_le_of_tsum_le (by norm_num) hnonneg ?_
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
      simp only [h2, Real.rpow_natCast]
      exact (hy.tsum_le z).trans_eq (by rw [mul_pow, Real.sq_sqrt hy.nonneg])

private lemma opNorm_bAnalysisOfBound_le {b : H →L[𝕜] B →L[𝕜] Z} {y : ι → B} {B₀ : ℝ}
    (hy : IsBBesselWithBound b y B₀) : ‖bAnalysisOfBound hy‖ ≤ Real.sqrt B₀ :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B₀) _

private lemma hasSum_adjoint_bAnalysisOfBound {b : H →L[𝕜] B →L[𝕜] Z} {y : ι → B} {B₀ : ℝ}
    (hy : IsBBesselWithBound b y B₀) (c : lp (fun _ : ι ↦ H) 2) :
    HasSum (fun i ↦ b (c i) (y i)) ((bAnalysisOfBound hy).adjoint c) := by
  classical
  have hsingle : ∀ (i : ι) (v : H),
      (bAnalysisOfBound hy).adjoint (lp.single 2 i v) = b v (y i) := fun i v ↦
    ext_inner_right 𝕜 fun z ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, ← inner_bDual_right]; rfl
  simpa [hsingle] using
    (bAnalysisOfBound hy).adjoint.hasSum
      (lp.hasSum_single (E := fun _ : ι ↦ H) (p := 2) ENNReal.ofNat_ne_top c)

/-- The bounded linear pre-adjoint operator $V^* : Z \to Z$ associated with a $b$-orthonormal basis
`x : ι → B`, a bounded operator `U` on `bClosedSpan 𝕜 x`, and a $b$-Besselian image family
`hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))`, sending
$z = \sum_i b(h_i, x_i)$ to $\sum_i b(h_i, U x_i)$. -/
def bPreAdjoint {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x}
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) : Z →L[𝕜] Z :=
  (bAnalysisOfBound (isBBessel_iff.mp hu).choose_spec).adjoint.comp
    (bAnalysisOfBound hx.isBOrthonormal.isBBesselWithBound)

/-- Unconditional Fourier-type series representation of `bPreAdjoint hx hu z` in terms of
`bDual b z (x i)`. -/
theorem hasSum_bPreAdjoint_bDual {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x}
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) (z : Z) :
    HasSum (fun i ↦ b (bDual b z (x i)) (U (bClosedSpanElem x i) : B))
      (bPreAdjoint hx hu z) :=
  hasSum_adjoint_bAnalysisOfBound (isBBessel_iff.mp hu).choose_spec
    (bAnalysisOfBound hx.isBOrthonormal.isBBesselWithBound z)

/-- Whenever `z = ∑ i, b (h i) (x i)` unconditionally, `bPreAdjoint hx hu z` equals the
unconditional sum `∑ i, b (h i) (U (bClosedSpanElem x i) : B)`. -/
theorem hasSum_bPreAdjoint {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x}
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B)))
    {h : ι → H} {z : Z} (hz : HasSum (fun i ↦ b (h i) (x i)) z) :
    HasSum (fun i ↦ b (h i) (U (bClosedSpanElem x i) : B)) (bPreAdjoint hx hu z) := by
  have heq : ∀ i : ι, h i = bDual b z (x i) := hx.isBOrthonormal.eq_bDual_of_hasSum hz
  simpa only [← heq] using hasSum_bPreAdjoint_bDual hx hu z

/-- Operator-norm bound `‖bPreAdjoint hx hu‖ ≤ √B₀` whenever the image family
`i ↦ (U (bClosedSpanElem x i) : B)` is `B₀`-$b$-Besselian. -/
theorem opNorm_bPreAdjoint_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x}
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) {B₀ : ℝ}
    (hB₀ : IsBBesselWithBound b (fun i ↦ (U (bClosedSpanElem x i) : B)) B₀) :
    ‖bPreAdjoint hx hu‖ ≤ Real.sqrt B₀ := by
  let W : Z →L[𝕜] Z :=
    (bAnalysisOfBound hB₀).adjoint.comp (bAnalysisOfBound hx.isBOrthonormal.isBBesselWithBound)
  have hW_eq : bPreAdjoint hx hu = W := ContinuousLinearMap.ext fun z ↦
    (hasSum_bPreAdjoint_bDual hx hu z).unique
      (hasSum_adjoint_bAnalysisOfBound hB₀
        (bAnalysisOfBound hx.isBOrthonormal.isBBesselWithBound z))
  rw [hW_eq]
  calc ‖W‖ ≤ ‖(bAnalysisOfBound hB₀).adjoint‖ *
        ‖bAnalysisOfBound hx.isBOrthonormal.isBBesselWithBound‖ := opNorm_comp_le _ _
    _ = ‖bAnalysisOfBound hB₀‖ *
        ‖bAnalysisOfBound hx.isBOrthonormal.isBBesselWithBound‖ := by rw [opNorm_adjoint_eq]
    _ ≤ Real.sqrt B₀ * Real.sqrt 1 :=
        mul_le_mul (opNorm_bAnalysisOfBound_le hB₀)
          (opNorm_bAnalysisOfBound_le hx.isBOrthonormal.isBBesselWithBound)
          (norm_nonneg _) (Real.sqrt_nonneg B₀)
    _ = Real.sqrt B₀ := by rw [Real.sqrt_one, mul_one]

/-- Action of `bPreAdjoint hx hu` on a single basis generator `b h (x i)`. -/
theorem bPreAdjoint_apply_basis {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x}
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) (h : H) (i : ι) :
    bPreAdjoint hx hu (b h (x i)) = b h (U (bClosedSpanElem x i) : B) := by
  classical
  let c : ι → H := fun j ↦ if j = i then h else 0
  have hc_x : HasSum (fun j ↦ b (c j) (x j)) (b h (x i)) := by
    convert hasSum_ite_eq i (b h (x i)) with j
    dsimp [c]; split_ifs with hji <;> [subst hji; simp]; rfl
  have hc_u : HasSum (fun j ↦ b (c j) (U (bClosedSpanElem x j) : B))
      (b h (U (bClosedSpanElem x i) : B)) := by
    convert hasSum_ite_eq i (b h (U (bClosedSpanElem x i) : B)) with j
    dsimp [c]; split_ifs with hji <;> [subst hji; simp]; rfl
  exact (hasSum_bPreAdjoint hx hu hc_x).unique hc_u

private lemma norm_bDual_le_norm_of_isBOrthonormal {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (z : Z) (i : ι) : ‖bDual b z (x i)‖ ≤ ‖z‖ := by
  have hsq : ‖bDual b z (x i)‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    ((hx.summable_norm_bDual_sq z).le_tsum i fun _ _ ↦ sq_nonneg _).trans
      (hx.tsum_norm_bDual_sq_le z)
  nlinarith [norm_nonneg (bDual b z (x i)), norm_nonneg z]

private lemma norm_bPreAdjoint_term_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) (z : Z) (i : ι) :
    ‖b (bDual b z (x i)) (U (bClosedSpanElem x i) : B)‖ ≤ (‖b‖ * ‖U‖ * ‖z‖) * ‖x i‖ := by
  calc ‖b (bDual b z (x i)) (U (bClosedSpanElem x i) : B)‖
      ≤ ‖b‖ * ‖bDual b z (x i)‖ * ‖(U (bClosedSpanElem x i) : B)‖ := b.le_opNorm₂ _ _
    _ ≤ ‖b‖ * ‖z‖ * (‖U‖ * ‖bClosedSpanElem (𝕜 := 𝕜) x i‖) := by
        gcongr
        · exact norm_bDual_le_norm_of_isBOrthonormal hx.isBOrthonormal z i
        · exact U.le_opNorm (bClosedSpanElem x i)
    _ = (‖b‖ * ‖U‖ * ‖z‖) * ‖x i‖ := by rw [norm_bClosedSpanElem]; ring

private lemma summable_norm_bPreAdjoint_term {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsum : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) (z : Z) :
    Summable (fun i ↦ ‖b (bDual b z (x i)) (U (bClosedSpanElem x i) : B)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_bPreAdjoint_term_le hx U z)
    (hsum.mul_left (‖b‖ * ‖U‖ * ‖z‖))

/-- The pre-adjoint operator $V^* : Z \to Z$ under `Summable (fun i ↦ ‖x i‖)`, constructed directly
from the absolutely convergent series $\sum_i b(\langle z / x_i \rangle, U x_i)$ with operator-norm
bound `‖b‖ * ‖U‖ * ∑' i, ‖x i‖`. -/
def bPreAdjointOfSummable {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsum : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) : Z →L[𝕜] Z :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∑' i, b (bDual b z (x i)) (U (bClosedSpanElem x i) : B)
      map_add' := fun z₁ z₂ ↦ by
        have hs₁ := (summable_norm_bPreAdjoint_term hx hsum U z₁).of_norm
        have hs₂ := (summable_norm_bPreAdjoint_term hx hsum U z₂).of_norm
        simp_rw [bDual_add_left, map_add, add_apply]; exact hs₁.tsum_add hs₂
      map_smul' := fun c z ↦ by
        have hs := (summable_norm_bPreAdjoint_term hx hsum U z).of_norm
        simp_rw [bDual_smul_left, map_smul, smul_apply]; exact (hs.hasSum.const_smul c).tsum_eq }
    (‖b‖ * ‖U‖ * ∑' i, ‖x i‖) fun z ↦ by
      have hs_norm := summable_norm_bPreAdjoint_term hx hsum U z
      calc ‖∑' i, b (bDual b z (x i)) (U (bClosedSpanElem x i) : B)‖
          ≤ ∑' i, ‖b (bDual b z (x i)) (U (bClosedSpanElem x i) : B)‖ :=
            norm_tsum_le_tsum_norm hs_norm
        _ ≤ ∑' i, (‖b‖ * ‖U‖ * ‖z‖) * ‖x i‖ :=
            hs_norm.tsum_le_tsum (norm_bPreAdjoint_term_le hx U z)
              (hsum.mul_left (‖b‖ * ‖U‖ * ‖z‖))
        _ = (‖b‖ * ‖U‖ * ∑' i, ‖x i‖) * ‖z‖ := by rw [tsum_mul_left]; ring

/-- Unconditional series expansion of `bPreAdjointOfSummable hx hsum U z` whenever
`HasSum (fun i ↦ b (h i) (x i)) z`. -/
theorem hasSum_bPreAdjointOfSummable {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsum : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) {h : ι → H} {z : Z}
    (hz : HasSum (fun i ↦ b (h i) (x i)) z) :
    HasSum (fun i ↦ b (h i) (U (bClosedSpanElem x i) : B))
      (bPreAdjointOfSummable hx hsum U z) := by
  have hs : HasSum (fun i ↦ b (bDual b z (x i)) (U (bClosedSpanElem x i) : B))
      (bPreAdjointOfSummable hx hsum U z) := by
    simp only [bPreAdjointOfSummable, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact (summable_norm_bPreAdjoint_term hx hsum U z).of_norm.hasSum
  convert hs using 2 with i
  rw [hx.isBOrthonormal.eq_bDual_of_hasSum hz i]

/-- Canonical operator-norm bound `‖bPreAdjointOfSummable hx hsum U‖ ≤ ‖b‖ * ‖U‖ * ∑' i, ‖x i‖`. -/
theorem opNorm_bPreAdjointOfSummable_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsum : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    ‖bPreAdjointOfSummable hx hsum U‖ ≤ ‖b‖ * ‖U‖ * ∑' i, ‖x i‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (norm_nonneg b) (norm_nonneg U))
      (tsum_nonneg fun _ ↦ norm_nonneg _)) _

/-- `bPreAdjointOfSummable` agrees with `bPreAdjoint` via `isBBessel_apply_of_summable`. -/
theorem bPreAdjointOfSummable_eq_bPreAdjoint {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsum : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    bPreAdjointOfSummable hx hsum U = bPreAdjoint hx (isBBessel_apply_of_summable b hsum U) :=
  ContinuousLinearMap.ext fun z ↦
    (hasSum_bPreAdjointOfSummable hx hsum U (hx.hasSum_bDual z)).unique
      (hasSum_bPreAdjoint_bDual hx (isBBessel_apply_of_summable b hsum U) z)

/-- Explicit bilinear-bound version `‖bPreAdjointOfSummable hx hsum U‖ ≤ M * ‖U‖ * ∑' i, ‖x i‖`
for any `M ≥ 0` satisfying `‖b h y‖ ≤ M * ‖h‖ * ‖y‖`. -/
theorem opNorm_bPreAdjointOfSummable_le_of_bound {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ (h : H) (y : B), ‖b h y‖ ≤ M * ‖h‖ * ‖y‖)
    (hsum : Summable (fun i : ι ↦ ‖x i‖)) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    ‖bPreAdjointOfSummable hx hsum U‖ ≤ M * ‖U‖ * ∑' i, ‖x i‖ := by
  have hB₀ := isBBesselWithBound_apply_of_summable_of_bound hM₀ hM hsum U
  have hnonneg : 0 ≤ M * ‖U‖ * ∑' i, ‖x i‖ :=
    mul_nonneg (mul_nonneg hM₀ (norm_nonneg U)) (tsum_nonneg fun _ ↦ norm_nonneg _)
  rw [bPreAdjointOfSummable_eq_bPreAdjoint hx hsum U]
  exact (opNorm_bPreAdjoint_le hx _ hB₀).trans_eq (Real.sqrt_sq hnonneg)

end PreAdjoint

/-! ### Existence, uniqueness, sharpness, and canonical $b$-adjoint operator -/

section ExistenceUniquenessAndBAdjoint

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- The Hilbert adjoint `(bPreAdjoint hx hu).adjoint` satisfies the $b$-adjoint identity on every
generator `x i`. -/
theorem bDual_adjoint_bPreAdjoint_apply {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x}
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) (z : Z) (i : ι) :
    bDual b ((bPreAdjoint hx hu).adjoint z) (x i) =
      bDual b z (U (bClosedSpanElem x i) : B) :=
  eq_bDual_iff_forall_inner_eq.mpr fun h ↦ by
    rw [inner_bDual_right, ContinuousLinearMap.adjoint_inner_right, bPreAdjoint_apply_basis hx hu]

/-- The Hilbert adjoint `(bPreAdjoint hx hu).adjoint` is a $b$-adjoint of `U` on
`bClosedSpan 𝕜 x`. -/
theorem isBAdjointOn_adjoint_bPreAdjoint {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x}
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) :
    IsBAdjointOn b (bClosedSpan 𝕜 x) U (bPreAdjoint hx hu).adjoint :=
  isBAdjointOn_bClosedSpan_iff.mpr (bDual_adjoint_bPreAdjoint_apply hx hu)

/-- Uniqueness of an operator satisfying prescribed `bDual` values on a $b$-complete family `x`. -/
theorem eq_of_forall_bDual_eq_of_isBComplete {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hc : IsBComplete b x) {V W : Z →L[𝕜] Z}
    (hVW : ∀ (z : Z) (i : ι), bDual b (V z) (x i) = bDual b (W z) (x i)) : V = W := by
  ext z
  refine sub_eq_zero.mp (isBComplete_iff.mp hc (V z - W z) fun i ↦ ?_)
  rw [bDual_sub_left, hVW z i, sub_self]

/-- Any operator `V : Z →L[𝕜] Z` satisfying `bDual b (V z) (x i) = bDual b z (U x_i)` on a
$b$-orthonormal family forces `i ↦ (U (bClosedSpanElem x i) : B)` to be `‖V‖ ^ 2`-$b$-Besselian. -/
theorem isBBesselWithBound_of_forall_bDual_eq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x} {V : Z →L[𝕜] Z}
    (hV : ∀ (z : Z) (i : ι), bDual b (V z) (x i) = bDual b z (U (bClosedSpanElem x i) : B)) :
    IsBBesselWithBound b (fun i ↦ (U (bClosedSpanElem x i) : B)) (‖V‖ ^ 2) := by
  rw [isBBesselWithBound_iff]
  refine ⟨sq_nonneg ‖V‖, fun z ↦ ?_⟩
  have hfun : (fun i ↦ ‖bDual b z (U (bClosedSpanElem x i) : B)‖ ^ 2) =
      fun i ↦ ‖bDual b (V z) (x i)‖ ^ 2 := funext fun i ↦ by rw [hV z i]
  rw [hfun]
  refine ⟨hx.summable_norm_bDual_sq (V z), (hx.tsum_norm_bDual_sq_le (V z)).trans ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm z) 2).trans_eq (mul_pow ‖V‖ ‖z‖ 2)

/-- **Sharp Characterization of Existence of the $b$-Adjoint** on generators: for a
$b$-orthonormal basis `x : ι → B` and `U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x`, there exists
`V : Z →L[𝕜] Z` satisfying `bDual b (V z) (x i) = bDual b z (U x_i)` for all `z` and `i` if and
only if `i ↦ (U (bClosedSpanElem x i) : B)` is $b$-Besselian. -/
theorem exists_bAdjoint_iff_isBBessel {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    (∃ V : Z →L[𝕜] Z, ∀ (z : Z) (i : ι),
      bDual b (V z) (x i) = bDual b z (U (bClosedSpanElem x i) : B)) ↔
      IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B)) :=
  ⟨fun ⟨_, hV⟩ ↦ (isBBesselWithBound_of_forall_bDual_eq hx.isBOrthonormal hV).isBBessel,
    fun hu ↦ ⟨(bPreAdjoint hx hu).adjoint, bDual_adjoint_bPreAdjoint_apply hx hu⟩⟩

/-- **Sharp Characterization of Existence of the Subspace $b$-Adjoint** on `bClosedSpan 𝕜 x`. -/
theorem exists_isBAdjointOn_iff_isBBessel {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    (∃ V : Z →L[𝕜] Z, IsBAdjointOn b (bClosedSpan 𝕜 x) U V) ↔
      IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B)) := by
  simp only [isBAdjointOn_bClosedSpan_iff, exists_bAdjoint_iff_isBBessel hx U]

/-- Existence and uniqueness of `V : Z →L[𝕜] Z` satisfying
`bDual b (V z) (x i) = bDual b z (U (bClosedSpanElem x i) : B)` under `IsBBessel`. -/
theorem existsUnique_bAdjoint_apply_of_isBBessel {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x)
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) :
    ∃! V : Z →L[𝕜] Z, ∀ (z : Z) (i : ι),
      bDual b (V z) (x i) = bDual b z (U (bClosedSpanElem x i) : B) :=
  ⟨(bPreAdjoint hx hu).adjoint, bDual_adjoint_bPreAdjoint_apply hx hu, fun _ hW ↦
    eq_of_forall_bDual_eq_of_isBComplete hx.isBComplete fun z i ↦
      (hW z i).trans (bDual_adjoint_bPreAdjoint_apply hx hu z i).symm⟩

/-- Existence and uniqueness of the $b$-adjoint on `bClosedSpan 𝕜 x` under `IsBBessel`. -/
theorem existsUnique_isBAdjointOn_of_isBBessel {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x)
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) :
    ∃! V : Z →L[𝕜] Z, IsBAdjointOn b (bClosedSpan 𝕜 x) U V := by
  simpa only [isBAdjointOn_bClosedSpan_iff] using existsUnique_bAdjoint_apply_of_isBBessel hx U hu

/-- Existence and uniqueness of `V : Z →L[𝕜] Z` satisfying
`bDual b (V z) (x i) = bDual b z (U (bClosedSpanElem x i) : B)` under `IsBOrthonormalBasis b x`
and `Summable (fun i ↦ ‖x i‖)`. -/
theorem existsUnique_bAdjoint_apply_of_summable {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsum : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    ∃! V : Z →L[𝕜] Z, ∀ (z : Z) (i : ι),
      bDual b (V z) (x i) = bDual b z (U (bClosedSpanElem x i) : B) :=
  existsUnique_bAdjoint_apply_of_isBBessel hx U (isBBessel_apply_of_summable b hsum U)

/-- Existence and uniqueness of `V : Z →L[𝕜] Z` satisfying `IsBAdjointOn b (bClosedSpan 𝕜 x) U V`
under `IsBOrthonormalBasis b x` and `Summable (fun i ↦ ‖x i‖)`. -/
theorem existsUnique_isBAdjointOn_of_summable {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsum : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    ∃! V : Z →L[𝕜] Z, IsBAdjointOn b (bClosedSpan 𝕜 x) U V :=
  existsUnique_isBAdjointOn_of_isBBessel hx U (isBBessel_apply_of_summable b hsum U)

/-- The canonical **$b$-adjoint operator** $U^b : Z \to Z$ of `U : X →L[𝕜] X` on
`X : Submodule 𝕜 B`, equal to a $b$-adjoint when one exists and `0` otherwise. -/
def bAdjointOn (b : H →L[𝕜] B →L[𝕜] Z) (X : Submodule 𝕜 B) (U : X →L[𝕜] X) : Z →L[𝕜] Z := by
  classical exact if h : ∃ V : Z →L[𝕜] Z, IsBAdjointOn b X U V then h.choose else 0

/-- Outside the regime where a $b$-adjoint on `X` exists, `bAdjointOn b X U` is `0`. -/
theorem bAdjointOn_of_not_exists {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X}
    (h : ¬ ∃ V : Z →L[𝕜] Z, IsBAdjointOn b X U V) : bAdjointOn b X U = 0 := by
  classical simp only [bAdjointOn, h, ↓reduceDIte]

/-- Whenever `U` admits some $b$-adjoint on `X`, `bAdjointOn b X U` satisfies `IsBAdjointOn`. -/
theorem isBAdjointOn_bAdjointOn {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X}
    (h : ∃ V : Z →L[𝕜] Z, IsBAdjointOn b X U V) : IsBAdjointOn b X U (bAdjointOn b X U) := by
  classical simp only [bAdjointOn, h, ↓reduceDIte]; exact h.choose_spec

/-- Fundamental duality formula `bDual b (bAdjointOn b X U z) (x : B) = bDual b z (U x : B)`. -/
theorem bDual_bAdjointOn_apply {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X}
    (h : ∃ V : Z →L[𝕜] Z, IsBAdjointOn b X U V) (x : X) (z : Z) :
    bDual b (bAdjointOn b X U z) (x : B) = bDual b z (U x : B) :=
  isBAdjointOn_iff.mp (isBAdjointOn_bAdjointOn h) x z

/-- Uniqueness of `bAdjointOn` when `X` contains a $b$-complete family `x : ι → B`. -/
theorem eq_bAdjointOn_of_isBAdjointOn {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B}
    {x : ι → B} (hc : IsBComplete b x) (hxX : ∀ i : ι, x i ∈ X)
    {U : X →L[𝕜] X} {V : Z →L[𝕜] Z} (hV : IsBAdjointOn b X U V) : V = bAdjointOn b X U :=
  let h_adj := isBAdjointOn_bAdjointOn ⟨V, hV⟩
  eq_of_forall_bDual_eq_of_isBComplete hc fun z i ↦
    (isBAdjointOn_iff.mp hV ⟨x i, hxX i⟩ z).trans
      (isBAdjointOn_iff.mp h_adj ⟨x i, hxX i⟩ z).symm

/-- Symmetric form `bAdjointOn b X U = V` under $b$-completeness. -/
theorem bAdjointOn_eq_of_isBAdjointOn {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B}
    {x : ι → B} (hc : IsBComplete b x) (hxX : ∀ i : ι, x i ∈ X)
    {U : X →L[𝕜] X} {V : Z →L[𝕜] Z} (hV : IsBAdjointOn b X U V) : bAdjointOn b X U = V :=
  (eq_bAdjointOn_of_isBAdjointOn hc hxX hV).symm

/-- Explicit identification `bAdjointOn b (bClosedSpan 𝕜 x) U = (bPreAdjoint hx hu).adjoint`. -/
theorem bAdjointOn_bClosedSpan_eq_adjoint_bPreAdjoint {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x}
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) :
    bAdjointOn b (bClosedSpan 𝕜 x) U = (bPreAdjoint hx hu).adjoint :=
  bAdjointOn_eq_of_isBAdjointOn hx.isBComplete (mem_bClosedSpan_range x)
    (isBAdjointOn_adjoint_bPreAdjoint hx hu)

/-- Operator-norm bound `‖bAdjointOn b (bClosedSpan 𝕜 x) U‖ ≤ ‖b‖ * ‖U‖ * ∑' i, ‖x i‖` under
`IsBOrthonormalBasis b x` and `Summable (fun i ↦ ‖x i‖)`. -/
theorem opNorm_bAdjointOn_bClosedSpan_le_of_summable {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsum : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    ‖bAdjointOn b (bClosedSpan 𝕜 x) U‖ ≤ ‖b‖ * ‖U‖ * ∑' i, ‖x i‖ := by
  rw [bAdjointOn_bClosedSpan_eq_adjoint_bPreAdjoint hx (isBBessel_apply_of_summable b hsum U),
    opNorm_adjoint_eq, ← bPreAdjointOfSummable_eq_bPreAdjoint hx hsum U]
  exact opNorm_bPreAdjointOfSummable_le hx hsum U

/-- The global **$b$-adjoint operator** $U^b : Z \to Z$ of `U : B →L[𝕜] B`, equal to a $b$-adjoint
when one exists and `0` otherwise. -/
def bAdjoint (b : H →L[𝕜] B →L[𝕜] Z) (U : B →L[𝕜] B) : Z →L[𝕜] Z := by
  classical exact if h : ∃ V : Z →L[𝕜] Z, IsBAdjoint b U V then h.choose else 0

/-- Outside the regime where a global $b$-adjoint exists, `bAdjoint b U` is `0`. -/
theorem bAdjoint_of_not_exists {b : H →L[𝕜] B →L[𝕜] Z} {U : B →L[𝕜] B}
    (h : ¬ ∃ V : Z →L[𝕜] Z, IsBAdjoint b U V) : bAdjoint b U = 0 := by
  classical simp only [bAdjoint, h, ↓reduceDIte]

/-- Whenever `U : B →L[𝕜] B` admits a global $b$-adjoint, `bAdjoint b U` satisfies `IsBAdjoint`. -/
theorem isBAdjoint_bAdjoint {b : H →L[𝕜] B →L[𝕜] Z} {U : B →L[𝕜] B}
    (h : ∃ V : Z →L[𝕜] Z, IsBAdjoint b U V) : IsBAdjoint b U (bAdjoint b U) := by
  classical simp only [bAdjoint, h, ↓reduceDIte]; exact h.choose_spec

/-- Global $b$-adjoint duality formula `bDual b (bAdjoint b U z) x = bDual b z (U x)`. -/
theorem bDual_bAdjoint_apply {b : H →L[𝕜] B →L[𝕜] Z} {U : B →L[𝕜] B}
    (h : ∃ V : Z →L[𝕜] Z, IsBAdjoint b U V) (x : B) (z : Z) :
    bDual b (bAdjoint b U z) x = bDual b z (U x) :=
  isBAdjoint_iff.mp (isBAdjoint_bAdjoint h) x z

/-- Uniqueness of `bAdjoint b U` when `bLinearSpan b` is dense in `Z`. -/
theorem eq_bAdjoint_of_isBAdjoint {b : H →L[𝕜] B →L[𝕜] Z}
    (hdense : Dense (bLinearSpan b : Set Z)) {U : B →L[𝕜] B} {V : Z →L[𝕜] Z}
    (hV : IsBAdjoint b U V) : V = bAdjoint b U := by
  have h_adj := isBAdjoint_bAdjoint ⟨V, hV⟩
  ext z
  refine sub_eq_zero.mp (eq_zero_of_forall_bDual_eq_zero hdense fun x ↦ ?_)
  rw [bDual_sub_left, isBAdjoint_iff.mp hV x z, isBAdjoint_iff.mp h_adj x z, sub_self]

/-- Uniqueness of `bAdjoint b U` when `Z` admits a $b$-complete family `x : ι → B`. -/
theorem eq_bAdjoint_of_isBAdjoint_of_isBComplete {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hc : IsBComplete b x) {U : B →L[𝕜] B} {V : Z →L[𝕜] Z} (hV : IsBAdjoint b U V) :
    V = bAdjoint b U :=
  let h_adj := isBAdjoint_bAdjoint ⟨V, hV⟩
  eq_of_forall_bDual_eq_of_isBComplete hc fun z i ↦
    (isBAdjoint_iff.mp hV (x i) z).trans (isBAdjoint_iff.mp h_adj (x i) z).symm

/-- Symmetric form `bAdjoint b U = V` when `bLinearSpan b` is dense in `Z`. -/
theorem bAdjoint_eq_of_isBAdjoint {b : H →L[𝕜] B →L[𝕜] Z}
    (hdense : Dense (bLinearSpan b : Set Z)) {U : B →L[𝕜] B} {V : Z →L[𝕜] Z}
    (hV : IsBAdjoint b U V) : bAdjoint b U = V := (eq_bAdjoint_of_isBAdjoint hdense hV).symm

/-- The identity on `Z` is a $b$-adjoint of the identity on `B`. -/
theorem IsBAdjoint.id (b : H →L[𝕜] B →L[𝕜] Z) :
    IsBAdjoint b (ContinuousLinearMap.id 𝕜 B) (ContinuousLinearMap.id 𝕜 Z) :=
  isBAdjoint_iff.mpr fun _ _ ↦ rfl

/-- The zero operator on `Z` is a $b$-adjoint of the zero operator on `B`. -/
theorem IsBAdjoint.zero (b : H →L[𝕜] B →L[𝕜] Z) :
    IsBAdjoint b (0 : B →L[𝕜] B) (0 : Z →L[𝕜] Z) := isBAdjoint_iff.mpr fun _ _ ↦ by simp

/-- Addition of operators preserves the `IsBAdjoint` relation. -/
theorem IsBAdjoint.add {b : H →L[𝕜] B →L[𝕜] Z} {U₁ U₂ : B →L[𝕜] B} {V₁ V₂ : Z →L[𝕜] Z}
    (h₁ : IsBAdjoint b U₁ V₁) (h₂ : IsBAdjoint b U₂ V₂) :
    IsBAdjoint b (U₁ + U₂) (V₁ + V₂) :=
  isBAdjoint_iff.mpr fun x z ↦ by
    rw [add_apply, add_apply, bDual_add_left, bDual_add_right,
      isBAdjoint_iff.mp h₁ x z, isBAdjoint_iff.mp h₂ x z]

/-- Scalar multiplication acts conjugate-linearly on $b$-adjoints. -/
theorem IsBAdjoint.smul {b : H →L[𝕜] B →L[𝕜] Z} (c : 𝕜) {U : B →L[𝕜] B} {V : Z →L[𝕜] Z}
    (h : IsBAdjoint b U V) : IsBAdjoint b (c • U) (star c • V) :=
  isBAdjoint_iff.mpr fun x z ↦ by
    rw [smul_apply, smul_apply, bDual_smul_left, bDual_smul_right, isBAdjoint_iff.mp h x z]

/-- Composition acts contravariantly on $b$-adjoints. -/
theorem IsBAdjoint.comp {b : H →L[𝕜] B →L[𝕜] Z} {U₁ U₂ : B →L[𝕜] B} {V₁ V₂ : Z →L[𝕜] Z}
    (h₁ : IsBAdjoint b U₁ V₁) (h₂ : IsBAdjoint b U₂ V₂) :
    IsBAdjoint b (U₁.comp U₂) (V₂.comp V₁) :=
  isBAdjoint_iff.mpr fun x z ↦ by
    rw [comp_apply, comp_apply, isBAdjoint_iff.mp h₂ x (V₁ z), isBAdjoint_iff.mp h₁ (U₂ x) z]

end ExistenceUniquenessAndBAdjoint

end Papers.arxiv_2303_16057
