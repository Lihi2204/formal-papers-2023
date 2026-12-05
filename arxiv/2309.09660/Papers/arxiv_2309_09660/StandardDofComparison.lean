module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09660.StandardComparison

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Standard VEM Degrees of Freedom and Scaled Stabilizers Comparison (Section 4)

Formalizes the local degrees of freedom (`\eqref{s-d}`, `\eqref{s-d-1}`, `\eqref{s-d-2}`) and
scaled stabilizers (`\eqref{s-s}`, `\eqref{s-s-1}`) for the standard virtual element space
$\tilde{V}_k(K)$ (`arXiv:2309.09660`, Section 4):

1. **Shifted barycentric moment DOFs (`\label{s-d}`, `\label{s-d-1}`, `\label{s-d-2}`)**:
   `triBarycenter`, `interiorMomentFinset`, `shiftedMonomial`, `StdDofIdx`, `StdDofScaling`,
   `stdDofMomentWeight`, `stdDof`, `stdDofMap`, `eq_zero_of_stdDofs_eq_zero`, and the canonical
   isomorphism `stdDofEquiv : localVemSpace K k ≃ₗ[ℝ] (StdDofIdx k → ℝ)`.
2. **Standard and $h^\alpha$-scaled stabilizers (`\label{s-s}`, `\label{s-s-1}`)**:
   `stdStabilizer`, `stdScaledStabilizer`, `stdStabilizedLocalForm`, exact $P_k$-consistency
   (`stdScaledStabilizer_polyToLocalVem_left`, `stdStabilizedLocalForm_polyToLocalVem_right`),
   definiteness modulo constants (`stdStabilizedLocalForm_self_eq_zero_iff`), coercivity
   (`exists_pos_mul_norm_gradient_sq_le_stdStabilizedLocalForm`), and the concrete $k = 2$
   witness `refTriangle2D_k2_stdComparison_witness`.

## Main declarations

* `triBarycenter`, `interiorMomentFinset`, `shiftedMonomial`, `StdDofIdx`, `StdDofScaling`,
  `stdDofMomentWeight`, `stdDof`, `stdDofMap`, `eq_zero_of_stdDofs_eq_zero`, `stdDofMap_bijective`,
  `stdDofEquiv`.
* `stdStabilizer`, `stdScaledStabilizer`, `stdStabilizedLocalForm`,
  `stdScaledStabilizer_polyToLocalVem_left`, `stdStabilizedLocalForm_polyToLocalVem_right`,
  `stdStabilizedLocalForm_self_eq_zero_iff`,
  `exists_pos_mul_norm_gradient_sq_le_stdStabilizedLocalForm`,
  `refTriangle2D_k2_stdComparison_witness`.

## Source correspondence

`main.tex` (`arXiv:2309.09660`, Section 4):
`\label{s-d}`, `\label{s-s}`, `\label{s-d-1}`, `\label{s-d-2}`, and `\label{s-s-1}`.
-/

public section

namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace FiniteElement
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Polynomial
open scoped RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2

/-! ### Standard Local DOFs (`\label{s-d}`, `\label{s-d-1}`, `\label{s-d-2}`) and Scaled
Stabilizers (`\label{s-s}`, `\label{s-s-1}`) -/

section StandardDofsAndStabilizers

/-- Barycenter $\mathbf{x}_0 = (x_0, y_0)$ of triangle $K$ (`Finset.univ.centroid ℝ K.points`). -/
@[expose] noncomputable def triBarycenter (K : Tri2) : Vec2 := Finset.univ.centroid ℝ K.points

theorem triBarycenter_eq_simplexBarycenter (K : Tri2) : triBarycenter K = simplexBarycenter K :=
  (Affine.Simplex.univ_centroid_eq K).trans (simplexBarycenter_def K).symm

/-- Interior moment exponent index set `{(j, l) | j + l ≤ k - 2}` for `k ≥ 2` (empty for
`k ≤ 1`). -/
def interiorMomentFinset (k : ℕ) : Finset (ℕ × ℕ) :=
  if 2 ≤ k then (Finset.range (k - 1) ×ˢ Finset.range (k - 1)).filter (fun α ↦ α.1 + α.2 ≤ k - 2)
  else ∅

theorem mem_interiorMomentFinset_iff {k : ℕ} {α : ℕ × ℕ} :
    α ∈ interiorMomentFinset k ↔ 2 ≤ k ∧ α.1 + α.2 ≤ k - 2 := by
  dsimp only [interiorMomentFinset]; split_ifs with hk
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hk, h⟩, fun ⟨_, h⟩ ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
  · simp [hk]

private lemma sum_range_sub_eq (m : ℕ) : ∑ a ∈ Finset.range m, (m - a) = (m + 1) * m / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']; simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, ih]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring,
        show (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) by ring,
        show (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
        Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
      ring
    · rw [show (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
        show (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 3) * (k + 1)) by ring,
        Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
      ring

private lemma card_interiorMomentFinset (k : ℕ) :
    (interiorMomentFinset k).card = k * (k - 1) / 2 := by
  by_cases hk : 2 ≤ k
  · have hset : interiorMomentFinset k = (Finset.range (k - 1)).biUnion fun a ↦
        (Finset.range (k - 1 - a)).image fun b ↦ (a, b) := by
      ext ⟨a, b⟩; simp only [mem_interiorMomentFinset_iff, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨a, by omega, b, by omega, rfl, rfl⟩,
        fun ⟨_, _, _, _, rfl, rfl⟩ ↦ ⟨hk, by omega⟩⟩
    rw [hset, Finset.card_biUnion]
    · have hsm : ∀ a ∈ Finset.range (k - 1),
          ((Finset.range (k - 1 - a)).image fun b ↦ (a, b)).card = k - 1 - a := fun a _ ↦ by
        rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).2), Finset.card_range]
      rw [Finset.sum_congr rfl hsm, sum_range_sub_eq (k - 1), show k - 1 + 1 = k by omega]
    · intro a₁ _ a₂ _ hne; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      simp only [Finset.mem_image, Finset.mem_range] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩; rcases hx₂ with ⟨_, _, hb₂⟩
      exact hne (Prod.mk.inj hb₂).1.symm
  · have h0 : interiorMomentFinset k = ∅ := by simp [interiorMomentFinset, hk]
    rw [h0, Finset.card_empty]; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl

/-- Shifted barycentric monomial $(x - x_0)^j (y - y_0)^l$ on `Vec2`. -/
@[expose] noncomputable def shiftedMonomial (K : Tri2) (α : ℕ × ℕ) (x : Vec2) : ℝ :=
  (x.ofLp 0 - (triBarycenter K).ofLp 0) ^ α.1 * (x.ofLp 1 - (triBarycenter K).ofLp 1) ^ α.2

private lemma shiftedMonomial_continuous (K : Tri2) (α : ℕ × ℕ) :
    Continuous (shiftedMonomial K α) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).pow α.1 |>.mul
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub continuous_const).pow α.2)

private lemma setIntegral_hctOpen_pos_of_continuousOn_nonneg {K : Tri2} {f : Vec2 → ℝ}
    (hf_cont : ContinuousOn f K.closedInterior) (hf_nn : ∀ x ∈ hctOpen K, 0 ≤ f x)
    (hf_pos : ∃ x ∈ interior K.closedInterior, 0 < f x) :
    0 < ∫ x in (hctOpen K : Set Vec2), f x := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf_pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_and.mpr ⟨isOpen_interior.mem_nhds hx₀,
      ((hf_cont.mono interior_subset x₀ hx₀).continuousAt
        (isOpen_interior.mem_nhds hx₀)).eventually (Ioi_mem_nhds (half_lt_self hfx₀))⟩)
  have hf_int : IntegrableOn f (hctOpen K) volume :=
    (hf_cont.integrableOn_compact (isCompact_closedInterior K)).mono_set interior_subset
  have hsub : Metric.ball x₀ r ⊆ (hctOpen K : Set Vec2) := fun z hz ↦ (hball hz).1
  have hvol_pos : 0 < (volume : Measure Vec2).real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' isBounded_ball.measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball x₀ r)) :=
    ⟨by simpa using isBounded_ball.measure_lt_top⟩
  have hlow : (f x₀ / 2) * (volume : Measure Vec2).real (Metric.ball x₀ r) ≤
      ∫ x in (hctOpen K : Set Vec2), f x :=
    calc (f x₀ / 2) * (volume : Measure Vec2).real (Metric.ball x₀ r)
        = ∫ _x in Metric.ball x₀ r, f x₀ / 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball x₀ r, f x :=
          setIntegral_mono_on (integrable_const _) (hf_int.mono_set hsub) measurableSet_ball
            fun z hz ↦ (hball hz).2.le
      _ ≤ ∫ x in (hctOpen K : Set Vec2), f x :=
          setIntegral_mono_set hf_int ((ae_restrict_iff' (hctOpen K).isOpen.measurableSet).mpr
            (.of_forall hf_nn)) hsub.eventuallySubset
  exact lt_of_lt_of_le (mul_pos (half_pos hfx₀) hvol_pos) hlow

theorem setIntegral_hctOpen_one_pos (K : Tri2) :
    0 < ∫ _x in (hctOpen K : Set Vec2), (1 : ℝ) :=
  setIntegral_hctOpen_pos_of_continuousOn_nonneg continuousOn_const (fun _ _ ↦ zero_le_one)
    (let ⟨x, hx⟩ := nonempty_interior_closedInterior K; ⟨x, hx, zero_lt_one⟩)

theorem setIntegral_hctOpen_shiftedMonomial_sq_pos (K : Tri2) (α : ℕ × ℕ) :
    0 < ∫ x in (hctOpen K : Set Vec2), (shiftedMonomial K α x) ^ 2 := by
  refine setIntegral_hctOpen_pos_of_continuousOn_nonneg
    ((shiftedMonomial_continuous K α).pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) ?_
  obtain ⟨x₀, hx₀⟩ := nonempty_interior_closedInterior K
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hne_c : ∀ c : Fin 2, ∃ s : ℝ, (s = 0 ∨ s = r / 4) ∧
      (x₀.ofLp c + s) ≠ (triBarycenter K).ofLp c := fun c ↦ by
    by_cases h : x₀.ofLp c = (triBarycenter K).ofLp c
    · exact ⟨r / 4, Or.inr rfl, by linarith⟩
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
  obtain ⟨s0, hs0, hne0⟩ := hne_c 0; obtain ⟨s1, hs1, hne1⟩ := hne_c 1
  let e0 : Vec2 := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  let e1 : Vec2 := PiLp.single 2 (1 : Fin 2) (1 : ℝ)
  let y : Vec2 := x₀ + s0 • e0 + s1 • e1
  have hy_mem : y ∈ interior K.closedInterior := by
    refine hball (Metric.mem_ball.mpr ((by rw [dist_eq_norm, show y - x₀ = s0 • e0 + s1 • e1 by
      simp only [y]; abel] : dist y x₀ = ‖s0 • e0 + s1 • e1‖).trans_lt ?_))
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one]
    have hle : ∀ {s : ℝ}, s = 0 ∨ s = r / 4 → ‖s‖ ≤ r / 4 := by
      rintro s (rfl | rfl); · rw [norm_zero]; positivity
      · exact (Real.norm_of_nonneg (by positivity)).le
    linarith [hle hs0, hle hs1]
  have h0 : y.ofLp 0 - (triBarycenter K).ofLp 0 ≠ 0 := by
    rw [show y.ofLp 0 = x₀.ofLp 0 + s0 by simp [y, e0, e1]]; exact sub_ne_zero.mpr hne0
  have h1 : y.ofLp 1 - (triBarycenter K).ofLp 1 ≠ 0 := by
    rw [show y.ofLp 1 = x₀.ofLp 1 + s1 by simp [y, e0, e1]]; exact sub_ne_zero.mpr hne1
  exact ⟨y, hy_mem, sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero α.1 h0) (pow_ne_zero α.2 h1))⟩

/-- Index type for the $N_K = 3 + 3(k-1) + k(k-1)/2$ standard local VEM DOFs (`\eqref{s-d}`). -/
abbrev StdDofIdx (k : ℕ) := Fin 3 ⊕ (Fin 3 × Fin (k - 1)) ⊕ interiorMomentFinset k

/-- The three interior-moment DOF scalings from `\eqref{s-d}`, `\eqref{s-d-1}`, and
`\eqref{s-d-2}`. -/
inductive StdDofScaling
  | area
  | l2
  | l2Scaled10
  deriving DecidableEq

/-- Interior moment scaling factor for `StdDofScaling` (`\eqref{s-d}`, `\eqref{s-d-1}`,
`\eqref{s-d-2}`). -/
noncomputable def stdDofMomentWeight (s : StdDofScaling) (K : Tri2) (α : ℕ × ℕ) : ℝ :=
  match s with
  | .area => (∫ _x in (hctOpen K : Set Vec2), (1 : ℝ))⁻¹
  | .l2 => (Real.sqrt (∫ x in (hctOpen K : Set Vec2), (shiftedMonomial K α x) ^ 2))⁻¹
  | .l2Scaled10 => 10 * (Real.sqrt (∫ x in (hctOpen K : Set Vec2), (shiftedMonomial K α x) ^ 2))⁻¹

theorem stdDofMomentWeight_pos (s : StdDofScaling) (K : Tri2) (α : ℕ × ℕ) :
    0 < stdDofMomentWeight s K α := by
  cases s
  · exact inv_pos.mpr (setIntegral_hctOpen_one_pos K)
  · exact inv_pos.mpr (Real.sqrt_pos.mpr (setIntegral_hctOpen_shiftedMonomial_sq_pos K α))
  · exact mul_pos (by norm_num)
      (inv_pos.mpr (Real.sqrt_pos.mpr (setIntegral_hctOpen_shiftedMonomial_sq_pos K α)))

private lemma memLp_shiftedMonomial_local (K : Tri2) (α : ℕ × ℕ) :
    MemLp (shiftedMonomial K α) 2 (volume.restrict (hctOpen K : Set Vec2)) := by
  let _ : IsFiniteMeasure (volume.restrict (hctOpen K : Set Vec2)) :=
    ⟨by simp [(isBounded_interior_closedInterior K).measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := hctOpen K) volume
    (isBounded_interior_closedInterior K)
    ((shiftedMonomial_continuous K α).continuousOn)).mono_exponent le_top

private noncomputable def stdMomentLinear (K : Tri2) (k : ℕ) (α : ℕ × ℕ) :
    localVemSpace K k →ₗ[ℝ] ℝ :=
  (innerSL ℝ ((memLp_shiftedMonomial_local K α).toLp (shiftedMonomial K α))).toLinearMap.comp
    ((TauCeti.W1p.valueL (mu := volume) (Omega := hctOpen K) (p := 2)).toLinearMap.comp
      (localVemSpace K k).subtype)

private lemma stdMomentLinear_apply (K : Tri2) (k : ℕ) (α : ℕ × ℕ) (u : localVemSpace K k) :
    stdMomentLinear K k α u =
      ∫ x in (hctOpen K : Set Vec2), shiftedMonomial K α x * TauCeti.W1p.value u.1 x := by
  change ⟪(memLp_shiftedMonomial_local K α).toLp (shiftedMonomial K α),
    TauCeti.W1p.valueL u.1⟫ = _
  rw [L2.inner_def, TauCeti.W1p.valueL_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_shiftedMonomial_local K α).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

private noncomputable def stdEvalFrontier (K : Tri2) (k : ℕ) (x : frontier K.closedInterior) :
    localVemSpace K k →ₗ[ℝ] ℝ :=
  let ev : boundaryPolySpace K k →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ g.1 x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ev.comp (vemLocalTrace K k)

/-- Standard local virtual element DOF functionals $\{F_i\}_{i=1}^{N_K}$ (`\eqref{s-d}`,
`\eqref{s-d-1}`, `\eqref{s-d-2}`) on `localVemSpace K k` (`1 ≤ k`). -/
noncomputable def stdDof (s : StdDofScaling) (K : Tri2) (k : ℕ) (hk : 1 ≤ k)
    (i : StdDofIdx k) : localVemSpace K k →ₗ[ℝ] ℝ :=
  match i with
  | .inl j => stdEvalFrontier K k ⟨K.points j, vertex_mem_frontier K j⟩
  | .inr (.inl ⟨j, l⟩) => stdEvalFrontier K k ⟨edgeNode K k j l, edgeNode_mem_frontier K hk j l⟩
  | .inr (.inr α) => stdDofMomentWeight s K α.1 • stdMomentLinear K k α.1

private lemma stdDof_vertex (s : StdDofScaling) (K : Tri2) (k : ℕ) (hk : 1 ≤ k) (j : Fin 3)
    (u : localVemSpace K k) :
    stdDof s K k hk (.inl j) u = (vemLocalTrace K k u).1 ⟨K.points j, vertex_mem_frontier K j⟩ :=
  rfl

private lemma stdDof_edge (s : StdDofScaling) (K : Tri2) (k : ℕ) (hk : 1 ≤ k) (j : Fin 3)
    (l : Fin (k - 1)) (u : localVemSpace K k) :
    stdDof s K k hk (.inr (.inl ⟨j, l⟩)) u =
      (vemLocalTrace K k u).1 ⟨edgeNode K k j l, edgeNode_mem_frontier K hk j l⟩ := rfl

private lemma stdDof_moment (s : StdDofScaling) (K : Tri2) (k : ℕ) (hk : 1 ≤ k)
    (α : interiorMomentFinset k) (u : localVemSpace K k) :
    stdDof s K k hk (.inr (.inr α)) u =
      stdDofMomentWeight s K α.1 * stdMomentLinear K k α.1 u := rfl

attribute [local irreducible] stdDof stdMomentLinear stdEvalFrontier polyToLocalVem

/-- Bundled linear DOF evaluation map `localVemSpace K k →ₗ[ℝ] (StdDofIdx k → ℝ)`. -/
noncomputable def stdDofMap (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    localVemSpace K k →ₗ[ℝ] (StdDofIdx k → ℝ) :=
  LinearMap.pi fun i ↦ stdDof s K k hk i

theorem stdDofMap_apply (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (u : localVemSpace K k) (i : StdDofIdx k) :
    stdDofMap s K hk u i = stdDof s K k hk i u := by
  rfl

private lemma mem_polyFunSubmodule_shiftedMonomial_span (K : Tri2) {m : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 m) :
    ∃ c : (ℕ × ℕ) → ℝ, p = fun x ↦ ∑ a ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun α ↦ α.1 + α.2 ≤ m), c a * shiftedMonomial K a x := by
  let eShift : Vec2 ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (fun i ↦ -(triBarycenter K).ofLp i))
  have heShift : ∀ x i, eShift x i = x.ofLp i - (triBarycenter K).ofLp i := fun x i ↦ by
    simp [eShift, WithLp.linearEquiv_apply, sub_eq_add_neg, add_comm]
  obtain ⟨r, hr, hpr⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv eShift).mp hp
  let S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun α : ℕ × ℕ ↦ α.1 + α.2 ≤ m)
  refine ⟨fun α ↦ r.coeff (Finsupp.single 0 α.1 + Finsupp.single 1 α.2), funext fun x ↦ ?_⟩
  rw [hpr x, MvPolynomial.eval_eq]; rw [MvPolynomial.mem_restrictTotalDegree] at hr
  let φ : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun α ↦ Finsupp.single 0 α.1 + Finsupp.single 1 α.2
  have hsub : r.support ⊆ S.image φ := fun d hd ↦ by
    have hdeg : d 0 + d 1 ≤ m := by
      have := (MvPolynomial.le_totalDegree hd).trans hr
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
    exact Finset.mem_image.mpr ⟨(d 0, d 1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        hdeg⟩, Finsupp.ext fun i ↦ by fin_cases i <;> simp [φ]⟩
  rw [Finset.sum_subset hsub fun d _ hnd ↦ by simp [MvPolynomial.notMem_support_iff.mp hnd],
    Finset.sum_image (fun a _ b _ h ↦ Prod.ext
      (by simpa [φ] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)
      (by simpa [φ] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h))]
  refine Finset.sum_congr rfl fun α _ ↦ congrArg (r.coeff (φ α) * ·) ?_
  rw [Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]), Fin.prod_univ_two]
  simp [φ, heShift, shiftedMonomial]

private lemma memLp_laplacianPoly_local (K : Tri2) {k : ℕ} (p : laplacianPolySubmodule k) :
    MemLp p.1 2 (volume.restrict (hctOpen K)) := by
  let _ : IsFiniteMeasure (volume.restrict (hctOpen K : Set Vec2)) :=
    ⟨by simp [(isBounded_interior_closedInterior K).measure_lt_top]⟩
  by_cases hk : 2 ≤ k
  · exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := hctOpen K) volume
      (isBounded_interior_closedInterior K) (closure_hctOpen K ▸
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          ((mem_laplacianPolySubmodule_iff.mp p.2).2 hk)).1.continuous.continuousOn)).mono_exponent
      le_top
  · rw [(mem_laplacianPolySubmodule_iff.mp p.2).1 (by omega)]; exact MemLp.zero

private lemma poincare_const_w1p0_hctOpen (K : Tri2) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ w : TauCeti.W1p0 volume (hctOpen K) 2,
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2)‖ ≤
        C_P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume (hctOpen K) 2)‖ := by
  have hgen : ∀ (Ω : Opens Vec2) (_ : Ω = ⟨interior K.closedInterior,
      (isConformingMesh_singleton K).isOpen⟩),
      ∃ C_P : ℝ, 0 < C_P ∧ ∀ w : TauCeti.W1p0 volume Ω 2,
        ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤
          C_P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ := by
    rintro Ω rfl; exact poincare_const_w1p0 (isConformingMesh_singleton K)
  exact hgen (hctOpen K) (Opens.ext (coe_hctOpen K))

private lemma eq_zero_of_stdDofs_eq_zero_integral (s : StdDofScaling) (K : Tri2) {k : ℕ}
    (hk : 1 ≤ k) (u : localVemSpace K k)
    (hu : ∀ i : StdDofIdx k, stdDof s K k hk i u = 0) :
    ∫ x in (hctOpen K : Set Vec2),
      (vemLocalLaplacian K k u).1 x * TauCeti.W1p.value u.1 x = 0 := by
  by_cases hk2 : 2 ≤ k
  · obtain ⟨c, hc⟩ := mem_polyFunSubmodule_shiftedMonomial_span K
      ((mem_laplacianPolySubmodule_iff.mp (vemLocalLaplacian K k u).2).2 hk2)
    have hset : ((Finset.range (k - 2 + 1) ×ˢ Finset.range (k - 2 + 1)).filter
        (fun α : ℕ × ℕ ↦ α.1 + α.2 ≤ k - 2)) = interiorMomentFinset k := by
      ext α; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        mem_interiorMomentFinset_iff]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨hk2, h⟩, fun ⟨_, h⟩ ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
    have hconv : (fun x ↦ (vemLocalLaplacian K k u).1 x * TauCeti.W1p.value u.1 x) =
        fun x ↦ ∑ α ∈ interiorMomentFinset k,
          c α * (shiftedMonomial K α x * TauCeti.W1p.value u.1 x) := by
      ext x; rw [hc, hset, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ by ring
    have hint_term : ∀ α ∈ interiorMomentFinset k,
        IntegrableOn (fun x ↦ c α * (shiftedMonomial K α x * TauCeti.W1p.value u.1 x))
          (hctOpen K) volume ∧
        ∫ x in (hctOpen K : Set Vec2),
          c α * (shiftedMonomial K α x * TauCeti.W1p.value u.1 x) = 0 := fun α hα ↦ by
      have hm :=
        (memLp_shiftedMonomial_local K α).integrable_mul (Lp.memLp (TauCeti.W1p.value u.1))
      refine ⟨hm.const_mul (c α), ?_⟩
      have hi : stdDofMomentWeight s K α * stdMomentLinear K k α u = 0 :=
        (stdDof_moment s K k hk ⟨α, hα⟩ u).symm.trans (hu (.inr (.inr ⟨α, hα⟩)))
      have hm0 := (mul_eq_zero.mp hi).resolve_left (stdDofMomentWeight_pos s K α).ne'
      rw [stdMomentLinear_apply] at hm0
      rw [integral_const_mul, hm0, mul_zero]
    rw [hconv, integral_finsetSum _ fun α hα ↦ (hint_term α hα).1]
    exact Finset.sum_eq_zero fun α hα ↦ (hint_term α hα).2
  · rw [(mem_laplacianPolySubmodule_iff.mp (vemLocalLaplacian K k u).2).1 (by omega)]
    simp only [Pi.zero_apply, zero_mul, integral_zero]

/-- **DOF unisolvence (`\eqref{s-d}`, `\eqref{s-d-1}`, `\eqref{s-d-2}`)**: if all standard DOFs
vanish on `u ∈ localVemSpace K k` (`k ≥ 1`), then `u = 0`. -/
theorem eq_zero_of_stdDofs_eq_zero (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (u : localVemSpace K k) (hu : ∀ i : StdDofIdx k, stdDof s K k hk i u = 0) : u = 0 := by
  have hnodes : boundaryPolyToNodes K k hk (vemLocalTrace K k u) = 0 :=
    Prod.ext
      (funext fun j ↦ (boundaryPolyToNodes_fst K hk _ j).trans
        ((stdDof_vertex s K k hk j u).symm.trans (hu (.inl j))))
      (funext fun ⟨j, l⟩ ↦ (boundaryPolyToNodes_snd K hk _ j l).trans
        ((stdDof_edge s K k hk j l u).symm.trans (hu (.inr (.inl ⟨j, l⟩)))))
  have htr0 : vemLocalTrace K k u = 0 := (boundaryPolyEquivNodes K hk).injective
    (((boundaryPolyEquivNodes_apply K hk _).trans hnodes).trans
      (map_zero (boundaryPolyEquivNodes K hk)).symm)
  let u0 : TauCeti.W1p0 volume (hctOpen K) 2 :=
    ⟨u.1, (vemLocalTrace_eq_zero_iff_mem_w1p0Submodule K k u).mp htr0⟩
  have hweak := (hasWeakLaplacian_iff_forall_w1p0 K u.1
    (memLp_laplacianPoly_local K (vemLocalLaplacian K k u))).mp
    (hasWeakLaplacian_vemLocalLaplacian K k u) u0
  have hint_zero := eq_zero_of_stdDofs_eq_zero_integral s K hk u hu
  have hweak0 : ⟪TauCeti.W1p.gradient u0.1, TauCeti.W1p.gradient u0.1⟫ = 0 :=
    hweak.trans ((congrArg Neg.neg hint_zero).trans neg_zero)
  have hgu0 : TauCeti.W1p.gradient u0.1 = 0 := inner_self_eq_zero.mp hweak0
  obtain ⟨C_P, _, hpoinc⟩ := poincare_const_w1p0_hctOpen K
  have hval_le : ‖TauCeti.W1p.value u0.1‖ ≤ C_P * ‖TauCeti.W1p.gradient u0.1‖ := hpoinc u0
  rw [hgu0, norm_zero, mul_zero] at hval_le
  exact Subtype.ext (TauCeti.W1p.ext_value ((norm_le_zero_iff.mp hval_le).trans
    ((TauCeti.W1p.valueL_apply 0).symm.trans (map_zero TauCeti.W1p.valueL)).symm))

theorem stdDofMap_bijective (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (stdDofMap s K hk) := by
  have hinj : Function.Injective (stdDofMap s K hk) := by
    rw [injective_iff_map_eq_zero]
    exact fun u hu ↦ eq_zero_of_stdDofs_eq_zero s K hk u fun i ↦
      (stdDofMap_apply s K hk u i).symm.trans ((congrFun hu i).trans (Pi.zero_apply i))
  have hfin : Module.finrank ℝ (localVemSpace K k) = Module.finrank ℝ (StdDofIdx k → ℝ) := by
    rw [finrank_localVemSpace K hk, Module.finrank_pi, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      card_interiorMomentFinset k]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Canonical DOF linear isomorphism $\tilde{V}_k(K) \simeq \mathbb{R}^{N_K}$ (`\eqref{s-d}`,
`\eqref{s-d-1}`, `\eqref{s-d-2}`). -/
noncomputable def stdDofEquiv (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    localVemSpace K k ≃ₗ[ℝ] (StdDofIdx k → ℝ) :=
  LinearEquiv.ofBijective (stdDofMap s K hk) (stdDofMap_bijective s K hk)

/-- Standard VEM local stabilizer (`\eqref{s-s}`):
$S(\tilde{u} - \Pi_h^1 \tilde{u}, \tilde{v} - \Pi_h^1 \tilde{v})_K =
\sum_{i=1}^{N_K} F_i(\tilde{u} - \Pi_h^1 \tilde{u}) F_i(\tilde{v} - \Pi_h^1 \tilde{v})$. -/
noncomputable def stdStabilizer (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (u v : localVemSpace K k) : ℝ :=
  ∑ i : StdDofIdx k,
    stdDof s K k hk i (u - polyToLocalVem K k (stdH1Proj K k u)) *
      stdDof s K k hk i (v - polyToLocalVem K k (stdH1Proj K k v))

/-- $h^\alpha$-scaled standard VEM stabilizer (`\eqref{s-s-1}`). -/
noncomputable def stdScaledStabilizer (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (h α : ℝ) (u v : localVemSpace K k) : ℝ :=
  h ^ α * stdStabilizer s K hk u v

/-- Stabilized standard VEM local bilinear form
$a_K^{\mathrm{std},\alpha}(u, v) = (\nabla \Pi_h^1 u, \nabla \Pi_h^1 v)_K +
h^\alpha S(u - \Pi_h^1 u, v - \Pi_h^1 v)_K$. -/
noncomputable def stdStabilizedLocalForm (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (h α : ℝ) (u v : localVemSpace K k) : ℝ :=
  ⟪TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k u)).1,
    TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k v)).1⟫ +
    stdScaledStabilizer s K hk h α u v

theorem stdStabilizer_symm (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (u v : localVemSpace K k) : stdStabilizer s K hk u v = stdStabilizer s K hk v u :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem stdScaledStabilizer_symm (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (h α : ℝ) (u v : localVemSpace K k) :
    stdScaledStabilizer s K hk h α u v = stdScaledStabilizer s K hk h α v u := by
  dsimp only [stdScaledStabilizer]; rw [stdStabilizer_symm]

theorem stdStabilizedLocalForm_symm (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (h α : ℝ) (u v : localVemSpace K k) :
    stdStabilizedLocalForm s K hk h α u v = stdStabilizedLocalForm s K hk h α v u := by
  dsimp only [stdStabilizedLocalForm]; rw [real_inner_comm, stdScaledStabilizer_symm]

theorem stdStabilizer_self_nonneg (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (u : localVemSpace K k) : 0 ≤ stdStabilizer s K hk u u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem stdScaledStabilizer_self_nonneg (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    {h : ℝ} (hh : 0 < h) (α : ℝ) (u : localVemSpace K k) :
    0 ≤ stdScaledStabilizer s K hk h α u u :=
  mul_nonneg (Real.rpow_nonneg hh.le α) (stdStabilizer_self_nonneg s K hk u)

theorem stdStabilizedLocalForm_self_nonneg (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    {h : ℝ} (hh : 0 < h) (α : ℝ) (u : localVemSpace K k) :
    0 ≤ stdStabilizedLocalForm s K hk h α u u :=
  add_nonneg real_inner_self_nonneg (stdScaledStabilizer_self_nonneg s K hk hh α u)

/-- Exact $P_k$-consistency of the standard stabilizer: $S(\cdot, \cdot)_K$ vanishes whenever an
argument lies in $P_k(K)$. -/
theorem stdScaledStabilizer_polyToLocalVem_left (s : StdDofScaling) (K : Tri2) {k : ℕ}
    (hk : 1 ≤ k) (h α : ℝ) (p : Module.polyFunSubmodule Vec2 k) (v : localVemSpace K k) :
    stdScaledStabilizer s K hk h α (polyToLocalVem K k p) v = 0 := by
  let x₀ : localVemSpace K k := polyToLocalVem K k p
  have hz : x₀ - polyToLocalVem K k (stdH1Proj K k x₀) = 0 :=
    (congrArg (fun q ↦ x₀ - polyToLocalVem K k q) (stdH1Proj_polyToLocalVem K k p)).trans
      (sub_self x₀)
  have hsum : ∑ i : StdDofIdx k,
      stdDof s K k hk i (x₀ - polyToLocalVem K k (stdH1Proj K k x₀)) *
        stdDof s K k hk i (v - polyToLocalVem K k (stdH1Proj K k v)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      (congrArg (· * stdDof s K k hk i (v - polyToLocalVem K k (stdH1Proj K k v)))
        ((congrArg (stdDof s K k hk i) hz).trans (map_zero (stdDof s K k hk i)))).trans
        (zero_mul _)
  exact (congrArg (h ^ α * ·) hsum).trans (mul_zero _)

/-- Exact $P_k$-consistency of the stabilized local bilinear form:
$a_K^{\mathrm{std},\alpha}(u, p) = (\nabla u, \nabla p)_K$ for all $p \in P_k(K)$. -/
theorem stdStabilizedLocalForm_polyToLocalVem_right (s : StdDofScaling) (K : Tri2) {k : ℕ}
    (hk : 1 ≤ k) (h α : ℝ) (u : localVemSpace K k) (p : Module.polyFunSubmodule Vec2 k) :
    stdStabilizedLocalForm s K hk h α u (polyToLocalVem K k p) =
      ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ := by
  let x₀ : localVemSpace K k := polyToLocalVem K k p
  have hz : x₀ - polyToLocalVem K k (stdH1Proj K k x₀) = 0 :=
    (congrArg (fun q ↦ x₀ - polyToLocalVem K k q) (stdH1Proj_polyToLocalVem K k p)).trans
      (sub_self x₀)
  have hsum : ∑ i : StdDofIdx k,
      stdDof s K k hk i (u - polyToLocalVem K k (stdH1Proj K k u)) *
        stdDof s K k hk i (x₀ - polyToLocalVem K k (stdH1Proj K k x₀)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      (congrArg (stdDof s K k hk i (u - polyToLocalVem K k (stdH1Proj K k u)) * ·)
        ((congrArg (stdDof s K k hk i) hz).trans (map_zero (stdDof s K k hk i)))).trans
        (mul_zero _)
  have hstab : stdScaledStabilizer s K hk h α u x₀ = 0 :=
    (congrArg (h ^ α * ·) hsum).trans (mul_zero _)
  have hgrad : ⟪TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k u)).1,
        TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k x₀)).1⟫ =
      ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient x₀.1⟫ :=
    (congrArg (fun q ↦ ⟪TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k u)).1,
        TauCeti.W1p.gradient (polyToLocalVem K k q).1⟫) (stdH1Proj_polyToLocalVem K k p)).trans
      (stdH1Proj_grad_eq K k u p)
  exact (congrArg₂ (· + ·) hgrad hstab).trans (add_zero _)

/-- **Definiteness modulo constants** (`0 < h`): `a_K^{std, α}(u, u) = 0` iff `u` is constant on
`K`, eliminating the `k ≥ 2` kernel of unstabilized $\Pi_h^1$. -/
theorem stdStabilizedLocalForm_self_eq_zero_iff (s : StdDofScaling) (K : Tri2) {k : ℕ}
    (hk : 1 ≤ k) {h : ℝ} (hh : 0 < h) (α : ℝ) (u : localVemSpace K k) :
    stdStabilizedLocalForm s K hk h α u u = 0 ↔
      ∃ c : ℝ, u = polyToLocalVem K k ⟨fun _ ↦ c, polyFun_const_mem k c⟩ := by
  constructor
  · intro h0
    have hsum : ⟪localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u)),
        localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u))⟫ +
        stdScaledStabilizer s K hk h α u u = 0 := by
      simpa only [stdStabilizedLocalForm, localVemGrad_apply] using h0
    have hnn1 : 0 ≤ ⟪localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u)),
        localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u))⟫ := real_inner_self_nonneg
    have hnn2 := stdScaledStabilizer_self_nonneg s K hk hh α u
    have hproj_grad : localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u)) = 0 :=
      inner_self_eq_zero.mp (le_antisymm (by linarith) hnn1)
    have hscaled0 : stdScaledStabilizer s K hk h α u u = 0 := le_antisymm (by linarith) hnn2
    have hstab0 : stdStabilizer s K hk u u = 0 :=
      (mul_eq_zero.mp hscaled0).resolve_left (Real.rpow_pos_of_pos hh α).ne'
    have hu_eq : u = polyToLocalVem K k (stdH1Proj K k u) := sub_eq_zero.mp
      (eq_zero_of_stdDofs_eq_zero s K hk _ fun i ↦ mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _)).mp hstab0
          i (Finset.mem_univ i)))
    have hpc := polyFun_eq_const_of_gradient_polyToLocalVem_eq_zero K k (stdH1Proj K k u) hproj_grad
    exact ⟨(stdH1Proj K k u).1 0, hu_eq.trans (congrArg (polyToLocalVem K k) hpc)⟩
  · rintro ⟨c, rfl⟩
    rw [stdStabilizedLocalForm_polyToLocalVem_right, ← localVemGrad_apply K k,
      localVemGrad_polyToLocalVem_const, inner_zero_right]

private lemma stdStabilizer_def (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (u v : localVemSpace K k) :
    stdStabilizer s K hk u v = ∑ i : StdDofIdx k,
      stdDof s K k hk i (u - polyToLocalVem K k (stdH1Proj K k u)) *
        stdDof s K k hk i (v - polyToLocalVem K k (stdH1Proj K k v)) := by
  rfl

private lemma stdScaledStabilizer_def (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (h α : ℝ) (u v : localVemSpace K k) :
    stdScaledStabilizer s K hk h α u v = h ^ α * stdStabilizer s K hk u v := by
  rfl

private lemma stdStabilizedLocalForm_def (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (h α : ℝ) (u v : localVemSpace K k) :
    stdStabilizedLocalForm s K hk h α u v =
      ⟪TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k u)).1,
        TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k v)).1⟫ +
        stdScaledStabilizer s K hk h α u v := by
  rfl

attribute [local irreducible] stdDofMap stdStabilizer stdScaledStabilizer stdStabilizedLocalForm

private lemma stdProjResidual_add (K : Tri2) (k : ℕ) (u₁ u₂ : localVemSpace K k) :
    (u₁ + u₂) - polyToLocalVem K k (stdH1Proj K k (u₁ + u₂)) =
      (u₁ - polyToLocalVem K k (stdH1Proj K k u₁)) +
        (u₂ - polyToLocalVem K k (stdH1Proj K k u₂)) := by
  let a₁ := polyToLocalVem K k (stdH1Proj K k u₁)
  let a₂ := polyToLocalVem K k (stdH1Proj K k u₂)
  have hp : polyToLocalVem K k (stdH1Proj K k (u₁ + u₂)) = a₁ + a₂ :=
    (congrArg (polyToLocalVem K k) ((stdH1Proj K k).map_add u₁ u₂)).trans
      ((polyToLocalVem K k).map_add (stdH1Proj K k u₁) (stdH1Proj K k u₂))
  exact (congrArg ((u₁ + u₂) - ·) hp).trans (sub_add_sub_comm u₁ a₁ u₂ a₂).symm

private lemma stdProjResidual_smul (K : Tri2) (k : ℕ) (c : ℝ) (u : localVemSpace K k) :
    (c • u) - polyToLocalVem K k (stdH1Proj K k (c • u)) =
      c • (u - polyToLocalVem K k (stdH1Proj K k u)) := by
  let a := polyToLocalVem K k (stdH1Proj K k u)
  have hp : polyToLocalVem K k (stdH1Proj K k (c • u)) = c • a :=
    (congrArg (polyToLocalVem K k) ((stdH1Proj K k).map_smul c u)).trans
      ((polyToLocalVem K k).map_smul c (stdH1Proj K k u))
  exact (congrArg ((c • u) - ·) hp).trans (smul_sub c u a).symm

private noncomputable def stdCoercivityPhi (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.ker (vemFrontierInt K k) →ₗ[ℝ]
      (Lp Vec2 2 (volume.restrict (hctOpen K : Set Vec2))) × (StdDofIdx k → ℝ) where
  toFun z := (localVemGrad K k (polyToLocalVem K k (stdH1Proj K k z.1)),
    stdDofMap s K hk (z.1 - polyToLocalVem K k (stdH1Proj K k z.1)))
  map_add' z₁ z₂ := by
    apply Prod.ext
    · exact (congrArg (localVemGrad K k) ((congrArg (polyToLocalVem K k)
        ((stdH1Proj K k).map_add z₁.1 z₂.1)).trans
        ((polyToLocalVem K k).map_add _ _))).trans ((localVemGrad K k).map_add _ _)
    · exact (congrArg (stdDofMap s K hk) (stdProjResidual_add K k z₁.1 z₂.1)).trans
        ((stdDofMap s K hk).map_add _ _)
  map_smul' c z := by
    apply Prod.ext
    · exact (congrArg (localVemGrad K k) ((congrArg (polyToLocalVem K k)
        ((stdH1Proj K k).map_smul c z.1)).trans
        ((polyToLocalVem K k).map_smul c _))).trans ((localVemGrad K k).map_smul c _)
    · exact (congrArg (stdDofMap s K hk) (stdProjResidual_smul K k c z.1)).trans
        ((stdDofMap s K hk).map_smul c _)

private lemma stdCoercivityPhi_fst (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (z : LinearMap.ker (vemFrontierInt K k)) :
    (stdCoercivityPhi s K hk z).1 = localVemGrad K k (polyToLocalVem K k (stdH1Proj K k z.1)) := by
  rfl

private lemma stdCoercivityPhi_snd (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k)
    (z : LinearMap.ker (vemFrontierInt K k)) :
    (stdCoercivityPhi s K hk z).2 =
      stdDofMap s K hk (z.1 - polyToLocalVem K k (stdH1Proj K k z.1)) := by
  rfl

attribute [local irreducible] stdCoercivityPhi

private lemma stdCoercivityPhi_ker_eq_bot (s : StdDofScaling) (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.ker (stdCoercivityPhi s K hk) = ⊥ := by
  rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]; intro z hz
  have hgrad : localVemGrad K k (polyToLocalVem K k (stdH1Proj K k z.1)) = 0 :=
    (stdCoercivityPhi_fst s K hk z).symm.trans (congrArg Prod.fst hz)
  have hmap : stdDofMap s K hk (z.1 - polyToLocalVem K k (stdH1Proj K k z.1)) = 0 :=
    (stdCoercivityPhi_snd s K hk z).symm.trans (congrArg Prod.snd hz)
  have hz_eq : z.1 = polyToLocalVem K k (stdH1Proj K k z.1) :=
    sub_eq_zero.mp (eq_zero_of_stdDofs_eq_zero s K hk _ fun i ↦
      (stdDofMap_apply s K hk _ i).symm.trans ((congrFun hmap i).trans (Pi.zero_apply i)))
  have hp_const := polyFun_eq_const_of_gradient_polyToLocalVem_eq_zero K k
    (stdH1Proj K k z.1) hgrad
  have hfz : vemFrontierInt K k z.1 = 0 := z.2
  rw [hz_eq, hp_const, vemFrontierInt_polyToLocalVem_const] at hfz
  have hc0 := (mul_eq_zero.mp hfz).resolve_left (hausdorffMeasure_frontier_pos K).ne'
  have h0' : (⟨fun _ ↦ (stdH1Proj K k z.1).1 0,
      polyFun_const_mem k ((stdH1Proj K k z.1).1 0)⟩ : Module.polyFunSubmodule Vec2 k) = 0 :=
    Subtype.ext (funext fun _ ↦ hc0)
  have hz0 : z.1 = 0 := hz_eq.trans ((congrArg (polyToLocalVem K k)
    (hp_const.trans h0')).trans (map_zero (polyToLocalVem K k)))
  exact Subtype.ext hz0

private lemma prod_norm_sq_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (x : E × F) :
    ‖x‖ ^ 2 ≤ 2 * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
  have hmax : ‖x‖ = max ‖x.1‖ ‖x.2‖ := rfl
  rw [hmax]
  rcases max_choice ‖x.1‖ ‖x.2‖ with hm | hm <;> rw [hm] <;>
    nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]

private lemma pi_norm_sq_le_card_succ_mul_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ^ 2 ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) * ∑ i : ι, v i * v i := by
  have hpi : ‖v‖ ≤ ∑ i : ι, |v i| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦
      (Real.norm_eq_abs (v i)).le.trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i))
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i ↦ |v i|)
  have hsum : ∑ i : ι, |v i| ^ 2 = ∑ i : ι, v i * v i :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs _).trans (sq _)
  rw [hsum, Finset.card_univ] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hpi 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))

private lemma coercivity_scalar_algebra {G Z A B P S K_a ha n : ℝ}
    (hG : 0 ≤ G) (hKa : 0 < K_a) (hha : 0 ≤ ha) (hS : 0 ≤ S) (hn : 1 ≤ n)
    (h1 : G ≤ Z) (h2 : Z ≤ K_a * P) (h3 : P ^ 2 ≤ 2 * (A ^ 2 + B ^ 2)) (h4 : B ^ 2 ≤ n * S) :
    (min 1 ha / (K_a ^ 2 * 2 * n)) * G ^ 2 ≤ A ^ 2 + ha * S := by
  have hc_pos : 0 ≤ min 1 ha / (K_a ^ 2 * 2 * n) := by positivity
  have h12 : G ^ 2 ≤ K_a ^ 2 * P ^ 2 := by
    calc G ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hG h1 2
      _ ≤ (K_a * P) ^ 2 := pow_le_pow_left₀ (hG.trans h1) h2 2
      _ = K_a ^ 2 * P ^ 2 := mul_pow K_a P 2
  have hcomb : A ^ 2 + B ^ 2 ≤ n * (A ^ 2 + S) := by
    linarith [le_mul_of_one_le_left (sq_nonneg A) hn]
  have hG_sq : G ^ 2 ≤ K_a ^ 2 * 2 * n * (A ^ 2 + S) := by
    calc G ^ 2 ≤ K_a ^ 2 * (2 * (A ^ 2 + B ^ 2)) :=
          h12.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg K_a))
      _ ≤ K_a ^ 2 * (2 * (n * (A ^ 2 + S))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb (by norm_num)) (sq_nonneg K_a)
      _ = K_a ^ 2 * 2 * n * (A ^ 2 + S) := by ring
  have hmin : min 1 ha * (A ^ 2 + S) ≤ A ^ 2 + ha * S := by
    have ha1 := mul_le_mul_of_nonneg_right (min_le_left 1 ha) (sq_nonneg A)
    have ha2 := mul_le_mul_of_nonneg_right (min_le_right 1 ha) hS
    rw [one_mul] at ha1; linarith
  calc (min 1 ha / (K_a ^ 2 * 2 * n)) * G ^ 2
      ≤ (min 1 ha / (K_a ^ 2 * 2 * n)) * (K_a ^ 2 * 2 * n * (A ^ 2 + S)) :=
          mul_le_mul_of_nonneg_left hG_sq hc_pos
    _ = min 1 ha * (A ^ 2 + S) := by field_simp
    _ ≤ A ^ 2 + ha * S := hmin

/-- **Norm coercivity of the stabilized standard VEM bilinear form** (`0 < h`, `1 ≤ k`):
there exists $c > 0$ depending on $K, k, s, h, \alpha$ such that
$c \|\nabla \tilde{u}\|_{L^2(K)}^2 \le a_K^{\mathrm{std},\alpha}(\tilde{u}, \tilde{u})$ for all
$\tilde{u} \in \tilde{V}_k(K)$. -/
theorem exists_pos_mul_norm_gradient_sq_le_stdStabilizedLocalForm (s : StdDofScaling) (K : Tri2)
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 < h) (α : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : localVemSpace K k,
      c * ‖TauCeti.W1p.gradient u.1‖ ^ 2 ≤ stdStabilizedLocalForm s K hk h α u u := by
  let Z := LinearMap.ker (vemFrontierInt K k)
  let _ : FiniteDimensional ℝ Z := Submodule.finiteDimensional_of_le (le_top : Z ≤ ⊤)
  obtain ⟨K_a, hKa_pos, hanti⟩ :=
    (stdCoercivityPhi s K hk).exists_antilipschitzWith (stdCoercivityPhi_ker_eq_bot s K hk)
  let nCard : ℕ := Fintype.card (StdDofIdx k) + 1
  have hnCard : 0 < (nCard : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let c : ℝ := min 1 (h ^ α) / ((K_a : ℝ) ^ 2 * 2 * nCard)
  have hc_pos : 0 < c := div_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos hh α))
    (mul_pos (mul_pos (sq_pos_of_pos (NNReal.coe_pos.mpr hKa_pos)) (by norm_num)) hnCard)
  refine ⟨c, hc_pos, fun u ↦ ?_⟩
  let q₀ : ℝ := vemFrontierInt K k u / (μHE[1] : Measure Vec2).real (frontier K.closedInterior)
  let p₀ : Module.polyFunSubmodule Vec2 k := ⟨fun _ ↦ q₀, polyFun_const_mem k q₀⟩
  let zVal : localVemSpace K k := u - polyToLocalVem K k p₀
  have hz_mem : zVal ∈ Z :=
    ((vemFrontierInt K k).map_sub u (polyToLocalVem K k p₀)).trans <|
      (congrArg (vemFrontierInt K k u - ·) (vemFrontierInt_polyToLocalVem_const K k q₀)).trans <|
        (congrArg (vemFrontierInt K k u - ·)
          (mul_div_cancel₀ _ (hausdorffMeasure_frontier_pos K).ne')).trans (sub_self _)
  let z : Z := ⟨zVal, hz_mem⟩
  have hnorm_z : ‖TauCeti.W1p.gradient u.1‖ ≤ ‖z‖ := by
    have hgrad_z : localVemGrad K k z.1 = localVemGrad K k u :=
      ((localVemGrad K k).map_sub u (polyToLocalVem K k p₀)).trans <|
        (congrArg (localVemGrad K k u - ·) (localVemGrad_polyToLocalVem_const K k q₀)).trans
          (sub_zero _)
    have hg : TauCeti.W1p.gradient u.1 = TauCeti.W1p.gradient z.1.1 :=
      ((localVemGrad_apply K k u).symm.trans hgrad_z.symm).trans (localVemGrad_apply K k z.1)
    exact (congrArg norm hg).le.trans (TauCeti.W1p.norm_gradient_le z.1.1)
  have hanti_z : ‖z‖ ≤ (K_a : ℝ) * ‖stdCoercivityPhi s K hk z‖ :=
    (dist_zero_right z).symm.trans_le ((hanti.le_mul_dist z 0).trans_eq
      (congrArg ((K_a : ℝ) * ·)
        ((congrArg (dist (stdCoercivityPhi s K hk z))
          (map_zero (stdCoercivityPhi s K hk))).trans (dist_zero_right _))))
  have hphi_sq : ‖stdCoercivityPhi s K hk z‖ ^ 2 ≤
      2 * (‖(stdCoercivityPhi s K hk z).1‖ ^ 2 + ‖(stdCoercivityPhi s K hk z).2‖ ^ 2) :=
    prod_norm_sq_le (stdCoercivityPhi s K hk z)
  have hproj_z : stdH1Proj K k z.1 = stdH1Proj K k u - p₀ :=
    ((stdH1Proj K k).map_sub u (polyToLocalVem K k p₀)).trans
      (congrArg (stdH1Proj K k u - ·) (stdH1Proj_polyToLocalVem K k p₀))
  have hpoly_z : polyToLocalVem K k (stdH1Proj K k z.1) =
      polyToLocalVem K k (stdH1Proj K k u) - polyToLocalVem K k p₀ :=
    (congrArg (polyToLocalVem K k) hproj_z).trans ((polyToLocalVem K k).map_sub _ p₀)
  have hfst_eq : (stdCoercivityPhi s K hk z).1 =
      localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u)) :=
    (stdCoercivityPhi_fst s K hk z).trans <|
      (congrArg (localVemGrad K k) hpoly_z).trans <|
        ((localVemGrad K k).map_sub _ _).trans <|
          (congrArg (_ - ·) (localVemGrad_polyToLocalVem_const K k q₀)).trans (sub_zero _)
  have hsnd_eq : (stdCoercivityPhi s K hk z).2 =
      stdDofMap s K hk (u - polyToLocalVem K k (stdH1Proj K k u)) :=
    (stdCoercivityPhi_snd s K hk z).trans <|
      congrArg (stdDofMap s K hk) <|
        (congrArg (zVal - ·) hpoly_z).trans (sub_sub_sub_cancel_right u _ _)
  have hsnd_le : ‖(stdCoercivityPhi s K hk z).2‖ ^ 2 ≤ nCard * stdStabilizer s K hk u u := by
    let r : localVemSpace K k := u - polyToLocalVem K k (stdH1Proj K k u)
    have hsum : ∑ i : StdDofIdx k, stdDofMap s K hk r i * stdDofMap s K hk r i =
        stdStabilizer s K hk u u :=
      (Finset.sum_congr rfl fun i _ ↦
        congrArg₂ (· * ·) (stdDofMap_apply s K hk r i) (stdDofMap_apply s K hk r i)).trans
        (stdStabilizer_def s K hk u u).symm
    exact ((congrArg (fun v ↦ ‖v‖ ^ 2) hsnd_eq).trans_le
      (pi_norm_sq_le_card_succ_mul_sum_sq (stdDofMap s K hk r))).trans_eq
      (congrArg ((nCard : ℝ) * ·) hsum)
  have hinner_eq : ‖(stdCoercivityPhi s K hk z).1‖ ^ 2 =
      ⟪TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k u)).1,
        TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k u)).1⟫ :=
    ((congrArg (fun v ↦ ‖v‖ ^ 2) hfst_eq).trans
      (congrArg (fun v ↦ ‖v‖ ^ 2) (localVemGrad_apply K k _))).trans
      (real_inner_self_eq_norm_sq _).symm
  have halg := coercivity_scalar_algebra (norm_nonneg (TauCeti.W1p.gradient u.1))
    (NNReal.coe_pos.mpr hKa_pos) (Real.rpow_nonneg hh.le α)
    (stdStabilizer_self_nonneg s K hk u) (by exact_mod_cast Nat.succ_pos _)
    hnorm_z hanti_z hphi_sq hsnd_le
  exact halg.trans_eq ((congrArg (· + h ^ α * stdStabilizer s K hk u u) hinner_eq).trans
    ((congrArg (_ + ·) (stdScaledStabilizer_def s K hk h α u u).symm).trans
      (stdStabilizedLocalForm_def s K hk h α u u).symm))

/-- Concrete $k = 2$ non-degenerate witness on `FiniteElement.refTriangle2D`:
every scaling `s : StdDofScaling` yields a non-degenerate $P_2$-exact stabilized form curing the
1-dimensional unstabilized kernel of $\Pi_h^1$. -/
theorem refTriangle2D_k2_stdComparison_witness (s : StdDofScaling) :
    Module.finrank ℝ (localVemSpace refTriangle2D 2) = 7 ∧
    Module.finrank ℝ (LinearMap.ker (stdH1Proj refTriangle2D 2)) = 1 ∧
    (∃ u : localVemSpace refTriangle2D 2,
      u ≠ 0 ∧ stdH1Proj refTriangle2D 2 u = 0 ∧
      0 < stdStabilizedLocalForm s refTriangle2D (by decide : 1 ≤ 2) 1 0 u u) := by
  refine ⟨by rw [finrank_localVemSpace refTriangle2D (by decide)],
    by rw [finrank_ker_stdH1Proj refTriangle2D (by decide)], ?_⟩
  obtain ⟨u, hu_ne, _, hu_proj⟩ :=
    exists_nonconst_localVemSpace_stdH1Proj_eq_zero refTriangle2D (by decide : 2 ≤ 2)
  refine ⟨u, hu_ne, hu_proj, lt_of_le_of_ne
    (stdStabilizedLocalForm_self_nonneg s refTriangle2D (by decide) zero_lt_one 0 u) ?_⟩
  intro h0
  obtain ⟨c, hc⟩ := (stdStabilizedLocalForm_self_eq_zero_iff s refTriangle2D (by decide)
    zero_lt_one 0 u).mp h0.symm
  have hpc : stdH1Proj refTriangle2D 2 u = ⟨fun _ ↦ c, polyFun_const_mem 2 c⟩ := by
    rw [hc, stdH1Proj_polyToLocalVem]
  rw [hu_proj] at hpc
  have hc0 : c = 0 := by
    simpa using (congrArg (fun q : Module.polyFunSubmodule Vec2 2 ↦ q.1 0) hpc).symm
  have hc_zero : (⟨fun _ ↦ c, polyFun_const_mem 2 c⟩ : Module.polyFunSubmodule Vec2 2) = 0 :=
    Subtype.ext (funext fun _ ↦ hc0)
  rw [hc_zero, map_zero] at hc
  exact hu_ne hc

end StandardDofsAndStabilizers

end Papers.arxiv_2309_09660

end
