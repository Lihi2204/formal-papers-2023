module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Zhang, "On the convergence of
   certain indefinite theta series", arXiv:2302.14761, https://arxiv.org/abs/2302.14761v1, DOI:
   https://doi.org/10.4064/aa230418-10-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14761.Defs

import PaperLib.LinearAlgebra.QuadraticForm.CompactComparison
import Papers.arxiv_2302_14761.Winding

/-!
# Boundary Constancy, Cone Comparison, and Zwegers Separation

Topological density of the regular locus, unit-sphere positivity bounds on closed positively
homogeneous cones, boundary constancy of the `(n, 2)` winding sum around nonzero non-positive
vectors under Funke–Kudla's strict negativity condition, and non-positive separation for Zwegers'
`(n, 1)` kernel for *On the convergence of certain indefinite theta series* by Xiaoyu Zhang
(`arXiv:2302.14761v1`, `main.tex`).

## Main declarations

- Positive-cone closure & regular-locus density: `smul_mem_closure_of_pos`, `dense_regSet`,
  `isOpen_negCone_inter_regSet`, `closure_negCone_inter_regSet_eq`,
  `subset_closure_negCone_inter_regSet`.
- Compact cone positivity comparison & negative-cone closure:
  `exists_pos_mul_norm_sq_le_of_forall_pos`, `exists_pos_mul_posDef_le_of_forall_pos`,
  `closure_negCone_eq_self_nonpos`.
- Strict-negativity `(n, 2)` boundary constancy: `not_bilin_eq_zero_and_next_eq_zero_of_nonpos`,
  `bilin_prev_mul_next_neg_of_eq_zero_of_nonpos`,
  `exists_open_nhds_windingSum_eq_of_mem_closure_negCone`.
- Zwegers `(n, 1)` scaling & non-positive separation: `zwegersKernel_smul_of_pos`,
  `zwegersThetaTerm_eq_zero_of_kernel_eq_zero`, `bilin_mul_bilin_pos_of_nonpos_of_sigNeg_eq_one`,
  `exists_open_nhds_zwegersKernel_eq_zero_of_nonpos`.

## Source correspondence

- `main.tex` §1: Zwegers `(n, 1)` series (lines 126–135:
  `zwegersKernel_smul_of_pos`, `zwegersThetaTerm_eq_zero_of_kernel_eq_zero`,
  `bilin_mul_bilin_pos_of_nonpos_of_sigNeg_eq_one`,
  `exists_open_nhds_zwegersKernel_eq_zero_of_nonpos`), Funke–Kudla strict-negativity regime (line
  224: `not_bilin_eq_zero_and_next_eq_zero_of_nonpos`,
  `bilin_prev_mul_next_neg_of_eq_zero_of_nonpos`,
  `exists_open_nhds_windingSum_eq_of_mem_closure_negCone`), regular-locus density (line 254:
  `dense_regSet`).
- `main.tex` §2: density of `\mathrm{Reg}(\mathcal{C}) \cap V_{<0}`
  in `V_{<0}` (line 401: `isOpen_negCone_inter_regSet`, `closure_negCone_inter_regSet_eq`,
  `subset_closure_negCone_inter_regSet`), proof of `\label{main theorem}`(1) boundary analysis and
  cone comparison (lines 496–560: `smul_mem_closure_of_pos`, `closure_negCone_eq_self_nonpos`,
  `exists_pos_mul_norm_sq_le_of_forall_pos`, `exists_pos_mul_posDef_le_of_forall_pos`,
  `exists_open_nhds_windingSum_eq_of_mem_closure_negCone`).

## Formalization Notes

- **Null-parallel boundary step in proof of `\label{main theorem}`(1) (lines 536–540)**: In case (3)
  when `(C_j, C_j) = 0` and `x_0 \in \overline{U} \cap \overline{U'} \cap \overline{V}_{<0}` is
  parallel to `C_j`, line 538 writes `\mathrm{sgn}(x, C_{j-1}) + \mathrm{sgn}(x, C_{j+1}) = 0 + 0 =
  0` for `x \in U \subset \mathrm{Reg}(\mathcal{C})` (conflating `x` with `x_0`, where both pairings
  vanish by `(I.2)` so `x \in U` can have equal-sign pairings). Under strict negativity
  `(C_j, C_j) < 0` (line 224 and lines 500–530), no `C_j` is null and `windingSum` is constant on an
  open neighborhood of every nonzero non-positive vector `x_0`; counterexamples when null vectors
  are permitted appear in `Papers/arxiv_2302_14761/NullCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2302_14761

open LinearMap (BilinForm)

/-! ### 1. Positive-cone closure invariance and regular-locus density -/

section PositiveConeClosure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If a subset `S` of a real normed space is invariant under multiplication by positive real
scalars, then its topological closure `closure S` is also invariant under multiplication by
positive real scalars. -/
theorem smul_mem_closure_of_pos {S : Set V}
    (hS : ∀ {c : ℝ}, 0 < c → ∀ {x : V}, x ∈ S → c • x ∈ S) {c : ℝ} (hc : 0 < c) {x : V}
    (hx : x ∈ closure S) : c • x ∈ closure S := by
  have himg : (fun y : V ↦ c • y) '' closure S ⊆ closure ((fun y : V ↦ c • y) '' S) :=
    image_closure_subset_closure_image (continuous_const_smul c)
  have hsub : (fun y : V ↦ c • y) '' S ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact hS hc hy
  exact closure_mono hsub (himg ⟨x, hx, rfl⟩)

end PositiveConeClosure

section RegularLocusDensity

private theorem dense_apply_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ℓ : V →ₗ[ℝ] ℝ} {u : V} (hℓu : ℓ u ≠ 0) : Dense {x : V | ℓ x ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hx : ℓ x ≠ 0
  · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  · push Not at hx
    let t : ℝ := r / (2 * (‖u‖ + 1))
    have hden : 0 < 2 * (‖u‖ + 1) := by positivity
    have ht : 0 < t := div_pos hr hden
    refine ⟨x + t • u, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le]
      calc t * ‖u‖ = r * ‖u‖ / (2 * (‖u‖ + 1)) := div_mul_eq_mul_div r _ _
        _ < r := (div_lt_iff₀ hden).mpr (by nlinarith [norm_nonneg u])
    · simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul, hx, zero_add]
      exact mul_ne_zero ht.ne' hℓu

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real normed space, for a non-degenerate bilinear form `B` and a cyclic
tuple `C : ZMod N → V` of nonzero vectors, the regular locus `regSet B C` is dense in `V`. -/
theorem dense_regSet {B : BilinForm ℝ V} (hB : B.Nondegenerate) {N : ℕ} [NeZero N]
    {C : ZMod N → V} (hC : ∀ j : ZMod N, C j ≠ 0) : Dense (regSet B C) := by
  classical
  have h_each (j : ZMod N) :
      IsOpen {x : V | B x (C j) ≠ 0} ∧ Dense {x : V | B x (C j) ≠ 0} := by
    have hex : ∃ u : V, B u (C j) ≠ 0 := by
      by_contra! hall
      exact hC j (hB.2 (C j) hall)
    obtain ⟨u, hu⟩ := hex
    exact ⟨isOpen_compl_singleton.preimage (B.flip (C j)).continuous_of_finiteDimensional,
      dense_apply_ne_zero (ℓ := B.flip (C j)) hu⟩
  have h_fin (s : Finset (ZMod N)) :
      IsOpen (⋂ j ∈ s, {x : V | B x (C j) ≠ 0}) ∧ Dense (⋂ j ∈ s, {x : V | B x (C j) ≠ 0}) := by
    induction s using Finset.induction_on with
    | empty => simp [isOpen_univ, dense_univ]
    | insert j s _ ih =>
      have hins : (⋂ k ∈ insert j s, {x : V | B x (C k) ≠ 0}) =
          {x : V | B x (C j) ≠ 0} ∩ ⋂ k ∈ s, {x : V | B x (C k) ≠ 0} := by
        ext x; simp
      rw [hins]
      exact ⟨(h_each j).1.inter ih.1, (h_each j).2.inter_of_isOpen_left ih.2 (h_each j).1⟩
  have hset : regSet B C = ⋂ j ∈ (Finset.univ : Finset (ZMod N)), {x : V | B x (C j) ≠ 0} := by
    ext x
    simp [regSet_def]
  rw [hset]
  exact (h_fin Finset.univ).2

/-- On a finite-dimensional real normed space, `negCone B ∩ regSet B C` is open. -/
theorem isOpen_negCone_inter_regSet (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) :
    IsOpen (negCone B ∩ regSet B C) :=
  (isOpen_negCone B).inter (isOpen_regSet B C)

/-- On a finite-dimensional real normed space, for a non-degenerate bilinear form `B` and nonzero
vectors `C : ZMod N → V`, `negCone B` is contained in `closure (negCone B ∩ regSet B C)`. -/
theorem subset_closure_negCone_inter_regSet {B : BilinForm ℝ V} (hB : B.Nondegenerate) {N : ℕ}
    [NeZero N] {C : ZMod N → V} (hC : ∀ j : ZMod N, C j ≠ 0) :
    negCone B ⊆ closure (negCone B ∩ regSet B C) :=
  (dense_regSet hB hC).open_subset_closure_inter (isOpen_negCone B)

/-- On a finite-dimensional real normed space, for a non-degenerate bilinear form `B` and nonzero
vectors `C : ZMod N → V`, `closure (negCone B ∩ regSet B C) = closure (negCone B)`. -/
theorem closure_negCone_inter_regSet_eq {B : BilinForm ℝ V} (hB : B.Nondegenerate) {N : ℕ}
    [NeZero N] {C : ZMod N → V} (hC : ∀ j : ZMod N, C j ≠ 0) :
    closure (negCone B ∩ regSet B C) = closure (negCone B) :=
  Set.Subset.antisymm (closure_mono Set.inter_subset_left)
    (closure_minimal (subset_closure_negCone_inter_regSet hB hC) isClosed_closure)

end RegularLocusDensity

/-! ### 2. Compact cone positivity comparison and closure of `negCone` -/

section ConeComparison

private theorem eq_zero_of_mem_of_inter_sphere_empty {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set V} (hK_homog : ∀ {c : ℝ}, 0 < c → ∀ {x : V}, x ∈ K → c • x ∈ K)
    (hempty : K ∩ Metric.sphere (0 : V) 1 = ∅) {x : V} (hx : x ∈ K) : x = 0 := by
  by_contra hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hmem : ‖x‖⁻¹ • x ∈ K ∩ Metric.sphere (0 : V) 1 :=
    ⟨hK_homog (inv_pos.mpr hnx) hx, by simp [norm_smul, inv_mul_cancel₀ hnx.ne']⟩
  rw [hempty] at hmem
  exact hmem

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real normed space, if `K` is closed, invariant under positive real
scaling, and `B x x > 0` for every nonzero `x ∈ K`, then there exists `r > 0` such that
`r * ‖x‖ ^ 2 ≤ B x x` for all `x ∈ K`. -/
theorem exists_pos_mul_norm_sq_le_of_forall_pos {B : BilinForm ℝ V} {K : Set V}
    (hK_closed : IsClosed K) (hK_homog : ∀ {c : ℝ}, 0 < c → ∀ {x : V}, x ∈ K → c • x ∈ K)
    (hK_pos : ∀ x ∈ K, x ≠ 0 → 0 < B x x) : ∃ r > 0, ∀ x ∈ K, r * ‖x‖ ^ 2 ≤ B x x := by
  let S : Set V := K ∩ Metric.sphere (0 : V) 1
  rcases S.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [eq_zero_of_mem_of_inter_sphere_empty hK_homog hempty hx]
    simp
  · have hS_comp : IsCompact S := (isCompact_sphere (0 : V) 1).inter_left hK_closed
    obtain ⟨u₀, hu₀, hmin⟩ :=
      hS_comp.exists_isMinOn hne (QuadraticForm.continuous B.toQuadraticMap).continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      rintro rfl
      simpa using hu₀.2
    have hr : 0 < B u₀ u₀ := hK_pos u₀ hu₀.1 hu₀_ne
    refine ⟨B u₀ u₀, hr, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : V := ‖x‖⁻¹ • x
      have hu_mem : u ∈ S :=
        ⟨hK_homog (inv_pos.mpr hnx) hx, by simp [u, norm_smul, inv_mul_cancel₀ hnx.ne']⟩
      have hle : B u₀ u₀ ≤ B u u := hmin hu_mem
      have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
      have hBxx : B x x = ‖x‖ ^ 2 * B u u := by
        conv_lhs => rw [hx_eq]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hBxx, mul_comm]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg ‖x‖)

/-- On a finite-dimensional real normed space, if `K` is closed, invariant under positive real
scaling, `B x x > 0` for every nonzero `x ∈ K`, and `Q₀` is a positive-definite quadratic form,
then there exists `r > 0` such that `r * Q₀ x ≤ B x x` for all `x ∈ K`. -/
theorem exists_pos_mul_posDef_le_of_forall_pos {B : BilinForm ℝ V} {K : Set V}
    (hK_closed : IsClosed K) (hK_homog : ∀ {c : ℝ}, 0 < c → ∀ {x : V}, x ∈ K → c • x ∈ K)
    (hK_pos : ∀ x ∈ K, x ≠ 0 → 0 < B x x) {Q₀ : QuadraticForm ℝ V} (hQ₀ : Q₀.PosDef) :
    ∃ r > 0, ∀ x ∈ K, r * Q₀ x ≤ B x x := by
  obtain ⟨r₁, hr₁, hnorm⟩ := exists_pos_mul_norm_sq_le_of_forall_pos hK_closed hK_homog hK_pos
  let S : Set V := K ∩ Metric.sphere (0 : V) 1
  rcases S.eq_empty_or_nonempty with hempty | hne
  · refine ⟨r₁, hr₁, fun x hx ↦ ?_⟩
    rw [eq_zero_of_mem_of_inter_sphere_empty hK_homog hempty hx]
    simp
  · have hS_comp : IsCompact S := (isCompact_sphere (0 : V) 1).inter_left hK_closed
    obtain ⟨u₁, hu₁, hmax⟩ := hS_comp.exists_isMaxOn hne Q₀.continuous.continuousOn
    have hu₁_ne : u₁ ≠ 0 := by
      rintro rfl
      simpa using hu₁.2
    have hM : 0 < Q₀ u₁ := hQ₀ u₁ hu₁_ne
    refine ⟨r₁ / Q₀ u₁, div_pos hr₁ hM, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : V := ‖x‖⁻¹ • x
      have hu_mem : u ∈ S :=
        ⟨hK_homog (inv_pos.mpr hnx) hx, by simp [u, norm_smul, inv_mul_cancel₀ hnx.ne']⟩
      have hQu : Q₀ u ≤ Q₀ u₁ := hmax hu_mem
      have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
      have hQx : Q₀ x = ‖x‖ ^ 2 * Q₀ u := by
        conv_lhs => rw [hx_eq]
        rw [QuadraticMap.map_smul, smul_eq_mul, sq]
      have hratio : (r₁ / Q₀ u₁) * Q₀ u ≤ r₁ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM]
        exact mul_le_mul_of_nonneg_left hQu hr₁.le
      calc (r₁ / Q₀ u₁) * Q₀ x
          = ‖x‖ ^ 2 * ((r₁ / Q₀ u₁) * Q₀ u) := by rw [hQx]; ring
        _ ≤ ‖x‖ ^ 2 * r₁ := mul_le_mul_of_nonneg_left hratio (sq_nonneg ‖x‖)
        _ = r₁ * ‖x‖ ^ 2 := mul_comm _ _
        _ ≤ B x x := hnorm x hx

/-- On a finite-dimensional real normed space, if `0 < sigNeg B.toQuadraticMap`, then the
closure of the negative cone `negCone B` equals `{x : V | B x x ≤ 0}`. -/
theorem closure_negCone_eq_self_nonpos {B : BilinForm ℝ V}
    (hsig : 0 < sigNeg B.toQuadraticMap) :
    closure (negCone B) = {x : V | B x x ≤ 0} := by
  refine Set.Subset.antisymm ?_ ?_
  · exact closure_minimal (fun x hx ↦ (mem_negCone_iff.mp hx).le)
      (isClosed_Iic.preimage (QuadraticForm.continuous B.toQuadraticMap))
  · have hnot_nn : ¬ ∀ v : V, 0 ≤ B.toQuadraticMap v := by
      rw [QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
      exact hsig.ne'
    push Not at hnot_nn
    obtain ⟨w, hw⟩ := hnot_nn
    change B w w < 0 at hw
    intro x hx
    change B x x ≤ 0 at hx
    rcases hx.lt_or_eq with hlt | hx0
    · exact subset_closure (mem_negCone_iff.mpr hlt)
    · let u : V := if B x w + B w x ≤ 0 then w else -w
      have hu_neg (s : ℝ) (hs : 0 < s) : x + s • u ∈ negCone B := by
        rw [mem_negCone_iff]
        dsimp only [u]
        split_ifs with hp
        · have hexp : B (x + s • w) (x + s • w) =
              B x x + s * (B x w + B w x) + s ^ 2 * B w w := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            ring
          rw [hexp, hx0, zero_add]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hp, sq_pos_of_pos hs]
        · push Not at hp
          have hexp : B (x + s • -w) (x + s • -w) =
              B x x - s * (B x w + B w x) + s ^ 2 * B w w := by
            simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.neg_apply, smul_eq_mul]
            ring
          rw [hexp, hx0, zero_sub]
          nlinarith [mul_pos hs hp, sq_pos_of_pos hs]
      rw [Metric.mem_closure_iff]
      intro ε hε
      let s : ℝ := ε / (2 * (‖u‖ + 1))
      have hden : 0 < 2 * (‖u‖ + 1) := by positivity
      have hs : 0 < s := div_pos hε hden
      refine ⟨x + s • u, hu_neg s hs, ?_⟩
      rw [dist_comm, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.le]
      calc s * ‖u‖ = ε * ‖u‖ / (2 * (‖u‖ + 1)) := div_mul_eq_mul_div ε _ _
        _ < ε := (div_lt_iff₀ hden).mpr (by nlinarith [norm_nonneg u])

end ConeComparison

/-! ### 3. Strict-negativity boundary constancy in signature `(n, 2)` -/

section StrictNegBoundaryAlgebraic

private theorem orthoProj_apply_and_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} (hBs : B.IsSymm) {u x : V} (hu : B u u ≠ 0) :
    B u (x - (B u x / B u u) • u) = 0 ∧
      B u u * B (x - (B u x / B u u) • u) (x - (B u x / B u u) • u) =
        B u u * B x x - B u x ^ 2 := by
  refine ⟨by simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu], ?_⟩
  have hyy : B (x - (B u x / B u u) • u) (x - (B u x / B u u) • u) =
      B x x - 2 * (B u x / B u u) * B u x + (B u x / B u u) ^ 2 * B u u := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x u]
    ring
  rw [hyy]
  field_simp [hu]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem not_three_ortho_neg {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hsig : sigNeg B.toQuadraticMap = 2) {u₁ u₂ u₃ : V} (hu₁ : B u₁ u₁ < 0)
    (hu₂ : B u₂ u₂ < 0) (hu₃ : B u₃ u₃ < 0) (h12 : B u₁ u₂ = 0) (h13 : B u₁ u₃ = 0)
    (h23 : B u₂ u₃ = 0) : False := by
  let f : Fin 3 → V := ![u₁, u₂, u₃]
  have hortho : B.iIsOrtho f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h12
    · exact h13
    · exact (hBs.eq u₂ u₁).trans h12
    · exact (hij rfl).elim
    · exact h23
    · exact (hBs.eq u₃ u₁).trans h13
    · exact (hBs.eq u₃ u₂).trans h23
    · exact (hij rfl).elim
  have hneg (i : Fin 3) : B (f i) (f i) < 0 := by
    fin_cases i
    exacts [hu₁, hu₂, hu₃]
  have hcard := B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hortho hneg
  rw [Fintype.card_fin, hsig] at hcard
  omega

private theorem not_ortho_neg_pair_of_nonpos {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsig : sigNeg B.toQuadraticMap = 2) {u₁ u₂ x₀ : V}
    (hu₁ : B u₁ u₁ < 0) (hu₂ : B u₂ u₂ < 0) (hu₁₂ : B u₁ u₂ = 0) (hx₀ : x₀ ≠ 0)
    (hx₀_le : B x₀ x₀ ≤ 0) (hx₀₁ : B x₀ u₁ = 0) (hx₀₂ : B x₀ u₂ = 0) : False := by
  have hu₁x₀ : B u₁ x₀ = 0 := (hBs.eq u₁ x₀).trans hx₀₁
  have hu₂x₀ : B u₂ x₀ = 0 := (hBs.eq u₂ x₀).trans hx₀₂
  rcases hx₀_le.lt_or_eq with hx₀_lt | hx₀_zero
  · exact not_three_ortho_neg hBs hsig hu₁ hu₂ hx₀_lt hu₁₂ hu₁x₀ hu₂x₀
  · have hex : ∃ y₀ : V, B x₀ y₀ ≠ 0 := by
      by_contra! hall
      exact hx₀ (hB.1 x₀ hall)
    obtain ⟨y₀, hy₀⟩ := hex
    let y₁ : V := (B x₀ y₀)⁻¹ • y₀
    have hx₀y₁ : B x₀ y₁ = 1 := by
      simp [y₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
    have hu₁_ne : B u₁ u₁ ≠ 0 := hu₁.ne
    have hu₂_ne : B u₂ u₂ ≠ 0 := hu₂.ne
    let z : V := y₁ - (B u₁ y₁ / B u₁ u₁) • u₁ - (B u₂ y₁ / B u₂ u₂) • u₂
    have hu₁z : B u₁ z = 0 := by
      simp [z, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₁_ne, hu₁₂]
    have hu₂z : B u₂ z = 0 := by
      have hu₂₁ : B u₂ u₁ = 0 := (hBs.eq u₂ u₁).trans hu₁₂
      simp [z, map_sub, map_smul, smul_eq_mul, hu₂₁, div_mul_cancel₀ _ hu₂_ne]
    have hx₀z : B x₀ z = 1 := by
      simp [z, map_sub, map_smul, smul_eq_mul, hx₀y₁, hx₀₁, hx₀₂]
    let w : V := z - ((B z z + 1) / 2) • x₀
    have hu₁w : B u₁ w = 0 := by simp [w, map_sub, map_smul, smul_eq_mul, hu₁z, hu₁x₀]
    have hu₂w : B u₂ w = 0 := by simp [w, map_sub, map_smul, smul_eq_mul, hu₂z, hu₂x₀]
    have hww : B w w < 0 := by
      have hval : B w w = -1 := by
        simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hBs.eq z x₀, hx₀z, hx₀_zero]
        ring
      linarith
    exact not_three_ortho_neg hBs hsig hu₁ hu₂ hww hu₁₂ hu₁w hu₂w

/-- For a symmetric non-degenerate real bilinear form `B` with `sigNeg B.toQuadraticMap = 2`
and a cyclic tuple `C : ZMod N → V` of strictly negative vectors satisfying `IncidenceTwo B C`, no
nonzero non-positive vector `x₀` is simultaneously orthogonal to `C j` and `C (j + 1)`. -/
theorem not_bilin_eq_zero_and_next_eq_zero_of_nonpos {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hBs : B.IsSymm) (hB : B.Nondegenerate) (hsig : sigNeg B.toQuadraticMap = 2)
    (hC_neg : ∀ j : ZMod N, B (C j) (C j) < 0) (hI2 : IncidenceTwo B C) {x₀ : V} (hx₀ : x₀ ≠ 0)
    (hx₀_le : B x₀ x₀ ≤ 0) (j : ZMod N) : ¬ (B x₀ (C j) = 0 ∧ B x₀ (C (j + 1)) = 0) := by
  rintro ⟨hj, hj1⟩
  have hCj : B (C j) (C j) < 0 := hC_neg j
  obtain ⟨huy₂, hgram⟩ := orthoProj_apply_and_self hBs (x := C (j + 1)) hCj.ne
  let y₂ : V := C (j + 1) - (B (C j) (C (j + 1)) / B (C j) (C j)) • C j
  change B (C j) y₂ = 0 at huy₂
  change B (C j) (C j) * B y₂ y₂ = _ at hgram
  have hpos := sub_sq_pos_of_neg_of_neg hI2 hCj (hC_neg (j + 1))
  have hy₂_neg : B y₂ y₂ < 0 := by nlinarith [hgram]
  have hx₀y₂ : B x₀ y₂ = 0 := by simp [y₂, map_sub, map_smul, smul_eq_mul, hj, hj1]
  exact not_ortho_neg_pair_of_nonpos hBs hB hsig hCj hy₂_neg huy₂ hx₀ hx₀_le hj hx₀y₂

/-- For a symmetric non-degenerate real bilinear form `B` with `sigNeg B.toQuadraticMap = 2`
and a cyclic tuple `C : ZMod N → V` of strictly negative vectors satisfying `IncidenceTwo B C` and
`IncidenceThree B C`, if a nonzero non-positive vector `x₀` satisfies `B x₀ (C j) = 0`, then
`B x₀ (C (j - 1)) * B x₀ (C (j + 1)) < 0`. -/
theorem bilin_prev_mul_next_neg_of_eq_zero_of_nonpos {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hBs : B.IsSymm) (hB : B.Nondegenerate) (hsig : sigNeg B.toQuadraticMap = 2)
    (hC_neg : ∀ j : ZMod N, B (C j) (C j) < 0) (hI2 : IncidenceTwo B C)
    (hI3 : IncidenceThree B C) {x₀ : V} (hx₀ : x₀ ≠ 0) (hx₀_le : B x₀ x₀ ≤ 0) {j : ZMod N}
    (hj : B x₀ (C j) = 0) : B x₀ (C (j - 1)) * B x₀ (C (j + 1)) < 0 := by
  have hu : B (C j) (C j) < 0 := hC_neg j
  have hu_ne : B (C j) (C j) ≠ 0 := hu.ne
  let y₁ : V := C (j - 1) - (B (C j) (C (j - 1)) / B (C j) (C j)) • C j
  let y₂ : V := C (j + 1) - (B (C j) (C (j + 1)) / B (C j) (C j)) • C j
  obtain ⟨huy₁, hgram₁⟩ := orthoProj_apply_and_self hBs (x := C (j - 1)) hu_ne
  obtain ⟨huy₂, hgram₂⟩ := orthoProj_apply_and_self hBs (x := C (j + 1)) hu_ne
  change B (C j) y₁ = 0 at huy₁
  change B (C j) (C j) * B y₁ y₁ = _ at hgram₁
  change B (C j) y₂ = 0 at huy₂
  change B (C j) (C j) * B y₂ y₂ = _ at hgram₂
  have hy₁_neg : B y₁ y₁ < 0 := by
    have hp := sub_sq_prev_pos_of_neg_of_neg hBs hI2 hu (hC_neg (j - 1))
    nlinarith [hgram₁]
  have hy₂_neg : B y₂ y₂ < 0 := by
    have hp := sub_sq_pos_of_neg_of_neg hI2 hu (hC_neg (j + 1))
    nlinarith [hgram₂]
  have hy₁y₂_pos : 0 < B y₁ y₂ := by
    have hy₁u : B y₁ (C j) = 0 := (hBs.eq y₁ (C j)).trans huy₁
    have hexp : B y₁ y₂ = B (C (j - 1)) (C (j + 1)) -
        (B (C j) (C (j - 1)) / B (C j) (C j)) * B (C j) (C (j + 1)) := by
      calc B y₁ y₂
          = B y₁ (C (j + 1)) - (B (C j) (C (j + 1)) / B (C j) (C j)) * B y₁ (C j) := by
            simp only [y₂, map_sub, map_smul, smul_eq_mul]
        _ = B y₁ (C (j + 1)) := by rw [hy₁u, mul_zero, sub_zero]
        _ = B (C (j - 1)) (C (j + 1)) -
            (B (C j) (C (j - 1)) / B (C j) (C j)) * B (C j) (C (j + 1)) := by
            simp only [y₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul]
    have hprod : B (C j) (C j) * B y₁ y₂ =
        B (C j) (C j) * B (C (j - 1)) (C (j + 1)) -
          B (C j) (C (j - 1)) * B (C j) (C (j + 1)) := by
      rw [hexp]
      field_simp [hu_ne]
    have hi3 := incidenceThree_of_neg hI3 hu
    nlinarith
  have hx₀y₁_eq : B x₀ y₁ = B x₀ (C (j - 1)) := by
    simp [y₁, map_sub, map_smul, smul_eq_mul, hj]
  have hx₀y₂_eq : B x₀ y₂ = B x₀ (C (j + 1)) := by
    simp [y₂, map_sub, map_smul, smul_eq_mul, hj]
  have hx₀_prev_ne : B x₀ (C (j - 1)) ≠ 0 := fun h0 ↦
    not_bilin_eq_zero_and_next_eq_zero_of_nonpos hBs hB hsig hC_neg hI2 hx₀ hx₀_le (j - 1)
      ⟨h0, by rwa [sub_add_cancel]⟩
  have hx₀_next_ne : B x₀ (C (j + 1)) ≠ 0 := fun h0 ↦
    not_bilin_eq_zero_and_next_eq_zero_of_nonpos hBs hB hsig hC_neg hI2 hx₀ hx₀_le j ⟨hj, h0⟩
  by_contra! hge
  have hmul_pos : 0 < B x₀ y₁ * B x₀ y₂ := by
    rw [hx₀y₁_eq, hx₀y₂_eq]
    exact lt_of_le_of_ne hge (mul_ne_zero hx₀_prev_ne hx₀_next_ne).symm
  let w : V := B x₀ y₂ • y₁ - B x₀ y₁ • y₂
  have huw : B (C j) w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, huy₁, huy₂, mul_zero, sub_self]
  have hx₀w : B x₀ w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul]
    ring
  have hww_neg : B w w < 0 := by
    have hexp : B w w = (B x₀ y₂) ^ 2 * B y₁ y₁ -
        2 * (B x₀ y₁ * B x₀ y₂) * B y₁ y₂ + (B x₀ y₁) ^ 2 * B y₂ y₂ := by
      simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hBs.eq y₂ y₁]
      ring
    have hy₂_ne : B x₀ y₂ ≠ 0 := right_ne_zero_of_mul hmul_pos.ne'
    have hy₁_ne : B x₀ y₁ ≠ 0 := left_ne_zero_of_mul hmul_pos.ne'
    rw [hexp]
    nlinarith [sq_pos_of_ne_zero hy₂_ne, sq_pos_of_ne_zero hy₁_ne]
  exact not_ortho_neg_pair_of_nonpos hBs hB hsig hu hww_neg huw hx₀ hx₀_le hj hx₀w

private theorem windingSum_eq_of_sign_eq_of_nonpos {B : BilinForm ℝ V} {N : ℕ} [NeZero N]
    {C : ZMod N → V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsig : sigNeg B.toQuadraticMap = 2) (hC_neg : ∀ j : ZMod N, B (C j) (C j) < 0)
    (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C) {x₀ y : V} (hx₀ : x₀ ≠ 0)
    (hx₀_le : B x₀ x₀ ≤ 0)
    (hsign : ∀ j : ZMod N, B x₀ (C j) ≠ 0 → Real.sign (B y (C j)) = Real.sign (B x₀ (C j))) :
    windingSum B C y = windingSum B C x₀ := by
  let f : ZMod N → ℝ := fun j ↦ Real.sign (B y (C j))
  let f₀ : ZMod N → ℝ := fun j ↦ Real.sign (B x₀ (C j))
  let δ : ZMod N → ℝ := fun j ↦ f j - f₀ j
  have hδ (j : ZMod N) (hj : B x₀ (C j) ≠ 0) : δ j = 0 := sub_eq_zero.mpr (hsign j hj)
  have hδ_mul (j : ZMod N) : δ j * δ (j + 1) = 0 := by
    by_cases hj : B x₀ (C j) = 0
    · have hj1 : B x₀ (C (j + 1)) ≠ 0 := fun h0 ↦
        not_bilin_eq_zero_and_next_eq_zero_of_nonpos hBs hB hsig hC_neg hI2 hx₀ hx₀_le j
          ⟨hj, h0⟩
      rw [hδ (j + 1) hj1, mul_zero]
    · rw [hδ j hj, zero_mul]
  have hδ_cross (j : ZMod N) : δ j * (f₀ (j - 1) + f₀ (j + 1)) = 0 := by
    by_cases hj : B x₀ (C j) = 0
    · have hlt := bilin_prev_mul_next_neg_of_eq_zero_of_nonpos hBs hB hsig hC_neg hI2 hI3 hx₀
        hx₀_le hj
      rw [sign_add_sign_of_mul_neg hlt, mul_zero]
    · rw [hδ j hj, zero_mul]
  have hshift : (∑ j : ZMod N, f₀ j * δ (j + 1)) = ∑ j : ZMod N, f₀ (j - 1) * δ j := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun k ↦ f₀ (k - 1) * δ k
    change (∑ j : ZMod N, f₀ ((j + 1) - 1) * δ (j + 1)) = _ at h
    simpa only [add_sub_cancel_right] using h
  have hexp : (∑ j : ZMod N, f j * f (j + 1)) =
      (∑ j : ZMod N, f₀ j * f₀ (j + 1)) +
        ((∑ j : ZMod N, δ j * f₀ (j + 1)) + ∑ j : ZMod N, f₀ j * δ (j + 1)) +
        ∑ j : ZMod N, δ j * δ (j + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [δ]; ring
  have hcross_sum : (∑ j : ZMod N, δ j * f₀ (j + 1)) + (∑ j : ZMod N, f₀ (j - 1) * δ j) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc δ j * f₀ (j + 1) + f₀ (j - 1) * δ j
        = δ j * (f₀ (j - 1) + f₀ (j + 1)) := by ring
      _ = 0 := hδ_cross j
  rw [windingSum_def, windingSum_def]
  change (∑ j : ZMod N, f j * f (j + 1)) = ∑ j : ZMod N, f₀ j * f₀ (j + 1)
  rw [hexp, hshift, hcross_sum, Finset.sum_eq_zero fun j _ ↦ hδ_mul j, add_zero, add_zero]

end StrictNegBoundaryAlgebraic

section StrictNegBoundaryTopological

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real normed space, for a symmetric non-degenerate bilinear form `B`
with `sigNeg B.toQuadraticMap = 2` and strictly negative vectors `C : ZMod N → V` satisfying
`IncidenceTwo B C` and `IncidenceThree B C`, every nonzero non-positive vector `x₀` admits an open
neighborhood `W` containing a negative vector `v ∈ negCone B ∩ W` on which `windingSum B C` is
identically equal to `windingSum B C v`. -/
theorem exists_open_nhds_windingSum_eq_of_mem_closure_negCone {B : BilinForm ℝ V} {N : ℕ}
    [NeZero N] {C : ZMod N → V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsig : sigNeg B.toQuadraticMap = 2) (hC_neg : ∀ j : ZMod N, B (C j) (C j) < 0)
    (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C) {x₀ : V} (hx₀ : x₀ ≠ 0)
    (hx₀_le : B x₀ x₀ ≤ 0) :
    ∃ W : Set V, IsOpen W ∧ x₀ ∈ W ∧
      ∃ v ∈ negCone B ∩ W, ∀ y ∈ W, windingSum B C y = windingSum B C v := by
  let U : ZMod N → Set V := fun j ↦
    if 0 < B x₀ (C j) then {y : V | 0 < B y (C j)}
    else if B x₀ (C j) < 0 then {y : V | B y (C j) < 0}
    else Set.univ
  have hU_open (j : ZMod N) : IsOpen (U j) := by
    have hcont : Continuous fun y : V ↦ (B.flip (C j)) y :=
      (B.flip (C j)).continuous_of_finiteDimensional
    dsimp only [U]
    split_ifs
    exacts [isOpen_Ioi.preimage hcont, isOpen_Iio.preimage hcont, isOpen_univ]
  have hx₀U (j : ZMod N) : x₀ ∈ U j := by
    dsimp only [U]
    split_ifs with hp hn
    exacts [hp, hn, trivial]
  let W : Set V := ⋂ j : ZMod N, U j
  have hW_open : IsOpen W := isOpen_iInter_of_finite hU_open
  have hx₀W : x₀ ∈ W := Set.mem_iInter.mpr hx₀U
  have hW_eq (y : V) (hy : y ∈ W) : windingSum B C y = windingSum B C x₀ := by
    refine windingSum_eq_of_sign_eq_of_nonpos hBs hB hsig hC_neg hI2 hI3 hx₀ hx₀_le fun j hj ↦ ?_
    have hyj : y ∈ U j := Set.mem_iInter.mp hy j
    dsimp only [U] at hyj
    split_ifs at hyj with hp hn
    · rw [Real.sign_of_pos hyj, Real.sign_of_pos hp]
    · rw [Real.sign_of_neg hyj, Real.sign_of_neg hn]
    · exact (hj (le_antisymm (not_lt.mp hp) (not_lt.mp hn))).elim
  have hsig_pos : 0 < sigNeg B.toQuadraticMap := by omega
  have hx₀_cl : x₀ ∈ closure (negCone B) := by
    rw [closure_negCone_eq_self_nonpos hsig_pos]
    exact hx₀_le
  obtain ⟨v, hvW, hv_neg⟩ := mem_closure_iff.mp hx₀_cl W hW_open hx₀W
  exact ⟨W, hW_open, hx₀W, v, ⟨hv_neg, hvW⟩, fun y hy ↦ (hW_eq y hy).trans (hW_eq v hvW).symm⟩

end StrictNegBoundaryTopological

/-! ### 4. Zwegers `(n, 1)` scaling and non-positive separation -/

section ZwegersScaling

private theorem real_sign_mul_pos {t : ℝ} (ht : 0 < t) (r : ℝ) :
    Real.sign (t * r) = Real.sign r := by
  obtain hr | rfl | hr := lt_trichotomy r 0
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ht hr), Real.sign_of_neg hr]
  · simp
  · rw [Real.sign_of_pos (mul_pos ht hr), Real.sign_of_pos hr]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Zwegers' `(n, 1)` kernel `zwegersKernel B c₁ c₂` is homogeneous of degree `0` under positive
real scalar multiplication. -/
theorem zwegersKernel_smul_of_pos (B : BilinForm ℝ V) (c₁ c₂ x : V) {t : ℝ} (ht : 0 < t) :
    zwegersKernel B c₁ c₂ (t • x) = zwegersKernel B c₁ c₂ x := by
  simp only [zwegersKernel_def, map_smul, LinearMap.smul_apply, smul_eq_mul, real_sign_mul_pos ht]

/-- If Zwegers' `(n, 1)` kernel `zwegersKernel B c₁ c₂ x` vanishes, then the single summand
`zwegersThetaTerm B c₁ c₂ x τ` vanishes for every `τ` in the upper half-plane. -/
@[simp]
theorem zwegersThetaTerm_eq_zero_of_kernel_eq_zero {B : BilinForm ℝ V} {c₁ c₂ x : V}
    (h : zwegersKernel B c₁ c₂ x = 0) (τ : UpperHalfPlane) :
    zwegersThetaTerm B c₁ c₂ x τ = 0 := by
  simp [zwegersThetaTerm_def, h]

end ZwegersScaling

section ZwegersSeparationAlgebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem nonneg_of_ortho_neg_of_sigNeg_eq_one {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hsigNeg : sigNeg B.toQuadraticMap = 1) {u w : V} (hu : B u u < 0) (hwu : B w u = 0) :
    0 ≤ B w w := by
  by_contra! hww
  let f : Fin 2 → V := ![u, w]
  have hortho : B.iIsOrtho f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact (hBs.eq u w).trans hwu
    · exact hwu
    · exact (hij rfl).elim
  have hneg (i : Fin 2) : B (f i) (f i) < 0 := by
    fin_cases i
    exacts [hu, hww]
  have hcard := B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hortho hneg
  rw [Fintype.card_fin, hsigNeg] at hcard
  omega

private theorem ne_zero_bilin_of_nonpos_of_sigNeg_eq_one {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 1) {u x₀ : V}
    (hu : B u u < 0) (hx₀ : x₀ ≠ 0) (hx₀_le : B x₀ x₀ ≤ 0) : B x₀ u ≠ 0 := by
  intro hx₀u
  rcases hx₀_le.lt_or_eq with hx₀_lt | hx₀_zero
  · exact (nonneg_of_ortho_neg_of_sigNeg_eq_one hBs hsigNeg hu hx₀u).not_gt hx₀_lt
  · have hex : ∃ y₀ : V, B x₀ y₀ ≠ 0 := by
      by_contra! hall
      exact hx₀ (hB.1 x₀ hall)
    obtain ⟨y₀, hy₀⟩ := hex
    let y₁ : V := (B x₀ y₀)⁻¹ • y₀
    have hx₀y₁ : B x₀ y₁ = 1 := by simp [y₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
    have hu_ne : B u u ≠ 0 := hu.ne
    let z : V := y₁ - (B u y₁ / B u u) • u
    have hzu : B z u = 0 := by
      simp [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hBs.eq y₁ u, div_mul_cancel₀ _ hu_ne]
    have hx₀z : B x₀ z = 1 := by simp [z, map_sub, map_smul, smul_eq_mul, hx₀y₁, hx₀u]
    let w : V := z - ((B z z + 1) / 2) • x₀
    have hwu : B w u = 0 := by
      simp [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hzu,
        hx₀u]
    have hww : B w w < 0 := by
      have hval : B w w = -1 := by
        simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hBs.eq z x₀, hx₀z, hx₀_zero]
        ring
      linarith
    exact (nonneg_of_ortho_neg_of_sigNeg_eq_one hBs hsigNeg hu hwu).not_gt hww

private theorem sq_bilin_le_of_ortho_neg_of_sigNeg_eq_one {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hsigNeg : sigNeg B.toQuadraticMap = 1) {u w₁ w₂ : V} (hu : B u u < 0)
    (hw₁ : B w₁ u = 0) (hw₂ : B w₂ u = 0) : B w₁ w₂ ^ 2 ≤ B w₁ w₁ * B w₂ w₂ := by
  have hb : 0 ≤ B w₂ w₂ := nonneg_of_ortho_neg_of_sigNeg_eq_one hBs hsigNeg hu hw₂
  have hq (t : ℝ) : 0 ≤ B w₁ w₁ + 2 * B w₁ w₂ * t + B w₂ w₂ * t ^ 2 := by
    have ho : B (w₁ + t • w₂) u = 0 := by
      simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw₁, hw₂]
    have hnn := nonneg_of_ortho_neg_of_sigNeg_eq_one hBs hsigNeg hu ho
    have hexp : B (w₁ + t • w₂) (w₁ + t • w₂) =
        B w₁ w₁ + 2 * B w₁ w₂ * t + B w₂ w₂ * t ^ 2 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hBs.eq w₂ w₁]
      ring
    linarith
  rcases hb.eq_or_lt with hb0 | hb_pos
  · rw [← hb0, mul_zero]
    by_contra! hc_pos
    have hc_ne : B w₁ w₂ ≠ 0 := fun h ↦ by simp [h] at hc_pos
    have h2c : 2 * B w₁ w₂ ≠ 0 := mul_ne_zero two_ne_zero hc_ne
    have ht := hq (-(B w₁ w₁ + 1) / (2 * B w₁ w₂))
    rw [← hb0] at ht
    have hsimp : B w₁ w₁ + 2 * B w₁ w₂ * (-(B w₁ w₁ + 1) / (2 * B w₁ w₂)) +
        0 * (-(B w₁ w₁ + 1) / (2 * B w₁ w₂)) ^ 2 = -1 := by
      field_simp [h2c]; ring
    linarith
  · have hb_ne : B w₂ w₂ ≠ 0 := hb_pos.ne'
    have hmul : 0 ≤ B w₂ w₂ * (B w₁ w₁ + 2 * B w₁ w₂ * (-B w₁ w₂ / B w₂ w₂) +
        B w₂ w₂ * (-B w₁ w₂ / B w₂ w₂) ^ 2) := mul_nonneg hb (hq (-B w₁ w₂ / B w₂ w₂))
    have hid : B w₂ w₂ * (B w₁ w₁ + 2 * B w₁ w₂ * (-B w₁ w₂ / B w₂ w₂) +
        B w₂ w₂ * (-B w₁ w₂ / B w₂ w₂) ^ 2) = B w₁ w₁ * B w₂ w₂ - B w₁ w₂ ^ 2 := by
      field_simp [hb_ne]; ring
    linarith

/-- For a symmetric non-degenerate real bilinear form `B` with `sigNeg B.toQuadraticMap = 1`
and two strictly negative vectors `c₁, c₂` satisfying `B c₁ c₂ < 0`, every nonzero non-positive
vector `x₀` satisfies `0 < B x₀ c₁ * B x₀ c₂`. -/
theorem bilin_mul_bilin_pos_of_nonpos_of_sigNeg_eq_one {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 1) {c₁ c₂ : V}
    (hc₁ : B c₁ c₁ < 0) (hc₂ : B c₂ c₂ < 0) (hc₁₂ : B c₁ c₂ < 0) {x₀ : V} (hx₀ : x₀ ≠ 0)
    (hx₀_le : B x₀ x₀ ≤ 0) : 0 < B x₀ c₁ * B x₀ c₂ := by
  have hc₁_ne : B c₁ c₁ ≠ 0 := hc₁.ne
  have hx₀c₁_ne : B x₀ c₁ ≠ 0 :=
    ne_zero_bilin_of_nonpos_of_sigNeg_eq_one hBs hB hsigNeg hc₁ hx₀ hx₀_le
  let a₀ : ℝ := B x₀ c₁ / B c₁ c₁
  let w₀ : V := x₀ - a₀ • c₁
  let a₂ : ℝ := B c₁ c₂ / B c₁ c₁
  let w₂ : V := c₂ - a₂ • c₁
  have ha₂_pos : 0 < a₂ := div_pos_of_neg_of_neg hc₁₂ hc₁
  have ha₀_ne : a₀ ≠ 0 := div_ne_zero hx₀c₁_ne hc₁_ne
  have hw₀c₁ : B w₀ c₁ = 0 := by
    simp [w₀, a₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hc₁_ne]
  have hw₂c₁ : B w₂ c₁ = 0 := by
    simp [w₂, a₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq c₂ c₁, div_mul_cancel₀ _ hc₁_ne]
  have hx₀_eq : x₀ = a₀ • c₁ + w₀ := by simp [w₀]
  have hc₂_eq : c₂ = a₂ • c₁ + w₂ := by simp [w₂]
  have hB₀₀ : B x₀ x₀ = a₀ ^ 2 * B c₁ c₁ + B w₀ w₀ := by
    conv_lhs => rw [hx₀_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw₀c₁,
      hBs.eq c₁ w₀]
    ring
  have hB₂₂ : B c₂ c₂ = a₂ ^ 2 * B c₁ c₁ + B w₂ w₂ := by
    conv_lhs => rw [hc₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw₂c₁,
      hBs.eq c₁ w₂]
    ring
  have hB₀₂ : B x₀ c₂ = a₀ * a₂ * B c₁ c₁ + B w₀ w₂ := by
    conv_lhs => rw [hx₀_eq, hc₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw₀c₁,
      hBs.eq c₁ w₂, hw₂c₁]
    ring
  have hw₀_nn : 0 ≤ B w₀ w₀ := nonneg_of_ortho_neg_of_sigNeg_eq_one hBs hsigNeg hc₁ hw₀c₁
  have hw₂_nn : 0 ≤ B w₂ w₂ := nonneg_of_ortho_neg_of_sigNeg_eq_one hBs hsigNeg hc₁ hw₂c₁
  have hw₀_le : B w₀ w₀ ≤ (-B c₁ c₁) * a₀ ^ 2 := by linarith [hB₀₀, hx₀_le]
  have hw₂_lt : B w₂ w₂ < (-B c₁ c₁) * a₂ ^ 2 := by linarith [hB₂₂, hc₂]
  have hCS : B w₀ w₂ ^ 2 ≤ B w₀ w₀ * B w₂ w₂ :=
    sq_bilin_le_of_ortho_neg_of_sigNeg_eq_one hBs hsigNeg hc₁ hw₀c₁ hw₂c₁
  have hsq_lt : B w₀ w₂ ^ 2 < ((-B c₁ c₁) * a₀ * a₂) ^ 2 := by
    have hpos₀ : 0 < (-B c₁ c₁) * a₀ ^ 2 := mul_pos (neg_pos.mpr hc₁) (sq_pos_of_ne_zero ha₀_ne)
    rcases hw₀_nn.eq_or_lt with hw₀_zero | hw₀_pos
    · have h0 : B w₀ w₂ ^ 2 ≤ 0 := by linarith [hCS, mul_eq_zero_of_left hw₀_zero.symm (B w₂ w₂)]
      have hrhs : 0 < ((-B c₁ c₁) * a₀ * a₂) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (neg_pos.mpr hc₁).ne' ha₀_ne) ha₂_pos.ne')
      linarith
    · have h1 : B w₀ w₀ * B w₂ w₂ < B w₀ w₀ * ((-B c₁ c₁) * a₂ ^ 2) :=
        mul_lt_mul_of_pos_left hw₂_lt hw₀_pos
      have h2 : B w₀ w₀ * ((-B c₁ c₁) * a₂ ^ 2) ≤ ((-B c₁ c₁) * a₀ ^ 2) * ((-B c₁ c₁) * a₂ ^ 2) :=
        mul_le_mul_of_nonneg_right hw₀_le (mul_nonneg (neg_pos.mpr hc₁).le (sq_nonneg a₂))
      have h3 : ((-B c₁ c₁) * a₀ ^ 2) * ((-B c₁ c₁) * a₂ ^ 2) =
          ((-B c₁ c₁) * a₀ * a₂) ^ 2 := by ring
      linarith
  have hx₀c₁_eq : B x₀ c₁ = a₀ * B c₁ c₁ := (div_mul_cancel₀ _ hc₁_ne).symm
  rw [hx₀c₁_eq, hB₀₂]
  have hid : 2 * a₂ * ((a₀ * B c₁ c₁) * (a₀ * a₂ * B c₁ c₁ + B w₀ w₂)) =
      (((-B c₁ c₁) * a₀ * a₂) ^ 2 - B w₀ w₂ ^ 2) + ((-B c₁ c₁) * a₀ * a₂ - B w₀ w₂) ^ 2 := by ring
  nlinarith [sq_nonneg ((-B c₁ c₁) * a₀ * a₂ - B w₀ w₂)]

end ZwegersSeparationAlgebraic

section ZwegersSeparationTopological

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real normed space, for a symmetric non-degenerate bilinear form `B`
with `sigNeg B.toQuadraticMap = 1` and strictly negative vectors `c₁, c₂` satisfying
`B c₁ c₂ < 0`, every nonzero non-positive vector `x₀` admits an open neighborhood `W` on which
`zwegersKernel B c₁ c₂` vanishes identically. -/
theorem exists_open_nhds_zwegersKernel_eq_zero_of_nonpos {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 1) {c₁ c₂ : V}
    (hc₁ : B c₁ c₁ < 0) (hc₂ : B c₂ c₂ < 0) (hc₁₂ : B c₁ c₂ < 0) {x₀ : V} (hx₀ : x₀ ≠ 0)
    (hx₀_le : B x₀ x₀ ≤ 0) :
    ∃ W : Set V, IsOpen W ∧ x₀ ∈ W ∧ ∀ y ∈ W, zwegersKernel B c₁ c₂ y = 0 := by
  let W : Set V := {y : V | 0 < B y c₁ * B y c₂}
  have hcont : Continuous fun y : V ↦ (B.flip c₁) y * (B.flip c₂) y :=
    (B.flip c₁).continuous_of_finiteDimensional.mul (B.flip c₂).continuous_of_finiteDimensional
  have hW_open : IsOpen W := isOpen_Ioi.preimage hcont
  have hx₀W : x₀ ∈ W :=
    bilin_mul_bilin_pos_of_nonpos_of_sigNeg_eq_one hBs hB hsigNeg hc₁ hc₂ hc₁₂ hx₀ hx₀_le
  refine ⟨W, hW_open, hx₀W, fun y hy ↦ ?_⟩
  change 0 < B y c₁ * B y c₂ at hy
  rw [zwegersKernel_def]
  rcases mul_pos_iff.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Real.sign_of_pos h1, Real.sign_of_pos h2, sub_self]
  · rw [Real.sign_of_neg h1, Real.sign_of_neg h2, sub_self]

end ZwegersSeparationTopological

end Papers.arxiv_2302_14761
