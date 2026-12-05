/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v1), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.PerspectiveCone

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Closed Convex Hulls of Conic Mixed-Binary Sets and Separable Substructures

Building on the perspective cones in `Papers.arxiv_2303_18158.PerspectiveCone`, this module
formalizes conic mixed-binary sets `S(Δ, K)` (`Papers.arxiv_2303_18158.conicMixedBinarySet`),
their exact convex and closed convex hulls over boolean subsets `Δ ⊆ {0, 1}^κ`, the separable
perspective-conic substructure `W` (`Papers.arxiv_2303_18158.auxSetW`), and finite-sum linking
lemmas.

## Main declarations

* `Papers.arxiv_2303_18158.binaryCube`, `Papers.arxiv_2303_18158.conicMixedBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_conicMixedBinarySet`,
  `Papers.arxiv_2303_18158.closure_convexHull_conicMixedBinarySet`,
  `Papers.arxiv_2303_18158.closure_convexHull_conicMixedBinarySet_of_finiteDimensional`.
* `Papers.arxiv_2303_18158.auxSetW`,
  `Papers.arxiv_2303_18158.mem_auxSetW_iff_zeroPerspective`,
  `Papers.arxiv_2303_18158.auxSetWLinearEquiv`,
  `Papers.arxiv_2303_18158.auxSetWLinearEquiv_apply`,
  `Papers.arxiv_2303_18158.auxSetWLinearEquiv_symm_apply`,
  `Papers.arxiv_2303_18158.auxMapA`, `Papers.arxiv_2303_18158.auxMapA_apply`,
  `Papers.arxiv_2303_18158.auxVecB`, `Papers.arxiv_2303_18158.auxVecB_def`,
  `Papers.arxiv_2303_18158.image_auxSetWLinearEquiv_eq`,
  `Papers.arxiv_2303_18158.closure_convexHull_auxSetW`.
* `Papers.arxiv_2303_18158.convexHull_sum_eq_link`,
  `Papers.arxiv_2303_18158.convexHull_sum_le_link`.
* `Papers.arxiv_2303_18158.exists_closure_convexHull_auxSetW_ne_zero_singleton`,
  `Papers.arxiv_2303_18158.exists_conicMixedBinary_and_auxSetW_witness`.

## Source correspondence

Read against `sections/{conic_set,introduction,appendix}.tex`:
* `\label{eq:S:bar}`,
  `\label{thm:clconv}` (`introduction.tex` 63–66, `conic_set.tex` 153–243):
  `Papers.arxiv_2303_18158.binaryCube`, `Papers.arxiv_2303_18158.conicMixedBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_conicMixedBinarySet`,
  `Papers.arxiv_2303_18158.closure_convexHull_conicMixedBinarySet`,
  `Papers.arxiv_2303_18158.closure_convexHull_conicMixedBinarySet_of_finiteDimensional`.
* `\label{eq:W}`, `\label{prop:separable}`
  (`conic_set.tex` 106–150, 247–269): `Papers.arxiv_2303_18158.auxSetW`,
  `Papers.arxiv_2303_18158.mem_auxSetW_iff_zeroPerspective`,
  `Papers.arxiv_2303_18158.auxSetWLinearEquiv`, `Papers.arxiv_2303_18158.auxMapA`,
  `Papers.arxiv_2303_18158.auxVecB`, `Papers.arxiv_2303_18158.image_auxSetWLinearEquiv_eq`,
  `Papers.arxiv_2303_18158.closure_convexHull_auxSetW`.
* `\label{lem:tools}` item `\label{lem:separable}` (`conic_set.tex` 274–280, `appendix.tex` 14–26):
  `Papers.arxiv_2303_18158.convexHull_sum_eq_link`,
  `Papers.arxiv_2303_18158.convexHull_sum_le_link`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_18158

open Filter Set Topology
open scoped BigOperators

/-! ### Section 2.2: Binary cube, conic mixed-binary sets, auxiliary set `W`, and linking lemmas -/

section BinaryCube
/-- The boolean hypercube `{0, 1}^κ` embedded in `κ → ℝ`. -/
def binaryCube (κ : Type*) : Set (κ → ℝ) := {δ | ∀ k, δ k = 0 ∨ δ k = 1}
/-- Defining set-comprehension formula of `binaryCube`. -/
theorem binaryCube_def (κ : Type*) : binaryCube κ = {δ | ∀ k, δ k = 0 ∨ δ k = 1} := (rfl)
@[simp, grind =] theorem mem_binaryCube_iff {κ : Type*} {δ : κ → ℝ} :
    δ ∈ binaryCube κ ↔ ∀ k, δ k = 0 ∨ δ k = 1 := Iff.rfl
/-- Every subset `Δ ⊆ binaryCube κ` over a finite index type `κ` is finite. -/
theorem finite_of_subset_binaryCube {κ : Type*} [Finite κ] {Δ : Set (κ → ℝ)}
    (hΔ : Δ ⊆ binaryCube κ) : Δ.Finite := by
  refine (Set.Finite.pi fun _ ↦ (Set.finite_singleton (0 : ℝ)).insert 1).subset fun δ hδ k _ ↦ ?_
  rcases hΔ hδ k with hk | hk <;> simp [hk]
/-- Over `[Finite κ]`, `convexHull ℝ Δ` is compact for any `Δ ⊆ binaryCube κ`. -/
theorem isCompact_convexHull_of_subset_binaryCube {κ : Type*} [Finite κ] {Δ : Set (κ → ℝ)}
    (hΔ : Δ ⊆ binaryCube κ) : IsCompact (convexHull ℝ Δ) := by
  cases nonempty_fintype κ; exact (finite_of_subset_binaryCube hΔ).isCompact.convexHull
/-- Over `[Finite κ]`, `convexHull ℝ Δ` is closed for any `Δ ⊆ binaryCube κ`. -/
theorem isClosed_convexHull_of_subset_binaryCube {κ : Type*} [Finite κ] {Δ : Set (κ → ℝ)}
    (hΔ : Δ ⊆ binaryCube κ) : IsClosed (convexHull ℝ Δ) :=
  (isCompact_convexHull_of_subset_binaryCube hΔ).isClosed
/-- Every coordinate of `δ ∈ convexHull ℝ Δ` for `Δ ⊆ binaryCube κ` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_convexHull_binaryCube {κ : Type*} {Δ : Set (κ → ℝ)}
    (hΔ : Δ ⊆ binaryCube κ) {δ : κ → ℝ} (hδ : δ ∈ convexHull ℝ Δ) (k : κ) :
    0 ≤ δ k ∧ δ k ≤ 1 := by
  have hsub : convexHull ℝ Δ ⊆ {v : κ → ℝ | ∀ j, 0 ≤ v j ∧ v j ≤ 1} := by
    refine convexHull_min (fun v hv j ↦ ?_) (fun u hu v hv a b ha hb hab j ↦ ?_)
    · rcases hΔ hv j with hj | hj <;> simp [hj]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨add_nonneg (mul_nonneg ha (hu j).1) (mul_nonneg hb (hv j).1),
        by nlinarith [(hu j).2, (hv j).2]⟩
  exact hsub hδ k
end BinaryCube

section ConicMixedBinaryAlgebraic
variable {ι κ : Type*} {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module ℝ (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module ℝ (N i)]
/-- **Conic mixed-binary set `S(Δ, K)`.** Pairs `(α, δ) : (Π i, M i) × (κ → ℝ)` with `δ ∈ Δ` and
`A i (α i) + δ (idx i) • B i ∈ K i` for every block `i : ι`. -/
def conicMixedBinarySet (idx : ι → κ) (A : ∀ i, M i →ₗ[ℝ] N i) (B : ∀ i, N i)
    (Δ : Set (κ → ℝ)) (K : ∀ i, Set (N i)) : Set ((Π i, M i) × (κ → ℝ)) :=
  {p | p.2 ∈ Δ ∧ ∀ i, A i (p.1 i) + p.2 (idx i) • B i ∈ K i}
/-- Defining set-comprehension formula of `conicMixedBinarySet`. -/
theorem conicMixedBinarySet_def (idx : ι → κ) (A : ∀ i, M i →ₗ[ℝ] N i) (B : ∀ i, N i)
    (Δ : Set (κ → ℝ)) (K : ∀ i, Set (N i)) :
    conicMixedBinarySet idx A B Δ K =
      {p | p.2 ∈ Δ ∧ ∀ i, A i (p.1 i) + p.2 (idx i) • B i ∈ K i} := (rfl)
@[simp, grind =] theorem mem_conicMixedBinarySet_iff
    {idx : ι → κ} {A : ∀ i, M i →ₗ[ℝ] N i} {B : ∀ i, N i}
    {Δ : Set (κ → ℝ)} {K : ∀ i, Set (N i)} {p : (Π i, M i) × (κ → ℝ)} :
    p ∈ conicMixedBinarySet idx A B Δ K ↔
      p.2 ∈ Δ ∧ ∀ i, A i (p.1 i) + p.2 (idx i) • B i ∈ K i := Iff.rfl
/-- Convexity of `conicMixedBinarySet idx A B Δ K` when `Δ` and every `K i` are convex. -/
theorem convex_conicMixedBinarySet {idx : ι → κ} {A : ∀ i, M i →ₗ[ℝ] N i} {B : ∀ i, N i}
    {Δ : Set (κ → ℝ)} {K : ∀ i, Set (N i)} (hΔ : Convex ℝ Δ) (hK : ∀ i, Convex ℝ (K i)) :
    Convex ℝ (conicMixedBinarySet idx A B Δ K) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab; refine ⟨hΔ hp₁.1 hp₂.1 ha hb hab, fun i ↦ ?_⟩
  have hcomb := hK i (hp₁.2 i) (hp₂.2 i) ha hb hab
  have heq : a • (A i (p₁.1 i) + p₁.2 (idx i) • B i) + b • (A i (p₂.1 i) + p₂.2 (idx i) • B i) =
      A i ((a • p₁ + b • p₂).1 i) + (a • p₁ + b • p₂).2 (idx i) • B i := by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Prod.snd_add,
      Prod.smul_snd, map_add, map_smul, smul_add, smul_smul, add_smul, smul_eq_mul]; abel
  rwa [heq] at hcomb
end ConicMixedBinaryAlgebraic

section ConicMixedBinaryHull

/-- **Convex hull of a conic mixed-binary set.** For `Δ ⊆ binaryCube κ` and pointed convex cones
`K : ∀ i, PointedCone ℝ (N i)`, taking the convex hull of `S(Δ, K)` simply replaces `Δ` by
`convexHull ℝ Δ`. -/
theorem convexHull_conicMixedBinarySet {ι κ : Type*} {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module ℝ (N i)]
    (idx : ι → κ) (A : ∀ i, M i →ₗ[ℝ] N i) (B : ∀ i, N i)
    {Δ : Set (κ → ℝ)} (hΔ_sub : Δ ⊆ binaryCube κ) (K : ∀ i, PointedCone ℝ (N i)) :
    convexHull ℝ (conicMixedBinarySet idx A B Δ (fun i ↦ (K i : Set (N i)))) =
      conicMixedBinarySet idx A B (convexHull ℝ Δ) (fun i ↦ (K i : Set (N i))) := by
  classical
  refine Subset.antisymm
    (convexHull_min (fun p hp ↦ ⟨subset_convexHull ℝ Δ hp.1, hp.2⟩)
      (convex_conicMixedBinarySet (convex_convexHull ℝ Δ) fun i ↦ (K i).convex)) ?_
  rintro ⟨α_bar, δ_bar⟩ ⟨hδ_hull, hK_bar⟩
  change δ_bar ∈ convexHull ℝ Δ at hδ_hull
  have hδ_hull' : δ_bar ∈ convexHull ℝ Δ := hδ_hull
  rw [mem_convexHull_iff_exists_fintype] at hδ_hull
  obtain ⟨τ, _, w, z, hw_nonneg, hw_sum, hz_mem, hz_comb⟩ := hδ_hull
  obtain ⟨T, hT⟩ : ∃ T : Finset τ, ∀ t, t ∈ T ↔ 0 < w t :=
    ⟨Finset.univ.filter fun t ↦ 0 < w t, by simp⟩
  have hw_sum_T : ∑ t ∈ T, w t = 1 := by
    rw [← hw_sum, ← Finset.sum_subset (Finset.subset_univ T)]
    intro t _ ht; exact le_antisymm (not_lt.1 ((hT t).not.1 ht)) (hw_nonneg t)
  have hz_comb_T : ∑ t ∈ T, w t • z t = δ_bar := by
    rw [← hz_comb, Finset.sum_subset (Finset.subset_univ T)]
    intro t _ ht; rw [le_antisymm (not_lt.1 ((hT t).not.1 ht)) (hw_nonneg t), zero_smul]
  obtain ⟨α_pt, hα_pt⟩ : ∃ α_pt : τ → Π i, M i, ∀ t i, α_pt t i =
      if δ_bar (idx i) = 0 then α_bar i else z t (idx i) • ((δ_bar (idx i))⁻¹ • α_bar i) :=
    ⟨_, fun _ _ ↦ rfl⟩
  let S₀ := conicMixedBinarySet idx A B Δ (fun i ↦ (K i : Set (N i)))
  have hmem_S : ∀ t ∈ T, (α_pt t, z t) ∈ S₀ := by
    intro t ht; have hwt : 0 < w t := (hT t).1 ht
    refine ⟨hz_mem t, fun i ↦ ?_⟩
    change A i (α_pt t i) + z t (idx i) • B i ∈ K i
    rw [hα_pt t i]
    by_cases hd0 : δ_bar (idx i) = 0
    · have hzt0 : z t (idx i) = 0 := by
        have hsum_i : ∑ s ∈ T, w s * z s (idx i) = 0 := by
          simpa [Finset.sum_apply, hd0] using congrFun hz_comb_T (idx i)
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦ by
          rcases hΔ_sub (hz_mem s) (idx i) with h0 | h0 <;>
            simp [h0, ((hT s).1 hs).le]).1 hsum_i t ht
        exact (mul_eq_zero.1 hterm0).resolve_left hwt.ne'
      simp only [ite_eq_left hd0, hzt0, zero_smul, add_zero]; simpa [hd0] using hK_bar i
    · have hd_pos : 0 < δ_bar (idx i) :=
        lt_of_le_of_ne (mem_Icc_of_mem_convexHull_binaryCube hΔ_sub hδ_hull' (idx i)).1
          (Ne.symm hd0)
      simp only [ite_eq_right hd0]
      rcases hΔ_sub (hz_mem t) (idx i) with hz0 | hz1
      · simp only [hz0, zero_smul, map_zero, add_zero]; exact (K i).zero_mem
      · simp only [hz1, one_smul]
        have hscaled := PointedCone.smul_mem (K i) (inv_pos.2 hd_pos).le (hK_bar i)
        simpa [smul_add, map_smul, smul_smul, inv_mul_cancel₀ hd_pos.ne'] using hscaled
  have hcomb_eq : ∑ t ∈ T, w t • (α_pt t, z t) = (α_bar, δ_bar) := by
    ext i
    · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, hα_pt]
      by_cases hd0 : δ_bar (idx i) = 0
      · simp only [ite_eq_left hd0, ← Finset.sum_smul, hw_sum_T, one_smul]
      · simp only [ite_eq_right hd0, smul_smul, ← Finset.sum_smul]
        have hsum_i : ∑ t ∈ T, w t * z t (idx i) = δ_bar (idx i) := by
          simpa [Finset.sum_apply] using congrFun hz_comb_T (idx i)
        simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hsum_i, mul_inv_cancel₀ hd0, one_smul]
    · exact congrFun (by simpa [Prod.snd_sum] using hz_comb_T) i
  rw [← hcomb_eq]
  exact (convex_convexHull ℝ S₀).sum_mem (fun t ht ↦ ((hT t).1 ht).le) hw_sum_T
    fun t ht ↦ subset_convexHull ℝ S₀ (hmem_S t ht)
end ConicMixedBinaryHull

section ConicMixedBinaryTopological

/-- **Closed convex hull of a conic mixed-binary set.** Over finite index sets `ι, κ`, normed block
spaces `M i, N i` with continuous linear maps `A i`, `Δ ⊆ binaryCube κ`, and pointed cones `K i`,
if every block can be activated (`∀ i, ∃ δ ∈ Δ, δ (idx i) = 1`), `K i` agrees with `closure (K i)`
at positive `w > 0`, and `B i ∈ K i`, then `closure (convexHull ℝ S(Δ, K)) = S(conv Δ, cl K)`. -/
theorem closure_convexHull_conicMixedBinarySet {ι κ : Type*} [Finite ι] [Finite κ]
    {M N : ι → Type*} [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)]
    [∀ i, NormedAddCommGroup (N i)] [∀ i, NormedSpace ℝ (N i)]
    (idx : ι → κ) (A : ∀ i, M i →ₗ[ℝ] N i) (hA : ∀ i, Continuous (A i)) (B : ∀ i, N i)
    {Δ : Set (κ → ℝ)} (hΔ_sub : Δ ⊆ binaryCube κ) (K : ∀ i, PointedCone ℝ (N i))
    (hΔ : ∀ i : ι, ∃ δ ∈ Δ, δ (idx i) = 1)
    (hK_pos : ∀ (i : ι) (α : M i) (w : ℝ), 0 < w →
      A i α + w • B i ∈ closure (K i : Set (N i)) → A i α + w • B i ∈ K i)
    (hB : ∀ i : ι, B i ∈ K i) :
    closure (convexHull ℝ (conicMixedBinarySet idx A B Δ (fun i ↦ (K i : Set (N i))))) =
      conicMixedBinarySet idx A B (convexHull ℝ Δ) (fun i ↦ closure (K i : Set (N i))) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  have hclosed_rhs : IsClosed
      (conicMixedBinarySet idx A B (convexHull ℝ Δ) (fun i ↦ closure (K i : Set (N i)))) := by
    have heq : conicMixedBinarySet idx A B (convexHull ℝ Δ) (fun i ↦ closure (K i : Set (N i))) =
        {p | p.2 ∈ convexHull ℝ Δ} ∩
          ⋂ i : ι, {p | A i (p.1 i) + p.2 (idx i) • B i ∈ closure (K i : Set (N i))} := by
      ext p; simp [mem_conicMixedBinarySet_iff]
    rw [heq]; refine ((isClosed_convexHull_of_subset_binaryCube hΔ_sub).preimage
      continuous_snd).inter (isClosed_iInter fun i ↦ isClosed_closure.preimage ?_)
    exact ((hA i).comp ((continuous_apply i).comp continuous_fst)).add
      (((continuous_apply (idx i)).comp continuous_snd).smul continuous_const)
  refine Subset.antisymm (closure_minimal (convexHull_min
    (fun p hp ↦ ⟨subset_convexHull ℝ Δ hp.1, fun i ↦ subset_closure (hp.2 i)⟩)
    (convex_conicMixedBinarySet (convex_convexHull ℝ Δ) fun i ↦ (K i).convex.closure))
    hclosed_rhs) ?_
  rintro ⟨α_bar, δ_bar⟩ ⟨hδ_hull, hK_cl⟩; by_cases hι : Nonempty ι
  · let S := conicMixedBinarySet idx A B Δ (fun i ↦ (K i : Set (N i)))
    let α_hat : Π i, M i := fun i ↦ if δ_bar (idx i) = 0 then 0 else α_bar i
    let α_tilde : Π i, M i := fun i ↦ if δ_bar (idx i) = 0 then α_bar i else 0
    have hhat_mem : (α_hat, δ_bar) ∈ convexHull ℝ S := by
      rw [convexHull_conicMixedBinarySet idx A B hΔ_sub K]; refine ⟨hδ_hull, fun i ↦ ?_⟩
      by_cases hd0 : δ_bar (idx i) = 0
      · simp only [α_hat, ite_eq_left hd0, hd0, map_zero, zero_smul, add_zero]; exact (K i).zero_mem
      · simp only [α_hat, ite_eq_right hd0]
        exact hK_pos i (α_bar i) (δ_bar (idx i))
          (lt_of_le_of_ne (mem_Icc_of_mem_convexHull_binaryCube hΔ_sub hδ_hull (idx i)).1
            (Ne.symm hd0)) (hK_cl i)
    choose δ_pt hδ_pt_mem hδ_pt_one using hΔ
    let α_pt : ι → ℝ → Π i, M i := fun j ε ↦ Pi.single j (ε⁻¹ • α_tilde j)
    have hpt_mem : ∀ (j : ι) {ε : ℝ}, 0 < ε → (α_pt j ε, δ_pt j) ∈ S := by
      intro j ε hε; refine ⟨hδ_pt_mem j, fun i ↦ ?_⟩; by_cases hij : i = j
      · subst hij; simp only [α_pt, Pi.single_eq_same, hδ_pt_one i, one_smul]
        by_cases hd0 : δ_bar (idx i) = 0
        · simp only [α_tilde, ite_eq_left hd0]
          have hbar_cl : A i (α_bar i) ∈ closure (K i : Set (N i)) := by simpa [hd0] using hK_cl i
          have hsum_cl : A i (α_bar i) + ε • B i ∈ closure (K i : Set (N i)) := by
            rw [Metric.mem_closure_iff] at hbar_cl ⊢; intro r hr
            obtain ⟨y, hyK, hyr⟩ := hbar_cl r hr
            exact ⟨y + ε • B i, (K i).add_mem hyK (PointedCone.smul_mem (K i) hε.le (hB i)),
              by simpa [dist_add_right] using hyr⟩
          simpa [smul_add, map_smul, smul_smul, inv_mul_cancel₀ hε.ne'] using
            PointedCone.smul_mem (K i) (inv_pos.2 hε).le (hK_pos i (α_bar i) ε hε hsum_cl)
        · simp only [α_tilde, ite_eq_right hd0, smul_zero, map_zero, zero_add]; exact hB i
      · simp only [α_pt, Pi.single_eq_of_ne hij, map_zero, zero_add]
        rcases hΔ_sub (hδ_pt_mem j) (idx i) with h0 | h1
        · rw [h0, zero_smul]; exact (K i).zero_mem
        · rw [h1, one_smul]; exact hB i
    let c : ℝ := (Fintype.card ι : ℝ); have hc_pos : 0 < c := Nat.cast_pos.2 Fintype.card_pos
    let fam : ℝ → (Π i, M i) × (κ → ℝ) := fun ε ↦
      (1 - ε * c) • (α_hat, δ_bar) + ∑ j : ι, ε • (α_pt j ε, δ_pt j)
    have hfam_eq : ∀ {ε : ℝ}, 0 < ε →
        fam ε = ((1 - ε * c) • α_hat + α_tilde, (1 - ε * c) • δ_bar + ε • ∑ j : ι, δ_pt j) := by
      intro ε hε; ext i
      · simp only [fam, Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, α_pt]
        rw [Finset.sum_eq_single i]
        · simp [smul_smul, mul_inv_cancel₀ hε.ne']
        · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · simp only [fam, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Finset.smul_sum]
    have hlim : Tendsto fam (𝓝[>] (0 : ℝ)) (𝓝 (α_bar, δ_bar)) := by
      have hcont : Continuous (fun ε : ℝ ↦
          ((1 - ε * c) • α_hat + α_tilde, (1 - ε * c) • δ_bar + ε • ∑ j : ι, δ_pt j)) :=
        (((continuous_const.sub (continuous_id.mul continuous_const)).smul continuous_const).add
          continuous_const).prodMk
          (((continuous_const.sub (continuous_id.mul continuous_const)).smul continuous_const).add
            (continuous_id.smul continuous_const))
      have h0_eq : ((1 - (0 : ℝ) * c) • α_hat + α_tilde,
          (1 - (0 : ℝ) * c) • δ_bar + (0 : ℝ) • ∑ j : ι, δ_pt j) = (α_bar, δ_bar) := by
        simp only [zero_mul, sub_zero, one_smul, zero_smul, add_zero]; ext i
        · simp only [Pi.add_apply, α_hat, α_tilde]; by_cases hd0 : δ_bar (idx i) = 0 <;> simp [hd0]
        · rfl
      have hlim0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [h0_eq] at hlim0
      exact hlim0.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ (hfam_eq hε).symm)
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hc_pos)] with ε ⟨hε_pos, hε_lt⟩
    have hεc_lt : ε * c < 1 := by
      simpa [inv_mul_cancel₀ hc_pos.ne'] using mul_lt_mul_of_pos_right hε_lt hc_pos
    let avg : (Π i, M i) × (κ → ℝ) := c⁻¹ • ∑ j : ι, (α_pt j ε, δ_pt j)
    have havg_mem : avg ∈ convexHull ℝ S := by
      simp only [avg, Finset.smul_sum]
      refine (convex_convexHull ℝ S).sum_mem (fun _ _ ↦ (inv_pos.2 hc_pos).le) ?_ fun j _ ↦
        subset_convexHull ℝ S (hpt_mem j hε_pos)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne']
    have hfam_avg : fam ε = (1 - ε * c) • (α_hat, δ_bar) + (ε * c) • avg := by
      simp only [fam, avg, smul_smul, mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one,
        Finset.smul_sum]
    rw [hfam_avg]
    exact (convex_convexHull ℝ S) hhat_mem havg_mem (by linarith) (mul_pos hε_pos hc_pos).le
      (sub_add_cancel 1 (ε * c))
  · have hEmpty : IsEmpty ι := not_nonempty_iff.1 hι
    apply subset_closure; rw [convexHull_conicMixedBinarySet idx A B hΔ_sub K]
    exact ⟨hδ_hull, fun i ↦ (hEmpty.false i).elim⟩

/-- Finite-dimensional specialization of `closure_convexHull_conicMixedBinarySet`, discharging
continuity of every block map `A i` automatically. -/
theorem closure_convexHull_conicMixedBinarySet_of_finiteDimensional
    {ι κ : Type*} [Finite ι] [Finite κ] {M N : ι → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)] [∀ i, FiniteDimensional ℝ (M i)]
    [∀ i, NormedAddCommGroup (N i)] [∀ i, NormedSpace ℝ (N i)]
    (idx : ι → κ) (A : ∀ i, M i →ₗ[ℝ] N i) (B : ∀ i, N i)
    {Δ : Set (κ → ℝ)} (hΔ_sub : Δ ⊆ binaryCube κ) (K : ∀ i, PointedCone ℝ (N i))
    (hΔ : ∀ i : ι, ∃ δ ∈ Δ, δ (idx i) = 1)
    (hK_pos : ∀ (i : ι) (α : M i) (w : ℝ), 0 < w →
      A i α + w • B i ∈ closure (K i : Set (N i)) → A i α + w • B i ∈ K i)
    (hB : ∀ i : ι, B i ∈ K i) :
    closure (convexHull ℝ (conicMixedBinarySet idx A B Δ (fun i ↦ (K i : Set (N i))))) =
      conicMixedBinarySet idx A B (convexHull ℝ Δ) (fun i ↦ closure (K i : Set (N i))) :=
  closure_convexHull_conicMixedBinarySet idx A
    (fun i ↦ LinearMap.continuous_of_finiteDimensional (A i)) B hΔ_sub K hΔ hK_pos hB
end ConicMixedBinaryTopological

section AuxSetWAlgebraic
variable {ι κ : Type*} {E F : ι → Type*}
  [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, AddCommMonoid (F i)] [∀ i, Module ℝ (F i)]
/-- **Separable perspective-conic substructure `W`.** Triples `(β, γ, δ)` with `δ ∈ Δ`,
`h i (π₁ i (β i)) ≤ γ i`, complementarity `π₁ i (β i) * (1 - δ (idx i)) = 0`, and conic membership
`C_map i (β i) ∈ C_cone i` for every `i : ι`. -/
def auxSetW (idx : ι → κ) (π₁ : ∀ i, E i →ₗ[ℝ] ℝ) (C_map : ∀ i, E i →ₗ[ℝ] F i)
    (C_cone : ∀ i, PointedCone ℝ (F i)) (h : ι → ℝ → EReal) (Δ : Set (κ → ℝ)) :
    Set ((Π i, E i) × (ι → ℝ) × (κ → ℝ)) :=
  {q | q.2.2 ∈ Δ ∧ (∀ i, h i (π₁ i (q.1 i)) ≤ (q.2.1 i : EReal)) ∧
    (∀ i, π₁ i (q.1 i) * (1 - q.2.2 (idx i)) = 0) ∧ (∀ i, C_map i (q.1 i) ∈ C_cone i)}
/-- Defining set-comprehension formula of `auxSetW`. -/
theorem auxSetW_def (idx : ι → κ) (π₁ : ∀ i, E i →ₗ[ℝ] ℝ) (C_map : ∀ i, E i →ₗ[ℝ] F i)
    (C_cone : ∀ i, PointedCone ℝ (F i)) (h : ι → ℝ → EReal) (Δ : Set (κ → ℝ)) :
    auxSetW idx π₁ C_map C_cone h Δ =
      {q | q.2.2 ∈ Δ ∧ (∀ i, h i (π₁ i (q.1 i)) ≤ (q.2.1 i : EReal)) ∧
        (∀ i, π₁ i (q.1 i) * (1 - q.2.2 (idx i)) = 0) ∧
        (∀ i, C_map i (q.1 i) ∈ C_cone i)} := (rfl)
@[simp, grind =] theorem mem_auxSetW_iff
    {idx : ι → κ} {π₁ : ∀ i, E i →ₗ[ℝ] ℝ} {C_map : ∀ i, E i →ₗ[ℝ] F i}
    {C_cone : ∀ i, PointedCone ℝ (F i)} {h : ι → ℝ → EReal} {Δ : Set (κ → ℝ)}
    {q : (Π i, E i) × (ι → ℝ) × (κ → ℝ)} :
    q ∈ auxSetW idx π₁ C_map C_cone h Δ ↔
      q.2.2 ∈ Δ ∧ (∀ i, h i (π₁ i (q.1 i)) ≤ (q.2.1 i : EReal)) ∧
        (∀ i, π₁ i (q.1 i) * (1 - q.2.2 (idx i)) = 0) ∧
        (∀ i, C_map i (q.1 i) ∈ C_cone i) := Iff.rfl
/-- Perspective reformulation of `auxSetW` when `Δ ⊆ binaryCube κ` and `∀ i, h i 0 = 0`. -/
theorem mem_auxSetW_iff_zeroPerspective
    {idx : ι → κ} {π₁ : ∀ i, E i →ₗ[ℝ] ℝ} {C_map : ∀ i, E i →ₗ[ℝ] F i}
    {C_cone : ∀ i, PointedCone ℝ (F i)} {h : ι → ℝ → EReal} {Δ : Set (κ → ℝ)}
    (hΔ_sub : Δ ⊆ binaryCube κ) (hh0 : ∀ i, h i 0 = 0)
    {q : (Π i, E i) × (ι → ℝ) × (κ → ℝ)} :
    q ∈ auxSetW idx π₁ C_map C_cone h Δ ↔
      q.2.2 ∈ Δ ∧
        (∀ i, zeroPerspective (h i) (π₁ i (q.1 i), q.2.2 (idx i)) ≤ (q.2.1 i : EReal)) ∧
        (∀ i, C_map i (q.1 i) ∈ C_cone i) := by
  constructor
  · rintro ⟨hδ, hh_le, hcomp, hC⟩; refine ⟨hδ, fun i ↦ ?_, hC⟩
    rcases hΔ_sub hδ (idx i) with h0 | h1
    · have hx0 : π₁ i (q.1 i) = 0 := by simpa [h0] using hcomp i
      rw [h0, hx0, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, zeroPerspective_zero]
      simpa [hx0, hh0 i] using hh_le i
    · rw [h1, zeroPerspective_one]; exact hh_le i
  · rintro ⟨hδ, hpersp, hC⟩
    have hboth : ∀ i, h i (π₁ i (q.1 i)) ≤ (q.2.1 i : EReal) ∧
        π₁ i (q.1 i) * (1 - q.2.2 (idx i)) = 0 := fun i ↦ by
      rcases hΔ_sub hδ (idx i) with h0 | h1
      · have hle := hpersp i; rw [h0] at hle
        have hx0 : π₁ i (q.1 i) = 0 := by
          by_contra hx; rw [zeroPerspective_zero_right_of_ne_zero (h i) hx, top_le_iff] at hle
          exact EReal.coe_ne_top _ hle
        rw [hx0, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, zeroPerspective_zero] at hle
        exact ⟨by simpa [hx0, hh0 i] using hle, by simp [hx0]⟩
      · have hle := hpersp i; rw [h1, zeroPerspective_one] at hle; exact ⟨hle, by simp [h1]⟩
    exact ⟨hδ, fun i ↦ (hboth i).1, fun i ↦ (hboth i).2, hC⟩
/-- Coordinate linear equivalence `(β, γ, δ) ↦ (fun i ↦ (β i, γ i), δ)` identifying the ambient
space of `auxSetW` with `(Π i, E i × ℝ) × (κ → ℝ)`. -/
@[expose] def auxSetWLinearEquiv (ι κ : Type*) (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] :
    ((Π i, E i) × (ι → ℝ) × (κ → ℝ)) ≃ₗ[ℝ] (Π i, E i × ℝ) × (κ → ℝ) where
  toFun q := (fun i ↦ (q.1 i, q.2.1 i), q.2.2)
  invFun p := (fun i ↦ (p.1 i).1, fun i ↦ (p.1 i).2, p.2)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Defining formula for `auxSetWLinearEquiv`. -/
theorem auxSetWLinearEquiv_def (ι κ : Type*) (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
    (q : (Π i, E i) × (ι → ℝ) × (κ → ℝ)) :
    auxSetWLinearEquiv ι κ E q = (fun i ↦ (q.1 i, q.2.1 i), q.2.2) := rfl
@[simp, grind =] theorem auxSetWLinearEquiv_apply (ι κ : Type*) (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
    (q : (Π i, E i) × (ι → ℝ) × (κ → ℝ)) :
    auxSetWLinearEquiv ι κ E q = (fun i ↦ (q.1 i, q.2.1 i), q.2.2) := rfl
@[simp, grind =] theorem auxSetWLinearEquiv_symm_apply (ι κ : Type*) (E : ι → Type*)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
    (p : (Π i, E i × ℝ) × (κ → ℝ)) :
    (auxSetWLinearEquiv ι κ E).symm p = (fun i ↦ (p.1 i).1, fun i ↦ (p.1 i).2, p.2) := rfl
/-- Block linear map `(β_i, γ_i) ↦ ((γ_i, π₁ i β_i, 0), C_map i β_i)` for `auxSetW`. -/
@[expose] def auxMapA (π₁ : ∀ i, E i →ₗ[ℝ] ℝ) (C_map : ∀ i, E i →ₗ[ℝ] F i) (i : ι) :
    (E i × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) × F i where
  toFun p := ((p.2, π₁ i p.1, 0), C_map i p.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
/-- Defining formula for `auxMapA`. -/
theorem auxMapA_def (π₁ : ∀ i, E i →ₗ[ℝ] ℝ) (C_map : ∀ i, E i →ₗ[ℝ] F i) (i : ι) (p : E i × ℝ) :
    auxMapA π₁ C_map i p = ((p.2, π₁ i p.1, 0), C_map i p.1) := rfl
@[simp, grind =] theorem auxMapA_apply (π₁ : ∀ i, E i →ₗ[ℝ] ℝ) (C_map : ∀ i, E i →ₗ[ℝ] F i)
    (i : ι) (p : E i × ℝ) :
    auxMapA π₁ C_map i p = ((p.2, π₁ i p.1, 0), C_map i p.1) := rfl
/-- Block vector `((0, 0, 1), 0)` pairing with `δ (idx i)` in the conic representation of
`auxSetW`. -/
@[expose] def auxVecB {ι : Type*} (F : ι → Type*) [∀ i, Zero (F i)] (i : ι) :
    (ℝ × ℝ × ℝ) × F i :=
  ((0, 0, 1), 0)
@[simp, grind =] theorem auxVecB_def {ι : Type*} (F : ι → Type*) [∀ i, Zero (F i)] (i : ι) :
    auxVecB F i = ((0, 0, 1), 0) := rfl
/-- **Conic mixed-binary representation of `auxSetW`.** When `Δ ⊆ binaryCube κ` and
`∀ i, h i 0 = 0`, `auxSetWLinearEquiv` maps `auxSetW` onto `conicMixedBinarySet` with block cones
`perspEpigraph (zeroPerspective (h i)) ×ˢ C_cone i`. -/
theorem image_auxSetWLinearEquiv_eq
    (idx : ι → κ) (π₁ : ∀ i, E i →ₗ[ℝ] ℝ) (C_map : ∀ i, E i →ₗ[ℝ] F i)
    (C_cone : ∀ i, PointedCone ℝ (F i)) {h : ι → ℝ → EReal} {Δ : Set (κ → ℝ)}
    (hΔ_sub : Δ ⊆ binaryCube κ) (hh0 : ∀ i, h i 0 = 0) :
    auxSetWLinearEquiv ι κ E '' auxSetW idx π₁ C_map C_cone h Δ =
      conicMixedBinarySet idx (auxMapA π₁ C_map) (auxVecB F) Δ
        (fun i ↦ perspEpigraph (zeroPerspective (h i)) ×ˢ (C_cone i : Set (F i))) := by
  let e := auxSetWLinearEquiv ι κ E; ext p
  have heq : p ∈ e '' auxSetW idx π₁ C_map C_cone h Δ ↔
      e.symm p ∈ auxSetW idx π₁ C_map C_cone h Δ :=
    ⟨fun ⟨q, hq, hqe⟩ ↦ hqe ▸ (e.symm_apply_apply q).symm ▸ hq,
      fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩
  rw [heq, mem_auxSetW_iff_zeroPerspective hΔ_sub hh0, mem_conicMixedBinarySet_iff]
  simp [e, forall_and]
end AuxSetWAlgebraic

section AuxSetWTopological
/-- **Closed convex hull of `auxSetW`.** Under finite-dimensional block spaces `E i`, proper lower
semicontinuous convex functions `h i : ℝ → EReal` with `h i 0 = 0`, closed cones `C_cone i`, and
`∀ i, ∃ δ ∈ Δ, δ (idx i) = 1`, `closure (convexHull ℝ (auxSetW ...))` replaces `Δ` by
`convexHull ℝ Δ` and each `h i` + complementarity pair by `closedPerspective (h i)`. -/
theorem closure_convexHull_auxSetW {ι κ : Type*} [Finite ι] [Finite κ]
    {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (idx : ι → κ) (π₁ : ∀ i, E i →ₗ[ℝ] ℝ) (C_map : ∀ i, E i →ₗ[ℝ] F i)
    (C_cone : ∀ i, PointedCone ℝ (F i)) (hC_closed : ∀ i, IsClosed (C_cone i : Set (F i)))
    {h : ι → ℝ → EReal} (hh : ∀ i, TauCeti.IsProper (h i))
    (hlsc : ∀ i, LowerSemicontinuous (h i)) (hconv : ∀ i, Convex ℝ (realEpigraph (h i)))
    (hh0 : ∀ i, h i 0 = 0) {Δ : Set (κ → ℝ)} (hΔ_sub : Δ ⊆ binaryCube κ)
    (hΔ : ∀ i : ι, ∃ δ ∈ Δ, δ (idx i) = 1) :
    closure (convexHull ℝ (auxSetW idx π₁ C_map C_cone h Δ)) =
      {q | q.2.2 ∈ convexHull ℝ Δ ∧
        (∀ i, closedPerspective (h i) (π₁ i (q.1 i), q.2.2 (idx i)) ≤ (q.2.1 i : EReal)) ∧
        (∀ i, C_map i (q.1 i) ∈ C_cone i)} := by
  let e : ((Π i, E i) × (ι → ℝ) × (κ → ℝ)) ≃L[ℝ] (Π i, E i × ℝ) × (κ → ℝ) :=
    { auxSetWLinearEquiv ι κ E with
      continuous_toFun :=
        (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)
      continuous_invFun := (continuous_pi fun i ↦
        continuous_fst.comp ((continuous_apply i).comp continuous_fst)).prodMk
          ((continuous_pi fun i ↦
            continuous_snd.comp ((continuous_apply i).comp continuous_fst)).prodMk continuous_snd) }
  let K : ∀ i, PointedCone ℝ ((ℝ × ℝ × ℝ) × F i) := fun i ↦
    (zeroPerspectiveCone (h i) (hconv i)).prod (C_cone i)
  have hK_carrier : ∀ i, (K i : Set ((ℝ × ℝ × ℝ) × F i)) =
      perspEpigraph (zeroPerspective (h i)) ×ˢ (C_cone i : Set (F i)) := fun i ↦ by
    ext ⟨x, y⟩; simp [K]
  have hK_cl : ∀ i, closure (K i : Set ((ℝ × ℝ × ℝ) × F i)) =
      perspEpigraph (closedPerspective (h i)) ×ˢ (C_cone i : Set (F i)) := fun i ↦ by
    rw [hK_carrier i, closure_prod_eq,
      closure_perspEpigraph_zeroPerspective_eq (hh i) (hconv i) (hlsc i), (hC_closed i).closure_eq]
  have hK_pos : ∀ (i : ι) (α : E i × ℝ) (w : ℝ), 0 < w →
      auxMapA π₁ C_map i α + w • auxVecB F i ∈ closure (K i : Set _) →
      auxMapA π₁ C_map i α + w • auxVecB F i ∈ K i := by
    intro i α w hw hmem; rw [hK_cl i] at hmem; rw [← SetLike.mem_coe, hK_carrier i]
    refine ⟨?_, by simpa using hmem.2⟩; have h1 := hmem.1
    simp only [auxMapA_apply, auxVecB_def, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
      Prod.mk_add_mk, add_zero, zero_add, mem_perspEpigraph_iff] at h1 ⊢
    rwa [zeroPerspective_of_pos (h i) hw, ← closedPerspective_of_pos (h i) hw]
  have hB : ∀ i : ι, auxVecB F i ∈ K i := fun i ↦ by
    rw [← SetLike.mem_coe, hK_carrier i]
    exact ⟨unit_mem_perspEpigraph_zeroPerspective (hh0 i), (C_cone i).zero_mem⟩
  have himg_cl : e '' closure (convexHull ℝ (auxSetW idx π₁ C_map C_cone h Δ)) =
      conicMixedBinarySet idx (auxMapA π₁ C_map) (auxVecB F) (convexHull ℝ Δ)
        (fun i ↦ closure (K i : Set _)) := by
    rw [show (e : _ → _) = e.toHomeomorph from rfl, e.toHomeomorph.image_closure,
      show (e.toHomeomorph : _ → _) = (auxSetWLinearEquiv ι κ E).toLinearMap from rfl,
      LinearMap.image_convexHull,
      show ((auxSetWLinearEquiv ι κ E).toLinearMap : _ → _) = auxSetWLinearEquiv ι κ E from rfl,
      image_auxSetWLinearEquiv_eq idx π₁ C_map C_cone hΔ_sub hh0, ← funext hK_carrier]
    exact closure_convexHull_conicMixedBinarySet_of_finiteDimensional idx (auxMapA π₁ C_map)
      (auxVecB F) hΔ_sub K hΔ hK_pos hB
  ext q; rw [← e.injective.mem_set_image, himg_cl, mem_conicMixedBinarySet_iff]
  have he_apply : e q = auxSetWLinearEquiv ι κ E q := rfl
  simp only [he_apply, auxSetWLinearEquiv_apply, hK_cl, mem_prod, mem_perspEpigraph_iff,
    SetLike.mem_coe, auxMapA_apply, auxVecB_def, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
    mul_zero, Prod.mk_add_mk, add_zero, zero_add, forall_and]
  rfl
end AuxSetWTopological

section LinkingLemmas
variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
/-- **Convex hull with finite-sum equality link.** For any set `U : Set (M × (ι → ℝ))` over a
finite index set `ι`, `convexHull` commutes with projecting `(m, t) ↦ (∑ i, t i, m)`. -/
theorem convexHull_sum_eq_link (U : Set (M × (ι → ℝ))) :
    convexHull ℝ {p : ℝ × M | ∃ t : ι → ℝ, (p.2, t) ∈ U ∧ ∑ i, t i = p.1} =
      {p : ℝ × M | ∃ t : ι → ℝ, (p.2, t) ∈ convexHull ℝ U ∧ ∑ i, t i = p.1} := by
  let L : (M × (ι → ℝ)) →ₗ[ℝ] ℝ × M :=
    { toFun := fun q ↦ (∑ i, q.2 i, q.1)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have himg : ∀ S : Set (M × (ι → ℝ)),
      L '' S = {p : ℝ × M | ∃ t : ι → ℝ, (p.2, t) ∈ S ∧ ∑ i, t i = p.1} := fun S ↦ by
    ext ⟨τ, m⟩; exact ⟨fun ⟨⟨_, t⟩, hmt, heq⟩ ↦ ⟨t, by cases heq; exact ⟨hmt, rfl⟩⟩,
      fun ⟨t, hmt, hsum⟩ ↦ ⟨(m, t), hmt, Prod.ext hsum rfl⟩⟩
  rw [← himg U, ← himg (convexHull ℝ U), L.image_convexHull U]
/-- **Convex hull with finite-sum inequality link.** For any set `U : Set (M × (ι → ℝ))` over a
finite index set `ι`, `convexHull` commutes with `∑ i, t i ≤ p.1`. -/
theorem convexHull_sum_le_link (U : Set (M × (ι → ℝ))) :
    convexHull ℝ {p : ℝ × M | ∃ t : ι → ℝ, (p.2, t) ∈ U ∧ ∑ i, t i ≤ p.1} =
      {p : ℝ × M | ∃ t : ι → ℝ, (p.2, t) ∈ convexHull ℝ U ∧ ∑ i, t i ≤ p.1} := by
  refine Subset.antisymm (convexHull_min (fun p ⟨t, hmt, hle⟩ ↦ ⟨t, subset_convexHull ℝ U hmt, hle⟩)
    fun p₁ ⟨t₁, h₁, hle₁⟩ p₂ ⟨t₂, h₂, hle₂⟩ a b ha hb hab ↦ ?_) ?_
  · refine ⟨a • t₁ + b • t₂, (convex_convexHull ℝ U) h₁ h₂ ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Prod.fst_add, Prod.smul_fst]
    exact add_le_add (mul_le_mul_of_nonneg_left hle₁ ha) (mul_le_mul_of_nonneg_left hle₂ hb)
  · rintro ⟨τ, m⟩ ⟨t, hmt, hle⟩
    change (m, t) ∈ convexHull ℝ U at hmt; rw [mem_convexHull_iff_exists_fintype] at hmt
    obtain ⟨κ, _, w, z, hw_nonneg, hw_sum, hz_mem, hz_comb⟩ := hmt
    let s : ℝ := τ - ∑ i, t i; have hs_nonneg : 0 ≤ s := sub_nonneg.2 hle
    let p_pt : κ → ℝ × M := fun k ↦ ((∑ i, (z k).2 i) + s, (z k).1)
    have hcomb : ∑ k : κ, w k • p_pt k = (τ, m) := by
      ext
      · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, p_pt, mul_add, Finset.sum_add_distrib,
          ← Finset.sum_mul, hw_sum, one_mul]
        have ht_eq : ∑ k : κ, w k * ∑ i : ι, (z k).2 i = ∑ i : ι, t i := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [Prod.snd_sum, Finset.sum_apply] using congrFun (congrArg Prod.snd hz_comb) i
        rw [ht_eq]; simp [s]
      · have h1 := congrArg Prod.fst hz_comb; simp only [Prod.fst_sum, Prod.smul_fst] at h1
        simpa [Prod.snd_sum, Prod.smul_snd, p_pt] using h1
    rw [← hcomb]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hw_nonneg k) hw_sum fun k _ ↦
      subset_convexHull ℝ _ ⟨(z k).2, hz_mem k, le_add_of_nonneg_right hs_nonneg⟩
end LinkingLemmas

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
private lemma convex_realEpigraph_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Convex ℝ (realEpigraph fun x : E ↦ (‖x‖ : EReal)) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb _
  simp only [mem_realEpigraph_iff, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; nlinarith)
/-- **Sharpness witness for `∀ i, ∃ δ ∈ Δ, δ (idx i) = 1` in `closure_convexHull_auxSetW`.**
On `Fin 2` with `Δ = {0}` and `h_i(x) = ‖x‖`, the closed convex hull of `auxSetW` is strictly
smaller than the relaxed closed-perspective set. -/
theorem exists_closure_convexHull_auxSetW_ne_zero_singleton :
    ∃ (h : Fin 2 → ℝ → EReal) (Δ : Set (Fin 2 → ℝ)),
      (∀ i, TauCeti.IsProper (h i)) ∧ (∀ i, LowerSemicontinuous (h i)) ∧
      (∀ i, Convex ℝ (realEpigraph (h i))) ∧ (∀ i, h i 0 = 0) ∧ Δ ⊆ binaryCube (Fin 2) ∧
      closure (convexHull ℝ (auxSetW id (fun _ : Fin 2 ↦ LinearMap.id)
        (fun _ : Fin 2 ↦ (0 : ℝ →ₗ[ℝ] ℝ)) (fun _ : Fin 2 ↦ (⊥ : PointedCone ℝ ℝ)) h Δ)) ≠
      {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        q.2.2 ∈ convexHull ℝ Δ ∧
          (∀ i, closedPerspective (h i) (q.1 i, q.2.2 i) ≤ (q.2.1 i : EReal)) ∧
          (∀ i, (0 : ℝ →ₗ[ℝ] ℝ) (q.1 i) ∈ (⊥ : PointedCone ℝ ℝ))} := by
  let h : Fin 2 → ℝ → EReal := fun _ x ↦ (‖x‖ : EReal); let Δ : Set (Fin 2 → ℝ) := {0}
  refine ⟨h, Δ, fun _ ↦ TauCeti.isProper_coe _,
    fun _ ↦ (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    fun _ ↦ convex_realEpigraph_norm, fun _ ↦ by simp [h],
    fun δ hδ _ ↦ by rw [mem_singleton_iff.1 hδ]; exact Or.inl rfl, fun heq ↦ ?_⟩
  let v₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (v₀, v₀, 0)
  have hq₀_rhs : q₀ ∈ {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      q.2.2 ∈ convexHull ℝ Δ ∧
        (∀ i, closedPerspective (h i) (q.1 i, q.2.2 i) ≤ (q.2.1 i : EReal)) ∧
        (∀ i, (0 : ℝ →ₗ[ℝ] ℝ) (q.1 i) ∈ (⊥ : PointedCone ℝ ℝ))} := by
    refine ⟨subset_convexHull ℝ Δ (mem_singleton 0), fun i ↦ ?_, fun _ ↦ Submodule.zero_mem _⟩
    change closedPerspective (fun x : ℝ ↦ (‖x‖ : EReal)) (v₀ i, 0) ≤ ((v₀ i : ℝ) : EReal)
    rw [closedPerspective_zero_right, TauCeti.recessionFun_norm, EReal.coe_le_coe_iff]
    fin_cases i <;> simp [v₀]
  have hsub_zero : closure (convexHull ℝ (auxSetW id (fun _ : Fin 2 ↦ LinearMap.id)
      (fun _ : Fin 2 ↦ (0 : ℝ →ₗ[ℝ] ℝ)) (fun _ : Fin 2 ↦ (⊥ : PointedCone ℝ ℝ)) h Δ)) ⊆
      {q | q.1 = 0} := by
    refine closure_minimal (convexHull_min ?_ ?_) (isClosed_eq continuous_fst continuous_const)
    · rintro q ⟨hδ, -, hcomp, -⟩; rw [mem_singleton_iff.1 hδ] at hcomp; ext i; simpa using hcomp i
    · intro p₁ hp₁ p₂ hp₂ a b _ _ _
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst] at hp₁ hp₂ ⊢
      rw [hp₁, hp₂, smul_zero, smul_zero, add_zero]
  have hq₀_zero : q₀.1 = 0 := hsub_zero (heq.symm ▸ hq₀_rhs)
  exact (one_ne_zero (α := ℝ)) (by simpa [q₀, v₀] using congrFun hq₀_zero 0)

/-- **Positive joint-hypothesis witness for
`closure_convexHull_conicMixedBinarySet_of_finiteDimensional` and `closure_convexHull_auxSetW`.**
Over `ι = κ = Fin 2` with binary set `Δ = {0, Pi.single 0 1, Pi.single 1 1}`, nonlinear functions
`h 0 x = x ^ 2` and `h 1 x = ‖x‖`, nontrivial closed nonnegative cones
`C_cone i = {y : ℝ | 0 ≤ y}`, and product perspective cones `K i = epi(h_i⁺) × C_cone i`, all
hypotheses of both theorems hold jointly and yield their exact closed convex hull identities. -/
theorem exists_conicMixedBinary_and_auxSetW_witness :
    ∃ (π₁ C_map : ∀ _ : Fin 2, ℝ →ₗ[ℝ] ℝ) (C_cone : ∀ _ : Fin 2, PointedCone ℝ ℝ)
      (h : Fin 2 → ℝ → EReal) (Δ : Set (Fin 2 → ℝ))
      (K : ∀ _ : Fin 2, PointedCone ℝ ((ℝ × ℝ × ℝ) × ℝ)),
      (∀ i, IsClosed (C_cone i : Set ℝ)) ∧
      (∀ i, (1 : ℝ) ∈ C_cone i ∧ (-1 : ℝ) ∉ C_cone i) ∧
      (∀ i, TauCeti.IsProper (h i)) ∧
      (∀ i, LowerSemicontinuous (h i)) ∧
      (∀ i, Convex ℝ (realEpigraph (h i))) ∧
      (∀ i, h i 0 = 0) ∧
      (∀ i, ¬ IsLinearEReal (h i)) ∧
      (0 : Fin 2 → ℝ) ∈ Δ ∧
      Δ ⊆ binaryCube (Fin 2) ∧
      (∀ i : Fin 2, ∃ δ ∈ Δ, δ i = 1) ∧
      (∀ (i : Fin 2) (α : ℝ × ℝ) (w : ℝ), 0 < w →
        auxMapA π₁ C_map i α + w • auxVecB (fun _ : Fin 2 ↦ ℝ) i ∈ closure (K i : Set _) →
        auxMapA π₁ C_map i α + w • auxVecB (fun _ : Fin 2 ↦ ℝ) i ∈ K i) ∧
      (∀ i : Fin 2, auxVecB (fun _ : Fin 2 ↦ ℝ) i ∈ K i) ∧
      closure (convexHull ℝ (conicMixedBinarySet id (auxMapA π₁ C_map)
        (auxVecB (fun _ : Fin 2 ↦ ℝ)) Δ (fun i ↦ (K i : Set _)))) =
        conicMixedBinarySet id (auxMapA π₁ C_map) (auxVecB (fun _ : Fin 2 ↦ ℝ))
          (convexHull ℝ Δ) (fun i ↦ closure (K i : Set _)) ∧
      closure (convexHull ℝ (auxSetW id π₁ C_map C_cone h Δ)) =
        {q | q.2.2 ∈ convexHull ℝ Δ ∧
          (∀ i, closedPerspective (h i) (π₁ i (q.1 i), q.2.2 i) ≤ (q.2.1 i : EReal)) ∧
          (∀ i, C_map i (q.1 i) ∈ C_cone i)} := by
  let π₁ : ∀ _ : Fin 2, ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.id
  let C_map : ∀ _ : Fin 2, ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.id
  let nonnegCone : PointedCone ℝ ℝ :=
    { carrier := {y : ℝ | 0 ≤ y}
      zero_mem' := show (0 : ℝ) ≤ 0 from le_rfl
      add_mem' := fun {a b} ha hb ↦ show (0 : ℝ) ≤ a + b from add_nonneg ha hb
      smul_mem' := fun c {a} ha ↦ show (0 : ℝ) ≤ c.1 * a from mul_nonneg c.2 ha }
  let C_cone : ∀ _ : Fin 2, PointedCone ℝ ℝ := fun _ ↦ nonnegCone
  let h : Fin 2 → ℝ → EReal :=
    fun i x ↦ if i = 0 then ((x ^ 2 : ℝ) : EReal) else ((‖x‖ : ℝ) : EReal)
  let Δ : Set (Fin 2 → ℝ) := {0, Pi.single 0 1, Pi.single 1 1}
  have hC_closed : ∀ i, IsClosed (C_cone i : Set ℝ) := fun _ ↦
    isClosed_le continuous_const continuous_id
  have hC_nontriv : ∀ i, (1 : ℝ) ∈ C_cone i ∧ (-1 : ℝ) ∉ C_cone i := fun _ ↦
    ⟨by change (0 : ℝ) ≤ 1; norm_num, by change ¬ ((0 : ℝ) ≤ -1); norm_num⟩
  have hh : ∀ i, TauCeti.IsProper (h i) := fun i ↦ by
    fin_cases i
    · exact TauCeti.isProper_coe (fun x : ℝ ↦ x ^ 2)
    · exact TauCeti.isProper_coe (fun x : ℝ ↦ ‖x‖)
  have hlsc : ∀ i, LowerSemicontinuous (h i) := fun i ↦ by
    fin_cases i
    · exact (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
    · exact (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  have hconv : ∀ i, Convex ℝ (realEpigraph (h i)) := fun i ↦ by
    fin_cases i
    · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      have hq₁' : q₁.2 ^ 2 ≤ q₁.1 :=
        EReal.coe_le_coe_iff.1 (by simpa [h] using mem_realEpigraph_iff.1 hq₁)
      have hq₂' : q₂.2 ^ 2 ≤ q₂.1 :=
        EReal.coe_le_coe_iff.1 (by simpa [h] using mem_realEpigraph_iff.1 hq₂)
      suffices (a * q₁.2 + b * q₂.2) ^ 2 ≤ a * q₁.1 + b * q₂.1 by
        simpa [h, mem_realEpigraph_iff] using EReal.coe_le_coe_iff.2 this
      have hdiff : 0 ≤ a * b * (q₁.2 - q₂.2) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hid : (a * q₁.2 + b * q₂.2) ^ 2 + a * b * (q₁.2 - q₂.2) ^ 2 =
          (a + b) * (a * q₁.2 ^ 2 + b * q₂.2 ^ 2) := by ring
      rw [hab, one_mul] at hid
      linarith [mul_le_mul_of_nonneg_left hq₁' ha, mul_le_mul_of_nonneg_left hq₂' hb]
    · exact convex_realEpigraph_norm
  have hh0 : ∀ i, h i 0 = 0 := fun i ↦ by fin_cases i <;> simp [h]
  have hnonlin : ∀ i, ¬ IsLinearEReal (h i) := fun i hlin ↦ by
    obtain ⟨c, hc⟩ := isLinearEReal_iff.1 hlin
    have h1 := hc 1
    have hm1 := hc (-1)
    fin_cases i <;> simp [h] at h1 hm1 <;> norm_cast at h1 hm1 <;> linarith
  have h0_mem : (0 : Fin 2 → ℝ) ∈ Δ := Or.inl rfl
  have hΔ_sub : Δ ⊆ binaryCube (Fin 2) := by
    intro δ hδ k
    rcases hδ with rfl | rfl | rfl
    · exact Or.inl rfl
    · fin_cases k <;> simp
    · fin_cases k <;> simp
  have hΔ : ∀ i : Fin 2, ∃ δ ∈ Δ, δ i = 1 := fun i ↦ by
    fin_cases i
    · exact ⟨Pi.single 0 1, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨Pi.single 1 1, Or.inr (Or.inr rfl), by simp⟩
  let K : ∀ i : Fin 2, PointedCone ℝ ((ℝ × ℝ × ℝ) × ℝ) := fun i ↦
    (zeroPerspectiveCone (h i) (hconv i)).prod (C_cone i)
  have hK_carrier : ∀ i, (K i : Set ((ℝ × ℝ × ℝ) × ℝ)) =
      perspEpigraph (zeroPerspective (h i)) ×ˢ (C_cone i : Set ℝ) := fun i ↦ by
    ext ⟨x, y⟩; simp [K]
  have hK_cl : ∀ i, closure (K i : Set ((ℝ × ℝ × ℝ) × ℝ)) =
      perspEpigraph (closedPerspective (h i)) ×ˢ (C_cone i : Set ℝ) := fun i ↦ by
    rw [hK_carrier i, closure_prod_eq,
      closure_perspEpigraph_zeroPerspective_eq (hh i) (hconv i) (hlsc i), (hC_closed i).closure_eq]
  have hK_pos : ∀ (i : Fin 2) (α : ℝ × ℝ) (w : ℝ), 0 < w →
      auxMapA π₁ C_map i α + w • auxVecB (fun _ : Fin 2 ↦ ℝ) i ∈ closure (K i : Set _) →
      auxMapA π₁ C_map i α + w • auxVecB (fun _ : Fin 2 ↦ ℝ) i ∈ K i := by
    intro i α w hw hmem
    rw [hK_cl i] at hmem
    rw [← SetLike.mem_coe, hK_carrier i]
    refine ⟨?_, by simpa using hmem.2⟩
    have h1 := hmem.1
    simp only [auxMapA_apply, auxVecB_def, Prod.smul_mk, smul_eq_mul, mul_one,
      Prod.mk_add_mk, zero_add, mem_perspEpigraph_iff] at h1 ⊢
    rwa [zeroPerspective_of_pos (h i) hw, ← closedPerspective_of_pos (h i) hw]
  have hB : ∀ i : Fin 2, auxVecB (fun _ : Fin 2 ↦ ℝ) i ∈ K i := fun i ↦ by
    rw [← SetLike.mem_coe, hK_carrier i]
    exact ⟨unit_mem_perspEpigraph_zeroPerspective (hh0 i), (C_cone i).zero_mem⟩
  exact ⟨π₁, C_map, C_cone, h, Δ, K, hC_closed, hC_nontriv, hh, hlsc, hconv, hh0, hnonlin,
    h0_mem, hΔ_sub, hΔ, hK_pos, hB,
    closure_convexHull_conicMixedBinarySet_of_finiteDimensional id (auxMapA π₁ C_map)
      (auxVecB (fun _ : Fin 2 ↦ ℝ)) hΔ_sub K hΔ hK_pos hB,
    closure_convexHull_auxSetW id π₁ C_map C_cone hC_closed hh hlsc hconv hh0 hΔ_sub hΔ⟩
end Witnesses

end Papers.arxiv_2303_18158
end
end
