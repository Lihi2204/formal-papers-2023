module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_15818.SubspaceIntersection

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# $\mathcal{A}$-$C$-Subspaces and Restricted $n.X.I.P.$

Formalization of the first half of Section 2.1 (`main.tex` lines 233–353) of Das and Paul
(`arXiv:2311.15818v2`): Theorems 2.1–2.3 (`\label{T10}`, `\label{T8}`, `\label{T12}`),
Lemma 2.4 (`\label{T7}`), Corollary 2.5 (`\label{C2}`), and Theorem 2.6 (`\label{T13}`).

## Main declarations

* `theorem_2_1`, `theorem_2_2`, `theorem_2_3`
* `lemma_2_4`, `corollary_2_5`, `theorem_2_6`

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 2.1:
  - Theorem 2.1 (`\label{T10}`, lines 236–252): `theorem_2_1`.
  - Theorem 2.2 (`\label{T8}`, lines 256–271): `theorem_2_2`.
  - Theorem 2.3 (`\label{T12}`, lines 275–283): `theorem_2_3`.
  - Lemma 2.4 (`\label{T7}`, lines 287–333): `lemma_2_4`.
  - Corollary 2.5 (`\label{C2}`, lines 335–340): `corollary_2_5`.
  - Theorem 2.6 (`\label{T13}`, lines 344–352): `theorem_2_6`.
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

section Section21

/-! ### Private Helpers -/

private lemma exists_unit_norm_ge_sub_dual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : StrongDual ℝ Y) {η : ℝ} (hη : 0 < η) :
    ∃ u : Y, ‖u‖ ≤ 1 ∧ ‖g‖ - η ≤ g u := by
  by_cases hg : ‖g‖ ≤ η
  · exact ⟨0, by simp, by rw [map_zero]; linarith⟩
  · push Not at hg
    have hex : ∃ x : Y, ¬ (‖g x‖ ≤ (‖g‖ - η) * ‖x‖) := by
      by_contra hall; push Not at hall
      linarith [ContinuousLinearMap.opNorm_le_bound g (by linarith) hall]
    obtain ⟨x, hx⟩ := hex; push Not at hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hx
    let sgn : ℝ := if 0 ≤ g x then 1 else -1
    let u : Y := (sgn * ‖x‖⁻¹) • x
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
      have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      rw [hsgn, one_mul, inv_mul_cancel₀ hx_pos.ne']
    have hgu : g u = |g x| * ‖x‖⁻¹ := by
      rw [map_smul, smul_eq_mul]; dsimp only [sgn]
      split_ifs with hgx
      · rw [abs_of_nonneg hgx]; ring
      · push Not at hgx; rw [abs_of_neg hgx]; ring
    exact ⟨u, hu_norm, by rw [hgu, le_mul_inv_iff₀ hx_pos]; exact hx.le⟩

private lemma mem_nonemptyClosedBoundedSubsets_of_mem_standard {Y : Type*} [MetricSpace Y]
    {𝒜 : Set (Set Y)}
    (h𝒜 : 𝒜 ∈ ({nonemptyFiniteSubsets Y, nonemptyCompactSubsets Y,
      nonemptyClosedBoundedSubsets Y} : Set (Set (Set Y))))
    {F : Set Y} (hF : F ∈ 𝒜) :
    F.Nonempty ∧ IsClosed F ∧ Bornology.IsBounded F := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h𝒜
  rcases h𝒜 with rfl | rfl | rfl
  · exact mem_nonemptyClosedBoundedSubsets_iff.mp
      (nonemptyCompactSubsets_subset_nonemptyClosedBoundedSubsets
        (nonemptyFiniteSubsets_subset_nonemptyCompactSubsets hF))
  · exact mem_nonemptyClosedBoundedSubsets_iff.mp
      (nonemptyCompactSubsets_subset_nonemptyClosedBoundedSubsets hF)
  · exact mem_nonemptyClosedBoundedSubsets_iff.mp hF

private noncomputable def invDistWeight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} {F : Set Y} (hF_ne : F.Nonempty) (hF'_closed : IsClosed (Subtype.val '' F))
    {x : X} (hxY : x ∉ (Y : Set X)) :
    lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ :=
  ⟨fun t : (Subtype.val '' F) ↦ ‖x - (t : X)‖⁻¹, by
    have hx_not : x ∉ (Subtype.val '' F : Set X) := by rintro ⟨y, _, rfl⟩; exact hxY y.2
    have hc : 0 < Metric.infDist x (Subtype.val '' F : Set X) :=
      (hF'_closed.notMem_iff_infDist_pos (hF_ne.image _)).mp hx_not
    refine memℓp_infty ⟨(Metric.infDist x (Subtype.val '' F : Set X))⁻¹, ?_⟩
    rintro _ ⟨t, rfl⟩; dsimp only
    have hle : Metric.infDist x (Subtype.val '' F : Set X) ≤ ‖x - (t : X)‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem t.2
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hc.trans_le hle))]
    exact inv_anti₀ hc hle⟩

private lemma invDistWeight_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} {F : Set Y} (hF_ne : F.Nonempty) (hF'_closed : IsClosed (Subtype.val '' F))
    {x : X} (hxY : x ∉ (Y : Set X)) (t : (Subtype.val '' F)) :
    0 < invDistWeight hF_ne hF'_closed hxY t := by
  have hx_not : x ∉ (Subtype.val '' F : Set X) := by rintro ⟨y, _, rfl⟩; exact hxY y.2
  exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx_not (h ▸ t.2)))

private lemma restrictedCenter_of_domination {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} {F : Set Y} (hF'_bdd : Bornology.IsBounded (Subtype.val '' F : Set X))
    {f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ} (hf_mono : IsMonotoneRadiusFun f)
    (hrad : restrictedRadius (Y : Set X) (Subtype.val '' F) f =
      restrictedRadius (Set.univ : Set X) (Subtype.val '' F) f)
    {x : X} (hx : x ∈ restrictedCenters (Set.univ : Set X) (Subtype.val '' F) f)
    {y : Y} (hy : ∀ a : F, ‖(y : X) - (a.1 : X)‖ ≤ ‖x - (a.1 : X)‖) :
    (y : X) ∈ restrictedCenters (Y : Set X) (Subtype.val '' F) f := by
  rw [restrictedCenters_def, Set.mem_ofPred_eq] at hx ⊢
  have hmono_le : radiusFun (Subtype.val '' F) f (y : X) ≤
      radiusFun (Subtype.val '' F) f x := by
    refine (isMonotoneRadiusFun_def.mp hf_mono) (distProfile_nonneg _ _) fun t ↦ ?_
    rcases t.2 with ⟨a, haF, hta⟩
    rw [distProfile_apply hF'_bdd, distProfile_apply hF'_bdd, ← hta]
    exact hy ⟨a, haF⟩
  have hbdd_Y := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Y : Set X) hf_mono
  exact ⟨y.2, le_antisymm (hmono_le.trans (hx.2.trans hrad.symm).le)
    (restrictedRadius_le_radiusFun hbdd_Y y.2)⟩

private lemma dual_sep_closedBall_of_disjoint {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L₁ : Set Y} (hL₁_conv : Convex ℝ L₁) (y₀ : Y) {ρ : ℝ} (hρ : 0 < ρ)
    (hdisj : L₁ ∩ Metric.closedBall y₀ ρ = ∅) :
    ∃ g : StrongDual ℝ Y, ‖g‖ ≤ ρ⁻¹ ∧ ∀ y ∈ L₁, 1 ≤ g (y - y₀) := by
  let K₁ : Set Y := (fun y : Y ↦ y - y₀) '' L₁
  have hK₁_conv : Convex ℝ K₁ := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ α β hα hβ hαβ
    refine ⟨α • y₁ + β • y₂, hL₁_conv hy₁ hy₂ hα hβ hαβ, ?_⟩
    calc (α • y₁ + β • y₂) - y₀ = (α • y₁ + β • y₂) - (α + β) • y₀ := by rw [hαβ, one_smul]
      _ = α • (y₁ - y₀) + β • (y₂ - y₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hdisj_UK : Disjoint (Metric.ball (0 : Y) ρ) K₁ := by
    rw [Set.disjoint_left]; rintro _ hxU ⟨y, hyL₁, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hxU
    exact Set.notMem_empty y
      (hdisj ▸ ⟨hyL₁, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hxU.le⟩)
  obtain ⟨φ, c, hφU, hφK⟩ :=
    geometric_hahn_banach_open (convex_ball 0 ρ) Metric.isOpen_ball hK₁_conv hdisj_UK
  have hc_pos : 0 < c := by simpa using hφU 0 (Metric.mem_ball_self hρ)
  let g : StrongDual ℝ Y := c⁻¹ • φ
  have hg_ball : ∀ x ∈ Metric.closedBall (0 : Y) ρ, g x ≤ 1 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
    let seq : ℕ → Y := fun m ↦ ((m : ℝ) / (m + 1 : ℝ)) • x
    have hseq_lt : ∀ m : ℕ, g (seq m) ≤ 1 := fun m ↦ by
      have hm_mem : seq m ∈ Metric.ball (0 : Y) ρ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have hlt1 : (m : ℝ) / (m + 1 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
        by_cases hx0 : ‖x‖ = 0
        · simp [hx0, hρ]
        · exact (mul_lt_mul_of_pos_right hlt1
            (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0))).trans_le (by simpa using hx)
      change c⁻¹ * φ (seq m) ≤ 1; rw [← inv_mul_cancel₀ hc_pos.ne']
      exact mul_le_mul_of_nonneg_left (hφU _ hm_mem).le (inv_nonneg.mpr hc_pos.le)
    have htend : Tendsto seq atTop (nhds x) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / (m + 1 : ℝ)) atTop (nhds 1) := by
        simp_rw [show ∀ m : ℕ, (m : ℝ) / (m + 1 : ℝ) = 1 - 1 / (m + 1 : ℝ) by
          intro m; field_simp; ring]
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h1.smul_const x
    exact le_of_tendsto ((g.continuous.tendsto x).comp htend) (Eventually.of_forall hseq_lt)
  refine ⟨g, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hρ.le) fun u ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let v : Y := (ρ / ‖u‖) • u
      have hv_norm : ‖v‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hu_pos),
          div_mul_cancel₀ _ hu_pos.ne']
      have hgv : (ρ / ‖u‖) * g u ≤ 1 := by
        simpa [v, map_smul, smul_eq_mul] using
          hg_ball v (by rw [Metric.mem_closedBall, dist_zero_right, hv_norm])
      have hgneg : (ρ / ‖u‖) * (-g u) ≤ 1 := by
        simpa [v, map_neg, map_smul, smul_eq_mul] using
          hg_ball (-v) (by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hv_norm])
      rw [div_mul_eq_mul_div, div_le_iff₀ hu_pos, one_mul] at hgv hgneg
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by rw [neg_le, le_inv_mul_iff₀ hρ]; linarith, by rw [le_inv_mul_iff₀ hρ]; linarith⟩
  · have hle := hφK (y - y₀) ⟨y, hy, rfl⟩
    change 1 ≤ c⁻¹ * φ (y - y₀); rw [← inv_mul_cancel₀ hc_pos.ne']
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)

/-! ### Theorem 2.1 (`\label{T10}`) -/

/-- Theorem 2.1 (`\label{T10}`): If `Y` has `n.X.I.P.` in `X` and `f : ℝ^n_{≥ 0} → ℝ` is continuous
and monotone, then `rad_Y^f(a) = rad_X^f(a)` for every `n`-tuple `a : Fin n → Y`. -/
theorem theorem_2_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} {n : ℕ} (hNXIP : HasNXIP X Y n) (a : Fin n → Y)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_mono : ∀ u v : Fin n → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → f u ≤ f v) :
    sInf ((fun x : X ↦ f (fun i ↦ ‖x - (a i : X)‖)) '' (Y : Set X)) =
      sInf ((fun x : X ↦ f (fun i ↦ ‖x - (a i : X)‖)) '' (Set.univ : Set X)) := by
  let S : X → ℝ := fun x ↦ f (fun i ↦ ‖x - (a i : X)‖)
  have hbdd_univ : BddBelow (S '' (Set.univ : Set X)) :=
    ⟨f 0, by rintro _ ⟨x, _, rfl⟩; exact hf_mono 0 _ (fun _ ↦ le_rfl) (fun _ ↦ norm_nonneg _)⟩
  have hbdd_Y : BddBelow (S '' (Y : Set X)) := hbdd_univ.mono (Set.image_mono (Set.subset_univ _))
  refine le_antisymm ?_ (csInf_le_csInf hbdd_univ ⟨S 0, ⟨0, Y.zero_mem, rfl⟩⟩
    (Set.image_mono (Set.subset_univ _)))
  refine le_csInf ⟨S 0, ⟨0, Set.mem_univ 0, rfl⟩⟩ ?_
  rintro _ ⟨x, _, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t₀ : Fin n → ℝ := fun i ↦ ‖x - (a i : X)‖
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := t₀)) ε hε
  let δ : ℝ := δ₁ / 2
  have hδ : 0 < δ := half_pos hδ₁
  let r : Fin n → ℝ := fun i ↦ ‖x - (a i : X)‖ + δ / 2
  have hr : ∀ i, 0 < r i := fun i ↦ by have := norm_nonneg (x - (a i : X)); dsimp only [r]; linarith
  obtain ⟨y, hy⟩ := hNXIP a r hr ⟨x, Set.mem_iInter.mpr fun i ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only [r]; linarith⟩ (δ / 2) (half_pos hδ)
  rw [Set.mem_iInter] at hy
  let t : Fin n → ℝ := fun i ↦ ‖x - (a i : X)‖ + δ
  have hdist : dist t t₀ < δ₁ := (dist_pi_lt_iff hδ₁).mpr fun i ↦ by
    rw [Real.dist_eq, show t i - t₀ i = δ by dsimp only [t, t₀]; ring, abs_of_pos hδ]
    exact half_lt_self hδ₁
  have hft_le : f t ≤ f t₀ + ε := by
    have habs := hcont hdist; rw [Real.dist_eq, abs_lt] at habs; linarith
  have hfy_le : S y ≤ f t := hf_mono _ t (fun _ ↦ norm_nonneg _) fun i ↦ by
    have hi := hy i; rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at hi
    dsimp only [r, t] at hi ⊢; linarith
  exact (csInf_le hbdd_Y ⟨(y : X), y.2, rfl⟩).trans (hfy_le.trans hft_le)

/-! ### Theorems 2.2 and 2.3 (`\label{T8}`, `\label{T12}`) -/

/-- Theorem 2.2 (`\label{T8}`): TFAE for `F` in `ℱ(Y)`, `𝒦(Y)`, or `ℬ(Y)` when
`rad_Y^f(F) = rad_X^f(F)` and `X` admits `f`-centers for `F` for all continuous monotone `f`. -/
theorem theorem_2_2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} (hY : IsClosed (Y : Set X)) {𝒜 : Set (Set Y)}
    (h𝒜 : 𝒜 ∈ ({nonemptyFiniteSubsets Y, nonemptyCompactSubsets Y,
      nonemptyClosedBoundedSubsets Y} : Set (Set (Set Y))))
    {F : Set Y} (hF : F ∈ 𝒜)
    (hradius : ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
      Continuous f → IsMonotoneRadiusFun f →
      restrictedRadius (Y : Set X) (Subtype.val '' F) f =
        restrictedRadius (Set.univ : Set X) (Subtype.val '' F) f)
    (hcentX : ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
      Continuous f → IsMonotoneRadiusFun f →
      (restrictedCenters (Set.univ : Set X) (Subtype.val '' F) f).Nonempty) :
    [∀ r : F → ℝ, (∀ y : F, 0 < r y) →
        (⋂ y : F, Metric.closedBall (y.1 : X) (r y)).Nonempty →
        (⋂ y : F, Metric.closedBall y.1 (r y)).Nonempty,
     ∀ ρ : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤, (∀ t, 0 < ρ t) →
        (restrictedWeightedCenters (Y : Set X) ρ).Nonempty,
     ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
        Continuous f → IsMonotoneRadiusFun f →
        (restrictedCenters (Y : Set X) (Subtype.val '' F) f).Nonempty].TFAE := by
  obtain ⟨hF_ne, hF_closed, hF_bdd⟩ := mem_nonemptyClosedBoundedSubsets_of_mem_standard h𝒜 hF
  let F' : Set X := Subtype.val '' F
  have hF'_ne : F'.Nonempty := hF_ne.image _
  have hF'_closed : IsClosed F' := hY.isClosedEmbedding_subtypeVal.isClosedMap F hF_closed
  have hF'_bdd : Bornology.IsBounded F' := isometry_subtype_coe.lipschitzWith.isBounded_image hF_bdd
  tfae_have 1 → 3 := by
    intro h1 f hf_cont hf_mono
    obtain ⟨x, hx⟩ := hcentX f hf_cont hf_mono
    by_cases hxY : x ∈ (Y : Set X)
    · exact ⟨x, restrictedCenter_of_domination hF'_bdd hf_mono (hradius f hf_cont hf_mono) hx
        (y := ⟨x, hxY⟩) fun _ ↦ le_rfl⟩
    · have hr_pos : ∀ y : F, 0 < ‖x - (y.1 : X)‖ := fun y ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hxY (heq ▸ y.1.2))
      obtain ⟨y₀, hy₀⟩ := h1 (fun y : F ↦ ‖x - (y.1 : X)‖) hr_pos
        ⟨x, Set.mem_iInter.mpr fun y ↦ by rw [Metric.mem_closedBall, dist_eq_norm]⟩
      rw [Set.mem_iInter] at hy₀
      exact ⟨(y₀ : X), restrictedCenter_of_domination hF'_bdd hf_mono (hradius f hf_cont hf_mono) hx
        fun a ↦ by simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hy₀ a⟩
  tfae_have 3 → 2 := fun h3 ρ hρ ↦
    h3 (weightedSupFun F' ρ) (continuous_weightedSupFun ρ)
      (isMonotoneRadiusFun_weightedSupFun fun t ↦ (hρ t).le)
  tfae_have 2 → 1 := by
    intro h2 r hr ⟨x, hx⟩
    rw [Set.mem_iInter] at hx
    by_cases hxY : x ∈ (Y : Set X)
    · exact ⟨⟨x, hxY⟩, Set.mem_iInter.mpr fun y ↦ by
        simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hx y⟩
    · let ρ := invDistWeight hF_ne hF'_closed hxY
      have hρ : ∀ t : F', 0 < ρ t := invDistWeight_pos hF_ne hF'_closed hxY
      have hwx : weightedRadius ρ x ≤ 1 := by
        rw [weightedRadius_le_iff hF'_ne hF'_bdd]
        rintro ⟨_, ⟨y, hyF, rfl⟩⟩
        have hxi : ‖x - (y.1 : X)‖ ≤ r ⟨y, hyF⟩ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hx ⟨y, hyF⟩
        calc ρ ⟨(y.1 : X), ⟨y, hyF, rfl⟩⟩ * ‖x - (y.1 : X)‖
            = ‖x - (y.1 : X)‖⁻¹ * ‖x - (y.1 : X)‖ := rfl
          _ ≤ 1 := inv_mul_le_one
      obtain ⟨y₀, hy₀Y, hy₀_eq⟩ := h2 ρ hρ
      have hwy₀ : weightedRadius ρ y₀ ≤ 1 := by
        change radiusFun (Subtype.val '' F) (weightedSupFun (Subtype.val '' F) ρ) y₀ ≤ 1
        rw [hy₀_eq, hradius (weightedSupFun F' ρ) (continuous_weightedSupFun ρ)
            (isMonotoneRadiusFun_weightedSupFun fun t ↦ (hρ t).le)]
        have hbdd_univ := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Set.univ : Set X)
          (isMonotoneRadiusFun_weightedSupFun fun t ↦ (hρ t).le)
        exact (restrictedRadius_le_radiusFun hbdd_univ (Set.mem_univ x)).trans hwx
      rw [weightedRadius_le_one_iff hF'_ne hF'_bdd hρ, Set.mem_iInter] at hwy₀
      refine ⟨⟨y₀, hy₀Y⟩, Set.mem_iInter.mpr fun y ↦ ?_⟩
      have hmem := hwy₀ ⟨(y.1 : X), ⟨y.1, y.2, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      have hinv_le : (ρ ⟨(y.1 : X), ⟨y.1, y.2, rfl⟩⟩)⁻¹ ≤ r y := by
        change (‖x - (y.1 : X)‖⁻¹)⁻¹ ≤ r y; rw [inv_inv]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx y
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      exact hmem.trans hinv_le
  tfae_finish

/-- Theorem 2.3 (`\label{T12}`): TFAE for `𝒜 ∈ {ℱ(Y), 𝒦(Y), ℬ(Y)}` relating `𝒜`-`C`-subspaces,
`wrcp`, and `Cent_Y^f(F) = Cent_X^f(F) ∩ Y ≠ ∅`. -/
theorem theorem_2_3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} (hY : IsClosed (Y : Set X)) {𝒜 : Set (Set Y)}
    (h𝒜 : 𝒜 ∈ ({nonemptyFiniteSubsets Y, nonemptyCompactSubsets Y,
      nonemptyClosedBoundedSubsets Y} : Set (Set (Set Y))))
    (hradius : ∀ F ∈ 𝒜, ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
      Continuous f → IsMonotoneRadiusFun f →
      restrictedRadius (Y : Set X) (Subtype.val '' F) f =
        restrictedRadius (Set.univ : Set X) (Subtype.val '' F) f)
    (hcentX : ∀ F ∈ 𝒜, ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
      Continuous f → IsMonotoneRadiusFun f →
      (restrictedCenters (Set.univ : Set X) (Subtype.val '' F) f).Nonempty) :
    [IsACSubspace X Y 𝒜,
     HasRestrictedWeightedChebyshevProp (Y : Set X) (Set.image Subtype.val '' 𝒜),
     ∀ F ∈ 𝒜, ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
       Continuous f → IsMonotoneRadiusFun f →
       restrictedCenters (Y : Set X) (Subtype.val '' F) f =
         restrictedCenters (Set.univ : Set X) (Subtype.val '' F) f ∩ (Y : Set X) ∧
         (restrictedCenters (Y : Set X) (Subtype.val '' F) f).Nonempty].TFAE := by
  tfae_have 1 → 3 := by
    intro hAC F hF f hf_cont hf_mono
    refine ⟨?_, ?_⟩
    · ext y
      simp only [restrictedCenters_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ,
        true_and, hradius F hF f hf_cont hf_mono, and_comm]
    · obtain ⟨_, _, hF_bdd⟩ := mem_nonemptyClosedBoundedSubsets_of_mem_standard h𝒜 hF
      have hF'_bdd : Bornology.IsBounded (Subtype.val '' F : Set X) :=
        isometry_subtype_coe.lipschitzWith.isBounded_image hF_bdd
      obtain ⟨x, hx⟩ := hcentX F hF f hf_cont hf_mono
      obtain ⟨y, hy⟩ := hAC x F hF
      exact ⟨(y : X), restrictedCenter_of_domination hF'_bdd hf_mono
        (hradius F hF f hf_cont hf_mono) hx hy⟩
  tfae_have 3 → 2 := by
    rintro h3 _ ⟨F, hF, rfl⟩ ρ hρ
    exact (h3 F hF (weightedSupFun (Subtype.val '' F) ρ) (continuous_weightedSupFun ρ)
      (isMonotoneRadiusFun_weightedSupFun hρ)).2
  tfae_have 2 → 1 := by
    intro h2 x F hF
    by_cases hxY : x ∈ (Y : Set X)
    · exact ⟨⟨x, hxY⟩, fun _ ↦ le_rfl⟩
    · have hr_pos : ∀ a : F, 0 < ‖x - (a.1 : X)‖ := fun a ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hxY (heq ▸ a.1.2))
      have h2F : ∀ ρ : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤, (∀ t, 0 < ρ t) →
          (restrictedWeightedCenters (Y : Set X) ρ).Nonempty := fun ρ hρ ↦
        h2 (Subtype.val '' F) ⟨F, hF, rfl⟩ ρ fun t ↦ (hρ t).le
      have h21 := (theorem_2_2 hY h𝒜 hF (hradius F hF) (hcentX F hF)).out 2 1
      obtain ⟨y₀, hy₀⟩ := h21.mp h2F
        (fun a : F ↦ ‖x - (a.1 : X)‖) hr_pos
        ⟨x, Set.mem_iInter.mpr fun a ↦ by rw [Metric.mem_closedBall, dist_eq_norm]⟩
      rw [Set.mem_iInter] at hy₀
      exact ⟨y₀, fun a ↦ by
        simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hy₀ a⟩
  tfae_finish

/-! ### Lemma 2.4 (`\label{T7}`), Corollary 2.5 (`\label{C2}`), and Theorem 2.6 (`\label{T13}`) -/

/-- Lemma 2.4 (`\label{T7}`): If `Y` has restricted `n.X.I.P.` in `X`, then `Y` has `n.X.I.P.`
in `X` (inductive Hahn–Banach ball enlargement). -/
theorem lemma_2_4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} {n : ℕ} (hR : HasRestrictedNXIP X Y n) :
    HasNXIP X Y n := by
  intro a r hr hx ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, Set.mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn_pos.ne'⟩
    by_contra hempty
    let R : ℝ := Finset.univ.sup' Finset.univ_nonempty r + ε / 2 + 1
    let s : ℝ := R - ε / 2
    have hs_gt : ∀ i : Fin n, r i < s := fun i ↦ by
      have hle := Finset.le_sup' r (Finset.mem_univ i); dsimp only [s, R]; linarith
    have hs_pos : 0 < s := (hr 0).trans (hs_gt 0)
    have hind : ∀ k : ℕ, k ≤ n → ∃ w : Fin n → Y,
        (∀ i : Fin n, i.1 < k →
          Metric.closedBall (a i : X) (r i) ⊆ Metric.closedBall (w i : X) s) ∧
        ((⋂ (i : Fin n) (_ : i.1 < k), Metric.closedBall (w i) R) ∩
          (⋂ (i : Fin n) (_ : k ≤ i.1), Metric.closedBall (a i) (r i + ε))) = ∅ := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨a, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
        ext y
        simp only [Nat.not_lt_zero, Set.iInter_of_empty, Set.iInter_univ, Set.univ_inter,
          Nat.zero_le, Set.iInter_true, Set.mem_empty_iff_false, iff_false]
        exact fun hy ↦ hempty ⟨y, hy⟩
      | succ k ih =>
        intro hk1
        obtain ⟨w, hw_sub, hw_disj⟩ := ih (Nat.le_of_succ_le hk1)
        let j : Fin n := ⟨k, hk1⟩
        let L₁ : Set Y :=
          (⋂ (i : Fin n) (_ : i.1 < k), Metric.closedBall (w i) R) ∩
          (⋂ (i : Fin n) (_ : k + 1 ≤ i.1), Metric.closedBall (a i) (r i + ε))
        have hL₁_disj : L₁ ∩ Metric.closedBall (a j) (r j + ε) = ∅ := by
          ext y; rw [← hw_disj]; simp only [L₁, j, Set.mem_inter_iff, Set.mem_iInter]
          refine ⟨fun ⟨⟨h1, h2⟩, hj⟩ ↦ ⟨h1, fun i hi ↦ ?_⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i hi ↦ ?_⟩, ?_⟩⟩
          · rcases Nat.eq_or_lt_of_le hi with heq | hlt
            · exact (Fin.ext heq.symm : i = j) ▸ hj
            · exact h2 i hlt
          · exact h2 i (Nat.le_of_succ_le hi)
          · exact h2 ⟨k, hk1⟩ le_rfl
        have hstep (w_j : Y)
            (hsub_j : Metric.closedBall (a j : X) (r j) ⊆ Metric.closedBall (w_j : X) s)
            (hdisj_j : L₁ ∩ Metric.closedBall w_j R = ∅) :
            ∃ w' : Fin n → Y,
              (∀ i : Fin n, i.1 < k + 1 →
                Metric.closedBall (a i : X) (r i) ⊆ Metric.closedBall (w' i : X) s) ∧
              ((⋂ (i : Fin n) (_ : i.1 < k + 1), Metric.closedBall (w' i) R) ∩
                (⋂ (i : Fin n) (_ : k + 1 ≤ i.1), Metric.closedBall (a i) (r i + ε))) = ∅ := by
          refine ⟨Function.update w j w_j, fun i hi ↦ ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · rw [Function.update_of_ne (fun h ↦ hlt.ne (congrArg Fin.val h))]; exact hw_sub i hlt
            · have hij : i = j := Fin.ext heq; subst hij; rw [Function.update_self]; exact hsub_j
          · rw [Set.eq_empty_iff_forall_notMem] at hdisj_j ⊢
            intro y ⟨h_lt, h_ge⟩
            rw [Set.mem_iInter] at h_lt
            have hy_j : y ∈ Metric.closedBall w_j R := by
              have h0 := Set.mem_iInter.mp (h_lt ⟨k, hk1⟩) (Nat.lt_succ_self k)
              rwa [Function.update_self] at h0
            have hy_L₁ : y ∈ L₁ := ⟨Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hi ↦ by
              have h0 := Set.mem_iInter.mp (h_lt i) (Nat.lt_succ_of_lt hi)
              rwa [Function.update_of_ne (fun h ↦ hi.ne (congrArg Fin.val h))] at h0, h_ge⟩
            exact hdisj_j y ⟨hy_L₁, hy_j⟩
        rcases L₁.eq_empty_or_nonempty with hL₁_emp | hL₁_ne
        · refine hstep (a j) (fun x hx ↦ ?_) (by rw [hL₁_emp, Set.empty_inter])
          rw [Metric.mem_closedBall] at hx ⊢; exact hx.trans (hs_gt j).le
        · have hL₁_conv : Convex ℝ L₁ :=
            (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _).inter
              (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _)
          obtain ⟨g, hg_norm, hg_K⟩ :=
            dual_sep_closedBall_of_disjoint hL₁_conv (a j) (by linarith [hr j]) hL₁_disj
          let d : ℝ := s - r j
          have hd : 0 < d := sub_pos.mpr (hs_gt j)
          let gap : ℝ := 1 - (r j + ε / 2) / (r j + ε)
          have hgap : 0 < gap := by
            dsimp only [gap]; rw [sub_pos, div_lt_one (by linarith [hr j])]; linarith
          let δ : ℝ := gap / (2 * d)
          have hδ : 0 < δ := div_pos hgap (by positivity)
          obtain ⟨z, hz_norm, hgz_neg⟩ := exists_unit_norm_ge_sub_dual (-g) hδ
          have hgz : g z ≤ -‖g‖ + δ := by
            rw [neg_apply, norm_neg] at hgz_neg; linarith
          let w_j : Y := a j + d • z
          refine hstep w_j (fun x hxB ↦ ?_) ?_
          · rw [Metric.mem_closedBall, dist_eq_norm] at hxB ⊢
            have hdiff : x - (w_j : X) = (x - (a j : X)) - d • (z : X) := by
              dsimp only [w_j]; push_cast; abel
            calc ‖x - (w_j : X)‖ ≤ ‖x - (a j : X)‖ + ‖d • (z : X)‖ := hdiff ▸ norm_sub_le _ _
              _ = ‖x - (a j : X)‖ + d * ‖z‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]; rfl
              _ ≤ r j + d * 1 := add_le_add hxB (mul_le_mul_of_nonneg_left hz_norm hd.le)
              _ = s := by dsimp only [d]; ring
          · rw [Set.eq_empty_iff_forall_notMem]
            intro y ⟨hyL₁, hyB⟩
            rw [Metric.mem_closedBall, dist_eq_norm] at hyB
            have hy_diff : y - a j = (y - w_j) + d • z := by dsimp only [w_j]; abel
            have h1 : g (y - a j) ≤ ‖g‖ * R + d * (-‖g‖ + δ) := by
              rw [hy_diff, map_add, map_smul, smul_eq_mul]
              exact add_le_add
                ((Real.le_norm_self _).trans ((g.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left hyB (norm_nonneg _))))
                (mul_le_mul_of_nonneg_left hgz hd.le)
            have h2 : ‖g‖ * R + d * (-‖g‖ + δ) = ‖g‖ * (r j + ε / 2) + d * δ := by
              dsimp only [d, s]; ring
            have h3 : ‖g‖ * (r j + ε / 2) ≤ (r j + ε / 2) / (r j + ε) := by
              rw [div_eq_inv_mul (r j + ε / 2) (r j + ε)]
              exact mul_le_mul_of_nonneg_right hg_norm (show 0 ≤ r j + ε / 2 by linarith [hr j])
            have h4 : d * δ = gap / 2 := by dsimp only [δ]; field_simp [hd.ne']
            linarith [hg_K y hyL₁]
    obtain ⟨w, hw_sub, hw_empty⟩ := hind n le_rfl
    obtain ⟨x, hx⟩ := hx
    rw [Set.mem_iInter] at hx
    obtain ⟨y, hy⟩ := hR w s hs_pos
      ⟨x, Set.mem_iInter.mpr fun i ↦ hw_sub i i.2 (hx i)⟩ (ε / 2) (half_pos hε)
    rw [Set.mem_iInter] at hy
    have hy_in : y ∈ (⋂ (i : Fin n) (_ : i.1 < n), Metric.closedBall (w i) R) ∩
        (⋂ (i : Fin n) (_ : n ≤ i.1), Metric.closedBall (a i) (r i + ε)) := by
      refine ⟨Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun _ ↦ ?_,
        Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hi ↦ (not_lt.mpr hi i.2).elim⟩
      have hi := hy i; have hs_eq : s + ε / 2 = R := by dsimp only [s]; ring
      rwa [hs_eq] at hi
    rw [hw_empty] at hy_in
    exact hy_in

/-- Corollary 2.5 (`\label{C2}`): If `rad_Y(F) = rad_X(F)` for every nonempty finite subset `F` of
`Y`, then `Y` has `n.X.I.P.` in `X` for every `n : ℕ`. -/
theorem corollary_2_5 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} (hrad : HasEqualRestrictedChebyshevRadius X Y) (n : ℕ) :
    HasNXIP X Y n := by
  refine lemma_2_4 fun a r hr ⟨x, hx⟩ ε hε ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, Set.mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn_pos.ne'⟩
    rw [Set.mem_iInter] at hx
    let F : Set X := Set.range fun i : Fin n ↦ (a i : X)
    have hF_ne : F.Nonempty := Set.range_nonempty _
    have hF_fin : F.Finite := Set.finite_range _
    have hFY : F ⊆ (Y : Set X) := by rintro _ ⟨i, rfl⟩; exact (a i).2
    have hcx : chebyshevRadius x F ≤ r := by
      rw [chebyshevRadius_le_iff hF_ne hF_fin.isBounded]
      rintro ⟨_, ⟨i, rfl⟩⟩; simpa [Metric.mem_closedBall, dist_eq_norm] using hx i
    have hrad_le : restrictedChebyshevRadius (Y : Set X) F ≤ r := by
      rw [hrad F (mem_nonemptyFiniteSubsets_iff.mpr ⟨hF_ne, hF_fin⟩) hFY,
        restrictedChebyshevRadius_def]
      have hbdd := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Set.univ : Set X)
        (isMonotoneRadiusFun_weightedSupFun (ρ := unitWeight F) fun _ ↦ by simp)
      exact (restrictedRadius_le_radiusFun hbdd (Set.mem_univ x)).trans hcx
    have hlt : restrictedChebyshevRadius (Y : Set X) F < r + ε := by linarith
    rw [restrictedChebyshevRadius_def, restrictedRadius_def] at hlt
    obtain ⟨_, ⟨y, hyY, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt
      (Set.Nonempty.image _ ⟨0, Y.zero_mem⟩) hlt
    have hcy : chebyshevRadius y F ≤ r + ε := hy_lt.le
    rw [chebyshevRadius_le_iff hF_ne hF_fin.isBounded] at hcy
    refine ⟨⟨y, hyY⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
    exact hcy ⟨(a i : X), Set.mem_range_self i⟩

/-- Theorem 2.6 (`\label{T13}`): Four-way equivalence answering Problem 1.1 (`\label{Q1}`):
`∀ n, HasNXIP X Y n`, `∀ n, HasRestrictedNXIP X Y n`, `HasEqualRestrictedChebyshevRadius X Y`, and
`rad_Y^f(F) = rad_X^f(F)` for all `F ∈ ℱ(Y)` and continuous monotone `f`. -/
theorem theorem_2_6 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) :
    [∀ n : ℕ, HasNXIP X Y n,
     ∀ n : ℕ, HasRestrictedNXIP X Y n,
     HasEqualRestrictedChebyshevRadius X Y,
     ∀ F ∈ nonemptyFiniteSubsets Y,
       ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
         Continuous f → IsMonotoneRadiusFun f →
         restrictedRadius (Y : Set X) (Subtype.val '' F) f =
           restrictedRadius (Set.univ : Set X) (Subtype.val '' F) f].TFAE := by
  tfae_have 1 → 2 := fun h1 n a r hr hx ε hε ↦ h1 n a (fun _ ↦ r) (fun _ ↦ hr) hx ε hε
  tfae_have 2 → 1 := fun h2 n ↦ lemma_2_4 (h2 n)
  tfae_have 1 → 4 := by
    intro h1 F hF f hf_cont hf_mono
    obtain ⟨_, hF_fin⟩ := mem_nonemptyFiniteSubsets_iff.mp hF
    let F' : Set X := Subtype.val '' F
    have hF'_fin : F'.Finite := hF_fin.image _
    have hF'_bdd : Bornology.IsBounded F' := hF'_fin.isBounded
    have : Fintype F' := hF'_fin.fintype
    let n : ℕ := Fintype.card F'
    let e : F' ≃ Fin n := Fintype.equivFin F'
    choose a _ hge using fun i : Fin n ↦ (e.symm i).2
    let toLp : (Fin n → ℝ) → lp (fun _ : F' ↦ ℝ) ⊤ := fun u ↦
      ⟨fun t ↦ u (e t), memℓp_infty ⟨∑ t : F', |u (e t)|, by
        rintro _ ⟨t, rfl⟩
        simp only [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun s : F' ↦ |u (e s)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ t)⟩⟩
    have htoLp_cont : Continuous toLp := by
      refine (LipschitzWith.mk_one fun u v ↦ ?_).continuous
      rw [dist_eq_norm, dist_eq_norm]
      refine lp.norm_le_of_forall_le (norm_nonneg _) fun t ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
      exact (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist u v (e t))
    have hprof (x : X) : toLp (fun i ↦ ‖x - (a i : X)‖) = distProfile x F' := by
      ext t; change ‖x - (a (e t) : X)‖ = distProfile x F' t
      rw [distProfile_apply hF'_bdd,
        (hge (e t)).trans (congrArg Subtype.val (e.symm_apply_apply t))]
    have hrad_eq (S : Set X) :
        restrictedRadius S F' f =
          sInf ((fun x : X ↦ f (toLp (fun i ↦ ‖x - (a i : X)‖))) '' S) := by
      rw [restrictedRadius_def]; congr 1; ext r; simp [radiusFun_def, hprof]
    rw [hrad_eq (Y : Set X), hrad_eq (Set.univ : Set X)]
    exact theorem_2_1 (h1 n) a (hf_cont.comp htoLp_cont) fun u v hu huv ↦
      (isMonotoneRadiusFun_def.mp hf_mono) (fun t ↦ hu (e t)) (fun t ↦ huv (e t))
  tfae_have 4 → 3 := by
    intro h4 F hF hFY
    obtain ⟨hF_ne, hF_fin⟩ := mem_nonemptyFiniteSubsets_iff.mp hF
    let F₀ : Set Y := {y : Y | (y : X) ∈ F}
    have hF₀_eq : Subtype.val '' F₀ = F := by
      ext x; exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨⟨x, hFY hx⟩, hx, rfl⟩⟩
    obtain ⟨x₀, hx₀⟩ := hF_ne
    have h := h4 F₀ (mem_nonemptyFiniteSubsets_iff.mpr
      ⟨⟨⟨x₀, hFY hx₀⟩, hx₀⟩, hF_fin.preimage Subtype.val_injective.injOn⟩)
      (weightedSupFun (Subtype.val '' F₀) (unitWeight (Subtype.val '' F₀)))
      (continuous_weightedSupFun _) (isMonotoneRadiusFun_weightedSupFun fun _ ↦ by simp)
    rw [restrictedChebyshevRadius_def, restrictedChebyshevRadius_def, ← hF₀_eq]
    exact h
  tfae_have 3 → 1 := corollary_2_5
  tfae_finish

end Section21

end Papers.arxiv_2311_15818
