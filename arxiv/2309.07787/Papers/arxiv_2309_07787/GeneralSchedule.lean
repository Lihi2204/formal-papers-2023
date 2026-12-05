module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2309_07787.Consistency
public import Papers.arxiv_2309_07787.PowerCost
public import Papers.arxiv_2309_07787.ScheduleExistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# General Optimal Accuracy Schedules, LICQ, and Poly-Logarithmic Toy Schedule

Joint rank-and-schedule uniqueness for injective ratio profiles, active-gradient linear
independence (LICQ), Karush–Kuhn–Tucker necessity, general piecewise cutoff schedules, scaling
relativity, and the 80-iteration poly-logarithmic Lambert $W_0$ schedule under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_07787.unique_rank_and_schedule_of_injective_ratio`: joint uniqueness of
  descending rank and optimal schedule under injective $b_k / a_k$.
* `Papers.arxiv_2309_07787.master_active_gradients_linearIndependent`,
  `Papers.arxiv_2309_07787.exists_isMasterKKTPoint_of_isOptimalAccuracySchedule`,
  `Papers.arxiv_2309_07787.exists_piecewise_optimalAccuracySchedule`,
  `Papers.arxiv_2309_07787.exists_piecewise_minOn_convergence`,
  `Papers.arxiv_2309_07787.piecewiseAccuracySchedule_smul`: LICQ, KKT necessity, general
  piecewise cutoff characterization, and scaling relativity.
* `Papers.arxiv_2309_07787.toyImpact`, `Papers.arxiv_2309_07787.toyDistortion`,
  `Papers.arxiv_2309_07787.piecewiseAccuracySchedule_toy_of_ten_le`,
  `Papers.arxiv_2309_07787.exists_piecewise_optimalAccuracySchedule_toy`: 80-iteration
  poly-logarithmic Lambert $W_0$ example.

## Source correspondence

* Section 3.2.1 & Appendix A.2–A.3 (`TOM.tex`, lines 402–436, 815–881, `arXiv:2309.07787v1`):
  `\label{general_theorem}`,
  `\label{uniqueness_explanation}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. Joint Rank Uniqueness, LICQ, and General Piecewise Schedule -/

/-- Joint uniqueness of the descending-rank permutation and optimal accuracy schedule when
$k \mapsto b_k / a_k$ is injective. -/
theorem unique_rank_and_schedule_of_injective_ratio {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} (hN : 0 < N) (hδBar : 0 < δBar) (hm : m < 1) (hM : 1 < M)
    (ha : CoordLt 0 a) (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hinj : Function.Injective (fun k ↦ b k / a k)) :
    (∃! ρ, IsDescendingRank (fun k ↦ b k / a k) ρ) ∧
      (∃! δStar, δStar ∈ accuracyFeasibleSet b h δBar m M ∧
        IsOptimalAccuracySchedule a b h δBar m M δStar) :=
  ⟨⟨descendingRank (fun k ↦ b k / a k), isDescendingRank_descendingRank _,
    fun _ hρ ↦ hρ.eq_descendingRank_of_injective hinj⟩,
    existsUnique_isOptimalAccuracySchedule hN hδBar hm hM ha hB⟩

private lemma eval_single_finset_sum {N : ℕ} (s : Finset (Fin N)) (w : Fin N → ℝ) (j : Fin N) :
    ∑ i ∈ s, w i * (Pi.single i (1 : ℝ) : Fin N → ℝ) j = if j ∈ s then w j else 0 := by
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij.symm, mul_zero])
      (fun hnj ↦ absurd hj hnj), Pi.single_eq_same, mul_one]
  · exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Pi.single_eq_of_ne (by rintro rfl; exact hj hi), mul_zero]

/-- Linear independence of the budget gradient and active bound unit gradients when some
$\delta_{k_0} \in (m \bar{\delta}, M \bar{\delta})$ has $b_{k_0} h'(\delta_{k_0}) \ne 0$. -/
theorem master_active_gradients_linearIndependent {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δ : Fin N → ℝ} {activePlus activeMinus : Finset (Fin N)}
    (hPlus : ∀ k ∈ activePlus, δ k = M * δBar) (hMinus : ∀ k ∈ activeMinus, δ k = m * δBar)
    {k₀ : Fin N} (hk₀ : δ k₀ ∈ Set.Ioo (m * δBar) (M * δBar))
    (hgrad : b k₀ * deriv h (δ k₀) ≠ 0) {c : ℝ} {cPlus cMinus : Fin N → ℝ}
    (hcomb : c • (fun k ↦ b k * deriv h (δ k)) + (∑ i ∈ activePlus, cPlus i • Pi.single i (1 : ℝ))
      - (∑ i ∈ activeMinus, cMinus i • Pi.single i (1 : ℝ)) = 0) :
    c = 0 ∧ (∀ k ∈ activePlus, cPlus k = 0) ∧ (∀ k ∈ activeMinus, cMinus k = 0) := by
  have heval : ∀ j, c * (b j * deriv h (δ j)) + (if j ∈ activePlus then cPlus j else 0) -
      (if j ∈ activeMinus then cMinus j else 0) = 0 := fun j ↦ by
    have hj := congr_fun hcomb j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Pi.zero_apply, eval_single_finset_sum] at hj; exact hj
  have hc0 : c = 0 := by
    have h0 := heval k₀
    simp only [show k₀ ∉ activePlus from fun hm ↦ hk₀.2.ne (hPlus k₀ hm),
      show k₀ ∉ activeMinus from fun hm ↦ hk₀.1.ne' (hMinus k₀ hm), ↓reduceIte, add_zero,
      sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hgrad
  have hdisj : Disjoint activePlus activeMinus := Finset.disjoint_left.mpr fun k hkp hkm ↦
    (lt_trans hk₀.1 hk₀.2).ne ((hMinus k hkm).symm.trans (hPlus k hkp))
  refine ⟨hc0, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h0 := heval k
    simp only [hc0, zero_mul, zero_add, hk, Finset.disjoint_left.mp hdisj hk, ↓reduceIte,
      sub_zero] at h0; exact h0
  · have hnk : k ∉ activePlus := fun hkp ↦ Finset.disjoint_left.mp hdisj hkp hk
    have h0 := heval k; simp only [hc0, zero_mul, zero_add, hk, hnk, ↓reduceIte, zero_sub] at h0
    linarith

private lemma sum_two_coord_update {N : ℕ} (f : Fin N → ℝ → ℝ) (δ : Fin N → ℝ)
    {k₁ k₂ : Fin N} (hne : k₁ ≠ k₂) (x₁ x₂ : ℝ) :
    (∑ k, f k (Function.update (Function.update δ k₁ x₁) k₂ x₂ k)) - ∑ k, f k (δ k) =
      (f k₁ x₁ - f k₁ (δ k₁)) + (f k₂ x₂ - f k₂ (δ k₂)) := by
  have hm₁ : k₁ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ k₁
  have hm₂ : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
  set δ' := Function.update (Function.update δ k₁ x₁) k₂ x₂
  have hrest : ∑ k ∈ (Finset.univ.erase k₁).erase k₂, f k (δ' k) =
      ∑ k ∈ (Finset.univ.erase k₁).erase k₂, f k (δ k) := Finset.sum_congr rfl fun k hk ↦ by
    rcases Finset.mem_erase.mp hk with ⟨hk₂, hk⟩; simp [δ', hk₂, (Finset.mem_erase.mp hk).1]
  rw [← Finset.add_sum_erase _ _ hm₁, ← Finset.add_sum_erase _ _ hm₂,
    ← Finset.add_sum_erase _ (fun k ↦ f k (δ k)) hm₁,
    ← Finset.add_sum_erase _ (fun k ↦ f k (δ k)) hm₂, hrest]; simp [δ', hne]; ring

private lemma stationarity_sign_of_interior_pivot {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δ : Fin N → ℝ} (ha : CoordLt 0 a)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hfeas : δ ∈ accuracyFeasibleSet b h δBar m M)
    (hopt : IsOptimalAccuracySchedule a b h δBar m M δ)
    {k₀ : Fin N} (hk₀ : δ k₀ ∈ Set.Ioo (m * δBar) (M * δBar)) :
    let lamTilde := -a k₀ / (b k₀ * deriv h (δ k₀))
    0 < lamTilde ∧ (∀ k, δ k < M * δBar → DifferentiableAt ℝ h (δ k) →
        0 ≤ a k + lamTilde * b k * deriv h (δ k)) ∧
      ∀ k, m * δBar < δ k → DifferentiableAt ℝ h (δ k) →
        a k + lamTilde * b k * deriv h (δ k) ≤ 0 := by
  rcases isTunableOracleCost_iff.mp hB with ⟨hb, _, _, hanti, hdiff_int, _, _⟩
  rcases mem_accuracyFeasibleSet_iff.mp hfeas with ⟨hbox, hbud⟩
  have hbud_low : oracleBudget b h (fun _ ↦ δBar) < oracleBudget b h (fun _ ↦ m * δBar) := by
    rw [← hbud, oracleBudget_apply, oracleBudget_apply]
    exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
        (hanti.antitoneOn ⟨le_rfl, (hbox k).1.trans (hbox k).2⟩ (hbox k) (hbox k).1) (hb.le k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left
        (hanti ⟨le_rfl, hk₀.1.le.trans hk₀.2.le⟩ (hbox k₀) hk₀.1) (hb.pos k₀)⟩
  have hpair : ∀ {k₁ k₂ : Fin N}, k₁ ≠ k₂ → δ k₁ < M * δBar → m * δBar < δ k₂ →
      DifferentiableAt ℝ h (δ k₁) → DifferentiableAt ℝ h (δ k₂) →
      a k₁ * (b k₂ * deriv h (δ k₂)) ≤ a k₂ * (b k₁ * deriv h (δ k₁)) := by
    intro k₁ k₂ hne hk₁_lt hk₂_gt hd₁ hd₂; by_contra! hlt
    set gap := a k₁ * (b k₂ * deriv h (δ k₂)) - a k₂ * (b k₁ * deriv h (δ k₁))
    set M₂ := max (-(b k₂ * deriv h (δ k₂))) 1
    have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set η := gap / (2 * M₂); have hη : 0 < η := div_pos (sub_pos.mpr hlt) (by positivity)
    set v₁ := a k₂; set v₂ := a k₁ + η
    have hv₁ : 0 < v₁ := ha.pos k₂; have hv₂ : 0 < v₂ := add_pos (ha.pos k₁) hη
    set ψ : ℝ → ℝ := fun t ↦ b k₁ * h (δ k₁ + t * v₁) + b k₂ * h (δ k₂ - t * v₂)
    set g' := b k₁ * (deriv h (δ k₁) * v₁) + b k₂ * (deriv h (δ k₂) * (-v₂))
    have hg' : g' < 0 := by
      have hle : η * (-(b k₂ * deriv h (δ k₂))) ≤ gap / 2 :=
        calc η * (-(b k₂ * deriv h (δ k₂))) ≤ η * M₂ :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le
          _ = gap / 2 := by dsimp [η]; field_simp [hM₂.ne']
      linarith [sub_pos.mpr hlt, show g' = -gap + η * (-(b k₂ * deriv h (δ k₂))) by
        dsimp [g', gap, v₁, v₂]; ring]
    have hψ_d : HasDerivAt ψ g' 0 := by
      have hp₁ : HasDerivAt (fun t : ℝ ↦ δ k₁ + t * v₁) v₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add (δ k₁)
      have hp₂ : HasDerivAt (fun t : ℝ ↦ δ k₂ - t * v₂) (-v₂) 0 := by
        simpa [sub_eq_add_neg] using (((hasDerivAt_id (0 : ℝ)).mul_const v₂).neg).const_add (δ k₂)
      have hd₁_0 : HasDerivAt h (deriv h (δ k₁)) (δ k₁ + (0 : ℝ) * v₁) := by
        simpa using hd₁.hasDerivAt
      have hd₂_0 : HasDerivAt h (deriv h (δ k₂)) (δ k₂ - (0 : ℝ) * v₂) := by
        simpa using hd₂.hasDerivAt
      convert ((HasDerivAt.comp (0 : ℝ) hd₁_0 hp₁).const_mul (b k₁)).add
        ((HasDerivAt.comp (0 : ℝ) hd₂_0 hp₂).const_mul (b k₂)) using 1
      ext t; simp [ψ]
    have hev := ((hasDerivAt_iff_tendsto_slope.mp hψ_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ hx ↦ ne_of_gt hx)).eventually
      (Iio_mem_nhds hg')
    rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨ε, hε, hbε⟩
    set tMax := min ((M * δBar - δ k₁) / v₁) ((δ k₂ - m * δBar) / v₂)
    have htMax : 0 < tMax := lt_min (div_pos (sub_pos.mpr hk₁_lt) hv₁)
      (div_pos (sub_pos.mpr hk₂_gt) hv₂)
    set t := min (ε / 2) (tMax / 2); have ht0 : 0 < t := lt_min (half_pos hε) (half_pos htMax)
    have ht_lt : t < tMax := lt_of_le_of_lt (min_le_right _ _) (half_lt_self htMax)
    have hd_lt : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith [min_le_left (ε / 2) (tMax / 2)]
    have hsl := hbε hd_lt ht0; rw [slope_def_field, sub_zero] at hsl
    have hψ_lt : ψ t < ψ 0 := by linarith [(div_lt_iff₀ ht0).mp hsl]
    have hx₁ : δ k₁ + t * v₁ ∈ Set.Icc (m * δBar) (M * δBar) :=
      ⟨by linarith [(hbox k₁).1, mul_pos ht0 hv₁],
        by linarith [(lt_div_iff₀ hv₁).mp (ht_lt.trans_le (min_le_left _ _))]⟩
    have hx₂ : δ k₂ - t * v₂ ∈ Set.Icc (m * δBar) (M * δBar) :=
      ⟨by linarith [(lt_div_iff₀ hv₂).mp (ht_lt.trans_le (min_le_right _ _))],
        by linarith [(hbox k₂).2, mul_pos ht0 hv₂]⟩
    set δP := Function.update (Function.update δ k₁ (δ k₁ + t * v₁)) k₂ (δ k₂ - t * v₂)
    have hP_box : ∀ k, δP k ∈ Set.Icc (m * δBar) (M * δBar) := fun k ↦ by
      by_cases hk₂ : k = k₂; · subst hk₂; simpa [δP] using hx₂
      by_cases hk₁ : k = k₁; · subst hk₁; simpa [δP, hk₂] using hx₁
      simpa [δP, hk₂, hk₁] using hbox k
    have hP_bud : oracleBudget b h δP < oracleBudget b h (fun _ ↦ δBar) := by
      have hupd := sum_two_coord_update (fun k z ↦ b k * h z) δ hne
        (δ k₁ + t * v₁) (δ k₂ - t * v₂)
      rw [oracleBudget_apply] at hbud ⊢; dsimp [ψ] at hψ_lt
      simp only [zero_mul, add_zero, sub_zero] at hψ_lt; linarith
    have hP_imp : linearInexactImpact a δP < linearInexactImpact a δ := by
      have hupd := sum_two_coord_update (fun k z ↦ a k * z) δ hne (δ k₁ + t * v₁) (δ k₂ - t * v₂)
      rw [linearInexactImpact_apply, linearInexactImpact_apply]
      linarith [mul_neg_of_pos_of_neg ht0 (show a k₁ * v₁ - a k₂ * v₂ < 0 by
        rw [show a k₁ * v₁ - a k₂ * v₂ = -(a k₂ * η) by dsimp [v₁, v₂]; ring]
        exact neg_lt_zero.mpr (mul_pos (ha.pos k₂) hη))]
    obtain ⟨δ', hf, hlt'⟩ := exists_feasible_strict_lt_of_budget_lt ha hB hbud_low hP_box hP_bud
    exact (isMinOn_iff.mp (isOptimalAccuracySchedule_iff.mp hopt) δ' hf).not_gt
      (hlt'.trans hP_imp)
  have hd_k₀ : DifferentiableAt ℝ h (δ k₀) := hdiff_int _ (by rwa [interior_Icc])
  have hbk₀_neg : b k₀ * deriv h (δ k₀) < 0 :=
    mul_neg_of_pos_of_neg (hb.pos k₀) (hB.deriv_neg_on_Ioo hk₀)
  set lamTilde := -a k₀ / (b k₀ * deriv h (δ k₀))
  have hstat_k₀ : a k₀ + lamTilde * b k₀ * deriv h (δ k₀) = 0 := by
    dsimp [lamTilde]; rw [mul_assoc, div_mul_cancel₀ _ hbk₀_neg.ne]; ring
  have hid : ∀ k, (a k + lamTilde * b k * deriv h (δ k)) * (-b k₀ * deriv h (δ k₀)) =
      a k₀ * (b k * deriv h (δ k)) - a k * (b k₀ * deriv h (δ k₀)) := fun k ↦ by
    linear_combination -(b k * deriv h (δ k)) * hstat_k₀
  refine ⟨div_pos_of_neg_of_neg (neg_neg_of_pos (ha.pos k₀)) hbk₀_neg,
    fun k hk_lt hdk ↦ ?_, fun k hk_gt hdk ↦ ?_⟩
  · by_cases hkk₀ : k = k₀; · subst hkk₀; exact hstat_k₀.ge
    exact nonneg_of_mul_nonneg_left (by linarith [hid k, hpair hkk₀ hk_lt hk₀.1 hdk hd_k₀])
      (neg_pos.mpr hbk₀_neg)
  · by_cases hkk₀ : k = k₀; · subst hkk₀; exact hstat_k₀.le
    have hle := hpair (Ne.symm hkk₀) hk₀.2 hk_gt hd_k₀ hdk
    exact nonpos_of_mul_nonpos_left (by linarith [hid k]) (neg_pos.mpr hbk₀_neg)

/-- Karush–Kuhn–Tucker necessity when some $\delta^*_{k_0} \in (m \bar{\delta}, M \bar{\delta})$
and $h$ is differentiable at every point of $[m \bar{\delta}, M \bar{\delta}]$. -/
theorem exists_isMasterKKTPoint_of_isOptimalAccuracySchedule {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δStar : Fin N → ℝ} (ha : CoordLt 0 a)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hdiff : ∀ x ∈ Set.Icc (m * δBar) (M * δBar), DifferentiableAt ℝ h x)
    (hfeas : δStar ∈ accuracyFeasibleSet b h δBar m M)
    (hopt : IsOptimalAccuracySchedule a b h δBar m M δStar)
    (hint : ∃ k₀, δStar k₀ ∈ Set.Ioo (m * δBar) (M * δBar)) :
    ∃ lamTilde > 0, ∃ μMinus μPlus : Fin N → ℝ,
      IsMasterKKTPoint a b h δBar m M δStar lamTilde μMinus μPlus := by
  rcases hint with ⟨k₀, hk₀⟩; have hbox := (mem_accuracyFeasibleSet_iff.mp hfeas).1
  obtain ⟨hlam_pos, hge, hle⟩ := stationarity_sign_of_interior_pivot ha hB hfeas hopt hk₀
  set lamTilde := -a k₀ / (b k₀ * deriv h (δStar k₀))
  set g : Fin N → ℝ := fun k ↦ a k + lamTilde * b k * deriv h (δStar k)
  refine ⟨lamTilde, hlam_pos, fun k ↦ max (g k) 0, fun k ↦ max (-g k) 0,
    isMasterKKTPoint_iff.mpr ⟨fun k ↦ ?_, hfeas, ⟨fun _ ↦ le_max_right _ _,
      fun _ ↦ le_max_right _ _⟩, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · rcases le_total 0 (g k) with hgk | hgk
    · rw [max_eq_left hgk, max_eq_right (neg_nonpos.mpr hgk), sub_zero]
    · rw [max_eq_right hgk, max_eq_left (neg_nonneg.mpr hgk), zero_sub, neg_neg]
  · rcases eq_or_lt_of_le (hbox k).1 with heq | hlt
    · rw [heq, sub_self, zero_mul]
    · rw [max_eq_right (hle k hlt (hdiff _ (hbox k))), mul_zero]
  · rcases eq_or_lt_of_le (hbox k).2 with heq | hlt
    · rw [← heq, sub_self, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr (hge k hlt (hdiff _ (hbox k)))), mul_zero]

/-- General piecewise optimal schedule characterization for the accuracy-controlled master
problem. -/
theorem exists_piecewise_optimalAccuracySchedule {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {ρ : Equiv.Perm (Fin N)} (hN : 0 < N) (hδBar : 0 < δBar) (hm : m < 1)
    (hM : 1 < M) (ha : CoordLt 0 a) (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hρ : IsDescendingRank (fun k ↦ b k / a k) ρ) :
    ∃ (Nplus Nminus : ℕ) (lamStar : ℝ), Nplus < N ∧ Nminus < N ∧ Nplus + Nminus ≤ N ∧
      (Nplus + Nminus < N → lamStar < 0 ∧ ∀ k ∈ transientSet ρ Nplus Nminus,
        a k * lamStar / b k ∈ deriv h '' interior (Set.Icc (m * δBar) (M * δBar))) ∧
      oracleBudget b h (fun _ ↦ δBar) - (h (M * δBar) * (∑ k ∈ upperCutoffSet ρ Nplus, b k) +
          h (m * δBar) * (∑ k ∈ lowerCutoffSet ρ Nminus, b k)) =
        ∑ k ∈ transientSet ρ Nplus Nminus,
          b k * h (invOracleDeriv h (Set.Icc (m * δBar) (M * δBar)) (a k * lamStar / b k)) ∧
      piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar ∈
        accuracyFeasibleSet b h δBar m M ∧
      IsOptimalAccuracySchedule a b h δBar m M
        (piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar) := by
  obtain ⟨δ, hfeas, hopt⟩ := exists_isOptimalAccuracySchedule a hB hδBar.le hm.le hM.le
  rcases mem_accuracyFeasibleSet_iff.mp hfeas with ⟨hbox, hbud_eq⟩
  have hant := antitone_optimalAccuracySchedule_comp_symm ha hB hopt hfeas hρ
  set Sp := Finset.univ.filter (fun k : Fin N ↦ δ k = M * δBar)
  set Sm := Finset.univ.filter (fun k : Fin N ↦ δ k = m * δBar)
  set Np := Sp.card; set Nm := Sm.card
  have hSp : Sp = upperCutoffSet ρ Np := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_)
      (card_upperCutoffSet ρ ((Finset.card_le_univ Sp).trans_eq (Finset.card_fin N))).le
    have hc := Finset.card_le_card (s := Finset.univ.filter (fun i : Fin N ↦ ρ i ≤ ρ k)) (t := Sp)
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_antisymm (hbox i).2
        (by simpa [(Finset.mem_filter.mp hk).2] using hant (Finset.mem_filter.mp hi).2)⟩
    rw [card_filter_le_perm_eq] at hc; rw [mem_upperCutoffSet_iff]; omega
  have hSm : Sm = lowerCutoffSet ρ Nm := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_)
      (card_lowerCutoffSet ρ ((Finset.card_le_univ Sm).trans_eq (Finset.card_fin N))).le
    have hc := Finset.card_le_card (s := Finset.univ.filter (fun i : Fin N ↦ ρ k ≤ ρ i)) (t := Sm)
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_antisymm
        (by simpa [(Finset.mem_filter.mp hk).2] using hant (Finset.mem_filter.mp hi).2)
        (hbox i).1⟩
    rw [show Finset.univ.filter (fun i : Fin N ↦ ρ k ≤ ρ i) =
      (Finset.univ.filter (fun i : Fin N ↦ ρ i < ρ k))ᶜ by ext; simp [not_lt],
      Finset.card_compl, Fintype.card_fin, card_filter_lt_perm_eq] at hc
    have hk_lt := (ρ k).isLt; rw [mem_lowerCutoffSet_iff]; omega
  have hmM_lt : m * δBar < M * δBar := by nlinarith
  have hsum_le : Np + Nm ≤ N := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hkp hkm ↦
      hmM_lt.ne ((Finset.mem_filter.mp hkm).2.symm.trans (Finset.mem_filter.mp hkp).2))]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin N)
  have hNp_lt : Np < N := lt_of_le_of_ne (by omega) fun heq ↦
    const_upper_not_mem_accuracyFeasibleSet hN hδBar hm.le hM hB ((funext fun k ↦
      (Finset.mem_filter.mp ((Finset.eq_of_subset_of_card_le (Finset.subset_univ Sp) (by
        rw [Finset.card_fin]; exact heq.ge)).symm ▸ Finset.mem_univ k : k ∈ Sp)).2) ▸ hfeas)
  have hNm_lt : Nm < N := lt_of_le_of_ne (by omega) fun heq ↦
    const_lower_not_mem_accuracyFeasibleSet hN hδBar hm hM.le hB ((funext fun k ↦
      (Finset.mem_filter.mp ((Finset.eq_of_subset_of_card_le (Finset.subset_univ Sm) (by
        rw [Finset.card_fin]; exact heq.ge)).symm ▸ Finset.mem_univ k : k ∈ Sm)).2) ▸ hfeas)
  have htr_Ioo : ∀ k ∈ transientSet ρ Np Nm, δ k ∈ Set.Ioo (m * δBar) (M * δBar) := fun k hk ↦ by
    have hnp : k ∉ Sp := hSp ▸ Finset.disjoint_right.mp
      (disjoint_upperCutoffSet_transientSet ρ Np Nm) hk
    have hnm : k ∉ Sm := hSm ▸ Finset.disjoint_left.mp
      (disjoint_transientSet_lowerCutoffSet ρ Np Nm) hk
    simp only [Sp, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hnp hnm
    exact ⟨lt_of_le_of_ne (hbox k).1 (Ne.symm hnm), lt_of_le_of_ne (hbox k).2 hnp⟩
  obtain ⟨lamStar, hlam_cond, htr_inv⟩ : ∃ lamStar : ℝ,
      (Np + Nm < N → lamStar < 0 ∧ ∀ k ∈ transientSet ρ Np Nm,
        a k * lamStar / b k ∈ deriv h '' interior (Set.Icc (m * δBar) (M * δBar))) ∧
      ∀ k ∈ transientSet ρ Np Nm,
        invOracleDeriv h (Set.Icc (m * δBar) (M * δBar)) (a k * lamStar / b k) = δ k := by
    rcases lt_or_eq_of_le hsum_le with hsum_lt | hsum_eq
    · obtain ⟨k₀, hk₀_mem⟩ := transientSet_nonempty ρ hsum_lt
      obtain ⟨hlamT, hge, hle⟩ := stationarity_sign_of_interior_pivot ha hB hfeas hopt
        (htr_Ioo k₀ hk₀_mem)
      set lamTilde := -a k₀ / (b k₀ * deriv h (δ k₀)); set lamStar := -lamTilde⁻¹
      rcases isTunableOracleCost_iff.mp hB with ⟨hb, _, _, _, hdiff_int, _, hmono⟩
      have hderiv_tr : ∀ k ∈ transientSet ρ Np Nm, a k * lamStar / b k = deriv h (δ k) :=
        fun k hk ↦ by
          have hk_Ioo := htr_Ioo k hk
          have hdk : DifferentiableAt ℝ h (δ k) := hdiff_int _ (by rwa [interior_Icc])
          have hstat := le_antisymm (hle k hk_Ioo.1 hdk) (hge k hk_Ioo.2 hdk)
          dsimp [lamStar]; field_simp [(hb.pos k).ne', hlamT.ne']; linarith
      refine ⟨lamStar, fun _ ↦ ⟨neg_lt_zero.mpr (inv_pos.mpr hlamT), fun k hk ↦ ?_⟩,
        fun k hk ↦ ?_⟩
      · rw [hderiv_tr k hk]; exact ⟨δ k, by rw [interior_Icc]; exact htr_Ioo k hk, rfl⟩
      · rw [hderiv_tr k hk]
        exact invOracleDeriv_deriv_eq hmono (by rw [interior_Icc]; exact htr_Ioo k hk)
    · have htr_empty : transientSet ρ Np Nm = ∅ := by
        rw [← Finset.card_eq_zero, card_transientSet ρ hsum_le]; omega
      exact ⟨-1, fun hlt ↦ absurd hsum_eq hlt.ne, fun _ hk ↦ by simp [htr_empty] at hk⟩
  have hsched_eq : piecewiseAccuracySchedule a b h δBar m M ρ Np Nm lamStar = δ := by
    ext k
    have hu : k ∈ upperCutoffSet ρ Np ∪ transientSet ρ Np Nm ∪ lowerCutoffSet ρ Nm := by
      rw [upperCutoffSet_union_transientSet_union_lowerCutoffSet]; exact Finset.mem_univ k
    rcases Finset.mem_union.mp hu with hut | hlo
    · rcases Finset.mem_union.mp hut with hup | htr
      · rw [piecewiseAccuracySchedule_of_mem_upperCutoffSet _ _ _ _ _ _ _ _ _ _ hup,
          (Finset.mem_filter.mp (hSp ▸ hup : k ∈ Sp)).2]
      · rw [piecewiseAccuracySchedule_of_mem_transientSet _ _ _ _ _ _ _ _ _ _ htr, htr_inv k htr]
    · rw [piecewiseAccuracySchedule_of_mem_lowerCutoffSet _ _ _ _ _ _ _ hsum_le _ hlo,
        (Finset.mem_filter.mp (hSm ▸ hlo : k ∈ Sm)).2]
  have hpart := sum_univ_eq_sum_cutoff_partition ρ hsum_le (fun k ↦ b k * h (δ k))
  rw [← oracleBudget_apply, hbud_eq] at hpart
  have hup : (∑ k ∈ upperCutoffSet ρ Np, b k * h (δ k)) =
      h (M * δBar) * ∑ k ∈ upperCutoffSet ρ Np, b k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp (hSp ▸ hk : k ∈ Sp)).2, mul_comm]
  have hlo : (∑ k ∈ lowerCutoffSet ρ Nm, b k * h (δ k)) =
      h (m * δBar) * ∑ k ∈ lowerCutoffSet ρ Nm, b k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp (hSm ▸ hk : k ∈ Sm)).2, mul_comm]
  have htr : (∑ k ∈ transientSet ρ Np Nm, b k * h (δ k)) = ∑ k ∈ transientSet ρ Np Nm,
      b k * h (invOracleDeriv h (Set.Icc (m * δBar) (M * δBar)) (a k * lamStar / b k)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [htr_inv k hk]
  exact ⟨Np, Nm, lamStar, hNp_lt, hNm_lt, hsum_le, hlam_cond, by linarith,
    hsched_eq.symm ▸ hfeas, hsched_eq.symm ▸ hopt⟩

/-- Convergence-bound minimization over `accuracyFeasibleSet` by `piecewiseAccuracySchedule`. -/
theorem exists_piecewise_minOn_convergence {N : ℕ} {E : (Fin N → ℝ) → ℝ} {a b : Fin N → ℝ}
    {Etilde h : ℝ → ℝ} {δBar m M : ℝ} {ρ : Equiv.Perm (Fin N)} (hN : 0 < N)
    (hδBar : 0 < δBar) (hm₀ : 0 ≤ m) (hm : m < 1) (hM : 1 < M)
    (hA : IsMonotoneLinearBound E a Etilde)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hρ : IsDescendingRank (fun k ↦ b k / a k) ρ) :
    ∃ (Nplus Nminus : ℕ) (lamStar : ℝ), Nplus < N ∧ Nminus < N ∧ Nplus + Nminus ≤ N ∧
      piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar ∈
        accuracyFeasibleSet b h δBar m M ∧
      IsMinOn E (accuracyFeasibleSet b h δBar m M)
        (piecewiseAccuracySchedule a b h δBar m M ρ Nplus Nminus lamStar) := by
  obtain ⟨Np, Nm, lamStar, hNp, hNm, hsum, _, _, hfeas, hopt⟩ :=
    exists_piecewise_optimalAccuracySchedule hN hδBar hm hM (isMonotoneLinearBound_iff.mp hA).1
      hB hρ
  have hS_nn : accuracyFeasibleSet b h δBar m M ⊆ {δ | 0 ≤ δ} := fun δ hδ k ↦
    (mul_nonneg hm₀ hδBar.le).trans ((mem_accuracyFeasibleSet_iff.mp hδ).1 k).1
  exact ⟨Np, Nm, lamStar, hNp, hNm, hsum, hfeas,
    (isMinOn_convergence_iff_linearInexactImpact hA hS_nn (hS_nn hfeas)).mpr
      (isOptimalAccuracySchedule_iff.mp hopt)⟩

/-- Scaling invariance of descending rank and `piecewiseAccuracySchedule` under positive rescaling
of $a$ and $b$. -/
theorem piecewiseAccuracySchedule_smul {N : ℕ} (aTilde bTilde : Fin N → ℝ) (h : ℝ → ℝ)
    (δBar m M : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamStar : ℝ)
    {Ka Kb : ℝ} (hKa : 0 < Ka) (hKb : 0 < Kb) :
    (IsDescendingRank (fun k ↦ (Kb • bTilde) k / (Ka • aTilde) k) ρ ↔
      IsDescendingRank (fun k ↦ bTilde k / aTilde k) ρ) ∧
    piecewiseAccuracySchedule aTilde bTilde h δBar m M ρ Nplus Nminus (lamStar * Ka / Kb) =
      piecewiseAccuracySchedule (Ka • aTilde) (Kb • bTilde) h δBar m M ρ Nplus Nminus
        lamStar := by
  have hpos : 0 < Kb / Ka := div_pos hKb hKa
  have hfac : ∀ k, Kb * bTilde k / (Ka * aTilde k) = (Kb / Ka) * (bTilde k / aTilde k) :=
    fun _ ↦ by ring
  refine ⟨?_, funext fun k ↦ ?_⟩
  · simp only [isDescendingRank_iff, Antitone, Pi.smul_apply, smul_eq_mul, hfac]
    exact ⟨fun hr _ _ hij ↦ le_of_mul_le_mul_left (hr hij) hpos,
      fun hr _ _ hij ↦ mul_le_mul_of_nonneg_left (hr hij) hpos.le⟩
  · simp only [piecewiseAccuracySchedule_apply, Pi.smul_apply, smul_eq_mul]
    rw [show aTilde k * (lamStar * Ka / Kb) / bTilde k =
      Ka * aTilde k * lamStar / (Kb * bTilde k) by field_simp [hKa.ne', hKb.ne']]

/-! ### 2. Eighty-Iteration Poly-Logarithmic Schedule and Lambert $W_0$ Formula -/

/-- Linear impact weights $a_k = k + 1$ on `Fin 80`. -/
def toyImpact (k : Fin 80) : ℝ := (k : ℝ) + 1

theorem toyImpact_def : toyImpact = fun k : Fin 80 ↦ (k : ℝ) + 1 := by rfl

@[simp, grind =]
theorem toyImpact_apply (k : Fin 80) : toyImpact k = (k : ℝ) + 1 := by rfl

/-- Piecewise-constant normalized oracle cost distortions $b_k$ on `Fin 80`. -/
noncomputable def toyDistortion (k : Fin 80) : ℝ :=
  if (k : ℕ) < 20 then 3 / 420 else if (k : ℕ) < 40 then 2 / 420 else 8 / 420

theorem toyDistortion_def : toyDistortion = fun k : Fin 80 ↦
    if (k : ℕ) < 20 then 3 / 420 else if (k : ℕ) < 40 then 2 / 420 else 8 / 420 := by rfl

@[simp, grind =]
theorem toyDistortion_apply (k : Fin 80) : toyDistortion k =
    if (k : ℕ) < 20 then 3 / 420 else if (k : ℕ) < 40 then 2 / 420 else 8 / 420 := by rfl

/-- Strict coordinatewise positivity `0 ≺ toyImpact`. -/
theorem coordLt_zero_toyImpact : CoordLt 0 toyImpact := by
  rw [coordLt_iff]; intro k; simp only [Pi.zero_apply, toyImpact_apply]; positivity

/-- Strict coordinatewise positivity `0 ≺ toyDistortion`. -/
theorem coordLt_zero_toyDistortion : CoordLt 0 toyDistortion := by
  rw [coordLt_iff]; intro k; simp only [Pi.zero_apply, toyDistortion_apply]
  split_ifs <;> norm_num

/-- Normalization identity $\sum_{k=0}^{79} b_k = 1$ for `toyDistortion`. -/
theorem sum_toyDistortion_eq_one : ∑ k : Fin 80, toyDistortion k = 1 := by
  simp only [toyDistortion_apply]
  rw [Fin.sum_univ_eq_sum_range fun n ↦
    if n < 20 then (3 / 420 : ℝ) else if n < 40 then 2 / 420 else 8 / 420]
  norm_num [Finset.sum_range_succ]

/-- Identification of `upperCutoffSet` at $N_\oplus = 10$ with $\{k \mid k < 10\}$. -/
theorem upperCutoffSet_toy_ten :
    upperCutoffSet (descendingRank (fun k ↦ toyDistortion k / toyImpact k)) 10 =
      Finset.univ.filter (fun k : Fin 80 ↦ (k : ℕ) < 10) := by
  set ν : Fin 80 → ℝ := fun k ↦ toyDistortion k / toyImpact k; set ρ := descendingRank ν
  have hρ : IsDescendingRank ν ρ := isDescendingRank_descendingRank ν
  have hsep : ∀ i j : Fin 80, (i : ℕ) < 10 → 10 ≤ (j : ℕ) → ν j < ν i := fun i j hi hj ↦ by
    have hi20 : (i : ℕ) < 20 := by omega
    have hνi : 1 / 1400 ≤ ν i := by
      dsimp [ν]; rw [toyDistortion_apply, toyImpact_apply]; simp only [hi20, ↓reduceIte]
      rw [le_div_iff₀ (by positivity)]
      linarith [show (i : ℝ) ≤ 9 by exact_mod_cast (show (i : ℕ) ≤ 9 by omega)]
    have hνj : ν j < 1 / 1400 := by
      dsimp [ν]; rw [toyDistortion_apply, toyImpact_apply]
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      split_ifs with hj20 hj40 <;> rw [div_lt_iff₀ hj_pos]
      · linarith [show (10 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj]
      · linarith [show (20 : ℝ) ≤ (j : ℝ) by exact_mod_cast not_lt.mp hj20]
      · linarith [show (40 : ℝ) ≤ (j : ℝ) by exact_mod_cast not_lt.mp hj40]
    exact lt_of_lt_of_le hνj hνi
  set B := Finset.univ.filter (fun k : Fin 80 ↦ (k : ℕ) < 10)
  have hcardB : B.card = 10 := by
    rw [show B = upperCutoffSet (Equiv.refl (Fin 80)) 10 from by rw [upperCutoffSet_def]; rfl]
    exact card_upperCutoffSet _ (by norm_num)
  refine Finset.eq_of_subset_of_card_le (fun j hjA ↦ ?_)
    (by rw [card_upperCutoffSet ρ (by norm_num), hcardB])
  by_contra hjB; have hj10 : 10 ≤ (j : ℕ) := by simpa [B, Finset.mem_filter, not_lt] using hjB
  have hsub : B ⊆ Finset.univ.filter (fun i : Fin 80 ↦ ρ i < ρ j) := fun i hiB ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hρ.lt_of_gt
      (hsep i j (Finset.mem_filter.mp hiB).2 hj10)⟩
  have hle_rank : 10 ≤ (ρ j : ℕ) := by
    rw [← hcardB, ← card_filter_lt_perm_eq ρ j]; exact Finset.card_le_card hsub
  exact (not_lt_of_ge hle_rank) (mem_upperCutoffSet_iff.mp hjA)

/-- Identification of `transientSet` at $N_\oplus = 10$ and $N_\ominus = 0$ with
$\{k \mid 10 \le k\}$. -/
theorem transientSet_toy_ten_zero :
    transientSet (descendingRank (fun k ↦ toyDistortion k / toyImpact k)) 10 0 =
      Finset.univ.filter (fun k : Fin 80 ↦ 10 ≤ (k : ℕ)) := by
  set ρ := descendingRank (fun k ↦ toyDistortion k / toyImpact k); ext k
  have hdisj := disjoint_upperCutoffSet_transientSet ρ 10 0
  have hunion := upperCutoffSet_union_transientSet_union_lowerCutoffSet ρ 10 0
  rw [lowerCutoffSet_zero, Finset.union_empty, upperCutoffSet_toy_ten] at hunion
  rw [upperCutoffSet_toy_ten] at hdisj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hk ↦ by simpa [not_lt] using Finset.disjoint_right.mp hdisj hk, fun hk ↦ ?_⟩
  have hmem : k ∈ Finset.univ.filter (fun i : Fin 80 ↦ (i : ℕ) < 10) ∪ transientSet ρ 10 0 := by
    rw [hunion]; exact Finset.mem_univ k
  rcases Finset.mem_union.mp hmem with hlt | htr
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlt; omega
  · exact htr

/-- Closed-form upper-cutoff and Lambert $W_0$ schedule values for `polyLogOracleCost` at
$N_\oplus = 10$, $N_\ominus = 0$, and $\lambda > 0$. -/
theorem piecewiseAccuracySchedule_toy_of_ten_le {δBar m M lam : ℝ} (hδBar : 0 < δBar)
    (hm : 0 < m) (hM_le : M * δBar ≤ 1) (hlam : 0 < lam) :
    (∀ k : Fin 80, (k : ℕ) < 10 →
      piecewiseAccuracySchedule toyImpact toyDistortion polyLogOracleCost δBar m M
        (descendingRank (fun i ↦ toyDistortion i / toyImpact i)) 10 0 (-lam) k = M * δBar) ∧
    (∀ k : Fin 80, 10 ≤ (k : ℕ) →
      (2 * toyDistortion k / (((k : ℝ) + 1) * lam)) *
          Real.lambertW (((k : ℝ) + 1) * lam / (2 * toyDistortion k)) ∈
        Set.Ioo (m * δBar) (M * δBar) →
      piecewiseAccuracySchedule toyImpact toyDistortion polyLogOracleCost δBar m M
        (descendingRank (fun i ↦ toyDistortion i / toyImpact i)) 10 0 (-lam) k =
        (2 * toyDistortion k / (((k : ℝ) + 1) * lam)) *
          Real.lambertW (((k : ℝ) + 1) * lam / (2 * toyDistortion k))) := by
  set ρ := descendingRank (fun i ↦ toyDistortion i / toyImpact i)
  refine ⟨fun k hk ↦ ?_, fun k hk hmem ↦ ?_⟩
  · exact piecewiseAccuracySchedule_of_mem_upperCutoffSet _ _ _ _ _ _ _ _ _ _
      (by rw [upperCutoffSet_toy_ten]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  · have htr : k ∈ transientSet ρ 10 0 := by
      rw [transientSet_toy_ten_zero]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [piecewiseAccuracySchedule_of_mem_transientSet _ _ _ _ _ _ _ _ _ _ htr]
    have hbk_pos : 0 < toyDistortion k := coordLt_zero_toyDistortion.pos k
    have hak_pos : 0 < (k : ℝ) + 1 := by positivity
    set ω := ((k : ℝ) + 1) * lam / toyDistortion k
    have harg : toyImpact k * -lam / toyDistortion k = -ω := by
      rw [toyImpact_apply]; dsimp [ω]; ring
    have hform : 2 * ω⁻¹ * Real.lambertW (ω / 2) =
        (2 * toyDistortion k / (((k : ℝ) + 1) * lam)) *
          Real.lambertW (((k : ℝ) + 1) * lam / (2 * toyDistortion k)) := by
      dsimp [ω]; field_simp [hbk_pos.ne', hak_pos.ne', hlam.ne']
    rw [harg, invOracleDeriv_polyLogOracleCost (mul_pos hm hδBar) hM_le
      (div_pos (mul_pos hak_pos hlam) hbk_pos) (hform.symm ▸ hmem), hform]

/-- Concrete joint hypothesis verification on `toyImpact`, `toyDistortion`, and
`polyLogOracleCost` ($\bar{\delta} = 10^{-4}$, $m = 1 / 10$, $M = 2$). -/
theorem exists_piecewise_optimalAccuracySchedule_toy :
    ∃ (Nplus Nminus : ℕ) (lamStar : ℝ), Nplus < 80 ∧ Nminus < 80 ∧ Nplus + Nminus ≤ 80 ∧
      piecewiseAccuracySchedule toyImpact toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4)
          (1 / 10) 2 (descendingRank (fun k ↦ toyDistortion k / toyImpact k)) Nplus Nminus
          lamStar ∈
        accuracyFeasibleSet toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4) (1 / 10) 2 ∧
      IsOptimalAccuracySchedule toyImpact toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4)
        (1 / 10) 2
        (piecewiseAccuracySchedule toyImpact toyDistortion polyLogOracleCost ((10 : ℝ)⁻¹ ^ 4)
          (1 / 10) 2 (descendingRank (fun k ↦ toyDistortion k / toyImpact k)) Nplus Nminus
          lamStar) := by
  have hB := isTunableOracleCost_polyLogOracleCost (b := toyDistortion)
    (l := (1 / 10 : ℝ) * (10 : ℝ)⁻¹ ^ 4) (u := 2 * (10 : ℝ)⁻¹ ^ 4)
    coordLt_zero_toyDistortion (by norm_num) (by norm_num)
  obtain ⟨Np, Nm, lamStar, hNp, hNm, hsum, _, _, hfeas, hopt⟩ :=
    exists_piecewise_optimalAccuracySchedule (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) coordLt_zero_toyImpact hB (isDescendingRank_descendingRank _)
  exact ⟨Np, Nm, lamStar, hNp, hNm, hsum, hfeas, hopt⟩

end Papers.arxiv_2309_07787
