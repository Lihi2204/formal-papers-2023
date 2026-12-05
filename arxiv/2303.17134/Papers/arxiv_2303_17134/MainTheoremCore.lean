module

public import Papers.arxiv_2303_17134.MainTheoremSteps

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Local Ball-Density Core Theorem for Rectangular Limsup Sets

This module formalizes the stagewise limsup inclusions (Equation (3.1) and its equality-stage
variant) and the local positive ball-density core theorem (Steps 1–4 of Section 3) from
Dmitry Kleinbock and Baowei Wang, *Measure theoretic laws for limsup sets defined by rectangles*
(`arXiv:2303.17134`).

## Main declarations

- `Papers.arxiv_2303_17134.limsup_rectNeighborhood_subset_rectLimsupSet_of_Ioi`
- `Papers.arxiv_2303_17134.limsup_rectNeighborhood_subset_rectLimsupSet_of_eq_stage`
- `Papers.arxiv_2303_17134.limsup_inter_const`
- `Papers.arxiv_2303_17134.exists_pos_ball_density_limsup_rectNeighborhood`
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_17134

section LimsupInclusions

/-- Equation (3.1) on `(0, ∞)` without requiring finite `β`-sublevel sets: if `ℓ n → ∞` and each
`ψ i` is antitone on `(0, ∞)`, then the stagewise limsup of
`B ∩ ⋃_{α ∈ J_n} Δ(R_α, Ψ(u_n))` is contained in `rectLimsupSet R β ψ ∩ B`. -/
theorem limsup_rectNeighborhood_subset_rectLimsupSet_of_Ioi {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ}
    {ψ : Fin d → ℝ → ℝ} {ℓ u : ℕ → ℝ} (B : Set (∀ i : Fin d, X i))
    (hℓ_top : Tendsto ℓ atTop atTop)
    (hψ_anti : ∀ i, AntitoneOn (ψ i) (Set.Ioi 0)) :
    Filter.limsup (fun n ↦ B ∩ ⋃ α ∈ rectStageIndex β ℓ u n,
      rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop ⊆ rectLimsupSet R β ψ ∩ B := by
  intro x hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop] at hx
  refine ⟨?_, (hx 0).elim fun _ ⟨_, hxB, _⟩ ↦ hxB⟩
  rw [mem_rectLimsupSet_iff]
  intro hfin
  let S : Set J := {α : J | x ∈ rectNeighborhood (R α) (fun i ↦ ψ i (β α))}
  have hbdd : ∃ M : ℝ, ∀ α ∈ S, β α ≤ M := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨0, fun α hα ↦ by rw [hS] at hα; exact hα.elim⟩
    · obtain ⟨M, hM⟩ := (hfin.image β).bddAbove
      exact ⟨M, fun α hα ↦ hM ⟨α, hα, rfl⟩⟩
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hℓ_top.eventually_gt_atTop (max M 0))
  obtain ⟨n, hn, -, hxU⟩ := hx n₀
  simp only [mem_iUnion, exists_prop] at hxU
  obtain ⟨α, hα_stage, hα_mem⟩ := hxU
  have hℓ_gt : max M 0 < ℓ n := hn₀ n hn
  have hβα_pos : (0 : ℝ) < β α := (le_max_right M 0).trans_lt (hℓ_gt.trans_le hα_stage.1)
  have hun_pos : (0 : ℝ) < u n := hβα_pos.trans_le hα_stage.2
  have hmemS : α ∈ S := rectNeighborhood_mono (fun i ↦
    hψ_anti i hβα_pos hun_pos hα_stage.2) hα_mem
  have hle : β α ≤ M := hM α hmemS
  have hM_lt : M < β α := (le_max_left M 0).trans_lt (hℓ_gt.trans_le hα_stage.1)
  linarith

/-- Stagewise limsup inclusion when `ℓ = u`, requiring neither monotonicity of `ψ` nor finite
`β`-sublevel sets (Section 3, remark following Equation (3.1)). -/
theorem limsup_rectNeighborhood_subset_rectLimsupSet_of_eq_stage {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ}
    {ψ : Fin d → ℝ → ℝ} {u : ℕ → ℝ} (B : Set (∀ i : Fin d, X i))
    (hu_top : Tendsto u atTop atTop) :
    Filter.limsup (fun n ↦ B ∩ ⋃ α ∈ rectStageIndex β u u n,
      rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop ⊆ rectLimsupSet R β ψ ∩ B := by
  intro x hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop] at hx
  refine ⟨?_, (hx 0).elim fun _ ⟨_, hxB, _⟩ ↦ hxB⟩
  rw [mem_rectLimsupSet_iff]
  intro hfin
  let S : Set J := {α : J | x ∈ rectNeighborhood (R α) (fun i ↦ ψ i (β α))}
  have hbdd : ∃ M : ℝ, ∀ α ∈ S, β α ≤ M := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨0, fun α hα ↦ by rw [hS] at hα; exact hα.elim⟩
    · obtain ⟨M, hM⟩ := (hfin.image β).bddAbove
      exact ⟨M, fun α hα ↦ hM ⟨α, hα, rfl⟩⟩
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hu_top.eventually_gt_atTop M)
  obtain ⟨n, hn, -, hxU⟩ := hx n₀
  simp only [mem_iUnion, exists_prop] at hxU
  obtain ⟨α, hα_stage, hα_mem⟩ := hxU
  have hβα : β α = u n := le_antisymm hα_stage.2 hα_stage.1
  have hmemS : α ∈ S := by simpa [S, hβα] using hα_mem
  have hle : β α ≤ M := hM α hmemS
  have hgt : M < u n := hn₀ n hn
  linarith

/-- Distributing a constant set intersection outside `Filter.limsup` along `atTop`. -/
theorem limsup_inter_const {Ω : Type*} (B : Set Ω) (G : ℕ → Set Ω) :
    Filter.limsup (fun n ↦ B ∩ G n) atTop = B ∩ Filter.limsup G atTop := by
  ext x
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_inter_iff,
    mem_iInter, mem_iUnion, exists_prop]
  constructor
  · intro h
    exact ⟨(h 0).elim fun _ ⟨_, hxB, _⟩ ↦ hxB, fun N ↦
      (h N).elim fun n ⟨hn, _, hxn⟩ ↦ ⟨n, hn, hxn⟩⟩
  · rintro ⟨hxB, hG⟩ N
    obtain ⟨n, hn, hxn⟩ := hG N
    exact ⟨n, hn, hxB, hxn⟩

private lemma limsup_nat_add_subset {Ω : Type*} (E G : ℕ → Set Ω) (N₀ : ℕ)
    (hsub : ∀ k : ℕ, E k ⊆ G (k + N₀)) :
    Filter.limsup E atTop ⊆ Filter.limsup G atTop := by
  intro x hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx ⊢
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop] at hx ⊢
  intro N
  obtain ⟨k, hk, hxk⟩ := hx N
  exact ⟨k + N₀, by omega, hsub k hxk⟩

end LimsupInclusions

/-! ### Local Ball-Density Core Theorem (Steps 1–4 of Section 3) -/

section LocalBallDensityCore

private lemma isTupleLambdaRegular_scale {d : ℕ} {lam c : ℝ} {φ : Fin d → ℝ → ℝ}
    {u : ℕ → ℝ} (hc : 0 < c) (h : IsTupleLambdaRegular lam φ u) :
    IsTupleLambdaRegular lam (fun i t ↦ c * φ i t) u := by
  obtain ⟨h0, h1, hstep⟩ := isTupleLambdaRegular_iff.mp h
  refine ⟨h0, h1, fun i ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hstep i
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hle := mul_le_mul_of_nonneg_left (hn₀ n hn) hc.le
  linarith

private lemma pairwiseDisjoint_rectBall_piFinset {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] {C : ∀ i : Fin d, Finset (X i)} {r : Fin d → ℝ}
    (hdisj : ∀ i : Fin d, (C i : Set (X i)).PairwiseDisjoint (fun z ↦ Metric.ball z (r i))) :
    (Fintype.piFinset C : Set (∀ i : Fin d, X i)).PairwiseDisjoint (fun z ↦ rectBall z r) := by
  intro z₁ hz₁ z₂ hz₂ hne
  change Disjoint (rectBall z₁ r) (rectBall z₂ r)
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hex : ∃ i : Fin d, z₁ i ≠ z₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have hz₁i : z₁ i ∈ (C i : Set (X i)) := (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hz₁)) i
  have hz₂i : z₂ i ∈ (C i : Set (X i)) := (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hz₂)) i
  exact Set.disjoint_left.mp (hdisj i hz₁i hz₂i hi)
    (mem_rectBall_iff.mp hy₁ i) (mem_rectBall_iff.mp hy₂ i)

private lemma measureReal_pi_rectBall_inter {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    (z z' : ∀ i : Fin d, X i) (r r' : Fin d → ℝ) :
    (Measure.pi μ).real (rectBall z r ∩ rectBall z' r') =
      ∏ i : Fin d, (μ i).real (Metric.ball (z i) (r i) ∩ Metric.ball (z' i) (r' i)) := by
  have hinter : rectBall z r ∩ rectBall z' r' =
      Set.univ.pi (fun i ↦ Metric.ball (z i) (r i) ∩ Metric.ball (z' i) (r' i)) := by
    ext y
    simp only [Set.mem_inter_iff, mem_rectBall_iff, Set.mem_univ_pi, forall_and]
  rw [Measure.real_def, hinter, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma step3_pair_algebra {d : ℕ} (I₁ I₂ : Finset (Fin d))
    (hpart : ∀ i : Fin d, i ∈ I₁ ↔ i ∉ I₂)
    {r_B : ℝ} {ρ_m ψ'_m ρ_n ψ'_n δ κ : Fin d → ℝ}
    (hr_B : 0 < r_B) (hρ_m : ∀ i, 0 < ρ_m i) (hψ'_m : ∀ i, 0 < ψ'_m i)
    (hρ_n : ∀ i, 0 < ρ_n i) (hψ'_n : ∀ i, 0 < ψ'_n i) :
    (∏ i : Fin d, (r_B / ρ_m i) ^ δ i * (ρ_m i / ψ'_m i) ^ (δ i * κ i)) *
        (∏ i ∈ I₁, (ψ'_m i / ρ_n i) ^ δ i) *
        (∏ i : Fin d, if i ∈ I₁ then ρ_n i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))
          else ψ'_m i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))) =
      (∏ i : Fin d, r_B ^ δ i) *
        ((∏ i ∈ I₁, (ψ'_m i / ρ_m i) ^ (δ i * (1 - κ i))) *
          (∏ i ∈ I₂, (ρ_n i / ρ_m i) ^ (δ i * (1 - κ i))) *
          (∏ i : Fin d, (ψ'_n i / ρ_n i) ^ (δ i * (1 - κ i)))) := by
  have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i hi ↦ (hpart i).mp hi
  have huniv : I₁ ∪ I₂ = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hi : i ∈ I₂
    · exact Or.inr hi
    · exact Or.inl ((hpart i).mpr hi)
  have hsplit : ∀ f : Fin d → ℝ,
      ∏ i : Fin d, f i = (∏ i ∈ I₁, f i) * (∏ i ∈ I₂, f i) := fun f ↦ by
    rw [← huniv, Finset.prod_union hdisj]
  have hI₁_eq : (∏ i ∈ I₁, (r_B / ρ_m i) ^ δ i * (ρ_m i / ψ'_m i) ^ (δ i * κ i)) *
      (∏ i ∈ I₁, (ψ'_m i / ρ_n i) ^ δ i) *
      (∏ i ∈ I₁, if i ∈ I₁ then ρ_n i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))
        else ψ'_m i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))) =
      (∏ i ∈ I₁, r_B ^ δ i) * (∏ i ∈ I₁, (ψ'_m i / ρ_m i) ^ (δ i * (1 - κ i))) *
      (∏ i ∈ I₁, (ψ'_n i / ρ_n i) ^ (δ i * (1 - κ i))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [hi, ↓reduceIte]
    rw [Real.div_rpow hr_B.le (hρ_m i).le, Real.div_rpow (hρ_m i).le (hψ'_m i).le,
      Real.div_rpow (hψ'_m i).le (hρ_n i).le, Real.div_rpow (hψ'_m i).le (hρ_m i).le,
      Real.div_rpow (hψ'_n i).le (hρ_n i).le]
    have hsplit_ρm : ρ_m i ^ δ i = ρ_m i ^ (δ i * κ i) * ρ_m i ^ (δ i * (1 - κ i)) := by
      rw [← Real.rpow_add (hρ_m i)]; congr 1; ring
    have hsplit_ψm : ψ'_m i ^ δ i = ψ'_m i ^ (δ i * κ i) * ψ'_m i ^ (δ i * (1 - κ i)) := by
      rw [← Real.rpow_add (hψ'_m i)]; congr 1; ring
    have hsplit_ρn : ρ_n i ^ δ i = ρ_n i ^ (δ i * κ i) * ρ_n i ^ (δ i * (1 - κ i)) := by
      rw [← Real.rpow_add (hρ_n i)]; congr 1; ring
    rw [hsplit_ρm, hsplit_ψm, hsplit_ρn]
    have h1 : ρ_m i ^ (δ i * κ i) ≠ 0 := (Real.rpow_pos_of_pos (hρ_m i) _).ne'
    have h2 : ρ_m i ^ (δ i * (1 - κ i)) ≠ 0 := (Real.rpow_pos_of_pos (hρ_m i) _).ne'
    have h3 : ψ'_m i ^ (δ i * κ i) ≠ 0 := (Real.rpow_pos_of_pos (hψ'_m i) _).ne'
    have h4 : ρ_n i ^ (δ i * κ i) ≠ 0 := (Real.rpow_pos_of_pos (hρ_n i) _).ne'
    have h5 : ρ_n i ^ (δ i * (1 - κ i)) ≠ 0 := (Real.rpow_pos_of_pos (hρ_n i) _).ne'
    field_simp [h1, h2, h3, h4, h5]
  have hI₂_eq : (∏ i ∈ I₂, (r_B / ρ_m i) ^ δ i * (ρ_m i / ψ'_m i) ^ (δ i * κ i)) *
      (∏ i ∈ I₂, if i ∈ I₁ then ρ_n i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))
        else ψ'_m i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))) =
      (∏ i ∈ I₂, r_B ^ δ i) * (∏ i ∈ I₂, (ρ_n i / ρ_m i) ^ (δ i * (1 - κ i))) *
      (∏ i ∈ I₂, (ψ'_n i / ρ_n i) ^ (δ i * (1 - κ i))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hni : i ∉ I₁ := fun h ↦ (hpart i).mp h hi
    simp only [hni, ↓reduceIte]
    rw [Real.div_rpow hr_B.le (hρ_m i).le, Real.div_rpow (hρ_m i).le (hψ'_m i).le,
      Real.div_rpow (hρ_n i).le (hρ_m i).le, Real.div_rpow (hψ'_n i).le (hρ_n i).le]
    have hsplit_ρm : ρ_m i ^ δ i = ρ_m i ^ (δ i * κ i) * ρ_m i ^ (δ i * (1 - κ i)) := by
      rw [← Real.rpow_add (hρ_m i)]; congr 1; ring
    rw [hsplit_ρm]
    have h1 : ρ_m i ^ (δ i * κ i) ≠ 0 := (Real.rpow_pos_of_pos (hρ_m i) _).ne'
    have h2 : ρ_m i ^ (δ i * (1 - κ i)) ≠ 0 := (Real.rpow_pos_of_pos (hρ_m i) _).ne'
    have h3 : ψ'_m i ^ (δ i * κ i) ≠ 0 := (Real.rpow_pos_of_pos (hψ'_m i) _).ne'
    have h4 : ρ_n i ^ (δ i * (1 - κ i)) ≠ 0 := (Real.rpow_pos_of_pos (hρ_n i) _).ne'
    field_simp [h1, h2, h3, h4]
  rw [hsplit (fun i ↦ (r_B / ρ_m i) ^ δ i * (ρ_m i / ψ'_m i) ^ (δ i * κ i)),
    hsplit (fun i ↦ if i ∈ I₁ then ρ_n i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))
      else ψ'_m i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))),
    hsplit (fun i ↦ r_B ^ δ i),
    hsplit (fun i ↦ (ψ'_n i / ρ_n i) ^ (δ i * (1 - κ i)))]
  calc
    ((∏ i ∈ I₁, (r_B / ρ_m i) ^ δ i * (ρ_m i / ψ'_m i) ^ (δ i * κ i)) *
        (∏ i ∈ I₂, (r_B / ρ_m i) ^ δ i * (ρ_m i / ψ'_m i) ^ (δ i * κ i))) *
        (∏ i ∈ I₁, (ψ'_m i / ρ_n i) ^ δ i) *
        ((∏ i ∈ I₁, if i ∈ I₁ then ρ_n i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))
          else ψ'_m i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))) *
        (∏ i ∈ I₂, if i ∈ I₁ then ρ_n i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))
          else ψ'_m i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))))
      = ((∏ i ∈ I₁, (r_B / ρ_m i) ^ δ i * (ρ_m i / ψ'_m i) ^ (δ i * κ i)) *
          (∏ i ∈ I₁, (ψ'_m i / ρ_n i) ^ δ i) *
          (∏ i ∈ I₁, if i ∈ I₁ then ρ_n i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))
            else ψ'_m i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i)))) *
        ((∏ i ∈ I₂, (r_B / ρ_m i) ^ δ i * (ρ_m i / ψ'_m i) ^ (δ i * κ i)) *
          (∏ i ∈ I₂, if i ∈ I₁ then ρ_n i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i))
            else ψ'_m i ^ (δ i * κ i) * ψ'_n i ^ (δ i * (1 - κ i)))) := by ring
    _ = ((∏ i ∈ I₁, r_B ^ δ i) * (∏ i ∈ I₁, (ψ'_m i / ρ_m i) ^ (δ i * (1 - κ i))) *
          (∏ i ∈ I₁, (ψ'_n i / ρ_n i) ^ (δ i * (1 - κ i)))) *
        ((∏ i ∈ I₂, r_B ^ δ i) * (∏ i ∈ I₂, (ρ_n i / ρ_m i) ^ (δ i * (1 - κ i))) *
          (∏ i ∈ I₂, (ψ'_n i / ρ_n i) ^ (δ i * (1 - κ i)))) := by rw [hI₁_eq, hI₂_eq]
    _ = ((∏ i ∈ I₁, r_B ^ δ i) * (∏ i ∈ I₂, r_B ^ δ i)) *
          ((∏ i ∈ I₁, (ψ'_m i / ρ_m i) ^ (δ i * (1 - κ i))) *
            (∏ i ∈ I₂, (ρ_n i / ρ_m i) ^ (δ i * (1 - κ i))) *
            ((∏ i ∈ I₁, (ψ'_n i / ρ_n i) ^ (δ i * (1 - κ i))) *
              (∏ i ∈ I₂, (ψ'_n i / ρ_n i) ^ (δ i * (1 - κ i))))) := by ring

private lemma step3_decay_prod_le {d : ℕ} {I₂ : Finset (Fin d)}
    {f g : Fin d → ℝ} {δ κ : Fin d → ℝ} {lam e₀ : ℝ} {gap : ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ : ∀ i, 0 ≤ δ i) (hκ1 : ∀ i, κ i < 1)
    (hf_pos : ∀ i, 0 < f i) (hg_pos : ∀ i, 0 < g i)
    (hdec : ∀ i, g i ≤ lam ^ gap * f i)
    (he₀_le : ∀ i, 0 < δ i → e₀ ≤ δ i * (1 - κ i))
    (hI₂_pos : (I₂.filter (fun i ↦ 0 < δ i)).Nonempty) :
    ∏ i ∈ I₂, (g i / f i) ^ (δ i * (1 - κ i)) ≤ (lam ^ e₀) ^ gap := by
  obtain ⟨i₀, hi₀_mem⟩ := hI₂_pos
  have hi₀ : i₀ ∈ I₂ := (Finset.mem_filter.mp hi₀_mem).1
  have hδi₀ : 0 < δ i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hpow_pos : 0 < lam ^ gap := pow_pos hlam0 gap
  have hpow_le1 : lam ^ gap ≤ 1 := pow_le_one₀ hlam0.le hlam1.le
  have hratio_le : ∀ i, g i / f i ≤ lam ^ gap := fun i ↦
    (div_le_iff₀ (hf_pos i)).mpr (hdec i)
  have hterm_le1 : ∀ i ∈ I₂, (g i / f i) ^ (δ i * (1 - κ i)) ≤ 1 := fun i _ ↦
    Real.rpow_le_one (div_nonneg (hg_pos i).le (hf_pos i).le)
      ((hratio_le i).trans hpow_le1) (mul_nonneg (hδ i) (sub_nonneg.mpr (hκ1 i).le))
  have hterm_i₀ : (g i₀ / f i₀) ^ (δ i₀ * (1 - κ i₀)) ≤ (lam ^ e₀) ^ gap := by
    have h1 : (g i₀ / f i₀) ^ (δ i₀ * (1 - κ i₀)) ≤ (lam ^ gap) ^ (δ i₀ * (1 - κ i₀)) :=
      Real.rpow_le_rpow (div_nonneg (hg_pos i₀).le (hf_pos i₀).le) (hratio_le i₀)
        (mul_nonneg (hδ i₀) (sub_nonneg.mpr (hκ1 i₀).le))
    have h2 : (lam ^ gap) ^ (δ i₀ * (1 - κ i₀)) ≤ (lam ^ gap) ^ e₀ :=
      Real.rpow_le_rpow_of_exponent_ge hpow_pos hpow_le1 (he₀_le i₀ hδi₀)
    have h3 : (lam ^ gap) ^ e₀ = (lam ^ e₀) ^ gap := by
      rw [← Real.rpow_natCast lam gap, ← Real.rpow_mul hlam0.le,
        ← Real.rpow_natCast (lam ^ e₀) gap, ← Real.rpow_mul hlam0.le, mul_comm]
    exact (h1.trans h2).trans_eq h3
  rw [← Finset.mul_prod_erase I₂ _ hi₀]
  have hrest_le1 : ∏ i ∈ I₂.erase i₀, (g i / f i) ^ (δ i * (1 - κ i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ Real.rpow_nonneg (div_nonneg (hg_pos i).le (hf_pos i).le) _)
      (fun i hi ↦ hterm_le1 i (Finset.mem_of_mem_erase hi))
  have hrest_nn : 0 ≤ ∏ i ∈ I₂.erase i₀, (g i / f i) ^ (δ i * (1 - κ i)) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (div_nonneg (hg_pos i).le (hf_pos i).le) _
  have hpos_rhs : 0 ≤ (lam ^ e₀) ^ gap := pow_nonneg (Real.rpow_nonneg hlam0.le _) _
  have := mul_le_mul hterm_i₀ hrest_le1 hrest_nn hpos_rhs
  simpa using this

/-- **Local ball-density core theorem (Steps 1–4 of Section 3)**: given local Ahlfors regularity,
local `κ`-scaling, and local rectangular ubiquity on open subdomains `U i ⊆ X i`, together with
`λ`-regularity of either `ρ` or `ψ`, `ψ(u_n) ≤ ρ(u_n)` eventually, and divergence of
`∑ ∏_i (ψ_i(u_n) / ρ_i(u_n))^{δ_i(1 - κ_i)}`, there is a uniform density constant `c > 0`
(independent of `x₀` and `r_B`) such that for every small ball `B(x₀, r_B)` with
`B(x₀ i, 2 r_B) ⊆ U i`, the stagewise limsup of `B(x₀, r_B) ∩ ⋃_{α ∈ J_n} Δ(R_α, Ψ(u_n))` has
measure at least `c * Measure.pi μ (B(x₀, r_B))`. -/
theorem exists_pos_ball_density_limsup_rectNeighborhood {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, OpensMeasurableSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {ℓ u : ℕ → ℝ}
    {ρ ψ : Fin d → ℝ → ℝ} {δ κ : Fin d → ℝ} {U : ∀ i : Fin d, Set (X i)}
    {C_ahl r_ahl c_sc r_sc c_ub lam : ℝ}
    (hC_ahl : 0 < C_ahl) (hr_ahl : 0 < r_ahl) (hc_sc : 0 < c_sc) (hr_sc : 0 < r_sc)
    (hc_ub : 0 < c_ub) (hδ : ∀ i, 0 ≤ δ i) (hκ0 : ∀ i, 0 ≤ κ i) (hκ1 : ∀ i, κ i < 1)
    (hAhl : ∀ i, ∀ x ∈ U i, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ U i → r < r_ahl →
      ENNReal.ofReal (C_ahl⁻¹ * r ^ δ i) ≤ μ i (Metric.ball x r) ∧
        μ i (Metric.ball x r) ≤ ENNReal.ofReal (C_ahl * r ^ δ i))
    (hSc : ∀ i α, ∀ x ∈ R α i ∩ U i, ∀ r ε : ℝ, 0 < ε → ε < r → Metric.ball x r ⊆ U i →
      r < r_sc →
      ENNReal.ofReal (c_sc⁻¹ * r ^ (δ i * κ i) * ε ^ (δ i * (1 - κ i))) ≤
        μ i (Metric.ball x r ∩ Metric.thickening ε (R α i)) ∧
      μ i (Metric.ball x r ∩ Metric.thickening ε (R α i)) ≤
        ENNReal.ofReal (c_sc * r ^ (δ i * κ i) * ε ^ (δ i * (1 - κ i))))
    (hUb : ∀ (x : ∀ i : Fin d, X i) (r : ℝ), 0 < r → (∀ i, Metric.ball (x i) r ⊆ U i) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ENNReal.ofReal c_ub * Measure.pi μ (Metric.ball x r) ≤
        Measure.pi μ (Metric.ball x r ∩
          ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) (fun i ↦ ρ i (u n))))
    (hρ_pos : ∀ i n, 0 < ρ i (u n)) (hψ_pos : ∀ i n, 0 < ψ i (u n))
    (hρ_zero : ∀ i, Tendsto (fun n ↦ ρ i (u n)) atTop (𝓝 0))
    (hψ_le_ρ : ∀ᶠ n in atTop, ∀ i, ψ i (u n) ≤ ρ i (u n))
    (hlam : IsTupleLambdaRegular lam ρ u ∨ IsTupleLambdaRegular lam ψ u)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin d, (ψ i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)))) :
    ∃ c > 0, ∀ (x₀ : ∀ i : Fin d, X i) (r_B : ℝ), 0 < r_B → r_B < min r_ahl r_sc →
      (∀ i, Metric.ball (x₀ i) (2 * r_B) ⊆ U i) →
      ENNReal.ofReal c * Measure.pi μ (Metric.ball x₀ r_B) ≤
        Measure.pi μ (Filter.limsup (fun n ↦ Metric.ball x₀ r_B ∩
          ⋃ α ∈ rectStageIndex β ℓ u n,
            rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop) := by
  classical
  -- Rescale `ψ` by `1/16` so `16 * ψ' ≤ ρ` eventually.
  let ψ' : Fin d → ℝ → ℝ := fun i t ↦ (1 / 16 : ℝ) * ψ i t
  have hψ'_pos : ∀ i n, 0 < ψ' i (u n) := fun i n ↦ mul_pos (by norm_num) (hψ_pos i n)
  have hψ'_lt_ψ : ∀ i n, ψ' i (u n) < ψ i (u n) := fun i n ↦ by
    dsimp only [ψ']; linarith [hψ_pos i n]
  have h16_ev : ∀ᶠ n in atTop, ∀ i, 16 * ψ' i (u n) ≤ ρ i (u n) :=
    hψ_le_ρ.mono fun n hn i ↦ by dsimp only [ψ']; linarith [hn i]
  have hlam' : IsTupleLambdaRegular lam ρ u ∨ IsTupleLambdaRegular lam ψ' u :=
    hlam.elim Or.inl (fun h ↦ Or.inr (isTupleLambdaRegular_scale (by norm_num) h))
  -- Uniform geometric-decay parameters independent of `x₀` and `r_B`.
  have hlam_bounds : 0 < lam ∧ lam < 1 ∧ ∃ n₀_lam : ℕ,
      (∀ i m n, n₀_lam ≤ m → m ≤ n → ρ i (u n) ≤ lam ^ (n - m) * ρ i (u m)) ∨
      (∀ i m n, n₀_lam ≤ m → m ≤ n → ψ' i (u n) ≤ lam ^ (n - m) * ψ' i (u m)) := by
    rcases hlam' with hρ | hψ'
    · obtain ⟨h0, h1, n₀, hdec⟩ := le_pow_mul_of_isTupleLambdaRegular hρ
      exact ⟨h0, h1, n₀, Or.inl hdec⟩
    · obtain ⟨h0, h1, n₀, hdec⟩ := le_pow_mul_of_isTupleLambdaRegular hψ'
      exact ⟨h0, h1, n₀, Or.inr hdec⟩
  obtain ⟨hlam0, hlam1, n₀_lam, hlam_dec⟩ := hlam_bounds
  let e_set : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ 0 < δ i)
  let e₀ : ℝ := if hne : e_set.Nonempty then e_set.inf' hne (fun i ↦ δ i * (1 - κ i)) else 1
  have he₀_pos : 0 < e₀ := by
    dsimp only [e₀]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro i hi
      exact mul_pos (Finset.mem_filter.mp hi).2 (sub_pos.mpr (hκ1 i))
    · exact zero_lt_one
  have he₀_le : ∀ i : Fin d, 0 < δ i → e₀ ≤ δ i * (1 - κ i) := fun i hi ↦ by
    have hmem : i ∈ e_set := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hne : e_set.Nonempty := ⟨i, hmem⟩
    dsimp only [e₀]
    simp only [hne, ↓reduceDIte]
    exact Finset.inf'_le (fun j ↦ δ j * (1 - κ j)) hmem
  let η : ℝ := lam ^ e₀
  have hη0 : 0 ≤ η := Real.rpow_nonneg hlam0.le e₀
  have hη1 : η < 1 := Real.rpow_lt_one hlam0.le hlam1 he₀_pos
  -- Uniform geometric constants independent of `x₀` and `r_B`.
  let K_A_low : ℝ := c_ub * C_ahl⁻¹ ^ (2 * d) * ∏ i : Fin d, (10 : ℝ) ^ (-δ i)
  let k_C_low : Fin d → ℝ := fun i ↦
    (C_ahl * c_sc)⁻¹ * (2 : ℝ) ^ (-(δ i * κ i)) * (5 : ℝ) ^ (-δ i)
  let K_low : ℝ := K_A_low * (∏ i : Fin d, k_C_low i) * C_ahl⁻¹ ^ d
  let K_coord : Fin d → ℝ := fun i ↦ max (c_sc * (5 : ℝ) ^ (δ i * κ i)) C_ahl
  let K_sc_all : ℝ := ∏ i : Fin d, K_coord i
  let K_pair : ℝ := C_ahl ^ (2 * d) * (C_ahl * c_sc) ^ d * C_ahl ^ (2 * d) *
    (∏ i : Fin d, (3 : ℝ) ^ δ i) * K_sc_all
  let C₁ : ℝ := K_pair * C_ahl ^ d * K_low⁻¹ ^ 2
  let C₂ : ℝ := K_pair * K_low⁻¹
  have hK_A_low : 0 < K_A_low := mul_pos (mul_pos hc_ub (pow_pos (inv_pos.mpr hC_ahl) _))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by norm_num) _)
  have hk_C_low : ∀ i, 0 < k_C_low i := fun i ↦
    mul_pos (mul_pos (inv_pos.mpr (mul_pos hC_ahl hc_sc))
      (Real.rpow_pos_of_pos zero_lt_two _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hK_low : 0 < K_low := mul_pos (mul_pos hK_A_low (Finset.prod_pos fun i _ ↦ hk_C_low i))
    (pow_pos (inv_pos.mpr hC_ahl) _)
  have hK_coord_pos : ∀ i, 0 < K_coord i := fun i ↦ lt_of_lt_of_le hC_ahl (le_max_right _ _)
  have hK_sc_all : 0 < K_sc_all := Finset.prod_pos fun i _ ↦ hK_coord_pos i
  have hK_pair : 0 < K_pair := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hC_ahl _)
    (pow_pos (mul_pos hC_ahl hc_sc) _)) (pow_pos hC_ahl _))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by norm_num) _)) hK_sc_all
  have hC₁ : 0 < C₁ := mul_pos (mul_pos hK_pair (pow_pos hC_ahl _)) (pow_pos (inv_pos.mpr hK_low) _)
  have hC₂ : 0 ≤ C₂ := (mul_pos hK_pair (inv_pos.mpr hK_low)).le
  -- Divergence of the rescaled series `∑ a n`.
  let a : ℕ → ℝ := fun n ↦ ∏ i : Fin d, (ψ' i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i))
  have ha_div : ¬ Summable a := by
    intro hsum
    apply hdiv
    let sfac : ℝ := ∏ i : Fin d, (16 : ℝ) ^ (δ i * (1 - κ i))
    have hfac_eq : ∀ n, ∏ i : Fin d, (ψ i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)) =
        sfac * a n := fun n ↦ by
      dsimp only [sfac, a]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.mul_rpow (by norm_num) (div_nonneg (hψ'_pos i n).le (hρ_pos i n).le)]
      congr 1; dsimp only [ψ']; ring
    simp_rw [hfac_eq]
    exact hsum.mul_left sfac
  -- Uniform density constant `c = (3 * C₁)⁻¹`.
  refine ⟨(3 * C₁)⁻¹, inv_pos.mpr (by linarith), fun x₀ r_B hr_B hr_B_lt hU_sub ↦ ?_⟩
  let B := Metric.ball x₀ r_B
  let B_meas : ℝ := (Measure.pi μ).real B
  let B_vol : ℝ := ∏ i : Fin d, r_B ^ δ i
  have hr_B_ahl : r_B < r_ahl := hr_B_lt.trans_le (min_le_left _ _)
  have hB_vol_pos : 0 < B_vol := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos hr_B _
  have hB_sub_U : ∀ i, Metric.ball (x₀ i) r_B ⊆ U i := fun i ↦
    (Metric.ball_subset_ball (by linarith)).trans (hU_sub i)
  have hx₀_U : ∀ i, x₀ i ∈ U i := fun i ↦ hB_sub_U i (Metric.mem_ball_self hr_B)
  have hB_meas_bounds : C_ahl⁻¹ ^ d * B_vol ≤ B_meas ∧ B_meas ≤ C_ahl ^ d * B_vol := by
    have hlow_enn : ENNReal.ofReal (C_ahl⁻¹ ^ d * B_vol) ≤ Measure.pi μ B := by
      dsimp only [B, B_vol]
      rw [ball_eq_rectBall hr_B, measure_pi_rectBall,
        show C_ahl⁻¹ ^ d = ∏ _i : Fin d, C_ahl⁻¹ by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          mul_nonneg (inv_nonneg.mpr hC_ahl.le) (Real.rpow_nonneg hr_B.le _)]
      exact Finset.prod_le_prod fun i _ ↦
        (hAhl i (x₀ i) (hx₀_U i) r_B hr_B (hB_sub_U i) hr_B_ahl).1
    have hup_enn : Measure.pi μ B ≤ ENNReal.ofReal (C_ahl ^ d * B_vol) := by
      dsimp only [B, B_vol]
      rw [ball_eq_rectBall hr_B, measure_pi_rectBall,
        show C_ahl ^ d = ∏ _i : Fin d, C_ahl by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          mul_nonneg hC_ahl.le (Real.rpow_nonneg hr_B.le _)]
      exact Finset.prod_le_prod fun i _ ↦
        (hAhl i (x₀ i) (hx₀_U i) r_B hr_B (hB_sub_U i) hr_B_ahl).2
    have h1 := ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) B) hlow_enn
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_enn
    rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (inv_nonneg.mpr hC_ahl.le) _)
      hB_vol_pos.le)] at h1
    rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hC_ahl.le _) hB_vol_pos.le)] at h2
    exact ⟨h1, h2⟩
  have hB_meas_pos : 0 < B_meas :=
    lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hC_ahl) _) hB_vol_pos) hB_meas_bounds.1
  -- Choose threshold `N_start` so all Steps 1–4 smallness/ubiquity/regularity bounds hold.
  have hsmall_ev : ∀ᶠ n in atTop, ∀ i : Fin d,
      ρ i (u n) < min (r_B / 16) (min r_ahl r_sc / 16) := by
    have hthr : 0 < min (r_B / 16) (min r_ahl r_sc / 16) :=
      lt_min (by positivity) (by positivity)
    have hcoord : ∀ i : Fin d, ∀ᶠ n in atTop,
        ρ i (u n) < min (r_B / 16) (min r_ahl r_sc / 16) := fun i ↦
      (tendsto_order.mp (hρ_zero i)).2 _ hthr
    exact Filter.eventually_all.mpr hcoord
  obtain ⟨n_ub, hn_ub⟩ := hUb x₀ (r_B / 2) (half_pos hr_B) fun i ↦
    (Metric.ball_subset_ball (by linarith)).trans (hU_sub i)
  obtain ⟨N_start, hN_start⟩ := Filter.eventually_atTop.mp
    ((h16_ev.and hsmall_ev).and ((eventually_ge_atTop n_ub).and (eventually_ge_atTop n₀_lam)))
  -- Step 1: big rectangles `A k` for stage `n = k + N_start`.
  have hStep1 : ∀ k : ℕ, ∃ A : Finset (J × (∀ i : Fin d, X i)),
      (∀ p ∈ A, p.1 ∈ rectStageIndex β ℓ u (k + N_start)) ∧
      (∀ p ∈ A, ∀ i, p.2 i ∈ R p.1 i) ∧
      (A : Set (J × (∀ i : Fin d, X i))).PairwiseDisjoint
        (fun p ↦ rectBall p.2 (fun i ↦ ρ i (u (k + N_start)))) ∧
      (∀ p ∈ A, rectBall p.2 (fun i ↦ 5 * ρ i (u (k + N_start))) ⊆ B) ∧
      (A.card : ℝ) ≤ C_ahl ^ (2 * d) * ∏ i : Fin d, (r_B / ρ i (u (k + N_start))) ^ δ i ∧
      K_A_low * (∏ i : Fin d, (r_B / ρ i (u (k + N_start))) ^ δ i) ≤ (A.card : ℝ) := by
    intro k
    have hk := hN_start (k + N_start) (Nat.le_add_left N_start k)
    refine exists_bigRect_finset hC_ahl hc_ub hAhl hr_B hr_B_ahl hU_sub
      (fun i ↦ hρ_pos i _) (fun i ↦ (hk.1.2 i).trans_le
        (min_le_min le_rfl (div_le_div_of_nonneg_right (min_le_left r_ahl r_sc) (by norm_num))))
      (hn_ub _ hk.2.1)
  choose A hA_stage hA_mem hA_disj hA_sub hA_le hA_ge using hStep1
  -- Step 2: shrunk coordinate finsets `C_coord k p i` inside each big rectangle `p ∈ A k`.
  have hStep2 : ∀ (k : ℕ) (p : J × (∀ i : Fin d, X i)) (i : Fin d),
      p ∈ A k → ∃ C : Finset (X i),
        (∀ z ∈ C, z ∈ R p.1 i) ∧
        (C : Set (X i)).PairwiseDisjoint (fun z ↦ Metric.ball z (ψ' i (u (k + N_start)))) ∧
        (∀ z ∈ C, Metric.ball z (5 * ψ' i (u (k + N_start))) ⊆
          Metric.ball (p.2 i) (ρ i (u (k + N_start)))) ∧
        k_C_low i * (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i) ≤
            (C.card : ℝ) ∧
        (C.card : ℝ) ≤ C_ahl * c_sc *
            (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i) := by
    intro k p i hp
    have hk := hN_start (k + N_start) (Nat.le_add_left N_start k)
    have hp_B : p.2 ∈ B := hA_sub k p hp (mem_rectBall_iff.mpr fun j ↦
      Metric.mem_ball_self (mul_pos (by norm_num) (hρ_pos j _)))
    have hp_Bi : p.2 i ∈ Metric.ball (x₀ i) r_B := by
      dsimp only [B] at hp_B
      rw [ball_eq_rectBall hr_B] at hp_B
      exact mem_rectBall_iff.mp hp_B i
    exact exists_shrunkRect_coord_finset (hA_mem k p hp i) hp_Bi (hU_sub i)
      (hρ_pos i _) (hψ'_pos i _) (hk.1.1 i) (hk.1.2 i) hC_ahl hc_sc (hAhl i) (hSc i p.1)
  let C_coord : ℕ → J × (∀ i : Fin d, X i) → ∀ i : Fin d, Finset (X i) := fun k p i ↦
    if hp : p ∈ A k then (hStep2 k p i hp).choose else ∅
  have hC_mem : ∀ k p, p ∈ A k → ∀ i, ∀ z ∈ C_coord k p i, z ∈ R p.1 i := fun k p hp i ↦ by
    simpa [C_coord, hp] using (hStep2 k p i hp).choose_spec.1
  have hC_disj : ∀ k p, p ∈ A k → ∀ i,
      (C_coord k p i : Set (X i)).PairwiseDisjoint
        (fun z ↦ Metric.ball z (ψ' i (u (k + N_start)))) := fun k p hp i ↦ by
    simpa [C_coord, hp] using (hStep2 k p i hp).choose_spec.2.1
  have hC_sub : ∀ k p, p ∈ A k → ∀ i, ∀ z ∈ C_coord k p i,
      Metric.ball z (5 * ψ' i (u (k + N_start))) ⊆
        Metric.ball (p.2 i) (ρ i (u (k + N_start))) := fun k p hp i ↦ by
    simpa [C_coord, hp] using (hStep2 k p i hp).choose_spec.2.2.1
  have hC_ge : ∀ k p, p ∈ A k → ∀ i,
      k_C_low i * (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i) ≤
        ((C_coord k p i).card : ℝ) := fun k p hp i ↦ by
    simpa [C_coord, hp] using (hStep2 k p i hp).choose_spec.2.2.2.1
  have hC_le : ∀ k p, p ∈ A k → ∀ i,
      ((C_coord k p i).card : ℝ) ≤
        C_ahl * c_sc * (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i) :=
    fun k p hp i ↦ by
      simpa [C_coord, hp] using (hStep2 k p i hp).choose_spec.2.2.2.2
  let C_rect : ℕ → J × (∀ i : Fin d, X i) → Finset (∀ i : Fin d, X i) :=
    fun k p ↦ Fintype.piFinset (C_coord k p)
  -- Shifted Cantor-style approximation sets `E k` inside `B ∩ ⋃_{α ∈ J_{k+N_start}} Δ(R_α, Ψ)`.
  let E : ℕ → Set (∀ i : Fin d, X i) := fun k ↦
    ⋃ p ∈ A k, ⋃ z ∈ C_rect k p, rectBall z (fun i ↦ ψ' i (u (k + N_start)))
  have hrect_sub_big : ∀ k p, p ∈ A k → ∀ z ∈ C_rect k p,
      rectBall z (fun i ↦ ψ' i (u (k + N_start))) ⊆
        rectBall p.2 (fun i ↦ ρ i (u (k + N_start))) := fun k p hp z hz y hy ↦
    mem_rectBall_iff.mpr fun i ↦
      hC_sub k p hp i (z i) (Fintype.mem_piFinset.mp hz i)
        (Metric.ball_subset_ball (by linarith [hψ'_pos i (k + N_start)]) (mem_rectBall_iff.mp hy i))
  have hrect_sub_B : ∀ k p, p ∈ A k → ∀ z ∈ C_rect k p,
      rectBall z (fun i ↦ ψ' i (u (k + N_start))) ⊆ B := fun k p hp z hz y hy ↦
    hA_sub k p hp (mem_rectBall_iff.mpr fun i ↦
      Metric.ball_subset_ball (by linarith [hρ_pos i (k + N_start)])
        (mem_rectBall_iff.mp (hrect_sub_big k p hp z hz hy) i))
  have hE_sub : ∀ k : ℕ, E k ⊆ B ∩ ⋃ α ∈ rectStageIndex β ℓ u (k + N_start),
      rectNeighborhood (R α) (fun i ↦ ψ i (u (k + N_start))) := by
    intro k y hy
    simp only [E, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨p, hp, z, hz, hyz⟩ := hy
    refine ⟨hrect_sub_B k p hp z hz hyz, Set.mem_iUnion₂.mpr ⟨p.1, hA_stage k p hp,
      mem_rectNeighborhood_iff.mpr fun i ↦ Metric.mem_thickening_iff.mpr
        ⟨z i, hC_mem k p hp i (z i) (Fintype.mem_piFinset.mp hz i),
          (Metric.mem_ball.mp (mem_rectBall_iff.mp hyz i)).trans (hψ'_lt_ψ i _)⟩⟩⟩
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
    MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦
      MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦ measurableSet_rectBall _ _
  -- Disjointness across all shrunk rectangles `(p, z)` at level `k`.
  have hE_disj_outer : ∀ k : ℕ, (A k : Set _).PairwiseDisjoint
      (fun p ↦ ⋃ z ∈ C_rect k p, rectBall z (fun i ↦ ψ' i (u (k + N_start)))) := by
    intro k p₁ hp₁ p₂ hp₂ hne
    exact (hA_disj k hp₁ hp₂ hne).mono
      (iUnion₂_subset fun z hz ↦ hrect_sub_big k p₁ hp₁ z hz)
      (iUnion₂_subset fun z hz ↦ hrect_sub_big k p₂ hp₂ z hz)
  have hE_real : ∀ k : ℕ, (Measure.pi μ).real (E k) =
      ∑ p ∈ A k, ∑ z ∈ C_rect k p,
        (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u (k + N_start)))) := by
    intro k
    have h1 : Measure.pi μ (E k) =
        ∑ p ∈ A k, Measure.pi μ (⋃ z ∈ C_rect k p, rectBall z (fun i ↦ ψ' i (u (k + N_start)))) :=
      measure_biUnion_finset (hE_disj_outer k) fun _ _ ↦
        MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦ measurableSet_rectBall _ _
    have h2 : ∀ p ∈ A k, Measure.pi μ (⋃ z ∈ C_rect k p,
          rectBall z (fun i ↦ ψ' i (u (k + N_start)))) =
        ∑ z ∈ C_rect k p, Measure.pi μ (rectBall z (fun i ↦ ψ' i (u (k + N_start)))) :=
      fun p hp ↦ measure_biUnion_finset (pairwiseDisjoint_rectBall_piFinset (hC_disj k p hp))
        fun _ _ ↦ measurableSet_rectBall _ _
    rw [Measure.real_def, h1, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [h2 p hp, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  -- Coordinatewise ball inclusions for shrunk rectangles `z ∈ C_rect k p`.
  have hz_ball_sub_U : ∀ k p, p ∈ A k → ∀ z ∈ C_rect k p, ∀ i : Fin d,
      Metric.ball (z i) (ψ' i (u (k + N_start))) ⊆ U i := by
    intro k p hp z hz i y hy
    have hyB : Function.update z i y ∈ B := hrect_sub_B k p hp z hz <|
      mem_rectBall_iff.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Function.update_of_ne hj]; exact Metric.mem_ball_self (hψ'_pos j _)
    dsimp only [B] at hyB
    rw [ball_eq_rectBall hr_B] at hyB
    have hyBi : y ∈ Metric.ball (x₀ i) r_B := by simpa using mem_rectBall_iff.mp hyB i
    exact hB_sub_U i hyBi
  have hz_mem_B : ∀ k p, p ∈ A k → ∀ z ∈ C_rect k p, ∀ i : Fin d,
      z i ∈ Metric.ball (x₀ i) r_B := fun k p hp z hz i ↦ by
    have hzB : z ∈ B := hrect_sub_B k p hp z hz
      (mem_rectBall_iff.mpr fun j ↦ Metric.mem_ball_self (hψ'_pos j _))
    dsimp only [B] at hzB
    rw [ball_eq_rectBall hr_B] at hzB
    exact mem_rectBall_iff.mp hzB i
  -- Two-sided measure estimate for `E k` (lower bound `K_low * B_vol * a (k + N_start)`).
  have hE_low : ∀ k : ℕ, K_low * B_vol * a (k + N_start) ≤ (Measure.pi μ).real (E k) := by
    intro k
    have hk := hN_start (k + N_start) (Nat.le_add_left N_start k)
    have hcell_low : ∀ p ∈ A k, ∀ z ∈ C_rect k p,
        C_ahl⁻¹ ^ d * (∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) ≤
          (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u (k + N_start)))) := by
      intro p hp z hz
      have hψ'_ahl : ∀ i, ψ' i (u (k + N_start)) < r_ahl := fun i ↦ by
        have h1 := hk.1.1 i
        have h2 := (hk.1.2 i).trans_le (min_le_right _ _)
        have h3 : min r_ahl r_sc / 16 ≤ r_ahl / 16 :=
          div_le_div_of_nonneg_right (min_le_left r_ahl r_sc) (by norm_num)
        linarith [hψ'_pos i (k + N_start)]
      have hle : ENNReal.ofReal (C_ahl⁻¹ ^ d * ∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) ≤
          Measure.pi μ (rectBall z (fun i ↦ ψ' i (u (k + N_start)))) := by
        rw [measure_pi_rectBall, show C_ahl⁻¹ ^ d = ∏ _i : Fin d, C_ahl⁻¹ by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
            mul_nonneg (inv_nonneg.mpr hC_ahl.le) (Real.rpow_nonneg (hψ'_pos i _).le _)]
        exact Finset.prod_le_prod fun i _ ↦ (hAhl i (z i)
          (hz_ball_sub_U k p hp z hz i (Metric.mem_ball_self (hψ'_pos i _)))
          (ψ' i (u (k + N_start))) (hψ'_pos i _) (hz_ball_sub_U k p hp z hz i) (hψ'_ahl i)).1
      have htoReal := ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) _) hle
      rwa [← Measure.real_def, ENNReal.toReal_ofReal (mul_nonneg
        (pow_nonneg (inv_nonneg.mpr hC_ahl.le) _)
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hψ'_pos i _).le _))] at htoReal
    have hC_prod_low : ∀ p ∈ A k,
        (∏ i : Fin d, k_C_low i) *
          (∏ i : Fin d, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i)) ≤
        ((C_rect k p).card : ℝ) := fun p hp ↦ by
      rw [show (C_rect k p).card = ∏ i : Fin d, (C_coord k p i).card from
        Fintype.card_piFinset _, Nat.cast_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hk_C_low i).le
        (Real.rpow_nonneg (div_nonneg (hρ_pos i _).le (hψ'_pos i _).le) _))
        fun i _ ↦ hC_ge k p hp i
    have hsum_ge :
        ((A k).card : ℝ) * ((∏ i : Fin d, k_C_low i) *
          (∏ i : Fin d, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i))) *
        (C_ahl⁻¹ ^ d * ∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) ≤
        (Measure.pi μ).real (E k) := by
      rw [hE_real k]
      calc ((A k).card : ℝ) * ((∏ i : Fin d, k_C_low i) *
              (∏ i : Fin d, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i))) *
              (C_ahl⁻¹ ^ d * ∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i)
          = ∑ _p ∈ A k, ((∏ i : Fin d, k_C_low i) *
              (∏ i : Fin d, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i))) *
              (C_ahl⁻¹ ^ d * ∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ p ∈ A k, ((C_rect k p).card : ℝ) *
              (C_ahl⁻¹ ^ d * ∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) :=
            Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hC_prod_low p hp)
              (mul_nonneg (pow_nonneg (inv_nonneg.mpr hC_ahl.le) _)
                (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hψ'_pos i _).le _))
        _ = ∑ p ∈ A k, ∑ _z ∈ C_rect k p,
              (C_ahl⁻¹ ^ d * ∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ A k, ∑ z ∈ C_rect k p,
              (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u (k + N_start)))) :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun z hz ↦ hcell_low p hp z hz
    have halg : (∏ i : Fin d, (r_B / ρ i (u (k + N_start))) ^ δ i) *
        (∏ i : Fin d, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i)) *
        (∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) = B_vol * a (k + N_start) := by
      dsimp only [B_vol, a]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.div_rpow hr_B.le (hρ_pos i _).le,
        Real.div_rpow (hρ_pos i _).le (hψ'_pos i _).le,
        Real.div_rpow (hψ'_pos i _).le (hρ_pos i _).le]
      have h1 : ρ i (u (k + N_start)) ^ δ i =
          ρ i (u (k + N_start)) ^ (δ i * κ i) * ρ i (u (k + N_start)) ^ (δ i * (1 - κ i)) := by
        rw [← Real.rpow_add (hρ_pos i _)]; congr 1; ring
      have h2 : ψ' i (u (k + N_start)) ^ δ i =
          ψ' i (u (k + N_start)) ^ (δ i * κ i) * ψ' i (u (k + N_start)) ^ (δ i * (1 - κ i)) := by
        rw [← Real.rpow_add (hψ'_pos i _)]; congr 1; ring
      rw [h1, h2]
      have hne1 : ρ i (u (k + N_start)) ^ (δ i * κ i) ≠ 0 :=
        (Real.rpow_pos_of_pos (hρ_pos i _) _).ne'
      have hne2 : ρ i (u (k + N_start)) ^ (δ i * (1 - κ i)) ≠ 0 :=
        (Real.rpow_pos_of_pos (hρ_pos i _) _).ne'
      have hne3 : ψ' i (u (k + N_start)) ^ (δ i * κ i) ≠ 0 :=
        (Real.rpow_pos_of_pos (hψ'_pos i _) _).ne'
      field_simp [hne1, hne2, hne3]
    have hstep : K_A_low * (∏ i : Fin d, (r_B / ρ i (u (k + N_start))) ^ δ i) *
        ((∏ i : Fin d, k_C_low i) *
          (∏ i : Fin d, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i))) *
        (C_ahl⁻¹ ^ d * ∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) ≤
        ((A k).card : ℝ) * ((∏ i : Fin d, k_C_low i) *
          (∏ i : Fin d, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i))) *
        (C_ahl⁻¹ ^ d * ∏ i : Fin d, ψ' i (u (k + N_start)) ^ δ i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA_ge k)
        (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hk_C_low i).le)
          (Finset.prod_nonneg fun i _ ↦
            Real.rpow_nonneg (div_nonneg (hρ_pos i _).le (hψ'_pos i _).le) _)))
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr hC_ahl.le) _)
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hψ'_pos i _).le _))
    refine le_of_eq_of_le ?_ (hstep.trans hsum_ge)
    dsimp only [K_low]
    calc K_A_low * (∏ i, k_C_low i) * C_ahl⁻¹ ^ d * B_vol * a (k + N_start)
        = K_A_low * (∏ i, k_C_low i) * C_ahl⁻¹ ^ d * (B_vol * a (k + N_start)) := by ring
      _ = K_A_low * (∏ i, k_C_low i) * C_ahl⁻¹ ^ d *
            ((∏ i, (r_B / ρ i (u (k + N_start))) ^ δ i) *
              (∏ i, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i)) *
              (∏ i, ψ' i (u (k + N_start)) ^ δ i)) := by rw [← halg]
      _ = K_A_low * (∏ i, (r_B / ρ i (u (k + N_start))) ^ δ i) *
            ((∏ i, k_C_low i) *
              (∏ i, (ρ i (u (k + N_start)) / ψ' i (u (k + N_start))) ^ (δ i * κ i))) *
            (C_ahl⁻¹ ^ d * ∏ i, ψ' i (u (k + N_start)) ^ δ i) := by ring
  have hE_div : ¬ Summable (fun k : ℕ ↦ (Measure.pi μ).real (E k)) := by
    intro hsum
    apply ha_div
    rw [← summable_nat_add_iff N_start]
    have hcoeff : 0 < K_low * B_vol := mul_pos hK_low hB_vol_pos
    have hle : ∀ k, K_low * B_vol * a (k + N_start) ≤ (Measure.pi μ).real (E k) := hE_low
    have hsum' := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hcoeff.le
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (div_nonneg (hψ'_pos i _).le
        (hρ_pos i _).le) _)) hle hsum
    have hmul := hsum'.mul_left (K_low * B_vol)⁻¹
    refine hmul.congr fun k ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hcoeff.ne', one_mul]
  -- Step 3: pairwise intersection upper bound for `k₁ < k₂`.
  have hpair_raw : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      let m := k₁ + N_start
      let n := k₂ + N_start
      let I₁ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ρ i (u n) ≤ ψ' i (u m))
      let I₂ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ¬ ρ i (u n) ≤ ψ' i (u m))
      (Measure.pi μ).real (E k₁ ∩ E k₂) ≤ K_pair * B_vol *
        ((∏ i ∈ I₁, (ψ' i (u m) / ρ i (u m)) ^ (δ i * (1 - κ i))) *
          (∏ i ∈ I₂, (ρ i (u n) / ρ i (u m)) ^ (δ i * (1 - κ i))) *
          (∏ i : Fin d, (ψ' i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)))) := by
    intro k₁ k₂ _
    dsimp only
    set m := k₁ + N_start
    set n := k₂ + N_start
    set I₁ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ρ i (u n) ≤ ψ' i (u m))
    set I₂ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ¬ ρ i (u n) ≤ ψ' i (u m))
    have hm := hN_start m (Nat.le_add_left N_start k₁)
    have hn := hN_start n (Nat.le_add_left N_start k₂)
    -- Expand `(Measure.pi μ).real (E k₁ ∩ E k₂)` as a 4-fold sum using disjointness.
    have hinter_sum : (Measure.pi μ).real (E k₁ ∩ E k₂) =
        ∑ p ∈ A k₁, ∑ z ∈ C_rect k₁ p, ∑ p' ∈ A k₂, ∑ z' ∈ C_rect k₂ p',
          (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u m)) ∩
            rectBall z' (fun i ↦ ψ' i (u n))) := by
      have h1 : E k₁ ∩ E k₂ = ⋃ p ∈ A k₁,
          (⋃ z ∈ C_rect k₁ p, rectBall z (fun i ↦ ψ' i (u m))) ∩ E k₂ := by
        dsimp only [E]; rw [Set.iUnion₂_inter]
      have hd1 : (A k₁ : Set _).PairwiseDisjoint
          (fun p ↦ (⋃ z ∈ C_rect k₁ p, rectBall z (fun i ↦ ψ' i (u m))) ∩ E k₂) :=
        fun p₁ hp₁ p₂ hp₂ hne ↦
          (hE_disj_outer k₁ hp₁ hp₂ hne).mono Set.inter_subset_left Set.inter_subset_left
      rw [Measure.real_def, h1, measure_biUnion_finset hd1 fun _ _ ↦
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦
          measurableSet_rectBall _ _).inter (hE_meas k₂),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h2 : (⋃ z ∈ C_rect k₁ p, rectBall z (fun i ↦ ψ' i (u m))) ∩ E k₂ =
          ⋃ z ∈ C_rect k₁ p, rectBall z (fun i ↦ ψ' i (u m)) ∩ E k₂ := Set.iUnion₂_inter _ _
      have hd2 : (C_rect k₁ p : Set _).PairwiseDisjoint
          (fun z ↦ rectBall z (fun i ↦ ψ' i (u m)) ∩ E k₂) :=
        fun z₁ hz₁ z₂ hz₂ hne ↦
          (pairwiseDisjoint_rectBall_piFinset (hC_disj k₁ p hp) hz₁ hz₂ hne).mono
            Set.inter_subset_left Set.inter_subset_left
      rw [h2, measure_biUnion_finset hd2 fun _ _ ↦
        (measurableSet_rectBall _ _).inter (hE_meas k₂),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have h3 : rectBall z (fun i ↦ ψ' i (u m)) ∩ E k₂ =
          ⋃ p' ∈ A k₂, rectBall z (fun i ↦ ψ' i (u m)) ∩
            ⋃ z' ∈ C_rect k₂ p', rectBall z' (fun i ↦ ψ' i (u n)) := Set.inter_iUnion₂ _ _
      have hd3 : (A k₂ : Set _).PairwiseDisjoint
          (fun p' ↦ rectBall z (fun i ↦ ψ' i (u m)) ∩
            ⋃ z' ∈ C_rect k₂ p', rectBall z' (fun i ↦ ψ' i (u n))) :=
        fun p₁ hp₁ p₂ hp₂ hne ↦
          (hE_disj_outer k₂ hp₁ hp₂ hne).mono Set.inter_subset_right Set.inter_subset_right
      rw [h3, measure_biUnion_finset hd3 fun _ _ ↦ (measurableSet_rectBall _ _).inter
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦ measurableSet_rectBall _ _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun p' hp' ↦ ?_
      have h4 : rectBall z (fun i ↦ ψ' i (u m)) ∩
            ⋃ z' ∈ C_rect k₂ p', rectBall z' (fun i ↦ ψ' i (u n)) =
          ⋃ z' ∈ C_rect k₂ p', rectBall z (fun i ↦ ψ' i (u m)) ∩
            rectBall z' (fun i ↦ ψ' i (u n)) := Set.inter_iUnion₂ _ _
      have hd4 : (C_rect k₂ p' : Set _).PairwiseDisjoint
          (fun z' ↦ rectBall z (fun i ↦ ψ' i (u m)) ∩ rectBall z' (fun i ↦ ψ' i (u n))) :=
        fun z₁ hz₁ z₂ hz₂ hne ↦
          (pairwiseDisjoint_rectBall_piFinset (hC_disj k₂ p' hp') hz₁ hz₂ hne).mono
            Set.inter_subset_right Set.inter_subset_right
      rw [h4, measure_biUnion_finset hd4 fun _ _ ↦
        (measurableSet_rectBall _ _).inter (measurableSet_rectBall _ _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      rfl
    -- Bound the inner sum over `p' ∈ A k₂, z' ∈ C_rect k₂ p'` for each `(p, z)` at level `m`.
    let innerBound : ℝ :=
      C_ahl ^ (2 * d) * (∏ i : Fin d, (3 : ℝ) ^ δ i) * K_sc_all *
        (∏ i ∈ I₁, (ψ' i (u m) / ρ i (u n)) ^ δ i) *
        (∏ i : Fin d, if i ∈ I₁ then
            ρ i (u n) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))
          else ψ' i (u m) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i)))
    have hinner_le : ∀ p ∈ A k₁, ∀ z ∈ C_rect k₁ p,
        ∑ p' ∈ A k₂, ∑ z' ∈ C_rect k₂ p',
          (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u m)) ∩
            rectBall z' (fun i ↦ ψ' i (u n))) ≤ innerBound := by
      intro p hp z hz
      let A_hit := (A k₂).filter fun p' ↦
        (rectBall z (fun i ↦ ψ' i (u m)) ∩ rectBall p'.2 (fun i ↦ ρ i (u n))).Nonempty
      have hzero_out : ∀ p' ∈ A k₂, p' ∉ A_hit →
          ∑ z' ∈ C_rect k₂ p', (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u m)) ∩
            rectBall z' (fun i ↦ ψ' i (u n))) = 0 := by
        intro p' hp' hnot
        have hdisj_big : Disjoint (rectBall z (fun i ↦ ψ' i (u m)))
            (rectBall p'.2 (fun i ↦ ρ i (u n))) := by
          rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
          intro hne; exact hnot (Finset.mem_filter.mpr ⟨hp', hne⟩)
        refine Finset.sum_eq_zero fun z' hz' ↦ ?_
        have hemp : rectBall z (fun i ↦ ψ' i (u m)) ∩ rectBall z' (fun i ↦ ψ' i (u n)) = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp
            (hdisj_big.mono_right (hrect_sub_big k₂ p' hp' z' hz'))
        rw [hemp, Measure.real_def, measure_empty, ENNReal.toReal_zero]
      have hrestrict : ∑ p' ∈ A k₂, ∑ z' ∈ C_rect k₂ p',
            (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u m)) ∩
              rectBall z' (fun i ↦ ψ' i (u n))) =
          ∑ p' ∈ A_hit, ∑ z' ∈ C_rect k₂ p',
            (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u m)) ∩
              rectBall z' (fun i ↦ ψ' i (u n))) := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun p' hp' hnot ↦ hzero_out p' hp' hnot
      rw [hrestrict]
      -- Bound each `p' ∈ A_hit` via `Finset.prod_univ_sum` and `step3_coord_inter_le`.
      have hper_p' : ∀ p' ∈ A_hit,
          ∑ z' ∈ C_rect k₂ p', (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u m)) ∩
            rectBall z' (fun i ↦ ψ' i (u n))) ≤
          K_sc_all * ∏ i : Fin d, if i ∈ I₁ then
              ρ i (u n) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))
            else ψ' i (u m) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i)) := by
        intro p' hp'
        have hp'A : p' ∈ A k₂ := (Finset.mem_filter.mp hp').1
        have hp'_B : p'.2 ∈ B := hA_sub k₂ p' hp'A (mem_rectBall_iff.mpr fun j ↦
          Metric.mem_ball_self (mul_pos (by norm_num) (hρ_pos j _)))
        have hp'_Bi : ∀ i, p'.2 i ∈ Metric.ball (x₀ i) r_B := fun i ↦ by
          dsimp only [B] at hp'_B; rw [ball_eq_rectBall hr_B] at hp'_B
          exact mem_rectBall_iff.mp hp'_B i
        have hfactor : ∑ z' ∈ C_rect k₂ p', (Measure.pi μ).real
              (rectBall z (fun i ↦ ψ' i (u m)) ∩ rectBall z' (fun i ↦ ψ' i (u n))) =
            ∏ i : Fin d, ∑ z'_i ∈ C_coord k₂ p' i, (μ i).real
              (Metric.ball (z i) (ψ' i (u m)) ∩ Metric.ball z'_i (ψ' i (u n))) := by
          simp_rw [measureReal_pi_rectBall_inter]
          exact (Finset.prod_univ_sum (C_coord k₂ p') (fun i z'_i ↦
            (μ i).real (Metric.ball (z i) (ψ' i (u m)) ∩ Metric.ball z'_i (ψ' i (u n))))).symm
        rw [hfactor]
        dsimp only [K_sc_all]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          fun i _ ↦ ?_
        have hψ'm_ahl : ψ' i (u m) < r_ahl := by
          have h1 := hm.1.1 i
          have h2 := (hm.1.2 i).trans_le (min_le_right _ _)
          have h3 : min r_ahl r_sc / 16 ≤ r_ahl / 16 :=
            div_le_div_of_nonneg_right (min_le_left r_ahl r_sc) (by norm_num)
          linarith [hψ'_pos i m]
        have hstep := step3_coord_inter_le (hU_sub i) (hρ_pos i n) (hψ'_pos i m) (hψ'_pos i n)
          (hn.1.1 i) (hn.1.2 i) hψ'm_ahl (hA_mem k₂ p' hp'A i) (hp'_Bi i)
          (hz_ball_sub_U k₁ p hp z hz i) (hC_mem k₂ p' hp'A i) (hC_disj k₂ p' hp'A i)
          (hC_sub k₂ p' hp'A i) (hδ i) (hκ1 i) hC_ahl hc_sc (hAhl i) (hSc i p'.1)
        refine hstep.trans ?_
        have hmem_iff : i ∈ I₁ ↔ ρ i (u n) ≤ ψ' i (u m) := by simp [I₁]
        by_cases hcond : ρ i (u n) ≤ ψ' i (u m)
        · have hiI₁ : i ∈ I₁ := hmem_iff.mpr hcond
          simp only [hcond, hiI₁, ↓reduceIte]
          have hc_le : c_sc ≤ K_coord i := le_trans (by
            have h5ge : (1 : ℝ) ≤ (5 : ℝ) ^ (δ i * κ i) :=
              Real.one_le_rpow (by norm_num) (mul_nonneg (hδ i) (hκ0 i))
            nlinarith) (le_max_left _ _)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hc_le (mul_nonneg
            (Real.rpow_nonneg (hρ_pos i n).le _) (Real.rpow_nonneg (hψ'_pos i n).le _))
        · have hiI₁ : i ∉ I₁ := fun h ↦ hcond (hmem_iff.mp h)
          simp only [hcond, hiI₁, ↓reduceIte]
          dsimp only [K_coord]
          rw [mul_assoc]
      -- Bound `A_hit.card` via `card_bigRect_inter_le`.
      have hcard_hit : (A_hit.card : ℝ) ≤
          C_ahl ^ (2 * d) * (∏ i : Fin d, (3 : ℝ) ^ δ i) *
            ∏ i ∈ I₁, (ψ' i (u m) / ρ i (u n)) ^ δ i := by
        refine card_bigRect_inter_le hC_ahl hU_sub (hz_mem_B k₁ p hp z hz)
          (fun i ↦ hρ_pos i n)
          (fun i ↦ (hn.1.2 i).trans_le (min_le_min le_rfl
            (div_le_div_of_nonneg_right (min_le_left r_ahl r_sc) (by norm_num))))
          (fun i ↦ by
            have h1 := hm.1.1 i
            have h2 := (hm.1.2 i).trans_le (min_le_min le_rfl
              (div_le_div_of_nonneg_right (min_le_left r_ahl r_sc) (by norm_num)))
            linarith [hψ'_pos i m])
          ((hA_disj k₂).subset (by
            intro p' hp'; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1))
          (fun p' hp' ↦ (Finset.mem_filter.mp hp').2) hAhl
      have hfac_nn : 0 ≤ K_sc_all * ∏ i : Fin d, if i ∈ I₁ then
            ρ i (u n) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))
          else ψ' i (u m) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i)) :=
        mul_nonneg hK_sc_all.le (Finset.prod_nonneg fun i _ ↦ by
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg (hρ_pos i n).le _)
              (Real.rpow_nonneg (hψ'_pos i n).le _)
          · exact mul_nonneg (Real.rpow_nonneg (hψ'_pos i m).le _)
              (Real.rpow_nonneg (hψ'_pos i n).le _))
      calc ∑ p' ∈ A_hit, ∑ z' ∈ C_rect k₂ p', (Measure.pi μ).real
              (rectBall z (fun i ↦ ψ' i (u m)) ∩ rectBall z' (fun i ↦ ψ' i (u n)))
          ≤ ∑ _p' ∈ A_hit, (K_sc_all * ∏ i : Fin d, if i ∈ I₁ then
              ρ i (u n) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))
            else ψ' i (u m) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))) :=
            Finset.sum_le_sum hper_p'
        _ = (A_hit.card : ℝ) * (K_sc_all * ∏ i : Fin d, if i ∈ I₁ then
              ρ i (u n) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))
            else ψ' i (u m) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_ahl ^ (2 * d) * (∏ i : Fin d, (3 : ℝ) ^ δ i) *
              ∏ i ∈ I₁, (ψ' i (u m) / ρ i (u n)) ^ δ i) *
            (K_sc_all * ∏ i : Fin d, if i ∈ I₁ then
              ρ i (u n) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))
            else ψ' i (u m) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))) :=
            mul_le_mul_of_nonneg_right hcard_hit hfac_nn
        _ = innerBound := by dsimp only [innerBound]; ring
    -- Sum `innerBound` over all `(p, z)` at stage `m` and apply `step3_pair_algebra`.
    have hinner_nn : 0 ≤ innerBound := by
      dsimp only [innerBound]
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC_ahl.le _)
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (by norm_num) _))
        hK_sc_all.le) (Finset.prod_nonneg fun i _ ↦
          Real.rpow_nonneg (div_nonneg (hψ'_pos i m).le (hρ_pos i n).le) _))
        (Finset.prod_nonneg fun i _ ↦ by
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg (hρ_pos i n).le _)
              (Real.rpow_nonneg (hψ'_pos i n).le _)
          · exact mul_nonneg (Real.rpow_nonneg (hψ'_pos i m).le _)
              (Real.rpow_nonneg (hψ'_pos i n).le _))
    have hC_prod_up : ∀ p ∈ A k₁, ((C_rect k₁ p).card : ℝ) ≤
        (C_ahl * c_sc) ^ d *
          ∏ i : Fin d, (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i) := fun p hp ↦ by
      rw [show (C_rect k₁ p).card = ∏ i : Fin d, (C_coord k₁ p i).card from
        Fintype.card_piFinset _, Nat.cast_prod,
        show (C_ahl * c_sc) ^ d = ∏ _i : Fin d, (C_ahl * c_sc) by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hC_le k₁ p hp i
    have hcount_m : ∑ p ∈ A k₁, ((C_rect k₁ p).card : ℝ) ≤
        C_ahl ^ (2 * d) * (C_ahl * c_sc) ^ d *
          ∏ i : Fin d, (r_B / ρ i (u m)) ^ δ i *
            (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i) := by
      calc ∑ p ∈ A k₁, ((C_rect k₁ p).card : ℝ)
          ≤ ∑ _p ∈ A k₁, ((C_ahl * c_sc) ^ d *
              ∏ i : Fin d, (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i)) :=
            Finset.sum_le_sum hC_prod_up
        _ = ((A k₁).card : ℝ) * ((C_ahl * c_sc) ^ d *
              ∏ i : Fin d, (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_ahl ^ (2 * d) * ∏ i : Fin d, (r_B / ρ i (u m)) ^ δ i) *
            ((C_ahl * c_sc) ^ d *
              ∏ i : Fin d, (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i)) :=
            mul_le_mul_of_nonneg_right (hA_le k₁) (mul_nonneg (pow_nonneg
              (mul_nonneg hC_ahl.le hc_sc.le) _) (Finset.prod_nonneg fun i _ ↦
              Real.rpow_nonneg (div_nonneg (hρ_pos i m).le (hψ'_pos i m).le) _))
        _ = C_ahl ^ (2 * d) * (C_ahl * c_sc) ^ d *
              ∏ i : Fin d, (r_B / ρ i (u m)) ^ δ i *
                (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i) := by
            rw [Finset.prod_mul_distrib]; ring
    have htot : (Measure.pi μ).real (E k₁ ∩ E k₂) ≤
        (C_ahl ^ (2 * d) * (C_ahl * c_sc) ^ d *
          ∏ i : Fin d, (r_B / ρ i (u m)) ^ δ i * (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i)) *
        innerBound := by
      rw [hinter_sum]
      calc ∑ p ∈ A k₁, ∑ z ∈ C_rect k₁ p, ∑ p' ∈ A k₂, ∑ z' ∈ C_rect k₂ p',
              (Measure.pi μ).real (rectBall z (fun i ↦ ψ' i (u m)) ∩
                rectBall z' (fun i ↦ ψ' i (u n)))
          ≤ ∑ p ∈ A k₁, ∑ _z ∈ C_rect k₁ p, innerBound :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun z hz ↦ hinner_le p hp z hz
        _ = (∑ p ∈ A k₁, ((C_rect k₁ p).card : ℝ)) * innerBound := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcount_m hinner_nn
    refine htot.trans_eq ?_
    have halg := step3_pair_algebra (δ := δ) (κ := κ) I₁ I₂ (by intro i; simp [I₁, I₂]) hr_B
      (fun i ↦ hρ_pos i m) (fun i ↦ hψ'_pos i m) (fun i ↦ hρ_pos i n) (fun i ↦ hψ'_pos i n)
    dsimp only [innerBound, K_pair, B_vol] at halg ⊢
    calc (C_ahl ^ (2 * d) * (C_ahl * c_sc) ^ d *
            ∏ i : Fin d, (r_B / ρ i (u m)) ^ δ i * (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i)) *
          (C_ahl ^ (2 * d) * (∏ i : Fin d, (3 : ℝ) ^ δ i) * K_sc_all *
            (∏ i ∈ I₁, (ψ' i (u m) / ρ i (u n)) ^ δ i) *
            (∏ i : Fin d, if i ∈ I₁ then
                ρ i (u n) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))
              else ψ' i (u m) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))))
        = (C_ahl ^ (2 * d) * (C_ahl * c_sc) ^ d * C_ahl ^ (2 * d) *
            (∏ i : Fin d, (3 : ℝ) ^ δ i) * K_sc_all) *
          ((∏ i : Fin d, (r_B / ρ i (u m)) ^ δ i * (ρ i (u m) / ψ' i (u m)) ^ (δ i * κ i)) *
            (∏ i ∈ I₁, (ψ' i (u m) / ρ i (u n)) ^ δ i) *
            (∏ i : Fin d, if i ∈ I₁ then
                ρ i (u n) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i))
              else ψ' i (u m) ^ (δ i * κ i) * ψ' i (u n) ^ (δ i * (1 - κ i)))) := by ring
      _ = _ := by rw [halg]; ring
  -- Step 4: combine Case A (`I₂_pos = ∅`) and Case B (`I₂_pos.Nonempty`) and invoke Chung–Erdős.
  have hcorr : (∀ k₁ k₂, k₁ < k₂ →
      (Measure.pi μ).real (E k₁ ∩ E k₂) ≤
        C₁ * B_meas⁻¹ * (Measure.pi μ).real (E k₁) * (Measure.pi μ).real (E k₂) +
        C₂ * η ^ (k₂ - k₁) * (Measure.pi μ).real (E k₂)) ∨
    (∀ k₁ k₂, k₁ < k₂ →
      (Measure.pi μ).real (E k₁ ∩ E k₂) ≤
        C₁ * B_meas⁻¹ * (Measure.pi μ).real (E k₁) * (Measure.pi μ).real (E k₂) +
        C₂ * η ^ (k₂ - k₁) * (Measure.pi μ).real (E k₁)) := by
    have hcaseA : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
        ((Finset.univ.filter
            (fun i : Fin d ↦ ¬ ρ i (u (k₂ + N_start)) ≤ ψ' i (u (k₁ + N_start)))).filter
          (fun i ↦ 0 < δ i) = ∅) →
        (Measure.pi μ).real (E k₁ ∩ E k₂) ≤
          C₁ * B_meas⁻¹ * (Measure.pi μ).real (E k₁) * (Measure.pi μ).real (E k₂) := by
      intro k₁ k₂ hlt hemp
      set m := k₁ + N_start
      set n := k₂ + N_start
      set I₁ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ρ i (u n) ≤ ψ' i (u m))
      set I₂ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ¬ ρ i (u n) ≤ ψ' i (u m))
      have hI₂_zero : ∀ i ∈ I₂, δ i = 0 := fun i hi ↦ by
        rcases eq_or_lt_of_le (hδ i) with h0 | hpos
        · exact h0.symm
        · exfalso
          have hmem : i ∈ I₂.filter (fun j ↦ 0 < δ j) := Finset.mem_filter.mpr ⟨hi, hpos⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have hP_eq : (∏ i ∈ I₁, (ψ' i (u m) / ρ i (u m)) ^ (δ i * (1 - κ i))) *
          (∏ i ∈ I₂, (ρ i (u n) / ρ i (u m)) ^ (δ i * (1 - κ i))) *
          (∏ i : Fin d, (ψ' i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i))) = a m * a n := by
        have hI₂_swap : ∏ i ∈ I₂, (ρ i (u n) / ρ i (u m)) ^ (δ i * (1 - κ i)) =
            ∏ i ∈ I₂, (ψ' i (u m) / ρ i (u m)) ^ (δ i * (1 - κ i)) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [hI₂_zero i hi]
        have hdisj12 : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
          dsimp only [I₁, I₂] at hi₁ hi₂
          exact (Finset.mem_filter.mp hi₂).2 (Finset.mem_filter.mp hi₁).2
        rw [hI₂_swap, ← Finset.prod_union hdisj12,
          show I₁ ∪ I₂ = Finset.univ by ext i; simp [I₁, I₂, le_or_gt]]
      have hraw := hpair_raw k₁ k₂ hlt
      dsimp only at hraw
      rw [hP_eq] at hraw
      have hE₁ := hE_low k₁
      have hE₂ := hE_low k₂
      have hBvol_le : B_vol⁻¹ ≤ C_ahl ^ d * B_meas⁻¹ := by
        have h1 : B_meas ≤ C_ahl ^ d * B_vol := hB_meas_bounds.2
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
          (inv_nonneg.mpr hB_vol_pos.le)) (inv_nonneg.mpr hB_meas_pos.le)
        rw [mul_assoc, mul_inv_cancel₀ hB_vol_pos.ne', mul_one, ← mul_assoc,
          inv_mul_cancel₀ hB_meas_pos.ne', one_mul] at h2
        simpa [mul_comm] using h2
      have hmul_E : K_low ^ 2 * B_vol ^ 2 * (a m * a n) ≤
          (Measure.pi μ).real (E k₁) * (Measure.pi μ).real (E k₂) := by
        have h1 := mul_le_mul hE₁ hE₂
          (mul_nonneg (mul_nonneg hK_low.le hB_vol_pos.le) (Finset.prod_nonneg fun i _ ↦
            Real.rpow_nonneg (div_nonneg (hψ'_pos i n).le (hρ_pos i n).le) _))
          ENNReal.toReal_nonneg
        linarith
      have ha_bound : B_vol * (a m * a n) ≤
          C_ahl ^ d * K_low⁻¹ ^ 2 * B_meas⁻¹ *
            ((Measure.pi μ).real (E k₁) * (Measure.pi μ).real (E k₂)) := by
        have hstep1 : B_vol * (a m * a n) ≤
            B_vol⁻¹ * K_low⁻¹ ^ 2 * ((Measure.pi μ).real (E k₁) * (Measure.pi μ).real (E k₂)) := by
          have hmul := mul_le_mul_of_nonneg_left hmul_E
            (mul_nonneg (inv_nonneg.mpr hB_vol_pos.le) (pow_nonneg (inv_nonneg.mpr hK_low.le) 2))
          have hlhs : B_vol⁻¹ * K_low⁻¹ ^ 2 * (K_low ^ 2 * B_vol ^ 2 * (a m * a n)) =
              B_vol * (a m * a n) := by
            have hK : K_low ≠ 0 := hK_low.ne'
            have hB : B_vol ≠ 0 := hB_vol_pos.ne'
            field_simp [hK, hB]
          rwa [hlhs] at hmul
        refine hstep1.trans ?_
        have hnn : 0 ≤ K_low⁻¹ ^ 2 * ((Measure.pi μ).real (E k₁) * (Measure.pi μ).real (E k₂)) :=
          mul_nonneg (pow_nonneg (inv_nonneg.mpr hK_low.le) 2)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have h2 := mul_le_mul_of_nonneg_right hBvol_le hnn
        linarith
      refine hraw.trans ?_
      have h3 := mul_le_mul_of_nonneg_left ha_bound hK_pair.le
      dsimp only [C₁]
      linarith
    rcases hlam_dec with hρ_dec | hψ'_dec
    · refine Or.inl fun k₁ k₂ hlt ↦ ?_
      set m := k₁ + N_start
      set n := k₂ + N_start
      set I₁ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ρ i (u n) ≤ ψ' i (u m))
      set I₂ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ¬ ρ i (u n) ≤ ψ' i (u m))
      rcases (I₂.filter (fun i ↦ 0 < δ i)).eq_empty_or_nonempty with hemp | hne
      · exact (hcaseA k₁ k₂ hlt hemp).trans (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hη0 _)) ENNReal.toReal_nonneg))
      · have hraw := hpair_raw k₁ k₂ hlt
        dsimp only at hraw
        have hm16 := (hN_start m (Nat.le_add_left N_start k₁)).1.1
        have hI₁_le1 : ∏ i ∈ I₁, (ψ' i (u m) / ρ i (u m)) ^ (δ i * (1 - κ i)) ≤ 1 :=
          Finset.prod_le_one₀ (fun i _ ↦ Real.rpow_nonneg
              (div_nonneg (hψ'_pos i m).le (hρ_pos i m).le) _) fun i _ ↦
            Real.rpow_le_one (div_nonneg (hψ'_pos i m).le (hρ_pos i m).le)
              ((div_le_one (hρ_pos i m)).mpr (by linarith [hm16 i, hψ'_pos i m]))
              (mul_nonneg (hδ i) (sub_nonneg.mpr (hκ1 i).le))
        have hI₂_le : ∏ i ∈ I₂, (ρ i (u n) / ρ i (u m)) ^ (δ i * (1 - κ i)) ≤ η ^ (k₂ - k₁) := by
          refine step3_decay_prod_le hlam0 hlam1 hδ hκ1 (fun i ↦ hρ_pos i m)
            (fun i ↦ hρ_pos i n) (fun i ↦ ?_) he₀_le hne
          have hsub : n - m = k₂ - k₁ := by omega
          rw [← hsub]
          exact hρ_dec i m n ((hN_start m (Nat.le_add_left N_start k₁)).2.2) (by omega)
        have hP_le : (∏ i ∈ I₁, (ψ' i (u m) / ρ i (u m)) ^ (δ i * (1 - κ i))) *
            (∏ i ∈ I₂, (ρ i (u n) / ρ i (u m)) ^ (δ i * (1 - κ i))) * a n ≤
            η ^ (k₂ - k₁) * a n := by
          have h12 : (∏ i ∈ I₁, (ψ' i (u m) / ρ i (u m)) ^ (δ i * (1 - κ i))) *
              (∏ i ∈ I₂, (ρ i (u n) / ρ i (u m)) ^ (δ i * (1 - κ i))) ≤ η ^ (k₂ - k₁) := by
            have := mul_le_mul hI₁_le1 hI₂_le (Finset.prod_nonneg fun i _ ↦
              Real.rpow_nonneg (div_nonneg (hρ_pos i n).le (hρ_pos i m).le) _) zero_le_one
            simpa using this
          exact mul_le_mul_of_nonneg_right h12 (Finset.prod_nonneg fun i _ ↦
            Real.rpow_nonneg (div_nonneg (hψ'_pos i n).le (hρ_pos i n).le) _)
        have hstep : K_pair * B_vol * (η ^ (k₂ - k₁) * a n) ≤
            C₂ * η ^ (k₂ - k₁) * (Measure.pi μ).real (E k₂) := by
          have hEn := hE_low k₂
          have hmul := mul_le_mul_of_nonneg_left hEn
            (mul_nonneg hC₂ (pow_nonneg hη0 (k₂ - k₁)))
          have hlhs : C₂ * η ^ (k₂ - k₁) * (K_low * B_vol * a n) =
              K_pair * B_vol * (η ^ (k₂ - k₁) * a n) := by
            dsimp only [C₂]; field_simp [hK_low.ne']
          linarith
        have hlin_bound : (Measure.pi μ).real (E k₁ ∩ E k₂) ≤
            C₂ * η ^ (k₂ - k₁) * (Measure.pi μ).real (E k₂) :=
          (hraw.trans (mul_le_mul_of_nonneg_left hP_le (mul_nonneg hK_pair.le hB_vol_pos.le))).trans
            hstep
        exact hlin_bound.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg
          (mul_nonneg hC₁.le (inv_nonneg.mpr hB_meas_pos.le)) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg))
    · refine Or.inr fun k₁ k₂ hlt ↦ ?_
      set m := k₁ + N_start
      set n := k₂ + N_start
      set I₁ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ρ i (u n) ≤ ψ' i (u m))
      set I₂ : Finset (Fin d) := Finset.univ.filter (fun i ↦ ¬ ρ i (u n) ≤ ψ' i (u m))
      rcases (I₂.filter (fun i ↦ 0 < δ i)).eq_empty_or_nonempty with hemp | hne
      · exact (hcaseA k₁ k₂ hlt hemp).trans (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hη0 _)) ENNReal.toReal_nonneg))
      · have hraw := hpair_raw k₁ k₂ hlt
        dsimp only at hraw
        have he3e4 := step3_e3_eq_e4 I₁ I₂ (by intro i; simp [I₁, I₂])
          (fun i ↦ hψ'_pos i m) (fun i ↦ hψ'_pos i n) (fun i ↦ hρ_pos i m) (fun i ↦ hρ_pos i n)
          (e := fun i ↦ δ i * (1 - κ i))
        rw [he3e4] at hraw
        have hn16 := (hN_start n (Nat.le_add_left N_start k₂)).1.1
        have hI₁_le1 : ∏ i ∈ I₁, (ψ' i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)) ≤ 1 :=
          Finset.prod_le_one₀ (fun i _ ↦ Real.rpow_nonneg
              (div_nonneg (hψ'_pos i n).le (hρ_pos i n).le) _) fun i _ ↦
            Real.rpow_le_one (div_nonneg (hψ'_pos i n).le (hρ_pos i n).le)
              ((div_le_one (hρ_pos i n)).mpr (by linarith [hn16 i, hψ'_pos i n]))
              (mul_nonneg (hδ i) (sub_nonneg.mpr (hκ1 i).le))
        have hI₂_le : ∏ i ∈ I₂, (ψ' i (u n) / ψ' i (u m)) ^ (δ i * (1 - κ i)) ≤
            η ^ (k₂ - k₁) := by
          refine step3_decay_prod_le hlam0 hlam1 hδ hκ1 (fun i ↦ hψ'_pos i m)
            (fun i ↦ hψ'_pos i n) (fun i ↦ ?_) he₀_le hne
          have hsub : n - m = k₂ - k₁ := by omega
          rw [← hsub]
          exact hψ'_dec i m n ((hN_start m (Nat.le_add_left N_start k₁)).2.2) (by omega)
        have hP_le : a m * (∏ i ∈ I₂, (ψ' i (u n) / ψ' i (u m)) ^ (δ i * (1 - κ i))) *
            (∏ i ∈ I₁, (ψ' i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i))) ≤
            η ^ (k₂ - k₁) * a m := by
          have ha_nn : 0 ≤ a m := Finset.prod_nonneg fun i _ ↦
            Real.rpow_nonneg (div_nonneg (hψ'_pos i m).le (hρ_pos i m).le) _
          have h1 : a m * (∏ i ∈ I₂, (ψ' i (u n) / ψ' i (u m)) ^ (δ i * (1 - κ i))) ≤
              a m * η ^ (k₂ - k₁) := mul_le_mul_of_nonneg_left hI₂_le ha_nn
          have h2 := mul_le_mul h1 hI₁_le1 (Finset.prod_nonneg fun i _ ↦
            Real.rpow_nonneg (div_nonneg (hψ'_pos i n).le (hρ_pos i n).le) _)
            (mul_nonneg ha_nn (pow_nonneg hη0 _))
          linarith
        have hstep : K_pair * B_vol * (η ^ (k₂ - k₁) * a m) ≤
            C₂ * η ^ (k₂ - k₁) * (Measure.pi μ).real (E k₁) := by
          have hEm := hE_low k₁
          have hmul := mul_le_mul_of_nonneg_left hEm
            (mul_nonneg hC₂ (pow_nonneg hη0 (k₂ - k₁)))
          have hlhs : C₂ * η ^ (k₂ - k₁) * (K_low * B_vol * a m) =
              K_pair * B_vol * (η ^ (k₂ - k₁) * a m) := by
            dsimp only [C₂]; field_simp [hK_low.ne']
          linarith
        have hlin_bound : (Measure.pi μ).real (E k₁ ∩ E k₂) ≤
            C₂ * η ^ (k₂ - k₁) * (Measure.pi μ).real (E k₁) :=
          (hraw.trans (mul_le_mul_of_nonneg_left hP_le (mul_nonneg hK_pair.le hB_vol_pos.le))).trans
            hstep
        exact hlin_bound.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg
          (mul_nonneg hC₁.le (inv_nonneg.mpr hB_meas_pos.le)) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg))
  -- Apply Chung–Erdős (`chung_erdos_of_pairwise_corr_bound`) and convert back to `ℝ≥0∞`.
  have hCE := chung_erdos_of_pairwise_corr_bound hE_meas hE_div hB_meas_pos hC₁ hC₂ hη0 hη1 hcorr
  have hsub_limsup : Filter.limsup E atTop ⊆ Filter.limsup (fun n ↦ B ∩
      ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop :=
    limsup_nat_add_subset E _ N_start hE_sub
  have hreal_le : (3 * C₁)⁻¹ * (Measure.pi μ).real B ≤
      (Measure.pi μ).real (Filter.limsup (fun n ↦ B ∩
        ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop) :=
    hCE.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_limsup))
  have hofReal := ENNReal.ofReal_le_ofReal hreal_le
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)), Measure.real_def, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hofReal
  exact hofReal

end LocalBallDensityCore

end Papers.arxiv_2303_17134
