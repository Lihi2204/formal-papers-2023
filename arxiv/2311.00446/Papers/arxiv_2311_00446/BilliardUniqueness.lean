module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2311_00446.WeylRepresentation

/-!
# Uniqueness of Good Billiard Trajectories (`arXiv:2311.00446v1`, Section 2.4.1)

Formalizes Proposition 2.3 (`\label{uniqueness}`, Section 2.4.1, Eqs. (24)--(28)) for Mark
Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `billiardTrajectory_eq_weylTrajectory`: Proposition 2.3 on
  $\mathcal{Q}$ — any momentum- and energy-conserving contact-local billiard trajectory matching
  a good initial datum $Z_0 \in \mathcal{G}$ agrees globally with `weylTrajectory N Z₀`.

## Source correspondence

* Section 2.4.1, Proposition 2.3 (`\label{uniqueness}`, Eqs. (24)--(28)):
  `billiardTrajectory_eq_weylTrajectory`.

## Formalization Notes

* For $N \ge 3$, uniqueness requires contact locality (`IsLocalCollision`, reflecting only the
  colliding pair at a boundary hit); see `Papers/arxiv_2311_00446/Errata.lean`.
-/

namespace Papers.arxiv_2311_00446

open scoped Topology

public section

private theorem velocityMap_of_affine_Icc {N : ℕ} {X : ℝ → ConfigSpace N} {a b c t : ℝ}
    {x₀ v₀ : ConfigSpace N} (ht : t ∈ Set.Ioc a b)
    (haff : ∀ s ∈ Set.Icc a b, X s = x₀ + (s - c) • v₀) :
    velocityMap X t = v₀ := by
  have hlin : HasDerivAt (fun s : ℝ => x₀ + (s - c) • v₀) v₀ t := by
    let d := x₀
    have h1 : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
    simpa [d] using (hasDerivAt_const t d).fun_add (h1.smul_const v₀)
  refine velocityMap_eq_of_hasDerivWithinAt (hlin.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
    (Set.mem_Iic.mpr le_rfl))
  filter_upwards [inter_mem_nhdsWithin (Set.Iic t) (Ioi_mem_nhds ht.1)] with s hs
  exact haff s ⟨le_of_lt hs.2, hs.1.trans ht.2⟩

private theorem rightVelocityMap_of_affine_Icc {N : ℕ} {X : ℝ → ConfigSpace N} {a b c t : ℝ}
    {x₀ v₀ : ConfigSpace N} (ht : t ∈ Set.Ico a b)
    (haff : ∀ s ∈ Set.Icc a b, X s = x₀ + (s - c) • v₀) :
    rightVelocityMap X t = v₀ := by
  have hlin : HasDerivAt (fun s : ℝ => x₀ + (s - c) • v₀) v₀ t := by
    let d := x₀
    have h1 : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
    simpa [d] using (hasDerivAt_const t d).fun_add (h1.smul_const v₀)
  refine rightVelocityMap_eq_of_hasDerivWithinAt
    (hlin.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl))
  filter_upwards [inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2)] with s hs
  exact haff s ⟨ht.1.trans hs.1, le_of_lt hs.2⟩

private theorem exists_left_affine_Icc {N : ℕ} {X : ℝ → ConfigSpace N}
    (hcont : Continuous X) {S : Finset ℝ}
    (hloc : ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀) (τ : ℝ) :
    ∃ δ > 0, ∃ vL : ConfigSpace N, ∀ s ∈ Set.Icc (τ - δ) τ,
      X s = X τ + (s - τ) • vL := by
  let Slt := S.filter (· < τ)
  by_cases hne : Slt.Nonempty
  · let m := Slt.max' hne
    have hm_lt : m < τ := (Finset.mem_filter.mp (Finset.max'_mem Slt hne)).2
    have hdisj : ∀ t ∈ Set.Ioo m τ, t ∉ S := by
      intro t ht htS
      have ht_in : t ∈ Slt := Finset.mem_filter.mpr ⟨htS, ht.2⟩
      exact not_lt_of_ge (Finset.le_max' Slt t ht_in) ht.1
    obtain ⟨vL, haff⟩ := eq_affine_on_Icc_of_isPiecewiseAffine hcont hloc hm_lt hdisj
    refine ⟨τ - m, sub_pos.mpr hm_lt, vL, fun s hs => ?_⟩
    have hs' : s ∈ Set.Icc m τ := ⟨by linarith [hs.1], hs.2⟩
    have h1 := haff s hs'
    have h2 := haff τ ⟨le_of_lt hm_lt, le_rfl⟩
    calc
      X s = X m + (s - m) • vL := h1
      _ = (X m + (τ - m) • vL) + (s - τ) • vL := by
          rw [add_assoc, ← add_smul]
          congr 2
          ring
      _ = X τ + (s - τ) • vL := by rw [← h2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdisj : ∀ t ∈ Set.Iio τ, t ∉ S := by
      intro t ht htS
      have ht_in : t ∈ Slt := Finset.mem_filter.mpr ⟨htS, ht⟩
      rw [hne] at ht_in
      exact Finset.notMem_empty t ht_in
    obtain ⟨vL, haff⟩ := eq_affine_on_Iic_of_isPiecewiseAffine hcont hloc hdisj
    exact ⟨1, one_pos, vL, fun s hs => haff s hs.2⟩

private theorem exists_right_affine_Icc {N : ℕ} {X : ℝ → ConfigSpace N}
    (hcont : Continuous X) {S : Finset ℝ}
    (hloc : ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀) (τ : ℝ) :
    ∃ δ > 0, ∃ vR : ConfigSpace N, ∀ s ∈ Set.Icc τ (τ + δ),
      X s = X τ + (s - τ) • vR := by
  let Sgt := S.filter (τ < ·)
  by_cases hne : Sgt.Nonempty
  · let m := Sgt.min' hne
    have hm_gt : τ < m := (Finset.mem_filter.mp (Finset.min'_mem Sgt hne)).2
    have hdisj : ∀ t ∈ Set.Ioo τ m, t ∉ S := by
      intro t ht htS
      have ht_in : t ∈ Sgt := Finset.mem_filter.mpr ⟨htS, ht.1⟩
      exact not_lt_of_ge (Finset.min'_le Sgt t ht_in) ht.2
    obtain ⟨vR, haff⟩ := eq_affine_on_Icc_of_isPiecewiseAffine hcont hloc hm_gt hdisj
    refine ⟨m - τ, sub_pos.mpr hm_gt, vR, fun s hs => ?_⟩
    exact haff s ⟨hs.1, by linarith [hs.2]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdisj : ∀ t ∈ Set.Ioi τ, t ∉ S := by
      intro t ht htS
      have ht_in : t ∈ Sgt := Finset.mem_filter.mpr ⟨htS, ht⟩
      rw [hne] at ht_in
      exact Finset.notMem_empty t ht_in
    obtain ⟨vR, haff⟩ := eq_affine_on_Ici_of_isPiecewiseAffine hcont hloc hdisj
    exact ⟨1, one_pos, vR, fun s hs => haff s hs.1⟩

private theorem two_coord_eq_of_sum_and_sq {N : ℕ} {v₁ v₂ : ConfigSpace N}
    {i j : Fin N} (hij : i ≠ j)
    (hother : ∀ k : Fin N, k ≠ i → k ≠ j → v₁ k = v₂ k)
    (hmom : inner ℝ v₁ (onesVec N) = inner ℝ v₂ (onesVec N))
    (hen : ‖v₁‖ ^ 2 = ‖v₂‖ ^ 2) :
    v₁ i + v₁ j = v₂ i + v₂ j ∧ v₁ i ^ 2 + v₁ j ^ 2 = v₂ i ^ 2 + v₂ j ^ 2 := by
  rw [inner_onesVec_eq_sum, inner_onesVec_eq_sum] at hmom
  have hsum_split : ∀ v : ConfigSpace N,
      (∑ k : Fin N, v k) =
        v i + v j + ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j), v k := by
    intro v
    have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin N => v k) (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun k : Fin N => v k) hj_mem
    have hfilt : (Finset.univ.erase i).erase j =
        Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) := by
      ext k
      simp [and_comm]
    rw [← h1, ← h2, hfilt, add_assoc]
  have hrest_sum :
      (∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j), v₁ k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j), v₂ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact hother k hk.1 hk.2
  rw [hsum_split v₁, hsum_split v₂, hrest_sum] at hmom
  have hsq_norm : ∀ v : ConfigSpace N, ‖v‖ ^ 2 = ∑ k : Fin N, v k ^ 2 := by
    intro v
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsq_norm v₁, hsq_norm v₂] at hen
  have hsq_split : ∀ v : ConfigSpace N,
      (∑ k : Fin N, v k ^ 2) =
        v i ^ 2 + v j ^ 2 +
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j), v k ^ 2 := by
    intro v
    have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin N => v k ^ 2) (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun k : Fin N => v k ^ 2) hj_mem
    have hfilt : (Finset.univ.erase i).erase j =
        Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) := by
      ext k
      simp [and_comm]
    rw [← h1, ← h2, hfilt, add_assoc]
  have hrest_sq :
      (∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j), v₁ k ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j), v₂ k ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [hother k hk.1 hk.2]
  rw [hsq_split v₁, hsq_split v₂, hrest_sq] at hen
  exact ⟨by linarith, by linarith⟩

private theorem slope_match_right_at {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) {Y : ℝ → ConfigSpace N}
    (hY : IsBilliardTrajectory N Y) (hmomY : ConservesMomentumAndEnergy Y)
    (hlocY : IsLocalCollision N Y) (hV0 : velocityMap Y 0 = Z₀.2)
    {τ η : ℝ} (hη : 0 < η)
    (hYτ : Y τ = weylTrajectory N Z₀ τ)
    (hVL : velocityMap Y τ = velocityMap (weylTrajectory N Z₀) τ)
    {vYR vXR : ConfigSpace N}
    (hYaff : ∀ s ∈ Set.Icc τ (τ + η), Y s = Y τ + (s - τ) • vYR)
    (hXaff : ∀ s ∈ Set.Icc τ (τ + η),
      weylTrajectory N Z₀ s = weylTrajectory N Z₀ τ + (s - τ) • vXR) :
    vYR = vXR := by
  let X := weylTrajectory N Z₀
  have hX : IsBilliardTrajectory N X := weylTrajectory_isBilliardTrajectory hZ₀
  have hmomX : ConservesMomentumAndEnergy X := weylTrajectory_conservesMomentumAndEnergy hZ₀
  have hlocX : IsLocalCollision N X := weylTrajectory_isLocalCollision hZ₀
  have hVX0 : velocityMap X 0 = Z₀.2 := (weylTrajectory_initial hZ₀).2
  have hvYR_eq : rightVelocityMap Y τ = vYR :=
    rightVelocityMap_of_affine_Icc ⟨le_rfl, by linarith⟩ hYaff
  have hvXR_eq : rightVelocityMap X τ = vXR :=
    rightVelocityMap_of_affine_Icc ⟨le_rfl, by linarith⟩ hXaff
  by_cases hbd : X τ ∈ tableBoundary N
  · obtain ⟨_, i, hi, heqX⟩ := mem_tableBoundary_iff_exists_adj.mp hbd
    let i1 : Fin N := ⟨i.1 + 1, hi⟩
    have hii1 : i < i1 := Fin.lt_def.mpr (Nat.lt_succ_self i.1)
    have huniq := (mem_fundamentalTable_eq_diff_of_good hZ₀ hii1 heqX).2
    have hother : ∀ k : Fin N, k ≠ i → k ≠ i1 → vYR k = vXR k := by
      intro k hki hki1
      have hX_iso : ∀ j : Fin N, j ≠ k → X τ j ≠ X τ k := by
        intro j hjk heqjk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact hki1 (huniq j k hlt heqjk).2
        · exact hki (huniq k j hgt heqjk.symm).1
      have hY_iso : ∀ j : Fin N, j ≠ k → Y τ j ≠ Y τ k := by
        intro j hjk
        rw [hYτ]
        exact hX_iso j hjk
      rw [isLocalCollision_def] at hlocY hlocX
      have h1 := hlocY τ k hY_iso
      have h2 := hlocX τ k hX_iso
      rw [hvYR_eq] at h1
      rw [hvXR_eq] at h2
      rw [h1, h2, hVL]
    let s₁ : ℝ := τ + η / 2
    have hs₁_Ioc : s₁ ∈ Set.Ioc τ (τ + η) := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
    have hs₁_Icc : s₁ ∈ Set.Icc τ (τ + η) := ⟨le_of_lt hs₁_Ioc.1, hs₁_Ioc.2⟩
    have hvYs₁ : velocityMap Y s₁ = vYR := velocityMap_of_affine_Icc hs₁_Ioc hYaff
    have hvXs₁ : velocityMap X s₁ = vXR := velocityMap_of_affine_Icc hs₁_Ioc hXaff
    rw [conservesMomentumAndEnergy_def] at hmomY hmomX
    have hmY := hmomY s₁
    have hmX := hmomX s₁
    rw [hvYs₁, hV0] at hmY
    rw [hvXs₁, hVX0] at hmX
    obtain ⟨hsum2, hsq2⟩ := two_coord_eq_of_sum_and_sq (ne_of_lt hii1) hother
      (hmY.1.trans hmX.1.symm) (hmY.2.trans hmX.2.symm)
    rw [isBilliardTrajectory_def] at hY hX
    have hYs₁_mon : Monotone (Y s₁) := mem_fundamentalTable_iff.mp (hY.2.2.1 s₁)
    have hXs₁_mon : Monotone (X s₁) := mem_fundamentalTable_iff.mp (hX.2.2.1 s₁)
    have heqY : Y τ i = Y τ i1 := by rw [hYτ]; exact heqX
    have hvYR_le : vYR i ≤ vYR i1 := by
      have hle := hYs₁_mon (le_of_lt hii1)
      rw [hYaff s₁ hs₁_Icc] at hle
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heqY] at hle
      have hpos : 0 < s₁ - τ := by dsimp [s₁]; linarith
      nlinarith
    have hvXR_le : vXR i ≤ vXR i1 := by
      have hle := hXs₁_mon (le_of_lt hii1)
      change (weylTrajectory N Z₀ s₁).ofLp i ≤ (weylTrajectory N Z₀ s₁).ofLp i1 at hle
      rw [hXaff s₁ hs₁_Icc] at hle
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hle
      have hpos : 0 < s₁ - τ := by dsimp [s₁]; linarith
      nlinarith
    have hpre_X : velocityMap X τ i1 ≤ velocityMap X τ i := by
      obtain ⟨hXcont, S, hlocS⟩ := (isPiecewiseAffine_def X).mp hX.1
      obtain ⟨δ, hδ, vXL, haff_left⟩ := exists_left_affine_Icc hXcont hlocS τ
      have hvXL_eq : velocityMap X τ = vXL :=
        velocityMap_of_affine_Icc (a := τ - δ) (b := τ) ⟨by linarith, le_rfl⟩ haff_left
      let s₀ : ℝ := τ - δ / 2
      have hs₀_Icc : s₀ ∈ Set.Icc (τ - δ) τ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
      have hXs₀_mon : Monotone (X s₀) := mem_fundamentalTable_iff.mp (hX.2.2.1 s₀)
      have hle := hXs₀_mon (le_of_lt hii1)
      rw [haff_left s₀ hs₀_Icc, ← hvXL_eq] at hle
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heqX] at hle
      have hneg : s₀ - τ < 0 := by dsimp [s₀]; linarith
      nlinarith
    have hpre_Y : velocityMap Y τ i1 ≤ velocityMap Y τ i := by rw [hVL]; exact hpre_X
    have hsum_sq_Y : vYR i + vYR i1 = velocityMap Y τ i + velocityMap Y τ i1 ∧
        vYR i ^ 2 + vYR i1 ^ 2 = velocityMap Y τ i ^ 2 + velocityMap Y τ i1 ^ 2 := by
      have hmYτ := hmomY τ
      rw [hV0] at hmYτ
      have hother' : ∀ k : Fin N, k ≠ i → k ≠ i1 → vYR k = velocityMap Y τ k := by
        intro k hki hki1
        have hY_iso : ∀ j : Fin N, j ≠ k → Y τ j ≠ Y τ k := by
          intro j hjk heqjk
          rw [hYτ] at heqjk
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact hki1 (huniq j k hlt heqjk).2
          · exact hki (huniq k j hgt heqjk.symm).1
        rw [isLocalCollision_def] at hlocY
        have h1 := hlocY τ k hY_iso
        rw [hvYR_eq] at h1
        exact h1
      exact two_coord_eq_of_sum_and_sq (ne_of_lt hii1) hother'
        (hmY.1.trans hmYτ.1.symm) (hmY.2.trans hmYτ.2.symm)
    obtain ⟨hY1, hY2⟩ := twoParticle_collision_unique hsum_sq_Y.1 hsum_sq_Y.2 hvYR_le hpre_Y
    have hsumX : vXR i + vXR i1 = velocityMap Y τ i + velocityMap Y τ i1 := by
      linarith [hsum_sq_Y.1, hsum2]
    have hsqX : vXR i ^ 2 + vXR i1 ^ 2 = velocityMap Y τ i ^ 2 + velocityMap Y τ i1 ^ 2 := by
      linarith [hsum_sq_Y.2, hsq2]
    obtain ⟨hX1, hX2⟩ := twoParticle_collision_unique hsumX hsqX hvXR_le hpre_Y
    ext k
    by_cases hki : k = i
    · subst hki; exact hY1.trans hX1.symm
    · by_cases hki1 : k = i1
      · subst hki1; exact hY2.trans hX2.symm
      · exact hother k hki hki1
  · rw [isBilliardTrajectory_def] at hY hX
    have hdiffX : DifferentiableAt ℝ X τ := by
      by_contra hnot
      exact hbd (hX.2.2.2 τ hnot)
    have hbdY : Y τ ∉ tableBoundary N := by rwa [hYτ]
    have hdiffY : DifferentiableAt ℝ Y τ := by
      by_contra hnot
      exact hbdY (hY.2.2.2 τ hnot)
    have h1 := velocityMap_eq_rightVelocityMap_of_differentiableAt hdiffY
    have h2 := velocityMap_eq_rightVelocityMap_of_differentiableAt hdiffX
    rw [← hvYR_eq, ← h1, hVL, h2, hvXR_eq]

private theorem slope_match_left_at {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) {Y : ℝ → ConfigSpace N}
    (hY : IsBilliardTrajectory N Y) (hmomY : ConservesMomentumAndEnergy Y)
    (hlocY : IsLocalCollision N Y) (hV0 : velocityMap Y 0 = Z₀.2)
    {τ η : ℝ} (hη : 0 < η)
    (hYτ : Y τ = weylTrajectory N Z₀ τ)
    (hVR : rightVelocityMap Y τ = rightVelocityMap (weylTrajectory N Z₀) τ)
    {vYL vXL : ConfigSpace N}
    (hYaff : ∀ s ∈ Set.Icc (τ - η) τ, Y s = Y τ + (s - τ) • vYL)
    (hXaff : ∀ s ∈ Set.Icc (τ - η) τ,
      weylTrajectory N Z₀ s = weylTrajectory N Z₀ τ + (s - τ) • vXL) :
    vYL = vXL := by
  let X := weylTrajectory N Z₀
  have hX : IsBilliardTrajectory N X := weylTrajectory_isBilliardTrajectory hZ₀
  have hmomX : ConservesMomentumAndEnergy X := weylTrajectory_conservesMomentumAndEnergy hZ₀
  have hlocX : IsLocalCollision N X := weylTrajectory_isLocalCollision hZ₀
  have hVX0 : velocityMap X 0 = Z₀.2 := (weylTrajectory_initial hZ₀).2
  have hvYL_eq : velocityMap Y τ = vYL :=
    velocityMap_of_affine_Icc (a := τ - η) (b := τ) ⟨by linarith, le_rfl⟩ hYaff
  have hvXL_eq : velocityMap X τ = vXL :=
    velocityMap_of_affine_Icc (a := τ - η) (b := τ) ⟨by linarith, le_rfl⟩ hXaff
  by_cases hbd : X τ ∈ tableBoundary N
  · obtain ⟨_, i, hi, heqX⟩ := mem_tableBoundary_iff_exists_adj.mp hbd
    let i1 : Fin N := ⟨i.1 + 1, hi⟩
    have hii1 : i < i1 := Fin.lt_def.mpr (Nat.lt_succ_self i.1)
    have huniq := (mem_fundamentalTable_eq_diff_of_good hZ₀ hii1 heqX).2
    have hother : ∀ k : Fin N, k ≠ i → k ≠ i1 → vYL k = vXL k := by
      intro k hki hki1
      have hX_iso : ∀ j : Fin N, j ≠ k → X τ j ≠ X τ k := by
        intro j hjk heqjk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact hki1 (huniq j k hlt heqjk).2
        · exact hki (huniq k j hgt heqjk.symm).1
      have hY_iso : ∀ j : Fin N, j ≠ k → Y τ j ≠ Y τ k := by
        intro j hjk
        rw [hYτ]
        exact hX_iso j hjk
      rw [isLocalCollision_def] at hlocY hlocX
      have h1 := hlocY τ k hY_iso
      have h2 := hlocX τ k hX_iso
      rw [hvYL_eq] at h1
      rw [hvXL_eq] at h2
      rw [← h1, ← h2, hVR]
    let s₀ : ℝ := τ - η / 2
    have hs₀_Ioc : s₀ ∈ Set.Ioc (τ - η) τ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hs₀_Icc : s₀ ∈ Set.Icc (τ - η) τ := ⟨le_of_lt hs₀_Ioc.1, hs₀_Ioc.2⟩
    have hvYs₀ : velocityMap Y s₀ = vYL := velocityMap_of_affine_Icc hs₀_Ioc hYaff
    have hvXs₀ : velocityMap X s₀ = vXL := velocityMap_of_affine_Icc hs₀_Ioc hXaff
    rw [conservesMomentumAndEnergy_def] at hmomY hmomX
    have hmY := hmomY s₀
    have hmX := hmomX s₀
    rw [hvYs₀, hV0] at hmY
    rw [hvXs₀, hVX0] at hmX
    obtain ⟨hsum2, hsq2⟩ := two_coord_eq_of_sum_and_sq (ne_of_lt hii1) hother
      (hmY.1.trans hmX.1.symm) (hmY.2.trans hmX.2.symm)
    rw [isBilliardTrajectory_def] at hY hX
    have hYs₀_mon : Monotone (Y s₀) := mem_fundamentalTable_iff.mp (hY.2.2.1 s₀)
    have hXs₀_mon : Monotone (X s₀) := mem_fundamentalTable_iff.mp (hX.2.2.1 s₀)
    have heqY : Y τ i = Y τ i1 := by rw [hYτ]; exact heqX
    have hvYL_pre : vYL i1 ≤ vYL i := by
      have hle := hYs₀_mon (le_of_lt hii1)
      rw [hYaff s₀ hs₀_Icc] at hle
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heqY] at hle
      have hneg : s₀ - τ < 0 := by dsimp [s₀]; linarith
      nlinarith
    have hvXL_pre : vXL i1 ≤ vXL i := by
      have hle := hXs₀_mon (le_of_lt hii1)
      change (weylTrajectory N Z₀ s₀).ofLp i ≤ (weylTrajectory N Z₀ s₀).ofLp i1 at hle
      rw [hXaff s₀ hs₀_Icc] at hle
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hle
      have hneg : s₀ - τ < 0 := by dsimp [s₀]; linarith
      nlinarith
    have hpost_X : rightVelocityMap X τ i ≤ rightVelocityMap X τ i1 := by
      obtain ⟨hXcont, S, hlocS⟩ := (isPiecewiseAffine_def X).mp hX.1
      obtain ⟨δ, hδ, vXR, haff_right⟩ := exists_right_affine_Icc hXcont hlocS τ
      have hvXR_eq : rightVelocityMap X τ = vXR :=
        rightVelocityMap_of_affine_Icc ⟨le_rfl, by linarith⟩ haff_right
      let s₁ : ℝ := τ + δ / 2
      have hs₁_Icc : s₁ ∈ Set.Icc τ (τ + δ) := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
      have hXs₁_mon : Monotone (X s₁) := mem_fundamentalTable_iff.mp (hX.2.2.1 s₁)
      have hle := hXs₁_mon (le_of_lt hii1)
      rw [haff_right s₁ hs₁_Icc, ← hvXR_eq] at hle
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heqX] at hle
      have hpos : 0 < s₁ - τ := by dsimp [s₁]; linarith
      nlinarith
    have hpost_Y : rightVelocityMap Y τ i ≤ rightVelocityMap Y τ i1 := by rw [hVR]; exact hpost_X
    have hsum_sq_Y : rightVelocityMap Y τ i + rightVelocityMap Y τ i1 = vYL i + vYL i1 ∧
        rightVelocityMap Y τ i ^ 2 + rightVelocityMap Y τ i1 ^ 2 = vYL i ^ 2 + vYL i1 ^ 2 := by
      have hmYτ := hmomY τ
      rw [hvYL_eq, hV0] at hmYτ
      have hother' : ∀ k : Fin N, k ≠ i → k ≠ i1 → rightVelocityMap Y τ k = vYL k := by
        intro k hki hki1
        have hY_iso : ∀ j : Fin N, j ≠ k → Y τ j ≠ Y τ k := by
          intro j hjk heqjk
          rw [hYτ] at heqjk
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact hki1 (huniq j k hlt heqjk).2
          · exact hki (huniq k j hgt heqjk.symm).1
        rw [isLocalCollision_def] at hlocY
        have h1 := hlocY τ k hY_iso
        rw [hvYL_eq] at h1
        exact h1
      obtain ⟨hYcont, S, hlocS⟩ := (isPiecewiseAffine_def Y).mp hY.1
      obtain ⟨δ, hδ, vYR, haff_right⟩ := exists_right_affine_Icc hYcont hlocS τ
      have hvYR_eq : rightVelocityMap Y τ = vYR :=
        rightVelocityMap_of_affine_Icc ⟨le_rfl, by linarith⟩ haff_right
      let s₁ : ℝ := τ + δ / 2
      have hvYs₁ : velocityMap Y s₁ = rightVelocityMap Y τ := by
        rw [velocityMap_of_affine_Icc ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩ haff_right,
          hvYR_eq]
      have hmYs₁ := hmomY s₁
      rw [hvYs₁, hV0] at hmYs₁
      exact two_coord_eq_of_sum_and_sq (ne_of_lt hii1) hother'
        (hmYs₁.1.trans hmYτ.1.symm) (hmYs₁.2.trans hmYτ.2.symm)
    obtain ⟨hY1, hY2⟩ := twoParticle_collision_unique hsum_sq_Y.1 hsum_sq_Y.2 hpost_Y hvYL_pre
    have hsumX : rightVelocityMap Y τ i + rightVelocityMap Y τ i1 = vXL i + vXL i1 := by
      linarith [hsum_sq_Y.1, hsum2]
    have hsqX : rightVelocityMap Y τ i ^ 2 + rightVelocityMap Y τ i1 ^ 2 =
        vXL i ^ 2 + vXL i1 ^ 2 := by
      linarith [hsum_sq_Y.2, hsq2]
    obtain ⟨hX1, hX2⟩ := twoParticle_collision_unique hsumX hsqX hpost_Y hvXL_pre
    ext k
    by_cases hki : k = i
    · subst hki
      have : vYL i1 = vXL i1 := hY1.symm.trans hX1
      linarith [hsum2]
    · by_cases hki1 : k = i1
      · subst hki1
        have : vYL i = vXL i := hY2.symm.trans hX2
        linarith [hsum2]
      · exact hother k hki hki1
  · rw [isBilliardTrajectory_def] at hY hX
    have hdiffX : DifferentiableAt ℝ X τ := by
      by_contra hnot
      exact hbd (hX.2.2.2 τ hnot)
    have hbdY : Y τ ∉ tableBoundary N := by rwa [hYτ]
    have hdiffY : DifferentiableAt ℝ Y τ := by
      by_contra hnot
      exact hbdY (hY.2.2.2 τ hnot)
    have h1 := velocityMap_eq_rightVelocityMap_of_differentiableAt hdiffY
    have h2 := velocityMap_eq_rightVelocityMap_of_differentiableAt hdiffX
    rw [← hvYL_eq, h1, hVR, ← h2, hvXL_eq]

private theorem pairwise_lt_of_sort {S : Finset ℝ} :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·))
  have hne := List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·))
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hne i j hi hj hij)

/-- For $Z_0 \in \mathcal{G}$, there is a unique momentum- and energy-conserving contact-local
billiard trajectory $Y : \mathbb{R} \to \mathcal{Q}$ with $Y(0) = Z_0.1$ and $V(0) = Z_0.2$,
namely `weylTrajectory N Z₀`. -/
theorem billiardTrajectory_eq_weylTrajectory {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) {Y : ℝ → ConfigSpace N}
    (hY : IsBilliardTrajectory N Y) (hmom : ConservesMomentumAndEnergy Y)
    (hloc : IsLocalCollision N Y)
    (hY0 : Y 0 = Z₀.1) (hV0 : velocityMap Y 0 = Z₀.2) :
    Y = weylTrajectory N Z₀ := by
  let X := weylTrajectory N Z₀
  have hX : IsBilliardTrajectory N X := weylTrajectory_isBilliardTrajectory hZ₀
  have hinitX := weylTrajectory_initial hZ₀
  obtain ⟨hYcont, SY, hlocY⟩ :=
    (isPiecewiseAffine_def Y).mp ((isBilliardTrajectory_def N Y).mp hY).1
  obtain ⟨hXcont, SX, hlocX⟩ :=
    (isPiecewiseAffine_def X).mp ((isBilliardTrajectory_def N X).mp hX).1
  let S : Finset ℝ := SY ∪ SX
  have hlocY' : ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), Y s = x₀ + s • v₀ :=
    fun t ht => hlocY t (fun h => ht (Finset.mem_union_left _ h))
  have hlocX' : ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀ :=
    fun t ht => hlocX t (fun h => ht (Finset.mem_union_right _ h))
  have hpos : ∀ t : ℝ, 0 ≤ t → Y t = X t := by
    let L := (S.filter (0 < ·)).sort (· ≤ ·)
    have hind : ∀ (L' : List ℝ), L'.Pairwise (· < ·) →
        ∀ a : ℝ, (∀ x ∈ L', a < x) → (∀ t ∈ S, a < t → t ∈ L') →
          Y a = X a → velocityMap Y a = velocityMap X a →
            ∀ t : ℝ, a ≤ t → Y t = X t := by
      intro L'
      induction L' with
      | nil =>
        intro _ a _ hcov hYa hVa t hat
        have hdisj : ∀ s ∈ Set.Ioi a, s ∉ S := fun s hs hsS =>
          List.not_mem_nil (hcov s hsS hs)
        obtain ⟨vYR, haffY⟩ := eq_affine_on_Ici_of_isPiecewiseAffine hYcont hlocY' hdisj
        obtain ⟨vXR, haffX⟩ := eq_affine_on_Ici_of_isPiecewiseAffine hXcont hlocX' hdisj
        have hv_eq : vYR = vXR := slope_match_right_at hZ₀ hY hmom hloc hV0 zero_lt_one hYa hVa
          (fun s hs => haffY s hs.1) (fun s hs => haffX s hs.1)
        rw [haffY t hat, haffX t hat, hYa, hv_eq]
      | cons b rest ih =>
        intro hpair a halt hcov hYa hVa t hat
        obtain ⟨hb_rest, hrest_pair⟩ := List.pairwise_cons.mp hpair
        have hab : a < b := halt b (List.mem_cons.mpr (Or.inl rfl))
        have hdisj : ∀ s ∈ Set.Ioo a b, s ∉ S := by
          intro s hs hsS
          rcases List.mem_cons.mp (hcov s hsS hs.1) with rfl | hrest
          · exact lt_irrefl _ hs.2
          · exact not_lt_of_ge (le_of_lt (hb_rest s hrest)) hs.2
        obtain ⟨vYR, haffY⟩ := eq_affine_on_Icc_of_isPiecewiseAffine hYcont hlocY' hab hdisj
        obtain ⟨vXR, haffX⟩ := eq_affine_on_Icc_of_isPiecewiseAffine hXcont hlocX' hab hdisj
        have hv_eq : vYR = vXR := slope_match_right_at hZ₀ hY hmom hloc hV0
          (sub_pos.mpr hab) hYa hVa
          (fun s hs => haffY s ⟨hs.1, by linarith [hs.2]⟩)
          (fun s hs => haffX s ⟨hs.1, by linarith [hs.2]⟩)
        have hIcc : ∀ s ∈ Set.Icc a b, Y s = X s := fun s hs => by
          rw [haffY s hs, haffX s hs, hYa, hv_eq]
        by_cases htb : t ≤ b
        · exact hIcc t ⟨hat, htb⟩
        · push Not at htb
          have hYb : Y b = X b := hIcc b ⟨le_of_lt hab, le_rfl⟩
          have hVb : velocityMap Y b = velocityMap X b := by
            rw [velocityMap_of_affine_Icc ⟨hab, le_rfl⟩ haffY,
              velocityMap_of_affine_Icc ⟨hab, le_rfl⟩ haffX, hv_eq]
          refine ih hrest_pair b hb_rest (fun s hsS hbs => ?_) hYb hVb t (le_of_lt htb)
          rcases List.mem_cons.mp (hcov s hsS (hab.trans hbs)) with rfl | hrest
          · exact absurd hbs (lt_irrefl _)
          · exact hrest
    refine hind L pairwise_lt_of_sort 0 (fun x hx => ?_) (fun t htS ht0 => ?_)
      (hY0.trans hinitX.1.symm) (hV0.trans hinitX.2.symm)
    · exact (Finset.mem_filter.mp ((S.filter (0 < ·)).mem_sort (· ≤ ·) |>.mp hx)).2
    · exact ((S.filter (0 < ·)).mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨htS, ht0⟩)
  have hVR0 : rightVelocityMap Y 0 = rightVelocityMap X 0 := by
    rcases ((isLeftRightDiff_def X).mp ((isBilliardTrajectory_def N X).mp hX).2.1 0).2 with
      ⟨vR, hvR⟩
    have hvR_eq : rightVelocityMap X 0 = vR := rightVelocityMap_eq_of_hasDerivWithinAt hvR
    have hvR_Y : HasDerivWithinAt Y vR (Set.Ici 0) 0 :=
      hvR.congr_of_eventuallyEq_of_mem
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs => hpos s hs)
        (Set.mem_Ici.mpr le_rfl)
    rw [hvR_eq, rightVelocityMap_eq_of_hasDerivWithinAt hvR_Y]
  have hneg : ∀ t : ℝ, t ≤ 0 → Y t = X t := by
    let Sneg := (S.filter (· < 0)).image (fun x => -x)
    let L := Sneg.sort (· ≤ ·)
    have hind : ∀ (L' : List ℝ), L'.Pairwise (· < ·) →
        ∀ a : ℝ, (∀ x ∈ L', a < x) → (∀ t ∈ S, t < -a → -t ∈ L') →
          Y (-a) = X (-a) → rightVelocityMap Y (-a) = rightVelocityMap X (-a) →
            ∀ t : ℝ, t ≤ -a → Y t = X t := by
      intro L'
      induction L' with
      | nil =>
        intro _ a _ hcov hYa hVa t hta
        have hdisj : ∀ s ∈ Set.Iio (-a), s ∉ S := fun s hs hsS =>
          List.not_mem_nil (hcov s hsS hs)
        obtain ⟨vYL, haffY⟩ := eq_affine_on_Iic_of_isPiecewiseAffine hYcont hlocY' hdisj
        obtain ⟨vXL, haffX⟩ := eq_affine_on_Iic_of_isPiecewiseAffine hXcont hlocX' hdisj
        have hv_eq : vYL = vXL := slope_match_left_at hZ₀ hY hmom hloc hV0 zero_lt_one hYa hVa
          (fun s hs => haffY s hs.2) (fun s hs => haffX s hs.2)
        rw [haffY t hta, haffX t hta, hYa, hv_eq]
      | cons b rest ih =>
        intro hpair a halt hcov hYa hVa t hta
        obtain ⟨hb_rest, hrest_pair⟩ := List.pairwise_cons.mp hpair
        have hab : a < b := halt b (List.mem_cons.mpr (Or.inl rfl))
        have hdisj : ∀ s ∈ Set.Ioo (-b) (-a), s ∉ S := by
          intro s hs hsS
          rcases List.mem_cons.mp (hcov s hsS hs.2) with heq | hrest
          · linarith [hs.1]
          · have hlt := hb_rest (-s) hrest
            linarith [hs.1]
        obtain ⟨vYL, haffY⟩ := eq_affine_on_Icc_of_isPiecewiseAffine hYcont hlocY'
          (by linarith : -b < -a) hdisj
        have haffY' : ∀ s ∈ Set.Icc (-a - (b - a)) (-a), Y s = Y (-a) + (s - (-a)) • vYL := by
          intro s hs
          have hs' : s ∈ Set.Icc (-b) (-a) := ⟨by linarith [hs.1], hs.2⟩
          have h1 := haffY s hs'
          have h2 := haffY (-a) ⟨by linarith, le_rfl⟩
          calc
            Y s = Y (-b) + (s - (-b)) • vYL := h1
            _ = (Y (-b) + (-a - (-b)) • vYL) + (s - (-a)) • vYL := by
                rw [add_assoc, ← add_smul]
                congr 2
                ring
            _ = Y (-a) + (s - (-a)) • vYL := by rw [← h2]
        obtain ⟨vXL, haffX⟩ := eq_affine_on_Icc_of_isPiecewiseAffine hXcont hlocX'
          (by linarith : -b < -a) hdisj
        have haffX' : ∀ s ∈ Set.Icc (-a - (b - a)) (-a), X s = X (-a) + (s - (-a)) • vXL := by
          intro s hs
          have hs' : s ∈ Set.Icc (-b) (-a) := ⟨by linarith [hs.1], hs.2⟩
          have h1 := haffX s hs'
          have h2 := haffX (-a) ⟨by linarith, le_rfl⟩
          calc
            X s = X (-b) + (s - (-b)) • vXL := h1
            _ = (X (-b) + (-a - (-b)) • vXL) + (s - (-a)) • vXL := by
                rw [add_assoc, ← add_smul]
                congr 2
                ring
            _ = X (-a) + (s - (-a)) • vXL := by rw [← h2]
        have hv_eq : vYL = vXL := slope_match_left_at hZ₀ hY hmom hloc hV0
          (sub_pos.mpr hab) hYa hVa haffY' haffX'
        have hIcc : ∀ s ∈ Set.Icc (-b) (-a), Y s = X s := fun s hs => by
          have hs' : s ∈ Set.Icc (-a - (b - a)) (-a) := ⟨by linarith [hs.1], hs.2⟩
          rw [haffY' s hs', haffX' s hs', hYa, hv_eq]
        by_cases htb : -b ≤ t
        · exact hIcc t ⟨htb, hta⟩
        · push Not at htb
          have hYb : Y (-b) = X (-b) := hIcc (-b) ⟨le_rfl, by linarith⟩
          have hVb : rightVelocityMap Y (-b) = rightVelocityMap X (-b) := by
            rw [rightVelocityMap_of_affine_Icc ⟨le_rfl, by linarith⟩ haffY,
              rightVelocityMap_of_affine_Icc ⟨le_rfl, by linarith⟩ haffX, hv_eq]
          refine ih hrest_pair b hb_rest (fun s hsS hbs => ?_) hYb hVb t (le_of_lt htb)
          rcases List.mem_cons.mp (hcov s hsS (by linarith)) with heq | hrest
          · linarith
          · exact hrest
    have hind0 := hind L pairwise_lt_of_sort 0 (fun x hx => ?_) (fun t htS ht0 => ?_)
      (by simpa using hpos 0 le_rfl) (by simpa using hVR0)
    · simpa using hind0
    · have hx' := Finset.mem_image.mp ((Sneg.mem_sort (· ≤ ·)).mp hx)
      rcases hx' with ⟨y, hy, rfl⟩
      have hy0 := (Finset.mem_filter.mp hy).2
      linarith
    · rw [neg_zero] at ht0
      exact (Sneg.mem_sort (· ≤ ·)).mpr
        (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, ht0⟩, rfl⟩)
  funext t
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · exact hneg t ht

end

end Papers.arxiv_2311_00446
