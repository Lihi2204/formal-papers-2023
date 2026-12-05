module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique G. Alvarado, Louisa Catalano, Tomás
   Merchán, Lisa Naples, "Asymptotics of maximum distance minimizers", arXiv:2309.08055,
   https://arxiv.org/abs/2309.08055, DOI: https://doi.org/10.1007/s10231-026-01702-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08055.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Circle Families Covering Euclidean Balls

This module formalizes planar Euclidean circles in `EuclideanSpace ℝ (Fin n)`, finite piecewise
Lipschitz curve concatenation on `[0, 1]`, and the `n`-dimensional ball-covering circle cluster
used for the upper bound in the general bi-Hölder Maximum Distance Problem asymptotics.

## Main declarations

- `Papers.arxiv_2309_08055.concatUnitChain`: uniform `[0, 1]`-parameterization concatenating
  `m + 1` endpoint-compatible Lipschitz curves on `[0, 1]`.
- `Papers.arxiv_2309_08055.planarCircleParam`, `Papers.arxiv_2309_08055.planarCircle`:
  trigonometric parameterization and image set of a circle of radius `R` centered at `c` in the
  plane spanned by `u, v ∈ ℝⁿ`, together with rectifiability and sharp `2πR` length bounds.
- `Papers.arxiv_2309_08055.orthogonalSphereNetSize`,
  `Papers.arxiv_2309_08055.orthogonalSphereNet`,
  `Papers.arxiv_2309_08055.planarCircleFamily`,
  `Papers.arxiv_2309_08055.sphereCircleClusterParam`: a dimension-only finite `(1 / 5)`-net on
  the unit sphere orthogonal to the first coordinate axis, the associated `N(n)`-circle cluster of
  radius `r / 2` sharing a common north pole, and its closed `[0, 1]` loop parameterization.
- `Papers.arxiv_2309_08055.closedBall_subset_iUnion_cthickening_planarCircleFamily`,
  `Papers.arxiv_2309_08055.exists_planarCircle_cover_closedBall`: coverage of
  `Metric.closedBall c (11 / 10 * r)` by the closed `r`-neighborhoods of `N(n)` planar circles of
  radius `r / 2` centered at `c`.

## Source correspondence

Formalizes Appendix A from `arXiv:2309.08055`
(`AsymptoticsPaper.tex`):
- Appendix A (`\label{sec:Variation}`, lines 1006–1025), together with
  the common-pole intersection requirement from `\label{lem: upper bound}` (lines 811–813):
  `planarCircle`, `isRectifiableCurve_planarCircle`, `toReal_hausdorffMeasure_planarCircle_le`,
  `planarCircleFamily`, `sphereCircleClusterParam`,
  `closedBall_subset_iUnion_cthickening_planarCircleFamily`,
  `exists_planarCircle_cover_closedBall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_08055

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Finite concatenation of Lipschitz curves on `[0, 1]` -/

/-- Piecewise curve on `[0, m + 1]` concatenating `m + 1` curves `f 0, ..., f m` defined on
`[0, 1]`, placing `f k` on `[k, k + 1]`. -/
noncomputable def concatChainOnIcc {n : ℕ} (f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin n)
  | 0, t => f 0 t
  | m + 1, t =>
      if t ≤ (m + 1 : ℝ) then concatChainOnIcc f m t else f (m + 1) (t - (m + 1 : ℝ))

private theorem concatChainOnIcc_zero_left {n : ℕ} (f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    ∀ m : ℕ, concatChainOnIcc f m 0 = f 0 0
  | 0 => rfl
  | m + 1 => by
    have hle : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
    simp [concatChainOnIcc, hle, concatChainOnIcc_zero_left f m]

private theorem concatChainOnIcc_end {n : ℕ} (f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    ∀ m : ℕ, concatChainOnIcc f m (m + 1 : ℝ) = f m 1
  | 0 => by simp [concatChainOnIcc]
  | m + 1 => by
    have hnot : ¬ (((m + 1 : ℕ) + 1 : ℝ) ≤ (m + 1 : ℝ)) := by
      push_cast
      linarith
    have hsub : ((m + 1 : ℕ) + 1 : ℝ) - (m + 1 : ℝ) = 1 := by
      push_cast
      ring
    change (if (((m + 1 : ℕ) + 1 : ℝ) ≤ (m + 1 : ℝ)) then concatChainOnIcc f m _
      else f (m + 1) (((m + 1 : ℕ) + 1 : ℝ) - (m + 1 : ℝ))) = f (m + 1) 1
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, hsub]

private theorem concatChainOnIcc_eq_left {n : ℕ} (f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (m : ℕ)
    {t : ℝ} (ht : t ≤ (m + 1 : ℝ)) :
    concatChainOnIcc f (m + 1) t = concatChainOnIcc f m t := by
  simp [concatChainOnIcc, ht]

private theorem concatChainOnIcc_eq_right {n : ℕ} {f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hjoin : f m 1 = f (m + 1) 0) {t : ℝ} (ht : (m + 1 : ℝ) ≤ t) :
    concatChainOnIcc f (m + 1) t = f (m + 1) (t - (m + 1 : ℝ)) := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [concatChainOnIcc_eq_left f m le_rfl, concatChainOnIcc_end f m, sub_self, hjoin]
  · have hnot : ¬ (t ≤ (m + 1 : ℝ)) := not_le.mpr hlt
    simp [concatChainOnIcc, hnot]

private theorem image_concatChainOnIcc_Icc {n : ℕ} {f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} :
    ∀ (m : ℕ), (∀ k < m, f k 1 = f (k + 1) 0) →
      concatChainOnIcc f m '' Set.Icc (0 : ℝ) (m + 1 : ℝ) =
        ⋃ k ≤ m, f k '' Set.Icc (0 : ℝ) 1
  | 0, _ => by
    ext x
    simp [concatChainOnIcc]
  | m + 1, hjoin => by
    have ih := image_concatChainOnIcc_Icc m (fun k hk ↦ hjoin k (Nat.lt_succ_of_lt hk))
    have hm : f m 1 = f (m + 1) 0 := hjoin m (Nat.lt_succ_self m)
    have hsplit : Set.Icc (0 : ℝ) ((m + 1 : ℕ) + 1 : ℝ) =
        Set.Icc 0 (m + 1 : ℝ) ∪ Set.Icc (m + 1 : ℝ) ((m + 1 : ℕ) + 1 : ℝ) := by
      refine (Icc_union_Icc_eq_Icc (by positivity) ?_).symm
      push_cast
      linarith
    have hleft : concatChainOnIcc f (m + 1) '' Set.Icc (0 : ℝ) (m + 1 : ℝ) =
        concatChainOnIcc f m '' Set.Icc (0 : ℝ) (m + 1 : ℝ) :=
      image_congr fun t ht ↦ concatChainOnIcc_eq_left f m ht.2
    have hright : concatChainOnIcc f (m + 1) '' Set.Icc (m + 1 : ℝ) ((m + 1 : ℕ) + 1 : ℝ) =
        f (m + 1) '' Set.Icc (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        rw [concatChainOnIcc_eq_right hm ht1]
        refine ⟨t - (m + 1 : ℝ), ⟨sub_nonneg.mpr ht1, ?_⟩, rfl⟩
        push_cast at ht2 ⊢
        linarith
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        refine ⟨s + (m + 1 : ℝ), ⟨by linarith, ?_⟩, ?_⟩
        · push_cast
          linarith
        · rw [concatChainOnIcc_eq_right hm (by linarith), add_sub_cancel_right]
    rw [hsplit, image_union, hleft, ih, hright]
    ext y
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨k, hk, hy⟩ | hy)
      · exact ⟨k, Nat.le_succ_of_le hk, hy⟩
      · exact ⟨m + 1, le_rfl, hy⟩
    · rintro ⟨k, hk, hy⟩
      rcases Nat.of_le_succ hk with hle | rfl
      · exact Or.inl ⟨k, hle, hy⟩
      · exact Or.inr hy

private theorem lipschitzOnWith_concatChainOnIcc {n : ℕ} {K : ℝ≥0}
    {f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} :
    ∀ (m : ℕ), (∀ k ≤ m, LipschitzOnWith K (f k) (Set.Icc 0 1)) →
      (∀ k < m, f k 1 = f (k + 1) 0) →
      LipschitzOnWith K (concatChainOnIcc f m) (Set.Icc 0 (m + 1 : ℝ))
  | 0, hlip, _ => by
    simpa [concatChainOnIcc] using hlip 0 le_rfl
  | m + 1, hlip, hjoin => by
    have ih := lipschitzOnWith_concatChainOnIcc m
      (fun k hk ↦ hlip k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hjoin k (Nat.lt_succ_of_lt hk))
    have hm_join : f m 1 = f (m + 1) 0 := hjoin m (Nat.lt_succ_self m)
    have hm_lip : LipschitzOnWith K (f (m + 1)) (Set.Icc 0 1) := hlip (m + 1) le_rfl
    let p : ℝ := (m + 1 : ℝ)
    let q : ℝ := ((m + 1 : ℕ) + 1 : ℝ)
    have hp0 : 0 ≤ p := by positivity
    have hstep : ∀ {x y : ℝ}, x ∈ Set.Icc 0 q → y ∈ Set.Icc 0 q → x ≤ y →
        dist (concatChainOnIcc f (m + 1) x) (concatChainOnIcc f (m + 1) y) ≤ K * (y - x) := by
      intro x y hx hy hxy
      rcases le_total y p with hyp | hpy
      · have hx' : x ∈ Set.Icc 0 p := ⟨hx.1, hxy.trans hyp⟩
        have hy' : y ∈ Set.Icc 0 p := ⟨hy.1, hyp⟩
        rw [concatChainOnIcc_eq_left f m hx'.2, concatChainOnIcc_eq_left f m hy'.2]
        have hd := ih.dist_le_mul x hx' y hy'
        rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)] at hd
      · rcases le_total p x with hpx | hxp
        · rw [concatChainOnIcc_eq_right hm_join hpx, concatChainOnIcc_eq_right hm_join hpy]
          have hx' : x - p ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨sub_nonneg.mpr hpx, ?_⟩
            have hxq := hx.2
            dsimp [p, q] at hxq ⊢
            push_cast at hxq ⊢
            linarith
          have hy' : y - p ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨sub_nonneg.mpr hpy, ?_⟩
            have hyq := hy.2
            dsimp [p, q] at hyq ⊢
            push_cast at hyq ⊢
            linarith
          have hd := hm_lip.dist_le_mul (x - p) hx' (y - p) hy'
          have hsub : dist (x - p) (y - p) = y - x := by
            rw [Real.dist_eq, show (x - p) - (y - p) = -(y - x) by ring, abs_neg,
              abs_of_nonneg (sub_nonneg.mpr hxy)]
          rwa [hsub] at hd
        · have hx' : x ∈ Set.Icc 0 p := ⟨hx.1, hxp⟩
          have hp_mem : p ∈ Set.Icc 0 p := ⟨hp0, le_rfl⟩
          have hd1 := ih.dist_le_mul x hx' p hp_mem
          have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
          have hy' : y - p ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨sub_nonneg.mpr hpy, ?_⟩
            have hyq := hy.2
            dsimp [p, q] at hyq ⊢
            push_cast at hyq ⊢
            linarith
          have hd2 := hm_lip.dist_le_mul 0 h0_mem (y - p) hy'
          have heq_x : concatChainOnIcc f (m + 1) x = concatChainOnIcc f m x :=
            concatChainOnIcc_eq_left f m hxp
          have heq_p1 : concatChainOnIcc f (m + 1) p = concatChainOnIcc f m p :=
            concatChainOnIcc_eq_left f m le_rfl
          have heq_p2 : concatChainOnIcc f (m + 1) p = f (m + 1) 0 := by
            simpa [p] using concatChainOnIcc_eq_right hm_join (le_refl p)
          have heq_y : concatChainOnIcc f (m + 1) y = f (m + 1) (y - p) :=
            concatChainOnIcc_eq_right hm_join hpy
          have hd1' :
              dist (concatChainOnIcc f (m + 1) x) (concatChainOnIcc f (m + 1) p) ≤ K * (p - x) := by
            rw [heq_x, heq_p1]
            rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxp)] at hd1
          have hd2' :
              dist (concatChainOnIcc f (m + 1) p) (concatChainOnIcc f (m + 1) y) ≤ K * (y - p) := by
            rw [heq_p2, heq_y]
            rwa [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hpy)] at hd2
          calc
            dist (concatChainOnIcc f (m + 1) x) (concatChainOnIcc f (m + 1) y)
              ≤ dist (concatChainOnIcc f (m + 1) x) (concatChainOnIcc f (m + 1) p) +
                  dist (concatChainOnIcc f (m + 1) p) (concatChainOnIcc f (m + 1) y) :=
                    dist_triangle _ _ _
            _ ≤ K * (p - x) + K * (y - p) := add_le_add hd1' hd2'
            _ = K * (y - x) := by ring
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rcases le_total x y with hxy | hyx
    · have hd := hstep hx hy hxy
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    · rw [dist_comm, dist_comm x y]
      have hd := hstep hy hx hyx
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- Uniform `[0, 1]`-parameterization concatenating `m + 1` curves `f 0, ..., f m` defined on
`[0, 1]` by rescaling `[0, 1]` onto `[0, m + 1]`. -/
noncomputable def concatUnitChain {n : ℕ} (f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (m : ℕ)
    (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  concatChainOnIcc f m (((m : ℝ) + 1) * t)

/-- Definitional unfolding of `concatUnitChain`. -/
theorem concatUnitChain_def {n : ℕ} (f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    concatUnitChain f m = fun t ↦ concatChainOnIcc f m (((m : ℝ) + 1) * t) := by
  rfl

@[simp]
theorem concatUnitChain_zero {n : ℕ} (f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    concatUnitChain f m 0 = f 0 0 := by
  simp [concatUnitChain, concatChainOnIcc_zero_left]

@[simp]
theorem concatUnitChain_one {n : ℕ} (f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    concatUnitChain f m 1 = f m 1 := by
  simp [concatUnitChain, concatChainOnIcc_end]

/-- The image of `[0, 1]` under `concatUnitChain f m` is the union of the `[0, 1]`-images of
`f 0, ..., f m` whenever consecutive endpoints match. -/
theorem image_concatUnitChain_Icc {n : ℕ} {f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hjoin : ∀ k < m, f k 1 = f (k + 1) 0) :
    concatUnitChain f m '' Set.Icc (0 : ℝ) 1 = ⋃ k ≤ m, f k '' Set.Icc (0 : ℝ) 1 := by
  have hscale : (fun t : ℝ ↦ ((m : ℝ) + 1) * t) '' Set.Icc (0 : ℝ) 1 =
      Set.Icc (0 : ℝ) ((m : ℝ) + 1) := by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    ext s
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨s / ((m : ℝ) + 1), ⟨div_nonneg hs0 hm.le, (div_le_one hm).mpr hs1⟩,
        mul_div_cancel₀ s hm.ne'⟩
  calc
    concatUnitChain f m '' Set.Icc (0 : ℝ) 1
      = concatChainOnIcc f m '' ((fun t : ℝ ↦ ((m : ℝ) + 1) * t) '' Set.Icc (0 : ℝ) 1) := by
          rw [← image_comp]
          rfl
    _ = concatChainOnIcc f m '' Set.Icc (0 : ℝ) ((m : ℝ) + 1) := by rw [hscale]
    _ = ⋃ k ≤ m, f k '' Set.Icc (0 : ℝ) 1 := image_concatChainOnIcc_Icc m hjoin

/-- If each `f k` (`k ≤ m`) is `K`-Lipschitz on `[0, 1]` and consecutive endpoints agree, then
`concatUnitChain f m` is `((m + 1) * K)`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_concatUnitChain {n : ℕ} {K : ℝ≥0}
    {f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hlip : ∀ k ≤ m, LipschitzOnWith K (f k) (Set.Icc 0 1))
    (hjoin : ∀ k < m, f k 1 = f (k + 1) 0) :
    LipschitzOnWith (((m : ℝ≥0) + 1) * K) (concatUnitChain f m) (Set.Icc 0 1) := by
  have hchain := lipschitzOnWith_concatChainOnIcc m hlip hjoin
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx' : ((m : ℝ) + 1) * x ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1) :=
    ⟨mul_nonneg (by positivity) hx.1, by nlinarith [hx.2]⟩
  have hy' : ((m : ℝ) + 1) * y ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1) :=
    ⟨mul_nonneg (by positivity) hy.1, by nlinarith [hy.2]⟩
  have hd := hchain.dist_le_mul _ hx' _ hy'
  have hdist : dist (((m : ℝ) + 1) * x) (((m : ℝ) + 1) * y) = ((m : ℝ) + 1) * dist x y := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc
    dist (concatUnitChain f m x) (concatUnitChain f m y)
      ≤ K * (((m : ℝ) + 1) * dist x y) := by simpa [concatUnitChain, hdist] using hd
    _ = (((m : ℝ≥0) + 1) * K : ℝ≥0) * dist x y := by
      push_cast
      ring

/-! ### Planar circles in `ℝⁿ` -/

/-- Trigonometric parameterization of the circle of radius `R` centered at `c` in the plane
spanned by `u, v ∈ ℝⁿ`: `θ ↦ c + (R * Real.cos θ) • u + (R * Real.sin θ) • v`. -/
noncomputable def planarCircleParam {n : ℕ} (c u v : EuclideanSpace ℝ (Fin n)) (R θ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  c + (R * Real.cos θ) • u + (R * Real.sin θ) • v

/-- Definitional unfolding of `planarCircleParam`. -/
theorem planarCircleParam_def {n : ℕ} (c u v : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    planarCircleParam c u v R =
      fun θ ↦ c + (R * Real.cos θ) • u + (R * Real.sin θ) • v := by
  rfl

@[simp, grind =]
theorem planarCircleParam_apply {n : ℕ} (c u v : EuclideanSpace ℝ (Fin n)) (R θ : ℝ) :
    planarCircleParam c u v R θ = c + (R * Real.cos θ) • u + (R * Real.sin θ) • v := by
  rfl

/-- The planar Euclidean circle of radius `R` centered at `c` spanned by `u, v ∈ ℝⁿ`, defined as
`(fun θ : ℝ ↦ c + (R * Real.cos θ) • u + (R * Real.sin θ) • v) '' Set.Icc 0 (2 * Real.pi)`. -/
noncomputable def planarCircle {n : ℕ} (c u v : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun θ : ℝ ↦ c + (R * Real.cos θ) • u + (R * Real.sin θ) • v) '' Set.Icc 0 (2 * Real.pi)

/-- Definitional unfolding of `planarCircle`. -/
theorem planarCircle_def {n : ℕ} (c u v : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    planarCircle c u v R =
      (fun θ : ℝ ↦ c + (R * Real.cos θ) • u + (R * Real.sin θ) • v) '' Set.Icc 0 (2 * Real.pi) := by
  rfl

/-- Rewriting `planarCircle` as the image of `[0, 2π]` under `planarCircleParam`. -/
theorem planarCircle_eq_image_planarCircleParam {n : ℕ} (c u v : EuclideanSpace ℝ (Fin n))
    (R : ℝ) :
    planarCircle c u v R = planarCircleParam c u v R '' Set.Icc 0 (2 * Real.pi) := by
  rfl

/-- Every planar circle `planarCircle c u v R` passes through `c + R • u` (at `θ = 0`). -/
theorem add_smul_mem_planarCircle {n : ℕ} (c u v : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    c + R • u ∈ planarCircle c u v R := by
  refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
  simp

/-- Every planar circle `planarCircle c u v R` passes through `c - R • u` (at `θ = π`). -/
theorem sub_smul_mem_planarCircle {n : ℕ} (c u v : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    c - R • u ∈ planarCircle c u v R := by
  refine ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
  simp [sub_eq_add_neg]

private theorem norm_add_smul_orthogonal {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    huv, hvu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
  ring

private theorem sq_cos_sub_add_sq_sin_sub_le (θ₁ θ₂ : ℝ) :
    (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤ (θ₁ - θ₂) ^ 2 := by
  have h1 := Real.cos_sq_add_sin_sq θ₁
  have h2 := Real.cos_sq_add_sin_sq θ₂
  have hsub := Real.cos_sub θ₁ θ₂
  have hdouble : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    have hc := Real.cos_two_mul ((θ₁ - θ₂) / 2)
    have hs := Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
    rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at hc
    linarith
  have hid : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
      4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    nlinarith
  have hsin : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((θ₁ - θ₂) / 2)]
    exact sq_le_sq.mpr (by simpa using hsin)
  nlinarith

/-- For orthonormal `u, v ∈ ℝⁿ` and `0 ≤ R`, `planarCircleParam c u v R` is globally
`R`-Lipschitz. -/
theorem lipschitzWith_planarCircleParam {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith R.toNNReal (planarCircleParam c u v R) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  have hdiff : planarCircleParam c u v R θ₁ - planarCircleParam c u v R θ₂ =
      (R * (Real.cos θ₁ - Real.cos θ₂)) • u + (R * (Real.sin θ₁ - Real.sin θ₂)) • v := by
    simp only [planarCircleParam_apply]
    rw [mul_sub, mul_sub, sub_smul, sub_smul]
    abel
  have hsq : ‖planarCircleParam c u v R θ₁ - planarCircleParam c u v R θ₂‖ ^ 2 ≤
      (R * |θ₁ - θ₂|) ^ 2 := by
    rw [hdiff, norm_add_smul_orthogonal hu hv huv]
    have htrig := sq_cos_sub_add_sq_sin_sub_le θ₁ θ₂
    calc
      (R * (Real.cos θ₁ - Real.cos θ₂)) ^ 2 + (R * (Real.sin θ₁ - Real.sin θ₂)) ^ 2
        = R ^ 2 * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) := by ring
      _ ≤ R ^ 2 * (θ₁ - θ₂) ^ 2 := mul_le_mul_of_nonneg_left htrig (sq_nonneg R)
      _ = (R * |θ₁ - θ₂|) ^ 2 := by rw [mul_pow, sq_abs]
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal R hR]
  exact le_of_sq_le_sq hsq (mul_nonneg hR (abs_nonneg _))

/-- For orthonormal `u, v ∈ ℝⁿ` and `0 ≤ R`, `planarCircle c u v R` is a rectifiable curve. -/
theorem isRectifiableCurve_planarCircle {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    IsRectifiableCurve (planarCircle c u v R) :=
  isRectifiableCurve_image_Icc_of_lipschitzOnWith (by positivity)
    (lipschitzWith_planarCircleParam c hu hv huv hR).lipschitzOnWith

/-- For orthonormal `u, v ∈ ℝⁿ` and `0 ≤ R`, the `1`-dimensional Hausdorff measure of
`planarCircle c u v R` is at most `2πR`. -/
theorem toReal_hausdorffMeasure_planarCircle_le {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    (μH[1] (planarCircle c u v R)).toReal ≤ 2 * Real.pi * R := by
  have hlip := (lipschitzWith_planarCircleParam c hu hv huv hR).lipschitzOnWith
    (s := Set.Icc 0 (2 * Real.pi))
  have hmeas : μH[1] (planarCircle c u v R) ≤ ENNReal.ofReal (2 * Real.pi * R) := by
    calc
      μH[1] (planarCircle c u v R)
        ≤ (R.toNNReal : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
          hlip.hausdorffMeasure_image_le zero_le_one
      _ = ENNReal.ofReal R * ENNReal.ofReal (2 * Real.pi) := by
          rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, sub_zero,
            ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal R hR]
      _ = ENNReal.ofReal (2 * Real.pi * R) := by
          rw [← ENNReal.ofReal_mul hR, mul_comm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas

/-! ### Dimension-only `(1 / 5)`-net on the orthogonal unit sphere and `N(n)`-circle cluster -/

private def orthogonalUnitSphere (n : ℕ) (hn : 2 ≤ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ⟪w, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)⟫ = 0 ∧ ‖w‖ = 1}

private theorem mem_orthogonalUnitSphere_single_one {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) ∈ orthogonalUnitSphere n hn := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)
  refine ⟨?_, horth.1 ⟨1, by omega⟩⟩
  exact horth.2 (by intro h; cases Fin.mk.inj h)

private theorem exists_orthogonalSphere_finset_net (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧
      (∀ v ∈ F, v ∈ orthogonalUnitSphere n hn) ∧
      ∀ u ∈ orthogonalUnitSphere n hn, ∃ v ∈ F, ‖u - v‖ ≤ 1 / 5 := by
  have hsub : orthogonalUnitSphere n hn ⊆ Metric.closedBall 0 1 :=
    fun w hw ↦ mem_closedBall_zero_iff.mpr hw.2.le
  have htb : TotallyBounded (orthogonalUnitSphere n hn) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).totallyBounded.subset hsub
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded htb (1 / 5) (by norm_num)
  let F : Finset (EuclideanSpace ℝ (Fin n)) := htf.toFinset
  have he₁ := mem_orthogonalUnitSphere_single_one hn
  rcases mem_iUnion₂.mp (hcov he₁) with ⟨v₀, hv₀t, -⟩
  refine ⟨F, ⟨v₀, htf.mem_toFinset.mpr hv₀t⟩,
    fun v hv ↦ hts (htf.mem_toFinset.mp hv), fun u hu ↦ ?_⟩
  rcases mem_iUnion₂.mp (hcov hu) with ⟨v, hvt, huv⟩
  exact ⟨v, htf.mem_toFinset.mpr hvt, (dist_eq_norm u v ▸ (mem_ball.mp huv).le)⟩

private noncomputable def orthogonalSphereFinset (n : ℕ) (hn : 2 ≤ n) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  (exists_orthogonalSphere_finset_net n hn).choose

/-- Number `N(n) ≥ 1` of planar circles in the ball-covering circle cluster in `ℝⁿ` (`2 ≤ n`),
depending solely on the ambient dimension `n`. -/
noncomputable def orthogonalSphereNetSize (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  (orthogonalSphereFinset n hn).card

/-- `orthogonalSphereNetSize n hn` is at least `1`. -/
theorem one_le_orthogonalSphereNetSize (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ orthogonalSphereNetSize n hn :=
  Finset.card_pos.mpr (exists_orthogonalSphere_finset_net n hn).choose_spec.1

/-- Indexed `(1 / 5)`-net `v : Fin N(n) → ℝⁿ` on the unit sphere orthogonal to the first basis
vector `e₀` in `ℝⁿ` (`2 ≤ n`). -/
noncomputable def orthogonalSphereNet (n : ℕ) (hn : 2 ≤ n) :
    Fin (orthogonalSphereNetSize n hn) → EuclideanSpace ℝ (Fin n) :=
  fun j ↦ ((orthogonalSphereFinset n hn).equivFin.symm j).1

/-- Every vector in `orthogonalSphereNet n hn` is orthogonal to `e₀`. -/
theorem inner_orthogonalSphereNet_single_zero (n : ℕ) (hn : 2 ≤ n)
    (j : Fin (orthogonalSphereNetSize n hn)) :
    ⟪orthogonalSphereNet n hn j, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)⟫ = 0 := by
  have hspec := (exists_orthogonalSphere_finset_net n hn).choose_spec.2.1
  exact (hspec _ ((orthogonalSphereFinset n hn).equivFin.symm j).2).1

/-- Every vector in `orthogonalSphereNet n hn` has unit Euclidean norm. -/
theorem norm_orthogonalSphereNet (n : ℕ) (hn : 2 ≤ n)
    (j : Fin (orthogonalSphereNetSize n hn)) :
    ‖orthogonalSphereNet n hn j‖ = 1 := by
  have hspec := (exists_orthogonalSphere_finset_net n hn).choose_spec.2.1
  exact (hspec _ ((orthogonalSphereFinset n hn).equivFin.symm j).2).2

/-- Every unit vector `u ∈ ℝⁿ` orthogonal to `e₀` lies within distance `1 / 5` of some element of
`orthogonalSphereNet n hn`. -/
theorem exists_orthogonalSphereNet_norm_sub_le {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)}
    (hu_orth : ⟪u, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)⟫ = 0) (hu_norm : ‖u‖ = 1) :
    ∃ j : Fin (orthogonalSphereNetSize n hn), ‖u - orthogonalSphereNet n hn j‖ ≤ 1 / 5 := by
  have hspec := (exists_orthogonalSphere_finset_net n hn).choose_spec.2.2
  obtain ⟨v, hvF, huv⟩ := hspec u ⟨hu_orth, hu_norm⟩
  refine ⟨(orthogonalSphereFinset n hn).equivFin ⟨v, hvF⟩, ?_⟩
  simpa [orthogonalSphereNet] using huv

/-- The `j`-th planar circle of radius `r / 2` centered at `c` in `ℝⁿ` (`2 ≤ n`), spanned by the
first coordinate axis `e₀` and `orthogonalSphereNet n hn j`. -/
noncomputable def planarCircleFamily (n : ℕ) (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (j : Fin (orthogonalSphereNetSize n hn)) : Set (EuclideanSpace ℝ (Fin n)) :=
  planarCircle c (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
    (orthogonalSphereNet n hn j) (r / 2)

/-- Definitional unfolding of `planarCircleFamily`. -/
theorem planarCircleFamily_def (n : ℕ) (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (j : Fin (orthogonalSphereNetSize n hn)) :
    planarCircleFamily n hn c r j =
      planarCircle c (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
        (orthogonalSphereNet n hn j) (r / 2) := by
  rfl

/-- Every circle in `planarCircleFamily n hn c r` passes through the common north pole
`c + (r / 2) • e₀`. -/
theorem northPole_mem_planarCircleFamily (n : ℕ) (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (j : Fin (orthogonalSphereNetSize n hn)) :
    c + (r / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ∈ planarCircleFamily n hn c r j :=
  add_smul_mem_planarCircle _ _ _ _

private noncomputable def circleLoopPiece (n : ℕ) (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (k : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let j : Fin (orthogonalSphereNetSize n hn) :=
    if hk : k < orthogonalSphereNetSize n hn then ⟨k, hk⟩
    else ⟨0, one_le_orthogonalSphereNetSize n hn⟩
  planarCircleParam c (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
    (orthogonalSphereNet n hn j) (r / 2) (2 * Real.pi * s)

/-- Closed `[0, 1]`-parameterization looping sequentially around all `N(n)` circles of
`planarCircleFamily n hn c r`, starting and ending at the common north pole
`c + (r / 2) • e₀`. -/
noncomputable def sphereCircleClusterParam (n : ℕ) (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  concatUnitChain (circleLoopPiece n hn c r) (orthogonalSphereNetSize n hn - 1) t

@[simp]
theorem sphereCircleClusterParam_zero (n : ℕ) (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    sphereCircleClusterParam n hn c r 0 =
      c + (r / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  simp [sphereCircleClusterParam, circleLoopPiece]

@[simp]
theorem sphereCircleClusterParam_one (n : ℕ) (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    sphereCircleClusterParam n hn c r 1 =
      c + (r / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  simp [sphereCircleClusterParam, circleLoopPiece]

/-- For `0 ≤ r`, `sphereCircleClusterParam n hn c r` is `(N(n) * π * r)`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_sphereCircleClusterParam (n : ℕ) (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    LipschitzOnWith ((orthogonalSphereNetSize n hn : ℝ) * Real.pi * r).toNNReal
      (sphereCircleClusterParam n hn c r) (Set.Icc 0 1) := by
  have hN : 1 ≤ orthogonalSphereNetSize n hn := one_le_orthogonalSphereNetSize n hn
  have he₀ : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, by omega⟩
  let Kpiece : ℝ≥0 := (Real.pi * r).toNNReal
  have hpiece : ∀ k ≤ orthogonalSphereNetSize n hn - 1,
      LipschitzOnWith Kpiece (circleLoopPiece n hn c r k) (Set.Icc 0 1) := by
    intro k hk
    have hklt : k < orthogonalSphereNetSize n hn := by omega
    let j : Fin (orthogonalSphereNetSize n hn) := ⟨k, hklt⟩
    have hj_orth :
        ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), orthogonalSphereNet n hn j⟫ = 0 := by
      rw [real_inner_comm]
      exact inner_orthogonalSphereNet_single_zero n hn j
    have hbase := lipschitzWith_planarCircleParam c he₀ (norm_orthogonalSphereNet n hn j) hj_orth
      (div_nonneg hr zero_le_two)
    refine LipschitzOnWith.of_dist_le_mul fun s₁ _ s₂ _ ↦ ?_
    have heq1 : circleLoopPiece n hn c r k s₁ =
        planarCircleParam c (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
          (orthogonalSphereNet n hn j) (r / 2) (2 * Real.pi * s₁) := by
      simp [circleLoopPiece, hklt, j]
    have heq2 : circleLoopPiece n hn c r k s₂ =
        planarCircleParam c (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
          (orthogonalSphereNet n hn j) (r / 2) (2 * Real.pi * s₂) := by
      simp [circleLoopPiece, hklt, j]
    rw [heq1, heq2]
    have hd := hbase.dist_le_mul (2 * Real.pi * s₁) (2 * Real.pi * s₂)
    rw [Real.coe_toNNReal (r / 2) (div_nonneg hr zero_le_two)] at hd
    have hsc : dist (2 * Real.pi * s₁) (2 * Real.pi * s₂) = 2 * Real.pi * dist s₁ s₂ := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc
      dist (planarCircleParam c (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
          (orthogonalSphereNet n hn j) (r / 2) (2 * Real.pi * s₁))
        (planarCircleParam c (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
          (orthogonalSphereNet n hn j) (r / 2) (2 * Real.pi * s₂))
        ≤ (r / 2) * (2 * Real.pi * dist s₁ s₂) := by simpa [hsc] using hd
      _ = (Kpiece : ℝ) * dist s₁ s₂ := by
        rw [Real.coe_toNNReal (Real.pi * r) (by positivity)]
        ring
  have hjoin : ∀ k < orthogonalSphereNetSize n hn - 1,
      circleLoopPiece n hn c r k 1 = circleLoopPiece n hn c r (k + 1) 0 := by
    intro k _
    simp [circleLoopPiece]
  have hconcat := lipschitzOnWith_concatUnitChain hpiece hjoin
  have hKeq : (((orthogonalSphereNetSize n hn - 1 : ℕ) : ℝ≥0) + 1) * Kpiece =
      ((orthogonalSphereNetSize n hn : ℝ) * Real.pi * r).toNNReal := by
    apply NNReal.eq
    have hnat : ((orthogonalSphereNetSize n hn - 1 : ℕ) : ℝ) + 1 =
        (orthogonalSphereNetSize n hn : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hN
    rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, hnat,
      Real.coe_toNNReal (Real.pi * r) (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    ring
  rw [hKeq] at hconcat
  exact hconcat

/-- The image of `[0, 1]` under `sphereCircleClusterParam n hn c r` is the union of all `N(n)`
planar circles in `planarCircleFamily n hn c r`. -/
theorem image_sphereCircleClusterParam_Icc (n : ℕ) (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    sphereCircleClusterParam n hn c r '' Set.Icc (0 : ℝ) 1 =
      ⋃ j : Fin (orthogonalSphereNetSize n hn), planarCircleFamily n hn c r j := by
  have hN : 1 ≤ orthogonalSphereNetSize n hn := one_le_orthogonalSphereNetSize n hn
  have hjoin : ∀ k < orthogonalSphereNetSize n hn - 1,
      circleLoopPiece n hn c r k 1 = circleLoopPiece n hn c r (k + 1) 0 := by
    intro k _
    simp [circleLoopPiece]
  change concatUnitChain (circleLoopPiece n hn c r) (orthogonalSphereNetSize n hn - 1) ''
      Set.Icc (0 : ℝ) 1 = _
  rw [image_concatUnitChain_Icc hjoin]
  have hscale : (fun s : ℝ ↦ 2 * Real.pi * s) '' Set.Icc (0 : ℝ) 1 =
      Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    ext θ
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨hθ0, hθ1⟩
      exact ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ0 hpi.le, (div_le_one hpi).mpr hθ1⟩,
        mul_div_cancel₀ θ hpi.ne'⟩
  have hpiece_img : ∀ (k : ℕ) (hk : k < orthogonalSphereNetSize n hn),
      circleLoopPiece n hn c r k '' Set.Icc (0 : ℝ) 1 =
        planarCircleFamily n hn c r ⟨k, hk⟩ := by
    intro k hk
    have hcongr : circleLoopPiece n hn c r k =
        fun s ↦ planarCircleParam c (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
          (orthogonalSphereNet n hn ⟨k, hk⟩) (r / 2) (2 * Real.pi * s) := by
      ext s
      simp [circleLoopPiece, hk]
    rw [hcongr, planarCircleFamily_def, planarCircle_eq_image_planarCircleParam,
      ← hscale, ← image_comp]
    rfl
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hk, hx⟩
    have hklt : k < orthogonalSphereNetSize n hn := by omega
    exact ⟨⟨k, hklt⟩, hpiece_img k hklt ▸ hx⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.1, by omega, (hpiece_img j.1 j.2).symm ▸ hj⟩

/-- For `0 ≤ r`, the union `⋃ j, planarCircleFamily n hn c r j` is a rectifiable curve. -/
theorem isRectifiableCurve_iUnion_planarCircleFamily (n : ℕ) (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    IsRectifiableCurve (⋃ j, planarCircleFamily n hn c r j) := by
  rw [← image_sphereCircleClusterParam_Icc]
  exact isRectifiableCurve_image_Icc_of_lipschitzOnWith zero_le_one
    (lipschitzOnWith_sphereCircleClusterParam n hn c hr)

/-- For `0 ≤ r`, `(μH[1] (⋃ j, planarCircleFamily n hn c r j)).toReal ≤ N(n) * π * r`. -/
theorem toReal_hausdorffMeasure_iUnion_planarCircleFamily_le (n : ℕ) (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    (μH[1] (⋃ j, planarCircleFamily n hn c r j)).toReal ≤
      (orthogonalSphereNetSize n hn : ℝ) * Real.pi * r := by
  have hlip := lipschitzOnWith_sphereCircleClusterParam n hn c hr
  have hlCurve : IsLipschitzCurve (sphereCircleClusterParam n hn c r) :=
    isLipschitzCurve_iff.mpr ⟨_, hlip⟩
  rw [← image_sphereCircleClusterParam_Icc]
  refine hlCurve.toReal_hausdorffMeasure_image_le_curveLength.trans ?_
  exact (curveLength_le_of_lipschitzOnWith hlip).trans_eq (Real.coe_toNNReal _ (by positivity))

/-- In `ℝⁿ` (`2 ≤ n`), for any `c` and `0 < r`, the closed ball of radius `11 / 10 * r` centered
at `c` is covered by the union of the closed `r`-neighborhoods of the `N(n)` circles of radius
`r / 2` in `planarCircleFamily n hn c r`. -/
theorem closedBall_subset_iUnion_cthickening_planarCircleFamily {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall c (11 / 10 * r) ⊆
      ⋃ j : Fin (orthogonalSphereNetSize n hn),
        Metric.cthickening r (planarCircleFamily n hn c r j) := by
  intro x hx
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, by omega⟩
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let a : ℝ := ⟪x - c, e₀⟫
  let w : EuclideanSpace ℝ (Fin n) := (x - c) - a • e₀
  have hxc : x - c = a • e₀ + w := by simp [w]
  have hw_orth : ⟪w, e₀⟫ = 0 := by
    dsimp [w, a]
    rw [inner_sub_left, real_inner_smul_left, he₀_inner, mul_one, sub_self]
  let ρ : ℝ := ‖x - c‖
  have hρ_nonneg : 0 ≤ ρ := norm_nonneg _
  have hρ_le : ρ ≤ 11 / 10 * r := by simpa [ρ, mem_closedBall, dist_eq_norm] using hx
  have hρ_sq : ρ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
    have hae_orth : ⟪a • e₀, w⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_comm, hw_orth, mul_zero]
    calc
      ρ ^ 2 = ‖a • e₀ + w‖ ^ 2 := by rw [← hxc]
      _ = ⟪a • e₀ + w, a • e₀ + w⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪a • e₀, a • e₀⟫ + 2 * ⟪a • e₀, w⟫ + ⟪w, w⟫ := by
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm w (a • e₀)]
        ring
      _ = a ^ 2 + ‖w‖ ^ 2 := by
        rw [hae_orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
        ring
  rcases eq_or_ne w 0 with hw0 | hw_ne
  · let j₀ : Fin (orthogonalSphereNetSize n hn) := ⟨0, one_le_orthogonalSphereNetSize n hn⟩
    rw [mem_iUnion]
    refine ⟨j₀, ?_⟩
    have ha_abs : |a| ≤ 11 / 10 * r := by
      have hsq : a ^ 2 = ρ ^ 2 := by simpa [hw0] using hρ_sq.symm
      have habs : |a| = ρ := by
        rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hρ_nonneg]
      linarith
    rcases le_or_gt 0 a with ha0 | ha_neg
    · have hp_mem : c + (r / 2) • e₀ ∈ planarCircleFamily n hn c r j₀ :=
        northPole_mem_planarCircleFamily n hn c r j₀
      have hdist : dist x (c + (r / 2) • e₀) ≤ r := by
        have hsub : x - (c + (r / 2) • e₀) = (a - r / 2) • e₀ := by
          have hxc0 : x - c = a • e₀ := by simpa [hw0] using hxc
          calc
            x - (c + (r / 2) • e₀) = (x - c) - (r / 2) • e₀ := by abel
            _ = a • e₀ - (r / 2) • e₀ := by rw [hxc0]
            _ = (a - r / 2) • e₀ := (sub_smul a (r / 2) e₀).symm
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        rw [abs_of_nonneg ha0] at ha_abs
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact mem_cthickening_of_dist_le x _ r _ hp_mem hdist
    · have hp_mem : c - (r / 2) • e₀ ∈ planarCircleFamily n hn c r j₀ :=
        sub_smul_mem_planarCircle _ _ _ _
      have hdist : dist x (c - (r / 2) • e₀) ≤ r := by
        have hsub : x - (c - (r / 2) • e₀) = (a + r / 2) • e₀ := by
          have hxc0 : x - c = a • e₀ := by simpa [hw0] using hxc
          calc
            x - (c - (r / 2) • e₀) = (x - c) + (r / 2) • e₀ := by abel
            _ = a • e₀ + (r / 2) • e₀ := by rw [hxc0]
            _ = (a + r / 2) • e₀ := (add_smul a (r / 2) e₀).symm
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        rw [abs_of_neg ha_neg] at ha_abs
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact mem_cthickening_of_dist_le x _ r _ hp_mem hdist
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hρ_pos : 0 < ρ := by
      by_contra! hρ0
      have hρ_eq : ρ = 0 := le_antisymm hρ0 hρ_nonneg
      nlinarith [sq_nonneg a]
    let uw : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    have huw_orth : ⟪uw, e₀⟫ = 0 := by
      simp [uw, real_inner_smul_left, hw_orth]
    have huw_norm : ‖uw‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    obtain ⟨j, hj⟩ := exists_orthogonalSphereNet_norm_sub_le hn huw_orth huw_norm
    rw [mem_iUnion]
    refine ⟨j, ?_⟩
    let x₀ : ℝ := a / ρ
    let y₀ : ℝ := ‖w‖ / ρ
    have hy₀_nonneg : 0 ≤ y₀ := div_nonneg hw_pos.le hρ_pos.le
    have hxy_sq : x₀ ^ 2 + y₀ ^ 2 = 1 := by
      dsimp [x₀, y₀]
      rw [div_pow, div_pow, ← add_div, ← hρ_sq, div_self (pow_ne_zero 2 hρ_pos.ne')]
    have hx₀_bounds : -1 ≤ x₀ ∧ x₀ ≤ 1 := by
      have hxsq : x₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg y₀]
      exact abs_le.mp (by simpa [sq_abs] using Real.sqrt_le_sqrt hxsq)
    have hy₀_le : y₀ ≤ 1 := by
      have hysq : y₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg x₀]
      have habs : |y₀| ≤ 1 := by simpa [sq_abs] using Real.sqrt_le_sqrt hysq
      exact (le_abs_self y₀).trans habs
    let θ : ℝ := Real.arccos x₀
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨Real.arccos_nonneg x₀, (Real.arccos_le_pi x₀).trans (by linarith [Real.pi_pos])⟩
    have hcos : Real.cos θ = x₀ := Real.cos_arccos hx₀_bounds.1 hx₀_bounds.2
    have hsin : Real.sin θ = y₀ := by
      rw [Real.sin_arccos, show 1 - x₀ ^ 2 = y₀ ^ 2 by linarith, Real.sqrt_sq hy₀_nonneg]
    let p : EuclideanSpace ℝ (Fin n) :=
      planarCircleParam c e₀ (orthogonalSphereNet n hn j) (r / 2) θ
    have hp_mem : p ∈ planarCircleFamily n hn c r j := ⟨θ, hθ_mem, rfl⟩
    let q : EuclideanSpace ℝ (Fin n) := c + (r / 2 * x₀) • e₀ + (r / 2 * y₀) • uw
    have hx_eq : x = c + (ρ * x₀) • e₀ + (ρ * y₀) • uw := by
      have ha_eq : ρ * x₀ = a := mul_div_cancel₀ a hρ_pos.ne'
      have hw_eq : (ρ * y₀) • uw = w := by
        have hry : ρ * y₀ = ‖w‖ := mul_div_cancel₀ ‖w‖ hρ_pos.ne'
        rw [hry, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      rw [ha_eq, hw_eq]
      calc
        x = c + (x - c) := by abel
        _ = c + a • e₀ + w := by rw [hxc, add_assoc]
    have hxq : ‖x - q‖ ≤ 3 / 5 * r := by
      have hdiff : x - q = (ρ - r / 2) • (x₀ • e₀ + y₀ • uw) := by
        rw [hx_eq]
        dsimp [q]
        simp only [sub_mul, sub_smul, smul_add, smul_smul]
        abel
      have hu_unit : ‖x₀ • e₀ + y₀ • uw‖ = 1 := by
        have horth' : ⟪e₀, uw⟫ = 0 := by rw [real_inner_comm, huw_orth]
        have hnsq := norm_add_smul_orthogonal he₀_norm huw_norm horth' x₀ y₀
        rw [hxy_sq] at hnsq
        nlinarith [norm_nonneg (x₀ • e₀ + y₀ • uw)]
      rw [hdiff, norm_smul, Real.norm_eq_abs, hu_unit, mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hqp : ‖q - p‖ ≤ 1 / 10 * r := by
      have hp_eq : p = c + (r / 2 * x₀) • e₀ + (r / 2 * y₀) • orthogonalSphereNet n hn j := by
        simp [p, hcos, hsin]
      have hdiff : q - p = (r / 2 * y₀) • (uw - orthogonalSphereNet n hn j) := by
        rw [hp_eq]
        dsimp [q]
        rw [smul_sub]
        abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) hy₀_nonneg)]
      have h1 : r / 2 * y₀ ≤ r / 2 := by nlinarith
      nlinarith [norm_nonneg (uw - orthogonalSphereNet n hn j)]
    have hdist : dist x p ≤ r := by
      calc
        dist x p = ‖x - p‖ := dist_eq_norm x p
        _ = ‖(x - q) + (q - p)‖ := by congr 1; abel
        _ ≤ ‖x - q‖ + ‖q - p‖ := norm_add_le _ _
        _ ≤ 3 / 5 * r + 1 / 10 * r := add_le_add hxq hqp
        _ ≤ r := by linarith
    exact mem_cthickening_of_dist_le x p r _ hp_mem hdist

/-- In `ℝⁿ` (`2 ≤ n`), there exists `N ≥ 1` (depending only on `n`) such that for every center
`c ∈ ℝⁿ` and radius `0 < r`, `N` planar circles of radius `r / 2` centered at `c` pass through the
common north pole `c + (r / 2) • e₀`, form a connected rectifiable curve of `μH[1]`-measure at
most `N * π * r`, and cover `Metric.closedBall c (11 / 10 * r)` within closed radius `r`. -/
theorem exists_planarCircle_cover_closedBall {n : ℕ} (hn : 2 ≤ n) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∃ C : Fin N → Set (EuclideanSpace ℝ (Fin n)),
        (∀ j, ∃ u v : EuclideanSpace ℝ (Fin n),
          ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ C j = planarCircle c u v (r / 2)) ∧
        (∀ j, c + (r / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ∈ C j) ∧
        IsRectifiableCurve (⋃ j, C j) ∧
        (μH[1] (⋃ j, C j)).toReal ≤ (N : ℝ) * Real.pi * r ∧
        Metric.closedBall c (11 / 10 * r) ⊆ ⋃ j, Metric.cthickening r (C j) :=
  ⟨orthogonalSphereNetSize n hn, one_le_orthogonalSphereNetSize n hn,
    fun c {r} hr ↦ ⟨planarCircleFamily n hn c r,
      fun j ↦ ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), orthogonalSphereNet n hn j,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, by omega⟩,
        norm_orthogonalSphereNet n hn j,
        by rw [real_inner_comm]; exact inner_orthogonalSphereNet_single_zero n hn j,
        planarCircleFamily_def n hn c r j⟩,
      northPole_mem_planarCircleFamily n hn c r,
      isRectifiableCurve_iUnion_planarCircleFamily n hn c hr.le,
      toReal_hausdorffMeasure_iUnion_planarCircleFamily_le n hn c hr.le,
      closedBall_subset_iUnion_cthickening_planarCircleFamily hn c hr⟩⟩

end Papers.arxiv_2309_08055
