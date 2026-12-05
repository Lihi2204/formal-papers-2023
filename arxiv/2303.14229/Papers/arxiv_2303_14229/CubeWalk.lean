module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Lyuben Lichev, Dieter
   Mitsche, Alexandra Wesolek, "Sharp threshold for embedding balanced spanning trees in random
   geometric graphs", arXiv:2303.14229, https://arxiv.org/abs/2303.14229, DOI:
   https://doi.org/10.1002/jgt.23106. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14229.Basic
public import Papers.arxiv_2303_14229.Tessellation

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cube Walks and Step-Count Bound for the Second Embedding Subroutine

Formalizes the homothety `φ_ℓ : σ_k(q) → σ_ℓ(q)`, the greedy cube-walk construction `(P1)`–`(P3)`
connecting each subcube `p ∈ σ_k(q)` to `σ_k(φ_ℓ(p))`, and the total step-count bound
`Claim lem:nb of steps` (`m ≤ (1 - ε / 4) h`) of *Sharp threshold for embedding balanced spanning
trees in random geometric graphs* (`arXiv:2303.14229`), proved under standard Lean axioms.

## Main declarations

- `phiImage`, `phiImage_def`, `phiImage_coord`, `phiImage_mem_sigmaFinset`,
  `phiImage_center_sub`: homothety `φ_ℓ` mapping `σ_k(q)` to `σ_ℓ(q)` with center `c(q)` and
  ratio `s^{k - ℓ}`.
- `dist_sigmaCube_center_phiImage_le`, `dist_center_phiImage_le`,
  `dist_sigmaCube_center_phiImage_le_bound`: diagonal bounds (`eq:diagonal`).
- `dist_le_radius_of_center_dist_le`: point-to-point distance bound `(1 + ε) r*`
  (`equa:treebound3`).
- `exists_next_cube_step`: greedy one-step transition (`eq:step1`, `eq:step2`, Figure `fig 2`).
- `blockWalkSteps`, `exists_cubeWalk`, `cubeWalk_box_dist_le`: uniform-length cube walk
  satisfying `(P1)`–`(P3)`.
- `totalBlockWalkSteps`, `totalBlockWalkSteps_le`, `eventually_two_mul_kParam_le`: total step
  bound `m ≤ (1 - ε / 4) h` (`Claim lem:nb of steps`).

## Source correspondence

- `main.tex`: lines 728–810 (`φ_ℓ`, `(P1)`–`(P3)`, `eq:step1`,
  `eq:step2`, `equa:treebound3`, Figure `fig 2`; note that using stopping threshold
  `(1 + 13 ε / 16) r*` instead of `(1 + 7 ε / 8) r*` in the internal greedy loop preserves
  `w ∈ [c(p_i), c(φ_ℓ(p))]` and guarantees `‖c(p_{t-1}) - c(p_t)‖ ≤ (1 + 7 ε / 8) r*` for all
  `d ≥ 1` and `s ≥ 2`) and lines 976–989 (`Claim lem:nb of steps`, `eq:diagonal`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14229

open Filter
open scoped Topology

/-! ### 1. Homothety `φ_ℓ : σ_k(q) → σ_ℓ(q)` and Diagonal Bounds -/

section Homothety

/-- Homothety `φ_ℓ` sending the subcube `σ_k(q, u)` of `q ∈ \mathcal{S}_{ℓ-1}` to the
corresponding subcube `σ_ℓ(q, u)` in `\mathcal{S}_ℓ`. -/
def phiImage {d s ℓ : ℕ} (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s)
    (hℓ : 0 < ℓ) : GridCube d s ℓ :=
  sigmaCube (by omega : ℓ - 1 < ℓ) q u

/-- Definitional unfolding of `phiImage`. -/
theorem phiImage_def {d s ℓ : ℕ} (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s)
    (hℓ : 0 < ℓ) :
    phiImage q u hℓ = sigmaCube (by omega : ℓ - 1 < ℓ) q u := by rfl

/-- Coordinate value of `phiImage q u hℓ`. -/
@[simp]
theorem phiImage_coord {d s ℓ : ℕ} (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s)
    (hℓ : 0 < ℓ) (r : Fin d) :
    ((phiImage q u hℓ).coord r : ℕ) = (q.coord r : ℕ) * s + (u r).1 := by
  have hdiff : ℓ - (ℓ - 1) = 1 := by omega
  rw [phiImage_def, sigmaCube_coord, hdiff, pow_one, Nat.sub_self, Nat.zero_div, add_zero]

/-- `phiImage q u hℓ` belongs to `σ_ℓ(q)`. -/
theorem phiImage_mem_sigmaFinset {d s ℓ : ℕ} (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s)
    (hℓ : 0 < ℓ) :
    phiImage q u hℓ ∈ sigmaFinset (by omega : ℓ - 1 < ℓ) q := by
  rw [phiImage_def, mem_sigmaFinset_iff]
  exact ⟨u, rfl⟩

/-- Injectivity of `u ↦ phiImage q u hℓ`. -/
theorem phiImage_injective_right {d s ℓ : ℕ} (q : GridCube d s (ℓ - 1))
    (hℓ : 0 < ℓ) :
    Function.Injective (fun u ↦ phiImage q u hℓ) := by
  intro u₁ u₂ h
  dsimp only at h
  rw [phiImage_def, phiImage_def] at h
  exact sigmaCube_injective_right (by omega : ℓ - 1 < ℓ) q h

/-- Image of `Fin d → Fin s` under `phiImage q · hℓ` equals `σ_ℓ(q)`. -/
theorem image_phiImage_eq_sigmaFinset {d s ℓ : ℕ} (q : GridCube d s (ℓ - 1))
    (hℓ : 0 < ℓ) :
    Finset.univ.image (fun u ↦ phiImage q u hℓ) =
      sigmaFinset (by omega : ℓ - 1 < ℓ) q := by
  ext p
  simp [phiImage_def, mem_sigmaFinset_iff]

/-- Homothety scaling identity: `c(φ_ℓ(p)) - c(q) = s^{k - ℓ} (c(p) - c(q))` coordinatewise. -/
theorem phiImage_center_sub {d s ℓ k : ℕ} (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s)
    (hℓ : 0 < ℓ) (hℓk : ℓ < k) (r : Fin d) :
    (phiImage q u hℓ).center r - q.center r =
      (s : ℝ) ^ (k - ℓ) * ((sigmaCube (by omega : ℓ - 1 < k) q u).center r - q.center r) := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) (u r).isLt
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hpow_k : (s : ℝ) ^ k = (s : ℝ) ^ ℓ * (s : ℝ) ^ (k - ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hℓk.le]
  rw [phiImage_def, sigmaCube_center_sub (by omega : ℓ - 1 < ℓ) q u r,
    sigmaCube_center_sub (by omega : ℓ - 1 < k) q u r, hpow_k]
  have h1 : (s : ℝ) ^ ℓ ≠ 0 := pow_ne_zero _ hs_pos.ne'
  have h2 : (s : ℝ) ^ (k - ℓ) ≠ 0 := pow_ne_zero _ hs_pos.ne'
  field_simp [h1, h2]

private theorem dist_le_of_coord_abs_le {d : ℕ} {x y x' y' : EuclideanSpace ℝ (Fin d)}
    (h : ∀ r : Fin d, |x r - y r| ≤ |x' r - y' r|) : dist x y ≤ dist x' y' := by
  have hsq : dist x y ^ 2 ≤ dist x' y' ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact sq_le_sq' (by linarith [abs_nonneg (x r - y r), h r]) (h r)
  exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg hsq

private theorem dist_le_sqrt_mul_of_coord_abs_le' {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (hc : 0 ≤ c) (hxy : ∀ r : Fin d, |x r - y r| ≤ c) :
    dist x y ≤ Real.sqrt (d : ℝ) * c := by
  have hsq : dist x y ^ 2 ≤ (Real.sqrt (d : ℝ) * c) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ r : Fin d, dist (x.ofLp r) (y.ofLp r) ^ 2 ≤ ∑ _r : Fin d, c ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ by
          rw [Real.dist_eq]
          exact sq_le_sq' (by linarith [abs_nonneg (x r - y r), hxy r]) (hxy r)
      _ = (d : ℝ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- First inequality of `(eq:diagonal)`: `‖c(p) - c(φ_ℓ(p))‖ ≤ ‖c(q) - c(φ_ℓ(p))‖`. -/
theorem dist_sigmaCube_center_phiImage_le {d s ℓ k : ℕ} (hs : 2 ≤ s)
    (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s) (hℓ : 0 < ℓ) (hℓk : ℓ < k) :
    dist (sigmaCube (by omega : ℓ - 1 < k) q u).center (phiImage q u hℓ).center ≤
      dist q.center (phiImage q u hℓ).center := by
  refine dist_le_of_coord_abs_le fun r ↦ ?_
  set p := sigmaCube (by omega : ℓ - 1 < k) q u
  set δ : ℝ := p.center r - q.center r
  set c : ℝ := (s : ℝ) ^ (k - ℓ)
  have hscale : (phiImage q u hℓ).center r - q.center r = c * δ :=
    phiImage_center_sub q u hℓ hℓk r
  have hdiff1 : p.center r - (phiImage q u hℓ).center r = (1 - c) * δ := by
    have hp : p.center r - q.center r = δ := rfl
    linarith
  have hdiff2 : q.center r - (phiImage q u hℓ).center r = -(c * δ) := by linarith
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hc1 : 1 ≤ c := one_le_pow₀ hs1
  have habs_c : |1 - c| ≤ |c| := by
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  rw [hdiff1, hdiff2, abs_neg, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right habs_c (abs_nonneg δ)

/-- Second inequality of `(eq:diagonal)`: `‖c(q) - c(φ_ℓ(p))‖ ≤ √d (s^{1-ℓ} - s^{-ℓ}) / 2`. -/
theorem dist_center_phiImage_le {d s ℓ : ℕ} (hs : 0 < s)
    (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s) (hℓ : 0 < ℓ) :
    dist q.center (phiImage q u hℓ).center ≤
      Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hbound_eq :
      ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2 =
        ((s : ℝ) - 1) / (2 * (s : ℝ) ^ ℓ) := by
    rw [show (1 : ℤ) - (ℓ : ℤ) = 1 + -(ℓ : ℤ) by ring, zpow_add₀ hs_pos.ne', zpow_one,
      zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero ℓ hs_pos.ne']
  have hnonneg : 0 ≤ ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2 := by
    rw [hbound_eq]
    exact div_nonneg (by linarith) (by positivity)
  have hcoord := dist_le_sqrt_mul_of_coord_abs_le' hnonneg
    (x := q.center) (y := (phiImage q u hℓ).center) fun r ↦ ?_
  · simpa [mul_div_assoc] using hcoord
  · rw [← abs_neg, neg_sub, phiImage_def, sigmaCube_center_sub (by omega : ℓ - 1 < ℓ) q u r,
      hbound_eq, abs_div, abs_of_nonneg (by positivity : 0 ≤ (s : ℝ) ^ ℓ)]
    have hu_nonneg : (0 : ℝ) ≤ (u r : ℝ) := Nat.cast_nonneg _
    have hu_le : (u r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (u r).isLt
    have hnum : |(u r : ℝ) + 1 / 2 - (s : ℝ) / 2| ≤ ((s : ℝ) - 1) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    calc
      |(u r : ℝ) + 1 / 2 - (s : ℝ) / 2| / (s : ℝ) ^ ℓ
          ≤ (((s : ℝ) - 1) / 2) / (s : ℝ) ^ ℓ :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((s : ℝ) - 1) / (2 * (s : ℝ) ^ ℓ) := by ring

/-- Combined diagonal bound: `‖c(p) - c(φ_ℓ(p))‖ ≤ √d (s^{1-ℓ} - s^{-ℓ}) / 2`. -/
theorem dist_sigmaCube_center_phiImage_le_bound {d s ℓ k : ℕ} (hs : 2 ≤ s)
    (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s) (hℓ : 0 < ℓ) (hℓk : ℓ < k) :
    dist (sigmaCube (by omega : ℓ - 1 < k) q u).center (phiImage q u hℓ).center ≤
      Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2 :=
  (dist_sigmaCube_center_phiImage_le hs q u hℓ hℓk).trans
    (dist_center_phiImage_le (by omega) q u hℓ)

end Homothety

/-! ### 2. Cube-Distance Helper (`equa:treebound3`) and Greedy Cube Step -/

section GreedyStep

/-- Any two points in cubes `p₁, p₂ ∈ \mathcal{S}_k` whose centers are within
`(1 + 7 ε / 8) r*` have distance at most `(1 + ε) r*` (`equa:treebound3`). -/
theorem dist_le_radius_of_center_dist_le {d h s : ℕ} {ε : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    {p₁ p₂ : GridCube d s (kParam h s ε)}
    (hdist : dist p₁.center p₂.center ≤ (1 + 7 * ε / 8) * rStar d h) :
    ∀ x ∈ p₁.box, ∀ y ∈ p₂.box, dist x y ≤ (1 + ε) * rStar d h := by
  intro x hx y hy
  have hk := sqrt_mul_pow_neg_kParam_lt hd hh hs hε0
  have hpow_eq :
      Real.sqrt (d : ℝ) / (2 * (s : ℝ) ^ kParam h s ε) =
        Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(kParam h s ε : ℤ)) / 2 := by
    rw [zpow_neg, zpow_natCast]; ring
  have hx_c : dist x p₁.center ≤ ε * rStar d h / 16 := by
    have h1 := p₁.dist_center_le_of_mem_box hx
    rw [hpow_eq] at h1
    linarith
  have hy_c : dist p₂.center y ≤ ε * rStar d h / 16 := by
    rw [dist_comm]
    have h2 := p₂.dist_center_le_of_mem_box hy
    rw [hpow_eq] at h2
    linarith
  have htri : dist x y ≤ dist x p₁.center + dist p₁.center p₂.center + dist p₂.center y :=
    dist_triangle4 x p₁.center p₂.center y
  linarith

/-- One-step greedy cube transition (`eq:step1`, `eq:step2`, Figure `fig 2`): if
`‖c(p) - c(target)‖ > (1 + 13 ε / 16) r*`, there exists `p' ∈ \mathcal{S}_k` moving at least
`(1 + 5 ε / 8) r*` closer to `target` with `‖c(p) - c(p')‖ ≤ (1 + 7 ε / 8) r*`. -/
theorem exists_next_cube_step {d h s ℓ : ℕ} {ε : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    {p : GridCube d s (kParam h s ε)} {target : GridCube d s ℓ}
    (hfar : (1 + 13 * ε / 16) * rStar d h < dist p.center target.center) :
    ∃ p' : GridCube d s (kParam h s ε),
      dist p'.center target.center ≤
        dist p.center target.center - (1 + 5 * ε / 8) * rStar d h ∧
      dist p.center p'.center ≤ (1 + 7 * ε / 8) * rStar d h := by
  let L : ℝ := dist p.center target.center
  let ρ : ℝ := (1 + 3 * ε / 4) * rStar d h
  let t : ℝ := ρ / L
  let w : EuclideanSpace ℝ (Fin d) := (1 - t) • p.center + t • target.center
  have hr_pos : 0 < rStar d h := rStar_pos hd hh
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_L : ρ < L := by
    have hlt : (1 + 3 * ε / 4) * rStar d h < (1 + 13 * ε / 16) * rStar d h := by nlinarith
    exact hlt.trans hfar
  have hL_pos : 0 < L := hρ_pos.trans hρ_lt_L
  have ht_pos : 0 < t := div_pos hρ_pos hL_pos
  have ht_lt_one : t < 1 := (div_lt_one hL_pos).mpr hρ_lt_L
  have hw_unit : w ∈ unitCubeEucl d := by
    rw [mem_unitCubeEucl_iff]
    have hp_unit := (mem_unitCubeEucl_iff p.center).mp
      (p.box_subset_unitCubeEucl (by omega) p.box_center_mem)
    have hq_unit := (mem_unitCubeEucl_iff target.center).mp
      (target.box_subset_unitCubeEucl (by omega) target.box_center_mem)
    intro r
    have hw_r : w r = (1 - t) * p.center r + t * target.center r := by
      simp [w]
    rw [hw_r]
    have hpr := Set.mem_Icc.mp (hp_unit r)
    have hqr := Set.mem_Icc.mp (hq_unit r)
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨p', hw_box⟩ :=
    exists_mem_box_of_mem_unitCube (ℓ := kParam h s ε) (by omega : 0 < s) hw_unit
  have hk := sqrt_mul_pow_neg_kParam_lt hd hh hs hε0
  have hw_p' : dist w p'.center ≤ ε * rStar d h / 16 := by
    have h1 := p'.dist_center_le_of_mem_box hw_box
    have hpow_eq :
        Real.sqrt (d : ℝ) / (2 * (s : ℝ) ^ kParam h s ε) =
          Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(kParam h s ε : ℤ)) / 2 := by
      rw [zpow_neg, zpow_natCast]; ring
    rw [hpow_eq] at h1
    linarith
  have hdist_pw : dist p.center w = ρ := by
    have hvec : w - p.center = t • (target.center - p.center) := by
      ext r; simp [w]; ring
    rw [dist_comm, dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      ← dist_eq_norm, dist_comm]
    change (ρ / L) * L = ρ
    exact div_mul_cancel₀ ρ hL_pos.ne'
  have hdist_wq : dist w target.center = L - ρ := by
    have hvec : target.center - w = (1 - t) • (target.center - p.center) := by
      ext r; simp [w]; ring
    rw [dist_comm, dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - t), ← dist_eq_norm, dist_comm]
    change (1 - ρ / L) * L = L - ρ
    rw [sub_mul, one_mul, div_mul_cancel₀ ρ hL_pos.ne']
  dsimp only [L, ρ] at hdist_pw hdist_wq
  refine ⟨p', ?_, ?_⟩
  · have htri := dist_triangle p'.center w target.center
    rw [dist_comm p'.center w] at htri
    nlinarith
  · have htri := dist_triangle p.center w p'.center
    nlinarith

end GreedyStep

/-! ### 3. Uniform-Length Cube Walks (`(P1)`–`(P3)`) -/

section CubeWalkConstruction

/-- Uniform walk length `t` used for every cube `p ∈ σ_k(q)` in block `ℓ`:
`⌊(√d (s^{1-ℓ} - s^{-ℓ}) / 2) / ((1 + 5 ε / 8) r*)⌋ + 2`. -/
noncomputable def blockWalkSteps (d h s : ℕ) (ε : ℝ) (ℓ : ℕ) : ℕ :=
  Nat.floor
    ((Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2) /
      ((1 + 5 * ε / 8) * rStar d h)) + 2

/-- Definitional unfolding of `blockWalkSteps`. -/
theorem blockWalkSteps_def (d h s : ℕ) (ε : ℝ) (ℓ : ℕ) :
    blockWalkSteps d h s ε ℓ =
      Nat.floor
        ((Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2) /
          ((1 + 5 * ε / 8) * rStar d h)) + 2 := by rfl

/-- `blockWalkSteps d h s ε ℓ` is always at least `2`. -/
@[simp]
theorem two_le_blockWalkSteps (d h s : ℕ) (ε : ℝ) (ℓ : ℕ) :
    2 ≤ blockWalkSteps d h s ε ℓ := by
  rw [blockWalkSteps_def]
  omega

/-- `blockWalkSteps d h s ε ℓ` is always positive. -/
@[simp]
theorem blockWalkSteps_pos (d h s : ℕ) (ε : ℝ) (ℓ : ℕ) :
    0 < blockWalkSteps d h s ε ℓ :=
  lt_of_lt_of_le (by omega) (two_le_blockWalkSteps d h s ε ℓ)

instance instNeZeroBlockWalkSteps (d h s : ℕ) (ε : ℝ) (ℓ : ℕ) :
    NeZero (blockWalkSteps d h s ε ℓ) :=
  ⟨(blockWalkSteps_pos d h s ε ℓ).ne'⟩

private noncomputable def greedyWalkStep {d h s ℓ : ℕ} {ε : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    (target : GridCube d s ℓ) (pEnd p : GridCube d s (kParam h s ε)) :
    GridCube d s (kParam h s ε) :=
  @dite _ ((1 + 13 * ε / 16) * rStar d h < dist p.center target.center)
    (Classical.propDecidable _)
    (fun hfar ↦ Classical.choose (exists_next_cube_step hd hh hs hε0 hfar))
    (fun _ ↦ pEnd)

private theorem greedyWalkStep_of_far {d h s ℓ : ℕ} {ε : ℝ}
    {hd : 0 < d} {hh : 0 < h} {hs : 2 ≤ s} {hε0 : 0 < ε}
    {target : GridCube d s ℓ} {pEnd p : GridCube d s (kParam h s ε)}
    (hfar : (1 + 13 * ε / 16) * rStar d h < dist p.center target.center) :
    greedyWalkStep hd hh hs hε0 target pEnd p =
      Classical.choose (exists_next_cube_step hd hh hs hε0 hfar) := by
  rw [greedyWalkStep, dite_eq_left_of_eq_true (eq_true hfar)]

private theorem greedyWalkStep_of_not_far {d h s ℓ : ℕ} {ε : ℝ}
    {hd : 0 < d} {hh : 0 < h} {hs : 2 ≤ s} {hε0 : 0 < ε}
    {target : GridCube d s ℓ} {pEnd p : GridCube d s (kParam h s ε)}
    (hnot : ¬ ((1 + 13 * ε / 16) * rStar d h < dist p.center target.center)) :
    greedyWalkStep hd hh hs hε0 target pEnd p = pEnd := by
  rw [greedyWalkStep, dite_eq_right_of_eq_false (eq_false hnot)]

private noncomputable def greedyWalkSeq {d h s ℓ : ℕ} {ε : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    (pStart : GridCube d s (kParam h s ε)) (target : GridCube d s ℓ)
    (pEnd : GridCube d s (kParam h s ε)) :
    ℕ → GridCube d s (kParam h s ε)
  | 0 => pStart
  | i + 1 =>
    greedyWalkStep hd hh hs hε0 target pEnd
      (greedyWalkSeq hd hh hs hε0 pStart target pEnd i)

/-- Existence of a walk `(p_1, ..., p_t)` of uniform length `t = blockWalkSteps d h s ε ℓ` in
`\mathcal{S}_k` satisfying `(P1)`–`(P3)` from `σ_k(q, u)` to `σ_k(φ_ℓ(σ_k(q, u)))`. -/
theorem exists_cubeWalk {d h s ℓ : ℕ} {ε : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    (hℓ : 0 < ℓ) (hℓk : ℓ < kParam h s ε)
    (q : GridCube d s (ℓ - 1)) (u : Fin d → Fin s) :
    ∃ walk : Fin (blockWalkSteps d h s ε ℓ) → GridCube d s (kParam h s ε),
      walk 0 = sigmaCube (by omega : ℓ - 1 < kParam h s ε) q u ∧
      walk ⟨blockWalkSteps d h s ε ℓ - 1,
          by have := two_le_blockWalkSteps d h s ε ℓ; omega⟩ ∈
        sigmaFinset (by omega : ℓ < kParam h s ε) (phiImage q u hℓ) ∧
      ∀ i : ℕ, (hi : i + 1 < blockWalkSteps d h s ε ℓ) →
        dist (walk ⟨i, by omega⟩).center (walk ⟨i + 1, hi⟩).center ≤
          (1 + 7 * ε / 8) * rStar d h := by
  classical
  let pStart : GridCube d s (kParam h s ε) := sigmaCube (by omega : ℓ - 1 < kParam h s ε) q u
  let target : GridCube d s ℓ := phiImage q u hℓ
  obtain ⟨uEnd, huEnd⟩ := exists_sigmaCube_center_dist_le (by omega : 0 < s) hℓk target
  let pEnd : GridCube d s (kParam h s ε) := sigmaCube (by omega : ℓ < kParam h s ε) target uEnd
  have hpEnd_mem : pEnd ∈ sigmaFinset (by omega : ℓ < kParam h s ε) target :=
    (mem_sigmaFinset_iff (by omega : ℓ < kParam h s ε) target pEnd).mpr ⟨uEnd, rfl⟩
  have hk_lt := sqrt_mul_pow_neg_kParam_lt hd hh hs hε0
  have hpEnd_dist : dist pEnd.center target.center ≤ ε * rStar d h / 16 := by
    have hle :
        Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(kParam h s ε : ℤ)) / 2 ≤ ε * rStar d h / 16 := by
      linarith
    exact huEnd.trans hle
  have hr_pos : 0 < rStar d h := rStar_pos hd hh
  have hεr_pos : 0 < ε * rStar d h := mul_pos hε0 hr_pos
  have hpEnd_not_far :
      ¬ ((1 + 13 * ε / 16) * rStar d h < dist pEnd.center target.center) := by
    linarith
  let seq : ℕ → GridCube d s (kParam h s ε) := greedyWalkSeq hd hh hs hε0 pStart target pEnd
  have hseq_zero : seq 0 = pStart := rfl
  have hseq_succ (i : ℕ) : seq (i + 1) = greedyWalkStep hd hh hs hε0 target pEnd (seq i) := rfl
  have hstep_dist (i : ℕ) :
      dist (seq i).center (seq (i + 1)).center ≤ (1 + 7 * ε / 8) * rStar d h := by
    rw [hseq_succ]
    by_cases hfar : (1 + 13 * ε / 16) * rStar d h < dist (seq i).center target.center
    · rw [greedyWalkStep_of_far hfar]
      exact (Classical.choose_spec (exists_next_cube_step hd hh hs hε0 hfar)).2
    · rw [greedyWalkStep_of_not_far hfar]
      have htri := dist_triangle (seq i).center target.center pEnd.center
      rw [dist_comm target.center pEnd.center] at htri
      linarith
  have hseq_fixed {i : ℕ}
      (hi : ¬ ((1 + 13 * ε / 16) * rStar d h < dist (seq i).center target.center)) :
      ∀ j : ℕ, i < j → seq j = pEnd := by
    intro j hij
    induction j with
    | zero => omega
    | succ m ih =>
      rw [hseq_succ]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
      · rw [ih hlt]
        exact greedyWalkStep_of_not_far hpEnd_not_far
      · exact greedyWalkStep_of_not_far hi
  let Δ : ℝ := (1 + 5 * ε / 8) * rStar d h
  have hseq_progress : ∀ i : ℕ,
      ¬ ((1 + 13 * ε / 16) * rStar d h < dist (seq i).center target.center) ∨
        dist (seq i).center target.center ≤
          dist pStart.center target.center - (i : ℝ) * Δ := by
    intro i
    induction i with
    | zero =>
      right
      rw [hseq_zero]
      simp
    | succ m ih =>
      by_cases hfar : (1 + 13 * ε / 16) * rStar d h < dist (seq m).center target.center
      · rcases ih with hnot | hle
        · exact absurd hfar hnot
        · right
          have hspec :=
            (Classical.choose_spec (exists_next_cube_step hd hh hs hε0 hfar)).1
          have hstep_eq : seq (m + 1) =
              Classical.choose (exists_next_cube_step hd hh hs hε0 hfar) := by
            rw [hseq_succ]
            exact greedyWalkStep_of_far hfar
          rw [hstep_eq]
          push_cast
          dsimp only [Δ] at hle ⊢
          have hmul :
              ((m : ℝ) + 1) * ((1 + 5 * ε / 8) * rStar d h) =
                (m : ℝ) * ((1 + 5 * ε / 8) * rStar d h) + (1 + 5 * ε / 8) * rStar d h := by
            ring
          linarith
      · left
        rw [hseq_fixed hfar (m + 1) (Nat.lt_succ_self m)]
        exact hpEnd_not_far
  let B : ℝ := Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2
  let N : ℕ := Nat.floor (B / Δ)
  have hsteps_eq : blockWalkSteps d h s ε ℓ = N + 2 := by
    rw [blockWalkSteps_def]
  have hΔ_pos : 0 < Δ := by positivity
  have hN_not_far :
      ¬ ((1 + 13 * ε / 16) * rStar d h < dist (seq N).center target.center) := by
    rcases hseq_progress N with hnot | hle
    · exact hnot
    · have hdiag : dist pStart.center target.center ≤ B :=
        dist_sigmaCube_center_phiImage_le_bound hs q u hℓ hℓk
      have hfloor : B / Δ < (N : ℝ) + 1 := Nat.lt_floor_add_one (B / Δ)
      have hB_lt : B < ((N : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ_pos).mp hfloor
      have hsub_lt : dist (seq N).center target.center < Δ := by linarith
      have hΔ_lt : Δ < (1 + 13 * ε / 16) * rStar d h := by
        dsimp only [Δ]
        nlinarith
      linarith
  have hseq_end : seq (N + 1) = pEnd := hseq_fixed hN_not_far (N + 1) (Nat.lt_succ_self N)
  refine ⟨fun i ↦ seq i.1, ?_, ?_, ?_⟩
  · change seq (0 : Fin (blockWalkSteps d h s ε ℓ)).1 = pStart
    rw [Fin.val_zero, hseq_zero]
  · change seq (blockWalkSteps d h s ε ℓ - 1) ∈
        sigmaFinset (by omega : ℓ < kParam h s ε) target
    rw [hsteps_eq, show N + 2 - 1 = N + 1 by omega, hseq_end]
    exact hpEnd_mem
  · intro i hi
    exact hstep_dist i

/-- Adjacent cubes in a walk satisfying `(P3)` have all point pairs within distance `(1 + ε) r*`. -/
theorem cubeWalk_box_dist_le {d h s ℓ : ℕ} {ε : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε)
    {walk : Fin (blockWalkSteps d h s ε ℓ) → GridCube d s (kParam h s ε)}
    (hP3 : ∀ i : ℕ, (hi : i + 1 < blockWalkSteps d h s ε ℓ) →
      dist (walk ⟨i, by omega⟩).center (walk ⟨i + 1, hi⟩).center ≤
        (1 + 7 * ε / 8) * rStar d h)
    {i : ℕ} (hi : i + 1 < blockWalkSteps d h s ε ℓ)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (walk ⟨i, by omega⟩).box) (hy : y ∈ (walk ⟨i + 1, hi⟩).box) :
    dist x y ≤ (1 + ε) * rStar d h :=
  dist_le_radius_of_center_dist_le hd hh hs hε0 (hP3 i hi) x hx y hy

end CubeWalkConstruction

/-! ### 4. Total Step-Count Bound (`Claim lem:nb of steps`) -/

section StepCountBound

/-- Total number of steps `∑_{ℓ=1}^{k-1} blockWalkSteps d h s ε ℓ` across the `k - 1` blocks
of the second embedding subroutine. -/
noncomputable def totalBlockWalkSteps (d h s : ℕ) (ε : ℝ) : ℕ :=
  ∑ ℓ ∈ Finset.Ico 1 (kParam h s ε), blockWalkSteps d h s ε ℓ

/-- Definitional unfolding of `totalBlockWalkSteps`. -/
theorem totalBlockWalkSteps_def (d h s : ℕ) (ε : ℝ) :
    totalBlockWalkSteps d h s ε =
      ∑ ℓ ∈ Finset.Ico 1 (kParam h s ε), blockWalkSteps d h s ε ℓ := by rfl

/-- Step-count bound (`Claim lem:nb of steps`): if `2 k_s ≤ ε h / 12`, then the total number of
steps across all `k_s - 1` blocks is at most `(1 - ε / 4) h`. -/
theorem totalBlockWalkSteps_le {d h s : ℕ} {ε : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hs : 2 ≤ s) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : 2 * (kParam h s ε : ℝ) ≤ ε * (h : ℝ) / 12) :
    (totalBlockWalkSteps d h s ε : ℝ) ≤ (1 - ε / 4) * (h : ℝ) := by
  let k : ℕ := kParam h s ε
  let Δ : ℝ := (1 + 5 * ε / 8) * rStar d h
  have hr_pos : 0 < rStar d h := rStar_pos hd hh
  have hΔ_pos : 0 < Δ := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hs
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.le_trans (by omega) hs
  have hterm_le : ∀ ℓ ∈ Finset.Ico 1 k,
      (blockWalkSteps d h s ε ℓ : ℝ) ≤
        (Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2) / Δ + 2 := by
    intro ℓ _
    have hnum_nonneg :
        0 ≤ (Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2) / Δ := by
      have hdiff_nonneg : 0 ≤ (s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ)) := by
        have hpow_le : (s : ℝ) ^ (-(ℓ : ℤ)) ≤ (s : ℝ) ^ (1 - (ℓ : ℤ)) :=
          zpow_le_zpow_right₀ hs1 (by omega)
        linarith
      exact div_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hdiff_nonneg) (by norm_num))
        hΔ_pos.le
    rw [blockWalkSteps_def, Nat.cast_add, Nat.cast_ofNat]
    exact add_le_add (Nat.floor_le hnum_nonneg) le_rfl
  have hsum_le :
      (totalBlockWalkSteps d h s ε : ℝ) ≤
        (∑ ℓ ∈ Finset.Ico 1 k,
          (Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2) / Δ) +
        ∑ _ℓ ∈ Finset.Ico 1 k, (2 : ℝ) := by
    rw [totalBlockWalkSteps_def, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm_le
  have hconst_sum : ∑ _ℓ ∈ Finset.Ico 1 k, (2 : ℝ) ≤ ε * (h : ℝ) / 12 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.sub_le k 1
    nlinarith
  have hcoef : (Real.sqrt (d : ℝ) / 2) / Δ = (h : ℝ) / (1 + 5 * ε / 8) := by
    dsimp only [Δ]
    rw [rStar_def]
    have hsq_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
    have hh_ne : (h : ℝ) ≠ 0 := (by exact_mod_cast hh : (0 : ℝ) < (h : ℝ)).ne'
    have h15_ne : (1 + 5 * ε / 8 : ℝ) ≠ 0 := by linarith
    field_simp [hsq_ne, hh_ne, h15_ne]
  have htelescope :
      ∑ ℓ ∈ Finset.Ico 1 k, ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) ≤ 1 := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift :
        ∑ i ∈ Finset.range (k - 1),
          ((s : ℝ) ^ (1 - ((1 + i : ℕ) : ℤ)) - (s : ℝ) ^ (-((1 + i : ℕ) : ℤ))) =
        ∑ i ∈ Finset.range (k - 1),
          ((s : ℝ) ^ (-(i : ℤ)) - (s : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (1 : ℤ) - ((1 + i : ℕ) : ℤ) = -(i : ℤ) := by omega
      have h2 : -((1 + i : ℕ) : ℤ) = -((i + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2]
    rw [hshift, Finset.sum_range_sub' (fun i : ℕ ↦ (s : ℝ) ^ (-(i : ℤ))) (k - 1)]
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    have hnonneg : 0 ≤ (s : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := by positivity
    linarith
  have hmain_sum :
      ∑ ℓ ∈ Finset.Ico 1 k,
        (Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2) / Δ ≤
      (h : ℝ) / (1 + 5 * ε / 8) := by
    have hfactor :
        ∑ ℓ ∈ Finset.Ico 1 k,
          (Real.sqrt (d : ℝ) * ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) / 2) / Δ =
        ((Real.sqrt (d : ℝ) / 2) / Δ) *
          ∑ ℓ ∈ Finset.Ico 1 k, ((s : ℝ) ^ (1 - (ℓ : ℤ)) - (s : ℝ) ^ (-(ℓ : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring
    rw [hfactor, hcoef]
    have hnonneg : 0 ≤ (h : ℝ) / (1 + 5 * ε / 8) := by positivity
    simpa [mul_one] using mul_le_mul_of_nonneg_left htelescope hnonneg
  have hinv_bound : 1 / (1 + 5 * ε / 8) ≤ 1 - ε / 3 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + 5 * ε / 8)]
    nlinarith
  have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hfrac : (h : ℝ) / (1 + 5 * ε / 8) ≤ (1 - ε / 3) * (h : ℝ) := by
    rw [div_eq_mul_one_div]
    calc
      (h : ℝ) * (1 / (1 + 5 * ε / 8)) ≤ (h : ℝ) * (1 - ε / 3) :=
        mul_le_mul_of_nonneg_left hinv_bound hh_nonneg
      _ = (1 - ε / 3) * (h : ℝ) := mul_comm _ _
  linarith

/-- Eventually in `h`, `2 * k_s ≤ ε h / 12` holds uniformly for all `s ≥ 2`. -/
theorem eventually_two_mul_kParam_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ h : ℕ in atTop, ∀ s ≥ 2, 2 * (kParam h s ε : ℝ) ≤ ε * (h : ℝ) / 12 := by
  have htend := tendsto_kParam_two_div_atTop hε0 hε1
  have hlt : ∀ᶠ h : ℕ in atTop, (kParam h 2 ε : ℝ) / (h : ℝ) < ε / 24 :=
    htend.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 24))
  filter_upwards [eventually_ge_atTop 1, hlt] with h hh hfrac s hs
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hk_anti : (kParam h s ε : ℝ) ≤ (kParam h 2 ε : ℝ) := by
    exact_mod_cast kParam_anti hh le_rfl hs hε0 hε1
  have hk2_le : (kParam h 2 ε : ℝ) ≤ (ε / 24) * (h : ℝ) := (div_lt_iff₀ hh_pos).mp hfrac |>.le
  linarith

/-- Eventually in `h`, the total step count `totalBlockWalkSteps d h s ε` is at most
`(1 - ε / 4) h` uniformly for all `s ≥ 2`. -/
theorem eventually_totalBlockWalkSteps_le {d : ℕ} {ε : ℝ}
    (hd : 0 < d) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ h : ℕ in atTop, ∀ s ≥ 2,
      (totalBlockWalkSteps d h s ε : ℝ) ≤ (1 - ε / 4) * (h : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_two_mul_kParam_le hε0 hε1]
    with h hh hk s hs
  exact totalBlockWalkSteps_le hd hh hs hε0 hε1 (hk s hs)

end StepCountBound

end Papers.arxiv_2303_14229
