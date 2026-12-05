module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodo Manthey, Jesse van Rhijn,
   "Approximation Ineffectiveness of a Tour-Untangling Heuristic", arXiv:2302.11264 (v1),
   https://arxiv.org/abs/2302.11264. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11264.Defs

import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Worst-Case Approximation Ratio Bounds for X-Opt

This module formalizes Section 2 (`Worst Case`, lines 280–354) of Bodo Manthey and Jesse van
Rhijn, *"Approximation Ineffectiveness of a Tour-Untangling Heuristic"* (`arXiv:2302.11264v1`),
in Lean with standard axioms:

* **Worst-case $\Omega(n)$ lower bound for even $n$** (`theorem_worstcase`): for every even
  $n \ge 4$ and every $0 < \epsilon \le 1 / 2$, there is an injective configuration of $n$ points
  in $[0, 1]^2$ admitting a noncrossing zig-zag tour of length at least
  $\sqrt{2}\,n\,(1 - \epsilon / 2)$ and a short tour of length at most
  $2\sqrt{2}\,(1 + \epsilon / 2)$, yielding X-opt approximation ratio at least
  $\frac{n}{2}(1 - \epsilon)$.
* **Odd-$n$ worst-case lower bound** (`remark_worstcase_odd`): for every odd $n \ge 3$ and every
  $0 < \epsilon \le 1 / 2$, there is an injective configuration of $n$ points in $[0, 1]^2$ whose
  X-opt approximation ratio is at least $\frac{n - 1}{2}(1 - \epsilon)$.
* **Metric TSP $n / 2$ upper bound** (`cycleTourLengthGeneric`, `maxPairwiseDist`,
  `two_mul_maxPairwiseDist_le_cycleTourLengthGeneric`,
  `cycleTourLengthGeneric_le_card_mul_maxPairwiseDist`, `metric_tsp_tour_ratio_le_half_card`,
  `xOptApproxRatio_le_half_card`): in any finite pseudometric space of cardinality $n \ge 3$ with
  diameter $D$, every closed tour has length between $2 D$ and $n D$, so the approximation ratio
  of any tour (and in particular `xOptApproxRatio x`) is at most $n / 2$.

## Main declarations

* `Papers.arxiv_2302_11264.theorem_worstcase`.
* `Papers.arxiv_2302_11264.remark_worstcase_odd`.
* `Papers.arxiv_2302_11264.cycleTourLengthGeneric`,
  `Papers.arxiv_2302_11264.cycleTourLengthGeneric_def`,
  `Papers.arxiv_2302_11264.maxPairwiseDist`,
  `Papers.arxiv_2302_11264.maxPairwiseDist_def`,
  `Papers.arxiv_2302_11264.two_mul_maxPairwiseDist_le_cycleTourLengthGeneric`,
  `Papers.arxiv_2302_11264.cycleTourLengthGeneric_le_card_mul_maxPairwiseDist`,
  `Papers.arxiv_2302_11264.metric_tsp_tour_ratio_le_half_card`,
  `Papers.arxiv_2302_11264.xOptApproxRatio_le_half_card`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec:worstcase}`, lines 280–354,
  `arXiv:2302.11264v1`):
  - `\label{thm:worstcase}` (lines 286–339): `theorem_worstcase`.
  - Unnumbered remark on odd $n$ (lines 341–345): `remark_worstcase_odd`.
  - Metric TSP $n / 2$ upper bound (lines 347–353): `cycleTourLengthGeneric`,
    `maxPairwiseDist`, `two_mul_maxPairwiseDist_le_cycleTourLengthGeneric`,
    `cycleTourLengthGeneric_le_card_mul_maxPairwiseDist`,
    `metric_tsp_tour_ratio_le_half_card`, `xOptApproxRatio_le_half_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11264

/-! ### 1. Private planar geometry and segment-noncrossing helpers -/

section PlanarHelpers

private lemma fin2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma dist_ge_coordSum_sub_div_sqrt_two (p q : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (hd0 : 0 ≤ d) (hsum : d ≤ (p 0 + p 1) - (q 0 + q 1)) :
    Real.sqrt 2 * (d / 2) ≤ dist p q := by
  have hsq : (Real.sqrt 2 * (d / 2)) ^ 2 ≤ dist p q ^ 2 := by
    rw [fin2_dist_sq, mul_pow, Real.sq_sqrt zero_le_two]
    have hident : 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) =
        ((p 0 + p 1) - (q 0 + q 1)) ^ 2 + ((p 0 - q 0) - (p 1 - q 1)) ^ 2 := by ring
    have hdiff : d ^ 2 ≤ ((p 0 + p 1) - (q 0 + q 1)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((p 0 - q 0) - (p 1 - q 1))]
  nlinarith [dist_nonneg (x := p) (y := q), Real.sqrt_nonneg 2]

private lemma segmentsNoncrossing_of_coordSum_and_coord0_mono
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} {su sv : ℝ}
    (hsuv : su < sv)
    (hu₁ : u₁ 0 + u₁ 1 = su) (hu₂ : u₂ 0 + u₂ 1 = su)
    (hv₁ : v₁ 0 + v₁ 1 = sv) (hv₂ : v₂ 0 + v₂ 1 = sv)
    (h0u : u₁ 0 ≤ u₂ 0) (h0v : v₁ 0 ≤ v₂ 0)
    (hstrict : u₁ 0 < u₂ 0 ∨ v₁ 0 < v₂ 0) :
    EuclideanGeometry.SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  rw [EuclideanGeometry.segmentsNoncrossing_def]
  rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
  have ha₁' : a₁ = 1 - b₁ := by linarith
  have ha₂' : a₂ = 1 - b₂ := by linarith
  have hsum1 : ((1 - b₁) • u₁ + b₁ • v₁) 0 + ((1 - b₁) • u₁ + b₁ • v₁) 1 =
      su + b₁ * (sv - su) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 - b₁) * hu₁ + b₁ * hv₁
  have hsum2 : ((1 - b₂) • u₂ + b₂ • v₂) 0 + ((1 - b₂) • u₂ + b₂ • v₂) 1 =
      su + b₂ * (sv - su) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 - b₂) * hu₂ + b₂ * hv₂
  have hpeq : (1 - b₁) • u₁ + b₁ • v₁ = (1 - b₂) • u₂ + b₂ • v₂ := by
    simpa [ha₁', ha₂'] using hp₂.symm
  have hb_eq : b₁ = b₂ := by
    have hsum_eq : su + b₁ * (sv - su) = su + b₂ * (sv - su) := by rw [← hsum1, ← hsum2, hpeq]
    have hmul : (b₁ - b₂) * (sv - su) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hsuv).ne')
  have h0eq : ((1 - b₁) • u₁ + b₁ • v₁) 0 = ((1 - b₁) • u₂ + b₁ • v₂) 0 := by
    rw [← hb_eq] at hpeq
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hpeq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0eq
  have hbal : (1 - b₁) * (u₂ 0 - u₁ 0) + b₁ * (v₂ 0 - v₁ 0) = 0 := by linarith
  have ht1 : 0 ≤ (1 - b₁) * (u₂ 0 - u₁ 0) := mul_nonneg (by linarith) (sub_nonneg.mpr h0u)
  have ht2 : 0 ≤ b₁ * (v₂ 0 - v₁ 0) := mul_nonneg hb₁ (sub_nonneg.mpr h0v)
  rcases hstrict with hlt_u | hlt_v
  · have h1b : (1 - b₁) * (u₂ 0 - u₁ 0) = 0 := by linarith
    have hb1 : b₁ = 1 := by
      have := (mul_eq_zero.mp h1b).resolve_right (sub_pos.mpr hlt_u).ne'; linarith
    have ha1_zero : a₁ = 0 := by linarith
    have ha2_zero : a₂ = 0 := by linarith
    have hb2_one : b₂ = 1 := by linarith
    have hv_eq : v₁ = v₂ := by simpa [ha1_zero, hb1, ha2_zero, hb2_one] using hp₂.symm
    simp [ha1_zero, hb1, hv_eq]
  · have hb_zero : b₁ * (v₂ 0 - v₁ 0) = 0 := by linarith
    have hb1 : b₁ = 0 := (mul_eq_zero.mp hb_zero).resolve_right (sub_pos.mpr hlt_v).ne'
    have ha1_one : a₁ = 1 := by linarith
    have ha2_one : a₂ = 1 := by linarith
    have hb2_zero : b₂ = 0 := by linarith
    have hu_eq : u₁ = u₂ := by simpa [ha1_one, hb1, ha2_one, hb2_zero] using hp₂.symm
    simp [ha1_one, hb1, hu_eq]

private noncomputable def coordLin (c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := c₀ * p 0 + c₁ * p 1
  map_add' p q := by simp only [PiLp.add_apply]; ring
  map_smul' r p := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma segmentsNoncrossing_of_coordLin_zero_neg
    {a b d : EuclideanSpace ℝ (Fin 2)} {c₀ c₁ : ℝ}
    (ha : coordLin c₀ c₁ a = 0) (hb : coordLin c₀ c₁ b = 0) (hd : coordLin c₀ c₁ d < 0) :
    EuclideanGeometry.SegmentsNoncrossing a b b d := by
  rw [EuclideanGeometry.segmentsNoncrossing_def]
  rintro p ⟨⟨u₁, v₁, _, _, huv₁, rfl⟩, ⟨u₂, v₂, _, _, huv₂, hp₂⟩⟩
  let f := coordLin c₀ c₁
  have hf1 : f (u₁ • a + v₁ • b) = 0 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change u₁ * coordLin c₀ c₁ a + v₁ * coordLin c₀ c₁ b = 0
    rw [ha, hb]; ring
  have hf2 : f (u₂ • b + v₂ • d) = v₂ * coordLin c₀ c₁ d := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change u₂ * coordLin c₀ c₁ b + v₂ * coordLin c₀ c₁ d = _
    rw [hb]; ring
  have hfeq : f (u₁ • a + v₁ • b) = f (u₂ • b + v₂ • d) := congrArg f hp₂.symm
  rw [hf1, hf2] at hfeq
  have hv₂_zero : v₂ = 0 := (mul_eq_zero.mp hfeq.symm).resolve_right hd.ne
  have hu₂_one : u₂ = 1 := by linarith
  have hp_eq : u₁ • a + v₁ • b = b := by
    rw [← hp₂, hu₂_one, hv₂_zero, one_smul, zero_smul, add_zero]
  simp [hp_eq]

private lemma segmentsNoncrossing_of_coordSum_split
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hu₁ : u₁ 0 + u₁ 1 = s) (hv₁ : s < v₁ 0 + v₁ 1)
    (hu₂ : u₂ 0 + u₂ 1 = s) (hv₂ : v₂ 0 + v₂ 1 < s)
    (hne : u₁ ≠ u₂) :
    EuclideanGeometry.SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  rw [EuclideanGeometry.segmentsNoncrossing_def]
  rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
  have hsum1 : (a₁ • u₁ + b₁ • v₁) 0 + (a₁ • u₁ + b₁ • v₁) 1 =
      s + b₁ * ((v₁ 0 + v₁ 1) - s) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a₁ * hu₁ + s * hab₁
  have hsum2 : (a₂ • u₂ + b₂ • v₂) 0 + (a₂ • u₂ + b₂ • v₂) 1 =
      s - b₂ * (s - (v₂ 0 + v₂ 1)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a₂ * hu₂ + s * hab₂
  have hsum_eq : s + b₁ * ((v₁ 0 + v₁ 1) - s) = s - b₂ * (s - (v₂ 0 + v₂ 1)) := by
    rw [← hsum1, ← hsum2, hp₂]
  have hb1_nn : 0 ≤ b₁ * ((v₁ 0 + v₁ 1) - s) := mul_nonneg hb₁ (sub_nonneg.mpr hv₁.le)
  have hb2_nn : 0 ≤ b₂ * (s - (v₂ 0 + v₂ 1)) := mul_nonneg hb₂ (sub_nonneg.mpr hv₂.le)
  have hb1_zero : b₁ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (sub_pos.mpr hv₁).ne'
  have hb2_zero : b₂ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (sub_pos.mpr hv₂).ne'
  have ha1_one : a₁ = 1 := by linarith
  have ha2_one : a₂ = 1 := by linarith
  exfalso
  exact hne (by simpa [ha1_one, hb1_zero, ha2_one, hb2_zero] using hp₂.symm)

private lemma segmentsNoncrossing_of_coordSum_middle
    {u m v : EuclideanSpace ℝ (Fin 2)}
    (hum : u 0 + u 1 < m 0 + m 1) (hmv : m 0 + m 1 < v 0 + v 1) :
    EuclideanGeometry.SegmentsNoncrossing v m m u := by
  rw [EuclideanGeometry.segmentsNoncrossing_def]
  rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
  have hsum1 : (a₁ • v + b₁ • m) 0 + (a₁ • v + b₁ • m) 1 =
      (m 0 + m 1) + a₁ * ((v 0 + v 1) - (m 0 + m 1)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (m 0 + m 1) * hab₁
  have hsum2 : (a₂ • m + b₂ • u) 0 + (a₂ • m + b₂ • u) 1 =
      (m 0 + m 1) - b₂ * ((m 0 + m 1) - (u 0 + u 1)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (m 0 + m 1) * hab₂
  have hsum_eq : (m 0 + m 1) + a₁ * ((v 0 + v 1) - (m 0 + m 1)) =
      (m 0 + m 1) - b₂ * ((m 0 + m 1) - (u 0 + u 1)) := by
    rw [← hsum1, ← hsum2, hp₂]
  have ha1_nn : 0 ≤ a₁ * ((v 0 + v 1) - (m 0 + m 1)) := mul_nonneg ha₁ (sub_nonneg.mpr hmv.le)
  have hb2_nn : 0 ≤ b₂ * ((m 0 + m 1) - (u 0 + u 1)) := mul_nonneg hb₂ (sub_nonneg.mpr hum.le)
  have ha1_zero : a₁ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (sub_pos.mpr hmv).ne'
  have hb1_one : b₁ = 1 := by linarith
  simp [ha1_zero, hb1_one]

private lemma fin_succ_mod_eq_succ {N r : ℕ} (hr : r + 1 < N) :
    (⟨(r + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨r + 1, hr⟩ := by
  ext; exact Nat.mod_eq_of_lt hr

private lemma fin_succ_mod_eq_zero {N r : ℕ} (hr : r + 1 = N) :
    (⟨(r + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ := by
  ext; simp [hr]

end PlanarHelpers

/-! ### 2. Worst-case planar point family -/

section WorstCaseConstruction

private noncomputable def wcS : EuclideanSpace ℝ (Fin 2) := 0

private noncomputable def wcY (k : ℕ) (ε : ℝ) (i : Fin k) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - ε / 2 + ((i.1 : ℝ) / ((k : ℝ) - 1)) * (ε / 2),
    1 - ((i.1 : ℝ) / ((k : ℝ) - 1)) * (ε / 2)]

private noncomputable def wcQLeft (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (ε / (4 - ε)) • wcY k ε ⟨0, by omega⟩

private noncomputable def wcQRight (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (ε / (4 - ε)) • wcY k ε ⟨k - 1, by omega⟩

private noncomputable def wcX (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (ε : ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - (((j.1 : ℝ) + 1) / ((m : ℝ) + 1))) • wcQLeft k hk ε +
    (((j.1 : ℝ) + 1) / ((m : ℝ) + 1)) • wcQRight k hk ε

private lemma wcS_apply_zero : wcS 0 = 0 := by simp [wcS]
private lemma wcS_apply_one : wcS 1 = 0 := by simp [wcS]

private lemma wcS_mem_unitCube : wcS ∈ EuclideanSpace.unitCube 2 :=
  EuclideanSpace.zero_mem_unitCube 2

private lemma wcY_apply_zero (k : ℕ) (ε : ℝ) (i : Fin k) :
    wcY k ε i 0 = 1 - ε / 2 + ((i.1 : ℝ) / ((k : ℝ) - 1)) * (ε / 2) := by simp [wcY]

private lemma wcY_apply_one (k : ℕ) (ε : ℝ) (i : Fin k) :
    wcY k ε i 1 = 1 - ((i.1 : ℝ) / ((k : ℝ) - 1)) * (ε / 2) := by simp [wcY]

private lemma wcY_coord_sum (k : ℕ) (ε : ℝ) (i : Fin k) :
    wcY k ε i 0 + wcY k ε i 1 = 2 - ε / 2 := by
  rw [wcY_apply_zero, wcY_apply_one]; ring

private lemma wcY_mem_unitCube {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (i : Fin k) : wcY k ε i ∈ EuclideanSpace.unitCube 2 := by
  rw [EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hi_le : (i.1 : ℝ) ≤ (k : ℝ) - 1 := by
    have hcast : (i.1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ k - 1 by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hα0 : 0 ≤ (i.1 : ℝ) / ((k : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hk_sub.le
  have hα1 : (i.1 : ℝ) / ((k : ℝ) - 1) ≤ 1 := (div_le_one hk_sub).mpr hi_le
  have hmul0 : 0 ≤ ((i.1 : ℝ) / ((k : ℝ) - 1)) * (ε / 2) := mul_nonneg hα0 (by linarith)
  have hmul1 : ((i.1 : ℝ) / ((k : ℝ) - 1)) * (ε / 2) ≤ ε / 2 := by nlinarith
  rw [wcY_apply_zero, wcY_apply_one]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma wcY_coord0_strictMono {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) :
    StrictMono (fun i : Fin k ↦ wcY k ε i 0) := by
  intro i j hij
  dsimp only
  rw [wcY_apply_zero, wcY_apply_zero]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hdiv : (i.1 : ℝ) / ((k : ℝ) - 1) < (j.1 : ℝ) / ((k : ℝ) - 1) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hk_sub
  nlinarith

private lemma dist_wcS_wcY0_le_sqrt_two {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : dist wcS (wcY k ε ⟨0, by omega⟩) ≤ Real.sqrt 2 := by
  have hsq : dist wcS (wcY k ε ⟨0, by omega⟩) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    rw [fin2_dist_sq, wcS_apply_zero, wcS_apply_one, wcY_apply_zero, wcY_apply_one,
      Real.sq_sqrt zero_le_two]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, sub_zero, zero_sub, neg_sq]
    nlinarith
  nlinarith [dist_nonneg (x := wcS) (y := wcY k ε ⟨0, by omega⟩), Real.sqrt_nonneg 2]

private lemma dist_wcS_wcYLast_le_sqrt_two {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : dist wcS (wcY k ε ⟨k - 1, by omega⟩) ≤ Real.sqrt 2 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_sub : (k : ℝ) - 1 ≠ 0 := by linarith
  have hcast : ((k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1) = 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_self hk_sub]
  have hsq : dist wcS (wcY k ε ⟨k - 1, by omega⟩) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    rw [fin2_dist_sq, wcS_apply_zero, wcS_apply_one, wcY_apply_zero, wcY_apply_one]
    dsimp only; rw [hcast, Real.sq_sqrt zero_le_two]; nlinarith
  nlinarith [dist_nonneg (x := wcS) (y := wcY k ε ⟨k - 1, by omega⟩), Real.sqrt_nonneg 2]

private lemma dist_wcY_succ {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (i : Fin (k - 1)) :
    dist (wcY k ε ⟨i.1, by omega⟩) (wcY k ε ⟨i.1 + 1, by omega⟩) =
      Real.sqrt 2 * ((ε / 2) / ((k : ℝ) - 1)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let δ : ℝ := (ε / 2) / ((k : ℝ) - 1)
  have hδ : 0 < δ := by positivity
  have hd0 : wcY k ε ⟨i.1, by omega⟩ 0 - wcY k ε ⟨i.1 + 1, by omega⟩ 0 = -δ := by
    rw [wcY_apply_zero, wcY_apply_zero]; dsimp only [δ]; push_cast; field_simp [hk_sub.ne']; ring
  have hd1 : wcY k ε ⟨i.1, by omega⟩ 1 - wcY k ε ⟨i.1 + 1, by omega⟩ 1 = δ := by
    rw [wcY_apply_one, wcY_apply_one]; dsimp only [δ]; push_cast; field_simp [hk_sub.ne']; ring
  have hsq : dist (wcY k ε ⟨i.1, by omega⟩) (wcY k ε ⟨i.1 + 1, by omega⟩) ^ 2 =
      (Real.sqrt 2 * δ) ^ 2 := by
    rw [fin2_dist_sq, hd0, hd1, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hprod : 0 ≤ Real.sqrt 2 * δ := by positivity
  nlinarith [dist_nonneg (x := wcY k ε ⟨i.1, by omega⟩) (y := wcY k ε ⟨i.1 + 1, by omega⟩)]

private lemma sum_dist_wcY_succ {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) :
    (∑ i : Fin (k - 1), dist (wcY k ε ⟨i.1, by omega⟩) (wcY k ε ⟨i.1 + 1, by omega⟩)) =
      Real.sqrt 2 * (ε / 2) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_sub : (k : ℝ) - 1 ≠ 0 := by linarith
  simp_rw [dist_wcY_succ hk hε0]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one]
  field_simp [hk_sub]

private lemma dist_wcY0_wcYLast {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) :
    dist (wcY k ε ⟨0, by omega⟩) (wcY k ε ⟨k - 1, by omega⟩) = Real.sqrt 2 * (ε / 2) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_sub : (k : ℝ) - 1 ≠ 0 := by linarith
  have hcast : ((k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1) = 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_self hk_sub]
  have hsq : dist (wcY k ε ⟨0, by omega⟩) (wcY k ε ⟨k - 1, by omega⟩) ^ 2 =
      (Real.sqrt 2 * (ε / 2)) ^ 2 := by
    rw [fin2_dist_sq, wcY_apply_zero, wcY_apply_zero, wcY_apply_one, wcY_apply_one]
    dsimp only; rw [hcast, mul_pow, Real.sq_sqrt zero_le_two]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, sub_zero, one_mul]; ring
  have hprod : 0 ≤ Real.sqrt 2 * (ε / 2) := by positivity
  nlinarith [dist_nonneg (x := wcY k ε ⟨0, by omega⟩) (y := wcY k ε ⟨k - 1, by omega⟩)]

private lemma wcQ_coeff_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < ε / (4 - ε) ∧ ε / (4 - ε) < 1 :=
  ⟨div_pos hε0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma wcQLeft_mem_unitCube {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    wcQLeft k hk ε ∈ EuclideanSpace.unitCube 2 := by
  obtain ⟨hc0, hc1⟩ := wcQ_coeff_bounds hε0 hε1
  have hy := wcY_mem_unitCube hk hε0 hε1 ⟨0, by omega⟩
  rw [EuclideanSpace.mem_unitCube_iff] at hy ⊢
  intro j; simp only [wcQLeft, PiLp.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg hc0.le (hy j).1, by nlinarith [(hy j).1, (hy j).2]⟩

private lemma wcQRight_mem_unitCube {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    wcQRight k hk ε ∈ EuclideanSpace.unitCube 2 := by
  obtain ⟨hc0, hc1⟩ := wcQ_coeff_bounds hε0 hε1
  have hy := wcY_mem_unitCube hk hε0 hε1 ⟨k - 1, by omega⟩
  rw [EuclideanSpace.mem_unitCube_iff] at hy ⊢
  intro j; simp only [wcQRight, PiLp.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg hc0.le (hy j).1, by nlinarith [(hy j).1, (hy j).2]⟩

private lemma wcQLeft_coord_sum {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε1 : ε ≤ 1 / 2) :
    wcQLeft k hk ε 0 + wcQLeft k hk ε 1 = ε / 2 := by
  have hden : (4 : ℝ) - ε ≠ 0 := by linarith
  simp only [wcQLeft, PiLp.smul_apply, smul_eq_mul]
  have hy := wcY_coord_sum k ε ⟨0, by omega⟩
  calc
    ε / (4 - ε) * wcY k ε ⟨0, by omega⟩ 0 + ε / (4 - ε) * wcY k ε ⟨0, by omega⟩ 1
        = (ε / (4 - ε)) * (wcY k ε ⟨0, by omega⟩ 0 + wcY k ε ⟨0, by omega⟩ 1) := by ring
    _ = (ε / (4 - ε)) * (2 - ε / 2) := by rw [hy]
    _ = ε / 2 := by field_simp [hden]; ring

private lemma wcQRight_coord_sum {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε1 : ε ≤ 1 / 2) :
    wcQRight k hk ε 0 + wcQRight k hk ε 1 = ε / 2 := by
  have hden : (4 : ℝ) - ε ≠ 0 := by linarith
  simp only [wcQRight, PiLp.smul_apply, smul_eq_mul]
  have hy := wcY_coord_sum k ε ⟨k - 1, by omega⟩
  calc
    ε / (4 - ε) * wcY k ε ⟨k - 1, by omega⟩ 0 + ε / (4 - ε) * wcY k ε ⟨k - 1, by omega⟩ 1
        = (ε / (4 - ε)) * (wcY k ε ⟨k - 1, by omega⟩ 0 + wcY k ε ⟨k - 1, by omega⟩ 1) := by ring
    _ = (ε / (4 - ε)) * (2 - ε / 2) := by rw [hy]
    _ = ε / 2 := by field_simp [hden]; ring

private lemma dist_zero_smul_add {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (y : EuclideanSpace ℝ (Fin 2)) : dist 0 (c • y) + dist (c • y) y = dist 0 y := by
  have h1 : dist (0 : EuclideanSpace ℝ (Fin 2)) (c • y) = c * ‖y‖ := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hc0]
  have h2 : dist (c • y) y = (1 - c) * ‖y‖ := by
    have hdiff : (c • y) - y = (-(1 - c)) • y := by module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonpos (by linarith)]; ring
  rw [h1, h2, dist_zero_left]; ring

private lemma dist_wcS_wcQLeft_add_wcY0 {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    dist wcS (wcQLeft k hk ε) + dist (wcQLeft k hk ε) (wcY k ε ⟨0, by omega⟩) =
      dist wcS (wcY k ε ⟨0, by omega⟩) := by
  obtain ⟨hc0, hc1⟩ := wcQ_coeff_bounds hε0 hε1
  exact dist_zero_smul_add hc0.le hc1.le _

private lemma dist_wcS_wcQRight_add_wcYLast {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    dist wcS (wcQRight k hk ε) + dist (wcQRight k hk ε) (wcY k ε ⟨k - 1, by omega⟩) =
      dist wcS (wcY k ε ⟨k - 1, by omega⟩) := by
  obtain ⟨hc0, hc1⟩ := wcQ_coeff_bounds hε0 hε1
  exact dist_zero_smul_add hc0.le hc1.le _

private lemma dist_wcQLeft_wcQRight_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    dist (wcQLeft k hk ε) (wcQRight k hk ε) ≤ ε ^ 2 / 4 := by
  obtain ⟨hc0, _⟩ := wcQ_coeff_bounds hε0 hε1
  rw [wcQLeft, wcQRight, dist_smul₀, Real.norm_of_nonneg hc0.le, dist_wcY0_wcYLast hk hε0]
  have hsqrt : Real.sqrt 2 ≤ 7 / 4 := by
    have hsq : Real.sqrt 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hdiv : ε / (4 - ε) ≤ (2 / 7) * ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have h1 : (ε / (4 - ε)) * (Real.sqrt 2 * (ε / 2)) ≤ ((2 / 7) * ε) * ((7 / 4) * (ε / 2)) :=
    mul_le_mul hdiv (mul_le_mul_of_nonneg_right hsqrt (by linarith)) (by positivity) (by positivity)
  linarith [show ((2 / 7) * ε) * ((7 / 4) * (ε / 2)) = ε ^ 2 / 4 by ring]

private lemma wcX_mem_unitCube {k : ℕ} (hk : 2 ≤ k) {m : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (j : Fin m) :
    wcX k hk m ε j ∈ EuclideanSpace.unitCube 2 := by
  have hql := wcQLeft_mem_unitCube hk hε0 hε1
  have hqr := wcQRight_mem_unitCube hk hε0 hε1
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ht0 : 0 ≤ ((j.1 : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
  have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
  have ht1 : ((j.1 : ℝ) + 1) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one hm_pos]; linarith
  rw [EuclideanSpace.mem_unitCube_iff] at hql hqr ⊢
  intro c; simp only [wcX, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg (by linarith) (hql c).1) (mul_nonneg ht0 (hqr c).1),
    by nlinarith [(hql c).2, (hqr c).2]⟩

private lemma wcX_coord_sum {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {ε : ℝ} (hε1 : ε ≤ 1 / 2) (j : Fin m) :
    wcX k hk m ε j 0 + wcX k hk m ε j 1 = ε / 2 := by
  simp only [wcX, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hql := wcQLeft_coord_sum hk hε1
  have hqr := wcQRight_coord_sum hk hε1
  let t := ((j.1 : ℝ) + 1) / ((m : ℝ) + 1)
  calc
    ((1 - t) * wcQLeft k hk ε 0 + t * wcQRight k hk ε 0) +
        ((1 - t) * wcQLeft k hk ε 1 + t * wcQRight k hk ε 1)
        = (1 - t) * (wcQLeft k hk ε 0 + wcQLeft k hk ε 1) +
            t * (wcQRight k hk ε 0 + wcQRight k hk ε 1) := by ring
    _ = (1 - t) * (ε / 2) + t * (ε / 2) := by rw [hql, hqr]
    _ = ε / 2 := by ring

private lemma wcY_last_coord_ratio {k : ℕ} (hk : 2 ≤ k) :
    ((k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1) = 1 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.cast_sub (by omega), Nat.cast_one, div_self (by linarith)]

private lemma wcX_coord0_strictMono {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : StrictMono (fun j : Fin m ↦ wcX k hk m ε j 0) := by
  intro j₁ j₂ hj
  dsimp only
  obtain ⟨hc0, _⟩ := wcQ_coeff_bounds hε0 hε1
  have hq_diff : 0 < wcQRight k hk ε 0 - wcQLeft k hk ε 0 := by
    simp only [wcQRight, wcQLeft, PiLp.smul_apply, smul_eq_mul]
    rw [wcY_apply_zero, wcY_apply_zero]; dsimp only; rw [wcY_last_coord_ratio hk]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, one_mul]
    have hident : (ε / (4 - ε)) * (1 - ε / 2 + ε / 2) - (ε / (4 - ε)) * (1 - ε / 2) =
        (ε / (4 - ε)) * (ε / 2) := by ring
    rw [hident]
    positivity
  have hj_lt : (j₁.1 : ℝ) < (j₂.1 : ℝ) := Nat.cast_lt.mpr hj
  have ht_lt : ((j₁.1 : ℝ) + 1) / ((m : ℝ) + 1) < ((j₂.1 : ℝ) + 1) / ((m : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  simp only [wcX, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

private lemma dist_wcQLeft_wcX_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (ε : ℝ) (j : Fin m) :
    dist (wcQLeft k hk ε) (wcX k hk m ε j) ≤ dist (wcQLeft k hk ε) (wcQRight k hk ε) := by
  let t := ((j.1 : ℝ) + 1) / ((m : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
  have ht1 : t ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hdiff : wcX k hk m ε j - wcQLeft k hk ε = t • (wcQRight k hk ε - wcQLeft k hk ε) := by
    dsimp only [wcX, t]; module
  rw [dist_comm (wcQLeft k hk ε), dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht0,
    ← dist_eq_norm, dist_comm (wcQRight k hk ε)]
  exact mul_le_of_le_one_left dist_nonneg ht1

private lemma dist_wcX_wcQRight_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (ε : ℝ) (j : Fin m) :
    dist (wcX k hk m ε j) (wcQRight k hk ε) ≤ dist (wcQLeft k hk ε) (wcQRight k hk ε) := by
  let t := ((j.1 : ℝ) + 1) / ((m : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
  have ht1 : t ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hdiff : wcQRight k hk ε - wcX k hk m ε j =
      (1 - t) • (wcQRight k hk ε - wcQLeft k hk ε) := by
    dsimp only [wcX, t]; module
  rw [dist_comm (wcX k hk m ε j), dist_eq_norm, hdiff, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht1), ← dist_eq_norm, dist_comm (wcQRight k hk ε)]
  exact mul_le_of_le_one_left (dist_nonneg (x := wcQLeft k hk ε) (y := wcQRight k hk ε))
    (sub_le_self 1 ht0)

private lemma sum_dist_wcX_chain {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 2 ≤ m) (ε : ℝ) :
    (∑ t : Fin (m - 2),
      dist (wcX k hk m ε ⟨m - 1 - t.1, by omega⟩) (wcX k hk m ε ⟨m - 2 - t.1, by omega⟩)) ≤
      dist (wcQLeft k hk ε) (wcQRight k hk ε) := by
  have hstep : ∀ t : Fin (m - 2),
      dist (wcX k hk m ε ⟨m - 1 - t.1, by omega⟩) (wcX k hk m ε ⟨m - 2 - t.1, by omega⟩) =
        (1 / ((m : ℝ) + 1)) * dist (wcQLeft k hk ε) (wcQRight k hk ε) := by
    intro t
    have hcast : ((m - 1 - t.1 : ℕ) : ℝ) - ((m - 2 - t.1 : ℕ) : ℝ) = 1 := by
      have h1 : (((m - 2 - t.1) + 1 : ℕ) : ℝ) = ((m - 1 - t.1 : ℕ) : ℝ) :=
        congrArg Nat.cast (by omega)
      push_cast at h1; linarith
    have hcoeff :
        (((m - 1 - t.1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) -
          (((m - 2 - t.1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
      rw [← sub_div, show (((m - 1 - t.1 : ℕ) : ℝ) + 1) - (((m - 2 - t.1 : ℕ) : ℝ) + 1) =
        ((m - 1 - t.1 : ℕ) : ℝ) - ((m - 2 - t.1 : ℕ) : ℝ) by ring, hcast]
    have hdiff : wcX k hk m ε ⟨m - 1 - t.1, by omega⟩ - wcX k hk m ε ⟨m - 2 - t.1, by omega⟩ =
        (1 / ((m : ℝ) + 1)) • (wcQRight k hk ε - wcQLeft k hk ε) := by
      rw [← hcoeff]; dsimp only [wcX]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, dist_comm]
  simp_rw [hstep]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hle : ((m - 2 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    have hcast : ((m - 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show m - 2 ≤ m by omega)
    linarith
  exact mul_le_of_le_one_left (dist_nonneg (x := wcQLeft k hk ε) (y := wcQRight k hk ε)) hle

private lemma coordLin0_wcS (ε : ℝ) : coordLin (-1) (1 - ε / 2) wcS = 0 := by
  simp [coordLin, wcS_apply_zero, wcS_apply_one]

private lemma coordLin0_wcY (k : ℕ) (ε : ℝ) (i : Fin k) :
    coordLin (-1) (1 - ε / 2) (wcY k ε i) =
      -((i.1 : ℝ) / ((k : ℝ) - 1)) * (ε / 2) * (2 - ε / 2) := by
  change (-1) * wcY k ε i 0 + (1 - ε / 2) * wcY k ε i 1 = _
  rw [wcY_apply_zero, wcY_apply_one]; ring

private lemma coordLin0_wcX {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (j : Fin m) :
    coordLin (-1) (1 - ε / 2) (wcX k hk m ε j) < 0 := by
  obtain ⟨hc0, _⟩ := wcQ_coeff_bounds hε0 hε1
  have hy0 : coordLin (-1) (1 - ε / 2) (wcY k ε ⟨0, by omega⟩) = 0 := by
    rw [coordLin0_wcY]; dsimp only; simp
  have hyL : coordLin (-1) (1 - ε / 2) (wcY k ε ⟨k - 1, by omega⟩) = -(ε / 2) * (2 - ε / 2) := by
    rw [coordLin0_wcY]; dsimp only; rw [wcY_last_coord_ratio hk]; ring
  rw [wcX, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    wcQLeft, map_smul, smul_eq_mul, hy0, mul_zero, mul_zero, zero_add,
    wcQRight, map_smul, smul_eq_mul, hyL]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hc0 (by nlinarith))

private lemma coordLin1_wcS (ε : ℝ) : coordLin (1 - ε / 2) (-1) wcS = 0 := by
  simp [coordLin, wcS_apply_zero, wcS_apply_one]

private lemma coordLin1_wcY (k : ℕ) (ε : ℝ) (i : Fin k) :
    coordLin (1 - ε / 2) (-1) (wcY k ε i) =
      -(1 - ((i.1 : ℝ) / ((k : ℝ) - 1))) * (ε / 2) * (2 - ε / 2) := by
  change (1 - ε / 2) * wcY k ε i 0 + (-1) * wcY k ε i 1 = _
  rw [wcY_apply_zero, wcY_apply_one]; ring

private lemma coordLin1_wcX {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (j : Fin m) :
    coordLin (1 - ε / 2) (-1) (wcX k hk m ε j) < 0 := by
  obtain ⟨hc0, _⟩ := wcQ_coeff_bounds hε0 hε1
  have hy0 : coordLin (1 - ε / 2) (-1) (wcY k ε ⟨0, by omega⟩) =
      -(ε / 2) * (2 - ε / 2) := by rw [coordLin1_wcY]; dsimp only; simp
  have hyL : coordLin (1 - ε / 2) (-1) (wcY k ε ⟨k - 1, by omega⟩) = 0 := by
    rw [coordLin1_wcY]; dsimp only; rw [wcY_last_coord_ratio hk]; ring
  rw [wcX, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    wcQLeft, map_smul, smul_eq_mul, hy0,
    wcQRight, map_smul, smul_eq_mul, hyL, mul_zero, mul_zero, add_zero]
  have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
  have ht1 : ((j.1 : ℝ) + 1) / ((m : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg hc0 (by nlinarith))

end WorstCaseConstruction

/-! ### 3. Unified worst-case configuration `wcConfig` -/

section UnifiedConfig

private noncomputable def wcConfig {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k) (hkm : k ≤ m + 1)
    (ε : ℝ) (r : Fin (k + m + 1)) : EuclideanSpace ℝ (Fin 2) :=
  if hr0 : r.1 = 0 then wcS
  else if hodd : r.1 % 2 = 1 then wcY k ε ⟨r.1 / 2, by omega⟩
  else wcX k hk m ε ⟨r.1 / 2 - 1, by omega⟩

private lemma wcConfig_zero {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k) (hkm : k ≤ m + 1)
    (ε : ℝ) (hr : 0 < k + m + 1) : wcConfig hk hmk hkm ε ⟨0, hr⟩ = wcS := by
  simp [wcConfig]

private lemma wcConfig_of_odd {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k) (hkm : k ≤ m + 1)
    (ε : ℝ) {r : ℕ} (hr : r < k + m + 1) (hodd : r % 2 = 1) :
    wcConfig hk hmk hkm ε ⟨r, hr⟩ = wcY k ε ⟨r / 2, by omega⟩ := by
  have hr0 : r ≠ 0 := by omega
  dsimp only [wcConfig]; simp [hr0, hodd]

private lemma wcConfig_of_even {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k) (hkm : k ≤ m + 1)
    (ε : ℝ) {r : ℕ} (hr : r < k + m + 1) (hr0 : r ≠ 0) (heven : r % 2 ≠ 1) :
    wcConfig hk hmk hkm ε ⟨r, hr⟩ = wcX k hk m ε ⟨r / 2 - 1, by omega⟩ := by
  dsimp only [wcConfig]; simp [hr0, heven]

private lemma wcConfig_mem_unitCube {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k) (hkm : k ≤ m + 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (r : Fin (k + m + 1)) :
    wcConfig hk hmk hkm ε r ∈ EuclideanSpace.unitCube 2 := by
  dsimp only [wcConfig]; split_ifs
  · exact wcS_mem_unitCube
  · exact wcY_mem_unitCube hk hε0 hε1 _
  · exact wcX_mem_unitCube hk hε0 hε1 _

private lemma wcConfig_injective {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k) (hkm : k ≤ m + 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : Function.Injective (wcConfig hk hmk hkm ε) := by
  intro r₁ r₂ heq
  have hsum : wcConfig hk hmk hkm ε r₁ 0 + wcConfig hk hmk hkm ε r₁ 1 =
      wcConfig hk hmk hkm ε r₂ 0 + wcConfig hk hmk hkm ε r₂ 1 := by rw [heq]
  dsimp only [wcConfig] at heq hsum
  split_ifs at heq hsum with h10 h1o h20 h2o h20' h2o'
  · ext; omega
  · rw [wcS_apply_zero, wcS_apply_one, wcY_coord_sum] at hsum; linarith
  · rw [wcS_apply_zero, wcS_apply_one, wcX_coord_sum hk m hε1] at hsum; linarith
  · rw [wcY_coord_sum, wcS_apply_zero, wcS_apply_one] at hsum; linarith
  · have hval := congrArg Fin.val
      ((wcY_coord0_strictMono hk hε0).injective (congrArg (fun p ↦ p 0) heq))
    dsimp only at hval; ext; omega
  · rw [wcY_coord_sum, wcX_coord_sum hk m hε1] at hsum; linarith
  · rw [wcX_coord_sum hk m hε1, wcS_apply_zero, wcS_apply_one] at hsum; linarith
  · rw [wcX_coord_sum hk m hε1, wcY_coord_sum] at hsum; linarith
  · have hval := congrArg Fin.val
      ((wcX_coord0_strictMono hk m hε0 hε1).injective (congrArg (fun p ↦ p 0) heq))
    dsimp only at hval; ext; omega

private lemma wcConfig_middle_endpoints {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (ε : ℝ) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ k + m - 1) :
    let a := wcConfig hk hmk hkm ε ⟨r, by omega⟩
    let b := wcConfig hk hmk hkm ε ⟨(r + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩
    let u := wcX k hk m ε ⟨(r - 1) / 2, by omega⟩
    let v := wcY k ε ⟨r / 2, by omega⟩
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  dsimp only
  rw [fin_succ_mod_eq_succ (by omega)]
  by_cases hodd : r % 2 = 1
  · right
    rw [wcConfig_of_odd hk hmk hkm ε (by omega) hodd,
      wcConfig_of_even hk hmk hkm ε (by omega) (by omega) (by omega)]
    exact ⟨rfl, by congr 1; ext; dsimp only; omega⟩
  · left
    rw [wcConfig_of_even hk hmk hkm ε (by omega) (by omega) hodd,
      wcConfig_of_odd hk hmk hkm ε (by omega) (by omega)]
    refine ⟨?_, ?_⟩ <;> (congr 1; ext; dsimp only; omega)

private lemma wcConfig_zigzag_edge_dist_ge {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (r : ℕ) (hr : r ≤ k + m - 1) :
    Real.sqrt 2 * (1 - ε / 2) ≤
      dist (wcConfig hk hmk hkm ε ⟨r, by omega⟩)
        (wcConfig hk hmk hkm ε ⟨(r + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩) := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [fin_succ_mod_eq_succ (by omega), wcConfig_zero,
      wcConfig_of_odd hk hmk hkm ε (by omega) (by decide), dist_comm]
    refine (dist_ge_coordSum_sub_div_sqrt_two _ _ (2 - ε) (by linarith) ?_).trans_eq' (by ring)
    rw [wcY_coord_sum, wcS_apply_zero, wcS_apply_one]; linarith
  · rcases wcConfig_middle_endpoints hk hmk hkm ε r (by omega) hr with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, dist_comm]
      refine (dist_ge_coordSum_sub_div_sqrt_two _ _ (2 - ε) (by linarith) ?_).trans_eq' (by ring)
      rw [wcY_coord_sum, wcX_coord_sum hk m hε1]; linarith
    · rw [ha, hb]
      refine (dist_ge_coordSum_sub_div_sqrt_two _ _ (2 - ε) (by linarith) ?_).trans_eq' (by ring)
      rw [wcY_coord_sum, wcX_coord_sum hk m hε1]; linarith

private lemma wcConfig_zigzag_length_ge {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (2 * (k : ℝ)) * (Real.sqrt 2 * (1 - ε / 2)) ≤
      ProbabilityTheory.cycleTourLength (wcConfig hk hmk hkm ε)
        (1 : Equiv.Perm (Fin (k + m + 1))) := by
  let P := wcConfig hk hmk hkm ε
  rw [ProbabilityTheory.cycleTourLength_def]
  have hsplit : ∑ i : Fin (k + m + 1), dist (P ((1 : Equiv.Perm (Fin (k + m + 1))) i))
        (P ((1 : Equiv.Perm (Fin (k + m + 1)))
          ⟨(i.1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩)) =
      (∑ i : Fin (k + m), dist (P i.castSucc)
        (P ⟨(i.1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩)) +
      dist (P ⟨k + m, by omega⟩) (P ⟨0, by omega⟩) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Equiv.Perm.one_apply, Fin.val_castSucc, Fin.last]
    rw [fin_succ_mod_eq_zero (r := k + m) rfl]
  rw [hsplit]
  have hsum : (k + m : ℝ) * (Real.sqrt 2 * (1 - ε / 2)) ≤
      ∑ i : Fin (k + m), dist (P i.castSucc)
        (P ⟨(i.1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩) := by
    calc
      (k + m : ℝ) * (Real.sqrt 2 * (1 - ε / 2))
          = ∑ _i : Fin (k + m), Real.sqrt 2 * (1 - ε / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
      _ ≤ ∑ i : Fin (k + m), dist (P i.castSucc)
            (P ⟨(i.1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩) :=
          Finset.sum_le_sum fun i _ ↦ wcConfig_zigzag_edge_dist_ge hk hmk hkm hε0 hε1 i.1 (by omega)
  by_cases hm_eq : m = k - 1
  · have hlast_dist : Real.sqrt 2 * (1 - ε / 2) ≤ dist (P ⟨k + m, by omega⟩) (P ⟨0, by omega⟩) := by
      dsimp only [P]
      rw [wcConfig_of_odd hk hmk hkm ε (by omega) (by omega), wcConfig_zero]
      refine (dist_ge_coordSum_sub_div_sqrt_two _ _ (2 - ε) (by linarith) ?_).trans_eq' (by ring)
      rw [wcY_coord_sum, wcS_apply_zero, wcS_apply_one]; linarith
    have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by
      rw [hm_eq, Nat.cast_sub (by omega), Nat.cast_one]
    have htot : (2 * (k : ℝ)) * (Real.sqrt 2 * (1 - ε / 2)) =
        (k + m : ℝ) * (Real.sqrt 2 * (1 - ε / 2)) + Real.sqrt 2 * (1 - ε / 2) := by
      rw [hm_cast]; ring
    linarith
  · have hm_eq' : m = k := by omega
    have htot : (2 * (k : ℝ)) * (Real.sqrt 2 * (1 - ε / 2)) =
        (k + m : ℝ) * (Real.sqrt 2 * (1 - ε / 2)) := by rw [hm_eq']; ring
    linarith [dist_nonneg (x := P ⟨k + m, by omega⟩) (y := P ⟨0, by omega⟩)]

private lemma coordLin0_wcY_neg {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (i : Fin k) (hi : 0 < i.1) : coordLin (-1) (1 - ε / 2) (wcY k ε i) < 0 := by
  rw [coordLin0_wcY]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hα : (0 : ℝ) < (i.1 : ℝ) / ((k : ℝ) - 1) := div_pos (Nat.cast_pos.mpr hi) (by linarith)
  have h2ε : 0 < (ε / 2) * (2 - ε / 2) := by nlinarith
  nlinarith

private lemma coordLin1_wcY_neg {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (i : Fin k) (hi : i.1 < k - 1) : coordLin (1 - ε / 2) (-1) (wcY k ε i) < 0 := by
  rw [coordLin1_wcY]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hcast : (i.1 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hi
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hα : (i.1 : ℝ) / ((k : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr hcast
  have h2ε : 0 < (ε / 2) * (2 - ε / 2) := by nlinarith
  nlinarith

private lemma wcConfig_zigzag_nc_zero {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (r₂ : ℕ) (hr₂_pos : 0 < r₂) (hr₂ : r₂ < k + m + 1) :
    let P := wcConfig hk hmk hkm ε
    EuclideanGeometry.SegmentsNoncrossing (P ⟨0, by omega⟩)
      (P ⟨(0 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩)
      (P ⟨r₂, hr₂⟩) (P ⟨(r₂ + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩) := by
  dsimp only
  let f₀ := coordLin (-1) (1 - ε / 2)
  rw [wcConfig_zero, fin_succ_mod_eq_succ (r := 0) (by omega),
    wcConfig_of_odd hk hmk hkm ε (r := 1) (by omega) (by decide)]
  by_cases hr2_end : r₂ = k + m
  · subst hr2_end; rw [fin_succ_mod_eq_zero (r := k + m) rfl, wcConfig_zero]
    by_cases hm_eq : m = k - 1
    · rw [wcConfig_of_odd hk hmk hkm ε (r := k + m) hr₂ (by omega)]
      exact (segmentsNoncrossing_of_coordLin_zero_neg (a := wcY k ε ⟨1 / 2, by omega⟩) (b := wcS)
        (d := wcY k ε ⟨(k + m) / 2, by omega⟩) (by rw [coordLin0_wcY]; simp) (coordLin0_wcS ε)
        (coordLin0_wcY_neg hk hε0 hε1 _ (by dsimp only; omega))).swap_left.swap_right
    · rw [wcConfig_of_even hk hmk hkm ε (r := k + m) hr₂ (by omega) (by omega)]
      exact (segmentsNoncrossing_of_coordLin_zero_neg (a := wcY k ε ⟨1 / 2, by omega⟩) (b := wcS)
        (d := wcX k hk m ε ⟨(k + m) / 2 - 1, by omega⟩) (by rw [coordLin0_wcY]; simp)
        (coordLin0_wcS ε) (coordLin0_wcX hk m hε0 hε1 _)).swap_left.swap_right
  · by_cases hr2_one : r₂ = 1
    · subst hr2_one
      rw [fin_succ_mod_eq_succ (r := 1) (by omega),
        wcConfig_of_odd hk hmk hkm ε (r := 1) hr₂ (by decide),
        wcConfig_of_even hk hmk hkm ε (r := 2) (by omega) (by omega) (by decide)]
      exact segmentsNoncrossing_of_coordLin_zero_neg (a := wcS) (b := wcY k ε ⟨1 / 2, by omega⟩)
        (d := wcX k hk m ε ⟨2 / 2 - 1, by omega⟩) (coordLin0_wcS ε)
        (by rw [coordLin0_wcY]; simp) (coordLin0_wcX hk m hε0 hε1 _)
    · have h0_s : f₀ wcS = 0 := coordLin0_wcS ε
      have h0_y0 : f₀ (wcY k ε ⟨0, by omega⟩) = 0 := by rw [coordLin0_wcY]; dsimp only; simp
      have hx_neg := coordLin0_wcX hk m hε0 hε1 ⟨(r₂ - 1) / 2, by omega⟩
      have hy_neg := coordLin0_wcY_neg hk hε0 hε1 ⟨r₂ / 2, by omega⟩ (by dsimp only; omega)
      rcases wcConfig_middle_endpoints hk hmk hkm ε r₂ (by omega) (by omega) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      · rw [ha, hb]
        refine (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt f₀ ?_).2.symm
        rw [h0_s, h0_y0, min_self]
        first | exact max_lt hx_neg hy_neg | exact max_lt hy_neg hx_neg

private lemma wcConfig_zigzag_nc_end {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (r₁ : ℕ) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < k + m) :
    let P := wcConfig hk hmk hkm ε
    EuclideanGeometry.SegmentsNoncrossing (P ⟨r₁, by omega⟩)
      (P ⟨(r₁ + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩)
      (P ⟨k + m, by omega⟩) (P ⟨(k + m + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩) := by
  dsimp only
  let f₁ := coordLin (1 - ε / 2) (-1)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hcast_last : ((k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1) = 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_self (by linarith)]
  rw [fin_succ_mod_eq_zero (r := k + m) rfl, wcConfig_zero]
  by_cases hm_eq : m = k - 1
  · rw [wcConfig_of_odd hk hmk hkm ε (r := k + m) (by omega) (by omega)]
    have hy_last : (⟨(k + m) / 2, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
      ext; dsimp only; omega
    rw [hy_last]
    have h1_s : f₁ wcS = 0 := coordLin1_wcS ε
    have h1_yL : f₁ (wcY k ε ⟨k - 1, by omega⟩) = 0 := by
      rw [coordLin1_wcY]; dsimp only; rw [hcast_last]; ring
    by_cases hr1_last : r₁ = 2 * k - 2
    · subst hr1_last
      rw [fin_succ_mod_eq_succ (r := 2 * k - 2) (by omega),
        wcConfig_of_even hk hmk hkm ε (r := 2 * k - 2) (by omega) (by omega) (by omega),
        wcConfig_of_odd hk hmk hkm ε (r := 2 * k - 2 + 1) (by omega) (by omega)]
      have hy_eq : (⟨(2 * k - 2 + 1) / 2, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hy_eq]
      exact (segmentsNoncrossing_of_coordLin_zero_neg h1_s h1_yL
        (coordLin1_wcX hk m hε0 hε1 _)).swap_left.swap_right.symm
    · have hx_neg := coordLin1_wcX hk m hε0 hε1 ⟨(r₁ - 1) / 2, by omega⟩
      have hy_neg := coordLin1_wcY_neg hk hε0 hε1 ⟨r₁ / 2, by omega⟩ (by dsimp only; omega)
      rcases wcConfig_middle_endpoints hk hmk hkm ε r₁ (by omega) (by omega) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      · rw [ha, hb]
        refine (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt f₁ ?_).2
        rw [h1_s, h1_yL, min_self]
        first | exact max_lt hx_neg hy_neg | exact max_lt hy_neg hx_neg
  · rw [wcConfig_of_even hk hmk hkm ε (r := k + m) (by omega) (by omega) (by omega)]
    by_cases hr1_last : r₁ = 2 * k - 1
    · subst hr1_last
      rw [fin_succ_mod_eq_succ (r := 2 * k - 1) (by omega),
        wcConfig_of_odd hk hmk hkm ε (r := 2 * k - 1) (by omega) (by omega),
        wcConfig_of_even hk hmk hkm ε (r := 2 * k - 1 + 1) (by omega) (by omega) (by omega)]
      have hx_eq : (⟨(2 * k - 1 + 1) / 2 - 1, by omega⟩ : Fin m) =
          ⟨(k + m) / 2 - 1, by omega⟩ := by ext; dsimp only; omega
      rw [hx_eq]
      refine segmentsNoncrossing_of_coordSum_middle ?_ ?_
      · rw [wcS_apply_zero, wcS_apply_one, wcX_coord_sum hk m hε1]; linarith
      · rw [wcX_coord_sum hk m hε1, wcY_coord_sum]; linarith
    · have hne_x : wcX k hk m ε ⟨(r₁ - 1) / 2, by omega⟩ ≠
          wcX k hk m ε ⟨(k + m) / 2 - 1, by omega⟩ := fun h ↦
        (wcX_coord0_strictMono hk m hε0 hε1
          (by simp only [Fin.mk_lt_mk]; omega)).ne (congrArg (fun p ↦ p 0) h)
      have hsum_y : ε / 2 < wcY k ε ⟨r₁ / 2, by omega⟩ 0 + wcY k ε ⟨r₁ / 2, by omega⟩ 1 := by
        rw [wcY_coord_sum]; linarith
      have hsum_s : wcS 0 + wcS 1 < ε / 2 := by rw [wcS_apply_zero, wcS_apply_one]; linarith
      rcases wcConfig_middle_endpoints hk hmk hkm ε r₁ (by omega) (by omega) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact segmentsNoncrossing_of_coordSum_split
          (wcX_coord_sum hk m hε1 _) hsum_y (wcX_coord_sum hk m hε1 _) hsum_s hne_x
      · rw [ha, hb]; exact (segmentsNoncrossing_of_coordSum_split
          (wcX_coord_sum hk m hε1 _) hsum_y (wcX_coord_sum hk m hε1 _) hsum_s hne_x).swap_left

private lemma wcConfig_zigzag_nc_mid {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (r₁ r₂ : ℕ) (hr₁_pos : 0 < r₁) (hlt : r₁ < r₂) (hr₂_lt : r₂ < k + m) :
    let P := wcConfig hk hmk hkm ε
    EuclideanGeometry.SegmentsNoncrossing (P ⟨r₁, by omega⟩)
      (P ⟨(r₁ + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩)
      (P ⟨r₂, by omega⟩) (P ⟨(r₂ + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩) := by
  dsimp only
  have h0u : wcX k hk m ε ⟨(r₁ - 1) / 2, by omega⟩ 0 ≤ wcX k hk m ε ⟨(r₂ - 1) / 2, by omega⟩ 0 :=
    (wcX_coord0_strictMono hk m hε0 hε1).monotone (by simp only [Fin.mk_le_mk]; omega)
  have h0v : wcY k ε ⟨r₁ / 2, by omega⟩ 0 ≤ wcY k ε ⟨r₂ / 2, by omega⟩ 0 :=
    (wcY_coord0_strictMono hk hε0).monotone (by simp only [Fin.mk_le_mk]; omega)
  have hstrict : wcX k hk m ε ⟨(r₁ - 1) / 2, by omega⟩ 0 <
        wcX k hk m ε ⟨(r₂ - 1) / 2, by omega⟩ 0 ∨
      wcY k ε ⟨r₁ / 2, by omega⟩ 0 < wcY k ε ⟨r₂ / 2, by omega⟩ 0 := by
    by_cases h1 : (r₁ - 1) / 2 < (r₂ - 1) / 2
    · left; exact wcX_coord0_strictMono hk m hε0 hε1 (by simp only [Fin.mk_lt_mk]; exact h1)
    · right; exact wcY_coord0_strictMono hk hε0 (by simp only [Fin.mk_lt_mk]; omega)
  have hbase := segmentsNoncrossing_of_coordSum_and_coord0_mono (su := ε / 2) (sv := 2 - ε / 2)
    (by linarith) (wcX_coord_sum hk m hε1 _) (wcX_coord_sum hk m hε1 _)
    (wcY_coord_sum k ε _) (wcY_coord_sum k ε _) h0u h0v hstrict
  rcases wcConfig_middle_endpoints hk hmk hkm ε r₁ (by omega) (by omega) with
    ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
  rcases wcConfig_middle_endpoints hk hmk hkm ε r₂ (by omega) (by omega) with
    ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  · rw [ha1, hb1, ha2, hb2]; exact hbase
  · rw [ha1, hb1, ha2, hb2]; exact hbase.swap_right
  · rw [ha1, hb1, ha2, hb2]; exact hbase.swap_left
  · rw [ha1, hb1, ha2, hb2]; exact hbase.swap_left.swap_right

private lemma wcConfig_zigzag_noncrossing_nat {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (r₁ r₂ : ℕ) (hr₁ : r₁ < k + m + 1) (hr₂ : r₂ < k + m + 1) (hlt : r₁ < r₂) :
    let P := wcConfig hk hmk hkm ε
    EuclideanGeometry.SegmentsNoncrossing (P ⟨r₁, hr₁⟩)
      (P ⟨(r₁ + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩)
      (P ⟨r₂, hr₂⟩) (P ⟨(r₂ + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩) := by
  by_cases hr1_zero : r₁ = 0
  · subst hr1_zero; exact wcConfig_zigzag_nc_zero hk hmk hkm hε0 hε1 r₂ (by omega) hr₂
  · by_cases hr2_end : r₂ = k + m
    · subst hr2_end; exact wcConfig_zigzag_nc_end hk hmk hkm hε0 hε1 r₁ (by omega) (by omega)
    · exact wcConfig_zigzag_nc_mid hk hmk hkm hε0 hε1 r₁ r₂ (by omega) hlt (by omega)

private lemma wcConfig_zigzag_isXOptLocalOptimum {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    isXOptLocalOptimum (wcConfig hk hmk hkm ε) 1 := by
  refine ⟨wcConfig_injective hk hmk hkm hε0 hε1, fun i j hij ↦ ?_⟩
  simp only [Equiv.Perm.one_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact wcConfig_zigzag_noncrossing_nat hk hmk hkm hε0 hε1 i.1 j.1 i.2 j.2 hlt
  · exact absurd rfl hij
  · exact (wcConfig_zigzag_noncrossing_nat hk hmk hkm hε0 hε1 j.1 i.1 j.2 i.2 hgt).symm

end UnifiedConfig

/-! ### 4. Short tour construction and unified witness lemma -/

section ShortTourAndWitness

private def wcShortOrderVal (k m r : ℕ) : ℕ :=
  if r = 0 then 0
  else if r = 1 then 2
  else if r ≤ k + 1 then 2 * (r - 2) + 1
  else 2 * (k + m + 1 - r) + 2

private lemma wcShortOrderVal_lt {k m r : ℕ} (hk : 2 ≤ k) (hmk : m ≤ k) (hkm : k ≤ m + 1)
    (hr : r < k + m + 1) : wcShortOrderVal k m r < k + m + 1 := by
  dsimp only [wcShortOrderVal]; split_ifs <;> omega

private lemma wcShortOrderVal_injective {k m r₁ r₂ : ℕ} (hr₁ : r₁ < k + m + 1)
    (hr₂ : r₂ < k + m + 1) (heq : wcShortOrderVal k m r₁ = wcShortOrderVal k m r₂) :
    r₁ = r₂ := by
  dsimp only [wcShortOrderVal] at heq
  split_ifs at heq <;> omega

private def wcShortOrder {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k) (hkm : k ≤ m + 1)
    (r : Fin (k + m + 1)) : Fin (k + m + 1) :=
  ⟨wcShortOrderVal k m r.1, wcShortOrderVal_lt hk hmk hkm r.2⟩

private noncomputable def wcShortPerm {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) : Equiv.Perm (Fin (k + m + 1)) :=
  Equiv.ofBijective (wcShortOrder hk hmk hkm)
    (Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦
      Fin.ext (wcShortOrderVal_injective r₁.2 r₂.2 (congrArg Fin.val h)))

private lemma wcConfig_shortPerm_apply {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (ε : ℝ) (r : Fin (k + m + 1)) :
    wcConfig hk hmk hkm ε (wcShortPerm hk hmk hkm r) =
      if r.1 = 0 then wcS
      else if r.1 = 1 then wcX k hk m ε ⟨0, by omega⟩
      else if hr : r.1 ≤ k + 1 then wcY k ε ⟨r.1 - 2, by omega⟩
      else wcX k hk m ε ⟨k + m + 1 - r.1, by omega⟩ := by
  change wcConfig hk hmk hkm ε (wcShortOrder hk hmk hkm r) = _
  dsimp only [wcShortOrder, wcShortOrderVal]
  split_ifs with h0 h1 hle
  · exact wcConfig_zero hk hmk hkm ε (by omega)
  · exact wcConfig_of_even hk hmk hkm ε (r := 2) (by omega) (by omega) (by decide)
  · rw [wcConfig_of_odd hk hmk hkm ε (r := 2 * (r.1 - 2) + 1) (by omega) (by omega)]
    congr 1; ext; dsimp only; omega
  · rw [wcConfig_of_even hk hmk hkm ε (r := 2 * (k + m + 1 - r.1) + 2)
      (by omega) (by omega) (by omega)]
    congr 1; ext; dsimp only; omega

private lemma wcConfig_shortPerm_zero {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (ε : ℝ) (r : Fin (k + m + 1)) (hr : r.1 = 0) :
    wcConfig hk hmk hkm ε (wcShortPerm hk hmk hkm r) = wcS := by
  rw [wcConfig_shortPerm_apply]; simp [hr]

private lemma wcConfig_shortPerm_one {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (ε : ℝ) (r : Fin (k + m + 1)) (hr : r.1 = 1) :
    wcConfig hk hmk hkm ε (wcShortPerm hk hmk hkm r) = wcX k hk m ε ⟨0, by omega⟩ := by
  rw [wcConfig_shortPerm_apply]; simp [hr]

private lemma wcConfig_shortPerm_mid {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (ε : ℝ) (r : Fin (k + m + 1)) (hr2 : 2 ≤ r.1) (hrk : r.1 ≤ k + 1) :
    wcConfig hk hmk hkm ε (wcShortPerm hk hmk hkm r) = wcY k ε ⟨r.1 - 2, by omega⟩ := by
  have h0 : r.1 ≠ 0 := by omega
  have h1 : r.1 ≠ 1 := by omega
  rw [wcConfig_shortPerm_apply]; simp [h0, h1, hrk]

private lemma wcConfig_shortPerm_tail {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (ε : ℝ) (r : Fin (k + m + 1)) (hrk : k + 2 ≤ r.1) :
    wcConfig hk hmk hkm ε (wcShortPerm hk hmk hkm r) =
      wcX k hk m ε ⟨k + m + 1 - r.1, by omega⟩ := by
  have h0 : r.1 ≠ 0 := by omega
  have h1 : r.1 ≠ 1 := by omega
  have hle : ¬ r.1 ≤ k + 1 := by omega
  rw [wcConfig_shortPerm_apply]; simp [h0, h1, hle]

private lemma wcConfig_short_length_le_four {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (hkm4 : k + m + 1 = 4) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ProbabilityTheory.cycleTourLength (wcConfig hk hmk hkm ε) (wcShortPerm hk hmk hkm) ≤
      2 * Real.sqrt 2 * (1 + ε / 2) := by
  let P := wcConfig hk hmk hkm ε
  let τ := wcShortPerm hk hmk hkm
  rw [ProbabilityTheory.cycleTourLength_def]
  have heq : (∑ i : Fin (k + m + 1), dist (P (τ i))
        (P (τ ⟨(i.1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩))) =
      dist wcS (wcX k hk m ε ⟨0, by omega⟩) +
      dist (wcX k hk m ε ⟨0, by omega⟩) (wcY k ε ⟨0, by omega⟩) +
      dist (wcY k ε ⟨0, by omega⟩) (wcY k ε ⟨k - 1, by omega⟩) +
      dist (wcY k ε ⟨k - 1, by omega⟩) wcS := by
    let e : Fin 4 ≃ Fin (k + m + 1) := finCongr hkm4.symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
    have h0 : P (τ (e 0)) = wcS := wcConfig_shortPerm_zero hk hmk hkm ε _ (by simp [e])
    have h1 : P (τ (e 1)) = wcX k hk m ε ⟨0, by omega⟩ :=
      wcConfig_shortPerm_one hk hmk hkm ε _ (by simp [e])
    have h2 : P (τ (e 2)) = wcY k ε ⟨0, by omega⟩ :=
      wcConfig_shortPerm_mid hk hmk hkm ε _ (by simp [e]) (by simp [e]; omega)
    have h3 : P (τ (e 3)) = wcY k ε ⟨k - 1, by omega⟩ := by
      dsimp only [P, τ]
      rw [wcConfig_shortPerm_mid hk hmk hkm ε _ (by simp [e]) (by simp [e]; omega)]
      congr 1; ext; simp [e]; omega
    have hns : ∀ (j : Fin 4) (hj : j.1 < 3),
        (⟨((e j).1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + m + 1)) =
          e ⟨j.1 + 1, by omega⟩ := fun j hj ↦ by
      ext; simp only [e, finCongr_apply, Fin.val_cast]; exact Nat.mod_eq_of_lt (by omega)
    have hn3 : (⟨((e 3).1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + m + 1)) =
        e 0 := by ext; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero]; rw [hkm4]; rfl
    have he1 : (⟨(0 : Fin 4).1 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have he2 : (⟨(1 : Fin 4).1 + 1, by omega⟩ : Fin 4) = 2 := rfl
    have he3 : (⟨(2 : Fin 4).1 + 1, by omega⟩ : Fin 4) = 3 := rfl
    rw [hns 0 (by decide), hns 1 (by decide), hns 2 (by decide), hn3, he1, he2, he3, h0, h1, h2, h3]
  rw [heq]
  have htri1 := dist_triangle wcS (wcQLeft k hk ε) (wcX k hk m ε ⟨0, by omega⟩)
  have htri2 := dist_triangle (wcX k hk m ε ⟨0, by omega⟩) (wcQLeft k hk ε) (wcY k ε ⟨0, by omega⟩)
  rw [dist_comm (wcX k hk m ε ⟨0, by omega⟩) (wcQLeft k hk ε)] at htri2
  rw [dist_comm (wcY k ε ⟨k - 1, by omega⟩) wcS]
  have hql_sum := dist_wcS_wcQLeft_add_wcY0 hk hε0 hε1
  have hqx := dist_wcQLeft_wcX_le hk m ε ⟨0, by omega⟩
  have hqq := dist_wcQLeft_wcQRight_le hk hε0 hε1
  have hy0 := dist_wcS_wcY0_le_sqrt_two hk hε0 hε1
  have hyL := dist_wcS_wcYLast_le_sqrt_two hk hε0 hε1
  have hy0L := dist_wcY0_wcYLast hk hε0
  have hsqrt5 : 5 * (ε ^ 2 / 4) ≤ Real.sqrt 2 * (ε / 2) := by
    have hsq : (5 / 4 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
    have h54 : (5 : ℝ) / 4 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  nlinarith [dist_nonneg (x := wcQLeft k hk ε) (y := wcQRight k hk ε)]

private lemma wcConfig_short_length_le_five {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (hkm5 : 5 ≤ k + m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ProbabilityTheory.cycleTourLength (wcConfig hk hmk hkm ε) (wcShortPerm hk hmk hkm) ≤
      2 * Real.sqrt 2 * (1 + ε / 2) := by
  have hm2 : 2 ≤ m := by omega
  let P := wcConfig hk hmk hkm ε
  let τ := wcShortPerm hk hmk hkm
  let f : Fin (k + m + 1) → ℝ := fun r ↦
    dist (P (τ r)) (P (τ ⟨(r.1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩))
  rw [ProbabilityTheory.cycleTourLength_def]
  have hdecomp : (∑ r : Fin (k + m + 1), f r) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      (∑ i : Fin (k - 1), f ⟨2 + i.1, by omega⟩) +
      f ⟨k + 1, by omega⟩ +
      (∑ t : Fin (m - 2), f ⟨k + 2 + t.1, by omega⟩) +
      f ⟨k + m, by omega⟩ := by
    have hcard : k + m + 1 = 2 + (k - 1) + 1 + (m - 2) + 1 := by omega
    rw [Fintype.sum_equiv (finCongr hcard) f (fun i ↦ f ((finCongr hcard).symm i))
      (fun i ↦ by simp),
      Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have hce : ∀ {a : Fin (2 + (k - 1) + 1 + (m - 2) + 1)} {b : ℕ} (hb : b < k + m + 1),
        a.1 = b → f ((finCongr hcard).symm a) = f ⟨b, hb⟩ :=
      fun hb h ↦ congrArg f (Fin.ext (by simp [h]))
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (hce (by omega) rfl) (hce (by omega) rfl))
      (Finset.sum_congr rfl fun i _ ↦ hce (by omega) (by simp)))
      (hce (by omega) (by simp; omega)))
      (Finset.sum_congr rfl fun t _ ↦ hce (by omega) (by simp; omega)))
      (hce (by omega) (by simp; omega))
  have hf0 : f ⟨0, by omega⟩ = dist wcS (wcX k hk m ε ⟨0, by omega⟩) := by
    dsimp only [f, P, τ]; rw [fin_succ_mod_eq_succ (by omega),
      wcConfig_shortPerm_zero hk hmk hkm ε _ rfl, wcConfig_shortPerm_one hk hmk hkm ε _ rfl]
  have hf1 : f ⟨1, by omega⟩ = dist (wcX k hk m ε ⟨0, by omega⟩) (wcY k ε ⟨0, by omega⟩) := by
    have h12 : (⟨(1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + m + 1)) =
        ⟨2, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
    dsimp only [f, P, τ]
    rw [h12, wcConfig_shortPerm_one hk hmk hkm ε _ rfl,
      wcConfig_shortPerm_mid hk hmk hkm ε _ le_rfl (by dsimp only; omega)]
    rfl
  have hfi : ∀ i : Fin (k - 1),
      f ⟨2 + i.1, by omega⟩ = dist (wcY k ε ⟨i.1, by omega⟩) (wcY k ε ⟨i.1 + 1, by omega⟩) := by
    intro i; dsimp only [f, P, τ]; rw [fin_succ_mod_eq_succ (by omega),
      wcConfig_shortPerm_mid hk hmk hkm ε _ (by dsimp only; omega) (by dsimp only; omega),
      wcConfig_shortPerm_mid hk hmk hkm ε _ (by dsimp only; omega) (by dsimp only; omega)]
    congr 2 <;> (ext; dsimp only; omega)
  have hfk1 : f ⟨k + 1, by omega⟩ =
      dist (wcY k ε ⟨k - 1, by omega⟩) (wcX k hk m ε ⟨m - 1, by omega⟩) := by
    dsimp only [f, P, τ]; rw [fin_succ_mod_eq_succ (by omega),
      wcConfig_shortPerm_mid hk hmk hkm ε _ (by dsimp only; omega) le_rfl,
      wcConfig_shortPerm_tail hk hmk hkm ε _ (by dsimp only; omega)]
    congr 2; ext; dsimp only; omega
  have hft : ∀ t : Fin (m - 2),
      f ⟨k + 2 + t.1, by omega⟩ =
        dist (wcX k hk m ε ⟨m - 1 - t.1, by omega⟩) (wcX k hk m ε ⟨m - 2 - t.1, by omega⟩) := by
    intro t; dsimp only [f, P, τ]; rw [fin_succ_mod_eq_succ (by omega),
      wcConfig_shortPerm_tail hk hmk hkm ε _ (by dsimp only; omega),
      wcConfig_shortPerm_tail hk hmk hkm ε _ (by dsimp only; omega)]
    congr 2 <;> (ext; dsimp only; omega)
  have hfend : f ⟨k + m, by omega⟩ = dist (wcX k hk m ε ⟨1, by omega⟩) wcS := by
    dsimp only [f, P, τ]; rw [fin_succ_mod_eq_zero (r := k + m) rfl,
      wcConfig_shortPerm_tail hk hmk hkm ε _ (by dsimp only; omega),
      wcConfig_shortPerm_zero hk hmk hkm ε _ rfl]
    congr 2; ext; dsimp only; omega
  rw [hdecomp, hf0, hf1, hfk1, hfend]
  simp_rw [hfi, hft]
  rw [sum_dist_wcY_succ hk hε0]
  have htri1 := dist_triangle wcS (wcQLeft k hk ε) (wcX k hk m ε ⟨0, by omega⟩)
  have htri2 := dist_triangle (wcX k hk m ε ⟨0, by omega⟩) (wcQLeft k hk ε)
    (wcY k ε ⟨0, by omega⟩)
  have htri3 := dist_triangle (wcY k ε ⟨k - 1, by omega⟩) (wcQRight k hk ε)
    (wcX k hk m ε ⟨m - 1, by omega⟩)
  have htri4 := dist_triangle (wcX k hk m ε ⟨1, by omega⟩) (wcQRight k hk ε) wcS
  rw [dist_comm (wcX k hk m ε ⟨0, by omega⟩) (wcQLeft k hk ε)] at htri2
  rw [dist_comm (wcY k ε ⟨k - 1, by omega⟩) (wcQRight k hk ε),
    dist_comm (wcQRight k hk ε) (wcX k hk m ε ⟨m - 1, by omega⟩)] at htri3
  rw [dist_comm (wcQRight k hk ε) wcS] at htri4
  have hql_sum := dist_wcS_wcQLeft_add_wcY0 hk hε0 hε1
  have hqr_sum := dist_wcS_wcQRight_add_wcYLast hk hε0 hε1
  have hqx0 := dist_wcQLeft_wcX_le hk m ε ⟨0, by omega⟩
  have hqxm := dist_wcX_wcQRight_le hk m ε ⟨m - 1, by omega⟩
  have hqx1 := dist_wcX_wcQRight_le hk m ε ⟨1, by omega⟩
  have hxchain := sum_dist_wcX_chain hk hm2 ε
  have hqq := dist_wcQLeft_wcQRight_le hk hε0 hε1
  have hy0 := dist_wcS_wcY0_le_sqrt_two hk hε0 hε1
  have hyL := dist_wcS_wcYLast_le_sqrt_two hk hε0 hε1
  have hsqrt5 : 5 * (ε ^ 2 / 4) ≤ Real.sqrt 2 * (ε / 2) := by
    have h54 : (5 : ℝ) / 4 ≤ Real.sqrt 2 := by
      have hsq : (5 / 4 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  linarith

private lemma wcConfig_short_length_le {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hmk : m ≤ k)
    (hkm : k ≤ m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ProbabilityTheory.cycleTourLength (wcConfig hk hmk hkm ε) (wcShortPerm hk hmk hkm) ≤
      2 * Real.sqrt 2 * (1 + ε / 2) := by
  by_cases h4 : k + m + 1 = 4
  · exact wcConfig_short_length_le_four hk hmk hkm h4 hε0 hε1
  · exact wcConfig_short_length_le_five hk hmk hkm (by omega) hε0 hε1

private lemma ratio_mul_ge_one_sub {M ε : ℝ} (hM : 0 ≤ M) (hε0 : 0 < ε) :
    (M / 2) * (1 - ε) ≤
      (M * (Real.sqrt 2 * (1 - ε / 2))) / (2 * Real.sqrt 2 * (1 + ε / 2)) := by
  rw [le_div_iff₀ (by positivity)]
  have hident : (M * (Real.sqrt 2 * (1 - ε / 2))) -
      (M / 2) * (1 - ε) * (2 * Real.sqrt 2 * (1 + ε / 2)) = M * Real.sqrt 2 * (ε ^ 2 / 2) := by ring
  have hnn : 0 ≤ M * Real.sqrt 2 * (ε ^ 2 / 2) := by positivity
  linarith

private lemma exists_wcConfig_witness {k m n : ℕ} (hk : 2 ≤ k) (hmk : m ≤ k)
    (hkm : k ≤ m + 1) (hn_eq : k + m + 1 = n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ EuclideanSpace.unitCube 2) ∧ Function.Injective x ∧
      0 < optimalTourLength x ∧ (k : ℝ) * (1 - ε) ≤ xOptApproxRatio x := by
  let e : Fin n ≃ Fin (k + m + 1) := finCongr hn_eq.symm
  let P := wcConfig hk hmk hkm ε
  let x : Fin n → EuclideanSpace ℝ (Fin 2) := P ∘ e
  have hn_succ : ∀ u : Fin n, e ⟨(u.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
      ⟨((e u).1 + 1) % (k + m + 1), Nat.mod_lt _ (by omega)⟩ := fun u ↦ by ext; simp [e, hn_eq]
  have hx_mem : ∀ i, x i ∈ EuclideanSpace.unitCube 2 := fun i ↦
    wcConfig_mem_unitCube hk hmk hkm hε0 hε1 (e i)
  have hx_inj : Function.Injective x := (wcConfig_injective hk hmk hkm hε0 hε1).comp e.injective
  have hopt_pos : 0 < optimalTourLength x := optimalTourLength_pos_of_injective (by omega) hx_inj
  let τ : Equiv.Perm (Fin n) := e.trans ((wcShortPerm hk hmk hkm).trans e.symm)
  have hτ_len : ProbabilityTheory.cycleTourLength x τ =
      ProbabilityTheory.cycleTourLength P (wcShortPerm hk hmk hkm) := by
    rw [ProbabilityTheory.cycleTourLength_def, ProbabilityTheory.cycleTourLength_def]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    simp only [x, τ, Function.comp_apply, Equiv.trans_apply, hn_succ, Equiv.apply_symm_apply]
  have hopt_ub : optimalTourLength x ≤ 2 * Real.sqrt 2 * (1 + ε / 2) :=
    (optimalTourLength_le_cycleTourLength x τ).trans
      (hτ_len.trans_le (wcConfig_short_length_le hk hmk hkm hε0 hε1))
  have hzig : isXOptLocalOptimum x 1 := by
    refine ⟨hx_inj, fun i j hij ↦ ?_⟩
    simp only [Equiv.Perm.one_apply]
    have hnc := (wcConfig_zigzag_isXOptLocalOptimum hk hmk hkm hε0 hε1).2 (e i) (e j)
      (e.injective.ne hij)
    simp only [Equiv.Perm.one_apply] at hnc
    simpa only [x, Function.comp_apply, hn_succ] using hnc
  have hzig_len : (2 * (k : ℝ)) * (Real.sqrt 2 * (1 - ε / 2)) ≤
      ProbabilityTheory.cycleTourLength x 1 := by
    have h1 : ProbabilityTheory.cycleTourLength x 1 = ProbabilityTheory.cycleTourLength P 1 := by
      rw [ProbabilityTheory.cycleTourLength_def, ProbabilityTheory.cycleTourLength_def]
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      simp only [x, Equiv.Perm.one_apply, Function.comp_apply, hn_succ]
    rw [h1]
    exact wcConfig_zigzag_length_ge hk hmk hkm hε0 hε1
  refine ⟨x, hx_mem, hx_inj, hopt_pos, ?_⟩
  have hrat := (ratio_mul_ge_one_sub (M := 2 * (k : ℝ)) (by positivity) hε0).trans
    (xOptApproxRatio_ge_of_witness hopt_pos hopt_ub hzig hzig_len)
  rwa [show ((2 * (k : ℝ)) / 2) = (k : ℝ) by ring] at hrat

end ShortTourAndWitness

/-! ### 5. Main worst-case theorems (even and odd n) -/

section WorstCaseTheorems

/-- **Worst-case $\Omega(n)$ approximation ratio lower bound (even $n$)**: for every even
`n ≥ 4` and every `0 < ε ≤ 1 / 2`, there exists an injective configuration `x` of `n` points in
`[0, 1]^2` with `0 < optimalTourLength x` and `xOptApproxRatio x ≥ (n / 2) * (1 - ε)`. -/
theorem theorem_worstcase {n : ℕ} (heven : Even n) (hn : 4 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ EuclideanSpace.unitCube 2) ∧
      Function.Injective x ∧
      0 < optimalTourLength x ∧
      ((n : ℝ) / 2) * (1 - ε) ≤ xOptApproxRatio x := by
  obtain ⟨k, hk_eq⟩ := heven
  obtain ⟨x, hx_mem, hx_inj, hopt_pos, hrat⟩ :=
    exists_wcConfig_witness (k := k) (m := k - 1) (n := n)
      (by omega) (by omega) (by omega) (by omega) hε0 hε1
  have hn_cast : (n : ℝ) / 2 = (k : ℝ) := by
    have h1 : (n : ℝ) = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk_eq
    linarith
  exact ⟨x, hx_mem, hx_inj, hopt_pos, hn_cast ▸ hrat⟩

/-- **Worst-case $\Omega(n)$ approximation ratio lower bound (odd $n$)**: for every odd
`n ≥ 3` and every `0 < ε ≤ 1 / 2`, there exists an injective configuration `x` of `n` points in
`[0, 1]^2` with `0 < optimalTourLength x` and `xOptApproxRatio x ≥ ((n - 1) / 2) * (1 - ε)`. -/
theorem remark_worstcase_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ EuclideanSpace.unitCube 2) ∧
      Function.Injective x ∧
      0 < optimalTourLength x ∧
      ((n - 1 : ℝ) / 2) * (1 - ε) ≤ xOptApproxRatio x := by
  by_cases hn3 : n = 3
  · subst hn3
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2)
      | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
      | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0]
      | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1]
    have hx_mem : ∀ i : Fin 3, x i ∈ EuclideanSpace.unitCube 2 := by
      intro i; rw [EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two]
      fin_cases i <;> simp [x]
    have hx_inj : Function.Injective x := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hij
      interval_cases i <;> interval_cases j <;> simp [x] at h0 h1 ⊢
    have hopt_pos : 0 < optimalTourLength x := optimalTourLength_pos_of_injective le_rfl hx_inj
    have hnc_tri : ∀ {a b c : EuclideanSpace ℝ (Fin 2)},
        EuclideanGeometry.planarCross (a - b) (c - b) ≠ 0 →
        EuclideanGeometry.SegmentsNoncrossing a b b c := fun {a b c} hcr ↦
      (EuclideanGeometry.segmentsNoncrossing_of_not_collinear_shared
        ((EuclideanGeometry.planarCross_ne_zero_iff_not_collinear b a c).mp hcr)).2.swap_left
    have hlt : ∀ {i j : Fin 3}, i < j →
        EuclideanGeometry.SegmentsNoncrossing (x i)
          (x ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩)
          (x j) (x ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Fin.lt_def] at hij
      interval_cases i <;> interval_cases j <;> try omega
      · exact hnc_tri (by simp [EuclideanGeometry.planarCross_def, x])
      · rw [fin_succ_mod_eq_zero (r := 2) rfl]
        exact (hnc_tri (by simp [EuclideanGeometry.planarCross_def, x])).symm
      · rw [fin_succ_mod_eq_zero (r := 2) rfl]
        exact hnc_tri (by simp [EuclideanGeometry.planarCross_def, x])
    have htour : isXOptLocalOptimum x 1 := by
      refine ⟨hx_inj, fun i j hij ↦ ?_⟩
      simp only [Equiv.Perm.one_apply]
      rcases lt_trichotomy i j with h1 | rfl | h2
      · exact hlt h1
      · exact absurd rfl hij
      · exact (hlt h2).symm
    refine ⟨x, hx_mem, hx_inj, hopt_pos, ?_⟩
    exact (show (((3 : ℕ) : ℝ) - 1) / 2 * (1 - ε) ≤ 1 by linarith).trans
      (one_le_xOptApproxRatio hopt_pos htour)
  · obtain ⟨k, hk_eq⟩ := hodd
    obtain ⟨x, hx_mem, hx_inj, hopt_pos, hrat⟩ :=
      exists_wcConfig_witness (k := k) (m := k) (n := n)
        (by omega) le_rfl (by omega) (by omega) hε0 hε1
    have hn_cast : ((n : ℝ) - 1) / 2 = (k : ℝ) := by
      have h1 : (n : ℝ) = (k : ℝ) + (k : ℝ) + 1 := by push_cast [hk_eq]; ring
      linarith
    exact ⟨x, hx_mem, hx_inj, hopt_pos, hn_cast ▸ hrat⟩

end WorstCaseTheorems

/-! ### 6. Metric TSP n / 2 approximation ratio upper bound -/

section MetricTSPUpperBound

/-- The Euclidean (or pseudometric) length of a closed cyclic tour on an arbitrary finite vertex
type `V` induced by a vertex permutation `σ : Equiv.Perm V` via `(Fintype.equivFin V).symm`. -/
noncomputable def cycleTourLengthGeneric {V α : Type*} [Fintype V] [PseudoMetricSpace α]
    (x : V → α) (σ : Equiv.Perm V) : ℝ :=
  ProbabilityTheory.cycleTourLength (x ∘ (Fintype.equivFin V).symm)
    ((Fintype.equivFin V).symm.trans (σ.trans (Fintype.equivFin V)))

/-- Definitional unfolding of `cycleTourLengthGeneric`. -/
theorem cycleTourLengthGeneric_def {V α : Type*} [Fintype V] [PseudoMetricSpace α]
    (x : V → α) (σ : Equiv.Perm V) :
    cycleTourLengthGeneric x σ =
      ProbabilityTheory.cycleTourLength (x ∘ (Fintype.equivFin V).symm)
        ((Fintype.equivFin V).symm.trans (σ.trans (Fintype.equivFin V))) :=
  rfl

/-- The maximum pairwise distance `max_{u, v ∈ V} dist (x u) (x v)` of a finite point
configuration `x : V → α` with `3 ≤ Fintype.card V`. -/
noncomputable def maxPairwiseDist {V α : Type*} [Fintype V] [PseudoMetricSpace α]
    (hcard : 3 ≤ Fintype.card V) (x : V → α) : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr
      ⟨((Fintype.equivFin V).symm ⟨0, by omega⟩, (Fintype.equivFin V).symm ⟨0, by omega⟩)⟩)
    (fun p : V × V ↦ dist (x p.1) (x p.2))

/-- Definitional unfolding of `maxPairwiseDist`. -/
theorem maxPairwiseDist_def {V α : Type*} [Fintype V] [PseudoMetricSpace α]
    (hcard : 3 ≤ Fintype.card V) (x : V → α) :
    maxPairwiseDist hcard x =
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr
          ⟨((Fintype.equivFin V).symm ⟨0, by omega⟩,
            (Fintype.equivFin V).symm ⟨0, by omega⟩)⟩)
        (fun p : V × V ↦ dist (x p.1) (x p.2)) :=
  rfl

private lemma dist_le_sum_chain {n : ℕ} {α : Type*} [PseudoMetricSpace α]
    (y : Fin n → α) (a d : ℕ) (had : a + d < n) :
    dist (y ⟨a, by omega⟩) (y ⟨a + d, had⟩) ≤
      ∑ t : Fin d, dist (y ⟨a + t.1, by omega⟩) (y ⟨a + t.1 + 1, by omega⟩) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have htri := dist_triangle (y ⟨a, by omega⟩) (y ⟨a + d, by omega⟩)
      (y ⟨a + d + 1, by omega⟩)
    have hih := ih (by omega)
    have heq : (⟨a + (d + 1), had⟩ : Fin n) = ⟨a + d + 1, by omega⟩ := by
      ext; dsimp only; omega
    rw [heq]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

private lemma two_mul_dist_le_cycleTourLength_one {n : ℕ} (hn : 3 ≤ n) {α : Type*}
    [PseudoMetricSpace α] (y : Fin n → α) (i₀ j₀ : Fin n) :
    2 * dist (y i₀) (y j₀) ≤ ProbabilityTheory.cycleTourLength y 1 := by
  have hlt_case : ∀ {u v : Fin n}, u < v →
      2 * dist (y u) (y v) ≤ ProbabilityTheory.cycleTourLength y 1 := by
    intro u v huv
    let f : Fin n → ℝ := fun r ↦ dist (y r) (y ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
    rw [ProbabilityTheory.cycleTourLength_def]
    simp only [Equiv.Perm.one_apply]
    have hcard : n = u.1 + (v.1 - u.1) + (n - 1 - v.1) + 1 := by omega
    have hdecomp : (∑ r : Fin n, f r) =
        (∑ t : Fin u.1, f ⟨t.1, by omega⟩) +
        (∑ t : Fin (v.1 - u.1), f ⟨u.1 + t.1, by omega⟩) +
        (∑ t : Fin (n - 1 - v.1), f ⟨v.1 + t.1, by omega⟩) +
        f ⟨n - 1, by omega⟩ := by
      rw [Fintype.sum_equiv (finCongr hcard) f (fun i ↦ f ((finCongr hcard).symm i))
        (fun i ↦ by simp), Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
      have hce : ∀ {a : Fin (u.1 + (v.1 - u.1) + (n - 1 - v.1) + 1)} {b : ℕ} (hb : b < n),
          a.1 = b → f ((finCongr hcard).symm a) = f ⟨b, hb⟩ :=
        fun hb h ↦ congrArg f (Fin.ext (by simp [h]))
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun t _ ↦ hce (by omega) (by simp))
        (Finset.sum_congr rfl fun t _ ↦ hce (by omega) (by simp)))
        (Finset.sum_congr rfl fun t _ ↦ hce (by omega) (by simp; omega)))
        (hce (by omega) (by simp; omega))
    have hmod_step : ∀ {r : ℕ} (hr : r < n - 1),
        f ⟨r, by omega⟩ = dist (y ⟨r, by omega⟩) (y ⟨r + 1, by omega⟩) := fun hr ↦ by
      dsimp only [f]; rw [fin_succ_mod_eq_succ (by omega)]
    have hs1 : dist (y ⟨0, by omega⟩) (y u) ≤ ∑ t : Fin u.1, f ⟨t.1, by omega⟩ := by
      have heq : (∑ t : Fin u.1, f ⟨t.1, by omega⟩) =
          ∑ t : Fin u.1, dist (y ⟨0 + t.1, by omega⟩) (y ⟨0 + t.1 + 1, by omega⟩) :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [hmod_step (by omega)]; congr 2 <;> (ext; dsimp only; omega)
      rw [heq]
      have hu0 : (⟨0 + u.1, by omega⟩ : Fin n) = u := by ext; dsimp only; omega
      exact (dist_le_sum_chain y 0 u.1 (by omega)).trans_eq' (by congr 2)
    have hs2 : dist (y u) (y v) ≤ ∑ t : Fin (v.1 - u.1), f ⟨u.1 + t.1, by omega⟩ := by
      rw [Finset.sum_congr rfl fun t _ ↦ hmod_step (r := u.1 + t.1) (by omega)]
      have hch := dist_le_sum_chain y u.1 (v.1 - u.1) (by omega)
      have hv_eq : (⟨u.1 + (v.1 - u.1), by omega⟩ : Fin n) = v := by ext; dsimp only; omega
      rwa [hv_eq] at hch
    have hs3 : dist (y v) (y ⟨n - 1, by omega⟩) ≤
        ∑ t : Fin (n - 1 - v.1), f ⟨v.1 + t.1, by omega⟩ := by
      rw [Finset.sum_congr rfl fun t _ ↦ hmod_step (r := v.1 + t.1) (by omega)]
      have hch := dist_le_sum_chain y v.1 (n - 1 - v.1) (by omega)
      have hn_eq : (⟨v.1 + (n - 1 - v.1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; dsimp only; omega
      rwa [hn_eq] at hch
    have hlast : f ⟨n - 1, by omega⟩ = dist (y ⟨n - 1, by omega⟩) (y ⟨0, by omega⟩) := by
      dsimp only [f]; rw [fin_succ_mod_eq_zero (r := n - 1) (by omega)]
    have htri := dist_triangle4 (y v) (y ⟨n - 1, by omega⟩) (y ⟨0, by omega⟩) (y u)
    rw [dist_comm (y v) (y u)] at htri
    change 2 * dist (y u) (y v) ≤ ∑ r : Fin n, f r
    rw [hdecomp, hlast]
    linarith
  rcases lt_trichotomy i₀ j₀ with hlt | rfl | hgt
  · exact hlt_case hlt
  · rw [dist_self, mul_zero]; exact ProbabilityTheory.cycleTourLength_nonneg y 1
  · rw [dist_comm]; exact hlt_case hgt

/-- In any finite pseudometric space with `3 ≤ Fintype.card V`, every closed tour has length
at least twice the maximum pairwise distance `maxPairwiseDist hcard x`. -/
theorem two_mul_maxPairwiseDist_le_cycleTourLengthGeneric {V α : Type*} [Fintype V]
    [PseudoMetricSpace α] (hcard : 3 ≤ Fintype.card V) (x : V → α) (τ : Equiv.Perm V) :
    2 * maxPairwiseDist hcard x ≤ cycleTourLengthGeneric x τ := by
  rw [maxPairwiseDist_def, cycleTourLengthGeneric_def]
  let hne : (Finset.univ : Finset (V × V)).Nonempty :=
    Finset.univ_nonempty_iff.mpr
      ⟨((Fintype.equivFin V).symm ⟨0, by omega⟩, (Fintype.equivFin V).symm ⟨0, by omega⟩)⟩
  obtain ⟨⟨u, v⟩, _, huv⟩ :=
    Finset.exists_mem_eq_sup' hne (fun p : V × V ↦ dist (x p.1) (x p.2))
  rw [huv]
  let y : Fin (Fintype.card V) → α := fun i ↦ x (τ ((Fintype.equivFin V).symm i))
  have hy_eq : ProbabilityTheory.cycleTourLength (x ∘ (Fintype.equivFin V).symm)
        ((Fintype.equivFin V).symm.trans (τ.trans (Fintype.equivFin V))) =
      ProbabilityTheory.cycleTourLength y 1 := by
    rw [ProbabilityTheory.cycleTourLength_def, ProbabilityTheory.cycleTourLength_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [y]
  rw [hy_eq]
  let i₀ : Fin (Fintype.card V) := (Fintype.equivFin V) (τ⁻¹ u)
  let j₀ : Fin (Fintype.card V) := (Fintype.equivFin V) (τ⁻¹ v)
  have hyi : y i₀ = x u := by simp [y, i₀]
  have hyj : y j₀ = x v := by simp [y, j₀]
  rw [← hyi, ← hyj]
  exact two_mul_dist_le_cycleTourLength_one hcard y i₀ j₀

/-- In any finite pseudometric space with `3 ≤ Fintype.card V`, every closed tour has length
at most `Fintype.card V * maxPairwiseDist hcard x`. -/
theorem cycleTourLengthGeneric_le_card_mul_maxPairwiseDist {V α : Type*} [Fintype V]
    [PseudoMetricSpace α] (hcard : 3 ≤ Fintype.card V) (x : V → α) (σ : Equiv.Perm V) :
    cycleTourLengthGeneric x σ ≤ (Fintype.card V : ℝ) * maxPairwiseDist hcard x := by
  rw [cycleTourLengthGeneric_def, ProbabilityTheory.cycleTourLength_def, maxPairwiseDist_def]
  refine (Finset.sum_le_sum fun _ _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact Finset.le_sup' (fun p : V × V ↦ dist (x p.1) (x p.2)) (Finset.mem_univ (_, _))

/-- **Metric TSP `n / 2` approximation ratio upper bound**: for any finite pseudometric instance
`x : V → α` with `3 ≤ Fintype.card V` and any two tours `σ, τ : Equiv.Perm V` with
`0 < cycleTourLengthGeneric x τ`, the ratio of their lengths is at most `Fintype.card V / 2`. -/
theorem metric_tsp_tour_ratio_le_half_card {V α : Type*} [Fintype V] [PseudoMetricSpace α]
    (hcard : 3 ≤ Fintype.card V) (x : V → α) (σ τ : Equiv.Perm V)
    (hτ : 0 < cycleTourLengthGeneric x τ) :
    cycleTourLengthGeneric x σ / cycleTourLengthGeneric x τ ≤ (Fintype.card V : ℝ) / 2 := by
  have h1 := cycleTourLengthGeneric_le_card_mul_maxPairwiseDist hcard x σ
  have h2 := two_mul_maxPairwiseDist_le_cycleTourLengthGeneric hcard x τ
  rw [div_le_div_iff₀ hτ two_pos]
  nlinarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _]

/-- On any `n`-point planar configuration (`3 ≤ n`) with strictly positive optimal tour length,
the X-opt approximation ratio is at most `n / 2`. -/
theorem xOptApproxRatio_le_half_card {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hopt : 0 < optimalTourLength x) :
    xOptApproxRatio x ≤ (n : ℝ) / 2 := by
  have hcard : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n := (Fintype.equivFin (Fin n)).symm
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let φ : Equiv.Perm (Fin n) := e₀.symm.trans c
  let D := maxPairwiseDist hcard x
  have hcycle_eq : ∀ π : Equiv.Perm (Fin n),
      ProbabilityTheory.cycleTourLength x π = cycleTourLengthGeneric x (π * φ) := by
    intro π
    rw [cycleTourLengthGeneric_def, ProbabilityTheory.cycleTourLength_def,
      ProbabilityTheory.cycleTourLength_def]
    refine Fintype.sum_equiv c.symm _ _ fun i ↦ ?_
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.Perm.mul_apply, φ, e₀]
    have hci : c (c.symm i) = i := c.apply_symm_apply i
    have hnext : c ⟨((c.symm i).1 + 1) % Fintype.card (Fin n), Nat.mod_lt _ (by omega)⟩ =
        ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by ext; simp [c]
    simp only [Equiv.symm_apply_apply, hci, hnext]
  have h2D : 2 * D ≤ optimalTourLength x := by
    obtain ⟨π, hπ⟩ := ProbabilityTheory.exists_perm_euclideanTourLength_eq x
    rw [optimalTourLength_def, ← hπ, hcycle_eq π]
    exact two_mul_maxPairwiseDist_le_cycleTourLengthGeneric hcard x _
  have hnD : worstXOptLength x ≤ (n : ℝ) * D := by
    rw [worstXOptLength_def, EuclideanGeometry.worstNoncrossingTourLength_def]
    rcases Set.eq_empty_or_nonempty {σ | EuclideanGeometry.IsNoncrossingTour x σ} with
      hemp | ⟨σ₀, hσ₀⟩
    · rw [hemp, Set.image_empty, Real.sSup_empty]
      have hD_nn : 0 ≤ D := le_trans dist_nonneg (by
        dsimp only [D]; rw [maxPairwiseDist_def]
        exact Finset.le_sup' (fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2))
          (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩)))
      positivity
    · refine csSup_le (Set.Nonempty.image _ ⟨σ₀, hσ₀⟩) ?_
      rintro _ ⟨σ, _, rfl⟩
      rw [hcycle_eq σ]
      simpa using cycleTourLengthGeneric_le_card_mul_maxPairwiseDist hcard x (σ * φ)
  rw [xOptApproxRatio_def, div_le_div_iff₀ hopt two_pos]
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

end MetricTSPUpperBound

end Papers.arxiv_2302_11264
