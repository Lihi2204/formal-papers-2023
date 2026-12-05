module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "Refined
   Bohr inequality for functions in $\mathbb{C}^n$ and in complex Banach spaces",
   arXiv:2303.08855, https://arxiv.org/abs/2303.08855. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2303_08855.AnalyticSlices
public import Papers.arxiv_2303_08855.PolynomialRoots

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy

/-!
# Unit-Disk Lacunary Refined Bohr Inequality and Unrefined Polydisk Bohr Bounds

This module formalizes, under standard Lean axioms, the one-dimensional lacunary refined Bohr
inequality and the unrefined Bohr inequalities for holomorphic mappings on the open unit polydisk
$\mathbb{D}^n \subset \mathbb{C}^n$ (`Metric.ball (0 : Fin n → ℂ) 1` with Mathlib's supremum norm)
from Sabir Ahammed and Molla Basir Ahamed (`arXiv:2303.08855v1`), together with sharpness of the
Kayumov–Ponnusamy polydisk radius and polydisk slice helpers.

## Main declarations

- **Unit-disk lacunary refined Bohr inequality**:
  - `Papers.arxiv_2303_08855.unitDisk_lacunary_refined_bohr_full_le`,
    `Papers.arxiv_2303_08855.unitDisk_lacunary_refined_bohr_le`: the full-sum and printed
    lacunary refined Bohr bounds on `Metric.ball (0 : ℂ) 1`, together with the lower bound
    `(1 / (2 + ‖a_m‖)) ^ (1 / (p : ℝ)) ≤ refinedLacunaryRadius p m ‖a_m‖`.
- **Unrefined polydisk Bohr inequalities**:
  - `Papers.arxiv_2303_08855.polydisk_gap_bohr_le`: unconditional norm-type gap Bohr inequality on
    $\mathbb{D}^n$ up to `bohrPolyRadius N m` for all $n \ge 1$ and $N \ge m + 1$.
  - `Papers.arxiv_2303_08855.polydisk_coord_gap_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_monomial_gap_bohr_le`: coordinatewise, coordinate-dominated,
    and full-polydisk monomial-leading gap Bohr bounds.
  - `Papers.arxiv_2303_08855.polydisk_ap_coord_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_ap_dominated_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_ap_radius_sharp`: coordinatewise and coordinate-dominated
    arithmetic-progression Bohr bounds up to `kpLacunaryRadius k m`, and sharpness on
    `Fin n → ℂ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.08855v1`):
- `\label{Thmm-2.1}` (lines 264–274): `unitDisk_lacunary_refined_bohr_full_le`,
  `unitDisk_lacunary_refined_bohr_le`.
- `\label{Thm-2.1}` (lines 318–324): `polydisk_coord_gap_bohr_le`,
  `polydisk_monomial_gap_bohr_le`.
- `\label{Thm-2.2}` (lines 325–331): `polydisk_gap_bohr_le`.
- `\label{Thm-2.3}` (lines 337–347): `polydisk_ap_coord_bohr_le`,
  `polydisk_ap_dominated_bohr_le`, `polydisk_ap_radius_sharp`.

## Formalization notes

- **Boundedness of off-maximal coordinates**: In `\label{Thm-2.1}`, bounding only a single
  coordinate $f_j$ attaining $|z_j| = \|z\|$ leaves the remaining coordinates $f_l$ ($l \ne j$)
  unconstrained; `polydisk_coord_gap_bohr_le` and `polydisk_monomial_gap_bohr_le` record both the
  coordinatewise bound and the coordinate-dominated polydisk bound.
- **Norm-sum commutation for $n \ge 2$**: In `\label{Thm-2.3}`, passing from coordinatewise slice
  bounds to $\sum_s \|D^s f(0)(z^s) / s!\|$ requires a single coordinate dominating the higher
  Taylor terms at $z$ (`polydisk_ap_dominated_bohr_le`), whereas `\label{Thm-2.2}` holds
  unconditionally (`polydisk_gap_bohr_le`) via Wiener's uniform coefficient bound.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2303_08855

/-! ### 1. Unit-Disk Lacunary Refined Bohr Inequality -/

section UnitDiskLacunary

/-- Schur membership, Taylor coefficients, and initial bound `‖c 0‖ ≤ 1` for the reduced
arithmetic-progression series `apReducedSeries c` of a unit-disk bounded lacunary function. -/
theorem norm_ap_initial_le_one {p m : ℕ} (hp : 1 ≤ p) {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun s : ℕ ↦ c s * z ^ (s * p + m)) (f z)) :
    Complex.IsDiskSchur (apReducedSeries c) ∧
      (∀ s : ℕ, Complex.taylorCoeffZero (apReducedSeries c) s = c s) ∧
      ‖c 0‖ ≤ 1 := by
  have hg : Complex.IsDiskSchur (apReducedSeries c) :=
    isDiskSchur_apReducedSeries hp hmaps hsum
  have htc : ∀ s : ℕ, Complex.taylorCoeffZero (apReducedSeries c) s = c s := fun s ↦
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hμ ↦ hasSum_apReducedSeries hp hsum hμ) s
  have hc0_eq : apReducedSeries c 0 = c 0 := by
    rw [apReducedSeries_apply, tsum_eq_single 0]
    · simp
    · intro s hs
      rw [zero_pow hs, mul_zero]
  have hc0_le : ‖c 0‖ ≤ 1 := hc0_eq ▸ hg.norm_le_one (mem_ball_self one_pos)
  exact ⟨hg, htc, hc0_le⟩

/-- **Full-sum one-dimensional lacunary refined Bohr inequality**: if `1 ≤ p`, `f : ℂ → ℂ` maps
`Metric.ball (0 : ℂ) 1` into itself, and `f z` expands on `Metric.ball (0 : ℂ) 1` in the
arithmetic progression `p * n + m`, then for every `r ∈ [0, 1)` with
`r ≤ refinedLacunaryRadius p m ‖f^{(m)}(0) / m!‖`, the full refined lacunary Bohr sum (retaining
both the `m`-th linear term and the `p + m` quadratic term) is at most `1`. -/
theorem unitDisk_lacunary_refined_bohr_full_le {p m : ℕ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦
        (iteratedDeriv (p * n + m) f 0 / ((p * n + m).factorial : ℂ)) * z ^ (p * n + m)) (f z))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hr_le : r ≤ refinedLacunaryRadius p m ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖) :
    ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * r ^ m +
      (∑' n : ℕ,
        ‖iteratedDeriv (p * (n + 1) + m) f 0 / ((p * (n + 1) + m).factorial : ℂ)‖ *
          r ^ (p * (n + 1) + m)) +
      (1 / (1 + ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖) + r ^ p / (1 - r ^ p)) *
        (∑' n : ℕ,
          ‖iteratedDeriv (p * (n + 1) + m) f 0 / ((p * (n + 1) + m).factorial : ℂ)‖ ^ 2 *
            r ^ (2 * p * (n + 1) + m)) ≤ 1 := by
  let c : ℕ → ℂ := fun s ↦ iteratedDeriv (s * p + m) f 0 / ((s * p + m).factorial : ℂ)
  have hmaps_cl : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    hmaps.mono_right ball_subset_closedBall
  have hsum' : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun s : ℕ ↦ c s * z ^ (s * p + m)) (f z) :=
    fun z hz ↦ (hsum z hz).congr_fun fun s ↦ by
      dsimp only [c]
      rw [mul_comm s p]
  obtain ⟨-, -, hc0_le⟩ := norm_ap_initial_le_one hp hmaps_cl hsum'
  have hc0 : c 0 = iteratedDeriv m f 0 / (m.factorial : ℂ) := by simp [c]
  have hap := apLacunary_refined_bohr_le hp hmaps_cl hsum' hr
  have hmaj := refinedLacunaryMajorant_le_one (k := p) (m := m) hp (norm_nonneg (c 0)) hc0_le
    hr.1 (hc0.symm ▸ hr_le)
  have hle := hap.trans hmaj
  have hlin_eq : (∑' s : ℕ, ‖c (s + 1)‖ * r ^ ((s + 1) * p + m)) =
      ∑' n : ℕ, ‖iteratedDeriv (p * (n + 1) + m) f 0 / ((p * (n + 1) + m).factorial : ℂ)‖ *
        r ^ (p * (n + 1) + m) := by
    congr 1 with n
    dsimp only [c]
    rw [mul_comm (n + 1) p]
  have hsq_eq : (∑' s : ℕ, ‖c (s + 1)‖ ^ 2 * r ^ (2 * (s + 1) * p + m)) =
      ∑' n : ℕ, ‖iteratedDeriv (p * (n + 1) + m) f 0 / ((p * (n + 1) + m).factorial : ℂ)‖ ^ 2 *
        r ^ (2 * p * (n + 1) + m) := by
    congr 1 with n
    dsimp only [c]
    rw [mul_comm (n + 1) p, show 2 * (n + 1) * p = 2 * p * (n + 1) by ring]
  rwa [hc0, hlin_eq, hsq_eq] at hle

/-- **One-dimensional lacunary refined Bohr inequality and explicit root lower bound**: for
`1 ≤ p` and `f : ℂ → ℂ` mapping `Metric.ball (0 : ℂ) 1` into itself with lacunary series
`∑' n, a_{p n + m} z^{p n + m}`, the tail sum starting at `n = 1` plus the quadratic sum starting
at `n = 2` is at most `1` for all `r ∈ [0, 1)` with `r ≤ refinedLacunaryRadius p m ‖a_m‖`, and the
radius satisfies `(1 / (2 + ‖a_m‖)) ^ (1 / (p : ℝ)) ≤ refinedLacunaryRadius p m ‖a_m‖`. -/
theorem unitDisk_lacunary_refined_bohr_le {p m : ℕ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦
        (iteratedDeriv (p * n + m) f 0 / ((p * n + m).factorial : ℂ)) * z ^ (p * n + m)) (f z)) :
    (∀ r ∈ Set.Ico (0 : ℝ) 1,
      r ≤ refinedLacunaryRadius p m ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ →
        (∑' n : ℕ,
          ‖iteratedDeriv (p * (n + 1) + m) f 0 / ((p * (n + 1) + m).factorial : ℂ)‖ *
            r ^ (p * (n + 1) + m)) +
        (1 / (1 + ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖) + r ^ p / (1 - r ^ p)) *
          (∑' n : ℕ,
            ‖iteratedDeriv (p * (n + 2) + m) f 0 / ((p * (n + 2) + m).factorial : ℂ)‖ ^ 2 *
              r ^ (2 * p * (n + 2) + m)) ≤ 1) ∧
      (1 / (2 + ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖)) ^ (1 / (p : ℝ)) ≤
        refinedLacunaryRadius p m ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ := by
  let c : ℕ → ℂ := fun s ↦ iteratedDeriv (s * p + m) f 0 / ((s * p + m).factorial : ℂ)
  have hmaps_cl : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    hmaps.mono_right ball_subset_closedBall
  have hsum' : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun s : ℕ ↦ c s * z ^ (s * p + m)) (f z) :=
    fun z hz ↦ (hsum z hz).congr_fun fun s ↦ by
      dsimp only [c]
      rw [mul_comm s p]
  obtain ⟨hg, htc, hc0_le⟩ := norm_ap_initial_le_one hp hmaps_cl hsum'
  have hc0 : c 0 = iteratedDeriv m f 0 / (m.factorial : ℂ) := by simp [c]
  refine ⟨fun r hr hr_le ↦ ?_,
    rpow_inv_two_add_le_refinedLacunaryRadius hp (norm_nonneg _) (hc0 ▸ hc0_le)⟩
  have hfull := unitDisk_lacunary_refined_bohr_full_le hp hmaps hsum hr hr_le
  have hrp : r ^ p ∈ Set.Ico (0 : ℝ) 1 := ⟨pow_nonneg hr.1 p, pow_lt_one₀ hr.1 hr.2 (by omega)⟩
  have hsumm_g := hg.summable_norm_taylorCoeffZero_add_sq_mul_pow hrp 1
  have hsumm_u : Summable fun n : ℕ ↦
      ‖iteratedDeriv (p * (n + 1) + m) f 0 / ((p * (n + 1) + m).factorial : ℂ)‖ ^ 2 *
        r ^ (2 * p * (n + 1) + m) := by
    refine (hsumm_g.mul_left (r ^ m)).congr fun n ↦ ?_
    rw [htc (n + 1)]
    dsimp only [c]
    rw [mul_comm (n + 1) p, ← pow_mul, show p * (2 * (n + 1)) = 2 * p * (n + 1) by ring,
      mul_left_comm (r ^ m), ← pow_add, add_comm m]
  have htail_le :
      (∑' n : ℕ,
        ‖iteratedDeriv (p * (n + 2) + m) f 0 / ((p * (n + 2) + m).factorial : ℂ)‖ ^ 2 *
          r ^ (2 * p * (n + 2) + m)) ≤
      ∑' n : ℕ,
        ‖iteratedDeriv (p * (n + 1) + m) f 0 / ((p * (n + 1) + m).factorial : ℂ)‖ ^ 2 *
          r ^ (2 * p * (n + 1) + m) := by
    rw [hsumm_u.tsum_eq_zero_add]
    have h0_nn : 0 ≤ ‖iteratedDeriv (p * (0 + 1) + m) f 0 /
        ((p * (0 + 1) + m).factorial : ℂ)‖ ^ 2 * r ^ (2 * p * (0 + 1) + m) :=
      mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)
    linarith
  have hw_nn : 0 ≤ 1 / (1 + ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖) +
      r ^ p / (1 - r ^ p) :=
    add_nonneg (div_nonneg zero_le_one (by positivity))
      (div_nonneg (pow_nonneg hr.1 p) (sub_pos.mpr hrp.2).le)
  have h0_term : 0 ≤ ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * r ^ m :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 m)
  linarith [mul_le_mul_of_nonneg_left htail_le hw_nn, hfull, h0_term]

end UnitDiskLacunary

/-! ### 2. Unrefined Polydisk Bohr Inequalities -/

section PolydiskHelpers

/-- Unit-direction decomposition `z = ‖z‖ • z₀` with `‖z₀‖ = 1` for a nonzero vector `z` in a
complex normed space. -/
theorem unit_ray_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
    (hz0 : z ≠ 0) :
    ∃ z₀ : E, z₀ = ((‖z‖ : ℝ) : ℂ)⁻¹ • z ∧ ‖z₀‖ = 1 ∧ z = (‖z‖ : ℂ) • z₀ ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ • z₀ ∈ Metric.ball (0 : E) 1) := by
  let z₀ : E := ((‖z‖ : ℝ) : ℂ)⁻¹ • z
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hrc_ne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hz₀_norm : ‖z₀‖ = 1 := by
    dsimp only [z₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      inv_mul_cancel₀ hr_pos.ne']
  have hz_eq : z = (‖z‖ : ℂ) • z₀ := by
    dsimp only [z₀]
    rw [smul_smul, mul_inv_cancel₀ hrc_ne, one_smul]
  refine ⟨z₀, rfl, hz₀_norm, hz_eq, fun ζ hζ ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_smul, hz₀_norm, mul_one]
  exact mem_ball_zero_iff.mp hζ

/-- Homogeneous scaling of the `l`-th coordinate of `homogTaylorTerm f s ((r : ℂ) • z₀)`. -/
theorem norm_coord_taylor_smul {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z₀ : Fin n → ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (s : ℕ) (l : Fin n) :
    ‖homogTaylorTerm f s ((r : ℂ) • z₀) l‖ =
      r ^ s * ‖homogTaylorTerm (fun w ↦ f w l) s z₀‖ := by
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  rw [homogTaylorTerm_smul, Pi.smul_apply, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr0, homogTaylorTerm_pi_apply isOpen_ball h0 hf s z₀ l]

/-- One-dimensional gap power series along the slice `ζ ↦ f (ζ • z₀) l` induced by a polydisk gap
expansion. -/
theorem hasSum_coord_gap_slice {n m N : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + N) w) (f w - homogTaylorTerm f m w))
    {z₀ : Fin n → ℂ} (hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ • z₀ ∈ Metric.ball (0 : Fin n → ℂ) 1)
    (l : Fin n) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun j : ℕ ↦ homogTaylorTerm (fun w ↦ f w l) (j + N) z₀ * ζ ^ (j + N))
      (f (ζ • z₀) l - homogTaylorTerm (fun w ↦ f w l) m z₀ * ζ ^ m) := by
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  let πl : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj l
  have hp := πl.hasSum (hsum (ζ • z₀) (hmem ζ hζ))
  simp only [πl, ContinuousLinearMap.proj_apply, Pi.sub_apply] at hp
  rw [homogTaylorTerm_smul, Pi.smul_apply, smul_eq_mul,
    homogTaylorTerm_pi_apply isOpen_ball h0 hf m z₀ l, mul_comm (ζ ^ m)] at hp
  exact hp.congr_fun fun j ↦ by
    rw [homogTaylorTerm_smul, Pi.smul_apply, smul_eq_mul,
      homogTaylorTerm_pi_apply isOpen_ball h0 hf (j + N) z₀ l, mul_comm (ζ ^ (j + N))]

/-- One-dimensional arithmetic-progression power series along the slice `ζ ↦ f (ζ • z₀) l`. -/
theorem hasSum_coord_ap_slice {n m k : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {z₀ : Fin n → ℂ} (hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ • z₀ ∈ Metric.ball (0 : Fin n → ℂ) 1)
    (l : Fin n) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun s : ℕ ↦ homogTaylorTerm (fun w ↦ f w l) (s * k + m) z₀ * ζ ^ (s * k + m))
      (f (ζ • z₀) l) := by
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  let πl : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj l
  have hp := πl.hasSum (hsum (ζ • z₀) (hmem ζ hζ))
  simp only [πl, ContinuousLinearMap.proj_apply] at hp
  exact hp.congr_fun fun s ↦ by
    rw [homogTaylorTerm_smul, Pi.smul_apply, smul_eq_mul,
      homogTaylorTerm_pi_apply isOpen_ball h0 hf (s * k + m) z₀ l, mul_comm (ζ ^ (s * k + m))]

/-- Diagonal polydisk lacunary Möbius self-map `w ↦ (lacunaryMoebius m k a (w l))_{l : Fin n}`. -/
@[expose] noncomputable def diagLacunaryMoebius (n m k : ℕ) (a : ℝ) (w : Fin n → ℂ) :
    Fin n → ℂ :=
  fun l ↦ lacunaryMoebius m k a (w l)

/-- Holomorphicity, self-map property, lacunary Taylor expansion, and homogeneous Taylor terms of
`diagLacunaryMoebius n m k a`. -/
theorem diagLacunaryMoebius_props {n m k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    let f := diagLacunaryMoebius n m k a
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w)) ∧
      (∀ (w : Fin n → ℂ) (l : Fin n) (s : ℕ),
        homogTaylorTerm f (s * k + m) w l =
          (if s = 0 then (a : ℂ) else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (s - 1)) *
            (w l) ^ (s * k + m)) ∧
      (∀ (w : Fin n → ℂ) (d : ℕ), (∀ s : ℕ, d ≠ s * k + m) → homogTaylorTerm f d w = 0) := by
  intro f
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have ha_icc : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2.le⟩
  have hg_diff : DifferentiableOn ℂ (lacunaryMoebius m k a) (Metric.ball 0 1) :=
    (isDiskSchur_lacunaryMoebius m hk ha_icc).differentiableOn
  have hproj_maps : ∀ l : Fin n,
      Set.MapsTo (fun w : Fin n → ℂ ↦ w l) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun l w hw ↦ by
      rw [mem_ball_zero_iff]
      exact (norm_le_pi_norm w l).trans_lt (mem_ball_zero_iff.mp hw)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun l ↦
      hg_diff.comp (differentiableOn_apply l _) (hproj_maps l)
  have hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro l
    exact mem_ball_zero_iff.mp (mapsTo_ball_lacunaryMoebius m hk ha_ioo (hproj_maps l hw))
  have h0_pi : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  have h0_c : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨htc_ap, htc_off⟩ := iteratedDeriv_lacunaryMoebius_div_factorial m hk ha_ioo
  have hterm : ∀ (w : Fin n → ℂ) (l : Fin n) (d : ℕ),
      homogTaylorTerm f d w l =
        (iteratedDeriv d (lacunaryMoebius m k a) 0 / (d.factorial : ℂ)) * (w l) ^ d :=
    fun w l d ↦ by
      rw [homogTaylorTerm_pi_apply isOpen_ball h0_pi hf_diff d w l]
      exact homogTaylorTerm_comp_clm isOpen_ball h0_c hg_diff
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l) d w
  have hap_term : ∀ (w : Fin n → ℂ) (l : Fin n) (s : ℕ),
      homogTaylorTerm f (s * k + m) w l =
        (if s = 0 then (a : ℂ) else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (s - 1)) *
          (w l) ^ (s * k + m) := fun w l s ↦ by
    rw [hterm w l (s * k + m), htc_ap s]
  have hoff_term : ∀ (w : Fin n → ℂ) (d : ℕ),
      (∀ s : ℕ, d ≠ s * k + m) → homogTaylorTerm f d w = 0 := fun w d hd ↦ by
    ext l
    rw [hterm w l d, htc_off d hd, zero_div, zero_mul, Pi.zero_apply]
  have hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w) := fun w hw ↦
    Pi.hasSum.mpr fun l ↦
      (hasSum_lacunaryMoebius m hk ha_ioo (hproj_maps l hw)).congr_fun fun s ↦ hap_term w l s
  exact ⟨hf_diff, hf_maps, hsum, hap_term, hoff_term⟩

/-- Evaluation of the norms and tail series of `diagLacunaryMoebius n m k a` on the constant ray
`z = (r, ..., r)` (`[NeZero n]`). -/
theorem diagLacunaryMoebius_const_eval {n m k : ℕ} [NeZero n] (hk : 1 ≤ k) {a r : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    let f := diagLacunaryMoebius n m k a
    let z : Fin n → ℂ := fun _ ↦ (r : ℂ)
    ‖z‖ = r ∧
      (∀ l : Fin n, ‖homogTaylorTerm f m z l‖ = a * r ^ m) ∧
      ‖homogTaylorTerm f m z‖ = a * r ^ m ∧
      (∀ (s : ℕ) (l : Fin n),
        ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ =
          (1 - a ^ 2) * a ^ s * r ^ ((s + 1) * k + m)) ∧
      (∀ s : ℕ,
        ‖homogTaylorTerm f ((s + 1) * k + m) z‖ =
          (1 - a ^ 2) * a ^ s * r ^ ((s + 1) * k + m)) ∧
      (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖) =
        r ^ m * (r ^ k * (1 - a ^ 2) / (1 - a * r ^ k)) := by
  intro f z
  have ha0 : 0 ≤ a := ha.1
  have hr0 : 0 ≤ r := hr.1
  obtain ⟨-, -, -, hap_term, -⟩ := diagLacunaryMoebius_props (n := n) (m := m) hk ha
  have l₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hz_norm : ‖z‖ = r := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    have hc := Finset.sup'_const (s := (Finset.univ : Finset (Fin n))) Finset.univ_nonempty
      ‖(r : ℂ)‖₊
    dsimp only [z]
    rw [hc, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hm_coord : ∀ l : Fin n, ‖homogTaylorTerm f m z l‖ = a * r ^ m := fun l ↦ by
    have h0 := hap_term z l 0
    simp only [zero_mul, zero_add, ↓reduceIte, z] at h0
    rw [h0, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0,
      Real.norm_of_nonneg hr0]
  have hm_norm : ‖homogTaylorTerm f m z‖ = a * r ^ m := by
    refine le_antisymm ?_ ((hm_coord l₀).symm ▸ norm_le_pi_norm (homogTaylorTerm f m z) l₀)
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ (hm_coord l).le
  have ha2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith [ha0, ha.2]
  have hs_coord : ∀ (s : ℕ) (l : Fin n),
      ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ =
        (1 - a ^ 2) * a ^ s * r ^ ((s + 1) * k + m) := fun s l ↦ by
    have hs := hap_term z l (s + 1)
    rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel] at hs
    dsimp only [z] at hs
    rw [hs, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha2_nn, Real.norm_of_nonneg ha0,
      Real.norm_of_nonneg hr0]
  have hs_norm : ∀ s : ℕ,
      ‖homogTaylorTerm f ((s + 1) * k + m) z‖ =
        (1 - a ^ 2) * a ^ s * r ^ ((s + 1) * k + m) := fun s ↦ by
    refine le_antisymm ?_
      ((hs_coord s l₀).symm ▸ norm_le_pi_norm (homogTaylorTerm f ((s + 1) * k + m) z) l₀)
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ (hs_coord s l).le
  have hrk_lt : r ^ k < 1 := pow_lt_one₀ hr0 hr.2 (by omega)
  have hark_nn : 0 ≤ a * r ^ k := mul_nonneg ha0 (pow_nonneg hr0 k)
  have hark_lt : a * r ^ k < 1 :=
    (mul_le_of_le_one_left (pow_nonneg hr0 k) ha.2.le).trans_lt hrk_lt
  have htsum : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖) =
      r ^ m * (r ^ k * (1 - a ^ 2) / (1 - a * r ^ k)) := by
    have hfun : (fun s : ℕ ↦ ‖homogTaylorTerm f ((s + 1) * k + m) z‖) =
        fun s : ℕ ↦ (r ^ m * r ^ k * (1 - a ^ 2)) * (a * r ^ k) ^ s := by
      ext s
      rw [hs_norm s, mul_pow, ← pow_mul, mul_comm k s,
        show (s + 1) * k + m = m + k + s * k by ring, pow_add, pow_add]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hark_nn hark_lt]
    ring
  exact ⟨hz_norm, hm_coord, hm_norm, hs_coord, hs_norm, htsum⟩

end PolydiskHelpers

section UnrefinedPolydiskBohr

/-- Geometric tail bound `∑' j, ‖T (j + N)‖ ≤ (1 - a ^ 2) * r ^ N / (1 - r)` from the uniform
Wiener-type coefficient estimate `‖T (j + N)‖ ≤ (1 - a ^ 2) * r ^ (j + N)`. -/
theorem unrefined_tail_sum_le_of_coeff_bound {X : Type*} [NormedAddCommGroup X]
    (N : ℕ) (T : ℕ → X) {a r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcoeff : ∀ j : ℕ, ‖T (j + N)‖ ≤ (1 - a ^ 2) * r ^ (j + N)) :
    (∑' j : ℕ, ‖T (j + N)‖) ≤ (1 - a ^ 2) * r ^ N / (1 - r) := by
  have hgeom : Summable fun j : ℕ ↦ ((1 - a ^ 2) * r ^ N) * r ^ j :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left ((1 - a ^ 2) * r ^ N)
  have hgeom' : Summable fun j : ℕ ↦ (1 - a ^ 2) * r ^ (j + N) :=
    hgeom.congr fun j ↦ by rw [pow_add]; ring
  have hsumm : Summable fun j : ℕ ↦ ‖T (j + N)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcoeff hgeom'
  refine (hsumm.tsum_le_tsum hcoeff hgeom').trans_eq ?_
  have heq_fn : (fun j : ℕ ↦ (1 - a ^ 2) * r ^ (j + N)) =
      fun j : ℕ ↦ ((1 - a ^ 2) * r ^ N) * r ^ j := by
    ext j; rw [pow_add]; ring
  rw [heq_fn, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- **Unrefined norm-type polydisk Bohr inequality for gap power series**: for every `n ≥ 1`,
`m + 1 ≤ N`, and holomorphic `f : (Fin n → ℂ) → (Fin n → ℂ)` mapping `Metric.ball 0 1` into
`Metric.closedBall 0 1` with gap expansion `f w = homogTaylorTerm f m w + ∑' j, ...`, if `z`
satisfies `‖z‖ ≤ bohrPolyRadius N m` and `‖homogTaylorTerm f m z l‖ = ‖homogTaylorTerm f m z‖`
across all coordinates `l : Fin n`, then
`‖homogTaylorTerm f m z‖ + ∑' j, ‖homogTaylorTerm f (j + N) z‖ ≤ 1`. -/
theorem polydisk_gap_bohr_le {n m N : ℕ} [NeZero n] (hN : m + 1 ≤ N)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + N) w) (f w - homogTaylorTerm f m w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N m)
    (heq : ∀ l : Fin n, ‖homogTaylorTerm f m z l‖ = ‖homogTaylorTerm f m z‖) :
    ‖homogTaylorTerm f m z‖ + ∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ≤ 1 := by
  have hR := bohrPolyRadius_mem_Ioo (N := N) (m := m) hN
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    have htail : ∀ j : ℕ, ‖homogTaylorTerm f (j + N) 0‖ = 0 := fun j ↦ by
      rw [homogTaylorTerm_zero_right f (by omega), norm_zero]
    simp only [htail, tsum_zero, add_zero]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [homogTaylorTerm_zero]
      exact mem_closedBall_zero_iff.mp (hmaps h0)
    · rw [homogTaylorTerm_zero_right f (by omega), norm_zero]
      exact zero_le_one
  · obtain ⟨z₀, _, _, hz_eq, hmem⟩ := unit_ray_props hz0
    let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    have hr_lt : r < 1 := hz.trans_lt hR.2
    let a : ℝ := ‖homogTaylorTerm f m z₀‖
    have hmaps_coord : ∀ l : Fin n,
        Set.MapsTo (fun ζ : ℂ ↦ f (ζ • z₀) l) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
      fun l ζ hζ ↦ by
        rw [mem_closedBall_zero_iff]
        exact (norm_le_pi_norm (f (ζ • z₀)) l).trans
          (mem_closedBall_zero_iff.mp (hmaps (hmem ζ hζ)))
    have hbm_coord : ∀ l : Fin n, ‖homogTaylorTerm (fun w ↦ f w l) m z₀‖ = a := fun l ↦ by
      have h1 : ‖homogTaylorTerm f m z l‖ = r ^ m * ‖homogTaylorTerm (fun w ↦ f w l) m z₀‖ := by
        conv_lhs => rw [hz_eq]
        exact norm_coord_taylor_smul hf hr_pos.le m l
      have h2 : ‖homogTaylorTerm f m z‖ = r ^ m * a := by
        conv_lhs => rw [hz_eq]
        rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have heql := heq l
      rw [h1, h2] at heql
      exact mul_left_cancel₀ (pow_pos hr_pos m).ne' heql
    have ha_le : a ≤ 1 := by
      let l₀ : Fin n := ⟨0, NeZero.pos n⟩
      have hw := (gapSeries_norm_coeff_le hN
        (b := fun d ↦ homogTaylorTerm (fun w ↦ f w l₀) d z₀) (hmaps_coord l₀)
        (fun ζ hζ ↦ hasSum_coord_gap_slice hf hsum hmem l₀ hζ) 0).1
      rwa [hbm_coord l₀] at hw
    have hcoeff_le : ∀ j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ≤ (1 - a ^ 2) * r ^ (j + N) :=
      fun j ↦ by
        conv_lhs => rw [hz_eq]
        rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          norm_homogTaylorTerm_pi isOpen_ball h0 hf (j + N) z₀, mul_comm (r ^ (j + N))]
        refine mul_le_mul_of_nonneg_right
          ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun l _ ↦ ?_)
          (pow_nonneg hr_pos.le (j + N))
        have hw := (gapSeries_norm_coeff_le hN
          (b := fun d ↦ homogTaylorTerm (fun w ↦ f w l) d z₀) (hmaps_coord l)
          (fun ζ hζ ↦ hasSum_coord_gap_slice hf hsum hmem l hζ) j).2
        rwa [hbm_coord l] at hw
    have htsum_le := unrefined_tail_sum_le_of_coeff_bound N
      (fun d ↦ homogTaylorTerm f d z) hr_pos.le hr_lt hcoeff_le
    have hm_norm : ‖homogTaylorTerm f m z‖ = a * r ^ m := by
      conv_lhs => rw [hz_eq]
      rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm]
    have hmaj := bohrPolyMajorant_le_one hN (norm_nonneg _) ha_le hr_pos.le hz
    linarith [hm_norm, htsum_le, hmaj]

/-- **Coordinatewise and coordinate-dominated unrefined gap Bohr inequality**: if `m + 1 ≤ N`,
`homogTaylorTerm f m w l = a l * w l ^ m` with `‖a l‖ = ‖a‖`, `‖z‖ ≤ bohrPolyRadius N m`,
coordinate `j` attains `‖z j‖ = ‖z‖`, and `w ↦ f w j` maps `Metric.ball 0 1` into
`Metric.closedBall 0 1`, then coordinate `j` satisfies
`‖homogTaylorTerm f m z j‖ + ∑' s, ‖homogTaylorTerm f (s + N) z j‖ ≤ 1`, and when coordinate `j`
dominates `‖homogTaylorTerm f (s + N) z‖` for all `s`, the full polydisk norm sum is at most `1`.
-/
theorem polydisk_coord_gap_bohr_le {n m N : ℕ} (hN : m + 1 ≤ N)
    {a : Fin n → ℂ} (ha : ∀ l : Fin n, ‖a l‖ = ‖a‖) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hm_eq : ∀ (w : Fin n → ℂ) (l : Fin n), homogTaylorTerm f m w l = a l * w l ^ m)
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j' : ℕ ↦ homogTaylorTerm f (j' + N) w) (f w - homogTaylorTerm f m w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N m) {j : Fin n} (hzj : ‖z j‖ = ‖z‖)
    (hmaps_j : Set.MapsTo (fun w ↦ f w j) (Metric.ball 0 1) (Metric.closedBall 0 1)) :
    (‖homogTaylorTerm f m z j‖ + ∑' j' : ℕ, ‖homogTaylorTerm f (j' + N) z j‖ ≤ 1) ∧
      ((∀ j' : ℕ, ‖homogTaylorTerm f (j' + N) z‖ = ‖homogTaylorTerm f (j' + N) z j‖) →
        ‖homogTaylorTerm f m z‖ + ∑' j' : ℕ, ‖homogTaylorTerm f (j' + N) z‖ ≤ 1) := by
  have hR := bohrPolyRadius_mem_Ioo (N := N) (m := m) hN
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  have hm_dom : ‖homogTaylorTerm f m z‖ = ‖homogTaylorTerm f m z j‖ := by
    refine le_antisymm ?_ (norm_le_pi_norm (homogTaylorTerm f m z) j)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l ↦ ?_
    rw [hm_eq z l, hm_eq z j, norm_mul, norm_mul, norm_pow, norm_pow, ha l, ha j, hzj]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (z l)) (norm_le_pi_norm z l) m) (norm_nonneg a)
  have hcoord_bound :
      ‖homogTaylorTerm f m z j‖ + ∑' j' : ℕ, ‖homogTaylorTerm f (j' + N) z j‖ ≤ 1 := by
    by_cases hz0 : z = 0
    · subst hz0
      have htail : ∀ j' : ℕ, ‖homogTaylorTerm f (j' + N) 0 j‖ = 0 := fun j' ↦ by
        rw [homogTaylorTerm_zero_right f (by omega), Pi.zero_apply, norm_zero]
      simp only [htail, tsum_zero, add_zero]
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [homogTaylorTerm_zero]
        exact mem_closedBall_zero_iff.mp (hmaps_j h0)
      · rw [homogTaylorTerm_zero_right f (by omega), Pi.zero_apply, norm_zero]
        exact zero_le_one
    · obtain ⟨z₀, _, _, hz_eq, hmem⟩ := unit_ray_props hz0
      let r : ℝ := ‖z‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hz0
      have hr_lt : r < 1 := hz.trans_lt hR.2
      have hmaps_slice : Set.MapsTo (fun ζ : ℂ ↦ f (ζ • z₀) j) (Metric.ball 0 1)
          (Metric.closedBall 0 1) := fun ζ hζ ↦ hmaps_j (hmem ζ hζ)
      let b_m : ℂ := homogTaylorTerm (fun w ↦ f w j) m z₀
      obtain ⟨hbm_le, _⟩ := gapSeries_norm_coeff_le hN
        (b := fun d ↦ homogTaylorTerm (fun w ↦ f w j) d z₀) hmaps_slice
        (fun ζ hζ ↦ hasSum_coord_gap_slice hf hsum hmem j hζ) 0
      have hcoeff_all : ∀ j' : ℕ,
          ‖homogTaylorTerm f (j' + N) z j‖ ≤ (1 - ‖b_m‖ ^ 2) * r ^ (j' + N) := fun j' ↦ by
        conv_lhs => rw [hz_eq]
        rw [norm_coord_taylor_smul hf hr_pos.le (j' + N) j, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (gapSeries_norm_coeff_le hN (b := fun d ↦ homogTaylorTerm (fun w ↦ f w j) d z₀)
            hmaps_slice (fun ζ hζ ↦ hasSum_coord_gap_slice hf hsum hmem j hζ) j').2
          (pow_nonneg hr_pos.le (j' + N))
      have htsum_le := unrefined_tail_sum_le_of_coeff_bound N
        (fun d ↦ homogTaylorTerm f d z j) hr_pos.le hr_lt hcoeff_all
      have hm_norm : ‖homogTaylorTerm f m z j‖ = ‖b_m‖ * r ^ m := by
        conv_lhs => rw [hz_eq]
        rw [norm_coord_taylor_smul hf hr_pos.le m j, mul_comm]
      have hmaj := bohrPolyMajorant_le_one hN (norm_nonneg _) hbm_le hr_pos.le hz
      linarith [hm_norm, htsum_le, hmaj]
  refine ⟨hcoord_bound, fun hdom ↦ ?_⟩
  rw [hm_dom]
  simpa only [hdom] using hcoord_bound

/-- **Full-polydisk monomial-leading gap Bohr inequality**: when `f : (Fin n → ℂ) → (Fin n → ℂ)`
maps `Metric.ball 0 1` into `Metric.closedBall 0 1`, `homogTaylorTerm f m w l = a l * w l ^ m` with
`‖a l‖ = ‖a‖`, and `‖z‖ ≤ bohrPolyRadius N m`, the full polydisk norm sum
`‖homogTaylorTerm f m z‖ + ∑' j', ‖homogTaylorTerm f (j' + N) z‖` is at most `1` whenever some
coordinate `l₀` dominates `‖homogTaylorTerm f (j' + N) z‖` for all `j'`. -/
theorem polydisk_monomial_gap_bohr_le {n m N : ℕ} (hN : m + 1 ≤ N)
    {a : Fin n → ℂ} (ha : ∀ l : Fin n, ‖a l‖ = ‖a‖) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hm_eq : ∀ (w : Fin n → ℂ) (l : Fin n), homogTaylorTerm f m w l = a l * w l ^ m)
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j' : ℕ ↦ homogTaylorTerm f (j' + N) w) (f w - homogTaylorTerm f m w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N m) {l₀ : Fin n}
    (hz_max : ‖z l₀‖ = ‖z‖)
    (hdom : ∀ j' : ℕ, ‖homogTaylorTerm f (j' + N) z‖ = ‖homogTaylorTerm f (j' + N) z l₀‖) :
    ‖homogTaylorTerm f m z‖ + ∑' j' : ℕ, ‖homogTaylorTerm f (j' + N) z‖ ≤ 1 := by
  have hmaps_l₀ : Set.MapsTo (fun w ↦ f w l₀) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    fun w hw ↦ by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_pi_norm (f w) l₀).trans (mem_closedBall_zero_iff.mp (hmaps hw))
  exact (polydisk_coord_gap_bohr_le hN ha hf hm_eq hsum hz hz_max hmaps_l₀).2 hdom

/-- **Coordinatewise unrefined arithmetic-progression polydisk Bohr inequality**: if `1 ≤ k`,
`m ≤ k`, `f : (Fin n → ℂ) → (Fin n → ℂ)` maps `Metric.ball 0 1` into `Metric.closedBall 0 1` with
lacunary series `∑' s, homogTaylorTerm f (s * k + m) w`, and `‖z‖ ≤ kpLacunaryRadius k m`, then
every coordinate `l : Fin n` satisfies
`‖homogTaylorTerm f m z l‖ + ∑' s, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ ≤ 1`. -/
theorem polydisk_ap_coord_bohr_le {n m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ kpLacunaryRadius k m) (l : Fin n) :
    ‖homogTaylorTerm f m z l‖ + ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ ≤ 1 := by
  have hR := kpLacunaryRadius_mem_Ioo (k := k) (m := m) hk hmk
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    have htail : ∀ s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) 0 l‖ = 0 := fun s ↦ by
      have hpos : 1 ≤ (s + 1) * k + m :=
        Nat.le_add_right_of_le (Nat.mul_pos (Nat.succ_pos s) hk)
      rw [homogTaylorTerm_zero_right f hpos, Pi.zero_apply, norm_zero]
    simp only [htail, tsum_zero, add_zero]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [homogTaylorTerm_zero]
      exact (norm_le_pi_norm (f 0) l).trans (mem_closedBall_zero_iff.mp (hmaps h0))
    · rw [homogTaylorTerm_zero_right f (by omega), Pi.zero_apply, norm_zero]
      exact zero_le_one
  · obtain ⟨z₀, _, _, hz_eq, hmem⟩ := unit_ray_props hz0
    let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    have hr_lt : r < 1 := hz.trans_lt hR.2
    let c : ℕ → ℂ := fun s ↦ homogTaylorTerm (fun w ↦ f w l) (s * k + m) z₀
    have hmaps_l : Set.MapsTo (fun ζ : ℂ ↦ f (ζ • z₀) l) (Metric.ball 0 1)
        (Metric.closedBall 0 1) := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_pi_norm (f (ζ • z₀)) l).trans
        (mem_closedBall_zero_iff.mp (hmaps (hmem ζ hζ)))
    have hsum_l : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun s : ℕ ↦ c s * ζ ^ (s * k + m)) (f (ζ • z₀) l) :=
      fun ζ hζ ↦ hasSum_coord_ap_slice hf hsum hmem l hζ
    obtain ⟨hg, htc, hc0_le⟩ := norm_ap_initial_le_one hk hmaps_l hsum_l
    have hc0 : c 0 = homogTaylorTerm (fun w ↦ f w l) m z₀ := by dsimp [c]; simp
    have htail_bound :
        (∑' s : ℕ, ‖c (s + 1)‖ * r ^ ((s + 1) * k + m)) ≤
          r ^ m * (if r ^ k ≤ ‖c 0‖ then r ^ k * (1 - ‖c 0‖ ^ 2) / (1 - r ^ k * ‖c 0‖)
            else r ^ k * Real.sqrt (1 - ‖c 0‖ ^ 2) / Real.sqrt (1 - (r ^ k) ^ 2)) := by
      have hsumm_g : Summable fun s : ℕ ↦ ‖Complex.taylorCoeffZero (apReducedSeries c) (s + 1)‖ *
          (r ^ k) ^ (s + 1) := by
        refine (hg.summable_norm_taylorCoeffZero_mul_pow
          ⟨pow_nonneg hr_pos.le k, pow_lt_one₀ hr_pos.le hr_lt (by omega)⟩).comp_injective
          (add_left_injective 1)
      have heq_sum : (∑' s : ℕ, ‖c (s + 1)‖ * r ^ ((s + 1) * k + m)) =
          r ^ m * ∑' s : ℕ,
            ‖Complex.taylorCoeffZero (apReducedSeries c) (s + 1)‖ * (r ^ k) ^ (s + 1) := by
        rw [← tsum_mul_left]
        congr 1 with s
        rw [htc (s + 1), ← pow_mul, mul_comm k (s + 1), mul_left_comm (r ^ m), ← pow_add,
          add_comm m]
      rw [heq_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_pos.le m)
      have hap0 : apReducedSeries c 0 = c 0 := by
        rw [apReducedSeries_apply, tsum_eq_single 0]
        · simp
        · intro s hs; rw [zero_pow hs, mul_zero]
      have hg_bdd : Complex.IsBoundedByOneOnDisc (apReducedSeries c) :=
        ⟨hg.differentiableOn, fun z hz ↦ mem_closedBall_zero_iff.mpr (hg.norm_le_one hz)⟩
      have hrk0 : 0 ≤ r ^ k := pow_nonneg hr_pos.le k
      have hrk1 : r ^ k < 1 := pow_lt_one₀ hr_pos.le hr_lt (by omega)
      split_ifs with hcase
      · have hkp :=
          Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
            hg_bdd hrk0 hrk1 (hap0.symm ▸ hcase)
        rw [hap0] at hkp
        simpa only [Complex.taylorCoeffAtZero_def, Complex.taylorCoeffZero_def, div_eq_inv_mul]
          using hkp
      · have hkp := Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt
          hg_bdd hrk0 hrk1
        rw [hap0] at hkp
        simpa only [Complex.taylorCoeffAtZero_def, Complex.taylorCoeffZero_def, div_eq_inv_mul]
          using hkp
    have hm_val : ‖homogTaylorTerm f m z l‖ = ‖c 0‖ * r ^ m := by
      conv_lhs => rw [hz_eq]
      rw [norm_coord_taylor_smul hf hr_pos.le m l, hc0, mul_comm]
    have hlin_val : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖) =
        ∑' s : ℕ, ‖c (s + 1)‖ * r ^ ((s + 1) * k + m) := by
      congr 1 with s
      conv_lhs => rw [hz_eq]
      rw [norm_coord_taylor_smul hf hr_pos.le ((s + 1) * k + m) l, mul_comm]
    rw [hm_val, hlin_val]
    have hmaj := kpTwoRegime_le_one hk hmk (norm_nonneg (c 0)) hc0_le hr_pos.le hz
    linarith [htail_bound, hmaj,
      mul_add (r ^ m) ‖c 0‖ (if r ^ k ≤ ‖c 0‖ then r ^ k * (1 - ‖c 0‖ ^ 2) / (1 - r ^ k * ‖c 0‖)
        else r ^ k * Real.sqrt (1 - ‖c 0‖ ^ 2) / Real.sqrt (1 - (r ^ k) ^ 2)),
      mul_comm (r ^ m) ‖c 0‖]

/-- **Coordinate-dominated unrefined arithmetic-progression polydisk Bohr inequality**: when a
single coordinate `l₀ : Fin n` attains `‖homogTaylorTerm f m z‖ = ‖homogTaylorTerm f m z l₀‖` and
dominates `‖homogTaylorTerm f ((s + 1) * k + m) z‖` for all `s`,
`‖homogTaylorTerm f m z‖ + ∑' s, ‖homogTaylorTerm f ((s + 1) * k + m) z‖ ≤ 1` for all
`‖z‖ ≤ kpLacunaryRadius k m`. -/
theorem polydisk_ap_dominated_bohr_le {n m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ kpLacunaryRadius k m) {l₀ : Fin n}
    (hm_dom : ‖homogTaylorTerm f m z‖ = ‖homogTaylorTerm f m z l₀‖)
    (hdom : ∀ s : ℕ,
      ‖homogTaylorTerm f ((s + 1) * k + m) z‖ = ‖homogTaylorTerm f ((s + 1) * k + m) z l₀‖) :
    ‖homogTaylorTerm f m z‖ + ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖ ≤ 1 := by
  have hcoord := polydisk_ap_coord_bohr_le hk hmk hf hmaps hsum hz l₀
  rw [hm_dom]
  simpa only [hdom] using hcoord

/-- **Sharpness of `kpLacunaryRadius k m` on the polydisk**: for every `n ≥ 1`, `1 ≤ k`, `m ≤ k`,
and `r ∈ (kpLacunaryRadius k m, 1)`, `diagLacunaryMoebius` at `z = (r, ..., r)` satisfies all
hypotheses of `polydisk_ap_dominated_bohr_le` yet strictly exceeds `1`. -/
theorem polydisk_ap_radius_sharp {n m k : ℕ} [NeZero n] (hk : 1 ≤ k) (hmk : m ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (kpLacunaryRadius k m) 1) :
    ∃ (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w)) ∧
      ‖z‖ = r ∧
      (∀ l : Fin n, ‖homogTaylorTerm f m z l‖ = ‖homogTaylorTerm f m z‖) ∧
      1 < ‖homogTaylorTerm f m z‖ + ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖ := by
  have hR := kpLacunaryRadius_mem_Ioo (k := k) (m := m) hk hmk
  have hr_pos : 0 < r := hR.1.trans hr.1
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr.2⟩
  obtain ⟨a, ha, hgt⟩ := exists_mem_Ico_kpMoebius_gt_one hk hmk hr
  let f := diagLacunaryMoebius n m k a
  let z : Fin n → ℂ := fun _ ↦ (r : ℂ)
  obtain ⟨hf_diff, hf_maps, hsum, -, -⟩ := diagLacunaryMoebius_props (n := n) (m := m) hk ha
  obtain ⟨hz_norm, hm_coord, hm_norm, _, _, htsum⟩ :=
    diagLacunaryMoebius_const_eval (n := n) hk ha hr_ico
  refine ⟨f, z, hf_diff, hf_maps, hsum, hz_norm, fun l ↦ (hm_coord l).trans hm_norm.symm, ?_⟩
  rw [hm_norm, htsum]
  linarith [hgt, mul_add (r ^ m) a (r ^ k * (1 - a ^ 2) / (1 - a * r ^ k)), mul_comm (r ^ m) a]

end UnrefinedPolydiskBohr

end Papers.arxiv_2303_08855
