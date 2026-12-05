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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2303_08855.PolydiskBohr

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy

/-!
# Refined Bohr Inequalities on Balanced Domains in Complex Banach Spaces

This module formalizes, under standard Lean axioms, the higher-dimensional Bohr radius on
balanced domains in complex Banach spaces and the unrefined and refined Bohr inequalities for
holomorphic and harmonic mappings with lacunary series on bounded balanced domains from Section 3 of
Sabir Ahammed and Molla Basir Ahamed (`arXiv:2303.08855v1`), together with sharpness proofs,
boundary counterexamples, and an infinite-dimensional Hilbert space non-vacuity witness.

## Main declarations

- **Higher-dimensional Bohr radius on balanced domains**:
  - `Papers.arxiv_2303_08855.balancedBohrRadius`,
    `Papers.arxiv_2303_08855.balancedBohrRadius_eq_one_third`: the Bohr radius
    $K^G_X(\mathbb{D})$ on a nonempty bounded open $\mathbb{C}$-balanced domain $G \subseteq X$
    and exact equality $K^G_X(\mathbb{D}) = 1 / 3$ in nontrivial complex normed spaces.
- **Unrefined lacunary Bohr inequalities (Theorems 3.1 & 3.2)**:
  - `Papers.arxiv_2303_08855.unitDisk_ap_bohr_le`,
    `Papers.arxiv_2303_08855.unitDisk_ap_bohr_sharp`: the Kayumov–Ponnusamy Bohr inequality on
    $\mathbb{D}$ up to `kpLacunaryRadius k m` and its sharpness.
  - `Papers.arxiv_2303_08855.balanced_ap_bohr_le`,
    `Papers.arxiv_2303_08855.balanced_ap_bohr_sharp`: Arora's balanced-domain lacunary Bohr
    inequality on $(r_{k,m}) G$ and its sharpness.
- **Refined lacunary Bohr inequality on balanced domains (Theorem 3.4 & Corollary 3.1)**:
  - `Papers.arxiv_2303_08855.balancedApFunctional`,
    `Papers.arxiv_2303_08855.balanced_ap_refined_bohr_le`,
    `Papers.arxiv_2303_08855.balanced_ap_refined_radius_sharp`,
    `Papers.arxiv_2303_08855.balanced_unit_disk_refined_bohr_cor`: the refined lacunary Bohr
    inequality on $x = r y \in (R_{k,m}(|c_0|)) G$, sharpness of $R_{k,m}(a)$, and the
    $m = 0, k = 1$ corollary at sharp radius $1 / 3$.
- **Refined Bohr inequality for maps vanishing at the origin (Theorem 3.5)**:
  - `Papers.arxiv_2303_08855.balancedOriginZeroFunctional`,
    `Papers.arxiv_2303_08855.balancedOriginZeroLiteralFunctional`,
    `Papers.arxiv_2303_08855.balanced_origin_zero_refined_bohr_le`,
    `Papers.arxiv_2303_08855.balanced_origin_zero_refined_bohr_sharp`: the $3 / 5$ refined Bohr
    inequality for holomorphic maps $f : G \to \mathbb{D}$ with $f(0) = 0$ and its sharpness.
- **Refined Bohr inequality for harmonic mappings $f = h + \bar{g}$ (Theorem 3.6)**:
  - `Papers.arxiv_2303_08855.harmonicBohrPart`,
    `Papers.arxiv_2303_08855.balanced_harmonic_refined_bohr_le`,
    `Papers.arxiv_2303_08855.balanced_harmonic_refined_bohr_sharp`: the sum bound
    $A_h(x) + A_g(x) \le 2$ for lacunary harmonic mappings on $(R_{k,m}(|c_0|)) G$ and its
    sharpness via $g = \lambda h$ ($|\lambda| = 1$).
- **Counterexamples and infinite-dimensional non-vacuity**:
  - `Papers.arxiv_2303_08855.errata_balanced_ray_norm_vs_gauge`,
    `Papers.arxiv_2303_08855.errata_origin_zero_quad_starts_at_one`,
    `Papers.arxiv_2303_08855.nonvacuity_hilbert_ball_moebius`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.08855v1`), Section 3:
- Balanced-domain Bohr radius definition (lines 519–524): `balancedBohrRadius`,
  `balancedBohrRadius_eq_one_third`.
- `\label{BS-thm-3.1}` (lines 527–533): `unitDisk_ap_bohr_le`, `unitDisk_ap_bohr_sharp`.
- `\label{BS-thm-3.2}` (lines 535–543): `balanced_ap_bohr_le`, `balanced_ap_bohr_sharp`.
- `\label{BS-thm-6.1}` (lines 557–565, 583–616): `balancedApFunctional`,
  `balanced_ap_refined_bohr_le`, `balanced_ap_refined_radius_sharp`.
- Unlabelled corollary on lines 567–573: `balanced_unit_disk_refined_bohr_cor`.
- `\label{BS-thm-6.4}` (lines 575–581, 617–661): `balancedOriginZeroFunctional`,
  `balancedOriginZeroLiteralFunctional`, `balanced_origin_zero_refined_bohr_le`,
  `balanced_origin_zero_refined_bohr_sharp`.
- `\label{BS-Thm-6.2}` (lines 684–690, 692–710): `harmonicBohrPart`,
  `balanced_harmonic_refined_bohr_le`, `balanced_harmonic_refined_bohr_sharp`.

## Formalization notes

- **Radial gauge parameter $r$ versus norm $\|x\|$**: In `\label{BS-thm-6.1}` and
  `\label{BS-Thm-6.2}`, $r$ in $r^m$, $r^{k-m}$, $1 - r^k$ denotes the radial scaling parameter
  $r \in [0, 1)$ in $x = r y$ ($y \in G$) used throughout the proof (line 600: "for the setting
  $|z| = r$ and $x = y |z|$"), rather than the ambient norm $\|x\|$; on the scaled ball
  $G = B(0, 3) \subset \mathbb{C}$, evaluating at $\|x\| = 9 / 10$ instead of $r = 1 / 3$ breaks
  the inequality on $x \in (1 / 3) G$ (`errata_balanced_ray_norm_vs_gauge`).
- **Quadratic sum starting index in `\label{BS-thm-6.4}`**: The printed inequality
  `\label{ee-3.2}` (line 578) sums the squared terms from $s = 1$ rather than $s = 2$ (whereas
  the proof on line 640 and Theorem D `\label{Thmm-3.1}` on line 552 sum from $s = 2$). Including
  $s = 1$ violates the bound at $r = 3 / 5$, $x = (3 / 5) y = 27 / 50 \in (3 / 5) G$
  ($y = 9 / 10 \in G$) for $f(z) = z$ (`errata_origin_zero_quad_starts_at_one`), while starting
  at $s = 2$ gives the sharp inequality (`balanced_origin_zero_refined_bohr_le`).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_08855

/-! ### 1. Shared Slice and Extremal-Composition Helpers on Balanced Domains -/

section BalancedHelpers

private lemma balanced_slice_isDiskSchur {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : Set X} (hG_bal : Balanced ℂ G) {y : X} (hy : y ∈ G) {f : X → ℂ}
    (hf : DifferentiableOn ℂ f G) (hmaps : Set.MapsTo f G (Metric.ball 0 1)) :
    Complex.IsDiskSchur (fun ζ : ℂ ↦ f (ζ • y)) :=
  Complex.isDiskSchur_iff.mpr
    ⟨hf.comp (differentiableOn_id.smul_const y) fun _ hζ ↦ smul_mem_of_mem_ball hG_bal hy hζ,
      fun _ hζ ↦ (mem_ball_zero_iff.mp (hmaps (smul_mem_of_mem_ball hG_bal hy hζ))).le⟩

private lemma balanced_slice_mapsTo_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {G : Set X} (hG_bal : Balanced ℂ G) {y : X} (hy : y ∈ G) {f : X → ℂ}
    (hmaps : Set.MapsTo f G (Metric.closedBall 0 1)) :
    Set.MapsTo (fun ζ : ℂ ↦ f (ζ • y)) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
  fun _ hζ ↦ hmaps (smul_mem_of_mem_ball hG_bal hy hζ)

private lemma hasSum_slice_ap_of_balanced {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : Set X} (hG_bal : Balanced ℂ G)
    {k m : ℕ} {f : X → ℂ}
    (hsum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {y : X} (hy : y ∈ G) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) y * ζ ^ (s * k + m)) (f (ζ • y)) := by
  have hmem : ζ • y ∈ G := smul_mem_of_mem_ball hG_bal hy hζ
  refine (hsum (ζ • y) hmem).congr_fun fun s ↦ ?_
  rw [homogTaylorTerm_smul, smul_eq_mul, mul_comm (ζ ^ (s * k + m))]

private lemma lacunaryMoebius_comp_clm_props {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : Set X} {m k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {L : X →L[ℂ] ℂ} (hL_maps : Set.MapsTo L G (Metric.ball (0 : ℂ) 1)) :
    let h : X → ℂ := fun x ↦ lacunaryMoebius m k a (L x)
    DifferentiableOn ℂ h G ∧
      Set.MapsTo h G (Metric.ball 0 1) ∧
      (∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm h (s * k + m) w) (h w)) ∧
      (∀ (w : X) (s : ℕ),
        homogTaylorTerm h (s * k + m) w =
          (if s = 0 then (a : ℂ) else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (s - 1)) *
            (L w) ^ (s * k + m)) := by
  intro h
  have h0c : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have ha_icc : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2.le⟩
  have hg_diff : DifferentiableOn ℂ (lacunaryMoebius m k a) (Metric.ball 0 1) :=
    (isDiskSchur_lacunaryMoebius m hk ha_icc).differentiableOn
  have hh_diff : DifferentiableOn ℂ h G := hg_diff.comp L.differentiableOn hL_maps
  have hh_maps : Set.MapsTo h G (Metric.ball 0 1) :=
    fun w hw ↦ mapsTo_ball_lacunaryMoebius m hk ha_ioo (hL_maps hw)
  obtain ⟨htc_ap, _⟩ := iteratedDeriv_lacunaryMoebius_div_factorial m hk ha_ioo
  have hap : ∀ (w : X) (s : ℕ),
      homogTaylorTerm h (s * k + m) w =
        (if s = 0 then (a : ℂ) else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (s - 1)) *
          (L w) ^ (s * k + m) := fun w s ↦ by
    rw [homogTaylorTerm_comp_clm isOpen_ball h0c hg_diff L (s * k + m) w, htc_ap s]
  have hsum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm h (s * k + m) w) (h w) := fun w hw ↦
    (hasSum_lacunaryMoebius m hk ha_ioo (hL_maps hw)).congr_fun fun s ↦ hap w s
  exact ⟨hh_diff, hh_maps, hsum, hap⟩

end BalancedHelpers

/-! ### 2. Unrefined Lacunary Bohr Inequalities (Theorems 3.1 & 3.2) -/

section UnrefinedBanachBohr

/-- **Unrefined arithmetic-progression Bohr inequality on the unit disk (Theorem 3.1)**: for
`1 ≤ k`, `m ≤ k`, `f : ℂ → ℂ` mapping `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`
with lacunary Taylor series `∑' s, (f^{(sk+m)}(0) / (sk+m)!) z^{sk+m}`, and
`‖z‖ ≤ kpLacunaryRadius k m`, we have
`∑' s : ℕ, ‖(f^{(sk+m)}(0) / (sk+m)!) * z^{sk+m}‖ ≤ 1`. -/
theorem unitDisk_ap_bohr_le {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) {f : ℂ → ℂ}
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun s : ℕ ↦
        (iteratedDeriv (s * k + m) f 0 / ((s * k + m).factorial : ℂ)) * z ^ (s * k + m)) (f z))
    {z : ℂ} (hz : ‖z‖ ≤ kpLacunaryRadius k m) :
    (∑' s : ℕ,
      ‖(iteratedDeriv (s * k + m) f 0 / ((s * k + m).factorial : ℂ)) * z ^ (s * k + m)‖) ≤ 1 := by
  have hR := kpLacunaryRadius_mem_Ioo (k := k) (m := m) hk hmk
  have hz1 : ‖z‖ < 1 := hz.trans_lt hR.2
  let c : ℕ → ℂ := fun s ↦ iteratedDeriv (s * k + m) f 0 / ((s * k + m).factorial : ℂ)
  obtain ⟨hg, htc, hc0_le⟩ := norm_ap_initial_le_one hk hmaps hsum
  have hrk0 : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
  have hrk1 : ‖z‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
  have hsumm : Summable fun s : ℕ ↦ ‖c s * z ^ (s * k + m)‖ := by
    have hs0 := hg.summable_norm_taylorCoeffZero_mul_pow ⟨hrk0, hrk1⟩
    refine (hs0.mul_left (‖z‖ ^ m)).congr fun s ↦ ?_
    rw [htc s, norm_mul, norm_pow, ← pow_mul, mul_comm k s, mul_left_comm (‖z‖ ^ m), ← pow_add,
      add_comm m]
  rw [hsumm.tsum_eq_zero_add]
  have h0_eq : ‖c 0 * z ^ (0 * k + m)‖ = ‖c 0‖ * ‖z‖ ^ m := by
    simp [norm_pow]
  have htail_eq : (∑' s : ℕ, ‖c (s + 1) * z ^ ((s + 1) * k + m)‖) =
      ‖z‖ ^ m * ∑' s : ℕ, ‖Complex.taylorCoeffAtZero (apReducedSeries c) (s + 1)‖ *
        (‖z‖ ^ k) ^ (s + 1) := by
    rw [← tsum_mul_left]
    congr 1 with s
    have hcoeff : Complex.taylorCoeffAtZero (apReducedSeries c) (s + 1) = c (s + 1) := by
      rw [Complex.taylorCoeffAtZero_def, inv_mul_eq_div, ← Complex.taylorCoeffZero_def]
      exact htc (s + 1)
    rw [norm_mul, norm_pow, hcoeff, ← pow_mul, mul_comm k (s + 1), mul_left_comm (‖z‖ ^ m),
      ← pow_add, add_comm m]
  have hap0 : apReducedSeries c 0 = c 0 := by
    rw [apReducedSeries_apply, tsum_eq_single 0]
    · simp
    · intro s hs; rw [zero_pow hs, mul_zero]
  have hg_bdd : Complex.IsBoundedByOneOnDisc (apReducedSeries c) :=
    ⟨hg.differentiableOn, fun w hw ↦ mem_closedBall_zero_iff.mpr (hg.norm_le_one hw)⟩
  have htail_bound :
      (∑' s : ℕ, ‖Complex.taylorCoeffAtZero (apReducedSeries c) (s + 1)‖ *
        (‖z‖ ^ k) ^ (s + 1)) ≤
        if ‖z‖ ^ k ≤ ‖c 0‖ then ‖z‖ ^ k * (1 - ‖c 0‖ ^ 2) / (1 - ‖z‖ ^ k * ‖c 0‖)
        else ‖z‖ ^ k * Real.sqrt (1 - ‖c 0‖ ^ 2) / Real.sqrt (1 - (‖z‖ ^ k) ^ 2) := by
    split_ifs with hcase
    · have hkp :=
        Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
          hg_bdd hrk0 hrk1 (hap0.symm ▸ hcase)
      rwa [hap0] at hkp
    · have hkp := Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt
          hg_bdd hrk0 hrk1
      rwa [hap0] at hkp
  rw [h0_eq, htail_eq]
  have hmaj := kpTwoRegime_le_one hk hmk (norm_nonneg (c 0)) hc0_le (norm_nonneg z) hz
  linarith [mul_le_mul_of_nonneg_left htail_bound (pow_nonneg (norm_nonneg z) m), hmaj,
    mul_add (‖z‖ ^ m) ‖c 0‖
      (if ‖z‖ ^ k ≤ ‖c 0‖ then ‖z‖ ^ k * (1 - ‖c 0‖ ^ 2) / (1 - ‖z‖ ^ k * ‖c 0‖)
        else ‖z‖ ^ k * Real.sqrt (1 - ‖c 0‖ ^ 2) / Real.sqrt (1 - (‖z‖ ^ k) ^ 2)),
    mul_comm (‖z‖ ^ m) ‖c 0‖]

/-- **Sharpness of `kpLacunaryRadius k m` on the unit disk (Theorem 3.1)**: for `1 ≤ k`, `m ≤ k`,
and `r ∈ (kpLacunaryRadius k m, 1)`, `lacunaryMoebius m k a` at `z = r` achieves
`1 < ∑' s, ‖(f^{(sk+m)}(0) / (sk+m)!) * z^{sk+m}‖`. -/
theorem unitDisk_ap_bohr_sharp {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (kpLacunaryRadius k m) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun s : ℕ ↦
          (iteratedDeriv (s * k + m) f 0 / ((s * k + m).factorial : ℂ)) * w ^ (s * k + m)) (f w)) ∧
      ‖z‖ = r ∧
      1 < ∑' s : ℕ,
        ‖(iteratedDeriv (s * k + m) f 0 / ((s * k + m).factorial : ℂ)) * z ^ (s * k + m)‖ := by
  have hR := kpLacunaryRadius_mem_Ioo (k := k) (m := m) hk hmk
  have hr_pos : 0 < r := hR.1.trans hr.1
  obtain ⟨a, ha, hgt⟩ := exists_mem_Ico_kpMoebius_gt_one hk hmk hr
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have ha_icc : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2.le⟩
  let f := lacunaryMoebius m k a
  let z : ℂ := (r : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (isDiskSchur_lacunaryMoebius m hk ha_icc).differentiableOn
  have hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) :=
    mapsTo_ball_lacunaryMoebius m hk ha_ioo
  obtain ⟨htc_ap, _⟩ := iteratedDeriv_lacunaryMoebius_div_factorial m hk ha_ioo
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun s : ℕ ↦
        (iteratedDeriv (s * k + m) f 0 / ((s * k + m).factorial : ℂ)) * w ^ (s * k + m)) (f w) :=
    fun _ hw ↦ (hasSum_lacunaryMoebius m hk ha_ioo hw).congr_fun fun s ↦ by rw [htc_ap s]
  have hz_norm : ‖z‖ = r := by simp [z, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  refine ⟨f, z, hf_diff, hf_maps, hsum, hz_norm, ?_⟩
  have hrk_lt : r ^ k < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
  have hark_nn : 0 ≤ a * r ^ k := mul_nonneg ha.1 (pow_nonneg hr_pos.le k)
  have hark_lt : a * r ^ k < 1 :=
    (mul_le_of_le_one_left (pow_nonneg hr_pos.le k) ha.2.le).trans_lt hrk_lt
  have hterm : ∀ s : ℕ,
      ‖(iteratedDeriv (s * k + m) f 0 / ((s * k + m).factorial : ℂ)) * z ^ (s * k + m)‖ =
        (if s = 0 then a else (1 - a ^ 2) * a ^ (s - 1)) * r ^ (s * k + m) := fun s ↦ by
    rw [htc_ap s, norm_mul, norm_pow, hz_norm]
    split_ifs with hs0
    · simp [Complex.norm_real, Real.norm_of_nonneg ha.1]
    · have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha2, Real.norm_of_nonneg ha.1]
  have hsumm : Summable fun s : ℕ ↦
      ‖(iteratedDeriv (s * k + m) f 0 / ((s * k + m).factorial : ℂ)) * z ^ (s * k + m)‖ := by
    have hgeom : Summable fun s : ℕ ↦ r ^ (s * k + m) := by
      have hg0 := (summable_geometric_of_lt_one (pow_nonneg hr_pos.le k) hrk_lt).mul_left (r ^ m)
      exact hg0.congr fun s ↦ by rw [← pow_mul, mul_comm k s, ← pow_add, add_comm m]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hgeom
    rw [hterm s]
    refine mul_le_of_le_one_left (pow_nonneg hr_pos.le _) ?_
    split_ifs with hs0
    · exact ha.2.le
    · exact (mul_le_of_le_one_left (pow_nonneg ha.1 (s - 1)) (by nlinarith [ha.1])).trans
        (pow_le_one₀ ha.1 ha.2.le)
  rw [hsumm.tsum_eq_zero_add, hterm 0]
  simp only [↓reduceIte, zero_mul, zero_add]
  have htail : (∑' s : ℕ,
      ‖(iteratedDeriv ((s + 1) * k + m) f 0 / (((s + 1) * k + m).factorial : ℂ)) *
        z ^ ((s + 1) * k + m)‖) = r ^ m * (r ^ k * (1 - a ^ 2) / (1 - a * r ^ k)) := by
    have hfun : (fun s : ℕ ↦
        ‖(iteratedDeriv ((s + 1) * k + m) f 0 / (((s + 1) * k + m).factorial : ℂ)) *
          z ^ ((s + 1) * k + m)‖) =
        fun s : ℕ ↦ (r ^ m * r ^ k * (1 - a ^ 2)) * (a * r ^ k) ^ s := by
      ext s
      rw [hterm (s + 1), ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, mul_pow, ← pow_mul,
        mul_comm k s, show (s + 1) * k + m = m + k + s * k by ring, pow_add, pow_add]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hark_nn hark_lt]
    ring
  rw [htail]
  linarith [hgt, mul_add (r ^ m) a (r ^ k * (1 - a ^ 2) / (1 - a * r ^ k)), mul_comm (r ^ m) a]

/-- **Unrefined arithmetic-progression Bohr inequality on balanced domains (Theorem 3.2)**:
for `1 ≤ k`, `m ≤ k`, a nonempty open $\mathbb{C}$-balanced domain $G$ in a complex normed space
$X$, and $f : X \to \mathbb{C}$ holomorphic on $G$ into `Metric.closedBall 0 1` with lacunary
series `∑' s, homogTaylorTerm f (s * k + m) w`, every $x \in (r_{k,m}) G$ satisfies
`‖homogTaylorTerm f m x‖ + ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) x‖ ≤ 1`. -/
theorem balanced_ap_bohr_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {G : Set X}
    (hG_open : IsOpen G) (hG_ne : G.Nonempty) (hG_bal : Balanced ℂ G) {k m : ℕ} (hk : 1 ≤ k)
    (hmk : m ≤ k) {f : X → ℂ} (hf : DifferentiableOn ℂ f G)
    (hmaps : Set.MapsTo f G (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {x : X} (hx : x ∈ ((kpLacunaryRadius k m : ℝ) : ℂ) • G) :
    ‖homogTaylorTerm f m x‖ + ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) x‖ ≤ 1 := by
  have h0G : (0 : X) ∈ G := zero_mem_of_balanced hG_ne hG_bal
  have hR := kpLacunaryRadius_mem_Ioo (k := k) (m := m) hk hmk
  rcases Set.mem_smul_set.mp hx with ⟨y, hyG, rfl⟩
  let r : ℝ := kpLacunaryRadius k m
  let F : ℂ → ℂ := fun ζ ↦ f (ζ • y)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hf.comp (differentiableOn_id.smul_const y) fun _ hζ ↦ smul_mem_of_mem_ball hG_bal hyG hζ
  have hF_maps : Set.MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    balanced_slice_mapsTo_closedBall hG_bal hyG hmaps
  have hF_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun s : ℕ ↦
        (iteratedDeriv (s * k + m) F 0 / ((s * k + m).factorial : ℂ)) * ζ ^ (s * k + m)) (F ζ) :=
    fun ζ hζ ↦ (hasSum_slice_ap_of_balanced hG_bal hsum hyG hζ).congr_fun fun s ↦ by
      rw [iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf y (s * k + m)]
  have h1d := unitDisk_ap_bohr_le hk hmk hF_maps hF_sum (z := (r : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hR.1.le])
  have hsumm : Summable fun s : ℕ ↦
      ‖(iteratedDeriv (s * k + m) F 0 / ((s * k + m).factorial : ℂ)) * (r : ℂ) ^ (s * k + m)‖ := by
    have hcoeff_le : ∀ s : ℕ,
        ‖iteratedDeriv (s * k + m) F 0 / ((s * k + m).factorial : ℂ)‖ ≤ 1 := fun s ↦ by
      have hschur : Complex.IsDiskSchur F := Complex.isDiskSchur_iff.mpr
        ⟨hF_diff, fun w hw ↦ mem_closedBall_zero_iff.mp (hF_maps hw)⟩
      simpa [Complex.taylorCoeffZero_def] using hschur.norm_taylorCoeffZero_le_one (s * k + m)
    have hgeom : Summable fun s : ℕ ↦ r ^ (s * k + m) := by
      have hg0 := (summable_geometric_of_lt_one (pow_nonneg hR.1.le k)
        (pow_lt_one₀ hR.1.le hR.2 (by omega))).mul_left (r ^ m)
      exact hg0.congr fun s ↦ by rw [← pow_mul, mul_comm k s, ← pow_add, add_comm m]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hgeom
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.1.le]
    exact mul_le_of_le_one_left (pow_nonneg hR.1.le _) (hcoeff_le s)
  rw [hsumm.tsum_eq_zero_add] at h1d
  have hterm_eq : ∀ s : ℕ,
      ‖(iteratedDeriv (s * k + m) F 0 / ((s * k + m).factorial : ℂ)) * (r : ℂ) ^ (s * k + m)‖ =
        ‖homogTaylorTerm f (s * k + m) ((r : ℂ) • y)‖ := fun s ↦ by
    rw [iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf y (s * k + m),
      norm_homogTaylorTerm_smul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hR.1.le, mul_comm]
  have h0_eq :
      ‖(iteratedDeriv (0 * k + m) F 0 / ((0 * k + m).factorial : ℂ)) * (r : ℂ) ^ (0 * k + m)‖ =
        ‖homogTaylorTerm f m ((r : ℂ) • y)‖ := by
    simpa only [zero_mul, zero_add] using hterm_eq 0
  have htail_eq :
      (∑' s : ℕ,
        ‖(iteratedDeriv ((s + 1) * k + m) F 0 / (((s + 1) * k + m).factorial : ℂ)) *
          (r : ℂ) ^ ((s + 1) * k + m)‖) =
        ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) ((r : ℂ) • y)‖ := by
    congr 1 with s
    exact hterm_eq (s + 1)
  rwa [h0_eq, htail_eq] at h1d

/-- **Sharpness of `kpLacunaryRadius k m` on bounded balanced domains (Theorem 3.2)**: for a
nontrivial complex normed space `X`, a nonempty bounded open $\mathbb{C}$-balanced domain
$G \subseteq X$, `1 ≤ k`, `m ≤ k`, and $r_0 \in (r_{k,m}, 1)$, there exist $f : X \to \mathbb{C}$
holomorphic on $G$ into `Metric.ball 0 1` with lacunary series `∑' s, homogTaylorTerm f (s*k+m) w`
and $x \in (r_0) G$ such that
`1 < ‖homogTaylorTerm f m x‖ + ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) x‖`. -/
theorem balanced_ap_bohr_sharp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    {G : Set X} (hG_open : IsOpen G) (hG_ne : G.Nonempty) (hG_bdd : Bornology.IsBounded G)
    (hG_bal : Balanced ℂ G) {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Ioo (kpLacunaryRadius k m) 1) :
    ∃ (f : X → ℂ) (x : X),
      DifferentiableOn ℂ f G ∧
      Set.MapsTo f G (Metric.ball 0 1) ∧
      (∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w)) ∧
      x ∈ ((r₀ : ℝ) : ℂ) • G ∧
      1 < ‖homogTaylorTerm f m x‖ + ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) x‖ := by
  have hR := kpLacunaryRadius_mem_Ioo (k := k) (m := m) hk hmk
  obtain ⟨y, t, L, hyG, ht, htr, hL_maps, hLy⟩ :=
    exists_mem_balanced_dual_ray hG_open hG_ne hG_bdd hG_bal hR.1.le hR.2 hr₀.1
  obtain ⟨a, ha, hgt⟩ := exists_mem_Ico_kpMoebius_gt_one hk hmk htr
  obtain ⟨hh_diff, hh_maps, hsum, hap⟩ := lacunaryMoebius_comp_clm_props hk ha hL_maps
  let h : X → ℂ := fun w ↦ lacunaryMoebius m k a (L w)
  let x : X := ((r₀ : ℝ) : ℂ) • y
  have hx_mem : x ∈ ((r₀ : ℝ) : ℂ) • G := Set.smul_mem_smul_set hyG
  have hLx : L x = ((t * r₀ : ℝ) : ℂ) := by
    dsimp only [x]
    rw [map_smul, hLy, smul_eq_mul, ← Complex.ofReal_mul, mul_comm]
  let u : ℝ := t * r₀
  have hu_pos : 0 < u := hR.1.trans htr.1
  have hu_lt : u < 1 := htr.2
  have hurk_lt : u ^ k < 1 := pow_lt_one₀ hu_pos.le hu_lt (by omega)
  have haurk_nn : 0 ≤ a * u ^ k := mul_nonneg ha.1 (pow_nonneg hu_pos.le k)
  have haurk_lt : a * u ^ k < 1 :=
    (mul_le_of_le_one_left (pow_nonneg hu_pos.le k) ha.2.le).trans_lt hurk_lt
  have hm_norm : ‖homogTaylorTerm h m x‖ = a * u ^ m := by
    have h0 := hap x 0
    simp only [zero_mul, zero_add, ↓reduceIte, hLx] at h0
    rw [h0, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.1,
      Real.norm_of_nonneg hu_pos.le]
  have ha2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hs_norm : ∀ s : ℕ,
      ‖homogTaylorTerm h ((s + 1) * k + m) x‖ = (1 - a ^ 2) * a ^ s * u ^ ((s + 1) * k + m) :=
    fun s ↦ by
      have hs := hap x (s + 1)
      rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, hLx] at hs
      rw [hs, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha2_nn, Real.norm_of_nonneg ha.1,
        Real.norm_of_nonneg hu_pos.le]
  have htsum : (∑' s : ℕ, ‖homogTaylorTerm h ((s + 1) * k + m) x‖) =
      u ^ m * (u ^ k * (1 - a ^ 2) / (1 - a * u ^ k)) := by
    have hfun : (fun s : ℕ ↦ ‖homogTaylorTerm h ((s + 1) * k + m) x‖) =
        fun s : ℕ ↦ (u ^ m * u ^ k * (1 - a ^ 2)) * (a * u ^ k) ^ s := by
      ext s
      rw [hs_norm s]
      dsimp only [u]
      simp only [mul_pow, ← pow_mul, show (s + 1) * k + m = m + k + k * s by ring, pow_add]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one haurk_nn haurk_lt]
    ring
  refine ⟨h, x, hh_diff, hh_maps, hsum, hx_mem, ?_⟩
  rw [hm_norm, htsum]
  dsimp only [u]
  linarith [hgt, mul_add ((t * r₀) ^ m) a
    ((t * r₀) ^ k * (1 - a ^ 2) / (1 - a * (t * r₀) ^ k)), mul_comm ((t * r₀) ^ m) a]

end UnrefinedBanachBohr

/-! ### 3. Refined Lacunary Bohr Inequality on Balanced Domains (Theorem 3.4 & Corollary 3.1) -/

section RefinedBanachApBohr

/-- Radial refined arithmetic-progression Bohr functional $\mathcal{I}^f_{m,k}(r)$ at scale
$r \in [0, 1)$ and point $x = r y \in r G$ from Theorem 3.4 (`arXiv:2303.08855v1`). -/
@[expose] noncomputable def balancedApFunctional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (m k : ℕ) (f : X → ℂ) (r : ℝ) (x : X) : ℝ :=
  ‖homogTaylorTerm f m x‖ +
    (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) x‖) +
    (1 / (r ^ m + ‖homogTaylorTerm f m x‖) + r ^ ((k : ℤ) - (m : ℤ)) / (1 - r ^ k)) *
      (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) x‖ ^ 2)

/-- Unfolding formula for `balancedApFunctional`. -/
theorem balancedApFunctional_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m k : ℕ) (f : X → ℂ) (r : ℝ) (x : X) :
    balancedApFunctional m k f r x =
      ‖homogTaylorTerm f m x‖ +
        (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) x‖) +
        (1 / (r ^ m + ‖homogTaylorTerm f m x‖) + r ^ ((k : ℤ) - (m : ℤ)) / (1 - r ^ k)) *
          (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) x‖ ^ 2) := rfl

/-- **Refined arithmetic-progression Bohr inequality on balanced domains (Theorem 3.4)**: for
`1 ≤ k`, `m ≤ k`, a nonempty open $\mathbb{C}$-balanced domain $G \subseteq X$,
$f : X \to \mathbb{C}$ holomorphic on $G$ into `Metric.closedBall 0 1` with lacunary series
`∑' s, homogTaylorTerm f (s * k + m) w`, any ray direction $y \in G$, and any scale $r \in [0, 1)$
with $r \le R_{k,m}(\|D^m f(0)(y^m) / m!\|)$, writing $x = r y \in r G$, we have
`balancedApFunctional m k f r x ≤ 1`. -/
theorem balanced_ap_refined_bohr_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : Set X} (hG_bal : Balanced ℂ G)
    {k m : ℕ} (hk : 1 ≤ k) {f : X → ℂ}
    (hmaps : Set.MapsTo f G (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {y : X} (hy : y ∈ G) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hr_le : r ≤ refinedLacunaryRadius k m ‖homogTaylorTerm f m y‖) :
    balancedApFunctional m k f r ((r : ℂ) • y) ≤ 1 := by
  rw [balancedApFunctional_def]
  let c : ℕ → ℂ := fun s ↦ homogTaylorTerm f (s * k + m) y
  let F : ℂ → ℂ := fun ζ ↦ f (ζ • y)
  have hF_maps : Set.MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    balanced_slice_mapsTo_closedBall hG_bal hy hmaps
  have hF_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun s : ℕ ↦ c s * ζ ^ (s * k + m)) (F ζ) :=
    fun ζ hζ ↦ hasSum_slice_ap_of_balanced hG_bal hsum hy hζ
  obtain ⟨_, _, hc0_le⟩ := norm_ap_initial_le_one hk hF_maps hF_sum
  have hc0 : c 0 = homogTaylorTerm f m y := by dsimp [c]; simp
  have hap := apLacunary_refined_bohr_le hk hF_maps hF_sum hr
  have hmaj := refinedLacunaryMajorant_le_one (k := k) (m := m) hk (norm_nonneg (c 0)) hc0_le
    hr.1 (hc0.symm ▸ hr_le)
  have hm_val : ‖homogTaylorTerm f m ((r : ℂ) • y)‖ = ‖c 0‖ * r ^ m := by
    rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, hc0, mul_comm]
  have hlin_val : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) ((r : ℂ) • y)‖) =
      ∑' s : ℕ, ‖c (s + 1)‖ * r ^ ((s + 1) * k + m) := by
    congr 1 with s
    rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_comm]
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · have htail0 : ∀ s : ℕ, ‖c (s + 1)‖ * (0 : ℝ) ^ ((s + 1) * k + m) = 0 := fun s ↦ by
      have hpos : (s + 1) * k + m ≠ 0 := Nat.ne_of_gt
        (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos s) hk) m)
      rw [zero_pow hpos, mul_zero]
    have hsq0 : ∀ s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) (((0 : ℝ) : ℂ) • y)‖ ^ 2 = 0 :=
      fun s ↦ by
        have hpos : (s + 1) * k + m ≠ 0 := Nat.ne_of_gt
          (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos s) hk) m)
        rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg le_rfl,
          zero_pow hpos, zero_mul, zero_pow two_ne_zero]
    rw [hm_val, hlin_val]
    simp only [htail0, hsq0, tsum_zero, add_zero, mul_zero]
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hc0_le
    · simp [zero_pow hm0]
  · have hsq_val : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) ((r : ℂ) • y)‖ ^ 2) =
        r ^ m * ∑' s : ℕ, ‖c (s + 1)‖ ^ 2 * r ^ (2 * (s + 1) * k + m) := by
      rw [← tsum_mul_left]
      congr 1 with s
      rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow,
        ← pow_mul, mul_left_comm (r ^ m), ← pow_add,
        show m + (2 * (s + 1) * k + m) = 2 * ((s + 1) * k + m) by ring]
      dsimp only [c]
      ring
    have hwt_val : (1 / (r ^ m + ‖homogTaylorTerm f m ((r : ℂ) • y)‖) +
          r ^ ((k : ℤ) - (m : ℤ)) / (1 - r ^ k)) *
          (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) ((r : ℂ) • y)‖ ^ 2) =
        (1 / (1 + ‖c 0‖) + r ^ k / (1 - r ^ k)) *
          ∑' s : ℕ, ‖c (s + 1)‖ ^ 2 * r ^ (2 * (s + 1) * k + m) := by
      rw [hm_val, hsq_val, ← mul_assoc]
      congr 1
      have hrm_ne : r ^ m ≠ 0 := (pow_pos hr_pos m).ne'
      have hden_ne : r ^ m + ‖c 0‖ * r ^ m ≠ 0 := by
        have : 0 < r ^ m * (1 + ‖c 0‖) := mul_pos (pow_pos hr_pos m) (by positivity)
        linarith [mul_add (r ^ m) 1 ‖c 0‖, mul_comm ‖c 0‖ (r ^ m)]
      have h1c_ne : 1 + ‖c 0‖ ≠ 0 := by positivity
      have h1rk_ne : 1 - r ^ k ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr.2 (by omega))).ne'
      have hzpow : r ^ ((k : ℤ) - (m : ℤ)) = r ^ k / r ^ m := by
        rw [zpow_sub₀ hr_pos.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv]
      rw [add_mul]
      congr 1
      · field_simp [hrm_ne, hden_ne, h1c_ne]
      · rw [hzpow]
        field_simp [hrm_ne, h1rk_ne]
    rw [hwt_val, hlin_val, hm_val]
    linarith [hap, hmaj, mul_comm ‖c 0‖ (r ^ m)]

/-- **Sharpness of `refinedLacunaryRadius k m a` on bounded balanced domains (Theorem 3.4)**:
for `[Nontrivial X]`, a nonempty bounded open $\mathbb{C}$-balanced domain $G \subseteq X$,
`1 ≤ k`, `m ≤ k`, `a ∈ [0, 1)`, and any $r_0 \in (R_{k,m}(a), 1)$, there exist
$f : X \to \mathbb{C}$ holomorphic on $G$ into `Metric.ball 0 1` with lacunary series
`∑' s, homogTaylorTerm f (s*k+m) w`, $y \in G$ (with `‖homogTaylorTerm f m y‖ = a`), and
$x = r_0 y \in r_0 G$ such that `1 < balancedApFunctional m k f r₀ x`. -/
theorem balanced_ap_refined_radius_sharp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {G : Set X} (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    (hG_bdd : Bornology.IsBounded G) (hG_bal : Balanced ℂ G) {k m : ℕ} (hk : 1 ≤ k)
    {a r₀ : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (hr₀ : r₀ ∈ Set.Ioo (refinedLacunaryRadius k m a) 1) :
    ∃ (f : X → ℂ) (y : X),
      DifferentiableOn ℂ f G ∧
      Set.MapsTo f G (Metric.ball 0 1) ∧
      (∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w)) ∧
      y ∈ G ∧
      ‖homogTaylorTerm f m y‖ = a ∧
      1 < balancedApFunctional m k f r₀ ((r₀ : ℂ) • y) := by
  have hR := refinedLacunaryRadius_mem_Ioo (k := k) (m := m) hk ha
  have hr₀_pos : 0 < r₀ := hR.1.trans hr₀.1
  have ha2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hgt_r₀ := one_lt_refinedLacunaryMajorant (k := k) (m := m) hk ha hr₀
  let Φ : ℝ → ℝ := fun s ↦
    a * s ^ m + s ^ m * (s ^ k * (1 - a ^ 2) / (1 - a * s ^ k)) +
      (1 / ((1 + a) * r₀ ^ m) + r₀ ^ ((k : ℤ) - (m : ℤ)) / (1 - r₀ ^ k)) *
        ((1 - a ^ 2) ^ 2 * s ^ (2 * k + 2 * m) / (1 - a ^ 2 * s ^ (2 * k)))
  have hΦ_r₀ : 1 < Φ r₀ := by
    have hmoeb := lacunaryMoebius_refined_bohr_eq m hk ha ⟨hr₀_pos.le, hr₀.2⟩
    have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    obtain ⟨htc_ap, _⟩ := iteratedDeriv_lacunaryMoebius_div_factorial m hk ha_ioo
    have hc0_norm : ‖iteratedDeriv m (lacunaryMoebius m k a) 0 / (m.factorial : ℂ)‖ = a := by
      have h0 := htc_ap 0
      simp only [zero_mul, zero_add, ↓reduceIte] at h0
      rw [h0, Complex.norm_real, Real.norm_of_nonneg ha.1]
    have hlin_sum : (∑' s : ℕ,
          ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
              (((s + 1) * k + m).factorial : ℂ)‖ *
            r₀ ^ ((s + 1) * k + m)) =
        r₀ ^ m * (r₀ ^ k * (1 - a ^ 2) / (1 - a * r₀ ^ k)) := by
      have hr₀k_lt : r₀ ^ k < 1 := pow_lt_one₀ hr₀_pos.le hr₀.2 (by omega)
      have har₀k_nn : 0 ≤ a * r₀ ^ k := mul_nonneg ha.1 (pow_nonneg hr₀_pos.le k)
      have har₀k_lt : a * r₀ ^ k < 1 :=
        (mul_le_of_le_one_left (pow_nonneg hr₀_pos.le k) ha.2.le).trans_lt hr₀k_lt
      have hfun :
          (fun s : ℕ ↦
            ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
                (((s + 1) * k + m).factorial : ℂ)‖ *
              r₀ ^ ((s + 1) * k + m)) =
          fun s : ℕ ↦ (r₀ ^ m * r₀ ^ k * (1 - a ^ 2)) * (a * r₀ ^ k) ^ s := by
        ext s
        rw [htc_ap (s + 1), ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, norm_mul,
          norm_neg, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha2_nn,
          Real.norm_of_nonneg ha.1, mul_pow, ← pow_mul, mul_comm k s,
          show (s + 1) * k + m = m + k + s * k by ring, pow_add, pow_add]
        ring
      rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one har₀k_nn har₀k_lt]
      ring
    have hquad_sum : (∑' s : ℕ,
          ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
              (((s + 1) * k + m).factorial : ℂ)‖ ^ 2 *
            r₀ ^ (2 * (s + 1) * k + m)) =
        (1 - a ^ 2) ^ 2 * r₀ ^ (2 * k + m) / (1 - a ^ 2 * r₀ ^ (2 * k)) := by
      have hr₀2k_lt : r₀ ^ (2 * k) < 1 := pow_lt_one₀ hr₀_pos.le hr₀.2 (by omega)
      have ha2r₀2k_nn : 0 ≤ a ^ 2 * r₀ ^ (2 * k) :=
        mul_nonneg (sq_nonneg a) (pow_nonneg hr₀_pos.le _)
      have ha2r₀2k_lt : a ^ 2 * r₀ ^ (2 * k) < 1 :=
        (mul_le_of_le_one_left (pow_nonneg hr₀_pos.le _) (by nlinarith [ha.1, ha.2])).trans_lt
          hr₀2k_lt
      have hfun :
          (fun s : ℕ ↦
            ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
                (((s + 1) * k + m).factorial : ℂ)‖ ^ 2 *
              r₀ ^ (2 * (s + 1) * k + m)) =
          fun s : ℕ ↦ ((1 - a ^ 2) ^ 2 * r₀ ^ (2 * k + m)) * (a ^ 2 * r₀ ^ (2 * k)) ^ s := by
        ext s
        rw [htc_ap (s + 1), ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, norm_mul,
          norm_neg, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha2_nn,
          Real.norm_of_nonneg ha.1, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
          show 2 * (s + 1) * k + m = (2 * k + m) + 2 * k * s by ring, pow_add, pow_mul]
        ring
      rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one ha2r₀2k_nn ha2r₀2k_lt]
      ring
    rw [hc0_norm, hlin_sum, hquad_sum] at hmoeb
    have hwt_r₀ :
        (1 / ((1 + a) * r₀ ^ m) + r₀ ^ ((k : ℤ) - (m : ℤ)) / (1 - r₀ ^ k)) *
          ((1 - a ^ 2) ^ 2 * r₀ ^ (2 * k + 2 * m) / (1 - a ^ 2 * r₀ ^ (2 * k))) =
        (1 / (1 + a) + r₀ ^ k / (1 - r₀ ^ k)) *
          ((1 - a ^ 2) ^ 2 * r₀ ^ (2 * k + m) / (1 - a ^ 2 * r₀ ^ (2 * k))) := by
      have hrm_ne : r₀ ^ m ≠ 0 := (pow_pos hr₀_pos m).ne'
      have h1a_ne : 1 + a ≠ 0 := by linarith [ha.1]
      have h1rk_ne : 1 - r₀ ^ k ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr₀_pos.le hr₀.2 (by omega))).ne'
      have hden_ne : 1 - a ^ 2 * r₀ ^ (2 * k) ≠ 0 :=
        (sub_pos.mpr ((mul_le_of_le_one_left (pow_nonneg hr₀_pos.le _)
          (by nlinarith [ha.1, ha.2])).trans_lt
          (pow_lt_one₀ hr₀_pos.le hr₀.2 (by omega)))).ne'
      have hzpow : r₀ ^ ((k : ℤ) - (m : ℤ)) = r₀ ^ k / r₀ ^ m := by
        rw [zpow_sub₀ hr₀_pos.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv]
      rw [hzpow, div_div, div_add_div _ _ (mul_ne_zero h1a_ne hrm_ne) (mul_ne_zero hrm_ne h1rk_ne),
        div_add_div _ _ h1a_ne h1rk_ne, div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h1a_ne hrm_ne)
          (mul_ne_zero hrm_ne h1rk_ne)) hden_ne)
          (mul_ne_zero (mul_ne_zero h1a_ne h1rk_ne) hden_ne)]
      have hpow_split : r₀ ^ (2 * k + 2 * m) = r₀ ^ (2 * k + m) * r₀ ^ m := by
        rw [← pow_add, show 2 * k + m + m = 2 * k + 2 * m by omega]
      rw [hpow_split]
      ring
    dsimp only [Φ]
    linarith [hgt_r₀, hmoeb, hwt_r₀]
  let Θ : ℝ → ℝ := fun t ↦
    a * r₀ ^ m +
      (t * r₀) ^ m * ((t * r₀) ^ k * (1 - (a / t ^ m) ^ 2) / (1 - (a / t ^ m) * (t * r₀) ^ k)) +
      (1 / ((1 + a) * r₀ ^ m) + r₀ ^ ((k : ℤ) - (m : ℤ)) / (1 - r₀ ^ k)) *
        ((1 - (a / t ^ m) ^ 2) ^ 2 * (t * r₀) ^ (2 * k + 2 * m) /
          (1 - (a / t ^ m) ^ 2 * (t * r₀) ^ (2 * k)))
  have hΘ_1 : 1 < Θ 1 := by
    have hΘ_eq : Θ 1 = Φ r₀ := by simp only [Θ, Φ, one_mul, one_pow, div_one]
    exact hΘ_eq ▸ hΦ_r₀
  have hb_cont : ContinuousAt (fun t : ℝ ↦ a / t ^ m) 1 := by
    have hpow1 : (1 : ℝ) ^ m ≠ 0 := by simp
    fun_prop (disch := assumption)
  have hΘ_cont : ContinuousAt Θ 1 := by
    have hpow1 : (1 : ℝ) ^ m ≠ 0 := by simp
    have h1 : 1 - a / (1 : ℝ) ^ m * ((1 : ℝ) * r₀) ^ k ≠ 0 := by
      simp only [one_pow, div_one, one_mul]
      exact (sub_pos.mpr ((mul_le_of_le_one_left (pow_nonneg hr₀_pos.le k) ha.2.le).trans_lt
        (pow_lt_one₀ hr₀_pos.le hr₀.2 (by omega)))).ne'
    have h2 : 1 - (a / (1 : ℝ) ^ m) ^ 2 * ((1 : ℝ) * r₀) ^ (2 * k) ≠ 0 := by
      simp only [one_pow, div_one, one_mul]
      exact (sub_pos.mpr ((mul_le_of_le_one_left (pow_nonneg hr₀_pos.le _)
        (by nlinarith [ha.1, ha.2])).trans_lt (pow_lt_one₀ hr₀_pos.le hr₀.2 (by omega)))).ne'
    dsimp only [Θ]
    fun_prop (disch := assumption)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hb_cont.tendsto (1 - a) (sub_pos.mpr ha.2))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hΘ_cont.tendsto (Θ 1 - 1) (sub_pos.mpr hΘ_1))
  let R : ℝ := max (1 / 2 : ℝ) (1 - min δ₁ δ₂ / 2)
  have hR_nn : 0 ≤ R := le_trans (by norm_num) (le_max_left _ _)
  have hR_lt1 : R < 1 := max_lt (by norm_num) (by linarith [lt_min hδ₁_pos hδ₂_pos])
  obtain ⟨y, t, L, hyG, ht, htr, hL_maps, hLy⟩ :=
    exists_mem_balanced_dual_ray hG_open hG_ne hG_bdd hG_bal hR_nn hR_lt1 hR_lt1
  have ht_gt_R : R < t := by simpa only [mul_one] using htr.1
  have hdist_lt : dist t 1 < min δ₁ δ₂ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    have h1 : 1 - min δ₁ δ₂ / 2 ≤ R := le_max_right _ _
    linarith [lt_min hδ₁_pos hδ₂_pos, h1, ht_gt_R]
  have hb_lt : a / t ^ m < 1 := by
    have hdist := hδ₁ (hdist_lt.trans_le (min_le_left _ _))
    simp only [one_pow, div_one, Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hΘ_t : 1 < Θ t := by
    have hdist := hδ₂ (hdist_lt.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  let b : ℝ := a / t ^ m
  have hb_nn : 0 ≤ b := div_nonneg ha.1 (pow_nonneg ht.1.le m)
  have hb_ico : b ∈ Set.Ico (0 : ℝ) 1 := ⟨hb_nn, hb_lt⟩
  have hb2_nn : 0 ≤ 1 - b ^ 2 := by nlinarith [hb_ico.1, hb_ico.2]
  obtain ⟨hh_diff, hh_maps, hsum, hap⟩ := lacunaryMoebius_comp_clm_props hk hb_ico hL_maps
  let h : X → ℂ := fun w ↦ lacunaryMoebius m k b (L w)
  have htm_ne : t ^ m ≠ 0 := (pow_pos ht.1 m).ne'
  have hm_y_norm : ‖homogTaylorTerm h m y‖ = a := by
    have h0 := hap y 0
    simp only [zero_mul, zero_add, ↓reduceIte, hLy] at h0
    rw [h0, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb_nn,
      Real.norm_of_nonneg ht.1.le]
    exact div_mul_cancel₀ a htm_ne
  let x : X := (r₀ : ℂ) • y
  let u : ℝ := t * r₀
  have hu_pos : 0 < u := mul_pos ht.1 hr₀_pos
  have hu_lt : u < 1 := (mul_le_of_le_one_left hr₀_pos.le ht.2.le).trans_lt hr₀.2
  have hLx : L x = (u : ℂ) := by
    dsimp only [x, u]
    rw [map_smul, hLy, smul_eq_mul, ← Complex.ofReal_mul, mul_comm]
  have hurk_lt : u ^ k < 1 := pow_lt_one₀ hu_pos.le hu_lt (by omega)
  have hburk_nn : 0 ≤ b * u ^ k := mul_nonneg hb_nn (pow_nonneg hu_pos.le k)
  have hburk_lt : b * u ^ k < 1 :=
    (mul_le_of_le_one_left (pow_nonneg hu_pos.le k) hb_lt.le).trans_lt hurk_lt
  have hur2k_lt : u ^ (2 * k) < 1 := pow_lt_one₀ hu_pos.le hu_lt (by omega)
  have hb2ur2k_nn : 0 ≤ b ^ 2 * u ^ (2 * k) :=
    mul_nonneg (sq_nonneg b) (pow_nonneg hu_pos.le _)
  have hb2ur2k_lt : b ^ 2 * u ^ (2 * k) < 1 :=
    (mul_le_of_le_one_left (pow_nonneg hu_pos.le _) (by nlinarith [hb_nn, hb_lt])).trans_lt
      hur2k_lt
  have hm_x_norm : ‖homogTaylorTerm h m x‖ = a * r₀ ^ m := by
    have h0 := hap x 0
    simp only [zero_mul, zero_add, ↓reduceIte, hLx] at h0
    rw [h0, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb_nn,
      Real.norm_of_nonneg hu_pos.le]
    dsimp only [b, u]
    rw [mul_pow, ← mul_assoc, div_mul_cancel₀ a htm_ne]
  have hs_x_norm : ∀ s : ℕ,
      ‖homogTaylorTerm h ((s + 1) * k + m) x‖ = (1 - b ^ 2) * b ^ s * u ^ ((s + 1) * k + m) :=
    fun s ↦ by
      have hs := hap x (s + 1)
      rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, hLx] at hs
      rw [hs, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb2_nn, Real.norm_of_nonneg hb_nn,
        Real.norm_of_nonneg hu_pos.le]
  have hlin_x : (∑' s : ℕ, ‖homogTaylorTerm h ((s + 1) * k + m) x‖) =
      u ^ m * (u ^ k * (1 - b ^ 2) / (1 - b * u ^ k)) := by
    have hfun : (fun s : ℕ ↦ ‖homogTaylorTerm h ((s + 1) * k + m) x‖) =
        fun s : ℕ ↦ (u ^ m * u ^ k * (1 - b ^ 2)) * (b * u ^ k) ^ s := by
      ext s
      rw [hs_x_norm s]
      simp only [mul_pow, ← pow_mul, show (s + 1) * k + m = m + k + k * s by ring, pow_add]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hburk_nn hburk_lt]
    ring
  have hquad_x : (∑' s : ℕ, ‖homogTaylorTerm h ((s + 1) * k + m) x‖ ^ 2) =
      (1 - b ^ 2) ^ 2 * u ^ (2 * k + 2 * m) / (1 - b ^ 2 * u ^ (2 * k)) := by
    have hfun : (fun s : ℕ ↦ ‖homogTaylorTerm h ((s + 1) * k + m) x‖ ^ 2) =
        fun s : ℕ ↦ ((1 - b ^ 2) ^ 2 * u ^ (2 * k + 2 * m)) * (b ^ 2 * u ^ (2 * k)) ^ s := by
      ext s
      rw [hs_x_norm s]
      simp only [mul_pow, ← pow_mul, pow_add]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hb2ur2k_nn hb2ur2k_lt]
    ring
  have hfunc_eq : balancedApFunctional m k h r₀ x = Θ t := by
    rw [balancedApFunctional_def, hm_x_norm, hlin_x, hquad_x,
      show r₀ ^ m + a * r₀ ^ m = (1 + a) * r₀ ^ m by ring]
  exact ⟨h, y, hh_diff, hh_maps, hsum, hyG, hm_y_norm, hfunc_eq.symm ▸ hΘ_t⟩

/-- **Corollary 3.1 (unlabelled corollary on line 567 of `main.tex`)**: specializing Theorem 3.4 to
$m = 0, k = 1$, for every holomorphic map $f : G \to \mathbb{D}$ on a nonempty open
$\mathbb{C}$-balanced domain $G \subseteq X$, $y \in G$, and $0 \le r \le 1 / 3$, writing
$x = r y \in r G$, we have
`|f 0| + ∑' s, |D^{s+1} f(0)(x^{s+1}) / (s+1)!| + (1 / (1 + |f 0|) + r / (1 - r)) * ∑' s, |...|^2`
is at most `1`. -/
theorem balanced_unit_disk_refined_bohr_cor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : Set X} (hG_open : IsOpen G) (hG_ne : G.Nonempty) (hG_bal : Balanced ℂ G)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f G) (hmaps : Set.MapsTo f G (Metric.ball 0 1))
    {y : X} (hy : y ∈ G) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    ‖f 0‖ + (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) ((r : ℂ) • y)‖) +
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) ((r : ℂ) • y)‖ ^ 2) ≤ 1 := by
  have h0G : (0 : X) ∈ G := zero_mem_of_balanced hG_ne hG_bal
  let F : ℂ → ℂ := fun ζ ↦ f (ζ • y)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hf.comp (differentiableOn_id.smul_const y) fun _ hζ ↦ smul_mem_of_mem_ball hG_bal hy hζ
  have hF_maps : Set.MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    balanced_slice_mapsTo_closedBall hG_bal hy (hmaps.mono_right ball_subset_closedBall)
  have h1d := unitDisk_refined_bohr_tail_closedBall_le hF_diff hF_maps (N := 1) le_rfl
    ⟨hr.1, by linarith [hr.2]⟩
  simp only [Nat.sub_self, Nat.zero_div, CharP.cast_eq_zero, Real.sign_zero, zero_mul, add_zero,
    pow_one] at h1d
  have hF0 : F 0 = f 0 := by simp [F]
  have hlin_eq : (∑' n : ℕ, ‖iteratedDeriv (n + 1) F 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1)) =
      ∑' s : ℕ, ‖homogTaylorTerm f (s + 1) ((r : ℂ) • y)‖ := by
    congr 1 with s
    rw [iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf y (s + 1),
      norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_comm]
  have hquad_eq : (∑' n : ℕ, ‖iteratedDeriv (n + 1) F 0 / ((n + 1).factorial : ℂ)‖ ^ 2 *
        r ^ (2 * (n + 1))) =
      ∑' s : ℕ, ‖homogTaylorTerm f (s + 1) ((r : ℂ) • y)‖ ^ 2 := by
    congr 1 with s
    rw [iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf y (s + 1),
      norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow,
      ← pow_mul, mul_comm, mul_comm 2 (s + 1)]
  rw [hF0, hlin_eq, hquad_eq] at h1d
  have hf0_le : ‖f 0‖ ≤ 1 := (mem_ball_zero_iff.mp (hmaps h0G)).le
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have htop : ‖f 0‖ + (1 - ‖f 0‖ ^ 2) * r / (1 - r) ≤ 1 := by
    rw [← sub_nonneg]
    have hid : 1 - (‖f 0‖ + (1 - ‖f 0‖ ^ 2) * r / (1 - r)) =
        (1 - ‖f 0‖) * (1 - 2 * r - ‖f 0‖ * r) / (1 - r) := by
      field_simp [h1r.ne']
      ring
    rw [hid]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hf0_le)
      (by nlinarith [hr.1, hr.2, hf0_le])) h1r.le
  linarith

/-- The higher-dimensional Bohr radius $K^G_X(\mathbb{D})$ of a subset $G$ in a complex normed
space $X$: the supremum of radii $r \ge 0$ such that every holomorphic map
$f : G \to \mathbb{D}$ satisfies $|f(0)| + \sum_{s=1}^\infty |D^s f(0)(x^s) / s!| \le 1$ on
$r \cdot G$. -/
@[expose] noncomputable def balancedBohrRadius {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (G : Set X) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ (f : X → ℂ), DifferentiableOn ℂ f G →
    Set.MapsTo f G (Metric.ball 0 1) →
    ∀ x ∈ ((r : ℝ) : ℂ) • G, ‖f 0‖ + ∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖ ≤ 1}

/-- Unfolding formula for `balancedBohrRadius`. -/
theorem balancedBohrRadius_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (G : Set X) :
    balancedBohrRadius G =
      sSup {r : ℝ | 0 ≤ r ∧ ∀ (f : X → ℂ), DifferentiableOn ℂ f G →
        Set.MapsTo f G (Metric.ball 0 1) →
        ∀ x ∈ ((r : ℝ) : ℂ) • G, ‖f 0‖ + ∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖ ≤ 1} := rfl

/-- **Equality $K^G_X(\mathbb{D}) = 1 / 3$ for bounded open balanced domains**: on any nonempty
bounded open $\mathbb{C}$-balanced subset $G$ of a nontrivial complex normed space $X$,
`balancedBohrRadius G = 1 / 3`. -/
theorem balancedBohrRadius_eq_one_third {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {G : Set X} (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    (hG_bdd : Bornology.IsBounded G) (hG_bal : Balanced ℂ G) :
    balancedBohrRadius G = 1 / 3 := by
  have hmem : (1 / 3 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∀ (f : X → ℂ), DifferentiableOn ℂ f G →
      Set.MapsTo f G (Metric.ball 0 1) →
      ∀ x ∈ ((r : ℝ) : ℂ) • G, ‖f 0‖ + ∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖ ≤ 1} := by
    refine ⟨by norm_num, fun f hf hmaps x hx ↦ ?_⟩
    rcases Set.mem_smul_set.mp hx with ⟨y, hyG, rfl⟩
    have hcor := balanced_unit_disk_refined_bohr_cor hG_open hG_ne hG_bal hf hmaps hyG
      ⟨by norm_num, le_rfl⟩
    have hquad_nn : 0 ≤ (1 / (1 + ‖f 0‖) + (1 / 3 : ℝ) / (1 - 1 / 3)) *
        (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) (((1 / 3 : ℝ) : ℂ) • y)‖ ^ 2) :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hkp10 : kpLacunaryRadius 1 0 = 1 / 3 := by
    have h1 := kpLacunaryPoly_kpLacunaryRadius (k := 1) (m := 0) le_rfl (Nat.zero_le 1)
    simp only [kpLacunaryPoly_apply, Nat.sub_zero, pow_one, mul_one] at h1
    have hfac : (9 * kpLacunaryRadius 1 0 ^ 2 - 6 * kpLacunaryRadius 1 0 + 1) =
        (3 * kpLacunaryRadius 1 0 - 1) ^ 2 := by ring
    have hsq0 : (3 * kpLacunaryRadius 1 0 - 1) ^ 2 = 0 := by linarith
    have hlin : 3 * kpLacunaryRadius 1 0 - 1 = 0 := by nlinarith [hsq0]
    linarith
  have hupper : ∀ r ∈ {r : ℝ | 0 ≤ r ∧ ∀ (f : X → ℂ), DifferentiableOn ℂ f G →
      Set.MapsTo f G (Metric.ball 0 1) →
      ∀ x ∈ ((r : ℝ) : ℂ) • G, ‖f 0‖ + ∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖ ≤ 1},
      r ≤ 1 / 3 := by
    rintro r ⟨hr0, hfor⟩
    by_contra hr_gt
    push Not at hr_gt
    have hr_pos : 0 < r := by linarith
    let r₀ : ℝ := min r (1 / 2)
    have hr₀_pos : 0 < r₀ := lt_min hr_pos (by norm_num)
    have hr₀_ioo : r₀ ∈ Set.Ioo (kpLacunaryRadius 1 0) 1 := by
      rw [hkp10]
      exact ⟨lt_min hr_gt (by norm_num), (min_le_right r (1 / 2)).trans_lt (by norm_num)⟩
    obtain ⟨f, x, hf_diff, hf_maps, -, hx_r₀G, hsharp⟩ :=
      balanced_ap_bohr_sharp hG_open hG_ne hG_bdd hG_bal (k := 1) (m := 0) le_rfl (Nat.zero_le 1)
        hr₀_ioo
    rcases Set.mem_smul_set.mp hx_r₀G with ⟨y, hyG, rfl⟩
    let q : ℝ := r₀ / r
    have hq_nn : 0 ≤ q := div_nonneg hr₀_pos.le hr_pos.le
    have hq_le1 : q ≤ 1 := (div_le_one hr_pos).mpr (min_le_left r (1 / 2))
    let y' : X := ((q : ℝ) : ℂ) • y
    have hy'G : y' ∈ G := hG_bal.smul_mem (by
      rw [Complex.norm_real, Real.norm_of_nonneg hq_nn]; exact hq_le1) hyG
    have hx_eq : ((r : ℝ) : ℂ) • y' = ((r₀ : ℝ) : ℂ) • y := by
      dsimp only [y', q]
      rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ r₀ hr_pos.ne']
    have hx_rG : ((r₀ : ℝ) : ℂ) • y ∈ ((r : ℝ) : ℂ) • G := ⟨y', hy'G, hx_eq⟩
    have hle1 := hfor f hf_diff hf_maps (((r₀ : ℝ) : ℂ) • y) hx_rG
    rw [homogTaylorTerm_zero] at hsharp
    simp only [mul_one, add_zero] at hsharp
    linarith
  exact le_antisymm (csSup_le ⟨1 / 3, hmem⟩ hupper) (le_csSup ⟨1 / 3, hupper⟩ hmem)

end RefinedBanachApBohr

/-! ### 4. Refined Bohr Inequality for Functions Vanishing at the Origin (Theorem 3.5) -/

section OriginZeroBanachBohr

/-- Sharp radial refined Bohr functional (quadratic sum starting at $s = 2$) for holomorphic maps
$f : G \to \mathbb{D}$ vanishing at $0$, at radial scale $r \in [0, 1)$ and $x = r y \in r G$. -/
@[expose] noncomputable def balancedOriginZeroFunctional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (f : X → ℂ) (r : ℝ) (x : X) : ℝ :=
  (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖) +
    (1 / (r + ‖homogTaylorTerm f 1 x‖) + 1 / (1 - r)) *
      (∑' s : ℕ, ‖homogTaylorTerm f (s + 2) x‖ ^ 2)

/-- Unfolding formula for `balancedOriginZeroFunctional`. -/
theorem balancedOriginZeroFunctional_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → ℂ) (r : ℝ) (x : X) :
    balancedOriginZeroFunctional f r x =
      (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖) +
        (1 / (r + ‖homogTaylorTerm f 1 x‖) + 1 / (1 - r)) *
          (∑' s : ℕ, ‖homogTaylorTerm f (s + 2) x‖ ^ 2) := rfl

/-- Literal printed functional `\label{ee-3.2}` of Theorem 3.5 (`arXiv:2303.08855v1`), where the
quadratic sum starts at $s = 1$ instead of $s = 2$. -/
@[expose] noncomputable def balancedOriginZeroLiteralFunctional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (f : X → ℂ) (r : ℝ) (x : X) : ℝ :=
  (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖) +
    (1 / (r + ‖homogTaylorTerm f 1 x‖) + 1 / (1 - r)) *
      (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖ ^ 2)

/-- Unfolding formula for `balancedOriginZeroLiteralFunctional`. -/
theorem balancedOriginZeroLiteralFunctional_def {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (f : X → ℂ) (r : ℝ) (x : X) :
    balancedOriginZeroLiteralFunctional f r x =
      (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖) +
        (1 / (r + ‖homogTaylorTerm f 1 x‖) + 1 / (1 - r)) *
          (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖ ^ 2) := rfl

/-- **Refined Bohr inequality up to radius $3 / 5$ for maps vanishing at the origin (Theorem 3.5)**:
for a nonempty open $\mathbb{C}$-balanced domain $G \subseteq X$, $f : X \to \mathbb{C}$ holomorphic
on $G$ into `Metric.closedBall 0 1` with $f(0) = 0$, any $y \in G$, and any $r \in [0, 3 / 5]$,
writing $x = r y \in r G$, we have `balancedOriginZeroFunctional f r x ≤ 1`. -/
theorem balanced_origin_zero_refined_bohr_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : Set X} (hG_open : IsOpen G) (hG_ne : G.Nonempty) (hG_bal : Balanced ℂ G)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f G)
    (hmaps : Set.MapsTo f G (Metric.closedBall 0 1)) (hf0 : f 0 = 0)
    {y : X} (hy : y ∈ G) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    balancedOriginZeroFunctional f r ((r : ℂ) • y) ≤ 1 := by
  have h0G : (0 : X) ∈ G := zero_mem_of_balanced hG_ne hG_bal
  rw [balancedOriginZeroFunctional_def]
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · have h0_term : ∀ d : ℕ, ‖homogTaylorTerm f (d + 1) (((0 : ℝ) : ℂ) • y)‖ = 0 := fun d ↦ by
      rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg le_rfl,
        zero_pow (Nat.succ_ne_zero d), zero_mul]
    simp only [h0_term, tsum_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_le_one]
  · let F : ℂ → ℂ := fun ζ ↦ f (ζ • y)
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
      hf.comp (differentiableOn_id.smul_const y) fun _ hζ ↦ smul_mem_of_mem_ball hG_bal hy hζ
    have hF_maps : Set.MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) :=
      balanced_slice_mapsTo_closedBall hG_bal hy hmaps
    have hF0 : F 0 = 0 := by simp [F, hf0]
    have h1d := unitDisk_origin_zero_refined_bohr_closedBall_le hF_diff hF_maps hF0 hr
    have hlin_eq : (∑' n : ℕ, ‖iteratedDeriv (n + 1) F 0 / ((n + 1).factorial : ℂ)‖ *
          r ^ (n + 1)) =
        ∑' s : ℕ, ‖homogTaylorTerm f (s + 1) ((r : ℂ) • y)‖ := by
      congr 1 with s
      rw [iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf y (s + 1),
        norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm]
    have hquad_eq :
        (1 / (1 + ‖iteratedDeriv 1 F 0 / (Nat.factorial 1 : ℂ)‖) + r / (1 - r)) *
          (∑' n : ℕ, ‖iteratedDeriv (n + 2) F 0 / ((n + 2).factorial : ℂ)‖ ^ 2 *
            r ^ (2 * (n + 2) - 1)) =
        (1 / (r + ‖homogTaylorTerm f 1 ((r : ℂ) • y)‖) + 1 / (1 - r)) *
          (∑' s : ℕ, ‖homogTaylorTerm f (s + 2) ((r : ℂ) • y)‖ ^ 2) := by
      have hd1 : ‖iteratedDeriv 1 F 0 / (Nat.factorial 1 : ℂ)‖ = ‖homogTaylorTerm f 1 y‖ := by
        rw [iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf y 1]
      have hx1 : ‖homogTaylorTerm f 1 ((r : ℂ) • y)‖ = r * ‖homogTaylorTerm f 1 y‖ := by
        rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, pow_one]
      have hwt : (1 / (1 + ‖homogTaylorTerm f 1 y‖) + r / (1 - r)) =
          (1 / (r + r * ‖homogTaylorTerm f 1 y‖) + 1 / (1 - r)) * r := by
        have h1a : 1 + ‖homogTaylorTerm f 1 y‖ ≠ 0 := by positivity
        have h1r : 1 - r ≠ 0 := by linarith [hr.2]
        have hden : r + r * ‖homogTaylorTerm f 1 y‖ ≠ 0 := by
          have : 0 < r * (1 + ‖homogTaylorTerm f 1 y‖) := mul_pos hr_pos (by positivity)
          linarith [mul_add r 1 ‖homogTaylorTerm f 1 y‖]
        field_simp [hr_pos.ne', h1a, h1r, hden]
      rw [hd1, hx1, hwt, mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      congr 1 with s
      rw [iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf y (s + 2),
        norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow,
        ← pow_mul, mul_left_comm r _, ← pow_succ', show 2 * (s + 2) - 1 + 1 = (s + 2) * 2 by omega]
      ring
    rwa [hlin_eq, hquad_eq] at h1d

/-- **Sharpness of $3 / 5$ on bounded balanced domains (Theorem 3.5)**: for `[Nontrivial X]`, a
nonempty bounded open $\mathbb{C}$-balanced domain $G \subseteq X$, and any $r_0 \in (3 / 5, 1)$,
there exist $f : X \to \mathbb{C}$ holomorphic on $G$ into `Metric.ball 0 1` with $f(0) = 0$,
$y \in G$, and $x = r_0 y \in r_0 G$ such that `1 < balancedOriginZeroFunctional f r₀ x`. -/
theorem balanced_origin_zero_refined_bohr_sharp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {G : Set X} (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    (hG_bdd : Bornology.IsBounded G) (hG_bal : Balanced ℂ G) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Ioo (3 / 5 : ℝ) 1) :
    ∃ (f : X → ℂ) (y : X),
      DifferentiableOn ℂ f G ∧
      Set.MapsTo f G (Metric.ball 0 1) ∧
      f 0 = 0 ∧
      y ∈ G ∧
      1 < balancedOriginZeroFunctional f r₀ ((r₀ : ℂ) • y) := by
  obtain ⟨y, t, L, hyG, ht, htr, hL_maps, hLy⟩ :=
    exists_mem_balanced_dual_ray hG_open hG_ne hG_bdd hG_bal (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (by norm_num) hr₀.1
  let u : ℝ := t * r₀
  have hu_ioo : u ∈ Set.Ioo (3 / 5 : ℝ) 1 := htr
  obtain ⟨b, hb, hgt⟩ := exists_mem_Ioo_zero_sub_majorant_gt_one hu_ioo
  have hb_ico : b ∈ Set.Ico (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
  obtain ⟨hh_diff, hh_maps, _, hap⟩ :=
    lacunaryMoebius_comp_clm_props (m := 1) (k := 1) le_rfl hb_ico hL_maps
  let f : X → ℂ := fun w ↦ lacunaryMoebius 1 1 b (L w)
  let x : X := ((r₀ : ℝ) : ℂ) • y
  have hf0 : f 0 = 0 := by simp [f, lacunaryMoebius_apply]
  have hLx : L x = (u : ℂ) := by
    dsimp only [x, u]
    rw [map_smul, hLy, smul_eq_mul, ← Complex.ofReal_mul, mul_comm]
  have hu_pos : 0 < u := by linarith [hu_ioo.1]
  have hr₀_pos : 0 < r₀ := by linarith [hr₀.1]
  have hb2_nn : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hterm : ∀ s : ℕ,
      ‖homogTaylorTerm f (s + 1) x‖ =
        (if s = 0 then b else (1 - b ^ 2) * b ^ (s - 1)) * u ^ (s + 1) := fun s ↦ by
    have hs := hap x s
    rw [mul_one, hLx] at hs
    rw [hs, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
    split_ifs with hs0
    · rw [Complex.norm_real, Real.norm_of_nonneg hb.1.le]
    · rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hb2_nn, Real.norm_of_nonneg hb.1.le]
  have hf1_norm : ‖homogTaylorTerm f 1 x‖ = b * u := by
    simpa only [↓reduceIte, zero_add, pow_one] using hterm 0
  have hbu_lt : b * u < 1 := by nlinarith [hb.1, hb.2, hu_pos, hu_ioo.2]
  have hlin_sum : (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖) =
      b * u + (1 - b ^ 2) * u ^ 2 / (1 - b * u) := by
    have hgeom : Summable fun s : ℕ ↦ u ^ (s + 1) :=
      (summable_geometric_of_lt_one hu_pos.le hu_ioo.2).comp_injective (add_left_injective 1)
    have hsumm : Summable fun s : ℕ ↦ ‖homogTaylorTerm f (s + 1) x‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hgeom
      rw [hterm s]
      refine mul_le_of_le_one_left (pow_nonneg hu_pos.le _) ?_
      split_ifs with hs0
      · exact hb.2.le
      · exact (mul_le_of_le_one_left (pow_nonneg hb.1.le _) (by nlinarith [hb.1])).trans
          (pow_le_one₀ hb.1.le hb.2.le)
    rw [hsumm.tsum_eq_zero_add, hf1_norm]
    congr 1
    have hfun : (fun s : ℕ ↦ ‖homogTaylorTerm f (s + 1 + 1) x‖) =
        fun s : ℕ ↦ ((1 - b ^ 2) * u ^ 2) * (b * u) ^ s := by
      ext s
      rw [hterm (s + 1), ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, mul_pow,
        show s + 1 + 1 = 2 + s by omega, pow_add]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hb.1.le hu_pos.le) hbu_lt]
    ring
  have hb2u2_nn : 0 ≤ b ^ 2 * u ^ 2 := by positivity
  have hb2u2_lt : b ^ 2 * u ^ 2 < 1 := by nlinarith [hb.1, hb.2, hu_pos, hu_ioo.2]
  have hsq_sum : (∑' s : ℕ, ‖homogTaylorTerm f (s + 2) x‖ ^ 2) =
      (1 - b ^ 2) ^ 2 * u ^ 4 / (1 - b ^ 2 * u ^ 2) := by
    have hfun : (fun s : ℕ ↦ ‖homogTaylorTerm f (s + 2) x‖ ^ 2) =
        fun s : ℕ ↦ ((1 - b ^ 2) ^ 2 * u ^ 4) * (b ^ 2 * u ^ 2) ^ s := by
      ext s
      have hs := hterm (s + 1)
      rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel] at hs
      rw [hs, mul_pow, mul_pow, ← pow_mul, mul_pow]
      dsimp only [u]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hb2u2_nn hb2u2_lt, div_eq_mul_inv]
  refine ⟨f, y, hh_diff, hh_maps, hf0, hyG, ?_⟩
  change 1 < balancedOriginZeroFunctional f r₀ x
  rw [balancedOriginZeroFunctional_def, hlin_sum, hf1_norm, hsq_sum]
  have hru : u ≤ r₀ := by
    dsimp [u]
    nlinarith [ht.2, hr₀_pos]
  have h1r₀ : 1 - r₀ ≠ 0 := (sub_pos.mpr hr₀.2).ne'
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu_ioo.2).ne'
  have h1bu : 1 - b * u ≠ 0 := (sub_pos.mpr hbu_lt).ne'
  have h1b2u2 : 1 - b ^ 2 * u ^ 2 ≠ 0 := (sub_pos.mpr hb2u2_lt).ne'
  have hbu_nn : 0 ≤ b * u := mul_nonneg hb.1.le hu_pos.le
  have hden1 : r₀ + b * u ≠ 0 := by linarith
  have hquad_simpl : (1 / (r₀ + b * u) + 1 / (1 - r₀)) *
        ((1 - b ^ 2) ^ 2 * u ^ 4 / (1 - b ^ 2 * u ^ 2)) =
      (1 - b ^ 2) ^ 2 * u ^ 4 / ((r₀ + b * u) * (1 - r₀) * (1 - b * u)) := by
    rw [div_add_div _ _ hden1 h1r₀, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hden1 h1r₀) h1b2u2)
        (mul_ne_zero (mul_ne_zero hden1 h1r₀) h1bu)]
    ring
  have hdiff_simpl : (1 - b ^ 2) * u ^ 2 / (1 - u) - (1 - b ^ 2) * u ^ 2 / (1 - b * u) =
      (1 - b ^ 2) * (1 - b) * u ^ 3 / ((1 - u) * (1 - b * u)) := by
    rw [div_sub_div _ _ h1u h1bu, div_eq_div_iff (mul_ne_zero h1u h1bu) (mul_ne_zero h1u h1bu)]
    ring
  have hden_cmp : (r₀ + b * u) * (1 - r₀) ≤ (1 + b) * u * (1 - u) := by
    have h1 : r₀ + b * u ≤ (1 + b) * r₀ := by nlinarith [hb.1, hru]
    have h2 : r₀ * (1 - r₀) ≤ u * (1 - u) := by
      nlinarith [hu_ioo.1, hru]
    nlinarith [hb.1, sub_pos.mpr hr₀.2]
  have hquad_ge : (1 - b ^ 2) * (1 - b) * u ^ 3 / ((1 - u) * (1 - b * u)) ≤
      (1 - b ^ 2) ^ 2 * u ^ 4 / ((r₀ + b * u) * (1 - r₀) * (1 - b * u)) := by
    rw [div_le_div_iff₀ (mul_pos (sub_pos.mpr hu_ioo.2) (sub_pos.mpr hbu_lt))
      (mul_pos (mul_pos (by linarith) (sub_pos.mpr hr₀.2)) (sub_pos.mpr hbu_lt))]
    have hfac : (1 - b ^ 2) * (1 - b) * u ^ 3 * ((r₀ + b * u) * (1 - r₀) * (1 - b * u)) ≤
        (1 - b ^ 2) * (1 - b) * u ^ 3 * ((1 + b) * u * (1 - u) * (1 - b * u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hden_cmp (sub_pos.mpr hbu_lt).le)
        (mul_nonneg (mul_nonneg hb2_nn (sub_pos.mpr hb.2).le) (pow_nonneg hu_pos.le 3))
    calc
      (1 - b ^ 2) * (1 - b) * u ^ 3 * ((r₀ + b * u) * (1 - r₀) * (1 - b * u))
        ≤ (1 - b ^ 2) * (1 - b) * u ^ 3 * ((1 + b) * u * (1 - u) * (1 - b * u)) := hfac
      _ = (1 - b ^ 2) ^ 2 * u ^ 4 * ((1 - u) * (1 - b * u)) := by ring
  linarith [hgt, hquad_simpl, hdiff_simpl, hquad_ge]

end OriginZeroBanachBohr

/-! ### 5. Refined Bohr-Type Inequality for Harmonic Mappings `f = h + \bar{g}` (Theorem 3.6) -/

section HarmonicBanachBohr

/-- Component functional $A_V(x)$ of a holomorphic component $V \in \{h, g\}$ of a harmonic
mapping $f = h + \bar{g}$ on a balanced domain at radial scale $r \in [0, 1)$ and $x = r y \in r G$
from Theorem 3.6 (`arXiv:2303.08855v1`). -/
@[expose] noncomputable def harmonicBohrPart {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (m k : ℕ) (V : X → ℂ) (r : ℝ) (x : X) : ℝ :=
  balancedApFunctional m k V r x

/-- Unfolding formula for `harmonicBohrPart`. -/
theorem harmonicBohrPart_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m k : ℕ) (V : X → ℂ) (r : ℝ) (x : X) :
    harmonicBohrPart m k V r x =
      ‖homogTaylorTerm V m x‖ +
        (∑' s : ℕ, ‖homogTaylorTerm V ((s + 1) * k + m) x‖) +
        (1 / (r ^ m + ‖homogTaylorTerm V m x‖) + r ^ ((k : ℤ) - (m : ℤ)) / (1 - r ^ k)) *
          (∑' s : ℕ, ‖homogTaylorTerm V ((s + 1) * k + m) x‖ ^ 2) := rfl

/-- **Refined Bohr-type inequality for harmonic mappings $f = h + \bar{g}$ on balanced domains
(Theorem 3.6)**: for `1 ≤ k`, `m ≤ k`, a nonempty open $\mathbb{C}$-balanced domain $G \subseteq X$,
and $h, g : X \to \mathbb{C}$ holomorphic on $G$ into `Metric.closedBall 0 1` with lacunary series
`∑' s, homogTaylorTerm h (s * k + m) w` and `∑' s, homogTaylorTerm g (s * k + m) w` (forming the
harmonic mapping $f(x) = h(x) + \overline{g(x)}$), every $y \in G$ and every $r \in [0, 1)$ with
`r ≤ min (refinedLacunaryRadius k m ‖homogTaylorTerm h m y‖)`
`(refinedLacunaryRadius k m ‖homogTaylorTerm g m y‖)`
satisfy `harmonicBohrPart m k h r ((r : ℂ) • y) + harmonicBohrPart m k g r ((r : ℂ) • y) ≤ 2`. -/
theorem balanced_harmonic_refined_bohr_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : Set X} (hG_bal : Balanced ℂ G)
    {k m : ℕ} (hk : 1 ≤ k) {h g : X → ℂ}
    (hh_maps : Set.MapsTo h G (Metric.closedBall 0 1))
    (hg_maps : Set.MapsTo g G (Metric.closedBall 0 1))
    (hh_sum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm h (s * k + m) w) (h w))
    (hg_sum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm g (s * k + m) w) (g w))
    {y : X} (hy : y ∈ G) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hr_le : r ≤ min (refinedLacunaryRadius k m ‖homogTaylorTerm h m y‖)
      (refinedLacunaryRadius k m ‖homogTaylorTerm g m y‖)) :
    harmonicBohrPart m k h r ((r : ℂ) • y) + harmonicBohrPart m k g r ((r : ℂ) • y) ≤ 2 := by
  have hh_le := balanced_ap_refined_bohr_le hG_bal hk hh_maps hh_sum hy hr
    (hr_le.trans (min_le_left _ _))
  have hg_le := balanced_ap_refined_bohr_le hG_bal hk hg_maps hg_sum hy hr
    (hr_le.trans (min_le_right _ _))
  rw [harmonicBohrPart_def, harmonicBohrPart_def]
  rw [balancedApFunctional_def] at hh_le hg_le
  linarith

/-- **Sharpness of $R_{k,m}(a)$ for harmonic mappings $f = h + \bar{g}$ on bounded balanced
domains (Theorem 3.6)**: for `[Nontrivial X]`, a nonempty bounded open $\mathbb{C}$-balanced
domain $G \subseteq X$, `1 ≤ k`, `m ≤ k`, `a ∈ [0, 1)`, any unimodular constant `μ : ℂ` (`‖μ‖ = 1`),
and any $r_0 \in (R_{k,m}(a), 1)$, setting $g(x) = \bar{\mu} h(x)$ gives
$h, g \in \mathcal{H}(G, \mathbb{D})$ and $y \in G$ with `‖homogTaylorTerm h m y‖ = a`,
`‖homogTaylorTerm g m y‖ = a`, and
`2 < harmonicBohrPart m k h r₀ ((r₀ : ℂ) • y) + harmonicBohrPart m k g r₀ ((r₀ : ℂ) • y)`. -/
theorem balanced_harmonic_refined_bohr_sharp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {G : Set X} (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    (hG_bdd : Bornology.IsBounded G) (hG_bal : Balanced ℂ G) {k m : ℕ} (hk : 1 ≤ k)
    {a r₀ : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (hr₀ : r₀ ∈ Set.Ioo (refinedLacunaryRadius k m a) 1)
    {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ∃ (h g : X → ℂ) (y : X),
      DifferentiableOn ℂ h G ∧
      DifferentiableOn ℂ g G ∧
      Set.MapsTo h G (Metric.ball 0 1) ∧
      Set.MapsTo g G (Metric.ball 0 1) ∧
      (∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm h (s * k + m) w) (h w)) ∧
      (∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm g (s * k + m) w) (g w)) ∧
      y ∈ G ∧
      ‖homogTaylorTerm h m y‖ = a ∧
      ‖homogTaylorTerm g m y‖ = a ∧
      2 < harmonicBohrPart m k h r₀ ((r₀ : ℂ) • y) +
        harmonicBohrPart m k g r₀ ((r₀ : ℂ) • y) := by
  obtain ⟨h, y, hh_diff, hh_maps, hh_sum, hyG, hh_m, hsharp⟩ :=
    balanced_ap_refined_radius_sharp hG_open hG_ne hG_bdd hG_bal hk ha hr₀
  let c : ℂ := star μ
  have hc_norm : ‖c‖ = 1 := by simp [c, hμ]
  let g : X → ℂ := fun w ↦ c * h w
  have hg_diff : DifferentiableOn ℂ g G := hh_diff.const_mul c
  have hg_maps : Set.MapsTo g G (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, hc_norm, one_mul]
    exact mem_ball_zero_iff.mp (hh_maps hw)
  have hterm_g : ∀ (d : ℕ) (w : X), homogTaylorTerm g d w = c * homogTaylorTerm h d w := by
    intro d w
    have h0G : (0 : X) ∈ G := zero_mem_of_balanced hG_ne hG_bal
    rw [← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hg_diff w d,
      ← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hh_diff w d]
    have hslice : (fun ζ : ℂ ↦ g (ζ • w)) = fun ζ : ℂ ↦ c * h (ζ • w) := rfl
    rw [hslice, iteratedDeriv_const_mul_field, mul_div_assoc]
  have hg_sum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm g (s * k + m) w) (g w) :=
    fun w hw ↦ ((hh_sum w hw).mul_left c).congr_fun fun s ↦ hterm_g (s * k + m) w
  have hg_m : ‖homogTaylorTerm g m y‖ = a := by
    rw [hterm_g m y, norm_mul, hc_norm, one_mul, hh_m]
  have hpart_eq : harmonicBohrPart m k g r₀ ((r₀ : ℂ) • y) =
      harmonicBohrPart m k h r₀ ((r₀ : ℂ) • y) := by
    rw [harmonicBohrPart_def, harmonicBohrPart_def]
    simp only [hterm_g, norm_mul, hc_norm, one_mul]
  refine ⟨h, g, y, hh_diff, hg_diff, hh_maps, hg_maps, hh_sum, hg_sum, hyG, hh_m, hg_m, ?_⟩
  rw [hpart_eq]
  change 2 < balancedApFunctional m k h r₀ ((r₀ : ℂ) • y) +
    balancedApFunctional m k h r₀ ((r₀ : ℂ) • y)
  linarith [hsharp]

end HarmonicBanachBohr

/-! ### 6. Section 3 Errata Counterexamples and Infinite-Dimensional Non-Vacuity -/

section Section3CounterexamplesAndNonVacuity

/-- **Counterexample 6 (`errata_balanced_ray_norm_vs_gauge`)**: on the scaled open ball
$G = B(0, 3) \subset \mathbb{C}$, the map $f(z) = z / 3$ maps $G$ holomorphically into
$\mathbb{D}$ with $f(0) = 0$ and Taylor series `∑' s, homogTaylorTerm f (s * 1 + 0) w`; at
$y = 27 / 10 \in G$ and radial scale $r = 1 / 3$, we have $x = r y = 9 / 10 \in (1 / 3) G$ and
`balancedApFunctional 0 1 f (1 / 3) x = 87 / 200 ≤ 1`, whereas replacing the radial scale
$r = 1 / 3$ by `‖x‖ = 9 / 10` evaluates `balancedApFunctional 0 1 f ‖x‖ x = 6 / 5 > 1`. -/
theorem errata_balanced_ray_norm_vs_gauge :
    let G : Set ℂ := Metric.ball 0 3
    let f : ℂ → ℂ := fun z ↦ z / 3
    let x : ℂ := ((9 / 10 : ℝ) : ℂ)
    IsOpen G ∧ G.Nonempty ∧ Bornology.IsBounded G ∧ Balanced ℂ G ∧
      DifferentiableOn ℂ f G ∧
      Set.MapsTo f G (Metric.ball 0 1) ∧
      (∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 1 + 0) w) (f w)) ∧
      x ∈ ((1 / 3 : ℝ) : ℂ) • G ∧
      1 < balancedApFunctional 0 1 f ‖x‖ x := by
  intro G f x
  have hG_open : IsOpen G := isOpen_ball
  have hG_ne : G.Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
  have hG_bdd : Bornology.IsBounded G := isBounded_ball
  have hG_bal : Balanced ℂ G := fun a ha ↦ balanced_ball_zero a ha
  have hf_diff : DifferentiableOn ℂ f G := (differentiable_id.div_const 3).differentiableOn
  have hf_maps : Set.MapsTo f G (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    simp only [f, norm_div, Complex.norm_ofNat]
    linarith
  have hx_mem : x ∈ ((1 / 3 : ℝ) : ℂ) • G := by
    refine ⟨((27 / 10 : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    · simp only [x, smul_eq_mul, ← Complex.ofReal_mul]
      norm_num
  have hx_norm : ‖x‖ = 9 / 10 := by simp [x]
  have h0G : (0 : ℂ) ∈ G := mem_ball_self (by norm_num)
  have hterm : ∀ (w : ℂ) (d : ℕ), homogTaylorTerm f d w = if d = 1 then w / 3 else 0 :=
    fun w d ↦ by
      rw [← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf_diff w d]
      have hslice : (fun ζ : ℂ ↦ f (ζ • w)) = fun ζ : ℂ ↦ (w / 3) * ζ ^ 1 := by
        ext ζ; simp [f, smul_eq_mul]; ring
      rw [hslice]
      have hsum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
          HasSum (fun n : ℕ ↦ (if n = 1 then w / 3 else 0) * ζ ^ n) ((w / 3) * ζ ^ 1) :=
        fun ζ _ ↦ by
          have h1 := hasSum_single (f := fun n : ℕ ↦ (if n = 1 then w / 3 else 0) * ζ ^ n) 1
            fun n hn ↦ by rw [ite_eq_right hn, zero_mul]
          simpa only [↓reduceIte] using h1
      exact Complex.taylorCoeffZero_def (fun ζ : ℂ ↦ (w / 3) * ζ ^ 1) d ▸
        Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum d
  have hf_sum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 1 + 0) w) (f w) := by
    intro w _
    have h1 : HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 1 + 0) w)
        (homogTaylorTerm f (1 * 1 + 0) w) :=
      hasSum_single 1 fun s hs ↦ by rw [mul_one, add_zero, hterm w s, ite_eq_right hs]
    simpa only [mul_one, add_zero, hterm w 1, ↓reduceIte] using h1
  refine ⟨hG_open, hG_ne, hG_bdd, hG_bal, hf_diff, hf_maps, hf_sum, hx_mem, ?_⟩
  rw [balancedApFunctional_def, hterm x 0, ite_eq_right one_ne_zero.symm, norm_zero, hx_norm]
  have htsum1 : (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖) = 3 / 10 := by
    have hsingle : (fun s : ℕ ↦ ‖homogTaylorTerm f (s + 1) x‖) =
        fun s : ℕ ↦ if s = 0 then (3 / 10 : ℝ) else 0 := by
      ext s
      rw [hterm x (s + 1)]
      rcases eq_or_ne s 0 with rfl | hs
      · simp [x]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_right hs, norm_zero]
    rw [hsingle, tsum_ite_eq]
  have htsum2 : (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖ ^ 2) = (3 / 10) ^ 2 := by
    have hsingle : (fun s : ℕ ↦ ‖homogTaylorTerm f (s + 1) x‖ ^ 2) =
        fun s : ℕ ↦ if s = 0 then (3 / 10 : ℝ) ^ 2 else 0 := by
      ext s
      rw [hterm x (s + 1)]
      rcases eq_or_ne s 0 with rfl | hs
      · simp [x]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_right hs, norm_zero, zero_pow two_ne_zero]
    rw [hsingle, tsum_ite_eq]
  have hzpow : (9 / 10 : ℝ) ^ (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 9 / 10 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    norm_num
  simp only [mul_one, add_zero, pow_zero]
  rw [htsum1, htsum2, hzpow]
  norm_num

/-- **Counterexample 7 (`errata_origin_zero_quad_starts_at_one`)**: on
$G = \mathbb{D} \subset \mathbb{C}$, the identity map $f(z) = z$ satisfies all hypotheses of
Theorem 3.5, yet at interior point $y = 9 / 10 \in G$, radial scale
$r = 3 / 5$, and $x = (3 / 5) y = 27 / 50 \in (3 / 5) G$, starting the quadratic sum at $s = 1$
(as printed in `\label{ee-3.2}`) yields
`balancedOriginZeroLiteralFunctional f (3 / 5) x = 28971 / 19000 > 1`, whereas starting at
$s = 2$ yields `balancedOriginZeroFunctional f (3 / 5) x = 27 / 50 ≤ 1`. -/
theorem errata_origin_zero_quad_starts_at_one :
    let G : Set ℂ := Metric.ball 0 1
    let f : ℂ → ℂ := id
    let y : ℂ := ((9 / 10 : ℝ) : ℂ)
    let x : ℂ := ((3 / 5 : ℝ) : ℂ) • y
    IsOpen G ∧ G.Nonempty ∧ Bornology.IsBounded G ∧ Balanced ℂ G ∧
      DifferentiableOn ℂ f G ∧
      Set.MapsTo f G G ∧
      f 0 = 0 ∧
      (∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s + 1) w) (f w)) ∧
      y ∈ G ∧
      x = ((3 / 5 : ℝ) : ℂ) • y ∧
      x ∈ ((3 / 5 : ℝ) : ℂ) • G ∧
      1 < balancedOriginZeroLiteralFunctional f (3 / 5) x ∧
      balancedOriginZeroFunctional f (3 / 5) x ≤ 1 := by
  intro G f y x
  have hG_open : IsOpen G := isOpen_ball
  have hG_ne : G.Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hG_bdd : Bornology.IsBounded G := isBounded_ball
  have hG_bal : Balanced ℂ G := fun a ha ↦ balanced_ball_zero a ha
  have h0G : (0 : ℂ) ∈ G := mem_ball_self one_pos
  have hf_diff : DifferentiableOn ℂ f G := differentiableOn_id
  have hf_maps : Set.MapsTo f G G := mapsTo_id G
  have hterm : ∀ (w : ℂ) (d : ℕ), homogTaylorTerm f d w = if d = 1 then w else 0 :=
    fun w d ↦ by
      rw [← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0G hf_diff w d]
      have hslice : (fun ζ : ℂ ↦ f (ζ • w)) = fun ζ : ℂ ↦ w * ζ ^ 1 := by
        ext ζ; simp [f, smul_eq_mul, mul_comm]
      rw [hslice]
      have hsum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
          HasSum (fun n : ℕ ↦ (if n = 1 then w else 0) * ζ ^ n) (w * ζ ^ 1) :=
        fun ζ _ ↦ by
          have h1 := hasSum_single (f := fun n : ℕ ↦ (if n = 1 then w else 0) * ζ ^ n) 1
            fun n hn ↦ by rw [ite_eq_right hn, zero_mul]
          simpa only [↓reduceIte] using h1
      exact Complex.taylorCoeffZero_def (fun ζ : ℂ ↦ w * ζ ^ 1) d ▸
        Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum d
  have hf_sum : ∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s + 1) w) (f w) := by
    intro w _
    have h1 : HasSum (fun s : ℕ ↦ homogTaylorTerm f (s + 1) w) (homogTaylorTerm f 1 w) :=
      hasSum_single 0 fun s hs ↦ by rw [hterm w (s + 1), ite_eq_right (by omega)]
    rw [hterm w 1, ite_eq_left rfl] at h1
    exact h1
  have hy_mem : y ∈ G := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hx_mem : x ∈ ((3 / 5 : ℝ) : ℂ) • G := Set.smul_mem_smul_set hy_mem
  have hx_norm : ‖x‖ = 27 / 50 := by
    dsimp only [x, y]
    rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have htsum1 : (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖) = 27 / 50 := by
    have hsingle : (fun s : ℕ ↦ ‖homogTaylorTerm f (s + 1) x‖) =
        fun s : ℕ ↦ if s = 0 then (27 / 50 : ℝ) else 0 := by
      ext s
      rw [hterm x (s + 1)]
      rcases eq_or_ne s 0 with rfl | hs
      · simp [hx_norm]
      · rw [ite_eq_right (by omega), ite_eq_right hs, norm_zero]
    rw [hsingle, tsum_ite_eq]
  have htsum_sq1 : (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) x‖ ^ 2) = (27 / 50) ^ 2 := by
    have hsingle : (fun s : ℕ ↦ ‖homogTaylorTerm f (s + 1) x‖ ^ 2) =
        fun s : ℕ ↦ if s = 0 then (27 / 50 : ℝ) ^ 2 else 0 := by
      ext s
      rw [hterm x (s + 1)]
      rcases eq_or_ne s 0 with rfl | hs
      · simp [hx_norm]
      · rw [ite_eq_right (by omega), ite_eq_right hs, norm_zero, zero_pow two_ne_zero]
    rw [hsingle, tsum_ite_eq]
  have htsum_sq2 : (∑' s : ℕ, ‖homogTaylorTerm f (s + 2) x‖ ^ 2) = 0 := by
    have heq : (fun s : ℕ ↦ ‖homogTaylorTerm f (s + 2) x‖ ^ 2) = fun _ ↦ 0 := funext fun s ↦ by
      rw [hterm x (s + 2), ite_eq_right (by omega), norm_zero, zero_pow two_ne_zero]
    rw [heq, tsum_zero]
  refine ⟨hG_open, hG_ne, hG_bdd, hG_bal, hf_diff, hf_maps, rfl, hf_sum, hy_mem, rfl, hx_mem, ?_,
    ?_⟩
  · have hval : balancedOriginZeroLiteralFunctional f (3 / 5) x = 28971 / 19000 := by
      rw [balancedOriginZeroLiteralFunctional_def, htsum1, hterm x 1, ite_eq_left rfl, hx_norm,
        htsum_sq1]
      norm_num
    linarith
  · have hval : balancedOriginZeroFunctional f (3 / 5) x = 27 / 50 := by
      rw [balancedOriginZeroFunctional_def, htsum1, hterm x 1, ite_eq_left rfl, hx_norm,
        htsum_sq2]
      norm_num
    linarith

/-- **Infinite-dimensional Hilbert space non-vacuity benchmark**: on the open unit ball
`G = Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1` of the infinite-dimensional complex Hilbert
sequence space $\ell^2(\mathbb{N}; \mathbb{C})$, the lacunary Möbius composition
$f(x) = W_{1, 2, 1/2}(x_0)$ satisfies *all* hypotheses of Theorem 3.4
(`balanced_ap_refined_bohr_le`) and Theorem 3.6 (`balanced_harmonic_refined_bohr_le`), and at
$y = \frac{1}{2} e_0 \in G$ and $r = \frac{1}{2} \le R_{2,1}(1 / 4)$ achieves
`balancedApFunctional 1 2 f (1 / 2) ((1 / 2 : ℂ) • y) ≤ 1`. -/
theorem nonvacuity_hilbert_ball_moebius :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let G : Set H := Metric.ball 0 1
    let L : H →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
    let f : H → ℂ := fun x ↦ lacunaryMoebius 1 2 (1 / 2) (L x)
    let y : H := ((1 / 2 : ℝ) : ℂ) • lp.single 2 0 (1 : ℂ)
    IsOpen G ∧ G.Nonempty ∧ Bornology.IsBounded G ∧ Balanced ℂ G ∧
      DifferentiableOn ℂ f G ∧
      Set.MapsTo f G (Metric.ball 0 1) ∧
      (∀ w ∈ G, HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 2 + 1) w) (f w)) ∧
      y ∈ G ∧
      (1 / 2 : ℝ) ≤ refinedLacunaryRadius 2 1 ‖homogTaylorTerm f 1 y‖ ∧
      balancedApFunctional 1 2 f (1 / 2) (((1 / 2 : ℝ) : ℂ) • y) ≤ 1 := by
  intro H G L f y
  have hG_open : IsOpen G := isOpen_ball
  have hG_ne : G.Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hG_bdd : Bornology.IsBounded G := isBounded_ball
  have hG_bal : Balanced ℂ G := fun a ha ↦ balanced_ball_zero a ha
  have hL_maps : Set.MapsTo L G (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) w 0).trans_lt hw
  have ha : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hf_diff, hf_maps, hsum, hap⟩ :=
    lacunaryMoebius_comp_clm_props (m := 1) (k := 2) (by omega) ha hL_maps
  have hy_norm : ‖y‖ = 1 / 2 := by
    dsimp only [y]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
  have hyG : y ∈ G := by
    rw [mem_ball_zero_iff, hy_norm]
    norm_num
  have hLy : L y = ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [L, y]
    rw [map_smul]
    change ((1 / 2 : ℝ) : ℂ) * ((lp.single 2 0 (1 : ℂ) : H) 0) = ((1 / 2 : ℝ) : ℂ)
    rw [lp.single_apply_self, mul_one]
  have hm_norm : ‖homogTaylorTerm f 1 y‖ = 1 / 4 := by
    have h0 := hap y 0
    simp only [zero_mul, zero_add, ↓reduceIte, hLy, pow_one] at h0
    rw [h0, norm_mul]
    norm_num
  have hle_rad : (1 / 2 : ℝ) ≤ refinedLacunaryRadius 2 1 ‖homogTaylorTerm f 1 y‖ := by
    rw [hm_norm]
    have hneg : refinedLacunaryPoly 2 1 (1 / 4) (1 / 2) ≤ 0 := by
      simp only [refinedLacunaryPoly_apply]
      norm_num
    exact (refinedLacunaryPoly_nonpos_iff (k := 2) (m := 1) (by omega)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mp hneg
  have hle1 := balanced_ap_refined_bohr_le hG_bal (k := 2) (m := 1) (by omega)
    (hf_maps.mono_right ball_subset_closedBall) hsum hyG ⟨by norm_num, by norm_num⟩ hle_rad
  exact ⟨hG_open, hG_ne, hG_bdd, hG_bal, hf_diff, hf_maps, hsum, hyG, hle_rad, hle1⟩

end Section3CounterexamplesAndNonVacuity

end Papers.arxiv_2303_08855
