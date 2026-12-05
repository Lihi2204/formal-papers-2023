module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Jung
public import Papers.arxiv_2306_07076.QuantileInfimum

import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Minimal Enclosing Disk, Jung Diameter Bounds, and Lebesgue Differentiation

Formalizes Corollary 2.4 (3) (`corapplica1` (3), `\eqref{tctrois}`, `\eqref{tctroisbis}`),
Remark 2.9 (`jungth`), and Remark 2.11 (Lebesgue differentiation of disk masses) in Section 2 of
Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic
Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksMinEnclosingRadius`,
  `Papers.arxiv_2306_07076.pksUpperBoundThree`:
  minimal enclosing disk radius $R_0(K) = \inf_{z \in \mathbb{R}^2} i_K(z)$ and compact-support
  critical-time bound $T^*_{c_3}(R_0, M)$.
* `Papers.arxiv_2306_07076.pksMinEnclosingRadius_eq_circumcenter`,
  `Papers.arxiv_2306_07076.half_diam_le_pksMinEnclosingRadius`,
  `Papers.arxiv_2306_07076.pksMinEnclosingRadius_le_diam`,
  `Papers.arxiv_2306_07076.pksMinEnclosingRadius_sq_le_jung`,
  `Papers.arxiv_2306_07076.pksMinEnclosingRadius_le_jung`:
  circumcenter attainment and planar Jung inequalities $R_0 \le D / \sqrt{3}$.
* `Papers.arxiv_2306_07076.pksCriticalTimeAt_le_circumradius_bound`,
  `Papers.arxiv_2306_07076.pksRadialQuantile_one_le_circumradius`,
  `Papers.arxiv_2306_07076.pksRadialQuantile_one_eq_circumradius`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint_le_circumradius_bound`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo_le_pksUpperBoundThree`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundThree`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksUpperBoundThree`,
  `Papers.arxiv_2306_07076.pksUpperBoundThree_le_jung_bound`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_jung_bound`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_jung_bound`:
  both proofs of $T^* \le T^*_c \le T^*_{c_2} \le T^*_{c_3}$ and Jung diameter bounds.
* `Papers.arxiv_2306_07076.ae_tendsto_pksDiskMass_div_ball_measure`:
  Lebesgue differentiation $\mathcal{M}_z(\rho) / |B(z, \rho)| \to n_0(z)$ for a.e.
  $z \in \mathbb{R}^2$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * `corapplica1` (3), `jungth`, `\eqref{tctrois}`, `\eqref{tctroisbis}`
    (`lines 1095–1116`, `1195–1231`, `1533–1640`).
  * Remark 2.11, Lebesgue differentiation (`lines 1242–1250`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal NNReal

/-! ### 1. Minimal Enclosing Disk Radius, Jung's Theorem, and `T^*_{c_3}` -/

section CompactSupportAndJung

/-- Minimal enclosing disk radius $R_0(K) := \inf_{z \in \mathbb{R}^2} i_K(z)$ where
$i_K(z) = \sup_{x \in K} \|x - z\|$ is `Metric.circumradius K z`. -/
@[expose]
def pksMinEnclosingRadius (K : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf (Set.range (Metric.circumradius K))

theorem pksMinEnclosingRadius_def (K : Set (EuclideanSpace ℝ (Fin 2))) :
    pksMinEnclosingRadius K = sInf (Set.range (Metric.circumradius K)) := rfl

/-- Compact-support critical-time upper bound
$T^*_{c_3}(R_0, M) := R_0^2 / (4 \ln(1 + (M - 8\pi) / (2 M)))$. -/
@[expose]
def pksUpperBoundThree (R₀ M : ℝ) : ℝ :=
  R₀ ^ 2 / (4 * Real.log (1 + (M - 8 * π) / (2 * M)))

theorem pksUpperBoundThree_def (R₀ M : ℝ) :
    pksUpperBoundThree R₀ M = R₀ ^ 2 / (4 * Real.log (1 + (M - 8 * π) / (2 * M))) := rfl

@[simp, grind =]
theorem pksUpperBoundThree_zero_left (M : ℝ) :
    pksUpperBoundThree 0 M = 0 := by
  simp [pksUpperBoundThree_def]

theorem pksMinEnclosingRadius_nonneg (K : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ pksMinEnclosingRadius K :=
  Real.sInf_nonneg fun _ ⟨z, hz⟩ ↦ hz ▸ Metric.circumradius_nonneg K z

theorem pksMinEnclosingRadius_le_circumradius (K : Set (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) : pksMinEnclosingRadius K ≤ Metric.circumradius K z :=
  csInf_le ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ Metric.circumradius_nonneg K w⟩ ⟨z, rfl⟩

@[simp, grind =]
theorem pksMinEnclosingRadius_empty :
    pksMinEnclosingRadius (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
  le_antisymm ((pksMinEnclosingRadius_le_circumradius ∅ 0).trans_eq (Metric.circumradius_empty 0))
    (pksMinEnclosingRadius_nonneg ∅)

@[simp, grind =]
theorem pksMinEnclosingRadius_singleton (a : EuclideanSpace ℝ (Fin 2)) :
    pksMinEnclosingRadius ({a} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
  le_antisymm (by simpa using pksMinEnclosingRadius_le_circumradius {a} a)
    (pksMinEnclosingRadius_nonneg {a})

theorem pksUpperBoundThree_nonneg {R₀ M : ℝ} (hM : 8 * π < M) :
    0 ≤ pksUpperBoundThree R₀ M :=
  div_nonneg (sq_nonneg R₀) (mul_nonneg (by positivity) (log_inv_pksThresholdRatio_pos hM).le)

/-- For a nonempty bounded subset `K ⊆ ℝ²`, `z ↦ Metric.circumradius K z` is `1`-Lipschitz. -/
theorem lipschitzWith_one_circumradius_two {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) : LipschitzWith 1 (Metric.circumradius K) :=
  Metric.lipschitzWith_one_circumradius hK hbdd

/-- For a nonempty bounded subset `K ⊆ ℝ²`, `Metric.circumradius K z → +∞` as `‖z‖ → +∞` along
`cocompact (EuclideanSpace ℝ (Fin 2))`. -/
theorem tendsto_circumradius_cocompact {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    Tendsto (Metric.circumradius K) (cocompact (EuclideanSpace ℝ (Fin 2))) atTop := by
  obtain ⟨x₀, hx₀⟩ := hK; rw [tendsto_atTop]; intro b
  refine ((tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))).eventually
    (eventually_ge_atTop (b + ‖x₀‖))).mono fun z hz ↦ ?_
  have hdist := Metric.dist_le_circumradius hbdd hx₀ z; rw [dist_eq_norm] at hdist
  linarith [norm_sub_norm_le z x₀]

/-- The minimal enclosing radius `pksMinEnclosingRadius K` is attained at the unique circumcenter
`Metric.circumcenter hK hbdd`, which satisfies `Metric.IsCircumcenter K`. -/
theorem pksMinEnclosingRadius_eq_circumcenter {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    pksMinEnclosingRadius K = Metric.circumradius K (Metric.circumcenter hK hbdd) ∧
      Metric.IsCircumcenter K (Metric.circumcenter hK hbdd) := by
  have hcc := Metric.isCircumcenter_circumcenter hK hbdd
  refine ⟨le_antisymm (pksMinEnclosingRadius_le_circumradius K _) ?_, hcc⟩
  rw [pksMinEnclosingRadius_def]
  exact le_csInf (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ hz ▸ (Metric.isCircumcenter_iff.mp hcc) z

/-- Every nonempty bounded set `K ⊆ ℝ²` is contained in the closed disk about its circumcenter
of radius `pksMinEnclosingRadius K`. -/
theorem subset_closedBall_circumcenter_minEnclosingRadius {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    K ⊆ Metric.closedBall (Metric.circumcenter hK hbdd) (pksMinEnclosingRadius K) := by
  intro x hx; rw [Metric.mem_closedBall', (pksMinEnclosingRadius_eq_circumcenter hK hbdd).1]
  exact Metric.dist_le_circumradius hbdd hx _

/-- Minimal enclosing disk characterization: `pksMinEnclosingRadius K ≤ r` iff `K` is contained
in some closed disk of radius `r`. -/
theorem pksMinEnclosingRadius_le_iff {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) {r : ℝ} :
    pksMinEnclosingRadius K ≤ r ↔ ∃ z : EuclideanSpace ℝ (Fin 2), K ⊆ Metric.closedBall z r :=
  ⟨fun hr ↦ ⟨Metric.circumcenter hK hbdd,
    (subset_closedBall_circumcenter_minEnclosingRadius hK hbdd).trans
      (Metric.closedBall_subset_closedBall hr)⟩,
   fun ⟨z, hz⟩ ↦ (pksMinEnclosingRadius_le_circumradius K z).trans
    (Metric.circumradius_le hK fun _ ha ↦ Metric.mem_closedBall'.mp (hz ha))⟩

/-- Lower bound `(1 / 2) * Metric.diam K ≤ pksMinEnclosingRadius K` for bounded `K`. -/
theorem half_diam_le_pksMinEnclosingRadius {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded K) : (1 / 2 : ℝ) * Metric.diam K ≤ pksMinEnclosingRadius K := by
  rw [pksMinEnclosingRadius_def]
  refine le_csInf (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ hz ▸ ?_
  have hdiam : Metric.diam K ≤ 2 * Metric.circumradius K z :=
    Metric.diam_le_of_forall_dist_le (mul_nonneg two_pos.le (Metric.circumradius_nonneg K z))
      fun x hx y hy ↦ by
        have hzx := Metric.dist_le_circumradius hbdd hx z
        have hzy := Metric.dist_le_circumradius hbdd hy z
        have htri := dist_triangle x z y; rw [dist_comm x z] at htri; linarith
  linarith

/-- Upper bound `pksMinEnclosingRadius K ≤ Metric.diam K` for bounded `K`. -/
theorem pksMinEnclosingRadius_le_diam {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded K) : pksMinEnclosingRadius K ≤ Metric.diam K :=
  K.eq_empty_or_nonempty.elim (fun h ↦ by simp [h]) fun ⟨z, hz⟩ ↦
    (pksMinEnclosingRadius_le_circumradius K z).trans
      (Metric.circumradius_le ⟨z, hz⟩ fun _ ha ↦ Metric.dist_le_diam_of_mem hbdd hz ha)

/-- **Planar Jung inequality (squared form):**
`pksMinEnclosingRadius K ^ 2 ≤ Metric.diam K ^ 2 / 3` (via `Metric.jung_sq_le`). -/
theorem pksMinEnclosingRadius_sq_le_jung {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded K) : pksMinEnclosingRadius K ^ 2 ≤ Metric.diam K ^ 2 / 3 := by
  rcases K.eq_empty_or_nonempty with rfl | hK; · simp
  have hj := Metric.jung_sq_le hK hbdd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hdim, ← (pksMinEnclosingRadius_eq_circumcenter hK hbdd).1] at hj; norm_num at hj; linarith

/-- **Planar Jung inequality:** `pksMinEnclosingRadius K ≤ Metric.diam K / √3` (via
`Metric.jung_circumradius_le`). -/
theorem pksMinEnclosingRadius_le_jung {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded K) : pksMinEnclosingRadius K ≤ Metric.diam K / Real.sqrt 3 := by
  rcases K.eq_empty_or_nonempty with rfl | hK; · simp
  have hj := Metric.jung_circumradius_le hK hbdd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hdim, ← (pksMinEnclosingRadius_eq_circumcenter hK hbdd).1] at hj
  have hfrac : ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) + 1)) = 1 / 3 := by norm_num
  rwa [hfrac, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_mul_eq_div] at hj

private lemma nonempty_of_integral_pos_of_ae_support {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hM : 0 < ∫ x, n₀ x)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) : K.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hint0 : ∫ x, n₀ x = 0 := by
    simp [integral_congr_ae (hsupp.mono fun x hx ↦ hx (by simp [hemp]))]
  linarith

private lemma circumradius_pos_of_integral_pos_of_ae_support {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hM : 0 < ∫ x, n₀ x) (hbdd : Bornology.IsBounded K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) (z : EuclideanSpace ℝ (Fin 2)) :
    0 < Metric.circumradius K z := by
  have _ := nonempty_of_integral_pos_of_ae_support hM hsupp; by_contra hle; push Not at hle
  have hR0 : Metric.circumradius K z = 0 := le_antisymm hle (Metric.circumradius_nonneg K z)
  have hae_not : ∀ᵐ x ∂volume, x ∉ K := compl_mem_ae_iff.mpr (by
    simpa [compl_compl] using measure_mono_null (fun x hx ↦ Set.mem_singleton_iff.mpr
      (dist_le_zero.mp (hR0 ▸ Metric.dist_le_circumradius hbdd hx z)).symm) (measure_singleton z))
  have hint0 : ∫ x, n₀ x = 0 := by
    simp [integral_congr_ae (by filter_upwards [hae_not, hsupp] with x hnx hx; exact hx hnx)]
  linarith

private lemma pksRadialCdf_circumradius_eq_one {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hM : 0 < ∫ x, n₀ x)
    (hbdd : Bornology.IsBounded K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0)
    (z : EuclideanSpace ℝ (Fin 2)) : pksRadialCdf n₀ z (Metric.circumradius K z) = 1 := by
  set R : ℝ := Metric.circumradius K z
  have hcompl : ∫ x in (Metric.ball z R)ᶜ, n₀ x = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hsupp, eventuallyEqSet_iff.mp
      (Measure.addHaar_closedBall_ae_eq_ball volume z R)] with x hxsupp hcb hxnot
    exact hxsupp fun hxK ↦ hxnot (hcb.mp (Metric.mem_closedBall'.mpr
      (Metric.dist_le_circumradius hbdd hxK z)))
  have hsplit := integral_add_compl (s := Metric.ball z R) measurableSet_ball hn₀_int
  have hball_eq : pksDiskMass n₀ z R = ∫ x, n₀ x := by rw [pksDiskMass_def]; linarith
  rw [pksRadialCdf_def, hball_eq, div_self hM.ne']

/-- Centerwise compact-support upper bound
`pksCriticalTimeAt n₀ z ≤ pksUpperBoundThree (Metric.circumradius K z) M`. -/
theorem pksCriticalTimeAt_le_circumradius_bound {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x, n₀ x) (hK_comp : IsCompact K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) (z : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTimeAt n₀ z ≤ pksUpperBoundThree (Metric.circumradius K z) (∫ x, n₀ x) := by
  set M : ℝ := ∫ x, n₀ x; set L : ℝ := pksThresholdMass M
  set Tz : ℝ := pksCriticalTimeAt n₀ z; set R : ℝ := Metric.circumradius K z
  have hM_pos : 0 < M := by linarith [pi_pos]
  have _ := nonempty_of_integral_pos_of_ae_support hM_pos hsupp
  have hL_pos := pksThresholdMass_pos hM
  have hTz_pos := pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z
  have hexp_mul_le : Real.exp (-R ^ 2 / (4 * Tz)) * M ≤ L := by
    have hhw : pksHeatWeight n₀ z Tz = L := pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z
    rw [← hhw, pksHeatWeight_def, ← integral_const_mul]
    refine integral_mono_ae (hn₀_int.const_mul _)
      (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hTz_pos) ?_
    filter_upwards [hn₀_nn, hsupp] with x hxnn hxsupp
    by_cases hxK : x ∈ K
    · have hdist : ‖x - z‖ ≤ R := by
        rw [← dist_eq_norm, dist_comm]; exact Metric.dist_le_circumradius hK_comp.isBounded hxK z
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hxnn
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (x - z)]) hdist)
        (by positivity)
    · simp [hxsupp hxK]
  have hM_div_L : M / L = 1 + (M - 8 * π) / (2 * M) := by
    rw [← inv_pksThresholdRatio hM, pksThresholdRatio_eq_div hM_pos.ne', inv_div]
  have hdiv_le : M / L ≤ Real.exp (R ^ 2 / (4 * Tz)) := by
    rw [div_le_iff₀ hL_pos]
    calc M = Real.exp (R ^ 2 / (4 * Tz)) * (Real.exp (-R ^ 2 / (4 * Tz)) * M) := by
          rw [← mul_assoc, ← Real.exp_add,
            show R ^ 2 / (4 * Tz) + -R ^ 2 / (4 * Tz) = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (R ^ 2 / (4 * Tz)) * L :=
          mul_le_mul_of_nonneg_left hexp_mul_le (Real.exp_pos _).le
  have hlog_le : Real.log (1 + (M - 8 * π) / (2 * M)) ≤ R ^ 2 / (4 * Tz) := by
    rw [← hM_div_L]
    exact (Real.log_le_log (div_pos hM_pos hL_pos) hdiv_le).trans_eq (Real.log_exp _)
  rw [pksUpperBoundThree_def,
    le_div_iff₀ (mul_pos (by positivity : (0 : ℝ) < 4) (log_inv_pksThresholdRatio_pos hM))]
  have h1 := (le_div_iff₀' (mul_pos (by positivity : (0 : ℝ) < 4) hTz_pos)).mp hlog_le
  linarith

/-- If `n₀` has positive mass and vanishes a.e. outside a compact set `K`, then
`pksRadialQuantile n₀ z 1 ≤ Metric.circumradius K z`. -/
theorem pksRadialQuantile_one_le_circumradius {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hM : 0 < ∫ x, n₀ x)
    (hK_comp : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0)
    (z : EuclideanSpace ℝ (Fin 2)) : pksRadialQuantile n₀ z 1 ≤ Metric.circumradius K z := by
  have hR_pos := circumradius_pos_of_integral_pos_of_ae_support hM hK_comp.isBounded hsupp z
  have hcdf_eq := pksRadialCdf_circumradius_eq_one hn₀_int hM hK_comp.isBounded hsupp z
  rw [pksRadialQuantile_def]; exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hR_pos, hcdf_eq.ge⟩

/-- Under the essential support condition `∀ x ∈ K, ∀ r > 0, 0 < ∫ y in Metric.ball x r, n₀ y`,
`pksRadialQuantile n₀ z 1 = Metric.circumradius K z` (`g_z^←(1) = i_K(z)`). -/
theorem pksRadialQuantile_one_eq_circumradius {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x, n₀ x) (hK_comp : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0)
    (hsupp_ess : ∀ x ∈ K, ∀ r > 0, 0 < ∫ y in Metric.ball x r, n₀ y)
    (z : EuclideanSpace ℝ (Fin 2)) : pksRadialQuantile n₀ z 1 = Metric.circumradius K z := by
  refine le_antisymm (pksRadialQuantile_one_le_circumradius hn₀_int hM hK_comp hsupp z) ?_
  have hK_ne := nonempty_of_integral_pos_of_ae_support hM hsupp
  have hR_pos := circumradius_pos_of_integral_pos_of_ae_support hM hK_comp.isBounded hsupp z
  set S : Set ℝ := {ρ : ℝ | 0 < ρ ∧ 1 ≤ pksRadialCdf n₀ z ρ}
  have hS_ne : S.Nonempty := ⟨Metric.circumradius K z, hR_pos,
    (pksRadialCdf_circumradius_eq_one hn₀_int hM hK_comp.isBounded hsupp z).ge⟩
  set ρ₀ : ℝ := pksRadialQuantile n₀ z 1
  have h0 := pksRadialCdf_eq_zero_of_nonpos n₀ z le_rfl
  have hS_eq : S = {ρ : ℝ | 0 ≤ ρ ∧ 1 ≤ pksRadialCdf n₀ z ρ} := by
    ext ρ; simp only [S, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.le, h.2⟩,
      fun h ↦ ⟨(eq_or_lt_of_le h.1).elim (fun h0' ↦ by rw [← h0'] at h; linarith) id, h.2⟩⟩
  have hclosed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_le continuous_const (continuous_pksRadialCdf hn₀_int z))
  have hcdf_ρ₀ : pksRadialCdf n₀ z ρ₀ = 1 := le_antisymm
    (pksRadialCdf_le_one hn₀_int hn₀_nn hM z ρ₀)
    (hclosed.csInf_mem hS_ne ⟨0, fun _ h ↦ h.1.le⟩).2
  have hcompl_zero : ∫ y in (Metric.ball z ρ₀)ᶜ, n₀ y = 0 := by
    have hsplit := integral_add_compl (s := Metric.ball z ρ₀) measurableSet_ball hn₀_int
    have hball_eq : ∫ y in Metric.ball z ρ₀, n₀ y = ∫ y, n₀ y := by
      rw [← pksDiskMass_def, ← div_eq_one_iff_eq hM.ne', ← pksRadialCdf_def, hcdf_ρ₀]
    linarith
  refine Metric.circumradius_le hK_ne fun x hxK ↦ ?_
  by_contra hlt; push Not at hlt; set r : ℝ := (dist z x - ρ₀) / 2
  have hsub_compl : Metric.ball x r ⊆ (Metric.ball z ρ₀)ᶜ := fun y hy hyball ↦ by
    rw [Metric.mem_ball] at hy hyball; have hzy : dist z y < ρ₀ := by rwa [dist_comm]
    have htri := dist_triangle z y x; have hr_eq : r = (dist z x - ρ₀) / 2 := rfl; linarith
  have hball_le := setIntegral_mono_set hn₀_int.integrableOn (ae_restrict_of_ae hn₀_nn)
    (Eventually.of_forall hsub_compl)
  linarith [hsupp_ess x hxK r (div_pos (sub_pos.mpr hlt) two_pos)]

/-- Centerwise bound `T^*_{c_2}(z) ≤ pksUpperBoundThree (Metric.circumradius K z) M`
via the quantile infimum representation. -/
theorem pksUpperBoundTwoPoint_le_circumradius_bound {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x, n₀ x) (hK_comp : IsCompact K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) (z : EuclideanSpace ℝ (Fin 2)) :
    (pksUpperBoundTwoPoint n₀ z).toReal ≤
        pksUpperBoundThree (Metric.circumradius K z) (∫ x, n₀ x) ∧
      pksUpperBoundTwoPoint n₀ z ≤
        ENNReal.ofReal (pksUpperBoundThree (Metric.circumradius K z) (∫ x, n₀ x)) := by
  set M : ℝ := ∫ x, n₀ x; set a : ℝ := pksThresholdRatio M; set R : ℝ := Metric.circumradius K z
  have hM_pos : 0 < M := by linarith [pi_pos]
  have ha_pos := pksThresholdRatio_pos hM; have ha_lt := pksThresholdRatio_lt_one hM
  set c : ℝ := (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos (by positivity) (log_inv_pksThresholdRatio_pos hM))
  set S_q : Set ℝ := (fun θ : ℝ ↦ pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ)) '' Set.Ioo 0 1
  have hS_bdd : BddBelow S_q :=
    ⟨0, by rintro _ ⟨θ, hθ, rfl⟩; exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hθ.2.le)⟩
  have hq1_le := pksRadialQuantile_one_le_circumradius hn₀_int hM_pos hK_comp hsupp z
  have hcdf1_ne : {ρ : ℝ | 0 < ρ ∧ 1 ≤ pksRadialCdf n₀ z ρ}.Nonempty :=
    ⟨R, circumradius_pos_of_integral_pos_of_ae_support hM_pos hK_comp.isBounded hsupp z,
      (pksRadialCdf_circumradius_eq_one hn₀_int hM_pos hK_comp.isBounded hsupp z).ge⟩
  have hSq_le : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, sInf S_q ≤ R ^ 2 / (1 - θ) := fun θ hθ ↦ by
    have hm0 : 0 < a ^ θ := Real.rpow_pos_of_pos ha_pos θ
    have hm1 : a ^ θ < 1 := Real.rpow_lt_one ha_pos.le ha_lt hθ.1
    have hq_pos := pksRadialQuantile_pos hn₀_int hM_pos z hm0 hm1
    have hq_le1 : pksRadialQuantile n₀ z (a ^ θ) ≤ pksRadialQuantile n₀ z 1 := by
      rw [pksRadialQuantile_def, pksRadialQuantile_def]
      exact csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ hcdf1_ne fun _ h ↦ ⟨h.1, hm1.le.trans h.2⟩
    exact (csInf_le hS_bdd ⟨θ, hθ, rfl⟩).trans (div_le_div_of_nonneg_right
      (sq_le_sq' (by linarith) (hq_le1.trans hq1_le)) (sub_pos.mpr hθ.2).le)
  have hlim : Tendsto (fun θ : ℝ ↦ R ^ 2 / (1 - θ)) (𝓝[>] 0) (𝓝 (R ^ 2)) := by
    have h0 : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hden : Tendsto (fun θ : ℝ ↦ 1 - θ) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have h1 : Tendsto (fun θ : ℝ ↦ R ^ 2 / (1 - θ)) (𝓝[>] 0) (𝓝 (R ^ 2 / 1)) :=
      (tendsto_const_nhds (x := R ^ 2)).div hden one_ne_zero
    simpa only [div_one] using h1
  have hinf_le : sInf S_q ≤ R ^ 2 :=
    ge_of_tendsto hlim
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ; exact hSq_le θ hθ)
  have hreal : (pksUpperBoundTwoPoint n₀ z).toReal ≤ pksUpperBoundThree R M := by
    rw [(pksUpperBoundTwoPoint_eq_quantile_inf hn₀_int hn₀_nn hM z).1, pksUpperBoundThree_def]
    calc c * sInf S_q ≤ c * R ^ 2 := mul_le_mul_of_nonneg_left hinf_le hc_pos.le
      _ = R ^ 2 / (4 * Real.log (1 + (M - 8 * π) / (2 * M))) := by dsimp only [c]; ring
  exact ⟨hreal, by
    rw [← ENNReal.ofReal_toReal (pksUpperBoundTwoPoint_lt_top hn₀_int hM z).ne]
    exact ENNReal.ofReal_le_ofReal hreal⟩

/-- Comparison `T^*_{c_2}(n_0) ≤ T^*_{c_3}(R_0, M)` for compactly supported initial data. -/
theorem pksUpperBoundTwo_le_pksUpperBoundThree {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x, n₀ x) (hK_comp : IsCompact K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) :
    (pksUpperBoundTwo n₀).toReal ≤ pksUpperBoundThree (pksMinEnclosingRadius K) (∫ x, n₀ x) ∧
      pksUpperBoundTwo n₀ ≤
        ENNReal.ofReal (pksUpperBoundThree (pksMinEnclosingRadius K) (∫ x, n₀ x)) := by
  have hK_ne := nonempty_of_integral_pos_of_ae_support (by linarith [pi_pos]) hsupp
  set z₀ := Metric.circumcenter hK_ne hK_comp.isBounded
  have hle_z₀ : pksUpperBoundTwo n₀ ≤ pksUpperBoundTwoPoint n₀ z₀ := by
    rw [pksUpperBoundTwo_def]; exact iInf_le _ z₀
  have hbound := pksUpperBoundTwoPoint_le_circumradius_bound hn₀_int hn₀_nn hM hK_comp hsupp z₀
  rw [← (pksMinEnclosingRadius_eq_circumcenter hK_ne hK_comp.isBounded).1] at hbound
  exact ⟨(ENNReal.toReal_mono (pksUpperBoundTwoPoint_lt_top hn₀_int hM z₀).ne hle_z₀).trans
    hbound.1, hle_z₀.trans hbound.2⟩

/-- Compact-support critical-time upper bound `T^*_c(n_0) ≤ T^*_{c_3}(R_0, M)`. -/
theorem pksCriticalTime_le_pksUpperBoundThree {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x, n₀ x) (hK_comp : IsCompact K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) :
    pksCriticalTime n₀ ≤ pksUpperBoundThree (pksMinEnclosingRadius K) (∫ x, n₀ x) :=
  (pksCriticalTime_le_pksUpperBoundTwo hn₀_int hn₀_nn hM).1.trans
    (pksUpperBoundTwo_le_pksUpperBoundThree hn₀_int hn₀_nn hM hK_comp hsupp).1

/-- Compact-support maximal-existence-time upper bound `T^* ≤ T^*_{c_3}(R_0, M)`. -/
theorem maximalExistenceTime_le_pksUpperBoundThree {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x, n₀ x) (hK_comp : IsCompact K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) :
    T_star.toReal ≤ pksUpperBoundThree (pksMinEnclosingRadius K) (∫ x, n₀ x) ∧
      T_star ≤ ENNReal.ofReal (pksUpperBoundThree (pksMinEnclosingRadius K) (∫ x, n₀ x)) :=
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM
  have hc3 := pksCriticalTime_le_pksUpperBoundThree hn.integrable_initial hn.nonneg_initial hM
    hK_comp hsupp
  ⟨htc.1.trans hc3, htc.2.trans (ENNReal.ofReal_le_ofReal hc3)⟩

/-- Jung diameter comparison `T^*_{c_3}(R_0, M) ≤ D^2 / (12 \ln(1 + (M - 8\pi) / (2 M)))`. -/
theorem pksUpperBoundThree_le_jung_bound {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded K) {M : ℝ} (hM : 8 * π < M) :
    pksUpperBoundThree (pksMinEnclosingRadius K) M ≤
      Metric.diam K ^ 2 / (12 * Real.log (1 + (M - 8 * π) / (2 * M))) := by
  have hlog_pos := log_inv_pksThresholdRatio_pos hM; rw [pksUpperBoundThree_def]
  calc pksMinEnclosingRadius K ^ 2 / (4 * Real.log (1 + (M - 8 * π) / (2 * M)))
      ≤ (Metric.diam K ^ 2 / 3) / (4 * Real.log (1 + (M - 8 * π) / (2 * M))) :=
        div_le_div_of_nonneg_right (pksMinEnclosingRadius_sq_le_jung hbdd) (by positivity)
    _ = Metric.diam K ^ 2 / (12 * Real.log (1 + (M - 8 * π) / (2 * M))) := by ring

/-- Jung diameter critical-time upper bound
`T^*_c(n_0) ≤ D^2 / (12 \ln(1 + (M - 8\pi) / (2 M)))` for compactly supported data. -/
theorem pksCriticalTime_le_jung_bound {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x, n₀ x) (hK_comp : IsCompact K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) :
    pksCriticalTime n₀ ≤ Metric.diam K ^ 2 /
      (12 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) :=
  (pksCriticalTime_le_pksUpperBoundThree hn₀_int hn₀_nn hM hK_comp hsupp).trans
    (pksUpperBoundThree_le_jung_bound hK_comp.isBounded hM)

/-- Jung diameter maximal-existence-time upper bound
`T^* ≤ D^2 / (12 \ln(1 + (M - 8\pi) / (2 M)))` for compactly supported mild solutions. -/
theorem maximalExistenceTime_le_jung_bound {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x, n₀ x) (hK_comp : IsCompact K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) :
    T_star.toReal ≤ Metric.diam K ^ 2 /
        (12 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) ∧
      T_star ≤ ENNReal.ofReal (Metric.diam K ^ 2 /
        (12 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)))) :=
  have htc := maximalExistenceTime_le_pksUpperBoundThree hn hM hK_comp hsupp
  have hj := pksUpperBoundThree_le_jung_bound hK_comp.isBounded hM
  ⟨htc.1.trans hj, htc.2.trans (ENNReal.ofReal_le_ofReal hj)⟩

end CompactSupportAndJung

/-! ### 2. Lebesgue Differentiation of Disk Masses -/

section LebesgueDifferentiation

/-- **Lebesgue differentiation for disk masses:** for any locally integrable initial datum `n₀`,
`(volume.real (Metric.ball z ρ))⁻¹ * pksDiskMass n₀ z ρ → n₀ z` as `ρ → 0⁺` for a.e. `z : ℝ²`. -/
theorem ae_tendsto_pksDiskMass_div_ball_measure {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_loc : LocallyIntegrable n₀ volume) :
    ∀ᵐ z ∂volume, Tendsto (fun ρ : ℝ ↦ (volume.real (Metric.ball z ρ))⁻¹ * pksDiskMass n₀ z ρ)
      (𝓝[>] 0) (𝓝 (n₀ z)) := by
  filter_upwards [Besicovitch.ae_tendsto_average_closedBall volume hn₀_loc] with z hz
  refine hz.congr fun ρ ↦ ?_
  rw [setAverage_congr (volume.addHaar_closedBall_ae_eq_ball z ρ), setAverage_eq, smul_eq_mul,
    pksDiskMass_def]

end LebesgueDifferentiation

end Papers.arxiv_2306_07076

end
