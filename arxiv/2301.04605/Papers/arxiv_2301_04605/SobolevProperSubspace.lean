module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Tomer Galanti, Shai Dekel,
   "Exploring the Approximation Capabilities of Multiplicative Neural Networks for Smooth
   Functions", arXiv:2301.04605 (v1), https://arxiv.org/abs/2301.04605v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04605.SobolevEmbedding

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proper Subspace Characterization for $\mathcal{B}_{2r, 2}$ in $\mathcal{W}^{r, 2}(\mathbb{R}^d)$

Formalization of the proper-subspace analysis from Appendix B of
`arXiv:2301.04605v1` under standard Lean axioms, establishing:

1. Subset strictness (`SobolevTypeBall d (2 * r) 2` is strictly contained in
   `HasWeakMultiDerivLp d 2 r` for `1 ≤ d`, is not closed under scalar multiplication, and has
   linear span `sobolevBallSubmodule d r` inside `FourierHilbertSpace d r`).
2. The paper's radial power-law Fourier counterexample (`radialTailSpectrum`) for `2 * r < d`.
3. A radial logarithmic Fourier construction (`radialLogSpectrum`) covering the boundary `2 * r = d`
   and hence all `2 * r ≤ d` (`1 ≤ d`).
4. Surjectivity of `sobolevBallToWkp d r` (and `sobolevBallSubmodule d r = ⊤`) when `d < 2 * r`,
   yielding the sharp dichotomy `¬ Function.Surjective (sobolevBallToWkp d r) ↔ 2 * r ≤ d` for
   `1 ≤ d` and refuting strictness of the linear span at `(d, r) = (2, 2)`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2301.04605v1`):
  * Appendix B (, lines 652–720):
    * Boundedness / non-closure of $\mathcal{B}_{2r, 2}$:
      `exists_hasWeakMultiDerivLp_notMem_sobolevTypeBall`, `not_smul_closed_sobolevTypeBall`,
      `span_sobolevTypeBall_eq_sobolevBallSubmodule`.
    * $2r < d$ radial power-law counterexample (lines 697–719): `radialTailSpectrum`,
      `memLp_radialTailSpectrum`, `integrable_norm_pow_mul_radialTailSpectrum_sq`,
      `not_integrable_radialTailSpectrum`, `not_surjective_sobolevBallToWkp_of_two_mul_lt`.
    * Boundary $2r = d$ logarithmic extension: `radialLogSpectrum`, `memLp_radialLogSpectrum`,
      `integrable_norm_pow_mul_radialLogSpectrum_sq`, `not_integrable_radialLogSpectrum`,
      `not_surjective_sobolevBallToWkp_of_two_mul_eq`,
      `not_surjective_sobolevBallToWkp_of_two_mul_le`.
    * $2r > d$ surjectivity refutation: `integrable_inv_one_add_norm_pow`,
      `integrable_angularFourier_of_hasWeakMultiDerivLp`,
      `surjective_sobolevBallToWkp_of_dim_lt_two_mul`, `not_surjective_sobolevBallToWkp_iff`,
      `sobolevBallSubmodule_ne_top_iff`, `surjective_sobolevBallToWkp_two_two`.

## Formalization Notes

Lemma  (`arxiv_version.tex:652-720`)
claims that $\mathcal{B}_{2r, 2}$ is a proper subspace of $\mathcal{W}^{r, 2}(\mathbb{R}^d)$ for
all $r > 0$ and $d \ge 2$. While $\mathcal{B}_{2r, 2}$ as a ball is strictly smaller than
$\mathcal{W}^{r, 2}$ and not closed under scalar multiplication, the paper's proof constructs a
radial Fourier example requiring $2r + \varepsilon \le d$ (hence $2r < d$). At the boundary
$2r = d$ ($d \ge 2$), the logarithmic spectrum `radialLogSpectrum` still witnesses properness of the
linear span `sobolevBallSubmodule d r`, whereas for $2r > d$ (`1 ≤ d`), Cauchy–Schwarz yields
$\mathcal{F}f \in L^1(\mathbb{R}^d)$ for every $f \in \mathcal{W}^{r, 2}(\mathbb{R}^d)$, so the
linear span of $\mathcal{B}_{2r, 2}$ equals all of $\mathcal{W}^{r, 2}(\mathbb{R}^d)$, as
witnessed at `(d, r) = (2, 2)` by `surjective_sobolevBallToWkp_two_two`.
-/

public section

namespace Papers.arxiv_2301_04605

open MeasureTheory Real Set Filter Complex TemperedDistribution TauCeti
open scoped ENNReal Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕃ℝ[" d ", " p "]" => Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))
local notation "𝕃ℂ[" d "]" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### 1. Submodule bridge and dyadic cube-shell integration helpers -/

private lemma exists_real_of_hermitian_memLp {d : ℕ} {Ψ : 𝔼[d] → ℂ}
    (hΨ₂ : MemLp Ψ 2 volume) (hherm : ∀ ω, Ψ (-ω) = starRingEnd ℂ (Ψ ω)) :
    ∃ f : 𝔼[d] → ℝ, MemLp f 2 volume ∧ angularFourier f =ᵐ[volume] Ψ := by
  obtain ⟨g, hg⟩ := exists_lp_real_of_hermitian hΨ₂ (.of_forall hherm)
  refine ⟨(g : 𝔼[d] → ℝ), Lp.memLp g, ?_⟩
  rw [angularFourier_eq_angularFourierLp (Lp.memLp g), Lp.toLp_coeFn g (Lp.memLp g), hg]
  exact hΨ₂.coeFn_toLp

private lemma mem_sobolevTypeBall_congr_ae {d : ℕ} {r ρ : ℝ} {f g : 𝔼[d] → ℝ}
    (hfg : f =ᵐ[volume] g) (hf : f ∈ SobolevTypeBall d r ρ) : g ∈ SobolevTypeBall d r ρ := by
  rw [mem_sobolevTypeBall_iff] at hf ⊢
  rcases hf with ⟨hf₂, hf₁, hf_mom, hb₁, hb₂⟩
  have hF : angularFourier g = angularFourier f := angularFourier_congr_ae hfg.symm
  rw [← hF] at hf₁ hf_mom hb₁ hb₂
  exact ⟨hf₂.ae_eq hfg, hf₁, hf_mom, hb₁, hb₂⟩

private lemma exists_pos_smul_mem_sobolevTypeBall {d r : ℕ} {f : 𝔼[d] → ℝ}
    (hf₂ : MemLp f 2 volume) (hf₁ : Integrable (angularFourier f) volume)
    (hf_mom : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume) :
    ∃ c : ℝ, 0 < c ∧ c • f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2 := by
  let A₁ : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖
  let A₂ : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ ω, ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2
  let M : ℝ := max 1 (max A₁ A₂)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let c : ℝ := M⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  have hc_le_one : c ≤ 1 := inv_le_one_of_one_le₀ (le_max_left 1 _)
  have hsmul_ae := angularFourier_smul_ae hf₂ c
  have hnorm_ae : (fun ω ↦ ‖angularFourier (c • f) ω‖) =ᵐ[volume]
      fun ω ↦ c * ‖angularFourier f ω‖ := by
    filter_upwards [hsmul_ae] with ω hω
    rw [hω, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
  have hmom_ae : (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier (c • f) ω‖ ^ (2 : ℝ)) =ᵐ[volume]
      fun ω ↦ c ^ 2 * (‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) := by
    filter_upwards [hnorm_ae] with ω hω; rw [Real.rpow_two, hω]; ring
  refine ⟨c, hc_pos, mem_sobolevTypeBall_iff.mpr ⟨hf₂.const_smul c, ?_, ?_, ?_, ?_⟩⟩
  · exact (hf₁.smul (c : ℂ)).congr (by filter_upwards [hsmul_ae] with ω hω; simp [hω])
  · exact (hf_mom.const_mul (c ^ 2)).congr hmom_ae.symm
  · rw [integral_congr_ae hnorm_ae, integral_const_mul, ← mul_assoc,
      mul_comm ((2 * Real.pi) ^ (-(d : ℝ))) c, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_max_left A₁ A₂).trans (le_max_right 1 _))
      hc_pos.le).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  · rw [integral_congr_ae hmom_ae, integral_const_mul, ← mul_assoc,
      mul_comm ((2 * Real.pi) ^ (-(d : ℝ))) (c ^ 2), mul_assoc]
    have hA₂_nn : 0 ≤ A₂ := mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _))
    have hc_sq_le : c ^ 2 ≤ c := by nlinarith
    exact ((mul_le_mul_of_nonneg_right hc_sq_le hA₂_nn).trans
      (mul_le_mul_of_nonneg_left ((le_max_right A₁ A₂).trans (le_max_right 1 _))
        hc_pos.le)).trans_eq (inv_mul_cancel₀ hM_pos.ne')

private def dyadicShell (d k : ℕ) : Set 𝔼[d] :=
  freqCube d ((2 : ℝ) ^ (k + 1)) \ freqCube d ((2 : ℝ) ^ k)

private lemma measurableSet_dyadicShell (d k : ℕ) : MeasurableSet (dyadicShell d k) :=
  (measurableSet_freqCube d _).diff (measurableSet_freqCube d _)

private lemma freqCube_pow_two_mono {d m n : ℕ} (hmn : m ≤ n) :
    freqCube d ((2 : ℝ) ^ m) ⊆ freqCube d ((2 : ℝ) ^ n) := by
  intro ω hω; rw [mem_freqCube_iff] at hω ⊢
  have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
  exact fun i ↦ ⟨by linarith [(hω i).1], by linarith [(hω i).2]⟩

private lemma pairwise_disjoint_dyadicShell (d : ℕ) :
    Pairwise (fun k₁ k₂ ↦ Disjoint (dyadicShell d k₁) (dyadicShell d k₂)) := by
  intro k₁ k₂ hne
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · rw [Set.disjoint_left]; exact fun ω hω₁ hω₂ ↦ hω₂.2 (freqCube_pow_two_mono hlt hω₁.1)
  · exact (hne rfl).elim
  · rw [Set.disjoint_right]; exact fun ω hω₂ hω₁ ↦ hω₁.2 (freqCube_pow_two_mono hgt hω₂.1)

private lemma iUnion_dyadicShell_eq_compl (d : ℕ) :
    (⋃ k : ℕ, dyadicShell d k) = (freqCube d 1)ᶜ := by
  ext ω; simp only [Set.mem_iUnion, Set.mem_compl_iff]
  refine ⟨fun ⟨k, hk⟩ h1 ↦ hk.2 (freqCube_pow_two_mono (Nat.zero_le k) (by simpa using h1)),
    fun hnot1 ↦ ?_⟩
  have hex : ∃ N : ℕ, ω ∈ freqCube d ((2 : ℝ) ^ N) := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ω‖ (by norm_num : (1 : ℝ) < 2)
    refine ⟨N, mem_freqCube_iff.mpr fun i ↦ ?_⟩
    have hi : |ω i| ≤ ‖ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ω i
    exact abs_le.mp (hi.trans hN.le)
  classical
  let K : ℕ := Nat.find hex
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    have hmem : ω ∈ freqCube d ((2 : ℝ) ^ K) := Nat.find_spec hex
    rw [hK0, pow_zero] at hmem; exact hnot1 hmem
  refine ⟨K - 1, ?_, Nat.find_min hex (Nat.sub_lt hK_pos zero_lt_one)⟩
  rw [show K - 1 + 1 = K by omega]; exact Nat.find_spec hex

private lemma norm_le_sqrt_dim_mul_of_mem_freqCube {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {ω : 𝔼[d]}
    (hω : ω ∈ freqCube d R) : ‖ω‖ ≤ Real.sqrt d * R := by
  rw [mem_freqCube_iff] at hω
  have hsq : ‖ω‖ ^ 2 ≤ (Real.sqrt d * R) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖ω i‖ ^ 2
        ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          exact sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact abs_le.mpr (hω i))
      _ = (d : ℝ) * R ^ 2 := by simp
  exact (Real.sqrt_sq (norm_nonneg ω)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) hR)))

private lemma norm_le_two_mul_sqrt_dim_mul_pow_two {d k : ℕ} {ω : 𝔼[d]}
    (hω : ω ∈ dyadicShell d k) : ‖ω‖ ≤ 2 * Real.sqrt d * (2 : ℝ) ^ k := by
  have h1 := norm_le_sqrt_dim_mul_of_mem_freqCube (by positivity) hω.1
  rwa [pow_succ', mul_left_comm (Real.sqrt d) 2 ((2 : ℝ) ^ k), ← mul_assoc] at h1

private lemma volume_real_freqCube {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume.real (freqCube d R) = (2 * R) ^ d := by
  simp [Measure.real, volume_freqCube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

private lemma volume_real_dyadicShell (d k : ℕ) :
    volume.real (dyadicShell d k) = ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k := by
  rw [dyadicShell, measureReal_sdiff (freqCube_pow_two_mono (Nat.le_succ k))
      (measurableSet_freqCube d _) (volume_freqCube_lt_top d _).ne,
    volume_real_freqCube (by positivity), volume_real_freqCube (by positivity),
    pow_succ', mul_pow, mul_pow (2 : ℝ) ((2 : ℝ) ^ k) d, ← pow_mul, ← pow_mul, mul_comm k d,
    pow_mul]
  ring

private lemma volume_dyadicShell (d k : ℕ) :
    volume (dyadicShell d k) = ENNReal.ofReal (volume.real (dyadicShell d k)) :=
  (ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top (volume_freqCube_lt_top d _).ne (measure_mono Set.sdiff_subset))).symm

private lemma pow_two_rpow_neg (k : ℕ) (s : ℝ) :
    ((2 : ℝ) ^ k) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ k := by
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ),
    Real.rpow_mul zero_le_two, Real.rpow_natCast]

private lemma pow_neg_dim_mul_pow_dim_cancel (d k : ℕ) :
    ((2 : ℝ) ^ (-(d : ℝ))) ^ k * ((2 : ℝ) ^ d) ^ k = 1 := by
  rw [← mul_pow, ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add zero_lt_two, neg_add_cancel,
    Real.rpow_zero, one_pow]

private lemma summable_rpow_mul_volume_real_dyadicShell (d : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    Summable fun k : ℕ ↦ ((2 : ℝ) ^ (-(d : ℝ)) * q) ^ k * volume.real (dyadicShell d k) := by
  have hform : (fun k : ℕ ↦ ((2 : ℝ) ^ (-(d : ℝ)) * q) ^ k * volume.real (dyadicShell d k)) =
      fun k : ℕ ↦ (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * q ^ k := by
    ext k; rw [volume_real_dyadicShell, mul_pow]
    calc ((2 : ℝ) ^ (-(d : ℝ))) ^ k * q ^ k *
          (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k)
        = (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) *
            (((2 : ℝ) ^ (-(d : ℝ))) ^ k * ((2 : ℝ) ^ d) ^ k) * q ^ k := by ring
      _ = (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * q ^ k := by
          rw [pow_neg_dim_mul_pow_dim_cancel, mul_one]
  rw [hform]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _

private lemma integrable_of_dyadicShell_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : 𝔼[d] → E} (hg_meas : AEStronglyMeasurable g volume) {C₀ : ℝ}
    (hcube : ∀ ω ∈ freqCube d 1, ‖g ω‖ ≤ C₀) {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hshell : ∀ k, ∀ ω ∈ dyadicShell d k, ‖g ω‖ ≤ c k)
    (hsum : Summable (fun k ↦ c k * volume.real (dyadicShell d k))) :
    Integrable g volume := by
  have hfin_cube : IsFiniteMeasure (volume.restrict (freqCube d 1)) :=
    isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d 1).ne
  have hint_cube : IntegrableOn g (freqCube d 1) volume := by
    refine Integrable.of_bound hg_meas.restrict C₀ ?_
    rw [ae_restrict_iff' (measurableSet_freqCube d 1)]; exact .of_forall hcube
  have hint_compl : IntegrableOn g (freqCube d 1)ᶜ volume := by
    refine ⟨hg_meas.restrict, (hasFiniteIntegral_iff_norm (f := g)).mpr ?_⟩
    rw [← iUnion_dyadicShell_eq_compl,
      lintegral_iUnion (measurableSet_dyadicShell d) (pairwise_disjoint_dyadicShell d)]
    have hle : (∑' k : ℕ, ∫⁻ ω in dyadicShell d k, ENNReal.ofReal ‖g ω‖) ≤
        ∑' k : ℕ, ENNReal.ofReal (c k * volume.real (dyadicShell d k)) := by
      refine tsum_le_tsum fun k ↦ ?_
      calc ∫⁻ ω in dyadicShell d k, ENNReal.ofReal ‖g ω‖
          ≤ ∫⁻ _ω in dyadicShell d k, ENNReal.ofReal (c k) :=
            setLIntegral_mono' (measurableSet_dyadicShell d k) fun ω hω ↦
              ENNReal.ofReal_le_ofReal (hshell k ω hω)
        _ = ENNReal.ofReal (c k) * volume (dyadicShell d k) := setLIntegral_const _ _
        _ = ENNReal.ofReal (c k * volume.real (dyadicShell d k)) := by
            rw [volume_dyadicShell, ENNReal.ofReal_mul (hc_nn k)]
    exact hle.trans_lt hsum.tsum_ofReal_lt_top
  have hunion := hint_cube.union hint_compl
  rwa [Set.union_compl_self, integrableOn_univ] at hunion

private lemma not_integrable_of_dyadicShell_lower {d : ℕ} {g : 𝔼[d] → ℂ} {a : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hshell : ∀ k, ∀ ω ∈ dyadicShell d k, a k ≤ ‖g ω‖)
    (hnsum : ¬ Summable (fun k ↦ a k * volume.real (dyadicShell d k))) :
    ¬ Integrable g volume := by
  intro hg
  have hfin : ∫⁻ ω, ENNReal.ofReal ‖g ω‖ < ⊤ :=
    (hasFiniteIntegral_iff_norm (f := g)).mp hg.hasFiniteIntegral
  have hle : (∑' k : ℕ, ENNReal.ofReal (a k * volume.real (dyadicShell d k))) ≤
      ∫⁻ ω, ENNReal.ofReal ‖g ω‖ := by
    calc ∑' k : ℕ, ENNReal.ofReal (a k * volume.real (dyadicShell d k))
        = ∑' k : ℕ, ENNReal.ofReal (a k) * volume (dyadicShell d k) :=
          tsum_congr fun k ↦ by rw [volume_dyadicShell, ENNReal.ofReal_mul (ha_nn k)]
      _ = ∑' k : ℕ, ∫⁻ _ω in dyadicShell d k, ENNReal.ofReal (a k) :=
          tsum_congr fun k ↦ (setLIntegral_const _ _).symm
      _ ≤ ∑' k : ℕ, ∫⁻ ω in dyadicShell d k, ENNReal.ofReal ‖g ω‖ :=
          tsum_le_tsum fun k ↦ setLIntegral_mono' (measurableSet_dyadicShell d k)
            fun ω hω ↦ ENNReal.ofReal_le_ofReal (hshell k ω hω)
      _ = ∫⁻ ω in ⋃ k : ℕ, dyadicShell d k, ENNReal.ofReal ‖g ω‖ :=
          (lintegral_iUnion (measurableSet_dyadicShell d) (pairwise_disjoint_dyadicShell d)
            (fun ω ↦ ENNReal.ofReal ‖g ω‖)).symm
      _ ≤ ∫⁻ ω in Set.univ, ENNReal.ofReal ‖g ω‖ := lintegral_mono_set (Set.subset_univ _)
      _ = ∫⁻ ω, ENNReal.ofReal ‖g ω‖ := setLIntegral_univ _
  have htsum_lt := hle.trans_lt hfin
  refine hnsum (summable_of_sum_le
    (c := (∑' k : ℕ, ENNReal.ofReal (a k * volume.real (dyadicShell d k))).toReal)
    (fun k ↦ mul_nonneg (ha_nn k) measureReal_nonneg) fun u ↦ ?_)
  have h1 := ENNReal.ofReal_sum_of_nonneg (f := fun k ↦ a k * volume.real (dyadicShell d k))
    (s := u) (fun k _ ↦ mul_nonneg (ha_nn k) measureReal_nonneg)
  have h2 : ∑ k ∈ u, ENNReal.ofReal (a k * volume.real (dyadicShell d k)) ≤
      ∑' k : ℕ, ENNReal.ofReal (a k * volume.real (dyadicShell d k)) := sum_le_tsum u
  rw [← h1, ← ENNReal.ofReal_toReal htsum_lt.ne] at h2
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2

/-! ### 2. Boundedness strictness, non-closure under scaling, and span of `SobolevTypeBall` -/

private lemma exists_mem_sobolevTypeBall_pos_integral (d r : ℕ) :
    ∃ f : 𝔼[d] → ℝ, f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2 ∧
      0 < (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ := by
  let Ψ : 𝔼[d] → ℂ := (freqCube d 1).indicator (fun _ ↦ (1 : ℂ))
  have hΨ_meas : Measurable Ψ :=
    (measurable_const : Measurable fun _ : 𝔼[d] ↦ (1 : ℂ)).indicator (measurableSet_freqCube d 1)
  have hΨ₂ : MemLp Ψ 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hΨ_meas.aestronglyMeasurable).mpr ?_
    have hsq_eq : (fun ω ↦ ‖Ψ ω‖ ^ 2) = (freqCube d 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ freqCube d 1 <;> simp [Ψ, hω]
    rw [hsq_eq]
    exact (integrable_indicator_iff (measurableSet_freqCube d 1)).mpr
      (continuousOn_const.integrableOn_compact (isCompact_freqCube d 1))
  have hherm : ∀ ω, Ψ (-ω) = starRingEnd ℂ (Ψ ω) := fun ω ↦ by
    by_cases hω : ω ∈ freqCube d 1
    · simp [Ψ, hω, neg_mem_freqCube hω]
    · have hn : -ω ∉ freqCube d 1 := fun h ↦ hω (by simpa using neg_mem_freqCube h)
      simp [Ψ, hω, hn]
  obtain ⟨f₀, hf₀₂, hf₀_ae⟩ := exists_real_of_hermitian_memLp hΨ₂ hherm
  have hf₀₁ : Integrable (angularFourier f₀) volume :=
    ((integrable_indicator_iff (measurableSet_freqCube d 1)).mpr
      (continuousOn_const.integrableOn_compact (isCompact_freqCube d 1))).congr hf₀_ae.symm
  have hf₀_mom : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f₀ ω‖ ^ 2) volume := by
    have hcont : Continuous fun ω : 𝔼[d] ↦ ‖ω‖ ^ (2 * (r : ℝ)) := by
      have h : (fun ω : 𝔼[d] ↦ ‖ω‖ ^ (2 * (r : ℝ))) = fun ω ↦ ‖ω‖ ^ (2 * r) := by
        ext ω; rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [h]; fun_prop
    refine ((integrable_indicator_iff (measurableSet_freqCube d 1)).mpr
      (hcont.continuousOn.integrableOn_compact (isCompact_freqCube d 1))).congr ?_
    filter_upwards [hf₀_ae] with ω hω
    by_cases hmem : ω ∈ freqCube d 1 <;> simp [Ψ, hω, hmem]
  obtain ⟨c, hc_pos, hmem⟩ := exists_pos_smul_mem_sobolevTypeBall hf₀₂ hf₀₁ hf₀_mom
  refine ⟨c • f₀, hmem, ?_⟩
  have hnorm_ae : (fun ω ↦ ‖angularFourier (c • f₀) ω‖) =ᵐ[volume]
      (freqCube d 1).indicator (fun _ ↦ c) := by
    filter_upwards [angularFourier_smul_ae hf₀₂ c, hf₀_ae] with ω h1 h2
    rw [h1, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, h2]
    by_cases hmem : ω ∈ freqCube d 1 <;> simp [Ψ, hmem]
  rw [integral_congr_ae hnorm_ae, integral_indicator (measurableSet_freqCube d 1),
    setIntegral_const, smul_eq_mul, volume_real_freqCube zero_le_one, mul_one]
  positivity

private lemma notMem_sobolevTypeBall_two_inv_smul {d : ℕ} {r : ℝ} {f : 𝔼[d] → ℝ}
    (hf₂ : MemLp f 2 volume)
    (hpos : 0 < (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖) :
    (2 * ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖)⁻¹) • f ∉
      SobolevTypeBall d r 2 := by
  let t : ℝ := 2 * ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖)⁻¹
  have ht_pos : 0 < t := by positivity
  intro hmem
  have hb₁ := (mem_sobolevTypeBall_iff.mp hmem).2.2.2.1
  have hnorm_ae : (fun ω ↦ ‖angularFourier (t • f) ω‖) =ᵐ[volume]
      fun ω ↦ t * ‖angularFourier f ω‖ := by
    filter_upwards [angularFourier_smul_ae hf₂ t] with ω hω
    rw [hω, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le]
  rw [integral_congr_ae hnorm_ae, integral_const_mul, ← mul_assoc,
    mul_comm ((2 * Real.pi) ^ (-(d : ℝ))) t, mul_assoc] at hb₁
  dsimp only [t] at hb₁
  rw [mul_assoc (2 : ℝ), inv_mul_cancel₀ hpos.ne', mul_one] at hb₁
  linarith

/-- For `1 ≤ d` and any `r : ℕ`, `SobolevTypeBall d (2 * r) 2` is a strict subset of
`HasWeakMultiDerivLp d 2 r` because the unit $L^1$-Fourier ball bound can be violated. -/
theorem exists_hasWeakMultiDerivLp_notMem_sobolevTypeBall (d r : ℕ) (_hd : 1 ≤ d) :
    ∃ f : 𝔼[d] → ℝ, HasWeakMultiDerivLp d 2 r f ∧ f ∉ SobolevTypeBall d (2 * (r : ℝ)) 2 := by
  obtain ⟨f₀, hf₀, hpos⟩ := exists_mem_sobolevTypeBall_pos_integral d r
  let t : ℝ := 2 * ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f₀ ω‖)⁻¹
  have ht_pos : 0 < t := by positivity
  have hf₀₂ : MemLp f₀ 2 volume := (mem_sobolevTypeBall_iff.mp hf₀).1
  have hsob₀ : HasWeakMultiDerivLp d 2 r f₀ := hasWeakMultiDerivLp_of_mem_sobolevTypeBall hf₀
  refine ⟨t • f₀, ?_, notMem_sobolevTypeBall_two_inv_smul hf₀₂ hpos⟩
  have hmom₀ := (hasWeakMultiDerivLp_iff_integrable_norm_pow_mul_angularFourier_sq (r := r)
    (f := f₀)).mp hsob₀ |>.2
  refine hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq
    (hf₀₂.const_smul t) ((hmom₀.const_mul (t ^ 2)).congr ?_)
  filter_upwards [angularFourier_smul_ae hf₀₂ t] with ω hω
  rw [hω, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht_pos.le, mul_pow]; ring

/-- `SobolevTypeBall d (2 * r) 2` is not closed under positive scalar multiplication, hence is not
itself a linear subspace of `𝔼[d] → ℝ`. -/
theorem not_smul_closed_sobolevTypeBall (d r : ℕ) :
    ∃ (f : 𝔼[d] → ℝ) (t : ℝ), 0 < t ∧
      f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2 ∧ t • f ∉ SobolevTypeBall d (2 * (r : ℝ)) 2 := by
  obtain ⟨f₀, hf₀, hpos⟩ := exists_mem_sobolevTypeBall_pos_integral d r
  exact ⟨f₀, 2 * ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f₀ ω‖)⁻¹, by positivity,
    hf₀, notMem_sobolevTypeBall_two_inv_smul (mem_sobolevTypeBall_iff.mp hf₀).1 hpos⟩

/-- Every element of `sobolevBallSubmodule d r` scales positively into
`SobolevTypeBall d (2 * r) 2`. -/
theorem exists_pos_smul_mem_sobolevTypeBall_of_mem_sobolevBallSubmodule {d r : ℕ}
    {p : FourierHilbertSpace d r} (hp : p ∈ sobolevBallSubmodule d r) :
    ∃ c : ℝ, 0 < c ∧ (c • (p.1.ofLp.1 : 𝔼[d] → ℝ)) ∈ SobolevTypeBall d (2 * (r : ℝ)) 2 := by
  let f : 𝔼[d] → ℝ := (p.1.ofLp.1 : 𝔼[d] → ℝ)
  have hsob : HasWeakMultiDerivLp d 2 r f :=
    (hasWeakMultiDerivLp_iff_exists_wkp (by norm_num : (1 : ℝ≥0∞) < 2)
      ENNReal.ofNat_ne_top r).mpr ⟨fourierHilbertToWkp d r p, value_fourierHilbertToWkp_ae_eq p⟩
  exact exists_pos_smul_mem_sobolevTypeBall (Lp.memLp p.1.ofLp.1)
    (mem_sobolevBallSubmodule_iff.mp hp)
    (hasWeakMultiDerivLp_iff_integrable_norm_pow_mul_angularFourier_sq.mp hsob).2

/-- Inside `FourierHilbertSpace d r`, the real linear span of elements representing
`SobolevTypeBall d (2 * r) 2` equals `sobolevBallSubmodule d r`. -/
theorem span_sobolevTypeBall_eq_sobolevBallSubmodule (d r : ℕ) :
    Submodule.span ℝ {p : FourierHilbertSpace d r |
        (p.1.ofLp.1 : 𝔼[d] → ℝ) ∈ SobolevTypeBall d (2 * (r : ℝ)) 2} =
      sobolevBallSubmodule d r := by
  refine le_antisymm
    (Submodule.span_le.mpr fun p hp ↦
      mem_sobolevBallSubmodule_iff.mpr (mem_sobolevTypeBall_iff.mp hp).2.1)
    fun p hp ↦ ?_
  obtain ⟨c, hc_pos, hcmem⟩ := exists_pos_smul_mem_sobolevTypeBall_of_mem_sobolevBallSubmodule hp
  have hsmul_mem : c • p ∈ {q : FourierHilbertSpace d r |
      (q.1.ofLp.1 : 𝔼[d] → ℝ) ∈ SobolevTypeBall d (2 * (r : ℝ)) 2} := by
    refine mem_sobolevTypeBall_congr_ae ?_ hcmem
    filter_upwards [Lp.coeFn_smul c p.1.ofLp.1] with x hx
    change c * (p.1.ofLp.1 : 𝔼[d] → ℝ) x = (c • p.1.ofLp.1 : 𝕃ℝ[d, 2]) x
    rw [hx, Pi.smul_apply, smul_eq_mul]
  rw [show p = c⁻¹ • (c • p) by simp [hc_pos.ne']]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hsmul_mem)

private lemma not_surjective_sobolevBallToWkp_of_witness {d r : ℕ} {f : 𝔼[d] → ℝ}
    (hsob : HasWeakMultiDerivLp d 2 r f) (hnint : ¬ Integrable (angularFourier f) volume) :
    ¬ Function.Surjective (sobolevBallToWkp d r) ∧ sobolevBallSubmodule d r ≠ ⊤ := by
  obtain ⟨hf₂, hmom⟩ := hasWeakMultiDerivLp_iff_integrable_norm_pow_mul_angularFourier_sq.mp hsob
  obtain ⟨w, hw⟩ := (hasWeakMultiDerivLp_iff_exists_wkp (by norm_num : (1 : ℝ≥0∞) < 2)
    ENNReal.ofNat_ne_top r).mp hsob
  refine ⟨fun hsurj ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hsurj w
    have h1 := value_fourierHilbertToWkp_ae_eq q.1
    rw [← sobolevBallToWkp_apply q, hq] at h1
    have hF := angularFourier_congr_ae (h1.symm.trans hw)
    exact hnint (hF ▸ mem_sobolevBallSubmodule_iff.mp q.2)
  · obtain ⟨p, hp_ae⟩ := mem_fourierHilbertGraph_of_integrable hf₂ hmom
    have hF := angularFourier_congr_ae hp_ae
    exact hnint (hF ▸ mem_sobolevBallSubmodule_iff.mp (htop ▸ Submodule.mem_top))

/-! ### 3. Paper's radial Fourier counterexample for $2r < d$ -/

/-- Radial power-law Fourier spectrum $\Psi(\omega) = 1$ for $\|\omega\| \le 1$ and
$\|\omega\|^{-p}$ for $\|\omega\| > 1$. -/
noncomputable def radialTailSpectrum (d : ℕ) (p : ℝ) (ω : 𝔼[d]) : ℂ :=
  if ‖ω‖ ≤ 1 then 1 else ((‖ω‖ ^ (-p) : ℝ) : ℂ)

theorem radialTailSpectrum_def (d : ℕ) (p : ℝ) (ω : 𝔼[d]) :
    radialTailSpectrum d p ω = if ‖ω‖ ≤ 1 then 1 else ((‖ω‖ ^ (-p) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem radialTailSpectrum_apply (d : ℕ) (p : ℝ) (ω : 𝔼[d]) :
    radialTailSpectrum d p ω = if ‖ω‖ ≤ 1 then 1 else ((‖ω‖ ^ (-p) : ℝ) : ℂ) := by rfl

theorem radialTailSpectrum_hermitian (d : ℕ) (p : ℝ) (ω : 𝔼[d]) :
    radialTailSpectrum d p (-ω) = starRingEnd ℂ (radialTailSpectrum d p ω) := by
  simp only [radialTailSpectrum_apply, norm_neg]; split_ifs <;> simp

private lemma measurable_radialTailSpectrum (d : ℕ) (p : ℝ) :
    Measurable (radialTailSpectrum d p) := by
  rw [show radialTailSpectrum d p = fun ω ↦ if ‖ω‖ ≤ 1 then (1 : ℂ) else ((‖ω‖ ^ (-p) : ℝ) : ℂ)
    from funext (radialTailSpectrum_apply d p)]
  exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_const (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const (-p)))

private lemma norm_radialTailSpectrum_le_one {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (ω : 𝔼[d]) :
    ‖radialTailSpectrum d p ω‖ ≤ 1 := by
  rw [radialTailSpectrum_apply]; split_ifs with h1
  · simp
  · push Not at h1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1.le (neg_nonpos.mpr hp)

/-- For `ε > 0`, `radialTailSpectrum d ((r : ℝ) + ((d : ℝ) + ε) / 2)` belongs to $L^2(\mathbb{R}^d)$
and has finite $r$-th Sobolev radial weight moment. -/
theorem integrable_norm_pow_mul_radialTailSpectrum_sq {d r : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) *
      ‖radialTailSpectrum d ((r : ℝ) + ((d : ℝ) + ε) / 2) ω‖ ^ 2) volume := by
  let p : ℝ := (r : ℝ) + ((d : ℝ) + ε) / 2
  let q : ℝ := (2 : ℝ) ^ (-ε)
  have hp_nn : 0 ≤ p := by positivity
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hmeas : AEStronglyMeasurable
      (fun ω : 𝔼[d] ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖radialTailSpectrum d p ω‖ ^ 2) volume :=
    ((continuous_norm.measurable.pow_const _).mul
      (((measurable_radialTailSpectrum d p).norm).pow_const 2)).aestronglyMeasurable
  refine integrable_of_dyadicShell_bound hmeas (C₀ := (Real.sqrt d) ^ (2 * (r : ℝ)))
    (fun ω hω ↦ ?_) (c := fun k ↦ ((2 : ℝ) ^ (-(d : ℝ)) * q) ^ k) (fun _ ↦ by positivity)
    (fun k ω hω ↦ ?_) (summable_rpow_mul_volume_real_dyadicShell d hq_nn hq_lt)
  · have hnorm_le : ‖ω‖ ≤ Real.sqrt d := by
      simpa using norm_le_sqrt_dim_mul_of_mem_freqCube zero_le_one hω
    have hΨ := norm_radialTailSpectrum_le_one hp_nn ω
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    calc ‖ω‖ ^ (2 * (r : ℝ)) * ‖radialTailSpectrum d p ω‖ ^ 2
        ≤ (Real.sqrt d) ^ (2 * (r : ℝ)) * 1 ^ 2 :=
          mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by positivity))
            (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_one]; exact hΨ))
            (sq_nonneg _) (by positivity)
      _ = (Real.sqrt d) ^ (2 * (r : ℝ)) := by rw [one_pow, mul_one]
  · have hlt : (2 : ℝ) ^ k < ‖ω‖ := lt_norm_of_notMem_freqCube hω.2
    have hgt1 : 1 < ‖ω‖ := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans_lt hlt
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), radialTailSpectrum_apply,
      ite_eq_right_iff.mpr (fun h ↦ ((not_le.mpr hgt1) h).elim), Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast (‖ω‖ ^ (-p)) 2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_add (zero_lt_one.trans hgt1),
      show 2 * (r : ℝ) + -p * (2 : ℕ) = -((d : ℝ) + ε) by dsimp only [p]; push_cast; ring]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlt.le
      (neg_nonpos.mpr (by positivity))).trans_eq ?_
    rw [pow_two_rpow_neg, show -((d : ℝ) + ε) = -(d : ℝ) + (-ε) by ring,
      Real.rpow_add zero_lt_two, mul_pow]

theorem memLp_radialTailSpectrum {d r : ℕ} {ε : ℝ} (hε : 0 < ε) :
    MemLp (radialTailSpectrum d ((r : ℝ) + ((d : ℝ) + ε) / 2)) 2 volume := by
  let p : ℝ := (r : ℝ) + ((d : ℝ) + ε) / 2
  have hp_nn : 0 ≤ p := by positivity
  have hmeas : AEStronglyMeasurable (radialTailSpectrum d p) volume :=
    (measurable_radialTailSpectrum d p).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hcube : IntegrableOn (fun ω ↦ ‖radialTailSpectrum d p ω‖ ^ 2) (freqCube d 1) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (freqCube d 1)) :=
      isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d 1).ne
    refine Integrable.of_bound (hmeas.norm.pow 2).restrict 1 (.of_forall fun ω ↦ ?_)
    have hΨ := norm_radialTailSpectrum_le_one hp_nn ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (radialTailSpectrum d p ω)]
  have hcompl : IntegrableOn (fun ω ↦ ‖radialTailSpectrum d p ω‖ ^ 2) (freqCube d 1)ᶜ volume := by
    refine (integrable_norm_pow_mul_radialTailSpectrum_sq (d := d) (r := r) hε).integrableOn.mono'
      (hmeas.norm.pow 2).restrict ?_
    rw [ae_restrict_iff' (measurableSet_freqCube d 1).compl]
    refine .of_forall fun ω hω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_rpow (lt_norm_of_notMem_freqCube hω).le (by positivity))
  have hunion := hcube.union hcompl
  rwa [Set.union_compl_self, integrableOn_univ] at hunion

/-- When `0 < ε` and `2 * r + ε ≤ d`, `radialTailSpectrum d (r + (d + ε)/2)` is not integrable. -/
theorem not_integrable_radialTailSpectrum {d r : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hle : 2 * (r : ℝ) + ε ≤ d) :
    ¬ Integrable (radialTailSpectrum d ((r : ℝ) + ((d : ℝ) + ε) / 2)) volume := by
  let p : ℝ := (r : ℝ) + ((d : ℝ) + ε) / 2
  have hd1 : 1 ≤ d := by
    have hpos : (0 : ℝ) < d := by linarith [Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hpos)
  have hp_le_d : p ≤ d := by dsimp only [p]; linarith
  let A : ℝ := max 1 (2 * Real.sqrt d)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let a : ℕ → ℝ := fun k ↦ A ^ (-p) * ((2 : ℝ) ^ (-p)) ^ k
  refine not_integrable_of_dyadicShell_lower (a := a) (fun _ ↦ by positivity) (fun k ω hω ↦ ?_) ?_
  · have hgt1 : 1 < ‖ω‖ :=
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans_lt (lt_norm_of_notMem_freqCube hω.2)
    have hle_norm : ‖ω‖ ≤ A * (2 : ℝ) ^ k :=
      (norm_le_two_mul_sqrt_dim_mul_pow_two hω).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
    rw [radialTailSpectrum_apply, ite_eq_right_iff.mpr (fun h ↦ ((not_le.mpr hgt1) h).elim),
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc a k = (A * (2 : ℝ) ^ k) ^ (-p) := by
          dsimp only [a]; rw [Real.mul_rpow hA_pos.le (by positivity), pow_two_rpow_neg]
      _ ≤ ‖ω‖ ^ (-p) := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hgt1) hle_norm
            (by dsimp only [p]; linarith)
  · have hcd_pos : 0 < ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d := by
      have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd1
      nlinarith
    have hc₀_pos : 0 < (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * A ^ (-p) := by positivity
    intro hsum
    have hlower : ∀ k : ℕ, (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * A ^ (-p) ≤
        a k * volume.real (dyadicShell d k) := fun k ↦ by
      rw [volume_real_dyadicShell]
      have hpow : 1 ≤ ((2 : ℝ) ^ (-p)) ^ k * ((2 : ℝ) ^ d) ^ k := by
        rw [← mul_pow, ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add zero_lt_two]
        exact one_le_pow₀ (Real.one_le_rpow (by norm_num) (by linarith))
      calc (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * A ^ (-p)
          = (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * A ^ (-p) * 1 := (mul_one _).symm
        _ ≤ (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * A ^ (-p) *
              (((2 : ℝ) ^ (-p)) ^ k * ((2 : ℝ) ^ d) ^ k) :=
            mul_le_mul_of_nonneg_left hpow hc₀_pos.le
        _ = a k * (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) := by
            dsimp only [a]; ring
    have hconst : Summable (fun _k : ℕ ↦ (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * A ^ (-p)) :=
      Summable.of_nonneg_of_le (fun _ ↦ hc₀_pos.le) hlower hsum
    exact hc₀_pos.ne' (tendsto_const_nhds_iff.mp hconst.tendsto_atTop_zero)

/-- Explicit witness `f : 𝔼[d] → ℝ` in $\mathcal{W}^{r, 2}(\mathbb{R}^d)$ with non-integrable
angular Fourier transform when `0 < ε` and `2 * r + ε ≤ d`. -/
theorem exists_hasWeakMultiDerivLp_not_integrable_angularFourier_of_two_mul_lt {d r : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hle : 2 * (r : ℝ) + ε ≤ d) :
    ∃ f : 𝔼[d] → ℝ, HasWeakMultiDerivLp d 2 r f ∧ ¬ Integrable (angularFourier f) volume ∧
      ¬ ∃ c : ℝ, c ≠ 0 ∧ c • f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2 := by
  let p : ℝ := (r : ℝ) + ((d : ℝ) + ε) / 2
  obtain ⟨f, hf₂, hf_ae⟩ := exists_real_of_hermitian_memLp
    (memLp_radialTailSpectrum (d := d) (r := r) hε) (radialTailSpectrum_hermitian d p)
  have hmom : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume :=
    (integrable_norm_pow_mul_radialTailSpectrum_sq (d := d) (r := r) hε).congr
      (by filter_upwards [hf_ae] with ω hω; rw [hω])
  have hsob := hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq hf₂ hmom
  have hnint : ¬ Integrable (angularFourier f) volume := fun hint ↦
    not_integrable_radialTailSpectrum hε hle (hint.congr hf_ae)
  refine ⟨f, hsob, hnint, ?_⟩
  rintro ⟨c, hc0, hmem⟩
  have hc_int : Integrable (angularFourier (c • f)) volume :=
    (mem_sobolevTypeBall_iff.mp hmem).2.1
  refine hnint ((hc_int.smul (c⁻¹ : ℂ)).congr ?_)
  filter_upwards [angularFourier_smul_ae hf₂ c] with ω hω
  rw [Pi.smul_apply, hω, Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc0), one_mul]

/-- Proper subspace half of Lemma 2 when `2 * r < d`: `sobolevBallToWkp d r` is not surjective
and `sobolevBallSubmodule d r ≠ ⊤`. -/
theorem not_surjective_sobolevBallToWkp_of_two_mul_lt {d r : ℕ} (hdr : 2 * r < d) :
    ¬ Function.Surjective (sobolevBallToWkp d r) ∧ sobolevBallSubmodule d r ≠ ⊤ := by
  obtain ⟨f, hsob, hnint, -⟩ :=
    exists_hasWeakMultiDerivLp_not_integrable_angularFourier_of_two_mul_lt
      zero_lt_one (by exact_mod_cast hdr : 2 * (r : ℝ) + 1 ≤ d)
  exact not_surjective_sobolevBallToWkp_of_witness hsob hnint

/-! ### 4. Logarithmic boundary construction for $2r = d$ and all $2r \le d$ -/

/-- Boundary logarithmic radial Fourier spectrum
$\Psi(\omega) = (1 + \|\omega\|)^{-d} (\log(e + \|\omega\|))^{-1}$. -/
noncomputable def radialLogSpectrum (d : ℕ) (ω : 𝔼[d]) : ℂ :=
  (((1 + ‖ω‖) ^ (-(d : ℝ)) * (Real.log (Real.exp 1 + ‖ω‖))⁻¹ : ℝ) : ℂ)

theorem radialLogSpectrum_def (d : ℕ) (ω : 𝔼[d]) : radialLogSpectrum d ω =
    (((1 + ‖ω‖) ^ (-(d : ℝ)) * (Real.log (Real.exp 1 + ‖ω‖))⁻¹ : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem radialLogSpectrum_apply (d : ℕ) (ω : 𝔼[d]) : radialLogSpectrum d ω =
    (((1 + ‖ω‖) ^ (-(d : ℝ)) * (Real.log (Real.exp 1 + ‖ω‖))⁻¹ : ℝ) : ℂ) := by rfl

theorem radialLogSpectrum_hermitian (d : ℕ) (ω : 𝔼[d]) :
    radialLogSpectrum d (-ω) = starRingEnd ℂ (radialLogSpectrum d ω) := by
  simp [radialLogSpectrum_apply]

private lemma one_le_log_exp_add_norm {d : ℕ} (ω : 𝔼[d]) :
    1 ≤ Real.log (Real.exp 1 + ‖ω‖) := by
  have hle : Real.exp 1 ≤ Real.exp 1 + ‖ω‖ := le_add_of_nonneg_right (norm_nonneg ω)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + ‖ω‖) := Real.log_le_log (Real.exp_pos 1) hle

private lemma continuous_radialLogSpectrum (d : ℕ) : Continuous (radialLogSpectrum d) := by
  rw [show radialLogSpectrum d = fun ω ↦
      (((1 + ‖ω‖) ^ (-(d : ℝ)) * (Real.log (Real.exp 1 + ‖ω‖))⁻¹ : ℝ) : ℂ) from
    funext (radialLogSpectrum_apply d)]
  refine Complex.continuous_ofReal.comp (Continuous.mul ?_ ?_)
  · exact ((continuous_const : Continuous fun _ : 𝔼[d] ↦ (1 : ℝ)).add continuous_norm).rpow_const
      fun ω ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg ω)).ne'
  · exact (((continuous_const : Continuous fun _ : 𝔼[d] ↦ Real.exp 1).add continuous_norm).log
      fun ω ↦ (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (norm_nonneg ω)).ne').inv₀
      fun ω ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_norm ω))

private lemma norm_radialLogSpectrum_le_one (d : ℕ) (ω : 𝔼[d]) :
    ‖radialLogSpectrum d ω‖ ≤ 1 := by
  have h1 : (1 + ‖ω‖) ^ (-(d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
      (neg_nonpos.mpr (Nat.cast_nonneg d))
  have h2 : (Real.log (Real.exp 1 + ‖ω‖))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_log_exp_add_norm ω)
  rw [radialLogSpectrum_apply, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_norm ω))))]
  nlinarith [Real.rpow_nonneg (by linarith [norm_nonneg ω] : 0 ≤ 1 + ‖ω‖) (-(d : ℝ)),
    inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_norm ω))]

/-- For `1 ≤ d` and `2 * r = d`, `‖ω‖^(2r) * ‖radialLogSpectrum d ω‖^2` is integrable. -/
theorem integrable_norm_pow_mul_radialLogSpectrum_sq {d r : ℕ} (_hd : 1 ≤ d) (hdr : 2 * r = d) :
    Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖radialLogSpectrum d ω‖ ^ 2) volume := by
  have hmeas : AEStronglyMeasurable
      (fun ω : 𝔼[d] ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖radialLogSpectrum d ω‖ ^ 2) volume :=
    ((continuous_norm.measurable.pow_const _).mul
      (((continuous_radialLogSpectrum d).measurable.norm).pow_const 2)).aestronglyMeasurable
  let Clog : ℝ := (Real.log 2)⁻¹ ^ 2
  let c : ℕ → ℝ := fun k ↦
    if k = 0 then (2 * Real.sqrt d) ^ d else Clog * ((k : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ (-(d : ℝ))) ^ k
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by dsimp only [c]; split_ifs <;> positivity
  refine integrable_of_dyadicShell_bound hmeas (C₀ := (Real.sqrt d) ^ d)
    (fun ω hω ↦ ?_) (c := c) hc_nn (fun k ω hω ↦ ?_) ?_
  · have hnorm_le : ‖ω‖ ≤ Real.sqrt d := by
      simpa using norm_le_sqrt_dim_mul_of_mem_freqCube zero_le_one hω
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)),
      show (2 : ℝ) * (r : ℝ) = (d : ℝ) by exact_mod_cast hdr, Real.rpow_natCast]
    calc ‖ω‖ ^ d * ‖radialLogSpectrum d ω‖ ^ 2
        ≤ (Real.sqrt d) ^ d * 1 ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_le d)
            (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_one]
                              exact norm_radialLogSpectrum_le_one d ω))
            (sq_nonneg _) (by positivity)
      _ = (Real.sqrt d) ^ d := by rw [one_pow, mul_one]
  · have hpow_eq : ‖ω‖ ^ (2 * (r : ℝ)) = ‖ω‖ ^ (d : ℝ) := by congr 1; exact_mod_cast hdr
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), hpow_eq]
    by_cases hk0 : k = 0
    · subst hk0
      have hnorm_le : ‖ω‖ ≤ 2 * Real.sqrt d := by
        simpa using norm_le_two_mul_sqrt_dim_mul_pow_two hω
      have hΨsq : ‖radialLogSpectrum d ω‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (radialLogSpectrum d ω), norm_radialLogSpectrum_le_one d ω]
      rw [show c 0 = (2 * Real.sqrt d) ^ d from ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Real.rpow_natCast]
      calc ‖ω‖ ^ d * ‖radialLogSpectrum d ω‖ ^ 2
          ≤ (2 * Real.sqrt d) ^ d * 1 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_le d) hΨsq (by positivity)
              (by positivity)
        _ = (2 * Real.sqrt d) ^ d := mul_one _
    · rw [show c k = Clog * ((k : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ (-(d : ℝ))) ^ k from
        ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
      have hlt : (2 : ℝ) ^ k < ‖ω‖ := lt_norm_of_notMem_freqCube hω.2
      have hpow_le : ‖ω‖ ^ (d : ℝ) * ((1 + ‖ω‖) ^ (-(d : ℝ))) ^ 2 ≤
          ((2 : ℝ) ^ (-(d : ℝ))) ^ k := by
        have h1 : ‖ω‖ ^ (d : ℝ) * (1 + ‖ω‖) ^ (-(d : ℝ)) ≤ 1 := by
          calc ‖ω‖ ^ (d : ℝ) * (1 + ‖ω‖) ^ (-(d : ℝ))
              ≤ (1 + ‖ω‖) ^ (d : ℝ) * (1 + ‖ω‖) ^ (-(d : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (Nat.cast_nonneg d))
                  (by positivity)
            _ = 1 := by rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        have h2 : (1 + ‖ω‖) ^ (-(d : ℝ)) ≤ ((2 : ℝ) ^ (-(d : ℝ))) ^ k :=
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (neg_nonpos.mpr (Nat.cast_nonneg d))).trans_eq (pow_two_rpow_neg k (d : ℝ))
        calc ‖ω‖ ^ (d : ℝ) * ((1 + ‖ω‖) ^ (-(d : ℝ))) ^ 2
            = (‖ω‖ ^ (d : ℝ) * (1 + ‖ω‖) ^ (-(d : ℝ))) * (1 + ‖ω‖) ^ (-(d : ℝ)) := by ring
          _ ≤ 1 * ((2 : ℝ) ^ (-(d : ℝ))) ^ k := mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = ((2 : ℝ) ^ (-(d : ℝ))) ^ k := one_mul _
      have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 + ‖ω‖) := by
        rw [← Real.log_pow 2 k]
        exact Real.log_le_log (by positivity) (by linarith [Real.exp_pos 1])
      have hinv_le : (Real.log (Real.exp 1 + ‖ω‖))⁻¹ ≤ (Real.log 2)⁻¹ * (k : ℝ)⁻¹ := by
        rw [← mul_inv, mul_comm]
        exact inv_anti₀ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
          (Real.log_pos one_lt_two)) hlog_ge
      have hinv_sq : ((Real.log (Real.exp 1 + ‖ω‖))⁻¹) ^ 2 ≤ Clog * ((k : ℝ) ^ 2)⁻¹ := by
        have hsq : ((Real.log (Real.exp 1 + ‖ω‖))⁻¹) ^ 2 ≤
            ((Real.log 2)⁻¹ * (k : ℝ)⁻¹) ^ 2 := by
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_norm ω))),
            abs_of_nonneg (by positivity)]
          exact hinv_le
        refine hsq.trans_eq ?_; dsimp only [Clog]; rw [mul_pow, inv_pow, inv_pow]
      rw [radialLogSpectrum_apply, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_norm ω)))),
        mul_pow]
      calc ‖ω‖ ^ (d : ℝ) * (((1 + ‖ω‖) ^ (-(d : ℝ))) ^ 2 * ((Real.log (Real.exp 1 + ‖ω‖))⁻¹) ^ 2)
          = (‖ω‖ ^ (d : ℝ) * ((1 + ‖ω‖) ^ (-(d : ℝ))) ^ 2) *
              ((Real.log (Real.exp 1 + ‖ω‖))⁻¹) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ (-(d : ℝ))) ^ k * (Clog * ((k : ℝ) ^ 2)⁻¹) :=
            mul_le_mul hpow_le hinv_sq (by positivity) (by positivity)
        _ = Clog * ((k : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ (-(d : ℝ))) ^ k := by ring
  · rw [← summable_nat_add_iff 1]
    have hform : (fun k : ℕ ↦ c (k + 1) * volume.real (dyadicShell d (k + 1))) =
        fun k : ℕ ↦ (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * Clog) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      ext k
      have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [show c (k + 1) = Clog * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ (-(d : ℝ))) ^ (k + 1)
          from ite_eq_right_iff.mpr (fun h ↦ (hk1 h).elim), volume_real_dyadicShell]
      calc Clog * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ (-(d : ℝ))) ^ (k + 1) *
            (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ (k + 1))
          = (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * Clog) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
              (((2 : ℝ) ^ (-(d : ℝ))) ^ (k + 1) * ((2 : ℝ) ^ d) ^ (k + 1)) := by ring
        _ = (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * Clog) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [pow_neg_dim_mul_pow_dim_cancel, mul_one]
    rw [hform]
    exact ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left _

theorem memLp_radialLogSpectrum {d : ℕ} (hd : 1 ≤ d) :
    MemLp (radialLogSpectrum d) 2 volume := by
  have hmeas : AEStronglyMeasurable (radialLogSpectrum d) volume :=
    (continuous_radialLogSpectrum d).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hmeas' : AEStronglyMeasurable (fun ω : 𝔼[d] ↦ (1 + ‖ω‖) ^ (-2 * (d : ℝ))) volume :=
    (((continuous_const : Continuous fun _ : 𝔼[d] ↦ (1 : ℝ)).add continuous_norm).rpow_const
      fun ω ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one
        (norm_nonneg ω)).ne').aestronglyMeasurable
  let q : ℝ := (2 : ℝ) ^ (-(d : ℝ))
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
  have hdom : Integrable (fun ω : 𝔼[d] ↦ (1 + ‖ω‖) ^ (-2 * (d : ℝ))) volume := by
    refine integrable_of_dyadicShell_bound hmeas' (C₀ := 1) (fun ω _ ↦ ?_)
      (c := fun k ↦ (q * q) ^ k) (fun _ ↦ by positivity) (fun k ω hω ↦ ?_)
      (summable_rpow_mul_volume_real_dyadicShell d hq_nn hq_lt)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
    · have hlt : (2 : ℝ) ^ k < ‖ω‖ := lt_norm_of_notMem_freqCube hω.2
      rw [Real.norm_of_nonneg (by positivity)]
      refine (Real.rpow_le_rpow_of_nonpos (pow_pos zero_lt_two k) (by linarith)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))).trans_eq ?_
      rw [show -2 * (d : ℝ) = -(2 * (d : ℝ)) by ring, pow_two_rpow_neg,
        show -(2 * (d : ℝ)) = -(d : ℝ) + -(d : ℝ) by ring, Real.rpow_add zero_lt_two, mul_pow]
  refine hdom.mono' (hmeas.norm.pow 2) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), radialLogSpectrum_apply, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_norm ω)))),
    mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-(d : ℝ))) 2,
    ← Real.rpow_mul (by positivity), show -(d : ℝ) * (2 : ℕ) = -2 * (d : ℝ) by push_cast; ring]
  have h1 := inv_le_one_of_one_le₀ (one_le_log_exp_add_norm ω)
  have hlog_inv : ((Real.log (Real.exp 1 + ‖ω‖))⁻¹) ^ 2 ≤ 1 := by
    nlinarith [inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_norm ω))]
  exact mul_le_of_le_one_right (by positivity) hlog_inv

theorem not_integrable_radialLogSpectrum {d : ℕ} (hd : 1 ≤ d) :
    ¬ Integrable (radialLogSpectrum d) volume := by
  let A : ℝ := 1 + 2 * Real.sqrt d
  let B : ℝ := Real.exp 1 + 2 * Real.sqrt d
  let L : ℝ := Real.log B + Real.log 2
  have hA_pos : 0 < A := by positivity
  have hlogB_ge : 1 ≤ Real.log B := by
    have hB_ge : Real.exp 1 ≤ B := le_add_of_nonneg_right (by positivity)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) hB_ge
  have hL_pos : 0 < L := by linarith [Real.log_pos one_lt_two]
  let a : ℕ → ℝ := fun k ↦
    A ^ (-(d : ℝ)) * L⁻¹ * ((2 : ℝ) ^ (-(d : ℝ))) ^ k * (((k + 1 : ℕ) : ℝ))⁻¹
  refine not_integrable_of_dyadicShell_lower (a := a) (fun _ ↦ by positivity) (fun k ω hω ↦ ?_) ?_
  · have hnorm_le := norm_le_two_mul_sqrt_dim_mul_pow_two hω
    have h2k_ge1 : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hpow_ge : A ^ (-(d : ℝ)) * ((2 : ℝ) ^ (-(d : ℝ))) ^ k ≤ (1 + ‖ω‖) ^ (-(d : ℝ)) := by
      calc A ^ (-(d : ℝ)) * ((2 : ℝ) ^ (-(d : ℝ))) ^ k
          = (A * (2 : ℝ) ^ k) ^ (-(d : ℝ)) := by
            rw [Real.mul_rpow hA_pos.le (by positivity), pow_two_rpow_neg]
        _ ≤ (1 + ‖ω‖) ^ (-(d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp only [A]; nlinarith)
              (neg_nonpos.mpr (Nat.cast_nonneg d))
    have hlog_le : Real.log (Real.exp 1 + ‖ω‖) ≤ ((k + 1 : ℕ) : ℝ) * L := by
      have hexp_le : Real.exp 1 + ‖ω‖ ≤ B * (2 : ℝ) ^ k := by
        dsimp only [B]; nlinarith [Real.exp_pos 1]
      calc Real.log (Real.exp 1 + ‖ω‖)
          ≤ Real.log (B * (2 : ℝ) ^ k) := Real.log_le_log (by positivity) hexp_le
        _ = Real.log B + (k : ℝ) * Real.log 2 := by
            have hB_pos : 0 < B := by positivity
            rw [Real.log_mul hB_pos.ne' (by positivity), Real.log_pow]
        _ ≤ ((k + 1 : ℕ) : ℝ) * L := by
            dsimp only [L]; push_cast; nlinarith [Real.log_pos one_lt_two]
    have hinv_ge : L⁻¹ * (((k + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (Real.exp 1 + ‖ω‖))⁻¹ := by
      rw [← mul_inv, mul_comm L]
      exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_norm ω)) hlog_le
    rw [radialLogSpectrum_apply, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_norm ω))))]
    calc a k = (A ^ (-(d : ℝ)) * ((2 : ℝ) ^ (-(d : ℝ))) ^ k) * (L⁻¹ * (((k + 1 : ℕ) : ℝ))⁻¹) :=
          by dsimp only [a]; ring
      _ ≤ (1 + ‖ω‖) ^ (-(d : ℝ)) * (Real.log (Real.exp 1 + ‖ω‖))⁻¹ :=
          mul_le_mul hpow_ge hinv_ge (by positivity) (by positivity)
  · have hcd_pos : 0 < ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d := by
      have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd
      nlinarith
    let C : ℝ := ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * A ^ (-(d : ℝ)) * L⁻¹
    have hC_pos : 0 < C := by positivity
    have hform : (fun k : ℕ ↦ a k * volume.real (dyadicShell d k)) =
        fun k : ℕ ↦ C * (((k + 1 : ℕ) : ℝ))⁻¹ := by
      ext k; rw [volume_real_dyadicShell]; dsimp only [a, C]
      calc A ^ (-(d : ℝ)) * L⁻¹ * ((2 : ℝ) ^ (-(d : ℝ))) ^ k * (((k + 1 : ℕ) : ℝ))⁻¹ *
            (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k)
          = C * (((k + 1 : ℕ) : ℝ))⁻¹ * (((2 : ℝ) ^ (-(d : ℝ))) ^ k * ((2 : ℝ) ^ d) ^ k) := by
            ring
        _ = C * (((k + 1 : ℕ) : ℝ))⁻¹ := by rw [pow_neg_dim_mul_pow_dim_cancel, mul_one]
    rw [hform]; intro hsum
    have hinv : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
      simpa [hC_pos.ne'] using hsum.mul_left C⁻¹
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

/-- Proper subspace half at the boundary `2 * r = d` (`2 ≤ d`). -/
theorem not_surjective_sobolevBallToWkp_of_two_mul_eq {d r : ℕ} (hd : 2 ≤ d) (hdr : 2 * r = d) :
    ¬ Function.Surjective (sobolevBallToWkp d r) ∧ sobolevBallSubmodule d r ≠ ⊤ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨f, hf₂, hf_ae⟩ := exists_real_of_hermitian_memLp
    (memLp_radialLogSpectrum hd1) (radialLogSpectrum_hermitian d)
  have hmom : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume :=
    (integrable_norm_pow_mul_radialLogSpectrum_sq hd1 hdr).congr
      (by filter_upwards [hf_ae] with ω hω; rw [hω])
  exact not_surjective_sobolevBallToWkp_of_witness
    (hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq hf₂ hmom)
    fun hint ↦ not_integrable_radialLogSpectrum hd1 (hint.congr hf_ae)

/-- Proper subspace half for all `1 ≤ d` and `2 * r ≤ d` (combining `2 * r < d` and `2 * r = d`).
-/
theorem not_surjective_sobolevBallToWkp_of_two_mul_le {d r : ℕ} (hd : 1 ≤ d) (hdr : 2 * r ≤ d) :
    ¬ Function.Surjective (sobolevBallToWkp d r) ∧ sobolevBallSubmodule d r ≠ ⊤ := by
  rcases lt_or_eq_of_le hdr with hlt | heq
  · exact not_surjective_sobolevBallToWkp_of_two_mul_lt hlt
  · exact not_surjective_sobolevBallToWkp_of_two_mul_eq (by omega) heq

/-! ### 5. Surjectivity for $2r > d$, sharp $2r \le d$ characterization, and $(2, 2)$ refutation -/

/-- When `1 ≤ d` and `d < 2 * r`, the weight $(1 + \|\omega\|^{2r})^{-1}$ is integrable on
$\mathbb{R}^d$. -/
theorem integrable_inv_one_add_norm_pow {d r : ℕ} (_hd : 1 ≤ d) (hdr : d < 2 * r) :
    Integrable (fun ω : 𝔼[d] ↦ (1 + ‖ω‖ ^ (2 * (r : ℝ)))⁻¹) volume := by
  have hmeas : AEStronglyMeasurable (fun ω : 𝔼[d] ↦ (1 + ‖ω‖ ^ (2 * (r : ℝ)))⁻¹) volume := by
    have heq : (fun ω : 𝔼[d] ↦ (1 + ‖ω‖ ^ (2 * (r : ℝ)))⁻¹) =
        fun ω ↦ (1 + ‖ω‖ ^ (2 * r))⁻¹ := by
      ext ω; rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [heq]
    refine Continuous.aestronglyMeasurable ?_
    exact ((continuous_const : Continuous fun _ : 𝔼[d] ↦ (1 : ℝ)).add
      (continuous_norm.pow (2 * r))).inv₀ fun ω ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg ω) _)).ne'
  let q : ℝ := (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(2 * (r : ℝ)))
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp only [q]; rw [← Real.rpow_add zero_lt_two]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
      have hdr' : (d : ℝ) < 2 * (r : ℝ) := by exact_mod_cast hdr
      linarith)
  refine integrable_of_dyadicShell_bound hmeas (C₀ := 1) (fun ω _ ↦ ?_)
    (c := fun k ↦ ((2 : ℝ) ^ (-(2 * (r : ℝ)))) ^ k) (fun _ ↦ by positivity)
    (fun k ω hω ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.rpow_nonneg (norm_nonneg ω) (2 * (r : ℝ))])
  · rw [Real.norm_of_nonneg (by positivity)]
    have hlt : (2 : ℝ) ^ k < ‖ω‖ := lt_norm_of_notMem_freqCube hω.2
    have hge : ((2 : ℝ) ^ k) ^ (2 * (r : ℝ)) ≤ 1 + ‖ω‖ ^ (2 * (r : ℝ)) := by
      linarith [Real.rpow_le_rpow (by positivity) hlt.le (by positivity : 0 ≤ 2 * (r : ℝ))]
    exact (inv_anti₀ (by positivity) hge).trans_eq
      (by rw [← Real.rpow_neg (by positivity), pow_two_rpow_neg])
  · have hform : (fun k : ℕ ↦ ((2 : ℝ) ^ (-(2 * (r : ℝ)))) ^ k * volume.real (dyadicShell d k)) =
        fun k : ℕ ↦ (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * q ^ k := by
      ext k; rw [volume_real_dyadicShell]
      have hq_eq : ((2 : ℝ) ^ (-(2 * (r : ℝ)))) ^ k * ((2 : ℝ) ^ d) ^ k = q ^ k := by
        dsimp only [q]; rw [← mul_pow, mul_comm ((2 : ℝ) ^ (d : ℝ)), ← Real.rpow_natCast (2 : ℝ) d]
      calc ((2 : ℝ) ^ (-(2 * (r : ℝ)))) ^ k *
            (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k)
          = (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) *
              (((2 : ℝ) ^ (-(2 * (r : ℝ)))) ^ k * ((2 : ℝ) ^ d) ^ k) := by ring
        _ = (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * q ^ k := by rw [hq_eq]
    rw [hform]; exact (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _

/-- Cauchy–Schwarz Sobolev Fourier integrability: when `1 ≤ d` and `d < 2 * r`, every
$f \in \mathcal{W}^{r, 2}(\mathbb{R}^d)$ satisfies $\mathcal{F}f \in L^1(\mathbb{R}^d)$. -/
theorem integrable_angularFourier_of_hasWeakMultiDerivLp {d r : ℕ} (hd : 1 ≤ d) (hdr : d < 2 * r)
    {f : 𝔼[d] → ℝ} (hf : HasWeakMultiDerivLp d 2 r f) :
    Integrable (angularFourier f) volume := by
  obtain ⟨hf₂, hmom⟩ := hasWeakMultiDerivLp_iff_integrable_norm_pow_mul_angularFourier_sq.mp hf
  have hF_meas := (memLp_angularFourier hf₂).aestronglyMeasurable
  have hw_int := integrable_inv_one_add_norm_pow hd hdr
  let w : 𝔼[d] → ℝ := fun ω ↦ Real.sqrt ((1 + ‖ω‖ ^ (2 * (r : ℝ)))⁻¹)
  let g : 𝔼[d] → ℝ := fun ω ↦ Real.sqrt (1 + ‖ω‖ ^ (2 * (r : ℝ))) * ‖angularFourier f ω‖
  have hw_meas : AEStronglyMeasurable w volume :=
    continuous_sqrt.comp_aestronglyMeasurable hw_int.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume := by
    have hcont : Continuous fun ω : 𝔼[d] ↦ Real.sqrt (1 + ‖ω‖ ^ (2 * (r : ℝ))) := by
      have heq : (fun ω : 𝔼[d] ↦ Real.sqrt (1 + ‖ω‖ ^ (2 * (r : ℝ)))) =
          fun ω ↦ Real.sqrt (1 + ‖ω‖ ^ (2 * r)) := by
        ext ω; rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [heq]; fun_prop
    exact hcont.aestronglyMeasurable.mul hF_meas.norm
  have hw₂ : MemLp w 2 volume :=
    (memLp_two_iff_integrable_sq_norm hw_meas).mpr (hw_int.congr (.of_forall fun ω ↦ by
      dsimp only [w]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]))
  have hg₂ : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg_meas).mpr ?_
    have hcomb : Integrable (fun ω ↦ (1 + ‖ω‖ ^ (2 * (r : ℝ))) * ‖angularFourier f ω‖ ^ 2)
        volume := ((memLp_angularFourier hf₂).norm.integrable_sq.add hmom).congr
      (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
    exact hcomb.congr (.of_forall fun ω ↦ by
      dsimp only [g]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
        Real.sq_sqrt (by positivity)])
  have hnorm_int : Integrable (fun ω ↦ ‖angularFourier f ω‖) volume := by
    refine (hw₂.integrable_mul hg₂).congr (.of_forall fun ω ↦ ?_)
    rw [Pi.mul_apply]; dsimp only [w, g]
    have hpos : 0 < 1 + ‖ω‖ ^ (2 * (r : ℝ)) := by positivity
    rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
      Real.sqrt_one, one_mul]
  exact hnorm_int.mono' hF_meas (.of_forall fun ω ↦ le_rfl)

/-- Every $f \in \mathcal{W}^{r, 2}(\mathbb{R}^d)$ scales positively into
`SobolevTypeBall d (2 * r) 2` whenever `1 ≤ d` and `d < 2 * r`. -/
theorem exists_pos_smul_mem_sobolevTypeBall_of_hasWeakMultiDerivLp {d r : ℕ} (hd : 1 ≤ d)
    (hdr : d < 2 * r) {f : 𝔼[d] → ℝ} (hf : HasWeakMultiDerivLp d 2 r f) :
    ∃ c : ℝ, 0 < c ∧ c • f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2 := by
  obtain ⟨hf₂, hmom⟩ := hasWeakMultiDerivLp_iff_integrable_norm_pow_mul_angularFourier_sq.mp hf
  exact exists_pos_smul_mem_sobolevTypeBall hf₂
    (integrable_angularFourier_of_hasWeakMultiDerivLp hd hdr hf) hmom

/-- When `1 ≤ d` and `d < 2 * r`, `sobolevBallToWkp d r` is surjective onto
`TauCeti.Wkp volume ⊤ 2 r` and `sobolevBallSubmodule d r = ⊤`. -/
theorem surjective_sobolevBallToWkp_of_dim_lt_two_mul {d r : ℕ} (hd : 1 ≤ d) (hdr : d < 2 * r) :
    Function.Surjective (sobolevBallToWkp d r) ∧ sobolevBallSubmodule d r = ⊤ := by
  have htop : sobolevBallSubmodule d r = ⊤ := by
    rw [eq_top_iff]; intro p _
    have hsob : HasWeakMultiDerivLp d 2 r (p.1.ofLp.1 : 𝔼[d] → ℝ) :=
      (hasWeakMultiDerivLp_iff_exists_wkp (by norm_num : (1 : ℝ≥0∞) < 2)
        ENNReal.ofNat_ne_top r).mpr ⟨fourierHilbertToWkp d r p, value_fourierHilbertToWkp_ae_eq p⟩
    exact mem_sobolevBallSubmodule_iff.mpr
      (integrable_angularFourier_of_hasWeakMultiDerivLp hd hdr hsob)
  refine ⟨fun w ↦ ?_, htop⟩
  have hsob : HasWeakMultiDerivLp d 2 r (TauCeti.Wkp.value r w : 𝔼[d] → ℝ) :=
    (hasWeakMultiDerivLp_iff_exists_wkp (by norm_num : (1 : ℝ≥0∞) < 2)
      ENNReal.ofNat_ne_top r).mpr ⟨w, .rfl⟩
  obtain ⟨hf₂, hmom⟩ := hasWeakMultiDerivLp_iff_integrable_norm_pow_mul_angularFourier_sq.mp hsob
  obtain ⟨p, hp_ae⟩ := mem_fourierHilbertGraph_of_integrable hf₂ hmom
  refine ⟨⟨p, htop ▸ Submodule.mem_top⟩, ?_⟩
  rw [sobolevBallToWkp_apply]
  exact TauCeti.Wkp.ext r
    (Lp.ext_iff.mpr (ae_restrict_of_ae ((value_fourierHilbertToWkp_ae_eq p).trans hp_ae)))

/-- Sharp characterization of when `sobolevBallToWkp d r` fails to be surjective (`1 ≤ d`). -/
theorem not_surjective_sobolevBallToWkp_iff {d r : ℕ} (hd : 1 ≤ d) :
    ¬ Function.Surjective (sobolevBallToWkp d r) ↔ 2 * r ≤ d := by
  refine ⟨fun hnsurj ↦ ?_, fun hle ↦ (not_surjective_sobolevBallToWkp_of_two_mul_le hd hle).1⟩
  by_contra! hgt
  exact hnsurj (surjective_sobolevBallToWkp_of_dim_lt_two_mul hd hgt).1

/-- Sharp characterization of when `sobolevBallSubmodule d r` is a proper submodule (`1 ≤ d`). -/
theorem sobolevBallSubmodule_ne_top_iff {d r : ℕ} (hd : 1 ≤ d) :
    sobolevBallSubmodule d r ≠ ⊤ ↔ 2 * r ≤ d := by
  refine ⟨fun hne ↦ ?_, fun hle ↦ (not_surjective_sobolevBallToWkp_of_two_mul_le hd hle).2⟩
  by_contra! hgt
  exact hne (surjective_sobolevBallToWkp_of_dim_lt_two_mul hd hgt).2

/-- Concrete counterexample at `(d, r) = (2, 2)` refuting strictness of the linear span of
$\mathcal{B}_{2r, 2}$ inside $\mathcal{W}^{r, 2}(\mathbb{R}^d)$ when $2r > d$. -/
theorem surjective_sobolevBallToWkp_two_two :
    Function.Surjective (sobolevBallToWkp 2 2) :=
  (surjective_sobolevBallToWkp_of_dim_lt_two_mul (by norm_num) (by norm_num)).1

end Papers.arxiv_2301_04605
