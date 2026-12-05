module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bedin, Andrea Zanella, "Geometry and
   Wideband Performance of a Maximal Ratio Combining Beam", arXiv:2309.02824 (v1),
   https://arxiv.org/abs/2309.02824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.RayleighFading.Beamforming
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2309_02824.BeamGeometryProb
public import Papers.arxiv_2309_02824.SingleDirectionBeam
public import Papers.arxiv_2309_02824.SystemModel
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Wideband Performance of Maximal Ratio Combining Beamforming

Section 4.1 (Eqs. (26)-(36), `M = 1` `3 dB` remark), Eq. (46), and Section 5 Eq. (48) of
Andrea Bedin and Andrea Zanella (`arXiv:2309.02824v1`).

## Source correspondence
* `MRC_arxiv.tex:278-281` (Eq. (26)): `combinedChannelResponse`, `_def`, `_eq`,
  `combinedChannelResponse_delay_diff_counterexample`.
* `MRC_arxiv.tex:285-297` (Eqs. (27)-(29)): `integral_norm_sq_combinedChannelResponse_eq_split`,
  `integral_norm_sq_combinedChannelResponse_eq`.
* `MRC_arxiv.tex:300-323` (Eqs. (30)-(36), `M = 1`): `combinedNoise`, `combinedNoise_def`,
  `mrcNoiseVariance`, `mrcNoiseVariance_def`, `integral_norm_sq_combinedNoise_eq`,
  `integral_norm_sq_mrcWeight`, `integral_mrcNoiseVariance`, `mrcASANR`, `mrcASANR_def`,
  `mrcASANR_eq_ratio`, `mrc_instantaneous_snr_one_path`.
* `MRC_arxiv.tex:442-445` (Eqs. (45)-(46)) & `472-474` (Eq. (48)):
  `singleDirASANRApprox_div_mrcASANR_eq`, `blockedCombinedChannelResponse_eq`.
* Witness: `joint_wideband_mrc_model_witness`.

## Formalization Notes
* `MRC_arxiv.tex:278-281` (Eq. (26)): prints $e^{-j 2\pi f (\tau_m - \tau_{m'})}$ inside the
  $m' \neq m$ sum; since $\beta_n$ carries no $\tau_{m'}$ dependence, the exact phase is
  $e^{-j 2\pi f \tau_m}$ (`combinedChannelResponse_eq`), refuted by
  `combinedChannelResponse_delay_diff_counterexample`.
-/

public section
noncomputable section
open Complex Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real
  TauCeti.Probability
open scoped ComplexOrder ENNReal NNReal Topology
namespace Papers.arxiv_2309_02824

/-- Combined wideband MRC frequency-domain channel response `∑ n, β_n * H_n(f)`. -/
def combinedChannelResponse {d N M : ℕ} (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → ℝ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) : ℂ :=
  ∑ n : Fin N, mrcWeight α k A wl n * channelResponse α k τ A wl f n

/-- Definitional expansion of `combinedChannelResponse`. -/
theorem combinedChannelResponse_def {d N M : ℕ} (α : Fin M → ℂ)
    (k : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin M → ℝ)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) :
    combinedChannelResponse α k τ A wl f =
      ∑ n : Fin N, mrcWeight α k A wl n * channelResponse α k τ A wl f n := (rfl)

/-- Component decomposition of the combined wideband MRC channel response for `0 < N`. -/
theorem combinedChannelResponse_eq {d N M : ℕ} (hN : 0 < N) (α : Fin M → ℂ)
    (k : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin M → ℝ)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) :
    combinedChannelResponse α k τ A wl f =
      ∑ m : Fin M, ((‖α m‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * f * τ m : ℂ)) +
        ∑ m : Fin M, α m * Complex.exp (-Complex.I * (2 * Real.pi * f * τ m : ℂ)) *
          ∑ m' ∈ Finset.univ.erase m, star (α m') * componentArrayFactor A wl (k m') (k m) := by
  have hsum : combinedChannelResponse α k τ A wl f = ∑ m : Fin M, α m *
      Complex.exp (-Complex.I * (2 * Real.pi * f * τ m : ℂ)) *
        arrayFactor (mrcWeight α k A wl) A wl (k m) := by
    rw [combinedChannelResponse_def]; simp_rw [channelResponse_def, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [arrayFactor_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mrcArrayFactor_dir_eq hN, mul_add, mul_right_comm _ _ (star _), Complex.star_def,
    Complex.mul_conj']; push_cast; ring

/-- Counterexample showing `combinedChannelResponse` differs from the literal delay-difference
formula placing `exp (-j 2π f (τ m - τ m'))` inside the `m' ≠ m` sum (`N = 2`, `M = 2`). -/
theorem combinedChannelResponse_delay_diff_counterexample :
    let α : Fin 2 → ℂ := ![1, 1]
    let k : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
    let τ : Fin 2 → ℝ := ![0, 1 / 4]
    let A : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, 0]
    let literalDelayDiffExpr : ℂ :=
      (∑ m : Fin 2, ((‖α m‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * 1 * τ m : ℂ))) +
        ∑ m : Fin 2, α m * ∑ m' ∈ Finset.univ.erase m,
          Complex.exp (-Complex.I * (2 * Real.pi * 1 * (τ m - τ m') : ℂ)) *
            star (α m') * componentArrayFactor A 1 (k m') (k m)
    combinedChannelResponse α k τ A 1 1 = 2 - 2 * Complex.I ∧
      literalDelayDiffExpr = 1 - Complex.I ∧
      combinedChannelResponse α k τ A 1 1 ≠ literalDelayDiffExpr := by
  intro α k τ A literalDelayDiffExpr
  have hcaf (m' m : Fin 2) : componentArrayFactor A 1 (k m') (k m) = 1 := by
    rw [componentArrayFactor_def, Fin.sum_univ_two]; simp [antennaPhase_def, A]; norm_num
  have hq : Complex.exp (Complex.I * (2 * Real.pi * (4 : ℂ)⁻¹)) = Complex.I := by
    rw [show Complex.I * (2 * Real.pi * (4 : ℂ)⁻¹) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
  have he : Finset.univ.erase (0 : Fin 2) = {1} ∧ Finset.univ.erase (1 : Fin 2) = {0} := by
    decide
  have hcomb : combinedChannelResponse α k τ A 1 1 = 2 - 2 * Complex.I := by
    rw [combinedChannelResponse_eq (by norm_num), Fin.sum_univ_two, Fin.sum_univ_two]
    simp [α, τ, hcaf, Complex.exp_neg, hq, he.1, he.2]; ring
  have hlit : literalDelayDiffExpr = 1 - Complex.I := by
    dsimp [literalDelayDiffExpr]; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [α, τ, hcaf, Complex.exp_neg, hq, he.1, he.2]; ring
  exact ⟨hcomb, hlit, by rw [hcomb, hlit]; norm_num [Complex.ext_iff]⟩

/-- Removing multipath component `m'` from the per-antenna channel response shifts the combined
MRC channel response by `α m' * exp (-j 2π f τ m') * F(k m')`. -/
theorem blockedCombinedChannelResponse_eq {d N M : ℕ} (α : Fin M → ℂ)
    (k : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin M → ℝ)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) (m' : Fin M) :
    (∑ n : Fin N, mrcWeight α k A wl n *
        (channelResponse α k τ A wl f n -
          α m' * Complex.exp (Complex.I * (antennaPhase A n wl (k m') : ℂ)) *
            Complex.exp (-Complex.I * (2 * Real.pi * f * τ m' : ℂ)))) =
      combinedChannelResponse α k τ A wl f -
        α m' * Complex.exp (-Complex.I * (2 * Real.pi * f * τ m' : ℂ)) *
          arrayFactor (mrcWeight α k A wl) A wl (k m') := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← combinedChannelResponse_def]
  congr 1; rw [arrayFactor_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma norm_exp_neg_I_ofReal (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show (-Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private lemma measurable_exp_phase {d N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin d))
    (n : Fin N) (wl : ℝ) (c : ℂ) : Measurable fun r : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (c * (antennaPhase A n wl r : ℂ)) := by simp_rw [antennaPhase_def]; fun_prop
private lemma memLp_alpha {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : HasLaw f stdComplexGaussianMeasure P) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp f p P :=
  hf.memLp (memLp_stdComplexGaussianMeasure p hp)
private lemma integral_norm_sq_alpha {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : HasLaw f stdComplexGaussianMeasure P) : ∫ ω, ‖f ω‖ ^ 2 ∂P = 1 :=
  (hf.integral_comp (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable).trans
    integral_norm_sq_stdComplexGaussianMeasure
private lemma integral_norm_sq_sum_of_ortho {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (hortho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, f i ω * star (f j ω) ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, f i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖f i ω‖ ^ 2 ∂P := by
  have hint (i) (hi : i ∈ s) (j) (hj : j ∈ s) : Integrable (fun ω ↦ f i ω * star (f j ω)) P :=
    (hf i hi).integrable_mul (hf j hj).star
  have ho (g : Ω → ℝ) : ((∫ ω, g ω ∂P : ℝ) : ℂ) = ∫ ω, (g ω : ℂ) ∂P := integral_ofReal.symm
  apply Complex.ofReal_injective; rw [ho]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hint i hi j hj,
    Finset.sum_congr rfl fun i hi ↦ (integral_finsetSum s fun j hj ↦ hint i hi j hj).trans <|
      Finset.sum_eq_single i (fun j hj hne ↦ hortho i hi j hj hne.symm) fun h ↦ absurd hi h]
  simp_rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [ho]
private lemma integral_exp_mul_conj_exp {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : Fin M → Ω → ℝ}
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    {m₁ m₂ : Fin M} (hEq : m₁ ≠ m₂) : ∫ ω, Complex.exp (-Complex.I * (θ m₁ ω : ℂ)) *
      star (Complex.exp (-Complex.I * (θ m₂ ω : ℂ))) ∂P = 0 := by
  let e₁ : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ))
  let e₂ : ℝ → ℂ := fun t ↦ star (Complex.exp (-Complex.I * (t : ℂ)))
  have hu : ∫ t, e₁ t ∂uniformMeasure 0 (2 * Real.pi) = 0 := by
    have hcf := charFun_uniformMeasure (a := 0) (b := 2 * Real.pi) (t := -1)
      (by positivity) (by norm_num)
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) = -(2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one] at hcf
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self,
      zero_div] at hcf
    rw [← hcf, charFun_apply_real]; congr 1; ext t; simp only [e₁]; congr 1; push_cast; ring
  have hm₁ : Measurable e₁ := by { fun_prop }; have hm₂ : Measurable e₂ := by fun_prop
  change ∫ ω, (e₁ ∘ θ m₁) ω * (e₂ ∘ θ m₂) ω ∂P = 0
  rw [((hθ_ind.indepFun hEq).comp hm₁ hm₂).integral_fun_mul_eq_mul_integral (hm₁.comp_aemeasurable
      (hθ m₁).aemeasurable).aestronglyMeasurable (hm₂.comp_aemeasurable
      (hθ m₂).aemeasurable).aestronglyMeasurable, (hθ m₁).integral_comp hm₁.aestronglyMeasurable,
    hu, zero_mul]
private lemma indepFun_alpha_sidelobe {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (m : Fin M) {α : Fin M → Ω → ℂ} {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hα : ∀ j, HasLaw (α j) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ j, AEMeasurable (k j) P) (hαk : IndepFun (fun ω j ↦ α j ω) (fun ω j ↦ k j ω) P) :
    IndepFun (α m) (fun ω ↦ sidelobeInterference (fun j ↦ α j ω) (fun j ↦ k j ω) A wl m) P := by
  let s := Finset.univ.erase m; let Y : Ω → (s → ℂ) := fun ω j ↦ α j.1 ω
  let Z : Ω → (Fin M → EuclideanSpace ℝ (Fin d)) := fun ω j ↦ k j ω
  have hX := (hα m).aemeasurable; have hZ : AEMeasurable Z P := aemeasurable_pi_iff.mpr hk
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ (hα j.1).aemeasurable
  have hXY : IndepFun (α m) Y P := by
    simpa only [Function.comp_def, id_eq] using (hα_ind.indepFun_finset₀ {m} s
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase m _)) fun j ↦
      (hα j).aemeasurable).comp (measurable_pi_apply (⟨m, by simp⟩ : ({m} : Finset _)))
      measurable_id
  have hXYZ := hαk.comp ((measurable_pi_apply m).prodMk
    (measurable_pi_iff.mpr fun j : s ↦ measurable_pi_apply j.1)) measurable_id
  have h_assoc : Measure.map (fun ω ↦ (α m ω, (Y ω, Z ω))) P = (Measure.map (α m) P).prod
      (Measure.map (fun ω ↦ (Y ω, Z ω)) P) :=
    ((AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
      ((hX.prodMk hY).prodMk hZ)).symm).trans <| by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY) hZ).mp hXYZ,
      (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY, (measurePreserving_prodAssoc
        (Measure.map (α m) P) (Measure.map Y P) (Measure.map Z P)).map_eq,
      (indepFun_iff_map_prod_eq_prod_map_map hY hZ).mp (hXYZ.comp measurable_snd measurable_id)]
  refine (((indepFun_iff_map_prod_eq_prod_map_map hX (hY.prodMk hZ)).mpr h_assoc).comp
    measurable_id (by simp_rw [componentArrayFactor_def, antennaPhase_def]; fun_prop :
      Measurable fun p : (s → ℂ) × (Fin M → EuclideanSpace ℝ (Fin d)) ↦
        ∑ m' : s, star (p.1 m') * componentArrayFactor A wl (p.2 m'.1) (p.2 m))).congr
    (ae_of_all P fun _ ↦ rfl) (ae_of_all P fun ω ↦ by
      dsimp only [Function.comp_def, Y, Z]; rw [sidelobeInterference_def]
      exact Finset.sum_coe_sort s fun m' ↦
        star (α m' ω) * componentArrayFactor A wl (k m' ω) (k m ω))

/-- Expected wideband channel power gain split into self-path fourth moments and cross-path
amplitude-weighted sidelobe interference terms. -/
theorem integral_norm_sq_combinedChannelResponse_eq_split {d N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    {α : Fin M → Ω → ℂ} {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    {θ : Fin M → Ω → ℝ} (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f : ℝ} (hf : f ≠ 0)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, AEMeasurable (k m) P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    ∫ ω, ‖combinedChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
        (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f‖ ^ 2 ∂P =
      (∑ m : Fin M, ∫ ω, ‖α m ω‖ ^ 4 ∂P) +
        ∑ m : Fin M, ∫ ω, ‖α m ω‖ ^ 2 *
          ‖∑ m' ∈ Finset.univ.erase m, star (α m' ω) *
            componentArrayFactor A wl (k m' ω) (k m ω)‖ ^ 2 ∂P := by
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
    one_mul]⟩
  let X (m : Fin M) (ω : Ω) := sidelobeInterference (fun j ↦ α j ω) (fun j ↦ k j ω) A wl m
  let u (m : Fin M) (ω : Ω) := ((‖α m ω‖ ^ 2 : ℝ) : ℂ)
  let v (m : Fin M) (ω : Ω) := α m ω * X m ω; let c (m : Fin M) (ω : Ω) := u m ω + v m ω
  let φ (m : Fin M) (ω : Ω) := Complex.exp (-Complex.I * (θ m ω : ℂ))
  have h4 (m) := memLp_alpha (hα m) 4 (by simp)
  have hu2 (m) : MemLp (u m) 2 P := (show u m = fun ω ↦ α m ω * star (α m ω) from funext fun ω
    ↦ by simp only [u, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]) ▸
    (h4 m).fun_mul (h4 m).star
  have hv2 (m) : MemLp (v m) 2 P :=
    (h4 m).fun_mul (memLp_sidelobeInterference hN A wl m hα hk 4 (by simp))
  have hc_mem (m) : MemLp (c m) 2 P := (hu2 m).add (hv2 m)
  have hφ_meas (m) : AEStronglyMeasurable (φ m) P :=
    ((by fun_prop : Measurable fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ))).comp_aemeasurable
      (hθ m).aemeasurable).aestronglyMeasurable
  have hH_eq (ω) : combinedChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
      (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f = ∑ m : Fin M, c m ω * φ m ω := by
    rw [combinedChannelResponse_eq hN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp only [c, u, v, φ, X, sidelobeInterference_def, show (2 : ℂ) * Real.pi * f *
        ((θ m ω / (2 * Real.pi * f) : ℝ) : ℂ) = θ m ω by
        push_cast; field_simp [Real.pi_ne_zero, hf]]; ring
  simp_rw [hH_eq]; rw [integral_norm_sq_sum_of_ortho Finset.univ (fun m ω ↦ c m ω * φ m ω)
    (fun m _ ↦ (hc_mem m).mono ((hc_mem m).aestronglyMeasurable.mul (hφ_meas m))
      (ae_of_all P fun ω ↦ by dsimp only [φ]; rw [norm_mul, norm_exp_neg_I_ofReal, mul_one]))
      fun m₁ _ m₂ _ hne ↦ by
        have hs (m) : Measurable fun p : (Fin M → ℂ) × (Fin M → EuclideanSpace ℝ (Fin d)) ↦
            ((‖p.1 m‖ ^ 2 : ℝ) : ℂ) + p.1 m * sidelobeInterference p.1 p.2 A wl m := by
          simp_rw [sidelobeInterference_def, componentArrayFactor_def, antennaPhase_def]; fun_prop
        have hind : IndepFun (fun ω ↦ c m₁ ω * star (c m₂ ω))
            (fun ω ↦ φ m₁ ω * star (φ m₂ ω)) P :=
          hαkθ.comp ((hs m₁).mul (continuous_star.measurable.comp (hs m₂)))
            (by fun_prop : Measurable fun q : Fin M → ℝ ↦
              Complex.exp (-Complex.I * (q m₁ : ℂ)) *
                star (Complex.exp (-Complex.I * (q m₂ : ℂ))))
        rw [show (fun ω ↦ (c m₁ ω * φ m₁ ω) * star (c m₂ ω * φ m₂ ω)) = fun ω ↦ (c m₁ ω *
            star (c m₂ ω)) * (φ m₁ ω * star (φ m₂ ω)) from funext fun ω ↦ by
              simp only [star_mul]; ring, hind.integral_fun_mul_eq_mul_integral ((hc_mem
            m₁).integrable_mul (hc_mem m₂).star).aestronglyMeasurable ((hφ_meas m₁).mul
            (hφ_meas m₂).star), integral_exp_mul_conj_exp hθ hθ_ind hne, mul_zero],
    Finset.sum_congr rfl (g := fun m ↦ ∫ ω, ‖c m ω‖ ^ 2 ∂P) fun m _ ↦ integral_congr_ae
      (ae_of_all P fun ω ↦ by dsimp only [φ]; rw [norm_mul, norm_exp_neg_I_ofReal, mul_one]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmul0 : ∫ ω, u m ω * star (v m ω) ∂P = 0 := by
    have hind : IndepFun (fun ω ↦ ((‖α m ω‖ ^ 2 : ℝ) : ℂ) * star (α m ω)) (fun ω ↦ star (X m ω))
        P := (indepFun_alpha_sidelobe A wl m hα hα_ind hk hαk).comp
      (by fun_prop : Measurable fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) * star z)
      continuous_star.measurable
    rw [show (fun ω ↦ u m ω * star (v m ω)) = fun ω ↦ (((‖α m ω‖ ^ 2 : ℝ) : ℂ) * star (α m ω)) *
        star (X m ω) from funext fun ω ↦ by simp only [u, v, star_mul]; ring,
      hind.integral_fun_mul_eq_mul_integral ((hu2 m).integrable_mul (memLp_alpha (hα m) 2
        (by simp)).star).aestronglyMeasurable (memLp_sidelobeInterference hN A wl m hα hk 2
        (by simp)).star.aestronglyMeasurable, show ∫ ω, star (X m ω) ∂P = 0 from
        (integral_conj (f := X m) (μ := P)).trans <| by
        rw [integral_sidelobeInterference_eq_zero hN A wl m hα hk hαk, map_zero], mul_zero]
  rw [show ∫ ω, ‖c m ω‖ ^ 2 ∂P = ∫ ω, ‖u m ω‖ ^ 2 ∂P + ∫ ω, ‖v m ω‖ ^ 2 ∂P by
    simpa [c, Fin.sum_univ_two] using integral_norm_sq_sum_of_ortho Finset.univ ![u m, v m]
      (fun i _ ↦ by fin_cases i <;> [exact hu2 m; exact hv2 m])
      (fun i _ j _ hij ↦ by fin_cases i <;> fin_cases j <;> first | contradiction | exact hmul0 |
        simpa [mul_comm, ← integral_conj] using congrArg star hmul0)]
  refine congrArg₂ (· + ·) (integral_congr_ae <| ae_of_all P fun ω ↦ by simp [u]; ring)
    (integral_congr_ae <| ae_of_all P fun ω ↦ by simp [v, X, sidelobeInterference_def, mul_pow])

/-- Closed-form expected wideband MRC channel power gain `M * (2 + (M - 1) * arrayParamSq)`. -/
theorem integral_norm_sq_combinedChannelResponse_eq {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) (hM : 1 ≤ M)
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))} {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} {θ : Fin M → Ω → ℝ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f : ℝ} (hf : f ≠ 0)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    ∫ ω, ‖combinedChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
        (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f‖ ^ 2 ∂P =
      (M : ℝ) * (2 + ((M : ℝ) - 1) * arrayParamSq A wl μ_k) := by
  have hkm (j) := (hk j).aemeasurable
  rw [integral_norm_sq_combinedChannelResponse_eq_split hN A wl hf hα hα_ind hkm hθ hθ_ind
    hαk hαkθ]
  have h1 (m : Fin M) : ∫ ω, ‖α m ω‖ ^ 4 ∂P = 2 := ((hα m).integral_comp
    (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 4).aestronglyMeasurable).trans
    integral_norm_pow_four_stdComplexGaussianMeasure
  have h2 (m : Fin M) : ∫ ω, ‖α m ω‖ ^ 2 * ‖∑ m' ∈ Finset.univ.erase m, star (α m' ω) *
      componentArrayFactor A wl (k m' ω) (k m ω)‖ ^ 2 ∂P =
      ((M : ℝ) - 1) * arrayParamSq A wl μ_k := by
    have hind : IndepFun (fun ω ↦ ‖α m ω‖ ^ 2) (fun ω ↦ ‖sidelobeInterference (fun j ↦ α j ω)
        (fun j ↦ k j ω) A wl m‖ ^ 2) P := (indepFun_alpha_sidelobe A wl m hα hα_ind hkm
      hαk).comp (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)
    simp_rw [← sidelobeInterference_def]; rw [hind.integral_fun_mul_eq_mul_integral
      ((hα m).aemeasurable.norm.pow_const 2).aestronglyMeasurable ((memLp_sidelobeInterference
        hN A wl m hα hkm 2 (by simp)).aestronglyMeasurable.norm.pow 2),
      integral_norm_sq_alpha (hα m), one_mul,
      integral_norm_sq_sidelobeInterference_eq hN hM A wl m hα hα_ind hk hk_ind hαk]
  simp_rw [h1, h2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Combined additive antenna noise `∑ n, β_n * w_n` under beamforming weights `β`. -/
def combinedNoise {N : ℕ} {Ω : Type*} (β : Fin N → ℂ) (w : Fin N → Ω → ℂ) (ω : Ω) : ℂ :=
  ∑ n : Fin N, β n * w n ω

/-- Definitional expansion of `combinedNoise`. -/
theorem combinedNoise_def {N : ℕ} {Ω : Type*} (β : Fin N → ℂ) (w : Fin N → Ω → ℂ) (ω : Ω) :
    combinedNoise β w ω = ∑ n : Fin N, β n * w n ω := (rfl)

/-- Conditional combined noise variance `σ₀^2 * ∑ n, ‖β n‖^2` given beamforming weights `β`. -/
def mrcNoiseVariance {N : ℕ} (β : Fin N → ℂ) (σ₀ : ℝ) : ℝ := σ₀ ^ 2 * ∑ n : Fin N, ‖β n‖ ^ 2

/-- Definitional expansion of `mrcNoiseVariance`. -/
theorem mrcNoiseVariance_def {N : ℕ} (β : Fin N → ℂ) (σ₀ : ℝ) :
    mrcNoiseVariance β σ₀ = σ₀ ^ 2 * ∑ n : Fin N, ‖β n‖ ^ 2 := (rfl)

private lemma memLp_id_complexScalarRayleighLaw (v : ℝ) :
    MemLp (id : ℂ → ℂ) 2 (complexScalarRayleighLaw v) := by
  rw [complexScalarRayleighLaw_def, memLp_map_measure_iff aestronglyMeasurable_id
    (by fun_prop : Measurable fun w : Fin 1 → ℂ ↦ w 0).aemeasurable]
  exact memLp_apply_properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((v : ℂ) • 1) 0 2 (by simp)
private lemma integral_id_complexScalarRayleighLaw (v : ℝ) :
    ∫ z : ℂ, z ∂(complexScalarRayleighLaw v) = 0 := by
  rw [complexScalarRayleighLaw_def,
    integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable (by fun_prop)]
  simpa [integral_id_properComplexGaussianMeasure] using (ContinuousLinearMap.proj (R := ℝ)
    (0 : Fin 1) : (Fin 1 → ℂ) →L[ℝ] ℂ).integral_comp_comm (IsGaussian.integrable_id (μ :=
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((v : ℂ) • 1)))
private lemma integral_norm_sq_complexScalarRayleighLaw {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂(complexScalarRayleighLaw v) = v := by
  rw [complexScalarRayleighLaw_def, integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
    (by fun_prop), show ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (v : ℂ)) by ext i j; fin_cases i; fin_cases j; simp]
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (Matrix.PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.mpr hv) 0

/-- Expected squared modulus of the combined antenna noise under independent proper complex
Gaussian noise `w n ~ CN(0, σ₀^2)` equals `mrcNoiseVariance β σ₀`. -/
theorem integral_norm_sq_combinedNoise_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : Fin N → ℂ) (σ₀ : ℝ) {w : Fin N → Ω → ℂ} (hind : iIndepFun w P)
    (hlaw : ∀ n : Fin N, HasLaw (w n) (complexScalarRayleighLaw (σ₀ ^ 2)) P) :
    ∫ ω, ‖combinedNoise β w ω‖ ^ 2 ∂P = mrcNoiseVariance β σ₀ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [combinedNoise_def, mrcNoiseVariance_def]
  let _ := (hlaw ⟨0, hN⟩).isProbabilityMeasure
  have hmem2 (n) : MemLp (w n) 2 P := (hlaw n).memLp (memLp_id_complexScalarRayleighLaw (σ₀ ^ 2))
  simp_rw [combinedNoise_def]; rw [integral_norm_sq_sum_of_ortho Finset.univ
      (fun n ω ↦ β n * w n ω) (fun n _ ↦ (hmem2 n).const_mul (β n)) fun n _ m _ hnm ↦ by
    change ∫ ω, ((fun z ↦ β n * z) ∘ w n) ω * ((fun z ↦ star (β m * z)) ∘ w m) ω ∂P = 0
    rw [((hind.indepFun hnm).comp (by fun_prop : Measurable fun z : ℂ ↦ β n * z)
        (by fun_prop : Measurable fun z : ℂ ↦ star (β m * z))).integral_fun_mul_eq_mul_integral
        ((hmem2 n).const_mul (β n)).aestronglyMeasurable
        ((hmem2 m).const_mul (β m)).star.aestronglyMeasurable, Function.comp_def,
      integral_const_mul, (hlaw n).integral_eq.trans (integral_id_complexScalarRayleighLaw _),
      mul_zero, zero_mul], mrcNoiseVariance_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsq : ∫ ω, ‖w n ω‖ ^ 2 ∂P = σ₀ ^ 2 := ((hlaw n).integral_comp (continuous_norm.pow
    2).aestronglyMeasurable).trans (integral_norm_sq_complexScalarRayleighLaw (sq_nonneg σ₀))
  simp_rw [norm_mul, mul_pow, integral_const_mul, hsq]; ring

private lemma memLp_mrcWeight_term {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (n : Fin N)
    {α : Fin M → Ω → ℂ} {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hk : ∀ m, AEMeasurable (k m) P)
    (m : Fin M) : MemLp (fun ω ↦ star (α m ω) *
      Complex.exp (-Complex.I * (antennaPhase A n wl (k m ω) : ℂ))) 2 P :=
  (memLp_alpha (hα m) 2 (by simp)).mono ((continuous_star.measurable.comp_aemeasurable
    (hα m).aemeasurable).mul ((measurable_exp_phase A n wl (-Complex.I)).comp_aemeasurable
    (hk m))).aestronglyMeasurable
    (ae_of_all P fun _ ↦ by rw [norm_mul, norm_star, norm_exp_neg_I_ofReal, mul_one])

/-- Second moment of each wideband MRC beamforming weight `E[‖β_n‖^2] = M / N^2`. -/
theorem integral_norm_sq_mrcWeight {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Fin M → Ω → ℂ} {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (n : Fin N)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, AEMeasurable (k m) P) (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P) :
    ∫ ω, ‖mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A wl n‖ ^ 2 ∂P = (M : ℝ) / (N : ℝ) ^ 2 := by
  let e (m : Fin M) (ω : Ω) := Complex.exp (-Complex.I * (antennaPhase A n wl (k m ω) : ℂ))
  let T (m : Fin M) (ω : Ω) := star (α m ω) * e m ω
  simp_rw [show ∀ ω, ‖mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A wl n‖ ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ‖∑ m : Fin M, T m ω‖ ^ 2 from fun ω ↦ by
    rw [mrcWeight_eq_sum, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow],
    integral_const_mul, integral_norm_sq_sum_of_ortho Finset.univ T
      (fun m _ ↦ memLp_mrcWeight_term A wl n hα hk m) fun m₁ _ m₂ _ hne ↦ by
    have he_m (m) := ((measurable_exp_phase A n wl (-Complex.I)).comp_aemeasurable
      (hk m)).aestronglyMeasurable; have ha2 (m) := memLp_alpha (hα m) 2 (by simp)
    have hind_ak : IndepFun (fun ω ↦ star (α m₁ ω) * α m₂ ω)
        (fun ω ↦ e m₁ ω * star (e m₂ ω)) P :=
      hαk.comp (by fun_prop : Measurable fun f : Fin M → ℂ ↦ star (f m₁) * f m₂)
        (((measurable_exp_phase A n wl (-Complex.I)).comp (measurable_pi_apply m₁)).mul
          (continuous_star.measurable.comp ((measurable_exp_phase A n wl (-Complex.I)).comp
            (measurable_pi_apply m₂))))
    have hind12 : IndepFun (fun ω ↦ star (α m₁ ω)) (α m₂) P :=
      (hα_ind.indepFun hne).comp continuous_star.measurable measurable_id
    rw [show (fun ω ↦ T m₁ ω * star (T m₂ ω)) = fun ω ↦ (star (α m₁ ω) * α m₂ ω) * (e m₁ ω *
        star (e m₂ ω)) from funext fun ω ↦ by simp only [T, star_mul, star_star]; ring,
      hind_ak.integral_fun_mul_eq_mul_integral ((ha2 m₁).star.integrable_mul
        (ha2 m₂)).aestronglyMeasurable ((he_m m₁).mul (he_m m₂).star),
      hind12.integral_fun_mul_eq_mul_integral (ha2 m₁).star.aestronglyMeasurable
        (hα m₂).aemeasurable.aestronglyMeasurable, (hα m₂).integral_eq,
      integral_id_stdComplexGaussianMeasure, mul_zero, zero_mul]]
  simp_rw [T, e, norm_mul, norm_star, norm_exp_neg_I_ofReal, mul_one,
    fun m ↦ integral_norm_sq_alpha (hα m), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Expected combined noise variance under wideband MRC beamforming: `M / N * σ₀^2`. -/
theorem integral_mrcNoiseVariance {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hN : 0 < N) {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} (A : Fin N → EuclideanSpace ℝ (Fin d))
    (wl σ₀ : ℝ) (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, AEMeasurable (k m) P) (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P) :
    ∫ ω, mrcNoiseVariance (mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A wl) σ₀ ∂P =
      (M : ℝ) / (N : ℝ) * σ₀ ^ 2 := by
  have hint (n : Fin N) : Integrable (fun ω ↦
      ‖mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A wl n‖ ^ 2) P := by
    simp_rw [mrcWeight_eq_sum]
    exact ((memLp_finsetSum Finset.univ fun m _ ↦
      memLp_mrcWeight_term A wl n hα hk m).const_mul ((N : ℂ)⁻¹)).integrable_norm_pow (by simp)
  simp_rw [mrcNoiseVariance_def]; rw [integral_const_mul, integral_finsetSum Finset.univ
    fun n _ ↦ hint n, Finset.sum_congr rfl fun n _ ↦ integral_norm_sq_mrcWeight A wl n hα hα_ind
      hk hαk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Wideband MRC average-signal-to-average-noise ratio `N * (2 + (M - 1) * q) / σ₀^2`. -/
def mrcASANR (N M : ℕ) (σ₀ q : ℝ) : ℝ := (N : ℝ) * (2 + ((M : ℝ) - 1) * q) / σ₀ ^ 2

/-- Definitional expansion of `mrcASANR`. -/
theorem mrcASANR_def (N M : ℕ) (σ₀ q : ℝ) :
    mrcASANR N M σ₀ q = (N : ℝ) * (2 + ((M : ℝ) - 1) * q) / σ₀ ^ 2 := (rfl)

/-- Ratio of expected wideband channel power gain to expected noise variance equals
`mrcASANR N M σ₀ (arrayParamSq A wl μ_k)`. -/
theorem mrcASANR_eq_ratio {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) (hM : 1 ≤ M)
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))} {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} {θ : Fin M → Ω → ℝ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f σ₀ : ℝ} (hf : f ≠ 0) (hσ : 0 < σ₀)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    (∫ ω, ‖combinedChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
        (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f‖ ^ 2 ∂P) /
      (∫ ω, mrcNoiseVariance (mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A wl) σ₀ ∂P) =
      mrcASANR N M σ₀ (arrayParamSq A wl μ_k) := by
  rw [integral_norm_sq_combinedChannelResponse_eq hN hM A wl hf hα hα_ind hk hk_ind hθ hθ_ind
      hαk hαkθ, integral_mrcNoiseVariance hN A wl σ₀ hα hα_ind (fun m ↦ (hk m).aemeasurable) hαk,
    mrcASANR_def]
  field_simp [Nat.cast_ne_zero.mpr hN.ne', Nat.cast_ne_zero.mpr (by omega : M ≠ 0), hσ.ne']

/-- Single-path instantaneous SNR (`M = 1`, `0 < N`, `0 < σ₀`): equals `N * ‖α₀‖^2 / σ₀^2`
for `α₀ ≠ 0` and a.s., with expectation `N / σ₀^2 = mrcASANR N 1 σ₀ q / 2`. -/
theorem mrc_instantaneous_snr_one_path {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hN : 0 < N) {α₀ : Ω → ℂ} (k : Fin 1 → Ω → EuclideanSpace ℝ (Fin d))
    (τ : Fin 1 → Ω → ℝ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f σ₀ q : ℝ)
    (hσ : 0 < σ₀) (hα₀ : HasLaw α₀ stdComplexGaussianMeasure P) :
    (∀ ω, α₀ ω ≠ 0 →
      ‖combinedChannelResponse (fun _ ↦ α₀ ω) (fun m ↦ k m ω) (fun m ↦ τ m ω) A wl f‖ ^ 2 /
          mrcNoiseVariance (mrcWeight (fun _ ↦ α₀ ω) (fun m ↦ k m ω) A wl) σ₀ =
        (N : ℝ) * ‖α₀ ω‖ ^ 2 / σ₀ ^ 2) ∧
    (∀ᵐ ω ∂P,
      ‖combinedChannelResponse (fun _ ↦ α₀ ω) (fun m ↦ k m ω) (fun m ↦ τ m ω) A wl f‖ ^ 2 /
          mrcNoiseVariance (mrcWeight (fun _ ↦ α₀ ω) (fun m ↦ k m ω) A wl) σ₀ =
        (N : ℝ) * ‖α₀ ω‖ ^ 2 / σ₀ ^ 2) ∧
    (∫ ω, ‖combinedChannelResponse (fun _ ↦ α₀ ω) (fun m ↦ k m ω) (fun m ↦ τ m ω) A wl f‖ ^ 2 /
        mrcNoiseVariance (mrcWeight (fun _ ↦ α₀ ω) (fun m ↦ k m ω) A wl) σ₀ ∂P =
      (N : ℝ) / σ₀ ^ 2) ∧
    (N : ℝ) / σ₀ ^ 2 = mrcASANR N 1 σ₀ q / 2 ∧ mrcASANR N 1 σ₀ q = 2 * (N : ℝ) / σ₀ ^ 2 := by
  let _ := hα₀.isProbabilityMeasure
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; have hσ0 : σ₀ ≠ 0 := hσ.ne'
  have hsnr (ω) : ‖combinedChannelResponse (fun _ ↦ α₀ ω) (fun m ↦ k m ω) (fun m ↦ τ m ω) A wl
      f‖ ^ 2 / mrcNoiseVariance (mrcWeight (fun _ ↦ α₀ ω) (fun m ↦ k m ω) A wl) σ₀ =
      (N : ℝ) * ‖α₀ ω‖ ^ 2 / σ₀ ^ 2 := by
    have hH : ‖combinedChannelResponse (fun _ ↦ α₀ ω) (fun m ↦ k m ω) (fun m ↦ τ m ω) A wl
        f‖ ^ 2 = ‖α₀ ω‖ ^ 4 := by
      rw [combinedChannelResponse_eq hN, Fin.sum_univ_one, Fin.sum_univ_one,
        show Finset.univ.erase (0 : Fin 1) = ∅ from rfl, Finset.sum_empty, mul_zero, add_zero,
        norm_mul, norm_real, Real.norm_of_nonneg (sq_nonneg _), show (2 : ℂ) * Real.pi * f *
          τ 0 ω = ((2 * Real.pi * f * τ 0 ω : ℝ) : ℂ) by push_cast; rfl,
        norm_exp_neg_I_ofReal, mul_one]; ring
    have hW : mrcNoiseVariance (mrcWeight (fun _ ↦ α₀ ω) (fun m ↦ k m ω) A wl) σ₀ =
        σ₀ ^ 2 * ‖α₀ ω‖ ^ 2 / N := by
      rw [mrcNoiseVariance_def]; simp_rw [show ∀ n : Fin N, ‖mrcWeight (fun _ ↦ α₀ ω)
          (fun m ↦ k m ω) A wl n‖ ^ 2 = (N : ℝ)⁻¹ ^ 2 * ‖α₀ ω‖ ^ 2 from fun n ↦ by
        rw [mrcWeight_eq_sum, Fin.sum_univ_one, norm_mul, norm_mul, norm_inv,
          Complex.norm_natCast, norm_star, norm_exp_neg_I_ofReal, mul_one, mul_pow],
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
    rw [hH, hW]; by_cases h0 : α₀ ω = 0 <;> [simp [h0]; field_simp [norm_ne_zero_iff.mpr h0]]
  have hae : ∀ᵐ ω ∂P, α₀ ω ≠ 0 := by
    have hlaw1 : HasLaw α₀ (complexScalarRayleighLaw 1) P := by rwa [complexScalarRayleighLaw_one]
    filter_upwards [((hasLaw_norm_sq_of_complexScalarRayleigh hlaw1 one_pos).ae_iff
      (measurableSet_Ioi (a := (0 : ℝ))).mem).2 (by simpa using ae_pos_expMeasure 1)] with
      ω hω h0; simp [h0] at hω
  refine ⟨fun ω _ ↦ hsnr ω, hae.mono fun ω _ ↦ hsnr ω, ?_,
    by rw [mrcASANR_def]; push_cast; field_simp; ring, by rw [mrcASANR_def]; push_cast; ring⟩
  simp_rw [hsnr]; rw [integral_div, integral_const_mul, integral_norm_sq_alpha hα₀, mul_one]

/-- Ratio of approximated single-direction ASANR to wideband MRC ASANR. -/
theorem singleDirASANRApprox_div_mrcASANR_eq {N M : ℕ} (hN : 0 < N) (hM : 1 ≤ M) {σ₀ q : ℝ}
    (hσ : 0 < σ₀) (hq : 0 ≤ q) : singleDirASANRApprox N M σ₀ q / mrcASANR N M σ₀ q =
      (Real.log M + Real.eulerMascheroniConstant + ((M : ℝ) - 1) * q) /
        (2 + ((M : ℝ) - 1) * q) := by
  rw [mrcASANR_def]; exact singleDirASANRApprox_div hN hσ.ne' hq hM

/-- Joint non-vacuity witness on `(Fin 2 → ℂ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) × (Fin 2 → ℝ)`
with `N = 2`, `M = 2`, `d = 3`, `wl = 1`, `σ₀ = 1`, verifying all independence, marginal-law,
`arrayParamSq = 1 / 2 > 0`, and `mrcASANR = 5` properties simultaneously. -/
theorem joint_wideband_mrc_model_witness :
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let A : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, WithLp.toLp 2 ![Real.pi, 0, 0]]
    let μ_k : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₂
    let μ_θ : Measure ℝ := uniformMeasure 0 (2 * Real.pi)
    let Ω := (Fin 2 → ℂ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) × (Fin 2 → ℝ)
    let P : Measure Ω :=
      (Measure.pi fun _ ↦ stdComplexGaussianMeasure).prod
        ((Measure.pi fun _ ↦ μ_k).prod (Measure.pi fun _ ↦ μ_θ))
    let α : Fin 2 → Ω → ℂ := fun m ω ↦ ω.1 m
    let k : Fin 2 → Ω → EuclideanSpace ℝ (Fin 3) := fun m ω ↦ ω.2.1 m
    let θ : Fin 2 → Ω → ℝ := fun m ω ↦ ω.2.2 m
    IsProbabilityMeasure μ_k ∧ IsProbabilityMeasure μ_θ ∧ IsProbabilityMeasure P ∧
      (∀ m, HasLaw (α m) stdComplexGaussianMeasure P) ∧ iIndepFun α P ∧
      (∀ m, HasLaw (k m) μ_k P) ∧ iIndepFun k P ∧ (∀ m, HasLaw (θ m) μ_θ P) ∧ iIndepFun θ P ∧
      IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P ∧
      IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P ∧
      0 < arrayParamSq A 1 μ_k ∧ arrayParamSq A 1 μ_k = 1 / 2 ∧
      (∫ ω, ‖combinedChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
        (fun m ↦ θ m ω / (2 * Real.pi)) A 1 1‖ ^ 2 ∂P) = 5 ∧
      (∫ ω, mrcNoiseVariance (mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A 1) 1 ∂P) = 1 ∧
      mrcASANR 2 2 1 (arrayParamSq A 1 μ_k) = 5 := by
  intro e₁ e₂ A μ_k μ_θ Ω P α k θ
  obtain ⟨hμk, _, _, _, _, _, _, har, _⟩ := eq20_arrayParam_sq_counterexample; let _ := hμk
  have hμθ : IsProbabilityMeasure μ_θ := isProbabilityMeasure_uniformMeasure (by positivity)
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let π₁ := Measure.pi fun _ : Fin 2 ↦ stdComplexGaussianMeasure
  let π₂ := Measure.pi fun _ : Fin 2 ↦ μ_k; let π₃ := Measure.pi fun _ : Fin 2 ↦ μ_θ
  have hind_pi {γ : Type} [MeasurableSpace γ] {μ : Measure γ} [IsProbabilityMeasure μ]
      {g : Ω → Fin 2 → γ} (mg : MeasurePreserving g P (Measure.pi fun _ ↦ μ)) :
      (∀ m, HasLaw (fun ω ↦ g ω m) μ P) ∧ iIndepFun (fun m ω ↦ g ω m) P :=
    let hg m : HasLaw (fun ω ↦ g ω m) μ P := ((measurePreserving_eval _ m).comp mg).hasLaw
    ⟨hg, (iIndepFun_iff_map_fun_eq_pi_map fun m ↦ (hg m).aemeasurable).mpr (mg.map_eq.trans
      (congrArg (Measure.pi : (Fin 2 → Measure γ) → _) (funext fun m ↦ (hg m).map_eq.symm)))⟩
  obtain ⟨hα, hα_ind⟩ := hind_pi (g := fun ω : Ω ↦ ω.1) measurePreserving_fst
  obtain ⟨hk, hk_ind⟩ := hind_pi (g := fun ω ↦ ω.2.1)
    ((measurePreserving_fst (μ := π₂) (ν := π₃)).comp measurePreserving_snd)
  have mp3 : MeasurePreserving (fun ω : Ω ↦ ω.2.2) P π₃ :=
    (measurePreserving_snd (μ := π₂) (ν := π₃)).comp measurePreserving_snd
  obtain ⟨hθ, hθ_ind⟩ := hind_pi mp3
  have hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P :=
    indepFun_prod measurable_id measurable_fst
  have hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P := by
    change IndepFun (fun ω : Ω ↦ (ω.1, ω.2.1)) (fun ω : Ω ↦ ω.2.2) P
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    exact (measurePreserving_prodAssoc π₁ π₂ π₃).symm.map_eq.trans (congrArg₂ Measure.prod
      ((MeasurePreserving.id π₁).prod (measurePreserving_fst (μ := π₂) (ν := π₃))).map_eq.symm
      mp3.map_eq.symm)
  have hgain := integral_norm_sq_combinedChannelResponse_eq (by norm_num) (by norm_num) A 1
    (f := 1) one_ne_zero hα hα_ind hk hk_ind hθ hθ_ind hαk hαkθ
  have hnoise := integral_mrcNoiseVariance (by norm_num) A 1 1 hα hα_ind
    (fun m ↦ (hk m).aemeasurable) hαk; simp only [mul_one] at hgain hnoise
  refine ⟨hμk, hμθ, hP, hα, hα_ind, hk, hk_ind, hθ, hθ_ind, hαk, hαkθ, by linarith, har, ?_,
    ?_, ?_⟩ <;> [rw [hgain, har]; rw [hnoise]; rw [mrcASANR_def, har]] <;> norm_num
end Papers.arxiv_2309_02824
