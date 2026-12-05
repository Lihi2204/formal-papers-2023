module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Yanina Shkel, Marios
   Kountouris, "Indirect Rate Distortion Functions with $f$-Separable Distortion Criterion",
   arXiv:2305.10549 (v1), https://arxiv.org/abs/2305.10549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10549.Characterization
public import PaperLib.InformationTheory.RateDistortion.Geometry

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Closed-Form Examples and Boundary Analysis (`arXiv:2305.10549v1`, Section V)

This module formalizes Section V of Stavrou, Shkel, and Kountouris
(`arXiv:2305.10549v1`) together with explicit counterexamples for the two boundary remarks in
`README.md#formalization-notes`:

- **Example 1 & Theorem 2** (`\label{example:bms_nc}`,
  Eqs. (24)–(27)): uniform binary source `X ~ Bernoulli(1/2)` observed through a binary
  symmetric channel `BSC(β)` (`β ∈ [0, 1/2)`) under single-letter Hamming distortion and any
  continuous strictly increasing `f` on `[0, ∞)`, including the classical `f = id` special case
  of Berger (`Exercise 3.8`), the noiseless `β = 0` special case of Shkel–Verdú (`eq. (44)`),
  and the Fig. 2 distortion functions (`f(ξ) = ξ`, `ξ²`, `exp(ρ ξ)`, `(ξ - α)³`) with their
  minimum distortion thresholds `D_min`.
- **Example 2 & Theorem 3** (`\label{example:bec}`,
  Eqs. (28)–(30)): uniform binary source `X ~ Bernoulli(1/2)` observed through a binary erasure
  channel `BEC(δ)` (`δ ∈ [0, 1]`) under single-letter Hamming distortion, proved via the explicit
  optimal test channel and Karush–Kuhn–Tucker dual certificate, together with the `f = id`
  special case of Kostina–Verdú (`Eq. (76)`).
- **Boundary counterexamples**:
  1. `counterexample_def2_literal_block_error`: refutes Eq. (17) under the literal sequence-mismatch
     wording of Definition 2(2).
  2. `counterexample_cor2_boundary_s_zero`: demonstrates that at the upper boundary
     `f(D) = D_max` (`ℐ_{f, d}(D) = 0`), Corollary 2 requires `s = 0` for the symmetric marginal
     and loses uniqueness of `s ≤ 0` for degenerate marginals.
-/

public section

namespace Papers.arxiv_2305_10549

open Set Filter InformationTheory

noncomputable section

private lemma binEntropy_one_half : Real.binEntropy (1 / 2) = Real.log 2 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  dsimp only [Real.negMulLog]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h1, hlog]
  ring

/-! ### Example 1 & Theorem 2: Binary Memoryless Source over a BSC -/

/-- Single-letter binary Hamming distortion on `{0, 1}` (Eq. (24)). -/
def hammingDist2 (x y : Fin 2) : ℝ :=
  if x = y then 0 else 1

@[simp]
lemma hammingDist2_self (x : Fin 2) : hammingDist2 x x = 0 := by
  simp [hammingDist2]

@[simp]
lemma hammingDist2_zero_one : hammingDist2 0 1 = 1 := by
  simp [hammingDist2]

@[simp]
lemma hammingDist2_one_zero : hammingDist2 1 0 = 1 := by
  simp [hammingDist2]

lemma hammingDist2_nonneg (x y : Fin 2) : 0 ≤ hammingDist2 x y := by
  fin_cases x <;> fin_cases y <;> norm_num [hammingDist2]

lemma hammingDist2_le_one (x y : Fin 2) : hammingDist2 x y ≤ 1 := by
  fin_cases x <;> fin_cases y <;> norm_num [hammingDist2]

/-- Binary symmetric observation channel `BSC(β)` with crossover probability `β ∈ [0, 1]`
(Eq. (25)). -/
def bscChannel (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : DiscreteChannel (Fin 2) (Fin 2) :=
  fun x ↦
    PMF.ofFintype (fun z : Fin 2 ↦ ENNReal.ofReal (if z = x then 1 - β else β)) (by
      fin_cases x <;>
        simp [Fin.sum_univ_two, ← ENNReal.ofReal_add, hβ0, sub_nonneg.mpr hβ1])

lemma toReal_bscChannel_apply (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x z : Fin 2) :
    (bscChannel β hβ0 hβ1 x z).toReal = if z = x then 1 - β else β := by
  simp only [bscChannel, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- Joint source-observation law `p(x, z) = (1/2) p(z | x)` for `X ~ Bernoulli(1/2)` and
`Z | X ~ BSC(β)` (Example 1). -/
def bscJointPMF (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : PMF (Fin 2 × Fin 2) :=
  channelJointPMF (PMF.uniformFintype (Fin 2)) (bscChannel β hβ0 hβ1)

lemma toReal_bscJointPMF_apply (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x z : Fin 2) :
    (bscJointPMF β hβ0 hβ1 (x, z)).toReal = (1 / 2) * (if z = x then 1 - β else β) := by
  rw [bscJointPMF, channelJointPMF_apply, ENNReal.toReal_mul, toReal_bscChannel_apply]
  simp [PMF.uniformFintype_apply]

/-- The observation marginal `p(z)` of `bscJointPMF β` is uniform on `{0, 1}`. -/
theorem map_snd_bscJointPMF (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (bscJointPMF β hβ0 hβ1).map Prod.snd = PMF.uniformFintype (Fin 2) := by
  ext z
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z)).mp ?_
  rw [bscJointPMF, map_snd_channelJointPMF, toReal_channelOutputPMF_apply, Fin.sum_univ_two]
  fin_cases z <;>
    simp [PMF.uniformFintype_apply, toReal_bscChannel_apply] <;>
    ring

/-- Explicit amended single-letter distortion `\tilde{d}(z, \hat{x})` for Example 1:
`\tilde{d}(z, z) = (1 - β) f(0) + β f(1)` and `\tilde{d}(z, 1 - z) = (1 - β) f(1) + β f(0)`. -/
theorem tildeDist_bscJointPMF (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (f : ℝ → ℝ) (z y : Fin 2) :
    tildeDist (bscJointPMF β hβ0 hβ1) f hammingDist2 z y =
      if z = y then (1 - β) * f 0 + β * f 1 else (1 - β) * f 1 + β * f 0 := by
  have hm_val : ((bscJointPMF β hβ0 hβ1).map Prod.snd z).toReal = 1 / 2 := by
    rw [map_snd_bscJointPMF]
    simp [PMF.uniformFintype_apply]
  rw [tildeDist_def, indirectAmendedDist_def, Fin.sum_univ_two, hm_val,
    toReal_bscJointPMF_apply, toReal_bscJointPMF_apply, barDist_def, barDist_def]
  fin_cases z <;> fin_cases y <;> simp [hammingDist2] <;> ring

/-- **Theorem 2** (`\label{thm:closed_form_binary_hamming}`, Eq. (26) in nats): for
`X ~ Bernoulli(1/2)` observed through `BSC(β)` with `β ∈ [0, 1/2)`, single-letter Hamming
distortion, and any continuous strictly increasing `f` on `[0, ∞)`, for every `D ≥ 0` with
`f(D) ∈ [(1 - β) f(0) + β f(1), (f(0) + f(1)) / 2]`,
`ℐ_{f, d}(D) = max(0, log 2 - h_b((f(D) - a) / (b - a)))` where `a = (1 - β) f(0) + β f(1)` and
`b = (1 - β) f(1) + β f(0)`. -/
theorem thm_closed_form_binary_hamming {β : ℝ} (hβ0 : 0 ≤ β) (hβhalf : β < 1 / 2)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D)
    (hD_low : (1 - β) * f 0 + β * f 1 ≤ f D)
    (hD_high : f D ≤ (f 0 + f 1) / 2) :
    let hβ1 : β ≤ 1 := by linarith
    let a : ℝ := (1 - β) * f 0 + β * f 1
    let b : ℝ := (1 - β) * f 1 + β * f 0
    fSepIndirectRDF (bscJointPMF β hβ0 hβ1) f hammingDist2 D =
      ((max 0 (Real.log 2 - Real.binEntropy ((f D - a) / (b - a)))) : EReal) := by
  intro hβ1 a b
  have hf01 : f 0 < f 1 := hf_mono le_rfl zero_le_one zero_lt_one
  have hab : a < b := by
    have : 0 < (1 - 2 * β) * (f 1 - f 0) := mul_pos (by linarith) (sub_pos.mpr hf01)
    dsimp only [a, b]
    linarith
  have hab_mid : (a + b) / 2 = (f 0 + f 1) / 2 := by
    dsimp only [a, b]
    ring
  have hA : IidFiniteSourceAssumptions (Fin 2) (Fin 2) (Fin 2)
      (bscJointPMF β hβ0 hβ1) hammingDist2 :=
    ⟨hammingDist2_nonneg, ⟨1, hammingDist2_le_one⟩, inferInstance⟩
  obtain ⟨hc1, hc2, hc3⟩ := fSepIndirectRDF_chain hA hf_cont hf_mono hD
  have htilde_eq : tildeDist (bscJointPMF β hβ0 hβ1) f hammingDist2 =
      fun z y : Fin 2 ↦ if z = y then a else b := by
    ext z y
    exact tildeDist_bscJointPMF β hβ0 hβ1 f z y
  have hmin : minExpectedDistortion ((bscJointPMF β hβ0 hβ1).map Prod.snd)
      (tildeDist (bscJointPMF β hβ0 hβ1) f hammingDist2) ≤ f D := by
    rw [map_snd_bscJointPMF, htilde_eq]
    let Wid : DiscreteChannel (Fin 2) (Fin 2) := fun z ↦ PMF.pure z
    have hWid : expectedDistortion (PMF.uniformFintype (Fin 2)) Wid
        (fun z y : Fin 2 ↦ if z = y then a else b) = a := by
      rw [expectedDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Wid, PMF.uniformFintype_apply]
      ring
    have hWid_le : expectedDistortion (PMF.uniformFintype (Fin 2)) Wid
        (fun z y : Fin 2 ↦ if z = y then a else b) ≤ f D := by
      rw [hWid]
      exact hD_low
    exact (minExpectedDistortion_le_expectedDistortion _ Wid _).trans hWid_le
  rw [hc1, hc2, hc3, sepDirectRDF_def, opDirectRDF_eq_rateDistortion _ _ hmin,
    map_snd_bscJointPMF, htilde_eq]
  congr 1
  exact rateDistortion_fin2_uniform_symmetric_max hab hD_low (hab_mid ▸ hD_high)

/-- **Theorem 2 in bits** (`\label{thm:closed_form_binary_hamming}`, Eq. (26) verbatim):
base-2 logarithm rate-distortion function `ℐ_{f, d}(D) / log 2`. -/
theorem thm_closed_form_binary_hamming_bits {β : ℝ} (hβ0 : 0 ≤ β) (hβhalf : β < 1 / 2)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D)
    (hD_low : (1 - β) * f 0 + β * f 1 ≤ f D)
    (hD_high : f D ≤ (f 0 + f 1) / 2) :
    let hβ1 : β ≤ 1 := by linarith
    let a : ℝ := (1 - β) * f 0 + β * f 1
    let b : ℝ := (1 - β) * f 1 + β * f 0
    fSepIndirectRDFBits (bscJointPMF β hβ0 hβ1) f hammingDist2 D =
      max 0 (1 - Real.binEntropy ((f D - a) / (b - a)) / Real.log 2) := by
  intro hβ1 a b
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : IidFiniteSourceAssumptions (Fin 2) (Fin 2) (Fin 2)
      (bscJointPMF β hβ0 hβ1) hammingDist2 :=
    ⟨hammingDist2_nonneg, ⟨1, hammingDist2_le_one⟩, inferInstance⟩
  have htilde_eq : tildeDist (bscJointPMF β hβ0 hβ1) f hammingDist2 =
      fun z y : Fin 2 ↦ if z = y then a else b := by
    ext z y
    exact tildeDist_bscJointPMF β hβ0 hβ1 f z y
  have hmin : minExpectedDistortion ((bscJointPMF β hβ0 hβ1).map Prod.snd)
      (tildeDist (bscJointPMF β hβ0 hβ1) f hammingDist2) ≤ f D := by
    rw [map_snd_bscJointPMF, htilde_eq]
    let Wid : DiscreteChannel (Fin 2) (Fin 2) := fun z ↦ PMF.pure z
    have hWid : expectedDistortion (PMF.uniformFintype (Fin 2)) Wid
        (fun z y : Fin 2 ↦ if z = y then a else b) = a := by
      rw [expectedDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Wid, PMF.uniformFintype_apply]
      ring
    have hWid_le : expectedDistortion (PMF.uniformFintype (Fin 2)) Wid
        (fun z y : Fin 2 ↦ if z = y then a else b) ≤ f D := by
      rw [hWid]
      exact hD_low
    exact (minExpectedDistortion_le_expectedDistortion _ Wid _).trans hWid_le
  have hle2 : Real.binEntropy ((f D - a) / (b - a)) ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hnat := thm_closed_form_binary_hamming hβ0 hβhalf hf_cont hf_mono hD hD_low hD_high
  dsimp only at hnat
  rw [fSepIndirectRDF_eq_rateDistortion hA hf_cont hf_mono hD hmin, ← EReal.coe_sub,
    max_eq_right (EReal.coe_nonneg.mpr (sub_nonneg.mpr hle2)), EReal.coe_eq_coe_iff] at hnat
  rw [fSepIndirectRDFBits_eq hA hf_cont hf_mono hD hmin, hnat,
    max_eq_right (sub_nonneg.mpr ((div_le_one hlog2).mpr hle2)),
    sub_div, div_self hlog2.ne']

/-- **Classical separable special case of Theorem 2** (Eq. (27), Berger 1971 Exercise 3.8):
taking `f = id` gives `ℐ_d(D) = max(0, log 2 - h_b((D - β) / (1 - 2β)))` for `D ∈ [β, 1/2]`. -/
theorem thm_closed_form_binary_hamming_berger {β : ℝ} (hβ0 : 0 ≤ β) (hβhalf : β < 1 / 2)
    {D : ℝ} (hD_low : β ≤ D) (hD_high : D ≤ 1 / 2) :
    let hβ1 : β ≤ 1 := by linarith
    fSepIndirectRDF (bscJointPMF β hβ0 hβ1) id hammingDist2 D =
      ((max 0 (Real.log 2 - Real.binEntropy ((D - β) / (1 - 2 * β)))) : EReal) := by
  intro hβ1
  have hmain := thm_closed_form_binary_hamming hβ0 hβhalf continuous_id.continuousOn
    (fun _ _ _ _ hxy ↦ hxy) (hβ0.trans hD_low) (by simpa using hD_low) (by simpa using hD_high)
  dsimp only at hmain
  have harg : (id D - ((1 - β) * id (0 : ℝ) + β * id (1 : ℝ))) /
      (((1 - β) * id (1 : ℝ) + β * id (0 : ℝ)) - ((1 - β) * id (0 : ℝ) + β * id (1 : ℝ))) =
      (D - β) / (1 - 2 * β) := by
    simp only [id_eq]
    ring
  rw [harg] at hmain
  exact hmain

/-- **Noiseless direct special case of Theorem 2** (`β = 0`, Shkel–Verdú 2018 eq. (44)):
for `X ~ Bernoulli(1/2)` and noiseless observations (`β = 0`),
`ℐ_{f, d}(D) = max(0, log 2 - h_b((f(D) - f(0)) / (f(1) - f(0))))`. -/
theorem thm_closed_form_binary_hamming_noiseless
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) (hD_low : f 0 ≤ f D) (hD_high : f D ≤ (f 0 + f 1) / 2) :
    fSepIndirectRDF (bscJointPMF 0 le_rfl zero_le_one) f hammingDist2 D =
      ((max 0 (Real.log 2 - Real.binEntropy ((f D - f 0) / (f 1 - f 0)))) : EReal) := by
  have hmain := thm_closed_form_binary_hamming le_rfl (by norm_num) hf_cont hf_mono hD
    (by simpa using hD_low) hD_high
  have harg : (f D - ((1 - (0 : ℝ)) * f 0 + (0 : ℝ) * f 1)) /
      (((1 - (0 : ℝ)) * f 1 + (0 : ℝ) * f 0) - ((1 - (0 : ℝ)) * f 0 + (0 : ℝ) * f 1)) =
      (f D - f 0) / (f 1 - f 0) := by
    ring
  simpa [harg] using hmain

/-! #### Figure 2 Concrete Distortion Functions and Minimum Distortion Thresholds -/

/-- Exponential distortion generator `f_exp(ξ) = exp(ρ ξ)` (`ρ > 0`, Section V / Fig. 2). -/
def expDistFn (ρ ξ : ℝ) : ℝ :=
  Real.exp (ρ * ξ)

/-- Quadratic distortion generator `f_qua(ξ) = ξ²` (Section V / Fig. 2). -/
def quadDistFn (ξ : ℝ) : ℝ :=
  ξ ^ 2

/-- Shifted cubic distortion generator `f_pol(ξ) = (ξ - α)³` (Section V / Fig. 2). -/
def cubicDistFn (α ξ : ℝ) : ℝ :=
  (ξ - α) ^ 3

lemma continuousOn_expDistFn (ρ : ℝ) : ContinuousOn (expDistFn ρ) (Ici 0) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

lemma strictMonoOn_expDistFn {ρ : ℝ} (hρ : 0 < ρ) : StrictMonoOn (expDistFn ρ) (Ici 0) :=
  fun _ _ _ _ hxy ↦ Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hρ)

lemma continuousOn_quadDistFn : ContinuousOn quadDistFn (Ici 0) :=
  (continuous_pow 2).continuousOn

lemma strictMonoOn_quadDistFn : StrictMonoOn quadDistFn (Ici 0) :=
  fun _ hx _ _ hxy ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy.le)])

lemma continuousOn_cubicDistFn (α : ℝ) : ContinuousOn (cubicDistFn α) (Ici 0) :=
  ((continuous_id.sub continuous_const).pow 3).continuousOn

lemma strictMonoOn_cubicDistFn (α : ℝ) : StrictMonoOn (cubicDistFn α) (Ici 0) := by
  intro x _ y _ hxy
  dsimp only [cubicDistFn]
  have hodd : Odd 3 := ⟨1, rfl⟩
  exact hodd.strictMono_pow (sub_lt_sub_right hxy α)

/-- Minimum distortion threshold `D^{exp}_{min} = (1 / ρ) log(1 - β + β exp(ρ))` (Section V). -/
theorem expDistFn_dmin_eq {ρ β : ℝ} (hρ : 0 < ρ) (hβ0 : 0 ≤ β) :
    expDistFn ρ ((1 / ρ) * Real.log (1 - β + β * Real.exp ρ)) =
      (1 - β) * expDistFn ρ 0 + β * expDistFn ρ 1 := by
  have hpos : 0 < 1 - β + β * Real.exp ρ := by
    have hexp : 1 ≤ Real.exp ρ := Real.one_le_exp hρ.le
    nlinarith
  dsimp only [expDistFn]
  rw [mul_zero, mul_one, Real.exp_zero, mul_one,
    show ρ * ((1 / ρ) * Real.log (1 - β + β * Real.exp ρ)) =
      Real.log (1 - β + β * Real.exp ρ) by field_simp [hρ.ne'],
    Real.exp_log hpos]

/-- Minimum distortion threshold `D^{qua}_{min} = √β` (Section V). -/
theorem quadDistFn_dmin_eq {β : ℝ} (hβ0 : 0 ≤ β) :
    quadDistFn (Real.sqrt β) = (1 - β) * quadDistFn 0 + β * quadDistFn 1 := by
  dsimp only [quadDistFn]
  rw [Real.sq_sqrt hβ0]
  ring

/-- Minimum distortion threshold `D^{pol}_{min} = y + α` where
`y³ = (1 - α)³ β - α³ (1 - β)` (Section V). -/
theorem cubicDistFn_dmin_eq {α β y : ℝ} (hy : y ^ 3 = (1 - α) ^ 3 * β - α ^ 3 * (1 - β)) :
    cubicDistFn α (y + α) = (1 - β) * cubicDistFn α 0 + β * cubicDistFn α 1 := by
  dsimp only [cubicDistFn]
  rw [add_sub_cancel_right, hy]
  ring

/-- Instantiation of Theorem 2 for quadratic distortion `f(ξ) = ξ²` on `D ∈ [√β, √(1/2)]`. -/
theorem thm_closed_form_binary_hamming_quad {β : ℝ} (hβ0 : 0 ≤ β) (hβhalf : β < 1 / 2)
    {D : ℝ} (hD_low : Real.sqrt β ≤ D) (hD_high : D ≤ Real.sqrt (1 / 2)) :
    let hβ1 : β ≤ 1 := by linarith
    fSepIndirectRDF (bscJointPMF β hβ0 hβ1) quadDistFn hammingDist2 D =
      ((max 0 (Real.log 2 - Real.binEntropy ((D ^ 2 - β) / (1 - 2 * β)))) : EReal) := by
  intro hβ1
  have hD0 : 0 ≤ D := (Real.sqrt_nonneg β).trans hD_low
  have hsq_low : (1 - β) * quadDistFn 0 + β * quadDistFn 1 ≤ quadDistFn D := by
    rw [← quadDistFn_dmin_eq hβ0]
    exact strictMonoOn_quadDistFn.monotoneOn (Real.sqrt_nonneg β) hD0 hD_low
  have hsq_high : quadDistFn D ≤ (quadDistFn 0 + quadDistFn 1) / 2 := by
    have h1 := strictMonoOn_quadDistFn.monotoneOn hD0 (Real.sqrt_nonneg (1 / 2)) hD_high
    dsimp only [quadDistFn] at h1 ⊢
    rw [Real.sq_sqrt (by norm_num)] at h1
    linarith
  have hmain := thm_closed_form_binary_hamming hβ0 hβhalf continuousOn_quadDistFn
    strictMonoOn_quadDistFn hD0 hsq_low hsq_high
  have harg : (quadDistFn D - ((1 - β) * quadDistFn 0 + β * quadDistFn 1)) /
      (((1 - β) * quadDistFn 1 + β * quadDistFn 0) -
        ((1 - β) * quadDistFn 0 + β * quadDistFn 1)) =
      (D ^ 2 - β) / (1 - 2 * β) := by
    dsimp only [quadDistFn]
    ring
  simpa [harg] using hmain

/-! ### Example 2 & Theorem 3: Binary Memoryless Source over a BEC -/

/-- Binary erasure observation channel `BEC(δ)` with erasure probability `δ ∈ [0, 1]`
(Eq. (28)): `some x` denotes received bit `x ∈ {0, 1}` with probability `1 - δ`, and `none`
denotes the erasure symbol `e` with probability `δ`. -/
def becChannel (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    DiscreteChannel (Fin 2) (Option (Fin 2)) :=
  fun x ↦
    PMF.ofFintype (fun z : Option (Fin 2) ↦
      ENNReal.ofReal (match z with
        | none => δ
        | some x' => if x' = x then 1 - δ else 0)) (by
      fin_cases x <;>
        simp [Fintype.sum_option, Fin.sum_univ_two, ← ENNReal.ofReal_add, hδ0,
          sub_nonneg.mpr hδ1])

lemma toReal_becChannel_none (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : Fin 2) :
    (becChannel δ hδ0 hδ1 x none).toReal = δ := by
  simp [becChannel, PMF.ofFintype_apply, ENNReal.toReal_ofReal hδ0]

lemma toReal_becChannel_some (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x z : Fin 2) :
    (becChannel δ hδ0 hδ1 x (some z)).toReal = if z = x then 1 - δ else 0 := by
  simp only [becChannel, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- Joint source-observation law `p(x, z) = (1/2) p(z | x)` for `X ~ Bernoulli(1/2)` and
`Z | X ~ BEC(δ)` (Example 2). -/
def becJointPMF (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : PMF (Fin 2 × Option (Fin 2)) :=
  channelJointPMF (PMF.uniformFintype (Fin 2)) (becChannel δ hδ0 hδ1)

lemma toReal_becJointPMF_none (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : Fin 2) :
    (becJointPMF δ hδ0 hδ1 (x, none)).toReal = δ / 2 := by
  rw [becJointPMF, channelJointPMF_apply, ENNReal.toReal_mul, toReal_becChannel_none]
  simp [PMF.uniformFintype_apply]
  ring

lemma toReal_becJointPMF_some (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x z : Fin 2) :
    (becJointPMF δ hδ0 hδ1 (x, some z)).toReal = if z = x then (1 - δ) / 2 else 0 := by
  rw [becJointPMF, channelJointPMF_apply, ENNReal.toReal_mul, toReal_becChannel_some]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  split_ifs
  · norm_num
    ring
  · simp

lemma toReal_map_snd_becJointPMF_none (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((becJointPMF δ hδ0 hδ1).map Prod.snd none).toReal = δ := by
  rw [becJointPMF, map_snd_channelJointPMF, toReal_channelOutputPMF_apply, Fin.sum_univ_two]
  simp [PMF.uniformFintype_apply, toReal_becChannel_none]
  ring

lemma toReal_map_snd_becJointPMF_some (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : Fin 2) :
    ((becJointPMF δ hδ0 hδ1).map Prod.snd (some z)).toReal = (1 - δ) / 2 := by
  rw [becJointPMF, map_snd_channelJointPMF, toReal_channelOutputPMF_apply, Fin.sum_univ_two]
  fin_cases z <;>
    simp [PMF.uniformFintype_apply, toReal_becChannel_some] <;>
    ring

/-- Exact amended distortion `\tilde{d}(z, \hat{x})` on unerased symbols `z = some b`
when `δ < 1`. -/
theorem tildeDist_becJointPMF_some {δ : ℝ} (hδ0 : 0 ≤ δ) (hδlt : δ < 1) (f : ℝ → ℝ)
    (b y : Fin 2) :
    tildeDist (becJointPMF δ hδ0 (by linarith)) f hammingDist2 (some b) y =
      if b = y then f 0 else f 1 := by
  have hδ1 : δ ≤ 1 := by linarith
  have hne : (1 - δ) / 2 ≠ 0 := by linarith
  rw [tildeDist_def, indirectAmendedDist_def, Fin.sum_univ_two,
    toReal_map_snd_becJointPMF_some δ hδ0 hδ1 b,
    toReal_becJointPMF_some δ hδ0 hδ1 0 b, toReal_becJointPMF_some δ hδ0 hδ1 1 b,
    barDist_def, barDist_def]
  fin_cases b <;> fin_cases y <;> simp [hammingDist2] <;> field_simp [hne]

/-- Exact amended distortion `\tilde{d}(e, \hat{x})` on the erasure symbol `z = none`
when `0 < δ`. -/
theorem tildeDist_becJointPMF_none {δ : ℝ} (hδpos : 0 < δ) (hδ1 : δ ≤ 1) (f : ℝ → ℝ)
    (y : Fin 2) :
    tildeDist (becJointPMF δ hδpos.le hδ1) f hammingDist2 none y = (f 0 + f 1) / 2 := by
  rw [tildeDist_def, indirectAmendedDist_def, Fin.sum_univ_two,
    toReal_map_snd_becJointPMF_none δ hδpos.le hδ1,
    toReal_becJointPMF_none δ hδpos.le hδ1 0, toReal_becJointPMF_none δ hδpos.le hδ1 1,
    barDist_def, barDist_def]
  fin_cases y
  · simp [hammingDist2]; field_simp [hδpos.ne']
  · simp [hammingDist2]; field_simp [hδpos.ne']; ring

private def becOptimalChannel (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    DiscreteChannel (Option (Fin 2)) (Fin 2)
  | none =>
      PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
        rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
  | some z =>
      PMF.ofFintype (fun y : Fin 2 ↦ ENNReal.ofReal (if y = z then 1 - θ else θ)) (by
        fin_cases z <;>
          simp [Fin.sum_univ_two, ← ENNReal.ofReal_add, hθ0, sub_nonneg.mpr hθ1])

private lemma toReal_becOptimalChannel_none (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (y : Fin 2) :
    (becOptimalChannel θ hθ0 hθ1 none y).toReal = 1 / 2 := by
  simp [becOptimalChannel, PMF.ofFintype_apply]

private lemma toReal_becOptimalChannel_some (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z y : Fin 2) :
    (becOptimalChannel θ hθ0 hθ1 (some z) y).toReal = if y = z then 1 - θ else θ := by
  simp only [becOptimalChannel, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal]
  split_ifs <;> linarith

private lemma bec_zero_theta_lower {δ : ℝ} (hδ0 : 0 ≤ δ) (hδlt : δ < 1) {f : ℝ → ℝ}
    (hf01 : f 0 < f 1) (W : DiscreteChannel (Option (Fin 2)) (Fin 2))
    (hW_mem : expectedDistortion ((becJointPMF δ hδ0 (by linarith)).map Prod.snd) W
      (tildeDist (becJointPMF δ hδ0 (by linarith)) f hammingDist2) ≤
      (1 - δ) * f 0 + δ * ((f 0 + f 1) / 2)) :
    (1 - δ) * Real.log 2 ≤
      channelMutualInfoNat ((becJointPMF δ hδ0 (by linarith)).map Prod.snd) W := by
  have hδ1 : δ ≤ 1 := by linarith
  have hf10_pos : 0 < f 1 - f 0 := sub_pos.mpr hf01
  let qZ := (becJointPMF δ hδ0 hδ1).map Prod.snd
  let dtilde := tildeDist (becJointPMF δ hδ0 hδ1) f hammingDist2
  have hqZ_some : ∀ b : Fin 2, (qZ (some b)).toReal = (1 - δ) / 2 :=
    toReal_map_snd_becJointPMF_some δ hδ0 hδ1
  have hqZ_none : (qZ none).toReal = δ := toReal_map_snd_becJointPMF_none δ hδ0 hδ1
  have hdt_some : ∀ b y : Fin 2, dtilde (some b) y = if b = y then f 0 else f 1 :=
    tildeDist_becJointPMF_some hδ0 hδlt f
  have hdt_none : ∀ y : Fin 2, δ * dtilde none y = δ * ((f 0 + f 1) / 2) := by
    intro y
    rcases eq_or_lt_of_le hδ0 with rfl | hδpos
    · simp
    · dsimp only [dtilde]
      rw [tildeDist_becJointPMF_none hδpos hδ1 f y]
  have hW0_sum : ∑ y : Fin 2, (W (some 0) y).toReal = 1 :=
    (W (some 0) : PMF (Fin 2)).sum_toReal_eq_one
  have hW1_sum : ∑ y : Fin 2, (W (some 1) y).toReal = 1 :=
    (W (some 1) : PMF (Fin 2)).sum_toReal_eq_one
  have hWn_sum : ∑ y : Fin 2, (W none y).toReal = 1 :=
    (W none : PMF (Fin 2)).sum_toReal_eq_one
  rw [Fin.sum_univ_two] at hW0_sum hW1_sum hWn_sum
  have hW_dist : expectedDistortion qZ W dtilde =
      (1 - δ) * f 0 + ((1 - δ) / 2) * ((W (some 0) 1).toReal + (W (some 1) 0).toReal) *
        (f 1 - f 0) + δ * ((f 0 + f 1) / 2) := by
    rw [expectedDistortion_def, Fintype.sum_option, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, hqZ_none, hqZ_some, hdt_some, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hW00 : (W (some 0) 0).toReal = 1 - (W (some 0) 1).toReal := by linarith
    have hW11 : (W (some 1) 1).toReal = 1 - (W (some 1) 0).toReal := by linarith
    have hnone_term : δ * ((W none 0).toReal * dtilde none 0 +
        (W none 1).toReal * dtilde none 1) = δ * ((f 0 + f 1) / 2) := by
      have h0 := hdt_none 0
      have h1 := hdt_none 1
      calc δ * ((W none 0).toReal * dtilde none 0 + (W none 1).toReal * dtilde none 1)
          = (W none 0).toReal * (δ * dtilde none 0) +
              (W none 1).toReal * (δ * dtilde none 1) := by ring
        _ = ((W none 0).toReal + (W none 1).toReal) * (δ * ((f 0 + f 1) / 2)) := by
              rw [h0, h1]; ring
        _ = δ * ((f 0 + f 1) / 2) := by rw [hWn_sum, one_mul]
    rw [hW00, hW11]
    linarith [hnone_term]
  have hcross0 : (W (some 0) 1).toReal = 0 ∧ (W (some 1) 0).toReal = 0 := by
    have hle : ((1 - δ) / 2) * ((W (some 0) 1).toReal + (W (some 1) 0).toReal) *
        (f 1 - f 0) ≤ 0 := by
      linarith [show expectedDistortion qZ W dtilde ≤
        (1 - δ) * f 0 + δ * ((f 0 + f 1) / 2) from hW_mem]
    have hsum0 : (W (some 0) 1).toReal + (W (some 1) 0).toReal ≤ 0 := by
      have hpos2 : 0 < ((1 - δ) / 2) * (f 1 - f 0) := mul_pos (by linarith) hf10_pos
      nlinarith
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := W (some 0) 1),
        ENNReal.toReal_nonneg (a := W (some 1) 0)],
      by linarith [ENNReal.toReal_nonneg (a := W (some 0) 1),
        ENNReal.toReal_nonneg (a := W (some 1) 0)]⟩
  have hW00_1 : (W (some 0) 0).toReal = 1 := by linarith [hcross0.1]
  have hW11_1 : (W (some 1) 1).toReal = 1 := by linarith [hcross0.2]
  let q0 : ℝ := (channelOutputPMF qZ W 0).toReal
  let q1 : ℝ := (channelOutputPMF qZ W 1).toReal
  have hq_sum : q0 + q1 = 1 := by
    have h := (channelOutputPMF qZ W : PMF (Fin 2)).sum_toReal_eq_one
    rw [Fin.sum_univ_two] at h
    exact h
  have hq0_pos : 0 < q0 := by
    dsimp only [q0]
    rw [toReal_channelOutputPMF_apply, Fintype.sum_option, Fin.sum_univ_two]
    simp only [Fin.isValue, hqZ_none, hqZ_some, hW00_1, hcross0.2]
    nlinarith [ENNReal.toReal_nonneg (a := W none 0)]
  have hq1_pos : 0 < q1 := by
    dsimp only [q1]
    rw [toReal_channelOutputPMF_apply, Fintype.sum_option, Fin.sum_univ_two]
    simp only [Fin.isValue, hqZ_none, hqZ_some, hW11_1, hcross0.1]
    nlinarith [ENNReal.toReal_nonneg (a := W none 1)]
  have hnone_mi_nn : 0 ≤ (qZ none).toReal *
      discreteKLDiv (fun y ↦ (W none y).toReal) (fun y ↦ (channelOutputPMF qZ W y).toReal) :=
    mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (W none : PMF (Fin 2)).sum_toReal_eq_one
      (channelOutputPMF qZ W : PMF (Fin 2)).sum_toReal_eq_one fun y hy0 ↦ by
        fin_cases y
        · exact absurd hy0 hq0_pos.ne'
        · exact absurd hy0 hq1_pos.ne')
  have hprod_le : q0 * q1 ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (q0 - q1)]
  have hlog_ge : 2 * Real.log 2 ≤ -(Real.log q0 + Real.log q1) := by
    have h1 : Real.log (q0 * q1) ≤ Real.log ((1 / 2 : ℝ) ^ 2) :=
      Real.log_le_log (mul_pos hq0_pos hq1_pos) hprod_le
    rw [Real.log_mul hq0_pos.ne' hq1_pos.ne', Real.log_pow, one_div, Real.log_inv] at h1
    push_cast at h1
    linarith
  change (1 - δ) * Real.log 2 ≤ channelMutualInfoNat qZ W
  rw [channelMutualInfoNat_eq_sum_discreteKLDiv, Fintype.sum_option, Fin.sum_univ_two]
  have hkl0 : discreteKLDiv (fun y ↦ (W (some 0) y).toReal)
      (fun y ↦ (channelOutputPMF qZ W y).toReal) = -Real.log q0 := by
    rw [discreteKLDiv_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, hW00_1, hcross0.1, zero_mul, add_zero, one_mul]
    rw [one_div, Real.log_inv]
  have hkl1 : discreteKLDiv (fun y ↦ (W (some 1) y).toReal)
      (fun y ↦ (channelOutputPMF qZ W y).toReal) = -Real.log q1 := by
    rw [discreteKLDiv_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, hW11_1, hcross0.2, zero_mul, zero_add, one_mul]
    rw [one_div, Real.log_inv]
  rw [hkl0, hkl1, hqZ_some 0, hqZ_some 1]
  nlinarith

/-- **Theorem 3** (`\label{general_closed_form_bec}`, Eq. (29) for `δ ∈ [0, 1)`): for
`X ~ Bernoulli(1/2)` observed through `BEC(δ)` with `δ ∈ [0, 1)`, single-letter Hamming
distortion, and any continuous strictly increasing `f` on `[0, ∞)`, for every `D ≥ 0` with
`f(D) ∈ [(1 - δ / 2) f(0) + (δ / 2) f(1), (f(0) + f(1)) / 2]`,
`ℐ_{f, d}(D) = max(0, (1 - δ) (log 2 - h_b((f(D) - (δ / 2) f(1) - f(0) (1 - δ / 2)) /`
`  ((1 - δ) (f(1) - f(0))))))`. -/
theorem thm_closed_form_bec {δ : ℝ} (hδ0 : 0 ≤ δ) (hδlt : δ < 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D)
    (hD_low : (1 - δ / 2) * f 0 + (δ / 2) * f 1 ≤ f D)
    (hD_high : f D ≤ (f 0 + f 1) / 2) :
    let hδ1 : δ ≤ 1 := by linarith
    fSepIndirectRDF (becJointPMF δ hδ0 hδ1) f hammingDist2 D =
      ((max 0 ((1 - δ) * (Real.log 2 - Real.binEntropy
        ((f D - (δ / 2) * f 1 - f 0 * (1 - δ / 2)) / ((1 - δ) * (f 1 - f 0)))))) : EReal) := by
  intro hδ1
  have hf01 : f 0 < f 1 := hf_mono le_rfl zero_le_one zero_lt_one
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδlt
  have hf10_pos : 0 < f 1 - f 0 := sub_pos.mpr hf01
  have hden_pos : 0 < (1 - δ) * (f 1 - f 0) := mul_pos h1mδ_pos hf10_pos
  let θ : ℝ := (f D - (δ / 2) * f 1 - f 0 * (1 - δ / 2)) / ((1 - δ) * (f 1 - f 0))
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden_pos.le
  have hθhalf : θ ≤ 1 / 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
  have hθ1 : θ ≤ 1 := hθhalf.trans (by norm_num)
  have hfD_eq : f D = (1 - δ) * (f 0 + θ * (f 1 - f 0)) + δ * ((f 0 + f 1) / 2) := by
    have hmul : θ * ((1 - δ) * (f 1 - f 0)) = f D - (δ / 2) * f 1 - f 0 * (1 - δ / 2) :=
      div_mul_cancel₀ _ hden_pos.ne'
    linarith
  let qZ := (becJointPMF δ hδ0 hδ1).map Prod.snd
  let dtilde := tildeDist (becJointPMF δ hδ0 hδ1) f hammingDist2
  have hqZ_some : ∀ b : Fin 2, (qZ (some b)).toReal = (1 - δ) / 2 :=
    toReal_map_snd_becJointPMF_some δ hδ0 hδ1
  have hqZ_none : (qZ none).toReal = δ := toReal_map_snd_becJointPMF_none δ hδ0 hδ1
  have hdt_some : ∀ b y : Fin 2, dtilde (some b) y = if b = y then f 0 else f 1 :=
    tildeDist_becJointPMF_some hδ0 hδlt f
  have hdt_none : ∀ y : Fin 2, δ * dtilde none y = δ * ((f 0 + f 1) / 2) := by
    intro y
    rcases eq_or_lt_of_le hδ0 with rfl | hδpos
    · simp
    · dsimp only [dtilde]
      rw [tildeDist_becJointPMF_none hδpos hδ1 f y]
  let Wstar := becOptimalChannel θ hθ0 hθ1
  have hWstar_dist : expectedDistortion qZ Wstar dtilde = f D := by
    rw [expectedDistortion_def, Fintype.sum_option, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Wstar]
    simp only [Fin.isValue, hqZ_none, hqZ_some, toReal_becOptimalChannel_none,
      toReal_becOptimalChannel_some, hdt_some, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hnone_term : δ * ((1 / 2) * dtilde none 0 + (1 / 2) * dtilde none 1) =
        δ * ((f 0 + f 1) / 2) := by
      have h0 := hdt_none 0
      have h1 := hdt_none 1
      linarith
    linarith [hfD_eq, hnone_term]
  have hWstar_out : ∀ y : Fin 2, (channelOutputPMF qZ Wstar y).toReal = 1 / 2 := by
    intro y
    rw [toReal_channelOutputPMF_apply, Fintype.sum_option, Fin.sum_univ_two]
    dsimp only [Wstar]
    fin_cases y <;>
      simp [hqZ_none, hqZ_some, toReal_becOptimalChannel_none, toReal_becOptimalChannel_some] <;>
      ring
  have hWstar_mi : channelMutualInfoNat qZ Wstar = (1 - δ) * (Real.log 2 - Real.binEntropy θ) := by
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    simp_rw [pmfShannonEntropyReal_def, Fintype.sum_option, Fin.sum_univ_two]
    simp only [Fin.isValue, hWstar_out]
    dsimp only [Wstar]
    simp only [Fin.isValue, hqZ_none, hqZ_some,
      toReal_becOptimalChannel_none, toReal_becOptimalChannel_some, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hbin : Real.binEntropy θ = Real.negMulLog θ + Real.negMulLog (1 - θ) :=
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub θ
    simp only [Real.negMulLog, hlog2] at hbin ⊢
    rw [hbin]
    linarith
  have hR_le : rateDistortion qZ dtilde (f D) ≤ (1 - δ) * (Real.log 2 - Real.binEntropy θ) := by
    rw [← hWstar_mi]
    exact rateDistortion_le_of_mem_rdFeasibleChannels hWstar_dist.le
  have hR_ge : (1 - δ) * (Real.log 2 - Real.binEntropy θ) ≤ rateDistortion qZ dtilde (f D) := by
    rcases eq_or_lt_of_le hθhalf with hθ_eq_half | hθ_lt_half
    · rw [hθ_eq_half, binEntropy_one_half, sub_self, mul_zero]
      exact rateDistortion_nonneg ⟨Wstar, hWstar_dist.le⟩
    rcases eq_or_lt_of_le hθ0 with hθ_eq0 | hθ_pos
    · rw [← hθ_eq0, Real.binEntropy_zero, sub_zero, rateDistortion_def]
      refine le_csInf ⟨_, ⟨Wstar, hWstar_dist.le, rfl⟩⟩ ?_
      rintro _ ⟨W, hW_mem, rfl⟩
      have hfD0 : f D = (1 - δ) * f 0 + δ * ((f 0 + f 1) / 2) := by
        rw [hfD_eq, ← hθ_eq0]
        ring
      exact bec_zero_theta_lower hδ0 hδlt hf01 W (hfD0 ▸ hW_mem)
    · -- Interior regime `0 < θ < 1 / 2`: exact KKT dual certificate with `qopt = uniform`
      let qopt : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
      have hqopt : ∀ y : Fin 2, (qopt y).toReal = 1 / 2 := fun _ ↦ by
        simp [qopt, PMF.uniformFintype_apply]
      have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr (by linarith)
      have hratio_gt1 : 1 < (1 - θ) / θ := (one_lt_div hθ_pos).mpr (by linarith)
      let β_kkt : ℝ := Real.log ((1 - θ) / θ) / (f 1 - f 0)
      have hβ_kkt_pos : 0 < β_kkt := div_pos (Real.log_pos hratio_gt1) hf10_pos
      have hexp_diff : Real.exp (-β_kkt * (f 1 - f 0)) = θ / (1 - θ) := by
        have h1 : -β_kkt * (f 1 - f 0) = -Real.log ((1 - θ) / θ) := by
          dsimp only [β_kkt]
          field_simp [hf10_pos.ne']
        rw [h1, Real.exp_neg, Real.exp_log (div_pos h1mθ_pos hθ_pos), inv_div]
      have hZ_some : ∀ b : Fin 2,
          baPartitionFn dtilde β_kkt qopt (some b) =
            Real.exp (-β_kkt * f 0) / (2 * (1 - θ)) := by
        intro b
        rw [baPartitionFn_def, Fin.sum_univ_two]
        simp only [Fin.isValue, hqopt, hdt_some]
        have hexp_f1 : Real.exp (-(β_kkt * f 1)) =
            Real.exp (-(β_kkt * f 0)) * (θ / (1 - θ)) := by
          rw [← hexp_diff, ← Real.exp_add]
          congr 1
          ring
        fin_cases b
        · simp [hexp_f1]
          field_simp [h1mθ_pos.ne']
          ring
        · simp [hexp_f1]
          field_simp [h1mθ_pos.ne']
          ring
      have hkkt : ∀ y : Fin 2,
          ∑ z : Option (Fin 2),
            (qZ z).toReal * Real.exp (-β_kkt * dtilde z y) /
              baPartitionFn dtilde β_kkt qopt z ≤ 1 := by
        intro y
        rw [Fintype.sum_option, Fin.sum_univ_two]
        have hnone_term :
            (qZ none).toReal * Real.exp (-β_kkt * dtilde none y) /
              baPartitionFn dtilde β_kkt qopt none = δ := by
          rw [hqZ_none]
          rcases eq_or_lt_of_le hδ0 with rfl | hδpos
          · simp
          · have hZ_none : baPartitionFn dtilde β_kkt qopt none =
                Real.exp (-β_kkt * dtilde none y) := by
              rw [baPartitionFn_def, Fin.sum_univ_two]
              simp only [Fin.isValue, hqopt]
              dsimp only [dtilde]
              rw [tildeDist_becJointPMF_none hδpos hδ1 f 0,
                tildeDist_becJointPMF_none hδpos hδ1 f 1,
                tildeDist_becJointPMF_none hδpos hδ1 f y]
              ring_nf
            rw [hZ_none, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
        rw [hnone_term, hqZ_some 0, hqZ_some 1, hZ_some 0, hZ_some 1]
        have hexp_f1 : Real.exp (-(β_kkt * f 1)) =
            Real.exp (-(β_kkt * f 0)) * (θ / (1 - θ)) := by
          rw [← hexp_diff, ← Real.exp_add]
          congr 1
          ring
        have hexp0_ne : Real.exp (-β_kkt * f 0) ≠ 0 := Real.exp_ne_zero _
        fin_cases y <;>
          simp [hdt_some, hexp_f1] <;>
          field_simp [hexp0_ne, h1mθ_pos.ne'] <;>
          linarith
      have hdual_val : rdDual qZ dtilde β_kkt qopt - β_kkt * f D =
          (1 - δ) * (Real.log 2 - Real.binEntropy θ) := by
        rw [rdDual_def, Fintype.sum_option, Fin.sum_univ_two, hqZ_some 0, hqZ_some 1,
          hZ_some 0, hZ_some 1, hqZ_none]
        have hnone_log : δ * Real.log (baPartitionFn dtilde β_kkt qopt none) =
            -δ * β_kkt * ((f 0 + f 1) / 2) := by
          rcases eq_or_lt_of_le hδ0 with rfl | hδpos
          · simp
          · have hZ_none : baPartitionFn dtilde β_kkt qopt none =
                Real.exp (-β_kkt * ((f 0 + f 1) / 2)) := by
              rw [baPartitionFn_def, Fin.sum_univ_two]
              simp only [Fin.isValue, hqopt]
              dsimp only [dtilde]
              rw [tildeDist_becJointPMF_none hδpos hδ1 f 0,
                tildeDist_becJointPMF_none hδpos hδ1 f 1]
              ring_nf
            rw [hZ_none, Real.log_exp]
            ring
        rw [hnone_log, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp,
          Real.log_mul (by norm_num) h1mθ_pos.ne',
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        dsimp only [Real.negMulLog]
        have hβ_rel : β_kkt * (f 1 - f 0) = Real.log (1 - θ) - Real.log θ := by
          dsimp only [β_kkt]
          rw [div_mul_cancel₀ _ hf10_pos.ne', Real.log_div h1mθ_pos.ne' hθ_pos.ne']
        have hfD_mul : β_kkt * f D =
            (1 - δ) * (β_kkt * f 0 + θ * (β_kkt * (f 1 - f 0))) +
              δ * β_kkt * ((f 0 + f 1) / 2) := by
          calc β_kkt * f D
              = β_kkt * ((1 - δ) * (f 0 + θ * (f 1 - f 0)) + δ * ((f 0 + f 1) / 2)) := by
                  rw [hfD_eq]
            _ = (1 - δ) * (β_kkt * f 0 + θ * (β_kkt * (f 1 - f 0))) +
                  δ * β_kkt * ((f 0 + f 1) / 2) := by ring
        rw [hfD_mul, hβ_rel]
        ring
      rw [rateDistortion_def]
      refine le_csInf ⟨_, ⟨Wstar, hWstar_dist.le, rfl⟩⟩ ?_
      rintro _ ⟨W, hW_mem, rfl⟩
      have hweak := rdDual_le_rdLagrangian_of_kkt qZ dtilde β_kkt hkkt W
      rw [rdLagrangian_def] at hweak
      have hdist_le : β_kkt * expectedDistortion qZ W dtilde ≤ β_kkt * f D :=
        mul_le_mul_of_nonneg_left hW_mem hβ_kkt_pos.le
      linarith
  have hR_eq : rateDistortion qZ dtilde (f D) =
      max 0 ((1 - δ) * (Real.log 2 - Real.binEntropy θ)) := by
    rw [le_antisymm hR_le hR_ge, max_eq_right]
    exact mul_nonneg h1mδ_pos.le (sub_nonneg.mpr Real.binEntropy_le_log_two)
  have hA : IidFiniteSourceAssumptions (Fin 2) (Option (Fin 2)) (Fin 2)
      (becJointPMF δ hδ0 hδ1) hammingDist2 :=
    ⟨hammingDist2_nonneg, ⟨1, hammingDist2_le_one⟩, inferInstance⟩
  have hmin : minExpectedDistortion qZ dtilde ≤ f D := by
    rw [← hWstar_dist]
    exact minExpectedDistortion_le_expectedDistortion qZ Wstar dtilde
  rw [fSepIndirectRDF_eq_rateDistortion hA hf_cont hf_mono hD hmin]
  exact congrArg (fun r : ℝ ↦ (r : EReal)) hR_eq

/-- **Endpoint `δ = 1` of Theorem 3** (`\label{general_closed_form_bec}`, Eq. (29) at `δ = 1`):
when every bit is erased (`δ = 1`), any constant reconstruction achieves amended distortion
`(f(0) + f(1)) / 2` at zero rate, so `ℐ_{f, d}(D) = 0`. -/
theorem thm_closed_form_bec_erasure_one
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) (hD_val : f D = (f 0 + f 1) / 2) :
    fSepIndirectRDF (becJointPMF 1 zero_le_one le_rfl) f hammingDist2 D = (0 : EReal) := by
  let p₁ := becJointPMF 1 zero_le_one le_rfl
  let qZ := p₁.map Prod.snd
  let dtilde := tildeDist p₁ f hammingDist2
  have hqZ_none : (qZ none).toReal = 1 := toReal_map_snd_becJointPMF_none 1 zero_le_one le_rfl
  have hqZ_some : ∀ b : Fin 2, (qZ (some b)).toReal = 0 := fun b ↦ by
    have h := toReal_map_snd_becJointPMF_some 1 zero_le_one le_rfl b
    linarith
  have hdt_none : dtilde none 0 = (f 0 + f 1) / 2 :=
    tildeDist_becJointPMF_none zero_lt_one le_rfl f 0
  have hsum_le : ∑ z : Option (Fin 2), (qZ z).toReal * dtilde z 0 ≤ f D := by
    rw [Fintype.sum_option, Fin.sum_univ_two, hqZ_none, hqZ_some 0, hqZ_some 1, hdt_none, hD_val]
    ring_nf
    exact le_rfl
  have hmin : minExpectedDistortion qZ dtilde ≤ f D := by
    let W₀ : DiscreteChannel (Option (Fin 2)) (Fin 2) := fun _ ↦ PMF.pure 0
    have hW₀ : expectedDistortion qZ W₀ dtilde =
        ∑ z : Option (Fin 2), (qZ z).toReal * dtilde z 0 := by
      rw [expectedDistortion_def]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Fin.sum_univ_two]
      simp [W₀]
    exact (minExpectedDistortion_le_expectedDistortion qZ W₀ dtilde).trans (hW₀ ▸ hsum_le)
  have hA : IidFiniteSourceAssumptions (Fin 2) (Option (Fin 2)) (Fin 2) p₁ hammingDist2 :=
    ⟨hammingDist2_nonneg, ⟨1, hammingDist2_le_one⟩, inferInstance⟩
  rw [fSepIndirectRDF_eq_rateDistortion hA hf_cont hf_mono hD hmin,
    rateDistortion_eq_zero_of_const_le qZ dtilde 0 hsum_le]
  rfl

/-- **Classical separable special case of Theorem 3** (Eq. (30), Kostina–Verdú 2016 Eq. (76)):
taking `f = id` gives `ℐ_d(D) = max(0, (1 - δ) (log 2 - h_b((D - δ / 2) / (1 - δ))))` for
`D ∈ [δ / 2, 1 / 2]`. -/
theorem thm_closed_form_bec_kostina_verdu {δ : ℝ} (hδ0 : 0 ≤ δ) (hδlt : δ < 1)
    {D : ℝ} (hD_low : δ / 2 ≤ D) (hD_high : D ≤ 1 / 2) :
    let hδ1 : δ ≤ 1 := by linarith
    fSepIndirectRDF (becJointPMF δ hδ0 hδ1) id hammingDist2 D =
      ((max 0 ((1 - δ) * (Real.log 2 - Real.binEntropy ((D - δ / 2) / (1 - δ))))) : EReal) := by
  intro hδ1
  have hmain := thm_closed_form_bec hδ0 hδlt continuous_id.continuousOn
    (fun _ _ _ _ hxy ↦ hxy) (by linarith) (by simpa using hD_low) (by simpa using hD_high)
  have harg : (id D - (δ / 2) * id (1 : ℝ) - id (0 : ℝ) * (1 - δ / 2)) /
      ((1 - δ) * (id (1 : ℝ) - id (0 : ℝ))) = (D - δ / 2) / (1 - δ) := by
    simp only [id_eq]
    ring
  simpa [harg] using hmain

/-! ### Compiling Counterexamples for `README.md#formalization-notes` -/

/-- **Counterexample 1 (`README.md#formalization-notes`, Definition 2(2) & Eq. (17))**: for the
noiseless binary
memoryless source `X = Z ~ Bernoulli(1/2)` (`bscJointPMF 0`) with single-letter Hamming
distortion and `D = 1 / 4`, under the literal sequence-mismatch wording of Definition 2(2)
(`ℙ[x^n ≠ \hat{x}^n] → 0`), every achievable rate satisfies `log 2 ≤ R`, whereas the indirect
rate-distortion function at `D = 1 / 4` equals `log 2 - h_b(1 / 4) < log 2`. -/
theorem counterexample_def2_literal_block_error :
    let p₀ := bscJointPMF 0 le_rfl zero_le_one
    (∀ R : ℝ, IsPaperIndirectBlockErrorAchievable p₀ R (1 / 4) → Real.log 2 ≤ R) ∧
      sepIndirectRDF p₀ hammingDist2 (1 / 4) =
        ((Real.log 2 - Real.binEntropy (1 / 4)) : EReal) ∧
      ((Real.log 2 - Real.binEntropy (1 / 4)) : EReal) < (Real.log 2 : EReal) := by
  intro p₀
  refine ⟨?_, ?_, ?_⟩
  · intro R hach
    rw [isPaperIndirectBlockErrorAchievable_def] at hach
    obtain ⟨M, C, hM_pos, hrate, herr⟩ := hach
    have hblock_card : ∀ n,
        2 ^ n - M n ≤
          (Finset.univ.filter fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x).card := by
      intro n
      let S_hit : Finset (Fin n → Fin 2) :=
        Finset.univ.image fun m : Fin (M n) ↦ (C n).decoder m
      have hcard_hit : S_hit.card ≤ M n :=
        (Finset.card_image_le).trans (by simp)
      have hsub : Finset.univ \ S_hit ⊆
          Finset.univ.filter fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ x, fun heq ↦ hx.2 ?_⟩
        rw [heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hcard_diff : 2 ^ n - M n ≤ (Finset.univ \ S_hit).card := by
        have h1 : (Finset.univ : Finset (Fin n → Fin 2)).card - S_hit.card ≤
            (Finset.univ \ S_hit).card := Finset.le_card_sdiff S_hit Finset.univ
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
        omega
      exact hcard_diff.trans (Finset.card_le_card hsub)
    have herr_lower : ∀ n : ℕ, 1 - (M n : ℝ) * ((1 / 2 : ℝ) ^ n) ≤
        ∑ w : Fin n → Fin 2 × Fin 2,
          if (fun i : Fin n ↦ (w i).1) ≠ (C n).reconstruct (fun i : Fin n ↦ (w i).2) then
            (iidProdLaw n p₀ w).toReal
          else 0 := by
      intro n
      let e : (Fin n → Fin 2 × Fin 2) ≃ (Fin n → Fin 2) × (Fin n → Fin 2) := {
        toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
        invFun := fun uv i ↦ (uv.1 i, uv.2 i)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp e.symm]
      have hdiag : ∀ x : Fin n → Fin 2,
          (iidProdLaw n p₀ (e.symm (x, x))).toReal = ((1 / 2 : ℝ) ^ n) := by
        intro x
        rw [toReal_iidProdLaw_apply]
        have hterm : ∀ i : Fin n, (p₀ (e.symm (x, x) i)).toReal = 1 / 2 := by
          intro i
          dsimp only [e, p₀]
          rw [toReal_bscJointPMF_apply]
          simp
        simp [hterm, Finset.prod_const, Finset.card_univ]
      have hsub_sum :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x),
            ((1 / 2 : ℝ) ^ n) ≤
          ∑ uv : (Fin n → Fin 2) × (Fin n → Fin 2),
            if uv.1 ≠ (C n).reconstruct uv.2 then (iidProdLaw n p₀ (e.symm uv)).toReal
            else 0 := by
        calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x),
              ((1 / 2 : ℝ) ^ n)
            = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x),
                if (x, x).1 ≠ (C n).reconstruct (x, x).2 then
                  (iidProdLaw n p₀ (e.symm (x, x))).toReal
                else 0 := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [Finset.mem_filter] at hx
              split_ifs with hne
              · exact (hdiag x).symm
              · exact absurd hx.2 hne
          _ = ∑ uv ∈ (Finset.univ.filter (fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x)).image
                (fun x ↦ (x, x)),
                if uv.1 ≠ (C n).reconstruct uv.2 then
                  (iidProdLaw n p₀ (e.symm uv)).toReal
                else 0 := by
              rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
          _ ≤ ∑ uv : (Fin n → Fin 2) × (Fin n → Fin 2),
                if uv.1 ≠ (C n).reconstruct uv.2 then
                  (iidProdLaw n p₀ (e.symm uv)).toReal
                else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun uv _ _ ↦ ?_
              split_ifs
              · exact ENNReal.toReal_nonneg
              · exact le_rfl
      rw [Finset.sum_const, nsmul_eq_mul] at hsub_sum
      have hcard_real : (2 : ℝ) ^ n - (M n : ℝ) ≤
          ((Finset.univ.filter fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x).card : ℝ) := by
        have h := hblock_card n
        by_cases hle : M n ≤ 2 ^ n
        · have hcast : ((2 ^ n - M n : ℕ) : ℝ) ≤
              ((Finset.univ.filter fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x).card : ℝ) := by
            exact_mod_cast h
          rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat] at hcast
          exact hcast
        · push Not at hle
          have hlt : (2 : ℝ) ^ n < (M n : ℝ) := by exact_mod_cast hle
          linarith [Nat.cast_nonneg
            (α := ℝ) (Finset.univ.filter fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x).card]
      have hmul_le : ((2 : ℝ) ^ n - (M n : ℝ)) * ((1 / 2 : ℝ) ^ n) ≤
          ((Finset.univ.filter fun x : Fin n → Fin 2 ↦ x ≠ (C n).reconstruct x).card : ℝ) *
            ((1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hcard_real (by positivity)
      have hsimp : ((2 : ℝ) ^ n - (M n : ℝ)) * ((1 / 2 : ℝ) ^ n) =
          1 - (M n : ℝ) * ((1 / 2 : ℝ) ^ n) := by
        rw [sub_mul, ← mul_pow]
        norm_num
      change _ ≤ ∑ uv : (Fin n → Fin 2) × (Fin n → Fin 2),
        if uv.1 ≠ (C n).reconstruct uv.2 then (iidProdLaw n p₀ (e.symm uv)).toReal else 0
      linarith [hsub_sum, hmul_le, hsimp]
    have hev : ∀ᶠ n : ℕ in atTop,
        Real.log (1 / 2) / (n : ℝ) + Real.log 2 ≤ Real.log (M n : ℝ) / (n : ℝ) := by
      have hev_err : ∀ᶠ n : ℕ in atTop,
          (∑ w : Fin n → Fin 2 × Fin 2,
            if (fun i : Fin n ↦ (w i).1) ≠ (C n).reconstruct (fun i : Fin n ↦ (w i).2) then
              (iidProdLaw n p₀ w).toReal
            else 0) < 1 / 2 :=
        (tendsto_order.mp herr).2 (1 / 2) (by norm_num)
      filter_upwards [hev_err, eventually_ge_atTop 1] with n hn_err hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hM_ge1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hM_pos n hn1
      have hM_pos_real : (0 : ℝ) < (M n : ℝ) := by linarith
      have hhalf_le : 1 / 2 ≤ (M n : ℝ) * ((1 / 2 : ℝ) ^ n) := by linarith [herr_lower n]
      have hlog_le := Real.log_le_log (by norm_num) hhalf_le
      rw [Real.log_mul hM_pos_real.ne' (by positivity), Real.log_pow,
        one_div, Real.log_inv] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hn_pos.le
      rw [add_div, mul_div_assoc, mul_div_cancel₀ (-Real.log 2) hn_pos.ne'] at hdiv
      have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hlog_half]
      linarith
    have hlim_half : Tendsto (fun n : ℕ ↦ Real.log (1 / 2) / (n : ℝ) + Real.log 2)
        atTop (nhds (Real.log 2)) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.log (1 / 2) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h0.add tendsto_const_nhds
    have hlim_ereal : ((Real.log 2 : ℝ) : EReal) ≤
        Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop := by
      rw [← (EReal.tendsto_coe.mpr hlim_half).limsup_eq]
      exact Filter.limsup_le_limsup (hev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn)
    exact EReal.coe_le_coe_iff.mp (hlim_ereal.trans hrate)
  · rw [← fSepIndirectRDF_id_eq p₀ hammingDist2_nonneg (1 / 4)]
    have hthm := thm_closed_form_binary_hamming_berger le_rfl (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    have harg : ((1 / 4 : ℝ) - 0) / (1 - 2 * (0 : ℝ)) = 1 / 4 := by norm_num
    rw [harg, ← EReal.coe_sub,
      max_eq_right (EReal.coe_nonneg.mpr (sub_nonneg.mpr Real.binEntropy_le_log_two))] at hthm
    exact hthm
  · rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have hbin_pos : 0 < Real.binEntropy (1 / 4) :=
      Real.binEntropy_pos (by norm_num) (by norm_num)
    linarith

/-- **Counterexample 2 (`README.md#formalization-notes`, Corollary 2 boundary `s = 0`)**: for
`X = Z ~ Bernoulli(1/2)`
(`bscJointPMF 0`), `f = id`, Hamming distortion, and `D = 1 / 2` (`f(D) = D_max`),
`ℐ_{f, d}(1/2) = 0`, and for the symmetric marginal `q^* = Bernoulli(1/2)` there is no `s < 0`
satisfying the Corollary 2 Eq. (23) formula
`s f(D) - ∑_z p(z) log(∑_y q^*(y) e^{s \tilde{d}(z, y)}) = 0`. -/
theorem counterexample_cor2_boundary_s_zero :
    let p₀ := bscJointPMF 0 le_rfl zero_le_one
    let qstar := PMF.uniformFintype (Fin 2)
    fSepIndirectRDF p₀ id hammingDist2 (1 / 2) = (0 : EReal) ∧
      ∀ s : ℝ, s < 0 →
        s * id (1 / 2) - ∑ z : Fin 2, ((p₀.map Prod.snd) z).toReal *
          Real.log (∑ y' : Fin 2, (qstar y').toReal *
            Real.exp (s * tildeDist p₀ id hammingDist2 z y')) ≠ 0 := by
  intro p₀ qstar
  refine ⟨?_, ?_⟩
  · have hthm := thm_closed_form_binary_hamming_berger le_rfl (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    have harg : ((1 / 2 : ℝ) - 0) / (1 - 2 * (0 : ℝ)) = 1 / 2 := by norm_num
    rw [harg, ← EReal.coe_sub, binEntropy_one_half, sub_self, EReal.coe_zero, max_self] at hthm
    exact hthm
  · intro s hs_neg
    have hmarg : ∀ z : Fin 2, ((p₀.map Prod.snd) z).toReal = 1 / 2 := fun z ↦ by
      dsimp only [p₀]
      rw [map_snd_bscJointPMF]
      simp [PMF.uniformFintype_apply]
    have hq : ∀ y : Fin 2, (qstar y).toReal = 1 / 2 := fun _ ↦ by
      simp [qstar, PMF.uniformFintype_apply]
    have hdt : ∀ z y : Fin 2, tildeDist p₀ id hammingDist2 z y = if z = y then 0 else 1 := by
      intro z y
      dsimp only [p₀]
      rw [tildeDist_bscJointPMF]
      simp [id_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, id_eq, hmarg, hq, hdt, ↓reduceIte, zero_ne_one, one_ne_zero,
      mul_zero, mul_one, Real.exp_zero]
    have hsum_eq : (1 / 2 : ℝ) + (1 / 2) * Real.exp s = (1 + Real.exp s) / 2 := by ring
    have hsum_eq' : (1 / 2 : ℝ) * Real.exp s + (1 / 2) = (1 + Real.exp s) / 2 := by ring
    rw [hsum_eq, hsum_eq']
    have hexp_half_lt : Real.exp (s / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_sq : Real.exp s = (Real.exp (s / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_lt_avg : Real.exp (s / 2) < (1 + Real.exp s) / 2 := by
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_half_lt.ne')]
    have hlog_gt : s / 2 < Real.log ((1 + Real.exp s) / 2) := by
      rw [← Real.log_exp (s / 2)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt_avg
    linarith

end

end Papers.arxiv_2305_10549
