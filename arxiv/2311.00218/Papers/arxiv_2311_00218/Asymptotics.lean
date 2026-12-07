module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Li, Chao Zhang, "On the solutions
   of nonlocal 1-Laplacian equation with $L^1$-data", arXiv:2311.00218v1,
   https://arxiv.org/abs/2311.00218, DOI: https://doi.org/10.3934/dcds.2023148. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CriticalFractionalEmbedding
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Papers.arxiv_2311_00218.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Asymptotic Estimates and Uniform `L^q` Flux Bounds as `p → 1⁺`

Lorentz `L^{N(p-1)/(N-sp),∞}(Ω)` regularity, `interactionStrip Ω` difference-quotient tail
estimates, uniform constants on `(1, p₀]` (`s * p₀ < N`), and uniform `L^q` bounds
(`1 ≤ q < N / (N - s)`) for `fracFlux p s u` and `powerFlux p ∘ u` under standard Lean axioms.

* **Main declarations**: `powerFlux`, `fracFlux` (with `*_def`, `@[simp, grind =] *_apply`,
  measurability, `fracFlux_swap`, `abs_fracFlux`, `abs_powerFlux`), `pro_3_2_levelSet_le`,
  `pro_3_2_lorentz_sol`, `pro_3_2_strip_tail`, `rem_3_3_uniform_bounds`,
  `uniform_eLpNorm_fracFlux_le`, `uniform_eLpNorm_powerFlux_le`, `rem_3_4_powerFlux_bdd`.
* **Source (`main.tex`, `arXiv:2311.00218v1`)**: Section 3 Proposition 3.3 (lines 423–507),
  Remark 3.4 (lines 508–511), and Theorem 3.5 proof & Remark 3.6 (lines 604–641).
* **Source notes**: (`main.tex:437–441, 468–473`) the strip tail holds on `interactionStrip Ω`
  (`pro_3_2_strip_tail`), not all of `ℝ^N × ℝ^N`; (`main.tex:508–511`) the uniform bound on
  `(1, 2)` requires `s * p < N` (failing for `N = 1`, `s ∈ (1/2, 1)`); (`main.tex:639–641`)
  uniform `L^q(Ω)` bounds apply to `{|u_p|^{p-2} u_p}` (`rem_3_4_powerFlux_bdd`), not `{u_p}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_00218

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Flux Helper Definitions (`powerFlux`, `fracFlux`) -/

section FluxHelpers

/-- Pointwise `(p - 1)`-power flux `t ↦ |t| ^ (p - 2) * t`. -/
def powerFlux (p t : ℝ) : ℝ := |t| ^ (p - 2) * t

/-- Definitional unfolding of `powerFlux`. -/
theorem powerFlux_def : powerFlux = fun p t : ℝ ↦ |t| ^ (p - 2) * t := by rfl

/-- Pointwise evaluation of `powerFlux`. -/
@[simp, grind =]
theorem powerFlux_apply (p t : ℝ) : powerFlux p t = |t| ^ (p - 2) * t := by rfl

/-- `powerFlux p 0 = 0` for all `p : ℝ`. -/
theorem powerFlux_zero_right (p : ℝ) : powerFlux p 0 = 0 := by simp [powerFlux_apply]

/-- Odd symmetry of `powerFlux`: `powerFlux p (-t) = -powerFlux p t`. -/
theorem powerFlux_neg (p t : ℝ) : powerFlux p (-t) = -powerFlux p t := by
  simp [powerFlux_apply, abs_neg, mul_neg]

/-- Norm identity `|powerFlux p t| = |t| ^ (p - 1)` for `1 < p`. -/
theorem abs_powerFlux {p : ℝ} (hp : 1 < p) (t : ℝ) : |powerFlux p t| = |t| ^ (p - 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [powerFlux_apply, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [powerFlux_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
      ← Real.rpow_add_one (abs_ne_zero.mpr ht)]; congr 1; ring

/-- On nonnegative `0 ≤ t`, `powerFlux p t = t ^ (p - 1)` when `1 < p`. -/
theorem powerFlux_of_nonneg {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) :
    powerFlux p t = t ^ (p - 1) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [powerFlux_apply, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [powerFlux_apply, abs_of_nonneg ht, ← Real.rpow_add_one hpos.ne']; congr 1; ring

/-- Measurability of `powerFlux p`. -/
theorem measurable_powerFlux (p : ℝ) : Measurable (powerFlux p) := by
  rw [powerFlux_def]; fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fractional `(p - 1)`-power flux
`(u z.1 - u z.2) |u z.1 - u z.2|^{p-2} / ‖z.1 - z.2‖^{(N/p + s)(p - 1)}`. -/
def fracFlux (p s : ℝ) (u : E → ℝ) (z : E × E) : ℝ :=
  |u z.1 - u z.2| ^ (p - 2) * (u z.1 - u z.2) /
    ‖z.1 - z.2‖ ^ (((Module.finrank ℝ E : ℝ) / p + s) * (p - 1))

/-- Definitional unfolding of `fracFlux`. -/
theorem fracFlux_def (p s : ℝ) (u : E → ℝ) (z : E × E) :
    fracFlux p s u z = |u z.1 - u z.2| ^ (p - 2) * (u z.1 - u z.2) /
      ‖z.1 - z.2‖ ^ (((Module.finrank ℝ E : ℝ) / p + s) * (p - 1)) := by rfl

/-- Pointwise evaluation of `fracFlux` on ordered pairs. -/
@[simp, grind =]
theorem fracFlux_apply (p s : ℝ) (u : E → ℝ) (x y : E) :
    fracFlux p s u (x, y) = |u x - u y| ^ (p - 2) * (u x - u y) /
      ‖x - y‖ ^ (((Module.finrank ℝ E : ℝ) / p + s) * (p - 1)) := by rfl

/-- Antisymmetry of `fracFlux` under coordinate swap. -/
theorem fracFlux_swap (p s : ℝ) (u : E → ℝ) (z : E × E) :
    fracFlux p s u z.swap = -fracFlux p s u z := by
  simp only [fracFlux_def, Prod.fst_swap, Prod.snd_swap, norm_sub_rev,
    ← neg_sub (u z.1) (u z.2), abs_neg, mul_neg, neg_div]

/-- Absolute value identity for `fracFlux` when `1 < p`. -/
theorem abs_fracFlux {p : ℝ} (hp : 1 < p) (s : ℝ) (u : E → ℝ) (z : E × E) :
    |fracFlux p s u z| =
      (|u z.1 - u z.2| / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s)) ^ (p - 1) := by
  rw [fracFlux_def, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    show |(|u z.1 - u z.2| ^ (p - 2) * (u z.1 - u z.2))| = |u z.1 - u z.2| ^ (p - 1) by
      simpa only [powerFlux_apply] using abs_powerFlux hp (u z.1 - u z.2),
    Real.rpow_mul (norm_nonneg _), Real.div_rpow (abs_nonneg _) (by positivity)]

/-- Exterior simplification of `fracFlux` on `E × (interactionNbr Ω)ᶜ` when `u = 0` on `Ωᶜ`. -/
theorem fracFlux_of_notMem_interactionNbr (p s : ℝ) {Ω : Set E} {u : E → ℝ}
    (hu : ∀ y ∈ Ωᶜ, u y = 0) (x : E) {y : E} (hy : y ∉ interactionNbr Ω) :
    fracFlux p s u (x, y) =
      powerFlux p (u x) / ‖x - y‖ ^ (((Module.finrank ℝ E : ℝ) / p + s) * (p - 1)) := by
  simp [fracFlux_apply, powerFlux_apply, hu y (fun h ↦ hy (subset_interactionNbr Ω h))]

private lemma fracFlux_eq_div (p s : ℝ) (u : E → ℝ) :
    fracFlux p s u = (fun z ↦ powerFlux p (u z.1 - u z.2)) /
      fun z ↦ ‖z.1 - z.2‖ ^ (((Module.finrank ℝ E : ℝ) / p + s) * (p - 1)) := by
  ext z; simp [fracFlux_def, powerFlux_apply]

/-- Measurability of `fracFlux p s u` when `u` is measurable. -/
theorem measurable_fracFlux [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p s : ℝ) {u : E → ℝ} (hu : Measurable u) : Measurable (fracFlux p s u) := by
  rw [fracFlux_eq_div]
  exact ((measurable_powerFlux p).comp ((hu.comp measurable_fst).sub
    (hu.comp measurable_snd))).div
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)

end FluxHelpers

section FluxMeasureHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A.e.-measurability of `fracFlux p s u` with respect to `volume.prod volume`. -/
theorem aemeasurable_fracFlux (p s : ℝ) {u : E → ℝ} (hu : AEMeasurable u volume) :
    AEMeasurable (fracFlux p s u) (volume.prod volume) := by
  rw [fracFlux_eq_div]
  exact ((measurable_powerFlux p).comp_aemeasurable
    ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).div
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _).aemeasurable

/-- `volume`-a.e. congruence implies `volume.prod volume`-a.e. congruence of `fracFlux`. -/
theorem fracFlux_congr_ae (p s : ℝ) {u v : E → ℝ} (h : u =ᵐ[volume] v) :
    fracFlux p s u =ᵐ[volume.prod volume] fracFlux p s v := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst).ae_eq_comp h,
    (Measure.quasiMeasurePreserving_snd).ae_eq_comp h] with z hz1 hz2
  simp only [fracFlux_def, Function.comp_apply] at hz1 hz2 ⊢; rw [hz1, hz2]

private lemma set_ofReal_lt_enorm_eq {α : Type*} (g : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    {x | ENNReal.ofReal t < ‖g x‖ₑ} = {x | t < |g x|} := by
  ext x; simp only [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, ← not_le,
    ENNReal.ofReal_le_ofReal_iff ht]

private lemma measure_levelSet_eq_mk {Ω : Set E} {u v : E → ℝ} (h : u =ᵐ[volume] v) (k : ℝ) :
    volume {x ∈ Ω | k < |u x|} = volume {x ∈ Ω | k < |v x|} :=
  measure_congr (h.mono fun _ hx ↦ by simp only [mem_ofPred_eq, hx])

private lemma measure_stripSet_eq_mk {Ω : Set E} {u v : E → ℝ} (h : u =ᵐ[volume] v) (α c : ℝ) :
    (volume.prod volume) {z ∈ interactionStrip Ω | c < |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ α} =
      (volume.prod volume)
        {z ∈ interactionStrip Ω | c < |v z.1 - v z.2| / ‖z.1 - z.2‖ ^ α} := by
  refine measure_congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst).ae_eq_comp h,
    (Measure.quasiMeasurePreserving_snd).ae_eq_comp h] with z hz1 hz2
  simp only [Function.comp_apply] at hz1 hz2; simp only [hz1, hz2]

end FluxMeasureHelpers

/-! ### 2. Proposition 3.3 Part 1: Level-Set Decay and Lorentz `L^{p,∞}` Regularity -/

section Prop32Part1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 3.3 (Level-set tail on `Ω`)** (`main.tex:444–455`):
for a renormalized solution `u` to `(-Δ)_p^s u = f` (`0 ≤ f ∈ L¹(Ω)`, `s * p < N`, `1 < p`)
and every `k > 0`,
`volume {x ∈ Ω | k < |u x|} ≤ C_S^{p^*} M^{N / (N - s p)} k^{N (1 - p) / (N - s p)}`. -/
theorem pro_3_2_levelSet_le [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω)
    (hb : Bornology.IsBounded Ω) {f u : E → ℝ} (hf : IntegrableOn f Ω volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u)
    {k : ℝ} (hk : 0 < k) :
    volume {x ∈ Ω | k < |u x|} ≤
      ENNReal.ofReal
        (fracSobolevConst (Module.finrank ℝ E) p s ^
            fracSobolevCritExp (Module.finrank ℝ E) p s *
          (∫ x in Ω, f x ∂volume) ^
            ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s * p)) *
          k ^ ((Module.finrank ℝ E : ℝ) * (1 - p) / ((Module.finrank ℝ E : ℝ) - s * p))) := by
  set N : ℕ := Module.finrank ℝ E
  set M : ℝ := ∫ x in Ω, f x ∂volume
  set pStar : ℝ := fracSobolevCritExp N p s
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hN_pos : 0 < N := Module.finrank_pos (R := ℝ) (M := E)
  have hpStar_pos : 0 < pStar := fracSobolevCritExp_pos hp_pos hs0 hsp
  let u' : E → ℝ := hu.aemeasurable.mk u
  have hu'_m : Measurable u' := hu.aemeasurable.measurable_mk
  have hu_ae : u =ᵐ[volume] u' := hu.aemeasurable.ae_eq_mk
  let uT : E → ℝ := fun x ↦ PDE.symmTrunc k (u x)
  have huT : MemWspZero p s Ω uT := hu.memWspZero_symmTrunc hk
  have huT_m : AEMeasurable uT volume :=
    (PDE.continuous_symmTrunc k).measurable.comp_aemeasurable hu.aemeasurable
  have hsem_pow : gagliardoSeminorm p s Set.univ uT ^ pStar ≤
      (k * M) ^ ((N : ℝ) / ((N : ℝ) - s * p)) := by
    rw [show pStar = p * ((N : ℝ) / ((N : ℝ) - s * p)) by
        dsimp only [pStar]; rw [fracSobolevCritExp_apply]; ring,
      Real.rpow_mul (gagliardoSeminorm_nonneg p s Set.univ uT)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (gagliardoSeminorm_nonneg p s Set.univ uT) p)
      (lem_2_4_symmTrunc_energy hp hs0 hs1 hΩ hb hf hf_nn hu hk)
      (div_nonneg (Nat.cast_nonneg N) (sub_pos.mpr hsp).le)
  have hint_crit : IntegrableOn (fun x ↦ |uT x| ^ pStar) Ω volume := by
    have h0 := (memLp_critExp_of_memWspZero hp.le hs0 hsp huT).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hpStar_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hpStar_pos.le] at h0
    exact (by simpa only [Real.norm_eq_abs] using h0 :
      Integrable (fun x ↦ |uT x| ^ pStar) volume).integrableOn
  have hae_sub : {x ∈ Ω | k < |u' x|} ≤ᵐ[volume.restrict Ω]
      {x | ENNReal.ofReal (k ^ pStar) ≤ ENNReal.ofReal (|uT x| ^ pStar)} := by
    filter_upwards [ae_restrict_of_ae hu_ae] with x hx ⟨_, hkx⟩
    have htr : |uT x| = k := by
      rw [← hx] at hkx
      dsimp only [uT]
      rcases le_or_gt 0 (u x) with h0 | h0
      · rw [abs_of_nonneg h0] at hkx
        rw [PDE.symmTrunc_of_le hk.le hkx.le, abs_of_nonneg hk.le]
      · rw [abs_of_neg h0] at hkx
        rw [PDE.symmTrunc_of_le_neg hk.le (by linarith), abs_neg, abs_of_nonneg hk.le]
    simp [htr]
  have hA : MeasurableSet {x ∈ Ω | k < |u' x|} := hΩ.measurableSet.inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hu'_m))
  have hF_m : AEMeasurable (fun x ↦ ENNReal.ofReal (|uT x| ^ pStar)) (volume.restrict Ω) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable huT_m).pow_const pStar)).restrict
  have hcomb : ENNReal.ofReal (k ^ pStar) * volume {x ∈ Ω | k < |u x|} ≤ ENNReal.ofReal
      (fracSobolevConst N p s ^ pStar * (k * M) ^ ((N : ℝ) / ((N : ℝ) - s * p))) := by
    rw [measure_levelSet_eq_mk hu_ae k,
      show volume {x ∈ Ω | k < |u' x|} = (volume.restrict Ω) {x ∈ Ω | k < |u' x|} by
        rw [Measure.restrict_apply hA, inter_eq_left.mpr (sep_subset _ _)]]
    refine (mul_le_mul_right (measure_mono_ae hae_sub) _).trans
      ((mul_meas_ge_le_lintegral₀ hF_m _).trans ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_crit
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) pStar)]
    exact ENNReal.ofReal_le_ofReal ((integral_abs_critExp_le_gagliardoSeminorm_rpow_of_memWspZero
      hp.le hs0 hsp huT).trans (mul_le_mul_of_nonneg_left hsem_pow
        (Real.rpow_nonneg (fracSobolevConst_pos hN_pos hp_pos hs0).le pStar)))
  change volume {x ∈ Ω | k < |u x|} ≤ ENNReal.ofReal (fracSobolevConst N p s ^ pStar *
    M ^ ((N : ℝ) / ((N : ℝ) - s * p)) * k ^ ((N : ℝ) * (1 - p) / ((N : ℝ) - s * p)))
  rw [show fracSobolevConst N p s ^ pStar * M ^ ((N : ℝ) / ((N : ℝ) - s * p)) *
      k ^ ((N : ℝ) * (1 - p) / ((N : ℝ) - s * p)) =
      fracSobolevConst N p s ^ pStar * (k * M) ^ ((N : ℝ) / ((N : ℝ) - s * p)) / k ^ pStar by
    rw [Real.mul_rpow hk.le (integral_nonneg_of_ae hf_nn),
      ← show (N : ℝ) / ((N : ℝ) - s * p) - pStar = (N : ℝ) * (1 - p) / ((N : ℝ) - s * p) by
        dsimp only [pStar]; rw [fracSobolevCritExp_apply]; ring, Real.rpow_sub hk]; ring,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hk pStar),
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos hk pStar)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hcomb

/-- **Proposition 3.3 (Part 1, Lorentz regularity)** (`main.tex:433, 456–458`):
a renormalized solution `u` to `(-Δ)_p^s u = f` (`0 ≤ f ∈ L¹(Ω)`, `1 < p`, `s * p < N`)
belongs to the weak Lebesgue space `L^{N(p-1)/(N-sp), ∞}(Ω)`. -/
theorem pro_3_2_lorentz_sol [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω)
    (hb : Bornology.IsBounded Ω) {f u : E → ℝ} (hf : IntegrableOn f Ω volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) :
    MemLorentz u
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * (p - 1) / ((Module.finrank ℝ E : ℝ) - s * p)))
      ∞ (volume.restrict Ω) := by
  set N : ℕ := Module.finrank ℝ E
  set qL : ℝ := (N : ℝ) * (p - 1) / ((N : ℝ) - s * p)
  set C₁ : ℝ := fracSobolevConst N p s ^ fracSobolevCritExp N p s *
    (∫ x in Ω, f x ∂volume) ^ ((N : ℝ) / ((N : ℝ) - s * p))
  have hN_pos : 0 < N := Module.finrank_pos (R := ℝ) (M := E)
  have hqL_pos : 0 < qL :=
    div_pos (mul_pos (Nat.cast_pos.mpr hN_pos) (sub_pos.mpr hp)) (sub_pos.mpr hsp)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg
    (Real.rpow_nonneg (fracSobolevConst_pos hN_pos (zero_lt_one.trans hp) hs0).le _)
    (Real.rpow_nonneg (integral_nonneg_of_ae hf_nn) _)
  let u' : E → ℝ := hu.aemeasurable.mk u
  have hu'_m : Measurable u' := hu.aemeasurable.measurable_mk
  have hnorm_lt : eLorentzNorm u' (ENNReal.ofReal qL) ∞ (volume.restrict Ω) < ∞ := by
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt u' (ENNReal.ofReal_pos.mpr hqL_pos).ne'
      ENNReal.ofReal_ne_top (volume.restrict Ω)]
    refine lt_of_le_of_lt (iSup₂_le fun t (ht0 : 0 < t) ↦ ?_)
      (ENNReal.ofReal_lt_top (r := C₁ ^ qL⁻¹))
    have hm : MeasurableSet {x : E | t < |u' x|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hu'_m)
    have hsub : (volume.restrict Ω) {x : E | ENNReal.ofReal t < ‖u' x‖ₑ} ≤
        ENNReal.ofReal (C₁ * t ^ (-qL)) := by
      rw [set_ofReal_lt_enorm_eq u' ht0.le, Measure.restrict_apply hm, inter_comm,
        show Ω ∩ {x : E | t < |u' x|} = {x ∈ Ω | t < |u' x|} from rfl,
        ← measure_levelSet_eq_mk hu.aemeasurable.ae_eq_mk t,
        show -qL = (N : ℝ) * (1 - p) / ((N : ℝ) - s * p) by dsimp only [qL]; ring]
      exact pro_3_2_levelSet_le hp hs0 hs1 hsp hΩ hb hf hf_nn hu ht0
    have hpow := ENNReal.rpow_le_rpow hsub (inv_nonneg.mpr hqL_pos.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁_nn (Real.rpow_pos_of_pos ht0 _).le)
      (inv_nonneg.mpr hqL_pos.le)] at hpow
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hqL_pos.le]
    refine (mul_le_mul_right hpow _).trans_eq ?_
    rw [← ENNReal.ofReal_mul ht0.le, Real.mul_rpow hC₁_nn (Real.rpow_pos_of_pos ht0 _).le,
      ← Real.rpow_mul ht0.le, neg_mul, mul_inv_cancel₀ hqL_pos.ne', Real.rpow_neg_one,
      mul_left_comm, mul_inv_cancel₀ ht0.ne', mul_one]
  exact (memLorentz_iff.mpr ⟨hu'_m.aestronglyMeasurable, hnorm_lt⟩).congr_ae
    (ae_restrict_of_ae hu.aemeasurable.ae_eq_mk.symm)

end Prop32Part1

/-! ### 3. Repaired Proposition 3.3 Part 2 and Remark 3.4 Uniform Bounds -/

section Prop32Part2AndRem33

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Repaired Proposition 3.3 (Part 2, interaction strip tail)**
(`main.tex:437–441, 460–506`): for a renormalized solution `u` to `(-Δ)_p^s u = f`
(`0 ≤ f ∈ L¹(Ω)`, `1 < p`, `s * p < N`) and every `h > 0`, the interaction-strip tail satisfies
`(volume.prod volume) {z ∈ interactionStrip Ω | h < |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ (N / p + s)}
  ≤ ENNReal.ofReal ((1 + 2 * volume.real (interactionNbr Ω) * C_S ^ p^*) *
      M ^ (N / (N - s)) * h ^ (N * (1 - p) / (N - s)))`. -/
theorem pro_3_2_strip_tail [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω)
    (hb : Bornology.IsBounded Ω) {f u : E → ℝ} (hf : IntegrableOn f Ω volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u)
    {h : ℝ} (hh : 0 < h) :
    (volume.prod volume)
        {z ∈ interactionStrip Ω |
          h < |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s)} ≤
      ENNReal.ofReal
        ((1 + 2 * volume.real (interactionNbr Ω) *
            fracSobolevConst (Module.finrank ℝ E) p s ^
              fracSobolevCritExp (Module.finrank ℝ E) p s) *
          (∫ x in Ω, f x ∂volume) ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s)) *
          h ^ ((Module.finrank ℝ E : ℝ) * (1 - p) / ((Module.finrank ℝ E : ℝ) - s))) := by
  set N : ℕ := Module.finrank ℝ E
  set M : ℝ := ∫ x in Ω, f x ∂volume
  set C_S : ℝ := fracSobolevConst N p s
  set pStar : ℝ := fracSobolevCritExp N p s
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hN_pos : 0 < N := Module.finrank_pos (R := ℝ) (M := E)
  have hN_sub_pos : 0 < (N : ℝ) - s :=
    sub_pos.mpr (hs1.trans_le (by exact_mod_cast hN_pos))
  have hN_sub_sp_pos : 0 < (N : ℝ) - s * p := sub_pos.mpr hsp
  rcases (integral_nonneg_of_ae hf_nn).eq_or_lt with hM0 | hM_pos
  · have hae_Ω : volume {x ∈ Ω | 0 < |u x|} = 0 := by
      rw [show {x ∈ Ω | 0 < |u x|} = ⋃ n : ℕ, {x ∈ Ω | ((n : ℝ) + 1)⁻¹ < |u x|} by
        ext x; simp only [mem_ofPred_eq, mem_iUnion]
        exact ⟨fun ⟨hx, hux⟩ ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hux
          ⟨n, hx, by simpa using hn⟩, fun ⟨n, hx, hn⟩ ↦ ⟨hx, lt_trans (by positivity) hn⟩⟩]
      refine measure_iUnion_null fun n ↦ le_antisymm ?_ bot_le
      have hk := pro_3_2_levelSet_le hp hs0 hs1 hsp hΩ hb hf hf_nn hu
        (k := ((n : ℝ) + 1)⁻¹) (by positivity)
      rwa [show (∫ x in Ω, f x ∂volume) = 0 from hM0.symm,
        Real.zero_rpow (div_pos (Nat.cast_pos.mpr hN_pos) hN_sub_sp_pos).ne',
        mul_zero, zero_mul, ENNReal.ofReal_zero] at hk
    have hu_ae0 : u =ᵐ[volume] 0 := by
      have hae1 : ∀ᵐ x ∂volume, x ∈ Ω → u x = 0 := ae_iff.mpr <| measure_mono_null
        (fun _ hx ↦ by simp only [mem_ofPred_eq, not_imp, ← abs_pos] at hx ⊢; exact hx) hae_Ω
      filter_upwards [hae1, ae_imp_of_ae_restrict hu.ae_eq_zero_compl] with x h1 h2
      exact (Classical.em (x ∈ Ω)).elim h1 h2
    rw [measure_stripSet_eq_mk hu_ae0 ((N : ℝ) / p + s) h]; simp [hh.not_gt]
  let u' : E → ℝ := hu.aemeasurable.mk u
  have hu'_m : Measurable u' := hu.aemeasurable.measurable_mk
  have hu_ae : u =ᵐ[volume] u' := hu.aemeasurable.ae_eq_mk
  have hu'_compl : ∀ᵐ x ∂volume.restrict Ωᶜ, u' x = 0 :=
    (ae_restrict_of_ae hu_ae).mp (hu.ae_eq_zero_compl.mono fun _ h2 h1 ↦ h1.symm.trans h2)
  set k : ℝ := h ^ (((N : ℝ) - s * p) / ((N : ℝ) - s)) * M ^ (s / ((N : ℝ) - s))
  have hk : 0 < k := mul_pos (Real.rpow_pos_of_pos hh _) (Real.rpow_pos_of_pos hM_pos _)
  let S' : Set (E × E) :=
    {z ∈ interactionStrip Ω | h < |u' z.1 - u' z.2| / ‖z.1 - z.2‖ ^ ((N : ℝ) / p + s)}
  let S_hi : Set (E × E) := {z ∈ S' | k < max |u' z.1| |u' z.2|}
  let S_lo : Set (E × E) := {z ∈ S' | max |u' z.1| |u' z.2| ≤ k}
  have hS_sub : S' ⊆ S_hi ∪ S_lo := fun z hz ↦ (lt_or_ge k (max |u' z.1| |u' z.2|)).elim
    (fun hlt ↦ Or.inl ⟨hz, hlt⟩) fun hle ↦ Or.inr ⟨hz, hle⟩
  have hS_hi_bound : (volume.prod volume) S_hi ≤
      ENNReal.ofReal (2 * volume.real (interactionNbr Ω) * C_S ^ pStar *
        M ^ ((N : ℝ) / ((N : ℝ) - s)) * h ^ ((N : ℝ) * (1 - p) / ((N : ℝ) - s))) := by
    have hae_sub : ∀ᵐ z ∂(volume.prod volume), z ∈ S_hi →
        z ∈ ({x ∈ Ω | k < |u' x|} ×ˢ interactionNbr Ω) ∪
          (interactionNbr Ω ×ˢ {y ∈ Ω | k < |u' y|}) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst).ae (ae_imp_of_ae_restrict hu'_compl),
        (Measure.quasiMeasurePreserving_snd).ae (ae_imp_of_ae_restrict hu'_compl)]
        with z hz1 hz2 ⟨⟨hzA, _⟩, hmax⟩
      rw [mem_interactionStrip] at hzA
      have hz1N := hzA.elim (fun h1 ↦ subset_interactionNbr Ω h1.1) fun h1 ↦ h1.1
      have hz2N := hzA.elim (fun h2 ↦ h2.2) fun h2 ↦ subset_interactionNbr Ω h2.2
      exact (lt_max_iff.mp hmax).elim
        (fun h1 ↦ Or.inl ⟨⟨by_contra fun hx ↦ hk.not_gt (by simpa [hz1 hx] using h1), h1⟩, hz2N⟩)
        (fun h2 ↦ Or.inr ⟨hz1N, ⟨by_contra fun hy ↦ hk.not_gt (by simpa [hz2 hy] using h2), h2⟩⟩)
    have hlev : volume {x ∈ Ω | k < |u' x|} ≤ ENNReal.ofReal (C_S ^ pStar *
        M ^ ((N : ℝ) / ((N : ℝ) - s * p)) * k ^ ((N : ℝ) * (1 - p) / ((N : ℝ) - s * p))) := by
      rw [← measure_levelSet_eq_mk hu_ae k]
      exact pro_3_2_levelSet_le hp hs0 hs1 hsp hΩ hb hf hf_nn hu hk
    refine ((measure_mono_ae hae_sub).trans (measure_union_le _ _)).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod, mul_comm (volume {x ∈ Ω | k < |u' x|}), ← two_mul,
      show volume (interactionNbr Ω) =
          ENNReal.ofReal (volume.real (interactionNbr Ω)) by
        rw [measureReal_def,
          ENNReal.ofReal_toReal (isBounded_interactionNbr hb).measure_lt_top.ne]]
    refine (mul_le_mul_right (mul_le_mul_right hlev _) _).trans_eq ?_
    have hv : 0 ≤ volume.real (interactionNbr Ω) := measureReal_nonneg
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc (C_S ^ pStar),
      show M ^ ((N : ℝ) / ((N : ℝ) - s * p)) * k ^ ((N : ℝ) * (1 - p) / ((N : ℝ) - s * p)) =
          M ^ ((N : ℝ) / ((N : ℝ) - s)) * h ^ ((N : ℝ) * (1 - p) / ((N : ℝ) - s)) by
        dsimp only [k]
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hh _).le (Real.rpow_pos_of_pos hM_pos _).le,
          ← Real.rpow_mul hh.le, ← Real.rpow_mul hM_pos.le,
          show (((N : ℝ) - s * p) / ((N : ℝ) - s)) * ((N : ℝ) * (1 - p) / ((N : ℝ) - s * p)) =
            (N : ℝ) * (1 - p) / ((N : ℝ) - s) by field_simp [hN_sub_pos.ne', hN_sub_sp_pos.ne'],
          mul_left_comm, ← Real.rpow_add hM_pos, mul_comm (h ^ _),
          show (N : ℝ) / ((N : ℝ) - s * p) + s / ((N : ℝ) - s) *
            ((N : ℝ) * (1 - p) / ((N : ℝ) - s * p)) = (N : ℝ) / ((N : ℝ) - s) by
              field_simp [hN_sub_pos.ne', hN_sub_sp_pos.ne']; ring]]
    congr 1; ring
  have hS_lo_bound : (volume.prod volume) S_lo ≤
      ENNReal.ofReal (M ^ ((N : ℝ) / ((N : ℝ) - s)) *
        h ^ ((N : ℝ) * (1 - p) / ((N : ℝ) - s))) := by
    let uT : E → ℝ := fun x ↦ PDE.symmTrunc k (u x)
    let uT' : E → ℝ := fun x ↦ PDE.symmTrunc k (u' x)
    have huT : MemWspZero p s Ω uT := hu.memWspZero_symmTrunc hk
    have huT_ae : uT =ᵐ[volume] uT' := hu_ae.mono fun x hx ↦ by simp only [uT, uT', hx]
    have huT'_m : Measurable uT' := (PDE.continuous_symmTrunc k).measurable.comp hu'_m
    let F : E × E → ℝ≥0∞ :=
      fun z ↦ ‖uT' z.1 - uT' z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + p * s)
    have hF_m : Measurable F :=
      (((huT'_m.comp measurable_fst).sub (huT'_m.comp measurable_snd)).eNorm.pow_const p).div
        ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const _)
    have hsub : S_lo ⊆ {z : E × E | ENNReal.ofReal (h ^ p) ≤ F z} := by
      rintro ⟨x, y⟩ ⟨⟨_, hquot⟩, hmax⟩
      dsimp only at hquot hmax
      have htr : uT' x - uT' y = u' x - u' y := by
        simp only [uT', PDE.symmTrunc_eq_self ((le_max_left _ _).trans hmax),
          PDE.symmTrunc_eq_self ((le_max_right _ _).trans hmax)]
      have hpow := Real.rpow_lt_rpow hh.le hquot hp_pos
      rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), show ((N : ℝ) / p + s) * p = (N : ℝ) + p * s by
          field_simp [hp_pos.ne'], ← htr] at hpow
      have hnr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he ↦
        hh.not_gt (by simpa [he] using hquot))
      rw [mem_ofPred_eq]; refine (ENNReal.ofReal_le_ofReal hpow.le).trans_eq ?_
      dsimp only [F]
      rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
        ENNReal.ofReal_rpow_of_pos hnr, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hnr _)]
    have hmarkov : ENNReal.ofReal (h ^ p) * (volume.prod volume) S_lo ≤
        gagliardoEnergy p s Set.univ uT :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        ((mul_meas_ge_le_lintegral₀ hF_m.aemeasurable _).trans_eq (by
          rw [lintegral_prod _ hF_m.aemeasurable,
            gagliardoEnergy_congr_ae (ae_restrict_of_ae huT_ae),
            gagliardoEnergy_def, Measure.restrict_univ]))
    rw [show M ^ ((N : ℝ) / ((N : ℝ) - s)) * h ^ ((N : ℝ) * (1 - p) / ((N : ℝ) - s)) =
        k * M / h ^ p by
        rw [show k * M / h ^ p = (M ^ (s / ((N : ℝ) - s)) * M) *
            (h ^ (((N : ℝ) - s * p) / ((N : ℝ) - s)) / h ^ p) by dsimp only [k]; ring,
          ← Real.rpow_add_one hM_pos.ne', ← Real.rpow_sub hh,
          show s / ((N : ℝ) - s) + 1 = (N : ℝ) / ((N : ℝ) - s) by
            field_simp [hN_sub_pos.ne']; ring,
          show ((N : ℝ) - s * p) / ((N : ℝ) - s) - p = (N : ℝ) * (1 - p) / ((N : ℝ) - s) by
            field_simp [hN_sub_pos.ne']; ring],
      ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hh p),
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos hh p)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine hmarkov.trans ?_
    rw [show gagliardoEnergy p s Set.univ uT =
        ENNReal.ofReal (gagliardoSeminorm p s Set.univ uT ^ p) by
      rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        ENNReal.ofReal_toReal huT.memWsp_univ.gagliardoEnergy_ne_top]]
    exact ENNReal.ofReal_le_ofReal (lem_2_4_symmTrunc_energy hp hs0 hs1 hΩ hb hf hf_nn hu hk)
  rw [measure_stripSet_eq_mk hu_ae ((N : ℝ) / p + s) h]
  refine (measure_mono hS_sub).trans ((measure_union_le _ _).trans
    ((add_le_add hS_hi_bound hS_lo_bound).trans_eq ?_))
  have hv : 0 ≤ volume.real (interactionNbr Ω) := measureReal_nonneg
  have hCS_nn : 0 ≤ C_S ^ pStar := Real.rpow_nonneg (fracSobolevConst_pos hN_pos hp_pos hs0).le _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Remark 3.4 (Uniform constants for `p ∈ Set.Ioc 1 p₀`)**
(`main.tex:508–511`): given `0 < s < 1` and `1 < p₀` with `s * p₀ < N`, there exists `C₀ > 0`
depending only on `E`, `s`, `p₀`, `Ω`, `f` such that the level-set and interaction-strip tail
bounds hold uniformly for all `p ∈ Set.Ioc 1 p₀` and all renormalized solutions `u`. -/
theorem rem_3_3_uniform_bounds [Nontrivial E] {s p₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp₀ : 1 < p₀) (hsp₀ : s * p₀ < (Module.finrank ℝ E : ℝ)) {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ p ∈ Set.Ioc (1 : ℝ) p₀, ∀ u : E → ℝ, IsRenormalizedFracPLaplaceSol p s Ω f u →
        (∀ k : ℝ, 0 < k →
          volume {x ∈ Ω | k < |u x|} ≤
            ENNReal.ofReal (C₀ * k ^ ((Module.finrank ℝ E : ℝ) * (1 - p) /
              ((Module.finrank ℝ E : ℝ) - s * p)))) ∧
        (∀ h : ℝ, 0 < h →
          (volume.prod volume)
            {z ∈ interactionStrip Ω |
              h < |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s)} ≤
            ENNReal.ofReal (C₀ * h ^ ((Module.finrank ℝ E : ℝ) * (1 - p) /
              ((Module.finrank ℝ E : ℝ) - s)))) := by
  set N : ℕ := Module.finrank ℝ E
  set M : ℝ := ∫ x in Ω, f x ∂volume
  obtain ⟨C_S, hCS_pos, hCS⟩ := exists_fracSobolevConst_le_on_Icc N hs0 hp₀.le hsp₀
  have hN_pos : 0 < N := Module.finrank_pos (R := ℝ) (M := E)
  have hN_sub_p₀ : 0 < (N : ℝ) - s * p₀ := sub_pos.mpr hsp₀
  set M₁ : ℝ := max M 1
  have hM_nn : 0 ≤ M := integral_nonneg_of_ae hf_nn
  set C₀ : ℝ := (1 + 2 * volume.real (interactionNbr Ω) * C_S + C_S) *
    M₁ ^ ((N : ℝ) / ((N : ℝ) - s * p₀))
  refine ⟨C₀, mul_pos
      (by have : 0 ≤ volume.real (interactionNbr Ω) := measureReal_nonneg; positivity)
      (Real.rpow_pos_of_pos (by positivity) _), fun p hp u hu ↦ ?_⟩
  have hsp : s * p < (N : ℝ) := (mul_le_mul_of_nonneg_left hp.2 hs0.le).trans_lt hsp₀
  have hCS_p : fracSobolevConst N p s ^ fracSobolevCritExp N p s ≤ C_S :=
    (hCS p ⟨hp.1.le, hp.2⟩).2
  have hM_pow : ∀ {r : ℝ}, s * p₀ ≥ r → r ≥ s →
      M ^ ((N : ℝ) / ((N : ℝ) - r)) ≤ M₁ ^ ((N : ℝ) / ((N : ℝ) - s * p₀)) := by
    intro r hr_le hr_ge
    have hsN : s < (N : ℝ) := hs1.trans_le (by exact_mod_cast hN_pos)
    exact (Real.rpow_le_rpow hM_nn (le_max_left M 1) (div_nonneg (Nat.cast_nonneg N)
      (by linarith))).trans (Real.rpow_le_rpow_of_exponent_le (le_max_right M 1)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hN_sub_p₀ (by linarith)))
  have hv : 0 ≤ volume.real (interactionNbr Ω) * C_S := mul_nonneg measureReal_nonneg hCS_pos.le
  refine ⟨fun k hk ↦ (pro_3_2_levelSet_le hp.1 hs0 hs1 hsp hΩ hb hf hf_nn hu hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((mul_le_mul hCS_p (hM_pow (mul_le_mul_of_nonneg_left hp.2 hs0.le)
            (le_mul_of_one_le_right hs0.le hp.1.le)) (Real.rpow_nonneg hM_nn _) hCS_pos.le).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)))
        (Real.rpow_nonneg hk.le _))),
    fun h hh ↦ (pro_3_2_strip_tail hp.1 hs0 hs1 hsp hΩ hb hf hf_nn hu hh).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul (by
          have h0 : 0 ≤ 2 * volume.real (interactionNbr Ω) :=
            mul_nonneg zero_le_two measureReal_nonneg
          linarith [mul_le_mul_of_nonneg_left hCS_p h0, hCS_pos.le])
          (hM_pow (le_mul_of_one_le_right hs0.le hp₀.le) le_rfl)
          (Real.rpow_nonneg hM_nn _) (by positivity))
        (Real.rpow_nonneg hh.le _)))⟩

/-- **Remark 3.4 (`p ∈ (1, 2)` when `2 ≤ dim E`)** (`main.tex:508–511`):
whenever `2 ≤ Module.finrank ℝ E` and `0 < s < 1`, we have `s * 2 < dim E`, so the uniform
level-set and interaction-strip tail constants hold over the full range `p ∈ Set.Ioo 1 2`. -/
theorem rem_3_3_uniform_bounds_two [Nontrivial E] (hN : 2 ≤ Module.finrank ℝ E) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω)
    (hb : Bornology.IsBounded Ω) {f : E → ℝ} (hf : IntegrableOn f Ω volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∀ u : E → ℝ, IsRenormalizedFracPLaplaceSol p s Ω f u →
        (∀ k : ℝ, 0 < k →
          volume {x ∈ Ω | k < |u x|} ≤
            ENNReal.ofReal (C₀ * k ^ ((Module.finrank ℝ E : ℝ) * (1 - p) /
              ((Module.finrank ℝ E : ℝ) - s * p)))) ∧
        (∀ h : ℝ, 0 < h →
          (volume.prod volume)
            {z ∈ interactionStrip Ω |
              h < |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s)} ≤
            ENNReal.ofReal (C₀ * h ^ ((Module.finrank ℝ E : ℝ) * (1 - p) /
              ((Module.finrank ℝ E : ℝ) - s)))) := by
  have hsp2 : s * 2 < (Module.finrank ℝ E : ℝ) := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN
    linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := rem_3_3_uniform_bounds hs0 hs1 one_lt_two hsp2 hΩ hb hf hf_nn
  exact ⟨C₀, hC₀_pos, fun p hp ↦ hC₀ p ⟨hp.1, hp.2.le⟩⟩

end Prop32Part2AndRem33

/-! ### 4. Uniform `L^q` Layer-Cake Bounds (`1 ≤ q < N / (N - s)`) -/

section UniformLqBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma rpow_inv_sub_one_mul_eq {t p A D : ℝ} (ht : 0 < t) (hp : 1 < p) (hD : D ≠ 0) :
    (t ^ (1 / (p - 1))) ^ (A * (1 - p) / D) = t ^ (-(A / D)) := by
  rw [← Real.rpow_mul ht.le]; congr 1; field_simp [(sub_pos.mpr hp).ne', hD]; ring

private lemma memLp_and_eLpNorm_le_of_tail_bound {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (hν : ν Set.univ < ⊤) {g₀ g : β → ℝ} (h_ae : g₀ =ᵐ[ν] g) (hg : AEStronglyMeasurable g ν)
    {q α C₀ : ℝ} (hq1 : 1 ≤ q) (hα : q < α) (hC₀ : 0 < C₀)
    (htail : ∀ t : ℝ, 1 < t → ν {y | t < |g y|} ≤ ENNReal.ofReal (C₀ * t ^ (-α))) :
    MemLp g₀ (ENNReal.ofReal q) ν ∧
      eLpNorm g₀ (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal ((q * (ν.real Set.univ / q + C₀ / (α - q))) ^ (1 / q)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hIoc_le : ∫⁻ t in Ioc (0 : ℝ) 1, ν {y | t < |g y|} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ν Set.univ * ENNReal.ofReal (1 / q) :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
      mul_le_mul_left (measure_mono (subset_univ _)) _).trans_eq (by
      rw [lintegral_const_mul' _ _ hν.ne, setLIntegral_congr Ioo_ae_eq_Ioc.symm,
        TauCeti.lintegral_ofReal_rpow_Ioo (s := q - 1) (by linarith) zero_le_one]
      simp [Real.one_rpow])
  have hIoi_le : ∫⁻ t in Ioi (1 : ℝ), ν {y | t < |g y|} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (C₀ / (α - q)) := by
    calc ∫⁻ t in Ioi (1 : ℝ), ν {y | t < |g y|} * ENNReal.ofReal (t ^ (q - 1))
        ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal C₀ * ENNReal.ofReal (t ^ (q - 1 - α)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
          have ht0 : 0 < t := zero_lt_one.trans ht
          exact (mul_le_mul_left (htail t ht) _).trans_eq (by
            rw [ENNReal.ofReal_mul hC₀.le, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← Real.rpow_add ht0, show -α + (q - 1) = q - 1 - α by ring])
      _ = ENNReal.ofReal (C₀ / (α - q)) := by
          have hqa : q - α ≠ 0 := by linarith
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (s := q - 1 - α) (by linarith) zero_lt_one,
            show q - 1 - α + 1 = q - α by ring, Real.one_rpow, ← ENNReal.ofReal_mul hC₀.le]
          congr 1; field_simp [hqa, (sub_pos.mpr hα).ne']; ring
  have hpow_le : ∫⁻ y, ‖g y‖ₑ ^ q ∂ν ≤
      ENNReal.ofReal (q * (ν.real Set.univ / q + C₀ / (α - q))) := by
    rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hg.aemeasurable.eNorm hq_pos,
      setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [set_ofReal_lt_enorm_eq g ht.le],
      ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi, lintegral_add_measure]
    refine (mul_le_mul_right (add_le_add hIoc_le hIoi_le) _).trans_eq ?_
    rw [show ν Set.univ = ENNReal.ofReal (ν.real Set.univ) by
        rw [measureReal_def, ENNReal.ofReal_toReal hν.ne],
      ← ENNReal.ofReal_mul measureReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq_pos.le,
      mul_one_div]
  have hnorm_le : eLpNorm g (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal ((q * (ν.real Set.univ / q + C₀ / (α - q))) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hq_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    exact ENNReal.rpow_le_rpow hpow_le (one_div_pos.mpr hq_pos).le
  have hmem : MemLp g (ENNReal.ofReal q) ν := lt_of_le_of_lt hnorm_le ENNReal.ofReal_lt_top
  exact ⟨hmem.ae_eq h_ae.symm, (eLpNorm_congr_ae h_ae).symm ▸ hnorm_le⟩

/-- **Uniform `L^q(A_Ω)` bound for fractional flux `fracFlux p s u`** (`main.tex:604–610`):
for any `1 ≤ q < N / (N - s)` and `1 < p₀` with `s * p₀ < N`, there is a constant `B > 0`
(independent of `p ∈ (1, p₀]` and `u`) such that every renormalized solution `u` satisfies
`eLpNorm (fracFlux p s u) (ENNReal.ofReal q) ((volume.prod volume).restrict (interactionStrip Ω))
  ≤ ENNReal.ofReal B`. -/
theorem uniform_eLpNorm_fracFlux_le [Nontrivial E] {s p₀ q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp₀ : 1 < p₀) (hsp₀ : s * p₀ < (Module.finrank ℝ E : ℝ)) (hq1 : 1 ≤ q)
    (hq_lt : q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) :
    ∃ B : ℝ, 0 < B ∧
      ∀ p ∈ Set.Ioc (1 : ℝ) p₀, ∀ u : E → ℝ, IsRenormalizedFracPLaplaceSol p s Ω f u →
        MemLp (fracFlux p s u) (ENNReal.ofReal q)
          ((volume.prod volume).restrict (interactionStrip Ω)) ∧
        eLpNorm (fracFlux p s u) (ENNReal.ofReal q)
          ((volume.prod volume).restrict (interactionStrip Ω)) ≤ ENNReal.ofReal B := by
  set N : ℕ := Module.finrank ℝ E
  set α : ℝ := (N : ℝ) / ((N : ℝ) - s)
  set ν : Measure (E × E) := (volume.prod volume).restrict (interactionStrip Ω)
  have hN_sub_s : 0 < (N : ℝ) - s :=
    sub_pos.mpr (hs1.trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)))
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := rem_3_3_uniform_bounds hs0 hs1 hp₀ hsp₀ hΩ hb hf hf_nn
  have hν_lt : ν Set.univ < ⊤ := by
    simpa only [ν, Measure.restrict_apply MeasurableSet.univ, univ_inter] using
      measure_interactionStrip_lt_top hb
  refine ⟨(q * (ν.real Set.univ / q + C₀ / (α - q))) ^ (1 / q),
    Real.rpow_pos_of_pos (mul_pos hq_pos (add_pos_of_nonneg_of_pos
      (div_nonneg measureReal_nonneg hq_pos.le) (div_pos hC₀_pos (sub_pos.mpr hq_lt)))) _,
    fun p hp u hu ↦ ?_⟩
  let u' : E → ℝ := hu.aemeasurable.mk u
  have hu'_m : Measurable u' := hu.aemeasurable.measurable_mk
  have hu_ae : u =ᵐ[volume] u' := hu.aemeasurable.ae_eq_mk
  refine memLp_and_eLpNorm_le_of_tail_bound hν_lt
    (ae_restrict_of_ae (fracFlux_congr_ae p s hu_ae))
    (measurable_fracFlux p s hu'_m).aestronglyMeasurable hq1 hq_lt hC₀_pos fun t ht ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.1
  set h : ℝ := t ^ (1 / (p - 1))
  have hh : 0 < h := Real.rpow_pos_of_pos ht0 _
  have hm : MeasurableSet
      {z : E × E | h < |u' z.1 - u' z.2| / ‖z.1 - z.2‖ ^ ((N : ℝ) / p + s)} :=
    measurableSet_lt measurable_const ((continuous_abs.measurable.comp
      ((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd))).div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _))
  rw [show {z : E × E | t < |fracFlux p s u' z|} =
      {z : E × E | h < |u' z.1 - u' z.2| / ‖z.1 - z.2‖ ^ ((N : ℝ) / p + s)} by
    ext z; rw [mem_ofPred_eq, mem_ofPred_eq, abs_fracFlux hp.1, ← Real.rpow_lt_rpow_iff hh.le
      (by positivity) hp1, ← Real.rpow_mul ht0.le, one_div_mul_cancel hp1.ne', Real.rpow_one],
    show ν {z : E × E | h < |u' z.1 - u' z.2| / ‖z.1 - z.2‖ ^ ((N : ℝ) / p + s)} =
      (volume.prod volume) {z ∈ interactionStrip Ω |
        h < |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ ((N : ℝ) / p + s)} by
      rw [measure_stripSet_eq_mk hu_ae _ h, Measure.restrict_apply hm, inter_comm]; rfl]
  exact ((hC₀ p hp u hu).2 h hh).trans_eq (by rw [rpow_inv_sub_one_mul_eq ht0 hp.1 hN_sub_s.ne'])

/-- **Uniform `L^q(Ω)` bound for pointwise power flux `powerFlux p ∘ u`** (`main.tex:622–626`):
for any `1 ≤ q < N / (N - s)` and `1 < p₀` with `s * p₀ < N`, there is a constant `B > 0`
(independent of `p ∈ (1, p₀]` and `u`) such that every renormalized solution `u` satisfies
`eLpNorm (fun x ↦ powerFlux p (u x)) (ENNReal.ofReal q) (volume.restrict Ω)
  ≤ ENNReal.ofReal B`. -/
theorem uniform_eLpNorm_powerFlux_le [Nontrivial E] {s p₀ q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp₀ : 1 < p₀) (hsp₀ : s * p₀ < (Module.finrank ℝ E : ℝ)) (hq1 : 1 ≤ q)
    (hq_lt : q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) :
    ∃ B : ℝ, 0 < B ∧
      ∀ p ∈ Set.Ioc (1 : ℝ) p₀, ∀ u : E → ℝ, IsRenormalizedFracPLaplaceSol p s Ω f u →
        MemLp (fun x ↦ powerFlux p (u x)) (ENNReal.ofReal q) (volume.restrict Ω) ∧
        eLpNorm (fun x ↦ powerFlux p (u x)) (ENNReal.ofReal q) (volume.restrict Ω) ≤
          ENNReal.ofReal B := by
  set N : ℕ := Module.finrank ℝ E
  set α : ℝ := (N : ℝ) / ((N : ℝ) - s)
  set ν : Measure E := volume.restrict Ω
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := rem_3_3_uniform_bounds hs0 hs1 hp₀ hsp₀ hΩ hb hf hf_nn
  have hν_lt : ν Set.univ < ⊤ := by
    simpa only [ν, Measure.restrict_apply MeasurableSet.univ, univ_inter] using hb.measure_lt_top
  refine ⟨(q * (ν.real Set.univ / q + C₀ / (α - q))) ^ (1 / q),
    Real.rpow_pos_of_pos (mul_pos hq_pos (add_pos_of_nonneg_of_pos
      (div_nonneg measureReal_nonneg hq_pos.le) (div_pos hC₀_pos (sub_pos.mpr hq_lt)))) _,
    fun p hp u hu ↦ ?_⟩
  let u' : E → ℝ := hu.aemeasurable.mk u
  have hu'_m : Measurable u' := hu.aemeasurable.measurable_mk
  have hu_ae : u =ᵐ[volume] u' := hu.aemeasurable.ae_eq_mk
  have hN_sub_sp : 0 < (N : ℝ) - s * p :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hp.2 hs0.le).trans_lt hsp₀)
  refine memLp_and_eLpNorm_le_of_tail_bound hν_lt (g := fun x ↦ powerFlux p (u' x))
    ((ae_restrict_of_ae hu_ae).mono fun _ hx ↦ by simp only [hx])
    ((measurable_powerFlux p).comp hu'_m).aestronglyMeasurable hq1 hq_lt hC₀_pos fun t ht ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.1
  set k : ℝ := t ^ (1 / (p - 1))
  have hk : 0 < k := Real.rpow_pos_of_pos ht0 _
  have hm : MeasurableSet {x : E | k < |u' x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hu'_m)
  rw [show {x : E | t < |powerFlux p (u' x)|} = {x : E | k < |u' x|} by
      ext x; rw [mem_ofPred_eq, mem_ofPred_eq, abs_powerFlux hp.1, ← Real.rpow_lt_rpow_iff hk.le
        (abs_nonneg _) hp1, ← Real.rpow_mul ht0.le, one_div_mul_cancel hp1.ne', Real.rpow_one],
    show ν {x : E | k < |u' x|} = volume {x ∈ Ω | k < |u x|} by
      rw [measure_levelSet_eq_mk hu_ae k, Measure.restrict_apply hm, inter_comm]; rfl]
  refine ((hC₀ p hp u hu).1 k hk).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le))
  rw [rpow_inv_sub_one_mul_eq ht0 hp.1 hN_sub_sp.ne']
  exact Real.rpow_le_rpow_of_exponent_le ht.le
    (neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hN_sub_sp (by nlinarith [hp.1])))

/-- **Repaired Remark 3.6 (`main.tex:639–641`)**: for any sequence `p n → 1⁺`
with `1 < p n` and `s * p n < N`, and any sequence of renormalized solutions `u n` to
`(-Δ)_{p_n}^s u_n = f` (`0 ≤ f ∈ L¹(Ω)`), the power-flux sequence `{|u_n|^{p_n - 2} u_n}` is
uniformly bounded in `L^q(Ω)` for every `1 ≤ q < N / (N - s)`. -/
theorem rem_3_4_powerFlux_bdd [Nontrivial E] {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hq1 : 1 ≤ q)
    (hq_lt : q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    {p : ℕ → ℝ} (hp1 : ∀ n : ℕ, 1 < p n) (hsp : ∀ n : ℕ, s * p n < (Module.finrank ℝ E : ℝ))
    (hp_lim : Tendsto p atTop (𝓝 1)) {u : ℕ → E → ℝ}
    (hu : ∀ n : ℕ, IsRenormalizedFracPLaplaceSol (p n) s Ω f (u n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      MemLp (fun x ↦ powerFlux (p n) (u n x)) (ENNReal.ofReal q) (volume.restrict Ω) ∧
      eLpNorm (fun x ↦ powerFlux (p n) (u n x)) (ENNReal.ofReal q) (volume.restrict Ω) ≤
        ENNReal.ofReal B ∧
      ∫ x in Ω, |powerFlux (p n) (u n x)| ^ q ∂volume ≤ B ^ q := by
  set N : ℕ := Module.finrank ℝ E
  have hsN : s < (N : ℝ) := hs1.trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))
  set L : ℝ := (1 + (N : ℝ) / s) / 2
  have hL1 : 1 < L := by
    have := (one_lt_div hs0).mpr hsN; change 1 < (1 + (N : ℝ) / s) / 2; linarith
  have hsL : s * L < (N : ℝ) := by
    rw [show s * L = (s + (N : ℝ)) / 2 by dsimp only [L]; field_simp [hs0.ne']]; linarith
  obtain ⟨N₀, hN₀⟩ := (hp_lim.eventually (Iio_mem_nhds hL1)).exists_forall_of_atTop
  set S_p : Finset ℝ := insert L ((Finset.range N₀).image p)
  have hS_ne : S_p.Nonempty := Finset.insert_nonempty _ _
  set p₀ : ℝ := S_p.max' hS_ne
  have hLp₀ : L ≤ p₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hsp₀ : s * p₀ < (N : ℝ) := by
    rcases Finset.mem_insert.mp (S_p.max'_mem hS_ne) with h | h
    · rw [show p₀ = L from h]; exact hsL
    · rcases Finset.mem_image.mp h with ⟨n, _, hn⟩; rw [show p₀ = p n from hn.symm]; exact hsp n
  obtain ⟨B, hB_pos, hB⟩ :=
    uniform_eLpNorm_powerFlux_le hs0 hs1 (hL1.trans_le hLp₀) hsp₀ hq1 hq_lt hΩ hb hf hf_nn
  refine ⟨B, hB_pos, fun n ↦ ?_⟩
  obtain ⟨hmem, hnorm⟩ := hB (p n) ⟨hp1 n, (lt_or_ge n N₀).elim
    (fun hn ↦ Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))))
    fun hn ↦ (hN₀ n hn).le.trans hLp₀⟩ (u n) (hu n)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hint : IntegrableOn (fun x ↦ |powerFlux (p n) (u n x)| ^ q) Ω volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using
      hmem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  refine ⟨hmem, hnorm, ?_⟩
  have hpow := ENNReal.rpow_le_rpow hnorm hq_pos.le
  rw [ENNReal.ofReal_rpow_of_nonneg hB_pos.le hq_pos.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
    ENNReal.rpow_one, show ∫⁻ x in Ω, ‖powerFlux (p n) (u n x)‖ₑ ^ q ∂volume =
      ENNReal.ofReal (∫ x in Ω, |powerFlux (p n) (u n x)| ^ q ∂volume) by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)]
        exact lintegral_congr fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le],
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hB_pos.le q)] at hpow
  exact hpow

end UniformLqBounds

end Papers.arxiv_2311_00218
