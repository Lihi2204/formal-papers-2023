module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.ParabolicEstimates
public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import PaperLib.MeasureTheory.Geometric.RieszCapacity
import PaperLib.Probability.LevyProcess.IsotropicStable.Covering
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Parabolic Graph Dimension of Fractional Brownian Motion (`arXiv:2312.13800`, Remark 7.3)

This module formalizes Remark 7.3 of Kern–Pleschberger (`arXiv:2312.13800v2`, `main.tex:956-975`)
together with the underlying Euclidean graph Hausdorff dimension formula for $d$-dimensional
fractional Brownian motion $B^H$ of Hurst index $H \in (0, 1]$ (`[NeZero d]`, $\alpha = 1 / H$),
all proved directly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_13800.exists_measurable_continuous_modification_fbm`: jointly measurable,
  everywhere-continuous modification of any `IsFractionalBrownianMotion H X P`.
- `Papers.arxiv_2312_13800.remark_fbm_parabolicHausdorffDim_graph_le`: almost-sure parabolic
  upper bound `parabolicHausdorffDim d (1 / H) (graphOn (B^H · ω) T) ≤ ENNReal.ofReal (1 / H) *
  dimH T` obtained via Kolmogorov–Chentsov `γ`-Hölder regularity (`γ ↑ H`).
- `Papers.arxiv_2312_13800.thm_fbm_graph_dimH_ennreal`,
  `Papers.arxiv_2312_13800.thm_fbm_graph_dimH`: exact almost-sure Euclidean graph Hausdorff
  dimension `min ((dimH T) / H) (dimH T + (1 - H) * d)` for `d`-dimensional fBm (`[NeZero d]`,
  `0 < H ≤ 1`) proved via Riesz capacity and isotropic Gaussian increment kernels.
- `Papers.arxiv_2312_13800.remark_fbm_parabolicHausdorffDim_graph_ennreal`,
  `Papers.arxiv_2312_13800.remark_fbm_parabolicHausdorffDim_graph`,
  `Papers.arxiv_2312_13800.remark_fbm_peresSousiDim_graph`: Remark 7.3 exact `(1 / H)`-parabolic
  and Peres–Sousi `H`-parabolic graph Hausdorff dimensions of `d`-dimensional fBm.
- `Papers.arxiv_2312_13800.canonicalFbm_remark_witness`: non-vacuity witness on a `d`-fold
  product of canonical continuous fractional Brownian motions (`Fin d → ℝ≥0 → ℝ`).

## Source correspondence

- Remark 7.3 (`main.tex:956-975`): `remark_fbm_parabolicHausdorffDim_graph_ennreal`,
  `remark_fbm_parabolicHausdorffDim_graph`, `remark_fbm_peresSousiDim_graph`, and the supporting
  Euclidean graph dimension theorem `thm_fbm_graph_dimH` (`[X95]`, Theorem 2.1) and parabolic
  upper bound `remark_fbm_parabolicHausdorffDim_graph_le`.

## Formalization Notes

None (requires `[NeZero d]`, i.e., `d ≥ 1`, as needed for `1 / H ≥ 1` in
`\label{le:General_Upper_Bound_Hausdorff}` and the `d`-dimensional range).
-/

public section

namespace Papers.arxiv_2312_13800

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Measurable Continuous Modification and Hölder Regularity for Fractional Brownian Motion -/

private lemma fbm_integral_abs_sub_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH0 : 0 < H) {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    {p : ℝ} (hp : 0 < p) (s t : ℝ≥0) :
    ∫ ω, |X t ω - X s ω| ^ p ∂P = stdGaussianAbsMoment p * dist s t ^ (p * H) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set v : ℝ≥0 := (|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal
  have hlaw := hX.hasLaw_sub hH0.ne' s t
  have hcomp : ∫ ω, |X t ω - X s ω| ^ p ∂P = ∫ z, |z| ^ p ∂gaussianReal 0 v :=
    hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
  rw [hcomp]
  have hv_coe : (v : ℝ) = dist s t ^ (2 * H) := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), NNReal.dist_eq, abs_sub_comm]
  by_cases hv : v = 0
  · have hd0 : dist s t = 0 := by
      have hpow0 : dist s t ^ (2 * H) = 0 := by rw [← hv_coe, hv, NNReal.coe_zero]
      exact (Real.rpow_eq_zero dist_nonneg (by positivity)).mp hpow0
    rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
      hd0, Real.zero_rpow (by positivity), mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
        fun x : ℝ ↦ dist s t ^ (p * H) * |x| ^ p := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v), hv_coe,
        ← Real.rpow_mul dist_nonneg, show 2 * H * (1 / 2 * p) = p * H by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]

private lemma fbm_isAEKolmogorovProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH0 : 0 < H) {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    {p : ℝ} (hp : 0 < p) :
    IsAEKolmogorovProcess X P p (p * H) (stdGaussianAbsMoment p).toNNReal := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := fun t ↦ (hX.aemeasurable t).mk (X t)
  have hZ_meas : ∀ t : ℝ≥0, Measurable (Z t) := fun t ↦ (hX.aemeasurable t).measurable_mk
  have hXZ : ∀ t : ℝ≥0, X t =ᵐ[P] Z t := fun t ↦ (hX.aemeasurable t).ae_eq_mk
  refine ⟨Z, IsKolmogorovProcess.mk_of_secondCountableTopology hZ_meas (fun s t ↦ ?_) hp
    (mul_pos hp hH0), hXZ⟩
  have hlaw := hX.hasLaw_sub hH0.ne' t s
  have hint_real := dist_comm t s ▸ fbm_integral_abs_sub_rpow hH0 hX hp t s
  have hg := hlaw.map_eq ▸
    integrable_abs_rpow_gaussianReal ((|(s : ℝ) - (t : ℝ)| ^ (2 * H)).toNNReal) hp.le
  have hint_X : Integrable (fun ω ↦ |X s ω - X t ω| ^ p) P :=
    (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_X
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  have hcongr : ∫⁻ ω, edist (Z s ω) (Z t ω) ^ p ∂P = ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hXZ s, hXZ t] with ω hωs hωt
    rw [hωs, hωt]
  refine le_of_eq ?_
  calc ∫⁻ ω, edist (Z s ω) (Z t ω) ^ p ∂P
      = ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P := hcongr
    _ = ∫⁻ ω, ENNReal.ofReal (|X s ω - X t ω| ^ p) ∂P := lintegral_congr fun ω ↦ by
          rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    _ = ENNReal.ofReal (∫ ω, |X s ω - X t ω| ^ p ∂P) := hlint.symm
    _ = ((stdGaussianAbsMoment p).toNNReal : ℝ≥0∞) * edist s t ^ (p * H) := by
          rw [hint_real, ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg p),
            ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl

/-- Given any fractional Brownian motion `X : ℝ≥0 → Ω → ℝ` with Hurst index `0 < H`, builds a
modification `X'` whose sample paths are everywhere continuous on `ℝ≥0`, jointly measurable on
`ℝ≥0 × Ω`, and indistinguishable from `X`. -/
theorem exists_measurable_continuous_modification_fbm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFractionalBrownianMotion H X P) :
    ∃ X' : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (X' · ω)) ∧ (∀ t : ℝ≥0, Measurable (X' t)) ∧
      Measurable (fun p : ℝ≥0 × Ω ↦ X' p.1 p.2) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X' t ω = X t ω) ∧
      IsFractionalBrownianMotion H X' P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := fun t ↦ (hX.aemeasurable t).mk (X t)
  have hZ_meas : ∀ t : ℝ≥0, Measurable (Z t) := fun t ↦ (hX.aemeasurable t).measurable_mk
  have hae_dy : ∀ᵐ ω ∂P, Continuous (X · ω) ∧
      ∀ k m : ℕ, Z ((m : ℝ≥0) / (2 : ℝ≥0) ^ k) ω = X ((m : ℝ≥0) / (2 : ℝ≥0) ^ k) ω := by
    refine hX.ae_continuous.and (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ?_)
    exact (hX.aemeasurable _).ae_eq_mk.symm
  obtain ⟨N, hN_sub, hNm, hNP⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_dy)
  have hnotN : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hNP
  have hgood : ∀ {ω}, ω ∉ N → Continuous (X · ω) ∧
      ∀ k m : ℕ, Z ((m : ℝ≥0) / (2 : ℝ≥0) ^ k) ω = X ((m : ℝ≥0) / (2 : ℝ≥0) ^ k) ω :=
    fun hω ↦ by_contra fun hbad ↦ hω (hN_sub hbad)
  classical
  let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else X t ω
  let Q (k : ℕ) : ℝ≥0 × Ω → ℝ := fun p ↦
    if p.2 ∈ N then 0 else Z ((⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ k) p.2
  have hQ_meas : ∀ k : ℕ, Measurable (Q k) := fun k s hs ↦ by
    let n : ℝ≥0 × Ω → ℕ := fun p ↦ ⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊
    have hn : Measurable n :=
      (Nat.measurable_floor (R := ℝ)).comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))
    have hpre : Q k ⁻¹' s =
        (Prod.snd ⁻¹' (N ∩ (fun _ ↦ (0 : ℝ)) ⁻¹' s)) ∪
          ⋃ m : ℕ, (Prod.snd ⁻¹' Nᶜ) ∩ (n ⁻¹' {m}) ∩
            (Prod.snd ⁻¹' (Z ((m : ℝ≥0) / (2 : ℝ≥0) ^ k) ⁻¹' s)) := by
      ext p
      simp only [mem_preimage, Q, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion,
        mem_singleton_iff]
      by_cases hp : p.2 ∈ N
      · simp [hp]
      · simp only [hp, false_and, false_or, not_false_eq_true, true_and, exists_eq_left']
        rfl
    rw [hpre]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun m ↦ ?_)
    · refine measurable_snd (hNm.inter ?_)
      by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]
    · exact ((measurable_snd hNm.compl).inter (hn (measurableSet_singleton m))).inter
        (measurable_snd (hZ_meas _ hs))
  have hQ_lim : ∀ p : ℝ≥0 × Ω, Tendsto (fun k ↦ Q k p) atTop (𝓝 (X' p.1 p.2)) := by
    rintro ⟨t, ω⟩
    by_cases hω : ω ∈ N
    · simp [Q, X', hω]
    · obtain ⟨hcont, hdy⟩ := hgood hω
      have hQeq : (fun k ↦ Q k (t, ω)) =
          fun k ↦ X ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ k) ω := by
        ext k
        simp only [Q, ite_eq_right hω]
        exact hdy k ⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊
      have hXeq : X' t ω = X t ω := by simp [X', hω]
      rw [hQeq, hXeq]
      refine (hcont.tendsto t).comp ?_
      rw [← NNReal.tendsto_coe]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_sub (t : ℝ))
        tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
      · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hlt : (2 : ℝ) ^ k * (t : ℝ) - 1 < (⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) :=
          Nat.sub_one_lt_floor _
        rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
          sub_eq_add_neg, neg_eq_neg_one_mul]
        calc (t : ℝ) + -1 * ((2 : ℝ) ^ k)⁻¹ = ((2 : ℝ) ^ k * (t : ℝ) - 1) / (2 : ℝ) ^ k := by
              field_simp [h2k.ne']; ring
          _ ≤ (⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) / (2 : ℝ) ^ k :=
              div_le_div_of_nonneg_right hlt.le h2k.le
      · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hle := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ k * (t : ℝ))
        rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
        exact (div_le_iff₀ h2k).mpr (by linarith)
  have hunc : Measurable (fun p : ℝ≥0 × Ω ↦ X' p.1 p.2) :=
    measurable_of_tendsto_metrizable hQ_meas (tendsto_pi_nhds.mpr hQ_lim)
  have hcont' : ∀ ω, Continuous (X' · ω) := fun ω ↦ by
    by_cases hω : ω ∈ N
    · rw [show (X' · ω) = fun _ ↦ 0 by ext t; simp [X', hω]]
      exact continuous_const
    · rw [show (X' · ω) = (X · ω) by ext t; simp [X', hω]]
      exact (hgood hω).1
  have hae_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X' t ω = X t ω :=
    hnotN.mono fun ω hω t ↦ by simp [X', hω]
  have hmod : IsModification P X X' := isModification_iff.mpr fun t ↦
    hae_eq.mono fun ω hω ↦ (hω t).symm
  exact ⟨X', hcont', fun t ↦ hunc.comp (measurable_const.prodMk measurable_id), hunc, hae_eq,
    hX.congr hmod (.of_forall hcont')⟩

private lemma ae_forall_memHolderOn_fbm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P) :
    ∀ᵐ ω ∂P, ∀ (m N : ℕ), ∃ C : ℝ≥0,
      HolderOnWith C ((H * ((m : ℝ) + 1) / ((m : ℝ) + 2)).toNNReal)
        (fun t : ℝ ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) (Icc 0 (N : ℝ)) := by
  have : IsProbabilityMeasure P := (hB ⟨0, NeZero.pos d⟩).isProbabilityMeasure
  let γ (m : ℕ) : ℝ≥0 := (H * ((m : ℝ) + 1) / ((m : ℝ) + 2)).toNNReal
  have hcoord : ∀ (i : Fin d) (m : ℕ), ∀ᵐ ω ∂P, ∀ N : ℕ, MemHolderOn (γ m) (B i · ω)
      (Icc (0 : ℝ≥0) N) := fun i m ↦ by
    let p : ℝ := ((m : ℝ) + 3) / H
    have hp : 0 < p := div_pos (by positivity) hH0
    have hq : 1 < p * H := by dsimp [p]; rw [div_mul_cancel₀ _ hH0.ne']; linarith
    have hγ_coe : (γ m : ℝ) = H * ((m : ℝ) + 1) / ((m : ℝ) + 2) :=
      Real.coe_toNNReal _ (by positivity)
    have hγ0 : 0 < (γ m : ℝ) := by rw [hγ_coe]; positivity
    have hγ_lt : (γ m : ℝ) < (p * H - 1) / p := by
      dsimp only [p]
      rw [hγ_coe, div_mul_cancel₀ _ hH0.ne']
      have hdiv : ((m : ℝ) + 3 - 1) / (((m : ℝ) + 3) / H) =
          H * ((m : ℝ) + 2) / ((m : ℝ) + 3) := by
        field_simp [hH0.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 3).ne']; ring
      rw [hdiv, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    obtain ⟨Y, hY_mod, hY_cont, hY_hold, _, _⟩ :=
      (fbm_isAEKolmogorovProcess hH0 (hB i) hp).exists_locallyHolder_modification_nnreal hq
    have hind : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B i t ω = Y t ω :=
      hY_mod.indistinguishable_of_continuous (hB i).ae_continuous (.of_forall hY_cont)
    filter_upwards [hind] with ω hω N
    rw [show (B i · ω) = (Y · ω) from funext hω]
    exact hY_hold ω (γ m) hγ0 hγ_lt N
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun m ↦ hcoord i m] with ω hω m N
  choose C hC using fun i : Fin d ↦ hω i m N
  refine ⟨∑ i : Fin d, C i, fun s hs t ht ↦ ?_⟩
  have hs_mem : Real.toNNReal s ∈ Icc (0 : ℝ≥0) N := ⟨zero_le, by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1, NNReal.coe_natCast]; exact hs.2⟩
  have ht_mem : Real.toNNReal t ∈ Icc (0 : ℝ≥0) N := ⟨zero_le, by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht.1, NNReal.coe_natCast]; exact ht.2⟩
  have hdist_nn : dist (Real.toNNReal s) (Real.toNNReal t) = dist s t := by
    rw [NNReal.dist_eq, Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1, Real.dist_eq]
  have hle_coord : ∀ i : Fin d,
      dist (B i (Real.toNNReal s) ω) (B i (Real.toNNReal t) ω) ≤
        (C i : ℝ) * dist s t ^ (γ m : ℝ) := fun i ↦ by
    simpa [hdist_nn] using (hC i).dist_le hs_mem ht_mem
  have hsq : ∑ i : Fin d, dist (B i (Real.toNNReal s) ω) (B i (Real.toNNReal t) ω) ^ 2 ≤
      (∑ i : Fin d, (C i : ℝ) * dist s t ^ (γ m : ℝ)) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ sq_le_sq' ?_ (hle_coord i)).trans ?_
    · exact le_trans (neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg _)
        (Real.rpow_nonneg dist_nonneg _))) dist_nonneg
    · exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity
  have hdist : dist (WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal s) ω)
      (WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) ≤
      ((∑ i : Fin d, C i : ℝ≥0) : ℝ) * dist s t ^ ((γ m : ℝ≥0) : ℝ) := by
    rw [EuclideanSpace.dist_eq]
    refine (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩).trans_eq ?_
    rw [← Finset.sum_mul, NNReal.coe_sum]
  calc edist (WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal s) ω)
        (WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω)
      = ENNReal.ofReal (dist (WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal s) ω)
          (WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (((∑ i : Fin d, C i : ℝ≥0) : ℝ) * dist s t ^ ((γ m : ℝ≥0) : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdist
    _ = ((∑ i : Fin d, C i : ℝ≥0) : ℝ≥0∞) * edist s t ^ ((γ m : ℝ≥0) : ℝ) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg (γ m)), ← edist_dist]

/-- **Parabolic upper bound for `d`-dimensional fractional Brownian motion (`0 < H ≤ 1`)**:
almost surely `parabolicHausdorffDim d (1 / H) (graphOn (B^H · ω) T) ≤ ENNReal.ofReal (1 / H) *
dimH T`, proved via Kolmogorov–Chentsov `γ`-Hölder regularity (`γ ↑ H`). -/
theorem remark_fbm_parabolicHausdorffDim_graph_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P)
    {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, parabolicHausdorffDim d (1 / H)
        (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T) ≤
      ENNReal.ofReal (1 / H) * dimH T := by
  have hα1 : 1 ≤ 1 / H := (one_le_div hH0).mpr hH1
  have hα0 : 0 < 1 / H := one_div_pos.mpr hH0
  filter_upwards [ae_forall_memHolderOn_fbm hH0 hB] with ω hω
  let g : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω
  have hm_bd : ∀ m : ℕ, parabolicHausdorffDim d (1 / H) (graphOn g T) ≤
      dimH T / ENNReal.ofReal (H * ((m : ℝ) + 1) / ((m : ℝ) + 2)) := fun m ↦ by
    let γ : ℝ≥0 := (H * ((m : ℝ) + 1) / ((m : ℝ) + 2)).toNNReal
    have hγ_coe : (γ : ℝ) = H * ((m : ℝ) + 1) / ((m : ℝ) + 2) :=
      Real.coe_toNNReal _ (by positivity)
    have hγ0 : 0 < (γ : ℝ) := by rw [hγ_coe]; positivity
    have hγ_lt : (γ : ℝ) < H := by
      rw [hγ_coe, show H * ((m : ℝ) + 1) / ((m : ℝ) + 2) =
        H * (((m : ℝ) + 1) / ((m : ℝ) + 2)) by ring]
      exact mul_lt_of_lt_one_right hH0 ((div_lt_one (by positivity)).mpr (by linarith))
    have hαinv : 1 / H ≤ 1 / (γ : ℝ) := one_div_le_one_div_of_le hγ0 hγ_lt.le
    have hT_un : (⋃ N : ℕ, T ∩ Icc (0 : ℝ) N) = T := by
      ext t; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
      refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge t
      exact ⟨N, ht, hT0 ht, hN⟩
    calc parabolicHausdorffDim d (1 / H) (graphOn g T)
        = ⨆ N : ℕ, parabolicHausdorffDim d (1 / H) (graphOn g (T ∩ Icc (0 : ℝ) N)) := by
          conv_lhs => rw [← hT_un, graphOn_iUnion]
          exact parabolicHausdorffDim_iUnion _
      _ ≤ dimH T / ENNReal.ofReal (H * ((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
          rw [← hγ_coe]
          refine iSup_le fun N ↦ ?_
          obtain ⟨C, hC⟩ := hω m N
          have hhol := parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv hγ0
            (hC.mono (inter_subset_right (s := T))) hα1 hαinv
          have hpiece := (hhol.trans (min_le_left _ _)).trans (min_le_right _ _)
          have hmono : dimH (T ∩ Icc (0 : ℝ) N) ≤ dimH T := dimH_mono inter_subset_left
          exact hpiece.trans (ENNReal.div_le_div_right hmono _)
  have hlim : Tendsto (fun m : ℕ ↦ (dimH T).toReal / (H * ((m : ℝ) + 1) / ((m : ℝ) + 2)))
      atTop (𝓝 ((dimH T).toReal / H)) := by
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) =
          fun m : ℕ ↦ 1 - ((m : ℝ) + 2)⁻¹ := funext fun m ↦ by
        have hpos : ((m : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hpos]; ring
      rw [heq]
      conv_rhs => rw [show (1 : ℝ) = 1 - 0 by norm_num]
      exact (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hH_tend : Tendsto (fun m : ℕ ↦ H * ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 H) := by
      have heq : (fun m : ℕ ↦ H * ((m : ℝ) + 1) / ((m : ℝ) + 2)) =
          fun m : ℕ ↦ H * (((m : ℝ) + 1) / ((m : ℝ) + 2)) := funext fun m ↦ by ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := H)).mul hratio
    exact (tendsto_const_nhds (x := (dimH T).toReal)).div hH_tend hH0.ne'
  have hreal_bd : (parabolicHausdorffDim d (1 / H) (graphOn g T)).toReal ≤
      (dimH T).toReal / H := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    have hden_pos : 0 < H * ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
    have hdiv_top : dimH T / ENNReal.ofReal (H * ((m : ℝ) + 1) / ((m : ℝ) + 2)) ≠ ⊤ :=
      ENNReal.div_ne_top (Real.dimH_lt_top T).ne (ENNReal.ofReal_pos.mpr hden_pos).ne'
    have h := ENNReal.toReal_mono hdiv_top (hm_bd m)
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal hden_pos.le] at h
  have hdim_top : parabolicHausdorffDim d (1 / H) (graphOn g T) ≠ ⊤ :=
    parabolicHausdorffDim_ne_top hα0 _
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  rw [← ENNReal.ofReal_toReal hdim_top, ← ENNReal.ofReal_toReal hT_top,
    ← ENNReal.ofReal_mul hα0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (parabolicHausdorffDim d (1 / H) (graphOn g T)).toReal
      ≤ (dimH T).toReal / H := hreal_bd
    _ = 1 / H * (dimH T).toReal := by ring

/-! ### Gaussian Riesz Kernel Estimates and Xiao's Graph Lower Bound -/

private lemma lintegral_ball_volume_le_fbm (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * r ^ d) := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Icc (-r) r) := by
    intro x hx j _
    have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    exact abs_le.mp (h1.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)
      ≤ volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Icc (-r) r)) := measure_mono hsub
    _ = volume (Set.univ.pi fun _ : Fin d ↦ Icc (-r) r) :=
        hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
    _ = ∏ _j : Fin d, ENNReal.ofReal (2 * r) := by
        rw [volume_pi_pi]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * r ^ d) := by
        rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity), mul_pow]

private lemma lintegral_norm_rpow_neg_compl_ball_le_fbm {d : ℕ} {β : ℝ} (hβd : (d : ℝ) < β)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, edist x 0 ^ (-β) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
        r ^ ((d : ℝ) - β)) := by
  have hβ0 : 0 ≤ β := (Nat.cast_nonneg d).trans hβd.le
  have h1sub : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - β) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
  let S (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (r * (2 : ℝ) ^ (k + 1)) \ Metric.ball 0 (r * (2 : ℝ) ^ k)
  have hcov : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ ⊆ ⋃ k : ℕ, S k := by
    intro x hx
    have hge : r ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hex : ∃ m : ℕ, ‖x‖ / r < (2 : ℝ) ^ m := pow_unbounded_of_one_lt (‖x‖ / r) one_lt_two
    classical
    set m := Nat.find hex with hm_def
    have hm_spec : ‖x‖ / r < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hm_spec
      linarith [(one_le_div hr).mpr hge]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hlo : r * (2 : ℝ) ^ k ≤ ‖x‖ := by
      have h1 := (le_div_iff₀ hr).mp (le_of_not_gt (Nat.find_min hex (by omega : k < m))); linarith
    have hhi : ‖x‖ ≤ r * (2 : ℝ) ^ (k + 1) := by
      rw [hk, Nat.succ_eq_add_one] at hm_spec
      have h1 := (div_lt_iff₀ hr).mp hm_spec
      linarith [mul_comm ((2 : ℝ) ^ (k + 1)) r]
    exact mem_iUnion.mpr ⟨k, by simpa [Metric.mem_closedBall, dist_zero_right] using hhi,
      by simpa [Metric.mem_ball, dist_zero_right] using hlo⟩
  have hshell : ∀ k : ℕ, ∫⁻ x in S k, edist x 0 ^ (-β) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * r ^ ((d : ℝ) - β)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β))) ^ k := fun k ↦ by
    have hS_m : MeasurableSet (S k) :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
    calc ∫⁻ x in S k, edist x 0 ^ (-β)
        ≤ ∫⁻ _ in S k, ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-β)) :=
          setLIntegral_mono' hS_m fun x hx ↦ by
            have hge : r * (2 : ℝ) ^ k ≤ ‖x‖ := by
              simpa [Metric.mem_ball, dist_zero_right] using hx.2
            rw [edist_dist, dist_zero_right, ENNReal.rpow_neg,
              ← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < r * (2 : ℝ) ^ k),
              ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hge) hβ0)
      _ = ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-β)) * volume (S k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((r * (2 : ℝ) ^ k) ^ (-β)) *
            ENNReal.ofReal ((2 : ℝ) ^ d * (r * (2 : ℝ) ^ (k + 1)) ^ d) := by
          gcongr
          exact (measure_mono sdiff_subset).trans (lintegral_ball_volume_le_fbm d (by positivity))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * r ^ ((d : ℝ) - β)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β))) ^ k := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul zero_le_two, mul_pow, ← Real.rpow_natCast r d,
            ← Real.rpow_natCast ((2 : ℝ) ^ (k + 1)) d, ← Real.rpow_natCast (2 : ℝ) (k + 1),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) d,
            ← Real.rpow_natCast (2 : ℝ) (2 * d), ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - β)) k,
            ← Real.rpow_mul zero_le_two]
          calc r ^ (-β) * (2 : ℝ) ^ ((k : ℝ) * -β) *
                ((2 : ℝ) ^ (d : ℝ) * (r ^ (d : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (d : ℝ))))
              = (r ^ (d : ℝ) * r ^ (-β)) *
                  ((2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ ((k : ℝ) * -β) *
                    (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (d : ℝ))) := by ring
            _ = r ^ ((d : ℝ) - β) *
                  (2 : ℝ) ^ (((2 * d : ℕ) : ℝ) + ((d : ℝ) - β) * (k : ℝ)) := by
                rw [← Real.rpow_add hr, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
                  sub_eq_add_neg]; congr 2; push_cast; ring
            _ = (2 : ℝ) ^ ((2 * d : ℕ) : ℝ) * r ^ ((d : ℝ) - β) *
                  (2 : ℝ) ^ (((d : ℝ) - β) * (k : ℝ)) := by
                rw [Real.rpow_add zero_lt_two]; ring
  calc ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, edist x 0 ^ (-β)
      ≤ ∑' k : ℕ, ∫⁻ x in S k, edist x 0 ^ (-β) :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * r ^ ((d : ℝ) - β)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β))) ^ k := tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * r ^ ((d : ℝ) - β)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
          r ^ ((d : ℝ) - β)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
          ← ENNReal.ofReal_inv_of_pos h1sub, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma fbmVec_sub_law {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P)
    (hmeas : ∀ i (t : ℝ≥0), Measurable (B i t)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ B i (Real.toNNReal t) ω -
        B i (Real.toNNReal s) ω)) =
      (volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) y))).map
        (fun z : EuclideanSpace ℝ (Fin d) ↦ |t - s| ^ H • z) := by
  have : IsProbabilityMeasure P := (hB ⟨0, NeZero.pos d⟩).isProbabilityMeasure
  let V : Fin d → Ω → ℝ := fun i ω ↦ B i (Real.toNNReal t) ω - B i (Real.toNNReal s) ω
  have hVm : ∀ i : Fin d, Measurable (V i) := fun i ↦ (hmeas i _).sub (hmeas i _)
  have hVi : iIndepFun V P :=
    hIndep.comp (fun _ f ↦ f (Real.toNNReal t) - f (Real.toNNReal s))
      (fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hmV : Measurable (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ V i ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hVm)
  have : IsProbabilityMeasure (P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ V i ω))) :=
    (Measure.isProbabilityMeasure_map_iff hmV.aemeasurable).mpr inferInstance
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) y))
  have hX2 : IsIsotropicStableLevyProcess (stablePathMeasure d 2 0)
      (canonicalStableProcess d 2) 2 (1 / 2) := by
    simpa using isIsotropicStableLevyProcess_canonicalStableProcess (d := d) zero_lt_two le_rfl
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := by
    have : IsProbabilityMeasure (stablePathMeasure d 2 0) :=
      hX2.isLevyProcess.isProbabilityMeasure
    dsimp only [μ₀]
    rw [← hX2.map_one_eq_withDensity]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_canonicalStableProcess d 2 1).aemeasurable).mpr inferInstance
  have hsmul_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ |t - s| ^ H • z) :=
    (continuous_const_smul (|t - s| ^ H)).measurable
  have : IsProbabilityMeasure (μ₀.map (fun z : EuclideanSpace ℝ (Fin d) ↦ |t - s| ^ H • z)) :=
    (Measure.isProbabilityMeasure_map_iff hsmul_m.aemeasurable).mpr hprob_μ₀
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hv_coe : ((|(Real.toNNReal t : ℝ) - (Real.toNNReal s : ℝ)| ^ (2 * H)).toNNReal : ℝ) =
      |t - s| ^ (2 * H) := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _),
      Real.coe_toNNReal t ht, Real.coe_toNNReal s hs]
  have hLHS : charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ V i ω))) ξ =
      Complex.exp (-(|t - s| ^ (2 * H) * ‖ξ‖ ^ 2 / 2 : ℝ)) := by
    rw [(iIndepFun_iff_charFun_pi (fun i ↦ (hVm i).aemeasurable)).mp hVi ξ]
    have hprod : ∏ i : Fin d, charFun (P.map (V i)) (ξ i) =
        ∏ i : Fin d, Complex.exp (-(|t - s| ^ (2 * H) * (ξ i) ^ 2 / 2 : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change charFun (P.map (B i (Real.toNNReal t) - B i (Real.toNNReal s))) (ξ i) = _
      rw [((hB i).hasLaw_sub hH0.ne' (Real.toNNReal s) (Real.toNNReal t)).map_eq,
        charFun_gaussianReal, hv_coe]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_neg]
    rw [hprod, ← Complex.exp_sum]
    congr 1
    simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have hRHS : charFun (μ₀.map (fun z : EuclideanSpace ℝ (Fin d) ↦ |t - s| ^ H • z)) ξ =
      Complex.exp (-(|t - s| ^ (2 * H) * ‖ξ‖ ^ 2 / 2 : ℝ)) := by
    rw [charFun_map_smul]
    have hμ₀_char : charFun μ₀ (|t - s| ^ H • ξ) =
        Complex.exp (-(‖|t - s| ^ H • ξ‖ ^ 2 / 2 : ℝ)) := by
      have hrew : μ₀ = volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (gaussianWholeSpaceKernel 1 0 y)) := by
        dsimp [μ₀]
        simp_rw [stableTimeOneDensity_two, show 2 * (1 / 2 : ℝ) = 1 by norm_num]
      rw [hrew, charFun_withDensity_gaussianWholeSpaceKernel zero_lt_one, one_mul]
    rw [hμ₀_char, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_pow,
      ← Real.rpow_natCast (|t - s| ^ H) 2, ← Real.rpow_mul (abs_nonneg _),
      show H * (2 : ℕ) = 2 * H by norm_cast; ring]
  exact hLHS.trans hRHS.symm

private lemma edist_toLp_smul_rpow_neg_le {d : ℕ} {τ H β : ℝ} (hτ0 : 0 < τ) (hβ0 : 0 < β)
    (z : EuclideanSpace ℝ (Fin d)) :
    edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 ^ (-β) ≤
      ENNReal.ofReal (τ ^ (-β * H)) * edist z 0 ^ (-β) := by
  have hpos_term : 0 < τ ^ H := Real.rpow_pos_of_pos hτ0 H
  have hed_le : ENNReal.ofReal (τ ^ H) * edist z 0 ≤
      edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 := by
    rw [edist_dist, edist_dist, dist_zero_right, dist_zero_right,
      ← ENNReal.ofReal_mul hpos_term.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc τ ^ H * ‖z‖ = ‖τ ^ H • z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hpos_term.le]
      _ ≤ ‖WithLp.toLp 2 (τ, τ ^ H • z)‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          refine Real.le_sqrt_of_sq_le ?_
          simp only [WithLp.toLp_fst, WithLp.toLp_snd]
          exact le_add_of_nonneg_left (sq_nonneg _)
  have hpow : edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 ^ (-β) ≤
      (ENNReal.ofReal (τ ^ H) * edist z 0) ^ (-β) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hed_le hβ0.le)
  refine hpow.trans_eq ?_
  rcases eq_or_ne (edist z 0) 0 with hz0 | hz0
  · rw [hz0, mul_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ0)]
    exact (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hτ0 _)).ne').symm
  · rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ hβ0.le,
      ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpos_term)
        ENNReal.ofReal_ne_top).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg hβ0.le ENNReal.ofReal_ne_top)),
      ← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hpos_term, ← Real.rpow_mul hτ0.le,
      mul_comm H (-β), show -β * H = -(β * H) by ring]

private lemma fbm_expected_riesz_kernel_le {d : ℕ} [NeZero d] {H β γ : ℝ} (hβ0 : 0 < β)
    (hβ_ne : β ≠ d) (hβγ₁ : β * H < γ) (hβγ₂ : β - (1 - H) * d < γ) :
    ∃ C₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 →
      (∫⁻ z : EuclideanSpace ℝ (Fin d),
        edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 ^ (-β) *
          ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z)) ≤
        ENNReal.ofReal C₀ * ENNReal.ofReal τ ^ (-γ) := by
  rcases lt_or_gt_of_ne hβ_ne with hβd | hβd
  · have hmom_lt := integrable_norm_rpow_neg_stableTimeOneDensity (d := d) zero_lt_two le_rfl
      (by norm_num : (0 : ℝ) < 1 / 2) hβ0.le hβd
    set I₀ : ℝ := (∫⁻ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) * edist z 0 ^ (-β)).toReal
    set C₀ : ℝ := I₀ + 1
    refine ⟨C₀, by positivity, fun {τ} hτ0 hτ1 ↦ ?_⟩
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
        edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 ^ (-β) *
          ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) ≤
          ENNReal.ofReal (τ ^ (-β * H)) *
            (ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) * edist z 0 ^ (-β)) := fun z ↦ by
      calc edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 ^ (-β) *
            ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z)
          ≤ (ENNReal.ofReal (τ ^ (-β * H)) * edist z 0 ^ (-β)) *
              ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) := by
            gcongr; exact edist_toLp_smul_rpow_neg_le hτ0 hβ0 z
        _ = ENNReal.ofReal (τ ^ (-β * H)) *
              (ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) * edist z 0 ^ (-β)) := by
            ring
    have hτ_le : τ ^ (-β * H) ≤ τ ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by linarith)
    calc ∫⁻ z, edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 ^ (-β) *
          ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z)
        ≤ ∫⁻ z, ENNReal.ofReal (τ ^ (-β * H)) *
            (ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) * edist z 0 ^ (-β)) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (τ ^ (-β * H)) *
            ∫⁻ z, ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) * edist z 0 ^ (-β) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal I₀ * ENNReal.ofReal (τ ^ (-β * H)) := by
          rw [mul_comm, ← ENNReal.ofReal_toReal hmom_lt.ne]
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal τ ^ (-γ) := by
          rw [ENNReal.ofReal_rpow_of_pos hτ0]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by dsimp [C₀]; linarith))
            (ENNReal.ofReal_le_ofReal hτ_le)
  · obtain ⟨M, hM_pos, hM⟩ := exists_stableTimeOneDensity_le (d := d) zero_lt_two le_rfl
      (by norm_num : (0 : ℝ) < 1 / 2)
    have h1sub : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - β) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd))
    set C₀ : ℝ := M * (2 : ℝ) ^ d + M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹
    refine ⟨C₀, by positivity, fun {τ} hτ0 hτ1 ↦ ?_⟩
    set r₀ : ℝ := τ ^ (1 - H)
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hτ0 _
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦
      edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 ^ (-β) *
        ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z)
    have hball : ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀, g z ≤
        ENNReal.ofReal (M * (2 : ℝ) ^ d * τ ^ ((1 - H) * (d : ℝ) - β)) := by
      have hpt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
          g z ≤ ENNReal.ofReal (M * τ ^ (-β)) := fun z _ ↦ by
        rw [ENNReal.ofReal_mul hM_pos.le, mul_comm]
        refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal (hM z))
        rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_rpow_of_pos hτ0, ENNReal.rpow_neg,
          ENNReal.rpow_neg]
        refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hβ0.le)
        rw [WithLp.prod_norm_eq_of_L2]
        refine Real.le_sqrt_of_sq_le ?_
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_right (sq_nonneg _)
      calc ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀, g z
          ≤ ENNReal.ofReal (M * τ ^ (-β)) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀) :=
            (setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt).trans_eq
              (setLIntegral_const _ _)
        _ ≤ ENNReal.ofReal (M * τ ^ (-β)) * ENNReal.ofReal ((2 : ℝ) ^ d * r₀ ^ d) := by
            gcongr
            exact (measure_mono Metric.ball_subset_closedBall).trans
              (lintegral_ball_volume_le_fbm d hr₀_pos.le)
        _ = ENNReal.ofReal (M * (2 : ℝ) ^ d * τ ^ ((1 - H) * (d : ℝ) - β)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            dsimp [r₀]
            rw [← Real.rpow_natCast (τ ^ (1 - H)) d, ← Real.rpow_mul hτ0.le]
            calc M * τ ^ (-β) * ((2 : ℝ) ^ d * τ ^ ((1 - H) * (d : ℝ)))
                = M * (2 : ℝ) ^ d * (τ ^ ((1 - H) * (d : ℝ)) * τ ^ (-β)) := by ring
              _ = M * (2 : ℝ) ^ d * τ ^ ((1 - H) * (d : ℝ) - β) := by
                  rw [← Real.rpow_add hτ0, ← sub_eq_add_neg]
    have hcompl : ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ, g z ≤
        ENNReal.ofReal (M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
          τ ^ ((1 - H) * (d : ℝ) - β)) := by
      have hpt : ∀ z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ,
          g z ≤ ENNReal.ofReal (M * τ ^ (-β * H)) * edist z 0 ^ (-β) := fun z _ ↦ by
        calc g z = edist (WithLp.toLp 2 (τ, τ ^ H • z)) 0 ^ (-β) *
                ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) := rfl
          _ ≤ (ENNReal.ofReal (τ ^ (-β * H)) * edist z 0 ^ (-β)) * ENNReal.ofReal M := by
              gcongr
              · exact edist_toLp_smul_rpow_neg_le hτ0 hβ0 z
              · exact hM z
          _ = ENNReal.ofReal (M * τ ^ (-β * H)) * edist z 0 ^ (-β) := by
              rw [ENNReal.ofReal_mul hM_pos.le]; ring
      calc ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ, g z
          ≤ ENNReal.ofReal (M * τ ^ (-β * H)) *
              ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ, edist z 0 ^ (-β) :=
            (setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl hpt).trans_eq
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal (M * τ ^ (-β * H)) * ENNReal.ofReal ((2 : ℝ) ^ (2 * d) *
              (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ * r₀ ^ ((d : ℝ) - β)) := by
            gcongr; exact lintegral_norm_rpow_neg_compl_ball_le_fbm hβd hr₀_pos
        _ = ENNReal.ofReal (M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
              τ ^ ((1 - H) * (d : ℝ) - β)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            dsimp [r₀]; rw [← Real.rpow_mul hτ0.le]
            calc M * τ ^ (-β * H) *
                  ((2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
                    τ ^ ((1 - H) * ((d : ℝ) - β)))
                = M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
                    (τ ^ (-β * H) * τ ^ ((1 - H) * ((d : ℝ) - β))) := by ring
              _ = M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
                    τ ^ ((1 - H) * (d : ℝ) - β) := by
                  rw [← Real.rpow_add hτ0]; congr 2; ring
    have hτ_le : τ ^ ((1 - H) * (d : ℝ) - β) ≤ τ ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by linarith)
    calc ∫⁻ z, g z
        = (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀, g z) +
            ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ, g z :=
          (lintegral_add_compl g Metric.isOpen_ball.measurableSet).symm
      _ ≤ ENNReal.ofReal (M * (2 : ℝ) ^ d * τ ^ ((1 - H) * (d : ℝ) - β)) +
            ENNReal.ofReal (M * (2 : ℝ) ^ (2 * d) * (1 - (2 : ℝ) ^ ((d : ℝ) - β))⁻¹ *
              τ ^ ((1 - H) * (d : ℝ) - β)) := add_le_add hball hcompl
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal (τ ^ ((1 - H) * (d : ℝ) - β)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [C₀]; ring
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal τ ^ (-γ) := by
          rw [ENNReal.ofReal_rpow_of_pos hτ0]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hτ_le) _

/-- **Xiao's Euclidean graph Hausdorff dimension lower bound (`[X95]`, Theorem 2.1)**: for
`d ≥ 1` (`[NeZero d]`), `H ∈ (0, 1]`, independent fractional Brownian motions
`B : Fin d → ℝ≥0 → Ω → ℝ` of Hurst index `H`, and any Borel set `T ⊆ [0, ∞)`, almost surely
`min (ENNReal.ofReal (1 / H) * dimH T) (dimH T + ENNReal.ofReal ((1 - H) * d)) ≤`
`dimH (graphOn (B^H · ω) T)`. -/
theorem thm_fbm_graph_dimH_lower_ennreal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P,
      min (ENNReal.ofReal (1 / H) * dimH T) (dimH T + ENNReal.ofReal ((1 - H) * d)) ≤
        dimH (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T) := by
  have : IsProbabilityMeasure P := (hB ⟨0, NeZero.pos d⟩).isProbabilityMeasure
  choose B' hB'_cont hB'_meas hB'_unc hB'_ae hB'_fbm using
    fun i : Fin d ↦ exists_measurable_continuous_modification_fbm (hB i)
  have hIndep' : iIndepFun (fun i ω (t : ℝ≥0) ↦ B' i t ω) P :=
    hIndep.congr fun i ↦ (hB'_ae i).mono fun ω hω ↦ (funext hω).symm
  have hae_B : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ t : ℝ≥0, B' i t ω = B i t ω :=
    ae_all_iff.mpr hB'_ae
  let L : ℝ := min ((dimH T).toReal / H) ((dimH T).toReal + (1 - H) * d)
  have hL_eq : min (ENNReal.ofReal (1 / H) * dimH T) (dimH T + ENNReal.ofReal ((1 - H) * d)) =
      ENNReal.ofReal L := by
    have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
    have h1H : 0 ≤ 1 / H := one_div_nonneg.mpr hH0.le
    have h1sub : 0 ≤ (1 - H) * d := mul_nonneg (sub_nonneg.mpr hH1) (Nat.cast_nonneg d)
    rw [← ENNReal.ofReal_toReal hT_top, ← ENNReal.ofReal_mul h1H,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg h1sub, ← ENNReal.ofReal_min]
    congr 1
    dsimp only [L]
    rw [one_div_mul_eq_div]
  have hrat : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < L →
      ∀ᵐ ω ∂P, ENNReal.ofReal (q : ℝ) ≤
        dimH (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B' i (Real.toNNReal t) ω) T) := by
    intro q hq0 hqL
    let β : ℝ := if (q : ℝ) = (d : ℝ) then min ((d : ℝ) + 1 / 2) (((d : ℝ) + L) / 2) else (q : ℝ)
    have hq_le_β : (q : ℝ) ≤ β := by
      dsimp [β]
      split_ifs with h
      · rw [h]; exact le_min (by linarith) (by linarith [h ▸ hqL])
      · exact le_rfl
    have hβ0 : 0 < β := hq0.trans_le hq_le_β
    have hβ_lt_L : β < L := by
      dsimp [β]
      split_ifs with h
      · exact (min_le_right _ _).trans_lt (by linarith [h ▸ hqL])
      · exact hqL
    have hβ_ne_d : β ≠ (d : ℝ) := by
      dsimp [β]
      split_ifs with h
      · have hlt : (d : ℝ) < min ((d : ℝ) + 1 / 2) (((d : ℝ) + L) / 2) :=
          lt_min (by linarith) (by linarith [h ▸ hqL])
        exact hlt.ne'
      · exact h
    have hβ_div : β < (dimH T).toReal / H := hβ_lt_L.trans_le (min_le_left _ _)
    have hβ_add : β < (dimH T).toReal + (1 - H) * d := hβ_lt_L.trans_le (min_le_right _ _)
    have hβH_lt : β * H < (dimH T).toReal := (lt_div_iff₀ hH0).mp hβ_div
    have hβd_lt : β - (1 - H) * d < (dimH T).toReal := by linarith
    let m₀ : ℝ := max (β * H) (β - (1 - H) * d)
    let γ : ℝ := (m₀ + (dimH T).toReal) / 2
    have hm₀_lt : m₀ < (dimH T).toReal := max_lt hβH_lt hβd_lt
    have hβγ₁ : β * H < γ := by
      have : m₀ < γ := by dsimp [γ]; linarith
      exact (le_max_left _ _).trans_lt this
    have hβγ₂ : β - (1 - H) * d < γ := by
      have : m₀ < γ := by dsimp [γ]; linarith
      exact (le_max_right _ _).trans_lt this
    have hγ0 : 0 < γ := (mul_pos hβ0 hH0).trans hβγ₁
    have hγ_lt : ENNReal.ofReal γ < dimH T := by
      rw [← ENNReal.ofReal_toReal (Real.dimH_lt_top T).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (hγ0.trans (by dsimp [γ]; linarith))).mpr
        (by dsimp [γ]; linarith)
    have hT_un : (⋃ n : ℕ, T ∩ Icc (n : ℝ) ((n : ℝ) + 1)) = T := by
      ext t; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
      refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ?_⟩
      refine ⟨⌊t⌋₊, ht, Nat.floor_le (hT0 ht), (Nat.lt_floor_add_one t).le⟩
    have hdim_un : (⨆ n : ℕ, dimH (T ∩ Icc (n : ℝ) ((n : ℝ) + 1))) = dimH T := by
      conv_rhs => rw [← hT_un, dimH_iUnion]
    obtain ⟨n, hn_dim⟩ := lt_iSup_iff.mp (hdim_un.symm ▸ hγ_lt)
    let Tn : Set ℝ := T ∩ Icc (n : ℝ) ((n : ℝ) + 1)
    have hTn_m : MeasurableSet Tn := hT.inter measurableSet_Icc
    have hcap_pos : 0 < rieszCapacity γ Tn :=
      rieszCapacity_pos_of_ofReal_lt_dimH_of_innerProductSpace hTn_m.analyticSet hn_dim
    obtain ⟨ν, hνAc, hνE⟩ := rieszCapacity_pos_iff_exists_probabilityMeasure.mp hcap_pos
    have hν_Tn : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Tn := ae_iff.mpr hνAc
    have hν_diag : ∀ᵐ p ∂((ν : Measure ℝ).prod (ν : Measure ℝ)), p.1 ≠ p.2 := by
      have hlint_prod : ∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ (-γ) ∂((ν : Measure ℝ).prod ν) < ⊤ := by
        rw [lintegral_prod _ (measurable_edist.pow_const (-γ)).aemeasurable]
        simpa [rieszKernelEnergy_eq_lintegral] using hνE
      filter_upwards [ae_lt_top' (measurable_edist.pow_const (-γ)).aemeasurable
        hlint_prod.ne] with p hp
      intro heq
      rw [heq, edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hγ0)] at hp
      exact hp.ne rfl
    obtain ⟨C₀, hC₀_pos, hker⟩ := fbm_expected_riesz_kernel_le hβ0 hβ_ne_d hβγ₁ hβγ₂
    let B'vec : ℝ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ WithLp.toLp 2 fun i : Fin d ↦ B' i (Real.toNNReal t) ω
    let Φ : Ω → ℝ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
      fun ω t ↦ WithLp.toLp 2 (t, B'vec t ω)
    have hΦ_meas : ∀ ω, Measurable (Φ ω) := fun ω ↦
      (WithLp.prod_continuous_toLp 2 ℝ _).measurable.comp
        (measurable_id.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp
          (continuous_pi fun i ↦ (hB'_cont i ω).comp continuous_real_toNNReal).measurable))
    have hΦ_unc : Measurable (fun u : Ω × ℝ ↦ Φ u.1 u.2) :=
      (WithLp.prod_continuous_toLp 2 ℝ _).measurable.comp
        (measurable_snd.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun i ↦ (hB'_unc i).comp
            ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst))))
    have hF_meas : Measurable (fun u : Ω × ℝ × ℝ ↦ edist (Φ u.1 u.2.1) (Φ u.1 u.2.2) ^ (-β)) :=
      ((hΦ_unc.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).edist
        (hΦ_unc.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).pow_const
        (-β)
    have hslice : ∀ s t : ℝ, s ∈ Tn → t ∈ Tn → s ≠ t →
        (∫⁻ ω, edist (Φ ω t) (Φ ω s) ^ (-β) ∂P) ≤ ENNReal.ofReal C₀ * edist t s ^ (-γ) := by
      intro s t hs ht hne
      have hs0 : 0 ≤ s := hT0 hs.1
      have ht0 : 0 ≤ t := hT0 ht.1
      have hτ0 : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hτ1 : |t - s| ≤ 1 := by
        have hs_lo : (n : ℝ) ≤ s := hs.2.1
        have hs_hi : s ≤ (n : ℝ) + 1 := hs.2.2
        have ht_lo : (n : ℝ) ≤ t := ht.2.1
        have ht_hi : t ≤ (n : ℝ) + 1 := ht.2.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hrew : ∀ ω, edist (Φ ω t) (Φ ω s) ^ (-β) =
          edist (WithLp.toLp 2 (|t - s|, B'vec t ω - B'vec s ω)) 0 ^ (-β) := fun ω ↦ by
        rw [edist_dist, edist_dist]
        congr 2
        rw [dist_eq_norm, dist_zero_right, WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        simp only [Φ, WithLp.sub_fst, WithLp.toLp_fst, WithLp.sub_snd, WithLp.toLp_snd,
          Real.norm_eq_abs, sq_abs, abs_abs]
      simp_rw [hrew]
      let k : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun v ↦ edist (WithLp.toLp 2 (|t - s|, v)) 0 ^ (-β)
      have hk_m : Measurable k :=
        (((WithLp.prod_continuous_toLp 2 ℝ _).comp
          (continuous_const.prodMk continuous_id)).measurable.edist measurable_const).pow_const
          (-β)
      have hV_m : Measurable (fun ω ↦ B'vec t ω - B'vec s ω) :=
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun i ↦ hB'_meas i _)).sub
          ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ hB'_meas i _))
      have hsmul_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ |t - s| ^ H • z) :=
        (continuous_const_smul (|t - s| ^ H)).measurable
      have hden_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z)) :=
        (measurable_stableTimeOneDensity zero_lt_two le_rfl (by norm_num)).ennreal_ofReal
      have hks_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ k (|t - s| ^ H • z)) :=
        hk_m.comp hsmul_m
      calc ∫⁻ ω, k (B'vec t ω - B'vec s ω) ∂P
          = ∫⁻ v, k v ∂(P.map (fun ω ↦ B'vec t ω - B'vec s ω)) :=
            (lintegral_map hk_m hV_m).symm
        _ = ∫⁻ v, k v ∂((volume.withDensity fun y : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) y)).map
              (fun z ↦ |t - s| ^ H • z)) := by
            rw [← fbmVec_sub_law hH0 hB'_fbm hIndep' hB'_meas hs0 ht0]; rfl
        _ = ∫⁻ z, k (|t - s| ^ H • z) ∂(volume.withDensity fun y : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) y)) := lintegral_map hk_m hsmul_m
        _ = ∫⁻ z, edist (WithLp.toLp 2 (|t - s|, |t - s| ^ H • z)) 0 ^ (-β) *
              ENNReal.ofReal (stableTimeOneDensity d 2 (1 / 2) z) := by
            rw [lintegral_withDensity_eq_lintegral_mul _ hden_m hks_m]
            exact lintegral_congr fun z ↦ mul_comm _ _
        _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal |t - s| ^ (-γ) := hker hτ0 hτ1
        _ = ENNReal.ofReal C₀ * edist t s ^ (-γ) := by rw [edist_dist, Real.dist_eq]
    have hF_int_lt : ∫⁻ ω, ∫⁻ p : ℝ × ℝ, edist (Φ ω p.1) (Φ ω p.2) ^ (-β)
          ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) ∂P < ⊤ := by
      have hswap : (∫⁻ ω, ∫⁻ p : ℝ × ℝ, edist (Φ ω p.1) (Φ ω p.2) ^ (-β)
            ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) ∂P) =
          ∫⁻ p : ℝ × ℝ, ∫⁻ ω, edist (Φ ω p.1) (Φ ω p.2) ^ (-β) ∂P
            ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) :=
        lintegral_lintegral_swap hF_meas.aemeasurable
      calc ∫⁻ ω, ∫⁻ p : ℝ × ℝ, edist (Φ ω p.1) (Φ ω p.2) ^ (-β)
            ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) ∂P
          = ∫⁻ p : ℝ × ℝ, ∫⁻ ω, edist (Φ ω p.1) (Φ ω p.2) ^ (-β) ∂P
              ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) := hswap
        _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal C₀ * edist p.1 p.2 ^ (-γ)
              ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
            refine lintegral_mono_ae ?_
            have hfst : ∀ᵐ p ∂((ν : Measure ℝ).prod (ν : Measure ℝ)), p.1 ∈ Tn :=
              Measure.quasiMeasurePreserving_fst.ae hν_Tn
            have hsnd : ∀ᵐ p ∂((ν : Measure ℝ).prod (ν : Measure ℝ)), p.2 ∈ Tn :=
              Measure.quasiMeasurePreserving_snd.ae hν_Tn
            filter_upwards [hfst, hsnd, hν_diag] with ⟨t, s⟩ ht hs hne
            exact hslice s t hs ht hne.symm
        _ = ENNReal.ofReal C₀ *
              ∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ (-γ) ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal C₀ * rieszKernelEnergy (ν : Measure ℝ) γ := by
            rw [lintegral_prod _ (measurable_edist.pow_const (-γ)).aemeasurable,
              rieszKernelEnergy_eq_lintegral]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνE
    have hE_ae : ∀ᵐ ω ∂P, rieszKernelEnergy ((ν : Measure ℝ).map (Φ ω)) β < ⊤ := by
      have hfin := ae_lt_top' (hF_meas.lintegral_prod_right'
        (ν := (ν : Measure ℝ).prod (ν : Measure ℝ))).aemeasurable hF_int_lt.ne
      filter_upwards [hfin] with ω hω
      have hle1 : rieszKernelEnergy ((ν : Measure ℝ).map (Φ ω)) β ≤
          ∫⁻ t : ℝ, ∫⁻ s : ℝ, edist (Φ ω t) (Φ ω s) ^ (-β) ∂(ν : Measure ℝ) ∂(ν : Measure ℝ) := by
        rw [rieszKernelEnergy_def]
        exact kernelEnergy_map_le (hΦ_meas ω).aemeasurable _
      have hle2 : (∫⁻ t : ℝ, ∫⁻ s : ℝ, edist (Φ ω t) (Φ ω s) ^ (-β)
            ∂(ν : Measure ℝ) ∂(ν : Measure ℝ)) =
          ∫⁻ p : ℝ × ℝ, edist (Φ ω p.1) (Φ ω p.2) ^ (-β)
            ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) :=
        (lintegral_prod _
          (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
      exact (hle1.trans_eq hle2).trans_lt hω
    filter_upwards [hE_ae] with ω hEω
    let μω : ProbabilityMeasure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
      ⟨(ν : Measure ℝ).map (Φ ω),
        (Measure.isProbabilityMeasure_map_iff (hΦ_meas ω).aemeasurable).mpr inferInstance⟩
    have hB'vec_cont : Continuous (fun t : ℝ ↦ B'vec t ω) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (hB'_cont i ω).comp continuous_real_toNNReal)
    have hgr_m : MeasurableSet (graphOn (B'vec · ω) T) := by
      have heq : graphOn (B'vec · ω) T = (WithLp.fst ⁻¹' T) ∩
          {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) | B'vec p.fst ω - p.snd = 0} := by
        ext p
        simp only [mem_graphOn_iff, mem_inter_iff, mem_preimage, mem_ofPred_eq, sub_eq_zero]
      rw [heq]
      exact ((WithLp.continuous_fst 2 ℝ _).measurable hT).inter
        (((hB'vec_cont.comp (WithLp.continuous_fst 2 ℝ _)).sub
          (WithLp.continuous_snd 2 ℝ _)).measurable (measurableSet_singleton 0))
    have hμω_ac : (μω : Measure _) (graphOn (B'vec · ω) T)ᶜ = 0 := by
      change ((ν : Measure ℝ).map (Φ ω)) (graphOn (B'vec · ω) T)ᶜ = 0
      rw [Measure.map_apply (hΦ_meas ω) hgr_m.compl]
      refine measure_mono_null
        (show _ ⊆ Tnᶜ from fun t ht_not ht_Tn ↦ ht_not (mem_graphOn_iff.mpr ⟨ht_Tn.1, rfl⟩))
        hνAc
    have hcap_ω : 0 < rieszCapacity β (graphOn (B'vec · ω) T) :=
      rieszCapacity_pos_iff_exists_probabilityMeasure.mpr ⟨μω, hμω_ac, hEω⟩
    have hdim_β := ofReal_le_dimH_of_rieszCapacity_pos hgr_m.analyticSet hcap_ω
    exact (ENNReal.ofReal_le_ofReal hq_le_β).trans hdim_β
  have hae_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < L →
      ENNReal.ofReal (q : ℝ) ≤
        dimH (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B' i (Real.toNNReal t) ω) T) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < L
      · filter_upwards [hrat q hq.1 hq.2] with ω hω _ _
        exact hω
      · exact ae_of_all P fun _ hq0 hqL ↦ False.elim (hq ⟨hq0, hqL⟩)
  filter_upwards [hae_B, hae_rat] with ω hB_eq hq_bd
  have hgr_eq : graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B' i (Real.toNNReal t) ω) T =
      graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T := by
    congr 1; ext t i
    simp [hB_eq i (Real.toNNReal t)]
  rw [← hgr_eq, hL_eq]
  set D := dimH (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B' i (Real.toNNReal t) ω) T)
  rcases le_or_gt L 0 with hL0 | hL0
  · rw [ENNReal.ofReal_eq_zero.mpr hL0]
    exact zero_le
  · by_cases hD : D = ⊤
    · simp [hD]
    · rw [← ENNReal.ofReal_toReal hD]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra! hlt
      obtain ⟨q, hqr, hqL⟩ := exists_rat_btwn hlt
      have hqpos : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt hqr
      have hqD := ENNReal.toReal_mono hD (hq_bd q hqpos hqL)
      rw [ENNReal.toReal_ofReal hqpos.le] at hqD
      linarith

/-- **Xiao's Euclidean graph Hausdorff dimension theorem (`[X95]`, Theorem 2.1)**: for
`d ≥ 1` (`[NeZero d]`), `H ∈ (0, 1]`, independent fractional Brownian motions
`B : Fin d → ℝ≥0 → Ω → ℝ` of Hurst index `H`, and any Borel set `T ⊆ [0, ∞)`, almost surely
`dimH (graphOn (B^H · ω) T) =`
`min (ENNReal.ofReal (1 / H) * dimH T) (dimH T + ENNReal.ofReal ((1 - H) * d))`. -/
theorem thm_fbm_graph_dimH_ennreal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P,
      dimH (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T) =
        min (ENNReal.ofReal (1 / H) * dimH T) (dimH T + ENNReal.ofReal ((1 - H) * d)) := by
  have hα1 : 1 ≤ 1 / H := (one_le_div hH0).mpr hH1
  filter_upwards [thm_fbm_graph_dimH_lower_ennreal hH0 hH1 hB hIndep hT hT0,
    remark_fbm_parabolicHausdorffDim_graph_le hH0 hH1 hB hT0] with ω hlo hpar_up
  refine le_antisymm ?_ hlo
  have hgen := dimH_le_min_parabolicHausdorffDim_of_one_le hα1
    (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T)
  rw [one_div_one_div] at hgen
  have h1 : parabolicHausdorffDim d (1 / H)
      (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T) ≤
      ENNReal.ofReal (1 / H) * dimH T := hpar_up
  have h2 : ENNReal.ofReal H * parabolicHausdorffDim d (1 / H)
        (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T) +
      ENNReal.ofReal ((1 - H) * d) ≤ dimH T + ENNReal.ofReal ((1 - H) * d) := by
    refine add_le_add ?_ le_rfl
    calc ENNReal.ofReal H * parabolicHausdorffDim d (1 / H)
          (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T)
        ≤ ENNReal.ofReal H * (ENNReal.ofReal (1 / H) * dimH T) := by gcongr
      _ = dimH T := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hH0.le, mul_one_div_cancel hH0.ne',
            ENNReal.ofReal_one, one_mul]
  exact hgen.trans (min_le_min h1 h2)

/-- Real-valued form of Xiao's Euclidean graph Hausdorff dimension theorem (`[X95]`, Theorem 2.1)
for `d`-dimensional fractional Brownian motion (`[NeZero d]`, `H ∈ (0, 1]`). -/
theorem thm_fbm_graph_dimH {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T)).toReal =
        min ((dimH T).toReal / H) ((dimH T).toReal + (1 - H) * d) := by
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  have hmul_top : ENNReal.ofReal (1 / H) * dimH T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_top
  have hadd_top : dimH T + ENNReal.ofReal ((1 - H) * d) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hT_top, ENNReal.ofReal_ne_top⟩
  have h1sub : 0 ≤ (1 - H) * d := mul_nonneg (sub_nonneg.mpr hH1) (Nat.cast_nonneg d)
  filter_upwards [thm_fbm_graph_dimH_ennreal hH0 hH1 hB hIndep hT hT0] with ω hω
  rw [hω, ENNReal.toReal_inf hmul_top hadd_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hH0.le), one_div_mul_eq_div,
    ENNReal.toReal_add hT_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h1sub]

/-! ### Remark 7.3: Parabolic and Peres–Sousi Graph Dimension of Fractional Brownian Motion -/

/-- **Remark 7.3 (extended-real form)**: for `d ≥ 1` (`[NeZero d]`), Hurst index `H ∈ (0, 1]`,
independent fractional Brownian motions `B : Fin d → ℝ≥0 → Ω → ℝ`, and any Borel set `T ⊆ [0, ∞)`,
almost surely
`parabolicHausdorffDim d (1 / H) (graphOn (B^H · ω) T) = ENNReal.ofReal (1 / H) * dimH T`. -/
theorem remark_fbm_parabolicHausdorffDim_graph_ennreal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P,
      parabolicHausdorffDim d (1 / H)
          (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T) =
        ENNReal.ofReal (1 / H) * dimH T := by
  have hα0 : 0 < 1 / H := one_div_pos.mpr hH0
  have hα1 : 1 ≤ 1 / H := (one_le_div hH0).mpr hH1
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  have hrhs_top : ENNReal.ofReal (1 / H) * dimH T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_top
  filter_upwards [remark_fbm_parabolicHausdorffDim_graph_le hH0 hH1 hB hT0,
    thm_fbm_graph_dimH hH0 hH1 hB hIndep hT hT0] with ω hup hgraph
  let g : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω
  have hψ_top : parabolicHausdorffDim d (1 / H) (graphOn g T) ≠ ⊤ :=
    parabolicHausdorffDim_ne_top hα0 _
  rw [← ENNReal.ofReal_toReal hψ_top, ← ENNReal.ofReal_toReal hrhs_top]
  have hup_r : (parabolicHausdorffDim d (1 / H) (graphOn g T)).toReal ≤ (dimH T).toReal / H := by
    have h := ENNReal.toReal_mono hrhs_top hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le, one_div_mul_eq_div] at h
  have hgen := (general_upper_bound_hausdorff_one_le hα1 (graphOn g T)).1
  have h1sub : (1 - 1 / (1 / H)) * d = (1 - H) * d := by rw [one_div_one_div]
  have hlo_r : (dimH T).toReal / H ≤ (parabolicHausdorffDim d (1 / H) (graphOn g T)).toReal := by
    rcases le_total ((dimH T).toReal / H) d with hle | hge
    · have hmin : min ((dimH T).toReal / H) ((dimH T).toReal + (1 - H) * d) =
          (dimH T).toReal / H := by
        refine min_eq_left ?_
        have hid : (dimH T).toReal + (1 - H) * d - (dimH T).toReal / H =
            (1 - H) * (d - (dimH T).toReal / H) := by
          field_simp [hH0.ne']; ring
        linarith [mul_nonneg (sub_nonneg.mpr hH1) (sub_nonneg.mpr hle)]
      rw [hgraph, hmin] at hgen
      exact hgen.trans (min_le_left _ _)
    · have hmin : min ((dimH T).toReal / H) ((dimH T).toReal + (1 - H) * d) =
          (dimH T).toReal + (1 - H) * d := by
        refine min_eq_right ?_
        have hid : (dimH T).toReal / H - ((dimH T).toReal + (1 - H) * d) =
            (1 - H) * ((dimH T).toReal / H - d) := by
          field_simp [hH0.ne']; ring
        linarith [mul_nonneg (sub_nonneg.mpr hH1) (sub_nonneg.mpr hge)]
      rw [hgraph, hmin] at hgen
      have hcomp := hgen.trans (min_le_right _ _)
      rw [h1sub, one_div_one_div] at hcomp
      have hmul : (dimH T).toReal ≤ H * (parabolicHausdorffDim d (1 / H) (graphOn g T)).toReal := by
        linarith
      exact (div_le_iff₀ hH0).mpr (by linarith)
  have hrhs_r : (ENNReal.ofReal (1 / H) * dimH T).toReal = (dimH T).toReal / H := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le, one_div_mul_eq_div]
  exact congrArg ENNReal.ofReal (le_antisymm (hrhs_r ▸ hup_r) (hrhs_r ▸ hlo_r))

/-- **Remark 7.3 (real-valued form)**: for `d ≥ 1` (`[NeZero d]`), Hurst index `H ∈ (0, 1]`,
independent fractional Brownian motions `B : Fin d → ℝ≥0 → Ω → ℝ`, and any Borel set `T ⊆ [0, ∞)`,
almost surely
`(parabolicHausdorffDim d (1 / H) (graphOn (B^H · ω) T)).toReal = (dimH T).toReal / H`. -/
theorem remark_fbm_parabolicHausdorffDim_graph {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P,
      (parabolicHausdorffDim d (1 / H)
          (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T)).toReal =
        (dimH T).toReal / H := by
  filter_upwards [remark_fbm_parabolicHausdorffDim_graph_ennreal hH0 hH1 hB hIndep hT hT0]
    with ω hω
  rw [hω, ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_div_nonneg.mpr hH0.le), one_div_mul_eq_div]

/-- **Remark 7.3 (Peres–Sousi form)**: under the hypotheses of
`remark_fbm_parabolicHausdorffDim_graph_ennreal`, almost surely
`peresSousiDim d H (graphOn (B^H · ω) T) = dimH T`. -/
theorem remark_fbm_peresSousiDim_graph {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P,
      peresSousiDim d H
          (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T) =
        dimH T := by
  have hH_ne : ENNReal.ofReal H ≠ 0 := (ENNReal.ofReal_pos.mpr hH0).ne'
  have hα1 : 1 ≤ 1 / H := (one_le_div hH0).mpr hH1
  filter_upwards [remark_fbm_parabolicHausdorffDim_graph_ennreal hH0 hH1 hB hIndep hT hT0]
    with ω hω
  have hrel := prop_parabolicHausdorffDim_alpha_eq_div_peresSousiDim hα1
    (graphOn (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) T)
  rw [one_div_one_div] at hrel
  rw [hrel] at hω
  have hmul := congrArg (ENNReal.ofReal H * ·) hω
  rw [ENNReal.mul_div_cancel hH_ne ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul hH0.le, mul_one_div_cancel hH0.ne', ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-! ### Intended-Domain Non-Vacuity Witness (`d`-Dimensional Product Fractional Brownian Motion) -/

/-- Non-vacuity witness for Remark 7.3 and Xiao's graph dimension theorem: for every `d ≥ 1`
(`[NeZero d]`) and Hurst index `H ∈ (0, 1]`, there exists a probability measure `P` on the
`[Nontrivial]` canonical product path space `Fin d → ℝ≥0 → ℝ` and coordinate processes `B`
that are independent fractional Brownian motions of Hurst index `H`, satisfying both
`remark_fbm_parabolicHausdorffDim_graph` and `thm_fbm_graph_dimH` over `T = Icc 0 1`. -/
theorem canonicalFbm_remark_witness (d : ℕ) [NeZero d] {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (Fin d → ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (B : Fin d → ℝ≥0 → (Fin d → ℝ≥0 → ℝ) → ℝ),
      (∀ i : Fin d, IsFractionalBrownianMotion H (B i) P) ∧
      iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P ∧
      (∀ᵐ ω ∂P,
        (parabolicHausdorffDim d (1 / H) (graphOn
          (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) (Icc 0 1))).toReal =
          1 / H) ∧
      (∀ᵐ ω ∂P,
        (dimH (graphOn
          (fun t ↦ WithLp.toLp 2 fun i : Fin d ↦ B i (Real.toNNReal t) ω) (Icc 0 1))).toReal =
          min (1 / H) (1 + (1 - H) * d)) := by
  obtain ⟨P₁, _, X₁, hX₁_fbm, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion hH0 hH1
  obtain ⟨X'₁, hX'₁_cont, hX'₁_meas, _, _, hX'₁_fbm⟩ :=
    exists_measurable_continuous_modification_fbm hX₁_fbm
  let P : Measure (Fin d → ℝ≥0 → ℝ) := Measure.pi fun _ : Fin d ↦ P₁
  let B : Fin d → ℝ≥0 → (Fin d → ℝ≥0 → ℝ) → ℝ := fun i t ω ↦ X'₁ t (ω i)
  have hB_fbm : ∀ i : Fin d, IsFractionalBrownianMotion H (B i) P := fun i ↦ by
    have hmp : MeasurePreserving (Function.eval i) P P₁ := measurePreserving_eval _ i
    refine
      { isGaussianProcess := { hasGaussianLaw := fun J ↦ ?_ }
        integral_eval := fun t ↦ by
          change ∫ ω, X'₁ t (Function.eval i ω) ∂P = 0
          rw [← integral_map hmp.measurable.aemeasurable (hX'₁_meas t).aestronglyMeasurable,
            hmp.map_eq, hX'₁_fbm.integral_eval t]
        covariance_eval := fun s t ↦ by
          change cov[fun ω ↦ X'₁ s (Function.eval i ω),
            fun ω ↦ X'₁ t (Function.eval i ω); P] = fbmCov H s t
          rw [← covariance_map_fun (hX'₁_meas s).aestronglyMeasurable
              (hX'₁_meas t).aestronglyMeasurable hmp.measurable.aemeasurable,
            hmp.map_eq, hX'₁_fbm.covariance_eval s t]
        ae_continuous := Eventually.of_forall fun ω ↦ hX'₁_cont (ω i) }
    have hgl := hX'₁_fbm.isGaussianProcess.hasGaussianLaw J
    have hm_eval : Measurable (fun f : ℝ≥0 → ℝ ↦ J.restrict fun x ↦ X'₁ x f) :=
      measurable_pi_iff.mpr fun t ↦ hX'₁_meas t.1
    refine ⟨(hm_eval.comp hmp.measurable).aemeasurable, ?_⟩
    have hmap : P.map (fun ω ↦ J.restrict fun x ↦ B i x ω) =
        P₁.map (fun f ↦ J.restrict fun x ↦ X'₁ x f) := by
      change P.map ((fun f ↦ J.restrict fun x ↦ X'₁ x f) ∘ Function.eval i) = _
      rw [← Measure.map_map hm_eval hmp.measurable, hmp.map_eq]
    rw [hmap]
    exact hgl.isGaussian_map
  have hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ B i t ω) P :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ path t ↦ X'₁ t path)
      (fun _ ↦ measurable_pi_iff.mpr hX'₁_meas)
  have hdimT : (dimH (Icc (0 : ℝ) 1)).toReal = 1 := by
    have h1 : dimH (Icc (0 : ℝ) 1) = 1 := by
      rw [Real.dimH_of_nonempty_interior
          (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩),
        Module.finrank_self, Nat.cast_one]
    rw [h1, ENNReal.toReal_one]
  have hT0 : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun _ ht ↦ ht.1
  have hrem := remark_fbm_parabolicHausdorffDim_graph hH0 hH1 hB_fbm hIndep measurableSet_Icc hT0
  have hxiao := thm_fbm_graph_dimH hH0 hH1 hB_fbm hIndep measurableSet_Icc hT0
  simp only [hdimT] at hrem hxiao
  exact ⟨P, inferInstance, B, hB_fbm, hIndep, hrem, hxiao⟩

end Papers.arxiv_2312_13800


