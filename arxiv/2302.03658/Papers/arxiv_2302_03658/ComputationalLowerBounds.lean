module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03658.LowDegreeUpperBounds
public import Papers.arxiv_2302_03658.LowDegreeConverse

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Computational Lower Bounds and Boundary Counterexamples for Planted Bipartite Detection

This module completes the low-degree and computational-hardness theory for planted bipartite
subgraph detection $\mathsf{PDBS}(n, k_{\mathrm{R}}, k_{\mathrm{L}}, p, q)$ (`arXiv:2302.03658`,
`namespace Papers.arxiv_2302_03658`) under standard Lean axioms (`main.tex`):

1. **Packaged low-degree phase transitions** (Section 3, Theorem 3 `thm:gap`, lines 500–506;
   Remark 1, lines 517–519): `theorem_gap_dense`, `theorem_gap_sparse`, `remark_log_density`.
2. **Computational lower bounds from Hopkins's Low-Degree Conjecture** (Section 3, Corollary 1
   `cor:gap`, lines 508–514): `exists_edgeResample_preimage_plantedBipartite`,
   `corollary_gap_dense_edgeResample`, `corollary_gap_dense`, `corollary_gap_dense_of_Icc`,
   `corollary_gap_logDensity`, and `corollary_gap_sparse`.
3. **Genuine-carrier boundary and discrepancy counterexamples**:
   `counterexample_bipartiteCoverProb_fin4` (`main.tex` lines 1201–1202),
   `counterexample_liminfLogLt_dense` (`main.tex` lines 317, 503), and
   `counterexample_remark_logDensity_boundary` (`main.tex` lines 517–519).
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Finset BigOperators Asymptotics
open SimpleGraph MeasureTheory ProbabilityTheory Asymptotics

/-! ### 1. Packaged Low-Degree Phase Transitions -/

private lemma bernoulliChiSq_isBigO_one_of_Icc {p q : ℕ → unitInterval} {q₀ c : ℝ}
    (hq₀ : 0 < q₀) (hc : c < 1) (hq : ∀ᶠ n in Filter.atTop, q₀ ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ c) :
    (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (1 / (q₀ * (1 - c))) ?_
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  filter_upwards [hq] with n hn
  have hqIoo : (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq₀.trans_le hn.1, hn.2.trans_lt hc⟩
  rw [Real.norm_of_nonneg (bernoulliChiSq_nonneg _ hqIoo), norm_one, mul_one, bernoulliChiSq_def]
  exact div_le_div₀ zero_le_one (by nlinarith [(p n).2.1, (p n).2.2, (q n).2.1, (q n).2.2])
    (mul_pos hq₀ h1c) (mul_le_mul hn.1 (by linarith [hn.2]) h1c.le hqIoo.1.le)

/-- **Dense-regime low-degree phase transition**: `max(kR², kL²) ≪ n` implies `IsLowDegreeHard`
for logarithmic and polylogarithmic degree schedules, whereas `n ≪ max(kR², kL²)` with uniformly
positive `bernoulliChiSq` implies norm divergence at a constant degree `D ≥ 1`. -/
theorem theorem_gap_dense {p q : ℕ → unitInterval} {kR kL : ℕ → ℕ} {q₀ c : ℝ}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hq₀ : 0 < q₀) (hc : c < 1) (hq : ∀ᶠ n in Filter.atTop, q₀ ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ c) :
    (IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ)) →
      (∀ {D : ℕ → ℕ} {C : ℝ}, 0 < C → (∀ᶠ n in Filter.atTop, (D n : ℝ) ≤ C * Real.log (n : ℝ)) →
        IsLowDegreeHard q (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D) ∧
      (∀ {D : ℕ → ℕ} {ε C : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → 0 < C →
        (∀ᶠ n in Filter.atTop, (D n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 + ε)) →
        IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D)) ∧
    ((∃ χ₀ > (0 : ℝ), ∀ᶠ n in Filter.atTop, χ₀ ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ)) →
      IsPolyLess (fun n ↦ (n : ℝ)) (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) →
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop) :=
  ⟨fun hk ↦ ⟨fun hC hD ↦ theorem_gap_dense_upper hq₀ hc hq hk hC hD,
    fun hε hC hD ↦ theorem_gap_dense_upper_polylog hq₀ hc hq hk hε hC hD⟩,
    fun hChiLow hDom ↦ theorem_gap_dense_converse hkPos hSmall
      (hq.mono fun _ hn ↦ ⟨hq₀.trans_le hn.1, hn.2.trans_lt hc⟩)
      hChiLow (bernoulliChiSq_isBigO_one_of_Icc hq₀ hc hq) hDom⟩

/-- **Sparse-regime low-degree phase transition**: for `α ∈ (0, 2]` and `p(n), q(n) = Θ(n^{-α})`,
polynomial comparison of `bernoulliChiSq` against `min (n² / (kR² kL²)) (n / max(kR², kL²))`
separates subpolynomial `IsLowDegreeHard` from constant-degree norm divergence. -/
theorem theorem_gap_sparse {p q : ℕ → unitInterval} {kR kL : ℕ → ℕ} {α : ℝ}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hα : α ∈ Set.Ioc (0 : ℝ) 2)
    (hp : (fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α))) :
    (IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
        (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
          ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))) →
      ∀ {D : ℕ → ℕ}, IsSubpolySeq (fun n ↦ (D n : ℝ)) →
        IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D) ∧
    (IsPolyLess (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)))
        (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) →
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop) :=
  ⟨fun hChi _ hD ↦ theorem_gap_sparse_upper hα hp hq hSmall hChi hD,
    theorem_gap_sparse_converse hkPos hSmall hα hp hq⟩

/-- **Log-density low-degree phase transition**: for `0 < α ≤ β < 2 * α`, `p(n) = Θ(n^{-α})`, and
`q(n) = Θ(n^{-β})`, polynomial comparison of `bernoulliChiSq` separates subpolynomial
`IsLowDegreeHard` from constant-degree norm divergence. -/
theorem remark_log_density {p q : ℕ → unitInterval} {kR kL : ℕ → ℕ} {α β : ℝ}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hα : 0 < α) (hαβ : α ≤ β) (hβ2α : β < 2 * α)
    (hp : (fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-β))) :
    (IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
        (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
          ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))) →
      ∀ {D : ℕ → ℕ}, IsSubpolySeq (fun n ↦ (D n : ℝ)) →
        IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D) ∧
    (IsPolyLess (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)))
        (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) →
      ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop) :=
  ⟨fun hChi _ hD ↦ remark_log_density_upper hα hαβ hβ2α hp.isBigO hq hSmall hChi hD,
    theorem_gap_logDensity_converse hkPos hSmall hα hαβ hβ2α.le hp hq⟩

/-! ### 2. Edge-Resampling Inversion and Conditional Computational Lower Bounds -/

/-- Pre-noise inversion for `edgeResampleMeasure` on `plantedBipartiteMeasure` when
`q(n) ≤ p(n) ≤ c₂ < 1` eventually, scaling `bernoulliChiSq` by `(1 - δ)⁻²`. -/
theorem exists_edgeResample_preimage_plantedBipartite {p q : ℕ → unitInterval} (kR kL : ℕ → ℕ)
    (hqp : ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ (p n : ℝ))
    (hpUp : ∃ c₂ < (1 : ℝ), ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ c₂) :
    ∃ (δ : unitInterval) (pPre : ℕ → unitInterval), (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ᶠ n in Filter.atTop,
        edgeResampleMeasure (q n) δ (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (pPre n) (q n)) =
          plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n) ∧
        bernoulliChiSq (pPre n : ℝ) (q n : ℝ) =
          (1 - (δ : ℝ))⁻¹ ^ 2 * bernoulliChiSq (p n : ℝ) (q n : ℝ) := by
  rcases hpUp with ⟨c₂, hc₂, hpEv⟩
  let c' : ℝ := max c₂ (1 / 2)
  have hc'Lt : c' < 1 := max_lt hc₂ (by norm_num)
  have hc'Ge : 1 / 2 ≤ c' := le_max_right c₂ (1 / 2)
  let δ : unitInterval := ⟨(1 - c') / 2, by linarith, by linarith⟩
  have hδIoo : (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by change 0 < (1 - c') / 2; linarith, by change (1 - c') / 2 < 1; linarith⟩
  have h1δPos : 0 < 1 - (δ : ℝ) := sub_pos.mpr hδIoo.2
  have hc'Lt1δ : c' < 1 - (δ : ℝ) := by change c' < 1 - (1 - c') / 2; linarith
  let raw : ℕ → ℝ := fun n ↦ (q n : ℝ) + ((p n : ℝ) - (q n : ℝ)) / (1 - (δ : ℝ))
  let pPre : ℕ → unitInterval := fun n ↦
    ⟨min 1 (max 0 (raw n)), le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
  refine ⟨δ, pPre, hδIoo, ?_⟩
  filter_upwards [hqp, hpEv] with n hqpn hpn
  have hpnC' : (p n : ℝ) ≤ c' := hpn.trans (le_max_left c₂ (1 / 2))
  have hRaw0 : 0 ≤ raw n := add_nonneg (q n).2.1 (div_nonneg (sub_nonneg.mpr hqpn) h1δPos.le)
  have hRaw1 : raw n ≤ 1 := by
    have hDiv := (div_le_iff₀ h1δPos).mpr (show (p n : ℝ) - (q n : ℝ) ≤
      (1 - (q n : ℝ)) * (1 - (δ : ℝ)) by nlinarith [(q n).2.1, hδIoo.1, hc'Lt1δ, hpnC'])
    dsimp only [raw]; linarith
  have hpPreVal : (pPre n : ℝ) = raw n := by
    change min 1 (max 0 (raw n)) = raw n; rw [max_eq_right hRaw0, min_eq_right hRaw1]
  constructor
  · rw [edgeResampleMeasure_plantedBipartiteMeasure]; congr 1; apply Subtype.ext
    change (1 - (δ : ℝ)) * (pPre n : ℝ) + (δ : ℝ) * (q n : ℝ) = (p n : ℝ)
    rw [hpPreVal]; dsimp only [raw]; field_simp [h1δPos.ne']; ring
  · rw [bernoulliChiSq_def, bernoulliChiSq_def, hpPreVal]
    dsimp only [raw]; field_simp [h1δPos.ne']; ring

private noncomputable def polylogSchedule (n : ℕ) : ℕ := ⌈(Real.log (n : ℝ)) ^ (3 / 2 : ℝ)⌉₊

private lemma polylogSchedule_ge :
    ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ (1 + ε) ≤ (polylogSchedule n : ℝ) :=
  ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun n ↦ by
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]; exact Nat.le_ceil _⟩

private lemma polylogSchedule_eventually_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      (polylogSchedule n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ (1 + (1 / 2 : ℝ)) := by
  filter_upwards [(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hlog1
  dsimp only [Function.comp_def] at hlog1
  have hPow1 : 1 ≤ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := Real.one_le_rpow hlog1 (by norm_num)
  have hCeil := (Nat.ceil_lt_add_one (by linarith : 0 ≤ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ))).le
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]; change (⌈_⌉₊ : ℝ) ≤ _; linarith

private lemma isSubpolySeq_polylogSchedule : IsSubpolySeq (fun n ↦ (polylogSchedule n : ℝ)) := by
  have hLog2 : IsSubpolySeq (fun n : ℕ ↦ 2 * (Real.log (n : ℝ)) ^ 2) := by
    simpa only [sq, mul_assoc] using
      (isSubpolySeq_const 2).mul (isSubpolySeq_log.mul isSubpolySeq_log)
  rw [isSubpolySeq_iff]; intro ε hε
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) (isSubpolySeq_iff.mp hLog2 ε hε)
  filter_upwards [polylogSchedule_eventually_le, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hLe hlog1
  dsimp only [Function.comp_def] at hlog1
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hPowLe := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : 1 + (1 / 2 : ℝ) ≤ 2)
  rw [Real.rpow_two] at hPowLe; linarith

private lemma not_detectors_of_not_rand_and_prob
    {μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    (hProb : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (ν n))
    (hNot : ¬ HasPolyTimeStrongDetector μ ν) :
    ¬ HasPolyTimeStrongDetector μ ν ∧ ¬ HasDetPolyTimeStrongDetector μ ν :=
  ⟨hNot, fun hDet ↦ hNot (hDet.hasPolyTimeStrongDetector hProb)⟩

private lemma not_hasPolyTimeStrongDetector_edgeResample_plantedBipartite
    (hConj : HopkinsLowDegreeConjecture) {p₀ q : ℕ → unitInterval} {kR kL : ℕ → ℕ}
    {δ : unitInterval} (hSum : ∀ᶠ n in Filter.atTop, kR n + kL n ≤ n)
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hHard : IsLowDegreeHard q
      (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p₀ n) (q n)) polylogSchedule) :
    ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ edgeResampleMeasure (q n) δ
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p₀ n) (q n))) :=
  hConj.of_eventually
    (hSum.mono fun _ hn ↦ isProbabilityMeasure_plantedBipartiteMeasure (by simpa using hn) _ _)
    hq hδ (Filter.Eventually.of_forall fun _ ↦
      isVertexPermInvariant_plantedBipartiteMeasure _ _ _ _)
    polylogSchedule_ge hHard

private lemma eventually_sum_le_of_polyLess_max_sq {kR kL : ℕ → ℕ}
    (hk : IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ))) :
    ∀ᶠ n in Filter.atTop, kR n + kL n ≤ n := by
  rcases isPolyLess_iff.mp hk with ⟨δ, hδ, hO⟩
  rcases isBigO_iff'.mp hO with ⟨C₀, hC₀, hBound⟩
  filter_upwards [hBound, Filter.eventually_ge_atTop (Nat.ceil (4 * C₀) + 1)] with n hn hnLarge
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnR0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  have hNorm : max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) ≤ C₀ * (n : ℝ) :=
    hn.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hnR0.le
      (Real.rpow_le_one_of_one_le_of_nonpos hnR1 (by linarith))) hC₀.le)
  have h4C₀ : 4 * C₀ ≤ (n : ℝ) :=
    (Nat.le_ceil (4 * C₀)).trans (by exact_mod_cast (by omega : Nat.ceil (4 * C₀) ≤ n))
  have hSumSq : ((kR n + kL n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_add]; nlinarith [sq_nonneg ((kR n : ℝ) - (kL n : ℝ)),
      (le_max_left _ _).trans hNorm, (le_max_right _ _).trans hNorm]
  exact_mod_cast (sq_le_sq₀ (Nat.cast_nonneg _) hnR0.le).mp hSumSq

/-- **Dense-regime computational lower bound under `δ`-edge resampling** (valid for arbitrary
`p : ℕ → unitInterval`, including `p(n) = 1`) from `HopkinsLowDegreeConjecture`. -/
theorem corollary_gap_dense_edgeResample (hConj : HopkinsLowDegreeConjecture)
    {p q : ℕ → unitInterval} {kR kL : ℕ → ℕ} {δ : unitInterval}
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hChi : (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)))
    (hk : IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ)))
    (hδ : (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ edgeResampleMeasure (q n) δ
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
      ¬ HasDetPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ edgeResampleMeasure (q n) δ
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) := by
  have hSum := eventually_sum_le_of_polyLess_max_sq hk
  have hHard := lowDegreeHard_plantedBipartite_dense_of_chiSq_isBigO hq hChi hk
    (ε := 1 / 2) (by norm_num) two_pos polylogSchedule_eventually_le
  refine not_detectors_of_not_rand_and_prob (hSum.mono fun n hn ↦ ?_)
    (not_hasPolyTimeStrongDetector_edgeResample_plantedBipartite hConj hSum hq hδ hHard)
  have hPlanted := isProbabilityMeasure_plantedBipartiteMeasure (V := Fin n)
    (by simpa using hn) (p n) (q n)
  infer_instance

/-- **Dense-regime computational lower bound**: assuming `HopkinsLowDegreeConjecture`, when
`q(n) ∈ (0, 1)`, `bernoulliChiSq = O(1)`, `q(n) ≤ p(n) ≤ c₂ < 1` eventually, and
`max(kR², kL²) ≪ n`, neither randomized nor deterministic poly-time strong detection succeeds. -/
theorem corollary_gap_dense (hConj : HopkinsLowDegreeConjecture)
    {p q : ℕ → unitInterval} {kR kL : ℕ → ℕ}
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hChi : (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)))
    (hqp : ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ (p n : ℝ))
    (hpUp : ∃ c₂ < (1 : ℝ), ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ c₂)
    (hk : IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ))) :
    ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) ∧
      ¬ HasDetPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
  rcases exists_edgeResample_preimage_plantedBipartite kR kL hqp hpUp with ⟨δ, pPre, hδ, hPre⟩
  have hChiPre := (hChi.const_mul_left ((1 - (δ : ℝ))⁻¹ ^ 2)).congr'
    (hPre.mono fun _ hn ↦ hn.2.symm) (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hRes := (corollary_gap_dense_edgeResample hConj hq hChiPre hk hδ).1
  rw [HasPolyTimeStrongDetector.congr_eventually (Filter.Eventually.of_forall fun _ ↦ rfl)
    (hPre.mono fun _ hn ↦ hn.1)] at hRes
  exact not_detectors_of_not_rand_and_prob ((eventually_sum_le_of_polyLess_max_sq hk).mono
    fun _ hn ↦ isProbabilityMeasure_plantedBipartiteMeasure (by simpa using hn) _ _) hRes

/-- **Dense-regime computational lower bound under explicit interval bounds**
`0 < q₀ ≤ q(n) ≤ p(n) ≤ c < 1` eventually and `max(kR², kL²) ≪ n`. -/
theorem corollary_gap_dense_of_Icc (hConj : HopkinsLowDegreeConjecture)
    {p q : ℕ → unitInterval} {kR kL : ℕ → ℕ} {q₀ c : ℝ} (hq₀ : 0 < q₀) (hc : c < 1)
    (hBounds : ∀ᶠ n in Filter.atTop, q₀ ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ c)
    (hk : IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ))) :
    ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) ∧
      ¬ HasDetPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) :=
  corollary_gap_dense hConj
    (hBounds.mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨hq₀.trans_le h1, (h2.trans h3).trans_lt hc⟩)
    (bernoulliChiSq_isBigO_one_of_Icc hq₀ hc
      (hBounds.mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.trans h3⟩))
    (hBounds.mono fun _ h ↦ h.2.1) ⟨c, hc, hBounds.mono fun _ h ↦ h.2.2⟩ hk

/-- **Log-density computational lower bound**: assuming `HopkinsLowDegreeConjecture`, for
`0 < α ≤ β < 2 * α`, `p(n) = O(n^{-α})`, `q(n) = Θ(n^{-β})`, `q(n) ≤ p(n)` eventually, and
`bernoulliChiSq ≪ min (n² / (kR² kL²)) (n / max(kR², kL²))`, poly-time strong detection fails. -/
theorem corollary_gap_logDensity (hConj : HopkinsLowDegreeConjecture)
    {p q : ℕ → unitInterval} {kR kL : ℕ → ℕ} {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hβ2α : β < 2 * α)
    (hp : (fun n ↦ (p n : ℝ)) =O[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-β)))
    (hqp : ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ (p n : ℝ))
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hChi : IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)))) :
    ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) ∧
      ¬ HasDetPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
  have hpHalf : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ 1 / 2 :=
    (hp.trans_tendsto ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rcases exists_edgeResample_preimage_plantedBipartite kR kL hqp
    ⟨1 / 2, by norm_num, hpHalf⟩ with ⟨δ, pPre, hδ, hPre⟩
  rcases bernoulliChiSq_isBigO_of_isTheta (hα.trans_le hαβ) hαβ hp hq with ⟨hqIoo, hDecay⟩
  have hDecayPre := (hDecay.const_mul_left ((1 - (δ : ℝ))⁻¹ ^ 2)).congr'
    (hPre.mono fun _ hn ↦ hn.2.symm) (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hChiPre : IsPolyLess (fun n ↦ bernoulliChiSq (pPre n : ℝ) (q n : ℝ))
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))) := by
    rcases isPolyLess_iff.mp hChi with ⟨ε, hε, hO⟩
    exact isPolyLess_iff.mpr ⟨ε, hε, (hO.const_mul_left ((1 - (δ : ℝ))⁻¹ ^ 2)).congr'
      (hPre.mono fun _ hn ↦ hn.2.symm) (Filter.Eventually.of_forall fun _ ↦ rfl)⟩
  have h2k : ∀ᶠ n in Filter.atTop, 2 * max (kR n) (kL n) ≤ n := by
    filter_upwards [hSmall.bound (c := 1 / 2) (by norm_num)] with n hn
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (kR n + kL n : ℝ)),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
    have : 2 * (kR n + kL n) ≤ n := by exact_mod_cast (by push_cast; linarith :
      ((2 * (kR n + kL n) : ℕ) : ℝ) ≤ (n : ℝ))
    omega
  have hSum : ∀ᶠ n in Filter.atTop, kR n + kL n ≤ n := h2k.mono fun _ hn ↦ by omega
  have hRes := not_hasPolyTimeStrongDetector_edgeResample_plantedBipartite hConj hSum hqIoo hδ
    (lowDegreeHard_plantedBipartite_of_chiSq_polyLess hqIoo h2k
      ⟨2 * α - β, by linarith, hDecayPre⟩ hChiPre isSubpolySeq_polylogSchedule)
  rw [HasPolyTimeStrongDetector.congr_eventually (Filter.Eventually.of_forall fun _ ↦ rfl)
    (hPre.mono fun _ hn ↦ hn.1)] at hRes
  exact not_detectors_of_not_rand_and_prob
    (hSum.mono fun _ hn ↦ isProbabilityMeasure_plantedBipartiteMeasure (by simpa using hn) _ _)
    hRes

/-- **Sparse-regime computational lower bound**: assuming `HopkinsLowDegreeConjecture`, for
`α ∈ (0, 2]`, `p(n), q(n) = Θ(n^{-α})`, `q(n) ≤ p(n)` eventually, and
`bernoulliChiSq ≪ min (n² / (kR² kL²)) (n / max(kR², kL²))`, poly-time strong detection fails. -/
theorem corollary_gap_sparse (hConj : HopkinsLowDegreeConjecture)
    {p q : ℕ → unitInterval} {kR kL : ℕ → ℕ} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 2)
    (hp : (fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hqp : ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ (p n : ℝ))
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hChi : IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)))) :
    ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) ∧
      ¬ HasDetPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) :=
  corollary_gap_logDensity hConj hα.1 le_rfl (by linarith [hα.1]) hp.isBigO hq hqp hSmall hChi

/-! ### 3. Genuine-Carrier Boundary and Discrepancy Counterexamples -/

/-- Single-edge cover probability counterexample on `Fin 4` (`kR = 2`, `kL = 1`):
`bipartiteCoverProb (Fin 4) 2 1 {e₀} = 1 / 3`, strictly exceeding `1 / 4`. -/
theorem counterexample_bipartiteCoverProb_fin4 :
    let e₀ : NonDiagPair (Fin 4) := ⟨s(0, 1), by decide⟩
    bipartiteCoverProb (Fin 4) 2 1 {e₀} = 1 / 3 ∧
      ((Nat.choose (4 - 1) (2 - 1) * Nat.choose (4 - 2 - 1) (1 - 1) : ℕ) : ℝ) /
        ((Nat.choose 4 2 * Nat.choose (4 - 2) 1 : ℕ) : ℝ) = 1 / 4 ∧
      (((2 : ℕ).choose 1 * (1 : ℕ).choose 1 : ℕ) : ℝ) /
        (((4 : ℕ).choose 1 * (4 - 2 : ℕ).choose 1 : ℕ) : ℝ) = 1 / 4 ∧
      (1 / 4 : ℝ) < bipartiteCoverProb (Fin 4) 2 1 {e₀} := by
  intro e₀
  have hCov : bipartiteCoverProb (Fin 4) 2 1 {e₀} = 1 / 3 := by
    rw [bipartiteCoverProb_singleton (by omega) (by omega) (by decide) e₀, Fintype.card_fin]
    norm_num
  exact ⟨hCov, by norm_num [Nat.choose], by norm_num [Nat.choose], by rw [hCov]; norm_num⟩

private lemma isLittleO_natCast_of_rpow_le {f : ℕ → ℝ} {θ C : ℝ} (hθ : θ < 1)
    (hf0 : ∀ᶠ n in Filter.atTop, 0 ≤ f n)
    (hf : ∀ᶠ n : ℕ in Filter.atTop, f n ≤ C * (n : ℝ) ^ θ) :
    f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [hf0, hf, ((tendsto_rpow_atTop (by linarith : 0 < 1 - θ)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (C / c),
    Filter.eventually_ge_atTop 1] with n hn0 hnLe hnPow hn1
  dsimp only [Function.comp_def] at hnPow
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg hn0, Real.norm_of_nonneg hnPos.le]
  exact hnLe.trans ((mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hnPow)
    (Real.rpow_nonneg hnPos.le θ)).trans_eq
    (by rw [mul_right_comm, ← Real.rpow_add hnPos, sub_add_cancel, Real.rpow_one, mul_comm]))

/-- **Oscillating `liminf`-dominance counterexample**: sequences satisfying `1 ≤ kR(n), kL(n)`,
`kR(n) + kL(n) = o(n)`, and `IsLiminfLogLt (max (kR²) (kL²)) n` for which `IsLowDegreeHard` fails
at constant degree `D(n) = 1`. -/
theorem counterexample_liminfLogLt_dense :
    ∃ (kR kL : ℕ → ℕ) (p q : ℕ → unitInterval) (D : ℕ → ℕ),
      (∀ n, 1 ≤ kR n ∧ 1 ≤ kL n) ∧
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ))) ∧
      (∀ n, (p n : ℝ) = 3 / 4 ∧ (q n : ℝ) = 1 / 4) ∧
      IsLiminfLogLt (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ)) ∧
      (∀ᶠ n in Filter.atTop, (D n : ℝ) ≤ Real.log (n : ℝ)) ∧
      ¬ IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  let k : ℕ → ℕ := fun n ↦ if Even n then max 1 ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ else 1
  let p : ℕ → unitInterval := fun _ ↦ ⟨3 / 4, by norm_num, by norm_num⟩
  let q : ℕ → unitInterval := fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩
  let D : ℕ → ℕ := fun _ ↦ 1
  have hk1 : ∀ n, 1 ≤ k n := fun n ↦ by dsimp only [k]; split_ifs <;> simp
  have hkLe : ∀ᶠ n : ℕ in Filter.atTop, (k n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have h1Pow : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    dsimp only [k]; split_ifs
    · rw [Nat.cast_max, Nat.cast_one]; exact max_le h1Pow (Nat.floor_le (by positivity))
    · simpa using h1Pow
  have hSmall : (fun n ↦ (k n + k n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)) :=
    isLittleO_natCast_of_rpow_le (θ := 3 / 4) (C := 2) (by norm_num)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) (hkLe.mono fun _ hn ↦ by linarith)
  have hLiminf :
      IsLiminfLogLt (fun n ↦ max ((k n : ℝ) ^ 2) ((k n : ℝ) ^ 2)) (fun n ↦ (n : ℝ)) := by
    rw [isLiminfLogLt_iff]
    let u : ℕ → ℝ := fun n ↦ Real.log (max ((k n : ℝ) ^ 2) ((k n : ℝ) ^ 2)) / Real.log (n : ℝ)
    have huNN : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n :=
      (Filter.eventually_ge_atTop 2).mono fun n hn2 ↦ div_nonneg (Real.log_nonneg (by
        have h1 : (1 : ℝ) ≤ k n := by exact_mod_cast hk1 n
        rw [max_self]; nlinarith)) (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    have huLiminfLe : Filter.liminf u Filter.atTop ≤ 0 := by
      by_contra! hPos
      rcases Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hPos ⟨0, huNN⟩) with
        ⟨N, hN⟩
      have hOdd : ¬ Even (2 * N + 3) := by rw [Nat.even_iff]; omega
      have huZero : u (2 * N + 3) = 0 := by simp [u, k, hOdd]
      exact (lt_irrefl (0 : ℝ)) (huZero ▸ hN (2 * N + 3) (by omega))
    have hvEq1 :
        Filter.liminf (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (n : ℝ)) Filter.atTop = 1 :=
      (tendsto_const_nhds (x := (1 : ℝ)).congr' ((Filter.eventually_ge_atTop 2).mono fun n hn2 ↦
        (div_self (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne').symm)).liminf_eq
    change Filter.liminf u Filter.atTop < _; rw [hvEq1]; linarith
  have hDlog : ∀ᶠ n in Filter.atTop, (D n : ℝ) ≤ Real.log (n : ℝ) := by
    simpa [D] using (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine ⟨k, k, p, q, D, fun n ↦ ⟨hk1 n, hk1 n⟩, hSmall, fun _ ↦ ⟨rfl, rfl⟩, hLiminf, hDlog, ?_⟩
  rintro ⟨C, hC⟩
  have hSumLe : ∀ᶠ n in Filter.atTop, k n + k n ≤ n := by
    filter_upwards [hSmall.bound (c := 1) zero_lt_one] with n hn
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (k n + k n : ℝ)),
      Real.norm_of_nonneg (Nat.cast_nonneg n), one_mul] at hn
    exact_mod_cast hn
  rcases Filter.eventually_atTop.mp (hC.and hSumLe) with ⟨N₀, hN₀⟩
  let M : ℝ := max 0 C
  let m : ℕ := max N₀ (Nat.ceil (16 * M ^ 2) + 4)
  let n : ℕ := 2 * m
  rcases hN₀ n (by dsimp only [n, m]; omega) with ⟨hnC, hnSum⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := by dsimp only [n, m]; positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp only [n, m]; omega)
  have hknGe : (n : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ (k n : ℝ) := by
    have hkEq : k n = max 1 ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ := by simp [k, show Even n from ⟨m, by ring⟩]
    have hPow1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hFlR : (1 : ℝ) ≤ (⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast Nat.le_floor (by simpa using hPow1)
    rw [hkEq, Nat.cast_max]
    exact (by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (3 / 4 : ℝ))] :
      (n : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ _).trans (le_max_right _ _)
  have hEdge := probNormSq_lowDegreeLikelihoodRatio_ge_singleEdge_div_sq (V := Fin n)
    (D := 1) le_rfl (hk1 n) (hk1 n) (by simpa using hnSum) (p n)
    (show (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by dsimp only [q]; constructor <;> norm_num)
  rw [Fintype.card_fin] at hEdge
  have hChiVal : bernoulliChiSq (p n : ℝ) (q n : ℝ) = 4 / 3 := by
    rw [bernoulliChiSq_def]; dsimp only [p, q]; norm_num
  have hk4Ge : (n : ℝ) ^ 3 / 16 ≤ (k n : ℝ) ^ 2 * (k n : ℝ) ^ 2 := by
    rw [show (n : ℝ) ^ 3 / 16 = ((n : ℝ) ^ (3 / 4 : ℝ) / 2) ^ 4 by
      rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hnPos.le]; norm_num [Real.rpow_ofNat],
      show (k n : ℝ) ^ 2 * (k n : ℝ) ^ 2 = (k n : ℝ) ^ 4 by ring]
    exact pow_le_pow_left₀ (by positivity) hknGe 4
  have hTermGe : (n : ℝ) / 16 ≤ 2 * bernoulliChiSq (p n : ℝ) (q n : ℝ) *
      ((k n : ℝ) ^ 2 * (k n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    rw [hChiVal, show (n : ℝ) / 16 = ((n : ℝ) ^ 3 / 16) / (n : ℝ) ^ 2 by field_simp [hnPos.ne']]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    linarith [hk4Ge, (by positivity : 0 ≤ (n : ℝ) ^ 3)]
  have hmNat : Nat.ceil (16 * M ^ 2) + 4 ≤ m := le_max_right N₀ _
  have hmCast : (Nat.ceil (16 * M ^ 2) : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast hmNat
  have hnGe : 16 * M ^ 2 < (n : ℝ) := by
    have : (n : ℝ) = 2 * (m : ℝ) := by dsimp only [n]; push_cast; ring
    nlinarith [Nat.le_ceil (16 * M ^ 2)]
  have hNormLeM : probNorm (binomialRandomMeasure (Fin n) (q n))
      (lowDegreeLikelihoodRatio (q n)
        (plantedBipartiteMeasure (Fin n) (k n) (k n) (p n) (q n)) 1) ≤ M :=
    hnC.trans (le_max_right 0 C)
  rw [probNorm_def] at hNormLeM; linarith [(Real.sqrt_le_iff.mp hNormLeM).2]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hProd : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring, Real.exp_zero]
    have hPos := Real.exp_pos (1 / 2 : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left h1 hPos.le]
  rw [show Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) by
    rw [← Real.exp_add]; congr 1; ring]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma biclique_fin_lower_bound {n k t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) (h2k : 2 * k ≤ n)
    (p : unitInterval) {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    1 + (bernoulliChiSq (p : ℝ) (q : ℝ) ^ t / (Real.exp 1 * (n : ℝ)) ^ 4) ^ t ≤
      probNormSq (binomialRandomMeasure (Fin n) q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure (Fin n) k k p q) (t ^ 2)) := by
  let V₁ : Finset (Fin n) := (Finset.range t).attach.map ⟨fun i ↦
    ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩, fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
  let V₂ : Finset (Fin n) := (Finset.range t).attach.map ⟨fun i ↦ ⟨t + i.1,
    by have := Finset.mem_range.mp i.2; omega⟩, fun _ _ h ↦ Subtype.ext (by
      have := Fin.mk.inj h; omega)⟩
  have hCard1 : V₁.card = t := by simp [V₁]
  have hCard2 : V₂.card = t := by simp [V₂]
  have hDisj : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_map.mp hx1 with ⟨⟨i, hi⟩, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨⟨j, _⟩, _, hEq⟩
    change (⟨t + j, _⟩ : Fin n) = ⟨i, _⟩ at hEq
    have := Finset.mem_range.mp hi; have := Fin.mk.inj hEq; omega
  let S₀ : Finset (NonDiagPair (Fin n)) := pairsBetween V₁ V₂
  have hS₀Card : S₀.card = t ^ 2 := by
    have hInj : (V₁ ×ˢ V₂).card ≤ (S₀.image Subtype.val).card :=
      Finset.card_le_card_of_injOn (fun uv : Fin n × Fin n ↦ s(uv.1, uv.2))
        (fun ⟨u, v⟩ huv ↦ by
          rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
          have hne : u ≠ v := fun h ↦ Finset.disjoint_left.mp hDisj hu (h ▸ hv)
          exact Finset.mem_image.mpr
            ⟨⟨s(u, v), by simpa using hne⟩, mem_pairsBetween_iff.mpr ⟨u, hu, v, hv, rfl⟩, rfl⟩)
        (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 hEq ↦ (Sym2.eq_iff.mp hEq).elim
          (fun ⟨h11, h22⟩ ↦ Prod.ext h11 h22) (fun ⟨_, h21⟩ ↦ False.elim
            (Finset.disjoint_left.mp hDisj (h21 ▸ (Finset.mem_product.mp h2).1)
              (Finset.mem_product.mp h1).2)))
    exact le_antisymm ((card_pairsBetween_le V₁ V₂).trans_eq (by rw [hCard1, hCard2, sq]))
      (by have := hInj.trans Finset.card_image_le
          rwa [Finset.card_product, hCard1, hCard2, ← sq] at this)
  have hComp : (V₁, V₂) ∈ compatibleBipartitions S₀ := by
    rw [mem_compatibleBipartitions_iff]
    refine ⟨hDisj, ?_, fun _ he ↦ mem_pairsBetween_iff.mp he⟩
    ext w; rw [Finset.mem_union, mem_edgeSupport_iff]; constructor
    · rintro (hw1 | hw2)
      · rcases Finset.card_pos.mp (hCard2 ▸ ht1) with ⟨v₀, hv₀⟩
        have hne : w ≠ v₀ := fun h ↦ Finset.disjoint_left.mp hDisj hw1 (h ▸ hv₀)
        exact ⟨⟨s(w, v₀), by simpa using hne⟩, mem_pairsBetween_iff.mpr ⟨w, hw1, v₀, hv₀, rfl⟩,
          by simp⟩
      · rcases Finset.card_pos.mp (hCard1 ▸ ht1) with ⟨u₀, hu₀⟩
        have hne : u₀ ≠ w := fun h ↦ Finset.disjoint_left.mp hDisj hu₀ (h ▸ hw2)
        exact ⟨⟨s(u₀, w), by simpa using hne⟩, mem_pairsBetween_iff.mpr ⟨u₀, hu₀, w, hw2, rfl⟩,
          by simp⟩
    · rintro ⟨e, he, hwe⟩; rcases mem_pairsBetween_iff.mp he with ⟨u, hu, v, hv, heEq⟩
      rcases Sym2.mem_iff.mp (heEq ▸ hwe) with rfl | rfl <;> [exact Or.inl hu; exact Or.inr hv]
  have hsum : k + k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  rw [probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure hsum p hq (t ^ 2)]
  refine add_le_add le_rfl (le_trans ?_ (Finset.single_le_sum
    (f := fun S ↦ bernoulliChiSq (p : ℝ) (q : ℝ) ^ S.card * bipartiteCoverProb (Fin n) k k S ^ 2)
    (fun _ _ ↦ mul_nonneg (pow_nonneg (bernoulliChiSq_nonneg _ hq) _) (sq_nonneg _))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hS₀Card]; nlinarith, hS₀Card.le⟩)))
  have hCov := bipartiteCoverProb_ge_of_mem_compatibleBipartitions hsum hComp
    (hCard1.trans_le htk) (hCard2.trans_le htk)
  rw [Fintype.card_fin, hCard1, hCard2] at hCov
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hChRatio : (1 / (Real.exp 1 * (n : ℝ))) ^ t ≤ (k.choose t : ℝ) / (n.choose t : ℝ) :=
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)) t).trans
      (pow_div_exp_le_choose_div_choose htk (by omega))
  have hCovGe : (1 / (Real.exp 1 * (n : ℝ))) ^ (2 * t) ≤ bipartiteCoverProb (Fin n) k k S₀ := by
    have hDenLe : ((n - t).choose t : ℝ) ≤ (n.choose t : ℝ) := by
      exact_mod_cast Nat.choose_le_choose t (Nat.sub_le n t)
    have hDenPos : (0 : ℝ) < ((n - t).choose t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ n - t)
    have h1 : ((k.choose t : ℝ) / (n.choose t : ℝ)) * ((k.choose t : ℝ) / (n.choose t : ℝ)) ≤
        ((k.choose t * k.choose t : ℕ) : ℝ) / ((n.choose t * (n - t).choose t : ℕ) : ℝ) := by
      push_cast; rw [mul_div_mul_comm]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDenPos hDenLe) (by positivity)
    exact ((by rw [two_mul, pow_add] : (1 / (Real.exp 1 * (n : ℝ))) ^ (2 * t) = _).trans_le
      (mul_le_mul hChRatio hChRatio (by positivity) (by positivity))).trans (h1.trans hCov)
  rw [hS₀Card]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCovGe 2)
    (pow_nonneg (bernoulliChiSq_nonneg _ hq) (t ^ 2)))
  rw [sq, pow_mul, ← pow_mul (1 / (Real.exp 1 * (n : ℝ))),
    show 2 * t * 2 = 4 * t by ring, pow_mul (1 / (Real.exp 1 * (n : ℝ))) 4 t, ← mul_pow]
  exact le_of_eq (congrArg (· ^ t) (by field_simp [(Real.exp_pos 1).ne', hnPos.ne']))

/-- **Log-density boundary counterexample (`β = 2 * α`)**: at `α = 1 / 2` and `β = 1 = 2 * α`,
there exist genuine planted bipartite sequences and a subpolynomial schedule `D` satisfying all
standing and polynomial-dominance hypotheses for which `probNorm → +∞` (`¬ IsLowDegreeHard`). -/
theorem counterexample_remark_logDensity_boundary :
    ∃ (kR kL : ℕ → ℕ) (p q : ℕ → unitInterval) (D : ℕ → ℕ),
      (∀ n, 1 ≤ kR n ∧ 1 ≤ kL n) ∧
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ))) ∧
      ((fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
      ((fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-(1 : ℝ)))) ∧
      (∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (q n : ℝ) < (p n : ℝ)) ∧
      IsPolyLess (fun n ↦ 1 / ((min (kR n) (kL n) : ℕ) : ℝ))
        (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) ∧
      IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
        (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
          ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))) ∧
      IsSubpolySeq (fun n ↦ (D n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) (D n)))
        Filter.atTop Filter.atTop ∧
      ¬ IsLowDegreeHard q
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  let k : ℕ → ℕ := fun n ↦ max 1 ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
  let p : ℕ → unitInterval := fun n ↦ ⟨((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)),
    Real.rpow_nonneg (Nat.cast_nonneg _) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast le_max_right n 1) (by norm_num)⟩
  let q : ℕ → unitInterval := fun n ↦ ⟨(1 / 8 : ℝ) * ((max n 1 : ℕ) : ℝ) ^ (-(1 : ℝ)),
    mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    (mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast le_max_right n 1) (by norm_num))).trans (by norm_num)⟩
  let t : ℕ → ℕ := fun n ↦ ⌊(Real.log (n : ℝ)) ^ 2⌋₊
  let D : ℕ → ℕ := fun n ↦ (t n) ^ 2
  have hk1 : ∀ n, 1 ≤ k n := fun _ ↦ le_max_left 1 _
  have hkBounds : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have h1Pow : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hFl1 : (1 : ℝ) ≤ (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast Nat.le_floor (by simpa using h1Pow)
    rw [show (k n : ℝ) = max (1 : ℝ) (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) by simp [k]]
    exact ⟨(by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (2 / 5 : ℝ))] :
      (n : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ _).trans (le_max_right _ _),
      max_le h1Pow (Nat.floor_le (by positivity))⟩
  have hSmall : (fun n ↦ (k n + k n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)) :=
    isLittleO_natCast_of_rpow_le (θ := 2 / 5) (C := 2) (by norm_num)
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (hkBounds.mono fun _ hn ↦ by linarith [hn.2])
  have hpEv : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (Filter.eventually_ge_atTop 1).mono fun n hn1 ↦ by simp [p, max_eq_left hn1]
  have hqEv : ∀ᶠ n : ℕ in Filter.atTop, (q n : ℝ) = (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) :=
    (Filter.eventually_ge_atTop 1).mono fun n hn1 ↦ by simp [q, max_eq_left hn1]
  have hpTheta : (fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
    ⟨IsBigO.of_bound 1 (hpEv.mono fun _ h ↦ by rw [h, one_mul]),
      IsBigO.of_bound 1 (hpEv.mono fun _ h ↦ by rw [h, one_mul])⟩
  have hqTheta : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-(1 : ℝ))) :=
    ⟨IsBigO.of_bound (1 / 8) (hqEv.mono fun _ h ↦ by
      rw [h, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]),
      IsBigO.of_bound 8 (hqEv.mono fun _ h ↦ by
        rw [h, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]; linarith)⟩
  have hqpAndChi : ∀ᶠ n : ℕ in Filter.atTop,
      ((q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (q n : ℝ) < (p n : ℝ)) ∧
      (49 / 8 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) ∧
        bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤ 16) := by
    filter_upwards [hpEv, hqEv, Filter.eventually_ge_atTop 1] with n hpV hqV hn1
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hLePow := Real.rpow_le_rpow_of_exponent_le hnR1 (by norm_num : -(1 : ℝ) ≤ -(1 / 2))
    have hPow1 := Real.rpow_le_one_of_one_le_of_nonpos hnR1 (by norm_num : -(1 : ℝ) ≤ 0)
    have hqPos : 0 < (n : ℝ) ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos hnPos _
    have hSq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnPos.le]; norm_num
    rw [bernoulliChiSq_def, hpV, hqV]
    refine ⟨⟨⟨by positivity, by linarith⟩, by linarith⟩, ?_, ?_⟩
    · refine (by field_simp [hqPos.ne']; norm_num : (49 / 8 : ℝ) =
        ((49 / 64 : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) / ((1 / 8 : ℝ) * (n : ℝ) ^ (-(1 : ℝ)))).le.trans
        (div_le_div₀ (by positivity) ((by rw [← hSq]; ring : (49 / 64 : ℝ) * _ =
          ((7 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2).le.trans
          (pow_le_pow_left₀ (by positivity) (by linarith) 2))
          (mul_pos (by positivity) (by linarith))
          (mul_le_of_le_one_right (by positivity) (by linarith)))
    · refine (div_le_div₀ (by positivity) ((pow_le_pow_left₀ (by linarith) (by linarith) 2).trans_eq
        hSq) (by positivity) (by nlinarith : (1 / 16 : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) ≤ _)).trans_eq ?_
      field_simp [hqPos.ne']
  have hqpIoo := hqpAndChi.mono fun _ h ↦ h.1
  have hChiBounds := hqpAndChi.mono fun _ h ↦ h.2
  have hPolyLow : IsPolyLess (fun n ↦ 1 / ((min (k n) (k n) : ℕ) : ℝ))
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) := by
    refine isPolyLess_iff.mpr ⟨2 / 5, by norm_num, IsBigO.of_bound 2 ?_⟩
    filter_upwards [hkBounds, hChiBounds, Filter.eventually_ge_atTop 1] with n hkn hchin hn1
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [min_self, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith [hchin.1]))]
    have hInv : 1 / (k n : ℝ) ≤ 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
      rw [show 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) = 1 / ((n : ℝ) ^ (2 / 5 : ℝ) / 2) by
        rw [Real.rpow_neg hnPos.le]; field_simp [(Real.rpow_pos_of_pos hnPos _).ne']]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hkn.1
    nlinarith [hchin.1, Real.rpow_nonneg hnPos.le (-(2 / 5 : ℝ))]
  have hPolyUp : IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
      (fun n ↦ min ((n : ℝ) ^ 2 / ((k n : ℝ) ^ 2 * (k n : ℝ) ^ 2))
        ((n : ℝ) / max ((k n : ℝ) ^ 2) ((k n : ℝ) ^ 2))) := by
    refine isPolyLess_iff.mpr ⟨1 / 5, by norm_num, IsBigO.of_bound 16 ?_⟩
    filter_upwards [hkBounds, hChiBounds, Filter.eventually_ge_atTop 1] with n hkn hchin hn1
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hkPosR : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk1 n
    have hk2Le : (k n : ℝ) ^ 2 ≤ (n : ℝ) ^ (4 / 5 : ℝ) := (pow_le_pow_left₀ (by positivity) hkn.2
      2).trans_eq (by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnPos.le]; norm_num)
    have hk4Le : (k n : ℝ) ^ 2 * (k n : ℝ) ^ 2 ≤ (n : ℝ) ^ (8 / 5 : ℝ) := (mul_le_mul hk2Le hk2Le
      (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hnPos]; norm_num)
    have hTerm1 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) ^ 2 / ((k n : ℝ) ^ 2 * (k n : ℝ) ^ 2) := by
      refine (Real.rpow_le_rpow_of_exponent_le hnR1 (by norm_num : (1 / 5 : ℝ) ≤ 2 / 5)).trans ?_
      rw [show (n : ℝ) ^ (2 / 5 : ℝ) = (n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (8 / 5 : ℝ) by
        rw [← Real.rpow_sub hnPos]; norm_num, Real.rpow_two]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hk4Le
    have hTerm2 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) / max ((k n : ℝ) ^ 2) ((k n : ℝ) ^ 2) := by
      rw [max_self, show (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (4 / 5 : ℝ) by
        rw [← Real.rpow_sub hnPos]; norm_num, Real.rpow_one]
      exact div_le_div_of_nonneg_left hnPos.le (by positivity) hk2Le
    rw [Real.norm_of_nonneg (by linarith [hchin.1]),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (le_min (by positivity) (by positivity)))]
    have hMulGe := mul_le_mul_of_nonneg_left (le_min hTerm1 hTerm2)
      (Real.rpow_nonneg hnPos.le (-(1 / 5 : ℝ)))
    rw [← Real.rpow_add hnPos, neg_add_cancel, Real.rpow_zero] at hMulGe; linarith [hchin.2]
  have hLog2 : IsSubpolySeq (fun n : ℕ ↦ Real.log (n : ℝ) * Real.log (n : ℝ)) :=
    isSubpolySeq_log.mul isSubpolySeq_log
  have hSubD : IsSubpolySeq (fun n ↦ (D n : ℝ)) := by
    rw [isSubpolySeq_iff]; intro ε hε
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_)
      (isSubpolySeq_iff.mp (hLog2.mul hLog2) ε hε)
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
    have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (sq_nonneg (Real.log (n : ℝ)))) 2
    dsimp only [D]; push_cast; nlinarith
  have hTend : Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
      (lowDegreeLikelihoodRatio (q n)
        (plantedBipartiteMeasure (Fin n) (k n) (k n) (p n) (q n)) (D n)))
      Filter.atTop Filter.atTop := by
    have htLeK : ∀ᶠ n : ℕ in Filter.atTop, t n ≤ k n := by
      filter_upwards [hkBounds, (isSubpolySeq_iff.mp hLog2 (2 / 5) (by norm_num)).bound
        (c := 1 / 2) (by norm_num)] with n hkn hSub
      rw [Real.norm_of_nonneg (mul_self_nonneg _), ← sq, Real.norm_of_nonneg (by positivity)]
        at hSub
      exact_mod_cast (by linarith [Nat.floor_le (sq_nonneg (Real.log (n : ℝ))), hSub, hkn.1] :
        (t n : ℝ) ≤ (k n : ℝ))
    have h2kLeN : ∀ᶠ n : ℕ in Filter.atTop, 2 * k n ≤ n := by
      filter_upwards [hSmall.bound (c := 1) zero_lt_one] with n hn
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (k n + k n : ℝ)),
        Real.norm_of_nonneg (Nat.cast_nonneg n), one_mul] at hn
      have : k n + k n ≤ n := by exact_mod_cast hn
      omega
    have hSqGe : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ≤ probNormSq (binomialRandomMeasure (Fin n)
        (q n)) (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (k n) (k n) (p n) (q n)) (D n)) := by
      filter_upwards [hqpIoo, hChiBounds, htLeK, h2kLeN, (Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 8, Filter.eventually_ge_atTop 256] with
        n hqn hchin htn h2kn hlog8 hn256
      dsimp only [Function.comp_def] at hlog8
      have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
      have ht1 : 1 ≤ t n :=
        Nat.le_floor (by simpa using (show (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 by nlinarith))
      have hBic := biclique_fin_lower_bound ht1 htn h2kn (p n) hqn.1
      have htGe6u : 6 * Real.log (n : ℝ) ≤ (t n : ℝ) := by
        linarith [Nat.lt_floor_add_one ((Real.log (n : ℝ)) ^ 2),
          show 6 * Real.log (n : ℝ) + 1 ≤ (Real.log (n : ℝ)) ^ 2 by nlinarith]
      have hChi0 : 0 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) := by linarith [hchin.1]
      have hChiPowGe : (n : ℝ) ^ 6 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) ^ (t n) := by
        rw [show (n : ℝ) ^ 6 = Real.exp (6 * Real.log (n : ℝ)) by
          rw [← Real.rpow_natCast (n : ℝ) 6, Real.rpow_def_of_pos hnPos]; push_cast; congr 1; ring]
        refine (Real.exp_le_exp.mpr htGe6u).trans ?_
        rw [show Real.exp (t n : ℝ) = (Real.exp 1) ^ (t n) by rw [← Real.exp_nat_mul, mul_one]]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le
          (exp_one_le_four.trans (by linarith [hchin.1])) (t n)
      have hDenLe : (Real.exp 1 * (n : ℝ)) ^ 4 ≤ 256 * (n : ℝ) ^ 4 := (pow_le_pow_left₀
        (by positivity) (mul_le_mul_of_nonneg_right exp_one_le_four hnPos.le) 4).trans_eq (by ring)
      have hBaseGeN : (n : ℝ) ≤
          bernoulliChiSq (p n : ℝ) (q n : ℝ) ^ (t n) / (Real.exp 1 * (n : ℝ)) ^ 4 := by
        have hnR256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
        have hN6 : (n : ℝ) ≤ (n : ℝ) ^ 6 / (256 * (n : ℝ) ^ 4) := by
          rw [show (n : ℝ) ^ 6 / (256 * (n : ℝ) ^ 4) = (n : ℝ) ^ 2 / 256 by
            field_simp [hnPos.ne'], le_div_iff₀ (by norm_num)]
          nlinarith
        exact hN6.trans (div_le_div₀ (by positivity) hChiPowGe
          (pow_pos (mul_pos (Real.exp_pos 1) hnPos) 4) hDenLe)
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hPowGeN := (pow_one (n : ℝ)).symm.trans_le ((pow_le_pow_right₀ hn1R ht1).trans
        (pow_le_pow_left₀ (by positivity) hBaseGeN (t n)))
      dsimp only [D]; linarith
    simp_rw [probNorm_def]
    exact Real.tendsto_sqrt_atTop.comp
      (Filter.tendsto_atTop_mono' Filter.atTop hSqGe tendsto_natCast_atTop_atTop)
  refine ⟨k, k, p, q, D, fun n ↦ ⟨hk1 n, hk1 n⟩, hSmall, hpTheta, hqTheta, hqpIoo,
    hPolyLow, hPolyUp, hSubD, hTend, fun ⟨C, hC⟩ ↦ ?_⟩
  rcases ((hTend.eventually_gt_atTop C).and hC).exists with ⟨_, hGt, hLe⟩; linarith

end Papers.arxiv_2302_03658
