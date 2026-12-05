module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongci Hang, Wenfeng Liu, Xiang Li, Dunyan
   Yan, "Sharp bounds on higher-dimensional product spaces for Hardy-type operators on
   Heisenberg group", arXiv:2305.08679, https://arxiv.org/abs/2305.08679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Sharp bounds on higher-dimensional product spaces for Hardy-type operators on
  Heisenberg group
- Authors: Zhongci Hang, Wenfeng Liu, Xiang Li, and Dunyan Yan
- Source: https://arxiv.org/abs/2305.08679 (arXiv:2305.08679v1)
- Copyright: Copyright (c) 2023 Zhongci Hang, Wenfeng Liu, Xiang Li, and Dunyan Yan
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer / warranty: Licensed under CC BY 4.0 Section 5 (disclaimer of warranties and
  limitation of liability).
- Adaptation notice: AI-generated Lean 4 formalization and mathematical documentation
  adapted from the arXiv preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_08679.SharpHardyBound
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Section 3 (`arXiv:2305.08679v1`): Weighted Hardy and Weighted Cesàro Boundedness

This module formalizes Section 3 (`main.tex:298-374`) of Zhongci Hang, Wenfeng Liu, Xiang Li,
and Dunyan Yan, *"Sharp bounds on higher-dimensional product spaces for Hardy-type operators on
Heisenberg group"* (`arXiv:2305.08679v1`), proving **Theorem 2** (`\label{thm2}`,
`main.tex:300-305`) and **Theorem 3** (`\label{thm3}`, `main.tex:306-311`), together with the
intermediate upper bound (`\label{main_2}`, `main.tex:329-331`) and lower bound (`\label{main_3}`,
`main.tex:370-372`) that establish exact operator norms for both operators.

## Main Definitions and Results

1. **Weight Integrals (`main.tex:303, 309`)**:
   - `eWeightedHardyIntegral n φ p`:
     $$\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \varphi(t)\,dt.$$
   - `eWeightedCesaroIntegral n φ p`:
     $$\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i(1 - 1/p)}\right) \varphi(t)\,dt.$$
2. **Sufficiency / Minkowski Upper Bounds (`main.tex:318-331`)**:
   - `eLpNorm_eWeightedProductHardyOp_le`:
     $$\|\mathcal{P}_{\varphi,m}(f)\|_{L^p} \le
       \left(\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \varphi(t)\,dt\right)
       \|f\|_{L^p}.$$
   - `eLpNorm_eWeightedProductCesaroOp_le`:
     $$\|\mathcal{P}^*_{\varphi,m}(f)\|_{L^p} \le
       \left(\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i(1 - 1/p)}\right) \varphi(t)\,dt\right)
       \|f\|_{L^p}.$$
3. **Exterior Korányi Power Integral and Extremal Witness (`main.tex:340-372`)**:
   - `setLIntegral_compl_closedBall_koranyiNorm_rpow`: single-factor exterior power integral on
     $\mathbb{H}^d \setminus \overline{B}(1, R)$.
   - `eWeightedHardyExtremalWitness`: the exterior power family
     $f_\varepsilon(x) =
       \prod_{i=1}^m \mathbf{1}_{|x_i|_h > 1}(x_i)\,|x_i|_h^{-Q_i/p - \varepsilon}$
     (`main.tex:341-343`).
   - `lintegral_eWeightedHardyExtremalWitness_rpow`:
     $$\|f_\varepsilon\|_{L^p}^p = \prod_{i=1}^m \frac{\omega_{Q_i}}{\varepsilon p}$$
     (`main.tex:345-347`).
   - `eWeightedProductHardyOp_eWeightedHardyExtremalWitness_eq`: pointwise formula for
     $\mathcal{P}_{\varphi,m}(f_\varepsilon)(x)$ (`main.tex:349-351`).
   - `eWeightedHardyIntegral_le_of_bound`: the necessity lower bound `\label{main_3}`
     (`main.tex:353-372`).
   - `eWeightedCesaroIntegral_le_of_bound`: the necessity lower bound for the weighted Cesàro
     operator $\mathcal{P}^*_{\varphi,m}$ using `eHardyExtremalWitness`.
4. **Main Theorems (`main.tex:300-311`)**:
   - `eWeightedProductHardyOp_bounded_iff` and `sharp_eWeightedProductHardyOp_bound`
     (**Theorem 2**).
   - `eWeightedProductCesaroOp_bounded_iff` and `sharp_eWeightedProductCesaroOp_bound`
     (**Theorem 3**).
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter

namespace Papers.arxiv_2305_08679

attribute [local instance] instSigmaFiniteVolumeHeisenbergGroupN
  instSigmaFiniteVolumeHeisenbergProduct

/-! ### 1. Weight Integrals and Monotone Exhaustion of the Open Unit Cube -/

section WeightIntegrals

/-- The weight constant for the product weighted Hardy operator $\mathcal{P}_{\varphi,m}$ on $L^p$
for $1 \le p \le \infty$ (`main.tex:303`):
$$\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \varphi(t_1, \dots, t_m)\,dt,$$
encoded via `p⁻¹.toReal` so that the exponent equals $0$ at $p = \infty$ without totalized real
division by zero. -/
noncomputable def eWeightedHardyIntegral {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in unitCube m,
    (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * p⁻¹.toReal))) * φ t

theorem eWeightedHardyIntegral_def {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) :
    eWeightedHardyIntegral n φ p =
      ∫⁻ t in unitCube m,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * p⁻¹.toReal))) * φ t := by rfl

theorem eWeightedHardyIntegral_eq_openUnitCube {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) :
    eWeightedHardyIntegral n φ p =
      ∫⁻ t in openUnitCube m,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * p⁻¹.toReal))) * φ t := by
  rw [eWeightedHardyIntegral_def, ← setLIntegral_congr (openUnitCube_ae_eq_unitCube m)]

@[simp]
theorem eWeightedHardyIntegral_top {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) :
    eWeightedHardyIntegral n φ ∞ = ∫⁻ t in unitCube m, φ t := by
  simp [eWeightedHardyIntegral_def]

/-- The weight constant for the product weighted Cesàro operator $\mathcal{P}^*_{\varphi,m}$
on $L^p$ for $1 \le p \le \infty$ (`main.tex:309`):
$$\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i(1 - 1/p)}\right)
  \varphi(t_1, \dots, t_m)\,dt,$$
encoded via `p⁻¹.toReal` so that the exponent equals $-Q_i$ at $p = \infty$ without totalized real
division by zero. -/
noncomputable def eWeightedCesaroIntegral {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in unitCube m,
    (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - p⁻¹.toReal)))) * φ t

theorem eWeightedCesaroIntegral_def {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) :
    eWeightedCesaroIntegral n φ p =
      ∫⁻ t in unitCube m,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - p⁻¹.toReal)))) * φ t := by rfl

theorem eWeightedCesaroIntegral_eq_openUnitCube {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) :
    eWeightedCesaroIntegral n φ p =
      ∫⁻ t in openUnitCube m,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - p⁻¹.toReal)))) * φ t := by
  rw [eWeightedCesaroIntegral_def, ← setLIntegral_congr (openUnitCube_ae_eq_unitCube m)]

@[simp]
theorem eWeightedCesaroIntegral_top {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) :
    eWeightedCesaroIntegral n φ ∞ =
      ∫⁻ t in unitCube m,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t := by
  simp [eWeightedCesaroIntegral_def]

/-- The truncated open cube $(\delta, 1)^m \subseteq (0, 1)^m$ used in the necessity cutoffs
(`main.tex:358-368`). -/
def truncatedOpenUnitCube (m : ℕ) (δ : ℝ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioo δ 1

theorem truncatedOpenUnitCube_def (m : ℕ) (δ : ℝ) :
    truncatedOpenUnitCube m δ = Set.pi Set.univ fun _ ↦ Set.Ioo δ 1 := by rfl

@[simp, grind =]
theorem mem_truncatedOpenUnitCube_iff {m : ℕ} {δ : ℝ} {t : Fin m → ℝ} :
    t ∈ truncatedOpenUnitCube m δ ↔ ∀ i : Fin m, δ < t i ∧ t i < 1 := by
  rw [truncatedOpenUnitCube_def, Set.mem_univ_pi]
  simp only [Set.mem_Ioo]

theorem measurableSet_truncatedOpenUnitCube (m : ℕ) (δ : ℝ) :
    MeasurableSet (truncatedOpenUnitCube m δ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

theorem truncatedOpenUnitCube_subset_openUnitCube {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    truncatedOpenUnitCube m δ ⊆ openUnitCube m := by
  intro t ht
  rw [mem_openUnitCube_iff]
  intro i
  have hti := mem_truncatedOpenUnitCube_iff.mp ht i
  exact ⟨lt_of_le_of_lt hδ hti.1, hti.2⟩

theorem truncatedOpenUnitCube_antitone (m : ℕ) :
    Antitone (truncatedOpenUnitCube m) := by
  intro δ₁ δ₂ hδ t ht
  rw [mem_truncatedOpenUnitCube_iff] at ht ⊢
  exact fun i ↦ ⟨lt_of_le_of_lt hδ (ht i).1, (ht i).2⟩

theorem iUnion_truncatedOpenUnitCube_nat_inv (m : ℕ) :
    (⋃ k : ℕ, truncatedOpenUnitCube m ((k : ℝ) + 2)⁻¹) = openUnitCube m := by
  ext t
  simp only [Set.mem_iUnion, mem_truncatedOpenUnitCube_iff, mem_openUnitCube_iff]
  constructor
  · rintro ⟨k, hk⟩ i
    have hk_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    exact ⟨hk_pos.trans (hk i).1, (hk i).2⟩
  · intro ht
    refine ⟨Finset.univ.sup fun i : Fin m ↦ Nat.ceil (t i)⁻¹, fun i ↦ ⟨?_, (ht i).2⟩⟩
    have hti_pos : 0 < t i := (ht i).1
    have hle : Nat.ceil (t i)⁻¹ ≤ Finset.univ.sup fun j : Fin m ↦ Nat.ceil (t j)⁻¹ :=
      Finset.le_sup (f := fun j : Fin m ↦ Nat.ceil (t j)⁻¹) (Finset.mem_univ i)
    have hlt : (t i)⁻¹ < ((Finset.univ.sup fun j : Fin m ↦ Nat.ceil (t j)⁻¹ : ℕ) : ℝ) + 2 := by
      have h1 : (t i)⁻¹ ≤ (Nat.ceil (t i)⁻¹ : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (t i)⁻¹ : ℝ) ≤
          ((Finset.univ.sup fun j : Fin m ↦ Nat.ceil (t j)⁻¹ : ℕ) : ℝ) := by
        exact_mod_cast hle
      linarith
    exact inv_lt_of_inv_lt₀ hti_pos hlt

/-- Monotone convergence exhaustion of `openUnitCube m` by
`truncatedOpenUnitCube m ((k : ℝ) + 2)⁻¹`. -/
theorem setLIntegral_openUnitCube_eq_iSup_truncatedOpenUnitCube {m : ℕ}
    {Ψ : (Fin m → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ t in openUnitCube m, Ψ t =
      ⨆ k : ℕ, ∫⁻ t in truncatedOpenUnitCube m ((k : ℝ) + 2)⁻¹, Ψ t := by
  have hmono : Monotone fun k : ℕ ↦
      (truncatedOpenUnitCube m ((k : ℝ) + 2)⁻¹).indicator Ψ := by
    intro k₁ k₂ hk
    refine Set.indicator_le_indicator_of_subset (truncatedOpenUnitCube_antitone m ?_)
      (fun _ ↦ zero_le)
    refine inv_anti₀ (by positivity) ?_
    gcongr
  have hpoint : (openUnitCube m).indicator Ψ =
      fun t ↦ ⨆ k : ℕ, (truncatedOpenUnitCube m ((k : ℝ) + 2)⁻¹).indicator Ψ t := by
    ext t
    rw [← iUnion_truncatedOpenUnitCube_nat_inv m]
    by_cases ht : t ∈ ⋃ k : ℕ, truncatedOpenUnitCube m ((k : ℝ) + 2)⁻¹
    · rw [Set.indicator_of_mem ht]
      rcases Set.mem_iUnion.mp ht with ⟨k₀, hk₀⟩
      refine le_antisymm ?_ ?_
      · exact le_iSup_of_le k₀ (by rw [Set.indicator_of_mem hk₀])
      · refine iSup_le fun k ↦ Set.indicator_le_self _ _ t
    · rw [Set.indicator_of_notMem ht]
      have hnot : ∀ k : ℕ, t ∉ truncatedOpenUnitCube m ((k : ℝ) + 2)⁻¹ :=
        fun k hk ↦ ht (Set.mem_iUnion.mpr ⟨k, hk⟩)
      simp [hnot]
  rw [← lintegral_indicator (measurableSet_openUnitCube m), hpoint,
    lintegral_iSup
      (fun k ↦ hΨ.indicator (measurableSet_truncatedOpenUnitCube m _)) hmono]
  refine iSup_congr fun k ↦ ?_
  rw [lintegral_indicator (measurableSet_truncatedOpenUnitCube m _)]

end WeightIntegrals

/-! ### 2. Sufficiency: Minkowski Integral Inequality Upper Bounds -/

section SufficiencyBounds

private theorem one_le_toReal_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    1 ≤ p.toReal := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp

private theorem toReal_pos_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    0 < p.toReal :=
  lt_of_lt_of_le zero_lt_one (one_le_toReal_of_one_le hp hptop)

private theorem ne_zero_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) : p ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one hp).ne'

private theorem volume_heisenbergProduct_ne_zero {m : ℕ} (n : Fin m → ℕ) :
    (volume : Measure (HeisenbergProduct n)) ≠ 0 := by
  intro hzero
  have hball : (volume : Measure (HeisenbergProduct n)) (heisenbergUnitProductBall n) = 0 := by
    rw [hzero]
    rfl
  rw [volume_heisenbergUnitProductBall] at hball
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (HeisenbergGroupN.unitKoranyiBallVol_pos (n i)).ne') hball

private theorem ae_le_eLpNorm_top_comp_productDilation {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f)
    {ψ : (Fin m → ℝ) → (Fin m → ℝ)} (hψ_meas : Measurable ψ)
    (hψ_pos : ∀ t ∈ openUnitCube m, ∀ i : Fin m, 0 < ψ t i) :
    ∀ᵐ x : HeisenbergProduct n ∂volume,
      ∀ᵐ t : Fin m → ℝ ∂(volume.restrict (openUnitCube m)),
        f (productDilation (ψ t) x) ≤ eLpNorm f ∞ volume := by
  let M : ℝ≥0∞ := eLpNorm f ∞ volume
  let E : Set (HeisenbergProduct n) := {y | M < f y}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hf
  have hE_null : volume E = 0 := by
    have hae : ∀ᵐ y : HeisenbergProduct n ∂volume, f y ≤ M := by
      have hM : M = essSup f volume := by
        rw [show M = eLpNorm f ∞ volume from rfl,
          eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup]
        simp [eNorm_eq_self]
      rw [hM]
      exact ae_le_essSup
    have hnot : volume {y : HeisenbergProduct n | ¬ f y ≤ M} = 0 := ae_iff.mp hae
    simpa only [E, not_le] using hnot
  let S : Set (HeisenbergProduct n × (Fin m → ℝ)) :=
    {q | M < f (productDilation (ψ q.2) q.1)}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const
      (hf.comp (measurable_productDilation_uncurry.comp
        ((hψ_meas.comp measurable_snd).prodMk measurable_fst)))
  have hm_ind : Measurable (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS_meas
  have hzero : ∫⁻ x : HeisenbergProduct n,
      ∫⁻ t in openUnitCube m, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t) = 0 := by
    rw [lintegral_lintegral_swap (f := fun x t ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t))
      hm_ind.aemeasurable]
    refine setLIntegral_eq_zero (measurableSet_openUnitCube m) fun t ht ↦ ?_
    have hslice : (fun x : HeisenbergProduct n ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t)) =
        ((productDilation (ψ t)) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : M < f (productDilation (ψ t) x)
      · have h1 : (x, t) ∈ S := hx
        have h2 : x ∈ (productDilation (ψ t)) ⁻¹' E := hx
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (x, t) ∉ S := hx
        have h2 : x ∉ (productDilation (ψ t)) ⁻¹' E := hx
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hslice, lintegral_indicator ((measurable_productDilation (ψ t)) hE_meas),
      setLIntegral_one, ← Measure.map_apply (measurable_productDilation (ψ t)) hE_meas,
      map_productDilation_volume (hψ_pos t ht)]
    simp [hE_null]
  have hmeas_x : Measurable (fun x : HeisenbergProduct n ↦
      ∫⁻ t in openUnitCube m, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t)) :=
    hm_ind.lintegral_prod_right'
  have hae_x : ∀ᵐ x : HeisenbergProduct n ∂volume,
      ∫⁻ t in openUnitCube m, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t) = 0 :=
    (lintegral_eq_zero_iff hmeas_x).mp hzero
  filter_upwards [hae_x] with x hx
  have hm_t : Measurable (fun t : Fin m → ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t)) :=
    hm_ind.comp (measurable_const.prodMk measurable_id)
  have hae_t := (lintegral_eq_zero_iff hm_t).mp hx
  filter_upwards [hae_t] with t ht
  by_contra hlt
  have hmem : (x, t) ∈ S := not_le.mp hlt
  rw [Set.indicator_of_mem hmem] at ht
  exact one_ne_zero ht

/-- **Sufficiency / Minkowski upper bound for the product weighted Hardy operator
(`main.tex:316-331`)**:
for $1 \le p \le \infty$, every measurable weight $\varphi : [0, 1]^m \to [0, \infty]$, and every
measurable $f : \prod_{i=1}^m \mathbb{H}^{n_i} \to [0, \infty]$,
$$\|\mathcal{P}_{\varphi,m}(f)\|_{L^p} \le
  \left(\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \varphi(t)\,dt\right)
  \|f\|_{L^p}.$$ -/
theorem eLpNorm_eWeightedProductHardyOp_le {m : ℕ} {n : Fin m → ℕ}
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (eWeightedProductHardyOp φ f) p volume ≤
      eWeightedHardyIntegral n φ p * eLpNorm f p volume := by
  have hfun_eq : eWeightedProductHardyOp φ f =
      fun x ↦ ∫⁻ t in openUnitCube m, f (productDilation t x) * φ t :=
    funext (eWeightedProductHardyOp_eq_openUnitCube φ f)
  have hm_prod : Measurable (fun q : HeisenbergProduct n × (Fin m → ℝ) ↦
      f (productDilation q.2 q.1) * φ q.2) :=
    (hf.comp (measurable_productDilation_uncurry.comp
      (measurable_snd.prodMk measurable_fst))).mul (hφ.comp measurable_snd)
  have hm_int : Measurable (fun x : HeisenbergProduct n ↦
      ∫⁻ t in openUnitCube m, f (productDilation t x) * φ t) :=
    hm_prod.lintegral_prod_right'
  by_cases hptop : p = ∞
  · subst hptop
    have hm_op : Measurable (eWeightedProductHardyOp φ f) := hfun_eq ▸ hm_int
    rw [eLpNorm_exponent_top hm_op.aestronglyMeasurable, eLpNormEssSup, eWeightedHardyIntegral_top]
    refine essSup_le_of_ae_le _ ?_
    have hae := ae_le_eLpNorm_top_comp_productDilation hf measurable_id
      (fun t ht i ↦ (mem_openUnitCube_iff.mp ht i).1)
    filter_upwards [hae] with x hx
    rw [eNorm_eq_self, eWeightedProductHardyOp_eq_openUnitCube,
      ← setLIntegral_congr (openUnitCube_ae_eq_unitCube m),
      mul_comm, ← lintegral_const_mul _ hφ]
    refine lintegral_mono_ae ?_
    filter_upwards [hx] with t ht
    exact mul_le_mul' ht le_rfl
  · have hp_real : 1 ≤ p.toReal := one_le_toReal_of_one_le hp hptop
    have hp_pos : 0 < p.toReal := toReal_pos_of_one_le hp hptop
    have hp0 : p ≠ 0 := ne_zero_of_one_le hp
    rw [hfun_eq, TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hm_int.aemeasurable]
    calc (∫⁻ x : HeisenbergProduct n,
            (∫⁻ t in openUnitCube m, f (productDilation t x) * φ t) ^ p.toReal) ^ (1 / p.toReal)
        ≤ ∫⁻ t in openUnitCube m,
            (∫⁻ x : HeisenbergProduct n,
              (f (productDilation t x) * φ t) ^ p.toReal) ^ (1 / p.toReal) :=
          TauCeti.lintegral_Lp_lintegral_le hm_prod.aemeasurable hp_real
      _ = ∫⁻ t in openUnitCube m,
            ((∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * p⁻¹.toReal))) * φ t) *
              eLpNorm f p volume := by
          refine setLIntegral_congr_fun (measurableSet_openUnitCube m) fun t ht ↦ ?_
          have ht_pos : ∀ i : Fin m, 0 < t i := fun i ↦ (mem_openUnitCube_iff.mp ht i).1
          have hm_dil : Measurable (fun x : HeisenbergProduct n ↦ f (productDilation t x)) :=
            hf.comp (measurable_productDilation t)
          have hpull : (∫⁻ x : HeisenbergProduct n,
                (f (productDilation t x) * φ t) ^ p.toReal) ^ (1 / p.toReal) =
              eLpNorm (fun x ↦ f (productDilation t x)) p volume * φ t := by
            rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hm_dil.aemeasurable]
            have hcongr : (fun x : HeisenbergProduct n ↦
                (f (productDilation t x) * φ t) ^ p.toReal) =
                fun x ↦ (f (productDilation t x)) ^ p.toReal * (φ t) ^ p.toReal := by
              ext x
              exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
            rw [hcongr, lintegral_mul_const _ (hm_dil.pow_const p.toReal),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
          rw [hpull, eLpNorm_comp_productDilation ht_pos f p]
          ring
      _ = eWeightedHardyIntegral n φ p * eLpNorm f p volume := by
          have hm_t : Measurable (fun t : Fin m → ℝ ↦
              (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * p⁻¹.toReal))) * φ t) :=
            (Finset.measurable_prod _ fun i _ ↦
              ((measurable_pi_apply i).pow_const _).ennreal_ofReal).mul hφ
          rw [lintegral_mul_const _ hm_t, eWeightedHardyIntegral_eq_openUnitCube]

/-- **Sufficiency / Minkowski upper bound for the product weighted Cesàro operator
(`main.tex:306-312, 316-331`)**:
for $1 \le p \le \infty$, every measurable weight $\varphi : [0, 1]^m \to [0, \infty]$, and every
measurable $f : \prod_{i=1}^m \mathbb{H}^{n_i} \to [0, \infty]$,
$$\|\mathcal{P}^*_{\varphi,m}(f)\|_{L^p} \le
  \left(\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i(1 - 1/p)}\right) \varphi(t)\,dt\right)
  \|f\|_{L^p}.$$ -/
theorem eLpNorm_eWeightedProductCesaroOp_le {m : ℕ} {n : Fin m → ℕ}
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (eWeightedProductCesaroOp φ f) p volume ≤
      eWeightedCesaroIntegral n φ p * eLpNorm f p volume := by
  have hinv_meas : Measurable (fun t : Fin m → ℝ ↦ fun i : Fin m ↦ (t i)⁻¹) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).inv
  have hjac_meas : Measurable (fun t : Fin m → ℝ ↦
      ∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) :=
    Finset.measurable_prod _ fun i _ ↦
      ((measurable_pi_apply i).pow_const _).ennreal_ofReal
  have hfun_eq : eWeightedProductCesaroOp φ f =
      fun x ↦ ∫⁻ t in openUnitCube m,
        f (productDilation (fun i ↦ (t i)⁻¹) x) *
          (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t :=
    funext (eWeightedProductCesaroOp_eq_openUnitCube φ f)
  have hm_prod : Measurable (fun q : HeisenbergProduct n × (Fin m → ℝ) ↦
      f (productDilation (fun i ↦ (q.2 i)⁻¹) q.1) *
        (∏ i : Fin m, ENNReal.ofReal ((q.2 i) ^ (-homDimAt n i))) * φ q.2) :=
    ((hf.comp (measurable_productDilation_uncurry.comp
      ((hinv_meas.comp measurable_snd).prodMk measurable_fst))).mul
      (hjac_meas.comp measurable_snd)).mul (hφ.comp measurable_snd)
  have hm_int : Measurable (fun x : HeisenbergProduct n ↦
      ∫⁻ t in openUnitCube m,
        f (productDilation (fun i ↦ (t i)⁻¹) x) *
          (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) :=
    hm_prod.lintegral_prod_right'
  by_cases hptop : p = ∞
  · subst hptop
    have hm_op : Measurable (eWeightedProductCesaroOp φ f) := hfun_eq ▸ hm_int
    rw [eLpNorm_exponent_top hm_op.aestronglyMeasurable, eLpNormEssSup,
      eWeightedCesaroIntegral_top]
    refine essSup_le_of_ae_le _ ?_
    have hae := ae_le_eLpNorm_top_comp_productDilation hf hinv_meas
      (fun t ht i ↦ inv_pos.mpr (mem_openUnitCube_iff.mp ht i).1)
    have hm_t : Measurable (fun t : Fin m → ℝ ↦
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) :=
      hjac_meas.mul hφ
    filter_upwards [hae] with x hx
    rw [eNorm_eq_self, eWeightedProductCesaroOp_eq_openUnitCube,
      ← setLIntegral_congr (openUnitCube_ae_eq_unitCube m),
      ← lintegral_mul_const _ hm_t]
    refine lintegral_mono_ae ?_
    filter_upwards [hx] with t ht
    calc f (productDilation (fun i ↦ (t i)⁻¹) x) *
            (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t
        ≤ eLpNorm f ∞ volume *
            (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t :=
          mul_le_mul' (mul_le_mul' ht le_rfl) le_rfl
      _ = (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t *
            eLpNorm f ∞ volume := by ring
  · have hp_real : 1 ≤ p.toReal := one_le_toReal_of_one_le hp hptop
    have hp_pos : 0 < p.toReal := toReal_pos_of_one_le hp hptop
    have hp0 : p ≠ 0 := ne_zero_of_one_le hp
    rw [hfun_eq, TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hm_int.aemeasurable]
    calc (∫⁻ x : HeisenbergProduct n,
            (∫⁻ t in openUnitCube m,
              f (productDilation (fun i ↦ (t i)⁻¹) x) *
                (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) ^ p.toReal) ^
              (1 / p.toReal)
        ≤ ∫⁻ t in openUnitCube m,
            (∫⁻ x : HeisenbergProduct n,
              (f (productDilation (fun i ↦ (t i)⁻¹) x) *
                (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) ^ p.toReal) ^
              (1 / p.toReal) :=
          TauCeti.lintegral_Lp_lintegral_le hm_prod.aemeasurable hp_real
      _ = ∫⁻ t in openUnitCube m,
            ((∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - p⁻¹.toReal)))) * φ t) *
              eLpNorm f p volume := by
          refine setLIntegral_congr_fun (measurableSet_openUnitCube m) fun t ht ↦ ?_
          have ht_pos : ∀ i : Fin m, 0 < t i := fun i ↦ (mem_openUnitCube_iff.mp ht i).1
          have ht_inv_pos : ∀ i : Fin m, 0 < (t i)⁻¹ := fun i ↦ inv_pos.mpr (ht_pos i)
          have hm_dil : Measurable (fun x : HeisenbergProduct n ↦
              f (productDilation (fun i ↦ (t i)⁻¹) x)) :=
            hf.comp (measurable_productDilation _)
          have hpull : (∫⁻ x : HeisenbergProduct n,
                (f (productDilation (fun i ↦ (t i)⁻¹) x) *
                  (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) ^ p.toReal) ^
                (1 / p.toReal) =
              eLpNorm (fun x ↦ f (productDilation (fun i ↦ (t i)⁻¹) x)) p volume *
                ((∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) := by
            rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hm_dil.aemeasurable]
            have hcongr : (fun x : HeisenbergProduct n ↦
                (f (productDilation (fun i ↦ (t i)⁻¹) x) *
                  (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) ^ p.toReal) =
                fun x ↦ (f (productDilation (fun i ↦ (t i)⁻¹) x)) ^ p.toReal *
                  ((∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) ^ p.toReal := by
              ext x
              rw [mul_assoc]
              exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
            rw [hcongr, lintegral_mul_const _ (hm_dil.pow_const p.toReal),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
          rw [hpull, eLpNorm_comp_productDilation ht_inv_pos f p]
          have hprod_combine :
              (∏ i : Fin m, ENNReal.ofReal (((t i)⁻¹) ^ (-homDimAt n i * p⁻¹.toReal))) *
                (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) =
              ∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - p⁻¹.toReal))) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hti : 0 < t i := ht_pos i
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hti.le) _),
              Real.inv_rpow hti.le, ← Real.rpow_neg hti.le, ← Real.rpow_add hti]
            congr 2
            ring
          calc ((∏ i : Fin m, ENNReal.ofReal (((t i)⁻¹) ^ (-homDimAt n i * p⁻¹.toReal))) *
                  eLpNorm f p volume) *
                ((∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t)
              = (((∏ i : Fin m, ENNReal.ofReal (((t i)⁻¹) ^ (-homDimAt n i * p⁻¹.toReal))) *
                  (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i)))) * φ t) *
                  eLpNorm f p volume := by ring
            _ = ((∏ i : Fin m,
                    ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - p⁻¹.toReal)))) * φ t) *
                  eLpNorm f p volume := by rw [hprod_combine]
      _ = eWeightedCesaroIntegral n φ p * eLpNorm f p volume := by
          have hm_t : Measurable (fun t : Fin m → ℝ ↦
              (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - p⁻¹.toReal)))) * φ t) :=
            (Finset.measurable_prod _ fun i _ ↦
              ((measurable_pi_apply i).pow_const _).ennreal_ofReal).mul hφ
          rw [lintegral_mul_const _ hm_t, eWeightedCesaroIntegral_eq_openUnitCube]

end SufficiencyBounds

/-! ### 3. Exterior Korányi Power Integral and Extremal Family for Theorem 2 -/

section NecessityHardy

/-- Single-factor exterior Korányi power integral over
$(\overline{B}(1, R))^c = \{\eta \in \mathbb{H}^d : |\eta|_h > R\}$ (`main.tex:345-347, 360-362`):
for $R > 0$ and $s < -(2d + 2)$,
$$\int_{|\eta|_h > R}^- |\eta|_h^s\,d\eta =
  \mathrm{ofReal}\left(\omega_{Q_d} \cdot \frac{-R^{2d + 2 + s}}{2d + 2 + s}\right).$$ -/
theorem setLIntegral_compl_closedBall_koranyiNorm_rpow (d : ℕ) {s R : ℝ}
    (hs : s < -(2 * (d : ℝ) + 2)) (hR : 0 < R) :
    ∫⁻ η in (Metric.closedBall (1 : HeisenbergGroupN d) R)ᶜ,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ s) =
      ENNReal.ofReal
        (HeisenbergGroupN.koranyiSphereArea d *
          (-R ^ (2 * (d : ℝ) + 2 + s)) / (2 * (d : ℝ) + 2 + s)) := by
  have hm : Measurable (fun η : HeisenbergGroupN d ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ s)) :=
    ((measurable_koranyiNorm_heisenberg d).pow_const s).ennreal_ofReal
  have hmeas_set : MeasurableSet (Metric.closedBall (1 : HeisenbergGroupN d) R)ᶜ :=
    measurableSet_closedBall.compl
  rw [← lintegral_indicator hmeas_set,
    HeisenbergGroupN.lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface (hm.indicator hmeas_set)]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * d + 1)) *
        (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN d) 1,
          (Metric.closedBall (1 : HeisenbergGroupN d) R)ᶜ.indicator
            (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ s))
            (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d))
          ∂HeisenbergGroupN.koranyiSurfaceMeasure d) =
      (Set.Ioi R).indicator
        (fun r ↦ (HeisenbergGroupN.koranyiSurfaceMeasure d Set.univ) *
          ENNReal.ofReal (r ^ ((2 * (d : ℝ) + 1) + s))) r := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hmem : ∀ ω : Metric.sphere (1 : HeisenbergGroupN d) 1,
        HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d) ∈
          (Metric.closedBall (1 : HeisenbergGroupN d) R)ᶜ ↔ R < r := by
      intro ω
      rw [Set.mem_compl_iff, Metric.mem_closedBall, HeisenbergGroupN.dist_one_right,
        HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr_pos,
        HeisenbergGroupN.koranyiNorm_coe_sphere, mul_one, not_le]
    by_cases hRr : R < r
    · rw [Set.indicator_of_mem hRr]
      have hcongr : (fun ω : Metric.sphere (1 : HeisenbergGroupN d) 1 ↦
          (Metric.closedBall (1 : HeisenbergGroupN d) R)ᶜ.indicator
            (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ s))
            (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d))) =
          fun _ ↦ ENNReal.ofReal (r ^ s) := by
        ext ω
        rw [Set.indicator_of_mem ((hmem ω).mpr hRr),
          HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr_pos,
          HeisenbergGroupN.koranyiNorm_coe_sphere, mul_one]
      rw [hcongr, lintegral_const,
        ← mul_assoc, mul_comm _ (HeisenbergGroupN.koranyiSurfaceMeasure d Set.univ),
        ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
        ← Real.rpow_natCast r (2 * d + 1),
        show ((2 * d + 1 : ℕ) : ℝ) = 2 * (d : ℝ) + 1 by push_cast; ring,
        ← Real.rpow_add hr_pos]
    · rw [Set.indicator_of_notMem hRr]
      have hcongr : (fun ω : Metric.sphere (1 : HeisenbergGroupN d) 1 ↦
          (Metric.closedBall (1 : HeisenbergGroupN d) R)ᶜ.indicator
            (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ s))
            (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d))) =
          fun _ ↦ 0 := by
        ext ω
        rw [Set.indicator_of_notMem ((not_congr (hmem ω)).mpr hRr)]
      simp [hcongr]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    setLIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hR.le),
    lintegral_const_mul _ ((measurable_id'.pow_const _).ennreal_ofReal)]
  have hs' : (2 * (d : ℝ) + 1) + s < -1 := by linarith
  rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hs' hR]
  have harea : HeisenbergGroupN.koranyiSurfaceMeasure d Set.univ =
      ENNReal.ofReal (HeisenbergGroupN.koranyiSphereArea d) := by
    rw [HeisenbergGroupN.koranyiSphereArea_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have harea_nn : 0 ≤ HeisenbergGroupN.koranyiSphereArea d := by
    rw [HeisenbergGroupN.koranyiSphereArea_def]
    exact ENNReal.toReal_nonneg
  rw [harea, ← ENNReal.ofReal_mul harea_nn]
  congr 1
  have hexp : (2 * (d : ℝ) + 1) + s + 1 = 2 * (d : ℝ) + 2 + s := by ring
  rw [hexp, mul_div_assoc']

/-- **Exterior power extremal family $f_\varepsilon$ (`main.tex:341-343`)**:
$$f_\varepsilon(x) = \prod_{i=1}^m
  \begin{cases}
    0, & |x_i|_h \le 1, \\
    |x_i|_h^{-(Q_i / p + \varepsilon)}, & |x_i|_h > 1.
  \end{cases}$$ -/
noncomputable def eWeightedHardyExtremalWitness {m : ℕ} (n : Fin m → ℕ)
    (p ε : ℝ) (x : HeisenbergProduct n) : ℝ≥0∞ :=
  ∏ i : Fin m,
    (Metric.closedBall (1 : HeisenbergGroupN (n i)) 1)ᶜ.indicator
      (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p - ε)))
      (x i)

theorem eWeightedHardyExtremalWitness_def {m : ℕ} (n : Fin m → ℕ)
    (p ε : ℝ) (x : HeisenbergProduct n) :
    eWeightedHardyExtremalWitness n p ε x =
      ∏ i : Fin m,
        (Metric.closedBall (1 : HeisenbergGroupN (n i)) 1)ᶜ.indicator
          (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p - ε)))
          (x i) := by rfl

theorem measurable_eWeightedHardyExtremalWitness {m : ℕ} (n : Fin m → ℕ) (p ε : ℝ) :
    Measurable (eWeightedHardyExtremalWitness n p ε) := by
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact ((((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
    measurableSet_closedBall.compl).comp (measurable_pi_apply i)

/-- **Exact $L^p$ integral of the exterior extremal witness $f_\varepsilon$ (`main.tex:345-347`)**:
$$\|f_\varepsilon\|_{L^p(\prod_{i=1}^m \mathbb{H}^{n_i})}^p =
  \prod_{i=1}^m \frac{\omega_{Q_i}}{\varepsilon p}.$$ -/
theorem lintegral_eWeightedHardyExtremalWitness_rpow {m : ℕ} (n : Fin m → ℕ)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∫⁻ x : HeisenbergProduct n, (eWeightedHardyExtremalWitness n p ε x) ^ p =
      ∏ i : Fin m,
        ENNReal.ofReal (HeisenbergGroupN.koranyiSphereArea (n i) / (ε * p)) := by
  have hcongr : (fun x : HeisenbergProduct n ↦ (eWeightedHardyExtremalWitness n p ε x) ^ p) =
      fun x ↦ ∏ i : Fin m,
        (Metric.closedBall (1 : HeisenbergGroupN (n i)) 1)ᶜ.indicator
          (fun η ↦ ENNReal.ofReal
            (HeisenbergGroupN.koranyiNorm η ^ ((-homDimAt n i / p - ε) * p)))
          (x i) := by
    ext x
    rw [eWeightedHardyExtremalWitness_def, ← ENNReal.prod_rpow_of_nonneg hp.le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i ∈ (Metric.closedBall (1 : HeisenbergGroupN (n i)) 1)ᶜ
    · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxi,
        ENNReal.ofReal_rpow_of_nonneg
          (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _) hp.le,
        ← Real.rpow_mul (HeisenbergGroupN.koranyiNorm_nonneg _)]
    · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxi,
        ENNReal.zero_rpow_of_pos hp]
  rw [hcongr, lintegral_heisenbergProduct_prod_eq_prod]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator measurableSet_closedBall.compl]
    have hexp : (-homDimAt n i / p - ε) * p = -(2 * (n i : ℝ) + 2) - ε * p := by
      rw [homDimAt_def]
      field_simp [hp.ne']
    have hs : (-homDimAt n i / p - ε) * p < -(2 * (n i : ℝ) + 2) := by
      rw [hexp]
      nlinarith
    rw [setLIntegral_compl_closedBall_koranyiNorm_rpow (n i) hs zero_lt_one]
    congr 1
    rw [hexp, Real.one_rpow]
    have hsum : 2 * (n i : ℝ) + 2 + (-(2 * (n i : ℝ) + 2) - ε * p) = -(ε * p) := by ring
    rw [hsum]
    ring
  · intro i
    exact (((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
      measurableSet_closedBall.compl

theorem eLpNorm_eWeightedHardyExtremalWitness_pos {m : ℕ} (n : Fin m → ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    0 < eLpNorm (eWeightedHardyExtremalWitness n p.toReal ε) p volume := by
  have hp_pos : 0 < p.toReal := toReal_pos_of_one_le hp hptop
  rw [TauCeti.eLpNorm_eq_lintegral_rpow (ne_zero_of_one_le hp) hptop
      (measurable_eWeightedHardyExtremalWitness n p.toReal ε).aemeasurable,
    lintegral_eWeightedHardyExtremalWitness_rpow n hp_pos hε]
  refine ENNReal.rpow_pos (lt_of_le_of_ne zero_le (Ne.symm ?_))
    (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have hω : 0 < HeisenbergGroupN.koranyiSphereArea (n i) := by
    rw [HeisenbergGroupN.koranyiSphereArea_eq]
    exact mul_pos (by positivity)
      (ENNReal.toReal_pos (HeisenbergGroupN.unitKoranyiBallVol_pos (n i)).ne'
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top (n i)).ne)
  exact div_pos hω (mul_pos hε hp_pos)

theorem eLpNorm_eWeightedHardyExtremalWitness_ne_top {m : ℕ} (n : Fin m → ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (eWeightedHardyExtremalWitness n p.toReal ε) p volume ≠ ∞ := by
  rw [TauCeti.eLpNorm_eq_lintegral_rpow (ne_zero_of_one_le hp) hptop
      (measurable_eWeightedHardyExtremalWitness n p.toReal ε).aemeasurable,
    lintegral_eWeightedHardyExtremalWitness_rpow n (toReal_pos_of_one_le hp hptop) hε]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne

/-- **Pointwise formula for $\mathcal{P}_{\varphi,m}(f_\varepsilon)(x)$ (`main.tex:349-351`)**:
for every $x \in \prod_{i=1}^m \mathbb{H}^{n_i}$ with $|x_i|_h > 1$ for all $1 \le i \le m$,
$$\mathcal{P}_{\varphi,m}(f_\varepsilon)(x) =
  \left(\prod_{i=1}^m |x_i|_h^{-Q_i/p - \varepsilon}\right)
  \int_{t \in \prod_{i=1}^m (|x_i|_h^{-1}, 1)}^-
    \left(\prod_{i=1}^m t_i^{-Q_i/p - \varepsilon}\right) \varphi(t)\,dt.$$ -/
theorem eWeightedProductHardyOp_eWeightedHardyExtremalWitness_eq {m : ℕ} (n : Fin m → ℕ)
    (φ : (Fin m → ℝ) → ℝ≥0∞) (p ε : ℝ) {x : HeisenbergProduct n}
    (hx : ∀ i : Fin m, 1 < HeisenbergGroupN.koranyiNorm (x i)) :
    eWeightedProductHardyOp φ (eWeightedHardyExtremalWitness n p ε) x =
      (∏ i : Fin m, ENNReal.ofReal
        (HeisenbergGroupN.koranyiNorm (x i) ^ (-homDimAt n i / p - ε))) *
      ∫⁻ t in (Set.pi Set.univ fun i : Fin m ↦
          Set.Ioo (HeisenbergGroupN.koranyiNorm (x i))⁻¹ 1),
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i / p - ε))) * φ t := by
  have hm_box : MeasurableSet (Set.pi Set.univ fun i : Fin m ↦
      Set.Ioo (HeisenbergGroupN.koranyiNorm (x i))⁻¹ 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hsub : (Set.pi Set.univ fun i : Fin m ↦
      Set.Ioo (HeisenbergGroupN.koranyiNorm (x i))⁻¹ 1) ⊆ openUnitCube m := by
    intro t ht
    rw [Set.mem_univ_pi] at ht
    rw [mem_openUnitCube_iff]
    intro i
    have hxi : 0 < (HeisenbergGroupN.koranyiNorm (x i))⁻¹ :=
      inv_pos.mpr (zero_lt_one.trans (hx i))
    exact ⟨hxi.trans (ht i).1, (ht i).2⟩
  rw [eWeightedProductHardyOp_eq_openUnitCube,
    ← lintegral_const_mul' _ _ (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne,
    ← Set.inter_eq_self_of_subset_left hsub,
    ← setLIntegral_indicator hm_box]
  refine setLIntegral_congr_fun (measurableSet_openUnitCube m) fun t ht ↦ ?_
  have ht_pos : ∀ i : Fin m, 0 < t i := fun i ↦ (mem_openUnitCube_iff.mp ht i).1
  by_cases hmem : t ∈ Set.pi Set.univ fun i : Fin m ↦
      Set.Ioo (HeisenbergGroupN.koranyiNorm (x i))⁻¹ 1
  · rw [Set.indicator_of_mem hmem, eWeightedHardyExtremalWitness_def]
    have hball : ∀ i : Fin m,
        productDilation t x i ∈ (Metric.closedBall (1 : HeisenbergGroupN (n i)) 1)ᶜ := by
      intro i
      rw [Set.mem_compl_iff, Metric.mem_closedBall, HeisenbergGroupN.dist_one_right,
        productDilation_apply, HeisenbergGroupN.koranyiNorm_dilation,
        abs_of_pos (ht_pos i), not_le]
      have hti : (HeisenbergGroupN.koranyiNorm (x i))⁻¹ < t i :=
        (Set.mem_univ_pi.mp hmem i).1
      have hxi_pos : 0 < HeisenbergGroupN.koranyiNorm (x i) := zero_lt_one.trans (hx i)
      exact (inv_lt_iff_one_lt_mul₀ hxi_pos).mp hti
    have hprod_split :
        (∏ i : Fin m,
          (Metric.closedBall (1 : HeisenbergGroupN (n i)) 1)ᶜ.indicator
            (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p - ε)))
            (productDilation t x i)) =
        (∏ i : Fin m, ENNReal.ofReal
          (HeisenbergGroupN.koranyiNorm (x i) ^ (-homDimAt n i / p - ε))) *
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i / p - ε))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hxi_pos : 0 < HeisenbergGroupN.koranyiNorm (x i) := zero_lt_one.trans (hx i)
      rw [Set.indicator_of_mem (hball i), productDilation_apply,
        HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos (ht_pos i),
        mul_comm (t i), Real.mul_rpow hxi_pos.le (ht_pos i).le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hxi_pos.le _)]
    rw [hprod_split, mul_assoc]
  · rw [Set.indicator_of_notMem hmem, eWeightedHardyExtremalWitness_def]
    rw [Set.mem_univ_pi, not_forall] at hmem
    rcases hmem with ⟨i, hi⟩
    have hnot : productDilation t x i ∉
        (Metric.closedBall (1 : HeisenbergGroupN (n i)) 1)ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, HeisenbergGroupN.dist_one_right,
        productDilation_apply, HeisenbergGroupN.koranyiNorm_dilation,
        abs_of_pos (ht_pos i), not_not]
      have hti_lt : t i < 1 := (mem_openUnitCube_iff.mp ht i).2
      have hti_le : t i ≤ (HeisenbergGroupN.koranyiNorm (x i))⁻¹ := by
        by_contra hlt
        exact hi ⟨not_le.mp hlt, hti_lt⟩
      have hxi_pos : 0 < HeisenbergGroupN.koranyiNorm (x i) := zero_lt_one.trans (hx i)
      calc t i * HeisenbergGroupN.koranyiNorm (x i)
          ≤ (HeisenbergGroupN.koranyiNorm (x i))⁻¹ * HeisenbergGroupN.koranyiNorm (x i) :=
            mul_le_mul_of_nonneg_right hti_le hxi_pos.le
        _ = 1 := inv_mul_cancel₀ hxi_pos.ne'
    have hzero : (∏ j : Fin m,
        (Metric.closedBall (1 : HeisenbergGroupN (n j)) 1)ᶜ.indicator
          (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n j / p - ε)))
          (productDilation t x j)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Set.indicator_of_notMem hnot]
    rw [hzero, zero_mul]

/-- **Pointwise lower bound on the truncated exterior region $|x_i|_h > \delta^{-1}$
(`main.tex:358-359`)**:
for $0 < \delta < 1$, $\varepsilon > 0$, and $x$ with $|x_i|_h > \delta^{-1}$ for all $i$,
$$\left(\int_{t \in (\delta, 1)^m}^- \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \varphi(t)\,dt\right)
  \left(\prod_{i=1}^m |x_i|_h^{-Q_i / p - \varepsilon}\right) \le
  \mathcal{P}_{\varphi,m}(f_\varepsilon)(x).$$ -/
theorem truncatedIntegral_mul_le_eWeightedProductHardyOp_eWeightedHardyExtremalWitness
    {m : ℕ} (n : Fin m → ℕ) (φ : (Fin m → ℝ) → ℝ≥0∞)
    {p ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {x : HeisenbergProduct n}
    (hx : ∀ i : Fin m, x i ∈ (Metric.closedBall (1 : HeisenbergGroupN (n i)) δ⁻¹)ᶜ) :
    (∫⁻ t in truncatedOpenUnitCube m δ,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i / p))) * φ t) *
      (∏ i : Fin m,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (x i) ^ (-homDimAt n i / p - ε))) ≤
      eWeightedProductHardyOp φ (eWeightedHardyExtremalWitness n p ε) x := by
  have hx_gt : ∀ i : Fin m, δ⁻¹ < HeisenbergGroupN.koranyiNorm (x i) := by
    intro i
    have hxi := hx i
    rwa [Set.mem_compl_iff, Metric.mem_closedBall, HeisenbergGroupN.dist_one_right, not_le] at hxi
  have hx1 : ∀ i : Fin m, 1 < HeisenbergGroupN.koranyiNorm (x i) := fun i ↦
    (one_lt_inv₀ hδ0 |>.mpr hδ1).trans (hx_gt i)
  rw [eWeightedProductHardyOp_eWeightedHardyExtremalWitness_eq n φ p ε hx1, mul_comm]
  refine mul_le_mul' le_rfl ?_
  have hsub : truncatedOpenUnitCube m δ ⊆
      Set.pi Set.univ fun i : Fin m ↦
        Set.Ioo (HeisenbergGroupN.koranyiNorm (x i))⁻¹ 1 := by
    intro t ht
    rw [mem_truncatedOpenUnitCube_iff] at ht
    rw [Set.mem_univ_pi]
    intro i
    have hinv : (HeisenbergGroupN.koranyiNorm (x i))⁻¹ < δ :=
      inv_lt_of_inv_lt₀ hδ0 (hx_gt i)
    exact ⟨hinv.trans (ht i).1, (ht i).2⟩
  refine (lintegral_mono_set hsub).trans' ?_
  refine setLIntegral_mono' (measurableSet_truncatedOpenUnitCube m δ) fun t ht ↦ ?_
  refine mul_le_mul' (Finset.prod_le_prod fun i _ ↦ ?_) le_rfl
  have hti := mem_truncatedOpenUnitCube_iff.mp ht i
  have hti_pos : 0 < t i := hδ0.trans hti.1
  refine ENNReal.ofReal_le_ofReal ?_
  exact Real.rpow_le_rpow_of_exponent_ge hti_pos hti.2.le (by linarith)

/-- **$L^p$ lower bound on the exterior extremal witness $f_\varepsilon$ (`main.tex:355-363`)**:
for $1 \le p < \infty$, $0 < \delta < 1$, and $\varepsilon > 0$,
$$\left(\int_{t \in (\delta, 1)^m}^- \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \varphi(t)\,dt\right)
  \left(\prod_{i=1}^m \delta^\varepsilon\right) \|f_\varepsilon\|_{L^p} \le
  \|\mathcal{P}_{\varphi,m}(f_\varepsilon)\|_{L^p}.$$ -/
theorem truncatedIntegral_mul_eLpNorm_le_eWeightedProductHardyOp
    {m : ℕ} (n : Fin m → ℕ) (φ : (Fin m → ℝ) → ℝ≥0∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫⁻ t in truncatedOpenUnitCube m δ,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i / p.toReal))) * φ t) *
      (∏ _i : Fin m, ENNReal.ofReal (δ ^ ε)) *
      eLpNorm (eWeightedHardyExtremalWitness n p.toReal ε) p volume ≤
      eLpNorm
        (eWeightedProductHardyOp φ (eWeightedHardyExtremalWitness n p.toReal ε))
        p volume := by
  have hp_pos : 0 < p.toReal := toReal_pos_of_one_le hp hptop
  have hp0 : p ≠ 0 := ne_zero_of_one_le hp
  let Iδ : ℝ≥0∞ := ∫⁻ t in truncatedOpenUnitCube m δ,
    (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i / p.toReal))) * φ t
  let gδ : HeisenbergProduct n → ℝ≥0∞ := fun x ↦
    ∏ i : Fin m,
      (Metric.closedBall (1 : HeisenbergGroupN (n i)) δ⁻¹)ᶜ.indicator
        (fun η ↦ ENNReal.ofReal
          (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p.toReal - ε)))
        (x i)
  have hm_gδ : Measurable gδ := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact ((((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
      measurableSet_closedBall.compl).comp (measurable_pi_apply i)
  have hpt : ∀ x : HeisenbergProduct n,
      Iδ * gδ x ≤
        eWeightedProductHardyOp φ (eWeightedHardyExtremalWitness n p.toReal ε) x := by
    intro x
    by_cases hx : ∀ i : Fin m, x i ∈ (Metric.closedBall (1 : HeisenbergGroupN (n i)) δ⁻¹)ᶜ
    · have hgδ : gδ x = ∏ i : Fin m,
          ENNReal.ofReal
            (HeisenbergGroupN.koranyiNorm (x i) ^ (-homDimAt n i / p.toReal - ε)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Set.indicator_of_mem (hx i)]
      rw [hgδ]
      exact truncatedIntegral_mul_le_eWeightedProductHardyOp_eWeightedHardyExtremalWitness
        n φ hε hδ0 hδ1 hx
    · push Not at hx
      rcases hx with ⟨i, hxi⟩
      have hgδ : gδ x = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [Set.indicator_of_notMem hxi]
      simp [hgδ]
  have hint_gδ : ∫⁻ x : HeisenbergProduct n, (gδ x) ^ p.toReal =
      (∏ i : Fin m, ENNReal.ofReal (δ ^ (ε * p.toReal))) *
        ∫⁻ x : HeisenbergProduct n,
          (eWeightedHardyExtremalWitness n p.toReal ε x) ^ p.toReal := by
    have hcongr : (fun x : HeisenbergProduct n ↦ (gδ x) ^ p.toReal) =
        fun x ↦ ∏ i : Fin m,
          (Metric.closedBall (1 : HeisenbergGroupN (n i)) δ⁻¹)ᶜ.indicator
            (fun η ↦ ENNReal.ofReal
              (HeisenbergGroupN.koranyiNorm η ^ ((-homDimAt n i / p.toReal - ε) * p.toReal)))
            (x i) := by
      ext x
      rw [← ENNReal.prod_rpow_of_nonneg hp_pos.le]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hxi : x i ∈ (Metric.closedBall (1 : HeisenbergGroupN (n i)) δ⁻¹)ᶜ
      · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxi,
          ENNReal.ofReal_rpow_of_nonneg
            (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _) hp_pos.le,
          ← Real.rpow_mul (HeisenbergGroupN.koranyiNorm_nonneg _)]
      · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxi,
          ENNReal.zero_rpow_of_pos hp_pos]
    rw [hcongr, lintegral_heisenbergProduct_prod_eq_prod,
      lintegral_eWeightedHardyExtremalWitness_rpow n hp_pos hε,
      ← Finset.prod_mul_distrib]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [lintegral_indicator measurableSet_closedBall.compl]
      have hexp : (-homDimAt n i / p.toReal - ε) * p.toReal =
          -(2 * (n i : ℝ) + 2) - ε * p.toReal := by
        rw [homDimAt_def]
        field_simp [hp_pos.ne']
      have hs : (-homDimAt n i / p.toReal - ε) * p.toReal < -(2 * (n i : ℝ) + 2) := by
        rw [hexp]; nlinarith
      rw [setLIntegral_compl_closedBall_koranyiNorm_rpow (n i) hs (inv_pos.mpr hδ0),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ0.le _)]
      congr 1
      rw [hexp]
      have hsum : 2 * (n i : ℝ) + 2 + (-(2 * (n i : ℝ) + 2) - ε * p.toReal) =
          -(ε * p.toReal) := by ring
      rw [hsum, Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le, inv_inv]
      ring
    · intro i
      exact (((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
        measurableSet_closedBall.compl
  have hle_norm : eLpNorm (fun x ↦ Iδ * gδ x) p volume ≤
      eLpNorm
        (eWeightedProductHardyOp φ (eWeightedHardyExtremalWitness n p.toReal ε))
        p volume := by
    refine eLpNorm_mono_eNorm (hm_gδ.const_mul Iδ).aestronglyMeasurable fun x ↦ ?_
    rw [eNorm_eq_self, eNorm_eq_self]
    exact hpt x
  refine hle_norm.trans_eq' ?_
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop (hm_gδ.const_mul Iδ).aemeasurable,
    TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop
      (measurable_eWeightedHardyExtremalWitness n p.toReal ε).aemeasurable]
  have hmul : (fun x : HeisenbergProduct n ↦ (Iδ * gδ x) ^ p.toReal) =
      fun x ↦ Iδ ^ p.toReal * (gδ x) ^ p.toReal := by
    ext x
    exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
  have hδ_rpow : (∏ i : Fin m, ENNReal.ofReal (δ ^ (ε * p.toReal))) ^ (1 / p.toReal) =
      ∏ i : Fin m, ENNReal.ofReal (δ ^ ε) := by
    rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ0.le _) (by positivity),
      ← Real.rpow_mul hδ0.le, mul_assoc, mul_one_div_cancel hp_pos.ne', mul_one]
  rw [hmul, lintegral_const_mul _ (hm_gδ.pow_const p.toReal), hint_gδ,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    hδ_rpow, ← mul_assoc]

/-- **Necessity lower bound for the product weighted Hardy operator (`main.tex:353-372`)**:
for $1 \le p \le \infty$, if $\|\mathcal{P}_{\varphi,m}(f)\|_{L^p} \le C \|f\|_{L^p}$ for all
measurable $f$, then
$$\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \varphi(t)\,dt \le C.$$ -/
theorem eWeightedHardyIntegral_le_of_bound {m : ℕ} (n : Fin m → ℕ)
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hC : ∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
      eLpNorm (eWeightedProductHardyOp φ f) p volume ≤ C * eLpNorm f p volume) :
    eWeightedHardyIntegral n φ p ≤ C := by
  by_cases hptop : p = ∞
  · subst hptop
    have h1 := hC (fun _ : HeisenbergProduct n ↦ (1 : ℝ≥0∞)) measurable_const
    have hconst : eWeightedProductHardyOp φ (fun _ : HeisenbergProduct n ↦ (1 : ℝ≥0∞)) =
        fun _ : HeisenbergProduct n ↦ eWeightedHardyIntegral n φ ∞ := by
      ext x
      simp [eWeightedProductHardyOp_def, eWeightedHardyIntegral_top]
    rw [hconst, eLpNorm_exponent_top measurable_const.aestronglyMeasurable,
      eLpNorm_exponent_top measurable_const.aestronglyMeasurable,
      eLpNormEssSup_const _ (volume_heisenbergProduct_ne_zero n),
      eLpNormEssSup_const _ (volume_heisenbergProduct_ne_zero n)] at h1
    simpa using h1
  · have hm_Ψ : Measurable (fun t : Fin m → ℝ ↦
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i / p.toReal))) * φ t) :=
      (Finset.measurable_prod _ fun i _ ↦
        ((measurable_pi_apply i).pow_const _).ennreal_ofReal).mul hφ
    rw [eWeightedHardyIntegral_eq_openUnitCube]
    simp_rw [ENNReal.toReal_inv, ← div_eq_mul_inv]
    rw [setLIntegral_openUnitCube_eq_iSup_truncatedOpenUnitCube hm_Ψ]
    refine iSup_le fun k ↦ ?_
    let δ : ℝ := ((k : ℝ) + 2)⁻¹
    have hδ0 : 0 < δ := inv_pos.mpr (by positivity)
    have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    let Iδ : ℝ≥0∞ := ∫⁻ t in truncatedOpenUnitCube m δ,
      (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i / p.toReal))) * φ t
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        Iδ * ENNReal.ofReal ((δ ^ ε) ^ m) ≤ C := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hle := (truncatedIntegral_mul_eLpNorm_le_eWeightedProductHardyOp
        n φ hp hptop hε hδ0 hδ1).trans
        (hC (eWeightedHardyExtremalWitness n p.toReal ε)
          (measurable_eWeightedHardyExtremalWitness n p.toReal ε))
      have hprod_δ : (∏ _i : Fin m, ENNReal.ofReal (δ ^ ε)) =
          ENNReal.ofReal ((δ ^ ε) ^ m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (Real.rpow_nonneg hδ0.le _)]
      rw [hprod_δ] at hle
      have hnorm0 := (eLpNorm_eWeightedHardyExtremalWitness_pos n hp hptop hε).ne'
      have hnorm_top := eLpNorm_eWeightedHardyExtremalWitness_ne_top n hp hptop hε
      calc Iδ * ENNReal.ofReal ((δ ^ ε) ^ m)
          = (Iδ * ENNReal.ofReal ((δ ^ ε) ^ m) *
              eLpNorm (eWeightedHardyExtremalWitness n p.toReal ε) p volume) *
              (eLpNorm (eWeightedHardyExtremalWitness n p.toReal ε) p volume)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hnorm0 hnorm_top, mul_one]
        _ ≤ (C * eLpNorm (eWeightedHardyExtremalWitness n p.toReal ε) p volume) *
              (eLpNorm (eWeightedHardyExtremalWitness n p.toReal ε) p volume)⁻¹ :=
            mul_le_mul' hle le_rfl
        _ = C := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hnorm0 hnorm_top, mul_one]
    have htend : Tendsto
        (fun ε : ℝ ↦ Iδ * ENNReal.ofReal ((δ ^ ε) ^ m))
        (𝓝[>] (0 : ℝ)) (𝓝 Iδ) := by
      have h1 : Iδ = Iδ * ENNReal.ofReal ((δ ^ (0 : ℝ)) ^ m) := by simp
      conv_rhs => rw [h1]
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      refine ENNReal.Tendsto.const_mul ?_ (Or.inl (by simp))
      have hcont : Continuous (fun ε : ℝ ↦ ENNReal.ofReal ((δ ^ ε) ^ m)) :=
        ENNReal.continuous_ofReal.comp
          ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hδ0.ne').pow m)
      exact hcont.tendsto 0
    exact le_of_tendsto htend hbound

/-- **Theorem 2 (`main.tex:300-305`, sharp operator-norm form)**:
For $1 \le p \le \infty$ and every nonnegative measurable weight
$\varphi : [0, 1]^m \to [0, \infty]$, the weighted Hardy operator $\mathcal{P}_{\varphi,m}$ on
$L^p(\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m})$ satisfies the upper bound
$\|\mathcal{P}_{\varphi,m}(f)\|_{L^p} \le \mathcal{C}_{\varphi,m,p}\,\|f\|_{L^p}$ with sharp
operator norm $\mathcal{C}_{\varphi,m,p} = \text{eWeightedHardyIntegral } n\,\varphi\,p$. -/
theorem sharp_eWeightedProductHardyOp_bound {m : ℕ} (n : Fin m → ℕ)
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
      eLpNorm (eWeightedProductHardyOp φ f) p volume ≤
        eWeightedHardyIntegral n φ p * eLpNorm f p volume) ∧
    (∀ C : ℝ≥0∞,
      (∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
        eLpNorm (eWeightedProductHardyOp φ f) p volume ≤ C * eLpNorm f p volume) →
      eWeightedHardyIntegral n φ p ≤ C) :=
  ⟨fun _ hf ↦ eLpNorm_eWeightedProductHardyOp_le hφ hf hp,
    fun _ hC ↦ eWeightedHardyIntegral_le_of_bound n hφ hp hC⟩

/-- **Theorem 2 (`main.tex:300-305`, necessary and sufficient condition)**:
Let $1 \le p \le \infty$ and let $\varphi : [0, 1]^m \to [0, \infty]$ be measurable. Then the
weighted product Hardy operator $\mathcal{P}_{\varphi,m}$ is bounded on
$L^p(\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m})$ if and only if
$$\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \varphi(t)\,dt < \infty.$$ -/
theorem eWeightedProductHardyOp_bounded_iff {m : ℕ} (n : Fin m → ℕ)
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
        eLpNorm (eWeightedProductHardyOp φ f) p volume ≤ C * eLpNorm f p volume) ↔
      eWeightedHardyIntegral n φ p < ∞ := by
  constructor
  · rintro ⟨C, hC_lt, hC⟩
    exact (eWeightedHardyIntegral_le_of_bound n hφ hp hC).trans_lt hC_lt
  · intro hlt
    exact ⟨eWeightedHardyIntegral n φ p, hlt,
      fun _ hf ↦ eLpNorm_eWeightedProductHardyOp_le hφ hf hp⟩

end NecessityHardy

/-! ### 4. Necessity and Sharp Operator Norm for Theorem 3 -/

section NecessityCesaro

/-- **Pointwise lower bound for $\mathcal{P}^*_{\varphi,m}(g_\varepsilon)(x)$ on the punctured
ball $\prod_{i=1}^m (B(1, \delta) \setminus \{1\})$**:
for $0 < \delta < 1$, $\varepsilon > 0$,
$g_\varepsilon = \text{eHardyExtremalWitness } n\,p\,\varepsilon$,
and $x$ with $0 < |x_i|_h < \delta$ for all $1 \le i \le m$,
$$\left(\int_{t \in (\delta, 1)^m}^-
    \left(\prod_{i=1}^m t_i^{-Q_i(1 - 1/p)}\right) \varphi(t)\,dt\right)
  \left(\prod_{i=1}^m |x_i|_h^{-Q_i / p + \varepsilon}\right) \le
  \mathcal{P}^*_{\varphi,m}(g_\varepsilon)(x).$$ -/
theorem truncatedCesaroIntegral_mul_le_eWeightedProductCesaroOp_eHardyExtremalWitness
    {m : ℕ} (n : Fin m → ℕ) (φ : (Fin m → ℝ) → ℝ≥0∞)
    {p ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    {x : HeisenbergProduct n}
    (hx : ∀ i : Fin m, x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) δ \ {1}) :
    (∫⁻ t in truncatedOpenUnitCube m δ,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - 1 / p)))) * φ t) *
      (∏ i : Fin m,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (x i) ^ (-homDimAt n i / p + ε))) ≤
      eWeightedProductCesaroOp φ (eHardyExtremalWitness n p ε) x := by
  rw [eWeightedProductCesaroOp_eq_openUnitCube, mul_comm,
    ← lintegral_const_mul' _ _ (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne]
  refine (lintegral_mono_set (truncatedOpenUnitCube_subset_openUnitCube hδ0.le)).trans' ?_
  refine setLIntegral_mono' (measurableSet_truncatedOpenUnitCube m δ) fun t ht ↦ ?_
  have ht_mem := mem_truncatedOpenUnitCube_iff.mp ht
  have hball : ∀ i : Fin m,
      productDilation (fun j ↦ (t j)⁻¹) x i ∈
        Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1} := by
    intro i
    have hti0 : 0 < t i := hδ0.trans (ht_mem i).1
    have hxi_lt : HeisenbergGroupN.koranyiNorm (x i) < δ := by
      simpa [Metric.mem_ball, HeisenbergGroupN.dist_eq] using (hx i).1
    have hxi_pos : 0 < HeisenbergGroupN.koranyiNorm (x i) :=
      HeisenbergGroupN.koranyiNorm_pos_of_ne_one (hx i).2
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right, productDilation_apply,
        HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hti0),
        inv_mul_lt_iff₀ hti0, mul_one]
      exact hxi_lt.trans (ht_mem i).1
    · intro h1
      have hnorm : HeisenbergGroupN.koranyiNorm
          (productDilation (fun j ↦ (t j)⁻¹) x i) = 0 := by
        rw [Set.mem_singleton_iff.mp h1, HeisenbergGroupN.koranyiNorm_one]
      rw [productDilation_apply, HeisenbergGroupN.koranyiNorm_dilation,
        abs_of_pos (inv_pos.mpr hti0)] at hnorm
      exact (mul_pos (inv_pos.mpr hti0) hxi_pos).ne' hnorm
  rw [eHardyExtremalWitness_def, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hti0 : 0 < t i := hδ0.trans (ht_mem i).1
  have hti1 : t i ≤ 1 := (ht_mem i).2.le
  have hxi_pos : 0 < HeisenbergGroupN.koranyiNorm (x i) :=
    HeisenbergGroupN.koranyiNorm_pos_of_ne_one (hx i).2
  rw [Set.indicator_of_mem (hball i), productDilation_apply,
    HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hti0),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hxi_pos.le _),
    ← ENNReal.ofReal_mul
      (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hti0.le) hxi_pos.le) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (inv_nonneg.mpr hti0.le) hxi_pos.le,
    Real.inv_rpow hti0.le, ← Real.rpow_neg hti0.le,
    mul_right_comm, ← Real.rpow_add hti0,
    mul_comm (HeisenbergGroupN.koranyiNorm (x i) ^ _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hxi_pos.le _)
  refine Real.rpow_le_rpow_of_exponent_ge hti0 hti1 ?_
  have hring : -(-homDimAt n i / p + ε) + -homDimAt n i =
      -homDimAt n i * (1 - 1 / p) - ε := by ring
  linarith

/-- **$L^p$ lower bound for $\mathcal{P}^*_{\varphi,m}(g_\varepsilon)$**:
for $1 \le p < \infty$, $0 < \delta$, and $\varepsilon > 0$,
$$\left(\int_{t \in (\delta, 1)^m}^-
    \left(\prod_{i=1}^m t_i^{-Q_i(1 - 1/p)}\right) \varphi(t)\,dt\right)
  \left(\prod_{i=1}^m \delta^\varepsilon\right) \|g_\varepsilon\|_{L^p} \le
  \|\mathcal{P}^*_{\varphi,m}(g_\varepsilon)\|_{L^p}.$$ -/
theorem truncatedCesaroIntegral_mul_eLpNorm_le_eWeightedProductCesaroOp
    {m : ℕ} (n : Fin m → ℕ) (φ : (Fin m → ℝ) → ℝ≥0∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    (∫⁻ t in truncatedOpenUnitCube m δ,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - 1 / p.toReal)))) * φ t) *
      (∏ _i : Fin m, ENNReal.ofReal (δ ^ ε)) *
      eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume ≤
      eLpNorm
        (eWeightedProductCesaroOp φ (eHardyExtremalWitness n p.toReal ε))
        p volume := by
  have hp_pos : 0 < p.toReal := toReal_pos_of_one_le hp hptop
  have hp0 : p ≠ 0 := ne_zero_of_one_le hp
  let Iδ : ℝ≥0∞ := ∫⁻ t in truncatedOpenUnitCube m δ,
    (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - 1 / p.toReal)))) * φ t
  let gδ : HeisenbergProduct n → ℝ≥0∞ := fun x ↦
    ∏ i : Fin m,
      (Metric.ball (1 : HeisenbergGroupN (n i)) δ \ {1}).indicator
        (fun η ↦ ENNReal.ofReal
          (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p.toReal + ε)))
        (x i)
  have hm_gδ : Measurable gδ := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact ((((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
      (measurableSet_ball.diff (measurableSet_singleton 1))).comp (measurable_pi_apply i)
  have hpt : ∀ x : HeisenbergProduct n,
      Iδ * gδ x ≤
        eWeightedProductCesaroOp φ (eHardyExtremalWitness n p.toReal ε) x := by
    intro x
    by_cases hx : ∀ i : Fin m, x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) δ \ {1}
    · have hgδ : gδ x = ∏ i : Fin m,
          ENNReal.ofReal
            (HeisenbergGroupN.koranyiNorm (x i) ^ (-homDimAt n i / p.toReal + ε)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Set.indicator_of_mem (hx i)]
      rw [hgδ]
      exact truncatedCesaroIntegral_mul_le_eWeightedProductCesaroOp_eHardyExtremalWitness
        n φ hε hδ0 hx
    · push Not at hx
      rcases hx with ⟨i, hxi⟩
      have hgδ : gδ x = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [Set.indicator_of_notMem hxi]
      simp [hgδ]
  have hint_gδ : ∫⁻ x : HeisenbergProduct n, (gδ x) ^ p.toReal =
      (∏ i : Fin m, ENNReal.ofReal (δ ^ (ε * p.toReal))) *
        ∫⁻ x : HeisenbergProduct n,
          (eHardyExtremalWitness n p.toReal ε x) ^ p.toReal := by
    have hcongr : (fun x : HeisenbergProduct n ↦ (gδ x) ^ p.toReal) =
        fun x ↦ ∏ i : Fin m,
          (Metric.ball (1 : HeisenbergGroupN (n i)) δ \ {1}).indicator
            (fun η ↦ ENNReal.ofReal
              (HeisenbergGroupN.koranyiNorm η ^ ((-homDimAt n i / p.toReal + ε) * p.toReal)))
            (x i) := by
      ext x
      rw [← ENNReal.prod_rpow_of_nonneg hp_pos.le]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hxi : x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) δ \ {1}
      · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxi,
          ENNReal.ofReal_rpow_of_nonneg
            (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _) hp_pos.le,
          ← Real.rpow_mul (HeisenbergGroupN.koranyiNorm_nonneg _)]
      · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxi,
          ENNReal.zero_rpow_of_pos hp_pos]
    rw [hcongr, lintegral_heisenbergProduct_prod_eq_prod,
      lintegral_eHardyExtremalWitness_rpow n hp_pos hε,
      ← Finset.prod_mul_distrib]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [lintegral_indicator (measurableSet_ball.diff (measurableSet_singleton 1))]
      have hexp : (-homDimAt n i / p.toReal + ε) * p.toReal =
          -(2 * (n i : ℝ) + 2) + ε * p.toReal := by
        rw [homDimAt_def]
        field_simp [hp_pos.ne']
      have hs : -(2 * (n i : ℝ) + 2) < (-homDimAt n i / p.toReal + ε) * p.toReal := by
        rw [hexp]; nlinarith
      rw [setLIntegral_ball_diff_one_koranyiNorm_rpow (n i) hs hδ0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ0.le _)]
      congr 1
      have hsum : 2 * (n i : ℝ) + 2 + (-homDimAt n i / p.toReal + ε) * p.toReal =
          ε * p.toReal := by
        rw [hexp]; ring
      rw [hsum]
      ring
    · intro i
      exact (((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
        (measurableSet_ball.diff (measurableSet_singleton 1))
  have hle_norm : eLpNorm (fun x ↦ Iδ * gδ x) p volume ≤
      eLpNorm (eWeightedProductCesaroOp φ (eHardyExtremalWitness n p.toReal ε)) p volume := by
    refine eLpNorm_mono_eNorm (hm_gδ.const_mul Iδ).aestronglyMeasurable fun x ↦ ?_
    rw [eNorm_eq_self, eNorm_eq_self]
    exact hpt x
  refine hle_norm.trans_eq' ?_
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop (hm_gδ.const_mul Iδ).aemeasurable,
    TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop
      (measurable_eHardyExtremalWitness n p.toReal ε).aemeasurable]
  have hmul : (fun x : HeisenbergProduct n ↦ (Iδ * gδ x) ^ p.toReal) =
      fun x ↦ Iδ ^ p.toReal * (gδ x) ^ p.toReal := by
    ext x
    exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
  have hδ_rpow : (∏ i : Fin m, ENNReal.ofReal (δ ^ (ε * p.toReal))) ^ (1 / p.toReal) =
      ∏ i : Fin m, ENNReal.ofReal (δ ^ ε) := by
    rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ0.le _) (by positivity),
      ← Real.rpow_mul hδ0.le, mul_assoc, mul_one_div_cancel hp_pos.ne', mul_one]
  rw [hmul, lintegral_const_mul _ (hm_gδ.pow_const p.toReal), hint_gδ,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    hδ_rpow, ← mul_assoc]

/-- **Necessity lower bound for the product weighted Cesàro operator (`main.tex:306-312`)**:
for $1 \le p \le \infty$, if $\|\mathcal{P}^*_{\varphi,m}(f)\|_{L^p} \le C \|f\|_{L^p}$ for all
measurable $f$, then
$$\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i(1 - 1/p)}\right) \varphi(t)\,dt \le C.$$ -/
theorem eWeightedCesaroIntegral_le_of_bound {m : ℕ} (n : Fin m → ℕ)
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hC : ∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
      eLpNorm (eWeightedProductCesaroOp φ f) p volume ≤ C * eLpNorm f p volume) :
    eWeightedCesaroIntegral n φ p ≤ C := by
  by_cases hptop : p = ∞
  · subst hptop
    have h1 := hC (fun _ : HeisenbergProduct n ↦ (1 : ℝ≥0∞)) measurable_const
    have hconst : eWeightedProductCesaroOp φ (fun _ : HeisenbergProduct n ↦ (1 : ℝ≥0∞)) =
        fun _ : HeisenbergProduct n ↦ eWeightedCesaroIntegral n φ ∞ := by
      ext x
      simp [eWeightedProductCesaroOp_def, eWeightedCesaroIntegral_top]
    rw [hconst, eLpNorm_exponent_top measurable_const.aestronglyMeasurable,
      eLpNorm_exponent_top measurable_const.aestronglyMeasurable,
      eLpNormEssSup_const _ (volume_heisenbergProduct_ne_zero n),
      eLpNormEssSup_const _ (volume_heisenbergProduct_ne_zero n)] at h1
    simpa using h1
  · have hp_pos : 0 < p.toReal := toReal_pos_of_one_le hp hptop
    have hp0 : p ≠ 0 := ne_zero_of_one_le hp
    have hm_Ψ : Measurable (fun t : Fin m → ℝ ↦
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - 1 / p.toReal)))) * φ t) :=
      (Finset.measurable_prod _ fun i _ ↦
        ((measurable_pi_apply i).pow_const _).ennreal_ofReal).mul hφ
    rw [eWeightedCesaroIntegral_eq_openUnitCube]
    simp_rw [ENNReal.toReal_inv, ← one_div]
    rw [setLIntegral_openUnitCube_eq_iSup_truncatedOpenUnitCube hm_Ψ]
    refine iSup_le fun k ↦ ?_
    let δ : ℝ := ((k : ℝ) + 2)⁻¹
    have hδ0 : 0 < δ := inv_pos.mpr (by positivity)
    let Iδ : ℝ≥0∞ := ∫⁻ t in truncatedOpenUnitCube m δ,
      (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - 1 / p.toReal)))) * φ t
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        Iδ * ENNReal.ofReal ((δ ^ ε) ^ m) ≤ C := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hle := (truncatedCesaroIntegral_mul_eLpNorm_le_eWeightedProductCesaroOp
        n φ hp hptop hε hδ0).trans
        (hC (eHardyExtremalWitness n p.toReal ε)
          (measurable_eHardyExtremalWitness n p.toReal ε))
      have hprod_δ : (∏ _i : Fin m, ENNReal.ofReal (δ ^ ε)) =
          ENNReal.ofReal ((δ ^ ε) ^ m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (Real.rpow_nonneg hδ0.le _)]
      rw [hprod_δ] at hle
      have hnorm0 : eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume ≠ 0 := by
        rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop
          (measurable_eHardyExtremalWitness n p.toReal ε).aemeasurable]
        exact (ENNReal.rpow_pos (lintegral_eHardyExtremalWitness_rpow_pos n hp_pos hε)
          (lintegral_eHardyExtremalWitness_rpow_ne_top n hp_pos hε)).ne'
      have hnorm_top : eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume ≠ ∞ := by
        rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop
          (measurable_eHardyExtremalWitness n p.toReal ε).aemeasurable]
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (lintegral_eHardyExtremalWitness_rpow_ne_top n hp_pos hε)
      calc Iδ * ENNReal.ofReal ((δ ^ ε) ^ m)
          = (Iδ * ENNReal.ofReal ((δ ^ ε) ^ m) *
              eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume) *
              (eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hnorm0 hnorm_top, mul_one]
        _ ≤ (C * eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume) *
              (eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume)⁻¹ :=
            mul_le_mul' hle le_rfl
        _ = C := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hnorm0 hnorm_top, mul_one]
    have htend : Tendsto
        (fun ε : ℝ ↦ Iδ * ENNReal.ofReal ((δ ^ ε) ^ m))
        (𝓝[>] (0 : ℝ)) (𝓝 Iδ) := by
      have h1 : Iδ = Iδ * ENNReal.ofReal ((δ ^ (0 : ℝ)) ^ m) := by simp
      conv_rhs => rw [h1]
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      refine ENNReal.Tendsto.const_mul ?_ (Or.inl (by simp))
      have hcont : Continuous (fun ε : ℝ ↦ ENNReal.ofReal ((δ ^ ε) ^ m)) :=
        ENNReal.continuous_ofReal.comp
          ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hδ0.ne').pow m)
      exact hcont.tendsto 0
    exact le_of_tendsto htend hbound

/-- **Theorem 3 (`main.tex:306-311`, sharp operator-norm form)**:
For $1 \le p \le \infty$ and every nonnegative measurable weight
$\varphi : [0, 1]^m \to [0, \infty]$, the weighted Cesàro operator $\mathcal{P}^*_{\varphi,m}$ on
$L^p(\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m})$ satisfies the upper bound
$\|\mathcal{P}^*_{\varphi,m}(f)\|_{L^p} \le \mathcal{C}^*_{\varphi,m,p}\,\|f\|_{L^p}$ with sharp
operator norm $\mathcal{C}^*_{\varphi,m,p} = \text{eWeightedCesaroIntegral } n\,\varphi\,p$. -/
theorem sharp_eWeightedProductCesaroOp_bound {m : ℕ} (n : Fin m → ℕ)
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
      eLpNorm (eWeightedProductCesaroOp φ f) p volume ≤
        eWeightedCesaroIntegral n φ p * eLpNorm f p volume) ∧
    (∀ C : ℝ≥0∞,
      (∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
        eLpNorm (eWeightedProductCesaroOp φ f) p volume ≤ C * eLpNorm f p volume) →
      eWeightedCesaroIntegral n φ p ≤ C) :=
  ⟨fun _ hf ↦ eLpNorm_eWeightedProductCesaroOp_le hφ hf hp,
    fun _ hC ↦ eWeightedCesaroIntegral_le_of_bound n hφ hp hC⟩

/-- **Theorem 3 (`main.tex:306-311`, necessary and sufficient condition)**:
Let $1 \le p \le \infty$ and let $\varphi : [0, 1]^m \to [0, \infty]$ be measurable. Then the
weighted product Cesàro operator $\mathcal{P}^*_{\varphi,m}$ is bounded on
$L^p(\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m})$ if and only if
$$\int_{[0, 1]^m}^- \left(\prod_{i=1}^m t_i^{-Q_i(1 - 1/p)}\right) \varphi(t)\,dt < \infty.$$ -/
theorem eWeightedProductCesaroOp_bounded_iff {m : ℕ} (n : Fin m → ℕ)
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
        eLpNorm (eWeightedProductCesaroOp φ f) p volume ≤ C * eLpNorm f p volume) ↔
      eWeightedCesaroIntegral n φ p < ∞ := by
  constructor
  · rintro ⟨C, hC_lt, hC⟩
    exact (eWeightedCesaroIntegral_le_of_bound n hφ hp hC).trans_lt hC_lt
  · intro hlt
    exact ⟨eWeightedCesaroIntegral n φ p, hlt,
      fun _ hf ↦ eLpNorm_eWeightedProductCesaroOp_le hφ hf hp⟩

end NecessityCesaro

/-! ### 5. Concrete Non-Vacuity Witness for Theorems 1, 2, and 3 -/

section NonVacuity

/-- The power weight $\varphi(t) = \prod_{i=1}^m t_i^{Q_i}$ on $[0, 1]^m$, for which both
$\mathcal{P}_{\varphi,m}$ and $\mathcal{P}^*_{\varphi,m}$ have finite positive $L^p$ operator
norms for all $1 \le p \le \infty$. -/
noncomputable def powerProductWeight {m : ℕ} (n : Fin m → ℕ) (t : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin m, ENNReal.ofReal ((t i) ^ (homDimAt n i))

theorem measurable_powerProductWeight {m : ℕ} (n : Fin m → ℕ) :
    Measurable (powerProductWeight n) :=
  Finset.measurable_prod _ fun i _ ↦
    ((measurable_pi_apply i).pow_const _).ennreal_ofReal

theorem eWeightedHardyIntegral_powerProductWeight_lt_top {m : ℕ} (n : Fin m → ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eWeightedHardyIntegral n (powerProductWeight n) p < ∞ := by
  have hp_inv_le : p⁻¹.toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp)
  rw [eWeightedHardyIntegral_eq_openUnitCube]
  have hle : ∫⁻ t in openUnitCube m,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * p⁻¹.toReal))) *
          powerProductWeight n t ≤
      ∫⁻ _t in openUnitCube m, (1 : ℝ≥0∞) := by
    refine setLIntegral_mono' (measurableSet_openUnitCube m) fun t ht ↦ ?_
    rw [powerProductWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one fun i _ ↦ ?_
    have hti := mem_openUnitCube_iff.mp ht i
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hti.1.le _),
      ← Real.rpow_add hti.1, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : 0 ≤ -homDimAt n i * p⁻¹.toReal + homDimAt n i := by
      have hQ : 0 < homDimAt n i := homDimAt_pos n i
      nlinarith
    exact Real.rpow_le_one hti.1.le hti.2.le hexp
  refine hle.trans_lt ?_
  rw [setLIntegral_one, openUnitCube_def]
  change Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ))
    (Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1) < ∞
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Ioo]

theorem eWeightedCesaroIntegral_powerProductWeight_lt_top {m : ℕ} (n : Fin m → ℕ)
    (p : ℝ≥0∞) :
    eWeightedCesaroIntegral n (powerProductWeight n) p < ∞ := by
  rw [eWeightedCesaroIntegral_eq_openUnitCube]
  have hle : ∫⁻ t in openUnitCube m,
        (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * (1 - p⁻¹.toReal)))) *
          powerProductWeight n t ≤
      ∫⁻ _t in openUnitCube m, (1 : ℝ≥0∞) := by
    refine setLIntegral_mono' (measurableSet_openUnitCube m) fun t ht ↦ ?_
    rw [powerProductWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one fun i _ ↦ ?_
    have hti := mem_openUnitCube_iff.mp ht i
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hti.1.le _),
      ← Real.rpow_add hti.1, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : 0 ≤ -homDimAt n i * (1 - p⁻¹.toReal) + homDimAt n i := by
      have hQ : 0 < homDimAt n i := homDimAt_pos n i
      have h1 : -homDimAt n i * (1 - p⁻¹.toReal) + homDimAt n i =
          homDimAt n i * p⁻¹.toReal := by ring
      rw [h1]
      exact mul_nonneg hQ.le ENNReal.toReal_nonneg
    exact Real.rpow_le_one hti.1.le hti.2.le hexp
  refine hle.trans_lt ?_
  rw [setLIntegral_one, openUnitCube_def]
  change Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ))
    (Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1) < ∞
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Ioo]

end NonVacuity

end Papers.arxiv_2305_08679

end
