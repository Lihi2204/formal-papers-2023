module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v1, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06853.TractabilityBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Monte Carlo Upper Bound for Extreme $L_2$-Discrepancy

Probabilistic Monte Carlo upper bound $(6^{-d} - 12^{-d}) / N$ on the squared normalized extreme
$L_2$-discrepancy, the resulting upper bound on $N_{L_2^{\mathrm{extr}}}(\varepsilon, d)$ when
$2^d - 1 \le \varepsilon^2 N$, and the counterexample at $d = 12, \varepsilon = 3 / 4$ to the
claimed $(9 / 4)^d (1 - \varepsilon^2)$ lower bound.

## Main declarations

* `Papers.arxiv_2301_06853.exists_normL2ExtremeDiscrepancySq_le_avg`:
  existence of an $N$-point set in $[0, 1)^d$ with squared extreme $L_2$-discrepancy at most
  $(6^{-d} - 12^{-d}) / N$.
* `Papers.arxiv_2301_06853.inverseL2ExtremeDiscrepancy_le_of_two_pow_sub_one_le`:
  Monte Carlo upper bound $N_{L_2^{\mathrm{extr}}}(\varepsilon, d) \le N$ whenever
  $2^d - 1 \le \varepsilon^2 N$.
* `Papers.arxiv_2301_06853.inverseL2ExtremeDiscrepancy_three_fourths_twelve_lt`,
  `Papers.arxiv_2301_06853.not_forall_nine_fourths_pow_mul_le_inverseL2ExtremeDiscrepancy`:
  refutation at $d = 12, \varepsilon = 3 / 4$ of the $(9 / 4)^d (1 - \varepsilon^2)$ lower bound
  for ordered extreme $L_2$-discrepancy.

## Source correspondence

* `main.tex` (`arXiv:2301.06853v1`), line 222.

## Formalization notes

See `Papers/arxiv_2301_06853/README.md` (`## Formalization Notes`) regarding the $(9 / 4)^d$
intermediate exponent on line 222.
-/

public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal

private lemma setIntegral_pi_prod_local {d : ℕ} (s : Fin d → Set ℝ) (f : Fin d → ℝ → ℝ) :
    ∫ x in Set.pi Set.univ s, ∏ i, f i (x i) = ∏ i, ∫ t in s i, f i t := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma setIntegral_Ico_eq_interval_local {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ico a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma sqrt_zpow_neg_eq_rpow {c : ℝ} (hc : 0 ≤ c) (d : ℕ) :
    Real.sqrt (c ^ (-(d : ℤ))) = c ^ (-(d : ℝ) / 2) := by
  have hcast : c ^ (-(d : ℤ)) = c ^ (-(d : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_mul hc]; congr 1; ring

private lemma min_sub_mul_bounds {u v : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hv : v ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ min u v - u * v ∧ min u v - u * v ≤ 1 := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv]; exact ⟨by nlinarith [hu.1, hv.2], by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩
  · rw [min_eq_right hvu]; exact ⟨by nlinarith [hv.1, hu.2], by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μa : Measure α} {μb : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μa μb)
    {f : β → ℝ} (hf : AEStronglyMeasurable f μb) :
    ∫ x, f (φ x) ∂μa = ∫ y, f y ∂μb := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf)]

private lemma integral_Ico_mul_one_sub :
    ∫ u in Set.Ico (0 : ℝ) 1, u * (1 - u) = (6 : ℝ)⁻¹ := by
  rw [setIntegral_Ico_eq_interval_local zero_le_one,
    show (fun u : ℝ ↦ u * (1 - u)) = fun u ↦ u - u ^ 2 by ext; ring,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), integral_id, integral_pow]; norm_num

private lemma integral_Ico_min_sub_mul {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∫ v in Set.Ico (0 : ℝ) 1, (min u v - u * v) = u * (1 - u) / 2 := by
  have hm : Measurable fun v : ℝ ↦ min u v - u * v :=
    (measurable_const.min measurable_id).sub (measurable_const.mul measurable_id)
  have hI {a b : ℝ} (hab0 : 0 ≤ a) (hab1 : b ≤ 1) :
      IntegrableOn (fun v : ℝ ↦ min u v - u * v) (Set.Ico a b) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    have hbds := min_sub_mul_bounds hu ⟨hab0.trans hv.1, hv.2.trans_le hab1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hbds.1]; exact hbds.2
  have hdisj : Disjoint (Set.Ico (0 : ℝ) u) (Set.Ico u 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1
  rw [← Set.Ico_union_Ico_eq_Ico hu.1 hu.2.le,
    setIntegral_union hdisj measurableSet_Ico (hI le_rfl hu.2.le) (hI hu.1 le_rfl)]
  have hp1 : ∫ v in Set.Ico (0 : ℝ) u, (min u v - u * v) = ∫ v in (0 : ℝ)..u, (1 - u) * v := by
    rw [← setIntegral_Ico_eq_interval_local hu.1]
    exact setIntegral_congr_fun measurableSet_Ico fun v hv ↦ by rw [min_eq_right hv.2.le]; ring
  have hp2 : ∫ v in Set.Ico u 1, (min u v - u * v) = ∫ v in u..1, (u - u * v) := by
    rw [← setIntegral_Ico_eq_interval_local hu.2.le]
    exact setIntegral_congr_fun measurableSet_Ico fun v hv ↦ by rw [min_eq_left hv.1]
  rw [hp1, hp2, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) u 1)
      (Continuous.intervalIntegrable (by fun_prop) u 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

private def minSubMulProd (d : ℕ) (q : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∏ i : Fin d, (min (q.1 i) (q.2 i) - q.1 i * q.2 i)

private lemma measurable_minSubMulProd (d : ℕ) : Measurable (minSubMulProd d) :=
  Finset.measurable_prod _ fun i _ ↦
    (((measurable_pi_apply i).comp measurable_fst).min
      ((measurable_pi_apply i).comp measurable_snd)).sub
      (((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd))

private lemma abs_minSubMulProd_le_one {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) : |minSubMulProd d (x, y)| ≤ 1 := by
  rw [minSubMulProd, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have hb := min_sub_mul_bounds (mem_unitCube.mp hx i) (mem_unitCube.mp hy i)
  rw [abs_of_nonneg hb.1]; exact hb.2

private lemma integral_prod_minSubMulProd (d : ℕ) :
    let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
    ∫ q, minSubMulProd d q ∂(μ.prod μ) = (12 : ℝ)⁻¹ ^ d := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
  have hmem : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d :=
    (Measure.ae_prod_iff_ae_ae
      (p := fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d)
      (((measurableSet_unitCube d).preimage measurable_fst).inter
        ((measurableSet_unitCube d).preimage measurable_snd))).mpr
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hx ↦
        (ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hy ↦ ⟨hx, hy⟩)
  have hint : Integrable (minSubMulProd d) (μ.prod μ) :=
    Integrable.of_bound (measurable_minSubMulProd d).aestronglyMeasurable 1
      (hmem.mono fun _ ⟨hx, hy⟩ ↦ abs_minSubMulProd_le_one hx hy)
  rw [integral_prod _ hint]
  have hinner : Set.EqOn (fun x : Fin d → ℝ ↦ ∫ y, minSubMulProd d (x, y) ∂μ)
      (fun x ↦ ∏ i : Fin d, x i * (1 - x i) / 2) (unitCube d) := fun x hx ↦ by
    dsimp only [minSubMulProd, μ]
    rw [unitCube_def, setIntegral_pi_prod_local (fun _ ↦ Set.Ico (0 : ℝ) 1)
      (fun i v ↦ min (x i) v - x i * v)]
    exact Finset.prod_congr rfl fun i _ ↦ integral_Ico_min_sub_mul (mem_unitCube.mp hx i)
  change ∫ x in unitCube d, (∫ y, minSubMulProd d (x, y) ∂μ) = _
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hinner, unitCube_def,
    setIntegral_pi_prod_local (fun _ ↦ Set.Ico (0 : ℝ) 1) (fun _ u ↦ u * (1 - u) / 2)]
  have h1d : ∫ u in Set.Ico (0 : ℝ) 1, u * (1 - u) / 2 = (12 : ℝ)⁻¹ := by
    rw [show (fun u : ℝ ↦ u * (1 - u) / 2) = fun u ↦ (1 / 2 : ℝ) * (u * (1 - u)) by ext; ring,
      integral_const_mul, integral_Ico_mul_one_sub]; norm_num
  simp_rw [h1d]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Probabilistic Monte Carlo upper bound on squared extreme $L_2$-discrepancy ($N \ge 1$): there
exists an $N$-point configuration in $[0, 1)^d$ satisfying
$(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2 \le (6^{-d} - 12^{-d}) / N$. -/
theorem exists_normL2ExtremeDiscrepancySq_le_avg {d N : ℕ} (hN : 1 ≤ N) :
    ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧
      normL2ExtremeDiscrepancySq P ≤ ((6 : ℝ)⁻¹ ^ d - (12 : ℝ)⁻¹ ^ d) / (N : ℝ) := by
  rcases N with _ | n; · omega
  have hNr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hprob : IsProbabilityMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
  let ν : Measure (Fin (n + 1) → Fin d → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hprob_ν : IsProbabilityMeasure ν := inferInstance
  let Ω : Set (Fin (n + 1) → Fin d → ℝ) := Set.pi Set.univ fun _ : Fin (n + 1) ↦ unitCube d
  have hΩ_meas : MeasurableSet Ω := MeasurableSet.univ_pi fun _ ↦ measurableSet_unitCube d
  have hν_Ω : ν Ω = 1 := by
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun _ _ ↦ by rw [Measure.restrict_apply_self, volume_unitCube]
  have hΩ_ae : ∀ᵐ P ∂ν, P ∈ Ω := by
    rw [ae_iff]
    have hadd := measure_add_measure_compl (μ := ν) hΩ_meas
    rw [hν_Ω, measure_univ] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
  let g₁ (x : Fin d → ℝ) : ℝ := minSubMulProd d (x, x)
  have hg₁_eq (x : Fin d → ℝ) : g₁ x = ∏ i : Fin d, x i * (1 - x i) :=
    Finset.prod_congr rfl fun i _ ↦ by dsimp [minSubMulProd]; rw [min_self]; ring
  have hg₁_meas : Measurable g₁ :=
    (measurable_minSubMulProd d).comp (measurable_id.prodMk measurable_id)
  have hg₂_int (k l : Fin (n + 1)) :
      Integrable (fun P : Fin (n + 1) → Fin d → ℝ ↦ minSubMulProd d (P k, P l)) ν :=
    Integrable.of_bound ((measurable_minSubMulProd d).comp
      ((measurable_pi_apply k).prodMk (measurable_pi_apply l))).aestronglyMeasurable 1
      (hΩ_ae.mono fun P hP ↦ abs_minSubMulProd_le_one
        (hP k (Set.mem_univ k)) (hP l (Set.mem_univ l)))
  have hg₁_eval (k : Fin (n + 1)) : ∫ P, g₁ (P k) ∂ν = (6 : ℝ)⁻¹ ^ d := by
    have hcomp := integral_comp_mp (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) k)
      hg₁_meas.aestronglyMeasurable
    change ∫ P, g₁ (P k) ∂ν = _ at hcomp
    rw [hcomp, show ∫ x, g₁ x ∂μ = ∫ x in unitCube d, ∏ i : Fin d, x i * (1 - x i) by
      simp_rw [hg₁_eq]; rfl, unitCube_def,
      setIntegral_pi_prod_local (fun _ ↦ Set.Ico (0 : ℝ) 1) (fun _ u ↦ u * (1 - u))]
    simp_rw [integral_Ico_mul_one_sub]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hg₂_eval_ne {k l : Fin (n + 1)} (hlk : l ≠ k) :
      ∫ P, minSubMulProd d (P k, P l) ∂ν = (12 : ℝ)⁻¹ ^ d := by
    obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hlk
    let φ : (Fin (n + 1) → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
      (Prod.map id (Function.eval l')) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin d → ℝ) k)
    have hφ_mp : MeasurePreserving φ ν (μ.prod μ) :=
      ((MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin n ↦ μ) l')).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) k)
    have hφ_eq (P : Fin (n + 1) → Fin d → ℝ) : φ P = (P k, P l) := by
      simp [φ, Fin.removeNth_apply, hl']
    calc ∫ P, minSubMulProd d (P k, P l) ∂ν = ∫ P, minSubMulProd d (φ P) ∂ν := by simp_rw [hφ_eq]
      _ = ∫ q, minSubMulProd d q ∂(μ.prod μ) :=
          integral_comp_mp hφ_mp (measurable_minSubMulProd d).aestronglyMeasurable
      _ = (12 : ℝ)⁻¹ ^ d := integral_prod_minSubMulProd d
  let f₁ (_ : Fin (n + 1) → Fin d → ℝ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 / (12 : ℝ) ^ d
  let f₂ (P : Fin (n + 1) → Fin d → ℝ) : ℝ :=
    (2 * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) * ∑ k : Fin (n + 1), g₁ (P k)
  let f₃ (P : Fin (n + 1) → Fin d → ℝ) : ℝ :=
    ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), minSubMulProd d (P k, P l)
  let W (P : Fin (n + 1) → Fin d → ℝ) : ℝ := f₁ P - f₂ P + f₃ P
  let M : ℝ := ((n + 1 : ℕ) : ℝ) * ((6 : ℝ)⁻¹ ^ d - (12 : ℝ)⁻¹ ^ d)
  have hf₁_int : Integrable f₁ ν := integrable_const _
  have hg₁_int (k : Fin (n + 1)) : Integrable (fun P ↦ g₁ (P k)) ν := hg₂_int k k
  have hf₂_int : Integrable f₂ ν :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hg₁_int k).const_mul _
  have hf₃_int : Integrable f₃ ν := integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hg₂_int k l
  have hW_int : Integrable W ν := (hf₁_int.sub hf₂_int).add hf₃_int
  have hW_mean : ∫ P, W P ∂ν = M := by
    rw [show ∫ P, W P ∂ν = (∫ P, f₁ P ∂ν) - (∫ P, f₂ P ∂ν) + ∫ P, f₃ P ∂ν from
      (integral_add (hf₁_int.sub hf₂_int) hf₃_int).trans
        (congrArg (· + _) (integral_sub hf₁_int hf₂_int))]
    dsimp only [f₁, f₂, f₃]
    rw [integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun k _ ↦ hg₁_int k,
      integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hg₂_int k l]
    have hrow (k : Fin (n + 1)) : ∫ P, (∑ l : Fin (n + 1), minSubMulProd d (P k, P l)) ∂ν =
        (6 : ℝ)⁻¹ ^ d + (n : ℝ) * (12 : ℝ)⁻¹ ^ d := by
      rw [integral_finsetSum Finset.univ fun l _ ↦ hg₂_int k l,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hg₁_eval k,
        Finset.sum_congr rfl fun l hl ↦ hg₂_eval_ne (Finset.ne_of_mem_erase hl),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    simp_rw [hg₁_eval, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h12 : (12 : ℝ)⁻¹ ^ d = ((2 : ℝ) ^ d)⁻¹ * (6 : ℝ)⁻¹ ^ d := by
      rw [← inv_pow, ← mul_pow]; norm_num
    dsimp only [M]
    rw [show ((n + 1 : ℕ) : ℝ) ^ 2 / (12 : ℝ) ^ d = ((n + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ)⁻¹ ^ d by
      rw [inv_pow, div_eq_mul_inv], h12]
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    push_cast; field_simp [h2ne]; ring
  have hex_W : ∃ P : Fin (n + 1) → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧ W P ≤ M := by
    by_contra h; push Not at h
    let diff (P : Fin (n + 1) → Fin d → ℝ) : ℝ := W P - M
    have hdiff_pos : ∀ P ∈ Ω, 0 < diff P :=
      fun P hP ↦ sub_pos.mpr (h P fun k ↦ hP k (Set.mem_univ k))
    have hae_zero : diff =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae
      (hΩ_ae.mono fun P hP ↦ (hdiff_pos P hP).le) (hW_int.sub (integrable_const M))).mp <| by
        rw [integral_sub hW_int (integrable_const M), hW_mean, integral_const, probReal_univ,
          one_smul, sub_self]
    have hfalse : ∀ᵐ _ ∂ν, False := by
      filter_upwards [hΩ_ae, hae_zero] with P hP h0; exact (hdiff_pos P hP).ne' h0
    rw [ae_iff] at hfalse; simp at hfalse
  obtain ⟨P, hP, hWP⟩ := hex_W
  refine ⟨P, hP, ?_⟩
  have hW_eq : W P = ((n + 1 : ℕ) : ℝ) ^ 2 * normL2ExtremeDiscrepancySq P := by
    rw [normL2ExtremeDiscrepancySq_of_pos hN, mul_div_cancel₀ _ (pow_ne_zero 2 hNr.ne'),
      l2ExtremeDiscrepancySq_eq_warnock hP]
    dsimp only [W, f₁, f₂, f₃]; simp_rw [hg₁_eq]; rfl
  rw [hW_eq] at hWP; dsimp only [M] at hWP; rw [le_div_iff₀ hNr]; nlinarith

/-- Upper bound on the inverse extreme $L_2$-discrepancy from the Monte Carlo estimate: if
$N \ge 1$, $\varepsilon > 0$, and $2^d - 1 \le \varepsilon^2 N$, then
$N_{L_2^{\mathrm{extr}}}(\varepsilon, d) \le N$. -/
theorem inverseL2ExtremeDiscrepancy_le_of_two_pow_sub_one_le {d N : ℕ} {ε : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hbound : ((2 : ℝ) ^ d - 1) ≤ ε ^ 2 * (N : ℝ)) :
    inverseL2ExtremeDiscrepancy ε d ≤ N := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [inverseL2ExtremeDiscrepancy_def]
  refine inverseDiscrepancy_le_of_mem ⟨hN, ?_⟩
  obtain ⟨P, hP, hP_sq⟩ := exists_normL2ExtremeDiscrepancySq_le_avg (d := d) hN
  refine (nthMinimalDiscrepancy_le (fun Q _ ↦ normL2ExtremeDiscrepancy_nonneg Q) hP).trans ?_
  rw [initialDiscrepancy_normL2ExtremeDiscrepancy, normL2ExtremeDiscrepancy_def,
    ← Real.sqrt_sq (by positivity : 0 ≤ ε * (12 : ℝ) ^ (-(d : ℝ) / 2))]
  refine Real.sqrt_le_sqrt (hP_sq.trans ?_)
  have h6 : (6 : ℝ)⁻¹ ^ d - (12 : ℝ)⁻¹ ^ d = ((2 : ℝ) ^ d - 1) * (12 : ℝ)⁻¹ ^ d := by
    rw [show (6 : ℝ)⁻¹ ^ d = (2 : ℝ) ^ d * (12 : ℝ)⁻¹ ^ d by rw [← mul_pow]; norm_num]; ring
  have h12_sq : ((12 : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = (12 : ℝ)⁻¹ ^ d := by
    rw [← sqrt_zpow_neg_eq_rpow (by norm_num : (0 : ℝ) ≤ 12) d,
      Real.sq_sqrt (by positivity), zpow_neg, zpow_natCast, inv_pow]
  rw [h6, mul_pow, h12_sq, div_le_iff₀ hNr]
  exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq (by ring)

/-- Concrete counterexample at $d = 12$ and $\varepsilon = 3 / 4$:
$N_{L_2^{\mathrm{extr}}}(3 / 4, 12) \le 7282 < (9 / 4)^{12} (1 - (3 / 4)^2)$. -/
theorem inverseL2ExtremeDiscrepancy_three_fourths_twelve_lt :
    (inverseL2ExtremeDiscrepancy (3 / 4) 12 : ℝ) <
      (9 / 4 : ℝ) ^ 12 * (1 - (3 / 4 : ℝ) ^ 2) := by
  have hle : inverseL2ExtremeDiscrepancy (3 / 4) 12 ≤ 7282 :=
    inverseL2ExtremeDiscrepancy_le_of_two_pow_sub_one_le (by omega) (by norm_num) (by norm_num)
  exact (show (inverseL2ExtremeDiscrepancy (3 / 4) 12 : ℝ) ≤ 7282 by exact_mod_cast hle).trans_lt
    (by norm_num)

/-- The lower bound $(9 / 4)^d (1 - \varepsilon^2) \le N_{L_2^{\mathrm{extr}}}(\varepsilon, d)$
does not hold for all $d \ge 1$ and $\varepsilon \in (0, 1)$. -/
theorem not_forall_nine_fourths_pow_mul_le_inverseL2ExtremeDiscrepancy :
    ¬ ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (9 / 4 : ℝ) ^ d * (1 - ε ^ 2) ≤ (inverseL2ExtremeDiscrepancy ε d : ℝ) := by
  intro h
  exact not_lt_of_ge (h 12 (by omega) (3 / 4) ⟨by norm_num, by norm_num⟩)
    inverseL2ExtremeDiscrepancy_three_fourths_twelve_lt

end Papers.arxiv_2301_06853
