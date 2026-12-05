module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, "Boundedness of $p$-adic
   Hardy-Hilbert type integral operator on Block spaces", arXiv:2303.11652,
   https://arxiv.org/abs/2303.11652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11652.CosetApproximation

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Minkowski's Integral Inequality on $p$-Adic Central Block Spaces

This module formalizes Theorem 2.5 of `arXiv:2303.11652` under
standard Lean axioms, establishing Minkowski's integral inequality on both
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ and $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$:

* bounded linear local-$L^1$ set-integral functionals
  `centralBlockSetIntegralCLM` and `puncturedCentralBlockSetIntegralCLM` on compact subsets
  $K \subseteq \mathbb{Q}_p^*$;
* Banach-space Bochner integral norm bounds `norm_integral_centralBlockSpace_le` and
  `norm_integral_puncturedCentralBlockSpace_le`, together with a.e. pointwise identification
  `integral_centralBlockSpace_coeFn_ae` and `integral_puncturedCentralBlockSpace_coeFn_ae`;
* scalar Theorem 2.5 (`minkowski_integral_centralBlock`, `\label{Min}` / `\label{kow}`) for
  jointly measurable functions $F : \mathbb{Q}_p \times \mathbb{Q}_p \to \mathbb{C}$, together
  with the origin pointwise non-integrability witness `not_integrable_originSingular_product` when
  $\alpha > 1 - 1/r$.

## Main declarations

* `Papers.arxiv_2303_11652.centralBlockSetIntegralCLM`,
  `Papers.arxiv_2303_11652.puncturedCentralBlockSetIntegralCLM`:
  continuous linear set-integral functionals $u \mapsto \int_K u\, d\mu$ on compact
  $K \subseteq \mathbb{Q}_p^*$.
* `Papers.arxiv_2303_11652.norm_integral_centralBlockSpace_le`,
  `Papers.arxiv_2303_11652.norm_integral_puncturedCentralBlockSpace_le`,
  `Papers.arxiv_2303_11652.integral_centralBlockSpace_coeFn_ae`,
  `Papers.arxiv_2303_11652.integral_puncturedCentralBlockSpace_coeFn_ae`:
  Banach-space Minkowski integral inequality and a.e. pointwise evaluation on
  $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ and $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$.
* `Papers.arxiv_2303_11652.minkowski_integral_centralBlock`,
  `Papers.arxiv_2303_11652.not_integrable_originSingular_product`:
  Theorem 2.5 and its origin pointwise caveat.

## Source correspondence

* `main.tex` (Section 2.3, Theorem 2.5,
  lines 307--326): `minkowski_integral_centralBlock`, `norm_integral_centralBlockSpace_le`,
  `norm_integral_puncturedCentralBlockSpace_le`.

## Formalization Notes

* Section 2.3, Theorem 2.5 (lines 307--316): when $\alpha > 1 - 1/r$, an element
  $f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ can fail $L^1_{\mathrm{loc}}(\mathbb{Q}_p)$ near
  $0 \in \mathbb{Q}_p$ (`not_memLp_originSingularBlockSeries_centralBall_zero`), so for a product
  function $F(x, y)$ with $\|F(\cdot, y)\|_{\mathfrak{B}_{r,\alpha}} \in L^1(\mathbb{Q}_p)$, the
  fiber integral $\int_{\mathbb{Q}_p} F(x, y)\, dy$ exists and matches the Banach Bochner
  integral for a.e. $x \in \mathbb{Q}_p^*$ (hence a.e. $x \in \mathbb{Q}_p$), whereas
  $x \mapsto \int_{\mathbb{Q}_p} F(x, y)\, dy$ need not belong to $L^r(B^0)$
  (`not_integrable_originSingular_product`).
-/

public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_11652

open scoped Papers.arxiv_2303_11652

private lemma padicHaar_centralBall_ne_zero' (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ 0 := by
  rw [padicHaar_centralBall]
  exact (ENNReal.zpow_pos (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k).ne'

private lemma padicHaar_centralBall_ne_top' (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ ⊤ := by
  rw [padicHaar_centralBall]
  exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k

private lemma padicHaar_centralBall_rpow_ne_top' (p : ℕ) [Fact p.Prime] (α : ℝ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ α ≠ ⊤ := by
  intro htop
  rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact padicHaar_centralBall_ne_zero' p k h1
  · exact padicHaar_centralBall_ne_top' p k h1

private lemma integral_norm_eq_toReal_lintegral_enorm' {p : ℕ} [Fact p.Prime]
    {μ : Measure ℚ_[p]} {f : ℚ_[p] → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫ x, ‖f x‖ ∂μ = (∫⁻ x, ‖f x‖ₑ ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hf.norm]
  congr 1
  exact lintegral_congr fun x ↦ ofReal_norm (f x)

private lemma memCentralBlock_toAEEqFun' {p : ℕ} [Fact p.Prime] {r α : ℝ}
    (u : CentralBlockSpace p r α) :
    MemCentralBlock p r α u.toAEEqFun :=
  ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩

/-! ### Bounded Linear Local-$L^1$ Functionals on $\mathfrak{B}_{r,\alpha}$ -/

section SetIntegralCLM

variable (p : ℕ) [Fact p.Prime] (r α : ℝ) [Fact (1 ≤ r)] [Fact (0 ≤ α)]

private lemma integrableOn_compact_of_memCentralBlock {f : ℚ_[p] → ℂ}
    (hf : MemCentralBlock p r α f) {K : Set ℚ_[p]} (hK : IsCompact K)
    (hK0 : K ⊆ puncturedPadic p) :
    IntegrableOn f K (padicHaar p) := by
  obtain ⟨_, M, _, hmM⟩ :=
    exists_centralBall_annulus_of_isCompact_subset_puncturedPadic p hK hK0
  have hfin : (padicHaar p).restrict K Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (hmM.trans Set.sdiff_subset)).trans_lt
      (padicHaar_centralBall_ne_top' p M).lt_top
  have : IsFiniteMeasure ((padicHaar p).restrict K) := ⟨hfin⟩
  exact (hf.memLp_compact_punctured p (Fact.out : 1 ≤ r) (Fact.out : 0 ≤ α) hK hK0).integrable
    (ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ r))

private lemma eLpNorm_one_restrict_compact_le {K : Set ℚ_[p]} {m : ℤ}
    (hKm : K ⊆ (centralBall p m)ᶜ) {f : ℚ_[p] → ℂ}
    (hf : AEStronglyMeasurable f (padicHaar p)) :
    eLpNorm f 1 ((padicHaar p).restrict K) ≤
      (padicHaar p (centralBall p m)) ^ (-α) * (padicHaar p K) ^ (1 - 1 / r) *
        eCentralBlockNorm p r α f := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ r)
  have h1 : eLpNorm f 1 ((padicHaar p).restrict K) ≤
      eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict K) *
        ((padicHaar p).restrict K Set.univ) ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr1 hf.restrict
  have hr_nonneg : 0 ≤ r := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).le
  rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hr_nonneg,
    Measure.restrict_apply_univ] at h1
  refine h1.trans ?_
  have h2 := eLpNorm_restrict_compl_centralBall_le_mul_eCentralBlockNorm p
    (Fact.out : 1 ≤ r) (Fact.out : 0 ≤ α) hKm f
  calc eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict K) * (padicHaar p K) ^ (1 - 1 / r)
    _ ≤ ((padicHaar p (centralBall p m)) ^ (-α) * eCentralBlockNorm p r α f) *
          (padicHaar p K) ^ (1 - 1 / r) :=
        mul_le_mul_of_nonneg_right h2 zero_le
    _ = (padicHaar p (centralBall p m)) ^ (-α) * (padicHaar p K) ^ (1 - 1 / r) *
          eCentralBlockNorm p r α f := by ring

private lemma exists_setIntegral_bound {K : Set ℚ_[p]} (hK : IsCompact K)
    (hK0 : K ⊆ puncturedPadic p) :
    ∃ C : ℝ, ∀ u : CentralBlockSpace p r α,
      ‖∫ x in K, u.toAEEqFun x ∂(padicHaar p)‖ ≤ C * ‖u‖ := by
  obtain ⟨m, M, _, hmM⟩ :=
    exists_centralBall_annulus_of_isCompact_subset_puncturedPadic p hK hK0
  have hKm : K ⊆ (centralBall p m)ᶜ := hmM.trans (Set.sdiff_subset_compl _ _)
  have hKfin : padicHaar p K ≠ ⊤ :=
    ((measure_mono (hmM.trans Set.sdiff_subset)).trans_lt
      (padicHaar_centralBall_ne_top' p M).lt_top).ne
  let C : ℝ := ((padicHaar p (centralBall p m)) ^ (-α) * (padicHaar p K) ^ (1 - 1 / r)).toReal
  refine ⟨C, fun u ↦ ?_⟩
  have h1 : ‖∫ x in K, u.toAEEqFun x ∂(padicHaar p)‖ ≤
      (eLpNorm u.toAEEqFun 1 ((padicHaar p).restrict K)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm u.toAEEqFun.aestronglyMeasurable.restrict]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_norm_eq_toReal_lintegral_enorm' u.toAEEqFun.aestronglyMeasurable.restrict)
  have h2 := eLpNorm_one_restrict_compact_le p r α hKm
    u.toAEEqFun.aestronglyMeasurable
  have hC_top : (padicHaar p (centralBall p m)) ^ (-α) * (padicHaar p K) ^ (1 - 1 / r) ≠ ⊤ :=
    ENNReal.mul_ne_top (padicHaar_centralBall_rpow_ne_top' p (-α) m)
      (ENNReal.rpow_ne_top_of_nonneg (by
        have hr1 : 1 ≤ r := Fact.out
        have : 1 / r ≤ 1 := div_le_one_of_le₀ hr1 (zero_le_one.trans hr1)
        linarith) hKfin)
  refine h1.trans ?_
  calc (eLpNorm u.toAEEqFun 1 ((padicHaar p).restrict K)).toReal
    _ ≤ ((padicHaar p (centralBall p m)) ^ (-α) * (padicHaar p K) ^ (1 - 1 / r) *
          eCentralBlockNorm p r α u.toAEEqFun).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC_top u.mem.ne) h2
    _ = C * ‖u‖ := by
        rw [ENNReal.toReal_mul, CentralBlockSpace.norm_def]

/-- Continuous linear set-integral functional $u \mapsto \int_K u(x)\, dx$ on
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ for any compact $K \subseteq \mathbb{Q}_p^*$. -/
noncomputable def centralBlockSetIntegralCLM {K : Set ℚ_[p]} (hK : IsCompact K)
    (hK0 : K ⊆ puncturedPadic p) :
    CentralBlockSpace p r α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x in K, u.toAEEqFun x ∂(padicHaar p)
      map_add' := fun u v ↦ by
        have hu := integrableOn_compact_of_memCentralBlock p r α
          (memCentralBlock_toAEEqFun' u) hK hK0
        have hv := integrableOn_compact_of_memCentralBlock p r α
          (memCentralBlock_toAEEqFun' v) hK hK0
        rw [← integral_add hu hv]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)] with x hx
        exact hx
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        rw [← integral_smul c (fun x ↦ u.toAEEqFun x)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_smul c u.toAEEqFun)] with x hx
        exact hx }
    (exists_setIntegral_bound p r α hK hK0).choose
    (exists_setIntegral_bound p r α hK hK0).choose_spec

@[simp, grind =]
theorem centralBlockSetIntegralCLM_apply {K : Set ℚ_[p]} (hK : IsCompact K)
    (hK0 : K ⊆ puncturedPadic p) (u : CentralBlockSpace p r α) :
    centralBlockSetIntegralCLM p r α hK hK0 u = ∫ x in K, u.toAEEqFun x ∂(padicHaar p) :=
  LinearMap.mkContinuous_apply _ _ _ u

/-- Continuous linear set-integral functional $v \mapsto \int_K v(x)\, d\mu^*(x)$ on
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ for any compact $K \subseteq \mathbb{Q}_p^*$. -/
noncomputable def puncturedCentralBlockSetIntegralCLM {K : Set ℚ_[p]} (hK : IsCompact K)
    (hK0 : K ⊆ puncturedPadic p) :
    PuncturedCentralBlockSpace p r α →L[ℂ] ℂ :=
  (centralBlockSetIntegralCLM p r α hK hK0).comp
    ((centralBlockLinearIsometryEquivPunctured p r α).symm.toContinuousLinearEquiv :
      PuncturedCentralBlockSpace p r α →L[ℂ] CentralBlockSpace p r α)

theorem puncturedCentralBlockSetIntegralCLM_apply {K : Set ℚ_[p]} (hK : IsCompact K)
    (hK0 : K ⊆ puncturedPadic p) (v : PuncturedCentralBlockSpace p r α) :
    puncturedCentralBlockSetIntegralCLM p r α hK hK0 v =
      ∫ x in K, extendPuncturedZero p v.toAEEqFun x ∂(padicHaar p) := by
  dsimp only [puncturedCentralBlockSetIntegralCLM, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [centralBlockSetIntegralCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (CentralBlockSpace.coeFn_ofFn
    (extendPuncturedZero p v.toAEEqFun) (memCentralBlock_extend_toAEEqFun p v))] with x hx
  exact hx

end SetIntegralCLM

/-! ### Almost-Everywhere Uniqueness from Compact Set Integrals on $\mathbb{Q}_p^*$ -/

section CompactSetIntegralUnique

variable (p : ℕ) [Fact p.Prime]

/-- If two functions on $\mathbb{Q}_p$ are integrable on every compact subset of $\mathbb{Q}_p^*$
and have equal set integrals on every compact $K \subseteq \mathbb{Q}_p^*$, then they agree
almost everywhere with respect to `padicHaar p`. -/
theorem ae_eq_of_forall_compact_punctured_setIntegral_eq {f g : ℚ_[p] → ℂ}
    (hf_int : ∀ {K : Set ℚ_[p]}, IsCompact K → K ⊆ puncturedPadic p →
      IntegrableOn f K (padicHaar p))
    (hg_int : ∀ {K : Set ℚ_[p]}, IsCompact K → K ⊆ puncturedPadic p →
      IntegrableOn g K (padicHaar p))
    (heq : ∀ {K : Set ℚ_[p]}, IsCompact K → K ⊆ puncturedPadic p →
      ∫ x in K, f x ∂(padicHaar p) = ∫ x in K, g x ∂(padicHaar p)) :
    f =ᵐ[padicHaar p] g := by
  have hann (N : ℕ) : f =ᵐ[(padicHaar p).restrict (centralAnnulus p N)] g := by
    let AN := centralAnnulus p N
    let μN := (padicHaar p).restrict AN
    have hAN_fin : μN Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_centralAnnulus p N).measure_lt_top
    have : IsFiniteMeasure μN := ⟨hAN_fin⟩
    have hfN : Integrable f μN := hf_int (isCompact_centralAnnulus p N)
      (centralAnnulus_subset_puncturedPadic p N)
    have hgN : Integrable g μN := hg_int (isCompact_centralAnnulus p N)
      (centralAnnulus_subset_puncturedPadic p N)
    refine hfN.ae_eq_of_forall_setIntegral_eq f g hgN fun S hS _ ↦ ?_
    have hSA_meas : MeasurableSet (S ∩ AN) := hS.inter (measurableSet_centralAnnulus p N)
    have hSA_fin : padicHaar p (S ∩ AN) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt (isCompact_centralAnnulus p N).measure_lt_top
    have hK_exists (n : ℕ) : ∃ K : Set ℚ_[p], K ⊆ S ∩ AN ∧ IsCompact K ∧
        padicHaar p (S ∩ AN) ≤ padicHaar p K + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      have hpos : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      obtain ⟨K, hKsub, hKc, hKlt⟩ := hSA_meas.exists_isCompact_lt_add hSA_fin.ne hpos
      exact ⟨K, hKsub, hKc, hKlt.le⟩
    choose K hK_sub hK_comp hK_meas using hK_exists
    have hK_diff_tendsto : Tendsto (fun n : ℕ ↦ padicHaar p ((S ∩ AN) \ K n)) atTop (𝓝 0) := by
      have hle (n : ℕ) : padicHaar p ((S ∩ AN) \ K n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        have hfinK : padicHaar p (K n) ≠ ⊤ :=
          ((measure_mono (hK_sub n)).trans_lt hSA_fin).ne
        rw [measure_sdiff (hK_sub n) (hK_comp n).nullMeasurableSet hfinK]
        exact tsub_le_iff_left.mpr (hK_meas n)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim_fn (h : ℚ_[p] → ℂ) (hh_int : IntegrableOn h AN (padicHaar p)) :
        Tendsto (fun n : ℕ ↦ ∫ x in K n, h x ∂(padicHaar p)) atTop
          (𝓝 (∫ x in S ∩ AN, h x ∂(padicHaar p))) := by
      have hh_SA : IntegrableOn h (S ∩ AN) (padicHaar p) := hh_int.mono_set Set.inter_subset_right
      have hdiff_eq (n : ℕ) :
          (∫ x in S ∩ AN, h x ∂(padicHaar p)) - (∫ x in K n, h x ∂(padicHaar p)) =
            ∫ x in (S ∩ AN) \ K n, h x ∂(padicHaar p) := by
        rw [← integral_indicator hSA_meas, ← integral_indicator (hK_comp n).measurableSet,
          ← integral_indicator (hSA_meas.diff (hK_comp n).measurableSet),
          ← integral_sub (hh_SA.integrable_indicator hSA_meas)
            ((hh_SA.mono_set (hK_sub n)).integrable_indicator (hK_comp n).measurableSet)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxK : x ∈ K n
        · have hxS : x ∈ S ∩ AN := hK_sub n hxK
          simp [hxS, hxK]
        · by_cases hxS : x ∈ S ∩ AN <;> simp [hxS, hxK]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound (n : ℕ) :
          ‖(∫ x in K n, h x ∂(padicHaar p)) - (∫ x in S ∩ AN, h x ∂(padicHaar p))‖ ≤
            ∫ x in (S ∩ AN) \ K n, ‖h x‖ ∂(padicHaar p) := by
        rw [norm_sub_rev, hdiff_eq n]
        exact norm_integral_le_integral_norm _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ norm_nonneg _) hbound
      simpa only [Measure.restrict_restrict_of_subset Set.sdiff_subset] using
        Integrable.tendsto_setIntegral_nhds_zero hh_SA.norm
          (s := fun n ↦ (S ∩ AN) \ K n) (by
            simpa only [Function.comp_def, Measure.restrict_apply' hSA_meas,
              Set.inter_eq_left.mpr Set.sdiff_subset] using hK_diff_tendsto)
    have heq_n (n : ℕ) : ∫ x in K n, f x ∂(padicHaar p) = ∫ x in K n, g x ∂(padicHaar p) :=
      heq (hK_comp n) ((hK_sub n).trans (Set.inter_subset_right.trans
        (centralAnnulus_subset_puncturedPadic p N)))
    have h_eq_SA : ∫ x in S ∩ AN, f x ∂(padicHaar p) = ∫ x in S ∩ AN, g x ∂(padicHaar p) :=
      tendsto_nhds_unique (hlim_fn f (hf_int (isCompact_centralAnnulus p N)
        (centralAnnulus_subset_puncturedPadic p N)))
        (by simpa only [heq_n] using hlim_fn g (hg_int (isCompact_centralAnnulus p N)
          (centralAnnulus_subset_puncturedPadic p N)))
    simp only [μN, Measure.restrict_restrict hS, h_eq_SA]
  have hall : ∀ᵐ x ∂(padicHaar p), ∀ N : ℕ, x ∈ centralAnnulus p N → f x = g x :=
    ae_all_iff.mpr fun N ↦ (ae_restrict_iff' (measurableSet_centralAnnulus p N)).mp (hann N)
  filter_upwards [hall, padicHaar_compl_zero_ae p] with x hx hx0
  have hxp : x ∈ puncturedPadic p := by simpa using hx0
  rw [← iUnion_centralAnnulus p, mem_iUnion] at hxp
  rcases hxp with ⟨N, hN⟩
  exact hx N hN

end CompactSetIntegralUnique

/-! ### Banach-Space and Scalar Minkowski Integral Inequalities -/

section MinkowskiInequalities

variable (p : ℕ) [Fact p.Prime] {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]

/-- Banach-space Minkowski integral inequality on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$:
$\left\|\int_\Omega \Phi(\omega)\, d\mu(\omega)\right\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}
\le \int_\Omega \|\Phi(\omega)\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}\, d\mu(\omega)$. -/
theorem norm_integral_centralBlockSpace_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Φ : Ω → CentralBlockSpace p r α) :
    ‖∫ ω, Φ ω ∂μ‖ ≤ ∫ ω, ‖Φ ω‖ ∂μ :=
  norm_integral_le_integral_norm Φ

/-- Set-integral Banach-space Minkowski inequality on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$. -/
theorem norm_setIntegral_centralBlockSpace_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) (Φ : Ω → CentralBlockSpace p r α) :
    ‖∫ ω in S, Φ ω ∂μ‖ ≤ ∫ ω in S, ‖Φ ω‖ ∂μ :=
  norm_integral_le_integral_norm Φ

/-- Banach-space Minkowski integral inequality on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$:
$\left\|\int_\Omega \Psi(\omega)\, d\mu(\omega)\right\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)}
\le \int_\Omega \|\Psi(\omega)\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)}\, d\mu(\omega)$. -/
theorem norm_integral_puncturedCentralBlockSpace_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ψ : Ω → PuncturedCentralBlockSpace p r α) :
    ‖∫ ω, Ψ ω ∂μ‖ ≤ ∫ ω, ‖Ψ ω‖ ∂μ :=
  norm_integral_le_integral_norm Ψ

/-- Set-integral Banach-space Minkowski inequality on
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem norm_setIntegral_puncturedCentralBlockSpace_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set Ω) (Ψ : Ω → PuncturedCentralBlockSpace p r α) :
    ‖∫ ω in S, Ψ ω ∂μ‖ ≤ ∫ ω in S, ‖Ψ ω‖ ∂μ :=
  norm_integral_le_integral_norm Ψ

/-- Pointwise a.e. identification and block-norm bound for a Bochner-integrable family
$\Phi : \Omega \to \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ represented by a jointly measurable
kernel $F : \mathbb{Q}_p \times \Omega \to \mathbb{C}$. -/
theorem integral_centralBlockSpace_coeFn_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {Φ : Ω → CentralBlockSpace p r α} (hΦ : Integrable Φ μ)
    {F : ℚ_[p] → Ω → ℂ} (hF_meas : AEStronglyMeasurable (Function.uncurry F) ((padicHaar p).prod μ))
    (hF_ae : ∀ᵐ ω ∂μ, ((Φ ω).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] fun x ↦ F x ω) :
    (∀ᵐ x ∂(padicHaar p), Integrable (fun ω ↦ F x ω) μ) ∧
      (((∫ ω, Φ ω ∂μ).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] fun x ↦ ∫ ω, F x ω ∂μ) ∧
      MemCentralBlock p r α (fun x ↦ ∫ ω, F x ω ∂μ) ∧
      centralBlockNorm p r α (fun x ↦ ∫ ω, F x ω ∂μ) ≤ ∫ ω, ‖Φ ω‖ ∂μ := by
  have hprod_compact {K : Set ℚ_[p]} (hK : IsCompact K) (hK0 : K ⊆ puncturedPadic p) :
      Integrable (Function.uncurry F) (((padicHaar p).restrict K).prod μ) := by
    obtain ⟨m, M, _, hmM⟩ :=
      exists_centralBall_annulus_of_isCompact_subset_puncturedPadic p hK hK0
    have hKm : K ⊆ (centralBall p m)ᶜ := hmM.trans (Set.sdiff_subset_compl _ _)
    have hKfin : padicHaar p K ≠ ⊤ :=
      ((measure_mono (hmM.trans Set.sdiff_subset)).trans_lt
        (padicHaar_centralBall_ne_top' p M).lt_top).ne
    let C : ℝ := ((padicHaar p (centralBall p m)) ^ (-α) * (padicHaar p K) ^ (1 - 1 / r)).toReal
    have hC_top : (padicHaar p (centralBall p m)) ^ (-α) * (padicHaar p K) ^ (1 - 1 / r) ≠ ⊤ :=
      ENNReal.mul_ne_top (padicHaar_centralBall_rpow_ne_top' p (-α) m)
        (ENNReal.rpow_ne_top_of_nonneg (by
          have hr1 : 1 ≤ r := Fact.out
          have : 1 / r ≤ 1 := div_le_one_of_le₀ hr1 (zero_le_one.trans hr1)
          linarith) hKfin)
    have hmeasK : AEStronglyMeasurable (fun z : ℚ_[p] × Ω ↦ F z.1 z.2)
        (((padicHaar p).restrict K).prod μ) :=
      hF_meas.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    change Integrable (fun z : ℚ_[p] × Ω ↦ F z.1 z.2) (((padicHaar p).restrict K).prod μ)
    rw [integrable_prod_iff' hmeasK]
    refine ⟨?_, ?_⟩
    · filter_upwards [hF_ae] with ω hω
      exact (integrableOn_compact_of_memCentralBlock p r α (memCentralBlock_toAEEqFun' (Φ ω))
        hK hK0).congr_fun_ae (ae_restrict_of_ae hω)
    · have hae_bound : ∀ᵐ ω ∂μ, ∫ x in K, ‖F x ω‖ ∂(padicHaar p) ≤ C * ‖Φ ω‖ := by
        filter_upwards [hF_ae] with ω hω
        have h1 : ∫ x in K, ‖F x ω‖ ∂(padicHaar p) =
            ∫ x in K, ‖(Φ ω).toAEEqFun x‖ ∂(padicHaar p) :=
          integral_congr_ae ((ae_restrict_of_ae hω).mono fun _ hx ↦ by
            dsimp only at hx ⊢; rw [hx.symm])
        rw [h1, integral_norm_eq_toReal_lintegral_enorm'
          (Φ ω).toAEEqFun.aestronglyMeasurable.restrict,
          ← eLpNorm_one_eq_lintegral_eNorm (Φ ω).toAEEqFun.aestronglyMeasurable.restrict]
        have h2 := eLpNorm_one_restrict_compact_le p r α hKm
          (Φ ω).toAEEqFun.aestronglyMeasurable
        calc (eLpNorm (Φ ω).toAEEqFun 1 ((padicHaar p).restrict K)).toReal
          _ ≤ ((padicHaar p (centralBall p m)) ^ (-α) * (padicHaar p K) ^ (1 - 1 / r) *
                eCentralBlockNorm p r α (Φ ω).toAEEqFun).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top hC_top (Φ ω).mem.ne) h2
          _ = C * ‖Φ ω‖ := by
              rw [ENNReal.toReal_mul, CentralBlockSpace.norm_def]
      have hswap_meas :
          AEStronglyMeasurable (fun z : Ω × ℚ_[p] ↦ ‖F z.2 z.1‖)
            (μ.prod ((padicHaar p).restrict K)) :=
        AEStronglyMeasurable.comp_measurable
          (g := fun z : ℚ_[p] × Ω ↦ ‖F z.1 z.2‖) (f := Prod.swap)
          (by rw [Measure.prod_swap]; exact hmeasK.norm) measurable_swap
      exact (hΦ.norm.const_mul C).mono'
        (AEStronglyMeasurable.integral_prod_right' hswap_meas)
        (hae_bound.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (setIntegral_nonneg hK.measurableSet fun _ _ ↦ norm_nonneg _)]
          exact hω)
  have hint_ae : ∀ᵐ x ∂(padicHaar p), Integrable (fun ω ↦ F x ω) μ := by
    have hann (N : ℕ) :
        ∀ᵐ x ∂((padicHaar p).restrict (centralAnnulus p N)), Integrable (fun ω ↦ F x ω) μ :=
      (hprod_compact (isCompact_centralAnnulus p N)
        (centralAnnulus_subset_puncturedPadic p N)).prod_right_ae
    have hall : ∀ᵐ x ∂(padicHaar p), ∀ N : ℕ,
        x ∈ centralAnnulus p N → Integrable (fun ω ↦ F x ω) μ :=
      ae_all_iff.mpr fun N ↦ (ae_restrict_iff' (measurableSet_centralAnnulus p N)).mp (hann N)
    filter_upwards [hall, padicHaar_compl_zero_ae p] with x hx hx0
    have hxp : x ∈ puncturedPadic p := by simpa using hx0
    rw [← iUnion_centralAnnulus p, mem_iUnion] at hxp
    rcases hxp with ⟨N, hN⟩
    exact hx N hN
  let G : ℚ_[p] → ℂ := fun x ↦ ∫ ω, F x ω ∂μ
  have hG_meas : AEStronglyMeasurable G (padicHaar p) := hF_meas.integral_prod_right'
  have hG_int_compact {K : Set ℚ_[p]} (hK : IsCompact K) (hK0 : K ⊆ puncturedPadic p) :
      IntegrableOn G K (padicHaar p) :=
    (hprod_compact hK hK0).integral_prod_left
  have hU_int_compact {K : Set ℚ_[p]} (hK : IsCompact K) (hK0 : K ⊆ puncturedPadic p) :
      IntegrableOn (fun x ↦ (∫ ω, Φ ω ∂μ).toAEEqFun x) K (padicHaar p) :=
    integrableOn_compact_of_memCentralBlock p r α (memCentralBlock_toAEEqFun' (∫ ω, Φ ω ∂μ)) hK hK0
  have hG_eq_U : ((∫ ω, Φ ω ∂μ).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] G := by
    refine ae_eq_of_forall_compact_punctured_setIntegral_eq p
      (fun hK hK0 ↦ hU_int_compact hK hK0) (fun hK hK0 ↦ hG_int_compact hK hK0)
      fun {K} hK hK0 ↦ ?_
    let Λ := centralBlockSetIntegralCLM p r α hK hK0
    have hcomm : Λ (∫ ω, Φ ω ∂μ) = ∫ ω, Λ (Φ ω) ∂μ := (Λ.integral_comp_comm hΦ).symm
    have hrhs : ∫ ω, Λ (Φ ω) ∂μ = ∫ ω, ∫ x in K, F x ω ∂(padicHaar p) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hF_ae] with ω hω
      rw [centralBlockSetIntegralCLM_apply]
      exact integral_congr_ae (ae_restrict_of_ae hω)
    rw [← centralBlockSetIntegralCLM_apply p r α hK hK0, hcomm, hrhs,
      ← integral_integral_swap (hprod_compact hK hK0)]
  have hG_mem : MemCentralBlock p r α G :=
    ⟨hG_meas, by
      rw [← eCentralBlockNorm_congr_ae p hG_eq_U]
      exact (∫ ω, Φ ω ∂μ).mem⟩
  have hG_norm : centralBlockNorm p r α G ≤ ∫ ω, ‖Φ ω‖ ∂μ := by
    rw [centralBlockNorm_def, ← eCentralBlockNorm_congr_ae p hG_eq_U,
      ← CentralBlockSpace.norm_def]
    exact norm_integral_centralBlockSpace_le p μ Φ
  exact ⟨hint_ae, hG_eq_U, hG_mem, hG_norm⟩

/-- Punctured counterpart of `integral_centralBlockSpace_coeFn_ae` on
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem integral_puncturedCentralBlockSpace_coeFn_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {Ψ : Ω → PuncturedCentralBlockSpace p r α}
    (hΨ : Integrable Ψ μ)
    {F : PuncturedPadic p → Ω → ℂ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) ((puncturedHaar p).prod μ))
    (hF_ae : ∀ᵐ ω ∂μ, ((Ψ ω).toAEEqFun : PuncturedPadic p → ℂ) =ᵐ[puncturedHaar p] fun x ↦ F x ω) :
    (∀ᵐ x ∂(puncturedHaar p), Integrable (fun ω ↦ F x ω) μ) ∧
      (((∫ ω, Ψ ω ∂μ).toAEEqFun : PuncturedPadic p → ℂ) =ᵐ[puncturedHaar p] fun x ↦ ∫ ω, F x ω ∂μ) ∧
      MemPuncturedCentralBlock p r α (fun x ↦ ∫ ω, F x ω ∂μ) ∧
      puncturedCentralBlockNorm p r α (fun x ↦ ∫ ω, F x ω ∂μ) ≤ ∫ ω, ‖Ψ ω‖ ∂μ := by
  classical
  let e := centralBlockLinearIsometryEquivPunctured p r α
  let Φ : Ω → CentralBlockSpace p r α := fun ω ↦ e.symm (Ψ ω)
  have hΦ : Integrable Φ μ :=
    (e.symm.toContinuousLinearEquiv :
      PuncturedCentralBlockSpace p r α →L[ℂ] CentralBlockSpace p r α).integrable_comp hΨ
  let F₀ : ℚ_[p] → Ω → ℂ := fun x ω ↦
    if hx : x = 0 then 0 else F ⟨x, hx⟩ ω
  have hF₀_meas : AEStronglyMeasurable (Function.uncurry F₀) ((padicHaar p).prod μ) := by
    let emb : PuncturedPadic p × Ω → ℚ_[p] × Ω := fun z ↦ (z.1.1, z.2)
    have hemb : MeasurableEmbedding emb :=
      (measurableEmbedding_puncturedPadicVal p).prodMap MeasurableEmbedding.id
    have hmap : ((puncturedHaar p).prod μ).map emb = (padicHaar p).prod μ := by
      have hpm : ((puncturedHaar p).map (Subtype.val : PuncturedPadic p → ℚ_[p])).prod (μ.map id) =
          Measure.map (Prod.map (Subtype.val : PuncturedPadic p → ℚ_[p]) id)
            ((puncturedHaar p).prod μ) :=
        Measure.map_prod_map (puncturedHaar p) μ
          (measurableEmbedding_puncturedPadicVal p).measurable measurable_id
      rw [map_puncturedPadicVal_puncturedHaar p, Measure.map_id] at hpm
      exact hpm.symm
    rw [← hmap]
    refine (hemb.aestronglyMeasurable_map_iff).mpr ?_
    refine hF_meas.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [emb, F₀, Function.uncurry, Function.comp_apply]
    rw [dite_eq_right (fun h : (z.1 : ℚ_[p]) = 0 ↦ absurd h z.1.2)]
  have hF₀_ae : ∀ᵐ ω ∂μ, ((Φ ω).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] fun x ↦ F₀ x ω := by
    filter_upwards [hF_ae] with ω hω
    have hext := CentralBlockSpace.coeFn_ofFn (extendPuncturedZero p (Ψ ω).toAEEqFun)
      (memCentralBlock_extend_toAEEqFun p (Ψ ω))
    have h2 : extendPuncturedZero p (Ψ ω).toAEEqFun =ᵐ[padicHaar p] fun x ↦ F₀ x ω := by
      have hω' : ∀ᵐ x ∂(puncturedHaar p), (Ψ ω).toAEEqFun x = F x ω := hω
      rw [ae_puncturedHaar_iff' p] at hω'
      filter_upwards [hω', padicHaar_compl_zero_ae p] with x hx hx0
      have hx_ne : x ≠ 0 := by simpa using hx0
      simp only [F₀, dite_eq_right (fun h : x = 0 ↦ absurd h hx_ne),
        extendPuncturedZero_coe p _ ⟨x, hx_ne⟩]
      exact hx hx_ne
    exact hext.trans h2
  obtain ⟨hint0, heq0, _, _⟩ := integral_centralBlockSpace_coeFn_ae p hΦ hF₀_meas hF₀_ae
  have he_comm : e.symm (∫ ω, Ψ ω ∂μ) = ∫ ω, Φ ω ∂μ :=
    ((e.symm.toContinuousLinearEquiv :
      PuncturedCentralBlockSpace p r α →L[ℂ] CentralBlockSpace p r α).integral_comp_comm hΨ).symm
  have hint_p : ∀ᵐ x ∂(puncturedHaar p), Integrable (fun ω ↦ F x ω) μ := by
    rw [ae_puncturedHaar_iff' p]
    filter_upwards [hint0, padicHaar_compl_zero_ae p] with x hx hx0
    have hx_ne : x ≠ 0 := by simpa using hx0
    intro hy
    simpa only [F₀, dite_eq_right (fun h : x = 0 ↦ absurd h hx_ne)] using hx
  have heq_p :
      (((∫ ω, Ψ ω ∂μ).toAEEqFun : PuncturedPadic p → ℂ) =ᵐ[puncturedHaar p]
        fun x ↦ ∫ ω, F x ω ∂μ) := by
    have hext_int := CentralBlockSpace.coeFn_ofFn
      (extendPuncturedZero p (∫ ω, Ψ ω ∂μ).toAEEqFun)
      (memCentralBlock_extend_toAEEqFun p (∫ ω, Ψ ω ∂μ))
    change ∀ᵐ x ∂(puncturedHaar p), (∫ ω, Ψ ω ∂μ).toAEEqFun x = ∫ ω, F x ω ∂μ
    rw [ae_puncturedHaar_iff' p]
    filter_upwards [hext_int, heq0, padicHaar_compl_zero_ae p] with x h1 h2 hx0
    have hx_ne : x ≠ 0 := by simpa using hx0
    intro hy
    rw [← extendPuncturedZero_coe p (∫ ω, Ψ ω ∂μ).toAEEqFun ⟨x, hy⟩, ← h1]
    change (e.symm (∫ ω, Ψ ω ∂μ)).toAEEqFun x = ∫ ω, F ⟨x, hy⟩ ω ∂μ
    rw [he_comm, h2]
    simp only [F₀, dite_eq_right (fun h : x = 0 ↦ absurd h hx_ne)]
  have hmem_p : MemPuncturedCentralBlock p r α (fun x ↦ ∫ ω, F x ω ∂μ) :=
    ⟨(∫ ω, Ψ ω ∂μ).toAEEqFun.aestronglyMeasurable.congr heq_p, by
      rw [← ePuncturedCentralBlockNorm_congr_ae p heq_p]
      exact (∫ ω, Ψ ω ∂μ).mem⟩
  have hnorm_p : puncturedCentralBlockNorm p r α (fun x ↦ ∫ ω, F x ω ∂μ) ≤ ∫ ω, ‖Ψ ω‖ ∂μ := by
    rw [puncturedCentralBlockNorm_def, ← ePuncturedCentralBlockNorm_congr_ae p heq_p,
      ← PuncturedCentralBlockSpace.norm_def]
    exact norm_integral_puncturedCentralBlockSpace_le p μ Ψ
  exact ⟨hint_p, heq_p, hmem_p, hnorm_p⟩

/-- **Theorem 2.5 (`\label{Min}`, Minkowski's integral inequality on
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$):** for $1 \le r < \infty$, $\alpha \ge 0$, and any
jointly measurable function $F : \mathbb{Q}_p \times \mathbb{Q}_p \to \mathbb{C}$ with
$y \mapsto \|F(\cdot, y)\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)} \in L^1(\mathbb{Q}_p)$, the
integral $G(x) = \int_{\mathbb{Q}_p} F(x, y)\, dy$ belongs to
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ and satisfies
$\|G\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)} \le
\int_{\mathbb{Q}_p} \|F(\cdot, y)\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}\, dy$. -/
theorem minkowski_integral_centralBlock {F : ℚ_[p] → ℚ_[p] → ℂ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((padicHaar p).prod (padicHaar p)))
    (hF_mem : ∀ᵐ y ∂(padicHaar p), MemCentralBlock p r α (fun x ↦ F x y))
    (hF_int : Integrable (fun y ↦ centralBlockNorm p r α (fun x ↦ F x y)) (padicHaar p)) :
    (∀ᵐ x ∂(padicHaar p), Integrable (fun y ↦ F x y) (padicHaar p)) ∧
      MemCentralBlock p r α (fun x ↦ ∫ y, F x y ∂(padicHaar p)) ∧
      centralBlockNorm p r α (fun x ↦ ∫ y, F x y ∂(padicHaar p)) ≤
        ∫ y, centralBlockNorm p r α (fun x ↦ F x y) ∂(padicHaar p) := by
  classical
  let Φ : ℚ_[p] → CentralBlockSpace p r α := fun y ↦
    if h : MemCentralBlock p r α (fun x ↦ F x y) then
      CentralBlockSpace.ofFn (fun x ↦ F x y) h else 0
  have hΦ_meas : AEStronglyMeasurable Φ (padicHaar p) :=
    aestronglyMeasurable_ofFn_of_prod_aestronglyMeasurable p hF_meas hF_mem
  have hΦ_norm_ae : ∀ᵐ y ∂(padicHaar p),
      ‖Φ y‖ = centralBlockNorm p r α (fun x ↦ F x y) := by
    filter_upwards [hF_mem] with y hy
    dsimp only [Φ]
    rw [dite_eq_left hy, CentralBlockSpace.norm_ofFn]
  have hΦ_int : Integrable Φ (padicHaar p) :=
    hF_int.mono' hΦ_meas (hΦ_norm_ae.mono fun _ hy ↦ hy.le)
  have hF_ae : ∀ᵐ y ∂(padicHaar p),
      ((Φ y).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] fun x ↦ F x y := by
    filter_upwards [hF_mem] with y hy
    dsimp only [Φ]
    rw [dite_eq_left hy]
    exact CentralBlockSpace.coeFn_ofFn (fun x ↦ F x y) hy
  obtain ⟨hint_x, _, hG_mem, hG_norm⟩ :=
    integral_centralBlockSpace_coeFn_ae p hΦ_int hF_meas hF_ae
  refine ⟨hint_x, hG_mem, hG_norm.trans_eq (integral_congr_ae hΦ_norm_ae)⟩

/-- Origin pointwise caveat for Theorem 2.5: taking
$F(x, y) = \mathbf{1}_{B^0}(y) f_{\mathrm{sing}}(x)$ with $\alpha > 1 - 1/r$ gives
$y \mapsto \|F(\cdot, y)\|_{\mathfrak{B}_{r,\alpha}} \in L^1(\mathbb{Q}_p)$ and pointwise
$y$-integrability for every $x \ne 0$, yet $x \mapsto \int_{\mathbb{Q}_p} F(x, y)\, dy$ fails
$L^r(B^0)$ around $0 \in \mathbb{Q}_p$. -/
theorem not_integrable_originSingular_product {r α : ℝ} (hr : 1 ≤ r) (hα : 1 - 1 / r < α) :
    ¬ MemLp (fun x : ℚ_[p] ↦ ∫ y,
        (centralBall p 0).indicator (fun _ ↦ (1 : ℂ)) y *
          originSingularBlockSeries p r α x ∂(padicHaar p))
      (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p 0)) := by
  intro hmem
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hα_pos : 0 < α := by
    have : 1 / r ≤ 1 := div_le_one_of_le₀ hr hr_pos.le
    linarith
  have hfun : (fun x : ℚ_[p] ↦ ∫ y,
      (centralBall p 0).indicator (fun _ ↦ (1 : ℂ)) y *
        originSingularBlockSeries p r α x ∂(padicHaar p)) =
      originSingularBlockSeries p r α := by
    ext x
    rw [integral_mul_const,
      MeasureTheory.integral_indicator_const (1 : ℂ) (measurableSet_centralBall p 0),
      Measure.real_def, padicHaar_centralBall_zero]
    simp
  rw [hfun] at hmem
  exact not_memLp_originSingularBlockSeries_centralBall_zero p hr_pos hα_pos hmem

end MinkowskiInequalities

end Papers.arxiv_2303_11652
