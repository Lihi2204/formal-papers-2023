module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.BayesianLagrangian
import Mathlib.Analysis.BoundedVariation
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Counterexamples for Eulerian Bayesian Posterior Approximation (`\label{sec:app_Euler}`)

Self-contained counterexamples on canonical `BV1D`, `IsKruzkovEntropySolution1D`,
`ProbabilityTheory.gibbsPosterior`, and `paperHellingerDist` carriers documenting two gaps in
`\label{sec:app_Euler}` of `arXiv:2307.14536v1`: `erratum_eulerian_approx_without_oleinik` and
`erratum_eulerian_approx_constant_depends_on_data`. Proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_14536

open Bornology ConservationLaw ENNReal Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.PDE Topology
open scoped ContDiff ENNReal NNReal

/-! ### Section 1: Indicator Datum in `BV1D` and Exact Kružkov Solution Operator -/

/-- The indicator function `1_{[10, 11]}` belongs to `TauCeti.MemBV volume ⊤`. -/
lemma memBV_indicator_Icc_10_11 :
    TauCeti.MemBV volume (⊤ : TopologicalSpace.Opens ℝ)
      ((Icc (10 : ℝ) 11).indicator (fun _ ↦ (1 : ℝ))) := by
  let m₁ : ℝ → ℝ := fun x ↦ if x < 10 then 0 else 1
  let m₂ : ℝ → ℝ := fun x ↦ if x ≤ 11 then 0 else 1
  have hm₁ : Monotone m₁ := fun _ _ h ↦ by dsimp [m₁]; split_ifs <;> linarith
  have hm₂ : Monotone m₂ := fun _ _ h ↦ by dsimp [m₂]; split_ifs <;> linarith
  have hg₁ : (Icc (10 : ℝ) 11).indicator (fun _ ↦ (1 : ℝ)) = m₁ - m₂ := by
    ext x; dsimp [m₁, m₂]; rw [indicator_apply]; by_cases h1 : x < 10
    · simp [h1, show x ≤ 11 by linarith]
    · by_cases h2 : x ≤ 11 <;> simp [h1, not_lt.mp h1, h2]
  exact TauCeti.memBV_iff.mpr ⟨integrableOn_univ.mpr ((integrableOn_const (C := (1 : ℝ))
    isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc),
    (hg₁ ▸ ((hm₁.monotoneOn univ).boundedVariationOn (C := 1) fun x _ ↦ by
      dsimp [m₁]; split_ifs <;> norm_num).sub ((hm₂.monotoneOn univ).boundedVariationOn (C := 1)
      fun x _ ↦ by dsimp [m₂]; split_ifs <;> norm_num)).totalVariationOn_lt_top ⊤⟩

private lemma zero_ne_indicator_Icc_10_11 :
    (0 : BV1D) ≠ TauCeti.BV.ofFunction ((Icc (10 : ℝ) 11).indicator (fun _ ↦ 1))
      memBV_indicator_Icc_10_11 := by
  intro heq
  have h0 := TauCeti.BV.coeFn_zero (μ := volume) (Ω := (⊤ : TopologicalSpace.Opens ℝ))
  have h1 := TauCeti.BV.coeFn_ofFunction
    ((Icc (10 : ℝ) 11).indicator (fun _ ↦ (1 : ℝ))) memBV_indicator_Icc_10_11
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h0 h1
  have hI := setIntegral_congr_ae measurableSet_Icc
    ((h1.symm.trans (heq ▸ h0)).mono fun _ h (_ : _ ∈ Icc (10 : ℝ) 11) ↦ h)
  simp only [setIntegral_indicator measurableSet_Icc, inter_self, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num : (10 : ℝ) ≤ 11), smul_eq_mul, Pi.zero_apply,
    integral_zero] at hI; norm_num at hI

private lemma isKruzkovEntropySolution1D_congr_ae {f : ℝ → ℝ} {u₀ u₀' : ℝ → ℝ}
    {v v' : ℝ → ℝ → ℝ} (hu₀ : u₀ =ᵐ[volume] u₀')
    (hprod : uncurry v =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] uncurry v')
    (hslice : ∀ t ≥ (0 : ℝ), v t =ᵐ[volume] v' t) (hv : IsKruzkovEntropySolution1D f u₀ v) :
    IsKruzkovEntropySolution1D f u₀' v' := by
  have hD : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (isOpen_Ioi.prod isOpen_univ).measurableSet
  refine ⟨hv.memLp_top.ae_eq hprod, fun t ht ↦ (hv.locallyIntegrable ht).congr (hslice t ht),
    (hslice 0 le_rfl).symm.trans (hv.ae_eq_zero.trans hu₀), fun K hK t₀ ht₀ ↦
      (hv.tendsto_l1 hK ht₀).congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 ≤ t) ↦
        eLpNorm_congr_ae (ae_restrict_of_ae (Eventually.mono ((hslice t ht).and (hslice t₀ ht₀))
          fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2]))),
    hv.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn.congr hprod,
    hv.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux.congr (hprod.fun_comp f),
    fun k φ hφ ↦ (hv.satisfiesKruzkovEntropy1DOn.entropy_ineq k hφ).trans_eq (setIntegral_congr_ae
      hD (Eventually.mono ((ae_restrict_iff' hD).mp hprod) fun _ hp hpD ↦ by rw [hp hpD]))⟩

private lemma largeShockSet_empty_and_notMem_cl {v : ℝ → ℝ → ℝ}
    (hv0 : ∀ t ∈ Icc (0 : ℝ) 2, v t =ᵐ[volume.restrict (Ioo (-2 : ℝ) 2)] 0)
    {ε : ℝ} (hε : 0 < ε) :
    largeShockSet ε 2 v ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅ ∧
      ((0 : ℝ), (1 : ℝ)) ∉ closure (largeShockSet ε 2 v) := by
  have hsh : largeShockSet ε 2 v ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun ⟨x, t⟩ ⟨hp_sh, hp_box⟩ ↦ ?_
    simp only [mem_prod, mem_Icc] at hp_box; rw [mem_largeShockSet_iff] at hp_sh
    have hlim : ∀ {a b : ℝ → ℝ}, (∀ h ∈ Ioo (0 : ℝ) 1, -2 < a h ∧ a h ≤ b h ∧ b h < 2) →
        Tendsto (fun h ↦ h⁻¹ * ∫ y in a h..b h, v t y) (𝓝[>] 0) (𝓝 0) := fun hab ↦
      tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦ by
        obtain ⟨h1, h2, h3⟩ := hab h hh
        simp [(intervalIntegral.integral_congr_ae (((ae_restrict_iff' measurableSet_Ioo).mp
          (hv0 t hp_box.2)).mono fun y hy hm ↦ hy (by
            rw [uIoc_of_le h2] at hm
            exact ⟨lt_of_lt_of_le h1 hm.1.le, lt_of_le_of_lt hm.2 h3⟩))).trans
          intervalIntegral.integral_zero])
    rw [essRightTrace_eq_of_tendsto (hlim fun _ ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩),
      essLeftTrace_eq_of_tendsto (hlim fun _ ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩),
      sub_zero, abs_zero] at hp_sh; linarith
  refine ⟨hsh, fun hcl ↦ ?_⟩
  obtain ⟨p, hpU, hpS⟩ := mem_closure_iff.mp hcl _ (isOpen_Ioo.prod isOpen_Ioo)
    ⟨show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num, show (1 : ℝ) ∈ Ioo 0 2 by norm_num⟩
  exact (Set.ext_iff.mp hsh p).mp ⟨hpS, ⟨Ioo_subset_Icc_self hpU.1, Ioo_subset_Icc_self hpU.2⟩⟩

private lemma exists_burgers_zeroWindow_sol_operator :
    let f : ℝ → ℝ := fun s ↦ s ^ 2 / 2
    let u₀ : BV1D := 0
    let u₁ : BV1D :=
      TauCeti.BV.ofFunction ((Icc (10 : ℝ) 11).indicator (fun _ ↦ 1)) memBV_indicator_Icc_10_11
    ∃ S_e : BV1D → ℝ → ℝ → ℝ,
      (∀ u : BV1D, IsKruzkovEntropySolution1D f (u : ℝ → ℝ) (S_e u)) ∧
      (∀ u : BV1D, ∀ t ≥ (0 : ℝ), TauCeti.MemBV volume ⊤ (S_e u t)) ∧
      (∀ t x, S_e u₀ t x = 0) ∧ (∀ u : BV1D, S_e u 1 0 = 0) ∧
      (∀ u ∈ ({u₀, u₁} : Set BV1D), ∀ ε > (0 : ℝ),
        largeShockSet ε 2 (S_e u) ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅ ∧
        ((0 : ℝ), (1 : ℝ)) ∉ closure (largeShockSet ε 2 (S_e u))) := by
  intro f u₀ u₁; classical
  have hf_loc : LocallyLipschitz f := (by fun_prop : ContDiff ℝ 1 f).locallyLipschitz
  let ex (u : BV1D) := kruzkov1D_exists_locLip hf_loc (ae_abs_le_totalVariationOn_of_memBV u).1
  let vOf (u : BV1D) := Classical.choose (ex u)
  have hvOf : ∀ u : BV1D, IsKruzkovEntropySolution1D f (u : ℝ → ℝ) (vOf u) :=
    fun u ↦ Classical.choose_spec (ex u)
  obtain ⟨hu₁_memLp, -⟩ := ae_abs_le_totalVariationOn_of_memBV u₁
  have hae1 : (u₁ : ℝ → ℝ) =ᵐ[volume] (Icc (10 : ℝ) 11).indicator (fun _ ↦ (1 : ℝ)) := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      TauCeti.BV.coeFn_ofFunction (μ := volume) (Ω := (⊤ : TopologicalSpace.Opens ℝ)) _ _
  have hu₁_bd1 : (eLpNorm (u₁ : ℝ → ℝ) ∞ volume).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal
    zero_le_one (eLpNorm_exponent_top hu₁_memLp.aestronglyMeasurable ▸
      eLpNormEssSup_le_of_ae_bound (C := 1) (hae1.mono fun x hx ↦ by
        rw [hx, Real.norm_eq_abs]; by_cases hm : x ∈ Icc (10 : ℝ) 11 <;> simp [hm]))
  let M := max (eLpNorm (u₁ : ℝ → ℝ) ∞ volume).toReal (eLpNorm (0 : ℝ → ℝ) ∞ volume).toReal
  have hM : M ≤ 1 := by simpa [M] using hu₁_bd1
  have hf_lip_cone : LipschitzOnWith 1 f (Icc (-M) M) :=
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
      have hsum : |x + y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
      rw [show x ^ 2 / 2 - y ^ 2 / 2 = ((x + y) / 2) * (x - y) by ring, abs_mul, abs_div, abs_two]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)).mono
      (Icc_subset_Icc (neg_le_neg hM) hM)
  have hv₁_zero_Ioo : ∀ t ∈ Icc (0 : ℝ) 2, vOf u₁ t =ᵐ[volume.restrict (Ioo (-2 : ℝ) 2)] 0 := by
    intro t ht
    have hcone := kruzkov1D_cone_l1_contraction_locLip hf_loc hu₁_memLp (memLp_top_const (0 : ℝ))
      (hvOf u₁) (isKruzkovEntropySolution1D_const f 0) hf_lip_cone ht.1 (by norm_num : (-2 : ℝ) ≤ 2)
    simp only [NNReal.coe_one, one_mul, sub_zero] at hcone
    rw [setIntegral_eq_zero_of_ae_eq_zero (hae1.mono fun x hx (hm : x ∈ Icc (-2 - t) (2 + t)) ↦ by
      simp [hx, show x ∉ Icc (10 : ℝ) 11 from fun h ↦ by linarith [hm.2, ht.2, h.1]])] at hcone
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        (((hvOf u₁).locallyIntegrable ht.1).integrableOn_isCompact isCompact_Icc).abs).mp
        (le_antisymm hcone (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _))).mono
        fun _ h ↦ abs_eq_zero.mp h)
  let S_e : BV1D → ℝ → ℝ → ℝ := fun u t x ↦
    if u = u₀ then 0 else if t = 1 ∧ x = 0 then 0 else vOf u t x
  have hS_ne : ∀ {u}, u ≠ u₀ → S_e u = fun t x ↦ if t = 1 ∧ x = 0 then 0 else vOf u t x :=
    fun hu ↦ by ext t x; dsimp only [S_e]; exact ite_eq_right_iff.mpr fun h ↦ (hu h).elim
  have hS_slice : ∀ {u}, u ≠ u₀ → ∀ t, S_e u t =ᵐ[volume] vOf u t := fun hu t ↦ by
    rw [hS_ne hu]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    exact ite_eq_right_iff.mpr fun h ↦ (hx h.2).elim
  refine ⟨S_e, ?_, ?_, fun t x ↦ by simp [S_e], fun u ↦ by simp [S_e], ?_⟩
  · intro u; by_cases hu0 : u = u₀
    · have hae0 : (0 : ℝ → ℝ) =ᵐ[volume] (u : ℝ → ℝ) := by
        rw [hu0]; dsimp only [u₀]; simpa [TopologicalSpace.Opens.coe_top] using
          (TauCeti.BV.coeFn_zero (μ := volume) (Ω := (⊤ : TopologicalSpace.Opens ℝ))).symm
      rw [show S_e u = fun _ _ ↦ 0 from by ext t x; simp [S_e, hu0]]
      exact isKruzkovEntropySolution1D_congr_ae hae0 EventuallyEq.rfl
        (fun _ _ ↦ EventuallyEq.rfl) (isKruzkovEntropySolution1D_const f 0)
    · have hpt : volume ({((1 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) = 0 := by
        rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_singleton, zero_mul]
      refine isKruzkovEntropySolution1D_congr_ae EventuallyEq.rfl ?_
        (fun t _ ↦ (hS_slice hu0 t).symm) (hvOf u)
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hpt)] with p hp
      rw [uncurry, hS_ne hu0]; exact (ite_eq_right_iff.mpr fun (h : p.1 = 1 ∧ p.2 = 0) ↦
        (hp (Prod.ext h.1 h.2)).elim).symm
  · intro u t ht; by_cases hu0 : u = u₀
    · rw [hu0, show S_e u₀ t = 0 from by ext x; simp [S_e]]; exact TauCeti.MemBV.zero
    · obtain ⟨hu_m, -⟩ := ae_abs_le_totalVariationOn_of_memBV u
      have hc := kruzkov1D_l1_contraction_locLip hf_loc hu_m (memLp_top_const (0 : ℝ)) (hvOf u)
        (isKruzkovEntropySolution1D_const f 0)
        (by simpa [TopologicalSpace.Opens.coe_top] using u.integrableOn) ht
      exact (TauCeti.memBV_congr_ae (ae_restrict_of_ae (hS_slice hu0 t))).mpr
        ((TauCeti.memBV_iff (Ω := (⊤ : TopologicalSpace.Opens ℝ))).mpr
          ⟨integrableOn_univ.mpr (by simpa using hc.1), (kruzkov1D_totalVariationOn_le_locLip
            hf_loc hu_m (hvOf u) ht).trans_lt u.totalVariationOn_lt_top⟩)
  · intro u hu ε hε; refine largeShockSet_empty_and_notMem_cl (fun t ht ↦ ?_) hε
    rcases hu with rfl | rfl
    · exact ae_of_all _ fun x ↦ by simp [S_e]
    · exact EventuallyEq.trans (ae_restrict_of_ae (hS_slice zero_ne_indicator_Icc_10_11.symm t))
        (hv₁_zero_Ioo t ht)

/-! ### Section 2: Scaled Tent Approximations (`BV`, `L¹` Convergence, No Shocks) -/

private noncomputable def tentProfile (c : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  c * max 0 (1 - ((N : ℝ) + 1) * |x|)

private noncomputable def eulerApproxOp (S_e : BV1D → ℝ → ℝ → ℝ) (c : ℝ) (N : ℕ)
    (u : BV1D) (t x : ℝ) : ℝ := by classical exact if u = 0 then tentProfile c N x else S_e u t x

private lemma eulerApproxOp_zero (S_e : BV1D → ℝ → ℝ → ℝ) (c : ℝ) (N : ℕ) (t : ℝ) :
    eulerApproxOp S_e c N 0 t = tentProfile c N := by
  classical exact funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma eulerApproxOp_of_ne (S_e : BV1D → ℝ → ℝ → ℝ) (c : ℝ) (N : ℕ)
    {u : BV1D} (hu : u ≠ 0) (t : ℝ) : eulerApproxOp S_e c N u t = S_e u t := by
  classical exact funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ (hu h).elim

private lemma tentProfile_le {c : ℝ} (hc : 0 ≤ c) (N : ℕ) (x : ℝ) : tentProfile c N x ≤ c :=
  mul_le_of_le_one_right hc (max_le zero_le_one (sub_le_self _ (by positivity)))

private lemma tentProfile_eq_zero_of_notMem_Icc (c : ℝ) (N : ℕ) {x : ℝ}
    (hx : x ∉ Icc (-(1 / ((N : ℝ) + 1))) (1 / ((N : ℝ) + 1))) : tentProfile c N x = 0 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [mem_Icc, not_and_or, not_le] at hx
  have habs : 1 / ((N : ℝ) + 1) ≤ |x| := by
    rcases hx with h | h <;> linarith [neg_le_abs x, le_abs_self x]
  rw [tentProfile, max_eq_left (by
    nlinarith [(by field_simp [hN.ne'] : (1 : ℝ) = ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)))]), mul_zero]

private lemma tentProfile_boundedVariationOn {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    BoundedVariationOn (tentProfile c N) univ := by
  let m₁ : ℝ → ℝ := fun x ↦ if x ≤ 0 then tentProfile c N x else c
  let m₂ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else c - tentProfile c N x
  have hanti : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → tentProfile c N y ≤ tentProfile c N x :=
    fun x y hx hxy ↦ mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy)
        (by positivity)) 1)) hc
  have hm₁ : Monotone m₁ := fun x y hxy ↦ by
    dsimp [m₁]; split_ifs with hx hy
    exacts [by simpa [tentProfile] using hanti (neg_nonneg.mpr hy) (neg_le_neg hxy),
      tentProfile_le hc N x, by linarith, le_rfl]
  have hm₂ : Monotone m₂ := fun x y hxy ↦ by
    dsimp [m₂]; split_ifs with hx hy
    exacts [le_rfl, sub_nonneg.mpr (tentProfile_le hc N y), by linarith,
      sub_le_sub_left (hanti (not_le.mp hx).le hxy) c]
  have hnn : ∀ x, 0 ≤ tentProfile c N x := fun x ↦ mul_nonneg hc (le_max_left 0 _)
  refine (show tentProfile c N = m₁ - m₂ from by ext x; dsimp [m₁, m₂]; split_ifs <;> ring) ▸
    ((hm₁.monotoneOn univ).boundedVariationOn (C := c) fun x _ ↦ by
      dsimp [m₁]; split_ifs
      · simp [abs_of_nonneg (hnn x), tentProfile_le hc N x]
      · simp [abs_of_nonneg hc]).sub
      ((hm₂.monotoneOn univ).boundedVariationOn (C := c) fun x _ ↦ by
        dsimp [m₂]; split_ifs
        · simp [hc]
        · rw [abs_of_nonneg (sub_nonneg.mpr (tentProfile_le hc N x))]; linarith [hnn x])

private lemma integrable_tentProfile (c : ℝ) (N : ℕ) : Integrable (tentProfile c N) volume :=
  (show Continuous (fun x ↦ c * max 0 (1 - ((N : ℝ) + 1) * |x|)) by fun_prop)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(1 / ((N : ℝ) + 1))) (b := 1 / ((N : ℝ) + 1)))
      fun _ hx ↦ by_contra fun hnot ↦ hx (tentProfile_eq_zero_of_notMem_Icc c N hnot))

private lemma eulerApproxOp_props {S_e : BV1D → ℝ → ℝ → ℝ}
    (hS_bv : ∀ u : BV1D, ∀ t ≥ (0 : ℝ), TauCeti.MemBV volume ⊤ (S_e u t))
    (hS0 : ∀ t x, S_e 0 t x = 0) (hS_eval : ∀ u : BV1D, S_e u 1 0 = 0)
    (u₁ : BV1D) (hne : (0 : BV1D) ≠ u₁)
    (hS1_shock : ∀ δ > (0 : ℝ),
      largeShockSet δ 2 (S_e u₁) ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅)
    {c : ℝ} (hc : 0 ≤ c) :
    (∀ N (u : BV1D), ∀ t ≥ (0 : ℝ), TauCeti.MemBV volume ⊤ (eulerApproxOp S_e c N u t)) ∧
    (∀ N t, BoundedVariationOn (eulerApproxOp S_e c N 0 t) univ ∧
      Continuous (eulerApproxOp S_e c N 0 t)) ∧
    (∀ u ∈ ({(0 : BV1D), u₁} : Set BV1D), ∀ δ > (0 : ℝ), ∀ N,
      largeShockSet δ 2 (eulerApproxOp S_e c N u) ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅) ∧
    (∀ u : BV1D, ∀ t ≥ (0 : ℝ),
      Tendsto (fun N ↦ ∫ x : ℝ, |eulerApproxOp S_e c N u t x - S_e u t x|) atTop (𝓝 0)) ∧
    (∀ N (u : BV1D) (t x : ℝ), |eulerApproxOp S_e c N u t x - S_e u t x| ≤ c) ∧
    (∀ N, (fun u : BV1D ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ eulerApproxOp S_e c N u 1 0)) =
      fun u ↦ by classical exact if u = 0 then WithLp.toLp 2 (fun _ : Fin 1 ↦ c) else 0) := by
  classical
  have hcont : ∀ N, Continuous (tentProfile c N) := fun N ↦
    show Continuous (fun x ↦ c * max 0 (1 - ((N : ℝ) + 1) * |x|)) by fun_prop
  have hnn : ∀ N x, 0 ≤ tentProfile c N x := fun _ _ ↦ mul_nonneg hc (le_max_left 0 _)
  refine ⟨?_, fun N t ↦ by rw [eulerApproxOp_zero]; exact ⟨tentProfile_boundedVariationOn hc N,
      hcont N⟩, ?_, ?_, ?_, ?_⟩
  · intro N u t ht; by_cases hu0 : u = 0
    · rw [hu0, eulerApproxOp_zero]
      exact TauCeti.memBV_iff.mpr ⟨integrableOn_univ.mpr (integrable_tentProfile c N),
        (tentProfile_boundedVariationOn hc N).totalVariationOn_lt_top ⊤⟩
    · rw [eulerApproxOp_of_ne _ _ _ hu0]; exact hS_bv u t ht
  · intro u hu δ hδ N; rcases hu with rfl | hu1
    · refine eq_empty_iff_forall_notMem.mpr fun p ⟨hp_sh, _⟩ ↦ by
        have hint := (integrable_tentProfile c N).locallyIntegrable
        rw [mem_largeShockSet_iff, eulerApproxOp_zero,
          essRightTrace_of_continuousAt hint (hcont N).continuousAt,
          essLeftTrace_of_continuousAt hint (hcont N).continuousAt, sub_self, abs_zero] at hp_sh
        linarith
    · rw [hu1, show eulerApproxOp S_e c N u₁ = S_e u₁ from
        funext fun t ↦ eulerApproxOp_of_ne _ _ _ hne.symm t]; exact hS1_shock δ hδ
  · intro u t _; by_cases hu0 : u = 0
    · subst hu0; refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 * c))
        (fun N ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun N ↦ ?_
      let a : ℝ := 1 / ((N : ℝ) + 1)
      rw [show (fun x ↦ |eulerApproxOp S_e c N 0 t x - S_e 0 t x|) = tentProfile c N from by
        ext x; rw [eulerApproxOp_zero, hS0 t x, sub_zero, abs_of_nonneg (hnn N x)],
        show 2 * c * ((N : ℝ) + 1)⁻¹ = ∫ x, (Icc (-a) a).indicator (fun _ ↦ c) x from by
          rw [integral_indicator measurableSet_Icc, setIntegral_const,
            Real.volume_real_Icc_of_le (neg_le_self (by positivity)), smul_eq_mul]; dsimp [a]; ring]
      exact integral_mono (integrable_tentProfile c N) ((integrableOn_const (C := c)
        isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc) fun x ↦ by
          by_cases hx : x ∈ Icc (-a) a
          · rw [indicator_of_mem hx]; exact tentProfile_le hc N x
          · rw [indicator_of_notMem hx]; exact (tentProfile_eq_zero_of_notMem_Icc c N hx).le
    · simp [eulerApproxOp_of_ne _ _ _ hu0 t]
  · intro N u t x; by_cases hu0 : u = 0
    · rw [hu0, eulerApproxOp_zero, hS0 t x, sub_zero, abs_of_nonneg (hnn N x)]
      exact tentProfile_le hc N x
    · rw [eulerApproxOp_of_ne _ _ _ hu0 t, sub_self, abs_zero]; exact hc
  · intro N; ext u j; by_cases hu0 : u = 0
    · simp [hu0, eulerApproxOp_zero, tentProfile]
    · simp [hu0, eulerApproxOp_of_ne _ _ _ hu0, hS_eval u]

/-! ### Section 3: Two-Point Gibbs Posteriors and Hellinger Distance -/

private lemma integral_twoPoint (u₀ u₁ : BV1D) (ψ : BV1D → ℝ) (hψ : StronglyMeasurable ψ) :
    ∫ u, ψ u ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac u₀) + ((1 / 2 : ℝ≥0∞) • Measure.dirac u₁)) =
      (1 / 2 : ℝ) * ψ u₀ + (1 / 2 : ℝ) * ψ u₁ := by
  rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hψ, integral_dirac' _ _ hψ]
  simp [smul_eq_mul]

private lemma gibbsDensity_twoPoint_u₀ (u₀ u₁ : BV1D) {Φ : BV1D → ℝ} (hΦ : Measurable Φ) :
    gibbsDensity (((1 / 2 : ℝ≥0∞) • Measure.dirac u₀) + ((1 / 2 : ℝ≥0∞) • Measure.dirac u₁)) Φ
        u₀ = 2 / (1 + Real.exp (-(Φ u₁ - Φ u₀))) := by
  rw [gibbsDensity_apply, gibbsPartition_eq_integral,
    integral_twoPoint u₀ u₁ (fun u ↦ Real.exp (-Φ u))
      (Real.continuous_exp.measurable.comp hΦ.neg).stronglyMeasurable,
    show -(Φ u₁ - Φ u₀) = -Φ u₁ - -Φ u₀ by ring, Real.exp_sub]
  have h1 : (1 / 2 : ℝ) * Real.exp (-Φ u₀) + (1 / 2 : ℝ) * Real.exp (-Φ u₁) ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-Φ u₁) / Real.exp (-Φ u₀) ≠ 0 := by positivity
  field_simp [(Real.exp_pos _).ne', h1, h2]

private lemma euler_twoPoint_setup {u₀ u₁ : BV1D} (hne : u₀ ≠ u₁)
    {G G' : BV1D → EuclideanSpace ℝ (Fin 1)} (hGm : Measurable G) (hG'm : Measurable G')
    (hG0 : G u₀ = 0) (hG1 : G u₁ = 0) (c : ℝ)
    (hG'0 : G' u₀ = WithLp.toLp 2 (fun _ : Fin 1 ↦ c)) (hG'1 : G' u₁ = 0) (y₀ : ℝ) :
    let μ₀ : Measure BV1D :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac u₀) + ((1 / 2 : ℝ≥0∞) • Measure.dirac u₁)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ y₀)
    let Φ := gaussianMisfitPotential 1 G y
    let Φ' := gaussianMisfitPotential 1 G' y
    IsProbabilityMeasure (gibbsPosterior μ₀ Φ) ∧
      IsProbabilityMeasure (gibbsPosterior μ₀ Φ') ∧
      gibbsDensity μ₀ Φ' u₀ = 2 / (1 + Real.exp (-(y₀ ^ 2 / 2 - (y₀ - c) ^ 2 / 2))) ∧
      gibbsPosterior μ₀ Φ' {u₀} = ENNReal.ofReal ((1 / 2 : ℝ) * gibbsDensity μ₀ Φ' u₀) ∧
      (1 / 2 : ℝ) * |√(gibbsDensity μ₀ Φ' u₀) - 1| ≤
        paperHellingerDist (gibbsPosterior μ₀ Φ') (gibbsPosterior μ₀ Φ) := by
  intro μ₀ y Φ Φ'
  have hΦm := measurable_gaussianMisfitPotential 1 hGm y
  have hΦ'm := measurable_gaussianMisfitPotential 1 hG'm y
  have : IsProbabilityMeasure μ₀ := ⟨by dsimp [μ₀]; simpa using ENNReal.add_halves 1⟩
  have hprob : ∀ {H : BV1D → EuclideanSpace ℝ (Fin 1)}, Measurable H →
      IsProbabilityMeasure (gibbsPosterior μ₀ (gaussianMisfitPotential 1 H y)) := fun {H} hHm ↦
    isProbabilityMeasure_gibbsPosterior ((integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (measurable_gaussianMisfitPotential 1 hHm
        y).neg).aestronglyMeasurable (ae_of_all _ fun u ↦ by
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using
          gaussianMisfitPotential_nonneg 1 H y u))
  have hp_m := measurable_gibbsDensity μ₀ hΦ'm; have hq_m := measurable_gibbsDensity μ₀ hΦm
  refine ⟨hprob hGm, hprob hG'm, ?_, ?_, ?_⟩
  · rw [gibbsDensity_twoPoint_u₀ u₀ u₁ hΦ'm]
    simp [gaussianMisfitPotential_apply, hG'0, hG'1, y, EuclideanSpace.norm_sq_eq]
  · rw [gibbsPosterior_apply μ₀ Φ' (measurableSet_singleton u₀), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' u₀ hp_m.ennreal_ofReal,
      ENNReal.ofReal_mul (by norm_num), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]; simp [μ₀, hne.symm, smul_eq_mul, Φ']
  have hnn : ∀ Ψ, (0 : BV1D → ℝ) ≤ᵐ[μ₀] gibbsDensity μ₀ Ψ := fun Ψ ↦ ae_of_all _ fun _ ↦ by
    rw [gibbsDensity_apply, gibbsPartition_eq_integral]
    exact mul_nonneg (inv_nonneg.mpr (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
      (Real.exp_pos _).le
  have hpost : ∀ Ψ, gibbsPosterior μ₀ Ψ =
      μ₀.withDensity (fun u ↦ ENNReal.ofReal (gibbsDensity μ₀ Ψ u)) := fun Ψ ↦ by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]; simp_rw [← gibbsDensity_def]
  have hp2 : gibbsDensity μ₀ Φ u₀ = 1 := by
    rw [gibbsDensity_twoPoint_u₀ u₀ u₁ hΦm]
    simp [gaussianMisfitPotential_apply, hG0, hG1]; norm_num
  let h : BV1D → ℝ := fun u ↦ (√(gibbsDensity μ₀ Φ' u) - √(gibbsDensity μ₀ Φ u)) ^ 2
  rw [hpost Φ', hpost Φ, paperHellingerDist_withDensity_eq_sqrt_densityHellingerSq
    hp_m.aemeasurable hq_m.aemeasurable (hnn Φ') (hnn Φ), densityHellingerSq_def,
    show √((1 / 2 : ℝ) * ∫ u, h u ∂μ₀) = √((1 / 4 : ℝ) * (h u₀ + h u₁)) by
      rw [integral_twoPoint u₀ u₁ h (((Real.continuous_sqrt.measurable.comp hp_m).sub
        (Real.continuous_sqrt.measurable.comp hq_m)).pow_const 2).stronglyMeasurable]; ring_nf,
    ← Real.sqrt_sq (mul_nonneg (by norm_num) (abs_nonneg _)), show ((1 / 2 : ℝ) *
      |√(gibbsDensity μ₀ Φ' u₀) - 1|) ^ 2 = (1 / 4 : ℝ) * h u₀ from by
      dsimp [h]; rw [hp2, Real.sqrt_one, mul_pow, sq_abs]; norm_num]
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))

/-! ### Section 4: Counterexamples to `\label{sec:app_Euler}` -/

private lemma exists_small_eps_lt {c₀ : ℝ} (hc₀ : 0 < c₀) (C : ℝ) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, C * ε < c₀ := by
  let M : ℝ := max C 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨min 1 (c₀ / (2 * M)), ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩, ?_⟩
  have hCM : C * min 1 (c₀ / (2 * M)) ≤ c₀ / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (le_min zero_le_one (by positivity))).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq
        (by dsimp [M]; field_simp [hM.ne']))
  linarith

/-- **Counterexample to `\label{sec:app_Euler}` without uniform Oleĭnik/regularity control**:
for Burgers flux `f(s) = s ^ 2 / 2`, initial profiles `u₀ = 0` and `u₁ = 1_{[10, 11]}` in `BV1D`
with prior `μ₀ = (1 / 2) δ_{u₀} + (1 / 2) δ_{u₁}`, and exact Kružkov solution operator `S_e`,
there exist `BV`-regular approximations `S_e^N` converging to `S_e` in `L¹(ℝ)` for every
`u : BV1D` and `t ≥ 0` with no large shocks on `[-1, 1] × [0, 2]` (for `u ∈ {u₀, u₁}`), yet
`paperHellingerDist (μ_N N) μ ≥ c₀ > 0` for all `N` when observing at `(0, 1)`. -/
theorem erratum_eulerian_approx_without_oleinik :
    let f : ℝ → ℝ := fun s ↦ s ^ 2 / 2
    let u₀ : BV1D := 0
    let u₁ : BV1D :=
      TauCeti.BV.ofFunction ((Icc (10 : ℝ) 11).indicator (fun _ ↦ 1)) memBV_indicator_Icc_10_11
    let μ₀ : Measure BV1D :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac u₀) + ((1 / 2 : ℝ≥0∞) • Measure.dirac u₁)
    let xObs : Fin 1 → ℝ := fun _ ↦ 0
    let tObs : Fin 1 → ℝ := fun _ ↦ 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let γ : ℝ := 1
    ∃ (S_e : BV1D → ℝ → ℝ → ℝ) (S_eN : ℕ → BV1D → ℝ → ℝ → ℝ),
      ContDiff ℝ ∞ f ∧ u₀ ≠ u₁ ∧ IsProbabilityMeasure μ₀ ∧
      (∀ u : BV1D, TauCeti.PDE.IsKruzkovEntropySolution1D f (u : ℝ → ℝ) (S_e u)) ∧
      (∀ u : BV1D, ∀ t ≥ (0 : ℝ), TauCeti.MemBV volume ⊤ (S_e u t)) ∧
      (∀ N (u : BV1D), ∀ t ≥ (0 : ℝ), TauCeti.MemBV volume ⊤ (S_eN N u t)) ∧
      (∀ N t, BoundedVariationOn (S_eN N u₀ t) univ ∧ Continuous (S_eN N u₀ t)) ∧
      (∀ u ∈ ({u₀, u₁} : Set BV1D), ∀ ε > (0 : ℝ),
        largeShockSet ε 2 (S_e u) ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅ ∧
        (xObs 0, tObs 0) ∉ closure (largeShockSet ε 2 (S_e u)) ∧
        ∀ N, largeShockSet ε 2 (S_eN N u) ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅) ∧
      (∀ u : BV1D, ∀ t ≥ (0 : ℝ),
        Tendsto (fun N ↦ ∫ x : ℝ, |S_eN N u t x - S_e u t x|) atTop (𝓝 0)) ∧
      let G : BV1D → EuclideanSpace ℝ (Fin 1) :=
        fun u ↦ WithLp.toLp 2 (fun j ↦ S_e u (tObs j) (xObs j))
      let G_N : ℕ → BV1D → EuclideanSpace ℝ (Fin 1) :=
        fun N u ↦ WithLp.toLp 2 (fun j ↦ S_eN N u (tObs j) (xObs j))
      let μ := ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ G y)
      let μ_N : ℕ → Measure BV1D := fun N ↦ ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ (G_N N) y)
      Measurable G ∧ (∀ N, Measurable (G_N N)) ∧
        IsProbabilityMeasure μ ∧ (∀ N, IsProbabilityMeasure (μ_N N)) ∧
        (∃ c₀ > (0 : ℝ), ∀ N : ℕ, c₀ ≤ paperHellingerDist (μ_N N) μ) ∧
        ¬ ∃ C : ℝ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, paperHellingerDist (μ_N N) μ ≤ C * ε := by
  intro f u₀ u₁ μ₀ xObs tObs y γ; classical
  obtain ⟨S_e, hS_sol, hS_bv, hS0, hS_eval, hS_shock⟩ := exists_burgers_zeroWindow_sol_operator
  have hne : u₀ ≠ u₁ := zero_ne_indicator_Icc_10_11
  obtain ⟨hN_bv, hN_reg, hN_shock, hN_l1, _, hN_obs⟩ := eulerApproxOp_props hS_bv hS0 hS_eval u₁ hne
    (fun δ hδ ↦ (hS_shock u₁ (Or.inr rfl) δ hδ).1) zero_le_one
  refine ⟨S_e, eulerApproxOp S_e 1, by fun_prop, hne,
    ⟨by dsimp only [μ₀]; simpa using ENNReal.add_halves 1⟩, hS_sol, hS_bv, hN_bv, hN_reg,
    fun u hu ε hε ↦ ⟨(hS_shock u hu ε hε).1, (hS_shock u hu ε hε).2, hN_shock u hu ε hε⟩,
    hN_l1, ?_⟩
  intro G G_N μ μ_N
  have hG_eq : G = 0 := by ext u j; simp [G, xObs, tObs, hS_eval u]
  have hGm : Measurable G := by rw [hG_eq]; exact measurable_const
  have hGN_eq : ∀ N, G_N N = fun u ↦ if u = u₀ then WithLp.toLp 2 (fun _ : Fin 1 ↦ 1) else 0 :=
    hN_obs
  have hGN_m : ∀ N, Measurable (G_N N) := fun N ↦ by
    rw [hGN_eq N]
    exact Measurable.ite (measurableSet_singleton u₀) measurable_const measurable_const
  have hy0 : y = WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) := by ext j; simp [y]
  have hset := fun N ↦ euler_twoPoint_setup hne hGm (hGN_m N) (by simp [hG_eq]) (by simp [hG_eq]) 1
    (by rw [hGN_eq N]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    (by rw [hGN_eq N]; exact ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim) 0
  let q₀ : ℝ := 2 / (1 + Real.exp (1 / 2 : ℝ))
  let c₀ : ℝ := (1 / 2 : ℝ) * (1 - √q₀)
  have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (sub_pos.mpr (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr
      (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)]))))
  have hc₀_le : ∀ N : ℕ, c₀ ≤ paperHellingerDist (μ_N N) μ := fun N ↦ by
    dsimp only [μ, μ_N, γ]; rw [hy0]; obtain ⟨-, -, hd, -, hlow⟩ := hset N; dsimp only at hd hlow
    rwa [hd, show 2 / (1 + Real.exp (-(0 ^ 2 / 2 - (0 - 1) ^ 2 / 2))) = q₀ from by
      dsimp [q₀]; norm_num, abs_of_neg (by dsimp [c₀] at hc₀_pos; linarith : √q₀ - 1 < 0),
      neg_sub] at hlow
  refine ⟨hGm, hGN_m, by dsimp only [μ, γ]; rw [hy0]; exact (hset 0).1,
    fun N ↦ by dsimp only [μ_N, γ]; rw [hy0]; exact (hset N).2.1, ⟨c₀, hc₀_pos, hc₀_le⟩, ?_⟩
  rintro ⟨C, hC⟩; obtain ⟨ε, hε, hlt⟩ := exists_small_eps_lt hc₀_pos C
  obtain ⟨N₀, hN₀⟩ := hC ε hε.1; linarith [hc₀_le N₀, hN₀ N₀ le_rfl]

/-- **Counterexample to `\label{sec:app_Euler}` data-independent constant**: even under uniform
pointwise accuracy `‖G_N ε N u - G u‖ ≤ ε` (`|S_e^N(u) - S_e(u)| ≤ ε`) with zero shocks near
`(0, 1)` and `L¹`-convergence as `N → ∞`, choosing `y = 2 / ε` keeps
`paperHellingerDist (μ_N N) μ ≥ c₀ > 0` uniformly in `ε ∈ (0, 1]` and `N : ℕ`, refuting any
data-independent constant `C` in `d_Hell(μ^N, μ) ≤ C * ε`. -/
theorem erratum_eulerian_approx_constant_depends_on_data :
    let f : ℝ → ℝ := fun s ↦ s ^ 2 / 2
    let u₀ : BV1D := 0
    let u₁ : BV1D :=
      TauCeti.BV.ofFunction ((Icc (10 : ℝ) 11).indicator (fun _ ↦ 1)) memBV_indicator_Icc_10_11
    let μ₀ : Measure BV1D :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac u₀) + ((1 / 2 : ℝ≥0∞) • Measure.dirac u₁)
    let xObs : Fin 1 → ℝ := fun _ ↦ 0
    let tObs : Fin 1 → ℝ := fun _ ↦ 1
    let γ : ℝ := 1
    ∃ (S_e : BV1D → ℝ → ℝ → ℝ) (S_eN : ℝ → ℕ → BV1D → ℝ → ℝ → ℝ) (c₀ : ℝ),
      0 < c₀ ∧ ContDiff ℝ ∞ f ∧ u₀ ≠ u₁ ∧ IsProbabilityMeasure μ₀ ∧
      (∀ u : BV1D, TauCeti.PDE.IsKruzkovEntropySolution1D f (u : ℝ → ℝ) (S_e u)) ∧
      (∀ u : BV1D, ∀ t ≥ (0 : ℝ), TauCeti.MemBV volume ⊤ (S_e u t)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ N (u : BV1D), ∀ t ≥ (0 : ℝ),
        TauCeti.MemBV volume ⊤ (S_eN ε N u t)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ N t,
        BoundedVariationOn (S_eN ε N u₀ t) univ ∧ Continuous (S_eN ε N u₀ t)) ∧
      (∀ u ∈ ({u₀, u₁} : Set BV1D), ∀ δ > (0 : ℝ),
        largeShockSet δ 2 (S_e u) ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅ ∧
        (xObs 0, tObs 0) ∉ closure (largeShockSet δ 2 (S_e u)) ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ N,
          largeShockSet δ 2 (S_eN ε N u) ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) = ∅) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u : BV1D, ∀ t ≥ (0 : ℝ),
        Tendsto (fun N ↦ ∫ x : ℝ, |S_eN ε N u t x - S_e u t x|) atTop (𝓝 0)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ N (u : BV1D) (t x : ℝ), |S_eN ε N u t x - S_e u t x| ≤ ε) ∧
      let G : BV1D → EuclideanSpace ℝ (Fin 1) :=
        fun u ↦ WithLp.toLp 2 (fun j ↦ S_e u (tObs j) (xObs j))
      let G_N : ℝ → ℕ → BV1D → EuclideanSpace ℝ (Fin 1) :=
        fun ε N u ↦ WithLp.toLp 2 (fun j ↦ S_eN ε N u (tObs j) (xObs j))
      Measurable G ∧ (∀ ε N, Measurable (G_N ε N)) ∧
        (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ N (u : BV1D), ‖G_N ε N u - G u‖ ≤ ε) ∧
        (∀ ε ∈ Ioc (0 : ℝ) 1,
          let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 2 / ε)
          let μ := ProbabilityTheory.gibbsPosterior μ₀
            (ProbabilityTheory.gaussianMisfitPotential γ G y)
          let μ_N : ℕ → Measure BV1D := fun N ↦ ProbabilityTheory.gibbsPosterior μ₀
            (ProbabilityTheory.gaussianMisfitPotential γ (G_N ε N) y)
          IsProbabilityMeasure μ ∧ (∀ N, IsProbabilityMeasure (μ_N N)) ∧
            (∀ N, ENNReal.ofReal (Real.exp (3 / 2 : ℝ) / (1 + Real.exp (3 / 2 : ℝ))) ≤
              μ_N N {u₀}) ∧
            ∀ N : ℕ, c₀ ≤ paperHellingerDist (μ_N N) μ) ∧
        ¬ ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1,
          ∀ y : EuclideanSpace ℝ (Fin 1), ∃ N₀ : ℕ, ∀ N ≥ N₀,
            paperHellingerDist
              (ProbabilityTheory.gibbsPosterior μ₀
                (ProbabilityTheory.gaussianMisfitPotential γ (G_N ε N) y))
              (ProbabilityTheory.gibbsPosterior μ₀
                (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤ C * ε := by
  intro f u₀ u₁ μ₀ xObs tObs γ; classical
  obtain ⟨S_e, hS_sol, hS_bv, hS0, hS_eval, hS_shock⟩ := exists_burgers_zeroWindow_sol_operator
  have hne : u₀ ≠ u₁ := zero_ne_indicator_Icc_10_11
  let q_min : ℝ := 2 / (1 + Real.exp (-(3 / 2 : ℝ)))
  let c₀ : ℝ := (1 / 2 : ℝ) * (√q_min - 1)
  have hq_gt : 1 < q_min := (one_lt_div (by positivity)).mpr
    (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(3 / 2 : ℝ) < 0)])
  have hc₀_pos : 0 < c₀ := mul_pos (by norm_num)
    (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hq_gt))
  have hprops := fun {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) ↦ eulerApproxOp_props hS_bv hS0 hS_eval u₁ hne
    (fun δ hδ ↦ (hS_shock u₁ (Or.inr rfl) δ hδ).1) hε.1.le (c := ε)
  refine ⟨S_e, fun ε ↦ eulerApproxOp S_e ε, c₀, hc₀_pos, by fun_prop, hne,
    ⟨by dsimp only [μ₀]; simpa using ENNReal.add_halves 1⟩, hS_sol, hS_bv,
    fun _ hε ↦ (hprops hε).1, fun _ hε ↦ (hprops hε).2.1,
    fun u hu δ hδ ↦ ⟨(hS_shock u hu δ hδ).1, (hS_shock u hu δ hδ).2,
      fun _ hε N ↦ (hprops hε).2.2.1 u hu δ hδ N⟩,
    fun _ hε ↦ (hprops hε).2.2.2.1, fun _ hε ↦ (hprops hε).2.2.2.2.1, ?_⟩
  intro G G_N
  have hG_eq : G = 0 := by ext u j; simp [G, xObs, tObs, hS_eval u]
  have hGm : Measurable G := hG_eq.symm ▸ measurable_const
  have hGN_eq : ∀ ε N, G_N ε N = fun u ↦
      if u = u₀ then WithLp.toLp 2 (fun _ : Fin 1 ↦ ε) else 0 := fun ε N ↦ by
    ext u j; dsimp [G_N, xObs, tObs]; by_cases hu0 : u = 0
    · simp [u₀, hu0, eulerApproxOp_zero, tentProfile]
    · simp [u₀, hu0, eulerApproxOp_of_ne _ _ _ hu0, hS_eval u]
  have hGN_m : ∀ ε N, Measurable (G_N ε N) := fun ε N ↦ (hGN_eq ε N).symm ▸
    Measurable.ite (measurableSet_singleton u₀) measurable_const measurable_const
  have hGN_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ N (u : BV1D), ‖G_N ε N u - G u‖ ≤ ε := fun ε hε N u ↦ by
    simp only [hG_eq, Pi.zero_apply, sub_zero, hGN_eq ε N]; split_ifs
    · simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, abs_of_pos hε.1] using
        (Real.sqrt_sq hε.1.le).le
    · simpa using hε.1.le
  let yOf (ε : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 2 / ε
  have hset := fun ε N ↦ euler_twoPoint_setup hne hGm (hGN_m ε N) (by simp [hG_eq])
    (by simp [hG_eq]) ε (by rw [hGN_eq ε N]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    (by rw [hGN_eq ε N]; exact ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim) (2 / ε)
  have hqN_ge : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ N,
      q_min ≤ gibbsDensity μ₀ (gaussianMisfitPotential γ (G_N ε N) (yOf ε)) u₀ := fun ε hε N ↦ by
    obtain ⟨-, -, hd, -, -⟩ := hset ε N; dsimp only [μ₀, γ, yOf]; rw [hd]
    have hdiff : (3 / 2 : ℝ) ≤ (2 / ε) ^ 2 / 2 - (2 / ε - ε) ^ 2 / 2 := by
      rw [show (2 / ε) ^ 2 / 2 - (2 / ε - ε) ^ 2 / 2 = 2 - ε ^ 2 / 2 by
        field_simp [hε.1.ne']; ring]
      nlinarith [hε.1, hε.2]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hdiff)) 1)
  have hc₀_le : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ N : ℕ, c₀ ≤ paperHellingerDist
      (gibbsPosterior μ₀ (gaussianMisfitPotential γ (G_N ε N) (yOf ε)))
      (gibbsPosterior μ₀ (gaussianMisfitPotential γ G (yOf ε))) := fun ε hε N ↦ by
    have hsq := Real.sqrt_le_sqrt (hqN_ge ε hε N)
    exact ((mul_le_mul_of_nonneg_left (by linarith) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))).trans (hset ε N).2.2.2.2
  refine ⟨hGm, hGN_m, hGN_bd, ?_, ?_⟩
  · intro ε hε y μ μ_N
    refine ⟨(hset ε 0).1, fun N ↦ (hset ε N).2.1, fun N ↦ ?_, hc₀_le ε hε⟩
    dsimp only [μ_N, μ₀, γ]; rw [(hset ε N).2.2.2.1]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (hqN_ge ε hε N) (by norm_num)))
    dsimp [q_min]; rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
  · rintro ⟨C, hC⟩; obtain ⟨ε, hε, hlt⟩ := exists_small_eps_lt hc₀_pos C
    obtain ⟨N₀, hN₀⟩ := hC ε hε (yOf ε); linarith [hc₀_le ε hε N₀, hN₀ N₀ le_rfl]

end Papers.arxiv_2307_14536
