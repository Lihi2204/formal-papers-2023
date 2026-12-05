module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17223.WindowedPolicy

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Density

/-!
# Repaired Conditional MLE Consistency (`lem:cons`)

This module formalizes the Bhattacharyya peeling bound and the repaired conditional consistency
estimates `lem_cons_repaired_preRand` and `lem_cons_repaired` (`lem:cons`, `paper.tex:664-730`)
for any control policy that explores uniformly at random along a `WindowExploreSet`. All results
hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».lem_cons_repaired_preRand`: conditional MLE error probability given
  `preRandSigma 𝓧 (n - w - 1)` is at most `(|Θ| - 1) * ρ ^ q` for `ν + 2 * w ≤ n`.
* `Papers.«arxiv-2310.17223».lem_cons_repaired`: conditional MLE error probability given
  `obsFiltration 𝓧 (n - w - 2)` is at most `(|Θ| - 1) * ρ ^ q` for `ν + 2 * w ≤ n`.
-/

open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

public section

namespace Papers.arxiv_2310_17223

section Consistency

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

private lemma measurable_uncurry_of_discrete'' {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [DiscreteMeasurableSpace α] {g : α → β → γ} (hg : ∀ a, Measurable (g a)) :
    Measurable (fun q : α × β ↦ g q.1 q.2) := fun s hs ↦ by
  rw [show (fun q : α × β ↦ g q.1 q.2) ⁻¹' s = ⋃ a : α, {a} ×ˢ (g a ⁻¹' s) by ext ⟨a, x⟩; simp]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.of_discrete.prod (hg a hs)

private lemma measurable_comp_discrete_pair'' {Ω α β γ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [DiscreteMeasurableSpace α] {g : α → β → γ} (hg : ∀ a, Measurable (g a))
    {f₁ : Ω → α} {f₂ : Ω → β} (hf₁ : Measurable[mΩ] f₁) (hf₂ : Measurable[mΩ] f₂) :
    Measurable[mΩ] (fun ω ↦ g (f₁ ω) (f₂ ω)) := by
  let _ : MeasurableSpace Ω := mΩ; exact (measurable_uncurry_of_discrete'' hg).comp (hf₁.prodMk hf₂)

/-- The maximal off-diagonal Bhattacharyya coefficient lies in `[0, 1]`. -/
theorem maxBhatCoeff_bounds (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] : 0 ≤ maxBhatCoeff M ∧ maxBhatCoeff M ≤ 1 := by
  obtain ⟨_, _, hne⟩ := exists_pair_ne Θ
  exact ⟨(avgBhatCoeff_nonneg M _ _).trans (avgBhatCoeff_le_maxBhatCoeff M hne), by
    rw [maxBhatCoeff_def]; exact Finset.sup'_le _ _ fun p _ ↦ avgBhatCoeff_le_one M p.1 p.2⟩

private lemma sqrt_div_integrable_and_integral (M : DensityModel lam 𝔸 Θ) (hsupp : M.SupportEquiv)
    (θ ϑ : Θ) (a : 𝔸) :
    Integrable (fun x ↦ Real.sqrt (M.fPost ϑ a x / M.fPost θ a x)) (M.postStepMeasure θ a) ∧
      ∫ x, Real.sqrt (M.fPost ϑ a x / M.fPost θ a x) ∂(M.postStepMeasure θ a) =
        bhatCoeff M θ ϑ a := by
  have hpt (x : 𝓧) : M.fPost θ a x * Real.sqrt (M.fPost ϑ a x / M.fPost θ a x) =
      Real.sqrt (M.fPost θ a x * M.fPost ϑ a x) := by
    by_cases hx : 0 < M.fPost θ a x
    · nth_rw 1 [← Real.sqrt_sq hx.le]
      rw [← Real.sqrt_mul (sq_nonneg _), sq, mul_assoc, mul_div_cancel₀ _ hx.ne']
    · simp [le_antisymm (not_lt.mp hx) (M.fPost_nonneg θ a x)]
  have hf_int (u : Θ) : Integrable (M.fPost u a) lam :=
    ⟨(M.measurable_fPost u a).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (M.fPost_nonneg u a))).mpr (by rw [M.lintegral_fPost]; exact ENNReal.one_lt_top)⟩
  have hsqrt_int : Integrable (fun x ↦ Real.sqrt (M.fPost θ a x * M.fPost ϑ a x)) lam :=
    (((hf_int θ).add (hf_int ϑ)).div_const 2).mono'
      (((M.measurable_fPost θ a).mul (M.measurable_fPost ϑ a)).sqrt.aestronglyMeasurable)
      (ae_of_all lam fun x ↦ by
        have hsq := sq_nonneg (Real.sqrt (M.fPost θ a x) - Real.sqrt (M.fPost ϑ a x))
        rw [sub_sq, mul_assoc 2, Real.sq_sqrt (M.fPost_nonneg θ a x), Real.sq_sqrt
          (M.fPost_nonneg ϑ a x), ← Real.sqrt_mul (M.fPost_nonneg θ a x)] at hsq
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; dsimp only [Pi.add_apply]; linarith)
  have hma := (M.measurable_fPost θ a).aemeasurable (μ := lam)
  have hnn := ae_of_all lam (M.fPost_nonneg θ a)
  rw [DensityModel.postStepMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hma hnn,
    TauCeti.Probability.integral_withDensity_ofReal hma hnn,
    bhatCoeff_eq_integral_lam M hsupp θ ϑ a]
  exact ⟨by simpa only [smul_eq_mul, hpt] using hsqrt_int, by simp_rw [smul_eq_mul, hpt]⟩

private lemma integrable_mul_of_condExp_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {G f : Ω → ℝ}
    (hG_sm : StronglyMeasurable[m₀] G) (hG_nn : ∀ ω, 0 ≤ G ω) (hG_int : Integrable G P)
    (hf_sm : StronglyMeasurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    {C : ℝ} (hC : 0 ≤ C) (hf_ce : P[f | m₀] ≤ᵐ[P] fun _ ↦ C) : Integrable (G * f) P := by
  let G_N (N : ℕ) : Ω → ℝ := fun ω ↦ min (G ω) (N : ℝ)
  have hGN_sm (N : ℕ) : StronglyMeasurable[m₀] (G_N N) :=
    let _ : MeasurableSpace Ω := m₀; (hG_sm.measurable.min measurable_const).stronglyMeasurable
  have hGN_int (N : ℕ) : Integrable (G_N N * f) P :=
    (hf_int.const_mul (N : ℝ)).mono' (((hGN_sm N).mono hm₀).mul hf_sm).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (le_min (hG_nn ω) (by positivity))
          (hf_nn ω))]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hf_nn ω))
  have hint_N (N : ℕ) : ∫ ω, (G_N N * f) ω ∂P ≤ C * ∫ ω, G ω ∂P := by
    have hce_N := condExp_mul_of_stronglyMeasurable_left (hGN_sm N) (hGN_int N) hf_int
    calc ∫ ω, (G_N N * f) ω ∂P = ∫ ω, P[G_N N * f | m₀] ω ∂P := (integral_condExp hm₀).symm
      _ = ∫ ω, (G_N N * P[f | m₀]) ω ∂P := integral_congr_ae hce_N
      _ ≤ ∫ ω, C * G ω ∂P := integral_mono_ae (integrable_condExp.congr hce_N)
          (hG_int.const_mul C) (hf_ce.mono fun ω hω ↦ ((mul_le_mul_of_nonneg_left hω
            (le_min (hG_nn ω) (Nat.cast_nonneg N))).trans
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hC)).trans_eq (mul_comm _ _))
      _ = C * ∫ ω, G ω ∂P := integral_const_mul _ _
  refine ⟨((hG_sm.mono hm₀).mul hf_sm).aestronglyMeasurable, ?_⟩
  change HasFiniteIntegral (fun ω ↦ G ω * f ω) P
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ mul_nonneg (hG_nn ω) (hf_nn ω))]
  let F : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal ((G_N N * f) ω)
  have hF_sup (ω : Ω) : ⨆ N, F N ω = ENNReal.ofReal (G ω * f ω) := le_antisymm
    (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (hf_nn ω))) (let ⟨N, hN⟩ := exists_nat_ge (G ω); le_iSup_of_le N (by simp [F, G_N, hN]))
  calc ∫⁻ ω, ENNReal.ofReal (G ω * f ω) ∂P
      = ⨆ N, ∫⁻ ω, F N ω ∂P := by
        simp_rw [← hF_sup]; exact lintegral_iSup
          (fun N ↦ (((hGN_sm N).mono hm₀).mul hf_sm).measurable.ennreal_ofReal)
          (fun _ _ hN ω ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (min_le_min_left _ (Nat.cast_le.mpr hN)) (hf_nn ω)))
    _ ≤ ENNReal.ofReal (C * ∫ ω, G ω ∂P) := iSup_le fun N ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hGN_int N)
          (ae_of_all P fun ω ↦ mul_nonneg (le_min (hG_nn ω) (by positivity)) (hf_nn ω))]
        exact ENNReal.ofReal_le_ofReal (hint_N N)
    _ < ⊤ := ENNReal.ofReal_lt_top

private noncomputable def bhatFactor [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (θ ϑ : Θ)
    (m : ℕ) (ω : PathSpace 𝓧) : ℝ :=
  Real.sqrt (M.fPost ϑ (A.act m ω) (obs m ω) / M.fPost θ (A.act m ω) (obs m ω))

private noncomputable def bhatProd [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (θ ϑ : Θ)
    (lo hi : ℕ) (ω : PathSpace 𝓧) : ℝ :=
  ∏ m ∈ Finset.Icc lo hi, bhatFactor M A θ ϑ m ω

private lemma measurable_bhatProd_preRand [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] (M : DensityModel lam 𝔸 Θ)
    (A : ControlPolicy 𝓧 𝔸) (θ ϑ : Θ) {lo hi k : ℕ} (hlo : 1 ≤ lo) (hk : hi ≤ k) :
    Measurable[preRandSigma 𝓧 k] (bhatProd M A θ ϑ lo hi) := by
  let _ : MeasurableSpace (PathSpace 𝓧) := preRandSigma 𝓧 k
  refine Finset.measurable_prod (Finset.Icc lo hi) fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  exact measurable_comp_discrete_pair''
    (fun a ↦ ((M.measurable_fPost ϑ a).div (M.measurable_fPost θ a)).sqrt)
    (measurable_act_preRandSigma_of_le A (hlo.trans hm.1) (hm.2.trans hk))
    (measurable_obs_preRandSigma_of_le (hm.2.trans hk) (hlo.trans (hm.1.trans (hm.2.trans hk))))

private lemma peeling_bhatProd [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (A : ControlPolicy 𝓧 𝔸)
    {w ν n : ℕ} (hw : 1 ≤ w) (hν : 1 ≤ ν) (hn : ν + 2 * w ≤ n) {𝒩 : Set ℕ} (θ : Θ)
    (hA_unif : ∀ m ∈ 𝒩, ∃ g : ℝ → 𝔸, Measurable g ∧
      (TauCeti.Probability.uniformMeasure 0 1).map g = uniformOn Set.univ ∧
      ∀ᵐ ω ∂(Ppost M ν θ A), A.act m ω = g (randVar (m - 1) ω))
    {ϑ : Θ} (hne : θ ≠ ϑ) {t : ℕ} (ht : t ≤ w) :
    let P := Ppost M ν θ A
    Integrable (bhatProd M A θ ϑ (n - w) (n - w - 1 + t)) P ∧
      P[bhatProd M A θ ϑ (n - w) (n - w - 1 + t) | preRandSigma 𝓧 (n - w - 1)] ≤ᵐ[P]
        fun _ ↦ maxBhatCoeff M ^ (Set.Ico (n - w) (n - w + t) ∩ 𝒩).ncard := by
  dsimp only; set P : Measure (PathSpace 𝓧) := Ppost M ν θ A
  obtain ⟨hρ_nn, _⟩ := maxBhatCoeff_bounds M
  induction t with
  | zero =>
    rw [show bhatProd M A θ ϑ (n - w) (n - w - 1 + 0) = fun _ ↦ 1 from funext fun _ ↦ by
        rw [bhatProd, Finset.Icc_eq_empty (by omega), Finset.prod_empty],
      add_zero, Set.Ico_self, Set.empty_inter, Set.ncard_empty, pow_zero,
      condExp_const (preRandSigma_le (n - w - 1))]
    exact ⟨integrable_const 1, Eventually.of_forall fun _ ↦ le_rfl⟩
  | succ t ih =>
    obtain ⟨hG_int, hG_ce⟩ := ih (Nat.le_of_succ_le ht)
    let m : ℕ := n - w + t; rw [show n - w - 1 + t = m - 1 by omega] at hG_int hG_ce
    let G := bhatProd M A θ ϑ (n - w) (m - 1); let f := bhatFactor M A θ ϑ m
    rw [show n - w - 1 + (t + 1) = m by omega, show bhatProd M A θ ϑ (n - w) m = G * f from by
      ext ω; rw [Pi.mul_apply, bhatProd, show Finset.Icc (n - w) m = insert m
        (Finset.Icc (n - w) (m - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by rw [Finset.mem_Icc]; omega), mul_comm]; rfl]
    have hG_nn : ∀ ω, 0 ≤ G ω := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hf_nn : ∀ ω, 0 ≤ f ω := fun _ ↦ Real.sqrt_nonneg _
    have hf_sm : StronglyMeasurable f := ((measurable_comp_discrete_pair''
      (fun a ↦ ((M.measurable_fPost ϑ a).div (M.measurable_fPost θ a)).sqrt)
      (A.measurable_act_of_le (by omega) le_rfl) (measurable_obs_of_le le_rfl (by omega))).mono
        ((obsFiltration 𝓧).le m) le_rfl).stronglyMeasurable
    let φ : 𝔸 → 𝓧 → ℝ := fun a x ↦ Real.sqrt (M.fPost ϑ a x / M.fPost θ a x)
    have hφ_meas (a : 𝔸) : Measurable (φ a) :=
      ((M.measurable_fPost ϑ a).div (M.measurable_fPost θ a)).sqrt
    have hφ_int (a : 𝔸) : Integrable (φ a) (M.postStepLaw ν θ (m - 1 + 1) a) := by
      rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact (sqrt_div_integrable_and_integral M hsupp θ ϑ a).1
    have hf_int : Integrable f P := by
      change Integrable (fun ω ↦ φ (A.act m ω) (obs m ω)) P
      simpa only [← Ppost_def, show m - 1 + 1 = m by omega] using
        integrable_step_trajMeasure (M.postStepLaw ν θ) A (m - 1) φ hφ_meas hφ_int
    let m_base := preRandSigma 𝓧 (n - w - 1)
    have hm_base_le : m_base ≤ preRandSigma 𝓧 (m - 1) := by
      by_cases ht0 : t = 0
      · simp [m_base, m, ht0]
      · rw [show preRandSigma 𝓧 (m - 1) = preRandSigma 𝓧 ((m - 2) + 1) by congr 1; omega]
        exact (preRandSigma_le_obsFiltration _).trans (((obsFiltration 𝓧).mono
          (by omega : n - w - 1 ≤ m - 2)).trans (obsFiltration_le_preRandSigma_succ (m - 2)))
    have hstep (m₀ : MeasurableSpace (PathSpace 𝓧)) (hm₀_le : m₀ ≤ MeasurableSpace.pi)
        (hbase_m₀ : m_base ≤ m₀) (hm₀_m : preRandSigma 𝓧 (m - 1) ≤ m₀) {C : ℝ}
        (hC0 : 0 ≤ C) (hf_ce : P[f | m₀] ≤ᵐ[P] fun _ ↦ C) :
        Integrable (G * f) P ∧ P[G * f | m_base] ≤ᵐ[P]
          fun _ ↦ C * maxBhatCoeff M ^ (Set.Ico (n - w) (n - w + t) ∩ 𝒩).ncard := by
      let _ : MeasurableSpace (PathSpace 𝓧) := MeasurableSpace.pi
      have hG_sm : StronglyMeasurable[m₀] G :=
        ((measurable_bhatProd_preRand M A θ ϑ (by omega) (by omega)).mono hm₀_m
          le_rfl).stronglyMeasurable
      have hGf_int := integrable_mul_of_condExp_le hm₀_le hG_sm hG_nn hG_int hf_sm hf_nn hf_int
        hC0 hf_ce
      have hce_m₀ : P[G * f | m₀] ≤ᵐ[P] C • G := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hG_sm hGf_int hf_int, hf_ce]
          with ω h1 h2
        rw [h1, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_left h2 (hG_nn ω)).trans_eq (mul_comm _ _)
      refine ⟨hGf_int, ?_⟩
      filter_upwards [(condExp_condExp_of_le (μ := P) (f := G * f) hbase_m₀ hm₀_le).symm,
        condExp_mono integrable_condExp (hG_int.smul C) hce_m₀ (m := m_base),
        condExp_smul C G m_base (μ := P), hG_ce] with ω ht1 hm1 hs1 hg1
      rw [ht1]; refine hm1.trans (hs1.le.trans ?_)
      rw [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left hg1 hC0
    have hIco_ins : Set.Ico (n - w) (n - w + (t + 1)) = insert m (Set.Ico (n - w) (n - w + t)) := by
      ext j; simp only [Set.mem_Ico, Set.mem_insert_iff, m]; omega
    by_cases hm𝒩 : m ∈ 𝒩
    · obtain ⟨g, hg_meas, hg_unif, hg_ae⟩ := hA_unif m hm𝒩
      have hce_unif := condExp_step_eq_uniform_of_law (M.postStepLaw ν θ) A (m - 1) le_rfl g
        hg_meas hg_unif (by simpa only [← Ppost_def, show m - 1 + 1 = m by omega] using hg_ae)
        φ hφ_meas hφ_int
      rw [← Ppost_def, show m - 1 + 1 = m by omega] at hce_unif
      have hf_ce : P[f | preRandSigma 𝓧 (m - 1)] ≤ᵐ[P] fun _ ↦ maxBhatCoeff M := by
        filter_upwards [hce_unif] with ω hω
        rw [show f = fun ω' ↦ φ (A.act m ω') (obs m ω') from rfl, hω]
        simp only [DensityModel.postStepLaw_apply, show ¬ (m < ν) by omega, ↓reduceIte, φ]
        simp_rw [(sqrt_div_integrable_and_integral M hsupp θ ϑ _).2]
        rw [← avgBhatCoeff_def]; exact avgBhatCoeff_le_maxBhatCoeff M hne
      obtain ⟨hGf_int, hGf_ce⟩ := hstep (preRandSigma 𝓧 (m - 1)) (preRandSigma_le _) hm_base_le
        le_rfl hρ_nn hf_ce
      have hcard : (Set.Ico (n - w) (n - w + (t + 1)) ∩ 𝒩).ncard =
          (Set.Ico (n - w) (n - w + t) ∩ 𝒩).ncard + 1 := by
        rw [hIco_ins, Set.insert_inter_of_mem hm𝒩]
        exact Set.ncard_insert_of_notMem (by simp [Set.mem_Ico, m])
          ((Set.finite_Ico _ _).inter_of_left 𝒩)
      exact ⟨hGf_int, hGf_ce.trans (Eventually.of_forall fun _ ↦ by rw [hcard, pow_succ'])⟩
    · have hce_obs := condExp_obsFiltration_step_trajMeasure (M.postStepLaw ν θ) A
        (by omega : 1 ≤ m - 1) φ hφ_meas hφ_int
      rw [← Ppost_def, show m - 1 + 1 = m by omega] at hce_obs
      have hf_ce : P[f | obsFiltration 𝓧 (m - 1)] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hce_obs] with ω hω
        rw [show f = fun ω' ↦ φ (A.act m ω') (obs m ω') from rfl, hω]
        simp only [DensityModel.postStepLaw_apply, show ¬ (m < ν) by omega, ↓reduceIte, φ]
        rw [(sqrt_div_integrable_and_integral M hsupp θ ϑ _).2]; exact bhatCoeff_le_one M θ ϑ _
      obtain ⟨hGf_int, hGf_ce⟩ := hstep (obsFiltration 𝓧 (m - 1)) ((obsFiltration 𝓧).le _)
        (hm_base_le.trans (preRandSigma_le_obsFiltration _)) (preRandSigma_le_obsFiltration _)
        zero_le_one hf_ce
      exact ⟨hGf_int, hGf_ce.trans (Eventually.of_forall fun _ ↦ by
        rw [hIco_ins, Set.insert_inter_of_notMem hm𝒩, one_mul])⟩

private lemma sqrt_prod_div {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    Real.sqrt (∏ i ∈ s, (f i / g i)) = ∏ i ∈ s, Real.sqrt (f i / g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.sqrt_mul (div_nonneg
      (hf i (Finset.mem_insert_self _ _)) (hg i (Finset.mem_insert_self _ _))),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))]

/-- **Repaired Lemma 3 (pre-randomization form, `lem:cons`, `paper.tex:664-730`)**: for `1 ≤ w`,
`1 ≤ ν`, and `ν + 2 * w ≤ n`, if `A` samples uniformly at `𝒩` (`WindowExploreSet w q 𝒩`), then
the conditional MLE error probability given `preRandSigma 𝓧 (n - w - 1)` is at most
`(|Θ| - 1) * ρ ^ q`. -/
theorem lem_cons_repaired_preRand [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (A : ControlPolicy 𝓧 𝔸)
    {w q ν n : ℕ} (hw : 1 ≤ w) (hν : 1 ≤ ν) (hn : ν + 2 * w ≤ n)
    {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩) (θ : Θ)
    (hA_unif : ∀ m ∈ 𝒩, ∃ g : ℝ → 𝔸, Measurable g ∧
      (TauCeti.Probability.uniformMeasure 0 1).map g = uniformOn Set.univ ∧
      ∀ᵐ ω ∂(Ppost M ν θ A), A.act m ω = g (randVar (m - 1) ω)) :
    (Ppost M ν θ A)[{ω | mleθ M A w n ω ≠ θ}.indicator (fun _ ↦ (1 : ℝ)) |
        preRandSigma 𝓧 (n - w - 1)] ≤ᵐ[Ppost M ν θ A]
      fun _ ↦ ((Fintype.card Θ : ℝ) - 1) * maxBhatCoeff M ^ q := by
  classical
  set P : Measure (PathSpace 𝓧) := Ppost M ν θ A
  let E : Set (PathSpace 𝓧) := {ω | mleθ M A w n ω ≠ θ}
  have hae_pos_all : ∀ᵐ ω ∂P, ∀ ϑ : Θ, ∀ m ∈ Finset.Icc (n - w) (n - 1),
      0 < M.fPost ϑ (A.act m ω) (obs m ω) := ae_all_iff.mpr fun ϑ ↦
    (ae_ball_iff (Finset.countable_toSet (Finset.Icc (n - w) (n - 1)))).mpr fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      simpa only [← Ppost_def] using ae_pos_step_trajMeasure (M.postStepLaw ν θ) A
        (fun _ ↦ M.fPost ϑ) (fun _ a ↦ M.measurable_fPost ϑ a) (fun k a ↦ by
          by_cases hk : k < ν
          · simp only [DensityModel.postStepLaw_apply, hk, ↓reduceIte]
            exact (M.ae_pos_preStepMeasure a).mono fun x hx ↦
              (M.supportEquiv_iff.mp hsupp ϑ a x).mp hx
          · simp only [DensityModel.postStepLaw_apply, hk, ↓reduceIte]
            exact M.postStepMeasure_ac_postStepMeasure hsupp θ ϑ a
              (M.ae_pos_postStepMeasure ϑ a)) (n := m) (by omega)
  have hdom : E.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[P]
      ∑ ϑ ∈ Finset.univ.erase θ, bhatProd M A θ ϑ (n - w) (n - 1) := by
    filter_upwards [hae_pos_all] with ω hpos; rw [Finset.sum_apply]
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem]; let ϑ := mleθ M A w n ω; let s := Finset.Icc (n - w) (n - 1)
      have hpθ : 0 < ∏ m ∈ s, M.fPost θ (A.act m ω) (obs m ω) := Finset.prod_pos (hpos θ)
      have hlog : Real.log (∏ m ∈ s, M.fPost θ (A.act m ω) (obs m ω)) ≤
          Real.log (∏ m ∈ s, M.fPost ϑ (A.act m ω) (obs m ω)) := by
        rw [Real.log_prod fun m hm ↦ (hpos θ m hm).ne',
          Real.log_prod fun m hm ↦ (hpos ϑ m hm).ne',
          ← windowLogLik_apply M A w n ω θ, ← windowLogLik_apply M A w n ω ϑ]
        exact windowLogLik_le_mleθ M A w n ω θ
      have h1_le_div : 1 ≤ ∏ m ∈ s, (M.fPost ϑ (A.act m ω) (obs m ω) /
          M.fPost θ (A.act m ω) (obs m ω)) := by
        rw [Finset.prod_div_distrib]
        exact (one_le_div hpθ).mpr ((Real.log_le_log_iff hpθ (Finset.prod_pos (hpos ϑ))).mp hlog)
      exact ((Real.sqrt_one ▸ Real.sqrt_le_sqrt h1_le_div).trans_eq (sqrt_prod_div s
        (fun m _ ↦ M.fPost_nonneg _ _ _) (fun m _ ↦ M.fPost_nonneg _ _ _))).trans
        (Finset.single_le_sum (f := fun u ↦ bhatProd M A θ u (n - w) (n - 1) ω)
          (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
          (Finset.mem_erase.mpr ⟨hmem, Finset.mem_univ _⟩))
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hpeel (ϑ : Θ) (hϑ : ϑ ∈ Finset.univ.erase θ) :=
    peeling_bhatProd hsupp A hw hν hn θ hA_unif (Finset.mem_erase.mp hϑ).1.symm (t := w) le_rfl
  have hn_eq : n - w - 1 + w = n - 1 := by omega
  obtain ⟨hρ_nn, hρ_le⟩ := maxBhatCoeff_bounds M
  have hpow_le : maxBhatCoeff M ^ (Set.Ico (n - w) (n - w + w) ∩ 𝒩).ncard ≤ maxBhatCoeff M ^ q :=
    pow_le_pow_of_le_one hρ_nn hρ_le (h𝒩.le_ncard_Ico (by omega))
  have hae_peel : ∀ᵐ ω ∂P, ∀ ϑ ∈ Finset.univ.erase θ,
      P[bhatProd M A θ ϑ (n - w) (n - 1) | preRandSigma 𝓧 (n - w - 1)] ω ≤ maxBhatCoeff M ^ q :=
    (ae_ball_iff (Finset.countable_toSet (Finset.univ.erase θ))).mpr fun ϑ hϑ ↦
      (hn_eq ▸ (hpeel ϑ (Finset.mem_coe.mp hϑ)).2).mono fun _ hω ↦ hω.trans hpow_le
  filter_upwards [condExp_mono ((integrable_const 1).indicator
      (preRandSigma_le (n - 1) _ (measurableSet_mleθ_eq_preRandSigma M A (by omega) θ)).compl)
    (integrable_finsetSum' _ fun ϑ hϑ ↦ hn_eq ▸ (hpeel ϑ hϑ).1) hdom
    (m := preRandSigma 𝓧 (n - w - 1)), condExp_finsetSum (s := Finset.univ.erase θ) (μ := P)
    (fun ϑ hϑ ↦ hn_eq ▸ (hpeel ϑ hϑ).1) (preRandSigma 𝓧 (n - w - 1)), hae_peel] with ω hm hs hp
  rw [Finset.sum_apply] at hs
  refine hm.trans (hs.le.trans ((Finset.sum_le_sum fun ϑ hϑ ↦ hp ϑ hϑ).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ θ), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]

/-- **Repaired Lemma 3 (observation-filtration form, `lem:cons`, `paper.tex:664-730`)**:
conditioning on `obsFiltration 𝓧 (n - w - 2)` gives the same conditional MLE error bound
`(|Θ| - 1) * ρ ^ q` for `1 ≤ w`, `1 ≤ ν`, and `ν + 2 * w ≤ n`. -/
theorem lem_cons_repaired [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (A : ControlPolicy 𝓧 𝔸)
    {w q ν n : ℕ} (hw : 1 ≤ w) (hν : 1 ≤ ν) (hn : ν + 2 * w ≤ n)
    {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩) (θ : Θ)
    (hA_unif : ∀ m ∈ 𝒩, ∃ g : ℝ → 𝔸, Measurable g ∧
      (TauCeti.Probability.uniformMeasure 0 1).map g = uniformOn Set.univ ∧
      ∀ᵐ ω ∂(Ppost M ν θ A), A.act m ω = g (randVar (m - 1) ω)) :
    (Ppost M ν θ A)[{ω | mleθ M A w n ω ≠ θ}.indicator (fun _ ↦ (1 : ℝ)) |
        obsFiltration 𝓧 (n - w - 2)] ≤ᵐ[Ppost M ν θ A]
      fun _ ↦ ((Fintype.card Θ : ℝ) - 1) * maxBhatCoeff M ^ q := by
  have hm_le : obsFiltration 𝓧 (n - w - 2) ≤ preRandSigma 𝓧 (n - w - 1) := by
    rw [show n - w - 1 = (n - w - 2) + 1 by omega]; exact obsFiltration_le_preRandSigma_succ _
  have hmono := condExp_mono integrable_condExp (integrable_const _)
    (lem_cons_repaired_preRand hsupp A hw hν hn h𝒩 θ hA_unif) (m := obsFiltration 𝓧 (n - w - 2))
  rw [condExp_const ((obsFiltration 𝓧).le (n - w - 2))] at hmono
  exact (condExp_condExp_of_le hm_le (preRandSigma_le (n - w - 1))).symm.trans_le hmono

end Consistency

end Papers.arxiv_2310_17223
