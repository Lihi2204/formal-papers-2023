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

public import Papers.arxiv_2311_00218.Convergence

import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Limit Properties of Truncations and Fluxes as `p → 1⁺`

Section 4 Steps 1–3 (`arXiv:2311.00218v1`, `main.tex:662–863`): good level sets
(`exists_good_level_ge`), `T_k(u) ∈ W_0^{s,1}(Ω)` (`step_1_trunc_memWspZero`),
`‖Z_k‖_{L^∞(E × E)} ≤ 1` (`step_2_truncFlux_eLpNorm_le_one`), and
`Z(x, y) (u(x) - u(y)) = |u(x) - u(y)|` a.e. on `{u < k}` (`step_3_truncFlux_sign_eq`),
formalized under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_00218

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Good Level Sets and Shared Helpers -/

/-- For any bounded domain `Ω ⊆ E`, measurable `u : E → EReal`, and threshold `k₀ : ℝ`, there
exists `k ≥ k₀` whose level set `{x ∈ Ω | u x = k}` has Lebesgue measure zero. -/
theorem exists_good_level_ge {Ω : Set E} (hb : Bornology.IsBounded Ω) {u : E → EReal}
    (hu : Measurable u) (k₀ : ℝ) :
    ∃ k : ℝ, k₀ ≤ k ∧ volume {x ∈ Ω | u x = (k : EReal)} = 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hcount : {k : ℝ | volume {x ∈ Ω | u x = (k : EReal)} ≠ 0}.Countable :=
    ((Measure.countable_meas_level_set_pos (μ := volume.restrict Ω) hu).preimage
      EReal.coe_injective).mono fun k hk ↦ by
      change 0 < volume.restrict Ω (u ⁻¹' {(k : EReal)})
      rw [Measure.restrict_apply (hu (MeasurableSet.singleton _)), inter_comm]
      exact pos_iff_ne_zero.mpr hk
  by_contra hnone; push Not at hnone
  exact ENNReal.top_ne_zero (Real.volume_Ici.symm.trans
    (measure_mono_null (fun _ hk ↦ hnone _ hk) (hcount.measure_zero volume)))

private lemma ae_ne_prod_volume [Nontrivial E] :
    ∀ᵐ z : E × E ∂(volume.prod volume), z.1 ≠ z.2 := by
  rw [ae_iff, show {z : E × E | ¬z.1 ≠ z.2} = diagonal E by ext z; simp [diagonal],
    Measure.prod_apply isClosed_diagonal.measurableSet]
  simp [show ∀ x : E, volume (Prod.mk x ⁻¹' diagonal E) = 0 from fun x ↦ by
    rw [show Prod.mk x ⁻¹' diagonal E = {x} by ext; simp [diagonal, eq_comm], measure_singleton]]

private lemma volume_compl_interactionNbr_ne_zero [Nontrivial E] {Ω : Set E}
    (hb : Bornology.IsBounded Ω) : volume (interactionNbr Ω)ᶜ ≠ 0 := by
  obtain ⟨R, hR⟩ := (isBounded_interactionNbr hb).subset_ball (0 : E)
  obtain ⟨e, he⟩ := exists_ne (0 : E); set y₀ : E := ((max R 1 + 1) / ‖e‖) • e
  have hny : ‖y₀‖ = max R 1 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
  have hsub : ball y₀ 1 ⊆ (interactionNbr Ω)ᶜ := fun y hy hmem ↦ by
    linarith [mem_ball_zero_iff.mp (hR hmem), mem_ball_iff_norm.mp hy, le_max_left R 1,
      show ‖y₀‖ ≤ ‖y‖ + ‖y - y₀‖ by simpa [norm_sub_rev] using norm_add_le y (y₀ - y)]
  exact fun h0 ↦ isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one)
    (measure_mono_null hsub h0)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_exp_bounds [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {p : ℕ → ℝ}
    (hp1 : ∀ j, 1 < p j) (hsp : ∀ j, s * p j < (Module.finrank ℝ E : ℝ))
    (hp_lim : Tendsto p atTop (𝓝 1)) :
    ∃ (q₀ : ℝ) (pr' : ℝ≥0∞) (p₀ : ℝ), 1 < q₀ ∧
      q₀ < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) ∧
      (ENNReal.ofReal q₀).HolderConjugate pr' ∧ pr' ≠ ∞ ∧
      1 < p₀ ∧ s * p₀ < (Module.finrank ℝ E : ℝ) ∧ ∀ j, p j ∈ Set.Ioc 1 p₀ := by
  set N : ℕ := Module.finrank ℝ E; set L : ℝ := (1 + (N : ℝ) / s) / 2
  have hsN : s < (N : ℝ) := hs1.trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))
  have hL1 : 1 < L := by dsimp only [L]; linarith [(one_lt_div hs0).mpr hsN]
  have hsL : s * L < (N : ℝ) := by
    rw [show s * L = (s + (N : ℝ)) / 2 by dsimp only [L]; field_simp [hs0.ne']]; linarith
  obtain ⟨N₀, hN₀⟩ := (hp_lim.eventually (Iio_mem_nhds hL1)).exists_forall_of_atTop
  set S_p : Finset ℝ := insert L ((Finset.range N₀).image p)
  set p₀ : ℝ := S_p.max' (Finset.insert_nonempty _ _)
  have hLp₀ : L ≤ p₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hqMax : 1 < (N : ℝ) / ((N : ℝ) - s) := (one_lt_div (sub_pos.mpr hsN)).mpr (by linarith)
  set q₀ : ℝ := (1 + (N : ℝ) / ((N : ℝ) - s)) / 2
  have hpr1 : 1 < ENNReal.ofReal q₀ := ENNReal.one_lt_ofReal.mpr (by dsimp only [q₀]; linarith)
  have hconj := ENNReal.HolderConjugate.conjExponent hpr1.le
  refine ⟨q₀, ENNReal.conjExponent (ENNReal.ofReal q₀), p₀, by dsimp only [q₀]; linarith,
    by dsimp only [q₀]; linarith, hconj, ?_, hL1.trans_le hLp₀, ?_, fun n ↦ ⟨hp1 n,
      (lt_or_ge n N₀).elim (fun hn ↦ Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))))
        fun hn ↦ (hN₀ n hn).le.trans hLp₀⟩⟩
  · rw [hconj.conj_eq]; exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hpr1).ne'⟩
  · rcases Finset.mem_insert.mp (S_p.max'_mem (Finset.insert_nonempty _ _)) with h | h
    · rw [show p₀ = L from h]; exact hsL
    · rcases Finset.mem_image.mp h with ⟨n, _, hn⟩; rw [show p₀ = p n from hn.symm]; exact hsp n

private lemma lintegral_gagliardo_eq (r s : ℝ) {w : E → ℝ} (hw : Measurable w) :
    ∫⁻ z : E × E, ‖w z.1 - w z.2‖ₑ ^ r /
        ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + r * s) ∂(volume.prod volume) =
      gagliardoEnergy r s Set.univ w := by
  rw [gagliardoEnergy_def, Measure.restrict_univ]
  exact lintegral_prod _ ((((hw.comp measurable_fst).sub (hw.comp measurable_snd)).eNorm.pow_const
    r).div ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const _)).aemeasurable

private lemma gagliardoEnergy_symmTrunc_le [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    (hs1 : s < 1) {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f u v : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) (hv : u =ᵐ[volume] v) {k : ℝ} (hk : 0 < k) :
    gagliardoEnergy p s Set.univ (fun x ↦ PDE.symmTrunc k (v x)) ≤
      ENNReal.ofReal (k * ∫ x in Ω, f x ∂volume) := by
  have hv' : (fun x ↦ PDE.symmTrunc k (v x)) =ᵐ[volume.restrict Set.univ]
      fun x ↦ PDE.symmTrunc k (u x) := by
    rw [Measure.restrict_univ]; exact hv.symm.mono fun _ hx ↦ congrArg _ hx
  rw [gagliardoEnergy_congr_ae hv']
  have hsemi := lem_2_4_symmTrunc_energy hp hs0 hs1 hΩ hb hf hf_nn hu hk
  rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel (zero_lt_one.trans hp).ne', Real.rpow_one] at hsemi
  rw [← ENNReal.ofReal_toReal (hu.memWspZero_symmTrunc hk).memWsp_univ.gagliardoEnergy_ne_top]
  exact ENNReal.ofReal_le_ofReal hsemi

private lemma memLp_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {r : ℝ≥0∞} {f : α → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) : MemLp f r ν :=
  (memLp_top_of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using hM x)).mono_exponent le_top

private lemma weak_mul_bdd_tendsto {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {q q' : ℝ≥0∞} [q.HolderConjugate q'] (hq't : q' ≠ ∞)
    {g : ℕ → α → ℝ} {gLim : α → ℝ} {h : ℕ → α → ℝ} {hLim : α → ℝ} {B : ℝ} (M : ℝ)
    (hg_mem : ∀ j, MemLp (g j) q ν) (hg_bd : ∀ j, eLpNorm (g j) q ν ≤ ENNReal.ofReal B)
    (hh_m : ∀ j, Measurable (h j)) (hhLim_m : Measurable hLim)
    (hh_bd : ∀ j x, |h j x| ≤ M) (hhLim_bd : ∀ x, |hLim x| ≤ M)
    (hh_ae : ∀ᵐ x ∂ν, Tendsto (fun j ↦ h j x) atTop (𝓝 (hLim x)))
    (hw_tend : Tendsto (fun j ↦ ∫ x, g j x * hLim x ∂ν) atTop (𝓝 (∫ x, gLim x * hLim x ∂ν))) :
    Tendsto (fun j ↦ ∫ x, g j x * h j x ∂ν) atTop (𝓝 (∫ x, gLim x * hLim x ∂ν)) :=
  weak_mul_strong_tendsto hg_mem ⟨B, hg_bd⟩ (fun j ↦ memLp_of_abs_le (hh_m j) M (hh_bd j))
    (memLp_of_abs_le hhLim_m M hhLim_bd) (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hq't
      (Eventually.of_forall fun j ↦ (hh_m j).aestronglyMeasurable) (memLp_const (2 * M)) (C := 1)
      (Eventually.of_forall fun j ↦ Eventually.of_forall fun x ↦ by
        simp only [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans
          (by linarith [hh_bd j x, hhLim_bd x, le_abs_self (2 * M)]))) hh_ae) hw_tend

private lemma tendsto_rpow_sub_one_mul {p : ℕ → ℝ} (hp_lim : Tendsto p atTop (𝓝 1)) {a c : ℝ}
    (ha : 0 < a) : Tendsto (fun j ↦ a ^ (p j - 1) * c) atTop (𝓝 c) := by
  simpa [sub_self, Real.rpow_zero, one_mul] using ((tendsto_const_nhds (x := a)).rpow
    (hp_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))) (Or.inl ha.ne')).mul
    (tendsto_const_nhds (x := c))

private lemma ae_abs_le_one_of_weak_ind {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {q₀ : ℝ} {pr' : ℝ≥0∞} [(ENNReal.ofReal q₀).HolderConjugate pr']
    (hpr'_top : pr' ≠ ∞) {g : ℕ → α → ℝ} {Zloc : α → ℝ} {B : ℝ} {S : ℕ → Set α} {Slim : Set α}
    (hZ_m : Measurable Zloc) (hS_m : ∀ j, MeasurableSet (S j)) (hSlim_m : MeasurableSet Slim)
    (hg_mem : ∀ j, MemLp (g j) (ENNReal.ofReal q₀) ν)
    (hg_bd : ∀ j, eLpNorm (g j) (ENNReal.ofReal q₀) ν ≤ ENNReal.ofReal B)
    (hS_ae : ∀ᵐ x ∂ν, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ Slim)
    (hpair : ∀ {ψ : α → ℝ}, MemLp ψ pr' ν →
      Tendsto (fun j ↦ ∫ x, g j x * ψ x ∂ν) atTop (𝓝 (∫ x, Zloc x * ψ x ∂ν)))
    (hlim_bd : ∀ ψ : α → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
      Tendsto (fun j ↦ ∫ x, g j x * (S j).indicator ψ x ∂ν) atTop
        (𝓝 (∫ x, Slim.indicator Zloc x * ψ x ∂ν)) →
      |∫ x, Slim.indicator Zloc x * ψ x ∂ν| ≤ ∫ x, |ψ x| ∂ν) :
    ∀ᵐ x ∂ν, |Slim.indicator Zloc x| ≤ 1 := by
  classical
  let gLim := Slim.indicator Zloc; have hgLim_m : Measurable gLim := hZ_m.indicator hSlim_m
  rw [ae_iff, show {x : α | ¬|gLim x| ≤ 1} = ⋃ n : ℕ, ⋃ M : ℕ,
      {x : α | 1 + 1 / ((n : ℝ) + 1) < |gLim x| ∧ |gLim x| ≤ (M : ℝ)} by
    ext x; simp only [mem_ofPred_eq, not_le, mem_iUnion]
    exact ⟨fun h ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        let ⟨M, hM⟩ := exists_nat_ge |gLim x|; ⟨n, M, by linarith, hM⟩,
      fun ⟨n, _, hn, _⟩ ↦ lt_trans (lt_add_of_pos_right 1 (by positivity)) hn⟩]
  refine measure_iUnion_null fun n ↦ measure_iUnion_null fun M ↦ ?_
  set ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
  set T : Set α := {x : α | 1 + ε < |gLim x| ∧ |gLim x| ≤ (M : ℝ)}
  have hT : MeasurableSet T := (measurableSet_lt measurable_const (continuous_abs.measurable.comp
    hgLim_m)).inter (measurableSet_le (continuous_abs.measurable.comp hgLim_m) measurable_const)
  let ψ : α → ℝ := T.indicator fun x ↦ if 0 ≤ gLim x then (1 : ℝ) else -1
  have hψ_m : Measurable ψ := (Measurable.ite (measurableSet_le measurable_const hgLim_m)
    measurable_const measurable_const).indicator hT
  have hψ_abs (x : α) : |ψ x| = T.indicator (fun _ ↦ (1 : ℝ)) x := by
    dsimp only [ψ]; by_cases hx : x ∈ T <;> simp [hx]; split_ifs <;> norm_num
  have hψ_bd (x : α) : |ψ x| ≤ 1 := by rw [hψ_abs x]; by_cases hx : x ∈ T <;> simp [hx]
  have hlow : (1 + ε) * ν.real T ≤ ∫ x, gLim x * ψ x ∂ν := by
    rw [show (fun x ↦ gLim x * ψ x) = T.indicator (fun x ↦ |gLim x|) from funext fun x ↦ by
        dsimp only [ψ]; by_cases hx : x ∈ T
        · rw [indicator_of_mem hx, indicator_of_mem hx]; split_ifs with hs
          · simp [abs_of_nonneg hs]
          · simp [abs_of_neg (lt_of_not_ge hs)]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero],
      show (1 + ε) * ν.real T = ∫ x, T.indicator (fun _ ↦ 1 + ε) x ∂ν by
        rw [integral_indicator_const _ hT, smul_eq_mul, mul_comm]]
    refine integral_mono ((integrable_const (1 + ε)).indicator hT) ((memLp_of_abs_le (ν := ν)
      (r := 1) ((continuous_abs.measurable.comp hgLim_m).indicator hT) (M : ℝ) fun x ↦ by
        by_cases hx : x ∈ T
        · rw [indicator_of_mem hx]; simpa only [Function.comp_apply, abs_abs] using hx.2
        · rw [indicator_of_notMem hx, abs_zero]; exact Nat.cast_nonneg M).integrable le_rfl)
      fun x ↦ by by_cases hx : x ∈ T <;> simp [hx, fun h : x ∈ T ↦ h.1.le]
  let ψS : α → ℝ := Slim.indicator ψ
  have hψS_bd x : |ψS x| ≤ 1 := by by_cases h : x ∈ Slim <;> simp [ψS, h, hψ_bd x]
  have hup : |∫ x, gLim x * ψ x ∂ν| ≤ ν.real T := by
    refine (hlim_bd ψ hψ_m hψ_bd ?_).trans_eq <| by
      simp_rw [hψ_abs]; rw [integral_indicator_const _ hT, smul_eq_mul, mul_one]
    rw [show (fun x ↦ gLim x * ψ x) = fun x ↦ Zloc x * ψS x from funext fun x ↦ by
      dsimp only [gLim, ψS]; by_cases h : x ∈ Slim <;> simp [h]]
    exact weak_mul_bdd_tendsto (q := ENNReal.ofReal q₀) (q' := pr') hpr'_top 1 hg_mem hg_bd
      (fun j ↦ hψ_m.indicator (hS_m j)) (hψ_m.indicator hSlim_m)
      (fun j x ↦ by by_cases h : x ∈ S j <;> simp [h, hψ_bd x]) hψS_bd
      (hS_ae.mono fun x hx ↦ tendsto_const_nhds.congr' (hx.mono fun j hj ↦ by
        by_cases h : x ∈ Slim <;> simp [ψS, h, hj.mpr, (not_iff_not.mpr hj).mpr]))
      (hpair (memLp_of_abs_le (r := pr') (hψ_m.indicator hSlim_m) 1 hψS_bd))
  have h0 : ν.real T = 0 :=
    le_antisymm (by nlinarith [hlow.trans ((le_abs_self _).trans hup)]) measureReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top ν T)

private lemma eventually_abs_lt_iff_of_tendsto {a : ℕ → ℝ} {w : EReal} {k' : ℝ} (hk' : 0 < k')
    (hw0 : 0 ≤ w) (hne : w ≠ (k' : EReal)) (ht : Tendsto (fun j ↦ (a j : EReal)) atTop (𝓝 w)) :
    ∀ᶠ j in atTop, |a j| < k' ↔ w < (k' : EReal) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [ht.eventually (Ioo_mem_nhds
      ((EReal.coe_lt_coe_iff.mpr (show (-k' : ℝ) < 0 by linarith)).trans_le hw0) hlt)]
      with j ⟨hj1, hj2⟩
    simpa [hlt, abs_lt] using ⟨EReal.coe_lt_coe_iff.mp hj1, EReal.coe_lt_coe_iff.mp hj2⟩
  · filter_upwards [ht.eventually (Ioi_mem_nhds hgt)] with j hj
    simp [not_lt_of_gt hgt, not_lt.mpr ((EReal.coe_lt_coe_iff.mp hj).le.trans (le_abs_self _))]

private lemma symmTrunc_rpow_le_powerFlux_mul {p k : ℝ} (hp : 1 < p) (a b : ℝ) :
    |PDE.symmTrunc k a - PDE.symmTrunc k b| ^ p ≤
      powerFlux p (a - b) * (PDE.symmTrunc k a - PDE.symmTrunc k b) := by
  wlog hab : b ≤ a generalizing a b
  · have h := this b a (le_of_not_ge hab)
    rwa [abs_sub_comm, ← neg_sub a b, powerFlux_neg, ← neg_sub (PDE.symmTrunc k a),
      neg_mul_neg] at h
  have hnn : 0 ≤ PDE.symmTrunc k a - PDE.symmTrunc k b :=
    sub_nonneg.mpr (PDE.symmTrunc_mono k hab)
  have hlip : PDE.symmTrunc k a - PDE.symmTrunc k b ≤ a - b := by
    simp only [PDE.symmTrunc_def, max_def, min_def]; split_ifs <;> linarith
  have hpow : |PDE.symmTrunc k a - PDE.symmTrunc k b| ^ p =
      (PDE.symmTrunc k a - PDE.symmTrunc k b) ^ (p - 1) *
        (PDE.symmTrunc k a - PDE.symmTrunc k b) := by
    rw [abs_of_nonneg hnn]; rcases hnn.eq_or_lt with heq | hpos
    · simp [← heq, Real.zero_rpow (zero_lt_one.trans hp).ne']
    · rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  rw [hpow, powerFlux_of_nonneg hp (sub_nonneg.mpr hab)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnn hlip (sub_pos.mpr hp).le) hnn

private lemma ae_mul_eq_abs_of_weak_fatou {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {q₀ : ℝ} {pr' : ℝ≥0∞} [(ENNReal.ofReal q₀).HolderConjugate pr']
    (hpr'_top : pr' ≠ ∞) {g : ℕ → α → ℝ} {Zloc : α → ℝ} {B : ℝ} (M : ℝ) (hM : 0 ≤ M)
    {S : Set α} (hS_m : MeasurableSet S) {φ : ℕ → α → ℝ} {φlim : α → ℝ} {F : ℕ → α → ℝ}
    (hZ_m : Measurable Zloc) (hg_mem : ∀ j, MemLp (g j) (ENNReal.ofReal q₀) ν)
    (hg_bd : ∀ j, eLpNorm (g j) (ENNReal.ofReal q₀) ν ≤ ENNReal.ofReal B)
    (hφ_m : ∀ j, Measurable (φ j)) (hφlim_m : Measurable φlim)
    (hφ_bd : ∀ j x, |φ j x| ≤ M) (hφlim_bd : ∀ x, |φlim x| ≤ M)
    (hφ_ae : ∀ᵐ x ∂ν, Tendsto (fun j ↦ φ j x) atTop (𝓝 (φlim x)))
    (hZ_bd : ∀ᵐ x ∂ν, x ∈ S → |Zloc x| ≤ 1) (hF_m : ∀ j, Measurable (F j))
    (hF_nn : ∀ j x, 0 ≤ F j x)
    (hF_tend : ∀ᵐ x ∂ν, x ∈ S →
      Tendsto (fun j ↦ ENNReal.ofReal (F j x)) atTop (𝓝 (ENNReal.ofReal |φlim x|)))
    (hF_le : ∀ j, ∀ᵐ x ∂ν, x ∈ S → F j x ≤ g j x * φ j x)
    (hpair : ∀ {ψ : α → ℝ}, MemLp ψ pr' ν →
      Tendsto (fun j ↦ ∫ x, g j x * ψ x ∂ν) atTop (𝓝 (∫ x, Zloc x * ψ x ∂ν))) :
    ∀ᵐ x ∂ν, x ∈ S → Zloc x * φlim x = |φlim x| := by
  let ψj : ℕ → α → ℝ := fun j ↦ S.indicator (φ j)
  let ψlim : α → ℝ := S.indicator φlim; let Fs : ℕ → α → ℝ := fun j ↦ S.indicator (F j)
  have hψj_bd j x : |ψj j x| ≤ M := by by_cases h : x ∈ S <;> simp [ψj, h, hM, hφ_bd j x]
  have hψlim_bd x : |ψlim x| ≤ M := by by_cases h : x ∈ S <;> simp [ψlim, h, hM, hφlim_bd x]
  have hrhs_tend : Tendsto (fun j ↦ ∫ x, g j x * ψj j x ∂ν) atTop (𝓝 (∫ x, Zloc x * ψlim x ∂ν)) :=
    weak_mul_bdd_tendsto (q := ENNReal.ofReal q₀) (q' := pr') hpr'_top M hg_mem hg_bd
      (fun j ↦ (hφ_m j).indicator hS_m) (hφlim_m.indicator hS_m) hψj_bd hψlim_bd
      (hφ_ae.mono fun x hx ↦ by dsimp only [ψj, ψlim]; by_cases h : x ∈ S <;> simp [h, hx])
      (hpair (memLp_of_abs_le (r := pr') (hφlim_m.indicator hS_m) M hψlim_bd))
  have hfatou : ∫⁻ x, ENNReal.ofReal |ψlim x| ∂ν ≤ ENNReal.ofReal (∫ x, Zloc x * ψlim x ∂ν) := by
    refine (lintegral_mono_ae (hF_tend.mono fun x hx ↦ (show Tendsto (fun j ↦ ENNReal.ofReal
      (Fs j x)) atTop (𝓝 (ENNReal.ofReal |ψlim x|)) by
        dsimp only [Fs, ψlim]; by_cases h : x ∈ S <;> simp [h, hx]).liminf_eq.ge)).trans
      ((lintegral_liminf_le' (f := fun j x ↦ ENNReal.ofReal (Fs j x)) fun j ↦
        (ENNReal.measurable_ofReal.comp ((hF_m j).indicator hS_m)).aemeasurable).trans ?_)
    rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hrhs_tend).liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    have hgψ := (hg_mem j).integrable_mul
      (memLp_of_abs_le (r := pr') ((hφ_m j).indicator hS_m) M (hψj_bd j))
    have hle : ∀ᵐ x ∂ν, Fs j x ≤ g j x * ψj j x :=
      (hF_le j).mono fun x hx ↦ by dsimp only [Fs, ψj]; by_cases h : x ∈ S <;> simp [h, hx]
    have hnn x : 0 ≤ Fs j x := indicator_nonneg (fun _ _ ↦ hF_nn j _) x
    have hint : Integrable (Fs j) ν := hgψ.mono' ((hF_m j).indicator hS_m).aestronglyMeasurable
      (hle.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (hnn x)])
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_le_ofReal (integral_mono_ae hint hgψ hle)
  have hint_abs := ((memLp_of_abs_le (ν := ν) (r := 1)
    (hφlim_m.indicator hS_m) M hψlim_bd).integrable le_rfl).abs
  have hdiff_nn : ∀ᵐ x ∂ν, 0 ≤ |ψlim x| - Zloc x * ψlim x := hZ_bd.mono fun x hx ↦ by
    dsimp only [ψlim]; by_cases h : x ∈ S; swap; · simp [h]
    rw [indicator_of_mem h]; exact sub_nonneg.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hx h)))
  have hint_Zψ : Integrable (fun x ↦ Zloc x * ψlim x) ν := (integrable_const M).mono'
    (hZ_m.mul (hφlim_m.indicator hS_m)).aestronglyMeasurable (hZ_bd.mono fun x hx ↦ by
      dsimp only [ψlim]; by_cases h : x ∈ S; swap; · simp [h, hM]
      rw [indicator_of_mem h, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx h)).trans (hφlim_bd x))
  have hint_le : ∫ x, |ψlim x| ∂ν ≤ ∫ x, Zloc x * ψlim x ∂ν := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hfatou
    by_cases hsign : 0 ≤ ∫ x, Zloc x * ψlim x ∂ν
    · exact (ENNReal.ofReal_le_ofReal_iff hsign).mp hfatou
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hsign)] at hfatou
      have h0ae : ∀ᵐ x ∂ν, Zloc x * ψlim x = 0 :=
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_abs).mp <|
          (ENNReal.ofReal_eq_zero.mp (le_antisymm hfatou zero_le)).antisymm
            (integral_nonneg fun _ ↦ abs_nonneg _)).mono fun x hx ↦ by
          dsimp only [ψlim]; rw [abs_eq_zero.mp hx, mul_zero]
      linarith [integral_eq_zero_of_ae h0ae]
  exact ((integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint_abs.sub hint_Zψ)).mp <|
    le_antisymm (by rw [integral_sub hint_abs hint_Zψ]; linarith)
      (integral_nonneg_of_ae hdiff_nn)).mono fun x (hx : |ψlim x| - Zloc x * ψlim x = 0) hS ↦ by
    simp only [ψlim, indicator_of_mem hS] at hx; linarith

private lemma ae_symmTrunc_tendsto {p : ℕ → ℝ} {s : ℝ} {Ω : Set E} {f : E → ℝ} {uSeq : ℕ → E → ℝ}
    (hu : ∀ j, IsRenormalizedFracPLaplaceSol (p j) s Ω f (uSeq j)) {u : E → EReal}
    (hu_ae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (uSeq j x : EReal)) atTop (𝓝 (u x))) {k : ℝ}
    (hk : 0 ≤ k) :
    ∀ᵐ x ∂volume, Tendsto (fun j ↦ PDE.symmTrunc k ((hu j).aemeasurable.mk (uSeq j) x))
      atTop (𝓝 (PDE.symmTruncEReal k (u x))) := by
  filter_upwards [hu_ae, ae_all_iff.mpr fun j ↦ (hu j).aemeasurable.ae_eq_mk] with x htx hvx
  exact (((PDE.continuous_symmTruncEReal hk).tendsto (u x)).comp htx).congr fun j ↦ by
    dsimp only [Function.comp_def]; rw [PDE.symmTruncEReal_coe, hvx]

private lemma ae_prod_both {P : E → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ z : E × E ∂(volume.prod volume), P z.1 ∧ P z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

private lemma ae_of_four_regions {Ω : Set E} {P : E × E → Prop} {Q : E → Prop}
    (hA : ∀ᵐ z ∂(volume.prod volume).restrict (interactionStrip Ω), P z)
    (hΩ : ∀ᵐ x ∂volume.restrict Ω, Q x)
    (h1 : ∀ z, z.1 ∈ Ω → z.2 ∈ (interactionNbr Ω)ᶜ → Q z.1 → P z)
    (h2 : ∀ z, z.1 ∈ (interactionNbr Ω)ᶜ → z.2 ∈ Ω → Q z.2 → P z)
    (hC : ∀ z, z ∉ nonlocalComplement Ω → P z) : ∀ᵐ z ∂(volume.prod volume), P z := by
  filter_upwards [ae_imp_of_ae_restrict hA,
    ae_prod_both (ae_imp_of_ae_restrict hΩ)] with z hzA ⟨hz1, hz2⟩
  by_cases hAm : z ∈ interactionStrip Ω
  · exact hzA hAm
  · by_cases hCm : z ∈ nonlocalComplement Ω
    · rcases mem_nonlocalComplement.mp hCm with hx | hy
      · exact h1 z hx (fun h ↦ hAm (mem_interactionStrip.mpr (Or.inl ⟨hx, h⟩))) (hz1 hx)
      · exact h2 z (fun h ↦ hAm (mem_interactionStrip.mpr (Or.inr ⟨h, hy⟩))) hy (hz2 hy)
    · exact hC z hCm

/-! ### 2. Section 4 Step 1: `T_k(u) ∈ W_0^{s,1}(Ω)` -/

/-- **Section 4 Step 1** (`main.tex:662–673`): for every `k > 0`, the truncated limit `T_k(u)`
belongs to `W_0^{s,1}(Ω)` and satisfies `[T_k(u)]_{W^{s,1}(E)} ≤ k ∫_Ω f`. -/
theorem step_1_trunc_memWspZero [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    {p : ℕ → ℝ} (hp1 : ∀ j : ℕ, 1 < p j) (hp_lim : Tendsto p atTop (𝓝 1))
    {uSeq : ℕ → E → ℝ} (hu : ∀ j : ℕ, IsRenormalizedFracPLaplaceSol (p j) s Ω f (uSeq j))
    {u : E → EReal} (hu_meas : Measurable u) (hu_compl : ∀ x ∈ Ωᶜ, u x = 0)
    (hu_ae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (uSeq j x : EReal)) atTop (𝓝 (u x)))
    {k : ℝ} (hk : 0 < k) :
    MemWspZero 1 s Ω (fun x ↦ PDE.symmTruncEReal k (u x)) ∧
      gagliardoSeminorm 1 s Set.univ (fun x ↦ PDE.symmTruncEReal k (u x)) ≤
        k * ∫ x in Ω, f x ∂volume := by
  set N : ℕ := Module.finrank ℝ E; set M_f : ℝ := ∫ x in Ω, f x ∂volume
  let uT : E → ℝ := fun x ↦ PDE.symmTruncEReal k (u x)
  have huT_m : Measurable uT := (PDE.measurable_symmTruncEReal hk.le).comp hu_meas
  let vT : ℕ → E → ℝ := fun j x ↦ PDE.symmTrunc k ((hu j).aemeasurable.mk (uSeq j) x)
  have hvT_m (j : ℕ) : Measurable (vT j) :=
    (PDE.continuous_symmTrunc k).measurable.comp (hu j).aemeasurable.measurable_mk
  let K : ℝ → (E → ℝ) → E × E → ℝ≥0∞ :=
    fun r w z ↦ ‖w z.1 - w z.2‖ₑ ^ r / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * s)
  have hv_tend := ae_symmTrunc_tendsto hu hu_ae hk.le
  have hlim_ae : ∀ᵐ z ∂(volume.prod volume),
      Tendsto (fun j ↦ K (p j) (vT j) z) atTop (𝓝 (K 1 uT z)) := by
    filter_upwards [ae_ne_prod_volume, ae_prod_both hv_tend] with z hne ⟨ht1, ht2⟩
    have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hK_eq (r : ℝ) (hr : 0 < r) (w : E → ℝ) :
        K r w z = ENNReal.ofReal (|w z.1 - w z.2| ^ r / ‖z.1 - z.2‖ ^ ((N : ℝ) + r * s)) := by
      dsimp only [K]; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        hr.le, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hd,
        ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hd _)]
    rw [hK_eq 1 zero_lt_one uT]
    refine ((ENNReal.continuous_ofReal.tendsto _).comp <| Tendsto.div
      ((ht1.sub ht2).abs.rpow hp_lim (Or.inr zero_lt_one))
      (tendsto_const_nhds.rpow (tendsto_const_nhds.add (hp_lim.mul tendsto_const_nhds))
        (Or.inl hd.ne')) (Real.rpow_pos_of_pos hd _).ne').congr fun j ↦
      (hK_eq (p j) (zero_lt_one.trans (hp1 j)) (vT j)).symm
  have hgag_le : gagliardoEnergy 1 s Set.univ uT ≤ ENNReal.ofReal (k * M_f) := by
    rw [← lintegral_gagliardo_eq 1 s huT_m]
    refine (lintegral_mono_ae (hlim_ae.mono fun _ hz ↦ hz.liminf_eq.ge)).trans
      ((lintegral_liminf_le' (f := fun j ↦ K (p j) (vT j)) fun j ↦ (((((hvT_m j).comp
        measurable_fst).sub ((hvT_m j).comp measurable_snd)).eNorm.pow_const _).div
        ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const _)).aemeasurable).trans
        (liminf_le_of_frequently_le (Frequently.of_forall fun j ↦ ?_)))
    dsimp only [K]; rw [lintegral_gagliardo_eq (p j) s (hvT_m j)]
    exact gagliardoEnergy_symmTrunc_le (hp1 j) hs0 hs1 hΩ hb hf hf_nn (hu j)
      (hu j).aemeasurable.ae_eq_mk hk
  have huT_lp : MemLp uT (ENNReal.ofReal 1) volume := by
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    refine ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr
      (memLp_const k)).mono huT_m.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simpa [hx, abs_of_pos hk] using PDE.abs_symmTruncEReal_le hk.le (u x)
    · simp [hx, uT, hu_compl x hx, PDE.symmTruncEReal_zero_right hk.le]
  refine ⟨(memWspZero_iff 1 s Ω uT).mpr ⟨(memWsp_iff 1 s Set.univ uT).mpr
    ⟨by rwa [Measure.restrict_univ], ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgag_le⟩,
    (ae_restrict_mem hΩ.measurableSet.compl).mono fun x hx ↦ by
      simp [uT, hu_compl x hx, PDE.symmTruncEReal_zero_right hk.le]⟩, ?_⟩
  rw [gagliardoSeminorm_def, div_one, Real.rpow_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgag_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hk.le (integral_nonneg_of_ae hf_nn)))

/-! ### 3. Section 4 Step 2: `‖Z_k‖_{L^∞(E × E)} ≤ 1` -/

private lemma highSlope_integral_le [Nontrivial E] {p s k' h M_f : ℝ} (hp : 1 < p)
    (hk' : 0 < k') (hh : 0 < h) (hMf : 0 ≤ M_f) {Ω : Set E} {T : E → ℝ} (hT_m : Measurable T)
    (hen : gagliardoEnergy p s Set.univ T ≤ ENNReal.ofReal (k' * M_f)) :
    let ν_A := (volume.prod volume).restrict (interactionStrip Ω)
    let D : E × E → ℝ := fun z ↦
      |T z.1 - T z.2| / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s)
    let B : Set (E × E) := {z | h < D z}
    Integrable (B.indicator fun z ↦ D z ^ (p - 1)) ν_A ∧
      ∫ z, B.indicator (fun z ↦ D z ^ (p - 1)) z ∂ν_A ≤ k' * M_f / h := by
  intro ν_A D B; set N : ℕ := Module.finrank ℝ E
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hD_m : Measurable D := (continuous_abs.measurable.comp
    ((hT_m.comp measurable_fst).sub (hT_m.comp measurable_snd))).div
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)
  have hD_nn (z : E × E) : 0 ≤ D z := by dsimp only [D]; positivity
  have hB_m : MeasurableSet B := measurableSet_lt measurable_const hD_m
  have hDpow : ∫⁻ z, ENNReal.ofReal (D z ^ p) ∂ν_A ≤ ENNReal.ofReal (k' * M_f) := by
    refine (lintegral_mono_ae ?_).trans
      ((setLIntegral_le_lintegral _ _).trans ((lintegral_gagliardo_eq p s hT_m).trans_le hen))
    filter_upwards [ae_restrict_of_ae ae_ne_prod_volume] with z hne
    have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    dsimp only [D]; rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), show ((N : ℝ) / p + s) * p = (N : ℝ) + p * s by
        field_simp [hp0.ne'], ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hd _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_rpow_of_pos hd, ofReal_norm]
  have hB_meas : ν_A B ≤ ENNReal.ofReal (k' * M_f / h ^ p) := by
    rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hh _), ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hh _)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (mul_le_mul_right (measure_mono (show B ⊆ {z | ENNReal.ofReal (h ^ p) ≤
      ENNReal.ofReal (D z ^ p)} from fun z hz ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hh.le (le_of_lt hz) hp0.le))) _).trans ((mul_meas_ge_le_lintegral₀
        (μ := ν_A) (ENNReal.measurable_ofReal.comp (hD_m.pow_const p)).aemeasurable _).trans
          hDpow)
  have hholder : ∫⁻ z, ENNReal.ofReal (B.indicator (fun z ↦ D z ^ (p - 1)) z) ∂ν_A ≤
      ENNReal.ofReal (k' * M_f / h) := by
    have hconj_p : Real.HolderConjugate (p / (p - 1)) p := Real.holderConjugate_iff.mpr
      ⟨(one_lt_div hp1).mpr (by linarith), by field_simp [hp0.ne', hp1.ne']; ring⟩
    rw [show (fun z ↦ ENNReal.ofReal (B.indicator (fun z ↦ D z ^ (p - 1)) z)) =
        fun z ↦ ENNReal.ofReal (D z ^ (p - 1)) * B.indicator (fun _ ↦ 1) z by
      ext z; by_cases hz : z ∈ B <;> simp [hz]]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν_A hconj_p (ENNReal.measurable_ofReal.comp
      (hD_m.pow_const _)).aemeasurable (measurable_const.indicator hB_m).aemeasurable).trans ?_
    have h1 : (∫⁻ z, ENNReal.ofReal (D z ^ (p - 1)) ^ (p / (p - 1)) ∂ν_A) ^
        (1 / (p / (p - 1))) ≤ ENNReal.ofReal (k' * M_f) ^ ((p - 1) / p) := by
      rw [one_div_div]; refine ENNReal.rpow_le_rpow ((lintegral_mono fun z ↦ le_of_eq <| by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hp0.le hp1.le),
          ← Real.rpow_mul (hD_nn z), mul_div_cancel₀ _ hp1.ne']).trans hDpow) (by positivity)
    have h2 : (∫⁻ z, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ^ p ∂ν_A) ^ (1 / p) ≤
        ENNReal.ofReal (k' * M_f / h ^ p) ^ (1 / p) := by
      rw [show (fun z ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ^ p) = B.indicator (fun _ ↦ 1) by
          ext z; by_cases hz : z ∈ B <;> simp [hz, ENNReal.zero_rpow_of_pos hp0],
        lintegral_indicator hB_m, lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact ENNReal.rpow_le_rpow hB_meas (by positivity)
    have hkMf : 0 ≤ k' * M_f := mul_nonneg hk'.le hMf
    have hsum : (p - 1) / p + 1 / p = 1 := by rw [← add_div, sub_add_cancel, div_self hp0.ne']
    refine (mul_le_mul' h1 h2).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hkMf (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.div_rpow hkMf (by positivity),
      ← Real.rpow_mul hh.le, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_div_assoc',
      ← Real.rpow_add' hkMf (hsum.symm ▸ one_ne_zero), hsum, Real.rpow_one]
  have hB_nn (z : E × E) : 0 ≤ B.indicator (fun z ↦ D z ^ (p - 1)) z :=
    indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (hD_nn z) _) z
  have hint : Integrable (B.indicator fun z ↦ D z ^ (p - 1)) ν_A :=
    ⟨((hD_m.pow_const _).indicator hB_m).aestronglyMeasurable, (lintegral_mono fun z ↦ le_of_eq
      (by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hB_nn z)])).trans_lt
      (hholder.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hB_nn)] at hholder
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hholder⟩

/-- **Section 4 Step 2** (`main.tex:676–791`): for every `k > 0`, the truncated flux
`Z_k := truncFlux u Z k` belongs to `L^∞(E × E)` with `‖Z_k‖_{L^∞(E × E)} ≤ 1`. -/
theorem step_2_truncFlux_eLpNorm_le_one [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    {p : ℕ → ℝ} (hp1 : ∀ j : ℕ, 1 < p j) (hsp : ∀ j : ℕ, s * p j < (Module.finrank ℝ E : ℝ))
    (hp_lim : Tendsto p atTop (𝓝 1))
    {uSeq : ℕ → E → ℝ} (hu : ∀ j : ℕ, IsRenormalizedFracPLaplaceSol (p j) s Ω f (uSeq j))
    {u : E → EReal} (hu_meas : Measurable u) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_compl : ∀ x ∈ Ωᶜ, u x = 0)
    {Z : E × E → ℝ} (hZ_meas : Measurable Z) (hZ_symm : ∀ x y : E, Z (x, y) = -Z (y, x))
    (hZ_compl : ∀ z ∈ (nonlocalComplement Ω)ᶜ, Z z = 0)
    (hZ_indep : ∀ x ∈ Ω, ∀ y₁ ∈ (interactionNbr Ω)ᶜ, ∀ y₂ ∈ (interactionNbr Ω)ᶜ,
      Z (x, y₁) = Z (x, y₂))
    (hu_ae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (uSeq j x : EReal)) atTop (𝓝 (u x)))
    (hpair_A : ∀ q : ℝ, 1 ≤ q → q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
      ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E × E → ℝ},
        MemLp ψ q' ((volume.prod volume).restrict (interactionStrip Ω)) →
        Tendsto (fun j ↦ ∫ z in interactionStrip Ω,
          fracFlux (p j) s (uSeq j) z * ψ z ∂(volume.prod volume)) atTop
          (𝓝 (∫ z in interactionStrip Ω, Z z * ψ z ∂(volume.prod volume))))
    (hpair_Ω : ∀ y ∈ (interactionNbr Ω)ᶜ, ∀ q : ℝ, 1 ≤ q →
      q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
      ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E → ℝ},
        MemLp ψ q' (volume.restrict Ω) →
        Tendsto (fun j ↦ ∫ x in Ω, powerFlux (p j) (uSeq j x) * ψ x ∂volume) atTop
          (𝓝 (∫ x in Ω, Z (x, y) * ψ x ∂volume)))
    {k : ℝ} (hk : 0 < k) :
    MemLp (truncFlux u Z k) ∞ (volume.prod volume) ∧
      eLpNorm (truncFlux u Z k) ∞ (volume.prod volume) ≤ 1 := by
  classical
  set N : ℕ := Module.finrank ℝ E; set M_f : ℝ := ∫ x in Ω, f x ∂volume
  let μ₂ : Measure (E × E) := volume.prod volume
  let ν_A := μ₂.restrict (interactionStrip Ω); let ν_Ω := volume.restrict Ω
  have : IsFiniteMeasure ν_A := isFiniteMeasure_restrict.mpr (measure_interactionStrip_lt_top hb).ne
  have : IsFiniteMeasure ν_Ω := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  suffices hae_all : ∀ᵐ z ∂μ₂, |truncFlux u Z k z| ≤ 1 by
    have hm := (measurable_truncFlux hu_meas hZ_meas k).aestronglyMeasurable (μ := μ₂)
    have hae' : ∀ᵐ z ∂μ₂, ‖truncFlux u Z k z‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hae_all
    exact ⟨memLp_top_of_bound hm 1 hae', (eLpNorm_le_of_ae_bound hm hae').trans_eq (by simp)⟩
  obtain ⟨k', hk_le, hgood⟩ := exists_good_level_ge hb hu_meas k
  have hk' : 0 < k' := hk.trans_le hk_le
  suffices hae_k' : ∀ᵐ z ∂μ₂, |truncFlux u Z k' z| ≤ 1 from hae_k'.mono fun z hz ↦ le_trans (by
    simp only [truncFlux_def]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1.trans_le (EReal.coe_le_coe_iff.mpr hk_le),
        h1.2.trans_le (EReal.coe_le_coe_iff.mpr hk_le)⟩ h2
    · simp only [abs_zero, abs_nonneg]
    · exact le_rfl) hz
  obtain ⟨q₀, pr', p₀, hq₀1, hq₀_lt, _, hpr'_top, hp₀, hsp₀, hp_mem⟩ :=
    exists_exp_bounds hs0 hs1 hp1 hsp hp_lim
  let v : ℕ → E → ℝ := fun j ↦ (hu j).aemeasurable.mk (uSeq j)
  have hv_m (j : ℕ) : Measurable (v j) := (hu j).aemeasurable.measurable_mk
  have hv_ae (j : ℕ) : uSeq j =ᵐ[volume] v j := (hu j).aemeasurable.ae_eq_mk
  have hev_one : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, |v j x| < k' ↔ u x < (k' : EReal) := by
    have hne_ae : ∀ᵐ x ∂volume, u x ≠ (k' : EReal) := ae_iff.mpr <| measure_mono_null
      (show {x : E | ¬u x ≠ (k' : EReal)} ⊆ {x ∈ Ω | u x = (k' : EReal)} from fun x hx ↦
        ⟨by_contra fun hnot ↦ hx (by rw [hu_compl x hnot]; exact (EReal.coe_pos.mpr hk').ne),
          not_not.mp hx⟩) hgood
    filter_upwards [hu_ae, ae_all_iff.mpr hv_ae, hne_ae] with x htx hvx hne
    exact eventually_abs_lt_iff_of_tendsto hk' (hu_nn x) hne (htx.congr fun j ↦ by rw [hvx j])
  -- Region 1: `interactionStrip Ω`
  have hae_A : ∀ᵐ z ∂ν_A, |truncFlux u Z k' z| ≤ 1 := by
    obtain ⟨B, _, hB⟩ := uniform_eLpNorm_fracFlux_le hs0 hs1 hp₀ hsp₀ hq₀1.le hq₀_lt hΩ hb hf hf_nn
    have hBA (j : ℕ) := hB (p j) (hp_mem j) (uSeq j) (hu j)
    set SA : ℕ → Set (E × E) := fun j ↦ {z | |v j z.1| < k' ∧ |v j z.2| < k'}
    set SAlim : Set (E × E) := {z | u z.1 < (k' : EReal) ∧ u z.2 < (k' : EReal)}
    have hSA_m (j : ℕ) : MeasurableSet (SA j) := (measurableSet_lt (continuous_abs.measurable.comp
      ((hv_m j).comp measurable_fst)) measurable_const).inter (measurableSet_lt
        (continuous_abs.measurable.comp ((hv_m j).comp measurable_snd)) measurable_const)
    refine (ae_abs_le_one_of_weak_ind (ν := ν_A) (q₀ := q₀) (pr' := pr') hpr'_top
      (Slim := SAlim) hZ_meas hSA_m (((hu_meas.comp measurable_fst) measurableSet_Iio).inter
        ((hu_meas.comp measurable_snd) measurableSet_Iio))
      (fun j ↦ (hBA j).1) (fun j ↦ (hBA j).2) ((ae_restrict_of_ae (ae_prod_both hev_one)).mono
        fun _ ⟨h1, h2⟩ ↦ (h1.and h2).mono fun _ ⟨hj1, hj2⟩ ↦ and_congr hj1 hj2)
      (fun hψ ↦ hpair_A q₀ hq₀1.le hq₀_lt hψ) fun ψ hψ_m hψ_bd htend ↦ ?_).mono fun z hz ↦ by
        rw [truncFlux_def]; by_cases h : z ∈ SAlim
        · rw [indicator_of_mem h] at hz; simp [h.1, h.2, hz]
        · simp [show ¬(u z.1 < (k' : EReal) ∧ u z.2 < (k' : EReal)) from h]
    refine ge_of_tendsto (f := fun h : ℝ ↦ (∫ z, |ψ z| ∂ν_A) + k' * M_f / h) (by
      simpa using (tendsto_const_nhds (x := ∫ z, |ψ z| ∂ν_A)).add
        (tendsto_const_nhds.div_atTop (a := k' * M_f) tendsto_id))
      (eventually_atTop.mpr ⟨1, fun h hh1 ↦ le_of_tendsto_of_tendsto htend.abs
        ((tendsto_rpow_sub_one_mul hp_lim (by linarith)).add tendsto_const_nhds)
        (Eventually.of_forall fun j ↦ ?_)⟩)
    let Tj : E → ℝ := fun x ↦ PDE.symmTrunc k' (v j x)
    obtain ⟨hBj_int, hBj_le⟩ := highSlope_integral_le (Ω := Ω) (T := Tj) (hp1 j) hk'
      (by linarith) (integral_nonneg_of_ae hf_nn) ((PDE.continuous_symmTrunc k').measurable.comp
        (hv_m j)) (gagliardoEnergy_symmTrunc_le (hp1 j) hs0 hs1 hΩ hb hf hf_nn (hu j)
          (hv_ae j) hk')
    let Dj : E × E → ℝ := fun z ↦ |Tj z.1 - Tj z.2| / ‖z.1 - z.2‖ ^ ((N : ℝ) / p j + s)
    set Bj : Set (E × E) := {z | h < Dj z}
    have hint_ψ := ((memLp_of_abs_le (ν := ν_A) (r := 1) hψ_m 1 hψ_bd).integrable le_rfl).abs
    refine abs_integral_le_integral_abs.trans <| (integral_mono_ae
      (f := fun z ↦ |fracFlux (p j) s (uSeq j) z * (SA j).indicator ψ z|)
      (g := fun z ↦ h ^ (p j - 1) * |ψ z| + Bj.indicator (fun z ↦ Dj z ^ (p j - 1)) z)
      ((hBA j).1.integrable_mul (memLp_of_abs_le (r := pr') (hψ_m.indicator (hSA_m j)) 1
        fun z ↦ by by_cases h : z ∈ SA j <;> simp [h, hψ_bd z])).abs
      ((hint_ψ.const_mul (h ^ (p j - 1))).add hBj_int) ?_).trans (by
        rw [integral_add (hint_ψ.const_mul (h ^ (p j - 1))) hBj_int, integral_const_mul]
        exact add_le_add_right hBj_le _)
    filter_upwards [ae_restrict_of_ae (ae_prod_both (hv_ae j))] with z ⟨hv1, hv2⟩
    have hDj_nn : ∀ w, 0 ≤ Dj w := fun w ↦ by dsimp only [Dj]; positivity
    by_cases hlt : z ∈ SA j; swap
    · simp only [indicator_of_notMem hlt, mul_zero, abs_zero]
      exact add_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _)
    have hDj : |v j z.1 - v j z.2| / ‖z.1 - z.2‖ ^ ((N : ℝ) / p j + s) = Dj z := by
      dsimp only [Dj, Tj]; rw [PDE.symmTrunc_eq_self hlt.1.le, PDE.symmTrunc_eq_self hlt.2.le]
    rw [indicator_of_mem hlt, abs_mul, abs_fracFlux (hp1 j), hv1, hv2, hDj]
    by_cases hzB : z ∈ Bj
    · rw [indicator_of_mem hzB]; exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_of_le_one_right (by positivity) (hψ_bd z))
    · rw [indicator_of_notMem hzB, add_zero]; exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hDj_nn z) (not_lt.mp hzB) (sub_pos.mpr (hp1 j)).le) (abs_nonneg _)
  -- Regions 2–4: `Ω × (interactionNbr Ω)ᶜ`, `(interactionNbr Ω)ᶜ × Ω`, `(nonlocalComplement Ω)ᶜ`
  obtain ⟨y₀, hy₀⟩ := nonempty_of_measure_ne_zero (volume_compl_interactionNbr_ne_zero hb)
  have hae_Ω : ∀ᵐ x ∂ν_Ω, |{x : E | u x < (k' : EReal)}.indicator (fun x ↦ Z (x, y₀)) x| ≤ 1 := by
    obtain ⟨B, _, hB⟩ := uniform_eLpNorm_powerFlux_le hs0 hs1 hp₀ hsp₀ hq₀1.le hq₀_lt hΩ hb hf hf_nn
    have hBΩ (j : ℕ) := hB (p j) (hp_mem j) (uSeq j) (hu j)
    set SΩ : ℕ → Set E := fun j ↦ {x | |v j x| < k'}
    have hSΩ_m (j : ℕ) : MeasurableSet (SΩ j) :=
      measurableSet_lt (continuous_abs.measurable.comp (hv_m j)) measurable_const
    exact ae_abs_le_one_of_weak_ind (ν := ν_Ω) (q₀ := q₀) (pr' := pr') hpr'_top
      (hZ_meas.comp (measurable_id.prodMk measurable_const)) hSΩ_m (hu_meas measurableSet_Iio)
      (fun j ↦ (hBΩ j).1) (fun j ↦ (hBΩ j).2) (ae_restrict_of_ae hev_one)
      (fun hψ ↦ hpair_Ω y₀ hy₀ q₀ hq₀1.le hq₀_lt hψ) fun ψ hψ_m hψ_bd htend ↦
        le_of_tendsto_of_tendsto htend.abs (tendsto_rpow_sub_one_mul hp_lim hk')
          (Eventually.of_forall fun j ↦ abs_integral_le_integral_abs.trans <|
            (integral_mono_ae ((hBΩ j).1.integrable_mul (memLp_of_abs_le (r := pr')
              (hψ_m.indicator (hSΩ_m j)) 1 fun x ↦ by
                by_cases h : x ∈ SΩ j <;> simp [h, hψ_bd x])).abs
              (((memLp_of_abs_le (r := 1) hψ_m 1 hψ_bd).integrable le_rfl).abs.const_mul _)
              ((ae_restrict_of_ae (hv_ae j)).mono fun x hvx ↦ by
                dsimp only [Pi.mul_apply]; by_cases hlt : x ∈ SΩ j
                · rw [indicator_of_mem hlt, abs_mul, abs_powerFlux (hp1 j), hvx]
                  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hlt.le
                    (sub_pos.mpr (hp1 j)).le) (abs_nonneg _)
                · simp only [indicator_of_notMem hlt, mul_zero, abs_zero]
                  positivity)).trans_eq (integral_const_mul _ _))
  exact ae_of_four_regions hae_A hae_Ω (fun z h1 hy hz1 ↦ by
    have huy : u z.2 < (k' : EReal) :=
      (hu_compl z.2 (fun h ↦ hy (subset_interactionNbr Ω h))).symm ▸ EReal.coe_pos.mpr hk'
    rw [truncFlux_def, hZ_indep z.1 h1 z.2 hy y₀ hy₀]
    by_cases hlt : u z.1 < (k' : EReal)
    · rw [indicator_of_mem (show z.1 ∈ {x : E | u x < (k' : EReal)} from hlt)] at hz1
      simpa only [hlt, huy, and_self, ite_true] using hz1
    · simp only [hlt, false_and, ite_false, abs_zero, zero_le_one])
    (fun z hx h2 hz2 ↦ by
      have hux : u z.1 < (k' : EReal) :=
        (hu_compl z.1 (fun h ↦ hx (subset_interactionNbr Ω h))).symm ▸ EReal.coe_pos.mpr hk'
      rw [truncFlux_def, hZ_symm z.1 z.2, hZ_indep z.2 h2 z.1 hx y₀ hy₀]
      by_cases hlt : u z.2 < (k' : EReal)
      · rw [indicator_of_mem (show z.2 ∈ {x : E | u x < (k' : EReal)} from hlt)] at hz2
        simpa only [hux, hlt, and_self, ite_true, abs_neg] using hz2
      · simp only [hlt, and_false, ite_false, abs_zero, zero_le_one])
    (fun z hC ↦ by simp [truncFlux_def, hZ_compl z hC])

/-! ### 4. Section 4 Step 3: `Z(x, y) (u(x) - u(y)) = |u(x) - u(y)|` -/

private lemma symmTruncEReal_eq_toReal_of_nonneg_of_lt {k : ℝ} (hk : 0 < k) {w : EReal}
    (h0 : 0 ≤ w) (hlt : w < (k : EReal)) : PDE.symmTruncEReal k w = w.toReal := by
  have hcoe : (w.toReal : EReal) = w := EReal.coe_toReal (hlt.trans (EReal.coe_lt_top k)).ne
    (EReal.bot_lt_coe 0 |>.trans_le h0).ne'
  rw [← hcoe, PDE.symmTruncEReal_coe]
  exact PDE.symmTrunc_eq_self (abs_le.mpr
    ⟨by linarith [EReal.toReal_nonneg h0], (EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ hlt)).le⟩)

/-- **Section 4 Step 3** (`main.tex:794–863`): for every `k > 0`,
`Z(x, y) (u(x) - u(y)) = |u(x) - u(y)|` almost everywhere on `{⊥ < u(x) < k ∧ ⊥ < u(y) < k}`. -/
theorem step_3_truncFlux_sign_eq [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    {p : ℕ → ℝ} (hp1 : ∀ j : ℕ, 1 < p j) (hsp : ∀ j : ℕ, s * p j < (Module.finrank ℝ E : ℝ))
    (hp_lim : Tendsto p atTop (𝓝 1))
    {uSeq : ℕ → E → ℝ} (hu : ∀ j : ℕ, IsRenormalizedFracPLaplaceSol (p j) s Ω f (uSeq j))
    {u : E → EReal} (hu_meas : Measurable u) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_compl : ∀ x ∈ Ωᶜ, u x = 0)
    {Z : E × E → ℝ} (hZ_meas : Measurable Z) (hZ_symm : ∀ x y : E, Z (x, y) = -Z (y, x))
    (hZ_compl : ∀ z ∈ (nonlocalComplement Ω)ᶜ, Z z = 0)
    (hZ_indep : ∀ x ∈ Ω, ∀ y₁ ∈ (interactionNbr Ω)ᶜ, ∀ y₂ ∈ (interactionNbr Ω)ᶜ,
      Z (x, y₁) = Z (x, y₂))
    (hu_ae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (uSeq j x : EReal)) atTop (𝓝 (u x)))
    (hpair_A : ∀ q : ℝ, 1 ≤ q → q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
      ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E × E → ℝ},
        MemLp ψ q' ((volume.prod volume).restrict (interactionStrip Ω)) →
        Tendsto (fun j ↦ ∫ z in interactionStrip Ω,
          fracFlux (p j) s (uSeq j) z * ψ z ∂(volume.prod volume)) atTop
          (𝓝 (∫ z in interactionStrip Ω, Z z * ψ z ∂(volume.prod volume))))
    (hpair_Ω : ∀ y ∈ (interactionNbr Ω)ᶜ, ∀ q : ℝ, 1 ≤ q →
      q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
      ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E → ℝ},
        MemLp ψ q' (volume.restrict Ω) →
        Tendsto (fun j ↦ ∫ x in Ω, powerFlux (p j) (uSeq j x) * ψ x ∂volume) atTop
          (𝓝 (∫ x in Ω, Z (x, y) * ψ x ∂volume)))
    {k : ℝ} (hk : 0 < k) :
    ∀ᵐ z ∂(volume.prod volume), ⊥ < u z.1 → ⊥ < u z.2 →
      u z.1 < (k : EReal) → u z.2 < (k : EReal) →
        Z z * ((u z.1).toReal - (u z.2).toReal) = |(u z.1).toReal - (u z.2).toReal| := by
  classical
  set N : ℕ := Module.finrank ℝ E
  let μ₂ : Measure (E × E) := volume.prod volume
  let ν_A := μ₂.restrict (interactionStrip Ω); let ν_Ω := volume.restrict Ω
  have : IsFiniteMeasure ν_A := isFiniteMeasure_restrict.mpr (measure_interactionStrip_lt_top hb).ne
  have : IsFiniteMeasure ν_Ω := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨q₀, pr', p₀, hq₀1, hq₀_lt, _, hpr'_top, hp₀, hsp₀, hp_mem⟩ :=
    exists_exp_bounds hs0 hs1 hp1 hsp hp_lim
  obtain ⟨hZk_mem, hZk_le⟩ := step_2_truncFlux_eLpNorm_le_one hs0 hs1 hΩ hb hf hf_nn hp1 hsp
    hp_lim hu hu_meas hu_nn hu_compl hZ_meas hZ_symm hZ_compl hZ_indep hu_ae hpair_A hpair_Ω hk
  have hZk_ae : ∀ᵐ z ∂μ₂, |truncFlux u Z k z| ≤ 1 :=
    (ae_le_eLpNormEssSup (f := truncFlux u Z k) (μ := μ₂)).mono fun z hz ↦ by
      rw [← eLpNorm_exponent_top hZk_mem.aestronglyMeasurable] at hz
      simpa [Real.eNorm_eq_ofReal_abs] using
        ENNReal.toReal_mono ENNReal.one_ne_top (hz.trans hZk_le)
  let v : ℕ → E → ℝ := fun j ↦ (hu j).aemeasurable.mk (uSeq j)
  have hv_m (j : ℕ) : Measurable (v j) := (hu j).aemeasurable.measurable_mk
  have hv_ae (j : ℕ) : uSeq j =ᵐ[volume] v j := (hu j).aemeasurable.ae_eq_mk
  have hvT_tend := ae_symmTrunc_tendsto hu hu_ae hk.le
  -- Part 1: `interactionStrip Ω`
  have hae_A : ∀ᵐ z ∂ν_A, ⊥ < u z.1 → ⊥ < u z.2 → u z.1 < (k : EReal) → u z.2 < (k : EReal) →
      Z z * ((u z.1).toReal - (u z.2).toReal) = |(u z.1).toReal - (u z.2).toReal| := by
    obtain ⟨B, _, hB⟩ := uniform_eLpNorm_fracFlux_le hs0 hs1 hp₀ hsp₀ hq₀1.le hq₀_lt hΩ hb hf hf_nn
    have hBA (j : ℕ) := hB (p j) (hp_mem j) (uSeq j) (hu j)
    let φj : ℕ → E × E → ℝ := fun j z ↦ PDE.symmTrunc k (v j z.1) - PDE.symmTrunc k (v j z.2)
    let φlim : E × E → ℝ := fun z ↦ PDE.symmTruncEReal k (u z.1) - PDE.symmTruncEReal k (u z.2)
    have hφj_m (j : ℕ) : Measurable (φj j) :=
      ((PDE.continuous_symmTrunc k).measurable.comp ((hv_m j).comp measurable_fst)).sub
        ((PDE.continuous_symmTrunc k).measurable.comp ((hv_m j).comp measurable_snd))
    have hφj_ae : ∀ᵐ z ∂ν_A, Tendsto (fun j ↦ φj j z) atTop (𝓝 (φlim z)) :=
      (ae_restrict_of_ae (ae_prod_both hvT_tend)).mono fun _ ⟨ht1, ht2⟩ ↦ ht1.sub ht2
    have heq := ae_mul_eq_abs_of_weak_fatou (ν := ν_A) (q₀ := q₀) (pr' := pr') hpr'_top
      (S := {z | u z.1 < (k : EReal) ∧ u z.2 < (k : EReal)}) (φlim := φlim) (F := fun j z ↦
        |φj j z| ^ p j / ‖z.1 - z.2‖ ^ (((N : ℝ) / p j + s) * (p j - 1))) (2 * k) (by positivity)
      (((hu_meas.comp measurable_fst) measurableSet_Iio).inter
        ((hu_meas.comp measurable_snd) measurableSet_Iio)) hZ_meas
      (fun j ↦ (hBA j).1) (fun j ↦ (hBA j).2) hφj_m
      (((PDE.measurable_symmTruncEReal hk.le).comp (hu_meas.comp measurable_fst)).sub
        ((PDE.measurable_symmTruncEReal hk.le).comp (hu_meas.comp measurable_snd)))
      (fun j z ↦ (abs_sub _ _).trans (by
        linarith [PDE.abs_symmTrunc_le hk.le (v j z.1), PDE.abs_symmTrunc_le hk.le (v j z.2)]))
      (fun z ↦ (abs_sub _ _).trans (by
        linarith [PDE.abs_symmTruncEReal_le hk.le (u z.1),
          PDE.abs_symmTruncEReal_le hk.le (u z.2)]))
      hφj_ae ((ae_restrict_of_ae hZk_ae).mono fun z hz hzS ↦ by
        simpa [truncFlux_def, hzS.1, hzS.2] using hz)
      (fun j ↦ ((continuous_abs.measurable.comp (hφj_m j)).pow_const (p j)).div
        ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _))
      (fun _ _ ↦ by positivity) (by
        filter_upwards [ae_restrict_of_ae ae_ne_prod_volume, hφj_ae] with z hne ht _
        have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hexp : Tendsto (fun j ↦ ((N : ℝ) / p j + s) * (p j - 1)) atTop (𝓝 0) := by
          simpa using (((tendsto_const_nhds (x := (N : ℝ))).div hp_lim one_ne_zero).add
            (tendsto_const_nhds (x := s))).mul
            (hp_lim.sub (tendsto_const_nhds (x := (1 : ℝ))))
        have hden : Tendsto (fun j ↦ ‖z.1 - z.2‖ ^ (((N : ℝ) / p j + s) * (p j - 1)))
            atTop (𝓝 1) := by
          simpa [Real.rpow_zero] using
            (tendsto_const_nhds (x := ‖z.1 - z.2‖)).rpow hexp (Or.inl hd.ne')
        exact (ENNReal.continuous_ofReal.tendsto _).comp (by
          simpa [Pi.div_def, div_one, Real.rpow_one] using
            (ht.abs.rpow hp_lim (Or.inr zero_lt_one)).div hden one_ne_zero))
      (fun j ↦ (ae_restrict_of_ae (ae_prod_both (hv_ae j))).mono fun z ⟨hv1, hv2⟩ _ ↦ by
        rw [fracFlux_def, div_mul_eq_mul_div, hv1, hv2]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        simpa [φj, powerFlux_apply] using
          symmTrunc_rpow_le_powerFlux_mul (hp1 j) (v j z.1) (v j z.2))
      (fun hψ ↦ hpair_A q₀ hq₀1.le hq₀_lt hψ)
    filter_upwards [heq] with z hz _ _ hlt1 hlt2
    simpa [φlim, symmTruncEReal_eq_toReal_of_nonneg_of_lt hk (hu_nn z.1) hlt1,
      symmTruncEReal_eq_toReal_of_nonneg_of_lt hk (hu_nn z.2) hlt2] using hz ⟨hlt1, hlt2⟩
  -- Part 2: `Ω` via Fubini slice `y₀ ∈ (interactionNbr Ω)ᶜ` of `hZk_ae`
  obtain ⟨y₀, hy₀, hZy₀_ae⟩ :
      ∃ y₀ ∈ (interactionNbr Ω)ᶜ, ∀ᵐ x ∂volume, |truncFlux u Z k (x, y₀)| ≤ 1 := by
    have hslice := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hZk_ae)
    by_contra hnone; exact volume_compl_interactionNbr_ne_zero hb (measure_mono_null
      (show (interactionNbr Ω)ᶜ ⊆ {y | ¬∀ᵐ x ∂volume, |truncFlux u Z k (x, y)| ≤ 1} from
        fun y hy h ↦ hnone ⟨y, hy, h⟩) (ae_iff.mp hslice))
  have hae_Ω : ∀ᵐ x ∂ν_Ω, u x < (k : EReal) → Z (x, y₀) * (u x).toReal = |(u x).toReal| := by
    obtain ⟨B, _, hB⟩ := uniform_eLpNorm_powerFlux_le hs0 hs1 hp₀ hsp₀ hq₀1.le hq₀_lt hΩ hb hf hf_nn
    have hBΩ (j : ℕ) := hB (p j) (hp_mem j) (uSeq j) (hu j)
    have hvT_m (j : ℕ) : Measurable (fun x ↦ PDE.symmTrunc k (v j x)) :=
      (PDE.continuous_symmTrunc k).measurable.comp (hv_m j)
    have huy₀ : u y₀ < (k : EReal) :=
      (hu_compl y₀ (fun h ↦ hy₀ (subset_interactionNbr Ω h))).symm ▸ EReal.coe_pos.mpr hk
    have heq := ae_mul_eq_abs_of_weak_fatou (ν := ν_Ω) (q₀ := q₀) (pr' := pr') hpr'_top
      (S := {x | u x < (k : EReal)}) (Zloc := fun x ↦ Z (x, y₀))
      (φ := fun j x ↦ PDE.symmTrunc k (v j x)) (φlim := fun x ↦ PDE.symmTruncEReal k (u x))
      (F := fun j x ↦ |PDE.symmTrunc k (v j x)| ^ p j) k hk.le (hu_meas measurableSet_Iio)
      (hZ_meas.comp (measurable_id.prodMk measurable_const)) (fun j ↦ (hBΩ j).1)
      (fun j ↦ (hBΩ j).2) hvT_m ((PDE.measurable_symmTruncEReal hk.le).comp hu_meas)
      (fun j x ↦ PDE.abs_symmTrunc_le hk.le (v j x))
      (fun x ↦ PDE.abs_symmTruncEReal_le hk.le (u x)) (ae_restrict_of_ae hvT_tend)
      ((ae_restrict_of_ae hZy₀_ae).mono fun x hx hxS ↦ by
        simpa [truncFlux_apply, show u x < (k : EReal) from hxS, huy₀] using hx)
      (fun j ↦ (continuous_abs.measurable.comp (hvT_m j)).pow_const (p j))
      (fun _ _ ↦ by positivity) ((ae_restrict_of_ae hvT_tend).mono fun x ht _ ↦
        (ENNReal.continuous_ofReal.tendsto _).comp
          (by simpa [Real.rpow_one] using ht.abs.rpow hp_lim (Or.inr zero_lt_one)))
      (fun j ↦ (ae_restrict_of_ae (hv_ae j)).mono fun x hvx _ ↦ by
        rw [hvx]; simpa [PDE.symmTrunc_zero_right hk.le] using
          symmTrunc_rpow_le_powerFlux_mul (k := k) (hp1 j) (v j x) 0)
      (fun hψ ↦ hpair_Ω y₀ hy₀ q₀ hq₀1.le hq₀_lt hψ)
    filter_upwards [heq] with x hx hlt
    simpa [symmTruncEReal_eq_toReal_of_nonneg_of_lt hk (hu_nn x) hlt] using hx hlt
  -- Part 3: Combine all four regions covering `E × E`
  exact ae_of_four_regions hae_A hae_Ω (fun z h1 hy hz1 _ _ hlt1 _ ↦ by
    rw [hu_compl z.2 (fun h ↦ hy (subset_interactionNbr Ω h)), EReal.toReal_zero, sub_zero,
      hZ_indep z.1 h1 z.2 hy y₀ hy₀]; exact hz1 hlt1)
    (fun z hx h2 hz2 _ _ _ hlt2 ↦ by
      rw [hu_compl z.1 (fun h ↦ hx (subset_interactionNbr Ω h)), EReal.toReal_zero, zero_sub,
        mul_neg, abs_neg, hZ_symm z.1 z.2, hZ_indep z.2 h2 z.1 hx y₀ hy₀, neg_mul, neg_neg]
      exact hz2 hlt2)
    (fun z hC _ _ _ _ ↦ by rw [mem_nonlocalComplement, not_or] at hC; rw [hu_compl z.1 hC.1,
      hu_compl z.2 hC.2, EReal.toReal_zero, sub_self, mul_zero, abs_zero])

end Papers.arxiv_2311_00218
end
end
