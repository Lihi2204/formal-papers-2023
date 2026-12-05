module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim,
   "Optimal exercise decision of American options under model uncertainty",
   arXiv:2310.14473 (v2), https://arxiv.org/abs/2310.14473. Original paper copyright (c) 2023
   the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2310_14473.BoundedDuality

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UrysohnsBounded

/-!
# Strong Duality for Vectorial Relaxed Martingale Transports

Strong duality `\overline{P}_c = \overline{D}_c` for vectorial relaxed martingale transports
under continuous `L¹`-dominated payoff vectors and `ConvexOrder μ ν`
(Section 2, Proposition 2.1, `\label{duality2}` of Tongseok Lim, *Optimal exercise decision of
American options under model uncertainty*, `arXiv:2310.14473v2`).

## Main declarations

* `Papers.arxiv_2310_14473.relaxedPrimalValue_eq_relaxedDualValue`: strong duality
  `\overline{P}_c = \overline{D}_c` under continuous `L¹`-dominated costs and `ConvexOrder μ ν`.

## Source correspondence

* Section 2 (`arXiv:2310.14473v2`, Proposition 2.1 `\label{duality2}`):
  `Papers.arxiv_2310_14473.relaxedPrimalValue_eq_relaxedDualValue`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2310_14473

private lemma measure_le_of_forall_boundedContinuous_nonneg_integral_le {m μ : Measure ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (h : ∀ f : ℝ →ᵇ ℝ, (∀ x : ℝ, 0 ≤ f x) → ∫ x, f x ∂m ≤ ∫ x, f x ∂μ) :
    m ≤ μ := by
  have hcomp : ∀ K : Set ℝ, IsCompact K → m K ≤ μ K := by
    intro K hK
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨V, hKV, hV_open, hV_le⟩ :=
      exists_isOpen_le_add K μ (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    obtain ⟨f, hfK, _, hfV, hf01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
    let fb : ℝ →ᵇ ℝ :=
      { toFun := f
        continuous_toFun := f.continuous
        map_bounded' := ⟨1, fun x y ↦ by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [(hf01 x).1, (hf01 y).2], by linarith [(hf01 x).2, (hf01 y).1]⟩⟩ }
    have hK_le : m.real K ≤ ∫ x, fb x ∂m := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono
        ((continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet)
        (fb.integrable m) fun x ↦ ?_
      by_cases hx : x ∈ K
      · simp [fb, hx, hfK hx]
      · simp [fb, hx, (hf01 x).1]
    have hV_int : ∫ x, fb x ∂μ ≤ μ.real V := by
      rw [← integral_indicator_one hV_open.measurableSet]
      refine integral_mono (fb.integrable μ)
        (IntegrableOn.integrable_indicator integrableOn_const hV_open.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ tsupport f
      · simp [fb, hfV hx, (hf01 x).2]
      · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [fb, h0, Set.indicator_nonneg]
    have hreal : m.real K ≤ μ.real V := hK_le.trans ((h fb fun x ↦ (hf01 x).1).trans hV_int)
    have h1 : m K ≤ μ V := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top m K),
        ← ENNReal.ofReal_toReal (measure_ne_top μ V)]
      exact ENNReal.ofReal_le_ofReal hreal
    exact h1.trans hV_le
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨K, hKs, hK_comp, hK_lt⟩ := hs.exists_isCompact_lt_add (measure_ne_top m s)
    (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
  exact hK_lt.le.trans (add_le_add_left ((hcomp K hK_comp).trans (measure_mono hKs)) _)

private def clampCoord (M z : ℝ) : ℝ := max (min z M) (-M)

private lemma continuous_clampCoord (M : ℝ) : Continuous (clampCoord M) := by
  unfold clampCoord; fun_prop

private lemma abs_clampCoord_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clampCoord M z| ≤ M := by
  unfold clampCoord; rw [abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

private lemma abs_sub_clampCoord_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) :
    |z - clampCoord M z| ≤ max (|z| - M) 0 := by
  unfold clampCoord
  rcases lt_trichotomy z (-M) with hz1 | rfl | hz2
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_neg (by linarith),
      abs_of_neg (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [min_eq_left (by linarith), max_self, sub_self, abs_zero, abs_neg, abs_of_nonneg hM,
      sub_self, max_self]
  · rcases le_or_gt z M with hz3 | hz4
    · rw [min_eq_left hz3, max_eq_left (by linarith), sub_self, abs_zero]
      exact le_max_right _ _
    · rw [min_eq_right hz4.le, max_eq_left (by linarith), abs_of_pos (sub_pos.mpr hz4),
        abs_of_pos (hM.trans_lt hz4), max_eq_left (by linarith)]

private lemma tendsto_integral_tailHinge_real {ξ : Measure ℝ}
    (hξ : Integrable id ξ) :
    Tendsto (fun M : ℕ ↦ ∫ z, max (|z| - (M : ℝ)) 0 ∂ξ) atTop (𝓝 0) := by
  have hlim : ∀ z : ℝ, Tendsto (fun M : ℕ ↦ max (|z| - (M : ℝ)) 0) atTop (𝓝 0) := fun z ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |z|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩)
    exact (max_eq_right (sub_nonpos.mpr (hN.trans (Nat.cast_le.mpr hM)))).symm
  simpa using tendsto_integral_of_dominated_convergence (fun z : ℝ ↦ |z|)
    (fun M ↦ (by fun_prop : Continuous fun z : ℝ ↦ max (|z| - (M : ℝ)) 0).aestronglyMeasurable)
    hξ.abs
    (fun M ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (abs_nonneg z))
    (ae_of_all _ hlim)

private lemma setIntegral_fst_eq_snd_of_forall_boundedContinuous_mul_eq_zero
    {π : Measure (ℝ × ℝ)}
    (hfst_int : Integrable (Prod.fst : ℝ × ℝ → ℝ) π)
    (hsnd_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) π)
    (hmart : ∀ h : ℝ →ᵇ ℝ, ∫ p, h p.1 * (p.2 - p.1) ∂π = 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ p in s ×ˢ Set.univ, p.2 ∂π = ∫ x in s, x ∂π.fst := by
  let posPart : ℝ × ℝ → ℝ := fun p ↦ max (p.2 - p.1) 0
  let negPart : ℝ × ℝ → ℝ := fun p ↦ max (p.1 - p.2) 0
  have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ p.2 - p.1) π := hsnd_int.sub hfst_int
  have hpos_int : Integrable posPart π := hdiff_int.pos_part
  have hneg_int : Integrable negPart π := hdiff_int.neg.pos_part.congr
    (ae_of_all _ fun p ↦ by dsimp only [negPart, Pi.neg_apply]; rw [neg_sub])
  let ν₁ : Measure ℝ := (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)).map Prod.fst
  let ν₂ : Measure ℝ := (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)).map Prod.fst
  have : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)) :=
    isFiniteMeasure_withDensity_ofReal hpos_int.hasFiniteIntegral
  have : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)) :=
    isFiniteMeasure_withDensity_ofReal hneg_int.hasFiniteIntegral
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ Prod.fst
  have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ Prod.fst
  have h_wd_int : ∀ (g : ℝ × ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ p, 0 ≤ g p) (h : ℝ →ᵇ ℝ),
      ∫ x, h x ∂((π.withDensity fun p ↦ ENNReal.ofReal (g p)).map Prod.fst) =
        ∫ p, h p.1 * g p ∂π := fun g hg_cont hg_nn h ↦ by
    rw [integral_map measurable_fst.aemeasurable h.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hg_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hg_nn p), smul_eq_mul, mul_comm])
  have hsplit : (fun p : ℝ × ℝ ↦ p.2 - p.1) = fun p ↦ posPart p - negPart p := by
    ext p; dsimp only [posPart, negPart]
    rcases le_total p.1 p.2 with h12 | h21
    · rw [max_eq_left (sub_nonneg.mpr h12), max_eq_right (sub_nonpos.mpr h12)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h21), max_eq_left (sub_nonneg.mpr h21)]; ring
  have hν_eq : ν₁ = ν₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ by
    have hmul_pos : Integrable (fun p : ℝ × ℝ ↦ h p.1 * posPart p) π :=
      (hpos_int.bdd_mul (h.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
    have hmul_neg : Integrable (fun p : ℝ × ℝ ↦ h p.1 * negPart p) π :=
      (hneg_int.bdd_mul (h.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
    rw [h_wd_int posPart (by dsimp only [posPart]; fun_prop) (fun _ ↦ le_max_right _ _) h,
      h_wd_int negPart (by dsimp only [negPart]; fun_prop) (fun _ ↦ le_max_right _ _) h,
      ← sub_eq_zero, ← integral_sub hmul_pos hmul_neg, ← hmart h]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      simpa only [mul_sub] using congrArg (h p.1 * ·) (congrFun hsplit p).symm)
  have hset_eq : ν₁ s = ν₂ s := congrArg (fun m : Measure ℝ ↦ m s) hν_eq
  have hlint_eq : ∀ (g : ℝ × ℝ → ℝ) (hg_nn : ∀ p, 0 ≤ g p) (hg_int : Integrable g π),
      ((π.withDensity fun p ↦ ENNReal.ofReal (g p)).map Prod.fst) s =
        ENNReal.ofReal (∫ p in Prod.fst ⁻¹' s, g p ∂π) := fun g hg_nn hg_int ↦ by
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ fun _ ↦ hg_nn _)]
  rw [hlint_eq posPart (fun _ ↦ le_max_right _ _) hpos_int,
    hlint_eq negPart (fun _ ↦ le_max_right _ _) hneg_int] at hset_eq
  have heq_real := congrArg ENNReal.toReal hset_eq
  have hs_prod : MeasurableSet (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) := measurable_fst hs
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg hs_prod fun _ _ ↦ le_max_right _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs_prod fun _ _ ↦ le_max_right _ _)] at heq_real
  have hsub_eq : ∫ p in Prod.fst ⁻¹' s, (p.2 - p.1) ∂π = 0 := by
    rw [integral_sub (hsnd_int.integrableOn) (hfst_int.integrableOn),
      ← integral_sub (hsnd_int.integrableOn) (hfst_int.integrableOn)]
    have heq_int : ∫ p in Prod.fst ⁻¹' s, (p.2 - p.1) ∂π =
        ∫ p in Prod.fst ⁻¹' s, (posPart p - negPart p) ∂π :=
      setIntegral_congr_fun hs_prod fun p _ ↦ congrFun hsplit p
    rw [heq_int, integral_sub hpos_int.integrableOn hneg_int.integrableOn]
    linarith
  rw [integral_sub hsnd_int.integrableOn hfst_int.integrableOn, sub_eq_zero] at hsub_eq
  have hfst_eq : ∫ p in Prod.fst ⁻¹' s, p.1 ∂π = ∫ x in s, x ∂π.fst := by
    rw [Measure.fst]
    exact (setIntegral_map hs (aestronglyMeasurable_id (α := ℝ)) measurable_fst.aemeasurable).symm
  rw [← Set.prod_univ] at hsub_eq hfst_eq
  exact hsub_eq.trans hfst_eq

private lemma exists_relaxedMartingalePlan_of_approx_seq {L : ℕ}
    {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ} {M α : ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hc_nn : ∀ (l : Fin L) (p : ℝ × ℝ), 0 ≤ c l p)
    (hc_bdd : ∀ (l : Fin L) (p : ℝ × ℝ), c l p ≤ M) (hα_pos : 0 < α)
    (γn : ℕ → Fin L → Measure (ℝ × ℝ)) (εn : ℕ → ℝ)
    (hεn_nn : ∀ n : ℕ, 0 ≤ εn n)
    (hεn_inv : ∀ n : ℕ, εn n ≤ 1 / ((n : ℝ) + 1))
    (hγn_fin : ∀ (n : ℕ) (l : Fin L), IsFiniteMeasure (γn n l))
    (hγn_fst_le : ∀ n : ℕ, ∑ l : Fin L, (γn n l).fst ≤ μ)
    (hγn_snd_le : ∀ n : ℕ, ∑ l : Fin L, (γn n l).snd ≤ ν)
    (hγn_mass : ∀ n : ℕ, ∑ l : Fin L, ((γn n l) Set.univ).toReal ≤ 1)
    (hγn_payoff : ∀ n : ℕ, ∑ l : Fin L, ∫ p, (c l p + (n : ℝ)) ∂(γn n l) = α + (n : ℝ) - εn n)
    (hγn_mart : ∀ (n : ℕ) (l₀ : Fin L) (h : ℝ →ᵇ ℝ),
      |∫ p, h p.1 * (p.2 - p.1) ∂(γn n l₀)| ≤
        2 * ‖h‖ * (α + (n : ℝ)) / (α * ((n : ℝ) + 1) ^ 2)) :
    ∃ γ : Fin L → Measure (ℝ × ℝ), IsRelaxedMartingalePlan μ ν γ ∧ α ≤ relaxedPrimalPayoff c γ := by
  have hμ_prob : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ_int : Integrable id μ := hμν.hasFiniteFirstMoment_left.integrable_id
  have hν_int : Integrable id ν := hμν.hasFiniteFirstMoment_right.integrable_id
  let Km : ℕ → Set (ℝ × ℝ) := fun m ↦ Set.Icc (-(m : ℝ)) (m : ℝ) ×ˢ Set.Icc (-(m : ℝ)) (m : ℝ)
  have hKm_comp : ∀ m : ℕ, IsCompact (Km m) := fun _ ↦ isCompact_Icc.prod isCompact_Icc
  have hKm_mono : Monotone Km := fun _ _ hab ↦
    Set.prod_mono (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hab)) (Nat.cast_le.mpr hab))
      (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hab)) (Nat.cast_le.mpr hab))
  let um : ℕ → ℝ≥0 := fun m ↦
    (μ (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ + ν (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ).toNNReal
  have hum_tend : Tendsto um atTop (𝓝 0) := by
    have h_inter : (⋂ m : ℕ, (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ) = ∅ := by
      ext x; simp only [mem_iInter, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false,
        not_forall, not_not]
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      exact ⟨m, (abs_le.mp hm).1, (abs_le.mp hm).2⟩
    have h1 : Tendsto (fun m : ℕ ↦ μ (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ) atTop (𝓝 0) := by
      rw [← measure_empty (μ := μ), ← h_inter]
      exact tendsto_measure_iInter_atTop
        (fun _ ↦ isClosed_Icc.measurableSet.compl.nullMeasurableSet)
        (fun a b hab ↦ Set.compl_subset_compl.mpr
          (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hab)) (Nat.cast_le.mpr hab)))
        ⟨0, measure_ne_top μ _⟩
    have h2 : Tendsto (fun m : ℕ ↦ ν (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ) atTop (𝓝 0) := by
      rw [← measure_empty (μ := ν), ← h_inter]
      exact tendsto_measure_iInter_atTop
        (fun _ ↦ isClosed_Icc.measurableSet.compl.nullMeasurableSet)
        (fun a b hab ↦ Set.compl_subset_compl.mpr
          (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hab)) (Nat.cast_le.mpr hab)))
        ⟨0, measure_ne_top ν _⟩
    have hsum : Tendsto (fun m : ℕ ↦
        μ (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ + ν (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hsum
  let K_prok : Set (FiniteMeasure (ℝ × ℝ)) :=
    {ξ : FiniteMeasure (ℝ × ℝ) | ξ.mass ≤ 1 ∧ ∀ m : ℕ, ξ (Km m)ᶜ ≤ um m}
  have hK_prok_comp : IsCompact K_prok :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le 1 hum_tend hKm_comp (.inr hKm_mono)
  let seqFin : ℕ → Fin L → FiniteMeasure (ℝ × ℝ) := fun n l ↦ ⟨γn n l, hγn_fin n l⟩
  have hseq_mem : ∀ n : ℕ, seqFin n ∈ Set.univ.pi fun _ : Fin L ↦ K_prok := by
    intro n l _
    refine ⟨?_, fun m ↦ ?_⟩
    · have hle1 := (Finset.single_le_sum (fun k _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ l)).trans (hγn_mass n)
      have : IsFiniteMeasure (γn n l) := hγn_fin n l
      simp only [seqFin, FiniteMeasure.mass, FiniteMeasure.mk_apply]
      rw [← NNReal.coe_le_coe, NNReal.coe_one]
      exact hle1
    · have hsub : (Km m)ᶜ ⊆ (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ ×ˢ Set.univ ∪
          Set.univ ×ˢ (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ := by
        rintro ⟨x, y⟩ hp
        by_cases hx : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
        · exact Or.inr ⟨trivial, fun hy ↦ hp ⟨hx, hy⟩⟩
        · exact Or.inl ⟨hx, trivial⟩
      have h1 : (γn n l) (Km m)ᶜ ≤ (γn n l).fst (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ +
          (γn n l).snd (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ := by
        rw [Measure.fst_apply isClosed_Icc.measurableSet.compl,
          Measure.snd_apply isClosed_Icc.measurableSet.compl, ← Set.prod_univ, ← Set.univ_prod]
        exact (measure_mono hsub).trans (measure_union_le _ _)
      have h2 : (γn n l).fst ≤ μ :=
        (Finset.single_le_sum (fun k _ ↦ Measure.zero_le _)
          (Finset.mem_univ l)).trans (hγn_fst_le n)
      have h3 : (γn n l).snd ≤ ν :=
        (Finset.single_le_sum (fun k _ ↦ Measure.zero_le _)
          (Finset.mem_univ l)).trans (hγn_snd_le n)
      have h4 := h1.trans (add_le_add (Measure.le_iff.mp h2 _ isClosed_Icc.measurableSet.compl)
        (Measure.le_iff.mp h3 _ isClosed_Icc.measurableSet.compl))
      have : IsFiniteMeasure (γn n l) := hγn_fin n l
      simp only [seqFin, FiniteMeasure.mk_apply]
      exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        h4
  have : CompactSpace K_prok := isCompact_iff_compactSpace.mp hK_prok_comp
  let embed : K_prok → ℝ × ProbabilityMeasure (ℝ × ℝ) := fun ξ ↦
    ((ξ.1.mass : ℝ),
     ⟨(ENNReal.ofReal ((ξ.1.mass : ℝ) + 1))⁻¹ •
        ((ξ.1 : Measure (ℝ × ℝ)) + Measure.dirac (0 : ℝ × ℝ)),
      ⟨by
        have : IsFiniteMeasure (ξ.1 : Measure (ℝ × ℝ)) := ξ.1.prop
        have hmass_eq : ((ξ.1 : Measure (ℝ × ℝ)) + Measure.dirac (0 : ℝ × ℝ)) Set.univ =
            ENNReal.ofReal ((ξ.1.mass : ℝ) + 1) := by
          rw [add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
            ENNReal.ofReal_add NNReal.zero_le_coe zero_le_one,
            ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal, FiniteMeasure.ennreal_mass]
        rw [smul_apply, hmass_eq, smul_eq_mul,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            ENNReal.ofReal_ne_top]⟩⟩)
  have hembed_cont : Continuous embed := by
    refine Continuous.prodMk
      (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_subtype_val))
      (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr fun F ↦ ?_)
    have heq : ∀ ξ : K_prok, ∫ p, F p ∂((embed ξ).2 : Measure (ℝ × ℝ)) =
        ((ξ.1.mass : ℝ) + 1)⁻¹ * ((∫ p, F p ∂(ξ.1 : Measure (ℝ × ℝ))) + F 0) := fun ξ ↦ by
      have : IsFiniteMeasure (ξ.1 : Measure (ℝ × ℝ)) := ξ.1.prop
      dsimp only [embed, ProbabilityMeasure.coe_mk]
      rw [integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        integral_add_measure (F.integrable _) (F.integrable _), integral_dirac]
    refine Continuous.congr ?_ fun ξ ↦ (heq ξ).symm
    refine Continuous.mul (Continuous.inv₀
      ((NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_subtype_val)).add
        continuous_const) fun ξ ↦ by positivity) ?_
    exact ((FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id F).comp
      continuous_subtype_val).add continuous_const
  have hembed_inj : Function.Injective embed := by
    intro ξ₁ ξ₂ h
    have hm_eq : (ξ₁.1.mass : ℝ) = (ξ₂.1.mass : ℝ) := congrArg Prod.fst h
    have hp_eq : ((embed ξ₁).2 : Measure (ℝ × ℝ)) = ((embed ξ₂).2 : Measure (ℝ × ℝ)) :=
      congrArg (fun z ↦ (z.2 : Measure (ℝ × ℝ))) h
    dsimp only [embed, ProbabilityMeasure.coe_mk] at hp_eq
    rw [hm_eq] at hp_eq
    let c : ℝ≥0∞ := (ENNReal.ofReal ((ξ₂.1.mass : ℝ) + 1))⁻¹
    have hc_ne0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    have hc_net : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hsum_eq : (ξ₁.1 : Measure (ℝ × ℝ)) + Measure.dirac (0 : ℝ × ℝ) =
        (ξ₂.1 : Measure (ℝ × ℝ)) + Measure.dirac (0 : ℝ × ℝ) := by
      have h1 := congrArg (c⁻¹ • ·) hp_eq
      rwa [smul_smul, smul_smul, ENNReal.inv_mul_cancel hc_ne0 hc_net, one_smul, one_smul] at h1
    ext s hs
    have hs_eq := congrArg (fun m : Measure (ℝ × ℝ) ↦ m s) hsum_eq
    simp only [add_apply] at hs_eq
    exact (ENNReal.add_left_inj (measure_ne_top (Measure.dirac (0 : ℝ × ℝ)) s)).mp hs_eq
  have : FirstCountableTopology K_prok :=
    (hembed_cont.isClosedEmbedding hembed_inj).isInducing.firstCountableTopology
  let seqSub : ℕ → Fin L → K_prok := fun n l ↦ ⟨seqFin n l, hseq_mem n l trivial⟩
  obtain ⟨γ_lim_sub, -, φ_sub, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq fun n ↦ Set.mem_univ (seqSub n)
  let γ_lim_fin : Fin L → FiniteMeasure (ℝ × ℝ) := fun l ↦ (γ_lim_sub l).1
  let γ : Fin L → Measure (ℝ × ℝ) := fun l ↦ (γ_lim_fin l : Measure (ℝ × ℝ))
  have hγ_fin : ∀ l : Fin L, IsFiniteMeasure (γ l) := fun l ↦ (γ_lim_fin l).prop
  have hγ_tend : ∀ l : Fin L,
      Tendsto (fun k ↦ seqFin (φ_sub k) l) atTop (𝓝 (γ_lim_fin l)) := fun l ↦
    continuous_subtype_val.tendsto (γ_lim_sub l) |>.comp
      ((continuous_apply l).tendsto γ_lim_sub |>.comp hφ_tend)
  -- Step C: Verify `IsRelaxedMartingalePlan μ ν γ` and `relaxedPrimalPayoff c γ ≥ α`.
  have hsum_tend : ∀ (g : Fin L → ℕ → ℝ) (y : Fin L → ℝ),
      (∀ l : Fin L, Tendsto (g l) atTop (𝓝 (y l))) →
      Tendsto (fun k ↦ ∑ l : Fin L, g l k) atTop (𝓝 (∑ l : Fin L, y l)) := by
    intro g y hg
    refine Finset.induction_on Finset.univ (by simp) fun l s hls ih ↦ ?_
    simp only [Finset.sum_insert hls]
    exact (hg l).add ih
  have hγ_fst_le : ∑ l : Fin L, (γ l).fst ≤ μ := by
    refine measure_le_of_forall_boundedContinuous_nonneg_integral_le fun f hf_nn ↦ ?_
    let F : (ℝ × ℝ) →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
    have hlim : Tendsto (fun k ↦ ∑ l : Fin L, ∫ x, f x ∂(γn (φ_sub k) l).fst) atTop
        (𝓝 (∑ l : Fin L, ∫ x, f x ∂(γ l).fst)) := by
      refine hsum_tend _ _ fun l ↦ ?_
      have : IsFiniteMeasure (γ l) := hγ_fin l
      simpa [F, seqFin, Measure.fst,
        integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
        using (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hγ_tend l)) F
    rw [integral_finsetSum_measure fun l _ ↦ by
      have : IsFiniteMeasure (γ l) := hγ_fin l
      have : IsFiniteMeasure (γ l).fst := Measure.isFiniteMeasure_map _ Prod.fst
      exact f.integrable _]
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [← integral_finsetSum_measure fun l _ ↦ by
      have : IsFiniteMeasure (γn (φ_sub k) l) := hγn_fin (φ_sub k) l
      have : IsFiniteMeasure (γn (φ_sub k) l).fst := Measure.isFiniteMeasure_map _ Prod.fst
      exact f.integrable _]
    exact integral_mono_measure (hγn_fst_le (φ_sub k)) (ae_of_all _ hf_nn) (f.integrable μ)
  have hγ_snd_le : ∑ l : Fin L, (γ l).snd ≤ ν := by
    refine measure_le_of_forall_boundedContinuous_nonneg_integral_le fun g hg_nn ↦ ?_
    let G : (ℝ × ℝ) →ᵇ ℝ := g.compContinuous ⟨Prod.snd, continuous_snd⟩
    have hlim : Tendsto (fun k ↦ ∑ l : Fin L, ∫ y, g y ∂(γn (φ_sub k) l).snd) atTop
        (𝓝 (∑ l : Fin L, ∫ y, g y ∂(γ l).snd)) := by
      refine hsum_tend _ _ fun l ↦ ?_
      have : IsFiniteMeasure (γ l) := hγ_fin l
      simpa [G, seqFin, Measure.snd,
        integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
        using (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hγ_tend l)) G
    rw [integral_finsetSum_measure fun l _ ↦ by
      have : IsFiniteMeasure (γ l) := hγ_fin l
      have : IsFiniteMeasure (γ l).snd := Measure.isFiniteMeasure_map _ Prod.snd
      exact g.integrable _]
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [← integral_finsetSum_measure fun l _ ↦ by
      have : IsFiniteMeasure (γn (φ_sub k) l) := hγn_fin (φ_sub k) l
      have : IsFiniteMeasure (γn (φ_sub k) l).snd := Measure.isFiniteMeasure_map _ Prod.snd
      exact g.integrable _]
    exact integral_mono_measure (hγn_snd_le (φ_sub k)) (ae_of_all _ hg_nn) (g.integrable ν)
  have hmass_tend : Tendsto (fun k ↦ ∑ l : Fin L, ((γn (φ_sub k) l) Set.univ).toReal) atTop
      (𝓝 (∑ l : Fin L, ((γ l) Set.univ).toReal)) := by
    refine hsum_tend _ _ fun l ↦ ?_
    have : IsFiniteMeasure (γ l) := hγ_fin l
    simpa [seqFin, FunLike.coe_one, Pi.one_apply, integral_const,
      Measure.real, smul_eq_mul, mul_one] using
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hγ_tend l)) 1
  have hpay_tend : Tendsto (fun k ↦ ∑ l : Fin L, ∫ p, c l p ∂(γn (φ_sub k) l)) atTop
      (𝓝 (∑ l : Fin L, ∫ p, c l p ∂(γ l))) := by
    refine hsum_tend _ _ fun l ↦ ?_
    let cb : (ℝ × ℝ) →ᵇ ℝ :=
      { toFun := c l
        continuous_toFun := hc l
        map_bounded' := ⟨M, fun p q ↦ by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hc_nn l p, hc_bdd l q], by linarith [hc_bdd l p, hc_nn l q]⟩⟩ }
    exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hγ_tend l)) cb
  have hcontr : ∀ k : ℕ,
      (φ_sub k : ℝ) * (1 - ∑ l : Fin L, ((γn (φ_sub k) l) Set.univ).toReal) =
        (∑ l : Fin L, ∫ p, c l p ∂(γn (φ_sub k) l)) - α + εn (φ_sub k) := fun k ↦ by
    have h1 := hγn_payoff (φ_sub k)
    have ht : ∀ l : Fin L, ∫ p, (c l p + (φ_sub k : ℝ)) ∂(γn (φ_sub k) l) =
        (∫ p, c l p ∂(γn (φ_sub k) l)) +
          (φ_sub k : ℝ) * ((γn (φ_sub k) l) Set.univ).toReal := fun l ↦ by
      have : IsFiniteMeasure (γn (φ_sub k) l) := hγn_fin (φ_sub k) l
      rw [integral_add (Integrable.of_bound (hc l).aestronglyMeasurable M
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hc_nn l p)]; exact hc_bdd l p))
        (integrable_const _)]
      simp [integral_const, Measure.real, mul_comm]
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    linarith
  have hγ_mass_eq : ∑ l : Fin L, ((γ l) Set.univ).toReal = 1 := by
    have hle1 : ∑ l : Fin L, ((γ l) Set.univ).toReal ≤ 1 :=
      le_of_tendsto hmass_tend (Filter.Eventually.of_forall fun k ↦ hγn_mass (φ_sub k))
    have hge1 : 1 ≤ ∑ l : Fin L, ((γ l) Set.univ).toReal := by
      by_contra hlt1; push Not at hlt1
      have hdiff_pos : 0 < 1 - ∑ l : Fin L, ((γ l) Set.univ).toReal := sub_pos.mpr hlt1
      have hφ_top : Tendsto (fun k : ℕ ↦ (φ_sub k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      have hdiff_tend : Tendsto (fun k ↦ 1 - ∑ l : Fin L, ((γn (φ_sub k) l) Set.univ).toReal)
          atTop (𝓝 (1 - ∑ l : Fin L, ((γ l) Set.univ).toReal)) :=
        tendsto_const_nhds.sub hmass_tend
      have hlhs_top : Tendsto (fun k ↦
          (φ_sub k : ℝ) * (1 - ∑ l : Fin L, ((γn (φ_sub k) l) Set.univ).toReal))
          atTop atTop :=
        Tendsto.atTop_mul_pos hdiff_pos hφ_top hdiff_tend
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        ((hpay_tend.sub (tendsto_const_nhds (x := α))).eventually
          (Metric.ball_mem_nhds _ zero_lt_one))
      let B : ℝ := max (((∑ l : Fin L, ∫ p, c l p ∂(γ l)) - α) + 2)
        ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
          fun i ↦ (∑ l : Fin L, ∫ p, c l p ∂(γn (φ_sub i) l)) - α)
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hlhs_top.eventually_gt_atTop (B + 1))
      have hb : (∑ l : Fin L, ∫ p, c l p ∂(γn (φ_sub k) l)) - α ≤ B := by
        rcases le_or_gt N₀ k with hkN | hkN
        · have hd := hN₀ k hkN
          rw [Real.dist_eq] at hd
          have hsub_le := (abs_sub_le_iff.mp hd.le).1
          linarith [le_max_left (((∑ l : Fin L, ∫ p, c l p ∂(γ l)) - α) + 2)
            ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
              fun i ↦ (∑ l : Fin L, ∫ p, c l p ∂(γn (φ_sub i) l)) - α)]
        · exact (Finset.le_sup' (fun i ↦ (∑ l : Fin L, ∫ p, c l p ∂(γn (φ_sub i) l)) - α)
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkN))).trans (le_max_right _ _)
      have hck := hcontr k
      have hεk := hεn_inv (φ_sub k)
      have hone : (1 : ℝ) / ((φ_sub k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (φ_sub k)]
      have hk0 := hk k le_rfl
      rw [hck] at hk0
      linarith
    exact le_antisymm hle1 hge1
  have hmeas_eq_of_le : ∀ {m₁ m₂ : Measure ℝ}, IsFiniteMeasure m₁ → IsFiniteMeasure m₂ →
      m₁ ≤ m₂ → m₁ Set.univ = 1 → m₂ Set.univ = 1 → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ hle hu₁ hu₂
    refine Measure.ext fun s hs ↦ ?_
    have hle_s := Measure.le_iff.mp hle s hs
    have hle_c := Measure.le_iff.mp hle sᶜ hs.compl
    have hadd1 : m₁ s + m₁ sᶜ = 1 := by rw [← hu₁, ← measure_add_measure_compl hs]
    have hadd2 : m₂ s + m₂ sᶜ = 1 := by rw [← hu₂, ← measure_add_measure_compl hs]
    have hfin1 : m₁ s ≠ ⊤ := measure_ne_top m₁ s
    have hfin2 : m₂ s ≠ ⊤ := measure_ne_top m₂ s
    have hfin3 : m₂ sᶜ ≠ ⊤ := measure_ne_top m₂ sᶜ
    have hreal1 : (m₁ s).toReal + (m₁ sᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add hfin1 (measure_ne_top m₁ sᶜ), hadd1, ENNReal.toReal_one]
    have hreal2 : (m₂ s).toReal + (m₂ sᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add hfin2 hfin3, hadd2, ENNReal.toReal_one]
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
    congr 1; linarith [ENNReal.toReal_mono hfin2 hle_s, ENNReal.toReal_mono hfin3 hle_c]
  have hsum_eval : ∀ {α : Type} [MeasurableSpace α] (m : Fin L → Measure α) (t : Set α),
      (∑ l : Fin L, m l) t = ∑ l : Fin L, m l t := by
    intro α _ m t
    refine Finset.induction_on Finset.univ (by simp) fun l s hls ih ↦ ?_
    simp [Finset.sum_insert hls, ih]
  have hγ_fst_eq : ∑ l : Fin L, (γ l).fst = μ := by
    refine hmeas_eq_of_le inferInstance inferInstance hγ_fst_le ?_ measure_univ
    rw [hsum_eval (fun l ↦ (γ l).fst), ← ENNReal.ofReal_one, ← hγ_mass_eq,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have : IsFiniteMeasure (γ l) := hγ_fin l
    rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hγ_snd_eq : ∑ l : Fin L, (γ l).snd = ν := by
    refine hmeas_eq_of_le inferInstance inferInstance hγ_snd_le ?_ measure_univ
    rw [hsum_eval (fun l ↦ (γ l).snd), ← ENNReal.ofReal_one, ← hγ_mass_eq,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have : IsFiniteMeasure (γ l) := hγ_fin l
    rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hγ_mart : ∀ l : Fin L, IsFiniteMartingaleTransport (γ l) := by
    intro l
    have : IsFiniteMeasure (γ l) := hγ_fin l
    have hfst_l_le : (γ l).fst ≤ μ :=
      (Finset.single_le_sum (fun k _ ↦ Measure.zero_le _) (Finset.mem_univ l)).trans hγ_fst_le
    have hsnd_l_le : (γ l).snd ≤ ν :=
      (Finset.single_le_sum (fun k _ ↦ Measure.zero_le _) (Finset.mem_univ l)).trans hγ_snd_le
    have hcoup_l : TauCeti.IsCoupling (γ l) (γ l).fst (γ l).snd := ⟨rfl, rfl⟩
    have hfst_l_int : Integrable (Prod.fst : ℝ × ℝ → ℝ) (γ l) :=
      hcoup_l.integrable_comp_fst (hμ_int.mono_measure hfst_l_le)
    have hsnd_l_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) (γ l) :=
      hcoup_l.integrable_comp_snd (hν_int.mono_measure hsnd_l_le)
    rw [isFiniteMartingaleTransport_iff, isMartingaleCouplingMeasure_iff_forall_setIntegral_eq]
    refine ⟨hcoup_l, Measure.isFiniteMeasure_map _ Prod.fst,
      hμ_int.mono_measure hfst_l_le, hν_int.mono_measure hsnd_l_le, fun s hs ↦ ?_⟩
    refine setIntegral_fst_eq_snd_of_forall_boundedContinuous_mul_eq_zero hfst_l_int hsnd_l_int
      (fun h ↦ ?_) hs
    have htail_bound : ∀ {ξ : Measure (ℝ × ℝ)} [IsFiniteMeasure ξ],
        ξ.fst ≤ μ → ξ.snd ≤ ν → ∀ M₀ : ℕ,
        |∫ p, h p.1 * (p.2 - p.1) ∂ξ -
          ∫ p, h p.1 * (clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1) ∂ξ| ≤
          ‖h‖ * (∫ z, max (|z| - (M₀ : ℝ)) 0 ∂μ + ∫ z, max (|z| - (M₀ : ℝ)) 0 ∂ν) := by
      intro ξ _ hξ1 hξ2 M₀
      have hcoup : TauCeti.IsCoupling ξ ξ.fst ξ.snd := ⟨rfl, rfl⟩
      have hf1 : Integrable (fun p : ℝ × ℝ ↦ h p.1 * (p.2 - p.1)) ξ :=
        (((hcoup.integrable_comp_snd (hν_int.mono_measure hξ2)).sub
          (hcoup.integrable_comp_fst (hμ_int.mono_measure hξ1))).bdd_mul
          (h.continuous.comp continuous_fst).aestronglyMeasurable
          (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
      have hf2 : Integrable (fun p : ℝ × ℝ ↦
          h p.1 * (clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1)) ξ :=
        Integrable.of_bound
          ((h.continuous.comp continuous_fst).mul
            ((continuous_clampCoord M₀).comp continuous_snd |>.sub
              ((continuous_clampCoord M₀).comp continuous_fst))).aestronglyMeasurable
          (‖h‖ * (2 * (M₀ : ℝ))) (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul (h.norm_coe_le_norm p.1) ?_ (abs_nonneg _) (norm_nonneg _)
            calc |clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1|
                ≤ |clampCoord (M₀ : ℝ) p.2| + |clampCoord (M₀ : ℝ) p.1| := abs_sub _ _
              _ ≤ (M₀ : ℝ) + (M₀ : ℝ) := add_le_add
                  (abs_clampCoord_le (Nat.cast_nonneg M₀) p.2)
                  (abs_clampCoord_le (Nat.cast_nonneg M₀) p.1)
              _ = 2 * (M₀ : ℝ) := by ring)
      have hhinge_cont : Continuous (fun z : ℝ ↦ max (|z| - (M₀ : ℝ)) 0) := by fun_prop
      have hhinge_μ : Integrable (fun z : ℝ ↦ max (|z| - (M₀ : ℝ)) 0) μ :=
        (hμ_int.abs.add (integrable_const (M₀ : ℝ))).mono' hhinge_cont.aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            change max (|z| - (M₀ : ℝ)) 0 ≤ |z| + (M₀ : ℝ)
            exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
              (add_nonneg (abs_nonneg z) (Nat.cast_nonneg M₀)))
      have hhinge_ν : Integrable (fun z : ℝ ↦ max (|z| - (M₀ : ℝ)) 0) ν :=
        (hν_int.abs.add (integrable_const (M₀ : ℝ))).mono' hhinge_cont.aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            change max (|z| - (M₀ : ℝ)) 0 ≤ |z| + (M₀ : ℝ)
            exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
              (add_nonneg (abs_nonneg z) (Nat.cast_nonneg M₀)))
      rw [← integral_sub hf1 hf2]
      calc |∫ p, (h p.1 * (p.2 - p.1) -
              h p.1 * (clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1)) ∂ξ|
          ≤ ∫ p, |h p.1 * (p.2 - p.1) -
              h p.1 * (clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1)| ∂ξ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p, ‖h‖ * (max (|p.1| - (M₀ : ℝ)) 0 + max (|p.2| - (M₀ : ℝ)) 0) ∂ξ := by
            refine integral_mono (hf1.sub hf2).abs
              (((hcoup.integrable_comp_fst (hhinge_μ.mono_measure hξ1)).add
                (hcoup.integrable_comp_snd (hhinge_ν.mono_measure hξ2))).const_mul _) fun p ↦ ?_
            rw [show h p.1 * (p.2 - p.1) -
                h p.1 * (clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1) =
                h p.1 * ((p.2 - clampCoord (M₀ : ℝ) p.2) - (p.1 - clampCoord (M₀ : ℝ) p.1))
                by ring, abs_mul]
            refine mul_le_mul (h.norm_coe_le_norm p.1) ?_ (abs_nonneg _) (norm_nonneg _)
            calc |(p.2 - clampCoord (M₀ : ℝ) p.2) - (p.1 - clampCoord (M₀ : ℝ) p.1)|
                ≤ |p.2 - clampCoord (M₀ : ℝ) p.2| + |p.1 - clampCoord (M₀ : ℝ) p.1| := abs_sub _ _
              _ ≤ max (|p.1| - (M₀ : ℝ)) 0 + max (|p.2| - (M₀ : ℝ)) 0 := by
                  linarith [abs_sub_clampCoord_le (Nat.cast_nonneg M₀) p.1,
                    abs_sub_clampCoord_le (Nat.cast_nonneg M₀) p.2]
        _ = ‖h‖ * (∫ p, max (|p.1| - (M₀ : ℝ)) 0 ∂ξ + ∫ p, max (|p.2| - (M₀ : ℝ)) 0 ∂ξ) := by
            rw [integral_const_mul, integral_add
              (hcoup.integrable_comp_fst (hhinge_μ.mono_measure hξ1))
              (hcoup.integrable_comp_snd (hhinge_ν.mono_measure hξ2))]
        _ ≤ ‖h‖ * (∫ z, max (|z| - (M₀ : ℝ)) 0 ∂μ + ∫ z, max (|z| - (M₀ : ℝ)) 0 ∂ν) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg _)
            · rw [hcoup.integral_comp_fst hhinge_cont.aestronglyMeasurable]
              exact integral_mono_measure hξ1 (ae_of_all _ fun _ ↦ le_max_right _ _) hhinge_μ
            · rw [hcoup.integral_comp_snd hhinge_cont.aestronglyMeasurable]
              exact integral_mono_measure hξ2 (ae_of_all _ fun _ ↦ le_max_right _ _) hhinge_ν
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    have htail_lim : Tendsto (fun M₀ : ℕ ↦
        ‖h‖ * (∫ z, max (|z| - (M₀ : ℝ)) 0 ∂μ + ∫ z, max (|z| - (M₀ : ℝ)) 0 ∂ν))
        atTop (𝓝 0) := by
      simpa using ((tendsto_integral_tailHinge_real hμ_int).add
        (tendsto_integral_tailHinge_real hν_int)).const_mul ‖h‖
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (htail_lim.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
    have hbnd_pt : ∀ p : ℝ × ℝ,
        |h p.1 * (clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1)| ≤ ‖h‖ * (2 * (M₀ : ℝ)) :=
      fun p ↦ by
        rw [abs_mul]
        refine mul_le_mul (h.norm_coe_le_norm p.1) ?_ (abs_nonneg _) (norm_nonneg _)
        calc |clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1|
            ≤ |clampCoord (M₀ : ℝ) p.2| + |clampCoord (M₀ : ℝ) p.1| := abs_sub _ _
          _ ≤ (M₀ : ℝ) + (M₀ : ℝ) := add_le_add
              (abs_clampCoord_le (Nat.cast_nonneg M₀) p.2)
              (abs_clampCoord_le (Nat.cast_nonneg M₀) p.1)
          _ = 2 * (M₀ : ℝ) := by ring
    let FM : (ℝ × ℝ) →ᵇ ℝ :=
      { toFun := fun p ↦ h p.1 * (clampCoord (M₀ : ℝ) p.2 - clampCoord (M₀ : ℝ) p.1)
        continuous_toFun := (h.continuous.comp continuous_fst).mul
          ((continuous_clampCoord M₀).comp continuous_snd |>.sub
            ((continuous_clampCoord M₀).comp continuous_fst))
        map_bounded' := ⟨2 * (‖h‖ * (2 * (M₀ : ℝ))), fun p q ↦ by
          rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hbnd_pt p, hbnd_pt q])⟩ }
    have hweak := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hγ_tend l)) FM
    have hmart_lim : Tendsto (fun k : ℕ ↦ 2 * ‖h‖ * (α + (φ_sub k : ℝ)) /
        (α * ((φ_sub k : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
      have hφ_top : Tendsto (fun k : ℕ ↦ (φ_sub k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      have hrew : (fun k : ℕ ↦ 2 * ‖h‖ * (α + (φ_sub k : ℝ)) / (α * ((φ_sub k : ℝ) + 1) ^ 2)) =
          fun k : ℕ ↦ (2 * ‖h‖ / α) * ((α - 1) / ((φ_sub k : ℝ) + 1) ^ 2 +
            1 / ((φ_sub k : ℝ) + 1)) := by
        ext k; field_simp [hα_pos.ne', show ((φ_sub k : ℝ) + 1) ≠ 0 by positivity]; ring
      rw [hrew]
      have h1 : Tendsto (fun k : ℕ ↦ (φ_sub k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 hφ_top
      have h2 : Tendsto (fun k : ℕ ↦ ((φ_sub k : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
      have h3 := ((tendsto_const_nhds (x := α - 1)).div_atTop h2).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1)
      simpa using h3.const_mul (2 * ‖h‖ / α)
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hweak (ε / 6) (by linarith)
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp
      (hmart_lim.eventually (gt_mem_nhds (by linarith : 0 < ε / 6)))
    let k := max k₁ k₂
    have : IsFiniteMeasure (γn (φ_sub k) l) := hγn_fin (φ_sub k) l
    have h1 := htail_bound hfst_l_le hsnd_l_le M₀
    have h2 := htail_bound
      ((Finset.single_le_sum (fun j _ ↦ Measure.zero_le _)
        (Finset.mem_univ l)).trans (hγn_fst_le (φ_sub k)))
      ((Finset.single_le_sum (fun j _ ↦ Measure.zero_le _)
        (Finset.mem_univ l)).trans (hγn_snd_le (φ_sub k))) M₀
    have h3 : |∫ p, FM p ∂(γn (φ_sub k) l) - ∫ p, FM p ∂(γ l)| < ε / 6 := by
      simpa [seqFin, Real.dist_eq] using hk₁ k (le_max_left _ _)
    have h4 : |∫ p, h p.1 * (p.2 - p.1) ∂(γn (φ_sub k) l)| < ε / 6 :=
      (hγn_mart (φ_sub k) l h).trans_lt (hk₂ k (le_max_right _ _))
    have h5 := hM₀ M₀ le_rfl
    have htri : |∫ p, h p.1 * (p.2 - p.1) ∂(γ l)| ≤
        |∫ p, h p.1 * (p.2 - p.1) ∂(γ l) - ∫ p, FM p ∂(γ l)| +
        |∫ p, FM p ∂(γn (φ_sub k) l) - ∫ p, FM p ∂(γ l)| +
        |∫ p, FM p ∂(γn (φ_sub k) l) - ∫ p, h p.1 * (p.2 - p.1) ∂(γn (φ_sub k) l)| +
        |∫ p, h p.1 * (p.2 - p.1) ∂(γn (φ_sub k) l)| := by
      have ha := abs_sub_le (∫ p, h p.1 * (p.2 - p.1) ∂(γ l)) (∫ p, FM p ∂(γ l)) 0
      have hb := abs_sub_le (∫ p, FM p ∂(γ l)) (∫ p, FM p ∂(γn (φ_sub k) l)) 0
      have hc0 := abs_sub_le (∫ p, FM p ∂(γn (φ_sub k) l))
        (∫ p, h p.1 * (p.2 - p.1) ∂(γn (φ_sub k) l)) 0
      simp only [sub_zero] at ha hb hc0
      rw [abs_sub_comm (∫ p, FM p ∂(γ l)) (∫ p, FM p ∂(γn (φ_sub k) l))] at hb
      linarith
    simp only [FM, BoundedContinuousFunction.coe_mk] at h3 htri
    rw [abs_sub_comm] at h2
    linarith
  have hγ_plan : IsRelaxedMartingalePlan μ ν γ := by
    rw [isRelaxedMartingalePlan_iff]
    refine ⟨?_, hγ_mart⟩
    have hsum_mart : IsFiniteMartingaleTransport (∑ l : Fin L, γ l) :=
      IsFiniteMartingaleTransport.finset_sum Finset.univ fun l _ ↦ hγ_mart l
    have hfst_sum : (∑ l : Fin L, γ l).fst = ∑ l : Fin L, (γ l).fst :=
      Measure.ext fun s hs ↦ by
        rw [Measure.fst_apply hs, hsum_eval γ, hsum_eval (fun l ↦ (γ l).fst)]
        simp [Measure.fst_apply hs]
    have hsnd_sum : (∑ l : Fin L, γ l).snd = ∑ l : Fin L, (γ l).snd :=
      Measure.ext fun s hs ↦ by
        rw [Measure.snd_apply hs, hsum_eval γ, hsum_eval (fun l ↦ (γ l).snd)]
        simp [Measure.snd_apply hs]
    rw [isFiniteMartingaleTransport_iff, hfst_sum, hsnd_sum, hγ_fst_eq, hγ_snd_eq] at hsum_mart
    exact hsum_mart
  have hε_tend : Tendsto (fun k : ℕ ↦ εn (φ_sub k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ hεn_nn (φ_sub k)) (fun k ↦ hεn_inv (φ_sub k)) ?_
    have hφ_top : Tendsto (fun k : ℕ ↦ (φ_sub k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 hφ_top)
  have hpay_ge : α ≤ relaxedPrimalPayoff c γ := by
    rw [relaxedPrimalPayoff_apply]
    have hlim_sub : Tendsto (fun k : ℕ ↦ α - εn (φ_sub k)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.sub hε_tend
    exact le_of_tendsto_of_tendsto' hlim_sub hpay_tend fun k ↦ by
      have hck := hcontr k
      have h1 := hγn_mass (φ_sub k)
      have hnonneg : 0 ≤ (φ_sub k : ℝ) * (1 - ∑ l : Fin L, ((γn (φ_sub k) l) Set.univ).toReal) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)
      linarith
  exact ⟨γ, hγ_plan, hpay_ge⟩

private lemma relaxedPrimalValue_eq_relaxedDualValue_of_bounded {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ} {M : ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hc_nn : ∀ (l : Fin L) (p : ℝ × ℝ), 0 ≤ c l p)
    (hc_bdd : ∀ (l : Fin L) (p : ℝ × ℝ), c l p ≤ M) (hM : 0 ≤ M) :
    relaxedPrimalValue c μ ν = relaxedDualValue c μ ν := by
  have : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y :=
    ⟨fun _ ↦ (L : ℝ) * M, 0, continuous_const, continuous_const,
      integrable_const _, integrable_const (0 : ℝ), fun x y ↦ by
        calc ∑ l : Fin L, |c l (x, y)|
            = ∑ l : Fin L, c l (x, y) :=
              Finset.sum_congr rfl fun l _ ↦ abs_of_nonneg (hc_nn l (x, y))
          _ ≤ ∑ _ : Fin L, M := Finset.sum_le_sum fun l _ ↦ hc_bdd l (x, y)
          _ = (L : ℝ) * M + (0 : ℝ → ℝ) y := by simp⟩
  refine le_antisymm (relaxedPrimalValue_le_relaxedDualValue hc hμν hdom) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨α, hP_lt, hα_lt⟩ := exists_between hlt
  have hα_pos : 0 < α := by
    obtain ⟨γ₀, hγ₀⟩ := exists_isRelaxedMartingalePlan_of_convexOrder (L := L) hμν
    have h0 : 0 ≤ relaxedPrimalPayoff c γ₀ := by
      rw [relaxedPrimalPayoff_apply]
      exact Finset.sum_nonneg fun l _ ↦ integral_nonneg fun p ↦ hc_nn l p
    exact h0.trans_lt ((le_relaxedPrimalValue hc hdom hγ₀).trans_lt hP_lt)
  obtain ⟨γn, εn, hεn_nn, _, hεn_inv, hγn_fin, hγn_fst_le, hγn_snd_le,
      hγn_mass, hγn_payoff, hγn_mart⟩ :=
    exists_approx_martingale_plan_of_bounded hc hμν hc_nn hc_bdd hM hα_pos hα_lt
  obtain ⟨γ, hγ_plan, hpay_ge⟩ :=
    exists_relaxedMartingalePlan_of_approx_seq hc hμν hc_nn hc_bdd hα_pos γn εn
      hεn_nn hεn_inv hγn_fin hγn_fst_le hγn_snd_le hγn_mass hγn_payoff hγn_mart
  linarith [le_relaxedPrimalValue hc hdom hγ_plan]

/-- **Strong duality** `\overline{P}_c = \overline{D}_c` for vectorial relaxed martingale
transports under continuous `L¹`-dominated payoff vectors and `ConvexOrder μ ν`
(Proposition 2.1, `\label{duality2}` of `arXiv:2310.14473v2`). -/
theorem relaxedPrimalValue_eq_relaxedDualValue {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    relaxedPrimalValue c μ ν = relaxedDualValue c μ ν := by
  have hμ_prob : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  obtain ⟨v₀, w₀, hv₀_c, hw₀_c, hv₀_i, hw₀_i, hle₀⟩ := hdom
  let v : ℝ → ℝ := fun x ↦ max (v₀ x) 0
  let w : ℝ → ℝ := fun y ↦ max (w₀ y) 0
  have hv_c : Continuous v := hv₀_c.max continuous_const
  have hw_c : Continuous w := hw₀_c.max continuous_const
  have hv_i : Integrable v μ := hv₀_i.pos_part
  have hw_i : Integrable w ν := hw₀_i.pos_part
  have hv_nn : ∀ x : ℝ, 0 ≤ v x := fun x ↦ le_max_right _ _
  have hw_nn : ∀ y : ℝ, 0 ≤ w y := fun y ↦ le_max_right _ _
  have hdom_pos : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧
      Integrable v' μ ∧ Integrable w' ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v' x + w' y :=
    ⟨v, w, hv_c, hw_c, hv_i, hw_i, fun x y ↦
      (hle₀ x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _))⟩
  rw [← relaxedPrimalValue_eq_relaxedDualValue_iff_add_marginals
    hc hμν hv_c hw_c hv_i hw_i hdom_pos]
  let c₁ : Fin L → ℝ × ℝ → ℝ := addMarginalsCost c v w
  have hc₁_cont : ∀ l : Fin L, Continuous (c₁ l) := fun l ↦
    (((hc l).add (hv_c.comp continuous_fst)).add (hw_c.comp continuous_snd)).congr fun p ↦
      (addMarginalsCost_apply c v w l p).symm
  have hc₁_nn : ∀ (l : Fin L) (p : ℝ × ℝ), 0 ≤ c₁ l p := fun l p ↦ by
    have habs : |c l p| ≤ v p.1 + w p.2 :=
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans
        ((hle₀ p.1 p.2).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    simp only [c₁, addMarginalsCost_apply]
    linarith [(abs_le.mp habs).1]
  have hc₁_dom : ∀ (l : Fin L) (p : ℝ × ℝ), c₁ l p ≤ 2 * v p.1 + 2 * w p.2 := fun l p ↦ by
    have habs : |c l p| ≤ v p.1 + w p.2 :=
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans
        ((hle₀ p.1 p.2).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    simp only [c₁, addMarginalsCost_apply]
    linarith [(abs_le.mp habs).2]
  have hdom₁ : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧ Integrable v' μ ∧ Integrable w' ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c₁ l (x, y)| ≤ v' x + w' y :=
    ⟨fun x ↦ v x + (L : ℝ) * |v x|, fun y ↦ w y + (L : ℝ) * |w y|,
      hv_c.add (continuous_const.mul hv_c.abs), hw_c.add (continuous_const.mul hw_c.abs),
      hv_i.add (hv_i.abs.const_mul _), hw_i.add (hw_i.abs.const_mul _), fun x y ↦ by
        have hp : ∀ l : Fin L, |c₁ l (x, y)| ≤ |c l (x, y)| + |v x| + |w y| := fun l ↦ by
          simp only [c₁, addMarginalsCost_apply]
          exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        calc ∑ l : Fin L, |c₁ l (x, y)|
            ≤ ∑ l : Fin L, (|c l (x, y)| + |v x| + |w y|) := Finset.sum_le_sum fun l _ ↦ hp l
          _ = (∑ l : Fin L, |c l (x, y)|) + (L : ℝ) * |v x| + (L : ℝ) * |w y| := by
              simp [Finset.sum_add_distrib, add_assoc]
          _ ≤ (v x + w y) + (L : ℝ) * |v x| + (L : ℝ) * |w y| := by
              gcongr
              exact (hle₀ x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
          _ = (v x + (L : ℝ) * |v x|) + (w y + (L : ℝ) * |w y|) := by ring⟩
  refine le_antisymm (relaxedPrimalValue_le_relaxedDualValue hc₁_cont hμν hdom₁) ?_
  let cK : ℕ → Fin L → ℝ × ℝ → ℝ := fun n l p ↦
    min (c₁ l p) (min (2 * v p.1) (n : ℝ) + min (2 * w p.2) (n : ℝ))
  have hcK_cont : ∀ (n : ℕ) (l : Fin L), Continuous (cK n l) := fun n l ↦
    (hc₁_cont l).min (((continuous_const.mul hv_c).comp continuous_fst |>.min continuous_const).add
      ((continuous_const.mul hw_c).comp continuous_snd |>.min continuous_const))
  have hcK_nn : ∀ (n : ℕ) (l : Fin L) (p : ℝ × ℝ), 0 ≤ cK n l p := fun n l p ↦ by
    refine le_min (hc₁_nn l p) (add_nonneg ?_ ?_)
    · exact le_min (mul_nonneg zero_le_two (hv_nn p.1)) (Nat.cast_nonneg n)
    · exact le_min (mul_nonneg zero_le_two (hw_nn p.2)) (Nat.cast_nonneg n)
  have hcK_bdd : ∀ (n : ℕ) (l : Fin L) (p : ℝ × ℝ), cK n l p ≤ 2 * (n : ℝ) := fun n l p ↦ by
    refine (min_le_right _ _).trans ?_
    linarith [min_le_right (2 * v p.1) (n : ℝ), min_le_right (2 * w p.2) (n : ℝ)]
  have hcK_le_c₁ : ∀ (n : ℕ) (l : Fin L) (p : ℝ × ℝ), cK n l p ≤ c₁ l p :=
    fun n l p ↦ min_le_left _ _
  have hP_mono : ∀ n : ℕ, relaxedPrimalValue (cK n) μ ν ≤ relaxedPrimalValue c₁ μ ν := fun n ↦ by
    refine relaxedPrimalValue_le hμν fun γ hγ ↦ ?_
    have hpay : relaxedPrimalPayoff (cK n) γ ≤ relaxedPrimalPayoff c₁ γ := by
      rw [relaxedPrimalPayoff_apply, relaxedPrimalPayoff_apply]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have : IsFiniteMeasure (γ l) := ((isRelaxedMartingalePlan_iff.mp hγ).2 l).isFiniteMeasure
      refine integral_mono ?_ (hγ.integrable_of_exists_dom hc₁_cont hdom₁ l) (hcK_le_c₁ n l)
      exact Integrable.of_bound (hcK_cont n l).aestronglyMeasurable (2 * (n : ℝ))
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hcK_nn n l p)]; exact hcK_bdd n l p)
    exact hpay.trans (le_relaxedPrimalValue hc₁_cont hdom₁ hγ)
  let tailV : ℕ → ℝ → ℝ := fun n x ↦ max (2 * v x - (n : ℝ)) 0
  let tailW : ℕ → ℝ → ℝ := fun n y ↦ max (2 * w y - (n : ℝ)) 0
  have htailV_cont : ∀ n : ℕ, Continuous (tailV n) := fun n ↦
    ((continuous_const.mul hv_c).sub continuous_const).max continuous_const
  have htailW_cont : ∀ n : ℕ, Continuous (tailW n) := fun n ↦
    ((continuous_const.mul hw_c).sub continuous_const).max continuous_const
  have htailV_int : ∀ n : ℕ, Integrable (tailV n) μ := fun n ↦
    (hv_i.const_mul 2).mono' (htailV_cont n).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (mul_nonneg zero_le_two (hv_nn x)))
  have htailW_int : ∀ n : ℕ, Integrable (tailW n) ν := fun n ↦
    (hw_i.const_mul 2).mono' (htailW_cont n).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (mul_nonneg zero_le_two (hw_nn y)))
  have hD_step : ∀ n : ℕ, relaxedDualValue c₁ μ ν ≤
      relaxedPrimalValue c₁ μ ν + ((∫ x, tailV n x ∂μ) + (∫ y, tailW n y ∂ν)) := by
    intro n
    have hdom_n : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧
        Integrable v' μ ∧ Integrable w' ν ∧
        ∀ x y : ℝ, ∑ l : Fin L, |cK n l (x, y)| ≤ v' x + w' y :=
      ⟨fun _ ↦ (L : ℝ) * (2 * (n : ℝ)), 0, continuous_const, continuous_const,
        integrable_const _, integrable_const (0 : ℝ), fun x y ↦ by
          calc ∑ l : Fin L, |cK n l (x, y)|
              = ∑ l : Fin L, cK n l (x, y) :=
                Finset.sum_congr rfl fun l _ ↦ abs_of_nonneg (hcK_nn n l (x, y))
            _ ≤ ∑ _ : Fin L, (2 * (n : ℝ)) := Finset.sum_le_sum fun l _ ↦ hcK_bdd n l (x, y)
            _ = (L : ℝ) * (2 * (n : ℝ)) + (0 : ℝ → ℝ) y := by simp⟩
    have hD_le : relaxedDualValue c₁ μ ν ≤
        relaxedDualValue (cK n) μ ν + ((∫ x, tailV n x ∂μ) + (∫ y, tailW n y ∂ν)) := by
      rw [← sub_le_iff_le_add]
      conv_rhs => rw [relaxedDualValue_def]
      refine le_csInf (nonempty_relaxedDualValue_set hdom_n) ?_
      rintro r ⟨φ, ψ, θ, hdual, rfl⟩
      rw [sub_le_iff_le_add]
      have hdual₁ : IsRelaxedDualFeasible c₁ μ ν
          (fun x ↦ φ x + tailV n x) (fun y ↦ ψ y + tailW n y) θ := by
        rw [isRelaxedDualFeasible_iff] at hdual ⊢
        refine ⟨hdual.1.add (htailV_cont n), hdual.2.1.add (htailV_int n),
          hdual.2.2.1.add (htailW_cont n), hdual.2.2.2.1.add (htailW_int n),
          hdual.2.2.2.2.1, fun l x y ↦ ?_⟩
        have hpw := hdual.2.2.2.2.2 l x y
        have hsplitV : 2 * v x = min (2 * v x) (n : ℝ) + tailV n x := by
          dsimp only [tailV]
          rcases le_total (2 * v x) (n : ℝ) with h1 | h1
          · rw [min_eq_left h1, max_eq_right (sub_nonpos.mpr h1), add_zero]
          · rw [min_eq_right h1, max_eq_left (sub_nonneg.mpr h1)]; ring
        have hsplitW : 2 * w y = min (2 * w y) (n : ℝ) + tailW n y := by
          dsimp only [tailW]
          rcases le_total (2 * w y) (n : ℝ) with h1 | h1
          · rw [min_eq_left h1, max_eq_right (sub_nonpos.mpr h1), add_zero]
          · rw [min_eq_right h1, max_eq_left (sub_nonneg.mpr h1)]; ring
        have hmin : c₁ l (x, y) ≤ cK n l (x, y) + tailV n x + tailW n y := by
          dsimp only [cK]
          rcases le_total (c₁ l (x, y)) (min (2 * v x) (n : ℝ) + min (2 * w y) (n : ℝ)) with h1 | h1
          · rw [min_eq_left h1]
            linarith [le_max_right (2 * v x - (n : ℝ)) 0, le_max_right (2 * w y - (n : ℝ)) 0]
          · rw [min_eq_right h1]
            linarith [hc₁_dom l (x, y)]
        linarith
      calc relaxedDualValue c₁ μ ν
          ≤ (∫ x, (φ x + tailV n x) ∂μ) + (∫ y, (ψ y + tailW n y) ∂ν) :=
            relaxedDualValue_le hc₁_cont hμν hdom₁ hdual₁
        _ = ((∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)) + ((∫ x, tailV n x ∂μ) + (∫ y, tailW n y ∂ν)) := by
            rw [integral_add (isRelaxedDualFeasible_iff.mp hdual).2.1 (htailV_int n),
              integral_add (isRelaxedDualFeasible_iff.mp hdual).2.2.2.1 (htailW_int n)]
            ring
    have heq_n := relaxedPrimalValue_eq_relaxedDualValue_of_bounded (hcK_cont n) hμν
      (hcK_nn n) (hcK_bdd n) (by positivity)
    linarith [hP_mono n]
  have htailV_tend : Tendsto (fun n : ℕ ↦ ∫ x, tailV n x ∂μ) atTop (𝓝 0) := by
    have hlim : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ tailV n x) atTop (𝓝 0) := fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (2 * v x)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp only [tailV]
      exact (max_eq_right (sub_nonpos.mpr (hN.trans (Nat.cast_le.mpr hn)))).symm
    simpa using tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 2 * v x)
      (fun n ↦ (htailV_cont n).aestronglyMeasurable) (hv_i.const_mul 2)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (mul_nonneg zero_le_two (hv_nn x)))
      (ae_of_all _ hlim)
  have htailW_tend : Tendsto (fun n : ℕ ↦ ∫ y, tailW n y ∂ν) atTop (𝓝 0) := by
    have hlim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ tailW n y) atTop (𝓝 0) := fun y ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (2 * w y)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp only [tailW]
      exact (max_eq_right (sub_nonpos.mpr (hN.trans (Nat.cast_le.mpr hn)))).symm
    simpa using tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ 2 * w y)
      (fun n ↦ (htailW_cont n).aestronglyMeasurable) (hw_i.const_mul 2)
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (mul_nonneg zero_le_two (hw_nn y)))
      (ae_of_all _ hlim)
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      relaxedPrimalValue c₁ μ ν + ((∫ x, tailV n x ∂μ) + (∫ y, tailW n y ∂ν)))
      atTop (𝓝 (relaxedPrimalValue c₁ μ ν)) := by
    simpa using tendsto_const_nhds.add (htailV_tend.add htailW_tend)
  exact ge_of_tendsto' hrhs_tend hD_step

end Papers.arxiv_2310_14473
