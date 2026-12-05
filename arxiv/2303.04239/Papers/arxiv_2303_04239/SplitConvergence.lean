module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.AtomRenewal

/-!
# Split-Chain Taboo Bounds and Geometric Convergence (`arXiv:2303.04239`)

Formalization of the taboo `V̂`-moment series, regenerative expansion on `S × Bool`, and
`r^n`-weighted geometric error series bound from Appendix C (L283–315) of Christopher DuPre,
*Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* `tabooMeasure_splitV_summable_le`: exponential-moment control on `∫ splitV V ∂tabooMeasure`.
* `splitKernel_pow_integrable_and_integral_eq`: regenerative decomposition of `∫ g ∂((K ^ n) p)`.
* `splitKernel_pow_sub_splitInvariant_tsum_le`: `r^n`-weighted error series bound
  `∑_{n=1}^N |P̂^n(p, g) - π̂(g)| r^n ≤ harrisSplitSeriesBound * splitV V p` and pointwise
  `γ^n` decay on `S × Bool` for all `|g| ≤ splitV V`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

/-! ### 1. Taboo Return Bounds and Regenerative Convergence on `S × Bool` -/

section SplitConvergence

variable {S : Type*} [MeasurableSpace S]

private lemma sum_range_tsum_tail_mul_pow_le {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m) {r B : ℝ}
    (hr : 1 < r) (hsumm : Summable fun m : ℕ ↦ f m * r ^ m)
    (hB : (∑' m : ℕ, f m * r ^ m) ≤ B) (M : ℕ) :
    ∑ s ∈ Finset.range M, (∑' k : ℕ, f (s + 1 + k)) * r ^ s ≤ B / (r - 1) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have hrm : 0 < r - 1 := sub_pos.mpr hr
  have hB0 : 0 ≤ B := (tsum_nonneg fun m ↦ mul_nonneg (hf0 m) (pow_nonneg hr0 m)).trans hB
  have hsumm_f : Summable f := Summable.of_nonneg_of_le hf0
    (fun m ↦ le_mul_of_one_le_right (hf0 m) (one_le_pow₀ hr.le)) hsumm
  let e : ℕ × ℕ ≃ {q : ℕ × ℕ // q.1 < q.2} :=
    { toFun := fun q ↦ ⟨(q.1, q.1 + 1 + q.2), by omega⟩
      invFun := fun q ↦ (q.1.1, q.1.2 - q.1.1 - 1)
      left_inv := fun q ↦ Prod.ext rfl (by dsimp; omega)
      right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (Prod.ext rfl (by dsimp at hq ⊢; omega)) }
  let eS : {q : ℕ × ℕ // q.1 < q.2} ≃ ({q : ℕ × ℕ | q.1 < q.2} : Set (ℕ × ℕ)) :=
    ⟨fun q ↦ ⟨q.1, q.2⟩, fun q ↦ ⟨q.1, q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have htsum_enn :
      (∑' s : ℕ, ENNReal.ofReal ((∑' k : ℕ, f (s + 1 + k)) * r ^ s)) ≤
        ENNReal.ofReal (B / (r - 1)) := by
    have hstep1 (s : ℕ) :
        ENNReal.ofReal ((∑' k : ℕ, f (s + 1 + k)) * r ^ s) =
          ∑' k : ℕ, ENNReal.ofReal (f (s + 1 + k) * r ^ s) := by
      rw [← tsum_mul_right]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hf0 _) (pow_nonneg hr0 s))
        ((hsumm_f.comp_injective (add_right_injective (s + 1))).mul_right (r ^ s))
    have heq_sub :
        (∑' q : ℕ × ℕ, ENNReal.ofReal (f (q.1 + 1 + q.2) * r ^ q.1)) =
          ∑' q : ℕ × ℕ, if q.1 < q.2 then ENNReal.ofReal (f q.2 * r ^ q.1) else 0 := by
      calc (∑' q : ℕ × ℕ, ENNReal.ofReal (f (q.1 + 1 + q.2) * r ^ q.1))
          = ∑' q : ({q : ℕ × ℕ | q.1 < q.2} : Set (ℕ × ℕ)),
              ENNReal.ofReal (f q.1.2 * r ^ q.1.1) := by
            rw [← (e.trans eS).tsum_eq]; exact tsum_congr fun _ ↦ rfl
        _ = ∑' q : ℕ × ℕ, ({q : ℕ × ℕ | q.1 < q.2} : Set (ℕ × ℕ)).indicator
              (fun q ↦ ENNReal.ofReal (f q.2 * r ^ q.1)) q :=
            tsum_subtype {q : ℕ × ℕ | q.1 < q.2} (fun q ↦ ENNReal.ofReal (f q.2 * r ^ q.1))
        _ = ∑' q : ℕ × ℕ, if q.1 < q.2 then ENNReal.ofReal (f q.2 * r ^ q.1) else 0 :=
            tsum_congr fun q ↦ by simp [Set.indicator_apply]
    have hinner (m : ℕ) :
        (∑' s : ℕ, if s < m then ENNReal.ofReal (f m * r ^ s) else 0) ≤
          ENNReal.ofReal ((f m * r ^ m) / (r - 1)) := by
      rw [tsum_eq_sum (s := Finset.range m) fun s hs ↦ by
        simp [Finset.mem_range.not.mp hs]]
      have hite :
          (∑ s ∈ Finset.range m, if s < m then ENNReal.ofReal (f m * r ^ s) else 0) =
            ∑ s ∈ Finset.range m, ENNReal.ofReal (f m * r ^ s) :=
        Finset.sum_congr rfl fun s hs ↦ by simp [Finset.mem_range.mp hs]
      rw [hite,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (hf0 m) (pow_nonneg hr0 _)),
        ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_le : ∑ s ∈ Finset.range m, r ^ s ≤ r ^ m / (r - 1) := by
        rw [le_div_iff₀ hrm]; linarith [(mul_comm _ _).trans (mul_geom_sum r m)]
      calc f m * ∑ s ∈ Finset.range m, r ^ s ≤ f m * (r ^ m / (r - 1)) :=
            mul_le_mul_of_nonneg_left hsum_le (hf0 m)
        _ = (f m * r ^ m) / (r - 1) := by ring
    simp_rw [hstep1]
    calc (∑' s : ℕ, ∑' k : ℕ, ENNReal.ofReal (f (s + 1 + k) * r ^ s))
        = ∑' q : ℕ × ℕ, ENNReal.ofReal (f (q.1 + 1 + q.2) * r ^ q.1) :=
          (tsum_prod' (f := fun q : ℕ × ℕ ↦
            ENNReal.ofReal (f (q.1 + 1 + q.2) * r ^ q.1))).symm
      _ = ∑' q : ℕ × ℕ, if q.1 < q.2 then ENNReal.ofReal (f q.2 * r ^ q.1) else 0 := heq_sub
      _ = ∑' s : ℕ, ∑' m : ℕ, if s < m then ENNReal.ofReal (f m * r ^ s) else 0 :=
          tsum_prod' (f := fun q : ℕ × ℕ ↦
            if q.1 < q.2 then ENNReal.ofReal (f q.2 * r ^ q.1) else 0)
      _ = ∑' m : ℕ, ∑' s : ℕ, if s < m then ENNReal.ofReal (f m * r ^ s) else 0 :=
          tsum_comm (f := fun s m : ℕ ↦ if s < m then ENNReal.ofReal (f m * r ^ s) else 0)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((f m * r ^ m) / (r - 1)) := tsum_le_tsum hinner
      _ = ENNReal.ofReal (∑' m : ℕ, (f m * r ^ m) / (r - 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ div_nonneg (mul_nonneg (hf0 m) (pow_nonneg hr0 m)) hrm.le)
            (hsumm.div_const (r - 1))).symm
      _ = ENNReal.ofReal ((∑' m : ℕ, f m * r ^ m) / (r - 1)) := by rw [tsum_div_const]
      _ ≤ ENNReal.ofReal (B / (r - 1)) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hB hrm.le)
  have hle_enn :
      ENNReal.ofReal (∑ s ∈ Finset.range M, (∑' k : ℕ, f (s + 1 + k)) * r ^ s) ≤
        ENNReal.ofReal (B / (r - 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      fun s _ ↦ mul_nonneg (tsum_nonneg fun k ↦ hf0 _) (pow_nonneg hr0 s)]
    exact (sum_le_tsum (Finset.range M)).trans htsum_enn
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hB0 hrm.le)).mp hle_enn

private lemma sum_range_sum_range_mul_le {A B : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k) (hB : ∀ k, 0 ≤ B k)
    (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (j + 1), A k * B (j - k) ≤
      (∑ k ∈ Finset.range N, A k) * (∑ d ∈ Finset.range N, B d) := by
  have hswap :
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (j + 1), A k * B (j - k)) =
        ∑ k ∈ Finset.range N, A k * ∑ j ∈ Finset.Ico k N, B (j - k) := by
    induction N with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [Finset.sum_range_succ (f := fun k ↦ A k * ∑ j ∈ Finset.Ico k (M + 1), B (j - k))]
      have hico_eq (k : ℕ) (hk : k ∈ Finset.range M) :
          Finset.Ico k (M + 1) = insert M (Finset.Ico k M) := by
        have hkM := Finset.mem_range.mp hk
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hterm (k : ℕ) (hk : k ∈ Finset.range M) :
          A k * ∑ j ∈ Finset.Ico k (M + 1), B (j - k) =
            A k * ∑ j ∈ Finset.Ico k M, B (j - k) + A k * B (M - k) := by
        rw [hico_eq k hk, Finset.sum_insert (by simp), mul_add, add_comm]
      have hlast : (∑ j ∈ Finset.Ico M (M + 1), B (j - M)) = B (M - M) := by
        rw [show Finset.Ico M (M + 1) = {M} by ext x; simp, Finset.sum_singleton]
      rw [hlast, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      ring
  rw [hswap, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hA k)
  have hkN := Finset.mem_range.mp hk
  have hshift : ∑ j ∈ Finset.Ico k N, B (j - k) = ∑ d ∈ Finset.range (N - k), B d := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun d _ ↦ by simp
  rw [hshift]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N k))
    fun d _ _ ↦ hB d

/-- For every `q : S × Bool`, the `splitV V`-taboo expectations sum to at most
`splitAtomReturnStepBound * splitV V q`. -/
theorem tabooMeasure_splitV_summable_le (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) (q : S × Bool) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let rα := harrisSplitRate δ lam b c M_U M_C N₀
    let tV : ℕ → ℝ := fun m ↦
      if m = 0 then 0 else ∫ y, splitV V y ∂(tabooMeasure K (splitAtom U) m q)
    (∀ m : ℕ, 1 ≤ m → Integrable (splitV V) (tabooMeasure K (splitAtom U) m q)) ∧
      Summable (fun m : ℕ ↦ tV m * rα ^ m) ∧
      ∑' m : ℕ, tV m * rα ^ m ≤
        splitAtomReturnStepBound δ lam b c M_U M_C N₀ * splitV V q := by
  intro K hKm rα tV
  have hα := measurableSet_splitAtom hsm.measurableSet
  have hVm := measurable_splitV hdr.measurable
  have hV0 : ∀ y : S × Bool, 0 ≤ splitV V y := fun y ↦ by
    rw [splitV_apply]; exact zero_le_one.trans (hdr.one_le y.1)
  have hrα1 := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  have hrα0 : 0 ≤ rα := zero_le_one.trans hrα1.le
  obtain ⟨hfin, _, _, hint_step, _, _, _, hstep_le⟩ :=
    splitReturnAtom_moment_bound κ hsm hdr hpet hMU hMC q
  set P := markovChainLaw (Measure.dirac q) K
  let Ek : ℕ → Set (ℕ → S × Bool) := fun k ↦
    {ω : ℕ → S × Bool | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime (splitAtom U) ω}
  have hEk_m (k : ℕ) : MeasurableSet (Ek k) :=
    measurableSet_Ici.preimage (measurable_firstReturnTime hα)
  let indV : ℕ → (ℕ → S × Bool) → ℝ≥0∞ := fun k ω ↦
    (Ek k).indicator (fun ω ↦ ENNReal.ofReal (splitV V (ω (k + 1)) * rα ^ (k + 1))) ω
  have hterm_eq (k : ℕ) :
      ∫⁻ y, ENNReal.ofReal (splitV V y * rα ^ (k + 1))
          ∂(tabooMeasure K (splitAtom U) (k + 1) q) =
        ∫⁻ ω, indV k ω ∂P := by
    rw [tabooMeasure_def, MeasureTheory.lintegral_map
      ((hVm.mul_const (rα ^ (k + 1))).ennreal_ofReal) (measurable_pi_apply (k + 1)),
      lintegral_indicator (hEk_m k)]
  have hae_sum :
      (fun ω : ℕ → S × Bool ↦ ∑' k : ℕ, indV k ω) ≤ᵐ[P] fun ω ↦ ENNReal.ofReal
        (∑ n ∈ Finset.Ico 1 ((firstReturnTime (splitAtom U) ω).untopD 0 + 1),
          splitV V (ω n) * rα ^ n) := by
    filter_upwards [hfin] with ω hω; obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
    have hsupp : ∀ k ∉ Finset.range m, indV k ω = 0 := fun k hk ↦
      Set.indicator_of_notMem (fun hmem ↦ by
        change ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime (splitAtom U) ω at hmem
        rw [← hm, Nat.cast_withTop, WithTop.coe_le_coe] at hmem
        exact (Finset.mem_range.not.mp hk) (by omega)) _
    have hshift : (∑ k ∈ Finset.range m, indV k ω) =
        ∑ n ∈ Finset.Ico 1 (m + 1), ENNReal.ofReal (splitV V (ω n) * rα ^ n) := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_add' _ 0 m 1]
      refine Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (by
        have := Finset.mem_Ico.mp hn
        change ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime (splitAtom U) ω
        rw [← hm, Nat.cast_withTop, WithTop.coe_le_coe]; omega) _
    rw [tsum_eq_sum hsupp, show (firstReturnTime (splitAtom U) ω).untopD 0 = m by rw [← hm]; rfl,
      hshift, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hV0 (ω n)) (pow_nonneg hrα0 n)]
  have htsum_enn :
      (∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (splitV V y * rα ^ (k + 1))
          ∂(tabooMeasure K (splitAtom U) (k + 1) q)) ≤
        ENNReal.ofReal (splitAtomReturnStepBound δ lam b c M_U M_C N₀ * splitV V q) := by
    calc (∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (splitV V y * rα ^ (k + 1))
            ∂(tabooMeasure K (splitAtom U) (k + 1) q))
        = ∑' k : ℕ, ∫⁻ ω, indV k ω ∂P := tsum_congr hterm_eq
      _ = ∫⁻ ω, ∑' k : ℕ, indV k ω ∂P :=
          (lintegral_tsum fun k ↦
            (((hVm.comp (measurable_pi_apply (k + 1))).mul_const _).ennreal_ofReal.indicator
              (hEk_m k)).aemeasurable).symm
      _ ≤ ENNReal.ofReal (∫ ω,
            ∑ n ∈ Finset.Ico 1 ((firstReturnTime (splitAtom U) ω).untopD 0 + 1),
              splitV V (ω n) * rα ^ n ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_step (ae_of_all _ fun ω ↦
            Finset.sum_nonneg fun n _ ↦ mul_nonneg (hV0 (ω n)) (pow_nonneg hrα0 n))]
          exact lintegral_mono_ae hae_sum
      _ ≤ ENNReal.ofReal (splitAtomReturnStepBound δ lam b c M_U M_C N₀ * splitV V q) :=
          ENNReal.ofReal_le_ofReal hstep_le
  have hint_m : ∀ m : ℕ, 1 ≤ m → Integrable (splitV V) (tabooMeasure K (splitAtom U) m q) := by
    intro m hm; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hlt_pow : ∫⁻ y, ENNReal.ofReal (splitV V y * rα ^ (k + 1))
        ∂(tabooMeasure K (splitAtom U) (k + 1) q) < ⊤ :=
      (le_tsum _ k).trans_lt (htsum_enn.trans_lt ENNReal.ofReal_lt_top)
    have hlt : ∫⁻ y, ENNReal.ofReal (splitV V y)
        ∂(tabooMeasure K (splitAtom U) (k + 1) q) < ⊤ := by
      have hpow1 : (1 : ℝ) ≤ rα ^ (k + 1) := one_le_pow₀ hrα1.le
      exact (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_right (hV0 y) hpow1)).trans_lt hlt_pow
    refine ⟨hVm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    rw [show (∫⁻ y, ‖splitV V y‖ₑ ∂(tabooMeasure K (splitAtom U) (k + 1) q)) =
        ∫⁻ y, ENNReal.ofReal (splitV V y) ∂(tabooMeasure K (splitAtom U) (k + 1) q) from
      lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hV0 y)]
    exact hlt
  have htV_nn (m : ℕ) : 0 ≤ tV m * rα ^ m := by
    by_cases hm : m = 0
    · simp [tV, hm]
    · simp only [tV, hm, ↓reduceIte]
      exact mul_nonneg (integral_nonneg hV0) (pow_nonneg hrα0 m)
  have hrange (N : ℕ) : ∑ m ∈ Finset.range N, tV m * rα ^ m ≤
      splitAtomReturnStepBound δ lam b c M_U M_C N₀ * splitV V q := by
    have hle_enn : ENNReal.ofReal (∑ m ∈ Finset.range N, tV m * rα ^ m) ≤
        ENNReal.ofReal (splitAtomReturnStepBound δ lam b c M_U M_C N₀ * splitV V q) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ htV_nn m]
      cases N with
      | zero => simp
      | succ M =>
        rw [Finset.sum_range_succ']
        have h0 : ENNReal.ofReal (tV 0 * rα ^ 0) = 0 := by simp [tV]
        rw [h0, add_zero]
        have hterm (k : ℕ) : ENNReal.ofReal (tV (k + 1) * rα ^ (k + 1)) =
            ∫⁻ y, ENNReal.ofReal (splitV V y * rα ^ (k + 1))
              ∂(tabooMeasure K (splitAtom U) (k + 1) q) := by
          simp only [tV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [← integral_mul_const _ (splitV V),
            ofReal_integral_eq_lintegral_ofReal
              ((hint_m (k + 1) (Nat.succ_pos k)).mul_const _)
              (ae_of_all _ fun y ↦ mul_nonneg (hV0 y) (pow_nonneg hrα0 _))]
        simp_rw [hterm]
        exact (sum_le_tsum (Finset.range M)).trans htsum_enn
    have hB0 : 0 ≤ splitAtomReturnStepBound δ lam b c M_U M_C N₀ * splitV V q :=
      mul_nonneg (splitAtomReturnStepBound_nonneg (M_U := M_U) (M_C := M_C) hsm.delta_pos
        hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le) (hV0 q)
    exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hle_enn
  exact ⟨hint_m, summable_of_sum_range_le htV_nn hrange, Real.tsum_le_of_sum_range_le htV_nn hrange⟩

private lemma integrable_of_taboo_splitV {S' : Type*} [MeasurableSpace S'] {V : S' → ℝ}
    {ν : Measure S'} (hIntV : Integrable V ν) {g : S' → ℝ} (hg : Measurable g)
    (hg_le : ∀ y, |g y| ≤ V y) :
    Integrable g ν ∧ |∫ y, g y ∂ν| ≤ ∫ y, V y ∂ν := by
  have hint : Integrable g ν := hIntV.mono' hg.aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]; exact hg_le y)
  refine ⟨hint, ?_⟩
  calc |∫ y, g y ∂ν| ≤ ∫ y, |g y| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ y, V y ∂ν := integral_mono hint.abs hIntV hg_le

private lemma measure_finset_sum_apply {α : Type*} [MeasurableSpace α] (s : Finset ℕ)
    (f : ℕ → Measure α) (A : Set α) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, _root_.add_apply, ih, Finset.sum_insert ha]

/-- Regenerative expansion of `∫ g d((K ^ n) p)` for `n ≥ 1` and `IsWeightedBounded (splitV V) g`
(Appendix C, L285). -/
theorem splitKernel_pow_integrable_and_integral_eq (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) {x₀ : S} (hx₀ : x₀ ∈ U)
    {g : S × Bool → ℝ} (hg : Measurable g) (hg_bdd : IsWeightedBounded (splitV V) g)
    {n : ℕ} (hn : 1 ≤ n) (p : S × Bool) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let aSeq : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else (tabooMeasure K (splitAtom U) k p).real (splitAtom U)
    let uSeq : ℕ → ℝ := renewalSeq (atomReturnDist κ hsm x₀)
    let tSeq : ℕ → ℝ := fun m ↦
      if m = 0 then 0 else ∫ y, g y ∂(tabooMeasure K (splitAtom U) m (x₀, true))
    Integrable g ((K ^ n) p) ∧
      ∫ y, g y ∂((K ^ n) p) =
        (∫ y, g y ∂(tabooMeasure K (splitAtom U) n p)) +
          ∑ j ∈ Finset.Ico 1 n, seqConv aSeq uSeq j * tSeq (n - j) := by
  intro K hKm aSeq uSeq tSeq
  have hα := measurableSet_splitAtom hsm.measurableSet
  have hat := isAtom_splitAtom κ hsm
  have hxα : (x₀, true) ∈ splitAtom U := mem_splitAtom_iff.mpr ⟨hx₀, rfl⟩
  let νj : ℕ → Measure (S × Bool) := fun j ↦
    ENNReal.ofReal (seqConv aSeq uSeq j) • tabooMeasure K (splitAtom U) (n - j) (x₀, true)
  have hmeas_eq : (K ^ n) p = tabooMeasure K (splitAtom U) n p + ∑ j ∈ Finset.Ico 1 n, νj j := by
    refine Measure.ext fun A hA ↦ ?_
    rw [_root_.add_apply, measure_finset_sum_apply,
      kernel_pow_eq_taboo_add_atom_regenerative K hat hxα n p hA]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [νj]; rw [_root_.smul_apply, smul_eq_mul, ← Finset.sum_mul]; congr 1
    have hcoeff : seqConv aSeq uSeq j = ∑ k ∈ Finset.Ico 1 (j + 1),
        (tabooMeasure K (splitAtom U) k p).real (splitAtom U) *
          ((K ^ (j - k)) (x₀, true)).real (splitAtom U) := by
      rw [seqConv_def, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos j)]
      simp only [aSeq, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        show uSeq (j - k) = ((K ^ (j - k)) (x₀, true)).real (splitAtom U) from
          renewalSeq_atomReturnDist_eq κ hsm hx₀ (j - k)]
    rw [hcoeff, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : IsFiniteMeasure (tabooMeasure K (splitAtom U) k p) :=
      isFiniteMeasure_of_le ((K ^ k) p) (tabooMeasure_le_pow K _ _ _)
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hV1_s : ∀ q : S × Bool, 1 ≤ splitV V q := fun q ↦ by rw [splitV_apply]; exact hdr.one_le q.1
  have htab_int : ∀ q : S × Bool, ∀ m : ℕ, 1 ≤ m →
      Integrable g (tabooMeasure K (splitAtom U) m q) := fun q m hm ↦ by
    have hIntV := (tabooMeasure_splitV_summable_le κ hsm hdr hpet hMU hMC q).1 m hm
    exact (hIntV.const_mul (weightedNorm (splitV V) g)).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le_weightedNorm_mul (fun z ↦ zero_lt_one.trans_le (hV1_s z)) hg_bdd y)
  have hint_sum : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ n - j) →
      Integrable g (∑ j ∈ s, νj j) ∧
        ∫ y, g y ∂(∑ j ∈ s, νj j) = ∑ j ∈ s, ∫ y, g y ∂(νj j) := by
    intro s; induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have ha1 : 1 ≤ n - a := hs a (Finset.mem_insert_self a s)
      obtain ⟨ih1, ih2⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      have hνa : Integrable g (νj a) :=
        (htab_int (x₀, true) (n - a) ha1).smul_measure ENNReal.ofReal_ne_top
      rw [Finset.sum_insert ha]
      exact ⟨hνa.add_measure ih1,
        (integral_add_measure hνa ih1).trans (by rw [ih2, Finset.sum_insert ha])⟩
  have hIco_ge : ∀ j ∈ Finset.Ico 1 n, 1 ≤ n - j := fun j hj ↦ by
    have := Finset.mem_Ico.mp hj; omega
  obtain ⟨hI_sum, hint_eq_sum⟩ := hint_sum (Finset.Ico 1 n) hIco_ge
  have hI_p : Integrable g (tabooMeasure K (splitAtom U) n p) := htab_int p n hn
  refine ⟨hmeas_eq ▸ hI_p.add_measure hI_sum, ?_⟩
  rw [hmeas_eq, integral_add_measure hI_p hI_sum, hint_eq_sum]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_ico := Finset.mem_Ico.mp hj
  have hnj : 1 ≤ n - j := by omega
  have hcnn : 0 ≤ seqConv aSeq uSeq j := by
    rw [seqConv_def]; refine Finset.sum_nonneg fun k _ ↦ ?_
    refine mul_nonneg ?_
      (renewalSeq_nonneg (isIncrementDist_atomReturnDist κ hsm hdr hpet hMU hMC x₀) _)
    by_cases hk0 : k = 0 <;> simp [aSeq, hk0, measureReal_nonneg]
  dsimp only [νj]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hcnn, smul_eq_mul]
  congr 1
  dsimp only [tSeq]
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm

/-- **Geometric decay of the split-chain error series** (Appendix C, L295–315):
for any measurable `g : S × Bool → ℝ` satisfying `|g q| ≤ splitV V q`, any `p : S × Bool`, and
any `N : ℕ`,
`∑ m ∈ range N, |∫ g d((K^(m+1)) p) - ∫ g dπ̂| * harrisRate ^ (m + 1) ≤`
`harrisSplitSeriesBound * splitV V p`, and for every `n ≥ 1`,
`|∫ g d((K^n) p) - ∫ g dπ̂| ≤ harrisSplitSeriesBound * splitV V p * harrisGamma ^ n`. -/
theorem splitKernel_pow_sub_splitInvariant_tsum_le (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) {g : S × Bool → ℝ}
    (hg : Measurable g) (hg_le : ∀ q, |g q| ≤ splitV V q) (p : S × Bool) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let r := harrisRate δ lam b c M_U M_C N₀
    (∀ n : ℕ, 1 ≤ n → Integrable g ((K ^ n) p)) ∧
      Integrable g (splitInvariantMeasure κ hsm) ∧
      (∀ N : ℕ, ∑ m ∈ Finset.range N,
          |∫ y, g y ∂((K ^ (m + 1)) p) - ∫ y, g y ∂splitInvariantMeasure κ hsm| * r ^ (m + 1) ≤
        harrisSplitSeriesBound δ lam b c M_U M_C N₀ * splitV V p) ∧
      ∀ n : ℕ, 1 ≤ n →
        |∫ y, g y ∂((K ^ n) p) - ∫ y, g y ∂splitInvariantMeasure κ hsm| ≤
          harrisSplitSeriesBound δ lam b c M_U M_C N₀ * splitV V p *
            (harrisGamma δ lam b c M_U M_C N₀) ^ n := by
  intro K hKm r
  obtain ⟨x₀, hx₀⟩ := hsm.nonempty
  have hα := measurableSet_splitAtom hsm.measurableSet
  have hV1_s : ∀ q : S × Bool, 1 ≤ splitV V q := fun q ↦ by rw [splitV_apply]; exact hdr.one_le q.1
  have hV0_s : ∀ q : S × Bool, 0 ≤ splitV V q := fun q ↦ zero_le_one.trans (hV1_s q)
  have hg_bdd : IsWeightedBounded (splitV V) g :=
    (isWeightedBounded_iff_exists fun q ↦ zero_lt_one.trans_le (hV1_s q)).mpr ⟨1, fun q ↦ by
      simpa using hg_le q⟩
  have hint_π : Integrable g (splitInvariantMeasure κ hsm) :=
    splitInvariantMeasure_integrable_of_weightedBounded κ hsm hdr hpet hMU hMC hg hg_bdd
  have hint_Kn : ∀ n : ℕ, 1 ≤ n → Integrable g ((K ^ n) p) := fun n hn ↦
    (splitKernel_pow_integrable_and_integral_eq κ hsm hdr hpet hMU hMC hx₀ hg hg_bdd hn p).1
  have hN_bound : ∀ N : ℕ, ∑ m ∈ Finset.range N,
      |∫ y, g y ∂((K ^ (m + 1)) p) - ∫ y, g y ∂splitInvariantMeasure κ hsm| * r ^ (m + 1) ≤
        harrisSplitSeriesBound δ lam b c M_U M_C N₀ * splitV V p := by
    set rα := harrisSplitRate δ lam b c M_U M_C N₀
    set Dα := harrisSplitConst δ lam b c M_U M_C N₀
    set Sα := splitAtomReturnStepBound δ lam b c M_U M_C N₀
    set Bα := harrisAtomMomentBound δ lam b c M_U M_C N₀
    set L := kendallConst rα (δ / 2) Bα
    set M := max M_U 1
    have hrα1 := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
      hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
    obtain ⟨hr1, hr_lt⟩ := harrisRate_bounds (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
      hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
    have hr0 : 0 ≤ r := zero_le_one.trans hr1.le
    have hrm : 0 < r - 1 := sub_pos.mpr hr1
    have hDα0 := harrisSplitConst_nonneg (M_U := M_U) (M_C := M_C) hsm.delta_pos hsm.delta_le_one
      hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le
    have hSα0 := splitAtomReturnStepBound_nonneg (M_U := M_U) (M_C := M_C) hsm.delta_pos
      hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le
    have hBα0 := zero_le_one.trans (one_le_harrisAtomMomentBound (M_U := M_U) (M_C := M_C)
      hsm.delta_pos hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le)
    let aSeq : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else (tabooMeasure K (splitAtom U) k p).real (splitAtom U)
    let uSeq : ℕ → ℝ := renewalSeq (atomReturnDist κ hsm x₀)
    let tSeq : ℕ → ℝ := fun m ↦
      if m = 0 then 0 else ∫ y, g y ∂(tabooMeasure K (splitAtom U) m (x₀, true))
    let tVp : ℕ → ℝ := fun m ↦
      if m = 0 then 0 else ∫ y, splitV V y ∂(tabooMeasure K (splitAtom U) m p)
    let tVx : ℕ → ℝ := fun m ↦
      if m = 0 then 0 else ∫ y, splitV V y ∂(tabooMeasure K (splitAtom U) m (x₀, true))
    have hp_inc := isIncrementDist_atomReturnDist κ hsm hdr hpet hMU hMC x₀
    have hp1 : δ / 2 ≤ atomReturnDist κ hsm x₀ 1 := (atomReturnDist_one_eq κ hsm x₀).ge
    obtain ⟨hsumm_p, htsum_p⟩ := summable_atomReturnDist_mul_pow_le κ hsm hdr hpet hMU hMC hx₀
    obtain ⟨_, _, _, _, _, hkendall⟩ :=
      mainKendallTheorem hp_inc (half_pos hsm.delta_pos) hp1 hrα1 hsumm_p htsum_p
    obtain ⟨hsumm_u, htsum_u⟩ := hkendall r ⟨hr0, by dsimp only [r]; rw [harrisRate_def]⟩
    have hstat := stationaryLimit_atomReturnDist_eq κ hsm hdr hpet hMU hMC hx₀
    simp_rw [hstat] at hsumm_u htsum_u
    obtain ⟨hIntVp, hsumm_Vp, htsum_Vp⟩ :=
      tabooMeasure_splitV_summable_le κ hsm hdr hpet hMU hMC p
    obtain ⟨hIntVx, hsumm_Vx, htsum_Vx⟩ :=
      tabooMeasure_splitV_summable_le κ hsm hdr hpet hMU hMC (x₀, true)
    have hle_rα {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m) (hs : Summable fun m ↦ f m * rα ^ m)
        {B : ℝ} (hB : ∑' m, f m * rα ^ m ≤ B) :
        Summable (fun m ↦ f m * r ^ m) ∧ ∑' m, f m * r ^ m ≤ B := by
      have hterm (m : ℕ) : f m * r ^ m ≤ f m * rα ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_lt.le m) (hf0 m)
      have hs' := Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (hf0 m) (pow_nonneg hr0 m)) hterm hs
      exact ⟨hs', (hs'.tsum_le_tsum hterm hs).trans hB⟩
    have htVp_nn (m : ℕ) : 0 ≤ tVp m := by
      by_cases hm : m = 0
      · simp [tVp, hm]
      · simp only [tVp, hm, ↓reduceIte]; exact integral_nonneg hV0_s
    have htVx_nn (m : ℕ) : 0 ≤ tVx m := by
      by_cases hm : m = 0
      · simp [tVx, hm]
      · simp only [tVx, hm, ↓reduceIte]; exact integral_nonneg hV0_s
    have ha_nn (m : ℕ) : 0 ≤ aSeq m := by
      by_cases hm : m = 0 <;> simp [aSeq, hm, measureReal_nonneg]
    obtain ⟨hsumm_Vp_r, htsum_Vp_r⟩ := hle_rα htVp_nn hsumm_Vp htsum_Vp
    have hVx_bound : ∑' m : ℕ, tVx m * rα ^ m ≤ Sα * M := htsum_Vx.trans (by
      rw [splitV_apply]
      exact mul_le_mul_of_nonneg_left ((hMU x₀ hx₀).trans (le_max_left M_U 1)) hSα0)
    obtain ⟨hsumm_Vx_r, htsum_Vx_r⟩ := hle_rα htVx_nn hsumm_Vx hVx_bound
    obtain ⟨hsumm_a_rα, htsum_a_rα⟩ := sum_range_disjoint_taboo_pow_le κ hsm hdr hpet hMU hMC p
    obtain ⟨hsumm_a_r, htsum_a_r⟩ := hle_rα ha_nn hsumm_a_rα htsum_a_rα
    have ht_le_p (m : ℕ) : |tSeq m| ≤ tVx m := by
      by_cases hm : m = 0
      · simp [tSeq, tVx, hm]
      · simp only [tSeq, tVx, hm, ↓reduceIte]
        exact (integrable_of_taboo_splitV (hIntVx m (Nat.pos_of_ne_zero hm)) hg hg_le).2
    have htp_le (m : ℕ) (hm : 1 ≤ m) :
        |∫ y, g y ∂(tabooMeasure K (splitAtom U) m p)| ≤ tVp m := by
      have hm0 : m ≠ 0 := by omega
      dsimp only [tVp]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
      exact (integrable_of_taboo_splitV (hIntVp m hm) hg hg_le).2
    have ha_sum_one : Summable aSeq ∧ ∑' k : ℕ, aSeq k = 1 := by
      obtain ⟨hfin_p, _, _, _, _, _, _, _⟩ :=
        splitReturnAtom_moment_bound κ hsm hdr hpet hMU hMC p
      let Ep : ℕ → Set (ℕ → S × Bool) := fun k ↦
        {ω | firstReturnTime (splitAtom U) ω = ((k + 1 : ℕ) : WithTop ℕ)}
      have hEpm (k : ℕ) : MeasurableSet (Ep k) :=
        (measurableSet_singleton _).preimage (measurable_firstReturnTime hα)
      have hdisj : Pairwise (Function.onFun Disjoint Ep) := fun a b hab ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
        have heq : a + 1 = b + 1 := WithTop.coe_inj.mp (by exact_mod_cast ha.symm.trans hb)
        exact hab (by omega)
      have hfin_eq : (⋃ k : ℕ, Ep k) =
          {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω ≠ ⊤} := by
        ext ω; simp only [Ep, Set.mem_iUnion, Set.mem_ofPred_eq, ne_eq]
        refine ⟨fun ⟨k, hk⟩ htop ↦ ?_, fun hne ↦ ?_⟩
        · rw [hk] at htop; exact WithTop.coe_ne_top htop
        · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
          have h1 := one_le_firstReturnTime (splitAtom U) ω
          rw [← hm, show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.coe_le_coe] at h1
          exact ⟨m - 1, by rw [← hm, show m - 1 + 1 = m by omega]; rfl⟩
      have hnull : markovChainLaw (Measure.dirac p) K
          {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω = ⊤} = 0 := by
        simpa [not_ne_iff] using ae_iff.mp hfin_p
      have hP_fin : markovChainLaw (Measure.dirac p) K
          {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω ≠ ⊤} = 1 := by
        have hm_top : MeasurableSet {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω = ⊤} :=
          (measurableSet_singleton ⊤).preimage (measurable_firstReturnTime hα)
        rw [show {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω ≠ ⊤} =
            ({ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω = ⊤})ᶜ from rfl,
          prob_compl_eq_one_sub hm_top, hnull, tsub_zero]
      have htsum_enn : (∑' k : ℕ, ENNReal.ofReal (aSeq (k + 1))) = 1 := by
        have hterm (k : ℕ) : ENNReal.ofReal (aSeq (k + 1)) =
            markovChainLaw (Measure.dirac p) K (Ep k) := by
          simp only [aSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            tabooMeasure_self_eq_prob_firstReturnTime_eq K hα (Nat.succ_pos k) p, measureReal_def]
          exact ENNReal.ofReal_toReal (measure_ne_top _ _)
        simp_rw [hterm, ← measure_iUnion hdisj hEpm, hfin_eq, hP_fin]
      have hs_a : Summable aSeq := Summable.of_nonneg_of_le ha_nn
        (fun k ↦ le_mul_of_one_le_right (ha_nn k) (one_le_pow₀ hr1.le)) hsumm_a_r
      have htsum_succ : (∑' k : ℕ, aSeq (k + 1)) = 1 :=
        (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k ↦ ha_nn (k + 1)) zero_le_one).mp <| by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ ha_nn (k + 1))
            ((summable_nat_add_iff 1).mpr hs_a), htsum_enn, ENNReal.ofReal_one]
      refine ⟨hs_a, ?_⟩
      rw [hs_a.tsum_eq_zero_add, htsum_succ]; simp [aSeq]
    obtain ⟨_, _, hKac⟩ :=
      integral_splitInvariantMeasure_eq_tsum_taboo κ hsm hdr hpet hMU hMC hx₀ hg hg_bdd
    obtain ⟨hprob_πhat, _, _, _, _, _, _⟩ :=
      invariant_measures_properties κ hsm hdr hpet hMU hMC
    have hπα_nn : 0 ≤ (splitInvariantMeasure κ hsm).real (splitAtom U) := measureReal_nonneg
    have hπα_le1 : (splitInvariantMeasure κ hsm).real (splitAtom U) ≤ 1 := by
      have := hprob_πhat
      rw [measureReal_def]
      calc ((splitInvariantMeasure κ hsm) (splitAtom U)).toReal
          ≤ ((splitInvariantMeasure κ hsm) Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp
    have ht_abs_summ : Summable fun k : ℕ ↦ |tSeq k| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ht_le_p <|
        Summable.of_nonneg_of_le htVx_nn
          (fun m ↦ le_mul_of_one_le_right (htVx_nn m) (one_le_pow₀ hr1.le)) hsumm_Vx_r
    have htVx_summ : Summable tVx := Summable.of_nonneg_of_le htVx_nn
      (fun q ↦ le_mul_of_one_le_right (htVx_nn q) (one_le_pow₀ hr1.le)) hsumm_Vx_r
    intro N
    have hpoint (m : ℕ) :
        |∫ y, g y ∂((K ^ (m + 1)) p) - ∫ y, g y ∂splitInvariantMeasure κ hsm| * r ^ (m + 1) ≤
          tVp (m + 1) * r ^ (m + 1) +
            (∑ j ∈ Finset.range (m + 1),
              (|seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j) *
                (tVx (m + 1 - j) * r ^ (m + 1 - j))) +
            (∑' k : ℕ, tVx (m + 2 + k)) * r ^ (m + 1) := by
      have hKn_eq : ∫ y, g y ∂((K ^ (m + 1)) p) =
          (∫ y, g y ∂(tabooMeasure K (splitAtom U) (m + 1) p)) +
            ∑ j ∈ Finset.Ico 1 (m + 1), seqConv aSeq uSeq j * tSeq (m + 1 - j) :=
        (splitKernel_pow_integrable_and_integral_eq κ hsm hdr hpet hMU hMC hx₀
          hg hg_bdd (Nat.succ_pos m) p).2
      have hsplit_kac :
          (∑' k : ℕ, ∫ y, g y ∂(tabooMeasure K (splitAtom U) (k + 1) (x₀, true))) =
            (∑ k ∈ Finset.range (m + 1), tSeq (k + 1)) + ∑' k : ℕ, tSeq (m + 2 + k) := by
        have hts_eq :
            (∑' k : ℕ, ∫ y, g y ∂(tabooMeasure K (splitAtom U) (k + 1) (x₀, true))) =
              ∑' k : ℕ, tSeq (k + 1) := tsum_congr fun k ↦ by simp [tSeq]
        rw [hts_eq, ← ((summable_nat_add_iff 1).mpr ht_abs_summ.of_abs).sum_add_tsum_nat_add
          (m + 1)]
        congr 1; exact tsum_congr fun k ↦ by congr 1; omega
      have hrefl : (∑ k ∈ Finset.range (m + 1), tSeq (k + 1)) =
          tSeq (m + 1) + ∑ j ∈ Finset.Ico 1 (m + 1), tSeq (m + 1 - j) := by
        rw [← Finset.sum_range_reflect (fun k ↦ tSeq (k + 1)) (m + 1),
          Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m),
          Nat.sub_zero, Nat.zero_add, Nat.succ_eq_add_one,
          show m + 1 - 1 + 1 = m + 1 by omega]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm := (Finset.mem_Ico.mp hj).2
        congr 1; omega
      have hconv0 : seqConv aSeq uSeq 0 = 0 := by simp [seqConv_def, aSeq]
      have hIco_diff :
          (∑ j ∈ Finset.Ico 1 (m + 1), seqConv aSeq uSeq j * tSeq (m + 1 - j)) -
            (splitInvariantMeasure κ hsm).real (splitAtom U) *
              (tSeq (m + 1) + ∑ j ∈ Finset.Ico 1 (m + 1), tSeq (m + 1 - j)) =
            ∑ j ∈ Finset.range (m + 1),
              (seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)) *
                tSeq (m + 1 - j) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m),
          Nat.sub_zero, Nat.zero_add, Nat.succ_eq_add_one, hconv0, zero_sub, mul_add,
          Finset.mul_sum]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        ring
      have hdiff_eq :
          ∫ y, g y ∂((K ^ (m + 1)) p) - ∫ y, g y ∂splitInvariantMeasure κ hsm =
            ∫ y, g y ∂(tabooMeasure K (splitAtom U) (m + 1) p) +
              (∑ j ∈ Finset.range (m + 1),
                (seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)) *
                  tSeq (m + 1 - j)) -
              (splitInvariantMeasure κ hsm).real (splitAtom U) * ∑' k : ℕ, tSeq (m + 2 + k) := by
        rw [hKn_eq, hKac, hsplit_kac, hrefl, mul_add]
        have hassoc :
            (∫ y, g y ∂(tabooMeasure K (splitAtom U) (m + 1) p) +
                ∑ j ∈ Finset.Ico 1 (m + 1), seqConv aSeq uSeq j * tSeq (m + 1 - j)) -
              ((splitInvariantMeasure κ hsm).real (splitAtom U) *
                  (tSeq (m + 1) + ∑ j ∈ Finset.Ico 1 (m + 1), tSeq (m + 1 - j)) +
                (splitInvariantMeasure κ hsm).real (splitAtom U) * ∑' k : ℕ, tSeq (m + 2 + k)) =
              ∫ y, g y ∂(tabooMeasure K (splitAtom U) (m + 1) p) +
                ((∑ j ∈ Finset.Ico 1 (m + 1), seqConv aSeq uSeq j * tSeq (m + 1 - j)) -
                  (splitInvariantMeasure κ hsm).real (splitAtom U) *
                    (tSeq (m + 1) + ∑ j ∈ Finset.Ico 1 (m + 1), tSeq (m + 1 - j))) -
                (splitInvariantMeasure κ hsm).real (splitAtom U) * ∑' k : ℕ, tSeq (m + 2 + k) := by
          ring
        rw [hassoc, hIco_diff]
      have htail_le : |(splitInvariantMeasure κ hsm).real (splitAtom U) *
            ∑' k : ℕ, tSeq (m + 2 + k)| ≤ ∑' k : ℕ, tVx (m + 2 + k) := by
        have hs_abs : Summable fun k : ℕ ↦ |tSeq (m + 2 + k)| :=
          ht_abs_summ.comp_injective (add_right_injective (m + 2))
        have hs_Vx : Summable fun k : ℕ ↦ tVx (m + 2 + k) :=
          htVx_summ.comp_injective (add_right_injective (m + 2))
        calc |(splitInvariantMeasure κ hsm).real (splitAtom U) * ∑' k : ℕ, tSeq (m + 2 + k)|
            = (splitInvariantMeasure κ hsm).real (splitAtom U) *
                |∑' k : ℕ, tSeq (m + 2 + k)| := by rw [abs_mul, abs_of_nonneg hπα_nn]
          _ ≤ 1 * |∑' k : ℕ, tSeq (m + 2 + k)| :=
              mul_le_mul_of_nonneg_right hπα_le1 (abs_nonneg _)
          _ = ‖∑' k : ℕ, tSeq (m + 2 + k)‖ := by rw [one_mul, Real.norm_eq_abs]
          _ ≤ ∑' k : ℕ, ‖tSeq (m + 2 + k)‖ := norm_tsum_le_tsum_norm hs_abs
          _ ≤ ∑' k : ℕ, tVx (m + 2 + k) := hs_abs.tsum_le_tsum (fun k ↦ by
              rw [Real.norm_eq_abs]; exact ht_le_p _) hs_Vx
      have habs_le :
          |∫ y, g y ∂((K ^ (m + 1)) p) - ∫ y, g y ∂splitInvariantMeasure κ hsm| ≤
            tVp (m + 1) +
              (∑ j ∈ Finset.range (m + 1),
                |seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
                  tVx (m + 1 - j)) +
              ∑' k : ℕ, tVx (m + 2 + k) := by
        rw [hdiff_eq]
        refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) htail_le)).trans ?_
        refine add_le_add (add_le_add (htp_le (m + 1) (Nat.succ_pos m)) ?_) le_rfl
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ht_le_p _) (abs_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right habs_le (pow_nonneg hr0 (m + 1))
      refine hmul.trans_eq ?_
      rw [add_mul, add_mul, Finset.sum_mul]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m + 1 := (Finset.mem_range.mp hj).le
      have hm_eq : m + 1 = j + (m + 1 - j) := by omega
      calc |seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
              tVx (m + 1 - j) * r ^ (m + 1)
          = |seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
              tVx (m + 1 - j) * (r ^ j * r ^ (m + 1 - j)) := by
            conv_lhs => rhs; rw [hm_eq, pow_add]
        _ = (|seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j) *
              (tVx (m + 1 - j) * r ^ (m + 1 - j)) := by ring
    have hT1 : ∑ m ∈ Finset.range N, tVp (m + 1) * r ^ (m + 1) ≤ Sα * splitV V p := by
      have hle : ∑ m ∈ Finset.range N, tVp (m + 1) * r ^ (m + 1) ≤
          ∑ s ∈ Finset.range (N + 1), tVp s * r ^ s := by
        rw [Finset.sum_range_succ']; simp [tVp]
      exact hle.trans ((hsumm_Vp_r.sum_le_tsum (Finset.range (N + 1)) fun s _ ↦
        mul_nonneg (htVp_nn s) (pow_nonneg hr0 s)).trans htsum_Vp_r)
    have hT3 : ∑ m ∈ Finset.range N, (∑' k : ℕ, tVx (m + 2 + k)) * r ^ (m + 1) ≤
        (Sα * M) / (r - 1) := by
      have hle : ∑ m ∈ Finset.range N, (∑' k : ℕ, tVx (m + 2 + k)) * r ^ (m + 1) ≤
          ∑ s ∈ Finset.range (N + 1), (∑' k : ℕ, tVx (s + 1 + k)) * r ^ s := by
        rw [Finset.sum_range_succ']
        refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun m _ ↦ by
          rw [show m + 1 + 1 = m + 2 by omega])
          (mul_nonneg (tsum_nonneg fun k ↦ htVx_nn _) (pow_nonneg hr0 0))
      exact hle.trans (sum_range_tsum_tail_mul_pow_le htVx_nn hr1 hsumm_Vx_r htsum_Vx_r (N + 1))
    have hconv_j (j : ℕ) :
        |seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j ≤
          (∑ k ∈ Finset.range (j + 1),
              (aSeq k * r ^ k) *
                (|uSeq (j - k) - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
                  r ^ (j - k))) +
            (∑' k : ℕ, aSeq (j + 1 + k)) * r ^ j := by
      have hsplit_a : (1 : ℝ) = (∑ k ∈ Finset.range (j + 1), aSeq k) +
          ∑' k : ℕ, aSeq (j + 1 + k) := by
        rw [← ha_sum_one.2, ← ha_sum_one.1.sum_add_tsum_nat_add (j + 1)]
        congr 1; exact tsum_congr fun k ↦ by rw [add_comm]
      have hdiff_j :
          seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U) =
            (∑ k ∈ Finset.range (j + 1),
                aSeq k * (uSeq (j - k) - (splitInvariantMeasure κ hsm).real (splitAtom U))) -
              (splitInvariantMeasure κ hsm).real (splitAtom U) * ∑' k : ℕ, aSeq (j + 1 + k) := by
        have hmul_id : (splitInvariantMeasure κ hsm).real (splitAtom U) =
            (splitInvariantMeasure κ hsm).real (splitAtom U) *
              ((∑ k ∈ Finset.range (j + 1), aSeq k) + ∑' k : ℕ, aSeq (j + 1 + k)) := by
          rw [← hsplit_a, mul_one]
        rw [seqConv_def]
        conv_lhs => rhs; rw [hmul_id, mul_add, Finset.mul_sum]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      have habs_j :
          |seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| ≤
            (∑ k ∈ Finset.range (j + 1),
                aSeq k * |uSeq (j - k) - (splitInvariantMeasure κ hsm).real (splitAtom U)|) +
              ∑' k : ℕ, aSeq (j + 1 + k) := by
        rw [hdiff_j]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (ha_nn k)]
        · rw [abs_mul, abs_of_nonneg hπα_nn, abs_of_nonneg (tsum_nonneg fun k ↦ ha_nn _)]
          exact mul_le_of_le_one_left (tsum_nonneg fun k ↦ ha_nn _) hπα_le1
      have hmul := mul_le_mul_of_nonneg_right habs_j (pow_nonneg hr0 j)
      refine hmul.trans_eq ?_
      rw [add_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hj_eq : j = k + (j - k) := by omega
      calc aSeq k * |uSeq (j - k) - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j
          = aSeq k * |uSeq (j - k) - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
              (r ^ k * r ^ (j - k)) := by conv_lhs => rhs; rw [hj_eq, pow_add]
        _ = (aSeq k * r ^ k) *
              (|uSeq (j - k) -
                (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ (j - k)) := by
            ring
    have hconv_sum :
        ∑ j ∈ Finset.range N,
            |seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j ≤
          (1 + (rα - 1) * Dα) * (r / (r - 1) + L) * splitV V p := by
      have hu_sum : ∑ d ∈ Finset.range N,
          |uSeq d - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ d ≤ 1 + L := by
        cases N with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact add_nonneg zero_le_one (kendallConst_nonneg hrα1 (half_pos hsm.delta_pos) hBα0)
        | succ M =>
          rw [Finset.sum_range_succ', pow_zero, mul_one, show uSeq 0 = 1 from renewalSeq_zero _]
          have h0 : |1 - (splitInvariantMeasure κ hsm).real (splitAtom U)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          have htail := hsumm_u.sum_le_tsum (Finset.range M) fun k _ ↦
            mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
          linarith [htsum_u]
      have ha_sum_le :
          ∑ k ∈ Finset.range N, aSeq k * r ^ k ≤ (1 + (rα - 1) * Dα) * splitV V p :=
        (hsumm_a_r.sum_le_tsum (Finset.range N) fun k _ ↦
          mul_nonneg (ha_nn k) (pow_nonneg hr0 k)).trans htsum_a_r
      have hpart_a :
          (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (j + 1),
              (aSeq k * r ^ k) *
                (|uSeq (j - k) - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
                  r ^ (j - k))) ≤
            (1 + (rα - 1) * Dα) * splitV V p * (1 + L) := by
        refine (sum_range_sum_range_mul_le
          (A := fun k ↦ aSeq k * r ^ k)
          (B := fun d ↦ |uSeq d - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ d)
          (fun k ↦ mul_nonneg (ha_nn k) (pow_nonneg hr0 k))
          (fun d ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 d)) N).trans ?_
        exact mul_le_mul ha_sum_le hu_sum
          (Finset.sum_nonneg fun d _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 d))
          (mul_nonneg (by nlinarith) (hV0_s p))
      have hpart_b :
          ∑ j ∈ Finset.range N, (∑' k : ℕ, aSeq (j + 1 + k)) * r ^ j ≤
            ((1 + (rα - 1) * Dα) * splitV V p) / (r - 1) :=
        sum_range_tsum_tail_mul_pow_le ha_nn hr1 hsumm_a_r htsum_a_r N
      calc ∑ j ∈ Finset.range N,
              |seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j
          ≤ ∑ j ∈ Finset.range N, ((∑ k ∈ Finset.range (j + 1),
                (aSeq k * r ^ k) *
                  (|uSeq (j - k) - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
                    r ^ (j - k))) +
              (∑' k : ℕ, aSeq (j + 1 + k)) * r ^ j) := Finset.sum_le_sum fun j _ ↦ hconv_j j
        _ = (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (j + 1),
                (aSeq k * r ^ k) *
                  (|uSeq (j - k) - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
                    r ^ (j - k))) +
              ∑ j ∈ Finset.range N, (∑' k : ℕ, aSeq (j + 1 + k)) * r ^ j :=
            Finset.sum_add_distrib
        _ ≤ (1 + (rα - 1) * Dα) * splitV V p * (1 + L) +
              ((1 + (rα - 1) * Dα) * splitV V p) / (r - 1) := add_le_add hpart_a hpart_b
        _ = (1 + (rα - 1) * Dα) * (r / (r - 1) + L) * splitV V p := by
            field_simp [hrm.ne']; ring
    have hT2 :
        (∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1),
            (|seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j) *
              (tVx (m + 1 - j) * r ^ (m + 1 - j))) ≤
          (1 + (rα - 1) * Dα) * (r / (r - 1) + L) * (Sα * M) * splitV V p := by
      have heq_shift :
          (∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1),
              (|seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j) *
                (tVx (m + 1 - j) * r ^ (m + 1 - j))) =
            ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1),
              (|seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j) *
                (tVx ((m - j) + 1) * r ^ ((m - j) + 1)) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show m + 1 - j = (m - j) + 1 by omega]
      have hVx_sum : ∑ d ∈ Finset.range N, tVx (d + 1) * r ^ (d + 1) ≤ Sα * M := by
        have hle : ∑ d ∈ Finset.range N, tVx (d + 1) * r ^ (d + 1) ≤
            ∑ s ∈ Finset.range (N + 1), tVx s * r ^ s := by
          rw [Finset.sum_range_succ']; simp [tVx]
        exact hle.trans ((hsumm_Vx_r.sum_le_tsum (Finset.range (N + 1)) fun s _ ↦
          mul_nonneg (htVx_nn s) (pow_nonneg hr0 s)).trans htsum_Vx_r)
      rw [heq_shift]
      refine (sum_range_sum_range_mul_le
        (A := fun j ↦ |seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| *
          r ^ j)
        (B := fun d ↦ tVx (d + 1) * r ^ (d + 1))
        (fun j ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 j))
        (fun d ↦ mul_nonneg (htVx_nn (d + 1)) (pow_nonneg hr0 (d + 1))) N).trans ?_
      refine (mul_le_mul hconv_sum hVx_sum
        (Finset.sum_nonneg fun d _ ↦ mul_nonneg (htVx_nn (d + 1)) (pow_nonneg hr0 (d + 1)))
        (mul_nonneg (mul_nonneg (by nlinarith)
          (add_nonneg (div_nonneg hr0 hrm.le)
            (kendallConst_nonneg hrα1 (half_pos hsm.delta_pos) hBα0))) (hV0_s p))).trans_eq ?_
      ring
    calc ∑ m ∈ Finset.range N,
            |∫ y, g y ∂((K ^ (m + 1)) p) - ∫ y, g y ∂splitInvariantMeasure κ hsm| * r ^ (m + 1)
        ≤ ∑ m ∈ Finset.range N, (tVp (m + 1) * r ^ (m + 1) +
            (∑ j ∈ Finset.range (m + 1),
              (|seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j) *
                (tVx (m + 1 - j) * r ^ (m + 1 - j))) +
            (∑' k : ℕ, tVx (m + 2 + k)) * r ^ (m + 1)) := Finset.sum_le_sum fun m _ ↦ hpoint m
      _ = (∑ m ∈ Finset.range N, tVp (m + 1) * r ^ (m + 1)) +
            (∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1),
              (|seqConv aSeq uSeq j - (splitInvariantMeasure κ hsm).real (splitAtom U)| * r ^ j) *
                (tVx (m + 1 - j) * r ^ (m + 1 - j))) +
            ∑ m ∈ Finset.range N, (∑' k : ℕ, tVx (m + 2 + k)) * r ^ (m + 1) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ Sα * splitV V p + (1 + (rα - 1) * Dα) * (r / (r - 1) + L) * (Sα * M) * splitV V p +
            (Sα * M) / (r - 1) := add_le_add (add_le_add hT1 hT2) hT3
      _ ≤ Sα * splitV V p + (1 + (rα - 1) * Dα) * (r / (r - 1) + L) * (Sα * M) * splitV V p +
            ((Sα * M) / (r - 1)) * splitV V p := by
          have hM0 : (0 : ℝ) ≤ M := zero_le_one.trans (le_max_right M_U 1)
          gcongr
          exact le_mul_of_one_le_right (div_nonneg (mul_nonneg hSα0 hM0) hrm.le) (hV1_s p)
      _ = harrisSplitSeriesBound δ lam b c M_U M_C N₀ * splitV V p := by
          rw [harrisSplitSeriesBound_def]; dsimp only; ring
  refine ⟨hint_Kn, hint_π, hN_bound, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr1 := (harrisRate_bounds (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le).1
  have hr0 : 0 ≤ r := zero_le_one.trans hr1.le
  have hpow_pos : 0 < r ^ (m + 1) := pow_pos (zero_lt_one.trans hr1) (m + 1)
  have hsingle :
      |∫ y, g y ∂((K ^ (m + 1)) p) - ∫ y, g y ∂splitInvariantMeasure κ hsm| * r ^ (m + 1) ≤
        harrisSplitSeriesBound δ lam b c M_U M_C N₀ * splitV V p := by
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (lt_add_one m)
    have hterm_le := Finset.single_le_sum
      (f := fun s ↦ |∫ y, g y ∂((K ^ (s + 1)) p) -
          ∫ y, g y ∂splitInvariantMeasure κ hsm| * r ^ (s + 1))
      (fun s _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)) hmem
    exact hterm_le.trans (hN_bound (m + 1))
  rw [harrisGamma_def, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
  exact hsingle

end SplitConvergence

end

end Papers.arxiv_2303_04239
