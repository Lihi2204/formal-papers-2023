module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Litvinov, "On Egorov's Theorem for
   Infinite Measure", arXiv:2309.08608, https://arxiv.org/abs/2309.08608. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08608.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Infinite-Measure Egorov Theorem (Litvinov 2023)

Formalization of Theorem 1.2 and Section 2 of Semyon Litvinov's
*On Egorov's Theorem for Infinite Measure* (`arXiv:2309.08608`):

1. **Necessity**: `Papers.arxiv_2309_08608.hasTailFiniteExceedance_of_tendstoAlmostUniform`.
2. **Sufficiency (Litvinov's Egorov-based proof)**:
   - Reduction to `g = 0` (`Papers.arxiv_2309_08608.egorov_infinite_measure_zero`).
   - Application of finite-measure Egorov on each finite-measure tail exceedance set
     `F_m = {ω | 1 / (m + 1) ≤ ⨆ n ≥ n₁(m), |f n ω|}` to construct `E_m ⊆ F_m`, `G_m`, and
     `G = ⋂ m, G_m` with `μ (univ \ G) ≤ ε` and `(f n · χ_G)` Cauchy in `L^∞(μ)`.
   - Shifting to `n ≥ N(0)` so every tail term `(f n · χ_G)` belongs to `L^∞(μ)`, then invoking
     completeness of `L^∞(μ)` (`MeasureTheory.Lp.instCompleteSpace`) to obtain `g_lim ∈ L^∞(μ)`
     such that `‖f n · χ_G - g_lim‖_∞ → 0`; restricting to `G` (since `g_lim · χ_G` has `a.e.`
     limit `0` on `G`, and `f n · χ_G → g_lim` implies `g_lim = 0` a.e. on `Ω \ G` and on `G`)
     concludes `f n → 0` a.u.
3. **Full Theorem 1.2**: `Papers.arxiv_2309_08608.egorov_infinite_measure` (generalized to
   arbitrary measures `μ : Measure Ω`, including `μ Set.univ = ⊤`).
4. **Non-vacuity / domain-inhabitation witnesses**: `Papers.arxiv_2309_08608.decayingSeq`,
   showing that all hypotheses of Theorem 1.2 hold simultaneously on `(PosReal, posLebesgue)`
   (where `posLebesgue univ = ⊤`) for a nontrivial sequence converging a.e. and a.u. to a nonzero
   measurable limit.
5. **Section 2 proof-step notes**: `Papers.arxiv_2309_08608.eLpNormEssSup_union_eq_max`,
   `Papers.arxiv_2309_08608.erratumSeq_union_norm_ne_add`, and
   `Papers.arxiv_2309_08608.not_memLp_decayingDiffSeq_zero_indicator`.

## Source correspondence

Corresponds to Theorem 1.2 and Section 2 of `main.tex`
(`arXiv:2309.08608`):

* Necessity (, "only if"): `hasTailFiniteExceedance_of_tendstoAlmostUniform`.
* Sufficiency (, "if"): `egorov_infinite_measure_zero`, `egorov_infinite_measure`.
* Intended-domain inhabitation witness: `decayingSeq`, `decayingLimit`,
  `egorov_infinite_measure_witness`.

## Formalization Notes

See `README.md#formalization-notes` for Section 2 (`main.tex` lines 128 and 120, 139–141):

* `eLpNormEssSup_union_eq_max`, `eLpNormEssSup_union_le_add`, `erratumSeq`,
  `erratumSeq_union_norm_ne_add`: refutation of the equality in `main.tex` line 128 and sharp
  `max`/`≤` repairs.
* `decayingDiffSeq`, `not_memLp_decayingDiffSeq_zero_indicator`: counterexample under `f = 0` a.e.
  showing why `L^∞` completeness must be applied to a shifted tail sequence rather than `n = 0`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_08608

section TheoremTwo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Necessity direction of the infinite-measure Egorov theorem: if `f n → g` almost uniformly
with respect to `μ`, then `HasTailFiniteExceedance μ f g` holds (for any measure `μ`). -/
theorem hasTailFiniteExceedance_of_tendstoAlmostUniform {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hau : TendstoAlmostUniform μ f g) :
    HasTailFiniteExceedance μ f g := by
  intro r hr
  obtain ⟨E, _, hμE, ht⟩ := hau 1 one_pos
  have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.mpr (half_pos hr)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds hr_pos))
  refine ⟨N, ?_⟩
  have h_ae_n : ∀ n ≥ N, ∀ᵐ ω ∂μ, ω ∈ E → |f n ω - g ω| < r / 2 := by
    intro n hn
    filter_upwards [ae_le_eLpNormEssSup (μ := μ)
      (f := fun ω ↦ (f n ω - g ω) * E.indicator 1 ω)] with ω hω hωE
    have hlt : ‖(f n ω - g ω) * E.indicator 1 ω‖ₑ < ENNReal.ofReal (r / 2) :=
      hω.trans_lt (hN n hn)
    simp only [indicator_of_mem hωE, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).1 hlt
  have h_ae : ∀ᵐ ω ∂μ, ∀ n ≥ N, ω ∈ E → |f n ω - g ω| < r / 2 := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · exact (h_ae_n n hn).mono fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ hfalse ↦ absurd hfalse hn
  have hzero : μ ({ω | ENNReal.ofReal r ≤
      ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|} ∩ E) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h_ae)
    intro hall
    have hle : (⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|) ≤ ENNReal.ofReal (r / 2) :=
      iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal (hall n hn hω.2).le
    have hlt : ENNReal.ofReal (r / 2) < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)
    exact absurd (hω.1.trans hle) (not_le_of_gt hlt)
  have hle : μ {ω | ENNReal.ofReal r ≤ ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|} ≤
      μ (univ \ E) := by
    calc
      μ {ω | ENNReal.ofReal r ≤ ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|}
        ≤ μ (({ω | ENNReal.ofReal r ≤
            ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|} ∩ E) ∪ (univ \ E)) :=
          measure_mono fun ω hω ↦ by
            by_cases hE : ω ∈ E
            · exact Or.inl ⟨hω, hE⟩
            · exact Or.inr ⟨mem_univ ω, hE⟩
      _ ≤ μ ({ω | ENNReal.ofReal r ≤
            ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|} ∩ E) + μ (univ \ E) :=
          measure_union_le _ _
      _ = μ (univ \ E) := by rw [hzero, zero_add]
  have hlt_top : μ (univ \ E) < ⊤ :=
    hμE.trans_le ((ENNReal.ofReal_le_ofReal le_rfl).trans ENNReal.ofReal_lt_top.le)
  exact hle.trans_lt hlt_top

/-- Helper constructing the `G` set and proving `‖(f n) * χ_G‖_∞ → 0` for a single target
`ε > 0` (`ε ≠ ⊤`). -/
private theorem exists_good_set_of_zero {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hae : TendstoAE μ f 0)
    (htail : HasTailFiniteExceedance μ f 0) {ε : ℝ≥0∞} (hε : 0 < ε) (hε_top : ε ≠ ⊤) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ (univ \ G) ≤ ε ∧
      Tendsto (fun n ↦ eLpNormEssSup (fun ω ↦ f n ω * G.indicator 1 ω) μ) atTop (𝓝 0) := by
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hF_spec : ∀ m : ℕ, ∃ n1 : ℕ,
      μ {ω | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤
        ⨆ (n : ℕ) (_ : n1 ≤ n), ENNReal.ofReal |f n ω - 0|} < ⊤ :=
    fun m ↦ htail (1 / ((m : ℝ) + 1)) (by positivity)
  choose n1 hn1 using hF_spec
  let F : ℕ → Set Ω := fun m ↦
    {ω | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤
      ⨆ (n : ℕ) (_ : n1 m ≤ n), ENNReal.ofReal |f n ω - 0|}
  have hFm : ∀ m, MeasurableSet (F m) := fun m ↦
    measurableSet_tailExceedance (fun n ↦ (hf n).sub measurable_const) _ _
  have hE_spec : ∀ m : ℕ, ∃ E : Set Ω, E ⊆ F m ∧ MeasurableSet E ∧
      μ (F m \ E) ≤ ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) ∧
      Tendsto (fun n ↦ eLpNormEssSup (fun ω ↦ f n ω * E.indicator 1 ω) μ) atTop (𝓝 0) := by
    intro m
    let μm : Measure Ω := μ.restrict (F m)
    have hμm : μm Set.univ < ⊤ := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact hn1 m
    have hae_m : TendstoAE μm f 0 := by
      rw [tendstoAE_iff_ae_tendsto] at hae ⊢
      exact ae_restrict_of_ae hae
    have hau_m : TendstoAlmostUniform μm f 0 := egorov_finite_measure hμm hf measurable_const hae_m
    rw [tendstoAlmostUniform_iff_le_ennreal] at hau_m
    obtain ⟨E0, hE0m, hE0_le, ht0⟩ := hau_m
      (ENNReal.ofReal (ε.toReal / 2 ^ (m + 1))) (ENNReal.ofReal_pos.mpr (by positivity))
    refine ⟨F m ∩ E0, inter_subset_left, (hFm m).inter hE0m, ?_, ?_⟩
    · have hsub : F m \ (F m ∩ E0) ⊆ F m ∩ (univ \ E0) := fun ω ⟨hF, hn⟩ ↦
        ⟨hF, mem_univ ω, fun hE0 ↦ hn ⟨hF, hE0⟩⟩
      calc
        μ (F m \ (F m ∩ E0)) ≤ μ (F m ∩ (univ \ E0)) := measure_mono hsub
        _ = μm (univ \ E0) := by
            rw [Measure.restrict_apply (MeasurableSet.univ.diff hE0m), inter_comm]
        _ ≤ ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) := hE0_le
    · have ht0' : Tendsto (fun n ↦ eLpNormEssSup (fun ω ↦ (f n ω - 0) * E0.indicator 1 ω) μm)
          atTop (𝓝 0) := ht0
      refine ht0'.congr fun n ↦ ?_
      simp only [sub_zero, eLpNormEssSup]
      rw [← ENNReal.essSup_indicator_eq_essSup_restrict (hFm m).nullMeasurableSet]
      refine essSup_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hF : ω ∈ F m <;> by_cases hE0 : ω ∈ E0 <;> simp [hF, hE0]
  choose E _ hEm hFE_le hE_tend using hE_spec
  have h_cau_E : ∀ m : ℕ, ∃ n2 : ℕ, ∀ n' ≥ n2, ∀ n'' ≥ n2,
      eLpNormEssSup (fun ω ↦ (f n' ω - f n'' ω) * (E m).indicator 1 ω) μ ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m
    have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨n2, hn2⟩ := eventually_atTop.1 ((hE_tend m).eventually (eventually_lt_nhds hhalf_pos))
    refine ⟨n2, fun n' hn' n'' hn'' ↦ ?_⟩
    have hsub_le : ∀ᵐ ω ∂μ,
        ‖(f n' ω - f n'' ω) * (E m).indicator 1 ω‖ₑ ≤
          ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
      have hae1 := ae_le_eLpNormEssSup (μ := μ) (f := fun ω ↦ f n' ω * (E m).indicator 1 ω)
      have hae2 := ae_le_eLpNormEssSup (μ := μ) (f := fun ω ↦ f n'' ω * (E m).indicator 1 ω)
      filter_upwards [hae1, hae2] with ω h1 h2
      have h1' : ‖f n' ω * (E m).indicator 1 ω‖ₑ ≤ ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) :=
        h1.trans (hn2 n' hn').le
      have h2' : ‖f n'' ω * (E m).indicator 1 ω‖ₑ ≤ ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) :=
        h2.trans (hn2 n'' hn'').le
      have htri : ‖(f n' ω - f n'' ω) * (E m).indicator 1 ω‖ₑ ≤
          ‖f n' ω * (E m).indicator 1 ω‖ₑ + ‖f n'' ω * (E m).indicator 1 ω‖ₑ := by
        rw [sub_mul]
        exact eNorm_sub_le
      calc
        ‖(f n' ω - f n'' ω) * (E m).indicator 1 ω‖ₑ
          ≤ ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) +
              ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) := htri.trans (add_le_add h1' h2')
        _ = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            have hnz : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hnz]
            ring
    exact eLpNormEssSup_le_of_ae_eNorm_bound hsub_le
  choose n2 hn2 using h_cau_E
  let Gseq : ℕ → Set Ω := fun m ↦ E m ∪ (univ \ F m)
  let Nseq : ℕ → ℕ := fun m ↦ max (n1 m) (n2 m)
  have hGm : ∀ m, MeasurableSet (Gseq m) := fun m ↦
    (hEm m).union (MeasurableSet.univ.diff (hFm m))
  have hμG_seq : ∀ m, μ (univ \ Gseq m) ≤ ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) := by
    intro m
    have hsub : univ \ Gseq m ⊆ F m \ E m := fun ω ⟨_, hn⟩ ↦ by
      refine ⟨?_, fun hE ↦ hn (Or.inl hE)⟩
      by_contra hF
      exact hn (Or.inr ⟨mem_univ ω, hF⟩)
    exact (measure_mono hsub).trans (hFE_le m)
  have hFc_bound : ∀ m : ℕ, ∀ n ≥ n1 m, ∀ ω ∈ univ \ F m,
      |f n ω| < 1 / ((m : ℝ) + 1) := by
    intro m n hn ω ⟨_, hF⟩
    by_contra hle
    push Not at hle
    apply hF
    simp only [F, mem_ofPred_eq, sub_zero]
    exact (ENNReal.ofReal_le_ofReal hle).trans (le_iSup₂ (f := fun n (_ : n1 m ≤ n) ↦
      ENNReal.ofReal |f n ω|) n hn)
  have hGseq_cau : ∀ m : ℕ, ∀ n' ≥ Nseq m, ∀ n'' ≥ Nseq m,
      eLpNormEssSup (fun ω ↦ (f n' ω - f n'' ω) * (Gseq m).indicator 1 ω) μ ≤
        ENNReal.ofReal (3 / ((m : ℝ) + 1)) := by
    intro m n' hn' n'' hn''
    have h_ae_Em := ae_le_eLpNormEssSup (μ := μ)
      (f := fun ω ↦ (f n' ω - f n'' ω) * (E m).indicator 1 ω)
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [h_ae_Em] with ω hω
    by_cases hG : ω ∈ Gseq m
    · rcases hG with hE | hFc
      · have hle1 : ‖(f n' ω - f n'' ω) * (E m).indicator 1 ω‖ₑ ≤
            ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
          hω.trans (hn2 m n' ((le_max_right _ _).trans hn') n'' ((le_max_right _ _).trans hn''))
        simp only [indicator_of_mem hE, Pi.one_apply, mul_one] at hle1
        have hGmem : ω ∈ Gseq m := Or.inl hE
        simp only [indicator_of_mem hGmem, Pi.one_apply, mul_one]
        exact hle1.trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
      · have h1 := hFc_bound m n' ((le_max_left _ _).trans hn') ω hFc
        have h2 := hFc_bound m n'' ((le_max_left _ _).trans hn'') ω hFc
        have habs : |f n' ω - f n'' ω| ≤ 3 / ((m : ℝ) + 1) := by
          calc
            |f n' ω - f n'' ω| ≤ |f n' ω| + |f n'' ω| := abs_sub _ _
            _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_le_add h1.le h2.le
            _ = 2 / ((m : ℝ) + 1) := by ring
            _ ≤ 3 / ((m : ℝ) + 1) :=
                div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have hGmem : ω ∈ Gseq m := Or.inr hFc
        simp only [indicator_of_mem hGmem, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal habs
    · simp [indicator_of_notMem hG]
  let G : Set Ω := ⋂ m : ℕ, Gseq m
  have hGm_inter : MeasurableSet G := MeasurableSet.iInter hGm
  have hμG : μ (univ \ G) ≤ ε := by
    have hdiff : univ \ G = ⋃ m : ℕ, univ \ Gseq m := by
      ext ω
      simp [G]
    have hsum_eq : (fun m : ℕ ↦ ε.toReal / 2 ^ (m + 1)) =
        fun m ↦ (ε.toReal / 2) * ((1 / 2 : ℝ) ^ m) := by
      ext m
      rw [one_div, inv_pow, pow_succ]
      ring
    calc
      μ (univ \ G) = μ (⋃ m : ℕ, univ \ Gseq m) := by rw [hdiff]
      _ ≤ ∑' m : ℕ, μ (univ \ Gseq m) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) := tsum_le_tsum hμG_seq
      _ = ENNReal.ofReal (∑' m : ℕ, ε.toReal / 2 ^ (m + 1)) := by
          have hsum : Summable (fun m : ℕ ↦ ε.toReal / 2 ^ (m + 1)) := by
            rw [hsum_eq]
            exact Summable.mul_left _ summable_geometric_two
          exact (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum).symm
      _ = ε := by
          have hsum_val : (∑' m : ℕ, ε.toReal / 2 ^ (m + 1)) = ε.toReal := by
            rw [hsum_eq, tsum_mul_left, tsum_geometric_two]
            ring
          rw [hsum_val, ENNReal.ofReal_toReal hε_top]
  have hG_cau : ∀ m : ℕ, ∀ n' ≥ Nseq m, ∀ n'' ≥ Nseq m,
      eLpNormEssSup (fun ω ↦ (f n' ω - f n'' ω) * G.indicator 1 ω) μ ≤
        ENNReal.ofReal (3 / ((m : ℝ) + 1)) := by
    intro m n' hn' n'' hn''
    refine le_trans ?_ (hGseq_cau m n' hn' n'' hn'')
    refine essSup_mono_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hωG : ω ∈ G
    · have hωGm : ω ∈ Gseq m := mem_iInter.1 hωG m
      simp [indicator_of_mem hωG, indicator_of_mem hωGm]
    · simp [indicator_of_notMem hωG]
  let N0 := Nseq 0
  have hG_tail_memLp : ∀ k : ℕ, MemLp (fun ω ↦ f (N0 + k) ω * G.indicator 1 ω) ∞ μ := by
    intro k
    have hmeas : AEStronglyMeasurable (fun ω ↦ f (N0 + k) ω * G.indicator 1 ω) μ := by
      have heq : (fun ω ↦ f (N0 + k) ω * G.indicator 1 ω) = G.indicator (f (N0 + k)) := by
        ext ω; by_cases hω : ω ∈ G <;> simp [hω]
      rw [heq]
      exact ((hf (N0 + k)).indicator hGm_inter).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_exponent_top hmeas]
    obtain ⟨k0, hk0⟩ := eventually_atTop.1
      ((hE_tend 0).eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr one_pos)))
    let nRef := max (Nseq 0) k0
    have h_ae_E0 := ae_le_eLpNormEssSup (μ := μ) (f := fun ω ↦ f nRef ω * (E 0).indicator 1 ω)
    have h_ae_G0 := ae_le_eLpNormEssSup (μ := μ)
      (f := fun ω ↦ (f (N0 + k) ω - f nRef ω) * G.indicator 1 ω)
    have hbound : eLpNormEssSup (fun ω ↦ f (N0 + k) ω * G.indicator 1 ω) μ ≤
        ENNReal.ofReal 4 := by
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [h_ae_E0, h_ae_G0] with ω hE0_ω hG0_ω
      by_cases hωG : ω ∈ G
      · have hdiff_le : ‖f (N0 + k) ω - f nRef ω‖ₑ ≤ ENNReal.ofReal 3 := by
          have h1 := hG0_ω.trans (hG_cau 0 (N0 + k) (Nat.le_add_right N0 k) nRef (le_max_left _ _))
          simp only [indicator_of_mem hωG, Pi.one_apply, mul_one, Nat.cast_zero, zero_add,
            div_one] at h1
          exact h1
        have hRef_le : ‖f nRef ω‖ₑ ≤ ENNReal.ofReal 1 := by
          have hωG0 : ω ∈ Gseq 0 := mem_iInter.1 hωG 0
          rcases hωG0 with hωE0 | hωFc0
          · have h1 := hE0_ω.trans (hk0 nRef (le_max_right _ _)).le
            simpa [indicator_of_mem hωE0] using h1
          · have hlt := hFc_bound 0 nRef ((le_max_left (n1 0) (n2 0)).trans (le_max_left _ _)) ω
              hωFc0
            simp only [Nat.cast_zero, zero_add, div_one] at hlt
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal hlt.le
        have hsum : ‖f (N0 + k) ω * G.indicator 1 ω‖ₑ ≤
            ‖f (N0 + k) ω - f nRef ω‖ₑ + ‖f nRef ω‖ₑ := by
          simp only [indicator_of_mem hωG, Pi.one_apply, mul_one]
          calc
            ‖f (N0 + k) ω‖ₑ = ‖(f (N0 + k) ω - f nRef ω) + f nRef ω‖ₑ := by
                congr 1; ring
            _ ≤ ‖f (N0 + k) ω - f nRef ω‖ₑ + ‖f nRef ω‖ₑ := eNorm_add_le _ _
        calc
          ‖f (N0 + k) ω * G.indicator 1 ω‖ₑ
            ≤ ENNReal.ofReal 3 + ENNReal.ofReal 1 := hsum.trans (add_le_add hdiff_le hRef_le)
          _ = ENNReal.ofReal 4 := by
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num
      · simp [indicator_of_notMem hωG]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  let seqLp : ℕ → Lp ℝ ∞ μ := fun k ↦
    (hG_tail_memLp k).toLp (fun ω ↦ f (N0 + k) ω * G.indicator 1 ω)
  have hCauchy : CauchySeq seqLp := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
    refine ⟨Nseq m, fun k1 hk1 k2 hk2 ↦ ?_⟩
    have hdist_le : dist (seqLp k1) (seqLp k2) ≤ 3 / ((m : ℝ) + 1) := by
      have hsub_ae : (⇑(seqLp k1) - ⇑(seqLp k2)) =ᵐ[μ]
          fun ω ↦ (f (N0 + k1) ω - f (N0 + k2) ω) * G.indicator 1 ω := by
        filter_upwards [(hG_tail_memLp k1).coeFn_toLp, (hG_tail_memLp k2).coeFn_toLp] with ω h1 h2
        change (seqLp k1 : Ω → ℝ) ω - (seqLp k2 : Ω → ℝ) ω =
          (f (N0 + k1) ω - f (N0 + k2) ω) * G.indicator 1 ω
        rw [h1, h2]
        ring
      have heLp : eLpNorm (⇑(seqLp k1) - ⇑(seqLp k2)) ∞ μ ≤
          ENNReal.ofReal (3 / ((m : ℝ) + 1)) := by
        rw [eLpNorm_congr_ae hsub_ae]
        have hmeas : AEStronglyMeasurable
            (fun ω ↦ (f (N0 + k1) ω - f (N0 + k2) ω) * G.indicator 1 ω) μ := by
          have heq : (fun ω ↦ (f (N0 + k1) ω - f (N0 + k2) ω) * G.indicator 1 ω) =
              G.indicator (fun ω ↦ f (N0 + k1) ω - f (N0 + k2) ω) := by
            ext ω; by_cases hω : ω ∈ G <;> simp [hω]
          rw [heq]
          exact (((hf (N0 + k1)).sub (hf (N0 + k2))).indicator hGm_inter).aestronglyMeasurable
        rw [eLpNorm_exponent_top hmeas]
        exact hG_cau m (N0 + k1) (hk1.trans (Nat.le_add_left k1 N0))
          (N0 + k2) (hk2.trans (Nat.le_add_left k2 N0))
      rw [Lp.dist_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) heLp
    have hm3 : 3 / ((m : ℝ) + 1) < δ := by
      calc
        3 / ((m : ℝ) + 1) = 3 * (1 / ((m : ℝ) + 1)) := by ring
        _ < 3 * (δ / 3) := by gcongr
        _ = δ := by ring
    exact hdist_le.trans_lt hm3
  obtain ⟨fLp, hfLp⟩ := cauchySeq_tendsto_of_complete hCauchy
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hfLp
  have hf_G_tend : Tendsto (fun n ↦ eLpNormEssSup
      (fun ω ↦ (f n ω - (fLp : Ω → ℝ) ω) * G.indicator 1 ω) μ) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat N0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfLp (fun _ ↦ by simp) ?_
    intro k
    dsimp only
    rw [add_comm k N0]
    have hsub_ae : (⇑(seqLp k) - ⇑fLp) =ᵐ[μ]
        fun ω ↦ f (N0 + k) ω * G.indicator 1 ω - (fLp : Ω → ℝ) ω := by
      filter_upwards [(hG_tail_memLp k).coeFn_toLp] with ω hω
      change (seqLp k : Ω → ℝ) ω - (fLp : Ω → ℝ) ω =
        f (N0 + k) ω * G.indicator 1 ω - (fLp : Ω → ℝ) ω
      rw [hω]
    have hmeas_sub : AEStronglyMeasurable
        (fun ω ↦ f (N0 + k) ω * G.indicator 1 ω - (fLp : Ω → ℝ) ω) μ := by
      have h1 : AEStronglyMeasurable (fun ω ↦ f (N0 + k) ω * G.indicator 1 ω) μ := by
        have heq : (fun ω ↦ f (N0 + k) ω * G.indicator 1 ω) = G.indicator (f (N0 + k)) := by
          ext ω; by_cases hω : ω ∈ G <;> simp [hω]
        rw [heq]
        exact ((hf (N0 + k)).indicator hGm_inter).aestronglyMeasurable
      exact h1.sub (Lp.aestronglyMeasurable fLp)
    rw [eLpNorm_congr_ae hsub_ae, eLpNorm_exponent_top hmeas_sub]
    refine essSup_mono_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hωG : ω ∈ G
    · simp [indicator_of_mem hωG]
    · simp [indicator_of_notMem hωG]
  have hflim_G_zero : ∀ᵐ ω ∂μ, ω ∈ G → (fLp : Ω → ℝ) ω = 0 := by
    have h_ae_m : ∀ m : ℕ, ∃ K : ℕ, ∀ n ≥ K,
        ∀ᵐ ω ∂μ, ω ∈ G → |f n ω - (fLp : Ω → ℝ) ω| < 1 / ((m : ℝ) + 1) := by
      intro m
      have hm_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hf_G_tend.eventually (eventually_lt_nhds hm_pos))
      refine ⟨K, fun n hn ↦ ?_⟩
      filter_upwards [ae_le_eLpNormEssSup (μ := μ)
        (f := fun ω ↦ (f n ω - (fLp : Ω → ℝ) ω) * G.indicator 1 ω)] with ω hω hωG
      have hlt : ‖(f n ω - (fLp : Ω → ℝ) ω) * G.indicator 1 ω‖ₑ <
          ENNReal.ofReal (1 / ((m : ℝ) + 1)) := hω.trans_lt (hK n hn)
      simp only [indicator_of_mem hωG, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt
    choose K hK using h_ae_m
    have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ n ≥ K m, ω ∈ G →
        |f n ω - (fLp : Ω → ℝ) ω| < 1 / ((m : ℝ) + 1) := by
      rw [ae_all_iff]
      intro m
      rw [ae_all_iff]
      intro n
      by_cases hn : K m ≤ n
      · exact (hK m n hn).mono fun _ hω _ ↦ hω
      · exact Eventually.of_forall fun _ hfalse ↦ absurd hfalse hn
    rw [tendstoAE_iff_ae_tendsto] at hae
    filter_upwards [hall, hae] with ω hω h0 hωG
    have htend : Tendsto (fun n ↦ f n ω) atTop (𝓝 ((fLp : Ω → ℝ) ω)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      exact ⟨K m, fun n hn ↦ by rw [Real.dist_eq]; exact (hω m n hn hωG).trans hm⟩
    exact tendsto_nhds_unique htend h0
  refine ⟨G, hGm_inter, hμG, ?_⟩
  refine hf_G_tend.congr' ?_
  filter_upwards with n
  refine essSup_congr_ae ?_
  filter_upwards [hflim_G_zero] with ω hω
  by_cases hωG : ω ∈ G
  · simp [indicator_of_mem hωG, hω hωG]
  · simp [indicator_of_notMem hωG]

/-- Sufficiency direction reduced to limit `0`: via finite-measure Egorov on each tail
exceedance set `F_m` and completeness of `L^∞(μ)`. -/
theorem egorov_infinite_measure_zero {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hae : TendstoAE μ f 0)
    (htail : HasTailFiniteExceedance μ f 0) : TendstoAlmostUniform μ f 0 := by
  rw [tendstoAlmostUniform_iff_le_ennreal]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · refine ⟨∅, MeasurableSet.empty, le_top, ?_⟩
    simp [eLpNormEssSup, ← bot_eq_zero', essSup_const_bot]
  obtain ⟨G, hGm, hμG, ht⟩ := exists_good_set_of_zero hf hae htail hε hε_top
  refine ⟨G, hGm, hμG, ?_⟩
  simpa only [Pi.zero_apply, sub_zero] using ht

/-- Infinite-measure Egorov characterization, generalized to arbitrary measures `μ : Measure Ω`
(including `μ Set.univ = ⊤`): if `{f_n}` is a measurable sequence converging almost everywhere to
a measurable function `g`, then `f_n → g` almost uniformly if and only if
`HasTailFiniteExceedance μ f g`. -/
theorem egorov_infinite_measure {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hae : TendstoAE μ f g) :
    TendstoAlmostUniform μ f g ↔ HasTailFiniteExceedance μ f g := by
  refine ⟨fun hau ↦ hasTailFiniteExceedance_of_tendstoAlmostUniform hau, fun htail ↦ ?_⟩
  rw [← tendstoAlmostUniform_sub_zero_iff]
  rw [← tendstoAE_sub_zero_iff] at hae
  rw [← hasTailFiniteExceedance_sub_zero_iff] at htail
  exact egorov_infinite_measure_zero (fun n ↦ (hf n).sub hg) hae htail

end TheoremTwo

section NonVacuityWitness

/-- Explicit nonzero measurable limit function `ω ↦ e^{-ω}` on `PosReal = (0, ∞)`. -/
def decayingLimit (ω : PosReal) : ℝ :=
  Real.exp (-ω.1)

/-- Definitional unfolding of `decayingLimit`. -/
theorem decayingLimit_def (ω : PosReal) : decayingLimit ω = Real.exp (-ω.1) := rfl

/-- `decayingLimit` is measurable on `PosReal`. -/
theorem measurable_decayingLimit : Measurable decayingLimit :=
  (Real.continuous_exp.comp continuous_neg).measurable.comp measurable_subtype_coe

/-- Explicit nontrivial sequence on `PosReal = (0, ∞)`, namely
`f_n(ω) = e^{-ω} + (n + 1)⁻¹ · χ_{(0, n]}(ω)` for `n ≥ 1` and `f_0(ω) = e^{-ω} + ω`, witnessing
all hypotheses of `egorov_infinite_measure` on an infinite-measure space with an unbounded initial
term in `L^∞(posLebesgue)`. -/
def decayingSeq (n : ℕ) (ω : PosReal) : ℝ :=
  decayingLimit ω + if n = 0 then ω.1 else (1 / ((n : ℝ) + 1)) * (if ω.1 ≤ (n : ℝ) then 1 else 0)

/-- Definitional unfolding of `decayingSeq`. -/
theorem decayingSeq_def (n : ℕ) (ω : PosReal) :
    decayingSeq n ω =
      decayingLimit ω +
        if n = 0 then ω.1 else (1 / ((n : ℝ) + 1)) * (if ω.1 ≤ (n : ℝ) then 1 else 0) := rfl

/-- Each `decayingSeq n` is measurable. -/
theorem measurable_decayingSeq (n : ℕ) : Measurable (decayingSeq n) := by
  refine measurable_decayingLimit.add ?_
  by_cases hn : n = 0
  · simp [hn, measurable_subtype_coe]
  · simp only [hn, ↓reduceIte]
    exact measurable_const.mul
      (Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
        measurable_const measurable_const)

/-- `decayingSeq` converges everywhere (hence a.e.) to `decayingLimit` on `(0, ∞)`. -/
theorem tendstoAE_decayingSeq : TendstoAE posLebesgue decayingSeq decayingLimit := by
  rw [tendstoAE_iff_ae_tendsto]
  refine Eventually.of_forall fun ω ↦ ?_
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ ↦ if n = 0 then ω.1
      else (1 / ((n : ℝ) + 1)) * (if ω.1 ≤ (n : ℝ) then 1 else 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    obtain ⟨N, hN⟩ := exists_nat_gt ω.1
    refine eventually_atTop.2 ⟨max N 1, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by omega
    have hωn : ω.1 ≤ (n : ℝ) := (hN.trans_le (Nat.cast_le.2 ((le_max_left N 1).trans hn))).le
    simp only [hn0, ↓reduceIte, hωn, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
  simpa [decayingSeq] using tendsto_const_nhds.add h1

/-- `decayingSeq` satisfies `HasTailFiniteExceedance` on `(0, ∞)` (even though `decayingSeq 0` is
unbounded!). -/
theorem hasTailFiniteExceedance_decayingSeq :
    HasTailFiniteExceedance posLebesgue decayingSeq decayingLimit := by
  intro r hr
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨max N 1, ?_⟩
  have hempty : {ω : PosReal | ENNReal.ofReal r ≤
      ⨆ (n : ℕ) (_ : max N 1 ≤ n), ENNReal.ofReal |decayingSeq n ω - decayingLimit ω|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have hsup_le : (⨆ (n : ℕ) (_ : max N 1 ≤ n),
        ENNReal.ofReal |decayingSeq n ω - decayingLimit ω|) ≤
        ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
      refine iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal ?_
      have hn0 : n ≠ 0 := by omega
      have hNle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have := Nat.cast_le (α := ℝ).2 ((le_max_left N 1).trans hn)
        linarith
      simp only [decayingSeq, add_sub_cancel_left, hn0, ↓reduceIte, abs_mul, one_div]
      rw [abs_of_pos (by positivity)]
      calc
        ((n : ℝ) + 1)⁻¹ * |if ω.1 ≤ (n : ℝ) then (1 : ℝ) else 0|
          ≤ ((n : ℝ) + 1)⁻¹ * 1 := by
            gcongr
            split_ifs <;> norm_num
        _ = ((n : ℝ) + 1)⁻¹ := mul_one _
        _ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
    exact hsup_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hN)
  rw [hempty, measure_empty]
  exact ENNReal.zero_lt_top

/-- Intended-domain inhabitation witness: on the infinite measure space `(PosReal, posLebesgue)`,
all hypotheses of `egorov_infinite_measure` hold simultaneously and yield `TendstoAlmostUniform`
(even with `decayingSeq 0` unbounded!). -/
theorem egorov_infinite_measure_witness :
    posLebesgue Set.univ = ⊤ ∧
      (∀ n, Measurable (decayingSeq n)) ∧
      Measurable decayingLimit ∧
      TendstoAE posLebesgue decayingSeq decayingLimit ∧
      HasTailFiniteExceedance posLebesgue decayingSeq decayingLimit ∧
      TendstoAlmostUniform posLebesgue decayingSeq decayingLimit := by
  refine ⟨posLebesgue_univ, measurable_decayingSeq, measurable_decayingLimit,
    tendstoAE_decayingSeq, hasTailFiniteExceedance_decayingSeq, ?_⟩
  exact (egorov_infinite_measure measurable_decayingSeq measurable_decayingLimit
    tendstoAE_decayingSeq).mpr hasTailFiniteExceedance_decayingSeq

end NonVacuityWitness

section ErrataProofNotes

/-- Sharp repaired identity for the `L^∞` norm decomposition on unions: for any sets `A, B`,
the `L^∞` seminorm on `A ∪ B` equals the maximum (not the sum) of the restricted seminorms. -/
theorem eLpNormEssSup_union_eq_max {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℝ} (A B : Set Ω) :
    eLpNormEssSup (fun ω ↦ h ω * (A ∪ B).indicator 1 ω) μ =
      max (eLpNormEssSup (fun ω ↦ h ω * A.indicator 1 ω) μ)
          (eLpNormEssSup (fun ω ↦ h ω * B.indicator 1 ω) μ) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := fun ω ↦ h ω * A.indicator 1 ω),
      ae_le_eLpNormEssSup (μ := μ) (f := fun ω ↦ h ω * B.indicator 1 ω)] with ω hA hB
    by_cases hω : ω ∈ A ∪ B
    · have hmem : ω ∈ A ∪ B := hω
      simp only [indicator_of_mem hmem, Pi.one_apply, mul_one]
      rcases hω with hωA | hωB
      · have hle : ‖h ω * A.indicator 1 ω‖ₑ ≤
            max (eLpNormEssSup (fun ω ↦ h ω * A.indicator 1 ω) μ)
                (eLpNormEssSup (fun ω ↦ h ω * B.indicator 1 ω) μ) :=
          hA.trans (le_max_left _ _)
        simpa [indicator_of_mem hωA] using hle
      · have hle : ‖h ω * B.indicator 1 ω‖ₑ ≤
            max (eLpNormEssSup (fun ω ↦ h ω * A.indicator 1 ω) μ)
                (eLpNormEssSup (fun ω ↦ h ω * B.indicator 1 ω) μ) :=
          hB.trans (le_max_right _ _)
        simpa [indicator_of_mem hωB] using hle
    · simp [indicator_of_notMem hω]
  · refine essSup_mono_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hωA : ω ∈ A
    · have hmem : ω ∈ A ∪ B := Or.inl hωA
      simp [indicator_of_mem hωA, indicator_of_mem hmem]
    · simp [indicator_of_notMem hωA]
  · refine essSup_mono_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hωB : ω ∈ B
    · have hmem : ω ∈ A ∪ B := Or.inr hωB
      simp [indicator_of_mem hωB, indicator_of_mem hmem]
    · simp [indicator_of_notMem hωB]

/-- Sharp repaired upper bound for the `L^∞` seminorm on a union of two sets. -/
theorem eLpNormEssSup_union_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℝ} (A B : Set Ω) :
    eLpNormEssSup (fun ω ↦ h ω * (A ∪ B).indicator 1 ω) μ ≤
      eLpNormEssSup (fun ω ↦ h ω * A.indicator 1 ω) μ +
        eLpNormEssSup (fun ω ↦ h ω * B.indicator 1 ω) μ := by
  rw [eLpNormEssSup_union_eq_max]
  exact max_le le_self_add le_add_self

/-- Concrete sequence on `(PosReal, posLebesgue)` converging everywhere to `0` and satisfying
`HasTailFiniteExceedance` (and the `F_1 = (0, 1]` exceedance set decomposition with `E_1 = F_1`),
for which the `L^∞` union norm is strictly smaller than the sum of the parts at `(2, 3)`. -/
def erratumSeq (n : ℕ) (ω : PosReal) : ℝ :=
  if n = 1 then (if ω.1 ≤ 1 then 2 else 0)
  else if n = 2 then (if ω.1 ≤ 2 then 1 / 2 else 0)
  else 0

/-- Definitional unfolding of `erratumSeq`. -/
theorem erratumSeq_def (n : ℕ) (ω : PosReal) :
    erratumSeq n ω =
      if n = 1 then (if ω.1 ≤ 1 then 2 else 0)
      else if n = 2 then (if ω.1 ≤ 2 then 1 / 2 else 0)
      else 0 := rfl

/-- `erratumSeq n` is measurable for all `n`. -/
theorem measurable_erratumSeq (n : ℕ) : Measurable (erratumSeq n) := by
  by_cases h1 : n = 1
  · have heq : erratumSeq n = fun ω : PosReal ↦ if ω.1 ≤ 1 then 2 else 0 := by
      ext ω; simp [erratumSeq, h1]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
      measurable_const measurable_const
  · by_cases h2 : n = 2
    · have heq : erratumSeq n = fun ω : PosReal ↦ if ω.1 ≤ 2 then 1 / 2 else 0 := by
        ext ω; simp [erratumSeq, h2]
      rw [heq]
      exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
        measurable_const measurable_const
    · have heq : erratumSeq n = 0 := by
        ext ω; simp [erratumSeq, h1, h2]
      rw [heq]
      exact measurable_const

/-- `erratumSeq` converges everywhere (hence a.e.) to `0`. -/
theorem tendstoAE_erratumSeq_zero : TendstoAE posLebesgue erratumSeq 0 := by
  rw [tendstoAE_iff_ae_tendsto]
  refine Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := 3) fun n hn ↦ ?_
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [erratumSeq, h1, h2]

/-- `erratumSeq` satisfies `HasTailFiniteExceedance` with respect to `0`. -/
theorem hasTailFiniteExceedance_erratumSeq_zero :
    HasTailFiniteExceedance posLebesgue erratumSeq 0 := by
  intro r hr
  refine ⟨3, ?_⟩
  have hempty : {ω : PosReal | ENNReal.ofReal r ≤
      ⨆ (n : ℕ) (_ : 3 ≤ n), ENNReal.ofReal |erratumSeq n ω - (0 : PosReal → ℝ) ω|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, mem_empty_iff_false, iff_false, not_le]
    have hsup0 : (⨆ (n : ℕ) (_ : 3 ≤ n), ENNReal.ofReal |erratumSeq n ω|) = 0 := by
      refine le_antisymm (iSup₂_le fun n hn ↦ ?_) zero_le
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      simp [erratumSeq, h1, h2]
    rw [hsup0]
    exact ENNReal.ofReal_pos.mpr hr
  rw [hempty, measure_empty]
  exact ENNReal.zero_lt_top

/-- Counterexample showing that the union `L^∞` norm on `E ∪ (univ \ E)` need not equal the sum
of the restricted `L^∞` norms even when `erratumSeq` satisfies measurability, `TendstoAE _ 0`, and
`HasTailFiniteExceedance _ 0`. -/
theorem erratumSeq_union_norm_ne_add :
    let E : Set PosReal := {ω | ω.1 ≤ 1}
    let Fc : Set PosReal := Set.univ \ E
    eLpNormEssSup (fun ω ↦ (erratumSeq 2 ω - erratumSeq 3 ω) * (E ∪ Fc).indicator 1 ω)
        posLebesgue ≠
      eLpNormEssSup (fun ω ↦ (erratumSeq 2 ω - erratumSeq 3 ω) * E.indicator 1 ω) posLebesgue +
        eLpNormEssSup (fun ω ↦ (erratumSeq 2 ω - erratumSeq 3 ω) * Fc.indicator 1 ω)
          posLebesgue := by
  intro E Fc
  have hdiff : ∀ ω : PosReal, erratumSeq 2 ω - erratumSeq 3 ω =
      if ω.1 ≤ 2 then 1 / 2 else 0 := fun ω ↦ by simp [erratumSeq]
  have hL_le : eLpNormEssSup (fun ω ↦ (erratumSeq 2 ω - erratumSeq 3 ω) *
      (E ∪ Fc).indicator 1 ω) posLebesgue ≤ ENNReal.ofReal (1 / 2) := by
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun ω ↦ ?_)
    rw [hdiff]
    by_cases hG : ω ∈ E ∪ Fc
    · simp only [indicator_of_mem hG, Pi.one_apply, mul_one]
      split_ifs <;> simp [Real.eNorm_eq_ofReal_abs]
    · simp [indicator_of_notMem hG]
  have hE_pos : 0 < posLebesgue (E ∩ {ω : PosReal | ω.1 ≤ 2}) := by
    have hsub : E ∩ {ω : PosReal | ω.1 ≤ 2} = E :=
      inter_eq_left.2 fun ω hω ↦ le_trans (mem_ofPred_eq.mp hω) (by norm_num)
    rw [hsub]
    have hm : MeasurableSet E := measurableSet_le measurable_subtype_coe measurable_const
    rw [posLebesgue_apply hm]
    have himg : Subtype.val '' E = Set.Ioc 0 1 := by
      ext x
      simp only [E, mem_image, mem_ofPred_eq, mem_Ioc]
      exact ⟨fun ⟨ω, hω, hEq⟩ ↦ hEq ▸ ⟨ω.2, hω⟩, fun ⟨hx0, hx1⟩ ↦ ⟨⟨x, hx0⟩, hx1, rfl⟩⟩
    rw [himg, Real.volume_Ioc]
    norm_num
  have hFc_pos : 0 < posLebesgue (Fc ∩ {ω : PosReal | ω.1 ≤ 2}) := by
    have hm : MeasurableSet (Fc ∩ {ω : PosReal | ω.1 ≤ 2}) :=
      (MeasurableSet.univ.diff (measurableSet_le measurable_subtype_coe measurable_const)).inter
        (measurableSet_le measurable_subtype_coe measurable_const)
    rw [posLebesgue_apply hm]
    have himg : Subtype.val '' (Fc ∩ {ω : PosReal | ω.1 ≤ 2}) = Set.Ioc 1 2 := by
      ext x
      simp only [Fc, E, mem_image, mem_inter_iff, Set.mem_sdiff, mem_univ, mem_ofPred_eq, not_le,
        true_and, mem_Ioc]
      exact ⟨fun ⟨ω, ⟨h1, h2⟩, hEq⟩ ↦ hEq ▸ ⟨h1, h2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, lt_trans zero_lt_one hx1⟩, ⟨hx1, hx2⟩, rfl⟩⟩
    rw [himg, Real.volume_Ioc]
    norm_num
  have h_lb : ∀ (S : Set PosReal), 0 < posLebesgue (S ∩ {ω : PosReal | ω.1 ≤ 2}) →
      ENNReal.ofReal (1 / 2) ≤
        eLpNormEssSup (fun ω ↦ (erratumSeq 2 ω - erratumSeq 3 ω) * S.indicator 1 ω)
          posLebesgue := by
    intro S hS
    by_contra hlt
    push Not at hlt
    have hae := ae_le_eLpNormEssSup (μ := posLebesgue)
      (f := fun ω ↦ (erratumSeq 2 ω - erratumSeq 3 ω) * S.indicator 1 ω)
    have hzero : posLebesgue (S ∩ {ω : PosReal | ω.1 ≤ 2}) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
      intro hle
      have hlt' : ‖(erratumSeq 2 ω - erratumSeq 3 ω) * S.indicator 1 ω‖ₑ <
          ENNReal.ofReal (1 / 2) := hle.trans_lt hlt
      rw [hdiff, indicator_of_mem hω.1] at hlt'
      have hω2 : ω.1 ≤ 2 := mem_ofPred_eq.mp hω.2
      rw [ite_eq_left hω2] at hlt'
      simp only [Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hlt'
      exact lt_irrefl _ hlt'
    exact hS.ne' hzero
  have hR_ge : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
      eLpNormEssSup (fun ω ↦ (erratumSeq 2 ω - erratumSeq 3 ω) * E.indicator 1 ω) posLebesgue +
        eLpNormEssSup (fun ω ↦ (erratumSeq 2 ω - erratumSeq 3 ω) * Fc.indicator 1 ω)
          posLebesgue :=
    add_le_add (h_lb E hE_pos) (h_lb Fc hFc_pos)
  have hsum_gt : ENNReal.ofReal (1 / 2) < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact ne_of_lt (hL_le.trans_lt (hsum_gt.trans_le hR_ge))

/-- Zero-limit difference sequence `n ↦ decayingSeq n ω - decayingLimit ω` on `PosReal`,
satisfying measurability, `TendstoAE posLebesgue _ 0`, and
`HasTailFiniteExceedance posLebesgue _ 0`, with an unbounded initial term at `n = 0`. -/
def decayingDiffSeq (n : ℕ) (ω : PosReal) : ℝ :=
  decayingSeq n ω - decayingLimit ω

/-- Definitional unfolding of `decayingDiffSeq`. -/
theorem decayingDiffSeq_def (n : ℕ) (ω : PosReal) :
    decayingDiffSeq n ω = decayingSeq n ω - decayingLimit ω := rfl

/-- Each `decayingDiffSeq n` is measurable. -/
theorem measurable_decayingDiffSeq (n : ℕ) : Measurable (decayingDiffSeq n) :=
  (measurable_decayingSeq n).sub measurable_decayingLimit

/-- `decayingDiffSeq` converges everywhere (hence a.e.) to `0` on `(0, ∞)`. -/
theorem tendstoAE_decayingDiffSeq_zero : TendstoAE posLebesgue decayingDiffSeq 0 :=
  tendstoAE_sub_zero_iff.mpr tendstoAE_decayingSeq

/-- `decayingDiffSeq` satisfies `HasTailFiniteExceedance` with respect to `0`. -/
theorem hasTailFiniteExceedance_decayingDiffSeq_zero :
    HasTailFiniteExceedance posLebesgue decayingDiffSeq 0 :=
  hasTailFiniteExceedance_sub_zero_iff.mpr hasTailFiniteExceedance_decayingSeq

/-- Counterexample under the `f = 0` a.e. reduction showing why shifting to a tail `n ≥ N0` is
necessary: `decayingDiffSeq` satisfies measurability, `TendstoAE posLebesgue _ 0`, and
`HasTailFiniteExceedance posLebesgue _ 0`, yet for every set `G` with
`posLebesgue (univ \ G) < ⊤`, the initial term `decayingDiffSeq 0 * χ_G` does not belong to
`L^∞(posLebesgue)`. -/
theorem not_memLp_decayingDiffSeq_zero_indicator {G : Set PosReal}
    (hG : posLebesgue (Set.univ \ G) < ⊤) :
    ¬ MemLp (fun ω ↦ decayingDiffSeq 0 ω * G.indicator 1 ω) ∞ posLebesgue := by
  intro hmem
  have haesm := hmem.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_exponent_top haesm] at hmem
  set M := eLpNormEssSup (fun ω ↦ decayingDiffSeq 0 ω * G.indicator 1 ω) posLebesgue
  obtain ⟨k, hk⟩ := exists_nat_gt M.toReal
  have hk_lt : M < ENNReal.ofReal ((k : ℝ) + 1) := by
    rw [← ENNReal.ofReal_toReal hmem.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hk.trans (by linarith))
  have hIci_top : posLebesgue {ω : PosReal | (k : ℝ) + 1 ≤ ω.1} = ⊤ := by
    have hm : MeasurableSet {ω : PosReal | (k : ℝ) + 1 ≤ ω.1} :=
      measurableSet_le measurable_const measurable_subtype_coe
    rw [posLebesgue_apply hm]
    have himg : Set.Ici ((k : ℝ) + 1) ⊆ Subtype.val '' {ω : PosReal | (k : ℝ) + 1 ≤ ω.1} := by
      intro x hx
      refine ⟨⟨x, lt_of_lt_of_le (by positivity) hx⟩, hx, rfl⟩
    exact top_unique ((Real.volume_Ici.symm).trans_le (measure_mono himg))
  have hpos_inter : 0 < posLebesgue ({ω : PosReal | (k : ℝ) + 1 ≤ ω.1} ∩ G) := by
    by_contra hle0
    have hzero : posLebesgue ({ω : PosReal | (k : ℝ) + 1 ≤ ω.1} ∩ G) = 0 :=
      le_antisymm (not_lt.1 hle0) zero_le
    have htop : ⊤ ≤ posLebesgue (Set.univ \ G) := by
      calc
        ⊤ = posLebesgue {ω : PosReal | (k : ℝ) + 1 ≤ ω.1} := hIci_top.symm
        _ ≤ posLebesgue (({ω : PosReal | (k : ℝ) + 1 ≤ ω.1} ∩ G) ∪ (Set.univ \ G)) :=
            measure_mono fun ω hω ↦ by
              by_cases hωG : ω ∈ G
              · exact Or.inl ⟨hω, hωG⟩
              · exact Or.inr ⟨mem_univ ω, hωG⟩
        _ ≤ posLebesgue ({ω : PosReal | (k : ℝ) + 1 ≤ ω.1} ∩ G) +
              posLebesgue (Set.univ \ G) := measure_union_le _ _
        _ = posLebesgue (Set.univ \ G) := by rw [hzero, zero_add]
    exact absurd (htop.trans_lt hG) (lt_irrefl ⊤)
  have hae := ae_le_eLpNormEssSup (μ := posLebesgue)
    (f := fun ω ↦ decayingDiffSeq 0 ω * G.indicator 1 ω)
  have hnull : posLebesgue ({ω : PosReal | (k : ℝ) + 1 ≤ ω.1} ∩ G) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
    intro hle
    have hlt' : ‖decayingDiffSeq 0 ω * G.indicator 1 ω‖ₑ < ENNReal.ofReal ((k : ℝ) + 1) :=
      hle.trans_lt hk_lt
    simp only [decayingDiffSeq, decayingSeq, add_sub_cancel_left, ↓reduceIte,
      indicator_of_mem hω.2, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs] at hlt'
    have hge : (k : ℝ) + 1 ≤ |ω.1| := by
      rw [abs_of_pos ω.2]
      exact hω.1
    exact absurd ((ENNReal.ofReal_le_ofReal hge).trans_lt hlt') (lt_irrefl _)
  exact hpos_inter.ne' hnull

end ErrataProofNotes

end Papers.arxiv_2309_08608
