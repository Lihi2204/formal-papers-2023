module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Defs

import TauCeti.Probability.Independence.InfinitePi

/-!
# Pushforward Permutons and Glivenko–Cantelli Consequences

This module formalizes Section 2.3 (Equation (1) and Proposition 2.1) and Section 3.3
(Proposition 3.2) of Valentin Féray and Kelvin Rivera-Lopez, *The permuton limit of random
recursive separable permutations* (`arXiv:2306.04278`), built on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».wassersteinEDist_graphMeasure_empiricalStepFun_le`,
  `Papers.«arxiv-2306.04278».wassersteinDist_graphMeasure_empiricalStepFun_le`,
  `Papers.«arxiv-2306.04278».tendsto_empiricalPermuton_of_tendsto_eLpNorm_empiricalStepFun`:
  Equation (1) `1 / n` Wasserstein-1 approximation between `graphMeasure (empiricalStepFun π)` and
  `(empiricalPermuton π).toMeasure`, and induced weak convergence corollary.
* `Papers.«arxiv-2306.04278».prop_pushforward_convergence_tfae`,
  `Papers.«arxiv-2306.04278».prop_pushforward_convergence_iff`:
  Proposition 2.1 equivalence between `L^p` convergence and weak convergence of graph measures.
* `Papers.«arxiv-2306.04278».ae_goodEvent_infinitePi`, `Papers.«arxiv-2306.04278».ae_goodEvent`:
  almost-sure occurrence of the Glivenko–Cantelli event `goodEvent`.
* `Papers.«arxiv-2306.04278».goodEvent_tendsto_uOrderStat`,
  `Papers.«arxiv-2306.04278».goodEvent_tendsto_gapMax`,
  `Papers.«arxiv-2306.04278».goodEvent_tendsto_empMeas_unionIntervals`:
  Proposition 3.2 (i)–(iii) uniform convergence of order statistics `U_{(⌈nt⌉, n-1)}`, maximal
  gap `Δ_n → 0`, and empirical measures `P_n` over `𝒜_k`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Equation (1) and Proposition 2.1 (Pushforward Permutons) -/

/-- **Equation (1)** (extended Wasserstein-1 form): for every permutation
`π : Equiv.Perm (Fin n)` (`n ≥ 1`), the graph measure of `empiricalStepFun π` lies at
extended `1`-Wasserstein distance at most `1 / n` from `(empiricalPermuton π).toMeasure`. -/
theorem wassersteinEDist_graphMeasure_empiricalStepFun_le {n : ℕ} [NeZero n]
    (π : Equiv.Perm (Fin n)) :
    TauCeti.wassersteinEDist 1 (graphMeasure (empiricalStepFun π))
      (empiricalPermuton π).toMeasure ≤ ENNReal.ofReal (n : ℝ)⁻¹ :=
  ProbabilityTheory.wassersteinEDist_graphMeasure_empiricalStepFun_le π

/-- **Equation (1)** (real-valued Wasserstein-1 form): for every permutation
`π : Equiv.Perm (Fin n)` (`n ≥ 1`), `d_{W,1}(μ_{f_π}, μ_π) ≤ 1 / n`. -/
theorem wassersteinDist_graphMeasure_empiricalStepFun_le {n : ℕ} [NeZero n]
    (π : Equiv.Perm (Fin n)) :
    (TauCeti.wassersteinEDist 1 (graphMeasure (empiricalStepFun π))
      (empiricalPermuton π).toMeasure).toReal ≤ (n : ℝ)⁻¹ :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_graphMeasure_empiricalStepFun_le π)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Weak convergence consequence of Equation (1): if `n_k → ∞` and `empiricalStepFun (π_k)`
converges in `L^p(unitUniformMeasure)` (`1 ≤ p < ∞`) to a measurable `[0, 1]`-valued function
`f`, then `(empiricalPermuton (π_k)).toProbMeasure` converges weakly to `graphMeasure f`. -/
theorem tendsto_empiricalPermuton_of_tendsto_eLpNorm_empiricalStepFun
    {ι : Type*} {F : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
    (π : ∀ i, Equiv.Perm (Fin (n i))) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_mem : ∀ᵐ x ∂unitUniformMeasure, f x ∈ Set.Icc (0 : ℝ) 1)
    (hn : Tendsto n F atTop) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hconv : Tendsto (fun i ↦ eLpNorm (fun x ↦ empiricalStepFun (π i) x - f x) p
      unitUniformMeasure) F (𝓝 0)) :
    Tendsto (fun i ↦ (empiricalPermuton (π i)).toProbMeasure) F
      (𝓝 (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
        (isProbabilityMeasure_graphMeasure hf))) :=
  ProbabilityTheory.tendsto_empiricalPermuton_of_tendsto_eLpNorm_empiricalStepFun
    π hf hf_mem hn hp1 hp_top hconv

/-- **Proposition 2.1** (three-way equivalence): for measurable `[0, 1]`-valued functions,
convergence in `L^p` for some `p ∈ [1, ∞)`, convergence in `L^p` for all `p ∈ [1, ∞)`, and weak
convergence of pushforward graph measures are equivalent. -/
theorem prop_pushforward_convergence_tfae {ι : Type*} {F : Filter ι}
    {fs : ι → ℝ → ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hfs : ∀ i, Measurable (fs i))
    (hf_mem : ∀ᵐ x ∂unitUniformMeasure, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfs_mem : ∀ i, ∀ᵐ x ∂unitUniformMeasure, fs i x ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE [
      ∃ p : ℝ≥0∞, 1 ≤ p ∧ p ≠ ∞ ∧
        Tendsto (fun i ↦ eLpNorm (fun x ↦ fs i x - f x) p unitUniformMeasure) F (𝓝 0),
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        Tendsto (fun i ↦ eLpNorm (fun x ↦ fs i x - f x) p unitUniformMeasure) F (𝓝 0),
      Tendsto (fun i ↦ @Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure (fs i))
          (isProbabilityMeasure_graphMeasure (hfs i)))
        F (𝓝 (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
          (isProbabilityMeasure_graphMeasure hf)))] :=
  tfae_tendsto_graphMeasure_eLpNorm hf hfs hf_mem hfs_mem

/-- **Proposition 2.1** (fixed-exponent `iff` form): for any `1 ≤ p < ∞`, weak convergence of
pushforward graph measures is equivalent to convergence in `L^p(unitUniformMeasure)`. -/
theorem prop_pushforward_convergence_iff {ι : Type*} {F : Filter ι}
    {fs : ι → ℝ → ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hfs : ∀ i, Measurable (fs i))
    (hf_mem : ∀ᵐ x ∂unitUniformMeasure, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfs_mem : ∀ i, ∀ᵐ x ∂unitUniformMeasure, fs i x ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun i ↦ @Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure (fs i))
        (isProbabilityMeasure_graphMeasure (hfs i)))
      F (𝓝 (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
        (isProbabilityMeasure_graphMeasure hf))) ↔
    Tendsto (fun i ↦ eLpNorm (fun x ↦ fs i x - f x) p unitUniformMeasure) F (𝓝 0) :=
  tendsto_graphMeasure_iff_eLpNorm hf hfs hf_mem hfs_mem hp1 hp_top

/-! ### 2. Almost-Sure Occurrence of `goodEvent` (Glivenko–Cantelli) -/

private noncomputable def empCdfGap (u : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  |x - (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), if u (j + 1) ≤ x then (1 : ℝ) else 0|

private noncomputable def goodEventSup (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range fun x : I ↦ empCdfGap u n (x : ℝ))

private lemma bddAbove_range_empCdfGap (u : ℕ → ℝ) (n : ℕ) :
    BddAbove (Set.range fun x : I ↦ empCdfGap u n (x : ℝ)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  let s : ℝ := ∑ j ∈ Finset.range (n + 1), if u (j + 1) ≤ (x : ℝ) then (1 : ℝ) else 0
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have h0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have h1 : s ≤ n + 1 :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
      (by simp)
  have ha0 : 0 ≤ (n + 1 : ℝ)⁻¹ * s := mul_nonneg (inv_nonneg.mpr hn.le) h0
  have ha1 : (n + 1 : ℝ)⁻¹ * s ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn.le)).trans_eq (inv_mul_cancel₀ hn.ne')
  exact abs_le.mpr ⟨by linarith [x.2.1, ha1], by linarith [x.2.2, ha0]⟩

private lemma goodEventSup_nonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ goodEventSup u n :=
  (abs_nonneg _).trans (le_csSup (bddAbove_range_empCdfGap u n) ⟨0, rfl⟩)

private lemma empCdfGap_le_goodEventSup (u : ℕ → ℝ) (n : ℕ) (x : I) :
    empCdfGap u n (x : ℝ) ≤ goodEventSup u n :=
  le_csSup (bddAbove_range_empCdfGap u n) ⟨x, rfl⟩

/-- On the countable i.i.d. uniform product space, `goodEvent` occurs almost surely. -/
theorem ae_goodEvent_infinitePi :
    ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure), u ∈ goodEvent := by
  let μU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure
  have hIoo : ∀ᵐ u ∂μU, ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1 :=
    (ae_all_iff.mpr fun j ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unitUniformMeasure)
        j).quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure).mono fun _ hu j _ ↦ hu j
  have hInj : ∀ᵐ u ∂μU, Function.Injective (fun j : ℕ ↦ u (j + 1)) := by
    have hij : ∀ i j : ℕ, ∀ᵐ u ∂μU, i ≠ j → u (i + 1) ≠ u (j + 1) := fun i j ↦
      (em (i = j)).elim (fun h ↦ Eventually.of_forall fun _ hne ↦ absurd h hne) fun h ↦
        (TauCeti.Probability.ae_eval_ne_eval_infinitePi
          (fun _ : ℕ ↦ unitUniformMeasure) (by omega : i + 1 ≠ j + 1)).mono fun _ hu _ ↦ hu
    exact (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hij i)).mono fun u hu i j heq ↦
      by_contra fun hne ↦ hu i j hne heq
  have hGC : ∀ᵐ u ∂μU, Tendsto (goodEventSup u) atTop (𝓝 0) := by
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j u ↦ u (j + 1)
    have hX : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply (j + 1)
    have hmap : ∀ j, μU.map (X j) = unitUniformMeasure := fun j ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unitUniformMeasure) (j + 1)).map_eq
    have hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μU := fun i j hij ↦
      (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ unitUniformMeasure)).indepFun (by omega : i + 1 ≠ j + 1)
    filter_upwards [ProbabilityTheory.tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hX hmap hindep]
      with u hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n ↦ goodEventSup_nonneg u n) (fun n ↦ csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨x, rfl⟩
    have hbdd : BddAbove (Set.range fun t : ℝ ↦
        |empiricalCdf (fun j ↦ u (j + 1)) n t - cdf unitUniformMeasure t|) := by
      refine ⟨1, ?_⟩; rintro _ ⟨t, rfl⟩; rw [empiricalCdf_def]
      exact abs_le.mpr ⟨by linarith [cdf_nonneg (TauCeti.Probability.empiricalMeasure
          (fun j ↦ u (j + 1)) n : Measure ℝ) t, cdf_le_one unitUniformMeasure t],
        by linarith [cdf_le_one (TauCeti.Probability.empiricalMeasure
          (fun j ↦ u (j + 1)) n : Measure ℝ) t, cdf_nonneg unitUniformMeasure t]⟩
    have hcdf : cdf unitUniformMeasure (x : ℝ) = (x : ℝ) := by
      rw [cdf_unitUniformMeasure, min_eq_left x.2.2, max_eq_right x.2.1]
    have hemp : empiricalCdf (fun j ↦ u (j + 1)) n (x : ℝ) = (n + 1 : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), if u (j + 1) ≤ (x : ℝ) then (1 : ℝ) else 0 := by
      rw [empiricalCdf_apply]; push_cast; simp [Set.indicator_apply]
    dsimp only
    rw [show empCdfGap u n (x : ℝ) =
        |empiricalCdf (fun j ↦ u (j + 1)) n (x : ℝ) - cdf unitUniformMeasure (x : ℝ)| by
      rw [empCdfGap, hcdf, hemp, abs_sub_comm]]
    exact le_csSup hbdd ⟨(x : ℝ), rfl⟩
  filter_upwards [hIoo, hInj, hGC] with u h1 h2 h3
  exact (goodEvent_def u).mpr ⟨h1, h2, h3⟩

/-- **Proposition 3.2 (almost-sure event)**: under `recProbMeasure p`, `ω.1 ∈ goodEvent` almost
surely. -/
theorem ae_goodEvent (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p), ω.1 ∈ goodEvent :=
  (⟨measurable_fst, map_fst_recProbMeasure p⟩ :
    MeasurePreserving Prod.fst (recProbMeasure p)
      (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure)).quasiMeasurePreserving.ae
    ae_goodEvent_infinitePi

/-! ### 3. Order Statistics and Maximal Gap on `goodEvent` -/

/-- On `goodEvent`, every coordinate `U_j` (`j ≥ 1`) lies strictly inside `(0, 1)`. -/
theorem goodEvent_mem_Ioo {u : ℕ → ℝ} (hu : u ∈ goodEvent) {j : ℕ} (hj : 1 ≤ j) :
    u j ∈ Set.Ioo (0 : ℝ) 1 :=
  (goodEvent_def u).mp hu |>.1 j hj

/-- On `goodEvent`, the sequence `j ↦ u (j + 1)` is injective. -/
theorem goodEvent_injective {u : ℕ → ℝ} (hu : u ∈ goodEvent) :
    Function.Injective (fun j : ℕ ↦ u (j + 1)) :=
  (goodEvent_def u).mp hu |>.2.1

/-- On `goodEvent`, `uVal u` is injective on all of `ℕ`. -/
theorem goodEvent_uVal_injective {u : ℕ → ℝ} (hu : u ∈ goodEvent) :
    Function.Injective (uVal u) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · rw [uVal_zero, uVal_of_pos u hj] at hij
    exact absurd hij.symm (goodEvent_mem_Ioo hu hj).1.ne'
  · rw [uVal_of_pos u hi, uVal_zero] at hij
    exact absurd hij (goodEvent_mem_Ioo hu hi).1.ne'
  · rw [uVal_of_pos u hi, uVal_of_pos u hj, show i = (i - 1) + 1 by omega,
      show j = (j - 1) + 1 by omega] at hij
    have := goodEvent_injective hu hij; omega

private lemma uWithEnds_eq_cases (u : ℕ → ℝ) (n : ℕ) (i : Fin (n + 2)) :
    (i = 0 ∧ uWithEnds u n i = 0) ∨
    (1 ≤ i.val ∧ i.val ≤ n ∧ uWithEnds u n i = u i.val) ∨
    (i = Fin.last (n + 1) ∧ uWithEnds u n i = 1) := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    exact Or.inl ⟨hi, by rw [hi, uWithEnds_zero]⟩
  · by_cases hn : i.val ≤ n
    · exact Or.inr (Or.inl ⟨Nat.pos_of_ne_zero h0, hn,
        by simpa using uWithEnds_mid u n (Nat.pos_of_ne_zero h0) hn⟩)
    · have hl : i = Fin.last (n + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      exact Or.inr (Or.inr ⟨hl, by rw [hl, uWithEnds_last]⟩)

/-- On `goodEvent`, `uWithEnds u n` takes values in `[0, 1]`. -/
theorem uWithEnds_mem_Icc_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ)
    (i : Fin (n + 2)) : uWithEnds u n i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases uWithEnds_eq_cases u n i with ⟨_, h⟩ | ⟨hi1, _, h⟩ | ⟨_, h⟩
  · rw [h]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h]; have hm := goodEvent_mem_Ioo hu hi1; exact ⟨hm.1.le, hm.2.le⟩
  · rw [h]; exact ⟨zero_le_one, le_rfl⟩

/-- On `goodEvent`, `uWithEnds u n` is injective on `Fin (n + 2)`. -/
theorem uWithEnds_injective_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ) :
    Function.Injective (uWithEnds u n) := by
  intro i j hij
  rcases uWithEnds_eq_cases u n i with ⟨rfl, hi⟩ | ⟨hi1, _, hi⟩ | ⟨rfl, hi⟩ <;>
    rcases uWithEnds_eq_cases u n j with ⟨rfl, hj⟩ | ⟨hj1, _, hj⟩ | ⟨rfl, hj⟩
  · rfl
  · exact absurd (hi.symm.trans (hij.trans hj)).symm (goodEvent_mem_Ioo hu hj1).1.ne'
  · exact absurd (hi.symm.trans (hij.trans hj)) zero_ne_one
  · exact absurd (hi.symm.trans (hij.trans hj)) (goodEvent_mem_Ioo hu hi1).1.ne'
  · rw [hi, hj, show i.val = (i.val - 1) + 1 by omega,
      show j.val = (j.val - 1) + 1 by omega] at hij
    exact Fin.ext (by have := goodEvent_injective hu hij; omega)
  · exact absurd (hi.symm.trans (hij.trans hj)) (goodEvent_mem_Ioo hu hi1).2.ne
  · exact absurd (hi.symm.trans (hij.trans hj)) one_ne_zero
  · exact absurd (hi.symm.trans (hij.trans hj)).symm (goodEvent_mem_Ioo hu hj1).2.ne
  · rfl

/-- On `goodEvent`, `uOrderStat u n` is strictly increasing on `Fin (n + 2)`. -/
theorem strictMono_uOrderStat_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ) :
    StrictMono (uOrderStat u n) := by
  intro a b hab
  refine lt_of_le_of_ne (monotone_uOrderStat u n hab.le) fun heq ↦ ?_
  rw [uOrderStat_def, uOrderStat_def] at heq
  exact hab.ne ((Tuple.sort (uWithEnds u n)).injective
    (uWithEnds_injective_of_goodEvent hu n heq))

/-- On `goodEvent`, every order statistic `U_{(j, n)}` lies in `[0, 1]`. -/
theorem uOrderStat_mem_Icc_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ)
    (j : Fin (n + 2)) : uOrderStat u n j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [uOrderStat_def]
  exact uWithEnds_mem_Icc_of_goodEvent hu n _

/-- On `goodEvent`, `U_{(0, n)} = 0`. -/
theorem uOrderStat_zero_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ) :
    uOrderStat u n 0 = 0 := by
  obtain ⟨k, hk⟩ := (Tuple.sort (uWithEnds u n)).surjective 0
  have h0 : uOrderStat u n k = 0 := by rw [uOrderStat_def, hk, uWithEnds_zero]
  exact le_antisymm ((monotone_uOrderStat u n (Fin.zero_le k)).trans_eq h0)
    (uOrderStat_mem_Icc_of_goodEvent hu n 0).1

/-- On `goodEvent`, `U_{(n + 1, n)} = 1`. -/
theorem uOrderStat_last_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ) :
    uOrderStat u n (Fin.last (n + 1)) = 1 := by
  obtain ⟨k, hk⟩ := (Tuple.sort (uWithEnds u n)).surjective (Fin.last (n + 1))
  have h1 : uOrderStat u n k = 1 := by rw [uOrderStat_def, hk, uWithEnds_last]
  exact le_antisymm (uOrderStat_mem_Icc_of_goodEvent hu n (Fin.last (n + 1))).2
    (h1.symm.trans_le (monotone_uOrderStat u n (Fin.le_last k)))

private lemma sum_indicator_range_uOrderStat (u : ℕ → ℝ) (hu : u ∈ goodEvent) (n : ℕ)
    (k : Fin (n + 2)) :
    (∑ j ∈ Finset.range n, if u (j + 1) ≤ uOrderStat u n k then (1 : ℝ) else 0) =
      (min k.val n : ℕ) := by
  classical
  have htot : (∑ i : Fin (n + 2), if uWithEnds u n i ≤ uOrderStat u n k then 1 else 0) =
      k.val + 1 := by
    have hreidx : (∑ i : Fin (n + 2), if uWithEnds u n i ≤ uOrderStat u n k then 1 else 0) =
        ∑ m : Fin (n + 2), if m ≤ k then 1 else 0 := by
      rw [← Equiv.sum_comp (Tuple.sort (uWithEnds u n)) fun i : Fin (n + 2) ↦
        if uWithEnds u n i ≤ uOrderStat u n k then 1 else 0]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hle : uWithEnds u n (Tuple.sort (uWithEnds u n) m) ≤ uOrderStat u n k ↔ m ≤ k := by
        rw [← uOrderStat_def u n m]; exact (strictMono_uOrderStat_of_goodEvent hu n).le_iff_le
      simp [hle]
    rw [hreidx, ← Finset.card_filter, ← Finset.card_range (k.val + 1)]
    refine Finset.card_nbij (fun m : Fin (n + 2) ↦ m.val)
      (fun m hm ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2)))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
    exact ⟨⟨r, by have := Finset.mem_range.mp (Finset.mem_coe.mp hr); omega⟩,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hr)))⟩), rfl⟩
  have hsplit : (∑ i : Fin (n + 2), if uWithEnds u n i ≤ uOrderStat u n k then 1 else 0) =
      1 + (∑ j ∈ Finset.range n, if u (j + 1) ≤ uOrderStat u n k then 1 else 0) +
        (if k.val = n + 1 then 1 else 0) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : uWithEnds u n 0 ≤ uOrderStat u n k := by
      rw [uWithEnds_zero]; exact (uOrderStat_mem_Icc_of_goodEvent hu n k).1
    have hlast : uWithEnds u n (Fin.last n).succ ≤ uOrderStat u n k ↔ k.val = n + 1 := by
      rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl, uWithEnds_last,
        ← uOrderStat_last_of_goodEvent hu n, (strictMono_uOrderStat_of_goodEvent hu n).le_iff_le]
      exact ⟨fun h ↦ by have hv := Fin.le_def.mp h; rw [Fin.val_last] at hv; omega,
        fun h ↦ Fin.le_def.mpr (by rw [Fin.val_last, h])⟩
    have hmid : (∑ j : Fin n,
        if uWithEnds u n j.castSucc.succ ≤ uOrderStat u n k then 1 else 0) =
        ∑ j ∈ Finset.range n, if u (j + 1) ≤ uOrderStat u n k then 1 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show j.castSucc.succ = ⟨j.val + 1, by omega⟩ from rfl,
        uWithEnds_mid u n (by omega) (by omega)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), hmid, ← add_assoc]
    congr 1; simp only [hlast]
  have hnat : (∑ j ∈ Finset.range n, if u (j + 1) ≤ uOrderStat u n k then 1 else 0) =
      min k.val n := by
    have hk_le : k.val ≤ n + 1 := Nat.lt_succ_iff.mp k.isLt
    by_cases hkn : k.val ≤ n
    · rw [min_eq_left hkn]; simp only [show k.val ≠ n + 1 by omega, ↓reduceIte] at hsplit; omega
    · rw [min_eq_right (by omega : n ≤ k.val)]
      simp only [show k.val = n + 1 by omega, ↓reduceIte] at hsplit; omega
  rw [← hnat]; push_cast; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma abs_uOrderStat_sub_div_le {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ)
    (k : Fin (n + 2)) :
    |uOrderStat u n k - (k.val : ℝ) / (n + 1 : ℝ)| ≤ goodEventSup u n + (n + 1 : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let xk : I := ⟨uOrderStat u n k, uOrderStat_mem_Icc_of_goodEvent hu n k⟩
  have hsum :
      (∑ j ∈ Finset.range (n + 1), if u (j + 1) ≤ uOrderStat u n k then (1 : ℝ) else 0) =
        (min k.val n : ℝ) + if u (n + 1) ≤ uOrderStat u n k then (1 : ℝ) else 0 := by
    rw [Finset.sum_range_succ, sum_indicator_range_uOrderStat u hu n k]; norm_cast
  have hmin_diff : |(min (k.val : ℝ) (n : ℝ)) +
      (if u (n + 1) ≤ uOrderStat u n k then (1 : ℝ) else 0) - (k.val : ℝ)| ≤ 1 := by
    have hk_le : k.val ≤ n + 1 := Nat.lt_succ_iff.mp k.isLt
    by_cases hkn : k.val ≤ n
    · rw [min_eq_left (by exact_mod_cast hkn)]; split_ifs <;> norm_num
    · have hkeq : k.val = n + 1 := by omega
      rw [hkeq, min_eq_right (by exact_mod_cast Nat.le_succ n)]; push_cast; split_ifs <;> norm_num
  have h2 : |(n + 1 : ℝ)⁻¹ *
      (∑ j ∈ Finset.range (n + 1), if u (j + 1) ≤ uOrderStat u n k then (1 : ℝ) else 0) -
      (k.val : ℝ) / (n + 1 : ℝ)| ≤ (n + 1 : ℝ)⁻¹ := by
    rw [hsum, div_eq_inv_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hn.le) hmin_diff
  exact (abs_sub_le _ _ _).trans (add_le_add (empCdfGap_le_goodEventSup u n xk) h2)

private lemma tendsto_goodEventSup_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) :
    Tendsto (goodEventSup u) atTop (𝓝 0) :=
  (goodEvent_def u).mp hu |>.2.2

private lemma ceil_mul_lt (n : ℕ) (t : I) : Nat.ceil ((n + 1 : ℝ) * (t : ℝ)) < n + 2 :=
  Nat.lt_succ_of_le (Nat.ceil_le.mpr
    ((mul_le_of_le_one_right (by positivity) t.2.2).trans_eq (by push_cast; rfl)))

private lemma tendsto_inv_add_one : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- **Proposition 3.2 (i)**: on `goodEvent`, `U_{(⌈n t⌉, n - 1)}` converges uniformly on `[0, 1]`
to `t` (indexed here with `m = n + 1` so `U_{(\cdot, n)}` has `n + 2` endpoints). -/
theorem goodEvent_tendsto_uOrderStat {u : ℕ → ℝ} (hu : u ∈ goodEvent) :
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun t : I ↦
        |uOrderStat u n ⟨Nat.ceil ((n + 1 : ℝ) * (t : ℝ)),
          Nat.lt_succ_of_le (Nat.ceil_le.mpr
            ((mul_le_of_le_one_right (by positivity) t.2.2).trans_eq (by push_cast; rfl)))⟩ -
          (t : ℝ)|))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ goodEventSup u n + 2 * (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_goodEventSup_of_goodEvent hu).add
      (tendsto_const_nhds.mul tendsto_inv_add_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ ?_) (fun n ↦ csSup_le (Set.range_nonempty _) ?_)
  · refine (abs_nonneg _).trans (le_csSup ⟨1, ?_⟩ ⟨0, rfl⟩)
    rintro _ ⟨t, rfl⟩
    let k : Fin (n + 2) := ⟨Nat.ceil ((n + 1 : ℝ) * (t : ℝ)), ceil_mul_lt n t⟩
    have hm := uOrderStat_mem_Icc_of_goodEvent hu n k
    exact abs_le.mpr ⟨by linarith [hm.1, t.2.2], by linarith [hm.2, t.2.1]⟩
  · rintro _ ⟨t, rfl⟩
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    let k : Fin (n + 2) := ⟨Nat.ceil ((n + 1 : ℝ) * (t : ℝ)), ceil_mul_lt n t⟩
    have hceil_lo : (n + 1 : ℝ) * (t : ℝ) ≤ (k.val : ℝ) := Nat.le_ceil _
    have hceil_hi : (k.val : ℝ) < (n + 1 : ℝ) * (t : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hn.le t.2.1)
    have hkt : |(k.val : ℝ) / (n + 1 : ℝ) - (t : ℝ)| ≤ (n + 1 : ℝ)⁻¹ := by
      have hlo : (t : ℝ) ≤ (k.val : ℝ) / (n + 1 : ℝ) := (le_div_iff₀ hn).mpr (by linarith)
      have hhi : (k.val : ℝ) / (n + 1 : ℝ) ≤ (t : ℝ) + (n + 1 : ℝ)⁻¹ := by
        rw [div_le_iff₀ hn, add_mul, inv_mul_cancel₀ hn.ne']; linarith
      exact abs_le.mpr ⟨by linarith [inv_nonneg.mpr hn.le], by linarith⟩
    exact (abs_sub_le _ _ _).trans
      ((add_le_add (abs_uOrderStat_sub_div_le hu n k) hkt).trans_eq (by ring))

/-- **Proposition 3.2 (ii)**: on `goodEvent`, the maximal gap `Δ_n = gapMax u n` converges to
`0`. -/
theorem goodEvent_tendsto_gapMax {u : ℕ → ℝ} (hu : u ∈ goodEvent) :
    Tendsto (gapMax u) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 * goodEventSup u n + 3 * (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_goodEventSup_of_goodEvent hu)).add
      (tendsto_const_nhds.mul tendsto_inv_add_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ gapMax_nonneg u n) (fun n ↦ ?_)
  rw [gapMax_def]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have h1 := abs_le.mp (abs_uOrderStat_sub_div_le hu n j.succ)
  have h2 := abs_le.mp (abs_uOrderStat_sub_div_le hu n j.castSucc)
  have hstep : (j.succ.val : ℝ) / (n + 1 : ℝ) - (j.castSucc.val : ℝ) / (n + 1 : ℝ) =
      (n + 1 : ℝ)⁻¹ := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [← sub_div, add_sub_cancel_left, one_div]
  linarith

/-! ### 4. Empirical Measures Over `𝒜_k` on `goodEvent` -/

private lemma sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma empMeas_real_apply (u : ℕ → ℝ) (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    (empMeas u (n + 1)).real S =
      (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), S.indicator (1 : ℝ → ℝ) (uVal u j) := by
  classical
  rw [empMeas_of_pos u (Nat.succ_pos n), measureReal_def, smul_apply, smul_eq_mul,
    sum_measure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum]
  · push_cast; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.dirac_apply' _ hS, Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp
  · intro j _; rw [Measure.dirac_apply' _ hS]; by_cases hj : uVal u j ∈ S <;> simp [hj]

private lemma abs_unitUniform_sub_empMeas_Iic_le (u : ℕ → ℝ) (n : ℕ) (x : I) :
    |unitUniformMeasure.real (Set.Iic (x : ℝ)) - (empMeas u (n + 1)).real (Set.Iic (x : ℝ))| ≤
      goodEventSup u n + (n + 1 : ℝ)⁻¹ := by
  classical
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [measureReal_Iic_unitUniformMeasure_of_mem_Icc x.2,
    empMeas_real_apply u n measurableSet_Iic]
  have hsum_emp :
      (∑ j ∈ Finset.range (n + 1), (Set.Iic (x : ℝ)).indicator (1 : ℝ → ℝ) (uVal u j)) =
        (∑ j ∈ Finset.range n, if u (j + 1) ≤ (x : ℝ) then (1 : ℝ) else 0) +
          (if (0 : ℝ) ≤ (x : ℝ) then (1 : ℝ) else 0) := by
    rw [Finset.sum_range_succ', uVal_zero]
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, uVal_succ]
  have hdiff : |(n + 1 : ℝ)⁻¹ *
      (∑ j ∈ Finset.range (n + 1), if u (j + 1) ≤ (x : ℝ) then (1 : ℝ) else 0) -
      (n + 1 : ℝ)⁻¹ *
      (∑ j ∈ Finset.range (n + 1), (Set.Iic (x : ℝ)).indicator (1 : ℝ → ℝ) (uVal u j))| ≤
      (n + 1 : ℝ)⁻¹ := by
    rw [hsum_emp, Finset.sum_range_succ, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn),
      add_sub_add_left_eq_sub]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hn.le) (by split_ifs <;> norm_num)
  exact (abs_sub_le _ _ _).trans (add_le_add (empCdfGap_le_goodEventSup u n x) hdiff)

private lemma empMeas_real_singleton_le {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ) (x : ℝ) :
    (empMeas u (n + 1)).real ({x} : Set ℝ) ≤ (n + 1 : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [empMeas_real_apply u n (measurableSet_singleton x)]
  refine mul_le_of_le_one_right (inv_nonneg.mpr hn.le) ?_
  by_cases hex : ∃ j₀ ∈ Finset.range (n + 1), uVal u j₀ = x
  · obtain ⟨j₀, hj₀, hfj₀⟩ := hex
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ Set.indicator_of_notMem
        (fun h ↦ hne (goodEvent_uVal_injective hu ((Set.mem_singleton_iff.mp h).trans hfj₀.symm)))
        _) (fun hnot ↦ absurd hj₀ hnot)]
    simp [Set.indicator_of_mem, hfj₀]
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun h ↦ hex j hj h) _]
    exact zero_le_one

private lemma measureReal_Ioc_sub_singleton_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    {J : Set ℝ} {a b : ℝ} (hsub : J ⊆ Set.Icc a b) (hsup : Set.Ioo a b ⊆ J) :
    ν.real (Set.Ioc a b) - ν.real ({b} : Set ℝ) ≤ ν.real J ∧
      ν.real J ≤ ν.real (Set.Ioc a b) + ν.real ({a} : Set ℝ) := by
  have h1 : Set.Ioc a b ⊆ J ∪ ({b} : Set ℝ) := fun x ⟨hax, hxb⟩ ↦
    (eq_or_lt_of_le hxb).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl (hsup ⟨hax, h⟩))
  have h2 : J ⊆ ({a} : Set ℝ) ∪ Set.Ioc a b := fun x hx ↦
    (eq_or_lt_of_le (hsub hx).1).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr ⟨h, (hsub hx).2⟩)
  exact ⟨by linarith [(measureReal_mono (μ := ν) h1).trans (measureReal_union_le J {b})],
    by linarith [(measureReal_mono (μ := ν) h2).trans (measureReal_union_le {a} (Set.Ioc a b))]⟩

private lemma abs_unitUniform_sub_empMeas_unitInterval_le {u : ℕ → ℝ} (hu : u ∈ goodEvent)
    (n : ℕ) {J : Set ℝ} (hJ : IsUnitIntervalSubset J) :
    |unitUniformMeasure.real J - (empMeas u (n + 1)).real J| ≤
      2 * goodEventSup u n + 3 * (n + 1 : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  by_cases hne : J.Nonempty
  · let a : ℝ := sInf J; let b : ℝ := sSup J
    have hbddLo : BddBelow J := ⟨0, fun y hy ↦ (hJ.subset_Icc hy).1⟩
    have hbddHi : BddAbove J := ⟨1, fun y hy ↦ (hJ.subset_Icc hy).2⟩
    have hab : a ≤ b := hne.elim fun _ hy ↦ (csInf_le hbddLo hy).trans (le_csSup hbddHi hy)
    have haI : a ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csInf hne fun y hy ↦ (hJ.subset_Icc hy).1,
      hab.trans (csSup_le hne fun y hy ↦ (hJ.subset_Icc hy).2)⟩
    have hbI : b ∈ Set.Icc (0 : ℝ) 1 := ⟨haI.1.trans hab,
      csSup_le hne fun y hy ↦ (hJ.subset_Icc hy).2⟩
    have hsup : Set.Ioo a b ⊆ J := fun _ ⟨hax, hxb⟩ ↦ by
      obtain ⟨y₁, hy₁, hy₁x⟩ := exists_lt_of_csInf_lt hne hax
      obtain ⟨y₂, hy₂, hxy₂⟩ := exists_lt_of_lt_csSup hne hxb
      exact hJ.ordConnected.out hy₁ hy₂ ⟨hy₁x.le, hxy₂.le⟩
    have hsub : J ⊆ Set.Icc a b := fun _ hy ↦ ⟨csInf_le hbddLo hy, le_csSup hbddHi hy⟩
    have hU := measureReal_Ioc_sub_singleton_le (ν := unitUniformMeasure) hsub hsup
    have hU0 (x : ℝ) : unitUniformMeasure.real ({x} : Set ℝ) = 0 := by simp [measureReal_def]
    have hUeq : unitUniformMeasure.real J = unitUniformMeasure.real (Set.Ioc a b) := by
      linarith [hU.1, hU.2, hU0 a, hU0 b]
    have hP := measureReal_Ioc_sub_singleton_le (ν := empMeas u (n + 1)) hsub hsup
    have hPdiff : |(empMeas u (n + 1)).real J - (empMeas u (n + 1)).real (Set.Ioc a b)| ≤
        (n + 1 : ℝ)⁻¹ := abs_le.mpr ⟨by linarith [empMeas_real_singleton_le hu n b],
      by linarith [empMeas_real_singleton_le hu n a]⟩
    have hIoc_eq (ν : Measure ℝ) [IsFiniteMeasure ν] :
        ν.real (Set.Ioc a b) = ν.real (Set.Iic b) - ν.real (Set.Iic a) := by
      rw [show Set.Ioc a b = Set.Iic b \ Set.Iic a from by ext x; simp,
        measureReal_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic]
    have hIoc_diff : |unitUniformMeasure.real (Set.Ioc a b) -
        (empMeas u (n + 1)).real (Set.Ioc a b)| ≤ 2 * goodEventSup u n + 2 * (n + 1 : ℝ)⁻¹ := by
      rw [hIoc_eq, hIoc_eq, sub_sub_sub_comm]
      exact (abs_sub _ _).trans ((add_le_add (abs_unitUniform_sub_empMeas_Iic_le u n ⟨b, hbI⟩)
        (abs_unitUniform_sub_empMeas_Iic_le u n ⟨a, haI⟩)).trans_eq (by ring))
    rw [hUeq]
    refine (abs_sub_le _ ((empMeas u (n + 1)).real (Set.Ioc a b)) _).trans ?_
    rw [abs_sub_comm ((empMeas u (n + 1)).real (Set.Ioc a b))]
    exact (add_le_add hIoc_diff hPdiff).trans_eq (by ring)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty, measureReal_empty, sub_zero,
      abs_zero]
    linarith [goodEventSup_nonneg u n, inv_nonneg.mpr hn.le]

/-- **Proposition 3.2 (iii)**: on `goodEvent`, for every `k : ℕ`, the empirical measure `P_{n+1}`
converges uniformly to Lebesgue measure over the class `𝒜_k = unionIntervals k`. -/
theorem goodEvent_tendsto_empMeas_unionIntervals {u : ℕ → ℝ} (hu : u ∈ goodEvent) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
      sSup {r : ℝ | ∃ J ∈ unionIntervals k,
        r = |unitUniformMeasure.real J - (empMeas u (n + 1)).real J|})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (k : ℝ) * (2 * goodEventSup u n + 3 * (n + 1 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul
      (tendsto_goodEventSup_of_goodEvent hu)).add (tendsto_const_nhds.mul tendsto_inv_add_one))
  have hemp_mem : (∅ : Set ℝ) ∈ unionIntervals k :=
    (unionIntervals_def k ∅).mpr ⟨0, Nat.zero_le k, Fin.elim0, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, by simp⟩
  have hset_le : ∀ n : ℕ, ∀ r ∈ {r : ℝ | ∃ J ∈ unionIntervals k,
      r = |unitUniformMeasure.real J - (empMeas u (n + 1)).real J|},
      r ≤ (k : ℝ) * (2 * goodEventSup u n + 3 * (n + 1 : ℝ)⁻¹) := by
    rintro n r ⟨S, hS, rfl⟩
    obtain ⟨m, hm, J, hJ, hdisj, rfl⟩ := (unionIntervals_def k S).mp hS
    have hmeas (ν : Measure ℝ) [IsFiniteMeasure ν] :
        ν.real (⋃ i : Fin m, J i) = ∑ i : Fin m, ν.real (J i) := by
      rw [show (⋃ i : Fin m, J i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), J i from by simp]
      exact measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
        (fun i _ ↦ (hJ i).measurableSet) (fun i _ ↦ measure_ne_top _ _)
    have hnonneg : 0 ≤ 2 * goodEventSup u n + 3 * (n + 1 : ℝ)⁻¹ :=
      add_nonneg (mul_nonneg zero_le_two (goodEventSup_nonneg u n)) (by positivity)
    rw [hmeas unitUniformMeasure, hmeas (empMeas u (n + 1)), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦
      abs_unitUniform_sub_empMeas_unitInterval_le hu n (hJ i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hnonneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ le_csSup ⟨(k : ℝ) * (2 * goodEventSup u n + 3 * (n + 1 : ℝ)⁻¹), hset_le n⟩
      ⟨∅, hemp_mem, by simp⟩)
    (fun n ↦ csSup_le ⟨0, ∅, hemp_mem, by simp⟩ (hset_le n))

end Papers.arxiv_2306_04278
