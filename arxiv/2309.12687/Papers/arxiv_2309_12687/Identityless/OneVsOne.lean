module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.Identityless.Basic
public import Papers.arxiv_2309_12687.Identityless.Optimality

import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# One-Versus-One Variant of NI-ME (`NI-ME-1v1`)

This module formalizes Section 3.3 of Pai–Karamchandani–Nair (`arXiv:2309.12687v1`), defining the
pairwise GLR statistic `nime1v1Zab`, the NI-ME-1v1 stopping statistic `nime1v1Z`, the sequential
algorithm (`nime1v1Stop`, `nime1v1Est`, `nime1v1Alg`), its `δ`-PC soundness theorem
(`thm_correctness_1v1_identityless`), the sample-path dominance comparison against NI-ME
(`nimeZ_le_nime1v1Z`, `nime1v1Stop_le_nimeStop`, `lemma_iless_1v1_versus_nime`), and the
inherited asymptotic optimality corollary (`cor_optimality_1v1_identityless`).

## Main declarations

- `multinomialBeta_two_nat_add_one`, `nime1v1Zab`, `nime1v1Zab_eq_factorial`, `nime1v1Zab_zero`.
- `nime1v1Z`, `nime1v1Z_zero`, `nime1v1Z_le_of_ne`, `nime1v1Z_eq_iInf`.
- `nime1v1Stop`, `isStoppingTime_nime1v1Stop`, `nime1v1Est`, `measurable_nime1v1Est`,
  `nime1v1Alg`.
- `thm_correctness_1v1_identityless`.
- `nimeZ_le_nime1v1Z`, `nime1v1Stop_le_nimeStop`, `lemma_iless_1v1_versus_nime`.
- `cor_optimality_1v1_identityless`: asymptotic optimality of `NI-ME-1v1`
  (`revised_one_v_one_iless.tex`).

## Source correspondence

From `revised_one_v_one_iless.tex` (`arXiv:2309.12687v1`):

- `\label{eq:nimeivi_stopping}`: `nime1v1Zab`, `nime1v1Z`, `nime1v1Z_le_of_ne`, `nime1v1Z_eq_iInf`,
  `nime1v1Stop`, `nime1v1Est`, `nime1v1Alg`.
- `\label{thm:correctness_1v1_identityless}`: `thm_correctness_1v1_identityless`.
- `\label{lemma:iless_1v1_versus_nime}`: `nimeZ_le_nime1v1Z`, `nime1v1Stop_le_nimeStop`,
  `lemma_iless_1v1_versus_nime`.
- Section 3.3 Corollary (`revised_one_v_one_iless.tex:103-107`): `cor_optimality_1v1_identityless`.
-/

@[expose] public section

namespace Papers.arxiv_2309_12687

open Convexity Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology

/-! ### Pairwise 1v1 statistics and stopping rule -/

private noncomputable def twoSampleStat (a b : ℕ) : ℝ :=
  Real.log (multinomialBeta fun i : Fin 2 ↦ if i = 0 then (a : ℝ) + 1 else (b : ℝ) + 1) -
    ((a : ℝ) + (b : ℝ)) * Real.log (1 / 2)

/-- Factorial closed form for the two-argument multinomial beta function `B(m + 1, n + 1)`. -/
theorem multinomialBeta_two_nat_add_one (m n : ℕ) :
    multinomialBeta (fun i : Fin 2 ↦ if i = 0 then (m : ℝ) + 1 else (n : ℝ) + 1) =
      ((m ! : ℝ) * (n ! : ℝ)) / (((m + n + 1)! : ℕ) : ℝ) := by
  let c : Fin 2 → ℕ := fun i ↦ if i = 0 then m else n
  rw [show (fun i : Fin 2 ↦ if i = 0 then (m : ℝ) + 1 else (n : ℝ) + 1) =
      fun i ↦ (c i : ℝ) + 1 by ext i; fin_cases i <;> simp [c],
    multinomialBeta_nat_add_one (K := 2) c,
    show (∏ i : Fin 2, ((c i)! : ℝ)) = (m ! : ℝ) * (n ! : ℝ) by rw [Fin.prod_univ_two]; simp [c],
    show ∑ i : Fin 2, c i + 2 - 1 = m + n + 1 by rw [Fin.sum_univ_two]; simp [c]]

private noncomputable def pairRatio (a b : ℕ) : ℝ :=
  ((a ! : ℝ) * (b ! : ℝ) * (2 : ℝ) ^ (a + b)) / (((a + b + 1)! : ℕ) : ℝ)

private lemma pairRatio_pos (a b : ℕ) : 0 < pairRatio a b := by unfold pairRatio; positivity

private lemma twoSampleStat_eq_log_pairRatio (a b : ℕ) :
    twoSampleStat a b = Real.log (pairRatio a b) := by
  rw [twoSampleStat, multinomialBeta_two_nat_add_one, sub_eq_add_neg,
    show -(((a : ℝ) + (b : ℝ)) * Real.log (1 / 2)) = Real.log ((2 : ℝ) ^ (a + b)) by
      rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_add]; ring,
    ← Real.log_mul (by positivity) (by positivity), div_mul_eq_mul_div, pairRatio]

private lemma pairRatio_antitone_right {a b₁ b₂ : ℕ} (h12 : b₁ ≤ b₂) (h2a : b₂ ≤ a) :
    pairRatio a b₂ ≤ pairRatio a b₁ := by
  induction h12 with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : pairRatio a (m + 1) =
        pairRatio a m * ((2 * ((m : ℝ) + 1)) / ((a : ℝ) + (m : ℝ) + 2)) := by
      rw [pairRatio, pairRatio, show a + (m + 1) + 1 = (a + m + 1) + 1 by omega,
        show a + (m + 1) = a + m + 1 by omega, Nat.factorial_succ m,
        Nat.factorial_succ (a + m + 1), pow_succ]
      have h1 : (((a + m + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (a : ℝ) + (m : ℝ) + 2 ≠ 0 := by positivity
      push_cast; rw [show (a : ℝ) + (m : ℝ) + 1 + 1 = (a : ℝ) + (m : ℝ) + 2 by ring]
      field_simp [h1, h2]
    refine (hstep ▸ mul_le_of_le_one_right (pairRatio_pos a m).le ?_).trans (ih (by omega))
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 2 * (m + 1) ≤ a + m + 2)

/-- Pairwise 1v1 GLR statistic `Z̃_{a,b}(t)` defined using only samples from `a` and `b`. -/
noncomputable def nime1v1Zab {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) : ℝ :=
  Real.log (multinomialBeta fun i : Fin 2 ↦
      if i = 0 then (countAt a t ω : ℝ) + 1 else (countAt b t ω : ℝ) + 1) -
    ((countAt a t ω : ℝ) + (countAt b t ω : ℝ)) * Real.log (1 / 2)

theorem nime1v1Zab_def {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    nime1v1Zab a b t ω =
      Real.log (multinomialBeta fun i : Fin 2 ↦
          if i = 0 then (countAt a t ω : ℝ) + 1 else (countAt b t ω : ℝ) + 1) -
        ((countAt a t ω : ℝ) + (countAt b t ω : ℝ)) * Real.log (1 / 2) := rfl

private lemma nime1v1Zab_eq_twoSampleStat {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    nime1v1Zab a b t ω = twoSampleStat (countAt a t ω) (countAt b t ω) := rfl

/-- Factorial formula for the pairwise 1v1 GLR statistic `nime1v1Zab`. -/
theorem nime1v1Zab_eq_factorial {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    nime1v1Zab a b t ω =
      Real.log (((countAt a t ω)! : ℝ) * ((countAt b t ω)! : ℝ) /
          (((countAt a t ω + countAt b t ω + 1)! : ℕ) : ℝ)) -
        ((countAt a t ω : ℝ) + (countAt b t ω : ℝ)) * Real.log (1 / 2) := by
  rw [nime1v1Zab_def, multinomialBeta_two_nat_add_one]

@[simp] theorem nime1v1Zab_zero {K : ℕ} (a b : Fin K) (ω : ℕ → Fin K) :
    nime1v1Zab a b 0 ω = 0 := by simp [nime1v1Zab_eq_factorial]

/-- NI-ME-1v1 stopping statistic `Z̃(t) = Z̃_{â_t, b̂_t}(t)`. -/
noncomputable def nime1v1Z {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) : ℝ :=
  nime1v1Zab (empMode t ω) (empRunnerUp hK t ω) t ω

theorem nime1v1Z_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) :
    nime1v1Z hK t ω = nime1v1Zab (empMode t ω) (empRunnerUp hK t ω) t ω := rfl

@[simp] theorem nime1v1Z_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ω : ℕ → Fin K) :
    nime1v1Z hK 0 ω = 0 := by simp [nime1v1Z_def]

/-- For every community `b ≠ â_t`, `Z̃(t) ≤ Z̃_{â_t, b}(t)`. -/
theorem nime1v1Z_le_of_ne {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K)
    {b : Fin K} (hb : b ≠ empMode t ω) : nime1v1Z hK t ω ≤ nime1v1Zab (empMode t ω) b t ω := by
  set a := empMode t ω; set r := empRunnerUp hK t ω
  rw [nime1v1Z_def, nime1v1Zab_eq_twoSampleStat a r t ω, nime1v1Zab_eq_twoSampleStat a b t ω,
    twoSampleStat_eq_log_pairRatio, twoSampleStat_eq_log_pairRatio]
  exact Real.log_le_log (pairRatio_pos _ _)
    (pairRatio_antitone_right (empRunnerUp_spec hK t ω hb) (empRunnerUp_le_empMode hK t ω))

/-- Infimum characterization `Z̃(t) = inf_{b ≠ â_t} Z̃_{â_t, b}(t)`. -/
theorem nime1v1Z_eq_iInf {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) :
    nime1v1Z hK t ω =
      ⨅ b : {b : Fin K // b ≠ empMode t ω}, nime1v1Zab (empMode t ω) b.1 t ω := by
  set a := empMode t ω; set r := empRunnerUp hK t ω; have hr : r ≠ a := empRunnerUp_ne hK t ω
  have : Nonempty {b : Fin K // b ≠ a} := ⟨⟨r, hr⟩⟩
  refine le_antisymm (le_ciInf fun b ↦ nime1v1Z_le_of_ne hK t ω b.2) ?_
  rw [nime1v1Z_def]
  exact ciInf_le (f := fun b : {b : Fin K // b ≠ a} ↦ nime1v1Zab a b.1 t ω)
    (Finite.bddBelow_range _) ⟨r, hr⟩

private def prefixProj {K : ℕ} (t : ℕ) (ω : ℕ → Fin K) : Fin t → Fin K := fun s ↦ ω s.1

private def extendPrefix {K : ℕ} [NeZero K] (t : ℕ) (x : Fin t → Fin K) : ℕ → Fin K :=
  fun s ↦ if hs : s < t then x ⟨s, hs⟩ else 0

private lemma countAt_fun_eq_of_prefix_eq {K : ℕ} {t : ℕ} {ω ω' : ℕ → Fin K}
    (h : ∀ s < t, ω s = ω' s) : (fun i ↦ countAt i t ω) = (fun i ↦ countAt i t ω') := by
  ext i; simp only [countAt_def]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  exact fun hs ↦ by rw [h s hs]

private lemma empMode_eq_of_prefix_eq {K : ℕ} [NeZero K] {t : ℕ} {ω ω' : ℕ → Fin K}
    (h : ∀ s < t, ω s = ω' s) : empMode t ω = empMode t ω' := by
  change finMaxOn (fun i ↦ countAt i t ω) Finset.univ Finset.univ_nonempty =
    finMaxOn (fun i ↦ countAt i t ω') Finset.univ Finset.univ_nonempty
  rw [countAt_fun_eq_of_prefix_eq h]

private lemma nime1v1Z_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {t : ℕ}
    {ω ω' : ℕ → Fin K} (h : ∀ s < t, ω s = ω' s) : nime1v1Z hK t ω = nime1v1Z hK t ω' := by
  have hc := countAt_fun_eq_of_prefix_eq h; have hm := empMode_eq_of_prefix_eq h
  have hr : empRunnerUp hK t ω = empRunnerUp hK t ω' := by
    change finMaxOn (fun i ↦ countAt i t ω) (Finset.univ.erase (empMode t ω)) _ =
      finMaxOn (fun i ↦ countAt i t ω') (Finset.univ.erase (empMode t ω')) _
    simp_rw [hc, hm]
  simp only [nime1v1Z_def, nime1v1Zab_def, hm, hr, congrFun hc]

private lemma measurable_prefixProj {K : ℕ} (t : ℕ) :
    Measurable[sampleFiltration K t] (prefixProj t) := by
  rw [@measurable_pi_iff _ _ _ (sampleFiltration K t), sampleFiltration_def]
  exact fun s ↦ ProbabilityTheory.measurable_prefixFiltration_of_lt _ _ s.2

private lemma measurable_of_prefix_eq {K : ℕ} [NeZero K] {β : Type*} [MeasurableSpace β]
    {t : ℕ} {g : (ℕ → Fin K) → β} (hg : ∀ ω ω', (∀ s < t, ω s = ω' s) → g ω = g ω') :
    Measurable[sampleFiltration K t] g := by
  rw [show g = (fun x : Fin t → Fin K ↦ g (extendPrefix t x)) ∘ prefixProj t from funext fun ω ↦
    hg ω (extendPrefix t (prefixProj t ω)) fun s hs ↦ by simp [extendPrefix, hs, prefixProj]]
  exact (measurable_of_countable _).comp (measurable_prefixProj t)

/-- NI-ME-1v1 stopping time `τ̃_δ = inf {t ≥ 1 : Z̃(t) > β(t, δ)}`. -/
noncomputable def nime1v1Stop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    (ℕ → Fin K) → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun t ω ↦ nime1v1Z hK t ω) (Set.Ioi (nimeBeta K δ)) 1

theorem nime1v1Stop_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) : nime1v1Stop hK δ =
    MeasureTheory.hittingAfter (fun t ω ↦ nime1v1Z hK t ω) (Set.Ioi (nimeBeta K δ)) 1 := rfl

theorem one_le_nime1v1Stop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (ω : ℕ → Fin K) :
    (1 : WithTop ℕ) ≤ nime1v1Stop hK δ ω := MeasureTheory.le_hittingAfter ω

private lemma nime1v1Stop_untopA_eq {K : ℕ} [NeZero K] {hK : 2 ≤ K} {δ : ℝ} {t : ℕ}
    {ω : ℕ → Fin K} (ht : nime1v1Stop hK δ ω = t) : (nime1v1Stop hK δ ω).untopA = t := by
  rw [WithTop.untopA_eq_untop (by simp [ht]), WithTop.untop_eq_iff]; exact ht

/-- At a finite stopping time `τ̃_δ = t`, the NI-ME-1v1 statistic exceeds `β(t, δ)`. -/
theorem nime1v1Z_gt_nimeBeta_of_nime1v1Stop_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ} {t : ℕ}
    {ω : ℕ → Fin K} (ht : nime1v1Stop hK δ ω = t) : nimeBeta K δ < nime1v1Z hK t ω := by
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top (u := fun t ω ↦ nime1v1Z hK t ω)
    (s := Set.Ioi (nimeBeta K δ)) (n := 1) (by simp [ht] : nime1v1Stop hK δ ω ≠ ⊤)
  change nimeBeta K δ < nime1v1Z hK (nime1v1Stop hK δ ω).untopA ω at hmem
  rwa [nime1v1Stop_untopA_eq ht] at hmem

/-- `nime1v1Stop hK δ` is a stopping time with respect to `sampleFiltration K`. -/
theorem isStoppingTime_nime1v1Stop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    IsStoppingTime (sampleFiltration K) (nime1v1Stop hK δ) :=
  MeasureTheory.Adapted.isStoppingTime_hittingAfter
    (fun _ ↦ measurable_of_prefix_eq fun _ _ h ↦ nime1v1Z_eq_of_prefix_eq hK h) measurableSet_Ioi

/-- NI-ME-1v1 stopped estimator `â_{τ̃_δ} = empMode (nime1v1Stop hK δ ω).untopA ω`. -/
noncomputable def nime1v1Est {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (ω : ℕ → Fin K) : Fin K :=
  MeasureTheory.stoppedValue empMode (nime1v1Stop hK δ) ω

theorem nime1v1Est_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (ω : ℕ → Fin K) :
    nime1v1Est hK δ ω = MeasureTheory.stoppedValue empMode (nime1v1Stop hK δ) ω := rfl

theorem nime1v1Est_eq_empMode_of_nime1v1Stop_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ}
    {t : ℕ} {ω : ℕ → Fin K} (ht : nime1v1Stop hK δ ω = t) :
    nime1v1Est hK δ ω = empMode t ω := by
  rw [nime1v1Est_def, MeasureTheory.stoppedValue, nime1v1Stop_untopA_eq ht]

/-- `nime1v1Est hK δ` is measurable wrt the stopped σ-algebra of `nime1v1Stop hK δ`. -/
theorem measurable_nime1v1Est {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    Measurable[(isStoppingTime_nime1v1Stop hK δ).measurableSpace] (nime1v1Est hK δ) := by
  have hτ := isStoppingTime_nime1v1Stop hK δ
  have hmode : ∀ t, Measurable[sampleFiltration K t] (empMode t) :=
    fun t ↦ measurable_of_prefix_eq fun _ _ h ↦ empMode_eq_of_prefix_eq h
  intro s _; rw [hτ.measurableSet]
  have hle : ∀ i : ℕ, MeasurableSet[sampleFiltration K i]
      (nime1v1Est hK δ ⁻¹' s ∩ {ω | nime1v1Stop hK δ ω ≤ i}) := fun i ↦ by
    rw [show nime1v1Est hK δ ⁻¹' s ∩ {ω | nime1v1Stop hK δ ω ≤ i} =
        ⋃ t ≤ i, empMode t ⁻¹' s ∩ {ω | nime1v1Stop hK δ ω = t} by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        exists_prop]
      refine ⟨fun ⟨hs, hle⟩ ↦ ?_, fun ⟨t, hti, hs, ht⟩ ↦
        ⟨by rwa [nime1v1Est_eq_empMode_of_nime1v1Stop_eq hK ht], ht ▸ Nat.cast_le.mpr hti⟩⟩
      lift nime1v1Stop hK δ ω to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top i) hle with t ht
      exact ⟨t, by simpa using hle,
        by rwa [← nime1v1Est_eq_empMode_of_nime1v1Stop_eq hK ht.symm], by simp⟩]
    exact MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun hti ↦ (sampleFiltration K).mono
      hti _ (((hmode t) MeasurableSet.of_discrete).inter (hτ.measurableSet_eq t))
  refine ⟨?_, hle⟩
  let n0 : ℕ := (⊤ : WithTop ℕ).untopA
  rw [show nime1v1Est hK δ ⁻¹' s = (⋃ i : ℕ, nime1v1Est hK δ ⁻¹' s ∩
      {ω | nime1v1Stop hK δ ω ≤ i}) ∪ (empMode n0 ⁻¹' s ∩ {ω | nime1v1Stop hK δ ω = ⊤}) by
    ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, nime1v1Est_def, MeasureTheory.stoppedValue]
    refine ⟨fun hs ↦ ?_, fun h ↦ h.elim (fun ⟨_, hs, _⟩ ↦ hs)
      (fun ⟨hs, ht⟩ ↦ by simpa [ht, n0] using hs)⟩
    by_cases htop : nime1v1Stop hK δ ω = ⊤
    · exact Or.inr ⟨by simpa [htop, n0] using hs, htop⟩
    · lift nime1v1Stop hK δ ω to ℕ using htop with t ht; exact Or.inl ⟨t, hs, by simp⟩]
  exact (MeasurableSet.iUnion fun i ↦ le_iSup (sampleFiltration K) i _ (hle i)).union
    ((le_iSup (sampleFiltration K) n0 _ ((hmode n0) MeasurableSet.of_discrete)).inter
      hτ.measurableSet_eq_top')

/-- Complete NI-ME-1v1 sequential mode-estimation algorithm packaged as an `IdentitylessAlg K`. -/
noncomputable def nime1v1Alg {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) : IdentitylessAlg K where
  stop := nime1v1Stop hK δ; isStoppingTime := isStoppingTime_nime1v1Stop hK δ
  est := nime1v1Est hK δ; est_measurable := measurable_nime1v1Est hK δ

@[simp] theorem nime1v1Alg_stop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    (nime1v1Alg hK δ).stop = nime1v1Stop hK δ := rfl

@[simp] theorem nime1v1Alg_est {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    (nime1v1Alg hK δ).est = nime1v1Est hK δ := rfl

/-! ### Finite-horizon 2-community reduction and `δ`-PC soundness -/

private lemma measure_of_prefix_decomp {K : ℕ} [NeZero K] (μ : Measure (ℕ → Fin K)) {t : ℕ}
    {A : Set (ℕ → Fin K)} (hA : MeasurableSet[sampleFiltration K t] A)
    [DecidablePred fun x : Fin t → Fin K ↦ extendPrefix t x ∈ A] :
    μ A = ∑ x ∈ Finset.univ.filter (fun x : Fin t → Fin K ↦ extendPrefix t x ∈ A),
      μ {ω | prefixProj t ω = x} := by
  have hle : sampleFiltration K t ≤ MeasurableSpace.comap (prefixProj t) inferInstance := by
    rw [sampleFiltration_apply]; refine iSup₂_le fun k hk ↦ ?_
    rw [show (fun ω : ℕ → Fin K ↦ ω k) = (fun x : Fin t → Fin K ↦ x ⟨k, hk⟩) ∘ prefixProj t from
      rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
  obtain ⟨S, -, rfl⟩ := hle A hA
  have hdecomp : (prefixProj t ⁻¹' S : Set (ℕ → Fin K)) = ⋃ x ∈ Finset.univ.filter
      (fun x : Fin t → Fin K ↦ extendPrefix t x ∈ prefixProj t ⁻¹' S),
      {ω | prefixProj t ω = x} := by
    ext ω; simp [show prefixProj t (extendPrefix t (prefixProj t ω)) = prefixProj t ω by
      ext s; simp [prefixProj, extendPrefix, s.2]]
  conv_lhs => rw [hdecomp]
  exact measure_biUnion_finset
    (fun _ _ _ _ hxy ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.symm.trans h2)) fun x _ ↦
    ((measurable_prefixProj t).mono ((sampleFiltration K).le t) le_rfl) (MeasurableSet.singleton x)

private def boolCount {k : ℕ} (u : Bool) (z : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ z j = u).card

private def restrictPrefix {m : ℕ} (k : ℕ) (hk : k ≤ m) (y : Fin m → Bool) : Fin k → Bool :=
  fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hk⟩

private def isHitPrefix (β : ℝ) {k : ℕ} (z : Fin k → Bool) : Prop :=
  boolCount false z ≤ boolCount true z ∧ β < twoSampleStat (boolCount true z) (boolCount false z)

private def isMinHitPrefix (β : ℝ) {k : ℕ} (z : Fin k → Bool) : Prop :=
  isHitPrefix β z ∧ ∀ k' (hk' : k' < k), ¬ isHitPrefix β (restrictPrefix k' hk'.le z)

private def probBool {m : ℕ} (q : ℝ) (y : Fin m → Bool) : ℝ :=
  ∏ j : Fin m, if y j then q else 1 - q

private lemma probBool_nonneg {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : Fin m → Bool) :
    0 ≤ probBool q y :=
  Finset.prod_nonneg fun j _ ↦ by split_ifs <;> linarith

private lemma probBool_eq_pow {k : ℕ} (q : ℝ) (z : Fin k → Bool) :
    probBool q z = q ^ boolCount true z * (1 - q) ^ boolCount false z := by
  classical
  rw [probBool, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ z j = true)]
  have hT : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ z j = true),
      if z j then q else 1 - q) = q ^ boolCount true z :=
    (Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]).trans
      (Finset.prod_const _)
  have hF : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬z j = true),
      if z j then q else 1 - q) = (1 - q) ^ boolCount false z := by
    rw [show Finset.univ.filter (fun j : Fin k ↦ ¬z j = true) =
        Finset.univ.filter (fun j : Fin k ↦ z j = false) by ext j; simp]
    exact (Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]).trans
      (Finset.prod_const _)
  rw [hT, hF]

private lemma probBool_cyl_sum_aux (k : ℕ) (z : Fin k → Bool) (q : ℝ) :
    ∀ (r m : ℕ) (hk : k ≤ m), m = k + r →
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool ↦ restrictPrefix k hk y = z),
        probBool q y = q ^ boolCount true z * (1 - q) ^ boolCount false z
  | 0, m, hk, hm => by
    let z' : Fin m → Bool := fun j ↦ z ⟨j.1, by omega⟩
    have hu : (Finset.univ.filter fun y : Fin m → Bool ↦ restrictPrefix k hk y = z) = {z'} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hy ↦ funext fun j ↦ congrFun hy ⟨j.1, by omega⟩, fun hy ↦ by subst hy; ext j; rfl⟩
    have hcb : ∀ u, boolCount u z' = boolCount u z := fun u ↦ Finset.card_bij
      (fun j _ ↦ (⟨j.1, by omega⟩ : Fin k))
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [z'] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [z'] using (Finset.mem_filter.mp hj).2⟩, rfl⟩)
    rw [hu, Finset.sum_singleton, probBool_eq_pow, hcb true, hcb false]
  | r + 1, m, hk, hm => by
    classical
    revert hk; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨k + r, hm⟩; intro hk
    have hk' : k ≤ m' := by omega
    rw [Finset.sum_filter, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m' + 1) ↦ Bool)),
      Fintype.sum_prod_type]
    have hstep : ∀ (u : Bool) (y : Fin m' → Bool),
        (if restrictPrefix k hk ((Fin.snocEquiv (fun _ : Fin (m' + 1) ↦ Bool)) (u, y)) = z then
          probBool q ((Fin.snocEquiv (fun _ : Fin (m' + 1) ↦ Bool)) (u, y)) else 0) =
          (if u then q else 1 - q) *
            (if restrictPrefix k hk' y = z then probBool q y else 0) := by
      intro u y
      have hres : restrictPrefix k hk ((Fin.snocEquiv (fun _ : Fin (m' + 1) ↦ Bool)) (u, y)) =
          restrictPrefix k hk' y := by
        ext j; dsimp only [restrictPrefix]; rw [Fin.snocEquiv_apply]
        exact Fin.snoc_castSucc (α := fun _ ↦ Bool) u y ⟨j.1, lt_of_lt_of_le j.2 hk'⟩
      have hpr : probBool q ((Fin.snocEquiv (fun _ : Fin (m' + 1) ↦ Bool)) (u, y)) =
          (if u then q else 1 - q) * probBool q y := by
        rw [Fin.snocEquiv_apply, probBool, probBool, Fin.prod_univ_castSucc, Fin.snoc_last,
          mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.snoc_castSucc]
      rw [hres, hpr]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ hstep u y]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [show (∑ u : Bool, if u then q else 1 - q) = 1 by simp, one_mul]
    have hih := probBool_cyl_sum_aux k z q r m' hk' (by omega)
    rwa [Finset.sum_filter] at hih

private lemma probBool_cyl_sum {m k : ℕ} (hk : k ≤ m) (z : Fin k → Bool) (q : ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool ↦ restrictPrefix k hk y = z),
      probBool q y = q ^ boolCount true z * (1 - q) ^ boolCount false z :=
  let ⟨r, hm⟩ := Nat.exists_eq_add_of_le hk; probBool_cyl_sum_aux k z q r m hk hm

private lemma probBool_sum_eq_one {m : ℕ} (q : ℝ) : ∑ y : Fin m → Bool, probBool q y = 1 := by
  have h := probBool_cyl_sum (Nat.zero_le m) Fin.elim0 q
  rwa [show (Finset.univ.filter fun y : Fin m → Bool ↦
      restrictPrefix 0 (Nat.zero_le m) y = Fin.elim0) = Finset.univ by
      ext y; simp [Subsingleton.elim _ Fin.elim0],
    show boolCount true (Fin.elim0 : Fin 0 → Bool) = 0 by simp [boolCount],
    show boolCount false (Fin.elim0 : Fin 0 → Bool) = 0 by simp [boolCount],
    pow_zero, pow_zero, mul_one] at h

private lemma integral_twoBool_dirichletUniform (a b : ℕ) :
    ∫ u : EuclideanSpace ℝ (Fin 2), u 0 ^ a * (1 - u 0) ^ b ∂dirichletUniformPrior 2 =
      multinomialBeta (fun i : Fin 2 ↦ if i = 0 then (a : ℝ) + 1 else (b : ℝ) + 1) := by
  have hae : (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 ^ a * (1 - u 0) ^ b) =ᵐ[
      dirichletUniformPrior 2]
      fun u : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, u i ^ (if i = 0 then a else b) := by
    rw [dirichletUniformPrior_def 2]
    filter_upwards [TauCeti.Probability.ae_sum_eq_one_dirichletMeasure] with u hu
    rw [Fin.sum_univ_two] at hu
    rw [Fin.prod_univ_two, ite_eq_left rfl, ite_eq_right (by decide),
      show 1 - u 0 = u 1 by linarith]
  rw [integral_congr_ae hae, dirichletUniformPrior_def,
    TauCeti.Probability.integral_prod_pow_dirichletMeasure (fun _ ↦ zero_lt_one),
    multinomialBeta_two_nat_add_one]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, ite_true, Fin.isValue, Fin.reduceEq, ite_false,
    Real.Gamma_one, div_one]
  rw [show (1 : ℝ) + (1 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num,
    show (1 : ℝ) + (a : ℝ) = (a : ℝ) + 1 by ring, show (1 : ℝ) + (b : ℝ) = (b : ℝ) + 1 by ring,
    show ((1 : ℕ) : ℝ) + 1 + ((a : ℝ) + (b : ℝ)) = ((a + b + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  simp_rw [Real.Gamma_nat_eq_factorial]; norm_num; ring

private lemma half_pow_lt_of_twoSampleStat {K : ℕ} (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    {a b : ℕ} (hstat : nimeBeta K δ < twoSampleStat a b) :
    (1 / 2 : ℝ) ^ (a + b) < (δ / ((K : ℝ) - 1)) *
      multinomialBeta (fun i : Fin 2 ↦ if i = 0 then (a : ℝ) + 1 else (b : ℝ) + 1) := by
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hbeta : 0 < multinomialBeta (fun i : Fin 2 ↦ if i = 0 then (a : ℝ) + 1 else (b : ℝ) + 1) :=
    multinomialBeta_pos fun i ↦ by split_ifs <;> positivity
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (a + b) := by positivity
  have hexp : ((K : ℝ) - 1) / δ <
      multinomialBeta (fun i : Fin 2 ↦ if i = 0 then (a : ℝ) + 1 else (b : ℝ) + 1) /
        (1 / 2 : ℝ) ^ (a + b) := by
    rw [← exp_nimeBeta hK hδ, ← Real.exp_log (div_pos hbeta hhalf_pos)]
    refine Real.exp_lt_exp.mpr (hstat.trans_eq ?_)
    rw [twoSampleStat, Real.log_div hbeta.ne' hhalf_pos.ne', Real.log_pow, Nat.cast_add]
  have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hhalf_pos).mp hexp) (div_pos hδ hKm1)
  rwa [← mul_assoc, div_mul_div_comm, mul_comm δ _, div_self (mul_ne_zero hKm1.ne' hδ.ne'),
    one_mul] at h1

private lemma bool_hitting_sum_le {K : ℕ} (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) {q : ℝ}
    (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2) {m : ℕ} (hit : Finset (Fin m → Bool))
    (hhit : ∀ y ∈ hit, ∃ k, ∃ hk : k ≤ m, isHitPrefix (nimeBeta K δ) (restrictPrefix k hk y)) :
    ∑ y ∈ hit, probBool q y ≤ δ / ((K : ℝ) - 1) := by
  classical
  let cyl (k : ℕ) (hk : k ≤ m) (z : Fin k → Bool) : Finset (Fin m → Bool) :=
    Finset.univ.filter fun y : Fin m → Bool ↦ restrictPrefix k hk y = z
  let P : Finset (Σ k : Fin (m + 1), Fin k.1 → Bool) :=
    Finset.univ.filter fun p ↦ isMinHitPrefix (nimeBeta K δ) p.2
  have hcover : ∀ y ∈ hit, ∃ p ∈ P, y ∈ cyl p.1.1 (Nat.lt_succ_iff.mp p.1.2) p.2 := by
    intro y hy; obtain ⟨k0, hk0, hhit0⟩ := hhit y hy
    let ks := (Finset.range (m + 1)).filter fun k ↦
      ∃ hk : k ≤ m, isHitPrefix (nimeBeta K δ) (restrictPrefix k hk y)
    have hks_ne : ks.Nonempty := ⟨k0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk0), hk0, hhit0⟩⟩
    obtain ⟨hk, hhit_k⟩ := (Finset.mem_filter.mp (Finset.min'_mem ks hks_ne)).2
    refine ⟨⟨⟨ks.min' hks_ne, Nat.lt_succ_of_le hk⟩, restrictPrefix _ hk y⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit_k, fun k' hk' hhit' ↦
        Nat.not_lt_of_ge (Finset.min'_le ks k' (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hk'.le.trans hk, hhit'⟩)) hk'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hdisj : Set.Pairwise (P : Set (Σ k : Fin (m + 1), Fin k.1 → Bool)) fun p₁ p₂ ↦
      Disjoint (cyl p₁.1.1 (Nat.lt_succ_iff.mp p₁.1.2) p₁.2)
        (cyl p₂.1.1 (Nat.lt_succ_iff.mp p₂.1.2) p₂.2) := by
    intro p₁ hp₁ p₂ hp₂ hne; rw [Finset.disjoint_left]; intro y hy₁ hy₂
    have hz1 := (Finset.mem_filter.mp hy₁).2; have hz2 := (Finset.mem_filter.mp hy₂).2
    have hm1 := (Finset.mem_filter.mp hp₁).2; have hm2 := (Finset.mem_filter.mp hp₂).2
    rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | heq | hgt
    · exact hm2.2 p₁.1.1 hlt (by rw [← hz2]; exact hz1.symm ▸ hm1.1)
    · apply hne; cases p₁; cases p₂; simp only at heq
      obtain rfl : _ = _ := Fin.ext heq; congr 1; exact hz1.symm.trans hz2
    · exact hm1.2 p₂.1.1 hgt (by rw [← hz1]; exact hz2.symm ▸ hm2.1)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hp_bound : ∀ p ∈ P, ∑ y ∈ cyl p.1.1 (Nat.lt_succ_iff.mp p.1.2) p.2, probBool q y ≤
      (δ / ((K : ℝ) - 1)) * ∫ u : EuclideanSpace ℝ (Fin 2),
        (∑ y ∈ cyl p.1.1 (Nat.lt_succ_iff.mp p.1.2) p.2, probBool (u 0) y)
        ∂dirichletUniformPrior 2 := by
    intro p hp; obtain ⟨⟨hba, hstat⟩, _⟩ := (Finset.mem_filter.mp hp).2
    set a := boolCount true p.2; set b := boolCount false p.2; rw [probBool_cyl_sum]
    have hqpow : q ^ a * (1 - q) ^ b ≤ (1 / 2 : ℝ) ^ (a + b) := by
      have hprod : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
      calc q ^ a * (1 - q) ^ b = (q * (1 - q)) ^ b * q ^ (a - b) := by
            nth_rw 1 [(Nat.add_sub_cancel' hba).symm]; rw [pow_add, mul_pow]; ring
        _ ≤ (1 / 4 : ℝ) ^ b * (1 / 2 : ℝ) ^ (a - b) := mul_le_mul (pow_le_pow_left₀
            (mul_nonneg hq0 (by linarith)) hprod _) (pow_le_pow_left₀ hq0 hqhalf _)
            (pow_nonneg hq0 _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (a + b) := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add,
              Nat.add_comm (2 * b), show a - b + 2 * b = a + b by omega]
    simp_rw [cyl, probBool_cyl_sum]; rw [integral_twoBool_dirichletUniform]
    exact hqpow.trans (half_pow_lt_of_twoSampleStat hK hδ hstat).le
  have hint_all : ∀ p ∈ P, Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      ∑ y ∈ cyl p.1.1 (Nat.lt_succ_iff.mp p.1.2) p.2, probBool (u 0) y)
      (dirichletUniformPrior 2) := fun p _ ↦ by
    dsimp only [cyl]; simp_rw [probBool_cyl_sum]
    refine Integrable.of_mem_Icc 0 1 (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ)
      0).measurable.pow_const _).mul ((measurable_const.sub (PiLp.continuous_apply 2
      (fun _ : Fin 2 ↦ ℝ) 0).measurable).pow_const _)).aemeasurable ?_
    rw [dirichletUniformPrior_def 2]
    filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure] with u ⟨s, hs⟩
    have hu : u 0 = s.weights 0 := (congrFun hs 0).symm
    have hu0 : 0 ≤ u 0 := hu ▸ s.weights_nonneg 0
    have hu1 : 0 ≤ 1 - u 0 := by linarith [hu ▸ s.weights_apply_le_one 0]
    exact ⟨mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _), (mul_le_mul (pow_le_one₀ hu0
      (by linarith)) (pow_le_one₀ hu1 (by linarith)) (pow_nonneg hu1 _) zero_le_one).trans_eq
      (one_mul 1)⟩
  have hae_sum_le : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ∑ p ∈ P, ∑ y ∈ cyl p.1.1 (Nat.lt_succ_iff.mp p.1.2) p.2, probBool (u 0) y)
      ≤ᵐ[dirichletUniformPrior 2] fun _ ↦ (1 : ℝ) := by
    rw [dirichletUniformPrior_def 2]
    filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure] with u ⟨s, hs⟩
    have hu : u 0 = s.weights 0 := (congrFun hs 0).symm; rw [← Finset.sum_biUnion hdisj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦
      probBool_nonneg (hu ▸ s.weights_nonneg 0) (hu ▸ s.weights_apply_le_one 0) y).trans_eq
      (probBool_sum_eq_one (u 0))
  calc ∑ y ∈ hit, probBool q y
      ≤ ∑ p ∈ P, ∑ y ∈ cyl p.1.1 (Nat.lt_succ_iff.mp p.1.2) p.2, probBool q y := by
        rw [← Finset.sum_biUnion hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦
          let ⟨p, hp, hyp⟩ := hcover y hy; Finset.mem_biUnion.mpr ⟨p, hp, hyp⟩)
          fun y _ _ ↦ probBool_nonneg hq0 (hqhalf.trans (by norm_num)) y
    _ ≤ ∑ p ∈ P, (δ / ((K : ℝ) - 1)) * ∫ u, (∑ y ∈ cyl p.1.1 _ p.2, probBool (u 0) y)
          ∂dirichletUniformPrior 2 := Finset.sum_le_sum hp_bound
    _ = (δ / ((K : ℝ) - 1)) * ∫ u, (∑ p ∈ P, ∑ y ∈ cyl p.1.1 _ p.2, probBool (u 0) y)
          ∂dirichletUniformPrior 2 := by rw [← Finset.mul_sum, ← integral_finsetSum P hint_all]
    _ ≤ (δ / ((K : ℝ) - 1)) * ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂dirichletUniformPrior 2 :=
        mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_finsetSum P hint_all)
          (integrable_const 1) hae_sum_le) (div_nonneg hδ.le hKm1.le)
    _ = δ / ((K : ℝ) - 1) := by simp

private lemma filter_lt_eq_val_lt {m T : ℕ} {I : Finset (Fin T)} (e : Fin m ≃o I) (t : ℕ)
    (j : Fin m) :
    (e j).1.1 < t ↔ j.1 < (Finset.univ.filter fun j' : Fin m ↦ (e j').1.1 < t).card := by
  classical
  set F := Finset.univ.filter fun j' : Fin m ↦ (e j').1.1 < t
  have hdown : ∀ {j₁ j₂ : Fin m}, j₁ ≤ j₂ → j₂ ∈ F → j₁ ∈ F := fun hle hj₂ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_of_le_of_lt (Fin.val_le_of_le (e.monotone hle)) (Finset.mem_filter.mp hj₂).2⟩
  refine ⟨fun hj ↦ ?_, fun hj ↦ by_contra fun hnot ↦ ?_⟩
  · have hcard := (Fin.card_Iic j).symm.trans_le (Finset.card_le_card fun _ h ↦
      hdown (Finset.mem_Iic.mp h) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)); omega
  · have hcard := (Finset.card_le_card (s := F) (t := Finset.Iio j) fun j' hj' ↦
      Finset.mem_Iio.mpr (by_contra fun hge ↦
        hnot (Finset.mem_filter.mp (hdown (not_lt.mp hge) hj')).2)).trans_eq (Fin.card_Iio j)
    omega

private lemma countAt_eq_boolCount {K T : ℕ} [NeZero K] {b a : Fin K} (hba : b ≠ a)
    (x : Fin T → Fin K) {I : Finset (Fin T)} (hI : ∀ s : Fin T, s ∈ I ↔ x s = b ∨ x s = a)
    (e : Fin I.card ≃o I) {t : ℕ} (ht : t ≤ T) (u : Bool) :
    let y : Fin I.card → Bool := fun j ↦ decide (x (e j).1 = b)
    let k := (Finset.univ.filter fun j : Fin I.card ↦ (e j).1.1 < t).card
    let hk : k ≤ I.card := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin I.card)
    countAt (if u then b else a) t (extendPrefix T x) = boolCount u (restrictPrefix k hk y) := by
  classical
  dsimp only; set y : Fin I.card → Bool := fun j ↦ decide (x (e j).1 = b)
  set k := (Finset.univ.filter fun j : Fin I.card ↦ (e j).1.1 < t).card
  have hk : k ≤ I.card := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin I.card)
  rw [countAt_def, boolCount]
  refine Finset.card_bij (fun s hs ↦
      ⟨(e.symm ⟨⟨s, (Finset.mem_range.mp (Finset.mem_filter.mp hs).1).trans_le ht⟩,
        (hI _).mpr (by
          have hx := (Finset.mem_filter.mp hs).2
          simp only [extendPrefix, (Finset.mem_range.mp (Finset.mem_filter.mp hs).1).trans_le ht,
            ↓reduceDIte] at hx; cases u <;> simp_all)⟩).1,
        (filter_lt_eq_val_lt e t _).mp (by
          have hs_lt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
          change (e (e.symm _)).1.1 < t; rw [e.apply_symm_apply]; exact hs_lt)⟩)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun j hj ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hx := (Finset.mem_filter.mp hs).2
    simp only [extendPrefix, (Finset.mem_range.mp (Finset.mem_filter.mp hs).1).trans_le ht,
      ↓reduceDIte] at hx
    simp only [restrictPrefix, y, e.apply_symm_apply]; cases u <;> simp_all [hba.symm]
  · exact (by simpa only [e.apply_symm_apply] using
      congrArg (fun j : Fin I.card ↦ (e j).1.1) (Fin.ext (Fin.mk.inj h)) : s₁ = s₂)
  · have hju := (Finset.mem_filter.mp hj).2
    change y ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = u at hju
    let j0 : Fin I.card := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    have hs_lt : (e j0).1.1 < t := (filter_lt_eq_val_lt e t j0).mpr j.2
    have hmem : x (e j0).1 = b ∨ x (e j0).1 = a := (hI _).mp (e j0).2
    have hx_eq : extendPrefix T x (e j0).1.1 = if u then b else a := by
      simp only [extendPrefix, (e j0).1.2, ↓reduceDIte]
      cases u <;> [exact hmem.resolve_left (by simpa [y, j0] using hju); simpa [y, j0] using hju]
    refine ⟨(e j0).1.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, hx_eq⟩, ?_⟩
    ext; simp [j0, show (⟨⟨(e j0).1.1, hs_lt.trans_le ht⟩, _⟩ : I) = e j0 by ext; rfl]

private lemma prefix_support_fiber_bound {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    (d : CommunityPartition K) {b : Fin K} (hbd : b ≠ d.mode) {T : ℕ}
    (S_T : Finset (Fin T → Fin K))
    (hS : ∀ x ∈ S_T, ∃ t ∈ Finset.range (T + 1),
      nime1v1Stop hK δ (extendPrefix T x) = t ∧ nime1v1Est hK δ (extendPrefix T x) = b)
    (I : Finset (Fin T)) :
    ∑ x ∈ S_T with (Finset.univ.filter fun s : Fin T ↦ x s = b ∨ x s = d.mode) = I,
        ∏ s : Fin T, d.prob (x s) ≤ (δ / ((K : ℝ) - 1)) *
      ((d.prob b + d.prob d.mode) ^ I.card * (1 - (d.prob b + d.prob d.mode)) ^ (T - I.card)) := by
  classical
  let p_sum : ℝ := d.prob b + d.prob d.mode; let q : ℝ := d.prob b / p_sum
  have hp_sum_pos : 0 < p_sum := add_pos (d.prob_pos b) (d.prob_pos d.mode)
  have hq0 : 0 ≤ q := div_nonneg (d.prob_pos b).le hp_sum_pos.le
  have hqhalf : q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp_sum_pos two_pos]; linarith [d.prob_lt_prob_mode hbd]
  let RestC := {c : Fin K // c ≠ b ∧ c ≠ d.mode}
  have hRestC_sum : ∑ c : RestC, d.prob c.1 = 1 - p_sum := by
    rw [← Finset.sum_subtype (Finset.univ \ {b, d.mode}) (fun _ ↦ by simp) d.prob]
    have hsplit : ∑ i : Fin K, d.prob i =
        d.prob b + d.prob d.mode + ∑ i ∈ Finset.univ \ {b, d.mode}, d.prob i := by
      rw [← Finset.add_sum_erase Finset.univ d.prob (Finset.mem_univ b), ← Finset.add_sum_erase
        (Finset.univ.erase b) d.prob (Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_univ d.mode⟩),
        show (Finset.univ.erase b).erase d.mode = Finset.univ \ {b, d.mode} by
          ext i; simp [and_comm]]; ring
    linarith [d.sum_prob]
  have hp_sum_le : p_sum ≤ 1 := by
    have hnn : 0 ≤ ∑ c : RestC, d.prob c.1 := Finset.sum_nonneg fun c _ ↦ (d.prob_pos c.1).le
    linarith
  let m := I.card; let e : Fin m ≃o I := I.orderIsoOfFin rfl
  let hitBool : Finset (Fin m → Bool) := Finset.univ.filter fun y ↦
    ∃ k, ∃ hk : k ≤ m, isHitPrefix (nimeBeta K δ) (restrictPrefix k hk y)
  let fromPair : (Fin m → Bool) × (↥(Finset.univ \ I) → RestC) → (Fin T → Fin K) :=
    fun ⟨y, w⟩ s ↦ if hs : s ∈ I then if y (e.symm ⟨s, hs⟩) then b else d.mode
      else (w ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩).1
  have hinj : Function.Injective fromPair := fun ⟨y₁, w₁⟩ ⟨y₂, w₂⟩ h ↦ by
    have hy : y₁ = y₂ := by
      ext j; have hv := congrFun h (e j).1
      simp only [fromPair, (e j).2, ↓reduceDIte, e.symm_apply_apply] at hv
      cases h1 : y₁ j <;> cases h2 : y₂ j <;> simp_all
    have hw : w₁ = w₂ := by
      funext s; have hv := congrFun h s.1
      simp only [fromPair, (Finset.mem_sdiff.mp s.2).2, ↓reduceDIte] at hv
      exact Subtype.ext hv
    simp [hy, hw]
  have hsub : (S_T.filter fun x ↦
      (Finset.univ.filter fun s : Fin T ↦ x s = b ∨ x s = d.mode) = I) ⊆
      (hitBool ×ˢ Finset.univ).image fromPair := by
    intro x hx; obtain ⟨hx_st, hx_supp⟩ := Finset.mem_filter.mp hx
    have hI_iff : ∀ s : Fin T, s ∈ I ↔ x s = b ∨ x s = d.mode := fun s ↦ by rw [← hx_supp]; simp
    let y : Fin m → Bool := fun j ↦ decide (x (e j).1 = b)
    let w : ↥(Finset.univ \ I) → RestC := fun s ↦
      ⟨x s.1, by simpa [hI_iff s.1] using (Finset.mem_sdiff.mp s.2).2⟩
    refine Finset.mem_image.mpr ⟨(y, w), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · obtain ⟨t, ht_rng, ht_stop, _⟩ := hS x hx_st
      have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
      have hmode : empMode t (extendPrefix T x) = b := by
        rwa [← nime1v1Est_eq_empMode_of_nime1v1Stop_eq hK ht_stop]
      have hcnt_le : countAt d.mode t (extendPrefix T x) ≤ countAt b t (extendPrefix T x) :=
        hmode ▸ empMode_spec t (extendPrefix T x) d.mode
      have hZ : nimeBeta K δ < nime1v1Zab b d.mode t (extendPrefix T x) :=
        (nime1v1Z_gt_nimeBeta_of_nime1v1Stop_eq hK ht_stop).trans_le (by
          simpa [hmode] using nime1v1Z_le_of_ne hK t (extendPrefix T x) (hmode ▸ hbd.symm))
      let k := (Finset.univ.filter fun j : Fin m ↦ (e j).1.1 < t).card
      have hk : k ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
      have hcT := countAt_eq_boolCount hbd x hI_iff e htT true
      have hcF := countAt_eq_boolCount hbd x hI_iff e htT false; dsimp only at hcT hcF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk,
        by rwa [← hcT, ← hcF], by rwa [← hcT, ← hcF, ← nime1v1Zab_eq_twoSampleStat]⟩
    · ext s; by_cases hs : s ∈ I
      · simp only [fromPair, hs, ↓reduceDIte, y, e.apply_symm_apply]
        rcases (hI_iff s).mp hs with h | h <;> simp [h, hbd.symm]
      · simp [fromPair, hs, w]
  have hprod_pair : ∀ y : Fin m → Bool, ∀ w : ↥(Finset.univ \ I) → RestC,
      ∏ s : Fin T, d.prob (fromPair (y, w) s) =
        (p_sum ^ m * probBool q y) * ∏ s : ↥(Finset.univ \ I), d.prob (w s).1 := by
    intro y w
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin T ↦ s ∈ I),
      show Finset.univ.filter (fun s : Fin T ↦ s ∈ I) = I by ext s; simp,
      show Finset.univ.filter (fun s : Fin T ↦ ¬s ∈ I) = Finset.univ \ I by ext s; simp]
    have hqb : p_sum * q = d.prob b := mul_div_cancel₀ _ hp_sum_pos.ne'
    have hqm : p_sum * (1 - q) = d.prob d.mode := by rw [mul_sub, mul_one, hqb]; ring
    have h1 : (∏ s ∈ I, d.prob (fromPair (y, w) s)) = p_sum ^ m * probBool q y := by
      rw [← Finset.prod_attach I (fun s ↦ d.prob (fromPair (y, w) s)),
        show (∏ s ∈ I.attach, d.prob (fromPair (y, w) s.1)) =
          ∏ s : I, d.prob (fromPair (y, w) s.1) from rfl,
        ← Equiv.prod_comp (e : Fin m ≃ I) (fun s : I ↦ d.prob (fromPair (y, w) s.1)),
        show (∏ j : Fin m, d.prob (fromPair (y, w) ((e : Fin m ≃ I) j).1)) =
            ∏ j : Fin m, p_sum * (if y j then q else 1 - q) from Finset.prod_congr rfl fun j _ ↦ by
          change d.prob (fromPair (y, w) (e j).1) = _
          simp only [fromPair, (e j).2, ↓reduceDIte, e.symm_apply_apply]
          cases y j <;> simp [hqb, hqm],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, probBool]
    have h2 : (∏ s ∈ Finset.univ \ I, d.prob (fromPair (y, w) s)) =
        ∏ s : ↥(Finset.univ \ I), d.prob (w s).1 := by
      rw [← Finset.prod_attach (Finset.univ \ I) fun s ↦ d.prob (fromPair (y, w) s)]
      exact Finset.prod_congr rfl fun s _ ↦ by simp [fromPair, (Finset.mem_sdiff.mp s.2).2]
    rw [h1, h2]
  calc ∑ x ∈ S_T with (Finset.univ.filter fun s : Fin T ↦ x s = b ∨ x s = d.mode) = I,
          ∏ s : Fin T, d.prob (x s)
      ≤ ∑ x ∈ (hitBool ×ˢ Finset.univ).image fromPair, ∏ s : Fin T, d.prob (x s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun x _ _ ↦ Finset.prod_nonneg fun s _ ↦ (d.prob_pos (x s)).le
    _ = (p_sum ^ m * ∑ y ∈ hitBool, probBool q y) *
          (∑ w : ↥(Finset.univ \ I) → RestC, ∏ s : ↥(Finset.univ \ I), d.prob (w s).1) := by
        rw [Finset.sum_image fun p₁ _ p₂ _ h ↦ hinj h, Finset.sum_product]
        simp_rw [hprod_pair, ← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (p_sum ^ m * ∑ y ∈ hitBool, probBool q y) * (1 - p_sum) ^ (T - m) := by
        congr 1; have hps := Finset.prod_univ_sum (fun (_ : ↥(Finset.univ \ I)) ↦
          (Finset.univ : Finset RestC)) fun _ c ↦ d.prob c.1
        rw [Fintype.piFinset_univ] at hps
        rw [← hps, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hRestC_sum]
    _ ≤ (δ / ((K : ℝ) - 1)) * (p_sum ^ m * (1 - p_sum) ^ (T - m)) := by
        have hhit := bool_hitting_sum_le hK hδ hq0 hqhalf hitBool fun y hy ↦
          (Finset.mem_filter.mp hy).2
        have hp_nn : 0 ≤ p_sum ^ m * (1 - p_sum) ^ (T - m) :=
          mul_nonneg (pow_nonneg hp_sum_pos.le _) (pow_nonneg (by linarith) _)
        nlinarith

private lemma two_community_horizon_bound {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    (d : CommunityPartition K) {b : Fin K} (hbd : b ≠ d.mode) (T : ℕ) :
    (identitylessMeasure d).real (⋃ t ∈ Finset.range (T + 1),
      {ω | nime1v1Stop hK δ ω = t ∧ nime1v1Est hK δ ω = b}) ≤ δ / ((K : ℝ) - 1) := by
  classical
  let Ebt : ℕ → Set (ℕ → Fin K) := fun t ↦ {ω | nime1v1Stop hK δ ω = t ∧ nime1v1Est hK δ ω = b}
  have hEbt_meas : ∀ t, MeasurableSet[sampleFiltration K t] (Ebt t) := fun t ↦ by
    rw [show Ebt t = {ω | nime1v1Stop hK δ ω = t} ∩ {ω | empMode t ω = b} by
      ext ω; simp only [Ebt, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ht, he⟩ ↦ ⟨ht, by rwa [← nime1v1Est_eq_empMode_of_nime1v1Stop_eq hK ht]⟩,
        fun ⟨ht, he⟩ ↦ ⟨ht, by rwa [nime1v1Est_eq_empMode_of_nime1v1Stop_eq hK ht]⟩⟩]
    exact ((isStoppingTime_nime1v1Stop hK δ).measurableSet_eq t).inter
      ((measurable_of_prefix_eq fun _ _ h ↦ empMode_eq_of_prefix_eq h)
        (MeasurableSet.singleton b))
  have hU_meas : MeasurableSet[sampleFiltration K T] (⋃ t ∈ Finset.range (T + 1), Ebt t) :=
    Finset.measurableSet_biUnion _ fun t ht ↦
      (sampleFiltration K).mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) _ (hEbt_meas t)
  rw [measureReal_def, measure_of_prefix_decomp (identitylessMeasure d) hU_meas]
  let S_T := Finset.univ.filter fun x : Fin T → Fin K ↦
    extendPrefix T x ∈ ⋃ t ∈ Finset.range (T + 1), Ebt t
  have hsum_real : (∑ x ∈ S_T, identitylessMeasure d {ω | prefixProj T ω = x}).toReal =
      ∑ x ∈ S_T, ∏ s : Fin T, d.prob (x s) := by
    rw [ENNReal.toReal_sum fun x _ ↦ measure_ne_top _ _]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (identitylessMeasure d).real {ω | (fun s : Fin T ↦ ω s.1) = x} = _
    rw [identitylessMeasure_prefix_singleton,
      ← Finset.prod_fiberwise' (Finset.univ : Finset (Fin T)) x d.prob]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_const _).symm
  rw [hsum_real]; let supp (x : Fin T → Fin K) :=
    Finset.univ.filter fun s : Fin T ↦ x s = b ∨ x s = d.mode
  rw [← Finset.sum_fiberwise_of_maps_to (s := S_T)
    (t := (Finset.univ : Finset (Finset (Fin T)))) (g := supp) (fun _ _ ↦ Finset.mem_univ _)]
  let p_sum : ℝ := d.prob b + d.prob d.mode
  calc ∑ I : Finset (Fin T), ∑ x ∈ S_T with supp x = I, ∏ s : Fin T, d.prob (x s)
      ≤ ∑ I : Finset (Fin T),
          (δ / ((K : ℝ) - 1)) * (p_sum ^ I.card * (1 - p_sum) ^ (T - I.card)) :=
        Finset.sum_le_sum fun I _ ↦ prefix_support_fiber_bound hK hδ d hbd S_T
          (fun x hx ↦ by
            obtain ⟨t, ht, hst⟩ := Set.mem_iUnion₂.mp (Finset.mem_filter.mp hx).2
            exact ⟨t, ht, hst⟩) I
    _ = (δ / ((K : ℝ) - 1)) * ∏ _ : Fin T, (p_sum + (1 - p_sum)) := by
        rw [← Finset.mul_sum, Finset.prod_add, Finset.powerset_univ]; congr 1
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
    _ = δ / ((K : ℝ) - 1) := by simp

/-- **Soundness of NI-ME-1v1 (`δ`-PC guarantee)**: for `2 ≤ K` and `0 < δ`, the NI-ME-1v1
algorithm stops with error probability at most `δ` on every `CommunityPartition K`. -/
theorem thm_correctness_1v1_identityless {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    IsDeltaPCIdentityless K (nime1v1Alg hK δ) δ := by
  classical
  intro d; rw [nime1v1Alg_stop, nime1v1Alg_est]
  let Ebt : Fin K → ℕ → Set (ℕ → Fin K) :=
    fun b t ↦ {ω | nime1v1Stop hK δ ω = t ∧ nime1v1Est hK δ ω = b}
  have hE_eq : {ω | nime1v1Stop hK δ ω ≠ ⊤ ∧ nime1v1Est hK δ ω ≠ d.mode} =
      ⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, Ebt b t := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, Ebt]
    refine ⟨fun ⟨hne, hm⟩ ↦ ?_,
      fun ⟨b, hb, t, ht, hm⟩ ↦ ⟨ht ▸ ENat.natCast_ne_top t, hm.symm ▸ hb⟩⟩
    lift nime1v1Stop hK δ ω to ℕ using hne with t ht; exact ⟨nime1v1Est hK δ ω, hm, t, rfl, rfl⟩
  have hEbt_meas : ∀ b t, MeasurableSet (Ebt b t) := fun b t ↦
    ((sampleFiltration K).le t _ ((isStoppingTime_nime1v1Stop hK δ).measurableSet_eq t)).inter
      (((measurable_nime1v1Est hK δ).mono (isStoppingTime_nime1v1Stop hK δ).measurableSpace_le
        le_rfl) (MeasurableSet.singleton b))
  have hEbt_disj : ∀ b, Pairwise (fun t₁ t₂ ↦ Disjoint (Ebt b t₁) (Ebt b t₂)) :=
    fun _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Nat.cast_inj.mp (h1.1.symm.trans h2.1))
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hbranch : ∀ b ∈ Finset.univ.erase d.mode,
      identitylessMeasure d (⋃ t : ℕ, Ebt b t) ≤ ENNReal.ofReal (δ / ((K : ℝ) - 1)) := by
    intro b hb; have hbd : b ≠ d.mode := (Finset.mem_erase.mp hb).1
    rw [measure_iUnion (hEbt_disj b) (hEbt_meas b), tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_; let T := s.sup id
    calc ∑ t ∈ s, identitylessMeasure d (Ebt b t)
        ≤ ∑ t ∈ Finset.range (T + 1), identitylessMeasure d (Ebt b t) :=
          Finset.sum_le_sum_of_subset fun t ht ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
      _ = identitylessMeasure d (⋃ t ∈ Finset.range (T + 1), Ebt b t) :=
          (measure_biUnion_finset (fun t₁ _ t₂ _ hne ↦ hEbt_disj b hne)
            fun t _ ↦ hEbt_meas b t).symm
      _ = ENNReal.ofReal ((identitylessMeasure d).real (⋃ t ∈ Finset.range (T + 1), Ebt b t)) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (δ / ((K : ℝ) - 1)) :=
          ENNReal.ofReal_le_ofReal (two_community_horizon_bound hK hδ d hbd T)
  have htotal : identitylessMeasure d {ω | nime1v1Stop hK δ ω ≠ ⊤ ∧ nime1v1Est hK δ ω ≠ d.mode} ≤
      ENNReal.ofReal δ := by
    rw [hE_eq]
    calc identitylessMeasure d (⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, Ebt b t)
        ≤ ∑ b ∈ Finset.univ.erase d.mode, identitylessMeasure d (⋃ t : ℕ, Ebt b t) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ Finset.univ.erase d.mode, ENNReal.ofReal (δ / ((K : ℝ) - 1)) :=
          Finset.sum_le_sum hbranch
      _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast (K - 1),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub (by omega : 1 ≤ K),
            Nat.cast_one, mul_div_cancel₀ δ hKm1.ne']
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal).trans_eq (ENNReal.toReal_ofReal hδ.le)

/-! ### Comparison of NI-ME-1v1 and NI-ME -/

private lemma prod_pow_le_stdSimplex {ι : Type*} [Fintype ι] {k : ι → ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hsumk : ∑ j, k j = t) {u : ι → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∑ j, u j = 1) :
    (∏ j : ι, u j ^ k j) ≤ ∏ j : ι, ((k j : ℝ) / (t : ℝ)) ^ k j := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let m : ι → ℝ := fun j ↦ (k j : ℝ) / (t : ℝ)
  have hm0 : ∀ j, 0 ≤ m j := fun j ↦ div_nonneg (Nat.cast_nonneg _) ht_pos.le
  have hz_nn : ∀ j, 0 ≤ u j / m j := fun j ↦ div_nonneg (hu0 j) (hm0 j)
  have hbound : ∑ j : ι, m j * (u j / m j) ≤ 1 := by
    rw [← hu1]; refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hkj : k j = 0 <;> [simp [m, hkj, hu0 j];
      rw [mul_div_cancel₀ _ (div_ne_zero (Nat.cast_ne_zero.mpr hkj) ht_pos.ne')]]
  have hpow : (∏ j : ι, (u j / m j) ^ m j) ^ t ≤ 1 ^ t :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hz_nn j) _)
      ((Real.geom_mean_le_arith_mean_weighted Finset.univ m (fun j ↦ u j / m j) (fun j _ ↦ hm0 j)
        (by simp_rw [m, ← Finset.sum_div, ← Nat.cast_sum, hsumk, div_self ht_pos.ne'])
        (fun j _ ↦ hz_nn j)).trans hbound) t
  rw [one_pow, ← Finset.prod_pow] at hpow
  have hden_pos : 0 < ∏ j : ι, m j ^ k j := Finset.prod_pos fun j _ ↦ by
    by_cases hkj : k j = 0 <;> [simp [hkj];
      exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkj)) ht_pos) _]
  rw [← div_le_one hden_pos]; refine le_trans (le_of_eq ?_) hpow
  rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hkj : k j = 0
  · simp [m, hkj]
  · rw [← Real.rpow_natCast _ t, ← Real.rpow_mul (hz_nn j),
      show m j * (t : ℝ) = (k j : ℝ) by dsimp only [m]; field_simp [ht_pos.ne'],
      Real.rpow_natCast, div_pow]; simp only [m, div_pow]

private lemma dirichlet_two_pooled_moment_le {K : ℕ} (hK : 2 ≤ K) {t : ℕ} (ht : 1 ≤ t)
    {a b : Fin K} (hab : a ≠ b) (ω : ℕ → Fin K) :
    let M := countAt a t ω + countAt b t ω
    (((K - 1)! : ℝ) / (((t + K - 1)! : ℕ) : ℝ)) *
        (((M + 1)! : ℝ) * ∏ i ∈ Finset.univ \ {a, b}, ((countAt i t ω)! : ℝ)) ≤
      ((M : ℝ) / (t : ℝ)) ^ M *
        ∏ i ∈ Finset.univ \ {a, b}, ((countAt i t ω : ℝ) / (t : ℝ)) ^ countAt i t ω := by
  dsimp only; set N : Fin K → ℕ := fun i ↦ countAt i t ω; set M := N a + N b
  let Rest := {i : Fin K // i ≠ a ∧ i ≠ b}; let ι := Option Rest
  let α : ι → ℝ := fun j ↦ match j with | none => 2 | some _ => 1
  let k : ι → ℕ := fun j ↦ match j with | none => M | some i => N i.1
  have hα_pos : ∀ j, 0 < α j := fun j ↦ by cases j <;> norm_num [α]
  have hRp : ∀ f : Fin K → ℝ, (∏ i : Rest, f i.1) = ∏ i ∈ Finset.univ \ {a, b}, f i :=
    fun f ↦ (Finset.prod_subtype (Finset.univ \ {a, b}) (fun _ ↦ by simp) f).symm
  have hα_sum : ∑ j : ι, α j = (K : ℝ) := by
    rw [Fintype.sum_option, show α none = 2 from rfl,
      show (∑ i : Rest, α (some i)) = ∑ i : Rest, (1 : ℝ) from rfl,
      ← Finset.sum_subtype (Finset.univ \ {a, b}) (fun _ ↦ by simp) (fun _ ↦ (1 : ℝ)),
      Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_two]
    ring
  have hk_sum : ∑ j : ι, k j = t := by
    rw [Fintype.sum_option, show k none = M from rfl,
      ← Finset.sum_subtype (Finset.univ \ {a, b}) (fun _ ↦ by simp) N]
    have hsplit : ∑ i : Fin K, N i = N a + N b + ∑ i ∈ Finset.univ \ {a, b}, N i := by
      rw [← Finset.add_sum_erase Finset.univ N (Finset.mem_univ a), ← Finset.add_sum_erase
        (Finset.univ.erase a) N (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        show (Finset.univ.erase a).erase b = Finset.univ \ {a, b} by ext i; simp [and_comm]]; ring
    have hsumt : ∑ i : Fin K, N i = t := sum_countAt t ω; omega
  have hint_eq : ∫ u : EuclideanSpace ℝ ι, (∏ j : ι, u j ^ k j)
        ∂TauCeti.Probability.dirichletMeasure α =
      (((K - 1)! : ℝ) / (((t + K - 1)! : ℕ) : ℝ)) *
        (((M + 1)! : ℝ) * ∏ i ∈ Finset.univ \ {a, b}, ((N i)! : ℝ)) := by
    rw [TauCeti.Probability.integral_prod_pow_dirichletMeasure hα_pos, hα_sum, ← Nat.cast_sum,
      hk_sum, Fintype.prod_option,
      show (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring,
      show ((K - 1 : ℕ) : ℝ) + 1 + (t : ℝ) = ((t + K - 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ t + K), Nat.cast_sub (by omega : 1 ≤ K),
          Nat.cast_add, Nat.cast_one]; ring,
      show α none = ((1 : ℕ) : ℝ) + 1 by norm_num [α],
      show ((1 : ℕ) : ℝ) + 1 + (k none : ℝ) = ((M + 1 : ℕ) : ℝ) + 1 by
        simp only [k, Nat.cast_add, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, div_one]
    rw [show (∏ i : Rest, Real.Gamma (α (some i) + (k (some i) : ℝ)) / Real.Gamma (α (some i))) =
        ∏ i ∈ Finset.univ \ {a, b}, ((N i)! : ℝ) by
      rw [← hRp (fun i ↦ ((N i)! : ℝ))]; exact Finset.prod_congr rfl fun i _ ↦ by
        simp [α, k, Real.Gamma_one, add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial]]
  have hint_le : ∫ u : EuclideanSpace ℝ ι, (∏ j : ι, u j ^ k j)
        ∂TauCeti.Probability.dirichletMeasure α ≤
      ((M : ℝ) / (t : ℝ)) ^ M * ∏ i ∈ Finset.univ \ {a, b}, ((N i : ℝ) / (t : ℝ)) ^ N i := by
    have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα_pos
    have hae : (fun u : EuclideanSpace ℝ ι ↦ ∏ j : ι, u j ^ k j) ≤ᵐ[
          TauCeti.Probability.dirichletMeasure α]
        fun _ ↦ ∏ j : ι, ((k j : ℝ) / (t : ℝ)) ^ k j := by
      filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure (a := α)]
        with u ⟨s, hs⟩
      exact prod_pow_le_stdSimplex ht hk_sum
        (fun j ↦ by have huj : u j = s.weights j := (congrFun hs j).symm
                    exact huj ▸ s.weights_nonneg j)
        (by rw [← s.total_of_fintype]; exact Finset.sum_congr rfl fun j _ ↦ (congrFun hs j).symm)
    refine (integral_mono_ae (TauCeti.Probability.integrable_prod_pow_dirichletMeasure α k)
      (integrable_const _) hae).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul, Fintype.prod_option]
    congr 1; exact hRp (fun i ↦ ((N i : ℝ) / (t : ℝ)) ^ N i)
  exact hint_eq.symm.trans_le hint_le

/-- At every time `t` and sample path `ω`, `Z(t) ≤ Z̃(t)`. -/
theorem nimeZ_le_nime1v1Z {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) :
    nimeZ hK t ω ≤ nime1v1Z hK t ω := by
  by_cases ht0 : t = 0
  · subst ht0; rw [nime1v1Z_zero, nimeZ_def, nimeZFormula_def]
    have hGK : Real.Gamma (K : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by exact_mod_cast NeZero.pos K)).ne'
    simp [multinomialBeta_def, hGK]
  have ht : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  set a := empMode t ω; set b := empRunnerUp hK t ω
  have hab : a ≠ b := (empRunnerUp_ne hK t ω).symm
  let N : Fin K → ℕ := fun i ↦ countAt i t ω; set M := N a + N b
  have hM_pos : 0 < M := by
    have hsum := sum_countAt t ω
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K)))
      fun i _ ↦ empMode_spec t ω i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hNa : 0 < N a := by nlinarith
    omega
  have hcore := dirichlet_two_pooled_moment_le hK ht hab ω
  let P_rest : ℝ := ∏ i ∈ Finset.univ \ {a, b}, ((N i : ℝ) / (t : ℝ)) ^ N i
  have hP_pos : 0 < P_rest := Finset.prod_pos fun i _ ↦ by
    by_cases hNi : N i = 0 <;> [simp [hNi]; exact pow_pos (div_pos
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNi)) ht_pos) _]
  have hP_log : Real.log P_rest =
      ∑ i ∈ Finset.univ \ {a, b}, (N i : ℝ) * Real.log (empFreq i t ω) := by
    rw [Real.log_prod fun i _ ↦ by
      by_cases hNi : N i = 0 <;> [simp [hNi]; exact (pow_pos (div_pos
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNi)) ht_pos) _).ne']]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hNi : N i = 0 <;> [simp [hNi]; rw [Real.log_pow, empFreq_def]]
  have hMt_pos : 0 < ((M : ℝ) / (2 * (t : ℝ))) ^ M := by positivity
  have hZ_log : nimeZ hK t ω =
      Real.log ((multinomialBeta (fun i ↦ (N i : ℝ) + 1) / multinomialBeta (fun _ : Fin K ↦ 1)) /
        (P_rest * ((M : ℝ) / (2 * (t : ℝ))) ^ M)) := by
    have hnum_pos : 0 < multinomialBeta (fun i ↦ (N i : ℝ) + 1) /
        multinomialBeta (fun _ : Fin K ↦ 1) :=
      div_pos (multinomialBeta_pos fun i ↦ by positivity) (multinomialBeta_pos fun _ ↦ zero_lt_one)
    rw [nimeZ_def, nimeZFormula_def]
    change Real.log (multinomialBeta (fun i ↦ (N i : ℝ) + 1) /
          multinomialBeta (fun _ : Fin K ↦ 1)) -
        (∑ i ∈ Finset.univ \ {a, b}, (N i : ℝ) * Real.log (empFreq i t ω)) -
        ((countAt a t ω : ℝ) + (countAt b t ω : ℝ)) *
          Real.log ((empFreq a t ω + empFreq b t ω) / 2) = _
    rw [← hP_log, show (empFreq a t ω + empFreq b t ω) / 2 = (M : ℝ) / (2 * (t : ℝ)) by
        simp only [empFreq_def, M, Nat.cast_add]; ring,
      show (countAt a t ω : ℝ) + (countAt b t ω : ℝ) = (M : ℝ) by simp only [M, N, Nat.cast_add],
      ← Real.log_pow, sub_sub, ← Real.log_mul hP_pos.ne' hMt_pos.ne',
      ← Real.log_div hnum_pos.ne' (mul_pos hP_pos hMt_pos).ne']
  have hnum_eq : multinomialBeta (fun i ↦ (N i : ℝ) + 1) / multinomialBeta (fun _ : Fin K ↦ 1) =
      (((K - 1)! : ℝ) * ((N a)! : ℝ) * ((N b)! : ℝ) *
          ∏ i ∈ Finset.univ \ {a, b}, ((N i)! : ℝ)) / (((t + K - 1)! : ℕ) : ℝ) := by
    rw [multinomialBeta_nat_add_one, multinomialBeta_ones, show ∑ i : Fin K, N i = t from
      sum_countAt t ω,
      show (∏ i : Fin K, ((N i)! : ℝ)) =
          ((N a)! : ℝ) * ((N b)! : ℝ) * ∏ i ∈ Finset.univ \ {a, b}, ((N i)! : ℝ) by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ((N i)! : ℝ)) (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i ↦ ((N i)! : ℝ))
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          show (Finset.univ.erase a).erase b = Finset.univ \ {a, b} by
            ext i; simp [and_comm]]; ring]
    rw [div_div_eq_mul_div, div_one]; ring
  rw [hZ_log, nime1v1Z_def, nime1v1Zab_eq_twoSampleStat, twoSampleStat_eq_log_pairRatio]
  refine Real.log_le_log (div_pos (by rw [hnum_eq]; positivity) (mul_pos hP_pos hMt_pos)) ?_
  rw [div_le_iff₀ (mul_pos hP_pos hMt_pos), hnum_eq]
  have hmul := mul_le_mul_of_nonneg_left hcore
    (by positivity : 0 ≤ ((N a)! : ℝ) * ((N b)! : ℝ) / (((M + 1)! : ℕ) : ℝ))
  have hfactM : (((M + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hlhs_eq : (((K - 1)! : ℝ) * ((N a)! : ℝ) * ((N b)! : ℝ) *
        ∏ i ∈ Finset.univ \ {a, b}, ((N i)! : ℝ)) / (((t + K - 1)! : ℕ) : ℝ) =
      ((N a)! : ℝ) * ((N b)! : ℝ) / (((M + 1)! : ℕ) : ℝ) *
        ((((K - 1)! : ℝ) / (((t + K - 1)! : ℕ) : ℝ)) *
          (((M + 1)! : ℝ) * ∏ i ∈ Finset.univ \ {a, b}, ((N i)! : ℝ))) := by field_simp [hfactM]
  have hrhs_eq : pairRatio (N a) (N b) * (P_rest * ((M : ℝ) / (2 * (t : ℝ))) ^ M) =
      ((N a)! : ℝ) * ((N b)! : ℝ) / (((M + 1)! : ℕ) : ℝ) * (((M : ℝ) / (t : ℝ)) ^ M * P_rest) := by
    rw [pairRatio, show N a + N b = M from rfl,
      show ((M : ℝ) / (2 * (t : ℝ))) ^ M = ((M : ℝ) / (t : ℝ)) ^ M / (2 : ℝ) ^ M by
        rw [show (M : ℝ) / (2 * (t : ℝ)) = ((M : ℝ) / (t : ℝ)) / 2 by ring, div_pow]]
    field_simp [hfactM, h2]
  rwa [hlhs_eq, hrhs_eq]

/-- On every sample path, NI-ME-1v1 stops no later than NI-ME: `τ̃_δ(ω) ≤ τ_δ(ω)`. -/
theorem nime1v1Stop_le_nimeStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (ω : ℕ → Fin K) :
    nime1v1Stop hK δ ω ≤ nimeStop hK δ ω := by
  by_cases htop : nimeStop hK δ ω = ⊤
  · simp [htop]
  lift nimeStop hK δ ω to ℕ using htop with t ht
  have h1t : 1 ≤ t := by have h1 := one_le_nimeStop hK δ ω; rw [← ht] at h1; simpa using h1
  exact MeasureTheory.hittingAfter_le_of_mem h1t
    ((nimeZ_gt_nimeBeta_of_nimeStop_eq hK ht.symm).trans_le (nimeZ_le_nime1v1Z hK t ω))

/-- **NI-ME-1v1 vs NI-ME comparison**: for all `t` and `ω`, `Z(t) ≤ Z̃(t)`, and consequently on
every sample path NI-ME-1v1 terminates no later than NI-ME (`τ̃_δ(ω) ≤ τ_δ(ω)`). -/
theorem lemma_iless_1v1_versus_nime {K : ℕ} [NeZero K] (hK : 2 ≤ K) :
    (∀ (t : ℕ) (ω : ℕ → Fin K), nimeZ hK t ω ≤ nime1v1Z hK t ω) ∧
      (∀ (δ : ℝ) (ω : ℕ → Fin K), nime1v1Stop hK δ ω ≤ nimeStop hK δ ω) :=
  ⟨nimeZ_le_nime1v1Z hK, nime1v1Stop_le_nimeStop hK⟩

/-- **Asymptotic optimality of NI-ME-1v1** (Corollary in Section 3.3,
`revised_one_v_one_iless.tex`): `nime1v1Stop hK δ` inherits every sample-complexity optimality
guarantee of `thm_optimality_identityless` via `nime1v1Stop_le_nimeStop`. -/
theorem cor_optimality_1v1_identityless {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) :
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ ω ∂identitylessMeasure d, nime1v1Stop hK δ ω ≠ ⊤) ∧
    (∀ᵐ ω ∂identitylessMeasure d,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, nime1v1Stop hK δ ω ≠ ⊤) ∧
      Filter.limsup (fun δ : ℝ ↦
        (ENat.toENNReal (nime1v1Stop hK δ ω)).toReal / Real.log (1 / δ)) (𝓝[>] 0) ≤
        (gStar hK d.prob)⁻¹) ∧
    Filter.limsup (fun δ : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (nime1v1Stop hK δ ω) ∂identitylessMeasure d).toReal /
        Real.log (1 / δ)) (𝓝[>] 0) ≤ (gStar hK d.prob)⁻¹ := by
  obtain ⟨hfin, hae, hexp⟩ := thm_optimality_identityless hK hd
  have hIoo : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  refine ⟨fun δ hδ ↦ ?_, ?_, ?_⟩
  · filter_upwards [hfin δ hδ] with ω hω
    exact ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top (ENat.toENNReal_ne_top.mpr hω)
      (ENat.toENNReal_le.mpr (nime1v1Stop_le_nimeStop hK δ ω)))
  · filter_upwards [hae.and (nimeStop_ae_div_log_isBoundedUnder hK hd)] with
      ω ⟨⟨hω_fin, hω_lim⟩, hbdd⟩
    refine ⟨fun δ hδ ↦ ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top
        (ENat.toENNReal_ne_top.mpr (hω_fin δ hδ))
        (ENat.toENNReal_le.mpr (nime1v1Stop_le_nimeStop hK δ ω))), ?_⟩
    have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (ENat.toENNReal (nime1v1Stop hK δ ω)).toReal / Real.log (1 / δ) ≤
          (ENat.toENNReal (nimeStop hK δ ω)).toReal / Real.log (1 / δ) :=
      hIoo.mono fun δ hδ ↦ div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr (hω_fin δ hδ))
          (ENat.toENNReal_le.mpr (nime1v1Stop_le_nimeStop hK δ ω)))
        (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
        (fun δ : ℝ ↦ (ENat.toENNReal (nime1v1Stop hK δ ω)).toReal / Real.log (1 / δ)) :=
      Filter.isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ)) (hIoo.mono fun δ hδ ↦
        div_nonneg ENNReal.toReal_nonneg (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
    exact (Filter.limsup_le_limsup hle hcobdd hbdd).trans hω_lim
  · have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (∫⁻ ω, ENat.toENNReal (nime1v1Stop hK δ ω) ∂identitylessMeasure d).toReal /
          Real.log (1 / δ) ≤
          (∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂identitylessMeasure d).toReal /
          Real.log (1 / δ) :=
      hIoo.mono fun δ hδ ↦ div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (nimeStop_lintegral_ne_top hK hd δ)
          (lintegral_mono fun ω ↦ ENat.toENNReal_le.mpr (nime1v1Stop_le_nimeStop hK δ ω)))
        (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
        (fun δ : ℝ ↦ (∫⁻ ω, ENat.toENNReal (nime1v1Stop hK δ ω)
          ∂identitylessMeasure d).toReal / Real.log (1 / δ)) :=
      Filter.isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ)) (hIoo.mono fun δ hδ ↦
        div_nonneg ENNReal.toReal_nonneg (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
    exact (Filter.limsup_le_limsup hle hcobdd (nimeStop_exp_div_log_isBoundedUnder hK hd)).trans
      hexp

end Papers.arxiv_2309_12687
