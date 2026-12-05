module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.ControlledConstruction
public import Papers.arxiv_2304_01384.ControlledMeasures

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Interacting Markov Chains: Convergence of Controlled Processes (Section 6.2)

This module formalizes Section 6.2 (`\label{subsec:conv-proc}`, `main.tex:1958-2248`) of Amarjit
Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical measures of
self-interacting Markov chains* (`arXiv:2304.01384`), proving initial proximity (Lemma 6.2),
first-interval convergence (Lemma 6.3), the inductive block-recursion step (Lemma 6.4), uniform
trajectory convergence over `[0, T]` (Corollary 6.5), and the resulting expected supremum deviation
bound. All results hold under standard Lean axioms.

In Lemma 6.4 (`main.tex:2189`), applying the exact variation-of-constants representation
$\Delta(t) = e^{-(t - t_0)} \Delta(t_0) + E(t) - \int_{t_0}^t e^{-(t - s)} E(s)\,ds$ on each block
avoids multiplicative $e^c$ amplification of the initial error $\Delta(t_0)$ across blocks and
gives the additive increment $b_{1,\mathrm{adj}} = 2(9 + c_{\mathrm{sub}})$ per step.

## Main declarations and source correspondence

- Macroscopic trajectory (`\eqref{lem:mbardeflem7}`, `main.tex:1966`): `controlledMacroPath`,
  `supL1DistOn`, `controlledMacroPath_T`, `continuous_controlledMacroPath`.
- Lemma 6.2 (`\label{lem:initest}`, `main.tex:1979-2043`): `prob_controlledMacroPath_zero_ge_le`.
- Lemma 6.3 (`\label{lem:firint}`, `main.tex:2068-2173`): `prob_sup_l1Dist_firstBlock_le`.
- Lemma 6.4 (`\label{lem:recstep}`, `main.tex:2180-2243`): `prob_sup_l1Dist_rec_step`.
- Corollary 6.5 (`\label{cor:1101}`, `main.tex:2245-2248`): `prob_sup_l1Dist_Icc_T_le`,
  `expected_sup_l1Dist_Icc_T_le`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Macroscopic Controlled Trajectory and Supremum Deviation -/

section SupL1Dist

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Supremum $\ell^1$ distance between two trajectories on the closed interval $[a, b]$. -/
noncomputable def supL1DistOn (f g : ℝ → ProbabilityMeasure S) (a b : ℝ) : ℝ :=
  sSup ((fun t ↦ l1Dist (f t) (g t)) '' Set.Icc a b)

theorem supL1DistOn_nonneg [MeasurableSingletonClass S] {f g : ℝ → ProbabilityMeasure S}
    {a b : ℝ} (hab : a ≤ b) : 0 ≤ supL1DistOn f g a b := by
  have hbdd : BddAbove ((fun t ↦ l1Dist (f t) (g t)) '' Set.Icc a b) :=
    ⟨2, by rintro _ ⟨t, _, rfl⟩; exact l1Dist_le_two _ _⟩
  exact (l1Dist_nonneg (f a) (g a)).trans (le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩)

theorem supL1DistOn_le_two [MeasurableSingletonClass S] {f g : ℝ → ProbabilityMeasure S}
    {a b : ℝ} (hab : a ≤ b) : supL1DistOn f g a b ≤ 2 :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image _) (by rintro _ ⟨t, _, rfl⟩; exact l1Dist_le_two _ _)

theorem l1Dist_le_supL1DistOn [MeasurableSingletonClass S] {f g : ℝ → ProbabilityMeasure S}
    {a b t : ℝ} (ht : t ∈ Set.Icc a b) : l1Dist (f t) (g t) ≤ supL1DistOn f g a b :=
  le_csSup ⟨2, by rintro _ ⟨u, _, rfl⟩; exact l1Dist_le_two _ _⟩ ⟨t, ht, rfl⟩

theorem supL1DistOn_le_iff [MeasurableSingletonClass S] {f g : ℝ → ProbabilityMeasure S}
    {a b B : ℝ} (hab : a ≤ b) :
    supL1DistOn f g a b ≤ B ↔ ∀ t ∈ Set.Icc a b, l1Dist (f t) (g t) ≤ B := by
  constructor
  · intro h t ht; exact (l1Dist_le_supL1DistOn ht).trans h
  · intro h; exact csSup_le ((Set.nonempty_Icc.mpr hab).image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

theorem continuous_l1Dist_comp [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]
    {f g : ℝ → ProbabilityMeasure S} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ l1Dist (f t) (g t)) := by
  classical
  have hsum : ∀ s : Finset S,
      Continuous (fun t ↦ ∑ x ∈ s, |probMass (f t) x - probMass (g t) x|) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (((continuous_probMass x).comp hf).sub ((continuous_probMass x).comp hg)).abs.add ih
  simpa [l1Dist_eq_sum] using hsum Finset.univ

theorem supL1DistOn_lt_of_continuous [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]
    {f g : ℝ → ProbabilityMeasure S} (hf : Continuous f) (hg : Continuous g)
    {a b B : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Set.Icc a b, l1Dist (f t) (g t) < B) :
    supL1DistOn f g a b < B := by
  have hcont := continuous_l1Dist_comp hf hg
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont.continuousOn
  exact ((supL1DistOn_le_iff hab).mpr fun t ht ↦ hmax ht).trans_lt (h t₀ ht₀)

end SupL1Dist

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {G : ProbabilityMeasure S → Matrix S S ℝ} {hG : ∀ m, IsStochasticMatrix (G m)}
  {A : Matrix S S ℝ} {x₀ : S} {F : ProbabilityMeasure S → ℝ} {ε L_F : ℝ} {hLF : 0 < L_F}
  {hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂}

section MacroPath

variable (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

/-- Macroscopic controlled trajectory $\hat M^n(t) = \bar L^n(t_n - T + t)$ on $[0, T]$
(`\eqref{lem:mbardeflem7}`, `main.tex:1966`). -/
noncomputable def controlledMacroPath (n : ℕ) (ω : ℕ → S) (t : ℝ) : ProbabilityMeasure S :=
  probHarmonicInterp (fun k ↦ empiricalMeasure ω k) (harmonicTime n - p.pc.T + t)

@[simp] theorem controlledMacroPath_T (n : ℕ) (ω : ℕ → S) :
    controlledMacroPath p n ω p.pc.T = empiricalMeasure ω n := by
  simp [controlledMacroPath]

theorem controlledMacroPath_zero (n : ℕ) (ω : ℕ → S) :
    controlledMacroPath p n ω 0 =
      probHarmonicInterp (fun k ↦ empiricalMeasure ω k) (harmonicTime n - p.pc.T) := by
  simp [controlledMacroPath]

theorem continuous_controlledMacroPath (n : ℕ) (ω : ℕ → S) :
    Continuous (controlledMacroPath p n ω) :=
  (continuous_probHarmonicInterp _).comp (continuous_const.add continuous_id)

theorem l1Dist_controlledMacroPath_le (n : ℕ) (ω : ℕ → S) (s t : ℝ) :
    l1Dist (controlledMacroPath p n ω t) (controlledMacroPath p n ω s) ≤ 2 * |t - s| := by
  have h1 := l1Dist_probHarmonicInterp_le (u := fun k ↦ empiricalMeasure ω k) (C := 2)
    (fun k ↦ l1Dist_empiricalMeasure_succ_le ω k)
    (harmonicTime n - p.pc.T + s) (harmonicTime n - p.pc.T + t)
  simpa [controlledMacroPath] using h1

theorem controlledMacroPath_eq_of_prefix_eq {n : ℕ} {ω₁ ω₂ : ℕ → S}
    (hpre : ∀ i ≤ n, ω₁ i = ω₂ i) {t : ℝ} (ht : t ≤ p.pc.T) :
    controlledMacroPath p n ω₁ t = controlledMacroPath p n ω₂ t := by
  have hemp : ∀ k ≤ n, empiricalMeasure ω₁ k = empiricalMeasure ω₂ k := fun k hk ↦
    ext_probMass fun x ↦ by
      simp only [probMass_empiricalMeasure]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hpre i (by have := Finset.mem_range.mp hi; omega)]
  set s := harmonicTime n - p.pc.T + t with hs_def
  have hs_le : s ≤ harmonicTime n := by dsimp [s]; linarith
  refine probVec_injective ?_
  simp only [controlledMacroPath, probVec_probHarmonicInterp, ← hs_def]
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [harmonicInterp_of_nonpos _ hs0, harmonicInterp_of_nonpos _ hs0, hemp 0 (Nat.zero_le n)]
  · rcases eq_or_lt_of_le hs_le with hsn | hslt
    · rw [hsn, harmonicInterp_harmonicTime, harmonicInterp_harmonicTime, hemp n le_rfl]
    · have hidx_lt : stepIndex s < n := by
        by_contra! hge
        linarith [harmonicTime_stepIndex_le hs0.le, harmonicTime_mono hge]
      rw [harmonicInterp_of_nonneg _ hs0.le, harmonicInterp_of_nonneg _ hs0.le,
        hemp (stepIndex s) hidx_lt.le, hemp (stepIndex s + 1) hidx_lt]

theorem measurable_supL1DistOn_controlledMacroPath {n : ℕ} {a b : ℝ} (hb : b ≤ p.pc.T) :
    Measurable (fun ω : ℕ → S ↦ supL1DistOn (controlledMacroPath p n ω) p.pc.M3 a b) := by
  let πn : (ℕ → S) → (Fin (n + 1) → S) := fun ω i ↦ ω i.1
  have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let extN : (Fin (n + 1) → S) → ℕ → S := fun u i ↦ if hi : i ≤ n then u ⟨i, by omega⟩ else x₀
  have heq : (fun ω : ℕ → S ↦ supL1DistOn (controlledMacroPath p n ω) p.pc.M3 a b) =
      (fun u : Fin (n + 1) → S ↦ supL1DistOn (controlledMacroPath p n (extN u)) p.pc.M3 a b) ∘ πn :=
    funext fun ω ↦ by
      dsimp only [Function.comp_apply, supL1DistOn]
      have hpath : ∀ t ∈ Set.Icc a b,
          controlledMacroPath p n ω t = controlledMacroPath p n (extN (πn ω)) t := fun t ht ↦
        controlledMacroPath_eq_of_prefix_eq p (ω₁ := ω) (ω₂ := extN (πn ω))
          (fun i hi ↦ by simp [extN, πn, hi]) (ht.2.trans hb)
      congr 1; ext r; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [hpath t ht]⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [hpath t ht]⟩
  rw [heq]; exact Measurable.of_discrete.comp hπn

end MacroPath

/-! ### 2. Variation-of-Constants Contraction and Block Forcing Estimates -/

section BlockForcing

private theorem intervalIntegrable_finset_sum_loc {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegral_finset_sum_loc {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i t))
      (intervalIntegrable_finset_sum_loc t fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

omit [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] in
/-- Exact variation-of-constants estimate for a continuous vector difference satisfying
$\Delta(t) = \Delta(t_0) + E(t) - \int_{t_0}^t \Delta(s)\,ds$:
for every $t \in [t_0, t_1]$, $\|\Delta(t)\|_1 \le \|\Delta(t_0)\|_1 + 2 \sup_{[t_0, t_1]} \|E\|_1$.
-/
private theorem variation_of_constants_l1Norm_le {t₀ t₁ B : ℝ} (hB : 0 ≤ B)
    {Δ E : ℝ → S → ℝ}
    (hΔ_cont : ∀ x : S, Continuous (fun t ↦ Δ t x))
    (hE_cont : ∀ x : S, ContinuousOn (fun t ↦ E t x) (Set.Icc t₀ t₁))
    (heq : ∀ t ∈ Set.Icc t₀ t₁, ∀ x : S,
      Δ t x = Δ t₀ x + E t x - ∫ s in t₀..t, Δ s x)
    (hE_bd : ∀ t ∈ Set.Icc t₀ t₁, l1Norm (E t) ≤ B) :
    ∀ t ∈ Set.Icc t₀ t₁, l1Norm (Δ t) ≤ l1Norm (Δ t₀) + 2 * B := by
  intro t ht
  have hrep : ∀ x : S, Δ t x = Real.exp (-(t - t₀)) * Δ t₀ x + E t x -
      ∫ s in t₀..t, Real.exp (-(t - s)) * E s x := fun x ↦ by
    have hE_int : IntervalIntegrable (fun s ↦ Real.exp s * E s x) volume t₀ t :=
      (Real.continuous_exp.continuousOn.mul
        ((hE_cont x).mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have hc_int : IntervalIntegrable (fun s ↦ Real.exp s * Δ t₀ x) volume t₀ t :=
      (Real.continuous_exp.mul continuous_const).intervalIntegrable t₀ t
    let I : ℝ → ℝ := fun u ↦ ∫ s in t₀..u, Δ s x
    let Gf : ℝ → ℝ := fun u ↦ Real.exp u * I u
    have hderiv : ∀ u ∈ Set.uIcc t₀ t,
        HasDerivAt Gf (Real.exp u * (Δ t₀ x + E u x)) u := fun u hu ↦ by
      rw [Set.uIcc_of_le ht.1] at hu
      have hI_deriv : HasDerivAt I (Δ u x) u :=
        intervalIntegral.integral_hasDerivAt_right ((hΔ_cont x).intervalIntegrable t₀ u)
          ((hΔ_cont x).stronglyMeasurableAtFilter volume (𝓝 u)) (hΔ_cont x).continuousAt
      have hprod := (Real.hasDerivAt_exp u).mul hI_deriv
      have hΔ_eq : Δ u x + I u = Δ t₀ x + E u x := by
        dsimp [I]; linarith [heq u ⟨hu.1, hu.2.trans ht.2⟩ x]
      have hder_eq : Real.exp u * I u + Real.exp u * Δ u x = Real.exp u * (Δ t₀ x + E u x) := by
        rw [← mul_add, add_comm (I u), hΔ_eq]
      exact hprod.congr_deriv hder_eq
    have hsum_int : IntervalIntegrable (fun u ↦ Real.exp u * (Δ t₀ x + E u x)) volume t₀ t := by
      have heq_f : (fun u ↦ Real.exp u * (Δ t₀ x + E u x)) =
          fun u ↦ Real.exp u * Δ t₀ x + Real.exp u * E u x := funext fun u ↦ mul_add _ _ _
      rw [heq_f]; exact hc_int.add hE_int
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsum_int
    have hGf₀ : Gf t₀ = 0 := by simp [Gf, I]
    rw [hGf₀, sub_zero] at hftc
    have hsplit : ∫ u in t₀..t, Real.exp u * (Δ t₀ x + E u x) =
        (Real.exp t - Real.exp t₀) * Δ t₀ x + ∫ u in t₀..t, Real.exp u * E u x := by
      have heq_f : (fun u ↦ Real.exp u * (Δ t₀ x + E u x)) =
          fun u ↦ Real.exp u * Δ t₀ x + Real.exp u * E u x := funext fun u ↦ mul_add _ _ _
      rw [heq_f, intervalIntegral.integral_add hc_int hE_int, intervalIntegral.integral_mul_const,
        integral_exp]
    have hIt : I t = (1 - Real.exp (-(t - t₀))) * Δ t₀ x +
        ∫ s in t₀..t, Real.exp (-(t - s)) * E s x := by
      have hmul := congrArg (Real.exp (-t) * ·) (hsplit.symm.trans hftc)
      dsimp only [Gf] at hmul
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_add,
        ← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        show -t + t₀ = -(t - t₀) by ring, ← intervalIntegral.integral_const_mul] at hmul
      have hcongr : (∫ s in t₀..t, Real.exp (-t) * (Real.exp s * E s x)) =
          ∫ s in t₀..t, Real.exp (-(t - s)) * E s x :=
        intervalIntegral.integral_congr fun s _ ↦ by
          rw [← mul_assoc, ← Real.exp_add, show -t + s = -(t - s) by ring]
      rw [hcongr] at hmul; exact hmul.symm
    have hΔt := heq t ht x
    change Δ t x = Δ t₀ x + E t x - I t at hΔt
    rw [hIt] at hΔt; linarith
  have hE_abs_int : ∀ x : S,
      IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * |E s x|) volume t₀ t := fun x ↦
    (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn).mul
      ((hE_cont x).abs.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hl1_int : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * l1Norm (E s)) volume t₀ t := by
    have hsum_eq : (fun s ↦ Real.exp (-(t - s)) * l1Norm (E s)) =
        fun s ↦ ∑ x : S, Real.exp (-(t - s)) * |E s x| :=
      funext fun s ↦ by rw [l1Norm_def, Finset.mul_sum]
    rw [hsum_eq]; exact intervalIntegrable_finset_sum_loc Finset.univ fun x _ ↦ hE_abs_int x
  have hsum_int : (∑ x : S, |∫ s in t₀..t, Real.exp (-(t - s)) * E s x|) ≤ B := by
    calc ∑ x : S, |∫ s in t₀..t, Real.exp (-(t - s)) * E s x|
        ≤ ∑ x : S, ∫ s in t₀..t, |Real.exp (-(t - s)) * E s x| :=
          Finset.sum_le_sum fun x _ ↦ intervalIntegral.abs_integral_le_integral_abs ht.1
      _ = ∑ x : S, ∫ s in t₀..t, Real.exp (-(t - s)) * |E s x| :=
          Finset.sum_congr rfl fun x _ ↦ intervalIntegral.integral_congr fun s _ ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ = ∫ s in t₀..t, ∑ x : S, Real.exp (-(t - s)) * |E s x| :=
          (intervalIntegral_finset_sum_loc Finset.univ fun x _ ↦ hE_abs_int x).symm
      _ = ∫ s in t₀..t, Real.exp (-(t - s)) * l1Norm (E s) :=
          intervalIntegral.integral_congr fun s _ ↦ by rw [l1Norm_def, Finset.mul_sum]
      _ ≤ ∫ s in t₀..t, Real.exp (-(t - s)) * B :=
          intervalIntegral.integral_mono_on ht.1 hl1_int
            (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
              continuous_const).intervalIntegrable t₀ t) fun s hs ↦
            mul_le_mul_of_nonneg_left (hE_bd s ⟨hs.1, hs.2.trans ht.2⟩) (Real.exp_pos _).le
      _ = (1 - Real.exp (-(t - t₀))) * B := by
          rw [intervalIntegral.integral_mul_const]
          have hcomp : ∫ s in t₀..t, Real.exp (-(t - s)) = 1 - Real.exp (-(t - t₀)) := by
            have h1 : (fun s ↦ Real.exp (-(t - s))) = fun s ↦ Real.exp (-t) * Real.exp s :=
              funext fun s ↦ by rw [← Real.exp_add]; congr 1; ring
            rw [h1, intervalIntegral.integral_const_mul, integral_exp, mul_sub, ← Real.exp_add,
              ← Real.exp_add, neg_add_cancel, Real.exp_zero, show -t + t₀ = -(t - t₀) by ring]
          rw [hcomp]
      _ ≤ B := by
          have hexp_pos := Real.exp_pos (-(t - t₀))
          nlinarith
  rw [l1Norm_def]
  calc ∑ x : S, |Δ t x|
      ≤ ∑ x : S, (Real.exp (-(t - t₀)) * |Δ t₀ x| + |E t x| +
          |∫ s in t₀..t, Real.exp (-(t - s)) * E s x|) :=
        Finset.sum_le_sum fun x _ ↦ by
          rw [hrep x]
          calc |Real.exp (-(t - t₀)) * Δ t₀ x + E t x -
                  ∫ s in t₀..t, Real.exp (-(t - s)) * E s x|
              ≤ |Real.exp (-(t - t₀)) * Δ t₀ x + E t x| +
                  |∫ s in t₀..t, Real.exp (-(t - s)) * E s x| := abs_sub _ _
            _ ≤ |Real.exp (-(t - t₀)) * Δ t₀ x| + |E t x| +
                  |∫ s in t₀..t, Real.exp (-(t - s)) * E s x| :=
                add_le_add_left (abs_add_le _ _) _
            _ = Real.exp (-(t - t₀)) * |Δ t₀ x| + |E t x| +
                  |∫ s in t₀..t, Real.exp (-(t - s)) * E s x| := by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ = Real.exp (-(t - t₀)) * l1Norm (Δ t₀) + l1Norm (E t) +
          ∑ x : S, |∫ s in t₀..t, Real.exp (-(t - s)) * E s x| := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, l1Norm_def]
    _ ≤ 1 * l1Norm (Δ t₀) + B + B := by
        refine add_le_add (add_le_add ?_ (hE_bd t ht)) hsum_int
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr ht.1))) (l1Norm_nonneg _)
    _ = l1Norm (Δ t₀) + 2 * B := by ring

omit [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] in
private theorem norm_toLp_one_eq_l1Norm_loc (v : S → ℝ) :
    ‖WithLp.toLp (1 : ℝ≥0∞) v‖ = l1Norm v := by
  rw [PiLp.norm_eq_sum (by simp), l1Norm_def]; simp

omit [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S]
  [BorelSpace S] in
private theorem toLp_one_harmonicInterp (u : ℕ → S → ℝ) (t : ℝ) :
    WithLp.toLp (1 : ℝ≥0∞) (harmonicInterp u t) =
      harmonicInterp (fun k ↦ WithLp.toLp (1 : ℝ≥0∞) (u k)) t := by
  by_cases ht : t ≤ 0
  · simp [harmonicInterp_of_nonpos _ ht]
  · push Not at ht; simp [harmonicInterp_of_nonneg _ ht.le]

private theorem blockEnd_eq_ite
    (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)
    (j : Fin (p.sub.lMax + 1)) :
    p.sub.blockEnd j = if j.1 < p.sub.lMax then ((j.1 : ℝ) + 1) * p.sub.cSub else p.pc.T := rfl

private theorem endIdx_eq_ite
    (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)
    (n : ℕ) (j : Fin (p.sub.lMax + 1)) :
    endIdx p n j = if j.1 < p.sub.lMax
      then stepIndex (harmonicTime n - p.pc.T + ((j.1 : ℝ) + 1) * p.sub.cSub) else n := rfl

/-- Single-block integral error decomposition and forcing bound for `controlledMacroPath` vs
`p.pc.M3` on `[j * cSub, blockEnd j]`. -/
private theorem block_error_eq_and_bound
    (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)
    {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) (ω : ℕ → S) :
    let t₀ : ℝ := (j.1 : ℝ) * p.sub.cSub
    let t₁ : ℝ := p.sub.blockEnd j
    let Δ : ℝ → S → ℝ := fun t x ↦
      probMass (controlledMacroPath p n ω t) x - probMass (p.pc.M3 t) x
    ∃ E : ℝ → S → ℝ,
      (∀ x : S, ContinuousOn (fun t ↦ E t x) (Set.Icc t₀ t₁)) ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ x : S, Δ t x = Δ t₀ x + E t x - ∫ s in t₀..t, Δ s x) ∧
      (blockGood p n j ω → ∀ t ∈ Set.Icc t₀ t₁, l1Norm (E t) ≤ (7 + p.sub.cSub) * p.ε₀) := by
  intro t₀ t₁ Δ
  let β : ProbabilityMeasure S := fstProb (p.sub.blockBeta j)
  let s₀ : ℝ := harmonicTime n - p.pc.T + t₀
  let u : ℕ → S → ℝ := fun k ↦ probVec (empiricalMeasure ω k)
  let v : ℕ → S → ℝ := fun k ↦ unitCoord (ω (k + 1))
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le
  have ht₀₁ : t₀ ≤ t₁ := by
    dsimp only [t₀, t₁]; rw [blockEnd_eq_ite]; split_ifs with hj
    · linarith [p.sub.cSub_pos]
    · have hj_eq : j.1 = p.sub.lMax := by omega
      rw [hj_eq]; linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos]
  have ht₁_sub_t₀ : t₁ - t₀ ≤ p.sub.cSub := by
    have := p.sub.blockEnd_le_succ_mul_cSub j; dsimp only [t₀, t₁]; linarith
  have hs₀_ge : harmonicTime n - p.pc.T ≤ s₀ := by dsimp [s₀]; linarith
  have htn_T_pos : 1 ≤ harmonicTime n - p.pc.T := by linarith [p.hn₁_T n hn]
  have hs₀_nn : 0 ≤ s₀ := by linarith
  let R₂ : ℝ → S → ℝ := fun t x ↦ -∫ s in s₀..(harmonicTime n - p.pc.T + t),
    (harmonicInterp u (leftGridTime s) x - harmonicInterp u s x)
  let R₃ : ℝ → S → ℝ := fun t x ↦ ∫ s in s₀..(harmonicTime n - p.pc.T + t),
    (v (stepIndex s) x - probMass β x)
  let E : ℝ → S → ℝ := fun t x ↦ R₂ t x + R₃ t x
  have hR₂_int : ∀ x : S, ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦ harmonicInterp u (leftGridTime s) x - harmonicInterp u s x) volume a b := by
    intro x a b
    have h1 : IntervalIntegrable (fun s ↦ harmonicInterp u (leftGridTime s) x) volume a b := by
      simpa [harmonicInterp_leftGridTime] using
        intervalIntegrable_comp_stepIndex (fun k ↦ u k x) a b
    have h2 : IntervalIntegrable (fun s ↦ harmonicInterp u s x) volume a b :=
      ((continuous_apply x).comp (continuous_harmonicInterp u)).intervalIntegrable a b
    exact h1.sub h2
  have hR₃_int : ∀ x : S, ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦ v (stepIndex s) x - probMass β x) volume a b := fun x a b ↦
    (intervalIntegrable_comp_stepIndex (fun k ↦ v k x) a b).sub intervalIntegrable_const
  have hE_cont : ∀ x : S, ContinuousOn (fun t ↦ E t x) (Set.Icc t₀ t₁) := fun x ↦ by
    have hs_le : s₀ ≤ harmonicTime n - p.pc.T + t₁ := by dsimp [s₀]; linarith
    have h1 : ContinuousOn (fun t ↦ R₂ t x) (Set.Icc t₀ t₁) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval
        (a := s₀) (b := harmonicTime n - p.pc.T + t₁)
        (by rw [Set.uIcc_of_le hs_le]
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs_le).mp (hR₂_int x _ _))
      have hcomp : ContinuousOn
          (fun t ↦ ∫ s in s₀..(harmonicTime n - p.pc.T + t),
            (harmonicInterp u (leftGridTime s) x - harmonicInterp u s x)) (Set.Icc t₀ t₁) :=
        hprim.comp (continuous_const.add continuous_id).continuousOn
          fun t (ht : t ∈ Set.Icc t₀ t₁) ↦ by
            rw [Set.uIcc_of_le hs_le]
            exact ⟨by dsimp [s₀]; linarith [ht.1], by linarith [ht.2]⟩
      exact hcomp.neg
    have h2 : ContinuousOn (fun t ↦ R₃ t x) (Set.Icc t₀ t₁) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval
        (a := s₀) (b := harmonicTime n - p.pc.T + t₁)
        (by rw [Set.uIcc_of_le hs_le]
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs_le).mp (hR₃_int x _ _))
      exact hprim.comp (continuous_const.add continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc t₀ t₁) ↦ by
          rw [Set.uIcc_of_le hs_le]
          exact ⟨by dsimp [s₀]; linarith [ht.1], by linarith [ht.2]⟩
    exact h1.add h2
  have hΔ_eq : ∀ t ∈ Set.Icc t₀ t₁, ∀ x : S, Δ t x = Δ t₀ x + E t x - ∫ s in t₀..t, Δ s x := by
    intro t ht x
    set s_b := harmonicTime n - p.pc.T + t
    have hs_b_nn : 0 ≤ s_b := by linarith [ht.1]
    have huv : ∀ k : ℕ, (fun k ↦ u k x) (k + 1) = (fun k ↦ u k x) k +
        ((k : ℝ) + 2)⁻¹ • ((fun k ↦ v k x) k - (fun k ↦ u k x) k) := fun k ↦ by
      have h := congrFun (probVec_empiricalMeasure_succ ω k) x
      simpa [u, v, smul_eq_mul] using h
    have hhi_b := harmonicInterp_eq_add_integral (u := fun k ↦ u k x) (v := fun k ↦ v k x)
      huv hs_b_nn
    have hhi_0 := harmonicInterp_eq_add_integral (u := fun k ↦ u k x) (v := fun k ↦ v k x)
      huv hs₀_nn
    have hcoord : ∀ r : ℝ, harmonicInterp (fun k ↦ u k x) r = harmonicInterp u r x := fun r ↦ by
      by_cases hr : r ≤ 0
      · simp [harmonicInterp_of_nonpos _ hr]
      · push Not at hr; simp [harmonicInterp_of_nonneg _ hr.le]
    rw [hcoord] at hhi_b hhi_0
    have hsub_hi : harmonicInterp u s_b x - harmonicInterp u s₀ x =
        ∫ s in s₀..s_b, (v (stepIndex s) x - harmonicInterp u (leftGridTime s) x) := by
      have hint_f : ∀ a b : ℝ, IntervalIntegrable
          (fun s ↦ v (stepIndex s) x - harmonicInterp (fun k ↦ u k x) (leftGridTime s))
          volume a b := fun a b ↦ by
        simpa [harmonicInterp_leftGridTime] using
          intervalIntegrable_comp_stepIndex (fun k ↦ v k x - u k x) a b
      have hdiff : harmonicInterp u s_b x - harmonicInterp u s₀ x =
          ∫ s in s₀..s_b,
            (v (stepIndex s) x - harmonicInterp (fun k ↦ u k x) (leftGridTime s)) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals (hint_f 0 s₀) (hint_f s₀ s_b)
        linarith
      rw [hdiff]; exact intervalIntegral.integral_congr fun s _ ↦ by rw [hcoord]
    have hmacro_eq : probMass (controlledMacroPath p n ω t) x -
        probMass (controlledMacroPath p n ω t₀) x =
        (t - t₀) * probMass β x - (∫ s in t₀..t, probMass (controlledMacroPath p n ω s) x) +
          E t x := by
      have hpm : ∀ r : ℝ,
          probMass (probHarmonicInterp (fun k ↦ empiricalMeasure ω k) r) x =
            harmonicInterp u r x := fun r ↦ congrFun (probVec_probHarmonicInterp _ r) x
      have hleft : probMass (controlledMacroPath p n ω t) x -
          probMass (controlledMacroPath p n ω t₀) x =
          harmonicInterp u s_b x - harmonicInterp u s₀ x := by
        simp [controlledMacroPath, s_b, s₀, hpm]
      have htrans : (∫ s in s₀..s_b, harmonicInterp u s x) =
          ∫ r in t₀..t, probMass (controlledMacroPath p n ω r) x := by
        have hcomp := intervalIntegral.integral_comp_add_left (fun s ↦ harmonicInterp u s x)
          (harmonicTime n - p.pc.T) (a := t₀) (b := t)
        simpa [s₀, s_b, controlledMacroPath, hpm] using hcomp.symm
      have hdecomp : (∫ s in s₀..s_b, (v (stepIndex s) x - harmonicInterp u (leftGridTime s) x)) =
          (∫ s in s₀..s_b, probMass β x) - (∫ s in s₀..s_b, harmonicInterp u s x) +
            R₂ t x + R₃ t x := by
        have h1 : IntervalIntegrable (fun s ↦ v (stepIndex s) x) volume s₀ s_b :=
          intervalIntegrable_comp_stepIndex (fun k ↦ v k x) s₀ s_b
        have h2 : IntervalIntegrable (fun s ↦ harmonicInterp u (leftGridTime s) x) volume s₀ s_b :=
          by simpa [harmonicInterp_leftGridTime] using
            intervalIntegrable_comp_stepIndex (fun k ↦ u k x) s₀ s_b
        have h3 : IntervalIntegrable (fun s ↦ harmonicInterp u s x) volume s₀ s_b :=
          ((continuous_apply x).comp (continuous_harmonicInterp u)).intervalIntegrable s₀ s_b
        have h4 : IntervalIntegrable (fun _ : ℝ ↦ probMass β x) volume s₀ s_b :=
          intervalIntegrable_const
        dsimp only [R₂, R₃]
        rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h2 h3,
          intervalIntegral.integral_sub h1 h4]
        ring
      rw [hleft, hsub_hi, hdecomp, intervalIntegral.integral_const, smul_eq_mul,
        show s_b - s₀ = t - t₀ by dsimp [s_b, s₀]; ring, htrans]
      dsimp only [E]; ring
    have hM3_diff : probMass (p.pc.M3 t) x - probMass (p.pc.M3 t₀) x =
        (t - t₀) * probMass β x - ∫ s in t₀..t, probMass (p.pc.M3 s) x := by
      have ht_nn : 0 ≤ t := ht₀_nn.trans ht.1
      have h1 := p.pc.hM3_eq t ht_nn x
      have h0 := p.pc.hM3_eq t₀ ht₀_nn x
      have hiη : IntegrableOn (fun s ↦ probMass (fstProb (p.pc.η3 s)) x) (Set.Icc 0 t) :=
        integrableOn_Icc_probMass (measurable_fstProb.comp p.pc.hη3_m) x 0 t
      have hiM : IntegrableOn (fun s ↦ probMass (p.pc.M3 s) x) (Set.Icc 0 t) :=
        ((continuous_probMass x).comp p.pc.hM3_c).continuousOn.integrableOn_Icc
      have hsubη := setIntegral_Icc_sub_Icc ht₀_nn ht.1 hiη
      have hsubM := setIntegral_Icc_sub_Icc ht₀_nn ht.1 hiM
      have hη_const : (∫ s in Set.Ioc t₀ t, probMass (fstProb (p.pc.η3 s)) x) =
          (t - t₀) * probMass β x := by
        have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc t₀ t →
            probMass (fstProb (p.pc.η3 s)) x = probMass β x := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs hmem
          have hs_ico : s ∈ Set.Ico t₀ t₁ :=
            ⟨hmem.1.le, (lt_of_le_of_ne hmem.2 hs).trans_le ht.2⟩
          rw [p.sub.eta3_const_subblock j hs_ico]; rfl
        rw [setIntegral_congr_ae measurableSet_Ioc hae, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le ht.1]
      have hM_int : (∫ s in Set.Ioc t₀ t, probMass (p.pc.M3 s) x) =
          ∫ s in t₀..t, probMass (p.pc.M3 s) x :=
        (intervalIntegral.integral_of_le ht.1).symm
      linarith
    have hΔ_int : ∫ s in t₀..t, Δ s x =
        (∫ s in t₀..t, probMass (controlledMacroPath p n ω s) x) -
          ∫ s in t₀..t, probMass (p.pc.M3 s) x :=
      intervalIntegral.integral_sub
        (((continuous_probMass x).comp
          (continuous_controlledMacroPath p n ω)).intervalIntegrable _ _)
        (((continuous_probMass x).comp p.pc.hM3_c).intervalIntegrable _ _)
    dsimp only [Δ]; linarith
  refine ⟨E, hE_cont, hΔ_eq, fun hbg t ht ↦ ?_⟩
  set s_b := harmonicTime n - p.pc.T + t
  have hs₀_le_sb : s₀ ≤ s_b := by dsimp [s₀, s_b]; linarith [ht.1]
  have hs_b_nn : 0 ≤ s_b := hs₀_nn.trans hs₀_le_sb
  have hm0_pos : (0 : ℝ) < (stepIndex (harmonicTime n - p.pc.T) : ℝ) := by
    have := p.hn₁_m0 n hn; exact_mod_cast (by omega : 0 < stepIndex (harmonicTime n - p.pc.T))
  have h2div_le : 2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2) ≤ p.ε₀ := by
    have h1 := p.hn₁_inv n hn
    have hle : 2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2) ≤
        4 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact hle.trans h1
  -- Bound on l1Norm (R₂ t) ≤ ε₀
  have hR₂_bd : l1Norm (R₂ t) ≤ p.ε₀ := by
    let uLp : ℕ → PiLp 1 (fun _ : S ↦ ℝ) := fun k ↦ WithLp.toLp 1 (u k)
    have huLp : ∀ k, ‖uLp (k + 1) - uLp k‖ ≤ ((2 : ℝ≥0) : ℝ) / ((k : ℝ) + 2) := fun k ↦ by
      change ‖WithLp.toLp (1 : ℝ≥0∞) (u (k + 1) - u k)‖ ≤ _
      rw [norm_toLp_one_eq_l1Norm_loc]
      exact l1Dist_empiricalMeasure_succ_le ω k
    have hpt : ∀ s ∈ Set.Icc s₀ s_b,
        l1Norm (fun x ↦ harmonicInterp u (leftGridTime s) x - harmonicInterp u s x) ≤
          2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2) := fun s hs ↦ by
      have h1 := norm_harmonicInterp_leftGridTime_sub_le_of_le (u := uLp) (C := 2) huLp
        (hs₀_ge.trans hs.1)
      have h2 : harmonicInterp uLp (leftGridTime s) - harmonicInterp uLp s =
          WithLp.toLp 1 (fun x ↦ harmonicInterp u (leftGridTime s) x - harmonicInterp u s x) := by
        rw [← toLp_one_harmonicInterp, ← toLp_one_harmonicInterp]; rfl
      rw [h2, norm_toLp_one_eq_l1Norm_loc] at h1; exact h1
    have hsum_int : IntervalIntegrable
        (fun s ↦ ∑ x : S, |harmonicInterp u (leftGridTime s) x - harmonicInterp u s x|)
        volume s₀ s_b :=
      intervalIntegrable_finset_sum_loc Finset.univ fun x _ ↦ (hR₂_int x s₀ s_b).abs
    have hR₂_le : l1Norm (R₂ t) ≤
        (t - t₀) * (2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2)) := by
      rw [l1Norm_def]
      calc ∑ x : S, |R₂ t x|
          = ∑ x : S, |∫ s in s₀..s_b,
              (harmonicInterp u (leftGridTime s) x - harmonicInterp u s x)| :=
            Finset.sum_congr rfl fun x _ ↦ abs_neg _
        _ ≤ ∑ x : S, ∫ s in s₀..s_b,
              |harmonicInterp u (leftGridTime s) x - harmonicInterp u s x| :=
            Finset.sum_le_sum fun x _ ↦ intervalIntegral.abs_integral_le_integral_abs hs₀_le_sb
        _ = ∫ s in s₀..s_b, ∑ x : S,
              |harmonicInterp u (leftGridTime s) x - harmonicInterp u s x| :=
            (intervalIntegral_finset_sum_loc Finset.univ fun x _ ↦ (hR₂_int x s₀ s_b).abs).symm
        _ ≤ ∫ _s in s₀..s_b, (2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2)) :=
            intervalIntegral.integral_mono_on hs₀_le_sb hsum_int intervalIntegrable_const
              fun s hs ↦ by simpa [l1Norm_def] using hpt s hs
        _ = (t - t₀) * (2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show s_b - s₀ = t - t₀ by dsimp [s_b, s₀]; ring]
    have hc_le_m0 : p.sub.cSub * (2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2)) ≤ p.ε₀ := by
      have hk := p.hn₁_kStar_m0 n hn
      have hcmax : p.sub.cSub ≤ max (p.kStar : ℝ) (max p.sub.cSub 1) :=
        (le_max_left _ _).trans (le_max_right _ _)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [p.hε₀_pos, p.sub.cSub_pos]
    exact hR₂_le.trans ((mul_le_mul_of_nonneg_right ((sub_le_sub_right ht.2 t₀).trans ht₁_sub_t₀)
      (by positivity)).trans hc_le_m0)
  -- Bound on l1Norm (R₃ t) ≤ (6 + cSub) * ε₀ on blockGood p n j ω
  have hR₃_bd : l1Norm (R₃ t) ≤ (6 + p.sub.cSub) * p.ε₀ := by
    let w : ℕ → PiLp 1 (fun _ : S ↦ ℝ) := fun k ↦
      WithLp.toLp 1 (unitCoord (ω k) - probVec β)
    have hw_norm : ∀ k, ‖w k‖ ≤ 2 := fun k ↦ by
      rw [norm_toLp_one_eq_l1Norm_loc, ← probVec_diracProba]
      exact l1Dist_le_two (diracProba (ω k)) β
    have hR₃_norm_eq : ∀ a b : ℝ,
        l1Norm (fun x ↦ ∫ s in a..b, (v (stepIndex s) x - probMass β x)) =
          ‖∫ s in a..b, w (stepIndex s + 1)‖ := fun a b ↦ by
      have hint_w : IntervalIntegrable (fun s ↦ w (stepIndex s + 1)) volume a b :=
        intervalIntegrable_comp_stepIndex (fun k ↦ w (k + 1)) a b
      rw [← norm_toLp_one_eq_l1Norm_loc]
      congr 1; ext x
      rw [WithLp.ofLp_toLp]
      exact ContinuousLinearMap.intervalIntegral_comp_comm
        (PiLp.proj (𝕜 := ℝ) (1 : ℝ≥0∞) (fun _ : S ↦ ℝ) x) hint_w
    have hnorm_le_two_mul : ∀ {a b : ℝ}, a ≤ b →
        ‖∫ s in a..b, w (stepIndex s + 1)‖ ≤ 2 * (b - a) := fun {a b} hab ↦ by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 2)
        (f := fun s ↦ w (stepIndex s + 1)) (fun s _ ↦ hw_norm _)
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h; linarith
    rw [show l1Norm (R₃ t) = ‖∫ s in s₀..s_b, w (stepIndex s + 1)‖ from hR₃_norm_eq s₀ s_b]
    by_cases ht_small : t ≤ t₀ + p.ε₀
    · calc ‖∫ s in s₀..s_b, w (stepIndex s + 1)‖
          ≤ 2 * (s_b - s₀) := hnorm_le_two_mul hs₀_le_sb
        _ = 2 * (t - t₀) := by dsimp [s_b, s₀]; ring
        _ ≤ 2 * p.ε₀ := by linarith
        _ ≤ (6 + p.sub.cSub) * p.ε₀ := by nlinarith [p.hε₀_pos, p.sub.cSub_pos]
    · push Not at ht_small
      have hsε_le : s₀ + p.ε₀ ≤ s_b := by dsimp [s₀, s_b]; linarith
      have hi_w : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ w (stepIndex s + 1)) volume a b :=
        fun a b ↦ intervalIntegrable_comp_stepIndex (fun k ↦ w (k + 1)) a b
      have hsplit1 : (∫ s in s₀..s_b, w (stepIndex s + 1)) =
          (∫ s in s₀..(s₀ + p.ε₀), w (stepIndex s + 1)) +
            ∫ s in (s₀ + p.ε₀)..s_b, w (stepIndex s + 1) :=
        (intervalIntegral.integral_add_adjacent_intervals (hi_w _ _) (hi_w _ _)).symm
      have hP1 : ‖∫ s in s₀..(s₀ + p.ε₀), w (stepIndex s + 1)‖ ≤ 2 * p.ε₀ := by
        simpa using hnorm_le_two_mul (by linarith [p.hε₀_pos] : s₀ ≤ s₀ + p.ε₀)
      set N : ℕ := pIdx p n j + 1
      have hN_eq : stepIndex (s₀ + p.ε₀) + 1 = N := rfl
      have hsε_lt_tN : s₀ + p.ε₀ < harmonicTime N := by
        rw [← hN_eq]; exact lt_harmonicTime_stepIndex_succ (s₀ + p.ε₀)
      have hm0_le_pIdx : stepIndex (harmonicTime n - p.pc.T) ≤ pIdx p n j :=
        (mIdx_zero_eq p n ▸ mIdx_mono p n (Fin.zero_le j)).trans
          (by have := mIdx_add_kStar_succ_le_pIdx p hn j; omega)
      have hP2_len : harmonicTime N - (s₀ + p.ε₀) ≤
          ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2)⁻¹ := by
        have h1 : harmonicTime (pIdx p n j) ≤ s₀ + p.ε₀ :=
          harmonicTime_stepIndex_le (by linarith [p.hε₀_pos])
        have h2 : harmonicTime N - harmonicTime (pIdx p n j) = ((pIdx p n j : ℝ) + 2)⁻¹ := by
          dsimp [N]; rw [harmonicTime_succ]; ring
        have h3 : ((pIdx p n j : ℝ) + 2)⁻¹ ≤ ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 2)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm0_le_pIdx 2)
        linarith
      by_cases hsb_lt_N : s_b < harmonicTime N
      · have hP2' : ‖∫ s in (s₀ + p.ε₀)..s_b, w (stepIndex s + 1)‖ ≤ p.ε₀ :=
          (hnorm_le_two_mul hsε_le).trans <|
            (mul_le_mul_of_nonneg_left (by linarith : s_b - (s₀ + p.ε₀) ≤
              harmonicTime N - (s₀ + p.ε₀)) zero_le_two).trans <|
            (mul_le_mul_of_nonneg_left hP2_len zero_le_two).trans <| by
              rw [← div_eq_mul_inv]; exact h2div_le
        calc ‖∫ s in s₀..s_b, w (stepIndex s + 1)‖
            ≤ ‖∫ s in s₀..(s₀ + p.ε₀), w (stepIndex s + 1)‖ +
                ‖∫ s in (s₀ + p.ε₀)..s_b, w (stepIndex s + 1)‖ := hsplit1 ▸ norm_add_le _ _
          _ ≤ 2 * p.ε₀ + p.ε₀ := add_le_add hP1 hP2'
          _ ≤ (6 + p.sub.cSub) * p.ε₀ := by nlinarith [p.hε₀_pos, p.sub.cSub_pos]
      · push Not at hsb_lt_N
        have hN_le_sb : N ≤ stepIndex s_b := by
          rw [← stepIndex_harmonicTime N]; exact stepIndex_mono hsb_lt_N
        have hN_le_end1 : N ≤ endIdx p n j - 1 := by
          have := pIdx_add_kStar_succ_le_endIdx p hn j; have := p.hkStar_ge1; omega
        set M' : ℕ := min (stepIndex s_b) (endIdx p n j - 1)
        have hNM' : N ≤ M' := le_min hN_le_sb hN_le_end1
        have htM'_le_sb : harmonicTime M' ≤ s_b :=
          (harmonicTime_mono (min_le_left _ _)).trans (harmonicTime_stepIndex_le hs_b_nn)
        have hsplit2 : (∫ s in (s₀ + p.ε₀)..s_b, w (stepIndex s + 1)) =
            (∫ s in (s₀ + p.ε₀)..harmonicTime N, w (stepIndex s + 1)) +
              ((∫ s in harmonicTime N..harmonicTime M', w (stepIndex s + 1)) +
                ∫ s in harmonicTime M'..s_b, w (stepIndex s + 1)) := by
          rw [intervalIntegral.integral_add_adjacent_intervals (hi_w _ _) (hi_w _ _),
            intervalIntegral.integral_add_adjacent_intervals (hi_w _ _) (hi_w _ _)]
        have hP2 : ‖∫ s in (s₀ + p.ε₀)..harmonicTime N, w (stepIndex s + 1)‖ ≤ p.ε₀ :=
          (hnorm_le_two_mul hsε_lt_tN.le).trans <|
            (mul_le_mul_of_nonneg_left hP2_len zero_le_two).trans <| by
              rw [← div_eq_mul_inv]; exact h2div_le
        -- Piece 3: Cesaro-to-harmonic summation by parts on [t_N, t_{M'}]
        have hP3 : ‖∫ s in harmonicTime N..harmonicTime M', w (stepIndex s + 1)‖ ≤
            (2 + p.sub.cSub) * p.ε₀ := by
          rw [integral_comp_stepIndex_harmonicTime hNM' (fun k ↦ w (k + 1))]
          have hmN : mIdx p n j ≤ N := by
            have := mIdx_add_kStar_succ_le_pIdx p hn j; omega
          have hV : ∀ r ≤ M' - N, ‖cesaroShiftAvg w (mIdx p n j) N r‖ ≤ p.ε₀ := fun r hr ↦ by
            refine (norm_cesaroShiftAvg_le w hmN r).trans ?_
            set d : ℕ := N - mIdx p n j + r with hd_def
            have hd_ge : p.kStar ≤ d := by
              have := mIdx_add_kStar_succ_le_pIdx p hn j; dsimp [d, N]; omega
            have hd_le : d ≤ endIdx p n j - 1 - mIdx p n j := by
              have hM'_le : M' ≤ endIdx p n j - 1 := min_le_right _ _
              dsimp [d]; omega
            have hgood_d : l1Dist (empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) d) β ≤ p.ε₀ :=
              not_lt.mp fun hgt ↦ hbg ⟨d, hd_ge, hd_le, hgt⟩
            have havg_eq : (((N - mIdx p n j + r + 1 : ℕ) : ℝ)⁻¹) •
                ∑ k ∈ Finset.Icc (mIdx p n j) (N + r), w k =
                WithLp.toLp 1 (probVec (empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) d) -
                  probVec β) := by
              have hIcc_eq : ∑ k ∈ Finset.Icc (mIdx p n j) (N + r), w k =
                  ∑ i ∈ Finset.range (d + 1), w (mIdx p n j + i) := by
                refine Finset.sum_bij (fun k _ ↦ k - mIdx p n j) ?_ ?_ ?_ ?_
                · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; dsimp [d]; omega
                · intro k₁ hk₁ k₂ hk₂ heq
                  rw [Finset.mem_Icc] at hk₁ hk₂; omega
                · intro i hi; rw [Finset.mem_range] at hi
                  exact ⟨mIdx p n j + i,
                    Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by dsimp [d] at hi; omega⟩,
                    Nat.add_sub_cancel_left _ _⟩
                · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
              rw [hIcc_eq, ← hd_def]
              ext x
              simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
                Pi.sub_apply, smul_eq_mul, w, probVec_apply]
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)),
                one_mul, probMass_empiricalMeasure]
              congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [unitCoord_apply]; by_cases hEq : ω (mIdx p n j + i) = x
              · simp [hEq]
              · simp [hEq, Ne.symm hEq]
            rw [havg_eq, norm_toLp_one_eq_l1Norm_loc]
            exact hgood_d
          have htime_le : harmonicTime M' - harmonicTime N ≤ p.sub.cSub := by
            have h1 : harmonicTime M' ≤ s_b := htM'_le_sb
            have h2 : s₀ + p.ε₀ < harmonicTime N := hsε_lt_tN
            have h3 : s_b - s₀ = t - t₀ := by dsimp [s_b, s₀]; ring
            linarith [p.hε₀_pos, ht.2, ht₁_sub_t₀]
          calc ‖∑ k ∈ Finset.Ico N M', ((k : ℝ) + 2)⁻¹ • w (k + 1)‖
              ≤ p.ε₀ * (2 + (harmonicTime M' - harmonicTime N)) :=
                norm_sum_Ico_inv_smul_succ_le hmN hNM' hV
            _ ≤ p.ε₀ * (2 + p.sub.cSub) :=
                mul_le_mul_of_nonneg_left (by linarith) p.hε₀_pos.le
            _ = (2 + p.sub.cSub) * p.ε₀ := mul_comm _ _
        -- Piece 4: tail [t_{M'}, s_b]
        have hP4 : ‖∫ s in harmonicTime M'..s_b, w (stepIndex s + 1)‖ ≤ p.ε₀ := by
          have hsb_le_end : stepIndex s_b ≤ endIdx p n j := by
            rw [endIdx_eq_ite]; split_ifs with hj
            · exact stepIndex_mono (by
                have ht1_eq : t₁ = ((j.1 : ℝ) + 1) * p.sub.cSub := by
                  dsimp only [t₁]; rw [blockEnd_eq_ite]; simp [hj]
                dsimp [s_b]; linarith [ht.2, ht1_eq])
            · rw [← stepIndex_harmonicTime n]
              exact stepIndex_mono (by
                have ht1_eq : t₁ = p.pc.T := by
                  dsimp only [t₁]; rw [blockEnd_eq_ite]; simp [hj]
                dsimp [s_b]; linarith [ht.2, ht1_eq])
          have hsb_sub_tM' : s_b - harmonicTime M' ≤
              2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1) := by
            have hm0_le_M' : stepIndex (harmonicTime n - p.pc.T) ≤ M' :=
              hm0_le_pIdx.trans ((Nat.le_succ _).trans hNM')
            have hstep1 : s_b - harmonicTime (stepIndex s_b) ≤
                ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)⁻¹ := by
              have hlt := sub_leftGridTime_lt s_b
              rw [leftGridTime_def] at hlt
              have hm0_sb : stepIndex (harmonicTime n - p.pc.T) ≤ stepIndex s_b :=
                hm0_le_M'.trans (min_le_left _ _)
              have hinv : ((stepIndex s_b : ℝ) + 2)⁻¹ ≤
                  ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)⁻¹ :=
                inv_anti₀ (by positivity) (by
                  have : (stepIndex (harmonicTime n - p.pc.T) : ℝ) ≤ (stepIndex s_b : ℝ) :=
                    Nat.cast_le.mpr hm0_sb
                  linarith)
              exact hlt.le.trans hinv
            by_cases hcase : stepIndex s_b ≤ endIdx p n j - 1
            · have hM'_eq : M' = stepIndex s_b := min_eq_left hcase
              rw [hM'_eq]
              exact hstep1.trans (by
                rw [div_eq_mul_inv]
                linarith [inv_pos.mpr (by positivity :
                  (0 : ℝ) < (stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)])
            · have hsb_eq : stepIndex s_b = endIdx p n j := by omega
              have hM'_eq : M' = endIdx p n j - 1 := min_eq_right (by omega)
              have hend_ge1 : 1 ≤ endIdx p n j := by have := mIdx_lt_endIdx p hn j; omega
              have hsb_succ : stepIndex s_b = M' + 1 := by omega
              have hgap : harmonicTime (stepIndex s_b) - harmonicTime M' =
                  ((M' : ℝ) + 2)⁻¹ := by
                rw [hsb_succ, harmonicTime_succ]; ring
              have hgap_le : ((M' : ℝ) + 2)⁻¹ ≤
                  ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)⁻¹ :=
                inv_anti₀ (by positivity) (by
                  have : (stepIndex (harmonicTime n - p.pc.T) : ℝ) ≤ (M' : ℝ) :=
                    Nat.cast_le.mpr hm0_le_M'
                  linarith)
              rw [show s_b - harmonicTime M' =
                (s_b - harmonicTime (stepIndex s_b)) +
                  (harmonicTime (stepIndex s_b) - harmonicTime M') by ring, hgap]
              calc (s_b - harmonicTime (stepIndex s_b)) + ((M' : ℝ) + 2)⁻¹
                  ≤ ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)⁻¹ +
                      ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)⁻¹ :=
                    add_le_add hstep1 hgap_le
                _ = 2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1) := by ring
          calc ‖∫ s in harmonicTime M'..s_b, w (stepIndex s + 1)‖
              ≤ 2 * (s_b - harmonicTime M') := hnorm_le_two_mul htM'_le_sb
            _ ≤ 2 * (2 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hsb_sub_tM' zero_le_two
            _ = 4 / ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1) := by ring
            _ ≤ p.ε₀ := p.hn₁_inv n hn
        calc ‖∫ s in s₀..s_b, w (stepIndex s + 1)‖
            ≤ ‖∫ s in s₀..(s₀ + p.ε₀), w (stepIndex s + 1)‖ +
                ‖∫ s in (s₀ + p.ε₀)..s_b, w (stepIndex s + 1)‖ := hsplit1 ▸ norm_add_le _ _
          _ ≤ 2 * p.ε₀ + (‖∫ s in (s₀ + p.ε₀)..harmonicTime N, w (stepIndex s + 1)‖ +
                (‖∫ s in harmonicTime N..harmonicTime M', w (stepIndex s + 1)‖ +
                  ‖∫ s in harmonicTime M'..s_b, w (stepIndex s + 1)‖)) := by
              refine add_le_add hP1 ?_
              rw [hsplit2]
              exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
          _ ≤ 2 * p.ε₀ + (p.ε₀ + ((2 + p.sub.cSub) * p.ε₀ + p.ε₀)) :=
              add_le_add_right (add_le_add hP2 (add_le_add hP3 hP4)) _
          _ = (6 + p.sub.cSub) * p.ε₀ := by ring
  calc l1Norm (E t) ≤ l1Norm (R₂ t) + l1Norm (R₃ t) := l1Norm_add_le _ _
    _ ≤ p.ε₀ + (6 + p.sub.cSub) * p.ε₀ := add_le_add hR₂_bd hR₃_bd
    _ = (7 + p.sub.cSub) * p.ε₀ := by ring

end BlockForcing

/-! ### 3. Section 6.2 Convergence Lemmas and Corollary 6.5 -/

section ConvergenceTheorems

variable (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

/-- Deterministic initial-time proximity: on `phase1Good ∧ phase2Good`,
$\|\hat M^n(0) - q\| < 3 \varepsilon_0$. -/
theorem l1Dist_controlledMacroPath_zero_lt {n : ℕ} (hn : p.n₁ ≤ n) {ω : ℕ → S}
    (h1 : phase1Good p ω) (h2 : phase2Good p n ω) :
    l1Dist (controlledMacroPath p n ω 0) p.pc.q < 3 * p.ε₀ := by
  set m0 : ℕ := mIdx p n ⟨0, Nat.succ_pos _⟩
  have hm0_eq : m0 = stepIndex (harmonicTime n - p.pc.T) := mIdx_zero_eq p n
  have hm0_ge : p.r₁ + p.k₁ + 2 ≤ m0 := r1_add_k1_add_two_le_mIdx p hn ⟨0, Nat.succ_pos _⟩
  have h1_lt : firstGoodIdx p ω < p.r₁ := firstGoodIdx_lt_r1 p h1
  have hdist_q : l1Dist (empiricalMeasure ω (m0 - 1)) p.pc.q ≤ 2 * p.ε₀ :=
    not_lt.mp fun hgt ↦ h2 ⟨m0 - 1, by omega, le_rfl, hgt⟩
  have hstep1 : l1Dist (controlledMacroPath p n ω 0) (empiricalMeasure ω m0) <
      2 / ((m0 : ℝ) + 2) := by
    rw [controlledMacroPath_zero,
      ← probHarmonicInterp_harmonicTime (fun k ↦ empiricalMeasure ω k) m0]
    have hlip := l1Dist_probHarmonicInterp_le (u := fun k ↦ empiricalMeasure ω k) (C := 2)
      (fun k ↦ l1Dist_empiricalMeasure_succ_le ω k) (harmonicTime m0) (harmonicTime n - p.pc.T)
    have hnn : 0 ≤ harmonicTime n - p.pc.T - harmonicTime m0 :=
      sub_nonneg.mpr (hm0_eq ▸ harmonicTime_stepIndex_le (by linarith [p.hn₁_T n hn]))
    have hlt := hm0_eq ▸ sub_leftGridTime_lt (harmonicTime n - p.pc.T)
    rw [leftGridTime_def, ← hm0_eq] at hlt
    rw [abs_of_nonneg hnn] at hlip
    calc l1Dist _ _ ≤ 2 * (harmonicTime n - p.pc.T - harmonicTime m0) := hlip
      _ < 2 * ((m0 : ℝ) + 2)⁻¹ := mul_lt_mul_of_pos_left hlt two_pos
      _ = 2 / ((m0 : ℝ) + 2) := by ring
  have hstep2 : l1Dist (empiricalMeasure ω m0) (empiricalMeasure ω (m0 - 1)) ≤
      2 / ((m0 : ℝ) + 1) := by
    have h := l1Dist_empiricalMeasure_succ_le ω (m0 - 1)
    have heq1 : m0 - 1 + 1 = m0 := by omega
    have heq2 : ((m0 - 1 : ℕ) : ℝ) + 2 = (m0 : ℝ) + 1 := by
      have : (m0 - 1 : ℕ) + 1 = m0 := by omega
      have hcast : ((m0 - 1 : ℕ) : ℝ) + 1 = (m0 : ℝ) := by exact_mod_cast this
      linarith
    rwa [heq1, heq2] at h
  have h4 : 2 / ((m0 : ℝ) + 2) + 2 / ((m0 : ℝ) + 1) ≤ p.ε₀ := by
    have hinv_le : 2 / ((m0 : ℝ) + 2) ≤ 2 / ((m0 : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
    have hinv4 := hm0_eq ▸ p.hn₁_inv n hn
    linarith [show 2 / ((m0 : ℝ) + 1) + 2 / ((m0 : ℝ) + 1) = 4 / ((m0 : ℝ) + 1) by ring]
  have htri1 := l1Dist_triangle (controlledMacroPath p n ω 0) (empiricalMeasure ω m0) p.pc.q
  have htri2 := l1Dist_triangle (empiricalMeasure ω m0) (empiricalMeasure ω (m0 - 1)) p.pc.q
  linarith

/-- **Lemma 6.2 (`\label{lem:initest}`, `main.tex:1979-2043`)**: for all $n \ge n_1$,
$P(\|\hat M^n(0) - q\| \ge 3 \varepsilon_0) \le 3 \varepsilon_1$. -/
theorem prob_controlledMacroPath_zero_ge_le {n : ℕ} (hn : p.n₁ ≤ n) :
    (constructedLaw p n).real {ω | 3 * p.ε₀ ≤ l1Dist (controlledMacroPath p n ω 0) p.pc.q} ≤
      3 * p.ε₁ := by
  have hsub : {ω : ℕ → S | 3 * p.ε₀ ≤ l1Dist (controlledMacroPath p n ω 0) p.pc.q} ⊆
      {ω | ¬ goodEvent p n ω} := fun ω hge hgood ↦
    (l1Dist_controlledMacroPath_zero_lt p hn hgood.1 hgood.2.1).not_ge hge
  exact (measureReal_mono hsub).trans (prob_not_goodEvent_le p hn)

/-- **Lemma 6.3 (`\label{lem:firint}`, `main.tex:2068-2173`)**: for all $n \ge n_1$,
$P(\sup_{t \in [0, c_{\mathrm{sub}}]} \|\hat M^n(t) - \hat M^3(t)\| \ge d_1 \varepsilon_0) \le
d_2 \varepsilon_1$. -/
theorem prob_sup_l1Dist_firstBlock_le {n : ℕ} (hn : p.n₁ ≤ n) :
    (constructedLaw p n).real {ω | p.d₁ * p.ε₀ ≤
      supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.sub.cSub} ≤ p.d₂ * p.ε₁ := by
  let j₀ : Fin (p.sub.lMax + 1) := ⟨0, Nat.succ_pos _⟩
  have hbend : p.sub.blockEnd j₀ = p.sub.cSub := by
    have h0lt : j₀.1 < p.sub.lMax := p.sub.one_le_lMax
    rw [blockEnd_eq_ite]; simp [j₀, h0lt]
  have hsub : {ω : ℕ → S | p.d₁ * p.ε₀ ≤
        supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.sub.cSub} ⊆
      {ω | ¬ goodEvent p n ω} := by
    intro ω hge hgood
    have hlt := supL1DistOn_lt_of_continuous (continuous_controlledMacroPath p n ω) p.pc.hM3_c
      p.sub.cSub_pos.le (B := p.d₁ * p.ε₀) ?_
    · exact hlt.not_ge hge
    · obtain ⟨E, _, hΔ_eq, hE_bd⟩ := block_error_eq_and_bound p hn j₀ ω
      have hE_good := hE_bd (hgood.2.2 j₀)
      have h0_lt : l1Dist (controlledMacroPath p n ω 0) (p.pc.M3 0) < 3 * p.ε₀ := by
        rw [p.pc.hM3_zero]; exact l1Dist_controlledMacroPath_zero_lt p hn hgood.1 hgood.2.1
      let g : ℝ → ℝ := fun t ↦ l1Dist (controlledMacroPath p n ω t) (p.pc.M3 t)
      have hg_cont : ContinuousOn g (Set.Icc 0 p.sub.cSub) :=
        (continuous_l1Dist_comp (continuous_controlledMacroPath p n ω) p.pc.hM3_c).continuousOn
      have hg_gron : ∀ t ∈ Set.Icc (0 : ℝ) p.sub.cSub,
          g t ≤ (10 + p.sub.cSub) * p.ε₀ + ∫ s in Set.Icc (0 : ℝ) t, g s := by
        intro t ht
        have ht' : t ∈ Set.Icc ((j₀.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j₀) := by
          rw [hbend]; simpa [j₀] using ht
        have hΔ_int : ∀ x : S,
            IntegrableOn (fun s ↦ probMass (controlledMacroPath p n ω s) x - probMass (p.pc.M3 s) x)
              (Set.Icc 0 t) := fun x ↦
          (((continuous_probMass x).comp (continuous_controlledMacroPath p n ω)).sub
            ((continuous_probMass x).comp p.pc.hM3_c)).continuousOn.integrableOn_Icc
        dsimp only [g]; rw [l1Dist_eq_sum]
        calc ∑ x : S, |probMass (controlledMacroPath p n ω t) x - probMass (p.pc.M3 t) x|
            ≤ ∑ x : S, (|probMass (controlledMacroPath p n ω 0) x - probMass (p.pc.M3 0) x| +
                |E t x| + ∫ s in Set.Icc (0 : ℝ) t,
                  |probMass (controlledMacroPath p n ω s) x - probMass (p.pc.M3 s) x|) :=
              Finset.sum_le_sum fun x _ ↦ by
                have h1 := hΔ_eq t ht' x
                simp only [j₀, Nat.cast_zero, zero_mul] at h1
                rw [h1, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
                calc |probMass (controlledMacroPath p n ω 0) x - probMass (p.pc.M3 0) x + E t x -
                        ∫ s in Set.Icc (0 : ℝ) t,
                          (probMass (controlledMacroPath p n ω s) x - probMass (p.pc.M3 s) x)|
                    ≤ |probMass (controlledMacroPath p n ω 0) x - probMass (p.pc.M3 0) x + E t x| +
                        |∫ s in Set.Icc (0 : ℝ) t,
                          (probMass (controlledMacroPath p n ω s) x - probMass (p.pc.M3 s) x)| :=
                      abs_sub _ _
                  _ ≤ |probMass (controlledMacroPath p n ω 0) x - probMass (p.pc.M3 0) x| +
                        |E t x| + ∫ s in Set.Icc (0 : ℝ) t,
                          |probMass (controlledMacroPath p n ω s) x - probMass (p.pc.M3 s) x| :=
                      add_le_add (abs_add_le _ _) (by
                        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                          (f := fun s ↦ probMass (controlledMacroPath p n ω s) x -
                            probMass (p.pc.M3 s) x) (μ := volume.restrict (Set.Icc 0 t)))
          _ = l1Dist (controlledMacroPath p n ω 0) (p.pc.M3 0) + l1Norm (E t) +
                ∫ s in Set.Icc (0 : ℝ) t, g s := by
              simp only [Finset.sum_add_distrib, ← l1Dist_eq_sum, ← l1Norm_def]
              congr 1
              rw [← integral_finset_sum_prob Finset.univ fun x _ ↦ (hΔ_int x).abs]
              exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ (l1Dist_eq_sum _ _).symm
          _ ≤ (10 + p.sub.cSub) * p.ε₀ + ∫ s in Set.Icc (0 : ℝ) t, g s := by
              have hEt := hE_good t ht'
              linarith
      intro t ht
      have hB_nn : 0 ≤ (10 + p.sub.cSub) * p.ε₀ :=
        mul_nonneg (by linarith [p.sub.cSub_pos]) p.hε₀_pos.le
      have hgr := gronwall_integral_le p.sub.cSub_pos.le hB_nn hg_cont hg_gron t ht
      have hstrict : (10 + p.sub.cSub) * p.ε₀ * Real.exp p.sub.cSub < p.d₁ * p.ε₀ := by
        rw [p.hd₁_eq]
        have hexp_pos := Real.exp_pos p.sub.cSub
        nlinarith [p.hε₀_pos]
      exact hgr.trans_lt hstrict
  calc (constructedLaw p n).real _ ≤ (constructedLaw p n).real {ω | ¬ goodEvent p n ω} :=
        measureReal_mono hsub
    _ ≤ 3 * p.ε₁ := prob_not_goodEvent_le p hn
    _ ≤ p.d₂ * p.ε₁ := by rw [p.hd₂_eq]; linarith [p.hε₁_pos]

/-- **Lemma 6.4 (`\label{lem:recstep}`, `main.tex:2180-2243`)**: inductive block-recursion step
using variation of constants on block `i` (`i ≤ lMax`). -/
theorem prob_sup_l1Dist_rec_step {n : ℕ} (hn : p.n₁ ≤ n) {i : ℕ} (hi₂ : i ≤ p.sub.lMax)
    {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hprev : (constructedLaw p n).real {ω | a₁ * p.ε₀ ≤
      supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 ((i : ℝ) * p.sub.cSub)} ≤ a₂ * p.ε₁) :
    (constructedLaw p n).real {ω | (a₁ + p.b₁_adj) * p.ε₀ ≤
      supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0
        (min (((i : ℝ) + 1) * p.sub.cSub) p.pc.T)} ≤ (2 * a₂ + 3) * p.ε₁ := by
  let j : Fin (p.sub.lMax + 1) := ⟨i, Nat.lt_succ_of_le hi₂⟩
  have hmin_eq : min (((i : ℝ) + 1) * p.sub.cSub) p.pc.T = p.sub.blockEnd j := by
    rw [blockEnd_eq_ite]; dsimp only [j]
    split_ifs with hlt
    · exact min_eq_left (by
        have h1 : (i : ℝ) + 1 ≤ (p.sub.lMax : ℝ) := by exact_mod_cast hlt
        have h2 := mul_le_mul_of_nonneg_right h1 p.sub.cSub_pos.le
        linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos])
    · have hi_eq : i = p.sub.lMax := by omega
      rw [hi_eq]
      exact min_eq_right (by linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_le_cSub])
  rw [hmin_eq]
  have ht₀_nn : 0 ≤ (i : ℝ) * p.sub.cSub := mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le
  have ht₀₁ : (i : ℝ) * p.sub.cSub ≤ p.sub.blockEnd j := by
    rw [blockEnd_eq_ite]; dsimp only [j]; split_ifs with hlt
    · linarith [p.sub.cSub_pos]
    · have hi_eq : i = p.sub.lMax := by omega
      rw [hi_eq]; linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos]
  have hsub : {ω : ℕ → S | (a₁ + p.b₁_adj) * p.ε₀ ≤
        supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 (p.sub.blockEnd j)} ⊆
      {ω | a₁ * p.ε₀ ≤ supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 ((i : ℝ) * p.sub.cSub)} ∪
        {ω | ¬ goodEvent p n ω} := by
    intro ω hge
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
    obtain ⟨hsup_prev, hgood⟩ := hnot
    have hlt := supL1DistOn_lt_of_continuous (continuous_controlledMacroPath p n ω) p.pc.hM3_c
      (ht₀_nn.trans ht₀₁) (B := (a₁ + p.b₁_adj) * p.ε₀) ?_
    · exact hlt.not_ge hge
    · obtain ⟨E, hE_cont, hΔ_eq, hE_bd⟩ := block_error_eq_and_bound p hn j ω
      have hE_good := hE_bd (hgood.2.2 j)
      have hb₁_pos : 0 < p.b₁_adj := by rw [p.hb₁_eq]; linarith [p.sub.cSub_pos]
      intro t ht
      by_cases htle : t ≤ (i : ℝ) * p.sub.cSub
      · exact ((l1Dist_le_supL1DistOn ⟨ht.1, htle⟩).trans_lt hsup_prev).trans
          (by nlinarith [p.hε₀_pos])
      · push Not at htle
        let Δ : ℝ → S → ℝ := fun s x ↦
          probMass (controlledMacroPath p n ω s) x - probMass (p.pc.M3 s) x
        have hB_nn : 0 ≤ (7 + p.sub.cSub) * p.ε₀ :=
          mul_nonneg (by linarith [p.sub.cSub_pos]) p.hε₀_pos.le
        have hvoc := variation_of_constants_l1Norm_le (Δ := Δ) (E := E) hB_nn
          (fun x ↦ ((continuous_probMass x).comp (continuous_controlledMacroPath p n ω)).sub
            ((continuous_probMass x).comp p.pc.hM3_c))
          hE_cont hΔ_eq hE_good t ⟨htle.le, ht.2⟩
        have hΔ_at : l1Norm (Δ ((i : ℝ) * p.sub.cSub)) < a₁ * p.ε₀ := by
          have heq : l1Norm (Δ ((i : ℝ) * p.sub.cSub)) =
              l1Dist (controlledMacroPath p n ω ((i : ℝ) * p.sub.cSub))
                (p.pc.M3 ((i : ℝ) * p.sub.cSub)) := (l1Dist_eq_sum _ _).symm
          rw [heq]; exact (l1Dist_le_supL1DistOn ⟨ht₀_nn, le_rfl⟩).trans_lt hsup_prev
        have heq_t : l1Dist (controlledMacroPath p n ω t) (p.pc.M3 t) = l1Norm (Δ t) :=
          l1Dist_eq_sum _ _
        rw [heq_t, p.hb₁_eq]
        nlinarith [hvoc, hΔ_at, p.hε₀_pos]
  calc (constructedLaw p n).real _
      ≤ (constructedLaw p n).real
          ({ω | a₁ * p.ε₀ ≤ supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0
              ((i : ℝ) * p.sub.cSub)} ∪ {ω | ¬ goodEvent p n ω}) := measureReal_mono hsub
    _ ≤ (constructedLaw p n).real {ω | a₁ * p.ε₀ ≤
          supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 ((i : ℝ) * p.sub.cSub)} +
        (constructedLaw p n).real {ω | ¬ goodEvent p n ω} := measureReal_union_le _ _
    _ ≤ a₂ * p.ε₁ + 3 * p.ε₁ := add_le_add hprev (prob_not_goodEvent_le p hn)
    _ ≤ (2 * a₂ + 3) * p.ε₁ := by nlinarith [p.hε₁_pos]

/-- **Corollary 6.5 (`\label{cor:1101}`, `main.tex:2245-2248`)**: for all $n \ge n_1$,
$P(\sup_{t \in [0, T]} \|\hat M^n(t) - \hat M^3(t)\| \ge d_{3,\mathrm{adj}} \varepsilon_0) \le
d_4 \varepsilon_1$. -/
theorem prob_sup_l1Dist_Icc_T_le {n : ℕ} (hn : p.n₁ ≤ n) :
    (constructedLaw p n).real {ω | p.d₃_adj * p.ε₀ ≤
      supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T} ≤ p.d₄ * p.ε₁ := by
  have hrec : ∀ k : ℕ, k ≤ p.sub.lMax →
      (constructedLaw p n).real {ω | (p.d₁ + (k : ℝ) * p.b₁_adj) * p.ε₀ ≤
        supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0
          (min (((k : ℝ) + 1) * p.sub.cSub) p.pc.T)} ≤
        ((2 : ℝ) ^ k * (3 + p.d₂) - 3) * p.ε₁ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hcSub_le_T : p.sub.cSub ≤ p.pc.T := by
        have h1 : (1 : ℝ) * p.sub.cSub ≤ (p.sub.lMax : ℝ) * p.sub.cSub :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast p.sub.one_le_lMax) p.sub.cSub_pos.le
        linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos]
      have hmin_eq : min ((((0 : ℕ) : ℝ) + 1) * p.sub.cSub) p.pc.T = p.sub.cSub := by
        simp [min_eq_left hcSub_le_T]
      rw [hmin_eq]
      simpa using prob_sup_l1Dist_firstBlock_le p hn
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hlt_T : ((k : ℝ) + 1) * p.sub.cSub ≤ p.pc.T := by
        have h1 : (k : ℝ) + 1 ≤ (p.sub.lMax : ℝ) := by exact_mod_cast hk
        have h2 := mul_le_mul_of_nonneg_right h1 p.sub.cSub_pos.le
        linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos]
      rw [min_eq_left hlt_T] at hprev
      have hstep := prob_sup_l1Dist_rec_step p hn (i := k + 1) hk
        (a₁ := p.d₁ + (k : ℝ) * p.b₁_adj) (a₂ := (2 : ℝ) ^ k * (3 + p.d₂) - 3)
        (by
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          rw [p.hd₂_eq]; nlinarith)
        (by simpa [Nat.cast_add, Nat.cast_one] using hprev)
      have ha1_eq : (p.d₁ + (k : ℝ) * p.b₁_adj + p.b₁_adj) =
          p.d₁ + ((k + 1 : ℕ) : ℝ) * p.b₁_adj := by push_cast; ring
      have ha2_eq : 2 * ((2 : ℝ) ^ k * (3 + p.d₂) - 3) + 3 =
          (2 : ℝ) ^ (k + 1) * (3 + p.d₂) - 3 := by rw [pow_succ]; ring
      simpa [Nat.cast_add, Nat.cast_one, ha1_eq, ha2_eq] using hstep
  have hlast := hrec p.sub.lMax le_rfl
  have hmin_T : min (((p.sub.lMax : ℝ) + 1) * p.sub.cSub) p.pc.T = p.pc.T :=
    min_eq_right (by linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_le_cSub])
  rw [hmin_T, ← p.hd₃_eq] at hlast
  exact hlast.trans (by rw [p.hd₄_eq]; linarith [p.hε₁_pos])

/-- Expected supremum trajectory deviation bound deduced directly from Corollary 6.5
(`main.tex:2522, 2609`):
$\mathbb{E}\big[\sup_{t \in [0, T]} \|\hat M^n(t) - \hat M^3(t)\|\big] \le
d_{3,\mathrm{adj}} \varepsilon_0 + 2 d_4 \varepsilon_1$. -/
theorem expected_sup_l1Dist_Icc_T_le {n : ℕ} (hn : p.n₁ ≤ n) :
    ∫ ω, supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T ∂constructedLaw p n ≤
      p.d₃_adj * p.ε₀ + 2 * p.d₄ * p.ε₁ := by
  let S_fn : (ℕ → S) → ℝ := fun ω ↦ supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T
  let A_bad : Set (ℕ → S) := {ω | p.d₃_adj * p.ε₀ ≤ S_fn ω}
  have hT_nn : 0 ≤ p.pc.T := by linarith [p.pc.hT_ge1]
  have hS_meas : Measurable S_fn := measurable_supL1DistOn_controlledMacroPath p le_rfl
  have hA_meas : MeasurableSet A_bad := hS_meas measurableSet_Ici
  have hS_int : Integrable S_fn (constructedLaw p n) :=
    Integrable.of_bound hS_meas.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (supL1DistOn_nonneg hT_nn)]
      exact supL1DistOn_le_two hT_nn)
  have hpt : ∀ ω, S_fn ω ≤ p.d₃_adj * p.ε₀ + A_bad.indicator (fun _ ↦ (2 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ A_bad
    · rw [Set.indicator_of_mem hω]
      have hd₁_nn : 0 ≤ p.d₁ := by
        rw [p.hd₁_eq]; exact mul_nonneg (Real.exp_pos _).le (by linarith [p.sub.cSub_pos])
      have hb₁_nn : 0 ≤ p.b₁_adj := by rw [p.hb₁_eq]; linarith [p.sub.cSub_pos]
      have hd₃_nn : 0 ≤ p.d₃_adj := by
        rw [p.hd₃_eq]; exact add_nonneg hd₁_nn (mul_nonneg (Nat.cast_nonneg _) hb₁_nn)
      linarith [supL1DistOn_le_two (f := controlledMacroPath p n ω) (g := p.pc.M3) hT_nn,
        mul_nonneg hd₃_nn p.hε₀_pos.le]
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact (not_le.mp hω).le
  have hrhs_int : Integrable (fun ω ↦ p.d₃_adj * p.ε₀ + A_bad.indicator (fun _ ↦ (2 : ℝ)) ω)
      (constructedLaw p n) :=
    (integrable_const _).add ((integrable_const (2 : ℝ)).indicator hA_meas)
  calc ∫ ω, S_fn ω ∂constructedLaw p n
      ≤ ∫ ω, (p.d₃_adj * p.ε₀ + A_bad.indicator (fun _ ↦ (2 : ℝ)) ω) ∂constructedLaw p n :=
        integral_mono hS_int hrhs_int hpt
    _ = p.d₃_adj * p.ε₀ + (constructedLaw p n).real A_bad * 2 := by
        rw [integral_add (integrable_const _) ((integrable_const (2 : ℝ)).indicator hA_meas),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hA_meas, smul_eq_mul]
    _ ≤ p.d₃_adj * p.ε₀ + (p.d₄ * p.ε₁) * 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_right (prob_sup_l1Dist_Icc_T_le p hn) zero_le_two) _
    _ = p.d₃_adj * p.ε₀ + 2 * p.d₄ * p.ε₁ := by ring

end ConvergenceTheorems

end Papers.arxiv_2304_01384
