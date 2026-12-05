module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Notation

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Small-Probability Stochastic Asymptotics Framework

This module formalizes the small-probability asymptotic framework as $p \to 0^+$ in `unitInterval`:

1. **Small-probability filter and high-probability events**: `smallProbFilter`
   ($\mathcal{N}_{>0}(0)$ in `unitInterval`), `instNeBotSmallProbFilter`, eventual positivity and
   power-law limit lemmas, and `WithHighProb`.
2. **Real-threshold comparisons on `ℝ≥0∞` and stochastic asymptotics**: sign-guarded comparisons
   `ennrealGeReal` and `ennrealLeReal`, stochastic orderings `StochLe` ($X \lesssim a$),
   `StochGe` ($X \gtrsim a$), `StochAsymp` ($X \asymp a$), and power-law exponents `PowerUpper`
   ($X \le_{\mathrm{p}} \alpha$), `PowerLowerRaw`, and `PowerLower` ($X \ge_{\mathrm{p}} \alpha$).
3. **Monotonicity, deterministic characterizations, and $\varepsilon$-scale bridges**:
   `stochLe_const_iff`, `stochGe_const_iff`, `stochLe_of_withHighProb_le`,
   `stochGe_of_withHighProb_ge`, `powerUpper_natCast_iff_of_nonpos`,
   `forall_eps_stochLe_rpow_iff_powerUpper`, and `forall_eps_stochGe_rpow_iff_powerLower`.

## Main declarations

- `Papers.arxiv_2305_04378.smallProbFilter`,
  `Papers.arxiv_2305_04378.instNeBotSmallProbFilter`,
  `Papers.arxiv_2305_04378.WithHighProb`,
  `Papers.arxiv_2305_04378.withHighProb_iff_tendsto_compl_zero`,
  `Papers.arxiv_2305_04378.WithHighProb.inter`.
- `Papers.arxiv_2305_04378.ennrealGeReal`, `Papers.arxiv_2305_04378.ennrealLeReal`,
  `Papers.arxiv_2305_04378.StochLe`, `Papers.arxiv_2305_04378.StochGe`,
  `Papers.arxiv_2305_04378.StochAsymp`, `Papers.arxiv_2305_04378.PowerUpper`,
  `Papers.arxiv_2305_04378.PowerLowerRaw`, `Papers.arxiv_2305_04378.PowerLower`.
- `Papers.arxiv_2305_04378.stochLe_const_iff`,
  `Papers.arxiv_2305_04378.stochGe_const_iff`,
  `Papers.arxiv_2305_04378.forall_eps_stochLe_rpow_iff_powerUpper`,
  `Papers.arxiv_2305_04378.forall_eps_stochGe_rpow_iff_powerLower`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- Section 1 asymptotic definitions (lines 395–414, 435–438): `StochLe`, `StochGe`, `StochAsymp`,
  `forall_eps_stochLe_rpow_iff_powerUpper`, `forall_eps_stochGe_rpow_iff_powerLower`.
- Section 2 power-bound notation and high-probability convention (lines 585–597, 620–621):
  `smallProbFilter`, `WithHighProb`, `PowerUpper`, `PowerLowerRaw`, `PowerLower`,
  `powerUpper_natCast_iff_of_nonpos`.

## Formalization Notes

None (see `Papers.arxiv_2305_04378.ProbBounds` for the $\alpha < 0$ discrepancy in
`\label{lemma-prelim-1}`).
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory Set Topology
open scoped Asymptotics ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Small-probability filter (`p → 0^+` in `unitInterval`) -/

section SmallProbFilter

/-- The right-sided small-probability filter $p \to 0^+$ on `unitInterval`, defined as the
punctured neighborhood filter `nhdsWithin 0 (Set.Ioi 0)`. -/
def smallProbFilter : Filter unitInterval :=
  nhdsWithin (0 : unitInterval) (Set.Ioi 0)

/-- Definitional unfolding of `smallProbFilter`. -/
theorem smallProbFilter_def :
    smallProbFilter = nhdsWithin (0 : unitInterval) (Set.Ioi 0) := by
  rfl

private noncomputable def harmonicUnitSeq (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 2), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma tendsto_harmonicUnitSeq_smallProbFilter :
    Tendsto harmonicUnitSeq atTop smallProbFilter := by
  rw [smallProbFilter_def, tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Function.comp_def, harmonicUnitSeq, one_div] using tendsto_inv_atTop_zero.comp hden
  · change (0 : ℝ) < 1 / ((n : ℝ) + 2)
    positivity

/-- `smallProbFilter` is nontrivial (`Filter.NeBot`), witnessed by $(n + 2)^{-1} \to 0^+$. -/
instance instNeBotSmallProbFilter : Filter.NeBot smallProbFilter :=
  tendsto_harmonicUnitSeq_smallProbFilter.neBot

/-- Coercion `unitInterval → ℝ` sends `smallProbFilter` to `nhdsWithin 0 (Set.Ioi 0)` in `ℝ`. -/
theorem tendsto_coe_smallProbFilter :
    Tendsto (fun p : unitInterval ↦ (p : ℝ)) smallProbFilter (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [smallProbFilter_def, tendsto_nhdsWithin_iff]
  exact ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin⟩

/-- Along `smallProbFilter`, `(p : ℝ)` is eventually strictly positive. -/
theorem eventually_pos_smallProbFilter : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) :=
  eventually_mem_nhdsWithin

/-- For every $\delta > 0$, `(p : ℝ) < δ` holds eventually along `smallProbFilter`. -/
theorem eventually_lt_smallProbFilter {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : unitInterval in smallProbFilter, (p : ℝ) < δ :=
  (tendsto_coe_smallProbFilter.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)

/-- Along `smallProbFilter`, `(p : ℝ) < 1` holds eventually. -/
theorem eventually_lt_one_smallProbFilter : ∀ᶠ p : unitInterval in smallProbFilter, (p : ℝ) < 1 :=
  eventually_lt_smallProbFilter zero_lt_one

/-- For $\gamma > 0$, $(p : \mathbb{R})^{\gamma} \to 0$ along `smallProbFilter`. -/
theorem tendsto_rpow_pos_zero_smallProbFilter {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ γ) smallProbFilter (nhds 0) := by
  have hcont : Tendsto (fun x : ℝ ↦ x ^ γ) (nhds (0 : ℝ)) (nhds ((0 : ℝ) ^ γ)) :=
    (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto
  rw [Real.zero_rpow hγ.ne'] at hcont
  exact hcont.comp (tendsto_coe_smallProbFilter.mono_right nhdsWithin_le_nhds)

/-- For $\gamma > 0$, $(p : \mathbb{R})^{-\gamma} \to +\infty$ along `smallProbFilter`. -/
theorem tendsto_rpow_neg_atTop_smallProbFilter {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) smallProbFilter atTop := by
  have hpos : Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ γ) smallProbFilter
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_pos_zero_smallProbFilter hγ,
      eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp γ⟩
  refine (tendsto_inv_nhdsGT_zero.comp hpos).congr' ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp
  exact (Real.rpow_neg hp.le γ).symm

end SmallProbFilter

/-! ### 2. High-probability events (`WithHighProb`) -/

section WithHighProb

variable {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]

/-- A family of events $E_p \subseteq \Omega_p$ holds *with high probability* as $p \to 0^+$ if
$(\mu_p).\mathrm{real}(E_p) \to 1$ along `smallProbFilter`. -/
def WithHighProb (μ : ∀ p, Measure (Ω p)) (E : ∀ p, Set (Ω p)) : Prop :=
  Tendsto (fun p ↦ (μ p).real (E p)) smallProbFilter (nhds 1)

/-- Definitional unfolding of `WithHighProb`. -/
theorem withHighProb_def (μ : ∀ p, Measure (Ω p)) (E : ∀ p, Set (Ω p)) :
    WithHighProb μ E ↔ Tendsto (fun p ↦ (μ p).real (E p)) smallProbFilter (nhds 1) :=
  Iff.rfl

/-- Eventual inclusion monotonicity of `WithHighProb` on probability spaces (requiring no
measurability assumptions). -/
theorem WithHighProb.mono {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {E F : ∀ p, Set (Ω p)} (hE : WithHighProb μ E)
    (hEF : ∀ᶠ p in smallProbFilter, E p ⊆ F p) : WithHighProb μ F := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds ?_ ?_
  · filter_upwards [hEF] with p hp
    exact ENNReal.toReal_mono (measure_ne_top (μ p) (F p)) (measure_mono hp)
  · exact Eventually.of_forall fun p ↦ measureReal_le_one

/-- On probability spaces, an eventually measurable event family holds with high probability if and
only if its complement probability tends to $0$. -/
theorem withHighProb_iff_tendsto_compl_zero {μ : ∀ p, Measure (Ω p)}
    [∀ p, IsProbabilityMeasure (μ p)] {E : ∀ p, Set (Ω p)}
    (hE : ∀ᶠ p in smallProbFilter, MeasurableSet (E p)) :
    WithHighProb μ E ↔ Tendsto (fun p ↦ (μ p).real (E p)ᶜ) smallProbFilter (nhds 0) := by
  have hcongr : (fun p ↦ (μ p).real (E p)ᶜ) =ᶠ[smallProbFilter]
      fun p ↦ 1 - (μ p).real (E p) := by
    filter_upwards [hE] with p hp
    rw [probReal_compl_eq_one_sub hp]
  rw [withHighProb_def, Filter.tendsto_congr' hcongr]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- Finite intersection closure of `WithHighProb` for eventually measurable event families on
probability spaces. -/
theorem WithHighProb.inter {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {E F : ∀ p, Set (Ω p)} (hE : WithHighProb μ E) (hF : WithHighProb μ F)
    (hmE : ∀ᶠ p in smallProbFilter, MeasurableSet (E p))
    (hmF : ∀ᶠ p in smallProbFilter, MeasurableSet (F p)) :
    WithHighProb μ (fun p ↦ E p ∩ F p) := by
  have hmEF : ∀ᶠ p in smallProbFilter, MeasurableSet (E p ∩ F p) :=
    hmE.and hmF |>.mono fun _ h ↦ h.1.inter h.2
  rw [withHighProb_iff_tendsto_compl_zero hmEF]
  have hE0 := (withHighProb_iff_tendsto_compl_zero hmE).mp hE
  have hF0 := (withHighProb_iff_tendsto_compl_zero hmF).mp hF
  have hsum : Tendsto (fun p ↦ (μ p).real (E p)ᶜ + (μ p).real (F p)ᶜ) smallProbFilter (nhds 0) := by
    simpa using hE0.add hF0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun p ↦ ?_)
  rw [Set.compl_inter]
  exact measureReal_union_le (E p)ᶜ (F p)ᶜ

end WithHighProb

/-! ### 3. Sign-guarded real comparisons on `ℝ≥0∞` and stochastic asymptotics -/

section ThresholdComparisons

/-- Sign-guarded comparison $x \ge r$ between $x \in [0, \infty]$ and $r \in \mathbb{R}$, avoiding
negative truncation of `ENNReal.ofReal`. -/
def ennrealGeReal (x : ℝ≥0∞) (r : ℝ) : Prop :=
  r ≤ 0 ∨ ENNReal.ofReal r ≤ x

/-- Sign-guarded comparison $x \le r$ between $x \in [0, \infty]$ and $r \in \mathbb{R}$, false
whenever $r < 0$. -/
def ennrealLeReal (x : ℝ≥0∞) (r : ℝ) : Prop :=
  0 ≤ r ∧ x ≤ ENNReal.ofReal r

/-- Definitional unfolding of `ennrealGeReal`. -/
theorem ennrealGeReal_def (x : ℝ≥0∞) (r : ℝ) :
    ennrealGeReal x r ↔ r ≤ 0 ∨ ENNReal.ofReal r ≤ x :=
  Iff.rfl

/-- Definitional unfolding of `ennrealLeReal`. -/
theorem ennrealLeReal_def (x : ℝ≥0∞) (r : ℝ) :
    ennrealLeReal x r ↔ 0 ≤ r ∧ x ≤ ENNReal.ofReal r :=
  Iff.rfl

/-- For $r \ge 0$, `ennrealGeReal x r` reduces to `ENNReal.ofReal r ≤ x`. -/
@[simp, grind =]
theorem ennrealGeReal_of_nonneg {x : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    ennrealGeReal x r ↔ ENNReal.ofReal r ≤ x := by
  rw [ennrealGeReal_def]
  refine ⟨fun h ↦ h.elim (fun hle ↦ ?_) id, Or.inr⟩
  simp [le_antisymm hle hr]

/-- For $r \ge 0$, `ennrealLeReal x r` reduces to `x ≤ ENNReal.ofReal r`. -/
@[simp, grind =]
theorem ennrealLeReal_of_nonneg {x : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    ennrealLeReal x r ↔ x ≤ ENNReal.ofReal r := by
  simp [ennrealLeReal_def, hr]

/-- `ennrealGeReal x r` holds unconditionally whenever $r \le 0$. -/
theorem ennrealGeReal_of_nonpos {x : ℝ≥0∞} {r : ℝ} (hr : r ≤ 0) : ennrealGeReal x r :=
  Or.inl hr

/-- `ennrealLeReal x r` is false whenever $r < 0$. -/
theorem not_ennrealLeReal_of_neg {x : ℝ≥0∞} {r : ℝ} (hr : r < 0) : ¬ ennrealLeReal x r :=
  fun h ↦ not_le_of_gt hr h.1

/-- Negation of `ennrealLeReal x r`. -/
theorem not_ennrealLeReal_iff (x : ℝ≥0∞) (r : ℝ) :
    ¬ ennrealLeReal x r ↔ r < 0 ∨ ENNReal.ofReal r < x := by
  rw [ennrealLeReal_def, not_and_or, not_le, not_le]

/-- Negation of `ennrealGeReal x r`. -/
theorem not_ennrealGeReal_iff (x : ℝ≥0∞) (r : ℝ) :
    ¬ ennrealGeReal x r ↔ 0 < r ∧ x < ENNReal.ofReal r := by
  rw [ennrealGeReal_def, not_or, not_le, not_le]

/-- Negation of `ennrealLeReal x r` implies `ennrealGeReal x r`. -/
theorem ennrealGeReal_of_not_ennrealLeReal {x : ℝ≥0∞} {r : ℝ} (h : ¬ ennrealLeReal x r) :
    ennrealGeReal x r :=
  ((not_ennrealLeReal_iff x r).mp h).elim (fun hr ↦ Or.inl hr.le) (fun hlt ↦ Or.inr hlt.le)

/-- Monotonicity of `ennrealGeReal`: covariant in $x$ and contravariant in $r$. -/
theorem ennrealGeReal.mono {x y : ℝ≥0∞} {r s : ℝ} (hxy : x ≤ y) (hsr : s ≤ r)
    (h : ennrealGeReal x r) : ennrealGeReal y s := by
  rcases le_or_gt s 0 with hs0 | hs_pos
  · exact Or.inl hs0
  · have hrx := (ennrealGeReal_of_nonneg (hs_pos.trans_le hsr).le).mp h
    exact Or.inr ((ENNReal.ofReal_le_ofReal hsr).trans (hrx.trans hxy))

/-- Monotonicity of `ennrealLeReal`: contravariant in $x$ and covariant in $r$. -/
theorem ennrealLeReal.mono {x y : ℝ≥0∞} {r s : ℝ} (hyx : y ≤ x) (hrs : r ≤ s)
    (h : ennrealLeReal x r) : ennrealLeReal y s :=
  ⟨h.1.trans hrs, hyx.trans (h.2.trans (ENNReal.ofReal_le_ofReal hrs))⟩

/-- Strict threshold separation: $r < s$ and `ennrealGeReal x s` exclude `ennrealLeReal x r`. -/
theorem not_ennrealLeReal_of_ennrealGeReal_of_lt {x : ℝ≥0∞} {r s : ℝ} (hrs : r < s)
    (hs : ennrealGeReal x s) : ¬ ennrealLeReal x r := fun hr ↦ by
  have hsx := (ennrealGeReal_of_nonneg (hr.1.trans_lt hrs).le).mp hs
  exact not_le_of_gt hrs ((ENNReal.ofReal_le_ofReal_iff hr.1).mp (hsx.trans hr.2))

/-- For $y \ge 0$, `ennrealGeReal (ENNReal.ofReal y) r` is equivalent to $r \le y$. -/
@[simp]
theorem ennrealGeReal_ofReal_iff {y r : ℝ} (hy : 0 ≤ y) :
    ennrealGeReal (ENNReal.ofReal y) r ↔ r ≤ y := by
  rcases le_or_gt r 0 with hr | hr
  · exact iff_of_true (Or.inl hr) (hr.trans hy)
  · rw [ennrealGeReal_of_nonneg hr.le, ENNReal.ofReal_le_ofReal_iff hy]

/-- For $y \ge 0$, `ennrealLeReal (ENNReal.ofReal y) r` is equivalent to $y \le r$. -/
@[simp]
theorem ennrealLeReal_ofReal_iff {y r : ℝ} (hy : 0 ≤ y) :
    ennrealLeReal (ENNReal.ofReal y) r ↔ y ≤ r := by
  rw [ennrealLeReal_def]
  exact ⟨fun ⟨hr, hle⟩ ↦ (ENNReal.ofReal_le_ofReal_iff hr).mp hle,
    fun hle ↦ ⟨hy.trans hle, ENNReal.ofReal_le_ofReal hle⟩⟩

/-- Measurability of `{ω | ennrealGeReal (X ω) r}` for measurable `X : Ω → ℝ≥0∞`. -/
theorem measurableSet_ennrealGeReal {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ≥0∞} (hX : Measurable X) (r : ℝ) :
    MeasurableSet {ω | ennrealGeReal (X ω) r} := by
  by_cases hr : r ≤ 0
  · convert MeasurableSet.univ using 1; ext ω; simp [ennrealGeReal_def, hr]
  · have heq : {ω | ennrealGeReal (X ω) r} = X ⁻¹' Set.Ici (ENNReal.ofReal r) := by
      ext ω; simp [le_of_not_ge hr]
    exact heq ▸ hX measurableSet_Ici

/-- Measurability of `{ω | ennrealLeReal (X ω) r}` for measurable `X : Ω → ℝ≥0∞`. -/
theorem measurableSet_ennrealLeReal {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ≥0∞} (hX : Measurable X) (r : ℝ) :
    MeasurableSet {ω | ennrealLeReal (X ω) r} := by
  by_cases hr : 0 ≤ r
  · have heq : {ω | ennrealLeReal (X ω) r} = X ⁻¹' Set.Iic (ENNReal.ofReal r) := by
      ext ω; simp [hr]
    exact heq ▸ hX measurableSet_Iic
  · convert MeasurableSet.empty using 1; ext ω; simp [ennrealLeReal_def, hr]

end ThresholdComparisons

section StochAsymptotics

variable {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]

/-- Stochastic upper order $X \lesssim a$:
$\lim_{c \to \infty} \limsup_{p \to 0^+} \mathbb{P}(X_p \ge c \, a_p) = 0$. -/
def StochLe (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (a : unitInterval → ℝ) : Prop :=
  Tendsto (fun c : ℝ ↦ Filter.limsup
    (fun p : unitInterval ↦ (μ p).real {ω | ennrealGeReal (X p ω) (c * a p)}) smallProbFilter)
    atTop (nhds 0)

/-- Stochastic lower order $X \gtrsim a$:
$\lim_{c \to 0^+} \limsup_{p \to 0^+} \mathbb{P}(X_p \le c \, a_p) = 0$. -/
def StochGe (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (a : unitInterval → ℝ) : Prop :=
  Tendsto (fun c : ℝ ↦ Filter.limsup
    (fun p : unitInterval ↦ (μ p).real {ω | ennrealLeReal (X p ω) (c * a p)}) smallProbFilter)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Tight stochastic asymptotic order $X \asymp a$, meaning $X \lesssim a$ and $X \gtrsim a$. -/
def StochAsymp (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (a : unitInterval → ℝ) : Prop :=
  StochLe μ X a ∧ StochGe μ X a

/-- Upper power bound $X \le_{\mathrm{p}} \alpha$, meaning $X_p \, p^{\alpha} \to 0$ in probability
as $p \to 0^+$. -/
def PowerUpper (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun p : unitInterval ↦ (μ p).real {ω | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ X p ω})
    smallProbFilter (nhds 0)

/-- Raw (untruncated) lower power bound, meaning $X_p \, p^{\alpha} \to \infty$ in probability as
$p \to 0^+$. -/
def PowerLowerRaw (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (α : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → Tendsto
    (fun p : unitInterval ↦ (μ p).real {ω | X p ω ≤ ENNReal.ofReal (M * (p : ℝ) ^ (-α))})
    smallProbFilter (nhds 0)

/-- Lower power bound $X \ge_{\mathrm{p}} \alpha$, holding automatically when $\alpha < 0$ and
agreeing with `PowerLowerRaw μ X α` when $\alpha \ge 0$. -/
def PowerLower (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (α : ℝ) : Prop :=
  α < 0 ∨ PowerLowerRaw μ X α

/-- Definitional unfolding of `StochLe`. -/
theorem stochLe_def (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (a : unitInterval → ℝ) :
    StochLe μ X a ↔ Tendsto (fun c : ℝ ↦ Filter.limsup
      (fun p : unitInterval ↦ (μ p).real {ω | ennrealGeReal (X p ω) (c * a p)}) smallProbFilter)
      atTop (nhds 0) := Iff.rfl

/-- Definitional unfolding of `StochGe`. -/
theorem stochGe_def (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (a : unitInterval → ℝ) :
    StochGe μ X a ↔ Tendsto (fun c : ℝ ↦ Filter.limsup
      (fun p : unitInterval ↦ (μ p).real {ω | ennrealLeReal (X p ω) (c * a p)}) smallProbFilter)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := Iff.rfl

/-- Definitional unfolding of `StochAsymp`. -/
@[simp, grind =]
theorem stochAsymp_def (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (a : unitInterval → ℝ) :
    StochAsymp μ X a ↔ StochLe μ X a ∧ StochGe μ X a := Iff.rfl

/-- Definitional unfolding of `PowerUpper`. -/
theorem powerUpper_def (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (α : ℝ) :
    PowerUpper μ X α ↔ ∀ ε : ℝ, 0 < ε → Tendsto
      (fun p : unitInterval ↦ (μ p).real {ω | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ X p ω})
      smallProbFilter (nhds 0) := Iff.rfl

/-- Definitional unfolding of `PowerLowerRaw`. -/
theorem powerLowerRaw_def (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (α : ℝ) :
    PowerLowerRaw μ X α ↔ ∀ M : ℝ, 0 < M → Tendsto
      (fun p : unitInterval ↦ (μ p).real {ω | X p ω ≤ ENNReal.ofReal (M * (p : ℝ) ^ (-α))})
      smallProbFilter (nhds 0) := Iff.rfl

/-- Definitional unfolding of `PowerLower`. -/
theorem powerLower_def (μ : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ≥0∞) (α : ℝ) :
    PowerLower μ X α ↔ α < 0 ∨ PowerLowerRaw μ X α := Iff.rfl

/-- `PowerLower μ X α` holds automatically whenever $\alpha < 0$. -/
@[simp]
theorem powerLower_of_neg {μ : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → ℝ≥0∞} {α : ℝ} (hα : α < 0) :
    PowerLower μ X α := Or.inl hα

/-- For $\alpha \ge 0$, `PowerLower μ X α` coincides with `PowerLowerRaw μ X α`. -/
@[simp, grind =]
theorem powerLower_iff_raw_of_nonneg {μ : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → ℝ≥0∞} {α : ℝ}
    (hα : 0 ≤ α) : PowerLower μ X α ↔ PowerLowerRaw μ X α := by
  simp [powerLower_def, not_lt_of_ge hα]

/-! #### Boundedness and coboundedness helpers for `limsup` on `smallProbFilter` -/

/-- Real probabilities `(μ p).real (A p)` on probability spaces are bounded above along
`smallProbFilter`. -/
theorem isBoundedUnder_le_measureReal_smallProbFilter (μ : ∀ p, Measure (Ω p))
    [∀ p, IsProbabilityMeasure (μ p)] (A : ∀ p, Set (Ω p)) :
    IsBoundedUnder (· ≤ ·) smallProbFilter (fun p ↦ (μ p).real (A p)) :=
  isBoundedUnder_of ⟨1, fun _ ↦ measureReal_le_one⟩

/-- Real probabilities `(μ p).real (A p)` are cobounded under `(· ≤ ·)` along `smallProbFilter`. -/
theorem isCoboundedUnder_le_measureReal_smallProbFilter (μ : ∀ p, Measure (Ω p))
    (A : ∀ p, Set (Ω p)) :
    IsCoboundedUnder (· ≤ ·) smallProbFilter (fun p ↦ (μ p).real (A p)) :=
  isCoboundedUnder_le_of_eventually_le smallProbFilter
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)

/-- `PowerUpper μ X α` implies `StochLe μ X (fun p ↦ (p : ℝ) ^ (-α))`. -/
theorem PowerUpper.stochLe {μ : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → ℝ≥0∞} {α : ℝ}
    (h : PowerUpper μ X α) : StochLe μ X (fun p ↦ (p : ℝ) ^ (-α)) := by
  rw [stochLe_def]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with c hc
  have hcongr :
      (fun p : unitInterval ↦
          (μ p).real {ω | ennrealGeReal (X p ω) (c * (p : ℝ) ^ (-α))}) =ᶠ[smallProbFilter]
        fun p ↦ (μ p).real {ω | ENNReal.ofReal (c * (p : ℝ) ^ (-α)) ≤ X p ω} := by
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    congr 1; ext ω
    exact ennrealGeReal_of_nonneg (mul_nonneg hc.le (Real.rpow_pos_of_pos hp (-α)).le)
  exact ((h c hc).congr' hcongr.symm).limsup_eq.symm

/-- `PowerLowerRaw μ X α` implies `StochGe μ X (fun p ↦ (p : ℝ) ^ (-α))`. -/
theorem PowerLowerRaw.stochGe {μ : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → ℝ≥0∞} {α : ℝ}
    (h : PowerLowerRaw μ X α) : StochGe μ X (fun p ↦ (p : ℝ) ^ (-α)) := by
  rw [stochGe_def]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with c (hc : 0 < c)
  have hcongr :
      (fun p : unitInterval ↦
          (μ p).real {ω | ennrealLeReal (X p ω) (c * (p : ℝ) ^ (-α))}) =ᶠ[smallProbFilter]
        fun p ↦ (μ p).real {ω | X p ω ≤ ENNReal.ofReal (c * (p : ℝ) ^ (-α))} := by
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    congr 1; ext ω
    exact ennrealLeReal_of_nonneg (mul_nonneg hc.le (Real.rpow_pos_of_pos hp (-α)).le)
  exact ((h c hc).congr' hcongr.symm).limsup_eq.symm

section ProbSpace

variable {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]

/-- `Filter.limsup` of `(μ p).real (A p)` along `smallProbFilter` is nonnegative. -/
theorem limsup_measureReal_nonneg_smallProbFilter (A : ∀ p, Set (Ω p)) :
    0 ≤ Filter.limsup (fun p ↦ (μ p).real (A p)) smallProbFilter :=
  le_limsup_of_frequently_le (Eventually.of_forall fun _ ↦ measureReal_nonneg).frequently
    (isBoundedUnder_le_measureReal_smallProbFilter μ A)

/-- Eventual set inclusion implies `limsup` monotonicity of `(μ p).real` along `smallProbFilter`. -/
theorem limsup_measureReal_mono_smallProbFilter {A B : ∀ p, Set (Ω p)}
    (hAB : ∀ᶠ p in smallProbFilter, A p ⊆ B p) :
    Filter.limsup (fun p ↦ (μ p).real (A p)) smallProbFilter ≤
      Filter.limsup (fun p ↦ (μ p).real (B p)) smallProbFilter :=
  Filter.limsup_le_limsup
    (hAB.mono fun p hp ↦ ENNReal.toReal_mono (measure_ne_top (μ p) (B p)) (measure_mono hp))
    (isCoboundedUnder_le_measureReal_smallProbFilter μ A)
    (isBoundedUnder_le_measureReal_smallProbFilter μ B)

/-- Deterministic specialization of `StochLe`: when $0 \le L_p$ and $0 < a_p$ eventually,
$\mathrm{ofReal}(L_p) \lesssim a_p$ holds if and only if $L_p \le C \, a_p$ eventually for some
$C > 0$. -/
theorem stochLe_const_iff {L a : unitInterval → ℝ} (hL : ∀ᶠ p in smallProbFilter, 0 ≤ L p)
    (ha : ∀ᶠ p in smallProbFilter, 0 < a p) :
    StochLe μ (fun p _ ↦ ENNReal.ofReal (L p)) a ↔
      ∃ C > 0, ∀ᶠ p in smallProbFilter, L p ≤ C * a p := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, hle⟩ ↦ ?_⟩
  · obtain ⟨c₀, hc₀⟩ :=
      Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    let C : ℝ := max c₀ 1
    have hp_lt := Filter.eventually_lt_of_limsup_lt (hc₀ C (le_max_left c₀ 1))
      (isBoundedUnder_le_measureReal_smallProbFilter μ _)
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right c₀ 1), ?_⟩
    filter_upwards [hL, hp_lt] with p hpL hp_prob
    by_contra hnot
    have huniv : (Set.ofPred fun _ : Ω p ↦ ennrealGeReal (ENNReal.ofReal (L p)) (C * a p)) =
        Set.univ := by ext _; simp [ennrealGeReal_ofReal_iff hpL, le_of_not_ge hnot]
    rw [huniv, probReal_univ] at hp_prob; linarith
  · rw [stochLe_def]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop C] with c hc
    have hzero : (fun p ↦ (μ p).real {ω | ennrealGeReal (ENNReal.ofReal (L p)) (c * a p)}) =ᶠ[
        smallProbFilter] 0 := by
      filter_upwards [hL, ha, hle] with p hpL hpa hp_le
      have hlt : L p < c * a p := hp_le.trans_lt (mul_lt_mul_of_pos_right hc hpa)
      have hemp : (Set.ofPred fun _ : Ω p ↦ ennrealGeReal (ENNReal.ofReal (L p)) (c * a p)) =
          ∅ := by ext _; simp [ennrealGeReal_ofReal_iff hpL, not_le_of_gt hlt]
      simp [hemp]
    exact (tendsto_const_nhds.congr' hzero.symm).limsup_eq.symm

/-- Deterministic specialization of `StochGe`: when $0 \le L_p$ and $0 < a_p$ eventually,
$\mathrm{ofReal}(L_p) \gtrsim a_p$ holds if and only if $c \, a_p \le L_p$ eventually for some
$c > 0$. -/
theorem stochGe_const_iff {L a : unitInterval → ℝ} (hL : ∀ᶠ p in smallProbFilter, 0 ≤ L p)
    (ha : ∀ᶠ p in smallProbFilter, 0 < a p) :
    StochGe μ (fun p _ ↦ ENNReal.ofReal (L p)) a ↔
      ∃ c > 0, ∀ᶠ p in smallProbFilter, c * a p ≤ L p := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hle⟩ ↦ ?_⟩
  · have hev := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hc_pos]; exact half_lt_self hδ
    have hp_lt := Filter.eventually_lt_of_limsup_lt (hball hc_dist hc_pos)
      (isBoundedUnder_le_measureReal_smallProbFilter μ _)
    refine ⟨c, hc_pos, ?_⟩
    filter_upwards [hL, hp_lt] with p hpL hp_prob
    by_contra hnot
    have huniv : (Set.ofPred fun _ : Ω p ↦ ennrealLeReal (ENNReal.ofReal (L p)) (c * a p)) =
        Set.univ := by ext _; simp [ennrealLeReal_ofReal_iff hpL, le_of_not_ge hnot]
    rw [huniv, probReal_univ] at hp_prob; linarith
  · rw [stochGe_def]; refine tendsto_const_nhds.congr' ?_
    have hIoo : Set.Ioo (0 : ℝ) c ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio c, isOpen_Iio, hc, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hIoo] with c' hc'
    have hzero : (fun p ↦ (μ p).real {ω | ennrealLeReal (ENNReal.ofReal (L p)) (c' * a p)}) =ᶠ[
        smallProbFilter] 0 := by
      filter_upwards [hL, ha, hle] with p hpL hpa hp_le
      have hlt : c' * a p < L p := (mul_lt_mul_of_pos_right hc'.2 hpa).trans_le hp_le
      have hemp : (Set.ofPred fun _ : Ω p ↦ ennrealLeReal (ENNReal.ofReal (L p)) (c' * a p)) =
          ∅ := by ext _; simp [ennrealLeReal_ofReal_iff hpL, not_le_of_gt hlt]
      simp [hemp]
    exact (tendsto_const_nhds.congr' hzero.symm).limsup_eq.symm

/-- Deterministic specialization of `StochAsymp` when $0 \le L_p$ and $0 < a_p$ eventually. -/
theorem stochAsymp_const_iff {L a : unitInterval → ℝ} (hL : ∀ᶠ p in smallProbFilter, 0 ≤ L p)
    (ha : ∀ᶠ p in smallProbFilter, 0 < a p) :
    StochAsymp μ (fun p _ ↦ ENNReal.ofReal (L p)) a ↔
      (∃ C > 0, ∀ᶠ p in smallProbFilter, L p ≤ C * a p) ∧
        (∃ c > 0, ∀ᶠ p in smallProbFilter, c * a p ≤ L p) := by
  rw [stochAsymp_def, stochLe_const_iff hL ha, stochGe_const_iff hL ha]

/-- If $X_p \le C \, a_p$ holds with high probability for an eventually measurable event and
$0 < a_p$ eventually, then $X \lesssim a$. -/
theorem stochLe_of_withHighProb_le {X : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ} {C : ℝ}
    (ha : ∀ᶠ p in smallProbFilter, 0 < a p)
    (hm : ∀ᶠ p in smallProbFilter, MeasurableSet {ω | ennrealLeReal (X p ω) (C * a p)})
    (hwhp : WithHighProb μ (fun p ↦ {ω | ennrealLeReal (X p ω) (C * a p)})) :
    StochLe μ X a := by
  rw [stochLe_def]
  have hcompl := (withHighProb_iff_tendsto_compl_zero hm).mp hwhp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop C] with c hc
  have hle_zero : Filter.limsup
      (fun p ↦ (μ p).real {ω | ennrealGeReal (X p ω) (c * a p)}) smallProbFilter ≤ 0 := by
    refine (limsup_measureReal_mono_smallProbFilter ?_).trans_eq hcompl.limsup_eq
    filter_upwards [ha] with p hpa _ hω
    exact not_ennrealLeReal_of_ennrealGeReal_of_lt (mul_lt_mul_of_pos_right hc hpa) hω
  exact (le_antisymm hle_zero (limsup_measureReal_nonneg_smallProbFilter _)).symm

/-- If $X_p \ge c_0 \, a_p$ holds with high probability for some $c_0 > 0$ (with eventual
measurability and $0 < a_p$ eventually), then $X \gtrsim a$. -/
theorem stochGe_of_withHighProb_ge {X : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (ha : ∀ᶠ p in smallProbFilter, 0 < a p)
    (hm : ∀ᶠ p in smallProbFilter, MeasurableSet {ω | ennrealGeReal (X p ω) (c₀ * a p)})
    (hwhp : WithHighProb μ (fun p ↦ {ω | ennrealGeReal (X p ω) (c₀ * a p)})) :
    StochGe μ X a := by
  rw [stochGe_def]
  have hcompl := (withHighProb_iff_tendsto_compl_zero hm).mp hwhp
  refine tendsto_const_nhds.congr' ?_
  have hIoo : Set.Ioo (0 : ℝ) c₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio c₀, isOpen_Iio, hc₀, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hIoo] with c hc
  have hle_zero : Filter.limsup
      (fun p ↦ (μ p).real {ω | ennrealLeReal (X p ω) (c * a p)}) smallProbFilter ≤ 0 := by
    refine (limsup_measureReal_mono_smallProbFilter ?_).trans_eq hcompl.limsup_eq
    filter_upwards [ha] with p hpa _ hω hge
    exact not_ennrealLeReal_of_ennrealGeReal_of_lt (mul_lt_mul_of_pos_right hc.2 hpa) hge hω
  exact (le_antisymm hle_zero (limsup_measureReal_nonneg_smallProbFilter _)).symm

/-- Pointwise domination $X \le Y$ transfers `StochLe μ Y a` to `StochLe μ X a`. -/
theorem StochLe.mono {X Y : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ} (hY : StochLe μ Y a)
    (hXY : ∀ᶠ p in smallProbFilter, ∀ ω, X p ω ≤ Y p ω) : StochLe μ X a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hY
    (Eventually.of_forall fun _ ↦ limsup_measureReal_nonneg_smallProbFilter _)
    (Eventually.of_forall fun _ ↦
      limsup_measureReal_mono_smallProbFilter (hXY.mono fun _ hp ω hω ↦ hω.mono (hp ω) le_rfl))

/-- Pointwise domination $X \le Y$ transfers `StochGe μ X a` to `StochGe μ Y a`. -/
theorem StochGe.mono {X Y : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ} (hX : StochGe μ X a)
    (hXY : ∀ᶠ p in smallProbFilter, ∀ ω, X p ω ≤ Y p ω) : StochGe μ Y a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hX
    (Eventually.of_forall fun _ ↦ limsup_measureReal_nonneg_smallProbFilter _)
    (Eventually.of_forall fun _ ↦
      limsup_measureReal_mono_smallProbFilter (hXY.mono fun _ hp ω hω ↦ hω.mono (hp ω) le_rfl))

/-- Scale monotonicity of `StochGe`: if $a_p \le b_p$ eventually, then $X \gtrsim b \implies
X \gtrsim a$. -/
theorem StochGe.mono_scale {X : ∀ p, Ω p → ℝ≥0∞} {a b : unitInterval → ℝ} (hb : StochGe μ X b)
    (hab : ∀ᶠ p in smallProbFilter, a p ≤ b p) : StochGe μ X a := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ ↦ limsup_measureReal_nonneg_smallProbFilter _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with c (hc : 0 < c)
  exact limsup_measureReal_mono_smallProbFilter
    (hab.mono fun _ hp _ hω ↦ hω.mono le_rfl (mul_le_mul_of_nonneg_left hp hc.le))

/-- Eventual subset transfer of `Tendsto ((μ p).real (B p)) smallProbFilter (nhds 0)`. -/
theorem tendsto_measureReal_zero_of_eventually_subset {A B : ∀ p, Set (Ω p)}
    (hB : Tendsto (fun p ↦ (μ p).real (B p)) smallProbFilter (nhds 0))
    (hAB : ∀ᶠ p in smallProbFilter, A p ⊆ B p) :
    Tendsto (fun p ↦ (μ p).real (A p)) smallProbFilter (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hAB.mono fun p hp ↦ ENNReal.toReal_mono (measure_ne_top (μ p) (B p)) (measure_mono hp))

/-- Pointwise domination $X \le Y$ transfers `PowerUpper μ Y α` to `PowerUpper μ X α`. -/
theorem PowerUpper.mono {X Y : ∀ p, Ω p → ℝ≥0∞} {α : ℝ}
    (hY : PowerUpper μ Y α) (hXY : ∀ᶠ p in smallProbFilter, ∀ ω, X p ω ≤ Y p ω) :
    PowerUpper μ X α := fun ε hε ↦
  tendsto_measureReal_zero_of_eventually_subset (hY ε hε)
    (hXY.mono fun _ hp _ hω ↦ hω.trans (hp _))

/-- Exponent monotonicity of `PowerUpper`: if $\alpha \le \beta$ and $X \le_{\mathrm{p}} \alpha$,
then $X \le_{\mathrm{p}} \beta$. -/
theorem PowerUpper.mono_exponent {X : ∀ p, Ω p → ℝ≥0∞} {α β : ℝ}
    (hαβ : α ≤ β) (hα : PowerUpper μ X α) : PowerUpper μ X β := fun ε hε ↦ by
  refine tendsto_measureReal_zero_of_eventually_subset (hα ε hε) ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp _ hω
  have hrpow := Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (neg_le_neg hαβ)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow hε.le)).trans hω

/-- Exponent monotonicity of `PowerLower`: if $\alpha \le \beta$ and $X \ge_{\mathrm{p}} \beta$,
then $X \ge_{\mathrm{p}} \alpha$. -/
theorem PowerLower.mono_exponent {X : ∀ p, Ω p → ℝ≥0∞} {α β : ℝ}
    (hαβ : α ≤ β) (hβ : PowerLower μ X β) : PowerLower μ X α := by
  rcases lt_or_ge α 0 with hα_neg | hα_nn
  · exact Or.inl hα_neg
  · have hβ_raw := (powerLower_iff_raw_of_nonneg (hα_nn.trans hαβ)).mp hβ
    refine Or.inr fun M hM ↦ tendsto_measureReal_zero_of_eventually_subset (hβ_raw M hM) ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp _ hω
    have hrpow := Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (neg_le_neg hαβ)
    exact hω.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow hM.le))

/-- For an `ℕ`-valued random variable family $N_p$ and any $\alpha \le 0$, $N \le_{\mathrm{p}}
\alpha$ holds if and only if $\mathbb{P}(N_p \ne 0) \to 0$ as $p \to 0^+$. -/
theorem powerUpper_natCast_iff_of_nonpos {N : ∀ p, Ω p → ℕ} {α : ℝ} (hα : α ≤ 0) :
    PowerUpper μ (fun p ω ↦ (N p ω : ℝ≥0∞)) α ↔
      Tendsto (fun p ↦ (μ p).real {ω | N p ω ≠ 0}) smallProbFilter (nhds 0) := by
  refine ⟨fun h ↦ tendsto_measureReal_zero_of_eventually_subset (h (1 / 2) (by norm_num)) ?_,
    fun h ε hε ↦ tendsto_measureReal_zero_of_eventually_subset h ?_⟩
  · filter_upwards [eventually_pos_smallProbFilter] with p hp _ hω
    have hrpow := Real.rpow_le_one hp.le (unitInterval.le_one p) (neg_nonneg.mpr hα)
    have hle1 : ENNReal.ofReal ((1 / 2 : ℝ) * (p : ℝ) ^ (-α)) ≤ 1 :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
    exact hle1.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hω)
  · filter_upwards [eventually_pos_smallProbFilter] with p hp ω hω
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    intro hzero; rw [hzero, Nat.cast_zero] at hω
    exact not_lt_of_ge hω (ENNReal.ofReal_pos.mpr (mul_pos hε (Real.rpow_pos_of_pos hp (-α))))

private lemma tendsto_measureReal_zero_of_limsup_le_zero {A : ∀ p, Set (Ω p)}
    (hlim : Filter.limsup (fun p ↦ (μ p).real (A p)) smallProbFilter ≤ 0) :
    Tendsto (fun p ↦ (μ p).real (A p)) smallProbFilter (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro r hr
  filter_upwards [Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hr)
    (isBoundedUnder_le_measureReal_smallProbFilter μ A)] with p hp
  rwa [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]

/-- Equivalence between $\varepsilon$-perturbed upper power-scale bounds:
$(\forall \varepsilon > 0,\; X \lesssim p^{-(\gamma + \varepsilon)}) \iff
(\forall \varepsilon > 0,\; X \le_{\mathrm{p}} \gamma + \varepsilon)$. -/
theorem forall_eps_stochLe_rpow_iff_powerUpper {X : ∀ p, Ω p → ℝ≥0∞} (γ : ℝ) :
    (∀ ε > 0, StochLe μ X (fun p ↦ (p : ℝ) ^ (-(γ + ε)))) ↔
      ∀ ε > 0, PowerUpper μ X (γ + ε) := by
  refine ⟨fun h ε hε δ hδ ↦ ?_, fun h ε hε ↦ (h ε hε).stochLe⟩
  have hle := h (ε / 2) (half_pos hε)
  have hlim_le : ∀ᶠ c in atTop,
      Filter.limsup (fun p : unitInterval ↦
        (μ p).real {ω | ENNReal.ofReal (δ * (p : ℝ) ^ (-(γ + ε))) ≤ X p ω}) smallProbFilter ≤
      Filter.limsup (fun p : unitInterval ↦
        (μ p).real {ω | ennrealGeReal (X p ω) (c * (p : ℝ) ^ (-(γ + ε / 2)))})
        smallProbFilter := by
    filter_upwards [Filter.eventually_gt_atTop 0] with c _
    refine limsup_measureReal_mono_smallProbFilter ?_
    have hrpow0 : Tendsto (fun p : unitInterval ↦ c * (p : ℝ) ^ (ε / 2))
        smallProbFilter (nhds 0) := by
      simpa using (tendsto_rpow_pos_zero_smallProbFilter (half_pos hε)).const_mul c
    filter_upwards [eventually_pos_smallProbFilter,
      hrpow0.eventually (gt_mem_nhds hδ)] with p hp hlt _ hω
    have hmul : c * (p : ℝ) ^ (-(γ + ε / 2)) ≤ δ * (p : ℝ) ^ (-(γ + ε)) := by
      have hexp : -(γ + ε / 2) = ε / 2 + -(γ + ε) := by ring
      rw [hexp, Real.rpow_add hp, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos hp _).le
    exact Or.inr ((ENNReal.ofReal_le_ofReal hmul).trans hω)
  exact tendsto_measureReal_zero_of_limsup_le_zero (ge_of_tendsto hle hlim_le)

/-- Equivalence between $\varepsilon$-perturbed lower power-scale bounds for $\gamma > 0$:
$(\forall \varepsilon > 0,\; X \gtrsim p^{-(\gamma - \varepsilon)}) \iff
(\forall \varepsilon > 0,\; X \ge_{\mathrm{p}} \gamma - \varepsilon)$. -/
theorem forall_eps_stochGe_rpow_iff_powerLower {X : ∀ p, Ω p → ℝ≥0∞} {γ : ℝ} (hγ : 0 < γ) :
    (∀ ε > 0, StochGe μ X (fun p ↦ (p : ℝ) ^ (-(γ - ε)))) ↔
      ∀ ε > 0, PowerLower μ X (γ - ε) := by
  refine ⟨fun h ε hε ↦ Or.inr fun M hM ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hge := h (ε / 2) (half_pos hε)
    have hlim_le : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Filter.limsup (fun p : unitInterval ↦
          (μ p).real {ω | X p ω ≤ ENNReal.ofReal (M * (p : ℝ) ^ (-(γ - ε)))}) smallProbFilter ≤
        Filter.limsup (fun p : unitInterval ↦
          (μ p).real {ω | ennrealLeReal (X p ω) (c * (p : ℝ) ^ (-(γ - ε / 2)))})
          smallProbFilter := by
      filter_upwards [eventually_mem_nhdsWithin] with c (hc : 0 < c)
      refine limsup_measureReal_mono_smallProbFilter ?_
      have hrpow0 : Tendsto (fun p : unitInterval ↦ M * (p : ℝ) ^ (ε / 2))
          smallProbFilter (nhds 0) := by
        simpa using (tendsto_rpow_pos_zero_smallProbFilter (half_pos hε)).const_mul M
      filter_upwards [eventually_pos_smallProbFilter,
        hrpow0.eventually (gt_mem_nhds hc)] with p hp hlt _ hω
      have hmul : M * (p : ℝ) ^ (-(γ - ε)) ≤ c * (p : ℝ) ^ (-(γ - ε / 2)) := by
        have hexp : -(γ - ε) = ε / 2 + -(γ - ε / 2) := by ring
        rw [hexp, Real.rpow_add hp, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos hp _).le
      exact ⟨mul_nonneg hc.le (Real.rpow_pos_of_pos hp _).le,
        hω.trans (ENNReal.ofReal_le_ofReal hmul)⟩
    exact tendsto_measureReal_zero_of_limsup_le_zero (ge_of_tendsto hge hlim_le)
  · let ε' : ℝ := min ε (γ / 2)
    have hnn : 0 ≤ γ - ε' := by linarith [min_le_right ε (γ / 2)]
    have hraw := (powerLower_iff_raw_of_nonneg hnn).mp (h ε' (lt_min hε (half_pos hγ)))
    refine hraw.stochGe.mono_scale (eventually_pos_smallProbFilter.mono fun p hp ↦ ?_)
    exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p)
      (by linarith [min_le_left ε (γ / 2)])

end ProbSpace

end StochAsymptotics

end Papers.arxiv_2305_04378
