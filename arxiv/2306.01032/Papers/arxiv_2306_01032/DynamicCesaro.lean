module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Konstantinos Metaxas, Lampros Flokas, Georgios Piliouras, "Chaos persists in large-scale
   multi-agent learning despite adaptive learning rates", arXiv:2306.01032 (v2),
   https://arxiv.org/abs/2306.01032. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01032.MwuCalculus
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Dynamic Learning-Rate Absorption, Cesàro Means, and Uniform Tracking

This module formalizes Section 4 (`Body/DynamicRate.tex`, lines 1--73) and Appendix B.1--B.3
(`Appendix/OmittedProofsDynamicRate_new.tex`, lines 1--179) of `arXiv:2306.01032v2` under the
standard Lean axioms:

1. **Bridge and regularity API**: correspondence between `nonautonomousOrbit (normAdaptiveStep b g)`
   and `(dynIter, dynCumSum)`, invariance of $(0, 1)$ and $[0, 1]$, and continuity of `varRateIter`,
   `dynIter`, and `dynRate`.
2. **Dynamic absorbing set $\Delta$ (Lemmas 4.1--4.2, Corollary 4.3)**: non-trivial bounds of
   `dynAbsorbingSet`, forward invariance (`varRateIter_mapsTo_dynAbsorbingSet`), finite-time
   absorption of compact subintervals $[\gamma, \zeta] \subset (0, 1)$, and uniform separation from
   $\{0, 1\}$ (`varRateIter_uniform_bound`).
3. **Closed-form representation and Cesàro means (Eq. `eq:MWU-varying`, Lemmas 4.4--4.6,
   Fact B.5)**: exponential log-odds formula, uniform bound and $o(1)$ Cesàro average of weighted
   deviations $a_i (x_i - b)$, uniform convergence `dynRate b g a₀ → g 0` on
   $[\gamma, \zeta] \subset (0, 1)$, and Cesàro convergence of $x_n(x_0)$ to $b$.
4. **Uniform fixed-rate approximation (Lemma 4.7)**: Lipschitz bounds for `mwuMap` in both
   arguments and uniform convergence of $x_{n+k}(x_0)$ to $f^{[k]}(x_n(x_0), a^\star, b)$.

## Main declarations

- `Papers.«arxiv-2306.01032».nonautonomousOrbit_normAdaptiveStep_fst`,
  `Papers.«arxiv-2306.01032».nonautonomousOrbit_normAdaptiveStep_snd`
- `Papers.«arxiv-2306.01032».dynAbsorbingSet_nonempty_bounds`,
  `Papers.«arxiv-2306.01032».varRateIter_mapsTo_dynAbsorbingSet`,
  `Papers.«arxiv-2306.01032».varRateIter_absorption`,
  `Papers.«arxiv-2306.01032».varRateIter_uniform_bound`
- `Papers.«arxiv-2306.01032».varRateIter_closedForm`,
  `Papers.«arxiv-2306.01032».varRateIter_cesaro_weighted_tendsto_zero`,
  `Papers.«arxiv-2306.01032».dynRate_tendstoUniformlyOn`,
  `Papers.«arxiv-2306.01032».varRateIter_cesaro_tendsto`
- `Papers.«arxiv-2306.01032».mwuMap_lipschitz_left`,
  `Papers.«arxiv-2306.01032».mwuMap_lipschitz_right`,
  `Papers.«arxiv-2306.01032».varRateIter_tendstoUniformlyOn_iterate`,
  `Papers.«arxiv-2306.01032».dynIter_tendstoUniformlyOn_iterate`

## Source correspondence

- `Body/DynamicRate.tex` (`arXiv:2306.01032v2`):
  - Absorbing set $\Delta$ (line 5): `dynAbsorbingSet_nonempty_bounds`,
    `perpetualSet_subset_dynAbsorbingSet`
  - Lemma `lemma:forward-dynamic` (lines 9--14): `varRateIter_mapsTo_dynAbsorbingSet`,
    `dynIter_mapsTo_dynAbsorbingSet`
  - Lemma `lemma:absorption-dynamic` (lines 17--22): `varRateIter_absorption`, `dynIter_absorption`
  - Corollary `corollary:bound` (lines 26--31): `varRateIter_uniform_bound`, `dynIter_uniform_bound`
  - Equation `eq:MWU-varying` (line 38): `varRateIter_closedForm`, `dynIter_closedForm`
  - Lemma `ref:average` (lines 41--46): `varRateIter_cesaro_weighted_tendsto_zero`,
    `dynIter_cesaro_weighted_tendsto_zero`, `dynCumSum_div_tendsto_zero`
  - Lemma `ref:uniform` (lines 50--52): `dynRate_tendstoUniformlyOn`
  - Lemma `ref:cesaro` (lines 55--60): `varRateIter_cesaro_tendsto`, `dynIter_cesaro_tendsto`
  - Lemma `lemma:dynamic-strong-convergence` (lines 65--70):
    `varRateIter_tendstoUniformlyOn_iterate_two`, `varRateIter_tendstoUniformlyOn_iterate`,
    `dynIter_tendstoUniformlyOn_iterate`
- `Appendix/OmittedProofsDynamicRate_new.tex` (lines 1--179):
  - Fact B.5 (lines 125--127): `tendsto_cesaro_add_one`
  - Restated Lemmas `app:lemma:forward-dynamic`--`app:lemma:dynamic-strong-convergence`
-/

public section

namespace Papers.arxiv_2306_01032

open Set Function Filter Topology

/-! ### 1. Bridge, invariance, and continuity API for `varRateIter` and `dynIter` -/

section BridgeAndRegularity

private lemma nonautonomousOrbit_normAdaptiveStep_aux (b : ℝ) (g : ℝ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    nonautonomousOrbit (normAdaptiveStep b g) z₀ n 0 = dynIter b g (g (z₀ 1)) n (z₀ 0) ∧
      g (nonautonomousOrbit (normAdaptiveStep b g) z₀ n 1) =
        dynRate b g (g (z₀ 1)) n (z₀ 0) ∧
      (1 ≤ n →
        nonautonomousOrbit (normAdaptiveStep b g) z₀ n 1 =
          dynCumSum b g (g (z₀ 1)) n (z₀ 0) / (n : ℝ)) := by
  induction n with
  | zero =>
    refine ⟨by rw [nonautonomousOrbit_zero, dynIter_zero],
      by rw [nonautonomousOrbit_zero, dynRate_zero], fun h ↦ by omega⟩
  | succ n ih =>
    rcases ih with ⟨ih0, ihg, ih1⟩
    have hstep :
        nonautonomousOrbit (normAdaptiveStep b g) z₀ (n + 1) =
          normAdaptiveStep b g (nonautonomousOrbit (normAdaptiveStep b g) z₀ n) n :=
      nonautonomousOrbit_succ _ _ _
    have hfst :
        nonautonomousOrbit (normAdaptiveStep b g) z₀ (n + 1) 0 =
          dynIter b g (g (z₀ 1)) (n + 1) (z₀ 0) := by
      rw [hstep, normAdaptiveStep_apply]
      change mwuMap (g (nonautonomousOrbit (normAdaptiveStep b g) z₀ n 1)) b
        (nonautonomousOrbit (normAdaptiveStep b g) z₀ n 0) = _
      rw [ihg, ih0, dynIter_succ]
    have hsnd :
        nonautonomousOrbit (normAdaptiveStep b g) z₀ (n + 1) 1 =
          dynCumSum b g (g (z₀ 1)) (n + 1) (z₀ 0) / ((n + 1 : ℕ) : ℝ) := by
      rw [hstep, normAdaptiveStep_apply]
      change ((n : ℝ) * nonautonomousOrbit (normAdaptiveStep b g) z₀ n 1 +
          g (nonautonomousOrbit (normAdaptiveStep b g) z₀ n 1) *
            (nonautonomousOrbit (normAdaptiveStep b g) z₀ n 0 - b)) / ((n : ℝ) + 1) = _
      rw [ihg, ih0, dynCumSum_succ, Nat.cast_succ]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hnc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        rw [ih1 hn1, mul_div_cancel₀ _ hnc]
    refine ⟨hfst, ?_, fun _ ↦ hsnd⟩
    rw [hsnd, Nat.cast_succ, dynRate_succ]

/-- First coordinate of `nonautonomousOrbit (normAdaptiveStep b g)` matches `dynIter`. -/
theorem nonautonomousOrbit_normAdaptiveStep_fst (b : ℝ) (g : ℝ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    nonautonomousOrbit (normAdaptiveStep b g) z₀ n 0 = dynIter b g (g (z₀ 1)) n (z₀ 0) :=
  (nonautonomousOrbit_normAdaptiveStep_aux b g z₀ n).1

/-- Second coordinate of `nonautonomousOrbit (normAdaptiveStep b g)` for $n \ge 1$ is the
normalized cumulative deviation `dynCumSum / n`. -/
theorem nonautonomousOrbit_normAdaptiveStep_snd (b : ℝ) (g : ℝ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n) :
    nonautonomousOrbit (normAdaptiveStep b g) z₀ n 1 =
      dynCumSum b g (g (z₀ 1)) n (z₀ 0) / (n : ℝ) :=
  (nonautonomousOrbit_normAdaptiveStep_aux b g z₀ n).2.2 hn

lemma varRateIter_mem_Ioo {b : ℝ} {aSeq : ℕ → ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 1) : varRateIter b aSeq n x₀ ∈ Ioo 0 1 := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [varRateIter_succ]
    exact mwuMap_mem_Ioo ih _ _

lemma varRateIter_mem_Icc {b : ℝ} {aSeq : ℕ → ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc 0 1) : varRateIter b aSeq n x₀ ∈ Icc 0 1 := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [varRateIter_succ]
    exact mwuMap_mem_Icc ih _ _

@[simp]
lemma varRateIter_zero_eq (b : ℝ) (aSeq : ℕ → ℝ → ℝ) (n : ℕ) :
    varRateIter b aSeq n 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [varRateIter_succ, ih, mwuMap_zero]

@[simp]
lemma varRateIter_one_eq (b : ℝ) (aSeq : ℕ → ℝ → ℝ) (n : ℕ) :
    varRateIter b aSeq n 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [varRateIter_succ, ih, mwuMap_one]

@[simp]
lemma varRateIter_self (b : ℝ) (aSeq : ℕ → ℝ → ℝ) (n : ℕ) :
    varRateIter b aSeq n b = b := by
  induction n with
  | zero => simp
  | succ n ih => rw [varRateIter_succ, ih, mwuMap_self]

lemma dynIter_mem_Ioo {b : ℝ} {g : ℝ → ℝ} {a₀ : ℝ} {n : ℕ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 1) : dynIter b g a₀ n x₀ ∈ Ioo 0 1 := by
  rw [dynIter_eq_varRateIter]
  exact varRateIter_mem_Ioo hx₀

lemma dynIter_mem_Icc {b : ℝ} {g : ℝ → ℝ} {a₀ : ℝ} {n : ℕ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc 0 1) : dynIter b g a₀ n x₀ ∈ Icc 0 1 := by
  rw [dynIter_eq_varRateIter]
  exact varRateIter_mem_Icc hx₀

@[simp]
lemma dynIter_self (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) :
    dynIter b g a₀ n b = b := by
  rw [dynIter_eq_varRateIter, varRateIter_self]

lemma dynRate_mem_Icc {b : ℝ} {g : ℝ → ℝ} {aMin aMax a₀ : ℝ}
    (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax) (n : ℕ) (x₀ : ℝ) :
    dynRate b g a₀ n x₀ ∈ Icc aMin aMax := by
  cases n with
  | zero => simpa using ha₀
  | succ n =>
    rw [dynRate_succ]
    exact hg_bnd _

theorem continuousOn_varRateIter {b : ℝ} {aSeq : ℕ → ℝ → ℝ} {s : Set ℝ}
    (hs : s ⊆ Icc 0 1) (ha : ∀ k, ContinuousOn (aSeq k) s) (n : ℕ) :
    ContinuousOn (varRateIter b aSeq n) s := by
  induction n with
  | zero =>
    have h0 : ContinuousOn (fun x : ℝ ↦ x) s := continuousOn_id
    exact h0.congr fun x _ ↦ varRateIter_zero b aSeq x
  | succ n ih =>
    have hcomp : ContinuousOn (fun x ↦ mwuMap (aSeq n x) b (varRateIter b aSeq n x)) s :=
      (continuousOn_mwuMap_uncurry b).comp ((ha n).prodMk ih)
        fun x hx ↦ ⟨trivial, varRateIter_mem_Icc (hs hx)⟩
    exact hcomp.congr fun x _ ↦ varRateIter_succ b aSeq n x

private lemma continuousOn_dynTriple_aux {b : ℝ} {g : ℝ → ℝ} {a₀ : ℝ} {s : Set ℝ}
    (hs : s ⊆ Icc 0 1) (hg : Continuous g) (n : ℕ) :
    ContinuousOn (dynIter b g a₀ n) s ∧
      ContinuousOn (dynRate b g a₀ n) s ∧
      ContinuousOn (dynCumSum b g a₀ n) s := by
  induction n with
  | zero =>
    have h0 : ContinuousOn (fun x : ℝ ↦ x) s := continuousOn_id
    have hc1 : ContinuousOn (fun _ : ℝ ↦ a₀) s := continuousOn_const
    have hc2 : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) s := continuousOn_const
    refine ⟨h0.congr fun x _ ↦ dynIter_zero b g a₀ x,
      hc1.congr fun x _ ↦ dynRate_zero b g a₀ x,
      hc2.congr fun x _ ↦ dynCumSum_zero b g a₀ x⟩
  | succ n ih =>
    rcases ih with ⟨ih_iter, ih_rate, ih_sum⟩
    have h_iter : ContinuousOn (dynIter b g a₀ (n + 1)) s :=
      ((continuousOn_mwuMap_uncurry b).comp (ih_rate.prodMk ih_iter)
        fun x hx ↦ ⟨trivial, dynIter_mem_Icc (hs hx)⟩).congr
        fun x _ ↦ dynIter_succ b g a₀ n x
    have h_sum : ContinuousOn (dynCumSum b g a₀ (n + 1)) s :=
      (ih_sum.add (ih_rate.mul (ih_iter.sub continuousOn_const))).congr
        fun x _ ↦ dynCumSum_succ b g a₀ n x
    have h_rate : ContinuousOn (dynRate b g a₀ (n + 1)) s :=
      (hg.comp_continuousOn (h_sum.div_const _)).congr
        fun x _ ↦ dynRate_succ b g a₀ n x
    exact ⟨h_iter, h_rate, h_sum⟩

theorem continuousOn_dynIter {b : ℝ} {g : ℝ → ℝ} {a₀ : ℝ} {s : Set ℝ}
    (hs : s ⊆ Icc 0 1) (hg : Continuous g) (n : ℕ) :
    ContinuousOn (dynIter b g a₀ n) s :=
  (continuousOn_dynTriple_aux hs hg n).1

theorem continuousOn_dynRate {b : ℝ} {g : ℝ → ℝ} {a₀ : ℝ} {s : Set ℝ}
    (hs : s ⊆ Icc 0 1) (hg : Continuous g) (n : ℕ) :
    ContinuousOn (dynRate b g a₀ n) s :=
  (continuousOn_dynTriple_aux hs hg n).2.1

end BridgeAndRegularity

/-! ### 2. Properties of the dynamic absorbing set $\Delta$ and Lemmas 4.1--4.2, Corollary 4.3 -/

section AbsorbingAndBounds

private lemma continuousOn_xMax_Ioi : ContinuousOn xMax (Ioi (4 : ℝ)) := by
  have hrad : ContinuousOn (fun a : ℝ ↦ 1 / 4 - 1 / a) (Ioi 4) :=
    continuousOn_const.sub
      (continuousOn_const.div continuousOn_id fun a ha ↦ ne_of_gt (by linarith [mem_Ioi.mp ha]))
  have hcont : ContinuousOn (fun a : ℝ ↦ 1 / 2 - Real.sqrt (1 / 4 - 1 / a)) (Ioi 4) :=
    continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn hrad)
  exact hcont.congr fun a _ ↦ xMax_def a

private lemma continuousOn_xMin_Ioi : ContinuousOn xMin (Ioi (4 : ℝ)) := by
  have hrad : ContinuousOn (fun a : ℝ ↦ 1 / 4 - 1 / a) (Ioi 4) :=
    continuousOn_const.sub
      (continuousOn_const.div continuousOn_id fun a ha ↦ ne_of_gt (by linarith [mem_Ioi.mp ha]))
  have hcont : ContinuousOn (fun a : ℝ ↦ 1 / 2 + Real.sqrt (1 / 4 - 1 / a)) (Ioi 4) :=
    continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn hrad)
  exact hcont.congr fun a _ ↦ xMin_def a

private lemma continuousOn_fMax_Ioi (b : ℝ) : ContinuousOn (fun a ↦ fMax a b) (Ioi 4) := by
  have hcont : ContinuousOn (fun a ↦ mwuMap a b (xMax a)) (Ioi 4) :=
    (continuousOn_mwuMap_uncurry b).comp (continuousOn_id.prodMk continuousOn_xMax_Ioi)
      fun a ha ↦ by
        obtain ⟨h1, h2, _, _⟩ := xMax_bounds ha
        exact ⟨trivial, h1.le, by linarith⟩
  exact hcont.congr fun a _ ↦ fMax_def a b

private lemma continuousOn_fMin_Ioi (b : ℝ) : ContinuousOn (fun a ↦ fMin a b) (Ioi 4) := by
  have hcont : ContinuousOn (fun a ↦ mwuMap a b (xMin a)) (Ioi 4) :=
    (continuousOn_mwuMap_uncurry b).comp (continuousOn_id.prodMk continuousOn_xMin_Ioi)
      fun a ha ↦ by
        obtain ⟨_, _, h3, h4⟩ := xMax_bounds ha
        exact ⟨trivial, by linarith, h4.le⟩
  exact hcont.congr fun a _ ↦ fMin_def a b

/-- Non-trivial separation of the endpoints of `dynAbsorbingSet` inside $(0, 1)$ when
$a_{\min} > s_b$. -/
theorem dynAbsorbingSet_nonempty_bounds {b aMin aMax : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax) :
    0 < sInf ((fun a ↦ fMin a b) '' Icc aMin aMax) ∧
      sInf ((fun a ↦ fMin a b) '' Icc aMin aMax) < b ∧
      b < sSup ((fun a ↦ fMax a b) '' Icc aMin aMax) ∧
      sSup ((fun a ↦ fMax a b) '' Icc aMin aMax) < 1 := by
  have ha4 : 4 < aMin := (four_lt_sThreshold hb).trans haMin
  have hsub : Icc aMin aMax ⊆ Ioi 4 := fun a ha ↦ ha4.trans_le ha.1
  have hne : (Icc aMin aMax).Nonempty := nonempty_Icc.mpr hle
  obtain ⟨a₁, ha₁_mem, ha₁_min⟩ :=
    isCompact_Icc.exists_isMinOn hne ((continuousOn_fMin_Ioi b).mono hsub)
  obtain ⟨a₂, ha₂_mem, ha₂_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne ((continuousOn_fMax_Ioi b).mono hsub)
  have hinf_eq : sInf ((fun a ↦ fMin a b) '' Icc aMin aMax) = fMin a₁ b := by
    apply le_antisymm
    · exact csInf_le ⟨fMin a₁ b, fun y ⟨a, ha, hy⟩ ↦ hy ▸ ha₁_min ha⟩
        (mem_image_of_mem _ ha₁_mem)
    · exact le_csInf (hne.image _) fun y ⟨a, ha, hy⟩ ↦ hy ▸ ha₁_min ha
  have hsup_eq : sSup ((fun a ↦ fMax a b) '' Icc aMin aMax) = fMax a₂ b := by
    apply le_antisymm
    · exact csSup_le (hne.image _) fun y ⟨a, ha, hy⟩ ↦ hy ▸ ha₂_max ha
    · exact le_csSup ⟨fMax a₂ b, fun y ⟨a, ha, hy⟩ ↦ hy ▸ ha₂_max ha⟩
        (mem_image_of_mem _ ha₂_mem)
  rw [hinf_eq, hsup_eq]
  have ha₁_s : sThreshold b < a₁ := haMin.trans_le ha₁_mem.1
  have ha₂_s : sThreshold b < a₂ := haMin.trans_le ha₂_mem.1
  refine ⟨(fMin_pos_and_fMax_lt_one ((four_lt_sThreshold hb).trans ha₁_s) b).1,
    (fMin_lt_and_lt_fMax hb ha₁_s).1,
    (fMin_lt_and_lt_fMax hb ha₂_s).2,
    (fMin_pos_and_fMax_lt_one ((four_lt_sThreshold hb).trans ha₂_s) b).2⟩

/-- Every perpetual set $\mathcal{F}(a)$ for $a \in [a_{\min}, a_{\max}]$ ($a_{\min} > 4$) is
contained in `dynAbsorbingSet aMin aMax b`. -/
theorem perpetualSet_subset_dynAbsorbingSet {b aMin aMax a : ℝ}
    (_hle : aMin ≤ aMax) (ha : a ∈ Icc aMin aMax) (haMin : 4 < aMin) :
    perpetualSet a b ⊆ dynAbsorbingSet aMin aMax b := by
  have hbdd_min : BddBelow ((fun α ↦ fMin α b) '' Icc aMin aMax) :=
    ⟨0, fun y ⟨α, hα, hy⟩ ↦ hy ▸ (fMin_pos_and_fMax_lt_one (haMin.trans_le hα.1) b).1.le⟩
  have hbdd_max : BddAbove ((fun α ↦ fMax α b) '' Icc aMin aMax) :=
    ⟨1, fun y ⟨α, hα, hy⟩ ↦ hy ▸ (fMin_pos_and_fMax_lt_one (haMin.trans_le hα.1) b).2.le⟩
  rw [perpetualSet_def, dynAbsorbingSet_def]
  exact Icc_subset_Icc (csInf_le hbdd_min (mem_image_of_mem _ ha))
    (le_csSup hbdd_max (mem_image_of_mem _ ha))

private lemma mwuMap_mapsTo_dynAbsorbingSet {b aMin aMax a : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (ha : a ∈ Icc aMin aMax) :
    MapsTo (mwuMap a b) (dynAbsorbingSet aMin aMax b) (dynAbsorbingSet aMin aMax b) := by
  intro x hx
  obtain ⟨hL_pos, _, _, hU_lt⟩ := dynAbsorbingSet_nonempty_bounds hb haMin hle
  have ha4 : 4 < aMin := (four_lt_sThreshold hb).trans haMin
  have ha_s : sThreshold b < a := haMin.trans_le ha.1
  have hsub : perpetualSet a b ⊆ dynAbsorbingSet aMin aMax b :=
    perpetualSet_subset_dynAbsorbingSet hle ha ha4
  rw [dynAbsorbingSet_def] at hx ⊢
  have hx0 : 0 < x := hL_pos.trans_le hx.1
  have hx1 : x < 1 := hx.2.trans_lt hU_lt
  rcases lt_or_ge x (fMin a b) with hlt | hge
  · have hmem := mwuMap_mem_Ioc_of_lt_fMin hb ha_s ⟨hx0, hlt⟩
    have hfMax_mem : fMax a b ∈ dynAbsorbingSet aMin aMax b :=
      hsub (mem_perpetualSet_iff.mpr ⟨(fMin_lt_fMax (ha4.trans_le ha.1) b).le, le_rfl⟩)
    rw [dynAbsorbingSet_def] at hfMax_mem
    exact ⟨hx.1.trans hmem.1.le, hmem.2.trans hfMax_mem.2⟩
  · rcases lt_or_ge (fMax a b) x with hgt | hle_fMax
    · have hmem := mwuMap_mem_Ico_of_fMax_lt hb ha_s ⟨hgt, hx1⟩
      have hfMin_mem : fMin a b ∈ dynAbsorbingSet aMin aMax b :=
        hsub (mem_perpetualSet_iff.mpr ⟨le_rfl, (fMin_lt_fMax (ha4.trans_le ha.1) b).le⟩)
      rw [dynAbsorbingSet_def] at hfMin_mem
      exact ⟨hfMin_mem.1.trans hmem.1, hmem.2.le.trans hx.2⟩
    · have hmem := hsub (mapsTo_perpetualSet hb ha_s (mem_perpetualSet_iff.mpr ⟨hge, hle_fMax⟩))
      rwa [dynAbsorbingSet_def] at hmem

/-- **Lemma 4.1 (`lemma:forward-dynamic`, `app:lemma:forward-dynamic`)**: for $a_{\min} > s_b$,
`dynAbsorbingSet aMin aMax b` is forward invariant under `varRateIter b aSeq`. -/
theorem varRateIter_mapsTo_dynAbsorbingSet {b aMin aMax : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax) (n : ℕ) (x₀ : ℝ)
    (hx : varRateIter b aSeq n x₀ ∈ dynAbsorbingSet aMin aMax b) :
    varRateIter b aSeq (n + 1) x₀ ∈ dynAbsorbingSet aMin aMax b := by
  rw [varRateIter_succ]
  exact mwuMap_mapsTo_dynAbsorbingSet hb haMin hle (haSeq n x₀) hx

/-- **Lemma 4.1** specialized to `dynIter b g a₀`. -/
theorem dynIter_mapsTo_dynAbsorbingSet {b aMin aMax : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax) (n : ℕ) (x₀ : ℝ)
    (hx : dynIter b g a₀ n x₀ ∈ dynAbsorbingSet aMin aMax b) :
    dynIter b g a₀ (n + 1) x₀ ∈ dynAbsorbingSet aMin aMax b := by
  rw [dynIter_eq_varRateIter] at hx ⊢
  exact varRateIter_mapsTo_dynAbsorbingSet hb haMin hle (dynRate_mem_Icc hg_bnd ha₀) n x₀ hx

private lemma varRateIter_mapsTo_dynAbsorbingSet_add {b aMin aMax : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax) {m n : ℕ} {x₀ : ℝ} (hmn : m ≤ n)
    (hx : varRateIter b aSeq m x₀ ∈ dynAbsorbingSet aMin aMax b) :
    varRateIter b aSeq n x₀ ∈ dynAbsorbingSet aMin aMax b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [← add_assoc]
    exact varRateIter_mapsTo_dynAbsorbingSet hb haMin hle haSeq (m + k) x₀ (ih (by omega))

private lemma varRateIter_absorb_left {b aMin aMax γ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax) (hγ : 0 < γ)
    (hγL : γ < sInf ((fun a ↦ fMin a b) '' Icc aMin aMax)) :
    ∃ n₁ : ℕ, ∀ x₀ ∈ Ico γ (sInf ((fun a ↦ fMin a b) '' Icc aMin aMax)),
      varRateIter b aSeq n₁ x₀ ∈ dynAbsorbingSet aMin aMax b := by
  set L := sInf ((fun a ↦ fMin a b) '' Icc aMin aMax)
  obtain ⟨_, hL_lt, _, hU_lt⟩ := dynAbsorbingSet_nonempty_bounds hb haMin hle
  have ha4 : 4 < aMin := (four_lt_sThreshold hb).trans haMin
  have hsub : Icc aMin aMax ×ˢ Icc γ L ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (subset_univ _) fun _ hx ↦ ⟨hγ.le.trans hx.1, hx.2.trans (hL_lt.le.trans hb.2.le)⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ mwuMap p.1 b p.2 - p.2) (Icc aMin aMax ×ˢ Icc γ L) :=
    ((continuousOn_mwuMap_uncurry b).mono hsub).sub continuousOn_snd
  obtain ⟨p₁, hp₁_mem, hp₁_min⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ((nonempty_Icc.mpr hle).prod (nonempty_Icc.mpr hγL.le)) hcont
  set ξ₁ := mwuMap p₁.1 b p₁.2 - p₁.2
  have hξ₁_pos : 0 < ξ₁ := by
    have ha_pos : 0 < p₁.1 := by linarith [hp₁_mem.1.1]
    have hx_pos : 0 < p₁.2 := hγ.trans_le hp₁_mem.2.1
    have hx_b : p₁.2 < b := hp₁_mem.2.2.trans_lt hL_lt
    exact sub_pos.mpr (lt_mwuMap_of_lt ha_pos hx_pos hx_b (hx_b.trans hb.2))
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((L - γ) / ξ₁)
  refine ⟨n₁, fun x₀ hx₀ ↦ ?_⟩
  have hstep : ∀ k : ℕ,
      varRateIter b aSeq k x₀ ∈ dynAbsorbingSet aMin aMax b ∨
        (γ + (k : ℝ) * ξ₁ ≤ varRateIter b aSeq k x₀ ∧ varRateIter b aSeq k x₀ < L) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hx₀)
    | succ k ih =>
      rcases ih with h_in | ⟨hk_lb, hk_lt⟩
      · exact Or.inl (varRateIter_mapsTo_dynAbsorbingSet hb haMin hle haSeq k x₀ h_in)
      · have hk_mem : varRateIter b aSeq k x₀ ∈ Icc γ L :=
          ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k, hξ₁_pos], hk_lt.le⟩
        have hdiff : ξ₁ ≤ mwuMap (aSeq k x₀) b (varRateIter b aSeq k x₀) -
            varRateIter b aSeq k x₀ := hp₁_min (mk_mem_prod (haSeq k x₀) hk_mem)
        have h_next_lb : γ + ((k + 1 : ℕ) : ℝ) * ξ₁ ≤ varRateIter b aSeq (k + 1) x₀ := by
          rw [varRateIter_succ, Nat.cast_succ]
          linarith
        have ha_s : sThreshold b < aSeq k x₀ := haMin.trans_le (haSeq k x₀).1
        have hfMin_mem : fMin (aSeq k x₀) b ∈ dynAbsorbingSet aMin aMax b :=
          perpetualSet_subset_dynAbsorbingSet hle (haSeq k x₀) ha4
            (mem_perpetualSet_iff.mpr ⟨le_rfl, (fMin_lt_fMax (ha4.trans_le (haSeq k x₀).1) b).le⟩)
        have hfMax_mem : fMax (aSeq k x₀) b ∈ dynAbsorbingSet aMin aMax b :=
          perpetualSet_subset_dynAbsorbingSet hle (haSeq k x₀) ha4
            (mem_perpetualSet_iff.mpr ⟨(fMin_lt_fMax (ha4.trans_le (haSeq k x₀).1) b).le, le_rfl⟩)
        rw [dynAbsorbingSet_def] at hfMin_mem hfMax_mem
        have h_lt_fMin : varRateIter b aSeq k x₀ < fMin (aSeq k x₀) b :=
          hk_lt.trans_le hfMin_mem.1
        have h_pos_k : 0 < varRateIter b aSeq k x₀ := hγ.trans_le hk_mem.1
        have h_next_ub : varRateIter b aSeq (k + 1) x₀ ≤
            sSup ((fun a ↦ fMax a b) '' Icc aMin aMax) := by
          rw [varRateIter_succ]
          exact (mwuMap_mem_Ioc_of_lt_fMin hb ha_s ⟨h_pos_k, h_lt_fMin⟩).2.trans hfMax_mem.2
        rcases lt_or_ge (varRateIter b aSeq (k + 1) x₀) L with hlt | hge
        · exact Or.inr ⟨h_next_lb, hlt⟩
        · exact Or.inl (by rw [dynAbsorbingSet_def]; exact ⟨hge, h_next_ub⟩)
  rcases hstep n₁ with h_in | ⟨hn₁_lb, hn₁_lt⟩
  · exact h_in
  · exfalso
    have : L < γ + (n₁ : ℝ) * ξ₁ := by
      have := (div_lt_iff₀ hξ₁_pos).mp hn₁
      linarith
    linarith

private lemma varRateIter_absorb_right {b aMin aMax ζ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax) (hζ : ζ < 1)
    (hUζ : sSup ((fun a ↦ fMax a b) '' Icc aMin aMax) < ζ) :
    ∃ n₂ : ℕ, ∀ x₀ ∈ Ioc (sSup ((fun a ↦ fMax a b) '' Icc aMin aMax)) ζ,
      varRateIter b aSeq n₂ x₀ ∈ dynAbsorbingSet aMin aMax b := by
  set U := sSup ((fun a ↦ fMax a b) '' Icc aMin aMax)
  obtain ⟨hL_pos, _, hU_gt, _⟩ := dynAbsorbingSet_nonempty_bounds hb haMin hle
  have ha4 : 4 < aMin := (four_lt_sThreshold hb).trans haMin
  have hsub : Icc aMin aMax ×ˢ Icc U ζ ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (subset_univ _) fun _ hx ↦ ⟨(hb.1.trans hU_gt).le.trans hx.1, hx.2.trans hζ.le⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - mwuMap p.1 b p.2) (Icc aMin aMax ×ˢ Icc U ζ) :=
    continuousOn_snd.sub ((continuousOn_mwuMap_uncurry b).mono hsub)
  obtain ⟨p₂, hp₂_mem, hp₂_min⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ((nonempty_Icc.mpr hle).prod (nonempty_Icc.mpr hUζ.le)) hcont
  set ξ₂ := p₂.2 - mwuMap p₂.1 b p₂.2
  have hξ₂_pos : 0 < ξ₂ := by
    have ha_pos : 0 < p₂.1 := by linarith [hp₂_mem.1.1]
    have hb_x : b < p₂.2 := hU_gt.trans_le hp₂_mem.2.1
    have hx1 : p₂.2 < 1 := hp₂_mem.2.2.trans_lt hζ
    exact sub_pos.mpr (mwuMap_lt_of_gt ha_pos (hb.1.trans hb_x) hb_x hx1)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((ζ - U) / ξ₂)
  refine ⟨n₂, fun x₀ hx₀ ↦ ?_⟩
  have hstep : ∀ k : ℕ,
      varRateIter b aSeq k x₀ ∈ dynAbsorbingSet aMin aMax b ∨
        (U < varRateIter b aSeq k x₀ ∧ varRateIter b aSeq k x₀ ≤ ζ - (k : ℝ) * ξ₂) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hx₀)
    | succ k ih =>
      rcases ih with h_in | ⟨hk_gt, hk_ub⟩
      · exact Or.inl (varRateIter_mapsTo_dynAbsorbingSet hb haMin hle haSeq k x₀ h_in)
      · have hk_mem : varRateIter b aSeq k x₀ ∈ Icc U ζ :=
          ⟨hk_gt.le, by nlinarith [Nat.cast_nonneg (α := ℝ) k, hξ₂_pos]⟩
        have hdiff : ξ₂ ≤ varRateIter b aSeq k x₀ -
            mwuMap (aSeq k x₀) b (varRateIter b aSeq k x₀) :=
          hp₂_min (mk_mem_prod (haSeq k x₀) hk_mem)
        have h_next_ub : varRateIter b aSeq (k + 1) x₀ ≤ ζ - ((k + 1 : ℕ) : ℝ) * ξ₂ := by
          rw [varRateIter_succ, Nat.cast_succ]
          linarith
        have ha_s : sThreshold b < aSeq k x₀ := haMin.trans_le (haSeq k x₀).1
        have hfMin_mem : fMin (aSeq k x₀) b ∈ dynAbsorbingSet aMin aMax b :=
          perpetualSet_subset_dynAbsorbingSet hle (haSeq k x₀) ha4
            (mem_perpetualSet_iff.mpr ⟨le_rfl, (fMin_lt_fMax (ha4.trans_le (haSeq k x₀).1) b).le⟩)
        have hfMax_mem : fMax (aSeq k x₀) b ∈ dynAbsorbingSet aMin aMax b :=
          perpetualSet_subset_dynAbsorbingSet hle (haSeq k x₀) ha4
            (mem_perpetualSet_iff.mpr ⟨(fMin_lt_fMax (ha4.trans_le (haSeq k x₀).1) b).le, le_rfl⟩)
        rw [dynAbsorbingSet_def] at hfMin_mem hfMax_mem
        have h_fMax_lt : fMax (aSeq k x₀) b < varRateIter b aSeq k x₀ :=
          hfMax_mem.2.trans_lt hk_gt
        have hk_lt1 : varRateIter b aSeq k x₀ < 1 := hk_mem.2.trans_lt hζ
        have h_next_lb :
            sInf ((fun a ↦ fMin a b) '' Icc aMin aMax) ≤ varRateIter b aSeq (k + 1) x₀ := by
          rw [varRateIter_succ]
          exact hfMin_mem.1.trans (mwuMap_mem_Ico_of_fMax_lt hb ha_s ⟨h_fMax_lt, hk_lt1⟩).1
        rcases lt_or_ge U (varRateIter b aSeq (k + 1) x₀) with hgt | hle_U
        · exact Or.inr ⟨hgt, h_next_ub⟩
        · exact Or.inl (by rw [dynAbsorbingSet_def]; exact ⟨h_next_lb, hle_U⟩)
  rcases hstep n₂ with h_in | ⟨hn₂_gt, hn₂_ub⟩
  · exact h_in
  · exfalso
    have : ζ - (n₂ : ℝ) * ξ₂ < U := by
      have := (div_lt_iff₀ hξ₂_pos).mp hn₂
      linarith
    linarith

/-- **Lemma 4.2 (`lemma:absorption-dynamic`, `app:lemma:absorption-dynamic`)**: for
$a_{\min} > s_b$, every compact subinterval $[\gamma, \zeta] \subset (0, 1)$ is absorbed into
`dynAbsorbingSet aMin aMax b` in finitely many steps. -/
theorem varRateIter_absorption {b aMin aMax γ ζ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax) (hsub : Icc γ ζ ⊆ Ioo 0 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x₀ ∈ Icc γ ζ,
      varRateIter b aSeq n x₀ ∈ dynAbsorbingSet aMin aMax b := by
  rcases lt_or_ge ζ γ with h_empty | hγζ
  · exact ⟨0, fun _ _ x₀ hx₀ ↦ absurd (hx₀.1.trans hx₀.2) h_empty.not_ge⟩
  · have hγ_mem : γ ∈ Ioo 0 1 := hsub (left_mem_Icc.mpr hγζ)
    have hζ_mem : ζ ∈ Ioo 0 1 := hsub (right_mem_Icc.mpr hγζ)
    set L := sInf ((fun a ↦ fMin a b) '' Icc aMin aMax)
    set U := sSup ((fun a ↦ fMax a b) '' Icc aMin aMax)
    have ⟨n₁, hn₁⟩ :
        ∃ n₁ : ℕ, ∀ x₀ ∈ Ico γ L, varRateIter b aSeq n₁ x₀ ∈ dynAbsorbingSet aMin aMax b := by
      rcases lt_or_ge γ L with hγL | hLγ
      · exact varRateIter_absorb_left hb haMin hle haSeq hγ_mem.1 hγL
      · exact ⟨0, fun x₀ hx₀ ↦ absurd hx₀.2 (hLγ.trans hx₀.1).not_gt⟩
    have ⟨n₂, hn₂⟩ :
        ∃ n₂ : ℕ, ∀ x₀ ∈ Ioc U ζ, varRateIter b aSeq n₂ x₀ ∈ dynAbsorbingSet aMin aMax b := by
      rcases lt_or_ge U ζ with hUζ | hζU
      · exact varRateIter_absorb_right hb haMin hle haSeq hζ_mem.2 hUζ
      · exact ⟨0, fun x₀ hx₀ ↦ absurd hx₀.1 (hx₀.2.trans hζU).not_gt⟩
    refine ⟨max n₁ n₂, fun n hn x₀ hx₀ ↦ ?_⟩
    rcases lt_or_ge x₀ L with hltL | hgeL
    · exact varRateIter_mapsTo_dynAbsorbingSet_add hb haMin hle haSeq
        ((le_max_left n₁ n₂).trans hn) (hn₁ x₀ ⟨hx₀.1, hltL⟩)
    · rcases lt_or_ge U x₀ with hgtU | hleU
      · exact varRateIter_mapsTo_dynAbsorbingSet_add hb haMin hle haSeq
          ((le_max_right n₁ n₂).trans hn) (hn₂ x₀ ⟨hgtU, hx₀.2⟩)
      · exact varRateIter_mapsTo_dynAbsorbingSet_add hb haMin hle haSeq (Nat.zero_le n)
          (by simpa [dynAbsorbingSet_def] using ⟨hgeL, hleU⟩)

/-- **Lemma 4.2** specialized to `dynIter b g a₀`. -/
theorem dynIter_absorption {b aMin aMax γ ζ : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax) (hsub : Icc γ ζ ⊆ Ioo 0 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x₀ ∈ Icc γ ζ,
      dynIter b g a₀ n x₀ ∈ dynAbsorbingSet aMin aMax b := by
  simp_rw [dynIter_eq_varRateIter]
  exact varRateIter_absorption hb haMin hle (dynRate_mem_Icc hg_bnd ha₀) hsub

/-- **Corollary 4.3 (`corollary:bound`)**: for $a_{\min} > s_b$ and
$[\gamma, \zeta] \subset (0, 1)$, all iterates $x_n(x_0)$ remain uniformly bounded away from
$\{0, 1\}$. -/
theorem varRateIter_uniform_bound {b aMin aMax γ ζ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax) (hsub : Icc γ ζ ⊆ Ioo 0 1) :
    ∃ δ > 0, δ < 1 / 2 ∧ ∀ n : ℕ, ∀ x₀ ∈ Icc γ ζ, varRateIter b aSeq n x₀ ∈ Ioo δ (1 - δ) := by
  rcases lt_or_ge ζ γ with h_empty | hγζ
  · exact ⟨1 / 4, by norm_num, by norm_num,
      fun _ x₀ hx₀ ↦ absurd (hx₀.1.trans hx₀.2) h_empty.not_ge⟩
  · have hγ_pos : 0 < γ := (hsub (left_mem_Icc.mpr hγζ)).1
    have hζ_lt1 : ζ < 1 := (hsub (right_mem_Icc.mpr hγζ)).2
    obtain ⟨hL_pos, _, _, hU_lt⟩ := dynAbsorbingSet_nonempty_bounds hb haMin hle
    set L := sInf ((fun a ↦ fMin a b) '' Icc aMin aMax)
    set U := sSup ((fun a ↦ fMax a b) '' Icc aMin aMax)
    set m := min γ L
    set M := max ζ U
    have hm_pos : 0 < m := lt_min hγ_pos hL_pos
    have hM_lt1 : M < 1 := max_lt hζ_lt1 hU_lt
    have ha4 : 4 < aMin := (four_lt_sThreshold hb).trans haMin
    have h_inv : ∀ x₀ ∈ Icc γ ζ, ∀ n : ℕ, varRateIter b aSeq n x₀ ∈ Icc m M := by
      intro x₀ hx₀ n
      induction n with
      | zero =>
        rw [varRateIter_zero]
        exact ⟨(min_le_left _ _).trans hx₀.1, hx₀.2.trans (le_max_left _ _)⟩
      | succ n ih =>
        rw [varRateIter_succ]
        set a := aSeq n x₀
        set x := varRateIter b aSeq n x₀
        have ha_mem : a ∈ Icc aMin aMax := haSeq n x₀
        have ha_s : sThreshold b < a := haMin.trans_le ha_mem.1
        have hfMin_mem : fMin a b ∈ dynAbsorbingSet aMin aMax b :=
          perpetualSet_subset_dynAbsorbingSet hle ha_mem ha4
            (mem_perpetualSet_iff.mpr ⟨le_rfl, (fMin_lt_fMax (ha4.trans_le ha_mem.1) b).le⟩)
        have hfMax_mem : fMax a b ∈ dynAbsorbingSet aMin aMax b :=
          perpetualSet_subset_dynAbsorbingSet hle ha_mem ha4
            (mem_perpetualSet_iff.mpr ⟨(fMin_lt_fMax (ha4.trans_le ha_mem.1) b).le, le_rfl⟩)
        rw [dynAbsorbingSet_def] at hfMin_mem hfMax_mem
        rcases lt_or_ge x (fMin a b) with hlt | hge
        · have hmem := mwuMap_mem_Ioc_of_lt_fMin hb ha_s ⟨hm_pos.trans_le ih.1, hlt⟩
          exact ⟨ih.1.trans hmem.1.le, (hmem.2.trans hfMax_mem.2).trans (le_max_right _ _)⟩
        · rcases lt_or_ge (fMax a b) x with hgt | hle_fMax
          · have hmem := mwuMap_mem_Ico_of_fMax_lt hb ha_s ⟨hgt, ih.2.trans_lt hM_lt1⟩
            exact ⟨((min_le_right _ _).trans hfMin_mem.1).trans hmem.1, hmem.2.le.trans ih.2⟩
          · have hper := mapsTo_perpetualSet hb ha_s (mem_perpetualSet_iff.mpr ⟨hge, hle_fMax⟩)
            rw [mem_perpetualSet_iff] at hper
            exact ⟨((min_le_right _ _).trans hfMin_mem.1).trans hper.1,
              (hper.2.trans hfMax_mem.2).trans (le_max_right _ _)⟩
    set δ := min (1 / 4) (min (m / 2) ((1 - M) / 2))
    have hδ_pos : 0 < δ :=
      lt_min (by norm_num) (lt_min (half_pos hm_pos) (half_pos (sub_pos.mpr hM_lt1)))
    have hδ_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ_lt_m : δ < m :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hm_pos)
    have hδ_lt_1M : δ < 1 - M :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (sub_pos.mpr hM_lt1))
    refine ⟨δ, hδ_pos, hδ_half, fun n x₀ hx₀ ↦ ?_⟩
    have hmem := h_inv x₀ hx₀ n
    exact ⟨hδ_lt_m.trans_le hmem.1, hmem.2.trans_lt (by linarith)⟩

/-- **Corollary 4.3** specialized to `dynIter b g a₀`. -/
theorem dynIter_uniform_bound {b aMin aMax γ ζ : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax) (hsub : Icc γ ζ ⊆ Ioo 0 1) :
    ∃ δ > 0, δ < 1 / 2 ∧ ∀ n : ℕ, ∀ x₀ ∈ Icc γ ζ, dynIter b g a₀ n x₀ ∈ Ioo δ (1 - δ) := by
  simp_rw [dynIter_eq_varRateIter]
  exact varRateIter_uniform_bound hb haMin hle (dynRate_mem_Icc hg_bnd ha₀) hsub

end AbsorbingAndBounds

/-! ### 3. Closed-form log-odds formula, Cesàro means, and uniform convergence of `dynRate` -/

section ClosedFormAndCesaro

private lemma closedForm_denom_pos {x₀ S : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    0 < x₀ + (1 - x₀) * Real.exp S := by
  rcases eq_or_lt_of_le hx₀.1 with rfl | hx0
  · simp [Real.exp_pos]
  · exact add_pos_of_pos_of_nonneg hx0
      (mul_nonneg (sub_nonneg.mpr hx₀.2) (Real.exp_pos _).le)

/-- **Eq. `eq:MWU-varying`** (`Body/DynamicRate.tex`, line 38): exact closed-form representation of
`varRateIter b aSeq n x₀` in terms of cumulative weighted deviations. -/
theorem varRateIter_closedForm {b : ℝ} (aSeq : ℕ → ℝ → ℝ) (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc 0 1) :
    varRateIter b aSeq n x₀ =
      x₀ / (x₀ + (1 - x₀) *
        Real.exp (∑ i ∈ Finset.range n, aSeq i x₀ * (varRateIter b aSeq i x₀ - b))) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    set S := ∑ i ∈ Finset.range n, aSeq i x₀ * (varRateIter b aSeq i x₀ - b)
    set t := aSeq n x₀ * (varRateIter b aSeq n x₀ - b)
    have hD1 : 0 < x₀ + (1 - x₀) * Real.exp S := closedForm_denom_pos hx₀
    have hD2 : 0 < varRateIter b aSeq n x₀ +
        (1 - varRateIter b aSeq n x₀) * Real.exp t :=
      mwuMap_denom_pos (varRateIter_mem_Icc hx₀) (aSeq n x₀) b
    have hD3 : 0 < x₀ + (1 - x₀) * Real.exp (S + t) := closedForm_denom_pos hx₀
    have hD2' : 0 < x₀ / (x₀ + (1 - x₀) * Real.exp S) +
        (1 - x₀ / (x₀ + (1 - x₀) * Real.exp S)) * Real.exp t := ih ▸ hD2
    have hD3' : 0 < x₀ + (1 - x₀) * (Real.exp S * Real.exp t) := Real.exp_add S t ▸ hD3
    have hcf_n : varRateIter b aSeq n x₀ = x₀ / (x₀ + (1 - x₀) * Real.exp S) := ih
    rw [varRateIter_succ, mwuMap_def, Finset.sum_range_succ, Real.exp_add]
    change varRateIter b aSeq n x₀ /
        (varRateIter b aSeq n x₀ + (1 - varRateIter b aSeq n x₀) * Real.exp t) =
      x₀ / (x₀ + (1 - x₀) * (Real.exp S * Real.exp t))
    rw [hcf_n]
    field_simp [hD1.ne', hD2'.ne', hD3'.ne']
    ring

/-- **Eq. `eq:MWU-varying`** specialized to `dynIter b g a₀`. -/
theorem dynIter_closedForm {b : ℝ} (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc 0 1) :
    dynIter b g a₀ n x₀ =
      x₀ / (x₀ + (1 - x₀) *
        Real.exp (∑ i ∈ Finset.range n, dynRate b g a₀ i x₀ * (dynIter b g a₀ i x₀ - b))) := by
  simp_rw [dynIter_eq_varRateIter]
  exact varRateIter_closedForm (dynRate b g a₀) n hx₀

/-- Uniform bound on cumulative weighted deviations
$\left|\sum_{i=0}^{n-1} a_i(x_0)(x_i(x_0) - b)\right|$ over any compact subinterval
$[\gamma, \zeta] \subset (0, 1)$. -/
theorem varRateIter_cesaro_weighted_uniform_bound {b aMin aMax γ ζ : ℝ}
    {aSeq : ℕ → ℝ → ℝ} (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin)
    (hle : aMin ≤ aMax) (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax)
    (hsub : Icc γ ζ ⊆ Ioo 0 1) :
    ∃ C > 0, ∀ n : ℕ, ∀ x₀ ∈ Icc γ ζ,
      |∑ i ∈ Finset.range n, aSeq i x₀ * (varRateIter b aSeq i x₀ - b)| ≤ C := by
  obtain ⟨δ, hδ_pos, hδ_half, h_bnd⟩ :=
    varRateIter_uniform_bound hb haMin hle haSeq hsub
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hδ2_lt1 : δ ^ 2 < 1 := by nlinarith
  have hC_pos : 0 < -Real.log (δ ^ 2) := neg_pos.mpr (Real.log_neg hδ2_pos hδ2_lt1)
  refine ⟨-Real.log (δ ^ 2), hC_pos, fun n x₀ hx₀ ↦ ?_⟩
  set S := ∑ i ∈ Finset.range n, aSeq i x₀ * (varRateIter b aSeq i x₀ - b)
  have hx₀_bnd := h_bnd 0 x₀ hx₀
  rw [varRateIter_zero] at hx₀_bnd
  have hxn_bnd := h_bnd n x₀ hx₀
  have hx₀_mem : x₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨(hδ_pos.trans hx₀_bnd.1).le, (hx₀_bnd.2.trans (by linarith)).le⟩
  have hcf := varRateIter_closedForm (b := b) aSeq n hx₀_mem
  have hden_pos : 0 < x₀ + (1 - x₀) * Real.exp S := closedForm_denom_pos hx₀_mem
  have hden_lt : x₀ + (1 - x₀) * Real.exp S < x₀ / δ := by
    have h1 : δ < x₀ / (x₀ + (1 - x₀) * Real.exp S) := hcf ▸ hxn_bnd.1
    exact (lt_div_iff₀ hδ_pos).mpr (mul_comm _ δ ▸ (lt_div_iff₀ hden_pos).mp h1)
  have hden_gt : x₀ / (1 - δ) < x₀ + (1 - x₀) * Real.exp S := by
    have h1 : x₀ / (x₀ + (1 - x₀) * Real.exp S) < 1 - δ := hcf ▸ hxn_bnd.2
    exact (div_lt_iff₀ (show 0 < 1 - δ by linarith)).mpr
      (mul_comm (1 - δ) _ ▸ (div_lt_iff₀ hden_pos).mp h1)
  have hexp_ub : Real.exp S < (δ ^ 2)⁻¹ := by
    have h1 : (1 - x₀) * Real.exp S < x₀ * (1 - δ) / δ := by
      have : x₀ / δ - x₀ = x₀ * (1 - δ) / δ := by field_simp [hδ_pos.ne']
      linarith
    have h2 : x₀ * (1 - δ) / δ < 1 / δ := by
      refine div_lt_div_of_pos_right ?_ hδ_pos
      nlinarith [hx₀_bnd.1, hx₀_bnd.2]
    have h3 : δ * Real.exp S < (1 - x₀) * Real.exp S :=
      mul_lt_mul_of_pos_right (by linarith [hx₀_bnd.2]) (Real.exp_pos S)
    have h4 : δ * Real.exp S < 1 / δ := h3.trans (h1.trans h2)
    have h5 : Real.exp S < (1 / δ) / δ := (lt_div_iff₀' hδ_pos).mpr h4
    rw [div_div, ← sq, one_div] at h5
    exact h5
  have hexp_lb : δ ^ 2 < Real.exp S := by
    have h1 : x₀ * δ / (1 - δ) < (1 - x₀) * Real.exp S := by
      have : x₀ / (1 - δ) - x₀ = x₀ * δ / (1 - δ) := by
        have : 1 - δ ≠ 0 := by linarith
        field_simp [this]
        ring
      linarith
    have h2 : δ ^ 2 < x₀ * δ / (1 - δ) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [hx₀_bnd.1]
    have h3 : (1 - x₀) * Real.exp S < Real.exp S := by
      nlinarith [hx₀_bnd.1, Real.exp_pos S]
    exact h2.trans (h1.trans h3)
  have hlog_ub : S < -Real.log (δ ^ 2) := by
    have := Real.log_lt_log (Real.exp_pos S) hexp_ub
    rwa [Real.log_exp, Real.log_inv] at this
  have hlog_lb : Real.log (δ ^ 2) < S := by
    have := Real.log_lt_log hδ2_pos hexp_lb
    rwa [Real.log_exp] at this
  exact (abs_lt.mpr ⟨by linarith, hlog_ub⟩).le

/-- **Lemma 4.4 (`ref:average`, `app:ref:average`)**: for $a_{\min} > s_b$ and $x_0 \in (0, 1)$,
the weighted Cesàro mean $\frac{1}{n+1}\sum_{i=0}^n a_i(x_0)(x_i(x_0) - b)$ tends to $0$. -/
theorem varRateIter_cesaro_weighted_tendsto_zero {b aMin aMax : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) *
      ∑ i ∈ Finset.range (n + 1), aSeq i x₀ * (varRateIter b aSeq i x₀ - b))
      atTop (𝓝 0) := by
  have hsub : Icc x₀ x₀ ⊆ Ioo 0 1 := by rwa [Icc_self, singleton_subset_iff]
  obtain ⟨C, hC_pos, hC⟩ :=
    varRateIter_cesaro_weighted_uniform_bound hb haMin hle haSeq hsub
  have h_upper : Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero_norm (fun n ↦ ?_) h_upper
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (hC (n + 1) x₀ (left_mem_Icc.mpr le_rfl)) hn_pos.le

/-- **Lemma 4.4** specialized to `dynIter b g a₀`. -/
theorem dynIter_cesaro_weighted_tendsto_zero {b aMin aMax : ℝ} {g : ℝ → ℝ} {a₀ x₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax) (hx₀ : x₀ ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) *
      ∑ i ∈ Finset.range (n + 1), dynRate b g a₀ i x₀ * (dynIter b g a₀ i x₀ - b))
      atTop (𝓝 0) := by
  simp_rw [dynIter_eq_varRateIter]
  exact varRateIter_cesaro_weighted_tendsto_zero hb haMin hle (dynRate_mem_Icc hg_bnd ha₀) hx₀

/-- Convergence of the time-averaged pseudo-regret `dynCumSum b g a₀ n x₀ / n` to $0$. -/
theorem dynCumSum_div_tendsto_zero {b aMin aMax : ℝ} {g : ℝ → ℝ} {a₀ x₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax) (hx₀ : x₀ ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ dynCumSum b g a₀ n x₀ / (n : ℝ)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := dynIter_cesaro_weighted_tendsto_zero hb haMin hle hg_bnd ha₀ hx₀
  refine h.congr fun n ↦ ?_
  rw [← dynCumSum_eq_sum, Nat.cast_succ, one_div_mul_eq_div]

/-- **Lemma 4.5 (`ref:uniform`, `app:ref:uniform`)**: for $a_{\min} > s_b$ and $g$ continuous,
`dynRate b g a₀ n` converges uniformly to the constant function `g 0` on every
$[\gamma, \zeta] \subset (0, 1)$. -/
theorem dynRate_tendstoUniformlyOn {b aMin aMax γ ζ : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax)
    (hsub : Icc γ ζ ⊆ Ioo 0 1) :
    TendstoUniformlyOn (dynRate b g a₀) (fun _ ↦ g 0) atTop (Icc γ ζ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hη_cont⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) ε hε
  obtain ⟨C, hC_pos, hC⟩ := varRateIter_cesaro_weighted_uniform_bound
    hb haMin hle (dynRate_mem_Icc hg_bnd ha₀) hsub
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / η)
  rw [eventually_atTop]
  refine ⟨N₀ + 1, fun n hn x₀ hx₀ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  rw [add_comm 1 m, dynRate_succ, dynCumSum_eq_sum]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hS_bnd :
      |∑ i ∈ Finset.range (m + 1), dynRate b g a₀ i x₀ * (dynIter b g a₀ i x₀ - b)| ≤ C := by
    simpa [dynIter_eq_varRateIter] using hC (m + 1) x₀ hx₀
  have h_arg :
      |(∑ i ∈ Finset.range (m + 1), dynRate b g a₀ i x₀ * (dynIter b g a₀ i x₀ - b)) /
        ((m : ℝ) + 1)| < η := by
    rw [abs_div, abs_of_pos hm_pos, div_lt_iff₀ hm_pos]
    have hN_lt : C < (N₀ + 1 : ℝ) * η := by
      have := (div_lt_iff₀ hη).mp hN₀
      nlinarith
    have hm_ge : (N₀ + 1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show N₀ + 1 ≤ m + 1 by omega)
    nlinarith
  have hdist := hη_cont (by simpa [Real.dist_eq] using h_arg)
  simpa [dist_comm, Real.dist_eq] using hdist

/-- **Fact B.5** (`Appendix/OmittedProofsDynamicRate.tex`, lines 125--127): Cesàro mean of a
convergent sequence indexed over `Finset.range (n + 1)`. -/
theorem tendsto_cesaro_add_one {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), u i)
      atTop (𝓝 l) := by
  have h' := h.cesaro.comp (tendsto_add_atTop_nat 1)
  refine h'.congr fun n ↦ ?_
  simp [one_div]

/-- **Lemma 4.6 (`ref:cesaro`, `app:ref:cesaro`)**: if $a_{\min} > s_b$, $x_0 \in (0, 1)$, and
$a_n(x_0) \to a^\star > 0$, then the Cesàro mean of $x_n(x_0)$ converges to $b$. -/
theorem varRateIter_cesaro_tendsto {b aMin aMax : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (haSeq : ∀ n x₀, aSeq n x₀ ∈ Icc aMin aMax) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 1)
    {aStar : ℝ} (haStar : 0 < aStar) (ha_lim : Tendsto (fun n ↦ aSeq n x₀) atTop (𝓝 aStar)) :
    Tendsto (fun n : ℕ ↦
      ((1 : ℝ) / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), varRateIter b aSeq i x₀)
      atTop (𝓝 b) := by
  let x := fun n ↦ varRateIter b aSeq n x₀
  let ρ := fun n ↦ aSeq n x₀ - aStar
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr ha_lim
  have hρ_prod : Tendsto (fun i ↦ ρ i * (x i - b)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_) (by simpa using hρ.norm)
    have hxi : x i ∈ Ioo 0 1 := varRateIter_mem_Ioo hx₀
    have hxb : |x i - b| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1, hb.2], by linarith [hxi.2, hb.1]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hxb
  have hces_ρ := tendsto_cesaro_add_one hρ_prod
  have h_weighted := varRateIter_cesaro_weighted_tendsto_zero hb haMin hle haSeq hx₀
  have h_sub :
      Tendsto (fun n : ℕ ↦
        ((1 : ℝ) / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), aStar * (x i - b))
        atTop (𝓝 0) := by
    have := h_weighted.sub hces_ρ
    rw [sub_zero] at this
    refine this.congr fun n ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ρ, x]
    ring
  have h_div :
      Tendsto (fun n : ℕ ↦
        ((1 : ℝ) / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), (x i - b)) atTop (𝓝 0) := by
    have := h_sub.const_mul aStar⁻¹
    rw [mul_zero] at this
    refine this.congr fun n ↦ ?_
    rw [← Finset.mul_sum]
    have ha_ne : aStar ≠ 0 := haStar.ne'
    field_simp [ha_ne]
  have h_add := h_div.add_const b
  rw [zero_add] at h_add
  refine h_add.congr fun n ↦ ?_
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
  field_simp [hn_ne]
  ring

/-- **Lemma 4.6** specialized to `dynIter b g a₀`. -/
theorem dynIter_cesaro_tendsto {b aMin aMax : ℝ} {g : ℝ → ℝ} {a₀ x₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax)
    (hx₀ : x₀ ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ ↦
      ((1 : ℝ) / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), dynIter b g a₀ i x₀)
      atTop (𝓝 b) := by
  have hsub : Icc x₀ x₀ ⊆ Ioo 0 1 := by rwa [Icc_self, singleton_subset_iff]
  have ha_lim : Tendsto (fun n ↦ dynRate b g a₀ n x₀) atTop (𝓝 (g 0)) :=
    (dynRate_tendstoUniformlyOn hb haMin hle hg_cont hg_bnd ha₀ hsub).tendsto_at
      (left_mem_Icc.mpr le_rfl)
  have hg0_pos : 0 < g 0 := by linarith [four_lt_sThreshold hb, (hg_bnd 0).1]
  simp_rw [dynIter_eq_varRateIter]
  exact varRateIter_cesaro_tendsto hb haMin hle (dynRate_mem_Icc hg_bnd ha₀) hx₀ hg0_pos ha_lim

end ClosedFormAndCesaro

/-! ### 4. Lipschitz regularity and uniform fixed-rate approximation (Lemma 4.7) -/

section UniformApproximation

/-- Uniform $1/4$-Lipschitz dependence of `mwuMap a b x` on the learning rate $a$ over
$b, x \in [0, 1]$. -/
theorem mwuMap_lipschitz_left {b : ℝ} (hb : b ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc 0 1)
    (a₁ a₂ : ℝ) :
    |mwuMap a₁ b x - mwuMap a₂ b x| ≤ (1 / 4) * |a₁ - a₂| := by
  let φ : ℝ → ℝ := fun α ↦ mwuMap α b x
  let φ' : ℝ → ℝ := fun α ↦
    (-x * (1 - x) * (x - b) * Real.exp (α * (x - b))) /
      (x + (1 - x) * Real.exp (α * (x - b))) ^ 2
  have hderiv : ∀ α : ℝ, HasDerivAt φ (φ' α) α := fun α ↦ hasDerivAt_mwuMap_left hx α b
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun α ↦ (hderiv α).continuousAt
  have hbound : ∀ α : ℝ, |φ' α| ≤ 1 / 4 := by
    intro α
    set E := Real.exp (α * (x - b))
    set u := x
    set v := (1 - x) * E
    have hu : 0 ≤ u := hx.1
    have hv : 0 ≤ v := mul_nonneg (sub_nonneg.mpr hx.2) (Real.exp_pos _).le
    have huv_pos : 0 < u + v := mwuMap_denom_pos hx α b
    have hxb : |x - b| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hb.2], by linarith [hx.2, hb.1]⟩
    have hnum : |-x * (1 - x) * (x - b) * E| = (u * v) * |x - b| := by
      have huv : 0 ≤ u * v := mul_nonneg hu hv
      calc |-x * (1 - x) * (x - b) * E|
          = |-((u * v) * (x - b))| := by congr 1; dsimp only [u, v]; ring
        _ = |(u * v) * (x - b)| := abs_neg _
        _ = |u * v| * |x - b| := abs_mul _ _
        _ = (u * v) * |x - b| := by rw [abs_of_nonneg huv]
    have hamgm : 4 * (u * v) ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
    have hfrac : (u * v) / (u + v) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos huv_pos) (by norm_num)]
      linarith
    calc |φ' α|
        = |-x * (1 - x) * (x - b) * E| / |(u + v) ^ 2| := abs_div _ _
      _ = ((u * v) / (u + v) ^ 2) * |x - b| := by
          rw [hnum, abs_of_pos (sq_pos_of_pos huv_pos)]; ring
      _ ≤ (1 / 4) * 1 := mul_le_mul hfrac hxb (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := mul_one _
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont.continuousOn
      fun α _ ↦ hderiv α
    have hdiff : φ a₂ - φ a₁ = φ' c * (a₂ - a₁) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    calc |mwuMap a₁ b x - mwuMap a₂ b x|
        = |φ a₂ - φ a₁| := abs_sub_comm _ _
      _ = |φ' c| * |a₂ - a₁| := by rw [hdiff, abs_mul]
      _ ≤ (1 / 4) * |a₁ - a₂| := by rw [abs_sub_comm a₂ a₁]; gcongr; exact hbound c
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' hgt hcont.continuousOn
      fun α _ ↦ hderiv α
    have hdiff : φ a₁ - φ a₂ = φ' c * (a₁ - a₂) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    calc |mwuMap a₁ b x - mwuMap a₂ b x|
        = |φ' c| * |a₁ - a₂| := by rw [hdiff, abs_mul]
      _ ≤ (1 / 4) * |a₁ - a₂| := by gcongr; exact hbound c

/-- Lipschitz continuity of `mwuMap a b` in the state variable $x \in [0, 1]$. -/
theorem mwuMap_lipschitz_right (a b : ℝ) :
    ∃ L ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |mwuMap a b x - mwuMap a b y| ≤ L * |x - y| := by
  let d : ℝ → ℝ := fun x ↦
    ((a * x ^ 2 - a * x + 1) * Real.exp (a * (x - b))) /
      (x + (1 - x) * Real.exp (a * (x - b))) ^ 2
  have hd_cont : ContinuousOn (fun x ↦ |d x|) (Icc 0 1) := by
    have hnum :
        ContinuousOn (fun x ↦ (a * x ^ 2 - a * x + 1) * Real.exp (a * (x - b))) (Icc 0 1) :=
      ((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul continuous_id) |>.add
        continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousOn
    have hden : ContinuousOn (fun x ↦ (x + (1 - x) * Real.exp (a * (x - b))) ^ 2) (Icc 0 1) :=
      ((continuous_id.add ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))))
        |>.pow 2).continuousOn
    exact (hnum.div hden fun x hx ↦ (sq_pos_of_pos (mwuMap_denom_pos hx a b)).ne').abs
  obtain ⟨x₀, _, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hd_cont
  refine ⟨|d x₀|, abs_nonneg _, fun x hx y hy ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsub : Icc x y ⊆ Icc 0 1 := Icc_subset_Icc hx.1 hy.2
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (mwuMap a b) d hlt
      ((continuousOn_mwuMap a b).mono hsub)
      fun z hz ↦ hasDerivAt_mwuMap (hsub (Ioo_subset_Icc_self hz)) a b
    have hdiff : mwuMap a b y - mwuMap a b x = d c * (y - x) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    calc |mwuMap a b x - mwuMap a b y|
        = |mwuMap a b y - mwuMap a b x| := abs_sub_comm _ _
      _ = |d c| * |y - x| := by rw [hdiff, abs_mul]
      _ ≤ |d x₀| * |x - y| := by
          rw [abs_sub_comm y x]
          exact mul_le_mul_of_nonneg_right
            (hx₀_max (hsub (Ioo_subset_Icc_self hc_mem))) (abs_nonneg _)
  · simp
  · have hsub : Icc y x ⊆ Icc 0 1 := Icc_subset_Icc hy.1 hx.2
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (mwuMap a b) d hgt
      ((continuousOn_mwuMap a b).mono hsub)
      fun z hz ↦ hasDerivAt_mwuMap (hsub (Ioo_subset_Icc_self hz)) a b
    have hdiff : mwuMap a b x - mwuMap a b y = d c * (x - y) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    calc |mwuMap a b x - mwuMap a b y|
        = |d c| * |x - y| := by rw [hdiff, abs_mul]
      _ ≤ |d x₀| * |x - y| :=
          mul_le_mul_of_nonneg_right (hx₀_max (hsub (Ioo_subset_Icc_self hc_mem))) (abs_nonneg _)

/-- **Lemma 4.7 (`lemma:dynamic-strong-convergence`)** for arbitrary iterate $k$: if
$a_n \to a^\star$ uniformly on $s \subseteq [0, 1]$, then $x_{n+k}(x_0)$ approximates
$f^{[k]}(x_n(x_0), a^\star, b)$ uniformly on $s$. -/
theorem varRateIter_tendstoUniformlyOn_iterate {b aStar : ℝ} {aSeq : ℕ → ℝ → ℝ}
    {s : Set ℝ} (hb : b ∈ Icc 0 1) (hs : s ⊆ Icc 0 1)
    (ha : TendstoUniformlyOn aSeq (fun _ ↦ aStar) atTop s) (k : ℕ) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x₀ ∈ s,
      |varRateIter b aSeq (n + k) x₀ - (mwuMap aStar b)^[k] (varRateIter b aSeq n x₀)| ≤ ε := by
  obtain ⟨L, hL_nonneg, hL⟩ := mwuMap_lipschitz_right aStar b
  induction k with
  | zero =>
    intro ε hε
    exact ⟨0, fun n _ x₀ _ ↦ by simpa using hε.le⟩
  | succ k ih =>
    intro ε hε
    have hL1_pos : 0 < L + 1 := by linarith
    obtain ⟨n₁, hn₁⟩ := ih (ε / (2 * (L + 1))) (by positivity)
    obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp ha) (2 * ε) (by positivity))
    refine ⟨max n₁ n₂, fun n hn x₀ hx₀ ↦ ?_⟩
    have hx_nk : varRateIter b aSeq (n + k) x₀ ∈ Icc 0 1 := varRateIter_mem_Icc (hs hx₀)
    have hx_fk : (mwuMap aStar b)^[k] (varRateIter b aSeq n x₀) ∈ Icc 0 1 :=
      (mapsTo_mwuMap_Icc aStar b).iterate k (varRateIter_mem_Icc (hs hx₀))
    have h_tri :
        |varRateIter b aSeq (n + (k + 1)) x₀ -
            (mwuMap aStar b)^[k + 1] (varRateIter b aSeq n x₀)| ≤
          |mwuMap (aSeq (n + k) x₀) b (varRateIter b aSeq (n + k) x₀) -
              mwuMap aStar b (varRateIter b aSeq (n + k) x₀)| +
            |mwuMap aStar b (varRateIter b aSeq (n + k) x₀) -
              mwuMap aStar b ((mwuMap aStar b)^[k] (varRateIter b aSeq n x₀))| := by
      rw [← add_assoc, varRateIter_succ, Function.iterate_succ_apply']
      exact abs_sub_le _ _ _
    have h_left :
        |mwuMap (aSeq (n + k) x₀) b (varRateIter b aSeq (n + k) x₀) -
            mwuMap aStar b (varRateIter b aSeq (n + k) x₀)| ≤ ε / 2 := by
      have ha_close : |aSeq (n + k) x₀ - aStar| < 2 * ε := by
        simpa [Real.dist_eq, abs_sub_comm] using hn₂ (n + k) (by omega) x₀ hx₀
      calc |mwuMap (aSeq (n + k) x₀) b (varRateIter b aSeq (n + k) x₀) -
              mwuMap aStar b (varRateIter b aSeq (n + k) x₀)|
          ≤ (1 / 4) * |aSeq (n + k) x₀ - aStar| := mwuMap_lipschitz_left hb hx_nk _ _
        _ ≤ (1 / 4) * (2 * ε) := by gcongr
        _ = ε / 2 := by ring
    have h_right :
        |mwuMap aStar b (varRateIter b aSeq (n + k) x₀) -
            mwuMap aStar b ((mwuMap aStar b)^[k] (varRateIter b aSeq n x₀))| ≤ ε / 2 := by
      have ih_bound := hn₁ n ((le_max_left n₁ n₂).trans hn) x₀ hx₀
      calc |mwuMap aStar b (varRateIter b aSeq (n + k) x₀) -
              mwuMap aStar b ((mwuMap aStar b)^[k] (varRateIter b aSeq n x₀))|
          ≤ L * |varRateIter b aSeq (n + k) x₀ -
              (mwuMap aStar b)^[k] (varRateIter b aSeq n x₀)| := hL _ hx_nk _ hx_fk
        _ ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left ih_bound hL_nonneg
        _ ≤ (L + 1) * (ε / (2 * (L + 1))) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = ε / 2 := by field_simp [hL1_pos.ne']
    linarith

/-- **Lemma 4.7 (`lemma:dynamic-strong-convergence`)** for $k = 2$. -/
theorem varRateIter_tendstoUniformlyOn_iterate_two {b aStar : ℝ} {aSeq : ℕ → ℝ → ℝ}
    {s : Set ℝ} (hb : b ∈ Icc 0 1) (hs : s ⊆ Icc 0 1)
    (ha : TendstoUniformlyOn aSeq (fun _ ↦ aStar) atTop s) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x₀ ∈ s,
      |varRateIter b aSeq (n + 2) x₀ - (mwuMap aStar b)^[2] (varRateIter b aSeq n x₀)| ≤ ε :=
  varRateIter_tendstoUniformlyOn_iterate hb hs ha 2

/-- **Lemma 4.7 (`lemma:dynamic-strong-convergence`)** specialized to `dynIter b g a₀`. -/
theorem dynIter_tendstoUniformlyOn_iterate {b aMin aMax γ ζ : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax)
    (hsub : Icc γ ζ ⊆ Ioo 0 1) (k : ℕ) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x₀ ∈ Icc γ ζ,
      |dynIter b g a₀ (n + k) x₀ - (mwuMap (g 0) b)^[k] (dynIter b g a₀ n x₀)| ≤ ε := by
  simp_rw [dynIter_eq_varRateIter]
  exact varRateIter_tendstoUniformlyOn_iterate (Ioo_subset_Icc_self hb)
    (hsub.trans Ioo_subset_Icc_self)
    (dynRate_tendstoUniformlyOn hb haMin hle hg_cont hg_bnd ha₀ hsub) k

end UniformApproximation

end Papers.arxiv_2306_01032
