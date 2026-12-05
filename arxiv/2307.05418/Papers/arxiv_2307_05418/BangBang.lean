module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05418.Defs

import PaperLib.Analysis.Convex.ChoquetRepresentation
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Papers.arxiv_2307_05418.Clustering
import Papers.arxiv_2307_05418.Visintin

/-!
# Characterization of the Bang-Bang Property in $L^1$

This module formalizes Section 2.2 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`),
characterizing the bang-bang property $u^*(x) \in \mathrm{ext}\,U$ a.e. via the equivalence
between weak and strong sequential convergence in the feasible control set $\mathcal U$.

## Main declarations

* `tendsto_of_tendsto_toWeakSpace_of_isBangBang`, `StandingAssumption.tendsto_of_isBangBang`:
  Proposition 2.5, proving that weak convergence in $\mathcal U$ to a bang-bang control implies
  strong $L^1$ convergence via Visintin's theorem.
* `exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang`,
  `StandingAssumption.exists_seq_norm_sub_eq_of_not_isBangBang`: Proposition `csequences`,
  constructing weakly convergent feasible sequences at every small prescribed $L^1$-distance
  around any non-bang-bang control via the weak clustering principle.
* `isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace`,
  `StandingAssumption.isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace`: Theorem `cor:equiv`,
  characterizing bang-bang controls as points where weak and strong sequential convergence in
  $\mathcal U$ coincide.
* `exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang`,
  `StandingAssumption.exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang`: Corollary `VpCasas`,
  showing that near any non-bang-bang control there exist feasible controls at small prescribed
  $L^1$-distance with arbitrarily small objective increase.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Section 2.2):
  - Proposition 2.5 (L241–246): `tendsto_of_tendsto_toWeakSpace_of_isBangBang`,
    `StandingAssumption.tendsto_of_isBangBang`.
  - Proposition `\label{csequences}` (L250–261):
    `exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang`,
    `StandingAssumption.exists_seq_norm_sub_eq_of_not_isBangBang`.
  - Theorem `\label{cor:equiv}` (L265–271):
    `isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace`,
    `StandingAssumption.isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace`.
  - Corollary `\label{VpCasas}` (L274–286):
    `exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang`,
    `StandingAssumption.exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_05418

section BangBang

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- **Proposition 2.5**: if $u^* \in \mathcal U$ is bang-bang and $\{u_n\} \subset \mathcal U$
converges weakly to $u^*$ in $L^1(X; \mathbb R^m)$, then $u_n \to u^*$ strongly in
$L^1(X; \mathbb R^m)$. -/
theorem tendsto_of_tendsto_toWeakSpace_of_isBangBang
    (hUc : IsCompact U) (hUconv : Convex ℝ U)
    {uStar : feasibleSet U μ} (hbb : IsBangBang U μ uStar.1)
    {uSeq : ℕ → feasibleSet U μ}
    (hweak : Tendsto
      (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq n).1)
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) uStar.1))) :
    Tendsto (fun n ↦ (uSeq n).1) atTop (𝓝 uStar.1) := by
  by_cases hUne : U.Nonempty
  · exact tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_const
      hUne hUc hUconv (isBangBang_iff.mp hbb) (fun n ↦ mem_feasibleSet_iff.mp (uSeq n).2) hweak
  · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
    have hμ0 : μ Set.univ = 0 := by
      have hae : ∀ᵐ x ∂μ, (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∈ (∅ : Set _) :=
        hUempty ▸ mem_feasibleSet_iff.mp uStar.2
      simpa using ae_iff.mp hae
    have hEq : (fun n ↦ (uSeq n).1) = fun _ ↦ uStar.1 := by
      funext n
      refine Lp.ext ?_
      exact ae_iff.mpr (measure_mono_null (subset_univ _) hμ0)
    rw [hEq]
    exact tendsto_const_nhds

/-- Under `StandingAssumption U μ J`, weak convergence in `feasibleSet U μ` to a bang-bang
control implies strong $L^1$ convergence. -/
theorem StandingAssumption.tendsto_of_isBangBang {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J)
    {uStar : feasibleSet U μ} (hbb : IsBangBang U μ uStar.1)
    {uSeq : ℕ → feasibleSet U μ}
    (hweak : Tendsto
      (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq n).1)
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) uStar.1))) :
    Tendsto (fun n ↦ (uSeq n).1) atTop (𝓝 uStar.1) :=
  tendsto_of_tendsto_toWeakSpace_of_isBangBang hSA.isCompact hSA.convex hbb hweak

/-- **Proposition `csequences`**: if $u^* \in \mathcal U$ is not bang-bang, there exists
$\delta_0 > 0$ such that every sphere of radius $\delta \in (0, \delta_0]$ around $u^*$ contains a
sequence in $\mathcal U$ converging weakly to $u^*$ in $L^1(X; \mathbb R^m)$. -/
theorem exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang
    [IsAtomless μ] [SigmaFinite μ]
    (hUc : IsCompact U) (hUconv : Convex ℝ U)
    {uStar : feasibleSet U μ} (hnot : ¬ IsBangBang U μ uStar.1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ uSeq : ℕ → feasibleSet U μ,
        (∀ n, ‖(uSeq n).1 - uStar.1‖ = δ) ∧
        Tendsto
          (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq n).1)
          atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) uStar.1)) := by
  let E : Set X := {x | (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ U}
  have hE_ne : μ E ≠ 0 := by
    rw [isBangBang_iff] at hnot
    rwa [ae_iff] at hnot
  have hEpos : 0 < μ E := pos_iff_ne_zero.mpr hE_ne
  have hUne : U.Nonempty := by
    by_contra hUempty
    have hUeq : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUempty
    have hμ0 : μ Set.univ = 0 := by
      have hae : ∀ᵐ x ∂μ, (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∈ (∅ : Set _) :=
        hUeq ▸ mem_feasibleSet_iff.mp uStar.2
      simpa using ae_iff.mp hae
    exact hE_ne (measure_mono_null (subset_univ E) hμ0)
  have hext_meas : MeasurableSet (Set.extremePoints ℝ U) :=
    Convex.measurableSet_extremePoints hUconv hUc
  have hE_null : NullMeasurableSet E μ :=
    hext_meas.compl.preimage (Lp.aestronglyMeasurable uStar.1).aemeasurable.nullMeasurable
  have hE : ∀ᵐ x ∂(μ.restrict E),
      (uStar.1 : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ U :=
    ae_restrict_mem₀ hE_null
  obtain ⟨δ₀, hδ₀, hseq⟩ := exists_seq_norm_sub_eq_and_tendsto_toWeakSpace
    (isEffrosMeasurable_const U) (fun _ ↦ hUne) (fun _ ↦ hUc) (fun _ ↦ hUconv)
    uStar.1 (mem_lpSelectionSet_iff.mpr (mem_feasibleSet_iff.mp uStar.2)) E hEpos hE
  refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_le ↦ ?_⟩
  obtain ⟨fSeq, hfSeq_mem, hfSeq_norm, hfSeq_weak⟩ := hseq δ hδ_pos hδ_le
  exact ⟨fun n ↦ ⟨fSeq n, mem_feasibleSet_iff.mpr (mem_lpSelectionSet_iff.mp (hfSeq_mem n))⟩,
    hfSeq_norm, hfSeq_weak⟩

/-- Under `StandingAssumption U μ J`, if $u^* \in \mathcal U$ is not bang-bang, every small sphere
around $u^*$ contains a sequence in $\mathcal U$ converging weakly to $u^*$. -/
theorem StandingAssumption.exists_seq_norm_sub_eq_of_not_isBangBang
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    {uStar : feasibleSet U μ} (hnot : ¬ IsBangBang U μ uStar.1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ uSeq : ℕ → feasibleSet U μ,
        (∀ n, ‖(uSeq n).1 - uStar.1‖ = δ) ∧
        Tendsto
          (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq n).1)
          atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) uStar.1)) := by
  have := hSA.isAtomless
  have := hSA.isFiniteMeasure
  exact exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang
    hSA.isCompact hSA.convex hnot

/-- **Theorem `cor:equiv`**: a feasible control $u^* \in \mathcal U$ is bang-bang if and only if
every sequence in $\mathcal U$ converging weakly to $u^*$ converges strongly to $u^*$ in
$L^1(X; \mathbb R^m)$. -/
theorem isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace
    [IsAtomless μ] [SigmaFinite μ]
    (hUc : IsCompact U) (hUconv : Convex ℝ U) (uStar : feasibleSet U μ) :
    IsBangBang U μ uStar.1 ↔
      ∀ uSeq : ℕ → feasibleSet U μ,
        Tendsto
          (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq n).1)
          atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) uStar.1)) →
        Tendsto (fun n ↦ (uSeq n).1) atTop (𝓝 uStar.1) := by
  constructor
  · intro hbb _ hweak
    exact tendsto_of_tendsto_toWeakSpace_of_isBangBang hUc hUconv hbb hweak
  · intro hstrong
    by_contra hnot
    obtain ⟨δ₀, hδ₀, hseq⟩ :=
      exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang hUc hUconv hnot
    obtain ⟨uSeq, hnorm, hweak⟩ := hseq δ₀ hδ₀ le_rfl
    have hlim := tendsto_iff_norm_sub_tendsto_zero.mp (hstrong uSeq hweak)
    have hconst : Tendsto (fun _ : ℕ ↦ δ₀) atTop (𝓝 0) := by
      simpa only [hnorm] using hlim
    exact hδ₀.ne' (tendsto_const_nhds_iff.mp hconst)

/-- Under `StandingAssumption U μ J`, $u^* \in \mathcal U$ is bang-bang if and only if weak and
strong sequential convergence in $\mathcal U$ to $u^*$ coincide. -/
theorem StandingAssumption.isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ) :
    IsBangBang U μ uStar.1 ↔
      ∀ uSeq : ℕ → feasibleSet U μ,
        Tendsto
          (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq n).1)
          atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) uStar.1)) →
        Tendsto (fun n ↦ (uSeq n).1) atTop (𝓝 uStar.1) := by
  have := hSA.isAtomless
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace
    hSA.isCompact hSA.convex uStar

/-- **Corollary `VpCasas`**: if $u^* \in \mathcal U$ is not bang-bang and $\mathcal J$ is weakly
sequentially continuous on $\mathcal U$, then there exists $\delta_0 > 0$ such that for all
$\delta \in (0, \delta_0]$ and $\varepsilon > 0$, some $u \in \mathcal U$ satisfies
$\|u - u^*\|_{L^1} = \delta$ and $\mathcal J(u) \le \mathcal J(u^*) + \varepsilon$. -/
theorem exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang
    [IsAtomless μ] [SigmaFinite μ]
    (hUc : IsCompact U) (hUconv : Convex ℝ U)
    {J : feasibleSet U μ → ℝ} (hJ : IsWeakSeqContinuousOn (feasibleSet U μ) J)
    {uStar : feasibleSet U μ} (hnot : ¬ IsBangBang U μ uStar.1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ ε : ℝ, 0 < ε →
      ∃ u : feasibleSet U μ, ‖u.1 - uStar.1‖ = δ ∧ J u ≤ J uStar + ε := by
  obtain ⟨δ₀, hδ₀, hseq⟩ :=
    exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang hUc hUconv hnot
  refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_le ε hε ↦ ?_⟩
  obtain ⟨uSeq, hnorm, hweak⟩ := hseq δ hδ_pos hδ_le
  have hJlim : Tendsto (fun n ↦ J (uSeq n)) atTop (𝓝 (J uStar)) :=
    (isWeakSeqContinuousOn_def (feasibleSet U μ) J ▸ hJ) uSeq uStar hweak
  obtain ⟨n, hn⟩ := (hJlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨uSeq n, hnorm n, hn.le⟩

/-- Under `StandingAssumption U μ J`, if $u^* \in \mathcal U$ is not bang-bang, there exists
$\delta_0 > 0$ such that every sphere of radius $\delta \in (0, \delta_0]$ contains a feasible
control $u$ with $\mathcal J(u) \le \mathcal J(u^*) + \varepsilon$. -/
theorem StandingAssumption.exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    {uStar : feasibleSet U μ} (hnot : ¬ IsBangBang U μ uStar.1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ ε : ℝ, 0 < ε →
      ∃ u : feasibleSet U μ, ‖u.1 - uStar.1‖ = δ ∧ J u ≤ J uStar + ε := by
  have := hSA.isAtomless
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang
    hSA.isCompact hSA.convex hSA.weakSeqContinuous hnot

end BangBang

end Papers.arxiv_2307_05418
