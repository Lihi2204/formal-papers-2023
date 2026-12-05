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

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Weak Compactness of the Feasible Set and Existence of Minimizers

This module formalizes Section 2.1 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`),
establishing topological properties of the feasible control set $\mathcal U \subseteq L^1(X)^m$
and the existence of global minimizers under `StandingAssumption`.

## Main declarations

* `feasibleSet_nonempty`, `isClosed_feasibleSet`, `isBounded_feasibleSet`: nonemptiness,
  $L^1$-closedness, and $L^1$-boundedness of $\mathcal U$.
* `isWeakSeqContinuousOn_perturbedObj`: weak sequential continuity of linearly perturbed objectives
  `perturbedObj J ξ`.
* `isCompact_toWeakSpace_feasibleSet`, `isSeqCompact_toWeakSpace_feasibleSet`,
  `extract_weak_subseq_feasibleSet`: Proposition 2.2 (`wcfs`), proving weak compactness and weak
  sequential compactness of $\mathcal U$ in $L^1(X)^m$ by reflexively embedding $L^2(X)^m$ via
  `MeasureTheory.Lp.surjective_inclusionInDoubleDual` and mapping via `WeakSpace.map`.
* `norm_sub_le_of_tendsto_toWeakSpace`, `norm_le_liminf_of_tendsto_toWeakSpace`,
  `isCompact_toWeakSpace_feasibleSet_inter_closedBall`,
  `isSeqCompact_toWeakSpace_feasibleSet_inter_closedBall`: weak lower semicontinuity of the norm
  via Mazur's lemma and weak (sequential) compactness of closed balls intersected with $\mathcal U$.
* `bddBelow_range_obj`, `exists_globalMinimizer`, `exists_globalMinimizer_perturbed`:
  Proposition 2.4, existence of global minimizers for $\mathcal J$ and $\mathcal J - \xi$.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`):
  - Proposition `\label{wcfs}` (L171–176): `isCompact_toWeakSpace_feasibleSet`,
    `isSeqCompact_toWeakSpace_feasibleSet`, `StandingAssumption.isCompact_toWeakSpace_feasibleSet`,
    `StandingAssumption.isSeqCompact_toWeakSpace_feasibleSet`, `extract_weak_subseq_feasibleSet`.
  - Proposition 2.4 (L188–190): `bddBelow_range_obj`, `exists_globalMinimizer`,
    `exists_globalMinimizer_perturbed`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_05418

section BasicFeasibleAndDual

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

private def feasibleSetLp (U : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure X)
    (p : ℝ≥0∞) : Set (Lp (EuclideanSpace ℝ (Fin m)) p μ) :=
  {u | ∀ᵐ x ∂μ, (u : X → EuclideanSpace ℝ (Fin m)) x ∈ U}

private theorem convex_feasibleSetLp (hU : Convex ℝ U) (μ : Measure X) (p : ℝ≥0∞) :
    Convex ℝ (feasibleSetLp U μ p) := by
  intro u hu v hv a b ha hb hab
  change ∀ᵐ x ∂μ, ((a • u + b • v : Lp (EuclideanSpace ℝ (Fin m)) p μ) :
    X → EuclideanSpace ℝ (Fin m)) x ∈ U
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v),
    Lp.coeFn_smul a u, Lp.coeFn_smul b v] with x hxu hxv hadd ha_smul hb_smul
  rw [hadd, Pi.add_apply, ha_smul, Pi.smul_apply, hb_smul, Pi.smul_apply]
  exact hU hxu hxv ha hb hab

private theorem isClosed_feasibleSetLp (hU : IsClosed U) (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : IsClosed (feasibleSetLp U μ p) := by
  refine isSeqClosed_iff_isClosed.mp fun u u₀ hu hlim ↦ ?_
  have hin : TendstoInMeasure μ (fun n ↦ (u n : X → EuclideanSpace ℝ (Fin m))) atTop
      (u₀ : X → EuclideanSpace ℝ (Fin m)) :=
    tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, -, hae⟩ := hin.exists_seq_tendsto_ae
  have hmem : ∀ᵐ x ∂μ, ∀ i, (u (ns i) : X → EuclideanSpace ℝ (Fin m)) x ∈ U :=
    ae_all_iff.mpr fun i ↦ hu (ns i)
  change ∀ᵐ x ∂μ, (u₀ : X → EuclideanSpace ℝ (Fin m)) x ∈ U
  filter_upwards [hae, hmem] with x hx hxi
  exact hU.mem_of_tendsto hx (Eventually.of_forall hxi)

private theorem isBounded_feasibleSetLp [IsFiniteMeasure μ] (hU : Bornology.IsBounded U)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Bornology.IsBounded (feasibleSetLp U μ p) := by
  obtain ⟨M₀, hM₀⟩ := hU.exists_norm_le
  set M := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hbound_U : ∀ y ∈ U, ‖y‖ ≤ M := fun y hy ↦ (hM₀ y hy).trans (le_max_left M₀ 0)
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  refine isBounded_iff_forall_norm_le.mpr
    ⟨(μ Set.univ).toReal ^ p.toReal⁻¹ * M, fun u hu ↦ ?_⟩
  have hae : ∀ᵐ x ∂μ, ‖(u : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ M := by
    filter_upwards [hu] with x hx
    exact hbound_U _ hx
  have hel := eLpNorm_le_of_ae_bound (p := p) (Lp.aestronglyMeasurable u) hae
  have hrhs_ne : μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal M ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp_pos.le)
      (measure_ne_top μ Set.univ)) ENNReal.ofReal_ne_top
  rw [Lp.norm_def]
  calc
    (eLpNorm (u : X → EuclideanSpace ℝ (Fin m)) p μ).toReal
      ≤ (μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono hrhs_ne hel
    _ = (μ Set.univ ^ p.toReal⁻¹).toReal * (ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mul
    _ = (μ Set.univ).toReal ^ p.toReal⁻¹ * M := by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM_nonneg]

/-- When `U` is nonempty and `μ` is a finite measure, the feasible control set `feasibleSet U μ`
is nonempty. -/
theorem feasibleSet_nonempty [IsFiniteMeasure μ] (hU : U.Nonempty) :
    (feasibleSet U μ).Nonempty := by
  obtain ⟨c, hc⟩ := hU
  have hmem : MemLp (fun _ : X ↦ c) 1 μ := memLp_const c
  refine ⟨hmem.toLp (fun _ ↦ c), ?_⟩
  rw [mem_feasibleSet_iff]
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx]
  exact hc

/-- If `U` is closed in `ℝ^m`, then `feasibleSet U μ` is closed in `L^1(X)^m`. -/
theorem isClosed_feasibleSet (hU : IsClosed U) : IsClosed (feasibleSet U μ) :=
  isClosed_feasibleSetLp hU μ 1

/-- If `U` is bounded in `ℝ^m` and `μ` is finite, then `feasibleSet U μ` is bounded in
`L^1(X)^m`. -/
theorem isBounded_feasibleSet [IsFiniteMeasure μ] (hU : Bornology.IsBounded U) :
    Bornology.IsBounded (feasibleSet U μ) :=
  isBounded_feasibleSetLp hU 1 (by norm_num)

/-- Weak convergence in `L^1(X)^m` implies convergence of the `L^∞`--`L^1` duality pairing with
any fixed `ξ ∈ L^∞(X)^m`. -/
theorem tendsto_dualityPairing_of_tendsto_toWeakSpace
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) {ι : Type*} {l : Filter ι}
    {u : ι → Lp (EuclideanSpace ℝ (Fin m)) 1 μ} {u₀ : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hlim : Tendsto (fun i ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (u i))
      l (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) u₀))) :
    Tendsto (fun i ↦ dualityPairing ξ (u i)) l (𝓝 (dualityPairing ξ u₀)) := by
  have heval := WeakBilin.eval_continuous
    (topDualPairing ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)).flip (dualityFunctional ξ)
  exact (heval.tendsto (toWeakSpace ℝ _ u₀)).comp hlim

/-- If `J` is weakly sequentially continuous on `feasibleSet U μ`, then so is the linearly
perturbed objective `perturbedObj J ξ` for every `ξ ∈ L^∞(X)^m`. -/
theorem isWeakSeqContinuousOn_perturbedObj {J : feasibleSet U μ → ℝ}
    (hJ : IsWeakSeqContinuousOn (feasibleSet U μ) J)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    IsWeakSeqContinuousOn (feasibleSet U μ) (perturbedObj J ξ) := by
  rw [isWeakSeqContinuousOn_def]
  intro u u₀ hlim
  simp only [perturbedObj_apply]
  exact (hJ u u₀ hlim).sub (tendsto_dualityPairing_of_tendsto_toWeakSpace ξ hlim)

/-- Under `StandingAssumption U μ J`, the feasible set `feasibleSet U μ` is nonempty. -/
theorem StandingAssumption.feasibleSet_nonempty {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) : (feasibleSet U μ).Nonempty := by
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.feasibleSet_nonempty
    (Set.nonempty_coe_sort.mp hSA.nontrivial.to_nonempty)

/-- Under `StandingAssumption U μ J`, the feasible set `feasibleSet U μ` is convex. -/
theorem StandingAssumption.convex_feasibleSet {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) : Convex ℝ (feasibleSet U μ) :=
  Papers.arxiv_2307_05418.convex_feasibleSet hSA.convex μ

/-- Under `StandingAssumption U μ J`, the feasible set `feasibleSet U μ` is closed in `L^1`. -/
theorem StandingAssumption.isClosed_feasibleSet {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) : IsClosed (feasibleSet U μ) :=
  Papers.arxiv_2307_05418.isClosed_feasibleSet hSA.isCompact.isClosed

/-- Under `StandingAssumption U μ J`, the feasible set `feasibleSet U μ` is bounded in `L^1`. -/
theorem StandingAssumption.isBounded_feasibleSet {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) : Bornology.IsBounded (feasibleSet U μ) := by
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.isBounded_feasibleSet hSA.isCompact.isBounded

/-- `StandingAssumption` is preserved under linear perturbations `perturbedObj J ξ`. -/
theorem StandingAssumption.perturbed {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    StandingAssumption U μ (perturbedObj J ξ) where
  isFiniteMeasure := hSA.isFiniteMeasure
  isAtomless := hSA.isAtomless
  isCompact := hSA.isCompact
  convex := hSA.convex
  nontrivial := hSA.nontrivial
  weakSeqContinuous := isWeakSeqContinuousOn_perturbedObj hSA.weakSeqContinuous ξ

end BasicFeasibleAndDual

section WeakCompactnessFeasible

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

private noncomputable def incl21Fun [IsFiniteMeasure μ]
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) : Lp (EuclideanSpace ℝ (Fin m)) 1 μ :=
  ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp u

private theorem incl21Fun_coeFn_ae [IsFiniteMeasure μ]
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    (incl21Fun u : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] (u : X → EuclideanSpace ℝ (Fin m)) :=
  MemLp.coeFn_toLp _

private theorem incl21Fun_add [IsFiniteMeasure μ]
    (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    incl21Fun (u + v) = incl21Fun u + incl21Fun v := by
  have hu := (Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hv := (Lp.memLp v).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have huv := (Lp.memLp (u + v)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [incl21Fun, incl21Fun, incl21Fun, ← hu.toLp_add hv]
  exact MemLp.toLp_congr huv (hu.add hv) (Lp.coeFn_add u v)

private theorem incl21Fun_smul [IsFiniteMeasure μ] (c : ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    incl21Fun (c • u) = c • incl21Fun u := by
  have hu := (Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hcu := (Lp.memLp (c • u)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [incl21Fun, incl21Fun, ← hu.toLp_const_smul c]
  exact MemLp.toLp_congr hcu (hu.const_smul c) (Lp.coeFn_smul c u)

private noncomputable def incl21 [IsFiniteMeasure μ] :
    Lp (EuclideanSpace ℝ (Fin m)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 1 μ :=
  LinearMap.mkContinuous
    { toFun := incl21Fun
      map_add' := incl21Fun_add
      map_smul' := incl21Fun_smul }
    ((μ Set.univ).toReal ^ (1 / (2 : ℝ)))
    fun u ↦ by
      change ‖incl21Fun u‖ ≤ (μ Set.univ).toReal ^ (1 / (2 : ℝ)) * ‖u‖
      have hel : eLpNorm (incl21Fun u : X → EuclideanSpace ℝ (Fin m)) 1 μ =
          eLpNorm (u : X → EuclideanSpace ℝ (Fin m)) 1 μ :=
        eLpNorm_congr_ae (incl21Fun_coeFn_ae u)
      have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable u)
      have h2_ne : eLpNorm (u : X → EuclideanSpace ℝ (Fin m)) 2 μ ≠ ∞ :=
        (Lp.memLp u).eLpNorm_lt_top.ne
      have hexp : (1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹ = 1 / (2 : ℝ) := by norm_num
      have hμ_ne : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
        rw [one_div, one_div, hexp]
        exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
      rw [Lp.norm_def, hel, Lp.norm_def, mul_comm]
      calc
        (eLpNorm (u : X → EuclideanSpace ℝ (Fin m)) 1 μ).toReal
          ≤ (eLpNorm (u : X → EuclideanSpace ℝ (Fin m)) 2 μ *
              μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top h2_ne hμ_ne) hcmp
        _ = (eLpNorm (u : X → EuclideanSpace ℝ (Fin m)) 2 μ).toReal *
              (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
            ENNReal.toReal_mul
        _ = (eLpNorm (u : X → EuclideanSpace ℝ (Fin m)) 2 μ).toReal *
              (μ Set.univ).toReal ^ (1 / (2 : ℝ)) := by
            simp only [one_div, hexp, ENNReal.toReal_rpow]

private theorem incl21_apply [IsFiniteMeasure μ]
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    incl21 u = incl21Fun u := rfl

private theorem incl21_image_feasibleSetLp [IsFiniteMeasure μ] (hU : Bornology.IsBounded U) :
    (incl21 (X := X) (m := m) (μ := μ)) '' feasibleSetLp U μ 2 = feasibleSet U μ := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_feasibleSet_iff, incl21_apply]
    filter_upwards [incl21Fun_coeFn_ae u, hu] with x hx1 hx2
    rw [hx1]
    exact hx2
  · intro hv
    rw [mem_feasibleSet_iff] at hv
    obtain ⟨M₀, hM₀⟩ := hU.exists_norm_le
    set M := max M₀ 0
    have hbound : ∀ᵐ x ∂μ, ‖(v : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ M := by
      filter_upwards [hv] with x hx
      exact (hM₀ _ hx).trans (le_max_left M₀ 0)
    have hv2 : MemLp (v : X → EuclideanSpace ℝ (Fin m)) 2 μ :=
      MemLp.of_bound (Lp.aestronglyMeasurable v) M hbound
    refine ⟨hv2.toLp (v : X → EuclideanSpace ℝ (Fin m)), ?_, ?_⟩
    · change ∀ᵐ x ∂μ, (hv2.toLp (v : X → EuclideanSpace ℝ (Fin m)) :
        X → EuclideanSpace ℝ (Fin m)) x ∈ U
      filter_upwards [hv2.coeFn_toLp, hv] with x hx1 hx2
      rw [hx1]
      exact hx2
    · have h1 : MemLp (hv2.toLp (v : X → EuclideanSpace ℝ (Fin m)) :
          X → EuclideanSpace ℝ (Fin m)) 1 μ :=
        (Lp.memLp _).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      rw [incl21_apply, incl21Fun]
      exact (MemLp.toLp_congr h1 (Lp.memLp v) hv2.coeFn_toLp).trans
        (Lp.toLp_coeFn v (Lp.memLp v))

private lemma isCompact_closure_toWeakSpace_of_surjective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {S : Set E} (hbd : Bornology.IsBounded S) :
    IsCompact (closure (toWeakSpace ℝ E '' S)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
  let J := NormedSpace.inclusionInDoubleDualWeak ℝ E
  have hJ_emb : Topology.IsEmbedding J :=
    NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E
  have hba : IsCompact (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) C) :=
    WeakDual.isCompact_closedBall (𝕜 := ℝ) 0 C
  have hsub : J '' (toWeakSpace ℝ E '' S) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) C := by
    rintro _ ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun f ↦
      (f.le_opNorm x).trans_eq (mul_comm _ _)).trans (hC x hxS)
  have hcl_sub : closure (J '' (toWeakSpace ℝ E '' S)) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) C :=
    closure_minimal hsub hba.isClosed
  have hcomp_img : IsCompact (closure (J '' (toWeakSpace ℝ E '' S))) :=
    hba.of_isClosed_subset isClosed_closure hcl_sub
  have hJ_surj : Function.Surjective J := fun y ↦ hsurj y
  have hcomp_pre : IsCompact (J ⁻¹' closure (J '' (toWeakSpace ℝ E '' S))) := by
    refine hJ_emb.isCompact_iff.mpr ?_
    rwa [hJ_surj.image_preimage]
  exact hcomp_pre.of_isClosed_subset isClosed_closure
    (image_subset_iff.mp (image_closure_subset_closure_image hJ_emb.continuous))

/-- **Proposition 2.2 (`wcfs`), weak compactness**: when `μ` is finite and `U` is compact and
convex, `feasibleSet U μ` is weakly compact in `L^1(X)^m`. -/
theorem isCompact_toWeakSpace_feasibleSet [IsFiniteMeasure μ] (hUc : IsCompact U)
    (hUconv : Convex ℝ U) :
    IsCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' feasibleSet U μ) := by
  have h2_bd : Bornology.IsBounded (feasibleSetLp (X := X) U μ 2) :=
    isBounded_feasibleSetLp hUc.isBounded 2 (by norm_num)
  have h2_cl : IsClosed (feasibleSetLp (X := X) U μ 2) :=
    isClosed_feasibleSetLp hUc.isClosed μ 2
  have h2_cv : Convex ℝ (feasibleSetLp (X := X) U μ 2) :=
    convex_feasibleSetLp hUconv μ 2
  have hsurj : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 μ)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)
  have hcomp_cl : IsCompact
      (closure (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 μ) ''
        feasibleSetLp U μ 2)) :=
    isCompact_closure_toWeakSpace_of_surjective hsurj h2_bd
  have hcomp2 : IsCompact
      (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 μ) '' feasibleSetLp U μ 2) := by
    rwa [← h2_cv.toWeakSpace_closure ℝ, h2_cl.closure_eq] at hcomp_cl
  have himg : WeakSpace.map (incl21 (X := X) (m := m) (μ := μ)) ''
      (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 μ) '' feasibleSetLp U μ 2) =
      toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' feasibleSet U μ := by
    rw [image_image, ← incl21_image_feasibleSetLp hUc.isBounded, image_image]
    rfl
  rw [← himg]
  exact hcomp2.image (WeakSpace.map (incl21 (X := X) (m := m) (μ := μ))).continuous

/-- **Proposition 2.2 (`wcfs`), weak sequential compactness**: when `μ` is finite and `U` is
compact and convex, `feasibleSet U μ` is weakly sequentially compact in `L^1(X)^m`. -/
theorem isSeqCompact_toWeakSpace_feasibleSet [IsFiniteMeasure μ] (hUc : IsCompact U)
    (hUconv : Convex ℝ U) :
    IsSeqCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' feasibleSet U μ) :=
  TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp
    (isCompact_toWeakSpace_feasibleSet hUc hUconv)

/-- Under `StandingAssumption U μ J`, `feasibleSet U μ` is weakly compact in `L^1(X)^m`. -/
theorem StandingAssumption.isCompact_toWeakSpace_feasibleSet {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) :
    IsCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' feasibleSet U μ) := by
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.isCompact_toWeakSpace_feasibleSet hSA.isCompact hSA.convex

/-- Under `StandingAssumption U μ J`, `feasibleSet U μ` is weakly sequentially compact in
`L^1(X)^m`. -/
theorem StandingAssumption.isSeqCompact_toWeakSpace_feasibleSet {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) :
    IsSeqCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' feasibleSet U μ) := by
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.isSeqCompact_toWeakSpace_feasibleSet hSA.isCompact hSA.convex

/-- Subsequence extraction in `feasibleSet U μ`: every sequence in `feasibleSet U μ` admits a
weakly convergent subsequence with limit in `feasibleSet U μ`. -/
theorem extract_weak_subseq_feasibleSet [IsFiniteMeasure μ] (hUc : IsCompact U)
    (hUconv : Convex ℝ U) (u : ℕ → feasibleSet U μ) :
    ∃ u₀ : feasibleSet U μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (u (φ k)).1)
        atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) u₀.1)) := by
  have hseq := isSeqCompact_toWeakSpace_feasibleSet (μ := μ) hUc hUconv
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, φ, hφ, hlim⟩ :=
    hseq (x := fun n ↦ toWeakSpace ℝ _ (u n).1) fun n ↦ mem_image_of_mem _ (u n).2
  exact ⟨⟨u₀, hu₀⟩, φ, hφ, hlim⟩

/-- Under `StandingAssumption U μ J`, every sequence in `feasibleSet U μ` admits a weakly
convergent subsequence with limit in `feasibleSet U μ`. -/
theorem StandingAssumption.extract_weak_subseq_feasibleSet {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (u : ℕ → feasibleSet U μ) :
    ∃ u₀ : feasibleSet U μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (u (φ k)).1)
        atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) u₀.1)) := by
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.extract_weak_subseq_feasibleSet hSA.isCompact hSA.convex u

end WeakCompactnessFeasible

section WeakBallAndNormLSC

/-- Weak lower semicontinuity of shifted norm bounds: if a family `u` converges weakly to `u₀`
along a nontrivial filter and `‖u i - uStar‖ ≤ γ` everywhere, then `‖u₀ - uStar‖ ≤ γ`. -/
theorem norm_sub_le_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → E} {u₀ uStar : E} {γ : ℝ}
    (hball : ∀ i, ‖u i - uStar‖ ≤ γ)
    (hlim : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E u₀))) :
    ‖u₀ - uStar‖ ≤ γ := by
  have hmem : ∀ i, u i ∈ Metric.closedBall uStar γ := fun i ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hball i
  have hu₀ : u₀ ∈ Metric.closedBall uStar γ :=
    (convex_closedBall uStar γ).mem_of_tendsto_weak Metric.isClosed_closedBall hmem hlim
  simpa [Metric.mem_closedBall, dist_eq_norm] using hu₀

/-- Weak sequential lower semicontinuity of `u ↦ ‖u - uStar‖`. -/
theorem norm_sub_le_liminf_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {u₀ uStar : E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    ‖u₀ - uStar‖ ≤ Filter.liminf (fun n ↦ ‖u n - uStar‖) atTop := by
  by_contra! hlt
  obtain ⟨r, hr_lim, hr_lt⟩ := exists_between hlt
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  have hbd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n - uStar‖) :=
    Filter.isBoundedUnder_of ⟨C + ‖uStar‖, fun n ↦
      (norm_sub_le (u n) uStar).trans (add_le_add (hC _ (mem_range_self n)) le_rfl)⟩
  have hfreq : ∃ᶠ n in atTop, ‖u n - uStar‖ < r :=
    Filter.frequently_lt_of_liminf_lt (hu := hbd.isCoboundedUnder_ge) hr_lim
  obtain ⟨φ, hφ, hsub⟩ := extraction_of_frequently_atTop hfreq
  have hle : ‖u₀ - uStar‖ ≤ r :=
    norm_sub_le_of_tendsto_toWeakSpace (fun k ↦ (hsub k).le) (hlim.comp hφ.tendsto_atTop)
  exact hr_lt.not_ge hle

/-- Weak sequential lower semicontinuity of the norm `‖u₀‖ ≤ liminf ‖u n‖`. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {u₀ : E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    ‖u₀‖ ≤ Filter.liminf (fun n ↦ ‖u n‖) atTop := by
  simpa using norm_sub_le_liminf_of_tendsto_toWeakSpace (uStar := 0) hlim

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- When `μ` is finite and `U` is compact and convex, the intersection of `feasibleSet U μ`
with any closed ball in `L^1(X)^m` is weakly compact. -/
theorem isCompact_toWeakSpace_feasibleSet_inter_closedBall [IsFiniteMeasure μ]
    (hUc : IsCompact U) (hUconv : Convex ℝ U)
    (uStar : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (γ : ℝ) :
    IsCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) ''
      (feasibleSet U μ ∩ Metric.closedBall uStar γ)) := by
  rw [image_inter (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)).injective]
  have hcomp := isCompact_toWeakSpace_feasibleSet (μ := μ) hUc hUconv
  have hclosed : IsClosed
      (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' Metric.closedBall uStar γ) := by
    rw [← Metric.isClosed_closedBall.closure_eq, (convex_closedBall uStar γ).toWeakSpace_closure ℝ]
    exact isClosed_closure
  exact hcomp.inter_right hclosed

/-- When `μ` is finite and `U` is compact and convex, the intersection of `feasibleSet U μ`
with any closed ball in `L^1(X)^m` is weakly sequentially compact. -/
theorem isSeqCompact_toWeakSpace_feasibleSet_inter_closedBall [IsFiniteMeasure μ]
    (hUc : IsCompact U) (hUconv : Convex ℝ U)
    (uStar : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (γ : ℝ) :
    IsSeqCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) ''
      (feasibleSet U μ ∩ Metric.closedBall uStar γ)) :=
  TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp
    (isCompact_toWeakSpace_feasibleSet_inter_closedBall hUc hUconv uStar γ)

/-- Subsequence extraction in `feasibleSet U μ ∩ Metric.closedBall uStar γ`. -/
theorem extract_weak_subseq_feasibleSet_inter_closedBall [IsFiniteMeasure μ]
    (hUc : IsCompact U) (hUconv : Convex ℝ U)
    (uStar : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (γ : ℝ)
    (u : ℕ → ↥(feasibleSet U μ ∩ Metric.closedBall uStar γ)) :
    ∃ u₀ : ↥(feasibleSet U μ ∩ Metric.closedBall uStar γ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (u (φ k)).1)
        atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) u₀.1)) := by
  have hseq := isSeqCompact_toWeakSpace_feasibleSet_inter_closedBall hUc hUconv uStar γ
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, φ, hφ, hlim⟩ :=
    hseq (x := fun n ↦ toWeakSpace ℝ _ (u n).1) fun n ↦ mem_image_of_mem _ (u n).2
  exact ⟨⟨u₀, hu₀⟩, φ, hφ, hlim⟩

end WeakBallAndNormLSC

section ExistenceOfMinimizers

/-- Any weakly sequentially continuous real-valued functional on a weakly sequentially compact set
is bounded below. -/
theorem bddBelow_range_of_isSeqCompact_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {J : S → ℝ}
    (hS : IsSeqCompact (toWeakSpace ℝ E '' S)) (hJ : IsWeakSeqContinuousOn S J) :
    BddBelow (Set.range J) := by
  by_contra hnb
  rw [bddBelow_def] at hnb
  push Not at hnb
  choose y hy_mem hy_lt using fun n : ℕ ↦ hnb (-(n : ℝ))
  choose u hu using fun n : ℕ ↦ hy_mem n
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, φ, hφ, hlim⟩ :=
    hS (x := fun n ↦ toWeakSpace ℝ E (u n).1) fun n ↦ mem_image_of_mem _ (u n).2
  rw [isWeakSeqContinuousOn_def] at hJ
  have hJlim := hJ (fun k ↦ u (φ k)) ⟨u₀, hu₀⟩ hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hJlim.eventually (Ioi_mem_nhds (sub_one_lt _)))
  obtain ⟨K, hK⟩ := exists_nat_gt (1 - J ⟨u₀, hu₀⟩)
  set k := max N K
  have hk1 : J ⟨u₀, hu₀⟩ - 1 < J (u (φ k)) := hN k (le_max_left N K)
  have hk2 : J (u (φ k)) < -(φ k : ℝ) := by
    rw [hu (φ k)]
    exact hy_lt (φ k)
  have hk3 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
  have hk4 : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N K
  linarith

/-- Any weakly sequentially continuous real-valued functional on a nonempty weakly sequentially
compact set attains its global minimum. -/
theorem exists_minimizer_of_isSeqCompact_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {J : S → ℝ}
    (hne : S.Nonempty) (hS : IsSeqCompact (toWeakSpace ℝ E '' S))
    (hJ : IsWeakSeqContinuousOn S J) :
    ∃ uStar : S, ∀ u : S, J uStar ≤ J u := by
  have : Nonempty S := hne.to_subtype
  have hbdd : BddBelow (Set.range J) := bddBelow_range_of_isSeqCompact_toWeakSpace hS hJ
  set m₀ := ⨅ v : S, J v
  have hex (n : ℕ) : ∃ u : S, J u < m₀ + 1 / ((n : ℝ) + 1) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right m₀ (by positivity))
  choose u hu using hex
  obtain ⟨_, ⟨uStar, huStar, rfl⟩, φ, hφ, hlim⟩ :=
    hS (x := fun n ↦ toWeakSpace ℝ E (u n).1) fun n ↦ mem_image_of_mem _ (u n).2
  rw [isWeakSeqContinuousOn_def] at hJ
  have hJlim := hJ (fun k ↦ u (φ k)) ⟨uStar, huStar⟩ hlim
  have hsq : Tendsto (fun k ↦ J (u (φ k))) atTop (𝓝 m₀) := by
    have hupper : Tendsto (fun k : ℕ ↦ m₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 m₀) := by
      simpa using (tendsto_const_nhds (x := m₀)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ ciInf_le hbdd (u (φ k))) fun k ↦ ?_
    have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    have hdiv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (hu (φ k)).le.trans (add_le_add_right hdiv m₀)
  have heq : J ⟨uStar, huStar⟩ = m₀ := tendsto_nhds_unique hJlim hsq
  exact ⟨⟨uStar, huStar⟩, fun v ↦ heq ▸ ciInf_le hbdd v⟩

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X} {J : feasibleSet U μ → ℝ}

/-- Under `StandingAssumption U μ J`, the objective range `Set.range J` is bounded below. -/
theorem bddBelow_range_obj (hSA : StandingAssumption U μ J) : BddBelow (Set.range J) :=
  bddBelow_range_of_isSeqCompact_toWeakSpace
    hSA.isSeqCompact_toWeakSpace_feasibleSet hSA.weakSeqContinuous

/-- **Proposition 2.4**: under `StandingAssumption U μ J`, the abstract optimal control problem
admits at least one global minimizer. -/
theorem exists_globalMinimizer (hSA : StandingAssumption U μ J) :
    ∃ uStar : feasibleSet U μ, IsGlobalMinimizer J uStar := by
  obtain ⟨uStar, huStar⟩ := exists_minimizer_of_isSeqCompact_toWeakSpace
    hSA.feasibleSet_nonempty hSA.isSeqCompact_toWeakSpace_feasibleSet hSA.weakSeqContinuous
  exact ⟨uStar, isGlobalMinimizer_iff.mpr huStar⟩

/-- Under `StandingAssumption U μ J`, every linearly perturbed problem `perturbedObj J ξ` admits
at least one global minimizer on `feasibleSet U μ`. -/
theorem exists_globalMinimizer_perturbed (hSA : StandingAssumption U μ J)
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    ∃ uStar : feasibleSet U μ, ∀ u : feasibleSet U μ,
      perturbedObj J ξ uStar ≤ perturbedObj J ξ u := by
  obtain ⟨uStar, huStar⟩ := exists_globalMinimizer (hSA.perturbed ξ)
  exact ⟨uStar, isGlobalMinimizer_iff.mp huStar⟩

end ExistenceOfMinimizers

end Papers.arxiv_2307_05418
