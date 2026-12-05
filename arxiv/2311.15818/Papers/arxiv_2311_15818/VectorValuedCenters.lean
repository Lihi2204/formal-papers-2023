module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2311_15818.ClassGC

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Papers.arxiv_2311_15818.CentralSubspaces
import Papers.arxiv_2311_15818.VeselyCounterexample
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Restricted Centers in Bochner $L_p$ Spaces

This module formalizes **Theorem 3.2** (`main.tex` lines 468–493) of Das and Paul
(`arXiv:2311.15818v2`): for a nonzero finite measure space $(\Omega, \Sigma, \mu)$ and a
separable closed subspace $Y \le X$, stability of `wrcp` between $(X, Y)$ and
$(L_\infty(\Sigma, X), L_\infty(\Sigma, Y))$, and stability of $\mathscr{F}_p$-`rcp`
($1 \le p < \infty$) between $(X, Y)$ and $(L_p(\Sigma, X), L_p(\Sigma, Y))$, together with the
zero-measure counterexample (`theorem_3_2_counterexample_zero_measure`) showing `[NeZero μ]` is
necessary.

## Main declarations

* `lpTupleRadiusFun`, `lpTupleRadiusFun_def`, `HasTupleFpRCProp`, `hasTupleFpRCProp_def`
* `theorem_3_2_a_mp`, `theorem_3_2_a`, `theorem_3_2_b`,
  `theorem_3_2_counterexample_zero_measure`

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 3:
  - Theorem 3.2 (lines 468–493): `lpTupleRadiusFun`, `HasTupleFpRCProp`, `theorem_3_2_a_mp`,
    `theorem_3_2_a`, `theorem_3_2_b`, `theorem_3_2_counterexample_zero_measure`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

/-! ### Theorem 3.2: Measurable Selection and Stability of `wrcp` and $\mathscr{F}_p$-`rcp` -/

section Theorem32

/-- The $\ell_p$ radius functional
$f_p^n(\alpha_1, \dots, \alpha_n) = (\sum_{i=1}^n |\alpha_i|^p)^{1/p}$
on $\mathbb{R}_{\ge 0}^n$ (`main.tex` line 468). -/
@[expose] noncomputable def lpTupleRadiusFun (p : ℝ) {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |u i| ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpTupleRadiusFun`. -/
theorem lpTupleRadiusFun_def (p : ℝ) {n : ℕ} (u : Fin n → ℝ) :
    lpTupleRadiusFun p u = (∑ i : Fin n, |u i| ^ p) ^ (1 / p) := rfl

/-- The triplet $(X, Y, \mathcal{F}(X))$ has the *restricted $\mathscr{F}_p$-center property*
(`main.tex` line 468 & Theorem 3.2(b)) if for every nonempty finite ordered tuple
$(a_1, \dots, a_n)$ in $X$, there exists $y_0 \in Y$ minimizing
$(\sum_{i=1}^n \|y - a_i\|^p)^{1/p}$ over $y \in Y$. -/
@[expose] def HasTupleFpRCProp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (p : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (a : Fin n → X),
    ∃ y₀ : Y, ∀ y : Y,
      lpTupleRadiusFun p (fun i ↦ ‖(y₀ : X) - a i‖) ≤
        lpTupleRadiusFun p (fun i ↦ ‖(y : X) - a i‖)

/-- Definitional unfolding of `HasTupleFpRCProp`. -/
theorem hasTupleFpRCProp_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (p : ℝ) :
    HasTupleFpRCProp X Y p ↔
      ∀ (n : ℕ) [NeZero n] (a : Fin n → X),
        ∃ y₀ : Y, ∀ y : Y,
          lpTupleRadiusFun p (fun i ↦ ‖(y₀ : X) - a i‖) ≤
            lpTupleRadiusFun p (fun i ↦ ‖(y : X) - a i‖) := Iff.rfl

private lemma continuous_tupleWeightedSup {n : ℕ} [NeZero n] (ρ : Fin n → ℝ) :
    Continuous (tupleWeightedSup ρ) := by
  let C : ℝ := ∑ i : Fin n, |ρ i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine (LipschitzWith.of_dist_le_mul (K := NNReal.mk C hC) fun u v ↦ ?_).continuous
  have hhalf (u₁ v₁ : Fin n → ℝ) :
      tupleWeightedSup ρ u₁ - tupleWeightedSup ρ v₁ ≤ C * dist u₁ v₁ := by
    rw [sub_le_iff_le_add', tupleWeightedSup_le_iff]
    intro i
    have hterm : ρ i * u₁ i - ρ i * v₁ i ≤ C * dist u₁ v₁ := by
      calc ρ i * u₁ i - ρ i * v₁ i
          = ρ i * (u₁ i - v₁ i) := by ring
        _ ≤ |ρ i * (u₁ i - v₁ i)| := le_abs_self _
        _ = |ρ i| * dist (u₁ i) (v₁ i) := by rw [abs_mul, Real.dist_eq]
        _ ≤ C * dist u₁ v₁ :=
            mul_le_mul (Finset.single_le_sum (f := fun j ↦ |ρ j|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
              (dist_le_pi_dist u₁ v₁ i) dist_nonneg hC
    linarith [mul_le_tupleWeightedSup ρ v₁ i]
  rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_mk]
  exact ⟨hhalf u v, (hhalf v u).trans_eq (by rw [dist_comm])⟩

private lemma exists_ae_minimizer_pointwise {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X)) [TopologicalSpace.SeparableSpace Y]
    {n : ℕ} (f_tup : Fin n → Ω → X) (hf : ∀ i, AEStronglyMeasurable (f_tup i) μ)
    (Φ : (Fin n → ℝ) → ℝ) (hΦ_cont : Continuous Φ)
    (hex : ∀ z : Fin n → X, ∃ y₀ : Y, ∀ y : Y,
      Φ (fun i ↦ ‖(y₀ : X) - z i‖) ≤ Φ (fun i ↦ ‖(y : X) - z i‖)) :
    ∃ g₀ : Ω → Y, AEStronglyMeasurable g₀ μ ∧
      ∀ᵐ ω ∂μ, ∀ y : Y,
        Φ (fun i ↦ ‖(g₀ ω : X) - f_tup i ω‖) ≤ Φ (fun i ↦ ‖(y : X) - f_tup i ω‖) := by
  classical
  borelize X
  let g : Fin n → Ω → X := fun i ↦ (hf i).mk (f_tup i)
  have hg_sm (i : Fin n) : StronglyMeasurable (g i) := (hf i).stronglyMeasurable_mk
  let X₀ : Set X := closure (⋃ i : Fin n, Set.range (g i))
  have hX₀_closed : IsClosed X₀ := isClosed_closure
  have hX₀_sep : TopologicalSpace.SeparableSpace X₀ :=
    ((TopologicalSpace.IsSeparable.iUnion fun i ↦
      (hg_sm i).isSeparable_range).closure).separableSpace
  have : CompleteSpace X₀ := hX₀_closed.completeSpace_coe
  have : PolishSpace X₀ := inferInstance
  have : CompleteSpace Y := hY.completeSpace_coe
  have : PolishSpace Y := inferInstance
  let φ : Ω → Fin n → X₀ := fun ω i ↦
    ⟨g i ω, subset_closure (Set.mem_iUnion.mpr ⟨i, Set.mem_range_self ω⟩)⟩
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
    (hg_sm i).measurable.subtype_mk
  let ψ : (Fin n → X₀) → Y → ℝ := fun z y ↦ Φ (fun i ↦ ‖(y : X) - (z i : X)‖)
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    hΦ_cont.comp (continuous_pi fun i ↦ continuous_norm.comp
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))))
  let R : Set ((Fin n → X₀) × Y) := {p | ∀ y' : Y, ψ p.1 p.2 ≤ ψ p.1 y'}
  have hR_closed : IsClosed R := by
    simp only [R]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y' ↦
      isClosed_le hψ_cont (hψ_cont.comp (continuous_fst.prodMk continuous_const))
  have : Nonempty Y := ⟨0⟩
  have hR_an : AnalyticSet R := hR_closed.analyticSet
  have : IsFiniteMeasure (μ.map φ) := Measure.isFiniteMeasure_map μ φ
  obtain ⟨s, hs_meas, hs_mem⟩ := hR_an.exists_measurable_ae_uniformization (μ.map φ)
  refine ⟨s ∘ φ, (hs_meas.comp hφ_meas).aestronglyMeasurable, ?_⟩
  filter_upwards [ae_of_ae_map hφ_meas.aemeasurable hs_mem,
    ae_all_iff.mpr fun i ↦ (hf i).ae_eq_mk.symm] with ω hωZ hω_rep y
  have hproj : φ ω ∈ Prod.fst '' R := by
    obtain ⟨y₀, hy₀⟩ := hex fun i ↦ (φ ω i : X)
    exact ⟨(φ ω, y₀), hy₀, rfl⟩
  have h1 := hωZ hproj y
  have hφ_pt (i : Fin n) : (φ ω i : X) = f_tup i ω := hω_rep i
  change Φ (fun i ↦ ‖(s (φ ω) : X) - (φ ω i : X)‖) ≤ Φ (fun i ↦ ‖(y : X) - (φ ω i : X)‖) at h1
  simp_rw [hφ_pt] at h1
  exact h1

/-- **Theorem 3.2(a), forward direction** (`main.tex` lines 473, 478–488): If `Y` is a separable
closed subspace of a Banach space `X` and `(X, Y, ℱ(X))` has `wrcp`, then
`(L_∞(Σ, X), L_∞(Σ, Y), ℱ(L_∞(Σ, X)))` has `wrcp` for every finite measure space
`(Ω, Σ, μ)`. -/
theorem theorem_3_2_a_mp {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X)) [TopologicalSpace.SeparableSpace Y]
    (hXY : HasRestrictedWeightedChebyshevProp (Y : Set X) (nonemptyFiniteSubsets X)) :
    HasRestrictedWeightedChebyshevProp (Set.range (Y.subtypeL.compLpL ⊤ μ))
      (nonemptyFiniteSubsets (Lp X ⊤ μ)) := by
  intro F hF ρ hρ
  rcases mem_nonemptyFiniteSubsets_iff.mp hF with ⟨hne, hfin⟩
  have hF_fin : Fintype F := hfin.fintype
  have hF_ne : Nonempty F := hne.to_subtype
  by_cases hρ_zero : ∀ f : F, ρ f = 0
  · rw [restrictedWeightedCenters_def]
    refine ⟨0,
      (mem_restrictedCenters_iff_of_monotone (isMonotoneRadiusFun_weightedSupFun hρ)).mpr
        ⟨⟨0, map_zero _⟩, fun z _ ↦ ?_⟩⟩
    have h0 : radiusFun F (weightedSupFun F ρ) 0 ≤ 0 := by
      rw [radiusFun_def, weightedSupFun_le_iff hne]
      intro f
      simp [hρ_zero f]
    exact h0.trans (weightedSupFun_nonneg hρ (distProfile_nonneg z F))
  · push Not at hρ_zero
    obtain ⟨f_pos, hf_pos_ne⟩ := hρ_zero
    let n := Fintype.card F
    have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
    let eF := Fintype.equivFin F
    let f_tup : Fin n → Lp X ⊤ μ := fun i ↦ (eF.symm i).1
    let w_tup : Fin n → ℝ := fun i ↦ ρ (eF.symm i)
    have hw_nonneg : ∀ i, 0 ≤ w_tup i := fun i ↦ hρ (eF.symm i)
    let i₀ : Fin n := eF f_pos
    have hi₀_pos : 0 < w_tup i₀ := by
      have : w_tup i₀ = ρ f_pos := by simp [w_tup, i₀]
      rw [this]
      exact lt_of_le_of_ne (hρ f_pos) (Ne.symm hf_pos_ne)
    obtain ⟨g₀, hg₀_aem, hg₀_ae_min⟩ := exists_ae_minimizer_pointwise μ Y hY
      (fun i ↦ (f_tup i : Ω → X)) (fun i ↦ Lp.aestronglyMeasurable (f_tup i))
      (tupleWeightedSup w_tup) (continuous_tupleWeightedSup w_tup)
      fun z ↦ by
        let S_z : Set X := Set.range z
        have hS_fin : S_z.Finite := Set.finite_range _
        have hS_mem : S_z ∈ nonemptyFiniteSubsets X :=
          mem_nonemptyFiniteSubsets_iff.mpr ⟨Set.range_nonempty _, hS_fin⟩
        let ρ_z : lp (fun _ : S_z ↦ ℝ) ⊤ :=
          ⟨fun x ↦ sSup (Set.range fun j : {i : Fin n // z i = x.1} ↦ w_tup j.1),
            memℓp_infty ⟨‖ρ‖, by
              rintro _ ⟨x, rfl⟩
              dsimp only
              rcases x.2 with ⟨i, hi⟩
              have hne_fib : Nonempty {j : Fin n // z j = x.1} := ⟨⟨i, hi⟩⟩
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.sSup_nonneg
                (by rintro _ ⟨⟨j, _⟩, rfl⟩; exact hw_nonneg j))]
              refine csSup_le (Set.range_nonempty _) ?_
              rintro _ ⟨⟨j, _⟩, rfl⟩
              exact (le_abs_self _).trans
                (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ρ _)⟩⟩
        obtain ⟨y₀, hy₀_Y, hy₀_min⟩ := hXY S_z hS_mem ρ_z fun x ↦ by
          rcases x.2 with ⟨i, hi⟩
          have hne_fib : Nonempty {j : Fin n // z j = x.1} := ⟨⟨i, hi⟩⟩
          exact Real.sSup_nonneg (by rintro _ ⟨⟨j, _⟩, rfl⟩; exact hw_nonneg j)
        refine ⟨⟨y₀, hy₀_Y⟩, fun y ↦ ?_⟩
        have h_eq (u : Y) : tupleWeightedSup w_tup (fun i ↦ ‖(u : X) - z i‖) =
            weightedRadius ρ_z (u : X) := by
          rw [weightedRadius_def, radiusFun_def, weightedSupFun_apply]
          simp_rw [distProfile_apply hS_fin.isBounded]
          refine le_antisymm ?_ ?_
          · rw [tupleWeightedSup_le_iff]
            intro i
            have hbdd_z : BddAbove (Set.range fun t : S_z ↦ ρ_z t * ‖(u : X) - (t : X)‖) := by
              refine ⟨‖ρ_z‖ * (‖(u : X)‖ + Finset.univ.sup' Finset.univ_nonempty
                fun j : Fin n ↦ ‖z j‖), ?_⟩
              rintro _ ⟨x, rfl⟩
              rcases x.2 with ⟨j, hj⟩
              have h1 : ρ_z x ≤ ‖ρ_z‖ :=
                (le_abs_self _).trans (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ρ_z x)
              have h2 : ‖(u : X) - x.1‖ ≤ ‖(u : X)‖ + Finset.univ.sup' Finset.univ_nonempty
                  fun k : Fin n ↦ ‖z k‖ := by
                rw [← hj]
                exact (norm_sub_le _ _).trans (add_le_add le_rfl
                  (Finset.le_sup' (fun k : Fin n ↦ ‖z k‖) (Finset.mem_univ j)))
              exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
            exact (mul_le_mul_of_nonneg_right
              (le_csSup (Set.finite_range _).bddAbove ⟨⟨i, rfl⟩, rfl⟩) (norm_nonneg _)).trans
              (le_csSup hbdd_z ⟨⟨z i, ⟨i, rfl⟩⟩, rfl⟩)
          · refine csSup_le (Set.range_nonempty _) ?_
            rintro _ ⟨x, rfl⟩
            rcases x.2 with ⟨i₁, hi₁⟩
            have hne_fib : Nonempty {j : Fin n // z j = x.1} := ⟨⟨i₁, hi₁⟩⟩
            have hmul_eq : ρ_z x * ‖(u : X) - x.1‖ = sSup (Set.range fun
                j : {j : Fin n // z j = x.1} ↦ w_tup j.1 * ‖(u : X) - z j.1‖) := by
              refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
              · by_cases h0 : ‖(u : X) - x.1‖ = 0
                · rw [h0, mul_zero]
                  exact Real.sSup_nonneg (by
                    rintro _ ⟨⟨j, _⟩, rfl⟩; exact mul_nonneg (hw_nonneg j) (norm_nonneg _))
                · have hpos : 0 < ‖(u : X) - x.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
                  rw [← le_div_iff₀ hpos]
                  refine csSup_le (Set.range_nonempty _) ?_
                  rintro _ ⟨⟨j, hj⟩, rfl⟩
                  have hnorm_eq : ‖(u : X) - z j‖ = ‖(u : X) - x.1‖ := by rw [hj]
                  rw [le_div_iff₀ hpos, ← hnorm_eq]
                  exact le_csSup (Set.finite_range _).bddAbove ⟨⟨j, hj⟩, rfl⟩
              · rintro _ ⟨⟨j, hj⟩, rfl⟩
                have hnorm_eq : ‖(u : X) - z j‖ = ‖(u : X) - x.1‖ := by rw [hj]
                dsimp only
                rw [hnorm_eq]
                exact mul_le_mul_of_nonneg_right
                  (le_csSup (Set.finite_range _).bddAbove ⟨⟨j, hj⟩, rfl⟩) (norm_nonneg _)
            dsimp only
            rw [hmul_eq]
            refine csSup_le (Set.range_nonempty _) ?_
            rintro _ ⟨⟨j, _⟩, rfl⟩
            exact mul_le_tupleWeightedSup w_tup (fun k ↦ ‖(u : X) - z k‖) j
        rw [h_eq ⟨y₀, hy₀_Y⟩, h_eq y, weightedRadius_def, weightedRadius_def]
        dsimp only
        have hy₀_mem : y₀ ∈ restrictedCenters (Y : Set X) S_z (weightedSupFun S_z ρ_z) := by
          rw [restrictedCenters_def]
          exact ⟨hy₀_Y, hy₀_min⟩
        have hρ_z_nonneg : ∀ t : S_z, 0 ≤ ρ_z t := fun x ↦ by
          rcases x.2 with ⟨i, hi⟩
          have hne_fib : Nonempty {j : Fin n // z j = x.1} := ⟨⟨i, hi⟩⟩
          exact Real.sSup_nonneg (by rintro _ ⟨⟨j, _⟩, rfl⟩; exact hw_nonneg j)
        exact ((mem_restrictedCenters_iff_of_monotone
          (isMonotoneRadiusFun_weightedSupFun hρ_z_nonneg)).mp hy₀_mem).2 (y : X) y.2
    let M_f : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖f_tup i‖
    let C : ℝ := ‖f_tup i₀‖ + (‖ρ‖ * M_f) / w_tup i₀ + 1
    have hg₀_mem : MemLp g₀ ⊤ μ := by
      refine memLp_top_of_bound hg₀_aem C ?_
      filter_upwards [hg₀_ae_min, ae_all_iff.mpr fun i ↦ Lp.ae_norm_le_norm_top (f_tup i)] with
        ω hmin hfnorm
      have h0_le : tupleWeightedSup w_tup (fun i ↦ ‖(0 : X) - f_tup i ω‖) ≤ ‖ρ‖ * M_f := by
        rw [tupleWeightedSup_le_iff]
        intro i
        rw [zero_sub, norm_neg]
        exact mul_le_mul ((le_abs_self _).trans
            (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ρ _))
          ((hfnorm i).trans (Finset.le_sup' (fun j : Fin n ↦ ‖f_tup j‖) (Finset.mem_univ i)))
          (norm_nonneg _) (norm_nonneg _)
      have hdiff_le : ‖(g₀ ω : X) - f_tup i₀ ω‖ ≤ (‖ρ‖ * M_f) / w_tup i₀ := by
        rw [le_div_iff₀ hi₀_pos, mul_comm]
        exact (mul_le_tupleWeightedSup w_tup _ i₀).trans ((hmin 0).trans h0_le)
      calc ‖g₀ ω‖ = ‖(g₀ ω : X)‖ := (Submodule.norm_coe _).symm
        _ ≤ ‖(g₀ ω : X) - f_tup i₀ ω‖ + ‖f_tup i₀ ω‖ := by
            simpa [sub_add_cancel] using norm_add_le ((g₀ ω : X) - f_tup i₀ ω) (f_tup i₀ ω)
        _ ≤ C := by dsimp only [C]; linarith [hfnorm i₀]
    let g_lp : Lp Y ⊤ μ := hg₀_mem.toLp g₀
    let G_lp : Lp X ⊤ μ := Y.subtypeL.compLpL ⊤ μ g_lp
    have hG_ae : (G_lp : Ω → X) =ᵐ[μ] fun ω ↦ (g₀ ω : X) := by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Y.subtypeL g_lp,
        hg₀_mem.coeFn_toLp] with ω h1 h2
      rw [h1]
      exact congrArg Subtype.val h2
    rw [restrictedWeightedCenters_def]
    refine ⟨G_lp,
      (mem_restrictedCenters_iff_of_monotone (isMonotoneRadiusFun_weightedSupFun hρ)).mpr
        ⟨⟨g_lp, rfl⟩, ?_⟩⟩
    rintro _ ⟨h_lp, rfl⟩
    change weightedRadius ρ G_lp ≤ weightedRadius ρ (Y.subtypeL.compLpL ⊤ μ h_lp)
    rw [weightedRadius_le_iff hne hfin.isBounded ρ]
    intro f
    let i := eF f
    have hfi_eq : f.1 = f_tup i := by simp [f_tup, i]
    have hwi_eq : ρ f = w_tup i := by simp [w_tup, i]
    rw [hfi_eq, hwi_eq]
    have h_ae_j : ∀ᵐ ω ∂μ, ∀ j : Fin n,
        ‖(h_lp ω : X) - f_tup j ω‖ ≤ ‖Y.subtypeL.compLpL ⊤ μ h_lp - f_tup j‖ :=
      ae_all_iff.mpr fun j ↦ by
        filter_upwards [ContinuousLinearMap.coeFn_compLpL Y.subtypeL h_lp,
          Lp.coeFn_sub (Y.subtypeL.compLpL ⊤ μ h_lp) (f_tup j),
          Lp.ae_norm_le_norm_top (Y.subtypeL.compLpL ⊤ μ h_lp - f_tup j)] with ω h1 h2 h3
        have h_eq : (h_lp ω : X) - f_tup j ω = (Y.subtypeL.compLpL ⊤ μ h_lp - f_tup j) ω := by
          rw [h2, Pi.sub_apply, h1]
          rfl
        rw [h_eq]
        exact h3
    have h_ae_pt : ∀ᵐ ω ∂μ,
        w_tup i * ‖(G_lp - f_tup i) ω‖ ≤ weightedRadius ρ (Y.subtypeL.compLpL ⊤ μ h_lp) := by
      filter_upwards [hG_ae, hg₀_ae_min, Lp.coeFn_sub G_lp (f_tup i), h_ae_j] with
        ω hGω hmin hsub hj
      rw [hsub, Pi.sub_apply, hGω]
      refine ((mul_le_tupleWeightedSup w_tup _ i).trans (hmin (h_lp ω))).trans ?_
      rw [tupleWeightedSup_le_iff]
      intro j
      exact (mul_le_mul_of_nonneg_left (hj j) (hw_nonneg j)).trans
        (((weightedRadius_le_iff hne hfin.isBounded ρ).mp le_rfl) (eF.symm j))
    by_cases hwi0 : w_tup i = 0
    · rw [hwi0, zero_mul, weightedRadius_def, radiusFun_def]
      exact weightedSupFun_nonneg hρ (distProfile_nonneg _ F)
    · have hwi_pos : 0 < w_tup i := lt_of_le_of_ne (hw_nonneg i) (Ne.symm hwi0)
      have h_norm_le :
          ‖G_lp - f_tup i‖ ≤ weightedRadius ρ (Y.subtypeL.compLpL ⊤ μ h_lp) / w_tup i :=
        Lp.norm_top_le_of_ae_bound
          (div_nonneg (weightedSupFun_nonneg hρ (distProfile_nonneg _ F)) hwi_pos.le)
          (h_ae_pt.mono fun ω hω ↦ (le_div_iff₀ hwi_pos).mpr (by rwa [mul_comm]))
      rwa [le_div_iff₀ hwi_pos, mul_comm] at h_norm_le

/-- **Theorem 3.2(a), equivalence** (`main.tex` line 473): On a nonzero finite measure space,
`(X, Y, ℱ(X))` has `wrcp` if and only if `(L_∞(Σ, X), L_∞(Σ, Y), ℱ(L_∞(Σ, X)))` has `wrcp`. -/
theorem theorem_3_2_a {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [NeZero μ] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X)) [TopologicalSpace.SeparableSpace Y] :
    HasRestrictedWeightedChebyshevProp (Y : Set X) (nonemptyFiniteSubsets X) ↔
      HasRestrictedWeightedChebyshevProp (Set.range (Y.subtypeL.compLpL ⊤ μ))
        (nonemptyFiniteSubsets (Lp X ⊤ μ)) := by
  refine ⟨theorem_3_2_a_mp μ Y hY, fun hLp F hF ρ hρ ↦ ?_⟩
  rcases mem_nonemptyFiniteSubsets_iff.mp hF with ⟨hne, hfin⟩
  have : Countable F := hfin.countable
  let constLp : X →L[ℝ] Lp X ⊤ μ := Lp.constL ⊤ μ ℝ
  have hconst_norm (x : X) : ‖constLp x‖ = ‖x‖ := by
    simpa [constLp] using Lp.norm_const (p := ⊤) (μ := μ) x ENNReal.top_ne_zero
  let F_lp : Set (Lp X ⊤ μ) := constLp '' F
  have hF_lp : F_lp ∈ nonemptyFiniteSubsets (Lp X ⊤ μ) :=
    mem_nonemptyFiniteSubsets_iff.mpr ⟨hne.image _, hfin.image _⟩
  have hinj : InjOn constLp F := fun x₁ _ x₂ _ heq ↦ by
    have h0 : ‖constLp (x₁ - x₂)‖ = 0 := by rw [map_sub, heq, sub_self, norm_zero]
    rw [hconst_norm, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  let eF : F ≃ F_lp := Equiv.Set.imageOfInjOn constLp F hinj
  let ρ_lp : lp (fun _ : F_lp ↦ ℝ) ⊤ :=
    ⟨fun g ↦ ρ (eF.symm g), memℓp_infty ⟨‖ρ‖, by
      rintro _ ⟨g, rfl⟩
      exact lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ρ _⟩⟩
  obtain ⟨_, ⟨g_lp, rfl⟩, hmin_lp⟩ := hLp F_lp hF_lp ρ_lp fun g ↦ hρ (eF.symm g)
  have h_ae_dist : ∀ᵐ ω ∂μ, ∀ a : F,
      ‖(g_lp ω : X) - a.1‖ ≤ ‖Y.subtypeL.compLpL ⊤ μ g_lp - constLp a.1‖ :=
    ae_all_iff.mpr fun a ↦ by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Y.subtypeL g_lp,
        Lp.coeFn_const ⊤ μ a.1,
        Lp.coeFn_sub (Y.subtypeL.compLpL ⊤ μ g_lp) (constLp a.1),
        Lp.ae_norm_le_norm_top (Y.subtypeL.compLpL ⊤ μ g_lp - constLp a.1)] with ω h1 h2 h3 h4
      have h_eq : (g_lp ω : X) - a.1 = (Y.subtypeL.compLpL ⊤ μ g_lp - constLp a.1) ω := by
        rw [h3, Pi.sub_apply, h1]
        have hconst : (constLp a.1 : Ω → X) ω = a.1 := h2
        rw [hconst]
        rfl
      rw [h_eq]
      exact h4
  obtain ⟨ω₀, hω₀⟩ := h_ae_dist.exists
  rw [restrictedWeightedCenters_def]
  refine ⟨(g_lp ω₀ : X),
    (mem_restrictedCenters_iff_of_monotone (isMonotoneRadiusFun_weightedSupFun hρ)).mpr
      ⟨(g_lp ω₀).2, fun y hy ↦ ?_⟩⟩
  change weightedRadius ρ (g_lp ω₀ : X) ≤ weightedRadius ρ y
  rw [weightedRadius_le_iff hne hfin.isBounded ρ]
  intro a
  have h1 : weightedRadius ρ_lp (Y.subtypeL.compLpL ⊤ μ g_lp) ≤
      weightedRadius ρ_lp (constLp y) := by
    have hmin_mem : Y.subtypeL.compLpL ⊤ μ g_lp ∈ restrictedCenters
        (Set.range (Y.subtypeL.compLpL ⊤ μ)) F_lp (weightedSupFun F_lp ρ_lp) := by
      rw [restrictedCenters_def]
      exact ⟨⟨g_lp, rfl⟩, hmin_lp⟩
    let yY : Y := ⟨y, hy⟩
    have hρ_lp : ∀ g : F_lp, 0 ≤ ρ_lp g := fun g ↦ hρ (eF.symm g)
    exact ((mem_restrictedCenters_iff_of_monotone (isMonotoneRadiusFun_weightedSupFun hρ_lp)).mp
      hmin_mem).2 (constLp y) ⟨Lp.const ⊤ μ yY, Lp.ext (by
        filter_upwards [ContinuousLinearMap.coeFn_compLpL Y.subtypeL (Lp.const ⊤ μ yY),
          Lp.coeFn_const ⊤ μ yY, Lp.coeFn_const ⊤ μ y] with ω' h1 h2 h3
        have h1' : (Y.subtypeL.compLpL ⊤ μ (Lp.const ⊤ μ yY)) ω' =
            ((Lp.const ⊤ μ yY) ω' : X) := h1
        have h2' : (Lp.const ⊤ μ yY) ω' = yY := h2
        have h3' : (constLp y : Ω → X) ω' = y := h3
        rw [h1', h2', h3'])⟩
  have h2 :
      ρ a * ‖(g_lp ω₀ : X) - a.1‖ ≤ weightedRadius ρ_lp (Y.subtypeL.compLpL ⊤ μ g_lp) := by
    have ha_eq : ρ a = ρ_lp (eF a) := by simp [ρ_lp]
    have h_ef : ((eF a : F_lp) : Lp X ⊤ μ) = constLp a.1 := rfl
    have hbound := ((weightedRadius_le_iff (hne.image _) (hfin.image _).isBounded ρ_lp
      (x := Y.subtypeL.compLpL ⊤ μ g_lp)).mp le_rfl) (eF a)
    rw [h_ef] at hbound
    have hmul := mul_le_mul_of_nonneg_left (hω₀ a) (hρ a)
    rw [ha_eq] at hmul
    rw [ha_eq]
    exact hmul.trans hbound
  refine (h2.trans h1).trans ?_
  rw [weightedRadius_le_iff (hne.image _) (hfin.image _).isBounded ρ_lp]
  intro g
  have hg_eq : ‖constLp y - g.1‖ = ‖y - (eF.symm g).1‖ := by
    have : g.1 = constLp (eF.symm g).1 := (congrArg Subtype.val (eF.apply_symm_apply g)).symm
    rw [this, ← map_sub, hconst_norm]
  have hρg : ρ_lp g = ρ (eF.symm g) := rfl
  rw [hρg, hg_eq]
  exact ((weightedRadius_le_iff hne hfin.isBounded ρ).mp le_rfl) (eF.symm g)

/-- **Theorem 3.2(b)** (`main.tex` lines 474, 490–493): For $1 \le p < \infty$, a separable closed
subspace $Y \le X$, and a nonzero finite measure space $(\Omega, \Sigma, \mu)$,
$(X, Y, \mathcal{F}(X))$ has $\mathscr{F}_p$-`rcp` if and only if
$(L_p(\Sigma, X), L_p(\Sigma, Y), \mathcal{F}(L_p(\Sigma, X)))$ has $\mathscr{F}_p$-`rcp`. -/
theorem theorem_3_2_b {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [NeZero μ] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X)) [TopologicalSpace.SeparableSpace Y]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    HasTupleFpRCProp X Y p.toReal ↔
      HasTupleFpRCProp (Lp X p μ)
        (LinearMap.range (Y.subtypeL.compLpL p μ).toLinearMap) p.toReal := by
  have hp1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have h_norm_rpow (u v : Lp X p μ) : ‖u - v‖ ^ p.toReal = ∫ ω, ‖u ω - v ω‖ ^ p.toReal ∂μ := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (u - v)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v] with ω hω
    rw [hω, Pi.sub_apply]
  have h_rpow_sum_iff {n : ℕ} (u v : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
      lpTupleRadiusFun p.toReal u ≤ lpTupleRadiusFun p.toReal v ↔
        ∑ i, u i ^ p.toReal ≤ ∑ i, v i ^ p.toReal := by
    simp only [lpTupleRadiusFun, abs_of_nonneg (hu _), abs_of_nonneg (hv _)]
    have hsu : 0 ≤ ∑ i, u i ^ p.toReal :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p.toReal
    have hsv : 0 ≤ ∑ i, v i ^ p.toReal :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hv i) p.toReal
    refine ⟨fun h ↦ ?_, fun h ↦ Real.rpow_le_rpow hsu h (by positivity)⟩
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hsu _) h hp_pos.le
    rwa [← Real.rpow_mul hsu, ← Real.rpow_mul hsv, one_div_mul_cancel hp_pos.ne',
      Real.rpow_one, Real.rpow_one] at h1
  have h_int_sub (u v : Lp X p μ) : Integrable (fun ω ↦ ‖u ω - v ω‖ ^ p.toReal) μ := by
    have hint := (Lp.memLp (u - v)).integrable_norm_rpow hp0 hp_top
    refine hint.congr ?_
    filter_upwards [Lp.coeFn_sub u v] with ω hω
    rw [hω, Pi.sub_apply]
  refine ⟨fun hXY n hn a ↦ ?_, fun hLp n hn a ↦ ?_⟩
  · obtain ⟨g₀, hg₀_aem, hg₀_ae_min⟩ := exists_ae_minimizer_pointwise μ Y hY
      (fun i ↦ (a i : Ω → X)) (fun i ↦ Lp.aestronglyMeasurable (a i))
      (lpTupleRadiusFun p.toReal)
      ((Continuous.rpow_const (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr hp_pos.le))
        fun _ ↦ Or.inr (by positivity)) (fun z ↦ hXY n z)
    have h_int_a (i : Fin n) : Integrable (fun ω ↦ ‖a i ω‖ ^ p.toReal) μ := by
      simpa using h_int_sub (a i) 0
    have h_aem_rpow : AEStronglyMeasurable (fun ω ↦ ‖g₀ ω‖ ^ p.toReal) μ :=
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        hg₀_aem.norm
    have h_int_g₀ : Integrable (fun ω ↦ ‖g₀ ω‖ ^ p.toReal) μ := by
      refine (((integrable_finsetSum Finset.univ fun i _ ↦ h_int_a i).add (h_int_a 0)).const_mul
        (2 ^ p.toReal)).mono' h_aem_rpow ?_
      filter_upwards [hg₀_ae_min] with ω hmin
      have h0_le : ‖(g₀ ω : X) - a 0 ω‖ ^ p.toReal ≤ ∑ i : Fin n, ‖a i ω‖ ^ p.toReal := by
        have h0_sum : ∑ i : Fin n, ‖(g₀ ω : X) - a i ω‖ ^ p.toReal ≤
            ∑ i : Fin n, ‖a i ω‖ ^ p.toReal := by
          simpa using
            (h_rpow_sum_iff _ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mp (hmin 0)
        exact (Finset.single_le_sum (f := fun i : Fin n ↦ ‖(g₀ ω : X) - a i ω‖ ^ p.toReal)
          (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p.toReal)
          (Finset.mem_univ (0 : Fin n))).trans h0_sum
      have htri : ‖g₀ ω‖ ≤ ‖(g₀ ω : X) - a 0 ω‖ + ‖a 0 ω‖ := by
        rw [← Submodule.norm_coe]
        simpa [sub_add_cancel] using norm_add_le ((g₀ ω : X) - a 0 ω) (a 0 ω)
      have hmax_le : max ‖(g₀ ω : X) - a 0 ω‖ ‖a 0 ω‖ ≤ ‖(g₀ ω : X) - a 0 ω‖ + ‖a 0 ω‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p.toReal)]
      calc ‖g₀ ω‖ ^ p.toReal ≤ (2 * max ‖(g₀ ω : X) - a 0 ω‖ ‖a 0 ω‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (by
              linarith [le_max_left ‖(g₀ ω : X) - a 0 ω‖ ‖a 0 ω‖,
                le_max_right ‖(g₀ ω : X) - a 0 ω‖ ‖a 0 ω‖]) hp_pos.le
        _ = (2 ^ p.toReal) * (max ‖(g₀ ω : X) - a 0 ω‖ ‖a 0 ω‖) ^ p.toReal :=
            Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
        _ ≤ (2 ^ p.toReal) * (‖(g₀ ω : X) - a 0 ω‖ ^ p.toReal + ‖a 0 ω‖ ^ p.toReal) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total ‖(g₀ ω : X) - a 0 ω‖ ‖a 0 ω‖ with hle | hge
            · rw [max_eq_right hle]
              linarith [Real.rpow_nonneg (norm_nonneg ((g₀ ω : X) - a 0 ω)) p.toReal]
            · rw [max_eq_left hge]
              linarith [Real.rpow_nonneg (norm_nonneg (a 0 ω)) p.toReal]
        _ ≤ (2 ^ p.toReal) * (∑ i : Fin n, ‖a i ω‖ ^ p.toReal + ‖a 0 ω‖ ^ p.toReal) :=
            mul_le_mul_of_nonneg_left (add_le_add h0_le le_rfl) (by positivity)
    have hg₀_mem : MemLp g₀ p μ := (integrable_norm_rpow_iff hg₀_aem hp0 hp_top).mp h_int_g₀
    let g_lp : Lp Y p μ := hg₀_mem.toLp g₀
    let G_lp : Lp X p μ := Y.subtypeL.compLpL p μ g_lp
    have hG_ae : (G_lp : Ω → X) =ᵐ[μ] fun ω ↦ (g₀ ω : X) := by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Y.subtypeL g_lp,
        hg₀_mem.coeFn_toLp] with ω h1 h2
      rw [h1]
      exact congrArg Subtype.val h2
    refine ⟨⟨G_lp, ⟨g_lp, rfl⟩⟩, ?_⟩
    rintro ⟨_, ⟨h_lp, rfl⟩⟩
    dsimp only
    simp only [ContinuousLinearMap.coe_coe]
    rw [h_rpow_sum_iff _ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)]
    simp_rw [h_norm_rpow]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ h_int_sub G_lp (a i),
      ← integral_finsetSum Finset.univ fun i _ ↦ h_int_sub (Y.subtypeL.compLpL p μ h_lp) (a i)]
    refine integral_mono_ae
      (integrable_finsetSum Finset.univ fun i _ ↦ h_int_sub G_lp (a i))
      (integrable_finsetSum Finset.univ fun i _ ↦
        h_int_sub (Y.subtypeL.compLpL p μ h_lp) (a i)) ?_
    filter_upwards [hG_ae, hg₀_ae_min, ContinuousLinearMap.coeFn_compLpL Y.subtypeL h_lp] with
      ω hGω hmin hHω
    have hHω' : (Y.subtypeL.compLpL p μ h_lp) ω = (h_lp ω : X) := hHω
    rw [hGω, hHω']
    exact (h_rpow_sum_iff _ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mp (hmin (h_lp ω))
  · let constLp (x : X) : Lp X p μ := Lp.const p μ x
    obtain ⟨⟨_, ⟨g_lp, rfl⟩⟩, hmin_lp⟩ := hLp n (fun i ↦ constLp (a i))
    let Φ_Y : Y → ℝ := fun y ↦ ∑ i : Fin n, ‖(y : X) - a i‖ ^ p.toReal
    have hΦ_bdd : BddBelow (Set.range Φ_Y) := ⟨0, by
      rintro _ ⟨y, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p.toReal⟩
    set I : ℝ := sInf (Set.range Φ_Y)
    have h_int_le (y : Y) : ∫ ω, Φ_Y (g_lp ω) ∂μ ≤ ∫ _, Φ_Y y ∂μ := by
      let hy_lp : Lp Y p μ := Lp.const p μ y
      have h1 := (h_rpow_sum_iff _ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mp
        (hmin_lp ⟨Y.subtypeL.compLpL p μ hy_lp, ⟨hy_lp, rfl⟩⟩)
      dsimp only at h1
      simp only [ContinuousLinearMap.coe_coe] at h1
      simp_rw [h_norm_rpow] at h1
      rw [← integral_finsetSum Finset.univ
            (fun i _ ↦ h_int_sub (Y.subtypeL.compLpL p μ g_lp) (constLp (a i))),
        ← integral_finsetSum Finset.univ
            (fun i _ ↦ h_int_sub (Y.subtypeL.compLpL p μ hy_lp) (constLp (a i)))] at h1
      have h_lhs :
          (fun ω ↦ ∑ i : Fin n, ‖(Y.subtypeL.compLpL p μ g_lp) ω - constLp (a i) ω‖ ^ p.toReal)
            =ᵐ[μ] fun ω ↦ Φ_Y (g_lp ω) := by
        filter_upwards [ContinuousLinearMap.coeFn_compLpL Y.subtypeL g_lp,
          ae_all_iff.mpr fun i : Fin n ↦ Lp.coeFn_const p μ (a i)] with ω h1 haω
        simp only [Φ_Y, constLp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h1, show ((Lp.const p μ (a i) : Lp X p μ) ω) = a i from haω i]
        rfl
      have h_rhs :
          (fun ω ↦ ∑ i : Fin n, ‖(Y.subtypeL.compLpL p μ hy_lp) ω - constLp (a i) ω‖ ^ p.toReal)
            =ᵐ[μ] fun _ ↦ Φ_Y y := by
        filter_upwards [ContinuousLinearMap.coeFn_compLpL Y.subtypeL hy_lp,
          Lp.coeFn_const p μ y,
          ae_all_iff.mpr fun i : Fin n ↦ Lp.coeFn_const p μ (a i)] with ω h1 h2 haω
        simp only [Φ_Y, constLp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h1, show (hy_lp ω : Y) = y from h2,
          show ((Lp.const p μ (a i) : Lp X p μ) ω) = a i from haω i]
        rfl
      rwa [integral_congr_ae h_lhs, integral_congr_ae h_rhs] at h1
    have h_int_I : ∫ ω, Φ_Y (g_lp ω) ∂μ ≤ ∫ _, I ∂μ := by
      rw [integral_const, smul_eq_mul, Measure.real]
      have hμ_pos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos
        (Measure.measure_univ_ne_zero.mpr ‹NeZero μ›.out) (measure_ne_top μ Set.univ)
      rw [← div_le_iff₀' hμ_pos]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      rw [div_le_iff₀' hμ_pos]
      have h2 := h_int_le y
      rwa [integral_const, smul_eq_mul, Measure.real] at h2
    have h_int_g : Integrable (fun ω ↦ Φ_Y (g_lp ω)) μ :=
      ((integrable_finsetSum Finset.univ
        fun i _ ↦ h_int_sub (Y.subtypeL.compLpL p μ g_lp) (constLp (a i)))).congr (by
          filter_upwards [ContinuousLinearMap.coeFn_compLpL Y.subtypeL g_lp,
            ae_all_iff.mpr fun i : Fin n ↦ Lp.coeFn_const p μ (a i)] with ω h1 haω
          simp only [Φ_Y, constLp]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h1, show ((Lp.const p μ (a i) : Lp X p μ) ω) = a i from haω i]
          rfl)
    have h_ae_eq_I : (fun _ ↦ I) =ᵐ[μ] fun ω ↦ Φ_Y (g_lp ω) :=
      (integral_eq_iff_of_ae_le (integrable_const I) h_int_g
        (Eventually.of_forall fun ω ↦ csInf_le hΦ_bdd ⟨g_lp ω, rfl⟩)).mp (le_antisymm
          (integral_mono_ae (integrable_const I) h_int_g
            (Eventually.of_forall fun ω ↦ csInf_le hΦ_bdd ⟨g_lp ω, rfl⟩))
          h_int_I)
    obtain ⟨ω₀, hω₀⟩ := h_ae_eq_I.exists
    refine ⟨g_lp ω₀, fun y ↦ ?_⟩
    rw [h_rpow_sum_iff _ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)]
    have hω₀' : Φ_Y (g_lp ω₀) = I := hω₀.symm
    change Φ_Y (g_lp ω₀) ≤ Φ_Y y
    rw [hω₀']
    exact csInf_le hΦ_bdd ⟨y, rfl⟩

private lemma separableSpace_c0Subspace : TopologicalSpace.SeparableSpace c0Subspace := by
  let D : Set c0Subspace :=
    Set.range fun p : Σ N : ℕ, (Fin N → ℚ) ↦
      finSupC0 (fun n ↦ if h : n < p.1 then (p.2 ⟨n, h⟩ : ℝ) else 0) p.1
  have hD_dense : Dense D := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.mp (mem_c0Subspace_iff.mp x.2) (r / 2) (half_pos hr)
    have hq_ex (i : Fin N) : ∃ q : ℚ, |(x.1 : ℕ → ℝ) i.1 - (q : ℝ)| < r / 2 := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show (x.1 : ℕ → ℝ) i.1 - r / 2 < (x.1 : ℕ → ℝ) i.1 + r / 2 by linarith)
      exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq_ex
    let d : c0Subspace := finSupC0 (fun n ↦ if h : n < N then (q ⟨n, h⟩ : ℝ) else 0) N
    refine ⟨d, ?_, ⟨⟨N, q⟩, rfl⟩⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    have hnorm_le : ‖x - d‖ ≤ r / 2 := by
      change ‖(x - d).1‖ ≤ r / 2
      refine lp.norm_le_of_forall_le (half_pos hr).le fun n ↦ ?_
      rw [Real.norm_eq_abs, c0Subspace_coe_sub]
      by_cases hn : n < N
      · rw [finSupC0_apply, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
        simp only [hn, dite_true]
        exact (hq ⟨n, hn⟩).le
      · rw [finSupC0_apply, ite_eq_right_iff.mpr fun h ↦ (hn h).elim, sub_zero]
        simpa [Real.dist_eq] using (hN n (not_lt.mp hn)).le
    exact hnorm_le.trans_lt (by linarith)
  exact ⟨⟨D, Set.countable_range _, hD_dense⟩⟩

/-- Counterexample showing that `[NeZero μ]` is essential in Theorems 3.2(a) and 3.2(b): on the
zero finite measure space `(Unit, 0)`, there exist a Banach space `X` (`c0Subspace`) and a
separable closed subspace `Y ≤ X` (`ker(f)` for `f n = (3/4)^(n+1)`) such that
`(L_∞(0, X), L_∞(0, Y), ℱ)` has `wrcp` and `(L_p(0, X), L_p(0, Y), ℱ)` has `ℱ_p`-`rcp` for
all `1 ≤ p < ∞`, whereas `(X, Y, ℱ)` fails both `wrcp` and `ℱ_p`-`rcp` for all `1 ≤ p < ∞`. -/
theorem theorem_3_2_counterexample_zero_measure :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (Y : Submodule ℝ X), IsClosed (Y : Set X) ∧ TopologicalSpace.SeparableSpace Y ∧
      HasRestrictedWeightedChebyshevProp
        (Set.range (Y.subtypeL.compLpL ⊤ (0 : Measure Unit)))
        (nonemptyFiniteSubsets (Lp X ⊤ (0 : Measure Unit))) ∧
      ¬ HasRestrictedWeightedChebyshevProp (Y : Set X) (nonemptyFiniteSubsets X) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
        HasTupleFpRCProp (Lp X p (0 : Measure Unit))
          (LinearMap.range (Y.subtypeL.compLpL p (0 : Measure Unit)).toLinearMap) p.toReal ∧
        ¬ HasTupleFpRCProp X Y p.toReal) := by
  let f_fun (n : ℕ) : ℝ := (3 / 4 : ℝ) ^ (n + 1)
  have hf_pos (n : ℕ) : 0 < f_fun n := by positivity
  have hf_sum : Summable f_fun :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left
      (3 / 4 : ℝ)).congr fun n ↦ by simp [f_fun, pow_succ']
  have hf_tsum : ∑' n : ℕ, f_fun n = 3 := by
    have hmul : (∑' n : ℕ, f_fun n) = (3 / 4 : ℝ) * ∑' n : ℕ, (3 / 4 : ℝ) ^ n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp [f_fun, pow_succ']
    rw [hmul, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  let f : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨f_fun, (memℓp_gen_iff (by norm_num :
    (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mpr (by
      simpa [Real.norm_eq_abs, abs_of_pos (hf_pos _)] using hf_sum)⟩
  have hf_apply (n : ℕ) : f n = f_fun n := rfl
  have hf_abs_tsum : ∑' k : ℕ, |f k| = 3 := by
    simpa [hf_apply, abs_of_pos (hf_pos _)] using hf_tsum
  have hsupp : {n : ℕ | f n ≠ 0}.Infinite := by
    have huniv : {n : ℕ | f n ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall fun n ↦ (hf_pos n).ne'
    rw [huniv]
    exact Set.infinite_univ
  have hlt : ∀ n : ℕ, 2 * |f n| < ∑' k : ℕ, |f k| := fun n ↦ by
    rw [hf_abs_tsum, hf_apply, abs_of_pos (hf_pos n)]
    have hpow : (3 / 4 : ℝ) ^ (n + 1) ≤ 3 / 4 := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  have h_complete : CompleteSpace c0Subspace := isClosed_c0Subspace.completeSpace_coe
  let Y : Submodule ℝ c0Subspace := LinearMap.ker (c0DualPairing f).toLinearMap
  have hY_closed : IsClosed (Y : Set c0Subspace) := (c0DualPairing f).isClosed_ker
  have h_c0_sep : TopologicalSpace.SeparableSpace c0Subspace := separableSpace_c0Subspace
  have h_c0_sec : SecondCountableTopology c0Subspace :=
    UniformSpace.secondCountable_of_separable c0Subspace
  have hY_sep : TopologicalSpace.SeparableSpace Y := inferInstance
  have h_lp_zero : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp c0Subspace p (0 : Measure Unit)),
      g = 0 := fun p _ g ↦
    (Lp.norm_eq_zero_iff (zero_lt_one.trans_le (Fact.out : 1 ≤ p))).mp
      (Lp.norm_measure_zero g)
  refine ⟨c0Subspace, inferInstance, inferInstance, h_complete, Y, hY_closed, hY_sep, ?_, ?_, ?_⟩
  · intro F hF ρ hρ
    rw [restrictedWeightedCenters_def]
    refine ⟨0, (mem_restrictedCenters_iff_of_monotone
      (isMonotoneRadiusFun_weightedSupFun hρ)).mpr
      ⟨⟨(0 : Lp Y ⊤ (0 : Measure Unit)), h_lp_zero ⊤ _⟩, fun z _ ↦ ?_⟩⟩
    rw [h_lp_zero ⊤ z]
  · intro hwrcp
    exact not_hasClassGC_ker_c0DualPairing_of_two_mul_lt f hsupp hlt
      (HasClassGC.of_hasRestrictedWeightedChebyshevProp_finite hwrcp)
  · intro p _ hp_top
    refine ⟨fun n _ a ↦ ⟨0, fun y ↦ ?_⟩, fun hFp ↦ ?_⟩
    · have hy0 : y = 0 := Subtype.ext (h_lp_zero p y.1)
      rw [hy0]
    · have hp1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
      have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
      obtain ⟨y₀, hy₀⟩ := hFp 1 (fun _ ↦ c0Basis 0)
      have h_rad1 (u : c0Subspace) :
          lpTupleRadiusFun p.toReal (fun _ : Fin 1 ↦ ‖u - c0Basis 0‖) = ‖u - c0Basis 0‖ := by
        rw [lpTupleRadiusFun_def, Finset.univ_unique, Finset.sum_singleton,
          abs_of_nonneg (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have hmin (y : Y) : ‖(y₀ : c0Subspace) - c0Basis 0‖ ≤ ‖(y : c0Subspace) - c0Basis 0‖ := by
        simpa only [h_rad1] using hy₀ y
      let z : c0Subspace := c0Basis 0 - y₀.1
      have hz_norm : ‖z‖ = ‖(y₀ : c0Subspace) - c0Basis 0‖ := norm_sub_rev _ _
      have hz_pair : c0DualPairing f z = 3 / 4 := by
        have hy₀_ker : c0DualPairing f y₀.1 = 0 := y₀.2
        rw [map_sub, c0DualPairing_c0Basis, hy₀_ker, sub_zero, hf_apply]
        norm_num [f_fun]
      have hz_ge : 1 / 4 ≤ ‖z‖ := by
        have hle : |c0DualPairing f z| ≤ (∑' k : ℕ, |f k|) * ‖z‖ := by
          rw [c0DualPairing_apply]
          have hdom := (summable_abs_of_mem_l1 f).mul_right ‖z‖
          calc |∑' n : ℕ, f n * (z.1 : ℕ → ℝ) n|
              = ‖∑' n : ℕ, f n * (z.1 : ℕ → ℝ) n‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∑' n : ℕ, ‖f n * (z.1 : ℕ → ℝ) n‖ :=
                norm_tsum_le_tsum_norm (summable_mul_c0 f z).norm
            _ = ∑' n : ℕ, |f n * (z.1 : ℕ → ℝ) n| :=
                tsum_congr fun _ ↦ Real.norm_eq_abs _
            _ ≤ ∑' n : ℕ, |f n| * ‖z‖ :=
                (summable_mul_c0 f z).abs.tsum_le_tsum (fun n ↦ by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    (abs_c0Subspace_apply_le_norm z n) (abs_nonneg _)) hdom
            _ = (∑' n : ℕ, |f n|) * ‖z‖ := tsum_mul_right
        rw [hz_pair, hf_abs_tsum] at hle
        norm_num at hle
        change 3 / 4 ≤ 3 * ‖z‖ at hle
        linarith
      have hz_gt : 1 / 4 < ‖z‖ := by
        refine lt_of_le_of_ne hz_ge (fun heq ↦ ?_)
        obtain ⟨N, hN⟩ :=
          Metric.tendsto_atTop.mp (mem_c0Subspace_iff.mp z.2) (1 / 8) (by norm_num)
        have hN_lt : (z.1 : ℕ → ℝ) N < 1 / 4 := by
          have hd := hN N le_rfl
          rw [Real.dist_eq, sub_zero, abs_lt] at hd
          linarith
        have hsum_fz : Summable (fun n : ℕ ↦ f n * (z.1 : ℕ → ℝ) n) := summable_mul_c0 f z
        have hsum_c : Summable (fun n : ℕ ↦ f n * (1 / 4 : ℝ)) := hf_sum.mul_right (1 / 4)
        have hlt_tsum : (∑' n : ℕ, f n * (z.1 : ℕ → ℝ) n) < ∑' n : ℕ, f n * (1 / 4 : ℝ) :=
          hsum_fz.tsum_lt_tsum (i := N)
            (fun n ↦ mul_le_mul_of_nonneg_left
              (((le_abs_self _).trans (abs_c0Subspace_apply_le_norm z n)).trans heq.symm.le)
              (hf_pos n).le)
            (mul_lt_mul_of_pos_left hN_lt (hf_pos N)) hsum_c
        rw [← c0DualPairing_apply, hz_pair, tsum_mul_right] at hlt_tsum
        have hsum3 : (∑' n : ℕ, f n) = 3 := by simpa [hf_apply] using hf_tsum
        rw [hsum3] at hlt_tsum
        linarith
      let d : ℝ := ‖(y₀ : c0Subspace) - c0Basis 0‖
      have hd_gt : 1 / 4 < d := by dsimp only [d]; rwa [← hz_norm]
      have h_ratio_lt : (3 / 4 : ℝ) / d < ∑' n : ℕ, f_fun n := by
        rw [hf_tsum, div_lt_iff₀ (by linarith : 0 < d)]
        linarith
      obtain ⟨K, hK⟩ := ((tendsto_order.mp hf_sum.hasSum.tendsto_sum_nat).1
        ((3 / 4 : ℝ) / d) h_ratio_lt).exists
      let S_K : ℝ := ∑ k ∈ Finset.range K, f k
      have hS_K_eq : S_K = ∑ k ∈ Finset.range K, f_fun k := rfl
      have hS_K_gt : (3 / 4 : ℝ) / d < S_K := by simpa [hS_K_eq] using hK
      have hS_K_pos : 0 < S_K := lt_trans (div_pos (by norm_num) (by linarith)) hS_K_gt
      let c : ℝ := (3 / 4 : ℝ) / S_K
      have hc_pos : 0 < c := div_pos (by norm_num) hS_K_pos
      have hc_lt : c < d := by
        rw [div_lt_iff₀ hS_K_pos, mul_comm]
        exact (div_lt_iff₀ (by linarith : 0 < d)).mp hS_K_gt
      let u_K : c0Subspace := finSupC0 (fun _ ↦ 1) K
      let y_K_c0 : c0Subspace := c0Basis 0 - c • u_K
      have hy_K_mem : y_K_c0 ∈ Y := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul,
          c0DualPairing_c0Basis, c0DualPairing_finSupC0, hf_apply]
        simp only [f_fun, mul_one, zero_add, pow_one]
        change (3 / 4 : ℝ) - c * S_K = 0
        dsimp only [c]
        rw [div_mul_cancel₀ _ hS_K_pos.ne', sub_self]
      have hu_K_norm : ‖u_K‖ ≤ 1 := by
        refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
        change ‖((u_K.1 : ℕ → ℝ) n)‖ ≤ 1
        dsimp only [u_K]
        rw [finSupC0_apply, Real.norm_eq_abs]
        split_ifs <;> norm_num
      have hy_K_dist : ‖y_K_c0 - c0Basis 0‖ < d := by
        calc ‖y_K_c0 - c0Basis 0‖ = ‖-(c • u_K)‖ := by congr 1; dsimp only [y_K_c0]; abel
          _ = |c| * ‖u_K‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
          _ = c * ‖u_K‖ := by rw [abs_of_pos hc_pos]
          _ ≤ c * 1 := mul_le_mul_of_nonneg_left hu_K_norm hc_pos.le
          _ = c := mul_one _
          _ < d := hc_lt
      exact absurd (hmin ⟨y_K_c0, hy_K_mem⟩) (not_le_of_gt hy_K_dist)

end Theorem32

end Papers.arxiv_2311_15818
