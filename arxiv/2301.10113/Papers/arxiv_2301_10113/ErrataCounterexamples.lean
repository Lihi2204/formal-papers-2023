module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.RegularLattice
public import PaperLib.Probability.ExtremeValue.BreimanTail
public import PaperLib.Probability.ExtremeValue.GarchVolatility.Basic
public import PaperLib.Probability.ExtremeValue.GarchVolatility.ClusterFunctional
public import PaperLib.Probability.ExtremeValue.GarchVolatility.GeometricMixing
public import Papers.arxiv_2301_10113.ClusterGeometry
public import Papers.arxiv_2301_10113.LatticeGeometry

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Intended-Domain Counterexamples for Source Statement Discrepancies

Compiling intended-domain counterexamples for the six statement discrepancies in Mads Stehr and
Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*
(`arXiv:2301.10113v1`):
1. `counterexample_allCoordSeparated_adjacent_gridBoxes` (Section 2, L332);
2. `counterexample_movingAverage_extremalIndex_formula` (Section 3, Example 1 Continued, L652–655);
3. `counterexample_nonmonotone_scaledLatticeFinset_not_regular` (Section 4, L679–684);
4. `counterexample_clusterBoxGeometryLiteral_not_repaired` (Section 4, `ass:geometry2`, L773–778);
5. `garchWitness_satisfies_example2`, `counterexample_garch_exponent_discrepancy`, and
   `counterexample_garch_indicator_discrepancy` (Example 2, L509–526; Section 8, L1461–1462);
6. `counterexample_symmDiff_not_subset_neighborUnion` (Appendix A, L1553–1556).
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.MeasureTheory PaperLib.ProbabilityTheory
  ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2301_10113

/-! ### Shared Elementary Helpers -/

private lemma card_fin1_Icc_int (u v : ℤ) :
    (Finset.Icc (fun _ : Fin 1 ↦ u) (fun _ ↦ v)).card = (v + 1 - u).toNat := by
  rw [Pi.card_Icc, Finset.prod_const, Finset.card_fin, pow_one, Int.card_Icc]

private lemma jordan_fin1_unit (C : Set (Fin 1 → ℝ))
    (hlo : Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) ⊆ C)
    (hhi : C ⊆ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)) :
    Bornology.IsBounded C ∧ (interior C).Nonempty ∧ volume (frontier C) = 0 ∧
      volume.real C = 1 := by
  have hopen : Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) ⊆ interior C :=
    interior_maximal hlo (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have hvol : volume C = 1 := le_antisymm
    ((measure_mono hhi).trans_eq (by rw [volume_pi_pi]; simp [Real.volume_Icc]))
    ((measure_mono hlo).trans' (by rw [volume_pi_pi]; simp [Real.volume_Ioo]))
  refine ⟨(Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx ↦ Metric.mem_closedBall.mpr
      ((dist_pi_le_iff zero_le_one).mpr fun i ↦ by
        have hxi := hhi hx i (mem_univ i)
        rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg hxi.1]; exact hxi.2)⟩,
    ⟨fun _ ↦ 1 / 2, hopen fun _ _ ↦ by norm_num⟩, ?_,
    by rw [Measure.real, hvol, ENNReal.toReal_one]⟩
  have hcl := closure_minimal hhi (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  refine measure_mono_null (t := {(fun _ : Fin 1 ↦ (0 : ℝ)), (fun _ ↦ 1)}) (fun x hx ↦ ?_)
    ((Set.toFinite _).measure_zero volume)
  have hx0 := hcl hx.1 0 (mem_univ 0)
  have hnot : ¬ (0 < x 0 ∧ x 0 < 1) := fun h ↦ hx.2 (hopen fun i _ ↦ by rw [Fin.eq_zero i]; exact h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_or_lt_of_le hx0.1 with h0 | h0
  · left; ext i; rw [Fin.eq_zero i, ← h0]
  · right; ext i; rw [Fin.eq_zero i]; linarith [hx0.2, not_and.mp hnot h0]

private lemma tendsto_natCast_div_half (f : ℕ → ℕ) (a b : ℕ)
    (hlo : ∀ᶠ k : ℕ in atTop, k ≤ 2 * f k + a) (hhi : ∀ᶠ k : ℕ in atTop, 2 * f k ≤ k + b) :
    Tendsto (fun k : ℕ ↦ (f k : ℝ≥0∞) / ENNReal.ofReal ((1 / 2 : ℝ) * (k : ℝ))) atTop (𝓝 1) := by
  have hdiv (c : ℝ) : Tendsto (fun k : ℕ ↦ c / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hreal : Tendsto (fun k : ℕ ↦ (f k : ℝ) / ((1 / 2 : ℝ) * (k : ℝ))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv a))
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hdiv b)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hlo] with k hk hkl
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have : (k : ℝ) ≤ 2 * (f k : ℝ) + (a : ℝ) := by exact_mod_cast hkl
      rw [le_div_iff₀ (by positivity)]; field_simp [hkpos.ne']; linarith
    · filter_upwards [eventually_ge_atTop 1, hhi] with k hk hkh
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have : 2 * (f k : ℝ) ≤ (k : ℝ) + (b : ℝ) := by exact_mod_cast hkh
      rw [div_le_iff₀ (by positivity)]; field_simp [hkpos.ne']; linarith
  exact (ENNReal.ofReal_one ▸ ENNReal.tendsto_ofReal hreal).congr'
    ((eventually_ge_atTop 1).mono fun k hk ↦ by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast])

/-! ### 1. Section 2: Coordinatewise vs. All-Coordinate `h`-Separation -/

/-- Statement discrepancy (Section 2, `h`-separation): in dimension `d = 2`, for every `t ≥ 3`,
shift `x : Fin 2 → ℝ`, and `γ = (1, 1)`, the adjacent shrunk grid boxes
`shrunkGridBox (fun _ ↦ t) x (fun _ ↦ 1) ![0, 0]` and `![1, 0]` are nonempty and
coordinate-separated (`AreCoordSeparated`), yet fail literal `AreAllCoordSeparated`. -/
theorem counterexample_allCoordSeparated_adjacent_gridBoxes {t : ℕ} (ht : 3 ≤ t) (x : Fin 2 → ℝ) :
    let tVec : Fin 2 → ℕ := fun _ ↦ t
    let γ : Fin 2 → ℝ := fun _ ↦ 1
    let H₁ : Finset (Fin 2 → ℤ) := shrunkGridBox tVec x γ ![0, 0]
    let H₂ : Finset (Fin 2 → ℤ) := shrunkGridBox tVec x γ ![1, 0]
    H₁.Nonempty ∧ H₂.Nonempty ∧
      AreCoordSeparated γ (H₁ : Set (Fin 2 → ℤ)) (H₂ : Set (Fin 2 → ℤ)) ∧
      ¬ AreAllCoordSeparated γ (H₁ : Set (Fin 2 → ℤ)) (H₂ : Set (Fin 2 → ℤ)) := by
  intro tVec γ H₁ H₂
  let u₁ : Fin 2 → ℤ := ![⌈x 0⌉, ⌈x 1⌉]; let u₂ : Fin 2 → ℤ := ![⌈x 0⌉ + (t : ℤ), ⌈x 1⌉]
  have hu₁ : u₁ ∈ H₁ := mem_shrunkGridBox_iff.mpr fun l ↦ by
    fin_cases l <;> simp [tVec, γ, u₁, Int.ceil_one] <;> omega
  have hu₂ : u₂ ∈ H₂ := mem_shrunkGridBox_iff.mpr fun l ↦ by
    fin_cases l <;> simp [tVec, γ, u₂, Int.ceil_one] <;> omega
  have hne : (![0, 0] : Fin 2 → ℤ) ≠ ![1, 0] := fun h ↦ by have := congrFun h 0; simp at this
  refine ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, areCoordSeparated_shrunkGridBox tVec x γ hne, fun hall ↦ ?_⟩
  have h1 := areAllCoordSeparated_iff.mp hall u₁ hu₁ u₂ hu₂ 1
  simp [γ, u₁, u₂] at h1; linarith

/-! ### 2. Section 3 (Example 1 Continued): Moving-Average Extremal Index Formula -/

private lemma pareto11_real_Iic {r : ℝ} (hr : 1 ≤ r) :
    (paretoMeasure (1 : ℝ) 1).real (Set.Iic r) = 1 - r⁻¹ := by
  have : IsProbabilityMeasure (paretoMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  rw [← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one,
    ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hr h).elim, Real.rpow_one, one_div]

private lemma isErgodicAddAction_dirac_const (c : ℝ) :
    IsMeasurePreservingAddAction (fieldShift 1) (Measure.dirac (fun _ : Fin 1 → ℤ ↦ c)) ∧
      IsErgodicAddAction (fieldShift 1) (Measure.dirac (fun _ : Fin 1 → ℤ ↦ c)) := by
  let c₀ : (Fin 1 → ℤ) → ℝ := fun _ ↦ c
  refine ⟨(isMeasurePreservingAddAction_fieldShift_iff _).mpr fun v ↦
    ⟨measurable_fieldShift 1 v, by rw [Measure.map_dirac' (measurable_fieldShift 1 v) c₀]; rfl⟩,
    (isErgodicAddAction_fieldShift_iff_strict _).mpr fun s hs ↦ ?_⟩
  by_cases hmem : c₀ ∈ s
  · right; rw [Measure.dirac_apply' _ hs.1, Set.indicator_of_mem hmem]; rfl
  · left; rw [Measure.dirac_apply' _ hs.1, Set.indicator_of_notMem hmem]

/-- Statement discrepancy (Section 3, Example 1 Continued): for `d = 1`, `α = 1`, `p_ξ = 1`,
`ψ = δ₀`, i.i.d. `ξ_v ~ paretoMeasure 1 1` (`Z_v = ξ_v`), constant ergodic `Y_v ≡ 2`, and
`D_n = [-n, n] ∩ ℤ`, `a_n = |D_n|`, the Breiman tail ratio converges to `2`, the maxima satisfy
`P(∀ v ∈ D_n, Y_v Z_v ≤ a_n x) → exp(-x⁻¹ · (2 · 1))` (true `θ = 1`), whereas the printed formula
omitting the Breiman denominator evaluates to `2 ≠ 1`. -/
theorem counterexample_movingAverage_extremalIndex_formula :
    let μ : Measure ℝ := paretoMeasure (1 : ℝ) 1
    let P : Measure ((Fin 1 → ℤ) → ℝ) := Measure.infinitePi fun _ : Fin 1 → ℤ ↦ μ
    let ξ : (Fin 1 → ℤ) → ((Fin 1 → ℤ) → ℝ) → ℝ := fun v ω ↦ ω v
    let ψ : (Fin 1 → ℤ) → ℝ := fun u ↦ if u = 0 then 1 else 0
    let Z : (Fin 1 → ℤ) → ((Fin 1 → ℤ) → ℝ) → ℝ := fun v ω ↦ ∑' u, ψ u * ξ (v - u) ω
    let Y : (Fin 1 → ℤ) → ((Fin 1 → ℤ) → ℝ) → ℝ := fun _ _ ↦ 2
    let D : ℕ → Finset (Fin 1 → ℤ) := fun n ↦ symmBox 1 n
    let a : ℕ → ℝ := fun n ↦ ((D n).card : ℝ)
    let normPsi : ℝ := ∑' u : Fin 1 → ℤ, |ψ u| ^ (1 : ℝ)
    let p : ℝ := (∑' u : Fin 1 → ℤ,
      ((1 : ℝ) * (max (ψ u) 0) ^ (1 : ℝ) + (1 - 1) * (max (-ψ u) 0) ^ (1 : ℝ))) / normPsi
    let breimanFactor : ℝ := (∫ ω, (max (Y 0 ω) 0) ^ (1 : ℝ) ∂P) +
      ((1 - p) / p) * (∫ ω, (max (-Y 0 ω) 0) ^ (1 : ℝ) ∂P)
    let printedTheta : ℝ := (∫ ω, max (⨆ v : Fin 1 → ℤ,
      ((1 : ℝ) * (max (Y v ω * ψ v) 0) ^ (1 : ℝ) +
        (1 - 1) * (max (-(Y v ω * ψ v)) 0) ^ (1 : ℝ))) 0 ∂P) / (p * normPsi)
    IsProbabilityMeasure P ∧ iIndepFun ξ P ∧ (∀ u w, IdentDistrib (ξ u) (ξ w) P P) ∧
      Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z 0 ω}) (-1) ∧
      Tendsto (fun x : ℝ ↦ P.real {ω | Z 0 ω < -x} / P.real {ω | x < Z 0 ω})
        atTop (𝓝 ((1 - 1) / (1 : ℝ))) ∧
      IsMDependentField P Z 0 ∧
      IsMeasurePreservingAddAction (fieldShift 1) (P.map fun ω v ↦ Y v ω) ∧
      IsErgodicAddAction (fieldShift 1) (P.map fun ω v ↦ Y v ω) ∧
      IndepFun (fun ω v ↦ Y v ω) (fun ω v ↦ Z v ω) P ∧
      Integrable (fun ω ↦ |Y 0 ω| ^ (2 : ℝ)) P ∧ IsRegularLatticeSeq D ∧
      Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1) ∧
      breimanFactor = 2 ∧
      Tendsto (fun x : ℝ ↦ P.real {ω | x < Y 0 ω * Z 0 ω} / P.real {ω | x < Z 0 ω})
        atTop (𝓝 breimanFactor) ∧
      (∀ x > 0, Tendsto (fun n ↦ P.real {ω | ∀ v ∈ D n, Y v ω * Z v ω ≤ a n * x})
        atTop (𝓝 (Real.exp (-(x ^ (-(1 : ℝ))) * (breimanFactor * 1))))) ∧
      normPsi = 1 ∧ p = 1 ∧ printedTheta = 2 ∧ printedTheta ≠ 1 ∧ 1 < printedTheta := by
  intro μ P ξ ψ Z Y D a normPsi p breimanFactor printedTheta
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hZ_eq : ∀ v ω, Z v ω = ω v := fun v ω ↦ by
    dsimp only [Z, ψ, ξ]; rw [tsum_eq_single (0 : Fin 1 → ℤ) (fun u hu ↦ by simp [hu])]; simp
  have hξ_ind : iIndepFun ξ P :=
    iIndepFun_infinitePi (P := fun _ : Fin 1 → ℤ ↦ μ) (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hmap (v : Fin 1 → ℤ) : P.map (ξ v) = μ :=
    Measure.infinitePi_map_eval (fun _ : Fin 1 → ℤ ↦ μ) v
  have htail_eq (x : ℝ) : P.real {ω | x < Z 0 ω} = μ.real {z : ℝ | x < z} := by
    rw [measureReal_def, measureReal_def,
      show {ω | x < Z 0 ω} = (ξ 0) ⁻¹' Set.Ioi x by ext ω; simp [hZ_eq, ξ],
      ← Measure.map_apply (measurable_pi_apply (0 : Fin 1 → ℤ)) measurableSet_Ioi, hmap 0]; rfl
  have hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z 0 ω}) (-1) := by
    simpa only [htail_eq] using isRegularlyVarying_tail_paretoMeasure zero_lt_one zero_lt_one
  have hZ0_ge1 : ∀ᵐ ω ∂P, (1 : ℝ) ≤ Z 0 ω := by
    rw [ae_iff, show {ω | ¬ (1 : ℝ) ≤ Z 0 ω} = (ξ 0) ⁻¹' (Set.Ici 1)ᶜ by ext ω; simp [hZ_eq, ξ],
      ← Measure.map_apply (measurable_pi_apply (0 : Fin 1 → ℤ)) measurableSet_Ici.compl, hmap 0]
    exact ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici (1 : ℝ) 1)
  have hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z 0 ω < -x} / P.real {ω | x < Z 0 ω})
      atTop (𝓝 ((1 - 1) / (1 : ℝ))) := by
    rw [sub_self, zero_div]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hnull : P {ω | Z 0 ω < -x} = 0 :=
      measure_mono_null (fun ω hω ↦ by simp only [Set.mem_ofPred_eq, not_le] at hω ⊢; linarith)
        (ae_iff.mp hZ0_ge1)
    dsimp only; rw [measureReal_def, hnull, ENNReal.toReal_zero, zero_div]
  have hmdep : IsMDependentField P Z 0 := isMDependentField_iff.mpr fun A B hsep ↦ by
    have heq_f (S : Set (Fin 1 → ℤ)) :
        fieldSigma Z S = ⨆ v ∈ S, MeasurableSpace.comap (ξ v) inferInstance := by
      rw [fieldSigma_def]; exact iSup_congr fun v ↦ iSup_congr fun _ ↦
        congrArg (fun f ↦ MeasurableSpace.comap f inferInstance) (funext (hZ_eq v))
    rw [heq_f A, heq_f B]
    exact indep_iSup_of_disjoint (fun v ↦ (measurable_pi_apply v).comap_le) hξ_ind
      (hsep.disjoint fun _ ↦ by norm_num)
  have hY_map : (P.map fun ω v ↦ Y v ω) = Measure.dirac (fun _ : Fin 1 → ℤ ↦ (2 : ℝ)) := by simp [Y]
  have hY_erg := isErgodicAddAction_dirac_const 2
  have hD_card (n : ℕ) : (D n).card = 2 * n + 1 := by
    dsimp only [D]; rw [symmBox_def, card_fin1_Icc_int]; omega
  have hD_reg : IsRegularLatticeSeq D := isRegularLatticeSeq_iff.mpr
    ⟨fun n _ ↦ -(n : ℤ), fun n _ ↦ (n : ℤ), 1, zero_lt_one, fun _ _ ↦ by dsimp; omega,
      fun _ _ hmn _ hz ↦ Finset.mem_Icc.mpr ⟨fun i ↦ by linarith [(Finset.mem_Icc.mp hz).1 i],
        fun i ↦ by linarith [(Finset.mem_Icc.mp hz).2 i]⟩,
      fun _ ↦ Subset.rfl, fun _ ↦ by simp [D, symmBox_def], by
        ext z; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, Pi.le_def,
          Fin.forall_fin_one, Set.mem_univ, iff_true]
        exact ⟨(z 0).natAbs, neg_le.mp (Int.le_natAbs.trans_eq (by simp)), Int.le_natAbs⟩⟩
  have hnormPsi : normPsi = 1 := by
    dsimp only [normPsi, ψ]; rw [tsum_eq_single (0 : Fin 1 → ℤ) (fun u hu ↦ by simp [hu])]; simp
  have hp_eq : p = 1 := by
    dsimp only [p]; rw [hnormPsi, div_one,
      tsum_eq_single (0 : Fin 1 → ℤ) (fun u hu ↦ by simp [ψ, hu])]; simp [ψ]
  have hbrei_val : breimanFactor = 2 := by
    dsimp only [breimanFactor, Y]; rw [hp_eq]; simp [Measure.real]
  have hbrei_lim :
      Tendsto (fun x : ℝ ↦ P.real {ω | x < Y 0 ω * Z 0 ω} / P.real {ω | x < Z 0 ω})
        atTop (𝓝 breimanFactor) := by
    simpa [hbrei_val, Y, Measure.real] using
      breiman_mul_tail_div_of_nonneg (indepFun_const_left (2 : ℝ) (Z 0)) aemeasurable_const
        (by rw [show Z 0 = ξ 0 from funext (hZ_eq 0)]
            exact (measurable_pi_apply (0 : Fin 1 → ℤ)).aemeasurable)
        (ae_of_all P fun _ ↦ by norm_num) (hZ0_ge1.mono fun _ h ↦ zero_le_one.trans h)
        zero_lt_one one_lt_two (integrable_const _) hrv
  have hmax_lim : ∀ x > 0, Tendsto (fun n ↦ P.real {ω | ∀ v ∈ D n, Y v ω * Z v ω ≤ a n * x})
        atTop (𝓝 (Real.exp (-(x ^ (-(1 : ℝ))) * (breimanFactor * 1)))) := fun x hx ↦ by
    have hlim_exp : Tendsto (fun n : ℕ ↦ (1 + (-2 * x⁻¹) / ((D n).card : ℝ)) ^ (D n).card)
        atTop (𝓝 (Real.exp (-2 * x⁻¹))) := (Real.tendsto_one_add_div_pow_exp (-2 * x⁻¹)).comp
      (tendsto_atTop_mono (fun n ↦ by dsimp only [id]; rw [hD_card n]; omega) tendsto_id)
    rw [hbrei_val, Real.rpow_neg_one, show -(x⁻¹) * (2 * 1) = -2 * x⁻¹ by ring]
    refine hlim_exp.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hge1 : 1 ≤ a n * x / 2 := by
      have hcard_ge : (2 : ℝ) * (N : ℝ) + 1 ≤ a n := by
        dsimp [a]; rw [hD_card n]; push_cast
        linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      rw [le_div_iff₀ two_pos]; nlinarith [(div_lt_iff₀ hx).mp hN]
    have hset : {ω : (Fin 1 → ℤ) → ℝ | ∀ v ∈ D n, Y v ω * Z v ω ≤ a n * x} =
        Set.pi (D n : Set (Fin 1 → ℤ)) (fun _ ↦ Set.Iic (a n * x / 2)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Set.mem_Iic, Y, hZ_eq]
      exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset, measureReal_def,
      Measure.infinitePi_pi (μ := fun _ ↦ μ) (s := D n) (t := fun _ ↦ Set.Iic (a n * x / 2))
        (fun _ _ ↦ measurableSet_Iic), ENNReal.toReal_prod, Finset.prod_const,
      show (μ (Set.Iic (a n * x / 2))).toReal = μ.real (Set.Iic (a n * x / 2)) from rfl,
      pareto11_real_Iic hge1]
    congr 1; dsimp [a]; field_simp [hx.ne']; ring
  have hprinted : printedTheta = 2 := by
    dsimp only [printedTheta]; rw [hp_eq, hnormPsi, mul_one, div_one]
    have hsup (ω : (Fin 1 → ℤ) → ℝ) : (⨆ v : Fin 1 → ℤ, ((1 : ℝ) * (max (Y v ω * ψ v) 0) ^ (1 : ℝ)
        + (1 - 1) * (max (-(Y v ω * ψ v)) 0) ^ (1 : ℝ))) = 2 := by
      let f : (Fin 1 → ℤ) → ℝ := fun v ↦ if v = 0 then (2 : ℝ) else 0
      have hf : (fun v : Fin 1 → ℤ ↦ ((1 : ℝ) * (max (Y v ω * ψ v) 0) ^ (1 : ℝ) +
          (1 - 1) * (max (-(Y v ω * ψ v)) 0) ^ (1 : ℝ))) = f :=
        funext fun v ↦ by by_cases hv : v = 0 <;> simp [f, hv, Y, ψ]
      have hle (v : Fin 1 → ℤ) : f v ≤ 2 := by dsimp [f]; split_ifs <;> norm_num
      rw [hf]; exact le_antisymm (ciSup_le hle)
        (by simpa [f] using le_ciSup (f := f) ⟨2, by rintro _ ⟨v, rfl⟩; exact hle v⟩ 0)
    simp_rw [hsup]; simp [Measure.real]
  exact ⟨inferInstance, hξ_ind, fun u w ↦ ⟨(measurable_pi_apply u).aemeasurable,
    (measurable_pi_apply w).aemeasurable, by rw [hmap u, hmap w]⟩, hrv, hbal, hmdep,
    hY_map ▸ hY_erg.1, hY_map ▸ hY_erg.2, by dsimp only [Y]; exact indepFun_const_left _ _,
    by dsimp only [Y]; exact integrable_const _, hD_reg, tendsto_const_nhds.congr fun n ↦ by
      have hge1 : (1 : ℝ) ≤ a n := by dsimp [a]; rw [hD_card n]; push_cast; linarith
      rw [htail_eq, show {z : ℝ | a n < z} = (Set.Iic (a n))ᶜ by ext z; simp,
        probReal_compl_eq_one_sub measurableSet_Iic, pareto11_real_Iic hge1, sub_sub_cancel]
      exact (mul_inv_cancel₀ (zero_lt_one.trans_le hge1).ne').symm,
    hbrei_val, hbrei_lim, hmax_lim, hnormPsi, hp_eq, hprinted, by linarith, by linarith⟩

/-! ### 3. Section 4: Non-Monotone Scaling Sequence Failing `IsRegularLatticeSeq` -/

/-- Statement discrepancy (Section 4, scaled Jordan-measurable lattice sets): in dimension `d = 1`,
for `C = [0, 1]`, the oscillating sequence `c_n = n + 1` (even `n`) and `(n + 1)^2` (odd `n`)
satisfies `c_n → ∞` and `k_n = √(c_n)` satisfies `k_n → ∞`, `k_n = o(c_n)`, yet `D_n = c_n C ∩ ℤ`
fails `IsRegularLatticeSeq`. -/
theorem counterexample_nonmonotone_scaledLatticeFinset_not_regular :
    let C : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let c : ℕ → Fin 1 → ℝ := fun n _ ↦ if Even n then (n + 1 : ℝ) else ((n + 1 : ℝ) ^ 2)
    let k : ℕ → Fin 1 → ℝ := fun n l ↦ Real.sqrt (c n l)
    let D : ℕ → Finset (Fin 1 → ℤ) := fun n ↦ scaledLatticeFinset (c n) C
    Bornology.IsBounded C ∧ (interior C).Nonempty ∧ volume (frontier C) = 0 ∧ volume.real C = 1 ∧
      (∀ n l, 0 < c n l) ∧ TendstoCoordAtTop c ∧ (∀ n l, 0 < k n l) ∧
      TendstoCoordAtTop k ∧ IsLittleOCoord k c ∧ ¬ IsRegularLatticeSeq D := by
  intro C c k D
  obtain ⟨hCb, hCint, hCfr, hCvol⟩ := jordan_fin1_unit C
    (fun x hx ↦ ⟨(hx 0 (mem_univ 0)).1.le, (hx 0 (mem_univ 0)).2.le⟩)
    (fun x hx i _ ↦ by rw [Fin.eq_zero i]; exact hx)
  have hc_ge (n : ℕ) (l : Fin 1) : (n + 1 : ℝ) ≤ c n l := by
    dsimp only [c]; split_ifs <;> [exact le_rfl; nlinarith [Nat.cast_nonneg (α := ℝ) n]]
  have hc_pos (n : ℕ) (l : Fin 1) : 0 < c n l := lt_of_lt_of_le (by positivity) (hc_ge n l)
  have hc_top : TendstoCoordAtTop c := tendstoCoordAtTop_iff.mpr fun l ↦
    tendsto_atTop_mono (fun n ↦ hc_ge n l)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hk_pos (n : ℕ) (l : Fin 1) : 0 < k n l := Real.sqrt_pos.mpr (hc_pos n l)
  have hk_top : TendstoCoordAtTop k := tendstoCoordAtTop_iff.mpr fun l ↦
    tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendstoCoordAtTop_iff.mp hc_top l) (max M 0 ^ 2)
      exact ⟨N, fun n hn ↦ (le_max_left M 0).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
  have hk_o : IsLittleOCoord k c := isLittleOCoord_iff.mpr fun l ↦
    (tendsto_inv_atTop_zero.comp (tendstoCoordAtTop_iff.mp hk_top l)).congr fun n ↦ by
      dsimp only [Function.comp_apply, k]
      rw [eq_div_iff (hc_pos n l).ne', inv_mul_eq_div, div_eq_iff (hk_pos n l).ne',
        Real.mul_self_sqrt (hc_pos n l).le]
  refine ⟨hCb, hCint, hCfr, hCvol, hc_pos, hc_top, hk_pos, hk_top, hk_o, fun hreg ↦ ?_⟩
  rcases isRegularLatticeSeq_iff.mp hreg with ⟨a, b, K, hK_pos, _, hmono, hsub, hbound, _⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max K 1)
  have hmK : K < (m : ℝ) := (le_max_left K 1).trans_lt hm
  have hm1 : (1 : ℝ) < (m : ℝ) := (le_max_right K 1).trans_lt hm
  let n₁ : ℕ := 2 * m + 1; let n₂ : ℕ := 2 * m + 2
  have hc1 : c n₁ 0 = ((2 * m + 2 : ℕ) : ℝ) ^ 2 := by dsimp only [c, n₁]; simp; ring
  have hc2 : c n₂ 0 = (2 * m + 3 : ℝ) := by
    dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨m + 1, by omega⟩).elim]
    dsimp only [n₂]; push_cast; ring
  have hD1_ge : (2 * m + 2) ^ 2 + 1 ≤ (D n₁).card := by
    let f : ℕ → Fin 1 → ℤ := fun j _ ↦ (j : ℤ)
    refine (Finset.card_le_card (s := (Finset.range ((2 * m + 2) ^ 2 + 1)).image f)
      fun z hz ↦ ?_).trans' (by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj (congrFun h 0)),
          Finset.card_range])
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩; rw [Finset.mem_range] at hj
    refine (mem_scaledLatticeFinset_iff_of_ne_zero (fun l ↦ (hc_pos n₁ l).ne') hCb).mpr
      ⟨div_nonneg (by positivity) (hc_pos n₁ 0).le, (div_le_one (hc_pos n₁ 0)).mpr ?_⟩
    dsimp only [f]; rw [hc1]; exact_mod_cast (by omega : j ≤ (2 * m + 2) ^ 2)
  have hD2_le : (D n₂).card ≤ 2 * m + 4 := by
    refine (Finset.card_le_card
      (t := Finset.Icc (fun _ : Fin 1 ↦ (0 : ℤ)) (fun _ ↦ (2 * m + 3 : ℤ))) fun z hz ↦ ?_)
      |>.trans_eq (by rw [card_fin1_Icc_int]; omega)
    have hzC := (mem_scaledLatticeFinset_iff_of_ne_zero (fun l ↦ (hc_pos n₂ l).ne') hCb).mp hz
    rw [Finset.mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_one, Fin.forall_fin_one]
    exact ⟨by exact_mod_cast ((div_nonneg_iff.mp hzC.1).resolve_right
        fun h ↦ by linarith [hc_pos n₂ 0, h.2]).1,
      by exact_mod_cast (by linarith [(div_le_one (hc_pos n₂ 0)).mp hzC.2, hc2] :
        (z 0 : ℝ) ≤ (2 * m + 3 : ℝ))⟩
  have h1 : (((2 * m + 2) ^ 2 + 1 : ℕ) : ℝ) ≤ ((Finset.Icc (a n₂) (b n₂)).card : ℝ) :=
    Nat.cast_le.mpr (hD1_ge.trans (Finset.card_le_card ((hsub n₁).trans (hmono (by omega)))))
  have h3 : K * ((D n₂).card : ℝ) ≤ K * (2 * m + 4 : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hD2_le) hK_pos.le
  push_cast at h1; nlinarith [hbound n₂]

/-! ### 4. Section 4 (`ass:geometry2`): Swapped `limsup` and `liminf` in Cluster Box Geometry -/

/-- Statement discrepancy (Section 4, Assumption 3 `\label{ass:geometry2}`): in dimension `d = 1`
with `C = (0, 1]`, `c_n = n + 1`, and `D_n = c_n C ∩ ℤ = {1, ..., n + 1}`, the subsets `B_n ⊆ D_n`
alternating between `{v ∈ D_n : 2 v ≤ n + 1}` (even `n`) and `{v ∈ D_n : Even v}` (odd `n`)
satisfy `|B_n| / |D_n| → 1 / 2` and literal `IsClusterBoxGeometryLiteral c D B (1 / 2)`, yet fail
the repaired `IsClusterBoxGeometry c D B (1 / 2)`. -/
theorem counterexample_clusterBoxGeometryLiteral_not_repaired :
    let C : Set (Fin 1 → ℝ) := {x | 0 < x 0 ∧ x 0 ≤ 1}
    let c : ℕ → Fin 1 → ℝ := fun n _ ↦ (n + 1 : ℝ)
    let D : ℕ → Finset (Fin 1 → ℤ) := fun n ↦ scaledLatticeFinset (c n) C
    let B : ℕ → Finset (Fin 1 → ℤ) := fun n ↦
      if Even n then (D n).filter fun v ↦ 2 * v 0 ≤ (n + 1 : ℤ)
      else (D n).filter fun v ↦ Even (v 0)
    Bornology.IsBounded C ∧ (interior C).Nonempty ∧ volume (frontier C) = 0 ∧ volume.real C = 1 ∧
      TendstoCoordAtTop c ∧ (∀ n, B n ⊆ D n) ∧
      Tendsto (fun n ↦ ((B n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 (1 / 2)) ∧
      IsClusterBoxGeometryLiteral c D B (1 / 2) ∧ ¬ IsClusterBoxGeometry c D B (1 / 2) := by
  intro C c D B
  obtain ⟨hCb, hCint, hCfr, hCvol⟩ := jordan_fin1_unit C
    (fun x hx ↦ ⟨(hx 0 (mem_univ 0)).1, (hx 0 (mem_univ 0)).2.le⟩)
    (fun x hx i _ ↦ by rw [Fin.eq_zero i]; exact ⟨hx.1.le, hx.2⟩)
  have hc_top : TendstoCoordAtTop c := tendstoCoordAtTop_iff.mpr fun _ ↦
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hD_eq (n : ℕ) : D n = Finset.Icc (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ ↦ (n + 1 : ℤ)) := by
    ext v; have hc_pos : (0 : ℝ) < c n 0 := by dsimp [c]; positivity
    rw [mem_scaledLatticeFinset_iff_of_ne_zero (fun l ↦ by rw [Fin.eq_zero l]; exact hc_pos.ne')
      hCb, Finset.mem_Icc, Pi.le_def, Pi.le_def]
    simp only [C, Set.mem_ofPred_eq, div_pos_iff_of_pos_right hc_pos, div_le_one hc_pos,
      Fin.forall_fin_one]; dsimp only [c]
    exact and_congr
      ⟨fun h ↦ by have hv : (0 : ℤ) < v 0 := (by exact_mod_cast h); omega,
        fun h ↦ by exact_mod_cast (by omega : (0 : ℤ) < v 0)⟩
      ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hD_card (n : ℕ) : (D n).card = n + 1 := by rw [hD_eq n, card_fin1_Icc_int]; omega
  have hB_sub (n : ℕ) : B n ⊆ D n := by dsimp only [B]; split_ifs <;> exact Finset.filter_subset _ _
  have hB_card (n : ℕ) : (B n).card = if Even n then n / 2 else (n + 1) / 2 := by
    by_cases he : Even n <;> dsimp only [B] <;> simp only [he, ↓reduceIte]
    · have heq : (D n).filter (fun v ↦ 2 * v 0 ≤ (n + 1 : ℤ)) =
          Finset.Icc (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ ↦ ((n / 2 : ℕ) : ℤ)) := by
        ext v; simp only [Finset.mem_filter, hD_eq n, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_one]
        rcases he with ⟨r, rfl⟩; omega
      rw [heq, card_fin1_Icc_int]; omega
    · let f : ℕ → Fin 1 → ℤ := fun j _ ↦ 2 * ((j + 1 : ℕ) : ℤ)
      have heq : (D n).filter (fun v ↦ Even (v 0)) = (Finset.range ((n + 1) / 2)).image f := by
        ext v; simp only [Finset.mem_filter, hD_eq n, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_one,
          Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨r, hr⟩⟩ ↦ ⟨(r - 1).toNat, by omega,
            funext fun i ↦ by rw [Fin.eq_zero i]; dsimp [f]; omega⟩,
          fun ⟨j, hj, h⟩ ↦ h ▸ ⟨⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
            ⟨(j + 1 : ℤ), by dsimp [f]; ring⟩⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by
        have := congrFun h 0; dsimp [f] at this; omega), Finset.card_range]
  have hB_lim : Tendsto (fun n ↦ ((B n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hlo : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have hbd (n : ℕ) : (n : ℝ) - 1 ≤ 2 * ((B n).card : ℝ) ∧
        2 * ((B n).card : ℝ) ≤ (n : ℝ) + 1 := by
      rw [hB_card n]; split_ifs with he
      · rcases he with ⟨r, rfl⟩; rw [show (r + r) / 2 = r by omega]; push_cast; constructor <;>
          linarith
      · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp he
        rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega]; push_cast; constructor <;> linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_) fun n ↦ ?_
    · rw [hD_card n]; have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Nat.cast_add, Nat.cast_one, sub_div' hp.ne', div_le_div_iff_of_pos_right hp]
      linarith [(hbd n).1]
    · rw [hD_card n, Nat.cast_add, Nat.cast_one, div_le_iff₀ (by positivity)]
      linarith [(hbd n).2]
  have hs_eq (k n : ℕ) : clusterSideLength (c n) k 0 = (n + 1 : ℝ) / (k : ℝ) := by
    simp [clusterSideLength_def, c]
  have hs2 (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n + 1) : 2 ≤ clusterSideLength (c n) k 0 := by
    rw [hs_eq, le_div_iff₀ (Nat.cast_pos.mpr hk)]; exact_mod_cast hn
  have hpair (k n : ℕ) (z : Fin 1 → ℤ) (h2 : 2 ≤ clusterSideLength (c n) k 0) :
      let m : ℤ := ⌈clusterSideLength (c n) k 0 * (z 0 : ℝ)⌉
      (fun _ : Fin 1 ↦ m) ∈ clusterBox (c n) k z ∧
        (fun _ : Fin 1 ↦ m + 1) ∈ clusterBox (c n) k z := by
    intro m; have hlt := Int.ceil_lt_add_one (clusterSideLength (c n) k 0 * (z 0 : ℝ))
    exact ⟨mem_clusterBox_iff.mpr fun l ↦ by rw [Fin.eq_zero l]; exact ⟨Int.le_ceil _, by linarith⟩,
      mem_clusterBox_iff.mpr fun l ↦ by
        rw [Fin.eq_zero l]; push_cast; exact ⟨(Int.le_ceil _).trans (by linarith), by linarith⟩⟩
  have hinner_odd_empty (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n + 1) (ho : ¬ Even n) :
      clusterInnerBoxes (c n) k (B n) = ∅ := by
    have h2 := hs2 k n hk hn
    refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
    have hsub := (mem_clusterInnerBoxes_iff fun l ↦ by rw [Fin.eq_zero l]; linarith).mp hz
    obtain ⟨hm1, hm2⟩ := hpair k n z h2
    have he1 := hsub hm1; have he2 := hsub hm2
    dsimp only [B] at he1 he2; simp only [ho, ↓reduceIte, Finset.mem_filter] at he1 he2
    rcases he1.2 with ⟨a, ha⟩; rcases he2.2 with ⟨b, hb⟩; omega
  have hinner_even_lo (k n : ℕ) (hk : 4 ≤ k) (hn : 2 * k ≤ n + 1) (he : Even n) :
      k / 2 - 1 ≤ (clusterInnerBoxes (c n) k (B n)).card := by
    have h2 := hs2 k n (by omega) hn
    refine (Finset.card_le_card
      (s := Finset.Icc (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ ↦ ((k / 2 - 1 : ℕ) : ℤ))) fun z hz ↦ ?_)
      |>.trans' (by rw [card_fin1_Icc_int]; omega)
    rw [Finset.mem_Icc, Pi.le_def, Pi.le_def] at hz
    refine (mem_clusterInnerBoxes_iff fun l ↦ by rw [Fin.eq_zero l]; linarith).mpr fun u hu ↦ ?_
    have hu0 := mem_clusterBox_iff.mp hu 0; rw [hs_eq] at hu0
    have hu1 : (1 : ℤ) ≤ u 0 := by
      have : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast hz.1 0
      exact_mod_cast (by nlinarith [hs_eq k n] : (1 : ℝ) ≤ (u 0 : ℝ))
    have h2u : 2 * u 0 ≤ (n + 1 : ℤ) := by
      have hzk : 2 * ((z 0 : ℝ) + 1) ≤ (k : ℝ) := by
        have := hz.2 0; exact_mod_cast (by omega : 2 * (z 0 + 1) ≤ (k : ℤ))
      have hbd : (n + 1 : ℝ) / (k : ℝ) * ((z 0 : ℝ) + 1) ≤ (n + 1 : ℝ) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)) two_pos]
        nlinarith [show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity]
      exact_mod_cast (by linarith : 2 * (u 0 : ℝ) ≤ (n + 1 : ℝ))
    dsimp only [B]; simp only [he, ↓reduceIte, Finset.mem_filter, hD_eq n, Finset.mem_Icc,
      Pi.le_def, Fin.forall_fin_one]; exact ⟨⟨hu1, by omega⟩, h2u⟩
  have houter_even_hi (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n + 1) (he : Even n) :
      (clusterOuterBoxes (c n) k (B n)).card ≤ k / 2 + 1 := by
    have h2 := hs2 k n hk hn
    have hs_pos : ∀ l, 0 < clusterSideLength (c n) k l := fun l ↦ by rw [Fin.eq_zero l]; linarith
    refine (Finset.card_le_card
      (t := Finset.Icc (fun _ : Fin 1 ↦ (0 : ℤ)) (fun _ ↦ ((k / 2 : ℕ) : ℤ))) fun z hz ↦ ?_)
      |>.trans_eq (by rw [card_fin1_Icc_int]; omega)
    rcases (mem_clusterOuterBoxes_iff hs_pos).mp hz with ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨huJ, huB⟩; dsimp only [B] at huB
    simp only [he, ↓reduceIte, Finset.mem_filter, hD_eq n, Finset.mem_Icc, Pi.le_def,
      Fin.forall_fin_one] at huB
    have hu0 := mem_clusterBox_iff.mp huJ 0; rw [hs_eq] at hu0
    have hz0 : (0 : ℤ) ≤ z 0 := by
      have hpos : (0 : ℝ) ≤ (n + 1 : ℝ) / (k : ℝ) := by rw [← hs_eq]; linarith
      have hu1 : (0 : ℝ) < (u 0 : ℝ) := by exact_mod_cast (by omega : 0 < u 0)
      have : (-1 : ℤ) < z 0 := by
        exact_mod_cast (by linarith [pos_of_mul_pos_right (hu1.trans hu0.2) hpos] :
          (-1 : ℝ) < (z 0 : ℝ))
      omega
    have hzk : z 0 ≤ ((k / 2 : ℕ) : ℤ) := by
      have h2u : 2 * (u 0 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast huB.2
      have hdiv : (z 0 : ℝ) / (k : ℝ) ≤ 1 / 2 := le_of_mul_le_mul_left
        (by nlinarith [show (n + 1 : ℝ) / (k : ℝ) * (z 0 : ℝ) =
          (n + 1 : ℝ) * ((z 0 : ℝ) / (k : ℝ)) by ring]) (by positivity : (0 : ℝ) < (n + 1 : ℝ))
      have : 2 * z 0 ≤ (k : ℤ) := by
        exact_mod_cast (by linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mp hdiv] :
          2 * (z 0 : ℝ) ≤ (k : ℝ))
      omega
    rw [Finset.mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_one, Fin.forall_fin_one]
    exact ⟨hz0, hzk⟩
  have houter_odd_lo (k n : ℕ) (hk : 2 ≤ k) (hn : 2 * k ≤ n + 1) (ho : ¬ Even n) :
      k - 1 ≤ (clusterOuterBoxes (c n) k (B n)).card := by
    have h2 := hs2 k n (by omega) hn
    refine (Finset.card_le_card
      (s := Finset.Icc (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ ↦ ((k - 1 : ℕ) : ℤ))) fun z hz ↦ ?_)
      |>.trans' (by rw [card_fin1_Icc_int]; omega)
    rw [Finset.mem_Icc, Pi.le_def, Pi.le_def] at hz
    refine (mem_clusterOuterBoxes_iff fun l ↦ by rw [Fin.eq_zero l]; linarith).mpr ?_
    have hbox_D (u : Fin 1 → ℤ) (hu : u ∈ clusterBox (c n) k z) : u ∈ D n := by
      have hu0 := mem_clusterBox_iff.mp hu 0
      have hzk : (z 0 : ℝ) + 1 ≤ (k : ℝ) := by
        have := hz.2 0; exact_mod_cast (by omega : z 0 + 1 ≤ (k : ℤ))
      have hbd : clusterSideLength (c n) k 0 * ((z 0 : ℝ) + 1) ≤ (n + 1 : ℝ) := by
        rw [hs_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
        nlinarith [show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity]
      rw [hD_eq n, Finset.mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_one, Fin.forall_fin_one]
      have hz1 : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast hz.1 0
      exact ⟨by exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (u 0 : ℝ)),
        by exact_mod_cast (by linarith : (u 0 : ℝ) ≤ (n + 1 : ℝ))⟩
    obtain ⟨hm1, hm2⟩ := hpair k n z h2
    by_cases hem : Even ⌈clusterSideLength (c n) k 0 * (z 0 : ℝ)⌉
    · exact ⟨_, Finset.mem_inter.mpr ⟨hm1, by dsimp [B]; simp [ho, hbox_D _ hm1, hem]⟩⟩
    · exact ⟨_, Finset.mem_inter.mpr
        ⟨hm2, by dsimp [B]; simp [ho, hbox_D _ hm2, Int.even_add_one.mpr hem]⟩⟩
  have hlow := tendsto_natCast_div_half (fun k ↦ k / 2 - 1) 4 0
    ((eventually_ge_atTop 4).mono fun _ _ ↦ by omega)
    ((eventually_ge_atTop 4).mono fun _ _ ↦ by omega)
  have hhi := tendsto_natCast_div_half (fun k ↦ k / 2 + 1) 0 2
    ((eventually_ge_atTop 4).mono fun _ _ ↦ by omega)
    ((eventually_ge_atTop 4).mono fun _ _ ↦ by omega)
  have hlit : IsClusterBoxGeometryLiteral c D B (1 / 2) :=
    isClusterBoxGeometryLiteral_iff.mpr ⟨hB_sub, by norm_num, hB_lim, fun _ ↦ ⟨
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi
        ((eventually_ge_atTop 4).mono fun k hk ↦ ENNReal.div_le_div_right
          (Filter.le_limsup_of_frequently_le
            (u := fun n ↦ ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞))
            (Filter.frequently_atTop.mpr fun M ↦ ⟨2 * max M (2 * k), by omega, Nat.cast_le.mpr
              (hinner_even_lo k (2 * max M (2 * k)) hk (by omega) (even_two_mul _))⟩)
            (by isBoundedDefault)) _)
        ((eventually_ge_atTop 4).mono fun k hk ↦ ENNReal.div_le_div_right
          (Filter.limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop (2 * k)).mono
            fun n hn ↦ by
              by_cases he : Even n
              · exact Nat.cast_le.mpr ((Finset.card_le_card
                  (clusterInnerBoxes_subset_clusterOuterBoxes _ _ _)).trans
                  (houter_even_hi k n (by omega) (by omega) he))
              · rw [hinner_odd_empty k n (by omega) (by omega) he]; simp)) _),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi
        ((eventually_ge_atTop 4).mono fun k hk ↦ ENNReal.div_le_div_right
          (Filter.le_liminf_of_le (by isBoundedDefault) ((eventually_ge_atTop (2 * k)).mono
            fun n hn ↦ by
              by_cases he : Even n
              · exact Nat.cast_le.mpr ((hinner_even_lo k n hk (by omega) he).trans
                  (Finset.card_le_card (clusterInnerBoxes_subset_clusterOuterBoxes _ _ _)))
              · exact Nat.cast_le.mpr ((by omega : k / 2 - 1 ≤ k - 1).trans
                  (houter_odd_lo k n (by omega) (by omega) he)))) _)
        ((eventually_ge_atTop 4).mono fun k hk ↦ ENNReal.div_le_div_right
          (Filter.liminf_le_of_frequently_le
            (u := fun n ↦ ((clusterOuterBoxes (c n) k (B n)).card : ℝ≥0∞))
            (Filter.frequently_atTop.mpr fun M ↦ ⟨2 * max M (2 * k), by omega, Nat.cast_le.mpr
              (houter_even_hi k (2 * max M (2 * k)) (by omega) (by omega) (even_two_mul _))⟩)
            (by isBoundedDefault)) _)⟩⟩
  have hnot_rep : ¬ IsClusterBoxGeometry c D B (1 / 2) := fun hrep ↦
    zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono
      fun k hk ↦ by
        have hli : Filter.liminf (fun n ↦ ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞)) atTop =
            0 := le_antisymm (Filter.liminf_le_of_frequently_le (Filter.frequently_atTop.mpr
          fun M ↦ ⟨2 * max M (2 * k) + 1, by omega, by
            rw [hinner_odd_empty k (2 * max M (2 * k) + 1) hk (by omega)
              (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one _))]; simp⟩)
          (by isBoundedDefault)) bot_le
        rw [hli, ENNReal.zero_div])) ((isClusterBoxGeometry_iff.mp hrep).2.2.2 (by norm_num)).1)
  exact ⟨hCb, hCint, hCfr, hCvol, hc_top, hB_sub, hB_lim, hlit, hnot_rep⟩

/-! ### 5. Section 8 (Example 2): GARCH(1,1) Exponent and Truncation Indicator Discrepancies -/

/-- Unit-variance symmetric Laplace probability density `f(u) = (√2)⁻¹ exp(-√2 |u|)` on `ℝ`. -/
def unitLaplaceDensity (u : ℝ) : ℝ := (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |u|)

/-- Definitional unfolding of `unitLaplaceDensity`. -/
lemma unitLaplaceDensity_def (u : ℝ) :
    unitLaplaceDensity u = (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |u|) := by rfl

/-- Unit-variance symmetric Laplace probability measure on `ℝ`. -/
def unitLaplaceMeasure : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (unitLaplaceDensity u)

/-- Definitional unfolding of `unitLaplaceMeasure`. -/
lemma unitLaplaceMeasure_def :
    unitLaplaceMeasure = volume.withDensity fun u ↦ ENNReal.ofReal (unitLaplaceDensity u) := by rfl

/-- Fair two-point probability measure on `Bool`. -/
def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `fairBoolMeasure`. -/
lemma fairBoolMeasure_def :
    fairBoolMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by rfl

private lemma unitLaplaceDensity_pos (u : ℝ) : 0 < unitLaplaceDensity u := by
  rw [unitLaplaceDensity_def]; positivity

private lemma measurable_unitLaplaceDensity : Measurable unitLaplaceDensity := by
  rw [show unitLaplaceDensity = fun u ↦ (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |u|) from
    funext unitLaplaceDensity_def]; fun_prop

private lemma integral_Ioi_pow_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-s * u) ∂volume =
      (n.factorial : ℝ) / s ^ (n + 1) := by
  let c : ℕ → ℝ := fun j ↦ ((n.factorial : ℝ) / (j.factorial : ℝ)) / s ^ (n + 1 - j)
  let Ppoly : ℝ → ℝ := fun u ↦ ∑ j ∈ Finset.range (n + 1), c j * u ^ j
  let F : ℝ → ℝ := fun u ↦ -Ppoly u * Real.exp (-s * u)
  have hP_deriv (u : ℝ) : HasDerivAt Ppoly (s * Ppoly u - u ^ n) u := by
    refine (HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun j _ ↦
      (hasDerivAt_pow j u).const_mul (c j)).congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    have hshift : ∑ k ∈ Finset.range n, c (k + 1) * (((k + 1 : ℕ) : ℝ) * u ^ k) =
        ∑ k ∈ Finset.range n, s * (c k * u ^ k) := Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk
      dsimp only [c]; rw [Nat.factorial_succ, Nat.cast_mul,
        show n + 1 - k = (n + 1 - (k + 1)) + 1 by omega, pow_succ]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), hs.ne',
        pow_ne_zero (n + 1 - (k + 1)) hs.ne']
    have hP_split : s * Ppoly u = (∑ k ∈ Finset.range n, s * (c k * u ^ k)) + u ^ n := by
      dsimp only [Ppoly]; rw [Finset.mul_sum, Finset.sum_range_succ]; congr 1
      dsimp only [c]; rw [show n + 1 - n = 1 by omega, pow_one,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]; field_simp [hs.ne']
    rw [hshift, hP_split]; ring
  have hF_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (u ^ n * Real.exp (-s * u)) u := fun u _ ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (-s * Real.exp (-s * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-s)).exp
    convert (hP_deriv u).neg.mul hexp using 1; dsimp only [Pi.neg_apply]; ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hterm (j : ℕ) :
        Tendsto (fun u : ℝ ↦ -(c j) * (u ^ j * Real.exp (-s * u))) atTop (𝓝 0) := by
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
        (tendsto_id.const_mul_atTop hs)).const_mul (-(c j) / s ^ j)
      rw [mul_zero] at h1
      exact h1.congr fun u ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [mul_pow, neg_mul]
        field_simp [pow_ne_zero j hs.ne']
    have hsum : ∀ m : ℕ, Tendsto (fun u : ℝ ↦ ∑ i ∈ Finset.range m,
        -(c i) * (u ^ i * Real.exp (-s * u))) atTop (𝓝 0) := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        have h := ih.add (hterm k); rw [add_zero] at h
        exact h.congr fun u ↦ (Finset.sum_range_succ _ k).symm
    refine (hsum (n + 1)).congr fun u ↦ ?_
    dsimp only [F, Ppoly]; rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv
    (fun u hu ↦ mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le n) (Real.exp_nonneg _)) hF_lim
  have hF0 : F 0 = -((n.factorial : ℝ) / s ^ (n + 1)) := by
    dsimp only [F, Ppoly]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by rw [zero_pow hj, mul_zero]) (by simp)]; simp [c]
  rw [hF0] at hval; linarith

private lemma integral_even_pow_mul_unitLaplaceDensity (k : ℕ) :
    ∫ u : ℝ, u ^ (2 * k) * unitLaplaceDensity u ∂volume =
      ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k := by
  let s : ℝ := Real.sqrt 2; have hs_pos : 0 < s := Real.sqrt_pos.mpr zero_lt_two
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show (fun u : ℝ ↦ u ^ (2 * k) * unitLaplaceDensity u) =
      fun u ↦ s⁻¹ * (|u| ^ (2 * k) * Real.exp (-s * |u|)) by
      ext u; rw [unitLaplaceDensity_def, pow_mul, ← sq_abs, ← pow_mul]; ring,
    integral_const_mul, integral_comp_abs (f := fun u : ℝ ↦ u ^ (2 * k) * Real.exp (-s * u)),
    integral_Ioi_pow_mul_exp_neg_mul hs_pos (2 * k),
    show s ^ (2 * k + 1) = (2 : ℝ) ^ k * s by rw [pow_succ, pow_mul, hs_sq]]
  field_simp [hs_pos.ne']; ring_nf; rw [hs_sq]

private lemma integrable_even_pow_mul_unitLaplaceDensity (k : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ (2 * k) * unitLaplaceDensity u) volume := by
  by_contra hnot
  have h0 := integral_undef hnot
  have hpos : (0 : ℝ) < ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)
  linarith [integral_even_pow_mul_unitLaplaceDensity k]

/-- `unitLaplaceMeasure` is a probability measure on `ℝ`. -/
lemma isProbabilityMeasure_unitLaplaceMeasure : IsProbabilityMeasure unitLaplaceMeasure := by
  refine ⟨?_⟩
  rw [unitLaplaceMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h1 := integral_even_pow_mul_unitLaplaceDensity 0
  have hint := integrable_even_pow_mul_unitLaplaceDensity 0
  simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h1 hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦
    (unitLaplaceDensity_pos u).le), h1, ENNReal.ofReal_one]

/-- `fairBoolMeasure` is a probability measure on `Bool`. -/
lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by simp [fairBoolMeasure_def, ENNReal.inv_two_add_inv_two]⟩

/-- Canonical product probability measure `Measure.infinitePi (fun _ : ℤ ↦ unitLaplaceMeasure)`. -/
def garchWitnessMeasure : Measure (ℤ → ℝ) :=
  have : IsProbabilityMeasure unitLaplaceMeasure := isProbabilityMeasure_unitLaplaceMeasure
  Measure.infinitePi fun _ : ℤ ↦ unitLaplaceMeasure

/-- Definitional unfolding of `garchWitnessMeasure`. -/
lemma garchWitnessMeasure_def :
    have : IsProbabilityMeasure unitLaplaceMeasure := isProbabilityMeasure_unitLaplaceMeasure
    garchWitnessMeasure = Measure.infinitePi fun _ : ℤ ↦ unitLaplaceMeasure := by rfl

/-- Coordinate innovation process `ξ_v(ω) = ω v` on `(ℤ → ℝ, garchWitnessMeasure)`. -/
def garchWitnessInnov (v : ℤ) (ω : ℤ → ℝ) : ℝ := ω v

/-- Definitional unfolding of `garchWitnessInnov`. -/
lemma garchWitnessInnov_def (v : ℤ) (ω : ℤ → ℝ) : garchWitnessInnov v ω = ω v := by rfl

private lemma isProbabilityMeasure_garchWitnessMeasure :
    IsProbabilityMeasure garchWitnessMeasure := by
  have : IsProbabilityMeasure unitLaplaceMeasure := isProbabilityMeasure_unitLaplaceMeasure
  rw [garchWitnessMeasure_def]; exact inferInstance

private lemma measurable_garchWitnessInnov (u : ℤ) : Measurable (garchWitnessInnov u) := by
  rw [show garchWitnessInnov u = fun ω ↦ ω u from funext (garchWitnessInnov_def u)]
  exact measurable_pi_apply u

private lemma measurable_garchWitnessFactor (u : ℤ) :
    Measurable (garchFactor (1 / 2) (1 / 4) garchWitnessInnov u) :=
  measurable_garchFactor (1 / 2) (1 / 4) measurable_garchWitnessInnov u

private lemma map_garchWitnessInnov (u : ℤ) :
    garchWitnessMeasure.map (garchWitnessInnov u) = unitLaplaceMeasure := by
  have : IsProbabilityMeasure unitLaplaceMeasure := isProbabilityMeasure_unitLaplaceMeasure
  rw [garchWitnessMeasure_def,
    show garchWitnessInnov u = fun ω ↦ ω u from funext (garchWitnessInnov_def u)]
  exact Measure.infinitePi_map_eval (fun _ : ℤ ↦ unitLaplaceMeasure) u

private lemma unitLaplace_withDensity_eq (g : ℝ → ℝ) :
    (Integrable g unitLaplaceMeasure ↔ Integrable (fun u ↦ g u * unitLaplaceDensity u) volume) ∧
      ∫ u, g u ∂unitLaplaceMeasure = ∫ u, g u * unitLaplaceDensity u ∂volume := by
  let f_nn : ℝ → ℝ≥0 := fun u ↦ Real.toNNReal (unitLaplaceDensity u)
  have hfnn_m : Measurable f_nn := measurable_unitLaplaceDensity.real_toNNReal
  rw [show unitLaplaceMeasure = volume.withDensity (fun u ↦ (f_nn u : ℝ≥0∞)) by
      rw [unitLaplaceMeasure_def]; congr 1,
    integrable_withDensity_iff_integrable_smul hfnn_m,
    integral_withDensity_eq_integral_smul hfnn_m,
    show (fun u : ℝ ↦ f_nn u • g u) = fun u ↦ g u * unitLaplaceDensity u by
      ext u; simp only [f_nn, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (unitLaplaceDensity_pos u).le]; ring]
  exact ⟨Iff.rfl, rfl⟩

private lemma garchWitness_factor_moments :
    let P := garchWitnessMeasure
    let ξ := garchWitnessInnov
    let A := garchFactor (1 / 2) (1 / 4) ξ 0
    iIndepFun ξ P ∧ (∀ u w, IdentDistrib (ξ u) (ξ w) P P) ∧ P.map (ξ 0) = unitLaplaceMeasure ∧
      (∫ ω, ξ 0 ω ∂P = 0) ∧ (∫ ω, (ξ 0 ω) ^ 2 ∂P = 1) ∧ Integrable A P ∧ (∫ ω, A ω ∂P = 3 / 4) ∧
      Integrable (fun ω ↦ Real.log (A ω)) P ∧ (∫ ω, Real.log (A ω) ∂P < 0) ∧
      Integrable (fun ω ↦ (A ω) ^ (2 : ℝ)) P ∧ (∫ ω, (A ω) ^ (2 : ℝ) ∂P = 29 / 16) ∧
      Integrable (fun ω ↦ (A ω) ^ (2 : ℝ) * Real.log (max (A ω) 1)) P := by
  have : IsProbabilityMeasure unitLaplaceMeasure := isProbabilityMeasure_unitLaplaceMeasure
  have : IsProbabilityMeasure garchWitnessMeasure := isProbabilityMeasure_garchWitnessMeasure
  intro P ξ A
  have hξ_ind : iIndepFun ξ P := by
    rw [show P = Measure.infinitePi fun _ : ℤ ↦ unitLaplaceMeasure from garchWitnessMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ unitLaplaceMeasure) (X := fun _ ↦ id)
      fun _ ↦ measurable_id
  have hpow_P (k : ℕ) : Integrable (fun ω ↦ (ξ 0 ω) ^ (2 * k)) P ∧
      ∫ ω, (ξ 0 ω) ^ (2 * k) ∂P = ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k := by
    have hm : Measurable (fun u : ℝ ↦ u ^ (2 * k)) := measurable_id.pow_const (2 * k)
    have hwd := unitLaplace_withDensity_eq (fun u : ℝ ↦ u ^ (2 * k))
    exact ⟨(integrable_map_measure hm.aestronglyMeasurable
        (measurable_garchWitnessInnov 0).aemeasurable).mp
      (map_garchWitnessInnov 0 ▸ hwd.1.mpr (integrable_even_pow_mul_unitLaplaceDensity k)), by
        have heq := (integral_map (μ := P) (measurable_garchWitnessInnov 0).aemeasurable
          (f := fun u : ℝ ↦ u ^ (2 * k)) hm.aestronglyMeasurable).symm
        rw [map_garchWitnessInnov 0] at heq
        exact heq.trans (hwd.2.trans (integral_even_pow_mul_unitLaplaceDensity k))⟩
  have hmean0 : ∫ ω, ξ 0 ω ∂P = 0 := by
    have hneg := (integral_map (μ := volume) measurable_neg.aemeasurable
      (f := fun u : ℝ ↦ u * unitLaplaceDensity u)
      (measurable_id.mul measurable_unitLaplaceDensity).aestronglyMeasurable).symm
    rw [Measure.map_neg_eq_self, show (fun u : ℝ ↦ (-u) * unitLaplaceDensity (-u)) =
      fun u ↦ -(u * unitLaplaceDensity u) by ext u; simp [unitLaplaceDensity_def],
      integral_neg] at hneg
    have heq := (integral_map (μ := P) (measurable_garchWitnessInnov 0).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable).symm
    rw [map_garchWitnessInnov 0, (unitLaplace_withDensity_eq (fun u ↦ u)).2] at heq; linarith
  have hvar1 : ∫ ω, (ξ 0 ω) ^ 2 ∂P = 1 := by have h := (hpow_P 1).2; norm_num at h; exact h
  have hA_int : Integrable A P := ((hpow_P 1).1.const_mul (1 / 2)).add (integrable_const (1 / 4))
  have hA_val : ∫ ω, A ω ∂P = 3 / 4 := by
    change ∫ ω, ((1 / 2 : ℝ) * (ξ 0 ω) ^ 2 + 1 / 4) ∂P = 3 / 4
    rw [integral_add ((hpow_P 1).1.const_mul _) (integrable_const _), integral_const_mul, hvar1,
      integral_const]; simp [Measure.real]; norm_num
  have hA_ge (ω : ℤ → ℝ) : (1 / 4 : ℝ) ≤ A ω := garchFactor_ge (by norm_num) ξ 0 ω
  have hA_pos (ω : ℤ → ℝ) : 0 < A ω := lt_of_lt_of_le (by norm_num) (hA_ge ω)
  have hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P :=
    ((integrable_const |Real.log (1 / 4 : ℝ)|).add hA_int).mono'
      (measurable_garchWitnessFactor 0).log.aestronglyMeasurable (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
        have h1 := Real.log_le_log (by norm_num) (hA_ge ω)
        have h2 := Real.log_le_sub_one_of_pos (hA_pos ω)
        exact ⟨by linarith [neg_abs_le (Real.log (1 / 4 : ℝ)), hA_pos ω],
          by linarith [abs_nonneg (Real.log (1 / 4 : ℝ))]⟩)
  have hlog_neg : ∫ ω, Real.log (A ω) ∂P < 0 := by
    have hle := integral_mono hlog_int (hA_int.sub (integrable_const (1 : ℝ))) fun ω ↦
      Real.log_le_sub_one_of_pos (hA_pos ω)
    dsimp only [Pi.sub_apply] at hle
    rw [integral_sub hA_int (integrable_const _), hA_val, integral_const] at hle
    simp only [smul_eq_mul, probReal_univ, one_mul] at hle; linarith
  have hA2_eq : (fun ω ↦ (A ω) ^ (2 : ℝ)) =
      fun ω ↦ (1 / 4 : ℝ) * (ξ 0 ω) ^ 4 + (1 / 4 : ℝ) * (ξ 0 ω) ^ 2 + 1 / 16 := by
    ext ω; dsimp only [A]; rw [Real.rpow_two, garchFactor_apply]; ring
  have h42_int : Integrable (fun ω ↦ (1 / 4 : ℝ) * (ξ 0 ω) ^ 4 + (1 / 4 : ℝ) * (ξ 0 ω) ^ 2) P :=
    ((hpow_P 2).1.const_mul _).add ((hpow_P 1).1.const_mul _)
  have hA2_val : ∫ ω, (A ω) ^ (2 : ℝ) ∂P = 29 / 16 := by
    have h4 : ∫ ω, (ξ 0 ω) ^ 4 ∂P = 6 := by
      have h := (hpow_P 2).2; norm_num [Nat.factorial] at h; exact h
    rw [hA2_eq, integral_add h42_int (integrable_const _),
      integral_add ((hpow_P 2).1.const_mul _) ((hpow_P 1).1.const_mul _), integral_const_mul,
      integral_const_mul, integral_const, h4, hvar1]; simp [Measure.real]; norm_num
  have hA3_int : Integrable (fun ω ↦ (A ω) ^ 3) P := by
    rw [show (fun ω ↦ (A ω) ^ 3) = fun ω ↦ (1 / 8 : ℝ) * (ξ 0 ω) ^ 6 + (3 / 16 : ℝ) * (ξ 0 ω) ^ 4 +
      (3 / 32 : ℝ) * (ξ 0 ω) ^ 2 + 1 / 64 by ext ω; dsimp only [A]; rw [garchFactor_apply]; ring]
    exact ((((hpow_P 3).1.const_mul _).add ((hpow_P 2).1.const_mul _)).add
      ((hpow_P 1).1.const_mul _)).add (integrable_const _)
  have hA2log_int : Integrable (fun ω ↦ (A ω) ^ (2 : ℝ) * Real.log (max (A ω) 1)) P :=
    hA3_int.mono' ((((measurable_garchWitnessFactor 0).pow_const 2).mul
        ((measurable_garchWitnessFactor 0).max measurable_const).log).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        have hlog_le : Real.log (max (A ω) 1) ≤ A ω := by
          rcases le_total (A ω) 1 with h | h
          · rw [max_eq_right h, Real.log_one]; exact (hA_pos ω).le
          · rw [max_eq_left h]; linarith [Real.log_le_sub_one_of_pos (hA_pos ω)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hA_pos ω).le _)
          (Real.log_nonneg (le_max_right _ _))), Real.rpow_two]
        exact (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)).trans_eq (by ring))
  exact ⟨hξ_ind, fun u w ↦ ⟨(measurable_garchWitnessInnov u).aemeasurable,
    (measurable_garchWitnessInnov w).aemeasurable, by rw [map_garchWitnessInnov,
      map_garchWitnessInnov]⟩, map_garchWitnessInnov 0, hmean0, hvar1, hA_int, hA_val, hlog_int,
    hlog_neg, by rw [hA2_eq]; exact h42_int.add (integrable_const _), hA2_val, hA2log_int⟩

/-- Complete verification that the unit-variance Laplace GARCH(1,1) process with
`(α₀, α₁, β₁) = (1, 1/2, 1/4)` satisfies every standing and local hypothesis of Example 2
(`ex:garch`), including zero mean, unit variance, strictly positive density on `ℝ`,
`E[log A₀] < 0`, `E[A₀^2] = 29/16 > 1`, `E[A₀^2 log(max(A₀, 1))] < ∞`, unique Kesten exponent
`α ∈ (1, 2)` (hence not an even integer), stationary causal recurrence, and geometric strong
mixing. -/
theorem garchWitness_satisfies_example2 :
    let P := garchWitnessMeasure
    let ξ := garchWitnessInnov
    let A := garchFactor (1 / 2) (1 / 4) ξ 0
    let Z := garchVol 1 (1 / 2) (1 / 4) ξ
    IsProbabilityMeasure P ∧ iIndepFun ξ P ∧ (∀ u w, IdentDistrib (ξ u) (ξ w) P P) ∧
      P.map (ξ 0) = unitLaplaceMeasure ∧ (∀ u, 0 < unitLaplaceDensity u) ∧
      (∫ ω, ξ 0 ω ∂P = 0) ∧ (∫ ω, (ξ 0 ω) ^ 2 ∂P = 1) ∧
      Integrable (fun ω ↦ Real.log (A ω)) P ∧ (∫ ω, Real.log (A ω) ∂P < 0) ∧
      Integrable (fun ω ↦ (A ω) ^ (2 : ℝ)) P ∧ (∫ ω, (A ω) ^ (2 : ℝ) ∂P = 29 / 16) ∧
      Integrable (fun ω ↦ (A ω) ^ (2 : ℝ) * Real.log (max (A ω) 1)) P ∧
      (∃! α : ℝ, α ∈ Set.Ioo (0 : ℝ) 2 ∧ kestenMomentFun A P α = 1) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 2, kestenMomentFun A P α = 1 →
        α ∈ Set.Ioo (1 : ℝ) 2 ∧ ∀ k : ℕ, α ≠ 2 * (k : ℝ)) ∧
      IsStationaryProcess (fun (n : ℕ) ω ↦ Z n ω) P ∧
      (∀ᵐ ω ∂P, ∀ v : ℤ, (Z v ω) ^ 2 =
        1 + (Z (v - 1) ω) ^ 2 * garchFactor (1 / 2) (1 / 4) ξ (v - 1) ω) ∧
      (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ h : ℕ, processAlphaMixing Z P h ≤ C * ρ ^ h) := by
  have : IsProbabilityMeasure garchWitnessMeasure := isProbabilityMeasure_garchWitnessMeasure
  intro P ξ A Z
  obtain ⟨hξ_ind, hξ_id, hmap0, hmean0, hvar1, hA_int, hA_val, hlog_int, hlog_neg,
    hA2_int, hA2_val, hA2log_int⟩ := garchWitness_factor_moments
  have hA_pos : ∀ ω, 0 < A ω := garchFactor_pos (by norm_num) (by norm_num) ξ 0
  have huniq := existsUnique_kestenExponent (measurable_garchWitnessFactor 0) hA_pos hlog_int
    hlog_neg (κ₀ := 2) two_pos hA2_int (by linarith)
  have hbounds : ∀ α ∈ Set.Ioo (0 : ℝ) 2, kestenMomentFun A P α = 1 →
      α ∈ Set.Ioo (1 : ℝ) 2 ∧ ∀ k : ℕ, α ≠ 2 * (k : ℝ) := fun α hα hα_eq ↦ by
    have h1lt := one_lt_kestenExponent_of_integral_lt_one (measurable_garchWitnessFactor 0) hA_pos
      hlog_int hlog_neg two_pos hA2_int hα hα_eq one_le_two (by linarith)
    refine ⟨⟨h1lt, hα.2⟩, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · norm_num at hk; linarith
    · have : (2 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [hα.2]
  have haesum := ae_summable_garchSqTerms_of_rpow_lt_one (P := P) (α₁ := 1 / 2) (β₁ := 1 / 4)
    (by norm_num) (by norm_num) measurable_garchWitnessInnov hξ_ind hξ_id (s := 1) zero_lt_one
    le_rfl (by simpa only [Real.rpow_one] using hA_int)
    (by simpa only [Real.rpow_one] using hA_val.trans_lt (by norm_num))
  obtain ⟨C, hC, ρ, hρ, hmix, _⟩ := exists_geometric_alphaMixing_garchVol_of_kesten (P := P)
    zero_lt_one (by norm_num) (by norm_num) two_pos measurable_garchWitnessInnov hξ_ind hξ_id
    measurable_unitLaplaceDensity unitLaplaceDensity_pos (by rw [hmap0, unitLaplaceMeasure_def])
    hlog_int hlog_neg hA2_int (by linarith)
  exact ⟨inferInstance, hξ_ind, hξ_id, hmap0, unitLaplaceDensity_pos, hmean0, hvar1,
    hlog_int, hlog_neg, hA2_int, hA2_val, hA2log_int, huniq, hbounds,
    isStationaryProcess_garchVol (P := P) 1 (by norm_num) (by norm_num)
      measurable_garchWitnessInnov hξ_ind hξ_id,
    ae_garchVol_sq_recurrence (P := P) zero_le_one (by norm_num) (by norm_num) haesum,
    ⟨C, hC, ρ, hρ, hmix⟩⟩

/-- Statement discrepancy (Section 8 Lemma, exponent `α` vs. `2α`): on the canonical Example 2
unit-variance Laplace GARCH(1,1) process with unique Kesten exponent `α ∈ (1, 2)`, for `m = 1` and
every constant stationary ergodic field `Y_v ≡ c` (`1 ≤ c`, `K = c`), the true exponent-`2α`
forward formula matches the `garchSpectralMeasure` cluster functional and strictly exceeds the
printed exponent-`α` formula. -/
theorem counterexample_garch_exponent_discrepancy {c : ℝ} (hc : 1 ≤ c) :
    let P := garchWitnessMeasure
    let ξ := garchWitnessInnov
    let A₀ := garchFactor (1 / 2) (1 / 4) ξ 0
    let A₁ := garchFactor (1 / 2) (1 / 4) ξ 1
    let hne : (Finset.Icc 1 1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    ∃ α ∈ Set.Ioo (1 : ℝ) 2,
      kestenMomentFun A₀ P α = 1 ∧ (∀ k : ℕ, α ≠ 2 * (k : ℝ)) ∧
      (let Θ := garchSpectralMeasure (1 / 2) (1 / 4) α ξ P 1;
        (∫ θ : Fin (2 * 1 + 1) → ℝ, (max (θ ⟨1, by omega⟩) 0) ^ (2 * α) ∂Θ)⁻¹ *
          ∫ θ : Fin (2 * 1 + 1) → ℝ,
            max ((max (c * θ ⟨1, by omega⟩) 0) ^ (2 * α) -
              (max ((Finset.Icc 1 1).sup' hne fun v ↦
                c * θ ⟨1 + min v 1, by omega⟩) 0) ^ (2 * α)) 0 ∂Θ =
          ∫ ω, max ((max c 0) ^ (2 * α) - (max (c * Real.sqrt (A₁ ω)) 0) ^ (2 * α)) 0 ∂P) ∧
      ∫ ω, max ((max c 0) ^ α - (max (c * Real.sqrt (A₁ ω)) 0) ^ α) 0 ∂P <
        ∫ ω, max ((max c 0) ^ (2 * α) - (max (c * Real.sqrt (A₁ ω)) 0) ^ (2 * α)) 0 ∂P := by
  have : IsProbabilityMeasure garchWitnessMeasure := isProbabilityMeasure_garchWitnessMeasure
  intro P ξ A₀ A₁ hne
  obtain ⟨hξ_ind, hξ_id, _, _, _, _, _, _, _, hA2_int, _, _⟩ := garchWitness_factor_moments
  have hex := garchWitness_satisfies_example2
  obtain ⟨α, ⟨hα_Ioo, hα_eq⟩, _⟩ := hex.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hα_12, hα_ne⟩ := hex.2.2.2.2.2.2.2.2.2.2.2.2.2.1 α hα_Ioo hα_eq
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hspec :
      let Θ := garchSpectralMeasure (1 / 2) (1 / 4) α ξ P 1
      (∫ θ : Fin (2 * 1 + 1) → ℝ, (max (θ ⟨1, by omega⟩) 0) ^ (2 * α) ∂Θ)⁻¹ *
        ∫ θ : Fin (2 * 1 + 1) → ℝ,
          max ((max (c * θ ⟨1, by omega⟩) 0) ^ (2 * α) -
            (max ((Finset.Icc 1 1).sup' hne fun v ↦
              c * θ ⟨1 + min v 1, by omega⟩) 0) ^ (2 * α)) 0 ∂Θ =
        ∫ ω, max ((max c 0) ^ (2 * α) - (max (c * Real.sqrt (A₁ ω)) 0) ^ (2 * α)) 0 ∂P := by
    have h := garchExtremalFunctional_eq_spectral (P := P) zero_le_one (by norm_num) (by norm_num)
      hα_Ioo.1 hα_Ioo.2 measurable_garchWitnessInnov hξ_ind hξ_id hA2_int hα_eq le_rfl (fun _ ↦ c) c
    dsimp only at h
    simpa [A₁, garchFactor_apply, abs_of_pos hc_pos, Finset.Icc_self, Finset.sup'_singleton,
      Finset.prod_singleton] using h
  let g (β : ℝ) (ω : ℤ → ℝ) : ℝ := max ((max c 0) ^ β - (max (c * Real.sqrt (A₁ ω)) 0) ^ β) 0
  have hg_int (β : ℝ) : Integrable (g β) P := Integrable.of_bound
    (((measurable_const.sub ((((measurable_garchWitnessFactor 1).sqrt.const_mul c).max
      measurable_const).pow_const β)).max measurable_const).aestronglyMeasurable) (c ^ β)
    (ae_of_all P fun ω ↦ by
      have hnn := Real.rpow_nonneg (le_max_right (c * Real.sqrt (A₁ ω)) 0) β
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by rw [max_eq_left hc_pos.le]; linarith) (Real.rpow_nonneg hc_pos.le β))
  have hg_simp (ω : ℤ → ℝ) : g (2 * α) ω - g α ω =
      max (c ^ (2 * α) * (1 - ((Real.sqrt (A₁ ω)) ^ α) ^ 2)) 0 -
        max (c ^ α * (1 - (Real.sqrt (A₁ ω)) ^ α)) 0 := by
    have hu_sq : (Real.sqrt (A₁ ω)) ^ (2 * α) = ((Real.sqrt (A₁ ω)) ^ α) ^ 2 := by
      rw [show (2 * α : ℝ) = α * (2 : ℕ) by push_cast; ring,
        Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_natCast]
    dsimp only [g]
    rw [max_eq_left hc_pos.le, max_eq_left (mul_nonneg hc_pos.le (Real.sqrt_nonneg _)),
      Real.mul_rpow hc_pos.le (Real.sqrt_nonneg _), Real.mul_rpow hc_pos.le (Real.sqrt_nonneg _),
      hu_sq]; congr 2 <;> ring
  have hc_le : c ^ α ≤ c ^ (2 * α) := Real.rpow_le_rpow_of_exponent_le hc (by linarith [hα_12.1])
  have hA₁_pos (ω : ℤ → ℝ) : 0 < A₁ ω := garchFactor_pos (by norm_num) (by norm_num) ξ 1 ω
  have hpos_of_lt (ω : ℤ → ℝ) (hu1 : (Real.sqrt (A₁ ω)) ^ α < 1) : 0 < g (2 * α) ω - g α ω := by
    rw [hg_simp ω]; set u : ℝ := (Real.sqrt (A₁ ω)) ^ α
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (hA₁_pos ω)) α
    have hsq : u ^ 2 < u := by nlinarith
    have hcα : 0 < c ^ α := Real.rpow_pos_of_pos hc_pos α
    rw [max_eq_left (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (by linarith)),
      max_eq_left (mul_nonneg hcα.le (by linarith))]; nlinarith
  have hdiff_nn (ω : ℤ → ℝ) : 0 ≤ g (2 * α) ω - g α ω := by
    rcases le_or_gt 1 ((Real.sqrt (A₁ ω)) ^ α) with hu1 | hu1
    · rw [hg_simp ω, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hc_pos.le _)
            (sub_nonpos.mpr (by nlinarith))),
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hc_pos.le _)
          (sub_nonpos.mpr hu1)), sub_self]
    · exact (hpos_of_lt ω hu1).le
  have hdiff_supp : {ω : ℤ → ℝ | |ω 1| < 1} ⊆ Function.support (fun ω ↦ g (2 * α) ω - g α ω) :=
    fun ω hω ↦ ne_of_gt (hpos_of_lt ω (Real.rpow_lt_one (Real.sqrt_nonneg _)
      ((Real.sqrt_lt' zero_lt_one).mpr (by
        dsimp only [A₁, ξ]; rw [garchFactor_apply, garchWitnessInnov_def]
        have := abs_lt.mp (Set.mem_ofPred_eq.mp hω); nlinarith)) hα_Ioo.1))
  have hmeas_pos : 0 < P (Function.support fun ω ↦ g (2 * α) ω - g α ω) := by
    refine lt_of_lt_of_le ?_ (measure_mono hdiff_supp)
    rw [show {ω : ℤ → ℝ | |ω 1| < 1} = (ξ 1) ⁻¹' Set.Ioo (-1) 1 by
        ext ω; simp [ξ, garchWitnessInnov_def, abs_lt],
      ← Measure.map_apply (measurable_garchWitnessInnov 1) measurableSet_Ioo,
      map_garchWitnessInnov 1, unitLaplaceMeasure_def, withDensity_apply _ measurableSet_Ioo]
    have hlo : ENNReal.ofReal ((Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2)) *
        volume (Set.Ioo (-1 : ℝ) 1) ≤
        ∫⁻ u in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (unitLaplaceDensity u) ∂volume := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
      rw [unitLaplaceDensity_def]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [abs_le.mpr ⟨hu.1.le, hu.2.le⟩, Real.sqrt_nonneg 2]))
        (by positivity)
    refine lt_of_lt_of_le ?_ hlo; rw [Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hstrict : ∫ ω, g α ω ∂P < ∫ ω, g (2 * α) ω ∂P := by
    have hpos := (integral_pos_iff_support_of_nonneg_ae (ae_of_all P hdiff_nn)
      ((hg_int (2 * α)).sub (hg_int α))).mpr hmeas_pos
    rw [integral_sub (hg_int (2 * α)) (hg_int α)] at hpos; linarith
  exact ⟨α, hα_12, hα_eq, hα_ne, hspec, hstrict⟩

/-- Statement discrepancy (Section 8 Lemma, truncation indicator `1_{|Y_0| ≤ K}` vs.
`1_{|Y_v| ≤ K}`): on `garchWitnessMeasure.prod fairBoolMeasure` carrying the Example 2 GARCH(1,1)
innovations and independent stationary ergodic alternating field
`Y_v(ω, b) = if Even (v + if b then 1 else 0) then 1 else 2`, at `m = 1, K = 1`, per-index
truncation evaluates to `1 / 2` whereas literal outer-only truncation evaluates to `0` (for both
exponents `2α` and `α`). -/
theorem counterexample_garch_indicator_discrepancy :
    let P_lap := garchWitnessMeasure
    let P : Measure ((ℤ → ℝ) × Bool) := P_lap.prod fairBoolMeasure
    let ξ : ℤ → ((ℤ → ℝ) × Bool) → ℝ := fun v p ↦ garchWitnessInnov v p.1
    let Y : ℤ → ((ℤ → ℝ) × Bool) → ℝ :=
      fun v p ↦ if Even (v + if p.2 then 1 else 0) then (1 : ℝ) else 2
    let A₀ := garchFactor (1 / 2) (1 / 4) ξ 0
    let A₁ := garchFactor (1 / 2) (1 / 4) ξ 1
    let yPer : ℤ → ((ℤ → ℝ) × Bool) → ℝ := fun v p ↦ if |Y v p| ≤ 1 then Y v p else 0
    let yOut : ℤ → ((ℤ → ℝ) × Bool) → ℝ := fun v p ↦ if |Y 0 p| ≤ 1 then Y v p else 0
    IsProbabilityMeasure P ∧ IndepFun (fun p v ↦ Y v p) (fun p v ↦ ξ v p) P ∧
      IsMeasurePreservingAddAction (fieldShift 1) (P.map fun p u ↦ Y (u 0) p) ∧
      IsErgodicAddAction (fieldShift 1) (P.map fun p u ↦ Y (u 0) p) ∧
      (∀ γ : ℝ, 0 < γ → Integrable (fun p ↦ |Y 0 p| ^ γ) P) ∧
      ∃ α ∈ Set.Ioo (1 : ℝ) 2, kestenMomentFun A₀ P α = 1 ∧ (∀ k : ℕ, α ≠ 2 * (k : ℝ)) ∧
        (∫ p, max ((max (yPer 0 p) 0) ^ (2 * α) -
          (max (yPer 1 p * Real.sqrt (A₁ p)) 0) ^ (2 * α)) 0 ∂P = 1 / 2) ∧
        (∫ p, max ((max (yOut 0 p) 0) ^ (2 * α) -
          (max (yOut 1 p * Real.sqrt (A₁ p)) 0) ^ (2 * α)) 0 ∂P = 0) ∧
        (∫ p, max ((max (yPer 0 p) 0) ^ α -
          (max (yPer 1 p * Real.sqrt (A₁ p)) 0) ^ α) 0 ∂P = 1 / 2) ∧
        (∫ p, max ((max (yOut 0 p) 0) ^ α -
          (max (yOut 1 p * Real.sqrt (A₁ p)) 0) ^ α) 0 ∂P = 0) := by
  have : IsProbabilityMeasure garchWitnessMeasure := isProbabilityMeasure_garchWitnessMeasure
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  intro P_lap P ξ Y A₀ A₁ yPer yOut
  have hInd : IndepFun (fun p v ↦ Y v p) (fun p v ↦ ξ v p) P := by
    rw [show (fun p : (ℤ → ℝ) × Bool ↦ fun v : ℤ ↦ ξ v p) = Prod.fst from
      funext fun p ↦ funext fun v ↦ garchWitnessInnov_def v p.1]
    exact (indepFun_prod (μ := P_lap) (ν := fairBoolMeasure) measurable_id measurable_id).symm.comp
      (measurable_of_finite (fun b : Bool ↦ fun v : ℤ ↦
        if Even (v + if b then 1 else 0) then (1 : ℝ) else 2)) measurable_id
  let altPath : Bool → (Fin 1 → ℤ) → ℝ := fun b u ↦
    if Even (u 0 + if b then 1 else 0) then (1 : ℝ) else 2
  have halt_m : Measurable altPath := measurable_of_finite _
  have hY_map : (P.map fun p u ↦ Y (u 0) p) = fairBoolMeasure.map altPath := by
    change P.map (altPath ∘ Prod.snd) = fairBoolMeasure.map altPath
    rw [← Measure.map_map halt_m measurable_snd,
      (measurePreserving_snd (μ := P_lap) (ν := fairBoolMeasure)).map_eq]
  have hshift_alt (v : Fin 1 → ℤ) (b : Bool) :
      fieldShift 1 v (altPath b) = altPath (if Even (v 0) then b else !b) := by
    ext u; rw [fieldShift_apply]; dsimp only [altPath, Pi.add_apply]; refine if_congr ?_ rfl rfl
    simp only [Int.even_iff]; cases b <;> by_cases hv : v 0 % 2 = 0 <;> simp [hv] <;> omega
  have hnot_mp : MeasurePreserving Bool.not fairBoolMeasure fairBoolMeasure :=
    ⟨measurable_of_finite _, by
      ext s _; rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
      simp only [fairBoolMeasure_def, add_apply, smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf]⟩
  have hY_mp : IsMeasurePreservingAddAction (fieldShift 1) (P.map fun p u ↦ Y (u 0) p) := by
    rw [hY_map]; refine (isMeasurePreservingAddAction_fieldShift_iff _).mpr fun v ↦
      ⟨measurable_fieldShift 1 v, ?_⟩
    rw [Measure.map_map (measurable_fieldShift 1 v) halt_m]
    by_cases hv : Even (v 0)
    · rw [show fieldShift 1 v ∘ altPath = altPath from funext fun b ↦ by simp [hshift_alt v b, hv]]
    · rw [show fieldShift 1 v ∘ altPath = altPath ∘ Bool.not from
        funext fun b ↦ by simp [hshift_alt v b, hv],
        ← Measure.map_map halt_m (measurable_of_finite _), hnot_mp.map_eq]
  have hY_erg : IsErgodicAddAction (fieldShift 1) (P.map fun p u ↦ Y (u 0) p) := by
    rw [hY_map]; refine (isErgodicAddAction_fieldShift_iff_strict _).mpr fun s hs ↦ ?_
    have hinv := (measurableSet_strictFieldInvariantSigma_iff_forall.mp hs).2 (Pi.single 0 1)
    have hiff : altPath false ∈ s ↔ altPath true ∈ s := by
      have hsh : fieldShift 1 (Pi.single 0 1) (altPath false) = altPath true := by
        simpa using hshift_alt (Pi.single 0 1) false
      simpa [Set.mem_preimage, hsh] using (Set.ext_iff.mp hinv (altPath false)).symm
    rw [Measure.map_apply halt_m hs.1]
    by_cases hmem : altPath false ∈ s
    · right; rw [show altPath ⁻¹' s = Set.univ by ext b; cases b <;> simp [hmem, hiff.mp hmem],
        measure_univ]
    · left; rw [show altPath ⁻¹' s = ∅ by ext b; cases b <;> simp [hmem, mt hiff.mpr hmem],
        measure_empty]
  have hnot1 : ¬ Even (1 : ℤ) := by decide
  have hev2 : Even (2 : ℤ) := by decide
  have hY_int : ∀ γ : ℝ, 0 < γ → Integrable (fun p ↦ |Y 0 p| ^ γ) P := fun γ hγ ↦
    Integrable.of_bound (((measurable_of_finite (fun b : Bool ↦
        |if Even ((0 : ℤ) + if b then 1 else 0) then (1 : ℝ) else 2| ^ γ)).comp
      measurable_snd).aestronglyMeasurable) (2 ^ γ) (ae_of_all P fun ⟨_, b⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) γ)]
        cases b <;> simp [Y, hnot1, Real.one_rpow, Real.one_le_rpow one_le_two hγ.le])
  have hex := garchWitness_satisfies_example2
  obtain ⟨α, ⟨hα_Ioo, hα_eq⟩, _⟩ := hex.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hα_12, hα_ne⟩ := hex.2.2.2.2.2.2.2.2.2.2.2.2.2.1 α hα_Ioo hα_eq
  have hA0_eq : kestenMomentFun A₀ P α = 1 := by
    rw [kestenMomentFun_apply]
    have heq := (integral_map (μ := P) measurable_fst.aemeasurable
      (f := fun ω : ℤ → ℝ ↦ (garchFactor (1 / 2) (1 / 4) garchWitnessInnov 0 ω) ^ α)
      ((measurable_garchWitnessFactor 0).pow_const α).aestronglyMeasurable).symm
    rw [(measurePreserving_fst (μ := P_lap) (ν := fairBoolMeasure)).map_eq] at heq
    exact heq.trans hα_eq
  have hper_eval (β : ℝ) (hβ : 0 < β) : ∫ p, max ((max (yPer 0 p) 0) ^ β -
      (max (yPer 1 p * Real.sqrt (A₁ p)) 0) ^ β) 0 ∂P = 1 / 2 := by
    let fB : Bool → ℝ := fun b ↦ if b then 0 else 1
    have hfun : ∀ p : (ℤ → ℝ) × Bool,
        max ((max (yPer 0 p) 0) ^ β - (max (yPer 1 p * Real.sqrt (A₁ p)) 0) ^ β) 0 = fB p.2 := by
      rintro ⟨ω, b⟩; cases b
      · simp [fB, yPer, Y, hnot1, show ¬ ((2 : ℝ) ≤ 1) by norm_num, Real.zero_rpow hβ.ne',
          Real.one_rpow]
      · suffices 0 ≤ (Real.sqrt (A₁ (ω, true))) ^ β by
          simpa [fB, yPer, Y, hnot1, show (1 : ℤ) + 1 = 2 by rfl, hev2,
            show ¬ ((2 : ℝ) ≤ 1) by norm_num, Real.zero_rpow hβ.ne'] using this
        exact Real.rpow_nonneg (Real.sqrt_nonneg _) β
    simp_rw [hfun]
    have heq := (integral_map (μ := P) measurable_snd.aemeasurable
      (f := fB) (measurable_of_finite fB).aestronglyMeasurable).symm
    rw [(measurePreserving_snd (μ := P_lap) (ν := fairBoolMeasure)).map_eq] at heq
    rw [heq, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [fairBoolMeasure_def, fB, Measure.real_def]
  have hout_eval (β : ℝ) (hβ : 0 < β) : ∫ p, max ((max (yOut 0 p) 0) ^ β -
      (max (yOut 1 p * Real.sqrt (A₁ p)) 0) ^ β) 0 ∂P = 0 := by
    have hzero : ∀ p : (ℤ → ℝ) × Bool,
        max ((max (yOut 0 p) 0) ^ β - (max (yOut 1 p * Real.sqrt (A₁ p)) 0) ^ β) 0 = 0 := by
      rintro ⟨ω, b⟩; cases b
      · simp only [yOut, Y, Bool.false_eq_true, ↓reduceIte, add_zero, Even.zero, abs_one, le_refl,
          max_eq_left zero_le_one, Real.one_rpow, hnot1]
        have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (A₁ (ω, false)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hge : (1 / 4 : ℝ) ≤ A₁ (ω, false) := garchFactor_ge (by norm_num) ξ 1 (ω, false)
          exact Real.sqrt_le_sqrt (by linarith [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num])
        exact max_eq_right (sub_nonpos.mpr (Real.one_le_rpow
          ((by linarith : (1 : ℝ) ≤ 2 * Real.sqrt (A₁ (ω, false))).trans (le_max_left _ _)) hβ.le))
      · simp [yOut, Y, hnot1, show ¬ ((2 : ℝ) ≤ 1) by norm_num, Real.zero_rpow hβ.ne']
    simp_rw [hzero]; exact integral_zero _ _
  exact ⟨inferInstance, hInd, hY_mp, hY_erg, hY_int, α, hα_12, hA0_eq, hα_ne,
    hper_eval (2 * α) (by linarith [hα_12.1]), hout_eval (2 * α) (by linarith [hα_12.1]),
    hper_eval α (by linarith [hα_12.1]), hout_eval α (by linarith [hα_12.1])⟩

/-! ### 6. Appendix A (`lem:ergodictheorem` Proof): Exact Box Unions and Symmetric Difference -/

private lemma outer_inner_exact_boxUnion {d : ℕ} {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    (x : Fin d → ℝ) (S : Finset (Fin d → ℤ)) :
    let D := S.biUnion (gridBox t x)
    outerBoxIndices t x D = S ∧ innerBoxIndices t x D = S ∧
      outerApprox t x D = D ∧ innerApprox t x D = D := by
  intro D
  have hout_idx : outerBoxIndices t x D = S := by
    ext z; rw [mem_outerBoxIndices_iff]; constructor
    · rintro ⟨u, hu⟩; rcases Finset.mem_inter.mp hu with ⟨huJ, huD⟩
      rcases Finset.mem_biUnion.mp huD with ⟨w, hwS, huw⟩
      exact (by_contra fun hne ↦
        (pairwise_disjoint_gridBox t x hne).notMem_of_mem_left_finset huJ huw : z = w) ▸ hwS
    · intro hzS; obtain ⟨u, hu⟩ := gridBox_nonempty ht x z
      exact ⟨u, Finset.mem_inter.mpr ⟨hu, Finset.mem_biUnion.mpr ⟨z, hzS, hu⟩⟩⟩
  have hin_idx : innerBoxIndices t x D = S := by
    ext z; rw [mem_innerBoxIndices_iff ht]
    refine ⟨fun hsub ↦ ?_, fun hzS u hu ↦ Finset.mem_biUnion.mpr ⟨z, hzS, hu⟩⟩
    obtain ⟨u, hu⟩ := gridBox_nonempty ht x z
    exact hout_idx ▸ mem_outerBoxIndices_iff.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, hsub hu⟩⟩
  exact ⟨hout_idx, hin_idx, by rw [outerApprox_def, hout_idx], by rw [innerApprox_def, hin_idx]⟩

/-- Statement discrepancy (Appendix A, `lem:ergodictheorem` proof): in dimension `d = 1`, for
`t_n = n + 1`, `x_n = 1`, and the exact contiguous box unions
`D_n = ⋃_{z ∈ [-(n + 1), n]} J_z^{t_n, x_n} = [1 - (n + 1)^2, (n + 1)^2] ∩ ℤ`, the sequence
satisfies Assumption 1 (`IsBoxApproxGeometry D t x`) and has `D_n^+ = D_n^- = D_n`, so `E_n = ∅`
for every `n`, while `1 - (n + 1)^2 ∈ D_n ∆ (D_n + e_0)`, refuting `D_n ∆ (D_n + e_0) ⊆ E_n`. -/
theorem counterexample_symmDiff_not_subset_neighborUnion :
    let t : ℕ → Fin 1 → ℕ := fun n _ ↦ n + 1
    let x : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let S : ℕ → Finset (Fin 1 → ℤ) := fun n ↦
      Finset.Icc (fun _ : Fin 1 ↦ -((n : ℤ) + 1)) (fun _ ↦ (n : ℤ))
    let D : ℕ → Finset (Fin 1 → ℤ) := fun n ↦ (S n).biUnion (gridBox (t n) (x n))
    let E : ℕ → Finset (Fin 1 → ℤ) := fun n ↦
      (outerBoxIndices (t n) (x n) (D n) \ innerBoxIndices (t n) (x n) (D n)).biUnion
        (fun z ↦ gridBox (t n) (x n) z ∪ neighborBoxUnion (t n) (x n) z)
    IsBoxApproxGeometry D t x ∧
      (∀ n, outerApprox (t n) (x n) (D n) = D n ∧ innerApprox (t n) (x n) (D n) = D n) ∧
      (∀ n, outerApprox (t n) (x n) (D n) \ innerApprox (t n) (x n) (D n) = ∅ ∧ E n = ∅) ∧
      (∀ n, (fun _ : Fin 1 ↦ 1 - ((n : ℤ) + 1) ^ 2) ∈
        D n ∆ (D n).image (· + Pi.single 0 1)) ∧
      (∀ n, ¬ (D n ∆ (D n).image (· + Pi.single 0 1) ⊆ E n)) := by
  intro t x S D E
  have ht_pos (n : ℕ) (l : Fin 1) : 0 < t n l := Nat.succ_pos n
  have happrox (n : ℕ) := outer_inner_exact_boxUnion (ht_pos n) (x n) (S n)
  have hD_eq (n : ℕ) :
      D n = Finset.Icc (fun _ : Fin 1 ↦ 1 - ((n : ℤ) + 1) ^ 2) (fun _ ↦ ((n : ℤ) + 1) ^ 2) := by
    ext u; simp only [D, S, Finset.mem_biUnion, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_one,
      mem_gridBox_iff_int, t, x, Int.ceil_one]
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, hu1, hu2⟩
      have hm1 := mul_le_mul_of_nonneg_left hz1 (Int.natCast_nonneg (n + 1))
      have hm2 := mul_le_mul_of_nonneg_left (show z 0 + 1 ≤ (n : ℤ) + 1 by omega)
        (Int.natCast_nonneg (n + 1))
      push_cast at hm1 hm2 hu1 hu2; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hu1, hu2⟩
      let m : ℤ := (u 0 - 1) / ((n : ℤ) + 1); have hpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
      have hdiv := Int.mul_ediv_add_emod (u 0 - 1) ((n : ℤ) + 1)
      have hmod0 := Int.emod_nonneg (u 0 - 1) hpos.ne'
      have hmod1 := Int.emod_lt_of_pos (u 0 - 1) hpos
      refine ⟨fun _ ↦ m, ⟨(Int.le_ediv_iff_mul_le hpos).mpr (by nlinarith), ?_⟩,
        by push_cast; linarith, by push_cast; linarith⟩
      have : m < (n : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hpos).mpr (by nlinarith); dsimp only; omega
  have hD_card (n : ℕ) : (D n).card = (2 * n + 2) * (n + 1) := by
    rw [hD_eq n, card_fin1_Icc_int,
      show ((n : ℤ) + 1) ^ 2 + 1 - (1 - ((n : ℤ) + 1) ^ 2) =
        ((2 * n + 2) * (n + 1) : ℕ) by push_cast; ring, Int.toNat_natCast]
  have hreg : IsRegularLatticeSeq D := isRegularLatticeSeq_iff.mpr
    ⟨fun n _ ↦ 1 - ((n : ℤ) + 1) ^ 2, fun n _ ↦ ((n : ℤ) + 1) ^ 2, 1, zero_lt_one,
      fun n _ ↦ by dsimp; nlinarith [Int.natCast_nonneg n],
      fun m n hmn z hz ↦ by
        simp only [Finset.mem_Icc, Pi.le_def, Fin.forall_fin_one] at hz ⊢
        have : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn; exact ⟨by nlinarith, by nlinarith⟩,
      fun n ↦ (hD_eq n).subset, fun n ↦ by rw [hD_eq n, one_mul], by
        ext z; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, Pi.le_def,
          Fin.forall_fin_one, Set.mem_univ, iff_true]
        refine ⟨(z 0).natAbs, ?_, by nlinarith [Int.le_natAbs (a := z 0)]⟩
        nlinarith [neg_le.mp (Int.le_natAbs.trans_eq (by simp) : -z 0 ≤ ((z 0).natAbs : ℤ))]⟩
  have hgeom : IsBoxApproxGeometry D t x := isBoxApproxGeometry_iff.mpr
    ⟨hreg, ht_pos, fun n _ ↦ ⟨zero_lt_one, by dsimp [t, x]; norm_cast; omega⟩,
      tendstoCoordAtTop_iff.mpr fun _ ↦ ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).congr fun n ↦ by simp [t],
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos).atTop_add
          (tendsto_const_nhds (x := (2 : ℝ))))).congr fun n ↦ by
        rw [coordProdNat_def, Finset.prod_const, Finset.card_fin, pow_one, hD_card n]; push_cast
        field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity, show (2 * (n : ℝ) + 2) ≠ 0 by positivity],
      tendsto_const_nhds.congr fun n ↦ by
        rw [(happrox n).2.2.1, (happrox n).2.2.2, sub_self, zero_div]⟩
  have hE_empty (n : ℕ) :
      outerApprox (t n) (x n) (D n) \ innerApprox (t n) (x n) (D n) = ∅ ∧ E n = ∅ :=
    ⟨by rw [(happrox n).2.2.1, (happrox n).2.2.2, Finset.sdiff_self], by
      dsimp only [E]; rw [(happrox n).1, (happrox n).2.1, Finset.sdiff_self, Finset.biUnion_empty]⟩
  have hmem_sd (n : ℕ) :
      (fun _ : Fin 1 ↦ 1 - ((n : ℤ) + 1) ^ 2) ∈ D n ∆ (D n).image (· + Pi.single 0 1) := by
    rw [Finset.mem_symmDiff]; left
    refine ⟨by rw [hD_eq n, Finset.mem_Icc, Pi.le_def, Pi.le_def]
               exact ⟨fun _ ↦ le_rfl, fun _ ↦ by nlinarith [Int.natCast_nonneg n]⟩, fun him ↦ ?_⟩
    rcases Finset.mem_image.mp him with ⟨v, hvD, hv_eq⟩
    rw [hD_eq n, Finset.mem_Icc, Pi.le_def, Pi.le_def] at hvD
    have h0 := congrFun hv_eq 0; simp only [Pi.add_apply, Pi.single_eq_same] at h0
    linarith [hvD.1 0]
  exact ⟨hgeom, fun n ↦ ⟨(happrox n).2.2.1, (happrox n).2.2.2⟩, hE_empty, hmem_sd,
    fun n hsub ↦ Finset.notMem_empty _ ((hE_empty n).2 ▸ hsub (hmem_sd n))⟩

end Papers.arxiv_2301_10113
