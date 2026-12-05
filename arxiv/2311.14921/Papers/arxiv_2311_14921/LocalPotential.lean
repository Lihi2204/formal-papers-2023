module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng Xiong, Haiping Hu, "Graph
   Morphology of Non-Hermitian Bands", arXiv:2311.14921 (v1), https://arxiv.org/abs/2311.14921.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14921.Defs
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import PaperLib.Analysis.Polynomial.RootLocation
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Local Spectral Potential, Rescaled Spectra, and Harmonicity Outside the Spectral Graph

This module proves the foundational potential-theoretic results of Yuncheng Xiong and Haiping Hu,
*Graph Morphology of Non-Hermitian Bands* (`arXiv:2311.14921v1`), using only standard Lean axioms:

- Root-counting characterization of the rescaled spectrum and the intersection formula
  `G_H = ⋂_{R > 0} Sp(R)`.
- Circle averages of `log ‖z - w‖` and equivalence of the integral spectral potential and the
  local spectral potential for `|β_p(E)| < R < |β_{p+1}(E)|`, together with radius independence.
- Openness of `U \ G_H` (via Rouché's theorem) and harmonicity of `E ↦ Φ(E)` on `U \ G_H`
  (via Fubini's theorem and the converse mean-value property).
- Harmonicity of the finite-`N` Coulomb potential away from the eigenvalues.
- Non-vacuity witness on the symmetric Hatano-Nelson polynomial `X ^ 2 - C E * X + 1` at `E = 3`.
-/

public section

namespace Papers.arxiv_2311_14921

open Polynomial Complex Metric MeasureTheory Filter
open scoped Real Topology

/-! ### Root Counting and the Intersection Formula for the Spectral Graph -/

private lemma pairwise_le_getElem {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    L[i]'(lt_of_le_of_lt hij hj) ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hL i j (lt_of_le_of_lt hij hj) hj hlt

private lemma filter_take_lt {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) {R : ℝ} (hR : L[k - 1]'(by omega) < R) :
    (L.take k).filter (fun r => decide (r < R)) = L.take k := by
  rw [List.filter_eq_self]
  intro r hr
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  rw [List.length_take, Nat.min_eq_left hk] at hi
  rw [List.getElem_take, decide_eq_true_eq]
  exact lt_of_le_of_lt (pairwise_le_getElem hL (by omega) (by omega)) hR

private lemma filter_drop_lt {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) {R : ℝ} (hR : R ≤ L[k]) :
    (L.drop k).filter (fun r => decide (r < R)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r hr
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  rw [List.length_drop] at hi
  rw [List.getElem_drop, decide_eq_true_eq]
  exact not_lt.mpr (le_trans hR (pairwise_le_getElem hL (Nat.le_add_right k i) (by omega)))

private lemma filter_gt_eq_drop {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    {p : ℕ} (hp : 1 ≤ p) (hpL : p < L.length) {R : ℝ}
    (hlo : L[p - 1]'(by omega) < R) (hhi : R < L[p]) :
    L.filter (fun r => decide (R < r)) = L.drop p := by
  conv_lhs => rw [← List.take_append_drop p L]
  rw [List.filter_append]
  have h1 : (L.take p).filter (fun r => decide (R < r)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
    rw [List.length_take, Nat.min_eq_left (le_of_lt hpL)] at hi
    rw [List.getElem_take, decide_eq_true_eq]
    exact not_lt.mpr (le_of_lt (lt_of_le_of_lt (pairwise_le_getElem hL (by omega) (by omega)) hlo))
  have h2 : (L.drop p).filter (fun r => decide (R < r)) = L.drop p := by
    rw [List.filter_eq_self]
    intro r hr
    rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
    rw [List.length_drop] at hi
    rw [List.getElem_drop, decide_eq_true_eq]
    exact lt_of_lt_of_le hhi (pairwise_le_getElem hL (Nat.le_add_right p i) (by omega))
  rw [h1, h2, List.nil_append]

private lemma length_filter_lt_eq_iff {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    {p : ℕ} (hp : 1 ≤ p) (hpL : p < L.length) (R : ℝ) :
    (L.filter (fun r => decide (r < R))).length = p ↔
      L[p - 1]'(by omega) < R ∧ R ≤ L[p] := by
  constructor
  · intro hcard
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have hlen : (L.filter (fun r => decide (r < R))).length =
          ((L.take (p - 1)).filter (fun r => decide (r < R))).length := by
        conv_lhs => rw [← List.take_append_drop (p - 1) L]
        rw [List.filter_append, filter_drop_lt hL (by omega) hle, List.append_nil]
      have hle_len := List.length_filter_le (fun r => decide (r < R)) (L.take (p - 1))
      rw [List.length_take, Nat.min_eq_left (by omega)] at hle_len
      omega
    · by_contra hlt; push Not at hlt
      have hge : p + 1 ≤ (L.filter (fun r => decide (r < R))).length := by
        conv_rhs => rw [← List.take_append_drop (p + 1) L]
        rw [List.filter_append, List.length_append,
          filter_take_lt hL (by omega) (by omega) (by simpa using hlt),
          List.length_take, Nat.min_eq_left (by omega)]
        omega
      omega
  · rintro ⟨hlo, hhi⟩
    conv_lhs => rw [← List.take_append_drop p L]
    rw [List.filter_append, filter_take_lt hL hp (le_of_lt hpL) hlo,
      filter_drop_lt hL hpL hhi, List.append_nil, List.length_take,
      Nat.min_eq_left (le_of_lt hpL)]

private lemma card_filter_coe {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] :
    (Multiset.filter p (L : Multiset α)).card = (L.filter (fun x => decide (p x))).length := by
  change ((L.filter (fun x => decide (p x)) : List α) : Multiset α).card = _
  exact Multiset.coe_card _

private lemma card_roots_lt_eq_length_filter (P : ℂ[X]) (R : ℝ) :
    (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) P.roots).card =
      ((sortedRootNorms P).filter (fun r => decide (r < R))).length := by
  classical
  have h1 :
      (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) P.roots).card =
        ((P.roots.map fun z : ℂ => ‖z‖).filter (fun r : ℝ => r < R)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => Iff.rfl)
  rw [h1, ← sortedRootNorms_coe, card_filter_coe]

private lemma not_mem_sortedRootNorms_of_between {p : ℕ} {P : ℂ[X]} {R : ℝ}
    (hp : 1 ≤ p) (hdeg : p < P.natDegree)
    (hlo : nthRootNorm P (p - 1) < R) (hhi : R < nthRootNorm P p) :
    R ∉ sortedRootNorms P := by
  intro hmem
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hRi⟩
  have hp_len : p < (sortedRootNorms P).length := by rw [length_sortedRootNorms]; exact hdeg
  have hpm1_len : p - 1 < (sortedRootNorms P).length := by omega
  rw [nthRootNorm_eq_getElem hpm1_len] at hlo
  rw [nthRootNorm_eq_getElem hp_len] at hhi
  by_cases hip : i ≤ p - 1
  · have hle := pairwise_le_getElem (sortedRootNorms_pairwise P) hip hpm1_len; linarith
  · have hle := pairwise_le_getElem (sortedRootNorms_pairwise P) (by omega : p ≤ i) hi; linarith

/-- The number of roots of `P` (with multiplicity) inside the open disk `‖z‖ < R` equals `p`
if and only if `|β_p| < R ≤ |β_{p+1}|`. -/
theorem card_roots_lt_eq_iff {p : ℕ} {P : ℂ[X]} (hp : 1 ≤ p) (hdeg : p < P.natDegree) (R : ℝ) :
    (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) P.roots).card = p ↔
      nthRootNorm P (p - 1) < R ∧ R ≤ nthRootNorm P p := by
  have hpL : p < (sortedRootNorms P).length := by rw [length_sortedRootNorms]; exact hdeg
  have hpm1L : p - 1 < (sortedRootNorms P).length := by omega
  rw [card_roots_lt_eq_length_filter,
    length_filter_lt_eq_iff (sortedRootNorms_pairwise P) hp hpL R,
    nthRootNorm_eq_getElem hpm1L, nthRootNorm_eq_getElem hpL]

/-- `E` lies outside the rescaled spectrum `Sp(R)` if and only if `|β_p(E)| < R < |β_{p+1}(E)|`. -/
theorem not_mem_rescaledSpectrum_iff {p : ℕ} {P : ℂ → ℂ[X]} {E : ℂ}
    (hp : 1 ≤ p) (hdeg : p < (P E).natDegree) (R : ℝ) :
    E ∉ rescaledSpectrum p P R ↔
      nthRootNorm (P E) (p - 1) < R ∧ R < nthRootNorm (P E) p := by
  have hP0 : P E ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  rw [mem_rescaledSpectrum_iff]; push Not
  rw [card_roots_lt_eq_iff hp hdeg R]
  constructor
  · rintro ⟨hsph, hlo, hle⟩
    refine ⟨hlo, lt_of_le_of_ne hle fun hEq => ?_⟩
    have hmem : nthRootNorm (P E) p ∈ sortedRootNorms (P E) :=
      nthRootNorm_mem_sortedRootNorms (by rw [length_sortedRootNorms]; exact hdeg)
    rw [← hEq, mem_sortedRootNorms_iff hP0] at hmem
    rcases hmem with ⟨z, hzroot, hznorm⟩
    exact hsph z (by simpa [Metric.mem_sphere] using hznorm) hzroot
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun z hz heval => ?_, hlo, le_of_lt hhi⟩
    exact not_mem_sortedRootNorms_of_between hp hdeg hlo hhi
      ((mem_sortedRootNorms_iff hP0).mpr ⟨z, heval, by simpa [Metric.mem_sphere] using hz⟩)

/-- `E` lies outside the spectral graph if and only if there exists a radius `R > 0` separating
the `p`-th and `(p + 1)`-th root moduli. -/
theorem not_mem_spectralGraph_iff_exists_radius {p : ℕ} {P : ℂ → ℂ[X]} {E : ℂ}
    (hp : 1 ≤ p) (hdeg : p < (P E).natDegree) :
    E ∉ spectralGraph p P ↔
      ∃ R : ℝ, 0 < R ∧ nthRootNorm (P E) (p - 1) < R ∧ R < nthRootNorm (P E) p := by
  rw [mem_spectralGraph_iff, inSpectralGraph_iff]
  have hmono : nthRootNorm (P E) (p - 1) ≤ nthRootNorm (P E) p :=
    nthRootNorm_mono (P E) (Nat.sub_le p 1) (by rw [length_sortedRootNorms]; exact hdeg)
  constructor
  · intro hnot
    have hlt : nthRootNorm (P E) (p - 1) < nthRootNorm (P E) p :=
      lt_of_le_of_ne hmono fun heq => hnot ⟨hp, hdeg, heq⟩
    rcases exists_between hlt with ⟨R, hlo, hhi⟩
    exact ⟨R, lt_of_le_of_lt (nthRootNorm_nonneg (P E) (p - 1)) hlo, hlo, hhi⟩
  · rintro ⟨_, _, hlo, hhi⟩ ⟨_, _, heq⟩; linarith

/-- The spectral graph is the intersection of the rescaled spectra over all positive radii `R`. -/
theorem spectralGraph_eq_iInter_rescaledSpectrum {p : ℕ} {P : ℂ → ℂ[X]}
    (hp : 1 ≤ p) (hdeg : ∀ E, p < (P E).natDegree) :
    spectralGraph p P = ⋂ R ∈ Set.Ioi (0 : ℝ), rescaledSpectrum p P R := by
  ext E
  rw [Set.mem_iInter₂, ← not_iff_not]; push Not
  rw [not_mem_spectralGraph_iff_exists_radius hp (hdeg E)]
  exact ⟨fun ⟨R, hR, hlo, hhi⟩ =>
      ⟨R, hR, (not_mem_rescaledSpectrum_iff hp (hdeg E) R).mpr ⟨hlo, hhi⟩⟩,
    fun ⟨R, hR, hnot⟩ => ⟨R, hR, (not_mem_rescaledSpectrum_iff hp (hdeg E) R).mp hnot⟩⟩

/-! ### Circle Averages and the Local Spectral Potential -/

/-- For `‖w‖ < R`, the circle average of `z ↦ log ‖z - w‖` on `|z| = R` equals `log R`. -/
theorem circleAverage_log_norm_sub_of_lt {R : ℝ} {w : ℂ} (hR : 0 < R) (hw : ‖w‖ < R) :
    Real.circleAverage (fun z : ℂ => Real.log ‖z - w‖) 0 R = Real.log R := by
  apply circleAverage_log_norm_sub_const_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR]
  exact le_of_lt hw

/-- For `R < ‖w‖`, the circle average of `z ↦ log ‖z - w‖` on `|z| = R` equals `log ‖w‖`. -/
theorem circleAverage_log_norm_sub_of_gt {R : ℝ} {w : ℂ} (hR : 0 < R) (hw : R < ‖w‖) :
    Real.circleAverage (fun z : ℂ => Real.log ‖z - w‖) 0 R = Real.log ‖w‖ := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne', zero_sub, norm_neg]
  have h1 : 1 ≤ R⁻¹ * ‖w‖ := (one_le_inv_mul₀ hR).mpr (le_of_lt hw)
  rw [Real.posLog_eq_log (by rw [abs_of_pos (lt_of_lt_of_le zero_lt_one h1)]; exact h1),
    Real.log_mul (inv_ne_zero hR.ne') (ne_of_gt (lt_trans hR hw)), Real.log_inv]
  ring

private lemma circleIntegrable_log_norm_sub {R : ℝ} {w : ℂ} (hR : 0 < R) (hne : ‖w‖ ≠ R) :
    CircleIntegrable (fun z : ℂ => Real.log ‖z - w‖) 0 R := by
  refine ContinuousOn.circleIntegrable (le_of_lt hR)
    ((continuous_id.sub continuous_const).norm.continuousOn.log fun z hz => ?_)
  rw [Metric.mem_sphere, dist_zero_right] at hz
  change ‖z - w‖ ≠ 0
  rw [norm_ne_zero_iff, sub_ne_zero]
  intro hzw; exact hne (hzw ▸ hz)

private lemma sum_ite_fin {α M : Type*} [AddCommMonoid M] (L : List α) (p : α → Prop)
    [DecidablePred p] (f : α → M) :
    (∑ i : Fin L.length, if p L[i] then f L[i] else 0) =
      ((L.filter (fun x => decide (p x))).map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.filter_cons]
    by_cases h : p a
    · simp only [Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, h, ↓reduceIte, decide_true, List.map_cons,
        List.sum_cons]
      exact congrArg (f a + ·) ih
    · simp only [Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, h, ↓reduceIte, decide_false, Bool.false_eq_true,
        zero_add]
      exact ih

private lemma sum_log_roots_gt_eq_drop {p : ℕ} {P : ℂ[X]} {R : ℝ}
    (hp : 1 ≤ p) (hdeg : p < P.natDegree)
    (hlo : nthRootNorm P (p - 1) < R) (hhi : R < nthRootNorm P p)
    {L : List ℂ} (hL : (L : Multiset ℂ) = P.roots) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin L.length => R < ‖L[i]‖), Real.log ‖L[i]‖) =
      (((sortedRootNorms P).drop p).map Real.log).sum := by
  classical
  have hpL : p < (sortedRootNorms P).length := by rw [length_sortedRootNorms]; exact hdeg
  have hpm1L : p - 1 < (sortedRootNorms P).length := by omega
  rw [nthRootNorm_eq_getElem hpm1L] at hlo; rw [nthRootNorm_eq_getElem hpL] at hhi
  have hsorted_filter :
      (sortedRootNorms P).filter (fun r => decide (R < r)) = (sortedRootNorms P).drop p :=
    filter_gt_eq_drop (sortedRootNorms_pairwise P) hp hpL hlo hhi
  have hmult :
      (((L.map fun w : ℂ => ‖w‖).filter (fun r => decide (R < r))) : Multiset ℝ) =
        (((sortedRootNorms P).drop p) : Multiset ℝ) := by
    rw [← hsorted_filter]
    change Multiset.filter (fun r => R < r) (Multiset.map (fun w : ℂ => ‖w‖) (L : Multiset ℂ)) =
      Multiset.filter (fun r => R < r) (sortedRootNorms P : Multiset ℝ)
    rw [hL, sortedRootNorms_coe]
  rw [Finset.sum_filter, sum_ite_fin L (fun w : ℂ => R < ‖w‖) (fun w => Real.log ‖w‖)]
  have hmap : ((L.filter (fun w => decide (R < ‖w‖))).map (fun w => Real.log ‖w‖)).sum =
      ((((L.map fun w : ℂ => ‖w‖).filter (fun r => decide (R < r))).map Real.log)).sum := by
    rw [List.filter_map, List.map_map]; rfl
  rw [hmap, ← Multiset.sum_coe, ← Multiset.sum_coe]
  exact congrArg (fun m : Multiset ℝ => (m.map Real.log).sum) hmult

/-- For `|β_p| < R < |β_{p+1}|`, the integral spectral potential equals the local spectral
potential. -/
theorem integralPotential_eq_localPotential {p : ℕ} {P : ℂ[X]} {R : ℝ}
    (hp : 1 ≤ p) (hdeg : p < P.natDegree) (hR : 0 < R)
    (hlo : nthRootNorm P (p - 1) < R) (hhi : R < nthRootNorm P p) :
    integralPotential p P R = localPotential p P := by
  classical
  have hP0 : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hfac : C P.leadingCoeff * (P.roots.map fun w => X - C w).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := P))
  obtain ⟨L, hL⟩ : ∃ L : List ℂ, (L : Multiset ℂ) = P.roots := Quot.exists_rep P.roots
  have hnorm_ne : ∀ i : Fin L.length, ‖L[i]‖ ≠ R := fun i hEq => by
    have hmem_roots : L[i] ∈ P.roots := hL ▸ Multiset.mem_coe.mpr (List.getElem_mem i.isLt)
    exact not_mem_sortedRootNorms_of_between hp hdeg hlo hhi
      ((mem_sortedRootNorms_iff hP0).mpr ⟨L[i], (Polynomial.mem_roots hP0).mp hmem_roots, hEq⟩)
  have heval : ∀ z : ℂ, P.eval z = P.leadingCoeff * ∏ i : Fin L.length, (z - L[i]) := fun z => by
    conv_lhs => rw [← hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, ← hL]
    change P.leadingCoeff * ((((L.map fun w => X - C w).map (Polynomial.eval z)) : List ℂ) :
      Multiset ℂ).prod = _
    rw [Multiset.prod_coe, ← List.prod_ofFn]
    congr 1; apply congrArg List.prod
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  have hcongr : Set.EqOn
      (fun z : ℂ => Real.log ‖z ^ (-(p : ℤ)) * P.eval z‖)
      (fun z : ℂ => (Real.log ‖P.leadingCoeff‖ - (p : ℝ) * Real.log R) +
        ∑ i : Fin L.length, Real.log ‖z - L[i]‖)
      (Metric.sphere 0 |R|) := by
    intro z hz
    dsimp only
    rw [abs_of_pos hR, Metric.mem_sphere, dist_zero_right] at hz
    have hprod_ne : ∀ i : Fin L.length, ‖z - L[i]‖ ≠ 0 := fun i h0 =>
      hnorm_ne i ((sub_eq_zero.mp (norm_eq_zero.mp h0)) ▸ hz)
    have hprod_ne0 : (∏ i : Fin L.length, ‖z - L[i]‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hprod_ne i
    rw [heval z, norm_mul, norm_mul, norm_zpow, hz, norm_prod,
      Real.log_mul (by positivity) (mul_ne_zero (norm_ne_zero_iff.mpr hlc) hprod_ne0),
      Real.log_mul (norm_ne_zero_iff.mpr hlc) hprod_ne0,
      Real.log_zpow, Real.log_prod fun i _ => hprod_ne i]
    push_cast; ring
  rw [integralPotential_def, Real.circleAverage_congr_sphere hcongr]
  have hint_each : ∀ i : Fin L.length, CircleIntegrable (fun z : ℂ => Real.log ‖z - L[i]‖) 0 R :=
    fun i => circleIntegrable_log_norm_sub hR (hnorm_ne i)
  have hint_sum : CircleIntegrable (fun z : ℂ => ∑ i : Fin L.length, Real.log ‖z - L[i]‖) 0 R := by
    have h := CircleIntegrable.sum (s := (Finset.univ : Finset (Fin L.length)))
      (f := fun i z => Real.log ‖z - L[i]‖) fun i _ => hint_each i
    convert h using 1; ext z; simp
  rw [Real.circleAverage_fun_add (circleIntegrable_const _ 0 R) hint_sum,
    Real.circleAverage_const, Real.circleAverage_fun_sum fun i _ => hint_each i]
  have hsplit :
      (∑ i : Fin L.length, Real.circleAverage (fun z : ℂ => Real.log ‖z - L[i]‖) 0 R) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin L.length => ‖L[i]‖ < R),
            Real.circleAverage (fun z : ℂ => Real.log ‖z - L[i]‖) 0 R) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin L.length => R < ‖L[i]‖),
            Real.circleAverage (fun z : ℂ => Real.log ‖z - L[i]‖) 0 R) := by
    rw [← Finset.sum_union]
    · congr 1; ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]; exact lt_or_gt_of_ne (hnorm_ne i)
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
  have hcard_lt : (Finset.univ.filter (fun i : Fin L.length => ‖L[i]‖ < R)).card = p := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter,
      sum_ite_fin L (fun w : ℂ => ‖w‖ < R) (fun _ => (1 : ℕ))]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    have h2 : (L.filter (fun w => decide (‖w‖ < R))).length =
        (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) P.roots).card := by
      rw [← hL, card_filter_coe]
    rw [h2, (card_roots_lt_eq_iff hp hdeg R).mpr ⟨hlo, le_of_lt hhi⟩]
  rw [hsplit,
    Finset.sum_congr rfl fun i hi =>
      circleAverage_log_norm_sub_of_lt hR (Finset.mem_filter.mp hi).2,
    Finset.sum_const, nsmul_eq_mul, hcard_lt,
    Finset.sum_congr rfl fun i hi =>
      circleAverage_log_norm_sub_of_gt hR (Finset.mem_filter.mp hi).2,
    sum_log_roots_gt_eq_drop hp hdeg hlo hhi hL, localPotential_def]
  ring

/-- The integral spectral potential is independent of the choice of radius `R` in the open
interval `(|β_p|, |β_{p+1}|)`. -/
theorem integralPotential_indep_radius {p : ℕ} {P : ℂ[X]} {R₁ R₂ : ℝ}
    (hp : 1 ≤ p) (hdeg : p < P.natDegree)
    (hR₁ : 0 < R₁) (hlo₁ : nthRootNorm P (p - 1) < R₁) (hhi₁ : R₁ < nthRootNorm P p)
    (hR₂ : 0 < R₂) (hlo₂ : nthRootNorm P (p - 1) < R₂) (hhi₂ : R₂ < nthRootNorm P p) :
    integralPotential p P R₁ = integralPotential p P R₂ := by
  rw [integralPotential_eq_localPotential hp hdeg hR₁ hlo₁ hhi₁,
    integralPotential_eq_localPotential hp hdeg hR₂ hlo₂ hhi₂]

/-! ### Openness and Harmonicity Outside the Spectral Graph -/

private lemma eval_eq_sum_range_of_natDegree_eq {P : ℂ[X]} {N : ℕ} (hdeg : P.natDegree = N)
    (z : ℂ) : P.eval z = ∑ k ∈ Finset.range (N + 1), P.coeff k * z ^ k := by
  rw [Polynomial.eval_eq_sum_range, hdeg]

private lemma analyticOnNhd_poly_eval (Q : ℂ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => Q.eval z) s := by
  intro z _
  have hsum : AnalyticAt ℂ
      (fun w : ℂ => ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * w ^ k) z :=
    Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analyticAt_id.pow k)
  exact hsum.congr (Filter.Eventually.of_forall fun w => (Q.eval_eq_sum_range w).symm)

private lemma exists_radius_closedBall_subset {p N : ℕ} {P : ℂ → ℂ[X]} {U : Set ℂ}
    (hU : IsOpen U) (hp : 1 ≤ p) (hpN : p < N)
    (hdeg : ∀ E ∈ U, (P E).natDegree = N)
    (hcoeff : ∀ k ≤ N, AnalyticOnNhd ℂ (fun E => (P E).coeff k) U)
    {E₀ : ℂ} (hE₀ : E₀ ∈ U \ spectralGraph p P) :
    ∃ R > 0, ∃ δ > 0,
      Metric.closedBall E₀ δ ⊆ U ∧
      (∀ E ∈ Metric.closedBall E₀ δ, ∀ z ∈ Metric.sphere (0 : ℂ) R, (P E).eval z ≠ 0) ∧
      (∀ E ∈ Metric.closedBall E₀ δ,
        nthRootNorm (P E) (p - 1) < R ∧ R < nthRootNorm (P E) p) := by
  have hE₀U : E₀ ∈ U := hE₀.1
  have hdeg₀ : p < (P E₀).natDegree := by rw [hdeg E₀ hE₀U]; exact hpN
  rcases (not_mem_spectralGraph_iff_exists_radius hp hdeg₀).mp hE₀.2 with ⟨R, hR, hlo₀, hhi₀⟩
  have hnotRes₀ := (not_mem_rescaledSpectrum_iff hp hdeg₀ R).mpr ⟨hlo₀, hhi₀⟩
  rw [mem_rescaledSpectrum_iff] at hnotRes₀
  have hsph₀ : ∀ z ∈ Metric.sphere (0 : ℂ) R, (P E₀).eval z ≠ 0 :=
    fun z hz hev => hnotRes₀ (Or.inl ⟨z, hz, hev⟩)
  have hcard₀ :
      (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) (P E₀).roots).card = p :=
    (card_roots_lt_eq_iff hp hdeg₀ R).mpr ⟨hlo₀, le_of_lt hhi₀⟩
  have hne : (Metric.sphere (0 : ℂ) R).Nonempty := ⟨(R : ℂ), by simp [abs_of_pos hR]⟩
  rcases (isCompact_sphere (0 : ℂ) R).exists_isMinOn hne
      (P E₀).continuous.norm.continuousOn with ⟨z_min, hz_min, hmin⟩
  set m : ℝ := ‖(P E₀).eval z_min‖
  have hm : 0 < m := norm_pos_iff.mpr (hsph₀ z_min hz_min)
  let g : ℂ → ℝ := fun E =>
    ∑ k ∈ Finset.range (N + 1), ‖(P E₀).coeff k - (P E).coeff k‖ * R ^ k
  have hg_cont : ContinuousAt g E₀ := by
    have hstep : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ N) →
        ContinuousAt (fun E => ∑ k ∈ s, ‖(P E₀).coeff k - (P E).coeff k‖ * R ^ k) E₀ := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        have ha : ContinuousAt (fun E => (P E).coeff a) E₀ :=
          (hcoeff a (hs a (Finset.mem_insert_self a t)) E₀ hE₀U).continuousAt
        exact (((continuousAt_const.sub ha).norm).mul continuousAt_const).add
          (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
    exact hstep _ fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdiff_le : ∀ E ∈ U, ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖(P E₀).eval z - (P E).eval z‖ ≤ g E := by
    intro E hEU z hz
    have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
    rw [eval_eq_sum_range_of_natDegree_eq (hdeg E₀ hE₀U),
      eval_eq_sum_range_of_natDegree_eq (hdeg E hEU), ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range (N + 1), ((P E₀).coeff k * z ^ k - (P E).coeff k * z ^ k)‖
        ≤ ∑ k ∈ Finset.range (N + 1), ‖(P E₀).coeff k * z ^ k - (P E).coeff k * z ^ k‖ :=
          norm_sum_le _ _
      _ = g E := Finset.sum_congr rfl fun k _ => by rw [← sub_mul, norm_mul, norm_pow, hzn]
  have hg_nhds : {E | g E < m} ∈ 𝓝 E₀ :=
    hg_cont.eventually (Iio_mem_nhds (by simpa [g] using hm))
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hE₀U) hg_nhds) with ⟨ε, hε, hball⟩
  refine ⟨R, hR, ε / 2, half_pos hε,
    fun E hE => (hball (Metric.closedBall_subset_ball (half_lt_self hε) hE)).1, ?_, ?_⟩
  · intro E hE z hz hev
    have hmem := hball (Metric.closedBall_subset_ball (half_lt_self hε) hE)
    have h1 := hdiff_le E hmem.1 z hz
    have hm_le : m ≤ ‖(P E₀).eval z‖ := hmin hz
    have hgE : g E < m := hmem.2
    rw [hev, sub_zero] at h1
    linarith
  · intro E hE
    have hmem := hball (Metric.closedBall_subset_ball (half_lt_self hε) hE)
    have hdegE : p < (P E).natDegree := by rw [hdeg E hmem.1]; exact hpN
    have hP₀_ne : P E₀ ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg₀; omega
    have hPE_ne : P E ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdegE; omega
    have hrc : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖(P E₀).eval z - (P E).eval z‖ < ‖(P E₀).eval z‖ := fun z hz =>
      lt_of_le_of_lt (hdiff_le E hmem.1 z hz) (lt_of_lt_of_le hmem.2 (hmin hz))
    have hrouche := TauCeti.rouche (c := (0 : ℂ)) (R := R)
      (analyticOnNhd_poly_eval (P E₀) _) (analyticOnNhd_poly_eval (P E) _) hrc
    rw [Polynomial.finsum_analyticOrderNatAt_eval_ball hP₀_ne 0 R,
      Polynomial.finsum_analyticOrderNatAt_eval_ball hPE_ne 0 R] at hrouche
    have hcardE :
        (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) (P E).roots).card = p := by
      have h1 :
          (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) (P E).roots).card =
            ((P E).roots.filter fun z => dist z 0 < R).card :=
        congrArg Multiset.card (Multiset.filter_congr fun z _ => by simp [dist_zero_right])
      have h2 :
          (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) (P E₀).roots).card =
            ((P E₀).roots.filter fun z => dist z 0 < R).card :=
        congrArg Multiset.card (Multiset.filter_congr fun z _ => by simp [dist_zero_right])
      rw [h1, ← hrouche, ← h2, hcard₀]
    have hsphE : ∀ z ∈ Metric.sphere (0 : ℂ) R, (P E).eval z ≠ 0 := fun z hz hev => by
      have hlt := hrc z hz; rw [hev, sub_zero] at hlt; exact lt_irrefl _ hlt
    exact (not_mem_rescaledSpectrum_iff hp hdegE R).mp (by
      rw [mem_rescaledSpectrum_iff]; push Not; exact ⟨hsphE, hcardE⟩)

/-- For an analytic family of constant-degree polynomials on an open set `U`, the complement
`U \ spectralGraph p P` is open. -/
theorem isOpen_compl_spectralGraph {p N : ℕ} {P : ℂ → ℂ[X]} {U : Set ℂ}
    (hU : IsOpen U) (hp : 1 ≤ p) (hpN : p < N)
    (hdeg : ∀ E ∈ U, (P E).natDegree = N)
    (hcoeff : ∀ k ≤ N, AnalyticOnNhd ℂ (fun E => (P E).coeff k) U) :
    IsOpen (U \ spectralGraph p P) := by
  rw [Metric.isOpen_iff]
  intro E₀ hE₀
  rcases exists_radius_closedBall_subset hU hp hpN hdeg hcoeff hE₀ with
    ⟨R, hR, δ, hδ, hsubU, _, hsep⟩
  refine ⟨δ, hδ, fun E hE => ?_⟩
  have hEc := Metric.ball_subset_closedBall hE
  refine ⟨hsubU hEc, (not_mem_spectralGraph_iff_exists_radius hp ?_).mpr ⟨R, hR, hsep E hEc⟩⟩
  rw [hdeg E (hsubU hEc)]; exact hpN

private lemma continuousOn_log_norm_integrand {p N : ℕ} {P : ℂ → ℂ[X]} {U : Set ℂ}
    {R δ : ℝ} {E₀ : ℂ} (hR : 0 < R)
    (hdeg : ∀ E ∈ U, (P E).natDegree = N)
    (hcoeff : ∀ k ≤ N, AnalyticOnNhd ℂ (fun E => (P E).coeff k) U)
    (hsubU : Metric.closedBall E₀ δ ⊆ U)
    (hsph : ∀ E ∈ Metric.closedBall E₀ δ, ∀ z ∈ Metric.sphere (0 : ℂ) R, (P E).eval z ≠ 0) :
    ContinuousOn
      (fun x : ℂ × ℝ =>
        Real.log ‖(circleMap 0 R x.2) ^ (-(p : ℤ)) * (P x.1).eval (circleMap 0 R x.2)‖)
      (Metric.closedBall E₀ δ ×ˢ Set.univ) := by
  have hF_cont : ContinuousOn
      (fun x : ℂ × ℝ => (P x.1).eval (circleMap 0 R x.2))
      (Metric.closedBall E₀ δ ×ˢ Set.univ) := by
    refine ContinuousOn.congr ?_ fun x hx =>
      eval_eq_sum_range_of_natDegree_eq (hdeg x.1 (hsubU hx.1)) _
    have hstep : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ N) →
        ContinuousOn (fun x : ℂ × ℝ => ∑ k ∈ s, (P x.1).coeff k * (circleMap 0 R x.2) ^ k)
          (Metric.closedBall E₀ δ ×ˢ Set.univ) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        have ha : ContinuousOn (fun E => (P E).coeff a) (Metric.closedBall E₀ δ) :=
          (hcoeff a (hs a (Finset.mem_insert_self a t))).continuousOn.mono hsubU
        have h1 : ContinuousOn (fun x : ℂ × ℝ => (P x.1).coeff a)
            (Metric.closedBall E₀ δ ×ˢ Set.univ) :=
          ha.comp continuous_fst.continuousOn fun _ hx => hx.1
        have h2 : ContinuousOn (fun x : ℂ × ℝ => (circleMap 0 R x.2) ^ a)
            (Metric.closedBall E₀ δ ×ˢ Set.univ) :=
          (((continuous_circleMap 0 R).comp continuous_snd).pow a).continuousOn
        exact (h1.mul h2).add (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
    exact hstep _ fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hz_cont : ContinuousOn (fun x : ℂ × ℝ => (circleMap 0 R x.2) ^ (-(p : ℤ)))
      (Metric.closedBall E₀ δ ×ˢ Set.univ) :=
    ContinuousOn.zpow₀ ((continuous_circleMap 0 R).comp continuous_snd).continuousOn _
      fun _ _ => Or.inl (circleMap_ne_center hR.ne')
  refine (hz_cont.mul hF_cont).norm.log fun x hx => ?_
  rw [norm_ne_zero_iff]
  exact mul_ne_zero (zpow_ne_zero _ (circleMap_ne_center hR.ne'))
    (hsph x.1 hx.1 (circleMap 0 R x.2) (circleMap_mem_sphere 0 (le_of_lt hR) x.2))

private lemma analyticAt_eval_family {N : ℕ} {P : ℂ → ℂ[X]} {U : Set ℂ}
    (hU : IsOpen U) (hdeg : ∀ E ∈ U, (P E).natDegree = N)
    (hcoeff : ∀ k ≤ N, AnalyticOnNhd ℂ (fun E => (P E).coeff k) U)
    {E : ℂ} (hE : E ∈ U) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => (P w).eval z) E := by
  have hsum : AnalyticAt ℂ
      (fun w : ℂ => ∑ k ∈ Finset.range (N + 1), (P w).coeff k * z ^ k) E :=
    Finset.analyticAt_fun_sum _ fun k hk =>
      (hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) E hE).mul analyticAt_const
  refine hsum.congr ?_
  filter_upwards [hU.mem_nhds hE] with w hw
  exact (eval_eq_sum_range_of_natDegree_eq (hdeg w hw) z).symm

private lemma setAverage_ball_intervalIntegral_eq {F : ℂ → ℝ → ℝ} {E₀ : ℂ} {r : ℝ} (hr0 : 0 < r)
    (hcont : ContinuousOn (Function.uncurry F) (Metric.closedBall E₀ r ×ˢ Set.Icc (0 : ℝ) (2 * π)))
    (hharm : ∀ θ : ℝ, InnerProductSpace.HarmonicOnNhd (fun E => F E θ) (Metric.closedBall E₀ r)) :
    (⨍ E in Metric.ball E₀ r, ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F E θ) ∂(volume : Measure ℂ)) =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F E₀ θ := by
  rw [MeasureTheory.setAverage_eq, smul_eq_mul, MeasureTheory.integral_const_mul]
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall E₀ r) :=
    isCompact_Icc.prod (isCompact_closedBall E₀ r)
  have hcont_swap : ContinuousOn (Function.uncurry fun θ E => F E θ)
      (Set.Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall E₀ r) :=
    hcont.comp continuous_swap.continuousOn fun _ hx => ⟨hx.2, hx.1⟩
  have hint_comp : IntegrableOn (Function.uncurry fun θ E => F E θ)
      (Set.Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall E₀ r) (volume : Measure (ℝ × ℂ)) :=
    hcont_swap.integrableOn_compact hcomp
  have hsub_prod : Set.uIoc (0 : ℝ) (2 * π) ×ˢ Metric.ball E₀ r ⊆
      Set.Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall E₀ r := by
    refine Set.prod_mono ?_ Metric.ball_subset_closedBall
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact Set.Ioc_subset_Icc_self
  have hprod_int : Integrable (Function.uncurry fun θ E => F E θ)
      (((volume : Measure ℝ).restrict (Set.uIoc 0 (2 * π))).prod
        ((volume : Measure ℂ).restrict (Metric.ball E₀ r))) := by
    have h := hint_comp.mono_set hsub_prod
    rwa [IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.prod_restrict] at h
  have hswap := MeasureTheory.intervalIntegral_integral_swap hprod_int
  rw [← hswap, ← mul_assoc, mul_comm ((volume : Measure ℂ).real (Metric.ball E₀ r))⁻¹,
    mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have havg : ((volume : Measure ℂ).real (Metric.ball E₀ r))⁻¹ *
      ∫ E in Metric.ball E₀ r, F E θ ∂(volume : Measure ℂ) =
      ⨍ E in Metric.ball E₀ r, F E θ ∂(volume : Measure ℂ) := by
    rw [MeasureTheory.setAverage_eq, smul_eq_mul]
  rw [havg]
  exact (hharm θ).setAverage_ball_eq hr0

/-- For an analytic family of constant-degree polynomials on an open set `U`, the local spectral
potential `E ↦ localPotential p (P E)` is harmonic on `U \ spectralGraph p P`. -/
theorem harmonicOnNhd_localPotential {p N : ℕ} {P : ℂ → ℂ[X]} {U : Set ℂ}
    (hU : IsOpen U) (hp : 1 ≤ p) (hpN : p < N)
    (hdeg : ∀ E ∈ U, (P E).natDegree = N)
    (hcoeff : ∀ k ≤ N, AnalyticOnNhd ℂ (fun E => (P E).coeff k) U) :
    InnerProductSpace.HarmonicOnNhd (fun E => localPotential p (P E))
      (U \ spectralGraph p P) := by
  have hopen := isOpen_compl_spectralGraph hU hp hpN hdeg hcoeff
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := (volume : Measure ℂ)) hopen ?_ ?_
  · intro E₀ hE₀
    rcases exists_radius_closedBall_subset hU hp hpN hdeg hcoeff hE₀ with
      ⟨R, hR, δ, hδ, hsubU, hsph, hsep⟩
    let Φ : ℂ → ℝ → ℝ := fun E θ =>
      Real.log ‖(circleMap 0 R θ) ^ (-(p : ℤ)) * (P E).eval (circleMap 0 R θ)‖
    have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Metric.closedBall E₀ δ ×ˢ Set.univ) :=
      continuousOn_log_norm_integrand hR hdeg hcoeff hsubU hsph
    have hmap : Continuous (fun q : Metric.closedBall E₀ δ × ℝ => (q.1.1, q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hcont_un : Continuous (Function.uncurry fun (x : Metric.closedBall E₀ δ) θ => Φ x.1 θ) :=
      hΦ_cont.comp_continuous hmap fun q => ⟨q.1.2, Set.mem_univ q.2⟩
    have hcont_sub :
        Continuous (fun x : Metric.closedBall E₀ δ => ∫ θ in (0 : ℝ)..2 * π, Φ x.1 θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_un 0 (2 * π)
    have hcont_at : ContinuousAt
        (fun E : ℂ => (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Φ E θ) E₀ :=
      (continuousOn_const.mul (continuousOn_iff_continuous_domRestrict.mpr hcont_sub)).continuousAt
        (Metric.closedBall_mem_nhds E₀ hδ)
    have heq_nhds :
        (fun E => localPotential p (P E)) =ᶠ[𝓝 E₀]
          (fun E => (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Φ E θ) := by
      filter_upwards [Metric.closedBall_mem_nhds E₀ hδ] with E hE
      have hdegE : p < (P E).natDegree := by rw [hdeg E (hsubU hE)]; exact hpN
      rw [← integralPotential_eq_localPotential hp hdegE hR (hsep E hE).1 (hsep E hE).2,
        integralPotential_def, Real.circleAverage_def, smul_eq_mul]
    exact (hcont_at.congr heq_nhds.symm).continuousWithinAt
  · intro E₀ hE₀
    rcases exists_radius_closedBall_subset hU hp hpN hdeg hcoeff hE₀ with
      ⟨R, hR, δ, hδ, hsubU, hsph, hsep⟩
    let Φ : ℂ → ℝ → ℝ := fun E θ =>
      Real.log ‖(circleMap 0 R θ) ^ (-(p : ℤ)) * (P E).eval (circleMap 0 R θ)‖
    have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Metric.closedBall E₀ δ ×ˢ Set.univ) :=
      continuousOn_log_norm_integrand hR hdeg hcoeff hsubU hsph
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hball_sub := Metric.closedBall_subset_closedBall (le_of_lt hr.2) (x := E₀)
    have hloc_eq : ∀ E ∈ Metric.closedBall E₀ r,
        localPotential p (P E) = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Φ E θ := fun E hE => by
      have hEδ := hball_sub hE
      have hdegE : p < (P E).natDegree := by rw [hdeg E (hsubU hEδ)]; exact hpN
      rw [← integralPotential_eq_localPotential hp hdegE hR (hsep E hEδ).1 (hsep E hEδ).2,
        integralPotential_def, Real.circleAverage_def, smul_eq_mul]
    rw [MeasureTheory.setAverage_congr_fun measurableSet_ball
        (Filter.Eventually.of_forall fun E hE => hloc_eq E (Metric.ball_subset_closedBall hE)),
      hloc_eq E₀ (Metric.mem_closedBall_self (le_of_lt hr.1))]
    refine setAverage_ball_intervalIntegral_eq hr.1
      (hΦ_cont.mono (Set.prod_mono hball_sub (Set.subset_univ _))) ?_
    intro θ E hE
    have hEδ := hball_sub hE
    have han : AnalyticAt ℂ
        (fun w : ℂ => (circleMap 0 R θ) ^ (-(p : ℤ)) * (P w).eval (circleMap 0 R θ)) E :=
      analyticAt_const.mul (analyticAt_eval_family hU hdeg hcoeff (hsubU hEδ) (circleMap 0 R θ))
    have hne : (circleMap 0 R θ) ^ (-(p : ℤ)) * (P E).eval (circleMap 0 R θ) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ (circleMap_ne_center hR.ne'))
        (hsph E hEδ (circleMap 0 R θ) (circleMap_mem_sphere 0 (le_of_lt hR) θ))
    exact han.harmonicAt_log_norm hne

/-! ### Finite-`N` Coulomb Potential -/

/-- The finite-size Coulomb spectral potential associated to `N` eigenvalues `ev : Fin N → ℂ`:
`Φ_N(E) = (1 / N) ∑_{n=1}^N log ‖E_n - E‖`. -/
noncomputable def coulombPotential {N : ℕ} (ev : Fin N → ℂ) (E : ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log ‖ev n - E‖

lemma coulombPotential_def {N : ℕ} (ev : Fin N → ℂ) (E : ℂ) :
    coulombPotential ev E = (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log ‖ev n - E‖ := by
  rfl

/-- The finite-`N` Coulomb potential is harmonic away from all eigenvalues `ev n`. -/
theorem harmonicOnNhd_coulombPotential {N : ℕ} (ev : Fin N → ℂ) :
    InnerProductSpace.HarmonicOnNhd (coulombPotential ev) {E : ℂ | ∀ n : Fin N, E ≠ ev n} := by
  have hsum : InnerProductSpace.HarmonicOnNhd
      (fun E : ℂ => ∑ n : Fin N, Real.log ‖ev n - E‖) {E : ℂ | ∀ n : Fin N, E ≠ ev n} :=
    InnerProductSpace.HarmonicOnNhd.sum fun n _ E hE =>
      (analyticAt_const.sub analyticAt_id).harmonicAt_log_norm (sub_ne_zero.mpr (hE n).symm)
  have heq : coulombPotential ev = (N : ℝ)⁻¹ • fun E : ℂ => ∑ n : Fin N, Real.log ‖ev n - E‖ := by
    ext E; simp [coulombPotential_def]
  rw [heq]
  exact hsum.const_smul

/-! ### Non-Vacuity Witness: Symmetric Hatano-Nelson Polynomial -/

/-- The symmetric Hatano-Nelson shifted characteristic polynomial `P(E, β) = β² - E β + 1`. -/
noncomputable def symmHatanoNelsonPoly (E : ℂ) : ℂ[X] :=
  X ^ 2 - C E * X + 1

private lemma symmHatanoNelsonPoly_natDegree (E : ℂ) : (symmHatanoNelsonPoly E).natDegree = 2 := by
  unfold symmHatanoNelsonPoly
  have h1 : (X ^ 2 - C E * X : ℂ[X]).natDegree = 2 := by
    have hlt : (C E * X : ℂ[X]).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (C E * X : ℂ[X]).natDegree
          ≤ (C E : ℂ[X]).natDegree + (X : ℂ[X]).natDegree := Polynomial.natDegree_mul_le
        _ = 1 := by simp
        _ < 2 := by norm_num
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hlt1 : (1 : ℂ[X]).natDegree < (X ^ 2 - C E * X : ℂ[X]).natDegree := by
    rw [h1, Polynomial.natDegree_one]; norm_num
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt1, h1]

private lemma symmHatanoNelsonPoly_coeff_analytic (k : ℕ) :
    AnalyticOnNhd ℂ (fun E : ℂ => (symmHatanoNelsonPoly E).coeff k) Set.univ := by
  have hcoeff : ∀ E : ℂ, (symmHatanoNelsonPoly E).coeff k =
      (if k = 2 then (1 : ℂ) else 0) - E * (if 1 = k then (1 : ℂ) else 0) +
      (if k = 0 then (1 : ℂ) else 0) := fun E => by
    simp [symmHatanoNelsonPoly, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_one, eq_comm]
  simp_rw [hcoeff]
  exact (analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const)).add analyticOnNhd_const

private lemma symmHatanoNelsonPoly_three_sortedRootNorms :
    sortedRootNorms (symmHatanoNelsonPoly 3) = [(3 - Real.sqrt 5) / 2, (3 + Real.sqrt 5) / 2] := by
  set r₁ : ℝ := (3 - Real.sqrt 5) / 2
  set r₂ : ℝ := (3 + Real.sqrt 5) / 2
  have hsq5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr₁_pos : 0 < r₁ := by simp only [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by simp only [r₂]; linarith
  have hfac : symmHatanoNelsonPoly 3 = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by
    have hsum : (r₁ : ℂ) + (r₂ : ℂ) = 3 := by norm_cast; simp only [r₁, r₂]; ring
    have hprod : (r₁ : ℂ) * (r₂ : ℂ) = 1 := by
      norm_cast; simp only [r₁, r₂]; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    simp only [symmHatanoNelsonPoly]
    calc X ^ 2 - C (3 : ℂ) * X + 1
        = X ^ 2 - C ((r₁ : ℂ) + (r₂ : ℂ)) * X + C ((r₁ : ℂ) * (r₂ : ℂ)) := by
          rw [hsum, hprod, map_one]
      _ = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by rw [map_add, map_mul]; ring
  have hroots : (symmHatanoNelsonPoly 3).roots = ([(r₁ : ℂ), (r₂ : ℂ)] : List ℂ) := by
    rw [hfac, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hcoe : (sortedRootNorms (symmHatanoNelsonPoly 3) : Multiset ℝ) = ([r₁, r₂] : List ℝ) := by
    rw [sortedRootNorms_coe, hroots]
    change ((([(r₁ : ℂ), (r₂ : ℂ)].map fun z : ℂ => ‖z‖) : List ℝ) : Multiset ℝ) = _
    simp [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos),
      Real.norm_of_nonneg (le_of_lt hr₂_pos)]
  have hpair : ([r₁, r₂] : List ℝ).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; simp only [r₁, r₂]; linarith,
      List.pairwise_singleton _ _⟩
  exact (Multiset.coe_eq_coe.mp hcoe).eq_of_pairwise' (sortedRootNorms_pairwise _) hpair

/-- Non-vacuity witness: for the symmetric Hatano-Nelson polynomial `P(E, β) = β² - E β + 1`,
the intersection formula holds, `E = 3` lies outside the spectral graph with separating radius
`R = 1`, the integral and local potentials agree at `(E, R) = (3, 1)`, and the local potential is
harmonic on `Set.univ \ spectralGraph 1 symmHatanoNelsonPoly` (and in particular at `E = 3`). -/
theorem hatanoNelson_nonvacuity_witness :
    spectralGraph 1 symmHatanoNelsonPoly =
        ⋂ R ∈ Set.Ioi (0 : ℝ), rescaledSpectrum 1 symmHatanoNelsonPoly R ∧
      (3 : ℂ) ∈ Set.univ \ spectralGraph 1 symmHatanoNelsonPoly ∧
      integralPotential 1 (symmHatanoNelsonPoly 3) 1 = localPotential 1 (symmHatanoNelsonPoly 3) ∧
      InnerProductSpace.HarmonicOnNhd (fun E => localPotential 1 (symmHatanoNelsonPoly E))
        (Set.univ \ spectralGraph 1 symmHatanoNelsonPoly) ∧
      InnerProductSpace.HarmonicAt (fun E => localPotential 1 (symmHatanoNelsonPoly E)) 3 := by
  have hdeg_all : ∀ E : ℂ, 1 < (symmHatanoNelsonPoly E).natDegree := fun E => by
    rw [symmHatanoNelsonPoly_natDegree E]; norm_num
  have hsq5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlo : nthRootNorm (symmHatanoNelsonPoly 3) 0 < 1 := by
    rw [nthRootNorm_def, symmHatanoNelsonPoly_three_sortedRootNorms]
    simp only [List.getD_cons_zero]; linarith
  have hhi : 1 < nthRootNorm (symmHatanoNelsonPoly 3) 1 := by
    rw [nthRootNorm_def, symmHatanoNelsonPoly_three_sortedRootNorms]
    simp only [List.getD_cons_succ, List.getD_cons_zero]; linarith
  have hnot : (3 : ℂ) ∉ spectralGraph 1 symmHatanoNelsonPoly :=
    (not_mem_spectralGraph_iff_exists_radius le_rfl (hdeg_all 3)).mpr ⟨1, zero_lt_one, hlo, hhi⟩
  have hharm := harmonicOnNhd_localPotential isOpen_univ le_rfl (by norm_num : 1 < 2)
    (fun E _ => symmHatanoNelsonPoly_natDegree E) (fun k _ => symmHatanoNelsonPoly_coeff_analytic k)
  exact ⟨spectralGraph_eq_iInter_rescaledSpectrum le_rfl hdeg_all,
    ⟨Set.mem_univ 3, hnot⟩,
    integralPotential_eq_localPotential le_rfl (hdeg_all 3) zero_lt_one hlo hhi,
    hharm, hharm 3 ⟨Set.mem_univ 3, hnot⟩⟩

end Papers.arxiv_2311_14921

end
