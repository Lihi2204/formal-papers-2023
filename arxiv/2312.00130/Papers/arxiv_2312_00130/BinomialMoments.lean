module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Parzer, Peter Filzmoser, Laura
   Vana-Gür, "Sparse Data-Driven Random Projection in Regression for High-Dimensional Data",
   arXiv:2312.00130 (v2), https://arxiv.org/abs/2312.00130, DOI:
   https://doi.org/10.52933/jdssv.v5i5.138. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00130.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Binomial Inverse Moments and Random-Sign CW Projection Errors (`arXiv:2312.00130v2`)

This module develops finite-probability expectations for `Matrix.countSketchHashMeasure`,
`surjectiveHashMeasure`, and `Matrix.countSketchSignMeasure`, exact and asymptotic inverse binomial
moments (`Lemma 4`), and remainder decay bounds for Theorem 1.

## Source correspondence

From `ArxivParzerSPAR.tex` (`arXiv:2312.00130v2`):

- `Definition 1`: `countSketchHashMeasure_eq_uniformOn`,
  `ae_surjective_surjectiveHashMeasure`, `ae_mem_pmOne_countSketchSignMeasure`,
  `integral_countSketchSignMeasure_eval`, `integral_countSketchSignMeasure_mul_self`.
- `Lemma 4`: `lemma_expBinomRatio_first`,
  `lemma_expBinomRatio_second`, `expBinomRemainder_isBigO`.
- Proof of `Theorem 1`: `integral_inv_fiberCard_surjective`,
  `integral_inv_fiberCard_iid`, `integral_inv_fiberCard_sq_asymptotic`,
  `expBinomTh1Remainder_isBigO`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix Topology

namespace Papers.arxiv_2312_00130

/-! ### Finite Probability Measure Identities -/

section MeasureIdentities

private lemma countSketchHashPMF_toMeasure_eq_uniformOn {m : ℕ} (hm : 0 < m) :
    (Matrix.countSketchHashPMF m hm).toMeasure =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)) := by
  refine Measure.ext_iff_singleton.mpr fun i ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    Matrix.countSketchHashPMF_apply, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_apply_singleton]
  simp

/-- The i.i.d. uniform hash law `Matrix.countSketchHashMeasure` equals the uniform counting
measure on `Fin p → Fin m`. -/
lemma countSketchHashMeasure_eq_uniformOn {m p : ℕ} (hm : 0 < m) :
    Matrix.countSketchHashMeasure m p hm =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin p → Fin m)) := by
  rw [Matrix.countSketchHashMeasure_def]
  simp_rw [countSketchHashPMF_toMeasure_eq_uniformOn hm]
  rw [← ProbabilityTheory.uniformOn_pi (f := fun _ : Fin p ↦ (Set.univ : Set (Fin m)))]
  simp

/-- Every function on `Fin p → Fin m` is integrable under `Matrix.countSketchHashMeasure`. -/
lemma integrable_countSketchHashMeasure {E : Type*} [NormedAddCommGroup E] {m p : ℕ}
    (hm : 0 < m) (f : (Fin p → Fin m) → E) :
    Integrable f (Matrix.countSketchHashMeasure m p hm) := by
  rw [countSketchHashMeasure_eq_uniformOn hm, ← Finset.coe_univ]
  exact Finset.integrable_uniformOn_finset Finset.univ f

/-- Integration against `Matrix.countSketchHashMeasure` is the normalized sum over all hash
maps. -/
lemma integral_countSketchHashMeasure_eq_avg {m p : ℕ} (hm : 0 < m)
    (f : (Fin p → Fin m) → ℝ) :
    ∫ h, f h ∂Matrix.countSketchHashMeasure m p hm =
      (m : ℝ)⁻¹ ^ p * ∑ h : Fin p → Fin m, f h := by
  rw [countSketchHashMeasure_eq_uniformOn hm, TauCeti.Probability.integral_uniformOn_univ,
    smul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, inv_pow]

/-- Every function on `Fin p → Fin m` is integrable under `surjectiveHashMeasure m p`. -/
lemma integrable_surjectiveHashMeasure {E : Type*} [NormedAddCommGroup E] (m p : ℕ)
    (f : (Fin p → Fin m) → E) : Integrable f (surjectiveHashMeasure m p) := by
  classical
  have hcoe :
      ((Finset.univ.filter fun h : Fin p → Fin m ↦ Function.Surjective h : Finset _) :
        Set (Fin p → Fin m)) = {h : Fin p → Fin m | Function.Surjective h} := by
    ext h; simp
  rw [surjectiveHashMeasure_def, ← hcoe]
  exact Finset.integrable_uniformOn_finset _ f

/-- Samples from `surjectiveHashMeasure m p` are surjective almost surely. -/
lemma ae_surjective_surjectiveHashMeasure (m p : ℕ) :
    ∀ᵐ h ∂surjectiveHashMeasure m p, Function.Surjective h := by
  classical
  let s : Finset (Fin p → Fin m) := Finset.univ.filter fun h ↦ Function.Surjective h
  have hcoe : (s : Set (Fin p → Fin m)) = {h : Fin p → Fin m | Function.Surjective h} := by
    ext h; simp [s]
  rw [surjectiveHashMeasure_def, ← hcoe, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset, ae_finsetSum_measure_iff]
  intro h hh
  exact Measure.ae_smul_measure (by simpa [s] using hh) _

/-- Precomposition by any coordinate permutation preserves `surjectiveHashMeasure m p`. -/
lemma surjectiveHashMeasure_map_perm (m p : ℕ) (σ : Equiv.Perm (Fin p)) :
    (surjectiveHashMeasure m p).map (fun h ↦ h ∘ σ) = surjectiveHashMeasure m p := by
  rw [surjectiveHashMeasure_def]
  refine Set.BijOn.map_uniformOn ⟨fun h hh ↦ hh.comp σ.surjective, ?_, ?_⟩
  · intro h₁ _ h₂ _ heq; funext j; simpa using congrFun heq (σ.symm j)
  · intro h hh; exact ⟨h ∘ σ.symm, hh.comp σ.symm.surjective, by ext j; simp⟩

private lemma fiber_comp_perm_card {m p : ℕ} (h : Fin p → Fin m) (σ : Equiv.Perm (Fin p))
    (j : Fin p) : (fiber (h ∘ σ) ((h ∘ σ) j)).card = (fiber h (h (σ j))).card := by
  refine Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ by simpa [mem_fiber_iff] using hk)
    (fun _ _ _ _ heq ↦ σ.injective heq) ?_
  intro k hk; exact ⟨σ.symm k, by simpa [mem_fiber_iff] using hk, by simp⟩

/-- Under `surjectiveHashMeasure m p` (`1 ≤ m ≤ p`), the expected reciprocal fiber size at any
coordinate `j` equals `m / p`. -/
lemma integral_inv_fiberCard_surjective {m p : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) (j : Fin p) :
    ∫ h, ((fiber h (h j)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p = (m : ℝ) / (p : ℝ) := by
  classical
  have : IsProbabilityMeasure (surjectiveHashMeasure m p) :=
    isProbabilityMeasure_surjectiveHashMeasure hm hmp
  have hconst (k : Fin p) :
      ∫ h, ((fiber h (h k)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p =
        ∫ h, ((fiber h (h j)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p := by
    let σ : Equiv.Perm (Fin p) := Equiv.swap k j
    calc
      ∫ h, ((fiber h (h k)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p
          = ∫ h, ((fiber h (h k)).card : ℝ)⁻¹
              ∂(surjectiveHashMeasure m p).map (fun h ↦ h ∘ σ) := by
            rw [surjectiveHashMeasure_map_perm]
      _ = ∫ h, ((fiber (h ∘ σ) ((h ∘ σ) k)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p :=
            integral_map Measurable.of_discrete.aemeasurable AEStronglyMeasurable.of_discrete
      _ = ∫ h, ((fiber h (h j)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
            dsimp only; rw [fiber_comp_perm_card]; simp [σ]
  have hsum_int :
      (p : ℝ) * ∫ h, ((fiber h (h j)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p =
        ∫ h, ∑ k : Fin p, ((fiber h (h k)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p := by
    calc (p : ℝ) * ∫ h, ((fiber h (h j)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p
        = ∑ k : Fin p, ∫ h, ((fiber h (h k)).card : ℝ)⁻¹ ∂surjectiveHashMeasure m p := by
            simp [hconst, Finset.sum_const, nsmul_eq_mul]
      _ = _ := (MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦
            integrable_surjectiveHashMeasure m p _).symm
  have hsum_ae :
      (fun h : Fin p → Fin m ↦ ∑ k : Fin p, ((fiber h (h k)).card : ℝ)⁻¹) =ᵐ[
        surjectiveHashMeasure m p] fun _ ↦ (m : ℝ) := by
    filter_upwards [ae_surjective_surjectiveHashMeasure m p] with h hh
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := h) (fun _ _ ↦ Finset.mem_univ _)]
    calc
      ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k ↦ h k = i), ((fiber h (h k)).card : ℝ)⁻¹
          = ∑ i : Fin m, ∑ _k ∈ fiber h i, ((fiber h i).card : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show Finset.univ.filter (fun k ↦ h k = i) = fiber h i by
              ext k; simp [mem_fiber_iff]]
            exact Finset.sum_congr rfl fun k hk ↦ by rw [(mem_fiber_iff h i k).mp hk]
      _ = ∑ i : Fin m, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rcases hh i with ⟨k, hk⟩
            have hcard : ((fiber h i).card : ℝ) ≠ 0 := by
              exact_mod_cast (Finset.card_pos.mpr ⟨k, (mem_fiber_iff h i k).mpr hk⟩).ne'
            simp [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = (m : ℝ) := by simp
  rw [integral_congr_ae hsum_ae, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hsum_int
  have hp_ne : (p : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le (Nat.succ_le_iff.mp hm) hmp).ne'
  exact (eq_div_iff_mul_eq hp_ne).mpr (by linarith)

/-- Every coordinate of a sample from `Matrix.countSketchSignMeasure p` is `-1` or `1`
almost surely. -/
lemma ae_mem_pmOne_countSketchSignMeasure (p : ℕ) :
    ∀ᵐ d ∂Matrix.countSketchSignMeasure p, ∀ j : Fin p, d j = -1 ∨ d j = 1 := by
  rw [Matrix.countSketchSignMeasure_def]
  refine eventually_all.mpr fun j ↦ ?_
  have hae : ∀ᵐ x : ℝ ∂TauCeti.Probability.rademacherMeasure, x = -1 ∨ x = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id).mono fun _ h ↦ h.symm
  rw [ae_iff] at hae ⊢
  have hs : MeasurableSet {a : ℝ | ¬(a = -1 ∨ a = 1)} :=
    ((measurableSet_singleton (-1 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
  have hmp := (measurePreserving_eval
    (fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure) j).measure_preimage
    hs.nullMeasurableSet
  change (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure)
    (Function.eval j ⁻¹' {a : ℝ | ¬(a = -1 ∨ a = 1)}) = 0
  rw [hmp]; exact hae

/-- Every coordinate squared of a sample from `Matrix.countSketchSignMeasure p` equals `1`
almost surely. -/
lemma ae_sq_eq_one_countSketchSignMeasure (p : ℕ) :
    ∀ᵐ d ∂Matrix.countSketchSignMeasure p, ∀ j : Fin p, d j ^ 2 = 1 := by
  filter_upwards [ae_mem_pmOne_countSketchSignMeasure p] with d hd j
  rcases hd j with h | h <;> simp [h]

/-- Every function on `Fin p → ℝ` is integrable under `Matrix.countSketchSignMeasure p`. -/
lemma integrable_countSketchSignMeasure {E : Type*} [NormedAddCommGroup E] (p : ℕ)
    (f : (Fin p → ℝ) → E) : Integrable f (Matrix.countSketchSignMeasure p) := by
  classical
  let S : Finset (Fin p → ℝ) := Fintype.piFinset fun _ : Fin p ↦ ({-1, 1} : Finset ℝ)
  have hf'_int : Integrable (∑ s ∈ S, Set.indicator {s} (fun _ ↦ f s))
      (Matrix.countSketchSignMeasure p) :=
    MeasureTheory.integrable_finsetSum' S fun s _ ↦
      (integrable_const (f s)).indicator (measurableSet_singleton s)
  refine hf'_int.congr ?_
  filter_upwards [ae_mem_pmOne_countSketchSignMeasure p] with d hd
  have hdS : d ∈ S := Fintype.mem_piFinset.mpr fun j ↦ by simpa using hd j
  simp [Finset.sum_apply, hdS]

/-- Each coordinate has mean `0` under `Matrix.countSketchSignMeasure p`. -/
lemma integral_countSketchSignMeasure_eval (p : ℕ) (j : Fin p) :
    ∫ d, d j ∂Matrix.countSketchSignMeasure p = 0 := by
  rw [Matrix.countSketchSignMeasure_def]
  have hmp := (measurePreserving_eval
    (fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure) j).map_eq
  have him := (integral_map
    (μ := Measure.pi fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure)
    (φ := Function.eval j) (f := fun x : ℝ ↦ x)
    (measurable_pi_apply j).aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hmp, TauCeti.Probability.integral_id_rademacherMeasure] at him; exact him

/-- Distinct Rademacher coordinates are uncorrelated and each has second moment `1`. -/
lemma integral_countSketchSignMeasure_mul_self (p : ℕ) (j k : Fin p) :
    ∫ d, d j * d k ∂Matrix.countSketchSignMeasure p = if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, Matrix.countSketchSignMeasure_def, ← sq]
    have hmp := (measurePreserving_eval
      (fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure) j).map_eq
    have him := (integral_map
      (μ := Measure.pi fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure)
      (φ := Function.eval j) (f := fun x : ℝ ↦ x ^ 2)
      (measurable_pi_apply j).aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [hmp] at him; simpa using him
  · simp only [hjk, ↓reduceIte]
    have hind : iIndepFun (fun i (d : Fin p → ℝ) ↦ d i) (Matrix.countSketchSignMeasure p) := by
      rw [Matrix.countSketchSignMeasure_def]
      exact iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
    rw [(hind.indepFun hjk).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply j).aestronglyMeasurable
        (measurable_pi_apply k).aestronglyMeasurable,
      integral_countSketchSignMeasure_eval, integral_countSketchSignMeasure_eval, mul_zero]

end MeasureIdentities

/-! ### Exact and Asymptotic Binomial Inverse Moments -/

section CombinatorialMoments

private lemma sum_choose_step (n : ℕ) (b : ℝ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b ^ (n - k) * g (k + 1)) +
        b * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b ^ (n - k) * g k =
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * b ^ (n + 1 - k) * g k := by
  rw [Finset.sum_range_succ' (n := n + 1)]
  have h1 :
      ∑ k ∈ Finset.range (n + 1),
          ((n + 1).choose (k + 1) : ℝ) * b ^ (n + 1 - (k + 1)) * g (k + 1) =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b ^ (n - k) * g (k + 1)) +
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * b ^ (n - k) * g (k + 1) := by
    have hadd : ∀ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) : ℝ) * b ^ (n + 1 - (k + 1)) * g (k + 1) =
          (n.choose k : ℝ) * b ^ (n - k) * g (k + 1) +
            (n.choose (k + 1) : ℝ) * b ^ (n - k) * g (k + 1) := by
      intro k _; rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add]; ring
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_range_succ]; simp
  have h2 :
      b * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b ^ (n - k) * g k =
        (n.choose 0 : ℝ) * b ^ (n + 1) * g 0 +
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * b ^ (n - k) * g (k + 1) := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    have hs : ∀ k ∈ Finset.range n,
        b * ((n.choose (k + 1) : ℝ) * b ^ (n - (k + 1)) * g (k + 1)) =
          (n.choose (k + 1) : ℝ) * b ^ (n - k) * g (k + 1) := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow : b * b ^ (n - (k + 1)) = b ^ (n - k) := by rw [← pow_succ']; congr 1; omega
      calc b * ((n.choose (k + 1) : ℝ) * b ^ (n - (k + 1)) * g (k + 1))
          = (n.choose (k + 1) : ℝ) * (b * b ^ (n - (k + 1))) * g (k + 1) := by ring
        _ = (n.choose (k + 1) : ℝ) * b ^ (n - k) * g (k + 1) := by rw [hpow]
    rw [Finset.sum_congr rfl hs, Nat.sub_zero]; ring
  rw [h1, h2]; simp only [Nat.choose_zero_right, Nat.sub_zero]; ring

private lemma sum_fin_filter_card {m n : ℕ} (hm : 0 < m) (i : Fin m) (g : ℕ → ℝ) :
    ∑ f : Fin n → Fin m, g (Finset.univ.filter fun u ↦ f u = i).card =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((m : ℝ) - 1) ^ (n - k) * g k := by
  induction n generalizing g with
  | zero => simp [Finset.univ_unique]
  | succ n ih =>
    let e : (Fin (n + 1) → Fin m) ≃ Fin m × (Fin n → Fin m) :=
      ⟨fun f ↦ (f 0, fun u ↦ f u.succ),
        fun p ↦ Fin.cons (α := fun _ ↦ Fin m) p.1 p.2, Fin.cons_self_tail,
        fun p ↦ by ext <;> simp⟩
    have hcard (x : Fin m) (f : Fin n → Fin m) :
        (Finset.univ.filter fun u : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ Fin m) x f u = i).card =
          (if x = i then 1 else 0) + (Finset.univ.filter fun u : Fin n ↦ f u = i).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]; simp
    calc
      ∑ f : Fin (n + 1) → Fin m, g (Finset.univ.filter fun u ↦ f u = i).card
          = ∑ p : Fin m × (Fin n → Fin m),
              g (Finset.univ.filter fun u ↦ Fin.cons (α := fun _ ↦ Fin m) p.1 p.2 u = i).card :=
            Fintype.sum_equiv e _ _ (fun f ↦ congrArg (fun fn : Fin (n + 1) → Fin m ↦
              g (Finset.univ.filter fun u ↦ fn u = i).card) (e.left_inv f).symm)
      _ = ∑ x : Fin m, ∑ f : Fin n → Fin m,
            g ((if x = i then 1 else 0) + (Finset.univ.filter fun u ↦ f u = i).card) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun f _ ↦ by rw [hcard]
      _ = (∑ f : Fin n → Fin m, g ((Finset.univ.filter fun u ↦ f u = i).card + 1)) +
            ((m : ℝ) - 1) * ∑ f : Fin n → Fin m, g (Finset.univ.filter fun u ↦ f u = i).card := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · exact Finset.sum_congr rfl fun f _ ↦ by simp [add_comm]
          · have hne : ∀ x ∈ (Finset.univ : Finset (Fin m)).erase i,
                ∑ f : Fin n → Fin m,
                  g ((if x = i then 1 else 0) + (Finset.univ.filter fun u ↦ f u = i).card) =
                  ∑ f : Fin n → Fin m, g (Finset.univ.filter fun u ↦ f u = i).card := by
              intro x hx; simp [(Finset.mem_erase.mp hx).1]
            rw [Finset.sum_congr rfl hne, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
      _ = ∑ k ∈ Finset.range (n + 2),
            ((n + 1).choose k : ℝ) * ((m : ℝ) - 1) ^ (n + 1 - k) * g k := by
          rw [ih (fun k ↦ g (k + 1)), ih g, sum_choose_step]

/-- Exact binomial expansion for the expectation of `g |h⁻¹(h(j))|` under
`Matrix.countSketchHashMeasure`. -/
lemma integral_fiberCard_iid {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (j : Fin p) (g : ℕ → ℝ) :
    ∫ h, g (fiber h (h j)).card ∂Matrix.countSketchHashMeasure m p hm =
      (m : ℝ)⁻¹ ^ (p - 1) *
        ∑ k ∈ Finset.range p,
          ((p - 1).choose k : ℝ) * ((m : ℝ) - 1) ^ (p - 1 - k) * g (k + 1) := by
  classical
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let eSplit := Equiv.piSplitAt j (fun _ : Fin (p' + 1) ↦ Fin m)
  let eFin : {k : Fin (p' + 1) // k ≠ j} ≃ Fin p' :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
  let eTotal : (Fin (p' + 1) → Fin m) ≃ Fin m × (Fin p' → Fin m) :=
    eSplit.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrLeft' (fun _ ↦ Fin m) eFin))
  have hfib_eq (h : Fin (p' + 1) → Fin m) :
      (fiber h (h j)).card =
        (Finset.univ.filter fun u : Fin p' ↦ (eTotal h).2 u = (eTotal h).1).card + 1 := by
    have hcard : ((fiber h (h j)).erase j).card =
        (Finset.univ.filter fun u : Fin p' ↦ (eTotal h).2 u = (eTotal h).1).card := by
      refine Finset.card_bij (fun k hk ↦ eFin ⟨k, (Finset.mem_erase.mp hk).1⟩) ?_ ?_ ?_
      · intro k hk; simpa [eTotal, eSplit, Equiv.piSplitAt_apply, Equiv.piCongrLeft'_apply, eFin]
          using (mem_fiber_iff h (h j) k).mp (Finset.mem_erase.mp hk).2
      · intro _ _ _ _ heq; exact congrArg Subtype.val (eFin.injective heq)
      · intro u hu
        have hu' : h (eFin.symm u).1 = h j := by
          simpa [eTotal, eSplit, Equiv.piSplitAt_apply, Equiv.piCongrLeft'_apply]
            using (Finset.mem_filter.mp hu).2
        exact ⟨(eFin.symm u).1, Finset.mem_erase.mpr ⟨(eFin.symm u).2,
          (mem_fiber_iff h (h j) _).mpr hu'⟩, by simp⟩
    rw [← Finset.card_erase_add_one (mem_fiber_self h j), hcard]
  have hsum :
      ∑ h : Fin (p' + 1) → Fin m, g (fiber h (h j)).card =
        (m : ℝ) * ∑ k ∈ Finset.range (p' + 1),
          (p'.choose k : ℝ) * ((m : ℝ) - 1) ^ (p' - k) * g (k + 1) := by
    calc ∑ h : Fin (p' + 1) → Fin m, g (fiber h (h j)).card
        = ∑ p₀ : Fin m × (Fin p' → Fin m),
            g ((Finset.univ.filter fun u ↦ p₀.2 u = p₀.1).card + 1) :=
          Fintype.sum_equiv eTotal _ _ fun h ↦ by rw [hfib_eq h]
      _ = ∑ i : Fin m, ∑ f : Fin p' → Fin m,
            g ((Finset.univ.filter fun u ↦ f u = i).card + 1) := Fintype.sum_prod_type _
      _ = ∑ _i : Fin m, ∑ k ∈ Finset.range (p' + 1),
            (p'.choose k : ℝ) * ((m : ℝ) - 1) ^ (p' - k) * g (k + 1) :=
          Finset.sum_congr rfl fun i _ ↦ sum_fin_filter_card hm i (fun k ↦ g (k + 1))
      _ = (m : ℝ) * ∑ k ∈ Finset.range (p' + 1),
            (p'.choose k : ℝ) * ((m : ℝ) - 1) ^ (p' - k) * g (k + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [integral_countSketchHashMeasure_eq_avg hm, hsum]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
  field_simp [hm_ne]

/-- Coordinate-permutation collision identity under `Matrix.countSketchHashMeasure`. -/
lemma integral_activeCollisionCount_mul_iid {m p : ℕ} (hm : 0 < m) (hp : 2 ≤ p)
    (A : Finset (Fin p)) (j : Fin p) (g : ℕ → ℝ) :
    ∫ h, ((A ∩ (fiber h (h j) \ {j})).card : ℝ) * g (fiber h (h j)).card
        ∂Matrix.countSketchHashMeasure m p hm =
      ((A.card : ℝ) - if j ∈ A then 1 else 0) / ((p : ℝ) - 1) *
        ∫ h, (((fiber h (h j)).card : ℝ) - 1) * g (fiber h (h j)).card
          ∂Matrix.countSketchHashMeasure m p hm := by
  let pairInt (a : Fin p) : ℝ :=
    ∫ h, (if h a = h j then (1 : ℝ) else 0) * g (fiber h (h j)).card
      ∂Matrix.countSketchHashMeasure m p hm
  have hpair_eq (a b : Fin p) (ha : a ≠ j) (hb : b ≠ j) : pairInt a = pairInt b := by
    let σ : Equiv.Perm (Fin p) := Equiv.swap a b
    let e : (Fin p → Fin m) ≃ (Fin p → Fin m) :=
      ⟨fun h ↦ h ∘ σ, fun h ↦ h ∘ σ.symm, fun h ↦ by ext k; simp, fun h ↦ by ext k; simp⟩
    have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm
    have hσb : σ b = a := Equiv.swap_apply_right a b
    simp only [pairInt, integral_countSketchHashMeasure_eq_avg hm]
    congr 1
    refine Fintype.sum_equiv e _ _ fun h ↦ ?_
    have hfib : (fiber (h ∘ σ) ((h ∘ σ) j)).card = (fiber h (h j)).card := by
      rw [fiber_comp_perm_card, hσj]
    have hfib' : (fiber (h ∘ σ) (h j)).card = (fiber h (h j)).card := by
      simpa [hσj] using hfib
    simp [e, hσb, hσj, hfib']
  let k₀ : Fin p := ⟨if (j : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hk₀ : k₀ ≠ j := by
    intro h; have hv := congrArg Fin.val h; dsimp [k₀] at hv; split_ifs at hv <;> omega
  have hsum_set (S : Finset (Fin p)) (hSj : j ∉ S) :
      ∫ h, ((S ∩ (fiber h (h j) \ {j})).card : ℝ) * g (fiber h (h j)).card
          ∂Matrix.countSketchHashMeasure m p hm =
        (S.card : ℝ) * pairInt k₀ := by
    have hfun :
        (fun h : Fin p → Fin m ↦
          ((S ∩ (fiber h (h j) \ {j})).card : ℝ) * g (fiber h (h j)).card) =
          fun h ↦ ∑ a ∈ S,
            (if h a = h j then (1 : ℝ) else 0) * g (fiber h (h j)).card := by
      ext h
      have hfilt : S ∩ (fiber h (h j) \ {j}) = S.filter fun a ↦ h a = h j := by
        ext a; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_fiber_iff,
          Finset.mem_singleton, Finset.mem_filter]
        exact ⟨fun ⟨ha, hfa, _⟩ ↦ ⟨ha, hfa⟩, fun ⟨ha, hfa⟩ ↦ ⟨ha, hfa, fun e ↦ hSj (e ▸ ha)⟩⟩
      rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    rw [hfun, MeasureTheory.integral_finsetSum S fun a _ ↦ integrable_countSketchHashMeasure hm _]
    change ∑ a ∈ S, pairInt a = (S.card : ℝ) * pairInt k₀
    have hcongr := Finset.sum_congr rfl fun a ha ↦ hpair_eq a k₀ (fun e ↦ hSj (e ▸ ha)) hk₀
    simpa [Finset.sum_const, nsmul_eq_mul] using hcongr
  have hL := hsum_set (A.erase j) (Finset.notMem_erase j A)
  have hR := hsum_set (Finset.univ.erase j) (Finset.notMem_erase j Finset.univ)
  have hAeq (h : Fin p → Fin m) :
      (A.erase j) ∩ (fiber h (h j) \ {j}) = A ∩ (fiber h (h j) \ {j}) := by
    ext a; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
    tauto
  have hUeq (h : Fin p → Fin m) :
      ((Finset.univ.erase j ∩ (fiber h (h j) \ {j})).card : ℝ) =
        ((fiber h (h j)).card : ℝ) - 1 := by
    have hset : Finset.univ.erase j ∩ (fiber h (h j) \ {j}) = (fiber h (h j)).erase j := by
      ext a; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_singleton, Finset.mem_univ, and_true]; tauto
    rw [hset, Finset.card_erase_of_mem (mem_fiber_self h j),
      Nat.cast_sub (Finset.card_pos.mpr ⟨j, mem_fiber_self h j⟩), Nat.cast_one]
  simp_rw [hAeq] at hL; simp_rw [hUeq] at hR
  have hAcard : ((A.erase j).card : ℝ) = (A.card : ℝ) - if j ∈ A then 1 else 0 := by
    by_cases hj : j ∈ A
    · simp [hj, Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩)]
    · simp [hj]
  have hUcard : ((Finset.univ.erase j).card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [hL, hR, hAcard, hUcard]; field_simp [hp1]

private lemma prod_range_mul_choose_add (r N k : ℕ) :
    (∏ i ∈ Finset.range r, (k + 1 + i)) * (N + r).choose (k + r) =
      (∏ i ∈ Finset.range r, (N + 1 + i)) * N.choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : (k + 1 + r) * (N + (r + 1)).choose (k + (r + 1)) =
        (N + 1 + r) * (N + r).choose (k + r) := by
      rw [show N + (r + 1) = N + r + 1 by omega, show k + (r + 1) = k + r + 1 by omega,
        show k + 1 + r = k + r + 1 by omega, show N + 1 + r = N + r + 1 by omega,
        mul_comm _ ((N + r + 1).choose (k + r + 1)), ← Nat.add_one_mul_choose_eq (N + r) (k + r)]
    calc ((∏ i ∈ Finset.range r, (k + 1 + i)) * (k + 1 + r)) * (N + (r + 1)).choose (k + (r + 1))
        = (∏ i ∈ Finset.range r, (k + 1 + i)) *
            ((k + 1 + r) * (N + (r + 1)).choose (k + (r + 1))) := by ring
      _ = (N + 1 + r) * ((∏ i ∈ Finset.range r, (k + 1 + i)) * (N + r).choose (k + r)) := by
            rw [hstep]; ring
      _ = ((∏ i ∈ Finset.range r, (N + 1 + i)) * (N + 1 + r)) * N.choose k := by rw [ih]; ring

private lemma sum_choose_inv_prod (r N m : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * ((m : ℝ) - 1) ^ (N - k) /
          ∏ i ∈ Finset.range r, ((k + 1 + i : ℕ) : ℝ) =
      ((m : ℝ) ^ (N + r) -
          ∑ s ∈ Finset.range r, ((N + r).choose s : ℝ) * ((m : ℝ) - 1) ^ (N + r - s)) /
        ∏ i ∈ Finset.range r, ((N + 1 + i : ℕ) : ℝ) := by
  have hden_N : (∏ i ∈ Finset.range r, ((N + 1 + i : ℕ) : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ by positivity).ne'
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (N.choose k : ℝ) * ((m : ℝ) - 1) ^ (N - k) /
          ∏ i ∈ Finset.range r, ((k + 1 + i : ℕ) : ℝ) =
        ((N + r).choose (k + r) : ℝ) * ((m : ℝ) - 1) ^ (N + r - (k + r)) /
          ∏ i ∈ Finset.range r, ((N + 1 + i : ℕ) : ℝ) := by
    intro k _
    have hden_k : (∏ i ∈ Finset.range r, ((k + 1 + i : ℕ) : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ by positivity).ne'
    have hch :
        (∏ i ∈ Finset.range r, ((k + 1 + i : ℕ) : ℝ)) * ((N + r).choose (k + r) : ℝ) =
          (∏ i ∈ Finset.range r, ((N + 1 + i : ℕ) : ℝ)) * (N.choose k : ℝ) := by
      exact_mod_cast prod_range_mul_choose_add r N k
    rw [show N - k = N + r - (k + r) by omega]
    field_simp [hden_k, hden_N]
    linear_combination ((m : ℝ) - 1) ^ (N + r - (k + r)) * hch.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  have hbin : (m : ℝ) ^ (N + r) = ∑ j ∈ Finset.range (N + r + 1),
      ((N + r).choose j : ℝ) * ((m : ℝ) - 1) ^ (N + r - j) := by
    have hadd := add_pow (1 : ℝ) ((m : ℝ) - 1) (N + r)
    simp only [add_sub_cancel, one_pow, one_mul] at hadd
    rw [hadd]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit := Finset.sum_range_add
    (fun j ↦ ((N + r).choose j : ℝ) * ((m : ℝ) - 1) ^ (N + r - j)) r (N + 1)
  rw [show r + (N + 1) = N + r + 1 by omega] at hsplit
  have hshift :
      ∑ k ∈ Finset.range (N + 1),
          ((N + r).choose (r + k) : ℝ) * ((m : ℝ) - 1) ^ (N + r - (r + k)) =
        ∑ k ∈ Finset.range (N + 1),
          ((N + r).choose (k + r) : ℝ) * ((m : ℝ) - 1) ^ (N + r - (k + r)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm r k]
  rw [hshift] at hsplit
  linarith

private lemma integral_inv_prod_fiberCard_iid (r : ℕ) {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (j : Fin p) :
    ∫ h, (∏ i ∈ Finset.range r, (((fiber h (h j)).card + i : ℕ) : ℝ))⁻¹
        ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega)) =
      ((m : ℝ) ^ r - ∑ s ∈ Finset.range r, ((p - 1 + r).choose s : ℝ) *
        ((m : ℝ) - 1) ^ (r - s) * ((m - 1 : ℝ) / m) ^ (p - 1)) /
        ∏ i ∈ Finset.range r, ((p + i : ℕ) : ℝ) := by
  rw [integral_fiberCard_iid (Nat.pos_of_ne_zero (by omega)) hp j
    (fun n ↦ (∏ i ∈ Finset.range r, ((n + i : ℕ) : ℝ))⁻¹)]
  have hsum_eq :
      ∑ k ∈ Finset.range p,
          ((p - 1).choose k : ℝ) * ((m : ℝ) - 1) ^ (p - 1 - k) *
            (∏ i ∈ Finset.range r, ((k + 1 + i : ℕ) : ℝ))⁻¹ =
        ((m : ℝ) ^ (p - 1 + r) -
            ∑ s ∈ Finset.range r, ((p - 1 + r).choose s : ℝ) * ((m : ℝ) - 1) ^ (p - 1 + r - s)) /
          ∏ i ∈ Finset.range r, ((p + i : ℕ) : ℝ) := by
    have h1 := sum_choose_inv_prod r (p - 1) m
    rw [show p - 1 + 1 = p by omega] at h1
    simp_rw [div_eq_mul_inv] at h1 ⊢
    exact h1
  rw [hsum_eq, mul_div_assoc']; congr 1
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [mul_sub, Finset.mul_sum]; congr 1
  · rw [show p - 1 + r = (p - 1) + r by rfl, pow_add, inv_pow]; field_simp [hm_ne]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsr : s < r := Finset.mem_range.mp hs
    rw [show p - 1 + r - s = (r - s) + (p - 1) by omega, pow_add, div_pow, inv_pow]; ring

/-- First inverse moment of `|h⁻¹(h(j))|` under `Matrix.countSketchHashMeasure`. -/
lemma integral_inv_fiberCard_iid {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (j : Fin p) :
    ∫ h, ((fiber h (h j)).card : ℝ)⁻¹
        ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega)) =
      (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p) := by
  have h1 := integral_inv_prod_fiberCard_iid 1 hm hp j
  simp only [Finset.prod_range_one, Finset.sum_range_one, add_zero, Nat.choose_zero_right,
    Nat.sub_zero, pow_one, Nat.cast_one, one_mul] at h1
  rw [h1]
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hp_ne : ((p'.succ : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ']; field_simp [hm_ne, hp_ne]

/-- Exact Lemma 4, equation (20): expectation of `|𝒜 ∩ h⁻¹(h(j)) \ {j}| / |h⁻¹(h(j))|`. -/
lemma lemma_expBinomRatio_first {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (A : Finset (Fin p)) (j : Fin p) :
    ∫ h, ((A ∩ (fiber h (h j) \ {j})).card : ℝ) / ((fiber h (h j)).card : ℝ)
        ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega)) =
      ((A.card : ℝ) - if j ∈ A then 1 else 0) / ((p : ℝ) - 1) *
        (1 - (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p)) := by
  have hm0 : 0 < m := by omega
  simp_rw [div_eq_mul_inv]
  rw [integral_activeCollisionCount_mul_iid hm0 hp A j (fun n ↦ (n : ℝ)⁻¹)]
  congr 1
  have hfun :
      (fun h : Fin p → Fin m ↦ (((fiber h (h j)).card : ℝ) - 1) * ((fiber h (h j)).card : ℝ)⁻¹) =
        fun h ↦ 1 - ((fiber h (h j)).card : ℝ)⁻¹ := by
    ext h
    have hc : ((fiber h (h j)).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨j, mem_fiber_self h j⟩).ne'
    field_simp [hc]
  rw [hfun, integral_sub (integrable_countSketchHashMeasure hm0 _)
    (integrable_countSketchHashMeasure hm0 _), integral_const, smul_eq_mul, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_mul, integral_inv_fiberCard_iid hm (by omega) j]
  simp only [div_eq_mul_inv]

/-- Exact unit second-order expectation `E[(|h⁻¹(h(j))| - 1) / |h⁻¹(h(j))|²]` under
`Matrix.countSketchHashMeasure`, independent of `j : Fin p` for `0 < p`. -/
def expBinomUnitSecond (m p : ℕ) : ℝ :=
  if 0 < p then
    (m : ℝ)⁻¹ ^ (p - 1) *
      ∑ k ∈ Finset.range p,
        ((p - 1).choose k : ℝ) * ((m : ℝ) - 1) ^ (p - 1 - k) *
          (((k + 1 : ℝ) - 1) / (k + 1 : ℝ) ^ 2)
  else 0

lemma expBinomUnitSecond_def (m p : ℕ) :
    expBinomUnitSecond m p =
      if 0 < p then
        (m : ℝ)⁻¹ ^ (p - 1) *
          ∑ k ∈ Finset.range p,
            ((p - 1).choose k : ℝ) * ((m : ℝ) - 1) ^ (p - 1 - k) *
              (((k + 1 : ℝ) - 1) / (k + 1 : ℝ) ^ 2)
      else 0 := by rfl

lemma integral_fiberCard_sub_one_div_sq_iid {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (j : Fin p) :
    ∫ h, (((fiber h (h j)).card : ℝ) - 1) / ((fiber h (h j)).card : ℝ) ^ 2
        ∂Matrix.countSketchHashMeasure m p hm =
      expBinomUnitSecond m p := by
  rw [integral_fiberCard_iid hm hp j (fun n ↦ ((n : ℝ) - 1) / (n : ℝ) ^ 2),
    expBinomUnitSecond_def, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

private lemma expBinomUnitSecond_eq_sub {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (j : Fin p) :
    expBinomUnitSecond m p =
      (∫ h, ((fiber h (h j)).card : ℝ)⁻¹
          ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))) -
        ∫ h, (((fiber h (h j)).card : ℝ) ^ 2)⁻¹
          ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega)) := by
  have hm0 : 0 < m := by omega
  rw [← integral_fiberCard_sub_one_div_sq_iid hm0 hp j,
    ← integral_sub (integrable_countSketchHashMeasure hm0 _)
      (integrable_countSketchHashMeasure hm0 _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  have hc : ((fiber h (h j)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨j, mem_fiber_self h j⟩).ne'
  field_simp [hc]

private lemma const_pow_isBigO_inv_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k d : ℕ) :
    (fun p : ℕ ↦ (p : ℝ) ^ k * r ^ p) =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ d)⁻¹ := by
  have hev := (tendsto_pow_const_mul_const_pow_of_lt_one (k + d) hr0 hr1).eventually
    (gt_mem_nhds zero_lt_one)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hev, eventually_ge_atTop 1] with p hp_lt hp1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  calc (p : ℝ) ^ k * r ^ p = ((p : ℝ) ^ (k + d) * r ^ p) * ((p : ℝ) ^ d)⁻¹ := by
        rw [pow_add]; field_simp [hp_pos.ne']
    _ ≤ 1 * ((p : ℝ) ^ d)⁻¹ := mul_le_mul_of_nonneg_right hp_lt.le (by positivity)
    _ = ((p : ℝ) ^ d)⁻¹ := one_mul _

private lemma const_pow_sub_one_isBigO_inv_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k d : ℕ) :
    (fun p : ℕ ↦ (p : ℝ) ^ k * r ^ (p - 1)) =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ d)⁻¹ := by
  by_cases hz : r = 0
  · subst hz
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with p hp; simp [zero_pow (by omega : p - 1 ≠ 0)]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hz)
    refine ((const_pow_isBigO_inv_pow hr0 hr1 k d).const_mul_left r⁻¹).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with p hp
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ']; field_simp [hr_pos.ne']

private lemma integral_inv_prod_fiberCard_tail_isBigO (r d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (fun p : ℕ ↦
      if 0 < p then
        (∑ s ∈ Finset.range r, ((p - 1 + r).choose s : ℝ) * ((m : ℝ) - 1) ^ (r - s) *
          ((m - 1 : ℝ) / m) ^ (p - 1)) / ∏ i ∈ Finset.range r, ((p + i : ℕ) : ℝ)
      else 0) =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ d)⁻¹ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : 0 ≤ (m - 1 : ℝ) / m := by positivity
  have hr1 : (m - 1 : ℝ) / m < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hsum :
      (fun p : ℕ ↦ (r : ℝ) * ((1 + (r : ℝ)) ^ r * ((m : ℝ) ^ r *
        ((p : ℝ) ^ r * ((m - 1 : ℝ) / m) ^ (p - 1)))))
        =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ d)⁻¹ :=
    (((const_pow_sub_one_isBigO_inv_pow hr0 hr1 r d).const_mul_left ((m : ℝ) ^ r)).const_mul_left
      ((1 + (r : ℝ)) ^ r)).const_mul_left r
  refine (Asymptotics.IsBigO.of_norm_eventuallyLE ?_).trans hsum
  filter_upwards [eventually_ge_atTop 1] with p hp1
  have hp0 : 0 < p := hp1
  simp only [hp0, ↓reduceIte]
  have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hden : (1 : ℝ) ≤ ∏ i ∈ Finset.range r, ((p + i : ℕ) : ℝ) :=
    Finset.one_le_prod₀ fun i _ ↦ by exact_mod_cast (by omega : 1 ≤ p + i)
  have hnum_nn : 0 ≤ ∑ s ∈ Finset.range r,
      ((p - 1 + r).choose s : ℝ) * ((m : ℝ) - 1) ^ (r - s) * ((m - 1 : ℝ) / m) ^ (p - 1) :=
    Finset.sum_nonneg fun s _ ↦ by positivity
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn (by positivity))]
  refine (div_le_self hnum_nn hden).trans ?_
  calc ∑ s ∈ Finset.range r, ((p - 1 + r).choose s : ℝ) * ((m : ℝ) - 1) ^ (r - s) *
          ((m - 1 : ℝ) / m) ^ (p - 1)
      ≤ ∑ _s ∈ Finset.range r, (1 + (r : ℝ)) ^ r * ((m : ℝ) ^ r *
          ((p : ℝ) ^ r * ((m - 1 : ℝ) / m) ^ (p - 1))) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hch : ((p - 1 + r).choose s : ℝ) ≤ ((1 + (r : ℝ)) ^ r * (p : ℝ) ^ r) := by
          rw [← mul_pow]
          have h1 : ((p - 1 + r).choose s : ℝ) ≤ (p - 1 + r : ℝ) ^ s := by
            exact_mod_cast Nat.choose_le_pow (p - 1 + r) s
          have h2 : (p - 1 + r : ℝ) ^ s ≤ ((1 + (r : ℝ)) * p) ^ s :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) s
          have h3 : ((1 + (r : ℝ)) * p) ^ s ≤ ((1 + (r : ℝ)) * p) ^ r :=
            pow_le_pow_right₀ (by nlinarith) (Finset.mem_range.mp hs).le
          exact h1.trans (h2.trans h3)
        have hmpow : ((m : ℝ) - 1) ^ (r - s) ≤ (m : ℝ) ^ r :=
          (pow_le_pow_left₀ (by linarith) (by linarith) (r - s)).trans
            (pow_le_pow_right₀ hm1 (Nat.sub_le r s))
        calc ((p - 1 + r).choose s : ℝ) * ((m : ℝ) - 1) ^ (r - s) * ((m - 1 : ℝ) / m) ^ (p - 1)
            ≤ ((1 + (r : ℝ)) ^ r * (p : ℝ) ^ r) * (m : ℝ) ^ r *
                ((m - 1 : ℝ) / m) ^ (p - 1) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul hch hmpow (by positivity)
                (by positivity)) (by positivity)
          _ = (1 + (r : ℝ)) ^ r * ((m : ℝ) ^ r * ((p : ℝ) ^ r * ((m - 1 : ℝ) / m) ^ (p - 1))) :=
              by ring
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Asymptotic expansion (L1047) for `E[1 / |h⁻¹(h(j))|²]` to order `O(p⁻⁴)`. -/
lemma integral_inv_fiberCard_sq_asymptotic (m : ℕ) (hm : 1 ≤ m)
    (j : ∀ p : ℕ, 0 < p → Fin p) :
    (fun p : ℕ ↦
      (if hp : 0 < p then
        ∫ h, (((fiber h (h (j p hp))).card : ℝ) ^ 2)⁻¹
          ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))
      else 0) -
        ((m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 + ((m : ℝ) - 3) * (m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 3))
      =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹ := by
  have hm0 : 0 < m := by omega
  let I (r p : ℕ) : ℝ :=
    if hp : 0 < p then
      ∫ h, (∏ i ∈ Finset.range r, (((fiber h (h (j p hp))).card + i : ℕ) : ℝ))⁻¹
        ∂Matrix.countSketchHashMeasure m p hm0
    else 0
  let R (p : ℕ) : ℝ :=
    if hp : 0 < p then
      ∫ h, 2 / (((fiber h (h (j p hp))).card : ℝ) ^ 2 *
        (((fiber h (h (j p hp))).card : ℝ) + 1) *
        (((fiber h (h (j p hp))).card : ℝ) + 2)) ∂Matrix.countSketchHashMeasure m p hm0
    else 0
  have hI₄ : (fun p ↦ I 4 p) =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹ := by
    have hmain : (fun p : ℕ ↦ (m : ℝ) ^ 4 / ∏ i ∈ Finset.range 4, ((p + i : ℕ) : ℝ))
        =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹ := by
      refine Asymptotics.IsBigO.of_bound ((m : ℝ) ^ 4) ?_
      filter_upwards [eventually_ge_atTop 1] with p hp1
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
      have hden : (p : ℝ) ^ 4 ≤ ∏ i ∈ Finset.range 4, ((p + i : ℕ) : ℝ) := by
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_add,
          Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]
        nlinarith [sq_nonneg (p : ℝ)]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
        (div_eq_mul_inv _ _)
    refine (hmain.sub (integral_inv_prod_fiberCard_tail_isBigO 4 4 hm)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp0 : 0 < p := hp1
    simp only [I, hp0, ↓reduceDIte, ↓reduceIte]
    rw [integral_inv_prod_fiberCard_iid 4 hm hp1 (j p hp0), sub_div ((m : ℝ) ^ 4)]
  have hR : R =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹ := by
    refine (Asymptotics.IsBigO.of_norm_eventuallyLE ?_).trans (hI₄.const_mul_left 8)
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp0 : 0 < p := hp1
    have hnn : 0 ≤ R p := by
      simp only [R, hp0, ↓reduceDIte]
      exact integral_nonneg fun h ↦ by dsimp only; positivity
    have hle : R p ≤ 8 * I 4 p := by
      simp only [R, I, hp0, ↓reduceDIte]
      rw [← integral_const_mul]
      refine integral_mono (integrable_countSketchHashMeasure hm0 _)
        (integrable_countSketchHashMeasure hm0 _) fun h ↦ ?_
      have hx : (1 : ℝ) ≤ (fiber h (h (j p hp0))).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨j p hp0, mem_fiber_self h (j p hp0)⟩
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_add,
        Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]
      have hpos3 : 0 < (fiber h (h (j p hp0))).card + (3 : ℝ) := by linarith
      rw [mul_inv, div_le_iff₀ (by positivity)]
      calc (2 : ℝ) ≤ 8 * ((fiber h (h (j p hp0))).card : ℝ) /
              ((fiber h (h (j p hp0))).card + 3) := by rw [le_div_iff₀ hpos3]; linarith
        _ = _ := by
          field_simp [show ((fiber h (h (j p hp0))).card : ℝ) ≠ 0 by linarith, hpos3.ne']
    rw [Real.norm_of_nonneg hnn]; exact hle
  have hrat :
      (fun p : ℕ ↦
        (m : ℝ) ^ 2 / ∏ i ∈ Finset.range 2, ((p + i : ℕ) : ℝ) +
          (m : ℝ) ^ 3 / ∏ i ∈ Finset.range 3, ((p + i : ℕ) : ℝ) -
          ((m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 + ((m : ℝ) - 3) * (m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 3))
        =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (8 * (14 * (m : ℝ) ^ 2 + 8 * (m : ℝ) ^ 3)) ?_
    filter_upwards [eventually_ge_atTop 2] with p hp2
    have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hp_pos : (0 : ℝ) < p := by linarith
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_add,
      Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]
    have hid :
        (m : ℝ) ^ 2 / ((p : ℝ) * (p + 1)) + (m : ℝ) ^ 3 / ((p : ℝ) * (p + 1) * (p + 2)) -
            ((m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 + ((m : ℝ) - 3) * (m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 3) =
          ((m : ℝ) ^ 2 * ((7 * (p : ℝ) - 1) * (p + 2)) +
              (m : ℝ) ^ 3 * (-6 * (p : ℝ) ^ 2 + p - 1)) /
            ((p : ℝ) * (p + 1) * (p + 2) * ((p : ℝ) - 1) ^ 3) := by
      field_simp [hp_pos.ne', hpm1.ne', (by linarith : (p : ℝ) + 1 ≠ 0),
        (by linarith : (p : ℝ) + 2 ≠ 0)]; ring
    have hnum :
        |(m : ℝ) ^ 2 * ((7 * (p : ℝ) - 1) * (p + 2)) +
            (m : ℝ) ^ 3 * (-6 * (p : ℝ) ^ 2 + p - 1)| ≤
          (14 * (m : ℝ) ^ 2 + 8 * (m : ℝ) ^ 3) * (p : ℝ) ^ 2 := by
      have hA : |(7 * (p : ℝ) - 1) * (p + 2)| ≤ 14 * (p : ℝ) ^ 2 := by
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have hB : |-6 * (p : ℝ) ^ 2 + (p : ℝ) - 1| ≤ 8 * (p : ℝ) ^ 2 :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      calc |(m : ℝ) ^ 2 * ((7 * (p : ℝ) - 1) * (p + 2)) +
              (m : ℝ) ^ 3 * (-6 * (p : ℝ) ^ 2 + p - 1)|
          ≤ |(m : ℝ) ^ 2 * ((7 * (p : ℝ) - 1) * (p + 2))| +
              |(m : ℝ) ^ 3 * (-6 * (p : ℝ) ^ 2 + p - 1)| := abs_add_le _ _
        _ = (m : ℝ) ^ 2 * |(7 * (p : ℝ) - 1) * (p + 2)| +
              (m : ℝ) ^ 3 * |-6 * (p : ℝ) ^ 2 + p - 1| := by
            simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)]
        _ ≤ (m : ℝ) ^ 2 * (14 * (p : ℝ) ^ 2) + (m : ℝ) ^ 3 * (8 * (p : ℝ) ^ 2) := by
            gcongr
        _ = (14 * (m : ℝ) ^ 2 + 8 * (m : ℝ) ^ 3) * (p : ℝ) ^ 2 := by ring
    have hden : (p : ℝ) ^ 6 / 8 ≤ (p : ℝ) * (p + 1) * (p + 2) * ((p : ℝ) - 1) ^ 3 := by
      have hp3 : (p : ℝ) ^ 3 / 8 ≤ ((p : ℝ) - 1) ^ 3 := by
        calc (p : ℝ) ^ 3 / 8 = ((p : ℝ) / 2) ^ 3 := by ring
          _ ≤ ((p : ℝ) - 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      nlinarith [show (p : ℝ) ^ 3 ≤ (p : ℝ) * (p + 1) * (p + 2) by nlinarith]
    have hden_pos : 0 < (p : ℝ) * (p + 1) * (p + 2) * ((p : ℝ) - 1) ^ 3 :=
      mul_pos (mul_pos (mul_pos hp_pos (by linarith)) (by linarith)) (pow_pos hpm1 3)
    rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, Real.norm_of_nonneg (by positivity)]
    calc |((m : ℝ) ^ 2 * ((7 * (p : ℝ) - 1) * (p + 2)) +
            (m : ℝ) ^ 3 * (-6 * (p : ℝ) ^ 2 + p - 1))| /
          ((p : ℝ) * (p + 1) * (p + 2) * ((p : ℝ) - 1) ^ 3)
        ≤ ((14 * (m : ℝ) ^ 2 + 8 * (m : ℝ) ^ 3) * (p : ℝ) ^ 2) / ((p : ℝ) ^ 6 / 8) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 8 * (14 * (m : ℝ) ^ 2 + 8 * (m : ℝ) ^ 3) * ((p : ℝ) ^ 4)⁻¹ := by
          field_simp [hp_pos.ne']
  have h23 :
      (fun p : ℕ ↦ I 2 p + I 3 p -
        ((m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 + ((m : ℝ) - 3) * (m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 3))
        =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹ := by
    have hsub := (hrat.sub (integral_inv_prod_fiberCard_tail_isBigO 2 4 hm)).sub
      (integral_inv_prod_fiberCard_tail_isBigO 3 4 hm)
    refine hsub.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp0 : 0 < p := hp1
    simp only [I, hp0, ↓reduceDIte, ↓reduceIte]
    rw [integral_inv_prod_fiberCard_iid 2 hm hp1 (j p hp0),
      integral_inv_prod_fiberCard_iid 3 hm hp1 (j p hp0),
      sub_div ((m : ℝ) ^ 2), sub_div ((m : ℝ) ^ 3)]
    ring
  refine (h23.add hR).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with p hp1
  have hp0 : 0 < p := hp1
  have hsum_int : I 2 p + I 3 p + R p =
      ∫ h, (((fiber h (h (j p hp0))).card : ℝ) ^ 2)⁻¹
        ∂Matrix.countSketchHashMeasure m p hm0 := by
    simp only [I, R, hp0, ↓reduceDIte]
    rw [← integral_add (integrable_countSketchHashMeasure hm0 _)
        (integrable_countSketchHashMeasure hm0 _),
      ← integral_add (integrable_countSketchHashMeasure hm0 _)
        (integrable_countSketchHashMeasure hm0 _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    have hx : (0 : ℝ) < (fiber h (h (j p hp0))).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨j p hp0, mem_fiber_self h (j p hp0)⟩
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_add,
      Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]
    field_simp [hx.ne', (by linarith : ((fiber h (h (j p hp0))).card : ℝ) + 1 ≠ 0),
      (by linarith : ((fiber h (h (j p hp0))).card : ℝ) + 2 ≠ 0)]
    ring
  simp only [hp0, ↓reduceDIte, ← hsum_int]; ring

/-- Remainder `O(p⁻³)` in the second expectation ratio of Lemma 4, independent of `𝒜`. -/
def expBinomRemainder (m p : ℕ) : ℝ :=
  if 2 ≤ p then
    expBinomUnitSecond m p / (m : ℝ) - (1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2)
  else 0

lemma expBinomRemainder_def (m p : ℕ) :
    expBinomRemainder m p =
      if 2 ≤ p then
        expBinomUnitSecond m p / (m : ℝ) - (1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2)
      else 0 := by rfl

/-- Remainder `O(p⁻²)` in the Theorem 1 lower bound. -/
def expBinomTh1Remainder (m p : ℕ) : ℝ :=
  if 2 ≤ p then (p : ℝ) * expBinomRemainder m p else 0

lemma expBinomTh1Remainder_def (m p : ℕ) :
    expBinomTh1Remainder m p = if 2 ≤ p then (p : ℝ) * expBinomRemainder m p else 0 := by rfl

/-- `expBinomRemainder m p = O(p⁻³)` as `p → ∞`. -/
lemma expBinomRemainder_isBigO (m : ℕ) (hm : 1 ≤ m) :
    expBinomRemainder m =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹ := by
  have hm0 : 0 < m := by omega
  let j₀ (p : ℕ) (hp : 0 < p) : Fin p := ⟨0, hp⟩
  have hsq3 :
      (fun p : ℕ ↦
        ((if hp : 0 < p then
          ∫ h, (((fiber h (h (j₀ p hp))).card : ℝ) ^ 2)⁻¹
            ∂Matrix.countSketchHashMeasure m p hm0
        else 0) - ((m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 +
          ((m : ℝ) - 3) * (m : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 3)))
        =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹ := by
    refine (integral_inv_fiberCard_sq_asymptotic m hm j₀).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp_ge (by omega))
  have hrat :
      (fun p : ℕ ↦
        1 / (p : ℝ) - (1 / ((p : ℝ) - 1) - 1 / ((p : ℝ) - 1) ^ 2) -
          ((m : ℝ) - 3) * (m : ℝ) / ((p : ℝ) - 1) ^ 3)
        =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (8 * (1 + |(m : ℝ) - 3| * (m : ℝ))) ?_
    filter_upwards [eventually_ge_atTop 2] with p hp2
    have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hp_pos : (0 : ℝ) < p := by linarith
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hid :
        1 / (p : ℝ) - (1 / ((p : ℝ) - 1) - 1 / ((p : ℝ) - 1) ^ 2) -
            ((m : ℝ) - 3) * (m : ℝ) / ((p : ℝ) - 1) ^ 3 =
          (((p : ℝ) - 1) - ((m : ℝ) - 3) * (m : ℝ) * p) / ((p : ℝ) * ((p : ℝ) - 1) ^ 3) := by
      field_simp [hp_pos.ne', hpm1.ne']; ring
    have hnum : |((p : ℝ) - 1) - ((m : ℝ) - 3) * (m : ℝ) * p| ≤
        (1 + |(m : ℝ) - 3| * (m : ℝ)) * p := by
      calc |((p : ℝ) - 1) - ((m : ℝ) - 3) * (m : ℝ) * p|
          ≤ |(p : ℝ) - 1| + |((m : ℝ) - 3) * (m : ℝ) * p| := abs_sub _ _
        _ ≤ p + |(m : ℝ) - 3| * (m : ℝ) * p := by
            rw [abs_of_pos hpm1, abs_mul, abs_mul, abs_of_pos hp_pos,
              abs_of_pos (by exact_mod_cast hm : (0 : ℝ) < m)]; linarith
        _ = (1 + |(m : ℝ) - 3| * (m : ℝ)) * p := by ring
    have hden : (p : ℝ) ^ 4 / 8 ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 3 := by
      have hp3 : (p : ℝ) ^ 3 / 8 ≤ ((p : ℝ) - 1) ^ 3 := by
        calc (p : ℝ) ^ 3 / 8 = ((p : ℝ) / 2) ^ 3 := by ring
          _ ≤ ((p : ℝ) - 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      nlinarith
    rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hp_pos (pow_pos hpm1 3)),
      Real.norm_of_nonneg (by positivity)]
    calc |((p : ℝ) - 1) - ((m : ℝ) - 3) * (m : ℝ) * p| / ((p : ℝ) * ((p : ℝ) - 1) ^ 3)
        ≤ ((1 + |(m : ℝ) - 3| * (m : ℝ)) * p) / ((p : ℝ) ^ 4 / 8) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 8 * (1 + |(m : ℝ) - 3| * (m : ℝ)) * ((p : ℝ) ^ 3)⁻¹ := by
          field_simp [hp_pos.ne']
  have hpow : (fun p : ℕ ↦ (1 / (p : ℝ)) * ((m - 1 : ℝ) / m) ^ p)
      =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹ := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 := const_pow_isBigO_inv_pow (by positivity : 0 ≤ (m - 1 : ℝ) / m)
      (by rw [div_lt_one (by positivity)]; linarith) 0 3
    refine (Asymptotics.IsBigO.of_norm_eventuallyLE ?_).trans h0
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [pow_zero, one_mul, one_div]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hp_ge)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine ((hrat.sub hpow).sub (hsq3.const_mul_left (m : ℝ)⁻¹)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with p hp2
  have hp1 : 1 ≤ p := by omega
  have hp0 : 0 < p := hp1
  have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  rw [expBinomRemainder_def, ite_eq_left_iff.mpr (fun h ↦ (h hp2).elim),
    expBinomUnitSecond_eq_sub hm hp1 (j₀ p hp0),
    integral_inv_fiberCard_iid hm hp1 (j₀ p hp0)]
  simp only [hp0, ↓reduceDIte]
  field_simp [hm_ne, hpm1, hp_ne]; ring

/-- `expBinomTh1Remainder m p = O(p⁻²)` as `p → ∞`. -/
lemma expBinomTh1Remainder_isBigO (m : ℕ) (hm : 1 ≤ m) :
    expBinomTh1Remainder m =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹ := by
  have h := (Asymptotics.isBigO_refl (fun p : ℕ ↦ (p : ℝ)) Filter.atTop).mul
    (expBinomRemainder_isBigO m hm)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with p hp2
    simp only [expBinomTh1Remainder_def, hp2, ↓reduceIte]
  · filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
    field_simp [hp_pos.ne']

/-- Exact formula for Lemma 4, equation (21) in terms of `expBinomRemainder`. -/
lemma lemma_expBinomRatio_second_eq {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (A : Finset (Fin p)) (j : Fin p) :
    ∫ h, ((A ∩ (fiber h (h j) \ {j})).card : ℝ) / ((fiber h (h j)).card : ℝ) ^ 2
        ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega)) =
      (m : ℝ) * (((A.card : ℝ) - if j ∈ A then 1 else 0) / ((p : ℝ) - 1)) *
        (1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 + expBinomRemainder m p) := by
  have hm0 : 0 < m := by omega
  have hp0 : 0 < p := by omega
  simp_rw [div_eq_mul_inv]
  rw [integral_activeCollisionCount_mul_iid hm0 hp A j (fun n ↦ ((n : ℝ) ^ 2)⁻¹)]
  have heq :
      ∫ h, (((fiber h (h j)).card : ℝ) - 1) * (((fiber h (h j)).card : ℝ) ^ 2)⁻¹
          ∂Matrix.countSketchHashMeasure m p hm0 = expBinomUnitSecond m p := by
    simpa [div_eq_mul_inv] using integral_fiberCard_sub_one_div_sq_iid hm0 hp0 j
  have hrem :
      1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 + expBinomRemainder m p =
        expBinomUnitSecond m p / (m : ℝ) := by
    simp only [expBinomRemainder_def, hp, ↓reduceIte]; ring
  simp only [div_eq_mul_inv] at hrem
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [heq, hrem]; field_simp [hm_ne]

/-- Asymptotic Lemma 4, equation (21): expectation of `|𝒜 ∩ h⁻¹(h(j)) \ {j}| / |h⁻¹(h(j))|²`
with `O(p⁻³)` remainder uniform in `𝒜`. -/
lemma lemma_expBinomRatio_second (m : ℕ) (hm : 1 ≤ m) (A : ∀ p : ℕ, Finset (Fin p))
    (j : ∀ p : ℕ, 0 < p → Fin p) :
    (fun p : ℕ ↦
      (if hp : 0 < p then
        ∫ h, ((A p ∩ (fiber h (h (j p hp)) \ {j p hp})).card : ℝ) /
          ((fiber h (h (j p hp))).card : ℝ) ^ 2
          ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))
      else 0) -
        (m : ℝ) * (((A p).card : ℝ) -
          if hp : 0 < p then (if j p hp ∈ A p then 1 else 0) else 0) /
          ((p : ℝ) - 1) * (1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2))
      =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹ := by
  refine (Asymptotics.IsBigO.of_bound (2 * (m : ℝ)) ?_).trans (expBinomRemainder_isBigO m hm)
  filter_upwards [eventually_ge_atTop 2] with p hp2
  have hp_pos : 0 < p := by omega
  have hle : ((A p).card : ℝ) - (if j p hp_pos ∈ A p then 1 else 0) ≤ p := by
    have hc : ((A p).card : ℝ) ≤ p := by
      exact_mod_cast (Finset.card_le_univ (A p)).trans_eq (Fintype.card_fin p)
    split_ifs <;> linarith
  have hnn : 0 ≤ ((A p).card : ℝ) - (if j p hp_pos ∈ A p then 1 else 0) := by
    split_ifs with hj
    · have : (1 : ℝ) ≤ (A p).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨j p hp_pos, hj⟩
      linarith
    · rw [sub_zero]; positivity
  have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hpm1 : (0 : ℝ) < p - 1 := by linarith
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hcoeff :
      (m : ℝ) * (((A p).card : ℝ) - (if j p hp_pos ∈ A p then 1 else 0)) / ((p : ℝ) - 1) ≤
        2 * (m : ℝ) := by
    rw [div_le_iff₀ hpm1]
    have hmp : (m : ℝ) * (((A p).card : ℝ) - (if j p hp_pos ∈ A p then 1 else 0)) ≤
        (m : ℝ) * p := mul_le_mul_of_nonneg_left hle hm_nn
    nlinarith
  simp only [hp_pos, ↓reduceDIte, lemma_expBinomRatio_second_eq hm hp2 (A p) (j p hp_pos)]
  have hdiff :
      (m : ℝ) * ((((A p).card : ℝ) - if j p hp_pos ∈ A p then 1 else 0) / ((p : ℝ) - 1)) *
          (1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 + expBinomRemainder m p) -
        (m : ℝ) * (((A p).card : ℝ) - if j p hp_pos ∈ A p then 1 else 0) / ((p : ℝ) - 1) *
          (1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2) =
        ((m : ℝ) * (((A p).card : ℝ) - if j p hp_pos ∈ A p then 1 else 0) / ((p : ℝ) - 1)) *
          expBinomRemainder m p := by ring
  calc ‖(m : ℝ) * ((((A p).card : ℝ) - if j p hp_pos ∈ A p then 1 else 0) / ((p : ℝ) - 1)) *
          (1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 + expBinomRemainder m p) -
        (m : ℝ) * (((A p).card : ℝ) - if j p hp_pos ∈ A p then 1 else 0) / ((p : ℝ) - 1) *
          (1 / ((p : ℝ) - 1) - ((m : ℝ) + 1) / ((p : ℝ) - 1) ^ 2)‖
      = ‖((m : ℝ) * (((A p).card : ℝ) - if j p hp_pos ∈ A p then 1 else 0) / ((p : ℝ) - 1)) *
          expBinomRemainder m p‖ := by rw [hdiff]
    _ = ((m : ℝ) * (((A p).card : ℝ) - if j p hp_pos ∈ A p then 1 else 0) / ((p : ℝ) - 1)) *
          ‖expBinomRemainder m p‖ := by
        rw [norm_mul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hm_nn hnn) hpm1.le)]
    _ ≤ (2 * (m : ℝ)) * ‖expBinomRemainder m p‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

end CombinatorialMoments

end Papers.arxiv_2312_00130
