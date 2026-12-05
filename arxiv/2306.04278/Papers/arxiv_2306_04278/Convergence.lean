module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.GlivenkoCantelli
public import Papers.arxiv_2306_04278.PermutationsAndConvergence
public import Papers.arxiv_2306_04278.RandomOrder

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi

/-!
# Consistency and Almost-Sure Convergence to the Recursive Separable Permuton

This module formalizes Proposition 3.10 (consistency of the recursive separable permutation
sequence) and Theorem 1.2 (almost-sure convergence of `λ_n` and `σ^{(n),p}` to `μ^{rec}_p`) of
Valentin Féray and Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
permutations* (`arXiv:2306.04278`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».isSeparablePerm_recSepPermPath`,
  `Papers.«arxiv-2306.04278».isSeparablePerm_recSepPerm`: separability of `σ^{(n),p}`.
* `Papers.«arxiv-2306.04278».isConsistentPermSeq_recSepPermPath`,
  `Papers.«arxiv-2306.04278».isConsistentPermSeq_recLambda`: Proposition 3.10 (`σ^{(n),p}` and
  `λ_n` form consistent permutation sequences).
* `Papers.«arxiv-2306.04278».goodEvent_tendsto_empiricalStepFun_ae`,
  `Papers.«arxiv-2306.04278».goodEvent_tendsto_empiricalPermuton_recLambda`,
  `Papers.«arxiv-2306.04278».ae_tendsto_empiricalPermuton_recLambda`,
  `Papers.«arxiv-2306.04278».ae_exists_tendsto_empiricalPermuton_recSepPermPath`,
  `Papers.«arxiv-2306.04278».recMarkovPermutonLimit`,
  `Papers.«arxiv-2306.04278».ae_tendsto_empiricalPermuton_recSepPermPath`,
  `Papers.«arxiv-2306.04278».map_recMarkovPermutonLimit`: Theorem 1.2 (almost-sure permuton
  convergence on `ΩSeq` and `ΩMarkov`, and distributional identification of the limit).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Separability and Proposition 3.10 (Consistency of Permutations) -/

private lemma isSeparablePerm_perm1 : PatternPerm.perm1.IsSeparablePerm := by
  simpa only [SignedIncBinTree.evalPerm_leaf] using
    SignedIncBinTree.leaf.isSeparablePerm_evalPerm

/-- Every state `recSepPermPath c n` of the recursive Markov chain is separable. -/
theorem isSeparablePerm_recSepPermPath (c : ΩMarkov) (n : ℕ) :
    (recSepPermPath c n).IsSeparablePerm := by
  induction n with
  | zero => rw [recSepPermPath_zero]; exact isSeparablePerm_perm1
  | succ n ih =>
    rw [recSepPermPath_succ]
    exact PatternPerm.isSeparablePerm_inflate ih (c n).2 _

/-- Every state `recSepPerm c n` is separable. -/
theorem isSeparablePerm_recSepPerm (c : ΩMarkov) (n : ℕ) :
    (recSepPerm c n).IsSeparablePerm := by
  cases n with
  | zero => rw [recSepPerm_zero]; exact isSeparablePerm_perm1
  | succ m => rw [recSepPerm_succ]; exact isSeparablePerm_recSepPermPath c m

private def recSepPermPrefix :
    (n : ℕ) → (∀ k : Set.Iio n, Fin (k.val + 1) × Bool) → {π : PatternPerm // π.size = n + 1}
  | 0, _ => ⟨PatternPerm.perm1, rfl⟩
  | n + 1, x =>
    let prev := recSepPermPrefix n fun k ↦ x ⟨k.val, Nat.lt_succ_of_lt k.2⟩
    let step := x ⟨n, Nat.lt_succ_self n⟩
    ⟨prev.1.inflate step.2 (step.1.cast prev.2.symm), by rw [PatternPerm.size_inflate, prev.2]⟩

private lemma recSepPermPath_eq_recSepPermPrefix (c : ΩMarkov) (n : ℕ) :
    recSepPermPath c n = (recSepPermPrefix n ((Set.Iio n).domRestrict c)).1 := by
  induction n with
  | zero => rw [recSepPermPath_zero]; rfl
  | succ n ih =>
    rw [recSepPermPath_succ]
    exact PatternPerm.inflate_congr ih (c n).2 rfl

private lemma measurable_recSepPermPrefix (n : ℕ) :
    Measurable (fun x : ∀ k : Set.Iio n, Fin (k.val + 1) × Bool ↦ (recSepPermPrefix n x).1) :=
  Measurable.of_discrete

/-- Joint law of `(σ^{(n + 1), p}, (R_n, S_{n + 1}))` under `recMarkovMeasure p`: the current
state `recSepPermPath c n` and the `(n + 1)`-th step `c n` are independent. -/
theorem map_recSepPermPath_prod_coord (p : unitInterval) (n : ℕ) :
    (recMarkovMeasure p).map (fun c : ΩMarkov ↦ (recSepPermPath c n, c n)) =
      ((recMarkovMeasure p).map fun c ↦ recSepPermPath c n).prod
        ((uniformOn (Set.univ : Set (Fin (n + 1)))).prod (bernoulliMeasure true false p)) := by
  let P : ∀ k : ℕ, Measure (Fin (k + 1) × Bool) := fun k ↦
    (uniformOn (Set.univ : Set (Fin (k + 1)))).prod (bernoulliMeasure true false p)
  have hP : ∀ k : ℕ, IsProbabilityMeasure (P k) := fun k ↦ by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (k + 1)))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    infer_instance
  let f : (∀ k : Set.Iio n, Fin (k.val + 1) × Bool) → PatternPerm :=
    fun x ↦ (recSepPermPrefix n x).1
  let g : (∀ k : ({n} : Set ℕ), Fin (k.val + 1) × Bool) → Fin (n + 1) × Bool :=
    fun y ↦ y ⟨n, rfl⟩
  have hf : Measurable f := measurable_recSepPermPrefix n
  have hg : Measurable g := measurable_pi_apply (⟨n, rfl⟩ : ({n} : Set ℕ))
  have hcomp : (fun c : ΩMarkov ↦ (recSepPermPath c n, c n)) =
      Prod.map f g ∘ fun c : ΩMarkov ↦
        ((Set.Iio n).domRestrict c, ({n} : Set ℕ).domRestrict c) := by
    ext c <;> simp [f, g, recSepPermPath_eq_recSepPermPrefix]
  have hdisj : Disjoint (Set.Iio n) ({n} : Set ℕ) :=
    Set.disjoint_singleton_right.mpr (lt_irrefl n)
  have hm_pair : Measurable (fun c : ΩMarkov ↦
      ((Set.Iio n).domRestrict c, ({n} : Set ℕ).domRestrict c)) :=
    (Set.measurable_restrict (Set.Iio n)).prodMk (Set.measurable_restrict ({n} : Set ℕ))
  rw [hcomp, ← Measure.map_map (hf.prodMap hg) hm_pair, recMarkovMeasure_def]
  change ((Measure.infinitePi P).map (fun c ↦ ((Set.Iio n).domRestrict c,
      ({n} : Set ℕ).domRestrict c))).map (Prod.map f g) = _
  rw [TauCeti.Probability.infinitePi_map_pair_domRestrict P hdisj,
    ← Measure.map_prod_map _ _ hf hg]
  have hleft : (Measure.infinitePi fun i : Set.Iio n ↦ P i.val).map f =
      (Measure.infinitePi P).map fun c ↦ recSepPermPath c n := by
    have heq : (fun c : ΩMarkov ↦ recSepPermPath c n) = f ∘ (Set.Iio n).domRestrict := by
      ext c; simp [f, recSepPermPath_eq_recSepPermPrefix]
    rw [heq, ← Measure.map_map hf (Set.measurable_restrict (Set.Iio n)),
      Measure.infinitePi_map_restrict']
  have hright : (Measure.infinitePi fun i : ({n} : Set ℕ) ↦ P i.val).map g = P n :=
    (Measure.infinitePi_map_eval (fun i : ({n} : Set ℕ) ↦ P i.val) ⟨n, rfl⟩)
  rw [hleft, hright]

private lemma lintegral_uniformOn_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(uniformOn (Set.univ : Set α)) = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, f a := by
  rw [lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [uniformOn_univ, Measure.count_singleton, one_div, mul_comm]

private lemma lintegral_finset_sum_disc {α ι : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, lintegral_add_left Measurable.of_discrete, ih]

private lemma map_recSepPermPath_succ (p : unitInterval) (n : ℕ) :
    let ν := (recMarkovMeasure p).map fun c ↦ recSepPermPath c n
    let η := (uniformOn (Set.univ : Set (Fin (n + 1)))).prod (bernoulliMeasure true false p)
    let step : PatternPerm × (Fin (n + 1) × Bool) → PatternPerm := fun q ↦
      if h : q.1.size = n + 1 then q.1.inflate q.2.2 (q.2.1.cast h.symm) else q.1
    (recMarkovMeasure p).map (fun c ↦ recSepPermPath c (n + 1)) = (ν.prod η).map step := by
  intro ν η step
  have hm_pair : Measurable (fun c : ΩMarkov ↦ (recSepPermPath c n, c n)) :=
    ((measurable_pi_apply n).comp measurable_recSepPermPath).prodMk (measurable_pi_apply n)
  rw [← map_recSepPermPath_prod_coord p n]
  rw [Measure.map_map (g := step) (f := fun c : ΩMarkov ↦ (recSepPermPath c n, c n))
    Measurable.of_discrete hm_pair]
  refine Measure.map_congr (Eventually.of_forall fun c ↦ ?_)
  dsimp only [Function.comp_def, step]
  rw [dite_eq_left (size_recSepPermPath c n), recSepPermPath_succ]

private def deletePos_inflate_nonadj_equiv (n : ℕ) :
    {q : Fin (n + 1) × Fin (n + 2) // q.2.val < q.1.val ∨ q.1.val + 1 < q.2.val} ≃
      Fin (n + 1) × Fin n where
  toFun q :=
    (⟨if q.1.2.val > q.1.1.val then q.1.2.val - 1 else q.1.2.val,
        by have := q.1.2.isLt; have := q.1.1.isLt; have := q.2; split_ifs <;> omega⟩,
      ⟨if q.1.1.val > q.1.2.val then q.1.1.val - 1 else q.1.1.val,
        by have := q.1.1.isLt; have := q.1.2.isLt; have := q.2; split_ifs <;> omega⟩)
  invFun p :=
    ⟨if p.1.val ≤ p.2.val then
        (⟨p.2.val + 1, by have := p.2.isLt; omega⟩, ⟨p.1.val, by have := p.1.isLt; omega⟩)
      else
        (⟨p.2.val, by have := p.2.isLt; omega⟩, ⟨p.1.val + 1, by have := p.1.isLt; omega⟩),
      by split_ifs <;> simp <;> omega⟩
  left_inv := by
    rintro ⟨⟨r, j⟩, h⟩
    dsimp only at h
    have hr := r.isLt; have hj := j.isLt
    rcases h with h | h
    · have h1 : ¬ j.val > r.val := by omega
      have h2 : r.val > j.val := h
      have h3 : j.val ≤ r.val - 1 := by omega
      ext
      · dsimp only; simp [h1, h2, h3]; omega
      · dsimp only; simp [h1, h2, h3]
    · have h1 : j.val > r.val := by omega
      have h2 : ¬ r.val > j.val := by omega
      have h3 : ¬ j.val - 1 ≤ r.val := by omega
      ext
      · dsimp only; simp [h1, h2, h3]
      · dsimp only; simp [h1, h2, h3]; omega
  right_inv := by
    rintro ⟨x, y⟩
    have hx := x.isLt; have hy := y.isLt
    by_cases hxy : x.val ≤ y.val
    · have h1 : ¬ x.val > y.val + 1 := by omega
      have h2 : y.val + 1 > x.val := by omega
      ext <;> simp [hxy, h1, h2]
    · have h1 : x.val + 1 > y.val := by omega
      have h2 : ¬ y.val > x.val + 1 := by omega
      ext <;> simp [hxy, h1, h2]

private def deletePos_inflate_adj_equiv (n : ℕ) :
    {q : Fin (n + 1) × Fin (n + 2) // q.2.val = q.1.val ∨ q.2.val = q.1.val + 1} ≃
      Fin (n + 1) × Bool where
  toFun q := (q.1.1, decide (q.1.2.val = q.1.1.val))
  invFun p :=
    ⟨(p.1, if p.2 then p.1.castSucc else p.1.succ),
      by cases p.2 <;> simp⟩
  left_inv := by
    rintro ⟨⟨r, j⟩, h⟩
    dsimp only at h
    rcases h with h | h
    · ext
      · rfl
      · simp [h]
    · have hne : j.val ≠ r.val := by omega
      ext
      · rfl
      · simp [h]
  right_inv := by
    rintro ⟨r, b⟩
    cases b <;> ext <;> simp

private lemma deletePos_inflate_cast_eq {n : ℕ} {τ : PatternPerm} (hτ : τ.size = n + 1)
    (s : Bool) (r : Fin (n + 1)) (j : Fin (n + 2)) :
    (τ.inflate s (r.cast hτ.symm)).deletePos
      (by rw [PatternPerm.size_inflate, hτ]; omega)
      (j.cast (by rw [PatternPerm.size_inflate, hτ])) =
      if hj_lt : j.val = r.val then τ
      else if hj_gt : j.val = r.val + 1 then τ
      else
        (τ.deletePos (by omega)
          ⟨if j.val > r.val then j.val - 1 else j.val,
            by have := j.isLt; have := r.isLt; split_ifs <;> omega⟩).inflate s
          ⟨if r.val > j.val then r.val - 1 else r.val, by
            rw [PatternPerm.size_deletePos]
            have := j.isLt; have := r.isLt; split_ifs <;> omega⟩ := by
  let σ' := τ.inflate s (r.cast hτ.symm)
  let jσ : Fin σ'.size := j.cast (by rw [PatternPerm.size_inflate, hτ])
  by_cases hj_lt : j.val = r.val
  · rw [dite_eq_left hj_lt]
    have hj_eq : jσ = ⟨(r.cast hτ.symm).val, by rw [PatternPerm.size_inflate]; omega⟩ :=
      Fin.ext hj_lt
    change σ'.deletePos _ jσ = τ
    rw [hj_eq]
    exact PatternPerm.deletePos_inflate_left τ s (r.cast hτ.symm)
  · rw [dite_eq_right hj_lt]
    by_cases hj_gt : j.val = r.val + 1
    · rw [dite_eq_left hj_gt]
      have hj_eq : jσ = ⟨(r.cast hτ.symm).val + 1, by rw [PatternPerm.size_inflate]; omega⟩ :=
        Fin.ext hj_gt
      change σ'.deletePos _ jσ = τ
      rw [hj_eq]
      exact PatternPerm.deletePos_inflate_right τ s (r.cast hτ.symm)
    · rw [dite_eq_right hj_gt]
      have hj_ne : jσ.val < (r.cast hτ.symm).val ∨ (r.cast hτ.symm).val + 1 < jσ.val := by
        dsimp [jσ]; omega
      exact PatternPerm.deletePos_inflate_of_ne τ s (r.cast hτ.symm) hj_ne

private lemma recSepPermPath_bind_uniformDeleteKernel (p : unitInterval) :
    ∀ n : ℕ,
      (((recMarkovMeasure p).map fun c ↦ recSepPermPath c (n + 1)).bind uniformDeleteKernel) =
        (recMarkovMeasure p).map fun c ↦ recSepPermPath c n := by
  let ν : ℕ → Measure PatternPerm := fun k ↦ (recMarkovMeasure p).map fun c ↦ recSepPermPath c k
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ by
    have hm : Measurable (fun c : ΩMarkov ↦ recSepPermPath c k) :=
      (measurable_pi_apply k).comp measurable_recSepPermPath
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hν_supp : ∀ k, ν k (PatternPerm.permsOfSize (k + 1) : Set PatternPerm)ᶜ = 0 := fun k ↦ by
    have hm : Measurable (fun c : ΩMarkov ↦ recSepPermPath c k) :=
      (measurable_pi_apply k).comp measurable_recSepPermPath
    dsimp only [ν]
    rw [Measure.map_apply hm (Finset.measurableSet _).compl]
    have hemp : (fun c ↦ recSepPermPath c k) ⁻¹'
        (PatternPerm.permsOfSize (k + 1) : Set PatternPerm)ᶜ = ∅ := by
      ext c; simp [PatternPerm.mem_permsOfSize, size_recSepPermPath]
    rw [hemp, measure_empty]
  intro n
  induction n with
  | zero =>
    refine Measure.ext_of_singleton fun π ↦ ?_
    let ind : PatternPerm → ℝ≥0∞ := ({π} : Set PatternPerm).indicator (1 : PatternPerm → ℝ≥0∞)
    have hstep := map_recSepPermPath_succ p 0
    let η0 := (uniformOn (Set.univ : Set (Fin 1))).prod (bernoulliMeasure true false p)
    let step0 : PatternPerm × (Fin 1 × Bool) → PatternPerm := fun q ↦
      if h : q.1.size = 1 then q.1.inflate q.2.2 (q.2.1.cast h.symm) else q.1
    change ((ν 1).bind uniformDeleteKernel) {π} = (ν 0) {π}
    rw [Measure.bind_apply (measurableSet_singleton π) measurable_uniformDeleteKernel.aemeasurable,
      show ν 1 = ((ν 0).prod η0).map step0 from hstep,
      lintegral_map (Measurable.of_discrete) (Measurable.of_discrete), lintegral_prod]
    swap; · exact (Measurable.of_discrete).aemeasurable
    have hae : (fun τ : PatternPerm ↦ ∫⁻ q : Fin 1 × Bool,
        uniformDeleteKernel (step0 (τ, q)) {π} ∂η0) =ᵐ[ν 0] ind := by
      filter_upwards [ae_iff.mpr (hν_supp 0)] with τ hτ
      have hτ_sz : τ.size = 1 := PatternPerm.mem_permsOfSize.mp (by simpa using hτ)
      have hm_q : Measurable (fun q : Fin 1 × Bool ↦ uniformDeleteKernel (step0 (τ, q)) {π}) :=
        Measurable.of_discrete
      dsimp only [η0]
      rw [lintegral_prod _ hm_q.aemeasurable]
      have hinner : ∀ (r : Fin 1),
          (∫⁻ s : Bool, uniformDeleteKernel (step0 (τ, (r, s))) {π}
              ∂bernoulliMeasure true false p) = ind τ := fun r ↦ by
        refine (lintegral_congr_ae (Eventually.of_forall fun s ↦ ?_)).trans
          (by rw [lintegral_const, measure_univ, mul_one])
        dsimp only [step0]
        rw [dite_eq_left hτ_sz, uniformDeleteKernel_def,
          dite_eq_left (by rw [PatternPerm.size_inflate, hτ_sz]; omega)]
        have hsz2 : (τ.inflate s (r.cast hτ_sz.symm)).size = 2 := by
          rw [PatternPerm.size_inflate, hτ_sz]
        have hr0 : r = 0 := Subsingleton.elim r 0
        subst hr0
        have hsum2 : (∑ j : Fin (τ.inflate s ((0 : Fin 1).cast hτ_sz.symm)).size,
            (ENNReal.ofReal ((τ.inflate s ((0 : Fin 1).cast hτ_sz.symm)).size : ℝ)⁻¹ •
              Measure.dirac ((τ.inflate s ((0 : Fin 1).cast hτ_sz.symm)).deletePos
                (by rw [PatternPerm.size_inflate, hτ_sz]; decide) j)))
              {π} =
            ENNReal.ofReal (2 : ℝ)⁻¹ * (2 * ind τ) := by
          rw [FunLike.coe_sum, Finset.sum_apply, ← Equiv.sum_comp (finCongr hsz2.symm)]
          have hcoeff : ENNReal.ofReal ((τ.inflate s ((0 : Fin 1).cast hτ_sz.symm)).size : ℝ)⁻¹ =
              ENNReal.ofReal (2 : ℝ)⁻¹ := by rw [hsz2]; norm_num
          simp only [finCongr_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_singleton π), hcoeff, Fin.sum_univ_two]
          have h0 := deletePos_inflate_cast_eq hτ_sz s 0 0
          have h1 := deletePos_inflate_cast_eq hτ_sz s 0 1
          simp only [Fin.val_zero, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero, zero_add] at h0 h1
          change ENNReal.ofReal (2 : ℝ)⁻¹ * ind _ + ENNReal.ofReal (2 : ℝ)⁻¹ * ind _ = _
          rw [h0, h1, ← mul_add, ← two_mul]
        rw [hsum2, ← mul_assoc]
        have h2eq : ENNReal.ofReal (2 : ℝ)⁻¹ * (2 : ℝ≥0∞) = 1 := by
          rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
        rw [h2eq, one_mul]
      simp_rw [hinner, lintegral_const, measure_univ, mul_one]
    rw [lintegral_congr_ae hae]
    exact lintegral_indicator_one (measurableSet_singleton π)
  | succ m ih =>
    let n := m + 1
    refine Measure.ext_of_singleton fun π ↦ ?_
    let ind : PatternPerm → ℝ≥0∞ := ({π} : Set PatternPerm).indicator (1 : PatternPerm → ℝ≥0∞)
    have hstep := map_recSepPermPath_succ p n
    let ηn := (uniformOn (Set.univ : Set (Fin (n + 1)))).prod (bernoulliMeasure true false p)
    let stepn : PatternPerm × (Fin (n + 1) × Bool) → PatternPerm := fun q ↦
      if h : q.1.size = n + 1 then q.1.inflate q.2.2 (q.2.1.cast h.symm) else q.1
    let g_del : PatternPerm → Bool → Fin (n + 1) → Fin n → ℝ≥0∞ := fun τ s X Y ↦
      if hτ : τ.size = n + 1 then
        ind ((τ.deletePos (by omega) (X.cast hτ.symm)).inflate s
          (Y.cast (by rw [PatternPerm.size_deletePos, hτ]; simp)))
      else 0
    change ((ν (n + 1)).bind uniformDeleteKernel) {π} = (ν n) {π}
    rw [Measure.bind_apply (measurableSet_singleton π) measurable_uniformDeleteKernel.aemeasurable,
      show ν (n + 1) = ((ν n).prod ηn).map stepn from hstep,
      lintegral_map (Measurable.of_discrete) (Measurable.of_discrete), lintegral_prod]
    swap; · exact (Measurable.of_discrete).aemeasurable
    have hpt : ∀ τ : PatternPerm, τ.size = n + 1 →
        (∫⁻ q : Fin (n + 1) × Bool, uniformDeleteKernel (stepn (τ, q)) {π} ∂ηn) =
          ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * (2 * ind τ) +
            ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
              ∑ X : Fin (n + 1), ∑ Y : Fin n,
                ∫⁻ s : Bool, g_del τ s X Y ∂(bernoulliMeasure true false p) := fun τ hτ ↦ by
      have hm_q : Measurable
          (fun q : Fin (n + 1) × Bool ↦ uniformDeleteKernel (stepn (τ, q)) {π}) :=
        Measurable.of_discrete
      dsimp only [ηn]
      rw [lintegral_prod_symm _ hm_q.aemeasurable]
      have hs_eq : ∀ s : Bool,
          (∫⁻ r : Fin (n + 1), uniformDeleteKernel (stepn (τ, (r, s))) {π}
              ∂uniformOn (Set.univ : Set (Fin (n + 1)))) =
            ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * (2 * ind τ) +
              ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
                ∑ X : Fin (n + 1), ∑ Y : Fin n, g_del τ s X Y := fun s ↦ by
        rw [lintegral_uniformOn_univ, Fintype.card_fin]
        have hterm : ∀ r : Fin (n + 1),
            uniformDeleteKernel (stepn (τ, (r, s))) {π} =
              ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin (n + 2),
                if hj1 : j.val = r.val then ind τ
                else if hj2 : j.val = r.val + 1 then ind τ
                else ind
                  ((τ.deletePos (by omega)
                    ⟨if j.val > r.val then j.val - 1 else j.val,
                      by have := j.isLt; have := r.isLt; split_ifs <;> omega⟩).inflate s
                    ⟨if r.val > j.val then r.val - 1 else r.val, by
                      rw [PatternPerm.size_deletePos]
                      have := j.isLt; have := r.isLt; split_ifs <;> omega⟩) := fun r ↦ by
          dsimp only [stepn]
          rw [dite_eq_left hτ, uniformDeleteKernel_def,
            dite_eq_left (by rw [PatternPerm.size_inflate, hτ]; omega)]
          have hsz2 : (τ.inflate s (r.cast hτ.symm)).size = n + 2 := by
            rw [PatternPerm.size_inflate, hτ]
          rw [FunLike.coe_sum, Finset.sum_apply, ← Equiv.sum_comp (finCongr hsz2.symm),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [finCongr_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_singleton π)]
          have hcoeff : ENNReal.ofReal ((τ.inflate s (r.cast hτ.symm)).size : ℝ)⁻¹ =
              ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [hsz2, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
          rw [hcoeff]
          congr 1
          have hd := deletePos_inflate_cast_eq hτ s r j
          change ind ((τ.inflate s (r.cast hτ.symm)).deletePos _ (j.cast hsz2.symm)) = _
          rw [hd]
          by_cases hj1 : j.val = r.val
          · simp_rw [dite_eq_left hj1]
          · by_cases hj2 : j.val = r.val + 1
            · simp_rw [dite_eq_right hj1, dite_eq_left hj2]
            · simp_rw [dite_eq_right hj1, dite_eq_right hj2]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        have hsplit : (∑ q : Fin (n + 1) × Fin (n + 2),
            if hj1 : q.2.val = q.1.val then ind τ
            else if hj2 : q.2.val = q.1.val + 1 then ind τ
            else ind
              ((τ.deletePos (by omega)
                ⟨if q.2.val > q.1.val then q.2.val - 1 else q.2.val,
                  by have := q.2.isLt; have := q.1.isLt; split_ifs <;> omega⟩).inflate s
                ⟨if q.1.val > q.2.val then q.1.val - 1 else q.1.val, by
                  rw [PatternPerm.size_deletePos]
                  have := q.2.isLt; have := q.1.isLt; split_ifs <;> omega⟩)) =
            (∑ _ : Fin (n + 1) × Bool, ind τ) +
              ∑ q : Fin (n + 1) × Fin n, g_del τ s q.1 q.2 := by
          classical
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun q : Fin (n + 1) × Fin (n + 2) ↦ q.2.val = q.1.val ∨ q.2.val = q.1.val + 1)]
          congr 1
          · rw [Finset.sum_subtype (Finset.univ.filter _)
              (p := fun q : Fin (n + 1) × Fin (n + 2) ↦ q.2.val = q.1.val ∨ q.2.val = q.1.val + 1)
              (fun _ ↦ by simp)]
            rw [← Equiv.sum_comp (deletePos_inflate_adj_equiv n).symm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rcases q with ⟨r, b⟩; cases b <;> simp [deletePos_inflate_adj_equiv]
          · have hnot : (Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 2) ↦
                ¬ (q.2.val = q.1.val ∨ q.2.val = q.1.val + 1)) =
                Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 2) ↦
                  q.2.val < q.1.val ∨ q.1.val + 1 < q.2.val := by
              ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hnot, Finset.sum_subtype (Finset.univ.filter _)
              (p := fun q : Fin (n + 1) × Fin (n + 2) ↦ q.2.val < q.1.val ∨ q.1.val + 1 < q.2.val)
              (fun _ ↦ by simp)]
            rw [← Equiv.sum_comp (deletePos_inflate_nonadj_equiv n).symm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rcases q with ⟨x, y⟩
            dsimp only [Function.comp_def]
            rw [show g_del τ s x y = ind ((τ.deletePos (by omega) (x.cast hτ.symm)).inflate s
                (y.cast (by rw [PatternPerm.size_deletePos, hτ]; simp))) from dite_eq_left hτ]
            have hx := x.isLt; have hy := y.isLt
            by_cases hxy : x.val ≤ y.val
            · have hq : ((deletePos_inflate_nonadj_equiv n).symm (x, y)).1 =
                  (⟨y.val + 1, by omega⟩, ⟨x.val, by omega⟩) := by
                change (if x.val ≤ y.val then _ else _) = _; simp [hxy]
              rw [hq, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
              refine congrArg ind (PatternPerm.inflate_congr
                (congrArg (τ.deletePos (by omega)) (Fin.ext (by
                  have hng : ¬ x.val > y.val + 1 := by omega
                  simp [hng])))
                s (by
                  have hgt : y.val + 1 > x.val := by omega
                  rw [Fin.val_cast]; dsimp only; simp only [hgt, ↓reduceIte]; omega))
            · have hq : ((deletePos_inflate_nonadj_equiv n).symm (x, y)).1 =
                  (⟨y.val, by omega⟩, ⟨x.val + 1, by omega⟩) := by
                change (if x.val ≤ y.val then _ else _) = _; simp [hxy]
              rw [hq, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
              refine congrArg ind (PatternPerm.inflate_congr
                (congrArg (τ.deletePos (by omega)) (Fin.ext (by
                  have hgt : x.val + 1 > y.val := by omega
                  simp [hgt])))
                s (by
                  have hng : ¬ y.val > x.val + 1 := by omega
                  rw [Fin.val_cast]; dsimp only; simp only [hng, ↓reduceIte]))
        rw [hsplit]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        rw [Fintype.sum_prod_type]
        have hmul1 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((n + 2 : ℕ) : ℝ≥0∞)⁻¹ *
            ((((n + 1 : ℕ) : ℝ≥0∞) * 2) * ind τ)) =
            ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * (2 * ind τ) := by
          have hne0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have hnet : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
          calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((n + 2 : ℕ) : ℝ≥0∞)⁻¹ *
                ((((n + 1 : ℕ) : ℝ≥0∞) * 2) * ind τ))
              = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)) *
                  (2 * ind τ)) := by ring
            _ = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * (2 * ind τ) := by
                  rw [ENNReal.inv_mul_cancel hne0 hnet, one_mul]
        rw [mul_add, mul_add, hmul1]; ring
      simp_rw [hs_eq]
      rw [lintegral_add_left measurable_const _, lintegral_const, measure_univ, mul_one,
        show (∫⁻ s : Bool, ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            ∑ X : Fin (n + 1), ∑ Y : Fin n, g_del τ s X Y ∂bernoulliMeasure true false p) =
          ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            ∑ X : Fin (n + 1), ∑ Y : Fin n, ∫⁻ s : Bool, g_del τ s X Y
              ∂bernoulliMeasure true false p by
          rw [lintegral_const_mul _ (Measurable.of_discrete), lintegral_finset_sum_disc _ _ _]
          congr 1; refine Finset.sum_congr rfl fun X _ ↦ ?_
          exact lintegral_finset_sum_disc _ _ _]
    have hae_τ := ae_iff.mpr (hν_supp n)
    have hsplit_τ :
        (∫⁻ τ : PatternPerm, ∫⁻ q : Fin (n + 1) × Bool,
            uniformDeleteKernel (stepn (τ, q)) {π} ∂ηn ∂(ν n)) =
          ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * (2 * (ν n) {π}) +
            ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
              ∫⁻ τ : PatternPerm, ∑ X : Fin (n + 1), ∑ Y : Fin n,
                ∫⁻ s : Bool, g_del τ s X Y ∂(bernoulliMeasure true false p) ∂(ν n) := by
      have hae_fun : (fun τ : PatternPerm ↦ ∫⁻ q : Fin (n + 1) × Bool,
            uniformDeleteKernel (stepn (τ, q)) {π} ∂ηn) =ᵐ[ν n]
          fun τ ↦ ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * (2 * ind τ) +
            ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
              ∑ X : Fin (n + 1), ∑ Y : Fin n,
                ∫⁻ s : Bool, g_del τ s X Y ∂(bernoulliMeasure true false p) :=
        hae_τ.mono fun τ hτ ↦ hpt τ (PatternPerm.mem_permsOfSize.mp hτ)
      have hind_int : ∫⁻ τ : PatternPerm, ind τ ∂(ν n) = (ν n) {π} :=
        lintegral_indicator_one (measurableSet_singleton π)
      rw [lintegral_congr_ae hae_fun,
        lintegral_add_left (Measurable.of_discrete) _,
        lintegral_const_mul _ (Measurable.of_discrete),
        lintegral_const_mul _ (Measurable.of_discrete),
        hind_int,
        lintegral_const_mul _ (Measurable.of_discrete)]
    have hbind_part :
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (∫⁻ τ : PatternPerm, ∑ X : Fin (n + 1), ∑ Y : Fin n,
              ∫⁻ s : Bool, g_del τ s X Y ∂(bernoulliMeasure true false p) ∂(ν n)) =
          (n : ℝ≥0∞) * (ν n) {π} := by
      let g : PatternPerm → ℝ≥0∞ := fun rho ↦ ∑ Y : Fin n, ∫⁻ s : Bool,
        if h : rho.size = n then ind (rho.inflate s (Y.cast h.symm)) else 0
        ∂(bernoulliMeasure true false p)
      have hae_g : (fun τ : PatternPerm ↦ ∑ X : Fin (n + 1), ∑ Y : Fin n,
            ∫⁻ s : Bool, g_del τ s X Y ∂(bernoulliMeasure true false p)) =ᵐ[ν n]
          fun τ ↦ ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ rho, g rho ∂(uniformDeleteKernel τ) := by
        filter_upwards [hae_τ] with τ hτ
        have hτ_sz : τ.size = n + 1 := PatternPerm.mem_permsOfSize.mp hτ
        have hτ_gt : 1 < τ.size := by omega
        rw [uniformDeleteKernel_def, dite_eq_left hτ_gt, lintegral_finsetSum_measure,
          ← Equiv.sum_comp (finCongr hτ_sz.symm)]
        simp_rw [finCongr_apply, lintegral_smul_measure, smul_eq_mul, lintegral_dirac,
          ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (τ.size : ℝ)), hτ_sz,
          ENNReal.ofReal_natCast, ← Finset.mul_sum]
        have hinv : ((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            ∑ X : Fin (n + 1), g (τ.deletePos hτ_gt (X.cast hτ_sz.symm))) =
            ∑ X : Fin (n + 1), g (τ.deletePos hτ_gt (X.cast hτ_sz.symm)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
            (ENNReal.natCast_ne_top (n + 1)), one_mul]
        rw [hinv]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        have hdel : (τ.deletePos hτ_gt (X.cast hτ_sz.symm)).size = n := by
          rw [PatternPerm.size_deletePos, hτ_sz]; simp
        dsimp only [g, g_del]
        refine Finset.sum_congr rfl fun Y _ ↦ lintegral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [dite_eq_left hτ_sz, dite_eq_left hdel]
      rw [lintegral_congr_ae hae_g, lintegral_const_mul _ (Measurable.of_discrete), ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
          (ENNReal.natCast_ne_top (n + 1)),
        one_mul, ← Measure.lintegral_bind measurable_uniformDeleteKernel.aemeasurable
          (Measurable.of_discrete).aemeasurable,
        ih]
      have hνm_eq : (ν n) {π} = ∫⁻ rho, ∫⁻ r : Fin n, ∫⁻ s : Bool,
          (if h : rho.size = n then ind (rho.inflate s (r.cast h.symm)) else 0)
          ∂(bernoulliMeasure true false p) ∂(uniformOn (Set.univ : Set (Fin n))) ∂(ν m) := by
        have hstepm := map_recSepPermPath_succ p m
        change (ν (m + 1)) {π} = _
        have hind_eq : (ν (m + 1)) {π} = ∫⁻ z, ind z ∂(ν (m + 1)) :=
          (lintegral_indicator_one (measurableSet_singleton π)).symm
        rw [hind_eq, show ν (m + 1) = ((ν m).prod ((uniformOn (Set.univ : Set (Fin n))).prod
            (bernoulliMeasure true false p))).map
            (fun q ↦ if h : q.1.size = m + 1 then q.1.inflate q.2.2 (q.2.1.cast h.symm) else q.1)
          from hstepm, lintegral_map (Measurable.of_discrete) (Measurable.of_discrete),
          lintegral_prod _ (Measurable.of_discrete).aemeasurable]
        refine lintegral_congr_ae ((ae_iff.mpr (hν_supp m)).mono fun rho hrho ↦ ?_)
        have hrho_sz : rho.size = m + 1 := PatternPerm.mem_permsOfSize.mp hrho
        dsimp only
        rw [lintegral_prod _ (Measurable.of_discrete).aemeasurable]
        refine lintegral_congr_ae (Eventually.of_forall fun r ↦
          lintegral_congr_ae (Eventually.of_forall fun s ↦ ?_))
        change ind (if h : rho.size = m + 1 then _ else _) =
          if h : rho.size = n then _ else _
        rw [dite_eq_left hrho_sz, dite_eq_left hrho_sz]
      have hswap_g : ∫⁻ rho, g rho ∂(ν m) = (n : ℝ≥0∞) * (ν n) {π} := by
        dsimp only [g]
        have hsum_eq : ∀ rho : PatternPerm,
            (∑ Y : Fin n, ∫⁻ s : Bool,
                (if h : rho.size = n then ind (rho.inflate s (Y.cast h.symm)) else 0)
                ∂(bernoulliMeasure true false p)) =
              (n : ℝ≥0∞) * ∫⁻ r : Fin n, ∫⁻ s : Bool,
                (if h : rho.size = n then ind (rho.inflate s (r.cast h.symm)) else 0)
                ∂(bernoulliMeasure true false p)
                ∂(uniformOn (Set.univ : Set (Fin n))) := fun rho ↦ by
          have : Nonempty (Fin n) := ⟨⟨0, Nat.succ_pos m⟩⟩
          rw [lintegral_uniformOn_univ, Fintype.card_fin, ← mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
              (ENNReal.natCast_ne_top n), one_mul]
        simp_rw [hsum_eq, lintegral_const_mul _ (Measurable.of_discrete), ← hνm_eq]
      exact hswap_g
    rw [hsplit_τ, mul_assoc ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹, hbind_part,
      ← mul_assoc ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ 2 _,
      ← mul_assoc ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ (n : ℝ≥0∞) _,
      ← add_mul, mul_comm ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ 2, mul_comm ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ (n : ℝ≥0∞),
      ← add_mul, show (2 : ℝ≥0∞) + (n : ℝ≥0∞) = ((n + 2 : ℕ) : ℝ≥0∞) by push_cast; ring,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1)))
        (ENNReal.natCast_ne_top (n + 2)), one_mul]

/-- **Proposition 3.10** (Markov form): the recursive separable permutations
`(σ^{(n + 1),p})_{n ≥ 0}` under `recMarkovMeasure p` form a consistent sequence of permutation
laws in `IsConsistentPermSeq`. -/
theorem isConsistentPermSeq_recSepPermPath (p : unitInterval) :
    IsConsistentPermSeq fun n ↦ (recMarkovMeasure p).map fun c ↦ recSepPermPath c n := by
  rw [isConsistentPermSeq_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ recSepPermPath_bind_uniformDeleteKernel p n⟩
  · have hm : Measurable (fun c : ΩMarkov ↦ recSepPermPath c n) :=
      (measurable_pi_apply n).comp measurable_recSepPermPath
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  · have hm : Measurable (fun c : ΩMarkov ↦ recSepPermPath c n) :=
      (measurable_pi_apply n).comp measurable_recSepPermPath
    rw [Measure.map_apply hm (Finset.measurableSet _).compl]
    have hemp : (fun c ↦ recSepPermPath c n) ⁻¹'
        (PatternPerm.permsOfSize (n + 1) : Set PatternPerm)ᶜ = ∅ := by
      ext c; simp [PatternPerm.mem_permsOfSize, size_recSepPermPath]
    rw [hemp, measure_empty]

/-- **Proposition 3.10** (coupled `λ_n` form): the permutations `(λ_{n + 1})_{n ≥ 0}` under
`recProbMeasure p` form a consistent sequence of permutation laws. -/
theorem isConsistentPermSeq_recLambda (p : unitInterval) :
    IsConsistentPermSeq fun n ↦ (recProbMeasure p).map fun ω ↦ recLambda ω.1 ω.2 (n + 1) := by
  have hcongr : (fun n ↦ (recProbMeasure p).map fun ω ↦ recLambda ω.1 ω.2 (n + 1)) =
      fun n ↦ (recMarkovMeasure p).map fun c ↦ recSepPermPath c n := by
    funext n
    simpa only [recSepPerm_succ] using map_recLambda_recProbMeasure p (n + 1)
  rw [hcongr]
  exact isConsistentPermSeq_recSepPermPath p

/-! ### 2. Theorem 1.2: Almost-Sure Convergence of `λ_n` and `σ^{(n),p}` -/

private lemma orderEmbOfFin_image_uVal_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ)
    (hcard : ((Finset.range (n + 1)).image (uVal u)).card = n + 1) (i : Fin (n + 1)) :
    ((Finset.range (n + 1)).image (uVal u)).orderEmbOfFin hcard i =
      uOrderStat u n i.castSucc := by
  let S := (Finset.range (n + 1)).image (uVal u)
  let e := Tuple.sort (uWithEnds u n)
  have hu_Ioo : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1 := fun _ hj ↦ goodEvent_mem_Ioo hu hj
  have hlast_eq : uOrderStat u n (Fin.last (n + 1)) = 1 := uOrderStat_last_of_goodEvent hu n
  have hmem_S : ∀ j : Fin (n + 1), uOrderStat u n j.castSucc ∈ S := fun j ↦ by
    have hlt_val : uOrderStat u n j.castSucc < 1 :=
      (strictMono_uOrderStat_of_goodEvent hu n (Fin.castSucc_lt_last j)).trans_eq hlast_eq
    have hne_last : e j.castSucc ≠ Fin.last (n + 1) := fun h ↦ by
      have h1 : uOrderStat u n j.castSucc = 1 := by
        rw [uOrderStat_def, h, uWithEnds_last]
      exact hlt_val.ne h1
    have hlt : (e j.castSucc).val < n + 1 := by
      have := (e j.castSucc).isLt
      have : (e j.castSucc).val ≠ n + 1 := fun h ↦
        hne_last (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    rw [uOrderStat_def]
    rcases Nat.eq_zero_or_pos (e j.castSucc).val with hj0 | hj_pos
    · rw [show e j.castSucc = 0 from Fin.ext hj0, uWithEnds_zero]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), uVal_zero u⟩
    · rw [show e j.castSucc = ⟨(e j.castSucc).val, (e j.castSucc).isLt⟩ from rfl,
        uWithEnds_mid u n hj_pos (by omega)]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hlt, uVal_of_pos u hj_pos⟩
  let iso := S.orderIsoOfFin hcard
  let f : Fin (n + 1) → Fin (n + 1) := fun j ↦ iso.symm ⟨uOrderStat u n j.castSucc, hmem_S j⟩
  have hf_mono : StrictMono f := fun a b hab ↦
    iso.symm.strictMono (show (⟨uOrderStat u n a.castSucc, _⟩ : S) <
      ⟨uOrderStat u n b.castSucc, _⟩ from strictMono_uOrderStat_of_goodEvent hu n hab)
  simpa [iso, f] using (congrArg (fun v : S ↦ (v : ℝ))
    (congrArg iso (congrFun hf_mono.eq_id i))).symm

private lemma empMeas_real_apply_set {u : ℕ → ℝ} (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    (empMeas u (n + 1)).real A =
      (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), A.indicator (1 : ℝ → ℝ) (uVal u j) := by
  classical
  have hsum : ∀ (s : Finset ℕ) (μ : ℕ → Measure ℝ) (E : Set ℝ),
      (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := fun s μ E ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert _ _ hi ih => simp only [Finset.sum_insert hi, add_apply, ih]
  rw [empMeas_of_pos u (Nat.succ_pos n), measureReal_def, smul_apply, smul_eq_mul, hsum,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · push_cast; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.dirac_apply' _ hA, Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  · intro j _; rw [Measure.dirac_apply' _ hA]; by_cases hj : uVal u j ∈ A <;> simp [hj]

private lemma empiricalStepFun_recLambda_eq_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent)
    (s : ℕ → Bool) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let c := Nat.ceil ((n + 1 : ℝ) * x)
    have hc1 : 1 ≤ c := Nat.one_le_ceil_iff.mpr (mul_pos (Nat.cast_add_one_pos n) hx.1)
    have hcn : c ≤ n + 1 :=
      Nat.ceil_le.mpr
        ((mul_le_of_le_one_right (Nat.cast_add_one_pos n).le hx.2.le).trans_eq
          (Nat.cast_add_one n).symm)
    let k : Fin (n + 1) := ⟨c - 1, by omega⟩
    empiricalStepFun (recLambda u s (n + 1)).perm x =
      (n + 1 : ℝ)⁻¹ +
        (empMeas u (n + 1)).real
          {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (uOrderStat u n k.castSucc)} := by
  classical
  intro c hc1 hcn k
  let τ := recLambda u s (n + 1)
  have hsz : τ.size = n + 1 := size_recLambda_of_goodEvent hu s n
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlt_cx : ((k.val : ℝ)) < (n + 1 : ℝ) * x := by
    by_contra hle; rw [not_lt] at hle
    have := Nat.ceil_le.mpr hle
    dsimp [k] at this; omega
  have hcx_le : (n + 1 : ℝ) * x ≤ (k.val : ℝ) + 1 := by
    have := Nat.le_ceil ((n + 1 : ℝ) * x)
    dsimp [k]; rw [Nat.cast_sub hc1, Nat.cast_one]; linarith
  have hx_Ioc : x ∈ Set.Ioc (((k.cast hsz.symm : Fin τ.size) : ℝ) / τ.size)
      ((((k.cast hsz.symm : Fin τ.size) : ℝ) + 1) / τ.size) := by
    rw [Set.mem_Ioc, Fin.val_cast, hsz, Nat.cast_add_one, div_lt_iff₀ hn_pos, le_div_iff₀ hn_pos]
    exact ⟨by linarith, by linarith⟩
  have hstep_val : empiricalStepFun τ.perm x =
      ((τ.perm (k.cast hsz.symm) : ℕ) + 1 : ℝ) / (n + 1 : ℝ) := by
    rw [empiricalStepFun_eq_on_Ioc τ.perm (k.cast hsz.symm) hx_Ioc]
    congr 1; exact_mod_cast hsz
  rw [hstep_val]
  let S := (Finset.range (n + 1)).image (uVal u)
  have hS : S.Nonempty :=
    ⟨uVal u 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos n))⟩
  have hτ_eq : τ = permOfRel S hS (recRel u s) := by
    rw [show τ = recLambda u s (n + 1) from rfl, recLambda_def, dite_eq_left (Nat.succ_pos n),
      dite_eq_left hS]
  have hS_sub : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1 := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [uVal_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rw [uVal_of_pos u hj]; exact Set.Ioo_subset_Icc_self (goodEvent_mem_Ioo hu hj)
  have hirr : ∀ x ∈ S, ¬ recRel u s x x := fun x _ ↦ recRel_irrefl u s x
  have htr : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, recRel u s x y → recRel u s y z → recRel u s x z :=
    fun _ _ _ _ _ _ ↦ recRel_trans u s
  have htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → recRel u s x y ∨ recRel u s y x := fun x hx y hy hxy ↦
    recRel_total_of_goodEvent hu s (hS_sub x hx) (hS_sub y hy) hxy
  have hval := val_permOfRel_add_one S hS (recRel u s) hirr htr htot
    ((k.cast hsz.symm).cast (congrArg PatternPerm.size hτ_eq))
  have hperm_val : (τ.perm (k.cast hsz.symm)).val =
      ((permOfRel S hS (recRel u s)).perm
        ((k.cast hsz.symm).cast (congrArg PatternPerm.size hτ_eq))).val := by
    have haux : ∀ {P Q : PatternPerm} (h : P = Q) (i : Fin P.size),
        (P.perm i).val = (Q.perm (i.cast (congrArg PatternPerm.size h))).val := by
      rintro P _ rfl i; rfl
    exact haux hτ_eq (k.cast hsz.symm)
  have hS_card : S.card = n + 1 := by
    rw [Finset.card_image_of_injOn (goodEvent_uVal_injective hu).injOn, Finset.card_range]
  have hemb_eq : S.orderEmbOfFin rfl
      (((k.cast hsz.symm).cast (congrArg PatternPerm.size hτ_eq)).cast
        (size_permOfRel S hS (recRel u s))) = uOrderStat u n k.castSucc := by
    have h1 := orderEmbOfFin_image_uVal_goodEvent hu n hS_card k
    have heq : ∀ (m : ℕ) (hm : S.card = m) (i₁ : Fin S.card) (i₂ : Fin m), i₁.val = i₂.val →
        S.orderEmbOfFin rfl i₁ = S.orderEmbOfFin hm i₂ := by
      rintro m rfl i₁ i₂ h; congr 1; exact Fin.ext h
    rw [heq (n + 1) hS_card _ k (by simp), h1]
  rw [hperm_val, ← Nat.cast_add_one, hval, hemb_eq]
  have hmeas_A : MeasurableSet
      {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (uOrderStat u n k.castSucc)} :=
    measurableSet_Icc.inter
      ((measurableSet_recRel u s).preimage (measurable_id.prodMk measurable_const))
  rw [empMeas_real_apply_set n hmeas_A]
  have hcard_filter :
      (S.filter fun y ↦ recRel u s y (uOrderStat u n k.castSucc)).card =
        ((Finset.range (n + 1)).filter fun j ↦
          recRel u s (uVal u j) (uOrderStat u n k.castSucc)).card := by
    symm
    refine Finset.card_bij (fun j _ ↦ uVal u j)
      (fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hj1, hj2⟩)
      (fun _ _ _ _ h ↦ goodEvent_uVal_injective hu h)
      (fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy1
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hy2⟩, rfl⟩)
  have hsum_eq :
      ((S.filter fun y ↦ recRel u s y (uOrderStat u n k.castSucc)).card : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (uOrderStat u n k.castSucc)}.indicator
            (1 : ℝ → ℝ) (uVal u j) := by
    rw [hcard_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hrel : recRel u s (uVal u j) (uOrderStat u n k.castSucc)
    · have hj_Icc : uVal u j ∈ Set.Icc (0 : ℝ) 1 := ((recRel_def u s _ _).mp hrel).1
      have hmem : uVal u j ∈ {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧
          recRel u s y (uOrderStat u n k.castSucc)} := ⟨hj_Icc, hrel⟩
      simp only [hrel, ↓reduceIte, Nat.cast_one, Set.indicator_of_mem hmem, Pi.one_apply]
    · have hnmem : uVal u j ∉ {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧
          recRel u s y (uOrderStat u n k.castSucc)} := fun h ↦ hrel h.2
      simp only [hrel, ↓reduceIte, Nat.cast_zero, Set.indicator_of_notMem hnmem]
  push_cast
  rw [hsum_eq, add_div, one_div, div_eq_inv_mul]

/-- **Theorem 1.2 (pointwise a.e. step-function convergence on `goodEvent`)**: on `goodEvent`,
for every `x ∈ (0, 1) \ {U_j}_{j ≥ 1}`, `empiricalStepFun (recLambda u s (n + 1)).perm x`
converges to `recPhi u s x` as `n → ∞`. -/
theorem goodEvent_tendsto_empiricalStepFun_at {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxU : ∀ j : ℕ, 1 ≤ j → x ≠ u j) :
    Tendsto (fun n : ℕ ↦ empiricalStepFun (recLambda u s (n + 1)).perm x)
      atTop (𝓝 (recPhi u s x)) := by
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  let c : ℕ → ℕ := fun n ↦ Nat.ceil ((n + 1 : ℝ) * x)
  have hc1 : ∀ n, 1 ≤ c n := fun n ↦
    Nat.one_le_ceil_iff.mpr (mul_pos (Nat.cast_add_one_pos n) hx.1)
  have hcn : ∀ n, c n ≤ n + 1 := fun n ↦
    Nat.ceil_le.mpr
      ((mul_le_of_le_one_right (Nat.cast_add_one_pos n).le hx.2.le).trans_eq
        (Nat.cast_add_one n).symm)
  let k : ∀ n, Fin (n + 1) := fun n ↦ ⟨c n - 1, by have := hcn n; omega⟩
  let z : ℕ → ℝ := fun n ↦ uOrderStat u n (k n).castSucc
  have hstep_eq : ∀ n, empiricalStepFun (recLambda u s (n + 1)).perm x =
      (n + 1 : ℝ)⁻¹ + (empMeas u (n + 1)).real
        {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (z n)} :=
    fun n ↦ empiricalStepFun_recLambda_eq_of_goodEvent hu s n hx
  have hz_tend : Tendsto z atTop (𝓝 x) := by
    have hlim_sum : Tendsto (fun n : ℕ ↦ gapMax u n +
        sSup (Set.range fun t : I ↦
          |uOrderStat u n ⟨Nat.ceil ((n + 1 : ℝ) * (t : ℝ)),
            Nat.lt_succ_of_le (Nat.ceil_le.mpr
              ((mul_le_of_le_one_right (by positivity) t.2.2).trans_eq (by push_cast; rfl)))⟩ -
            (t : ℝ)|)) atTop (𝓝 0) := by
      simpa using (goodEvent_tendsto_gapMax hu).add (goodEvent_tendsto_uOrderStat hu)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sum
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs]
    have hsucc_eq : (k n).succ =
        ⟨c n, Nat.lt_succ_of_le (hcn n)⟩ := Fin.ext (by
      simp only [Fin.val_succ, k]; have := hc1 n; omega)
    have hgap_le : |z n - uOrderStat u n (k n).succ| ≤ gapMax u n := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (monotone_uOrderStat u n (Fin.castSucc_le_succ (k n))))]
      exact sub_le_gapMax u n (k n)
    have hsup_le : |uOrderStat u n (k n).succ - x| ≤
        sSup (Set.range fun t : I ↦
          |uOrderStat u n ⟨Nat.ceil ((n + 1 : ℝ) * (t : ℝ)),
            Nat.lt_succ_of_le (Nat.ceil_le.mpr
              ((mul_le_of_le_one_right (by positivity) t.2.2).trans_eq (by push_cast; rfl)))⟩ -
            (t : ℝ)|) := by
      have hbdd : BddAbove (Set.range fun t : I ↦
          |uOrderStat u n ⟨Nat.ceil ((n + 1 : ℝ) * (t : ℝ)),
            Nat.lt_succ_of_le (Nat.ceil_le.mpr
              ((mul_le_of_le_one_right (by positivity) t.2.2).trans_eq (by push_cast; rfl)))⟩ -
            (t : ℝ)|) := ⟨1, by
        rintro _ ⟨t, rfl⟩
        dsimp only
        have hm := uOrderStat_mem_Icc_of_goodEvent hu n ⟨Nat.ceil ((n + 1 : ℝ) * (t : ℝ)),
          Nat.lt_succ_of_le (Nat.ceil_le.mpr
            ((mul_le_of_le_one_right (by positivity) t.2.2).trans_eq (by push_cast; rfl)))⟩
        exact abs_le.mpr ⟨by linarith [hm.1, t.2.2], by linarith [hm.2, t.2.1]⟩⟩
      refine le_csSup hbdd ⟨⟨x, hxI⟩, ?_⟩
      dsimp only
      exact congrArg (fun a ↦ |a - x|) (congrArg (uOrderStat u n) (Fin.ext (by rw [hsucc_eq])))
    exact (abs_sub_le (z n) (uOrderStat u n (k n).succ) x).trans (add_le_add hgap_le hsup_le)
  have hphi_z : Tendsto (fun n ↦ recPhi u s (z n)) atTop (𝓝 (recPhi u s x)) :=
    (continuousAt_recPhi_of_notMem hu s hx hxU).tendsto.comp hz_tend
  have h_inv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h_emp : Tendsto (fun n : ℕ ↦ (empMeas u (n + 1)).real
      {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (z n)} - recPhi u s (z n)) atTop (𝓝 0) := by
    have hsup := goodEvent_tendsto_sup_abs_recPhi_sub_empMeas hu s
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [sub_zero, Real.norm_eq_abs, abs_sub_comm]
    have hzI : z n ∈ Set.Icc (0 : ℝ) 1 := uOrderStat_mem_Icc_of_goodEvent hu n _
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
        |recPhi u s (t : ℝ) -
          (empMeas u (n + 1)).real {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (t : ℝ)}|) :=
      ⟨1, by
        rintro _ ⟨t, rfl⟩
        have hP1 : (empMeas u (n + 1)).real
            {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (t : ℝ)} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
        exact abs_le.mpr ⟨by linarith [recPhi_nonneg u s (t : ℝ), hP1],
          by linarith [recPhi_le_one u s (t : ℝ),
            measureReal_nonneg (μ := empMeas u (n + 1))
              (s := {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (t : ℝ)})]⟩⟩
    exact le_csSup hbdd ⟨⟨z n, hzI⟩, rfl⟩
  have hsum : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ +
      ((empMeas u (n + 1)).real {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (z n)} -
        recPhi u s (z n)) + recPhi u s (z n)) atTop (𝓝 (recPhi u s x)) := by
    simpa only [zero_add] using (h_inv.add h_emp).add hphi_z
  refine hsum.congr fun n ↦ ?_
  rw [hstep_eq n]; ring

/-- On `goodEvent`, `empiricalStepFun (recLambda u s (n + 1)).perm` converges
`unitUniformMeasure`-almost everywhere to `recPhi u s`. -/
theorem goodEvent_tendsto_empiricalStepFun_ae {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool) :
    ∀ᵐ x ∂unitUniformMeasure,
      Tendsto (fun n : ℕ ↦ empiricalStepFun (recLambda u s (n + 1)).perm x)
        atTop (𝓝 (recPhi u s x)) := by
  have hne : ∀ᵐ x ∂unitUniformMeasure, ∀ j : ℕ, 1 ≤ j → x ≠ u j := by
    rw [ae_all_iff]
    intro j
    rw [unitUniformMeasure_def]
    exact (ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (u j))).mono fun x hx _ ↦ hx
  filter_upwards [ae_mem_Ioo_unitUniformMeasure, hne] with x hx hxU
  exact goodEvent_tendsto_empiricalStepFun_at hu s hx hxU

/-- **Theorem 1.2** (`goodEvent` version): on `goodEvent`,
`empiricalPermuton (recLambda u s n).perm` converges in `Permuton` to `recPermuton u s` as
`n → ∞` (for both `n + 1` and `n`). -/
theorem goodEvent_tendsto_empiricalPermuton_recLambda {u : ℕ → ℝ} (hu : u ∈ goodEvent)
    (s : ℕ → Bool) :
    Tendsto (fun n : ℕ ↦ empiricalPermuton (recLambda u s (n + 1)).perm)
      atTop (𝓝 (recPermuton u s)) ∧
    Tendsto (fun n : ℕ ↦ empiricalPermuton (recLambda u s n).perm)
      atTop (𝓝 (recPermuton u s)) := by
  have h_eLp : Tendsto (fun n : ℕ ↦ eLpNorm
      (fun x ↦ empiricalStepFun (recLambda u s (n + 1)).perm x - recPhi u s x)
      1 unitUniformMeasure) atTop (𝓝 0) := by
    have hm_diff : ∀ n : ℕ, Measurable
        (fun x ↦ empiricalStepFun (recLambda u s (n + 1)).perm x - recPhi u s x) := fun n ↦
      (measurable_empiricalStepFun (recLambda u s (n + 1)).perm).sub (measurable_recPhi u s)
    have hm : ∀ n : ℕ, Measurable
        (fun x ↦ |empiricalStepFun (recLambda u s (n + 1)).perm x - recPhi u s x|) := fun n ↦
      continuous_abs.measurable.comp (hm_diff n)
    have hint : Tendsto (fun n : ℕ ↦ ∫ x,
        |empiricalStepFun (recLambda u s (n + 1)).perm x - recPhi u s x| ∂unitUniformMeasure)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂unitUniformMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
      · have h1 := empiricalStepFun_mem_Icc (recLambda u s (n + 1)).perm x
        have h2 := recPhi_mem_Icc u s x
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      · filter_upwards [goodEvent_tendsto_empiricalStepFun_ae hu s] with x hx
        simpa only [sub_self, abs_zero] using (hx.sub_const (recPhi u s x)).abs
    rw [integral_zero] at hint
    have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ x,
        |empiricalStepFun (recLambda u s (n + 1)).perm x - recPhi u s x| ∂unitUniformMeasure))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hint
    refine hofReal.congr fun n ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm,
      ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound (hm n).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          have h1 := empiricalStepFun_mem_Icc (recLambda u s (n + 1)).perm x
          have h2 := recPhi_mem_Icc u s x
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩))
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    · refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.eNorm_eq_ofReal_abs]
    · exact (hm_diff n).aestronglyMeasurable
  have hprob := tendsto_empiricalPermuton_of_tendsto_eLpNorm_empiricalStepFun
    (fun n ↦ (recLambda u s (n + 1)).perm) (measurable_recPhi u s)
    (Eventually.of_forall (recPhi_mem_Icc u s))
    (by
      have heq : (fun n : ℕ ↦ (recLambda u s (n + 1)).size) = fun n ↦ n + 1 :=
        funext (size_recLambda_of_goodEvent hu s)
      rw [heq]
      exact tendsto_add_atTop_nat 1)
    le_rfl ENNReal.one_ne_top h_eLp
  have hprob_eq : @Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure (recPhi u s))
      (isProbabilityMeasure_graphMeasure (measurable_recPhi u s)) =
      (recPermuton u s).toProbMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure, Permuton.toMeasure_toProbMeasure,
      toMeasure_recPermuton_of_goodEvent hu s]
  rw [hprob_eq] at hprob
  have h1 : Tendsto (fun n : ℕ ↦ empiricalPermuton (recLambda u s (n + 1)).perm)
      atTop (𝓝 (recPermuton u s)) :=
    Permuton.isClosedEmbedding_toProbMeasure.isInducing.tendsto_nhds_iff.mpr hprob
  exact ⟨h1, (tendsto_add_atTop_iff_nat 1).mp h1⟩

/-- **Theorem 1.2** (`recProbMeasure p`-almost-sure convergence): under `recProbMeasure p`,
`empiricalPermuton (recLambda ω.1 ω.2 (n + 1)).perm` and
`empiricalPermuton (recLambda ω.1 ω.2 n).perm` converge almost surely in `Permuton` to
`recPermuton ω.1 ω.2`. -/
theorem ae_tendsto_empiricalPermuton_recLambda (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p),
      Tendsto (fun n : ℕ ↦ empiricalPermuton (recLambda ω.1 ω.2 (n + 1)).perm)
        atTop (𝓝 (recPermuton ω.1 ω.2)) ∧
      Tendsto (fun n : ℕ ↦ empiricalPermuton (recLambda ω.1 ω.2 n).perm)
        atTop (𝓝 (recPermuton ω.1 ω.2)) :=
  (ae_goodEvent p).mono fun ω hω ↦ goodEvent_tendsto_empiricalPermuton_recLambda hω ω.2

private def permSeqConvSet : Set (ℕ → PatternPerm) :=
  {τ | CauchySeq fun n : ℕ ↦
    Permuton.homeomorphW1Subspace (empiricalPermuton (τ n).perm)}

private lemma measurableSet_permSeqConvSet : MeasurableSet permSeqConvSet := by
  have heq : permSeqConvSet =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ _ : N ≤ m,
        {τ : ℕ → PatternPerm |
          dist (Permuton.homeomorphW1Subspace (empiricalPermuton (τ m).perm))
            (Permuton.homeomorphW1Subspace (empiricalPermuton (τ N).perm)) < (k + 1 : ℝ)⁻¹} := by
    ext τ
    simp only [permSeqConvSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Metric.cauchySeq_iff']
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h (k + 1 : ℝ)⁻¹ (by positivity)
      exact ⟨N, fun m hm ↦ hN m hm⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun m hm ↦ (hN m hm).trans (by simpa [one_div] using hk)⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hm1 : Measurable (fun τ : ℕ → PatternPerm ↦
      Permuton.homeomorphW1Subspace (empiricalPermuton (τ m).perm)) :=
    Permuton.measurable_homeomorphW1Subspace.comp
      (PatternPerm.measurable_empiricalPermuton.comp (measurable_pi_apply m))
  have hm2 : Measurable (fun τ : ℕ → PatternPerm ↦
      Permuton.homeomorphW1Subspace (empiricalPermuton (τ N).perm)) :=
    Permuton.measurable_homeomorphW1Subspace.comp
      (PatternPerm.measurable_empiricalPermuton.comp (measurable_pi_apply N))
  exact measurableSet_lt (hm1.dist hm2) measurable_const

private noncomputable def seqPermutonLim (τ : ℕ → PatternPerm) : Permuton := by
  classical
  exact if _ : τ ∈ permSeqConvSet then
    Permuton.homeomorphW1Subspace.symm
      (limUnder atTop fun n : ℕ ↦
        Permuton.homeomorphW1Subspace (empiricalPermuton (τ n).perm))
  else Permuton.id

private lemma tendsto_seqPermutonLim_of_mem {τ : ℕ → PatternPerm} (hτ : τ ∈ permSeqConvSet) :
    Tendsto (fun n : ℕ ↦ empiricalPermuton (τ n).perm) atTop (𝓝 (seqPermutonLim τ)) := by
  classical
  let w : Permuton.w1Subspace :=
    limUnder atTop fun n : ℕ ↦ Permuton.homeomorphW1Subspace (empiricalPermuton (τ n).perm)
  have hw : Tendsto (fun n : ℕ ↦ Permuton.homeomorphW1Subspace (empiricalPermuton (τ n).perm))
      atTop (𝓝 w) := CauchySeq.tendsto_limUnder hτ
  have heq : seqPermutonLim τ = Permuton.homeomorphW1Subspace.symm w := by
    rw [seqPermutonLim, dite_eq_left hτ]
  rw [heq]
  simpa only [Function.comp_def, Permuton.homeomorphW1Subspace.symm_apply_apply] using
    (Permuton.homeomorphW1Subspace.symm.continuous.tendsto w).comp hw

private lemma measurable_seqPermutonLim : Measurable seqPermutonLim := by
  classical
  let f : ℕ → (ℕ → PatternPerm) → Permuton.w1Subspace := fun n τ ↦
    if τ ∈ permSeqConvSet then Permuton.homeomorphW1Subspace (empiricalPermuton (τ n).perm)
    else Permuton.homeomorphW1Subspace Permuton.id
  have hf_m : ∀ n, Measurable (f n) := fun n ↦
    Measurable.ite measurableSet_permSeqConvSet
      (Permuton.measurable_homeomorphW1Subspace.comp
        (PatternPerm.measurable_empiricalPermuton.comp (measurable_pi_apply n)))
      measurable_const
  let g : (ℕ → PatternPerm) → Permuton.w1Subspace := fun τ ↦
    Permuton.homeomorphW1Subspace (seqPermutonLim τ)
  have hg_tend : ∀ τ, Tendsto (fun n ↦ f n τ) atTop (𝓝 (g τ)) := fun τ ↦ by
    by_cases hτ : τ ∈ permSeqConvSet
    · have ht := (Permuton.homeomorphW1Subspace.continuous.tendsto (seqPermutonLim τ)).comp
        (tendsto_seqPermutonLim_of_mem hτ)
      simpa only [f, hτ, ↓reduceIte, Function.comp_def, g] using ht
    · have heq : seqPermutonLim τ = Permuton.id := by rw [seqPermutonLim, dite_eq_right hτ]
      simpa only [f, hτ, ↓reduceIte, g, heq] using tendsto_const_nhds
  have hg_m : Measurable g :=
    measurable_of_tendsto_metrizable' atTop hf_m (tendsto_pi_nhds.mpr hg_tend)
  have hcomp : seqPermutonLim = Permuton.homeomorphW1Subspace.symm ∘ g := by
    ext τ; simp [g]
  rw [hcomp]
  exact Permuton.homeomorphW1Subspace.symm.continuous.measurable.comp hg_m

/-- Measurable asymptotic permuton limit of `recSepPermPath c` (equals `Permuton.id` off the
convergent event). -/
def recMarkovPermutonLimit (c : ΩMarkov) : Permuton :=
  seqPermutonLim (recSepPermPath c)

theorem measurable_recMarkovPermutonLimit : Measurable recMarkovPermutonLimit :=
  measurable_seqPermutonLim.comp measurable_recSepPermPath

private lemma ae_recSepPermPath_mem_permSeqConvSet (p : unitInterval) :
    ∀ᵐ c ∂(recMarkovMeasure p), recSepPermPath c ∈ permSeqConvSet := by
  have hae : ∀ᵐ ω ∂(recProbMeasure p), recSepPermPath (toMarkov ω) ∈ permSeqConvSet := by
    filter_upwards [ae_tendsto_empiricalPermuton_recLambda p,
      ae_recLambda_succ_eq_recSepPermPath_toMarkov p] with ω ⟨ht, _⟩ heq
    have ht_eq : Tendsto (fun n : ℕ ↦ empiricalPermuton (recSepPermPath (toMarkov ω) n).perm)
        atTop (𝓝 (recPermuton ω.1 ω.2)) := ht.congr fun n ↦ by rw [heq n]
    have hw : Tendsto (fun n : ℕ ↦ Permuton.homeomorphW1Subspace
        (empiricalPermuton (recSepPermPath (toMarkov ω) n).perm))
        atTop (𝓝 (Permuton.homeomorphW1Subspace (recPermuton ω.1 ω.2))) :=
      (Permuton.homeomorphW1Subspace.continuous.tendsto _).comp ht_eq
    exact hw.cauchySeq
  have hnull : (recMarkovMeasure p) (recSepPermPath ⁻¹' permSeqConvSetᶜ) = 0 := by
    rw [← map_toMarkov_recProbMeasure p, Measure.map_apply measurable_toMarkov
      ((measurableSet_permSeqConvSet.compl).preimage measurable_recSepPermPath)]
    exact ae_iff.mp hae
  exact ae_iff.mpr hnull

/-- **Theorem 1.2** (`recMarkovMeasure p` convergence to `recMarkovPermutonLimit`): under
`recMarkovMeasure p`, `empiricalPermuton (recSepPermPath c n).perm` and
`empiricalPermuton (recSepPerm c n).perm` converge almost surely to `recMarkovPermutonLimit c`. -/
theorem ae_tendsto_empiricalPermuton_recSepPermPath (p : unitInterval) :
    ∀ᵐ c ∂(recMarkovMeasure p),
      Tendsto (fun n : ℕ ↦ empiricalPermuton (recSepPermPath c n).perm)
        atTop (𝓝 (recMarkovPermutonLimit c)) ∧
      Tendsto (fun n : ℕ ↦ empiricalPermuton (recSepPerm c n).perm)
        atTop (𝓝 (recMarkovPermutonLimit c)) := by
  filter_upwards [ae_recSepPermPath_mem_permSeqConvSet p] with c hc
  have h1 := tendsto_seqPermutonLim_of_mem hc
  refine ⟨h1, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  exact h1.congr fun n ↦ by rw [recSepPerm_succ]

/-- **Theorem 1.2** (`recMarkovMeasure p` existential almost-sure convergence): under
`recMarkovMeasure p`, the recursive separable permutations `σ^{(n),p}` converge almost surely in
`Permuton`. -/
theorem ae_exists_tendsto_empiricalPermuton_recSepPermPath (p : unitInterval) :
    ∀ᵐ c ∂(recMarkovMeasure p), ∃ μ : Permuton,
      Tendsto (fun n : ℕ ↦ empiricalPermuton (recSepPermPath c n).perm) atTop (𝓝 μ) :=
  (ae_tendsto_empiricalPermuton_recSepPermPath p).mono fun _ ⟨h, _⟩ ↦ ⟨_, h⟩

/-- **Theorem 1.2** (distributional limit): the almost-sure limit `recMarkovPermutonLimit` under
`recMarkovMeasure p` has the same distribution on `Permuton` as `recPermuton` under
`recProbMeasure p`. -/
theorem map_recMarkovPermutonLimit (p : unitInterval) :
    (recMarkovMeasure p).map recMarkovPermutonLimit =
      (recProbMeasure p).map (fun ω ↦ recPermuton ω.1 ω.2) := by
  have hae : (fun ω : ΩSeq ↦ recMarkovPermutonLimit (toMarkov ω)) =ᵐ[recProbMeasure p]
      fun ω ↦ recPermuton ω.1 ω.2 := by
    filter_upwards [ae_tendsto_empiricalPermuton_recLambda p,
      ae_recLambda_succ_eq_recSepPermPath_toMarkov p] with ω ⟨ht, _⟩ heq
    have ht1 : Tendsto (fun n : ℕ ↦ empiricalPermuton (recSepPermPath (toMarkov ω) n).perm)
        atTop (𝓝 (recPermuton ω.1 ω.2)) := ht.congr fun n ↦ by rw [heq n]
    have hconv : recSepPermPath (toMarkov ω) ∈ permSeqConvSet :=
      ((Permuton.homeomorphW1Subspace.continuous.tendsto _).comp ht1).cauchySeq
    have ht2 : Tendsto (fun n : ℕ ↦ empiricalPermuton (recSepPermPath (toMarkov ω) n).perm)
        atTop (𝓝 (recMarkovPermutonLimit (toMarkov ω))) :=
      tendsto_seqPermutonLim_of_mem hconv
    exact tendsto_nhds_unique ht2 ht1
  rw [← map_toMarkov_recProbMeasure p,
    Measure.map_map measurable_recMarkovPermutonLimit measurable_toMarkov]
  exact Measure.map_congr hae

end Papers.arxiv_2306_04278
