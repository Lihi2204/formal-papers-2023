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
public import Papers.arxiv_2306_04278.Convergence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Expected Pattern Densities of the Recursive Separable Permuton

This module formalizes Section 4.2 and Section 1.3.2 (`prop:expected_densities_murec`) of
Valentin Féray and Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
permutations* (`arXiv:2306.04278`), under standard Lean axioms:

1. **History tree process (`recTreePath`)**: associates a signed increasing binary tree `T_n` to
   the first `n` Markov inflation choices so that `T_n.evalPerm = σ^{(n+1),p}`, proves
   step-wise independence (`map_recTreePath_prod_coord`), and computes the exact probability mass
   `(n!)⁻¹ * p^⊕(T) * (1 - p)^⊖(T)` (`map_recTreePath_singleton`).
2. **Exact law of `σ^{(n),p}` (`map_recSepPermPath_real_singleton`,
   `map_recSepPerm_real_singleton`)**: computes `P(σ^{(n),p} = π)` by summing over all signed
   increasing binary trees evaluating to `π`.
3. **Proposition 1.7 (`expected_patternDensity_recPermuton`) and consequences**: derives
   `E[dens(π, μ^{rec}_p)] = P(σ^{(|π|),p} = π)` from permutation-sequence consistency and
   almost-sure convergence, proves the annealed sampling equality `Sample(μ^{rec}_p, n) =^d
   σ^{(n),p}` (`annealedSampledPermLaw_recPermuton`), and proves almost-sure vanishing of
   non-separable pattern densities (`ae_patternDensity_eq_zero_of_not_isSeparablePerm`).

## Main declarations

* `Papers.«arxiv-2306.04278».recTreePath`, `Papers.«arxiv-2306.04278».evalPerm_recTreePath`,
  `Papers.«arxiv-2306.04278».measurable_recTreePath`,
  `Papers.«arxiv-2306.04278».map_recTreePath_prod_coord`,
  `Papers.«arxiv-2306.04278».map_recTreePath_singleton`,
  `Papers.«arxiv-2306.04278».map_recTreePath_real_singleton`.
* `Papers.«arxiv-2306.04278».map_recSepPermPath_real_singleton`,
  `Papers.«arxiv-2306.04278».map_recSepPerm_real_singleton`,
  `Papers.«arxiv-2306.04278».map_recSepPerm_real_singleton_self`.
* `Papers.«arxiv-2306.04278».integral_patternDensity_recMarkovPermutonLimit`,
  `Papers.«arxiv-2306.04278».expected_patternDensity_recPermuton`,
  `Papers.«arxiv-2306.04278».annealedSampledPermLaw_recMarkovPermutonLimit`,
  `Papers.«arxiv-2306.04278».annealedSampledPermLaw_recPermuton`,
* `Papers.«arxiv-2306.04278».ae_patternDensity_eq_zero_of_not_isSeparablePerm` (and its
  `recMarkovPermutonLimit` companion).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. History Tree Process `recTreePath` and Exact Tree Distribution -/

/-- Scoped discrete measurable space structure on `SignedIncBinTree n`. -/
scoped instance instMeasurableSpaceSignedIncBinTree (n : ℕ) :
    MeasurableSpace (SignedIncBinTree n) := ⊤

/-- Scoped discrete measurability on `SignedIncBinTree n`. -/
scoped instance instDiscreteMeasurableSpaceSignedIncBinTree (n : ℕ) :
    DiscreteMeasurableSpace (SignedIncBinTree n) := ⟨fun _ ↦ trivial⟩

/-- History signed increasing binary tree `T_{n+1}` associated with the first `n` Markov
inflation steps `c 0, ..., c (n - 1)` in `ΩMarkov`. -/
def recTreePath (c : ΩMarkov) : (n : ℕ) → SignedIncBinTree n
  | 0 => SignedIncBinTree.leaf
  | n + 1 => (recTreePath c n).inflateLeaf (c n).2 (c n).1

@[simp]
theorem recTreePath_zero (c : ΩMarkov) : recTreePath c 0 = SignedIncBinTree.leaf := by
  rfl

theorem recTreePath_succ (c : ΩMarkov) (n : ℕ) :
    recTreePath c (n + 1) = (recTreePath c n).inflateLeaf (c n).2 (c n).1 := by
  rfl

/-- Evaluating the history tree `recTreePath c n` yields `recSepPermPath c n`. -/
theorem evalPerm_recTreePath (c : ΩMarkov) (n : ℕ) :
    (recTreePath c n).evalPerm = recSepPermPath c n := by
  induction n with
  | zero =>
    rw [recTreePath_zero, recSepPermPath_zero, SignedIncBinTree.evalPerm_leaf]
  | succ n ih =>
    rw [recTreePath_succ, SignedIncBinTree.evalPerm_inflateLeaf, recSepPermPath_succ]
    exact PatternPerm.inflate_congr ih (c n).2 (Fin.val_cast _ _)

private def recTreePrefix :
    (n : ℕ) → (∀ k : Set.Iio n, Fin (k.val + 1) × Bool) → SignedIncBinTree n
  | 0, _ => SignedIncBinTree.leaf
  | n + 1, x =>
    let prev := recTreePrefix n fun k ↦ x ⟨k.val, Nat.lt_succ_of_lt k.2⟩
    let step := x ⟨n, Nat.lt_succ_self n⟩
    prev.inflateLeaf step.2 step.1

private lemma recTreePath_eq_recTreePrefix (c : ΩMarkov) (n : ℕ) :
    recTreePath c n = recTreePrefix n ((Set.Iio n).domRestrict c) := by
  induction n with
  | zero => rw [recTreePath_zero]; rfl
  | succ n ih =>
    rw [recTreePath_succ, ih]
    rfl

private lemma measurable_recTreePrefix (n : ℕ) :
    Measurable (fun x : ∀ k : Set.Iio n, Fin (k.val + 1) × Bool ↦ recTreePrefix n x) :=
  Measurable.of_discrete

/-- For every `n : ℕ`, `c ↦ recTreePath c n` is measurable on `ΩMarkov`. -/
theorem measurable_recTreePath (n : ℕ) : Measurable (fun c : ΩMarkov ↦ recTreePath c n) := by
  have heq : (fun c : ΩMarkov ↦ recTreePath c n) =
      recTreePrefix n ∘ (Set.Iio n).domRestrict := by
    funext c
    exact recTreePath_eq_recTreePrefix c n
  rw [heq]
  exact (measurable_recTreePrefix n).comp (Set.measurable_restrict (Set.Iio n))

/-- Joint law of `(recTreePath c n, c n)` under `recMarkovMeasure p`: the history tree after `n`
steps and the `(n + 1)`-th innovation `c n` are independent. -/
theorem map_recTreePath_prod_coord (p : unitInterval) (n : ℕ) :
    (recMarkovMeasure p).map (fun c : ΩMarkov ↦ (recTreePath c n, c n)) =
      ((recMarkovMeasure p).map fun c ↦ recTreePath c n).prod
        ((uniformOn (Set.univ : Set (Fin (n + 1)))).prod (bernoulliMeasure true false p)) := by
  let P : ∀ k : ℕ, Measure (Fin (k + 1) × Bool) := fun k ↦
    (uniformOn (Set.univ : Set (Fin (k + 1)))).prod (bernoulliMeasure true false p)
  have hP : ∀ k : ℕ, IsProbabilityMeasure (P k) := fun k ↦ by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (k + 1)))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    infer_instance
  let f : (∀ k : Set.Iio n, Fin (k.val + 1) × Bool) → SignedIncBinTree n := recTreePrefix n
  let g : (∀ k : ({n} : Set ℕ), Fin (k.val + 1) × Bool) → Fin (n + 1) × Bool :=
    fun y ↦ y ⟨n, rfl⟩
  have hf : Measurable f := measurable_recTreePrefix n
  have hg : Measurable g := measurable_pi_apply (⟨n, rfl⟩ : ({n} : Set ℕ))
  have hcomp : (fun c : ΩMarkov ↦ (recTreePath c n, c n)) =
      Prod.map f g ∘ fun c : ΩMarkov ↦
        ((Set.Iio n).domRestrict c, ({n} : Set ℕ).domRestrict c) := by
    ext c <;> simp [f, g, recTreePath_eq_recTreePrefix]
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
      (Measure.infinitePi P).map fun c ↦ recTreePath c n := by
    have heq : (fun c : ΩMarkov ↦ recTreePath c n) = f ∘ (Set.Iio n).domRestrict := by
      ext c; simp [f, recTreePath_eq_recTreePrefix]
    rw [heq, ← Measure.map_map hf (Set.measurable_restrict (Set.Iio n)),
      Measure.infinitePi_map_restrict']
  have hright : (Measure.infinitePi fun i : ({n} : Set ℕ) ↦ P i.val).map g = P n :=
    Measure.infinitePi_map_eval (fun i : ({n} : Set ℕ) ↦ P i.val) ⟨n, rfl⟩
  rw [hleft, hright]

private lemma minusCount_inflateLeaf {n : ℕ} (T : SignedIncBinTree n) (s : Bool)
    (j : Fin (n + 1)) :
    (T.inflateLeaf s j).minusCount = T.minusCount + if s then 0 else 1 := by
  rw [← SignedIncBinTree.des_evalPerm, SignedIncBinTree.evalPerm_inflateLeaf,
    PatternPerm.des_inflate, SignedIncBinTree.des_evalPerm]

private lemma plusCount_inflateLeaf {n : ℕ} (T : SignedIncBinTree n) (s : Bool)
    (j : Fin (n + 1)) :
    (T.inflateLeaf s j).plusCount = T.plusCount + if s then 1 else 0 := by
  have h1 := (T.inflateLeaf s j).plusCount_add_minusCount
  have h2 := T.plusCount_add_minusCount
  have h3 := minusCount_inflateLeaf T s j
  cases s <;> simp at h3 ⊢ <;> omega

private lemma bernoulliMeasure_singleton (p : unitInterval) (s : Bool) :
    bernoulliMeasure true false p {s} =
      ENNReal.ofReal ((p : ℝ) ^ (if s then 1 else 0) * (1 - (p : ℝ)) ^ (if s then 0 else 1)) := by
  cases s
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) (Set.mem_singleton false)]
    simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one, one_mul]
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
    congr 1
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (Set.mem_singleton true) (by simp)]
    simp only [↓reduceIte, pow_one, pow_zero, mul_one]
    rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]
    congr 1

/-- Exact law of the history tree `recTreePath c n` under `recMarkovMeasure p` (in `ℝ≥0∞`):
`P(T_{n+1} = T) = (n!)⁻¹ * p^⊕(T) * (1 - p)^⊖(T)`. -/
theorem map_recTreePath_singleton (p : unitInterval) (n : ℕ) (T : SignedIncBinTree n) :
    ((recMarkovMeasure p).map (fun c ↦ recTreePath c n)) {T} =
      ((n.factorial : ℝ≥0∞)⁻¹) *
        ENNReal.ofReal ((p : ℝ) ^ T.plusCount * (1 - (p : ℝ)) ^ T.minusCount) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  induction n with
  | zero =>
    have hT : T = SignedIncBinTree.leaf := Subsingleton.elim T SignedIncBinTree.leaf
    subst hT
    have hpre : (fun c : ΩMarkov ↦ recTreePath c 0) ⁻¹' {SignedIncBinTree.leaf} = Set.univ := by
      ext c
      simp [recTreePath_zero]
    rw [Measure.map_apply (measurable_recTreePath 0) (measurableSet_singleton _), hpre,
      measure_univ]
    have hp_zero : SignedIncBinTree.leaf.plusCount = 0 := rfl
    have hm_zero : SignedIncBinTree.leaf.minusCount = 0 := rfl
    simp [hp_zero, hm_zero]
  | succ n ih =>
    rcases hdec : (SignedIncBinTree.inflateLeafEquiv n).symm T with ⟨T', s, j⟩
    have hT_eq : T = T'.inflateLeaf s j := by
      have h := (SignedIncBinTree.inflateLeafEquiv n).apply_symm_apply T
      rw [hdec, SignedIncBinTree.inflateLeafEquiv_apply] at h
      exact h.symm
    have hpre : (fun c : ΩMarkov ↦ recTreePath c (n + 1)) ⁻¹' {T} =
        (fun c : ΩMarkov ↦ (recTreePath c n, c n)) ⁻¹' {(T', (j, s))} := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, recTreePath_succ, hT_eq]
      change SignedIncBinTree.inflateLeafEquiv n (recTreePath c n, (c n).2, (c n).1) =
          SignedIncBinTree.inflateLeafEquiv n (T', s, j) ↔ _
      rw [(SignedIncBinTree.inflateLeafEquiv n).injective.eq_iff, Prod.mk.injEq,
        Prod.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, Prod.ext h3 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, congrArg Prod.snd h2, congrArg Prod.fst h2⟩
    have hm_pair : Measurable (fun c : ΩMarkov ↦ (recTreePath c n, c n)) :=
      (measurable_recTreePath n).prodMk (measurable_pi_apply n)
    rw [Measure.map_apply (measurable_recTreePath (n + 1)) (measurableSet_singleton T), hpre,
      ← Measure.map_apply hm_pair (measurableSet_singleton (T', (j, s))),
      map_recTreePath_prod_coord p n, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ← Set.singleton_prod_singleton, Measure.prod_prod, ih T', uniformOn_univ,
      Measure.count_singleton, Fintype.card_fin, one_div, bernoulliMeasure_singleton p s]
    have hfac : ((n.factorial : ℝ≥0∞)⁻¹) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ =
        (((n + 1).factorial : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ≥0∞),
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    have hprod_nonneg : 0 ≤ (p : ℝ) ^ T'.plusCount * (1 - (p : ℝ)) ^ T'.minusCount :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp1 _)
    have hpow : ENNReal.ofReal ((p : ℝ) ^ T'.plusCount * (1 - (p : ℝ)) ^ T'.minusCount) *
        ENNReal.ofReal ((p : ℝ) ^ (if s then 1 else 0) * (1 - (p : ℝ)) ^ (if s then 0 else 1)) =
        ENNReal.ofReal ((p : ℝ) ^ T.plusCount * (1 - (p : ℝ)) ^ T.minusCount) := by
      rw [← ENNReal.ofReal_mul hprod_nonneg, hT_eq, plusCount_inflateLeaf, minusCount_inflateLeaf,
        pow_add, pow_add]
      congr 1
      ring
    calc ((n.factorial : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal ((p : ℝ) ^ T'.plusCount * (1 - (p : ℝ)) ^ T'.minusCount)) *
          (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((p : ℝ) ^ (if s then 1 else 0) *
            (1 - (p : ℝ)) ^ (if s then 0 else 1)))
        = (((n.factorial : ℝ≥0∞)⁻¹) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) *
            (ENNReal.ofReal ((p : ℝ) ^ T'.plusCount * (1 - (p : ℝ)) ^ T'.minusCount) *
              ENNReal.ofReal ((p : ℝ) ^ (if s then 1 else 0) *
                (1 - (p : ℝ)) ^ (if s then 0 else 1))) := by ring
      _ = (((n + 1).factorial : ℕ) : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal ((p : ℝ) ^ T.plusCount * (1 - (p : ℝ)) ^ T.minusCount) := by
          rw [hfac, hpow]

/-- Real-valued exact law of `recTreePath c n` under `recMarkovMeasure p`. -/
theorem map_recTreePath_real_singleton (p : unitInterval) (n : ℕ) (T : SignedIncBinTree n) :
    ((recMarkovMeasure p).map (fun c ↦ recTreePath c n)).real {T} =
      (n.factorial : ℝ)⁻¹ * (p : ℝ) ^ T.plusCount * (1 - (p : ℝ)) ^ T.minusCount := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hnn : 0 ≤ (p : ℝ) ^ T.plusCount * (1 - (p : ℝ)) ^ T.minusCount :=
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp1 _)
  rw [measureReal_def, map_recTreePath_singleton p n T, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnn, mul_assoc]

/-! ### 2. Exact Law of `σ^{(n),p}` (`recSepPerm`) -/

/-- For every `n : ℕ`, `c ↦ recSepPerm c n` is measurable on `ΩMarkov`. -/
theorem measurable_recSepPerm (n : ℕ) : Measurable (fun c : ΩMarkov ↦ recSepPerm c n) := by
  cases n with
  | zero =>
    have heq : (fun c : ΩMarkov ↦ recSepPerm c 0) = fun _ ↦ PatternPerm.perm1 :=
      funext recSepPerm_zero
    rw [heq]
    exact measurable_const
  | succ m =>
    have heq : (fun c : ΩMarkov ↦ recSepPerm c (m + 1)) =
        (fun f : ℕ → PatternPerm ↦ f m) ∘ recSepPermPath :=
      funext fun c ↦ recSepPerm_succ c m
    rw [heq]
    exact (measurable_pi_apply m).comp measurable_recSepPermPath

/-- For `n > 0`, `recSepPerm c n = recSepPermPath c (n - 1)`. -/
theorem recSepPerm_eq_recSepPermPath_pred (c : ΩMarkov) {n : ℕ} (hn : 0 < n) :
    recSepPerm c n = recSepPermPath c (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact recSepPerm_succ c m

/-- Exact probability mass of `σ^{(n+1),p}` (`recSepPermPath c n`) at `π : PatternPerm`:
`P(σ^{(n+1),p} = π) = N_{inc}(π) / n! * (1 - p)^des(π) * p^(n - des(π))` when `|π| = n + 1`,
and `0` otherwise. -/
theorem map_recSepPermPath_real_singleton (p : unitInterval) (n : ℕ) (π : PatternPerm) :
    ((recMarkovMeasure p).map (fun c ↦ recSepPermPath c n)).real {π} =
      if π.size = n + 1 then
        (π.incBinTreeCount : ℝ) / (n.factorial : ℝ) *
          (1 - (p : ℝ)) ^ π.des * (p : ℝ) ^ (n - π.des)
      else 0 := by
  by_cases hsz : π.size = n + 1
  · rw [ite_eq_left hsz]
    let μT : Measure (SignedIncBinTree n) :=
      (recMarkovMeasure p).map (fun c ↦ recTreePath c n)
    have hμT_prob : IsProbabilityMeasure μT :=
      (Measure.isProbabilityMeasure_map_iff (measurable_recTreePath n).aemeasurable).mpr
        inferInstance
    have hcomp : (fun c : ΩMarkov ↦ recSepPermPath c n) =
        SignedIncBinTree.evalPerm ∘ (fun c : ΩMarkov ↦ recTreePath c n) := by
      ext c
      exact (evalPerm_recTreePath c n).symm
    let F : Finset (SignedIncBinTree n) :=
      Finset.univ.filter fun T : SignedIncBinTree n ↦ T.evalPerm = π
    have hpre : SignedIncBinTree.evalPerm ⁻¹' {π} = (F : Set (SignedIncBinTree n)) := by
      ext T
      simp [F]
    rw [hcomp, ← Measure.map_map Measurable.of_discrete (measurable_recTreePath n),
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton π), hpre,
      ← sum_measureReal_singleton (μ := μT) F]
    have hterm : ∀ T ∈ F, μT.real {T} =
        (n.factorial : ℝ)⁻¹ * (1 - (p : ℝ)) ^ π.des * (p : ℝ) ^ (n - π.des) := by
      intro T hT
      have hTeval : T.evalPerm = π := (Finset.mem_filter.mp hT).2
      have hm : T.minusCount = π.des := by
        rw [← SignedIncBinTree.des_evalPerm T, hTeval]
      have hp : T.plusCount = n - π.des := by
        have hsum := T.plusCount_add_minusCount
        omega
      dsimp only [μT]
      rw [map_recTreePath_real_singleton p n T, hm, hp]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← PatternPerm.incBinTreeCount_eq_card_filter_of_size_eq hsz, div_eq_mul_inv]
    ring
  · rw [ite_eq_right hsz]
    have hm : Measurable (fun c : ΩMarkov ↦ recSepPermPath c n) :=
      (measurable_pi_apply n).comp measurable_recSepPermPath
    have hpre : (fun c : ΩMarkov ↦ recSepPermPath c n) ⁻¹' {π} = ∅ := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hc
      exact hsz (hc ▸ size_recSepPermPath c n)
    rw [map_measureReal_apply hm (measurableSet_singleton π), hpre, measureReal_empty]

/-- Exact probability mass of `σ^{(n),p}` (`recSepPerm c n`, for `n > 0`) at `π : PatternPerm`. -/
theorem map_recSepPerm_real_singleton (p : unitInterval) {n : ℕ} (hn : 0 < n) (π : PatternPerm) :
    ((recMarkovMeasure p).map (fun c ↦ recSepPerm c n)).real {π} =
      if π.size = n then
        (π.incBinTreeCount : ℝ) / ((n - 1).factorial : ℝ) *
          (1 - (p : ℝ)) ^ π.des * (p : ℝ) ^ (n - 1 - π.des)
      else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one]
  simpa only [recSepPerm_succ, Nat.add_sub_cancel] using map_recSepPermPath_real_singleton p m π

/-- Exact probability mass `P(σ^{(|π|),p} = π)` at pattern `π : PatternPerm`. -/
theorem map_recSepPerm_real_singleton_self (p : unitInterval) (π : PatternPerm) :
    ((recMarkovMeasure p).map (fun c ↦ recSepPerm c π.size)).real {π} =
      (π.incBinTreeCount : ℝ) / ((π.size - 1).factorial : ℝ) *
        (1 - (p : ℝ)) ^ π.des * (p : ℝ) ^ (π.size - 1 - π.des) := by
  rw [map_recSepPerm_real_singleton p π.size_pos π, ite_eq_left rfl]

/-! ### 3. Proposition 1.7: Expected Pattern Densities and Marginal Sample Laws -/

/-- Expected pattern density of `recMarkovPermutonLimit` equals `P(σ^{(|π|),p} = π)`. -/
theorem integral_patternDensity_recMarkovPermutonLimit (p : unitInterval) (π : PatternPerm) :
    ∫ c, (recMarkovPermutonLimit c).patternDensity π ∂(recMarkovMeasure p) =
      ((recMarkovMeasure p).map (fun c ↦ recSepPerm c π.size)).real {π} := by
  have hσ_meas : ∀ n : ℕ, Measurable (fun c : ΩMarkov ↦ recSepPermPath c n) := fun n ↦
    (measurable_pi_apply n).comp measurable_recSepPermPath
  have hint := integral_patternDensity_of_isConsistentPermSeq_of_ae_tendsto
    (P := recMarkovMeasure p)
    hσ_meas
    (isConsistentPermSeq_recSepPermPath p)
    measurable_recMarkovPermutonLimit
    ((ae_tendsto_empiricalPermuton_recSepPermPath p).mono fun _ h ↦ h.1)
    π
  rw [hint]
  congr 2
  ext c
  exact (recSepPerm_eq_recSepPermPath_pred c π.size_pos).symm

/-- **Proposition 1.7 (`prop:expected_densities_murec`)**: for every pattern `π : PatternPerm`
and parameter `p ∈ [0, 1]`,
`E[dens(π, μ^{rec}_p)] = P(σ^{(|π|),p} = π) =`
`N_{inc}(π) / (|π| - 1)! * (1 - p)^des(π) * p^(|π| - 1 - des(π))`. -/
theorem expected_patternDensity_recPermuton (p : unitInterval) (π : PatternPerm) :
    ∫ ω, (recPermuton ω.1 ω.2).patternDensity π ∂(recProbMeasure p) =
      ((recMarkovMeasure p).map (fun c ↦ recSepPerm c π.size)).real {π} ∧
    ∫ ω, (recPermuton ω.1 ω.2).patternDensity π ∂(recProbMeasure p) =
      (π.incBinTreeCount : ℝ) / ((π.size - 1).factorial : ℝ) *
        (1 - (p : ℝ)) ^ π.des * (p : ℝ) ^ (π.size - 1 - π.des) := by
  have hbridge : ∫ ω, (recPermuton ω.1 ω.2).patternDensity π ∂(recProbMeasure p) =
      ∫ c, (recMarkovPermutonLimit c).patternDensity π ∂(recMarkovMeasure p) := by
    have hm : AEStronglyMeasurable (fun μ : Permuton ↦ μ.patternDensity π)
        ((recProbMeasure p).map fun ω ↦ recPermuton ω.1 ω.2) :=
      (Permuton.measurable_patternDensity π).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun μ : Permuton ↦ μ.patternDensity π)
        ((recMarkovMeasure p).map recMarkovPermutonLimit) :=
      (Permuton.measurable_patternDensity π).aestronglyMeasurable
    rw [← integral_map measurable_recPermuton.aemeasurable hm, ← map_recMarkovPermutonLimit p,
      integral_map measurable_recMarkovPermutonLimit.aemeasurable hm2]
  have h1 : ∫ ω, (recPermuton ω.1 ω.2).patternDensity π ∂(recProbMeasure p) =
      ((recMarkovMeasure p).map (fun c ↦ recSepPerm c π.size)).real {π} :=
    hbridge.trans (integral_patternDensity_recMarkovPermutonLimit p π)
  exact ⟨h1, h1.trans (map_recSepPerm_real_singleton_self p π)⟩

/-- For every `n ≥ 1`, `Sample(recMarkovPermutonLimit, n)` has the same law as `σ^{(n),p}`. -/
theorem annealedSampledPermLaw_recMarkovPermutonLimit (p : unitInterval) {n : ℕ} (hn : 0 < n) :
    Permuton.annealedSampledPermLaw (recMarkovMeasure p) recMarkovPermutonLimit n hn =
      (recMarkovMeasure p).map (fun c ↦ recSepPerm c n) := by
  have hprob1 : IsProbabilityMeasure
      (Permuton.annealedSampledPermLaw (recMarkovMeasure p) recMarkovPermutonLimit n hn) :=
    Permuton.isProbabilityMeasure_annealedSampledPermLaw measurable_recMarkovPermutonLimit n hn
  have hprob2 : IsProbabilityMeasure ((recMarkovMeasure p).map (fun c ↦ recSepPerm c n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_recSepPerm n).aemeasurable).mpr
      inferInstance
  refine Measure.ext_of_singleton fun π ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  congr 1
  rw [Permuton.annealedSampledPermLaw_real_singleton measurable_recMarkovPermutonLimit hn π]
  by_cases hsz : π.size = n
  · rw [ite_eq_left hsz, integral_patternDensity_recMarkovPermutonLimit p π, hsz]
  · rw [ite_eq_right hsz]
    have hpre : (fun c : ΩMarkov ↦ recSepPerm c n) ⁻¹' {π} = ∅ := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hc
      exact hsz (hc ▸ size_recSepPerm c hn)
    rw [map_measureReal_apply (measurable_recSepPerm n) (measurableSet_singleton π), hpre,
      measureReal_empty]

/-- For every `n ≥ 1`, `Sample(μ^{rec}_p, n)` has the same distribution as `σ^{(n),p}`. -/
theorem annealedSampledPermLaw_recPermuton (p : unitInterval) {n : ℕ} (hn : 0 < n) :
    Permuton.annealedSampledPermLaw (recProbMeasure p) (fun ω ↦ recPermuton ω.1 ω.2) n hn =
      (recMarkovMeasure p).map (fun c ↦ recSepPerm c n) := by
  have hprob1 : IsProbabilityMeasure
      (Permuton.annealedSampledPermLaw (recProbMeasure p)
        (fun ω ↦ recPermuton ω.1 ω.2) n hn) :=
    Permuton.isProbabilityMeasure_annealedSampledPermLaw measurable_recPermuton n hn
  have hprob2 : IsProbabilityMeasure ((recMarkovMeasure p).map (fun c ↦ recSepPerm c n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_recSepPerm n).aemeasurable).mpr
      inferInstance
  refine Measure.ext_of_singleton fun π ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  congr 1
  rw [Permuton.annealedSampledPermLaw_real_singleton measurable_recPermuton hn π]
  by_cases hsz : π.size = n
  · rw [ite_eq_left hsz, (expected_patternDensity_recPermuton p π).1, hsz]
  · rw [ite_eq_right hsz]
    have hpre : (fun c : ΩMarkov ↦ recSepPerm c n) ⁻¹' {π} = ∅ := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hc
      exact hsz (hc ▸ size_recSepPerm c hn)
    rw [map_measureReal_apply (measurable_recSepPerm n) (measurableSet_singleton π), hpre,
      measureReal_empty]

/-- If `π` is not separable, then `(recMarkovPermutonLimit c).patternDensity π = 0` almost
surely under `recMarkovMeasure p`. -/
theorem ae_patternDensity_recMarkovPermutonLimit_eq_zero_of_not_isSeparablePerm
    (p : unitInterval) {π : PatternPerm} (hπ : ¬ π.IsSeparablePerm) :
    ∀ᵐ c ∂(recMarkovMeasure p), (recMarkovPermutonLimit c).patternDensity π = 0 := by
  have hcnt : π.incBinTreeCount = 0 :=
    Nat.eq_zero_of_not_pos ((PatternPerm.incBinTreeCount_pos_iff_isSeparablePerm π).not.mpr hπ)
  have hint0 : ∫ c, (recMarkovPermutonLimit c).patternDensity π ∂(recMarkovMeasure p) = 0 := by
    rw [integral_patternDensity_recMarkovPermutonLimit p π,
      map_recSepPerm_real_singleton_self p π, hcnt, Nat.cast_zero, zero_div, zero_mul, zero_mul]
  have hint : Integrable (fun c ↦ (recMarkovPermutonLimit c).patternDensity π)
      (recMarkovMeasure p) :=
    Integrable.of_bound
      ((Permuton.measurable_patternDensity π).comp
        measurable_recMarkovPermutonLimit).aestronglyMeasurable
      1 (Eventually.of_forall fun c ↦ by
        have hmem := (recMarkovPermutonLimit c).patternDensity_mem_Icc π
        rw [Real.norm_of_nonneg hmem.1]
        exact hmem.2)
  exact (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun c ↦ (recMarkovPermutonLimit c).patternDensity_nonneg π) hint).mp
      hint0

/-- If `π` is not a separable permutation, then `dens(π, μ^{rec}_p) = 0` almost surely under
`recProbMeasure p`. -/
theorem ae_patternDensity_eq_zero_of_not_isSeparablePerm (p : unitInterval) {π : PatternPerm}
    (hπ : ¬ π.IsSeparablePerm) :
    ∀ᵐ ω ∂(recProbMeasure p), (recPermuton ω.1 ω.2).patternDensity π = 0 := by
  have hcnt : π.incBinTreeCount = 0 :=
    Nat.eq_zero_of_not_pos ((PatternPerm.incBinTreeCount_pos_iff_isSeparablePerm π).not.mpr hπ)
  have hint0 : ∫ ω, (recPermuton ω.1 ω.2).patternDensity π ∂(recProbMeasure p) = 0 := by
    rw [(expected_patternDensity_recPermuton p π).2, hcnt, Nat.cast_zero, zero_div, zero_mul,
      zero_mul]
  have hint : Integrable (fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).patternDensity π)
      (recProbMeasure p) :=
    Integrable.of_bound
      ((Permuton.measurable_patternDensity π).comp measurable_recPermuton).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        have hmem := (recPermuton ω.1 ω.2).patternDensity_mem_Icc π
        rw [Real.norm_of_nonneg hmem.1]
        exact hmem.2)
  exact (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).patternDensity_nonneg π) hint).mp
      hint0

end Papers.arxiv_2306_04278
