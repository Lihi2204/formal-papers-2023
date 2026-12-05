module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski,
   "Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression", arXiv:2303.04859 (v1),
   https://arxiv.org/abs/2303.04859v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04859.L2JuntaLearning

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Algorithm 1 and Theorem 1 (`arXiv:2303.04859v1`)

Formalization of the two counterexamples accompanying
`Papers.arxiv_2303_04859.L2JuntaLearning`:
1. **Algorithm 1 Selection Discrepancy (`main.tex:190-196`)**: `IsAlgL2SquareSelect` models the
   literal squared-loss subset-selection step in Algorithm 1, `exists_algL2SquareSelect` proves
   existence, and `algL2SquareSelect_not_pac` shows it is not agnostically PAC for `k = 1, d = 2`.
2. **Confidence Term Discrepancy (`main.tex:251`)**: `kJunta_vc_delta_literal_false` refutes the
   literal confidence term `√(log(1/δ)/(2n))` under agnostic label noise.

## Main declarations

- `Papers.arxiv_2303_04859.IsAlgL2SquareSelect`,
  `Papers.arxiv_2303_04859.exists_algL2SquareSelect`,
  `Papers.arxiv_2303_04859.algL2SquareSelect_not_pac`
- `Papers.arxiv_2303_04859.kJunta_vc_delta_literal_false`

## Source correspondence & formalization notes

`main.tex:190-196`, `main.tex:247-254`. See
`Papers/arxiv_2303_04859/README.md` (`## Formalization Notes`) for the local discrepancies and
repairs (proved in `L2JuntaLearning.lean`). All proofs use only standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_04859

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2303_04859

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Finite Discrete Measure Helpers -/

section DiscreteMeasureHelpers

private def finiteMix {α : Type*} [MeasurableSpace α] {m : ℕ}
    (a : Fin m → α) (w : Fin m → ℝ) : Measure α :=
  Measure.sum fun k ↦ ENNReal.ofReal (w k) • Measure.dirac (a k)

private lemma finiteMix_apply {α : Type*} [MeasurableSpace α] {m : ℕ}
    (a : Fin m → α) (w : Fin m → ℝ) {s : Set α} (hs : MeasurableSet s) :
    finiteMix a w s = ∑ k : Fin m, s.indicator (fun _ ↦ ENNReal.ofReal (w k)) (a k) := by
  classical
  rw [finiteMix, Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply, Set.indicator_apply,
    Pi.one_apply]
  split_ifs <;> simp

private lemma finiteMix_real_apply {α : Type*} [MeasurableSpace α] {m : ℕ}
    (a : Fin m → α) {w : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k) {s : Set α} (hs : MeasurableSet s) :
    (finiteMix a w).real s = ∑ k : Fin m, s.indicator (fun _ ↦ w k) (a k) := by
  classical
  rw [measureReal_def, finiteMix_apply a w hs]
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ s.indicator (fun _ ↦ w k) (a k) :=
    fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw k) _
  have heq : ∀ k : Fin m, s.indicator (fun _ ↦ ENNReal.ofReal (w k)) (a k) =
      ENNReal.ofReal (s.indicator (fun _ ↦ w k) (a k)) := fun k ↦ by
    rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp
  simp_rw [heq]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

private lemma isProbabilityMeasure_finiteMix {α : Type*} [MeasurableSpace α] {m : ℕ}
    (a : Fin m → α) {w : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k : Fin m, w k = 1) :
    IsProbabilityMeasure (finiteMix a w) := by
  refine ⟨?_⟩
  rw [finiteMix_apply a w MeasurableSet.univ,
    Finset.sum_congr rfl fun k _ ↦ Set.indicator_of_mem (Set.mem_univ (a k)) _,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw k), hsum, ENNReal.ofReal_one]

private lemma ae_finiteMix_of_forall {α : Type*} [MeasurableSpace α] {m : ℕ}
    (a : Fin m → α) (w : Fin m → ℝ) {P : α → Prop} (hs : MeasurableSet {x | ¬P x})
    (hP : ∀ k, P (a k)) : ∀ᵐ x ∂finiteMix a w, P x := by
  rw [ae_iff, finiteMix_apply a w hs]
  exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (not_not.mpr (hP k)) _

end DiscreteMeasureHelpers

/-! ### 2. Counterexample to Squared-Loss Subset Selection -/

section SquareSelectCounterexample

/-- Literal reading of Algorithm 1: for each `k`-element subset `J'`, compute an empirical
squared-loss minimizer `pChoice J' ∈ polySupportedOn d k J'`, select `J` minimizing empirical
squared loss, and output `signPred (pChoice J)`. -/
def IsAlgL2SquareSelect {d n : ℕ} (k : ℕ) (S : Fin n → Ω[Fin d] × ℝ)
    (g : Ω[Fin d] → ℝ) : Prop :=
  ∃ (pChoice : Finset (Fin d) → MvPolynomial (Fin d) ℝ) (J : Finset (Fin d)), J.card = k ∧
    (∀ J', J'.card = k → IsEmpSqMinimizerOnJ k S J' (pChoice J')) ∧
    (∀ J', J'.card = k →
      empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) (pChoice J)) ≤
        empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) (pChoice J'))) ∧
    g = fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J))

/-- Definitional expansion of `IsAlgL2SquareSelect`. -/
lemma isAlgL2SquareSelect_def {d n : ℕ} (k : ℕ) (S : Fin n → Ω[Fin d] × ℝ)
    (g : Ω[Fin d] → ℝ) : IsAlgL2SquareSelect k S g =
      (∃ (pChoice : Finset (Fin d) → MvPolynomial (Fin d) ℝ) (J : Finset (Fin d)), J.card = k ∧
        (∀ J', J'.card = k → IsEmpSqMinimizerOnJ k S J' (pChoice J')) ∧
        (∀ J', J'.card = k →
          empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) (pChoice J)) ≤
            empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) (pChoice J'))) ∧
        g = fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J))) := by rfl

/-- Characterization of `IsAlgL2SquareSelect`. -/
@[simp, grind =] lemma isAlgL2SquareSelect_iff {d n : ℕ} {k : ℕ}
    {S : Fin n → Ω[Fin d] × ℝ} {g : Ω[Fin d] → ℝ} : IsAlgL2SquareSelect k S g ↔
      ∃ (pChoice : Finset (Fin d) → MvPolynomial (Fin d) ℝ) (J : Finset (Fin d)), J.card = k ∧
        (∀ J', J'.card = k → IsEmpSqMinimizerOnJ k S J' (pChoice J')) ∧
        (∀ J', J'.card = k →
          empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) (pChoice J)) ≤
            empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) (pChoice J'))) ∧
        g = fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J)) := by
  rw [isAlgL2SquareSelect_def]

/-- Existence of a valid `IsAlgL2SquareSelect` output whenever `k ≤ d`. -/
theorem exists_algL2SquareSelect {d k n : ℕ} (hk : k ≤ d) (S : Fin n → Ω[Fin d] × ℝ) :
    ∃ g : Ω[Fin d] → ℝ, IsAlgL2SquareSelect k S g := by
  classical
  let pChoice : Finset (Fin d) → MvPolynomial (Fin d) ℝ := fun J' ↦
    if hJ' : J'.card = k then (exists_empSqMinimizerOnJ d k n S J' hJ'.le).choose else 0
  have hpChoice : ∀ J', J'.card = k → IsEmpSqMinimizerOnJ k S J' (pChoice J') := fun J' hJ' ↦ by
    dsimp [pChoice]; split_ifs; exact (exists_empSqMinimizerOnJ d k n S J' hJ'.le).choose_spec
  obtain ⟨J, hJ_mem, hJ_min⟩ := Finset.exists_mem_eq_inf' (kSubsets_nonempty hk)
    (fun J' ↦ empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) (pChoice J')))
  refine ⟨fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J)),
    isAlgL2SquareSelect_iff.mpr ⟨pChoice, J, (Finset.mem_filter.mp hJ_mem).2, hpChoice,
      fun J' hJ' ↦ ?_, rfl⟩⟩
  rw [← hJ_min]; exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ J', hJ'⟩)

private def cxTT : Ω[Fin 2] := fun _ ↦ true
private def cxFT : Ω[Fin 2] := fun i ↦ if i = 0 then false else true
private def cxFF : Ω[Fin 2] := fun _ ↦ false

private lemma cx_distinct : cxTT ≠ cxFT ∧ cxTT ≠ cxFF ∧ cxFT ≠ cxFF :=
  ⟨fun h ↦ by simpa [cxTT, cxFT] using congrFun h 0,
   fun h ↦ by simpa [cxTT, cxFF] using congrFun h 0,
   fun h ↦ by simpa [cxFT, cxFF] using congrFun h 1⟩

private def cxAtoms : Fin 5 → Ω[Fin 2] × ℝ
  | 0 => (cxTT, 1) | 1 => (cxFT, 1) | 2 => (cxFT, -1) | 3 => (cxFF, 1) | 4 => (cxFF, -1)

private def cxWeights : Fin 5 → ℝ
  | 0 => 4 / 20 | 1 => 5 / 20 | 2 => 3 / 20 | 3 => 3 / 20 | 4 => 5 / 20

private lemma cxWeights_nonneg (m : Fin 5) : 0 ≤ cxWeights m := by
  fin_cases m <;> norm_num [cxWeights]

private lemma cxAtoms_inj : Function.Injective cxAtoms := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp only [cxAtoms, Prod.mk.injEq] at hij
  all_goals first
    | rfl | (exfalso; exact absurd hij.1 cx_distinct.1)
    | (exfalso; exact absurd hij.1 cx_distinct.2.1)
    | (exfalso; exact absurd hij.1 cx_distinct.2.2)
    | (exfalso; exact absurd hij.1 cx_distinct.1.symm)
    | (exfalso; exact absurd hij.1 cx_distinct.2.1.symm)
    | (exfalso; exact absurd hij.1 cx_distinct.2.2.symm) | norm_num at hij

private lemma cxSq_h0 (m : Fin 5) :
    let h₀ : Ω[Fin 2] → ℝ := fun x ↦ if x 0 then 1 else 0
    ((cxAtoms m).2 - h₀ (cxAtoms m).1) ^ 2 = if m = 0 then 0 else 1 := by
  fin_cases m <;> dsimp <;> simp [cxAtoms, cxTT, cxFT, cxFF]

private def cxDist : Measure (Ω[Fin 2] × ℝ) := finiteMix cxAtoms cxWeights

private lemma isProbabilityMeasure_cxDist : IsProbabilityMeasure cxDist :=
  isProbabilityMeasure_finiteMix cxAtoms cxWeights_nonneg
    (by simp [Fin.sum_univ_five, cxWeights]; norm_num)

private lemma isBoolLabel_cxDist : IsBoolLabel cxDist := by
  rw [isBoolLabel_iff]
  refine ae_finiteMix_of_forall cxAtoms cxWeights ?_ fun m ↦ by fin_cases m <;> simp [cxAtoms]
  exact ((measurableSet_eq_fun measurable_snd measurable_const).union
    (measurableSet_eq_fun measurable_snd measurable_const)).compl

private lemma cxDist_real_singleton (m : Fin 5) : cxDist.real {cxAtoms m} = cxWeights m := by
  rw [cxDist, finiteMix_real_apply cxAtoms cxWeights_nonneg (measurableSet_singleton _),
    Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · exact Set.indicator_of_mem (Set.mem_singleton _) _
  · exact fun k _ hkm ↦ Set.indicator_of_notMem
      (fun h ↦ hkm (cxAtoms_inj (Set.mem_singleton_iff.mp h))) _

private lemma cxDist_ae_range : ∀ᵐ p ∂cxDist, ∃ m : Fin 5, p = cxAtoms m := by
  refine ae_finiteMix_of_forall cxAtoms cxWeights ?_ fun m ↦ ⟨m, rfl⟩
  rw [show {p : Ω[Fin 2] × ℝ | ¬∃ m : Fin 5, p = cxAtoms m} = (⋃ m : Fin 5, {cxAtoms m})ᶜ by
    ext p; simp [eq_comm]]
  exact (MeasurableSet.iUnion fun m ↦ measurableSet_singleton (cxAtoms m)).compl

private lemma cxDist_kJuntaOpt_le : kJuntaOpt cxDist 1 ≤ 3 / 10 := by
  let g1 : Ω[Fin 2] → ℝ := fun x ↦ if x 1 then 1 else -1
  have hg1 : g1 ∈ kJuntaSet 2 1 := mem_kJuntaSet_iff.mpr
    ⟨fun x ↦ by dsimp [g1]; split_ifs <;> simp, {1}, by simp,
      fun x y hxy ↦ by dsimp [g1]; rw [hxy 1 (Finset.mem_singleton_self 1)]⟩
  refine (kJuntaOpt_le cxDist hg1).trans_eq ?_
  rw [zeroOneLoss_def, cxDist, finiteMix_real_apply cxAtoms cxWeights_nonneg
    (measurableSet_ne_pred Measurable.of_discrete), Fin.sum_univ_five,
    Set.indicator_of_notMem (by simp [cxAtoms, cxTT, g1]),
    Set.indicator_of_notMem (by simp [cxAtoms, cxFT, g1]),
    Set.indicator_of_mem (by simp [cxAtoms, cxFT, g1]; norm_num),
    Set.indicator_of_mem (by simp [cxAtoms, cxFF, g1]; norm_num),
    Set.indicator_of_notMem (by simp [cxAtoms, cxFF, g1])]
  norm_num [cxWeights]

private lemma cxDist_zeroOneLoss_ge_of_dependsOnlyOn_zero {g : Ω[Fin 2] → ℝ}
    (hg_b : BooleanFunction.IsBoolValued g) (hg_d : BooleanFunction.DependsOnlyOn {0} g) :
    2 / 5 ≤ zeroOneLoss cxDist g := by
  have heq : g cxFT = g cxFF := hg_d fun i hi ↦ by
    rw [Finset.mem_singleton.mp hi]; simp [cxFT, cxFF]
  rw [zeroOneLoss_def, cxDist, finiteMix_real_apply cxAtoms cxWeights_nonneg
    (measurableSet_ne_pred Measurable.of_discrete), Fin.sum_univ_five]
  have hnn : ∀ m : Fin 5, 0 ≤ {p : Ω[Fin 2] × ℝ | p.2 ≠ g p.1}.indicator
      (fun _ ↦ cxWeights m) (cxAtoms m) := fun m ↦
    Set.indicator_nonneg (fun _ _ ↦ cxWeights_nonneg m) _
  rcases BooleanFunction.isBoolValued_iff.mp hg_b cxFF with hs1 | hsm1
  · have h2 : {p : Ω[Fin 2] × ℝ | p.2 ≠ g p.1}.indicator (fun _ ↦ cxWeights 2) (cxAtoms 2) =
        cxWeights 2 := Set.indicator_of_mem (by simp [cxAtoms, heq, hs1]; norm_num) _
    have h4 : {p : Ω[Fin 2] × ℝ | p.2 ≠ g p.1}.indicator (fun _ ↦ cxWeights 4) (cxAtoms 4) =
        cxWeights 4 := Set.indicator_of_mem (by simp [cxAtoms, hs1]; norm_num) _
    linarith [hnn 0, hnn 1, hnn 3, h2, h4, show cxWeights 2 + cxWeights 4 = 2 / 5 by
      norm_num [cxWeights]]
  · have h1 : {p : Ω[Fin 2] × ℝ | p.2 ≠ g p.1}.indicator (fun _ ↦ cxWeights 1) (cxAtoms 1) =
        cxWeights 1 := Set.indicator_of_mem (by simp [cxAtoms, heq, hsm1]; norm_num) _
    have h3 : {p : Ω[Fin 2] × ℝ | p.2 ≠ g p.1}.indicator (fun _ ↦ cxWeights 3) (cxAtoms 3) =
        cxWeights 3 := Set.indicator_of_mem (by simp [cxAtoms, hsm1]; norm_num) _
    linarith [hnn 0, hnn 2, hnn 4, h1, h3, show cxWeights 1 + cxWeights 3 = 2 / 5 by
      norm_num [cxWeights]]

private lemma quad_weighted_min {P N a : ℝ} (hPN : 0 < P + N) :
    4 * P * N / (P + N) ≤ P * (1 - a) ^ 2 + N * (-1 - a) ^ 2 := by
  rw [div_le_iff₀ hPN]; nlinarith [sq_nonneg ((P + N) * a - (P - N))]

private lemma measurable_fiberMean {d n : ℕ} (J : Finset (Fin d)) :
    Measurable fun (S : Fin n → Ω[Fin d] × ℝ) (x : Ω[Fin d]) ↦ fiberMean J S x := by
  simp_rw [fiberMean_apply]
  refine measurable_pi_iff.mpr fun x ↦ Measurable.div ?_ ?_ <;>
    refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
      (((measurable_restrictJ J).comp (measurable_fst.comp (measurable_pi_apply i)))
        (measurableSet_singleton (restrictJ J x))) ?_ measurable_const
  · exact measurable_snd.comp (measurable_pi_apply i)
  · exact measurable_const

private lemma measurable_empiricalSqLoss_fiberMean {d n : ℕ} (J : Finset (Fin d)) :
    Measurable fun S : Fin n → Ω[Fin d] × ℝ ↦ empiricalSqLoss S (fiberMean J S) := by
  classical
  let extJ : (J → Bool) → Ω[Fin d] := fun u i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else false
  simp_rw [empiricalSqLoss_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hpt : (fun S : Fin n → Ω[Fin d] × ℝ ↦ fiberMean J S (S i).1) = fun S ↦ ∑ u : (J → Bool),
      if restrictJ J (S i).1 = u then fiberMean J S (extJ u) else 0 := by
    ext S
    rw [Finset.sum_eq_single (restrictJ J (S i).1)
      (fun u _ hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hu)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hre : restrictJ J (extJ (restrictJ J (S i).1)) = restrictJ J (S i).1 := by
      ext j; rw [restrictJ_apply]; simp [extJ, j.2]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, fiberMean_apply, fiberMean_apply, hre]
  have hfm : Measurable fun S : Fin n → Ω[Fin d] × ℝ ↦ fiberMean J S (S i).1 := by
    rw [hpt]
    refine Finset.measurable_sum Finset.univ fun u _ ↦ Measurable.ite
      (((measurable_restrictJ J).comp (measurable_fst.comp (measurable_pi_apply i)))
        (measurableSet_singleton u))
      ((measurable_pi_apply (extJ u)).comp (measurable_fiberMean J)) measurable_const
  exact ((measurable_snd.comp (measurable_pi_apply i)).sub hfm).pow_const 2

/-- Counterexample showing that choosing `J` in Algorithm 1 by minimizing the empirical squared
loss (`IsAlgL2SquareSelect`) is not agnostically PAC for `k = 1, d = 2`. -/
theorem algL2SquareSelect_not_pac :
    ∃ D : Measure (Ω[Fin 2] × ℝ), IsProbabilityMeasure D ∧ IsBoolLabel D ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (∃ gSel : (Fin n → Ω[Fin 2] × ℝ) → Ω[Fin 2] → ℝ,
          Measurable gSel ∧ ∀ S, IsAlgL2SquareSelect 1 S (gSel S)) ∧
        ∀ gSel : (Fin n → Ω[Fin 2] × ℝ) → Ω[Fin 2] → ℝ, (∀ S, IsAlgL2SquareSelect 1 S (gSel S)) →
          (Measure.pi fun _ : Fin n ↦ D).real
            {S | zeroOneLoss D (gSel S) ≤ kJuntaOpt D 1 + (1 / 100 : ℝ)} < 1 - (1 / 2 : ℝ) := by
  classical
  have hprobD : IsProbabilityMeasure cxDist := isProbabilityMeasure_cxDist
  refine ⟨cxDist, hprobD, isBoolLabel_cxDist, 10000000, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  let J0 : Finset (Fin 2) := {0}; let J1 : Finset (Fin 2) := {1}
  have hJ_dich : ∀ J : Finset (Fin 2), J.card = 1 → J = J0 ∨ J = J1 := fun J hJ ↦ by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ; fin_cases a <;> simp [J0, J1]
  constructor
  · let gSel : (Fin n → Ω[Fin 2] × ℝ) → Ω[Fin 2] → ℝ := fun S x ↦
      signPred (if empiricalSqLoss S (fiberMean J0 S) ≤ empiricalSqLoss S (fiberMean J1 S)
        then fiberMean J0 S x else fiberMean J1 S x)
    refine ⟨gSel, measurable_pi_iff.mpr fun x ↦ measurable_signPred.comp (Measurable.ite
      (measurableSet_le (measurable_empiricalSqLoss_fiberMean J0)
        (measurable_empiricalSqLoss_fiberMean J1))
      ((measurable_pi_apply x).comp (measurable_fiberMean J0))
      ((measurable_pi_apply x).comp (measurable_fiberMean J1))), fun S ↦ ?_⟩
    let pChoice : Finset (Fin 2) → MvPolynomial (Fin 2) ℝ := fun J' ↦
      if hJ' : J'.card = 1 then
        (exists_empSqMinimizerOnJ_eq_fiberMean 2 1 n S J' hJ'.le).choose else 0
    have hpChoice : ∀ J' (hJ' : J'.card = 1), IsEmpSqMinimizerOnJ 1 S J' (pChoice J') ∧
        ∀ x : Ω[Fin 2], MvPolynomial.eval (boolToReal x) (pChoice J') = fiberMean J' S x :=
      fun J' hJ' ↦ by dsimp [pChoice]; split_ifs; exact
        (exists_empSqMinimizerOnJ_eq_fiberMean 2 1 n S J' hJ'.le).choose_spec
    have heval_sq : ∀ J' (hJ' : J'.card = 1),
        empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) (pChoice J')) =
          empiricalSqLoss S (fiberMean J' S) := fun J' hJ' ↦ by
      rw [empiricalSqLoss_def, empiricalSqLoss_def]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hpChoice J' hJ').2]
    by_cases hle : empiricalSqLoss S (fiberMean J0 S) ≤ empiricalSqLoss S (fiberMean J1 S)
    · refine isAlgL2SquareSelect_iff.mpr
        ⟨pChoice, J0, by simp [J0], fun J' hJ' ↦ (hpChoice J' hJ').1, fun J' hJ' ↦ ?_, ?_⟩
      · rw [heval_sq J0 (by simp [J0]), heval_sq J' hJ']
        rcases hJ_dich J' hJ' with rfl | rfl <;> [exact le_rfl; exact hle]
      · ext x; dsimp [gSel]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, (hpChoice J0 (by simp [J0])).2]
    · refine isAlgL2SquareSelect_iff.mpr
        ⟨pChoice, J1, by simp [J1], fun J' hJ' ↦ (hpChoice J' hJ').1, fun J' hJ' ↦ ?_, ?_⟩
      · rw [heval_sq J1 (by simp [J1]), heval_sq J' hJ']
        rcases hJ_dich J' hJ' with rfl | rfl <;> [exact le_of_not_ge hle; exact le_rfl]
      · ext x; dsimp [gSel]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, (hpChoice J1 (by simp [J1])).2]
  · intro gSel hgSel
    let Pn : Measure (Fin n → Ω[Fin 2] × ℝ) := Measure.pi fun _ : Fin n ↦ cxDist
    let ind : Fin 5 → Ω[Fin 2] × ℝ → ℝ :=
      fun m ↦ ({cxAtoms m} : Set (Ω[Fin 2] × ℝ)).indicator (fun _ ↦ (1 : ℝ))
    let Bad : Fin 5 → Set (Fin n → Ω[Fin 2] × ℝ) :=
      fun m ↦ {S | (1 / 1000 : ℝ) ≤ |empiricalExpectation S (ind m) - cxWeights m|}
    have hind_m : ∀ m : Fin 5, Measurable (ind m) := fun m ↦
      measurable_const.indicator (measurableSet_singleton (cxAtoms m))
    have hBad_meas : ∀ m : Fin 5, MeasurableSet (Bad m) := fun m ↦ measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_empiricalExpectation (hind_m m)).sub
        measurable_const))
    have hBad_le : ∀ m : Fin 5, Pn.real (Bad m) ≤ 2 / 21 := fun m ↦ by
      have hind_int : ∫ z, ind m z ∂cxDist = cxWeights m := by
        rw [integral_indicator (measurableSet_singleton (cxAtoms m)), setIntegral_const,
          smul_eq_mul, mul_one, cxDist_real_singleton m]
      have hhoef := measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
        (P := cxDist) hn_pos (hind_m m) (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num)
        (ae_of_all cxDist fun z ↦ by dsimp [ind]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
        (t := (1 / 1000 : ℝ)) (by norm_num)
      rw [hind_int] at hhoef
      have hn_r : (10000000 : ℝ) ≤ n := by exact_mod_cast hn
      have hexp : (21 : ℝ) ≤ Real.exp ((n : ℝ) / 500000) :=
        (by linarith : (21 : ℝ) ≤ (n : ℝ) / 500000 + 1).trans (Real.add_one_le_exp _)
      have hinv : Real.exp (-2 * (n : ℝ) * (1 / 1000 : ℝ) ^ 2 / (1 - 0) ^ 2) ≤ 1 / 21 := by
        rw [show -2 * (n : ℝ) * (1 / 1000 : ℝ) ^ 2 / (1 - 0) ^ 2 = -((n : ℝ) / 500000) by ring,
          Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hexp
      exact hhoef.trans (by linarith)
    have hUnion_le : Pn.real (⋃ m : Fin 5, Bad m) ≤ 10 / 21 := by
      have hbi : (⋃ m : Fin 5, Bad m) = ⋃ m ∈ (Finset.univ : Finset (Fin 5)), Bad m := by
        ext S; simp
      calc Pn.real (⋃ m : Fin 5, Bad m)
          ≤ ∑ m : Fin 5, Pn.real (Bad m) := by
            rw [hbi]
            exact measureReal_biUnion_finset_le (μ := Pn) (Finset.univ : Finset (Fin 5)) Bad
        _ ≤ ∑ _m : Fin 5, (2 / 21 : ℝ) := Finset.sum_le_sum fun m _ ↦ hBad_le m
        _ = 10 / 21 := by simp; norm_num
    let Supp : Set (Fin n → Ω[Fin 2] × ℝ) := {S | ∀ i : Fin n, ∃ m : Fin 5, S i = cxAtoms m}
    have hSupp_ae : ∀ᵐ S ∂Pn, S ∈ Supp := ae_all_iff.mpr fun i ↦ by
      have hmap : Pn.map (fun S : Fin n → Ω[Fin 2] × ℝ ↦ S i) = cxDist :=
        (measurePreserving_eval (fun _ : Fin n ↦ cxDist) i).map_eq
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (hmap.symm ▸ cxDist_ae_range)
    let Good : Set (Fin n → Ω[Fin 2] × ℝ) := (⋃ m : Fin 5, Bad m)ᶜ ∩ Supp
    have hGood_gt : (1 / 2 : ℝ) < Pn.real Good := by
      have h1 : 1 - 10 / 21 ≤ Pn.real (⋃ m : Fin 5, Bad m)ᶜ := by
        rw [measureReal_compl (MeasurableSet.iUnion hBad_meas), probReal_univ]; linarith
      linarith [h1.trans (measureReal_inter_ae_ge hSupp_ae)]
    have hGood_fail : ∀ S ∈ Good,
        ¬ (zeroOneLoss cxDist (gSel S) ≤ kJuntaOpt cxDist 1 + (1 / 100 : ℝ)) := by
      intro S ⟨hS_bad, hS_supp⟩
      let F : Fin 5 → Finset (Fin n) := fun m ↦ Finset.univ.filter fun i : Fin n ↦ S i = cxAtoms m
      let phat : Fin 5 → ℝ := fun m ↦ empiricalExpectation S (ind m)
      have hphat_eq : ∀ m : Fin 5, phat m = ((n : ℝ)⁻¹) * ((F m).card : ℝ) := fun m ↦ by
        dsimp [phat, F]; rw [empiricalExpectation_def, Fintype.card_fin]
        congr 1; simp_rw [ind, Set.indicator_apply, Set.mem_singleton_iff, Finset.sum_boole]
      have hbd : ∀ m : Fin 5, phat m - cxWeights m < 1 / 1000 ∧ cxWeights m - phat m < 1 / 1000 :=
        fun m ↦ abs_sub_lt_iff.mp
          (by by_contra hge; exact hS_bad (Set.mem_iUnion.mpr ⟨m, not_lt.mp hge⟩))
      have h0 := hbd 0; have h1 := hbd 1; have h2 := hbd 2; have h3 := hbd 3; have h4 := hbd 4
      simp only [cxWeights] at h0 h1 h2 h3 h4
      have hsqJ0_lt : empiricalSqLoss S (fiberMean J0 S) < 801 / 1000 := by
        let h₀ : Ω[Fin 2] → ℝ := fun x ↦ if x 0 then 1 else 0
        have hh₀ : BooleanFunction.DependsOnlyOn J0 h₀ := fun x y hxy ↦ by
          dsimp [h₀]; rw [hxy 0 (by simp [J0])]
        have hmin := (pythagorean_empiricalSqLoss_fiberMean J0 S hh₀).symm
        have hnn : 0 ≤ ((n : ℝ)⁻¹) *
            ∑ i : Fin n, (fiberMean J0 S (S i).1 - h₀ (S i).1) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hloss_h₀ : empiricalSqLoss S h₀ = 1 - phat 0 := by
          have hpt : ∀ i : Fin n, ((S i).2 - h₀ (S i).1) ^ 2 = 1 - ind 0 (S i) := fun i ↦ by
            obtain ⟨m, hm⟩ := hS_supp i
            rw [hm, cxSq_h0 m]; dsimp only [ind]
            by_cases hm0 : m = 0
            · subst hm0; rw [Set.indicator_of_mem (Set.mem_singleton _)]; simp
            · rw [Set.indicator_of_notMem
                (fun h ↦ hm0 (cxAtoms_inj (Set.mem_singleton_iff.mp h)))]; simp [hm0]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          change empiricalSqLoss S h₀ = 1 - empiricalExpectation S (ind 0)
          rw [empiricalSqLoss_def, empiricalExpectation_def, Fintype.card_fin]
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_ne]
        linarith
      have hsqJ1_gt : (811 / 1000 : ℝ) < empiricalSqLoss S (fiberMean J1 S) := by
        let h₁ := fiberMean J1 S
        have heq_FT : h₁ cxFT = h₁ cxTT := (dependsOnlyOn_fiberMean J1 S) fun i hi ↦ by
          rw [Finset.mem_singleton.mp hi]; simp [cxFT, cxTT]
        have hF_univ : Finset.univ.biUnion F = (Finset.univ : Finset (Fin n)) := by
          ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
            iff_true, F]; exact hS_supp i
        have hF_disj : (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint F :=
          fun a _ b _ hab ↦ by
            dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro i ha hb
            exact hab (cxAtoms_inj (((Finset.mem_filter.mp ha).2).symm.trans
              (Finset.mem_filter.mp hb).2))
        have hsum_split : empiricalSqLoss S h₁ =
            (phat 0 + phat 1) * (1 - h₁ cxTT) ^ 2 + phat 2 * (-1 - h₁ cxTT) ^ 2 +
              phat 3 * (1 - h₁ cxFF) ^ 2 + phat 4 * (-1 - h₁ cxFF) ^ 2 := by
          rw [empiricalSqLoss_def, ← hF_univ, Finset.sum_biUnion hF_disj, Fin.sum_univ_five]
          have hterm : ∀ m : Fin 5, ∀ c : ℝ, (∀ i ∈ F m, ((S i).2 - h₁ (S i).1) ^ 2 = c) →
              ((n : ℝ)⁻¹) * ∑ i ∈ F m, ((S i).2 - h₁ (S i).1) ^ 2 = phat m * c := fun m c hc ↦ by
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hphat_eq m]; ring
          rw [mul_add, mul_add, mul_add, mul_add,
            hterm 0 ((1 - h₁ cxTT) ^ 2)
              (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp [cxAtoms]),
            hterm 1 ((1 - h₁ cxTT) ^ 2)
              (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp [cxAtoms, heq_FT]),
            hterm 2 ((-1 - h₁ cxTT) ^ 2)
              (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp [cxAtoms, heq_FT]),
            hterm 3 ((1 - h₁ cxFF) ^ 2)
              (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp [cxAtoms]),
            hterm 4 ((-1 - h₁ cxFF) ^ 2)
              (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp [cxAtoms])]
          ring
        have hq1 :=
          quad_weighted_min (P := phat 0 + phat 1) (N := phat 2) (a := h₁ cxTT) (by linarith)
        have hq2 := quad_weighted_min (P := phat 3) (N := phat 4) (a := h₁ cxFF) (by linarith)
        have hlb1 : (442 / 1000 : ℝ) <
            4 * (phat 0 + phat 1) * phat 2 / (phat 0 + phat 1 + phat 2) := by
          rw [lt_div_iff₀ (by linarith)]; nlinarith
        have hlb2 : (369 / 1000 : ℝ) < 4 * phat 3 * phat 4 / (phat 3 + phat 4) := by
          rw [lt_div_iff₀ (by linarith)]; nlinarith
        change (811 / 1000 : ℝ) < empiricalSqLoss S h₁; linarith
      obtain ⟨pChoice, J, hJ_card, hpChoice, hJ_min, hg_eq⟩ :=
        isAlgL2SquareSelect_iff.mp (hgSel S)
      have hJ_eq0 : J = J0 := by
        rcases hJ_dich J hJ_card with rfl | rfl
        · rfl
        · exfalso; have hle := hJ_min J0 (by simp [J0])
          rw [(empiricalSqLoss_empSqMinimizerOnJ_decomp (by simp [J1])
            (hpChoice J1 (by simp [J1]))).1,
            (empiricalSqLoss_empSqMinimizerOnJ_decomp (by simp [J0])
              (hpChoice J0 (by simp [J0]))).1] at hle
          linarith
      subst hJ_eq0
      have hg_bool : BooleanFunction.IsBoolValued (gSel S) := by
        rw [hg_eq]; exact BooleanFunction.isBoolValued_iff.mpr fun x ↦ signPred_eq_one_or_neg_one _
      have hg_dep : BooleanFunction.DependsOnlyOn {0} (gSel S) := by
        rw [hg_eq, signPred_comp_eq_boolRound]
        have hp_mem := (isEmpSqMinimizerOnJ_iff.mp (hpChoice {0} (by simp))).1
        exact (dependsOnlyOn_mvPolynomial_eval_J (mem_polySupportedOn_iff.mp hp_mem).2).boolRound
      linarith [cxDist_zeroOneLoss_ge_of_dependsOnlyOn_zero hg_bool hg_dep, cxDist_kJuntaOpt_le]
    have hSupp_meas : MeasurableSet Supp := by
      rw [show Supp = ⋂ i : Fin n, ⋃ m : Fin 5, {S | S i = cxAtoms m} by ext S; simp [Supp]]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun m ↦
        measurableSet_eq_fun (measurable_pi_apply i) measurable_const
    have hGood_meas : MeasurableSet Good := (MeasurableSet.iUnion hBad_meas).compl.inter hSupp_meas
    calc Pn.real {S | zeroOneLoss cxDist (gSel S) ≤ kJuntaOpt cxDist 1 + (1 / 100 : ℝ)}
        ≤ Pn.real Goodᶜ := measureReal_mono fun S hS hG ↦ hGood_fail S hG hS
      _ = 1 - Pn.real Good := by rw [measureReal_compl hGood_meas, probReal_univ]
      _ < 1 - 1 / 2 := by linarith

end SquareSelectCounterexample

/-! ### 3. Counterexample to Literal Theorem 1 Confidence Term -/

section ConfidenceCounterexample

private def biasX0 : Ω[Fin 2] := fun _ ↦ true

private def biasAtoms : Fin 2 → Ω[Fin 2] × ℝ | 0 => (biasX0, 1) | 1 => (biasX0, -1)

private def biasWeights (η : ℝ) : Fin 2 → ℝ | 0 => 1 / 2 + η | 1 => 1 / 2 - η

private def biasDist (η : ℝ) : Measure (Ω[Fin 2] × ℝ) := finiteMix biasAtoms (biasWeights η)

private lemma biasDist_apply (η : ℝ) {s : Set (Ω[Fin 2] × ℝ)} (hs : MeasurableSet s) :
    biasDist η s =
      s.indicator (fun _ ↦ ENNReal.ofReal (1 / 2 + η)) (biasX0, (1 : ℝ)) +
        s.indicator (fun _ ↦ ENNReal.ofReal (1 / 2 - η)) (biasX0, (-1 : ℝ)) := by
  rw [biasDist, finiteMix_apply biasAtoms (biasWeights η) hs, Fin.sum_univ_two]; rfl

private lemma isProbabilityMeasure_biasDist {η : ℝ} (hη0 : 0 ≤ η) (hη12 : η ≤ 1 / 2) :
    IsProbabilityMeasure (biasDist η) :=
  isProbabilityMeasure_finiteMix biasAtoms
    (fun i ↦ by fin_cases i <;> simp [biasWeights] <;> linarith)
    (by simp [Fin.sum_univ_two, biasWeights]; norm_num)

private lemma isBoolLabel_biasDist (η : ℝ) : IsBoolLabel (biasDist η) := by
  rw [isBoolLabel_iff]
  refine ae_finiteMix_of_forall biasAtoms (biasWeights η) ?_ fun i ↦ by
    fin_cases i <;> simp [biasAtoms]
  exact ((measurableSet_eq_fun measurable_snd measurable_const).union
    (measurableSet_eq_fun measurable_snd measurable_const)).compl

private lemma kJuntaOpt_biasDist_le {η : ℝ} (hη12 : η ≤ 1 / 2) :
    kJuntaOpt (biasDist η) 1 ≤ 1 / 2 - η := by
  refine (kJuntaOpt_le (biasDist η) (const_one_mem_kJuntaSet 2 1)).trans_eq ?_
  rw [zeroOneLoss_def, measureReal_def, biasDist_apply η (measurableSet_ne_pred measurable_const),
    Set.indicator_of_notMem (by simp), Set.indicator_of_mem (by norm_num), zero_add,
    ENNReal.toReal_ofReal (by linarith)]

private lemma zeroOneLoss_biasDist_of_neg_one {η : ℝ} (hη0 : 0 ≤ η)
    {g : Ω[Fin 2] → ℝ} (hg : g biasX0 = -1) : zeroOneLoss (biasDist η) g = 1 / 2 + η := by
  rw [zeroOneLoss_def, measureReal_def,
    biasDist_apply η (measurableSet_ne_pred Measurable.of_discrete),
    Set.indicator_of_mem (by simp [hg]; norm_num),
    Set.indicator_of_notMem (by simp [hg]), add_zero, ENNReal.toReal_ofReal (by linarith)]

private lemma choose_pred_ge {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) / ((m + 1 : ℝ) * (2 * m + 1 : ℝ))) ≤
      ((2 * m).choose (m - 1) : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) := by
  have hsum : ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j = 4 ^ m := by
    rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m]
  have hle_sum : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
    rw [← hsum]
    calc ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j
        ≤ ∑ _j ∈ Finset.range (2 * m + 1), (2 * m).choose m := Finset.sum_le_sum fun j _ ↦ by
          simpa [Nat.mul_div_right m zero_lt_two] using Nat.choose_le_middle j (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsucc : (2 * m).choose m * m = (2 * m).choose (m - 1) * (m + 1) := by
    have hs := Nat.choose_succ_right_eq (2 * m) (m - 1)
    rwa [Nat.sub_add_cancel hm, show 2 * m - (m - 1) = m + 1 by omega] at hs
  have h4_r : (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by exact_mod_cast hle_sum
  have hsucc_r : ((2 * m).choose m : ℝ) * m = ((2 * m).choose (m - 1) : ℝ) * (m + 1) := by
    exact_mod_cast hsucc
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (m : ℝ) * (4 : ℝ) ^ m
      ≤ (m : ℝ) * ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) :=
        mul_le_mul_of_nonneg_left h4_r (Nat.cast_nonneg m)
    _ = (((2 * m).choose m : ℝ) * m) * (2 * (m : ℝ) + 1) := by ring
    _ = ((2 * m).choose (m - 1) : ℝ) * ((m + 1 : ℝ) * (2 * m + 1 : ℝ)) := by rw [hsucc_r]; ring

private lemma one_sub_ge_exp_neg_div {x : ℝ} (hx1 : x < 1) :
    Real.exp (-x / (1 - x)) ≤ 1 - x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hexp := Real.add_one_le_exp (x / (1 - x))
  rw [show x / (1 - x) + 1 = (1 - x)⁻¹ by field_simp [h1x.ne']; ring] at hexp
  have hinv := inv_anti₀ (inv_pos.mpr h1x) hexp
  rwa [inv_inv, ← Real.exp_neg, ← neg_div] at hinv

private lemma delta_event_prob_gt {K : ℝ} (hK : 100 ≤ K) {m : ℕ} (hm2 : 2 ≤ m)
    (hceil : (72 * K) ^ 2 ≤ ((2 * m : ℕ) : ℝ)) :
    let n : ℕ := 2 * m
    let x : ℝ := (9 / 5 : ℝ) * K * Real.log (n : ℝ) / n
    let η : ℝ := √x / 2
    let δ : ℝ := Real.exp (-K * Real.log (n : ℝ))
    0 < x ∧ x ≤ 1 / 20 ∧ 0 < η ∧ η ≤ 1 / 4 ∧ 0 < δ ∧
      let E : Set (Fin n → Ω[Fin 2] × ℝ) :=
        {S | (∀ i : Fin n, S i = (biasX0, (1 : ℝ)) ∨ S i = (biasX0, (-1 : ℝ))) ∧
          (Finset.univ.filter fun i : Fin n ↦ (S i).2 = 1).card = m - 1}
      MeasurableSet E ∧ δ < (Measure.pi fun _ : Fin n ↦ biasDist η).real E := by
  intro n x η δ
  have hm_pos : 1 ≤ m := by omega
  have hn_pos : 0 < n := by omega
  have hn_r_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsqrt_ge : 72 * K ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le hceil
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_n_le : Real.log (n : ℝ) ≤ 2 * √(n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_r_pos)
    have h2 : Real.log (n : ℝ) = 2 * Real.log √(n : ℝ) := by
      rw [show (2 : ℝ) * Real.log √(n : ℝ) = ((2 : ℕ) : ℝ) * Real.log √(n : ℝ) by norm_num,
        ← Real.log_pow, Real.sq_sqrt hn_r_pos.le]
    linarith
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 20 := by
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_r_pos).ne'
    calc x ≤ (9 / 5 : ℝ) * K * (2 * √(n : ℝ)) / n :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_n_le (by positivity)) hn_r_pos.le
      _ = (18 / 5 : ℝ) * K * √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by
          rw [Real.mul_self_sqrt hn_r_pos.le]; ring
      _ = (18 / 5 : ℝ) * K / √(n : ℝ) := by field_simp [hsqrt_ne]
      _ ≤ (18 / 5 : ℝ) * K / (72 * K) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
      _ = 1 / 20 := by field_simp [(by linarith : K ≠ 0)]; norm_num
  have hη_pos : 0 < η := div_pos (Real.sqrt_pos.mpr hx_pos) zero_lt_two
  have hη_le : η ≤ 1 / 4 := by
    have h1 := Real.sqrt_le_sqrt hx_le
    have h2 : √(1 / 20 : ℝ) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    dsimp [η]; linarith
  have h4η2 : 4 * η ^ 2 = x := by dsimp [η]; rw [div_pow, Real.sq_sqrt hx_pos.le]; ring
  have hδ_pos : 0 < δ := Real.exp_pos _
  refine ⟨hx_pos, hx_le, hη_pos, hη_le, hδ_pos, ?_⟩
  intro E
  have hprobD : IsProbabilityMeasure (biasDist η) :=
    isProbabilityMeasure_biasDist hη_pos.le (by linarith)
  let Pn : Measure (Fin n → Ω[Fin 2] × ℝ) := Measure.pi fun _ : Fin n ↦ biasDist η
  let R : Finset (Fin n) → Set (Fin n → Ω[Fin 2] × ℝ) := fun A ↦
    Set.pi Set.univ fun i : Fin n ↦
      if i ∈ A then {(biasX0, (1 : ℝ))} else {(biasX0, (-1 : ℝ))}
  have hE_eq : E = ⋃ A ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)), R A := by
    ext S
    simp only [E, R, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hS_supp, hcard⟩
      refine ⟨Finset.univ.filter fun i : Fin n ↦ (S i).2 = 1, hcard, fun i ↦ ?_⟩
      by_cases hi : (S i).2 = 1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_true,
          Set.mem_singleton_iff]
        exact (hS_supp i).elim id fun h ↦ by exfalso; rw [h] at hi; norm_num at hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_false,
          Set.mem_singleton_iff]
        exact (hS_supp i).elim (fun h ↦ by exfalso; apply hi; rw [h]) id
    · rintro ⟨A, hA_card, hS_R⟩
      refine ⟨fun i ↦ by
        by_cases hi : i ∈ A <;> [left; right] <;>
          simpa [hi, Set.mem_singleton_iff] using hS_R i, ?_⟩
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ (S i).2 = 1) = A := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi_mem := hS_R i
        by_cases hi : i ∈ A
        · simp only [hi, ite_true, Set.mem_singleton_iff] at hi_mem; simp [hi, hi_mem]
        · simp only [hi, ite_false, Set.mem_singleton_iff] at hi_mem
          simp only [hi, iff_false, hi_mem]; norm_num
      rw [hfilt, hA_card]
  have hR_meas : ∀ A ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
      MeasurableSet (R A) := fun A _ ↦ MeasurableSet.univ_pi fun i ↦ by
    split_ifs <;> exact measurableSet_singleton _
  have hR_disj : (↑(Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n))) :
      Set (Finset (Fin n))).PairwiseDisjoint R := fun A _ B _ hAB ↦ by
    dsimp [Function.onFun]; rw [Set.disjoint_left]; intro S hSA hSB; apply hAB; ext i
    have ha := hSA i (Set.mem_univ i); have hb := hSB i (Set.mem_univ i)
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;>
      simp only [hiA, hiB, ite_true, ite_false, Set.mem_singleton_iff] at ha hb
    · simp [hiA, hiB]
    · exfalso; rw [ha] at hb; norm_num at hb
    · exfalso; rw [ha] at hb; norm_num at hb
    · simp [hiA, hiB]
  have hD_pos1 : biasDist η {(biasX0, (1 : ℝ))} = ENNReal.ofReal (1 / 2 + η) := by
    rw [biasDist_apply η (measurableSet_singleton _),
      Set.indicator_of_mem rfl, Set.indicator_of_notMem (by simp; norm_num), add_zero]
  have hD_neg1 : biasDist η {(biasX0, (-1 : ℝ))} = ENNReal.ofReal (1 / 2 - η) := by
    rw [biasDist_apply η (measurableSet_singleton _),
      Set.indicator_of_notMem (by simp; norm_num), Set.indicator_of_mem rfl, zero_add]
  have hR_prob : ∀ A ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
      Pn (R A) = ENNReal.ofReal (1 / 2 + η) ^ (m - 1) * ENNReal.ofReal (1 / 2 - η) ^ (m + 1) := by
    intro A hA
    have hA_card : A.card = m - 1 := (Finset.mem_powersetCard.mp hA).2
    have hAc_card : (Finset.univ \ A).card = m + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
        Fintype.card_fin, hA_card]; omega
    dsimp [Pn, R]; rw [Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n ↦ i ∈ A)]
    congr 1
    · rw [show Finset.univ.filter (fun i : Fin n ↦ i ∈ A) = A by ext i; simp]
      rw [Finset.prod_congr rfl (fun i hi ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hD_pos1]), Finset.prod_const, hA_card]
    · rw [show Finset.univ.filter (fun i : Fin n ↦ i ∉ A) = Finset.univ \ A by ext i; simp]
      rw [Finset.prod_congr rfl (fun i hi ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hi).2, hD_neg1]),
        Finset.prod_const, hAc_card]
  have hE_meas : MeasurableSet E := by rw [hE_eq]; exact Finset.measurableSet_biUnion _ hR_meas
  refine ⟨hE_meas, ?_⟩
  have hE_real : Pn.real E =
      ((2 * m).choose (m - 1) : ℝ) * (1 / 2 + η) ^ (m - 1) * (1 / 2 - η) ^ (m + 1) := by
    have hnn : 0 ≤ ((2 * m).choose (m - 1) : ℝ) *
        ((1 / 2 + η) ^ (m - 1) * (1 / 2 - η) ^ (m + 1)) :=
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    rw [measureReal_def, hE_eq, measure_biUnion_finset hR_disj hR_meas,
      Finset.sum_congr rfl hR_prob, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.toReal_ofReal hnn]
    change ((2 * m).choose (m - 1) : ℝ) * ((1 / 2 + η) ^ (m - 1) * (1 / 2 - η) ^ (m + 1)) = _
    ring
  have hprod_eq : (1 / 2 + η) ^ (m - 1) * (1 / 2 - η) ^ (m + 1) =
      (4 : ℝ) ^ (-(m : ℤ)) * (4 * (1 / 2 - η) ^ 2) * (1 - x) ^ (m - 1) := by
    have hm1 : m + 1 = (m - 1) + 2 := by omega
    have hdiff : (1 / 2 + η) * (1 / 2 - η) = (4 : ℝ)⁻¹ * (1 - x) := by rw [← h4η2]; ring
    have hzpow : (4 : ℝ) ^ (-(m : ℤ)) * 4 = ((4 : ℝ)⁻¹) ^ (m - 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]; ring
    rw [hm1, pow_add, ← mul_assoc, ← mul_pow, hdiff, mul_pow, ← hzpow]; ring
  have hexp_pow : Real.exp (-(19 / 20 : ℝ) * K * Real.log (n : ℝ)) ≤ (1 - x) ^ (m - 1) := by
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp_neg_div (by linarith : x < 1))
      (m - 1)
    rw [← Real.exp_nat_mul] at h2
    refine le_trans (Real.exp_le_exp.mpr ?_) h2
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
    have hdiv_le : x / (1 - x) ≤ (20 / 19 : ℝ) * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hmx : (m : ℝ) * x = (9 / 10 : ℝ) * K * Real.log (n : ℝ) := by
      have hn_r : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (rfl : n = 2 * m)
      dsimp [x]; rw [hn_r]; field_simp [(by positivity : (m : ℝ) ≠ 0)]; ring
    have hbd : ((m - 1 : ℕ) : ℝ) * (x / (1 - x)) ≤ (19 / 20 : ℝ) * K * Real.log (n : ℝ) :=
      calc ((m - 1 : ℕ) : ℝ) * (x / (1 - x))
          ≤ (m : ℝ) * ((20 / 19 : ℝ) * x) :=
            mul_le_mul hm1_le hdiv_le (div_nonneg hx_pos.le (by linarith)) (Nat.cast_nonneg m)
        _ = (18 / 19 : ℝ) * K * Real.log (n : ℝ) := by
            rw [show (m : ℝ) * ((20 / 19 : ℝ) * x) = (20 / 19 : ℝ) * ((m : ℝ) * x) by ring, hmx]
            ring
        _ ≤ (19 / 20 : ℝ) * K * Real.log (n : ℝ) := by
            have := mul_pos (by linarith : 0 < K) hlog_n_pos; linarith
    rw [neg_div, mul_neg]; linarith
  have hE_lb : ((m : ℝ) / (4 * (m + 1 : ℝ) * (2 * m + 1 : ℝ))) *
      Real.exp (-(19 / 20 : ℝ) * K * Real.log (n : ℝ)) ≤ Pn.real E := by
    rw [hE_real, mul_assoc _ ((1 / 2 + η) ^ (m - 1)), hprod_eq]
    have hrew : ((m : ℝ) / (4 * (m + 1 : ℝ) * (2 * m + 1 : ℝ))) *
          Real.exp (-(19 / 20 : ℝ) * K * Real.log (n : ℝ)) =
        ((m : ℝ) / ((m + 1 : ℝ) * (2 * m + 1 : ℝ))) * (1 / 4 : ℝ) *
          Real.exp (-(19 / 20 : ℝ) * K * Real.log (n : ℝ)) := by
      have : (m + 1 : ℝ) ≠ 0 := by positivity
      have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hrew]
    calc ((m : ℝ) / ((m + 1 : ℝ) * (2 * m + 1 : ℝ))) * (1 / 4 : ℝ) *
          Real.exp (-(19 / 20 : ℝ) * K * Real.log (n : ℝ))
        ≤ (((2 * m).choose (m - 1) : ℝ) * (4 : ℝ) ^ (-(m : ℤ))) * (4 * (1 / 2 - η) ^ 2) *
            (1 - x) ^ (m - 1) :=
          mul_le_mul
            (mul_le_mul (choose_pred_ge hm_pos) (by nlinarith) (by norm_num) (by positivity))
            hexp_pow (Real.exp_pos _).le (by positivity)
      _ = ((2 * m).choose (m - 1) : ℝ) *
            ((4 : ℝ) ^ (-(m : ℤ)) * (4 * (1 / 2 - η) ^ 2) * (1 - x) ^ (m - 1)) := by ring
  have hratio : 1 < ((m : ℝ) / (4 * (m + 1 : ℝ) * (2 * m + 1 : ℝ))) *
      Real.exp ((1 / 20 : ℝ) * K * Real.log (n : ℝ)) := by
    have hexp5 : (n : ℝ) ^ 5 ≤ Real.exp ((1 / 20 : ℝ) * K * Real.log (n : ℝ)) := by
      rw [← Real.exp_log (pow_pos hn_r_pos 5), Real.log_pow]; push_cast
      exact Real.exp_le_exp.mpr (by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ (1 / 20) * K)
          hlog_n_pos.le)
    have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (rfl : n = 2 * m)
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hm4 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
      have : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hpoly : 4 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) < (m : ℝ) * (n : ℝ) ^ 5 := by
      rw [hn_eq]
      have h1 : 4 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤ 24 * (m : ℝ) ^ 2 := by nlinarith
      have hm2_pos : 0 < (m : ℝ) ^ 2 := by positivity
      have h2 : 24 * (m : ℝ) ^ 2 < 32 * (m : ℝ) ^ 6 := by nlinarith
      nlinarith [show (m : ℝ) * (2 * (m : ℝ)) ^ 5 = 32 * (m : ℝ) ^ 6 by ring]
    have hdiv1 : 1 < ((m : ℝ) / (4 * (m + 1 : ℝ) * (2 * m + 1 : ℝ))) * (n : ℝ) ^ 5 := by
      rw [div_mul_eq_mul_div, one_lt_div (by positivity)]; exact hpoly
    exact hdiv1.trans_le (mul_le_mul_of_nonneg_left hexp5 (by positivity))
  have hsplit : Real.exp (-(19 / 20 : ℝ) * K * Real.log (n : ℝ)) =
      δ * Real.exp ((1 / 20 : ℝ) * K * Real.log (n : ℝ)) := by
    dsimp [δ]; rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc, mul_comm _ δ, mul_assoc] at hE_lb
  exact (lt_mul_of_one_lt_right hδ_pos hratio).trans_le hE_lb

private lemma delta_rhs_lt {C K : ℝ} {n : ℕ} (hC_nn : 0 ≤ C) (hK_pos : 0 < K)
    (hK_C : 10 * C ^ 2 < K) (hn_cond : 2 + Real.log 2 < (n : ℝ)) :
    let x := (9 / 5 : ℝ) * K * Real.log (n : ℝ) / n
    let δ := Real.exp (-K * Real.log (n : ℝ))
    C * √((2 + Real.log 2) / n * Real.log (n / (2 + Real.log 2))) +
      √(Real.log (1 / δ) / (2 * n)) < √x := by
  intro x δ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by
    have h1 := Real.log_lt_log zero_lt_two
      (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
    rwa [Real.log_exp] at h1
  have hn_r_pos : (0 : ℝ) < n := by linarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_div_le : Real.log ((n : ℝ) / (2 + Real.log 2)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (div_pos hn_r_pos (by linarith)) (div_le_self hn_r_pos.le (by linarith))
  have hlog_div_nn : 0 ≤ Real.log ((n : ℝ) / (2 + Real.log 2)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have ht1 : C * √((2 + Real.log 2) / n * Real.log (n / (2 + Real.log 2))) ≤
      √((3 / 10 : ℝ) * K * Real.log (n : ℝ) / n) := by
    have harg : (2 + Real.log 2) / n * Real.log (n / (2 + Real.log 2)) ≤ 3 * Real.log (n : ℝ) / n :=
      calc (2 + Real.log 2) / n * Real.log (n / (2 + Real.log 2))
          ≤ (3 / n) * Real.log (n : ℝ) :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith) hn_r_pos.le) hlog_div_le
              hlog_div_nn (by positivity)
        _ = 3 * Real.log (n : ℝ) / n := by ring
    calc C * √((2 + Real.log 2) / n * Real.log (n / (2 + Real.log 2)))
        ≤ C * √(3 * Real.log (n : ℝ) / n) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) hC_nn
      _ = √(C ^ 2) * √(3 * Real.log (n : ℝ) / n) := by rw [Real.sqrt_sq hC_nn]
      _ = √(C ^ 2 * (3 * Real.log (n : ℝ) / n)) := (Real.sqrt_mul (sq_nonneg C) _).symm
      _ ≤ √((3 / 10 : ℝ) * K * Real.log (n : ℝ) / n) := by
          refine Real.sqrt_le_sqrt ?_
          have h3C : 3 * C ^ 2 ≤ (3 / 10 : ℝ) * K := by linarith
          calc C ^ 2 * (3 * Real.log (n : ℝ) / n)
              = (3 * C ^ 2) * (Real.log (n : ℝ) / n) := by ring
            _ ≤ ((3 / 10 : ℝ) * K) * (Real.log (n : ℝ) / n) :=
                mul_le_mul_of_nonneg_right h3C (div_nonneg hlog_n_pos.le hn_r_pos.le)
            _ = (3 / 10 : ℝ) * K * Real.log (n : ℝ) / n := by ring
  have ht2 : √(Real.log (1 / δ) / (2 * n)) = √((1 / 2 : ℝ) * K * Real.log (n : ℝ) / n) := by
    dsimp [δ]; rw [one_div, Real.log_inv, Real.log_exp]; congr 1; ring
  let S0 : ℝ := K * Real.log (n : ℝ) / n
  have ht1' : √((3 / 10 : ℝ) * K * Real.log (n : ℝ) / n) = √(3 / 10 : ℝ) * √S0 := by
    rw [show (3 / 10 : ℝ) * K * Real.log (n : ℝ) / n = (3 / 10 : ℝ) * S0 by dsimp [S0]; ring,
      Real.sqrt_mul (by norm_num)]
  have ht2' : √((1 / 2 : ℝ) * K * Real.log (n : ℝ) / n) = √(1 / 2 : ℝ) * √S0 := by
    rw [show (1 / 2 : ℝ) * K * Real.log (n : ℝ) / n = (1 / 2 : ℝ) * S0 by dsimp [S0]; ring,
      Real.sqrt_mul (by norm_num)]
  have hx' : √x = √(9 / 5 : ℝ) * √S0 := by
    rw [show x = (9 / 5 : ℝ) * S0 by dsimp [x, S0]; ring, Real.sqrt_mul (by norm_num)]
  have hconst_lt : √(3 / 10 : ℝ) + √(1 / 2 : ℝ) < √(9 / 5 : ℝ) := by
    have hsq_lt : (√(3 / 10 : ℝ) + √(1 / 2 : ℝ)) ^ 2 < 9 / 5 := by
      rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc,
        ← Real.sqrt_mul (by norm_num)]
      have h15 : √((3 / 10 : ℝ) * (1 / 2)) < 2 / 5 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √(3 / 10 : ℝ) + √(1 / 2 : ℝ))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hmul_lt := mul_lt_mul_of_pos_right hconst_lt (Real.sqrt_pos.mpr (by positivity : 0 < S0))
  linarith

/-- Counterexample showing that the literal confidence term `√(log(1/δ)/(2n))` in Theorem 1
(with constant `1` instead of `√2` or `2`) fails under agnostic label noise. -/
theorem kJunta_vc_delta_literal_false :
    ¬ (∃ C : ℝ, 0 ≤ C ∧ ∀ {d k : ℕ}, 1 ≤ k → k < d →
      ∀ (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
      ∀ {n : ℕ}, 2 ^ k + k * Real.log d < n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ (gSel : (Fin n → Ω[Fin d] × ℝ) → Ω[Fin d] → ℝ), (∀ S, IsAlgL2Output k S (gSel S)) →
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {S | zeroOneLoss D (gSel S) ≤ kJuntaOpt D k +
        C * √(((2 : ℝ) ^ k + k * Real.log d) / n *
          Real.log (n / ((2 : ℝ) ^ k + k * Real.log d))) + √(Real.log (1 / δ) / (2 * n))}) := by
  rintro ⟨C, hC_nn, hbound⟩
  let K : ℝ := max 100 (10 * (C + 2) ^ 2)
  have hK_100 : 100 ≤ K := le_max_left _ _
  have hK_C : 10 * C ^ 2 < K :=
    (by nlinarith : 10 * C ^ 2 < 10 * (C + 2) ^ 2).trans_le (le_max_right _ _)
  let m : ℕ := max 2 (Nat.ceil ((72 * K) ^ 2))
  let n : ℕ := 2 * m
  have hm_ge2 : 2 ≤ m := le_max_left _ _
  have hm_pos : 1 ≤ m := by omega
  have hn_ge4 : 4 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hn_r_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hceil : (72 * K) ^ 2 ≤ ((2 * m : ℕ) : ℝ) := by
    have h1 : (72 * K) ^ 2 ≤ (Nat.ceil ((72 * K) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((72 * K) ^ 2) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have h3 : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m)
    linarith
  obtain ⟨hx_pos, hx_le, hη_pos, hη_le, hδ_pos, hE_meas, hE_gt_delta⟩ :=
    delta_event_prob_gt hK_100 hm_ge2 hceil
  let x : ℝ := (9 / 5 : ℝ) * K * Real.log (n : ℝ) / n
  let η : ℝ := √x / 2
  let δ : ℝ := Real.exp (-K * Real.log (n : ℝ))
  have hη_le' : η ≤ 1 / 4 := hη_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_ge_log4 : Real.log 4 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn_ge4)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp [δ]; rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hn_cond : (2 : ℝ) ^ (1 : ℕ) + (1 : ℕ) * Real.log (2 : ℕ) < n := by
    push_cast; norm_num
    have hlog2_lt : Real.log 2 < 1 := by
      have h1 := Real.log_lt_log zero_lt_two
        (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
      rwa [Real.log_exp] at h1
    have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
    linarith
  let D := biasDist η
  have hprobD : IsProbabilityMeasure D := isProbabilityMeasure_biasDist hη_pos.le (by linarith)
  let gSel : (Fin n → Ω[Fin 2] × ℝ) → Ω[Fin 2] → ℝ := fun S ↦ algL2Output (by omega : 1 ≤ 2) S
  have hspec := hbound (d := 2) (k := 1) le_rfl (by omega) D (isBoolLabel_biasDist η) hn_cond
    hδ_pos hδ_le gSel (fun S ↦ isAlgL2Output_algL2Output (by omega : 1 ≤ 2) S)
  let Pn : Measure (Fin n → Ω[Fin 2] × ℝ) := Measure.pi fun _ : Fin n ↦ D
  let E : Set (Fin n → Ω[Fin 2] × ℝ) :=
    {S | (∀ i : Fin n, S i = (biasX0, (1 : ℝ)) ∨ S i = (biasX0, (-1 : ℝ))) ∧
      (Finset.univ.filter fun i : Fin n ↦ (S i).2 = 1).card = m - 1}
  have hE_fail : ∀ S ∈ E, ¬ (zeroOneLoss D (gSel S) ≤ kJuntaOpt D 1 +
      C * √(((2 : ℝ) ^ (1 : ℕ) + (1 : ℕ) * Real.log (2 : ℕ)) / n *
        Real.log (n / ((2 : ℝ) ^ (1 : ℕ) + (1 : ℕ) * Real.log (2 : ℕ)))) +
      √(Real.log (1 / δ) / (2 * n))) := by
    intro S ⟨hS_supp, hcard⟩
    have hS_fst : ∀ i : Fin n, (S i).1 = biasX0 := fun i ↦
      (hS_supp i).elim (fun h ↦ congrArg Prod.fst h) (fun h ↦ congrArg Prod.fst h)
    let AP := Finset.univ.filter fun i : Fin n ↦ (S i).2 = 1
    let AN := Finset.univ.filter fun i : Fin n ↦ (S i).2 = -1
    have hpart : AP ∪ AN = Finset.univ ∧ Disjoint AP AN := by
      refine ⟨Finset.ext fun i ↦ ?_, Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_⟩
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, AP, AN]
        exact (hS_supp i).elim (fun h ↦ Or.inl (congrArg Prod.snd h))
          (fun h ↦ Or.inr (congrArg Prod.snd h))
      · linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hAN_card : AN.card = m + 1 := by
      have hsum_c : AP.card + AN.card = 2 * m := by
        rw [← Finset.card_union_of_disjoint hpart.2, hpart.1, Finset.card_univ, Fintype.card_fin]
      change AP.card = m - 1 at hcard; omega
    have hsum_y : ∑ i : Fin n, (S i).2 = (-2 : ℝ) := by
      rw [← hpart.1, Finset.sum_union hpart.2]
      have hP : ∑ i ∈ AP, (S i).2 = (AP.card : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      have hN : ∑ i ∈ AN, (S i).2 = -(AN.card : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          nsmul_eq_mul, mul_neg_one]
      rw [hP, hN, hcard, hAN_card, Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; ring
    obtain ⟨pChoice, J, hJ_card, hpChoice, _, hg_eq⟩ :=
      isAlgL2Output_iff.mp (isAlgL2Output_algL2Output (by omega : 1 ≤ 2) S)
    have heval_eq : MvPolynomial.eval (boolToReal biasX0) (pChoice J) = fiberMean J S biasX0 := by
      have he := empSqMinimizerOnJ_eq_fiberMean_on_sample hn_pos hJ_card.le
        (hpChoice J hJ_card) ⟨0, hn_pos⟩
      rwa [hS_fst ⟨0, hn_pos⟩] at he
    have hfib_neg : fiberMean J S biasX0 < 0 := by
      rw [fiberMean_apply]
      have hreq : ∀ i : Fin n, restrictJ J (S i).1 = restrictJ J biasX0 := fun i ↦ by rw [hS_fst i]
      simp_rw [hreq, ite_true, hsum_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact div_neg_of_neg_of_pos (by norm_num) hn_r_pos
    have hg_x0 : gSel S biasX0 = -1 := by
      dsimp only [gSel]; rw [hg_eq]; dsimp only; rw [heval_eq]; exact signPred_of_neg hfib_neg
    have hloss_val := zeroOneLoss_biasDist_of_neg_one hη_pos.le hg_x0
    have hopt_val := kJuntaOpt_biasDist_le (by linarith [hη_le'] : η ≤ 1 / 2)
    have hrhs := delta_rhs_lt hC_nn (by linarith) hK_C
      (by rwa [show (2 : ℝ) ^ (1 : ℕ) + (1 : ℕ) * Real.log (2 : ℕ) = 2 + Real.log 2 by
        norm_num] at hn_cond)
    rw [show (2 : ℝ) ^ (1 : ℕ) + (1 : ℕ) * Real.log (2 : ℕ) = 2 + Real.log 2 by norm_num]
    have h2eta : 2 * η = √x := by dsimp [η]; ring
    linarith
  have hle_compl : Pn.real {S : Fin n → Ω[Fin 2] × ℝ | zeroOneLoss D (gSel S) ≤ kJuntaOpt D 1 +
      C * √(((2 : ℝ) ^ (1 : ℕ) + (1 : ℕ) * Real.log (2 : ℕ)) / n *
        Real.log (n / ((2 : ℝ) ^ (1 : ℕ) + (1 : ℕ) * Real.log (2 : ℕ)))) +
      √(Real.log (1 / δ) / (2 * n))} ≤ 1 - Pn.real E := by
    calc Pn.real _ ≤ Pn.real Eᶜ := measureReal_mono fun S hS hSE ↦ hE_fail S hSE hS
      _ = 1 - Pn.real E := by rw [measureReal_compl hE_meas, probReal_univ]
  linarith

end ConfidenceCounterexample

end Papers.arxiv_2303_04859
