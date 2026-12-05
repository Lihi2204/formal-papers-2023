module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.HilbertOperators

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Sharp Weighted Bound for the $m$-Linear Hardy–Littlewood–Pólya Operator on $\mathbb{H}^n$

Formalization of Section 4 Theorem 4 of
`main.tex` (lines 392–497), proved completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cell partition & sharp constant evaluation**: `hlpSharpConst_eq`, `hlpSharpConst_two`
   (`main.tex:455`), and `integrable_hlpIntegrand_iff` (characterizing `\mathcal{B}^h_m < ∞`).
2. **Sharp weighted-space operator norm**:
   `integrable_hlpKernel_extremal`, `aestronglyMeasurable_heisenbergHardyLittlewoodPolyaOp`,
   `heisenbergHardyLittlewoodPolyaOp_norm_le`, `heisenbergHardyLittlewoodPolyaOp_sharp_bound`, and
   `heisenbergHardyLittlewoodPolyaOp_sharp_bound_of_integrable`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal

public section

section HLPComputation

private theorem le_finset_fold_max_init {ι : Type*} (s : Finset ι) (a : ℝ) (b : ι → ℝ) :
    a ≤ Finset.fold max a b s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.fold_insert hi]; exact ih.trans (le_max_right _ _)

private theorem le_finset_fold_max_mem {ι : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (a : ℝ) (b : ι → ℝ) : b i ≤ Finset.fold max a b s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | @insert j s hj ih =>
    rw [Finset.fold_insert hj]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact (ih his).trans (le_max_right _ _)

private theorem finset_fold_max_le {ι : Type*} (s : Finset ι) {a c : ℝ} {b : ι → ℝ}
    (ha : a ≤ c) (hb : ∀ i ∈ s, b i ≤ c) : Finset.fold max a b s ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.fold_insert hi]
    exact max_le (hb i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))

private theorem continuous_koranyiNorm_hlp {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
    ext η; rw [HeisenbergGroupN.dist_one_right]
  rw [heq]; exact continuous_id.dist continuous_const

private theorem continuous_finset_fold_max {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {a : α → ℝ} (ha : Continuous a) {b : ι → α → ℝ}
    (hb : ∀ i ∈ s, Continuous (b i)) :
    Continuous (fun x : α ↦ Finset.fold max (a x) (fun i ↦ b i x) s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have h1 : (fun x : α ↦ Finset.fold max (a x) (fun j ↦ b j x) (insert i s)) =
        fun x ↦ max (b i x) (Finset.fold max (a x) (fun j ↦ b j x) s) :=
      funext fun x ↦ Finset.fold_insert hi
    rw [h1]; exact (hb i (Finset.mem_insert_self i s)).max
      (ih fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))

private instance instSigmaFiniteVolumeHeisenbergHLP (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

private noncomputable def hlpIntegrand (n m : ℕ) (α : Fin m → ℝ)
    (y : Fin m → HeisenbergGroupN n) : ℝ :=
  (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) /
    (Finset.fold max (1 : ℝ)
      (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m

private theorem hlpIntegrand_nonneg (n m : ℕ) (α : Fin m → ℝ)
    (y : Fin m → HeisenbergGroupN n) : 0 ≤ hlpIntegrand n m α y :=
  div_nonneg (Finset.prod_nonneg fun _ _ ↦
    Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
    (pow_nonneg (zero_le_one.trans (le_finset_fold_max_init Finset.univ _ _)) m)

private theorem measurable_hlpIntegrand (n m : ℕ) (α : Fin m → ℝ) :
    Measurable (hlpIntegrand n m α) :=
  (Finset.measurable_prod Finset.univ fun i _ ↦
    (continuous_koranyiNorm_hlp.comp
      (continuous_apply (i : Fin m))).measurable.pow_const (-α i)).div
    ((continuous_finset_fold_max Finset.univ continuous_const fun i _ ↦
      (continuous_koranyiNorm_hlp.comp (continuous_apply (i : Fin m))).rpow_const
        (fun _ ↦ Or.inr (homDim_pos n).le)).pow m).measurable

private def hlpCellZero (n m : ℕ) : Set (Fin m → HeisenbergGroupN n) :=
  { y | ∀ k : Fin m, HeisenbergGroupN.koranyiNorm (y k) ≤ 1 }

private def hlpCellIdx (n m : ℕ) (j : Fin m) : Set (Fin m → HeisenbergGroupN n) :=
  { y | 1 < HeisenbergGroupN.koranyiNorm (y j) ∧
      (∀ k : Fin m, k < j →
        HeisenbergGroupN.koranyiNorm (y k) < HeisenbergGroupN.koranyiNorm (y j)) ∧
      (∀ k : Fin m, j ≤ k →
        HeisenbergGroupN.koranyiNorm (y k) ≤ HeisenbergGroupN.koranyiNorm (y j)) }

private theorem measurableSet_hlpCellZero (n m : ℕ) : MeasurableSet (hlpCellZero n m) := by
  have heq : hlpCellZero n m = ⋂ k : Fin m, { y | HeisenbergGroupN.koranyiNorm (y k) ≤ 1 } := by
    ext y; simp [hlpCellZero]
  rw [heq]; exact MeasurableSet.iInter fun k ↦
    (isClosed_le (continuous_koranyiNorm_hlp.comp (continuous_apply (k : Fin m)))
      continuous_const).measurableSet

private theorem measurableSet_hlpCellIdx (n m : ℕ) (j : Fin m) :
    MeasurableSet (hlpCellIdx n m j) := by
  have heq : hlpCellIdx n m j =
      { y | 1 < HeisenbergGroupN.koranyiNorm (y j) } ∩
      ((⋂ k : Fin m, { y | k < j →
          HeisenbergGroupN.koranyiNorm (y k) < HeisenbergGroupN.koranyiNorm (y j) }) ∩
       (⋂ k : Fin m, { y | j ≤ k →
          HeisenbergGroupN.koranyiNorm (y k) ≤ HeisenbergGroupN.koranyiNorm (y j) })) := by
    ext y; simp [hlpCellIdx]
  rw [heq]
  refine (isOpen_lt continuous_const
    (continuous_koranyiNorm_hlp.comp (continuous_apply j))).measurableSet.inter
    ((MeasurableSet.iInter fun k ↦ ?_).inter (MeasurableSet.iInter fun k ↦ ?_))
  · by_cases hkj : k < j
    · simp only [hkj, true_implies]
      exact (isOpen_lt (continuous_koranyiNorm_hlp.comp (continuous_apply (k : Fin m)))
        (continuous_koranyiNorm_hlp.comp (continuous_apply j))).measurableSet
    · simp [hkj]
  · by_cases hjk : j ≤ k
    · simp only [hjk, true_implies]
      exact (isClosed_le (continuous_koranyiNorm_hlp.comp (continuous_apply (k : Fin m)))
        (continuous_koranyiNorm_hlp.comp (continuous_apply j))).measurableSet
    · simp [hjk]

private theorem hlpCell_partition {n m : ℕ} (hm : 1 ≤ m) :
    hlpCellZero n m ∪ (⋃ j : Fin m, hlpCellIdx n m j) = Set.univ ∧
      (∀ j : Fin m, Disjoint (hlpCellZero n m) (hlpCellIdx n m j)) ∧
      Pairwise (Function.onFun Disjoint (hlpCellIdx n m)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext y; simp only [mem_union, mem_iUnion, mem_univ, iff_true]
    by_cases h0 : ∀ k : Fin m, HeisenbergGroupN.koranyiNorm (y k) ≤ 1
    · exact Or.inl h0
    · right; push Not at h0; obtain ⟨k₀, hk₀⟩ := h0
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
      let M : ℝ := Finset.univ.sup' hne (fun k ↦ HeisenbergGroupN.koranyiNorm (y k))
      let S : Finset (Fin m) :=
        Finset.univ.filter (fun k ↦ HeisenbergGroupN.koranyiNorm (y k) = M)
      have hS_ne : S.Nonempty := by
        obtain ⟨k₁, _, hk₁⟩ :=
          Finset.exists_mem_eq_sup' hne (fun k ↦ HeisenbergGroupN.koranyiNorm (y k))
        exact ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁.symm⟩⟩
      let j : Fin m := S.min' hS_ne
      have hj_eq : HeisenbergGroupN.koranyiNorm (y j) = M :=
        (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
      refine ⟨j, ?_, ?_, ?_⟩
      · rw [hj_eq]
        exact hk₀.trans_le (Finset.le_sup' (fun k ↦ HeisenbergGroupN.koranyiNorm (y k))
          (Finset.mem_univ k₀))
      · intro k hkj; rw [hj_eq]
        exact lt_of_le_of_ne
          (Finset.le_sup' (fun i ↦ HeisenbergGroupN.koranyiNorm (y i)) (Finset.mem_univ k))
          fun heq ↦ not_lt_of_ge (Finset.min'_le S k
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩)) hkj
      · intro k _; rw [hj_eq]
        exact Finset.le_sup' (fun i ↦ HeisenbergGroupN.koranyiNorm (y i)) (Finset.mem_univ k)
  · intro j; rw [Set.disjoint_left]; intro y hy0 hyj; linarith [hy0 j, hyj.1]
  · intro j₁ j₂ hne; dsimp [Function.onFun]; rw [Set.disjoint_left]; intro y hy1 hy2
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · linarith [hy1.2.2 j₂ hlt.le, hy2.2.1 j₁ hlt]
    · exact hne rfl
    · linarith [hy2.2.2 j₁ hgt.le, hy1.2.1 j₂ hgt]

private theorem hlpCellZero_lintegral {n m : ℕ} (hn : 1 ≤ n) {α : Fin m → ℝ}
    (hα_lt : ∀ i : Fin m, α i < homDim n) :
    (∫⁻ y : Fin m → HeisenbergGroupN n in hlpCellZero n m,
      ENNReal.ofReal (hlpIntegrand n m α y)) =
      ENNReal.ofReal (sphereMeasureFormula n ^ m / ∏ j : Fin m, (homDim n - α j)) := by
  have hcell_eq : hlpCellZero n m = Set.univ.pi
      (fun _ : Fin m ↦ {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ 1}) := by
    ext y; simp [hlpCellZero]
  have hfun_eq : EqOn (fun y : Fin m → HeisenbergGroupN n ↦ ENNReal.ofReal (hlpIntegrand n m α y))
      (fun y : Fin m → HeisenbergGroupN n ↦
        ∏ i : Fin m, ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)))
      (hlpCellZero n m) := by
    intro y hy
    have hfold : Finset.fold max (1 : ℝ)
        (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ = 1 :=
      le_antisymm (finset_fold_max_le Finset.univ le_rfl fun i _ ↦
        Real.rpow_le_one (HeisenbergGroupN.koranyiNorm_nonneg (y i)) (hy i) (homDim_pos n).le)
        (le_finset_fold_max_init Finset.univ _ _)
    dsimp only; rw [show hlpIntegrand n m α y =
        ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) by simp [hlpIntegrand, hfold],
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) _]
  rw [setLIntegral_congr_fun (measurableSet_hlpCellZero n m) hfun_eq, hcell_eq,
    lintegral_pi_prod _ (fun _ ↦
      (isClosed_le continuous_koranyiNorm_hlp continuous_const).measurableSet) _
      (fun i ↦ (continuous_koranyiNorm_hlp.measurable.pow_const (-α i)).ennreal_ofReal)]
  simp_rw [lintegral_koranyi_ball_rpow hn (hα_lt _) zero_lt_one, Real.one_rpow, mul_one]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ div_nonneg (sphereMeasureFormula_pos hn).le
    (sub_pos.mpr (hα_lt i)).le, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem hlpCellIdx_lintegral {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) (j : Fin m) :
    (∫⁻ y : Fin m → HeisenbergGroupN n in hlpCellIdx n m j,
      ENNReal.ofReal (hlpIntegrand n m α y)) =
      ENNReal.ofReal (sphereMeasureFormula n ^ m /
        ((∑ i : Fin m, α i) * ∏ i ∈ Finset.univ.erase j, (homDim n - α i))) := by
  rcases m with _ | m'
  · omega
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ HeisenbergGroupN n) j
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ HeisenbergGroupN n) j
  let S_outer : Set (HeisenbergGroupN n) := {η | 1 < HeisenbergGroupN.koranyiNorm η}
  let S_inner : HeisenbergGroupN n → Fin m' → Set (HeisenbergGroupN n) := fun η k ↦
    if j.succAbove k < j then {ζ | HeisenbergGroupN.koranyiNorm ζ < HeisenbergGroupN.koranyiNorm η}
    else {ζ | HeisenbergGroupN.koranyiNorm ζ ≤ HeisenbergGroupN.koranyiNorm η}
  let E_prod : Set (HeisenbergGroupN n × (Fin m' → HeisenbergGroupN n)) :=
    {p | p.1 ∈ S_outer ∧ p.2 ∈ Set.univ.pi (S_inner p.1)}
  let prodG : HeisenbergGroupN n × (Fin m' → HeisenbergGroupN n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (HeisenbergGroupN.koranyiNorm p.1 ^ (-α j - ((m' + 1 : ℕ) : ℝ) * homDim n)) *
      ∏ k : Fin m', ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (p.2 k) ^ (-α (j.succAbove k)))
  have hE_prod_meas : MeasurableSet E_prod := by
    have heq : E_prod = (S_outer ×ˢ (Set.univ : Set (Fin m' → HeisenbergGroupN n))) ∩
        ⋂ k : Fin m',
          {p : HeisenbergGroupN n × (Fin m' → HeisenbergGroupN n) | p.2 k ∈ S_inner p.1 k} := by
      ext p; simp [E_prod]
    rw [heq]
    refine ((isOpen_lt continuous_const continuous_koranyiNorm_hlp).measurableSet.prod
      MeasurableSet.univ).inter (MeasurableSet.iInter fun k ↦ ?_)
    by_cases hkj : j.succAbove k < j
    · simp only [S_inner, hkj, ↓reduceIte, mem_ofPred_eq]
      exact (isOpen_lt
        (continuous_koranyiNorm_hlp.comp ((continuous_apply (k : Fin m')).comp continuous_snd))
        (continuous_koranyiNorm_hlp.comp continuous_fst)).measurableSet
    · simp only [S_inner, hkj, ↓reduceIte, mem_ofPred_eq]
      exact (isClosed_le
        (continuous_koranyiNorm_hlp.comp ((continuous_apply (k : Fin m')).comp continuous_snd))
        (continuous_koranyiNorm_hlp.comp continuous_fst)).measurableSet
  have hpre : e ⁻¹' E_prod = hlpCellIdx n (m' + 1) j := by
    ext y
    simp only [mem_preimage, E_prod, mem_ofPred_eq, S_outer, mem_univ_pi, S_inner, hlpCellIdx,
      e, MeasurableEquiv.piFinSuccAbove_apply]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun i hij ↦ ?_, fun i hji ↦ ?_⟩, fun ⟨hlt, hle⟩ k ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.ne
      have hk := h k; simp only [hij, ↓reduceIte] at hk; exact hk
    · rcases eq_or_lt_of_le hji with rfl | hlt
      · exact le_rfl
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlt.ne'
        have hk := h k; simp only [not_lt.mpr hji, ↓reduceIte] at hk; exact hk
    · split_ifs with hkj
      · exact hlt _ hkj
      · exact hle _ (not_lt.mp hkj)
  have hfun_prod : EqOn
      (fun p : HeisenbergGroupN n × (Fin m' → HeisenbergGroupN n) ↦
        ENNReal.ofReal (hlpIntegrand n (m' + 1) α (e.symm p))) prodG E_prod := by
    rintro ⟨η, z⟩ ⟨hη, hz⟩
    have hy_mem : e.symm (η, z) ∈ hlpCellIdx n (m' + 1) j := by
      rw [← hpre, mem_preimage, e.apply_symm_apply]; exact ⟨hη, hz⟩
    have hy_j : e.symm (η, z) j = η := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hy_succ : ∀ k : Fin m', e.symm (η, z) (j.succAbove k) = z k := fun k ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hη_pos : 0 < HeisenbergGroupN.koranyiNorm η := zero_lt_one.trans hη
    have hfold : Finset.fold max (1 : ℝ)
        (fun i : Fin (m' + 1) ↦ HeisenbergGroupN.koranyiNorm (e.symm (η, z) i) ^ homDim n)
        Finset.univ = HeisenbergGroupN.koranyiNorm η ^ homDim n := by
      refine le_antisymm (finset_fold_max_le Finset.univ
        (Real.one_le_rpow hη.le (homDim_pos n).le) fun i _ ↦ ?_) ?_
      · have hle_i : HeisenbergGroupN.koranyiNorm (e.symm (η, z) i) ≤
            HeisenbergGroupN.koranyiNorm η := by
          rcases lt_or_ge i j with hij | hji
          · have h1 := (hy_mem.2.1 i hij).le; rwa [hy_j] at h1
          · have h1 := hy_mem.2.2 i hji; rwa [hy_j] at h1
        exact Real.rpow_le_rpow (HeisenbergGroupN.koranyiNorm_nonneg _) hle_i (homDim_pos n).le
      · have hle_j := le_finset_fold_max_mem (Finset.mem_univ j) (1 : ℝ)
          (fun i : Fin (m' + 1) ↦ HeisenbergGroupN.koranyiNorm (e.symm (η, z) i) ^ homDim n)
        rwa [hy_j] at hle_j
    have hint_eq : hlpIntegrand n (m' + 1) α (e.symm (η, z)) =
        HeisenbergGroupN.koranyiNorm η ^ (-α j - ((m' + 1 : ℕ) : ℝ) * homDim n) *
          ∏ k : Fin m', HeisenbergGroupN.koranyiNorm (z k) ^ (-α (j.succAbove k)) := by
      dsimp only [hlpIntegrand]; rw [hfold, Fin.prod_univ_succAbove _ j, hy_j]; simp_rw [hy_succ]
      rw [← Real.rpow_natCast (HeisenbergGroupN.koranyiNorm η ^ homDim n) (m' + 1),
        ← Real.rpow_mul hη_pos.le, div_eq_inv_mul, ← Real.rpow_neg hη_pos.le,
        ← mul_assoc, mul_comm (HeisenbergGroupN.koranyiNorm η ^ _), ← Real.rpow_add hη_pos]
      congr 2; ring
    dsimp only [prodG]
    rw [hint_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hη_pos.le _),
      ENNReal.ofReal_prod_of_nonneg fun k _ ↦
        Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (z k)) _]
  have hmeas_int : Measurable prodG :=
    ((continuous_koranyiNorm_hlp.comp continuous_fst).measurable.pow_const _).ennreal_ofReal.mul
      (Finset.measurable_prod Finset.univ fun k _ ↦
        ((continuous_koranyiNorm_hlp.comp
          ((continuous_apply (k : Fin m')).comp continuous_snd)).measurable.pow_const
            _).ennreal_ofReal)
  let g_prod : HeisenbergGroupN n × (Fin m' → HeisenbergGroupN n) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (hlpIntegrand n (m' + 1) α (e.symm p))
  have hpull_eq : (∫⁻ y : Fin (m' + 1) → HeisenbergGroupN n in e ⁻¹' E_prod,
      ENNReal.ofReal (hlpIntegrand n (m' + 1) α y)) =
      ∫⁻ y : Fin (m' + 1) → HeisenbergGroupN n in e ⁻¹' E_prod, g_prod (e y) :=
    setLIntegral_congr_fun (e.measurable hE_prod_meas) fun y _ ↦ by
      dsimp only [g_prod]; rw [e.symm_apply_apply]
  have hpull : (∫⁻ y : Fin (m' + 1) → HeisenbergGroupN n in hlpCellIdx n (m' + 1) j,
      ENNReal.ofReal (hlpIntegrand n (m' + 1) α y)) =
      ∫⁻ p : HeisenbergGroupN n × (Fin m' → HeisenbergGroupN n) in E_prod, prodG p := by
    rw [← hpre, hpull_eq, he.setLIntegral_comp_preimage_emb e.measurableEmbedding g_prod _]
    exact setLIntegral_congr_fun hE_prod_meas hfun_prod
  rw [hpull, Measure.volume_eq_prod, ← lintegral_indicator hE_prod_meas,
    lintegral_prod _ (hmeas_int.indicator hE_prod_meas).aemeasurable]
  let A : ℝ := ∑ i : Fin (m' + 1), α i
  let P_erase : ℝ := ∏ i ∈ Finset.univ.erase j, (homDim n - α i)
  have hA_pos : 0 < A := Finset.sum_pos (fun i _ ↦ hα_pos i) Finset.univ_nonempty
  have hP_pos : 0 < P_erase := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hα_lt i)
  have houter_eq : (fun η : HeisenbergGroupN n ↦ ∫⁻ z : Fin m' → HeisenbergGroupN n,
      E_prod.indicator prodG (η, z)) = fun η : HeisenbergGroupN n ↦
      ENNReal.ofReal (sphereMeasureFormula n ^ m' / P_erase) *
        S_outer.indicator (fun η : HeisenbergGroupN n ↦
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-A - homDim n))) η := by
    funext η; by_cases hη : η ∈ S_outer
    · have hη_pos : 0 < HeisenbergGroupN.koranyiNorm η := zero_lt_one.trans hη
      have hslice_meas : ∀ k : Fin m', MeasurableSet (S_inner η k) := fun k ↦ by
        dsimp only [S_inner]; split_ifs
        · exact (isOpen_lt continuous_koranyiNorm_hlp continuous_const).measurableSet
        · exact (isClosed_le continuous_koranyiNorm_hlp continuous_const).measurableSet
      let sliceFn : (Fin m' → HeisenbergGroupN n) → ℝ≥0∞ := fun z ↦
        ∏ k : Fin m', ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (z k) ^ (-α (j.succAbove k)))
      have hind_eq : (fun z : Fin m' → HeisenbergGroupN n ↦ E_prod.indicator prodG (η, z)) =
          (Set.univ.pi (S_inner η)).indicator (fun z : Fin m' → HeisenbergGroupN n ↦
            ENNReal.ofReal
              (HeisenbergGroupN.koranyiNorm η ^ (-α j - ((m' + 1 : ℕ) : ℝ) * homDim n)) *
              sliceFn z) := by
        funext z; by_cases hz : z ∈ Set.univ.pi (S_inner η)
        · have hp : (η, z) ∈ E_prod := ⟨hη, hz⟩; simp [hp, hz, prodG, sliceFn]
        · have hp : (η, z) ∉ E_prod := fun h ↦ hz h.2; simp [hp, hz]
      rw [indicator_of_mem hη, hind_eq,
        lintegral_indicator (MeasurableSet.univ_pi hslice_meas),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      dsimp only [sliceFn]
      rw [lintegral_pi_prod (S_inner η) hslice_meas _ (fun k ↦
        (continuous_koranyiNorm_hlp.measurable.pow_const (-α (j.succAbove k))).ennreal_ofReal)]
      have hinner_k : ∀ k : Fin m',
          (∫⁻ ζ : HeisenbergGroupN n in S_inner η k,
            ENNReal.ofReal (HeisenbergGroupN.koranyiNorm ζ ^ (-α (j.succAbove k)))) =
            ENNReal.ofReal (sphereMeasureFormula n *
              HeisenbergGroupN.koranyiNorm η ^ (homDim n - α (j.succAbove k)) /
                (homDim n - α (j.succAbove k))) := fun k ↦ by
        dsimp only [S_inner]; split_ifs
        · exact lintegral_koranyi_open_ball_rpow hn (hα_lt (j.succAbove k)) hη_pos
        · exact lintegral_koranyi_ball_rpow hn (hα_lt (j.succAbove k)) hη_pos
      simp_rw [hinner_k]
      rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ div_nonneg
        (mul_nonneg (sphereMeasureFormula_pos hn).le (Real.rpow_nonneg hη_pos.le _))
        (sub_pos.mpr (hα_lt (j.succAbove k))).le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hη_pos.le _),
        ← ENNReal.ofReal_mul
          (div_nonneg (pow_nonneg (sphereMeasureFormula_pos hn).le m') hP_pos.le)]
      congr 1
      have hP_eq : (∏ k : Fin m', (homDim n - α (j.succAbove k))) = P_erase :=
        mul_left_cancel₀ (sub_pos.mpr (hα_lt j)).ne'
          ((Fin.prod_univ_succAbove (fun i : Fin (m' + 1) ↦ homDim n - α i) j).symm.trans
            (Finset.mul_prod_erase Finset.univ (fun i : Fin (m' + 1) ↦ homDim n - α i)
              (Finset.mem_univ j)).symm)
      have hprod_split : (∏ k : Fin m', sphereMeasureFormula n *
          HeisenbergGroupN.koranyiNorm η ^ (homDim n - α (j.succAbove k)) /
            (homDim n - α (j.succAbove k))) =
          (sphereMeasureFormula n ^ m' / P_erase) *
            HeisenbergGroupN.koranyiNorm η ^
              (∑ k : Fin m', (homDim n - α (j.succAbove k))) := by
        simp_rw [mul_div_assoc]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_div_distrib, ← Real.rpow_sum_of_pos hη_pos, hP_eq]; ring
      rw [hprod_split, ← mul_assoc, mul_comm (HeisenbergGroupN.koranyiNorm η ^ _), mul_assoc,
        ← Real.rpow_add hη_pos]
      congr 2
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, show A = α j + ∑ k : Fin m', α (j.succAbove k) from
          Fin.sum_univ_succAbove α j]
      push_cast; ring
    · rw [indicator_of_notMem hη, show (fun z : Fin m' → HeisenbergGroupN n ↦
          E_prod.indicator prodG (η, z)) = 0 by
        funext z; have hp : (η, z) ∉ E_prod := fun h ↦ hη h.1; simp [hp], mul_zero]
      exact lintegral_zero
  have houter_open : MeasurableSet S_outer :=
    (isOpen_lt (continuous_const : Continuous fun _ : HeisenbergGroupN n ↦ (1 : ℝ))
      continuous_koranyiNorm_hlp).measurableSet
  rw [houter_eq, lintegral_const_mul _ ((continuous_koranyiNorm_hlp.measurable.pow_const
      (-A - homDim n)).ennreal_ofReal.indicator houter_open),
    lintegral_indicator houter_open, lintegral_koranyi_exterior_rpow hn hA_pos,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (sphereMeasureFormula_pos hn).le m') hP_pos.le)]
  congr 1; dsimp only [A, P_erase]; rw [pow_succ', ← div_div]; ring

private theorem lintegral_hlpIntegrand_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    (∫⁻ y : Fin m → HeisenbergGroupN n, ENNReal.ofReal (hlpIntegrand n m α y)) =
      ENNReal.ofReal ((m * homDim n * sphereMeasureFormula n ^ m) /
        ((∑ i : Fin m, α i) * ∏ j : Fin m, (homDim n - α j))) := by
  obtain ⟨huniv, hdisj0, hdisj_idx⟩ := hlpCell_partition (n := n) hm
  let A : ℝ := ∑ i : Fin m, α i
  let P : ℝ := ∏ j : Fin m, (homDim n - α j)
  have hA_pos : 0 < A := Finset.sum_pos (fun i _ ↦ hα_pos i)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ sub_pos.mpr (hα_lt j)
  have hsum_terms : (sphereMeasureFormula n ^ m / P) +
      ∑ j : Fin m, sphereMeasureFormula n ^ m /
        (A * ∏ i ∈ Finset.univ.erase j, (homDim n - α i)) =
      (m * homDim n * sphereMeasureFormula n ^ m) / (A * P) := by
    have hterm : ∀ j : Fin m,
        sphereMeasureFormula n ^ m / (A * ∏ i ∈ Finset.univ.erase j, (homDim n - α i)) =
          (sphereMeasureFormula n ^ m * (homDim n - α j)) / (A * P) := fun j ↦ by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ homDim n - α i) (Finset.mem_univ j)]
      field_simp [hA_pos.ne', (sub_pos.mpr (hα_lt j)).ne',
        (Finset.prod_pos fun i _ ↦ sub_pos.mpr (hα_lt i)).ne']
    simp_rw [hterm]
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show sphereMeasureFormula n ^ m / P = (sphereMeasureFormula n ^ m * A) / (A * P) by
        field_simp [hA_pos.ne', hP_pos.ne'], ← add_div]
    congr 1; dsimp only [A]; ring
  rw [← setLIntegral_univ, ← huniv,
    lintegral_union (MeasurableSet.iUnion (measurableSet_hlpCellIdx n m))
      (Set.disjoint_iUnion_right.mpr hdisj0),
    lintegral_iUnion (measurableSet_hlpCellIdx n m) hdisj_idx, tsum_fintype,
    hlpCellZero_lintegral hn hα_lt]
  simp_rw [hlpCellIdx_lintegral hn hm hα_pos hα_lt]
  have hnonneg_j : ∀ j : Fin m, 0 ≤ sphereMeasureFormula n ^ m /
      (A * ∏ i ∈ Finset.univ.erase j, (homDim n - α i)) := fun j ↦
    div_nonneg (pow_nonneg (sphereMeasureFormula_pos hn).le m)
      (mul_nonneg hA_pos.le (Finset.prod_nonneg fun i _ ↦ (sub_pos.mpr (hα_lt i)).le))
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnonneg_j j,
    ← ENNReal.ofReal_add (div_nonneg (pow_nonneg (sphereMeasureFormula_pos hn).le m) hP_pos.le)
      (Finset.sum_nonneg fun j _ ↦ hnonneg_j j),
    hsum_terms]

end HLPComputation

/-- **Exact sharp constant `\mathcal{B}^h_m`** (`arXiv:2304.08755v1`, Section 4 Theorem 4,
line 400): for `1 ≤ n`, `1 ≤ m`, and `0 < α_i < Q` (`Q = 2n + 2`),
`\mathcal{B}^h_m = (m Q ω_Q^m) / ((∑_{i=1}^m α_i) ∏_{j=1}^m (Q - α_j))`. -/
theorem hlpSharpConst_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    hlpSharpConst n m α =
      (m * homDim n * sphereMeasureFormula n ^ m) /
        ((∑ i : Fin m, α i) * ∏ j : Fin m, (homDim n - α j)) := by
  have hA_pos : 0 < ∑ i : Fin m, α i :=
    Finset.sum_pos (fun i _ ↦ hα_pos i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  have hP_pos : 0 < ∏ j : Fin m, (homDim n - α j) :=
    Finset.prod_pos fun j _ ↦ sub_pos.mpr (hα_lt j)
  rw [hlpSharpConst_def]
  change ∫ y : Fin m → HeisenbergGroupN n, hlpIntegrand n m α y = _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hlpIntegrand_nonneg n m α))
    (measurable_hlpIntegrand n m α).aestronglyMeasurable,
    lintegral_hlpIntegrand_eq hn hm hα_pos hα_lt,
    ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (homDim_pos n).le)
        (pow_nonneg (sphereMeasureFormula_pos hn).le m))
      (mul_nonneg hA_pos.le hP_pos.le))]

/-- The `m = 2` special case of `hlpSharpConst_eq` (`arXiv:2304.08755v1`, line 455):
`\mathcal{B}^h_2 = (2 Q ω_Q^2) / ((α_1 + α_2)(Q - α_1)(Q - α_2))`. -/
theorem hlpSharpConst_two {n : ℕ} (hn : 1 ≤ n) {α₁ α₂ : ℝ}
    (hα₁_pos : 0 < α₁) (hα₁_lt : α₁ < homDim n)
    (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < homDim n) :
    hlpSharpConst n 2 ![α₁, α₂] =
      (2 * homDim n * sphereMeasureFormula n ^ 2) /
        ((α₁ + α₂) * ((homDim n - α₁) * (homDim n - α₂))) := by
  rw [hlpSharpConst_eq hn (by omega : 1 ≤ 2)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)]
  simp [Fin.sum_univ_two, Fin.prod_univ_two]

/-- Characterization of finiteness (`\mathcal{B}^h_m < ∞`, `arXiv:2304.08755v1`, Section 4
Theorem 4, line 396): for `1 ≤ n`, `1 ≤ m`, `0 < α_i`, and `|e₁|_h = 1`, the defining integral of
`\mathcal{B}^h_m` is integrable if and only if `α_i < Q` (`Q = 2n + 2`) for every `i`. -/
theorem integrable_hlpIntegrand_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) :
    Integrable (fun y : Fin m → HeisenbergGroupN n ↦
      hlpKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume ↔
      ∀ i : Fin m, α i < homDim n := by
  have heq : (fun y : Fin m → HeisenbergGroupN n ↦
      hlpKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) =
      hlpIntegrand n m α := by
    ext y; simp [hlpKernel_apply, he₁, Real.one_rpow, hlpIntegrand, div_eq_inv_mul]
  rw [heq]
  constructor
  · intro hint i₀
    have hcell_fin : (∫⁻ y : Fin m → HeisenbergGroupN n in hlpCellZero n m,
        ENNReal.ofReal (hlpIntegrand n m α y)) < ⊤ := by
      have hsub : (∫⁻ y : Fin m → HeisenbergGroupN n in hlpCellZero n m,
            ENNReal.ofReal (hlpIntegrand n m α y)) ≤
          ∫⁻ y : Fin m → HeisenbergGroupN n, ENNReal.ofReal (hlpIntegrand n m α y) :=
        setLIntegral_le_lintegral (hlpCellZero n m) _
      have hfin : (∫⁻ y : Fin m → HeisenbergGroupN n,
          ENNReal.ofReal (hlpIntegrand n m α y)) < ⊤ := by
        rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hlpIntegrand_nonneg n m α))]
        exact hint.hasFiniteIntegral
      exact hsub.trans_lt hfin
    have hcell_eq : hlpCellZero n m = Set.univ.pi
        (fun _ : Fin m ↦ {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ 1}) := by
      ext y; simp [hlpCellZero]
    have hfun_eq : EqOn
        (fun y : Fin m → HeisenbergGroupN n ↦ ENNReal.ofReal (hlpIntegrand n m α y))
        (fun y : Fin m → HeisenbergGroupN n ↦
          ∏ i : Fin m, ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)))
        (hlpCellZero n m) := by
      intro y hy
      have hfold : Finset.fold max (1 : ℝ)
          (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ = 1 :=
        le_antisymm (finset_fold_max_le Finset.univ le_rfl fun i _ ↦
          Real.rpow_le_one (HeisenbergGroupN.koranyiNorm_nonneg (y i)) (hy i) (homDim_pos n).le)
          (le_finset_fold_max_init Finset.univ _ _)
      dsimp only; rw [show hlpIntegrand n m α y =
          ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) by simp [hlpIntegrand, hfold],
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) _]
    have hbox_fin : (∏ i : Fin m,
        ∫⁻ η : HeisenbergGroupN n in {η | HeisenbergGroupN.koranyiNorm η ≤ 1},
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) < ⊤ := by
      rw [← lintegral_pi_prod _ (fun _ ↦
        (isClosed_le continuous_koranyiNorm_hlp continuous_const).measurableSet) _
        (fun i ↦ (continuous_koranyiNorm_hlp.measurable.pow_const (-α i)).ennreal_ofReal),
        ← hcell_eq, ← setLIntegral_congr_fun (measurableSet_hlpCellZero n m) hfun_eq]
      exact hcell_fin
    have hpos_other : ∀ i : Fin m, (0 : ℝ≥0∞) <
        ∫⁻ η : HeisenbergGroupN n in {η | HeisenbergGroupN.koranyiNorm η ≤ 1},
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i)) := fun i ↦ by
      let S_shell : Set (HeisenbergGroupN n) :=
        (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' Ioc (1 / 2 : ℝ) 1
      have hS_sub : S_shell ⊆ {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ 1} :=
        fun η (hη : HeisenbergGroupN.koranyiNorm η ∈ Ioc (1 / 2 : ℝ) 1) ↦ hη.2
      have hrad : (∫⁻ η : HeisenbergGroupN n in S_shell,
            ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) =
          ∫⁻ r : ℝ in Ioc (1 / 2 : ℝ) 1,
            ENNReal.ofReal (sphereMeasureFormula n * r ^ (-α i + homDim n - 1)) :=
        lintegral_koranyi_radial_set hn measurableSet_Ioc
          (fun _ hr ↦ lt_of_le_of_lt (by norm_num) hr.1) (-α i)
      have hcont_pos : ∀ r ∈ Ioc (1 / 2 : ℝ) 1,
          0 < sphereMeasureFormula n * r ^ (-α i + homDim n - 1) := fun r hr ↦
        mul_pos (sphereMeasureFormula_pos hn)
          (Real.rpow_pos_of_pos (lt_of_le_of_lt (by norm_num) hr.1) _)
      have hpos_shell : (0 : ℝ≥0∞) < ∫⁻ r : ℝ in Ioc (1 / 2 : ℝ) 1,
          ENNReal.ofReal (sphereMeasureFormula n * r ^ (-α i + homDim n - 1)) := by
        rw [setLIntegral_pos_iff (by fun_prop)]
        have hvol_pos : (0 : ℝ≥0∞) < volume (Ioc (1 / 2 : ℝ) 1) := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by norm_num)
        refine hvol_pos.trans_le (measure_mono ?_)
        intro r hr
        exact ⟨(ENNReal.ofReal_pos.mpr (hcont_pos r hr)).ne', hr⟩
      exact hpos_shell.trans_le (hrad ▸ lintegral_mono_set hS_sub)
    have hi0_fin : (∫⁻ η : HeisenbergGroupN n in {η | HeisenbergGroupN.koranyiNorm η ≤ 1},
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i₀))) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hprod_ne : (∏ i ∈ Finset.univ.erase i₀,
          ∫⁻ η : HeisenbergGroupN n in {η | HeisenbergGroupN.koranyiNorm η ≤ 1},
            ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact (hpos_other i).ne'
      have hprod_top : (∏ i : Fin m,
          ∫⁻ η : HeisenbergGroupN n in {η | HeisenbergGroupN.koranyiNorm η ≤ 1},
            ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) = ⊤ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), htop,
          ENNReal.top_mul hprod_ne]
      rw [hprod_top] at hbox_fin
      exact lt_irrefl ⊤ hbox_fin
    let S_pos : Set (HeisenbergGroupN n) :=
      (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' Ioc (0 : ℝ) 1
    have hS_pos_sub : S_pos ⊆ {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ 1} :=
      fun η hη ↦ hη.2
    have hrad_lt : (∫⁻ r : ℝ in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (sphereMeasureFormula n * r ^ (-α i₀ + homDim n - 1))) < ⊤ := by
      rw [← lintegral_koranyi_radial_set hn measurableSet_Ioc Set.Ioc_subset_Ioi_self (-α i₀)]
      exact (lintegral_mono_set hS_pos_sub).trans_lt hi0_fin
    have hnn_rad : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun r : ℝ ↦ sphereMeasureFormula n * r ^ (-α i₀ + homDim n - 1) :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr ↦
        mul_nonneg (sphereMeasureFormula_pos hn).le (Real.rpow_nonneg hr.1.le _))
    have hint_Ioc : IntegrableOn
        (fun r : ℝ ↦ sphereMeasureFormula n * r ^ (-α i₀ + homDim n - 1))
        (Ioc (0 : ℝ) 1) volume := by
      refine ⟨(measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable, ?_⟩
      rwa [hasFiniteIntegral_iff_ofReal hnn_rad]
    have hint_Ioo : IntegrableOn (fun r : ℝ ↦ r ^ (-α i₀ + homDim n - 1))
        (Ioo (0 : ℝ) 1) volume := by
      have hint_pow : IntegrableOn (fun r : ℝ ↦ r ^ (-α i₀ + homDim n - 1))
          (Ioc (0 : ℝ) 1) volume := by
        have heq_f : (fun r : ℝ ↦ r ^ (-α i₀ + homDim n - 1)) =
            fun r ↦ (sphereMeasureFormula n)⁻¹ *
              (sphereMeasureFormula n * r ^ (-α i₀ + homDim n - 1)) := by
          ext r; field_simp [(sphereMeasureFormula_pos hn).ne']
        rw [heq_f]
        exact hint_Ioc.const_mul _
      exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp hint_pow
    have hexp_gt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint_Ioo
    linarith
  · intro hα_lt
    refine ⟨(measurable_hlpIntegrand n m α).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun y ↦ ‖hlpIntegrand n m α y‖ₑ) =
        fun y ↦ ENNReal.ofReal (hlpIntegrand n m α y) by
      ext y; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hlpIntegrand_nonneg n m α y)],
      lintegral_hlpIntegrand_eq hn hm hα_pos hα_lt]
    exact ENNReal.ofReal_lt_top

/-- Integrability of `hlpKernel m e₁ y * ∏ i, |y_i|_h^{-α_i}` for `1 ≤ n`, `1 ≤ m`, `0 < α_i < Q`,
and `|e₁|_h = 1`. -/
theorem integrable_hlpKernel_extremal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    Integrable (fun y : Fin m → HeisenbergGroupN n ↦
      hlpKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume :=
  (integrable_hlpIntegrand_iff hn hm he₁ hα_pos).mpr hα_lt

private theorem measurable_hlpKernel_e1 {n m : ℕ} (hn : 1 ≤ n) :
    Measurable (hlpKernel m (koranyiUnitE1 hn)) :=
  ((continuous_finset_fold_max Finset.univ continuous_const fun i _ ↦
    (continuous_koranyiNorm_hlp.comp (continuous_apply (i : Fin m))).rpow_const
      (fun _ ↦ Or.inr (homDim_pos n).le)).pow m).measurable.inv

/-- Measurability of `heisenbergHardyLittlewoodPolyaOp m f` for any tuple of functions in
`∏ i, H^\infty_{\alpha_i}(\mathbb{H}^n)` (`1 ≤ n`). -/
theorem aestronglyMeasurable_heisenbergHardyLittlewoodPolyaOp {n m : ℕ} (hn : 1 ≤ n)
    {α : Fin m → ℝ} {f : Fin m → HeisenbergGroupN n → ℝ}
    (hf : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) :
    AEStronglyMeasurable (heisenbergHardyLittlewoodPolyaOp m f) volume := by
  rw [show heisenbergHardyLittlewoodPolyaOp m f = multilinearIntegralOp m (hlpKernel m) f from
    funext (heisenbergHardyLittlewoodPolyaOp_eq_multilinearIntegralOp m f)]
  exact aestronglyMeasurable_multilinearIntegralOp_of_measurable (measurable_hlpKernel_e1 hn) hf
    (hlpKernel_hasDilationReduction m (koranyiNorm_koranyiUnitE1 hn) f)

/-- Boundedness of `heisenbergHardyLittlewoodPolyaOp m` from
`∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` to `H^\infty_\alpha(\mathbb{H}^n)`
(`arXiv:2304.08755v1`, Section 4 Theorem 4). -/
theorem heisenbergHardyLittlewoodPolyaOp_norm_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n)
    {f : Fin m → HeisenbergGroupN n → ℝ}
    (hf : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) :
    MemHeisenbergWeightedInfty n (∑ i : Fin m, α i) (heisenbergHardyLittlewoodPolyaOp m f) ∧
      heisenbergWeightedNorm n (∑ i : Fin m, α i) (heisenbergHardyLittlewoodPolyaOp m f) ≤
        ((m * homDim n * sphereMeasureFormula n ^ m) /
          ((∑ i : Fin m, α i) * ∏ j : Fin m, (homDim n - α j))) *
          ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i) := by
  have heq : heisenbergHardyLittlewoodPolyaOp m f = multilinearIntegralOp m (hlpKernel m) f :=
    funext (heisenbergHardyLittlewoodPolyaOp_eq_multilinearIntegralOp m f)
  rw [heq]
  have hK := hlpKernel_isHomogeneousSphericalKernel m (koranyiNorm_koranyiUnitE1 hn)
  have hint := integrable_hlpKernel_extremal hn hm (koranyiNorm_koranyiUnitE1 hn) hα_pos hα_lt
  have hbound := multilinearIntegralOp_norm_le (fun y ↦ hK.nonneg _ y)
    (measurable_hlpKernel_e1 hn) hint hf (hK.hasDilationReduction f)
  rwa [multilinearSharpConst_hlpKernel_eq (koranyiNorm_koranyiUnitE1 hn),
    hlpSharpConst_eq hn hm hα_pos hα_lt] at hbound

/-- **Theorem 4 (`arXiv:2304.08755v1`, Section 4, line 400)**:
For `1 ≤ n`, `1 ≤ m`, and `0 < α_i < Q` (`Q = 2n + 2`), the sharp operator norm of the
$m$-linear Hardy–Littlewood–Pólya operator `P^h_m` from
`∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` to `H^\infty_\alpha(\mathbb{H}^n)`
(`\alpha = \sum_{i=1}^m \alpha_i`) equals `(m Q ω_Q^m) / (α ∏_{j=1}^m (Q - α_j))`. -/
theorem heisenbergHardyLittlewoodPolyaOp_sharp_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
      (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
        heisenbergWeightedNorm n (α i) (f i) = 1) ∧
      r = heisenbergWeightedNorm n (∑ i : Fin m, α i)
        (heisenbergHardyLittlewoodPolyaOp m f) } =
      (m * homDim n * sphereMeasureFormula n ^ m) /
        ((∑ i : Fin m, α i) * ∏ j : Fin m, (homDim n - α j)) := by
  have heq : ∀ f : Fin m → HeisenbergGroupN n → ℝ,
      heisenbergHardyLittlewoodPolyaOp m f = multilinearIntegralOp m (hlpKernel m) f :=
    fun f ↦ funext (heisenbergHardyLittlewoodPolyaOp_eq_multilinearIntegralOp m f)
  simp_rw [heq]
  have hK := hlpKernel_isHomogeneousSphericalKernel m (koranyiNorm_koranyiUnitE1 hn)
  have hint := integrable_hlpKernel_extremal hn hm (koranyiNorm_koranyiUnitE1 hn) hα_pos hα_lt
  rw [multilinearIntegralOp_sharp_bound_of_isHomogeneousSphericalKernel hK
    (measurable_hlpKernel_e1 hn) hint,
    multilinearSharpConst_hlpKernel_eq (koranyiNorm_koranyiUnitE1 hn),
    hlpSharpConst_eq hn hm hα_pos hα_lt]

/-- **Theorem 4 (integrability formulation, `arXiv:2304.08755v1`, Section 4,
lines 394–401)**: stated directly under the finiteness assumption `\mathcal{B}^h_m < ∞`
(`Integrable` of the defining kernel integral at `koranyiUnitE1 hn`). -/
theorem heisenbergHardyLittlewoodPolyaOp_sharp_bound_of_integrable {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i)
    (hint : Integrable (fun y : Fin m → HeisenbergGroupN n ↦
      hlpKernel m (koranyiUnitE1 hn) y *
        ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume) :
    0 < (∑ i : Fin m, α i) ∧
      (∀ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) →
          MemHeisenbergWeightedInfty n (∑ i : Fin m, α i)
            (heisenbergHardyLittlewoodPolyaOp m f) ∧
          heisenbergWeightedNorm n (∑ i : Fin m, α i)
            (heisenbergHardyLittlewoodPolyaOp m f) ≤
            ((m * homDim n * sphereMeasureFormula n ^ m) /
              ((∑ i : Fin m, α i) * ∏ j : Fin m, (homDim n - α j))) *
              ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i)) ∧
      sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
          heisenbergWeightedNorm n (α i) (f i) = 1) ∧
        r = heisenbergWeightedNorm n (∑ i : Fin m, α i)
          (heisenbergHardyLittlewoodPolyaOp m f) } =
        (m * homDim n * sphereMeasureFormula n ^ m) /
          ((∑ i : Fin m, α i) * ∏ j : Fin m, (homDim n - α j)) := by
  have hα_lt := (integrable_hlpIntegrand_iff hn hm (koranyiNorm_koranyiUnitE1 hn) hα_pos).mp hint
  refine ⟨Finset.sum_pos (fun i _ ↦ hα_pos i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩),
    fun f hf ↦ heisenbergHardyLittlewoodPolyaOp_norm_le hn hm hα_pos hα_lt hf,
    heisenbergHardyLittlewoodPolyaOp_sharp_bound hn hm hα_pos hα_lt⟩

end

end Papers.arxiv_2304_08755
