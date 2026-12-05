module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v1), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.TargetAndActivation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2304_09576.GradientBounds
import Papers.arxiv_2304_09576.HessianSpectrum

/-!
# Heaviside Optimal Projection, Lemmas 5, 7, 9, Section 4.2, and Appendix D.1

Exact characterization of $a_0^*(u)$ and approximation bounds for Marion–Berthier
(`arXiv:2304.09576v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): exact sorted-grid projection (`aStar_zero_*`), Lemma 5
(`abs_evalNet_aStar_zero_le`), Lemma 7 (`norm_aStar_sub_zero_le`), Section 4.2 (`aStar_zero_*`,
`loss_aStar_zero_eq`), Lemma 9 (`integral_sq_evalNet_aStar_sub_fStar_le`,
`two_mul_loss_aStar_le`), and Appendix D.1 (`counterexampleTarget`,
`nonUniformInit_stuck_local_min`).

## Source correspondence

- `main.tex` (`arXiv:2304.09576v1`): Section 4.2 (`329-346`),
  Lemma 5 (`801-820`), Lemma 7 (`869-893`), Lemma 9 (`935-953`), Appendix D.1 (`1693-1698`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix Topology

/-! ## 1. Sorted Grid, Interval Averages, and Exact Heaviside Projection -/

private lemma pos_n_of_mem_pcc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
  subst h; have h01 : (0 : ℝ) = 1 := (targetBreakpoints_zero hf).symm.trans
    (targetBreakpoints_last hf); norm_num at h01

private lemma nonneg_M_of_mem_pcc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 ≤ M :=
  (abs_nonneg _).trans (abs_targetPieceVal_le hf ⟨0, pos_n_of_mem_pcc hf⟩)

private lemma intervalIntegrable_mul_sigma0 {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (c : ℝ) :
    IntervalIntegrable (fun x ↦ g x * sigmaEta σ 0 (x - c)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hg ⊢
  exact (Integrable.bdd_mul (c := (1 : ℝ)) hg ((measurable_sigmaEta hσ 0).comp
    (measurable_id.sub_const c)).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_le.mpr
        ⟨by linarith [sigmaEta_nonneg hσ 0 (x - c)], sigmaEta_le_one hσ 0 (x - c)⟩)).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hx hi
  exact hfg x ⟨hi.1, lt_of_le_of_ne hi.2 hx⟩

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Ioo a b, f x = g x) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  refine hg.congr_fun_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hx hi
  exact (hfg x ⟨hi.1, lt_of_le_of_ne hi.2 hx⟩).symm

private lemma intervalIntegrable_subinterval {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d := hf.mono_set (by
  rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]; exact Icc_subset_Icc hac hdb)

private lemma sum_intervalIntegral_fin {f : ℝ → ℝ} : ∀ {k : ℕ} (p : Fin (k + 1) → ℝ),
    (∀ i : Fin k, IntervalIntegrable f volume (p i.castSucc) (p i.succ)) →
    IntervalIntegrable f volume (p 0) (p (Fin.last k)) ∧
      ∑ i : Fin k, ∫ x in (p i.castSucc)..(p i.succ), f x = ∫ x in (p 0)..(p (Fin.last k)), f x
  | 0, _, _ => ⟨IntervalIntegrable.refl, by simp⟩
  | k + 1, p, hint => by
    have ih := sum_intervalIntegral_fin (fun i : Fin (k + 1) ↦ p i.castSucc)
      fun i ↦ by rw [← Fin.succ_castSucc]; exact hint i.castSucc
    have hs : IntervalIntegrable f volume (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) := by
      rw [← Fin.succ_last k]; exact hint (Fin.last k)
    refine ⟨ih.1.trans hs, ?_⟩; rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin k, ∫ x in (p i.castSucc.castSucc)..(p i.castSucc.succ), f x) =
        ∫ x in (p 0)..(p (Fin.last k).castSucc), f x := by
      rw [← Fin.castSucc_zero, ← ih.2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    change (∑ i : Fin k, ∫ x in (p i.castSucc.castSucc)..(p i.castSucc.succ), f x) +
        ∫ x in (p (Fin.last k).castSucc)..(p (Fin.last k).succ), f x = _
    rw [h1, Fin.succ_last]; exact intervalIntegral.integral_add_adjacent_intervals ih.1 hs

private lemma norm_le_sqrt_mul_of_coord_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ j : Fin d, |v j| ≤ C) : ‖v‖ ≤ Real.sqrt d * C := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖v j‖ ^ 2 ≤ (d : ℝ) * C ^ 2 := (Finset.sum_le_sum fun j _ ↦
    (by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2 :
      ‖v j‖ ^ 2 ≤ C ^ 2)).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC])

private lemma fin_succ_succ_cases {m : ℕ} (j : Fin (m + 2)) :
    j = 0 ∨ (∃ k : Fin m, j = k.castSucc.succ) ∨ j = Fin.last (m + 1) := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · exact Or.inl rfl
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · exact Or.inr (Or.inl ⟨k, rfl⟩)
    · exact Or.inr (Or.inr (Fin.succ_last m))

/-- Permutation sorting the neuron coordinates $u_1, \dots, u_m$ into non-decreasing order. -/
noncomputable def sortedPosPerm {m : ℕ} (u : PosVec m) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun r : Fin m ↦ u r)

/-- Defining equality for `sortedPosPerm`. -/
theorem sortedPosPerm_def {m : ℕ} (u : PosVec m) :
    sortedPosPerm u = Tuple.sort (fun r : Fin m ↦ u r) := by rfl

/-- Neuron positions sorted by `sortedPosPerm` are monotone. -/
theorem monotone_apply_sortedPosPerm {m : ℕ} (u : PosVec m) :
    Monotone (fun k : Fin m ↦ u (sortedPosPerm u k)) := Tuple.monotone_sort (fun r : Fin m ↦ u r)

private lemma sortedPosPerm_symm_lt {m : ℕ} (u : PosVec m) {j₁ j₂ : Fin m}
    (h : u j₁ < u j₂) : ((sortedPosPerm u).symm j₁).1 < ((sortedPosPerm u).symm j₂).1 := by
  by_contra hle; push Not at hle
  have := monotone_apply_sortedPosPerm u (Fin.le_def.mpr hle)
  dsimp only at this; simp only [Equiv.apply_symm_apply] at this; linarith

/-- Sorted partition $0 = p_0 \le p_1 \le \dots \le p_m \le p_{m+1} = 1$ induced by $u$. -/
noncomputable def sortedGrid {m : ℕ} (u : PosVec m) (k : Fin (m + 2)) : ℝ :=
  extPos 0 (WithLp.toLp 2 fun r : Fin m ↦ u (sortedPosPerm u r)) k

/-- Defining equality for `sortedGrid`. -/
theorem sortedGrid_apply {m : ℕ} (u : PosVec m) (k : Fin (m + 2)) :
    sortedGrid u k = extPos 0 (WithLp.toLp 2 fun r : Fin m ↦ u (sortedPosPerm u r)) k := by rfl

@[simp] theorem sortedGrid_zero {m : ℕ} (u : PosVec m) : sortedGrid u 0 = 0 := by
  simp [sortedGrid_apply]

@[simp] theorem sortedGrid_last {m : ℕ} (u : PosVec m) :
    sortedGrid u (Fin.last (m + 1)) = 1 := by simp [sortedGrid_apply]

@[simp] theorem sortedGrid_castSucc_succ {m : ℕ} (u : PosVec m) (k : Fin m) :
    sortedGrid u k.castSucc.succ = u (sortedPosPerm u k) := by simp [sortedGrid_apply]

theorem sortedGrid_succ_castSucc {m : ℕ} (u : PosVec m) (k : Fin m) :
    sortedGrid u k.succ.castSucc = u (sortedPosPerm u k) := by simp [sortedGrid_apply]

theorem sortedGrid_mem_Icc {m : ℕ} {u : PosVec m} (hu : u ∈ unitCubePos m) (k : Fin (m + 2)) :
    sortedGrid u k ∈ Icc (0 : ℝ) 1 := by
  rcases fin_succ_succ_cases k with rfl | ⟨r, rfl⟩ | rfl <;> simp [mem_unitCubePos_iff.mp hu]

private lemma coord_mem_Ioo_zero_one {m : ℕ} {u : PosVec m} (hu : u ∈ validPosSet 0)
    (k : Fin m) : 0 < u k ∧ u k < 1 := by
  simpa using coord_mem_Ioo_of_mem_validPosSet le_rfl hu k

theorem monotone_sortedGrid {m : ℕ} {u : PosVec m} (hu : u ∈ unitCubePos m) :
    Monotone (sortedGrid u) := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  rcases eq_or_ne i.1 0 with h0 | h0
  · rw [show i.castSucc = 0 from Fin.ext h0, sortedGrid_zero]; exact (sortedGrid_mem_Icc hu _).1
  · have h1 : sortedGrid u i.castSucc = u (sortedPosPerm u ⟨i.1 - 1, by omega⟩) := by
      rw [← sortedGrid_succ_castSucc u ⟨i.1 - 1, by omega⟩]; congr 1; ext; simp; omega
    rw [h1]; rcases lt_or_ge i.1 m with hm | hm
    · rw [show i.succ = (⟨i.1, hm⟩ : Fin m).castSucc.succ from Fin.ext rfl,
        sortedGrid_castSucc_succ]
      exact monotone_apply_sortedPosPerm u (Fin.le_def.mpr (by simp))
    · rw [show i.succ = Fin.last (m + 1) from Fin.ext (by simp [Fin.last]; omega), sortedGrid_last]
      exact (mem_unitCubePos_iff.mp hu _).2

theorem strictMono_sortedGrid {m : ℕ} {u : PosVec m} (hu : u ∈ validPosSet 0) :
    StrictMono (sortedGrid u) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ lt_of_le_of_ne
    (monotone_sortedGrid (mem_validPosSet_iff.mp hu).1 i.castSucc_le_succ) fun heq ↦ ?_
  rcases eq_or_ne i.1 0 with h0 | h0
  · rw [show i.castSucc = 0 from Fin.ext h0, sortedGrid_zero] at heq
    rcases lt_or_ge 0 m with hm | hm
    · rw [show i.succ = (⟨0, hm⟩ : Fin m).castSucc.succ from Fin.ext (by simp [h0]),
        sortedGrid_castSucc_succ] at heq
      linarith [(coord_mem_Ioo_zero_one hu (sortedPosPerm u ⟨0, hm⟩)).1]
    · rw [show i.succ = Fin.last (m + 1) from Fin.ext (by simp [Fin.last]; omega),
        sortedGrid_last] at heq; norm_num at heq
  · let k₁ : Fin m := ⟨i.1 - 1, by omega⟩
    have h1 : sortedGrid u i.castSucc = u (sortedPosPerm u k₁) := by
      rw [← sortedGrid_succ_castSucc u k₁]; congr 1; ext; simp [k₁]; omega
    rw [h1] at heq; rcases lt_or_ge i.1 m with hm | hm
    · let k₂ : Fin m := ⟨i.1, hm⟩
      rw [show i.succ = k₂.castSucc.succ from Fin.ext rfl, sortedGrid_castSucc_succ] at heq
      have hne : sortedPosPerm u k₁ ≠ sortedPosPerm u k₂ := fun h ↦ by
        have hk := congrArg Fin.val ((sortedPosPerm u).injective h); simp [k₁, k₂] at hk; omega
      have hgap := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hu).2
        (sortedPosPerm u k₁).castSucc.succ (sortedPosPerm u k₂).castSucc.succ
        fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h))
      simp only [extPos_castSucc_succ, mul_zero, heq, sub_self, abs_zero] at hgap; linarith
    · rw [show i.succ = Fin.last (m + 1) from Fin.ext (by simp [Fin.last]; omega),
        sortedGrid_last] at heq
      linarith [(coord_mem_Ioo_zero_one hu (sortedPosPerm u k₁)).2]

/-- Average of $f^*$ over the $k$-th sorted partition subinterval $[p_k, p_{k+1}]$. -/
noncomputable def sortedIntervalAvg {m : ℕ} (fStar : ℝ → ℝ) (u : PosVec m)
    (k : Fin (m + 1)) : ℝ :=
  (sortedGrid u k.succ - sortedGrid u k.castSucc)⁻¹ *
    ∫ x in (sortedGrid u k.castSucc)..(sortedGrid u k.succ), fStar x

/-- Defining equality for `sortedIntervalAvg`. -/
theorem sortedIntervalAvg_apply {m : ℕ} (fStar : ℝ → ℝ) (u : PosVec m) (k : Fin (m + 1)) :
    sortedIntervalAvg fStar u k = (sortedGrid u k.succ - sortedGrid u k.castSucc)⁻¹ *
      ∫ x in (sortedGrid u k.castSucc)..(sortedGrid u k.succ), fStar x := by rfl

private noncomputable def aZeroVec {m : ℕ} (fStar : ℝ → ℝ) (u : PosVec m) : WeightVec m :=
  WithLp.toLp 2 (Fin.cases (sortedIntervalAvg fStar u 0) fun r ↦
    let k := (sortedPosPerm u).symm r
    sortedIntervalAvg fStar u k.succ - sortedIntervalAvg fStar u k.castSucc)

private lemma sum_fin_filter_lt_sub : ∀ {m : ℕ} (A : Fin (m + 1) → ℝ) (i : Fin (m + 1)),
    A 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1),
      (A j.succ - A j.castSucc) = A i
  | _, _, ⟨0, _⟩ => by simp [Finset.filter_eq_empty_iff.mpr]
  | m, A, ⟨k + 1, hk⟩ => by
    let kf : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hf : Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1) =
        insert kf (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, kf]; omega
    rw [hf, Finset.sum_insert (by simp [kf])]
    have hih := sum_fin_filter_lt_sub A ⟨k, Nat.lt_of_succ_lt hk⟩
    change A 0 + ((A kf.succ - A kf.castSucc) + _) = _
    rw [show kf.castSucc = ⟨k, Nat.lt_of_succ_lt hk⟩ from rfl,
      show kf.succ = ⟨k + 1, hk⟩ from rfl]; linarith

private lemma evalNet_aZeroVec_eq_avg {m : ℕ} (σ fStar : ℝ → ℝ) {u : PosVec m}
    (hu : u ∈ validPosSet 0) (k : Fin (m + 1)) {x : ℝ}
    (hx : x ∈ Ioo (sortedGrid u k.castSucc) (sortedGrid u k.succ)) :
    evalNet σ 0 (aZeroVec fStar u) u x = sortedIntervalAvg fStar u k := by
  have hmono := strictMono_sortedGrid hu
  rw [evalNet_apply, ← Equiv.sum_comp (sortedPosPerm u) fun j ↦
      aZeroVec fStar u j.succ * sigmaEta σ 0 (x - u j),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.1 < k.1)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1),
      aZeroVec fStar u (sortedPosPerm u j).succ * sigmaEta σ 0 (x - u (sortedPosPerm u j)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1),
        aZeroVec fStar u (sortedPosPerm u j).succ := Finset.sum_congr rfl fun j hj ↦ by
    have hj_lt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    have hle := sortedGrid_succ_castSucc u j ▸
      hmono.monotone (Fin.le_def.mpr (by simp; omega) : j.succ.castSucc ≤ k.castSucc)
    rw [sigmaEta_zero, sigma0_of_gt_zero (sub_pos.mpr (hle.trans_lt hx.1)), mul_one]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k.1),
      aZeroVec fStar u (sortedPosPerm u j).succ * sigmaEta σ 0 (x - u (sortedPosPerm u j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hk_le : k.1 ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
      have hle := sortedGrid_succ_castSucc u j ▸
        hmono.monotone (Fin.le_def.mpr (by simp; omega) : k.succ ≤ j.succ.castSucc)
      rw [sigmaEta_zero, sigma0_of_lt_zero (sub_neg.mpr (hx.2.trans_le hle)), mul_zero]
  rw [h1, h2, add_zero]
  simpa [aZeroVec] using sum_fin_filter_lt_sub (sortedIntervalAvg fStar u) k

private lemma evalNet_zero_eq_sum_extPos {m : ℕ} (σ : ℝ → ℝ) (a : WeightVec m) (u : PosVec m)
    {x : ℝ} (hx : 0 < x) :
    evalNet σ 0 a u x = ∑ r : Fin (m + 1), a r * sigmaEta σ 0 (x - extPos 0 u r.castSucc) := by
  rw [evalNet_apply, Fin.sum_univ_succ, Fin.castSucc_zero, extPos_zero, sigmaEta_zero]
  simp [sub_zero, sigma0_of_gt_zero hx]

private lemma hessianMat_mulVec_aZeroVec {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {fStar : ℝ → ℝ} (hint : IntervalIntegrable fStar volume 0 1)
    {u : PosVec m} (hu : u ∈ validPosSet 0) :
    hessianMat σ 0 u *ᵥ (aZeroVec fStar u).ofLp = (corrVec σ 0 fStar u).ofLp := by
  have hmono := strictMono_sortedGrid hu; have huc := (mem_validPosSet_iff.mp hu).1; ext i
  let s : ℝ → ℝ := fun x ↦ sigmaEta σ 0 (x - extPos 0 u i.castSucc)
  have hint_t : ∀ r : Fin (m + 1), IntervalIntegrable (fun x ↦ aZeroVec fStar u r *
      (s x * sigmaEta σ 0 (x - extPos 0 u r.castSucc))) volume 0 1 := fun r ↦ by
    simpa [s, mul_assoc] using intervalIntegrable_mul_sigma0 hσ
      ((intervalIntegrable_mul_sigma0 hσ (intervalIntegrable_const (c := (1 : ℝ)))
        (extPos 0 u i.castSucc)).const_mul (aZeroVec fStar u r)) (extPos 0 u r.castSucc)
  have heval : ∀ x ∈ Ioo (0 : ℝ) 1, s x * evalNet σ 0 (aZeroVec fStar u) u x =
      ∑ r : Fin (m + 1), aZeroVec fStar u r *
        (s x * sigmaEta σ 0 (x - extPos 0 u r.castSucc)) := fun x hx ↦ by
    rw [evalNet_zero_eq_sum_extPos σ _ u hx.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_f : IntervalIntegrable (fun x ↦ s x * fStar x) volume 0 1 := by
    simpa [s, mul_comm] using intervalIntegrable_mul_sigma0 hσ hint (extPos 0 u i.castSucc)
  have hint_eval : IntervalIntegrable (fun x ↦ s x * evalNet σ 0 (aZeroVec fStar u) u x)
      volume 0 1 := intervalIntegrable_congr_Ioo zero_le_one
    (fun x hx ↦ by simpa only [Finset.sum_apply] using heval x hx)
    (IntervalIntegrable.sum Finset.univ fun r _ ↦ hint_t r)
  have hsub_eq : (hessianMat σ 0 u *ᵥ (aZeroVec fStar u).ofLp) i - (corrVec σ 0 fStar u).ofLp i =
      ∫ x in (0 : ℝ)..1, s x * (evalNet σ 0 (aZeroVec fStar u) u x - fStar x) := by
    have hhess : (hessianMat σ 0 u *ᵥ (aZeroVec fStar u).ofLp) i =
        ∫ x in (0 : ℝ)..1, s x * evalNet σ 0 (aZeroVec fStar u) u x := by
      simp only [Matrix.mulVec, dotProduct, hessianMat_apply]
      rw [Finset.sum_congr rfl (fun r _ ↦ by
          rw [mul_comm _ (aZeroVec fStar u r), ← intervalIntegral.integral_const_mul] :
          ∀ r ∈ Finset.univ, _ = ∫ x in (0 : ℝ)..1, aZeroVec fStar u r *
            (s x * sigmaEta σ 0 (x - extPos 0 u r.castSucc))),
        ← intervalIntegral.integral_finsetSum fun r _ ↦ hint_t r]
      exact intervalIntegral_congr_Ioo zero_le_one fun x hx ↦ (heval x hx).symm
    rw [hhess, corrVec_apply,
      show ∫ x in (0 : ℝ)..1, fStar x * s x = ∫ x in (0 : ℝ)..1, s x * fStar x from
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
      ← intervalIntegral.integral_sub hint_eval hint_f]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hint_sub : IntervalIntegrable
      (fun x ↦ s x * (evalNet σ 0 (aZeroVec fStar u) u x - fStar x)) volume 0 1 := by
    simpa only [mul_sub] using hint_eval.sub hint_f
  let i' : Fin (m + 1) :=
    Fin.cases (motive := fun _ ↦ Fin (m + 1)) 0 (fun r ↦ ((sortedPosPerm u).symm r).succ) i
  have hi'_eq : extPos 0 u i.castSucc = sortedGrid u i'.castSucc := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩ <;> simp [i']
  have hpiece_zero : ∀ k : Fin (m + 1), ∫ x in (sortedGrid u k.castSucc)..(sortedGrid u k.succ),
      s x * (evalNet σ 0 (aZeroVec fStar u) u x - fStar x) = 0 := fun k ↦ by
    have hle := hmono.monotone k.castSucc_le_succ; have hlt := hmono k.castSucc_lt_succ
    have hint_k := intervalIntegrable_subinterval hint
      (sortedGrid_mem_Icc huc k.castSucc).1 hle (sortedGrid_mem_Icc huc k.succ).2
    rcases le_or_gt i'.1 k.1 with hik | hki
    · rw [intervalIntegral_congr_Ioo hle (g := fun x ↦ sortedIntervalAvg fStar u k - fStar x)
          (fun x hx ↦ by
            have hxi : extPos 0 u i.castSucc < x :=
              hi'_eq ▸ (hmono.monotone (Fin.le_def.mpr hik)).trans_lt hx.1
            rw [show s x = 1 from by simp [s, sigmaEta_zero, sigma0_of_gt_zero (sub_pos.mpr hxi)],
              one_mul, evalNet_aZeroVec_eq_avg σ fStar hu k hx]),
        intervalIntegral.integral_sub intervalIntegrable_const hint_k,
        intervalIntegral.integral_const, smul_eq_mul, sortedIntervalAvg_apply]
      have hne : sortedGrid u k.succ - sortedGrid u k.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne]; ring
    · rw [intervalIntegral_congr_Ioo hle (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
          have hix : x < extPos 0 u i.castSucc :=
            hi'_eq ▸ hx.2.trans_le (hmono.monotone (Fin.le_def.mpr hki))
          rw [show s x = 0 from by simp [s, sigmaEta_zero, sigma0_of_lt_zero (sub_neg.mpr hix)],
            zero_mul]), intervalIntegral.integral_zero]
  have hsplit := (sum_intervalIntegral_fin (sortedGrid u) fun k ↦ intervalIntegrable_subinterval
    hint_sub (sortedGrid_mem_Icc huc k.castSucc).1 (hmono.monotone k.castSucc_le_succ)
    (sortedGrid_mem_Icc huc k.succ).2).2
  rw [sortedGrid_zero, sortedGrid_last] at hsplit
  exact sub_eq_zero.mp
    (by rw [hsub_eq, ← hsplit]; exact Finset.sum_eq_zero fun k _ ↦ hpiece_zero k)

private lemma aStar_zero_eq_aZeroVec {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {fStar : ℝ → ℝ} (hint : IntervalIntegrable fStar volume 0 1)
    {u : PosVec m} (hu : u ∈ validPosSet 0) : aStar σ 0 fStar u = aZeroVec fStar u := by
  have hdet := (Matrix.isUnit_iff_isUnit_det (hessianMat σ 0 u)).mp
    (isUnit_hessianMat hσ le_rfl hu)
  apply WithLp.ofLp_injective 2
  calc (aStar σ 0 fStar u).ofLp
      = ((hessianMat σ 0 u)⁻¹ * hessianMat σ 0 u) *ᵥ (aStar σ 0 fStar u).ofLp := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (hessianMat σ 0 u)⁻¹ *ᵥ (hessianMat σ 0 u *ᵥ (aZeroVec fStar u).ofLp) := by
        rw [← Matrix.mulVec_mulVec, hessianMat_mulVec_aStar hσ le_rfl hu fStar,
          hessianMat_mulVec_aZeroVec hσ hint hu]
    _ = (aZeroVec fStar u).ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Bias coordinate of $a_0^*(u)$ equals the leftmost interval average of $f^*$. -/
theorem aStar_zero_zero {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {fStar : ℝ → ℝ}
    (hint : IntervalIntegrable fStar volume 0 1) {u : PosVec m} (hu : u ∈ validPosSet 0) :
    aStar σ 0 fStar u 0 = sortedIntervalAvg fStar u 0 := by
  rw [aStar_zero_eq_aZeroVec hσ hint hu]; simp [aZeroVec]

/-- Sorted $k$-th weight of $a_0^*(u)$ equals the jump between consecutive interval averages. -/
theorem aStar_zero_sorted_succ {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {fStar : ℝ → ℝ} (hint : IntervalIntegrable fStar volume 0 1) {u : PosVec m}
    (hu : u ∈ validPosSet 0) (k : Fin m) :
    aStar σ 0 fStar u (sortedPosPerm u k).succ =
      sortedIntervalAvg fStar u k.succ - sortedIntervalAvg fStar u k.castSucc := by
  rw [aStar_zero_eq_aZeroVec hσ hint hu]; simp [aZeroVec]

/-- Partial sum of $a_0^*(u)$ along the sorted order equals the $k$-th interval average. -/
theorem partialSum_aStar_zero_eq {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {fStar : ℝ → ℝ} (hint : IntervalIntegrable fStar volume 0 1) {u : PosVec m}
    (hu : u ∈ validPosSet 0) (k : Fin (m + 1)) :
    aStar σ 0 fStar u 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1),
        aStar σ 0 fStar u (sortedPosPerm u j).succ = sortedIntervalAvg fStar u k := by
  rw [aStar_zero_eq_aZeroVec hσ hint hu]
  simpa [aZeroVec] using sum_fin_filter_lt_sub (sortedIntervalAvg fStar u) k

/-- On each sorted subinterval $(p_k, p_{k+1})$, $f_0(x; a_0^*(u), u)$ equals the average
of $f^*$. -/
theorem evalNet_aStar_zero_eq_avg {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {fStar : ℝ → ℝ} (hint : IntervalIntegrable fStar volume 0 1) {u : PosVec m}
    (hu : u ∈ validPosSet 0) (k : Fin (m + 1)) {x : ℝ}
    (hx : x ∈ Ioo (sortedGrid u k.castSucc) (sortedGrid u k.succ)) :
    evalNet σ 0 (aStar σ 0 fStar u) u x = sortedIntervalAvg fStar u k := by
  rw [aStar_zero_eq_aZeroVec hσ hint hu]; exact evalNet_aZeroVec_eq_avg σ fStar hu k hx

/-- Uniform bound $|A_k(u)| \le M$ on each sorted interval average. -/
theorem abs_sortedIntervalAvg_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (k : Fin (m + 1)) : |sortedIntervalAvg fStar u k| ≤ M := by
  have huc := (mem_validPosSet_iff.mp hu).1; have hlt := strictMono_sortedGrid hu k.castSucc_lt_succ
  have hk0 := sortedGrid_mem_Icc huc k.castSucc; have hk1 := sortedGrid_mem_Icc huc k.succ
  have hint := intervalIntegrable_subinterval
    (intervalIntegrable_of_mem_piecewiseConstantClass hf) hk0.1 hlt.le hk1.2
  have hlen : 0 < sortedGrid u k.succ - sortedGrid u k.castSucc := sub_pos.mpr hlt
  have hbd : |∫ x in (sortedGrid u k.castSucc)..(sortedGrid u k.succ), fStar x| ≤
      M * (sortedGrid u k.succ - sortedGrid u k.castSucc) :=
    (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans <|
      (intervalIntegral.integral_mono_ae_restrict hlt.le hint.abs
        (intervalIntegrable_const (c := M)) (by
          dsimp only [Filter.EventuallyLE]; rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [ae_abs_le_of_mem_piecewiseConstantClass hf] with x hx hm
          exact hx (Icc_subset_Icc hk0.1 hk1.2 hm))).trans_eq
        (by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  rw [sortedIntervalAvg_apply, abs_mul, abs_of_pos (inv_pos.mpr hlen)]
  exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hlen.le)).trans_eq
    (by field_simp [hlen.ne'])

/-- Uniform bound $|A_k^*(u)| \le M$ on the sorted partial sums of $a_0^*(u)$. -/
theorem abs_partialSum_aStar_zero_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u : PosVec m} (hu : u ∈ validPosSet 0) (k : Fin (m + 1)) :
    |aStar σ 0 fStar u 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1),
        aStar σ 0 fStar u (sortedPosPerm u j).succ| ≤ M := by
  rw [partialSum_aStar_zero_eq hσ (intervalIntegrable_of_mem_piecewiseConstantClass hf) hu k]
  exact abs_sortedIntervalAvg_le hf hu k

/-- Unconditional entrywise bound $|(a_0^*(u))_j| \le 2M$ on $\mathcal{U}_0$. -/
theorem abs_aStar_zero_le_two_mul {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u : PosVec m} (hu : u ∈ validPosSet 0) (j : Fin (m + 1)) :
    |aStar σ 0 fStar u j| ≤ 2 * M := by
  have hint := intervalIntegrable_of_mem_piecewiseConstantClass hf
  refine Fin.cases ?_ (fun r ↦ ?_) j
  · rw [aStar_zero_zero hσ hint hu]
    linarith [abs_sortedIntervalAvg_le hf hu 0, nonneg_M_of_mem_pcc hf]
  · let k := (sortedPosPerm u).symm r
    rw [← (sortedPosPerm u).apply_symm_apply r, aStar_zero_sorted_succ hσ hint hu k]
    exact (abs_sub _ _).trans (by
      linarith [abs_sortedIntervalAvg_le hf hu k.succ, abs_sortedIntervalAvg_le hf hu k.castSucc])

/-- Norm bound $\|a_0^*(u)\|_2 \le 2 M \sqrt{m + 1}$ valid for all $u \in \mathcal{U}_0$. -/
theorem norm_aStar_zero_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u : PosVec m} (hu : u ∈ validPosSet 0) :
    ‖aStar σ 0 fStar u‖ ≤ 2 * M * Real.sqrt (m + 1) := by
  have hM := nonneg_M_of_mem_pcc hf
  simpa [Nat.cast_add, Nat.cast_one, mul_comm] using
    norm_le_sqrt_mul_of_coord_le (aStar σ 0 fStar u) (by positivity)
      (abs_aStar_zero_le_two_mul hσ hf hu)

/-! ## 2. Lemma 5 and Lemma 7 -/

private noncomputable def abelVecSigmaTail {k : ℕ} (σ : ℝ → ℝ) (η : ℝ) (p : Fin k → ℝ) (x : ℝ)
    (i : Fin (k + 2)) : ℝ :=
  if i.1 = 0 then 1 else if h : i.1 - 1 < k then sigmaEta σ η (x - p ⟨i.1 - 1, h⟩) else 0

private lemma antitone_abelVecSigmaTail {k : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 ≤ η) {p : Fin k → ℝ} (hp : Monotone p) (x : ℝ) :
    Antitone (abelVecSigmaTail σ η p x) := by
  refine Fin.antitone_iff_succ_le.mpr fun i ↦ ?_
  by_cases hi0 : i.1 = 0
  · have hle1 : abelVecSigmaTail σ η p x i.succ ≤ 1 := by
      dsimp only [abelVecSigmaTail]; split_ifs <;>
        [exact le_rfl; exact sigmaEta_le_one hσ η _; exact zero_le_one]
    simpa [abelVecSigmaTail, hi0] using hle1
  · have hlt : i.1 - 1 < k := by have := i.isLt; omega
    rw [show abelVecSigmaTail σ η p x i.castSucc = sigmaEta σ η (x - p ⟨i.1 - 1, hlt⟩) by
      simp [abelVecSigmaTail, hi0, hlt]]
    by_cases hik : i.1 < k
    · rw [show abelVecSigmaTail σ η p x i.succ = sigmaEta σ η (x - p ⟨i.1, hik⟩) by
        simp [abelVecSigmaTail, hik]]
      exact monotone_sigmaEta hσ hη (sub_le_sub_left (hp (Nat.sub_le i.1 1)) x)
    · rw [show abelVecSigmaTail σ η p x i.succ = 0 by simp [abelVecSigmaTail, hik]]
      exact sigmaEta_nonneg hσ η _

private lemma abel_sum_identity {m : ℕ} (A : Fin (m + 1) → ℝ) (s : Fin (m + 2) → ℝ) :
    ∑ k : Fin (m + 1), A k * (s k.castSucc - s k.succ) =
      A 0 * s 0 - A (Fin.last m) * s (Fin.last (m + 1)) +
        ∑ j : Fin m, (A j.succ - A j.castSucc) * s j.castSucc.succ := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun k : Fin (m + 1) ↦ A k * s k.castSucc),
    Fin.sum_univ_castSucc (fun k : Fin (m + 1) ↦ A k * s k.succ),
    Fin.castSucc_zero, Fin.succ_last]
  simp_rw [Fin.succ_castSucc]; ring

private lemma abs_abel_eval_le {k : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η M : ℝ}
    (hη : 0 ≤ η) {p : Fin k → ℝ} (hp : Monotone p) {A : Fin (k + 1) → ℝ}
    (hA : ∀ r : Fin (k + 1), |A r| ≤ M) (x : ℝ) :
    |A 0 + ∑ r : Fin k, (A r.succ - A r.castSucc) * sigmaEta σ η (x - p r)| ≤ M := by
  let s := abelVecSigmaTail σ η p x
  have hs0 : s 0 = 1 := by simp [s, abelVecSigmaTail]
  have hsl : s (Fin.last (k + 1)) = 0 := by simp [s, abelVecSigmaTail, Fin.last]
  have heq : A 0 + ∑ r : Fin k, (A r.succ - A r.castSucc) * sigmaEta σ η (x - p r) =
      ∑ i : Fin (k + 1), A i * (s i.castSucc - s i.succ) := by
    have h1 := abel_sum_identity A s; rw [hs0, hsl, mul_one, mul_zero, sub_zero] at h1
    rw [h1]; exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by simp [s, abelVecSigmaTail, r.isLt])
  have hnn : ∀ i : Fin (k + 1), 0 ≤ s i.castSucc - s i.succ := fun i ↦
    sub_nonneg.mpr (antitone_abelVecSigmaTail hσ hη hp x i.castSucc_le_succ)
  have hsum1 : ∑ i : Fin (k + 1), (s i.castSucc - s i.succ) = 1 := by
    simpa [hs0, hsl] using abel_sum_identity (fun _ : Fin (k + 1) ↦ (1 : ℝ)) s
  rw [heq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, hsum1, mul_one]))
  rw [abs_mul, abs_of_nonneg (hnn i)]; exact mul_le_mul_of_nonneg_right (hA i) (hnn i)

/-- Unconditional form of Lemma 5 for all $u \in \mathcal{U}_0$. -/
theorem abs_evalNet_aStar_zero_le_of_mem_validPosSet_zero {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (x : ℝ) : |evalNet σ η (aStar σ 0 fStar u) u x| ≤ M := by
  have hint := intervalIntegrable_of_mem_piecewiseConstantClass hf
  rw [evalNet_apply, aStar_zero_zero hσ hint hu, ← Equiv.sum_comp (sortedPosPerm u) fun j ↦
      aStar σ 0 fStar u j.succ * sigmaEta σ η (x - u j),
    Finset.sum_congr rfl (fun j _ ↦ by rw [aStar_zero_sorted_succ hσ hint hu j] :
      ∀ j ∈ Finset.univ, _ = (sortedIntervalAvg fStar u j.succ -
        sortedIntervalAvg fStar u j.castSucc) * sigmaEta σ η (x - u (sortedPosPerm u j)))]
  exact abs_abel_eval_le hσ hη (monotone_apply_sortedPosPerm u) (abs_sortedIntervalAvg_le hf hu) x

/-- Lemma 5: for $\eta \ge 0$ and $u \in \mathcal{U}_\eta$,
$|f_\eta(x; a_0^*(u), u)| \le M$. -/
theorem abs_evalNet_aStar_zero_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (x : ℝ) : |evalNet σ η (aStar σ 0 fStar u) u x| ≤ M :=
  abs_evalNet_aStar_zero_le_of_mem_validPosSet_zero hσ hη hf (validPosSet_subset_zero hη hu) x

/-- Lemma 7: for $\eta \ge 0$ and
$u \in \mathcal{U}_\eta$,
$\|a_\eta^*(u) - a_0^*(u)\|_2 \le \frac{16 M \sqrt{m+1} \eta}{\Delta_\eta(u)}$. -/
theorem norm_aStar_sub_zero_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η) :
    ‖aStar σ η fStar u - aStar σ 0 fStar u‖ ≤ 16 * M * Real.sqrt (m + 1) * η / neuronGap η u := by
  have hM := nonneg_M_of_mem_pcc hf; have hu0 := validPosSet_subset_zero hη hu
  let d : WeightVec m := WithLp.toLp 2 (hessianDiagShift σ η *ᵥ (aStar σ 0 fStar u).ofLp)
  let rhs : WeightVec m := corrVec σ η fStar u - corrVec σ 0 fStar u - d
  have hmul : hessianMat σ η u *ᵥ (aStar σ η fStar u - aStar σ 0 fStar u).ofLp = rhs.ofLp := by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hessianMat_mulVec_aStar hσ hη hu fStar,
      hessianMat_eq_zero_add hσ hη hu, Matrix.add_mulVec,
      hessianMat_mulVec_aStar hσ le_rfl hu0 fStar]
    ext i; simp [rhs]; ring
  have hdet := (Matrix.isUnit_iff_isUnit_det (hessianMat σ η u)).mp (isUnit_hessianMat hσ hη hu)
  have hinv : aStar σ η fStar u - aStar σ 0 fStar u =
      WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ rhs.ofLp) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have hd_coord : ∀ i : Fin (m + 1), |d i| ≤ M * η := fun i ↦ by
    have hdi : d i = hessianDiagShift σ η i i * aStar σ 0 fStar u i := by
      simp only [d, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [hessianDiagShift_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hji.symm, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hdi, abs_mul]; exact (mul_le_mul (abs_hessianDiagShift_le hσ hη i)
      (abs_aStar_zero_le_two_mul hσ hf hu0 i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd_le : ‖d‖ ≤ M * η * Real.sqrt (m + 1) := by
    simpa [Nat.cast_add, Nat.cast_one, mul_comm, mul_assoc, mul_left_comm] using
      norm_le_sqrt_mul_of_coord_le d (mul_nonneg hM hη) hd_coord
  have hrhs : ‖rhs‖ ≤ 2 * M * η * Real.sqrt (m + 1) :=
    (norm_sub_le _ _).trans (by linarith [norm_corrVec_sub_zero_le hσ hη hf u, hd_le])
  have hgap := neuronGap_pos_of_mem_validPosSet hη hu
  rw [hinv]; exact (norm_hessianMat_inv_mulVec_le hσ hη hu rhs).trans
    ((mul_le_mul_of_nonneg_left hrhs (by positivity)).trans_eq (by ring))

/-! ## 3. Section 4.2 Exact Formulas and Decoupled Loss -/

private lemma exists_fin_bracket {N : ℕ} {p : Fin (N + 1) → ℝ} {v : ℝ}
    (h0 : p 0 ≤ v) (hlast : v < p (Fin.last N)) :
    ∃ k : Fin N, p k.castSucc ≤ v ∧ v < p k.succ := by
  classical
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun j ↦ p j ≤ v
  let jmax := S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hjmax_le : p jmax ≤ v := (Finset.mem_filter.mp (S.max'_mem _)).2
  obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr
    fun hl : jmax = Fin.last N ↦ by rw [hl] at hjmax_le; linarith
  refine ⟨k, hk ▸ hjmax_le, ?_⟩; by_contra hle; push Not at hle
  have hle_max : k.succ ≤ k.castSucc := by rw [hk]; exact S.le_max' k.succ (by simp [S, hle])
  exact absurd hle_max (not_le_of_gt Fin.castSucc_lt_succ)

private lemma injective_of_mem_validPosSet_zero {m : ℕ} {u : PosVec m} (hu : u ∈ validPosSet 0) :
    Function.Injective (fun j : Fin m ↦ u j) := fun j₁ j₂ heq ↦ by
  have hk := (strictMono_sortedGrid hu).injective (by
    simpa only [sortedGrid_castSucc_succ, Equiv.apply_symm_apply] using heq :
      sortedGrid u ((sortedPosPerm u).symm j₁).castSucc.succ =
        sortedGrid u ((sortedPosPerm u).symm j₂).castSucc.succ)
  exact (sortedPosPerm u).symm.injective
    (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hk))

private lemma not_mem_Ioo_sortedGrid {m : ℕ} {u : PosVec m} (hu : u ∈ validPosSet 0)
    (k : Fin (m + 1)) (j : Fin m) :
    ¬ (sortedGrid u k.castSucc < u j ∧ u j < sortedGrid u k.succ) := by
  rintro ⟨h1, h2⟩
  rw [show u j = sortedGrid u ((sortedPosPerm u).symm j).castSucc.succ by simp] at h1 h2
  have hlt1 := (strictMono_sortedGrid hu).lt_iff_lt.mp h1
  have hlt2 := (strictMono_sortedGrid hu).lt_iff_lt.mp h2
  simp [Fin.lt_def] at hlt1 hlt2; omega

private lemma exists_other_neuron_in_piece {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) (r : Fin n) (c : ℝ) :
    ∃ j₀ : Fin m, targetBreakpoints hf r.castSucc ≤ u j₀ ∧
      u j₀ ≤ targetBreakpoints hf r.succ ∧ u j₀ ≠ c := by
  by_contra hnone; push Not at hnone
  have hle : pieceNeuronCount hf u r ≤ 1 := by
    rw [pieceNeuronCount_apply, Finset.card_le_one]; intro j₁ hj₁ j₂ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact injective_of_mem_validPosSet_zero hu
      ((hnone j₁ hj₁.1 hj₁.2).trans (hnone j₂ hj₂.1 hj₂.2).symm)
  linarith [hcnt r]

private lemma sortedGrid_interval_dichotomy {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) (k : Fin (m + 1)) :
    (∃ r : Fin n, targetBreakpoints hf r.castSucc ≤ sortedGrid u k.castSucc ∧
      sortedGrid u k.succ ≤ targetBreakpoints hf r.succ) ∨
    (∃ i : Fin (n + 1), ∃ (_ : 0 < i.1) (_ : i.1 < n),
      targetBreakpoints hf ⟨i.1 - 1, by omega⟩ < sortedGrid u k.castSucc ∧
      sortedGrid u k.castSucc < targetBreakpoints hf i ∧
      targetBreakpoints hf i < sortedGrid u k.succ ∧
      sortedGrid u k.succ < targetBreakpoints hf ⟨i.1 + 1, by omega⟩) := by
  let v := targetBreakpoints hf; let a := sortedGrid u k.castSucc; let b := sortedGrid u k.succ
  have huc := (mem_validPosSet_iff.mp hu).1
  obtain ⟨r, hra, har_lt⟩ := exists_fin_bracket (p := v) (v := a)
    (by simpa [v, targetBreakpoints_zero hf] using (sortedGrid_mem_Icc huc k.castSucc).1)
    (by rw [show v (Fin.last n) = 1 from targetBreakpoints_last hf]
        exact (strictMono_sortedGrid hu k.castSucc_lt_succ).trans_le
          (sortedGrid_mem_Icc huc k.succ).2)
  rcases le_or_gt b (v r.succ) with hbr | hrb
  · exact Or.inl ⟨r, hra, hbr⟩
  · have hr1_lt : r.1 + 1 < n := by
      by_contra hge
      rw [show r.succ = Fin.last n from Fin.ext (by simp; omega),
        show v (Fin.last n) = 1 from targetBreakpoints_last hf] at hrb
      linarith [(sortedGrid_mem_Icc huc k.succ).2]
    have hra_lt : v r.castSucc < a := lt_of_le_of_ne hra fun heq ↦ by
      obtain ⟨j, hj1, hj2, hjne⟩ := exists_other_neuron_in_piece hf hu hcnt r a
      exact not_mem_Ioo_sortedGrid hu k j
        ⟨lt_of_le_of_ne (heq.symm.trans_le hj1) hjne.symm, hj2.trans_lt hrb⟩
    let r' : Fin n := ⟨r.1 + 1, hr1_lt⟩
    have hbr'_lt : b < v r'.succ := by
      by_contra hle; push Not at hle
      obtain ⟨j, hj1, hj2, hjne⟩ := exists_other_neuron_in_piece hf hu hcnt r' b
      exact not_mem_Ioo_sortedGrid hu k j
        ⟨har_lt.trans_le hj1, lt_of_le_of_ne (hj2.trans hle) hjne⟩
    exact Or.inr ⟨r.succ, Nat.succ_pos _, hr1_lt, by convert hra_lt using 2; ext; simp,
      har_lt, hrb, by convert hbr'_lt using 2; ext; simp [r']⟩

/-- Interval average on a grid subinterval contained in a single piece equals the piece value. -/
theorem sortedIntervalAvg_of_subset_piece {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    {k : Fin (m + 1)} {r : Fin n} (h1 : targetBreakpoints hf r.castSucc ≤ sortedGrid u k.castSucc)
    (h2 : sortedGrid u k.succ ≤ targetBreakpoints hf r.succ) :
    sortedIntervalAvg fStar u k = targetPieceVal hf r := by
  have hlt := strictMono_sortedGrid hu k.castSucc_lt_succ
  have hne : sortedGrid u k.succ - sortedGrid u k.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [sortedIntervalAvg_apply, intervalIntegral_congr_Ioo hlt.le
      (g := fun _ ↦ targetPieceVal hf r)
      (fun x hx ↦ apply_eq_targetPieceVal hf r ⟨h1.trans_lt hx.1, hx.2.trans_le h2⟩),
    intervalIntegral.integral_const, smul_eq_mul]; field_simp [hne]

/-- Explicit Section 4.2 average on a flanking interval $(p_k, p_{k+1})$ containing a single
interior breakpoint $v_i$. -/
theorem sortedIntervalAvg_flank {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    {k : Fin (m + 1)} {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n)
    (h1 : targetBreakpoints hf ⟨i.1 - 1, by omega⟩ ≤ sortedGrid u k.castSucc)
    (h2 : sortedGrid u k.castSucc < targetBreakpoints hf i)
    (h3 : targetBreakpoints hf i < sortedGrid u k.succ)
    (h4 : sortedGrid u k.succ ≤ targetBreakpoints hf ⟨i.1 + 1, by omega⟩) :
    sortedIntervalAvg fStar u k =
      ((targetBreakpoints hf i - sortedGrid u k.castSucc) /
        (sortedGrid u k.succ - sortedGrid u k.castSucc)) * targetPieceVal hf ⟨i.1 - 1, by omega⟩ +
      ((sortedGrid u k.succ - targetBreakpoints hf i) /
        (sortedGrid u k.succ - sortedGrid u k.castSucc)) * targetPieceVal hf ⟨i.1, hin⟩ := by
  let a := sortedGrid u k.castSucc; let b := sortedGrid u k.succ; let v := targetBreakpoints hf i
  let iL : Fin n := ⟨i.1 - 1, by omega⟩; let iR : Fin n := ⟨i.1, hin⟩
  have huc := (mem_validPosSet_iff.mp hu).1
  have hint := intervalIntegrable_of_mem_piecewiseConstantClass hf
  have hsp := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_subinterval hint (sortedGrid_mem_Icc huc _).1 h2.le
      (targetBreakpoints_mem_Icc hf _).2)
    (intervalIntegrable_subinterval hint (targetBreakpoints_mem_Icc hf _).1 h3.le
      (sortedGrid_mem_Icc huc _).2)).symm
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (h2.trans h3).ne'
  rw [sortedIntervalAvg_apply]; change (b - a)⁻¹ * ∫ x in a..b, fStar x = _
  rw [hsp, intervalIntegral_congr_Ioo h2.le (g := fun _ ↦ targetPieceVal hf iL) (fun x hx ↦
      apply_eq_targetPieceVal hf iL ⟨h1.trans_lt hx.1, by convert hx.2; ext; simp [iL]; omega⟩),
    intervalIntegral_congr_Ioo h3.le (g := fun _ ↦ targetPieceVal hf iR) (fun x hx ↦
      apply_eq_targetPieceVal hf iR
        ⟨hx.1, hx.2.trans_le (by convert h4 using 2; ext; simp [iR])⟩),
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  dsimp only [a, b, v, iL, iR] at hne ⊢; field_simp [hne]

private lemma sortedGrid_prev_of_piece {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) (iL : Fin n) {j : Fin m}
    (hmax : ∀ j₀ : Fin m, u j₀ ≤ targetBreakpoints hf iL.succ → u j₀ ≤ u j) :
    targetBreakpoints hf iL.castSucc ≤
      sortedGrid u ((sortedPosPerm u).symm j).castSucc.castSucc := by
  obtain ⟨j₀, hj₀1, hj₀2, hj₀_ne⟩ := exists_other_neuron_in_piece hf hu hcnt iL (u j)
  have hr₀ := sortedPosPerm_symm_lt u (lt_of_le_of_ne (hmax j₀ hj₀2) hj₀_ne)
  exact hj₀1.trans (le_trans (by simp) ((strictMono_sortedGrid hu).monotone
    (Fin.le_def.mpr (by simp; omega) : ((sortedPosPerm u).symm j₀).castSucc.succ ≤
      ((sortedPosPerm u).symm j).castSucc.castSucc)))

private lemma sortedGrid_next_of_piece {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) (iR : Fin n) {k : Fin m}
    (hmin : ∀ k₀ : Fin m, targetBreakpoints hf iR.castSucc ≤ u k₀ → u k ≤ u k₀) :
    sortedGrid u ((sortedPosPerm u).symm k).succ.succ ≤ targetBreakpoints hf iR.succ := by
  obtain ⟨k₀, hk₀1, hk₀2, hk₀_ne⟩ := exists_other_neuron_in_piece hf hu hcnt iR (u k)
  have hrk := sortedPosPerm_symm_lt u (lt_of_le_of_ne (hmin k₀ hk₀1) hk₀_ne.symm)
  have hle : sortedGrid u ((sortedPosPerm u).symm k).succ.succ ≤ u k₀ := by
    simpa using (strictMono_sortedGrid hu).monotone
      (Fin.le_def.mpr (by simp; omega) : ((sortedPosPerm u).symm k).succ.succ ≤
        ((sortedPosPerm u).symm k₀).castSucc.succ)
  exact hle.trans hk₀2

private lemma exists_rightFlank_gt {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) {i : Fin (n + 1)} (hin : i.1 < n)
    (hL : leftFlankPos u (targetBreakpoints hf i) < targetBreakpoints hf i) :
    ∃ k : Fin m, u k = rightFlankPos u (targetBreakpoints hf i) ∧
      targetBreakpoints hf i < u k := by
  obtain ⟨k₀, hk₀1, _⟩ :=
    exists_other_neuron_in_piece hf hu hcnt ⟨i.1, hin⟩ (targetBreakpoints hf i - 1)
  obtain ⟨k, hk_eq, hk_ge, _⟩ := exists_eq_rightFlankPos (x := targetBreakpoints hf i) ⟨k₀, hk₀1⟩
  refine ⟨k, hk_eq, lt_of_le_of_ne hk_ge fun heq ↦ ?_⟩
  obtain ⟨_, hj₀_eq, _, hj₀_max⟩ :=
    exists_eq_leftFlankPos (x := targetBreakpoints hf i) ⟨k, heq.symm.le⟩
  linarith [hj₀_max k heq.symm.le]

private lemma exists_leftFlank_lt {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hR : targetBreakpoints hf i < rightFlankPos u (targetBreakpoints hf i)) :
    ∃ j : Fin m, u j = leftFlankPos u (targetBreakpoints hf i) ∧
      u j < targetBreakpoints hf i := by
  let iL : Fin n := ⟨i.1 - 1, by omega⟩
  have hiL_succ : iL.succ = i := Fin.ext (by simp [iL]; omega)
  obtain ⟨j₀, _, hj₀2, _⟩ :=
    exists_other_neuron_in_piece hf hu hcnt iL (targetBreakpoints hf i + 1)
  obtain ⟨j, hj_eq, hj_le, _⟩ :=
    exists_eq_leftFlankPos (x := targetBreakpoints hf i) ⟨j₀, hiL_succ ▸ hj₀2⟩
  refine ⟨j, hj_eq, lt_of_le_of_ne hj_le fun heq ↦ ?_⟩
  obtain ⟨_, hk₀_eq, _, hk₀_min⟩ :=
    exists_eq_rightFlankPos (x := targetBreakpoints hf i) ⟨j, heq.symm.le⟩
  linarith [hk₀_min j heq.symm.le]

private lemma flank_grid_setup {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) {j k : Fin m} (hj_eq : u j = leftFlankPos u (targetBreakpoints hf i))
    (hj_lt : u j < targetBreakpoints hf i)
    (hk_eq : u k = rightFlankPos u (targetBreakpoints hf i))
    (hk_gt : targetBreakpoints hf i < u k) :
    ((sortedPosPerm u).symm k).1 = ((sortedPosPerm u).symm j).1 + 1 ∧
      sortedIntervalAvg fStar u ((sortedPosPerm u).symm j).castSucc =
        targetPieceVal hf ⟨i.1 - 1, by omega⟩ ∧
      sortedIntervalAvg fStar u ((sortedPosPerm u).symm j).succ =
        ((targetBreakpoints hf i - u j) / (u k - u j)) * targetPieceVal hf ⟨i.1 - 1, by omega⟩ +
        ((u k - targetBreakpoints hf i) / (u k - u j)) * targetPieceVal hf ⟨i.1, hin⟩ ∧
      sortedIntervalAvg fStar u ((sortedPosPerm u).symm k).succ =
        targetPieceVal hf ⟨i.1, hin⟩ := by
  let v := targetBreakpoints hf i; let iL : Fin n := ⟨i.1 - 1, by omega⟩
  let iR : Fin n := ⟨i.1, hin⟩; have hiL_succ : iL.succ = i := Fin.ext (by simp [iL]; omega)
  have hiR_cast : iR.castSucc = i := Fin.ext rfl
  obtain ⟨_, hj'_eq, _, hj_max⟩ := exists_eq_leftFlankPos (x := v) ⟨j, hj_lt.le⟩
  obtain ⟨_, hk'_eq, _, hk_min⟩ := exists_eq_rightFlankPos (x := v) ⟨k, hk_gt.le⟩
  rw [hj'_eq, ← hj_eq] at hj_max; rw [hk'_eq, ← hk_eq] at hk_min
  let r := (sortedPosPerm u).symm j; let rk := (sortedPosPerm u).symm k
  have hadj : rk.1 = r.1 + 1 := by
    refine le_antisymm ?_ (sortedPosPerm_symm_lt u (hj_lt.trans hk_gt))
    by_contra hgt; push Not at hgt; let jmid := sortedPosPerm u ⟨r.1 + 1, by omega⟩
    have h1 : u j < u jmid := by
      simpa [jmid, r] using (strictMono_sortedGrid hu)
        (Fin.lt_def.mpr (by simp) : r.castSucc.succ < (⟨r.1 + 1, by omega⟩ : Fin m).castSucc.succ)
    have h2 : u jmid < u k := by
      simpa [jmid, rk] using (strictMono_sortedGrid hu)
        (Fin.lt_def.mpr (by simp; omega) :
          (⟨r.1 + 1, by omega⟩ : Fin m).castSucc.succ < rk.castSucc.succ)
    have hv_lt : v < u jmid := lt_of_not_ge fun hle ↦ by linarith [hj_max jmid hle]
    linarith [hk_min jmid hv_lt.le]
  have hr_eq : sortedPosPerm u r = j := (sortedPosPerm u).apply_symm_apply j
  have hrk_eq : sortedPosPerm u rk = k := (sortedPosPerm u).apply_symm_apply k
  have hprev := sortedGrid_prev_of_piece hf hu hcnt iL fun j₀ hj₀ ↦
    hj_max j₀ (by dsimp only [v]; rw [← hiL_succ]; exact hj₀)
  have hnext := sortedGrid_next_of_piece hf hu hcnt iR fun k₀ hk₀ ↦
    hk_min k₀ (by dsimp only [v]; rw [← hiR_cast]; exact hk₀)
  have hL := sortedIntervalAvg_of_subset_piece hf hu hprev
    (by simpa [r, hr_eq, hiL_succ] using hj_lt.le)
  have hR := sortedIntervalAvg_of_subset_piece hf hu
    (by simpa [rk, hrk_eq, hiR_cast] using hk_gt.le) hnext
  have hgL : sortedGrid u r.succ.castSucc = u j := by simp [r, hr_eq]
  have hgR : sortedGrid u r.succ.succ = u k := by
    rw [show r.succ.succ = rk.castSucc.succ from Fin.ext (by simp [r, rk, hadj]),
      sortedGrid_castSucc_succ, hrk_eq]
  have hM := sortedIntervalAvg_flank hf hu hi0 hin (k := r.succ)
    (by rw [show (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) = iL.castSucc from rfl, ← Fin.succ_castSucc]
        exact hprev.trans ((strictMono_sortedGrid hu).monotone r.castSucc.castSucc_le_succ))
    (hgL ▸ hj_lt) (hgR ▸ hk_gt)
    (by rw [show (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = iR.succ from rfl]
        exact ((strictMono_sortedGrid hu).monotone
          (Fin.le_def.mpr (by simp [r, rk, hadj]) : r.succ.succ ≤ rk.succ.succ)).trans hnext)
  rw [hgL, hgR] at hM; exact ⟨hadj, hL, hM, hR⟩

/-- Under Section 4.2 assumptions, every neuron not flanking an interior target discontinuity
receives zero Heaviside weight: $(a_0^*(u))_j = 0$. -/
theorem aStar_zero_eq_zero_of_not_flank {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u : PosVec m} (hu : u ∈ validPosSet 0) {j : Fin m}
    (hnot : ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      u j ≠ leftFlankPos u (targetBreakpoints hf i) ∧
        u j ≠ rightFlankPos u (targetBreakpoints hf i)) :
    aStar σ 0 fStar u j.succ = 0 := by
  have hint := intervalIntegrable_of_mem_piecewiseConstantClass hf
  have h01 := coord_mem_Ioo_zero_one hu j
  have hnot_range : u j ∉ range (targetBreakpoints hf) := by
    rintro ⟨i, hi⟩
    have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ by
      have : i = 0 := Fin.ext h; rw [this, targetBreakpoints_zero hf] at hi; linarith [h01.1]
    have hin : i.1 < n := lt_of_le_of_ne (Fin.is_le i) fun h ↦ by
      have : i = Fin.last n := Fin.ext h; rw [this, targetBreakpoints_last hf] at hi
      linarith [h01.2]
    obtain ⟨_, hj₀_eq, hj₀_le, hj₀_max⟩ :=
      exists_eq_leftFlankPos (x := targetBreakpoints hf i) ⟨j, hi.symm.le⟩
    exact (hnot i hi0 hin).1 (le_antisymm (hj₀_eq ▸ hj₀_max j hi.symm.le) (hj₀_eq ▸ hi ▸ hj₀_le))
  obtain ⟨r, hxr⟩ :=
    exists_mem_Ioo_of_not_mem_range_targetBreakpoints hf ⟨h01.1.le, h01.2.le⟩ hnot_range
  let k := (sortedPosPerm u).symm j
  have hk_eq : sortedPosPerm u k = j := (sortedPosPerm u).apply_symm_apply j
  have hleft : targetBreakpoints hf r.castSucc ≤ sortedGrid u k.castSucc.castSucc := by
    by_contra hlt; push Not at hlt
    have hr0 : 0 < r.castSucc.1 := Nat.pos_of_ne_zero fun h ↦ by
      have : r.castSucc = 0 := Fin.ext h; rw [this, targetBreakpoints_zero hf] at hlt
      linarith [(sortedGrid_mem_Icc (mem_validPosSet_iff.mp hu).1 k.castSucc.castSucc).1]
    obtain ⟨j₀, hj₀_eq, hj₀_ge, hj₀_min⟩ := exists_eq_rightFlankPos ⟨j, hxr.1.le⟩
    rcases eq_or_lt_of_le (hj₀_min j hxr.1.le) with h | h
    · exact (hnot r.castSucc hr0 r.isLt).2 (h ▸ hj₀_eq)
    · exact not_mem_Ioo_sortedGrid hu k.castSucc j₀
        ⟨hlt.trans_le hj₀_ge, by rwa [sortedGrid_castSucc_succ, hk_eq]⟩
  have hright : sortedGrid u k.succ.succ ≤ targetBreakpoints hf r.succ := by
    by_contra hlt; push Not at hlt
    have hrn : r.succ.1 < n := lt_of_le_of_ne (Fin.is_le r.succ) fun h ↦ by
      have : r.succ = Fin.last n := Fin.ext h; rw [this, targetBreakpoints_last hf] at hlt
      linarith [(sortedGrid_mem_Icc (mem_validPosSet_iff.mp hu).1 k.succ.succ).2]
    obtain ⟨j₀, hj₀_eq, hj₀_le, hj₀_max⟩ := exists_eq_leftFlankPos ⟨j, hxr.2.le⟩
    rcases eq_or_lt_of_le (hj₀_max j hxr.2.le) with h | h
    · exact (hnot r.succ (Nat.succ_pos _) hrn).1 (h.symm ▸ hj₀_eq)
    · exact not_mem_Ioo_sortedGrid hu k.succ j₀
        ⟨by rwa [sortedGrid_succ_castSucc, hk_eq], hj₀_le.trans_lt hlt⟩
  have h1 := sortedIntervalAvg_of_subset_piece hf hu (k := k.castSucc) hleft
    (by simpa [hk_eq] using hxr.2.le)
  have h2 := sortedIntervalAvg_of_subset_piece hf hu (k := k.succ)
    (by simpa [hk_eq] using hxr.1.le) hright
  rw [← hk_eq, aStar_zero_sorted_succ hσ hint hu k, h1, h2, sub_self]

/-- Section 4.2 left flanking neuron weight formula. -/
theorem aStar_zero_leftFlank {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u : PosVec m} (hu : u ∈ validPosSet 0) (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r)
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n)
    {j : Fin m} (hj_eq : u j = leftFlankPos u (targetBreakpoints hf i))
    (hj_lt : u j < targetBreakpoints hf i) :
    aStar σ 0 fStar u j.succ =
      ((rightFlankPos u (targetBreakpoints hf i) - targetBreakpoints hf i) /
        (rightFlankPos u (targetBreakpoints hf i) - u j)) *
        (targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩) := by
  have hint := intervalIntegrable_of_mem_piecewiseConstantClass hf
  obtain ⟨k, hk_eq, hk_gt⟩ := exists_rightFlank_gt hf hu hcnt hin (hj_eq ▸ hj_lt)
  obtain ⟨_, hL, hM, _⟩ := flank_grid_setup hf hu hcnt hi0 hin hj_eq hj_lt hk_eq hk_gt
  let r := (sortedPosPerm u).symm j
  have hr : sortedPosPerm u r = j := (sortedPosPerm u).apply_symm_apply j
  rw [show aStar σ 0 fStar u j.succ = aStar σ 0 fStar u (sortedPosPerm u r).succ by rw [hr],
    aStar_zero_sorted_succ hσ hint hu r, hM, hL, ← hk_eq]
  have hne : u k - u j ≠ 0 := sub_ne_zero.mpr (hj_lt.trans hk_gt).ne'; field_simp [hne]; ring

/-- Section 4.2 right flanking neuron weight formula. -/
theorem aStar_zero_rightFlank {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u : PosVec m} (hu : u ∈ validPosSet 0) (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r)
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n)
    {k : Fin m} (hk_eq : u k = rightFlankPos u (targetBreakpoints hf i))
    (hk_gt : targetBreakpoints hf i < u k) :
    aStar σ 0 fStar u k.succ =
      ((targetBreakpoints hf i - leftFlankPos u (targetBreakpoints hf i)) /
        (u k - leftFlankPos u (targetBreakpoints hf i))) *
        (targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩) := by
  have hint := intervalIntegrable_of_mem_piecewiseConstantClass hf
  obtain ⟨j, hj_eq, hj_lt⟩ := exists_leftFlank_lt hf hu hcnt hi0 (hk_eq ▸ hk_gt)
  obtain ⟨hadj, _, hM, hR⟩ := flank_grid_setup hf hu hcnt hi0 hin hj_eq hj_lt hk_eq hk_gt
  let rk := (sortedPosPerm u).symm k
  have hrk : sortedPosPerm u rk = k := (sortedPosPerm u).apply_symm_apply k
  have hsucc : ((sortedPosPerm u).symm j).succ = rk.castSucc := Fin.ext (by simp [rk, hadj])
  rw [show aStar σ 0 fStar u k.succ = aStar σ 0 fStar u (sortedPosPerm u rk).succ by rw [hrk],
    aStar_zero_sorted_succ hσ hint hu rk, hR, ← hsucc, hM, ← hj_eq]
  have hne : u k - u j ≠ 0 := sub_ne_zero.mpr (hj_lt.trans hk_gt).ne'; field_simp [hne]; ring

/-- Section 4.2 exact weight when a neuron lies on an interior discontinuity $v_i$. -/
theorem aStar_zero_eq_breakpoint {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u : PosVec m} (hu : u ∈ validPosSet 0) (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r)
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n)
    {j : Fin m} (hj : u j = targetBreakpoints hf i) :
    aStar σ 0 fStar u j.succ =
      targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩ := by
  have hint := intervalIntegrable_of_mem_piecewiseConstantClass hf
  let r := (sortedPosPerm u).symm j
  have hr_eq : sortedPosPerm u r = j := (sortedPosPerm u).apply_symm_apply j
  let iL : Fin n := ⟨i.1 - 1, by omega⟩; let iR : Fin n := ⟨i.1, hin⟩
  have hprev := sortedGrid_prev_of_piece hf hu hcnt iL fun j₀ hj₀ ↦ by
    rw [hj]; exact hj₀.trans_eq (congrArg (targetBreakpoints hf) (Fin.ext (by simp [iL]; omega)))
  have hnext := sortedGrid_next_of_piece hf hu hcnt iR fun k₀ hk₀ ↦ hj ▸ hk₀
  have hL := sortedIntervalAvg_of_subset_piece hf hu hprev (by
    simpa [r, hr_eq, hj] using le_of_eq (congrArg (targetBreakpoints hf)
      (Fin.ext (by simp [iL]; omega))))
  have hR := sortedIntervalAvg_of_subset_piece hf hu (by simp [r, hr_eq, hj, iR]) hnext
  rw [← hr_eq, aStar_zero_sorted_succ hσ hint hu r, hL, hR]

private lemma sortedGrid_eq_flankPos_of_Ioo {m : ℕ} {u : PosVec m} (hu : u ∈ validPosSet 0)
    {k : Fin (m + 1)} {v : ℝ} (ha0 : 0 < sortedGrid u k.castSucc)
    (h2 : sortedGrid u k.castSucc < v) (h3 : v < sortedGrid u k.succ)
    (hb1 : sortedGrid u k.succ < 1) :
    sortedGrid u k.castSucc = leftFlankPos u v ∧ sortedGrid u k.succ = rightFlankPos u v := by
  refine ⟨?_, ?_⟩
  · rcases fin_succ_succ_cases k.castSucc with h0 | ⟨j_idx, hj_idx⟩ | hlast
    · rw [h0, sortedGrid_zero] at ha0; linarith
    · have hj_le : u (sortedPosPerm u j_idx) ≤ v := by
        rw [← sortedGrid_castSucc_succ, ← hj_idx]; exact h2.le
      obtain ⟨jL, hjL_eq, hjL_le, hjL_max⟩ :=
        exists_eq_leftFlankPos ⟨sortedPosPerm u j_idx, hj_le⟩
      rw [hj_idx, sortedGrid_castSucc_succ, ← hjL_eq]
      refine le_antisymm (hjL_max _ hj_le) ?_
      by_contra hlt; push Not at hlt
      rw [← sortedGrid_castSucc_succ, ← hj_idx] at hlt
      exact not_mem_Ioo_sortedGrid hu k jL ⟨hlt, hjL_le.trans_lt h3⟩
    · exact absurd hlast (Fin.castSucc_lt_last k).ne
  · rcases fin_succ_succ_cases k.succ with h0 | ⟨j_idx, hj_idx⟩ | hlast
    · exact absurd h0 (Fin.succ_ne_zero _)
    · have hj_ge : v ≤ u (sortedPosPerm u j_idx) := by
        rw [← sortedGrid_castSucc_succ, ← hj_idx]; exact h3.le
      obtain ⟨jR, hjR_eq, hjR_ge, hjR_min⟩ :=
        exists_eq_rightFlankPos ⟨sortedPosPerm u j_idx, hj_ge⟩
      rw [hj_idx, sortedGrid_castSucc_succ, ← hjR_eq]
      refine le_antisymm ?_ (hjR_min _ hj_ge)
      by_contra hlt; push Not at hlt
      rw [← sortedGrid_castSucc_succ, ← hj_idx] at hlt
      exact not_mem_Ioo_sortedGrid hu k jR ⟨h2.trans_le hjR_ge, hlt⟩
    · rw [hlast, sortedGrid_last] at hb1; linarith

private lemma flank_piece_sq_integral {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    {k : Fin (m + 1)} {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n)
    (h1 : targetBreakpoints hf ⟨i.1 - 1, by omega⟩ < sortedGrid u k.castSucc)
    (h2 : sortedGrid u k.castSucc < targetBreakpoints hf i)
    (h3 : targetBreakpoints hf i < sortedGrid u k.succ)
    (h4 : sortedGrid u k.succ < targetBreakpoints hf ⟨i.1 + 1, by omega⟩)
    (hsq : IntervalIntegrable (fun x ↦ (fStar x - sortedIntervalAvg fStar u k) ^ 2)
      volume (sortedGrid u k.castSucc) (sortedGrid u k.succ)) :
    ∫ x in (sortedGrid u k.castSucc)..(sortedGrid u k.succ),
      (fStar x - sortedIntervalAvg fStar u k) ^ 2 =
    ((targetBreakpoints hf i - leftFlankPos u (targetBreakpoints hf i)) *
      (rightFlankPos u (targetBreakpoints hf i) - targetBreakpoints hf i) /
      (rightFlankPos u (targetBreakpoints hf i) - leftFlankPos u (targetBreakpoints hf i))) *
      (targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩) ^ 2 := by
  obtain ⟨huL, huR⟩ := sortedGrid_eq_flankPos_of_Ioo hu
    (lt_of_le_of_lt (targetBreakpoints_mem_Icc hf _).1 h1) h2 h3
    (lt_of_lt_of_le h4 (targetBreakpoints_mem_Icc hf _).2)
  let a := sortedGrid u k.castSucc; let b := sortedGrid u k.succ; let v := targetBreakpoints hf i
  let fL := targetPieceVal hf ⟨i.1 - 1, by omega⟩; let fR := targetPieceVal hf ⟨i.1, hin⟩
  have havg := sortedIntervalAvg_flank hf hu hi0 hin h1.le h2 h3 h4.le
  have hne' : b - a ≠ 0 := sub_ne_zero.mpr (h2.trans h3).ne'
  have hdiffL : fL - sortedIntervalAvg fStar u k = -((b - v) / (b - a) * (fR - fL)) := by
    rw [havg]; dsimp only [a, b, v, fL, fR] at hne' ⊢; field_simp [hne']; ring
  have hdiffR : fR - sortedIntervalAvg fStar u k = ((v - a) / (b - a)) * (fR - fL) := by
    rw [havg]; dsimp only [a, b, v, fL, fR] at hne' ⊢; field_simp [hne']; ring
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_subinterval hsq le_rfl h2.le h3.le)
    (intervalIntegrable_subinterval hsq h2.le h3.le le_rfl)).symm
  rw [hsplit, intervalIntegral_congr_Ioo h2.le
      (g := fun _ ↦ (((b - v) / (b - a)) * (fR - fL)) ^ 2) (fun x hx ↦ by
        rw [apply_eq_targetPieceVal hf ⟨i.1 - 1, by omega⟩
            ⟨h1.le.trans_lt hx.1, by convert hx.2; ext; simp; omega⟩, hdiffL, neg_sq]),
    intervalIntegral_congr_Ioo h3.le (g := fun _ ↦ (((v - a) / (b - a)) * (fR - fL)) ^ 2)
      (fun x hx ↦ by
        rw [apply_eq_targetPieceVal hf ⟨i.1, hin⟩
            ⟨hx.1, hx.2.trans_le (by convert h4.le using 2; ext; simp)⟩, hdiffR]),
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
    ← huL, ← huR]
  dsimp only [a, b, v, fL, fR] at hne' ⊢; field_simp [hne']; ring

/-- Section 4.2 decoupled local loss formula (`\label{eq:fast-slow-loss}`, `main.tex:345`). -/
theorem loss_aStar_zero_eq {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u : PosVec m} (hu : u ∈ validPosSet 0) (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r)
    (hne : ∀ (i : Fin (n + 1)) (j : Fin m), u j ≠ targetBreakpoints hf i) :
    loss σ 0 fStar (aStar σ 0 fStar u) u =
      (1 / 2 : ℝ) * ∑ r : Fin (n - 1),
        let v := targetBreakpoints hf ⟨r.1 + 1, by omega⟩
        let uL := leftFlankPos u v; let uR := rightFlankPos u v
        ((v - uL) * (uR - v) / (uR - uL)) *
          (targetPieceVal hf ⟨r.1 + 1, by omega⟩ - targetPieceVal hf ⟨r.1, by omega⟩) ^ 2 := by
  classical
  have hmono := strictMono_sortedGrid hu; have huc := (mem_validPosSet_iff.mp hu).1
  have hint := intervalIntegrable_of_mem_piecewiseConstantClass hf
  have hint2 := intervalIntegrable_sq_of_mem_piecewiseConstantClass hf
  have hsq_int : ∀ k : Fin (m + 1), IntervalIntegrable
      (fun x ↦ (fStar x - sortedIntervalAvg fStar u k) ^ 2)
      volume (sortedGrid u k.castSucc) (sortedGrid u k.succ) := fun k ↦ by
    have hsub : uIcc (sortedGrid u k.castSucc) (sortedGrid u k.succ) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (hmono.monotone k.castSucc_le_succ), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (sortedGrid_mem_Icc huc k.castSucc).1 (sortedGrid_mem_Icc huc k.succ).2
    let A := sortedIntervalAvg fStar u k
    exact (show (fun x ↦ (fStar x - A) ^ 2) = fun x ↦ fStar x ^ 2 - 2 * A * fStar x + A ^ 2 from
      by ext x; ring) ▸ ((hint2.mono_set hsub).sub ((hint.mono_set hsub).const_mul (2 * A))).add
        intervalIntegrable_const
  have hsum_int := (sum_intervalIntegral_fin
    (f := fun x ↦ (fStar x - evalNet σ 0 (aStar σ 0 fStar u) u x) ^ 2) (sortedGrid u) fun k ↦
    intervalIntegrable_congr_Ioo (hmono.monotone k.castSucc_le_succ)
      (fun x hx ↦ by rw [evalNet_aStar_zero_eq_avg hσ hint hu k hx]) (hsq_int k)).2
  rw [sortedGrid_zero, sortedGrid_last] at hsum_int
  let pieceErr : Fin (n - 1) → ℝ := fun r ↦
    let v := targetBreakpoints hf ⟨r.1 + 1, by omega⟩
    let uL := leftFlankPos u v; let uR := rightFlankPos u v
    ((v - uL) * (uR - v) / (uR - uL)) *
      (targetPieceVal hf ⟨r.1 + 1, by omega⟩ - targetPieceVal hf ⟨r.1, by omega⟩) ^ 2
  let P : Fin (m + 1) → Fin (n - 1) → Prop := fun k r ↦
    sortedGrid u k.castSucc < targetBreakpoints hf ⟨r.1 + 1, by omega⟩ ∧
      targetBreakpoints hf ⟨r.1 + 1, by omega⟩ < sortedGrid u k.succ
  have hk_eq : ∀ k : Fin (m + 1), ∫ x in (sortedGrid u k.castSucc)..(sortedGrid u k.succ),
      (fStar x - evalNet σ 0 (aStar σ 0 fStar u) u x) ^ 2 =
      ∑ r : Fin (n - 1), if P k r then pieceErr r else 0 := fun k ↦ by
    have hle := hmono.monotone k.castSucc_le_succ
    rw [intervalIntegral_congr_Ioo hle (g := fun x ↦ (fStar x - sortedIntervalAvg fStar u k) ^ 2)
      (fun x hx ↦ by rw [evalNet_aStar_zero_eq_avg hσ hint hu k hx])]
    rcases sortedGrid_interval_dichotomy hf hu hcnt k with
      ⟨r, hr1, hr2⟩ | ⟨i, hi0, hin, h1, h2, h3, h4⟩
    · rw [sortedIntervalAvg_of_subset_piece hf hu hr1 hr2,
        intervalIntegral_congr_Ioo hle (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
          rw [apply_eq_targetPieceVal hf r ⟨hr1.trans_lt hx.1, hx.2.trans_le hr2⟩,
            sub_self, sq, mul_zero]), intervalIntegral.integral_zero]; symm
      refine Finset.sum_eq_zero fun r' _ ↦ ite_eq_right_iff.mpr fun hP ↦ False.elim ?_
      rcases le_or_gt (r'.1 + 1) r.1 with hle' | hgt'
      · have := (strictMono_targetBreakpoints hf).monotone
          (Fin.le_def.mpr hle' : ⟨r'.1 + 1, by omega⟩ ≤ r.castSucc); linarith [hr1, hP.1]
      · have := (strictMono_targetBreakpoints hf).monotone
          (Fin.le_def.mpr (by simp; omega) : r.succ ≤ ⟨r'.1 + 1, by omega⟩); linarith [hr2, hP.2]
    · let r₀ : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
      have hr₀_eq : (⟨r₀.1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp [r₀]; omega)
      have huniq : ∀ r' : Fin (n - 1), P k r' → r' = r₀ := fun r' hP ↦ Fin.ext (by
        by_contra hne'
        rcases lt_or_gt_of_ne (show r'.1 + 1 ≠ i.1 by simp [r₀] at hne'; omega) with hlt | hgt
        · have := (strictMono_targetBreakpoints hf).monotone
            (Fin.le_def.mpr (by simp; omega) : ⟨r'.1 + 1, by omega⟩ ≤ ⟨i.1 - 1, by omega⟩)
          linarith [h1, hP.1]
        · have := (strictMono_targetBreakpoints hf).monotone
            (Fin.le_def.mpr (by simp; omega) : ⟨i.1 + 1, by omega⟩ ≤ ⟨r'.1 + 1, by omega⟩)
          linarith [h4, hP.2])
      rw [Finset.sum_eq_single r₀ (fun r' _ hr' ↦ ite_eq_right_iff.mpr fun hP ↦
          absurd (huniq r' hP) hr') (fun h ↦ absurd (Finset.mem_univ r₀) h),
        ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [P, hr₀_eq] using ⟨h2, h3⟩) h,
        flank_piece_sq_integral hf hu hi0 hin h1 h2 h3 h4 (hsq_int k)]
      simp only [pieceErr, hr₀_eq]; congr 2
      exact congrArg (targetPieceVal hf · - _) (Fin.ext (by simp [r₀]; omega))
  have hr_eq : ∀ r : Fin (n - 1),
      (∑ k : Fin (m + 1), if P k r then pieceErr r else 0) = pieceErr r := fun r ↦ by
    let i : Fin (n + 1) := ⟨r.1 + 1, by omega⟩; let v := targetBreakpoints hf i
    have hv01 : v ∈ Ioo (0 : ℝ) 1 :=
      ⟨targetBreakpoints_zero hf ▸ strictMono_targetBreakpoints hf (Fin.lt_def.mpr (by simp [i])),
       targetBreakpoints_last hf ▸ strictMono_targetBreakpoints hf
         (Fin.lt_def.mpr (by simp [i]; omega))⟩
    have hnot_grid : v ∉ range (sortedGrid u) := by
      rintro ⟨k, hk⟩; rcases fin_succ_succ_cases k with rfl | ⟨j_idx, rfl⟩ | rfl
      · rw [sortedGrid_zero] at hk; linarith [hv01.1]
      · rw [sortedGrid_castSucc_succ] at hk; exact hne i (sortedPosPerm u j_idx) hk
      · rw [sortedGrid_last] at hk; linarith [hv01.2]
    obtain ⟨k₀, hk₀_le, hk₀_gt⟩ := exists_fin_bracket (p := sortedGrid u) (v := v)
      (by simp [sortedGrid_zero, hv01.1.le]) (by simp [sortedGrid_last, hv01.2])
    have hPk₀ : P k₀ r := ⟨lt_of_le_of_ne hk₀_le fun h ↦ hnot_grid ⟨k₀.castSucc, h⟩, hk₀_gt⟩
    have huniq : ∀ k : Fin (m + 1), P k r → k = k₀ := fun k hPk ↦ Fin.ext (by
      by_contra hne'; rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have := hmono.monotone (Fin.le_def.mpr (by simp; omega) : k.succ ≤ k₀.castSucc)
        linarith [hPk.2, hPk₀.1]
      · have := hmono.monotone (Fin.le_def.mpr (by simp; omega) : k₀.succ ≤ k.castSucc)
        linarith [hPk₀.2, hPk.1])
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ ite_eq_right_iff.mpr fun hP ↦
        absurd (huniq k hP) hk) (fun h ↦ absurd (Finset.mem_univ k₀) h),
      ite_eq_left_iff.mpr fun h ↦ absurd hPk₀ h]
  rw [loss_apply, ← hsum_int]; congr 1; simp_rw [hk_eq]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ hr_eq r

/-! ## 4. Lemma 9 -/

private lemma sigmaEta_eq_one_of_add_div_two_lt {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 ≤ η) {c x : ℝ} (h : c + η / 2 < x) : sigmaEta σ η (x - c) = 1 := by
  rcases eq_or_lt_of_le hη with rfl | hp
  · rw [sigmaEta_zero, sigma0_of_gt_zero (by linarith)]
  · exact sigmaEta_eq_one_of_ge hσ hp (by linarith)

private lemma sigmaEta_eq_zero_of_lt_sub_div_two {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 ≤ η) {c x : ℝ} (h : x < c - η / 2) : sigmaEta σ η (x - c) = 0 := by
  rcases eq_or_lt_of_le hη with rfl | hp
  · rw [sigmaEta_zero, sigma0_of_lt_zero (by linarith)]
  · exact sigmaEta_eq_zero_of_le hσ hp (by linarith)

/-- Lemma 9 (`\label{lemma:final-error-at-convergence}`, `main.tex:935-953`): when $3\eta \le
\Delta v$ and every interior target breakpoint lies within distance $< \eta$ of some neuron of
$u \in \mathcal{U}_\eta$, the optimal $L^2$ squared approximation error is at most
$6 M^2 \eta n$. -/
theorem integral_sq_evalNet_aStar_sub_fStar_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (h3η : 3 * η ≤ Δv)
    (hnear : ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      ∃ j : Fin m, |u j - targetBreakpoints hf i| < η) :
    ∫ x in (0 : ℝ)..1, (evalNet σ η (aStar σ η fStar u) u x - fStar x) ^ 2 ≤
      6 * M ^ 2 * η * n := by
  classical
  have hM := nonneg_M_of_mem_pcc hf; have hn := pos_n_of_mem_pcc hf
  let v := targetBreakpoints hf; let fVal := targetPieceVal hf
  choose j_fn hj_fn using
    fun r : Fin (n - 1) ↦ hnear ⟨r.1 + 1, by omega⟩ (by simp) (by simp; omega)
  have hmono_u : Monotone (fun r : Fin (n - 1) ↦ u (j_fn r)) := fun r₁ r₂ hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact le_rfl
    · have hstep : Δv ≤ v ⟨r₁.1 + 2, by omega⟩ - v ⟨r₁.1 + 1, by omega⟩ :=
        targetBreakpoints_sub_ge hf ⟨r₁.1 + 1, by omega⟩
      have hle := (strictMono_targetBreakpoints hf).monotone (Fin.le_def.mpr (by simp; omega) :
        (⟨r₁.1 + 2, by omega⟩ : Fin (n + 1)) ≤ ⟨r₂.1 + 1, by omega⟩)
      linarith [(abs_sub_lt_iff.mp (hj_fn r₁)).1, (abs_sub_lt_iff.mp (hj_fn r₂)).2]
  let A : Fin (n - 1 + 1) → ℝ := fun k ↦ fVal ⟨k.1, by omega⟩
  let a : WeightVec m := WithLp.toLp 2 (Fin.cases (A 0) fun k ↦
    ∑ r : Fin (n - 1), if j_fn r = k then A r.succ - A r.castSucc else 0)
  have heval_eq : ∀ x : ℝ, evalNet σ η a u x = A 0 +
      ∑ r : Fin (n - 1), (A r.succ - A r.castSucc) * sigmaEta σ η (x - u (j_fn r)) := fun x ↦ by
    rw [evalNet_apply]; simp only [a, Fin.cases_zero, Fin.cases_succ, Finset.sum_mul]
    rw [Finset.sum_comm]; exact congrArg (A 0 + ·) (Finset.sum_congr rfl fun r _ ↦ by simp)
  have heval_bd : ∀ x : ℝ, |evalNet σ η a u x| ≤ M := fun x ↦ (heval_eq x) ▸
    abs_abel_eval_le hσ hη hmono_u (fun k ↦ abs_targetPieceVal_le hf ⟨k.1, by omega⟩) x
  let lo : Fin (n - 1) → ℝ := fun r ↦ min (v ⟨r.1 + 1, by omega⟩) (u (j_fn r) - η / 2)
  let hi : Fin (n - 1) → ℝ := fun r ↦ max (v ⟨r.1 + 1, by omega⟩) (u (j_fn r) + η / 2)
  have hlo_le_hi : ∀ r : Fin (n - 1), lo r ≤ hi r := fun r ↦ (min_le_right _ _).trans
    ((by linarith : u (j_fn r) - η / 2 ≤ u (j_fn r) + η / 2).trans (le_max_right _ _))
  have hlen_le : ∀ r : Fin (n - 1), hi r - lo r ≤ 3 * η / 2 := fun r ↦ by
    have h1 := (abs_sub_lt_iff.mp (hj_fn r)).1; have h2 := (abs_sub_lt_iff.mp (hj_fn r)).2
    rcases le_total (v ⟨r.1 + 1, by omega⟩) (u (j_fn r) + η / 2) with hm1 | hm1 <;>
      rcases le_total (v ⟨r.1 + 1, by omega⟩) (u (j_fn r) - η / 2) with hm2 | hm2 <;>
      simp only [hi, lo, max_eq_right, max_eq_left, min_eq_left, min_eq_right, hm1, hm2] <;>
      linarith
  have heq_off : ∀ x ∈ Ioo (0 : ℝ) 1, x ∉ range v → (∀ r : Fin (n - 1), x ∉ Icc (lo r) (hi r)) →
      evalNet σ η a u x = fStar x := fun x hx hnot hm ↦ by
    obtain ⟨k, hxk⟩ :=
      exists_mem_Ioo_of_not_mem_range_targetBreakpoints hf ⟨hx.1.le, hx.2.le⟩ hnot
    have hx_out : ∀ r : Fin (n - 1), x < lo r ∨ hi r < x := fun r ↦ by
      simpa only [mem_Icc, not_and_or, not_le] using hm r
    have hs1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < k.1),
        (A r.succ - A r.castSucc) * sigmaEta σ η (x - u (j_fn r)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < k.1),
          (A r.succ - A r.castSucc) := Finset.sum_congr rfl fun r hr ↦ by
      have hr_lt : r.1 < k.1 := (Finset.mem_filter.mp hr).2
      have hv_lt : v ⟨r.1 + 1, by omega⟩ < x := ((strictMono_targetBreakpoints hf).monotone
        (Fin.le_def.mpr (by simp; omega) :
          (⟨r.1 + 1, by omega⟩ : Fin (n + 1)) ≤ k.castSucc)).trans_lt hxk.1
      rw [sigmaEta_eq_one_of_add_div_two_lt hσ hη ((le_max_right _ _).trans_lt
        ((hx_out r).resolve_left (not_lt_of_ge ((min_le_left _ _).trans hv_lt.le)))), mul_one]
    have hs2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ ¬ r.1 < k.1),
        (A r.succ - A r.castSucc) * sigmaEta σ η (x - u (j_fn r)) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hk_le : k.1 ≤ r.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
        have hv_gt : x < v ⟨r.1 + 1, by omega⟩ := hxk.2.trans_le
          ((strictMono_targetBreakpoints hf).monotone
            (Fin.le_def.mpr (by simp; omega) : k.succ ≤ ⟨r.1 + 1, by omega⟩))
        have hxlo : x < lo r :=
          (hx_out r).resolve_right (not_lt_of_ge (hv_gt.le.trans (le_max_left _ _)))
        rw [sigmaEta_eq_zero_of_lt_sub_div_two hσ hη (hxlo.trans_le (min_le_right _ _)), mul_zero]
    rw [apply_eq_targetPieceVal hf k hxk, heval_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (n - 1) ↦ r.1 < k.1),
      hs1, hs2, add_zero]
    exact sum_fin_filter_lt_sub A ⟨k.1, by omega⟩
  have hint_a : IntervalIntegrable (fun x ↦ (evalNet σ η a u x - fStar x) ^ 2) volume 0 1 := by
    have hm : Measurable (fun x ↦ evalNet σ η a u x) := by
      simp_rw [evalNet_apply]; exact measurable_const.add (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.mul ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const _)))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top ((hm.aestronglyMeasurable.sub
      ((integrableOn_of_mem_piecewiseConstantClass hf).mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable).pow 2) ((2 * M) ^ 2) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_abs_le_of_mem_piecewiseConstantClass hf] with x hx hmem
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [heval_bd x, hx (Ioc_subset_Icc_self hmem)])) 2
  let g : Fin (n - 1) → ℝ → ℝ :=
    fun r x ↦ (4 * M ^ 2) * (Icc (lo r) (hi r)).indicator (1 : ℝ → ℝ) x
  have hind_int : ∀ r : Fin (n - 1), Integrable (g r) volume := fun r ↦
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))).const_mul (4 * M ^ 2)
  have hbound_a : ∫ x in (0 : ℝ)..1, (evalNet σ η a u x - fStar x) ^ 2 ≤ 6 * M ^ 2 * η * n := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    calc ∫ x in Ioc (0 : ℝ) 1, (evalNet σ η a u x - fStar x) ^ 2
        ≤ ∫ x in Ioc (0 : ℝ) 1, ∑ r : Fin (n - 1), g r x := by
          refine setIntegral_mono_ae_restrict hint_a.1
            (integrable_finsetSum Finset.univ fun r _ ↦ (hind_int r).integrableOn) ?_
          dsimp only [Filter.EventuallyLE]; rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [ae_abs_le_of_mem_piecewiseConstantClass hf,
            compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)),
            compl_mem_ae_iff.mpr ((finite_range v).measure_zero volume)] with x hfx hx1 hxv hmem
          have hnn : ∀ r : Fin (n - 1), 0 ≤ g r x := fun r ↦
            mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
          by_cases hex : ∃ r : Fin (n - 1), x ∈ Icc (lo r) (hi r)
          · obtain ⟨r₀, hr₀⟩ := hex
            have hp := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
              (by linarith [heval_bd x, hfx (Ioc_subset_Icc_self hmem)] :
                |evalNet σ η a u x| + |fStar x| ≤ 2 * M)) 2
            rw [sq_abs] at hp
            exact (by linarith : (evalNet σ η a u x - fStar x) ^ 2 ≤ 4 * M ^ 2).trans
              (le_trans (by simp [g, indicator_of_mem hr₀])
                (Finset.single_le_sum (fun r _ ↦ hnn r) (Finset.mem_univ r₀)))
          · push Not at hex
            rw [heq_off x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩ hxv hex, sub_self, sq, mul_zero]
            exact Finset.sum_nonneg fun r _ ↦ hnn r
      _ = ∑ r : Fin (n - 1), ∫ x in Ioc (0 : ℝ) 1, g r x :=
          MeasureTheory.integral_finsetSum Finset.univ fun r _ ↦ (hind_int r).integrableOn
      _ ≤ ∑ r : Fin (n - 1), ∫ x : ℝ, g r x := Finset.sum_le_sum fun r _ ↦ setIntegral_le_integral
          (hind_int r) (Filter.Eventually.of_forall fun _ ↦
            mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      _ = ∑ r : Fin (n - 1), (4 * M ^ 2) * (hi r - lo r) := Finset.sum_congr rfl fun r _ ↦ by
          simp only [g, integral_const_mul, MeasureTheory.integral_indicator_one measurableSet_Icc,
            measureReal_def, Real.volume_Icc]
          rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hlo_le_hi r))]
      _ ≤ ∑ _r : Fin (n - 1), (4 * M ^ 2) * (3 * η / 2) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hlen_le r) (by positivity)
      _ ≤ 6 * M ^ 2 * η * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1))
            (by positivity)).trans_eq (by ring)
  have hmin := loss_aStar_le hσ hη hu (intervalIntegrable_of_mem_piecewiseConstantClass hf)
    (intervalIntegrable_sq_of_mem_piecewiseConstantClass hf) a
  simp only [loss_apply] at hmin
  have hcomm : ∀ w : WeightVec m, ∫ x in (0 : ℝ)..1, (evalNet σ η w u x - fStar x) ^ 2 =
      ∫ x in (0 : ℝ)..1, (fStar x - evalNet σ η w u x) ^ 2 :=
    fun w ↦ intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hcomm (aStar σ η fStar u)]
  exact (show _ ≤ ∫ x in (0 : ℝ)..1, (fStar x - evalNet σ η a u x) ^ 2 by linarith).trans
    ((hcomm a).symm ▸ hbound_a)

/-- Loss form of Lemma 9: $2 L_\eta(a_\eta^*(u), u) \le 6 M^2 \eta n$. -/
theorem two_mul_loss_aStar_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (h3η : 3 * η ≤ Δv)
    (hnear : ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      ∃ j : Fin m, |u j - targetBreakpoints hf i| < η) :
    2 * loss σ η fStar (aStar σ η fStar u) u ≤ 6 * M ^ 2 * η * n := by
  rw [loss_apply, intervalIntegral.integral_congr (g := fun x ↦ (evalNet σ η
    (aStar σ η fStar u) u x - fStar x) ^ 2) fun x _ ↦ by ring]
  linarith [integral_sq_evalNet_aStar_sub_fStar_le hσ hη hf hu h3η hnear]

/-! ## 5. Appendix D.1 Counterexample -/

/-- Three-piece target function from Appendix D.1 (`\label{subsec:counter-example}`,
`main.tex:1693-1698`) taking values $1$, $-1$, $0$ on $(0, 1/3)$, $(1/3, 2/3)$, $(2/3, 1)$. -/
noncomputable def counterexampleTarget (x : ℝ) : ℝ :=
  if x < 1 / 3 then 1 else if x < 2 / 3 then -1 else 0

/-- Defining equality for `counterexampleTarget`. -/
theorem counterexampleTarget_apply (x : ℝ) :
    counterexampleTarget x = if x < 1 / 3 then 1 else if x < 2 / 3 then -1 else 0 := by rfl

/-- `counterexampleTarget` belongs to $\mathcal{F}_{3, 1/3, 1, 1}$. -/
theorem counterexampleTarget_mem_piecewiseConstantClass :
    counterexampleTarget ∈ piecewiseConstantClass 3 (1 / 3) 1 1 := by
  let v : Fin 4 → ℝ := fun i ↦
    if i.1 = 0 then 0 else if i.1 = 1 then 1 / 3 else if i.1 = 2 then 2 / 3 else 1
  let fVal : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
  refine mem_piecewiseConstantClass_iff.mpr ⟨v, fVal, ?_⟩; rw [isPiecewiseConstantSpec_def]
  refine ⟨by simp [v], by simp [v, Fin.last],
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [v], ?_, ?_, ?_, ?_⟩
  · intro i x hx; fin_cases i <;> (
      dsimp [v, fVal] at hx ⊢; norm_num at hx ⊢
      rw [counterexampleTarget_apply]; split_ifs <;> linarith [hx.1, hx.2])
  · intro i; fin_cases i <;> norm_num [v]
  · intro i hi
    match i with | ⟨0, _⟩ | ⟨1, _⟩ => norm_num [fVal] | ⟨_ + 2, _⟩ => simp at hi; omega
  · intro i; fin_cases i <;> norm_num [fVal]

private lemma integral_piecewise3 {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    {c₁ c₂ c₃ : ℝ} (h1 : ∀ x ∈ Ioo (0 : ℝ) (1 / 3 : ℝ), g x = c₁)
    (h2 : ∀ x ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ), g x = c₂)
    (h3 : ∀ x ∈ Ioo (2 / 3 : ℝ) 1, g x = c₃) :
    ∫ x in (0 : ℝ)..1, g x = (c₁ + c₂ + c₃) / 3 := by
  have s (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable g volume a b :=
    intervalIntegrable_subinterval hg ha hab hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (s 0 (2 / 3) le_rfl (by norm_num) (by norm_num))
      (s (2 / 3) 1 (by norm_num) (by norm_num) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (s 0 (1 / 3) le_rfl (by norm_num) (by norm_num))
      (s (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)),
    intervalIntegral_congr_Ioo (by norm_num) h1, intervalIntegral_congr_Ioo (by norm_num) h2,
    intervalIntegral_congr_Ioo (by norm_num) h3]
  simp [intervalIntegral.integral_const]; ring

/-- Any separated configuration $u_0 \in \mathcal{U}_\eta$ with all neurons in $[2/3 + \eta/2, 1]$
has zero optimal weights, stays stationary under the two-timescale limit flow, and suffers
residual loss $2 / 3$. -/
theorem nonUniformInit_stuck_local_min_of_mem {m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) {u₀ : PosVec m}
    (hu₀ : u₀ ∈ validPosSet η) (hthird : ∀ j : Fin m, 2 / 3 + η / 2 ≤ u₀ j) :
    aStar σ η counterexampleTarget u₀ = 0 ∧ slowGradMap σ η counterexampleTarget u₀ = 0 ∧
      ODE.IsGlobalForwardODESol (slowVectorField σ η counterexampleTarget) (validPosSet η) u₀
        (fun _ ↦ u₀) ∧
      2 * loss σ η counterexampleTarget (aStar σ η counterexampleTarget u₀) u₀ = 2 / 3 := by
  have hf := counterexampleTarget_mem_piecewiseConstantClass
  have hcorr : corrVec σ η counterexampleTarget u₀ = 0 := by
    ext j; simp only [corrVec_apply, PiLp.zero_apply]; refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [intervalIntegral_congr_Ioo zero_le_one (g := counterexampleTarget) (fun x hx ↦ by
        simp only [Fin.castSucc_zero, extPos_zero]
        rw [sigmaEta_eq_one_of_ge hσ hη (by linarith [hx.1]), mul_one])]
      linarith [integral_piecewise3 (intervalIntegrable_of_mem_piecewiseConstantClass hf)
        (c₁ := 1) (c₂ := -1) (c₃ := 0)
        (fun x hx ↦ by rw [counterexampleTarget_apply]; split_ifs <;> linarith [hx.2])
        (fun x hx ↦ by rw [counterexampleTarget_apply]; split_ifs <;> linarith [hx.1, hx.2])
        (fun x hx ↦ by rw [counterexampleTarget_apply]; split_ifs <;> linarith [hx.1])]
    · rw [extPos_succ_castSucc, intervalIntegral_congr_Ioo zero_le_one (g := fun _ ↦ (0 : ℝ))
        (fun x _ ↦ by
          rcases lt_or_ge x (2 / 3 : ℝ) with hx2 | hx2
          · rw [sigmaEta_eq_zero_of_le hσ hη (by linarith [hthird k]), mul_zero]
          · rw [counterexampleTarget_apply]; split_ifs <;> linarith),
        intervalIntegral.integral_zero]
  have ha : aStar σ η counterexampleTarget u₀ = 0 := by
    rw [aStar_apply_vec, hcorr, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]
  have hgrad : slowGradMap σ η counterexampleTarget u₀ = 0 := by
    rw [slowGradMap_apply, gradient_loss_u hσ hη hf _ u₀, ha]; ext k; simp
  have hode : ODE.IsGlobalForwardODESol (slowVectorField σ η counterexampleTarget)
      (validPosSet η) u₀ (fun _ ↦ u₀) := by
    rw [ODE.isGlobalForwardODESol_iff]; refine ⟨rfl, fun _ _ ↦ hu₀, fun t _ ↦ ?_⟩
    rw [slowVectorField_apply, hgrad, neg_zero]; exact hasDerivWithinAt_const t (Ici 0) u₀
  have hloss :
      2 * loss σ η counterexampleTarget (aStar σ η counterexampleTarget u₀) u₀ = 2 / 3 := by
    rw [loss_apply, ha]
    simp_rw [show ∀ x : ℝ, evalNet σ η 0 u₀ x = 0 from fun x ↦ by simp [evalNet_apply], sub_zero]
    linarith [integral_piecewise3 (intervalIntegrable_sq_of_mem_piecewiseConstantClass hf)
      (c₁ := 1) (c₂ := 1) (c₃ := 0)
      (fun x hx ↦ by rw [counterexampleTarget_apply]; split_ifs <;> linarith [hx.2])
      (fun x hx ↦ by
        rw [counterexampleTarget_apply]; split_ifs <;> norm_num; linarith [hx.1, hx.2])
      (fun x hx ↦ by rw [counterexampleTarget_apply]; split_ifs <;> linarith [hx.1])]
  exact ⟨ha, hgrad, hode, hloss⟩

/-- Appendix D.1 counterexample (`\label{subsec:counter-example}`, `main.tex:1693-1698`): for
any $m \ge 1$ and $0 < \eta < \frac{1}{6(m+1)}$, there exists $u_0 \in \mathcal{U}_\eta$ lying
strictly in $(2/3, 1)$ where $a_\eta^*(u_0) = 0$, the two-timescale limit stays permanently at
$u_0$, and $2 L_\eta(a_\eta^*(u_0), u_0) = 2 / 3 > 0$. -/
theorem nonUniformInit_stuck_local_min {m : ℕ} (hm : 1 ≤ m) {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη_pos : 0 < η)
    (hη_lt : η < 1 / (6 * (m + 1 : ℝ))) :
    ∃ u₀ ∈ validPosSet η, (∀ j : Fin m, 2 / 3 < u₀ j) ∧
      aStar σ η counterexampleTarget u₀ = 0 ∧ slowGradMap σ η counterexampleTarget u₀ = 0 ∧
      ODE.IsGlobalForwardODESol (slowVectorField σ η counterexampleTarget) (validPosSet η) u₀
        (fun _ ↦ u₀) ∧
      2 * loss σ η counterexampleTarget (aStar σ η counterexampleTarget u₀) u₀ = 2 / 3 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hη_bound : 6 * (m + 1 : ℝ) * η < 1 := by
    have := mul_lt_mul_of_pos_right hη_lt (by positivity : 0 < 6 * (m + 1 : ℝ))
    field_simp [hm1_pos.ne'] at this ⊢; linarith
  have hη_small : 12 * η < 1 := by
    have h2 : (2 : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : 2 ≤ m + 1)
    nlinarith
  let δ : ℝ := (1 / 3 - 2 * η) / m
  have hδ_gt : 2 * η < δ := by rw [lt_div_iff₀ hm_pos]; linarith
  let u₀ : PosVec m := WithLp.toLp 2 fun j : Fin m ↦ 2 / 3 + η / 2 + (j.1 : ℝ) * δ
  have hu₀_third : ∀ j : Fin m, 2 / 3 + η / 2 ≤ u₀ j := fun j ↦ by
    change 2 / 3 + η / 2 ≤ 2 / 3 + η / 2 + (j.1 : ℝ) * δ
    linarith [mul_nonneg (Nat.cast_nonneg j.1) (by linarith : 0 ≤ δ)]
  have hu₀_hi : ∀ j : Fin m, u₀ j ≤ 1 - 3 * η / 2 - δ := fun j ↦ by
    change 2 / 3 + η / 2 + (j.1 : ℝ) * δ ≤ 1 - 3 * η / 2 - δ
    have hj_le : (j.1 : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
    have hm_mul : (m : ℝ) * δ = 1 / 3 - 2 * η := by dsimp [δ]; field_simp [hm_pos.ne']
    linarith [mul_le_mul_of_nonneg_right hj_le (by linarith : 0 ≤ δ)]
  have hgap_lt : ∀ p q : Fin (m + 2), p < q → 2 * η < extPos η u₀ q - extPos η u₀ p :=
    fun p q hpq ↦ by
      rcases fin_succ_succ_cases p with rfl | ⟨j₁, rfl⟩ | rfl <;>
        rcases fin_succ_succ_cases q with rfl | ⟨j₂, rfl⟩ | rfl <;>
        simp only [extPos_zero, extPos_last, extPos_castSucc_succ] <;>
        (try exact absurd hpq (not_lt_of_ge (Fin.zero_le _))) <;>
        (try exact absurd hpq (not_lt_of_ge (Fin.le_last _)))
      · linarith [hu₀_third j₂]
      · linarith
      · have hj : (j₁.1 : ℝ) + 1 ≤ j₂.1 := by
          exact_mod_cast Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hpq)
        have hdiff : u₀ j₂ - u₀ j₁ = ((j₂.1 : ℝ) - j₁.1) * δ := by
          change (2 / 3 + η / 2 + (j₂.1 : ℝ) * δ) - (2 / 3 + η / 2 + (j₁.1 : ℝ) * δ) = _; ring
        linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ (j₂.1 : ℝ) - j₁.1)
          (by linarith : 0 ≤ δ)]
      · linarith [hu₀_hi j₁]
  have hu₀_mem : u₀ ∈ validPosSet η := by
    refine mem_validPosSet_iff.mpr ⟨mem_unitCubePos_iff.mpr fun j ↦
      ⟨by linarith [hu₀_third j], by linarith [hu₀_hi j]⟩, lt_neuronGap_iff.mpr fun p q hpq ↦ ?_⟩
    rcases lt_or_gt_of_ne hpq with h | h
    · rw [abs_sub_comm, abs_of_pos (by linarith [hgap_lt p q h])]; exact hgap_lt p q h
    · rw [abs_of_pos (by linarith [hgap_lt q p h])]; exact hgap_lt q p h
  obtain ⟨ha, hgrad, hode, hloss⟩ :=
    nonUniformInit_stuck_local_min_of_mem hσ hη_pos hu₀_mem hu₀_third
  exact ⟨u₀, hu₀_mem, fun j ↦ by linarith [hu₀_third j], ha, hgrad, hode, hloss⟩

end Papers.arxiv_2304_09576
