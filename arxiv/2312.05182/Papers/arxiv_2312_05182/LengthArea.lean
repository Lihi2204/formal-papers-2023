module

/- Source paper attribution (adapted work): Adapted from Lukas Schoug, "Scaling properties of a
   random Yule tree embedded in R^D", arXiv:2312.05182, https://arxiv.org/abs/2312.05182.
   Copyright (c) 2023 Lukas Schoug, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Sec. 5).
   Modifications: AI-generated Lean 4 formalization adapted from preprint; no endorsement
   implied. -/

public import Papers.arxiv_2312_05182.LeavesScaling

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Total Length, Moment Generating Function, and 2D Tube Area of the Yule Tree

Formalization of total tree length $\mathcal{L}_\lambda(t)$, its moment generating function and
expectation (Lemma 2.3), and the planar tubular neighborhood area bounds $\mathcal{A}_r^\lambda(t)$
in $\mathbb{R}^2$ from Section 2.1 of `arXiv:2312.05182` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_05182.yuleTotalLength`,
  `Papers.arxiv_2312_05182.measurable_yuleTotalLength`,
  `Papers.arxiv_2312_05182.summable_yuleSegLen_of_finite`,
  `Papers.arxiv_2312_05182.yuleTotalLength_of_lt_root_wait`,
  `Papers.arxiv_2312_05182.yuleTotalLength_of_root_wait_le`:
  total length $\mathcal{L}_\lambda(t)$, measurability, summability, and root-split equations.
- `Papers.arxiv_2312_05182.integrable_yuleTotalLength`,
  `Papers.arxiv_2312_05182.integral_yuleTotalLength`,
  `Papers.arxiv_2312_05182.integrable_exp_mul_yuleTotalLength`,
  `Papers.arxiv_2312_05182.mgf_yuleTotalLength`: Lemma 2.3 exact MGF
  $\mathbb{E}[e^{x \mathcal{L}_\lambda(t)}] = (x - \lambda) / (x e^{(\lambda - x) t} - \lambda)$
  on its full non-singularity finiteness domain (covering both $x < \lambda$ and
  $(\lambda, x_*)$ when $\lambda t < 1$; see `LengthAreaNotes.lean` for $x = \lambda$ and the
  full integrability characterization) and mean
  $\mathbb{E}[\mathcal{L}_\lambda(t)] = (e^{\lambda t} - 1) / \lambda$.
- `Papers.arxiv_2312_05182.yuleTubeArea`, `Papers.arxiv_2312_05182.pi_mul_sq_le_yuleTubeArea`,
  `Papers.arxiv_2312_05182.yuleTubeArea_le_of_finite`,
  `Papers.arxiv_2312_05182.ae_yuleTubeArea_le`: planar $r$-neighborhood area
  $\mathcal{A}_r^\lambda(t)$ and bounds $\pi r^2 \le \mathcal{A}_r^\lambda(t) \le
  2 r \mathcal{L}_\lambda(t) + \frac{\pi r^2}{2} (\mathcal{N}_\lambda(t) + 1)$.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2312_05182

/-! ### 1. Total tree length $\mathcal{L}_\lambda(t)$ and root-split decomposition -/
section TotalLength

/-- Total length $\mathcal{L}(t)$ of all segments in the Yule tree up to time `t`. -/
@[expose] def yuleTotalLength (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) : ℝ :=
  ∑' u : List Bool, yuleSegLen t u ω

theorem yuleTotalLength_def (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) :
    yuleTotalLength D t ω = ∑' u : List Bool, yuleSegLen t u ω := rfl

theorem yuleTotalLength_nonneg (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) :
    0 ≤ yuleTotalLength D t ω := tsum_nonneg fun u ↦ yuleSegLen_nonneg t u ω

@[simp, grind =] theorem yuleTotalLength_of_nonpos (D : ℕ) {t : ℝ} (ht : t ≤ 0)
    (ω : YuleSampleSpace D) : yuleTotalLength D t ω = 0 := by simp [yuleTotalLength_def, ht]

private lemma tsum_nonneg_eq_toReal_tsum_ofReal {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑' i, f i) = (∑' i, ENNReal.ofReal (f i)).toReal := by
  by_cases hs : Summable f
  · rw [← ENNReal.ofReal_tsum_of_nonneg hf hs, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  · rw [tsum_eq_zero_of_not_summable hs, show (∑' i, ENNReal.ofReal (f i)) = ⊤ by
      by_contra hne
      exact hs ((ENNReal.summable_toReal hne).congr fun i ↦ ENNReal.toReal_ofReal (hf i)),
      ENNReal.toReal_top]

@[fun_prop] theorem measurable_yuleTotalLength (D : ℕ) (t : ℝ) :
    Measurable (yuleTotalLength D t) := by
  have heq : yuleTotalLength D t =
      fun ω ↦ (∑' u : List Bool, ENNReal.ofReal (yuleSegLen t u ω)).toReal :=
    funext fun ω ↦ tsum_nonneg_eq_toReal_tsum_ofReal fun u ↦ yuleSegLen_nonneg t u ω
  rw [heq]; refine ENNReal.measurable_toReal.comp ?_; simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ s.measurable_fun_sum fun u _ ↦
    ENNReal.measurable_ofReal.comp (measurable_yuleSegLen t u)

/-- On realizations with finitely many births by `max t 0`, `yuleSegLen t · ω` is summable. -/
theorem summable_yuleSegLen_of_finite {D : ℕ} {t : ℝ} {ω : YuleSampleSpace D}
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)}.Finite) :
    Summable (fun u : List Bool ↦ yuleSegLen t u ω) := by
  classical
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun u hu ↦ ?_
  rw [hfin.mem_toFinset] at hu; exact yuleSegLen_eq_zero_of_lt_birthTime (not_le.mp hu).le

theorem yuleTotalLength_mono {D : ℕ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {ω : YuleSampleSpace D}
    (hfin₂ : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t₂ 0)}.Finite) :
    yuleTotalLength D t₁ ω ≤ yuleTotalLength D t₂ ω :=
  (summable_yuleSegLen_of_finite (hfin₂.subset fun _ hu ↦
    hu.trans (ENNReal.ofReal_le_ofReal (max_le_max_right 0 ht)))).tsum_le_tsum
    (fun u ↦ yuleSegLen_mono ht u ω) (summable_yuleSegLen_of_finite hfin₂)

private lemma yuleSegLen_cons_of_root_wait_le {D : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {ω : YuleSampleSpace D} (hwait : (ω []).1 ≤ ENNReal.ofReal t) (b : Bool) (v : List Bool) :
    yuleSegLen t (b :: v) ω = yuleSegLen (t - ((ω []).1).toReal) v (yuleShift [b] ω) := by
  let s := ((ω []).1).toReal
  have hfin : (ω []).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwait
  have hs_le : s ≤ t :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hwait).trans_eq (ENNReal.toReal_ofReal ht)
  have hofReal_s : ENNReal.ofReal s = (ω []).1 := ENNReal.ofReal_toReal hfin
  by_cases hts_pos : 0 < t - s
  · rw [yuleSegLen_of_pos (lt_of_lt_of_le hts_pos (sub_le_self t ENNReal.toReal_nonneg)),
      yuleSegLen_of_pos hts_pos, yuleSplitTime_cons, yuleBirthTime_cons,
      show ENNReal.ofReal t = (ω []).1 + ENNReal.ofReal (t - s) by
        rw [ENNReal.ofReal_sub t ENNReal.toReal_nonneg, hofReal_s, add_tsub_cancel_of_le hwait]]
    have hmin : min ((ω []).1 + ENNReal.ofReal (t - s))
        ((ω []).1 + yuleSplitTime v (yuleShift [b] ω)) =
        (ω []).1 + min (ENNReal.ofReal (t - s)) (yuleSplitTime v (yuleShift [b] ω)) := by
      rcases le_total (ENNReal.ofReal (t - s)) (yuleSplitTime v (yuleShift [b] ω)) with h | h
      · rw [min_eq_left h, min_eq_left (add_le_add_right h _)]
      · rw [min_eq_right h, min_eq_right (add_le_add_right h _)]
    rw [hmin, ENNReal.add_sub_add_eq_sub_left hfin]
  · have hts_zero : t - s = 0 := le_antisymm (not_lt.mp hts_pos) (sub_nonneg.mpr hs_le)
    rw [hts_zero, yuleSegLen_of_nonpos le_rfl]; refine yuleSegLen_eq_zero_of_lt_birthTime ?_
    rw [max_eq_left ht, yuleBirthTime_cons, ← hofReal_s, (sub_eq_zero.mp hts_zero).symm]
    exact le_self_add

/-- Before the root splits (`ENNReal.ofReal t < (ω []).1`, `0 ≤ t`), `yuleTotalLength D t ω = t`. -/
theorem yuleTotalLength_of_lt_root_wait {D : ℕ} {t : ℝ} (ht : 0 ≤ t) {ω : YuleSampleSpace D}
    (hwait : ENNReal.ofReal t < (ω []).1) : yuleTotalLength D t ω = t := by
  rcases eq_or_lt_of_le ht with rfl | hpos; · simp
  rw [yuleTotalLength_def, tsum_eq_single []]
  · rw [yuleSegLen_of_pos hpos, yuleSplitTime_nil, min_eq_left hwait.le, yuleBirthTime_nil,
      tsub_zero, ENNReal.toReal_ofReal ht]
  · intro u hu; cases u with
    | nil => exact absurd rfl hu
    | cons b v =>
      refine yuleSegLen_eq_zero_of_lt_birthTime ?_
      rw [max_eq_left ht, yuleBirthTime_cons]; exact hwait.le.trans le_self_add

private lemma child_birthTime_finite {D : ℕ} {t : ℝ} {ω : YuleSampleSpace D}
    (hwait : (ω []).1 ≤ ENNReal.ofReal t)
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal t}.Finite) (b : Bool) :
    {v : List Bool | yuleBirthTime v (yuleShift [b] ω) ≤
      ENNReal.ofReal (t - ((ω []).1).toReal)}.Finite := by
  refine (hfin.preimage ((List.cons_injective (a := b)).injOn)).subset fun v hv ↦ ?_
  simp only [mem_preimage, Set.mem_ofPred_eq, yuleBirthTime_cons] at hv ⊢
  have hfin_w : (ω []).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwait
  rw [ENNReal.ofReal_sub t ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin_w] at hv
  exact (ENNReal.le_sub_iff_add_le_left hfin_w hwait).mp hv

/-- Root-split decomposition of `yuleTotalLength D t ω` when `(ω []).1 ≤ ENNReal.ofReal t`
(`0 ≤ t`) on any finite-birth realization. -/
theorem yuleTotalLength_of_root_wait_le {D : ℕ} {t : ℝ} (ht : 0 ≤ t) {ω : YuleSampleSpace D}
    (hwait : (ω []).1 ≤ ENNReal.ofReal t)
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)}.Finite) :
    yuleTotalLength D t ω =
      ((ω []).1).toReal +
        yuleTotalLength D (t - ((ω []).1).toReal) (yuleShift [false] ω) +
        yuleTotalLength D (t - ((ω []).1).toReal) (yuleShift [true] ω) := by
  classical
  have hfin_t : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal t}.Finite := by
    simpa [max_eq_left ht] using hfin
  let s := ((ω []).1).toReal
  have hts : 0 ≤ t - s := sub_nonneg.mpr
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hwait).trans_eq (ENNReal.toReal_ofReal ht))
  let F := hfin_t.toFinset
  let FL := (child_birthTime_finite hwait hfin_t false).toFinset
  let FR := (child_birthTime_finite hwait hfin_t true).toFinset
  have hF_eq : F = insert ([] : List Bool) (FL.image (false :: ·) ∪ FR.image (true :: ·)) := by
    ext u; cases u with
    | nil => simp [F]
    | cons b v =>
      have hfin_w : (ω []).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwait
      have hsub_eq : ENNReal.ofReal (t - s) = ENNReal.ofReal t - (ω []).1 := by
        rw [ENNReal.ofReal_sub t ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin_w]
      dsimp only [s] at hsub_eq
      cases b <;> simp [F, FL, FR, yuleBirthTime_cons, hsub_eq,
        ENNReal.le_sub_iff_add_le_left hfin_w hwait]
  rw [yuleTotalLength_def, tsum_eq_sum (s := F) fun u hu ↦ yuleSegLen_eq_zero_of_lt_birthTime (by
      rw [max_eq_left ht]; rw [Finite.mem_toFinset] at hu; exact (not_le.mp hu).le),
    yuleTotalLength_def, tsum_eq_sum (s := FL) fun v hv ↦ yuleSegLen_eq_zero_of_lt_birthTime (by
      rw [max_eq_left hts]; rw [Finite.mem_toFinset] at hv; exact (not_le.mp hv).le),
    yuleTotalLength_def, tsum_eq_sum (s := FR) fun v hv ↦ yuleSegLen_eq_zero_of_lt_birthTime (by
      rw [max_eq_left hts]; rw [Finite.mem_toFinset] at hv; exact (not_le.mp hv).le),
    hF_eq, Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr (by aesop)),
    Finset.sum_image List.cons_injective.injOn, Finset.sum_image List.cons_injective.injOn,
    ← add_assoc]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · rcases eq_or_lt_of_le ht with ht0 | hpos
    · subst ht0; have hw0 : (ω []).1 = 0 := nonpos_iff_eq_zero.mp (by simpa using hwait); simp [hw0]
    · rw [yuleSegLen_of_pos hpos, yuleSplitTime_nil, min_eq_right hwait, yuleBirthTime_nil,
        tsub_zero]
  · exact Finset.sum_congr rfl fun v _ ↦ yuleSegLen_cons_of_root_wait_le ht hwait false v
  · exact Finset.sum_congr rfl fun v _ ↦ yuleSegLen_cons_of_root_wait_le ht hwait true v

/-- Almost sure root-split decomposition of `yuleTotalLength D t ω`. -/
theorem ae_yuleTotalLength_of_root_wait_le (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(yuleMeasure D lam), (ω []).1 ≤ ENNReal.ofReal t →
      yuleTotalLength D t ω =
        ((ω []).1).toReal +
          yuleTotalLength D (t - ((ω []).1).toReal) (yuleShift [false] ω) +
          yuleTotalLength D (t - ((ω []).1).toReal) (yuleShift [true] ω) := by
  filter_upwards [ae_finite_yuleBirthTime_le D hlam t] with ω hfin hwait
  exact yuleTotalLength_of_root_wait_le ht hwait hfin

end TotalLength

/-! ### 2. Lemma 2.3: MGF and expectation of $\mathcal{L}_\lambda(t)$ -/

section LengthMGF

private lemma child_birthTime_card_le {D : ℕ} {t : ℝ} {ω : YuleSampleSpace D}
    (hwait : (ω []).1 ≤ ENNReal.ofReal t)
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal t}.Finite)
    {k : ℕ} (hcard : hfin.toFinset.card ≤ k + 1) (b : Bool) :
    (child_birthTime_finite hwait hfin b).toFinset.card ≤ k := by
  classical
  have hsub : insert ([] : List Bool)
      ((child_birthTime_finite hwait hfin b).toFinset.image (b :: ·)) ⊆ hfin.toFinset := by
    intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hfin.mem_toFinset.mpr (by simp)
    · rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩
      have hv' := (child_birthTime_finite hwait hfin b).mem_toFinset.mp hv
      have hfin_w : (ω []).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwait
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_sub t ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin_w] at hv'
      exact hfin.mem_toFinset.mpr (by
        rw [Set.mem_ofPred_eq, yuleBirthTime_cons]
        exact (ENNReal.le_sub_iff_add_le_left hfin_w hwait).mp hv')
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ List.cons_injective] at hle; omega

private def yuleTruncLength (D : ℕ) : ℕ → ℝ → YuleSampleSpace D → ℝ
  | 0, _, _ => 0
  | n + 1, t, ω => if t ≤ 0 then 0 else if ENNReal.ofReal t < (ω []).1 then t
      else ((ω []).1).toReal + yuleTruncLength D n (t - ((ω []).1).toReal) (yuleShift [false] ω) +
        yuleTruncLength D n (t - ((ω []).1).toReal) (yuleShift [true] ω)

private lemma yuleTruncLength_nonneg (D : ℕ) (n : ℕ) (t : ℝ) (ω : YuleSampleSpace D) :
    0 ≤ yuleTruncLength D n t ω := by
  induction n generalizing t ω with
  | zero => simp [yuleTruncLength]
  | succ n ih =>
    simp only [yuleTruncLength]; split_ifs with ht
    · exact le_rfl
    · exact (not_le.mp ht).le
    · exact add_nonneg (add_nonneg ENNReal.toReal_nonneg (ih _ _)) (ih _ _)

private lemma yuleTruncLength_le_of_nonneg (D : ℕ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (ω : YuleSampleSpace D) : yuleTruncLength D n t ω ≤ ((2 : ℝ) ^ n - 1) * t := by
  induction n generalizing t ω with
  | zero => simp [yuleTruncLength]
  | succ n ih =>
    have hpow_succ : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)
      linarith
    simp only [yuleTruncLength]; split_ifs with ht0 hwait
    · exact mul_nonneg (by linarith) ht
    · nlinarith
    · have hts : 0 ≤ t - ((ω []).1).toReal := sub_nonneg.mpr
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (not_lt.mp hwait)).trans_eq
          (ENNReal.toReal_ofReal ht))
      have h1 := ih hts (yuleShift [false] ω); have h2 := ih hts (yuleShift [true] ω)
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
      rw [show (2 : ℝ) ^ (n + 1) - 1 = 2 * ((2 : ℝ) ^ n - 1) + 1 by rw [pow_succ']; ring]
      nlinarith [ENNReal.toReal_nonneg (a := (ω []).1)]

private lemma measurable_uncurry_yuleTruncLength (D : ℕ) (n : ℕ) :
    Measurable (Function.uncurry (yuleTruncLength D n)) := by
  induction n with
  | zero => exact measurable_const
  | succ m ihm =>
    change Measurable fun p : ℝ × YuleSampleSpace D ↦ if p.1 ≤ 0 then 0
      else if ENNReal.ofReal p.1 < (p.2 []).1 then p.1
      else ((p.2 []).1).toReal +
        yuleTruncLength D m (p.1 - ((p.2 []).1).toReal) (yuleShift [false] p.2) +
        yuleTruncLength D m (p.1 - ((p.2 []).1).toReal) (yuleShift [true] p.2)
    have hs : Measurable (fun p : ℝ × YuleSampleSpace D ↦ ((p.2 []).1).toReal) :=
      ENNReal.measurable_toReal.comp
        (measurable_fst.comp ((measurable_pi_apply []).comp measurable_snd))
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
        (measurable_fst.comp ((measurable_pi_apply []).comp measurable_snd))) measurable_fst
        ((hs.add (ihm.comp ((measurable_fst.sub hs).prodMk
          ((measurable_yuleShift [false]).comp measurable_snd)))).add
          (ihm.comp ((measurable_fst.sub hs).prodMk
            ((measurable_yuleShift [true]).comp measurable_snd)))))

private lemma measurable_yuleTruncLength (D : ℕ) (n : ℕ) (t : ℝ) :
    Measurable (yuleTruncLength D n t) :=
  (measurable_uncurry_yuleTruncLength D n).comp (measurable_const.prodMk measurable_id)

private lemma measurable_integral_exp_yuleTruncLength (D : ℕ) [NeZero D] (lam x : ℝ) (n : ℕ) :
    Measurable (fun u : ℝ ↦ ∫ ω, Real.exp (x * yuleTruncLength D n u ω) ∂(yuleMeasure D lam)) :=
  (StronglyMeasurable.integral_prod_right'
    (f := fun p : ℝ × YuleSampleSpace D ↦ Real.exp (x * yuleTruncLength D n p.1 p.2))
    (Real.measurable_exp.comp
      (measurable_const.mul
        (measurable_uncurry_yuleTruncLength D n))).stronglyMeasurable).measurable

private lemma yuleTruncLength_mono_nat (D : ℕ) (n : ℕ) (t : ℝ) (ω : YuleSampleSpace D) :
    yuleTruncLength D n t ω ≤ yuleTruncLength D (n + 1) t ω := by
  induction n generalizing t ω with
  | zero => exact yuleTruncLength_nonneg D 1 t ω
  | succ n ih =>
    rw [yuleTruncLength, yuleTruncLength]
    split_ifs <;> first | exact le_rfl | (gcongr <;> exact ih _ _)

private lemma exists_yuleTruncLength_eq_of_finite (D : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {ω : YuleSampleSpace D}
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)}.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, yuleTruncLength D n t ω = yuleTotalLength D t ω := by
  classical
  suffices h : ∀ k : ℕ, ∀ (t' : ℝ) (ht' : 0 ≤ t') (ω' : YuleSampleSpace D)
      (hfin' : {u : List Bool | yuleBirthTime u ω' ≤ ENNReal.ofReal t'}.Finite),
      hfin'.toFinset.card ≤ k →
      ∃ N : ℕ, ∀ n ≥ N, yuleTruncLength D n t' ω' = yuleTotalLength D t' ω' by
    have hfin_t : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal t}.Finite := by
      simpa [max_eq_left ht] using hfin
    exact h hfin_t.toFinset.card t ht ω hfin_t le_rfl
  intro k; induction k with
  | zero =>
    intro _ _ _ hfin' hcard; exfalso
    have := Finset.card_pos.mpr ⟨[], hfin'.mem_toFinset.mpr (by simp)⟩; omega
  | succ k ih =>
    intro t' ht' ω' hfin' hcard
    by_cases hwait : ENNReal.ofReal t' < (ω' []).1
    · refine ⟨1, fun n hn ↦ ?_⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm]
      by_cases ht0 : t' ≤ 0
      · have ht_eq : t' = 0 := le_antisymm ht0 ht'; subst ht_eq; simp [yuleTruncLength]
      · simp only [yuleTruncLength, ite_eq_right ht0, ite_eq_left hwait]
        exact (yuleTotalLength_of_lt_root_wait ht' hwait).symm
    · push Not at hwait; let s := ((ω' []).1).toReal
      have hts : 0 ≤ t' - s := sub_nonneg.mpr
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hwait).trans_eq (ENNReal.toReal_ofReal ht'))
      obtain ⟨N₁, hN₁⟩ := ih (t' - s) hts (yuleShift [false] ω')
        (child_birthTime_finite hwait hfin' false) (child_birthTime_card_le hwait hfin' hcard false)
      obtain ⟨N₂, hN₂⟩ := ih (t' - s) hts (yuleShift [true] ω')
        (child_birthTime_finite hwait hfin' true) (child_birthTime_card_le hwait hfin' hcard true)
      refine ⟨max N₁ N₂ + 1, fun n hn ↦ ?_⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      by_cases ht0 : t' ≤ 0
      · have ht_eq : t' = 0 := le_antisymm ht0 ht'; subst ht_eq
        rw [show max N₁ N₂ + 1 + m = (max N₁ N₂ + m) + 1 by omega]; simp [yuleTruncLength]
      · have h_step : yuleTruncLength D ((max N₁ N₂ + 1) + m) t' ω' =
            s + yuleTruncLength D (max N₁ N₂ + m) (t' - s) (yuleShift [false] ω') +
              yuleTruncLength D (max N₁ N₂ + m) (t' - s) (yuleShift [true] ω') := by
          rw [show (max N₁ N₂ + 1) + m = (max N₁ N₂ + m) + 1 by omega]
          simp only [yuleTruncLength, ite_eq_right ht0, ite_eq_right (not_lt.mpr hwait), s]
        rw [h_step, yuleTotalLength_of_root_wait_le ht' hwait
            (by simpa [max_eq_left ht'] using hfin'),
          hN₁ (max N₁ N₂ + m) (by omega), hN₂ (max N₁ N₂ + m) (by omega)]

private lemma yuleTruncLength_le_yuleTotalLength_of_finite (D : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {ω : YuleSampleSpace D}
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)}.Finite) (n : ℕ) :
    yuleTruncLength D n t ω ≤ yuleTotalLength D t ω := by
  obtain ⟨N, hN⟩ := exists_yuleTruncLength_eq_of_finite D ht hfin
  by_cases hn : N ≤ n
  · exact (hN n hn).le
  · push Not at hn
    have hstep : ∀ k : ℕ, yuleTruncLength D n t ω ≤ yuleTruncLength D (n + k) t ω := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ihk => exact ihk.trans (yuleTruncLength_mono_nat D _ t ω)
    exact (hstep (N - n)).trans (by rw [Nat.add_sub_of_le hn.le, hN N le_rfl])

private lemma tendsto_yuleTruncLength_ae (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(yuleMeasure D lam),
      Tendsto (fun n : ℕ ↦ yuleTruncLength D n t ω) atTop (𝓝 (yuleTotalLength D t ω)) := by
  filter_upwards [ae_finite_yuleBirthTime_le D hlam t] with ω hfin
  obtain ⟨N, hN⟩ := exists_yuleTruncLength_eq_of_finite D ht hfin
  exact tendsto_atTop_of_eventually_const hN

private lemma intervalIntegrable_exp_mul_of_bdd {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ s ∈ Ioc 0 b, |f s| ≤ M) :
    IntervalIntegrable (fun s : ℝ ↦ c * Real.exp (a * s) * f s) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine Integrable.of_bound
    (((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
      hf_meas).aestronglyMeasurable) (c * max 1 (Real.exp (a * b)) * M) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun s hs ↦ ?_
  have hexp_le : Real.exp (a * s) ≤ max 1 (Real.exp (a * b)) := by
    by_cases ha : 0 ≤ a
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 ha)).trans (le_max_right _ _)
    · push Not at ha
      exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le hs.1.le)).trans
        (le_max_left _ _)
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hc (Real.exp_nonneg _)), Real.norm_eq_abs]
  have h1 := hf_bdd s hs
  calc c * Real.exp (a * s) * |f s| ≤ c * max 1 (Real.exp (a * b)) * |f s| := by gcongr
    _ ≤ c * max 1 (Real.exp (a * b)) * M := by gcongr

private lemma eq_of_le_const_mul_integral {f : ℝ → ℝ} {T B K : ℝ}
    (hK : 0 ≤ K) (hf_int : ∀ u ∈ Icc 0 T, IntervalIntegrable f volume 0 u)
    (hbdd : ∀ u ∈ Icc 0 T, |f u| ≤ B)
    (hstep : ∀ u ∈ Icc 0 T, |f u| ≤ K * ∫ s in (0 : ℝ)..u, |f s|) :
    ∀ u ∈ Icc 0 T, f u = 0 := by
  have hiter : ∀ m : ℕ, ∀ u ∈ Icc 0 T, |f u| ≤ B * (K * u) ^ m / (m.factorial : ℝ) := by
    intro m; induction m with
    | zero => intro u hu; simpa using hbdd u hu
    | succ m ih =>
      intro u hu; rcases eq_or_lt_of_le hK with rfl | hKpos
      · simpa [Nat.factorial_succ, zero_pow (Nat.succ_ne_zero m)] using hstep u hu
      · have h_int_bound : ∫ s in (0 : ℝ)..u, |f s| ≤
            ∫ s in (0 : ℝ)..u, B * (K * s) ^ m / (m.factorial : ℝ) :=
          intervalIntegral.integral_mono_on hu.1 (hf_int u hu).abs
            (Continuous.intervalIntegrable (by fun_prop) 0 u)
            fun s hs ↦ ih s ⟨hs.1, hs.2.trans hu.2⟩
        let F : ℝ → ℝ := fun s ↦ B * (K * s) ^ (m + 1) / ((m + 1).factorial * K)
        have hderiv : ∀ s ∈ uIcc (0 : ℝ) u,
            HasDerivAt F (B * (K * s) ^ m / (m.factorial : ℝ)) s := fun s _ ↦ by
          have hd1 : HasDerivAt (fun r : ℝ ↦ (K * r) ^ (m + 1))
              (((m + 1 : ℕ) : ℝ) * (K * s) ^ m * K) s := by
            simpa [Nat.add_sub_cancel] using ((hasDerivAt_id s).const_mul K).fun_pow (m + 1)
          refine ((hd1.const_mul B).div_const (((m + 1).factorial : ℝ) * K)).congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
          field_simp [hKpos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
            show (m : ℝ) + 1 ≠ 0 by positivity]
        have h_eval : ∫ s in (0 : ℝ)..u, B * (K * s) ^ m / (m.factorial : ℝ) =
            B * (K * u) ^ (m + 1) / ((m + 1).factorial * K) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (Continuous.intervalIntegrable (by fun_prop) 0 u)]
          simp [F, zero_pow (Nat.succ_ne_zero m)]
        calc |f u| ≤ K * ∫ s in (0 : ℝ)..u, |f s| := hstep u hu
          _ ≤ K * (B * (K * u) ^ (m + 1) / ((m + 1).factorial * K)) :=
              mul_le_mul_of_nonneg_left (h_int_bound.trans_eq h_eval) hKpos.le
          _ = B * (K * u) ^ (m + 1) / ((m + 1).factorial : ℝ) := by field_simp [hKpos.ne']
  intro u hu
  have htend : Tendsto (fun m : ℕ ↦ B * (K * u) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (FloorSemiring.tendsto_pow_div_factorial_atTop (K * u)).const_mul B
  exact abs_nonpos_iff.mp (ge_of_tendsto' htend fun m ↦ hiter m u hu)

private lemma ae_root_wait_pos (D : ℕ) [NeZero D] (lam : ℝ) :
    ∀ᵐ ω ∂(yuleMeasure D lam), (0 : ℝ≥0∞) < (ω []).1 := by
  rw [ae_iff]; refine measure_mono_null (fun ω h ↦ ?_) (by
    rw [(measurePreserving_fst_eval_yuleMeasure D lam []).measure_preimage
      (measurableSet_singleton 0).nullMeasurableSet, expWaitingMeasure_singleton_zero])
  simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at h; exact h

private lemma integral_root_split_eq (D : ℕ) [NeZero D] {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    {Φ : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ
      ((expWaitingMeasure lam).prod ((yuleMeasure D lam).prod (yuleMeasure D lam))))
    {c_out : ℝ} (h_out : ∀ τ : ℝ≥0∞, ENNReal.ofReal t < τ →
      ∫ q, Φ (τ, q) ∂((yuleMeasure D lam).prod (yuleMeasure D lam)) = c_out)
    {g_in : ℝ → ℝ} (hg_meas : Measurable g_in)
    (h_in : ∀ τ : ℝ≥0∞, τ ≤ ENNReal.ofReal t →
      ∫ q, Φ (τ, q) ∂((yuleMeasure D lam).prod (yuleMeasure D lam)) = g_in τ.toReal) :
    ∫ ω, Φ ((ω []).1, (yuleShift [false] ω, yuleShift [true] ω)) ∂(yuleMeasure D lam) =
      c_out * Real.exp (-lam * t) + ∫ s in (0 : ℝ)..t, lam * Real.exp (-lam * s) * g_in s := by
  have hm_push : Measurable (fun ω : YuleSampleSpace D ↦
      ((ω []).1, (yuleShift [false] ω, yuleShift [true] ω))) :=
    (measurable_fst.comp (measurable_pi_apply [])).prodMk
      ((measurable_yuleShift [false]).prodMk (measurable_yuleShift [true]))
  rw [← integral_map hm_push.aemeasurable hΦ_meas.aestronglyMeasurable,
    yuleMeasure_map_root_wait_children D lam, integral_prod _ hΦ_int,
    ← integral_add_compl measurableSet_Iic hΦ_int.integral_prod_left, add_comm]
  refine congr_arg₂ (· + ·)
    (by rw [compl_Iic, setIntegral_congr_fun measurableSet_Ioi (fun τ hτ ↦ h_out τ (mem_Ioi.mp hτ)),
      setIntegral_const, smul_eq_mul, measureReal_def,
      expWaitingMeasure_Ioi_ofReal hlam ht, ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm])
    (by rw [setIntegral_congr_fun measurableSet_Iic (fun τ hτ ↦ h_in τ (mem_Iic.mp hτ)),
      setIntegral_Iic_expWaitingMeasure hlam ht hg_meas])

private lemma integrable_of_monotone_ae_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {fn : ℕ → α → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hfn_meas : ∀ n, Measurable (fn n)) (hfn_nn : ∀ n ω, 0 ≤ fn n ω)
    (hfn_mono : ∀ ω, Monotone (fun n ↦ fn n ω))
    (hfn_tend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fn n ω) atTop (𝓝 (f ω)))
    (hfn_int : ∀ n, Integrable (fn n) μ) (hfn_bdd : ∀ n, ∫ ω, fn n ω ∂μ ≤ B) :
    Integrable f μ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) from
    funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω)]]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (ENNReal.measurable_ofReal.comp (hfn_meas n)).aemeasurable)
    (ae_of_all _ fun ω _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hfn_mono ω hmn))
    (by filter_upwards [hfn_tend] with ω hω
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω)
  refine (le_of_tendsto' hlim fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := B))
  dsimp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int n) (ae_of_all _ (hfn_nn n))]
  exact ENNReal.ofReal_le_ofReal (hfn_bdd n)

private def mgfFormula (lam x u : ℝ) : ℝ :=
  (x - lam) / (x * Real.exp ((lam - x) * u) - lam)

private lemma mgfFormula_sign {lam t x u : ℝ} (hlam : 0 < lam)
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)) (hu : u ∈ Icc 0 t) :
    0 < (x - lam) * (x * Real.exp ((lam - x) * u) - lam) := by
  rcases mul_pos_iff.mp hdom with ⟨hx, hd⟩ | ⟨hx, hd⟩
  · have hexp : Real.exp ((lam - x) * t) ≤ Real.exp ((lam - x) * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.2 (by linarith))
    exact mul_pos hx (by nlinarith)
  · refine mul_pos_of_neg_of_neg hx ?_
    by_cases hx0 : x ≤ 0
    · have := mul_nonpos_of_nonpos_of_nonneg hx0 (Real.exp_nonneg ((lam - x) * u)); linarith
    · push Not at hx0
      have hexp : Real.exp ((lam - x) * u) ≤ Real.exp ((lam - x) * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by linarith))
      nlinarith

private lemma mgfFormula_pos {lam t x u : ℝ} (hlam : 0 < lam)
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)) (hu : u ∈ Icc 0 t) :
    0 < mgfFormula lam x u := by
  rcases mul_pos_iff.mp (mgfFormula_sign hlam hdom hu) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [exact div_pos h1 h2; exact div_pos_of_neg_of_neg h1 h2]

private lemma mgfFormula_le_max {lam t x u : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)) (hu : u ∈ Icc 0 t) :
    mgfFormula lam x u ≤ max (mgfFormula lam x t) 1 := by
  have hsu := mgfFormula_sign hlam hdom hu
  have hst := mgfFormula_sign hlam hdom ⟨ht, le_rfl⟩
  by_cases hxl : x < lam
  · have hd_u : x * Real.exp ((lam - x) * u) - lam < 0 :=
      (mul_pos_iff.mp hsu).elim (fun ⟨h1, _⟩ ↦ absurd hxl (by linarith)) And.right
    by_cases hx0 : 0 ≤ x
    · have hd_t : x * Real.exp ((lam - x) * t) - lam < 0 :=
        (mul_pos_iff.mp hst).elim (fun ⟨h1, _⟩ ↦ absurd hxl (by linarith)) And.right
      have hexp_le : Real.exp ((lam - x) * u) ≤ Real.exp ((lam - x) * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by linarith))
      refine le_trans ?_ (le_max_left _ _)
      dsimp only [mgfFormula]
      rw [div_le_iff_of_neg hd_u, div_mul_eq_mul_div, div_le_iff_of_neg hd_t]
      exact mul_le_mul_of_nonpos_left (by nlinarith) (by linarith)
    · push Not at hx0
      have hexp_ge : 1 ≤ Real.exp ((lam - x) * u) :=
        Real.one_le_exp (mul_nonneg (by linarith) hu.1)
      refine le_trans ?_ (le_max_right _ _)
      dsimp only [mgfFormula]; rw [div_le_one_of_neg hd_u]; nlinarith
  · have hx_gt : lam < x := lt_of_le_of_ne (not_lt.mp hxl) (by
      intro h; subst h; simp at hdom)
    have hd_u : 0 < x * Real.exp ((lam - x) * u) - lam :=
      (mul_pos_iff.mp hsu).elim And.right fun ⟨h1, _⟩ ↦ absurd hx_gt (by linarith)
    have hd_t : 0 < x * Real.exp ((lam - x) * t) - lam :=
      (mul_pos_iff.mp hst).elim And.right fun ⟨h1, _⟩ ↦ absurd hx_gt (by linarith)
    have hexp_le : Real.exp ((lam - x) * t) ≤ Real.exp ((lam - x) * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.2 (by linarith))
    refine le_trans ?_ (le_max_left _ _)
    exact div_le_div_of_nonneg_left (by linarith) hd_t (by nlinarith)

private lemma mgfFormula_int_eq {lam t x u : ℝ} (hlam : 0 < lam)
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)) (hu : u ∈ Icc 0 t) :
    mgfFormula lam x u = Real.exp ((x - lam) * u) +
      ∫ s in (0 : ℝ)..u, lam * Real.exp ((x - lam) * s) * (mgfFormula lam x (u - s)) ^ 2 := by
  let F : ℝ → ℝ := fun s ↦
    (-Real.exp ((x - lam) * s) * (x - lam)) / (x * Real.exp ((lam - x) * (u - s)) - lam)
  have hd_ne : ∀ s ∈ uIcc (0 : ℝ) u, x * Real.exp ((lam - x) * (u - s)) - lam ≠ 0 := fun s hs ↦ by
    rw [uIcc_of_le hu.1] at hs
    exact right_ne_zero_of_mul (mgfFormula_sign hlam hdom
      ⟨sub_nonneg.mpr hs.2, (sub_le_self u hs.1).trans hu.2⟩).ne'
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) u,
      HasDerivAt F (lam * Real.exp ((x - lam) * s) * (mgfFormula lam x (u - s)) ^ 2) s := by
    intro s hs
    have hd1 : HasDerivAt (fun r : ℝ ↦ (x - lam) * r) (x - lam) s := by
      simpa using (hasDerivAt_id s).const_mul (x - lam)
    have hd_num : HasDerivAt (fun r : ℝ ↦ -Real.exp ((x - lam) * r) * (x - lam))
        (-((x - lam) * Real.exp ((x - lam) * s)) * (x - lam)) s :=
      ((hd1.exp.fun_neg).mul_const (x - lam)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun r : ℝ ↦ (lam - x) * (u - r)) ((lam - x) * (0 - 1)) s :=
      ((hasDerivAt_const s u).fun_sub (hasDerivAt_id s)).const_mul (lam - x)
    have hd_den : HasDerivAt (fun r : ℝ ↦ x * Real.exp ((lam - x) * (u - r)) - lam)
        (x * ((lam - x) * (0 - 1) * Real.exp ((lam - x) * (u - s)))) s :=
      ((hd2.exp.const_mul x).sub_const lam).congr_deriv (by ring)
    refine (hd_num.div hd_den (hd_ne s hs)).congr_deriv ?_
    dsimp only [mgfFormula]; have hden0 := hd_ne s hs; field_simp [hden0]; ring
  have hcont_int : ContinuousOn
      (fun s : ℝ ↦ lam * Real.exp ((x - lam) * s) * (mgfFormula lam x (u - s)) ^ 2) (uIcc 0 u) := by
    unfold mgfFormula
    exact ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
      ((ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) hd_ne).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int.intervalIntegrable]
  have hxlam : x - lam ≠ 0 := left_ne_zero_of_mul hdom.ne'
  have hd_u : x * Real.exp ((lam - x) * u) - lam ≠ 0 :=
    right_ne_zero_of_mul (mgfFormula_sign hlam hdom hu).ne'
  dsimp only [F, mgfFormula]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  field_simp [hxlam, hd_u]; ring

private lemma mgf_yuleTruncLength_rec (D : ℕ) [NeZero D] {lam t x : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) (n : ℕ) :
    ∫ ω, Real.exp (x * yuleTruncLength D (n + 1) t ω) ∂(yuleMeasure D lam) =
      Real.exp ((x - lam) * t) +
        ∫ s in (0 : ℝ)..t, lam * Real.exp ((x - lam) * s) *
          (∫ ω, Real.exp (x * yuleTruncLength D n (t - s) ω) ∂(yuleMeasure D lam)) ^ 2 := by
  let P := yuleMeasure D lam
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
  let C : ℝ := max 1 (Real.exp (x * (((2 : ℝ) ^ n - 1) * t)))
  let E : ℝ := max 1 (Real.exp (x * t))
  have hE_bound : ∀ s ∈ Icc 0 t, Real.exp (x * s) ≤ E := fun s hs ↦ by
    by_cases hx : 0 ≤ x
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hx)).trans (le_max_right _ _)
    · push Not at hx
      exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le hs.1)).trans
        (le_max_left _ _)
  have hC_bound : ∀ v ∈ Icc 0 t, ∀ ω, Real.exp (x * yuleTruncLength D n v ω) ≤ C := fun v hv ω ↦ by
    by_cases hx : 0 ≤ x
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((yuleTruncLength_le_of_nonneg D n hv.1 ω).trans
          (mul_le_mul_of_nonneg_left hv.2 hpow)) hx)).trans (le_max_right _ _)
    · push Not at hx
      exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le
        (yuleTruncLength_nonneg D n v ω))).trans (le_max_left _ _)
  let Φ : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) → ℝ := fun z ↦
    if ENNReal.ofReal t < z.1 then Real.exp (x * t)
    else Real.exp (x * z.1.toReal) * Real.exp (x * yuleTruncLength D n (t - z.1.toReal) z.2.1) *
      Real.exp (x * yuleTruncLength D n (t - z.1.toReal) z.2.2)
  have hΦ_meas : Measurable Φ := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const ?_
    have hs : Measurable (fun z : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) ↦ z.1.toReal) :=
      ENNReal.measurable_toReal.comp measurable_fst
    exact ((Real.measurable_exp.comp (measurable_const.mul hs)).mul
      (Real.measurable_exp.comp (measurable_const.mul ((measurable_uncurry_yuleTruncLength D n).comp
        ((measurable_const.sub hs).prodMk (measurable_fst.comp measurable_snd)))))).mul
      (Real.measurable_exp.comp (measurable_const.mul ((measurable_uncurry_yuleTruncLength D n).comp
        ((measurable_const.sub hs).prodMk (measurable_snd.comp measurable_snd)))))
  have hΦ_int : Integrable Φ ((expWaitingMeasure lam).prod (P.prod P)) := by
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable
      (E * (1 + C ^ 2)) (ae_of_all _ fun z ↦ ?_)
    dsimp only [Φ]; split_ifs with hgt
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hle := hE_bound t ⟨ht, le_rfl⟩; nlinarith [sq_nonneg C, show 0 ≤ E by positivity]
    · have hs_le : z.1.toReal ≤ t :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (not_lt.mp hgt)).trans_eq
          (ENNReal.toReal_ofReal ht)
      have hts : t - z.1.toReal ∈ Icc 0 t :=
        ⟨sub_nonneg.mpr hs_le, sub_le_self t ENNReal.toReal_nonneg⟩
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      have h1 := hC_bound _ hts z.2.1; have h2 := hC_bound _ hts z.2.2
      have hexp := hE_bound z.1.toReal ⟨ENNReal.toReal_nonneg, hs_le⟩
      have hprod : Real.exp (x * yuleTruncLength D n (t - z.1.toReal) z.2.1) *
          Real.exp (x * yuleTruncLength D n (t - z.1.toReal) z.2.2) ≤ C ^ 2 := by
        nlinarith [Real.exp_nonneg (x * yuleTruncLength D n (t - z.1.toReal) z.2.1)]
      calc Real.exp (x * z.1.toReal) * (Real.exp (x * yuleTruncLength D n (t - z.1.toReal) z.2.1) *
            Real.exp (x * yuleTruncLength D n (t - z.1.toReal) z.2.2))
          ≤ E * C ^ 2 := mul_le_mul hexp hprod (by positivity) (by positivity)
        _ ≤ E * (1 + C ^ 2) := by nlinarith [show 0 ≤ E by positivity]
  have h_lhs : ∫ ω, Real.exp (x * yuleTruncLength D (n + 1) t ω) ∂P =
      ∫ ω, Φ ((ω []).1, (yuleShift [false] ω, yuleShift [true] ω)) ∂P := by
    rcases eq_or_lt_of_le ht with ht0 | hpos
    · subst ht0
      exact integral_congr_ae (by
        filter_upwards [ae_root_wait_pos D lam] with ω hω
        simp [Φ, yuleTruncLength, hω])
    · congr 1 with ω; simp only [Φ, yuleTruncLength, ite_eq_right (not_le.mpr hpos)]
      split_ifs with hwait
      · rfl
      · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  let M : ℝ → ℝ := fun u ↦ ∫ ω, Real.exp (x * yuleTruncLength D n u ω) ∂P
  rw [h_lhs, integral_root_split_eq D hlam.le ht hΦ_meas hΦ_int
    (c_out := Real.exp (x * t)) (fun τ hτ ↦ by simp [Φ, hτ, integral_const, probReal_univ])
    (g_in := fun s ↦ Real.exp (x * s) * (M (t - s)) ^ 2)
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (((measurable_integral_exp_yuleTruncLength D lam x n).comp
        (measurable_const.sub measurable_id)).pow_const 2))
    (fun τ hτ ↦ by
      have h_eq_fn : (fun q : YuleSampleSpace D × YuleSampleSpace D ↦ Φ (τ, q)) =
          fun q ↦ Real.exp (x * τ.toReal) *
            (Real.exp (x * yuleTruncLength D n (t - τ.toReal) q.1) *
              Real.exp (x * yuleTruncLength D n (t - τ.toReal) q.2)) := by
        ext q; simp [Φ, not_lt.mpr hτ, mul_assoc]
      rw [h_eq_fn, integral_const_mul,
        integral_prod_mul (fun ω ↦ Real.exp (x * yuleTruncLength D n (t - τ.toReal) ω))
          (fun ω ↦ Real.exp (x * yuleTruncLength D n (t - τ.toReal) ω)), sq])]
  rw [mul_comm (Real.exp (x * t)), ← Real.exp_add, show -lam * t + x * t = (x - lam) * t by ring]
  congr 2 with s; dsimp only [M]
  rw [← mul_assoc (lam * Real.exp (-lam * s)), mul_assoc lam, ← Real.exp_add,
    show -lam * s + x * s = (x - lam) * s by ring]

private lemma mgf_yuleTruncLength_le (D : ℕ) [NeZero D] {lam t x : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t)
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)) (n : ℕ) {u : ℝ}
    (hu : u ∈ Icc 0 t) :
    ∫ ω, Real.exp (x * yuleTruncLength D n u ω) ∂(yuleMeasure D lam) ≤
      max (mgfFormula lam x t) 1 := by
  let P := yuleMeasure D lam
  let Mmax := max (mgfFormula lam x t) 1
  have hMmax_pos : 0 < Mmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  by_cases hx0 : 0 ≤ x
  · suffices h : ∀ m : ℕ, ∀ v ∈ Icc 0 t,
        ∫ ω, Real.exp (x * yuleTruncLength D m v ω) ∂P ≤ mgfFormula lam x v from
      (h n u hu).trans (mgfFormula_le_max hlam ht hdom hu)
    intro m; induction m with
    | zero =>
      intro v hv
      have h1_le : 1 ≤ mgfFormula lam x v := by
        dsimp only [mgfFormula]
        rcases mul_pos_iff.mp (mgfFormula_sign hlam hdom hv) with ⟨hx, hd⟩ | ⟨hx, hd⟩
        · have hexp_le : Real.exp ((lam - x) * v) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.1)
          rw [le_div_iff₀ hd, one_mul]; nlinarith
        · have hexp_ge : 1 ≤ Real.exp ((lam - x) * v) :=
            Real.one_le_exp (mul_nonneg (by linarith) hv.1)
          rw [le_div_iff_of_neg hd, one_mul]; nlinarith
      simpa [yuleTruncLength, probReal_univ] using h1_le
    | succ m ih =>
      intro v hv
      have hm_meas : Measurable (fun s : ℝ ↦
          (∫ ω, Real.exp (x * yuleTruncLength D m (v - s) ω) ∂P) ^ 2) :=
        ((measurable_integral_exp_yuleTruncLength D lam x m).comp
          (measurable_const.sub measurable_id)).pow_const 2
      have hf_meas : Measurable (fun s : ℝ ↦ (mgfFormula lam x (v - s)) ^ 2) := by
        unfold mgfFormula; fun_prop
      have hvs_mem : ∀ {s : ℝ}, s ∈ Icc 0 v → v - s ∈ Icc 0 t := fun {s} hs ↦
        ⟨sub_nonneg.mpr hs.2, (sub_le_self v hs.1).trans hv.2⟩
      have h_int_le :
          ∫ s in (0 : ℝ)..v, lam * Real.exp ((x - lam) * s) *
            (∫ ω, Real.exp (x * yuleTruncLength D m (v - s) ω) ∂P) ^ 2 ≤
          ∫ s in (0 : ℝ)..v, lam * Real.exp ((x - lam) * s) * (mgfFormula lam x (v - s)) ^ 2 :=
        intervalIntegral.integral_mono_on hv.1
          (intervalIntegrable_exp_mul_of_bdd hv.1 hlam.le hm_meas (M := Mmax ^ 2) fun s hs ↦ by
            have hm_nn : 0 ≤ ∫ ω, Real.exp (x * yuleTruncLength D m (v - s) ω) ∂P :=
              integral_nonneg fun ω ↦ Real.exp_nonneg _
            have := (ih _ (hvs_mem ⟨hs.1.le, hs.2⟩)).trans
              (mgfFormula_le_max hlam ht hdom (hvs_mem ⟨hs.1.le, hs.2⟩))
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
          (intervalIntegrable_exp_mul_of_bdd hv.1 hlam.le hf_meas (M := Mmax ^ 2) fun s hs ↦ by
            have := mgfFormula_pos hlam hdom (hvs_mem ⟨hs.1.le, hs.2⟩)
            have := mgfFormula_le_max hlam ht hdom (hvs_mem ⟨hs.1.le, hs.2⟩)
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
          fun s hs ↦ by
            have : 0 ≤ ∫ ω, Real.exp (x * yuleTruncLength D m (v - s) ω) ∂P :=
              integral_nonneg fun ω ↦ Real.exp_nonneg _
            have := ih (v - s) (hvs_mem hs)
            exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      rw [mgf_yuleTruncLength_rec D hlam hv.1 m, mgfFormula_int_eq hlam hdom hv]
      exact add_le_add_right h_int_le _
  · push Not at hx0
    have hint : Integrable (fun ω ↦ Real.exp (x * yuleTruncLength D n u ω)) P :=
      Integrable.of_bound (Real.measurable_exp.comp
        (measurable_const.mul (measurable_yuleTruncLength D n u))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg hx0.le (yuleTruncLength_nonneg D n u ω)))
    have hle := integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hx0.le (yuleTruncLength_nonneg D n u ω))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
    exact hle.trans (le_max_right _ _)

private lemma integrable_exp_mul_yuleTotalLength_of_dom (D : ℕ) [NeZero D] {lam t x : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t)
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)) :
    Integrable (fun ω ↦ Real.exp (x * yuleTotalLength D t ω)) (yuleMeasure D lam) := by
  have hmeas : Measurable (fun ω : YuleSampleSpace D ↦ Real.exp (x * yuleTotalLength D t ω)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_yuleTotalLength D t))
  by_cases hx0 : 0 ≤ x
  · refine integrable_of_monotone_ae_tendsto hmeas (fun _ ↦ Real.exp_nonneg _)
      (fun n ↦ Real.measurable_exp.comp (measurable_const.mul (measurable_yuleTruncLength D n t)))
      (fun _ _ ↦ Real.exp_nonneg _)
      (fun ω m n hmn ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
        induction hmn with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (yuleTruncLength_mono_nat D _ t ω)) hx0))
      (by filter_upwards [tendsto_yuleTruncLength_ae D hlam.le ht] with ω hω
          exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hω))
      (fun n ↦ Integrable.of_bound (Real.measurable_exp.comp
        (measurable_const.mul (measurable_yuleTruncLength D n t))).aestronglyMeasurable
        (Real.exp (x * (((2 : ℝ) ^ n - 1) * t))) (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply]
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (yuleTruncLength_le_of_nonneg D n ht ω) hx0)))
      (fun n ↦ mgf_yuleTruncLength_le D hlam ht hdom n ⟨ht, le_rfl⟩)
  · push Not at hx0
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx0.le
        (yuleTotalLength_nonneg D t ω)))

/-- **Lemma 2.3 (integrability of exponential moment)**: `ω ↦ Real.exp (x * yuleTotalLength D t ω)`
is integrable under `yuleMeasure D lam` whenever `D ≥ 1`, `0 < lam`, `0 ≤ t`, and either
`0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)` or `x = lam ∧ lam * t < 1`. -/
theorem integrable_exp_mul_yuleTotalLength (D : ℕ) [NeZero D] {lam t x : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t)
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam) ∨
      (x = lam ∧ lam * t < 1)) :
    Integrable (fun ω ↦ Real.exp (x * yuleTotalLength D t ω)) (yuleMeasure D lam) := by
  rcases hdom with hdom | ⟨hxlam, hlt⟩
  · exact integrable_exp_mul_yuleTotalLength_of_dom D hlam ht hdom
  · have hexists : ∃ x₁ > lam, 0 < (x₁ - lam) * (x₁ * Real.exp ((lam - x₁) * t) - lam) := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact ⟨lam + 1, by linarith, by norm_num⟩
      · let δ := (1 - lam * t) / (2 * t)
        have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
        have hexp : 1 - δ * t ≤ Real.exp ((lam - (lam + δ)) * t) := by
          rw [show (lam - (lam + δ)) * t = -(δ * t) by ring]
          linarith [Real.add_one_le_exp (-(δ * t))]
        have hdt : δ * t = (1 - lam * t) / 2 := by dsimp [δ]; field_simp [ht_pos.ne']
        exact ⟨lam + δ, by linarith, mul_pos (by linarith) (by nlinarith)⟩
    obtain ⟨x₁, hx₁, hdom₁⟩ := hexists
    refine (integrable_exp_mul_yuleTotalLength_of_dom D hlam ht hdom₁).mono'
      (Real.measurable_exp.comp
        (measurable_const.mul (measurable_yuleTotalLength D t))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), hxlam]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx₁.le (yuleTotalLength_nonneg D t ω))

/-- **Lemma 2.3 (moment generating function)**: for `D ≥ 1`, `0 < lam`, `0 ≤ t`, and
`0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)` (covering both `(-∞, lam)` and `(lam, x_*)`
when `lam * t < 1`),
$\mathbb{E}[e^{x \mathcal{L}_\lambda(t)}] = (x - \lambda) / (x e^{(\lambda - x) t} - \lambda)$. -/
theorem mgf_yuleTotalLength (D : ℕ) [NeZero D] {lam t x : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t)
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)) :
    ∫ ω, Real.exp (x * yuleTotalLength D t ω) ∂(yuleMeasure D lam) =
      (x - lam) / (x * Real.exp ((lam - x) * t) - lam) := by
  let ψ : ℝ → ℝ := mgfFormula lam x
  let Mmax : ℝ := max (ψ t) 1
  let E : ℝ := max 1 (Real.exp ((x - lam) * t))
  have hMmax_pos : 0 < Mmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexpE : ∀ s ∈ Icc 0 t, Real.exp ((x - lam) * s) ≤ E := fun s hs ↦ by
    by_cases hx : x ≤ lam
    · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)).trans
        (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by linarith))).trans
        (le_max_right _ _)
  have hdom_u : ∀ u ∈ Icc 0 t, 0 < (x - lam) * (x * Real.exp ((lam - x) * u) - lam) :=
    fun u hu ↦ mgfFormula_sign hlam hdom hu
  let fn : ℕ → ℝ → ℝ := fun n u ↦ ∫ ω, Real.exp (x * yuleTruncLength D n u ω) ∂(yuleMeasure D lam)
  let M : ℝ → ℝ := fun u ↦ ∫ ω, Real.exp (x * yuleTotalLength D u ω) ∂(yuleMeasure D lam)
  let M' : ℝ → ℝ := fun u ↦ if u ∈ Icc 0 t then M u else 0
  have hfn_tend : ∀ u ∈ Icc 0 t, Tendsto (fun n ↦ fn n u) atTop (𝓝 (M u)) := fun u hu ↦ by
    by_cases hx0 : 0 ≤ x
    · refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ Real.exp (x * yuleTotalLength D u ω))
        (fun n ↦ (Real.measurable_exp.comp
          (measurable_const.mul (measurable_yuleTruncLength D n u))).aestronglyMeasurable)
        (integrable_exp_mul_yuleTotalLength D hlam hu.1 (Or.inl (hdom_u u hu))) (fun n ↦ ?_) (by
          filter_upwards [tendsto_yuleTruncLength_ae D hlam.le hu.1] with ω hω
          exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hω))
      filter_upwards [ae_finite_yuleBirthTime_le D hlam.le u] with ω hfin
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (yuleTruncLength_le_yuleTotalLength_of_finite D hu.1 hfin n) hx0)
    · push Not at hx0
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Real.measurable_exp.comp
          (measurable_const.mul (measurable_yuleTruncLength D n u))).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (by
          filter_upwards [tendsto_yuleTruncLength_ae D hlam.le hu.1] with ω hω
          exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hω))
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx0.le
        (yuleTruncLength_nonneg D n u ω))
  have hM'_meas : Measurable M' := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (u : ℝ) ↦ if u ∈ Icc 0 t then fn n u else 0)
      (fun n ↦ Measurable.ite measurableSet_Icc
        (measurable_integral_exp_yuleTruncLength D lam x n) measurable_const)
      (tendsto_pi_nhds.mpr fun u ↦ ?_)
    by_cases hu : u ∈ Icc 0 t
    · simp only [M', ite_eq_left hu]; exact hfn_tend u hu
    · simp only [M', ite_eq_right hu, tendsto_const_nhds]
  have hM'_bdd : ∀ u ∈ Icc 0 t, 0 ≤ M' u ∧ M' u ≤ Mmax := fun u hu ↦ by
    simp only [M', ite_eq_left hu]
    exact ⟨integral_nonneg fun ω ↦ Real.exp_nonneg _,
      le_of_tendsto' (hfn_tend u hu) fun n ↦ mgf_yuleTruncLength_le D hlam ht hdom n hu⟩
  have hψ_meas : Measurable ψ := by unfold ψ mgfFormula; fun_prop
  have hM'_rec : ∀ u ∈ Icc 0 t, M' u = Real.exp ((x - lam) * u) +
      ∫ s in (0 : ℝ)..u, lam * Real.exp ((x - lam) * s) * (M' (u - s)) ^ 2 := by
    intro u hu
    have hlim_lhs : Tendsto (fun n ↦ fn (n + 1) u) atTop (𝓝 (M' u)) := by
      simp only [M', ite_eq_left hu]; exact (hfn_tend u hu).comp (tendsto_add_atTop_nat 1)
    have hlim_int : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..u, lam * Real.exp ((x - lam) * s) *
        (fn n (u - s)) ^ 2) atTop
        (𝓝 (∫ s in (0 : ℝ)..u, lam * Real.exp ((x - lam) * s) * (M' (u - s)) ^ 2)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ lam * E * Mmax ^ 2) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n ↦
          ((measurable_const.mul (Real.measurable_exp.comp
            (measurable_const.mul measurable_id))).mul
            (((measurable_integral_exp_yuleTruncLength D lam x n).comp
              (measurable_const.sub measurable_id)).pow_const 2)).aestronglyMeasurable
      · refine Eventually.of_forall fun n ↦ ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le hu.1] at hs
        have hvs : u - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, (sub_le_self u hs.1.le).trans hu.2⟩
        have hEs := hexpE s ⟨hs.1.le, hs.2.trans hu.2⟩
        have hfn_nn : 0 ≤ fn n (u - s) := integral_nonneg fun ω ↦ Real.exp_nonneg _
        have hfn_le := mgf_yuleTruncLength_le D hlam ht hdom n hvs
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _)),
          Real.norm_of_nonneg (sq_nonneg _)]
        change lam * Real.exp ((x - lam) * s) * fn n (u - s) ^ 2 ≤ lam * E * Mmax ^ 2
        gcongr
      · refine ae_of_all _ fun s hs ↦ ?_; rw [uIoc_of_le hu.1] at hs
        have hvs : u - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, (sub_le_self u hs.1.le).trans hu.2⟩
        have ht_s : Tendsto (fun n ↦ fn n (u - s)) atTop (𝓝 (M' (u - s))) := by
          simp only [M', ite_eq_left hvs]; exact hfn_tend (u - s) hvs
        exact (ht_s.pow 2).const_mul _
    rw [show (fun n ↦ fn (n + 1) u) = fun n ↦ Real.exp ((x - lam) * u) +
      ∫ s in (0 : ℝ)..u, lam * Real.exp ((x - lam) * s) * (fn n (u - s)) ^ 2 from
        funext fun n ↦ mgf_yuleTruncLength_rec D hlam hu.1 n] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.add hlim_int)
  have hdiff_bdd : ∀ u ∈ Icc 0 t, |M' u - ψ u| ≤ Mmax := fun u hu ↦ by
    rw [abs_le]; exact ⟨by linarith [(hM'_bdd u hu).1, mgfFormula_le_max hlam ht hdom hu],
      by linarith [(hM'_bdd u hu).2, (mgfFormula_pos hlam hdom hu).le]⟩
  have hdiff_int : ∀ u ∈ Icc 0 t, IntervalIntegrable (fun s ↦ M' s - ψ s) volume 0 u :=
    fun u hu ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr <|
      Integrable.of_bound (hM'_meas.sub hψ_meas).aestronglyMeasurable Mmax <|
        (ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hdiff_bdd s ⟨hs.1.le, hs.2.trans hu.2⟩
  have h_int_sq : ∀ (F : ℝ → ℝ) (hFm : Measurable F) (hFb : ∀ v ∈ Icc 0 t, 0 ≤ F v ∧ F v ≤ Mmax)
      (u : ℝ) (hu : u ∈ Icc 0 t),
      IntervalIntegrable (fun s ↦ lam * Real.exp ((x - lam) * s) * (F (u - s)) ^ 2) volume 0 u :=
    fun F hFm hFb u hu ↦ intervalIntegrable_exp_mul_of_bdd hu.1 hlam.le
      ((hFm.comp (measurable_const.sub measurable_id)).pow_const 2) (M := Mmax ^ 2) fun s hs ↦ by
        have hvs : u - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, (sub_le_self u hs.1.le).trans hu.2⟩
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(hFb _ hvs).1, (hFb _ hvs).2]
  have hzero := eq_of_le_const_mul_integral (by positivity : 0 ≤ lam * E * (2 * Mmax))
    hdiff_int hdiff_bdd (fun u hu ↦ by
      have hψ_bdd : ∀ v ∈ Icc 0 t, 0 ≤ ψ v ∧ ψ v ≤ Mmax := fun v hv ↦
        ⟨(mgfFormula_pos hlam hdom hv).le, mgfFormula_le_max hlam ht hdom hv⟩
      have hsub_eq : M' u - ψ u = ∫ s in (0 : ℝ)..u,
          (lam * Real.exp ((x - lam) * s) * (M' (u - s)) ^ 2 -
           lam * Real.exp ((x - lam) * s) * (ψ (u - s)) ^ 2) := by
        rw [hM'_rec u hu, show ψ u = mgfFormula lam x u from rfl, mgfFormula_int_eq hlam hdom hu,
          add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (h_int_sq M' hM'_meas hM'_bdd u hu)
            (h_int_sq ψ hψ_meas hψ_bdd u hu)]
      have h_rhs_int : IntervalIntegrable
          (fun s ↦ (lam * E * (2 * Mmax)) * |M' (u - s) - ψ (u - s)|) volume 0 u := by
        have h1 := ((hdiff_int u hu).comp_sub_left u).abs.const_mul (lam * E * (2 * Mmax))
        rw [sub_self, sub_zero] at h1; exact h1.symm
      rw [hsub_eq]
      calc |∫ s in (0 : ℝ)..u, (lam * Real.exp ((x - lam) * s) * (M' (u - s)) ^ 2 -
              lam * Real.exp ((x - lam) * s) * (ψ (u - s)) ^ 2)|
          ≤ ∫ s in (0 : ℝ)..u, |lam * Real.exp ((x - lam) * s) * (M' (u - s)) ^ 2 -
              lam * Real.exp ((x - lam) * s) * (ψ (u - s)) ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs hu.1
        _ ≤ ∫ s in (0 : ℝ)..u, (lam * E * (2 * Mmax)) * |M' (u - s) - ψ (u - s)| := by
            refine intervalIntegral.integral_mono_on hu.1
              ((h_int_sq M' hM'_meas hM'_bdd u hu).sub
                (h_int_sq ψ hψ_meas hψ_bdd u hu)).abs h_rhs_int fun s hs ↦ ?_
            have hvs : u - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, (sub_le_self u hs.1).trans hu.2⟩
            have hEs := hexpE s ⟨hs.1, hs.2.trans hu.2⟩
            have hMv := hM'_bdd (u - s) hvs; have hψv := hψ_bdd (u - s) hvs
            rw [show lam * Real.exp ((x - lam) * s) * (M' (u - s)) ^ 2 -
                  lam * Real.exp ((x - lam) * s) * (ψ (u - s)) ^ 2 =
                lam * Real.exp ((x - lam) * s) *
                  ((M' (u - s) + ψ (u - s)) * (M' (u - s) - ψ (u - s))) by ring,
              abs_mul, abs_mul, abs_mul, abs_of_nonneg hlam.le, abs_of_nonneg (Real.exp_nonneg _),
              abs_of_nonneg (by linarith [hMv.1, hψv.1]), ← mul_assoc]
            have hm₁ : lam * Real.exp ((x - lam) * s) ≤ lam * E :=
              mul_le_mul_of_nonneg_left hEs hlam.le
            have hm₂ : M' (u - s) + ψ (u - s) ≤ 2 * Mmax := by linarith [hMv.2, hψv.2]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hm₁ hm₂ (by linarith [hMv.1, hψv.1]) (by positivity))
              (abs_nonneg _)
        _ = (lam * E * (2 * Mmax)) * ∫ s in (0 : ℝ)..u, |M' s - ψ s| := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_sub_left (fun r ↦ |M' r - ψ r|) u,
              sub_self, sub_zero]) t ⟨ht, le_rfl⟩
  have hMt : M' t = M t := ite_eq_left ⟨ht, le_rfl⟩
  dsimp only [M, ψ, mgfFormula] at hzero hMt; linarith

private lemma exp_sub_one_div_le_exp_two {x₀ x y : ℝ} (hx₀ : 0 < x₀) (hx_pos : 0 < x)
    (hx_le : x ≤ x₀) (hy : 0 ≤ y) :
    0 ≤ (Real.exp (x * y) - 1) / x ∧
      (Real.exp (x * y) - 1) / x ≤ Real.exp (2 * x₀ * y) / x₀ := by
  have h1 : 1 ≤ Real.exp (x * y) := Real.one_le_exp (mul_nonneg hx_pos.le hy)
  refine ⟨div_nonneg (sub_nonneg.mpr h1) hx_pos.le, ?_⟩
  have h_mvt : Real.exp (x * y) - 1 ≤ (x * y) * Real.exp (x * y) := by
    have hneg := Real.add_one_le_exp (-(x * y))
    rw [Real.exp_neg] at hneg
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_nonneg (x * y))
    rw [inv_mul_cancel₀ (Real.exp_ne_zero _)] at hmul; linarith
  have h_div : (Real.exp (x * y) - 1) / x ≤ y * Real.exp (x * y) := by
    rw [div_le_iff₀ hx_pos]; linarith
  have h_lin : x₀ * y ≤ Real.exp (x₀ * y) - 1 := by linarith [Real.add_one_le_exp (x₀ * y)]
  have hexp_mono : Real.exp (x * y) ≤ Real.exp (x₀ * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx_le hy)
  have h2 : (x₀ * y) * Real.exp (x₀ * y) ≤ Real.exp (2 * x₀ * y) := by
    have h_e2 : Real.exp (x₀ * y) * Real.exp (x₀ * y) = Real.exp (2 * x₀ * y) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_nonneg (x₀ * y), Real.one_le_exp (mul_nonneg hx₀.le hy)]
  rw [le_div_iff₀ hx₀]
  calc (Real.exp (x * y) - 1) / x * x₀
      ≤ (y * Real.exp (x * y)) * x₀ := mul_le_mul_of_nonneg_right h_div hx₀.le
    _ = (x₀ * y) * Real.exp (x * y) := by ring
    _ ≤ (x₀ * y) * Real.exp (x₀ * y) := mul_le_mul_of_nonneg_left hexp_mono (by positivity)
    _ ≤ Real.exp (2 * x₀ * y) := h2

/-- **Lemma 2.3 (integrability of total length)**: `yuleTotalLength D t` is integrable under
`yuleMeasure D lam` for `D ≥ 1`, `0 < lam`, and `0 ≤ t`. -/
theorem integrable_yuleTotalLength (D : ℕ) [NeZero D] {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    Integrable (yuleTotalLength D t) (yuleMeasure D lam) := by
  let x₀ : ℝ := lam / (2 * Real.exp (lam * t) + 2)
  have hx₀ : 0 < x₀ := by positivity
  have hx₀_lt : x₀ < lam := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.one_le_exp (mul_nonneg hlam.le ht)]
  have hdom₀ : x₀ * Real.exp ((lam - x₀) * t) < lam := by
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : lam - x₀ ≤ lam) ht)
    have hmul : x₀ * Real.exp (lam * t) < lam := by
      dsimp only [x₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [Real.exp_nonneg (lam * t)]
    nlinarith
  refine ((integrable_exp_mul_yuleTotalLength D hlam ht (Or.inl
    (mul_pos_of_neg_of_neg (sub_neg.mpr hx₀_lt) (sub_neg.mpr hdom₀)))).div_const x₀).mono'
    (measurable_yuleTotalLength D t).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (yuleTotalLength_nonneg D t ω), le_div_iff₀ hx₀]
  linarith [Real.add_one_le_exp (x₀ * yuleTotalLength D t ω),
    Real.one_le_exp (mul_nonneg hx₀.le (yuleTotalLength_nonneg D t ω))]

/-- **Lemma 2.3 (expected total length)**: for `D ≥ 1`, `0 < lam`, and
`0 ≤ t`, $\mathbb{E}[\mathcal{L}_\lambda(t)] = (e^{\lambda t} - 1) / \lambda$. -/
theorem integral_yuleTotalLength (D : ℕ) [NeZero D] {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ ω, yuleTotalLength D t ω ∂(yuleMeasure D lam) = (Real.exp (lam * t) - 1) / lam := by
  let P := yuleMeasure D lam
  let x₀ : ℝ := lam / (4 * Real.exp (lam * t) + 4)
  have hx₀ : 0 < x₀ := by positivity
  let seq : ℕ → ℝ := fun n ↦ x₀ / ((n : ℝ) + 1)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
  have hseq_le : ∀ n, seq n ≤ x₀ := fun n ↦
    div_le_self hx₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hdom_of_le : ∀ {y : ℝ}, 0 < y → y ≤ 2 * x₀ →
      y * Real.exp ((lam - y) * t) < lam ∧
        0 < (y - lam) * (y * Real.exp ((lam - y) * t) - lam) := fun {y} hy0 hyle ↦ by
    have h2x₀_lt : 2 * x₀ < lam := by
      dsimp only [x₀]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Real.one_le_exp (mul_nonneg hlam.le ht)]
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : lam - y ≤ lam) ht)
    have hmul : (2 * x₀) * Real.exp (lam * t) < lam := by
      dsimp only [x₀]; rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [Real.exp_nonneg (lam * t)]
    have hdm : y * Real.exp ((lam - y) * t) < lam := by nlinarith [Real.exp_nonneg ((lam - y) * t)]
    exact ⟨hdm, mul_pos_of_neg_of_neg (sub_neg.mpr (hyle.trans_lt h2x₀_lt)) (sub_neg.mpr hdm)⟩
  have hseq_tend : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_dom_conv : Tendsto (fun n : ℕ ↦ ∫ ω,
      (Real.exp (seq n * yuleTotalLength D t ω) - 1) / seq n ∂P) atTop
      (𝓝 (∫ ω, yuleTotalLength D t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ Real.exp (2 * x₀ * yuleTotalLength D t ω) / x₀)
      (fun n ↦ (((Real.measurable_exp.comp (measurable_const.mul
        (measurable_yuleTotalLength D t))).sub measurable_const).div_const _).aestronglyMeasurable)
      ((integrable_exp_mul_yuleTotalLength D hlam ht
        (Or.inl (hdom_of_le (by positivity) le_rfl).2)).div_const x₀)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · have hb := exp_sub_one_div_le_exp_two hx₀ (hseq_pos n) (hseq_le n)
        (yuleTotalLength_nonneg D t ω)
      rw [Real.norm_of_nonneg hb.1]; exact hb.2
    · have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (r * yuleTotalLength D t ω))
          (Real.exp (0 * yuleTotalLength D t ω) * yuleTotalLength D t ω) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (yuleTotalLength D t ω)).exp
      have hslope := hd.tendsto_slope_zero
      simp only [zero_add, zero_mul, Real.exp_zero, one_mul, smul_eq_mul, inv_mul_eq_div] at hslope
      exact hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_tend,
        Eventually.of_forall fun n ↦ (hseq_pos n).ne'⟩)
  have h_eval_seq : (fun n : ℕ ↦ ∫ ω, (Real.exp (seq n * yuleTotalLength D t ω) - 1) / seq n ∂P) =
      fun n : ℕ ↦
        (1 - Real.exp ((lam - seq n) * t)) / (seq n * Real.exp ((lam - seq n) * t) - lam) := by
    ext n
    obtain ⟨hdm_n, hdom_n⟩ := hdom_of_le (hseq_pos n) (by linarith [hseq_le n])
    have hint_n := integrable_exp_mul_yuleTotalLength D hlam ht (Or.inl hdom_n)
    rw [integral_div, integral_sub hint_n (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, mul_one, mgf_yuleTotalLength D hlam ht hdom_n]
    field_simp [(hseq_pos n).ne', (sub_neg.mpr hdm_n).ne]; ring
  have h_lim_formula : Tendsto (fun n : ℕ ↦
      (1 - Real.exp ((lam - seq n) * t)) / (seq n * Real.exp ((lam - seq n) * t) - lam)) atTop
      (𝓝 ((Real.exp (lam * t) - 1) / lam)) := by
    have h_exp : Tendsto (fun n : ℕ ↦ Real.exp ((lam - seq n) * t)) atTop
        (𝓝 (Real.exp (lam * t))) := (Real.continuous_exp.tendsto _).comp
      (by simpa using ((tendsto_const_nhds (x := lam)).sub hseq_tend).mul_const t)
    have h_den : Tendsto (fun n : ℕ ↦ seq n * Real.exp ((lam - seq n) * t) - lam) atTop
        (𝓝 (-lam)) := by simpa using (hseq_tend.mul h_exp).sub (tendsto_const_nhds (x := lam))
    rw [show (Real.exp (lam * t) - 1) / lam = (1 - Real.exp (lam * t)) / (-lam) by
      rw [div_neg, ← neg_div, neg_sub]]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp).div h_den (neg_ne_zero.mpr hlam.ne')
  rw [h_eval_seq] at h_dom_conv
  exact tendsto_nhds_unique h_dom_conv h_lim_formula

end LengthMGF

/-! ### 3. Planar tubular neighborhood area $\mathcal{A}_r^\lambda(t)$ in $\mathbb{R}^2$ -/

section TubeArea

/-- Area $\mathcal{A}_r(t)$ of the closed $r$-neighborhood of `yuleTreeSet 0 t ω` in
$\mathbb{R}^2$. -/
@[expose] def yuleTubeArea (r t : ℝ) (ω : YuleSampleSpace 2) : ℝ :=
  volume.real {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet 0 t ω) ≤ r}

theorem yuleTubeArea_def (r t : ℝ) (ω : YuleSampleSpace 2) :
    yuleTubeArea r t ω =
      volume.real {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet 0 t ω) ≤ r} := rfl

theorem yuleTubeArea_nonneg (r t : ℝ) (ω : YuleSampleSpace 2) : 0 ≤ yuleTubeArea r t ω :=
  measureReal_nonneg

private lemma tubeSet_subset_closedBall (r t : ℝ) (ω : YuleSampleSpace 2) :
    {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet 0 t ω) ≤ r} ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max t 0 + r) := by
  intro y hy; simp only [Set.mem_ofPred_eq, mem_closedBall, dist_zero_right] at hy ⊢
  have hcl : infDist y (yuleTreeCompact 0 t ω : Set (EuclideanSpace ℝ (Fin 2))) ≤ r := by
    rw [coe_yuleTreeCompact, infDist_closure]; exact hy
  obtain ⟨z, hz, hdist⟩ := (yuleTreeCompact 0 t ω).isCompact.exists_infDist_eq_dist
    (yuleTreeCompact 0 t ω).nonempty y
  have hz_ball := closure_minimal (yuleTreeSet_subset_closedBall 0 t ω) isClosed_closedBall hz
  rw [mem_closedBall, dist_zero_right] at hz_ball
  calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
    _ ≤ dist y z + dist z 0 := dist_triangle y z 0
    _ = infDist y (yuleTreeCompact 0 t ω : Set _) + ‖z‖ := by rw [hdist, dist_zero_right]
    _ ≤ max t 0 + r := by linarith

private lemma volume_tubeSet_ne_top (r t : ℝ) (ω : YuleSampleSpace 2) :
    volume {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet 0 t ω) ≤ r} ≠ ⊤ :=
  ((measure_mono (tubeSet_subset_closedBall r t ω)).trans_lt measure_closedBall_lt_top).ne

private lemma volume_real_closedBall_fin_two (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (sq_nonneg r),
    ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- Lower bound $\pi r^2 \le \mathcal{A}_r^\lambda(t)$ for `0 ≤ r` (`0 ∈ yuleTreeSet 0 t ω`). -/
theorem pi_mul_sq_le_yuleTubeArea {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (ω : YuleSampleSpace 2) :
    Real.pi * r ^ 2 ≤ yuleTubeArea r t ω := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet 0 t ω) ≤ r} := fun y hy ↦
    (infDist_le_dist_of_mem (mem_yuleTreeSet_self 0 t ω)).trans (mem_closedBall.mp hy)
  calc Real.pi * r ^ 2 = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
        (volume_real_closedBall_fin_two 0 hr).symm
    _ ≤ yuleTubeArea r t ω := measureReal_mono hsub (volume_tubeSet_ne_top r t ω)

private lemma euclidean_fin_two_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private def orthoFinTwo (a c sgn : ℝ) (h : a ^ 2 + c ^ 2 = 1) (hsgn : sgn ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![a * z 0 - sgn * c * z 1, c * z 0 + sgn * a * z 1]
  invFun w := WithLp.toLp 2 ![a * w 0 + c * w 1, -sgn * c * w 0 + sgn * a * w 1]
  map_add' z w := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' r z := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv z := by
    ext i; fin_cases i <;> dsimp
    · linear_combination (z 0) * h
    · linear_combination (sgn ^ 2 * z 1) * h + (z 1) * hsgn
  right_inv w := by
    ext i; fin_cases i <;> dsimp
    · linear_combination (w 0) * h + (c ^ 2 * w 0 - a * c * w 1) * hsgn
    · linear_combination (w 1) * h + (a ^ 2 * w 1 - c * a * w 0) * hsgn
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [euclidean_fin_two_norm_sq, euclidean_fin_two_norm_sq]
    change (a * z 0 - sgn * c * z 1) ^ 2 + (c * z 0 + sgn * a * z 1) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2
    linear_combination (z 0 ^ 2 + sgn ^ 2 * z 1 ^ 2) * h + (z 1 ^ 2) * hsgn

private lemma volume_real_half_closedBall_fin_two {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {z | z 0 ≤ 0}) =
      Real.pi * r ^ 2 / 2 ∧
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {z | 0 ≤ z 0}) =
      Real.pi * r ^ 2 / 2 := by
  let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r ∩ {z | z 0 ≤ 0}
  let H₂ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r ∩ {z | 0 ≤ z 0}
  let Refl := orthoFinTwo (-1) 0 1 (by norm_num) (by norm_num)
  have hH₂_meas : MeasurableSet H₂ :=
    measurableSet_closedBall.inter (measurableSet_le measurable_const
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable)
  have hpre : Refl ⁻¹' H₂ = H₁ := by
    ext z; simp only [mem_preimage, H₁, H₂, mem_inter_iff, mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hz0 : Refl z 0 = -z 0 := by change (-1) * z 0 - 1 * 0 * z 1 = -z 0; ring
    rw [hz0]; constructor <;> intro h <;> linarith
  have h_eq_vol : volume.real H₁ = volume.real H₂ := by
    rw [← hpre, measureReal_def, Refl.measurePreserving.measure_preimage hH₂_meas.nullMeasurableSet,
      ← measureReal_def]
  have hunion : H₁ ∪ H₂ = closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    ext z; simp only [H₁, H₂, mem_union, mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hz ↦ (le_total (z 0) 0).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩)⟩
  have hinter_null : volume (H₁ ∩ H₂) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) (by
      have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1))
          volume (volume.prod volume) :=
        (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
      rw [hmp.measure_preimage
            ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, Real.volume_singleton, zero_mul])
    simp only [H₁, H₂, mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_univ,
      and_true, Set.mem_ofPred_eq] at hz ⊢
    exact le_antisymm hz.1.2 hz.2.2
  have hsum : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
      volume.real H₁ + volume.real H₂ := by
    have hu := measure_union_add_inter (μ := volume) H₁ hH₂_meas
    rw [hunion, hinter_null, add_zero] at hu
    rw [measureReal_def, hu, measureReal_def, measureReal_def]
    exact ENNReal.toReal_add
      ((measure_mono (μ := volume) inter_subset_left).trans_lt measure_closedBall_lt_top).ne
      ((measure_mono (μ := volume) inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  rw [volume_real_closedBall_fin_two 0 hr] at hsum; exact ⟨by linarith, by linarith⟩

private lemma volume_real_rect_fin_two {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) :
    volume.real {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc 0 ℓ ∧ z 1 ∈ Icc (-r) r} =
      2 * r * ℓ := by
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1))
      volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc 0 ℓ ∧ z 1 ∈ Icc (-r) r} =
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) ⁻¹' (Icc (0 : ℝ) ℓ ×ˢ Icc (-r) r) := by
    ext z; simp [and_left_comm, and_assoc]
  rw [measureReal_def, hpre,
    hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]; ring

private lemma bddBelow_dist {α : Type*} [PseudoMetricSpace α] (x : α) (s : Set α) :
    BddBelow (range fun y : ↥s ↦ dist x ↑y) := ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩

private lemma isometry_infDist_image {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} (hf : Isometry f) (x : α) (s : Set α) :
    infDist (f x) (f '' s) = infDist x s := by
  by_cases hs : s.Nonempty
  · have : Nonempty s := hs.to_subtype; have : Nonempty (f '' s) := (hs.image f).to_subtype
    rw [infDist_eq_iInf, infDist_eq_iInf]
    exact le_antisymm
      (le_ciInf fun y ↦
        (ciInf_le (bddBelow_dist (f x) (f '' s)) ⟨f y.1, ⟨y.1, y.2, rfl⟩⟩).trans_eq
          (hf.dist_eq x y.1))
      (le_ciInf fun ⟨_, y, hy, rfl⟩ ↦
        (ciInf_le (bddBelow_dist x s) ⟨y, hy⟩).trans_eq (hf.dist_eq x y).symm)
  · rw [not_nonempty_iff_eq_empty.mp hs, image_empty, infDist_empty, infDist_empty]

private lemma infDist_union {α : Type*} [PseudoMetricSpace α] (y : α) (A B : Set α)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    infDist y (A ∪ B) = min (infDist y A) (infDist y B) := by
  have : Nonempty A := hA.to_subtype; have : Nonempty B := hB.to_subtype
  have : Nonempty (A ∪ B : Set α) := ⟨⟨hA.choose, Or.inl hA.choose_spec⟩⟩
  rw [infDist_eq_iInf, infDist_eq_iInf, infDist_eq_iInf]
  refine le_antisymm
    (le_min (le_ciInf fun a ↦ ciInf_le (bddBelow_dist y (A ∪ B)) ⟨a.1, Or.inl a.2⟩)
      (le_ciInf fun b ↦ ciInf_le (bddBelow_dist y (A ∪ B)) ⟨b.1, Or.inr b.2⟩))
    (le_ciInf fun x ↦ ?_)
  rcases x.2 with hx | hx
  · exact (min_le_left _ _).trans (ciInf_le (bddBelow_dist y A) ⟨x.1, hx⟩)
  · exact (min_le_right _ _).trans (ciInf_le (bddBelow_dist y B) ⟨x.1, hx⟩)

private lemma volume_real_tube_seg_le (a : EuclideanSpace ℝ (Fin 2))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) :
    volume.real {y : EuclideanSpace ℝ (Fin 2) |
      infDist y ((fun s : ℝ ↦ a + s • (v : EuclideanSpace ℝ (Fin 2))) '' Icc 0 ℓ) ≤ r} ≤
      2 * r * ℓ + Real.pi * r ^ 2 := by
  let v₀ : ℝ := v.1 0; let v₁ : ℝ := v.1 1
  have hv_sq : v₀ ^ 2 + v₁ ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) (norm_eq_of_mem_sphere v)
    rw [euclidean_fin_two_norm_sq, one_pow] at hsq; exact hsq
  let R := orthoFinTwo v₀ v₁ 1 hv_sq (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hRe₀ : R e₀ = v.1 := by
    ext i; fin_cases i
    · change v₀ * 1 - 1 * v₁ * 0 = v₀; ring
    · change v₁ * 1 + 1 * v₀ * 0 = v₁; ring
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := (fun s : ℝ ↦ s • e₀) '' Icc 0 ℓ
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun s : ℝ ↦ a + s • (v : EuclideanSpace ℝ (Fin 2))) '' Icc 0 ℓ
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ a + R z
  have hφ_iso : Isometry φ := (IsometryEquiv.addLeft a).isometry.comp R.isometry
  have hφ_mp : MeasurePreserving φ volume volume :=
    (measurePreserving_add_left volume a).comp R.measurePreserving
  have hφ_img : φ '' S₀ = S := by
    ext y; simp only [S₀, S, φ, mem_image, exists_exists_and_eq_and]
    exact exists_congr fun s ↦ and_congr_right fun _ ↦ by rw [map_smul, hRe₀]
  have hpre : φ ⁻¹' {y | infDist y S ≤ r} = {z | infDist z S₀ ≤ r} := by
    ext z; simp only [mem_preimage, Set.mem_ofPred_eq, ← hφ_img]
    rw [isometry_infDist_image hφ_iso]
  have hmeas_S : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | infDist y S ≤ r} :=
    (isClosed_le (continuous_infDist_pt S) continuous_const).measurableSet
  rw [measureReal_def, ← hφ_mp.measure_preimage hmeas_S.nullMeasurableSet, hpre, ← measureReal_def]
  let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r ∩ {z | z 0 ≤ 0}
  let Rect : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Icc 0 ℓ ∧ z 1 ∈ Icc (-r) r}
  let H₂ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r ∩ {z | 0 ≤ z 0}
  let H₂' : Set (EuclideanSpace ℝ (Fin 2)) := (ℓ • e₀ + ·) '' H₂
  have hS₀_comp : IsCompact S₀ := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hS₀_ne : S₀.Nonempty := ⟨0, ⟨0, ⟨le_rfl, hℓ⟩, by simp⟩⟩
  have hcov : {z : EuclideanSpace ℝ (Fin 2) | infDist z S₀ ≤ r} ⊆ H₁ ∪ Rect ∪ H₂' := by
    intro z hz; simp only [Set.mem_ofPred_eq] at hz
    obtain ⟨p, hp, hdist⟩ := hS₀_comp.exists_infDist_eq_dist hS₀_ne z
    rw [hdist] at hz; rcases hp with ⟨s, hs, rfl⟩
    have hsq : (z 0 - s) ^ 2 + (z 1) ^ 2 ≤ r ^ 2 := by
      have h1 : dist z (s • e₀) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hz 2
      rw [dist_eq_norm, euclidean_fin_two_norm_sq] at h1
      simpa [e₀, Matrix.cons_val_zero, Matrix.cons_val_one] using h1
    by_cases hz0 : z 0 ≤ 0
    · exact Or.inl (Or.inl ⟨by
        rw [mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ hr
        rw [euclidean_fin_two_norm_sq]; nlinarith [hs.1], hz0⟩)
    · push Not at hz0; by_cases hzℓ : z 0 ≤ ℓ
      · refine Or.inl (Or.inr ⟨⟨hz0.le, hzℓ⟩, abs_le.mp ?_⟩)
        refine le_of_sq_le_sq ?_ hr; rw [sq_abs]; nlinarith [sq_nonneg (z 0 - s)]
      · push Not at hzℓ; refine Or.inr ⟨z - ℓ • e₀, ⟨?_, ?_⟩, add_sub_cancel _ _⟩
        · rw [mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ hr
          rw [euclidean_fin_two_norm_sq]
          have hc0 : (z - ℓ • e₀) 0 = z 0 - ℓ := by simp [e₀, Matrix.cons_val_zero]
          have hc1 : (z - ℓ • e₀) 1 = z 1 := by simp [e₀, Matrix.cons_val_one]
          rw [hc0, hc1]; nlinarith [hs.2]
        · change 0 ≤ (z - ℓ • e₀) 0; simp [e₀, Matrix.cons_val_zero]; linarith
  have hH₂'_vol : volume.real H₂' = Real.pi * r ^ 2 / 2 := by
    have heq : H₂' = (-(ℓ • e₀) + ·) ⁻¹' H₂ := by
      ext z; simp only [H₂', mem_image, mem_preimage]
      exact ⟨fun ⟨w, hw, h⟩ ↦ by rw [← h]; simpa using hw, fun h ↦ ⟨-(ℓ • e₀) + z, h, by abel⟩⟩
    have hH₂_meas : MeasurableSet H₂ :=
      measurableSet_closedBall.inter (measurableSet_le measurable_const
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable)
    rw [heq, measureReal_def,
      (measurePreserving_add_left volume (-(ℓ • e₀))).measure_preimage hH₂_meas.nullMeasurableSet,
      ← measureReal_def, (volume_real_half_closedBall_fin_two hr).2]
  have hH₁_ne : volume H₁ ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  have hRect_ne : volume Rect ≠ ⊤ := by
    refine ((measure_mono (t := closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ℓ + r))
      fun z hz ↦ ?_).trans_lt measure_closedBall_lt_top).ne
    rw [mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by positivity); rw [euclidean_fin_two_norm_sq]
    nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hH₂'_ne : volume H₂' ≠ ⊤ :=
    ((measure_mono (show H₂' ⊆ closedBall (ℓ • e₀) r from by
      rintro _ ⟨w, hw, rfl⟩; simpa [mem_closedBall, dist_eq_norm] using hw.1)).trans_lt
      measure_closedBall_lt_top).ne
  have hle_u := (measureReal_mono hcov
    (measure_union_ne_top (measure_union_ne_top hH₁_ne hRect_ne) hH₂'_ne)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [(volume_real_half_closedBall_fin_two hr).1, volume_real_rect_fin_two hℓ hr, hH₂'_vol] at hle_u
  linarith

private lemma volume_tubeSet_translate_ne_top (p : EuclideanSpace ℝ (Fin 2)) (r t : ℝ)
    (ω : YuleSampleSpace 2) :
    volume {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet p t ω) ≤ r} ≠ ⊤ := by
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet p t ω) ≤ r} ⊆
      closedBall p (max t 0 + r) := by
    intro y hy; simp only [Set.mem_ofPred_eq] at hy
    have hy0 : -p + y ∈ {z : EuclideanSpace ℝ (Fin 2) | infDist z (yuleTreeSet 0 t ω) ≤ r} := by
      simp only [Set.mem_ofPred_eq]
      rw [← isometry_infDist_image (IsometryEquiv.addLeft p).isometry (-p + y)]
      change infDist (p + (-p + y)) ((p + ·) '' yuleTreeSet 0 t ω) ≤ r
      rwa [add_neg_cancel_left, ← yuleTreeSet_eq_translate p t ω]
    simpa [mem_closedBall, dist_eq_norm, neg_add_eq_sub] using tubeSet_subset_closedBall r t ω hy0
  exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne

private lemma volume_real_tubeSet_translate (p : EuclideanSpace ℝ (Fin 2)) (r t : ℝ)
    (ω : YuleSampleSpace 2) :
    volume.real {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet p t ω) ≤ r} =
      yuleTubeArea r t ω := by
  have h_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet p t ω) ≤ r} :=
    (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
  have hpre : (p + ·) ⁻¹' {y | infDist y (yuleTreeSet p t ω) ≤ r} =
      {y | infDist y (yuleTreeSet 0 t ω) ≤ r} := by
    ext y; simp only [mem_preimage, Set.mem_ofPred_eq, yuleTreeSet_eq_translate p t ω]
    change infDist (IsometryEquiv.addLeft p y)
      (IsometryEquiv.addLeft p '' yuleTreeSet 0 t ω) ≤ r ↔ _
    rw [isometry_infDist_image (IsometryEquiv.addLeft p).isometry]
  rw [yuleTubeArea_def, measureReal_def,
    ← (measurePreserving_add_left volume p).measure_preimage h_meas.nullMeasurableSet,
    hpre, ← measureReal_def]

/-- Upper bound $\mathcal{A}_r^\lambda(t) \le 2 r \mathcal{L}_\lambda(t) +
\frac{\pi r^2}{2} (\mathcal{N}_\lambda(t) + 1)$ for `0 ≤ r`, `0 ≤ t`, and every finite-birth
realization `ω`. -/
theorem yuleTubeArea_le_of_finite {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {ω : YuleSampleSpace 2}
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal t}.Finite) :
    yuleTubeArea r t ω ≤
      2 * r * yuleTotalLength 2 t ω + (Real.pi * r ^ 2 / 2) * ((yuleLeafCount 2 t ω : ℝ) + 1) := by
  classical
  suffices h : ∀ k : ℕ, ∀ (t' : ℝ) (ht' : 0 ≤ t') (ω' : YuleSampleSpace 2)
      (hfin' : {u : List Bool | yuleBirthTime u ω' ≤ ENNReal.ofReal t'}.Finite),
      hfin'.toFinset.card ≤ k →
      yuleTubeArea r t' ω' ≤
        2 * r * yuleTotalLength 2 t' ω' +
          (Real.pi * r ^ 2 / 2) * ((yuleLeafCount 2 t' ω' : ℝ) + 1) from
    h hfin.toFinset.card t ht ω hfin le_rfl
  intro k; induction k with
  | zero =>
    intro _ _ _ hfin' hcard; exfalso
    have := Finset.card_pos.mpr ⟨[], hfin'.mem_toFinset.mpr (by simp)⟩; omega
  | succ k ih =>
    intro t' ht' ω' hfin' hcard
    have hfin'_max : {u : List Bool | yuleBirthTime u ω' ≤ ENNReal.ofReal (max t' 0)}.Finite := by
      simpa [max_eq_left ht'] using hfin'
    by_cases hwait : ENNReal.ofReal t' < (ω' []).1
    · have hleaf : yuleLeafCount 2 t' ω' = 1 := by
        rw [yuleLeafCount_eq_toNat_encard, yuleLeafEncard_of_lt_root_wait ht' hwait]; rfl
      rw [yuleTubeArea_def, yuleTreeSet_of_lt_root_wait 0 ht' hwait,
        yuleTotalLength_of_lt_root_wait ht' hwait, hleaf, Nat.cast_one]
      calc volume.real {y : EuclideanSpace ℝ (Fin 2) |
              infDist y ((fun s : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
                s • ((ω' []).2 : EuclideanSpace ℝ (Fin 2))) '' Icc 0 t') ≤ r}
          ≤ 2 * r * t' + Real.pi * r ^ 2 := volume_real_tube_seg_le 0 (ω' []).2 ht' hr
        _ = 2 * r * t' + Real.pi * r ^ 2 / 2 * (1 + 1) := by ring
    · push Not at hwait
      let s : ℝ := ((ω' []).1).toReal
      let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := (ω' []).2
      let p : EuclideanSpace ℝ (Fin 2) := (0 : EuclideanSpace ℝ (Fin 2)) + s • (v₀ : _)
      let t'' : ℝ := t' - s
      have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
      have ht'' : 0 ≤ t'' := sub_nonneg.mpr
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hwait).trans_eq (ENNReal.toReal_ofReal ht'))
      have hfin_child := child_birthTime_finite hwait hfin'
      have hcard_child := child_birthTime_card_le hwait hfin' hcard
      let seg₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
        (fun u : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) + u • (v₀ : _)) '' Icc 0 s
      let T_L := yuleTreeSet p t'' (yuleShift [false] ω')
      let T_R := yuleTreeSet p t'' (yuleShift [true] ω')
      have hp_seg₀ : p ∈ seg₀ := ⟨s, ⟨hs_nn, le_rfl⟩, rfl⟩
      have hball_seg₀ : closedBall p r ⊆ {y | infDist y seg₀ ≤ r} := fun y hy ↦
        (infDist_le_dist_of_mem hp_seg₀).trans (mem_closedBall.mp hy)
      have hcov : {y : EuclideanSpace ℝ (Fin 2) | infDist y (yuleTreeSet 0 t' ω') ≤ r} ⊆
          {y | infDist y seg₀ ≤ r} ∪ ({y | infDist y T_L ≤ r} \ closedBall p r) ∪
            ({y | infDist y T_R ≤ r} \ closedBall p r) := by
        intro y hy; simp only [Set.mem_ofPred_eq, yuleTreeSet_of_root_wait_le 0 ht' hwait] at hy
        rw [infDist_union y (seg₀ ∪ T_L) T_R ⟨p, Or.inl hp_seg₀⟩ ⟨p, mem_yuleTreeSet_self p t'' _⟩,
          infDist_union y seg₀ T_L ⟨p, hp_seg₀⟩ ⟨p, mem_yuleTreeSet_self p t'' _⟩,
          min_le_iff, min_le_iff] at hy
        rcases hy with (h0 | hL) | hR
        · exact Or.inl (Or.inl h0)
        · exact (em (y ∈ closedBall p r)).elim (fun hbp ↦ Or.inl (Or.inl (hball_seg₀ hbp)))
            fun hbp ↦ Or.inl (Or.inr ⟨hL, hbp⟩)
        · exact (em (y ∈ closedBall p r)).elim (fun hbp ↦ Or.inl (Or.inl (hball_seg₀ hbp)))
            fun hbp ↦ Or.inr ⟨hR, hbp⟩
      have h_sdiff_vol : ∀ b : Bool,
          volume.real ({y : EuclideanSpace ℝ (Fin 2) |
              infDist y (yuleTreeSet p t'' (yuleShift [b] ω')) ≤ r} \ closedBall p r) =
            yuleTubeArea r t'' (yuleShift [b] ω') - Real.pi * r ^ 2 := fun b ↦ by
        rw [measureReal_sdiff (fun y hy ↦ (infDist_le_dist_of_mem
            (mem_yuleTreeSet_self p t'' _)).trans (mem_closedBall.mp hy)) measurableSet_closedBall
            (volume_tubeSet_translate_ne_top p r t'' (yuleShift [b] ω')),
          volume_real_tubeSet_translate, volume_real_closedBall_fin_two p hr]
      have hne_seg₀ : volume {y : EuclideanSpace ℝ (Fin 2) | infDist y seg₀ ≤ r} ≠ ⊤ := by
        refine ((measure_mono (t := closedBall (0 : EuclideanSpace ℝ (Fin 2)) (s + r))
          fun y hy ↦ ?_).trans_lt measure_closedBall_lt_top).ne
        have hcomp : IsCompact seg₀ :=
          isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
        obtain ⟨z, ⟨u, hu, rfl⟩, hdist⟩ := hcomp.exists_infDist_eq_dist ⟨p, hp_seg₀⟩ y
        rw [mem_closedBall, dist_zero_right]
        have h1 : ‖y - ((0 : EuclideanSpace ℝ (Fin 2)) + u • (v₀ : _))‖ ≤ r := by
          rw [← dist_eq_norm, ← hdist]; exact hy
        have h2 : ‖(0 : EuclideanSpace ℝ (Fin 2)) + u • (v₀ : _)‖ ≤ s := by
          rw [zero_add, norm_smul, Real.norm_of_nonneg hu.1, norm_eq_of_mem_sphere v₀, mul_one]
          exact hu.2
        linarith [norm_le_insert' y ((0 : EuclideanSpace ℝ (Fin 2)) + u • (v₀ : _))]
      have hne_c : ∀ b : Bool,
          volume ({y : EuclideanSpace ℝ (Fin 2) |
            infDist y (yuleTreeSet p t'' (yuleShift [b] ω')) ≤ r} \ closedBall p r) ≠ ⊤ :=
        fun b ↦ ((measure_mono Set.sdiff_subset).trans_lt
          (lt_top_iff_ne_top.mpr (volume_tubeSet_translate_ne_top p r t'' _))).ne
      have hleaf_add : yuleLeafCount 2 t' ω' = yuleLeafCount 2 t'' (yuleShift [false] ω') +
          yuleLeafCount 2 t'' (yuleShift [true] ω') := by
        have hfin_leaf : ∀ b : Bool, yuleLeafEncard 2 t'' (yuleShift [b] ω') ≠ ⊤ := fun b ↦ by
          rw [yuleLeafEncard_def, encard_ne_top_iff]
          exact (hfin_child b).subset fun v hv ↦ by
            simpa [isYuleLeafAt_def, max_eq_left ht''] using hv.1
        rw [yuleLeafCount_eq_toNat_encard, yuleLeafEncard_of_root_wait_le ht' hwait,
          ENat.toNat_add (hfin_leaf false) (hfin_leaf true),
          ← yuleLeafCount_eq_toNat_encard, ← yuleLeafCount_eq_toNat_encard]
      have hlen_add := yuleTotalLength_of_root_wait_le ht' hwait hfin'_max
      have hih_L := ih t'' ht'' (yuleShift [false] ω') (hfin_child false) (hcard_child false)
      have hih_R := ih t'' ht'' (yuleShift [true] ω') (hfin_child true) (hcard_child true)
      have hseg_b := volume_real_tube_seg_le (0 : EuclideanSpace ℝ (Fin 2)) v₀ hs_nn hr
      calc yuleTubeArea r t' ω'
          ≤ volume.real {y | infDist y seg₀ ≤ r} +
              volume.real ({y | infDist y T_L ≤ r} \ closedBall p r) +
              volume.real ({y | infDist y T_R ≤ r} \ closedBall p r) :=
            (measureReal_mono hcov
              (measure_union_ne_top (measure_union_ne_top hne_seg₀ (hne_c false))
                (hne_c true))).trans
              ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
        _ ≤ (2 * r * s + Real.pi * r ^ 2) +
              (2 * r * yuleTotalLength 2 t'' (yuleShift [false] ω') +
                Real.pi * r ^ 2 / 2 * ((yuleLeafCount 2 t'' (yuleShift [false] ω') : ℝ) + 1) -
                Real.pi * r ^ 2) +
              (2 * r * yuleTotalLength 2 t'' (yuleShift [true] ω') +
                Real.pi * r ^ 2 / 2 * ((yuleLeafCount 2 t'' (yuleShift [true] ω') : ℝ) + 1) -
                Real.pi * r ^ 2) := by rw [h_sdiff_vol false, h_sdiff_vol true]; linarith
        _ ≤ 2 * r * yuleTotalLength 2 t' ω' +
              Real.pi * r ^ 2 / 2 * ((yuleLeafCount 2 t' ω' : ℝ) + 1) := by
            rw [hlen_add, hleaf_add, Nat.cast_add]; dsimp only [s, t'']; ring_nf
            linarith [show 0 ≤ r ^ 2 * Real.pi * (1 / 2) by positivity]

/-- Almost sure planar $r$-neighborhood area upper bound under `yuleMeasure 2 lam` (`0 ≤ lam`,
`0 ≤ r`, `0 ≤ t`). -/
theorem ae_yuleTubeArea_le {lam r t : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(yuleMeasure 2 lam), yuleTubeArea r t ω ≤
      2 * r * yuleTotalLength 2 t ω + (Real.pi * r ^ 2 / 2) * ((yuleLeafCount 2 t ω : ℝ) + 1) := by
  filter_upwards [ae_finite_yuleBirthTime_le 2 hlam t] with ω hfin
  rw [max_eq_left ht] at hfin; exact yuleTubeArea_le_of_finite hr ht hfin

end TubeArea
end Papers.arxiv_2312_05182
