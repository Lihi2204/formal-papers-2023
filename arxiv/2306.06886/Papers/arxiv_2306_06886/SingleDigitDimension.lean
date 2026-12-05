module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2306_06886.ExponentEquation
public import Papers.arxiv_2306_06886.LurothBasics

import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2306_06886.SingleDigitBlockTree

/-!
# Single-Digit Exponential Lüroth Dimension and Pressure Equation

This module formalizes Shen's single-digit exponential Hausdorff dimension lemma in Section 4 of
Brown-Sarre, González Robert, and Hussain
(`arXiv:2306.06886v1`), together with the subsequence lower bound used for general growth
functions $\Psi$, proved under standard Lean axioms:

* For every $B > 1$, the Hausdorff dimension $s(B)$ of
  $\{x \in (0, 1] \mid B^n < d_n(x) \text{ i.o.}\}$ (and of $\mathcal{E}(n \mapsto B^n)$) equals
  the unique positive solution $\sigma(B) \in (1/2, 1)$ of
  $\sum_{k=2}^{\infty} \bigl(\frac{1}{B k(k - 1)}\bigr)^s = 1$.
* For any infinite index set $S \subseteq \mathbb{N}$, the subsequence limsup set
  $\{x \in (0, 1] \mid B^n < d_n(x) \text{ for infinitely many } n \in S\}$ has Hausdorff
  dimension at least $\sigma(B)$.
* The function $B \mapsto s(B)$ is continuous and strictly decreasing on $(1, \infty)$, with
  $\lim_{B \to \infty} s(B) = \frac{1}{2}$ and $\lim_{B \to 1^+} s(B) = 1$.

## Main declarations

* `Papers.arxiv_2306_06886.expLurothStrictSet`,
  `Papers.arxiv_2306_06886.expLurothStrictSetAlong`,
  `Papers.arxiv_2306_06886.expLurothDim`,
  `Papers.arxiv_2306_06886.singlePressureRoot`: the strict exponential limsup sets, the
  real-valued Hausdorff dimension $s(B)$, and the pressure root `genInfPressureRoot B id`.
* `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_pow_le_singlePressureRoot`,
  `Papers.arxiv_2306_06886.singlePressureRoot_le_dimH_expLurothStrictSetAlong`,
  `Papers.arxiv_2306_06886.singlePressureRoot_le_dimH_expLurothStrictSet`: upper and lower
  Hausdorff dimension bounds.
* `Papers.arxiv_2306_06886.dimH_expLurothStrictSet_eq`,
  `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_pow_eq`,
  `Papers.arxiv_2306_06886.expLurothDim_eq_singlePressureRoot`,
  `Papers.arxiv_2306_06886.half_lt_expLurothDim_and_lt_one`,
  `Papers.arxiv_2306_06886.expLurothDim_is_unique_solution`,
  `Papers.arxiv_2306_06886.continuousOn_expLurothDim`,
  `Papers.arxiv_2306_06886.strictAntiOn_expLurothDim`,
  `Papers.arxiv_2306_06886.tendsto_expLurothDim_atTop`,
  `Papers.arxiv_2306_06886.tendsto_expLurothDim_nhdsGT_one`: full characterization of $s(B)$.

## Source correspondence

* Section 4 (`\label{LEM:WWB-LUROTH}`, lines 714–725): exponential Lüroth dimension $s(B)$,
  continuity, asymptotic limits, and unique pressure-equation root.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Exponential Lüroth Limsup Sets and Pressure Root -/

/-- The strict exponential Lüroth limsup set $\{x \in (0, 1] \mid B^n < d_n(x)
\text{ for infinitely many } n \ge 1\}$. -/
def expLurothStrictSet (B : ℝ) : Set ℝ :=
  {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ B ^ n < (lurothDigit n x : ℝ)}.Infinite}
theorem expLurothStrictSet_def (B : ℝ) :
    expLurothStrictSet B =
      {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ B ^ n < (lurothDigit n x : ℝ)}.Infinite} := by rfl
@[simp, grind =] theorem mem_expLurothStrictSet_iff {B x : ℝ} :
    x ∈ expLurothStrictSet B ↔
      x ∈ Set.Ioc 0 1 ∧ {n : ℕ | 1 ≤ n ∧ B ^ n < (lurothDigit n x : ℝ)}.Infinite := by rfl

/-- The strict exponential Lüroth limsup set restricted to an index subset $S \subseteq \mathbb{N}$:
$\{x \in (0, 1] \mid B^n < d_n(x) \text{ for infinitely many } n \in S,\, n \ge 1\}$. -/
def expLurothStrictSetAlong (B : ℝ) (S : Set ℕ) : Set ℝ :=
  {x ∈ Set.Ioc 0 1 | {n : ℕ | n ∈ S ∧ 1 ≤ n ∧ B ^ n < (lurothDigit n x : ℝ)}.Infinite}
theorem expLurothStrictSetAlong_def (B : ℝ) (S : Set ℕ) :
    expLurothStrictSetAlong B S =
      {x ∈ Set.Ioc 0 1 | {n : ℕ | n ∈ S ∧ 1 ≤ n ∧ B ^ n < (lurothDigit n x : ℝ)}.Infinite} := by
  rfl
@[simp, grind =] theorem mem_expLurothStrictSetAlong_iff {B : ℝ} {S : Set ℕ} {x : ℝ} :
    x ∈ expLurothStrictSetAlong B S ↔
      x ∈ Set.Ioc 0 1 ∧
        {n : ℕ | n ∈ S ∧ 1 ≤ n ∧ B ^ n < (lurothDigit n x : ℝ)}.Infinite := by rfl

@[simp, grind =] theorem expLurothStrictSetAlong_univ (B : ℝ) :
    expLurothStrictSetAlong B Set.univ = expLurothStrictSet B := by
  ext x; simp

/-- Strict exponential exceedance implies non-strict exceedance in $\mathcal{E}(n \mapsto B^n)$. -/
theorem expLurothStrictSet_subset_lurothLimsupSet (B : ℝ) :
    expLurothStrictSet B ⊆ lurothLimsupSet (fun n ↦ B ^ n) := by
  intro x hx
  rw [mem_expLurothStrictSet_iff] at hx
  rw [mem_lurothLimsupSet_iff]
  have hsub : {n : ℕ | 1 ≤ n ∧ B ^ n < (lurothDigit n x : ℝ)} ⊆
      {n : ℕ | 1 ≤ n ∧ B ^ n ≤ (lurothDigit n x : ℝ)} := fun _ hn ↦ ⟨hn.1, hn.2.le⟩
  exact ⟨hx.1, hx.2.mono hsub⟩

/-- Real-valued Hausdorff dimension $s(B) = \dim_{\mathrm{H}}\{x \in (0, 1] \mid B^n < d_n(x)
\text{ i.o.}\}$ for $B > 1$. -/
noncomputable def expLurothDim (B : ℝ) : ℝ := (dimH (expLurothStrictSet B)).toReal
theorem expLurothDim_def (B : ℝ) : expLurothDim B = (dimH (expLurothStrictSet B)).toReal := by rfl

/-- Unique pressure root $\sigma(B) \in (1/2, 1)$ solving
$\sum_{d=2}^{\infty} \bigl(\frac{1}{B d(d - 1)}\bigr)^s = 1$ for $B > 1$. -/
noncomputable def singlePressureRoot (B : ℝ) : ℝ := genInfPressureRoot B id
theorem singlePressureRoot_def (B : ℝ) : singlePressureRoot B = genInfPressureRoot B id := by rfl

private lemma id_strictMono_Ioi : StrictMonoOn (id : ℝ → ℝ) (Set.Ioi 0) := fun _ _ _ _ h ↦ h
private lemma id_cont_Ioi : ContinuousOn (id : ℝ → ℝ) (Set.Ioi 0) := continuous_id.continuousOn
private lemma id_pos_Ioi : ∀ s > 0, 0 < (id : ℝ → ℝ) s := fun _ hs ↦ hs

/-! ### 2. Upper Bound $\dim_{\mathrm{H}} \mathcal{E}(n \mapsto B^n) \le \sigma(B)$ -/

private lemma genInfinitePressure_eq_tsum_lurothDigit (B s : ℝ) :
    genInfinitePressure B id s =
      ∑' d : LurothDigit,
        ENNReal.ofReal (1 / ((d.1 : ℝ) ^ s * ((d.1 : ℝ) - 1) ^ s * B ^ s)) := by
  let e : ℕ ≃ LurothDigit :=
    { toFun := fun k ↦ ⟨k + 2, by omega⟩
      invFun := fun d ↦ d.1 - 2
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun d ↦ Subtype.ext (by dsimp; have := d.2; omega) }
  rw [genInfinitePressure_def, ← e.tsum_eq]
  congr 1 with k
  dsimp [e]; rw [show ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]

private lemma tsum_fin_lurothDigit_prod {B s : ℝ} (hB0 : 0 ≤ B) (m : ℕ) :
    (∑' w : Fin m → LurothDigit,
      ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * ∏ j : Fin m,
        (1 / (((w j).1 : ℝ) ^ s * (((w j).1 : ℝ) - 1) ^ s * B ^ s)))) =
      ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s)) * (genInfinitePressure B id s) ^ m := by
  induction m with
  | zero => simp [tsum_fintype]
  | succ m ih =>
    let hequiv : (LurothDigit × (Fin m → LurothDigit)) ≃ (Fin (m + 1) → LurothDigit) :=
      { toFun := fun p ↦ Fin.snoc p.2 p.1
        invFun := fun w ↦ (w (Fin.last m), Fin.init w)
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun w ↦ Fin.snoc_init_self w }
    let g : LurothDigit → (Fin m → LurothDigit) → ℝ≥0∞ := fun d w ↦
      ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * ∏ j : Fin (m + 1),
        (1 / (((Fin.snoc (α := fun _ ↦ LurothDigit) w d j).1 : ℝ) ^ s *
          (((Fin.snoc (α := fun _ ↦ LurothDigit) w d j).1 : ℝ) - 1) ^ s * B ^ s)))
    have hcomp : (fun p : LurothDigit × (Fin m → LurothDigit) ↦
        ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * ∏ j : Fin (m + 1),
          (1 / (((hequiv p j).1 : ℝ) ^ s *
            (((hequiv p j).1 : ℝ) - 1) ^ s * B ^ s)))) = fun p ↦ g p.1 p.2 := rfl
    rw [← hequiv.tsum_eq, hcomp, tsum_prod (f := g)]
    have hinner : ∀ d : LurothDigit,
        (∑' w : Fin m → LurothDigit, g d w) =
          ENNReal.ofReal (1 / ((d.1 : ℝ) ^ s * ((d.1 : ℝ) - 1) ^ s * B ^ s)) *
            (ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s)) * (genInfinitePressure B id s) ^ m) := by
      intro d; dsimp [g]; rw [← ih, ← ENNReal.tsum_mul_left]; congr 1 with w
      have hd2 : (2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast d.2
      have hd1 : 0 < (d.1 : ℝ) - 1 := by linarith
      rw [Fin.prod_univ_castSucc, Fin.snoc_last, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hinit : ∏ i : Fin m,
          (1 / (((Fin.snoc (α := fun _ ↦ LurothDigit) w d i.castSucc).1 : ℝ) ^ s *
            (((Fin.snoc (α := fun _ ↦ LurothDigit) w d i.castSucc).1 : ℝ) - 1) ^ s *
            B ^ s)) =
          ∏ i : Fin m,
            (1 / (((w i).1 : ℝ) ^ s * (((w i).1 : ℝ) - 1) ^ s * B ^ s)) :=
        Finset.prod_congr rfl fun i _ ↦ by simp
      rw [hinit]; ring
    simp_rw [hinner, ENNReal.tsum_mul_right, ← genInfinitePressure_eq_tsum_lurothDigit,
      pow_succ']
    ring

private lemma pow_cover_ediam_rpow {B s : ℝ} (hB0 : 0 < B) (n : ℕ) (hn : 1 ≤ n)
    (w : Fin (n - 1) → LurothDigit) :
    Metric.ediam (Set.Icc (lurothConvergent fun j ↦ (w j).1)
        (lurothConvergent (fun j ↦ (w j).1) +
          lurothCylinderLength (fun j ↦ (w j).1) * (2 / B ^ n))) ^ s =
      ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * ∏ j : Fin (n - 1),
        (1 / (((w j).1 : ℝ) ^ s * (((w j).1 : ℝ) - 1) ^ s * B ^ s))) := by
  have hd_ge2 : ∀ j : Fin (n - 1), 2 ≤ (w j).1 := fun j ↦ (w j).2
  have hL_pos := lurothCylinderLength_pos hd_ge2
  rw [Real.ediam_Icc, show lurothConvergent (fun j ↦ (w j).1) +
      lurothCylinderLength (fun j ↦ (w j).1) * (2 / B ^ n) -
      lurothConvergent (fun j ↦ (w j).1) =
      lurothCylinderLength (fun j ↦ (w j).1) * (2 / B ^ n) by ring,
    ENNReal.ofReal_rpow_of_pos (mul_pos hL_pos (by positivity))]
  congr 1
  rw [Real.mul_rpow hL_pos.le (by positivity), lurothCylinderLength_def,
    ← Real.finsetProd_rpow _ _ fun j _ ↦ by
      have hj : (2 : ℝ) ≤ ((w j).1 : ℝ) := by exact_mod_cast (w j).2
      have : 0 < ((w j).1 : ℝ) * (((w j).1 : ℝ) - 1) := by nlinarith
      positivity,
    div_eq_mul_inv (2 : ℝ), Real.mul_rpow (by norm_num) (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    ← Real.rpow_natCast B n, ← Real.rpow_mul hB0.le]
  have hsplit : ∏ j : Fin (n - 1),
      (1 / (((w j).1 : ℝ) ^ s * (((w j).1 : ℝ) - 1) ^ s * B ^ s)) =
      (B ^ (-s)) ^ (n - 1) *
        ∏ j : Fin (n - 1), (1 / (((w j).1 : ℝ) * (((w j).1 : ℝ) - 1))) ^ s := by
    have hmul_prod : ∏ j : Fin (n - 1),
        B ^ (-s) * (1 / (((w j).1 : ℝ) * (((w j).1 : ℝ) - 1))) ^ s =
        (B ^ (-s)) ^ (n - 1) *
          ∏ j : Fin (n - 1), (1 / (((w j).1 : ℝ) * (((w j).1 : ℝ) - 1))) ^ s := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hmul_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (2 : ℝ) ≤ ((w j).1 : ℝ) := by exact_mod_cast (w j).2
    have hj1 : 0 < ((w j).1 : ℝ) - 1 := by linarith
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
      Real.mul_rpow (by positivity) hj1.le, Real.rpow_neg hB0.le,
      one_div, one_div, mul_inv]
    ring
  rw [hsplit, ← Real.rpow_natCast (B ^ (-s)) (n - 1), ← Real.rpow_mul hB0.le]
  have hexp : B ^ ((n : ℝ) * -s) = B ^ (-s) * B ^ (-s * ((n - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hB0]; congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hexp]; ring

/-- Upper bound $\dim_{\mathrm{H}} \mathcal{E}(n \mapsto B^n) \le \sigma(B)$ for $B > 1$. -/
theorem dimH_lurothLimsupSet_pow_le_singlePressureRoot {B : ℝ} (hB : 1 < B) :
    dimH (lurothLimsupSet (fun n ↦ B ^ n)) ≤ ENNReal.ofReal (singlePressureRoot B) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hroot_half, hroot_lt1, _⟩ :=
    genInfPressureRoot_spec hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi
  rw [← singlePressureRoot_def] at hroot_half hroot_lt1
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · exact le_top
  · have hroot_pos : 0 < singlePressureRoot B := by linarith
    have hs_gt : singlePressureRoot B < y.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hroot_pos.le hy_top).mp hy
    let s : ℝ := min ((singlePressureRoot B + 1) / 2) y.toReal
    have hs_root : singlePressureRoot B < s := lt_min (by linarith) hs_gt
    have hs_le_y : s ≤ y.toReal := min_le_right _ _
    have hs0 : 0 < s := hroot_pos.trans hs_root
    have hP_lt1 : genInfinitePressure B id s < 1 :=
      (genInfPressureRoot_lt_iff hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi).mp
        (singlePressureRoot_def B ▸ hs_root)
    let q : ℝ := (genInfinitePressure B id s).toReal
    have hq_nonneg : 0 ≤ q := ENNReal.toReal_nonneg
    have hq_lt1 : q < 1 := by
      have := (ENNReal.toReal_lt_toReal (hP_lt1.trans_le le_top).ne ENNReal.one_ne_top).mpr hP_lt1
      simpa using this
    let Idx (M : ℕ) : Type := Σ (n : {n : ℕ // M + 1 ≤ n}), (Fin (n.1 - 1) → LurothDigit)
    let coverSet (M : ℕ) (i : Idx M) : Set ℝ :=
      Set.Icc (lurothConvergent (fun j ↦ (i.2 j).1))
        (lurothConvergent (fun j ↦ (i.2 j).1) +
          lurothCylinderLength (fun j ↦ (i.2 j).1) * (2 / B ^ i.1.1))
    have hd_ge2 : ∀ {m : ℕ} (w : Fin m → LurothDigit) (j : Fin m), 2 ≤ (w j).1 :=
      fun w j ↦ (w j).2
    have hediam_eq : ∀ M (i : Idx M), Metric.ediam (coverSet M i) =
        ENNReal.ofReal (lurothCylinderLength (fun j ↦ (i.2 j).1) * (2 / B ^ i.1.1)) := by
      intro M i; dsimp [coverSet]; rw [Real.ediam_Icc]; congr 1; ring
    obtain ⟨M₀, hM₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hB).eventually_gt_atTop 2).exists
    let r_seq : ℕ → ℝ≥0∞ := fun M ↦ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ M)
    have hr_tend : Tendsto r_seq atTop (𝓝 0) := by
      dsimp [r_seq]; rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2
    have hediam_le : ∀ M (i : Idx M), Metric.ediam (coverSet M i) ≤ r_seq M := by
      intro M i; rw [hediam_eq]; refine ENNReal.ofReal_le_ofReal ?_
      have hdiv2 : 2 / B ^ i.1.1 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ hB.le)
      have hL_le : lurothCylinderLength (fun j ↦ (i.2 j).1) ≤ (1 / 2 : ℝ) ^ (i.1.1 - 1) := by
        rw [lurothCylinderLength_def]
        calc
          ∏ j : Fin (i.1.1 - 1), 1 / (((i.2 j).1 : ℝ) * (((i.2 j).1 : ℝ) - 1))
            ≤ ∏ _j : Fin (i.1.1 - 1), (1 / 2 : ℝ) :=
              Finset.prod_le_prod₀ (fun j _ ↦ by
                have hj : (2 : ℝ) ≤ ((i.2 j).1 : ℝ) := by exact_mod_cast (i.2 j).2
                have : 0 < ((i.2 j).1 : ℝ) * (((i.2 j).1 : ℝ) - 1) := by nlinarith
                positivity) fun j _ ↦ by
                have hj : (2 : ℝ) ≤ ((i.2 j).1 : ℝ) := by exact_mod_cast (i.2 j).2
                exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by nlinarith)
          _ = (1 / 2 : ℝ) ^ (i.1.1 - 1) := by simp
      calc
        lurothCylinderLength (fun j ↦ (i.2 j).1) * (2 / B ^ i.1.1)
          ≤ (1 / 2 : ℝ) ^ (i.1.1 - 1) * 2 := mul_le_mul hL_le hdiv2 (by positivity) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ M * 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := i.1.2; omega))
            (by norm_num)
        _ = 2 * (1 / 2 : ℝ) ^ M := mul_comm _ _
    have hcov : ∀ M : ℕ, lurothLimsupSet (fun n ↦ B ^ n) ⊆
        ⋃ i : Idx (M + M₀), coverSet (M + M₀) i := by
      intro M x hx
      rw [mem_lurothLimsupSet_iff] at hx
      obtain ⟨n, hn_ge, hn_mem⟩ :=
        Filter.frequently_atTop.mp (Nat.frequently_atTop_iff_infinite.mpr hx.2) (M + M₀ + 1)
      have hBn_gt2 : 2 < B ^ n := hM₀.trans_le (pow_le_pow_right₀ hB.le (by omega))
      let w : Fin (n - 1) → LurothDigit := fun j ↦
        ⟨lurothDigit (j.1 + 1) x, two_le_lurothDigit hx.1 (Nat.succ_pos j.1)⟩
      refine Set.mem_iUnion.mpr ⟨⟨⟨n, hn_ge⟩, w⟩, ?_⟩
      let dn : ℕ := lurothDigit n x
      have hdn2 : 2 ≤ dn := two_le_lurothDigit hx.1 hn_mem.1
      have hdn_r : (2 : ℝ) ≤ (dn : ℝ) := by exact_mod_cast hdn2
      have hdn1_pos : (0 : ℝ) < (dn : ℝ) - 1 := by linarith
      have hx_cyl : x ∈ lurothCylinder (Fin.snoc (α := fun _ ↦ ℕ) (fun j ↦ (w j).1) dn) := by
        rw [mem_lurothCylinder_iff]
        refine ⟨hx.1, fun i ↦ ?_⟩
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simp [w]
        · simp [dn, show n - 1 + 1 = n by omega]
      have hsnoc_ge2 : ∀ i, 2 ≤ Fin.snoc (α := fun _ ↦ ℕ) (fun j ↦ (w j).1) dn i := fun i ↦ by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa using (w j).2
        · simpa using hdn2
      rw [lurothCylinder_eq_Ioc (Nat.succ_pos (n - 1)) hsnoc_ge2, lurothConvergent_snoc,
        lurothUpperEndpoint_snoc, Set.mem_Ioc] at hx_cyl
      have hL_pos := lurothCylinderLength_pos (hd_ge2 w)
      have hdiv_le : 1 / ((dn : ℝ) - 1) ≤ 2 / B ^ n := by
        rw [div_le_div_iff₀ hdn1_pos (pow_pos hB0 n)]; linarith [hn_mem.2]
      dsimp [coverSet]; rw [Set.mem_Icc]
      have hup : lurothCylinderLength (fun j ↦ (w j).1) / ((dn : ℝ) - 1) ≤
          lurothCylinderLength (fun j ↦ (w j).1) * (2 / B ^ n) := by
        rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hdiv_le hL_pos.le
      exact ⟨by linarith [hx_cyl.1, div_pos hL_pos (by linarith : (0 : ℝ) < (dn : ℝ))],
        by linarith [hx_cyl.2]⟩
    let M_tot : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * (1 / (1 - q)))
    have hdim_le : dimH (lurothLimsupSet (fun n ↦ B ^ n)) ≤ ENNReal.ofReal s := by
      refine Dynamics.dimH_le_of_forall_ediam_le_tsum (M := M_tot) hs0.le
        (hr_tend.comp (tendsto_add_atTop_nat M₀)) (fun M ↦ coverSet (M + M₀))
        ENNReal.ofReal_ne_top (fun M i ↦ hediam_le (M + M₀) i) hcov fun M ↦ ?_
      rw [tsum_sigma']
      have hn_eq : ∀ n : {n : ℕ // M + M₀ + 1 ≤ n},
          (∑' w : Fin (n.1 - 1) → LurothDigit,
            Metric.ediam (coverSet (M + M₀) ⟨n, w⟩) ^ s) =
            ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * q ^ (n.1 - 1)) := by
        intro n
        have hn1 : 1 ≤ n.1 := by have := n.2; omega
        dsimp only [coverSet]
        simp_rw [pow_cover_ediam_rpow hB0 n.1 hn1]
        rw [tsum_fin_lurothDigit_prod hB0.le (n.1 - 1),
          (ENNReal.ofReal_toReal (hP_lt1.trans_le le_top).ne).symm,
          ← ENNReal.ofReal_pow hq_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      simp_rw [hn_eq]
      calc
        (∑' n : {n : ℕ // M + M₀ + 1 ≤ n},
          ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * q ^ (n.1 - 1)))
          ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * q ^ m) :=
            tsum_comp_le_tsum_of_injective (f := fun n : {n : ℕ // M + M₀ + 1 ≤ n} ↦ n.1 - 1)
              (fun n₁ n₂ h ↦ Subtype.ext (by
                have h1 := n₁.2; have h2 := n₂.2; dsimp at h; omega))
              (fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ s * B ^ (-s) * q ^ m))
        _ = M_tot := by
          dsimp [M_tot]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one hq_nonneg hq_lt1).mul_left _),
            tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt1, one_div]
    exact (hdim_le.trans (ENNReal.ofReal_le_ofReal hs_le_y)).trans_eq (ENNReal.ofReal_toReal hy_top)

/-! ### 4. Lower Bound Along an Arbitrary Infinite Index Set $S$ -/

private structure SpikeCantorTree (N : ℕ) where
  W : Finset (Fin N → ℕ)
  L : ℝ
  target : ℕ → ℕ
  rem : ℕ → ℕ
  spkLvl : ℕ → ℕ
  isSpk : ℕ → Bool
  spkCnt : ℕ → ℕ
  blockCnt : ℕ → ℕ
  stepLen : ℕ → ℕ
  digCnt : ℕ → ℕ

private structure SpikeCantorCond {N : ℕ} (B s : ℝ) (S : Set ℕ) (P : SpikeCantorTree N) :
    Prop where
  hN4 : 4 ≤ N
  hBN : 4 ≤ B ^ N
  hL_pos : 0 < P.L
  hL_le1 : P.L ≤ 1
  hK_ge2 : 2 ≤ P.W.card
  hW_ge2 : ∀ w ∈ P.W, ∀ j, 2 ≤ w j
  hW_len : ∀ w ∈ P.W, lurothCylinderLength w = P.L
  hKL_key : 4 * B ^ (s * ((N + 1 : ℕ) : ℝ) + 2 * s) ≤ (P.W.card : ℝ) * (P.L / 6) ^ s
  htarget_props : ∀ r, P.target r ∈ S ∧ 2 ≤ P.target r ∧ N ≤ P.target r
  htarget_strict : StrictMono P.target
  htarget_ge_add2 : ∀ m, m + 2 ≤ P.target m
  htarget_sum_le : ∀ m, ∑ r' ∈ Finset.range (m + 1), P.target r' ≤ 2 * P.target m
  hrem_le : ∀ r, P.rem r ≤ N
  hspk_strict : StrictMono P.spkLvl
  hisSpk_iff : ∀ j, P.isSpk j = true ↔ ∃ r, P.spkLvl r = j
  hcnt_props : ∀ k, P.blockCnt k = ((Finset.range k).filter fun j ↦ P.isSpk j = false).card ∧
    P.spkCnt k = ((Finset.range k).filter fun j ↦ P.isSpk j = true).card ∧
    P.blockCnt k + P.spkCnt k = k ∧ (7 * N + 23) * P.spkCnt k ≤ P.blockCnt k
  hspk_struct : ∀ k,
    (Finset.range k).filter (fun j ↦ P.isSpk j = true) =
      (Finset.range (P.spkCnt k)).image P.spkLvl ∧
    (∀ r, P.spkLvl r < k ↔ r < P.spkCnt k)
  hspk_eq_spkCnt : ∀ {k}, P.isSpk k = true → k = P.spkLvl (P.spkCnt k)
  hspkLvl_props : ∀ r, P.spkCnt (P.spkLvl r) = r ∧ (7 * N + 23) ≤ P.blockCnt (P.spkLvl 0) ∧
    ((7 * N + 23) - 1) * P.target r ≤ P.blockCnt (P.spkLvl (r + 1)) ∧
    P.target r ≤ (P.blockCnt (P.spkLvl r) + (r + 1)) * (N + 1)
  hblockCnt_mono : Monotone P.blockCnt
  hstepLen_eq : ∀ j, P.stepLen j = if P.isSpk j then P.rem (P.spkCnt j) + 1 else N + 1
  hdigCnt0 : P.digCnt 0 = 0
  hdigCnt_succ : ∀ k, P.digCnt (k + 1) = P.digCnt k + P.stepLen k
  hdigCnt_spkLvl_succ : ∀ r, P.digCnt (P.spkLvl r + 1) = P.target r

namespace SpikeCantorCond

private noncomputable def wFun {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (_hP : SpikeCantorCond B s S P) (i : Fin P.W.card) : Fin N → ℕ :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe P.W)).symm i).1

private lemma hwFun_mem {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (i : Fin P.W.card) : hP.wFun i ∈ P.W :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe P.W)).symm i).2

private lemma hwFun_inj {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) : Function.Injective hP.wFun := by
  intro i j h
  exact (Fintype.equivFinOfCardEq (Fintype.card_coe P.W)).symm.injective (Subtype.ext h)

private noncomputable def wPad {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (i : Fin P.W.card) : Fin (N + 1) → ℕ :=
  Fin.snoc (hP.wFun i) 3

private lemma hwPad_ge2 {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (i : Fin P.W.card) (j : Fin (N + 1)) :
    2 ≤ hP.wPad i j := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · simpa [wPad] using hP.hW_ge2 (hP.wFun i) (hP.hwFun_mem i) j'
  · simp [wPad]

private lemma hwPad_len {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (i : Fin P.W.card) :
    lurothCylinderLength (hP.wPad i) = P.L / 6 := by
  rw [show hP.wPad i = Fin.snoc (hP.wFun i) 3 from rfl, lurothCylinderLength_snoc,
    hP.hW_len (hP.wFun i) (hP.hwFun_mem i)]
  norm_num; ring

private lemma hstepLen_pos {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (j : ℕ) : 1 ≤ P.stepLen j := by
  rw [hP.hstepLen_eq]; split_ifs <;> omega

private lemma hdigCnt_strict {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) : StrictMono P.digCnt :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [hP.hdigCnt_succ]; have := hP.hstepLen_pos k; omega

private noncomputable def aLvl {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (_hP : SpikeCantorCond B s S P) (j : ℕ) : ℕ :=
  ⌊B ^ (P.digCnt (j + 1))⌋₊ + 1

private lemma haLvl_gt {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (j : ℕ) : B ^ (P.digCnt (j + 1)) < (hP.aLvl j : ℝ) := by
  dsimp [aLvl]; push_cast; exact Nat.lt_floor_add_one _

private lemma haLvl_le {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (j : ℕ) :
    (hP.aLvl j : ℝ) ≤ 2 * B ^ (P.digCnt (j + 1)) := by
  have h1 : 1 ≤ B ^ (P.digCnt (j + 1)) := one_le_pow₀ hB.le
  have hfl : (⌊B ^ (P.digCnt (j + 1))⌋₊ : ℝ) ≤ B ^ (P.digCnt (j + 1)) :=
    Nat.floor_le (by positivity)
  dsimp [aLvl]; push_cast; linarith

private lemma haLvl_ge4 {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) {j : ℕ} (hj : P.isSpk j = true) :
    4 ≤ hP.aLvl j := by
  obtain ⟨r, rfl⟩ := (hP.hisSpk_iff j).mp hj
  have hgeN : N ≤ P.digCnt (P.spkLvl r + 1) := by
    rw [hP.hdigCnt_spkLvl_succ r]; exact (hP.htarget_props r).2.2
  have hfl : 4 ≤ ⌊B ^ (P.digCnt (P.spkLvl r + 1))⌋₊ :=
    Nat.le_floor (hP.hBN.trans (pow_le_pow_right₀ hB.le hgeN))
  dsimp [aLvl]; omega

private noncomputable def branchM {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (j : ℕ) : ℕ :=
  if P.isSpk j then hP.aLvl j / 2 else P.W.card

private lemma hbranchM_ge2 {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (j : ℕ) : 2 ≤ hP.branchM j := by
  dsimp [branchM]; split_ifs with h
  · have := hP.haLvl_ge4 hB h; omega
  · exact hP.hK_ge2

private noncomputable def stepWord {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (j : ℕ) (c : Fin (hP.branchM j)) : Fin (P.stepLen j) → ℕ :=
  if h : P.isSpk j = true then
    (Fin.snoc (fun _ : Fin (P.rem (P.spkCnt j)) ↦ (3 : ℕ)) (hP.aLvl j + 2 * c.1)) ∘
      Fin.cast (by rw [hP.hstepLen_eq, ite_eq_left h])
  else
    hP.wPad (Fin.cast (by simp [branchM, h]) c) ∘
      Fin.cast (by rw [hP.hstepLen_eq, ite_eq_right h])

private lemma hstepWord_ge2 {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (j : ℕ) (c : Fin (hP.branchM j))
    (idx : Fin (P.stepLen j)) : 2 ≤ hP.stepWord j c idx := by
  dsimp [stepWord]; split_ifs with h
  · simp only [Function.comp_apply]
    rcases Fin.eq_castSucc_or_eq_last (Fin.cast _ idx) with ⟨i, hi⟩ | hi
    · rw [hi, Fin.snoc_castSucc]; norm_num
    · rw [hi, Fin.snoc_last]; have := hP.haLvl_ge4 hB h; omega
  · exact hP.hwPad_ge2 _ _

private noncomputable def pw {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) :
    (k : ℕ) → (∀ j : ℕ, Fin (hP.branchM j)) → (Fin (P.digCnt k) → ℕ)
  | 0, _ => Fin.elim0 ∘ Fin.cast hP.hdigCnt0
  | k + 1, ω => Fin.append (hP.pw k ω) (hP.stepWord k (ω k)) ∘ Fin.cast (hP.hdigCnt_succ k)

private lemma pw_succ {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (k : ℕ) (ω : ∀ j : ℕ, Fin (hP.branchM j)) :
    hP.pw (k + 1) ω =
      Fin.append (hP.pw k ω) (hP.stepWord k (ω k)) ∘ Fin.cast (hP.hdigCnt_succ k) :=
  rfl

private lemma pw_ge2 {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (k : ℕ) (ω : ∀ j : ℕ, Fin (hP.branchM j))
    (idx : Fin (P.digCnt k)) : 2 ≤ hP.pw k ω idx := by
  induction k with
  | zero => exact (Fin.cast hP.hdigCnt0 idx).elim0
  | succ k ih =>
    rw [pw_succ, Function.comp_apply]
    by_cases hi : idx.1 < P.digCnt k
    · have hi_eq : Fin.cast (hP.hdigCnt_succ k) idx =
          Fin.castAdd (P.stepLen k) ⟨idx.1, hi⟩ := rfl
      rw [hi_eq, Fin.append_left]; exact ih _
    · have hsucc := hP.hdigCnt_succ k
      have hj_eq : Fin.cast (hP.hdigCnt_succ k) idx =
          Fin.natAdd (P.digCnt k)
            ⟨idx.1 - P.digCnt k, by have h2 := idx.2; omega⟩ := by
        ext; simp; omega
      rw [hj_eq, Fin.append_right]; exact hP.hstepWord_ge2 hB k (ω k) _

private lemma pw_congr {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (k : ℕ) {ω ω' : ∀ j : ℕ, Fin (hP.branchM j)}
    (h : ∀ j < k, ω j = ω' j) : hP.pw k ω = hP.pw k ω' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pw_succ, pw_succ, ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
      h k (Nat.lt_succ_self k)]

private noncomputable def endA {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (k : ℕ) (ω : ∀ j : ℕ, Fin (hP.branchM j)) : ℝ :=
  lurothConvergent (hP.pw k ω)

private noncomputable def endB {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (k : ℕ) (ω : ∀ j : ℕ, Fin (hP.branchM j)) : ℝ :=
  lurothConvergent (hP.pw k ω) + lurothCylinderLength (hP.pw k ω)

private noncomputable def stepFac {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (j : ℕ) : ℝ :=
  if P.isSpk j then ((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl j : ℝ) ^ 2) else P.L / 6

private lemma hstepFac_pos {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (j : ℕ) : 0 < hP.stepFac j := by
  dsimp [stepFac]; split_ifs with h
  · have : (4 : ℝ) ≤ (hP.aLvl j : ℝ) := by exact_mod_cast hP.haLvl_ge4 hB h
    positivity
  · exact div_pos hP.hL_pos (by norm_num)

private lemma hstepFac_le1 {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (j : ℕ) : hP.stepFac j ≤ 1 := by
  dsimp [stepFac]; split_ifs with h
  · have hA4 : (4 : ℝ) ≤ (hP.aLvl j : ℝ) := by exact_mod_cast hP.haLvl_ge4 hB h
    have hcp1 : (1 / 6 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [div_le_one (by positivity)]; nlinarith
  · linarith [hP.hL_le1]

private noncomputable def gapEps {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k + 1), hP.stepFac j

private lemma hlen_const3 (t : ℕ) :
    lurothCylinderLength (fun _ : Fin t ↦ (3 : ℕ)) = (1 / 6 : ℝ) ^ t := by
  rw [lurothCylinderLength_def]; norm_num; rw [one_div, inv_pow]

private lemma hstepLen_bound {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (j : ℕ) (c : Fin (hP.branchM j)) :
    hP.stepFac j ≤ lurothCylinderLength (hP.stepWord j c) := by
  dsimp [stepFac, stepWord]; split_ifs with h
  · rw [lurothCylinderLength_cast, lurothCylinderLength_snoc, hlen_const3]
    let d : ℕ := hP.aLvl j + 2 * c.1
    have hc_lt : c.1 < hP.aLvl j / 2 := by
      have hc2 : c.1 < hP.branchM j := c.2
      simpa [branchM, h] using hc2
    have hA_r : (4 : ℝ) ≤ (hP.aLvl j : ℝ) := by exact_mod_cast hP.haLvl_ge4 hB h
    have hd_r : (4 : ℝ) ≤ (d : ℝ) := by
      have := hP.haLvl_ge4 hB h; exact_mod_cast (by dsimp [d]; omega : 4 ≤ d)
    have hd_up : (d : ℝ) ≤ 2 * (hP.aLvl j : ℝ) := by
      exact_mod_cast (by dsimp [d]; omega : d ≤ 2 * hP.aLvl j)
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hP.hrem_le (P.spkCnt j)))
      (one_div_le_one_div_of_le (by nlinarith) (by nlinarith)) (by positivity) (by positivity)
  · rw [lurothCylinderLength_cast, hP.hwPad_len]

private lemma hpw_len_ge {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (k : ℕ) (ω : ∀ j : ℕ, Fin (hP.branchM j)) :
    (∏ j ∈ Finset.range k, hP.stepFac j) ≤ lurothCylinderLength (hP.pw k ω) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pw, lurothCylinderLength_cast,
      lurothCylinderLength_zero, le_refl]
  | succ k ih =>
    rw [Finset.prod_range_succ, pw_succ, lurothCylinderLength_cast, lurothCylinderLength_add]
    exact mul_le_mul ih (hP.hstepLen_bound hB k (ω k)) (hP.hstepFac_pos hB k).le
      (lurothCylinderLength_pos (hP.pw_ge2 hB k ω)).le

private lemma hstep_core_sep {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (k : ℕ) {c₁ c₂ : Fin (hP.branchM k)}
    (hne : c₁ ≠ c₂)
    {u v : ℝ}
    (hu : u ∈ Set.Icc (lurothConvergent (hP.stepWord k c₁))
      (lurothConvergent (hP.stepWord k c₁) + lurothCylinderLength (hP.stepWord k c₁)))
    (hv : v ∈ Set.Icc (lurothConvergent (hP.stepWord k c₂))
      (lurothConvergent (hP.stepWord k c₂) + lurothCylinderLength (hP.stepWord k c₂))) :
    hP.stepFac k ≤ |u - v| := by
  classical
  cases hk : P.isSpk k with
  | false =>
    rw [show hP.stepFac k = P.L / 6 by simp [stepFac, hk]]
    have hm_eq : hP.branchM k = P.W.card := by simp [branchM, hk]
    let i₁ : Fin P.W.card := Fin.cast hm_eq c₁
    let i₂ : Fin P.W.card := Fin.cast hm_eq c₂
    have hw_ne : hP.wFun i₁ ≠ hP.wFun i₂ := fun h ↦
      hne (Fin.ext (by have := congr_arg Fin.val (hP.hwFun_inj h); simpa [i₁, i₂] using this))
    have hstep_eq : ∀ c : Fin (hP.branchM k),
        lurothConvergent (hP.stepWord k c) =
          lurothConvergent (hP.wFun (Fin.cast hm_eq c)) + P.L / 3 ∧
        lurothCylinderLength (hP.stepWord k c) = P.L / 6 := fun c ↦ by
      have hsl : P.stepLen k = N + 1 := by rw [hP.hstepLen_eq, ite_eq_right (by simp [hk])]
      have hsw : hP.stepWord k c = hP.wPad (Fin.cast hm_eq c) ∘ Fin.cast hsl := by
        simp [stepWord, hk]
      rw [hsw, lurothConvergent_cast, lurothCylinderLength_cast, hP.hwPad_len]
      refine ⟨?_, rfl⟩
      rw [show hP.wPad (Fin.cast hm_eq c) = Fin.snoc (hP.wFun (Fin.cast hm_eq c)) 3 from rfl,
        lurothConvergent_snoc, hP.hW_len (hP.wFun _) (hP.hwFun_mem _)]; norm_num
    have hu' := hu; have hv' := hv
    rw [(hstep_eq c₁).1, (hstep_eq c₁).2] at hu'
    rw [(hstep_eq c₂).1, (hstep_eq c₂).2] at hv'
    have hex_nat : ∃ t : ℕ, ∃ ht : t < N, hP.wFun i₁ ⟨t, ht⟩ ≠ hP.wFun i₂ ⟨t, ht⟩ := by
      by_contra hall; push Not at hall; exact hw_ne (funext fun j ↦ hall j.1 j.2)
    let t₀ : ℕ := Nat.find hex_nat
    obtain ⟨ht₀, ht₀_ne⟩ := Nat.find_spec hex_nat
    have hpre_eq : ∀ j : Fin N, j < ⟨t₀, ht₀⟩ → hP.wFun i₁ j = hP.wFun i₂ j := fun j hj ↦ by
      by_contra hne_j; exact Nat.find_min hex_nat hj ⟨j.2, hne_j⟩
    rcases lt_or_gt_of_ne ht₀_ne with hlt | hgt
    · have hord := lurothConvergent_add_len_le_of_first_lt
        (hP.hW_ge2 (hP.wFun i₁) (hP.hwFun_mem i₁)) (hP.hW_ge2 (hP.wFun i₂) (hP.hwFun_mem i₂))
        ⟨⟨t₀, ht₀⟩, hpre_eq, hlt⟩
      rw [hP.hW_len (hP.wFun i₂) (hP.hwFun_mem i₂)] at hord
      change lurothConvergent (hP.wFun i₂) + P.L ≤ lurothConvergent (hP.wFun i₁) at hord
      have hsub_ge : P.L / 6 ≤ u - v := by
        have hu1 : lurothConvergent (hP.wFun i₁) + P.L / 3 ≤ u := hu'.1
        have hv2 : v ≤ lurothConvergent (hP.wFun i₂) + P.L / 3 + P.L / 6 := hv'.2
        linarith [hP.hL_pos]
      exact hsub_ge.trans (le_abs_self _)
    · have hord := lurothConvergent_add_len_le_of_first_lt
        (hP.hW_ge2 (hP.wFun i₂) (hP.hwFun_mem i₂)) (hP.hW_ge2 (hP.wFun i₁) (hP.hwFun_mem i₁))
        ⟨⟨t₀, ht₀⟩, fun j hj ↦ (hpre_eq j hj).symm, hgt⟩
      rw [hP.hW_len (hP.wFun i₁) (hP.hwFun_mem i₁)] at hord
      change lurothConvergent (hP.wFun i₁) + P.L ≤ lurothConvergent (hP.wFun i₂) at hord
      have hsub_ge : P.L / 6 ≤ v - u := by
        have hv1 : lurothConvergent (hP.wFun i₂) + P.L / 3 ≤ v := hv'.1
        have hu2 : u ≤ lurothConvergent (hP.wFun i₁) + P.L / 3 + P.L / 6 := hu'.2
        linarith [hP.hL_pos]
      rw [abs_sub_comm]; exact hsub_ge.trans (le_abs_self _)
  | true =>
    rw [show hP.stepFac k = ((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl k : ℝ) ^ 2) by simp [stepFac, hk]]
    have hstep_eq : ∀ c : Fin (hP.branchM k),
        lurothConvergent (hP.stepWord k c) =
          lurothConvergent (fun _ : Fin (P.rem (P.spkCnt k)) ↦ (3 : ℕ)) +
            (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / ((hP.aLvl k + 2 * c.1 : ℕ) : ℝ) ∧
        lurothConvergent (hP.stepWord k c) + lurothCylinderLength (hP.stepWord k c) =
          lurothConvergent (fun _ : Fin (P.rem (P.spkCnt k)) ↦ (3 : ℕ)) +
            (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / (((hP.aLvl k + 2 * c.1 : ℕ) : ℝ) - 1) := by
      intro c
      have hsl : P.stepLen k = P.rem (P.spkCnt k) + 1 := by rw [hP.hstepLen_eq, ite_eq_left hk]
      have hsw : hP.stepWord k c =
          (Fin.snoc (fun _ : Fin (P.rem (P.spkCnt k)) ↦ (3 : ℕ)) (hP.aLvl k + 2 * c.1)) ∘
            Fin.cast hsl := by simp [stepWord, hk]
      rw [hsw, lurothConvergent_cast, lurothCylinderLength_cast,
        lurothConvergent_snoc, lurothCylinderLength_snoc, hlen_const3]
      refine ⟨rfl, ?_⟩
      have hd4 : (4 : ℝ) ≤ ((hP.aLvl k + 2 * c.1 : ℕ) : ℝ) := by
        have := hP.haLvl_ge4 hB hk; exact_mod_cast (by omega : 4 ≤ hP.aLvl k + 2 * c.1)
      have hd0 : ((hP.aLvl k + 2 * c.1 : ℕ) : ℝ) ≠ 0 := by linarith
      have hd1 : ((hP.aLvl k + 2 * c.1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hpad_le : (1 / 6 : ℝ) ^ N ≤ (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hP.hrem_le (P.spkCnt k))
    have hA4 : (4 : ℝ) ≤ (hP.aLvl k : ℝ) := by exact_mod_cast hP.haLvl_ge4 hB hk
    have hbound : ∀ (a₁ a₂ : Fin (hP.branchM k)), a₁.1 < a₂.1 →
        ((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl k : ℝ) ^ 2) ≤
          (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / ((hP.aLvl k + 2 * a₁.1 : ℕ) : ℝ) -
          (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / (((hP.aLvl k + 2 * a₂.1 : ℕ) : ℝ) - 1) := by
      intro a₁ a₂ hlt
      have ha₂_lt : a₂.1 < hP.aLvl k / 2 := by
        have ha2 : a₂.1 < hP.branchM k := a₂.2
        simpa [branchM, hk] using ha2
      let d₁ : ℕ := hP.aLvl k + 2 * a₁.1
      let d₂ : ℕ := hP.aLvl k + 2 * a₂.1
      have hd₁_r : (4 : ℝ) ≤ (d₁ : ℝ) := by
        have := hP.haLvl_ge4 hB hk; exact_mod_cast (by dsimp [d₁]; omega : 4 ≤ d₁)
      have hd₁2_r : (d₁ : ℝ) + 2 ≤ (d₂ : ℝ) := by
        exact_mod_cast (by dsimp [d₁, d₂]; omega : d₁ + 2 ≤ d₂)
      have hd₂_r : (d₂ : ℝ) ≤ 2 * (hP.aLvl k : ℝ) := by
        exact_mod_cast (by dsimp [d₂]; omega : d₂ ≤ 2 * hP.aLvl k)
      have hdiff_ge : 1 / (4 * (hP.aLvl k : ℝ) ^ 2) ≤ 1 / (d₁ : ℝ) - 1 / ((d₂ : ℝ) - 1) := by
        have h1 : 1 / ((d₂ : ℝ) - 1) ≤ 1 / ((d₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        have hid : 1 / (d₁ : ℝ) - 1 / ((d₁ : ℝ) + 1) = 1 / ((d₁ : ℝ) * ((d₁ : ℝ) + 1)) := by
          have h0 : (d₁ : ℝ) ≠ 0 := by linarith
          have h1' : (d₁ : ℝ) + 1 ≠ 0 := by linarith
          field_simp; ring
        have h2 : 1 / (4 * (hP.aLvl k : ℝ) ^ 2) ≤ 1 / ((d₁ : ℝ) * ((d₁ : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
      have hmul := mul_le_mul hpad_le hdiff_ge (by positivity) (by positivity)
      calc ((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl k : ℝ) ^ 2)
          = (1 / 6 : ℝ) ^ N * (1 / (4 * (hP.aLvl k : ℝ) ^ 2)) := by ring
        _ ≤ (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) * (1 / (d₁ : ℝ) - 1 / ((d₂ : ℝ) - 1)) := hmul
        _ = (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / (d₁ : ℝ) -
            (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / ((d₂ : ℝ) - 1) := by ring
    have hu' : u ∈ Set.Icc
        (lurothConvergent (fun _ : Fin (P.rem (P.spkCnt k)) ↦ (3 : ℕ)) +
          (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / ((hP.aLvl k + 2 * c₁.1 : ℕ) : ℝ))
        (lurothConvergent (fun _ : Fin (P.rem (P.spkCnt k)) ↦ (3 : ℕ)) +
          (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / (((hP.aLvl k + 2 * c₁.1 : ℕ) : ℝ) - 1)) := by
      rwa [← (hstep_eq c₁).1, ← (hstep_eq c₁).2]
    have hv' : v ∈ Set.Icc
        (lurothConvergent (fun _ : Fin (P.rem (P.spkCnt k)) ↦ (3 : ℕ)) +
          (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / ((hP.aLvl k + 2 * c₂.1 : ℕ) : ℝ))
        (lurothConvergent (fun _ : Fin (P.rem (P.spkCnt k)) ↦ (3 : ℕ)) +
          (1 / 6 : ℝ) ^ (P.rem (P.spkCnt k)) / (((hP.aLvl k + 2 * c₂.1 : ℕ) : ℝ) - 1)) := by
      rwa [← (hstep_eq c₂).1, ← (hstep_eq c₂).2]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (by linarith [hbound c₁ c₂ hlt, hu'.1, hv'.2] :
        ((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl k : ℝ) ^ 2) ≤ u - v).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (by linarith [hbound c₂ c₁ hgt, hv'.1, hu'.2] :
        ((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl k : ℝ) ^ 2) ≤ v - u).trans (le_abs_self _)

private lemma hsep {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B)
    (k : ℕ) (ω ω' : ∀ j : ℕ, Fin (hP.branchM j))
    (hpre : ∀ j < k, ω j = ω' j) (hne : ω k ≠ ω' k)
    {x y : ℝ}
    (hx : x ∈ Set.Icc (hP.endA (k + 1) ω) (hP.endB (k + 1) ω))
    (hy : y ∈ Set.Icc (hP.endA (k + 1) ω') (hP.endB (k + 1) ω')) :
    hP.gapEps k ≤ |x - y| := by
  have hpw_eq : hP.pw k ω = hP.pw k ω' := hP.pw_congr k hpre
  let p := hP.pw k ω
  have hp_pos : 0 < lurothCylinderLength p := lurothCylinderLength_pos (hP.pw_ge2 hB k ω)
  let u : ℝ := (x - lurothConvergent p) / lurothCylinderLength p
  let v : ℝ := (y - lurothConvergent p) / lurothCylinderLength p
  have hu_mem : u ∈ Set.Icc (lurothConvergent (hP.stepWord k (ω k)))
      (lurothConvergent (hP.stepWord k (ω k)) +
        lurothCylinderLength (hP.stepWord k (ω k))) := by
    have hx1 := hx.1; have hx2 := hx.2; dsimp [endA, endB] at hx1 hx2
    rw [pw_succ, lurothConvergent_cast] at hx1 hx2
    rw [lurothCylinderLength_cast] at hx2
    rw [lurothConvergent_add] at hx1 hx2
    rw [lurothCylinderLength_add] at hx2
    exact ⟨(le_div_iff₀ hp_pos).mpr (by linarith), (div_le_iff₀ hp_pos).mpr (by linarith)⟩
  have hv_mem : v ∈ Set.Icc (lurothConvergent (hP.stepWord k (ω' k)))
      (lurothConvergent (hP.stepWord k (ω' k)) +
        lurothCylinderLength (hP.stepWord k (ω' k))) := by
    have hy1 := hy.1; have hy2 := hy.2; dsimp [endA, endB] at hy1 hy2
    rw [pw_succ, lurothConvergent_cast] at hy1 hy2
    rw [lurothCylinderLength_cast] at hy2
    rw [lurothConvergent_add] at hy1 hy2
    rw [lurothCylinderLength_add] at hy2
    have hy1' : lurothConvergent p +
        lurothCylinderLength p * lurothConvergent (hP.stepWord k (ω' k)) ≤ y := by
      simpa [p, hpw_eq] using hy1
    have hy2' : y ≤ lurothConvergent p +
        lurothCylinderLength p * lurothConvergent (hP.stepWord k (ω' k)) +
        lurothCylinderLength p * lurothCylinderLength (hP.stepWord k (ω' k)) := by
      simpa [p, hpw_eq] using hy2
    exact ⟨(le_div_iff₀ hp_pos).mpr (by linarith), (div_le_iff₀ hp_pos).mpr (by linarith)⟩
  have habs : |x - y| = lurothCylinderLength p * |u - v| := by
    have hdiff : x - y = lurothCylinderLength p * (u - v) := by
      dsimp [u, v]; field_simp [hp_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos hp_pos]
  rw [show hP.gapEps k = (∏ j ∈ Finset.range k, hP.stepFac j) * hP.stepFac k from
    Finset.prod_range_succ _ _, habs]
  exact mul_le_mul (hP.hpw_len_ge hB k ω) (hP.hstep_core_sep hB k hne hu_mem hv_mem)
    (hP.hstepFac_pos hB k).le hp_pos.le

private lemma ha_strict {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B)
    (k : ℕ) (ω : ∀ j : ℕ, Fin (hP.branchM j)) : hP.endA k ω < hP.endA (k + 1) ω := by
  dsimp [endA]; rw [pw_succ, lurothConvergent_cast, lurothConvergent_add]
  linarith [mul_pos (lurothCylinderLength_pos (hP.pw_ge2 hB k ω))
    (lurothConvergent_pos (hP.hstepLen_pos k) (hP.hstepWord_ge2 hB k (ω k)))]

private lemma hmem_expLurothStrictSetAlong {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B)
    (ω : ∀ j : ℕ, Fin (hP.branchM j)) (x : ℝ)
    (hx : ∀ k, x ∈ Set.Icc (hP.endA k ω) (hP.endB k ω)) :
    x ∈ expLurothStrictSetAlong B S := by
  have hcyl : ∀ k, 1 ≤ k → x ∈ lurothCylinder (hP.pw k ω) := fun k hk ↦ by
    have hdk : 0 < P.digCnt k := hP.hdigCnt0 ▸ hP.hdigCnt_strict hk
    rw [lurothCylinder_eq_Ioc hdk (hP.pw_ge2 hB k ω), Set.mem_Ioc]
    have hup := lurothUpperEndpoint_sub_lurothConvergent hdk (hP.pw_ge2 hB k ω)
    exact ⟨(hP.ha_strict hB k ω).trans_le (hx (k + 1)).1,
      by dsimp [endB] at hx; linarith [(hx k).2]⟩
  rw [mem_expLurothStrictSetAlong_iff]
  refine ⟨(mem_lurothCylinder_iff.mp (hcyl 1 le_rfl)).1,
    Set.infinite_of_injective_forall_mem hP.htarget_strict.injective fun r ↦ ?_⟩
  refine ⟨(hP.htarget_props r).1, by have := (hP.htarget_props r).2.1; omega, ?_⟩
  let k := P.spkLvl r
  have hk_spk : P.isSpk k = true := (hP.hisSpk_iff k).mpr ⟨r, rfl⟩
  have hsc_k : P.spkCnt k = r := (hP.hspkLvl_props r).1
  have hdk1 : P.digCnt (k + 1) = P.target r := hP.hdigCnt_spkLvl_succ r
  have hsl_k : P.stepLen k = P.rem r + 1 := by rw [hP.hstepLen_eq, ite_eq_left hk_spk, hsc_k]
  let idx : Fin (P.digCnt (k + 1)) := ⟨P.digCnt k + P.rem r, by rw [hP.hdigCnt_succ, hsl_k]; omega⟩
  have hdig_eq : lurothDigit (P.target r) x = hP.pw (k + 1) ω idx := by
    have hidx1 : idx.1 + 1 = P.target r := by
      have : idx.1 + 1 = P.digCnt (k + 1) := by dsimp [idx]; rw [hP.hdigCnt_succ, hsl_k]; omega
      exact this.trans hdk1
    have hmem := (mem_lurothCylinder_iff.mp (hcyl (k + 1) (Nat.succ_pos k))).2 idx
    exact (congrArg (fun n ↦ lurothDigit n x) hidx1).symm.trans hmem
  have hval_eq : hP.pw (k + 1) ω idx = hP.aLvl k + 2 * (ω k).1 := by
    have hsl_k' : P.stepLen k = P.rem (P.spkCnt k) + 1 := by
      rw [hP.hstepLen_eq, ite_eq_left hk_spk]
    have hsw : hP.stepWord k (ω k) =
        (Fin.snoc (fun _ : Fin (P.rem (P.spkCnt k)) ↦ (3 : ℕ)) (hP.aLvl k + 2 * (ω k).1)) ∘
          Fin.cast hsl_k' := by simp [stepWord, hk_spk]
    have hj_eq : Fin.cast (hP.hdigCnt_succ k) idx =
        Fin.natAdd (P.digCnt k) (Fin.cast hsl_k'.symm (Fin.last (P.rem (P.spkCnt k)))) := by
      ext; simp [idx, hsc_k]
    rw [pw_succ, Function.comp_apply, hj_eq, Fin.append_right, hsw, Function.comp_apply,
      Fin.cast_cast, Fin.cast_refl, id_eq, Fin.snoc_last]
  rw [hdig_eq, hval_eq]
  exact (hdk1 ▸ hP.haLvl_gt k).trans_le (by exact_mod_cast Nat.le_add_right _ _)

private lemma hprod_step {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B)
    (k : ℕ) :
    (∏ j ∈ Finset.range k, (hP.branchM j : ℝ)) * ((hP.branchM k : ℝ) * hP.gapEps k) ^ s =
      (∏ j ∈ Finset.range k, (hP.branchM j : ℝ) * (hP.stepFac j) ^ s) *
        ((hP.branchM k : ℝ) * hP.stepFac k) ^ s := by
  have hp_pos : 0 < ∏ j ∈ Finset.range k, hP.stepFac j :=
    Finset.prod_pos fun j _ ↦ hP.hstepFac_pos hB j
  have hmk_pos : 0 < (hP.branchM k : ℝ) := by
    exact_mod_cast (by have := hP.hbranchM_ge2 hB k; omega : 0 < hP.branchM k)
  rw [show hP.gapEps k = (∏ j ∈ Finset.range k, hP.stepFac j) * hP.stepFac k from
      Finset.prod_range_succ _ _,
    show (hP.branchM k : ℝ) * ((∏ j ∈ Finset.range k, hP.stepFac j) * hP.stepFac k) =
      (∏ j ∈ Finset.range k, hP.stepFac j) * ((hP.branchM k : ℝ) * hP.stepFac k) by ring,
    Real.mul_rpow hp_pos.le (mul_pos hmk_pos (hP.hstepFac_pos hB k)).le,
    ← Real.finsetProd_rpow _ _ (fun j _ ↦ (hP.hstepFac_pos hB j).le), ← mul_assoc,
    ← Finset.prod_mul_distrib]

private lemma hspk_term {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P)
    (hB : 1 < B) (hs_half : 1 / 2 < s) (hs_lt1 : s < 1) {j : ℕ} (hj : P.isSpk j = true) :
    ((1 / 6 : ℝ) ^ N / 24) * B ^ (-(2 * s - 1) * (P.digCnt (j + 1) : ℝ)) ≤
      (hP.branchM j : ℝ) * (hP.stepFac j) ^ s := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  simp only [branchM, stepFac, hj, ↓reduceIte]
  have hA4 : 4 ≤ hP.aLvl j := hP.haLvl_ge4 hB hj
  have hA_r : (4 : ℝ) ≤ (hP.aLvl j : ℝ) := by exact_mod_cast hA4
  have hdiv3 : (hP.aLvl j : ℝ) / 3 ≤ ((hP.aLvl j / 2 : ℕ) : ℝ) := by
    have : (hP.aLvl j : ℝ) ≤ 3 * ((hP.aLvl j / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : hP.aLvl j ≤ 3 * (hP.aLvl j / 2))
    linarith
  have hc_pad_pos : 0 < (1 / 6 : ℝ) ^ N := by positivity
  have hc_pad_le1 : (1 / 6 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_fac : (((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl j : ℝ) ^ 2)) ^ s =
      ((1 / 6 : ℝ) ^ N) ^ s * ((4 : ℝ) ^ s)⁻¹ * (hP.aLvl j : ℝ) ^ (-(2 * s)) := by
    rw [Real.div_rpow hc_pad_pos.le (by positivity), Real.mul_rpow (by norm_num) (sq_nonneg _),
      show ((hP.aLvl j : ℝ) ^ 2) ^ s = (hP.aLvl j : ℝ) ^ (2 * s) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num,
      Real.rpow_neg (by linarith), div_eq_mul_inv, mul_inv]; ring
  have hA_comb : (hP.aLvl j : ℝ) * (hP.aLvl j : ℝ) ^ (-(2 * s)) =
      (hP.aLvl j : ℝ) ^ (1 - 2 * s) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (hP.aLvl j : ℝ)]
    rw [← Real.rpow_add (by linarith), sub_eq_add_neg]
  have h2_pow : (2 * B ^ (P.digCnt (j + 1))) ^ (1 - 2 * s) =
      (2 : ℝ) ^ (1 - 2 * s) * B ^ (-(2 * s - 1) * (P.digCnt (j + 1) : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (pow_pos hB0 _).le,
      ← Real.rpow_natCast B (P.digCnt (j + 1)), ← Real.rpow_mul hB0.le]; congr 2; ring
  have hconst : ((1 / 6 : ℝ) ^ N) / 24 ≤
      (1 / 3 : ℝ) * ((1 / 6 : ℝ) ^ N) ^ s * ((4 : ℝ) ^ s)⁻¹ * (2 : ℝ) ^ (1 - 2 * s) := by
    have hc_s : (1 / 6 : ℝ) ^ N ≤ ((1 / 6 : ℝ) ^ N) ^ s :=
      (Real.rpow_le_rpow_of_exponent_ge hc_pad_pos hc_pad_le1 hs_lt1.le).trans_eq'
        (Real.rpow_one _)
    have h4i : (1 / 4 : ℝ) ≤ ((4 : ℝ) ^ s)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_lt1.le).trans_eq (Real.rpow_one _))
    have h2s : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 - 2 * s) := by
      simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -1 ≤ 1 - 2 * s)
    have hstep1 : (1 / 3 : ℝ) * (1 / 6 : ℝ) ^ N ≤ (1 / 3 : ℝ) * ((1 / 6 : ℝ) ^ N) ^ s :=
      mul_le_mul_of_nonneg_left hc_s (by norm_num)
    have hstep2 := mul_le_mul hstep1 h4i (by norm_num) (by positivity)
    have hstep3 := mul_le_mul hstep2 h2s (by norm_num) (by positivity)
    linarith
  calc ((1 / 6 : ℝ) ^ N / 24) * B ^ (-(2 * s - 1) * (P.digCnt (j + 1) : ℝ))
      ≤ ((1 / 3 : ℝ) * ((1 / 6 : ℝ) ^ N) ^ s * ((4 : ℝ) ^ s)⁻¹ * (2 : ℝ) ^ (1 - 2 * s)) *
          B ^ (-(2 * s - 1) * (P.digCnt (j + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_pos_of_pos hB0 _).le
    _ = (1 / 3 : ℝ) * ((1 / 6 : ℝ) ^ N) ^ s * ((4 : ℝ) ^ s)⁻¹ *
          (2 * B ^ (P.digCnt (j + 1))) ^ (1 - 2 * s) := by rw [h2_pow]; ring
    _ ≤ (1 / 3 : ℝ) * ((1 / 6 : ℝ) ^ N) ^ s * ((4 : ℝ) ^ s)⁻¹ *
          (hP.aLvl j : ℝ) ^ (1 - 2 * s) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) (hP.haLvl_le hB j) (by linarith))
          (by positivity)
    _ = ((hP.aLvl j : ℝ) / 3) * (((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl j : ℝ) ^ 2)) ^ s := by
        rw [hpow_fac, ← hA_comb]; ring
    _ ≤ ((hP.aLvl j / 2 : ℕ) : ℝ) * (((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl j : ℝ) ^ 2)) ^ s :=
        mul_le_mul_of_nonneg_right hdiv3 (by positivity)

private lemma hcur_term {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P)
    (hB : 1 < B) (hs0 : 0 < s) (hs_lt1 : s < 1) (k : ℕ) :
    min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) *
        B ^ (if P.isSpk k then -s * (P.digCnt (k + 1) : ℝ) else 0) ≤
      ((hP.branchM k : ℝ) * hP.stepFac k) ^ s := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  cases hk : P.isSpk k with
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte, Real.rpow_zero, mul_one, branchM, stepFac]
    have hK1 : (1 : ℝ) ≤ (P.W.card : ℝ) := by
      exact_mod_cast (by have := hP.hK_ge2; omega : 1 ≤ P.W.card)
    exact (min_le_left _ _).trans (Real.rpow_le_rpow (div_pos hP.hL_pos (by norm_num)).le
      (by nlinarith [hP.hL_pos]) hs0.le)
  | true =>
    simp only [hk, ↓reduceIte, branchM, stepFac]
    have hA4 : 4 ≤ hP.aLvl k := hP.haLvl_ge4 hB hk
    have hA_r : (4 : ℝ) ≤ (hP.aLvl k : ℝ) := by exact_mod_cast hA4
    have hc_pad_pos : 0 < (1 / 6 : ℝ) ^ N := by positivity
    have hc_pad_le1 : (1 / 6 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdiv3 : (hP.aLvl k : ℝ) / 3 ≤ ((hP.aLvl k / 2 : ℕ) : ℝ) := by
      have : (hP.aLvl k : ℝ) ≤ 3 * ((hP.aLvl k / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : hP.aLvl k ≤ 3 * (hP.aLvl k / 2))
      linarith
    have hinner : ((1 / 6 : ℝ) ^ N) / (24 * B ^ (P.digCnt (k + 1))) ≤
        ((hP.aLvl k / 2 : ℕ) : ℝ) * (((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl k : ℝ) ^ 2)) := by
      have h1 : ((1 / 6 : ℝ) ^ N) / (12 * (hP.aLvl k : ℝ)) =
          ((hP.aLvl k : ℝ) / 3) * (((1 / 6 : ℝ) ^ N) / (4 * (hP.aLvl k : ℝ) ^ 2)) := by
        have hA0 : (hP.aLvl k : ℝ) ≠ 0 := by linarith
        field_simp; ring
      exact (div_le_div_of_nonneg_left hc_pad_pos.le (by positivity)
        (by linarith [hP.haLvl_le hB k])).trans
        (h1 ▸ mul_le_mul_of_nonneg_right hdiv3 (by positivity))
    have hcp_s : (1 / 6 : ℝ) ^ N / 24 ≤ ((1 / 6 : ℝ) ^ N / 24) ^ s :=
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hs_lt1.le).trans_eq'
        (Real.rpow_one _)
    have hrhs : (((1 / 6 : ℝ) ^ N) / (24 * B ^ (P.digCnt (k + 1)))) ^ s =
        ((1 / 6 : ℝ) ^ N / 24) ^ s * B ^ (-s * (P.digCnt (k + 1) : ℝ)) := by
      rw [show ((1 / 6 : ℝ) ^ N) / (24 * B ^ (P.digCnt (k + 1))) =
          ((1 / 6 : ℝ) ^ N / 24) * (B ^ (P.digCnt (k + 1)))⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (pow_pos hB0 _).le, ← Real.rpow_neg (pow_pos hB0 _).le,
        ← Real.rpow_natCast B (P.digCnt (k + 1)), ← Real.rpow_mul hB0.le]; congr 2; ring
    exact ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hcp_s)
      (Real.rpow_pos_of_pos hB0 _).le).trans_eq hrhs.symm).trans
      (Real.rpow_le_rpow (by positivity) hinner hs0.le)

private lemma hconst_factor {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (k : ℕ) :
    (2 : ℝ) ^ (P.blockCnt k) ≤
      (4 : ℝ) ^ (P.blockCnt k) * ((1 / 6 : ℝ) ^ N / 24) ^ (P.spkCnt k) := by
  let R : ℕ := 7 * N + 23
  have h2R_ge : (24 : ℝ) * (6 : ℝ) ^ N ≤ (2 : ℝ) ^ R := by
    have hnat : 24 * 6 ^ N ≤ 2 ^ R := calc
      24 * 6 ^ N ≤ 32 * 8 ^ N := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) N)
      _ = 2 ^ (5 + 3 * N) := by rw [show 8 = 2 ^ 3 by norm_num, ← pow_mul, pow_add]; norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) (by dsimp [R]; omega)
    exact_mod_cast hnat
  have hcp_ge : ((2 : ℝ) ^ R)⁻¹ ≤ (1 / 6 : ℝ) ^ N / 24 := by
    rw [show (1 / 6 : ℝ) ^ N / 24 = (24 * (6 : ℝ) ^ N)⁻¹ by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_inv, mul_comm]]
    exact inv_anti₀ (by positivity) h2R_ge
  have hinv : (2 : ℝ) ^ (R * P.spkCnt k) * (((2 : ℝ) ^ R)⁻¹) ^ (P.spkCnt k) = 1 := by
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  calc (2 : ℝ) ^ (P.blockCnt k)
      = (2 : ℝ) ^ (P.blockCnt k) * ((2 : ℝ) ^ (R * P.spkCnt k) *
          (((2 : ℝ) ^ R)⁻¹) ^ (P.spkCnt k)) := by rw [hinv, mul_one]
    _ ≤ (2 : ℝ) ^ (P.blockCnt k) *
          ((2 : ℝ) ^ (P.blockCnt k) * ((1 / 6 : ℝ) ^ N / 24) ^ (P.spkCnt k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ (by norm_num)
          (hP.hcnt_props k).2.2.2) (pow_le_pow_left₀ (by positivity) hcp_ge _)
          (by positivity) (by positivity)) (by positivity)
    _ = (4 : ℝ) ^ (P.blockCnt k) * ((1 / 6 : ℝ) ^ N / 24) ^ (P.spkCnt k) := by
        rw [← mul_assoc, ← mul_pow]; norm_num

private lemma hdom_succ {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hs_half : 1 / 2 < s) (m b_cnt : ℕ)
    (hbc : ((7 * N + 23) - 1) * P.target m ≤ b_cnt) :
    ((m + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) +
      (2 * s - 1) * (∑ r' ∈ Finset.range (m + 1), (P.target r' : ℝ)) ≤
      2 * s * (b_cnt : ℝ) := by
  have hsum : ∑ r' ∈ Finset.range (m + 1), (P.target r' : ℝ) ≤ 2 * (P.target m : ℝ) := by
    exact_mod_cast hP.htarget_sum_le m
  have hm2 : ((m + 2 : ℕ) : ℝ) ≤ (P.target m : ℝ) := by exact_mod_cast hP.htarget_ge_add2 m
  have hbc_r : ((N + 1 + 2 : ℕ) : ℝ) * (P.target m : ℝ) ≤ (b_cnt : ℝ) := by
    have hR : N + 1 + 2 ≤ (7 * N + 23) - 1 := by omega
    exact_mod_cast (Nat.mul_le_mul_right (P.target m) hR).trans hbc
  have hN_nn : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
  have htm_nn : (0 : ℝ) ≤ (P.target m : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hm2 hN_nn
  have h2 := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 2 * s - 1)
  have h3 : (P.target m : ℝ) * (((N + 1 : ℕ) : ℝ) + 2) ≤ (b_cnt : ℝ) := by
    push_cast at hbc_r ⊢; linarith
  have h4 := le_mul_of_one_le_left
    (mul_nonneg htm_nn (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ) + 2)) (by linarith : 1 ≤ 2 * s)
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * s)
  have hp : 0 ≤ (2 * s - 1) * ((P.target m : ℝ) * ((N + 1 : ℕ) : ℝ)) :=
    mul_nonneg (by linarith) (mul_nonneg htm_nn hN_nn)
  linarith

private lemma hE_nonneg {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hs_half : 1 / 2 < s) (hs_lt1 : s < 1) (k : ℕ) :
    0 ≤ (s * ((N + 1 : ℕ) : ℝ) + 2 * s) * (P.blockCnt k : ℝ) -
      (2 * s - 1) * (∑ j ∈ (Finset.range k).filter (fun j ↦ P.isSpk j = true),
        (P.digCnt (j + 1) : ℝ)) -
      (if P.isSpk k then s * (P.digCnt (k + 1) : ℝ) else 0) := by
  have hs0 : 0 < s := by linarith
  have hsum_img : ∑ j ∈ (Finset.range k).filter (fun j ↦ P.isSpk j = true),
      (P.digCnt (j + 1) : ℝ) = ∑ r' ∈ Finset.range (P.spkCnt k), (P.target r' : ℝ) := by
    rw [(hP.hspk_struct k).1, Finset.sum_image (fun _ _ _ _ h ↦ hP.hspk_strict.injective h)]
    exact Finset.sum_congr rfl fun r' _ ↦ by rw [hP.hdigCnt_spkLvl_succ r']
  rw [hsum_img]
  cases hk : P.isSpk k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    rcases Nat.eq_zero_or_pos (P.spkCnt k) with h0 | hpos
    · rw [h0, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]; positivity
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hr, Finset.sum_range_succ]
      have hbc_le := hP.hblockCnt_mono (((hP.hspk_struct k).2 r).mpr (by omega)).le
      have htr_le : (P.target r : ℝ) ≤
          (P.blockCnt k : ℝ) * ((N + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) := by
        have := (hP.hspkLvl_props r).2.2.2
        exact_mod_cast (by nlinarith : P.target r ≤ P.blockCnt k * (N + 1) + (r + 1) * (N + 1))
      have htr_mul := mul_le_mul_of_nonneg_left htr_le (by linarith : 0 ≤ 2 * s - 1)
      have h1_le := mul_le_mul_of_nonneg_right (by linarith : 2 * s - 1 ≤ s)
        (by positivity : 0 ≤ (P.blockCnt k : ℝ) * ((N + 1 : ℕ) : ℝ))
      rcases r with _ | m
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        have hbc_ge : ((0 + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ≤ (P.blockCnt k : ℝ) := by
          have := (hP.hspkLvl_props 0).2.1.trans hbc_le
          exact_mod_cast (by omega : (0 + 1) * (N + 1) ≤ P.blockCnt k)
        have h2 := mul_le_mul_of_nonneg_left hbc_ge (by linarith : 0 ≤ 2 * s - 1)
        have h3 := mul_le_mul_of_nonneg_right (by linarith : 2 * s - 1 ≤ 2 * s)
          (by positivity : 0 ≤ (P.blockCnt k : ℝ))
        linarith
      · have hdom := hP.hdom_succ hs_half m (P.blockCnt k) ((hP.hspkLvl_props m).2.2.1.trans hbc_le)
        have h2s := mul_le_of_le_one_left
          (by positivity : 0 ≤ ((m + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))
          (by linarith : 2 * s - 1 ≤ 1)
        push_cast at htr_mul h1_le hdom h2s ⊢; linarith
  | true =>
    simp only [↓reduceIte]
    have hk_eq : k = P.spkLvl (P.spkCnt k) := hP.hspk_eq_spkCnt hk
    have hdk_eq : P.digCnt (k + 1) = P.target (P.spkCnt k) := by
      calc P.digCnt (k + 1) = P.digCnt (P.spkLvl (P.spkCnt k) + 1) := by rw [← hk_eq]
        _ = P.target (P.spkCnt k) := hP.hdigCnt_spkLvl_succ (P.spkCnt k)
    rw [hdk_eq]
    rcases hsc : P.spkCnt k with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]
      have ht0_le : (P.target 0 : ℝ) ≤
          (P.blockCnt k : ℝ) * ((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) := by
        have h1 := (hP.hspkLvl_props 0).2.2.2
        have hspk0 : P.spkLvl 0 = k := by rw [hk_eq, hsc]
        rw [hspk0] at h1
        exact_mod_cast (by nlinarith : P.target 0 ≤ P.blockCnt k * (N + 1) + (N + 1))
      have hbc_ge : ((N + 1 : ℕ) : ℝ) ≤ (P.blockCnt k : ℝ) := by
        have h1 := (hP.hspkLvl_props 0).2.1
        have hspk0 : P.spkLvl 0 = k := by rw [hk_eq, hsc]
        rw [hspk0] at h1
        exact_mod_cast (by omega : N + 1 ≤ P.blockCnt k)
      have hmul := mul_le_mul_of_nonneg_left ht0_le hs0.le
      have h1 := mul_le_mul_of_nonneg_left hbc_ge hs0.le
      have h2 := mul_le_mul_of_nonneg_right (by linarith : s ≤ 2 * s)
        (by positivity : 0 ≤ (P.blockCnt k : ℝ))
      linarith
    · have ht_le : (P.target (m + 1) : ℝ) ≤
          (P.blockCnt k : ℝ) * ((N + 1 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) := by
        have h1 := (hP.hspkLvl_props (m + 1)).2.2.2
        have hspkm1 : P.spkLvl (m + 1) = k := by rw [hk_eq, hsc]
        rw [hspkm1] at h1
        exact_mod_cast (by nlinarith :
          P.target (m + 1) ≤ P.blockCnt k * (N + 1) + (m + 2) * (N + 1))
      have hbc_ge : ((7 * N + 23) - 1) * P.target m ≤ P.blockCnt k := by
        have h1 := (hP.hspkLvl_props m).2.2.1
        have hspkm1 : P.spkLvl (m + 1) = k := by rw [hk_eq, hsc]
        rwa [hspkm1] at h1
      have hdom := hP.hdom_succ hs_half m (P.blockCnt k) hbc_ge
      have hmul := mul_le_mul_of_nonneg_left ht_le hs0.le
      have h2_le := mul_le_of_le_one_left
        (by positivity : 0 ≤ ((m + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) hs_lt1.le
      linarith

private lemma hprod_ge {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (hs_half : 1 / 2 < s) (hs_lt1 : s < 1) (k : ℕ) :
    min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) * (2 : ℝ) ^ (P.blockCnt k) ≤
      (∏ j ∈ Finset.range k, (hP.branchM j : ℝ)) * ((hP.branchM k : ℝ) * hP.gapEps k) ^ s := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hs0 : 0 < s := by linarith
  have hc_min_pos : 0 < min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) :=
    lt_min (Real.rpow_pos_of_pos (div_pos hP.hL_pos (by norm_num)) s) (by positivity)
  rw [hP.hprod_step hB k]
  let eB (j : ℕ) : ℝ :=
    if P.isSpk j then -(2 * s - 1) * (P.digCnt (j + 1) : ℝ)
    else s * ((N + 1 : ℕ) : ℝ) + 2 * s
  let fC (j : ℕ) : ℝ := if P.isSpk j then (1 / 6 : ℝ) ^ N / 24 else 4
  have hprod_low : (∏ j ∈ Finset.range k, fC j) * (∏ j ∈ Finset.range k, B ^ (eB j)) ≤
      ∏ j ∈ Finset.range k, (hP.branchM j : ℝ) * (hP.stepFac j) ^ s := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp [fC]; split_ifs <;> positivity) fun j _ ↦ ?_
    dsimp [fC, eB]
    cases hj : P.isSpk j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, branchM, stepFac, hj]
      exact hP.hKL_key
    | true => simp only [↓reduceIte]; exact hP.hspk_term hB hs_half hs_lt1 hj
  have hnot_eq : (Finset.range k).filter (fun j ↦ ¬ P.isSpk j = true) =
      (Finset.range k).filter (fun j ↦ P.isSpk j = false) := by ext j; simp
  have hprod_fC : ∏ j ∈ Finset.range k, fC j =
      (4 : ℝ) ^ (P.blockCnt k) * ((1 / 6 : ℝ) ^ N / 24) ^ (P.spkCnt k) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range k) (fun j ↦ P.isSpk j = true),
      hnot_eq, mul_comm]
    have hp1 : ∏ j ∈ (Finset.range k).filter (fun j ↦ P.isSpk j = false), fC j =
        (4 : ℝ) ^ (P.blockCnt k) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ (4 : ℝ))
          (fun j hj ↦ by simp [fC, (Finset.mem_filter.mp hj).2]),
        Finset.prod_const, ← (hP.hcnt_props k).1]
    have hp2 : ∏ j ∈ (Finset.range k).filter (fun j ↦ P.isSpk j = true), fC j =
        ((1 / 6 : ℝ) ^ N / 24) ^ (P.spkCnt k) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ (1 / 6 : ℝ) ^ N / 24)
          (fun j hj ↦ by simp [fC, (Finset.mem_filter.mp hj).2]),
        Finset.prod_const, ← (hP.hcnt_props k).2.1]
    rw [hp1, hp2]
  have hprod_fB : ∏ j ∈ Finset.range k, B ^ (eB j) =
      B ^ ((s * ((N + 1 : ℕ) : ℝ) + 2 * s) * (P.blockCnt k : ℝ) -
        (2 * s - 1) * (∑ j ∈ (Finset.range k).filter (fun j ↦ P.isSpk j = true),
          (P.digCnt (j + 1) : ℝ))) := by
    rw [← Real.rpow_sum_of_pos hB0]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun j ↦ P.isSpk j = true),
      hnot_eq]
    have hs1 : ∑ j ∈ (Finset.range k).filter (fun j ↦ P.isSpk j = false), eB j =
        (s * ((N + 1 : ℕ) : ℝ) + 2 * s) * (P.blockCnt k : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ s * ((N + 1 : ℕ) : ℝ) + 2 * s)
          (fun j hj ↦ by simp [eB, (Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, ← (hP.hcnt_props k).1, mul_comm]
    have hs2 : ∑ j ∈ (Finset.range k).filter (fun j ↦ P.isSpk j = true), eB j =
        -(2 * s - 1) * ∑ j ∈ (Finset.range k).filter (fun j ↦ P.isSpk j = true),
          (P.digCnt (j + 1) : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun j ↦ -(2 * s - 1) * (P.digCnt (j + 1) : ℝ))
          (fun j hj ↦ by simp [eB, (Finset.mem_filter.mp hj).2]),
        ← Finset.mul_sum]
    rw [hs1, hs2]; ring
  have hB_ge1 : (1 : ℝ) ≤ (∏ j ∈ Finset.range k, B ^ (eB j)) *
      B ^ (if P.isSpk k then -s * (P.digCnt (k + 1) : ℝ) else 0) := by
    rw [hprod_fB, ← Real.rpow_add hB0]
    refine Real.one_le_rpow hB.le ?_
    have hE := hP.hE_nonneg hs_half hs_lt1 k; split_ifs at hE ⊢ <;> linarith
  calc min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) * (2 : ℝ) ^ (P.blockCnt k)
      ≤ min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) *
          ((4 : ℝ) ^ (P.blockCnt k) * ((1 / 6 : ℝ) ^ N / 24) ^ (P.spkCnt k)) :=
        mul_le_mul_of_nonneg_left (hP.hconst_factor k) hc_min_pos.le
    _ ≤ (min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) *
          ((4 : ℝ) ^ (P.blockCnt k) * ((1 / 6 : ℝ) ^ N / 24) ^ (P.spkCnt k))) *
          ((∏ j ∈ Finset.range k, B ^ (eB j)) *
            B ^ (if P.isSpk k then -s * (P.digCnt (k + 1) : ℝ) else 0)) :=
        le_mul_of_one_le_right (by positivity) hB_ge1
    _ = ((∏ j ∈ Finset.range k, fC j) * (∏ j ∈ Finset.range k, B ^ (eB j))) *
          (min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) *
            B ^ (if P.isSpk k then -s * (P.digCnt (k + 1) : ℝ) else 0)) := by
        rw [hprod_fC]; ring
    _ ≤ (∏ j ∈ Finset.range k, (hP.branchM j : ℝ) * (hP.stepFac j) ^ s) *
          ((hP.branchM k : ℝ) * hP.stepFac k) ^ s :=
        mul_le_mul hprod_low (hP.hcur_term hB hs0 hs_lt1 k) (by positivity)
          (Finset.prod_nonneg fun j _ ↦ by have := hP.hstepFac_pos hB j; positivity)

private lemma dimH_lower_of_params {B s : ℝ} {S : Set ℕ} {N : ℕ} {P : SpikeCantorTree N}
    (hP : SpikeCantorCond B s S P) (hB : 1 < B) (hs_half : 1 / 2 < s) (hs_lt1 : s < 1) :
    ENNReal.ofReal s ≤ dimH (expLurothStrictSetAlong B S) := by
  have hle : ∀ k ω, hP.endA k ω ≤ hP.endB k ω := fun k ω ↦ by
    dsimp [endA, endB]; linarith [lurothCylinderLength_pos (hP.pw_ge2 hB k ω)]
  have hb_anti : ∀ k ω, hP.endB (k + 1) ω ≤ hP.endB k ω := fun k ω ↦ by
    dsimp [endB]; rw [pw_succ, lurothConvergent_cast, lurothCylinderLength_cast,
      lurothConvergent_add, lurothCylinderLength_add, add_assoc, ← mul_add]
    have hL := lurothCylinderLength_pos (hP.pw_ge2 hB k ω)
    nlinarith [lurothConvergent_add_len_le_one (hP.stepWord k (ω k)) (hP.hstepWord_ge2 hB k (ω k))]
  have hε_anti : ∀ k, hP.gapEps (k + 1) ≤ hP.gapEps k := fun k ↦ by
    dsimp [gapEps]; rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ (hP.hstepFac_pos hB j).le)
      (hP.hstepFac_le1 hB (k + 1))
  have hbc_tend : Tendsto P.blockCnt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by
      have h1 := (hP.hcnt_props k).2.2.1
      have h3 := (Nat.le_mul_of_pos_left _ (by omega : 0 < 7 * N + 23)).trans
        (hP.hcnt_props k).2.2.2
      omega⟩
  have hc_min_pos : 0 < min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) :=
    lt_min (Real.rpow_pos_of_pos (div_pos hP.hL_pos (by norm_num)) s) (by positivity)
  have htend : Tendsto (fun k ↦ min ((P.L / 6) ^ s) ((1 / 6 : ℝ) ^ N / 24) *
      (2 : ℝ) ^ (P.blockCnt k)) atTop atTop :=
    Tendsto.const_mul_atTop hc_min_pos
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hbc_tend)
  exact MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps (ε := hP.gapEps)
    (hP.hbranchM_ge2 hB) hle (fun k ω ↦ (hP.ha_strict hB k ω).le) hb_anti
    (fun k _ _ h ↦ by dsimp [endA]; rw [hP.pw_congr k h])
    (fun k _ _ h ↦ by dsimp [endB]; rw [hP.pw_congr k h])
    (fun k ↦ Finset.prod_pos fun j _ ↦ hP.hstepFac_pos hB j) hε_anti
    (fun k ω ω' hpre hne x hx y hy ↦ hP.hsep hB k ω ω' hpre hne hx hy)
    (fun ω x hx ↦ hP.hmem_expLurothStrictSetAlong hB ω x hx)
    ((htend.eventually_ge_atTop 1).mono fun k hk ↦ hk.trans (hP.hprod_ge hB hs_half hs_lt1 k))

end SpikeCantorCond

/-- Lower bound $\sigma(B) \le \dim_{\mathrm{H}}\{x \in (0, 1] \mid B^n < d_n(x)
\text{ for infinitely many } n \in S\}$ for $B > 1$ and any infinite set $S \subseteq \mathbb{N}$,
proved via equal-frequency length-$N$ word blocks padded with buffer digit $3$ and sparse
exponential spikes landing on $S$, using `MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps`. -/
theorem singlePressureRoot_le_dimH_expLurothStrictSetAlong {B : ℝ} (hB : 1 < B)
    {S : Set ℕ} (hS : S.Infinite) :
    ENNReal.ofReal (singlePressureRoot B) ≤ dimH (expLurothStrictSetAlong B S) := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨hroot_half, hroot_lt1, _⟩ :=
    genInfPressureRoot_spec hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi
  rw [← singlePressureRoot_def] at hroot_half hroot_lt1
  have hy_nt : y ≠ ⊤ := (lt_trans hy ENNReal.ofReal_lt_top).ne
  let s : ℝ := max ((1 / 2 + singlePressureRoot B) / 2) y.toReal
  have hs_half : 1 / 2 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs_lt_root : s < singlePressureRoot B :=
    max_lt (by linarith) ((ENNReal.lt_ofReal_iff_toReal_lt hy_nt).mp hy)
  have hs_lt1 : s < 1 := hs_lt_root.trans hroot_lt1
  have hs0 : 0 < s := by linarith
  refine (by rw [← ENNReal.ofReal_toReal hy_nt]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _) :
    y ≤ ENNReal.ofReal s).trans ?_
  obtain ⟨N, W, L, hN4, hBN, hL_pos, hL_le1, hK_ge2, hW_ge2, hW_len, hKL_key⟩ :=
    exists_padded_lurothBlock hB hs0 (singlePressureRoot_def B ▸ hs_lt_root)
  obtain ⟨target, rem, spkLvl, isSpk, spkCnt, blockCnt, stepLen, digCnt,
      htarget_props, htarget_strict, htarget_ge_add2, htarget_sum_le, hrem_le, hspk_strict,
      hisSpk_iff, hcnt_props, hspk_struct, hspk_eq_spkCnt, hspkLvl_props, hblockCnt_mono,
      hstepLen_eq, hdigCnt0, hdigCnt_succ, hdigCnt_spkLvl_succ⟩ :=
    exists_sparse_spike_schedule N hS
  let P : SpikeCantorTree N :=
    { W, L, target, rem, spkLvl, isSpk, spkCnt, blockCnt, stepLen, digCnt }
  have hP : SpikeCantorCond B s S P :=
    { hN4, hBN, hL_pos, hL_le1, hK_ge2, hW_ge2, hW_len, hKL_key,
      htarget_props, htarget_strict, htarget_ge_add2, htarget_sum_le, hrem_le,
      hspk_strict, hisSpk_iff, hcnt_props, hspk_struct, hspk_eq_spkCnt, hspkLvl_props,
      hblockCnt_mono, hstepLen_eq, hdigCnt0, hdigCnt_succ, hdigCnt_spkLvl_succ }
  exact hP.dimH_lower_of_params hB hs_half hs_lt1

theorem singlePressureRoot_le_dimH_expLurothStrictSet {B : ℝ} (hB : 1 < B) :
    ENNReal.ofReal (singlePressureRoot B) ≤ dimH (expLurothStrictSet B) := by
  rw [← expLurothStrictSetAlong_univ]
  exact singlePressureRoot_le_dimH_expLurothStrictSetAlong hB Set.infinite_univ

/-! ### 5. Lemma 4.2: Dimension Formula and Properties of $s(B)$ -/

/-- For $B > 1$, $\dim_{\mathrm{H}}\{x \in (0, 1] \mid B^n < d_n(x) \text{ i.o.}\} = \sigma(B)$. -/
theorem dimH_expLurothStrictSet_eq {B : ℝ} (hB : 1 < B) :
    dimH (expLurothStrictSet B) = ENNReal.ofReal (singlePressureRoot B) :=
  le_antisymm
    ((dimH_mono (expLurothStrictSet_subset_lurothLimsupSet B)).trans
      (dimH_lurothLimsupSet_pow_le_singlePressureRoot hB))
    (singlePressureRoot_le_dimH_expLurothStrictSet hB)

/-- For $B > 1$, $\dim_{\mathrm{H}} \mathcal{E}(n \mapsto B^n) = \sigma(B)$. -/
theorem dimH_lurothLimsupSet_pow_eq {B : ℝ} (hB : 1 < B) :
    dimH (lurothLimsupSet (fun n ↦ B ^ n)) = ENNReal.ofReal (singlePressureRoot B) :=
  le_antisymm
    (dimH_lurothLimsupSet_pow_le_singlePressureRoot hB)
    ((singlePressureRoot_le_dimH_expLurothStrictSet hB).trans
      (dimH_mono (expLurothStrictSet_subset_lurothLimsupSet B)))

/-- For $B > 1$, the real-valued dimension $s(B)$ equals the pressure root $\sigma(B)$. -/
theorem expLurothDim_eq_singlePressureRoot {B : ℝ} (hB : 1 < B) :
    expLurothDim B = singlePressureRoot B := by
  obtain ⟨hhalf, _, _⟩ := genInfPressureRoot_spec hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi
  rw [expLurothDim_def, dimH_expLurothStrictSet_eq hB,
    ENNReal.toReal_ofReal (by rw [singlePressureRoot_def]; linarith)]

/-- For $B > 1$, one has $\frac{1}{2} < s(B) < 1$. -/
theorem half_lt_expLurothDim_and_lt_one {B : ℝ} (hB : 1 < B) :
    1 / 2 < expLurothDim B ∧ expLurothDim B < 1 := by
  rw [expLurothDim_eq_singlePressureRoot hB, singlePressureRoot_def]
  obtain ⟨h1, h2, _⟩ := genInfPressureRoot_spec hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi
  exact ⟨h1, h2⟩

private lemma singlePressureTerm_equiv {B : ℝ} (hB : 0 < B) (s : ℝ) :
    (∑' d : LurothDigit, (1 / (B * (d.1 : ℝ) * ((d.1 : ℝ) - 1))) ^ s) =
      ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) * B ^ (id s)) := by
  let e : ℕ ≃ LurothDigit :=
    { toFun := fun k ↦ ⟨k + 2, by omega⟩
      invFun := fun d ↦ d.1 - 2
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun d ↦ Subtype.ext (by dsimp; have := d.2; omega) }
  rw [← e.tsum_eq]
  congr 1 with d; dsimp [e]
  have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [show ((d + 2 : ℕ) : ℝ) - 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
    Real.mul_rpow (by positivity) hd1.le, Real.mul_rpow hB.le hd2.le]
  ring

private lemma tsum_genPressure_div {B : ℝ} (s : ℝ) :
    (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) * B ^ (id s))) =
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s))) / B ^ s := by
  rw [← tsum_div_const]; congr 1 with d; rw [id_eq]; ring

private lemma tsum_luroth_base_one :
    (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) = 1 := by
  refine HasSum.tsum_eq ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hpart : ∀ n : ℕ, ∑ d ∈ Finset.range n, 1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) =
      1 - 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
  simp_rw [hpart]
  simpa using tendsto_const_nhds.sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **Lemma 4.2 (pressure-equation uniqueness)**: for $B > 1$, $s = s(B)$ is the unique positive
real solution of $\sum_{d=2}^{\infty} \bigl(\frac{1}{B d(d - 1)}\bigr)^s = 1$. -/
theorem expLurothDim_is_unique_solution {B : ℝ} (hB : 1 < B) :
    (∑' d : LurothDigit, (1 / (B * (d.1 : ℝ) * ((d.1 : ℝ) - 1))) ^ (expLurothDim B)) = 1 ∧
      ∀ s : ℝ, 0 < s →
        (∑' d : LurothDigit, (1 / (B * (d.1 : ℝ) * ((d.1 : ℝ) - 1))) ^ s) = 1 →
          s = expLurothDim B := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  rw [expLurothDim_eq_singlePressureRoot hB, singlePressureRoot_def]
  refine ⟨?_, fun s _ hs ↦ ?_⟩
  · rw [singlePressureTerm_equiv hB0]
    exact tsum_genInfPressureRoot_eq_one hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi
  · rw [singlePressureTerm_equiv hB0] at hs
    have hs_half : 1 / 2 < s := by
      by_contra hle; push Not at hle
      have hnot : ¬ Summable (fun d : ℕ ↦
          1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) * B ^ (id s))) := by
        intro hsum
        have hfin : genInfinitePressure B id s < ⊤ := by
          rw [genInfinitePressure_def,
            ← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ by positivity) hsum]
          exact ENNReal.ofReal_lt_top
        rw [genInfinitePressure_eq_top_of_le_half hB0 id hle] at hfin
        exact lt_irrefl ⊤ hfin
      rw [tsum_eq_zero_of_not_summable hnot] at hs
      norm_num at hs
    have hinf : genInfinitePressure B id s = 1 := by
      rw [genInfinitePressure_eq_ofReal_tsum hB0 id hs_half, hs, ENNReal.ofReal_one]
    exact genInfPressureRoot_eq_of_eq_one hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi hinf

/-- **Lemma 4.2 (continuity)**: the map $B \mapsto s(B)$ is continuous on $(1, \infty)$. -/
theorem continuousOn_expLurothDim : ContinuousOn expLurothDim (Set.Ioi 1) :=
  (continuousOn_genInfPressureRoot id_strictMono_Ioi id_cont_Ioi id_pos_Ioi).congr
    fun _ hB ↦ expLurothDim_eq_singlePressureRoot hB

/-- The map $B \mapsto s(B)$ is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_expLurothDim : StrictAntiOn expLurothDim (Set.Ioi 1) := by
  intro B₁ hB₁ B₂ hB₂ hlt
  rw [expLurothDim_eq_singlePressureRoot hB₁, expLurothDim_eq_singlePressureRoot hB₂]
  exact strictAntiOn_genInfPressureRoot id_strictMono_Ioi id_cont_Ioi id_pos_Ioi hB₁ hB₂ hlt

/-- **Lemma 4.2 (asymptotic limit at $\infty$)**: $\lim_{B \to \infty} s(B) = \frac{1}{2}$. -/
theorem tendsto_expLurothDim_atTop : Filter.Tendsto expLurothDim Filter.atTop (𝓝 (1 / 2)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    exact ha.trans (half_lt_expLurothDim_and_lt_one hB).1
  · let s : ℝ := (1 / 2 + b) / 2
    have hs_half : 1 / 2 < s := by dsimp [s]; linarith
    have hs_lt_b : s < b := by dsimp [s]; linarith
    let Z : ℝ := ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s))
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop (by linarith : 0 < s)).eventually_gt_atTop Z] with B hB hBZ
    rw [expLurothDim_eq_singlePressureRoot hB, singlePressureRoot_def]
    refine ((genInfPressureRoot_lt_iff hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi).2 ?_).trans
      hs_lt_b
    rw [genInfinitePressure_eq_ofReal_tsum (zero_lt_one.trans hB) id hs_half, tsum_genPressure_div]
    exact ENNReal.ofReal_lt_one.2
      ((div_lt_one (Real.rpow_pos_of_pos (zero_lt_one.trans hB) s)).2 hBZ)

/-- Limit at $1^+$: $\lim_{B \to 1^+} s(B) = 1$. -/
theorem tendsto_expLurothDim_nhdsGT_one :
    Filter.Tendsto expLurothDim (𝓝[>] 1) (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let s : ℝ := max (3 / 4) ((a + 1) / 2)
    have hs_half : 1 / 2 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha_lt_s : a < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hs_lt1 : s < 1 := max_lt (by norm_num) (by linarith)
    let Z : ℝ := ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s))
    have hZ_gt1 : 1 < Z := by
      have hsum_s : Summable (fun d : ℕ ↦
          1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s))) := by
        simpa [id_eq] using summable_genInfinitePressureTerm zero_lt_one id hs_half
      have hsum_1 : Summable (fun d : ℕ ↦
          1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) := by
        simpa [id_eq] using summable_genInfinitePressureTerm zero_lt_one id
          (by norm_num : 1 / 2 < (1 : ℝ))
      have hterm_lt : ∀ d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) <
          1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s)) := fun d ↦ by
        have hd2 : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
        have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        have h1 : ((d + 2 : ℕ) : ℝ) ^ s < ((d + 2 : ℕ) : ℝ) := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < ((d + 2 : ℕ) : ℝ))
            hs_lt1
        have h2 : ((d + 1 : ℕ) : ℝ) ^ s ≤ ((d + 1 : ℕ) : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hd1 hs_lt1.le
        exact one_div_lt_one_div_of_lt (by positivity)
          (by have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ s := by positivity
              have : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
              nlinarith)
      calc (1 : ℝ)
          = ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) := tsum_luroth_base_one.symm
        _ = 1 / (((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ)) +
              ∑' d : ℕ, 1 / (((d + 1 + 2 : ℕ) : ℝ) * ((d + 1 + 1 : ℕ) : ℝ)) :=
            hsum_1.tsum_eq_zero_add
        _ < 1 / (((0 + 2 : ℕ) : ℝ) ^ s * (((0 + 1 : ℕ) : ℝ) ^ s)) +
              ∑' d : ℕ, 1 / (((d + 1 + 2 : ℕ) : ℝ) ^ s * (((d + 1 + 1 : ℕ) : ℝ) ^ s)) :=
            add_lt_add_of_lt_of_le (hterm_lt 0)
              ((hsum_1.comp_injective Nat.succ_injective).tsum_le_tsum
                (fun d ↦ (hterm_lt (d + 1)).le) (hsum_s.comp_injective Nat.succ_injective))
        _ = Z := hsum_s.tsum_eq_zero_add.symm
    have hcont : ContinuousAt (fun B : ℝ ↦ B ^ s) 1 :=
      continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero)
    have htend : Tendsto (fun B : ℝ ↦ B ^ s) (𝓝[>] 1) (𝓝 1) := by
      simpa using hcont.continuousWithinAt.tendsto (s := Set.Ioi 1)
    filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds hZ_gt1)] with B hB hBs
    rw [expLurothDim_eq_singlePressureRoot hB, singlePressureRoot_def]
    refine ha_lt_s.trans
      ((lt_genInfPressureRoot_iff hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi).2 ?_)
    rw [genInfinitePressure_eq_ofReal_tsum (zero_lt_one.trans hB) id hs_half, tsum_genPressure_div]
    exact ENNReal.one_lt_ofReal.2
      ((one_lt_div (Real.rpow_pos_of_pos (zero_lt_one.trans hB) s)).2 hBs)
  · filter_upwards [self_mem_nhdsWithin] with B hB
    exact (half_lt_expLurothDim_and_lt_one hB).2.trans hb

end Papers.arxiv_2306_06886
end
