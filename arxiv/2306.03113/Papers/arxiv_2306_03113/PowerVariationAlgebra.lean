module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Generalizing the
   Concept of Bounded Variation", arXiv:2306.03113 (v1), https://arxiv.org/abs/2306.03113.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.03113/README.md.
-/

public import Papers.arxiv_2306_03113.PowerVariationDecomposition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inclusion Theorems, Algebraic Closure, and Counterexamples (`arXiv:2306.03113v1`, Section 3)

This module formalizes the remaining theorems and examples of Section 3 of Angshuman R. Goswami,
*Generalizing the Concept of Bounded Variation* (`arXiv:2306.03113v1`):

* `Papers.«arxiv-2306.03113».thm_last_bound`, `Papers.«arxiv-2306.03113».thm_last`:
  monotonicity of the $r$-variation classes $\mathcal{BV}_{r_1}([a, b]) \subseteq
  \mathcal{BV}_{r_2}([a, b])$ for $0 < r_1 < r_2$ (`Thm last`).
* `Papers.«arxiv-2306.03113».hasFinitePVariationOn_const`,
  `Papers.«arxiv-2306.03113».hasFinitePVariationOn_add`,
  `Papers.«arxiv-2306.03113».hasFinitePVariationOn_neg`,
  `Papers.«arxiv-2306.03113».hasFinitePVariationOn_sub`,
  `Papers.«arxiv-2306.03113».hasFinitePVariationOn_smul`,
  `Papers.«arxiv-2306.03113».hasFinitePVariationOn_mul`,
  `Papers.«arxiv-2306.03113».prp_inc`:
  vector-space, ring, and pointwise product closure of $\mathcal{BV}_r([a, b])$ (`Prp inc`, extended
  from $(0, 1]$ to all $r > 0$), together with `not_hasFinitePVariationOn_inv_zero` showing
  that $h(x) = 1/x$ ($h(0) = 0$) fails to lie in $\mathcal{BV}_r([0, 1])$ for any $r > 0$.
* `Papers.«arxiv-2306.03113».thm_bv_inclusions`, `Papers.«arxiv-2306.03113».thm_bv_strict_left`,
  `Papers.«arxiv-2306.03113».thm_bv_strict_right`, `Papers.«arxiv-2306.03113».xCosInvPi`,
  `Papers.«arxiv-2306.03113».not_hasFinitePVariationOn_one_xCosInvPi`,
  `Papers.«arxiv-2306.03113».hasFinitePVariationOn_xCosInvPi_of_one_lt`:
  the strict inclusions $\bigcup_{r \in (0, 1)} \mathcal{BV}_r([a, b]) \subsetneq
  \mathcal{BV}([a, b]) \subsetneq \bigcap_{r > 1} \mathcal{BV}_r([a, b])$ (`Thm BV`).
* `Papers.«arxiv-2306.03113».altInvRpow`, `Papers.«arxiv-2306.03113».thm_last_strict`:
  strictness $\mathcal{BV}_{r_1}([0, 1]) \subsetneq \mathcal{BV}_{r_2}([0, 1])$ for all
  $0 < r_1 < r_2$.
-/

public section

namespace Papers.arxiv_2306_03113

open Set Filter

/-! ### Auxiliary power, degenerate-interval, and finite-sum inequalities -/

private lemma hasFinitePVariationOn_Icc_of_le {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) {a b : ℝ}
    (hba : b ≤ a) : HasFinitePVariationOn r f (Icc a b) := by
  rcases hba.eq_or_lt with rfl | hlt
  · have hsub : (Icc b b).Subsingleton := by
      intro x hx y hy; rw [Icc_self, mem_singleton_iff] at hx hy; rw [hx, hy]
    rw [hasFinitePVariationOn_iff, ePVariationOn_subsingleton hr f hsub]
    exact ENNReal.zero_ne_top
  · rw [hasFinitePVariationOn_iff, Icc_eq_empty_of_lt hlt, ePVariationOn_empty]
    exact ENNReal.zero_ne_top

private lemma add_rpow_le_two_rpow_mul {r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ r ≤ (2 : ℝ) ^ r * (u ^ r + v ^ r) := by
  have hmax : u + v ≤ 2 * max u v := by
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv]; linarith
    · rw [max_eq_left hvu]; linarith
  have hpow := Real.rpow_le_rpow (add_nonneg hu hv) hmax hr.le
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hu)] at hpow
  have hmax_r : max u v ^ r ≤ u ^ r + v ^ r := by
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv]; linarith [Real.rpow_nonneg hu r]
    · rw [max_eq_left hvu]; linarith [Real.rpow_nonneg hv r]
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax_r (Real.rpow_nonneg (by norm_num) r))

private lemma sum_rpow_le_rpow_sum_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hinv_nn : 0 ≤ 1 / p := by positivity
  have hinv_le : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp
  induction s using Finset.induction_on with
  | empty =>
      simp [Real.zero_rpow hp_pos.ne']
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs_nn : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsub := Real.rpow_add_le_add_rpow
        (Real.rpow_nonneg ha_nn p) (Real.rpow_nonneg hs_nn p) hinv_nn hinv_le
      rw [← Real.rpow_mul ha_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hs_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hsub
      have hstep := Real.rpow_le_rpow
        (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg ha_nn p) (Real.rpow_nonneg hs_nn p)) _)
        hsub hp_pos.le
      rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg ha_nn p) (Real.rpow_nonneg hs_nn p)),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hstep
      exact (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _).trans hstep

/-! ### Monotonicity in the exponent (`Thm last`) -/

/-- `Thm last` (quantitative bound): if `0 < r₁ ≤ r₂` and `f` has finite $r_1$-variation on
`[a, b]`, then `f` has finite $r_2$-variation on `[a, b]` with
`V_a^b^{r₂}(f) ≤ (V_a^b^{r₁}(f)) ^ (r₂ / r₁)`. -/
theorem thm_last_bound {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r₁ f (Icc a b)) :
    HasFinitePVariationOn r₂ f (Icc a b) ∧
      (ePVariationOn r₂ f (Icc a b)).toReal ≤
        (ePVariationOn r₁ f (Icc a b)).toReal ^ (r₂ / r₁) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr
  have hp : 1 ≤ r₂ / r₁ := (one_le_div hr₁).mpr hr
  rcases le_or_gt b a with hba | hab
  · rcases hba.eq_or_lt with rfl | hlt
    · have hsub : (Icc b b).Subsingleton := by
        intro x hx y hy
        rw [Icc_self, mem_singleton_iff] at hx hy
        rw [hx, hy]
      have hz₁ : ePVariationOn r₁ f (Icc b b) = 0 := ePVariationOn_subsingleton hr₁ f hsub
      have hz₂ : ePVariationOn r₂ f (Icc b b) = 0 := ePVariationOn_subsingleton hr₂ f hsub
      refine ⟨?_, ?_⟩
      · rw [hasFinitePVariationOn_iff, hz₂]; exact ENNReal.zero_ne_top
      · rw [hz₁, hz₂, ENNReal.toReal_zero, Real.zero_rpow (by positivity)]
    · have hemp : Icc a b = ∅ := Icc_eq_empty_of_lt hlt
      refine ⟨?_, ?_⟩
      · rw [hasFinitePVariationOn_iff, hemp, ePVariationOn_empty]; exact ENNReal.zero_ne_top
      · rw [hemp, ePVariationOn_empty, ENNReal.toReal_zero]
        exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hP : ∀ P : Partition a b,
      partitionPVariation r₂ f P ≤ (ePVariationOn r₁ f (Icc a b)).toReal ^ (r₂ / r₁) := by
    intro P
    rw [partitionPVariation_def]
    have hrewrite :
        ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r₂ =
          ∑ i : Fin (P.n + 1), (|f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r₁) ^ (r₂ / r₁) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr₁.ne']
    rw [hrewrite]
    calc
      ∑ i : Fin (P.n + 1), (|f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r₁) ^ (r₂ / r₁) ≤
          (∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r₁) ^ (r₂ / r₁) :=
        sum_rpow_le_rpow_sum_of_one_le Finset.univ hp (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r₁)
      _ = partitionPVariation r₁ f P ^ (r₂ / r₁) := by rw [← partitionPVariation_def]
      _ ≤ (ePVariationOn r₁ f (Icc a b)).toReal ^ (r₂ / r₁) :=
        Real.rpow_le_rpow (partitionPVariation_nonneg r₁ f P)
          (partitionPVariation_le_of_hasFinitePVariationOn hr₁.le hf P) (by positivity)
  have hfin : HasFinitePVariationOn r₂ f (Icc a b) :=
    (hasFinitePVariationOn_Icc_iff_bddAbove hr₂ f hab).mpr
      ⟨(ePVariationOn r₁ f (Icc a b)).toReal ^ (r₂ / r₁), by rintro _ ⟨P, rfl⟩; exact hP P⟩
  refine ⟨hfin, ?_⟩
  rw [toReal_ePVariationOn_Icc_eq_sSup hr₂ hab hfin]
  have hne : Nonempty (Partition a b) := nonempty_partition_iff.mpr hab
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨P, rfl⟩
  exact hP P

/-- `Thm last`: for `0 < r₁ < r₂`, every function of finite $r_1$-variation on `[a, b]`
also has finite $r_2$-variation on `[a, b]`. -/
theorem thm_last {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {a b : ℝ} :
    { f : ℝ → ℝ | HasFinitePVariationOn r₁ f (Icc a b) } ⊆
      { f : ℝ → ℝ | HasFinitePVariationOn r₂ f (Icc a b) } :=
  fun _ hf ↦ (thm_last_bound hr₁ hr.le hf).1

/-! ### Vector space and product closure (`Prp inc`) and Erratum 2 -/

/-- Constant functions have finite $r$-variation on `[a, b]` for every `0 < r`. -/
theorem hasFinitePVariationOn_const {r : ℝ} (hr : 0 < r) (c : ℝ) (a b : ℝ) :
    HasFinitePVariationOn r (fun _ : ℝ ↦ c) (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact hasFinitePVariationOn_Icc_of_le hr _ hba
  refine (hasFinitePVariationOn_Icc_iff_bddAbove hr _ hab).mpr ⟨0, ?_⟩
  rintro _ ⟨P, rfl⟩
  simp [partitionPVariation_def, Real.zero_rpow hr.ne']

/-- Sum closure of finite $r$-variation on `[a, b]` for every `0 < r`. -/
theorem hasFinitePVariationOn_add {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hg : HasFinitePVariationOn r g (Icc a b)) :
    HasFinitePVariationOn r (fun x ↦ f x + g x) (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact hasFinitePVariationOn_Icc_of_le hr _ hba
  refine (hasFinitePVariationOn_Icc_iff_bddAbove hr _ hab).mpr ?_
  refine ⟨(2 : ℝ) ^ r * ((ePVariationOn r f (Icc a b)).toReal +
    (ePVariationOn r g (Icc a b)).toReal), ?_⟩
  rintro _ ⟨P, rfl⟩
  rw [partitionPVariation_def]
  calc
    ∑ i : Fin (P.n + 1), |(f (P.pts i.succ) + g (P.pts i.succ)) -
        (f (P.pts i.castSucc) + g (P.pts i.castSucc))| ^ r ≤
        ∑ i : Fin (P.n + 1),
          ((2 : ℝ) ^ r * (|f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r +
            |g (P.pts i.succ) - g (P.pts i.castSucc)| ^ r)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have htri : |(f (P.pts i.succ) + g (P.pts i.succ)) -
          (f (P.pts i.castSucc) + g (P.pts i.castSucc))| ≤
          |f (P.pts i.succ) - f (P.pts i.castSucc)| +
            |g (P.pts i.succ) - g (P.pts i.castSucc)| := by
        rw [show (f (P.pts i.succ) + g (P.pts i.succ)) -
            (f (P.pts i.castSucc) + g (P.pts i.castSucc)) =
            (f (P.pts i.succ) - f (P.pts i.castSucc)) +
              (g (P.pts i.succ) - g (P.pts i.castSucc)) by ring]
        exact abs_add_le _ _
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hr.le).trans
        (add_rpow_le_two_rpow_mul hr (abs_nonneg _) (abs_nonneg _))
    _ = (2 : ℝ) ^ r * (partitionPVariation r f P + partitionPVariation r g P) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        partitionPVariation_def, partitionPVariation_def]
    _ ≤ (2 : ℝ) ^ r * ((ePVariationOn r f (Icc a b)).toReal +
          (ePVariationOn r g (Icc a b)).toReal) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) r)
      exact add_le_add (partitionPVariation_le_of_hasFinitePVariationOn hr.le hf P)
        (partitionPVariation_le_of_hasFinitePVariationOn hr.le hg P)

/-- Scalar-multiplication closure of finite $r$-variation on `[a, b]` for every `0 < r`. -/
theorem hasFinitePVariationOn_smul {r : ℝ} (hr : 0 < r) (c : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) :
    HasFinitePVariationOn r (fun x ↦ c * f x) (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact hasFinitePVariationOn_Icc_of_le hr _ hba
  refine (hasFinitePVariationOn_Icc_iff_bddAbove hr _ hab).mpr ?_
  refine ⟨|c| ^ r * (ePVariationOn r f (Icc a b)).toReal, ?_⟩
  rintro _ ⟨P, rfl⟩
  rw [partitionPVariation_def]
  have hterm : ∀ i : Fin (P.n + 1),
      |c * f (P.pts i.succ) - c * f (P.pts i.castSucc)| ^ r =
        |c| ^ r * |f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r := by
    intro i
    rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp only [hterm, ← Finset.mul_sum, ← partitionPVariation_def]
  exact mul_le_mul_of_nonneg_left
    (partitionPVariation_le_of_hasFinitePVariationOn hr.le hf P)
    (Real.rpow_nonneg (abs_nonneg _) r)

/-- Negation closure of finite $r$-variation on `[a, b]` for every `0 < r`. -/
theorem hasFinitePVariationOn_neg {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) :
    HasFinitePVariationOn r (fun x ↦ -f x) (Icc a b) := by
  simpa only [neg_one_mul] using hasFinitePVariationOn_smul hr (-1) hf

/-- Difference closure of finite $r$-variation on `[a, b]` for every `0 < r`. -/
theorem hasFinitePVariationOn_sub {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hg : HasFinitePVariationOn r g (Icc a b)) :
    HasFinitePVariationOn r (fun x ↦ f x - g x) (Icc a b) := by
  simpa only [sub_eq_add_neg] using
    hasFinitePVariationOn_add hr hf (hasFinitePVariationOn_neg hr hg)

/-- Pointwise multiplication closure of finite $r$-variation on `[a, b]` for every `0 < r`
(extending `Prp inc` from `(0, 1]` to all `0 < r`). -/
theorem hasFinitePVariationOn_mul {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hg : HasFinitePVariationOn r g (Icc a b)) :
    HasFinitePVariationOn r (fun x ↦ f x * g x) (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact hasFinitePVariationOn_Icc_of_le hr _ hba
  obtain ⟨Kf, hKf0, hKf⟩ := exists_abs_le_of_hasFinitePVariationOn_Icc hr hab.le hf
  obtain ⟨Kg, hKg0, hKg⟩ := exists_abs_le_of_hasFinitePVariationOn_Icc hr hab.le hg
  set K : ℝ := max Kf Kg
  have hK0 : 0 ≤ K := le_max_of_le_left hKf0
  refine (hasFinitePVariationOn_Icc_iff_bddAbove hr _ hab).mpr ?_
  refine ⟨(2 * K) ^ r * ((ePVariationOn r f (Icc a b)).toReal +
    (ePVariationOn r g (Icc a b)).toReal), ?_⟩
  rintro _ ⟨P, rfl⟩
  rw [partitionPVariation_def]
  calc
    ∑ i : Fin (P.n + 1), |f (P.pts i.succ) * g (P.pts i.succ) -
        f (P.pts i.castSucc) * g (P.pts i.castSucc)| ^ r ≤
        ∑ i : Fin (P.n + 1),
          ((2 * K) ^ r * (|f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r +
            |g (P.pts i.succ) - g (P.pts i.castSucc)| ^ r)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hfs : |f (P.pts i.succ)| ≤ K := (hKf _ (P.pts_mem_Icc i.succ)).trans (le_max_left _ _)
      have hgc : |g (P.pts i.castSucc)| ≤ K :=
        (hKg _ (P.pts_mem_Icc i.castSucc)).trans (le_max_right _ _)
      have hprod :
          |f (P.pts i.succ) * g (P.pts i.succ) -
              f (P.pts i.castSucc) * g (P.pts i.castSucc)| ≤
            K * (|f (P.pts i.succ) - f (P.pts i.castSucc)| +
              |g (P.pts i.succ) - g (P.pts i.castSucc)|) := by
        calc
          |f (P.pts i.succ) * g (P.pts i.succ) -
              f (P.pts i.castSucc) * g (P.pts i.castSucc)| =
              |f (P.pts i.succ) * (g (P.pts i.succ) - g (P.pts i.castSucc)) +
                (f (P.pts i.succ) - f (P.pts i.castSucc)) * g (P.pts i.castSucc)| := by ring_nf
          _ ≤ |f (P.pts i.succ) * (g (P.pts i.succ) - g (P.pts i.castSucc))| +
                |(f (P.pts i.succ) - f (P.pts i.castSucc)) * g (P.pts i.castSucc)| :=
              abs_add_le _ _
          _ = |f (P.pts i.succ)| * |g (P.pts i.succ) - g (P.pts i.castSucc)| +
                |f (P.pts i.succ) - f (P.pts i.castSucc)| * |g (P.pts i.castSucc)| := by
              rw [abs_mul, abs_mul]
          _ ≤ K * |g (P.pts i.succ) - g (P.pts i.castSucc)| +
                |f (P.pts i.succ) - f (P.pts i.castSucc)| * K :=
              add_le_add (mul_le_mul_of_nonneg_right hfs (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hgc (abs_nonneg _))
          _ = K * (|f (P.pts i.succ) - f (P.pts i.castSucc)| +
                |g (P.pts i.succ) - g (P.pts i.castSucc)|) := by ring
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hprod hr.le
      rw [Real.mul_rpow hK0 (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hpow
      calc
        |f (P.pts i.succ) * g (P.pts i.succ) -
            f (P.pts i.castSucc) * g (P.pts i.castSucc)| ^ r ≤
            K ^ r * (|f (P.pts i.succ) - f (P.pts i.castSucc)| +
              |g (P.pts i.succ) - g (P.pts i.castSucc)|) ^ r := hpow
        _ ≤ K ^ r * ((2 : ℝ) ^ r * (|f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r +
              |g (P.pts i.succ) - g (P.pts i.castSucc)| ^ r)) :=
            mul_le_mul_of_nonneg_left
              (add_rpow_le_two_rpow_mul hr (abs_nonneg _) (abs_nonneg _))
              (Real.rpow_nonneg hK0 r)
        _ = (2 * K) ^ r * (|f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r +
              |g (P.pts i.succ) - g (P.pts i.castSucc)| ^ r) := by
            rw [Real.mul_rpow (by norm_num) hK0]
            ring
    _ = (2 * K) ^ r * (partitionPVariation r f P + partitionPVariation r g P) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        partitionPVariation_def, partitionPVariation_def]
    _ ≤ (2 * K) ^ r * ((ePVariationOn r f (Icc a b)).toReal +
          (ePVariationOn r g (Icc a b)).toReal) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) r)
      exact add_le_add (partitionPVariation_le_of_hasFinitePVariationOn hr.le hf P)
        (partitionPVariation_le_of_hasFinitePVariationOn hr.le hg P)

/-- `Prp inc`: if `r₁, r₂ ∈ (0, 1]` and `f`, `g` have finite $r_1$- and $r_2$-variation on
`[a, b]`, then `f * g` has finite `max r₁ r₂`-variation on `[a, b]`. -/
theorem prp_inc {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr₁_le : r₁ ≤ 1) (hr₂ : 0 < r₂) (_hr₂_le : r₂ ≤ 1)
    {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r₁ f (Icc a b)) (hg : HasFinitePVariationOn r₂ g (Icc a b)) :
    HasFinitePVariationOn (max r₁ r₂) (fun x ↦ f x * g x) (Icc a b) := by
  have hf' := (thm_last_bound hr₁ (le_max_left r₁ r₂) hf).1
  have hg' := (thm_last_bound hr₂ (le_max_right r₁ r₂) hg).1
  exact hasFinitePVariationOn_mul (lt_max_of_lt_left hr₁) hf' hg'

/-- Erratum 2 counterexample: the zero-extended reciprocal `h(x) = 1 / x` for `x ≠ 0` (`h(0) = 0`)
is unbounded on `[0, 1]` and hence fails to have finite $r$-variation on `[0, 1]` for every
`0 < r`. -/
theorem not_hasFinitePVariationOn_inv_zero {r : ℝ} (hr : 0 < r) :
    ¬ HasFinitePVariationOn r (fun x : ℝ ↦ if x = 0 then 0 else 1 / x) (Icc (0 : ℝ) 1) := by
  intro hfin
  obtain ⟨K, hK0, hK⟩ := exists_abs_le_of_hasFinitePVariationOn_Icc hr zero_le_one hfin
  set C : ℝ := K + 2
  have hC_pos : 0 < C := by linarith
  set x : ℝ := 1 / C
  have hx_pos : 0 < x := by positivity
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_le : x ≤ 1 := (div_le_one hC_pos).mpr (by linarith)
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx_pos.le, hx_le⟩
  have hval : (if x = 0 then (0 : ℝ) else 1 / x) = C := by
    rw [ite_eq_right_iff.mpr (fun h ↦ (hx_ne h).elim)]
    simp [x]
  have hle := hK x hx_mem
  rw [hval, abs_of_pos hC_pos] at hle
  linarith

/-! ### Proper inclusions of variation classes (`Thm BV`) -/

/-- The oscillating function `x * cos (π / x)` for `x ≠ 0` and `0` at `x = 0`, used in `Thm BV`
to separate `BV([0, 1])` from `⋂ r > 1, BV_r([0, 1])`. -/
noncomputable def xCosInvPi (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.cos (Real.pi / x)

@[simp]
theorem xCosInvPi_zero : xCosInvPi 0 = 0 := by
  dsimp only [xCosInvPi]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

theorem xCosInvPi_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    xCosInvPi x = x * Real.cos (Real.pi / x) := by
  dsimp only [xCosInvPi]
  exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim

theorem abs_xCosInvPi_le (x : ℝ) : |xCosInvPi x| ≤ |x| := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [xCosInvPi_of_ne_zero hx, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one _)

private lemma xCosInvPi_one_div_nat {k : ℕ} (hk : 1 ≤ k) :
    xCosInvPi (1 / (k : ℝ)) = (-1 : ℝ) ^ k / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [xCosInvPi_of_ne_zero (one_div_ne_zero hk_pos.ne'), one_div, div_inv_eq_mul,
    mul_comm Real.pi (k : ℝ), Real.cos_nat_mul_pi]
  ring

/-- `xCosInvPi` does not have finite $1$-variation on `[0, 1]`. -/
theorem not_hasFinitePVariationOn_one_xCosInvPi :
    ¬ HasFinitePVariationOn 1 xCosInvPi (Icc (0 : ℝ) 1) := by
  intro hfin
  obtain ⟨M, hM⟩ :=
    (hasFinitePVariationOn_Icc_iff_bddAbove zero_lt_one xCosInvPi zero_lt_one).mp hfin
  have hnot : ¬ Summable (fun k : ℕ ↦ ((k : ℝ) ^ (1 : ℝ))⁻¹) := by
    rw [Real.summable_nat_rpow_inv]
    exact lt_irrefl (1 : ℝ)
  have hnonneg : ∀ k : ℕ, (0 : ℝ) ≤ ((k : ℝ) ^ (1 : ℝ))⁻¹ :=
    fun k ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k : ℝ) ^ (1 : ℝ))⁻¹) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hnot
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (max M 0 + 4))
  set N : ℕ := max N₀ 3
  let pts : Fin (N + 2) → ℝ := fun i ↦
    if i.val = 0 then 0 else if i.val = N + 1 then 1 else 1 / ((N + 2 - i.val : ℕ) : ℝ)
  have hpts_mono : StrictMono pts := by
    intro i j hij
    have hj_le : j.val ≤ N + 1 := Nat.lt_succ_iff.mp j.isLt
    have hij_val : i.val < j.val := hij
    have hj0 : j.val ≠ 0 := by omega
    have hiN : i.val ≠ N + 1 := by omega
    dsimp only [pts]
    simp only [hj0, hiN, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      by_cases hjN : j.val = N + 1
      · simp only [hjN, ↓reduceIte]; exact zero_lt_one
      · simp only [hjN, ↓reduceIte]
        have hpos : (0 : ℝ) < ((N + 2 - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < N + 2 - j.val)
        exact div_pos zero_lt_one hpos
    · simp only [hi0, ↓reduceIte]
      by_cases hjN : j.val = N + 1
      · simp only [hjN, ↓reduceIte]
        have hpos : (0 : ℝ) < ((N + 2 - i.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < N + 2 - i.val)
        have hgt : (1 : ℝ) < ((N + 2 - i.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 < N + 2 - i.val)
        exact (div_lt_one hpos).mpr hgt
      · simp only [hjN, ↓reduceIte]
        have hpos : (0 : ℝ) < ((N + 2 - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < N + 2 - j.val)
        have hlt : ((N + 2 - j.val : ℕ) : ℝ) < ((N + 2 - i.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N + 2 - j.val < N + 2 - i.val)
        exact one_div_lt_one_div_of_lt hpos hlt
  let P : Partition 0 1 := {
    n := N
    pts := pts
    strictMono := hpts_mono
    fst_eq := by simp [pts]
    last_eq := by simp [pts]
  }
  have hP_ge : ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (k : ℝ)) ≤ partitionPVariation 1 xCosInvPi P := by
    rw [partitionPVariation_def, Finset.sum_fin_eq_sum_range]
    have hreindex :
        ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (k : ℝ)) ≤
          ∑ m ∈ Finset.Ico 1 N,
            if hm : m < N + 1 then
              |xCosInvPi (P.pts (⟨m, hm⟩ : Fin (N + 1)).succ) -
                xCosInvPi (P.pts (⟨m, hm⟩ : Fin (N + 1)).castSucc)| ^ (1 : ℝ)
            else 0 := by
      have heq_sum :
          ∑ k ∈ Finset.Ico 2 (N + 1),
            |(-1 : ℝ) ^ k / (k : ℝ) - (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| =
            ∑ m ∈ Finset.Ico 1 N,
              if hm : m < N + 1 then
                |xCosInvPi (P.pts (⟨m, hm⟩ : Fin (N + 1)).succ) -
                  xCosInvPi (P.pts (⟨m, hm⟩ : Fin (N + 1)).castSucc)| ^ (1 : ℝ)
              else 0 := by
        refine Finset.sum_bij (fun k _ ↦ N + 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro m hm; rw [Finset.mem_Ico] at hm
          exact ⟨N + 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          set m : ℕ := N + 1 - k
          have hm_lt : m < N + 1 := by omega
          have hm0 : m ≠ 0 := by omega
          have hmN : m ≠ N + 1 := by omega
          have hm1_N : m + 1 ≠ N + 1 := by omega
          have hmsub : N + 2 - m = k + 1 := by omega
          have hmsucc : N + 2 - (m + 1) = k := by omega
          have hpts_cs : P.pts (⟨m, hm_lt⟩ : Fin (N + 1)).castSucc =
              1 / ((k + 1 : ℕ) : ℝ) := by
            dsimp [P, pts]
            simp only [hm0, hmN, ↓reduceIte, hmsub]
          have hpts_su : P.pts (⟨m, hm_lt⟩ : Fin (N + 1)).succ = 1 / (k : ℝ) := by
            dsimp [P, pts]
            simp only [hm1_N, ↓reduceIte, hmsucc]
          simp only [hm_lt, ↓reduceDIte, Real.rpow_one]
          rw [hpts_cs, hpts_su, xCosInvPi_one_div_nat (by omega),
            xCosInvPi_one_div_nat (by omega)]
      rw [← heq_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hpow_succ : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
      have hnum_eq :
          (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) + (k : ℝ) * (-1 : ℝ) ^ k =
            (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) := by
        push_cast; ring
      rw [hpow_succ, neg_div, sub_neg_eq_add, div_add_div _ _ hk_pos.ne' hk1_pos.ne', hnum_eq,
        abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (mul_pos hk_pos hk1_pos), abs_of_pos (by positivity),
        div_le_div_iff₀ hk_pos (mul_pos hk_pos hk1_pos)]
      push_cast
      nlinarith
    refine hreindex.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ by
      split_ifs
      · exact Real.rpow_nonneg (abs_nonneg _) _
      · exact le_rfl)
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_range]
    change m < N + 1
    omega
  have hrange_split :
      ∑ k ∈ Finset.range N₀, ((k : ℝ) ^ (1 : ℝ))⁻¹ ≤
        1 + ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (k : ℝ)) := by
    have hsub_ico : Finset.range N₀ ⊆ insert 0 (insert 1 (Finset.Ico 2 (N + 1))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Finset.mem_insert_self 0 _
      · rcases eq_or_ne k 1 with rfl | hk1
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have h0val : ((0 : ℕ) : ℝ) ^ (1 : ℝ) = 0 := by simp
    have h1val : ((1 : ℕ) : ℝ) ^ (1 : ℝ) = 1 := by simp
    calc
      ∑ k ∈ Finset.range N₀, ((k : ℝ) ^ (1 : ℝ))⁻¹ ≤
          ∑ k ∈ insert 0 (insert 1 (Finset.Ico 2 (N + 1))), ((k : ℝ) ^ (1 : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ico
          (fun k _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))
      _ = 1 + ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (k : ℝ)) := by
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), h0val, h1val,
          inv_zero, inv_one, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.rpow_one, one_div]
  have hle : partitionPVariation 1 xCosInvPi P ≤ M := hM ⟨P, rfl⟩
  linarith [hN₀ N₀ le_rfl, le_max_left M 0]

private lemma xCosInvPi_lip_on_inv_Icc {k : ℕ} (hk : 1 ≤ k) :
    ∀ u ∈ Icc (1 / ((k + 1 : ℕ) : ℝ)) (1 / (k : ℝ)),
      ∀ v ∈ Icc (1 / ((k + 1 : ℕ) : ℝ)) (1 / (k : ℝ)),
        |xCosInvPi v - xCosInvPi u| ≤ (2 * Real.pi + 1) * (k : ℝ) * |v - u| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hlow_pos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := one_div_pos.mpr hk1_pos
  let f₀ : ℝ → ℝ := fun t ↦ t * Real.cos (Real.pi / t)
  let f' : ℝ → ℝ := fun t ↦
    1 * Real.cos (Real.pi / t) + t * (-Real.sin (Real.pi / t) * (Real.pi * (-(t ^ 2)⁻¹)))
  have hderiv : ∀ x ∈ Icc (1 / ((k + 1 : ℕ) : ℝ)) (1 / (k : ℝ)),
      HasDerivWithinAt f₀ (f' x) (Icc (1 / ((k + 1 : ℕ) : ℝ)) (1 / (k : ℝ))) x := by
    intro x hx
    have hx_ne : x ≠ 0 := (hlow_pos.trans_le hx.1).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id' x
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi / t) (Real.pi * (-(x ^ 2)⁻¹)) x := by
      convert ((hasDerivAt_id' x).inv hx_ne).const_mul Real.pi using 1
      · ext t; simp [div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi / t))
        (-Real.sin (Real.pi / x) * (Real.pi * (-(x ^ 2)⁻¹))) x :=
      HasDerivAt.cos h2
    exact (h1.mul h3).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc (1 / ((k + 1 : ℕ) : ℝ)) (1 / (k : ℝ)),
      ‖f' x‖ ≤ (2 * Real.pi + 1) * (k : ℝ) := by
    intro x hx
    rw [Real.norm_eq_abs]
    have hx_pos : 0 < x := hlow_pos.trans_le hx.1
    have hx_inv_le : 1 / x ≤ 2 * (k : ℝ) := by
      calc
        1 / x ≤ 1 / (1 / ((k + 1 : ℕ) : ℝ)) := one_div_le_one_div_of_le hlow_pos hx.1
        _ = ((k + 1 : ℕ) : ℝ) := one_div_one_div _
        _ ≤ 2 * (k : ℝ) := by
          push_cast
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
    have hterm2 : |x * (-Real.sin (Real.pi / x) * (Real.pi * (-(x ^ 2)⁻¹)))| ≤
        Real.pi * (2 * (k : ℝ)) := by
      have heq : x * (-Real.sin (Real.pi / x) * (Real.pi * (-(x ^ 2)⁻¹))) =
          Real.sin (Real.pi / x) * (Real.pi * (1 / x)) := by
        field_simp [hx_pos.ne']
      rw [heq, abs_mul, abs_of_nonneg (mul_nonneg Real.pi_pos.le (one_div_nonneg.mpr hx_pos.le))]
      calc
        |Real.sin (Real.pi / x)| * (Real.pi * (1 / x)) ≤ 1 * (Real.pi * (1 / x)) :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _)
            (mul_nonneg Real.pi_pos.le (one_div_nonneg.mpr hx_pos.le))
        _ = Real.pi * (1 / x) := one_mul _
        _ ≤ Real.pi * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hx_inv_le Real.pi_pos.le
    calc
      |f' x| ≤ |1 * Real.cos (Real.pi / x)| +
          |x * (-Real.sin (Real.pi / x) * (Real.pi * (-(x ^ 2)⁻¹)))| := abs_add_le _ _
      _ ≤ 1 + Real.pi * (2 * (k : ℝ)) := by
          rw [one_mul]
          exact add_le_add (Real.abs_cos_le_one _) hterm2
      _ ≤ (2 * Real.pi + 1) * (k : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
  intro u hu v hv
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) hderiv hbound (convex_Icc _ _) hu hv
  have hu_ne : u ≠ 0 := (hlow_pos.trans_le hu.1).ne'
  have hv_ne : v ≠ 0 := (hlow_pos.trans_le hv.1).ne'
  rw [xCosInvPi_of_ne_zero hv_ne, xCosInvPi_of_ne_zero hu_ne]
  simpa only [Real.norm_eq_abs] using hmvt

private lemma sum_sub_le_of_subset_Icc {a b L R : ℝ} (P : Partition a b) (hLR : L ≤ R)
    (S : Finset (Fin (P.n + 1)))
    (hS : ∀ i ∈ S, L ≤ P.pts i.castSucc ∧ P.pts i.succ ≤ R) :
    ∑ i ∈ S, (P.pts i.succ - P.pts i.castSucc) ≤ R - L := by
  have htele : ∀ m : ℕ, (hm : m ≤ P.n + 1) →
      ∑ i ∈ S.filter (fun i : Fin (P.n + 1) ↦ i.val < m),
        (P.pts i.succ - P.pts i.castSucc) ≤
        min R (max L (P.pts ⟨m, by omega⟩)) - L := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [not_lt_zero, Finset.filter_false, Finset.sum_empty]
        have hle : L ≤ min R (max L (P.pts ⟨0, by omega⟩)) :=
          le_min hLR (le_max_left _ _)
        linarith
    | succ m ih =>
        intro hm
        have hm_lt : m < P.n + 1 := Nat.lt_of_succ_le hm
        let idx : Fin (P.n + 1) := ⟨m, hm_lt⟩
        have hstep_mono : P.pts ⟨m, by omega⟩ ≤ P.pts ⟨m + 1, by omega⟩ :=
          P.pts_castSucc_le_succ idx
        by_cases hidx : idx ∈ S
        · have hfilter :
              S.filter (fun i : Fin (P.n + 1) ↦ i.val < m + 1) =
                insert idx (S.filter (fun i : Fin (P.n + 1) ↦ i.val < m)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hiS, hilt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hilt' | heq
              · exact Or.inr ⟨hiS, hilt'⟩
              · exact Or.inl (Fin.ext heq)
            · rintro (rfl | ⟨hiS, hilt'⟩)
              · exact ⟨hidx, Nat.lt_succ_self m⟩
              · exact ⟨hiS, Nat.lt_succ_of_lt hilt'⟩
          have hnot_mem : idx ∉ S.filter (fun i : Fin (P.n + 1) ↦ i.val < m) := by
            simp [idx]
          rw [hfilter, Finset.sum_insert hnot_mem]
          obtain ⟨hL_cs, hR_su⟩ := hS idx hidx
          have hcs_eq : P.pts idx.castSucc = P.pts ⟨m, by omega⟩ := rfl
          have hsu_eq : P.pts idx.succ = P.pts ⟨m + 1, by omega⟩ := rfl
          rw [hcs_eq] at hL_cs
          rw [hsu_eq] at hR_su
          have hm1 : min R (max L (P.pts ⟨m, by omega⟩)) = P.pts ⟨m, by omega⟩ := by
            rw [max_eq_right hL_cs, min_eq_right (hstep_mono.trans hR_su)]
          have hm2 : min R (max L (P.pts ⟨m + 1, by omega⟩)) = P.pts ⟨m + 1, by omega⟩ := by
            rw [max_eq_right (hL_cs.trans hstep_mono), min_eq_right hR_su]
          have hih := ih hm_lt.le
          rw [hm1] at hih
          rw [hm2, hcs_eq, hsu_eq]
          linarith
        · have hfilter :
              S.filter (fun i : Fin (P.n + 1) ↦ i.val < m + 1) =
                S.filter (fun i : Fin (P.n + 1) ↦ i.val < m) := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hiS, hilt⟩
              refine ⟨hiS, ?_⟩
              have hne : i.val ≠ m := fun h ↦ hidx (by convert hiS; exact Fin.ext h.symm)
              omega
            · rintro ⟨hiS, hilt⟩
              exact ⟨hiS, by omega⟩
          rw [hfilter]
          have hmon : min R (max L (P.pts ⟨m, by omega⟩)) ≤
              min R (max L (P.pts ⟨m + 1, by omega⟩)) :=
            min_le_min le_rfl (max_le_max le_rfl hstep_mono)
          linarith [ih hm_lt.le]
  have hall : S.filter (fun i : Fin (P.n + 1) ↦ i.val < P.n + 1) = S := by
    ext i
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact i.isLt
  have htop := htele (P.n + 1) le_rfl
  rw [hall] at htop
  have hmin : min R (max L (P.pts ⟨P.n + 1, by omega⟩)) ≤ R := min_le_left _ _
  linarith

/-- `xCosInvPi` has finite $r$-variation on `[0, 1]` for every `1 < r`. -/
theorem hasFinitePVariationOn_xCosInvPi_of_one_lt {r : ℝ} (hr : 1 < r) :
    HasFinitePVariationOn r xCosInvPi (Icc (0 : ℝ) 1) := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hsumm : Summable (fun k : ℕ ↦ ((k : ℝ) ^ r)⁻¹) := by
    rw [Real.summable_nat_rpow_inv]
    exact hr
  refine (hasFinitePVariationOn_Icc_iff_bddAbove hr_pos xCosInvPi zero_lt_one).mpr ?_
  refine ⟨((4 : ℝ) ^ r + (2 * Real.pi + 1) ^ r) * ∑' k : ℕ, ((k : ℝ) ^ r)⁻¹, ?_⟩
  rintro _ ⟨P, rfl⟩
  rw [partitionPVariation_def]
  let isCross : Fin (P.n + 1) → Prop := fun i ↦
    ∃ k : ℕ, 1 ≤ k ∧ P.pts i.castSucc < 1 / (k : ℝ) ∧ 1 / (k : ℝ) ≤ P.pts i.succ
  let Icross : Finset (Fin (P.n + 1)) := Finset.univ.filter isCross
  let Iwithin : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun i ↦ ¬ isCross i)
  have hsplit :
      ∑ i : Fin (P.n + 1), |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r =
        (∑ i ∈ Icross, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r) +
          ∑ i ∈ Iwithin, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ isCross _).symm
  have hcross_bound :
      ∑ i ∈ Icross, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r ≤
        (4 : ℝ) ^ r * ∑' k : ℕ, ((k : ℝ) ^ r)⁻¹ := by
    let kCross : Fin (P.n + 1) → ℕ := fun i ↦
      if hi : isCross i then Nat.find hi else 0
    have hkCross_spec : ∀ i ∈ Icross,
        1 ≤ kCross i ∧ P.pts i.castSucc < 1 / (kCross i : ℝ) ∧
          1 / (kCross i : ℝ) ≤ P.pts i.succ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      simp only [kCross, hi.2, ↓reduceDIte]
      exact Nat.find_spec hi.2
    have hkCross_inj : Set.InjOn kCross Icross := by
      intro i hi j hj heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hle : P.pts i.succ ≤ P.pts j.castSucc :=
          P.pts_monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij))
        have h1 := (hkCross_spec i hi).2.2
        have h2 := (hkCross_spec j hj).2.1
        rw [heq] at h1
        linarith
      · have hle : P.pts j.succ ≤ P.pts i.castSucc :=
          P.pts_monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hji))
        have h1 := (hkCross_spec j hj).2.2
        have h2 := (hkCross_spec i hi).2.1
        rw [heq] at h2
        linarith
    have hterm_cross : ∀ i ∈ Icross,
        |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r ≤
          (4 : ℝ) ^ r * ((kCross i : ℝ) ^ r)⁻¹ := by
      intro i hi
      obtain ⟨hk1, hlt_cs, hle_su⟩ := hkCross_spec i hi
      have hk_pos : (0 : ℝ) < (kCross i : ℝ) := by exact_mod_cast hk1
      have hcs_nn : 0 ≤ P.pts i.castSucc := (P.pts_mem_Icc i.castSucc).1
      have hsu_le1 : P.pts i.succ ≤ 1 := (P.pts_mem_Icc i.succ).2
      have hsu_bound : P.pts i.succ ≤ 2 / (kCross i : ℝ) := by
        rcases eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
        · rw [← hk_eq1, Nat.cast_one, div_one]
          linarith
        · have hk_sub1 : 1 ≤ kCross i - 1 := by omega
          have hk_sub_lt : kCross i - 1 < kCross i := by omega
          have hmin : ¬ (1 ≤ kCross i - 1 ∧
              P.pts i.castSucc < 1 / ((kCross i - 1 : ℕ) : ℝ) ∧
              1 / ((kCross i - 1 : ℕ) : ℝ) ≤ P.pts i.succ) := by
            rw [Finset.mem_filter] at hi
            have hk_eq : kCross i = Nat.find hi.2 := by
              dsimp only [kCross]
              split_ifs with h
              · rfl
              · exact (h hi.2).elim
            have hk_sub_lt' : kCross i - 1 < Nat.find hi.2 := hk_eq ▸ hk_sub_lt
            exact Nat.find_min hi.2 hk_sub_lt'
          have hsub_pos : (0 : ℝ) < ((kCross i - 1 : ℕ) : ℝ) := by exact_mod_cast hk_sub1
          have hdiv_lt : 1 / (kCross i : ℝ) < 1 / ((kCross i - 1 : ℕ) : ℝ) :=
            one_div_lt_one_div_of_lt hsub_pos (by exact_mod_cast hk_sub_lt)
          have hsu_lt : P.pts i.succ < 1 / ((kCross i - 1 : ℕ) : ℝ) := by
            by_contra hnot
            exact hmin ⟨hk_sub1, hlt_cs.trans hdiv_lt, not_lt.mp hnot⟩
          have hk_le2 : (kCross i : ℝ) ≤ 2 * ((kCross i - 1 : ℕ) : ℝ) := by
            have : kCross i ≤ 2 * (kCross i - 1) := by omega
            exact_mod_cast this
          have hdiv_le2 : 1 / ((kCross i - 1 : ℕ) : ℝ) ≤ 2 / (kCross i : ℝ) := by
            rw [div_le_div_iff₀ hsub_pos hk_pos]
            linarith
          exact (hsu_lt.trans_le hdiv_le2).le
      have habs_le :
          |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ≤
            4 / (kCross i : ℝ) := by
        calc
          |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ≤
              |xCosInvPi (P.pts i.succ)| + |xCosInvPi (P.pts i.castSucc)| := abs_sub _ _
          _ ≤ |P.pts i.succ| + |P.pts i.castSucc| :=
              add_le_add (abs_xCosInvPi_le _) (abs_xCosInvPi_le _)
          _ = P.pts i.succ + P.pts i.castSucc := by
              rw [abs_of_nonneg (hcs_nn.trans (P.pts_castSucc_le_succ i)), abs_of_nonneg hcs_nn]
          _ ≤ 2 / (kCross i : ℝ) + 2 / (kCross i : ℝ) :=
              add_le_add hsu_bound (hlt_cs.le.trans (by
                rw [div_le_div_iff₀ hk_pos hk_pos]; linarith))
          _ = 4 / (kCross i : ℝ) := by ring
      have hpow := Real.rpow_le_rpow (abs_nonneg _) habs_le hr_pos.le
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hk_pos.le),
        Real.inv_rpow hk_pos.le] at hpow
      exact hpow
    calc
      ∑ i ∈ Icross, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r ≤
          ∑ i ∈ Icross, (4 : ℝ) ^ r * ((kCross i : ℝ) ^ r)⁻¹ :=
        Finset.sum_le_sum hterm_cross
      _ = (4 : ℝ) ^ r * ∑ i ∈ Icross, ((kCross i : ℝ) ^ r)⁻¹ := by rw [← Finset.mul_sum]
      _ = (4 : ℝ) ^ r * ∑ k ∈ Icross.image kCross, ((k : ℝ) ^ r)⁻¹ := by
          rw [Finset.sum_image hkCross_inj]
      _ ≤ (4 : ℝ) ^ r * ∑' k : ℕ, ((k : ℝ) ^ r)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) r)
          exact hsumm.sum_le_tsum _
            (fun k _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) r))
  have hwithin_bound :
      ∑ i ∈ Iwithin, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r ≤
        (2 * Real.pi + 1) ^ r * ∑' k : ℕ, ((k : ℝ) ^ r)⁻¹ := by
    let kWithin : Fin (P.n + 1) → ℕ := fun i ↦ Nat.floor (1 / P.pts i.succ)
    have hkWithin_spec : ∀ i ∈ Iwithin,
        1 ≤ kWithin i ∧
          P.pts i.castSucc ∈ Icc (1 / ((kWithin i + 1 : ℕ) : ℝ)) (1 / (kWithin i : ℝ)) ∧
          P.pts i.succ ∈ Icc (1 / ((kWithin i + 1 : ℕ) : ℝ)) (1 / (kWithin i : ℝ)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hsu_pos : 0 < P.pts i.succ :=
        (P.pts_mem_Icc i.castSucc).1.trans_lt (P.pts_castSucc_lt_succ i)
      have hsu_le1 : P.pts i.succ ≤ 1 := (P.pts_mem_Icc i.succ).2
      have hinv_ge1 : ((1 : ℕ) : ℝ) ≤ 1 / P.pts i.succ := by
        rw [Nat.cast_one]
        exact (one_le_div hsu_pos).mpr hsu_le1
      have hk1 : 1 ≤ kWithin i := Nat.le_floor hinv_ge1
      have hk_pos : (0 : ℝ) < (kWithin i : ℝ) := by exact_mod_cast hk1
      have hk_le_inv : (kWithin i : ℝ) ≤ 1 / P.pts i.succ := Nat.floor_le (by positivity)
      have hinv_lt_k1 : 1 / P.pts i.succ < ((kWithin i + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hsu_le_k : P.pts i.succ ≤ 1 / (kWithin i : ℝ) := by
        rw [le_div_iff₀ hk_pos, mul_comm]
        exact (le_div_iff₀ hsu_pos).mp hk_le_inv
      have hk1_lt_su : 1 / ((kWithin i + 1 : ℕ) : ℝ) < P.pts i.succ := by
        rw [div_lt_iff₀ (by exact_mod_cast Nat.succ_pos (kWithin i)), mul_comm]
        exact (div_lt_iff₀ hsu_pos).mp hinv_lt_k1
      have hk1_le_cs : 1 / ((kWithin i + 1 : ℕ) : ℝ) ≤ P.pts i.castSucc := by
        by_contra hnot
        exact hi.2 ⟨kWithin i + 1, Nat.succ_pos _, not_le.mp hnot, hk1_lt_su.le⟩
      exact ⟨hk1, ⟨hk1_le_cs, (P.pts_castSucc_le_succ i).trans hsu_le_k⟩,
        ⟨hk1_lt_su.le, hsu_le_k⟩⟩
    let fiber : ℕ → Finset (Fin (P.n + 1)) := fun k ↦ Iwithin.filter (fun i ↦ kWithin i = k)
    have hfiber_sum :
        ∑ i ∈ Iwithin, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r =
          ∑ k ∈ Iwithin.image kWithin,
            ∑ i ∈ fiber k, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := kWithin)
        (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
    have hfiber_bound : ∀ k ∈ Iwithin.image kWithin,
        ∑ i ∈ fiber k, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r ≤
          (2 * Real.pi + 1) ^ r * ((k : ℝ) ^ r)⁻¹ := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨i₀, hi₀, rfl⟩ := hk
      set k := kWithin i₀
      have hk1 : 1 ≤ k := (hkWithin_spec i₀ hi₀).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hLR : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le hk_pos (by exact_mod_cast Nat.le_succ k)
      have hsub_Icc : ∀ i ∈ fiber k,
          1 / ((k + 1 : ℕ) : ℝ) ≤ P.pts i.castSucc ∧ P.pts i.succ ≤ 1 / (k : ℝ) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have hs := hkWithin_spec i hi.1
        rw [hi.2] at hs
        exact ⟨hs.2.1.1, hs.2.2.2⟩
      have hlen_sum :
          ∑ i ∈ fiber k, (P.pts i.succ - P.pts i.castSucc) ≤ 1 / (k : ℝ) ^ 2 := by
        have hdiff_le : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne', one_mul, mul_one,
            div_le_div_iff₀ (mul_pos hk_pos hk1_pos) (sq_pos_of_pos hk_pos)]
          push_cast
          nlinarith
        exact (sum_sub_le_of_subset_Icc P hLR (fiber k) hsub_Icc).trans hdiff_le
      calc
        ∑ i ∈ fiber k, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r ≤
            ∑ i ∈ fiber k,
              ((2 * Real.pi + 1) * (k : ℝ) * (P.pts i.succ - P.pts i.castSucc)) ^ r := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          have hs := hkWithin_spec i hi.1
          rw [hi.2] at hs
          have hlip := xCosInvPi_lip_on_inv_Icc hk1 _ hs.2.1 _ hs.2.2
          rw [abs_of_nonneg (sub_nonneg.mpr (P.pts_castSucc_le_succ i))] at hlip
          exact Real.rpow_le_rpow (abs_nonneg _) hlip hr_pos.le
        _ = ((2 * Real.pi + 1) * (k : ℝ)) ^ r *
              ∑ i ∈ fiber k, (P.pts i.succ - P.pts i.castSucc) ^ r := by
          have hfactor : ∀ i ∈ fiber k,
              ((2 * Real.pi + 1) * (k : ℝ) * (P.pts i.succ - P.pts i.castSucc)) ^ r =
                ((2 * Real.pi + 1) * (k : ℝ)) ^ r * (P.pts i.succ - P.pts i.castSucc) ^ r := by
            intro i _
            exact Real.mul_rpow (by positivity) (sub_nonneg.mpr (P.pts_castSucc_le_succ i))
          rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
        _ ≤ ((2 * Real.pi + 1) * (k : ℝ)) ^ r *
              (∑ i ∈ fiber k, (P.pts i.succ - P.pts i.castSucc)) ^ r := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_rpow_le_rpow_sum_of_one_le (fiber k) hr.le
            (fun i _ ↦ sub_nonneg.mpr (P.pts_castSucc_le_succ i))
        _ ≤ ((2 * Real.pi + 1) * (k : ℝ)) ^ r * (1 / (k : ℝ) ^ 2) ^ r := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (P.pts_castSucc_le_succ i))
            hlen_sum hr_pos.le
        _ = (2 * Real.pi + 1) ^ r * ((k : ℝ) ^ r)⁻¹ := by
          rw [Real.mul_rpow (by positivity) hk_pos.le,
            one_div, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (k : ℝ) 2,
            ← Real.rpow_mul hk_pos.le]
          have hkr_ne : (k : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hk_pos r).ne'
          have h2r : (k : ℝ) ^ ((2 : ℕ) * r) = (k : ℝ) ^ r * (k : ℝ) ^ r := by
            rw [Nat.cast_ofNat, show (2 : ℝ) * r = r + r by ring, Real.rpow_add hk_pos]
          rw [h2r]
          field_simp [hkr_ne]
    calc
      ∑ i ∈ Iwithin, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r =
          ∑ k ∈ Iwithin.image kWithin,
            ∑ i ∈ fiber k, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r :=
        hfiber_sum
      _ ≤ ∑ k ∈ Iwithin.image kWithin, (2 * Real.pi + 1) ^ r * ((k : ℝ) ^ r)⁻¹ :=
        Finset.sum_le_sum hfiber_bound
      _ = (2 * Real.pi + 1) ^ r * ∑ k ∈ Iwithin.image kWithin, ((k : ℝ) ^ r)⁻¹ := by
        rw [← Finset.mul_sum]
      _ ≤ (2 * Real.pi + 1) ^ r * ∑' k : ℕ, ((k : ℝ) ^ r)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsumm.sum_le_tsum _
          (fun k _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) r))
  calc
    ∑ i : Fin (P.n + 1), |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r =
        (∑ i ∈ Icross, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r) +
          ∑ i ∈ Iwithin, |xCosInvPi (P.pts i.succ) - xCosInvPi (P.pts i.castSucc)| ^ r := hsplit
    _ ≤ (4 : ℝ) ^ r * ∑' k : ℕ, ((k : ℝ) ^ r)⁻¹ +
          (2 * Real.pi + 1) ^ r * ∑' k : ℕ, ((k : ℝ) ^ r)⁻¹ :=
        add_le_add hcross_bound hwithin_bound
    _ = ((4 : ℝ) ^ r + (2 * Real.pi + 1) ^ r) * ∑' k : ℕ, ((k : ℝ) ^ r)⁻¹ := by ring

/-- `Thm BV` (inclusions): on `[a, b]`,
`⋃ r ∈ (0, 1), BV_r([a, b]) ⊆ BV([a, b]) ⊆ ⋂ r > 1, BV_r([a, b])`. -/
theorem thm_bv_inclusions (a b : ℝ) :
    (⋃ r ∈ Ioo (0 : ℝ) 1, { f : ℝ → ℝ | HasFinitePVariationOn r f (Icc a b) }) ⊆
        { f : ℝ → ℝ | HasFinitePVariationOn 1 f (Icc a b) } ∧
      { f : ℝ → ℝ | HasFinitePVariationOn 1 f (Icc a b) } ⊆
        (⋂ r > (1 : ℝ), { f : ℝ → ℝ | HasFinitePVariationOn r f (Icc a b) }) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [mem_iUnion] at hf
    obtain ⟨r, hr⟩ := hf
    rw [mem_iUnion] at hr
    obtain ⟨hr_mem, hf_r⟩ := hr
    exact (thm_last_bound hr_mem.1 hr_mem.2.le hf_r).1
  · intro f hf
    rw [mem_iInter]
    intro r
    rw [mem_iInter]
    intro hr
    exact (thm_last_bound zero_lt_one hr.le hf).1

/-- `Thm BV` (strictness of the first inclusion on `[0, 1]`): `id` has finite $1$-variation
on `[0, 1]` yet does not belong to `⋃ r ∈ (0, 1), BV_r([0, 1])`. -/
theorem thm_bv_strict_left :
    id ∈ { f : ℝ → ℝ | HasFinitePVariationOn 1 f (Icc (0 : ℝ) 1) } ∧
      id ∉ (⋃ r ∈ Ioo (0 : ℝ) 1, { f : ℝ → ℝ | HasFinitePVariationOn r f (Icc (0 : ℝ) 1) }) := by
  refine ⟨thm_233_one_iff.mpr ⟨id, fun _ ↦ 0, fun _ _ _ _ h ↦ h, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ ↦ by simp⟩, ?_⟩
  intro hmem
  rw [mem_iUnion] at hmem
  obtain ⟨r, hr⟩ := hmem
  rw [mem_iUnion] at hr
  obtain ⟨hr_mem, hid⟩ := hr
  exact (not_thm_233_converse_lt_one hr_mem.1 hr_mem.2).2 hid

/-- `Thm BV` (strictness of the second inclusion on `[0, 1]`): `xCosInvPi` belongs to
`⋂ r > 1, BV_r([0, 1])` yet fails to have finite $1$-variation on `[0, 1]`. -/
theorem thm_bv_strict_right :
    xCosInvPi ∈ (⋂ r > (1 : ℝ), { f : ℝ → ℝ | HasFinitePVariationOn r f (Icc (0 : ℝ) 1) }) ∧
      xCosInvPi ∉ { f : ℝ → ℝ | HasFinitePVariationOn 1 f (Icc (0 : ℝ) 1) } := by
  refine ⟨?_, not_hasFinitePVariationOn_one_xCosInvPi⟩
  rw [mem_iInter]
  intro r
  rw [mem_iInter]
  intro hr
  exact hasFinitePVariationOn_xCosInvPi_of_one_lt hr

/-- Section 3 ring closure (`⋃ r ∈ (0, 1), BV_r([a, b])`): the zero function lies in
`⋃ r ∈ (0, 1), BV_r([a, b])`. -/
theorem bvUnitOpen_zero_mem (a b : ℝ) :
    (0 : ℝ → ℝ) ∈ (⋃ r ∈ Ioo (0 : ℝ) 1, { f : ℝ → ℝ | HasFinitePVariationOn r f (Icc a b) }) := by
  rw [mem_iUnion]
  refine ⟨1 / 2, ?_⟩
  rw [mem_iUnion]
  exact ⟨⟨by norm_num, by norm_num⟩, hasFinitePVariationOn_const (by norm_num) 0 a b⟩

/-- Section 3 ring closure (`⋃ r ∈ (0, 1), BV_r([a, b])`): the constant function `1` lies in
`⋃ r ∈ (0, 1), BV_r([a, b])`. -/
theorem bvUnitOpen_one_mem (a b : ℝ) :
    (1 : ℝ → ℝ) ∈ (⋃ r ∈ Ioo (0 : ℝ) 1, { f : ℝ → ℝ | HasFinitePVariationOn r f (Icc a b) }) := by
  rw [mem_iUnion]
  refine ⟨1 / 2, ?_⟩
  rw [mem_iUnion]
  exact ⟨⟨by norm_num, by norm_num⟩, hasFinitePVariationOn_const (by norm_num) 1 a b⟩

/-- Section 3 ring closure (`⋃ r ∈ (0, 1), BV_r([a, b])`): closed under addition. -/
theorem bvUnitOpen_add_mem {a b : ℝ} {f g : ℝ → ℝ}
    (hf : f ∈ (⋃ r ∈ Ioo (0 : ℝ) 1, { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }))
    (hg : g ∈ (⋃ r ∈ Ioo (0 : ℝ) 1, { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) })) :
    (fun x ↦ f x + g x) ∈
      (⋃ r ∈ Ioo (0 : ℝ) 1, { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }) := by
  rw [mem_iUnion] at hf hg ⊢
  obtain ⟨r₁, hr₁⟩ := hf
  rw [mem_iUnion] at hr₁
  obtain ⟨hr₁_mem, hf₁⟩ := hr₁
  obtain ⟨r₂, hr₂⟩ := hg
  rw [mem_iUnion] at hr₂
  obtain ⟨hr₂_mem, hg₂⟩ := hr₂
  refine ⟨max r₁ r₂, ?_⟩
  rw [mem_iUnion]
  refine ⟨⟨lt_max_of_lt_left hr₁_mem.1, max_lt hr₁_mem.2 hr₂_mem.2⟩, ?_⟩
  exact hasFinitePVariationOn_add (lt_max_of_lt_left hr₁_mem.1)
    (thm_last_bound hr₁_mem.1 (le_max_left r₁ r₂) hf₁).1
    (thm_last_bound hr₂_mem.1 (le_max_right r₁ r₂) hg₂).1

/-- Section 3 ring closure (`⋃ r ∈ (0, 1), BV_r([a, b])`): closed under negation. -/
theorem bvUnitOpen_neg_mem {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ (⋃ r ∈ Ioo (0 : ℝ) 1, { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) })) :
    (fun x ↦ -f x) ∈
      (⋃ r ∈ Ioo (0 : ℝ) 1, { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }) := by
  rw [mem_iUnion] at hf ⊢
  obtain ⟨r, hr⟩ := hf
  rw [mem_iUnion] at hr
  obtain ⟨hr_mem, hfr⟩ := hr
  refine ⟨r, ?_⟩
  rw [mem_iUnion]
  exact ⟨hr_mem, hasFinitePVariationOn_neg hr_mem.1 hfr⟩

/-- Section 3 ring closure (`⋃ r ∈ (0, 1), BV_r([a, b])`): closed under multiplication. -/
theorem bvUnitOpen_mul_mem {a b : ℝ} {f g : ℝ → ℝ}
    (hf : f ∈ (⋃ r ∈ Ioo (0 : ℝ) 1, { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }))
    (hg : g ∈ (⋃ r ∈ Ioo (0 : ℝ) 1, { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) })) :
    (fun x ↦ f x * g x) ∈
      (⋃ r ∈ Ioo (0 : ℝ) 1, { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }) := by
  rw [mem_iUnion] at hf hg ⊢
  obtain ⟨r₁, hr₁⟩ := hf
  rw [mem_iUnion] at hr₁
  obtain ⟨hr₁_mem, hf₁⟩ := hr₁
  obtain ⟨r₂, hr₂⟩ := hg
  rw [mem_iUnion] at hr₂
  obtain ⟨hr₂_mem, hg₂⟩ := hr₂
  refine ⟨max r₁ r₂, ?_⟩
  rw [mem_iUnion]
  refine ⟨⟨lt_max_of_lt_left hr₁_mem.1, max_lt hr₁_mem.2 hr₂_mem.2⟩, ?_⟩
  exact prp_inc hr₁_mem.1 hr₁_mem.2.le hr₂_mem.1 hr₂_mem.2.le hf₁ hg₂

/-- Section 3 commutative group closure (`⋂ r > 1, BV_r([a, b])`): contains `0`. -/
theorem bvGtOne_zero_mem (a b : ℝ) :
    (0 : ℝ → ℝ) ∈ (⋂ r > (1 : ℝ), { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }) := by
  rw [mem_iInter]
  intro r
  rw [mem_iInter]
  intro hr
  exact hasFinitePVariationOn_const (zero_lt_one.trans hr) 0 a b

/-- Section 3 commutative group closure (`⋂ r > 1, BV_r([a, b])`): closed under addition. -/
theorem bvGtOne_add_mem {a b : ℝ} {f g : ℝ → ℝ}
    (hf : f ∈ (⋂ r > (1 : ℝ), { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }))
    (hg : g ∈ (⋂ r > (1 : ℝ), { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) })) :
    (fun x ↦ f x + g x) ∈
      (⋂ r > (1 : ℝ), { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }) := by
  rw [mem_iInter] at hf hg ⊢
  intro r
  rw [mem_iInter]
  intro hr
  exact hasFinitePVariationOn_add (zero_lt_one.trans hr)
    (mem_iInter.mp (hf r) hr) (mem_iInter.mp (hg r) hr)

/-- Section 3 commutative group closure (`⋂ r > 1, BV_r([a, b])`): closed under negation. -/
theorem bvGtOne_neg_mem {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ (⋂ r > (1 : ℝ), { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) })) :
    (fun x ↦ -f x) ∈
      (⋂ r > (1 : ℝ), { h : ℝ → ℝ | HasFinitePVariationOn r h (Icc a b) }) := by
  rw [mem_iInter] at hf ⊢
  intro r
  rw [mem_iInter]
  intro hr
  exact hasFinitePVariationOn_neg (zero_lt_one.trans hr) (mem_iInter.mp (hf r) hr)

/-! ### Strictness of exponent inclusion (`Thm last` counterexample) -/

/-- Alternating inverse-power function `(-1) ^ n / n ^ r` at `x = 1 / n` (`1 ≤ n`) and `0`
elsewhere (`(examp)` in `arXiv:2306.03113v1`). -/
noncomputable def altInvRpow (r x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else
    let n : ℕ := Nat.floor (1 / x)
    if 1 ≤ n ∧ x = 1 / (n : ℝ) then (-1 : ℝ) ^ n * ((n : ℝ) ^ (-r)) else 0

@[simp]
theorem altInvRpow_zero (r : ℝ) : altInvRpow r 0 = 0 := by
  dsimp only [altInvRpow]
  exact ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim

theorem altInvRpow_one_div_nat (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    altInvRpow r (1 / (n : ℝ)) = (-1 : ℝ) ^ n * ((n : ℝ) ^ (-r)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hx_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hdiv : 1 / (1 / (n : ℝ)) = (n : ℝ) := one_div_one_div (n : ℝ)
  have hfloor : Nat.floor (1 / (1 / (n : ℝ))) = n := by
    rw [hdiv]
    exact Nat.floor_natCast n
  dsimp only [altInvRpow]
  rw [ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hx_pos h).elim)]
  have hcond : 1 ≤ Nat.floor (1 / (1 / (n : ℝ))) ∧
      (1 / (n : ℝ)) = 1 / (Nat.floor (1 / (1 / (n : ℝ))) : ℝ) := by
    rw [hfloor]
    exact ⟨hn, rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), hfloor]

theorem altInvRpow_eq_zero_of_not_one_div_nat (r x : ℝ)
    (hx : ∀ n : ℕ, 1 ≤ n → x ≠ 1 / (n : ℝ)) : altInvRpow r x = 0 := by
  dsimp only [altInvRpow]
  by_cases hx0 : x ≤ 0
  · exact ite_eq_left_iff.mpr fun h ↦ (h hx0).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx0 h).elim)]
    exact ite_eq_right_iff.mpr fun h ↦ (hx _ h.1 h.2).elim

/-- `Thm last` (strict inclusion on `[0, 1]`): whenever `0 < r₁ < r₂`, the inclusion
`BV_{r₁}([0, 1]) ⊆ BV_{r₂}([0, 1])` is strict, witnessed by `altInvRpow ((1 / r₁ + 1 / r₂) / 2)`.
-/
theorem thm_last_strict {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∃ f : ℝ → ℝ,
      HasFinitePVariationOn r₂ f (Icc (0 : ℝ) 1) ∧
        ¬ HasFinitePVariationOn r₁ f (Icc (0 : ℝ) 1) := by
  classical
  have hr₂ : 0 < r₂ := hr₁.trans hr
  set r : ℝ := (1 / r₁ + 1 / r₂) / 2
  have hrr₁ : r * r₁ < 1 := by
    have hlt : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁ hr
    dsimp only [r]
    have h1 : (1 / r₁ + 1 / r₂) / 2 < 1 / r₁ := by linarith
    have h2 := (mul_lt_mul_iff_of_pos_right hr₁).mpr h1
    rwa [one_div_mul_cancel hr₁.ne'] at h2
  have hrr₂ : 1 < r * r₂ := by
    have hlt : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁ hr
    dsimp only [r]
    have h1 : 1 / r₂ < (1 / r₁ + 1 / r₂) / 2 := by linarith
    have h2 := (mul_lt_mul_iff_of_pos_right hr₂).mpr h1
    rwa [one_div_mul_cancel hr₂.ne'] at h2
  refine ⟨altInvRpow r, ?_, ?_⟩
  · have hsumm : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (r * r₂))⁻¹) := by
      rw [Real.summable_nat_rpow_inv]
      exact hrr₂
    refine (hasFinitePVariationOn_Icc_iff_bddAbove hr₂ (altInvRpow r) zero_lt_one).mpr ?_
    refine ⟨(2 : ℝ) ^ r₂ * (2 * ∑' k : ℕ, ((k : ℝ) ^ (r * r₂))⁻¹), ?_⟩
    rintro _ ⟨P, rfl⟩
    rw [partitionPVariation_def]
    have hpt_bound : ∀ j : Fin (P.n + 2),
        |altInvRpow r (P.pts j)| ^ r₂ ≤
          if h : ∃ k : ℕ, 1 ≤ k ∧ P.pts j = 1 / (k : ℝ) then
            ((Nat.find h : ℝ) ^ (r * r₂))⁻¹
          else 0 := by
      intro j
      split_ifs with h
      · obtain ⟨hk1, hpt_eq⟩ := Nat.find_spec h
        have hk_pos : (0 : ℝ) < (Nat.find h : ℝ) := by exact_mod_cast hk1
        conv_lhs => rw [hpt_eq]
        rw [altInvRpow_one_div_nat r hk1, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (Real.rpow_pos_of_pos hk_pos _),
          ← Real.rpow_mul hk_pos.le, show (-r) * r₂ = -(r * r₂) by ring,
          Real.rpow_neg hk_pos.le]
      · rw [altInvRpow_eq_zero_of_not_one_div_nat r _ (fun k hk1 hpt ↦ h ⟨k, hk1, hpt⟩),
          abs_zero, Real.zero_rpow hr₂.ne']
    have hsum_pts :
        ∑ j : Fin (P.n + 2), |altInvRpow r (P.pts j)| ^ r₂ ≤
          ∑' k : ℕ, ((k : ℝ) ^ (r * r₂))⁻¹ := by
      let S : Finset (Fin (P.n + 2)) :=
        Finset.univ.filter (fun j ↦ ∃ k : ℕ, 1 ≤ k ∧ P.pts j = 1 / (k : ℝ))
      let kOf : Fin (P.n + 2) → ℕ := fun j ↦
        if h : ∃ k : ℕ, 1 ≤ k ∧ P.pts j = 1 / (k : ℝ) then Nat.find h else 0
      have hkOf_inj : Set.InjOn kOf S := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
        have hk1 : kOf j₁ = Nat.find hj₁.2 := by
          dsimp only [kOf]
          split_ifs with h
          · rfl
          · exact (h hj₁.2).elim
        have hk2 : kOf j₂ = Nat.find hj₂.2 := by
          dsimp only [kOf]
          split_ifs with h
          · rfl
          · exact (h hj₂.2).elim
        rw [hk1, hk2] at heq
        have h1 := (Nat.find_spec hj₁.2).2
        have h2 := (Nat.find_spec hj₂.2).2
        rw [heq] at h1
        exact P.strictMono.injective (h1.trans h2.symm)
      calc
        ∑ j : Fin (P.n + 2), |altInvRpow r (P.pts j)| ^ r₂ ≤
            ∑ j : Fin (P.n + 2),
              if h : ∃ k : ℕ, 1 ≤ k ∧ P.pts j = 1 / (k : ℝ) then
                ((Nat.find h : ℝ) ^ (r * r₂))⁻¹
              else 0 := Finset.sum_le_sum fun j _ ↦ hpt_bound j
        _ = ∑ j ∈ S, ((kOf j : ℝ) ^ (r * r₂))⁻¹ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [kOf]
            split_ifs with h <;> simp
        _ = ∑ k ∈ S.image kOf, ((k : ℝ) ^ (r * r₂))⁻¹ := by
            rw [Finset.sum_image hkOf_inj]
        _ ≤ ∑' k : ℕ, ((k : ℝ) ^ (r * r₂))⁻¹ :=
            hsumm.sum_le_tsum _ (fun k _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))
    calc
      ∑ i : Fin (P.n + 1),
          |altInvRpow r (P.pts i.succ) - altInvRpow r (P.pts i.castSucc)| ^ r₂ ≤
          ∑ i : Fin (P.n + 1),
            ((2 : ℝ) ^ r₂ * (|altInvRpow r (P.pts i.succ)| ^ r₂ +
              |altInvRpow r (P.pts i.castSucc)| ^ r₂)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hr₂.le).trans
          (add_rpow_le_two_rpow_mul hr₂ (abs_nonneg _) (abs_nonneg _))
      _ = (2 : ℝ) ^ r₂ *
            ((∑ i : Fin (P.n + 1), |altInvRpow r (P.pts i.succ)| ^ r₂) +
              ∑ i : Fin (P.n + 1), |altInvRpow r (P.pts i.castSucc)| ^ r₂) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 : ℝ) ^ r₂ *
            ((∑ j : Fin (P.n + 2), |altInvRpow r (P.pts j)| ^ r₂) +
              ∑ j : Fin (P.n + 2), |altInvRpow r (P.pts j)| ^ r₂) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact Finset.sum_le_sum_of_injOn Fin.succ
            (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ le_rfl)
            (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        · exact Finset.sum_le_sum_of_injOn Fin.castSucc
            (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ le_rfl)
            (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ (2 : ℝ) ^ r₂ * (2 * ∑' k : ℕ, ((k : ℝ) ^ (r * r₂))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
  · intro hfin
    obtain ⟨M, hM⟩ :=
      (hasFinitePVariationOn_Icc_iff_bddAbove hr₁ (altInvRpow r) zero_lt_one).mp hfin
    have hnot : ¬ Summable (fun k : ℕ ↦ ((k : ℝ) ^ (r * r₁))⁻¹) := by
      rw [Real.summable_nat_rpow_inv]
      exact not_lt.mpr hrr₁.le
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k : ℝ) ^ (r * r₁))⁻¹)
        atTop atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun k ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _)) |>.mp hnot
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (max M 0 + 4))
    set N : ℕ := max N₀ 3
    let pts : Fin (N + 2) → ℝ := fun i ↦
      if i.val = 0 then 0 else if i.val = N + 1 then 1 else 1 / ((N + 2 - i.val : ℕ) : ℝ)
    have hpts_mono : StrictMono pts := by
      intro i j hij
      have hj_le : j.val ≤ N + 1 := Nat.lt_succ_iff.mp j.isLt
      have hij_val : i.val < j.val := hij
      have hj0 : j.val ≠ 0 := by omega
      have hiN : i.val ≠ N + 1 := by omega
      dsimp only [pts]
      simp only [hj0, hiN, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        by_cases hjN : j.val = N + 1
        · simp only [hjN, ↓reduceIte]; exact zero_lt_one
        · simp only [hjN, ↓reduceIte]
          have hpos : (0 : ℝ) < ((N + 2 - j.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < N + 2 - j.val)
          exact div_pos zero_lt_one hpos
      · simp only [hi0, ↓reduceIte]
        by_cases hjN : j.val = N + 1
        · simp only [hjN, ↓reduceIte]
          have hpos : (0 : ℝ) < ((N + 2 - i.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < N + 2 - i.val)
          have hgt : (1 : ℝ) < ((N + 2 - i.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 < N + 2 - i.val)
          exact (div_lt_one hpos).mpr hgt
        · simp only [hjN, ↓reduceIte]
          have hpos : (0 : ℝ) < ((N + 2 - j.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < N + 2 - j.val)
          have hlt : ((N + 2 - j.val : ℕ) : ℝ) < ((N + 2 - i.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : N + 2 - j.val < N + 2 - i.val)
          exact one_div_lt_one_div_of_lt hpos hlt
    let P : Partition 0 1 := {
      n := N
      pts := pts
      strictMono := hpts_mono
      fst_eq := by simp [pts]
      last_eq := by simp [pts]
    }
    have hP_ge :
        ∑ k ∈ Finset.Ico 2 (N + 1), ((k : ℝ) ^ (r * r₁))⁻¹ ≤
          partitionPVariation r₁ (altInvRpow r) P := by
      rw [partitionPVariation_def, Finset.sum_fin_eq_sum_range]
      have hreindex :
          ∑ k ∈ Finset.Ico 2 (N + 1), ((k : ℝ) ^ (r * r₁))⁻¹ ≤
            ∑ m ∈ Finset.Ico 1 N,
              if hm : m < N + 1 then
                |altInvRpow r (P.pts (⟨m, hm⟩ : Fin (N + 1)).succ) -
                  altInvRpow r (P.pts (⟨m, hm⟩ : Fin (N + 1)).castSucc)| ^ r₁
              else 0 := by
        have heq_sum :
            ∑ k ∈ Finset.Ico 2 (N + 1),
              |(-1 : ℝ) ^ k * ((k : ℝ) ^ (-r)) -
                (-1 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) ^ (-r))| ^ r₁ =
              ∑ m ∈ Finset.Ico 1 N,
                if hm : m < N + 1 then
                  |altInvRpow r (P.pts (⟨m, hm⟩ : Fin (N + 1)).succ) -
                    altInvRpow r (P.pts (⟨m, hm⟩ : Fin (N + 1)).castSucc)| ^ r₁
                else 0 := by
          refine Finset.sum_bij (fun k _ ↦ N + 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro m hm; rw [Finset.mem_Ico] at hm
            exact ⟨N + 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rw [Finset.mem_Ico] at hk
            set m : ℕ := N + 1 - k
            have hm_lt : m < N + 1 := by omega
            have hm0 : m ≠ 0 := by omega
            have hmN : m ≠ N + 1 := by omega
            have hm1_N : m + 1 ≠ N + 1 := by omega
            have hmsub : N + 2 - m = k + 1 := by omega
            have hmsucc : N + 2 - (m + 1) = k := by omega
            have hpts_cs : P.pts (⟨m, hm_lt⟩ : Fin (N + 1)).castSucc =
                1 / ((k + 1 : ℕ) : ℝ) := by
              dsimp [P, pts]
              simp only [hm0, hmN, ↓reduceIte, hmsub]
            have hpts_su : P.pts (⟨m, hm_lt⟩ : Fin (N + 1)).succ = 1 / (k : ℝ) := by
              dsimp [P, pts]
              simp only [hm1_N, ↓reduceIte, hmsucc]
            simp only [hm_lt, ↓reduceDIte]
            rw [hpts_cs, hpts_su, altInvRpow_one_div_nat r (by omega),
              altInvRpow_one_div_nat r (by omega)]
        rw [← heq_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hpow_succ : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
        have habs_val :
            |(-1 : ℝ) ^ k * ((k : ℝ) ^ (-r)) -
              (-1 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) ^ (-r))| =
              (k : ℝ) ^ (-r) + ((k + 1 : ℕ) : ℝ) ^ (-r) := by
          rw [hpow_succ, neg_mul, sub_neg_eq_add, ← mul_add, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul,
            abs_of_pos (add_pos (Real.rpow_pos_of_pos hk_pos _) (Real.rpow_pos_of_pos hk1_pos _))]
        rw [habs_val]
        calc
          ((k : ℝ) ^ (r * r₁))⁻¹ = ((k : ℝ) ^ (-r)) ^ r₁ := by
            rw [← Real.rpow_mul hk_pos.le, show (-r) * r₁ = -(r * r₁) by ring,
              Real.rpow_neg hk_pos.le]
          _ ≤ ((k : ℝ) ^ (-r) + ((k + 1 : ℕ) : ℝ) ^ (-r)) ^ r₁ := by
            refine Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) ?_ hr₁.le
            linarith [Real.rpow_pos_of_pos hk1_pos (-r)]
      refine hreindex.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ by
        split_ifs
        · exact Real.rpow_nonneg (abs_nonneg _) _
        · exact le_rfl)
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_range]
      change m < N + 1
      omega
    have hrange_split :
        ∑ k ∈ Finset.range N₀, ((k : ℝ) ^ (r * r₁))⁻¹ ≤
          1 + ∑ k ∈ Finset.Ico 2 (N + 1), ((k : ℝ) ^ (r * r₁))⁻¹ := by
      have hsub_ico : Finset.range N₀ ⊆ insert 0 (insert 1 (Finset.Ico 2 (N + 1))) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rcases eq_or_ne k 0 with rfl | hk0
        · exact Finset.mem_insert_self 0 _
        · rcases eq_or_ne k 1 with rfl | hk1
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
          · exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      have h1val : ((1 : ℕ) : ℝ) ^ (r * r₁) = 1 := by simp
      have h0eq : ((0 : ℕ) : ℝ) ^ (r * r₁) = 0 := by
        rw [Nat.cast_zero]
        exact Real.zero_rpow (by positivity)
      calc
        ∑ k ∈ Finset.range N₀, ((k : ℝ) ^ (r * r₁))⁻¹ ≤
            ∑ k ∈ insert 0 (insert 1 (Finset.Ico 2 (N + 1))), ((k : ℝ) ^ (r * r₁))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_ico
            (fun k _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))
        _ = 1 + ∑ k ∈ Finset.Ico 2 (N + 1), ((k : ℝ) ^ (r * r₁))⁻¹ := by
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), h0eq, inv_zero,
            h1val, inv_one, zero_add]
    have hle : partitionPVariation r₁ (altInvRpow r) P ≤ M := hM ⟨P, rfl⟩
    linarith [hN₀ N₀ le_rfl, le_max_left M 0]

end Papers.arxiv_2306_03113
