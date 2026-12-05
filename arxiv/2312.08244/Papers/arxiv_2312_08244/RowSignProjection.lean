module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_08244.Defs
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Constructions.Pi
/-!
# Rowwise Sign Projections and Equivariant Minimizers

Rowwise Euclidean distance `rowSignDistSq` to the positive majority-sign locus, binary sign-vector
reduction, orthant formulas for three hidden neurons, Gaussian sign-flip expectation via order
statistics, and measurable equivariant approximate row minimizers `optRowQ` under standard Lean
axioms.

## Main declarations

* `rowSignDistSq`, `inf_frobeniusNorm_signDiscrepancy_eq_zero`, `rowSignDistSq_eq_inf_pm_one`.
* `rowSignDistSq_three_eq_min`, `rowSignDistSq_three_neg_neg_neg`,
  `rowSignDistSq_three_nonneg_neg_neg`, `rowSignDistSq_three_neg_nonneg_neg`,
  `rowSignDistSq_three_neg_neg_nonneg`.
* `memLp_rowSignDistSq`, `integrable_rowSignDistSq`,
  `integral_rowSignDistSq_eq_sum_orderStatSqMoment`.
* `optRowQ`, `exists_measurable_optRowQ`, `ae_injective_abs_and_ne_zero`,
  `memLp_eval_sq_pi_gaussianReal`, `integral_comp_of_measurePreserving`,
  `integrable_finset_sum_real`, `integral_finset_sum_real`.

## Source correspondence

* `nncapsph2lay.tex` (`arXiv:2312.08244v1`):
  `\label{eq:ta19}`–`\label{eq:ta27}`, `\label{eq:ta31}`–`\label{eq:ta33}`,
  `\label{eq:supp18}`–`\label{eq:supp27}`.
-/
public section
namespace Papers.arxiv_2312_08244
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology
/-! ### Rowwise sign-constrained Euclidean projection -/

/-- Squared Euclidean distance from a row vector `g : Fin d → ℝ` to the locus of vectors whose
coordinate-sign sum has sign equal to `1`. -/
noncomputable def rowSignDistSq {d : ℕ} (g : Fin d → ℝ) : ℝ :=
  ⨅ q : {q : Fin d → ℝ // Real.sign (∑ j : Fin d, Real.sign (q j)) = 1},
    ∑ j : Fin d, (g j - q.1 j) ^ 2
/-- Unfolding definition of `rowSignDistSq`. -/
theorem rowSignDistSq_def {d : ℕ} (g : Fin d → ℝ) :
    rowSignDistSq g = ⨅ q : {q : Fin d → ℝ // Real.sign (∑ j : Fin d, Real.sign (q j)) = 1},
      ∑ j : Fin d, (g j - q.1 j) ^ 2 := by rfl
/-- The rowwise squared projection distance `rowSignDistSq` is nonnegative. -/
@[simp] theorem rowSignDistSq_nonneg {d : ℕ} (g : Fin d → ℝ) : 0 ≤ rowSignDistSq g :=
  Real.iInf_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
private lemma sign_sum_sign_const_pos {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (∑ _ : Fin d, Real.sign ε) = 1 := by
  rw [Real.sign_of_pos hε, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Real.sign_of_pos (by exact_mod_cast hd)]
private lemma nonempty_rowSignSubtype {d : ℕ} (hd : 1 ≤ d) :
    Nonempty {q : Fin d → ℝ // Real.sign (∑ j : Fin d, Real.sign (q j)) = 1} :=
  ⟨⟨fun _ ↦ 1, sign_sum_sign_const_pos hd zero_lt_one⟩⟩
private lemma bddBelow_rowSignRange {d : ℕ} (g : Fin d → ℝ) :
    BddBelow (Set.range fun q : {q : Fin d → ℝ // Real.sign (∑ j : Fin d, Real.sign (q j)) = 1} ↦
      ∑ j : Fin d, (g j - q.1 j) ^ 2) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
private lemma rowSignDistSq_comp_perm_le {d : ℕ} (σ : Equiv.Perm (Fin d)) (g : Fin d → ℝ) :
    rowSignDistSq (g ∘ σ) ≤ rowSignDistSq g := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [rowSignDistSq]
  · have := nonempty_rowSignSubtype hd
    rw [rowSignDistSq_def, rowSignDistSq_def]; refine le_ciInf fun q ↦ ?_
    exact (ciInf_le (bddBelow_rowSignRange (g ∘ σ)) ⟨q.1 ∘ σ, by
      rw [show (∑ j : Fin d, Real.sign ((q.1 ∘ σ) j)) = ∑ j, Real.sign (q.1 j) from
        Equiv.sum_comp σ fun j ↦ Real.sign (q.1 j), q.2]⟩).trans_eq
      (Equiv.sum_comp σ fun j ↦ (g j - q.1 j) ^ 2)
/-- Coordinate permutation invariance of `rowSignDistSq`. -/
theorem rowSignDistSq_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (g : Fin d → ℝ) :
    rowSignDistSq (g ∘ σ) = rowSignDistSq g :=
  le_antisymm (rowSignDistSq_comp_perm_le σ g) <| by
    simpa [Function.comp_def] using rowSignDistSq_comp_perm_le σ.symm (g ∘ σ)
/-- Upper bound `rowSignDistSq g ≤ ∑ j, (g j)^2` when `1 ≤ d`. -/
theorem rowSignDistSq_le_sum_sq {d : ℕ} (hd : 1 ≤ d) (g : Fin d → ℝ) :
    rowSignDistSq g ≤ ∑ j : Fin d, (g j) ^ 2 := by
  rw [rowSignDistSq_def]
  have hcont : Continuous fun ε : ℝ ↦ ∑ j : Fin d, (g j - ε) ^ 2 := by fun_prop
  simpa only [sub_zero] using ge_of_tendsto
    ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun ε (hε : 0 < ε) ↦
      ciInf_le (bddBelow_rowSignRange g) ⟨fun _ ↦ ε, sign_sum_sign_const_pos hd hε⟩)
/-- Decoupling identity expressing the Frobenius distance to `{Q // signDiscrepancy Q = 0}` as the
square root of the sum of rowwise squared distances `rowSignDistSq (G i)`. -/
theorem inf_frobeniusNorm_signDiscrepancy_eq_zero {m d : ℕ} (hd : 1 ≤ d)
    (G : Matrix (Fin m) (Fin d) ℝ) :
    (⨅ Q : {Q : Matrix (Fin m) (Fin d) ℝ // signDiscrepancy Q = 0},
      frobeniusNorm (G - Q.1)) = √(∑ i : Fin m, rowSignDistSq (G i)) := by
  have : Nonempty {Q : Matrix (Fin m) (Fin d) ℝ // signDiscrepancy Q = 0} :=
    ⟨⟨Matrix.of fun _ _ ↦ 1, signDiscrepancy_eq_zero_iff.mpr fun _ ↦
      sign_sum_sign_const_pos hd zero_lt_one⟩⟩
  have hbddQ : BddBelow (Set.range fun Q : {Q : Matrix (Fin m) (Fin d) ℝ //
      signDiscrepancy Q = 0} ↦ frobeniusNorm (G - Q.1)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact frobeniusNorm_nonneg _⟩
  refine le_antisymm ?_ (le_ciInf fun Q ↦ ?_)
  · have hcont : Continuous fun ε : ℝ ↦ √((∑ i : Fin m, rowSignDistSq (G i)) + m * ε) := by
      fun_prop
    simpa only [mul_zero, add_zero] using ge_of_tendsto
      ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun ε (hε : 0 < ε) ↦ by
        have := nonempty_rowSignSubtype hd
        choose q hq using fun i : Fin m ↦
          exists_lt_of_ciInf_lt (lt_add_of_pos_right (rowSignDistSq (G i)) hε)
        refine (ciInf_le hbddQ ⟨Matrix.of fun i j ↦ (q i).1 j,
          signDiscrepancy_eq_zero_iff.mpr fun i ↦ (q i).2⟩).trans ?_
        rw [frobeniusNorm_eq_sqrt]
        exact Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ (hq i).le).trans
          (by simp [Finset.sum_add_distrib])))
  · rw [frobeniusNorm_eq_sqrt]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
      ciInf_le (bddBelow_rowSignRange (G i)) ⟨Q.1 i, (signDiscrepancy_eq_zero_iff.mp Q.2) i⟩)

/-! ### Binary sign-vector reduction and three-neuron orthant formulas -/

private noncomputable def validSigns (d : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun s : Fin d → Bool ↦ (1 : ℝ) ≤ ∑ j : Fin d, if s j then (1 : ℝ) else -1
private lemma validSigns_nonempty {d : ℕ} (hd : 1 ≤ d) : (validSigns d).Nonempty :=
  ⟨fun _ ↦ true, by
    simp only [validSigns, Finset.mem_filter, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, true_and]
    exact_mod_cast hd⟩
private noncomputable def signCost {d : ℕ} (g : Fin d → ℝ) (s : Fin d → Bool) : ℝ :=
  ∑ j : Fin d, (max (-(if s j then (1 : ℝ) else -1) * g j) 0) ^ 2
private noncomputable def perturbRow {d : ℕ} (s : Fin d → Bool) (δ : ℝ) (g : Fin d → ℝ) :
    Fin d → ℝ := fun j ↦ if s j then max (g j) δ else min (g j) (-δ)
private lemma sign_sum_sign_perturbRow {d : ℕ} {s : Fin d → Bool} (hs : s ∈ validSigns d)
    {δ : ℝ} (hδ : 0 < δ) (g : Fin d → ℝ) :
    Real.sign (∑ j : Fin d, Real.sign (perturbRow s δ g j)) = 1 := by
  have hpt : ∀ j : Fin d, Real.sign (perturbRow s δ g j) = if s j then (1 : ℝ) else -1 :=
    fun j ↦ by
      simp only [perturbRow]; cases s j
      · simp [Real.sign_of_neg (lt_of_le_of_lt (min_le_right _ _) (neg_lt_zero.mpr hδ))]
      · simp [Real.sign_of_pos (lt_of_lt_of_le hδ (le_max_right _ _))]
  simp_rw [hpt]; exact Real.sign_of_pos (lt_of_lt_of_le zero_lt_one (Finset.mem_filter.mp hs).2)
private lemma sq_sub_perturbRow_le {d : ℕ} (s : Fin d → Bool) {δ : ℝ} (hδ : 0 < δ)
    (g : Fin d → ℝ) (j : Fin d) : (g j - perturbRow s δ g j) ^ 2 ≤
      (max (-(if s j then (1 : ℝ) else -1) * g j) 0) ^ 2 + (2 * |g j| * δ + δ ^ 2) := by
  simp only [perturbRow]; cases s j
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul]
    rcases le_total (g j) (-δ) with hle | hge
    · rw [min_eq_left hle, sub_self, zero_pow two_ne_zero]; positivity
    · rw [min_eq_right hge]
      nlinarith [le_max_left (g j) 0, max_le (le_abs_self (g j)) (abs_nonneg (g j))]
  · simp only [↓reduceIte, neg_one_mul]
    rcases le_total (g j) δ with hle | hge
    · rw [max_eq_right hle]
      nlinarith [le_max_left (-g j) 0, max_le (neg_le_abs (g j)) (abs_nonneg (g j))]
    · rw [max_eq_left hge, sub_self, zero_pow two_ne_zero]; positivity
private lemma max_neg_pm_mul_sq_le (b : Bool) (x : ℝ) :
    (max (-(if b then (1 : ℝ) else -1) * x) 0) ^ 2 ≤ x ^ 2 := by
  have h1 : max (-(if b then (1 : ℝ) else -1) * x) 0 ≤ |x| :=
    max_le (by cases b <;> simp [le_abs_self, neg_le_abs]) (abs_nonneg x)
  nlinarith [le_max_right (-(if b then (1 : ℝ) else -1) * x) 0, sq_abs x]
/-- Reduction of `rowSignDistSq` to a finite minimum over binary sign vectors `s : Fin d → Bool`
whose `±1` sum is at least `1`. -/
theorem rowSignDistSq_eq_inf_pm_one {d : ℕ} (hd : 1 ≤ d) (g : Fin d → ℝ) :
    rowSignDistSq g = Finset.inf'
      (Finset.univ.filter fun s : Fin d → Bool ↦
        (1 : ℝ) ≤ ∑ j : Fin d, if s j then (1 : ℝ) else -1)
      ⟨fun _ ↦ true, by
        simp only [Finset.mem_filter, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, true_and]
        exact_mod_cast hd⟩
      (fun s ↦ ∑ j : Fin d, (max (-(if s j then (1 : ℝ) else -1) * g j) 0) ^ 2) := by
  have := nonempty_rowSignSubtype hd
  change rowSignDistSq g = (validSigns d).inf' (validSigns_nonempty hd) (signCost g)
  rw [rowSignDistSq_def]; refine le_antisymm ?_ (le_ciInf fun q ↦ ?_)
  · refine Finset.le_inf' _ _ fun s hs ↦ ?_
    have hcont : Continuous fun δ : ℝ ↦ signCost g s + ∑ j : Fin d, (2 * |g j| * δ + δ ^ 2) := by
      fun_prop
    simpa only [mul_zero, zero_pow two_ne_zero, add_zero, Finset.sum_const_zero] using
      ge_of_tendsto ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
        (eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun δ (hδ : 0 < δ) ↦ by
          refine (ciInf_le (bddBelow_rowSignRange g)
            ⟨perturbRow s δ g, sign_sum_sign_perturbRow hs hδ g⟩).trans ?_
          rw [signCost, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ sq_sub_perturbRow_le s hδ g j)
  · let s : Fin d → Bool := fun j ↦ decide (0 ≤ q.1 j)
    have hq_ge : 1 ≤ ∑ j : Fin d, Real.sign (q.1 j) :=
      (signDiscrepancy_eq_zero_iff_sum_ge_one (Q := Matrix.of fun (_ : Fin 1) j ↦ q.1 j)).mp
        (signDiscrepancy_eq_zero_iff.mpr fun _ ↦ q.2) 0
    have hs_mem : s ∈ validSigns d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_ge.trans <|
      Finset.sum_le_sum fun j _ ↦ by
        by_cases hqj : 0 ≤ q.1 j
        · simp only [s, decide_eq_true hqj, ↓reduceIte]
          rcases lt_or_eq_of_le hqj with hgt | heq
          · simp [Real.sign_of_pos hgt]
          · simp [← heq]
        · simp [s, hqj, Real.sign_of_neg (not_le.mp hqj)]⟩
    refine (Finset.inf'_le _ hs_mem).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hqj : 0 ≤ q.1 j
    · simp only [s, decide_eq_true hqj, ↓reduceIte, neg_one_mul]
      rcases le_or_gt (-g j) 0 with hng | hng
      · rw [max_eq_right hng, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hng.le]; nlinarith
    · simp only [s, decide_eq_false hqj, Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul]
      have hqlt : q.1 j < 0 := not_le.mp hqj
      rcases le_or_gt (g j) 0 with hg | hg
      · rw [max_eq_right hg, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hg.le]; nlinarith
/-- Continuity of `rowSignDistSq` on `Fin d → ℝ`. -/
theorem continuous_rowSignDistSq {d : ℕ} : Continuous (rowSignDistSq (d := d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show (rowSignDistSq : (Fin 0 → ℝ) → ℝ) = fun _ ↦ 0 by ext g; simp [rowSignDistSq]]
    exact continuous_const
  · rw [show (rowSignDistSq : (Fin d → ℝ) → ℝ) =
        (validSigns d).inf' (validSigns_nonempty hd) (fun s g ↦ signCost g s) by
      ext g; rw [rowSignDistSq_eq_inf_pm_one hd g, Finset.inf'_apply]; rfl]
    exact Continuous.finset_inf' (validSigns_nonempty hd) fun s _ ↦ by
      dsimp only [signCost]; fun_prop
/-- Measurability of `rowSignDistSq` on `Fin d → ℝ`. -/
theorem measurable_rowSignDistSq {d : ℕ} : Measurable (rowSignDistSq (d := d)) :=
  continuous_rowSignDistSq.measurable
/-- Explicit four-branch minimum formula for `rowSignDistSq` when `d = 3`. -/
theorem rowSignDistSq_three_eq_min (g : Fin 3 → ℝ) :
    rowSignDistSq g = min (max (-g 0) 0 ^ 2 + max (-g 1) 0 ^ 2 + max (-g 2) 0 ^ 2)
      (min (max (g 0) 0 ^ 2 + max (-g 1) 0 ^ 2 + max (-g 2) 0 ^ 2)
        (min (max (-g 0) 0 ^ 2 + max (g 1) 0 ^ 2 + max (-g 2) 0 ^ 2)
          (max (-g 0) 0 ^ 2 + max (-g 1) 0 ^ 2 + max (g 2) 0 ^ 2))) := by
  rw [rowSignDistSq_eq_inf_pm_one (by omega : 1 ≤ 3) g]
  let S : Finset (Fin 3 → Bool) := Finset.univ.filter fun s : Fin 3 → Bool ↦
    (1 : ℝ) ≤ ∑ j : Fin 3, if s j then (1 : ℝ) else -1
  let f : (Fin 3 → Bool) → ℝ := fun s ↦
    ∑ j : Fin 3, (max (-(if s j then (1 : ℝ) else -1) * g j) 0) ^ 2
  change S.inf' _ f = _; refine le_antisymm ?_ (Finset.le_inf' _ _ fun s hs ↦ ?_)
  · exact le_min
      (by simpa [f, Fin.sum_univ_three] using
        Finset.inf'_le f (by norm_num [S, Fin.sum_univ_three] : ![true, true, true] ∈ S))
      (le_min
        (by simpa [f, Fin.sum_univ_three] using
          Finset.inf'_le f (by norm_num [S, Fin.sum_univ_three] : ![false, true, true] ∈ S))
        (le_min
          (by simpa [f, Fin.sum_univ_three] using
            Finset.inf'_le f (by norm_num [S, Fin.sum_univ_three] : ![true, false, true] ∈ S))
          (by simpa [f, Fin.sum_univ_three] using
            Finset.inf'_le f (by norm_num [S, Fin.sum_univ_three] : ![true, true, false] ∈ S))))
  · have hsum : (1 : ℝ) ≤ (if s 0 then 1 else -1) + (if s 1 then 1 else -1) +
        (if s 2 then 1 else -1) := by simpa [S, Fin.sum_univ_three] using hs
    rw [show f s = (max (-(if s 0 then (1 : ℝ) else -1) * g 0) 0) ^ 2 +
        (max (-(if s 1 then (1 : ℝ) else -1) * g 1) 0) ^ 2 +
        (max (-(if s 2 then (1 : ℝ) else -1) * g 2) 0) ^ 2 by simp [f, Fin.sum_univ_three]]
    rcases h0 : s 0 <;> rcases h1 : s 1 <;> rcases h2 : s 2 <;>
      simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul,
        neg_one_mul] at hsum ⊢
    · linarith
    · linarith
    · linarith
    · exact min_le_of_right_le (min_le_left _ _)
    · linarith
    · exact min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
    · exact min_le_of_right_le (min_le_of_right_le (min_le_right _ _))
    · exact min_le_left _ _
/-- Three-neuron all-negative orthant formula for `rowSignDistSq`. -/
theorem rowSignDistSq_three_neg_neg_neg {g : Fin 3 → ℝ} (h0 : g 0 < 0) (h1 : g 1 < 0)
    (h2 : g 2 < 0) :
    rowSignDistSq g = min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2)) := by
  rw [rowSignDistSq_three_eq_min, max_eq_left (by linarith : 0 ≤ -g 0),
    max_eq_left (by linarith : 0 ≤ -g 1), max_eq_left (by linarith : 0 ≤ -g 2),
    max_eq_right h0.le, max_eq_right h1.le, max_eq_right h2.le]
  simp only [neg_sq, zero_pow two_ne_zero, zero_add, add_zero]
  exact min_eq_right ((min_le_left _ _).trans (by nlinarith [sq_nonneg (g 0)]))
/-- Three-neuron `[+, -, -]` orthant formula for `rowSignDistSq`. -/
theorem rowSignDistSq_three_nonneg_neg_neg {g : Fin 3 → ℝ} (h0 : 0 ≤ g 0) (h1 : g 1 < 0)
    (h2 : g 2 < 0) : rowSignDistSq g = min (g 2 ^ 2) (g 1 ^ 2) := by
  rw [rowSignDistSq_three_eq_min, max_eq_right (by linarith : -g 0 ≤ 0),
    max_eq_left (by linarith : 0 ≤ -g 1), max_eq_left (by linarith : 0 ≤ -g 2),
    max_eq_left h0, max_eq_right h1.le, max_eq_right h2.le]
  simp only [neg_sq, zero_pow two_ne_zero, zero_add, add_zero]
  exact le_antisymm (min_le_of_right_le (min_le_right _ _))
    (le_min ((min_le_left _ _).trans (by nlinarith [sq_nonneg (g 1)]))
      (le_min ((min_le_left _ _).trans (by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)])) le_rfl))
/-- Three-neuron `[-, +, -]` orthant formula for `rowSignDistSq`. -/
theorem rowSignDistSq_three_neg_nonneg_neg {g : Fin 3 → ℝ} (h0 : g 0 < 0) (h1 : 0 ≤ g 1)
    (h2 : g 2 < 0) : rowSignDistSq g = min (g 2 ^ 2) (g 0 ^ 2) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ2 : σ 2 = 2 := by decide
  have h := rowSignDistSq_three_nonneg_neg_neg (g := g ∘ σ) (by simpa [σ] using h1)
    (by simpa [σ] using h0) (by simpa [σ, hσ2] using h2)
  rw [rowSignDistSq_comp_perm] at h; simpa [σ, hσ2] using h
/-- Three-neuron `[-, -, +]` orthant formula for `rowSignDistSq`. -/
theorem rowSignDistSq_three_neg_neg_nonneg {g : Fin 3 → ℝ} (h0 : g 0 < 0) (h1 : g 1 < 0)
    (h2 : 0 ≤ g 2) : rowSignDistSq g = min (g 1 ^ 2) (g 0 ^ 2) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hσ1 : σ 1 = 1 := by decide
  have h := rowSignDistSq_three_nonneg_neg_neg (g := g ∘ σ) (by simpa [σ] using h2)
    (by simpa [σ, hσ1] using h1) (by simpa [σ] using h0)
  rw [rowSignDistSq_comp_perm] at h; simpa [σ, hσ1, min_comm] using h

/-! ### Odd-width sign-flip symmetry and equivariant approximate minimizers -/

private def falseSet {d : ℕ} (s : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ !s j
private noncomputable def negSet {d : ℕ} (g : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ g j < 0
private lemma falseSet_eq_iff {d : ℕ} {s₁ s₂ : Fin d → Bool} :
    falseSet s₁ = falseSet s₂ ↔ s₁ = s₂ := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hj := Finset.ext_iff.mp h j
  simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  cases h1 : s₁ j <;> cases h2 : s₂ j <;> simp_all
private lemma mem_validSigns_iff_card_falseSet_le {d : ℕ} (hd : Odd d) (s : Fin d → Bool) :
    s ∈ validSigns d ↔ (falseSet s).card ≤ d / 2 := by
  have hd_eq : 2 * (d / 2) + 1 = d := by obtain ⟨k, rfl⟩ := hd; omega
  have hpart : (Finset.univ.filter fun j : Fin d ↦ s j = true).card + (falseSet s).card = d := by
    simpa [falseSet] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d))) (fun j : Fin d ↦ s j = true)
  rw [validSigns, Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.sum_ite,
    show (Finset.univ.filter fun j : Fin d ↦ ¬s j = true) = falseSet s by ext j; simp [falseSet]]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have hnat : ((Finset.univ.filter fun j : Fin d ↦ s j = true).card : ℝ) +
      ((falseSet s).card : ℝ) = (d : ℝ) := by exact_mod_cast hpart
  have hd_real : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hd_eq.symm
  constructor <;> intro h
  · exact_mod_cast (by linarith : ((falseSet s).card : ℝ) ≤ ((d / 2 : ℕ) : ℝ))
  · have h' : ((falseSet s).card : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
private lemma signCost_eq_sum_sdiff {d : ℕ} (g : Fin d → ℝ) (s : Fin d → Bool) :
    signCost g s = (∑ j ∈ negSet g \ falseSet s, (g j) ^ 2) +
      (∑ j ∈ falseSet s \ negSet g, (g j) ^ 2) := by
  have h1 : ∑ j ∈ negSet g \ falseSet s, (g j) ^ 2 =
      ∑ j : Fin d, if g j < 0 ∧ s j = true then (g j) ^ 2 else 0 := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp [negSet, falseSet])
      fun _ _ ↦ rfl
  have h2 : ∑ j ∈ falseSet s \ negSet g, (g j) ^ 2 =
      ∑ j : Fin d, if 0 ≤ g j ∧ s j = false then (g j) ^ 2 else 0 := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr
      (by ext j; simp [negSet, falseSet, and_comm]) fun _ _ ↦ rfl
  rw [h1, h2, ← Finset.sum_add_distrib, signCost]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases s j <;> rcases lt_or_ge (g j) 0 with hg | hg
  · simp [hg, not_le.mpr hg, max_eq_right hg.le]
  · simp [not_lt.mpr hg, hg]
  · simp [hg, not_le.mpr hg, max_eq_left (neg_nonneg.mpr hg.le)]
  · simp [not_lt.mpr hg, hg]
/-- When at most `d / 2` coordinates of `g` are strictly negative for odd `d`, `rowSignDistSq g`
vanishes. -/
theorem rowSignDistSq_eq_zero_of_card_neg_le {d : ℕ} (hd : Odd d) {g : Fin d → ℝ}
    (hcard : (Finset.univ.filter fun j : Fin d ↦ g j < 0).card ≤ d / 2) :
    rowSignDistSq g = 0 := by
  have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  let s₀ : Fin d → Bool := fun j ↦ decide (0 ≤ g j)
  have hfs : falseSet s₀ = negSet g := by ext j; simp [falseSet, negSet, s₀]
  refine le_antisymm ?_ (rowSignDistSq_nonneg g)
  rw [rowSignDistSq_eq_inf_pm_one hd1 g]
  exact (Finset.inf'_le (signCost g) ((mem_validSigns_iff_card_falseSet_le hd s₀).mpr
    (hfs ▸ hcard))).trans_eq (by rw [signCost_eq_sum_sdiff, hfs]; simp)
private lemma unique_min_of_card_neg_le {d : ℕ} (hd : Odd d) {g : Fin d → ℝ}
    (hcard : (negSet g).card ≤ d / 2) (hnz : ∀ j : Fin d, g j ≠ 0)
    {s : Fin d → Bool} (hcost : signCost g s ≤ rowSignDistSq g) :
    s = fun j ↦ decide (0 ≤ g j) := by
  rw [rowSignDistSq_eq_zero_of_card_neg_le hd hcard, signCost_eq_sum_sdiff] at hcost
  have hnn1 := Finset.sum_nonneg fun j (_ : j ∈ negSet g \ falseSet s) ↦ sq_nonneg (g j)
  have hnn2 := Finset.sum_nonneg fun j (_ : j ∈ falseSet s \ negSet g) ↦ sq_nonneg (g j)
  have hsub1 : negSet g ⊆ falseSet s := fun j hj ↦ by_contra fun hjf ↦
    absurd ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (by linarith) j
      (Finset.mem_sdiff.mpr ⟨hj, hjf⟩)) (ne_of_gt (sq_pos_of_ne_zero (hnz j)))
  have hsub2 : falseSet s ⊆ negSet g := fun j hj ↦ by_contra fun hjn ↦
    absurd ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (by linarith) j
      (Finset.mem_sdiff.mpr ⟨hj, hjn⟩)) (ne_of_gt (sq_pos_of_ne_zero (hnz j)))
  exact falseSet_eq_iff.mp ((Finset.Subset.antisymm hsub2 hsub1).trans
    (by ext j; simp [falseSet, negSet]))
private lemma min_and_unique_of_card_neg_eq {d l : ℕ} (hd : Odd d) {g : Fin d → ℝ}
    (hcard : (negSet g).card = d / 2 + l) :
    let e := (negSet g).orderEmbOfFin hcard
    rowSignDistSq g = ∑ r : Fin l,
      (TauCeti.orderStatistic ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_left l (d / 2))⟩
        (fun u ↦ |g (e u)|)) ^ 2 ∧
    (Function.Injective (fun j ↦ |g j|) → (∀ j, g j ≠ 0) →
      ∃ s₀ ∈ validSigns d, ∀ s ∈ validSigns d, signCost g s ≤ rowSignDistSq g → s = s₀) := by
  classical
  have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  let p := d / 2 + l; let e : Fin p ↪o Fin d := (negSet g).orderEmbOfFin hcard
  let w : Fin p → ℝ := fun u ↦ |g (e u)|; let π : Equiv.Perm (Fin p) := Tuple.sort w
  let φ : Fin p ↪ Fin d := π.toEmbedding.trans e.toEmbedding
  have hφ_univ : Finset.univ.map φ = negSet g := by
    ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, φ,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    refine ⟨by rintro ⟨u, rfl⟩; exact Finset.orderEmbOfFin_mem (negSet g) hcard (π u), fun hj ↦ ?_⟩
    have hj' : j ∈ Set.range e := (Finset.range_orderEmbOfFin (negSet g) hcard).symm ▸ hj
    rcases hj' with ⟨v, rfl⟩; exact ⟨π.symm v, congr_arg e (π.apply_symm_apply v)⟩
  let f : Fin p → ℝ := fun u ↦ (w (π u)) ^ 2
  have hf_eq : ∀ u : Fin p, f u = (g (φ u)) ^ 2 := fun u ↦ by simp [f, w, φ, sq_abs]
  have hf_mono : Monotone f := fun _ _ hu ↦
    pow_le_pow_left₀ (abs_nonneg _) (Tuple.monotone_sort w hu) 2
  let L₀ : Finset (Fin p) := Finset.univ.map (Fin.castLEEmb (Nat.le_add_left l (d / 2)))
  have hmem_L₀ : ∀ u : Fin p, u ∈ L₀ ↔ u.1 < l := fun u ↦ by
    simp only [L₀, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩⟩
  have hL₀c_card : (L₀ᶜ).card = d / 2 := by
    rw [Finset.card_compl, Fintype.card_fin, show L₀.card = l by simp [L₀]]; omega
  let K : Finset (Fin d) := (L₀ᶜ).map φ
  let s₀ : Fin d → Bool := fun j ↦ !decide (j ∈ K)
  have hfs₀ : falseSet s₀ = K := by ext j; simp [falseSet, s₀]
  have hs₀_mem : s₀ ∈ validSigns d := by
    rw [mem_validSigns_iff_card_falseSet_le hd, hfs₀]; simp [K, hL₀c_card]
  have htarget : ∑ r : Fin l,
      (TauCeti.orderStatistic ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_left l (d / 2))⟩ w) ^ 2 =
      ∑ u ∈ L₀, f u := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [TauCeti.orderStatistic_def]; rfl
  have hs₀_cost : signCost g s₀ = ∑ u ∈ L₀, f u := by
    have hK_sub : K ⊆ negSet g := hφ_univ ▸ Finset.map_subset_map.mpr (Finset.subset_univ _)
    rw [signCost_eq_sum_sdiff, hfs₀,
      Finset.sdiff_eq_empty_iff_subset.mpr hK_sub, Finset.sum_empty, add_zero]
    have hdiff : negSet g \ K = L₀.map φ := by
      ext j; rw [← hφ_univ, Finset.mem_sdiff]
      simp only [K, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_compl]
      constructor
      · rintro ⟨⟨u, rfl⟩, hnot⟩; exact ⟨u, by_contra fun hL ↦ hnot ⟨u, hL, rfl⟩, rfl⟩
      · rintro ⟨u, huL, rfl⟩; exact ⟨⟨u, rfl⟩, fun ⟨v, hvL, hv⟩ ↦ hvL (φ.injective hv ▸ huL)⟩
    rw [hdiff, Finset.sum_map]; exact Finset.sum_congr rfl fun u _ ↦ (hf_eq u).symm
  have hlower : ∀ s ∈ validSigns d, ∑ u ∈ L₀, f u ≤ signCost g s ∧
      (Function.Injective (fun j ↦ |g j|) → (∀ j, g j ≠ 0) →
        signCost g s ≤ ∑ u ∈ L₀, f u → s = s₀) := fun s hs ↦ by
    let B : Finset (Fin p) := Finset.univ.filter fun u : Fin p ↦ φ u ∉ falseSet s
    have hBc_sub : (Bᶜ).map φ ⊆ falseSet s := fun j hj ↦ by
      rcases Finset.mem_map.mp hj with ⟨u, hu, rfl⟩; simpa [B] using hu
    have hBc_card : (Bᶜ).card ≤ d / 2 := by
      simpa using (Finset.card_le_card hBc_sub).trans
        ((mem_validSigns_iff_card_falseSet_le hd s).mp hs)
    have hlB : l ≤ B.card := by
      have htot := Finset.card_add_card_compl B; rw [Fintype.card_fin] at htot; omega
    have hsdiff_card : (L₀ \ B).card ≤ (B \ L₀).card := by
      have h1 := Finset.card_sdiff_add_card_inter L₀ B
      have h2 := Finset.card_sdiff_add_card_inter B L₀
      rw [Finset.inter_comm B L₀] at h2
      have hL₀_c : L₀.card = l := by simp [L₀]
      omega
    have hB_map : B.map φ = negSet g \ falseSet s := by
      ext j; rw [Finset.mem_sdiff, ← hφ_univ]; constructor
      · rintro hj; rcases Finset.mem_map.mp hj with ⟨u, huB, rfl⟩
        exact ⟨Finset.mem_map_of_mem φ (Finset.mem_univ u), (Finset.mem_filter.mp huB).2⟩
      · rintro ⟨hj_map, hj_nf⟩; rcases Finset.mem_map.mp hj_map with ⟨u, _, rfl⟩
        exact Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hj_nf⟩, rfl⟩
    have hsum_B : ∑ u ∈ B, f u = ∑ j ∈ negSet g \ falseSet s, (g j) ^ 2 := by
      rw [← hB_map, Finset.sum_map]; exact Finset.sum_congr rfl fun u _ ↦ hf_eq u
    have hLB : ∑ u ∈ L₀, f u ≤ ∑ u ∈ B, f u ∧
        (Function.Injective (fun j ↦ |g j|) → (∀ j, g j ≠ 0) →
          ∑ u ∈ B, f u ≤ ∑ u ∈ L₀, f u → B = L₀) := by
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · have hL₀_emp : L₀ = ∅ := by ext u; simp [hmem_L₀]
        rw [hL₀_emp, Finset.sum_empty]
        refine ⟨Finset.sum_nonneg fun u _ ↦ sq_nonneg _, fun _ hnz hle ↦ ?_⟩
        by_contra hne; obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < f u₀ := (hf_eq u₀).symm ▸ sq_pos_of_ne_zero (hnz (φ u₀))
        linarith [Finset.single_le_sum (f := f) (fun u _ ↦ sq_nonneg (w (π u))) hu₀]
      · let u_max : Fin p := ⟨l - 1, by omega⟩
        have hle_c : ∀ u ∈ L₀ \ B, f u ≤ f u_max := fun u hu ↦
          hf_mono (show u.1 ≤ l - 1 by have := (hmem_L₀ u).mp (Finset.mem_sdiff.mp hu).1; omega)
        have hge_c : ∀ v ∈ B \ L₀, f u_max ≤ f v := fun v hv ↦
          hf_mono (show l - 1 ≤ v.1 by
            have := mt (hmem_L₀ v).mpr (Finset.mem_sdiff.mp hv).2; omega)
        have hs1 : ∑ u ∈ L₀ \ B, f u ≤ (L₀ \ B).card * f u_max := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hle_c
        have hs2 : (B \ L₀).card * f u_max ≤ ∑ v ∈ B \ L₀, f v := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hge_c
        have hcard_mul : ((L₀ \ B).card : ℝ) * f u_max ≤ ((B \ L₀).card : ℝ) * f u_max :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsdiff_card) (sq_nonneg _)
        have hsplit1 := (Finset.sum_inter_add_sum_sdiff L₀ B f).symm
        have hsplit2 := (Finset.sum_inter_add_sum_sdiff B L₀ f).symm
        rw [Finset.inter_comm B L₀] at hsplit2
        refine ⟨by linarith, fun hinj _ hle ↦ ?_⟩
        have hf_strict : StrictMono f := hf_mono.strictMono_of_injective fun u₁ u₂ hfu ↦
          π.injective (e.injective (hinj (by
            simpa [w, abs_abs] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hfu)))
        have hBL_emp : B \ L₀ = ∅ := by
          by_contra hne; obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hlt₀ : f u_max < f v₀ := hf_strict (show l - 1 < v₀.1 by
            have := mt (hmem_L₀ v₀).mpr (Finset.mem_sdiff.mp hv₀).2; omega)
          have hstrict : (B \ L₀).card * f u_max < ∑ v ∈ B \ L₀, f v := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum hge_c ⟨v₀, hv₀, hlt₀⟩
          linarith
        have hLB_emp : L₀ \ B = ∅ := Finset.card_eq_zero.mp
          (by rw [hBL_emp, Finset.card_empty] at hsdiff_card; omega)
        ext u; by_cases huL : u ∈ L₀ <;> by_cases huB : u ∈ B <;>
          simp_all [Finset.ext_iff, Finset.mem_sdiff]
    have hrem_nn := Finset.sum_nonneg fun j (_ : j ∈ falseSet s \ negSet g) ↦ sq_nonneg (g j)
    refine ⟨hLB.1.trans (by rw [hsum_B, signCost_eq_sum_sdiff]; linarith),
      fun hinj hnz hle_cost ↦ ?_⟩
    rw [signCost_eq_sum_sdiff, ← hsum_B] at hle_cost
    have hB_eq_L₀ : B = L₀ := hLB.2 hinj hnz (by linarith)
    have hrem_zero : ∑ j ∈ falseSet s \ negSet g, (g j) ^ 2 = 0 := by linarith [hLB.1]
    have hfs_sub : falseSet s ⊆ negSet g := fun j hj ↦ by_contra fun hjn ↦
      absurd ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrem_zero j
        (Finset.mem_sdiff.mpr ⟨hj, hjn⟩)) (ne_of_gt (sq_pos_of_ne_zero (hnz j)))
    have hfs_eq : falseSet s = K := by
      ext j; constructor
      · intro hj; rcases Finset.mem_map.mp (hφ_univ.symm ▸ hfs_sub hj) with ⟨u, _, rfl⟩
        exact Finset.mem_map.mpr ⟨u, Finset.mem_compl.mpr (hB_eq_L₀ ▸ by simp [B, hj]), rfl⟩
      · intro hj; rcases Finset.mem_map.mp hj with ⟨u, huLc, rfl⟩
        simpa [B] using (hB_eq_L₀.symm ▸ Finset.mem_compl.mp huLc : u ∉ B)
    exact falseSet_eq_iff.mp (hfs_eq.trans hfs₀.symm)
  have hrow_eq : rowSignDistSq g = ∑ u ∈ L₀, f u := by
    rw [rowSignDistSq_eq_inf_pm_one hd1 g]
    change (validSigns d).inf' (validSigns_nonempty hd1) (signCost g) = ∑ u ∈ L₀, f u
    exact le_antisymm ((Finset.inf'_le (signCost g) hs₀_mem).trans_eq hs₀_cost)
      (Finset.le_inf' _ _ fun s hs ↦ (hlower s hs).1)
  exact ⟨hrow_eq.trans htarget.symm, fun hinj hnz ↦
    ⟨s₀, hs₀_mem, fun s hs hle ↦ (hlower s hs).2 hinj hnz (hrow_eq ▸ hle)⟩⟩
/-- Almost every standard Gaussian vector has distinct coordinate magnitudes and nonzero entries. -/
theorem ae_injective_abs_and_ne_zero (n : ℕ) :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1),
      Function.Injective (fun j ↦ |g j|) ∧ ∀ j : Fin n, g j ≠ 0 := by
  let μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hnz : ∀ j : Fin n, ∀ᵐ g ∂μ, g j ≠ 0 := fun j ↦ by
    rw [ae_iff, show {g : Fin n → ℝ | ¬g j ≠ 0} =
        (Function.eval j : (Fin n → ℝ) → ℝ) ⁻¹' {(0 : ℝ)} by ext g; simp,
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).measure_preimage
        (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
    exact measure_singleton 0
  have hinj_pair : ∀ i j : Fin n, i ≠ j → ∀ᵐ g ∂μ, |g i| ≠ |g j| := fun i j hij ↦ by
    rw [ae_iff]; let E : Set (ℝ × ℝ) := {p | |p.1| = |p.2|}
    have hEm : MeasurableSet E := isClosed_eq (continuous_abs.comp continuous_fst)
      (continuous_abs.comp continuous_snd) |>.measurableSet
    rw [show {g : Fin n → ℝ | ¬|g i| ≠ |g j|} = (fun g ↦ (g i, g j)) ⁻¹' E by ext g; simp [E],
      (TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ gaussianReal 0 1)
        hij).measure_preimage hEm.nullMeasurableSet, Measure.prod_apply hEm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hEm)).mpr
      (Filter.Eventually.of_forall fun x ↦ measure_mono_null (fun y (hy : |x| = |y|) ↦ ?_)
        (measure_union_null (measure_singleton x) (measure_singleton (-x))))
    rcases abs_eq_abs.mp hy.symm with rfl | rfl <;> simp
  have hall_inj : ∀ᵐ g ∂μ, ∀ i j : Fin n, i ≠ j → |g i| ≠ |g j| :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      if hij : i = j then Filter.Eventually.of_forall fun _ h ↦ absurd hij h
      else (hinj_pair i j hij).mono fun _ h _ ↦ h
  exact (hall_inj.and (eventually_all.mpr hnz)).mono fun g ⟨hi, hz⟩ ↦
    ⟨fun i j h ↦ by_contra fun hij ↦ hi i j hij h, hz⟩
/-- Second-order integrability (`MemLp ... 2`) of each squared Gaussian coordinate. -/
theorem memLp_eval_sq_pi_gaussianReal (n : ℕ) (j : Fin n) :
    MemLp (fun g : Fin n → ℝ ↦ (g j) ^ 2) 2 (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  have h1d : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h4 := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by omega : 4 ≠ 0)
    rwa [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ ‖id x‖ ^ 4 by
      ext x; rw [id_eq, Real.norm_eq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]]
  exact h1d.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j)
private lemma memLp_sum_sq_pi_gaussianReal (n : ℕ) :
    MemLp (fun g : Fin n → ℝ ↦ ∑ j : Fin n, (g j) ^ 2) 2
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  suffices ∀ s : Finset (Fin n), MemLp (fun g : Fin n → ℝ ↦ ∑ j ∈ s, (g j) ^ 2) 2
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) from this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simpa [Finset.sum_insert ha, Pi.add_def] using
      (memLp_eval_sq_pi_gaussianReal n a).add ih
/-- Square-integrability of `rowSignDistSq` under the product standard Gaussian measure. -/
theorem memLp_rowSignDistSq (d : ℕ) :
    MemLp (rowSignDistSq (d := d)) 2 (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show (rowSignDistSq : (Fin 0 → ℝ) → ℝ) = 0 by ext g; simp [rowSignDistSq]]; exact MemLp.zero
  · refine (memLp_sum_sq_pi_gaussianReal d).mono' measurable_rowSignDistSq.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (rowSignDistSq_nonneg g)]; exact rowSignDistSq_le_sum_sq hd g
/-- Integrability of `rowSignDistSq` under the product standard Gaussian measure. -/
theorem integrable_rowSignDistSq (d : ℕ) :
    Integrable (rowSignDistSq (d := d)) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
  (memLp_rowSignDistSq d).integrable one_le_two
private def flipVec {d : ℕ} (ε : Fin d → Bool) (g : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ if ε j then -g j else g j
private lemma measurePreserving_flipVec {d : ℕ} (ε : Fin d → Bool) :
    MeasurePreserving (flipVec ε) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have h1d : ∀ b : Bool, MeasurePreserving (fun x : ℝ ↦ if b then -x else x)
      (gaussianReal 0 1) (gaussianReal 0 1) := fun b ↦ by
    cases b
    · exact MeasurePreserving.id (gaussianReal 0 1)
    · exact ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  exact MeasureTheory.measurePreserving_pi _ _ fun j ↦ h1d (ε j)
/-- Pushforward integral identity along a measure-preserving map. -/
theorem integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} {φ : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hφ : Measurable φ) :
    ∫ x, φ (f x) ∂μ = ∫ y, φ y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hφ.aestronglyMeasurable]
/-- Integrability of a finite sum of real-valued integrable functions. -/
theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simpa [Finset.sum_insert ha, Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Linearity of the Bochner integral over a `Finset`. -/
theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
/-- Exact odd-width Gaussian expectation of `rowSignDistSq` as a binomial-weighted average of
sorted-magnitude second moments `orderStatSqMoment l d`. -/
theorem integral_rowSignDistSq_eq_sum_orderStatSqMoment {d : ℕ} (hd : Odd d) :
    ∫ g : Fin d → ℝ, rowSignDistSq g ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∑ l ∈ Finset.Icc 1 ((d + 1) / 2),
        (Nat.choose d ((d + 1) / 2 - l) : ℝ) * orderStatSqMoment l d) / (2 : ℝ) ^ d := by
  let μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hd_eq : 2 * (d / 2) + 1 = d := by obtain ⟨k, rfl⟩ := hd; omega
  have hflip_int : ∀ ε : Fin d → Bool,
      ∫ g, rowSignDistSq g ∂μ = ∫ g, rowSignDistSq (flipVec ε g) ∂μ := fun ε ↦
    (integral_comp_of_measurePreserving (measurePreserving_flipVec ε)
      measurable_rowSignDistSq).symm
  have havg : ∫ g, rowSignDistSq g ∂μ =
      (∫ g, (∑ ε : Fin d → Bool, rowSignDistSq (flipVec ε g)) ∂μ) / (2 : ℝ) ^ d := by
    have hint : ∀ ε : Fin d → Bool, Integrable (fun g ↦ rowSignDistSq (flipVec ε g)) μ := fun ε ↦
      ((memLp_rowSignDistSq d).comp_measurePreserving (measurePreserving_flipVec ε)).integrable
        one_le_two
    rw [integral_finset_sum_real Finset.univ fun ε _ ↦ hint ε]
    simp_rw [← hflip_int]
    rw [show (∑ _ : Fin d → Bool, ∫ g, rowSignDistSq g ∂μ) =
      (2 : ℝ) ^ d * ∫ g, rowSignDistSq g ∂μ by simp [Finset.sum_const, Fintype.card_pi],
      mul_div_cancel_left₀ _ (by positivity)]
  rw [havg]; congr 1
  let setTerm : ∀ (l : ℕ) (A : Finset (Fin d)), A.card = d / 2 + l → (Fin d → ℝ) → ℝ :=
    fun l A hA g ↦ ∑ r : Fin l,
      (TauCeti.orderStatistic ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_left l (d / 2))⟩
        (fun u ↦ |g (A.orderEmbOfFin hA u)|)) ^ 2
  have hae_sum : ∀ᵐ g ∂μ, (∑ ε : Fin d → Bool, rowSignDistSq (flipVec ε g)) =
      ∑ l ∈ Finset.Icc 1 ((d + 1) / 2),
        ∑ A : (Finset.univ : Finset (Fin d)).powersetCard (d / 2 + l),
          setTerm l A.1 (Finset.mem_powersetCard.mp A.2).2 g := by
    refine (ae_injective_abs_and_ne_zero d).mono fun g ⟨_, hnz⟩ ↦ ?_
    have hmem_neg : ∀ (ε : Fin d → Bool) (j : Fin d),
        j ∈ negSet (flipVec ε g) ↔ (if ε j then -g j else g j) < 0 := fun _ _ ↦ by
      rw [negSet, Finset.mem_filter]; simp [flipVec]
    let Φ : (Fin d → Bool) ≃ Finset (Fin d) :=
      { toFun := fun ε ↦ negSet (flipVec ε g)
        invFun := fun A j ↦ if j ∈ A then decide (0 < g j) else !decide (0 < g j)
        left_inv := fun ε ↦ funext fun j ↦ by
          by_cases hneg : j ∈ negSet (flipVec ε g) <;> simp only [hneg, ↓reduceIte] <;>
            rw [hmem_neg] at hneg
          · cases hε : ε j <;> simp only [hε, ↓reduceIte, Bool.false_eq_true] at hneg ⊢
            · exact decide_eq_false (by linarith)
            · exact decide_eq_true (by linarith)
          · rcases lt_or_gt_of_ne (hnz j) with hlt | hgt <;> cases hε : ε j <;>
              simp only [hε, ↓reduceIte, Bool.false_eq_true] at hneg ⊢
            · linarith
            · simp [not_lt.mpr hlt.le]
            · simp [hgt]
            · linarith
        right_inv := fun A ↦ by
          ext j; rw [hmem_neg]; by_cases hjA : j ∈ A <;> simp only [hjA, ↓reduceIte] <;>
            rcases lt_or_gt_of_ne (hnz j) with hlt | hgt
          · simp [not_lt.mpr hlt.le, hlt]
          · simp [hgt, neg_lt_zero.mpr hgt]
          · simp [not_lt.mpr hlt.le]
          · simp [hgt, hgt.le] }
    let G_A : Finset (Fin d) → ℝ := fun A ↦
      if h : d / 2 + 1 ≤ A.card then setTerm (A.card - d / 2) A (by omega) g else 0
    have hterm_Φ : ∀ ε : Fin d → Bool, rowSignDistSq (flipVec ε g) = G_A (Φ ε) := fun ε ↦ by
      simp only [G_A]; split_ifs with h
      · have hcard : (negSet (flipVec ε g)).card = d / 2 + ((Φ ε).card - d / 2) := by
          change (Φ ε).card = _; omega
        rw [(min_and_unique_of_card_neg_eq hd hcard).1]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show (fun u ↦ |flipVec ε g ((negSet (flipVec ε g)).orderEmbOfFin hcard u)|) =
          fun u ↦ |g ((Φ ε).orderEmbOfFin _ u)| by
          ext u; simp only [flipVec, Φ]; cases ε _ <;> simp]
      · exact rowSignDistSq_eq_zero_of_card_neg_le hd (by change (Φ ε).card ≤ d / 2; omega)
    simp_rw [hterm_Φ]; rw [Equiv.sum_comp Φ G_A]
    have hpart : (∑ A : Finset (Fin d), G_A A) = ∑ l ∈ Finset.Icc 1 ((d + 1) / 2),
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2 + l), G_A A := by
      rw [← Finset.sum_biUnion]; swap
      · intro l₁ _ l₂ _ hne
        exact Finset.disjoint_iff_ne.mpr fun A h1 B h2 hAB ↦ hne (by
          have c1 := (Finset.mem_powersetCard.mp h1).2
          have c2 := (Finset.mem_powersetCard.mp h2).2; subst hAB; omega)
      · symm; refine Finset.sum_subset (Finset.subset_univ _) fun A _ hnot ↦ ?_
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, not_exists, not_and, G_A] at hnot ⊢
        have hle : A.card ≤ d := by simpa using Finset.card_le_univ A
        split_ifs with h
        · exfalso; exact hnot (A.card - d / 2) ⟨by omega, by omega⟩ (by omega)
        · rfl
    rw [hpart]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← Finset.sum_coe_sort]
    have haux : ∀ (B : Finset (Fin d)) (l₁ l₂ : ℕ) (heq : l₁ = l₂)
        (h1 : B.card = d / 2 + l₁) (h2 : B.card = d / 2 + l₂),
        setTerm l₁ B h1 g = setTerm l₂ B h2 g := by rintro B l₁ _ rfl _ _; rfl
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hcard := (Finset.mem_powersetCard.mp A.2).2
    have hge : d / 2 + 1 ≤ A.1.card := by have := (Finset.mem_Icc.mp hl).1; omega
    dsimp only [G_A]; split_ifs
    exact haux A.1 (A.1.card - d / 2) l (by omega) _ _
  rw [integral_congr_ae hae_sum]
  have hmeas_ord : ∀ l : ℕ, Measurable (fun w : Fin (d / 2 + l) → ℝ ↦ ∑ r : Fin l,
      (TauCeti.orderStatistic ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_left l (d / 2))⟩
        (fun u ↦ |w u|)) ^ 2) := fun l ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦
      ((TauCeti.measurable_orderStatistic _).comp
        (by fun_prop : Measurable fun w : Fin (d / 2 + l) → ℝ ↦ fun u ↦ |w u|)).pow_const 2
  have hint_set : ∀ (l : ℕ) (A : Finset (Fin d)) (hA : A.card = d / 2 + l),
      Integrable (setTerm l A hA) μ := fun l A hA ↦ by
    refine (memLp_sum_sq_pi_gaussianReal d).integrable one_le_two |>.mono'
      (((hmeas_ord l).comp (by fun_prop : Measurable fun g : Fin d → ℝ ↦
        fun u ↦ g (A.orderEmbOfFin hA u))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    let π := Tuple.sort (fun u : Fin (d / 2 + l) ↦ |g (A.orderEmbOfFin hA u)|)
    let ψ : Fin l ↪ Fin d :=
      ((Fin.castLEEmb (Nat.le_add_left l (d / 2))).trans π.toEmbedding).trans
        (A.orderEmbOfFin hA).toEmbedding
    refine (le_of_eq ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map ψ))
        fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [TauCeti.orderStatistic_def]; simp [ψ, Fin.castLE, sq_abs]; rfl
  rw [integral_finset_sum_real _ fun l _ ↦
    integrable_finset_sum_real _ fun A _ ↦ hint_set l A.1 (Finset.mem_powersetCard.mp A.2).2]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [integral_finset_sum_real _ fun A _ ↦ hint_set l A.1 (Finset.mem_powersetCard.mp A.2).2]
  have heach : ∀ A : (Finset.univ : Finset (Fin d)).powersetCard (d / 2 + l),
      ∫ g, setTerm l A.1 (Finset.mem_powersetCard.mp A.2).2 g ∂μ = orderStatSqMoment l d :=
    fun A ↦ by
      rw [orderStatSqMoment_def]
      exact integral_comp_of_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin d ↦ gaussianReal 0 1)
        (A.1.orderEmbOfFin (Finset.mem_powersetCard.mp A.2).2).toEmbedding) (hmeas_ord l)
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1
  have hle_d : d / 2 + l ≤ d := by have := (Finset.mem_Icc.mp hl).2; omega
  rw [← Nat.choose_symm hle_d, show d - (d / 2 + l) = (d + 1) / 2 - l by omega]

private def firstSat {d : ℕ} {α : Type*} : ∀ n : ℕ, (Fin n → (Fin d → ℝ) → Bool) →
    (Fin n → α) → α → (Fin d → ℝ) → α
  | 0, _, _, dflt, _ => dflt
  | n + 1, P, val, dflt, g =>
      if P 0 g then val 0 else firstSat n (fun i ↦ P i.succ) (fun i ↦ val i.succ) dflt g
private lemma firstSat_spec {d : ℕ} {α : Type*} : ∀ (n : ℕ) (P : Fin n → (Fin d → ℝ) → Bool)
    (val : Fin n → α) (dflt : α) (g : Fin d → ℝ),
    (∃ i : Fin n, P i g = true) → ∃ i : Fin n, firstSat n P val dflt g = val i ∧ P i g = true
  | 0, _, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, P, val, dflt, g, ⟨i, hi⟩ => by
      simp only [firstSat]; cases h0 : P 0 g
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hi' : ∃ j : Fin n, P j.succ g = true :=
          Fin.cases (fun h ↦ by rw [h0] at h; cases h) (fun j hj ↦ ⟨j, hj⟩) i hi
        rcases firstSat_spec n (fun j ↦ P j.succ) (fun j ↦ val j.succ) dflt g hi' with
          ⟨j, hj_eq, hj_P⟩
        exact ⟨j.succ, hj_eq, hj_P⟩
      · exact ⟨0, rfl, h0⟩
private lemma measurable_firstSat_real {d : ℕ} : ∀ (n : ℕ) (P : Fin n → (Fin d → ℝ) → Bool)
    (val : Fin n → (Fin d → ℝ) → ℝ) (dflt : (Fin d → ℝ) → ℝ),
    (∀ i, MeasurableSet {g | P i g = true}) → (∀ i, Measurable (val i)) → Measurable dflt →
    Measurable (fun g ↦ firstSat n P (fun i ↦ val i g) (dflt g) g)
  | 0, _, _, _, _, _, hdflt => hdflt
  | n + 1, P, val, dflt, hP, hval, hdflt => by
      have hfn : (fun g ↦ firstSat (n + 1) P (fun i ↦ val i g) (dflt g) g) =
          fun g ↦ if P 0 g = true then val 0 g else
            firstSat n (fun i ↦ P i.succ) (fun i ↦ val i.succ g) (dflt g) g := by
        ext g; simp only [firstSat]
      rw [hfn]; exact Measurable.ite (hP 0) (hval 0) (measurable_firstSat_real n (fun i ↦ P i.succ)
        (fun i ↦ val i.succ) dflt (fun i ↦ hP i.succ) (fun i ↦ hval i.succ) hdflt)
private noncomputable def pickValidSign {d : ℕ} (g : Fin d → ℝ) : Fin d → Bool :=
  let e := Fintype.equivFin (Fin d → Bool)
  firstSat (Fintype.card (Fin d → Bool))
    (fun i g' ↦ decide (e.symm i ∈ validSigns d ∧ signCost g' (e.symm i) ≤ rowSignDistSq g'))
    (fun i ↦ e.symm i) (fun _ ↦ true) g
private lemma pickValidSign_spec {d : ℕ} (hd : 1 ≤ d) (g : Fin d → ℝ) :
    pickValidSign g ∈ validSigns d ∧ signCost g (pickValidSign g) ≤ rowSignDistSq g := by
  let e := Fintype.equivFin (Fin d → Bool)
  obtain ⟨s, hs_mem, hs_eq⟩ := (validSigns d).exists_mem_eq_inf' (validSigns_nonempty hd)
    (signCost g)
  have hrow : rowSignDistSq g = signCost g s := (rowSignDistSq_eq_inf_pm_one hd g).trans hs_eq
  rcases firstSat_spec (Fintype.card (Fin d → Bool))
    (fun i g' ↦ decide (e.symm i ∈ validSigns d ∧ signCost g' (e.symm i) ≤ rowSignDistSq g'))
    (fun i ↦ e.symm i) (fun _ ↦ true) g ⟨e s, by simp [hs_mem, hrow]⟩ with ⟨i, hi_eq, hi_P⟩
  change firstSat _ _ _ _ g ∈ _ ∧ signCost g (firstSat _ _ _ _ g) ≤ _
  rw [hi_eq]; exact of_decide_eq_true hi_P
private noncomputable def rowStep {d : ℕ} (η : ℝ) (g : Fin d → ℝ) : ℝ :=
  min 1 (|η| / (2 * ∑ k : Fin d, |g k| + (d : ℝ) + 1))
private lemma rowStep_pos {d : ℕ} {η : ℝ} (hη : 0 < η) (g : Fin d → ℝ) : 0 < rowStep η g :=
  lt_min zero_lt_one (div_pos (abs_pos.mpr hη.ne') (by positivity))
private lemma sum_err_rowStep_le {d : ℕ} {η : ℝ} (hη : 0 < η) (g : Fin d → ℝ) :
    ∑ j : Fin d, (2 * |g j| * rowStep η g + rowStep η g ^ 2) ≤ η := by
  let δ := rowStep η g
  have hδ0 : 0 ≤ δ := (rowStep_pos hη g).le; have hδ1 : δ ≤ 1 := min_le_left _ _
  have hden : 0 < 2 * ∑ k : Fin d, |g k| + (d : ℝ) + 1 := by positivity
  have hδ2 : δ ≤ η / (2 * ∑ k : Fin d, |g k| + (d : ℝ) + 1) := by simp [δ, rowStep, abs_of_pos hη]
  calc ∑ j : Fin d, (2 * |g j| * δ + δ ^ 2)
      ≤ ∑ j : Fin d, (2 * |g j| * δ + δ) := Finset.sum_le_sum fun j _ ↦ by nlinarith
    _ = (2 * ∑ j : Fin d, |g j| + (d : ℝ)) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (2 * ∑ j : Fin d, |g j| + (d : ℝ) + 1) *
          (η / (2 * ∑ j : Fin d, |g j| + (d : ℝ) + 1)) := by
        nlinarith [mul_le_mul_of_nonneg_left hδ2 hden.le]
    _ = η := mul_div_cancel₀ η hden.ne'
/-- Measurable approximate row-projection map `optRowQ η g` into the positive majority-sign locus
whose squared Euclidean error exceeds `rowSignDistSq g` by at most `η` everywhere and commutes
with coordinate permutations almost everywhere under the standard Gaussian measure. -/
noncomputable def optRowQ {d : ℕ} (η : ℝ) (g : Fin d → ℝ) : Fin d → ℝ :=
  perturbRow (pickValidSign g) (rowStep η g) g
/-- Measurability of `optRowQ η` on `Fin d → ℝ`. -/
theorem measurable_optRowQ {d : ℕ} (η : ℝ) : Measurable (optRowQ (d := d) η) := by
  rw [measurable_pi_iff]; intro j; let e := Fintype.equivFin (Fin d → Bool)
  have hstep_cont : Continuous (rowStep (d := d) η) := continuous_const.min
    (continuous_const.div (by fun_prop : Continuous fun g : Fin d → ℝ ↦
      2 * ∑ k : Fin d, |g k| + (d : ℝ) + 1) fun _ ↦ by positivity)
  have hfn : (fun g : Fin d → ℝ ↦ optRowQ η g j) = fun g ↦ firstSat (Fintype.card (Fin d → Bool))
      (fun i g' ↦ decide (e.symm i ∈ validSigns d ∧ signCost g' (e.symm i) ≤ rowSignDistSq g'))
      (fun i ↦ perturbRow (e.symm i) (rowStep η g) g j)
      (perturbRow (fun _ ↦ true) (rowStep η g) g j) g := by
    ext g
    have : ∀ (n : ℕ) (P : Fin n → (Fin d → ℝ) → Bool) (val : Fin n → Fin d → Bool),
        perturbRow (firstSat n P val (fun _ ↦ true) g) (rowStep η g) g j =
          firstSat n P (fun i ↦ perturbRow (val i) (rowStep η g) g j)
            (perturbRow (fun _ ↦ true) (rowStep η g) g j) g := fun n P val ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp only [firstSat]; cases P 0 g; exacts [ih _ _, rfl]
    exact this _ _ _
  rw [hfn]; refine measurable_firstSat_real _ _
    (fun i g' ↦ perturbRow (e.symm i) (rowStep η g') g' j)
    (fun g' ↦ perturbRow (fun _ ↦ true) (rowStep η g') g' j) (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · rw [show {g : Fin d → ℝ |
        decide (e.symm i ∈ validSigns d ∧ signCost g (e.symm i) ≤ rowSignDistSq g) = true} =
      {g | e.symm i ∈ validSigns d} ∩ {g | signCost g (e.symm i) ≤ rowSignDistSq g} by
        ext g; simp]
    exact (MeasurableSet.const _).inter
      (isClosed_le (by dsimp only [signCost]; fun_prop) continuous_rowSignDistSq).measurableSet
  · dsimp only [perturbRow]; cases e.symm i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      fun_prop
  · dsimp only [perturbRow]; simp only [↓reduceIte]; fun_prop
/-- Every image `optRowQ η g` for `1 ≤ d` and `0 < η` has majority-sign equal to `1`. -/
theorem sign_sum_sign_optRowQ {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) (g : Fin d → ℝ) :
    Real.sign (∑ j : Fin d, Real.sign (optRowQ η g j)) = 1 :=
  sign_sum_sign_perturbRow (pickValidSign_spec hd g).1 (rowStep_pos hη g) g
/-- Pointwise rowwise error bound `∑ j, (g j - optRowQ η g j)^2 ≤ rowSignDistSq g + η`. -/
theorem sum_sq_sub_optRowQ_le {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) (g : Fin d → ℝ) :
    ∑ j : Fin d, (g j - optRowQ η g j) ^ 2 ≤ rowSignDistSq g + η :=
  (Finset.sum_le_sum fun j _ ↦
    sq_sub_perturbRow_le (pickValidSign g) (rowStep_pos hη g) g j).trans
    (Finset.sum_add_distrib.trans_le
      (add_le_add (pickValidSign_spec hd g).2 (sum_err_rowStep_le hη g)))
/-- Coordinatewise quadratic bound `(g j - optRowQ η g j)^2 ≤ (g j)^2 + η`. -/
theorem sq_sub_optRowQ_le {d : ℕ} {η : ℝ} (hη : 0 < η) (g : Fin d → ℝ) (j : Fin d) :
    (g j - optRowQ η g j) ^ 2 ≤ (g j) ^ 2 + η := by
  have h1 := sq_sub_perturbRow_le (pickValidSign g) (rowStep_pos hη g) g j
  have h2 := max_neg_pm_mul_sq_le (pickValidSign g j) (g j)
  have hpos := rowStep_pos hη g
  have h3 := Finset.single_le_sum (f := fun k ↦ 2 * |g k| * rowStep η g + rowStep η g ^ 2)
    (fun k _ ↦ by positivity) (Finset.mem_univ j)
  have h4 := sum_err_rowStep_le hη g
  change (g j - perturbRow (pickValidSign g) (rowStep η g) g j) ^ 2 ≤ _; linarith
/-- Square-integrability of `(g j - optRowQ η g j)^2` under the standard Gaussian measure. -/
theorem memLp_sq_sub_optRowQ {d : ℕ} {η : ℝ} (hη : 0 < η) (j : Fin d) :
    MemLp (fun g : Fin d → ℝ ↦ (g j - optRowQ η g j) ^ 2) 2
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hmeas := ((measurable_pi_apply j).sub
    ((measurable_pi_iff.mp (measurable_optRowQ (d := d) η)) j)).pow_const 2
  refine ((memLp_eval_sq_pi_gaussianReal d j).add (memLp_const η)).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_sub_optRowQ_le hη g j
/-- Integrability of `(g j - optRowQ η g j)^2` under the product standard Gaussian measure. -/
theorem integrable_sq_sub_optRowQ {d : ℕ} {η : ℝ} (hη : 0 < η) (j : Fin d) :
    Integrable (fun g : Fin d → ℝ ↦ (g j - optRowQ η g j) ^ 2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
  (memLp_sq_sub_optRowQ hη j).integrable one_le_two
/-- Column-exchange symmetry in Gaussian expectation for `optRowQ` when `d` is odd. -/
theorem integral_sq_sub_optRowQ_eq {d : ℕ} (hd : Odd d) (η : ℝ) (j₁ j₂ : Fin d) :
    ∫ g : Fin d → ℝ, (g j₁ - optRowQ η g j₁) ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ g : Fin d → ℝ, (g j₂ - optRowQ η g j₂) ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  let σ : Equiv.Perm (Fin d) := Equiv.swap j₁ j₂
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin d ↦ gaussianReal 0 1) σ.toEmbedding
  have hmeas : Measurable (fun g : Fin d → ℝ ↦ (g j₁ - optRowQ η g j₁) ^ 2) :=
    ((measurable_pi_apply j₁).sub
      ((measurable_pi_iff.mp (measurable_optRowQ (d := d) η)) j₁)).pow_const 2
  rw [← integral_comp_of_measurePreserving (φ := fun g ↦ (g j₁ - optRowQ η g j₁) ^ 2) hmp hmeas]
  refine integral_congr_ae ((ae_injective_abs_and_ne_zero d).mono fun g ⟨hinj, hnz⟩ ↦ ?_)
  change (g (σ j₁) - optRowQ η (g ∘ σ) j₁) ^ 2 = (g j₂ - optRowQ η g j₂) ^ 2
  have hσj : σ j₁ = j₂ := Equiv.swap_apply_left j₁ j₂
  have hstep_eq : rowStep η (g ∘ σ) = rowStep η g := by
    simp only [rowStep, Function.comp_apply, Equiv.sum_comp σ fun k ↦ |g k|]
  have hs_eq : pickValidSign (g ∘ σ) = pickValidSign g ∘ σ := by
    have hcost_perm : ∀ s : Fin d → Bool, signCost (g ∘ σ) (s ∘ σ) = signCost g s := fun s ↦
      Equiv.sum_comp σ fun j ↦ (max (-(if s j then (1 : ℝ) else -1) * g j) 0) ^ 2
    have h1 := pickValidSign_spec hd1 (g ∘ σ); have h2 := pickValidSign_spec hd1 g
    have h2_mem : pickValidSign g ∘ σ ∈ validSigns d := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((Finset.mem_filter.mp h2.1).2).trans_eq
        (Equiv.sum_comp σ fun j ↦ if pickValidSign g j then (1 : ℝ) else -1).symm⟩
    have h2_cost : signCost (g ∘ σ) (pickValidSign g ∘ σ) ≤ rowSignDistSq (g ∘ σ) := by
      rw [hcost_perm, rowSignDistSq_comp_perm]; exact h2.2
    have hinj' : Function.Injective (fun j ↦ |(g ∘ σ) j|) := hinj.comp σ.injective
    have hnz' : ∀ j, (g ∘ σ) j ≠ 0 := fun j ↦ hnz (σ j)
    by_cases hcard : (negSet (g ∘ σ)).card ≤ d / 2
    · rw [unique_min_of_card_neg_le hd hcard hnz' h1.2,
        unique_min_of_card_neg_le hd hcard hnz' h2_cost]
    · have hcard_eq : (negSet (g ∘ σ)).card = d / 2 + ((negSet (g ∘ σ)).card - d / 2) := by omega
      obtain ⟨s₀, _, huniq⟩ := (min_and_unique_of_card_neg_eq hd hcard_eq).2 hinj' hnz'
      rw [huniq _ h1.1 h1.2, huniq _ h2_mem h2_cost]
  have hopt_eq : optRowQ η (g ∘ σ) j₁ = optRowQ η g j₂ := by
    simp only [optRowQ, hs_eq, hstep_eq, perturbRow, Function.comp_apply, hσj]
  rw [hσj, hopt_eq]
/-- Existence of a measurable approximate row-projection map satisfying sign feasibility, rowwise
and coordinatewise error bounds, and column-exchange symmetry in Gaussian expectation. -/
theorem exists_measurable_optRowQ {d : ℕ} (hd : Odd d) {η : ℝ} (hη : 0 < η) :
    ∃ q : (Fin d → ℝ) → (Fin d → ℝ), Measurable q ∧
      (∀ g, Real.sign (∑ j : Fin d, Real.sign (q g j)) = 1) ∧
      (∀ g, ∑ j : Fin d, (g j - q g j) ^ 2 ≤ rowSignDistSq g + η) ∧
      (∀ g j, (g j - q g j) ^ 2 ≤ (g j) ^ 2 + η) ∧
      (∀ j₁ j₂ : Fin d,
        ∫ g, (g j₁ - q g j₁) ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
          ∫ g, (g j₂ - q g j₂) ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  exact ⟨optRowQ η, measurable_optRowQ η, sign_sum_sign_optRowQ hd1 hη,
    sum_sq_sub_optRowQ_le hd1 hη, sq_sub_optRowQ_le hη, integral_sq_sub_optRowQ_eq hd η⟩
/-! ### Closed-form one-dimensional integral for Gaussian order-statistic moments -/
end Papers.arxiv_2312_08244
