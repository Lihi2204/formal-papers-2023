module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "Refined
   Bohr inequality for functions in $\mathbb{C}^n$ and in complex Banach spaces",
   arXiv:2303.08855, https://arxiv.org/abs/2303.08855. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08855.PolydiskRefinedBohr

/-!
# Polydisk Bohr Counterexamples and Non-Vacuity Witnesses

This module provides concrete holomorphic witnesses on the open unit polydisk $\mathbb{D}^n$
illustrating the necessity of the quadratic-tail index shift, off-maximal coordinate bounds, and
norm-sum domination hypotheses in Section 2 of Sabir Ahammed and Molla Basir Ahamed
(`arXiv:2303.08855v1`), together with an intended-domain non-vacuity benchmark on the bidisk
$\mathbb{D}^2$.

## Main declarations

- `Papers.arxiv_2303_08855.errata_literal_gap_includes_m_gt_one`: counterexample showing that
  when $m = 1, N = 2$, the unshifted quadratic cutoff $t + 1 = 1 = m$ double-counts the leading
  homogeneous term and exceeds $1$.
- `Papers.arxiv_2303_08855.errata_off_max_coord_unbounded_gt_one`: counterexample showing that
  bounding only the maximal-coordinate component $f_0$ leaves off-maximal coordinates
  unconstrained even when $|a_l| = \|a\|$ for all $l$.
- `Papers.arxiv_2303_08855.errata_polydisk_unref_ap_norm_commute_gt_one`,
  `Papers.arxiv_2303_08855.errata_polydisk_gap_norm_commute_gt_one`,
  `Papers.arxiv_2303_08855.errata_polydisk_ap_norm_commute_gt_one`: counterexamples on
  $\mathbb{D}^2$ and $\mathbb{D}^3$ showing that coordinatewise Bohr bounds do not commute with
  $\max_l$ without single-coordinate dominance.
- `Papers.arxiv_2303_08855.nonvacuity_polydisk_bidisk_moebius`: joint satisfiability witness on
  $\mathbb{D}^2$ for the refined arithmetic-progression polydisk Bohr theorems.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.08855v1`), Section 2.

## Formalization notes

Documents the three formalization boundary conditions in Section 2 of `arXiv:2303.08855v1` with
explicit compiling witnesses on `Fin n → ℂ`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2303_08855

section CounterexamplesAndNonVacuity

private lemma iteratedDeriv_single_term {c : ℂ} {d : ℕ} (j : ℕ) :
    iteratedDeriv j (fun ζ : ℂ ↦ c * ζ ^ d) 0 / (j.factorial : ℂ) =
      if j = d then c else 0 := by
  have hsum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = d then c else 0) * ζ ^ n) (c * ζ ^ d) := fun ζ _ ↦ by
    have h1 : HasSum (fun n : ℕ ↦ (if n = d then c else 0) * ζ ^ n)
        ((if d = d then c else 0) * ζ ^ d) :=
      hasSum_single d fun n hn ↦ by rw [ite_eq_right hn, zero_mul]
    simpa only [↓reduceIte] using h1
  exact Complex.taylorCoeffZero_def (fun ζ : ℂ ↦ c * ζ ^ d) j ▸
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum j

private lemma iteratedDeriv_affine_term {c₀ c₁ : ℂ} (j : ℕ) :
    iteratedDeriv j (fun ζ : ℂ ↦ c₀ + c₁ * ζ) 0 / (j.factorial : ℂ) =
      if j = 0 then c₀ else if j = 1 then c₁ else 0 := by
  let coeff : ℕ → ℂ := fun n ↦ if n = 0 then c₀ else if n = 1 then c₁ else 0
  have hsum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ coeff n * ζ ^ n) (c₀ + c₁ * ζ) := fun ζ _ ↦ by
    have h0 : HasSum (fun n : ℕ ↦ (if n = 0 then c₀ else 0) * ζ ^ n) c₀ := by
      have h : HasSum (fun n : ℕ ↦ (if n = 0 then c₀ else 0) * ζ ^ n)
          ((if (0 : ℕ) = 0 then c₀ else 0) * ζ ^ 0) :=
        hasSum_single 0 fun n hn ↦ by rw [ite_eq_right hn, zero_mul]
      simpa only [↓reduceIte, pow_zero, mul_one] using h
    have h1 : HasSum (fun n : ℕ ↦ (if n = 1 then c₁ else 0) * ζ ^ n) (c₁ * ζ) := by
      have h : HasSum (fun n : ℕ ↦ (if n = 1 then c₁ else 0) * ζ ^ n)
          ((if (1 : ℕ) = 1 then c₁ else 0) * ζ ^ 1) :=
        hasSum_single 1 fun n hn ↦ by rw [ite_eq_right hn, zero_mul]
      simpa only [↓reduceIte, pow_one] using h
    refine (h0.add h1).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [coeff]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [coeff]
      · simp [coeff, hn0, hn1]
  exact Complex.taylorCoeffZero_def (fun ζ : ℂ ↦ c₀ + c₁ * ζ) j ▸
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum j

/-- **Counterexample 1 (`errata_literal_gap_includes_m_gt_one`)**: for `n = 1`, `m = 1`, `N = 2`,
the holomorphic unit-disk self-map $f(z) = \frac{5}{6} z_0$ satisfies all hypotheses of Theorems
2.5 and 2.6 (holomorphicity, unit-disk self-map, convergent Taylor and gap expansions on
`Metric.ball 0 1`, `homogTaylorTerm f 0 = 0`, monomial leading coefficient with equal norms, equal
leading-degree coordinate norms, and `‖z₀‖ = ‖z‖ = bohrPolyRadius 2 1 = 3/5`), yet at
$z = \frac{3}{5}$ its literal printed functional `polydiskLiteralGapFunctional 1 2 f z` includes the
`s = 1` term in the quadratic tail (since `t + 1 = (2 - 1)/2 + 1 = 1 = m`) and strictly exceeds `1`
(`89 / 88 > 1`). -/
theorem errata_literal_gap_includes_m_gt_one :
    ∃ (f : (Fin 1 → ℂ) → (Fin 1 → ℂ)) (z : Fin 1 → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      z ∈ Metric.ball (0 : Fin 1 → ℂ) 1 ∧
      homogTaylorTerm f 0 = 0 ∧
      (∃ a : Fin 1 → ℂ, (∀ l : Fin 1, ‖a l‖ = ‖a‖) ∧
        ∀ (w : Fin 1 → ℂ) (l : Fin 1), homogTaylorTerm f 1 w l = a l * w l ^ 1) ∧
      (∀ l : Fin 1, ‖homogTaylorTerm f 1 z l‖ = ‖homogTaylorTerm f 1 z‖) ∧
      (∀ w ∈ Metric.ball (0 : Fin 1 → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f s w) (f w)) ∧
      (∀ w ∈ Metric.ball (0 : Fin 1 → ℂ) 1,
        HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + 2) w) (f w - homogTaylorTerm f 1 w)) ∧
      ‖z 0‖ = ‖z‖ ∧
      ‖z‖ = bohrPolyRadius 2 1 ∧
      1 < polydiskLiteralGapFunctional 1 2 f z := by
  let f : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun w _ ↦ ((5 / 6 : ℝ) : ℂ) * w 0
  let z : Fin 1 → ℂ := fun _ ↦ ((3 / 5 : ℝ) : ℂ)
  let a : Fin 1 → ℂ := fun _ ↦ ((5 / 6 : ℝ) : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun _ ↦ (differentiableOn_apply 0 _).const_mul _
  have hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro _
    have hw0 : ‖w 0‖ < 1 := (norm_le_pi_norm w 0).trans_lt (mem_ball_zero_iff.mp hw)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    nlinarith
  have h0 : (0 : Fin 1 → ℂ) ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := mem_ball_self one_pos
  have hterm : ∀ (w : Fin 1 → ℂ) (d : ℕ),
      homogTaylorTerm f d w = if d = 1 then f w else 0 := fun w d ↦ by
    ext l
    rw [homogTaylorTerm_pi_apply isOpen_ball h0 hf_diff d w l,
      ← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm isOpen_ball h0
        ((differentiableOn_apply 0 _).const_mul _ |>.congr fun _ _ ↦ rfl) w d]
    have hslice : (fun ζ : ℂ ↦ f (ζ • w) l) = fun ζ : ℂ ↦ (((5 / 6 : ℝ) : ℂ) * w 0) * ζ ^ 1 := by
      ext ζ; simp [f, smul_eq_mul]; ring
    rw [hslice, iteratedDeriv_single_term d]
    split_ifs with hd <;> rfl
  have hf0 : homogTaylorTerm f 0 = 0 := by ext w l; rw [hterm w 0, ite_eq_right (by omega)]; rfl
  have hz_norm : ‖z‖ = 3 / 5 := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    simp [z]
  have hz_ball : z ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    norm_num
  have hz0_eq : ‖z 0‖ = ‖z‖ := by
    rw [hz_norm]
    simp [z]
  have ha_norm : ‖a‖ = 5 / 6 := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    simp [a]
  have ha_eq : ∀ l : Fin 1, ‖a l‖ = ‖a‖ := fun l ↦ by
    rw [ha_norm]
    simp [a]
  have hm1_eq : ∀ (w : Fin 1 → ℂ) (l : Fin 1), homogTaylorTerm f 1 w l = a l * w l ^ 1 :=
    fun w l ↦ by
      rw [hterm w 1, ite_eq_left rfl, pow_one]
      have hl0 : l = 0 := Subsingleton.elim l 0
      subst hl0
      rfl
  have hf1_norm : ‖homogTaylorTerm f 1 z‖ = 1 / 2 := by
    rw [hterm z 1, ite_eq_left rfl, Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    simp only [f, z]
    norm_num [Complex.norm_real]
  have hf1_eq : ∀ l : Fin 1, ‖homogTaylorTerm f 1 z l‖ = ‖homogTaylorTerm f 1 z‖ := fun l ↦ by
    rw [hf1_norm, hterm z 1, ite_eq_left rfl]
    simp only [f, z]
    norm_num [Complex.norm_real]
  have hsum_full : ∀ w ∈ Metric.ball (0 : Fin 1 → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f s w) (f w) := fun w hw ↦
    (hf_diff.hasSum_iteratedFDeriv_ball hw).congr_fun fun s ↦ homogTaylorTerm_apply f s w
  have hsum_gap : ∀ w ∈ Metric.ball (0 : Fin 1 → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + 2) w) (f w - homogTaylorTerm f 1 w) := by
    intro w hw
    have htail := (hasSum_nat_add_iff' 2).mpr (hsum_full w hw)
    have hpref : ∑ s ∈ Finset.range 2, homogTaylorTerm f s w = homogTaylorTerm f 1 w := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, hf0, Pi.zero_apply, zero_add]
    rwa [hpref] at htail
  have hf2_zero : ∀ j : ℕ, homogTaylorTerm f (j + 2) z = 0 := fun j ↦ by
    rw [hterm z (j + 2), ite_eq_right (by omega)]
  refine ⟨f, z, hf_diff, hf_maps, hz_ball, hf0, ⟨a, ha_eq, hm1_eq⟩, hf1_eq, hsum_full,
    hsum_gap, hz0_eq, hz_norm.trans bohrPolyRadius_two_one.symm, ?_⟩
  rw [polydiskLiteralGapFunctional_def]
  simp only [show (2 - 1) / 2 = 0 from rfl, Nat.cast_zero, Real.sign_zero,
    Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, add_zero]
  have htsum_lin : (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖) = 0 := by
    have heq0 : (fun j : ℕ ↦ ‖homogTaylorTerm f (j + 2) z‖) = fun _ ↦ 0 := funext fun j ↦ by
      rw [hf2_zero j, norm_zero]
    rw [heq0, tsum_zero]
  have htsum_sq : (∑' j : ℕ, ‖homogTaylorTerm f (j + 1) z‖ ^ 2) = (1 / 2) ^ 2 := by
    have hsingle : (fun j : ℕ ↦ ‖homogTaylorTerm f (j + 1) z‖ ^ 2) =
        fun j : ℕ ↦ if j = 0 then (1 / 2 : ℝ) ^ 2 else 0 := by
      ext j
      rcases eq_or_ne j 0 with rfl | hj
      · rw [zero_add, hf1_norm, ite_eq_left rfl]
      · rw [ite_eq_right hj, hterm z (j + 1), ite_eq_right (by omega), norm_zero,
          zero_pow two_ne_zero]
    rw [hsingle, tsum_ite_eq]
  rw [htsum_lin, add_zero, htsum_sq, hz_norm, hf1_norm]
  norm_num

/-- **Counterexample 2 (`errata_off_max_coord_unbounded_gt_one`)**: for `n = 2`, `m = 0`, `N = 1`,
the holomorphic map `f(w) = (1/3, 1/3 + 4 w₀)` and leading coefficient vector `a = (1/3, 1/3)`
satisfy every hypothesis of Theorem 2.5 (`|a_l| = ‖a‖ = 1/3`, `homogTaylorTerm f 0 w l = a_l *
w_l ^ 0`, equal leading-degree coordinate norms at `z = (1/3, 0) ∈ Metric.ball 0 1`, convergent
Taylor and gap series on `Metric.ball 0 1`, `‖z₀‖ = ‖z‖ = bohrPolyRadius 1 0 = 1/3`, and `f₀ ≡
1/3` mapping `Metric.ball 0 1` into `Metric.closedBall 0 1`), yet because the off-maximal
coordinate `f₁` is not bounded by `1`, `polydiskRepairedGapFunctional 0 1 f z = 35 / 9 > 1`. -/
theorem errata_off_max_coord_unbounded_gt_one :
    ∃ (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (z : Fin 2 → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo (fun w ↦ f w 0) (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
      z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 ∧
      ‖z 0‖ = ‖z‖ ∧
      ‖z‖ = bohrPolyRadius 1 0 ∧
      (∃ a : Fin 2 → ℂ, (∀ l : Fin 2, ‖a l‖ = ‖a‖) ∧
        ∀ (w : Fin 2 → ℂ) (l : Fin 2), homogTaylorTerm f 0 w l = a l * w l ^ 0) ∧
      (∀ l : Fin 2, ‖homogTaylorTerm f 0 z l‖ = ‖homogTaylorTerm f 0 z‖) ∧
      (∀ w ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f s w) (f w)) ∧
      (∀ w ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + 1) w) (f w - homogTaylorTerm f 0 w)) ∧
      1 < polydiskRepairedGapFunctional 0 1 f z := by
  let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
    fun w ↦ ![((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ) + 4 * w 0]
  let z : Fin 2 → ℂ := ![((1 / 3 : ℝ) : ℂ), 0]
  let a : Fin 2 → ℂ := ![((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)]
  have hf_eq : f = fun w l ↦
      if l = 0 then ((1 / 3 : ℝ) : ℂ) else ((1 / 3 : ℝ) : ℂ) + 4 * w 0 := by
    ext w l
    fin_cases l <;> simp [f]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    rw [hf_eq]
    refine differentiableOn_pi.mpr fun l ↦ ?_
    by_cases hl : l = 0
    · simpa only [hl, ↓reduceIte] using differentiableOn_const _
    · simpa only [hl, ↓reduceIte] using
        ((differentiableOn_apply 0 _).const_mul 4).const_add ((1 / 3 : ℝ) : ℂ)
  have hmaps0 : Set.MapsTo (fun w ↦ f w 0) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    fun _ _ ↦ by
      rw [mem_closedBall_zero_iff]
      norm_num [f]
  have hz_norm : ‖z‖ = 1 / 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_) ?_
    · fin_cases l <;> simp [z]
    · simpa [z] using norm_le_pi_norm z 0
  have hz_ball : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    norm_num
  have hz0_eq : ‖z 0‖ = ‖z‖ := by
    rw [hz_norm]
    norm_num [z]
  have ha_norm : ‖a‖ = 1 / 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_) ?_
    · fin_cases l <;> simp [a]
    · simpa [a] using norm_le_pi_norm a 0
  have ha_eq : ∀ l : Fin 2, ‖a l‖ = ‖a‖ := fun l ↦ by
    rw [ha_norm]
    fin_cases l <;> simp [a]
  have hm0_eq : ∀ (w : Fin 2 → ℂ) (l : Fin 2), homogTaylorTerm f 0 w l = a l * w l ^ 0 :=
    fun w l ↦ by
      rw [homogTaylorTerm_zero, pow_zero, mul_one]
      fin_cases l <;> simp [f, a]
  have hf0_norm : ‖homogTaylorTerm f 0 z‖ = 1 / 3 := by
    rw [homogTaylorTerm_zero]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_) ?_
    · fin_cases l <;> simp [f]
    · simpa [f] using norm_le_pi_norm (f 0) 0
  have hf0_coord_eq : ∀ l : Fin 2, ‖homogTaylorTerm f 0 z l‖ = ‖homogTaylorTerm f 0 z‖ :=
    fun l ↦ by
      rw [hf0_norm, homogTaylorTerm_zero]
      fin_cases l <;> simp [f]
  have hsum_full : ∀ w ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f s w) (f w) := fun w hw ↦
    (hf_diff.hasSum_iteratedFDeriv_ball hw).congr_fun fun s ↦ homogTaylorTerm_apply f s w
  have hsum_gap : ∀ w ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + 1) w) (f w - homogTaylorTerm f 0 w) := by
    intro w hw
    have htail := (hasSum_nat_add_iff' 1).mpr (hsum_full w hw)
    simpa only [Finset.sum_range_one] using htail
  have h0 : (0 : Fin 2 → ℂ) ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := mem_ball_self one_pos
  have hterm_ge2 : ∀ d : ℕ, 2 ≤ d → homogTaylorTerm f d z = 0 := fun d hd ↦ by
    ext l
    rw [homogTaylorTerm_pi_apply isOpen_ball h0 hf_diff d z l,
      ← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm isOpen_ball h0
        ((differentiableOn_pi.mp hf_diff) l) z d]
    fin_cases l <;> dsimp
    · have hslice : (fun ζ : ℂ ↦ f (ζ • z) 0) = fun ζ : ℂ ↦ ((1 / 3 : ℝ) : ℂ) * ζ ^ 0 := by
        ext ζ; simp [f]
      rw [hslice, iteratedDeriv_single_term d, ite_eq_right (by omega)]
    · have hslice : (fun ζ : ℂ ↦ f (ζ • z) 1) =
          fun ζ : ℂ ↦ ((1 / 3 : ℝ) : ℂ) + (4 * z 0) * ζ := by
        ext ζ; simp [f, smul_eq_mul]; ring
      rw [hslice, iteratedDeriv_affine_term d, ite_eq_right (by omega),
        ite_eq_right (by omega)]
  have hterm1 : homogTaylorTerm f 1 z = ![0, ((4 / 3 : ℝ) : ℂ)] := by
    ext l
    rw [homogTaylorTerm_pi_apply isOpen_ball h0 hf_diff 1 z l,
      ← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm isOpen_ball h0
        ((differentiableOn_pi.mp hf_diff) l) z 1]
    fin_cases l <;> dsimp
    · have hslice : (fun ζ : ℂ ↦ f (ζ • z) 0) = fun ζ : ℂ ↦ ((1 / 3 : ℝ) : ℂ) * ζ ^ 0 := by
        ext ζ; simp [f]
      have h := iteratedDeriv_single_term (c := ((1 / 3 : ℝ) : ℂ)) (d := 0) 1
      rw [Nat.factorial_one] at h
      rw [hslice, h, ite_eq_right (by omega)]
    · have hslice : (fun ζ : ℂ ↦ f (ζ • z) 1) =
          fun ζ : ℂ ↦ ((1 / 3 : ℝ) : ℂ) + (4 * z 0) * ζ := by
        ext ζ; simp [f, smul_eq_mul]; ring
      have h := iteratedDeriv_affine_term (c₀ := ((1 / 3 : ℝ) : ℂ)) (c₁ := 4 * z 0) 1
      rw [Nat.factorial_one] at h
      rw [hslice, h, ite_eq_right one_ne_zero, ite_eq_left rfl]
      simp [z]
      ring
  have hf1_norm : ‖homogTaylorTerm f 1 z‖ = 4 / 3 := by
    rw [hterm1]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_) ?_
    · fin_cases l <;> simp; norm_num
    · simpa using norm_le_pi_norm (![(0 : ℂ), ((4 / 3 : ℝ) : ℂ)]) 1
  refine ⟨f, z, hf_diff, hmaps0, hz_ball, hz0_eq, hz_norm.trans bohrPolyRadius_one_zero.symm,
    ⟨a, ha_eq, hm0_eq⟩, hf0_coord_eq, hsum_full, hsum_gap, ?_⟩
  rw [polydiskRepairedGapFunctional_def, hf0_norm]
  have hlin : (∑' j : ℕ, ‖homogTaylorTerm f (j + 1) z‖) = 4 / 3 := by
    have heq : (fun j : ℕ ↦ ‖homogTaylorTerm f (j + 1) z‖) =
        fun j : ℕ ↦ if j = 0 then (4 / 3 : ℝ) else 0 := by
      ext j
      rcases eq_or_ne j 0 with rfl | hj
      · rw [zero_add, hf1_norm, ite_eq_left rfl]
      · rw [ite_eq_right hj, hterm_ge2 (j + 1) (by omega), norm_zero]
    rw [heq, tsum_ite_eq]
  have hsq : (∑' j : ℕ, ‖homogTaylorTerm f (j + 1) z‖ ^ 2) = (4 / 3) ^ 2 := by
    have heq : (fun j : ℕ ↦ ‖homogTaylorTerm f (j + 1) z‖ ^ 2) =
        fun j : ℕ ↦ if j = 0 then (4 / 3 : ℝ) ^ 2 else 0 := by
      ext j
      rcases eq_or_ne j 0 with rfl | hj
      · rw [zero_add, hf1_norm, ite_eq_left rfl]
      · rw [ite_eq_right hj, hterm_ge2 (j + 1) (by omega), norm_zero, zero_pow two_ne_zero]
    rw [heq, tsum_ite_eq]
  rw [hlin, hsq, hz_norm]
  norm_num

private lemma monomialCoord_homogTaylorTerm {n : ℕ} [NeZero n] (c : ℂ) (k : Fin n → ℕ)
    (w : Fin n → ℂ) (d : ℕ) (l : Fin n) :
    homogTaylorTerm (fun (u : Fin n → ℂ) (l' : Fin n) ↦ c * u 0 ^ k l') d w l =
      if d = k l then c * w 0 ^ k l else 0 := by
  have hf_diff : DifferentiableOn ℂ (fun (u : Fin n → ℂ) (l' : Fin n) ↦ c * u 0 ^ k l')
      (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun l' ↦ ((differentiableOn_apply 0 _).pow (k l')).const_mul _
  have hd_diff : DifferentiableOn ℂ (fun u : Fin n → ℂ ↦ c * u 0 ^ k l) (Metric.ball 0 1) :=
    ((differentiableOn_apply 0 _).pow (k l)).const_mul c
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  rw [homogTaylorTerm_pi_apply isOpen_ball h0 hf_diff d w l,
    ← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm isOpen_ball h0 hd_diff w d]
  have hslice : (fun ζ : ℂ ↦ c * (ζ • w) 0 ^ k l) = fun ζ : ℂ ↦ (c * w 0 ^ k l) * ζ ^ k l := by
    ext ζ; simp [smul_eq_mul, mul_pow]; ring
  rw [hslice, iteratedDeriv_single_term d]

private lemma unitMonomialTower_props (n : ℕ) [NeZero n] :
    let f : (Fin n → ℂ) → (Fin n → ℂ) := fun w l ↦ w 0 ^ (l.1 + 2)
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      (∀ (w : Fin n → ℂ) (d : ℕ) (l : Fin n),
        homogTaylorTerm f d w l = if d = l.1 + 2 then w 0 ^ (l.1 + 2) else 0) ∧
      homogTaylorTerm f 0 = 0 ∧
      (∀ z : Fin n → ℂ, homogTaylorTerm f 1 z = 0) ∧
      (∀ (z : Fin n → ℂ) (l : Fin n), ‖homogTaylorTerm f 1 z l‖ = ‖homogTaylorTerm f 1 z‖) ∧
      (∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f s w) (f w)) ∧
      (∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 1 + 1) w) (f w)) ∧
      (∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
        HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + 2) w) (f w - homogTaylorTerm f 1 w)) := by
  intro f
  have hf_eq : f = fun w l ↦ (1 : ℂ) * w 0 ^ (l.1 + 2) := by ext w l; simp [f]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun l ↦ (differentiableOn_apply 0 _).pow (l.1 + 2)
  have hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro l
    have hw0 : ‖w 0‖ < 1 := (norm_le_pi_norm w 0).trans_lt (mem_ball_zero_iff.mp hw)
    dsimp only [f]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg (w 0)) hw0 (by omega)
  have hterm : ∀ (w : Fin n → ℂ) (d : ℕ) (l : Fin n),
      homogTaylorTerm f d w l = if d = l.1 + 2 then w 0 ^ (l.1 + 2) else 0 := fun w d l ↦ by
    rw [hf_eq]
    have h1 := monomialCoord_homogTaylorTerm (1 : ℂ) (fun l' : Fin n ↦ l'.1 + 2) w d l
    rwa [one_mul] at h1
  have hf0 : homogTaylorTerm f 0 = 0 := by
    ext w l
    rw [hterm w 0 l, ite_eq_right (by omega)]
    simp only [Pi.zero_apply]
  have hf1_z : ∀ z : Fin n → ℂ, homogTaylorTerm f 1 z = 0 := fun z ↦ by
    ext l; rw [hterm z 1 l, ite_eq_right (by omega), Pi.zero_apply]
  have hf1_eq : ∀ (z : Fin n → ℂ) (l : Fin n),
      ‖homogTaylorTerm f 1 z l‖ = ‖homogTaylorTerm f 1 z‖ := fun z l ↦ by
    rw [hf1_z z]; simp only [Pi.zero_apply, norm_zero]
  have hsum_full : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f s w) (f w) := fun w hw ↦
    (hf_diff.hasSum_iteratedFDeriv_ball hw).congr_fun fun s ↦ homogTaylorTerm_apply f s w
  have hsum_ap : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 1 + 1) w) (f w) := fun w hw ↦ by
    have htail := (hasSum_nat_add_iff' 1).mpr (hsum_full w hw)
    rw [Finset.sum_range_one, hf0, Pi.zero_apply, sub_zero] at htail
    exact htail.congr_fun fun s ↦ by rw [mul_one]
  have hsum_gap : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + 2) w) (f w - homogTaylorTerm f 1 w) :=
    fun w hw ↦ by
      have htail := (hasSum_nat_add_iff' 2).mpr (hsum_full w hw)
      have hpref : ∑ s ∈ Finset.range 2, homogTaylorTerm f s w = homogTaylorTerm f 1 w := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hf0, Pi.zero_apply, zero_add]
      rwa [hpref] at htail
  exact ⟨hf_diff, hf_maps, hterm, hf0, hf1_z, hf1_eq, hsum_full, hsum_ap, hsum_gap⟩

private lemma unitMonomialTower_norm_term {n : ℕ} [NeZero n] (z : Fin n → ℂ) (d : ℕ) (l₀ : Fin n)
    (hdl₀ : d = l₀.1 + 2) :
    ‖homogTaylorTerm (fun (w : Fin n → ℂ) (l : Fin n) ↦ w 0 ^ (l.1 + 2)) d z‖ = ‖z 0‖ ^ d := by
  subst hdl₀
  obtain ⟨_, _, hterm, _, _, _, _, _, _⟩ := unitMonomialTower_props n
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ ?_) ?_
  · rw [hterm z (l₀.1 + 2) l]
    split_ifs with h
    · rw [norm_pow, ← h]
    · rw [norm_zero]; positivity
  · simpa only [hterm z (l₀.1 + 2) l₀, ↓reduceIte, norm_pow] using
      norm_le_pi_norm (homogTaylorTerm (fun (w : Fin n → ℂ) (l : Fin n) ↦ w 0 ^ (l.1 + 2))
        (l₀.1 + 2) z) l₀

/-- **Counterexample 3 (`errata_polydisk_unref_ap_norm_commute_gt_one`)**: for `n = 3`, `k = 1`,
`m = 1`, the holomorphic self-map `f(w) = (w₀^2, w₀^3, w₀^4)` satisfies every hypothesis of
Theorem 2.3 (`DifferentiableOn`, `Set.MapsTo` into `Metric.ball 0 1`, `homogTaylorTerm f 0 = 0`,
convergent arithmetic-progression Taylor expansion on `Metric.ball 0 1`, and equal coordinate norms
at degree `m = 1` at `z = (7/10, 0, 0) ∈ Metric.ball 0 1` with `‖z‖ = 7/10 < 1/√2 =
kpLacunaryRadius 1 1`) except single-coordinate dominance of higher-degree Taylor norms; yet the
unrefined polydisk sum `‖homogTaylorTerm f 1 z‖ + ∑' s, ‖homogTaylorTerm f (s + 2) z‖ =
10731 / 10000 > 1`. -/
theorem errata_polydisk_unref_ap_norm_commute_gt_one :
    ∃ (f : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (z : Fin 3 → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      z ∈ Metric.ball (0 : Fin 3 → ℂ) 1 ∧
      homogTaylorTerm f 0 = 0 ∧
      (∀ w ∈ Metric.ball (0 : Fin 3 → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 1 + 1) w) (f w)) ∧
      (∀ l : Fin 3, ‖homogTaylorTerm f 1 z l‖ = ‖homogTaylorTerm f 1 z‖) ∧
      ‖z‖ < kpLacunaryRadius 1 1 ∧
      1 < ‖homogTaylorTerm f 1 z‖ + ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * 1 + 1) z‖ := by
  let f : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun w l ↦ w 0 ^ (l.1 + 2)
  let z : Fin 3 → ℂ := ![((7 / 10 : ℝ) : ℂ), 0, 0]
  obtain ⟨hf_diff, hf_maps, hterm, hf0, hf1_z, hf1_eq, _, hsum_ap, _⟩ :=
    unitMonomialTower_props 3
  have hz_norm : ‖z‖ = 7 / 10 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_) ?_
    · fin_cases l <;> simp [z] <;> norm_num
    · simpa [z] using norm_le_pi_norm z 0
  have hz_ball : z ∈ Metric.ball (0 : Fin 3 → ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    norm_num
  have hkp_gt : 7 / 10 < kpLacunaryRadius 1 1 := by
    have hIoo := kpLacunaryRadius_mem_Ioo (k := 1) (m := 1) le_rfl le_rfl
    have hroot := kpLacunaryPoly_kpLacunaryRadius (k := 1) (m := 1) le_rfl le_rfl
    simp only [kpLacunaryPoly_apply, Nat.sub_self, mul_zero, pow_zero, mul_one] at hroot
    have hsq : kpLacunaryRadius 1 1 ^ 2 = 1 / 2 := by linarith
    nlinarith [hIoo.1]
  have h0_norm : ‖z 0‖ = 7 / 10 := by simp [z]
  have hterm2 : ‖homogTaylorTerm f 2 z‖ = (7 / 10 : ℝ) ^ 2 := by
    simpa only [f, h0_norm] using unitMonomialTower_norm_term z 2 (0 : Fin 3) rfl
  have hterm3 : ‖homogTaylorTerm f 3 z‖ = (7 / 10 : ℝ) ^ 3 := by
    simpa only [f, h0_norm] using unitMonomialTower_norm_term z 3 (1 : Fin 3) rfl
  have hterm4 : ‖homogTaylorTerm f 4 z‖ = (7 / 10 : ℝ) ^ 4 := by
    simpa only [f, h0_norm] using unitMonomialTower_norm_term z 4 (2 : Fin 3) rfl
  have hterm_ge5 : ∀ d : ℕ, 5 ≤ d → homogTaylorTerm f d z = 0 := fun d hd ↦ by
    ext l
    have hl : l.1 < 3 := l.2
    rw [hterm z d l, ite_eq_right (by omega), Pi.zero_apply]
  refine ⟨f, z, hf_diff, hf_maps, hz_ball, hf0, hsum_ap, hf1_eq z, hz_norm.symm ▸ hkp_gt, ?_⟩
  have htsum : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * 1 + 1) z‖) =
      ∑ s ∈ Finset.range 3, ‖homogTaylorTerm f (s + 2) z‖ := by
    have heq : (fun s : ℕ ↦ ‖homogTaylorTerm f ((s + 1) * 1 + 1) z‖) =
        fun s : ℕ ↦ ‖homogTaylorTerm f (s + 2) z‖ := by
      ext s; rw [mul_one, show s + 1 + 1 = s + 2 by omega]
    rw [heq, tsum_eq_sum (s := Finset.range 3)]
    intro s hs
    rw [Finset.mem_range, not_lt] at hs
    rw [hterm_ge5 (s + 2) (by omega), norm_zero]
  rw [hf1_z z, norm_zero, zero_add, htsum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hterm2, hterm3, hterm4]
  norm_num

/-- **Counterexample 4 (`errata_polydisk_gap_norm_commute_gt_one`)**: for `n = 2`, `m = 1`, `N = 2`,
the holomorphic self-map `f(w) = (w₀^2, w₀^3)` satisfies all hypotheses of Theorems 2.5 and 2.6
(`DifferentiableOn`, `Set.MapsTo` into `Metric.ball 0 1`, `homogTaylorTerm f 0 = 0`, monomial
leading coefficient `a = 0`, convergent Taylor and gap expansions on `Metric.ball 0 1`, equal
leading-degree coordinate norms, and `‖z₀‖ = ‖z‖ = bohrPolyRadius 2 1 = 3/5` at `z = (3/5, 0) ∈
Metric.ball 0 1`) except single-coordinate dominance of the higher-degree Taylor norms; yet
`polydiskRepairedGapFunctional 1 2 f z = 3177 / 3125 > 1`. -/
theorem errata_polydisk_gap_norm_commute_gt_one :
    ∃ (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (z : Fin 2 → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 ∧
      homogTaylorTerm f 0 = 0 ∧
      (∃ a : Fin 2 → ℂ, (∀ l : Fin 2, ‖a l‖ = ‖a‖) ∧
        ∀ (w : Fin 2 → ℂ) (l : Fin 2), homogTaylorTerm f 1 w l = a l * w l ^ 1) ∧
      (∀ w ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f s w) (f w)) ∧
      (∀ w ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + 2) w) (f w - homogTaylorTerm f 1 w)) ∧
      (∀ l : Fin 2, ‖homogTaylorTerm f 1 z l‖ = ‖homogTaylorTerm f 1 z‖) ∧
      ‖z 0‖ = ‖z‖ ∧
      ‖z‖ = bohrPolyRadius 2 1 ∧
      1 < polydiskRepairedGapFunctional 1 2 f z := by
  let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w l ↦ w 0 ^ (l.1 + 2)
  let z : Fin 2 → ℂ := ![((3 / 5 : ℝ) : ℂ), 0]
  obtain ⟨hf_diff, hf_maps, hterm, hf0, hf1_z, hf1_eq, hsum_full, _, hsum_gap⟩ :=
    unitMonomialTower_props 2
  have hz_norm : ‖z‖ = 3 / 5 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_) ?_
    · fin_cases l <;> simp [z]; norm_num
    · simpa [z] using norm_le_pi_norm z 0
  have hz_ball : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    norm_num
  have h0_norm : ‖z 0‖ = 3 / 5 := by simp [z]
  have hz0_eq : ‖z 0‖ = ‖z‖ := h0_norm.trans hz_norm.symm
  have hm1_a : ∃ a : Fin 2 → ℂ, (∀ l : Fin 2, ‖a l‖ = ‖a‖) ∧
      ∀ (w : Fin 2 → ℂ) (l : Fin 2), homogTaylorTerm f 1 w l = a l * w l ^ 1 :=
    ⟨0, fun _ ↦ by simp only [Pi.zero_apply, norm_zero],
      fun w l ↦ by rw [hf1_z w]; simp⟩
  have hterm2 : ‖homogTaylorTerm f 2 z‖ = (3 / 5 : ℝ) ^ 2 := by
    simpa only [f, h0_norm] using unitMonomialTower_norm_term z 2 (0 : Fin 2) rfl
  have hterm3 : ‖homogTaylorTerm f 3 z‖ = (3 / 5 : ℝ) ^ 3 := by
    simpa only [f, h0_norm] using unitMonomialTower_norm_term z 3 (1 : Fin 2) rfl
  have hterm_ge4 : ∀ d : ℕ, 4 ≤ d → homogTaylorTerm f d z = 0 := fun d hd ↦ by
    ext l
    have hl : l.1 < 2 := l.2
    rw [hterm z d l, ite_eq_right (by omega), Pi.zero_apply]
  refine ⟨f, z, hf_diff, hf_maps, hz_ball, hf0, hm1_a, hsum_full, hsum_gap, hf1_eq z, hz0_eq,
    hz_norm.trans bohrPolyRadius_two_one.symm, ?_⟩
  rw [polydiskRepairedGapFunctional_def]
  have htsum1 : (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖) =
      ∑ j ∈ Finset.range 2, ‖homogTaylorTerm f (j + 2) z‖ := by
    rw [tsum_eq_sum (s := Finset.range 2)]
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [hterm_ge4 (j + 2) (by omega), norm_zero]
  have htsum2 : (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖ ^ 2) =
      ∑ j ∈ Finset.range 2, ‖homogTaylorTerm f (j + 2) z‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range 2)]
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [hterm_ge4 (j + 2) (by omega), norm_zero, zero_pow two_ne_zero]
  rw [hf1_z z, norm_zero, htsum1, htsum2, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one, hterm2, hterm3, hz_norm]
  norm_num

/-- **Counterexample 5 (`errata_polydisk_ap_norm_commute_gt_one`)**: for `n = 2`, `k = 1`, `m = 1`,
the holomorphic self-map `f(w) = (w₀^2, w₀^3)` satisfies all hypotheses of Theorem 2.7 and
Corollary 2.1 (`DifferentiableOn`, `Set.MapsTo` into `Metric.ball 0 1`, `homogTaylorTerm f 0 = 0`,
monomial leading coefficient `a = 0`, convergent AP Taylor expansion on `Metric.ball 0 1`, equal
leading-degree coordinate norms, `‖z₀‖ = ‖z‖`, and `‖z‖ = 3/5 < (√5 - 1)/2 =
refinedLacunaryRadius 1 1 0` with `|c₀| = 0` at `z = (3/5, 0) ∈ Metric.ball 0 1`) except
single-coordinate dominance of the higher-degree Taylor norms; yet `polydiskApFunctional 1 1 f z
= 819 / 625 > 1`. -/
theorem errata_polydisk_ap_norm_commute_gt_one :
    ∃ (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (z : Fin 2 → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 ∧
      homogTaylorTerm f 0 = 0 ∧
      (∃ a : Fin 2 → ℂ, (∀ l : Fin 2, ‖a l‖ = ‖a‖) ∧
        ∀ (w : Fin 2 → ℂ) (l : Fin 2), homogTaylorTerm f 1 w l = a l * w l ^ 1) ∧
      (∀ w ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 1 + 1) w) (f w)) ∧
      (∀ l : Fin 2, ‖homogTaylorTerm f 1 z l‖ = ‖homogTaylorTerm f 1 z‖) ∧
      ‖z 0‖ = ‖z‖ ∧
      (∀ l : Fin 2, ‖homogTaylorTerm f 1 (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l‖ = 0) ∧
      ‖z‖ < refinedLacunaryRadius 1 1 0 ∧
      1 < polydiskApFunctional 1 1 f z := by
  let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w l ↦ w 0 ^ (l.1 + 2)
  let z : Fin 2 → ℂ := ![((3 / 5 : ℝ) : ℂ), 0]
  obtain ⟨hf_diff, hf_maps, hterm, hf0, hf1_z, hf1_eq, _, hsum_ap, _⟩ :=
    unitMonomialTower_props 2
  have hz_norm : ‖z‖ = 3 / 5 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_) ?_
    · fin_cases l <;> simp [z]; norm_num
    · simpa [z] using norm_le_pi_norm z 0
  have hz_ball : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    norm_num
  have hrad_gt : 3 / 5 < refinedLacunaryRadius 1 1 0 := by
    have hc : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
    have hneg : refinedLacunaryPoly 1 1 0 (3 / 5) < 0 := by
      simp only [refinedLacunaryPoly_apply]; norm_num
    have hle := (refinedLacunaryPoly_nonpos_iff (k := 1) (m := 1) le_rfl hc
      ⟨by norm_num, by norm_num⟩).mp hneg.le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hroot := refinedLacunaryPoly_refinedLacunaryRadius (k := 1) (m := 1) le_rfl hc
    rw [← heq] at hroot
    linarith
  have h0_norm : ‖z 0‖ = 3 / 5 := by simp [z]
  have hz0_eq : ‖z 0‖ = ‖z‖ := h0_norm.trans hz_norm.symm
  have hm1_a : ∃ a : Fin 2 → ℂ, (∀ l : Fin 2, ‖a l‖ = ‖a‖) ∧
      ∀ (w : Fin 2 → ℂ) (l : Fin 2), homogTaylorTerm f 1 w l = a l * w l ^ 1 :=
    ⟨0, fun _ ↦ by simp only [Pi.zero_apply, norm_zero],
      fun w l ↦ by rw [hf1_z w]; simp⟩
  have hc0_eq : ∀ l : Fin 2, ‖homogTaylorTerm f 1 (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l‖ = 0 :=
    fun l ↦ by rw [hf1_z, Pi.zero_apply, norm_zero]
  have hterm2 : ‖homogTaylorTerm f 2 z‖ = (3 / 5 : ℝ) ^ 2 := by
    simpa only [f, h0_norm] using unitMonomialTower_norm_term z 2 (0 : Fin 2) rfl
  have hterm3 : ‖homogTaylorTerm f 3 z‖ = (3 / 5 : ℝ) ^ 3 := by
    simpa only [f, h0_norm] using unitMonomialTower_norm_term z 3 (1 : Fin 2) rfl
  have hterm_ge4 : ∀ d : ℕ, 4 ≤ d → homogTaylorTerm f d z = 0 := fun d hd ↦ by
    ext l
    have hl : l.1 < 2 := l.2
    rw [hterm z d l, ite_eq_right (by omega), Pi.zero_apply]
  refine ⟨f, z, hf_diff, hf_maps, hz_ball, hf0, hm1_a, hsum_ap, hf1_eq z, hz0_eq, hc0_eq,
    hz_norm.symm ▸ hrad_gt, ?_⟩
  rw [polydiskApFunctional_def]
  have htsum1 : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * 1 + 1) z‖) =
      ∑ s ∈ Finset.range 2, ‖homogTaylorTerm f (s + 2) z‖ := by
    have heq : (fun s : ℕ ↦ ‖homogTaylorTerm f ((s + 1) * 1 + 1) z‖) =
        fun s : ℕ ↦ ‖homogTaylorTerm f (s + 2) z‖ := by
      ext s; rw [mul_one, show s + 1 + 1 = s + 2 by omega]
    rw [heq, tsum_eq_sum (s := Finset.range 2)]
    intro s hs
    rw [Finset.mem_range, not_lt] at hs
    rw [hterm_ge4 (s + 2) (by omega), norm_zero]
  have htsum2 : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * 1 + 1) z‖ ^ 2) =
      ∑ s ∈ Finset.range 2, ‖homogTaylorTerm f (s + 2) z‖ ^ 2 := by
    have heq : (fun s : ℕ ↦ ‖homogTaylorTerm f ((s + 1) * 1 + 1) z‖ ^ 2) =
        fun s : ℕ ↦ ‖homogTaylorTerm f (s + 2) z‖ ^ 2 := by
      ext s; rw [mul_one, show s + 1 + 1 = s + 2 by omega]
    rw [heq, tsum_eq_sum (s := Finset.range 2)]
    intro s hs
    rw [Finset.mem_range, not_lt] at hs
    rw [hterm_ge4 (s + 2) (by omega), norm_zero, zero_pow two_ne_zero]
  rw [hf1_z z, norm_zero, htsum1, htsum2, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one, hterm2, hterm3, hz_norm]
  norm_num

/-- **Non-vacuity benchmark on the bidisk (`n = 2`)**: the off-origin diagonal Möbius map
`fun l ↦ lacunaryMoebius 1 2 (1/2) (w l)` satisfies *all* hypotheses of
`polydisk_coord_ap_refined_bohr_le`, `polydisk_dominated_ap_refined_bohr_le`, and
`polydisk_monomial_ap_refined_bohr_le`, and at `z = (1/2, 1/2)` achieves
`polydiskApFunctional 1 2 f z ≤ 1`. -/
theorem nonvacuity_polydisk_bidisk_moebius :
    let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w l ↦ lacunaryMoebius 1 2 (1 / 2) (w l)
    let z : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 ∧
      (∀ w ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * 2 + 1) w) (f w)) ∧
      ‖z‖ ≤ refinedLacunaryRadius 2 1 (1 / 2) ∧
      polydiskApFunctional 1 2 f z ≤ 1 := by
  intro f z
  have hf_eq : f = diagLacunaryMoebius 2 1 2 (1 / 2) := rfl
  rw [hf_eq]
  have ha : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hk : 1 ≤ 2 := by omega
  have hmk : 1 ≤ 2 := by omega
  obtain ⟨hf_diff, hf_maps, hsum, hap_term, -⟩ :=
    diagLacunaryMoebius_props (n := 2) (m := 1) hk ha
  have hz_norm : ‖z‖ = 1 / 2 := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ ‖(1 / 2 : ℂ)‖₊) =
        ‖(1 / 2 : ℂ)‖₊ := Finset.sup'_const Finset.univ_nonempty _
    rw [hsup, coe_nnNorm]
    norm_num
  have hz_ball : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hle_rad : ‖z‖ ≤ refinedLacunaryRadius 2 1 (1 / 2) := by
    rw [hz_norm]
    have hneg : refinedLacunaryPoly 2 1 (1 / 2) (1 / 2) ≤ 0 := by
      simp only [refinedLacunaryPoly_apply]; norm_num
    exact (refinedLacunaryPoly_nonpos_iff (k := 2) (m := 1) hk ha
      ⟨by norm_num, by norm_num⟩).mp hneg
  have hm_eq : ∀ (w : Fin 2 → ℂ) (l : Fin 2),
      homogTaylorTerm (diagLacunaryMoebius 2 1 2 (1 / 2)) 1 w l =
        ((1 / 2 : ℝ) : ℂ) * w l ^ 1 := fun w l ↦ by
    simpa only [zero_mul, zero_add, ↓reduceIte] using hap_term w l 0
  have hdom : ∀ s : ℕ,
      ‖homogTaylorTerm (diagLacunaryMoebius 2 1 2 (1 / 2)) ((s + 1) * 2 + 1) z‖ =
        ‖homogTaylorTerm (diagLacunaryMoebius 2 1 2 (1 / 2)) ((s + 1) * 2 + 1) z 0‖ :=
    fun s ↦ by
      have hc : ∀ l : Fin 2,
          ‖homogTaylorTerm (diagLacunaryMoebius 2 1 2 (1 / 2)) ((s + 1) * 2 + 1) z l‖ =
            ‖homogTaylorTerm (diagLacunaryMoebius 2 1 2 (1 / 2)) ((s + 1) * 2 + 1) z 0‖ :=
        fun l ↦ by
          have hl := hap_term z l (s + 1)
          have h0 := hap_term z 0 (s + 1)
          simp only [z] at hl h0
          exact congrArg norm (hl.trans h0.symm)
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l ↦ (hc l).le)
        (norm_le_pi_norm _ 0)
  let aVec : Fin 2 → ℂ := fun _ ↦ ((1 / 2 : ℝ) : ℂ)
  have haVec_norm : ‖aVec‖ = 1 / 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_) ?_
    · norm_num [aVec, Complex.norm_real]
    · simp [aVec]
  have ha_eq : ∀ l : Fin 2, ‖aVec l‖ = ‖aVec‖ := fun l ↦ by
    rw [haVec_norm]
    norm_num [aVec, Complex.norm_real]
  have hle1 := polydisk_monomial_ap_refined_bohr_le hk hmk ha_eq hf_diff
    (hf_maps.mono_right ball_subset_closedBall) hm_eq hsum hz_ball (l₀ := 0)
    (by rw [hz_norm]; norm_num [z]) hdom (Or.inr (haVec_norm ▸ hle_rad))
  exact ⟨hf_diff, hf_maps, hz_ball, hsum, hle_rad, hle1⟩

end CounterexamplesAndNonVacuity

end Papers.arxiv_2303_08855
