module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Ure Anderson, "Intervals and Outer
   Measure on $\mathbb{R}$", arXiv:2312.12440 (v1), https://arxiv.org/abs/2312.12440. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_12440.OuterMeasure

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Convergence Theorems for Riemann Integrals via Outer Measure

Formalization of Section 2.9 Example 3 and Appendix A (`Convergence Theorems For Sequences Of
Riemann Integrals`, Theorem A.1.1 through Theorem A.3) of Ross Ure Anderson, *Intervals and
Outer Measure on $\mathbb{R}$* (`arXiv:2312.12440v1`).

## Main declarations

* `Papers.«arxiv-2312.12440».exists_mem_frequently_of_finite_closed_intervals`: Theorem A.1.1
  (Intervals Problem on bounded intervals $[a_0, b_0]$), proved via outer measure and
  continuity from above of Lebesgue measure.
* `Papers.«arxiv-2312.12440».exists_mem_Icc_zero_one_frequently_of_finite_closed_intervals`:
  Section 2.9 Example 3 specialization to $[0, 1]$.
* `Papers.«arxiv-2312.12440».unbounded_intervals_problem_counterexample`: counterexample
  $E_n = [n, n + 1] \subseteq \mathbb{R}$ showing that boundedness of $\bigcup_n E_n$ is
  essential in Theorem A.1.1.
* `Papers.«arxiv-2312.12440».exists_closed_intervals_subset_preimage_ge`: Theorem A.1.2
  (Bartle Lemma 22.13) extracting finitely many non-overlapping closed subintervals of $[0, 1]$
  where $f \ge \alpha / 3$ with total length at least $\alpha / (3 M)$.
* `Papers.«arxiv-2312.12440».riemann_bounded_convergence`: Theorem A.1.3 (Bounded Convergence
  Theorem for Riemann integrals on $[a, b]$).
* `Papers.«arxiv-2312.12440».riemann_monotone_convergence_of_monotone`,
  `Papers.«arxiv-2312.12440».riemann_monotone_convergence_of_antitone`: Theorem A.2 (Monotone
  Convergence Theorem for Riemann integrals on $[a, b]$).
* `Papers.«arxiv-2312.12440».IsImproperRiemannIntegrableIci`,
  `Papers.«arxiv-2312.12440».improperRiemannIntegralIci`,
  `Papers.«arxiv-2312.12440».IsAbsImproperRiemannIntegrableIci`,
  `Papers.«arxiv-2312.12440».isAbsImproperRiemannIntegrableIci_of_dom`,
  `Papers.«arxiv-2312.12440».riemann_dominated_convergence_Ici`: Theorem A.3 (Dominated
  Convergence Theorem for improper Riemann integrals on $[a, \infty)$), together with the
  analogous results on $(-\infty, a]$ (`riemann_dominated_convergence_Iic`) and
  $(-\infty, \infty)$ (`riemann_dominated_convergence_univ`).

## Source correspondence

* Section 2.9 Example 3: `exists_mem_Icc_zero_one_frequently_of_finite_closed_intervals`.
* Theorem A.1.1 (`\label{thm:BCT-intervals-problem}`):
  `exists_mem_frequently_of_finite_closed_intervals` (and
  `unbounded_intervals_problem_counterexample` for the missing boundedness hypothesis).
* Theorem A.1.2 (`\label{thm:lemma-bartle}`): `exists_closed_intervals_subset_preimage_ge`.
* Theorem A.1.3 (`Bounded Convergence Theorem`): `riemann_bounded_convergence_unit_nonneg`,
  `riemann_bounded_convergence_nonneg`, `riemann_bounded_convergence`.
* Theorem A.2 (`Monotone Convergence Theorem`): `riemann_monotone_convergence_of_monotone`,
  `riemann_monotone_convergence_of_antitone`.
* Theorem A.3 (`Dominated Convergence Theorem`): `isAbsImproperRiemannIntegrableIci_of_dom`,
  `riemann_dominated_convergence_Ici`, `riemann_dominated_convergence_Iic`,
  `riemann_dominated_convergence_univ`.
-/

public section

open Set Filter Metric Finset BoxIntegral Function MeasureTheory
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2312_12440

/-! ### Agreement of `realOuterMeasure` with Lebesgue Volume -/

private lemma volume_eq_intervalLength_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) :
    volume I = intervalLength I := by
  rcases ordConnected_eq_interval_cases hI with
    rfl | rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, _, rfl | rfl | rfl | rfl⟩ <;>
    simp

private lemma volume_le_realOuterMeasure (S : Set ℝ) :
    volume S ≤ realOuterMeasure S := by
  rw [realOuterMeasure_apply]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcov ↦ ?_
  calc
    volume S ≤ volume (⋃ k, I k) := measure_mono hcov
    _ ≤ ∑' k, volume (I k) := measure_iUnion_le I
    _ = ∑' k, intervalLength (I k) :=
        tsum_congr fun k ↦ volume_eq_intervalLength_of_ordConnected (hI k).2

/-! ### Theorem A.1.1 (Intervals Problem) & Section 2.9 Example 3 -/

/-- **Theorem A.1.1 (`thm:BCT-intervals-problem`, Intervals Problem)**: If $\delta > 0$ and $(E_n)$
is a sequence of subsets of a bounded interval $[a_0, b_0]$ such that each $E_n$ contains finitely
many non-overlapping closed intervals of total length $\ge \delta$, then there exists
$x \in [a_0, b_0]$ belonging to infinitely many $E_n$. -/
theorem exists_mem_frequently_of_finite_closed_intervals {a₀ b₀ δ : ℝ} (hδ : 0 < δ)
    {E : ℕ → Set ℝ} (hE_sub : ∀ n, E n ⊆ Icc a₀ b₀)
    (hE_int : ∀ n, ∃ (m : ℕ) (a b : Fin m → ℝ),
      (∀ k, a k ≤ b k) ∧
      Pairwise (Disjoint on fun k ↦ Ioo (a k) (b k)) ∧
      (⋃ k, Icc (a k) (b k)) ⊆ E n ∧
      δ ≤ ∑ k, (b k - a k)) :
    ∃ x ∈ Icc a₀ b₀, ∃ᶠ n in Filter.atTop, x ∈ E n := by
  choose m a b hab hdisj hFE hlen using hE_int
  let F : ℕ → Set ℝ := fun n ↦ ⋃ k, Icc (a n k) (b n k)
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hF_vol : ∀ n, ENNReal.ofReal δ ≤ volume (F n) := by
    intro n
    have h_sub : (⋃ k, Ioo (a n k) (b n k)) ⊆ F n :=
      iUnion_mono fun _ ↦ Ioo_subset_Icc_self
    calc
      ENNReal.ofReal δ ≤ ENNReal.ofReal (∑ k, (b n k - a n k)) :=
        ENNReal.ofReal_le_ofReal (hlen n)
      _ = ∑ k, ENNReal.ofReal (b n k - a n k) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sub_nonneg.mpr (hab n k)
      _ = ∑' k, volume (Ioo (a n k) (b n k)) := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun k _ ↦ (Real.volume_Ioo).symm
      _ = volume (⋃ k, Ioo (a n k) (b n k)) :=
        (measure_iUnion (hdisj n) fun _ ↦ measurableSet_Ioo).symm
      _ ≤ volume (F n) := measure_mono h_sub
  let T : ℕ → Set ℝ := fun n ↦ ⋃ m' ≥ n, F m'
  let F_lim : Set ℝ := ⋂ n, T n
  have hT_meas : ∀ n, MeasurableSet (T n) := fun n ↦
    MeasurableSet.iUnion fun m' ↦ MeasurableSet.iUnion fun _ ↦ hF_meas m'
  have hT_anti : Antitone T := by
    intro n₁ n₂ hn x hx
    obtain ⟨m', hm'⟩ := mem_iUnion.mp hx
    obtain ⟨hm'2, hxm'⟩ := mem_iUnion.mp hm'
    exact mem_iUnion.mpr ⟨m', mem_iUnion.mpr ⟨hn.trans hm'2, hxm'⟩⟩
  have hT0_fin : volume (T 0) ≠ ⊤ := by
    have hT0_sub : T 0 ⊆ Icc a₀ b₀ := by
      intro x hx
      obtain ⟨m', hm'⟩ := mem_iUnion.mp hx
      obtain ⟨_, hxm'⟩ := mem_iUnion.mp hm'
      exact hE_sub m' (hFE m' hxm')
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((measure_mono hT0_sub).trans Real.volume_Icc.le)
  have hF_lim_vol : ENNReal.ofReal δ ≤ realOuterMeasure F_lim := by
    refine le_trans ?_ (volume_le_realOuterMeasure F_lim)
    rw [hT_anti.measure_iInter (fun n ↦ (hT_meas n).nullMeasurableSet) ⟨0, hT0_fin⟩]
    refine le_iInf fun n ↦ (hF_vol n).trans (measure_mono fun x hx ↦ ?_)
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
  have hF_lim_ne : F_lim.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hF_lim_vol
    exact not_lt_of_ge hF_lim_vol (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨x, hx⟩ := hF_lim_ne
  refine ⟨x, ?_, ?_⟩
  · have hx0 : x ∈ T 0 := mem_iInter.mp hx 0
    obtain ⟨m', hm'⟩ := mem_iUnion.mp hx0
    obtain ⟨_, hxm'⟩ := mem_iUnion.mp hm'
    exact hE_sub m' (hFE m' hxm')
  · rw [Filter.frequently_atTop]
    intro n
    have hxn : x ∈ T n := mem_iInter.mp hx n
    obtain ⟨m', hm'⟩ := mem_iUnion.mp hxn
    obtain ⟨hm'n, hxm'⟩ := mem_iUnion.mp hm'
    exact ⟨m', hm'n, hFE m' hxm'⟩

/-- **Section 2.9 Example 3**: Specialization of Theorem A.1.1 to sequences $(E_n)$ of subsets of
the unit interval $[0, 1]$. -/
theorem exists_mem_Icc_zero_one_frequently_of_finite_closed_intervals {δ : ℝ} (hδ : 0 < δ)
    {E : ℕ → Set ℝ} (hE_sub : ∀ n, E n ⊆ Icc (0 : ℝ) 1)
    (hE_int : ∀ n, ∃ (m : ℕ) (a b : Fin m → ℝ),
      (∀ k, a k ≤ b k) ∧
      Pairwise (Disjoint on fun k ↦ Ioo (a k) (b k)) ∧
      (⋃ k, Icc (a k) (b k)) ⊆ E n ∧
      δ ≤ ∑ k, (b k - a k)) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ᶠ n in Filter.atTop, x ∈ E n :=
  exists_mem_frequently_of_finite_closed_intervals hδ hE_sub hE_int

/-- Counterexample showing that Theorem A.1.1 (`\label{thm:BCT-intervals-problem}`) fails without
requiring the sets $E_n$ to lie in a common bounded interval: taking $E_n = [n, n + 1]$ gives closed
intervals of length $1 \ge 1$ whose limsup is empty. -/
theorem unbounded_intervals_problem_counterexample :
    let E : ℕ → Set ℝ := fun n ↦ Icc (n : ℝ) (n + 1)
    (∀ n, ∃ (m : ℕ) (a b : Fin m → ℝ),
      (∀ k, a k ≤ b k) ∧
      Pairwise (Disjoint on fun k ↦ Ioo (a k) (b k)) ∧
      (⋃ k, Icc (a k) (b k)) ⊆ E n ∧
      (1 : ℝ) ≤ ∑ k, (b k - a k)) ∧
    (∀ x : ℝ, ¬ ∃ᶠ n in Filter.atTop, x ∈ E n) := by
  dsimp only
  refine ⟨fun n ↦ ⟨1, fun _ ↦ (n : ℝ), fun _ ↦ (n : ℝ) + 1,
    fun _ ↦ by linarith, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_, by simp⟩, ?_⟩
  · intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    exact hxk
  · intro x hfreq
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨N, hN⟩ := exists_nat_gt x
    obtain ⟨n, hnN, hxn⟩ := hfreq N
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
    linarith [hxn.1]

/-! ### Theorem A.1.2 (Bartle Lemma 22.13) -/

/-- Re-tag `π₀.toPrepartition` on boxes `J ∈ π₀` with Henstock tags `u J ∈ Box.Icc J`. -/
private noncomputable def retagBoxPartition {ι : Type*} {I : Box ι} (π₀ : TaggedPrepartition I)
    (u : Box ι → (ι → ℝ)) (hu : ∀ J ∈ π₀, u J ∈ Box.Icc J) : TaggedPrepartition I := by
  classical
  exact ⟨π₀.toPrepartition, fun J ↦ if J ∈ π₀ then u J else I.upper, fun J ↦ by
    split_ifs with hJ
    · exact Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hu J hJ)
    · exact I.upper_mem_Icc⟩

private lemma retagBoxPartition_memBaseSet {ι : Type*} [Fintype ι] {I : Box ι} {δ : ℝ}
    (hδ : 0 < δ) {r₀ : (ι → ℝ) → Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    {π₀ : TaggedPrepartition I} (hπ₀ : π₀.IsSubordinate (fun _ ↦ ⟨δ / 2, half_pos hδ⟩))
    {u : Box ι → (ι → ℝ)} (hu : ∀ J ∈ π₀, u J ∈ Box.Icc J) :
    IntegrationParams.Riemann.MemBaseSet I 0 r₀ (retagBoxPartition π₀ u hu) := by
  classical
  refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
    fun h ↦ Bool.noConfusion h⟩
  · have hmem : J ∈ π₀ := hJ
    simp only [retagBoxPartition, ite_eq_left hmem, Metric.mem_closedBall, hr₀]
    have hz0 : dist z (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ hz)
    have ht0 : dist (u J) (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ (hu J hJ))
    linarith [dist_triangle_right z (u J) (π₀.tag J)]
  · have hmem : J ∈ π₀ := hJ
    simp only [retagBoxPartition, ite_eq_left hmem]
    exact hu J hJ

/-- **Theorem A.1.2 (`thm:lemma-bartle`, Bartle Lemma 22.13)**: Let $f : [0, 1] \to \mathbb{R}$ be
a bounded non-negative Riemann integrable function with $\alpha = \int_0^1 f > 0$ and
$f(x) \le M$ on $[0, 1]$ ($M > 0$). Then $[0, 1] \cap f^{-1}([\alpha / 3, \infty))$ contains
finitely many non-overlapping closed subintervals of total length $\ge \alpha / (3 M)$. -/
theorem exists_closed_intervals_subset_preimage_ge {f : ℝ → ℝ}
    (hf : IsRiemannIntegrableOn f 0 1)
    (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    {M : ℝ} (hM_pos : 0 < M) (hf_le : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ M)
    (hα_pos : 0 < ∫ x in (0 : ℝ)..1, f x) :
    let α := ∫ x in (0 : ℝ)..1, f x
    ∃ (m : ℕ) (a b : Fin m → ℝ),
      (∀ k, 0 ≤ a k ∧ a k ≤ b k ∧ b k ≤ 1) ∧
      Pairwise (Disjoint on fun k ↦ Ioo (a k) (b k)) ∧
      (⋃ k, Icc (a k) (b k)) ⊆ Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici (α / 3) ∧
      α / (3 * M) ≤ ∑ k, (b k - a k) := by
  classical
  dsimp only
  set α : ℝ := ∫ x in (0 : ℝ)..1, f x
  let I₀ := TauCeti.BoxIntegral.intervalBox (0 : ℝ) 1 zero_lt_one
  obtain ⟨Y, hY⟩ := hf zero_lt_one
  have hY_eq : Y = α := by
    rw [← hY.integral_eq, hf.boxIntegral_eq_intervalIntegral zero_lt_one]
  obtain ⟨r, hr_cond, hr⟩ := hasIntegral_iff.mp (hY_eq ▸ hY) (α / 3) (by positivity)
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).2
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    IntegrationParams.Riemann.exists_memBaseSet_isPartition I₀ (le_refl I₀.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have h_pick : ∀ J : Box (Fin 1), ∃ u ∈ Box.Icc J,
      (∃ c ∈ Box.Icc J, f (c 0) < α / 3) → f (u 0) < α / 3 := by
    intro J
    by_cases hJ : ∃ c ∈ Box.Icc J, f (c 0) < α / 3
    · obtain ⟨c, hc_mem, hc_lt⟩ := hJ
      exact ⟨c, hc_mem, fun _ ↦ hc_lt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  choose u hu_Icc hu_lt using h_pick
  let π := retagBoxPartition π₀ u fun J _ ↦ hu_Icc J
  have h_dist := hr 0 π (retagBoxPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
  rw [Real.dist_eq, abs_sub_le_iff] at h_dist
  have hVolJ (J : Box (Fin 1)) :
      (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) = J.upper 0 - J.lower 0 := by
    rw [measureReal_def, J.volume_apply', Fin.prod_univ_one]
  have hSumVol : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) = 1 := by
    calc
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)
          = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) :=
            Finset.sum_congr rfl fun J _ ↦ (hVolJ J).symm
      _ = (volume : Measure (Fin 1 → ℝ)).real (I₀ : Set (Fin 1 → ℝ)) := by
            rw [← π₀.toPrepartition.measure_iUnion_toReal volume, hπ₀p.iUnion_eq]
      _ = 1 := by rw [hVolJ I₀]; simp [I₀]
  have hSum_eq : integralSum (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume π =
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * f (u J 0) := by
    simp only [integralSum, π, retagBoxPartition, BoxAdditiveMap.volume,
      BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hmem : J ∈ π₀ := hJ
    simp only [hVolJ J, ite_eq_left hmem]
  let P : Box (Fin 1) → Prop := fun J ↦ ∃ c ∈ Box.Icc J, f (c 0) < α / 3
  let s₁ : Finset (Box (Fin 1)) := π₀.boxes.filter P
  let s₂ : Finset (Box (Fin 1)) := π₀.boxes.filter (fun J ↦ ¬ P J)
  have hS1_le : ∑ J ∈ s₁, (J.upper 0 - J.lower 0) * f (u J 0) ≤ α / 3 := by
    calc
      ∑ J ∈ s₁, (J.upper 0 - J.lower 0) * f (u J 0)
          = |∑ J ∈ s₁, (J.upper 0 - J.lower 0) * f (u J 0)| :=
            (abs_of_nonneg (Finset.sum_nonneg fun J hJ ↦
              mul_nonneg (sub_nonneg.mpr (J.lower_lt_upper 0).le)
                (hf_nonneg (u J 0) (TauCeti.BoxIntegral.mem_Icc_intervalBox.mp
                  (Box.le_iff_Icc.mp (π₀.le_of_mem' J (Finset.mem_filter.mp hJ).1)
                    (hu_Icc J)))))).symm
      _ ≤ ∑ J ∈ s₁, |(J.upper 0 - J.lower 0) * f (u J 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ J ∈ s₁, (J.upper 0 - J.lower 0) * (α / 3) := by
            refine Finset.sum_le_sum fun J hJ ↦ ?_
            have hJbox : J ∈ π₀.boxes := (Finset.mem_filter.mp hJ).1
            have hu0 : u J 0 ∈ Icc (0 : ℝ) 1 := TauCeti.BoxIntegral.mem_Icc_intervalBox.mp
              (Box.le_iff_Icc.mp (π₀.le_of_mem' J hJbox) (hu_Icc J))
            rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (J.lower_lt_upper 0).le)
              (hf_nonneg _ hu0))]
            exact mul_le_mul_of_nonneg_left (hu_lt J (Finset.mem_filter.mp hJ).2).le
              (sub_nonneg.mpr (J.lower_lt_upper 0).le)
      _ ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (α / 3) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun J _ _ ↦
              mul_nonneg (sub_nonneg.mpr (J.lower_lt_upper 0).le) (by positivity)
      _ = (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)) * (α / 3) := (Finset.sum_mul _ _ _).symm
      _ = α / 3 := by rw [hSumVol, one_mul]
  have hS2_le : ∑ J ∈ s₂, (J.upper 0 - J.lower 0) * f (u J 0) ≤
      M * ∑ J ∈ s₂, (J.upper 0 - J.lower 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ ↦ ?_
    have hJbox : J ∈ π₀.boxes := (Finset.mem_filter.mp hJ).1
    have hu0 : u J 0 ∈ Icc (0 : ℝ) 1 :=
      TauCeti.BoxIntegral.mem_Icc_intervalBox.mp
        (Box.le_iff_Icc.mp (π₀.le_of_mem' J hJbox) (hu_Icc J))
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_le _ hu0) (sub_nonneg.mpr (J.lower_lt_upper 0).le)
  have hSplit := (Finset.sum_filter_add_sum_filter_not π₀.boxes P
    (fun J ↦ (J.upper 0 - J.lower 0) * f (u J 0))).symm
  have hML : α / 3 ≤ M * ∑ J ∈ s₂, (J.upper 0 - J.lower 0) := by
    linarith [h_dist.2, hSum_eq, hSplit, hS1_le, hS2_le]
  let e : Fin s₂.card ≃ s₂ := s₂.equivFin.symm
  refine ⟨s₂.card, fun k ↦ (e k).1.lower 0, fun k ↦ (e k).1.upper 0, ?_, ?_, ?_, ?_⟩
  · intro k
    have hJbox : (e k).1 ∈ π₀.boxes := (Finset.mem_filter.mp (e k).2).1
    have hleI₀ := Box.le_iff_Icc.mp (π₀.le_of_mem' (e k).1 hJbox)
    have hlow : (0 : ℝ) ≤ (e k).1.lower 0 := by
      simpa [I₀] using (hleI₀ (Box.lower_mem_Icc _)).1 0
    have hhigh : (e k).1.upper 0 ≤ 1 := by
      simpa [I₀] using (hleI₀ (Box.upper_mem_Icc _)).2 0
    exact ⟨hlow, ((e k).1.lower_lt_upper 0).le, hhigh⟩
  · intro k₁ k₂ hne
    have hJne : (e k₁).1 ≠ (e k₂).1 := fun h ↦
      hne (e.injective (Subtype.ext h))
    have hJ1 : (e k₁).1 ∈ π₀.toPrepartition := (Finset.mem_filter.mp (e k₁).2).1
    have hJ2 : (e k₂).1 ∈ π₀.toPrepartition := (Finset.mem_filter.mp (e k₂).2).1
    have hdisj_box := π₀.toPrepartition.pairwiseDisjoint hJ1 hJ2 hJne
    rw [Function.onFun, Set.disjoint_left] at hdisj_box ⊢
    intro x hx1 hx2
    refine hdisj_box (a := fun _ ↦ x) ?_ ?_
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0; exact ⟨hx1.1, hx1.2.le⟩
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0; exact ⟨hx2.1, hx2.2.le⟩
  · intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    have hJbox : (e k).1 ∈ π₀.boxes := (Finset.mem_filter.mp (e k).2).1
    have hnotP : ¬ P (e k).1 := (Finset.mem_filter.mp (e k).2).2
    have hx_in_J : (fun _ : Fin 1 ↦ x) ∈ Box.Icc (e k).1 :=
      ⟨fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact hxk.1,
       fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact hxk.2⟩
    have hx_in_I₀ : x ∈ Icc (0 : ℝ) 1 :=
      TauCeti.BoxIntegral.mem_Icc_intervalBox.mp
        (Box.le_iff_Icc.mp (π₀.le_of_mem' (e k).1 hJbox) hx_in_J)
    refine ⟨hx_in_I₀, ?_⟩
    by_contra hlt
    exact hnotP ⟨fun _ ↦ x, hx_in_J, not_le.mp hlt⟩
  · have hsum_eq' : ∑ k : Fin s₂.card, ((e k).1.upper 0 - (e k).1.lower 0) =
        ∑ J ∈ s₂, (J.upper 0 - J.lower 0) :=
      (Equiv.sum_comp e (fun J : s₂ ↦ (J.1.upper 0 - J.1.lower 0))).trans
        (Finset.sum_coe_sort s₂ (fun J ↦ J.upper 0 - J.lower 0))
    rw [hsum_eq', div_le_iff₀' (by positivity)]
    linarith

/-! ### Theorem A.1.3 (Bounded Convergence Theorem, Bartle §22.14) -/

/-- Step 1 of Theorem A.1.3: Bounded Convergence Theorem on `[0, 1]` for nonnegative functions
converging pointwise to `0`. -/
theorem riemann_bounded_convergence_unit_nonneg {f_n : ℕ → ℝ → ℝ} {B : ℝ}
    (hf_int : ∀ n, IsRiemannIntegrableOn (f_n n) 0 1)
    (hf_nonneg : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f_n n x)
    (hf_bdd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, f_n n x ≤ B)
    (hf_lim : ∀ x ∈ Icc (0 : ℝ) 1, Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, f_n n x) Filter.atTop (nhds 0) := by
  by_contra hnot
  have hint_nonneg : ∀ n, 0 ≤ ∫ x in (0 : ℝ)..1, f_n n x := fun n ↦
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ hf_nonneg n x hx
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ∫ x in (0 : ℝ)..1, f_n n x := by
    intro N
    obtain ⟨n, hnN, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hint_nonneg n)] at hdist
    exact ⟨n, hnN, hdist⟩
  choose φ₀ hφ₀_ge hφ₀_int using hfreq'
  let φ : ℕ → ℕ := Nat.rec (φ₀ 0) (fun _ prev ↦ φ₀ (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hφ₀_ge (φ k + 1))
  have hφ_int : ∀ k, ε ≤ ∫ x in (0 : ℝ)..1, f_n (φ k) x := by
    intro k
    cases k with
    | zero => exact hφ₀_int 0
    | succ k => exact hφ₀_int (φ k + 1)
  have hB_pos : 0 < B := by
    have hleB : ∫ x in (0 : ℝ)..1, f_n (φ 0) x ≤ ∫ _ in (0 : ℝ)..1, B :=
      intervalIntegral.integral_mono_on zero_le_one ((hf_int (φ 0)).intervalIntegrable zero_le_one)
        intervalIntegrable_const fun x hx ↦ hf_bdd (φ 0) x hx
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hleB
    linarith [hφ_int 0]
  let E : ℕ → Set ℝ := fun k ↦
    Icc (0 : ℝ) 1 ∩ (f_n (φ k)) ⁻¹' Ici ((∫ x in (0 : ℝ)..1, f_n (φ k) x) / 3)
  have hδ_pos : 0 < ε / (3 * B) := by positivity
  obtain ⟨x, hx01, hfreq_x⟩ :=
    exists_mem_Icc_zero_one_frequently_of_finite_closed_intervals (E := E) hδ_pos
      (fun _ ↦ inter_subset_left) fun k ↦ by
        have hαk : 0 < ∫ x in (0 : ℝ)..1, f_n (φ k) x := lt_of_lt_of_le hε (hφ_int k)
        obtain ⟨m, a, b, hab, hdisj, hsub, hlen⟩ :=
          exists_closed_intervals_subset_preimage_ge (hf_int (φ k)) (hf_nonneg (φ k))
            hB_pos (hf_bdd (φ k)) hαk
        refine ⟨m, a, b, fun j ↦ (hab j).2.1, hdisj, hsub, ?_⟩
        have hdiv : ε / (3 * B) ≤ (∫ x in (0 : ℝ)..1, f_n (φ k) x) / (3 * B) :=
          div_le_div_of_nonneg_right (hφ_int k) (by positivity)
        exact hdiv.trans hlen
  have hlim_sub : Filter.Tendsto (fun k ↦ f_n (φ k) x) Filter.atTop (nhds 0) :=
    (hf_lim x hx01).comp hφ_mono.tendsto_atTop
  have hev_lt : ∀ᶠ k in Filter.atTop, f_n (φ k) x < ε / 3 :=
    (tendsto_order.mp hlim_sub).2 (ε / 3) (by positivity)
  obtain ⟨k, hlt_k, hxk⟩ := (hev_lt.and_frequently hfreq_x).exists
  have hge_k : ε / 3 ≤ f_n (φ k) x := by
    have h1 : (∫ t in (0 : ℝ)..1, f_n (φ k) t) / 3 ≤ f_n (φ k) x := hxk.2
    linarith [hφ_int k]
  linarith

/-- Affine rescaling preserves `IsRiemannIntegrableOn` from `[a, b]` (`a < b`) to `[0, 1]`. -/
private lemma isRiemannIntegrableOn_affine_unit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) :
    IsRiemannIntegrableOn (fun t ↦ f (a + t * (b - a))) 0 1 := by
  classical
  intro _
  have hba : 0 < b - a := sub_pos.mpr hab
  let I₀ := TauCeti.BoxIntegral.intervalBox (0 : ℝ) 1 zero_lt_one
  let I₁ := TauCeti.BoxIntegral.intervalBox a b hab
  let g : ℝ → ℝ := fun t ↦ f (a + t * (b - a))
  obtain ⟨Y, hY⟩ := hf hab
  refine ⟨(b - a)⁻¹ * Y, hasIntegral_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r, hr_cond, hr⟩ := hasIntegral_iff.mp hY ((b - a) * ε) (mul_pos hba hε)
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).2
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  let δ' : ℝ := δ / (b - a)
  have hδ' : 0 < δ' := div_pos hδ hba
  refine ⟨fun _ _ ↦ ⟨δ', hδ'⟩, fun _ _ _ ↦ rfl, fun _ π hπ hπp ↦ ?_⟩
  let pushBox : Box (Fin 1) → Box (Fin 1) := fun J ↦
    TauCeti.BoxIntegral.intervalBox (a + J.lower 0 * (b - a)) (a + J.upper 0 * (b - a))
      (by nlinarith [J.lower_lt_upper 0])
  let pullBox : Box (Fin 1) → Box (Fin 1) := fun K ↦
    TauCeti.BoxIntegral.intervalBox ((K.lower 0 - a) / (b - a)) ((K.upper 0 - a) / (b - a))
      (div_lt_div_of_pos_right (sub_lt_sub_right (K.lower_lt_upper 0) a) hba)
  have hpull_push : ∀ J, pullBox (pushBox J) = J := by
    intro J
    rw [Box.ext_iff]
    intro x
    simp only [Box.mem_def, pullBox, pushBox, TauCeti.BoxIntegral.intervalBox_lower,
      TauCeti.BoxIntegral.intervalBox_upper]
    constructor
    · intro hx i; obtain rfl : i = 0 := Subsingleton.elim i 0
      have hx0 := hx 0
      have h1 : J.lower 0 < x 0 := by
        have := (div_lt_iff₀ hba).mp hx0.1; nlinarith
      have h2 : x 0 ≤ J.upper 0 := by
        have := (le_div_iff₀ hba).mp hx0.2; nlinarith
      exact ⟨h1, h2⟩
    · intro hx i; obtain rfl : i = 0 := Subsingleton.elim i 0
      have hx0 := hx 0
      exact ⟨(div_lt_iff₀ hba).mpr (by nlinarith [hx0.1]),
        (le_div_iff₀ hba).mpr (by nlinarith [hx0.2])⟩
  have hpush_inj : Function.Injective pushBox := Function.LeftInverse.injective hpull_push
  let π' : TaggedPrepartition I₁ :=
    { boxes := π.boxes.image pushBox
      le_of_mem' := by
        intro K hK
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
        have hle := Box.le_iff_Icc.mp (π.le_of_mem' J hJ)
        refine Box.le_iff_Icc.mpr fun x hx ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          have h0 : (0 : ℝ) ≤ J.lower 0 := by simpa [I₀] using (hle J.lower_mem_Icc).1 0
          have hx0 := hx.1 0
          simp only [pushBox, I₁, TauCeti.BoxIntegral.intervalBox_lower] at hx0 ⊢
          nlinarith
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          have h1 : J.upper 0 ≤ 1 := by simpa [I₀] using (hle J.upper_mem_Icc).2 0
          have hx0 := hx.2 0
          simp only [pushBox, I₁, TauCeti.BoxIntegral.intervalBox_upper] at hx0 ⊢
          nlinarith
      pairwiseDisjoint := by
        intro K₁ hK₁ K₂ hK₂ hne
        obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.mp hK₁
        obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.mp hK₂
        have hJne : J₁ ≠ J₂ := fun h ↦ hne (congr_arg pushBox h)
        have hdisj : Disjoint (J₁ : Set (Fin 1 → ℝ)) (J₂ : Set (Fin 1 → ℝ)) :=
          π.toPrepartition.pairwiseDisjoint hJ₁ hJ₂ hJne
        rw [Function.onFun, Set.disjoint_left]
        intro x hx1 hx2
        have hx1' : (fun _ : Fin 1 ↦ (x 0 - a) / (b - a)) ∈ (J₁ : Set (Fin 1 → ℝ)) := by
          intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
          have h1 := hx1 0
          simp only [pushBox, TauCeti.BoxIntegral.intervalBox_lower,
            TauCeti.BoxIntegral.intervalBox_upper] at h1
          exact ⟨(lt_div_iff₀ hba).mpr (by linarith [h1.1]),
            (div_le_iff₀ hba).mpr (by linarith [h1.2])⟩
        have hx2' : (fun _ : Fin 1 ↦ (x 0 - a) / (b - a)) ∈ (J₂ : Set (Fin 1 → ℝ)) := by
          intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
          have h2 := hx2 0
          simp only [pushBox, TauCeti.BoxIntegral.intervalBox_lower,
            TauCeti.BoxIntegral.intervalBox_upper] at h2
          exact ⟨(lt_div_iff₀ hba).mpr (by linarith [h2.1]),
            (div_le_iff₀ hba).mpr (by linarith [h2.2])⟩
        exact Set.disjoint_left.mp hdisj hx1' hx2'
      tag := fun K ↦ fun _ ↦ a + (π.tag (pullBox K) 0) * (b - a)
      tag_mem_Icc := by
        intro K
        have ht := TauCeti.BoxIntegral.mem_Icc_intervalBox.mp (π.tag_mem_Icc (pullBox K))
        refine TauCeti.BoxIntegral.mem_Icc_intervalBox.mpr ?_
        exact ⟨by nlinarith [ht.1, hba], by nlinarith [ht.2, hba]⟩ }
  have hπ'_base : IntegrationParams.Riemann.MemBaseSet I₁ 0 (r 0) π' := by
    refine ⟨fun K hK z hz ↦ ?_, fun _ K hK ↦ ?_, fun h ↦ Bool.noConfusion h,
      fun h ↦ Bool.noConfusion h⟩
    · change K ∈ π.boxes.image pushBox at hK
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
      have hz' : (fun _ : Fin 1 ↦ (z 0 - a) / (b - a)) ∈ Box.Icc J := by
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          have hz0 := hz.1 0
          simp only [pushBox, TauCeti.BoxIntegral.intervalBox_lower] at hz0
          dsimp only
          exact (le_div_iff₀ hba).mpr (by linarith)
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          have hz0 := hz.2 0
          simp only [pushBox, TauCeti.BoxIntegral.intervalBox_upper] at hz0
          dsimp only
          exact (div_le_iff₀ hba).mpr (by linarith)
      have hsub := Metric.mem_closedBall.mp (hπ.1 J hJ hz')
      rw [Metric.mem_closedBall, hr₀_eq]
      have hdist_eq : dist z (π'.tag (pushBox J)) =
          (b - a) * dist (fun _ : Fin 1 ↦ (z 0 - a) / (b - a)) (π.tag J) := by
        simp only [π', hpull_push, dist_pi_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sup_singleton, coe_nndist, Real.dist_eq]
        have hdiff : z 0 - (a + π.tag J 0 * (b - a)) =
            (b - a) * ((z 0 - a) / (b - a) - π.tag J 0) := by
          field_simp [hba.ne']; ring
        rw [hdiff, abs_mul, abs_of_pos hba]
      rw [hdist_eq]
      calc
        (b - a) * dist (fun _ : Fin 1 ↦ (z 0 - a) / (b - a)) (π.tag J)
            ≤ (b - a) * δ' := mul_le_mul_of_nonneg_left hsub hba.le
        _ = δ := mul_div_cancel₀ δ hba.ne'
    · change K ∈ π.boxes.image pushBox at hK
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
      have hhen := hπ.isHenstock rfl J hJ
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        have ht := hhen.1 0
        simp only [π', hpull_push, pushBox, TauCeti.BoxIntegral.intervalBox_lower] at ht ⊢
        nlinarith
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        have ht := hhen.2 0
        simp only [π', hpull_push, pushBox, TauCeti.BoxIntegral.intervalBox_upper] at ht ⊢
        nlinarith
  have hπ'_part : π'.IsPartition := by
    intro x hx
    have hx0 : (fun _ : Fin 1 ↦ (x 0 - a) / (b - a)) ∈ I₀ := by
      intro i; fin_cases i
      have hx1 := hx 0
      simp only [I₁, TauCeti.BoxIntegral.intervalBox_lower,
        TauCeti.BoxIntegral.intervalBox_upper] at hx1
      simp only [I₀, TauCeti.BoxIntegral.intervalBox_lower,
        TauCeti.BoxIntegral.intervalBox_upper]
      exact ⟨div_pos (sub_pos.mpr hx1.1) hba, (div_le_one hba).mpr (sub_le_iff_le_add'.mpr
        (by linarith [hx1.2]))⟩
    obtain ⟨J, hJ, hxJ⟩ := hπp (fun _ : Fin 1 ↦ (x 0 - a) / (b - a)) hx0
    refine ⟨pushBox J, Finset.mem_image_of_mem pushBox hJ, ?_⟩
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    have hxJ0 := hxJ 0
    dsimp only at hxJ0
    simp only [pushBox, TauCeti.BoxIntegral.intervalBox_lower,
      TauCeti.BoxIntegral.intervalBox_upper]
    exact ⟨by have := (lt_div_iff₀ hba).mp hxJ0.1; linarith,
      by have := (div_le_iff₀ hba).mp hxJ0.2; linarith⟩
  have hsum_rel : integralSum (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume π' =
      (b - a) * integralSum (fun x : Fin 1 → ℝ ↦ g (x 0)) BoxAdditiveMap.volume π := by
    simp only [integralSum, π', Finset.sum_image (fun J₁ _ J₂ _ h ↦ hpush_inj h),
      BoxAdditiveMap.volume, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [measureReal_def, (pushBox J).volume_apply', Fin.prod_univ_one,
      measureReal_def, J.volume_apply', Fin.prod_univ_one, hpull_push]
    simp only [pushBox, g, TauCeti.BoxIntegral.intervalBox_lower,
      TauCeti.BoxIntegral.intervalBox_upper]
    ring
  have h_dist := hr 0 π' hπ'_base hπ'_part
  rw [hsum_rel, Real.dist_eq] at h_dist
  rw [Real.dist_eq]
  have hfactor : integralSum (fun x : Fin 1 → ℝ ↦ g (x 0)) BoxAdditiveMap.volume π -
      (b - a)⁻¹ * Y =
      (b - a)⁻¹ * ((b - a) *
        integralSum (fun x : Fin 1 → ℝ ↦ g (x 0)) BoxAdditiveMap.volume π - Y) := by
    field_simp [hba.ne']
  rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hba)]
  calc
    (b - a)⁻¹ * |(b - a) *
        integralSum (fun x : Fin 1 → ℝ ↦ g (x 0)) BoxAdditiveMap.volume π - Y|
        ≤ (b - a)⁻¹ * ((b - a) * ε) := mul_le_mul_of_nonneg_left h_dist (inv_pos.mpr hba).le
    _ = ε := inv_mul_cancel_left₀ hba.ne' ε

/-- Step 2 of Theorem A.1.3: Bounded Convergence Theorem on `[a, b]` (`a ≤ b`) for nonnegative
functions converging pointwise to `0`. -/
theorem riemann_bounded_convergence_nonneg {a b : ℝ} (hab : a ≤ b) {f_n : ℕ → ℝ → ℝ} {B : ℝ}
    (hf_int : ∀ n, IsRiemannIntegrableOn (f_n n) a b)
    (hf_nonneg : ∀ n, ∀ x ∈ Icc a b, 0 ≤ f_n n x)
    (hf_bdd : ∀ n, ∀ x ∈ Icc a b, f_n n x ≤ B)
    (hf_lim : ∀ x ∈ Icc a b, Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∫ x in a..b, f_n n x) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, tendsto_const_nhds]
  · let g_n : ℕ → ℝ → ℝ := fun n t ↦ f_n n (a + t * (b - a))
    have hmap_mem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc a b := fun t ht ↦
      ⟨by nlinarith [ht.1, sub_pos.mpr hlt], by nlinarith [ht.2, sub_pos.mpr hlt]⟩
    have hg_lim : Filter.Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, g_n n t) Filter.atTop (nhds 0) :=
      riemann_bounded_convergence_unit_nonneg
        (fun n ↦ isRiemannIntegrableOn_affine_unit hlt (hf_int n))
        (fun n t ht ↦ hf_nonneg n _ (hmap_mem t ht))
        (fun n t ht ↦ hf_bdd n _ (hmap_mem t ht))
        (fun t ht ↦ hf_lim _ (hmap_mem t ht))
    have heq : (fun n ↦ ∫ x in a..b, f_n n x) =
        fun n ↦ (b - a) * ∫ t in (0 : ℝ)..1, g_n n t := by
      ext n
      have hba : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      have hcomp := intervalIntegral.integral_comp_mul_add (f := f_n n) (a := (0 : ℝ)) (b := 1)
        hba a
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hcomp
      rw [← mul_inv_cancel_left₀ hba (∫ x in a..b, f_n n x), ← hcomp]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [g_n]
      ring_nf
    rw [heq]
    simpa only [mul_zero] using hg_lim.const_mul (b - a)

/-- **Theorem A.1.3 (`Bounded Convergence Theorem`, Bartle §22.14)**: Let $(f_n)$ be a sequence of
Riemann integrable functions on $[a, b]$ (`a ≤ b`) with uniform bound $|f_n(x)| \le B$ on $[a, b]$,
converging pointwise on $[a, b]$ to a Riemann integrable function $f$. Then
$\lim_{n \to \infty} \int_a^b f_n = \int_a^b f$. -/
theorem riemann_bounded_convergence {a b : ℝ} (hab : a ≤ b) {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hf_int : ∀ n, IsRiemannIntegrableOn (f_n n) a b)
    (hf : IsRiemannIntegrableOn f a b)
    (hf_bdd : ∀ n, ∀ x ∈ Icc a b, |f_n n x| ≤ B)
    (hf_lim : ∀ x ∈ Icc a b, Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (nhds (f x))) :
    Filter.Tendsto (fun n ↦ ∫ x in a..b, f_n n x) Filter.atTop (nhds (∫ x in a..b, f x)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, tendsto_const_nhds]
  · obtain ⟨C, _, hC⟩ := hf.exists_bound_Icc hlt
    let g_n : ℕ → ℝ → ℝ := fun n x ↦ |f_n n x - f x|
    have hg_lim : Filter.Tendsto (fun n ↦ ∫ x in a..b, g_n n x) Filter.atTop (nhds 0) :=
      riemann_bounded_convergence_nonneg hab (B := B + C)
        (fun n ↦ ((hf_int n).sub hf).abs)
        (fun _ _ _ ↦ abs_nonneg _)
        (fun n x hx ↦ (abs_sub _ _).trans (add_le_add (hf_bdd n x hx) (hC x hx)))
        (fun x hx ↦ by
          simpa only [Real.norm_eq_abs, g_n] using
            tendsto_iff_norm_sub_tendsto_zero.mp (hf_lim x hx))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg_lim
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub
      ((hf_int n).intervalIntegrable hab) (hf.intervalIntegrable hab)]
    simpa only [Real.norm_eq_abs, g_n] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun x ↦ f_n n x - f x) hab

/-! ### Theorem A.2 (Monotone Convergence Theorem, Bartle §22.15) -/

/-- **Theorem A.2 (`Monotone Convergence Theorem`, increasing case, Bartle §22.15)**: If $(f_n)$ is
a pointwise monotone increasing sequence of Riemann integrable functions on $[a, b]$ (`a ≤ b`)
converging pointwise on $[a, b]$ to a Riemann integrable function $f$, then
$\lim_{n \to \infty} \int_a^b f_n = \int_a^b f$. -/
theorem riemann_monotone_convergence_of_monotone {a b : ℝ} (hab : a ≤ b)
    {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_int : ∀ n, IsRiemannIntegrableOn (f_n n) a b)
    (hf : IsRiemannIntegrableOn f a b)
    (hmono : ∀ x ∈ Icc a b, Monotone (fun n ↦ f_n n x))
    (hf_lim : ∀ x ∈ Icc a b, Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (nhds (f x))) :
    Filter.Tendsto (fun n ↦ ∫ x in a..b, f_n n x) Filter.atTop (nhds (∫ x in a..b, f x)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, tendsto_const_nhds]
  · obtain ⟨C₀, _, hC₀⟩ := (hf_int 0).exists_bound_Icc hlt
    obtain ⟨C, _, hC⟩ := hf.exists_bound_Icc hlt
    refine riemann_bounded_convergence hab (B := max C₀ C) hf_int hf (fun n x hx ↦ ?_) hf_lim
    have hlo : f_n 0 x ≤ f_n n x := hmono x hx (Nat.zero_le n)
    have hhi : f_n n x ≤ f x := ge_of_tendsto (hf_lim x hx)
      (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hmono x hx hm⟩)
    rw [abs_le]
    constructor
    · have := (abs_le.mp (hC₀ x hx)).1
      linarith [le_max_left C₀ C]
    · have := (abs_le.mp (hC x hx)).2
      linarith [le_max_right C₀ C]

/-- **Theorem A.2 (`Monotone Convergence Theorem`, decreasing case, Bartle §22.15)**: If $(f_n)$ is
a pointwise antitone decreasing sequence of Riemann integrable functions on $[a, b]$ (`a ≤ b`)
converging pointwise on $[a, b]$ to a Riemann integrable function $f$, then
$\lim_{n \to \infty} \int_a^b f_n = \int_a^b f$. -/
theorem riemann_monotone_convergence_of_antitone {a b : ℝ} (hab : a ≤ b)
    {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_int : ∀ n, IsRiemannIntegrableOn (f_n n) a b)
    (hf : IsRiemannIntegrableOn f a b)
    (hanti : ∀ x ∈ Icc a b, Antitone (fun n ↦ f_n n x))
    (hf_lim : ∀ x ∈ Icc a b, Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (nhds (f x))) :
    Filter.Tendsto (fun n ↦ ∫ x in a..b, f_n n x) Filter.atTop (nhds (∫ x in a..b, f x)) := by
  have hneg := riemann_monotone_convergence_of_monotone hab
    (f_n := fun n x ↦ -f_n n x) (f := fun x ↦ -f x)
    (fun n ↦ (hf_int n).neg) hf.neg
    (fun x hx _ _ hmn ↦ neg_le_neg (hanti x hx hmn))
    (fun x hx ↦ (hf_lim x hx).neg)
  simp only [intervalIntegral.integral_neg] at hneg
  simpa only [neg_neg] using hneg.neg

/-! ### Theorem A.3 (Dominated Convergence Theorem, Bartle §25.21) -/

/-- A function `f : ℝ → ℝ` is improperly Riemann integrable on `[a, ∞)` if it is Riemann
integrable on `[a, c]` for every `c > a` and `∫ x in a..c, f x` converges as `c → ∞`. -/
def IsImproperRiemannIntegrableIci (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ c > a, IsRiemannIntegrableOn f a c) ∧
    ∃ L : ℝ, Filter.Tendsto (fun c ↦ ∫ x in a..c, f x) Filter.atTop (nhds L)

@[simp, grind =]
theorem isImproperRiemannIntegrableIci_iff {f : ℝ → ℝ} {a : ℝ} :
    IsImproperRiemannIntegrableIci f a ↔
      (∀ c > a, IsRiemannIntegrableOn f a c) ∧
        ∃ L : ℝ, Filter.Tendsto (fun c ↦ ∫ x in a..c, f x) Filter.atTop (nhds L) :=
  Iff.rfl

/-- The improper Riemann integral $\int_a^\infty f(x)\,dx$, defined as the limit of
`∫ x in a..c, f x` as `c → ∞`. -/
noncomputable def improperRiemannIntegralIci (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  limUnder Filter.atTop (fun c ↦ ∫ x in a..c, f x)

theorem improperRiemannIntegralIci_def (f : ℝ → ℝ) (a : ℝ) :
    improperRiemannIntegralIci f a = limUnder Filter.atTop (fun c ↦ ∫ x in a..c, f x) := by
  unfold improperRiemannIntegralIci; rfl

/-- A function `f : ℝ → ℝ` is absolutely improperly Riemann integrable on `[a, ∞)` if both `f`
and `|f|` are improperly Riemann integrable on `[a, ∞)`. -/
def IsAbsImproperRiemannIntegrableIci (f : ℝ → ℝ) (a : ℝ) : Prop :=
  IsImproperRiemannIntegrableIci f a ∧ IsImproperRiemannIntegrableIci (fun x ↦ |f x|) a

@[simp, grind =]
theorem isAbsImproperRiemannIntegrableIci_iff {f : ℝ → ℝ} {a : ℝ} :
    IsAbsImproperRiemannIntegrableIci f a ↔
      IsImproperRiemannIntegrableIci f a ∧ IsImproperRiemannIntegrableIci (fun x ↦ |f x|) a :=
  Iff.rfl

theorem IsImproperRiemannIntegrableIci.tendsto_integral {f : ℝ → ℝ} {a : ℝ}
    (hf : IsImproperRiemannIntegrableIci f a) :
    Filter.Tendsto (fun c ↦ ∫ x in a..c, f x) Filter.atTop
      (nhds (improperRiemannIntegralIci f a)) := by
  obtain ⟨L, hL⟩ := hf.2
  rwa [improperRiemannIntegralIci_def, hL.limUnder_eq]

/-- **Comparison test for improper Riemann integrals on `[a, ∞)`**: if `f` is locally Riemann
integrable on `[a, c]` for all `c > a` and `|f(x)| ≤ M(x)` on `[a, ∞)` where `M` is improperly
Riemann integrable on `[a, ∞)`, then `f` is absolutely improperly Riemann integrable on `[a, ∞)`. -/
theorem isAbsImproperRiemannIntegrableIci_of_dom {f M : ℝ → ℝ} {a : ℝ}
    (hf_loc : ∀ c > a, IsRiemannIntegrableOn f a c)
    (hM : IsImproperRiemannIntegrableIci M a)
    (hdom : ∀ x ∈ Ici a, |f x| ≤ M x) :
    IsAbsImproperRiemannIntegrableIci f a := by
  have hcauchy_M : CauchySeq (fun c ↦ ∫ x in a..c, M x) := hM.tendsto_integral.cauchySeq
  have hseg : ∀ {c₁ c₂ : ℝ}, a < c₁ → c₁ ≤ c₂ →
      |(∫ x in a..c₂, f x) - (∫ x in a..c₁, f x)| ≤
        |(∫ x in a..c₂, |f x|) - (∫ x in a..c₁, |f x|)| ∧
      |(∫ x in a..c₂, |f x|) - (∫ x in a..c₁, |f x|)| ≤
        |(∫ x in a..c₂, M x) - (∫ x in a..c₁, M x)| := by
    intro c₁ c₂ hc₁ hc₁₂
    have hc₂ : a < c₂ := lt_of_lt_of_le hc₁ hc₁₂
    have hf1 : IntervalIntegrable f volume a c₁ := (hf_loc c₁ hc₁).intervalIntegrable hc₁.le
    have hf12 : IntervalIntegrable f volume c₁ c₂ :=
      ((hf_loc c₂ hc₂).mono hc₁.le le_rfl).intervalIntegrable hc₁₂
    have haf1 : IntervalIntegrable (fun x ↦ |f x|) volume a c₁ :=
      (hf_loc c₁ hc₁).abs.intervalIntegrable hc₁.le
    have haf12 : IntervalIntegrable (fun x ↦ |f x|) volume c₁ c₂ :=
      ((hf_loc c₂ hc₂).abs.mono hc₁.le le_rfl).intervalIntegrable hc₁₂
    have hM1 : IntervalIntegrable M volume a c₁ := (hM.1 c₁ hc₁).intervalIntegrable hc₁.le
    have hM12 : IntervalIntegrable M volume c₁ c₂ :=
      ((hM.1 c₂ hc₂).mono hc₁.le le_rfl).intervalIntegrable hc₁₂
    have hsub_f : (∫ x in a..c₂, f x) - (∫ x in a..c₁, f x) = ∫ x in c₁..c₂, f x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf12]; ring
    have hsub_af : (∫ x in a..c₂, |f x|) - (∫ x in a..c₁, |f x|) = ∫ x in c₁..c₂, |f x| := by
      rw [← intervalIntegral.integral_add_adjacent_intervals haf1 haf12]; ring
    have hsub_M : (∫ x in a..c₂, M x) - (∫ x in a..c₁, M x) = ∫ x in c₁..c₂, M x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hM1 hM12]; ring
    have h_abs_le : |∫ x in c₁..c₂, f x| ≤ ∫ x in c₁..c₂, |f x| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := f) hc₁₂
    have h_af_nonneg : 0 ≤ ∫ x in c₁..c₂, |f x| :=
      intervalIntegral.integral_nonneg hc₁₂ fun _ _ ↦ abs_nonneg _
    have h_af_le_M : ∫ x in c₁..c₂, |f x| ≤ ∫ x in c₁..c₂, M x :=
      intervalIntegral.integral_mono_on hc₁₂ haf12 hM12 fun x hx ↦
        hdom x (le_trans hc₁.le hx.1)
    rw [hsub_f, hsub_af, hsub_M, abs_of_nonneg h_af_nonneg,
      abs_of_nonneg (h_af_nonneg.trans h_af_le_M)]
    exact ⟨h_abs_le, h_af_le_M⟩
  have hconv : ∀ (g : ℝ → ℝ),
      (∀ {c₁ c₂ : ℝ}, a < c₁ → c₁ ≤ c₂ →
        |(∫ x in a..c₂, g x) - (∫ x in a..c₁, g x)| ≤
          |(∫ x in a..c₂, M x) - (∫ x in a..c₁, M x)|) →
      ∃ L : ℝ, Filter.Tendsto (fun c ↦ ∫ x in a..c, g x) Filter.atTop (nhds L) := by
    intro g hg
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_M ε hε
    refine ⟨max N (a + 1), fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
    have hc₁N : N ≤ c₁ := le_trans (le_max_left _ _) hc₁
    have hc₂N : N ≤ c₂ := le_trans (le_max_left _ _) hc₂
    have hc₁a : a < c₁ := by linarith [le_trans (le_max_right N (a + 1)) hc₁]
    have hc₂a : a < c₂ := by linarith [le_trans (le_max_right N (a + 1)) hc₂]
    rcases le_total c₁ c₂ with h12 | h21
    · rw [Real.dist_eq, abs_sub_comm]
      exact (hg hc₁a h12).trans_lt (by simpa only [Real.dist_eq] using hN c₂ hc₂N c₁ hc₁N)
    · rw [Real.dist_eq]
      exact (hg hc₂a h21).trans_lt (by simpa only [Real.dist_eq] using hN c₁ hc₁N c₂ hc₂N)
  exact ⟨⟨hf_loc, hconv f fun h1 h2 ↦ (hseg h1 h2).1.trans (hseg h1 h2).2⟩,
    ⟨fun c hc ↦ (hf_loc c hc).abs, hconv (fun x ↦ |f x|) fun h1 h2 ↦ (hseg h1 h2).2⟩⟩

private lemma isImproperRiemannIntegrableIci_tail {f : ℝ → ℝ} {a K : ℝ}
    (hf : IsImproperRiemannIntegrableIci f a) (haK : a < K) :
    IsImproperRiemannIntegrableIci f K ∧
      improperRiemannIntegralIci f a = (∫ x in a..K, f x) + improperRiemannIntegralIci f K := by
  have hlocK : ∀ c > K, IsRiemannIntegrableOn f K c := fun c hcK ↦
    (hf.1 c (haK.trans hcK)).mono haK.le le_rfl
  have htail_lim : Filter.Tendsto (fun c ↦ ∫ x in K..c, f x) Filter.atTop
      (nhds (improperRiemannIntegralIci f a - ∫ x in a..K, f x)) := by
    have hev : ∀ᶠ c in Filter.atTop,
        ∫ x in K..c, f x = (∫ x in a..c, f x) - (∫ x in a..K, f x) := by
      filter_upwards [Filter.eventually_gt_atTop K] with c hcK
      have hf1 := (hf.1 K haK).intervalIntegrable haK.le
      have hf2 := (hlocK c hcK).intervalIntegrable hcK.le
      rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2]; ring
    exact (hf.tendsto_integral.sub (tendsto_const_nhds (x := ∫ x in a..K, f x))).congr'
      (hev.mono fun _ h ↦ h.symm)
  have hfK : IsImproperRiemannIntegrableIci f K :=
    ⟨hlocK, _, htail_lim⟩
  have hval : improperRiemannIntegralIci f K =
      improperRiemannIntegralIci f a - ∫ x in a..K, f x := by
    rw [improperRiemannIntegralIci_def, htail_lim.limUnder_eq]
  exact ⟨hfK, by linarith⟩

private lemma abs_improperRiemannIntegralIci_le {f : ℝ → ℝ} {K : ℝ}
    (hf : IsAbsImproperRiemannIntegrableIci f K) :
    |improperRiemannIntegralIci f K| ≤ improperRiemannIntegralIci (fun x ↦ |f x|) K := by
  refine le_of_tendsto_of_tendsto hf.1.tendsto_integral.abs hf.2.tendsto_integral ?_
  filter_upwards [Filter.eventually_ge_atTop K] with c hKc
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := f) hKc

private lemma improperRiemannIntegralIci_mono {g₁ g₂ : ℝ → ℝ} {K : ℝ}
    (hg₁ : IsImproperRiemannIntegrableIci g₁ K)
    (hg₂ : IsImproperRiemannIntegrableIci g₂ K)
    (hle : ∀ x ∈ Ici K, g₁ x ≤ g₂ x) :
    improperRiemannIntegralIci g₁ K ≤ improperRiemannIntegralIci g₂ K := by
  refine le_of_tendsto_of_tendsto hg₁.tendsto_integral hg₂.tendsto_integral ?_
  filter_upwards [Filter.eventually_gt_atTop K] with c hlt
  exact intervalIntegral.integral_mono_on hlt.le
    ((hg₁.1 c hlt).intervalIntegrable hlt.le) ((hg₂.1 c hlt).intervalIntegrable hlt.le)
    fun x hx ↦ hle x hx.1

/-- **Theorem A.3 (`Dominated Convergence Theorem` on `[a, ∞)`, Bartle §25.21)**: Suppose $(f_n)$
is a sequence of functions on $[a, \infty)$ with pointwise limit $f$, with $f_n, f$ Riemann
integrable on $[a, c]$ for every $c > a$, and $|f_n(x)| \le M(x)$ for all $x \in [a, \infty)$ and
$n \in \mathbb{N}$, where $M$ is improperly Riemann integrable on $[a, \infty)$. Then $f_n$ and $f$
are absolutely improperly Riemann integrable on $[a, \infty)$ and
$\lim_{n \to \infty} \int_a^\infty f_n = \int_a^\infty f$. -/
theorem riemann_dominated_convergence_Ici {a : ℝ} {f_n : ℕ → ℝ → ℝ} {f M : ℝ → ℝ}
    (hf_n_loc : ∀ n, ∀ c > a, IsRiemannIntegrableOn (f_n n) a c)
    (hf_loc : ∀ c > a, IsRiemannIntegrableOn f a c)
    (hM : IsImproperRiemannIntegrableIci M a)
    (hdom : ∀ n, ∀ x ∈ Ici a, |f_n n x| ≤ M x)
    (hf_lim : ∀ x ∈ Ici a, Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (nhds (f x))) :
    (∀ n, IsAbsImproperRiemannIntegrableIci (f_n n) a) ∧
      IsAbsImproperRiemannIntegrableIci f a ∧
      Filter.Tendsto (fun n ↦ improperRiemannIntegralIci (f_n n) a) Filter.atTop
        (nhds (improperRiemannIntegralIci f a)) := by
  have hf_dom : ∀ x ∈ Ici a, |f x| ≤ M x := fun x hx ↦
    le_of_tendsto' (hf_lim x hx).abs fun n ↦ hdom n x hx
  have hfn_abs : ∀ n, IsAbsImproperRiemannIntegrableIci (f_n n) a := fun n ↦
    isAbsImproperRiemannIntegrableIci_of_dom (hf_n_loc n) hM (hdom n)
  have hf_abs : IsAbsImproperRiemannIntegrableIci f a :=
    isAbsImproperRiemannIntegrableIci_of_dom hf_loc hM hf_dom
  refine ⟨hfn_abs, hf_abs, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM_tail_lim : Filter.Tendsto
      (fun K ↦ improperRiemannIntegralIci M a - ∫ x in a..K, M x) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := improperRiemannIntegralIci M a)).sub hM.tendsto_integral
  have hev_K : ∀ᶠ K in Filter.atTop,
      improperRiemannIntegralIci M a - ∫ x in a..K, M x < ε / 3 :=
    (tendsto_order.mp hM_tail_lim).2 (ε / 3) (by positivity)
  obtain ⟨K, hK_lt, haK⟩ := (hev_K.and (Filter.eventually_gt_atTop a)).exists
  obtain ⟨hMK, hM_split⟩ := isImproperRiemannIntegrableIci_tail hM haK
  have hMK_lt : improperRiemannIntegralIci M K < ε / 3 := by linarith
  obtain ⟨B, _, hB⟩ := (hM.1 K haK).exists_bound_Icc haK
  have hBCT : Filter.Tendsto (fun n ↦ ∫ x in a..K, f_n n x) Filter.atTop
      (nhds (∫ x in a..K, f x)) :=
    riemann_bounded_convergence haK.le (B := B)
      (fun n ↦ hf_n_loc n K haK) (hf_loc K haK)
      (fun n x hx ↦ (hdom n x hx.1).trans ((le_abs_self (M x)).trans (hB x hx)))
      (fun x hx ↦ hf_lim x hx.1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hBCT (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hfnK, hfn_split⟩ := isImproperRiemannIntegrableIci_tail (hfn_abs n).1 haK
  obtain ⟨hafnK, _⟩ := isImproperRiemannIntegrableIci_tail (hfn_abs n).2 haK
  obtain ⟨hfK, hf_split⟩ := isImproperRiemannIntegrableIci_tail hf_abs.1 haK
  obtain ⟨hafK, _⟩ := isImproperRiemannIntegrableIci_tail hf_abs.2 haK
  have h_fin_lt : |(∫ x in a..K, f_n n x) - (∫ x in a..K, f x)| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have h_tail_fn : |improperRiemannIntegralIci (f_n n) K| ≤ improperRiemannIntegralIci M K :=
    (abs_improperRiemannIntegralIci_le ⟨hfnK, hafnK⟩).trans
      (improperRiemannIntegralIci_mono hafnK hMK fun x hx ↦ hdom n x (haK.le.trans hx))
  have h_tail_f : |improperRiemannIntegralIci f K| ≤ improperRiemannIntegralIci M K :=
    (abs_improperRiemannIntegralIci_le ⟨hfK, hafK⟩).trans
      (improperRiemannIntegralIci_mono hafK hMK fun x hx ↦ hf_dom x (haK.le.trans hx))
  rw [Real.dist_eq, hfn_split, hf_split]
  have htri : |((∫ x in a..K, f_n n x) + improperRiemannIntegralIci (f_n n) K) -
      ((∫ x in a..K, f x) + improperRiemannIntegralIci f K)| ≤
      |(∫ x in a..K, f_n n x) - (∫ x in a..K, f x)| +
        |improperRiemannIntegralIci (f_n n) K| + |improperRiemannIntegralIci f K| := by
    calc
      |((∫ x in a..K, f_n n x) + improperRiemannIntegralIci (f_n n) K) -
          ((∫ x in a..K, f x) + improperRiemannIntegralIci f K)|
          = |((∫ x in a..K, f_n n x) - (∫ x in a..K, f x)) +
              (improperRiemannIntegralIci (f_n n) K - improperRiemannIntegralIci f K)| := by
            ring_nf
      _ ≤ |(∫ x in a..K, f_n n x) - (∫ x in a..K, f x)| +
            |improperRiemannIntegralIci (f_n n) K - improperRiemannIntegralIci f K| :=
            abs_add_le _ _
      _ ≤ |(∫ x in a..K, f_n n x) - (∫ x in a..K, f x)| +
            (|improperRiemannIntegralIci (f_n n) K| + |improperRiemannIntegralIci f K|) :=
            add_le_add_right (abs_sub _ _) _
      _ = |(∫ x in a..K, f_n n x) - (∫ x in a..K, f x)| +
            |improperRiemannIntegralIci (f_n n) K| + |improperRiemannIntegralIci f K| :=
            (add_assoc _ _ _).symm
  linarith

/-! ### Theorem A.3 on `(-∞, a]` and `(-∞, ∞)` -/

/-- A function `f : ℝ → ℝ` is improperly Riemann integrable on `(-∞, a]` if it is Riemann
integrable on `[c, a]` for every `c < a` and `∫ x in c..a, f x` converges as `c → -∞`. -/
def IsImproperRiemannIntegrableIic (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ c < a, IsRiemannIntegrableOn f c a) ∧
    ∃ L : ℝ, Filter.Tendsto (fun c ↦ ∫ x in c..a, f x) Filter.atBot (nhds L)

@[simp, grind =]
theorem isImproperRiemannIntegrableIic_iff {f : ℝ → ℝ} {a : ℝ} :
    IsImproperRiemannIntegrableIic f a ↔
      (∀ c < a, IsRiemannIntegrableOn f c a) ∧
        ∃ L : ℝ, Filter.Tendsto (fun c ↦ ∫ x in c..a, f x) Filter.atBot (nhds L) :=
  Iff.rfl

/-- The improper Riemann integral $\int_{-\infty}^a f(x)\,dx$, defined as the limit of
`∫ x in c..a, f x` as `c → -∞`. -/
noncomputable def improperRiemannIntegralIic (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  limUnder Filter.atBot (fun c ↦ ∫ x in c..a, f x)

theorem improperRiemannIntegralIic_def (f : ℝ → ℝ) (a : ℝ) :
    improperRiemannIntegralIic f a = limUnder Filter.atBot (fun c ↦ ∫ x in c..a, f x) := by
  unfold improperRiemannIntegralIic; rfl

/-- A function `f : ℝ → ℝ` is absolutely improperly Riemann integrable on `(-∞, a]` if both `f`
and `|f|` are improperly Riemann integrable on `(-∞, a]`. -/
def IsAbsImproperRiemannIntegrableIic (f : ℝ → ℝ) (a : ℝ) : Prop :=
  IsImproperRiemannIntegrableIic f a ∧ IsImproperRiemannIntegrableIic (fun x ↦ |f x|) a

@[simp, grind =]
theorem isAbsImproperRiemannIntegrableIic_iff {f : ℝ → ℝ} {a : ℝ} :
    IsAbsImproperRiemannIntegrableIic f a ↔
      IsImproperRiemannIntegrableIic f a ∧ IsImproperRiemannIntegrableIic (fun x ↦ |f x|) a :=
  Iff.rfl

private lemma isRiemannIntegrableOn_comp_neg_iff {f : ℝ → ℝ} {c a : ℝ} :
    IsRiemannIntegrableOn (fun x ↦ f (-x)) (-a) (-c) ↔ IsRiemannIntegrableOn f c a := by
  have h_one_way : ∀ {g : ℝ → ℝ} {u v : ℝ},
      IsRiemannIntegrableOn g u v → IsRiemannIntegrableOn (fun x ↦ g (-x)) (-v) (-u) := by
    classical
    intro g u v hg huv
    have hvu : u < v := neg_lt_neg_iff.mp huv
    obtain ⟨Y, hY⟩ := hg hvu
    let I₀ := TauCeti.BoxIntegral.intervalBox u v hvu
    let I₁ := TauCeti.BoxIntegral.intervalBox (-v) (-u) huv
    refine ⟨Y, hasIntegral_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨r, hr_cond, hr⟩ := hasIntegral_iff.mp hY ε hε
    set δ : ℝ := (r 0 0 : ℝ)
    have hδ : 0 < δ := (r 0 0).2
    have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
    refine ⟨fun _ _ ↦ ⟨δ, hδ⟩, fun _ _ _ ↦ rfl, fun _ π hπ hπp ↦ ?_⟩
    let negBox : Box (Fin 1) → Box (Fin 1) := fun J ↦
      TauCeti.BoxIntegral.intervalBox (-J.upper 0) (-J.lower 0) (neg_lt_neg (J.lower_lt_upper 0))
    have hneg_neg : ∀ J, negBox (negBox J) = J := by
      intro J
      rw [Box.ext_iff]
      intro x
      simp only [Box.mem_def, negBox, TauCeti.BoxIntegral.intervalBox_lower,
        TauCeti.BoxIntegral.intervalBox_upper]
      constructor
      · intro hx i; obtain rfl : i = 0 := Subsingleton.elim i 0
        have hx0 := hx 0; exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
      · intro hx i; obtain rfl : i = 0 := Subsingleton.elim i 0
        have hx0 := hx 0; exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
    have hneg_inj : Function.Injective negBox := Function.LeftInverse.injective hneg_neg
    let π' : TaggedPrepartition I₀ :=
      { boxes := π.boxes.image negBox
        le_of_mem' := by
          intro K hK
          obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
          have hle := Box.le_iff_Icc.mp (π.le_of_mem' J hJ)
          refine Box.le_iff_Icc.mpr fun x hx ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩
          · obtain rfl : i = 0 := Subsingleton.elim i 0
            have h1 : J.upper 0 ≤ -u := by simpa [I₁] using (hle J.upper_mem_Icc).2 0
            have hx0 := hx.1 0
            simp only [negBox, I₀, TauCeti.BoxIntegral.intervalBox_lower] at hx0 ⊢
            linarith
          · obtain rfl : i = 0 := Subsingleton.elim i 0
            have h0 : -v ≤ J.lower 0 := by simpa [I₁] using (hle J.lower_mem_Icc).1 0
            have hx0 := hx.2 0
            simp only [negBox, I₀, TauCeti.BoxIntegral.intervalBox_upper] at hx0 ⊢
            linarith
        pairwiseDisjoint := by
          intro K₁ hK₁ K₂ hK₂ hne
          obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.mp hK₁
          obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.mp hK₂
          have hdisj : Disjoint (J₁ : Set (Fin 1 → ℝ)) (J₂ : Set (Fin 1 → ℝ)) :=
            π.toPrepartition.pairwiseDisjoint hJ₁ hJ₂ fun h ↦ hne (congr_arg negBox h)
          rw [Function.onFun, Set.disjoint_left]
          intro x hx1 hx2
          have h1 := hx1 0
          have h2 := hx2 0
          simp only [negBox, TauCeti.BoxIntegral.intervalBox_lower,
            TauCeti.BoxIntegral.intervalBox_upper] at h1 h2
          let y : ℝ := (max (-J₁.upper 0) (-J₂.upper 0) + x 0) / 2
          have hy_gt : max (-J₁.upper 0) (-J₂.upper 0) < y := by
            dsimp only [y]; linarith [max_lt h1.1 h2.1]
          have hy_lt : y < x 0 := by
            dsimp only [y]; linarith [max_lt h1.1 h2.1]
          have hy1 : (fun _ : Fin 1 ↦ -y) ∈ (J₁ : Set (Fin 1 → ℝ)) := by
            intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
            exact ⟨by linarith [h1.2], by linarith [le_max_left (-J₁.upper 0) (-J₂.upper 0)]⟩
          have hy2 : (fun _ : Fin 1 ↦ -y) ∈ (J₂ : Set (Fin 1 → ℝ)) := by
            intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
            exact ⟨by linarith [h2.2], by linarith [le_max_right (-J₁.upper 0) (-J₂.upper 0)]⟩
          exact Set.disjoint_left.mp hdisj hy1 hy2
        tag := fun K ↦ -π.tag (negBox K)
        tag_mem_Icc := by
          intro K
          have ht := TauCeti.BoxIntegral.mem_Icc_intervalBox.mp (π.tag_mem_Icc (negBox K))
          refine TauCeti.BoxIntegral.mem_Icc_intervalBox.mpr ?_
          simp only [Pi.neg_apply]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩ }
    have hπ'_base : IntegrationParams.Riemann.MemBaseSet I₀ 0 (r 0) π' := by
      refine ⟨fun K hK z hz ↦ ?_, fun _ K hK ↦ ?_, fun h ↦ Bool.noConfusion h,
        fun h ↦ Bool.noConfusion h⟩
      · change K ∈ π.boxes.image negBox at hK
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
        have hz' : -z ∈ Box.Icc J := by
          refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
          · obtain rfl : i = 0 := Subsingleton.elim i 0
            have hz0 := hz.2 0
            simp only [negBox, Pi.neg_apply, TauCeti.BoxIntegral.intervalBox_upper] at hz0 ⊢
            linarith
          · obtain rfl : i = 0 := Subsingleton.elim i 0
            have hz0 := hz.1 0
            simp only [negBox, Pi.neg_apply, TauCeti.BoxIntegral.intervalBox_lower] at hz0 ⊢
            linarith
        have hsub := Metric.mem_closedBall.mp (hπ.1 J hJ hz')
        rw [Metric.mem_closedBall, hr₀_eq]
        have hdist : dist z (π'.tag (negBox J)) = dist (-z) (π.tag J) := by
          simp only [π', hneg_neg]
          simpa only [neg_neg] using dist_neg_neg (-z) (π.tag J)
        rwa [hdist]
      · change K ∈ π.boxes.image negBox at hK
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
        have hhen := hπ.isHenstock rfl J hJ
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          have ht := hhen.2 0
          simp only [π', hneg_neg, negBox, Pi.neg_apply,
            TauCeti.BoxIntegral.intervalBox_lower] at ht ⊢
          linarith
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          have ht := hhen.1 0
          simp only [π', hneg_neg, negBox, Pi.neg_apply,
            TauCeti.BoxIntegral.intervalBox_upper] at ht ⊢
          linarith
    have hπ'_part : π'.IsPartition := by
      intro x hx
      have hx0 := TauCeti.BoxIntegral.mem_intervalBox.mp hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x 0 - u))
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hstep : ∀ n : ℕ, ∃ J ∈ π.boxes,
          (fun _ : Fin 1 ↦ -x 0 + 1 / ((N + n : ℕ) + 1 : ℝ)) ∈ J := by
        intro n
        apply hπp
        refine TauCeti.BoxIntegral.mem_intervalBox.mpr ?_
        have hpos : (0 : ℝ) < 1 / (((N + n : ℕ) : ℝ) + 1) := by positivity
        have hle : 1 / (((N + n : ℕ) : ℝ) + 1) ≤ x 0 - u := by
          have hge : (N : ℝ) + 1 ≤ ((N + n : ℕ) : ℝ) + 1 := by push_cast; linarith
          have h1 : 1 / (((N + n : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le hN_pos hge
          have h2 : 1 / ((N : ℝ) + 1) ≤ x 0 - u := by
            rw [div_le_iff₀ hN_pos]
            have := (div_lt_iff₀ (sub_pos.mpr hx0.1)).mp hN
            nlinarith [hx0.1]
          linarith
        exact ⟨by linarith [hx0.2], by linarith⟩
      choose Jseq hJmem hJpt using hstep
      obtain ⟨Jsub, hJinf⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨Jseq n, hJmem n⟩ : π.boxes))
      let J := Jsub.1
      have hJ_box : J ∈ π.boxes := Jsub.2
      have hJ_upper_gt : -x 0 < J.upper 0 := by
        obtain ⟨m, hmJ⟩ := hJinf.nonempty
        have hmJ' : Jseq m = J := congr_arg Subtype.val hmJ
        have hm_le := (hJpt m 0).2
        rw [hmJ'] at hm_le
        have hm_pos : (0 : ℝ) < 1 / (((N + m : ℕ) : ℝ) + 1) := by positivity
        linarith
      have hJ_lower_le : J.lower 0 ≤ -x 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        have hSinf : Set.Infinite ((fun n ↦ (⟨Jseq n, hJmem n⟩ : π.boxes)) ⁻¹' {Jsub}) :=
          Set.infinite_coe_iff.mp hJinf
        obtain ⟨m, hmJ, hm_ge⟩ := hSinf.exists_gt M
        have hmJ' : Jseq m = J := congr_arg Subtype.val hmJ
        have hm_lt := (hJpt m 0).1
        rw [hmJ'] at hm_lt
        have hm_pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + 1 := by positivity
        have h1 : 1 / (((N + m : ℕ) : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hm_pos]
          have hge : (M : ℝ) ≤ ((N + m : ℕ) : ℝ) + 1 := by
            have : M ≤ N + m + 1 := by omega
            exact_mod_cast this
          have := (div_lt_iff₀ hε).mp hM
          nlinarith
        linarith
      refine ⟨negBox J, Finset.mem_image_of_mem negBox hJ_box, ?_⟩
      intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [negBox, TauCeti.BoxIntegral.intervalBox_lower,
        TauCeti.BoxIntegral.intervalBox_upper]
      exact ⟨by linarith, by linarith⟩
    have hsum_eq : integralSum (fun x : Fin 1 → ℝ ↦ g (x 0)) BoxAdditiveMap.volume π' =
        integralSum (fun x : Fin 1 → ℝ ↦ g (-x 0)) BoxAdditiveMap.volume π := by
      simp only [integralSum, π', Finset.sum_image (fun J₁ _ J₂ _ h ↦ hneg_inj h),
        BoxAdditiveMap.volume, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [measureReal_def, (negBox J).volume_apply', Fin.prod_univ_one,
        measureReal_def, J.volume_apply', Fin.prod_univ_one, hneg_neg]
      simp only [negBox, Pi.neg_apply, TauCeti.BoxIntegral.intervalBox_lower,
        TauCeti.BoxIntegral.intervalBox_upper]
      ring
    simpa only [hsum_eq] using hr 0 π' hπ'_base hπ'_part
  refine ⟨fun h ↦ ?_, fun h ↦ h_one_way h⟩
  simpa only [neg_neg] using h_one_way h

private lemma isImproperRiemannIntegrableIic_iff_ici_neg {f : ℝ → ℝ} {a : ℝ} :
    IsImproperRiemannIntegrableIic f a ↔
      IsImproperRiemannIntegrableIci (fun x ↦ f (-x)) (-a) := by
  have hloc : (∀ c < a, IsRiemannIntegrableOn f c a) ↔
      (∀ d > -a, IsRiemannIntegrableOn (fun x ↦ f (-x)) (-a) d) := by
    refine ⟨fun h d hd ↦ ?_, fun h c hc ↦ ?_⟩
    · simpa only [neg_neg] using
        isRiemannIntegrableOn_comp_neg_iff.mpr (h (-d) (neg_lt.mp hd))
    · exact isRiemannIntegrableOn_comp_neg_iff.mp (h (-c) (neg_lt_neg hc))
  have hlim : (∃ L : ℝ, Filter.Tendsto (fun c ↦ ∫ x in c..a, f x) Filter.atBot (nhds L)) ↔
      (∃ L : ℝ, Filter.Tendsto (fun d ↦ ∫ x in (-a)..d, f (-x)) Filter.atTop (nhds L)) := by
    refine ⟨fun ⟨L, hL⟩ ↦ ⟨L, ?_⟩, fun ⟨L, hL⟩ ↦ ⟨L, ?_⟩⟩
    · have h1 := hL.comp Filter.tendsto_neg_atTop_atBot
      simpa only [Function.comp_def, intervalIntegral.integral_comp_neg, neg_neg] using h1
    · have h1 := hL.comp Filter.tendsto_neg_atBot_atTop
      simpa only [Function.comp_def, intervalIntegral.integral_comp_neg, neg_neg] using h1
  exact and_congr hloc hlim

private lemma limUnder_atBot_comp_neg (g : ℝ → ℝ) :
    limUnder Filter.atBot (g ∘ Neg.neg) = limUnder Filter.atTop g := by
  change limUnder (Filter.map Neg.neg Filter.atBot) g = limUnder Filter.atTop g
  rw [Filter.map_neg_atBot]

private lemma improperRiemannIntegralIic_eq_ici_neg (f : ℝ → ℝ) (a : ℝ) :
    improperRiemannIntegralIic f a = improperRiemannIntegralIci (fun x ↦ f (-x)) (-a) := by
  dsimp only [improperRiemannIntegralIic, improperRiemannIntegralIci]
  have h1 : (fun c ↦ ∫ x in c..a, f x) = (fun d ↦ ∫ x in (-a)..d, f (-x)) ∘ Neg.neg := by
    ext c
    simp only [Function.comp_apply, intervalIntegral.integral_comp_neg, neg_neg]
  rw [h1, limUnder_atBot_comp_neg]

/-- **Comparison test on `(-∞, a]`**. -/
theorem isAbsImproperRiemannIntegrableIic_of_dom {f M : ℝ → ℝ} {a : ℝ}
    (hf_loc : ∀ c < a, IsRiemannIntegrableOn f c a)
    (hM : IsImproperRiemannIntegrableIic M a)
    (hdom : ∀ x ∈ Iic a, |f x| ≤ M x) :
    IsAbsImproperRiemannIntegrableIic f a := by
  have hres := isAbsImproperRiemannIntegrableIci_of_dom
    (f := fun x ↦ f (-x)) (M := fun x ↦ M (-x)) (a := -a)
    (fun d hd ↦ by
      simpa only [neg_neg] using
        isRiemannIntegrableOn_comp_neg_iff.mpr (hf_loc (-d) (neg_lt.mp hd)))
    (isImproperRiemannIntegrableIic_iff_ici_neg.mp hM)
    (fun x hx ↦ hdom (-x) (neg_le.mp hx))
  exact ⟨isImproperRiemannIntegrableIic_iff_ici_neg.mpr hres.1,
    isImproperRiemannIntegrableIic_iff_ici_neg.mpr hres.2⟩

/-- **Theorem A.3 (`Dominated Convergence Theorem` on `(-∞, a]`, Bartle §25.21)**. -/
theorem riemann_dominated_convergence_Iic {a : ℝ} {f_n : ℕ → ℝ → ℝ} {f M : ℝ → ℝ}
    (hf_n_loc : ∀ n, ∀ c < a, IsRiemannIntegrableOn (f_n n) c a)
    (hf_loc : ∀ c < a, IsRiemannIntegrableOn f c a)
    (hM : IsImproperRiemannIntegrableIic M a)
    (hdom : ∀ n, ∀ x ∈ Iic a, |f_n n x| ≤ M x)
    (hf_lim : ∀ x ∈ Iic a, Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (nhds (f x))) :
    (∀ n, IsAbsImproperRiemannIntegrableIic (f_n n) a) ∧
      IsAbsImproperRiemannIntegrableIic f a ∧
      Filter.Tendsto (fun n ↦ improperRiemannIntegralIic (f_n n) a) Filter.atTop
        (nhds (improperRiemannIntegralIic f a)) := by
  obtain ⟨hfn_ici, hf_ici, hlim_ici⟩ := riemann_dominated_convergence_Ici
    (a := -a) (f_n := fun n x ↦ f_n n (-x)) (f := fun x ↦ f (-x)) (M := fun x ↦ M (-x))
    (fun n d hd ↦ by
      simpa only [neg_neg] using
        isRiemannIntegrableOn_comp_neg_iff.mpr (hf_n_loc n (-d) (neg_lt.mp hd)))
    (fun d hd ↦ by
      simpa only [neg_neg] using
        isRiemannIntegrableOn_comp_neg_iff.mpr (hf_loc (-d) (neg_lt.mp hd)))
    (isImproperRiemannIntegrableIic_iff_ici_neg.mp hM)
    (fun n x hx ↦ hdom n (-x) (neg_le.mp hx))
    (fun x hx ↦ hf_lim (-x) (neg_le.mp hx))
  refine ⟨fun n ↦ ⟨isImproperRiemannIntegrableIic_iff_ici_neg.mpr (hfn_ici n).1,
      isImproperRiemannIntegrableIic_iff_ici_neg.mpr (hfn_ici n).2⟩,
    ⟨isImproperRiemannIntegrableIic_iff_ici_neg.mpr hf_ici.1,
      isImproperRiemannIntegrableIic_iff_ici_neg.mpr hf_ici.2⟩, ?_⟩
  simpa only [improperRiemannIntegralIic_eq_ici_neg] using hlim_ici

/-- A function `f : ℝ → ℝ` is improperly Riemann integrable on `(-∞, ∞)` if it is improperly
Riemann integrable on both `(-∞, 0]` and `[0, ∞)`. -/
def IsImproperRiemannIntegrableUniv (f : ℝ → ℝ) : Prop :=
  IsImproperRiemannIntegrableIic f 0 ∧ IsImproperRiemannIntegrableIci f 0

@[simp, grind =]
theorem isImproperRiemannIntegrableUniv_iff {f : ℝ → ℝ} :
    IsImproperRiemannIntegrableUniv f ↔
      IsImproperRiemannIntegrableIic f 0 ∧ IsImproperRiemannIntegrableIci f 0 :=
  Iff.rfl

/-- The improper Riemann integral $\int_{-\infty}^\infty f(x)\,dx$, defined as
$\int_{-\infty}^0 f(x)\,dx + \int_0^\infty f(x)\,dx$. -/
noncomputable def improperRiemannIntegralUniv (f : ℝ → ℝ) : ℝ :=
  improperRiemannIntegralIic f 0 + improperRiemannIntegralIci f 0

theorem improperRiemannIntegralUniv_def (f : ℝ → ℝ) :
    improperRiemannIntegralUniv f =
      improperRiemannIntegralIic f 0 + improperRiemannIntegralIci f 0 := by
  unfold improperRiemannIntegralUniv; rfl

/-- A function `f : ℝ → ℝ` is absolutely improperly Riemann integrable on `(-∞, ∞)` if both `f`
and `|f|` are improperly Riemann integrable on `(-∞, ∞)`. -/
def IsAbsImproperRiemannIntegrableUniv (f : ℝ → ℝ) : Prop :=
  IsImproperRiemannIntegrableUniv f ∧ IsImproperRiemannIntegrableUniv (fun x ↦ |f x|)

@[simp, grind =]
theorem isAbsImproperRiemannIntegrableUniv_iff {f : ℝ → ℝ} :
    IsAbsImproperRiemannIntegrableUniv f ↔
      IsImproperRiemannIntegrableUniv f ∧ IsImproperRiemannIntegrableUniv (fun x ↦ |f x|) :=
  Iff.rfl

/-- **Comparison test on `(-∞, ∞)`**. -/
theorem isAbsImproperRiemannIntegrableUniv_of_dom {f M : ℝ → ℝ}
    (hf_loc : ∀ a b : ℝ, IsRiemannIntegrableOn f a b)
    (hM : IsImproperRiemannIntegrableUniv M)
    (hdom : ∀ x : ℝ, |f x| ≤ M x) :
    IsAbsImproperRiemannIntegrableUniv f := by
  have h1 := isAbsImproperRiemannIntegrableIic_of_dom (fun c _ ↦ hf_loc c 0) hM.1 (fun x _ ↦ hdom x)
  have h2 := isAbsImproperRiemannIntegrableIci_of_dom (fun c _ ↦ hf_loc 0 c) hM.2 (fun x _ ↦ hdom x)
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- **Theorem A.3 (`Dominated Convergence Theorem` on `(-∞, ∞)`, Bartle §25.21)**: Follows
directly from the cases `(-∞, 0]` and `[0, ∞)`. -/
theorem riemann_dominated_convergence_univ {f_n : ℕ → ℝ → ℝ} {f M : ℝ → ℝ}
    (hf_n_loc : ∀ n, ∀ a b : ℝ, IsRiemannIntegrableOn (f_n n) a b)
    (hf_loc : ∀ a b : ℝ, IsRiemannIntegrableOn f a b)
    (hM : IsImproperRiemannIntegrableUniv M)
    (hdom : ∀ n, ∀ x : ℝ, |f_n n x| ≤ M x)
    (hf_lim : ∀ x : ℝ, Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (nhds (f x))) :
    (∀ n, IsAbsImproperRiemannIntegrableUniv (f_n n)) ∧
      IsAbsImproperRiemannIntegrableUniv f ∧
      Filter.Tendsto (fun n ↦ improperRiemannIntegralUniv (f_n n)) Filter.atTop
        (nhds (improperRiemannIntegralUniv f)) := by
  obtain ⟨hfn1, hf1, hlim1⟩ := riemann_dominated_convergence_Iic
    (fun n c _ ↦ hf_n_loc n c 0) (fun c _ ↦ hf_loc c 0) hM.1
    (fun n x _ ↦ hdom n x) (fun x _ ↦ hf_lim x)
  obtain ⟨hfn2, hf2, hlim2⟩ := riemann_dominated_convergence_Ici
    (fun n c _ ↦ hf_n_loc n 0 c) (fun c _ ↦ hf_loc 0 c) hM.2
    (fun n x _ ↦ hdom n x) (fun x _ ↦ hf_lim x)
  exact ⟨fun n ↦ ⟨⟨(hfn1 n).1, (hfn2 n).1⟩, ⟨(hfn1 n).2, (hfn2 n).2⟩⟩,
    ⟨⟨hf1.1, hf2.1⟩, ⟨hf1.2, hf2.2⟩⟩,
    by simpa only [improperRiemannIntegralUniv_def] using hlim1.add hlim2⟩

end Papers.arxiv_2312_12440
