module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, Dinh Tuan Huynh, Song-Yan
   Xie, "Universal Entire Curves in Projective Spaces with Slow Growth", arXiv:2304.04929,
   https://arxiv.org/abs/2304.04929, DOI: https://doi.org/10.1007/s12220-023-01368-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.ProjectiveCurve
public import PaperLib.Dynamics.LinearDynamics.Defs

import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric

/-!
# Universality, Directional Hypercyclicity, and Growth Rates for Entire Curves

This module formalizes the core dynamical and analytic definitions from Section 1 and Section 3 of
Chen–Huynh–Xie (`arXiv:2304.04929`):

1. **Universal entire curves (`IsUniversalCurve`)**: entire curves $h : \mathbb{C} \to
   \mathbb{CP}^n$ whose full translation orbit $\{z \mapsto h(z + c) \mid c \in \mathbb{C}\}$
   is dense in the compact-open topology, together with its uniform Fubini--Study approximation
   characterization on compact subsets and sequential approximation property.
2. **Directional hypercyclic translations (`IsHypercyclicTranslation`)**: entire curves
   $h : \mathbb{C} \to \mathbb{CP}^n$ whose positive-iterate translation orbit
   $\{T_a^m(h) \mid m \ge 1\}$ along $a \in \mathbb{C}$ is dense in the compact-open topology,
   bridged to `Dynamics.IsTransitivePoint` and `IsUniversalCurve`.
3. **Admissible growth rates and monotone minorants (`IsAdmissibleGrowthRate`,
   `monotoneMinorant`)**: positive continuous functions $\phi : (0, \infty) \to (0, \infty)$
   diverging to $+\infty$ and the nondecreasing lower envelope $\hat{\phi}(r) = \inf_{t \ge r}
   \phi(t)$, preserving positivity, continuity on $(0, \infty)$, and divergence to $+\infty$.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), every theorem in this
module is proved directly from `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2304_04929.IsUniversalCurve`: universality of an entire projective curve under
  complex translations.
* `Papers.arxiv_2304_04929.isUniversalCurve_iff_forall_compact_fubiniStudyDist`: uniform
  Fubini--Study approximation on compact sets characterizing `IsUniversalCurve`.
* `Papers.arxiv_2304_04929.IsUniversalCurve.exists_seq_tendsto`: sequential convergence of
  translates of a universal curve to any target entire curve.
* `Papers.arxiv_2304_04929.IsHypercyclicTranslation`: hypercyclicity for the translation
  operator $T_a$ along $a \in \mathbb{C}$.
* `Papers.arxiv_2304_04929.IsHypercyclicTranslation.isTransitivePoint` and
  `Papers.arxiv_2304_04929.IsHypercyclicTranslation.isUniversalCurve`: implications from
  directional hypercyclicity to topological transitivity of the orbit and full universality.
* `Papers.arxiv_2304_04929.IsAdmissibleGrowthRate` and
  `Papers.arxiv_2304_04929.monotoneMinorant`: admissible slow-growth rate functions and their
  nondecreasing continuous positive diverging minorant $\hat{\phi}$.

## Source correspondence

* Section 1 (`universal-mero.tex`, lines 46–51, 86–92): `IsUniversalCurve`,
  `isUniversalCurve_iff_forall_compact_fubiniStudyDist`, `IsUniversalCurve.exists_seq_tendsto`,
  `IsHypercyclicTranslation`, `isHypercyclicTranslation_iff_forall_compact_fubiniStudyDist`,
  `IsHypercyclicTranslation.isTransitivePoint`, `IsHypercyclicTranslation.isUniversalCurve`.
* Section 1 & Section 3 (`universal-mero.tex`, Theorem 1.2 / Theorem 1.3 and line 179–180):
  `IsAdmissibleGrowthRate`, `monotoneMinorant`, `monotoneMinorant_pos`, `monotoneMinorant_le`,
  `monotoneMinorant_monoOn`, `continuousOn_monotoneMinorant`,
  `tendsto_monotoneMinorant_atTop`, `IsAdmissibleGrowthRate.monotoneMinorant`.
-/

public section

namespace Papers.arxiv_2304_04929

open scoped Topology

/-! ### Universal Entire Curves -/

section UniversalCurve

/-- An entire projective curve $h : \mathbb{C} \to \mathbb{CP}^n$ is universal if the family of
all its complex translates $\{z \mapsto h(z + c) \mid c \in \mathbb{C}\}$ is dense in the space
of entire curves with the compact-open topology. -/
def IsUniversalCurve {n : ℕ} (h : ValueDistribution.EntireCurve n) : Prop :=
  Dense (Set.range fun c : ℂ ↦ h.shift c)

/-- Definitional equality for `IsUniversalCurve`. -/
theorem isUniversalCurve_def {n : ℕ} (h : ValueDistribution.EntireCurve n) :
    IsUniversalCurve h = Dense (Set.range fun c : ℂ ↦ h.shift c) := by
  rfl

/-- Equivalence characterizing `IsUniversalCurve`. -/
@[simp]
theorem isUniversalCurve_iff {n : ℕ} {h : ValueDistribution.EntireCurve n} :
    IsUniversalCurve h ↔ Dense (Set.range fun c : ℂ ↦ h.shift c) :=
  Iff.rfl

/-- An entire curve $h : \mathbb{C} \to \mathbb{CP}^n$ is universal if and only if for every
entire curve $f$, every compact set $K \subset \mathbb{C}$, and every $\varepsilon > 0$, some
translate $z \mapsto h(z + c)$ lies within Fubini--Study distance $\varepsilon$ of $f$ uniformly
on $K$. -/
theorem isUniversalCurve_iff_forall_compact_fubiniStudyDist {n : ℕ}
    {h : ValueDistribution.EntireCurve n} :
    IsUniversalCurve h ↔
      ∀ (f : ValueDistribution.EntireCurve n) (K : Set ℂ), IsCompact K → ∀ ε > 0,
        ∃ c : ℂ, ∀ z ∈ K,
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist (h (z + c)) (f z) < ε := by
  rw [isUniversalCurve_iff, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  refine forall_congr' fun f ↦ ?_
  rw [ValueDistribution.mem_closure_range_entireCurve_iff]
  simp only [ValueDistribution.EntireCurve.shift_apply]

/-- Every universal entire curve admits a sequence of complex translates converging to any given
entire curve $f$ in the compact-open topology. -/
theorem IsUniversalCurve.exists_seq_tendsto {n : ℕ} {h : ValueDistribution.EntireCurve n}
    (hh : IsUniversalCurve h) (f : ValueDistribution.EntireCurve n) :
    ∃ u : ℕ → ℂ, Filter.Tendsto (fun m ↦ h.shift (u m)) Filter.atTop (𝓝 f) := by
  have happrox := (isUniversalCurve_iff_forall_compact_fubiniStudyDist.mp hh) f
  refine ValueDistribution.exists_seq_tendsto_entireCurve_of_forall_compact_fubiniStudyDist
    (F := fun c : ℂ ↦ h.shift c) (f := f) ?_
  intro K hK ε hε
  simpa only [ValueDistribution.EntireCurve.shift_apply] using happrox K hK ε hε

end UniversalCurve

/-! ### Directional Hypercyclic Translations -/

section HypercyclicTranslation

/-- An entire projective curve $h : \mathbb{C} \to \mathbb{CP}^n$ is hypercyclic for the
translation operator $T_a(f)(z) = f(z + a)$ if its positive-iterate orbit
$\{T_a^{m+1}(h) \mid m \in \mathbb{N}\}$ is dense in the space of entire curves. -/
def IsHypercyclicTranslation {n : ℕ} (a : ℂ) (h : ValueDistribution.EntireCurve n) : Prop :=
  Dense (Set.range fun m : ℕ ↦ (ValueDistribution.EntireCurve.shift a)^[m + 1] h)

/-- Definitional equality for `IsHypercyclicTranslation`. -/
theorem isHypercyclicTranslation_def {n : ℕ} (a : ℂ) (h : ValueDistribution.EntireCurve n) :
    IsHypercyclicTranslation a h =
      Dense (Set.range fun m : ℕ ↦ (ValueDistribution.EntireCurve.shift a)^[m + 1] h) := by
  rfl

/-- Equivalence characterizing `IsHypercyclicTranslation`. -/
@[simp]
theorem isHypercyclicTranslation_iff {n : ℕ} {a : ℂ} {h : ValueDistribution.EntireCurve n} :
    IsHypercyclicTranslation a h ↔
      Dense (Set.range fun m : ℕ ↦ (ValueDistribution.EntireCurve.shift a)^[m + 1] h) :=
  Iff.rfl

/-- Iterating the translation operator `ValueDistribution.EntireCurve.shift a` $m$ times shifts
the argument by $(m : \mathbb{C}) \cdot a$. -/
@[simp]
theorem entireCurve_shift_iterate {n : ℕ} (a : ℂ) (m : ℕ)
    (h : ValueDistribution.EntireCurve n) :
    (ValueDistribution.EntireCurve.shift a)^[m] h = h.shift ((m : ℂ) * a) := by
  induction m with
  | zero =>
    ext z
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext z
    simp only [ValueDistribution.EntireCurve.shift_apply, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

/-- Directional hypercyclicity along $a \in \mathbb{C}$ is equivalent to density of the positive
integer multiples $\{z \mapsto h(z + (m + 1) a) \mid m \in \mathbb{N}\}$. -/
theorem isHypercyclicTranslation_iff_dense_pos_mul {n : ℕ} {a : ℂ}
    {h : ValueDistribution.EntireCurve n} :
    IsHypercyclicTranslation a h ↔
      Dense (Set.range fun m : ℕ ↦ h.shift (((m + 1 : ℕ) : ℂ) * a)) := by
  simp only [isHypercyclicTranslation_iff, entireCurve_shift_iterate]

/-- An entire curve $h$ is hypercyclic for translation along $a \in \mathbb{C}$ if and only if
for every entire curve $f$, every compact set $K \subset \mathbb{C}$, and every $\varepsilon > 0$,
some positive integer iterate $z \mapsto h(z + m a)$ ($m \ge 1$) lies within Fubini--Study
distance $\varepsilon$ of $f$ uniformly on $K$. -/
theorem isHypercyclicTranslation_iff_forall_compact_fubiniStudyDist {n : ℕ} {a : ℂ}
    {h : ValueDistribution.EntireCurve n} :
    IsHypercyclicTranslation a h ↔
      ∀ (f : ValueDistribution.EntireCurve n) (K : Set ℂ), IsCompact K → ∀ ε > 0,
        ∃ m : ℕ, 1 ≤ m ∧ ∀ z ∈ K,
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist (h (z + (m : ℂ) * a)) (f z) < ε := by
  rw [isHypercyclicTranslation_iff_dense_pos_mul, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  refine forall_congr' fun f ↦ ?_
  rw [ValueDistribution.mem_closure_range_entireCurve_iff]
  simp only [ValueDistribution.EntireCurve.shift_apply]
  refine ⟨fun happrox K hK ε hε ↦ ?_, fun happrox K hK ε hε ↦ ?_⟩
  · obtain ⟨m, hm⟩ := happrox K hK ε hε
    exact ⟨m + 1, Nat.succ_pos m, hm⟩
  · obtain ⟨m, hm1, hm⟩ := happrox K hK ε hε
    refine ⟨m - 1, fun z hz ↦ ?_⟩
    simpa [Nat.sub_add_cancel hm1] using hm z hz

/-- Any entire curve hypercyclic for `ValueDistribution.EntireCurve.shift a` is a transitive
point for `ValueDistribution.EntireCurve.shift a` via `Dynamics.IsTransitivePoint`. -/
theorem IsHypercyclicTranslation.isTransitivePoint {n : ℕ} {a : ℂ}
    {h : ValueDistribution.EntireCurve n} (hh : IsHypercyclicTranslation a h) :
    Dynamics.IsTransitivePoint (ValueDistribution.EntireCurve.shift a) h := by
  rw [Dynamics.isTransitivePoint_iff]
  rw [isHypercyclicTranslation_iff] at hh
  refine hh.mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨m + 1, rfl⟩

/-- Every entire curve hypercyclic for a translation operator along $a \in \mathbb{C}$ is
universal. -/
theorem IsHypercyclicTranslation.isUniversalCurve {n : ℕ} {a : ℂ}
    {h : ValueDistribution.EntireCurve n} (hh : IsHypercyclicTranslation a h) :
    IsUniversalCurve h := by
  rw [isUniversalCurve_iff]
  rw [isHypercyclicTranslation_iff_dense_pos_mul] at hh
  refine hh.mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨((m + 1 : ℕ) : ℂ) * a, rfl⟩

end HypercyclicTranslation

/-! ### Admissible Growth Rates and Monotone Minorants -/

section GrowthRate

/-- An admissible growth rate is a function $\phi : \mathbb{R} \to \mathbb{R}$ that is strictly
positive on $(0, \infty)$, continuous on $(0, \infty)$, and diverges to $+\infty$ as
$r \to +\infty$. -/
def IsAdmissibleGrowthRate (φ : ℝ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → 0 < φ r) ∧ ContinuousOn φ (Set.Ioi 0) ∧
    Filter.Tendsto φ Filter.atTop Filter.atTop

/-- Definitional equality for `IsAdmissibleGrowthRate`. -/
theorem isAdmissibleGrowthRate_def (φ : ℝ → ℝ) :
    IsAdmissibleGrowthRate φ =
      ((∀ r : ℝ, 0 < r → 0 < φ r) ∧ ContinuousOn φ (Set.Ioi 0) ∧
        Filter.Tendsto φ Filter.atTop Filter.atTop) := by
  rfl

/-- Equivalence characterizing `IsAdmissibleGrowthRate`. -/
theorem isAdmissibleGrowthRate_iff {φ : ℝ → ℝ} :
    IsAdmissibleGrowthRate φ ↔
      (∀ r : ℝ, 0 < r → 0 < φ r) ∧ ContinuousOn φ (Set.Ioi 0) ∧
        Filter.Tendsto φ Filter.atTop Filter.atTop :=
  Iff.rfl

/-- Positivity of an admissible growth rate on $(0, \infty)$. -/
theorem IsAdmissibleGrowthRate.pos {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) {r : ℝ}
    (hr : 0 < r) : 0 < φ r :=
  hφ.1 r hr

/-- Continuity of an admissible growth rate on $(0, \infty)$. -/
theorem IsAdmissibleGrowthRate.continuousOn {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) :
    ContinuousOn φ (Set.Ioi 0) :=
  hφ.2.1

/-- Divergence of an admissible growth rate to $+\infty$. -/
theorem IsAdmissibleGrowthRate.tendsto_atTop {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) :
    Filter.Tendsto φ Filter.atTop Filter.atTop :=
  hφ.2.2

/-- The monotone lower envelope $\hat{\phi}(r) = \inf_{t \ge r} \phi(t)$. -/
noncomputable def monotoneMinorant (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  sInf (φ '' Set.Ici r)

/-- Definitional equality for `monotoneMinorant`. -/
theorem monotoneMinorant_def (φ : ℝ → ℝ) (r : ℝ) :
    monotoneMinorant φ r = sInf (φ '' Set.Ici r) := by
  rfl

private lemma exists_isLeast_image_Ici {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) {r : ℝ}
    (hr : 0 < r) :
    ∃ t₀ ∈ Set.Ici r, IsLeast (φ '' Set.Ici r) (φ t₀) := by
  obtain ⟨M₀, hM₀⟩ := (Filter.tendsto_atTop_atTop.mp hφ.tendsto_atTop) (φ r)
  let M : ℝ := max r M₀
  have hrM : r ≤ M := le_max_left r M₀
  have hsub : Set.Icc r M ⊆ Set.Ioi 0 := fun t ht ↦ hr.trans_le ht.1
  have hcont : ContinuousOn φ (Set.Icc r M) := hφ.continuousOn.mono hsub
  obtain ⟨t₀, ht₀_icc, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hrM) hcont
  refine ⟨t₀, ht₀_icc.1, ⟨t₀, ht₀_icc.1, rfl⟩, ?_⟩
  rintro _ ⟨t, ht_ici, rfl⟩
  rcases le_or_gt t M with htM | hMt
  · exact ht₀_min ⟨ht_ici, htM⟩
  · exact (ht₀_min ⟨le_rfl, hrM⟩).trans (hM₀ t ((le_max_right r M₀).trans hMt.le))

private lemma monotoneMinorant_eq_of_isLeast {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) {r : ℝ}
    (hr : 0 < r) :
    ∃ t₀ ∈ Set.Ici r, monotoneMinorant φ r = φ t₀ ∧ ∀ t ∈ Set.Ici r, φ t₀ ≤ φ t := by
  obtain ⟨t₀, ht₀_ici, ht₀_least⟩ := exists_isLeast_image_Ici hφ hr
  refine ⟨t₀, ht₀_ici, ?_, ?_⟩
  · rw [monotoneMinorant_def, ht₀_least.csInf_eq]
  · intro t ht
    exact ht₀_least.2 ⟨t, ht, rfl⟩

/-- The monotone minorant of an admissible growth rate is strictly positive on $(0, \infty)$. -/
theorem monotoneMinorant_pos {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) {r : ℝ}
    (hr : 0 < r) : 0 < monotoneMinorant φ r := by
  obtain ⟨t₀, ht₀_ici, heq, -⟩ := monotoneMinorant_eq_of_isLeast hφ hr
  rw [heq]
  exact hφ.pos (hr.trans_le ht₀_ici)

/-- The monotone minorant satisfies $\hat{\phi}(r) \le \phi(r)$ for all $r > 0$. -/
theorem monotoneMinorant_le {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) {r : ℝ}
    (hr : 0 < r) : monotoneMinorant φ r ≤ φ r := by
  obtain ⟨t₀, -, heq, hmin⟩ := monotoneMinorant_eq_of_isLeast hφ hr
  rw [heq]
  exact hmin r le_rfl

private lemma monotoneMinorant_le_of_le {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) : monotoneMinorant φ r ≤ φ t := by
  obtain ⟨t₀, -, heq, hmin⟩ := monotoneMinorant_eq_of_isLeast hφ hr
  rw [heq]
  exact hmin t hrt

/-- The monotone minorant of an admissible growth rate is monotone nondecreasing on
$(0, \infty)$. -/
theorem monotoneMinorant_monoOn {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) :
    MonotoneOn (monotoneMinorant φ) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  obtain ⟨t₀, -, heq, hmin⟩ := monotoneMinorant_eq_of_isLeast hφ hr₁
  obtain ⟨t₁, ht₁, heq₁, -⟩ := monotoneMinorant_eq_of_isLeast hφ hr₂
  rw [heq, heq₁]
  exact hmin t₁ (hle.trans ht₁)

/-- The monotone minorant of an admissible growth rate is continuous on $(0, \infty)$. -/
theorem continuousOn_monotoneMinorant {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) :
    ContinuousOn (monotoneMinorant φ) (Set.Ioi 0) := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_x₀ : ContinuousAt φ x₀ := hφ.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_x₀ ε hε
  obtain ⟨t₀, ht₀_ge, ht₀_eq, _⟩ := monotoneMinorant_eq_of_isLeast hφ hx₀
  let δ₂ : ℝ := if x₀ < t₀ then t₀ - x₀ else δ₁
  have hδ₂_pos : 0 < δ₂ := by
    dsimp only [δ₂]
    split_ifs with hlt
    · linarith
    · exact hδ₁_pos
  refine ⟨min (min δ₁ δ₂) x₀, lt_min (lt_min hδ₁_pos hδ₂_pos) hx₀, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx_pos : 0 < x := by
    have hx_x₀ : |x - x₀| < x₀ := lt_of_lt_of_le hx (min_le_right _ _)
    linarith [(abs_lt.mp hx_x₀).1]
  have hx_δ₁ : |x - x₀| < δ₁ :=
    lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
  have hx_δ₂ : |x - x₀| < δ₂ :=
    lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
  rcases le_or_gt x x₀ with hxx₀ | hx₀x
  · have hmono : monotoneMinorant φ x ≤ monotoneMinorant φ x₀ :=
      monotoneMinorant_monoOn hφ hx_pos hx₀ hxx₀
    obtain ⟨t_x, ht_x_ge, ht_x_eq, _⟩ := monotoneMinorant_eq_of_isLeast hφ hx_pos
    have hxt_x : x ≤ t_x := ht_x_ge
    have hlt : monotoneMinorant φ x₀ - ε < monotoneMinorant φ x := by
      rcases le_or_gt x₀ t_x with hx₀t | htx₀
      · have hle : monotoneMinorant φ x₀ ≤ monotoneMinorant φ x := by
          rw [ht_x_eq]
          exact monotoneMinorant_le_of_le hφ hx₀ hx₀t
        linarith
      · have hdist : dist t_x x₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htx₀), neg_sub]
          have hsub : x₀ - x < δ₁ := by
            simpa only [abs_of_nonpos (sub_nonpos.mpr hxx₀), neg_sub] using hx_δ₁
          linarith
        have hφ_dist : |φ t_x - φ x₀| < ε := by
          simpa only [Real.dist_eq] using hδ₁ hdist
        have hφ_le : monotoneMinorant φ x₀ ≤ φ x₀ := monotoneMinorant_le hφ hx₀
        linarith [(abs_lt.mp hφ_dist).1]
    rw [abs_lt]
    constructor <;> linarith
  · have hmono : monotoneMinorant φ x₀ ≤ monotoneMinorant φ x :=
      monotoneMinorant_monoOn hφ hx₀ hx_pos hx₀x.le
    have hlt : monotoneMinorant φ x < monotoneMinorant φ x₀ + ε := by
      rcases lt_or_eq_of_le ht₀_ge with hlt₀ | heq₀
      · have hδ₂_eq : δ₂ = t₀ - x₀ :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hlt₀ hnot
        have hxt₀ : x ≤ t₀ := by
          have hsub : x - x₀ < t₀ - x₀ := by
            rw [← hδ₂_eq]
            exact lt_of_le_of_lt (le_abs_self _) hx_δ₂
          linarith
        have hle : monotoneMinorant φ x ≤ monotoneMinorant φ x₀ := by
          rw [ht₀_eq]
          exact monotoneMinorant_le_of_le hφ hx_pos hxt₀
        linarith
      · have hdist : dist x x₀ < δ₁ := by rwa [Real.dist_eq]
        have hφ_dist : |φ x - φ x₀| < ε := by
          simpa only [Real.dist_eq] using hδ₁ hdist
        have hφ_le : monotoneMinorant φ x ≤ φ x := monotoneMinorant_le hφ hx_pos
        have hφ_x₀ : monotoneMinorant φ x₀ = φ x₀ := by rw [ht₀_eq, ← heq₀]
        linarith [(abs_lt.mp hφ_dist).2]
    rw [abs_lt]
    constructor <;> linarith

/-- The monotone minorant of an admissible growth rate diverges to $+\infty$. -/
theorem tendsto_monotoneMinorant_atTop {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) :
    Filter.Tendsto (monotoneMinorant φ) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨R, hR⟩ := (Filter.tendsto_atTop_atTop.mp hφ.tendsto_atTop) B
  refine ⟨max 1 R, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left 1 R).trans hr)
  obtain ⟨t₀, ht₀_ge, ht₀_eq, -⟩ := monotoneMinorant_eq_of_isLeast hφ hr_pos
  rw [ht₀_eq]
  exact hR t₀ ((le_max_right 1 R).trans (hr.trans ht₀_ge))

/-- Replacing an admissible growth rate $\phi$ by its monotone minorant $\hat{\phi}(r) =
\inf_{t \ge r} \phi(t)$ yields an admissible growth rate that is also monotone nondecreasing on
$(0, \infty)$ and satisfies $\hat{\phi}(r) \le \phi(r)$ for all $r > 0$. -/
theorem IsAdmissibleGrowthRate.monotoneMinorant {φ : ℝ → ℝ} (hφ : IsAdmissibleGrowthRate φ) :
    IsAdmissibleGrowthRate (monotoneMinorant φ) ∧
      MonotoneOn (monotoneMinorant φ) (Set.Ioi 0) ∧
      ∀ r > 0, monotoneMinorant φ r ≤ φ r :=
  ⟨⟨fun _ hr ↦ monotoneMinorant_pos hφ hr,
      continuousOn_monotoneMinorant hφ,
      tendsto_monotoneMinorant_atTop hφ⟩,
    monotoneMinorant_monoOn hφ,
    fun _ hr ↦ monotoneMinorant_le hφ hr⟩

end GrowthRate

end Papers.arxiv_2304_04929
