module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Constantin P. Niculescu,
   "Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
   theorems", arXiv:2302.04779 (v1), https://arxiv.org/abs/2302.04779, DOI:
   https://doi.org/10.1007/s40574-023-00397-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Non-Convexity Counterexample for Quadratic Modulus-of-Continuity Bounds

This module formalizes the modulus-of-continuity supremum representation on compact subsets of
$\mathbb{R}^N$ together with a concrete two-dimensional counterexample showing that the scale
dilation inequality $\omega(f, \lambda \delta) \le (1 + \lambda) \omega(f, \delta)$ and the
quadratic oscillation estimate
$|f(x) - f(y)| \le (1 + \|x - y\|^2 \delta^{-2}) \omega(f, \delta)$ require convexity of the
domain $K \subseteq \mathbb{R}^N$, even when $K$ is a nonempty, compact, path-connected subset of
the nonnegative Euclidean orthant $\mathbb{R}_+^2$ and $f \in C(K, \mathbb{R})$ is the restriction
of a smooth bivariate polynomial.

Specifically, let $K \subset \mathbb{R}_+^2$ be the U-shaped union of three closed segments
\[
  ([0, 10] \times \{0\}) \cup (\{10\} \times [0, 2]) \cup ([0, 10] \times \{2\}),
\]
and let $f(x_0, x_1) = (10 - x_0) x_1$. Every pair of points in $K$ at Euclidean distance at most
$1$ has oscillation at most $2$, and this value is attained at $(0, 2)$ and $(1, 2)$, so
$\omega(f, 1) = 2$. However, for $x = (0, 2)$ and $y = (0, 0)$ in $K$, one has $\|x - y\| = 2$ and
$|f(x) - f(y)| = 20$, whereas $(1 + 2) \omega(f, 1) = 6$ and
$(1 + \|x - y\|^2 \cdot 1^{-2}) \omega(f, 1) = 10$.

## Main declarations

- **U-shaped compact path-connected orthant domain**:
  - `Papers.arxiv_2302_04779.uShapeBottom`, `Papers.arxiv_2302_04779.uShapeRight`,
    `Papers.arxiv_2302_04779.uShapeTop`, `Papers.arxiv_2302_04779.uShapeSet`: the three
    boundary segments and their union in `EuclideanSpace ℝ (Fin 2)`.
  - `Papers.arxiv_2302_04779.uShapeOrigin`, `Papers.arxiv_2302_04779.uShapeTopLeft`: the
    endpoints $(0, 0)$ and $(0, 2)$ in `uShapeSet`.
  - `Papers.arxiv_2302_04779.uShapeSet_nonempty`,
    `Papers.arxiv_2302_04779.uShapeSet_coord_nonneg`,
    `Papers.arxiv_2302_04779.isCompact_uShapeSet`,
    `Papers.arxiv_2302_04779.isPathConnected_uShapeSet`,
    `Papers.arxiv_2302_04779.isConnected_uShapeSet`,
    `Papers.arxiv_2302_04779.not_convex_uShapeSet`.
- **Modulus-of-continuity representation on $C(K, \mathbb{R})$**:
  - `Papers.arxiv_2302_04779.modulusOfContinuity_eq_sSup`,
    `Papers.arxiv_2302_04779.modulusOfContinuity_zero`.
- **Polynomial witness and exact unit-scale modulus $\omega(f, 1) = 2$**:
  - `Papers.arxiv_2302_04779.uShapePoly`, `Papers.arxiv_2302_04779.uShapePoly_origin`,
    `Papers.arxiv_2302_04779.uShapePoly_topLeft`,
    `Papers.arxiv_2302_04779.modulusOfContinuity_uShapePoly_one_le`,
    `Papers.arxiv_2302_04779.modulusOfContinuity_uShapePoly_one`.
- **Refutation of unguarded dilation and quadratic oscillation bounds without convexity**:
  - `Papers.arxiv_2302_04779.uShapePoly_not_dilation_bound`,
    `Papers.arxiv_2302_04779.uShapePoly_counterexample_lemma2`,
    `Papers.arxiv_2302_04779.not_forall_compact_lemma2`.

## Source correspondence

Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`), Section 3:
- Modulus-of-continuity definition and convention $\omega(f, 0) = 0$ preceding Lemma 2:
  `Papers.arxiv_2302_04779.modulusOfContinuity_eq_sSup`,
  `Papers.arxiv_2302_04779.modulusOfContinuity_zero`.
- Convexity requirement for Lemma 2:
  `Papers.arxiv_2302_04779.uShapePoly_not_dilation_bound`,
  `Papers.arxiv_2302_04779.uShapePoly_counterexample_lemma2`,
  `Papers.arxiv_2302_04779.not_forall_compact_lemma2`.

## Formalization Notes

In `arXiv:2302.04779v1`, Section 3, Lemma 2 states the inequality
$|f(x) - f(y)| \le (1 + \|x - y\|^2 \delta^{-2}) \omega(f, \delta)$ for an arbitrary compact
subset $K \subseteq \mathbb{R}^N$, $f \in C(K, \mathbb{R})$, $x, y \in K$, and $\delta > 0$, citing
the subadditive dilation bound $\omega(f, \lambda \delta) \le (1 + \lambda) \omega(f, \delta)$ from
Shisha and Mond (1968), p. 1197 (where the domain is a closed interval). There is a statement
discrepancy when $K$ is not convex: as proved in
`Papers.arxiv_2302_04779.uShapePoly_not_dilation_bound`,
`Papers.arxiv_2302_04779.uShapePoly_counterexample_lemma2`, and
`Papers.arxiv_2302_04779.not_forall_compact_lemma2`, both inequalities fail on the nonempty,
compact, path-connected orthant subset `Papers.arxiv_2302_04779.uShapeSet`
$\subset \mathbb{R}_+^2$ for the polynomial restriction `Papers.arxiv_2302_04779.uShapePoly` at
$\delta = 1$. With `Convex ℝ K` added, the sharp repaired inequality holds
(`Metric.norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn`).
-/

public section

namespace Papers.arxiv_2302_04779

/-! ### The U-shaped compact path-connected subset of $\mathbb{R}_+^2$ -/

/-- The bottom horizontal segment $[0, 10] \times \{0\}$ in $\mathbb{R}^2$. -/
@[expose] def uShapeBottom : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 10 ∧ p 1 = 0}

/-- Explicit set-builder characterization of `uShapeBottom`. -/
theorem uShapeBottom_def :
    uShapeBottom = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (0 : ℝ) 10 ∧ p 1 = 0} :=
  rfl

@[simp, grind =]
theorem mem_uShapeBottom (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ uShapeBottom ↔ p 0 ∈ Set.Icc (0 : ℝ) 10 ∧ p 1 = 0 :=
  Iff.rfl

/-- The right vertical segment $\{10\} \times [0, 2]$ in $\mathbb{R}^2$. -/
@[expose] def uShapeRight : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = 10 ∧ p 1 ∈ Set.Icc (0 : ℝ) 2}

/-- Explicit set-builder characterization of `uShapeRight`. -/
theorem uShapeRight_def :
    uShapeRight = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 10 ∧ p 1 ∈ Set.Icc (0 : ℝ) 2} :=
  rfl

@[simp, grind =]
theorem mem_uShapeRight (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ uShapeRight ↔ p 0 = 10 ∧ p 1 ∈ Set.Icc (0 : ℝ) 2 :=
  Iff.rfl

/-- The top horizontal segment $[0, 10] \times \{2\}$ in $\mathbb{R}^2$. -/
@[expose] def uShapeTop : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 10 ∧ p 1 = 2}

/-- Explicit set-builder characterization of `uShapeTop`. -/
theorem uShapeTop_def :
    uShapeTop = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (0 : ℝ) 10 ∧ p 1 = 2} :=
  rfl

@[simp, grind =]
theorem mem_uShapeTop (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ uShapeTop ↔ p 0 ∈ Set.Icc (0 : ℝ) 10 ∧ p 1 = 2 :=
  Iff.rfl

/-- The U-shaped union `uShapeBottom ∪ uShapeRight ∪ uShapeTop` in $\mathbb{R}_+^2$. -/
@[expose] def uShapeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  uShapeBottom ∪ uShapeRight ∪ uShapeTop

/-- Explicit union characterization of `uShapeSet`. -/
theorem uShapeSet_def : uShapeSet = uShapeBottom ∪ uShapeRight ∪ uShapeTop :=
  rfl

@[simp, grind =]
theorem mem_uShapeSet (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ uShapeSet ↔ (p ∈ uShapeBottom ∨ p ∈ uShapeRight) ∨ p ∈ uShapeTop :=
  Iff.rfl

/-- The origin $(0, 0)$ as an element of `uShapeSet`. -/
@[expose] noncomputable def uShapeOrigin : uShapeSet :=
  ⟨!₂[0, 0], Or.inl (Or.inl ⟨by norm_num, rfl⟩)⟩

/-- Explicit subtype characterization of `uShapeOrigin`. -/
theorem uShapeOrigin_def :
    uShapeOrigin = ⟨!₂[0, 0], Or.inl (Or.inl ⟨by norm_num, rfl⟩)⟩ :=
  rfl

@[simp, grind =]
theorem coe_uShapeOrigin : (uShapeOrigin : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] :=
  rfl

/-- The upper-left endpoint $(0, 2)$ as an element of `uShapeSet`. -/
@[expose] noncomputable def uShapeTopLeft : uShapeSet :=
  ⟨!₂[0, 2], Or.inr ⟨by norm_num, rfl⟩⟩

/-- Explicit subtype characterization of `uShapeTopLeft`. -/
theorem uShapeTopLeft_def :
    uShapeTopLeft = ⟨!₂[0, 2], Or.inr ⟨by norm_num, rfl⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_uShapeTopLeft : (uShapeTopLeft : EuclideanSpace ℝ (Fin 2)) = !₂[0, 2] :=
  rfl

/-- `uShapeSet` is nonempty. -/
theorem uShapeSet_nonempty : uShapeSet.Nonempty :=
  ⟨uShapeOrigin.1, uShapeOrigin.2⟩

/-- Every point of `uShapeSet` has nonnegative coordinates, so `uShapeSet` lies in the nonnegative
Euclidean orthant $\mathbb{R}_+^2$. -/
theorem uShapeSet_coord_nonneg : ∀ p ∈ uShapeSet, ∀ k : Fin 2, 0 ≤ p k := by
  rintro p ((⟨hp0, hp1⟩ | ⟨hp0, hp1⟩) | ⟨hp0, hp1⟩) k <;> fin_cases k
  · exact hp0.1
  · simp [hp1]
  · simp [hp0]
  · exact hp1.1
  · exact hp0.1
  · simp [hp1]

private lemma continuous_pairLp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t : ℝ ↦ !₂[f t, g t]) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

private lemma uShapeBottom_eq_image :
    uShapeBottom = (fun t : ℝ ↦ !₂[t, 0]) '' Set.Icc (0 : ℝ) 10 := by
  ext p
  simp only [mem_uShapeBottom, Set.mem_image]
  refine ⟨fun ⟨hp0, hp1⟩ ↦ ⟨p 0, hp0, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [hp1]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩

private lemma uShapeRight_eq_image :
    uShapeRight = (fun t : ℝ ↦ !₂[10, t]) '' Set.Icc (0 : ℝ) 2 := by
  ext p
  simp only [mem_uShapeRight, Set.mem_image]
  refine ⟨fun ⟨hp0, hp1⟩ ↦ ⟨p 1, hp1, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [hp0]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht⟩

private lemma uShapeTop_eq_image :
    uShapeTop = (fun t : ℝ ↦ !₂[t, 2]) '' Set.Icc (0 : ℝ) 10 := by
  ext p
  simp only [mem_uShapeTop, Set.mem_image]
  refine ⟨fun ⟨hp0, hp1⟩ ↦ ⟨p 0, hp0, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [hp1]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩

/-- `uShapeSet` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_uShapeSet : IsCompact uShapeSet := by
  have hB : IsCompact uShapeBottom := by
    rw [uShapeBottom_eq_image]
    exact isCompact_Icc.image (continuous_pairLp continuous_id continuous_const)
  have hR : IsCompact uShapeRight := by
    rw [uShapeRight_eq_image]
    exact isCompact_Icc.image (continuous_pairLp continuous_const continuous_id)
  have hT : IsCompact uShapeTop := by
    rw [uShapeTop_eq_image]
    exact isCompact_Icc.image (continuous_pairLp continuous_id continuous_const)
  exact (hB.union hR).union hT

/-- Compactness instance on the subtype `uShapeSet`. -/
scoped instance instCompactSpaceUShapeSet : CompactSpace uShapeSet :=
  isCompact_iff_compactSpace.mp isCompact_uShapeSet

/-- `uShapeSet` is path-connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPathConnected_uShapeSet : IsPathConnected uShapeSet := by
  have hB : IsPathConnected uShapeBottom := by
    rw [uShapeBottom_eq_image]
    exact ((convex_Icc (0 : ℝ) 10).isPathConnected
      (Set.nonempty_Icc.mpr (by norm_num))).image
      (continuous_pairLp continuous_id continuous_const)
  have hR : IsPathConnected uShapeRight := by
    rw [uShapeRight_eq_image]
    exact ((convex_Icc (0 : ℝ) 2).isPathConnected
      (Set.nonempty_Icc.mpr (by norm_num))).image
      (continuous_pairLp continuous_const continuous_id)
  have hT : IsPathConnected uShapeTop := by
    rw [uShapeTop_eq_image]
    exact ((convex_Icc (0 : ℝ) 10).isPathConnected
      (Set.nonempty_Icc.mpr (by norm_num))).image
      (continuous_pairLp continuous_id continuous_const)
  have hBR : IsPathConnected (uShapeBottom ∪ uShapeRight) :=
    hB.union hR ⟨!₂[10, 0], ⟨by norm_num, rfl⟩, ⟨rfl, by norm_num⟩⟩
  exact hBR.union hT ⟨!₂[10, 2], Or.inr ⟨rfl, by norm_num⟩, ⟨by norm_num, rfl⟩⟩

/-- `uShapeSet` is connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConnected_uShapeSet : IsConnected uShapeSet :=
  isPathConnected_uShapeSet.isConnected

/-- `uShapeSet` is not convex: the midpoint $(0, 1)$ of $(0, 0)$ and $(0, 2)$ does not belong to
`uShapeSet`. -/
theorem not_convex_uShapeSet : ¬ Convex ℝ uShapeSet := by
  intro hconv
  have hmid :
      (1 / 2 : ℝ) • (uShapeOrigin : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • (uShapeTopLeft : EuclideanSpace ℝ (Fin 2)) ∈ uShapeSet :=
    hconv uShapeOrigin.2 uShapeTopLeft.2 (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with ((⟨_, h1⟩ | ⟨h0, _⟩) | ⟨_, h1⟩)
  · simp at h1
  · simp at h0
  · simp at h1

/-! ### Modulus-of-continuity supremum representation on $C(K, \mathbb{R})$ -/

/-- On any subset $K \subseteq \mathbb{R}^N$ and positive scale $\delta > 0$, the uniform modulus
of continuity of $f \in C(K, \mathbb{R})$ agrees with
$\sup \{ |f(x) - f(y)| : x, y \in K,\, \|x - y\| \le \delta \}$. -/
theorem modulusOfContinuity_eq_sSup {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (f : C(K, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    Metric.modulusOfContinuity f δ =
      sSup {r : ℝ | ∃ x y : K, ‖(x : EuclideanSpace ℝ (Fin N)) - y‖ ≤ δ ∧ r = |f x - f y|} := by
  rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuityOn_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and, Prod.exists,
    Subtype.dist_eq, dist_eq_norm, max_eq_right hδ.le, Real.norm_eq_abs]
  exact ⟨fun ⟨x, y, hxy, hr⟩ ↦ ⟨x, y, hxy, hr.symm⟩,
    fun ⟨x, y, hxy, hr⟩ ↦ ⟨x, y, hxy, hr.symm⟩⟩

/-- At scale $\delta = 0$, the uniform modulus of continuity of $f \in C(K, \mathbb{R})$ is $0$. -/
theorem modulusOfContinuity_zero {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} (f : C(K, ℝ)) :
    Metric.modulusOfContinuity f 0 = 0 :=
  Metric.modulusOfContinuity_of_nonpos f le_rfl

/-! ### Polynomial restriction on `uShapeSet` and exact evaluation $\omega(f, 1) = 2$ -/

/-- The continuous restriction of the bivariate polynomial $(x_0, x_1) \mapsto (10 - x_0) x_1$ to
`uShapeSet`. -/
@[expose] def uShapePoly : C(uShapeSet, ℝ) :=
  ⟨fun p : uShapeSet ↦ (10 - (p : EuclideanSpace ℝ (Fin 2)) 0) * (p : EuclideanSpace ℝ (Fin 2)) 1,
    by fun_prop⟩

/-- Explicit constructor characterization of `uShapePoly`. -/
theorem uShapePoly_def :
    uShapePoly =
      ⟨fun p : uShapeSet ↦
        (10 - (p : EuclideanSpace ℝ (Fin 2)) 0) * (p : EuclideanSpace ℝ (Fin 2)) 1,
        by fun_prop⟩ :=
  rfl

@[simp, grind =]
theorem uShapePoly_apply (p : uShapeSet) :
    uShapePoly p =
      (10 - (p : EuclideanSpace ℝ (Fin 2)) 0) * (p : EuclideanSpace ℝ (Fin 2)) 1 :=
  rfl

/-- Evaluation of `uShapePoly` at `uShapeOrigin`: $f(0, 0) = 0$. -/
@[grind =]
theorem uShapePoly_origin : uShapePoly uShapeOrigin = 0 := by
  simp

/-- Evaluation of `uShapePoly` at `uShapeTopLeft`: $f(0, 2) = 20$. -/
@[grind =]
theorem uShapePoly_topLeft : uShapePoly uShapeTopLeft = 20 := by
  norm_num [uShapePoly_apply]

private lemma abs_coord_sub_le_dist (p q : uShapeSet) (i : Fin 2) :
    |(p : EuclideanSpace ℝ (Fin 2)) i - (q : EuclideanSpace ℝ (Fin 2)) i| ≤ dist p q := by
  rw [Subtype.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le ((p : EuclideanSpace ℝ (Fin 2)) - (q : EuclideanSpace ℝ (Fin 2))) i

private lemma uShapePoly_eq_zero_of_bottom_or_right {p : uShapeSet}
    (hp : (p : EuclideanSpace ℝ (Fin 2)) ∈ uShapeBottom ∪ uShapeRight) :
    uShapePoly p = 0 := by
  rcases hp with ⟨_, hp1⟩ | ⟨hp0, _⟩
  · simp [hp1]
  · simp [hp0]

private lemma abs_uShapePoly_sub_le_two_of_top_of_bottom_or_right {p q : uShapeSet}
    (hp : (p : EuclideanSpace ℝ (Fin 2)) ∈ uShapeTop)
    (hq : (q : EuclideanSpace ℝ (Fin 2)) ∈ uShapeBottom ∪ uShapeRight)
    (hd : dist p q ≤ 1) :
    |uShapePoly p - uShapePoly q| ≤ 2 := by
  rw [uShapePoly_eq_zero_of_bottom_or_right hq, sub_zero]
  rcases hq with ⟨_, hq1⟩ | ⟨hq0, _⟩
  · have hc1 := (abs_coord_sub_le_dist p q 1).trans hd
    rw [hp.2, hq1, sub_zero, abs_of_nonneg (by norm_num)] at hc1
    linarith
  · have hc0 := (abs_coord_sub_le_dist p q 0).trans hd
    rw [hq0] at hc0
    have hp0_le : (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 10 := hp.1.2
    have hdiff_le : 10 - (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 1 := (abs_le.mp hc0).1 |> fun h ↦ by
      linarith
    have hdiff_nonneg : 0 ≤ 10 - (p : EuclideanSpace ℝ (Fin 2)) 0 := by linarith
    rw [uShapePoly_apply, hp.2, abs_of_nonneg (by positivity)]
    linarith

/-- Upper bound $\omega(\mathrm{uShapePoly}, 1) \le 2$ on `uShapeSet`. -/
theorem modulusOfContinuity_uShapePoly_one_le :
    Metric.modulusOfContinuity uShapePoly 1 ≤ 2 := by
  have hbdd : Bornology.IsBounded (uShapePoly '' Set.univ) :=
    (isCompact_univ.image uShapePoly.continuous).isBounded
  rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuityOn_le_iff hbdd (by norm_num)]
  intro p _ q _ hdist
  have hd : dist p q ≤ 1 := by simpa using hdist
  rw [Real.norm_eq_abs]
  rcases p.2 with hpBR | hpT
  · rcases q.2 with hqBR | hqT
    · rw [uShapePoly_eq_zero_of_bottom_or_right hpBR,
        uShapePoly_eq_zero_of_bottom_or_right hqBR]
      norm_num
    · rw [abs_sub_comm]
      exact abs_uShapePoly_sub_le_two_of_top_of_bottom_or_right hqT hpBR (dist_comm p q ▸ hd)
  · rcases q.2 with hqBR | hqT
    · exact abs_uShapePoly_sub_le_two_of_top_of_bottom_or_right hpT hqBR hd
    · have hc0 := (abs_coord_sub_le_dist p q 0).trans hd
      have hsub :
          uShapePoly p - uShapePoly q =
            2 * ((q : EuclideanSpace ℝ (Fin 2)) 0 - (p : EuclideanSpace ℝ (Fin 2)) 0) := by
        rw [uShapePoly_apply, uShapePoly_apply, hpT.2, hqT.2]
        ring
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm]
      linarith

/-- Exact unit-scale modulus of continuity $\omega(\mathrm{uShapePoly}, 1) = 2$ on `uShapeSet`. -/
theorem modulusOfContinuity_uShapePoly_one :
    Metric.modulusOfContinuity uShapePoly 1 = 2 := by
  refine le_antisymm modulusOfContinuity_uShapePoly_one_le ?_
  have hbdd : Bornology.IsBounded (uShapePoly '' Set.univ) :=
    (isCompact_univ.image uShapePoly.continuous).isBounded
  let q : uShapeSet := ⟨!₂[1, 2], Or.inr ⟨by norm_num, rfl⟩⟩
  have hd_sq : ‖(uShapeTopLeft : EuclideanSpace ℝ (Fin 2)) - q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [q]
  have hd : dist uShapeTopLeft q ≤ 1 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    nlinarith [norm_nonneg ((uShapeTopLeft : EuclideanSpace ℝ (Fin 2)) - q)]
  have hosc :=
    Metric.norm_sub_le_modulusOfContinuityOn hbdd (Set.mem_univ uShapeTopLeft) (Set.mem_univ q) hd
  have hval : ‖uShapePoly uShapeTopLeft - uShapePoly q‖ = 2 := by
    rw [Real.norm_eq_abs, uShapePoly_topLeft]
    norm_num [q]
  rwa [hval, ← Metric.modulusOfContinuity_apply] at hosc

/-! ### Disproofs of unguarded scale dilation and quadratic oscillation bounds -/

private lemma norm_uShapeTopLeft_sub_origin_sq :
    ‖(uShapeTopLeft : EuclideanSpace ℝ (Fin 2)) - (uShapeOrigin : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

/-- On the non-convex path-connected set `uShapeSet`, the scale dilation inequality
$\omega(f, \lambda \delta) \le (1 + \lambda) \omega(f, \delta)$ fails for `uShapePoly` at
$\lambda = 2$, $\delta = 1$: $\omega(f, 2) \ge 20$ whereas $(1 + 2) \omega(f, 1) = 6$. -/
theorem uShapePoly_not_dilation_bound :
    ¬ (Metric.modulusOfContinuity uShapePoly (2 * 1) ≤
      (1 + 2) * Metric.modulusOfContinuity uShapePoly 1) := by
  intro hle
  have hbdd : Bornology.IsBounded (uShapePoly '' Set.univ) :=
    (isCompact_univ.image uShapePoly.continuous).isBounded
  have hd : dist uShapeTopLeft uShapeOrigin ≤ 2 * 1 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsq := norm_uShapeTopLeft_sub_origin_sq
    have hnn :=
      norm_nonneg ((uShapeTopLeft : EuclideanSpace ℝ (Fin 2)) - uShapeOrigin)
    nlinarith
  have hosc :=
    Metric.norm_sub_le_modulusOfContinuityOn hbdd (Set.mem_univ uShapeTopLeft)
      (Set.mem_univ uShapeOrigin) hd
  rw [← Metric.modulusOfContinuity_apply, Real.norm_eq_abs, uShapePoly_topLeft,
    uShapePoly_origin] at hosc
  rw [modulusOfContinuity_uShapePoly_one] at hle
  norm_num at hosc hle
  linarith

/-- On the non-convex path-connected orthant subset `uShapeSet`, the quadratic oscillation bound
$|f(x) - f(y)| \le (1 + \|x - y\|^2 \delta^{-2}) \omega(f, \delta)$ fails for `uShapePoly` at
$x = (0, 2)$, $y = (0, 0)$, and $\delta = 1$: the left-hand side is $20$ whereas the right-hand
side is $10$. -/
theorem uShapePoly_counterexample_lemma2 :
    ¬ (|uShapePoly uShapeTopLeft - uShapePoly uShapeOrigin| ≤
      (1 + ‖(uShapeTopLeft : EuclideanSpace ℝ (Fin 2)) - uShapeOrigin‖ ^ 2 * (1 : ℝ)⁻¹ ^ 2) *
        Metric.modulusOfContinuity uShapePoly 1) := by
  rw [uShapePoly_topLeft, uShapePoly_origin, norm_uShapeTopLeft_sub_origin_sq,
    modulusOfContinuity_uShapePoly_one]
  norm_num

/-- Universal refutation showing that the quadratic modulus-of-continuity inequality cannot hold
for all nonempty, compact, path-connected subsets $K \subseteq \mathbb{R}_+^N$ without assuming
convexity of $K$. -/
theorem not_forall_compact_lemma2 :
    ¬ (∀ (N : ℕ) (K : Set (EuclideanSpace ℝ (Fin N))),
      IsCompact K → K.Nonempty → IsPathConnected K → (∀ p ∈ K, ∀ k : Fin N, 0 ≤ p k) →
      ∀ (f : C(K, ℝ)) (x y : K) (δ : ℝ), 0 < δ →
        |f x - f y| ≤
          (1 + ‖(x : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2 * δ⁻¹ ^ 2) *
            Metric.modulusOfContinuity f δ) := by
  intro h
  exact uShapePoly_counterexample_lemma2
    (h 2 uShapeSet isCompact_uShapeSet uShapeSet_nonempty isPathConnected_uShapeSet
      uShapeSet_coord_nonneg uShapePoly uShapeTopLeft uShapeOrigin 1 zero_lt_one)

attribute [nolint defsWithUnderscore]
  uShapeBottom uShapeRight uShapeTop uShapeSet uShapeOrigin uShapeTopLeft uShapePoly

end Papers.arxiv_2302_04779
