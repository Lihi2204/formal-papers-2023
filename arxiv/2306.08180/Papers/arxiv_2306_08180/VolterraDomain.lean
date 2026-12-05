module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.TricomiVolterra

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Volterra Triangle Geometry and Tricomi Second-Kind Solvability

This module formalizes the Volterra slice $B_j(p)$ and triangle $T_j$ domains in $\mathbb{R}^2$
together with Theorem 2.1 of `arXiv:2306.08180v1`: every square-integrable
kernel $K \in L^2(T_j)$ ($j \in \{0, 1\}$, $-\infty < a < b < \infty$) extends canonically by zero
to a forward ($j = 0$) or backward ($j = 1$) $L^2$ Volterra kernel on $[a, b]^2$, so the second-kind
Volterra integral equation $g(p) = \int_{B_j(p)} K(p, \omega) f(\omega)\,\mathrm{d}\omega + f(p)$
admits a unique solution $f \in L^2([a, b])$ for every $g \in L^2([a, b])$, given explicitly by the
unconditionally convergent alternating Neumann series.

## Main declarations

* `Papers.arxiv_2306_08180.volterraSlice`, `Papers.arxiv_2306_08180.volterraTriangle`,
  `Papers.arxiv_2306_08180.volterraOpenPSlice`, `Papers.arxiv_2306_08180.volterraOffDiag`,
  `Papers.arxiv_2306_08180.isCompact_volterraTriangle`,
  `Papers.arxiv_2306_08180.convex_volterraTriangle`,
  `Papers.arxiv_2306_08180.uniqueDiffOn_volterraTriangle`,
  `Papers.arxiv_2306_08180.closure_volterraOffDiag_eq`.
* `Papers.arxiv_2306_08180.extendVolterraTriangleL2`,
  `Papers.arxiv_2306_08180.volterraTriangleIntegralCLM`,
  `Papers.arxiv_2306_08180.continuousVolterraKernelL2`,
  `Papers.arxiv_2306_08180.tricomi_volterra_second_kind_iff_eq_tsum`,
  `Papers.arxiv_2306_08180.tricomi_existsUnique_volterra_second_kind`,
  `Papers.arxiv_2306_08180.tricomi_existsUnique_volterra_second_kind_ae`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`):
  - `\label{tricomi}` (Theorem 2.1): `volterraSlice`, `volterraTriangle`,
    `extendVolterraTriangleL2`, `volterraTriangleIntegralCLM`,
    `tricomi_volterra_second_kind_iff_eq_tsum`,
    `tricomi_existsUnique_volterra_second_kind`,
    `tricomi_existsUnique_volterra_second_kind_ae`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Volterra slice and triangle geometry -/

/-- The Volterra integration slice
$B_j(p) = [a + j(p - a),\, p + j(b - p)]$, equal to $[a, p]$ when $j = 0$ and $[p, b]$ when
$j = 1$. -/
def volterraSlice (j : ℕ) (a b p : ℝ) : Set ℝ :=
  Icc (a + (j : ℝ) * (p - a)) (p + (j : ℝ) * (b - p))

theorem volterraSlice_def (j : ℕ) (a b p : ℝ) :
    volterraSlice j a b p = Icc (a + (j : ℝ) * (p - a)) (p + (j : ℝ) * (b - p)) := by rfl

@[simp, grind =]
theorem volterraSlice_zero (a b p : ℝ) : volterraSlice 0 a b p = Icc a p := by
  simp [volterraSlice]

@[simp, grind =]
theorem volterraSlice_one (a b p : ℝ) : volterraSlice 1 a b p = Icc p b := by
  simp [volterraSlice]

/-- For `j = 0` or `j = 1` and `p ∈ Icc a b`, `volterraSlice j a b p ⊆ Icc a b`. -/
theorem volterraSlice_subset_Icc {j : ℕ} (hj : j = 0 ∨ j = 1) {a b p : ℝ} (hp : p ∈ Icc a b) :
    volterraSlice j a b p ⊆ Icc a b := by
  rcases hj with rfl | rfl <;> intro ω hω
  · rw [volterraSlice_zero] at hω
    exact ⟨hω.1, hω.2.trans hp.2⟩
  · rw [volterraSlice_one] at hω
    exact ⟨hp.1.trans hω.1, hω.2⟩

/-- For `j = 0` or `j = 1` and `p ∈ Icc a b`, the diagonal point `p` lies in
`volterraSlice j a b p`. -/
theorem self_mem_volterraSlice {j : ℕ} (hj : j = 0 ∨ j = 1) {a b p : ℝ} (hp : p ∈ Icc a b) :
    p ∈ volterraSlice j a b p := by
  rcases hj with rfl | rfl <;> simp [hp.1, hp.2]

/-- On `volterraSlice j a b p` (`j = 0` or `j = 1`), the signed difference `(-1) ^ j * (p - ω)` is
nonnegative. -/
theorem nonneg_signed_sub_of_mem_volterraSlice {j : ℕ} (hj : j = 0 ∨ j = 1) {a b p ω : ℝ}
    (hω : ω ∈ volterraSlice j a b p) : 0 ≤ (-1 : ℝ) ^ j * (p - ω) := by
  rcases hj with rfl | rfl
  · rw [volterraSlice_zero] at hω
    linarith [hω.2]
  · rw [volterraSlice_one] at hω
    linarith [hω.1]

/-- Every Volterra slice `volterraSlice j a b p` is a Borel measurable set. -/
theorem measurableSet_volterraSlice (j : ℕ) (a b p : ℝ) :
    MeasurableSet (volterraSlice j a b p) :=
  measurableSet_Icc

/-- The closed Volterra triangle domain
$T_j = \{(p, \omega) \in \mathbb{R}^2 : a \le p \le b,\ \omega \in B_j(p)\}$. -/
def volterraTriangle (j : ℕ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ b ∧ q.2 ∈ volterraSlice j a b q.1}

theorem volterraTriangle_def (j : ℕ) (a b : ℝ) :
    volterraTriangle j a b =
      {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ b ∧ q.2 ∈ volterraSlice j a b q.1} := by rfl

theorem mem_volterraTriangle {j : ℕ} {a b : ℝ} {q : ℝ × ℝ} :
    q ∈ volterraTriangle j a b ↔ a ≤ q.1 ∧ q.1 ≤ b ∧ q.2 ∈ volterraSlice j a b q.1 := by rfl

@[simp, grind =]
theorem mem_volterraTriangle_zero {a b : ℝ} {q : ℝ × ℝ} :
    q ∈ volterraTriangle 0 a b ↔ a ≤ q.1 ∧ q.1 ≤ b ∧ a ≤ q.2 ∧ q.2 ≤ q.1 := by
  simp [volterraTriangle]

@[simp, grind =]
theorem mem_volterraTriangle_one {a b : ℝ} {q : ℝ × ℝ} :
    q ∈ volterraTriangle 1 a b ↔ a ≤ q.1 ∧ q.1 ≤ b ∧ q.1 ≤ q.2 ∧ q.2 ≤ b := by
  simp [volterraTriangle]

/-- Ordered-pair membership in `volterraTriangle`. -/
theorem mk_mem_volterraTriangle_iff {j : ℕ} {a b p ω : ℝ} :
    (p, ω) ∈ volterraTriangle j a b ↔ p ∈ Icc a b ∧ ω ∈ volterraSlice j a b p := by
  simp [volterraTriangle, mem_Icc, and_assoc]

/-- Diagonal points `(p, p)` with `p ∈ Icc a b` belong to `volterraTriangle j a b` for `j = 0` or
`j = 1`. -/
theorem diag_mem_volterraTriangle {j : ℕ} (hj : j = 0 ∨ j = 1) {a b p : ℝ} (hp : p ∈ Icc a b) :
    (p, p) ∈ volterraTriangle j a b :=
  mk_mem_volterraTriangle_iff.mpr ⟨hp, self_mem_volterraSlice hj hp⟩

/-- For `j = 0` or `j = 1`, `volterraTriangle j a b` is contained in `Icc a b ×ˢ Icc a b`. -/
theorem volterraTriangle_subset_Icc_prod {j : ℕ} (hj : j = 0 ∨ j = 1) (a b : ℝ) :
    volterraTriangle j a b ⊆ Icc a b ×ˢ Icc a b := by
  rintro ⟨p, ω⟩ hq
  rw [mk_mem_volterraTriangle_iff] at hq
  exact ⟨hq.1, volterraSlice_subset_Icc hj hq.1 hq.2⟩

/-- On `volterraTriangle j a b` (`j = 0` or `j = 1`), `(-1) ^ j * (q.1 - q.2)` is nonnegative. -/
theorem nonneg_signed_sub_of_mem_volterraTriangle {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {q : ℝ × ℝ} (hq : q ∈ volterraTriangle j a b) :
    0 ≤ (-1 : ℝ) ^ j * (q.1 - q.2) :=
  nonneg_signed_sub_of_mem_volterraSlice hj hq.2.2

/-- Linear segment points `(ω + t * (r - ω), ω)` stay inside `volterraTriangle j a b`. -/
theorem segment_mem_volterraTriangle {j : ℕ} (hj : j = 0 ∨ j = 1) {a b r ω t : ℝ}
    (hrω : (r, ω) ∈ volterraTriangle j a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (ω + (r - ω) * t, ω) ∈ volterraTriangle j a b := by
  rcases hj with rfl | rfl
  · rw [mem_volterraTriangle_zero] at hrω ⊢
    dsimp only at hrω ⊢
    have h1 : 0 ≤ (r - ω) * t := mul_nonneg (sub_nonneg.mpr hrω.2.2.2) ht.1
    have h2 : (r - ω) * t ≤ r - ω := mul_le_of_le_one_right (sub_nonneg.mpr hrω.2.2.2) ht.2
    exact ⟨by linarith, by linarith, hrω.2.2.1, by linarith⟩
  · rw [mem_volterraTriangle_one] at hrω ⊢
    dsimp only at hrω ⊢
    have h1 : 0 ≤ (ω - r) * t := mul_nonneg (sub_nonneg.mpr hrω.2.2.1) ht.1
    have h2 : (ω - r) * t ≤ ω - r := mul_le_of_le_one_right (sub_nonneg.mpr hrω.2.2.1) ht.2
    exact ⟨by linarith, by linarith, by linarith, hrω.2.2.2⟩

/-- Barycentric parameterization `(ω + j(r - ω) + (-1)^j(r - ω)t, ω)` stays inside `T_j`. -/
theorem barycentric_mem_volterraTriangle {j : ℕ} (hj : j = 0 ∨ j = 1) {a b r ω t : ℝ}
    (hrω : (r, ω) ∈ volterraTriangle j a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (ω + (j : ℝ) * (r - ω) + (-1 : ℝ) ^ j * (r - ω) * t, ω) ∈ volterraTriangle j a b := by
  rcases hj with rfl | rfl
  · simpa using segment_mem_volterraTriangle (Or.inl rfl) hrω ht
  · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmem := segment_mem_volterraTriangle (Or.inr rfl) hrω ht'
    convert hmem using 1
    ext
    · simp; ring
    · rfl

/-- The Volterra triangle `volterraTriangle j a b` is closed in `ℝ × ℝ`. -/
theorem isClosed_volterraTriangle (j : ℕ) (a b : ℝ) : IsClosed (volterraTriangle j a b) := by
  have heq : volterraTriangle j a b =
      {q : ℝ × ℝ | a ≤ q.1} ∩ ({q : ℝ × ℝ | q.1 ≤ b} ∩
        ({q : ℝ × ℝ | a + (j : ℝ) * (q.1 - a) ≤ q.2} ∩
          {q : ℝ × ℝ | q.2 ≤ q.1 + (j : ℝ) * (b - q.1)})) := by
    ext q
    simp [volterraTriangle, volterraSlice]
  rw [heq]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_snd).inter
        (isClosed_le continuous_snd (by fun_prop))))

/-- The Volterra triangle `volterraTriangle j a b` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_volterraTriangle (j : ℕ) (a b : ℝ) :
    MeasurableSet (volterraTriangle j a b) :=
  (isClosed_volterraTriangle j a b).measurableSet

/-- The Volterra triangle `volterraTriangle j a b` is compact in `ℝ × ℝ`. -/
theorem isCompact_volterraTriangle (j : ℕ) (a b : ℝ) : IsCompact (volterraTriangle j a b) := by
  by_cases hab : a ≤ b
  · refine ((isCompact_Icc (a := a) (b := b)).prod
        (isCompact_Icc (a := a) (b := b + (j : ℝ) * (b - a)))).of_isClosed_subset
      (isClosed_volterraTriangle j a b) ?_
    rintro ⟨p, ω⟩ ⟨hp1, hp2, hω1, hω2⟩
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨⟨hp1, hp2⟩, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · have hempty : volterraTriangle j a b = ∅ := by
      ext q
      simp only [volterraTriangle, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 _
      linarith
    rw [hempty]
    exact isCompact_empty

/-- For `j = 0` or `j = 1`, `volterraTriangle j a b` is convex in `ℝ × ℝ`. -/
theorem convex_volterraTriangle {j : ℕ} (hj : j = 0 ∨ j = 1) (a b : ℝ) :
    Convex ℝ (volterraTriangle j a b) := by
  have hlow : ∀ {u v c x y : ℝ}, 0 ≤ u → 0 ≤ v → u + v = 1 → c ≤ x → c ≤ y →
      c ≤ u * x + v * y := fun {u v c x y} hu hv huv hx hy ↦ calc
    c = (u + v) * c := by rw [huv, one_mul]
    _ = u * c + v * c := add_mul u v c
    _ ≤ u * x + v * y := add_le_add (mul_le_mul_of_nonneg_left hx hu)
        (mul_le_mul_of_nonneg_left hy hv)
  have hhigh : ∀ {u v c x y : ℝ}, 0 ≤ u → 0 ≤ v → u + v = 1 → x ≤ c → y ≤ c →
      u * x + v * y ≤ c := fun {u v c x y} hu hv huv hx hy ↦ calc
    u * x + v * y ≤ u * c + v * c := add_le_add (mul_le_mul_of_nonneg_left hx hu)
        (mul_le_mul_of_nonneg_left hy hv)
    _ = (u + v) * c := (add_mul u v c).symm
    _ = c := by rw [huv, one_mul]
  rcases hj with rfl | rfl <;> intro x hx y hy u v hu hv huv
  · rw [mem_volterraTriangle_zero] at hx hy ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    exact ⟨hlow hu hv huv hx.1 hy.1, hhigh hu hv huv hx.2.1 hy.2.1,
      hlow hu hv huv hx.2.2.1 hy.2.2.1,
      add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 hu) (mul_le_mul_of_nonneg_left hy.2.2.2 hv)⟩
  · rw [mem_volterraTriangle_one] at hx hy ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    exact ⟨hlow hu hv huv hx.1 hy.1, hhigh hu hv huv hx.2.1 hy.2.1,
      add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 hu) (mul_le_mul_of_nonneg_left hy.2.2.1 hv),
      hhigh hu hv huv hx.2.2.2 hy.2.2.2⟩

/-- For `j = 0` or `j = 1` and `a < b`, `volterraTriangle j a b` satisfies `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_volterraTriangle {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (volterraTriangle j a b) := by
  refine uniqueDiffOn_convex (convex_volterraTriangle hj a b) ?_
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | a < q.1 ∧ q.1 < b ∧
    a + (j : ℝ) * (q.1 - a) < q.2 ∧ q.2 < q.1 + (j : ℝ) * (b - q.1)}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))))
  have hU_sub : U ⊆ volterraTriangle j a b := fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le⟩
  rcases hj with rfl | rfl
  · refine ⟨((a + 2 * b) / 3, (2 * a + b) / 3), interior_maximal hU_sub hU_open ?_⟩
    simp only [U, mem_ofPred_eq, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨((2 * a + b) / 3, (a + 2 * b) / 3), interior_maximal hU_sub hU_open ?_⟩
    simp only [U, mem_ofPred_eq, Nat.cast_one, one_mul]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The off-diagonal $p$-slice `{p ∈ Icc a b | 0 < (-1) ^ j * (p - ω)}` at fixed `ω`. -/
def volterraOpenPSlice (j : ℕ) (a b ω : ℝ) : Set ℝ :=
  {p ∈ Icc a b | 0 < (-1 : ℝ) ^ j * (p - ω)}

theorem volterraOpenPSlice_def (j : ℕ) (a b ω : ℝ) :
    volterraOpenPSlice j a b ω = {p ∈ Icc a b | 0 < (-1 : ℝ) ^ j * (p - ω)} := by rfl

theorem mem_volterraOpenPSlice {j : ℕ} {a b ω p : ℝ} :
    p ∈ volterraOpenPSlice j a b ω ↔ p ∈ Icc a b ∧ 0 < (-1 : ℝ) ^ j * (p - ω) := by rfl

/-- For `j = 0` and `a ≤ ω`, `volterraOpenPSlice 0 a b ω = Ioc ω b`. -/
theorem volterraOpenPSlice_zero {a b ω : ℝ} (ha : a ≤ ω) :
    volterraOpenPSlice 0 a b ω = Ioc ω b := by
  ext p
  simp only [volterraOpenPSlice, pow_zero, one_mul, mem_ofPred_eq, mem_Icc, mem_Ioc]
  exact ⟨fun ⟨⟨_, hpb⟩, hωp⟩ ↦ ⟨by linarith, hpb⟩,
    fun ⟨hωp, hpb⟩ ↦ ⟨⟨by linarith, hpb⟩, by linarith⟩⟩

/-- For `j = 1` and `ω ≤ b`, `volterraOpenPSlice 1 a b ω = Ico a ω`. -/
theorem volterraOpenPSlice_one {a b ω : ℝ} (hb : ω ≤ b) :
    volterraOpenPSlice 1 a b ω = Ico a ω := by
  ext p
  simp only [volterraOpenPSlice, pow_one, mem_ofPred_eq, mem_Icc, mem_Ico]
  exact ⟨fun ⟨⟨hap, _⟩, hpω⟩ ↦ ⟨hap, by linarith⟩,
    fun ⟨hap, hpω⟩ ↦ ⟨⟨hap, by linarith⟩, by linarith⟩⟩

/-- For `j = 0` or `j = 1` and `ω ∈ Icc a b`, `volterraOpenPSlice j a b ω` has `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_volterraOpenPSlice {j : ℕ} (hj : j = 0 ∨ j = 1) {a b ω : ℝ}
    (hω : ω ∈ Icc a b) : UniqueDiffOn ℝ (volterraOpenPSlice j a b ω) := by
  rcases hj with rfl | rfl
  · rw [volterraOpenPSlice_zero hω.1]
    exact uniqueDiffOn_Ioc ω b
  · rw [volterraOpenPSlice_one hω.2]
    exact uniqueDiffOn_Ico a ω

/-- Whenever `a < b`, `volterraOpenPSlice j a b ω` has `UniqueDiffOn ℝ` for every `j` and `ω`. -/
theorem uniqueDiffOn_volterraOpenPSlice_of_lt (j : ℕ) {a b : ℝ} (hab : a < b) (ω : ℝ) :
    UniqueDiffOn ℝ (volterraOpenPSlice j a b ω) := by
  have heq : volterraOpenPSlice j a b ω =
      Icc a b ∩ {p : ℝ | 0 < (-1 : ℝ) ^ j * (p - ω)} := rfl
  rw [heq]
  exact (uniqueDiffOn_Icc hab).inter
    (isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const)))

/-- The off-diagonal Volterra triangle domain $T_{j,-} = \{q \in T_j : q.1 \ne q.2\}$. -/
def volterraOffDiag (j : ℕ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {q ∈ volterraTriangle j a b | q.1 ≠ q.2}

theorem volterraOffDiag_def (j : ℕ) (a b : ℝ) :
    volterraOffDiag j a b = {q ∈ volterraTriangle j a b | q.1 ≠ q.2} := by rfl

@[simp, grind =]
theorem mem_volterraOffDiag {j : ℕ} {a b : ℝ} {q : ℝ × ℝ} :
    q ∈ volterraOffDiag j a b ↔ q ∈ volterraTriangle j a b ∧ q.1 ≠ q.2 := by rfl

/-- Inclusion of `volterraOffDiag j a b` into `volterraTriangle j a b`. -/
theorem volterraOffDiag_subset (j : ℕ) (a b : ℝ) :
    volterraOffDiag j a b ⊆ volterraTriangle j a b :=
  sep_subset _ _

/-- For `j = 0` or `j = 1` and `ω ∈ Icc a b`, `(p, ω)` lies in `volterraOffDiag j a b` iff `p`
lies in `volterraOpenPSlice j a b ω`. -/
theorem mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b p ω : ℝ} (hω : ω ∈ Icc a b) :
    (p, ω) ∈ volterraOffDiag j a b ↔ p ∈ volterraOpenPSlice j a b ω := by
  rcases hj with rfl | rfl
  · rw [volterraOpenPSlice_zero hω.1]
    simp only [mem_volterraOffDiag, mem_volterraTriangle_zero, mem_Ioc]
    exact ⟨fun ⟨⟨_, hpb, _, hωp⟩, hne⟩ ↦ ⟨lt_of_le_of_ne hωp hne.symm, hpb⟩,
      fun ⟨hωp, hpb⟩ ↦ ⟨⟨hω.1.trans hωp.le, hpb, hω.1, hωp.le⟩, hωp.ne'⟩⟩
  · rw [volterraOpenPSlice_one hω.2]
    simp only [mem_volterraOffDiag, mem_volterraTriangle_one, mem_Ico]
    exact ⟨fun ⟨⟨hap, _, hpω, _⟩, hne⟩ ↦ ⟨hap, lt_of_le_of_ne hpω hne⟩,
      fun ⟨hap, hpω⟩ ↦ ⟨⟨hap, hpω.le.trans hω.2, hpω.le, hω.2⟩, hpω.ne⟩⟩

/-- On `volterraOffDiag j a b` (`j = 0` or `j = 1`), `(-1) ^ j * (q.1 - q.2)` is strictly
positive. -/
theorem pos_signed_sub_of_mem_volterraOffDiag {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {q : ℝ × ℝ} (hq : q ∈ volterraOffDiag j a b) :
    0 < (-1 : ℝ) ^ j * (q.1 - q.2) := by
  rcases hj with rfl | rfl
  · rw [mem_volterraOffDiag, mem_volterraTriangle_zero] at hq
    obtain ⟨⟨_, _, _, hωp⟩, hne⟩ := hq
    simp only [pow_zero, one_mul, sub_pos]
    exact lt_of_le_of_ne hωp hne.symm
  · rw [mem_volterraOffDiag, mem_volterraTriangle_one] at hq
    obtain ⟨⟨_, _, hpω, _⟩, hne⟩ := hq
    simp only [pow_one, neg_one_mul, neg_sub, sub_pos]
    exact lt_of_le_of_ne hpω hne

/-- For `j = 0` or `j = 1` and `a < b`, the off-diagonal triangle is dense in `T_j`:
`closure (volterraOffDiag j a b) = volterraTriangle j a b`. -/
theorem closure_volterraOffDiag_eq {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a < b) :
    closure (volterraOffDiag j a b) = volterraTriangle j a b := by
  refine Subset.antisymm
    (closure_minimal (volterraOffDiag_subset j a b) (isClosed_volterraTriangle j a b)) fun q hq ↦ ?_
  let q₀ : ℝ × ℝ :=
    if j = 0 then ((a + 2 * b) / 3, (2 * a + b) / 3) else ((2 * a + b) / 3, (a + 2 * b) / 3)
  have hq₀_mem : q₀ ∈ volterraTriangle j a b := by
    rcases hj with rfl | rfl <;>
      simp only [q₀, Nat.one_ne_zero, ↓reduceIte, mem_volterraTriangle_zero,
        mem_volterraTriangle_one] <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let u : ℕ → ℝ × ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 1)) • q + (1 / ((n : ℝ) + 1)) • q₀
  have htend : Tendsto u atTop (𝓝 q) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul_const q).add
      (h0.smul_const q₀)
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨convex_volterraTriangle hj a b hq hq₀_mem (sub_nonneg.mpr hn_le) hn_pos.le (by ring), ?_⟩
  rcases hj with rfl | rfl
  · rw [mem_volterraTriangle_zero] at hq
    exact (show (u n).2 < (u n).1 by
      simp only [u, q₀, ↓reduceIte, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      nlinarith [hq.2.2.2]).ne'
  · rw [mem_volterraTriangle_one] at hq
    exact (show (u n).1 < (u n).2 by
      simp only [u, q₀, Nat.one_ne_zero, ↓reduceIte, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      nlinarith [hq.2.2.1]).ne

/-! ### 2. Canonical $L^2(T_j)$ extension and Tricomi second-kind solvability (Theorem 2.1) -/

private lemma restrict_prod_volterraTriangle_eq {j : ℕ} (hj : j = 0 ∨ j = 1) (a b : ℝ) :
    ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))).restrict
        (volterraTriangle j a b) =
      volume.restrict (volterraTriangle j a b) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
    Measure.restrict_restrict_of_subset (volterraTriangle_subset_Icc_prod hj a b)]

/-- Indicator zero-extension of `K ∈ L^2(T_j; 𝕜)` belongs to `L^2([a, b]^2; 𝕜)`. -/
theorem memLp_indicator_volterraTriangle {𝕜 : Type*} [RCLike 𝕜] {j : ℕ}
    (hj : j = 0 ∨ j = 1) (a b : ℝ)
    (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b))) :
    MemLp ((volterraTriangle j a b).indicator K) 2
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  rw [memLp_indicator_iff_restrict (measurableSet_volterraTriangle j a b).nullMeasurableSet,
    restrict_prod_volterraTriangle_eq hj a b]
  exact Lp.memLp K

/-- Zero-extension of a square-integrable kernel `K ∈ L^2(T_j; 𝕜)` (`j = 0` or `j = 1`) to the
square `L^2([a, b]^2; 𝕜)`. -/
def extendVolterraTriangleL2 {𝕜 : Type*} [RCLike 𝕜] {j : ℕ} (hj : j = 0 ∨ j = 1) (a b : ℝ)
    (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b))) :
    Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) :=
  (memLp_indicator_volterraTriangle hj a b K).toLp ((volterraTriangle j a b).indicator K)

theorem extendVolterraTriangleL2_def {𝕜 : Type*} [RCLike 𝕜] {j : ℕ} (hj : j = 0 ∨ j = 1)
    (a b : ℝ) (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b))) :
    extendVolterraTriangleL2 hj a b K =
      (memLp_indicator_volterraTriangle hj a b K).toLp ((volterraTriangle j a b).indicator K) :=
  by rfl

/-- Pointwise a.e. characterization of `extendVolterraTriangleL2`. -/
theorem coeFn_extendVolterraTriangleL2 {𝕜 : Type*} [RCLike 𝕜] {j : ℕ} (hj : j = 0 ∨ j = 1)
    (a b : ℝ) (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b))) :
    (extendVolterraTriangleL2 hj a b K : ℝ × ℝ → 𝕜) =ᵐ[(volume.restrict (Icc a b)).prod
        (volume.restrict (Icc a b))]
      (volterraTriangle j a b).indicator K :=
  (memLp_indicator_volterraTriangle hj a b K).coeFn_toLp

/-- For `j = 0`, `extendVolterraTriangleL2` yields a forward $L^2$ Volterra kernel on `[a, b]`. -/
theorem isForwardVolterraKernelL2_extendVolterraTriangleL2 {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ)
    (K : Lp 𝕜 2 (volume.restrict (volterraTriangle 0 a b))) :
    IsForwardVolterraKernelL2 a b (extendVolterraTriangleL2 (Or.inl rfl) a b K) := by
  rw [isForwardVolterraKernelL2_iff]
  filter_upwards [coeFn_extendVolterraTriangleL2 (Or.inl rfl) a b K] with q hq hlt
  have hnot : q ∉ volterraTriangle 0 a b := by
    rw [mem_volterraTriangle_zero]
    rintro ⟨_, _, _, hle⟩
    linarith
  rw [hq, indicator_of_notMem hnot]

/-- For `j = 1`, `extendVolterraTriangleL2` yields a backward $L^2$ Volterra kernel on `[a, b]`. -/
theorem isBackwardVolterraKernelL2_extendVolterraTriangleL2 {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ)
    (K : Lp 𝕜 2 (volume.restrict (volterraTriangle 1 a b))) :
    IsBackwardVolterraKernelL2 a b (extendVolterraTriangleL2 (Or.inr rfl) a b K) := by
  rw [isBackwardVolterraKernelL2_iff]
  filter_upwards [coeFn_extendVolterraTriangleL2 (Or.inr rfl) a b K] with q hq hlt
  have hnot : q ∉ volterraTriangle 1 a b := by
    rw [mem_volterraTriangle_one]
    rintro ⟨_, _, hle, _⟩
    linarith
  rw [hq, indicator_of_notMem hnot]

/-- Bounded Volterra integral operator `f ↦ (p ↦ ∫ ω in B_j(p), K (p, ω) * f ω)` on
`L^2([a, b]; 𝕜)` associated with `K ∈ L^2(T_j; 𝕜)`. -/
def volterraTriangleIntegralCLM {𝕜 : Type*} [RCLike 𝕜] {j : ℕ} (hj : j = 0 ∨ j = 1) (a b : ℝ)
    (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b))) :
    Lp 𝕜 2 (volume.restrict (Icc a b)) →L[𝕜] Lp 𝕜 2 (volume.restrict (Icc a b)) :=
  hilbertSchmidtIntegralCLM (extendVolterraTriangleL2 hj a b K)

theorem volterraTriangleIntegralCLM_def {𝕜 : Type*} [RCLike 𝕜] {j : ℕ} (hj : j = 0 ∨ j = 1)
    (a b : ℝ) (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b))) :
    volterraTriangleIntegralCLM hj a b K =
      hilbertSchmidtIntegralCLM (extendVolterraTriangleL2 hj a b K) := by rfl

/-- Pointwise a.e. slice formula `(volterraTriangleIntegralCLM hj a b K f)(p) =
∫ ω in B_j(p), K (p, ω) * f ω`. -/
theorem coeFn_volterraTriangleIntegralCLM {𝕜 : Type*} [RCLike 𝕜] {j : ℕ} (hj : j = 0 ∨ j = 1)
    (a b : ℝ) (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b)))
    (f : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)),
      volterraTriangleIntegralCLM hj a b K f p =
        ∫ ω in volterraSlice j a b p, K (p, ω) * f ω := by
  have hslice_ae := Measure.ae_ae_of_ae_prod (coeFn_extendVolterraTriangleL2 hj a b K)
  rcases hj with rfl | rfl
  · filter_upwards [(isForwardVolterraKernelL2_extendVolterraTriangleL2 a b K
        ).coeFn_hilbertSchmidtIntegralCLM f, hslice_ae,
      ae_restrict_mem measurableSet_Icc] with p hp hKslice hp_mem
    rw [volterraTriangleIntegralCLM_def, hp, volterraSlice_zero]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [ae_imp_of_ae_restrict hKslice] with ω hω hω_mem
    have hω_Icc : ω ∈ Icc a b := ⟨hω_mem.1, hω_mem.2.trans hp_mem.2⟩
    have hmemT : (p, ω) ∈ volterraTriangle 0 a b :=
      mk_mem_volterraTriangle_iff.mpr ⟨hp_mem, by simpa using hω_mem⟩
    rw [hω hω_Icc, indicator_of_mem hmemT]
  · filter_upwards [(isBackwardVolterraKernelL2_extendVolterraTriangleL2 a b K
        ).coeFn_hilbertSchmidtIntegralCLM f, hslice_ae,
      ae_restrict_mem measurableSet_Icc] with p hp hKslice hp_mem
    rw [volterraTriangleIntegralCLM_def, hp, volterraSlice_one]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [ae_imp_of_ae_restrict hKslice] with ω hω hω_mem
    have hω_Icc : ω ∈ Icc a b := ⟨hp_mem.1.trans hω_mem.1, hω_mem.2⟩
    have hmemT : (p, ω) ∈ volterraTriangle 1 a b :=
      mk_mem_volterraTriangle_iff.mpr ⟨hp_mem, by simpa using hω_mem⟩
    rw [hω hω_Icc, indicator_of_mem hmemT]

/-- Every continuous function `K : ℝ × ℝ → 𝕜` on `volterraTriangle j a b` belongs to
`L^2(T_j; 𝕜)`. -/
theorem memLp_volterraTriangle_of_continuousOn {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) (a b : ℝ)
    {K : ℝ × ℝ → 𝕜} (hK : ContinuousOn K (volterraTriangle j a b)) :
    MemLp K 2 (volume.restrict (volterraTriangle j a b)) := by
  have : Fact (volume (volterraTriangle j a b) < ⊤) :=
    ⟨(isCompact_volterraTriangle j a b).measure_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hK
  exact MemLp.of_bound (hK.aestronglyMeasurable (measurableSet_volterraTriangle j a b)) C
    ((ae_restrict_mem (measurableSet_volterraTriangle j a b)).mono fun q hq ↦ hC q hq)

/-- Canonical `L^2(T_j; 𝕜)` kernel element associated with a continuous function on `T_j`. -/
def continuousVolterraKernelL2 {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) (a b : ℝ)
    (K : ℝ × ℝ → 𝕜) (hK : ContinuousOn K (volterraTriangle j a b)) :
    Lp 𝕜 2 (volume.restrict (volterraTriangle j a b)) :=
  (memLp_volterraTriangle_of_continuousOn j a b hK).toLp K

theorem continuousVolterraKernelL2_def {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) (a b : ℝ)
    (K : ℝ × ℝ → 𝕜) (hK : ContinuousOn K (volterraTriangle j a b)) :
    continuousVolterraKernelL2 j a b K hK =
      (memLp_volterraTriangle_of_continuousOn j a b hK).toLp K := by rfl

theorem coeFn_continuousVolterraKernelL2 {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) (a b : ℝ)
    (K : ℝ × ℝ → 𝕜) (hK : ContinuousOn K (volterraTriangle j a b)) :
    (continuousVolterraKernelL2 j a b K hK : ℝ × ℝ → 𝕜) =ᵐ[volume.restrict
        (volterraTriangle j a b)] K :=
  (memLp_volterraTriangle_of_continuousOn j a b hK).coeFn_toLp

/-- Pointwise a.e. slice action for `continuousVolterraKernelL2`. -/
theorem coeFn_volterraTriangleIntegralCLM_continuous {𝕜 : Type*} [RCLike 𝕜] {j : ℕ}
    (hj : j = 0 ∨ j = 1) (a b : ℝ) {K : ℝ × ℝ → 𝕜}
    (hK : ContinuousOn K (volterraTriangle j a b))
    (f : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)),
      volterraTriangleIntegralCLM hj a b (continuousVolterraKernelL2 j a b K hK) f p =
        ∫ ω in volterraSlice j a b p, K (p, ω) * f ω := by
  have haeT : ∀ᵐ q ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))),
      q ∈ volterraTriangle j a b →
        continuousVolterraKernelL2 j a b K hK q = K q := by
    rw [← ae_restrict_iff' (measurableSet_volterraTriangle j a b),
      restrict_prod_volterraTriangle_eq hj a b]
    exact coeFn_continuousVolterraKernelL2 j a b K hK
  filter_upwards [coeFn_volterraTriangleIntegralCLM hj a b
      (continuousVolterraKernelL2 j a b K hK) f,
    Measure.ae_ae_of_ae_prod haeT, ae_restrict_mem measurableSet_Icc] with p hp hKslice hp_mem
  rw [hp]
  refine setIntegral_congr_ae (measurableSet_volterraSlice j a b p) ?_
  filter_upwards [ae_imp_of_ae_restrict hKslice] with ω hω hω_slice
  rw [hω (volterraSlice_subset_Icc hj hp_mem hω_slice)
    (mk_mem_volterraTriangle_iff.mpr ⟨hp_mem, hω_slice⟩)]

/-- **Alternating Neumann-series characterization for Tricomi's second-kind Volterra equation**:
for `j = 0` or `j = 1` and `K ∈ L^2(T_j; 𝕜)`,
`volterraTriangleIntegralCLM hj a b K f + f = g` holds iff `f` equals the unconditionally
convergent alternating Neumann series `∑' m : ℕ, (-1 : 𝕜) ^ m • (T_K ^ m) g`. -/
theorem tricomi_volterra_second_kind_iff_eq_tsum {𝕜 : Type*} [RCLike 𝕜] {j : ℕ}
    (hj : j = 0 ∨ j = 1) {a b : ℝ}
    (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b)))
    {f g : Lp 𝕜 2 (volume.restrict (Icc a b))} :
    volterraTriangleIntegralCLM hj a b K f + f = g ↔
      f = ∑' m : ℕ, (-1 : 𝕜) ^ m • ((volterraTriangleIntegralCLM hj a b K) ^ m) g := by
  rcases hj with rfl | rfl
  · exact (isForwardVolterraKernelL2_extendVolterraTriangleL2 a b K).add_eq_iff_eq_tsum
  · exact (isBackwardVolterraKernelL2_extendVolterraTriangleL2 a b K).add_eq_iff_eq_tsum

/-- **Tricomi's theorem on second-kind $L^2$ Volterra equations (`\label{tricomi}`, operator
form)**: for `j = 0` or `j = 1`, `K ∈ L^2(T_j; 𝕜)`, and every `g ∈ L^2([a, b]; 𝕜)`, there exists a
unique `f ∈ L^2([a, b]; 𝕜)` satisfying `volterraTriangleIntegralCLM hj a b K f + f = g`. -/
theorem tricomi_existsUnique_volterra_second_kind {𝕜 : Type*} [RCLike 𝕜] {j : ℕ}
    (hj : j = 0 ∨ j = 1) {a b : ℝ}
    (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b)))
    (g : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    ∃! f : Lp 𝕜 2 (volume.restrict (Icc a b)),
      volterraTriangleIntegralCLM hj a b K f + f = g := by
  rcases hj with rfl | rfl
  · exact (isForwardVolterraKernelL2_extendVolterraTriangleL2 a b K).existsUnique_add_eq g
  · exact (isBackwardVolterraKernelL2_extendVolterraTriangleL2 a b K).existsUnique_add_eq g

/-- **Tricomi's theorem on second-kind $L^2$ Volterra equations (`\label{tricomi}`, pointwise a.e.
integral form)**: for `j = 0` or `j = 1`, `a, b : ℝ`, `K ∈ L^2(T_j; 𝕜)`, and every
`g ∈ L^2([a, b]; 𝕜)`, there exists a unique `f ∈ L^2([a, b]; 𝕜)` such that
`(∫ ω in B_j(p), K (p, ω) * f ω) + f p = g p` for almost every `p ∈ [a, b]`. -/
theorem tricomi_existsUnique_volterra_second_kind_ae {𝕜 : Type*} [RCLike 𝕜] {j : ℕ}
    (hj : j = 0 ∨ j = 1) {a b : ℝ}
    (K : Lp 𝕜 2 (volume.restrict (volterraTriangle j a b)))
    (g : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    ∃! f : Lp 𝕜 2 (volume.restrict (Icc a b)),
      ∀ᵐ p ∂(volume.restrict (Icc a b)),
        (∫ ω in volterraSlice j a b p, K (p, ω) * f ω) + f p = g p := by
  have hequiv : ∀ f : Lp 𝕜 2 (volume.restrict (Icc a b)),
      (∀ᵐ p ∂(volume.restrict (Icc a b)),
          (∫ ω in volterraSlice j a b p, K (p, ω) * f ω) + f p = g p) ↔
        volterraTriangleIntegralCLM hj a b K f + f = g := by
    intro f
    rw [Lp.ext_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [Lp.coeFn_add (volterraTriangleIntegralCLM hj a b K f) f,
        coeFn_volterraTriangleIntegralCLM hj a b K f, h] with p hadd hT hp
      rw [Pi.add_apply] at hadd
      rw [hadd, hT, hp]
    · filter_upwards [Lp.coeFn_add (volterraTriangleIntegralCLM hj a b K f) f,
        coeFn_volterraTriangleIntegralCLM hj a b K f, h] with p hadd hT hp
      rw [Pi.add_apply] at hadd
      rw [← hT, ← hadd, hp]
  simpa only [hequiv] using tricomi_existsUnique_volterra_second_kind hj K g

end Papers.arxiv_2306_08180

end
end
