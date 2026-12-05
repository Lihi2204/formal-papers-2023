module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaïl Baaj, "Chebyshev distances
   associated to the second members of systems of Max-product/Lukasiewicz Fuzzy relational
   equations", arXiv:2302.08554 (v1), https://arxiv.org/abs/2302.08554v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UnitInterval
public import PaperLib.Order.Lattice.TriangularNorm
public import PaperLib.Order.Lattice.TriangularNormDuality
public import PaperLib.Order.Lattice.ResiduatedTriangularNorm
public import PaperLib.Logic.ManyValued.Aggregation
public import PaperLib.Logic.ManyValued.FuzzyImplication
public import PaperLib.Logic.ManyValued.CompositionalInference

/-!
# Background on $\max$-$T$ Systems of Fuzzy Relational Equations

This module formalizes Sections 2.1–2.3 of Ismaïl Baaj, "Chebyshev distances associated to the
second members of systems of Max-product/Lukasiewicz Fuzzy relational equations"
(`arXiv:2302.08554v1`), covering:

1. Matrix order on $[0, 1]^{n \times m}$, positive parts, upper/lower $\delta$-shifts on scalars
   and vectors, and the Chebyshev ($L_\infty$) distance characterization.
2. Continuous triangular norms $T$, their residual implicators $\mathcal{I}_T$, right-continuity
   in the second argument, and explicit formulas for the Goguen ($T_P$) and Łukasiewicz ($T_L$)
   implications.
3. Systems $A \Box_T^{\max} x = b$, the potential greatest solution
   $e = A^t \Box_{\mathcal{I}_T}^{\min} b$, consistency characterization, and the idempotent,
   monotone, right-continuous operator $F$.

## Main declarations

- `matrixLe`, `posPart`, `upperShift`, `lowerShift`, `lowerShiftVec`, `upperShiftVec`,
  `abs_sub_le_iff_lowerShift_le_and_le_upperShift`, `dist_vec_eq_sup'`, `dist_vec_eq_piLp_norm`,
  `dist_vec_le_one`, `dist_vec_le_iff`: Section 2.1 notations and Chebyshev norm bounds.
- `resid_isGreatest`, `mul_resid_le`, `mul_le_iff_le_resid`, `le_resid_mul`,
  `resid_anti_left`, `resid_mono_right`, `resid_isLeftContinuousFirst`,
  `resid_isRightContinuousSecond`, `goguenImplication_eq_ite`, `product_resid_eq_goguen`,
  `lukasiewicz_resid_eq_lukasiewicz`: Section 2.2 continuous t-norm residua and canonical cases.
- `maxTProd`, `minResidProd`, `IsConsistentMaxT`, `solutionSetMaxT`, `consistencyOp`,
  `le_minResidProd_maxTProd`, `isGreatest_minResidProd_of_isConsistentMaxT`,
  `isConsistentMaxT_iff_maxTProd_minResidProd_eq`, `consistencyOp_le`,
  `consistencyOp_eq_self_iff_isConsistentMaxT`, `consistencyOp_idempotent`,
  `consistencyOp_monotone`, `consistencyOp_rightContinuous`: Section 2.3 $\max$-$T$ systems and
  properties of $F$.

## Source correspondence

From `main.tex` (Section 2.1–2.3):

- Section 2.1: `matrixLe`, `posPart`, `upperShift`, `lowerShift`,
   (`abs_sub_le_iff_lowerShift_le_and_le_upperShift`),
   (`lowerShiftVec`, `upperShiftVec`),
   (`dist_vec_le_iff`), `dist_vec_eq_sup'`, `dist_vec_eq_piLp_norm`,
  `dist_vec_le_one`.
- Section 2.2: `resid_isGreatest`, `mul_resid_le`, `mul_le_iff_le_resid`, `le_resid_mul`,
  `resid_anti_left`, `resid_mono_right`, `resid_isLeftContinuousFirst`,
  `resid_isRightContinuousSecond`,  (`goguenImplication_eq_ite`,
  `product_resid_eq_goguen`),  (`lukasiewicz_resid_eq_lukasiewicz`).
- Section 2.3:  (`maxTProd`, `IsConsistentMaxT`),
   (`minResidProd`),
   (`isConsistentMaxT_iff_maxTProd_minResidProd_eq`),
   (`solutionSetMaxT`),
   (`consistencyOp`),
   (`consistencyOp_le`, `consistencyOp_eq_self_iff_isConsistentMaxT`,
  `consistencyOp_idempotent`, `consistencyOp_monotone`, `consistencyOp_rightContinuous`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_08554

open Filter Topology unitInterval

/-! ### Section 2.1: Notations, shifts, and Chebyshev norm -/

section Notations

/-- Entrywise partial order on matrices in $[0, 1]^{n \times m}$: $A \le B$ iff $A_{ij} \le B_{ij}$
for all $i, j$. -/
def matrixLe {n m : ℕ} (A B : Matrix (Fin n) (Fin m) unitInterval) : Prop :=
  ∀ i j, A i j ≤ B i j

/-- Definitional unfolding of `matrixLe`. -/
@[simp, grind =]
lemma matrixLe_iff {n m : ℕ} (A B : Matrix (Fin n) (Fin m) unitInterval) :
    matrixLe A B ↔ ∀ i j, A i j ≤ B i j := Iff.rfl

/-- Reflexivity of `matrixLe`. -/
lemma matrixLe_refl {n m : ℕ} (A : Matrix (Fin n) (Fin m) unitInterval) : matrixLe A A :=
  fun _ _ ↦ le_rfl

/-- Transitivity of `matrixLe`. -/
lemma matrixLe_trans {n m : ℕ} {A B C : Matrix (Fin n) (Fin m) unitInterval}
    (hAB : matrixLe A B) (hBC : matrixLe B C) : matrixLe A C :=
  fun i j ↦ (hAB i j).trans (hBC i j)

/-- Antisymmetry of `matrixLe`. -/
lemma matrixLe_antisymm {n m : ℕ} {A B : Matrix (Fin n) (Fin m) unitInterval}
    (hAB : matrixLe A B) (hBA : matrixLe B A) : A = B :=
  Matrix.ext fun i j ↦ le_antisymm (hAB i j) (hBA i j)

/-- Positive part $x^+ = \max(x, 0)$ of a real number $x$. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max x 0 := rfl

/-- The positive part $x^+$ is always nonnegative. -/
@[simp, grind .]
lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

/-- Characterization of $x^+ \le y$: equivalently $x \le y$ and $0 \le y$. -/
@[simp, grind =]
lemma posPart_le_iff {x y : ℝ} : posPart x ≤ y ↔ x ≤ y ∧ 0 ≤ y := max_le_iff

/-- Characterization of $x^+ = 0$: equivalently $x \le 0$. -/
@[simp, grind =]
lemma posPart_eq_zero_iff {x : ℝ} : posPart x = 0 ↔ x ≤ 0 := max_eq_right_iff

/-- For $x \ge 0$, $x^+ = x$. -/
lemma posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

/-- For $x \le 0$, $x^+ = 0$. -/
lemma posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

/-- Upper $\delta$-shift $\overline{z}(\delta) = \min(z + \delta, 1)$ on $[0, 1]$. -/
def upperShift (z δ : unitInterval) : unitInterval :=
  ⟨min ((z : ℝ) + (δ : ℝ)) 1, le_min (add_nonneg z.2.1 δ.2.1) zero_le_one, min_le_right _ _⟩

/-- Real coercion of `upperShift z δ` equals $\min(z + \delta, 1)$. -/
@[simp, grind =]
lemma coe_upperShift (z δ : unitInterval) :
    (upperShift z δ : ℝ) = min ((z : ℝ) + (δ : ℝ)) 1 := rfl

/-- Shifting upward by $0$ leaves $z \in [0, 1]$ unchanged. -/
@[simp, grind =]
lemma upperShift_zero (z : unitInterval) : upperShift z 0 = z :=
  Subtype.ext (by simp [min_eq_left z.2.2])

/-- Shifting upward by $1$ sends any $z \in [0, 1]$ to $1$. -/
@[simp, grind =]
lemma upperShift_one (z : unitInterval) : upperShift z 1 = 1 :=
  Subtype.ext (by simp [min_eq_right (le_add_of_nonneg_left z.2.1)])

/-- Upper $\delta$-shift dominates the base point: $z \le \overline{z}(\delta)$. -/
lemma le_upperShift (z δ : unitInterval) : z ≤ upperShift z δ :=
  Subtype.coe_le_coe.mp <| le_min (le_add_of_nonneg_right δ.2.1) z.2.2

/-- Upper $\delta$-shift is monotone in the base point $z$. -/
lemma upperShift_mono_left (δ : unitInterval) : Monotone (fun z ↦ upperShift z δ) :=
  fun _ _ h ↦ Subtype.coe_le_coe.mp <|
    min_le_min (add_le_add_left (Subtype.coe_le_coe.mpr h) _) le_rfl

/-- Upper $\delta$-shift is monotone in the shift parameter $\delta$. -/
lemma upperShift_mono_right (z : unitInterval) : Monotone (upperShift z) :=
  fun _ _ h ↦ Subtype.coe_le_coe.mp <|
    min_le_min (add_le_add_right (Subtype.coe_le_coe.mpr h) _) le_rfl

/-- Joint continuity of `upperShift` on $[0, 1] \times [0, 1]$. -/
@[continuity, fun_prop]
lemma continuous_upperShift :
    Continuous (fun p : unitInterval × unitInterval ↦ upperShift p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_fst.subtype_val.add continuous_snd.subtype_val).min continuous_const) _

/-- Continuity of `upperShift z` in the shift parameter $\delta$. -/
@[continuity, fun_prop]
lemma continuous_upperShift_right (z : unitInterval) : Continuous (upperShift z) :=
  continuous_upperShift.comp (continuous_const.prodMk continuous_id)

/-- Lower $\delta$-shift $\underline{z}(\delta) = \max(z - \delta, 0)$ on $[0, 1]$. -/
def lowerShift (z δ : unitInterval) : unitInterval :=
  ⟨max ((z : ℝ) - (δ : ℝ)) 0, le_max_right _ _,
    max_le (sub_le_self _ δ.2.1 |>.trans z.2.2) zero_le_one⟩

/-- Real coercion of `lowerShift z δ` equals $\max(z - \delta, 0)$. -/
@[simp, grind =]
lemma coe_lowerShift (z δ : unitInterval) :
    (lowerShift z δ : ℝ) = max ((z : ℝ) - (δ : ℝ)) 0 := rfl

/-- Real coercion of `lowerShift z δ` expressed via `posPart`. -/
lemma coe_lowerShift_eq_posPart (z δ : unitInterval) :
    (lowerShift z δ : ℝ) = posPart ((z : ℝ) - (δ : ℝ)) := rfl

/-- Shifting downward by $0$ leaves $z \in [0, 1]$ unchanged. -/
@[simp, grind =]
lemma lowerShift_zero (z : unitInterval) : lowerShift z 0 = z :=
  Subtype.ext (by simp [max_eq_left z.2.1])

/-- Shifting downward by $1$ sends any $z \in [0, 1]$ to $0$. -/
@[simp, grind =]
lemma lowerShift_one (z : unitInterval) : lowerShift z 1 = 0 :=
  Subtype.ext (by simp [max_eq_right (sub_nonpos.mpr z.2.2)])

/-- Lower $\delta$-shift is bounded above by the base point: $\underline{z}(\delta) \le z$. -/
lemma lowerShift_le (z δ : unitInterval) : lowerShift z δ ≤ z :=
  Subtype.coe_le_coe.mp <| max_le (sub_le_self _ δ.2.1) z.2.1

/-- Lower $\delta$-shift is monotone in the base point $z$. -/
lemma lowerShift_mono_left (δ : unitInterval) : Monotone (fun z ↦ lowerShift z δ) :=
  fun _ _ h ↦ Subtype.coe_le_coe.mp <|
    max_le_max (sub_le_sub_right (Subtype.coe_le_coe.mpr h) _) le_rfl

/-- Lower $\delta$-shift is antitone in the shift parameter $\delta$. -/
lemma lowerShift_anti_right (z : unitInterval) : Antitone (lowerShift z) :=
  fun _ _ h ↦ Subtype.coe_le_coe.mp <|
    max_le_max (sub_le_sub_left (Subtype.coe_le_coe.mpr h) _) le_rfl

/-- Joint continuity of `lowerShift` on $[0, 1] \times [0, 1]$. -/
@[continuity, fun_prop]
lemma continuous_lowerShift :
    Continuous (fun p : unitInterval × unitInterval ↦ lowerShift p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_fst.subtype_val.sub continuous_snd.subtype_val).max continuous_const) _

/-- Continuity of `lowerShift z` in the shift parameter $\delta$. -/
@[continuity, fun_prop]
lemma continuous_lowerShift_right (z : unitInterval) : Continuous (lowerShift z) :=
  continuous_lowerShift.comp (continuous_const.prodMk continuous_id)

/-- For $x, y, \delta \in [0, 1]$, $|x - y| \le \delta$ if and only if
$\underline{x}(\delta) \le y \le \overline{x}(\delta)$. -/
theorem abs_sub_le_iff_lowerShift_le_and_le_upperShift (x y δ : unitInterval) :
    |(x : ℝ) - (y : ℝ)| ≤ (δ : ℝ) ↔ lowerShift x δ ≤ y ∧ y ≤ upperShift x δ := by
  rw [abs_sub_le_iff, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe,
    coe_lowerShift, coe_upperShift, max_le_iff, le_min_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨by linarith, y.2.1⟩, ⟨by linarith, y.2.2⟩⟩,
    fun ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Componentwise lower $\delta$-shift $\underline{b}(\delta)$ of a vector $b \in [0, 1]^n$. -/
def lowerShiftVec {n : ℕ} (b : Fin n → unitInterval) (δ : unitInterval) :
    Fin n → unitInterval :=
  fun i ↦ lowerShift (b i) δ

/-- Componentwise evaluation of `lowerShiftVec`. -/
@[simp, grind =]
lemma lowerShiftVec_apply {n : ℕ} (b : Fin n → unitInterval) (δ : unitInterval) (i : Fin n) :
    lowerShiftVec b δ i = lowerShift (b i) δ := rfl

/-- Shifting a vector downward by $0$ leaves it unchanged. -/
@[simp, grind =]
lemma lowerShiftVec_zero {n : ℕ} (b : Fin n → unitInterval) : lowerShiftVec b 0 = b :=
  funext fun i ↦ lowerShift_zero (b i)

/-- Shifting a vector downward by $1$ yields the zero vector. -/
@[simp, grind =]
lemma lowerShiftVec_one {n : ℕ} (b : Fin n → unitInterval) : lowerShiftVec b 1 = 0 :=
  funext fun i ↦ lowerShift_one (b i)

/-- Lower $\delta$-shifted vector is bounded above by $b$: $\underline{b}(\delta) \le b$. -/
lemma lowerShiftVec_le {n : ℕ} (b : Fin n → unitInterval) (δ : unitInterval) :
    lowerShiftVec b δ ≤ b :=
  fun i ↦ lowerShift_le (b i) δ

/-- `lowerShiftVec` is monotone in the vector $b$. -/
lemma lowerShiftVec_mono_left {n : ℕ} (δ : unitInterval) :
    Monotone (fun b : Fin n → unitInterval ↦ lowerShiftVec b δ) :=
  fun _ _ h i ↦ lowerShift_mono_left δ (h i)

/-- `lowerShiftVec` is antitone in the shift parameter $\delta$. -/
lemma lowerShiftVec_anti_right {n : ℕ} (b : Fin n → unitInterval) :
    Antitone (lowerShiftVec b) :=
  fun _ _ h i ↦ lowerShift_anti_right (b i) h

/-- Continuity of `lowerShiftVec b` in the shift parameter $\delta$. -/
@[continuity, fun_prop]
lemma continuous_lowerShiftVec {n : ℕ} (b : Fin n → unitInterval) :
    Continuous (lowerShiftVec b) :=
  continuous_pi fun i ↦ continuous_lowerShift_right (b i)

/-- Componentwise upper $\delta$-shift $\overline{b}(\delta)$ of a vector $b \in [0, 1]^n$. -/
def upperShiftVec {n : ℕ} (b : Fin n → unitInterval) (δ : unitInterval) :
    Fin n → unitInterval :=
  fun i ↦ upperShift (b i) δ

/-- Componentwise evaluation of `upperShiftVec`. -/
@[simp, grind =]
lemma upperShiftVec_apply {n : ℕ} (b : Fin n → unitInterval) (δ : unitInterval) (i : Fin n) :
    upperShiftVec b δ i = upperShift (b i) δ := rfl

/-- Shifting a vector upward by $0$ leaves it unchanged. -/
@[simp, grind =]
lemma upperShiftVec_zero {n : ℕ} (b : Fin n → unitInterval) : upperShiftVec b 0 = b :=
  funext fun i ↦ upperShift_zero (b i)

/-- Shifting a vector upward by $1$ yields the constant-$1$ vector. -/
@[simp, grind =]
lemma upperShiftVec_one {n : ℕ} (b : Fin n → unitInterval) : upperShiftVec b 1 = 1 :=
  funext fun i ↦ upperShift_one (b i)

/-- Upper $\delta$-shifted vector dominates $b$: $b \le \overline{b}(\delta)$. -/
lemma le_upperShiftVec {n : ℕ} (b : Fin n → unitInterval) (δ : unitInterval) :
    b ≤ upperShiftVec b δ :=
  fun i ↦ le_upperShift (b i) δ

/-- `upperShiftVec` is monotone in the vector $b$. -/
lemma upperShiftVec_mono_left {n : ℕ} (δ : unitInterval) :
    Monotone (fun b : Fin n → unitInterval ↦ upperShiftVec b δ) :=
  fun _ _ h i ↦ upperShift_mono_left δ (h i)

/-- `upperShiftVec` is monotone in the shift parameter $\delta$. -/
lemma upperShiftVec_mono_right {n : ℕ} (b : Fin n → unitInterval) :
    Monotone (upperShiftVec b) :=
  fun _ _ h i ↦ upperShift_mono_right (b i) h

/-- Continuity of `upperShiftVec b` in the shift parameter $\delta$. -/
@[continuity, fun_prop]
lemma continuous_upperShiftVec {n : ℕ} (b : Fin n → unitInterval) :
    Continuous (upperShiftVec b) :=
  continuous_pi fun i ↦ continuous_upperShift_right (b i)

/-- For $n \neq 0$, the product metric distance on `Fin n → unitInterval` equals
$\max_{1 \le i \le n} |b_i - c_i|$. -/
theorem dist_vec_eq_sup' {n : ℕ} [NeZero n] (b c : Fin n → unitInterval) :
    dist b c = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |(b i : ℝ) - (c i : ℝ)|) := by
  have hnonneg :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |(b i : ℝ) - (c i : ℝ)|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |(b i : ℝ) - (c i : ℝ)|) (Finset.mem_univ 0))
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff hnonneg]
    intro i
    rw [Subtype.dist_eq, Real.dist_eq]
    exact Finset.le_sup' (fun i ↦ |(b i : ℝ) - (c i : ℝ)|) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [← Real.dist_eq, ← Subtype.dist_eq]
    exact dist_le_pi_dist b c i

/-- The product metric distance on `Fin n → unitInterval` equals the $L^\infty$ norm
`‖WithLp.toLp ⊤ (fun i ↦ (b i : ℝ) - (c i : ℝ))‖`. -/
theorem dist_vec_eq_piLp_norm {n : ℕ} (b c : Fin n → unitInterval) :
    dist b c = ‖WithLp.toLp ⊤ (fun i : Fin n ↦ (b i : ℝ) - (c i : ℝ))‖ := by
  rw [PiLp.norm_toLp, Pi.norm_def, dist_pi_def]
  rfl

/-- The Chebyshev distance between any two vectors in $[0, 1]^n$ is at most $1$. -/
theorem dist_vec_le_one {n : ℕ} (b c : Fin n → unitInterval) : dist b c ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  intro i
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [(b i).2.1, (b i).2.2, (c i).2.1, (c i).2.2]

/-- Chebyshev ball characterization in $[0, 1]^n$: $\|b - c\|_\infty \le \delta$ if and only if
$\underline{b}(\delta) \le c \le \overline{b}(\delta)$. -/
theorem dist_vec_le_iff {n : ℕ} (b c : Fin n → unitInterval) (δ : unitInterval) :
    dist b c ≤ (δ : ℝ) ↔ lowerShiftVec b δ ≤ c ∧ c ≤ upperShiftVec b δ := by
  rw [dist_pi_le_iff δ.2.1]
  simp only [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff_lowerShift_le_and_le_upperShift,
    Pi.le_def, lowerShiftVec_apply, upperShiftVec_apply, forall_and]

end Notations

/-! ### Section 2.2: Continuous t-norms and residual implicators -/

section TNormResidua

/-- For a continuous t-norm $T$, the residuum $\mathcal{I}_T(a, b)$ is the greatest element of
$\{z \in [0, 1] \mid T(a, z) \le b\}$. -/
theorem resid_isGreatest (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (a b : unitInterval) :
    IsGreatest {z : unitInterval | T a z ≤ b} (T.resid a b) := by
  simpa only [T.comm a] using T.isGreatest_resid hT a b

/-- For a continuous t-norm $T$, $T(a, \mathcal{I}_T(a, b)) \le b$. -/
theorem mul_resid_le (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (a b : unitInterval) :
    T a (T.resid a b) ≤ b :=
  T.mul_resid_le hT a b

/-- Residuation adjunction for a continuous t-norm $T$:
$T(a, z) \le b \iff z \le \mathcal{I}_T(a, b)$. -/
theorem mul_le_iff_le_resid (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (a b z : unitInterval) :
    T a z ≤ b ↔ z ≤ T.resid a b := by
  rw [T.comm a z]
  exact (T.le_resid_iff hT a b z).symm

/-- For a continuous t-norm $T$, $b \le \mathcal{I}_T(a, T(a, b))$. -/
theorem le_resid_mul (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (a b : unitInterval) :
    b ≤ T.resid a (T a b) :=
  (mul_le_iff_le_resid T hT a (T a b) b).mp le_rfl

/-- The residual implicator $\mathcal{I}_T$ is antitone (decreasing) in its first argument. -/
theorem resid_anti_left (T : TNorm) (y : unitInterval) :
    Antitone (fun x ↦ T.resid x y) :=
  T.resid_anti_left y

/-- The residual implicator $\mathcal{I}_T$ is monotone (increasing) in its second argument. -/
theorem resid_mono_right (T : TNorm) (x : unitInterval) :
    Monotone (T.resid x) :=
  T.resid_mono_right x

/-- For a continuous t-norm $T$, the residual implicator $\mathcal{I}_T$ is left-continuous in its
first argument. -/
theorem resid_isLeftContinuousFirst (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (x y : unitInterval) :
    ContinuousWithinAt (fun a ↦ T.resid a y) (Set.Iic x) x := by
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact eventually_nhdsWithin_of_forall fun a ha ↦ hr.trans_le (T.resid_anti_left y ha)
  · have hnotle : ¬ (T x r ≤ y) := fun h ↦ hr.not_ge ((mul_le_iff_le_resid T hT x y r).mp h)
    have hcont : Continuous (fun a : unitInterval ↦ T a r) :=
      hT.comp (continuous_id.prodMk continuous_const)
    have hopen : IsOpen {a : unitInterval | y < T a r} := isOpen_lt continuous_const hcont
    have hnhds : {a : unitInterval | y < T a r} ∈ nhds x :=
      hopen.mem_nhds (lt_of_not_ge hnotle)
    refine Filter.mem_of_superset (nhdsWithin_le_nhds hnhds) fun a ha ↦ ?_
    exact lt_of_not_ge fun hle ↦ (not_lt_of_ge ((mul_le_iff_le_resid T hT a y r).mpr hle)) ha

/-- For a continuous t-norm $T$, the residual implicator $\mathcal{I}_T$ is right-continuous in its
second argument. -/
theorem resid_isRightContinuousSecond (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) :
    IsRightContinuousSecond T.resid :=
  (T.isResiduated_of_continuous hT).isRightContinuousSecond_resid

/-- Piecewise formula for the Goguen implication: $1$ if $x \le y$, and $y / x$ otherwise. -/
theorem goguenImplication_eq_ite (x y : unitInterval) [Decidable (x ≤ y)] :
    (goguenImplication x y : ℝ) = if x ≤ y then 1 else (y : ℝ) / (x : ℝ) := by
  split_ifs with hxy
  · by_cases hx : x = 0
    · subst hx; simp
    · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
      rw [coe_goguenImplication_of_pos hxpos]
      exact min_eq_right
        ((one_le_div (Subtype.coe_lt_coe.mpr hxpos)).mpr (Subtype.coe_le_coe.mpr hxy))
  · have hyx : y < x := lt_of_not_ge hxy
    have hxpos : 0 < x := lt_of_le_of_lt y.2.1 hyx
    rw [coe_goguenImplication_of_pos hxpos]
    exact min_eq_left
      ((div_le_one (Subtype.coe_lt_coe.mpr hxpos)).mpr (Subtype.coe_le_coe.mpr hyx.le))

/-- The residual implicator of the product t-norm $T_P$ is the Goguen implication. -/
theorem product_resid_eq_goguen : TNorm.product.resid = goguenImplication :=
  TNorm.resid_product

/-- The residual implicator of the Łukasiewicz t-norm $T_L$ is the Łukasiewicz implication. -/
theorem lukasiewicz_resid_eq_lukasiewicz : TNorm.lukasiewicz.resid = lukasiewiczImplication :=
  TNorm.resid_lukasiewicz

end TNormResidua

/-! ### Section 2.3: $\max$-$T$ systems and the consistency operator $F$ -/

section MaxTSystems

/-- Matrix-vector $\max$-$T$ product $(A \Box_T^{\max} x)_i = \bigsqcup_{j} T(a_{ij}, x_j)$. -/
noncomputable def maxTProd {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (x : Fin m → unitInterval) : Fin n → unitInterval :=
  fun i ↦ ⨆ j : Fin m, T (A i j) (x j)

/-- Coordinatewise evaluation of `maxTProd`. -/
@[simp, grind =]
lemma maxTProd_apply {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (x : Fin m → unitInterval) (i : Fin n) :
    maxTProd T A x i = ⨆ j : Fin m, T (A i j) (x j) := rfl

/-- Identification of `maxTProd` with `fuzzyRelSupComp` applied to a column vector. -/
lemma maxTProd_eq_fuzzyRelSupComp {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (x : Fin m → unitInterval) :
    maxTProd T A x = fun i ↦ fuzzyRelSupComp T A (fun j (_ : Fin 1) ↦ x j) i 0 := rfl

/-- When $m \neq 0$, `(maxTProd T A x) i` equals the finite `Finset.sup'` over `Fin m`. -/
lemma maxTProd_apply_eq_sup' {n m : ℕ} [NeZero m] (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (x : Fin m → unitInterval) (i : Fin n) :
    maxTProd T A x i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ T (A i j) (x j)) := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun j ↦ Finset.le_sup' (fun j ↦ T (A i j) (x j)) (Finset.mem_univ j)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ le_iSup (fun j ↦ T (A i j) (x j)) j

/-- Monotonicity of `maxTProd T A` in the vector argument $x$. -/
lemma maxTProd_mono {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval) :
    Monotone (maxTProd T A) :=
  fun _ _ h i ↦ iSup_mono fun j ↦ T.mono_right (A i j) (h j)

/-- Joint monotonicity of `maxTProd` in the matrix $A$ and vector $x$. -/
lemma maxTProd_mono_left {n m : ℕ} (T : TNorm) {A B : Matrix (Fin n) (Fin m) unitInterval}
    (hA : matrixLe A B) {x y : Fin m → unitInterval} (hx : x ≤ y) :
    maxTProd T A x ≤ maxTProd T B y :=
  fun i ↦ iSup_mono fun j ↦ T.mono (hA i j) (hx j)

/-- Potential greatest solution $(A^t \Box_{\mathcal{I}_T}^{\min} b)_j =
\bigsqcap_k \mathcal{I}_T(a_{kj}, b_k)$. -/
noncomputable def minResidProd {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) : Fin m → unitInterval :=
  fun j ↦ ⨅ k : Fin n, T.resid (A k j) (b k)

/-- Coordinatewise evaluation of `minResidProd`. -/
@[simp, grind =]
lemma minResidProd_apply {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) (j : Fin m) :
    minResidProd T A b j = ⨅ k : Fin n, T.resid (A k j) (b k) := rfl

/-- When $n \neq 0$, `(minResidProd T A b) j` equals the finite `Finset.inf'` over `Fin n`. -/
lemma minResidProd_apply_eq_inf' {n m : ℕ} [NeZero n] (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) (j : Fin m) :
    minResidProd T A b j =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ T.resid (A k j) (b k)) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ iInf_le (fun k ↦ T.resid (A k j) (b k)) k
  · exact le_iInf fun k ↦ Finset.inf'_le (fun k ↦ T.resid (A k j) (b k)) (Finset.mem_univ k)

/-- Monotonicity of `minResidProd T A` in the right-hand side vector $b$. -/
lemma minResidProd_mono {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval) :
    Monotone (minResidProd T A) :=
  fun _ _ h j ↦ iInf_mono fun k ↦ T.resid_mono_right (A k j) (h k)

/-- Antitonicity of `minResidProd` in the matrix $A$. -/
lemma minResidProd_anti_left {n m : ℕ} (T : TNorm) {A B : Matrix (Fin n) (Fin m) unitInterval}
    (hA : matrixLe A B) (b : Fin n → unitInterval) :
    minResidProd T B b ≤ minResidProd T A b :=
  fun j ↦ iInf_mono fun k ↦ T.resid_anti_left (b k) (hA k j)

/-- Consistency of the $\max$-$T$ fuzzy relational system $A \Box_T^{\max} x = b$. -/
def IsConsistentMaxT {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) : Prop :=
  ∃ x : Fin m → unitInterval, maxTProd T A x = b

/-- Definitional unfolding of `IsConsistentMaxT`. -/
@[simp, grind =]
lemma isConsistentMaxT_iff {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) :
    IsConsistentMaxT T A b ↔ ∃ x : Fin m → unitInterval, maxTProd T A x = b := Iff.rfl

/-- Solution set $\mathcal{S}(A, b) = \{v \in [0, 1]^m \mid A \Box_T^{\max} v = b\}$. -/
def solutionSetMaxT {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) : Set (Fin m → unitInterval) :=
  {v | maxTProd T A v = b}

/-- Membership criterion for `solutionSetMaxT`. -/
@[simp, grind =]
lemma mem_solutionSetMaxT_iff {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (b : Fin n → unitInterval) (v : Fin m → unitInterval) :
    v ∈ solutionSetMaxT T A b ↔ maxTProd T A v = b := Iff.rfl

/-- Consistency-checking operator
$F(c)_i = \bigsqcup_j T(a_{ij}, \bigsqcap_k \mathcal{I}_T(a_{kj}, c_k))$. -/
noncomputable def consistencyOp {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (c : Fin n → unitInterval) : Fin n → unitInterval :=
  fun i ↦ ⨆ j : Fin m, T (A i j) (⨅ k : Fin n, T.resid (A k j) (c k))

/-- Coordinatewise evaluation of `consistencyOp`. -/
@[simp, grind =]
lemma consistencyOp_apply {n m : ℕ} (T : TNorm) (A : Matrix (Fin n) (Fin m) unitInterval)
    (c : Fin n → unitInterval) (i : Fin n) :
    consistencyOp T A c i = ⨆ j : Fin m, T (A i j) (⨅ k : Fin n, T.resid (A k j) (c k)) := rfl

/-- Expression of `consistencyOp` as the $\max$-$T$ product of $A$ with `minResidProd T A c`. -/
lemma consistencyOp_eq_maxTProd_minResidProd {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (c : Fin n → unitInterval) :
    consistencyOp T A c = maxTProd T A (minResidProd T A c) := rfl

/-- Fundamental adjunction inequality
$x \le A^t \Box_{\mathcal{I}_T}^{\min} (A \Box_T^{\max} x)$. -/
theorem le_minResidProd_maxTProd {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (x : Fin m → unitInterval) :
    x ≤ minResidProd T A (maxTProd T A x) := by
  intro j
  refine le_iInf fun k ↦ (mul_le_iff_le_resid T hT (A k j) (maxTProd T A x k) (x j)).mp ?_
  exact le_iSup (fun j' ↦ T (A k j') (x j')) j

/-- The operator $F$ is always below its input: $F(c) \le c$. -/
theorem consistencyOp_le {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (c : Fin n → unitInterval) :
    consistencyOp T A c ≤ c := by
  intro i
  refine iSup_le fun j ↦ ?_
  calc
    T (A i j) (⨅ k : Fin n, T.resid (A k j) (c k))
      ≤ T (A i j) (T.resid (A i j) (c i)) :=
        T.mono_right (A i j) (iInf_le (fun k ↦ T.resid (A k j) (c k)) i)
    _ ≤ c i := mul_resid_le T hT (A i j) (c i)

/-- Whenever the system $A \Box_T^{\max} x = b$ is consistent,
$e = A^t \Box_{\mathcal{I}_T}^{\min} b$ is the greatest element of its solution set. -/
theorem isGreatest_minResidProd_of_isConsistentMaxT {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (hcons : IsConsistentMaxT T A b) :
    IsGreatest (solutionSetMaxT T A b) (minResidProd T A b) := by
  rcases hcons with ⟨x, hx⟩
  have hxle : x ≤ minResidProd T A b := hx ▸ le_minResidProd_maxTProd T hT A x
  have hmem : maxTProd T A (minResidProd T A b) = b := by
    have h1 := maxTProd_mono T A hxle
    rw [hx] at h1
    exact le_antisymm (consistencyOp_le T hT A b) h1
  refine ⟨hmem, fun v hv ↦ ?_⟩
  exact hv ▸ le_minResidProd_maxTProd T hT A v

/-- Consistency of $A \Box_T^{\max} x = b$ is equivalent to $A \Box_T^{\max} e = b$ where
$e = A^t \Box_{\mathcal{I}_T}^{\min} b$. -/
theorem isConsistentMaxT_iff_maxTProd_minResidProd_eq {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    IsConsistentMaxT T A b ↔ maxTProd T A (minResidProd T A b) = b :=
  ⟨fun h ↦ (isGreatest_minResidProd_of_isConsistentMaxT T hT A b h).1,
    fun h ↦ ⟨minResidProd T A b, h⟩⟩

/-- Fixed-point characterization of consistency: $F(c) = c$ if and only if
$A \Box_T^{\max} x = c$ is consistent. -/
theorem consistencyOp_eq_self_iff_isConsistentMaxT {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (c : Fin n → unitInterval) :
    consistencyOp T A c = c ↔ IsConsistentMaxT T A c :=
  (isConsistentMaxT_iff_maxTProd_minResidProd_eq T hT A c).symm

/-- Idempotence of the consistency operator: $F(F(c)) = F(c)$. -/
theorem consistencyOp_idempotent {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) (c : Fin n → unitInterval) :
    consistencyOp T A (consistencyOp T A c) = consistencyOp T A c :=
  (consistencyOp_eq_self_iff_isConsistentMaxT T hT A (consistencyOp T A c)).mpr
    ⟨minResidProd T A c, rfl⟩

/-- Monotonicity of the consistency operator: $c_1 \le c_2 \implies F(c_1) \le F(c_2)$. -/
theorem consistencyOp_monotone {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    Monotone (consistencyOp T A) :=
  fun _ _ h ↦ maxTProd_mono T A (minResidProd_mono T A h)

private lemma tendsto_finset_inf' {ι α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {s : Finset ι} (hs : s.Nonempty) {f : ℕ → ι → α} {g : ι → α}
    (hf : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (nhds (g i))) :
    Tendsto (fun k ↦ s.inf' hs (f k)) atTop (nhds (s.inf' hs g)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.inf'_singleton]
    exact hf a (Finset.mem_singleton_self a)
  | cons a s ha hs' ih =>
    simp only [Finset.inf'_cons hs']
    have ha_tend : Tendsto (fun k ↦ f k a) atTop (nhds (g a)) :=
      hf a (Finset.mem_cons_self a s)
    have hs_tend : Tendsto (fun k ↦ s.inf' hs' (f k)) atTop (nhds (s.inf' hs' g)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact ha_tend.min hs_tend

private lemma tendsto_finset_sup' {ι α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {s : Finset ι} (hs : s.Nonempty) {f : ℕ → ι → α} {g : ι → α}
    (hf : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (nhds (g i))) :
    Tendsto (fun k ↦ s.sup' hs (f k)) atTop (nhds (s.sup' hs g)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact hf a (Finset.mem_singleton_self a)
  | cons a s ha hs' ih =>
    simp only [Finset.sup'_cons hs']
    have ha_tend : Tendsto (fun k ↦ f k a) atTop (nhds (g a)) :=
      hf a (Finset.mem_cons_self a s)
    have hs_tend : Tendsto (fun k ↦ s.sup' hs' (f k)) atTop (nhds (s.sup' hs' g)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact ha_tend.max hs_tend

/-- Right-continuity of the consistency operator $F$: if $c^{(k)} \ge c$ for all $k$ and
$c^{(k)} \to c$, then $F(c^{(k)}) \to F(c)$. -/
theorem consistencyOp_rightContinuous {n m : ℕ} (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    ∀ c (seq : ℕ → (Fin n → unitInterval)), (∀ k, c ≤ seq k) → Tendsto seq atTop (nhds c) →
      Tendsto (fun k ↦ consistencyOp T A (seq k)) atTop (nhds (consistencyOp T A c)) := by
  intro c seq hge hlim
  rw [tendsto_pi_nhds] at hlim ⊢
  have hresid : ∀ (j : Fin m) (k₀ : Fin n),
      Tendsto (fun k ↦ T.resid (A k₀ j) (seq k k₀)) atTop (nhds (T.resid (A k₀ j) (c k₀))) := by
    intro j k₀
    have hwithin : Tendsto (fun k ↦ seq k k₀) atTop (nhdsWithin (c k₀) (Set.Ici (c k₀))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim k₀)
        (Eventually.of_forall fun k ↦ hge k k₀)
    exact ((resid_isRightContinuousSecond T hT (A k₀ j) (c k₀)).tendsto).comp hwithin
  have hmin : ∀ j : Fin m,
      Tendsto (fun k ↦ minResidProd T A (seq k) j) atTop (nhds (minResidProd T A c j)) := by
    intro j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [minResidProd_apply, iInf_of_empty]
      exact tendsto_const_nhds
    · have : NeZero n := ⟨hn.ne'⟩
      simp_rw [minResidProd_apply_eq_inf']
      exact tendsto_finset_inf' Finset.univ_nonempty fun k₀ _ ↦ hresid j k₀
  intro i
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [consistencyOp_apply, iSup_of_empty]
    exact tendsto_const_nhds
  · have : NeZero m := ⟨hm.ne'⟩
    simp_rw [consistencyOp_eq_maxTProd_minResidProd, maxTProd_apply_eq_sup']
    refine tendsto_finset_sup' Finset.univ_nonempty fun j _ ↦ ?_
    have hcontT : Continuous (fun y : unitInterval ↦ T (A i j) y) :=
      hT.comp (continuous_const.prodMk continuous_id)
    exact (hcontT.tendsto (minResidProd T A c j)).comp (hmin j)

end MaxTSystems

end Papers.arxiv_2302_08554
