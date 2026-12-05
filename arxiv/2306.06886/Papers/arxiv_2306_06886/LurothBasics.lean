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

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Elements of Lüroth Series and Growth Rates

This module develops the foundational arithmetic, symbolic, topological, and measure-theoretic
properties of Lüroth series expansions on $(0, 1]$, together with the limsup sets, weight
statistics, and exponential growth rates studied in Brown-Sarre, González Robert, and Hussain
(`arXiv:2306.06886v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06886.lurothFirstDigit`, `Papers.arxiv_2306_06886.lurothMap`,
  `Papers.arxiv_2306_06886.lurothDigit`: first Lüroth digit $d_1(x) = \lfloor 1/x \rfloor + 1$,
  the Lüroth map $\mathcal{L}$, and $1$-indexed Lüroth digits $d_n(x) = d_1(\mathcal{L}^{n-1}(x))$.
* `Papers.arxiv_2306_06886.LurothDigit`, `Papers.arxiv_2306_06886.lurothShift`,
  `Papers.arxiv_2306_06886.lurothSeries`, `Papers.arxiv_2306_06886.toLurothSeq`: the alphabet
  $\mathscr{D} = \mathbb{N}_{\ge 2}$, left shift $\sigma$, evaluation map $\Lambda :
  \mathscr{D}^{\mathbb{N}} \to (0, 1]$, continuity of $\Lambda$, factor relation
  $\mathcal{L} \circ \Lambda = \Lambda \circ \sigma$, bijection onto $(0, 1]$, and absence of a
  homeomorphism between $\mathscr{D}^{\mathbb{N}}$ and $(0, 1]$.
* `Papers.arxiv_2306_06886.lurothCylinder`, `Papers.arxiv_2306_06886.lurothConvergent`,
  `Papers.arxiv_2306_06886.lurothUpperEndpoint`, `Papers.arxiv_2306_06886.lurothCylinderLength`:
  level-$n$ cylinder sets $I_n(\mathbf{c})$, finite convergents $\langle c_1, \dots, c_n \rangle$,
  half-open interval representation $I_n(\mathbf{c}) = (\langle c_1, \dots, c_n \rangle,
  \langle c_1, \dots, c_n - 1 \rangle]$, and exact Lebesgue measure and Euclidean diameter
  $\prod_{j=1}^n \frac{1}{c_j (c_j - 1)}$.
* `Papers.arxiv_2306_06886.measurePreserving_lurothMap_Ioc`,
  `Papers.arxiv_2306_06886.volume_preimage_iterate_inter_lurothCylinder`: invariance of
  restricted Lebesgue measure on $(0, 1]$ under $\mathcal{L}$ and the Jager–de Vroedt cylinder
  pullback factorization $\lambda(\mathcal{L}^{-u}(B) \cap I_k(\mathbf{c})) =
  \lambda(B)\lambda(I_k(\mathbf{c}))$ for $u \ge k \ge 1$.
* `Papers.arxiv_2306_06886.lurothLimsupSet`, `Papers.arxiv_2306_06886.weightedLurothSet`,
  `Papers.arxiv_2306_06886.minWeight`, `Papers.arxiv_2306_06886.maxWeight`,
  `Papers.arxiv_2306_06886.maxWeightCount`, `Papers.arxiv_2306_06886.lowerGrowthRate`,
  `Papers.arxiv_2306_06886.lowerIteratedGrowthRate`: limsup sets $\mathcal{E}(\Psi)$ and
  $\mathcal{E}_{\mathbf{t}}(\Psi)$, weight tuple statistics $t, T, \ell(\mathbf{t})$, and lower
  exponential and iterated-exponential growth rates $B$ and $b$.

## Source correspondence

* Section 1 (`\label{EQ:DefBb}`, lines 51–149): Lüroth expansion uniqueness
  (`lurothSeries_toLurothSeq`, `injective_lurothSeries`), single-digit tail measure
  (`volume_setOf_le_lurothDigit`), limsup sets (`lurothLimsupSet`, `weightedLurothSet`), weight
  parameters (`minWeight`, `maxWeight`, `maxWeightCount`), and growth rates (`lowerGrowthRate`,
  `lowerIteratedGrowthRate`).
* Section 2 (`\label{SEC:LUROTH}`, lines 218–270): definitions
  of $d_1$, $\mathcal{L}$, $d_n$, cylinders $I_n(\mathbf{c})$, symbolic map $\Lambda$, topological
  non-conjugacy (`not_nonempty_homeomorph_lurothSpace_Ioc`), half-open cylinder interval identity
  (`lurothCylinder_eq_Ioc`), and cylinder measure/diameter (`volume_lurothCylinder`,
  `diam_lurothCylinder`).
* Section 3 (`\label{EQ:LEMMA:BHKW:3.1:01}`, lines 312–322): Lebesgue invariance of $\mathcal{L}$
  on $(0, 1]$ (`measurePreserving_lurothMap_Ioc`) and cylinder pullback independence
  (`volume_preimage_iterate_inter_lurothCylinder`).

## Formalization Notes

* In Section 2 (`\label{PROP:DIAMETER_INTERVALS}`, line 259), the displayed formula writes the
  open interval $(\langle c_1, \dots, c_n \rangle, \langle c_1, \dots, c_n - 1 \rangle)$ for
  $I_n(\mathbf{c})$, whereas Section 2 line 235 notes that cylinders are half-open intervals
  $(\alpha, \beta]$ under $1/d_1(x) < x \le 1/(d_1(x) - 1)$. Indeed $1 \in I_1(2) = (1/2, 1]$
  refutes the open-interval display (`lurothCylinder_ne_Ioo_fin_one_two`), and the exact identity
  uses `Set.Ioc` (`lurothCylinder_eq_Ioc`).
* In Section 1 (line 60), the introductory display writes $\lambda(\{x \in (0, 1] : d_n(x) \ge m\})
  = 1/m$ for $m \ge 2$, whereas summing $\frac{1}{k(k-1)}$ for $k \ge m$ yields $\frac{1}{m - 1}$
  (`volume_setOf_le_lurothDigit`, `volumeReal_setOf_two_le_lurothDigit_one_ne_inv_two`).
-/

public section

open scoped ENNReal Topology Pointwise

namespace Papers.arxiv_2306_06886

/-! ### 1. Lüroth Digits and the Lüroth Map -/

/-- The first Lüroth digit $d_1(x) = \lfloor 1 / x \rfloor + 1$ of a real number $x$. -/
noncomputable def lurothFirstDigit (x : ℝ) : ℕ := ⌊1 / x⌋₊ + 1
theorem lurothFirstDigit_def (x : ℝ) : lurothFirstDigit x = ⌊1 / x⌋₊ + 1 := by rfl

/-- For every $x \in (0, 1]$, the first Lüroth digit satisfies $2 \le d_1(x)$. -/
theorem two_le_lurothFirstDigit {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 2 ≤ lurothFirstDigit x := by
  rw [lurothFirstDigit_def]
  have hfloor : 1 ≤ ⌊1 / x⌋₊ := (Nat.one_le_floor_iff (1 / x)).2 (one_le_one_div hx.1 hx.2)
  omega

/-- For every $x \in (0, 1]$, one has $1 / d_1(x) < x$. -/
theorem inv_lurothFirstDigit_lt {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    1 / (lurothFirstDigit x : ℝ) < x := by
  have hlt : 1 / x < (lurothFirstDigit x : ℝ) := by
    rw [lurothFirstDigit_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (1 / x)
  have hd_pos : (0 : ℝ) < (lurothFirstDigit x : ℝ) := by
    have := two_le_lurothFirstDigit hx; positivity
  exact (one_div_lt hx.1 hd_pos).1 hlt

/-- For every $x \in (0, 1]$, one has $x \le 1 / (d_1(x) - 1)$. -/
theorem le_inv_lurothFirstDigit_sub_one {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    x ≤ 1 / ((lurothFirstDigit x : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ (lurothFirstDigit x : ℝ) := by exact_mod_cast two_le_lurothFirstDigit hx
  have hd1_pos : (0 : ℝ) < (lurothFirstDigit x : ℝ) - 1 := by linarith
  have hle : (lurothFirstDigit x : ℝ) - 1 ≤ 1 / x := by
    rw [lurothFirstDigit_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact Nat.floor_le (one_div_nonneg.2 hx.1.le)
  exact (le_one_div hx.1 hd1_pos).2 hle

/-- Uniqueness characterization of $d_1(x)$ on $(0, 1]$ for $d \ge 2$. -/
theorem lurothFirstDigit_eq_iff {x : ℝ} (hx : x ∈ Set.Ioc 0 1) {d : ℕ} (hd : 2 ≤ d) :
    lurothFirstDigit x = d ↔ 1 / (d : ℝ) < x ∧ x ≤ 1 / ((d : ℝ) - 1) := by
  refine ⟨fun h ↦ h ▸ ⟨inv_lurothFirstDigit_lt hx, le_inv_lurothFirstDigit_sub_one hx⟩, ?_⟩
  rintro ⟨hlow, hhigh⟩
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1 : ((d - 1 : ℕ) : ℝ) ≤ 1 / x := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; exact (le_one_div hx.1 hd1_pos).1 hhigh
  have h2 : 1 / x < ((d - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    exact (one_div_lt hd_pos hx.1).1 hlow
  rw [lurothFirstDigit_def, (Nat.floor_eq_iff (one_div_nonneg.2 hx.1.le)).2 ⟨h1, h2⟩]
  omega

/-- The first Lüroth digit function $d_1 : \mathbb{R} \to \mathbb{N}$ is Borel measurable. -/
theorem measurable_lurothFirstDigit : Measurable lurothFirstDigit := by
  change Measurable (fun x : ℝ ↦ ⌊1 / x⌋₊ + 1)
  exact ((measurable_const.div measurable_id).nat_floor).add measurable_const

/-- The Lüroth map $\mathcal{L} : \mathbb{R} \to \mathbb{R}$, sending $x \in (0, 1]$ to
$d_1(x)(d_1(x) - 1)x - (d_1(x) - 1)$ and every $x \notin (0, 1]$ to $0$. -/
noncomputable def lurothMap (x : ℝ) : ℝ :=
  if x ∈ Set.Ioc 0 1 then
    (lurothFirstDigit x : ℝ) * ((lurothFirstDigit x : ℝ) - 1) * x - ((lurothFirstDigit x : ℝ) - 1)
  else 0
theorem lurothMap_def (x : ℝ) :
    lurothMap x =
      if x ∈ Set.Ioc 0 1 then
        (lurothFirstDigit x : ℝ) * ((lurothFirstDigit x : ℝ) - 1) * x -
          ((lurothFirstDigit x : ℝ) - 1)
      else 0 := by rfl
@[simp, grind =] theorem lurothMap_zero : lurothMap 0 = 0 := by simp [lurothMap_def]
@[simp, grind =] theorem lurothMap_one : lurothMap 1 = 1 := by
  have h1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hd : lurothFirstDigit 1 = 2 := by rw [lurothFirstDigit_def, div_one, Nat.floor_one]
  rw [lurothMap_def, ite_eq_left h1, hd]; norm_num

/-- Outside $(0, 1]$, `lurothMap` vanishes. -/
theorem lurothMap_of_notMem_Ioc {x : ℝ} (hx : x ∉ Set.Ioc 0 1) : lurothMap x = 0 := by
  rw [lurothMap_def, ite_eq_right hx]

/-- Formula for `lurothMap` on $(0, 1]$. -/
theorem lurothMap_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    lurothMap x =
      (lurothFirstDigit x : ℝ) * ((lurothFirstDigit x : ℝ) - 1) * x -
        ((lurothFirstDigit x : ℝ) - 1) := by
  rw [lurothMap_def, ite_eq_left hx]

/-- The Lüroth map preserves $(0, 1]$. -/
theorem lurothMap_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : lurothMap x ∈ Set.Ioc 0 1 := by
  rw [lurothMap_of_mem_Ioc hx]
  have hd2 : (2 : ℝ) ≤ (lurothFirstDigit x : ℝ) := by exact_mod_cast two_le_lurothFirstDigit hx
  let d : ℝ := (lurothFirstDigit x : ℝ)
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  constructor
  · have hmul := mul_lt_mul_of_pos_left (inv_lurothFirstDigit_lt hx) (mul_pos hd_pos hd1_pos)
    have hsimp : d * (d - 1) * (1 / d) = d - 1 := by field_simp
    linarith
  · have hmul := mul_le_mul_of_nonneg_left (le_inv_lurothFirstDigit_sub_one hx)
      (mul_nonneg hd_pos.le hd1_pos.le)
    have hsimp : d * (d - 1) * (1 / (d - 1)) = d := by field_simp
    linarith

/-- Every iterate of `lurothMap` preserves $(0, 1]$. -/
theorem lurothMap_iterate_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 1) (k : ℕ) :
    lurothMap^[k] x ∈ Set.Ioc 0 1 := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact lurothMap_mem_Ioc ih

/-- Every positive iterate of `lurothMap` vanishes outside $(0, 1]$. -/
theorem lurothMap_iterate_of_notMem_Ioc {x : ℝ} (hx : x ∉ Set.Ioc 0 1) {k : ℕ} (hk : 1 ≤ k) :
    lurothMap^[k] x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using lurothMap_of_notMem_Ioc hx
  | succ m ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply', ih (Nat.le_add_left 1 m), lurothMap_zero]

/-- The Lüroth map $\mathcal{L} : \mathbb{R} \to \mathbb{R}$ is Borel measurable. -/
theorem measurable_lurothMap : Measurable lurothMap := by
  have hcast : Measurable (fun x : ℝ ↦ (lurothFirstDigit x : ℝ)) :=
    measurable_from_nat.comp measurable_lurothFirstDigit
  refine Measurable.ite measurableSet_Ioc ?_ measurable_const
  exact ((hcast.mul (hcast.sub measurable_const)).mul measurable_id).sub
    (hcast.sub measurable_const)

/-- The $n$-th Lüroth digit $d_n(x) = d_1(\mathcal{L}^{n-1}(x))$ for $n \ge 1$ ($0$ at $n = 0$). -/
noncomputable def lurothDigit (n : ℕ) (x : ℝ) : ℕ :=
  if 1 ≤ n then lurothFirstDigit (lurothMap^[n - 1] x) else 0
theorem lurothDigit_def (n : ℕ) (x : ℝ) :
    lurothDigit n x = if 1 ≤ n then lurothFirstDigit (lurothMap^[n - 1] x) else 0 := by rfl
@[simp, grind =] theorem lurothDigit_zero (x : ℝ) : lurothDigit 0 x = 0 := by simp [lurothDigit_def]
@[simp, grind =]
theorem lurothDigit_one (x : ℝ) : lurothDigit 1 x = lurothFirstDigit x := by simp [lurothDigit_def]

/-- For $n \ge 1$, $d_n(x) = d_1(\mathcal{L}^{n-1}(x))$. -/
theorem lurothDigit_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    lurothDigit n x = lurothFirstDigit (lurothMap^[n - 1] x) := by
  rw [lurothDigit_def, ite_eq_left hn]

/-- Shift identity $d_{n+1}(x) = d_n(\mathcal{L}(x))$ for $n \ge 1$. -/
theorem lurothDigit_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    lurothDigit (n + 1) x = lurothDigit n (lurothMap x) := by
  rw [lurothDigit_of_one_le (by omega), lurothDigit_of_one_le hn, Nat.add_sub_cancel]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Function.iterate_succ_apply]

/-- Iterated shift identity $d_{n+k}(x) = d_n(\mathcal{L}^k(x))$ for $n \ge 1$. -/
theorem lurothDigit_add_of_one_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : ℝ) :
    lurothDigit (n + k) x = lurothDigit n (lurothMap^[k] x) := by
  induction k generalizing n x with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, lurothDigit_succ_of_one_le (by omega), ih hn (lurothMap x),
      Function.iterate_succ_apply]

/-- Every Lüroth digit $d_n(x)$ ($n \ge 1$) of $x \in (0, 1]$ is at least $2$. -/
theorem two_le_lurothDigit {x : ℝ} (hx : x ∈ Set.Ioc 0 1) {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ lurothDigit n x := by
  rw [lurothDigit_of_one_le hn]
  exact two_le_lurothFirstDigit (lurothMap_iterate_mem_Ioc hx (n - 1))

/-- For each $n \in \mathbb{N}$, $x \mapsto d_n(x)$ is Borel measurable. -/
theorem measurable_lurothDigit (n : ℕ) : Measurable (lurothDigit n) := by
  by_cases hn : 1 ≤ n
  · rw [show lurothDigit n = fun x ↦ lurothFirstDigit (lurothMap^[n - 1] x) from
      funext (lurothDigit_of_one_le hn)]
    exact measurable_lurothFirstDigit.comp (measurable_lurothMap.iterate (n - 1))
  · rw [show lurothDigit n = fun _ ↦ 0 from funext fun x ↦ by rw [lurothDigit_def, ite_eq_right hn]]
    exact measurable_const

/-! ### 2. Symbolic Space $\mathscr{D}^{\mathbb{N}}$, Lüroth Series, Bijection, and Dynamics -/

/-- The Lüroth digit alphabet $\mathscr{D} = \{d \in \mathbb{N} \mid 2 \le d\}$. -/
abbrev LurothDigit : Type := {d : ℕ // 2 ≤ d}

private lemma lurothDigitVal_two_le (d : LurothDigit) : (2 : ℝ) ≤ (d.1 : ℝ) := by
  exact_mod_cast d.2

private lemma lurothDigitVal_mul_sub_one_ge_two (d : LurothDigit) :
    (2 : ℝ) ≤ (d.1 : ℝ) * ((d.1 : ℝ) - 1) := by
  have h2 := lurothDigitVal_two_le d; nlinarith

/-- The left shift $\sigma : \mathscr{D}^{\mathbb{N}} \to \mathscr{D}^{\mathbb{N}}$. -/
def lurothShift (ω : ℕ → LurothDigit) : ℕ → LurothDigit := fun k ↦ ω (k + 1)
theorem lurothShift_def (ω : ℕ → LurothDigit) : lurothShift ω = fun k ↦ ω (k + 1) := by rfl
@[simp, grind =]
theorem lurothShift_apply (ω : ℕ → LurothDigit) (k : ℕ) : lurothShift ω k = ω (k + 1) := by rfl
@[simp, grind =]
theorem lurothShift_iterate_apply (n : ℕ) (ω : ℕ → LurothDigit) (k : ℕ) :
    lurothShift^[n] ω k = ω (k + n) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, lurothShift_apply]; ac_rfl

/-- The left shift on $\mathscr{D}^{\mathbb{N}}$ is continuous for the product topology. -/
theorem continuous_lurothShift : Continuous lurothShift :=
  continuous_pi fun k ↦ continuous_apply (k + 1)

/-- The $k$-th term $\bigl(\prod_{j < k} \omega_j(\omega_j - 1) \cdot \omega_k\bigr)^{-1}$ of the
Lüroth series associated with $\omega \in \mathscr{D}^{\mathbb{N}}$. -/
noncomputable def lurothSeriesTerm (ω : ℕ → LurothDigit) (k : ℕ) : ℝ :=
  1 / ((∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1)) * ((ω k).1 : ℝ))
theorem lurothSeriesTerm_def (ω : ℕ → LurothDigit) (k : ℕ) :
    lurothSeriesTerm ω k =
      1 / ((∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1)) * ((ω k).1 : ℝ)) := by rfl
@[simp, grind =] theorem lurothSeriesTerm_zero (ω : ℕ → LurothDigit) :
    lurothSeriesTerm ω 0 = 1 / ((ω 0).1 : ℝ) := by simp [lurothSeriesTerm_def]

/-- Recursive relation expressing the $(k + 1)$-st Lüroth series term via `lurothShift`. -/
theorem lurothSeriesTerm_succ (ω : ℕ → LurothDigit) (k : ℕ) :
    lurothSeriesTerm ω (k + 1) =
      1 / (((ω 0).1 : ℝ) * (((ω 0).1 : ℝ) - 1)) * lurothSeriesTerm (lurothShift ω) k := by
  simp only [lurothSeriesTerm_def, Finset.prod_range_succ', lurothShift_apply, one_div, mul_inv_rev]
  ring

/-- Every term of a Lüroth series is strictly positive. -/
theorem lurothSeriesTerm_pos (ω : ℕ → LurothDigit) (k : ℕ) : 0 < lurothSeriesTerm ω k := by
  rw [lurothSeriesTerm_def]
  have hprod : 0 < ∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1) :=
    Finset.prod_pos fun j _ ↦ by linarith [lurothDigitVal_mul_sub_one_ge_two (ω j)]
  have hlast : 0 < ((ω k).1 : ℝ) := by linarith [lurothDigitVal_two_le (ω k)]
  positivity

/-- Uniform geometric bound $\text{term}_k(\omega) \le (1 / 2)^{k + 1}$. -/
theorem lurothSeriesTerm_le_half_pow (ω : ℕ → LurothDigit) (k : ℕ) :
    lurothSeriesTerm ω k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [lurothSeriesTerm_def, one_div_pow]
  have hprod : (2 : ℝ) ^ k ≤ ∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1) := by
    calc
      (2 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (2 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1) := by
        gcongr with j; exact lurothDigitVal_mul_sub_one_ge_two (ω j)
  have hden : (2 : ℝ) ^ (k + 1) ≤
      (∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1)) * ((ω k).1 : ℝ) := by
    rw [pow_succ]
    exact mul_le_mul hprod (lurothDigitVal_two_le (ω k)) (by norm_num)
      (le_trans (by positivity) hprod)
  exact one_div_le_one_div_of_le (by positivity) hden

/-- The terms of any Lüroth series are summable. -/
theorem summable_lurothSeriesTerm (ω : ℕ → LurothDigit) : Summable (lurothSeriesTerm ω) :=
  Summable.of_nonneg_of_le (fun k ↦ (lurothSeriesTerm_pos ω k).le) (lurothSeriesTerm_le_half_pow ω)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective)

/-- The Lüroth series evaluation map $\Lambda : \mathscr{D}^{\mathbb{N}} \to \mathbb{R}$. -/
noncomputable def lurothSeries (ω : ℕ → LurothDigit) : ℝ := ∑' k : ℕ, lurothSeriesTerm ω k
theorem lurothSeries_def (ω : ℕ → LurothDigit) :
    lurothSeries ω = ∑' k : ℕ, lurothSeriesTerm ω k := by rfl

private lemma lurothSeriesTerm_const_two (k : ℕ) :
    lurothSeriesTerm (fun _ ↦ ⟨2, le_rfl⟩) k = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [lurothSeriesTerm_def]
  have hprod : (∏ _j ∈ Finset.range k, ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = (2 : ℝ) ^ k := by
    norm_num
  rw [hprod, one_div_pow, pow_succ]
  simp only [Nat.cast_ofNat, one_div, mul_inv_rev]

/-- The constant sequence $(2, 2, 2, \dots)$ evaluates under $\Lambda$ to $1$. -/
@[simp, grind =] theorem lurothSeries_const_two : lurothSeries (fun _ ↦ ⟨2, le_rfl⟩) = 1 := by
  rw [lurothSeries_def]
  simp_rw [lurothSeriesTerm_const_two, pow_succ, mul_comm _ (1 / 2 : ℝ)]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Every Lüroth series $\Lambda(\omega)$ lies in $(0, 1]$. -/
theorem lurothSeries_mem_Ioc (ω : ℕ → LurothDigit) : lurothSeries ω ∈ Set.Ioc 0 1 := by
  rw [lurothSeries_def]
  refine ⟨(summable_lurothSeriesTerm ω).tsum_pos (fun k ↦ (lurothSeriesTerm_pos ω k).le) 0
    (lurothSeriesTerm_pos ω 0), ?_⟩
  rw [← lurothSeries_const_two, lurothSeries_def]
  refine (summable_lurothSeriesTerm ω).tsum_le_tsum (fun k ↦ ?_) (summable_lurothSeriesTerm _)
  rw [lurothSeriesTerm_const_two]; exact lurothSeriesTerm_le_half_pow ω k

/-- The Lüroth series map $\Lambda : \mathscr{D}^{\mathbb{N}} \to \mathbb{R}$ is continuous. -/
theorem continuous_lurothSeries : Continuous lurothSeries := by
  have hfun : lurothSeries = fun ω : ℕ → LurothDigit ↦ ∑' k : ℕ, lurothSeriesTerm ω k := by rfl
  rw [hfun]
  have hval : ∀ j : ℕ, Continuous (fun ω : ℕ → LurothDigit ↦ ((ω j).1 : ℝ)) := fun j ↦
    (continuous_of_discreteTopology (f := fun d : LurothDigit ↦ (d.1 : ℝ))).comp
      (continuous_apply j)
  have hterm : ∀ k : ℕ, Continuous (fun ω : ℕ → LurothDigit ↦ lurothSeriesTerm ω k) := fun k ↦ by
    have hden : Continuous (fun ω : ℕ → LurothDigit ↦
        (∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1)) * ((ω k).1 : ℝ)) :=
      (continuous_finsetProd (Finset.range k) fun j _ ↦
        (hval j).mul ((hval j).sub continuous_const)).mul (hval k)
    refine continuous_const.div hden fun ω ↦ ne_of_gt ?_
    have hprod : 0 < ∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1) :=
      Finset.prod_pos fun j _ ↦ by linarith [lurothDigitVal_mul_sub_one_ge_two (ω j)]
    have hlast : 0 < ((ω k).1 : ℝ) := by linarith [lurothDigitVal_two_le (ω k)]
    positivity
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  refine (tendstoUniformly_tsum_nat hgeom fun k ω ↦ ?_).continuous
    (Filter.Frequently.of_forall fun N ↦
      continuous_finsetSum (Finset.range N) fun k _ ↦ hterm k)
  rw [Real.norm_of_nonneg (lurothSeriesTerm_pos ω k).le]
  exact lurothSeriesTerm_le_half_pow ω k

/-- One-step unfolding of $\Lambda(\omega)$ into $\omega_0$ and $\Lambda(\sigma \omega)$. -/
theorem lurothSeries_step (ω : ℕ → LurothDigit) :
    lurothSeries ω =
      1 / ((ω 0).1 : ℝ) +
        1 / (((ω 0).1 : ℝ) * (((ω 0).1 : ℝ) - 1)) * lurothSeries (lurothShift ω) := by
  rw [lurothSeries_def, (summable_lurothSeriesTerm ω).tsum_eq_zero_add, lurothSeriesTerm_zero]
  simp_rw [lurothSeriesTerm_succ]; rw [tsum_mul_left, ← lurothSeries_def]

/-- The first Lüroth digit of $\Lambda(\omega)$ recovers $\omega_0$. -/
@[simp, grind =] theorem lurothFirstDigit_lurothSeries (ω : ℕ → LurothDigit) :
    lurothFirstDigit (lurothSeries ω) = (ω 0).1 := by
  rw [lurothFirstDigit_eq_iff (lurothSeries_mem_Ioc ω) (ω 0).2, lurothSeries_step]
  have htail := lurothSeries_mem_Ioc (lurothShift ω)
  let d : ℝ := ((ω 0).1 : ℝ)
  have hd2 : 2 ≤ d := lurothDigitVal_two_le (ω 0)
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hden_pos : 0 < 1 / (d * (d - 1)) := by positivity
  refine ⟨by linarith [mul_pos hden_pos htail.1], ?_⟩
  calc
    1 / d + 1 / (d * (d - 1)) * lurothSeries (lurothShift ω)
      ≤ 1 / d + 1 / (d * (d - 1)) * 1 := by gcongr; exact htail.2
    _ = 1 / (d - 1) := by field_simp; ring

/-- Factor relation $\mathcal{L}(\Lambda(\omega)) = \Lambda(\sigma \omega)$. -/
@[simp, grind =] theorem lurothMap_lurothSeries (ω : ℕ → LurothDigit) :
    lurothMap (lurothSeries ω) = lurothSeries (lurothShift ω) := by
  rw [lurothMap_of_mem_Ioc (lurothSeries_mem_Ioc ω), lurothFirstDigit_lurothSeries,
    lurothSeries_step]
  have hd2 : (2 : ℝ) ≤ ((ω 0).1 : ℝ) := lurothDigitVal_two_le (ω 0)
  have hd_ne : ((ω 0).1 : ℝ) ≠ 0 := by linarith
  have hd1_ne : ((ω 0).1 : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

private lemma lurothMap_iterate_lurothSeries (k : ℕ) (ω : ℕ → LurothDigit) :
    lurothMap^[k] (lurothSeries ω) = lurothSeries (lurothShift^[k] ω) := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, lurothMap_lurothSeries, ih, ← Function.iterate_succ_apply]

/-- For every $n \ge 1$, the $n$-th Lüroth digit of $\Lambda(\omega)$ equals $\omega_{n-1}$. -/
theorem lurothDigit_lurothSeries (ω : ℕ → LurothDigit) {n : ℕ} (hn : 1 ≤ n) :
    lurothDigit n (lurothSeries ω) = (ω (n - 1)).1 := by
  rw [lurothDigit_of_one_le hn, lurothMap_iterate_lurothSeries, lurothFirstDigit_lurothSeries,
    lurothShift_iterate_apply, Nat.zero_add]

/-- The sequence of Lüroth digits $(d_1(x), d_2(x), \dots) \in \mathscr{D}^{\mathbb{N}}$ of
$x \in (0, 1]$. -/
noncomputable def toLurothSeq (x : ℝ) (hx : x ∈ Set.Ioc 0 1) : ℕ → LurothDigit :=
  fun k ↦ ⟨lurothDigit (k + 1) x, two_le_lurothDigit hx (Nat.succ_pos k)⟩
theorem toLurothSeq_def (x : ℝ) (hx : x ∈ Set.Ioc 0 1) :
    toLurothSeq x hx =
      fun k ↦ ⟨lurothDigit (k + 1) x, two_le_lurothDigit hx (Nat.succ_pos k)⟩ := by rfl
@[simp, grind =] theorem toLurothSeq_val (x : ℝ) (hx : x ∈ Set.Ioc 0 1) (k : ℕ) :
    (toLurothSeq x hx k).1 = lurothDigit (k + 1) x := by rfl

private lemma lurothShift_toLurothSeq {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    lurothShift (toLurothSeq x hx) = toLurothSeq (lurothMap x) (lurothMap_mem_Ioc hx) := by
  ext k; simp only [lurothShift_apply, toLurothSeq_val]
  exact lurothDigit_succ_of_one_le (Nat.succ_pos k) x

/-- Every $x \in (0, 1]$ equals the sum of the Lüroth series formed from its Lüroth digits. -/
@[simp, grind =] theorem lurothSeries_toLurothSeq {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    lurothSeries (toLurothSeq x hx) = x := by
  have hstep : ∀ (y : ℝ) (hy : y ∈ Set.Ioc 0 1),
      |lurothSeries (toLurothSeq y hy) - y| ≤
        (1 / 2 : ℝ) * |lurothSeries (toLurothSeq (lurothMap y) (lurothMap_mem_Ioc hy)) -
          lurothMap y| := by
    intro y hy
    have hser := lurothSeries_step (toLurothSeq y hy)
    rw [toLurothSeq_val, lurothDigit_one, lurothShift_toLurothSeq] at hser
    have hd2 : (2 : ℝ) ≤ (lurothFirstDigit y : ℝ) := by exact_mod_cast two_le_lurothFirstDigit hy
    let d : ℝ := (lurothFirstDigit y : ℝ)
    have hd_pos : 0 < d := by linarith
    have hd1_pos : 0 < d - 1 := by linarith
    have hy_eq : y = 1 / d + 1 / (d * (d - 1)) * lurothMap y := by
      rw [lurothMap_of_mem_Ioc hy]; field_simp; ring
    have hdiff : lurothSeries (toLurothSeq y hy) - y =
        1 / (d * (d - 1)) *
          (lurothSeries (toLurothSeq (lurothMap y) (lurothMap_mem_Ioc hy)) - lurothMap y) := by
      rw [hser]; conv_lhs => rhs; rw [hy_eq]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by nlinarith)) (abs_nonneg _)
  have hiter : ∀ (k : ℕ) (y : ℝ) (hy : y ∈ Set.Ioc 0 1),
      |lurothSeries (toLurothSeq y hy) - y| ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero =>
      intro y hy
      have hs := lurothSeries_mem_Ioc (toLurothSeq y hy)
      rw [pow_zero, abs_le]; exact ⟨by linarith [hs.1, hy.2], by linarith [hs.2, hy.1]⟩
    | succ k ih =>
      intro y hy
      calc
        |lurothSeries (toLurothSeq y hy) - y|
          ≤ (1 / 2 : ℝ) * |lurothSeries (toLurothSeq (lurothMap y) (lurothMap_mem_Ioc hy)) -
              lurothMap y| := hstep y hy
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (ih (lurothMap y) (lurothMap_mem_Ioc hy)) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  have htend : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact sub_eq_zero.1 (abs_nonpos_iff.1
    (ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ hiter k x hx)))

/-- The Lüroth series map $\Lambda : \mathscr{D}^{\mathbb{N}} \to \mathbb{R}$ is injective. -/
theorem injective_lurothSeries : Function.Injective lurothSeries := fun _ _ h ↦
  funext fun k ↦ Subtype.ext <| by
    simpa [lurothDigit_lurothSeries _ (Nat.succ_pos k)] using congr_arg (lurothDigit (k + 1)) h
@[simp, grind =] theorem toLurothSeq_lurothSeries (ω : ℕ → LurothDigit) :
    toLurothSeq (lurothSeries ω) (lurothSeries_mem_Ioc ω) = ω :=
  injective_lurothSeries (lurothSeries_toLurothSeq (lurothSeries_mem_Ioc ω))
@[simp, grind =] theorem range_lurothSeries : Set.range lurothSeries = Set.Ioc 0 1 := by
  ext x; exact ⟨fun ⟨ω, hω⟩ ↦ hω ▸ lurothSeries_mem_Ioc ω,
    fun hx ↦ ⟨toLurothSeq x hx, lurothSeries_toLurothSeq hx⟩⟩

/-- The symbolic space $\mathscr{D}^{\mathbb{N}}$ and $(0, 1]$ are not homeomorphic. -/
theorem not_nonempty_homeomorph_lurothSpace_Ioc :
    ¬ Nonempty ((ℕ → LurothDigit) ≃ₜ Set.Ioc (0 : ℝ) 1) := by
  rintro ⟨e⟩
  have hconn : IsPreconnected (Set.univ : Set (Set.Ioc (0 : ℝ) 1)) := by
    have : PreconnectedSpace (Set.Ioc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace (isConnected_Ioc (zero_lt_one' ℝ)).isPreconnected
    exact isPreconnected_univ
  have hsub : (e.symm '' Set.univ).Subsingleton :=
    (hconn.image e.symm e.symm.continuous.continuousOn).subsingleton
  let ω₂ : ℕ → LurothDigit := fun _ ↦ ⟨2, le_rfl⟩
  let ω₃ : ℕ → LurothDigit := fun _ ↦ ⟨3, by omega⟩
  have h₂ : ω₂ ∈ e.symm '' Set.univ := ⟨e ω₂, Set.mem_univ _, e.symm_apply_apply ω₂⟩
  have h₃ : ω₃ ∈ e.symm '' Set.univ := ⟨e ω₃, Set.mem_univ _, e.symm_apply_apply ω₃⟩
  have hval := congr_arg Subtype.val (congr_fun (hsub h₂ h₃) 0)
  norm_num [ω₂, ω₃] at hval

/-! ### 3. Convergents, Cylinders, and Interval Structure -/

/-- The level-$n$ Lüroth cylinder $I_n(\mathbf{c}) = \{x \in (0, 1] \mid \forall j < n,\,
d_{j+1}(x) = c_j\}$. -/
def lurothCylinder {n : ℕ} (c : Fin n → ℕ) : Set ℝ :=
  {x ∈ Set.Ioc 0 1 | ∀ j : Fin n, lurothDigit (j.1 + 1) x = c j}
theorem lurothCylinder_def {n : ℕ} (c : Fin n → ℕ) :
    lurothCylinder c = {x ∈ Set.Ioc 0 1 | ∀ j : Fin n, lurothDigit (j.1 + 1) x = c j} := by rfl
@[simp, grind =] theorem mem_lurothCylinder_iff {n : ℕ} {c : Fin n → ℕ} {x : ℝ} :
    x ∈ lurothCylinder c ↔ x ∈ Set.Ioc 0 1 ∧ ∀ j : Fin n, lurothDigit (j.1 + 1) x = c j := by rfl
@[simp, grind =] theorem lurothCylinder_zero (c : Fin 0 → ℕ) :
    lurothCylinder c = Set.Ioc 0 1 := by ext x; simp [mem_lurothCylinder_iff]

/-- Every Lüroth cylinder is contained in $(0, 1]$. -/
theorem lurothCylinder_subset_Ioc {n : ℕ} (c : Fin n → ℕ) :
    lurothCylinder c ⊆ Set.Ioc 0 1 := fun _ hx ↦ hx.1

/-- Every Lüroth cylinder is Borel measurable. -/
theorem measurableSet_lurothCylinder {n : ℕ} (c : Fin n → ℕ) :
    MeasurableSet (lurothCylinder c) := by
  have heq : lurothCylinder c = Set.Ioc 0 1 ∩ ⋂ j : Fin n, lurothDigit (j.1 + 1) ⁻¹' {c j} := by
    ext x; simp [mem_lurothCylinder_iff]
  rw [heq]
  exact measurableSet_Ioc.inter
    (MeasurableSet.iInter fun j ↦ measurable_lurothDigit (j.1 + 1) (measurableSet_singleton _))

/-- Distinct words of length $n$ define disjoint Lüroth cylinders. -/
theorem disjoint_lurothCylinder {n : ℕ} {c c' : Fin n → ℕ} (hne : c ≠ c') :
    Disjoint (lurothCylinder c) (lurothCylinder c') :=
  Set.disjoint_left.2 fun _ hx hx' ↦ hne (funext fun j ↦ (hx.2 j).symm.trans (hx'.2 j))

/-- Membership of $\mathcal{L}^{n-1}(x)$ in a level-$m$ cylinder characterizes the digit block
$(d_n(x), \dots, d_{n+m-1}(x))$ for $x \in (0, 1]$ and $n \ge 1$. -/
theorem iterate_lurothMap_mem_lurothCylinder_iff {x : ℝ} (hx : x ∈ Set.Ioc 0 1) {n m : ℕ}
    (hn : 1 ≤ n) (c : Fin m → ℕ) :
    lurothMap^[n - 1] x ∈ lurothCylinder c ↔ ∀ i : Fin m, lurothDigit (n + i.1) x = c i := by
  rw [mem_lurothCylinder_iff, and_iff_right (lurothMap_iterate_mem_Ioc hx (n - 1))]
  refine forall_congr' fun i ↦ ?_
  have hidx : (i.1 + 1) + (n - 1) = n + i.1 := by omega
  rw [← lurothDigit_add_of_one_le (Nat.succ_pos i.1) (n - 1) x, hidx]

/-- Finite Lüroth convergent $\langle c_1, \dots, c_n \rangle$. -/
noncomputable def lurothConvergent {n : ℕ} (c : Fin n → ℕ) : ℝ :=
  ∑ k : Fin n,
    1 / ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), (c j : ℝ) * ((c j : ℝ) - 1)) *
      (c k : ℝ))
theorem lurothConvergent_def {n : ℕ} (c : Fin n → ℕ) :
    lurothConvergent c =
      ∑ k : Fin n,
        1 / ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), (c j : ℝ) * ((c j : ℝ) - 1)) *
          (c k : ℝ)) := by rfl

/-- Upper endpoint $\langle c_1, \dots, c_{n-1}, c_n - 1 \rangle$ of $I_n(\mathbf{c})$. -/
noncomputable def lurothUpperEndpoint {n : ℕ} (c : Fin n → ℕ) : ℝ :=
  ∑ k : Fin n,
    1 / ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), (c j : ℝ) * ((c j : ℝ) - 1)) *
      (if k.1 + 1 = n then (c k : ℝ) - 1 else (c k : ℝ)))
theorem lurothUpperEndpoint_def {n : ℕ} (c : Fin n → ℕ) :
    lurothUpperEndpoint c =
      ∑ k : Fin n,
        1 / ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), (c j : ℝ) * ((c j : ℝ) - 1)) *
          (if k.1 + 1 = n then (c k : ℝ) - 1 else (c k : ℝ))) := by rfl

/-- Length $\prod_{j=0}^{n-1} \frac{1}{c_j(c_j - 1)}$ of $I_n(\mathbf{c})$. -/
noncomputable def lurothCylinderLength {n : ℕ} (c : Fin n → ℕ) : ℝ :=
  ∏ j : Fin n, 1 / ((c j : ℝ) * ((c j : ℝ) - 1))
theorem lurothCylinderLength_def {n : ℕ} (c : Fin n → ℕ) :
    lurothCylinderLength c = ∏ j : Fin n, 1 / ((c j : ℝ) * ((c j : ℝ) - 1)) := by rfl
@[simp, grind =] theorem lurothConvergent_zero (c : Fin 0 → ℕ) : lurothConvergent c = 0 := by
  simp [lurothConvergent_def]
@[simp, grind =] theorem lurothCylinderLength_zero (c : Fin 0 → ℕ) :
    lurothCylinderLength c = 1 := by simp [lurothCylinderLength_def]

/-- For $n \ge 1$ and $c_j \ge 2$, `lurothUpperEndpoint c` equals `lurothConvergent` with the
final entry decremented by $1$. -/
theorem lurothUpperEndpoint_eq_lurothConvergent_update {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ}
    (hc : ∀ j, 2 ≤ c j) :
    lurothUpperEndpoint c =
      lurothConvergent (Function.update c ⟨n - 1, by omega⟩ (c ⟨n - 1, by omega⟩ - 1)) := by
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  rw [lurothUpperEndpoint_def, lurothConvergent_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod :
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), (c j : ℝ) * ((c j : ℝ) - 1)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1),
          (Function.update c lastIdx (c lastIdx - 1) j : ℝ) *
            ((Function.update c lastIdx (c lastIdx - 1) j : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hj_ne : j ≠ lastIdx := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [lastIdx] at this; omega
    rw [Function.update_of_ne hj_ne]
  rw [hprod]
  by_cases hk : k.1 + 1 = n
  · have hkeq : k = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
    have h2 : 2 ≤ c lastIdx := hc lastIdx
    rw [ite_eq_left hk, hkeq, Function.update_self, Nat.cast_sub (by omega : 1 ≤ c lastIdx),
      Nat.cast_one]
  · have hkne : k ≠ lastIdx := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [lastIdx] at this; omega
    rw [ite_eq_right hk, Function.update_of_ne hkne]

/-- Appending a digit multiplies `lurothCylinderLength` by $\frac{1}{d(d - 1)}$. -/
@[simp, grind =] theorem lurothCylinderLength_snoc {n : ℕ} (c : Fin n → ℕ) (d : ℕ) :
    lurothCylinderLength (Fin.snoc c d) =
      lurothCylinderLength c * (1 / ((d : ℝ) * ((d : ℝ) - 1))) := by
  rw [lurothCylinderLength_def, Fin.prod_univ_castSucc]; simp [lurothCylinderLength_def]

private lemma prod_filter_snoc_castSucc {n : ℕ} (c : Fin n → ℕ) (d : ℕ) (k : Fin n) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < (Fin.castSucc k).1),
        (Fin.snoc (α := fun _ ↦ ℕ) c d j : ℝ) *
          ((Fin.snoc (α := fun _ ↦ ℕ) c d j : ℝ) - 1)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), (c j : ℝ) * ((c j : ℝ) - 1) := by
  have hset : Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < (Fin.castSucc k).1) =
      (Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1)).map
        ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.val_castSucc]
    exact ⟨fun hj ↦ ⟨⟨j.1, lt_trans hj k.2⟩, hj, Fin.ext rfl⟩, fun ⟨i, hi, h⟩ ↦ h ▸ hi⟩
  rw [hset, Finset.prod_map]; simp

private lemma prod_filter_snoc_last {n : ℕ} (c : Fin n → ℕ) (d : ℕ) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < (Fin.last n).1),
        (Fin.snoc (α := fun _ ↦ ℕ) c d j : ℝ) *
          ((Fin.snoc (α := fun _ ↦ ℕ) c d j : ℝ) - 1)) =
      ∏ j : Fin n, (c j : ℝ) * ((c j : ℝ) - 1) := by
  have hset : Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < (Fin.last n).1) =
      Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, h⟩ ↦ h ▸ i.2⟩
  rw [hset, Finset.prod_map]; simp

/-- Appending a digit $d$ advances `lurothConvergent` by `lurothCylinderLength c / d`. -/
@[simp, grind =] theorem lurothConvergent_snoc {n : ℕ} (c : Fin n → ℕ) (d : ℕ) :
    lurothConvergent (Fin.snoc c d) = lurothConvergent c + lurothCylinderLength c / (d : ℝ) := by
  rw [lurothConvergent_def, Fin.sum_univ_castSucc]
  have hinit :
      (∑ k : Fin n,
        1 / ((∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < (Fin.castSucc k).1),
            (Fin.snoc (α := fun _ ↦ ℕ) c d j : ℝ) *
              ((Fin.snoc (α := fun _ ↦ ℕ) c d j : ℝ) - 1)) *
          (Fin.snoc (α := fun _ ↦ ℕ) c d (Fin.castSucc k) : ℝ))) = lurothConvergent c := by
    rw [lurothConvergent_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [prod_filter_snoc_castSucc, Fin.snoc_castSucc]
  rw [hinit, prod_filter_snoc_last, Fin.snoc_last, lurothCylinderLength_def]
  congr 1; simp only [one_div]; rw [mul_inv_rev, ← Finset.prod_inv_distrib]; ring

/-- Appending a digit $d$ sets `lurothUpperEndpoint` to `lurothConvergent c +
lurothCylinderLength c / (d - 1)`. -/
@[simp, grind =] theorem lurothUpperEndpoint_snoc {n : ℕ} (c : Fin n → ℕ) (d : ℕ) :
    lurothUpperEndpoint (Fin.snoc c d) =
      lurothConvergent c + lurothCylinderLength c / ((d : ℝ) - 1) := by
  rw [lurothUpperEndpoint_def, Fin.sum_univ_castSucc]
  have hinit :
      (∑ k : Fin n,
        1 / ((∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < (Fin.castSucc k).1),
            (Fin.snoc (α := fun _ ↦ ℕ) c d j : ℝ) *
              ((Fin.snoc (α := fun _ ↦ ℕ) c d j : ℝ) - 1)) *
          (if (Fin.castSucc k).1 + 1 = n + 1 then
              (Fin.snoc (α := fun _ ↦ ℕ) c d (Fin.castSucc k) : ℝ) - 1
           else (Fin.snoc (α := fun _ ↦ ℕ) c d (Fin.castSucc k) : ℝ)))) = lurothConvergent c := by
    rw [lurothConvergent_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (Fin.castSucc k).1 + 1 ≠ n + 1 := by rw [Fin.val_castSucc]; omega
    rw [ite_eq_right hk, prod_filter_snoc_castSucc, Fin.snoc_castSucc]
  rw [hinit, prod_filter_snoc_last, Fin.snoc_last, Fin.val_last, ite_eq_left rfl,
    lurothCylinderLength_def]
  congr 1; simp only [one_div]; rw [mul_inv_rev, ← Finset.prod_inv_distrib]; ring

/-- For every digit word with $c_j \ge 2$, the cylinder length is strictly positive. -/
theorem lurothCylinderLength_pos {n : ℕ} {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    0 < lurothCylinderLength c := by
  rw [lurothCylinderLength_def]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hj : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc j
  have hpos : 0 < (c j : ℝ) * ((c j : ℝ) - 1) := by nlinarith
  positivity

/-- For $n \ge 1$ and $c_j \ge 2$, `lurothUpperEndpoint c - lurothConvergent c =
lurothCylinderLength c`. -/
theorem lurothUpperEndpoint_sub_lurothConvergent {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ}
    (hc : ∀ j, 2 ≤ c j) :
    lurothUpperEndpoint c - lurothConvergent c = lurothCylinderLength c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsnoc : c = Fin.snoc (Fin.init c) (c (Fin.last m)) := (Fin.snoc_init_self c).symm
  let d : ℕ := c (Fin.last m)
  have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hc (Fin.last m)
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  conv_lhs => rw [hsnoc]
  conv_rhs => rw [hsnoc]
  rw [lurothUpperEndpoint_snoc, lurothConvergent_snoc, lurothCylinderLength_snoc]
  change (lurothConvergent (Fin.init c) + lurothCylinderLength (Fin.init c) / ((d : ℝ) - 1)) -
      (lurothConvergent (Fin.init c) + lurothCylinderLength (Fin.init c) / (d : ℝ)) =
    lurothCylinderLength (Fin.init c) * (1 / ((d : ℝ) * ((d : ℝ) - 1)))
  field_simp; ring

/-- For $n \ge 1$ and $c_j \ge 2$, the finite convergent $\langle c_1, \dots, c_n \rangle$ is
strictly positive. -/
theorem lurothConvergent_pos {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    0 < lurothConvergent c := by
  rw [lurothConvergent_def]
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hprod : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1),
      (c j : ℝ) * ((c j : ℝ) - 1) := Finset.prod_pos fun j _ ↦ by
    have hj : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc j
    nlinarith
  have hk : (2 : ℝ) ≤ (c k : ℝ) := by exact_mod_cast hc k
  have hck : 0 < (c k : ℝ) := by linarith
  positivity

private lemma lurothCylinder_aux :
    ∀ (n : ℕ) (c : Fin n → ℕ), (∀ j, 2 ≤ c j) →
      lurothCylinder c =
        Set.Ioc (lurothConvergent c) (lurothConvergent c + lurothCylinderLength c) ∧
      ∀ x ∈ lurothCylinder c,
        lurothMap^[n] x = (x - lurothConvergent c) / lurothCylinderLength c
  | 0, c, _ => by simp
  | m + 1, c, hc => by
    let c₀ : Fin m → ℕ := Fin.init c
    let d : ℕ := c (Fin.last m)
    have hc₀ : ∀ j, 2 ≤ c₀ j := fun j ↦ hc j.castSucc
    have hd : 2 ≤ d := hc (Fin.last m)
    obtain ⟨ih_set, ih_map⟩ := lurothCylinder_aux m c₀ hc₀
    have hsnoc : c = Fin.snoc c₀ d := (Fin.snoc_init_self c).symm
    let α : ℝ := lurothConvergent c₀
    let L : ℝ := lurothCylinderLength c₀
    have hL_pos : 0 < L := lurothCylinderLength_pos hc₀
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : 0 < (d : ℝ) := by linarith
    have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
    have hmem_snoc : ∀ x : ℝ, x ∈ lurothCylinder (Fin.snoc c₀ d) ↔
        x ∈ lurothCylinder c₀ ∧ lurothFirstDigit (lurothMap^[m] x) = d := fun x ↦ by
      simp only [mem_lurothCylinder_iff, Fin.forall_fin_succ', Fin.val_castSucc, Fin.snoc_castSucc,
        Fin.val_last, Fin.snoc_last, lurothDigit_of_one_le (Nat.succ_pos m)]
      tauto
    have hset : lurothCylinder c =
        Set.Ioc (lurothConvergent c) (lurothConvergent c + lurothCylinderLength c) := by
      have hrhs : lurothConvergent c + lurothCylinderLength c = α + L / ((d : ℝ) - 1) := by
        have hsub := lurothUpperEndpoint_sub_lurothConvergent (Nat.succ_pos m) hc
        have hup : lurothUpperEndpoint c = α + L / ((d : ℝ) - 1) := by
          rw [hsnoc, lurothUpperEndpoint_snoc]
        linarith
      have hlhs : lurothConvergent c = α + L / (d : ℝ) := by rw [hsnoc, lurothConvergent_snoc]
      rw [hrhs, hlhs, hsnoc]
      ext x
      rw [hmem_snoc, Set.mem_Ioc]
      constructor
      · rintro ⟨hx₀, hfd⟩
        have hy_mem := lurothMap_iterate_mem_Ioc hx₀.1 m
        rw [lurothFirstDigit_eq_iff hy_mem hd, ih_map x hx₀] at hfd
        have h1 := (lt_div_iff₀ hL_pos).1 hfd.1
        have h2 := (div_le_iff₀ hL_pos).1 hfd.2
        exact ⟨by linarith [show 1 / (d : ℝ) * L = L / (d : ℝ) by ring],
          by linarith [show 1 / ((d : ℝ) - 1) * L = L / ((d : ℝ) - 1) by ring]⟩
      · rintro ⟨hlow, hhigh⟩
        have hx₀ : x ∈ lurothCylinder c₀ := by
          rw [ih_set, Set.mem_Ioc]
          exact ⟨by linarith [div_pos hL_pos hd_pos],
            by linarith [div_le_self hL_pos.le (by linarith : (1 : ℝ) ≤ (d : ℝ) - 1)]⟩
        refine ⟨hx₀, ?_⟩
        rw [lurothFirstDigit_eq_iff (lurothMap_iterate_mem_Ioc hx₀.1 m) hd, ih_map x hx₀]
        exact ⟨(lt_div_iff₀ hL_pos).2 (by linarith [show 1 / (d : ℝ) * L = L / (d : ℝ) by ring]),
          (div_le_iff₀ hL_pos).2
            (by linarith [show 1 / ((d : ℝ) - 1) * L = L / ((d : ℝ) - 1) by ring])⟩
    refine ⟨hset, fun x hx ↦ ?_⟩
    obtain ⟨hx₀, hfd⟩ := (hmem_snoc x).1 (hsnoc ▸ hx)
    rw [Function.iterate_succ_apply', lurothMap_of_mem_Ioc (lurothMap_iterate_mem_Ioc hx₀.1 m),
      hfd, ih_map x hx₀, hsnoc, lurothConvergent_snoc, lurothCylinderLength_snoc]
    change (d : ℝ) * ((d : ℝ) - 1) * ((x - α) / L) - ((d : ℝ) - 1) =
      (x - (α + L / (d : ℝ))) / (L * (1 / ((d : ℝ) * ((d : ℝ) - 1))))
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
    field_simp; ring

/-- Repaired half-open interval identity for Lüroth cylinders: for $n \ge 1$ and $c_j \ge 2$,
$I_n(\mathbf{c}) = (\langle c_1, \dots, c_n \rangle, \langle c_1, \dots, c_n - 1 \rangle]$. -/
theorem lurothCylinder_eq_Ioc {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    lurothCylinder c = Set.Ioc (lurothConvergent c) (lurothUpperEndpoint c) := by
  rw [(lurothCylinder_aux n c hc).1]
  congr 1; linarith [lurothUpperEndpoint_sub_lurothConvergent hn hc]

/-- On $I_n(\mathbf{c})$ ($c_j \ge 2$), $\mathcal{L}^n(x) = (x - \langle \mathbf{c} \rangle) /
|I_n(\mathbf{c})|$. -/
theorem lurothMap_iterate_on_lurothCylinder {n : ℕ} {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j)
    {x : ℝ} (hx : x ∈ lurothCylinder c) :
    lurothMap^[n] x = (x - lurothConvergent c) / lurothCylinderLength c :=
  (lurothCylinder_aux n c hc).2 x hx

/-- For $n \ge 1$ and $c_j \ge 2$, $\langle c_1, \dots, c_n - 1 \rangle \le 1$. -/
theorem lurothUpperEndpoint_le_one {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    lurothUpperEndpoint c ≤ 1 := by
  have hsub := lurothUpperEndpoint_sub_lurothConvergent hn hc
  have hpos := lurothCylinderLength_pos hc
  have hmem : lurothUpperEndpoint c ∈ lurothCylinder c := by
    rw [lurothCylinder_eq_Ioc hn hc, Set.mem_Ioc]; exact ⟨by linarith, le_rfl⟩
  exact (lurothCylinder_subset_Ioc c hmem).2

/-- Counterexample refuting the open-interval display $(\langle c_1, \dots, c_n \rangle,
\langle c_1, \dots, c_n - 1 \rangle)$ at $n = 1$, $c_1 = 2$. -/
theorem lurothCylinder_ne_Ioo_fin_one_two :
    lurothCylinder (![2] : Fin 1 → ℕ) ≠
      Set.Ioo (lurothConvergent (![2] : Fin 1 → ℕ)) (lurothUpperEndpoint (![2] : Fin 1 → ℕ)) := by
  intro h
  have h1 : (1 : ℝ) ∈ lurothCylinder (![2] : Fin 1 → ℕ) := by
    rw [mem_lurothCylinder_iff]
    refine ⟨⟨zero_lt_one, le_rfl⟩, fun j ↦ ?_⟩
    fin_cases j; simp [lurothFirstDigit_def]
  have hup : lurothUpperEndpoint (![2] : Fin 1 → ℕ) = 1 := by
    have heq : (![2] : Fin 1 → ℕ) = Fin.snoc (![] : Fin 0 → ℕ) 2 := by ext j; fin_cases j; rfl
    rw [heq, lurothUpperEndpoint_snoc, lurothConvergent_zero, lurothCylinderLength_zero]; norm_num
  rw [h, hup, Set.mem_Ioo] at h1
  exact lt_irrefl (1 : ℝ) h1.2

/-- Exact Lebesgue measure formula $\lambda(I_n(\mathbf{c})) =
\prod_{j=1}^n \frac{1}{c_j(c_j - 1)}$ in `ℝ≥0∞`. -/
theorem volume_lurothCylinder {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    MeasureTheory.volume (lurothCylinder c) = ENNReal.ofReal (lurothCylinderLength c) := by
  rw [lurothCylinder_eq_Ioc hn hc, Real.volume_Ioc, lurothUpperEndpoint_sub_lurothConvergent hn hc]

/-- Exact real-valued Lebesgue measure formula $\lambda(I_n(\mathbf{c})) =
\prod_{j=1}^n \frac{1}{c_j(c_j - 1)}$. -/
theorem volumeReal_lurothCylinder {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    MeasureTheory.volume.real (lurothCylinder c) = lurothCylinderLength c := by
  rw [MeasureTheory.measureReal_def, volume_lurothCylinder hn hc,
    ENNReal.toReal_ofReal (lurothCylinderLength_pos hc).le]

/-- Exact Euclidean diameter formula $\mathrm{diam}(I_n(\mathbf{c})) =
\prod_{j=1}^n \frac{1}{c_j(c_j - 1)}$. -/
theorem diam_lurothCylinder {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    Metric.diam (lurothCylinder c) = lurothCylinderLength c := by
  have hsub := lurothUpperEndpoint_sub_lurothConvergent hn hc
  have hpos := lurothCylinderLength_pos hc
  rw [lurothCylinder_eq_Ioc hn hc, Real.diam_Ioc (by linarith), hsub]

/-- Closure of $I_n(\mathbf{c})$ ($n \ge 1$, $c_j \ge 2$) as the compact interval
$[\langle c_1, \dots, c_n \rangle, \langle c_1, \dots, c_n - 1 \rangle]$. -/
theorem closure_lurothCylinder_eq_Icc {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    closure (lurothCylinder c) = Set.Icc (lurothConvergent c) (lurothUpperEndpoint c) := by
  have hsub := lurothUpperEndpoint_sub_lurothConvergent hn hc
  have hpos := lurothCylinderLength_pos hc
  rw [lurothCylinder_eq_Ioc hn hc, closure_Ioc (by linarith)]

/-- The Euclidean diameter of $\overline{I_n(\mathbf{c})}$ equals `lurothCylinderLength c`. -/
theorem diam_closure_lurothCylinder {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    Metric.diam (closure (lurothCylinder c)) = lurothCylinderLength c := by
  rw [Metric.diam_closure, diam_lurothCylinder hn hc]

/-! ### 4. Lebesgue Invariance and Jager–de Vroedt Cylinder-Pullback Independence -/

private lemma preimage_iterate_inter_lurothCylinder_eq_image {k : ℕ} (hk : 1 ≤ k) {c : Fin k → ℕ}
    (hc : ∀ j, 2 ≤ c j) {B : Set ℝ} (hBIoc : B ⊆ Set.Ioc 0 1) :
    (lurothMap^[k] ⁻¹' B) ∩ lurothCylinder c =
      (lurothConvergent c + ·) '' (lurothCylinderLength c • B) := by
  let α : ℝ := lurothConvergent c
  let L : ℝ := lurothCylinderLength c
  have hL_pos : 0 < L := lurothCylinderLength_pos hc
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hsub := lurothUpperEndpoint_sub_lurothConvergent hk hc
  ext x
  constructor
  · rintro ⟨hxB, hxc⟩
    refine ⟨L * lurothMap^[k] x, ⟨lurothMap^[k] x, hxB, rfl⟩, ?_⟩
    rw [lurothMap_iterate_on_lurothCylinder hc hxc]
    change α + L * ((x - α) / L) = x; field_simp; ring
  · rintro ⟨_, ⟨y, hyB, rfl⟩, rfl⟩
    change (α + L * y) ∈ (lurothMap^[k] ⁻¹' B) ∩ lurothCylinder c
    have hyIoc : y ∈ Set.Ioc 0 1 := hBIoc hyB
    have hmem_cyl : α + L * y ∈ lurothCylinder c := by
      rw [lurothCylinder_eq_Ioc hk hc, Set.mem_Ioc]
      exact ⟨by linarith [mul_pos hL_pos hyIoc.1],
        by linarith [mul_le_of_le_one_right hL_pos.le hyIoc.2]⟩
    refine ⟨?_, hmem_cyl⟩
    rw [Set.mem_preimage, lurothMap_iterate_on_lurothCylinder hc hmem_cyl]
    have heq : (α + L * y - α) / L = y := by field_simp; ring
    rwa [heq]

private lemma volume_preimage_same_inter_lurothCylinder {k : ℕ} (hk : 1 ≤ k) {c : Fin k → ℕ}
    (hc : ∀ j, 2 ≤ c j) {B : Set ℝ} (hBIoc : B ⊆ Set.Ioc 0 1) :
    MeasureTheory.volume ((lurothMap^[k] ⁻¹' B) ∩ lurothCylinder c) =
      MeasureTheory.volume B * MeasureTheory.volume (lurothCylinder c) := by
  rw [preimage_iterate_inter_lurothCylinder_eq_image hk hc hBIoc, Set.image_add_left,
    MeasureTheory.measure_preimage_add, MeasureTheory.Measure.addHaar_smul]
  simp [abs_of_pos (lurothCylinderLength_pos hc), volume_lurothCylinder hk hc, mul_comm]

private lemma iUnion_lurothCylinder_fin_one :
    (⋃ d : LurothDigit, lurothCylinder (![d.1] : Fin 1 → ℕ)) = Set.Ioc 0 1 := by
  ext x
  simp only [Set.mem_iUnion, mem_lurothCylinder_iff]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨⟨lurothFirstDigit x, two_le_lurothFirstDigit hx⟩, hx, ?_⟩⟩
  intro j; fin_cases j; simp

/-- The Lüroth map $\mathcal{L}$ preserves Lebesgue measure restricted to $(0, 1]$. -/
theorem measurePreserving_lurothMap_Ioc :
    MeasureTheory.MeasurePreserving lurothMap
      (MeasureTheory.volume.restrict (Set.Ioc 0 1))
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
  refine ⟨measurable_lurothMap, MeasureTheory.Measure.ext fun B hB ↦ ?_⟩
  rw [MeasureTheory.Measure.map_apply measurable_lurothMap hB,
    MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    MeasureTheory.Measure.restrict_apply' measurableSet_Ioc]
  let B₀ : Set ℝ := B ∩ Set.Ioc 0 1
  have hB₀ : B₀ ⊆ Set.Ioc 0 1 := Set.inter_subset_right
  have hpre : lurothMap ⁻¹' B ∩ Set.Ioc 0 1 =
      ⋃ d : LurothDigit, (lurothMap^[1] ⁻¹' B₀) ∩ lurothCylinder (![d.1] : Fin 1 → ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Function.iterate_one, B₀]
    refine ⟨fun ⟨hxB, hxIoc⟩ ↦ ⟨⟨lurothFirstDigit x, two_le_lurothFirstDigit hxIoc⟩,
        ⟨hxB, lurothMap_mem_Ioc hxIoc⟩, hxIoc, fun j ↦ by fin_cases j; simp⟩,
      fun ⟨_, ⟨hxB, _⟩, hxc⟩ ↦ ⟨hxB, hxc.1⟩⟩
  have hdisj_cyl : Pairwise fun d₁ d₂ : LurothDigit ↦
      Disjoint (lurothCylinder (![d₁.1] : Fin 1 → ℕ)) (lurothCylinder (![d₂.1] : Fin 1 → ℕ)) :=
    fun _ _ hne ↦ disjoint_lurothCylinder fun h ↦ hne (Subtype.ext (by simpa using congr_fun h 0))
  have hdisj_inter : Pairwise fun d₁ d₂ : LurothDigit ↦
      Disjoint ((lurothMap^[1] ⁻¹' B₀) ∩ lurothCylinder (![d₁.1] : Fin 1 → ℕ))
        ((lurothMap^[1] ⁻¹' B₀) ∩ lurothCylinder (![d₂.1] : Fin 1 → ℕ)) :=
    fun _ _ hne ↦ (hdisj_cyl hne).mono Set.inter_subset_right Set.inter_subset_right
  have hmeas_inter : ∀ d : LurothDigit,
      MeasurableSet ((lurothMap^[1] ⁻¹' B₀) ∩ lurothCylinder (![d.1] : Fin 1 → ℕ)) :=
    fun _ ↦ (measurable_lurothMap (hB.inter measurableSet_Ioc)).inter
      (measurableSet_lurothCylinder _)
  rw [hpre, MeasureTheory.measure_iUnion hdisj_inter hmeas_inter]
  have hd_ge : ∀ d : LurothDigit, ∀ j : Fin 1, 2 ≤ (![d.1] : Fin 1 → ℕ) j := by
    intro d j; fin_cases j; exact d.2
  have hterm : ∀ d : LurothDigit,
      MeasureTheory.volume ((lurothMap^[1] ⁻¹' B₀) ∩ lurothCylinder (![d.1] : Fin 1 → ℕ)) =
        MeasureTheory.volume B₀ * MeasureTheory.volume (lurothCylinder (![d.1] : Fin 1 → ℕ)) :=
    fun d ↦ volume_preimage_same_inter_lurothCylinder le_rfl (hd_ge d) hB₀
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hsum_cyl : (∑' d : LurothDigit, MeasureTheory.volume (lurothCylinder (![d.1] : Fin 1 → ℕ))) =
      1 := by
    rw [← MeasureTheory.measure_iUnion hdisj_cyl (fun _ ↦ measurableSet_lurothCylinder _),
      iUnion_lurothCylinder_fin_one, Real.volume_Ioc]
    norm_num
  rw [hsum_cyl, mul_one]

/-- Every iterate $\mathcal{L}^u$ preserves Lebesgue measure restricted to $(0, 1]$. -/
theorem measurePreserving_lurothMap_iterate_Ioc (u : ℕ) :
    MeasureTheory.MeasurePreserving (lurothMap^[u])
      (MeasureTheory.volume.restrict (Set.Ioc 0 1))
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
  measurePreserving_lurothMap_Ioc.iterate u

/-- Jager–de Vroedt cylinder-pullback independence: for $1 \le k \le u$, $c_j \ge 2$, and Borel
$B \subseteq (0, 1]$, $\lambda(\mathcal{L}^{-u}(B) \cap I_k(\mathbf{c})) =
\lambda(B)\lambda(I_k(\mathbf{c}))$. -/
theorem volume_preimage_iterate_inter_lurothCylinder {k u : ℕ} (hk : 1 ≤ k) (hku : k ≤ u)
    {c : Fin k → ℕ} (hc : ∀ j, 2 ≤ c j) {B : Set ℝ} (hB : MeasurableSet B)
    (hBIoc : B ⊆ Set.Ioc 0 1) :
    MeasureTheory.volume ((lurothMap^[u] ⁻¹' B) ∩ lurothCylinder c) =
      MeasureTheory.volume B * MeasureTheory.volume (lurothCylinder c) := by
  let B' : Set ℝ := (lurothMap^[u - k] ⁻¹' B) ∩ Set.Ioc 0 1
  have hset : (lurothMap^[u] ⁻¹' B) ∩ lurothCylinder c =
      (lurothMap^[k] ⁻¹' B') ∩ lurothCylinder c := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, B']
    have hiter : lurothMap^[u] x = lurothMap^[u - k] (lurothMap^[k] x) := by
      conv_lhs => rw [show u = (u - k) + k by omega]
      exact Function.iterate_add_apply _ _ _ _
    rw [hiter]
    exact ⟨fun ⟨hxB, hxc⟩ ↦ ⟨⟨hxB, lurothMap_iterate_mem_Ioc hxc.1 k⟩, hxc⟩,
      fun ⟨⟨hxB, _⟩, hxc⟩ ↦ ⟨hxB, hxc⟩⟩
  rw [hset, volume_preimage_same_inter_lurothCylinder hk hc Set.inter_subset_right]
  congr 1
  have hpres := (measurePreserving_lurothMap_iterate_Ioc (u - k)).measure_preimage
    hB.nullMeasurableSet
  rwa [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    MeasureTheory.Measure.restrict_apply' measurableSet_Ioc, Set.inter_eq_self_of_subset_left hBIoc]
    at hpres

/-- Real-valued Lebesgue measure form of Jager–de Vroedt cylinder-pullback independence. -/
theorem volumeReal_preimage_iterate_inter_lurothCylinder {k u : ℕ} (hk : 1 ≤ k) (hku : k ≤ u)
    {c : Fin k → ℕ} (hc : ∀ j, 2 ≤ c j) {B : Set ℝ} (hB : MeasurableSet B)
    (hBIoc : B ⊆ Set.Ioc 0 1) :
    MeasureTheory.volume.real ((lurothMap^[u] ⁻¹' B) ∩ lurothCylinder c) =
      MeasureTheory.volume.real B * MeasureTheory.volume.real (lurothCylinder c) := by
  simp only [MeasureTheory.measureReal_def,
    volume_preimage_iterate_inter_lurothCylinder hk hku hc hB hBIoc, ENNReal.toReal_mul]

/-- For $m \ge 2$, $\{x \in (0, 1] \mid m \le d_1(x)\} = (0, 1/(m - 1)]$. -/
theorem setOf_le_lurothFirstDigit_eq_Ioc {m : ℕ} (hm : 2 ≤ m) :
    {x ∈ Set.Ioc 0 1 | m ≤ lurothFirstDigit x} = Set.Ioc 0 (1 / ((m : ℝ) - 1)) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc, lurothFirstDigit_def]
  constructor
  · rintro ⟨⟨hx0, _⟩, hle⟩
    refine ⟨hx0, ?_⟩
    have hdiv : ((m - 1 : ℕ) : ℝ) ≤ 1 / x :=
      (Nat.le_floor_iff (one_div_nonneg.2 hx0.le)).1 (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hdiv
    exact (le_one_div hx0 hm1_pos).2 hdiv
  · rintro ⟨hx0, hxup⟩
    refine ⟨⟨hx0, hxup.trans (div_le_one_of_le₀ (by linarith) hm1_pos.le)⟩, ?_⟩
    have hdiv : ((m - 1 : ℕ) : ℝ) ≤ 1 / x := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; exact (le_one_div hx0 hm1_pos).1 hxup
    have hfloor : m - 1 ≤ ⌊1 / x⌋₊ := (Nat.le_floor_iff (one_div_nonneg.2 hx0.le)).2 hdiv
    omega

/-- Single-digit tail measure formula: for $n \ge 1$ and $m \ge 2$,
$\lambda(\{x \in (0, 1] \mid d_n(x) \ge m\}) = \frac{1}{m - 1}$. -/
theorem volume_setOf_le_lurothDigit {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    MeasureTheory.volume {x ∈ Set.Ioc 0 1 | m ≤ lurothDigit n x} =
      ENNReal.ofReal (1 / ((m : ℝ) - 1)) := by
  have hset : {x ∈ Set.Ioc 0 1 | m ≤ lurothDigit n x} =
      (lurothMap^[n - 1] ⁻¹' Set.Ioc 0 (1 / ((m : ℝ) - 1))) ∩ Set.Ioc 0 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, lurothDigit_of_one_le hn,
      ← setOf_le_lurothFirstDigit_eq_Ioc hm]
    exact ⟨fun ⟨hx, hm_le⟩ ↦ ⟨⟨lurothMap_iterate_mem_Ioc hx (n - 1), hm_le⟩, hx⟩,
      fun ⟨⟨_, hm_le⟩, hx⟩ ↦ ⟨hx, hm_le⟩⟩
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : Set.Ioc (0 : ℝ) (1 / ((m : ℝ) - 1)) ⊆ Set.Ioc 0 1 :=
    Set.Ioc_subset_Ioc_right (div_le_one_of_le₀ (by linarith) (by linarith))
  have hpres := (measurePreserving_lurothMap_iterate_Ioc (n - 1)).measure_preimage
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 1 / ((m : ℝ) - 1))).nullMeasurableSet
  rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hsub, Real.volume_Ioc, sub_zero] at hpres
  rwa [hset]

/-- Real-valued single-digit tail measure formula $\lambda(\{x \in (0, 1] \mid d_n(x) \ge m\}) =
\frac{1}{m - 1}$ for $n \ge 1$ and $m \ge 2$. -/
theorem volumeReal_setOf_le_lurothDigit {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    MeasureTheory.volume.real {x ∈ Set.Ioc 0 1 | m ≤ lurothDigit n x} = 1 / ((m : ℝ) - 1) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [MeasureTheory.measureReal_def, volume_setOf_le_lurothDigit hn hm,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith))]

/-- Counterexample refuting $\lambda(\{x \in (0, 1] \mid d_n(x) \ge m\}) = 1 / m$ at $n = 1$,
$m = 2$. -/
theorem volumeReal_setOf_two_le_lurothDigit_one_ne_inv_two :
    MeasureTheory.volume.real {x ∈ Set.Ioc 0 1 | 2 ≤ lurothDigit 1 x} ≠ 1 / (2 : ℝ) := by
  rw [volumeReal_setOf_le_lurothDigit le_rfl le_rfl]; norm_num

/-! ### 5. Limsup Sets, Weight Statistics, and Growth Rates $B, b$ -/

private lemma infinite_one_le_and_iff_frequently (P : ℕ → Prop) :
    {n : ℕ | 1 ≤ n ∧ P n}.Infinite ↔ ∃ᶠ n in Filter.atTop, P n := by
  rw [← Nat.frequently_atTop_iff_infinite]
  exact Filter.frequently_congr ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ and_iff_right hn)

/-- The unweighted Lüroth limsup set $\mathcal{E}(\Psi) = \{x \in (0, 1] \mid d_n(x) \ge \Psi(n)
\text{ for infinitely many } n \ge 1\}$. -/
def lurothLimsupSet (Ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ Ψ n ≤ (lurothDigit n x : ℝ)}.Infinite}
theorem lurothLimsupSet_def (Ψ : ℕ → ℝ) :
    lurothLimsupSet Ψ =
      {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ Ψ n ≤ (lurothDigit n x : ℝ)}.Infinite} := by rfl
@[simp, grind =] theorem mem_lurothLimsupSet_iff {Ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ lurothLimsupSet Ψ ↔
      x ∈ Set.Ioc 0 1 ∧ {n : ℕ | 1 ≤ n ∧ Ψ n ≤ (lurothDigit n x : ℝ)}.Infinite := by rfl

/-- Filter characterization of membership in $\mathcal{E}(\Psi)$ using `Filter.Frequently`. -/
theorem mem_lurothLimsupSet_iff_frequently {Ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ lurothLimsupSet Ψ ↔
      x ∈ Set.Ioc 0 1 ∧ ∃ᶠ n in Filter.atTop, Ψ n ≤ (lurothDigit n x : ℝ) := by
  rw [mem_lurothLimsupSet_iff, infinite_one_le_and_iff_frequently]

/-- Every $\mathcal{E}(\Psi)$ is contained in $(0, 1]$. -/
theorem lurothLimsupSet_subset_Ioc (Ψ : ℕ → ℝ) :
    lurothLimsupSet Ψ ⊆ Set.Ioc 0 1 := fun _ hx ↦ hx.1

/-- Pointwise larger threshold functions on $n \ge 1$ yield smaller Lüroth limsup sets. -/
theorem lurothLimsupSet_mono_of_ge {Ψ₁ Ψ₂ : ℕ → ℝ} (h : ∀ n ≥ 1, Ψ₁ n ≤ Ψ₂ n) :
    lurothLimsupSet Ψ₂ ⊆ lurothLimsupSet Ψ₁ := by
  intro x hx; rw [mem_lurothLimsupSet_iff] at hx ⊢
  refine ⟨hx.1, hx.2.mono ?_⟩; rintro n ⟨hn1, hn2⟩; exact ⟨hn1, (h n hn1).trans hn2⟩

/-- The limsup set $\mathcal{E}(\Psi)$ is Borel measurable. -/
theorem measurableSet_lurothLimsupSet (Ψ : ℕ → ℝ) : MeasurableSet (lurothLimsupSet Ψ) := by
  have heq : lurothLimsupSet Ψ =
      Set.Ioc 0 1 ∩ ⋂ N : ℕ, ⋃ n : ℕ, {x : ℝ | N ≤ n ∧ Ψ n ≤ (lurothDigit n x : ℝ)} := by
    ext x
    simp only [mem_lurothLimsupSet_iff_frequently, Filter.frequently_atTop, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [heq]
  refine measurableSet_Ioc.inter (MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦ ?_)
  by_cases hN : N ≤ n
  · simp only [hN, true_and]
    exact (measurableSet_Ici (a := Ψ n)).preimage
      (measurable_from_nat.comp (measurable_lurothDigit n))
  · simp [hN]

/-- The weighted consecutive-digit Lüroth limsup set $\mathcal{E}_{\mathbf{t}}(\Psi)$. -/
def weightedLurothSet {m : ℕ} (t : Fin m → ℝ) (Ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ioc 0 1 |
    {n : ℕ | 1 ≤ n ∧ Ψ n ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i)}.Infinite}
theorem weightedLurothSet_def {m : ℕ} (t : Fin m → ℝ) (Ψ : ℕ → ℝ) :
    weightedLurothSet t Ψ =
      {x ∈ Set.Ioc 0 1 |
        {n : ℕ | 1 ≤ n ∧ Ψ n ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i)}.Infinite} := by
  rfl
@[simp, grind =] theorem mem_weightedLurothSet_iff {m : ℕ} {t : Fin m → ℝ} {Ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ weightedLurothSet t Ψ ↔
      x ∈ Set.Ioc 0 1 ∧
        {n : ℕ | 1 ≤ n ∧ Ψ n ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i)}.Infinite := by
  rfl

/-- Filter characterization of membership in $\mathcal{E}_{\mathbf{t}}(\Psi)$. -/
theorem mem_weightedLurothSet_iff_frequently {m : ℕ} {t : Fin m → ℝ} {Ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ weightedLurothSet t Ψ ↔
      x ∈ Set.Ioc 0 1 ∧
        ∃ᶠ n in Filter.atTop, Ψ n ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i) := by
  rw [mem_weightedLurothSet_iff, infinite_one_le_and_iff_frequently]

/-- Every $\mathcal{E}_{\mathbf{t}}(\Psi)$ is contained in $(0, 1]$. -/
theorem weightedLurothSet_subset_Ioc {m : ℕ} (t : Fin m → ℝ) (Ψ : ℕ → ℝ) :
    weightedLurothSet t Ψ ⊆ Set.Ioc 0 1 := fun _ hx ↦ hx.1

/-- Pointwise larger threshold functions on $n \ge 1$ yield smaller weighted Lüroth limsup sets. -/
theorem weightedLurothSet_mono_of_ge {m : ℕ} (t : Fin m → ℝ) {Ψ₁ Ψ₂ : ℕ → ℝ}
    (h : ∀ n ≥ 1, Ψ₁ n ≤ Ψ₂ n) : weightedLurothSet t Ψ₂ ⊆ weightedLurothSet t Ψ₁ := by
  intro x hx; rw [mem_weightedLurothSet_iff] at hx ⊢
  refine ⟨hx.1, hx.2.mono ?_⟩; rintro n ⟨hn1, hn2⟩; exact ⟨hn1, (h n hn1).trans hn2⟩

/-- Every weighted Lüroth limsup set $\mathcal{E}_{\mathbf{t}}(\Psi)$ is Borel measurable. -/
theorem measurableSet_weightedLurothSet {m : ℕ} (t : Fin m → ℝ) (Ψ : ℕ → ℝ) :
    MeasurableSet (weightedLurothSet t Ψ) := by
  have heq : weightedLurothSet t Ψ =
      Set.Ioc 0 1 ∩ ⋂ N : ℕ, ⋃ n : ℕ,
        {x : ℝ | N ≤ n ∧ Ψ n ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i)} := by
    ext x
    simp only [mem_weightedLurothSet_iff_frequently, Filter.frequently_atTop, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [heq]
  refine measurableSet_Ioc.inter (MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦ ?_)
  by_cases hN : N ≤ n
  · simp only [hN, true_and]
    have hprod : Measurable (fun x : ℝ ↦ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        ((measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).comp
          (measurable_lurothDigit (n + i.1))).pow_const (t i)
    exact (measurableSet_Ici (a := Ψ n)).preimage hprod
  · simp [hN]
@[simp, grind =] theorem weightedLurothSet_fin_one (Ψ : ℕ → ℝ) :
    weightedLurothSet (![1] : Fin 1 → ℝ) Ψ = lurothLimsupSet Ψ := by
  ext x; simp [mem_weightedLurothSet_iff, mem_lurothLimsupSet_iff]

/-- Minimum entry $t = \min_{0 \le i < m} t_i$ of a nonempty weight tuple $\mathbf{t}$. -/
def minWeight {m : ℕ} [NeZero m] (t : Fin m → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty t
theorem minWeight_def {m : ℕ} [NeZero m] (t : Fin m → ℝ) :
    minWeight t = Finset.univ.inf' Finset.univ_nonempty t := by rfl

/-- Maximum entry $T = \max_{0 \le i < m} t_i$ of a nonempty weight tuple $\mathbf{t}$. -/
def maxWeight {m : ℕ} [NeZero m] (t : Fin m → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty t
theorem maxWeight_def {m : ℕ} [NeZero m] (t : Fin m → ℝ) :
    maxWeight t = Finset.univ.sup' Finset.univ_nonempty t := by rfl

/-- Multiplicity $\ell(\mathbf{t}) = \#\{j \in \mathrm{Fin}\, m \mid t_j = T\}$ of `maxWeight t`. -/
noncomputable def maxWeightCount {m : ℕ} [NeZero m] (t : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin m ↦ t j = maxWeight t)).card
theorem maxWeightCount_def {m : ℕ} [NeZero m] (t : Fin m → ℝ) :
    maxWeightCount t = (Finset.univ.filter (fun j : Fin m ↦ t j = maxWeight t)).card := by rfl

/-- Every entry of $\mathbf{t}$ is bounded below by `minWeight t`. -/
theorem minWeight_le {m : ℕ} [NeZero m] (t : Fin m → ℝ) (i : Fin m) : minWeight t ≤ t i := by
  exact Finset.inf'_le t (Finset.mem_univ i)

/-- `minWeight t` is attained at some coordinate $i \in \mathrm{Fin}\, m$. -/
theorem exists_eq_minWeight {m : ℕ} [NeZero m] (t : Fin m → ℝ) :
    ∃ i : Fin m, t i = minWeight t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t; exact ⟨i, hi.symm⟩

/-- If every entry of $\mathbf{t}$ is positive, then `minWeight t` is positive. -/
theorem minWeight_pos {m : ℕ} [NeZero m] {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) : 0 < minWeight t := by
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ ht i

/-- Every entry of $\mathbf{t}$ is bounded above by `maxWeight t`. -/
theorem le_maxWeight {m : ℕ} [NeZero m] (t : Fin m → ℝ) (i : Fin m) : t i ≤ maxWeight t := by
  exact Finset.le_sup' t (Finset.mem_univ i)

/-- `maxWeight t` is attained at some coordinate $i \in \mathrm{Fin}\, m$. -/
theorem exists_eq_maxWeight {m : ℕ} [NeZero m] (t : Fin m → ℝ) :
    ∃ i : Fin m, t i = maxWeight t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty t; exact ⟨i, hi.symm⟩

/-- If every entry of $\mathbf{t}$ is positive, then `maxWeight t` is positive. -/
theorem maxWeight_pos {m : ℕ} [NeZero m] {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) : 0 < maxWeight t :=
  lt_of_lt_of_le (ht 0) (le_maxWeight t 0)

/-- The minimum weight does not exceed the maximum weight. -/
theorem minWeight_le_maxWeight {m : ℕ} [NeZero m] (t : Fin m → ℝ) : minWeight t ≤ maxWeight t :=
  (minWeight_le t 0).trans (le_maxWeight t 0)

/-- At least one coordinate attains `maxWeight t`, so $1 \le \ell(\mathbf{t})$. -/
theorem one_le_maxWeightCount {m : ℕ} [NeZero m] (t : Fin m → ℝ) : 1 ≤ maxWeightCount t := by
  rw [maxWeightCount_def, Finset.one_le_card]
  obtain ⟨i, hi⟩ := exists_eq_maxWeight t
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

/-- The multiplicity $\ell(\mathbf{t})$ of the maximum weight is at most $m$. -/
theorem maxWeightCount_le {m : ℕ} [NeZero m] (t : Fin m → ℝ) : maxWeightCount t ≤ m := by
  rw [maxWeightCount_def]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)

/-- $\ell(\mathbf{t}) = m$ if and only if all weights equal `maxWeight t`. -/
theorem maxWeightCount_eq_iff_forall_eq {m : ℕ} [NeZero m] (t : Fin m → ℝ) :
    maxWeightCount t = m ↔ ∀ i : Fin m, t i = maxWeight t := by
  rw [maxWeightCount_def]
  refine (Iff.of_eq (congr_arg (_ = ·) (Fintype.card_fin m).symm)).trans ?_
  rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]; simp

/-- Extended-real logarithm sending $x \le 0$ to $\bot$ and $x > 0$ to $\log x$. -/
noncomputable def erealLog (x : ℝ) : EReal := if x ≤ 0 then ⊥ else (Real.log x : EReal)
theorem erealLog_def (x : ℝ) : erealLog x = if x ≤ 0 then ⊥ else (Real.log x : EReal) := by rfl
@[simp, grind =] theorem erealLog_of_nonpos {x : ℝ} (hx : x ≤ 0) : erealLog x = ⊥ := by
  rw [erealLog_def, ite_eq_left hx]
@[simp, grind =] theorem erealLog_of_pos {x : ℝ} (hx : 0 < x) :
    erealLog x = (Real.log x : EReal) := by rw [erealLog_def, ite_eq_right (not_le.2 hx)]

/-- Extended-real exponential from `EReal` to `ℝ≥0∞`. -/
noncomputable def erealExp (z : EReal) : ℝ≥0∞ :=
  EReal.rec 0 (fun x ↦ ENNReal.ofReal (Real.exp x)) ⊤ z
theorem erealExp_def (z : EReal) :
    erealExp z = EReal.rec 0 (fun x ↦ ENNReal.ofReal (Real.exp x)) ⊤ z := by rfl
@[simp, grind =] theorem erealExp_bot : erealExp ⊥ = 0 := by rfl
@[simp, grind =] theorem erealExp_top : erealExp ⊤ = ⊤ := by rfl
@[simp, grind =] theorem erealExp_coe (x : ℝ) :
    erealExp (x : EReal) = ENNReal.ofReal (Real.exp x) := by rfl
@[simp, grind =] theorem erealExp_zero : erealExp 0 = 1 := by exact EReal.exp_zero

/-- `erealExp` is strictly increasing from `EReal` to `ℝ≥0∞`. -/
theorem erealExp_strictMono : StrictMono erealExp := by exact EReal.exp_strictMono

/-- Lower logarithmic growth rate $\liminf_{n \to \infty} \frac{\log \Psi(n)}{n}$ in `EReal`. -/
noncomputable def lowerGrowthLog (Ψ : ℕ → ℝ) : EReal :=
  Filter.liminf (fun k : ℕ ↦ erealLog (Ψ (k + 1)) / ((k + 1 : ℕ) : EReal)) Filter.atTop
theorem lowerGrowthLog_def (Ψ : ℕ → ℝ) :
    lowerGrowthLog Ψ =
      Filter.liminf (fun k : ℕ ↦ erealLog (Ψ (k + 1)) / ((k + 1 : ℕ) : EReal)) Filter.atTop := by
  rfl

/-- Lower exponential growth rate $B(\Psi) \in [0, \infty]$. -/
noncomputable def lowerGrowthRate (Ψ : ℕ → ℝ) : ℝ≥0∞ := erealExp (lowerGrowthLog Ψ)
theorem lowerGrowthRate_def (Ψ : ℕ → ℝ) : lowerGrowthRate Ψ = erealExp (lowerGrowthLog Ψ) := by rfl

/-- Lower iterated-logarithmic growth rate $\liminf_{n \to \infty} \frac{\log \log \Psi(n)}{n}$ in
`EReal`, guarded on nonpositive arguments. -/
noncomputable def lowerIteratedGrowthLog (Ψ : ℕ → ℝ) : EReal :=
  Filter.liminf
    (fun k : ℕ ↦ erealLog (if Ψ (k + 1) ≤ 0 then 0 else Real.log (Ψ (k + 1))) /
      ((k + 1 : ℕ) : EReal)) Filter.atTop
theorem lowerIteratedGrowthLog_def (Ψ : ℕ → ℝ) :
    lowerIteratedGrowthLog Ψ =
      Filter.liminf
        (fun k : ℕ ↦ erealLog (if Ψ (k + 1) ≤ 0 then 0 else Real.log (Ψ (k + 1))) /
          ((k + 1 : ℕ) : EReal)) Filter.atTop := by rfl

/-- Lower iterated-exponential growth rate $b(\Psi) \in [0, \infty]$. -/
noncomputable def lowerIteratedGrowthRate (Ψ : ℕ → ℝ) : ℝ≥0∞ :=
  erealExp (lowerIteratedGrowthLog Ψ)
theorem lowerIteratedGrowthRate_def (Ψ : ℕ → ℝ) :
    lowerIteratedGrowthRate Ψ = erealExp (lowerIteratedGrowthLog Ψ) := by rfl

/-- For $\Psi > 0$ on $n \ge 1$, `lowerGrowthLog Ψ` agrees with the `EReal` liminf of
$\frac{\log \Psi(k + 1)}{k + 1}$. -/
theorem lowerGrowthLog_eq_liminf_log_div {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n) :
    lowerGrowthLog Ψ =
      Filter.liminf (fun k : ℕ ↦ ((Real.log (Ψ (k + 1)) / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  rw [lowerGrowthLog_def]; congr 1 with k
  rw [erealLog_of_pos (hΨ (k + 1) (Nat.succ_pos k)), ← EReal.coe_natCast, EReal.coe_div]
@[simp, grind =] theorem lowerGrowthRate_eq_one_iff {Ψ : ℕ → ℝ} :
    lowerGrowthRate Ψ = 1 ↔ lowerGrowthLog Ψ = 0 := by
  rw [lowerGrowthRate_def, ← erealExp_zero, erealExp_strictMono.injective.eq_iff]
@[simp, grind =] theorem lowerGrowthRate_eq_top_iff {Ψ : ℕ → ℝ} :
    lowerGrowthRate Ψ = ⊤ ↔ lowerGrowthLog Ψ = ⊤ := by
  rw [lowerGrowthRate_def, ← erealExp_top, erealExp_strictMono.injective.eq_iff]

/-- Characterization of $B(\Psi) = B_0 > 0$ via `lowerGrowthLog`. -/
theorem lowerGrowthRate_eq_ofReal_iff {Ψ : ℕ → ℝ} {B₀ : ℝ} (hB₀ : 0 < B₀) :
    lowerGrowthRate Ψ = ENNReal.ofReal B₀ ↔ lowerGrowthLog Ψ = (Real.log B₀ : EReal) := by
  conv_lhs => rw [lowerGrowthRate_def, ← Real.exp_log hB₀, ← erealExp_coe]
  exact erealExp_strictMono.injective.eq_iff
@[simp, grind =] theorem lowerIteratedGrowthRate_eq_one_iff {Ψ : ℕ → ℝ} :
    lowerIteratedGrowthRate Ψ = 1 ↔ lowerIteratedGrowthLog Ψ = 0 := by
  rw [lowerIteratedGrowthRate_def, ← erealExp_zero, erealExp_strictMono.injective.eq_iff]
@[simp, grind =] theorem lowerIteratedGrowthRate_eq_top_iff {Ψ : ℕ → ℝ} :
    lowerIteratedGrowthRate Ψ = ⊤ ↔ lowerIteratedGrowthLog Ψ = ⊤ := by
  rw [lowerIteratedGrowthRate_def, ← erealExp_top, erealExp_strictMono.injective.eq_iff]

/-- Characterization of $b(\Psi) = b_0 > 0$ via `lowerIteratedGrowthLog`. -/
theorem lowerIteratedGrowthRate_eq_ofReal_iff {Ψ : ℕ → ℝ} {b₀ : ℝ} (hb₀ : 0 < b₀) :
    lowerIteratedGrowthRate Ψ = ENNReal.ofReal b₀ ↔
      lowerIteratedGrowthLog Ψ = (Real.log b₀ : EReal) := by
  conv_lhs => rw [lowerIteratedGrowthRate_def, ← Real.exp_log hb₀, ← erealExp_coe]
  exact erealExp_strictMono.injective.eq_iff

/-- Scaling law $B(\Psi^\alpha) = B(\Psi)^\alpha$ for $\alpha > 0$ and $\Psi > 0$ on $n \ge 1$. -/
theorem lowerGrowthRate_rpow {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n) {α : ℝ} (hα : 0 < α) :
    lowerGrowthRate (fun n ↦ (Ψ n) ^ α) = (lowerGrowthRate Ψ) ^ α := by
  have hΨα : ∀ n ≥ 1, 0 < (Ψ n) ^ α := fun n hn ↦ Real.rpow_pos_of_pos (hΨ n hn) α
  let iso : EReal ≃o ℝ≥0∞ := EReal.expOrderIso.trans (ENNReal.orderIsoRpow α hα)
  have hiso : (lowerGrowthRate Ψ) ^ α = iso (lowerGrowthLog Ψ) := by rfl
  have hexp : lowerGrowthRate (fun n ↦ (Ψ n) ^ α) =
      EReal.expOrderIso (lowerGrowthLog (fun n ↦ (Ψ n) ^ α)) := by rfl
  rw [hiso, hexp, lowerGrowthLog_eq_liminf_log_div hΨ, lowerGrowthLog_eq_liminf_log_div hΨα,
    iso.liminf_apply (by isBoundedDefault) (by isBoundedDefault)
      (by isBoundedDefault) (by isBoundedDefault),
    EReal.expOrderIso.liminf_apply (by isBoundedDefault) (by isBoundedDefault)
      (by isBoundedDefault) (by isBoundedDefault)]
  congr 1 with k
  simp only [iso, OrderIso.trans_apply, EReal.expOrderIso_apply, ENNReal.orderIsoRpow_apply,
    ← EReal.exp_mul, ← EReal.coe_mul]
  congr 2; rw [Real.log_rpow (hΨ (k + 1) (Nat.succ_pos k))]; ring

private lemma pos_of_coe_lt_erealLog_div {x y : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (h : (x : EReal) < erealLog y / (m : EReal)) : 0 < y := by
  by_contra hnp; push Not at hnp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [erealLog_of_nonpos hnp, ← EReal.coe_natCast,
    EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 hm_pos) (EReal.coe_ne_top _)] at h
  exact not_lt_bot h

/-- If $0 < A < B(\Psi)$, then eventually $A^n < \Psi(n)$. -/
theorem eventually_pow_lt_of_lt_lowerGrowthRate {Ψ : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (h : ENNReal.ofReal A < lowerGrowthRate Ψ) : ∀ᶠ n in Filter.atTop, A ^ n < Ψ n := by
  rw [lowerGrowthRate_def, ← Real.exp_log hA, ← erealExp_coe,
    erealExp_strictMono.lt_iff_lt, lowerGrowthLog_def] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf h)
  refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hlt := hN k (by omega)
  have hpos : 0 < Ψ (k + 1) := pos_of_coe_lt_erealLog_div (Nat.succ_pos k) hlt
  rw [erealLog_of_pos hpos, ← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_lt_coe_iff,
    lt_div_iff₀ (by positivity)] at hlt
  have hlog : Real.log (A ^ (k + 1)) < Real.log (Ψ (k + 1)) := by rwa [Real.log_pow, mul_comm]
  exact (Real.log_lt_log_iff (pow_pos hA _) hpos).1 hlog

/-- If $B(\Psi) < A$ with $0 < A$, then $\Psi(n) \le A^n$ frequently. -/
theorem frequently_le_pow_of_lowerGrowthRate_lt {Ψ : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (h : lowerGrowthRate Ψ < ENNReal.ofReal A) : ∃ᶠ n in Filter.atTop, Ψ n ≤ A ^ n := by
  rw [lowerGrowthRate_def, ← Real.exp_log hA, ← erealExp_coe,
    erealExp_strictMono.lt_iff_lt, lowerGrowthLog_def] at h
  have hfreq :=
    Filter.frequently_atTop.1 (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) h)
  refine Filter.frequently_atTop.2 fun N ↦ ?_
  obtain ⟨k, hkN, hlt⟩ := hfreq N
  refine ⟨k + 1, by omega, ?_⟩
  by_cases hpos : 0 < Ψ (k + 1)
  · rw [erealLog_of_pos hpos, ← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_lt_coe_iff,
      div_lt_iff₀ (by positivity)] at hlt
    have hlog : Real.log (Ψ (k + 1)) < Real.log (A ^ (k + 1)) := by rwa [Real.log_pow, mul_comm]
    exact ((Real.log_lt_log_iff hpos (pow_pos hA _)).1 hlog).le
  · push Not at hpos; exact hpos.trans (pow_pos hA _).le

/-- If $B(\Psi) < A$ with $0 < A$, then $\{n \ge 1 \mid \Psi(n) \le A^n\}$ is infinite. -/
theorem infinite_le_pow_of_lowerGrowthRate_lt {Ψ : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (h : lowerGrowthRate Ψ < ENNReal.ofReal A) : {n : ℕ | 1 ≤ n ∧ Ψ n ≤ A ^ n}.Infinite :=
  (infinite_one_le_and_iff_frequently _).2 (frequently_le_pow_of_lowerGrowthRate_lt hA h)

/-- When $B(\Psi) = \top$, for every $A > 0$ one has $A^n < \Psi(n)$ eventually. -/
theorem eventually_pow_lt_of_lowerGrowthRate_eq_top {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤)
    {A : ℝ} (hA : 0 < A) : ∀ᶠ n in Filter.atTop, A ^ n < Ψ n :=
  eventually_pow_lt_of_lt_lowerGrowthRate hA (hB ▸ ENNReal.ofReal_lt_top)

/-- When $B(\Psi) = \top$, one eventually has $e < \Psi(n)$. -/
theorem eventually_exp_one_lt_of_lowerGrowthRate_eq_top {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤) :
    ∀ᶠ n in Filter.atTop, Real.exp 1 < Ψ n := by
  filter_upwards [eventually_pow_lt_of_lowerGrowthRate_eq_top hB (Real.exp_pos 1),
    Filter.eventually_ge_atTop 1] with n hn hn1
  exact (by simpa using pow_le_pow_right₀ (Real.one_lt_exp_iff.2 zero_lt_one).le hn1 :
    Real.exp 1 ≤ (Real.exp 1) ^ n).trans_lt hn

/-- When $B(\Psi) = \top$, `lowerIteratedGrowthLog Ψ` equals the `EReal` liminf of real quotients
$\frac{\log \log \Psi(k + 1)}{k + 1}$. -/
theorem lowerIteratedGrowthLog_eq_liminf_log_log_div {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤) :
    lowerIteratedGrowthLog Ψ =
      Filter.liminf
        (fun k : ℕ ↦ ((Real.log (Real.log (Ψ (k + 1))) / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  rw [lowerIteratedGrowthLog_def]; refine Filter.liminf_congr ?_
  filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually
    (eventually_exp_one_lt_of_lowerGrowthRate_eq_top hB)] with k hΨe
  have hΨpos : 0 < Ψ (k + 1) := (Real.exp_pos 1).trans hΨe
  have hlog1 : 1 < Real.log (Ψ (k + 1)) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hΨe
  rw [ite_eq_right (not_le.2 hΨpos), erealLog_of_pos (zero_lt_one.trans hlog1),
    ← EReal.coe_natCast, EReal.coe_div]

/-- When $B(\Psi) = \top$, the iterated exponential growth rate satisfies $1 \le b(\Psi)$. -/
theorem one_le_lowerIteratedGrowthRate_of_lowerGrowthRate_eq_top {Ψ : ℕ → ℝ}
    (hB : lowerGrowthRate Ψ = ⊤) : 1 ≤ lowerIteratedGrowthRate Ψ := by
  rw [lowerIteratedGrowthRate_def, ← erealExp_zero, erealExp_strictMono.le_iff_le,
    lowerIteratedGrowthLog_eq_liminf_log_log_div hB]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually
    (eventually_exp_one_lt_of_lowerGrowthRate_eq_top hB)] with k hΨe
  have hlog1 : 1 < Real.log (Ψ (k + 1)) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hΨe
  exact EReal.coe_nonneg.2 (div_nonneg (Real.log_nonneg hlog1.le) (by positivity))

/-- If $0 < c < b(\Psi)$, then eventually $\exp(c^n) \le \Psi(n)$. -/
theorem eventually_exp_pow_le_of_lt_lowerIteratedGrowthRate {Ψ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ENNReal.ofReal c < lowerIteratedGrowthRate Ψ) :
    ∀ᶠ n in Filter.atTop, Real.exp (c ^ n) ≤ Ψ n := by
  rw [lowerIteratedGrowthRate_def, ← Real.exp_log hc, ← erealExp_coe,
    erealExp_strictMono.lt_iff_lt, lowerIteratedGrowthLog_def] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf h)
  refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hlt := hN k (by omega)
  have hinner_pos : 0 < (if Ψ (k + 1) ≤ 0 then 0 else Real.log (Ψ (k + 1))) :=
    pos_of_coe_lt_erealLog_div (Nat.succ_pos k) hlt
  have hΨpos : 0 < Ψ (k + 1) := by
    by_contra hnp; push Not at hnp; rw [ite_eq_left hnp] at hinner_pos; exact lt_irrefl 0 hinner_pos
  rw [ite_eq_right (not_le.2 hΨpos)] at hinner_pos hlt
  rw [erealLog_of_pos hinner_pos, ← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_lt_coe_iff,
    lt_div_iff₀ (by positivity)] at hlt
  have hlogc : Real.log (c ^ (k + 1)) < Real.log (Real.log (Ψ (k + 1))) := by
    rwa [Real.log_pow, mul_comm]
  have hpow := (Real.log_lt_log_iff (pow_pos hc _) hinner_pos).1 hlogc
  exact (by simpa [Real.exp_log hΨpos] using Real.exp_strictMono hpow :
    Real.exp (c ^ (k + 1)) < Ψ (k + 1)).le

/-- If $b(\Psi) < c$ with $0 < c$, then $\Psi(n) \le \exp(c^n)$ frequently. -/
theorem frequently_le_exp_pow_of_lowerIteratedGrowthRate_lt {Ψ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : lowerIteratedGrowthRate Ψ < ENNReal.ofReal c) :
    ∃ᶠ n in Filter.atTop, Ψ n ≤ Real.exp (c ^ n) := by
  rw [lowerIteratedGrowthRate_def, ← Real.exp_log hc, ← erealExp_coe,
    erealExp_strictMono.lt_iff_lt, lowerIteratedGrowthLog_def] at h
  have hfreq :=
    Filter.frequently_atTop.1 (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) h)
  refine Filter.frequently_atTop.2 fun N ↦ ?_
  obtain ⟨k, hkN, hlt⟩ := hfreq N
  refine ⟨k + 1, by omega, ?_⟩
  by_cases hΨpos : 0 < Ψ (k + 1)
  · rw [ite_eq_right (not_le.2 hΨpos)] at hlt
    by_cases hlog_pos : 0 < Real.log (Ψ (k + 1))
    · rw [erealLog_of_pos hlog_pos, ← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_lt_coe_iff,
        div_lt_iff₀ (by positivity)] at hlt
      have hlogc : Real.log (Real.log (Ψ (k + 1))) < Real.log (c ^ (k + 1)) := by
        rwa [Real.log_pow, mul_comm]
      have hpow := (Real.log_lt_log_iff hlog_pos (pow_pos hc _)).1 hlogc
      exact (by simpa [Real.exp_log hΨpos] using Real.exp_strictMono hpow :
        Ψ (k + 1) < Real.exp (c ^ (k + 1))).le
    · push Not at hlog_pos
      have hΨ1 : Ψ (k + 1) ≤ 1 := by simpa [Real.exp_log hΨpos] using Real.exp_monotone hlog_pos
      exact hΨ1.trans (Real.one_le_exp (pow_pos hc _).le)
  · push Not at hΨpos; exact hΨpos.trans (Real.exp_pos _).le

/-- If $b(\Psi) < c$ with $0 < c$, then $\{n \ge 1 \mid \Psi(n) \le \exp(c^n)\}$ is infinite. -/
theorem infinite_le_exp_pow_of_lowerIteratedGrowthRate_lt {Ψ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : lowerIteratedGrowthRate Ψ < ENNReal.ofReal c) :
    {n : ℕ | 1 ≤ n ∧ Ψ n ≤ Real.exp (c ^ n)}.Infinite :=
  (infinite_one_le_and_iff_frequently _).2
    (frequently_le_exp_pow_of_lowerIteratedGrowthRate_lt hc h)

end Papers.arxiv_2306_06886
end
