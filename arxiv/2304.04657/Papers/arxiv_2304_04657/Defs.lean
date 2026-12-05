module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# State-Space Carriers, $\ell_p$ Norms, and Lipschitz Seminorms for Ergodic Iterations

This module defines the state-space carriers, finite-dimensional $\ell_p$ norms, integer-lattice
embeddings, extended Lipschitz seminorms, and extended logarithms used throughout the
formalization of Györfi, Lovas, and Rásonyi, *On the strong stability of ergodic iterations*
(`arXiv:2304.04657`):

- The nonnegative Euclidean orthant `NonnegOrthant d` ($\mathbb{R}_+^d \subset \mathbb{R}^d$)
  with its coordinatewise partial order, complete separable Borel metric structure, and isometric
  coercion to `EuclideanSpace ℝ (Fin d)`.
- The finite-dimensional $\ell_p$ norm `lpNorm p x` ($|x|_p = (\sum_i |x_i|^p)^{1/p}$ for
  $1 \le p < \infty$), its subadditivity, coordinatewise monotonicity on `NonnegOrthant d`,
  $\ell_1$ and $\ell_2$ specializations, and explicit norm equivalence with the Euclidean norm.
- Natural-number and integer-valued vector embeddings `natVecToEuclidean`, `natVecToNonneg`, and
  `IsIntValuedVec`.
- The global Lipschitz seminorm `lipSeminorm g : ℝ≥0∞` ($\|g\| = \sup_{x \ne y}
  \frac{|g(x) - g(y)|}{|x - y|}$ valued in $[0, \infty]$ with zero unbounded-supremum truncation),
  its composition submultiplicativity, countable-dense-subset representation for continuous maps,
  and measurability of parameterized families.
- The extended logarithm `ennrealLog : ℝ≥0∞ → EReal` mapping $0 \mapsto -\infty$,
  $r \in (0, \infty) \mapsto \log r$, and $\infty \mapsto +\infty$.

## Main declarations

- `Papers.arxiv_2304_04657.NonnegOrthant`: nonnegative Euclidean orthant $\mathbb{R}_+^d$.
- `Papers.arxiv_2304_04657.lpNorm`: $\ell_p$ norm $|x|_p = (\sum_i |x_i|^p)^{1/p}$ on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2304_04657.natVecToEuclidean`, `Papers.arxiv_2304_04657.natVecToNonneg`,
  `Papers.arxiv_2304_04657.IsIntValuedVec`: discrete lattice embeddings and integrality.
- `Papers.arxiv_2304_04657.lipSeminorm`: extended Lipschitz seminorm $\|g\| \in [0, \infty]$.
- `Papers.arxiv_2304_04657.ennrealLog`: extended logarithm $[0, \infty] \to [-\infty, \infty]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`):
- Section 1 (lines 179–180) & Section 6 (lines 900–912): `natVecToEuclidean`, `natVecToNonneg`,
  `IsIntValuedVec`.
- Section 2 (lines 210–214): Euclidean norm and `lipSeminorm`, `ennrealLog`.
- Section 2 (line 503) & Section 6 (lines 970–971): `NonnegOrthant`, `lpNorm`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream theorem notes).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section StateSpaces

/-- The nonnegative orthant $\mathbb{R}_+^d \subset \mathbb{R}^d$, represented as the subtype of
vectors in `EuclideanSpace ℝ (Fin d)` with all coordinates nonnegative. -/
@[expose] def NonnegOrthant (d : ℕ) : Type := {x : EuclideanSpace ℝ (Fin d) // ∀ i, 0 ≤ x i}

namespace NonnegOrthant

/-- Zero vector in `NonnegOrthant d`. -/
instance instZero (d : ℕ) : Zero (NonnegOrthant d) := ⟨⟨0, fun _ ↦ le_rfl⟩⟩

/-- Inhabited instance for `NonnegOrthant d` given by `0`. -/
instance instInhabited (d : ℕ) : Inhabited (NonnegOrthant d) := ⟨0⟩

/-- Coordinatewise addition on `NonnegOrthant d`. -/
instance instAdd (d : ℕ) : Add (NonnegOrthant d) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, fun i ↦ add_nonneg (x.2 i) (y.2 i)⟩⟩

/-- Canonical coercion from `NonnegOrthant d` to `EuclideanSpace ℝ (Fin d)`. -/
instance instCoeEuclidean (d : ℕ) :
    CoeOut (NonnegOrthant d) (EuclideanSpace ℝ (Fin d)) :=
  ⟨Subtype.val⟩

/-- Coordinatewise lattice structure on `NonnegOrthant d`. -/
instance instLattice (d : ℕ) : Lattice (NonnegOrthant d) :=
  Subtype.lattice (fun _ _ hx _ i ↦ le_max_of_le_left (hx i))
    (fun _ _ hx hy i ↦ le_min (hx i) (hy i))

/-- Euclidean metric space structure inherited from `EuclideanSpace ℝ (Fin d)`. -/
noncomputable instance instMetricSpace (d : ℕ) : MetricSpace (NonnegOrthant d) :=
  inferInstanceAs <| MetricSpace {x : EuclideanSpace ℝ (Fin d) // ∀ i, 0 ≤ x i}

/-- Subspace measurable structure inherited from `EuclideanSpace ℝ (Fin d)`. -/
instance instMeasurableSpace (d : ℕ) : MeasurableSpace (NonnegOrthant d) :=
  inferInstanceAs <| MeasurableSpace {x : EuclideanSpace ℝ (Fin d) // ∀ i, 0 ≤ x i}

/-- The subtype inclusion `Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)` is an
isometry. -/
theorem isometry_val (d : ℕ) :
    Isometry (Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)) := fun _ _ ↦ rfl

private lemma isInducing_coe (d : ℕ) :
    Topology.IsInducing (fun x : NonnegOrthant d ↦ (x : EuclideanSpace ℝ (Fin d))) :=
  (Isometry.isEmbedding (f := fun x : NonnegOrthant d ↦ (x : EuclideanSpace ℝ (Fin d)))
    (fun _ _ ↦ rfl)).isInducing

/-- Second-countability of `NonnegOrthant d` via its isometric embedding into Euclidean space. -/
instance instSecondCountableTopology (d : ℕ) : SecondCountableTopology (NonnegOrthant d) :=
  (isInducing_coe d).secondCountableTopology

/-- Borel measurability compatibility for `NonnegOrthant d`. -/
instance instBorelSpace (d : ℕ) : BorelSpace (NonnegOrthant d) where
  measurable_eq := by
    have h2 : borel (NonnegOrthant d) =
        MeasurableSpace.comap (fun x : NonnegOrthant d ↦ (x : EuclideanSpace ℝ (Fin d)))
          (borel (EuclideanSpace ℝ (Fin d))) := by
      rw [← borel_comap, ← (isInducing_coe d).eq_induced]
    rw [h2, ← BorelSpace.measurable_eq]; rfl

/-- Completeness of `NonnegOrthant d` as a closed subset of `EuclideanSpace ℝ (Fin d)`. -/
instance instCompleteSpace (d : ℕ) : CompleteSpace (NonnegOrthant d) := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ici 0 := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  exact hclosed.completeSpace_coe

variable {d : ℕ}

/-- Extensionality for `NonnegOrthant d`. -/
@[ext] theorem ext {x y : NonnegOrthant d} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Every coordinate of an element of `NonnegOrthant d` is nonnegative. -/
theorem nonneg (x : NonnegOrthant d) (i : Fin d) : 0 ≤ x.1 i := x.2 i

@[simp] lemma val_mk (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i, 0 ≤ x i) :
    (⟨x, hx⟩ : NonnegOrthant d).1 = x := rfl
@[simp] lemma val_zero : (0 : NonnegOrthant d).1 = 0 := rfl
@[simp] lemma val_add (x y : NonnegOrthant d) : (x + y).1 = x.1 + y.1 := rfl
@[simp] lemma coe_mk (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i, 0 ≤ x i) :
    ((⟨x, hx⟩ : NonnegOrthant d) : EuclideanSpace ℝ (Fin d)) = x := rfl
@[simp] lemma coe_zero : ((0 : NonnegOrthant d) : EuclideanSpace ℝ (Fin d)) = 0 := rfl
@[simp] lemma coe_add (x y : NonnegOrthant d) :
    ((x + y : NonnegOrthant d) : EuclideanSpace ℝ (Fin d)) =
      (x : EuclideanSpace ℝ (Fin d)) + y := rfl
@[simp, grind =] lemma val_sup (x y : NonnegOrthant d) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl
@[simp, grind =] lemma val_inf (x y : NonnegOrthant d) : (x ⊓ y).1 = x.1 ⊓ y.1 := rfl

/-- Coordinatewise characterization of `≤` on `NonnegOrthant d`. -/
@[simp, grind =] theorem le_iff {x y : NonnegOrthant d} : x ≤ y ↔ ∀ i, x.1 i ≤ y.1 i := Iff.rfl

/-- Zero is the least element of `NonnegOrthant d`. -/
theorem zero_le (x : NonnegOrthant d) : 0 ≤ x := le_iff.mpr fun i ↦ x.2 i

/-- Distance in `NonnegOrthant d` equals Euclidean distance in `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =] theorem dist_eq (x y : NonnegOrthant d) : dist x y = dist x.1 y.1 := rfl

/-- Distance to `0` in `NonnegOrthant d` equals the Euclidean norm in `EuclideanSpace ℝ (Fin d)`. -/
theorem dist_zero_right (x : NonnegOrthant d) : dist x 0 = ‖x.1‖ := by
  rw [dist_eq, val_zero, dist_eq_norm, sub_zero]

/-- The subtype inclusion `Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)` is
$1$-Lipschitz. -/
theorem lipschitzWith_val (d : ℕ) :
    LipschitzWith 1 (Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)) :=
  (isometry_val d).lipschitzWith

/-- The subtype inclusion `Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)` is
measurable. -/
@[fun_prop] theorem measurable_val (d : ℕ) :
    Measurable (Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)) :=
  measurable_subtype_coe

/-- Continuity of `Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop] theorem continuous_val (d : ℕ) :
    Continuous (Subtype.val : NonnegOrthant d → EuclideanSpace ℝ (Fin d)) :=
  continuous_subtype_val

/-- A map into `NonnegOrthant d` is measurable if and only if its underlying `EuclideanSpace` map
is measurable. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] (f : Ω → NonnegOrthant d) :
    Measurable f ↔ Measurable (fun ω ↦ (f ω).1) :=
  ⟨fun hf ↦ (measurable_val d).comp hf, fun hf ↦ hf.subtype_mk⟩

end NonnegOrthant

/-- Finite-dimensional $\ell_p$ norm $|x|_p = (\sum_{i=1}^d |x_i|^p)^{1/p}$ on
`EuclideanSpace ℝ (Fin d)`, realized via `PiLp (ENNReal.ofReal p)`. -/
noncomputable def lpNorm {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x)‖

/-- Definitional expansion of `lpNorm`. -/
lemma lpNorm_def {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x)‖ := by rfl

section LpNormAPI

variable {d : ℕ}

/-- Explicit coordinate power-sum formula $|x|_p = (\sum_i |x_i|^p)^{1/p}$ for $0 < p$. -/
theorem lpNorm_eq_sum_rpow {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x = (∑ i : Fin d, |x i| ^ p) ^ (1 / p) := by
  rw [lpNorm_def]
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
  rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_ofReal hp.le]
  simp [Real.norm_eq_abs]

@[simp] lemma lpNorm_nonneg {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lpNorm p x := by
  rw [lpNorm_def]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  exact norm_nonneg _

@[simp] lemma lpNorm_zero {p : ℝ} (hp : 1 ≤ p) :
    lpNorm p (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [lpNorm_def]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simp

/-- Subadditivity (Minkowski's inequality) of `lpNorm p` for $1 \le p$. -/
theorem lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  rw [lpNorm_def, lpNorm_def, lpNorm_def]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  exact norm_add_le (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x))
    (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp y))

/-- Scalar homogeneity of `lpNorm p` for $1 \le p$. -/
theorem lpNorm_smul {p : ℝ} (hp : 1 ≤ p) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (c • x) = |c| * lpNorm p x := by
  rw [lpNorm_def, lpNorm_def]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa [Real.norm_eq_abs] using
    norm_smul c (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x))

/-- Negation invariance of `lpNorm p` for $1 \le p$. -/
@[simp] theorem lpNorm_neg {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (-x) = lpNorm p x := by
  rw [lpNorm_def, lpNorm_def]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  exact norm_neg (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x))

/-- $\ell_1$ specialization: `lpNorm 1 x = ∑ i, |x i|`. -/
theorem lpNorm_one (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm 1 x = ∑ i : Fin d, |x i| := by
  rw [lpNorm_eq_sum_rpow zero_lt_one]
  simp

/-- $\ell_2$ specialization: `lpNorm 2 x = ‖x‖`. -/
@[simp] theorem lpNorm_two (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm 2 x = ‖x‖ := by
  rw [lpNorm_eq_sum_rpow zero_lt_two, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, ← Real.rpow_natCast]
  norm_num

/-- Each coordinate magnitude `|x i|` is bounded by `lpNorm p x` when $1 \le p$. -/
theorem abs_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ lpNorm p x := by
  rw [lpNorm_def]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x)) i

/-- Explicit upper bound on the Euclidean norm in terms of `lpNorm p` ($1 \le p$):
`‖x‖ ≤ Real.sqrt d * lpNorm p x`. -/
theorem norm_le_sqrt_dim_mul_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt (d : ℝ) * lpNorm p x := by
  have hnn : 0 ≤ lpNorm p x := lpNorm_nonneg hp x
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * (lpNorm p x) ^ 2 := by
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, (lpNorm p x) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x i), abs_apply_le_lpNorm hp x i])
            (abs_apply_le_lpNorm hp x i)
      _ = (d : ℝ) * (lpNorm p x) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (lpNorm p x) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * lpNorm p x := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hnn]

/-- Explicit upper bound on `lpNorm p` in terms of the Euclidean norm ($1 \le p$):
`lpNorm p x ≤ (d : ℝ) ^ (1 / p) * ‖x‖`. -/
theorem lpNorm_le_dim_rpow_mul_norm {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x ≤ (d : ℝ) ^ (1 / p) * ‖x‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv_nn : 0 ≤ 1 / p := by positivity
  rw [lpNorm_eq_sum_rpow hp0]
  have hsum : ∑ i : Fin d, |x i| ^ p ≤ (d : ℝ) * ‖x‖ ^ p := by
    calc ∑ i : Fin d, |x i| ^ p
        ≤ ∑ _i : Fin d, ‖x‖ ^ p := by
          refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      _ = (d : ℝ) * ‖x‖ ^ p := by simp
  calc (∑ i : Fin d, |x i| ^ p) ^ (1 / p)
      ≤ ((d : ℝ) * ‖x‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum hinv_nn
    _ = (d : ℝ) ^ (1 / p) * ‖x‖ := by
        rw [Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (norm_nonneg x) _),
          ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Continuity of `lpNorm p` for $1 \le p$. -/
@[fun_prop] theorem continuous_lpNorm {p : ℝ} (hp : 1 ≤ p) :
    Continuous (lpNorm p : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x)) :=
    (PiLp.continuous_toLp (ENNReal.ofReal p) _).comp (PiLp.continuous_ofLp 2 _)
  exact (show Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
    ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x)‖ from continuous_norm.comp hcont).congr
    fun x ↦ (lpNorm_def p x).symm

/-- Measurability of `lpNorm p` for $1 \le p$. -/
@[fun_prop] theorem measurable_lpNorm {p : ℝ} (hp : 1 ≤ p) :
    Measurable (lpNorm p : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (continuous_lpNorm hp).measurable

/-- Coordinatewise monotonicity of `lpNorm p` on nonnegative vectors ($0 < p$): if
`0 ≤ x i ≤ y i` for all `i`, then `lpNorm p x ≤ lpNorm p y`. -/
theorem lpNorm_mono_of_nonneg {p : ℝ} (hp : 0 < p) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    lpNorm p x ≤ lpNorm p y := by
  rw [lpNorm_eq_sum_rpow hp, lpNorm_eq_sum_rpow hp]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [abs_of_nonneg (hx i), abs_of_nonneg ((hx i).trans (hxy i))]
  exact Real.rpow_le_rpow (hx i) (hxy i) hp.le

end LpNormAPI

/-- Canonical embedding of `x : Fin d → ℕ` into `EuclideanSpace ℝ (Fin d)`. -/
def natVecToEuclidean (d : ℕ) (x : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

/-- Definitional expansion of `natVecToEuclidean`. -/
lemma natVecToEuclidean_def (d : ℕ) (x : Fin d → ℕ) :
    natVecToEuclidean d x = WithLp.toLp 2 (fun i ↦ (x i : ℝ)) := by rfl

@[simp, grind =] lemma natVecToEuclidean_apply (d : ℕ) (x : Fin d → ℕ) (i : Fin d) :
    natVecToEuclidean d x i = (x i : ℝ) := by rfl

@[simp, grind =] lemma natVecToEuclidean_zero (d : ℕ) : natVecToEuclidean d 0 = 0 := by
  ext i; simp

/-- Additivity of `natVecToEuclidean`. -/
theorem natVecToEuclidean_add (d : ℕ) (x y : Fin d → ℕ) :
    natVecToEuclidean d (x + y) = natVecToEuclidean d x + natVecToEuclidean d y := by
  ext i; simp [Nat.cast_add]

/-- Injectivity of `natVecToEuclidean`. -/
theorem natVecToEuclidean_injective (d : ℕ) : Function.Injective (natVecToEuclidean d) := by
  intro x y hxy; ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hxy
  simp only [natVecToEuclidean_apply] at hi
  exact Nat.cast_injective hi

/-- Measurability of `natVecToEuclidean` from `Fin d → ℕ` (with discrete $\sigma$-algebra). -/
@[fun_prop] theorem measurable_natVecToEuclidean (d : ℕ) : Measurable (natVecToEuclidean d) := by
  unfold natVecToEuclidean
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
    (Measurable.of_eval fun i ↦ measurable_from_top.comp (measurable_pi_apply i))

/-- Canonical embedding of `x : Fin d → ℕ` into `NonnegOrthant d`. -/
def natVecToNonneg (d : ℕ) (x : Fin d → ℕ) : NonnegOrthant d :=
  ⟨natVecToEuclidean d x, fun i ↦ by simp⟩

/-- Definitional expansion of `natVecToNonneg`. -/
lemma natVecToNonneg_def (d : ℕ) (x : Fin d → ℕ) :
    natVecToNonneg d x = ⟨natVecToEuclidean d x, fun i ↦ by simp⟩ := by rfl

@[simp, grind =] lemma val_natVecToNonneg (d : ℕ) (x : Fin d → ℕ) :
    (natVecToNonneg d x).1 = natVecToEuclidean d x := by rfl

@[grind =] lemma natVecToNonneg_apply (d : ℕ) (x : Fin d → ℕ) (i : Fin d) :
    (natVecToNonneg d x).1 i = (x i : ℝ) := by simp

@[simp, grind =] lemma natVecToNonneg_zero (d : ℕ) : natVecToNonneg d 0 = 0 := by
  ext i; simp

/-- Injectivity of `natVecToNonneg`. -/
theorem natVecToNonneg_injective (d : ℕ) : Function.Injective (natVecToNonneg d) :=
  fun _ _ hxy ↦ natVecToEuclidean_injective d (by simpa using congrArg Subtype.val hxy)

/-- Measurability of `natVecToNonneg`. -/
@[fun_prop] theorem measurable_natVecToNonneg (d : ℕ) : Measurable (natVecToNonneg d) :=
  (NonnegOrthant.measurable_iff _).mpr (by simpa using measurable_natVecToEuclidean d)

/-- Predicate asserting that every coordinate of `x : EuclideanSpace ℝ (Fin d)` is an integer. -/
def IsIntValuedVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i, ∃ k : ℤ, x i = (k : ℝ)

/-- Definitional expansion of `IsIntValuedVec`. -/
lemma isIntValuedVec_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsIntValuedVec x = (∀ i, ∃ k : ℤ, x i = (k : ℝ)) := by rfl

@[simp, grind =] lemma isIntValuedVec_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsIntValuedVec x ↔ ∀ i, ∃ k : ℤ, x i = (k : ℝ) := by rfl

/-- The zero vector in `EuclideanSpace ℝ (Fin d)` is integer-valued. -/
lemma isIntValuedVec_zero (d : ℕ) : IsIntValuedVec (0 : EuclideanSpace ℝ (Fin d)) := by
  rw [isIntValuedVec_iff]; exact fun _ ↦ ⟨0, by simp⟩

/-- Every natural-lattice embedding `natVecToEuclidean d x` is integer-valued. -/
lemma isIntValuedVec_natVecToEuclidean (d : ℕ) (x : Fin d → ℕ) :
    IsIntValuedVec (natVecToEuclidean d x) := by
  rw [isIntValuedVec_iff]; exact fun i ↦ ⟨(x i : ℤ), by simp⟩

/-- Sum of two integer-valued Euclidean vectors is integer-valued. -/
theorem IsIntValuedVec.add {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : IsIntValuedVec x) (hy : IsIntValuedVec y) : IsIntValuedVec (x + y) := by
  rw [isIntValuedVec_iff] at hx hy ⊢
  intro i; obtain ⟨k, hk⟩ := hx i; obtain ⟨m, hm⟩ := hy i; exact ⟨k + m, by simp [hk, hm]⟩

/-- Negation of an integer-valued Euclidean vector is integer-valued. -/
theorem IsIntValuedVec.neg {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : IsIntValuedVec x) :
    IsIntValuedVec (-x) := by
  rw [isIntValuedVec_iff] at hx ⊢
  intro i; obtain ⟨k, hk⟩ := hx i; exact ⟨-k, by simp [hk]⟩

/-- Difference of two integer-valued Euclidean vectors is integer-valued. -/
theorem IsIntValuedVec.sub {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : IsIntValuedVec x) (hy : IsIntValuedVec y) : IsIntValuedVec (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

/-- Two integer-valued Euclidean vectors at distance strictly less than `1` are equal. -/
theorem IsIntValuedVec.eq_of_norm_sub_lt_one {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : IsIntValuedVec x) (hy : IsIntValuedVec y) (hnorm : ‖x - y‖ < 1) : x = y := by
  ext i
  obtain ⟨k, hk⟩ := isIntValuedVec_iff.mp (hx.sub hy) i
  have hcoord : |(x - y) i| ≤ ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  rw [hk] at hcoord
  have hlt : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp (hcoord.trans_lt hnorm)
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hlt.1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hlt.2
    omega
  have hsub0 : x i - y i = 0 := by simpa using hk.trans (by rw [hk0, Int.cast_zero])
  linarith

end StateSpaces

section LipschitzAndExtendedLog

/-- Global Lipschitz seminorm $\|g\| = \sup_{x \ne y} \frac{d(g(x), g(y))}{d(x, y)}$ of a self-map
`g : S → S` on a metric space, valued in `ℝ≥0∞` so non-Lipschitz maps evaluate to `⊤` without
truncation. -/
noncomputable def lipSeminorm {S : Type*} [MetricSpace S] (g : S → S) : ℝ≥0∞ :=
  ⨆ (x : S) (y : S) (_ : x ≠ y), edist (g x) (g y) / edist x y

/-- Definitional expansion of `lipSeminorm`. -/
lemma lipSeminorm_def {S : Type*} [MetricSpace S] (g : S → S) :
    lipSeminorm g = ⨆ (x : S) (y : S) (_ : x ≠ y), edist (g x) (g y) / edist x y := by rfl

section LipSeminormAPI

variable {S : Type*} [MetricSpace S]

/-- Fundamental `edist` bound `edist (g x) (g y) ≤ lipSeminorm g * edist x y`. -/
theorem edist_le_lipSeminorm_mul (g : S → S) (x y : S) :
    edist (g x) (g y) ≤ lipSeminorm g * edist x y := by
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : edist x y ≠ 0 := by simp [edist_eq_zero, hxy]
    have htop : edist x y ≠ ⊤ := edist_ne_top x y
    calc edist (g x) (g y)
        = (edist (g x) (g y) / edist x y) * edist x y :=
          (ENNReal.div_mul_cancel hpos htop).symm
      _ ≤ lipSeminorm g * edist x y := by
          gcongr
          rw [lipSeminorm_def]
          exact le_iSup₂_of_le x y (by simp [hxy])

/-- Real distance bound `dist (g x) (g y) ≤ (lipSeminorm g).toReal * dist x y` when
`lipSeminorm g ≠ ⊤`. -/
theorem dist_le_toReal_lipSeminorm_mul {g : S → S} (hg : lipSeminorm g ≠ ⊤) (x y : S) :
    dist (g x) (g y) ≤ (lipSeminorm g).toReal * dist x y := by
  rw [dist_edist, dist_edist, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hg (edist_ne_top x y))
    (edist_le_lipSeminorm_mul g x y)

/-- Characterization `lipSeminorm g ≤ K ↔ LipschitzWith K g` for `K : ℝ≥0`. -/
theorem lipSeminorm_le_coe_iff {g : S → S} {K : ℝ≥0} :
    lipSeminorm g ≤ (K : ℝ≥0∞) ↔ LipschitzWith K g := by
  rw [lipSeminorm_def, LipschitzWith]
  constructor
  · intro h x y
    by_cases hxy : x = y
    · simp [hxy]
    · have hdiv : edist (g x) (g y) / edist x y ≤ K :=
        (le_iSup₂_of_le x y (by simp [hxy])).trans h
      exact (ENNReal.div_le_iff_le_mul (Or.inl (by simp [edist_eq_zero, hxy]))
        (Or.inl (edist_ne_top x y))).mp hdiv
  · intro h
    refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
    exact ENNReal.div_le_of_le_mul (h x y)

/-- General upper bound criterion for `lipSeminorm g` in `ℝ≥0∞`. -/
theorem lipSeminorm_le_iff {g : S → S} {c : ℝ≥0∞} :
    lipSeminorm g ≤ c ↔ ∀ x y : S, edist (g x) (g y) ≤ c * edist x y := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp only [le_top, true_iff]
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · rw [ENNReal.top_mul (by simp [edist_eq_zero, hxy])]
      exact le_top
  · lift c to ℝ≥0 using hc
    exact lipSeminorm_le_coe_iff

/-- Any map with `lipSeminorm g ≠ ⊤` is `LipschitzWith (lipSeminorm g).toNNReal`. -/
theorem lipschitzWith_toNNReal_of_lipSeminorm_ne_top {g : S → S} (hg : lipSeminorm g ≠ ⊤) :
    LipschitzWith (lipSeminorm g).toNNReal g :=
  lipSeminorm_le_coe_iff.mp (by simp [ENNReal.coe_toNNReal hg])

/-- Submultiplicativity of `lipSeminorm` under composition:
`lipSeminorm (g₁ ∘ g₂) ≤ lipSeminorm g₁ * lipSeminorm g₂`. -/
theorem lipSeminorm_comp_le (g₁ g₂ : S → S) :
    lipSeminorm (g₁ ∘ g₂) ≤ lipSeminorm g₁ * lipSeminorm g₂ := by
  rw [lipSeminorm_le_iff]
  intro x y
  calc edist (g₁ (g₂ x)) (g₁ (g₂ y))
      ≤ lipSeminorm g₁ * edist (g₂ x) (g₂ y) := edist_le_lipSeminorm_mul g₁ (g₂ x) (g₂ y)
    _ ≤ lipSeminorm g₁ * (lipSeminorm g₂ * edist x y) := by
        gcongr; exact edist_le_lipSeminorm_mul g₂ x y
    _ = (lipSeminorm g₁ * lipSeminorm g₂) * edist x y := (mul_assoc _ _ _).symm

/-- `lipSeminorm id ≤ 1`. -/
theorem lipSeminorm_id_le : lipSeminorm (id : S → S) ≤ 1 :=
  lipSeminorm_le_coe_iff.mpr LipschitzWith.id

/-- On a nontrivial metric space, `lipSeminorm id = 1`. -/
@[simp] theorem lipSeminorm_id [Nontrivial S] : lipSeminorm (id : S → S) = 1 := by
  refine le_antisymm lipSeminorm_id_le ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  rw [lipSeminorm_def]
  refine le_iSup₂_of_le x y ?_
  simp [hxy, ENNReal.div_self (by simp [edist_eq_zero, hxy]) (edist_ne_top x y)]

/-- `lipSeminorm` of a constant map is `0`. -/
@[simp] theorem lipSeminorm_const (c : S) : lipSeminorm (fun _ : S ↦ c) = 0 := by
  simp [lipSeminorm_def]

/-- Countable-dense-subset representation of `lipSeminorm` for continuous maps on a separable
metric space. -/
theorem lipSeminorm_eq_iSup_dense {s : ℕ → S} (hdense : DenseRange s) {g : S → S}
    (hg : Continuous g) :
    lipSeminorm g =
      ⨆ (i : ℕ) (j : ℕ) (_ : s i ≠ s j), edist (g (s i)) (g (s j)) / edist (s i) (s j) := by
  let R := ⨆ (i : ℕ) (j : ℕ) (_ : s i ≠ s j), edist (g (s i)) (g (s j)) / edist (s i) (s j)
  refine le_antisymm ?_ (iSup₂_le fun i j ↦ iSup_le fun hij ↦ by
    rw [lipSeminorm_def]; exact le_iSup₂_of_le (s i) (s j) (by simp [hij]))
  rw [lipSeminorm_le_iff]
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  · obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hdense x)
    obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp (hdense y)
    choose iu hiu using fun n ↦ mem_range.mp (hu_mem n)
    choose iv hiv using fun n ↦ mem_range.mp (hv_mem n)
    have hu' : Tendsto (fun n ↦ s (iu n)) atTop (𝓝 x) :=
      hu_tend.congr fun n ↦ (hiu n).symm
    have hv' : Tendsto (fun n ↦ s (iv n)) atTop (𝓝 y) :=
      hv_tend.congr fun n ↦ (hiv n).symm
    have hne : ∀ᶠ n : ℕ in atTop, s (iu n) ≠ s (iv n) := by
      have hd_pos : 0 < dist x y := dist_pos.mpr hxy
      have hd_tend : Tendsto (fun n ↦ dist (s (iu n)) (s (iv n))) atTop (𝓝 (dist x y)) :=
        hu'.dist hv'
      filter_upwards [hd_tend.eventually (lt_mem_nhds hd_pos)] with n hn h_eq
      simp [h_eq] at hn
    have hle_ev : ∀ᶠ n : ℕ in atTop, edist (g (s (iu n))) (g (s (iv n))) ≤
        R * edist (s (iu n)) (s (iv n)) := by
      filter_upwards [hne] with n hn
      have hdiv : edist (g (s (iu n))) (g (s (iv n))) / edist (s (iu n)) (s (iv n)) ≤ R :=
        le_iSup₂_of_le (iu n) (iv n) (by simp [hn])
      have hpos : edist (s (iu n)) (s (iv n)) ≠ 0 := by simp [edist_eq_zero, hn]
      calc edist (g (s (iu n))) (g (s (iv n)))
          = (edist (g (s (iu n))) (g (s (iv n))) / edist (s (iu n)) (s (iv n))) *
              edist (s (iu n)) (s (iv n)) :=
            (ENNReal.div_mul_cancel hpos (edist_ne_top _ _)).symm
        _ ≤ R * edist (s (iu n)) (s (iv n)) := by gcongr
    have hlhs : Tendsto (fun n ↦ edist (g (s (iu n))) (g (s (iv n)))) atTop
        (𝓝 (edist (g x) (g y))) := (hg.tendsto x).comp hu' |>.edist ((hg.tendsto y).comp hv')
    have hrhs : Tendsto (fun n ↦ R * edist (s (iu n)) (s (iv n))) atTop (𝓝 (R * edist x y)) := by
      rcases eq_or_ne R ⊤ with hR | hR
      · rw [hR]
        have hev_top : ∀ᶠ n : ℕ in atTop, (⊤ : ℝ≥0∞) * edist (s (iu n)) (s (iv n)) = ⊤ := by
          filter_upwards [hne] with n hn
          exact ENNReal.top_mul (by simp [edist_eq_zero, hn])
        rw [ENNReal.top_mul (by simp [edist_eq_zero, hxy])]
        exact tendsto_const_nhds.congr' (hev_top.mono fun _ h ↦ h.symm)
      · exact ENNReal.Tendsto.const_mul (hu'.edist hv') (Or.inr hR)
    exact le_of_tendsto_of_tendsto hlhs hrhs hle_ev

/-- Measurability of `ω ↦ lipSeminorm (G ω)` on a separable metric space whenever each `G ω` is
continuous and `ω ↦ G ω x` is measurable for every fixed `x : S`. -/
theorem measurable_lipSeminorm [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {G : Ω → S → S}
    (hG_cont : ∀ ω, Continuous (G ω)) (hG_meas : ∀ x : S, Measurable (fun ω ↦ G ω x)) :
    Measurable (fun ω ↦ lipSeminorm (G ω)) := by
  rcases isEmpty_or_nonempty S with hS | _
  · have hzero : (fun ω ↦ lipSeminorm (G ω)) = fun _ ↦ 0 := by ext ω; simp [lipSeminorm_def]
    rw [hzero]; exact measurable_const
  · let s := TopologicalSpace.denseSeq S
    have hdense : DenseRange s := TopologicalSpace.denseRange_denseSeq S
    have heq : (fun ω ↦ lipSeminorm (G ω)) = fun ω ↦
        ⨆ (i : ℕ) (j : ℕ) (_ : s i ≠ s j),
          edist (G ω (s i)) (G ω (s j)) / edist (s i) (s j) := by
      ext ω; exact lipSeminorm_eq_iSup_dense hdense (hG_cont ω)
    rw [heq]
    refine Measurable.iSup fun i ↦ Measurable.iSup fun j ↦ ?_
    by_cases hij : s i ≠ s j
    · simp only [iSup_pos hij]
      exact ((hG_meas (s i)).edist (hG_meas (s j))).div measurable_const
    · simp only [iSup_neg hij]
      exact measurable_const

end LipSeminormAPI

/-- Extended logarithm on `ℝ≥0∞`, mapping `0 ↦ ⊥`, `⊤ ↦ ⊤`, and finite positive `r` to
`(Real.log r.toReal : EReal)`. -/
noncomputable def ennrealLog (r : ℝ≥0∞) : EReal :=
  if r = ⊤ then ⊤ else MeasureTheory.erealLog r.toReal

/-- Definitional expansion of `ennrealLog`. -/
lemma ennrealLog_def (r : ℝ≥0∞) :
    ennrealLog r = if r = ⊤ then ⊤ else MeasureTheory.erealLog r.toReal := by rfl

@[simp] lemma ennrealLog_zero : ennrealLog 0 = ⊥ := by
  simp [ennrealLog_def, MeasureTheory.erealLog_zero]

@[simp] lemma ennrealLog_one : ennrealLog 1 = 0 := by
  simp [ennrealLog_def, MeasureTheory.erealLog_one]

@[simp] lemma ennrealLog_top : ennrealLog ⊤ = ⊤ := by
  simp [ennrealLog_def]

lemma ennrealLog_of_ne_top {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    ennrealLog r = MeasureTheory.erealLog r.toReal := by
  simp [ennrealLog_def, hr]

@[simp] lemma ennrealLog_ofReal {t : ℝ} (ht : 0 ≤ t) :
    ennrealLog (ENNReal.ofReal t) = MeasureTheory.erealLog t := by
  simp [ennrealLog_def, ENNReal.toReal_ofReal ht]

@[simp] lemma ennrealLog_coe (x : ℝ≥0) :
    ennrealLog (x : ℝ≥0∞) = MeasureTheory.erealLog (x : ℝ) := by
  simp [ennrealLog_def]

/-- Monotonicity of `ennrealLog` on `ℝ≥0∞`. -/
theorem ennrealLog_mono {a b : ℝ≥0∞} (hab : a ≤ b) : ennrealLog a ≤ ennrealLog b := by
  by_cases hb : b = ⊤
  · simp [hb]
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    rw [ennrealLog_of_ne_top ha, ennrealLog_of_ne_top hb]
    exact MeasureTheory.erealLog_mono (ENNReal.toReal_mono hb hab)

/-- Additivity of `ennrealLog` on finite nonnegative arguments (`a ≠ ⊤`, `b ≠ ⊤`). -/
theorem ennrealLog_mul {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ennrealLog (a * b) = ennrealLog a + ennrealLog b := by
  rw [ennrealLog_of_ne_top (ENNReal.mul_ne_top ha hb), ennrealLog_of_ne_top ha,
    ennrealLog_of_ne_top hb, ENNReal.toReal_mul]
  exact MeasureTheory.erealLog_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Measurability of `ennrealLog`. -/
@[fun_prop] theorem measurable_ennrealLog : Measurable ennrealLog := by
  unfold ennrealLog
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (MeasureTheory.measurable_erealLog.comp ENNReal.measurable_toReal)

end LipschitzAndExtendedLog

end Papers.arxiv_2304_04657
