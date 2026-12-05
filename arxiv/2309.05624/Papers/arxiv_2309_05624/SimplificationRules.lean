module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Romina Omidi, "An exact
   algorithm for linear optimization problem subject to max-product fuzzy relational
   inequalities with fuzzy constraints", arXiv:2309.05624, https://arxiv.org/abs/2309.05624v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2309_05624.FuzzyDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Simplification Rules for Max-Product Fuzzy Relational Inequalities with Fuzzy Constraints

This module formalizes Section 4 of Ghodousian and Omidi (`arXiv:2309.05624v1`), establishing
continuity and monotonicity of the auxiliary functions $\lambda_0, \lambda_i, \lambda_{ij}$, the
active optimality balance $\lambda_0(x^*) = \Lambda(x^*)$ at global maximizers over $[0, 1]^J$,
the second simplification rule eliminating positive- and nonnegative-cost columns, the entrywise
decomposition reducing $\Lambda$ to active negative-cost entries $J'_i$, and the third
simplification rule resetting inactive entries and saturating unconstrained negative-cost
coordinates at $1$.

## Main declarations

- `Papers.arxiv_2309_05624.continuous_lambdaRow`,
  `Papers.arxiv_2309_05624.antitone_lambdaRow`,
  `Papers.arxiv_2309_05624.strictAnti_lambdaEntry_iff`,
  `Papers.arxiv_2309_05624.lambda0_lt_of_coord_lt_of_pos`,
  `Papers.arxiv_2309_05624.lambda0_lt_of_coord_lt_of_neg`: continuity and monotonicity properties
  of $\lambda_i$, $\lambda_{ij}$, and $\lambda_0$.
- `Papers.arxiv_2309_05624.not_exists_strict_lambda0_improvement`: exclusion of simultaneous
  strict $\lambda_0$-improvements above $\Lambda(x_{\mathrm{opt}})$ at global maximizers over
  $[0, 1]^J$.
- `Papers.arxiv_2309_05624.eq_zero_of_isMaxOn_bigLambda_of_pos`,
  `Papers.arxiv_2309_05624.bigLambda_le_projectNegCost`,
  `Papers.arxiv_2309_05624.isMaxOn_submatrix_iff_extendFromNegCost`: vanishing of positive-cost
  optimal coordinates and column reduction to $J' = \{j \in J : c_j < 0\}$.
- `Papers.arxiv_2309_05624.lambdaRow_eq_inf'_lambdaEntry`,
  `Papers.arxiv_2309_05624.one_le_lambdaEntry_of_le`,
  `Papers.arxiv_2309_05624.lambdaRow_eq_inf'_activeNegCols`,
  `Papers.arxiv_2309_05624.reducedBigLambda_eq_bigLambda`: entrywise representation of $\lambda_i$
  and exact reduction to active negative-cost index sets $J'_i$.
- `Papers.arxiv_2309_05624.isMaxOn_resetCrispEntry_iff`,
  `Papers.arxiv_2309_05624.isMaxOn_thirdSimplifiedMatrix_iff`,
  `Papers.arxiv_2309_05624.eq_one_of_isMaxOn_bigLambda_of_forall_notMem_activeNegCols`:
  invariance of optimal solutions under resetting inactive entries to $0$ and saturation
  $x_{j_0}^* = 1$ when $j_0 \in J'$ belongs to no $J'_i$.

## Source correspondence

- Corollary 1 (`paper.tex:232`): `continuous_lambdaRow`,
  `antitone_lambdaRow`, `antitone_lambdaEntry`, `strictAnti_lambdaEntry`,
  `strictAnti_lambdaEntry_iff`, `lambda0_lt_of_coord_lt_of_pos`, `lambda0_lt_of_coord_lt_of_neg`,
  `strictAnti_lambda0_update_of_pos`, `strictMono_lambda0_update_of_neg`.
- Optimality balance (`paper.tex:249-253, 341`): `not_exists_strict_lambda0_improvement`.
- Theorem 3 (`paper.tex:249-253`): `eq_zero_of_isMaxOn_bigLambda_of_pos`.
- Corollary 2 (`paper.tex:255`): `projectNegCost_mem_Icc`, `bigLambda_le_projectNegCost`,
  `isMaxOn_projectNegCost_of_isMaxOn`, `crispOptVal_submatrix`, `bigLambda_extendFromNegCost`,
  `isMaxOn_submatrix_iff_extendFromNegCost`.
- Lemma 1 (`paper.tex:258-261`): `lambdaRow_eq_inf'_lambdaEntry`.
- Lemma 2 (`paper.tex:273-276`): `one_le_lambdaEntry_of_le`.
- Theorem 4 and Problem (17) (`paper.tex:279-288`):
  `one_le_lambdaEntry_of_notMem_activeNegCols`, `activeNegCols_nonempty_of_lambdaRow_lt_one`,
  `lambdaRow_eq_inf'_activeNegCols`, `reducedBigLambda_eq_bigLambda`.
- Corollary 3(a,b) (`paper.tex:291-295`): `crispOptVal_resetCrispEntry_of_notMem_activeNegCols`,
  `crispOptVal_thirdSimplifiedMatrix`, `bigLambda_resetCrispEntry_eq_of_projectNegCost`,
  `bigLambda_thirdSimplifiedMatrix_eq_of_projectNegCost`, `isMaxOn_resetCrispEntry_iff`,
  `isMaxOn_thirdSimplifiedMatrix_iff`,
  `eq_one_of_isMaxOn_bigLambda_of_forall_notMem_activeNegCols`.

## Formalization Notes

- Corollary 1 (`paper.tex:232`) states that $\lambda_{ij}$ is strictly decreasing for all
  $i \in I, j \in J$; for $d_i > 0$, $\lambda_{ij}$ is non-increasing when $a_{ij} \ge 0$ and
  strictly decreasing if and only if $a_{ij} > 0$ (`strictAnti_lambdaEntry_iff`).
- In the proofs of Theorem 3 (`paper.tex:252`) and Corollary 3(b) (`paper.tex:294`), modifying a
  coordinate yields $\lambda_0(x') > \lambda_0(x^*)$ and $\lambda_i(x') \ge \lambda_i(x^*)$
  ($i \in I$), so convex interpolation toward the crisp optimum is used to obtain a strict increase
  in $\Lambda$; in Corollary 2 (`paper.tex:255`), coordinates with $c_j = 0$ need not vanish at
  every maximizer, but `projectNegCost` weakly increases $\Lambda$ and preserves optimality.
- In Lemma 2 (`paper.tex:276`), the proof text reverses inequality directions ($a_{ij} \ge b_i$ for
  $a_{ij} \le b_i$). In Theorem 4 (`paper.tex:279-282`), the isolated row identity
  $\lambda_i(x) = \min_{j \in J'_i} \lambda_{ij}(x_j)$ requires $\lambda_i(x) < 1$ (which implies
  $J'_i \ne \emptyset$), whereas the combined Problem (17) identity `reducedBigLambda_eq_bigLambda`
  holds unconditionally on $\{x \in [0, 1]^J : \forall j \notin J',\; x_j = 0\}$ since
  $\Lambda(x) < 1$.
- In Corollary 3 (`paper.tex:291`), full-cube maximizer equivalence under resetting $(i_0, j_0)$
  requires $a_{i_0 j_0} \le b_{i_0}$ or $c_{j_0} \ne 0$, and part (b) ($x_{j_0}^* = 1$) applies to
  negative-cost columns $j_0 \in J'$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_05624

section SimplificationRules

variable {I J : Type*}

/-! ### Continuity and Monotonicity of Auxiliary Functions -/

/-- For every row $i \in I$, the auxiliary function $\lambda_i : \mathbb{R}^J \to \mathbb{R}$ is
continuous. -/
theorem continuous_lambdaRow [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (i : I) :
    Continuous (lambdaRow A b d i) := by
  have hmax : Continuous (fun x : J → ℝ ↦ maxProdRow A x i) := by
    rw [funext (fun x ↦ maxProdRow_def A x i)]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty
      (fun j _ ↦ Continuous.mul continuous_const (continuous_apply j))
  rw [funext (lambdaRow_def A b d i)]
  exact continuous_const.sub (continuous_const.mul hmax)

/-- When row $i$ of $A$ has nonnegative entries and $d_i > 0$, the auxiliary row function
$\lambda_i$ is antitone (non-increasing) with respect to the componentwise order on
$\mathbb{R}^J$. -/
theorem antitone_lambdaRow [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {i : I}
    (hA : ∀ j, 0 ≤ A i j) (hd : 0 < d i) :
    Antitone (lambdaRow A b d i) := by
  intro x y hxy
  rw [lambdaRow_def, lambdaRow_def, constraintInvTol_def]
  have hmax : maxProdRow A x i ≤ maxProdRow A y i :=
    maxProdRow_le_iff.mpr fun j ↦
      le_trans (mul_le_mul_of_nonneg_left (hxy j) (hA j)) (entry_mul_le_maxProdRow A y i j)
  linarith [mul_le_mul_of_nonneg_left hmax (div_nonneg zero_le_one (le_of_lt hd))]

/-- When $a_{ij} \ge 0$ and $d_i > 0$, the coordinatewise auxiliary function $\lambda_{ij}$ is
antitone on $\mathbb{R}$. -/
theorem antitone_lambdaEntry {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} {j : J}
    (hA : 0 ≤ A i j) (hd : 0 < d i) :
    Antitone (lambdaEntry A b d i j) := by
  intro t₁ t₂ ht
  rw [lambdaEntry_def, lambdaEntry_def, constraintInvTol_def]
  linarith [mul_le_mul_of_nonneg_left ht
    (mul_nonneg (div_nonneg zero_le_one (le_of_lt hd)) hA)]

/-- When $a_{ij} > 0$ and $d_i > 0$, the coordinatewise auxiliary function $\lambda_{ij}$ is
strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_lambdaEntry {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} {j : J}
    (hA : 0 < A i j) (hd : 0 < d i) :
    StrictAnti (lambdaEntry A b d i j) := by
  intro t₁ t₂ ht
  rw [lambdaEntry_def, lambdaEntry_def, constraintInvTol_def]
  linarith [mul_lt_mul_of_pos_left ht (mul_pos (div_pos one_pos hd) hA)]

/-- For $d_i > 0$, the coordinatewise auxiliary function $\lambda_{ij}$ is strictly decreasing if
and only if $a_{ij} > 0$. -/
theorem strictAnti_lambdaEntry_iff {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} {j : J}
    (hd : 0 < d i) :
    StrictAnti (lambdaEntry A b d i j) ↔ 0 < A i j := by
  refine ⟨fun h ↦ ?_, fun hA ↦ strictAnti_lambdaEntry hA hd⟩
  have h01 : lambdaEntry A b d i j 1 < lambdaEntry A b d i j 0 := h zero_lt_one
  rw [lambdaEntry_def, lambdaEntry_def, constraintInvTol_def, mul_one, mul_zero] at h01
  exact pos_of_mul_pos_right (by linarith) (div_nonneg zero_le_one (le_of_lt hd))

private lemma dotProduct_sub_of_eq_of_ne [Fintype J] (c : J → ℝ) {j : J} {x y : J → ℝ}
    (hxy_ne : ∀ k, k ≠ j → x k = y k) :
    c ⬝ᵥ y - c ⬝ᵥ x = c j * (y j - x j) := by
  classical
  simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_eq_single j
    (fun k _ hkj ↦ by rw [hxy_ne k hkj, sub_self, mul_zero])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))

/-- If $d_0 > 0$ and $c_j > 0$, increasing the $j$-th coordinate while holding all other
coordinates fixed strictly decreases $\lambda_0$. -/
theorem lambda0_lt_of_coord_lt_of_pos [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {j : J} {x y : J → ℝ}
    (hd₀ : 0 < d₀) (hc : 0 < c j) (hxy_ne : ∀ k, k ≠ j → x k = y k) (hxy : x j < y j) :
    lambda0 A b c v d₀ y < lambda0 A b c v d₀ x := by
  have hdiff : lambda0 A b c v d₀ x - lambda0 A b c v d₀ y =
      (1 / d₀) * (c j * (y j - x j)) := by
    rw [lambda0_def, lambda0_def, invTol_def, ← dotProduct_sub_of_eq_of_ne c hxy_ne]
    ring
  have hpos : 0 < (1 / d₀) * (c j * (y j - x j)) :=
    mul_pos (div_pos one_pos hd₀) (mul_pos hc (sub_pos.mpr hxy))
  linarith

/-- If $d_0 > 0$ and $c_j < 0$, increasing the $j$-th coordinate while holding all other
coordinates fixed strictly increases $\lambda_0$. -/
theorem lambda0_lt_of_coord_lt_of_neg [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {j : J} {x y : J → ℝ}
    (hd₀ : 0 < d₀) (hc : c j < 0) (hxy_ne : ∀ k, k ≠ j → x k = y k) (hxy : x j < y j) :
    lambda0 A b c v d₀ x < lambda0 A b c v d₀ y := by
  have hdiff : lambda0 A b c v d₀ y - lambda0 A b c v d₀ x =
      -(1 / d₀) * (c j * (y j - x j)) := by
    rw [lambda0_def, lambda0_def, invTol_def, ← dotProduct_sub_of_eq_of_ne c hxy_ne]
    ring
  have hpos : 0 < -(1 / d₀) * (c j * (y j - x j)) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos one_pos hd₀))
      (mul_neg_of_neg_of_pos hc (sub_pos.mpr hxy))
  linarith

/-- Coordinate-slice form of strict decrease of $\lambda_0$ when $d_0 > 0$ and $c_j > 0$. -/
theorem strictAnti_lambda0_update_of_pos [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {j : J}
    (hd₀ : 0 < d₀) (hc : 0 < c j) (x : J → ℝ) :
    StrictAnti (fun t ↦ lambda0 A b c v d₀ (Function.update x j t)) := fun _ _ ht ↦
  lambda0_lt_of_coord_lt_of_pos hd₀ hc (fun _ hkj ↦ by simp [Function.update_of_ne hkj])
    (by simpa using ht)

/-- Coordinate-slice form of strict increase of $\lambda_0$ when $d_0 > 0$ and $c_j < 0$. -/
theorem strictMono_lambda0_update_of_neg [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {j : J}
    (hd₀ : 0 < d₀) (hc : c j < 0) (x : J → ℝ) :
    StrictMono (fun t ↦ lambda0 A b c v d₀ (Function.update x j t)) := fun _ _ ht ↦
  lambda0_lt_of_coord_lt_of_neg hd₀ hc (fun _ hkj ↦ by simp [Function.update_of_ne hkj])
    (by simpa using ht)

/-! ### Core Optimality Engine and Active Balance -/

private lemma mem_unitCube_iff {K : Type*} {x : K → ℝ} :
    x ∈ Set.Icc (0 : K → ℝ) 1 ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, ← forall_and]

private lemma update_mem_unitCube [DecidableEq J] {x : J → ℝ} {j : J} {t : ℝ}
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Function.update x j t ∈ Set.Icc (0 : J → ℝ) 1 := by
  rw [mem_unitCube_iff] at hx ⊢
  intro k
  by_cases hkj : k = j
  · subst hkj; simp [ht0, ht1]
  · simpa [Function.update_of_ne hkj] using hx k

private lemma one_le_lambdaRow_iff [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} {x : J → ℝ} (hd : 0 < d i) :
    1 ≤ lambdaRow A b d i x ↔ maxProdRow A x i ≤ b i := by
  rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
  have hlin : 1 + b i / d i - 1 / d i * maxProdRow A x i =
      1 + (b i - maxProdRow A x i) / d i := by ring
  rw [hlin]
  constructor
  · intro h
    have hnum : 0 ≤ (b i - maxProdRow A x i) / d i * d i := mul_nonneg (by linarith) (le_of_lt hd)
    rw [div_mul_cancel₀ _ (ne_of_gt hd)] at hnum
    linarith
  · intro h
    linarith [div_nonneg (sub_nonneg.mpr h) (le_of_lt hd)]

private lemma bigLambda_lt_one_aux [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) :
    bigLambda A b d c v d₀ x < 1 := by
  by_contra hge
  rcases le_bigLambda_iff.mp (not_lt.mp hge) with ⟨h0, hrows⟩
  have hfeas : x ∈ crispFeasibleSet A b :=
    mem_crispFeasibleSet_iff.mpr ⟨hx, fun i ↦ (one_le_lambdaRow_iff (hd i)).mp (hrows i)⟩
  have hopt : c ⬝ᵥ crispOptSol A b c ≤ c ⬝ᵥ x :=
    isMinOn_iff.mp (crispOptSol_isMinOn hA hb c).2 x hfeas
  rw [lambda0_def, objBound_def, bestTargetObj_def, invTol_def] at h0
  have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀
  have hrew : 1 + (c ⬝ᵥ crispOptSol A b c - v * d₀) / d₀ - 1 / d₀ * (c ⬝ᵥ x) =
      1 - v - (c ⬝ᵥ x - c ⬝ᵥ crispOptSol A b c) / d₀ := by field_simp [hd₀_ne]; ring
  rw [hrew] at h0
  linarith [div_nonneg (sub_nonneg.mpr hopt) (le_of_lt hd₀)]

private lemma affineComb_mem_Icc {x y : J → ℝ} {t : ℝ}
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) (hy : y ∈ Set.Icc (0 : J → ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (fun j ↦ (1 - t) * x j + t * y j) ∈ Set.Icc (0 : J → ℝ) 1 := by
  rw [mem_unitCube_iff] at hx hy ⊢
  rcases ht with ⟨ht0, ht1⟩
  refine fun j ↦ ⟨add_nonneg (mul_nonneg (by linarith) (hx j).1)
    (mul_nonneg (le_of_lt ht0) (hy j).1), ?_⟩
  calc
    (1 - t) * x j + t * y j ≤ (1 - t) * 1 + t * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hx j).2 (by linarith))
        (mul_le_mul_of_nonneg_left (hy j).2 (le_of_lt ht0))
    _ = 1 := by ring

private lemma lambda0_affineComb [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x y : J → ℝ) (t : ℝ) :
    lambda0 A b c v d₀ (fun j ↦ (1 - t) * x j + t * y j) =
      (1 - t) * lambda0 A b c v d₀ x + t * lambda0 A b c v d₀ y := by
  have hdot : c ⬝ᵥ (fun j ↦ (1 - t) * x j + t * y j) = (1 - t) * (c ⬝ᵥ x) + t * (c ⬝ᵥ y) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [lambda0_def, lambda0_def, lambda0_def, hdot]
  ring

private lemma lambdaRow_affineComb_ge [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b : I → ℝ) {d : I → ℝ} {i : I} (hd : 0 < d i)
    (x y : J → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) * lambdaRow A b d i x + t * lambdaRow A b d i y ≤
      lambdaRow A b d i (fun j ↦ (1 - t) * x j + t * y j) := by
  rcases ht with ⟨ht0, ht1⟩
  have hmax : maxProdRow A (fun j ↦ (1 - t) * x j + t * y j) i ≤
      (1 - t) * maxProdRow A x i + t * maxProdRow A y i := by
    rw [maxProdRow_le_iff]
    intro j
    have hexp : A i j * ((1 - t) * x j + t * y j) =
        (1 - t) * (A i j * x j) + t * (A i j * y j) := by ring
    rw [hexp]
    exact add_le_add (mul_le_mul_of_nonneg_left (entry_mul_le_maxProdRow A x i j) (by linarith))
      (mul_le_mul_of_nonneg_left (entry_mul_le_maxProdRow A y i j) (le_of_lt ht0))
  rw [lambdaRow_def, lambdaRow_def, lambdaRow_def, constraintInvTol_def]
  linarith [mul_le_mul_of_nonneg_left hmax (div_nonneg zero_le_one (le_of_lt hd))]

/-- At any global maximizer $x_{\mathrm{opt}} \in [0, 1]^J$ of $\Lambda$, no point
$x' \in [0, 1]^J$ can simultaneously satisfy $\lambda_0(x') > \Lambda(x_{\mathrm{opt}})$ and
$\lambda_i(x') \ge \Lambda(x_{\mathrm{opt}})$ for all $i \in I$. -/
theorem not_exists_strict_lambda0_improvement [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {xOpt : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hxOpt : xOpt ∈ Set.Icc (0 : J → ℝ) 1)
    (hMax : IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xOpt) :
    ¬ ∃ x' ∈ Set.Icc (0 : J → ℝ) 1,
      bigLambda A b d c v d₀ xOpt < lambda0 A b c v d₀ x' ∧
        ∀ i, bigLambda A b d c v d₀ xOpt ≤ lambdaRow A b d i x' := by
  rintro ⟨x', hx', h0_gt, hrows_ge⟩
  let L := bigLambda A b d c v d₀ xOpt
  have hL_lt1 : L < 1 := bigLambda_lt_one_aux hA hb hd hv hd₀ hxOpt
  let xStar := crispOptSol A b c
  have hxStar_feas : xStar ∈ crispFeasibleSet A b := crispOptSol_mem_crispFeasibleSet hA hb c
  have hxStar_rows : ∀ i, 1 ≤ lambdaRow A b d i xStar := fun i ↦
    (one_le_lambdaRow_iff (hd i)).mpr ((mem_crispFeasibleSet_iff.mp hxStar_feas).2 i)
  let δ := lambda0 A b c v d₀ x' - L
  have hδ_pos : 0 < δ := sub_pos.mpr h0_gt
  let M := |lambda0 A b c v d₀ x' - lambda0 A b c v d₀ xStar| + 1
  have hM_pos : 0 < M := by positivity
  let t := min (1 / 2 : ℝ) (δ / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (mul_pos two_pos hM_pos))
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  let xt : J → ℝ := fun j ↦ (1 - t) * x' j + t * xStar j
  let ε := min (δ / 2) (t * (1 - L))
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (mul_pos ht_pos (sub_pos.mpr hL_lt1))
  have hLe_xt : L + ε ≤ bigLambda A b d c v d₀ xt := by
    rw [le_bigLambda_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [lambda0_affineComb]
      have hdiff_le : lambda0 A b c v d₀ x' - lambda0 A b c v d₀ xStar ≤ M :=
        le_trans (le_abs_self _) (by linarith)
      have htmul_le : t * (lambda0 A b c v d₀ x' - lambda0 A b c v d₀ xStar) ≤ δ / 2 :=
        le_trans (mul_le_mul_of_nonneg_left hdiff_le (le_of_lt ht_pos))
          (le_of_le_of_eq (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hM_pos))
            (by field_simp [ne_of_gt hM_pos]))
      have hε_le : ε ≤ δ / 2 := min_le_left _ _
      have hid : (1 - t) * lambda0 A b c v d₀ x' + t * lambda0 A b c v d₀ xStar =
          L + δ - t * (lambda0 A b c v d₀ x' - lambda0 A b c v d₀ xStar) := by dsimp [δ]; ring
      linarith
    · have hcomb := lambdaRow_affineComb_ge A b (hd i) x' xStar ht_mem
      have h1 := mul_le_mul_of_nonneg_left (hrows_ge i) (sub_nonneg.mpr (le_of_lt ht_mem.2))
      have h2 := mul_le_mul_of_nonneg_left (hxStar_rows i) (le_of_lt ht_pos)
      have hε_le : ε ≤ t * (1 - L) := min_le_right _ _
      linarith
  linarith [isMaxOn_iff.mp hMax xt
    (affineComb_mem_Icc hx' (mem_crispFeasibleSet_iff.mp hxStar_feas).1 ht_mem)]

/-! ### Second Simplification: Eliminating Nonnegative-Cost Columns -/

/-- Every global maximizer $x_{\mathrm{opt}} \in [0, 1]^J$ of $\Lambda$ vanishes on every
coordinate $j \in J$ with strictly positive cost $c_j > 0$. -/
theorem eq_zero_of_isMaxOn_bigLambda_of_pos [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {xOpt : J → ℝ} {j : J}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hxOpt : xOpt ∈ Set.Icc (0 : J → ℝ) 1)
    (hMax : IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xOpt)
    (hc : 0 < c j) :
    xOpt j = 0 := by
  classical
  have hxj_nonneg : 0 ≤ xOpt j := (mem_unitCube_iff.mp hxOpt j).1
  by_contra hne
  have hxj_pos : 0 < xOpt j := lt_of_le_of_ne hxj_nonneg (Ne.symm hne)
  let x' : J → ℝ := Function.update xOpt j 0
  have hx'_le : x' ≤ xOpt := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simpa [x'] using hxj_nonneg
    · simp [x', Function.update_of_ne hkj]
  have h0_lt : bigLambda A b d c v d₀ xOpt < lambda0 A b c v d₀ x' :=
    lt_of_le_of_lt (bigLambda_le_lambda0 A b d c v d₀ xOpt)
      (lambda0_lt_of_coord_lt_of_pos hd₀ hc
        (fun k hkj ↦ by simp [x', Function.update_of_ne hkj]) (by simpa [x'] using hxj_pos))
  have hrows_ge : ∀ i, bigLambda A b d c v d₀ xOpt ≤ lambdaRow A b d i x' := fun i ↦
    le_trans (bigLambda_le_lambdaRow A b d c v d₀ xOpt i)
      (antitone_lambdaRow (hA.nonneg i) (hd i) hx'_le)
  exact not_exists_strict_lambda0_improvement hA hb hd hv hd₀ hxOpt hMax
    ⟨x', update_mem_unitCube hxOpt le_rfl zero_le_one, h0_lt, hrows_ge⟩

/-- Projecting a vector $x \in [0, 1]^J$ onto the negative-cost coordinates $J'$ preserves
membership in $[0, 1]^J$. -/
theorem projectNegCost_mem_Icc {c : J → ℝ} {x : J → ℝ} (hx : x ∈ Set.Icc (0 : J → ℝ) 1) :
    projectNegCost c x ∈ Set.Icc (0 : J → ℝ) 1 := by
  rw [mem_unitCube_iff] at hx ⊢
  intro j
  by_cases hc : c j < 0
  · simpa [projectNegCost_of_neg hc] using hx j
  · simp [projectNegCost_of_nonneg (not_lt.mp hc)]

/-- Zeroing out all nonnegative-cost coordinates weakly increases $\Lambda(x)$ over $[0, 1]^J$. -/
theorem bigLambda_le_projectNegCost [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hd : ∀ i, 0 < d i) (hd₀ : 0 < d₀)
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) :
    bigLambda A b d c v d₀ x ≤ bigLambda A b d c v d₀ (projectNegCost c x) := by
  rw [le_bigLambda_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hdot : c ⬝ᵥ projectNegCost c x ≤ c ⬝ᵥ x := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hc : c j < 0
      · rw [projectNegCost_of_neg hc]
      · have hc0 : 0 ≤ c j := not_lt.mp hc
        rw [projectNegCost_of_nonneg hc0, mul_zero]
        exact mul_nonneg hc0 (mem_unitCube_iff.mp hx j).1
    have h0 := bigLambda_le_lambda0 A b d c v d₀ x
    rw [lambda0_def, invTol_def] at h0 ⊢
    linarith [mul_le_mul_of_nonneg_left hdot (div_nonneg zero_le_one (le_of_lt hd₀))]
  · have hproj_le : projectNegCost c x ≤ x := fun j ↦ by
      by_cases hc : c j < 0
      · rw [projectNegCost_of_neg hc]
      · rw [projectNegCost_of_nonneg (not_lt.mp hc)]; exact (mem_unitCube_iff.mp hx j).1
    exact le_trans (bigLambda_le_lambdaRow A b d c v d₀ x i)
      (antitone_lambdaRow (hA.nonneg i) (hd i) hproj_le)

/-- Projecting a global maximizer $x_{\mathrm{opt}} \in [0, 1]^J$ of $\Lambda$ onto the
negative-cost coordinates yields a global maximizer of $\Lambda$ over $[0, 1]^J$. -/
theorem isMaxOn_projectNegCost_of_isMaxOn [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {xOpt : J → ℝ}
    (hA : IsFuzzyMatrix A) (hd : ∀ i, 0 < d i) (hd₀ : 0 < d₀)
    (hxOpt : xOpt ∈ Set.Icc (0 : J → ℝ) 1)
    (hMax : IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xOpt) :
    IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) (projectNegCost c xOpt) :=
  isMaxOn_iff.mpr fun x hx ↦
    le_trans (isMaxOn_iff.mp hMax x hx) (bigLambda_le_projectNegCost hA hd hd₀ hxOpt)

private lemma maxSol_submatrix_negCost [Fintype I] (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    (k : {j : J // c j < 0}) :
    maxSol (A.submatrix id Subtype.val) b k = maxSol A b k.1 := by
  apply le_antisymm <;>
    exact le_maxSol_iff.mpr ⟨maxSol_le_one _ _ _, fun i hi ↦
      maxSol_le_div_of_mem_dominatingRows (by simpa [mem_dominatingRows_iff] using hi)⟩

private lemma dotProduct_eq_negCost [Fintype J] (c : J → ℝ) (f : J → ℝ)
    (hf : ∀ j, 0 ≤ c j → f j = 0) :
    c ⬝ᵥ f = (fun k : {j : J // c j < 0} ↦ c k.1) ⬝ᵥ (fun k : {j : J // c j < 0} ↦ f k.1) := by
  classical
  simp only [dotProduct]
  have hsub : ∑ k : {j : J // c j < 0}, c k.1 * f k.1 =
      ∑ j ∈ Finset.univ.filter (fun j : J ↦ c j < 0), c j * f j :=
    (Finset.sum_subtype (p := fun j : J ↦ c j < 0)
      (Finset.univ.filter (fun j : J ↦ c j < 0)) (fun j ↦ by simp) (fun j ↦ c j * f j)).symm
  rw [hsub]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
    rw [hf j (not_lt.mp (by simpa using hj)), mul_zero]).symm

/-- Restricting the crisp linear optimization problem to the negative-cost column subtype
$\{j : J // c_j < 0\}$ leaves the optimal crisp objective value $c^\top x^*$ unchanged. -/
theorem crispOptVal_submatrix [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) :
    c ⬝ᵥ crispOptSol A b c =
      (fun j : {j : J // c j < 0} ↦ c j.1) ⬝ᵥ
        crispOptSol (A.submatrix id Subtype.val) b (fun j : {j : J // c j < 0} ↦ c j.1) := by
  rw [dotProduct_eq_negCost c (crispOptSol A b c) (fun _ h ↦ crispOptSol_of_nonneg h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  have hk1 : crispOptSol (A.submatrix id Subtype.val) b
      (fun j : {j : J // c j < 0} ↦ c j.1) k = maxSol (A.submatrix id Subtype.val) b k :=
    crispOptSol_of_neg k.2
  rw [hk1, crispOptSol_of_neg k.2, maxSol_submatrix_negCost]

/-- Evaluating $\Lambda$ on the zero-extension of $y \in [0, 1]^{J'}$ coincides with evaluating
$\Lambda$ on the negative-cost column submatrix of $A$. -/
theorem bigLambda_extendFromNegCost [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} [Nonempty {j : J // c j < 0}]
    {v d₀ : ℝ} {y : {j : J // c j < 0} → ℝ}
    (hA : IsFuzzyMatrix A) (hy : 0 ≤ y) :
    bigLambda A b d c v d₀ (extendFromNegCost c y) =
      bigLambda (A.submatrix id Subtype.val) b d (fun j : {j : J // c j < 0} ↦ c j.1) v d₀ y := by
  let A' : Matrix I {j : J // c j < 0} ℝ := A.submatrix id Subtype.val
  let c' : {j : J // c j < 0} → ℝ := fun j ↦ c j.1
  have hA' : IsFuzzyMatrix A' := isFuzzyMatrix_iff.mpr fun i k ↦ isFuzzyMatrix_iff.mp hA i k.1
  have hdot : c ⬝ᵥ extendFromNegCost c y = c' ⬝ᵥ y := by
    rw [dotProduct_eq_negCost c (extendFromNegCost c y) (fun _ h ↦ extendFromNegCost_of_nonneg y h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c']; rw [extendFromNegCost_of_neg y k.2]
  have hl0 : lambda0 A b c v d₀ (extendFromNegCost c y) = lambda0 A' b c' v d₀ y := by
    rw [lambda0_def, lambda0_def, objBound_def, objBound_def,
      bestTargetObj_def, bestTargetObj_def, crispOptVal_submatrix, hdot]
  have hrows : ∀ i, lambdaRow A b d i (extendFromNegCost c y) = lambdaRow A' b d i y := by
    intro i
    rw [lambdaRow_def, lambdaRow_def]
    congr 2
    apply le_antisymm
    · rw [maxProdRow_le_iff]
      intro j
      by_cases hc : c j < 0
      · rw [extendFromNegCost_of_neg y hc]; exact entry_mul_le_maxProdRow A' y i ⟨j, hc⟩
      · rw [extendFromNegCost_of_nonneg y (not_lt.mp hc), mul_zero]
        exact maxProdRow_nonneg hA' hy i
    · rw [maxProdRow_le_iff]
      intro k
      have heq : A' i k * y k = A i k.1 * extendFromNegCost c y k.1 := by
        simp [A', extendFromNegCost_of_neg y k.2]
      rw [heq]; exact entry_mul_le_maxProdRow A (extendFromNegCost c y) i k.1
  rw [bigLambda_def, bigLambda_def, hl0]
  simp_rw [hrows]
  rfl

private lemma extendFromNegCost_mem_Icc {c : J → ℝ} {y : {j : J // c j < 0} → ℝ}
    (hy : y ∈ Set.Icc (0 : {j : J // c j < 0} → ℝ) 1) :
    extendFromNegCost c y ∈ Set.Icc (0 : J → ℝ) 1 := by
  rw [mem_unitCube_iff] at hy ⊢
  intro j
  by_cases hc : c j < 0
  · rw [extendFromNegCost_of_neg y hc]; exact hy ⟨j, hc⟩
  · rw [extendFromNegCost_of_nonneg y (not_lt.mp hc)]; exact ⟨le_rfl, zero_le_one⟩

/-- Second simplification theorem (Corollary 2): a vector $y \in [0, 1]^{J'}$ maximizes $\Lambda$ on
the negative-cost column submatrix of $A$ if and only if its zero-extension maximizes $\Lambda$
over $[0, 1]^J$. -/
theorem isMaxOn_submatrix_iff_extendFromNegCost [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} [Nonempty {j : J // c j < 0}]
    {v d₀ : ℝ} {y : {j : J // c j < 0} → ℝ}
    (hA : IsFuzzyMatrix A) (hd : ∀ i, 0 < d i) (hd₀ : 0 < d₀)
    (hy : y ∈ Set.Icc (0 : {j : J // c j < 0} → ℝ) 1) :
    IsMaxOn (bigLambda (A.submatrix id Subtype.val) b d
        (fun j : {j : J // c j < 0} ↦ c j.1) v d₀) (Set.Icc 0 1) y ↔
      IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) (extendFromNegCost c y) := by
  let A' : Matrix I {j : J // c j < 0} ℝ := A.submatrix id Subtype.val
  let c' : {j : J // c j < 0} → ℝ := fun j ↦ c j.1
  constructor
  · intro hMaxSub
    rw [isMaxOn_iff] at hMaxSub ⊢
    intro x hx
    let y' : {j : J // c j < 0} → ℝ := fun k ↦ x k.1
    have hy' : y' ∈ Set.Icc (0 : {j : J // c j < 0} → ℝ) 1 :=
      mem_unitCube_iff.mpr fun k ↦ mem_unitCube_iff.mp hx k.1
    have hext_eq : extendFromNegCost c y' = projectNegCost c x := by
      ext j
      by_cases hc : c j < 0
      · simp [y', extendFromNegCost_of_neg, projectNegCost_of_neg, hc]
      · simp [extendFromNegCost_of_nonneg, projectNegCost_of_nonneg, not_lt.mp hc]
    calc
      bigLambda A b d c v d₀ x ≤ bigLambda A b d c v d₀ (projectNegCost c x) :=
        bigLambda_le_projectNegCost hA hd hd₀ hx
      _ = bigLambda A' b d c' v d₀ y' := by rw [← hext_eq, bigLambda_extendFromNegCost hA hy'.1]
      _ ≤ bigLambda A' b d c' v d₀ y := hMaxSub y' hy'
      _ = bigLambda A b d c v d₀ (extendFromNegCost c y) :=
        (bigLambda_extendFromNegCost hA hy.1).symm
  · intro hMaxFull
    rw [isMaxOn_iff] at hMaxFull ⊢
    intro y' hy'
    calc
      bigLambda A' b d c' v d₀ y' = bigLambda A b d c v d₀ (extendFromNegCost c y') :=
        (bigLambda_extendFromNegCost hA hy'.1).symm
      _ ≤ bigLambda A b d c v d₀ (extendFromNegCost c y) :=
        hMaxFull (extendFromNegCost c y') (extendFromNegCost_mem_Icc hy')
      _ = bigLambda A' b d c' v d₀ y := bigLambda_extendFromNegCost hA hy.1

/-! ### Entrywise Decomposition and Active Negative-Cost Reduction -/

/-- Entrywise representation of the auxiliary row function (Lemma 1): whenever $d_i \ge 0$,
$\lambda_i(x) = \min_{j \in J} \lambda_{ij}(x_j)$ for every $x \in \mathbb{R}^J$. -/
theorem lambdaRow_eq_inf'_lambdaEntry [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} (hd : 0 ≤ d i) (x : J → ℝ) :
    lambdaRow A b d i x =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ lambdaEntry A b d i j (x j)) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro j _
    rw [lambdaRow_def, lambdaEntry_def, constraintInvTol_def]
    linarith [mul_le_mul_of_nonneg_left (entry_mul_le_maxProdRow A x i j)
      (div_nonneg zero_le_one hd)]
  · obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ A i j * x j)
    have hinf_le := Finset.inf'_le (fun j ↦ lambdaEntry A b d i j (x j)) (Finset.mem_univ j₀)
    have hrow_eq : lambdaRow A b d i x = lambdaEntry A b d i j₀ (x j₀) := by
      rw [lambdaRow_def, lambdaEntry_def, maxProdRow_def, hj₀]; ring
    linarith

/-- Whenever $a_{ij} \ge 0$, $d_i > 0$, $a_{ij} \le b_i$, and $t \le 1$, the coordinatewise
auxiliary function satisfies $\lambda_{ij}(t) \ge 1$ (Lemma 2). -/
theorem one_le_lambdaEntry_of_le {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} {j : J} {t : ℝ}
    (hA : 0 ≤ A i j) (hd : 0 < d i) (hab : A i j ≤ b i) (ht : t ≤ 1) :
    1 ≤ lambdaEntry A b d i j t := by
  rw [lambdaEntry_def, constraintBound_def, constraintInvTol_def]
  have hprod : A i j * t ≤ b i := le_trans (mul_le_mul_of_nonneg_left ht hA) (by simpa using hab)
  have hdiv : 0 ≤ (b i - A i j * t) / d i := div_nonneg (sub_nonneg.mpr hprod) (le_of_lt hd)
  have hlin : 1 + b i / d i - 1 / d i * A i j * t = 1 + (b i - A i j * t) / d i := by ring
  linarith

/-- For any vector $x \in [0, 1]^J$ supported on $J'$, every column $j \notin J'_i$ satisfies
$\lambda_{ij}(x_j) \ge 1$. -/
theorem one_le_lambdaEntry_of_notMem_activeNegCols {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {i : I} {j : J} {x : J → ℝ}
    (hA : 0 ≤ A i j) (hb : 0 ≤ b i) (hd : 0 < d i) (hx : x j ≤ 1)
    (hsupp : ∀ k ∉ negCostCols c, x k = 0)
    (hj : j ∉ activeNegCols A b c i) :
    1 ≤ lambdaEntry A b d i j (x j) := by
  by_cases hc : c j < 0
  · exact one_le_lambdaEntry_of_le hA hd
      (not_lt.mp fun hgt ↦ hj (mem_activeNegCols_iff.mpr ⟨hc, hgt⟩)) hx
  · rw [hsupp j (by simpa [mem_negCostCols_iff] using hc),
      lambdaEntry_def, constraintBound_def, mul_zero, sub_zero]
    linarith [div_nonneg hb (le_of_lt hd)]

/-- Whenever $x \in [0, 1]^J$ is supported on $J'$ and $\lambda_i(x) < 1$, the active
negative-cost index set $J'_i$ of row $i$ is nonempty. -/
theorem activeNegCols_nonempty_of_lambdaRow_lt_one [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {i : I} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : 0 < d i)
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) (hsupp : ∀ j ∉ negCostCols c, x j = 0)
    (hlt : lambdaRow A b d i x < 1) :
    (activeNegCols A b c i).Nonempty := by
  rw [lambdaRow_eq_inf'_lambdaEntry (le_of_lt hd) x, Finset.inf'_lt_iff] at hlt
  obtain ⟨j, _, hj_lt⟩ := hlt
  refine Set.nonempty_def.mpr ⟨j, ?_⟩
  by_contra hnot
  linarith [one_le_lambdaEntry_of_notMem_activeNegCols (hA.nonneg i j) (hb.nonneg i) hd
    (mem_unitCube_iff.mp hx j).2 hsupp hnot]

/-- Theorem 4: for $x \in [0, 1]^J$ supported on $J'$, whenever $\lambda_i(x) < 1$ (so $J'_i$ is
nonempty), $\lambda_i(x)$ reduces to $\min_{j \in J'_i} \lambda_{ij}(x_j)$. -/
theorem lambdaRow_eq_inf'_activeNegCols [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {i : I} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : 0 < d i)
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) (hsupp : ∀ j ∉ negCostCols c, x j = 0)
    (hlt : lambdaRow A b d i x < 1)
    (s : Finset J) (hs : (s : Set J) = activeNegCols A b c i) (hne : s.Nonempty) :
    lambdaRow A b d i x = s.inf' hne (fun j ↦ lambdaEntry A b d i j (x j)) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro j _
    rw [lambdaRow_eq_inf'_lambdaEntry (le_of_lt hd) x]
    exact Finset.inf'_le (fun k ↦ lambdaEntry A b d i k (x k)) (Finset.mem_univ j)
  · obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ lambdaEntry A b d i j (x j))
    have hrow_eq : lambdaRow A b d i x = lambdaEntry A b d i j₀ (x j₀) := by
      rw [lambdaRow_eq_inf'_lambdaEntry (le_of_lt hd) x, hj₀]
    have hj₀_act : j₀ ∈ activeNegCols A b c i := by
      by_contra hnot
      linarith [one_le_lambdaEntry_of_notMem_activeNegCols (hA.nonneg i j₀) (hb.nonneg i) hd
        (mem_unitCube_iff.mp hx j₀).2 hsupp hnot]
    exact le_trans (Finset.inf'_le (fun k ↦ lambdaEntry A b d i k (x k))
      (by rwa [← Finset.mem_coe, hs])) (le_of_eq hrow_eq.symm)

/-- Unconditional Problem (17) reduction: for every $x \in [0, 1]^J$ supported on $J'$, the
reduced minimax objective over active negative-cost pairs $(i, j)$ with $j \in J'_i$ coincides
identically with $\Lambda(x)$. -/
theorem reducedBigLambda_eq_bigLambda [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) (hsupp : ∀ j ∉ negCostCols c, x j = 0) :
    reducedBigLambda A b d c v d₀ x = bigLambda A b d c v d₀ x := by
  have hlt1 : bigLambda A b d c v d₀ x < 1 := bigLambda_lt_one_aux hA hb hd hv hd₀ hx
  have hrows_of : ∀ r ≤ 1, (∀ i, ∀ j ∈ activeNegCols A b c i, r ≤ lambdaEntry A b d i j (x j)) →
      ∀ i, r ≤ lambdaRow A b d i x := by
    intro r hr1 hact i
    rw [lambdaRow_eq_inf'_lambdaEntry (le_of_lt (hd i)) x, Finset.le_inf'_iff]
    intro j _
    by_cases hj : j ∈ activeNegCols A b c i
    · exact hact i j hj
    · exact le_trans hr1 (one_le_lambdaEntry_of_notMem_activeNegCols
        (hA.nonneg i j) (hb.nonneg i) (hd i) (mem_unitCube_iff.mp hx j).2 hsupp hj)
  have hred_lt1 : reducedBigLambda A b d c v d₀ x < 1 := by
    by_contra hge
    have h1 := le_reducedBigLambda_iff.mp (not_lt.mp hge)
    linarith [le_bigLambda_iff.mpr ⟨h1.1, hrows_of 1 le_rfl h1.2⟩]
  apply le_antisymm
  · rw [le_bigLambda_iff]
    have hred := le_reducedBigLambda_iff.mp (le_rfl : reducedBigLambda A b d c v d₀ x ≤ _)
    exact ⟨hred.1, hrows_of _ (le_of_lt hred_lt1) hred.2⟩
  · rw [le_reducedBigLambda_iff]
    refine ⟨bigLambda_le_lambda0 A b d c v d₀ x, fun i j _ ↦ ?_⟩
    have hrow := bigLambda_le_lambdaRow A b d c v d₀ x i
    rw [lambdaRow_eq_inf'_lambdaEntry (le_of_lt (hd i)) x] at hrow
    exact le_trans hrow (Finset.inf'_le (fun k ↦ lambdaEntry A b d i k (x k)) (Finset.mem_univ j))

/-! ### Third Simplification Rule -/

private lemma maxSol_eq_of_entry_eq_or_not_gt [Fintype I] {M₁ M₂ : Matrix I J ℝ} {b : I → ℝ}
    {j : J} (hcase : ∀ i, M₁ i j = M₂ i j ∨ (¬ b i < M₁ i j ∧ ¬ b i < M₂ i j)) :
    maxSol M₁ b j = maxSol M₂ b j := by
  have hdom : dominatingRows M₁ b j = dominatingRows M₂ b j := by
    ext i
    simp only [mem_dominatingRows_iff]
    rcases hcase i with heq | ⟨h1, h2⟩
    · rw [heq]
    · exact iff_of_false h1 h2
  have hent : ∀ i ∈ dominatingRows M₁ b j, M₁ i j = M₂ i j := fun i hi ↦
    (hcase i).resolve_right fun ⟨h1, _⟩ ↦ h1 (mem_dominatingRows_iff.mp hi)
  apply le_antisymm
  · refine le_maxSol_iff.mpr ⟨maxSol_le_one _ _ _, fun i hi ↦ ?_⟩
    have hi₁ : i ∈ dominatingRows M₁ b j := hdom.symm ▸ hi
    have h := maxSol_le_div_of_mem_dominatingRows hi₁
    rwa [hent i hi₁] at h
  · refine le_maxSol_iff.mpr ⟨maxSol_le_one _ _ _, fun i hi ↦ ?_⟩
    have h := maxSol_le_div_of_mem_dominatingRows (hdom ▸ hi)
    rwa [hent i hi]

private lemma crispOptVal_eq_of_entry_eq_or_not_gt [Fintype I] [Fintype J]
    {M₁ M₂ : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    (hcase : ∀ i j, c j < 0 → M₁ i j = M₂ i j ∨ (¬ b i < M₁ i j ∧ ¬ b i < M₂ i j)) :
    c ⬝ᵥ crispOptSol M₁ b c = c ⬝ᵥ crispOptSol M₂ b c := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hc : c j < 0
  · rw [crispOptSol_of_neg hc, crispOptSol_of_neg hc,
      maxSol_eq_of_entry_eq_or_not_gt (fun i ↦ hcase i j hc)]
  · have hge : 0 ≤ c j := not_lt.mp hc
    rw [crispOptSol_of_nonneg hge, crispOptSol_of_nonneg hge]

/-- Resetting an entry $(i_0, j_0)$ with $j_0 \notin J'_{i_0}$ to $0$ preserves the optimal crisp
objective value $c^\top x^*$. -/
theorem crispOptVal_resetCrispEntry_of_notMem_activeNegCols [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {i₀ : I} {j₀ : J}
    (hb : IsFuzzyVec b) (hj₀ : j₀ ∉ activeNegCols A b c i₀) :
    c ⬝ᵥ crispOptSol (resetCrispEntry A i₀ j₀) b c = c ⬝ᵥ crispOptSol A b c := by
  refine crispOptVal_eq_of_entry_eq_or_not_gt fun i j hc ↦ ?_
  by_cases hij : i = i₀ ∧ j = j₀
  · obtain ⟨rfl, rfl⟩ : i₀ = i ∧ j₀ = j := ⟨hij.1.symm, hij.2.symm⟩
    right; rw [resetCrispEntry_self]
    exact ⟨not_lt.mpr (hb.nonneg i₀), fun hgt ↦ hj₀ (mem_activeNegCols_iff.mpr ⟨hc, hgt⟩)⟩
  · exact Or.inl (resetCrispEntry_of_ne A hij)

/-- Applying the third simplification matrix preserves the optimal crisp objective value
$c^\top x^*$. -/
theorem crispOptVal_thirdSimplifiedMatrix [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) {b : I → ℝ} (hb : IsFuzzyVec b) (c : J → ℝ) :
    c ⬝ᵥ crispOptSol (thirdSimplifiedMatrix A b c) b c = c ⬝ᵥ crispOptSol A b c := by
  refine crispOptVal_eq_of_entry_eq_or_not_gt fun i j hc ↦ ?_
  by_cases hact : j ∈ activeNegCols A b c i
  · exact Or.inl (thirdSimplifiedMatrix_of_mem hact)
  · right; rw [thirdSimplifiedMatrix_of_notMem hact]
    exact ⟨not_lt.mpr (hb.nonneg i), fun hgt ↦ hact (mem_activeNegCols_iff.mpr ⟨hc, hgt⟩)⟩

private lemma projectNegCost_supported {c : J → ℝ} (x : J → ℝ) :
    ∀ j ∉ negCostCols c, projectNegCost c x j = 0 := fun j hj ↦
  projectNegCost_of_nonneg (not_lt.mp (by simpa [mem_negCostCols_iff] using hj))

private lemma lambda0_eq_of_crispOptVal_eq [Fintype I] [Fintype J]
    {A A' : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} (x : J → ℝ)
    (hcrisp : c ⬝ᵥ crispOptSol A' b c = c ⬝ᵥ crispOptSol A b c) :
    lambda0 A' b c v d₀ x = lambda0 A b c v d₀ x := by
  rw [lambda0_def, lambda0_def, objBound_def, objBound_def,
    bestTargetObj_def, bestTargetObj_def, hcrisp]

private lemma bigLambda_le_lambdaEntry [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ}
    {i : I} (hd : 0 < d i) (j : J) :
    bigLambda A b d c v d₀ x ≤ lambdaEntry A b d i j (x j) := by
  have hrow := bigLambda_le_lambdaRow A b d c v d₀ x i
  rw [lambdaRow_eq_inf'_lambdaEntry (le_of_lt hd) x] at hrow
  exact le_trans hrow (Finset.inf'_le (fun k ↦ lambdaEntry A b d i k (x k)) (Finset.mem_univ j))

private lemma bigLambda_le_of_entry_le [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A A' : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ}
    (hd : ∀ i, 0 < d i) (hx : x ∈ Set.Icc (0 : J → ℝ) 1)
    (hA_le : ∀ i j, A' i j ≤ A i j)
    (hcrisp : c ⬝ᵥ crispOptSol A' b c = c ⬝ᵥ crispOptSol A b c) :
    bigLambda A b d c v d₀ x ≤ bigLambda A' b d c v d₀ x := by
  rw [le_bigLambda_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [lambda0_eq_of_crispOptVal_eq x hcrisp]; exact bigLambda_le_lambda0 A b d c v d₀ x
  · have hmax_le : maxProdRow A' x i ≤ maxProdRow A x i :=
      maxProdRow_le_iff.mpr fun j ↦
        le_trans (mul_le_mul_of_nonneg_right (hA_le i j) (mem_unitCube_iff.mp hx j).1)
          (entry_mul_le_maxProdRow A x i j)
    have hrow_le : lambdaRow A b d i x ≤ lambdaRow A' b d i x := by
      rw [lambdaRow_def, lambdaRow_def, constraintInvTol_def]
      linarith [mul_le_mul_of_nonneg_left hmax_le (div_nonneg zero_le_one (le_of_lt (hd i)))]
    exact le_trans (bigLambda_le_lambdaRow A b d c v d₀ x i) hrow_le

private lemma bigLambda_eq_of_entry_eq_or_le_or_zero [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J]
    {A A' : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hA' : IsFuzzyMatrix A') (hb : IsFuzzyVec b)
    (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀) (hx : x ∈ Set.Icc (0 : J → ℝ) 1)
    (hA_le : ∀ i j, A' i j ≤ A i j)
    (hcrisp : c ⬝ᵥ crispOptSol A' b c = c ⬝ᵥ crispOptSol A b c)
    (hcase : ∀ i j, A' i j = A i j ∨ A i j ≤ b i ∨ x j = 0) :
    bigLambda A' b d c v d₀ x = bigLambda A b d c v d₀ x := by
  apply le_antisymm _ (bigLambda_le_of_entry_le hd hx hA_le hcrisp)
  rw [le_bigLambda_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← lambda0_eq_of_crispOptVal_eq x hcrisp]; exact bigLambda_le_lambda0 A' b d c v d₀ x
  · rw [lambdaRow_eq_inf'_lambdaEntry (le_of_lt (hd i)) x, Finset.le_inf'_iff]
    intro j _
    rcases hcase i j with heq | hab | hxj0
    · have hentry : lambdaEntry A' b d i j (x j) = lambdaEntry A b d i j (x j) := by
        rw [lambdaEntry_def, lambdaEntry_def, heq]
      rw [← hentry]; exact bigLambda_le_lambdaEntry (hd i) j
    · have hlt1 : bigLambda A' b d c v d₀ x < 1 := bigLambda_lt_one_aux hA' hb hd hv hd₀ hx
      have hge1 : 1 ≤ lambdaEntry A b d i j (x j) :=
        one_le_lambdaEntry_of_le (hA.nonneg i j) (hd i) hab (mem_unitCube_iff.mp hx j).2
      linarith
    · have hentry : lambdaEntry A' b d i j (x j) = lambdaEntry A b d i j (x j) := by
        rw [hxj0, lambdaEntry_def, lambdaEntry_def, mul_zero, mul_zero]
      rw [← hentry]; exact bigLambda_le_lambdaEntry (hd i) j

/-- On vectors $x \in [0, 1]^J$ supported on $J'$, resetting a single entry $(i_0, j_0)$ with
$j_0 \notin J'_{i_0}$ to $0$ leaves $\Lambda(x)$ unchanged. -/
theorem bigLambda_resetCrispEntry_eq_of_projectNegCost [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {i₀ : I} {j₀ : J} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hj₀ : j₀ ∉ activeNegCols A b c i₀)
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) (hsupp : ∀ j ∉ negCostCols c, x j = 0) :
    bigLambda (resetCrispEntry A i₀ j₀) b d c v d₀ x = bigLambda A b d c v d₀ x := by
  refine bigLambda_eq_of_entry_eq_or_le_or_zero hA (isFuzzyMatrix_resetCrispEntry hA i₀ j₀)
    hb hd hv hd₀ hx (fun i j ↦ ?_)
    (crispOptVal_resetCrispEntry_of_notMem_activeNegCols hb hj₀) (fun i j ↦ ?_)
  · by_cases hij : i = i₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ : i₀ = i ∧ j₀ = j := ⟨hij.1.symm, hij.2.symm⟩; simp [hA.nonneg i₀ j₀]
    · simp [resetCrispEntry_of_ne A hij]
  · by_cases hij : i = i₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ : i₀ = i ∧ j₀ = j := ⟨hij.1.symm, hij.2.symm⟩
      right
      by_cases hc : c j₀ < 0
      · exact Or.inl (not_lt.mp fun hgt ↦ hj₀ (mem_activeNegCols_iff.mpr ⟨hc, hgt⟩))
      · exact Or.inr (hsupp j₀ (by simpa [mem_negCostCols_iff] using hc))
    · exact Or.inl (resetCrispEntry_of_ne A hij)

/-- On vectors $x \in [0, 1]^J$ supported on $J'$, replacing $A$ with `thirdSimplifiedMatrix A b c`
leaves $\Lambda(x)$ unchanged. -/
theorem bigLambda_thirdSimplifiedMatrix_eq_of_projectNegCost [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hx : x ∈ Set.Icc (0 : J → ℝ) 1) (hsupp : ∀ j ∉ negCostCols c, x j = 0) :
    bigLambda (thirdSimplifiedMatrix A b c) b d c v d₀ x = bigLambda A b d c v d₀ x := by
  refine bigLambda_eq_of_entry_eq_or_le_or_zero hA (isFuzzyMatrix_thirdSimplifiedMatrix hA b c)
    hb hd hv hd₀ hx (fun i j ↦ ?_) (crispOptVal_thirdSimplifiedMatrix A hb c) (fun i j ↦ ?_)
  · by_cases hact : j ∈ activeNegCols A b c i
    · simp [thirdSimplifiedMatrix_of_mem hact]
    · simp [thirdSimplifiedMatrix_of_notMem hact, hA.nonneg i j]
  · by_cases hact : j ∈ activeNegCols A b c i
    · exact Or.inl (thirdSimplifiedMatrix_of_mem hact)
    · right
      by_cases hc : c j < 0
      · exact Or.inl (not_lt.mp fun hgt ↦ hact (mem_activeNegCols_iff.mpr ⟨hc, hgt⟩))
      · exact Or.inr (hsupp j (by simpa [mem_negCostCols_iff] using hc))

private lemma isMaxOn_matrix_iff_of_reduction [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A A' : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {xStar : J → ℝ}
    (hA : IsFuzzyMatrix A) (hA' : IsFuzzyMatrix A') (hb : IsFuzzyVec b)
    (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hxStar : xStar ∈ Set.Icc (0 : J → ℝ) 1)
    (hA_le : ∀ i j, A' i j ≤ A i j)
    (hcrisp : c ⬝ᵥ crispOptSol A' b c = c ⬝ᵥ crispOptSol A b c)
    (hproj : ∀ x ∈ Set.Icc (0 : J → ℝ) 1, (∀ j ∉ negCostCols c, x j = 0) →
      bigLambda A' b d c v d₀ x = bigLambda A b d c v d₀ x)
    (hrep : ∀ i j, A' i j = A i j ∨ A i j ≤ b i ∨ 0 < c j) :
    IsMaxOn (bigLambda A' b d c v d₀) (Set.Icc 0 1) xStar ↔
      IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar := by
  have heq_of : ∀ {M : Matrix I J ℝ}, IsFuzzyMatrix M →
      IsMaxOn (bigLambda M b d c v d₀) (Set.Icc 0 1) xStar →
      bigLambda A' b d c v d₀ xStar = bigLambda A b d c v d₀ xStar := fun hM hMaxM ↦
    bigLambda_eq_of_entry_eq_or_le_or_zero hA hA' hb hd hv hd₀ hxStar hA_le hcrisp fun i j ↦
      (hrep i j).imp_right fun h23 ↦ h23.imp_right fun h3 ↦
        eq_zero_of_isMaxOn_bigLambda_of_pos hM hb hd hv hd₀ hxStar hMaxM h3
  refine ⟨fun hMax' ↦ isMaxOn_iff.mpr fun x hx ↦ ?_, fun hMax ↦ isMaxOn_iff.mpr fun x hx ↦ ?_⟩
  · calc
      bigLambda A b d c v d₀ x ≤ bigLambda A' b d c v d₀ x :=
        bigLambda_le_of_entry_le hd hx hA_le hcrisp
      _ ≤ bigLambda A' b d c v d₀ xStar := isMaxOn_iff.mp hMax' x hx
      _ = bigLambda A b d c v d₀ xStar := heq_of hA' hMax'
  · calc
      bigLambda A' b d c v d₀ x ≤ bigLambda A' b d c v d₀ (projectNegCost c x) :=
        bigLambda_le_projectNegCost hA' hd hd₀ hx
      _ = bigLambda A b d c v d₀ (projectNegCost c x) :=
        hproj (projectNegCost c x) (projectNegCost_mem_Icc hx) (projectNegCost_supported x)
      _ ≤ bigLambda A b d c v d₀ xStar := isMaxOn_iff.mp hMax _ (projectNegCost_mem_Icc hx)
      _ = bigLambda A' b d c v d₀ xStar := (heq_of hA hMax).symm

/-- Corollary 3(a) (single-entry step): resetting an entry $(i_0, j_0)$ with
$j_0 \notin J'_{i_0}$ to $0$ preserves global maximizers $x^* \in [0, 1]^J$ of $\Lambda$ whenever
$a_{i_0 j_0} \le b_{i_0}$ or $c_{j_0} \ne 0$. -/
theorem isMaxOn_resetCrispEntry_iff [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {i₀ : I} {j₀ : J} {xStar : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hj₀ : j₀ ∉ activeNegCols A b c i₀)
    (hrep : A i₀ j₀ ≤ b i₀ ∨ c j₀ ≠ 0)
    (hxStar : xStar ∈ Set.Icc (0 : J → ℝ) 1) :
    IsMaxOn (bigLambda (resetCrispEntry A i₀ j₀) b d c v d₀) (Set.Icc 0 1) xStar ↔
      IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar := by
  refine isMaxOn_matrix_iff_of_reduction hA (isFuzzyMatrix_resetCrispEntry hA i₀ j₀) hb hd hv hd₀
    hxStar (fun i j ↦ ?_) (crispOptVal_resetCrispEntry_of_notMem_activeNegCols hb hj₀)
    (fun x hx hsupp ↦ bigLambda_resetCrispEntry_eq_of_projectNegCost hA hb hd hv hd₀ hj₀ hx hsupp)
    (fun i j ↦ ?_)
  · by_cases hij : i = i₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ : i₀ = i ∧ j₀ = j := ⟨hij.1.symm, hij.2.symm⟩; simp [hA.nonneg i₀ j₀]
    · simp [resetCrispEntry_of_ne A hij]
  · by_cases hij : i = i₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ : i₀ = i ∧ j₀ = j := ⟨hij.1.symm, hij.2.symm⟩
      right
      by_cases hab : A i₀ j₀ ≤ b i₀
      · exact Or.inl hab
      · right
        have hgt : b i₀ < A i₀ j₀ := not_le.mp hab
        have hge0 : 0 ≤ c j₀ := not_lt.mp fun hc ↦ hj₀ (mem_activeNegCols_iff.mpr ⟨hc, hgt⟩)
        exact lt_of_le_of_ne hge0 (Ne.symm (hrep.resolve_left hab))
    · exact Or.inl (resetCrispEntry_of_ne A hij)

/-- Corollary 3(a) (full-matrix form): replacing $A$ by `thirdSimplifiedMatrix A b c` preserves
global maximizers $x^* \in [0, 1]^J$ of $\Lambda$ whenever every inactive entry $(i, j)$ satisfies
$a_{ij} \le b_i$ or $c_j \ne 0$. -/
theorem isMaxOn_thirdSimplifiedMatrix_iff [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {xStar : J → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hrep : ∀ i j, j ∉ activeNegCols A b c i → A i j ≤ b i ∨ c j ≠ 0)
    (hxStar : xStar ∈ Set.Icc (0 : J → ℝ) 1) :
    IsMaxOn (bigLambda (thirdSimplifiedMatrix A b c) b d c v d₀) (Set.Icc 0 1) xStar ↔
      IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar := by
  refine isMaxOn_matrix_iff_of_reduction hA (isFuzzyMatrix_thirdSimplifiedMatrix hA b c)
    hb hd hv hd₀ hxStar (fun i j ↦ ?_) (crispOptVal_thirdSimplifiedMatrix A hb c)
    (fun x hx hsupp ↦
      bigLambda_thirdSimplifiedMatrix_eq_of_projectNegCost hA hb hd hv hd₀ hx hsupp)
    (fun i j ↦ ?_)
  · by_cases hact : j ∈ activeNegCols A b c i
    · simp [thirdSimplifiedMatrix_of_mem hact]
    · simp [thirdSimplifiedMatrix_of_notMem hact, hA.nonneg i j]
  · by_cases hact : j ∈ activeNegCols A b c i
    · exact Or.inl (thirdSimplifiedMatrix_of_mem hact)
    · right
      by_cases hab : A i j ≤ b i
      · exact Or.inl hab
      · right
        have hgt : b i < A i j := not_le.mp hab
        have hge0 : 0 ≤ c j := not_lt.mp fun hc ↦ hact (mem_activeNegCols_iff.mpr ⟨hc, hgt⟩)
        exact lt_of_le_of_ne hge0 (Ne.symm ((hrep i j hact).resolve_left hab))

/-- Corollary 3(b): at any global maximizer $x_{\mathrm{opt}} \in [0, 1]^J$ of $\Lambda$, every
negative-cost coordinate $j_0 \in J'$ that belongs to no active negative-cost set $J'_i$
($i \in I$) must saturate at $x_{\mathrm{opt}, j_0} = 1$. -/
theorem eq_one_of_isMaxOn_bigLambda_of_forall_notMem_activeNegCols [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {xOpt : J → ℝ} {j₀ : J}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (hv : 0 < v) (hd₀ : 0 < d₀)
    (hxOpt : xOpt ∈ Set.Icc (0 : J → ℝ) 1)
    (hMax : IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xOpt)
    (hj₀_neg : j₀ ∈ negCostCols c)
    (hj₀_inactive : ∀ i, j₀ ∉ activeNegCols A b c i) :
    xOpt j₀ = 1 := by
  classical
  have hcj₀ : c j₀ < 0 := mem_negCostCols_iff.mp hj₀_neg
  by_contra hne
  have hxj₀_lt : xOpt j₀ < 1 := lt_of_le_of_ne (mem_unitCube_iff.mp hxOpt j₀).2 hne
  have hlt1 : bigLambda A b d c v d₀ xOpt < 1 := bigLambda_lt_one_aux hA hb hd hv hd₀ hxOpt
  let x' : J → ℝ := Function.update xOpt j₀ 1
  have h0_lt : bigLambda A b d c v d₀ xOpt < lambda0 A b c v d₀ x' :=
    lt_of_le_of_lt (bigLambda_le_lambda0 A b d c v d₀ xOpt)
      (lambda0_lt_of_coord_lt_of_neg hd₀ hcj₀
        (fun k hkj ↦ by simp [x', Function.update_of_ne hkj]) (by simp [x', hxj₀_lt]))
  have hrows_ge : ∀ i, bigLambda A b d c v d₀ xOpt ≤ lambdaRow A b d i x' := by
    intro i
    rw [lambdaRow_eq_inf'_lambdaEntry (le_of_lt (hd i)) x', Finset.le_inf'_iff]
    intro j _
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      have hab : A i j ≤ b i := not_lt.mp fun hgt ↦
        hj₀_inactive i (mem_activeNegCols_iff.mpr ⟨hcj₀, hgt⟩)
      have hge1 : 1 ≤ lambdaEntry A b d i j (x' j) := by
        simpa [x'] using one_le_lambdaEntry_of_le (hA.nonneg i j) (hd i) hab le_rfl
      linarith
    · have hxj' : x' j = xOpt j := by simp [x', Function.update_of_ne hjj₀]
      rw [hxj']
      exact bigLambda_le_lambdaEntry (hd i) j
  exact not_exists_strict_lambda0_improvement hA hb hd hv hd₀ hxOpt hMax
    ⟨x', update_mem_unitCube hxOpt zero_le_one le_rfl, h0_lt, hrows_ge⟩

end SimplificationRules

end Papers.arxiv_2309_05624
