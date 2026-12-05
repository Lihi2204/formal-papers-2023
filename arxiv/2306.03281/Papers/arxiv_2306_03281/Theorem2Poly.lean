module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, Jean Lelis, Diego Marques,
   Pavel Trojovský, "On the Exceptional Set of Transcendental Entire Functions in Several
   Variables", arXiv:2306.03281 (v1), https://arxiv.org/abs/2306.03281v1, DOI:
   https://doi.org/10.1017/S0004972723001041. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multivariate Polynomial and Series Construction for Exceptional Sets (`arXiv:2306.03281v1`)

Construction under standard Lean axioms of the multivariate polynomial sequence and convergent
entire power series powering the several-variables exceptional-set theorem in
Diego Alves, Jean Lelis, Diego Marques, and Pavel Trojovský,
*On the Exceptional Set of Transcendental Entire Functions in Several Variables*
(`main.tex`, `arXiv:2306.03281v1`).

## Main declarations

- **$\ell^1$ polynomial length & evaluation bounds (`Papers.arxiv_2306_03281`)**:
  - `Papers.arxiv_2306_03281.polyLength`, `Papers.arxiv_2306_03281.polyLength_def`,
    `Papers.arxiv_2306_03281.polyLength_nonneg`, `Papers.arxiv_2306_03281.polyLength_zero`,
    `Papers.arxiv_2306_03281.polyLength_C`, `Papers.arxiv_2306_03281.polyLength_add_le`,
    `Papers.arxiv_2306_03281.polyLength_smul`,
    `Papers.arxiv_2306_03281.polyLength_monomial`,
    `Papers.arxiv_2306_03281.polyLength_mul_le`,
    `Papers.arxiv_2306_03281.norm_coeff_le_polyLength`,
    `Papers.arxiv_2306_03281.norm_eval_le_polyLength`,
    `Papers.arxiv_2306_03281.norm_eval_le_polyLength_add_one`.
- **Hyperplane avoidance polynomials (`Papers.arxiv_2306_03281`)**:
  - `Papers.arxiv_2306_03281.hyperplanePoly`, `Papers.arxiv_2306_03281.hyperplanePoly_def`,
    `Papers.arxiv_2306_03281.eval_left_hyperplanePoly`,
    `Papers.arxiv_2306_03281.eval_zero_hyperplanePoly_ne_zero`,
    `Papers.arxiv_2306_03281.eval_right_hyperplanePoly_ne_zero`,
    `Papers.arxiv_2306_03281.totalDegree_hyperplanePoly_le`.
  - `Papers.arxiv_2306_03281.avoidingPoly`, `Papers.arxiv_2306_03281.avoidingPoly_def`,
    `Papers.arxiv_2306_03281.eval_avoidingPoly_eq_zero`,
    `Papers.arxiv_2306_03281.coeff_zero_avoidingPoly_ne_zero`,
    `Papers.arxiv_2306_03281.eval_self_avoidingPoly_ne_zero`,
    `Papers.arxiv_2306_03281.totalDegree_avoidingPoly_le`.
- **Positive-exponent multi-indices & coefficient bounds (`Papers.arxiv_2306_03281`)**:
  - `Papers.arxiv_2306_03281.posExpFinset`, `Papers.arxiv_2306_03281.posExpFinset_def`,
    `Papers.arxiv_2306_03281.mem_posExpFinset_iff`, `Papers.arxiv_2306_03281.pivotExp`,
    `Papers.arxiv_2306_03281.pivotExp_apply`,
    `Papers.arxiv_2306_03281.pivotExp_mem_posExpFinset`,
    `Papers.arxiv_2306_03281.monomial_mul_support_props`,
    `Papers.arxiv_2306_03281.totalDegree_monomial_mul_le`.
  - `Papers.arxiv_2306_03281.seqBound`, `Papers.arxiv_2306_03281.seqBound_def`,
    `Papers.arxiv_2306_03281.seqBound_pos`, `Papers.arxiv_2306_03281.seqBound_antitone`,
    `Papers.arxiv_2306_03281.sum_seqBound_eq_degree_le`,
    `Papers.arxiv_2306_03281.summable_seqBound_mul_pow`.
- **Recursive stage construction & limiting series (`Papers.arxiv_2306_03281`)**:
  - `Papers.arxiv_2306_03281.StageInv`, `Papers.arxiv_2306_03281.stageInv_def`,
    `Papers.arxiv_2306_03281.stagePoly`, `Papers.arxiv_2306_03281.stagePoly_zero`,
    `Papers.arxiv_2306_03281.stageInv_stagePoly`, `Papers.arxiv_2306_03281.limitCoeff`,
    `Papers.arxiv_2306_03281.limitCoeff_def`, `Papers.arxiv_2306_03281.limitFun`,
    `Papers.arxiv_2306_03281.limitFun_def`.
  - `Papers.arxiv_2306_03281.limitCoeff_mem_K`,
    `Papers.arxiv_2306_03281.limitCoeff_ne_zero`,
    `Papers.arxiv_2306_03281.limitCoeff_eq_zero_of_exists_zero`,
    `Papers.arxiv_2306_03281.norm_limitCoeff_le_seqBound`,
    `Papers.arxiv_2306_03281.hasSum_limitFun`, `Papers.arxiv_2306_03281.limitFun_eval_eq`,
    `Papers.arxiv_2306_03281.limitFun_eq_zero_of_exists_zero`,
    `Papers.arxiv_2306_03281.limitCoeff_injective_on_pivot`,
    `Papers.arxiv_2306_03281.limitCoeff_injective`.

## Source correspondence

Corresponds to `main.tex` (lines 241–345, proof of `\label{teo2}`):
- Polynomial length $L(P)$ and evaluation bound (lines 280–281):
  `polyLength`, `norm_eval_le_polyLength`, `norm_eval_le_polyLength_add_one`.
- Hyperplanes $\pi(n, j)$ and avoidance polynomials $A_n$ (lines 289–299):
  `hyperplanePoly`, `avoidingPoly`.
- Positive-exponent monomials, majorant $s_n$, and recursive steps $f^*_{n,0}$, $f^*_{n,l}$, $f^*_n$
  (lines 270–338): `posExpFinset`, `pivotExp`, `seqBound`, `StageInv`, `stagePoly`.
- Limiting power series $f^* \in \mathbb{K}[[z_1, \ldots, z_m]]$, condition `\eqref{condition}`,
  and uncountably many distinct realizations (lines 265–286, 339–345):
  `limitCoeff`, `limitFun`, `limitCoeff_mem_K`, `limitCoeff_ne_zero`, `norm_limitCoeff_le_seqBound`,
  `hasSum_limitFun`, `limitFun_eval_eq`, `limitCoeff_injective_on_pivot`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_03281

private lemma mv_coeff_add {m : ℕ} (P Q : MvPolynomial (Fin m) ℂ) (α : Fin m →₀ ℕ) :
    (P + Q).coeff α = P.coeff α + Q.coeff α := by simp

/-! ### 1. $\ell^1$ Polynomial Length & Evaluation Bounds -/

/-- The $\ell^1$ polynomial length of `P : MvPolynomial (Fin m) ℂ`, given by the sum of the
norms of its coefficients. -/
@[expose] noncomputable def polyLength {m : ℕ} (P : MvPolynomial (Fin m) ℂ) : ℝ :=
  ∑ α ∈ P.support, ‖P.coeff α‖

/-- Definitional unfolding of `polyLength`. -/
theorem polyLength_def {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    polyLength P = ∑ α ∈ P.support, ‖P.coeff α‖ := rfl

private lemma polyLength_eq_sum_of_support_subset {m : ℕ} {P : MvPolynomial (Fin m) ℂ}
    {s : Finset (Fin m →₀ ℕ)} (hs : P.support ⊆ s) :
    polyLength P = ∑ α ∈ s, ‖P.coeff α‖ := by
  rw [polyLength]
  exact Finset.sum_subset hs fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, norm_zero]

/-- Nonnegativity of `polyLength`. -/
theorem polyLength_nonneg {m : ℕ} (P : MvPolynomial (Fin m) ℂ) : 0 ≤ polyLength P :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem polyLength_zero {m : ℕ} : polyLength (0 : MvPolynomial (Fin m) ℂ) = 0 := by
  simp [polyLength]

@[simp, grind =]
theorem polyLength_C {m : ℕ} (c : ℂ) :
    polyLength (MvPolynomial.C c : MvPolynomial (Fin m) ℂ) = ‖c‖ := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [polyLength, MvPolynomial.support_C]; simp [hc]

/-- Subadditivity of `polyLength`. -/
theorem polyLength_add_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℂ) :
    polyLength (P + Q) ≤ polyLength P + polyLength Q := by
  classical
  rw [polyLength_eq_sum_of_support_subset (MvPolynomial.support_add (p := P) (q := Q)),
    polyLength_eq_sum_of_support_subset Finset.subset_union_left,
    polyLength_eq_sum_of_support_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun α _ ↦ by rw [mv_coeff_add]; exact norm_add_le _ _

private lemma polyLength_sum_le {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℂ) :
    polyLength (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyLength (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polyLength_add_le _ _).trans (add_le_add_right ih _)

@[simp, grind =]
theorem polyLength_smul {m : ℕ} (c : ℂ) (P : MvPolynomial (Fin m) ℂ) :
    polyLength (c • P) = ‖c‖ * polyLength P := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [polyLength, MvPolynomial.support_smul_eq hc, polyLength, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, norm_mul]

@[simp, grind =]
theorem polyLength_monomial {m : ℕ} (α : Fin m →₀ ℕ) (c : ℂ) :
    polyLength (MvPolynomial.monomial α c) = ‖c‖ := by
  by_cases hc : c = 0
  · subst hc; simp
  · classical rw [polyLength, MvPolynomial.support_monomial]; simp [hc]

/-- Submultiplicativity of `polyLength`. -/
theorem polyLength_mul_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℂ) :
    polyLength (P * Q) ≤ polyLength P * polyLength Q := by
  have hPQ : P * Q = ∑ α ∈ P.support, ∑ β ∈ Q.support,
      MvPolynomial.monomial (α + β) (P.coeff α * Q.coeff β) := by
    conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  refine (polyLength_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ ↦ polyLength_sum_le _ _).trans_eq ?_
  simp only [polyLength_monomial, norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

/-- Any coefficient norm is bounded above by `polyLength`. -/
theorem norm_coeff_le_polyLength {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (α : Fin m →₀ ℕ) :
    ‖P.coeff α‖ ≤ polyLength P := by
  by_cases hα : α ∈ P.support
  · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hα
  · rw [MvPolynomial.notMem_support_iff.mp hα, norm_zero]; exact polyLength_nonneg P

/-- Evaluation norm bound in terms of `polyLength P` and `max 1 ‖z‖`. -/
theorem norm_eval_le_polyLength {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (z : Fin m → ℂ) :
    ‖P.eval z‖ ≤ polyLength P * (max 1 ‖z‖) ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq']
  refine (norm_sum_le _ _).trans ?_
  rw [polyLength, Finset.sum_mul]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hpow : ∏ i : Fin m, ‖z i ^ α i‖ ≤ ∏ i : Fin m, (max 1 ‖z‖) ^ α i :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans (le_max_right 1 ‖z‖)) _
  refine hpow.trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  have hdeg : ∑ i : Fin m, α i ≤ P.totalDegree := by
    have hsum : (α.sum fun _ e ↦ e) = ∑ i : Fin m, α i :=
      Finsupp.sum_fintype α (fun _ e ↦ e) fun _ ↦ rfl
    exact hsum ▸ MvPolynomial.le_totalDegree hα
  exact pow_le_pow_right₀ (le_max_left 1 ‖z‖) hdeg

/-- Evaluation norm bound in terms of `polyLength P` and `1 + ‖z‖`. -/
theorem norm_eval_le_polyLength_add_one {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (z : Fin m → ℂ) :
    ‖P.eval z‖ ≤ polyLength P * (1 + ‖z‖) ^ P.totalDegree := by
  refine (norm_eval_le_polyLength P z).trans (mul_le_mul_of_nonneg_left ?_ (polyLength_nonneg P))
  refine pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 ‖z‖)) ?_ _
  exact max_le (le_add_of_nonneg_right (norm_nonneg z)) (le_add_of_nonneg_left zero_le_one)

/-! ### 2. Hyperplane Avoidance Polynomials -/

/-- An affine-linear polynomial vanishing at `u` and avoiding both `0` and `v` whenever
`u ≠ 0` and `v - u ≠ 0` (returning `0` otherwise). -/
noncomputable def hyperplanePoly {m : ℕ} (u v : Fin m → ℂ) :
    MvPolynomial (Fin m) ℂ :=
  if hu : u = 0 then 0
  else if hvu : v - u = 0 then 0
  else
    let r : Fin m := Classical.choose (Function.ne_iff.mp hu)
    let s : Fin m := Classical.choose (Function.ne_iff.mp hvu)
    let L : MvPolynomial (Fin m) ℂ :=
      if v r - u r ≠ 0 then MvPolynomial.X r
      else if u s ≠ 0 then MvPolynomial.X s
      else MvPolynomial.X r + MvPolynomial.X s
    L - MvPolynomial.C (MvPolynomial.eval u L)

/-- Definitional unfolding of `hyperplanePoly`. -/
theorem hyperplanePoly_def {m : ℕ} (u v : Fin m → ℂ) :
    hyperplanePoly u v =
      if hu : u = 0 then 0
      else if hvu : v - u = 0 then 0
      else
        let r : Fin m := Classical.choose (Function.ne_iff.mp hu)
        let s : Fin m := Classical.choose (Function.ne_iff.mp hvu)
        let L : MvPolynomial (Fin m) ℂ :=
          if v r - u r ≠ 0 then MvPolynomial.X r
          else if u s ≠ 0 then MvPolynomial.X s
          else MvPolynomial.X r + MvPolynomial.X s
        L - MvPolynomial.C (MvPolynomial.eval u L) := by rw [hyperplanePoly]

/-- `hyperplanePoly u v` always vanishes at `u`. -/
theorem eval_left_hyperplanePoly {m : ℕ} (u v : Fin m → ℂ) :
    MvPolynomial.eval u (hyperplanePoly u v) = 0 := by
  rw [hyperplanePoly]; split_ifs <;> simp

/-- `hyperplanePoly u v` does not vanish at `0` when `u ≠ 0` and `v - u ≠ 0`. -/
theorem eval_zero_hyperplanePoly_ne_zero {m : ℕ} {u v : Fin m → ℂ}
    (hu : u ≠ 0) (hvu : v - u ≠ 0) : MvPolynomial.eval 0 (hyperplanePoly u v) ≠ 0 := by
  rw [hyperplanePoly]; simp only [hu, ↓reduceDIte, hvu, map_sub, MvPolynomial.eval_C]
  set r := Classical.choose (Function.ne_iff.mp hu)
  set s := Classical.choose (Function.ne_iff.mp hvu)
  have hur : u r ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hu)
  split_ifs with hvr hus
  · simp [hur]
  · simp [hus]
  · simp [not_ne_iff.mp hus, hur]

/-- `hyperplanePoly u v` does not vanish at `v` when `u ≠ 0` and `v - u ≠ 0`. -/
theorem eval_right_hyperplanePoly_ne_zero {m : ℕ} {u v : Fin m → ℂ}
    (hu : u ≠ 0) (hvu : v - u ≠ 0) : MvPolynomial.eval v (hyperplanePoly u v) ≠ 0 := by
  rw [hyperplanePoly]; simp only [hu, ↓reduceDIte, hvu, map_sub, MvPolynomial.eval_C]
  set r := Classical.choose (Function.ne_iff.mp hu)
  set s := Classical.choose (Function.ne_iff.mp hvu)
  have hvs : v s - u s ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hvu)
  split_ifs with hvr hus
  · simpa using hvr
  · simpa using hvs
  · simp only [map_add, MvPolynomial.eval_X]
    have hvr0 : v r - u r = 0 := not_ne_iff.mp hvr
    have hsub : v r + v s - (u r + u s) = (v r - u r) + (v s - u s) := by ring
    rw [hsub, hvr0, zero_add]; exact hvs

/-- The total degree of `hyperplanePoly u v` is at most `1`. -/
theorem totalDegree_hyperplanePoly_le {m : ℕ} (u v : Fin m → ℂ) :
    (hyperplanePoly u v).totalDegree ≤ 1 := by
  rw [hyperplanePoly]; split_ifs
  · simp
  · simp
  · refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
    split_ifs
    · simp [MvPolynomial.totalDegree_X]
    · simp [MvPolynomial.totalDegree_X]
    · exact (MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X])

/-- Product of affine-linear hyperplane polynomials separating `u n` and `0` from all `u j`
with `j < n`. -/
@[expose] noncomputable def avoidingPoly {m : ℕ} (u : ℕ → Fin m → ℂ) (n : ℕ) :
    MvPolynomial (Fin m) ℂ :=
  ∏ j ∈ Finset.range n, hyperplanePoly (u j) (u n)

/-- Definitional unfolding of `avoidingPoly`. -/
theorem avoidingPoly_def {m : ℕ} (u : ℕ → Fin m → ℂ) (n : ℕ) :
    avoidingPoly u n = ∏ j ∈ Finset.range n, hyperplanePoly (u j) (u n) := rfl

/-- `avoidingPoly u n` vanishes at `u j` for every `j < n`. -/
theorem eval_avoidingPoly_eq_zero {m : ℕ} (u : ℕ → Fin m → ℂ) {j n : ℕ} (hj : j < n) :
    MvPolynomial.eval (u j) (avoidingPoly u n) = 0 := by
  rw [avoidingPoly, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (eval_left_hyperplanePoly (u j) (u n))

/-- The constant coefficient of `avoidingPoly u n` is nonzero when every `u j` is nonzero and
`u` is injective. -/
theorem coeff_zero_avoidingPoly_ne_zero {m : ℕ} {u : ℕ → Fin m → ℂ}
    (hu0 : ∀ j, u j ≠ 0) (hu_inj : u.Injective) (n : ℕ) :
    (avoidingPoly u n).coeff 0 ≠ 0 := by
  have hcz : (avoidingPoly u n).coeff 0 = MvPolynomial.eval 0 (avoidingPoly u n) := by
    change MvPolynomial.constantCoeff (avoidingPoly u n) = _; rw [MvPolynomial.eval_zero]
  rw [hcz, avoidingPoly, map_prod, Finset.prod_ne_zero_iff]
  intro j hj
  exact eval_zero_hyperplanePoly_ne_zero (hu0 j)
    (sub_ne_zero.mpr (hu_inj.ne (Finset.mem_range.mp hj).ne'))

/-- `avoidingPoly u n` does not vanish at `u n` when every `u j` is nonzero and `u` is
injective. -/
theorem eval_self_avoidingPoly_ne_zero {m : ℕ} {u : ℕ → Fin m → ℂ}
    (hu0 : ∀ j, u j ≠ 0) (hu_inj : u.Injective) (n : ℕ) :
    MvPolynomial.eval (u n) (avoidingPoly u n) ≠ 0 := by
  rw [avoidingPoly, map_prod, Finset.prod_ne_zero_iff]
  intro j hj
  exact eval_right_hyperplanePoly_ne_zero (hu0 j)
    (sub_ne_zero.mpr (hu_inj.ne (Finset.mem_range.mp hj).ne'))

/-- The total degree of `avoidingPoly u n` is at most `n`. -/
theorem totalDegree_avoidingPoly_le {m : ℕ} (u : ℕ → Fin m → ℂ) (n : ℕ) :
    (avoidingPoly u n).totalDegree ≤ n := by
  rw [avoidingPoly]
  have hgen : ∀ k : ℕ, (∏ j ∈ Finset.range k, hyperplanePoly (u j) (u n)).totalDegree ≤ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (add_le_add ih (totalDegree_hyperplanePoly_le (u k) (u n)))
  exact hgen n

/-! ### 3. Positive-Exponent Multi-Indices & Coefficient Bounds -/

/-- Finite set of multi-indices `α : Fin m →₀ ℕ` with all coordinates `≥ 1` and sum `d`. -/
noncomputable def posExpFinset (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 d).image
    Finsupp.equivFunOnFinite.symm).filter (fun α ↦ ∑ i, α i = d)

/-- Definitional unfolding of `posExpFinset`. -/
theorem posExpFinset_def (m d : ℕ) :
    posExpFinset m d = ((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 d).image
      Finsupp.equivFunOnFinite.symm).filter (fun α ↦ ∑ i, α i = d) := by rw [posExpFinset]

/-- Characterization of membership in `posExpFinset m d`. -/
theorem mem_posExpFinset_iff {m d : ℕ} {α : Fin m →₀ ℕ} :
    α ∈ posExpFinset m d ↔ (∀ i, 1 ≤ α i) ∧ ∑ i, α i = d := by
  rw [posExpFinset, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, hfa⟩, hsum⟩
    refine ⟨fun i ↦ ?_, hsum⟩
    have hfi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)
    rw [← hfa, Finsupp.coe_equivFunOnFinite_symm]; exact hfi.1
  · rintro ⟨hpos, hsum⟩
    refine ⟨⟨(α : Fin m → ℕ), Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨hpos i, ?_⟩,
      Finsupp.equivFunOnFinite.symm_apply_apply α⟩, hsum⟩
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The canonical pivot multi-index `(n + 1, 1, ..., 1)` of degree `m + n`. -/
@[expose] noncomputable def pivotExp {m : ℕ} (_hm : 0 < m) (n : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ if i.1 = 0 then n + 1 else 1

@[simp]
theorem pivotExp_apply {m : ℕ} (hm : 0 < m) (n : ℕ) (i : Fin m) :
    pivotExp hm n i = if i.1 = 0 then n + 1 else 1 := rfl

/-- `pivotExp hm n` belongs to `posExpFinset m (m + n)`. -/
theorem pivotExp_mem_posExpFinset {m : ℕ} (hm : 0 < m) (n : ℕ) :
    pivotExp hm n ∈ posExpFinset m (m + n) := by
  rw [mem_posExpFinset_iff]
  refine ⟨fun i ↦ by simp only [pivotExp_apply]; split_ifs <;> omega, ?_⟩
  have hsum := (Finset.add_sum_erase Finset.univ (fun i ↦ pivotExp hm n i)
    (Finset.mem_univ (⟨0, hm⟩ : Fin m))).symm
  have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, pivotExp hm n i = m - 1 := by
    have hcongr : ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, pivotExp hm n i =
        ∑ _i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), 1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hval : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [pivotExp_apply, hval]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hsum, show pivotExp hm n ⟨0, hm⟩ = n + 1 by simp, hrest]; omega

/-- Support, degree, and degree-`d` coefficient properties of `MvPolynomial.monomial α 1 * Q`
for `α ∈ posExpFinset m d`. -/
theorem monomial_mul_support_props {m d : ℕ} {α : Fin m →₀ ℕ}
    (hα : α ∈ posExpFinset m d) (Q : MvPolynomial (Fin m) ℂ) :
    (∀ β ∈ (MvPolynomial.monomial α 1 * Q).support, ∀ i, 1 ≤ β i) ∧
    (∀ β ∈ (MvPolynomial.monomial α 1 * Q).support,
      d ≤ (∑ i, β i) ∧ (∑ i, β i) ≤ d + Q.totalDegree) ∧
    (∀ β : Fin m →₀ ℕ, ∑ i, β i = d →
      (MvPolynomial.monomial α 1 * Q).coeff β = if β = α then Q.coeff 0 else 0) := by
  obtain ⟨hα_pos, hα_sum⟩ := mem_posExpFinset_iff.mp hα
  have hprod : MvPolynomial.monomial α 1 * Q =
      ∑ γ ∈ Q.support, MvPolynomial.monomial (α + γ) (Q.coeff γ) := by
    conv_lhs => rw [Q.as_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [MvPolynomial.monomial_mul_monomial, one_mul]
  have hmem : ∀ β ∈ (MvPolynomial.monomial α 1 * Q).support, ∃ γ ∈ Q.support, α + γ = β := by
    intro β hβ; rw [MvPolynomial.mem_support_iff, hprod, MvPolynomial.coeff_sum] at hβ
    by_contra! hnone
    exact hβ (Finset.sum_eq_zero fun γ hγ ↦ by simp [MvPolynomial.coeff_monomial, hnone γ hγ])
  refine ⟨fun β hβ i ↦ ?_, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · obtain ⟨γ, _, rfl⟩ := hmem β hβ; exact le_trans (hα_pos i) (Nat.le_add_right _ _)
  · obtain ⟨γ, hγ, rfl⟩ := hmem β hβ
    have hsum_add : ∑ i : Fin m, (α + γ) i = d + ∑ i : Fin m, γ i := by
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hα_sum]
    have hγ_le : ∑ i : Fin m, γ i ≤ Q.totalDegree := by
      have hf : (γ.sum fun _ e ↦ e) = ∑ i : Fin m, γ i :=
        Finsupp.sum_fintype γ (fun _ e ↦ e) fun _ ↦ rfl
      exact hf ▸ MvPolynomial.le_totalDegree hγ
    rw [hsum_add]; exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hγ_le d⟩
  · rw [MvPolynomial.coeff_monomial_mul', one_mul]
    have hle_eq : ∀ h : α ≤ β, β = α := fun h ↦ by
      ext i
      have hsum : ∑ j, α j + ∑ j, (β - α) j = ∑ j, β j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_of_le (h j)
      have hj := Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((β - α) j)) (Finset.mem_univ i)
      have hi : α i ≤ β i := h i
      have hdiff : β i - α i = 0 := by simpa using Nat.le_zero.mp (by omega : (β - α) i ≤ 0)
      omega
    split_ifs with hle hβα hβα
    · rw [hle_eq hle, tsub_self]
    · exact absurd (hle_eq hle) hβα
    · exact absurd (hβα ▸ le_rfl) hle
    · rfl

/-- Degree bound for `MvPolynomial.monomial α 1 * Q` when `α ∈ posExpFinset m d`. -/
theorem totalDegree_monomial_mul_le {m d : ℕ} {α : Fin m →₀ ℕ}
    (hα : α ∈ posExpFinset m d) (Q : MvPolynomial (Fin m) ℂ) :
    (MvPolynomial.monomial α 1 * Q).totalDegree ≤ d + Q.totalDegree := by
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
  refine (MvPolynomial.totalDegree_monomial_le α 1).trans_eq ?_
  have hf : (α.sum fun _ ↦ id) = ∑ i : Fin m, α i :=
    Finsupp.sum_fintype α (fun _ ↦ id) fun _ ↦ rfl
  rw [hf, (mem_posExpFinset_iff.mp hα).2]

/-- Coefficient majorant `1 / ((d + 1)^m * d!)`. -/
@[expose] noncomputable def seqBound (m d : ℕ) : ℝ :=
  1 / (((d + 1 : ℝ) ^ m) * (d.factorial : ℝ))

/-- Definitional unfolding of `seqBound`. -/
theorem seqBound_def (m d : ℕ) :
    seqBound m d = 1 / (((d + 1 : ℝ) ^ m) * (d.factorial : ℝ)) := rfl

/-- Positivity of `seqBound m d`. -/
theorem seqBound_pos (m d : ℕ) : 0 < seqBound m d := by
  rw [seqBound]; have h2 : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  positivity

/-- Antitonicity of `seqBound m` in the total degree `d`. -/
theorem seqBound_antitone {m d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : seqBound m d₂ ≤ seqBound m d₁ := by
  rw [seqBound, seqBound]
  have h1 : (0 : ℝ) < ((d₁ + 1 : ℝ) ^ m) * (d₁.factorial : ℝ) := by
    have hb : (0 : ℝ) < d₁.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d₁); positivity
  refine one_div_le_one_div_of_le h1 (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1) m
  · exact_mod_cast Nat.factorial_le h

private lemma card_sum_eq_le (m d : ℕ) :
    ((Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).filter
      (fun k : Fin m → ℕ ↦ ∑ i, k i = d)).card ≤ (d + 1) ^ m :=
  (Finset.card_filter_le _ _).trans_eq (by rw [Fintype.card_piFinset_const, Finset.card_range])

/-- Total degree-`d` slice bound for `2 * seqBound m d`. -/
theorem sum_seqBound_eq_degree_le (m d : ℕ) :
    ∑ _k ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).filter
        (fun k : Fin m → ℕ ↦ ∑ i, k i = d), 2 * seqBound m d ≤
      2 / (d.factorial : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardR : (((Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).filter
      (fun k : Fin m → ℕ ↦ ∑ i, k i = d)).card : ℝ) ≤ (d + 1 : ℝ) ^ m := by
    exact_mod_cast card_sum_eq_le m d
  refine (mul_le_mul_of_nonneg_right hcardR
    (mul_nonneg zero_le_two (seqBound_pos m d).le)).trans_eq ?_
  rw [seqBound]
  have hp : (d + 1 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hp]

/-- For every `R ≥ 0`, the majorant series `∑' k, seqBound m (∑ i, k i) * R ^ (∑ i, k i)` is
summable over `k : Fin m → ℕ`. -/
theorem summable_seqBound_mul_pow (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : Fin m → ℕ ↦ seqBound m (∑ i, k i) * R ^ (∑ i, k i)) := by
  let f : (Fin m → ℕ) → ℝ := fun k ↦ seqBound m (∑ i, k i) * R ^ (∑ i, k i)
  have hf_nn : 0 ≤ f := fun k ↦ mul_nonneg (seqBound_pos m _).le (pow_nonneg hR _)
  let s : ℕ → Set (Fin m → ℕ) := fun d ↦ {k | ∑ i, k i = d}
  have hs : ∀ k : Fin m → ℕ, ∃! d : ℕ, k ∈ s d := fun k ↦ ⟨∑ i, k i, rfl, fun _ h ↦ h.symm⟩
  let S_d (d : ℕ) : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).filter (fun k ↦ ∑ i, k i = d)
  have hset (d : ℕ) : s d = (S_d d : Set (Fin m → ℕ)) := by
    ext k
    simp only [s, S_d, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun hk ↦ ⟨fun i ↦ ?_, hk⟩, fun hk ↦ hk.2⟩
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)
    omega
  rw [summable_partition hf_nn hs]
  refine ⟨fun d ↦ ?_, Summable.of_nonneg_of_le (fun d ↦ tsum_nonneg fun k ↦ hf_nn k.1)
    (fun d ↦ ?_) (Real.summable_pow_div_factorial R)⟩
  · have hfin : Finite ↑(s d) := ((S_d d).finite_toSet.subset (by rw [hset d])).to_subtype
    exact Summable.of_finite
  · rw [tsum_subtype (s d) f, hset d, ← tsum_subtype (S_d d : Set (Fin m → ℕ)) f,
      Finset.tsum_subtype' (S_d d) f]
    have hcongr : ∑ k ∈ S_d d, f k = ∑ _k ∈ S_d d, seqBound m d * R ^ d :=
      Finset.sum_congr rfl fun k hk ↦ by simp [f, (Finset.mem_filter.mp hk).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((S_d d).card : ℝ) ≤ (d + 1 : ℝ) ^ m := by exact_mod_cast card_sum_eq_le m d
    have hnn : 0 ≤ seqBound m d * R ^ d := mul_nonneg (seqBound_pos m d).le (pow_nonneg hR d)
    refine (mul_le_mul_of_nonneg_right hcard hnn).trans_eq ?_
    rw [seqBound]
    have hp : (d + 1 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hp]

/-! ### 4. Stage Construction & Uncountable Limiting Series -/

/-- Stage invariant maintained at stage `n` by the approximating polynomial `P`. -/
def StageInv {m : ℕ} (u : ℕ → Fin m → ℂ) (K : Set ℂ) (E : ℕ → Set ℂ)
    (Θ : ℕ → ℂ) (n : ℕ) (P : MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ α ∈ P.support, ∀ i, 1 ≤ α i) ∧
  (∀ α : Fin m →₀ ℕ, ∑ i, α i < m + n → (∀ i, 1 ≤ α i) →
    P.coeff α ∈ K ∧ P.coeff α ≠ 0 ∧ ‖P.coeff α‖ < seqBound m (∑ i, α i)) ∧
  (∀ α : Fin m →₀ ℕ, m + n ≤ ∑ i, α i →
    ‖P.coeff α‖ < (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * seqBound m (∑ i, α i)) ∧
  (∀ j < n, Θ j + MvPolynomial.eval (u j) P ∈ E j)

/-- Definitional unfolding of `StageInv`. -/
theorem stageInv_def {m : ℕ} (u : ℕ → Fin m → ℂ) (K : Set ℂ) (E : ℕ → Set ℂ)
    (Θ : ℕ → ℂ) (n : ℕ) (P : MvPolynomial (Fin m) ℂ) :
    StageInv u K E Θ n P ↔
      (∀ α ∈ P.support, ∀ i, 1 ≤ α i) ∧
      (∀ α : Fin m →₀ ℕ, ∑ i, α i < m + n → (∀ i, 1 ≤ α i) →
        P.coeff α ∈ K ∧ P.coeff α ≠ 0 ∧ ‖P.coeff α‖ < seqBound m (∑ i, α i)) ∧
      (∀ α : Fin m →₀ ℕ, m + n ≤ ∑ i, α i →
        ‖P.coeff α‖ < (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * seqBound m (∑ i, α i)) ∧
      (∀ j < n, Θ j + MvPolynomial.eval (u j) P ∈ E j) := Iff.rfl

private lemma stageInv_zero {m : ℕ} (u : ℕ → Fin m → ℂ) (K : Set ℂ) (E : ℕ → Set ℂ)
    (Θ : ℕ → ℂ) : StageInv u K E Θ 0 0 := by
  refine ⟨fun _ h ↦ by simp at h, fun α hlt hpos ↦ ?_, fun α _ ↦ ?_,
    fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  · exfalso
    have hle : m ≤ ∑ i : Fin m, α i :=
      (by simp : m = ∑ _i : Fin m, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hpos i)
    omega
  · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, norm_zero]
    exact mul_pos (by norm_num) (seqBound_pos m _)

private lemma u_ne_zero_of_nz {m : ℕ} (hm : 0 < m) {u : ℕ → Fin m → ℂ}
    (hu_nz : ∀ n i, u n i ≠ 0) (j : ℕ) : u j ≠ 0 :=
  fun h ↦ hu_nz j ⟨0, hm⟩ (by rw [h]; rfl)

private noncomputable def chooseInBall (S : Set ℂ) (hS : Dense S) (c : ℂ) {δ : ℝ}
    (hδ : 0 < δ) : ℂ :=
  Classical.choose (Dense.exists_mem_open hS Metric.isOpen_ball ⟨c, Metric.mem_ball_self hδ⟩)

private lemma chooseInBall_spec (S : Set ℂ) (hS : Dense S) (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    chooseInBall S hS c hδ ∈ S ∧ chooseInBall S hS c hδ ∈ Metric.ball c δ :=
  Classical.choose_spec (Dense.exists_mem_open hS Metric.isOpen_ball ⟨c, Metric.mem_ball_self hδ⟩)

private noncomputable def stageBudget (m n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (n + 2) * seqBound m (2 * n + m + 1) / 2

private lemma stageBudget_pos (m n : ℕ) : 0 < stageBudget m n := by
  rw [stageBudget]; have hsb := seqBound_pos m (2 * n + m + 1); positivity

private noncomputable def stepAPoly {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ) (n : ℕ) :
    MvPolynomial (Fin m) ℂ :=
  MvPolynomial.monomial (pivotExp hm n) 1 * avoidingPoly u n

private lemma eval_stepAPoly_ne_zero {m : ℕ} (hm : 0 < m) {u : ℕ → Fin m → ℂ}
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective) (n : ℕ) :
    MvPolynomial.eval (u n) (stepAPoly hm u n) ≠ 0 := by
  rw [stepAPoly, map_mul, MvPolynomial.eval_monomial, one_mul]
  refine mul_ne_zero ?_ (eval_self_avoidingPoly_ne_zero (u_ne_zero_of_nz hm hu_nz) hu_inj n)
  rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero (u n i)), Finset.prod_ne_zero_iff]
  exact fun i _ ↦ pow_ne_zero _ (hu_nz n i)

private noncomputable def stepA {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective) (E : ℕ → Set ℂ)
    (hE : ∀ n, Dense (E n)) (Θ : ℕ → ℂ) (n : ℕ) (P : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  let M₀ := stepAPoly hm u n
  let r₀ := stageBudget m n / (polyLength M₀ + 1)
  let w₀ := Θ n + MvPolynomial.eval (u n) P
  let c₀ := MvPolynomial.eval (u n) M₀
  have hc₀ : 0 < ‖c₀‖ := norm_pos_iff.mpr (eval_stepAPoly_ne_zero hm hu_nz hu_inj n)
  have hr₀ : 0 < r₀ := div_pos (stageBudget_pos m n) (by linarith [polyLength_nonneg M₀])
  P + ((chooseInBall (E n) (hE n) w₀ (mul_pos hr₀ hc₀) - w₀) / c₀) • M₀

private lemma stepA_props {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective) (E : ℕ → Set ℂ)
    (hE : ∀ n, Dense (E n)) (Θ : ℕ → ℂ) (n : ℕ) (P : MvPolynomial (Fin m) ℂ)
    (hPsup : ∀ α ∈ P.support, ∀ i, 1 ≤ α i) :
    let P₁ := stepA hm u hu_nz hu_inj E hE Θ n P
    (∀ α ∈ P₁.support, ∀ i, 1 ≤ α i) ∧
    (∀ α : Fin m →₀ ℕ, ∑ i, α i < m + n → P₁.coeff α = P.coeff α) ∧
    (∀ α : Fin m →₀ ℕ, 2 * n + m + 1 < ∑ i, α i → P₁.coeff α = P.coeff α) ∧
    (∀ α : Fin m →₀ ℕ, ‖P₁.coeff α - P.coeff α‖ < stageBudget m n) ∧
    (∀ j < n, MvPolynomial.eval (u j) P₁ = MvPolynomial.eval (u j) P) ∧
    (Θ n + MvPolynomial.eval (u n) P₁ ∈ E n) := by
  classical
  dsimp only [stepA]
  set M₀ := stepAPoly hm u n; set r₀ := stageBudget m n / (polyLength M₀ + 1)
  set w₀ := Θ n + MvPolynomial.eval (u n) P; set c₀ := MvPolynomial.eval (u n) M₀
  have hc₀_ne : c₀ ≠ 0 := eval_stepAPoly_ne_zero hm hu_nz hu_inj n
  have hc₀ : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
  have hr₀ : 0 < r₀ := div_pos (stageBudget_pos m n) (by linarith [polyLength_nonneg M₀])
  have hy := chooseInBall_spec (E n) (hE n) w₀ (mul_pos hr₀ hc₀)
  set y := chooseInBall (E n) (hE n) w₀ (mul_pos hr₀ hc₀); set δ₀ := (y - w₀) / c₀
  have hM₀_props := monomial_mul_support_props (pivotExp_mem_posExpFinset hm n) (avoidingPoly u n)
  have hM₀_deg : M₀.totalDegree ≤ 2 * n + m := by
    have h1 := totalDegree_monomial_mul_le (pivotExp_mem_posExpFinset hm n) (avoidingPoly u n)
    have h2 := totalDegree_avoidingPoly_le u n; change M₀.totalDegree ≤ _ at h1; omega
  refine ⟨fun α hα i ↦ ?_, fun α hlt ↦ ?_, fun α hgt ↦ ?_, fun α ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hP | hM
    · exact hPsup α hP i
    · exact hM₀_props.1 α (MvPolynomial.support_smul hM) i
  · have hnot : α ∉ M₀.support := fun hmem ↦ by have := (hM₀_props.2.1 α hmem).1; omega
    rw [mv_coeff_add, MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.mp hnot,
      smul_zero, add_zero]
  · have hnot : α ∉ M₀.support := fun hmem ↦ by
      have hf : (α.sum fun _ e ↦ e) = ∑ i : Fin m, α i :=
        Finsupp.sum_fintype α (fun _ e ↦ e) fun _ ↦ rfl
      have hle := hf ▸ MvPolynomial.le_totalDegree hmem; omega
    rw [mv_coeff_add, MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.mp hnot,
      smul_zero, add_zero]
  · rw [mv_coeff_add, MvPolynomial.coeff_smul, add_sub_cancel_left, smul_eq_mul, norm_mul]
    have hδ₀ : ‖δ₀‖ < r₀ := by
      rw [norm_div, div_lt_iff₀ hc₀]; simpa [Metric.mem_ball, dist_eq_norm] using hy.2
    calc ‖δ₀‖ * ‖M₀.coeff α‖ ≤ r₀ * ‖M₀.coeff α‖ :=
        mul_le_mul_of_nonneg_right hδ₀.le (norm_nonneg _)
      _ ≤ r₀ * polyLength M₀ := mul_le_mul_of_nonneg_left (norm_coeff_le_polyLength M₀ α) hr₀.le
      _ < r₀ * (polyLength M₀ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hr₀
      _ = stageBudget m n := div_mul_cancel₀ _ (by linarith [polyLength_nonneg M₀])
  · rw [map_add, MvPolynomial.smul_eq_C_mul, map_mul, stepAPoly, map_mul,
      eval_avoidingPoly_eq_zero u hj, mul_zero, mul_zero, add_zero]
  · rw [map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      div_mul_cancel₀ _ hc₀_ne]
    have heq : Θ n + (MvPolynomial.eval (u n) P + (y - w₀)) = y := by dsimp only [w₀]; ring
    rw [heq]; exact hy.1

private lemma norm_stepA_coeff_lt_seqBound {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective) (K : Set ℂ) (E : ℕ → Set ℂ)
    (hE : ∀ n, Dense (E n)) (Θ : ℕ → ℂ) (n : ℕ) (P : MvPolynomial (Fin m) ℂ)
    (hP : StageInv u K E Θ n P) {α : Fin m →₀ ℕ} (hα : ∑ i, α i = m + n) :
    ‖(stepA hm u hu_nz hu_inj E hE Θ n P).coeff α‖ < seqBound m (m + n) := by
  have h1_shift := (stepA_props hm u hu_nz hu_inj E hE Θ n P hP.1).2.2.2.1 α
  have hPα : ‖P.coeff α‖ < (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * seqBound m (m + n) := by
    have htmp := hP.2.2.1 α hα.ge; rwa [hα] at htmp
  have hbud_le : stageBudget m n ≤ ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (m + n) := by
    rw [stageBudget]
    calc (2 : ℝ)⁻¹ ^ (n + 2) * seqBound m (2 * n + m + 1) / 2 =
        ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (2 * n + m + 1) := by ring
      _ ≤ ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (m + n) :=
        mul_le_mul_of_nonneg_left (seqBound_antitone (by omega)) (by positivity)
  have htri : ‖(stepA hm u hu_nz hu_inj E hE Θ n P).coeff α‖ ≤
      ‖P.coeff α‖ + ‖(stepA hm u hu_nz hu_inj E hE Θ n P).coeff α - P.coeff α‖ := by
    simpa [add_comm] using norm_le_norm_sub_add
      ((stepA hm u hu_nz hu_inj E hE Θ n P).coeff α) (P.coeff α)
  have hpow : (2 : ℝ)⁻¹ ^ (n + 1) = 2 * (2 : ℝ)⁻¹ ^ (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by ring, pow_succ]; ring
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 2) := by positivity
  have hsb_pos : 0 < seqBound m (m + n) := seqBound_pos m (m + n)
  calc ‖(stepA hm u hu_nz hu_inj E hE Θ n P).coeff α‖ ≤ _ := htri
    _ < (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * seqBound m (m + n) + stageBudget m n :=
      add_lt_add hPα h1_shift
    _ ≤ (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * seqBound m (m + n) +
        ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (m + n) := add_le_add_right hbud_le _
    _ ≤ seqBound m (m + n) := by rw [hpow]; nlinarith

private noncomputable def chosenCenter (w : ℂ) (rad : ℝ) (b : Bool) : ℂ :=
  let c₁ : ℂ := w - (rad / 2 : ℂ); let c₂ : ℂ := w + (rad / 2 : ℂ)
  let c₃ : ℂ := w + (rad / 2 : ℂ) * Complex.I
  if rad / 4 < ‖c₁‖ then
    if rad / 4 < ‖c₂‖ then Bool.rec c₁ c₂ b else Bool.rec c₁ c₃ b
  else Bool.rec c₂ c₃ b

private lemma chosenCenter_props (w : ℂ) {rad : ℝ} (hrad : 0 < rad) :
    (∀ b : Bool, dist (chosenCenter w rad b) w = rad / 2) ∧
    (∀ b : Bool, rad / 4 < ‖chosenCenter w rad b‖) ∧
    (rad / 2 < dist (chosenCenter w rad false) (chosenCenter w rad true)) := by
  set c₁ : ℂ := w - (rad / 2 : ℂ); set c₂ : ℂ := w + (rad / 2 : ℂ)
  set c₃ : ℂ := w + (rad / 2 : ℂ) * Complex.I
  have hsqrt2 : 1 < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hd12 : rad / 2 < ‖c₁ - c₂‖ := by
    rw [show c₁ - c₂ = -(rad : ℂ) by dsimp only [c₁, c₂]; ring, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hrad]; linarith
  have hd13 : rad / 2 < ‖c₁ - c₃‖ := by
    have hns : Complex.normSq (1 + Complex.I) = 2 := by simp [Complex.normSq_apply]; norm_num
    rw [show c₁ - c₃ = -(rad / 2 : ℂ) * (1 + Complex.I) by dsimp only [c₁, c₃]; ring,
      norm_mul, norm_neg, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hrad, Complex.norm_ofNat, Complex.norm_def, hns]; nlinarith
  have hd23 : rad / 2 < ‖c₂ - c₃‖ := by
    have hns : Complex.normSq (1 - Complex.I) = 2 := by simp [Complex.normSq_apply]; norm_num
    rw [show c₂ - c₃ = (rad / 2 : ℂ) * (1 - Complex.I) by dsimp only [c₂, c₃]; ring,
      norm_mul, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hrad, Complex.norm_ofNat, Complex.norm_def, hns]; nlinarith
  have hdc1 : dist c₁ w = rad / 2 := by
    rw [dist_eq_norm, show c₁ - w = -(rad / 2 : ℂ) by dsimp only [c₁]; ring, norm_neg,
      Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrad, Complex.norm_ofNat]
  have hdc2 : dist c₂ w = rad / 2 := by
    rw [dist_eq_norm, show c₂ - w = (rad / 2 : ℂ) by dsimp only [c₂]; ring,
      Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrad, Complex.norm_ofNat]
  have hdc3 : dist c₃ w = rad / 2 := by
    rw [dist_eq_norm, show c₃ - w = (rad / 2 : ℂ) * Complex.I by dsimp only [c₃]; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hrad, Complex.norm_ofNat]
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, ?_⟩
  · rw [chosenCenter]; split_ifs <;> cases b <;> assumption
  · rw [chosenCenter]
    split_ifs with h1 h2
    · cases b <;> assumption
    · cases b
      · exact h1
      · by_contra! hle; have := norm_sub_le c₂ c₃; linarith [not_lt.mp h2]
    · cases b
      · by_contra! hle; have := norm_sub_le c₁ c₂; linarith [not_lt.mp h1]
      · by_contra! hle; have := norm_sub_le c₁ c₃; linarith [not_lt.mp h1]
  · rw [chosenCenter, chosenCenter]; split_ifs
    · rw [dist_eq_norm]; exact hd12
    · rw [dist_eq_norm]; exact hd13
    · rw [dist_eq_norm]; exact hd23

private noncomputable def pickDenseAvoidZero (K : Set ℂ) (hK : Dense K)
    (w : ℂ) (rad : ℝ) (b : Bool) : ℂ :=
  if hrad : 0 < rad then
    chooseInBall K hK (chosenCenter w rad b) (div_pos hrad (by norm_num : (0 : ℝ) < 4))
  else 0

private lemma pickDenseAvoidZero_props {K : Set ℂ} (hK : Dense K)
    (w : ℂ) {rad : ℝ} (hrad : 0 < rad) :
    (∀ b : Bool, pickDenseAvoidZero K hK w rad b ∈ K) ∧
    (∀ b : Bool, pickDenseAvoidZero K hK w rad b ≠ 0) ∧
    (∀ b : Bool, dist (pickDenseAvoidZero K hK w rad b) w < rad) ∧
    (pickDenseAvoidZero K hK w rad false ≠ pickDenseAvoidZero K hK w rad true) := by
  have hk (b : Bool) : pickDenseAvoidZero K hK w rad b ∈ K ∧
      pickDenseAvoidZero K hK w rad b ∈ Metric.ball (chosenCenter w rad b) (rad / 4) := by
    simp only [pickDenseAvoidZero, hrad, ↓reduceDIte]
    exact chooseInBall_spec K hK (chosenCenter w rad b) (div_pos hrad (by norm_num : (0 : ℝ) < 4))
  obtain ⟨hcw, hc0, hcd⟩ := chosenCenter_props w hrad
  refine ⟨fun b ↦ (hk b).1, fun b ↦ ?_, fun b ↦ ?_, ?_⟩
  · have hball : dist (chosenCenter w rad b) (pickDenseAvoidZero K hK w rad b) < rad / 4 := by
      simpa [Metric.mem_ball, dist_comm] using (hk b).2
    have htri := norm_le_norm_sub_add (chosenCenter w rad b) (pickDenseAvoidZero K hK w rad b)
    rw [← dist_eq_norm] at htri; exact norm_pos_iff.mp (by linarith [hc0 b])
  · have htri := dist_triangle (pickDenseAvoidZero K hK w rad b) (chosenCenter w rad b) w
    linarith [Metric.mem_ball.mp (hk b).2, hcw b]
  · intro heq
    have hbf : dist (chosenCenter w rad false) (pickDenseAvoidZero K hK w rad false) < rad / 4 :=
      Metric.mem_ball'.mp (hk false).2
    have hbt : dist (pickDenseAvoidZero K hK w rad true) (chosenCenter w rad true) < rad / 4 :=
      Metric.mem_ball.mp (hk true).2
    rw [heq] at hbf
    linarith [dist_triangle (chosenCenter w rad false) (pickDenseAvoidZero K hK w rad true)
      (chosenCenter w rad true)]

private noncomputable def stepBRad {m : ℕ} (u : ℕ → Fin m → ℂ) (n : ℕ) (w : ℂ) : ℝ :=
  let A₁ := avoidingPoly u (n + 1)
  let budget₁ := stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)
  min ((seqBound m (m + n) - ‖w‖) / 2) (budget₁ * ‖A₁.coeff 0‖ / (polyLength A₁ + 1))

private lemma stepBRad_pos {m : ℕ} (hm : 0 < m) {u : ℕ → Fin m → ℂ}
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective) (n : ℕ) {w : ℂ}
    (hw : ‖w‖ < seqBound m (m + n)) : 0 < stepBRad u n w := by
  rw [stepBRad]
  have hc : 0 < ‖(avoidingPoly u (n + 1)).coeff 0‖ :=
    norm_pos_iff.mpr (coeff_zero_avoidingPoly_ne_zero (u_ne_zero_of_nz hm hu_nz) hu_inj (n + 1))
  have hb : 0 < stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ) :=
    div_pos (stageBudget_pos m n) (by positivity)
  have hp : 0 < polyLength (avoidingPoly u (n + 1)) + 1 := by
    linarith [polyLength_nonneg (avoidingPoly u (n + 1))]
  exact lt_min (by linarith) (div_pos (mul_pos hb hc) hp)

private noncomputable def stepBOne {m : ℕ} (u : ℕ → Fin m → ℂ) (K : Set ℂ) (hK : Dense K)
    (n : ℕ) (b : Bool) (α : Fin m →₀ ℕ) (Q : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  let A₁ := avoidingPoly u (n + 1); let w := Q.coeff α
  let k := pickDenseAvoidZero K hK w (stepBRad u n w) b
  if ‖w‖ < seqBound m (m + n) then
    Q + ((k - w) / A₁.coeff 0) • (MvPolynomial.monomial α 1 * A₁)
  else Q

private lemma stepBOne_props {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective) (K : Set ℂ) (hK : Dense K)
    (n : ℕ) (b : Bool) {α : Fin m →₀ ℕ} (hα : α ∈ posExpFinset m (m + n))
    (Q : MvPolynomial (Fin m) ℂ) (hQsup : ∀ β ∈ Q.support, ∀ i, 1 ≤ β i)
    (hQbound : ‖Q.coeff α‖ < seqBound m (m + n)) :
    let w := Q.coeff α; let k := pickDenseAvoidZero K hK w (stepBRad u n w) b
    let Q' := stepBOne u K hK n b α Q
    let budget₁ := stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)
    (∀ β ∈ Q'.support, ∀ i, 1 ≤ β i) ∧
    (∀ γ : Fin m →₀ ℕ, ∑ i, γ i < m + n → Q'.coeff γ = Q.coeff γ) ∧
    (∀ γ : Fin m →₀ ℕ, ∑ i, γ i = m + n → Q'.coeff γ = if γ = α then k else Q.coeff γ) ∧
    (k ∈ K ∧ k ≠ 0 ∧ ‖k‖ < seqBound m (m + n)) ∧
    (∀ γ : Fin m →₀ ℕ, 2 * n + m + 1 < ∑ i, γ i → Q'.coeff γ = Q.coeff γ) ∧
    (∀ γ : Fin m →₀ ℕ, ‖Q'.coeff γ - Q.coeff γ‖ < budget₁) ∧
    (∀ j ≤ n, MvPolynomial.eval (u j) Q' = MvPolynomial.eval (u j) Q) := by
  classical
  dsimp only [stepBOne]; simp only [hQbound, ↓reduceIte]
  set A₁ := avoidingPoly u (n + 1); set w := Q.coeff α; set rad := stepBRad u n w
  set k := pickDenseAvoidZero K hK w rad b; set δ := (k - w) / A₁.coeff 0
  set M := MvPolynomial.monomial α 1 * A₁
  set budget₁ := stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)
  have hrad := stepBRad_pos hm hu_nz hu_inj n hQbound
  have hc_ne := coeff_zero_avoidingPoly_ne_zero (u_ne_zero_of_nz hm hu_nz) hu_inj (n + 1)
  have hc_pos : 0 < ‖A₁.coeff 0‖ := norm_pos_iff.mpr hc_ne
  obtain ⟨hkK, hk_ne, hk_dist, _⟩ := pickDenseAvoidZero_props hK w hrad
  have hM_props := monomial_mul_support_props hα A₁
  have hM_deg : M.totalDegree ≤ 2 * n + m + 1 := by
    have h1 := totalDegree_monomial_mul_le hα A₁; have h2 := totalDegree_avoidingPoly_le u (n + 1)
    change M.totalDegree ≤ _ at h1; change A₁.totalDegree ≤ _ at h2; omega
  refine ⟨fun β hβ i ↦ ?_, fun γ hlt ↦ ?_, fun γ heq ↦ ?_, ?_, fun γ hgt ↦ ?_, fun γ ↦ ?_,
    fun j hj ↦ ?_⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hQ | hM
    · exact hQsup β hQ i
    · exact hM_props.1 β (MvPolynomial.support_smul hM) i
  · have hnot : γ ∉ M.support := fun hmem ↦ by have := (hM_props.2.1 γ hmem).1; omega
    rw [mv_coeff_add, MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.mp hnot,
      smul_zero, add_zero]
  · rw [mv_coeff_add, MvPolynomial.coeff_smul, hM_props.2.2 γ heq, smul_eq_mul]
    split_ifs with hγα
    · subst hγα; rw [div_mul_cancel₀ _ hc_ne]; exact add_sub_cancel w k
    · rw [mul_zero, add_zero]
  · refine ⟨hkK b, hk_ne b, ?_⟩
    have hrad_le : rad ≤ (seqBound m (m + n) - ‖w‖) / 2 := min_le_left _ _
    have hdist : ‖k - w‖ < rad := by simpa [dist_eq_norm] using hk_dist b
    have htri : ‖k‖ ≤ ‖w‖ + ‖k - w‖ := by simpa [add_comm] using norm_le_norm_sub_add k w
    linarith
  · have hnot : γ ∉ M.support := fun hmem ↦ by
      have hf : (γ.sum fun _ e ↦ e) = ∑ i : Fin m, γ i :=
        Finsupp.sum_fintype γ (fun _ e ↦ e) fun _ ↦ rfl
      have hle := hf ▸ MvPolynomial.le_totalDegree hmem; omega
    rw [mv_coeff_add, MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.mp hnot,
      smul_zero, add_zero]
  · rw [mv_coeff_add, MvPolynomial.coeff_smul, add_sub_cancel_left, smul_eq_mul, norm_mul]
    have hrad_le : rad ≤ budget₁ * ‖A₁.coeff 0‖ / (polyLength A₁ + 1) := min_le_right _ _
    have hδ : ‖δ‖ < rad / ‖A₁.coeff 0‖ := by
      rw [norm_div]; exact div_lt_div_of_pos_right (by simpa [dist_eq_norm] using hk_dist b) hc_pos
    have hMlen : polyLength M ≤ polyLength A₁ := by
      have := polyLength_mul_le (MvPolynomial.monomial α (1 : ℂ)) A₁
      simpa only [polyLength_monomial, norm_one, one_mul] using this
    have hb_pos : 0 < budget₁ := div_pos (stageBudget_pos m n) (by positivity)
    have hden_pos : 0 < polyLength A₁ + 1 := by linarith [polyLength_nonneg A₁]
    calc ‖δ‖ * ‖M.coeff γ‖ ≤ (rad / ‖A₁.coeff 0‖) * ‖M.coeff γ‖ :=
        mul_le_mul_of_nonneg_right hδ.le (norm_nonneg _)
      _ ≤ (rad / ‖A₁.coeff 0‖) * polyLength A₁ :=
        mul_le_mul_of_nonneg_left ((norm_coeff_le_polyLength M γ).trans hMlen)
          (div_nonneg hrad.le hc_pos.le)
      _ ≤ ((budget₁ * ‖A₁.coeff 0‖ / (polyLength A₁ + 1)) / ‖A₁.coeff 0‖) * polyLength A₁ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrad_le hc_pos.le)
          (polyLength_nonneg A₁)
      _ = (budget₁ / (polyLength A₁ + 1)) * polyLength A₁ := by field_simp [hc_pos.ne']
      _ < (budget₁ / (polyLength A₁ + 1)) * (polyLength A₁ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hb_pos hden_pos)
      _ = budget₁ := div_mul_cancel₀ _ hden_pos.ne'
  · rw [map_add, MvPolynomial.smul_eq_C_mul, map_mul]
    have hM0 : MvPolynomial.eval (u j) M = 0 := by
      rw [show M = MvPolynomial.monomial α 1 * A₁ from rfl, map_mul,
        eval_avoidingPoly_eq_zero u (Nat.lt_succ_of_le hj), mul_zero]
    rw [hM0, mul_zero, add_zero]

private noncomputable def stepBFold {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (K : Set ℂ) (hK : Dense K) (n : ℕ) (b : Bool) (l : List (Fin m →₀ ℕ))
    (Q : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℂ :=
  l.foldl
    (fun acc α ↦ stepBOne u K hK n (if α = pivotExp hm n then b else false) α acc) Q

private lemma stepBFold_props {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective) (K : Set ℂ) (hK : Dense K)
    (n : ℕ) (b : Bool) (l : List (Fin m →₀ ℕ)) (hl_nodup : l.Nodup)
    (hl_mem : ∀ α ∈ l, α ∈ posExpFinset m (m + n)) (Q : MvPolynomial (Fin m) ℂ)
    (hQsup : ∀ β ∈ Q.support, ∀ i, 1 ≤ β i)
    (hQbound : ∀ α ∈ l, ‖Q.coeff α‖ < seqBound m (m + n)) :
    let Q_end := stepBFold hm u K hK n b l Q
    let budget₁ := stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)
    (∀ β ∈ Q_end.support, ∀ i, 1 ≤ β i) ∧
    (∀ γ : Fin m →₀ ℕ, ∑ i, γ i < m + n → Q_end.coeff γ = Q.coeff γ) ∧
    (∀ γ : Fin m →₀ ℕ, ∑ i, γ i = m + n → γ ∉ l → Q_end.coeff γ = Q.coeff γ) ∧
    (∀ α ∈ l,
      Q_end.coeff α = pickDenseAvoidZero K hK (Q.coeff α) (stepBRad u n (Q.coeff α))
        (if α = pivotExp hm n then b else false) ∧
      Q_end.coeff α ∈ K ∧ Q_end.coeff α ≠ 0 ∧ ‖Q_end.coeff α‖ < seqBound m (m + n)) ∧
    (∀ γ : Fin m →₀ ℕ, 2 * n + m + 1 < ∑ i, γ i → Q_end.coeff γ = Q.coeff γ) ∧
    (∀ γ : Fin m →₀ ℕ, ‖Q_end.coeff γ - Q.coeff γ‖ ≤ (l.length : ℝ) * budget₁) ∧
    (∀ j ≤ n, MvPolynomial.eval (u j) Q_end = MvPolynomial.eval (u j) Q) := by
  induction l generalizing Q with
  | nil =>
    refine ⟨hQsup, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ _ ↦ rfl, fun γ ↦ by simp [stepBFold], fun _ _ ↦ rfl⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl_nodup; obtain ⟨ha_not, hl_nodup'⟩ := hl_nodup
    have ha_mem := hl_mem a (by simp)
    have hl_mem' : ∀ α ∈ l, α ∈ posExpFinset m (m + n) := fun α hα ↦ hl_mem α (by simp [hα])
    set Q₁ := stepBOne u K hK n (if a = pivotExp hm n then b else false) a Q
    obtain ⟨h1_sup, h1_lt, h1_eq, h1_k, h1_gt, h1_shift, h1_eval⟩ :=
      stepBOne_props hm u hu_nz hu_inj K hK n _ ha_mem Q hQsup (hQbound a (by simp))
    have hQ₁_bound : ∀ α ∈ l, ‖Q₁.coeff α‖ < seqBound m (m + n) := fun α hα ↦ by
      have hne : α ≠ a := fun h ↦ ha_not (h ▸ hα)
      have hsum : ∑ i, α i = m + n := (mem_posExpFinset_iff.mp (hl_mem' α hα)).2
      rw [h1_eq α hsum]; simp only [hne, ↓reduceIte]; exact hQbound α (by simp [hα])
    obtain ⟨h_sup, h_lt, h_not, h_mem, h_gt, h_shift, h_eval⟩ :=
      ih hl_nodup' hl_mem' Q₁ h1_sup hQ₁_bound
    have hfold : stepBFold hm u K hK n b (a :: l) Q = stepBFold hm u K hK n b l Q₁ := rfl
    rw [hfold]
    refine ⟨h_sup, fun γ hγ ↦ (h_lt γ hγ).trans (h1_lt γ hγ), ?_, ?_,
      fun γ hγ ↦ (h_gt γ hγ).trans (h1_gt γ hγ), ?_, fun j hj ↦ (h_eval j hj).trans (h1_eval j hj)⟩
    · intro γ hγ hnot
      have hne : γ ≠ a := fun h ↦ hnot (h ▸ by simp)
      rw [h_not γ hγ (fun h ↦ hnot (by simp [h])), h1_eq γ hγ]; simp [hne]
    · intro α hα
      rcases List.mem_cons.mp hα with rfl | hαl
      · have hasum : ∑ i, α i = m + n := (mem_posExpFinset_iff.mp ha_mem).2
        rw [h_not α hasum ha_not, h1_eq α hasum]
        refine ⟨by simp, ?_⟩
        simpa only [↓reduceIte] using h1_k
      · have hne : α ≠ a := fun h ↦ ha_not (h ▸ hαl)
        have hsum : ∑ i, α i = m + n := (mem_posExpFinset_iff.mp (hl_mem' α hαl)).2
        have hkeep : Q₁.coeff α = Q.coeff α := by rw [h1_eq α hsum]; simp [hne]
        simpa [hkeep] using h_mem α hαl
    · intro γ
      have htri := norm_sub_le_norm_sub_add_norm_sub ((stepBFold hm u K hK n b l Q₁).coeff γ)
        (Q₁.coeff γ) (Q.coeff γ)
      have hlen : ((a :: l).length : ℝ) = (l.length : ℝ) + 1 := by simp
      calc _ ≤ (l.length : ℝ) * (stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)) +
            (stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)) :=
          htri.trans (add_le_add (h_shift γ) (h1_shift γ).le)
        _ = ((a :: l).length : ℝ) *
            (stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)) := by
          rw [hlen]; ring

private noncomputable def nextStage {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (n : ℕ) (P : MvPolynomial (Fin m) ℂ) (b : Bool) :
    MvPolynomial (Fin m) ℂ :=
  stepBFold hm u K hK n b (posExpFinset m (m + n)).toList
    (stepA hm u hu_nz hu_inj E hE Θ n P)

private lemma nextStage_preserves_inv {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (n : ℕ) (P : MvPolynomial (Fin m) ℂ) (b : Bool)
    (hP : StageInv u K E Θ n P) :
    let P₂ := nextStage hm u hu_nz hu_inj K hK E hE Θ n P b
    StageInv u K E Θ (n + 1) P₂ ∧
    (∀ γ : Fin m →₀ ℕ, ∑ i, γ i < m + n → P₂.coeff γ = P.coeff γ) ∧
    (∀ j < n, MvPolynomial.eval (u j) P₂ = MvPolynomial.eval (u j) P) ∧
    P₂.coeff (pivotExp hm n) =
      pickDenseAvoidZero K hK ((stepA hm u hu_nz hu_inj E hE Θ n P).coeff (pivotExp hm n))
        (stepBRad u n ((stepA hm u hu_nz hu_inj E hE Θ n P).coeff (pivotExp hm n))) b := by
  set P₁ := stepA hm u hu_nz hu_inj E hE Θ n P
  obtain ⟨h1_sup, h1_lt, h1_gt, h1_shift, h1_eval, h1_En⟩ :=
    stepA_props hm u hu_nz hu_inj E hE Θ n P hP.1
  set L := (posExpFinset m (m + n)).toList
  have hL_mem : ∀ α ∈ L, α ∈ posExpFinset m (m + n) := fun α hα ↦ Finset.mem_toList.mp hα
  have hP₁_bound : ∀ α ∈ L, ‖P₁.coeff α‖ < seqBound m (m + n) := fun α hα ↦
    norm_stepA_coeff_lt_seqBound hm u hu_nz hu_inj K E hE Θ n P hP
      (mem_posExpFinset_iff.mp (hL_mem α hα)).2
  obtain ⟨h2_sup, h2_lt, _, h2_mem, h2_gt, h2_shift, h2_eval⟩ :=
    stepBFold_props hm u hu_nz hu_inj K hK n b L (Finset.nodup_toList _) hL_mem P₁ h1_sup hP₁_bound
  have hpivot : pivotExp hm n ∈ L := Finset.mem_toList.mpr (pivotExp_mem_posExpFinset hm n)
  have hdef : nextStage hm u hu_nz hu_inj K hK E hE Θ n P b = stepBFold hm u K hK n b L P₁ := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [hdef] using h2_sup
  · intro γ hlt hpos
    rcases (by omega : ∑ i, γ i < m + n ∨ ∑ i, γ i = m + n) with hlt' | heq
    · rw [hdef, h2_lt γ hlt', h1_lt γ hlt']; exact hP.2.1 γ hlt' hpos
    · have hmemL : γ ∈ L := Finset.mem_toList.mpr (mem_posExpFinset_iff.mpr ⟨hpos, heq⟩)
      rw [hdef, heq]; exact (h2_mem γ hmemL).2
  · intro γ hge; rw [hdef]
    by_cases hgt : 2 * n + m + 1 < ∑ i, γ i
    · rw [h2_gt γ hgt, h1_gt γ hgt]
      have hpow : (2 : ℝ)⁻¹ ^ (n + 2) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by ring, pow_succ]
        have hp : 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
        linarith
      exact (hP.2.2.1 γ (by omega)).trans_le
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hpow 1) (seqBound_pos m _).le)
    · have hle : ∑ i, γ i ≤ 2 * n + m + 1 := Nat.not_lt.mp hgt
      have hPγ := hP.2.2.1 γ (by omega)
      have hbud0 : stageBudget m n ≤ ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (∑ i, γ i) := by
        rw [stageBudget]
        calc (2 : ℝ)⁻¹ ^ (n + 2) * seqBound m (2 * n + m + 1) / 2 =
            ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (2 * n + m + 1) := by ring
          _ ≤ ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (∑ i, γ i) :=
            mul_le_mul_of_nonneg_left (seqBound_antitone hle) (by positivity)
      have hbud1 : (L.length : ℝ) * (stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)) ≤
          stageBudget m n := by
        have hlen : (L.length : ℝ) = ((posExpFinset m (m + n)).card : ℝ) := by simp [L]
        have hdiv : ((posExpFinset m (m + n)).card : ℝ) /
            ((posExpFinset m (m + n)).card + 1 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        rw [hlen]
        calc ((posExpFinset m (m + n)).card : ℝ) *
            (stageBudget m n / ((posExpFinset m (m + n)).card + 1 : ℝ)) =
            (((posExpFinset m (m + n)).card : ℝ) /
              ((posExpFinset m (m + n)).card + 1 : ℝ)) * stageBudget m n := by ring
          _ ≤ 1 * stageBudget m n := mul_le_mul_of_nonneg_right hdiv (stageBudget_pos m n).le
          _ = stageBudget m n := one_mul _
      have htri : ‖(stepBFold hm u K hK n b L P₁).coeff γ‖ ≤
          ‖P.coeff γ‖ + ‖P₁.coeff γ - P.coeff γ‖ +
            ‖(stepBFold hm u K hK n b L P₁).coeff γ - P₁.coeff γ‖ := by
        have h1 := norm_le_norm_sub_add ((stepBFold hm u K hK n b L P₁).coeff γ) (P₁.coeff γ)
        have h2 := norm_le_norm_sub_add (P₁.coeff γ) (P.coeff γ)
        rw [add_comm] at h1 h2; linarith
      have hpow : (2 : ℝ)⁻¹ ^ (n + 1) = 2 * (2 : ℝ)⁻¹ ^ (n + 2) := by
        rw [show n + 2 = (n + 1) + 1 by ring, pow_succ]; ring
      have hsum_lt := add_lt_add_of_lt_of_le (add_lt_add hPγ (h1_shift γ)) (h2_shift γ)
      calc ‖(stepBFold hm u K hK n b L P₁).coeff γ‖ ≤ _ := htri
        _ < _ := hsum_lt
        _ ≤ (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * seqBound m (∑ i, γ i) +
            ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (∑ i, γ i) +
            ((2 : ℝ)⁻¹ ^ (n + 2) / 2) * seqBound m (∑ i, γ i) := by linarith
        _ = (1 - (2 : ℝ)⁻¹ ^ (n + 2)) * seqBound m (∑ i, γ i) := by rw [hpow]; ring
  · intro j hj; rw [hdef]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [h2_eval j hj'.le, h1_eval j hj']; exact hP.2.2.2 j hj'
    · rw [h2_eval j le_rfl]; exact h1_En
  · intro γ hγ; rw [hdef, h2_lt γ hγ, h1_lt γ hγ]
  · intro j hj; rw [hdef, h2_eval j hj.le, h1_eval j hj]
  · rw [hdef]; simpa only [↓reduceIte] using (h2_mem (pivotExp hm n) hpivot).1

/-- Recursive polynomial approximants `stagePoly ... σ n` constructed along a binary branch
`σ : ℕ → Bool`. -/
noncomputable def stagePoly {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (σ : ℕ → Bool) : ℕ → MvPolynomial (Fin m) ℂ
  | 0 => 0
  | n + 1 =>
    nextStage hm u hu_nz hu_inj K hK E hE Θ n (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ n) (σ n)

@[simp]
theorem stagePoly_zero {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (σ : ℕ → Bool) :
    stagePoly hm u hu_nz hu_inj K hK E hE Θ σ 0 = 0 := by rw [stagePoly]

/-- Every stage polynomial `stagePoly ... σ n` satisfies `StageInv u K E Θ n`. -/
theorem stageInv_stagePoly {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (σ : ℕ → Bool) (n : ℕ) :
    StageInv u K E Θ n (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ n) := by
  induction n with
  | zero => rw [stagePoly_zero]; exact stageInv_zero u K E Θ
  | succ n ih => exact (nextStage_preserves_inv hm u hu_nz hu_inj K hK E hE Θ n _ (σ n) ih).1

/-- Coefficient of the limiting power series along branch `σ : ℕ → Bool` at multi-index `k`. -/
noncomputable def limitCoeff {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (σ : ℕ → Bool) (k : Fin m → ℕ) : ℂ :=
  (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ (∑ i, k i + 1)).coeff
    (Finsupp.equivFunOnFinite.symm k)

/-- Definitional unfolding of `limitCoeff`. -/
theorem limitCoeff_def {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (σ : ℕ → Bool) (k : Fin m → ℕ) :
    limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k =
      (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ (∑ i, k i + 1)).coeff
        (Finsupp.equivFunOnFinite.symm k) := by rw [limitCoeff]

/-- Limiting power series `f^*` along branch `σ : ℕ → Bool` evaluated at `z : Fin m → ℂ`. -/
noncomputable def limitFun {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (σ : ℕ → Bool) (z : Fin m → ℂ) : ℂ :=
  ∑' k : Fin m → ℕ, limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k * ∏ i, z i ^ k i

/-- Definitional unfolding of `limitFun`. -/
theorem limitFun_def {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) (σ : ℕ → Bool) (z : Fin m → ℂ) :
    limitFun hm u hu_nz hu_inj K hK E hE Θ σ z =
      ∑' k : Fin m → ℕ, limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k * ∏ i, z i ^ k i := by
  rw [limitFun]

private lemma norm_term_le_bound {m : ℕ} (z : Fin m → ℂ) (k : Fin m → ℕ) (c : ℂ)
    (hc : ‖c‖ ≤ seqBound m (∑ i, k i)) :
    ‖c * ∏ i, z i ^ k i‖ ≤ seqBound m (∑ i, k i) * (max 1 ‖z‖) ^ (∑ i, k i) := by
  rw [norm_mul, norm_prod]
  have hprod : ∏ i : Fin m, ‖z i ^ k i‖ ≤ (max 1 ‖z‖) ^ (∑ i, k i) := by
    calc ∏ i : Fin m, ‖z i ^ k i‖ ≤ ∏ i : Fin m, (max 1 ‖z‖) ^ k i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_le_pi_norm z i).trans (le_max_right 1 ‖z‖)) _
      _ = (max 1 ‖z‖) ^ (∑ i, k i) := Finset.prod_pow_eq_pow_sum _ _ _
  exact mul_le_mul hc hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (seqBound_pos m _).le

private lemma stagePoly_eval_eq_tsum {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (z : Fin m → ℂ) :
    P.eval z = ∑' k : Fin m → ℕ, P.coeff (Finsupp.equivFunOnFinite.symm k) * ∏ i, z i ^ k i := by
  rw [MvPolynomial.eval_eq']
  have hts : ∑ α ∈ P.support, P.coeff α * ∏ i, z i ^ α i =
      ∑' α : Fin m →₀ ℕ, P.coeff α * ∏ i, z i ^ α i :=
    (tsum_eq_sum fun α hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]).symm
  rw [hts]
  exact (Equiv.tsum_eq Finsupp.equivFunOnFinite.symm
    (fun α : Fin m →₀ ℕ ↦ P.coeff α * ∏ i, z i ^ α i)).symm

section LimitingSeries

variable {m : ℕ} {hm : 0 < m} {u : ℕ → Fin m → ℂ}
  {hu_nz : ∀ n i, u n i ≠ 0} {hu_inj : u.Injective}
  {K : Set ℂ} {hK : Dense K} {E : ℕ → Set ℂ} {hE : ∀ n, Dense (E n)} {Θ : ℕ → ℂ}

private lemma stagePoly_coeff_stable (σ : ℕ → Bool) {n N : ℕ} (hnN : n ≤ N) {γ : Fin m →₀ ℕ}
    (hγ : ∑ i, γ i < m + n) :
    (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N).coeff γ =
      (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ n).coeff γ := by
  induction N with
  | zero => have : n = 0 := Nat.le_zero.mp hnN; subst this; rfl
  | succ N ih =>
    rcases Nat.le_succ_iff.mp hnN with hle | rfl
    · have hstep := (nextStage_preserves_inv hm u hu_nz hu_inj K hK E hE Θ N _ (σ N)
        (stageInv_stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N)).2.1 γ (by omega)
      exact hstep.trans (ih hle)
    · rfl

private lemma stagePoly_eval_stable (σ : ℕ → Bool) {j N : ℕ} (hjN : j + 1 ≤ N) :
    MvPolynomial.eval (u j) (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N) =
      MvPolynomial.eval (u j) (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ (j + 1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.le_succ_iff.mp hjN with hle | heq
    · have hstep := (nextStage_preserves_inv hm u hu_nz hu_inj K hK E hE Θ N _ (σ N)
        (stageInv_stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N)).2.2.1 j (by omega)
      exact hstep.trans (ih hle)
    · have : N = j := by omega
      subst this; rfl

private lemma stagePoly_coeff_eq_limitCoeff (σ : ℕ → Bool) {N : ℕ} (k : Fin m → ℕ)
    (hk : ∑ i, k i < m + N) :
    (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N).coeff (Finsupp.equivFunOnFinite.symm k) =
      limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k := by
  rw [limitCoeff]
  have hsum : ∑ i : Fin m, (Finsupp.equivFunOnFinite.symm k) i = ∑ i, k i := rfl
  rcases le_or_gt N (∑ i, k i + 1) with hle | hlt
  · exact (stagePoly_coeff_stable σ hle (by rwa [hsum])).symm
  · exact stagePoly_coeff_stable σ hlt.le (by rw [hsum]; omega)

/-- For every multi-index `k` with all coordinates positive, `limitCoeff ... σ k ∈ K`. -/
theorem limitCoeff_mem_K (σ : ℕ → Bool) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k ∈ K := by
  rw [limitCoeff_def]
  exact ((stageInv_stagePoly hm u hu_nz hu_inj K hK E hE Θ σ (∑ i, k i + 1)).2.1
    (Finsupp.equivFunOnFinite.symm k) (by simp only [Finsupp.coe_equivFunOnFinite_symm]; omega)
    hk).1

/-- For every multi-index `k` with all coordinates positive, `limitCoeff ... σ k ≠ 0`. -/
theorem limitCoeff_ne_zero (σ : ℕ → Bool) (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k ≠ 0 := by
  rw [limitCoeff_def]
  exact ((stageInv_stagePoly hm u hu_nz hu_inj K hK E hE Θ σ (∑ i, k i + 1)).2.1
    (Finsupp.equivFunOnFinite.symm k) (by simp only [Finsupp.coe_equivFunOnFinite_symm]; omega)
    hk).2.1

/-- If `k` has a zero coordinate, then `limitCoeff ... σ k = 0`. -/
theorem limitCoeff_eq_zero_of_exists_zero (σ : ℕ → Bool) (k : Fin m → ℕ) (hk : ∃ i, k i = 0) :
    limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k = 0 := by
  rw [limitCoeff_def]; obtain ⟨i, hi⟩ := hk
  have hsup := (stageInv_stagePoly hm u hu_nz hu_inj K hK E hE Θ σ (∑ j, k j + 1)).1
  by_contra hne
  have h1 := hsup _ (MvPolynomial.mem_support_iff.mpr hne) i
  simp only [Finsupp.coe_equivFunOnFinite_symm, hi] at h1; omega

private lemma norm_stagePoly_coeff_le_seqBound (σ : ℕ → Bool) (N : ℕ) (k : Fin m → ℕ) :
    ‖(stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N).coeff (Finsupp.equivFunOnFinite.symm k)‖ ≤
      seqBound m (∑ i, k i) := by
  obtain ⟨hsup, hlt, hge, _⟩ := stageInv_stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N
  by_cases hdeg : ∑ i, k i < m + N
  · by_cases hk : ∀ i, 1 ≤ k i
    · exact (hlt (Finsupp.equivFunOnFinite.symm k) (by simpa using hdeg) hk).2.2.le
    · push Not at hk; obtain ⟨i, hi⟩ := hk
      have hnot : Finsupp.equivFunOnFinite.symm k ∉
          (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N).support := fun hmem ↦ by
        have h1 := hsup _ hmem i; simp only [Finsupp.coe_equivFunOnFinite_symm] at h1; omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, norm_zero]; exact (seqBound_pos m _).le
  · have hge' : m + N ≤ ∑ i, (Finsupp.equivFunOnFinite.symm k) i := by
      simp only [Finsupp.coe_equivFunOnFinite_symm]; omega
    have hb := (hge (Finsupp.equivFunOnFinite.symm k) hge').le
    have hpow : 1 - (2 : ℝ)⁻¹ ^ (N + 1) ≤ 1 := by
      have hp : 0 ≤ (2 : ℝ)⁻¹ ^ (N + 1) := by positivity
      linarith
    exact hb.trans (by simpa using mul_le_mul_of_nonneg_right hpow (seqBound_pos m _).le)

/-- Upper bound `‖limitCoeff ... σ k‖ ≤ seqBound m (∑ i, k i)`. -/
theorem norm_limitCoeff_le_seqBound (σ : ℕ → Bool) (k : Fin m → ℕ) :
    ‖limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k‖ ≤ seqBound m (∑ i, k i) := by
  rw [limitCoeff_def]; exact norm_stagePoly_coeff_le_seqBound σ (∑ i, k i + 1) k

/-- Absolute and unconditional convergence of the limiting power series `limitFun σ z` at every
`z : Fin m → ℂ`. -/
theorem hasSum_limitFun (σ : ℕ → Bool) (z : Fin m → ℂ) :
    HasSum (fun k : Fin m → ℕ ↦
        limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k * ∏ i, z i ^ k i)
      (limitFun hm u hu_nz hu_inj K hK E hE Θ σ z) := by
  have hbound := summable_seqBound_mul_pow m (max 1 ‖z‖) (le_trans zero_le_one (le_max_left 1 ‖z‖))
  have hsum_norm : Summable (fun k : Fin m → ℕ ↦
      ‖limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k * ∏ i, z i ^ k i‖) :=
    hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
      norm_term_le_bound z k _ (norm_limitCoeff_le_seqBound σ k)
  rw [limitFun_def]; exact hsum_norm.of_norm.hasSum

private lemma tendsto_eval_stagePoly (σ : ℕ → Bool) (z : Fin m → ℂ) :
    Filter.Tendsto
      (fun N ↦ MvPolynomial.eval z (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N))
      Filter.atTop (nhds (limitFun hm u hu_nz hu_inj K hK E hE Θ σ z)) := by
  have heq_fun : (fun N ↦ MvPolynomial.eval z (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N)) =
      fun N ↦ ∑' k : Fin m → ℕ,
        (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N).coeff (Finsupp.equivFunOnFinite.symm k) *
          ∏ i, z i ^ k i :=
    funext fun N ↦ stagePoly_eval_eq_tsum _ z
  rw [heq_fun, limitFun]
  refine tendsto_tsum_of_dominated_convergence
    (summable_seqBound_mul_pow m (max 1 ‖z‖) (le_trans zero_le_one (le_max_left 1 ‖z‖)))
    (fun k ↦ tendsto_const_nhds.congr' ?_)
    (Filter.Eventually.of_forall fun N k ↦
      norm_term_le_bound z k _ (norm_stagePoly_coeff_le_seqBound σ N k))
  filter_upwards [Filter.eventually_ge_atTop (∑ i, k i + 1)] with N hN
  rw [stagePoly_coeff_eq_limitCoeff σ k (by omega)]

/-- For every `j : ℕ`, `Θ j + limitFun σ (u j) ∈ E j`. -/
theorem limitFun_eval_eq (σ : ℕ → Bool) (j : ℕ) :
    Θ j + limitFun hm u hu_nz hu_inj K hK E hE Θ σ (u j) ∈ E j := by
  have ht1 : Filter.Tendsto
      (fun N ↦ MvPolynomial.eval (u j) (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N))
      Filter.atTop (nhds (limitFun hm u hu_nz hu_inj K hK E hE Θ σ (u j))) :=
    tendsto_eval_stagePoly σ (u j)
  have ht2 : Filter.Tendsto
      (fun N ↦ MvPolynomial.eval (u j) (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ N))
      Filter.atTop
      (nhds (MvPolynomial.eval (u j) (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ (j + 1)))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (j + 1)] with N hN
    exact (stagePoly_eval_stable σ hN).symm
  rw [tendsto_nhds_unique ht1 ht2]
  exact (stageInv_stagePoly hm u hu_nz hu_inj K hK E hE Θ σ (j + 1)).2.2.2 j (Nat.lt_succ_self j)

/-- If any coordinate of `z` is `0`, then `limitFun σ z = 0`. -/
theorem limitFun_eq_zero_of_exists_zero (σ : ℕ → Bool) {z : Fin m → ℂ} (hz : ∃ i, z i = 0) :
    limitFun hm u hu_nz hu_inj K hK E hE Θ σ z = 0 := by
  obtain ⟨i₀, hi₀⟩ := hz; rw [limitFun_def]
  have hzero : ∀ k : Fin m → ℕ,
      limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ k * ∏ i, z i ^ k i = 0 := fun k ↦ by
    by_cases hk0 : k i₀ = 0
    · rw [limitCoeff_eq_zero_of_exists_zero σ k ⟨i₀, hk0⟩, zero_mul]
    · have hprod0 : ∏ i : Fin m, z i ^ k i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hk0])
      rw [hprod0, mul_zero]
  simp [hzero]

private lemma stagePoly_prefix_eq {σ₁ σ₂ : ℕ → Bool} {n : ℕ}
    (hprev : ∀ j < n, σ₁ j = σ₂ j) :
    stagePoly hm u hu_nz hu_inj K hK E hE Θ σ₁ n =
      stagePoly hm u hu_nz hu_inj K hK E hE Θ σ₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih fun j hj ↦ hprev j (Nat.lt_succ_of_lt hj)
    have hn : σ₁ n = σ₂ n := hprev n (Nat.lt_succ_self n)
    simp only [stagePoly, ih', hn]

/-- Distinct branches `σ₁ ≠ σ₂` produce distinct limiting coefficients at the pivot exponent
corresponding to the least index `n` where `σ₁ n ≠ σ₂ n`. -/
theorem limitCoeff_injective_on_pivot {σ₁ σ₂ : ℕ → Bool} (hσ : σ₁ ≠ σ₂) :
    ∃ n : ℕ, (∀ j < n, σ₁ j = σ₂ j) ∧ σ₁ n ≠ σ₂ n ∧
      limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ₁
        (fun i ↦ if i.1 = 0 then n + 1 else 1) ≠
      limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ₂
        (fun i ↦ if i.1 = 0 then n + 1 else 1) := by
  classical
  have hex : ∃ n : ℕ, σ₁ n ≠ σ₂ n := by by_contra! hall; exact hσ (funext hall)
  let n := Nat.find hex
  have hprev : ∀ j < n, σ₁ j = σ₂ j := fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
  have hdiff : σ₁ n ≠ σ₂ n := Nat.find_spec hex
  refine ⟨n, hprev, hdiff, ?_⟩
  have hpref := stagePoly_prefix_eq (hm := hm) (u := u) (hu_nz := hu_nz) (hu_inj := hu_inj)
    (hK := hK) (hE := hE) (Θ := Θ) hprev
  set P := stagePoly hm u hu_nz hu_inj K hK E hE Θ σ₁ n
  have hinv := stageInv_stagePoly hm u hu_nz hu_inj K hK E hE Θ σ₁ n
  have hsum : ∑ i, (pivotExp hm n) i = m + n :=
    (mem_posExpFinset_iff.mp (pivotExp_mem_posExpFinset hm n)).2
  have hP₁_bound := norm_stepA_coeff_lt_seqBound hm u hu_nz hu_inj K E hE Θ n P hinv hsum
  set w := (stepA hm u hu_nz hu_inj E hE Θ n P).coeff (pivotExp hm n)
  set rad := stepBRad u n w
  have hrad := stepBRad_pos hm hu_nz hu_inj n hP₁_bound
  have hne_ft := (pickDenseAvoidZero_props hK w hrad).2.2.2
  have hk1 : (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ₁ (n + 1)).coeff (pivotExp hm n) =
      pickDenseAvoidZero K hK w rad (σ₁ n) :=
    (nextStage_preserves_inv hm u hu_nz hu_inj K hK E hE Θ n P (σ₁ n) hinv).2.2.2
  have hk2 : (stagePoly hm u hu_nz hu_inj K hK E hE Θ σ₂ (n + 1)).coeff (pivotExp hm n) =
      pickDenseAvoidZero K hK w rad (σ₂ n) := by
    have heq : stagePoly hm u hu_nz hu_inj K hK E hE Θ σ₂ (n + 1) =
        nextStage hm u hu_nz hu_inj K hK E hE Θ n P (σ₂ n) := by rw [stagePoly, hpref]
    rw [heq]; exact (nextStage_preserves_inv hm u hu_nz hu_inj K hK E hE Θ n P (σ₂ n) hinv).2.2.2
  have hpiv_sum : ∑ i : Fin m, (fun i : Fin m ↦ if i.1 = 0 then n + 1 else 1) i = m + n := by
    simpa [pivotExp_apply] using hsum
  have hpiv_symm : Finsupp.equivFunOnFinite.symm (fun i : Fin m ↦ if i.1 = 0 then n + 1 else 1) =
      pivotExp hm n := rfl
  have hl1 : limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ₁
      (fun i ↦ if i.1 = 0 then n + 1 else 1) = pickDenseAvoidZero K hK w rad (σ₁ n) := by
    rw [← stagePoly_coeff_eq_limitCoeff σ₁ (N := n + 1) _ (by rw [hpiv_sum]; omega), hpiv_symm, hk1]
  have hl2 : limitCoeff hm u hu_nz hu_inj K hK E hE Θ σ₂
      (fun i ↦ if i.1 = 0 then n + 1 else 1) = pickDenseAvoidZero K hK w rad (σ₂ n) := by
    rw [← stagePoly_coeff_eq_limitCoeff σ₂ (N := n + 1) _ (by rw [hpiv_sum]; omega), hpiv_symm, hk2]
  rw [hl1, hl2]
  cases h1 : σ₁ n <;> cases h2 : σ₂ n
  · simp [h1, h2] at hdiff
  · exact hne_ft
  · exact hne_ft.symm
  · simp [h1, h2] at hdiff

end LimitingSeries

/-- Injectivity of the limiting coefficient map `σ ↦ limitCoeff ... σ`. -/
theorem limitCoeff_injective {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E : ℕ → Set ℂ) (hE : ∀ n, Dense (E n))
    (Θ : ℕ → ℂ) :
    Function.Injective (limitCoeff hm u hu_nz hu_inj K hK E hE Θ) := by
  intro σ₁ σ₂ h
  by_contra hne
  obtain ⟨n, _, _, hcoeff⟩ := limitCoeff_injective_on_pivot (hm := hm) (u := u)
    (hu_nz := hu_nz) (hu_inj := hu_inj) (K := K) (hK := hK) (E := E) (hE := hE) (Θ := Θ) hne
  exact hcoeff (congrFun h _)

end Papers.arxiv_2306_03281
