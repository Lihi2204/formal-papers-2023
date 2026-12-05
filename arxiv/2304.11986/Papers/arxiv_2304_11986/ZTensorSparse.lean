module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "On sparse solution of
   tensor complementarity problem", arXiv:2304.11986, https://arxiv.org/abs/2304.11986. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11986.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sparse Solutions of Tensor Complementarity Problems and `Z`-Tensor Least Elements

Formalization of Theorem 2.1 (Luo–Qi–Xiu least-element theorem for `Z`-tensor TCPs),
Theorem 3.1, Remark 3.1, Theorem 3.2, and Example 3.1 of `arXiv:2304.11986` (*On sparse solution
of tensor complementarity problem*, R. Deb and A. K. Das, 2023), using canonical
`Hypermatrix.IsZTensor`, `Complementarity.tcpFeasibleSet`, `Complementarity.tcpSolutionSet`,
`Complementarity.IsPTensor`, and `Complementarity.tensorMulVec` under standard Lean axioms.

## Main declarations

* `zTensor_existsUnique_leastElement_and_sol`: Theorem 2.1 (`\label{least element theorem}`,
  Luo–Qi–Xiu 2017) — for any `Z`-tensor `A` of any order `m : ℕ`, if `FEA(q, 𝒜)` is nonempty then
  it admits a unique componentwise least element `u*`, which also solves `TCP(q, 𝒜)`.
* `exists_isSparseSolution`: Theorem 3.1 — whenever `SOL(q, 𝒜)` is nonempty, `TCP(q, 𝒜)` admits a
  sparse solution (minimizing `‖u‖_0` over `SOL(q, 𝒜)`).
* `unique_isSparseSolution_of_subsingleton`, `strongPTensor_subsingleton_tcpSolutionSet`,
  `strongPTensor_existsUnique_isSparseSolution_of_nonempty`,
  `strongPTensor_existsUnique_isSparseSolution`,
  `strongStrictlySemipositiveTensor_subsingleton_tcpSolutionSet`,
  `strongStrictlySemipositiveTensor_existsUnique_isSparseSolution_of_nonempty`,
  `strongStrictlySemipositiveTensor_existsUnique_isSparseSolution`: Remark 3.1 — uniqueness of the
  sparse solution when `SOL(q, 𝒜)` has at most one element, and existence-and-uniqueness for
  strong `P`-tensors and strong strictly semipositive tensors of order `m ≥ 2`.
* `zTensor_leastElement_isSparseSolution`: Theorem 3.2 — for any `Z`-tensor `A` of any order
  `m : ℕ`, the componentwise least element of `FEA(q, 𝒜)` is a sparse solution of `TCP(q, 𝒜)`.
* `exampleTensor`, `exampleQ`, `exampleQTypo`, `exampleFamily`, `exampleTensor_contract_family`,
  `example_typo_not_feasible`, `exampleFamily_mem_tcpSolutionSet`, `example_isSparseSolution_iff`,
  `example_existsUnique_isSparseSolution`: Example 3.1 — infinite solution family with unique
  sparse solution `(1, 0, 0)^T`, together with infeasibility of the entire claimed family under
  the source-printed `q = (-1, 0, 1)^T`.

## Source correspondence

* `main.tex` (`arXiv:2304.11986v1`):
  - Section 2, Theorem 2.1 (`\label{least element theorem}`, `main.tex:281-283`):
    `zTensor_existsUnique_leastElement_and_sol`.
  - Section 3, Theorem 3.1 (`main.tex:288-293`): `exists_isSparseSolution`.
  - Section 3, Remark 3.1 (`main.tex:295-297`): `unique_isSparseSolution_of_subsingleton`,
    `strongPTensor_subsingleton_tcpSolutionSet`,
    `strongPTensor_existsUnique_isSparseSolution_of_nonempty`,
    `strongPTensor_existsUnique_isSparseSolution`,
    `strongStrictlySemipositiveTensor_subsingleton_tcpSolutionSet`,
    `strongStrictlySemipositiveTensor_existsUnique_isSparseSolution_of_nonempty`,
    `strongStrictlySemipositiveTensor_existsUnique_isSparseSolution`.
  - Section 3, Theorem 3.2 (`main.tex:300-305`): `zTensor_leastElement_isSparseSolution`.
  - Section 3, Example 3.1 (`main.tex:309-311`): `exampleTensor`, `exampleQ`, `exampleQTypo`,
    `exampleFamily`, `exampleTensor_contract_family`, `example_typo_not_feasible`,
    `exampleFamily_mem_tcpSolutionSet`, `example_isSparseSolution_iff`,
    `example_existsUnique_isSparseSolution`.

## Formalization notes

* In Example 3.1 (`main.tex:310`), the source writes `\mathcal{A} \in T_{3,2}` while listing
  third-coordinate entries (`a_{333} = 2`, etc.) and `q = (-1, 0, 1)^T \in \mathbb{R}^3`. With
  `q = (-1, 0, 1)^T`, `(𝒜 x(a)^2 + q)_3 = -2 + 1 = -1 < 0` for every `a ≥ 0`
  (`example_typo_not_feasible`); setting `q = (-1, 0, 2)^T` (`exampleQ`) yields
  `(𝒜 x(a)^2 + q)_3 = 0` for every `a ≥ 0` (`exampleFamily_mem_tcpSolutionSet`) and makes
  `(1, 0, 0)^T` the unique sparse solution (`example_isSparseSolution_iff`,
  `example_existsUnique_isSparseSolution`). See `Papers/arxiv_2304_11986/README.md`
  (`## Formalization Notes`).
-/

open Filter
open scoped Topology

namespace Papers.arxiv_2304_11986

/-! ### Private Helpers for `Z`-Tensor Monotonicity and Least Elements -/

section PrivateHelpers

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Off-diagonal nonpositivity of a `Z`-tensor reverses order under coordinatewise `0 ≤ w ≤ u`
whenever `w i = u i`, uniformly for every order `m : ℕ`. -/
private lemma zTensor_tensorMulVec_ge_of_le {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {w u : V → ℝ} (hw : ∀ j, 0 ≤ w j) (hwu : ∀ j, w j ≤ u j) {i : V} (hwi : w i = u i) :
    Complementarity.tensorMulVec A u i ≤ Complementarity.tensorMulVec A w i := by
  rw [tensorMulVec_eq_contract, tensorMulVec_eq_contract]
  cases m with
  | zero =>
    simp [Hypermatrix.contract_zero_order]
  | succ r =>
    simp only [Hypermatrix.contract_apply_succ]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    by_cases hall : ∀ j : Fin r, α j = i
    · have hprod : ∏ j : Fin r, u (α j) = ∏ j : Fin r, w (α j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [hall j, hwi]
      rw [hprod]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hentry : A (Fin.cons i α) ≤ 0 :=
        offDiag_nonpos_of_isZTensor hA (j := 0) (k := j₀.succ) (by simpa using hj₀.symm)
      have hprod : ∏ j : Fin r, w (α j) ≤ ∏ j : Fin r, u (α j) := by
        have hgen : ∀ s : Finset (Fin r), ∏ j ∈ s, w (α j) ≤ ∏ j ∈ s, u (α j) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp only [Finset.prod_insert ha]
            exact mul_le_mul (hwu (α a)) ih (Finset.prod_nonneg fun j _ ↦ hw (α j))
              ((hw (α a)).trans (hwu (α a)))
        exact hgen Finset.univ
      exact mul_le_mul_of_nonpos_left hprod hentry

/-- For a `Z`-tensor `A` of any order `m : ℕ`, `FEA(q, 𝒜)` is closed under pairwise componentwise
minimum. -/
private lemma zTensor_min_mem_tcpFeasibleSet {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {q u v : V → ℝ}
    (hu : u ∈ Complementarity.tcpFeasibleSet A q)
    (hv : v ∈ Complementarity.tcpFeasibleSet A q) :
    (fun i ↦ min (u i) (v i)) ∈ Complementarity.tcpFeasibleSet A q := by
  rw [Complementarity.mem_tcpFeasibleSet] at hu hv ⊢
  refine ⟨fun i ↦ le_min (hu.1 i) (hv.1 i), fun i ↦ ?_⟩
  rcases min_cases (u i) (v i) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · have hle :
        (Complementarity.tensorMulVec A u + q) i ≤
          (Complementarity.tensorMulVec A (fun j ↦ min (u j) (v j)) + q) i := by
      simp only [Pi.add_apply, add_le_add_iff_right]
      exact zTensor_tensorMulVec_ge_of_le hA (fun j ↦ le_min (hu.1 j) (hv.1 j))
        (fun j ↦ min_le_left _ _) hmin
    exact (hu.2 i).trans hle
  · have hle :
        (Complementarity.tensorMulVec A v + q) i ≤
          (Complementarity.tensorMulVec A (fun j ↦ min (u j) (v j)) + q) i := by
      simp only [Pi.add_apply, add_le_add_iff_right]
      exact zTensor_tensorMulVec_ge_of_le hA (fun j ↦ le_min (hu.1 j) (hv.1 j))
        (fun j ↦ min_le_right _ _) hmin
    exact (hv.2 i).trans hle

/-- Existence of a componentwise least element of `FEA(q, 𝒜)` for any `Z`-tensor `A` and any order
`m : ℕ`. -/
private lemma zTensor_exists_leastElement {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {q : V → ℝ}
    (hne : (Complementarity.tcpFeasibleSet A q).Nonempty) :
    ∃ u : V → ℝ, IsLeastElement (Complementarity.tcpFeasibleSet A q) u := by
  obtain ⟨u₀, hu₀⟩ := hne
  let box : Set (V → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc 0 (u₀ i)
  let K : Set (V → ℝ) := Complementarity.tcpFeasibleSet A q ∩ box
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
      (Complementarity.isClosed_tcpFeasibleSet A q)
  have hK_ne : K.Nonempty :=
    ⟨u₀, hu₀, Set.mem_univ_pi.mpr fun i ↦ ⟨(Complementarity.mem_tcpFeasibleSet.mp hu₀).1 i, le_rfl⟩⟩
  have hsum_cont : Continuous fun u : V → ℝ ↦ ∑ i : V, u i := by fun_prop
  obtain ⟨uStar, huStarK, hmin⟩ := hK_compact.exists_isMinOn hK_ne hsum_cont.continuousOn
  refine ⟨uStar, huStarK.1, fun v hv i ↦ ?_⟩
  let w : V → ℝ := fun j ↦ min (uStar j) (v j)
  have hw_feas : w ∈ Complementarity.tcpFeasibleSet A q :=
    zTensor_min_mem_tcpFeasibleSet hA huStarK.1 hv
  have huStar_nn : ∀ j, 0 ≤ uStar j := (Complementarity.mem_tcpFeasibleSet.mp huStarK.1).1
  have hv_nn : ∀ j, 0 ≤ v j := (Complementarity.mem_tcpFeasibleSet.mp hv).1
  have hw_box : w ∈ box := Set.mem_univ_pi.mpr fun j ↦
    ⟨le_min (huStar_nn j) (hv_nn j), (min_le_left _ _).trans (huStarK.2 j trivial).2⟩
  have hsum_le : ∑ j : V, uStar j ≤ ∑ j : V, w j := hmin ⟨hw_feas, hw_box⟩
  have hsum_eq : ∑ j : V, w j = ∑ j : V, uStar j :=
    le_antisymm (Finset.sum_le_sum fun j _ ↦ min_le_left _ _) hsum_le
  have hcoord : ∀ j ∈ Finset.univ, w j = uStar j :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ min_le_left (uStar j) (v j)).mp hsum_eq
  exact min_eq_left_iff.mp (hcoord i (Finset.mem_univ i))

/-- Any componentwise least element of `FEA(q, 𝒜)` for a `Z`-tensor `A` of any order `m : ℕ`
satisfies the complementarity condition and therefore belongs to `SOL(q, 𝒜)`. -/
private lemma zTensor_leastElement_mem_tcpSolutionSet {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {q u : V → ℝ} (hu : IsLeastElement (Complementarity.tcpFeasibleSet A q) u) :
    u ∈ Complementarity.tcpSolutionSet A q := by
  classical
  have hu_feas := Complementarity.mem_tcpFeasibleSet.mp hu.1
  rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff]
  refine ⟨hu_feas.1, hu_feas.2, fun i ↦ ?_⟩
  by_contra hne
  have hui_pos : 0 < u i := lt_of_le_of_ne (hu_feas.1 i) (left_ne_zero_of_mul hne).symm
  have hfi_pos : 0 < tcpMap A q u i :=
    lt_of_le_of_ne (hu_feas.2 i) (right_ne_zero_of_mul hne).symm
  let g : ℝ → V → ℝ := fun ε ↦ u - ε • Pi.single i 1
  have hg_cont : Continuous fun ε : ℝ ↦ tcpMap A q (g ε) i :=
    (continuous_apply i).comp ((continuous_tcpMap A q).comp
      (continuous_const.sub (continuous_id.smul continuous_const)))
  have hg_zero : 0 < tcpMap A q (g 0) i := by
    simpa [g] using hfi_pos
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < tcpMap A q (g ε) i :=
    hg_cont.continuousAt.eventually (Ioi_mem_nhds hg_zero)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := min (u i / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hui_pos) (half_pos hδ_pos)
  have hε_lt_u : ε < u i := (min_le_left _ _).trans_lt (half_lt_self hui_pos)
  have hε_ball : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  let u' : V → ℝ := g ε
  have hu'_nonneg : ∀ j, 0 ≤ u' j := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [u', g, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      linarith
    · simp [u', g, hji, hu_feas.1 j]
  have hu'_le_u : ∀ j, u' j ≤ u j := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [u', g, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      linarith
    · simp [u', g, hji]
  have hu'_feas : u' ∈ Complementarity.tcpFeasibleSet A q := by
    rw [Complementarity.mem_tcpFeasibleSet]
    refine ⟨hu'_nonneg, fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki
      exact (hδ_ball hε_ball).le
    · have huk : u' k = u k := by simp [u', g, hki]
      have hge :
          (Complementarity.tensorMulVec A u + q) k ≤ (Complementarity.tensorMulVec A u' + q) k := by
        simp only [Pi.add_apply, add_le_add_iff_right]
        exact zTensor_tensorMulVec_ge_of_le hA hu'_nonneg hu'_le_u huk
      exact (hu_feas.2 k).trans hge
  have hle_i : u i ≤ u' i := hu.2 u' hu'_feas i
  simp only [u', g, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hle_i
  linarith

/-- For a strong strictly semipositive tensor `A`, `tcpMap A q` is a `P`-map on the nonnegative
orthant `Complementarity.nonnegOrthant V`. -/
private lemma isPMapOn_of_isStrongStrictlySemipositiveTensor {A : Hypermatrix m V ℝ}
    (hA : IsStrongStrictlySemipositiveTensor A) (q : V → ℝ) :
    Complementarity.IsPMapOn (tcpMap A q) (Complementarity.nonnegOrthant V) := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := hA x y hx hy hxy
  exact ⟨i, by simpa [tcpMap_apply] using hi⟩

/-- For a strong strictly semipositive tensor `A` of order `m ≥ 2`, `Complementarity.tensorMulVec A`
is `d`-regular for the all-ones vector `d = fun _ ↦ 1`. -/
private lemma isDRegular_of_isStrongStrictlySemipositiveTensor {m : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : IsStrongStrictlySemipositiveTensor A) :
    Complementarity.IsDRegular (Complementarity.tensorMulVec A) (fun _ : V ↦ (1 : ℝ)) := by
  rw [Complementarity.isDRegular_iff]
  rintro x t ⟨hx_nn, hx_ne, ht, hpos, _⟩
  obtain ⟨i, hi⟩ := hA x 0 hx_nn (fun _ ↦ le_refl 0) hx_ne
  rw [Complementarity.tensorMulVec_zero_right hm A, Pi.zero_apply, sub_zero, sub_zero] at hi
  have hxi_pos : 0 < x i := lt_of_le_of_ne (hx_nn i) fun h0 ↦ by simp [← h0] at hi
  have hAx_pos : 0 < Complementarity.tensorMulVec A x i := pos_of_mul_pos_right hi (hx_nn i)
  have heq := hpos i hxi_pos
  simp only [mul_one] at heq
  linarith

end PrivateHelpers

public section

/-! ### `Z`-Tensor Least Element Theorem, Existence and Uniqueness of Sparse Solutions -/

section MainZTensorTheorems

variable {m : ℕ} {V : Type*} [Fintype V]

/-- If `A` is a `Z`-tensor of any order `m : ℕ` and `FEA(q, 𝒜)` is nonempty, then `FEA(q, 𝒜)` has
a unique componentwise least element `u*`, which also belongs to `SOL(q, 𝒜)`. -/
theorem zTensor_existsUnique_leastElement_and_sol {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {q : V → ℝ} (hne : (Complementarity.tcpFeasibleSet A q).Nonempty) :
    ∃! u : V → ℝ,
      IsLeastElement (Complementarity.tcpFeasibleSet A q) u ∧
        u ∈ Complementarity.tcpSolutionSet A q := by
  obtain ⟨u, hu⟩ := zTensor_exists_leastElement hA hne
  refine ⟨u, ⟨hu, zTensor_leastElement_mem_tcpSolutionSet hA hu⟩, ?_⟩
  rintro v ⟨hv, _⟩
  exact hv.eq hu

/-- Whenever `SOL(q, 𝒜)` is nonempty, `TCP(q, 𝒜)` admits a sparse solution (a solution minimizing
`‖u‖_0` over `SOL(q, 𝒜)`). -/
theorem exists_isSparseSolution {A : Hypermatrix m V ℝ} {q : V → ℝ}
    (hne : (Complementarity.tcpSolutionSet A q).Nonempty) :
    ∃ u : V → ℝ, IsSparseSolution A q u := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ u ∈ Complementarity.tcpSolutionSet A q, l0Norm u = k
  have hP : ∃ k, P k := by
    obtain ⟨u₀, hu₀⟩ := hne
    exact ⟨l0Norm u₀, u₀, hu₀, rfl⟩
  obtain ⟨uStar, huStar_sol, huStar_card⟩ := Nat.find_spec hP
  refine ⟨uStar, huStar_sol, fun v hv ↦ ?_⟩
  rw [huStar_card]
  exact Nat.find_min' hP ⟨v, hv, rfl⟩

/-- If `SOL(q, 𝒜)` is nonempty and has at most one element, then `TCP(q, 𝒜)` has a unique sparse
solution. -/
theorem unique_isSparseSolution_of_subsingleton {A : Hypermatrix m V ℝ} {q : V → ℝ}
    (hsub : (Complementarity.tcpSolutionSet A q).Subsingleton)
    (hne : (Complementarity.tcpSolutionSet A q).Nonempty) :
    ∃! u : V → ℝ, IsSparseSolution A q u := by
  obtain ⟨u, hu⟩ := exists_isSparseSolution hne
  exact ⟨u, hu, fun v hv ↦ hsub hv.1 hu.1⟩

/-- For a strong `P`-tensor `A`, `SOL(q, 𝒜)` has at most one element. -/
theorem strongPTensor_subsingleton_tcpSolutionSet {A : Hypermatrix m V ℝ}
    (hA : IsStrongPTensor A) (q : V → ℝ) :
    (Complementarity.tcpSolutionSet A q).Subsingleton := by
  rw [Complementarity.tcpSolutionSet_def]
  exact (hA.isPMapOn q (Complementarity.nonnegOrthant V)).subsingleton_ncpSolutionSet

/-- If `A` is a strong `P`-tensor and `SOL(q, 𝒜)` is nonempty, then `TCP(q, 𝒜)` has a unique sparse
solution. -/
theorem strongPTensor_existsUnique_isSparseSolution_of_nonempty {A : Hypermatrix m V ℝ}
    (hA : IsStrongPTensor A) {q : V → ℝ} (hne : (Complementarity.tcpSolutionSet A q).Nonempty) :
    ∃! u : V → ℝ, IsSparseSolution A q u :=
  unique_isSparseSolution_of_subsingleton (strongPTensor_subsingleton_tcpSolutionSet hA q) hne

/-- For any strong `P`-tensor `A` of order `m ≥ 2` and any `q`, `TCP(q, 𝒜)` admits a unique sparse
solution. -/
theorem strongPTensor_existsUnique_isSparseSolution {m : ℕ} (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : IsStrongPTensor A) (q : V → ℝ) :
    ∃! u : V → ℝ, IsSparseSolution A q u :=
  strongPTensor_existsUnique_isSparseSolution_of_nonempty hA
    (Complementarity.IsPTensor.nonempty_tcpSolutionSet hm (IsStrongPTensor.isPTensor hm hA) q)

/-- For a strong strictly semipositive tensor `A`, `SOL(q, 𝒜)` has at most one element. -/
theorem strongStrictlySemipositiveTensor_subsingleton_tcpSolutionSet {A : Hypermatrix m V ℝ}
    (hA : IsStrongStrictlySemipositiveTensor A) (q : V → ℝ) :
    (Complementarity.tcpSolutionSet A q).Subsingleton := by
  rw [Complementarity.tcpSolutionSet_def]
  exact (isPMapOn_of_isStrongStrictlySemipositiveTensor hA q).subsingleton_ncpSolutionSet

/-- If `A` is a strong strictly semipositive tensor and `SOL(q, 𝒜)` is nonempty, then `TCP(q, 𝒜)`
has a unique sparse solution. -/
theorem strongStrictlySemipositiveTensor_existsUnique_isSparseSolution_of_nonempty
    {A : Hypermatrix m V ℝ} (hA : IsStrongStrictlySemipositiveTensor A) {q : V → ℝ}
    (hne : (Complementarity.tcpSolutionSet A q).Nonempty) :
    ∃! u : V → ℝ, IsSparseSolution A q u :=
  unique_isSparseSolution_of_subsingleton
    (strongStrictlySemipositiveTensor_subsingleton_tcpSolutionSet hA q) hne

/-- For any strong strictly semipositive tensor `A` of order `m ≥ 2` and any `q`, `TCP(q, 𝒜)`
admits a unique sparse solution. -/
theorem strongStrictlySemipositiveTensor_existsUnique_isSparseSolution {m : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : IsStrongStrictlySemipositiveTensor A) (q : V → ℝ) :
    ∃! u : V → ℝ, IsSparseSolution A q u := by
  have hne : (Complementarity.tcpSolutionSet A q).Nonempty := by
    rw [Complementarity.tcpSolutionSet_def]
    have hshift : Complementarity.shiftedMap (tcpMap A q) = Complementarity.tensorMulVec A := by
      ext x i
      simp [Complementarity.shiftedMap_apply, Complementarity.tensorMulVec_zero_right hm A]
    have hα : (0 : ℝ) < (m : ℝ) - 1 := by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hhom :
        Complementarity.IsPosHomogeneousOfDeg (Complementarity.shiftedMap (tcpMap A q))
          ((m : ℝ) - 1) := by
      rw [hshift]
      exact Complementarity.isPosHomogeneousOfDeg_tensorMulVec (by omega) A
    have hreg :
        Complementarity.IsDRegular (Complementarity.shiftedMap (tcpMap A q))
          (fun _ : V ↦ (1 : ℝ)) := by
      rw [hshift]
      exact isDRegular_of_isStrongStrictlySemipositiveTensor hm hA
    exact Complementarity.nonempty_ncpSolutionSet_of_isDRegular
      (continuous_tcpMap A q).continuousOn hα hhom (fun _ ↦ zero_lt_one) hreg
  exact strongStrictlySemipositiveTensor_existsUnique_isSparseSolution_of_nonempty hA hne

/-- Let `A` be a `Z`-tensor of any order `m : ℕ` and `q ∈ ℝ^V`. Any componentwise least element `u`
of `FEA(q, 𝒜)` is a sparse solution of `TCP(q, 𝒜)`. -/
theorem zTensor_leastElement_isSparseSolution {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {q u : V → ℝ} (hu : IsLeastElement (Complementarity.tcpFeasibleSet A q) u) :
    IsSparseSolution A q u := by
  refine ⟨zTensor_leastElement_mem_tcpSolutionSet hA hu, fun v hv ↦ ?_⟩
  exact l0Norm_le_of_le_of_nonneg (Complementarity.mem_tcpFeasibleSet.mp hu.1).1
    (fun i ↦ hu.2 v (Complementarity.tcpSolutionSet_subset_tcpFeasibleSet A q hv) i)

end MainZTensorTheorems

/-! ### Explicit Cubic Tensor Example: Infinite Solution Set with Unique Sparse Solution -/

section Example31

/-- The `3 × 3 × 3` tensor `𝒜 ∈ T_{3,3}` indexed on `Fin 3` with nonzero entries
`a_{000} = 1`, `a_{111} = 3/2`, `a_{222} = 2`, `a_{020} = -3`, `a_{002} = 1`, `a_{022} = -1`,
`a_{200} = -2`, `a_{202} = 3`, `a_{220} = 1`. -/
noncomputable def exampleTensor : Hypermatrix 3 (Fin 3) ℝ := fun α ↦
  match α 0, α 1, α 2 with
  | 0, 0, 0 => 1
  | 1, 1, 1 => (3 / 2 : ℝ)
  | 2, 2, 2 => 2
  | 0, 2, 0 => -3
  | 0, 0, 2 => 1
  | 0, 2, 2 => -1
  | 2, 0, 0 => -2
  | 2, 0, 2 => 3
  | 2, 2, 0 => 1
  | _, _, _ => 0

/-- The offset vector `q = (-1, 0, 2)^T ∈ ℝ^3` yielding `(𝒜 x(a)^2 + q)_3 = 0` on the solution
family `exampleFamily`. -/
def exampleQ : Fin 3 → ℝ := ![-1, 0, 2]

/-- The source-printed offset vector `q = (-1, 0, 1)^T ∈ ℝ^3`. -/
def exampleQTypo : Fin 3 → ℝ := ![-1, 0, 1]

/-- The one-parameter family `x(a) = (a + √(2a^2 + 1), 0, a)^T` (`a ≥ 0`). -/
noncomputable def exampleFamily (a : ℝ) : Fin 3 → ℝ :=
  ![a + Real.sqrt (2 * a ^ 2 + 1), 0, a]

/-- Definitional expansion of `exampleQ`. -/
theorem exampleQ_def : exampleQ = ![-1, 0, 2] := by rfl

/-- Definitional expansion of `exampleQTypo`. -/
theorem exampleQTypo_def : exampleQTypo = ![-1, 0, 1] := by rfl

/-- Definitional expansion of `exampleFamily`. -/
theorem exampleFamily_def (a : ℝ) :
    exampleFamily a = ![a + Real.sqrt (2 * a ^ 2 + 1), 0, a] := by rfl

/-- Explicit contraction formula for `exampleTensor` on an arbitrary vector `u : Fin 3 → ℝ`. -/
private lemma exampleTensor_tensorMulVec (u : Fin 3 → ℝ) :
    Complementarity.tensorMulVec exampleTensor u =
      ![u 0 ^ 2 - 2 * u 0 * u 2 - u 2 ^ 2, (3 / 2 : ℝ) * u 1 ^ 2,
        -2 * (u 0 ^ 2 - 2 * u 0 * u 2 - u 2 ^ 2)] := by
  ext i
  rw [tensorMulVec_eq_contract, Hypermatrix.contract_apply_succ,
    ← Equiv.sum_comp Hypermatrix.equivCons, Fintype.sum_prod_type]
  have h1 : ∀ j : Fin 3,
      (∑ k : Fin 1 → Fin 3,
        exampleTensor (Fin.cons i (Hypermatrix.equivCons (j, k))) *
          ∏ l : Fin 2, u (Hypermatrix.equivCons (j, k) l)) =
      ∑ l : Fin 3, exampleTensor ![i, j, l] * (u j * u l) := by
    intro j
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 3)).symm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hidx : Fin.cons i (Hypermatrix.equivCons (j, (Equiv.funUnique (Fin 1) (Fin 3)).symm l)) =
        ![i, j, l] := by
      ext idx
      fin_cases idx <;> rfl
    rw [hidx, Fin.prod_univ_two]
    rfl
  simp_rw [h1]
  fin_cases i <;>
    (simp only [Fin.sum_univ_three, exampleTensor, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num; ring)

/-- Explicit contraction formula `Complementarity.tensorMulVec exampleTensor ![b, 0, a]`. -/
theorem exampleTensor_contract_family (b a : ℝ) :
    Complementarity.tensorMulVec exampleTensor ![b, 0, a] =
      ![b ^ 2 - 2 * a * b - a ^ 2, 0, -2 * (b ^ 2 - 2 * a * b - a ^ 2)] := by
  rw [exampleTensor_tensorMulVec]
  ext i
  fin_cases i <;> simp <;> ring

/-- With the source-printed `q = (-1, 0, 1)^T` (`exampleQTypo`), no vector `exampleFamily a`
(`a ≥ 0`) is feasible because `(𝒜 x(a)^2 + q)_3 = -2 + 1 = -1 < 0`. -/
theorem example_typo_not_feasible :
    ∀ a : ℝ, 0 ≤ a →
      exampleFamily a ∉ Complementarity.tcpFeasibleSet exampleTensor exampleQTypo := by
  intro a _ hfeas
  have h2 := (Complementarity.mem_tcpFeasibleSet.mp hfeas).2 2
  set b := a + Real.sqrt (2 * a ^ 2 + 1)
  have hquad : b ^ 2 - 2 * a * b - a ^ 2 = 1 := by
    have hsq : Real.sqrt (2 * a ^ 2 + 1) ^ 2 = 2 * a ^ 2 + 1 :=
      Real.sq_sqrt (by positivity)
    dsimp only [b]
    linear_combination hsq
  have hfam : exampleFamily a = ![b, 0, a] := rfl
  have hval : (Complementarity.tensorMulVec exampleTensor (exampleFamily a) + exampleQTypo) 2 =
      -1 := by
    rw [Pi.add_apply, hfam, exampleTensor_contract_family, hquad]
    simp [exampleQTypo]
    norm_num
  linarith

/-- For every `a ≥ 0`, `x(a) = (a + √(2a^2 + 1), 0, a)^T` belongs to
`SOL(exampleQ, exampleTensor)`. -/
theorem exampleFamily_mem_tcpSolutionSet :
    ∀ {a : ℝ}, 0 ≤ a → exampleFamily a ∈ Complementarity.tcpSolutionSet exampleTensor exampleQ := by
  intro a ha
  set b := a + Real.sqrt (2 * a ^ 2 + 1)
  have hquad : b ^ 2 - 2 * a * b - a ^ 2 = 1 := by
    have hsq : Real.sqrt (2 * a ^ 2 + 1) ^ 2 = 2 * a ^ 2 + 1 :=
      Real.sq_sqrt (by positivity)
    dsimp only [b]
    linear_combination hsq
  have hmap : Complementarity.tensorMulVec exampleTensor (exampleFamily a) + exampleQ = 0 := by
    ext i
    have hfam : exampleFamily a = ![b, 0, a] := rfl
    rw [Pi.add_apply, hfam, exampleTensor_contract_family, hquad]
    fin_cases i <;> simp [exampleQ]
  rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ by rw [congrFun hmap i]; rfl,
    fun i ↦ by rw [congrFun hmap i, Pi.zero_apply, mul_zero]⟩
  fin_cases i
  · dsimp [exampleFamily]
    positivity
  · simp [exampleFamily]
  · simpa [exampleFamily] using ha

/-- Characterization of all sparse solutions of `TCP(exampleQ, exampleTensor)`: a vector `u` is a
sparse solution if and only if `u = (1, 0, 0)^T`. -/
theorem example_isSparseSolution_iff :
    ∀ u : Fin 3 → ℝ, IsSparseSolution exampleTensor exampleQ u ↔ u = ![1, 0, 0] := by
  have hu0_eq : exampleFamily 0 = (![1, 0, 0] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [exampleFamily]
  have hu0_sol : (![1, 0, 0] : Fin 3 → ℝ) ∈ Complementarity.tcpSolutionSet exampleTensor exampleQ :=
    hu0_eq ▸ exampleFamily_mem_tcpSolutionSet le_rfl
  have hu0_l0 : l0Norm (![1, 0, 0] : Fin 3 → ℝ) = 1 := by
    classical
    rw [l0Norm_def]
    have hset : (Finset.univ.filter fun i : Fin 3 ↦ (![1, 0, 0] : Fin 3 → ℝ) i ≠ 0) = {0} := by
      ext i
      fin_cases i <;> simp
    rw [hset, Finset.card_singleton]
  have hsol_props : ∀ v ∈ Complementarity.tcpSolutionSet exampleTensor exampleQ,
      v 0 ^ 2 - 2 * v 0 * v 2 - v 2 ^ 2 = 1 ∧ v 1 = 0 ∧ v 0 ≠ 0 ∧ 1 ≤ l0Norm v := by
    classical
    intro v hv
    rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff] at hv
    have hmul := exampleTensor_tensorMulVec v
    have h0 : 0 ≤ (v 0 ^ 2 - 2 * v 0 * v 2 - v 2 ^ 2) + (-1) := by
      have := hv.2.1 0
      simpa [Pi.add_apply, hmul, exampleQ] using this
    have h2 : 0 ≤ -2 * (v 0 ^ 2 - 2 * v 0 * v 2 - v 2 ^ 2) + 2 := by
      have := hv.2.1 2
      simpa [Pi.add_apply, hmul, exampleQ] using this
    have hS : v 0 ^ 2 - 2 * v 0 * v 2 - v 2 ^ 2 = 1 := by linarith
    have hv1 : v 1 = 0 := by
      have h1 := hv.2.2 1
      simp only [Pi.add_apply, hmul, exampleQ, Matrix.cons_val_one, Matrix.cons_val_zero,
        add_zero] at h1
      have hpow : v 1 ^ 3 = 0 := by linarith
      exact pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp hpow
    have hv0 : v 0 ≠ 0 := by
      intro hz
      rw [hz] at hS
      nlinarith
    have hl0 : 1 ≤ l0Norm v := by
      rw [l0Norm_def]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hv0⟩⟩
    exact ⟨hS, hv1, hv0, hl0⟩
  intro u
  constructor
  · intro hu
    obtain ⟨hS, hu1, hu0, _⟩ := hsol_props u hu.1
    have hle1 : l0Norm u ≤ 1 := hu0_l0 ▸ hu.2 ![1, 0, 0] hu0_sol
    have hu2 : u 2 = 0 := by
      classical
      by_contra h2ne
      have hsub : ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i : Fin 3 ↦ u i ≠ 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hu0⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ 2, h2ne⟩
      have hcard : 2 ≤ l0Norm u := by
        rw [l0Norm_def]
        exact (Finset.card_pair (by decide : (0 : Fin 3) ≠ 2)).symm.trans_le
          (Finset.card_le_card hsub)
      omega
    have hu0_nn : 0 ≤ u 0 :=
      (Complementarity.isTCPSolution_iff.mp (Complementarity.mem_tcpSolutionSet.mp hu.1)).1 0
    have hu0_one : u 0 = 1 := by
      rw [hu2] at hS
      nlinarith
    ext i
    fin_cases i
    · simpa using hu0_one
    · simpa using hu1
    · simpa using hu2
  · rintro rfl
    refine ⟨hu0_sol, fun v hv ↦ ?_⟩
    rw [hu0_l0]
    exact (hsol_props v hv).2.2.2

/-- `u* = (1, 0, 0)^T` is the unique sparse solution of `TCP(exampleQ, exampleTensor)`. -/
theorem example_existsUnique_isSparseSolution :
    ∃! u : Fin 3 → ℝ, IsSparseSolution exampleTensor exampleQ u :=
  ⟨![1, 0, 0], (example_isSparseSolution_iff _).mpr rfl,
    fun u hu ↦ (example_isSparseSolution_iff u).mp hu⟩

end Example31

/-! ### Non-Vacuity Witnesses for Strong `P`-Tensors and Strong Strictly Semipositive Tensors -/

section StructuredTensorWitnesses

/-- The order-4 identity tensor on `Fin 2` is a strong `P`-tensor. -/
theorem isStrongPTensor_idTensor_four :
    IsStrongPTensor (Complementarity.idTensor 4 (Fin 2)) := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨i, ?_⟩
  rw [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4),
    Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4)]
  have hmono : StrictMono (fun r : ℝ ↦ r ^ 3) := (by decide : Odd 3).strictMono_pow
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hmono hlt))
  · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (hmono hgt))

/-- The order-3 identity tensor on `Fin 2` is a strong strictly semipositive tensor. -/
theorem isStrongStrictlySemipositiveTensor_idTensor_three :
    IsStrongStrictlySemipositiveTensor (Complementarity.idTensor 3 (Fin 2)) := by
  intro x y hx hy hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨i, ?_⟩
  rw [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 3),
    Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 3)]
  have hxi : 0 ≤ x i := hx i
  have hyi : 0 ≤ y i := hy i
  have hdiff : x i - y i ≠ 0 := sub_ne_zero.mpr hi
  have hsum : 0 < x i + y i := by
    rcases lt_or_gt_of_ne hi with hlt | hgt <;> linarith
  have hsq : 0 < (x i - y i) ^ 2 := sq_pos_of_ne_zero hdiff
  have hfac : (x i - y i) * (x i ^ (3 - 1) - y i ^ (3 - 1)) = (x i - y i) ^ 2 * (x i + y i) := by
    ring
  rw [hfac]
  exact mul_pos hsq hsum

/-- The order-3 identity tensor on `Fin 2` is not a strong `P`-tensor (showing that strong strictly
semipositive tensors strictly contain strong `P`-tensors). -/
theorem not_isStrongPTensor_idTensor_three :
    ¬ IsStrongPTensor (Complementarity.idTensor 3 (Fin 2)) := by
  intro hP
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ (![-1, 0] : Fin 2 → ℝ) := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  obtain ⟨i, hi⟩ := hP ![1, 0] ![-1, 0] hne
  rw [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 3),
    Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 3)] at hi
  fin_cases i <;> norm_num at hi

/-- Unconditional non-degenerate witness for `IsStrongPTensor` and its unique sparse solution
theorem (`strongPTensor_existsUnique_isSparseSolution`) on `Fin 2` of order `4` with nonzero
unique sparse solution `![1, 2]`. -/
theorem nonvacuity_strongPTensor_sparse :
    IsStrongPTensor (Complementarity.idTensor 4 (Fin 2)) ∧
      IsStrongStrictlySemipositiveTensor (Complementarity.idTensor 4 (Fin 2)) ∧
      (∃! u : Fin 2 → ℝ,
        IsSparseSolution (Complementarity.idTensor 4 (Fin 2)) ![-1, -8] u) ∧
      IsSparseSolution (Complementarity.idTensor 4 (Fin 2)) ![-1, -8] ![1, 2] := by
  have hP := isStrongPTensor_idTensor_four
  have hS := hP.isStrongStrictlySemipositiveTensor
  have huniq := strongPTensor_existsUnique_isSparseSolution (by decide : 2 ≤ 4) hP ![-1, -8]
  have hsol :
      (![1, 2] : Fin 2 → ℝ) ∈
        Complementarity.tcpSolutionSet (Complementarity.idTensor 4 (Fin 2)) ![-1, -8] := by
    rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4)]
    · fin_cases i <;> norm_num [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4)]
  have hsparse :
      IsSparseSolution (Complementarity.idTensor 4 (Fin 2)) ![-1, -8] ![1, 2] := by
    refine ⟨hsol, fun v hv ↦ ?_⟩
    have hsub := strongPTensor_subsingleton_tcpSolutionSet hP ![-1, -8]
    rw [hsub hsol hv]
  exact ⟨hP, hS, huniq, hsparse⟩

/-- Unconditional non-degenerate witness for `IsStrongStrictlySemipositiveTensor` (strictly outside
`IsStrongPTensor`) and its unique sparse solution theorem
(`strongStrictlySemipositiveTensor_existsUnique_isSparseSolution`) on `Fin 2` of order `3` with
nonzero unique sparse solution `![1, 2]`. -/
theorem nonvacuity_strongStrictlySemipositiveTensor_sparse :
    IsStrongStrictlySemipositiveTensor (Complementarity.idTensor 3 (Fin 2)) ∧
      ¬ IsStrongPTensor (Complementarity.idTensor 3 (Fin 2)) ∧
      (∃! u : Fin 2 → ℝ,
        IsSparseSolution (Complementarity.idTensor 3 (Fin 2)) ![-1, -4] u) ∧
      IsSparseSolution (Complementarity.idTensor 3 (Fin 2)) ![-1, -4] ![1, 2] := by
  have hS := isStrongStrictlySemipositiveTensor_idTensor_three
  have hnotP := not_isStrongPTensor_idTensor_three
  have huniq :=
    strongStrictlySemipositiveTensor_existsUnique_isSparseSolution (by decide : 2 ≤ 3) hS ![-1, -4]
  have hsol :
      (![1, 2] : Fin 2 → ℝ) ∈
        Complementarity.tcpSolutionSet (Complementarity.idTensor 3 (Fin 2)) ![-1, -4] := by
    rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 3)]
    · fin_cases i <;> norm_num [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 3)]
  have hsparse :
      IsSparseSolution (Complementarity.idTensor 3 (Fin 2)) ![-1, -4] ![1, 2] := by
    refine ⟨hsol, fun v hv ↦ ?_⟩
    have hsub := strongStrictlySemipositiveTensor_subsingleton_tcpSolutionSet hS ![-1, -4]
    rw [hsub hsol hv]
  exact ⟨hS, hnotP, huniq, hsparse⟩

end StructuredTensorWitnesses

end

end Papers.arxiv_2304_11986
