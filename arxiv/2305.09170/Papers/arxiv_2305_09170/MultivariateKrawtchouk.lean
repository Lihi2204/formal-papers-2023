module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.MultivariateKrawtchoukOps
public import Papers.arxiv_2305_09170.GeneralEigenpoly

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# General Multivariate Krawtchouk Eigenpolynomials, Orthogonality, and Scaling Limit

Formalizes the second half of Section 5 (`\label{RidefK}`, `Theorem \ref{theo:mainK}`,
completeness, and the `b → +∞` scaling limit from
`multivariateHahnPoly`) of Ryu Sasaki, "Multivariate Hahn polynomials and difference equations",
`arXiv:2305.09170v3`, under standard Lean axioms.

## Formalization Notes

* In `arXiv:2305.09170v3` (lines 1385–1387), `\widetilde{\mathcal H}_{Kj} \mathcal{R}_K^{(i)} = 0`
  is stated for `j > i`. Because `\mathcal{R}_K^{(i)}` includes factors up to `n - 1`, the actual
  eigenvalue is `(\sum_{k > s} m_k)(\sum_{j \ge s} a_j)`; see
  `krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_paper_disproof`.
* In `arXiv:2305.09170v3`, eq. `\label{HtieqK}` (`Theorem \ref{theo:mainK}`) states
  `\widetilde{\mathcal H}_{Ki} \mathcal{P}_{K\bm m} = |m| (\sum_{j=i}^n a_j) \mathcal{P}_{K\bm m}`
  for `i = 1, \ldots, n - 1`. Because `K_{m_0}` depends only on `|x|` and factors below `r = i - 1`
  are invariant under exchanges on `{j ≥ r}`, the actual eigenvalue of `\widetilde{\mathcal H}_{Kr}`
  on `\mathcal{P}_{K\bm m}` is `(\sum_{k > r} m_k)(\sum_{j \ge r} a_j)`; see
  `krawtchoukMinorDiffOp_multivariateKrawtchoukPoly_paper_disproof`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset Filter
open scoped Polynomial Topology

/-! ### 1. Shifted Bivariate Embedding and Degree Helpers -/

section Helpers

private lemma filter_lt_eq_le_succ {n : ℕ} (r : ℕ) :
    (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ) := by
  ext k; simp only [mem_filter, mem_univ, true_and]; omega
private lemma filter_succ_le_eq_gt {n r : ℕ} (hr : r < n) :
    (univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ)) =
      univ.filter fun k : Fin n ↦ (⟨r, hr⟩ : Fin n) < k := by
  ext k; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega
private lemma sum_filter_le_split {n : ℕ} (f : Fin n → ℝ) {r : ℕ} (hr : r + 1 ≤ n) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), f k =
      f ⟨r, by omega⟩ + ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)), f k := by
  set S := univ.filter fun k : Fin n ↦ r ≤ (k : ℕ); set j₀ : Fin n := ⟨r, by omega⟩
  have herase : S.erase j₀ = univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ) := by
    ext ⟨k, hk⟩; simp only [S, j₀, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.mk.injEq]
    omega
  rw [← Finset.add_sum_erase S f (mem_filter.mpr ⟨mem_univ j₀, le_rfl⟩), herase]
private lemma sum_filter_lt_eq_succ_add_tailDegSum {n : ℕ} (m : Fin n → ℕ) {r : ℕ}
    (hr : r + 1 < n) :
    (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) =
      (m ⟨r + 1, hr⟩ : ℝ) + tailDegSum m r := by
  rw [filter_lt_eq_le_succ, sum_filter_le_split (fun k : Fin n ↦ (m k : ℝ)) hr,
    ← filter_lt_eq_le_succ, ← tailDegSum_def]
private lemma erase_zero_eq_filter_pos {n : ℕ} [NeZero n] :
    (univ : Finset (Fin n)).erase 0 = univ.filter fun k : Fin n ↦ 0 < (k : ℕ) := by
  ext k; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq, Fin.ext_iff,
    Fin.val_zero]; omega
private lemma sum_univ_nat_eq_zero_add_filter {n : ℕ} [NeZero n] (m : Fin n → ℕ) :
    (∑ i : Fin n, m i) = m 0 + ∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), m k := by
  rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Fin n)), erase_zero_eq_filter_pos]

private noncomputable def shiftedEmbedBivK {n : ℕ} (j : Fin n) (d : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval ![X j, tailCoordPoly j - C d] p

private noncomputable def shiftedKrawBivFactor {n : ℕ} (a : Fin n → ℝ) (j : Fin n)
    (d : ℝ) (deg : ℕ) : MvPolynomial (Fin n) ℝ :=
  shiftedEmbedBivK j d (krawtchoukTypeTwoBivPoly (a j) (tailParamSum a j) deg)

private lemma eval_shiftedEmbedBivK {n : ℕ} (j : Fin n) (d : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    eval x (shiftedEmbedBivK j d p) = eval ![x j, eval x (tailCoordPoly j) - d] p :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext fun k ↦ by fin_cases k <;> simp :
    (MvPolynomial.aeval x).comp (MvPolynomial.aeval ![X j, tailCoordPoly j - C d]) =
      MvPolynomial.aeval ![x j, eval x (tailCoordPoly j) - d]) p

private lemma eval_tailCoordPoly_pos_self {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    eval (x + Pi.single j 1) (tailCoordPoly j) = eval x (tailCoordPoly j) := by
  simpa [eval_coordShiftPos, tailCoordPoly_def, subsetCoordPoly_def] using congrArg (eval x)
    (coordShiftPos_subsetCoordPoly_of_notMem (show j ∉ univ.filter fun r : Fin n ↦ j < r by simp))

private lemma eval_tailCoordPoly_neg_self {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    eval (x - Pi.single j 1) (tailCoordPoly j) = eval x (tailCoordPoly j) := by
  have h := congrArg (eval x) (coordShiftNeg_subsetCoordPoly_of_notMem
    (show j ∉ univ.filter fun r : Fin n ↦ j < r by simp))
  rw [eval_coordShiftNeg] at h; simp [tailCoordPoly_def]

private lemma eval_shiftedEmbedBivK_pos_gt {n : ℕ} {j k : Fin n} (hjk : j < k) (d : ℝ)
    (x : Fin n → ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    eval (x + Pi.single k 1) (shiftedEmbedBivK j d p) =
      eval ![x j, eval x (tailCoordPoly j) - d + 1] p := by
  have ht : eval (x + Pi.single k 1) (tailCoordPoly j) = eval x (tailCoordPoly j) + 1 := by
    simpa [eval_coordShiftPos, tailCoordPoly_def, subsetCoordPoly_def] using
      congrArg (eval x) (coordShiftPos_subsetCoordPoly_of_mem (mem_filter.mpr ⟨mem_univ k, hjk⟩))
  have hv : (![(x + Pi.single (M := fun _ ↦ ℝ) k 1) j, eval x (tailCoordPoly j) + 1 - d] :
      Fin 2 → ℝ) = ![x j, eval x (tailCoordPoly j) - d + 1] := by
    ext idx; fin_cases idx <;> simp [ne_of_lt hjk]; ring
  rw [eval_shiftedEmbedBivK, ht, hv]

private lemma eval_shiftedEmbedBivK_neg_gt {n : ℕ} {j k : Fin n} (hjk : j < k) (d : ℝ)
    (x : Fin n → ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    eval (x - Pi.single k 1) (shiftedEmbedBivK j d p) =
      eval ![x j, eval x (tailCoordPoly j) - d - 1] p := by
  have ht : eval (x - Pi.single k 1) (tailCoordPoly j) = eval x (tailCoordPoly j) - 1 := by
    have h := congrArg (eval x)
      (coordShiftNeg_subsetCoordPoly_of_mem (mem_filter.mpr ⟨mem_univ k, hjk⟩))
    rw [eval_coordShiftNeg] at h; simpa [tailCoordPoly_def, subsetCoordPoly_def] using h
  have hv : (![(x - Pi.single (M := fun _ ↦ ℝ) k 1) j, eval x (tailCoordPoly j) - 1 - d] :
      Fin 2 → ℝ) = ![x j, eval x (tailCoordPoly j) - d - 1] := by
    ext idx; fin_cases idx <;> simp [ne_of_lt hjk]; ring
  rw [eval_shiftedEmbedBivK, ht, hv]

private lemma totalDegree_shiftedEmbedBivK_le {n : ℕ} (j : Fin n) (d : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) : (shiftedEmbedBivK j d p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, shiftedEmbedBivK, map_sum]
  refine totalDegree_finsetSum_le fun e he ↦ ?_
  let f : Fin 2 → MvPolynomial (Fin n) ℝ := ![X j, tailCoordPoly j - C d]
  have hmp : MvPolynomial.aeval f (∏ k : Fin 2, (X k : MvPolynomial (Fin 2) ℝ) ^ e k) =
      ∏ k : Fin 2, MvPolynomial.aeval f ((X k : MvPolynomial (Fin 2) ℝ) ^ e k) :=
    map_prod (MvPolynomial.aeval f) _ univ
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, hmp, aeval_C, algebraMap_eq]
  set q : MvPolynomial (Fin n) ℝ := ∏ k : Fin 2, aeval f ((X k : MvPolynomial (Fin 2) ℝ) ^ e k)
  have hk_le : ∀ k : Fin 2, (aeval f (X k : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 := fun k ↦ by
    fin_cases k
    · simp only [aeval_X, f]; exact (totalDegree_X (R := ℝ) j).le
    · simp only [aeval_X, f]; rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [tailCoordPoly_def]
        exact totalDegree_finsetSum_le fun r _ ↦ (totalDegree_X (R := ℝ) r).le
      · rw [← map_neg C, totalDegree_C]; exact Nat.zero_le 1
  have hprod : q.totalDegree ≤ e.sum fun _ c ↦ c := by
    refine (totalDegree_finsetProd univ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [map_pow]; exact (totalDegree_pow _ _).trans (by nlinarith [hk_le k])
  exact ((by simpa [Algebra.smul_def] using totalDegree_smul_le (p.coeff e) q :
    (C (p.coeff e) * q).totalDegree ≤ q.totalDegree).trans hprod).trans (le_totalDegree he)

private lemma vars_shiftedEmbedBivK_subset {n : ℕ} (j : Fin n) (d : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    (shiftedEmbedBivK j d p).vars ⊆ univ.filter (fun k : Fin n ↦ j ≤ k) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [shiftedEmbedBivK, aeval_monomial, algebraMap_eq]
    refine (vars_mul _ _).trans (union_subset (by simp)
      ((vars_prod _).trans (biUnion_subset.mpr fun k _ ↦ (vars_pow _ _).trans ?_)))
    fin_cases k
    · simp
    · change (tailCoordPoly j - C d).vars ⊆ univ.filter (fun k : Fin n ↦ j ≤ k)
      rw [sub_eq_add_neg]
      refine (vars_add_subset _ _).trans (union_subset ?_ (by rw [← map_neg C, vars_C]; simp))
      rw [tailCoordPoly_def]
      refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun r hr v hv ↦ ?_)
      rw [vars_X, mem_singleton] at hv; subst hv
      simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact le_of_lt hr
  | add p q hp hq =>
    rw [shiftedEmbedBivK, map_add]; exact (vars_add_subset _ _).trans (union_subset hp hq)

private lemma coordShiftExch_shiftedEmbedBivK_of_lt_lt {n : ℕ} {j k l : Fin n}
    (hjk : j < k) (hjl : j < l) (d : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftExch k l (shiftedEmbedBivK j d p) = shiftedEmbedBivK j d p := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_coordShiftExch, eval_shiftedEmbedBivK, eval_shiftedEmbedBivK]
  have h0 : (x - Pi.single (M := fun _ ↦ ℝ) k 1 + Pi.single (M := fun _ ↦ ℝ) l 1) j = x j := by
    simp [ne_of_gt hjk, ne_of_gt hjl]
  have h1 : eval (x - Pi.single (M := fun _ ↦ ℝ) k 1 + Pi.single (M := fun _ ↦ ℝ) l 1)
      (tailCoordPoly j) = eval x (tailCoordPoly j) := by
    have heq := congrArg (eval x) (coordShiftExch_subsetCoordPoly_of_mem
      (mem_filter.mpr ⟨mem_univ k, hjk⟩) (mem_filter.mpr ⟨mem_univ l, hjl⟩))
    rw [show x - Pi.single (M := fun _ ↦ ℝ) k 1 + Pi.single (M := fun _ ↦ ℝ) l 1 =
      x + (Pi.single (M := fun _ ↦ ℝ) l 1 - Pi.single (M := fun _ ↦ ℝ) k 1) by abel]
    simpa [eval_coordShiftExch, tailCoordPoly_def, subsetCoordPoly_def] using heq
  rw [h0, h1]

end Helpers

/-! ### 2. Hierarchical Product `R_K^{(r)}`, Generalized Recursions, and Eigenvalues -/

section HierarchicalProductK

/-- Hierarchical product `R_K^{(r)}(x; a)` of shifted type-two Krawtchouk
eigenpolynomials over indices `r ≤ j` with `j + 1 < n`. -/
noncomputable def krawtchoukTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
    MvPolynomial.aeval ![X j.1, tailCoordPoly j.1 - C (tailDegSum m (j.1 : ℕ))]
      (krawtchoukTypeTwoBivPoly (a j.1) (tailParamSum a j.1)
        (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩))

theorem krawtchoukTypeTwoProd_def {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    krawtchoukTypeTwoProd a m r =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
        MvPolynomial.aeval ![X j.1, tailCoordPoly j.1 - C (tailDegSum m (j.1 : ℕ))]
          (krawtchoukTypeTwoBivPoly (a j.1) (tailParamSum a j.1)
            (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩)) := rfl

private noncomputable def prodFactorK {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (j : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  if hj : (j : ℕ) + 1 < n then
    shiftedKrawBivFactor a j (tailDegSum m (j : ℕ)) (m ⟨(j : ℕ) + 1, hj⟩)
  else 1

private lemma krawtchoukTypeTwoProd_eq_prod {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    krawtchoukTypeTwoProd a m r =
      ∏ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n), prodFactorK a m j := by
  rw [krawtchoukTypeTwoProd_def, ← Finset.prod_attach (univ.filter _) (prodFactorK a m)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp [prodFactorK, (mem_filter.mp j.2).2.2, shiftedKrawBivFactor, shiftedEmbedBivK]

/-- Above the top angular index (`n ≤ r + 1`), `krawtchoukTypeTwoProd a m r` reduces to `1`. -/
theorem krawtchoukTypeTwoProd_of_ge {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) {r : ℕ}
    (hr : n ≤ r + 1) : krawtchoukTypeTwoProd a m r = 1 := by
  rw [krawtchoukTypeTwoProd_eq_prod]
  exact Finset.prod_eq_one fun j hj ↦ by have h := (mem_filter.mp hj).2; omega

/-- Downward recurrence `R_K^{(r)} = P_{Km_{r+1}}^{(r)} R_K^{(r+1)}` for `r + 1 < n`. -/
theorem krawtchoukTypeTwoProd_eq_mul_succ {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) {r : ℕ}
    (hr : r + 1 < n) :
    krawtchoukTypeTwoProd a m r =
      MvPolynomial.aeval ![X ⟨r, by omega⟩, tailCoordPoly ⟨r, by omega⟩ - C (tailDegSum m r)]
          (krawtchoukTypeTwoBivPoly (a ⟨r, by omega⟩) (tailParamSum a ⟨r, by omega⟩)
            (m ⟨r + 1, hr⟩)) *
        krawtchoukTypeTwoProd a m (r + 1) := by
  rw [krawtchoukTypeTwoProd_eq_prod, krawtchoukTypeTwoProd_eq_prod]
  set S_r := univ.filter fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n
  set j₀ : Fin n := ⟨r, by omega⟩
  have herase : S_r.erase j₀ = univ.filter fun j : Fin n ↦ r + 1 ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n := by
    ext ⟨k, hk⟩; simp only [S_r, j₀, mem_erase, mem_filter, mem_univ, true_and, ne_eq,
      Fin.mk.injEq]; omega
  rw [← Finset.mul_prod_erase S_r (prodFactorK a m) (mem_filter.mpr ⟨mem_univ j₀, le_rfl, hr⟩),
    herase]
  dsimp only [j₀]; simp [prodFactorK, hr, shiftedKrawBivFactor, shiftedEmbedBivK]

private lemma krawtchoukTypeTwoProd_induction {n : ℕ} (P : ℕ → Prop)
    (hbase : ∀ r : ℕ, n ≤ r + 1 → P r)
    (hstep : ∀ r : ℕ, r + 1 < n → P (r + 1) → P r) (r : ℕ) : P r := by
  obtain ⟨k, hk⟩ : ∃ k, n ≤ r + k := ⟨n, by omega⟩
  induction k generalizing r with
  | zero => exact hbase r (by omega)
  | succ k ih =>
    by_cases hr : r + 1 < n
    · exact hstep r hr (ih (r + 1) (by omega))
    · exact hbase r (by omega)

/-- Pointwise evaluation of `krawtchoukTypeTwoProd a m r` at `x : Fin n → ℝ`. -/
theorem eval_krawtchoukTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) (x : Fin n → ℝ) :
    eval x (krawtchoukTypeTwoProd a m r) =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
        eval ![x j.1, eval x (tailCoordPoly j.1) - tailDegSum m (j.1 : ℕ)]
          (krawtchoukTypeTwoBivPoly (a j.1) (tailParamSum a j.1)
            (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩)) := by
  rw [krawtchoukTypeTwoProd_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ eval_shiftedEmbedBivK j.1 (tailDegSum m (j.1 : ℕ)) x _

/-- Every variable appearing in `krawtchoukTypeTwoProd a m r` has index at least `r`. -/
theorem vars_krawtchoukTypeTwoProd_subset {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    (krawtchoukTypeTwoProd a m r).vars ⊆ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)) := by
  induction r using krawtchoukTypeTwoProd_induction with
  | hbase r hr => rw [krawtchoukTypeTwoProd_of_ge a m hr]; simp
  | hstep r hr ih =>
    rw [krawtchoukTypeTwoProd_eq_mul_succ a m hr]
    refine (vars_mul _ _).trans (union_subset ?_ ?_)
    · exact (vars_shiftedEmbedBivK_subset ⟨r, by omega⟩ _ _).trans (fun k hk ↦ by
        simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hk ⊢; exact hk)
    · exact ih.trans (fun k hk ↦ by simp only [mem_filter, mem_univ, true_and] at hk ⊢; omega)

/-- Total-degree upper bound for `krawtchoukTypeTwoProd a m r`. -/
theorem totalDegree_krawtchoukTypeTwoProd_le {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    (krawtchoukTypeTwoProd a m r).totalDegree ≤
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), m k := by
  induction r using krawtchoukTypeTwoProd_induction with
  | hbase r hr => rw [krawtchoukTypeTwoProd_of_ge a m hr]; simp
  | hstep r hr ih =>
    rw [krawtchoukTypeTwoProd_eq_mul_succ a m hr]
    have h1 :
        (shiftedKrawBivFactor a ⟨r, by omega⟩ (tailDegSum m r) (m ⟨r + 1, hr⟩)).totalDegree ≤
          m ⟨r + 1, hr⟩ :=
      (totalDegree_shiftedEmbedBivK_le _ _ _).trans (totalDegree_krawtchoukTypeTwoBivPoly_le _ _ _)
    have hsum : (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), m k) =
        m ⟨r + 1, hr⟩ + ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 < (k : ℕ)), m k := by
      rw [filter_lt_eq_le_succ, filter_lt_eq_le_succ]
      set S := univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ); set j₁ : Fin n := ⟨r + 1, hr⟩
      have herase : S.erase j₁ = univ.filter fun k : Fin n ↦ r + 2 ≤ (k : ℕ) := by
        ext ⟨k, hk⟩; simp only [S, j₁, mem_erase, mem_filter, mem_univ, true_and, ne_eq,
          Fin.mk.injEq]; omega
      rw [← Finset.add_sum_erase S m (mem_filter.mpr ⟨mem_univ j₁, le_rfl⟩), herase]
    rw [hsum]; exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 ih)

/-- Generalized forward recursion for `R_K^{(r)}`. -/
theorem krawtchoukTypeTwoProd_forward_recursion {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) (m : Fin n → ℕ) (r : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        a k * eval (x + Pi.single k 1) (krawtchoukTypeTwoProd a m r) =
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), a k) *
        eval x (krawtchoukTypeTwoProd a m r) := by
  induction r using krawtchoukTypeTwoProd_induction generalizing x with
  | hbase r hr => rw [krawtchoukTypeTwoProd_of_ge a m hr]; simp
  | hstep r hr ih =>
    set i₀ : Fin n := ⟨r, by omega⟩; set d := tailDegSum m r; set m_lo := m ⟨r + 1, hr⟩
    set P_lo := shiftedKrawBivFactor a i₀ d m_lo; set R_hi := krawtchoukTypeTwoProd a m (r + 1)
    have hfilt := filter_succ_le_eq_gt (show r < n by omega)
    have hR0 : eval (x + Pi.single i₀ 1) R_hi = eval x R_hi := by
      rw [← eval_coordShiftPos, coordShiftPos_of_notMem_vars]; intro hv
      have h := (mem_filter.mp (vars_krawtchoukTypeTwoProd_subset a m (r + 1) hv)).2
      dsimp [i₀] at h; omega
    have hsum_hi :
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
            a k * eval (x + Pi.single k 1) (P_lo * R_hi) =
          eval ![x i₀, eval x (tailCoordPoly i₀) - d + 1]
              (krawtchoukTypeTwoBivPoly (a i₀) (tailParamSum a i₀) m_lo) *
            (tailParamSum a i₀ * eval x R_hi) := by
      have hterm : ∀ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
          a k * eval (x + Pi.single k 1) (P_lo * R_hi) =
            eval ![x i₀, eval x (tailCoordPoly i₀) - d + 1]
                (krawtchoukTypeTwoBivPoly (a i₀) (tailParamSum a i₀) m_lo) *
              (a k * eval (x + Pi.single k 1) R_hi) := fun k hk ↦ by
        dsimp only [P_lo, shiftedKrawBivFactor]
        rw [map_mul, eval_shiftedEmbedBivK_pos_gt (hfilt ▸ hk |> mem_filter.mp).2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih x, hfilt, ← tailParamSum_def]
    have hbiv := eval_krawtchoukTypeTwoBivPoly_forward_recursion (a i₀) (tailParamSum a i₀)
      (x i₀) (eval x (tailCoordPoly i₀) - d) m_lo (ha i₀)
    have ha_split : (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), a k) =
        a i₀ + tailParamSum a i₀ := by
      rw [sum_filter_le_split a (by omega)]; dsimp only [i₀]; rw [hfilt, ← tailParamSum_def]
    rw [krawtchoukTypeTwoProd_eq_mul_succ a m hr]
    change ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        a k * eval (x + Pi.single k 1) (P_lo * R_hi) =
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), a k) * eval x (P_lo * R_hi)
    rw [sum_filter_le_split _ (by omega), map_mul, map_mul, hR0, hsum_hi, ha_split]
    dsimp only [P_lo, shiftedKrawBivFactor]
    rw [eval_shiftedEmbedBivK, eval_tailCoordPoly_pos_self, eval_shiftedEmbedBivK]
    dsimp only [i₀]; simp only [Pi.add_apply, Pi.single_eq_same]
    linear_combination eval x R_hi * hbiv

/-- Generalized backward recursion for `R_K^{(r)}`. -/
theorem krawtchoukTypeTwoProd_backward_recursion {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (r : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        x k * eval (x - Pi.single k 1) (krawtchoukTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), x k) -
          ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
        eval x (krawtchoukTypeTwoProd a m r) := by
  induction r using krawtchoukTypeTwoProd_induction generalizing x with
  | hbase r hr =>
    rw [krawtchoukTypeTwoProd_of_ge a m hr]
    have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact Nat.not_lt.mpr (Nat.le_of_lt_succ (lt_of_lt_of_le k.2 hr))
    simp [hemp]
  | hstep r hr ih =>
    set i₀ : Fin n := ⟨r, by omega⟩; set d := tailDegSum m r; set m_lo := m ⟨r + 1, hr⟩
    set P_lo := shiftedKrawBivFactor a i₀ d m_lo; set R_hi := krawtchoukTypeTwoProd a m (r + 1)
    have hfilt := filter_succ_le_eq_gt (show r < n by omega)
    have hR0 : eval (x - Pi.single i₀ 1) R_hi = eval x R_hi := by
      rw [← eval_coordShiftNeg, coordShiftNeg_of_notMem_vars]; intro hv
      have h := (mem_filter.mp (vars_krawtchoukTypeTwoProd_subset a m (r + 1) hv)).2
      dsimp [i₀] at h; omega
    have hsum_hi :
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
            x k * eval (x - Pi.single k 1) (P_lo * R_hi) =
          eval ![x i₀, eval x (tailCoordPoly i₀) - d - 1]
              (krawtchoukTypeTwoBivPoly (a i₀) (tailParamSum a i₀) m_lo) *
            ((eval x (tailCoordPoly i₀) - d) * eval x R_hi) := by
      have hterm : ∀ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
          x k * eval (x - Pi.single k 1) (P_lo * R_hi) =
            eval ![x i₀, eval x (tailCoordPoly i₀) - d - 1]
                (krawtchoukTypeTwoBivPoly (a i₀) (tailParamSum a i₀) m_lo) *
              (x k * eval (x - Pi.single k 1) R_hi) := fun k hk ↦ by
        dsimp only [P_lo, shiftedKrawBivFactor]
        rw [map_mul, eval_shiftedEmbedBivK_neg_gt (hfilt ▸ hk |> mem_filter.mp).2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih x]; congr 2; dsimp only [d]
      rw [hfilt, ← eval_tailCoordPoly, tailDegSum_def, filter_lt_eq_le_succ]
    have hbiv := eval_krawtchoukTypeTwoBivPoly_backward_recursion (a i₀) (tailParamSum a i₀)
      (x i₀) (eval x (tailCoordPoly i₀) - d) m_lo
    have hx_split : (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), x k) =
        x i₀ + eval x (tailCoordPoly i₀) := by
      rw [sum_filter_le_split x (by omega)]; dsimp only [i₀]; rw [hfilt, ← eval_tailCoordPoly]
    rw [krawtchoukTypeTwoProd_eq_mul_succ a m hr]
    change ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        x k * eval (x - Pi.single k 1) (P_lo * R_hi) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), x k) -
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) * eval x (P_lo * R_hi)
    rw [sum_filter_le_split _ (by omega), map_mul, map_mul, hR0, hsum_hi,
      sum_filter_lt_eq_succ_add_tailDegSum m hr, hx_split]
    dsimp only [P_lo, shiftedKrawBivFactor]
    rw [eval_shiftedEmbedBivK, eval_tailCoordPoly_neg_self, eval_shiftedEmbedBivK]
    have hsing : (x - Pi.single (M := fun _ ↦ ℝ) i₀ 1) i₀ = x i₀ - 1 := by simp
    rw [hsing]; linear_combination eval x R_hi * hbiv

private lemma sum_forward_diff_krawProd {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) (m : Fin n → ℕ) (r : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        a k * (eval x (krawtchoukTypeTwoProd a m r) -
          eval (x + Pi.single k 1) (krawtchoukTypeTwoProd a m r)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    krawtchoukTypeTwoProd_forward_recursion ha]; ring

private lemma sum_backward_diff_krawProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (r : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        x k * (eval x (krawtchoukTypeTwoProd a m r) -
          eval (x - Pi.single k 1) (krawtchoukTypeTwoProd a m r)) =
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
        eval x (krawtchoukTypeTwoProd a m r) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    krawtchoukTypeTwoProd_backward_recursion]; ring

private lemma krawtchoukMinorDiffOp_pred_mul_of_rec {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) {r : ℕ} (hr : r + 1 < n)
    (R : MvPolynomial (Fin n) ℝ) (d : ℝ) (m_lo : ℕ)
    (hvars : ∀ k ∈ R.vars, r + 1 ≤ (k : ℕ))
    (heig : krawtchoukMinorDiffOp a (r + 1) R =
      (d * ∑ j ∈ univ.filter (fun j : Fin n ↦ r + 1 ≤ (j : ℕ)), a j) • R)
    (hfor : ∀ x : Fin n → ℝ,
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
        a k * eval (x + Pi.single k 1) R =
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)), a k) * eval x R)
    (hback : ∀ x : Fin n → ℝ,
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
        x k * eval (x - Pi.single k 1) R =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)), x k) - d) * eval x R) :
    let iPrev : Fin n := ⟨r, by omega⟩
    let P_lo := shiftedKrawBivFactor a iPrev d m_lo
    krawtchoukMinorDiffOp a r (R * P_lo) =
      (((m_lo : ℝ) + d) *
        ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j) • (R * P_lo) := by
  intro iPrev P_lo
  set S_r := univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)
  set S_hi := univ.filter fun j : Fin n ↦ r + 1 ≤ (j : ℕ)
  have hiPrev_mem : iPrev ∈ S_r := by simp [S_r, iPrev]
  have hSr_erase : S_r.erase iPrev = S_hi := by
    ext ⟨k, hk⟩; simp only [S_r, S_hi, iPrev, mem_erase, mem_filter, mem_univ, true_and, ne_eq,
      Fin.mk.injEq]; omega
  have hiPrev_not_R : iPrev ∉ R.vars := fun hv ↦ by
    have hvr := hvars iPrev hv; dsimp [iPrev] at hvr; omega
  have hsplit_op :
      krawtchoukMinorDiffOp a r (R * P_lo) =
        krawtchoukMinorDiffOp a (r + 1) R * P_lo +
          ∑ k ∈ S_hi, X iPrev * C (a k) *
            (R * P_lo - coordShiftPos k R * coordShiftExch iPrev k P_lo) +
          ∑ j ∈ S_hi, X j * C (a iPrev) *
            (R * P_lo - coordShiftNeg j R * coordShiftExch j iPrev P_lo) := by
    rw [krawtchoukMinorDiffOp_def, krawtchoukSubsetExchangeOp_apply,
      ← Finset.add_sum_erase S_r _ hiPrev_mem, hSr_erase, krawtchoukMinorDiffOp_def,
      krawtchoukSubsetExchangeOp_apply]
    have hhi_sum :
        ∑ j ∈ S_hi, ∑ k ∈ S_r.erase j,
            X j * C (a k) * (R * P_lo - coordShiftExch j k (R * P_lo)) =
          (∑ j ∈ S_hi, ∑ k ∈ S_hi.erase j,
              X j * C (a k) * (R - coordShiftExch j k R)) * P_lo +
            ∑ j ∈ S_hi, X j * C (a iPrev) *
              (R * P_lo - coordShiftNeg j R * coordShiftExch j iPrev P_lo) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : iPrev ≠ j := fun h ↦ by
        have hjr := (mem_filter.mp hj).2; rw [← h] at hjr; dsimp [iPrev] at hjr; omega
      have herase2 : (S_r.erase j).erase iPrev = S_hi.erase j := by
        ext ⟨k, hk⟩; simp only [S_r, S_hi, iPrev, mem_erase, mem_filter, mem_univ, true_and, ne_eq,
          Fin.mk.injEq]; omega
      rw [← Finset.add_sum_erase (S_r.erase j) _
        (mem_erase.mpr ⟨hj_ne, mem_filter.mpr ⟨mem_univ iPrev, le_rfl⟩⟩), herase2, add_comm,
        Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hj' : iPrev < j := Nat.lt_of_succ_le (mem_filter.mp hj).2
        have hk' : iPrev < k := Nat.lt_of_succ_le (mem_filter.mp (mem_erase.mp hk).2).2
        dsimp only [P_lo, shiftedKrawBivFactor]
        rw [map_mul, coordShiftExch_shiftedEmbedBivK_of_lt_lt hj' hk' d _]; ring
      · rw [map_mul, coordShiftExch_eq_comp', coordShiftPos_of_notMem_vars hiPrev_not_R]
    rw [hhi_sum]
    have hprev_sum :
        ∑ k ∈ S_hi, X iPrev * C (a k) * (R * P_lo - coordShiftExch iPrev k (R * P_lo)) =
          ∑ k ∈ S_hi, X iPrev * C (a k) *
            (R * P_lo - coordShiftPos k R * coordShiftExch iPrev k P_lo) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [map_mul, coordShiftExch_eq_comp, coordShiftNeg_of_notMem_vars hiPrev_not_R]
    rw [hprev_sum]; ring
  refine MvPolynomial.funext fun x ↦ ?_
  rw [hsplit_op, heig]
  set Q := krawtchoukTypeTwoBivPoly (a iPrev) (tailParamSum a iPrev) m_lo
  set x0 := x iPrev; set a0 := a iPrev
  set y := eval x (tailCoordPoly iPrev); set β0 := tailParamSum a iPrev
  have hfilt : S_hi = univ.filter fun k : Fin n ↦ iPrev < k := filter_succ_le_eq_gt (by omega)
  have hy_eq : ∑ k ∈ S_hi, x k = y := by dsimp only [y]; rw [hfilt, eval_tailCoordPoly]
  have hβ_eq : ∑ k ∈ S_hi, a k = β0 := by dsimp only [β0]; rw [hfilt, tailParamSum_def]
  have hPlo_x : eval x P_lo = eval ![x0, y - d] Q := eval_shiftedEmbedBivK iPrev d x Q
  have hPlo_prev_hi : ∀ k ∈ S_hi,
      eval x (coordShiftExch iPrev k P_lo) = eval ![x0 - 1, y - d + 1] Q := fun k hk ↦ by
    have hik : iPrev < k := Nat.lt_of_succ_le (mem_filter.mp hk).2
    rw [coordShiftExch_eq_comp', eval_coordShiftNeg, eval_coordShiftPos]
    dsimp only [P_lo, shiftedKrawBivFactor]
    rw [eval_shiftedEmbedBivK_pos_gt hik, eval_tailCoordPoly_neg_self]; dsimp only [y, Q]; simp [x0]
  have hPlo_hi_prev : ∀ j ∈ S_hi,
      eval x (coordShiftExch j iPrev P_lo) = eval ![x0 + 1, y - d - 1] Q := fun j hj ↦ by
    have hij : iPrev < j := Nat.lt_of_succ_le (mem_filter.mp hj).2
    rw [coordShiftExch_eq_comp, eval_coordShiftPos, eval_coordShiftNeg]
    dsimp only [P_lo, shiftedKrawBivFactor]
    rw [eval_shiftedEmbedBivK_neg_gt hij, eval_tailCoordPoly_pos_self]; dsimp only [y, Q]; simp [x0]
  have hsum1 :
      eval x (∑ k ∈ S_hi, X iPrev * C (a k) *
        (R * P_lo - coordShiftPos k R * coordShiftExch iPrev k P_lo)) =
      eval x R * (x0 * β0 * eval ![x0, y - d] Q - x0 * β0 * eval ![x0 - 1, y - d + 1] Q) := by
    rw [map_sum]
    have ht : ∀ k ∈ S_hi,
        eval x (X iPrev * C (a k) *
          (R * P_lo - coordShiftPos k R * coordShiftExch iPrev k P_lo)) =
        x0 * eval ![x0, y - d] Q * (a k * eval x R) -
          x0 * eval ![x0 - 1, y - d + 1] Q * (a k * eval (x + Pi.single k 1) R) :=
      fun k hk ↦ by
        simp only [map_mul, map_sub, eval_X, eval_C, eval_coordShiftPos, hPlo_x,
          hPlo_prev_hi k hk]; dsimp only [x0]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, hfor x, hβ_eq]; ring
  have hsum2 :
      eval x (∑ j ∈ S_hi, X j * C a0 *
        (R * P_lo - coordShiftNeg j R * coordShiftExch j iPrev P_lo)) =
      eval x R * (y * a0 * eval ![x0, y - d] Q - (y - d) * a0 * eval ![x0 + 1, y - d - 1] Q) := by
    rw [map_sum]
    have ht : ∀ j ∈ S_hi,
        eval x (X j * C a0 *
          (R * P_lo - coordShiftNeg j R * coordShiftExch j iPrev P_lo)) =
        a0 * eval ![x0, y - d] Q * (x j * eval x R) -
          a0 * eval ![x0 + 1, y - d - 1] Q * (x j * eval (x - Pi.single j 1) R) :=
      fun j hj ↦ by
        simp only [map_mul, map_sub, eval_X, eval_C, eval_coordShiftNeg, hPlo_x,
          hPlo_hi_prev j hj]; dsimp only [x0, a0]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, hy_eq, hback x, hy_eq]; ring
  have hbiv_eig :
      x0 * β0 * (eval ![x0, y - d] Q - eval ![x0 - 1, y - d + 1] Q) +
        (y - d) * a0 * (eval ![x0, y - d] Q - eval ![x0 + 1, y - d - 1] Q) =
      ((m_lo : ℝ) * (a0 + β0)) * eval ![x0, y - d] Q := by
    have h := congrArg (eval ![x0, y - d])
      (krawtchoukReducedBivDiffOp_krawtchoukTypeTwoBivPoly a0 β0 m_lo (ha iPrev))
    simp only [krawtchoukReducedBivDiffOp_apply, map_add, map_mul, map_sub, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, eval_bivShift, Algebra.smul_def,
      algebraMap_eq] at h
    convert h using 2
  have hSr_sum : ∑ j ∈ S_r, a j = a0 + β0 := by
    rw [← Finset.add_sum_erase S_r a hiPrev_mem, hSr_erase, hβ_eq]
  simp only [map_add, map_mul, Algebra.smul_def, algebraMap_eq, eval_C, hsum1, hsum2, hPlo_x,
    hβ_eq, hSr_sum]
  linear_combination eval x R * hbiv_eig

/-- Eigenrelation for `krawtchoukMinorDiffOp a r` acting on
`krawtchoukTypeTwoProd a m r`. -/
theorem krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_self {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) (m : Fin n → ℕ) (r : ℕ) :
    krawtchoukMinorDiffOp a r (krawtchoukTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j) •
        krawtchoukTypeTwoProd a m r := by
  induction r using krawtchoukTypeTwoProd_induction with
  | hbase r hr =>
    have hC0 : krawtchoukMinorDiffOp a r (C 1) = 0 := by
      rw [krawtchoukMinorDiffOp_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
    have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact Nat.not_lt.mpr (Nat.le_of_lt_succ (lt_of_lt_of_le k.2 hr))
    rw [krawtchoukTypeTwoProd_of_ge a m hr, ← C.map_one, hC0]; simp [hemp]
  | hstep r hr ih =>
    have hd : tailDegSum m r = ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 < (k : ℕ)), (m k : ℝ) :=
      rfl
    have hvars : ∀ k ∈ (krawtchoukTypeTwoProd a m (r + 1)).vars, r + 1 ≤ (k : ℕ) := fun k hk ↦
      (mem_filter.mp (vars_krawtchoukTypeTwoProd_subset a m (r + 1) hk)).2
    have hmain := krawtchoukMinorDiffOp_pred_mul_of_rec ha hr (krawtchoukTypeTwoProd a m (r + 1))
      (tailDegSum m r) (m ⟨r + 1, hr⟩) hvars (hd ▸ ih)
      (krawtchoukTypeTwoProd_forward_recursion ha m (r + 1))
      (hd ▸ krawtchoukTypeTwoProd_backward_recursion a m (r + 1))
    have hprod : krawtchoukTypeTwoProd a m r =
        krawtchoukTypeTwoProd a m (r + 1) *
          shiftedKrawBivFactor a ⟨r, by omega⟩ (tailDegSum m r) (m ⟨r + 1, hr⟩) := by
      rw [krawtchoukTypeTwoProd_eq_mul_succ a m hr, mul_comm]; rfl
    rw [hprod, sum_filter_lt_eq_succ_add_tailDegSum m hr]; exact hmain

/-- Eigenrelation for `krawtchoukMinorDiffOp a s` acting on `krawtchoukTypeTwoProd a m r` when
`s ≤ r`. -/
theorem krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_of_le {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) (m : Fin n → ℕ) {r s : ℕ} (hsr : s ≤ r) :
    krawtchoukMinorDiffOp a s (krawtchoukTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)), a j) •
        krawtchoukTypeTwoProd a m r := by
  set R := krawtchoukTypeTwoProd a m r
  set M := univ.filter fun k : Fin n ↦ s ≤ (k : ℕ) ∧ (k : ℕ) < r
  set S_r := univ.filter fun k : Fin n ↦ r ≤ (k : ℕ)
  set D := ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)
  have hdisj : Disjoint M S_r := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
  have hunion : M ∪ S_r = univ.filter fun k : Fin n ↦ s ≤ (k : ℕ) := by
    ext k; simp only [M, S_r, mem_union, mem_filter, mem_univ, true_and]; omega
  have hnotM : ∀ k ∈ M, k ∉ R.vars := fun k hk hv ↦ by
    have h1 := (mem_filter.mp (vars_krawtchoukTypeTwoProd_subset a m r hv)).2
    have h2 := (mem_filter.mp hk).2.2; omega
  have hdiff : krawtchoukMinorDiffOp a s R - krawtchoukMinorDiffOp a r R =
      (D * ∑ k ∈ M, a k) • R := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_sub, krawtchoukMinorDiffOp_def, krawtchoukSubsetExchangeOp_apply,
      krawtchoukMinorDiffOp_def, krawtchoukSubsetExchangeOp_apply, ← hunion,
      Finset.sum_union hdisj]
    have hM_sum :
        ∑ j ∈ M, ∑ k ∈ (M ∪ S_r).erase j, X j * C (a k) * (R - coordShiftExch j k R) =
          ∑ j ∈ M, ∑ k ∈ S_r, X j * C (a k) * (R - coordShiftPos k R) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjS : j ∉ S_r := Finset.disjoint_left.mp hdisj hj
      have herase : (M ∪ S_r).erase j = M.erase j ∪ S_r := by
        ext k; by_cases hkj : k = j <;> simp [hkj, hjS]
      rw [herase, Finset.sum_union (hdisj.mono_left (Finset.erase_subset ..)),
        Finset.sum_eq_zero fun k hk ↦ by
          rw [coordShiftExch_of_notMem_vars (hnotM j hj) (hnotM k (mem_of_mem_erase hk)),
            sub_self, mul_zero], zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [coordShiftExch_eq_comp, coordShiftNeg_of_notMem_vars (hnotM j hj)]
    have hS_sum :
        ∑ j ∈ S_r, ∑ k ∈ (M ∪ S_r).erase j, X j * C (a k) * (R - coordShiftExch j k R) =
          (∑ j ∈ S_r, ∑ k ∈ S_r.erase j, X j * C (a k) * (R - coordShiftExch j k R)) +
            ∑ j ∈ S_r, ∑ k ∈ M, X j * C (a k) * (R - coordShiftNeg j R) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j ∉ M := Finset.disjoint_right.mp hdisj hj
      have herase : (M ∪ S_r).erase j = M ∪ S_r.erase j := by
        ext k; by_cases hkj : k = j <;> simp [hkj, hjM]
      rw [herase, Finset.sum_union (hdisj.mono_right (Finset.erase_subset ..)), add_comm]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [coordShiftExch_eq_comp', coordShiftPos_of_notMem_vars (hnotM k hk)]
    rw [hM_sum, hS_sum]
    simp only [map_add, map_sub, map_sum, map_mul, eval_X, eval_C, eval_coordShiftPos,
      eval_coordShiftNeg, Algebra.smul_def, algebraMap_eq]
    have h1 : ∑ j ∈ M, ∑ k ∈ S_r, x j * a k * (eval x R - eval (x + Pi.single k 1) R) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [mul_assoc, ← Finset.mul_sum]; rw [sum_forward_diff_krawProd ha, mul_zero]
    have h2 : ∑ j ∈ S_r, ∑ k ∈ M, x j * a k * (eval x R - eval (x - Pi.single j 1) R) =
          (∑ k ∈ M, a k) * (D * eval x R) := by
      rw [Finset.sum_comm]
      have hb : ∀ k ∈ M, ∑ j ∈ S_r, x j * a k * (eval x R - eval (x - Pi.single j 1) R) =
          a k * (D * eval x R) := fun k _ ↦ by
        have hc : ∀ j ∈ S_r, x j * a k * (eval x R - eval (x - Pi.single j 1) R) =
            a k * (x j * (eval x R - eval (x - Pi.single j 1) R)) := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sum_backward_diff_krawProd]
      rw [Finset.sum_congr rfl hb, ← Finset.sum_mul]
    rw [h1, h2]; ring
  rw [eq_add_of_sub_eq hdiff, krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_self ha, ← add_smul]
  congr 1
  have ha_split : (∑ k ∈ M, a k) + (∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j) =
      ∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)), a j := by
    rw [← hunion, Finset.sum_union hdisj]
  linear_combination D * ha_split

/-- Eigenrelation for `krawtchoukMinorDiffOp a s` acting on `krawtchoukTypeTwoProd a m r` when
`r ≤ s`. -/
theorem krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_of_le_op {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) (m : Fin n → ℕ) {r s : ℕ} (hrs : r ≤ s) :
    krawtchoukMinorDiffOp a s (krawtchoukTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ s < (k : ℕ)), (m k : ℝ)) *
          ∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)), a j) •
        krawtchoukTypeTwoProd a m r := by
  have hfac : ∃ Q : MvPolynomial (Fin n) ℝ,
      krawtchoukTypeTwoProd a m r = Q * krawtchoukTypeTwoProd a m s ∧
        ∀ u v : Fin n, s ≤ (u : ℕ) → s ≤ (v : ℕ) → coordShiftExch u v Q = Q := by
    induction s, hrs using Nat.le_induction with
    | base => exact ⟨1, by simp, fun _ _ _ _ ↦ map_one _⟩
    | succ s hrs ih =>
      rcases ih with ⟨Q, hQ_eq, hQ_inv⟩
      by_cases hs : s + 1 < n
      · refine ⟨Q * shiftedKrawBivFactor a ⟨s, by omega⟩ (tailDegSum m s) (m ⟨s + 1, hs⟩),
          by rw [hQ_eq, krawtchoukTypeTwoProd_eq_mul_succ a m hs, mul_assoc]; rfl,
          fun u v hu hv ↦ by
            dsimp only [shiftedKrawBivFactor]
            rw [map_mul, hQ_inv u v (by omega) (by omega),
              coordShiftExch_shiftedEmbedBivK_of_lt_lt
                (show (⟨s, by omega⟩ : Fin n) < u by simp only [Fin.lt_def]; omega)
                (show (⟨s, by omega⟩ : Fin n) < v by simp only [Fin.lt_def]; omega)]⟩
      · refine ⟨Q, ?_, fun u v hu hv ↦ hQ_inv u v (by omega) (by omega)⟩
        rw [hQ_eq, krawtchoukTypeTwoProd_of_ge a m (by omega),
          krawtchoukTypeTwoProd_of_ge a m (by omega)]
  rcases hfac with ⟨Q, hQ_eq, hQ_inv⟩
  conv_lhs => rw [hQ_eq, krawtchoukMinorDiffOp_apply]
  have hop :
      (∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)),
        ∑ k ∈ univ.filter (fun k : Fin n ↦ s ≤ (k : ℕ) ∧ k ≠ j),
          X j * C (a k) * (Q * krawtchoukTypeTwoProd a m s -
            coordShiftExch j k (Q * krawtchoukTypeTwoProd a m s))) =
      Q * krawtchoukMinorDiffOp a s (krawtchoukTypeTwoProd a m s) := by
    rw [krawtchoukMinorDiffOp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_mul, hQ_inv j k (mem_filter.mp hj).2 (mem_filter.mp hk).2.1]; ring
  rw [hop, krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_self ha, mul_smul_comm, ← hQ_eq]

/-- Concrete counterexample showing that the literal zero eigenvalue `\widetilde{\mathcal H}_{Kj}
\mathcal{R}_K^{(i)} = 0` (`j > i`) written in `arXiv:2305.09170v3` (lines 1385–1387) fails for
`n = 3`, `a = ![1, 1, 1]`, `m = ![0, 0, 1]`, `r = 0`, `s = 1`. -/
theorem krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_paper_disproof :
    let a : Fin 3 → ℝ := ![1, 1, 1]
    let m : Fin 3 → ℕ := ![0, 0, 1]
    krawtchoukMinorDiffOp a 1 (krawtchoukTypeTwoProd a m 0) ≠ 0 := by
  intro a m heq
  have ha : ∀ j : Fin 3, a j ≠ 0 := fun j ↦ by fin_cases j <;> simp [a]
  rw [krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_of_le_op ha m (Nat.zero_le 1)] at heq
  have heval := congrArg (eval (![0, 0, 1] : Fin 3 → ℝ)) heq
  rw [map_zero] at heval
  have hR0 : eval (![0, 0, 1] : Fin 3 → ℝ) (krawtchoukTypeTwoProd a m 0) = -1 := by
    rw [krawtchoukTypeTwoProd_eq_mul_succ a m (by decide), map_mul,
      krawtchoukTypeTwoProd_eq_mul_succ a m (by decide), map_mul,
      krawtchoukTypeTwoProd_of_ge a m (by decide), map_one, mul_one,
      show m ⟨1, by decide⟩ = 0 from rfl, krawtchoukTypeTwoBivPoly_zero, map_one, map_one, one_mul,
      show m ⟨2, by decide⟩ = 1 from rfl]
    change eval (![0, 0, 1] : Fin 3 → ℝ) (shiftedEmbedBivK ⟨1, by decide⟩ (tailDegSum m 1) _) = -1
    have ht1 : tailDegSum m 1 = 0 := by
      rw [tailDegSum_def, Finset.sum_filter, Fin.sum_univ_three]; simp
    have tc1 : eval (![0, 0, 1] : Fin 3 → ℝ) (tailCoordPoly ⟨1, by decide⟩) = 1 := by
      rw [eval_tailCoordPoly, Finset.sum_filter, Fin.sum_univ_three]; simp
    rw [eval_shiftedEmbedBivK, ht1, tc1, sub_zero, krawtchoukTypeTwoBivPoly_one]
    simp
  have hsum_m : (∑ k ∈ univ.filter (fun k : Fin 3 ↦ 1 < (k : ℕ)), (m k : ℝ)) = 1 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]; simp [m]
  have hsum_a : (∑ j ∈ univ.filter (fun j : Fin 3 ↦ 1 ≤ (j : ℕ)), a j) = 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]; simp [a]; norm_num
  simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, hR0, hsum_m, hsum_a] at heval
  norm_num at heval

/-- Eigenrelation for `krawtchoukTotalDiffOp a N` acting on `krawtchoukTypeTwoProd a m r`. -/
theorem krawtchoukTotalDiffOp_krawtchoukTypeTwoProd {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) (N : ℝ) (m : Fin n → ℕ) (r : ℕ) :
    krawtchoukTotalDiffOp a N (krawtchoukTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          (∑ j : Fin n, a j + 1)) •
        krawtchoukTypeTwoProd a m r := by
  set R := krawtchoukTypeTwoProd a m r
  set L := univ.filter fun j : Fin n ↦ (j : ℕ) < r
  set S_r := univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)
  have hdisj : Disjoint L S_r := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
  have hunion : L ∪ S_r = univ := by
    ext j; simp only [L, S_r, mem_union, mem_filter, mem_univ, true_and]
    exact iff_true_intro (lt_or_ge (j : ℕ) r)
  have hbd : krawtchoukBirthDeathDiffOp a N R =
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) • R := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [krawtchoukBirthDeathDiffOp_apply, ← hunion, Finset.sum_union hdisj,
      Finset.sum_union hdisj]
    have hL1 : ∑ j ∈ L, (C N - totalCoordPoly n) * C (a j) * (R - coordShiftPos j R) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj_not : j ∉ R.vars := fun hv ↦ by
          have h1 := (mem_filter.mp (vars_krawtchoukTypeTwoProd_subset a m r hv)).2
          have h2 := (mem_filter.mp hj).2; omega
        rw [coordShiftPos_of_notMem_vars hj_not]; ring
    have hL2 : ∑ j ∈ L, X j * (R - coordShiftNeg j R) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj_not : j ∉ R.vars := fun hv ↦ by
          have h1 := (mem_filter.mp (vars_krawtchoukTypeTwoProd_subset a m r hv)).2
          have h2 := (mem_filter.mp hj).2; omega
        rw [coordShiftNeg_of_notMem_vars hj_not]; ring
    rw [hL1, hL2, zero_add, zero_add]
    simp only [map_add, map_sum, map_mul, map_sub, eval_C, eval_X, eval_totalCoordPoly,
      eval_coordShiftPos, eval_coordShiftNeg, Algebra.smul_def, algebraMap_eq]
    have h1 : ∑ j ∈ S_r, (N - ∑ i : Fin n, x i) * a j *
        (eval x R - eval (x + Pi.single j 1) R) = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum]; rw [sum_forward_diff_krawProd ha, mul_zero]
    rw [h1, zero_add, sum_backward_diff_krawProd, hunion]
  rw [krawtchoukTotalDiffOp_apply, hbd,
    krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_of_le ha m (Nat.zero_le r), ← add_smul]
  have huniv : (univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = univ := by ext j; simp
  rw [huniv]; congr 1; ring

end HierarchicalProductK

/-! ### 3. General Multivariate Krawtchouk Polynomials (`Theorem \ref{theo:mainK}`) -/

section MainTheoremK

/-- **Main Theorem**: the general multivariate Krawtchouk eigenpolynomial
`\mathcal{P}_{K\bm m}(\bm x; \bm a, N)` combining `R_K^{(1)}` with the shifted radial
single-variable Krawtchouk polynomial `K_{m_0}`. -/
noncomputable def multivariateKrawtchoukPoly {n : ℕ} [NeZero n] (a : Fin n → ℝ) (N : ℝ)
    (m : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  krawtchoukTypeTwoProd a m 0 *
    Polynomial.aeval (totalCoordPoly n - C (higherDegSum m))
      (sasakiKrawtchoukPoly ((∑ i : Fin n, a i) / (∑ i : Fin n, a i + 1))
        (N - higherDegSum m) (m 0))

theorem multivariateKrawtchoukPoly_def {n : ℕ} [NeZero n] (a : Fin n → ℝ) (N : ℝ)
    (m : Fin n → ℕ) :
    multivariateKrawtchoukPoly a N m =
      krawtchoukTypeTwoProd a m 0 *
        Polynomial.aeval (totalCoordPoly n - C (higherDegSum m))
          (sasakiKrawtchoukPoly ((∑ i : Fin n, a i) / (∑ i : Fin n, a i + 1))
            (N - higherDegSum m) (m 0)) := rfl

private lemma algHom_radial_factor_k {n : ℕ}
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) (d : ℝ) (p : ℝ[X])
    (hq : φ (totalCoordPoly n - C d) = q) :
    φ (Polynomial.aeval (totalCoordPoly n - C d) p) = Polynomial.aeval q p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [map_mul, map_pow, AlgHom.commutes, hq]
private lemma eval_radial_factor_k {n : ℕ} (d : ℝ) (p : ℝ[X]) (x : Fin n → ℝ) :
    eval x (Polynomial.aeval (totalCoordPoly n - C d) p) = p.eval (∑ i : Fin n, x i - d) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (eval x).comp (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ :=
    RingHom.ext fun r ↦ eval_C r
  rw [hcomp]; simp [eval_totalCoordPoly]
private lemma krawtchoukMinorDiffOp_mul_radial {n : ℕ} (a : Fin n → ℝ) (r : ℕ)
    (R : MvPolynomial (Fin n) ℝ) (d : ℝ) (p : ℝ[X]) :
    krawtchoukMinorDiffOp a r (R * Polynomial.aeval (totalCoordPoly n - C d) p) =
      krawtchoukMinorDiffOp a r R * Polynomial.aeval (totalCoordPoly n - C d) p := by
  rw [krawtchoukMinorDiffOp_apply, krawtchoukMinorDiffOp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinv : coordShiftExch j k (Polynomial.aeval (totalCoordPoly n - C d) p) =
      Polynomial.aeval (totalCoordPoly n - C d) p :=
    algHom_radial_factor_k (coordShiftExch j k).toAlgHom _ d p (by simp)
  rw [map_mul, hinv]; ring

/-- **Main Theorem**: explicit pointwise hypergeometric expansion of
`multivariateKrawtchoukPoly a N m`. -/
theorem eval_multivariateKrawtchoukPoly {n : ℕ} [NeZero n] (a : Fin n → ℝ) (N : ℝ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) :
    eval x (multivariateKrawtchoukPoly a N m) =
      (∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 < n)).attach,
        ∑ k ∈ range (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩ + 1),
          (-1 : ℝ) ^ k * ((m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩).choose k : ℝ) *
            (tailParamSum a j.1 / a j.1) ^ k *
            (ascPochhammer ℝ k).eval (-x j.1) *
            (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩ - k)).eval
              (-(∑ r ∈ univ.filter (fun r : Fin n ↦ j.1 < r), x r -
                tailDegSum m (j.1 : ℕ)))) *
        Hypergeometric.terminatingGeneralized (m 0)
          ![-(m 0 : ℝ), -(∑ i : Fin n, x i - higherDegSum m)]
          ![-(N - higherDegSum m)]
          ((∑ i : Fin n, a i) / (∑ i : Fin n, a i + 1))⁻¹ := by
  rw [multivariateKrawtchoukPoly_def, map_mul, eval_krawtchoukTypeTwoProd, eval_radial_factor_k,
    eval_sasakiKrawtchoukPoly_eq_terminatingGeneralized]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp j.2).2.2⟩⟩)
    (fun _ _ ↦ mem_attach _ _) (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ j.1, Nat.zero_le _, (mem_filter.mp j.2).2⟩⟩,
      mem_attach _ _, rfl⟩) fun j _ ↦ ?_
  rw [eval_krawtchoukTypeTwoBivPoly, eval_tailCoordPoly]

/-- Total-degree upper bound `(multivariateKrawtchoukPoly a N m).totalDegree ≤ ∑ i : Fin n, m i`. -/
theorem totalDegree_multivariateKrawtchoukPoly_le {n : ℕ} [NeZero n] (a : Fin n → ℝ) (N : ℝ)
    (m : Fin n → ℕ) :
    (multivariateKrawtchoukPoly a N m).totalDegree ≤ ∑ i : Fin n, m i := by
  rw [multivariateKrawtchoukPoly_def, sum_univ_nat_eq_zero_add_filter, Nat.add_comm (m 0)]
  set p := sasakiKrawtchoukPoly ((∑ i : Fin n, a i) / (∑ i : Fin n, a i + 1))
    (N - higherDegSum m) (m 0)
  have hlin : (totalCoordPoly n - C (higherDegSum m)).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalCoordPoly_def]
      exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X (R := ℝ) i).le
    · rw [← map_neg C, totalDegree_C]; exact Nat.zero_le 1
  have h2 : (Polynomial.aeval (totalCoordPoly n - C (higherDegSum m)) p).totalDegree ≤ m 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (totalDegree_finsetSum_le (d := p.natDegree) fun k hk ↦ ?_).trans
      (natDegree_sasakiKrawtchoukPoly_le _ _ (m 0))
    calc (C (p.coeff k) * (totalCoordPoly n - C (higherDegSum m)) ^ k).totalDegree
        ≤ 0 + k * (totalCoordPoly n - C (higherDegSum m)).totalDegree :=
          (totalDegree_mul _ _).trans (add_le_add (by simp) (totalDegree_pow _ k))
      _ ≤ p.natDegree := by nlinarith [Polynomial.le_natDegree_of_mem_supp k hk]
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_krawtchoukTypeTwoProd_le a m 0) h2)

/-- Every general multivariate Krawtchouk polynomial with `m ∈ simplexLattice n M` lies in
`MvPolynomial.restrictTotalDegree (Fin n) ℝ M`. -/
theorem multivariateKrawtchoukPoly_mem_restrictTotalDegree {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (N : ℝ) {m : Fin n → ℕ} {M : ℕ} (hm : m ∈ simplexLattice n M) :
    multivariateKrawtchoukPoly a N m ∈ restrictTotalDegree (Fin n) ℝ M :=
  (mem_restrictTotalDegree (Fin n) M _).mpr
    ((totalDegree_multivariateKrawtchoukPoly_le a N m).trans (mem_simplexLattice.mp hm))

/-- **Main Theorem** under nonvanishing parameters: `multivariateKrawtchoukPoly`
is an eigenpolynomial of `krawtchoukTotalDiffOp a N` with eigenvalue `|m|(|a| + 1)`. -/
theorem krawtchoukTotalDiffOp_multivariateKrawtchoukPoly_of_ne_zero {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} (ha : ∀ i : Fin n, a i ≠ 0) (N : ℝ) (m : Fin n → ℕ)
    (hA : ∑ i : Fin n, a i ≠ 0) (h1A : 1 + ∑ i : Fin n, a i ≠ 0)
    (hN : (ascPochhammer ℝ (m 0)).eval (-(N - higherDegSum m)) ≠ 0) :
    krawtchoukTotalDiffOp a N (multivariateKrawtchoukPoly a N m) =
      (((∑ i : Fin n, m i : ℕ) : ℝ) * (∑ i : Fin n, a i + 1)) •
        multivariateKrawtchoukPoly a N m := by
  set R := krawtchoukTypeTwoProd a m 0; set d := higherDegSum m
  set A := ∑ i : Fin n, a i
  have hp_eq : A / (A + 1) = A / (1 + A) := by ring
  set p := sasakiKrawtchoukPoly (A / (A + 1)) (N - d) (m 0)
  set ψ := Polynomial.aeval (totalCoordPoly n - C d) p
  have hminor : krawtchoukMinorDiffOp a 0 (R * ψ) = (d * A) • (R * ψ) := by
    rw [krawtchoukMinorDiffOp_mul_radial,
      krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_self ha, smul_mul_assoc]
    have huniv : (univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = univ := by ext j; simp
    rw [show (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), (m k : ℝ)) = d from rfl, huniv]
  have hbd : krawtchoukBirthDeathDiffOp a N (R * ψ) =
      ((m 0 : ℝ) * (A + 1) + d) • (R * ψ) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [krawtchoukBirthDeathDiffOp_apply]
    set S := ∑ i : Fin n, x i
    have hψ_x : eval x ψ = p.eval (S - d) := eval_radial_factor_k d p x
    have hψ_pos : ∀ j : Fin n, eval (x + Pi.single j 1) ψ = p.eval (S - d + 1) := fun j ↦ by
      rw [← eval_coordShiftPos]
      have halg := algHom_radial_factor_k (coordShiftPos j).toAlgHom
        (totalCoordPoly n - C (d - 1)) d p (by simp [map_sub]; ring)
      change eval x ((coordShiftPos j).toAlgHom (Polynomial.aeval (totalCoordPoly n - C d) p)) = _
      rw [halg, eval_radial_factor_k]; congr 1; ring
    have hψ_neg : ∀ j : Fin n, eval (x - Pi.single j 1) ψ = p.eval (S - d - 1) := fun j ↦ by
      rw [← eval_coordShiftNeg]
      have halg := algHom_radial_factor_k (coordShiftNeg j).toAlgHom
        (totalCoordPoly n - C (d + 1)) d p (by simp [map_add]; ring)
      change eval x ((coordShiftNeg j).toAlgHom (Polynomial.aeval (totalCoordPoly n - C d) p)) = _
      rw [halg, eval_radial_factor_k]; congr 1; ring
    have hfor0 := krawtchoukTypeTwoProd_forward_recursion ha m 0 x
    have hback0 := krawtchoukTypeTwoProd_backward_recursion a m 0 x
    have huniv0 : (univ.filter fun k : Fin n ↦ 0 ≤ (k : ℕ)) = univ := by ext k; simp
    have hd0 : (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), (m k : ℝ)) = d := rfl
    rw [huniv0] at hfor0; rw [huniv0, hd0] at hback0
    have hsum_birth :
        ∑ j : Fin n, (N - S) * a j *
            (eval x R * p.eval (S - d) - eval (x + Pi.single j 1) R * p.eval (S - d + 1)) =
          (N - S) * A * (p.eval (S - d) - p.eval (S - d + 1)) * eval x R := by
      have ht : ∀ j ∈ (univ : Finset (Fin n)), (N - S) * a j *
          (eval x R * p.eval (S - d) - eval (x + Pi.single j 1) R * p.eval (S - d + 1)) =
          (N - S) * p.eval (S - d) * (a j * eval x R) -
            (N - S) * p.eval (S - d + 1) * (a j * eval (x + Pi.single j 1) R) :=
        fun j _ ↦ by ring
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_mul, hfor0]; dsimp only [S, R, A]; ring
    have hsum_death :
        ∑ j : Fin n, x j *
            (eval x R * p.eval (S - d) - eval (x - Pi.single j 1) R * p.eval (S - d - 1)) =
          (S * p.eval (S - d) - (S - d) * p.eval (S - d - 1)) * eval x R := by
      have ht : ∀ j ∈ (univ : Finset (Fin n)), x j *
          (eval x R * p.eval (S - d) - eval (x - Pi.single j 1) R * p.eval (S - d - 1)) =
          p.eval (S - d) * (x j * eval x R) -
            p.eval (S - d - 1) * (x j * eval (x - Pi.single j 1) R) := fun j _ ↦ by ring
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_mul, hback0]; dsimp only [S, R]; ring
    have huni := congrArg (fun q : ℝ[X] ↦ q.eval (S - d))
      (sasakiKrawtchoukPoly_diffEq A A (N - d) (m 0) hA h1A hN)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_one, ← hp_eq] at huni
    simp only [map_add, map_sum, map_sub, map_mul, eval_C, eval_X, eval_totalCoordPoly,
      eval_coordShiftPos, eval_coordShiftNeg, hψ_x, hψ_pos, hψ_neg, Algebra.smul_def,
      algebraMap_eq]
    rw [show (∑ r : Fin n, x r) = S from rfl, hsum_birth, hsum_death]
    change _ = ((m 0 : ℝ) * (A + 1) + d) * (eval x R * p.eval (S - d))
    linear_combination eval x R * huni
  rw [multivariateKrawtchoukPoly_def, krawtchoukTotalDiffOp_apply, hbd, hminor, ← add_smul]
  congr 1
  have hm_sum : ((∑ i : Fin n, m i : ℕ) : ℝ) = (m 0 : ℝ) + d := by
    dsimp only [d]; rw [Nat.cast_sum, ← Finset.add_sum_erase univ _ (mem_univ (0 : Fin n)),
      erase_zero_eq_filter_pos, higherDegSum_def]
  rw [hm_sum]; ring

/-- **Main Theorem**: for positive parameters `∀ i, 0 < a i` and
`m ∈ simplexLattice n N_nat`, `multivariateKrawtchoukPoly a (N_nat : ℝ) m` is an eigenpolynomial of
`krawtchoukTotalDiffOp a (N_nat : ℝ)` with eigenvalue `|m|(|a| + 1)`. -/
theorem krawtchoukTotalDiffOp_multivariateKrawtchoukPoly {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {N_nat : ℕ} {m : Fin n → ℕ} (ha : ∀ i, 0 < a i) (hm : m ∈ simplexLattice n N_nat) :
    krawtchoukTotalDiffOp a (N_nat : ℝ) (multivariateKrawtchoukPoly a (N_nat : ℝ) m) =
      (((∑ i : Fin n, m i : ℕ) : ℝ) * (∑ i : Fin n, a i + 1)) •
        multivariateKrawtchoukPoly a (N_nat : ℝ) m := by
  have ha_sum_pos : 0 < ∑ i : Fin n, a i := Finset.sum_pos (fun i _ ↦ ha i) ⟨0, mem_univ 0⟩
  set k_hi := ∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), m k
  have hm_le : m 0 + k_hi ≤ N_nat := by
    rw [← sum_univ_nat_eq_zero_add_filter]; exact mem_simplexLattice.mp hm
  have hk_cast : higherDegSum m = (k_hi : ℝ) := by rw [higherDegSum_def, Nat.cast_sum]
  have hN_sub : (N_nat : ℝ) - higherDegSum m = ((N_nat - k_hi : ℕ) : ℝ) := by
    rw [hk_cast, Nat.cast_sub (by omega)]
  have hN_poch : (ascPochhammer ℝ (m 0)).eval (-((N_nat : ℝ) - higherDegSum m)) ≠ 0 := by
    rw [hN_sub]; intro h0; rw [ascPochhammer_eval_eq_zero_iff] at h0
    rcases h0 with ⟨j, hjm, hj⟩
    have h2 : N_nat - k_hi = j := Nat.cast_injective (by linarith : ((N_nat - k_hi : ℕ) : ℝ) = j)
    omega
  exact krawtchoukTotalDiffOp_multivariateKrawtchoukPoly_of_ne_zero (fun i ↦ (ha i).ne')
    (N_nat : ℝ) m ha_sum_pos.ne' (by linarith) hN_poch

/-- **Main Theorem (sharp form of `\label{HtieqK}`)**: for every nested exchange operator
`krawtchoukMinorDiffOp a r` (`r = i - 1` for `i = 1, \ldots, n - 1`),
`multivariateKrawtchoukPoly a N m` has eigenvalue `(\sum_{k > r} m_k)(\sum_{j \ge r} a_j)`. -/
theorem krawtchoukMinorDiffOp_multivariateKrawtchoukPoly {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (N : ℝ) (m : Fin n → ℕ) (r : ℕ) :
    krawtchoukMinorDiffOp a r (multivariateKrawtchoukPoly a N m) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j) •
        multivariateKrawtchoukPoly a N m := by
  rw [multivariateKrawtchoukPoly_def, krawtchoukMinorDiffOp_mul_radial,
    krawtchoukMinorDiffOp_krawtchoukTypeTwoProd_of_le_op ha m (Nat.zero_le r), smul_mul_assoc]

/-- Concrete counterexample showing that the literal eigenvalue formula
`|m|(\sum_{j=i}^n a_j)` written in eq. `\label{HtieqK}` of `arXiv:2305.09170v3` fails
for `n = 2`, `a = ![1, 1]`, `N = 2`, `m = ![1, 0]` (`r = 0`, i.e. `i = 1`). -/
theorem krawtchoukMinorDiffOp_multivariateKrawtchoukPoly_paper_disproof :
    let a : Fin 2 → ℝ := ![1, 1]
    let m : Fin 2 → ℕ := ![1, 0]
    krawtchoukMinorDiffOp a 0 (multivariateKrawtchoukPoly a 2 m) ≠
      (((∑ i : Fin 2, m i : ℕ) : ℝ) *
          ∑ j ∈ univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1), a j) •
        multivariateKrawtchoukPoly a 2 m := by
  intro a m heq
  have ha_ne : ∀ i : Fin 2, a i ≠ 0 := fun i ↦ by fin_cases i <;> simp [a]
  have hd : higherDegSum m = 0 := by
    rw [higherDegSum_def, Finset.sum_filter, Fin.sum_univ_two]; simp [m]
  have hzero : krawtchoukMinorDiffOp a 0 (multivariateKrawtchoukPoly a 2 m) = 0 := by
    rw [krawtchoukMinorDiffOp_multivariateKrawtchoukPoly ha_ne,
      show (∑ k ∈ univ.filter (fun k : Fin 2 ↦ 0 < (k : ℕ)), (m k : ℝ)) = higherDegSum m from rfl,
      hd, zero_mul, zero_smul]
  have heval := congrArg (eval ![0, 0]) (hzero.symm.trans heq)
  rw [map_zero] at heval
  have hP0 : eval (![0, 0] : Fin 2 → ℝ) (multivariateKrawtchoukPoly a 2 m) = 1 := by
    rw [multivariateKrawtchoukPoly_def, map_mul, eval_radial_factor_k,
      krawtchoukTypeTwoProd_eq_mul_succ a m (by decide), map_mul,
      krawtchoukTypeTwoProd_of_ge a m (by decide), map_one, mul_one,
      show m ⟨1, by decide⟩ = 0 from rfl, krawtchoukTypeTwoBivPoly_zero, map_one, map_one]
    simp [hd]
  have hsum_m : ((∑ i : Fin 2, m i : ℕ) : ℝ) = 1 := by rw [Fin.sum_univ_two]; simp [m]
  have hsum_a : ∑ j ∈ univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1), a j = 2 := by
    have huniv : (univ.filter fun j : Fin 2 ↦ 0 ≤ j.1) = univ := by ext j; simp
    rw [huniv, Fin.sum_univ_two]; simp [a]; norm_num
  simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, hP0, hsum_m, hsum_a] at heval
  norm_num at heval

end MainTheoremK

/-! ### 4. Joint Eigenvalue Injectivity, Orthogonality, and Completeness -/

section OrthogonalityAndCompletenessK

/-- Joint spectrum `(λ_T(m), (λ_r(m))_{r : Fin n})` of `krawtchoukTotalDiffOp` and
`krawtchoukMinorDiffOp a r.1` on degree tuple `m : Fin n → ℕ`. -/
def krawtchoukJointEigenvalues {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) : ℝ × (Fin n → ℝ) :=
  (((∑ i : Fin n, m i : ℕ) : ℝ) * (∑ i : Fin n, a i + 1), fun r : Fin n ↦
    ((∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m k : ℕ) : ℝ) *
      ∑ j ∈ univ.filter (fun j : Fin n ↦ r.1 ≤ j.1), a j)

theorem krawtchoukJointEigenvalues_def {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) :
    krawtchoukJointEigenvalues a m =
      (((∑ i : Fin n, m i : ℕ) : ℝ) * (∑ i : Fin n, a i + 1), fun r : Fin n ↦
        ((∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m k : ℕ) : ℝ) *
          ∑ j ∈ univ.filter (fun j : Fin n ↦ r.1 ≤ j.1), a j) := rfl

/-- For positive parameters `a_i > 0`, the joint eigenvalues of `krawtchoukTotalDiffOp` and
`krawtchoukMinorDiffOp` uniquely determine the multi-degree `m : Fin n → ℕ`. -/
theorem krawtchoukJointEigenvalues_injective {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    Function.Injective (krawtchoukJointEigenvalues a) := by
  intro m₁ m₂ heq
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  have ha1 : ∑ i : Fin n, a i + 1 ≠ 0 := by
    linarith [sum_nonneg (s := univ) fun i _ ↦ (ha i).le]
  have htot : ∑ i : Fin n, m₁ i = ∑ i : Fin n, m₂ i := by
    simp only [krawtchoukJointEigenvalues_def] at h1
    exact Nat.cast_injective (mul_right_cancel₀ ha1 h1)
  have htail : ∀ r : Fin n, ∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m₁ k =
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m₂ k := fun r ↦ by
    have har : (∑ j ∈ univ.filter (fun j : Fin n ↦ r.1 ≤ j.1), a j) ≠ 0 :=
      (sum_pos (fun j _ ↦ ha j) ⟨r, mem_filter.mpr ⟨mem_univ r, le_rfl⟩⟩).ne'
    have hr := congrFun h2 r; simp only [krawtchoukJointEigenvalues_def] at hr
    exact Nat.cast_injective (mul_right_cancel₀ har hr)
  ext i; cases hi : i.1 with
  | zero =>
    have herase : (univ : Finset (Fin n)).erase i = univ.filter fun k : Fin n ↦ i.1 < k.1 := by
      ext k; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq, Fin.ext_iff, hi]
      omega
    have hs1 := Finset.add_sum_erase univ m₁ (mem_univ i)
    have hs2 := Finset.add_sum_erase univ m₂ (mem_univ i)
    rw [herase] at hs1 hs2; have ht := htail i; omega
  | succ r =>
    let r₀ : Fin n := ⟨r, by omega⟩
    have hir₀ : i ∈ univ.filter fun k : Fin n ↦ r₀.1 < k.1 := by simp [r₀, hi]
    have herase : (univ.filter fun k : Fin n ↦ r₀.1 < k.1).erase i =
        univ.filter fun k : Fin n ↦ i.1 < k.1 := by
      ext k; simp only [r₀, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff, hi]
      omega
    have hs1 := Finset.add_sum_erase (univ.filter fun k : Fin n ↦ r₀.1 < k.1) m₁ hir₀
    have hs2 := Finset.add_sum_erase (univ.filter fun k : Fin n ↦ r₀.1 < k.1) m₂ hir₀
    rw [herase] at hs1 hs2; have htr₀ := htail r₀; have hti := htail i; omega

private lemma krawtchoukWeightedInner_smul_left {n : ℕ} (a : Fin n → ℝ) (N : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    krawtchoukWeightedInner a N (c • p) q = c * krawtchoukWeightedInner a N p q := by
  simp only [krawtchoukWeightedInner_def, Algebra.smul_def, algebraMap_eq, eval_mul, eval_C,
    mul_assoc, mul_sum]

private lemma krawtchoukWeightedInner_eq_zero_of_symm_eigen {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hsymm : ∀ p q, krawtchoukWeightedInner a N (T p) q = krawtchoukWeightedInner a N p (T q))
    {p q : MvPolynomial (Fin n) ℝ} {c₁ c₂ : ℝ}
    (hp : T p = c₁ • p) (hq : T q = c₂ • q) (hne : c₁ ≠ c₂) :
    krawtchoukWeightedInner a N p q = 0 := by
  have h := hsymm p q
  rw [hp, hq, krawtchoukWeightedInner_smul_left, krawtchoukWeightedInner_comm a N p (c₂ • q),
    krawtchoukWeightedInner_smul_left, krawtchoukWeightedInner_comm a N q p] at h
  have hprod : (c₁ - c₂) * krawtchoukWeightedInner a N p q = 0 := by linear_combination h
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)

/-- **Main Theorem**: for `a_i > 0` and distinct multi-degrees `m ≠ m'` in
`simplexLattice n N`, `multivariateKrawtchoukPoly a N m` and `multivariateKrawtchoukPoly a N m'`
are orthogonal with respect to `krawtchoukWeightedInner a N`. -/
theorem krawtchoukWeightedInner_multivariateKrawtchoukPoly_eq_zero {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {N : ℕ} {m m' : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) (hm' : m' ∈ simplexLattice n N) (hne : m ≠ m') :
    krawtchoukWeightedInner a N (multivariateKrawtchoukPoly a (N : ℝ) m)
      (multivariateKrawtchoukPoly a (N : ℝ) m') = 0 := by
  have hspec : krawtchoukJointEigenvalues a m ≠ krawtchoukJointEigenvalues a m' :=
    (krawtchoukJointEigenvalues_injective ha).ne hne
  by_cases hfst : (krawtchoukJointEigenvalues a m).1 ≠ (krawtchoukJointEigenvalues a m').1
  · exact krawtchoukWeightedInner_eq_zero_of_symm_eigen a N (krawtchoukTotalDiffOp a (N : ℝ))
      (krawtchoukWeightedInner_krawtchoukTotalDiffOp_symm a N)
      (krawtchoukTotalDiffOp_multivariateKrawtchoukPoly ha hm)
      (krawtchoukTotalDiffOp_multivariateKrawtchoukPoly ha hm') hfst
  · push Not at hfst
    have hex : ∃ r : Fin n,
        (krawtchoukJointEigenvalues a m).2 r ≠ (krawtchoukJointEigenvalues a m').2 r := by
      by_contra hall; push Not at hall; exact hspec (Prod.ext hfst (funext hall))
    obtain ⟨r, hr⟩ := hex
    have heig : ∀ u : Fin n → ℕ,
        krawtchoukMinorDiffOp a r.1 (multivariateKrawtchoukPoly a (N : ℝ) u) =
          ((krawtchoukJointEigenvalues a u).2 r) • multivariateKrawtchoukPoly a (N : ℝ) u :=
      fun u ↦ by
        simpa only [krawtchoukJointEigenvalues_def, Nat.cast_sum] using
          krawtchoukMinorDiffOp_multivariateKrawtchoukPoly (fun i ↦ (ha i).ne') (N : ℝ) u r.1
    exact krawtchoukWeightedInner_eq_zero_of_symm_eigen a N (krawtchoukMinorDiffOp a r.1)
      (krawtchoukWeightedInner_krawtchoukMinorDiffOp_symm a N r.1) (heig m) (heig m') hr

private def witnessCoordsK {n : ℕ} (m : Fin n → ℕ) (r : Fin n) : ℕ :=
  if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0

private lemma sum_witnessCoordsK_eq {n : ℕ} (m : Fin n → ℕ) :
    ∑ r : Fin n, witnessCoordsK m r = ∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < k.1), m k := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin k, witnessCoordsK m i.castSucc = m i.succ := fun i ↦ by
      simp [witnessCoordsK, i.2, Fin.succ]
    simp_rw [hcast, show witnessCoordsK m (Fin.last k) = 0 by simp [witnessCoordsK], add_zero]
    rw [← erase_zero_eq_filter_pos]
    linarith [Fin.sum_univ_succ m, Finset.add_sum_erase univ m (mem_univ (0 : Fin (k + 1)))]

/-- Explicit evaluation of `multivariateKrawtchoukPoly a N m` at the shifted degree point
`x₀(r) = m_{r+1}` (`0` at `r = n - 1`). -/
theorem eval_multivariateKrawtchoukPoly_witness {n : ℕ} [NeZero n] (a : Fin n → ℝ) (N : ℝ)
    (m : Fin n → ℕ) :
    eval (fun r : Fin n ↦
        ((if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0 : ℕ) : ℝ))
      (multivariateKrawtchoukPoly a N m) =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 < n)).attach,
        (tailParamSum a j.1 / a j.1) ^ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩) *
          ((m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩).factorial : ℝ) := by
  change eval (fun r : Fin n ↦ (witnessCoordsK m r : ℝ)) (multivariateKrawtchoukPoly a N m) = _
  rw [multivariateKrawtchoukPoly_def, map_mul, eval_krawtchoukTypeTwoProd, Polynomial.aeval_def,
    Polynomial.hom_eval₂]
  have hcomp : (eval (fun r : Fin n ↦ (witnessCoordsK m r : ℝ))).comp
      (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ :=
    RingHom.ext fun r ↦ eval_C r
  have htot : eval (fun r : Fin n ↦ (witnessCoordsK m r : ℝ)) (totalCoordPoly n) =
      higherDegSum m := by
    rw [eval_totalCoordPoly, ← Nat.cast_sum, sum_witnessCoordsK_eq, higherDegSum_def, Nat.cast_sum]
  rw [hcomp, Polynomial.eval₂_id, map_sub, htot, eval_C, sub_self,
    eval_zero_sasakiKrawtchoukPoly, mul_one]
  refine prod_bij
    (fun j _ ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp j.2).2.2⟩⟩)
    (fun _ _ ↦ mem_attach _ _) (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ j.1, Nat.zero_le _, (mem_filter.mp j.2).2⟩⟩,
      mem_attach _ _, rfl⟩)
    fun j _ ↦ ?_
  have hj : (j.1 : ℕ) + 1 < n := (mem_filter.mp j.2).2.2
  have htail : eval (fun r : Fin n ↦ (witnessCoordsK m r : ℝ)) (tailCoordPoly j.1) =
      tailDegSum m j.1.1 := by
    rw [eval_tailCoordPoly, tailDegSum_def,
      ← sum_filter_add_sum_filter_not (univ.filter fun r : Fin n ↦ j.1 < r)
        (fun r : Fin n ↦ r.1 + 1 < n), add_comm,
      sum_eq_zero fun r hr ↦ by simp [witnessCoordsK, (mem_filter.mp hr).2], zero_add]
    refine sum_bij (fun r hr ↦ (⟨r.1 + 1, (mem_filter.mp hr).2⟩ : Fin n))
      (fun r hr ↦ by
        have := (mem_filter.mp (mem_filter.mp hr).1).2
        simp only [mem_filter, mem_univ, true_and]; omega)
      (fun r₁ _ r₂ _ heq ↦ by ext; have := congrArg Fin.val heq; simp at this; omega)
      (fun k hk ↦ by
        have hjk : j.1.1 + 1 < k.1 := (mem_filter.mp hk).2
        refine ⟨⟨k.1 - 1, by omega⟩, ?_, by ext; simp; omega⟩
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega)
      fun r hr ↦ by simp [witnessCoordsK, (mem_filter.mp hr).2]
  rw [htail, sub_self]; simp only [witnessCoordsK, hj, ↓reduceDIte]
  exact eval_krawtchoukTypeTwoBivPoly_self_zero _ _ _

/-- Nonvanishing of `multivariateKrawtchoukPoly a (N : ℝ) m` at the witness lattice point
`x₀(r) = m_{r+1}` (`0` at `r = n - 1`) for `a_i > 0`. -/
theorem eval_multivariateKrawtchoukPoly_witness_ne_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {N : ℕ} (ha : ∀ i, 0 < a i) {m : Fin n → ℕ} (_hm : m ∈ simplexLattice n N) :
    eval (fun r : Fin n ↦
        ((if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0 : ℕ) : ℝ))
      (multivariateKrawtchoukPoly a (N : ℝ) m) ≠ 0 := by
  rw [eval_multivariateKrawtchoukPoly_witness]
  refine prod_ne_zero_iff.mpr fun j _ ↦ ?_
  have hj : (j.1 : ℕ) + 1 < n := (mem_filter.mp j.2).2
  set d := m ⟨(j.1 : ℕ) + 1, hj⟩
  have htp_pos : 0 < tailParamSum a j.1 := by
    have hk₀ : (⟨(j.1 : ℕ) + 1, hj⟩ : Fin n) ∈ univ.filter fun r : Fin n ↦ j.1 < r := by
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega
    rw [tailParamSum_def]; exact sum_pos (fun r _ ↦ ha r) ⟨_, hk₀⟩
  exact mul_ne_zero (pow_ne_zero d (div_ne_zero htp_pos.ne' (ha j.1).ne'))
    (Nat.cast_ne_zero.mpr d.factorial_ne_zero)

/-- Strict positivity `(P_{Km}, P_{Km}) > 0` for `a_i > 0` and `m ∈ simplexLattice n N`. -/
theorem krawtchoukWeightedInner_multivariateKrawtchoukPoly_self_pos {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} {N : ℕ} (ha : ∀ i, 0 < a i) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    0 < krawtchoukWeightedInner a N (multivariateKrawtchoukPoly a (N : ℝ) m)
      (multivariateKrawtchoukPoly a (N : ℝ) m) := by
  rw [krawtchoukWeightedInner_def]
  have hx₀_mem : witnessCoordsK m ∈ simplexLattice n N := by
    rw [mem_simplexLattice, sum_witnessCoordsK_eq]
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (mem_simplexLattice.mp hm)
  let x₀ : SimplexLattice n N := ⟨witnessCoordsK m, hx₀_mem⟩
  have hnonneg : ∀ x ∈ (univ : Finset (SimplexLattice n N)),
      0 ≤ eval (fun r ↦ (x.1 r : ℝ)) (multivariateKrawtchoukPoly a (N : ℝ) m) *
        eval (fun r ↦ (x.1 r : ℝ)) (multivariateKrawtchoukPoly a (N : ℝ) m) *
        multinomialSimplexWeight a N x := fun x _ ↦
    mul_nonneg (mul_self_nonneg _) (multinomialSimplexWeight_pos ha x).le
  have hpos : 0 < eval (fun r ↦ (x₀.1 r : ℝ)) (multivariateKrawtchoukPoly a (N : ℝ) m) *
      eval (fun r ↦ (x₀.1 r : ℝ)) (multivariateKrawtchoukPoly a (N : ℝ) m) *
      multinomialSimplexWeight a N x₀ :=
    mul_pos (mul_self_pos.mpr (eval_multivariateKrawtchoukPoly_witness_ne_zero ha hm))
      (multinomialSimplexWeight_pos ha x₀)
  exact lt_of_lt_of_le hpos (single_le_sum hnonneg (mem_univ x₀))

/-- Linear independence over `ℝ` of `{multivariateKrawtchoukPoly a N m | m ∈ X}` in
`MvPolynomial (Fin n) ℝ` for `a_i > 0`. -/
theorem linearIndependent_multivariateKrawtchoukPoly {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (N : ℕ) (ha : ∀ i, 0 < a i) :
    LinearIndependent ℝ fun m : SimplexLattice n N ↦ multivariateKrawtchoukPoly a (N : ℝ) m.1 := by
  rw [Fintype.linearIndependent_iff]; intro g hg m₀
  have h0 : krawtchoukWeightedInner a N
      (∑ m : SimplexLattice n N, g m • multivariateKrawtchoukPoly a (N : ℝ) m.1)
      (multivariateKrawtchoukPoly a (N : ℝ) m₀.1) = 0 := by
    rw [hg, krawtchoukWeightedInner_def]; simp
  rw [krawtchoukWeightedInner_def] at h0
  have hdist : ∑ x : SimplexLattice n N, eval (fun r ↦ (x.1 r : ℝ))
        (∑ m : SimplexLattice n N, g m • multivariateKrawtchoukPoly a (N : ℝ) m.1) *
      eval (fun r ↦ (x.1 r : ℝ)) (multivariateKrawtchoukPoly a (N : ℝ) m₀.1) *
      multinomialSimplexWeight a N x =
      ∑ m : SimplexLattice n N, g m * krawtchoukWeightedInner a N
        (multivariateKrawtchoukPoly a (N : ℝ) m.1) (multivariateKrawtchoukPoly a (N : ℝ) m₀.1) := by
    simp only [map_sum, Algebra.smul_def, algebraMap_eq, eval_mul, eval_C, Finset.sum_mul,
      krawtchoukWeightedInner_def, Finset.mul_sum]
    rw [Finset.sum_comm]; exact sum_congr rfl fun m _ ↦ sum_congr rfl fun x _ ↦ by ring
  rw [hdist, sum_eq_single m₀] at h0
  · exact (mul_eq_zero.mp h0).resolve_right
      (krawtchoukWeightedInner_multivariateKrawtchoukPoly_self_pos ha m₀.2).ne'
  · intro m _ hne
    rw [krawtchoukWeightedInner_multivariateKrawtchoukPoly_eq_zero ha m.2 m₀.2
      (fun h ↦ hne (Subtype.ext h)), mul_zero]
  · intro hm₀; exact absurd (mem_univ m₀) hm₀

/-- **Main Theorem (`Theorem \ref{theo:mainK}`, completeness)**: the multivariate Krawtchouk
polynomials `multivariateKrawtchoukPoly a N m` (`m ∈ simplexLattice n N`) span
`restrictTotalDegree (Fin n) ℝ N`. -/
theorem span_multivariateKrawtchoukPoly_eq_restrictTotalDegree {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} (N : ℕ) (ha : ∀ i, 0 < a i) :
    Submodule.span ℝ
        (Set.range fun m : SimplexLattice n N ↦ multivariateKrawtchoukPoly a (N : ℝ) m.1) =
      restrictTotalDegree (Fin n) ℝ N := by
  have hle : Submodule.span ℝ
      (Set.range fun m : SimplexLattice n N ↦ multivariateKrawtchoukPoly a (N : ℝ) m.1) ≤
      restrictTotalDegree (Fin n) ℝ N := Submodule.span_le.mpr fun _ ⟨m, hm⟩ ↦
    hm ▸ multivariateKrawtchoukPoly_mem_restrictTotalDegree a _ m.2
  have hfg : (restrictTotalDegree (Fin n) ℝ N).FG :=
    ⟨(simplexLattice n N).image fun m : Fin n → ℕ ↦ ∏ i : Fin n, X i ^ m i, by
      rw [Finset.coe_image, restrictTotalDegree_eq_span_monomial]; congr 1; ext p; simp [eq_comm]⟩
  have hfd : FiniteDimensional ℝ (restrictTotalDegree (Fin n) ℝ N) := Module.Finite.iff_fg.mpr hfg
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card (linearIndependent_multivariateKrawtchoukPoly N ha),
      finrank_restrictTotalDegree_eq_card_simplexLattice])

end OrthogonalityAndCompletenessK

/-! ### 5. Hahn-to-Krawtchouk `b → +∞` Scaling Limit -/

section ScalingLimitK

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun b ↦ ∏ i ∈ s, f i b) atTop (nhds (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_ascPochhammer_div_pow_k (a c : ℝ) (n : ℕ) :
    Tendsto (fun b : ℝ ↦ (ascPochhammer ℝ n).eval (a * b + c) / b ^ n) atTop (nhds (a ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ᶠ b : ℝ in atTop,
        ((ascPochhammer ℝ n).eval (a * b + c) / b ^ n) * (a + (c + (n : ℝ)) / b) =
          (ascPochhammer ℝ (n + 1)).eval (a * b + c) / b ^ (n + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, pow_succ]; field_simp [hb.ne']; ring
    refine Tendsto.congr' hstep ?_
    simpa [pow_succ, add_zero] using
      ih.mul (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))

private lemma tendsto_eval_hahnTypeTwoBivPoly_shift_div_ascPochhammer_eq_krawtchouk
    (α β c x y : ℝ) (m : ℕ) (hα : α ≠ 0) :
    Tendsto (fun b : ℝ ↦ eval ![x, y] (hahnTypeTwoBivPoly (α * b) (β * b + c) m) /
        (ascPochhammer ℝ m).eval (α * b)) atTop
      (nhds ((-1 : ℝ) ^ m * eval ![x, y] (krawtchoukTypeTwoBivPoly α β m))) := by
  have hrew : ∀ b : ℝ,
      eval ![x, y] (hahnTypeTwoBivPoly (α * b) (β * b + c) m) / (ascPochhammer ℝ m).eval (α * b) =
        (-1 : ℝ) ^ m * ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) *
          (((ascPochhammer ℝ k).eval (β * b + (c + ((m - k : ℕ) : ℝ))) *
              (ascPochhammer ℝ (m - k)).eval (α * b + (k : ℝ))) /
            (ascPochhammer ℝ m).eval (α * b)) *
          (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (m - k)).eval (-y) := fun b ↦ by
    rw [eval_hahnTypeTwoBivPoly, ← sum_range_reflect, sum_div, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch : (m.choose (m - k) : ℝ) = (m.choose k : ℝ) := by exact_mod_cast Nat.choose_symm hkm
    have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (m - k) := by
      have h1 : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkm]
      have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ k
          = (-1 : ℝ) ^ (m - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [h1]; ring
        _ = (-1 : ℝ) ^ (m - k) := by rw [h2, mul_one]
    rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hkm, hch,
      show β * b + c + ((m - k : ℕ) : ℝ) = β * b + (c + ((m - k : ℕ) : ℝ)) by ring,
      show α * b + (m : ℝ) - ((m - k : ℕ) : ℝ) = α * b + (k : ℝ) by rw [Nat.cast_sub hkm]; ring,
      ← hneg]; ring
  simp_rw [hrew, eval_krawtchoukTypeTwoBivPoly, mul_sum]
  refine tendsto_finsetSum _ fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hratio : Tendsto (fun b : ℝ ↦
      ((ascPochhammer ℝ k).eval (β * b + (c + ((m - k : ℕ) : ℝ))) *
          (ascPochhammer ℝ (m - k)).eval (α * b + (k : ℝ))) /
        (ascPochhammer ℝ m).eval (α * b)) atTop (nhds ((β / α) ^ k)) := by
    have hdiv : ∀ᶠ b : ℝ in atTop,
        (((ascPochhammer ℝ k).eval (β * b + (c + ((m - k : ℕ) : ℝ))) / b ^ k) *
            ((ascPochhammer ℝ (m - k)).eval (α * b + (k : ℝ)) / b ^ (m - k))) /
            ((ascPochhammer ℝ m).eval (α * b) / b ^ m) =
          ((ascPochhammer ℝ k).eval (β * b + (c + ((m - k : ℕ) : ℝ))) *
            (ascPochhammer ℝ (m - k)).eval (α * b + (k : ℝ))) /
          (ascPochhammer ℝ m).eval (α * b) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [div_mul_div_comm, show b ^ k * b ^ (m - k) = b ^ m by
        rw [← pow_add, Nat.add_sub_of_le hkm], div_div_div_cancel_right₀ (pow_ne_zero m hb.ne')]
    refine Tendsto.congr' hdiv ?_
    have hnum := (tendsto_ascPochhammer_div_pow_k β (c + ((m - k : ℕ) : ℝ)) k).mul
      (tendsto_ascPochhammer_div_pow_k α (k : ℝ) (m - k))
    have hden := tendsto_ascPochhammer_div_pow_k α 0 m; simp only [add_zero] at hden
    have hlim : (β ^ k * α ^ (m - k)) / α ^ m = (β / α) ^ k := by
      rw [← show α ^ k * α ^ (m - k) = α ^ m by rw [← pow_add, Nat.add_sub_of_le hkm], div_pow]
      field_simp [pow_ne_zero k hα, pow_ne_zero (m - k) hα]
    rw [← hlim]; exact hnum.div hden (pow_ne_zero m hα)
  let c₁ : ℝ := (-1 : ℝ) ^ k * (m.choose k : ℝ)
  let c₂ : ℝ := (ascPochhammer ℝ k).eval (-x); let c₃ : ℝ := (ascPochhammer ℝ (m - k)).eval (-y)
  simpa only [c₁, c₂, c₃, mul_assoc] using (tendsto_const_nhds (x := (-1 : ℝ) ^ m)).mul
    ((((tendsto_const_nhds (x := c₁)).mul hratio).mul
      (tendsto_const_nhds (x := c₂))).mul (tendsto_const_nhds (x := c₃)))

private lemma tendsto_eval_hahnPoly_radial_krawtchouk (A d N' y : ℝ) (m₀ : ℕ) (hA : A ≠ 0) :
    Tendsto (fun b : ℝ ↦ (hahnPoly (A * b + 2 * d) b N' m₀).eval y) atTop
      (nhds ((sasakiKrawtchoukPoly (A / (A + 1)) N' m₀).eval y)) := by
  simp_rw [eval_hahnPoly, eval_sasakiKrawtchoukPoly]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  have hratio : Tendsto (fun b : ℝ ↦
      (ascPochhammer ℝ k).eval ((m₀ : ℝ) + (A * b + 2 * d) + b - 1) /
        (ascPochhammer ℝ k).eval (A * b + 2 * d)) atTop (nhds ((A / (A + 1))⁻¹ ^ k)) := by
    have hdiv : ∀ᶠ b : ℝ in atTop,
        ((ascPochhammer ℝ k).eval ((A + 1) * b + ((m₀ : ℝ) + 2 * d - 1)) / b ^ k) /
          ((ascPochhammer ℝ k).eval (A * b + 2 * d) / b ^ k) =
        (ascPochhammer ℝ k).eval ((m₀ : ℝ) + (A * b + 2 * d) + b - 1) /
          (ascPochhammer ℝ k).eval (A * b + 2 * d) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [div_div_div_cancel_right₀ (pow_ne_zero k hb.ne'),
        show (A + 1) * b + ((m₀ : ℝ) + 2 * d - 1) = (m₀ : ℝ) + (A * b + 2 * d) + b - 1 by ring]
    rw [inv_div, div_pow]
    exact Tendsto.congr' hdiv
      ((tendsto_ascPochhammer_div_pow_k (A + 1) ((m₀ : ℝ) + 2 * d - 1) k).div
        (tendsto_ascPochhammer_div_pow_k A (2 * d) k) (pow_ne_zero k hA))
  exact (tendsto_const_nhds.mul hratio).congr fun b ↦ by ring

/-- **Hahn-to-Krawtchouk `b → +∞` scaling limit (lines 1271–1277, 1344–1346)**: under the
scaling `a_i ↦ b * a_i` as `b → +∞`, dividing `multivariateHahnPoly` by the Pochhammer factors
`∏_{r < n - 1} (b * a_r)_{m_{r+1}}` converges to `(-1)^{∑_{k > 0} m_k} * multivariateKrawtchoukPoly`
pointwise. -/
theorem tendsto_eval_multivariateHahnPoly_div_ascPochhammer_eq_krawtchouk {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (hA : ∑ i : Fin n, a i ≠ 0)
    (N : ℝ) (m : Fin n → ℕ) (x : Fin n → ℝ) :
    Tendsto (fun b : ℝ ↦ eval x (multivariateHahnPoly (fun i ↦ b * a i) b N m) /
        ∏ r ∈ (univ.filter (fun r : Fin n ↦ r.1 + 1 < n)).attach,
          (ascPochhammer ℝ (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩)).eval (b * a r.1)) atTop
      (nhds ((-1 : ℝ) ^ (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < k.1), m k) *
        eval x (multivariateKrawtchoukPoly a N m))) := by
  let S := (univ.filter (fun r : Fin n ↦ r.1 + 1 < n)).attach
  have hrew : ∀ b : ℝ,
      eval x (multivariateHahnPoly (fun i ↦ b * a i) b N m) /
          ∏ r ∈ S, (ascPochhammer ℝ (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩)).eval (b * a r.1) =
        (∏ r ∈ S, eval ![x r.1, eval x (tailCoordPoly r.1) - tailDegSum m r.1]
            (hahnTypeTwoBivPoly (a r.1 * b) (tailParamSum a r.1 * b + 2 * tailDegSum m r.1)
              (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩)) /
          (ascPochhammer ℝ (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩)).eval (a r.1 * b)) *
        (hahnPoly ((∑ i : Fin n, a i) * b + 2 * higherDegSum m) b
          (N - higherDegSum m) (m 0)).eval (∑ i : Fin n, x i - higherDegSum m) := fun b ↦ by
    rw [multivariateHahnPoly_def, map_mul, eval_hahnTypeTwoProd, eval_radial_factor_k,
      mul_div_right_comm]
    congr 1
    · have hnum :
          (∏ j ∈ (univ.filter (fun j : Fin n ↦ 0 ≤ j.1 ∧ j.1 + 1 < n)).attach,
            eval ![x j.1, eval x (tailCoordPoly j.1) - tailDegSum m j.1]
              (hahnTypeTwoBivPoly (b * a j.1)
                (tailParamSum (fun i ↦ b * a i) j.1 + 2 * tailDegSum m j.1)
                (m ⟨j.1 + 1, (mem_filter.mp j.2).2.2⟩))) =
          ∏ r ∈ S, eval ![x r.1, eval x (tailCoordPoly r.1) - tailDegSum m r.1]
            (hahnTypeTwoBivPoly (b * a r.1)
              (tailParamSum (fun i ↦ b * a i) r.1 + 2 * tailDegSum m r.1)
              (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩)) :=
        Finset.prod_bij (fun j _ ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp j.2).2.2⟩⟩)
          (fun _ _ ↦ mem_attach _ _) (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
          (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ j.1, Nat.zero_le _, (mem_filter.mp j.2).2⟩⟩,
            mem_attach _ _, rfl⟩) fun _ _ ↦ rfl
      rw [hnum, ← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      have htp : tailParamSum (fun i ↦ b * a i) r.1 = tailParamSum a r.1 * b := by
        simp only [tailParamSum_def, ← Finset.mul_sum]; ring
      rw [htp, mul_comm b (a r.1)]
    · rw [show ∑ i : Fin n, b * a i = (∑ i : Fin n, a i) * b by rw [← Finset.mul_sum]; ring]
  have hprod_lim := tendsto_prod_finset S fun r _ ↦
    tendsto_eval_hahnTypeTwoBivPoly_shift_div_ascPochhammer_eq_krawtchouk
      (a r.1) (tailParamSum a r.1) (2 * tailDegSum m r.1)
      (x r.1) (eval x (tailCoordPoly r.1) - tailDegSum m r.1)
      (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩) (ha r.1)
  have hrad_lim := tendsto_eval_hahnPoly_radial_krawtchouk
    (∑ i : Fin n, a i) (higherDegSum m) (N - higherDegSum m)
    (∑ i : Fin n, x i - higherDegSum m) (m 0) hA
  have hlim_eq :
      (∏ r ∈ S, (-1 : ℝ) ^ (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩) *
        eval ![x r.1, eval x (tailCoordPoly r.1) - tailDegSum m r.1]
          (krawtchoukTypeTwoBivPoly (a r.1) (tailParamSum a r.1)
            (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩))) *
      (sasakiKrawtchoukPoly ((∑ i : Fin n, a i) / (∑ i : Fin n, a i + 1))
        (N - higherDegSum m) (m 0)).eval (∑ i : Fin n, x i - higherDegSum m) =
      (-1 : ℝ) ^ (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < k.1), m k) *
        eval x (multivariateKrawtchoukPoly a N m) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hdeg_sum : (∑ r ∈ S, m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩) =
        ∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < k.1), m k :=
      sum_bij (fun r _ ↦ (⟨r.1 + 1, (mem_filter.mp r.2).2⟩ : Fin n))
        (fun r _ ↦ by simp only [mem_filter, mem_univ, true_and]; omega)
        (fun r₁ _ r₂ _ heq ↦ by ext; have := congrArg Fin.val heq; simp at this; omega)
        (fun k hk ↦ by
          have hkpos : 0 < k.1 := (mem_filter.mp hk).2
          exact ⟨⟨⟨k.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩⟩,
            mem_attach _ _, by ext; simp; omega⟩)
        fun _ _ ↦ rfl
    have hprod_k :
        (∏ r ∈ S, eval ![x r.1, eval x (tailCoordPoly r.1) - tailDegSum m r.1]
          (krawtchoukTypeTwoBivPoly (a r.1) (tailParamSum a r.1)
            (m ⟨r.1 + 1, (mem_filter.mp r.2).2⟩))) =
        eval x (krawtchoukTypeTwoProd a m 0) := by
      rw [eval_krawtchoukTypeTwoProd]
      exact Finset.prod_bij
        (fun r _ ↦ ⟨r.1, mem_filter.mpr ⟨mem_univ r.1, Nat.zero_le _, (mem_filter.mp r.2).2⟩⟩)
        (fun _ _ ↦ mem_attach _ _) (fun r₁ _ r₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
        (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp j.2).2.2⟩⟩,
          mem_attach _ _, rfl⟩) fun _ _ ↦ rfl
    rw [hdeg_sum, hprod_k, multivariateKrawtchoukPoly_def, map_mul, eval_radial_factor_k, mul_assoc]
  rw [← hlim_eq]; exact (hprod_lim.mul hrad_lim).congr fun b ↦ (hrew b).symm

end ScalingLimitK

end Papers.arxiv_2305_09170
