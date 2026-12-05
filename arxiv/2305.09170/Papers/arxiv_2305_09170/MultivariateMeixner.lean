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

public import Papers.arxiv_2305_09170.MultivariateMeixnerOps

import Papers.arxiv_2305_09170.MultivariateKrawtchouk
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multivariate Meixner Eigenpolynomials and Main Theorem (M)

Formalization of the second part of Section 6 (`\label{sec:newmMei}`, lines 1473–1546) of Ryu
Sasaki, "Multivariate Hahn polynomials and difference equations" (`arXiv:2305.09170v3`) under
standard Lean axioms, building on `Papers.arxiv_2305_09170.MultivariateMeixnerOps`:

* Type-one and type-two multivariate Meixner eigenpolynomials, eigenrelations,
  and mutual `tsum` orthogonality.
* Main Theorem (M) (`Theorem \ref{theo:mainM}`), total-degree bounds, witness nonvanishing, strict
  negative multinomial norm positivity, global linear independence, per-degree and global polynomial
  basis completeness, and the `b → +∞` Hahn-to-Meixner scaling limit.

## Formalization Notes

* In `arXiv:2305.09170v3`, eq. `\label{HtieqM}` (`Theorem \ref{theo:mainM}`) writes
  `\widetilde{\mathcal H}_{Mi} \mathcal{P}_{M\bm m} = -|m|(\sum_{j=i}^n a_j)\mathcal{P}_{M\bm m}`
  for `i = 1, \ldots, n - 1`. Because the radial factor `M_{m_0}` depends only on `|x|` and
  lower type-two factors are invariant under exchanges on `{j ≥ r}`, the actual eigenvalue of
  `\widetilde{\mathcal H}_{Mr}` (`r = i - 1`) on `\mathcal{P}_{M\bm m}` is
  `-(\sum_{k > r} m_k)(\sum_{j \ge r} a_j)`; see
  `meixnerMinorDiffOp_multivariateMeixnerPoly_paper_disproof`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset Filter
open scoped Topology

/-! ### 1. Type-One and Type-Two Meixner Eigenpolynomials -/

section TypeOneAndTwoMeixner

private lemma algEquiv_aeval_subsetCoordPoly_m {n : ℕ}
    (φ : MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ)
    (J : Finset (Fin n)) (p : Polynomial ℝ) :
    φ (Polynomial.aeval (subsetCoordPoly J) p) = Polynomial.aeval (φ (subsetCoordPoly J)) p := by
  refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ ↦ by simp [hp₁, hp₂]) fun k c ↦ ?_
  simp only [Polynomial.aeval_monomial, map_mul, map_pow, mul_eq_mul_right_iff]
  exact Or.inl (AlgEquiv.commutes φ c)

/-- The type-one multivariate Meixner eigenpolynomial
`M_m(x_J; a_J / (1 - |a| + a_J), β)` associated with a coordinate subset `J : Finset (Fin n)`. -/
noncomputable def typeOneMeixnerPoly {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (J : Finset (Fin n))
    (m : ℕ) : MvPolynomial (Fin n) ℝ :=
  Polynomial.aeval (subsetCoordPoly J)
    (sasakiMeixnerPoly ((∑ j ∈ J, a j) / (1 - ∑ i : Fin n, a i + ∑ j ∈ J, a j)) β m)

theorem typeOneMeixnerPoly_def {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (J : Finset (Fin n)) (m : ℕ) :
    typeOneMeixnerPoly a β J m = Polynomial.aeval (subsetCoordPoly J)
      (sasakiMeixnerPoly ((∑ j ∈ J, a j) / (1 - ∑ i : Fin n, a i + ∑ j ∈ J, a j)) β m) := rfl

/-- Reduction of `meixnerTotalDiffOp a β` on any univariate polynomial in `subsetCoordPoly J`. -/
theorem meixnerTotalDiffOp_aeval_subsetCoordPoly {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (J : Finset (Fin n)) (p : Polynomial ℝ) :
    meixnerTotalDiffOp a β (Polynomial.aeval (subsetCoordPoly J) p) =
      (C β + subsetCoordPoly J) * C (∑ j ∈ J, a j) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1)) +
      subsetCoordPoly J * C (1 - ∑ i : Fin n, a i + ∑ j ∈ J, a j) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1)) := by
  classical
  set P := Polynomial.aeval (subsetCoordPoly J) p
  set Pm := Polynomial.aeval (subsetCoordPoly J) (p.comp (Polynomial.X - 1))
  have hk := krawtchoukTotalDiffOp_aeval_subsetCoordPoly a (-β) J p
  have hneg_mem : ∀ j ∈ J, coordShiftNeg j P = Pm := fun j hj ↦ by
    dsimp [Pm]; rw [algEquiv_aeval_subsetCoordPoly_m, coordShiftNeg_subsetCoordPoly_of_mem hj,
      Polynomial.aeval_comp]; simp
  have hneg_not : ∀ j ∉ J, coordShiftNeg j P = P := fun j hj ↦ by
    rw [algEquiv_aeval_subsetCoordPoly_m, coordShiftNeg_subsetCoordPoly_of_notMem hj]
  have hfJ : Finset.univ.filter (· ∈ J) = J := by ext j; simp
  have hfJc : Finset.univ.filter (· ∉ J) = Jᶜ := by ext j; simp
  have hD : ∑ j : Fin n, X j * (P - coordShiftNeg j P) = subsetCoordPoly J * (P - Pm) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J), hfJ, hfJc, add_comm,
      Finset.sum_eq_zero fun j hj ↦ by rw [hneg_not j (Finset.mem_compl.mp hj), sub_self, mul_zero],
      zero_add, Finset.sum_congr rfl fun j hj ↦ by rw [hneg_mem j hj],
      ← Finset.sum_mul, subsetCoordPoly_def]
  have hrel : meixnerTotalDiffOp a β P + krawtchoukTotalDiffOp a (-β) P =
      (2 : ℝ) • ∑ j : Fin n, X j * (P - coordShiftNeg j P) := by
    rw [meixnerTotalDiffOp_apply, meixnerBirthDeathDiffOp_apply, meixnerMinorDiffOp_zero,
      krawtchoukTotalDiffOp_apply, krawtchoukBirthDeathDiffOp_apply, krawtchoukMinorDiffOp_zero]
    simp only [LinearMap.neg_apply, map_neg, smul_eq_C_mul, map_ofNat]
    have hcancel : (∑ j : Fin n, (C β + totalCoordPoly n) * C (a j) * (P - coordShiftPos j P)) +
        ∑ j : Fin n, (-C β - totalCoordPoly n) * C (a j) * (P - coordShiftPos j P) = 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ by ring
    linear_combination hcancel
  have h1 := eq_sub_of_add_eq hrel
  rw [hk, hD, smul_eq_C_mul] at h1; rw [h1]
  simp only [map_neg, map_ofNat, map_sub, map_add, map_one]; ring

/-- Eigenvalue equation for type-one multivariate Meixner polynomials:
`\widetilde{\mathcal H}_{MT} M_m(x_J; a_J/(1 - |a| + a_J), β) = m(1 - |a|) M_m(...)`. -/
theorem meixnerTotalDiffOp_typeOneMeixnerPoly {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (J : Finset (Fin n)) (m : ℕ) (haJ : ∑ j ∈ J, a j ≠ 0)
    (hden : 1 - ∑ i : Fin n, a i + ∑ j ∈ J, a j ≠ 0)
    (hβ : (ascPochhammer ℝ m).eval β ≠ 0) :
    meixnerTotalDiffOp a β (typeOneMeixnerPoly a β J m) =
      ((m : ℝ) * (1 - ∑ i : Fin n, a i)) • typeOneMeixnerPoly a β J m := by
  rw [typeOneMeixnerPoly_def, meixnerTotalDiffOp_aeval_subsetCoordPoly]
  have hde := congrArg (Polynomial.aeval (subsetCoordPoly J))
    (sasakiMeixnerPoly_diffEq (∑ j ∈ J, a j) (∑ i : Fin n, a i) β m haJ hden hβ)
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq] at hde ⊢
  rw [hde, smul_eq_C_mul]; simp only [map_mul, map_sub, map_one]

/-- The degree-`m` multivariate type-two Meixner eigenpolynomial
`\mathcal{P}_{Mm}^{(i)}(x_i, x_{>i}; a_i, a_{>i})`. -/
noncomputable def typeTwoMeixnerPoly {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval ![X i, tailCoordPoly i]
    (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m)

theorem typeTwoMeixnerPoly_def {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    typeTwoMeixnerPoly a i m =
      MvPolynomial.aeval ![X i, tailCoordPoly i]
        (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m) := rfl

@[simp, grind =]
theorem eval_typeTwoMeixnerPoly {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) (x : Fin n → ℝ) :
    eval x (typeTwoMeixnerPoly a i m) =
      eval ![x i, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), x j]
        (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m) :=
  eval_typeTwoKrawtchoukPoly a i m x

@[simp, grind =]
theorem typeTwoMeixnerPoly_zero {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    typeTwoMeixnerPoly a i 0 = 1 :=
  typeTwoKrawtchoukPoly_zero a i

/-- Boundary evaluation `\mathcal{P}_{Mm}^{(i)}(0, m; a_i, a_{>i}) = (-1)^m m!`. -/
theorem eval_typeTwoMeixnerPoly_zero_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ)
    (x : Fin n → ℝ) (hxi : x i = 0)
    (hxtail : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), x j = (m : ℝ)) :
    eval x (typeTwoMeixnerPoly a i m) = (-1 : ℝ) ^ m * (m.factorial : ℝ) :=
  eval_typeTwoKrawtchoukPoly_zero_self a i m x hxi hxtail

/-- Eigenrelation `\widetilde{\mathcal H}_{Mi} \mathcal{P}_{Mm}^{(i)} = -m(a_i + a_{>i})
\mathcal{P}_{Mm}^{(i)}`. -/
theorem meixnerMinorDiffOp_typeTwoMeixnerPoly_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (m : ℕ) (hai : a i ≠ 0) :
    meixnerMinorDiffOp a i (typeTwoMeixnerPoly a i m) =
      (-((m : ℝ) * (a i + tailParamSum a i))) • typeTwoMeixnerPoly a i m := by
  rw [meixnerMinorDiffOp_def, LinearMap.neg_apply,
    show typeTwoMeixnerPoly a i m = typeTwoKrawtchoukPoly a i m from rfl,
    krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_self a i m hai, tailParamSum_def, neg_smul]

/-- Zero-mode relation `\widetilde{\mathcal H}_{Mr} \mathcal{P}_{Mm}^{(i)} = 0` for `i < r`. -/
theorem meixnerMinorDiffOp_typeTwoMeixnerPoly_of_gt {n : ℕ} (a : Fin n → ℝ) {i : Fin n}
    {r : ℕ} (hir : (i : ℕ) < r) (m : ℕ) :
    meixnerMinorDiffOp a r (typeTwoMeixnerPoly a i m) = 0 := by
  rw [meixnerMinorDiffOp_def, LinearMap.neg_apply,
    show typeTwoMeixnerPoly a i m = typeTwoKrawtchoukPoly a i m from rfl,
    krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_of_gt a hir m, neg_zero]

/-- Eigenrelation `\widetilde{\mathcal H}_{Mr} \mathcal{P}_{Mm}^{(i)} =
-m(a_r + \cdots + a_n)\mathcal{P}_{Mm}^{(i)}` for `r ≤ i`. -/
theorem meixnerMinorDiffOp_typeTwoMeixnerPoly_of_le {n : ℕ} (a : Fin n → ℝ) {i : Fin n}
    {r : ℕ} (hri : r ≤ (i : ℕ)) (m : ℕ) (hai : a i ≠ 0) :
    meixnerMinorDiffOp a r (typeTwoMeixnerPoly a i m) =
      (-((m : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j)) •
        typeTwoMeixnerPoly a i m := by
  rw [meixnerMinorDiffOp_def, LinearMap.neg_apply,
    show typeTwoMeixnerPoly a i m = typeTwoKrawtchoukPoly a i m from rfl,
    krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_of_le a hri m hai, neg_smul]

/-- Mutual orthogonality of type-two Meixner polynomials `\mathcal{P}_{Mm}^{(i)}` and
`\mathcal{P}_{Mm}^{(j)}` (`i ≠ j`, `1 ≤ m`) under the negative multinomial `tsum` inner product. -/
theorem tsum_typeTwoMeixnerPoly_mul_negMultinomialWeight_eq_zero {n : ℕ} {a : Fin n → ℝ} {β : ℝ}
    (ha : ∀ r, 0 < a r) (hsum : ∑ r : Fin n, a r < 1) (hβ : 0 < β) {i j : Fin n} (hij : i ≠ j)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑' x : Fin n → ℕ, eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a i m) *
      eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a j m) * negMultinomialWeight a β x = 0 := by
  have horth_lt : ∀ {u v : Fin n}, u < v →
      ∑' x : Fin n → ℕ, eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a u m) *
        eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a v m) * negMultinomialWeight a β x = 0 := by
    intro u v huv
    have hsymm := tsum_eval_meixnerMinorDiffOp_mul_negMultinomialWeight_symm ha hsum hβ (v : ℕ)
      (typeTwoMeixnerPoly a u m) (typeTwoMeixnerPoly a v m)
    rw [meixnerMinorDiffOp_typeTwoMeixnerPoly_of_gt a (Fin.lt_def.mp huv) m,
      meixnerMinorDiffOp_typeTwoMeixnerPoly_self a v m (ha v).ne'] at hsymm
    simp only [map_zero, zero_mul, tsum_zero] at hsymm
    have hs : Summable fun x : Fin n → ℕ ↦
        eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a u m) *
          eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a v m) * negMultinomialWeight a β x := by
      simpa [map_mul] using summable_eval_mul_negMultinomialWeight ha hsum hβ
        (typeTwoMeixnerPoly a u m * typeTwoMeixnerPoly a v m)
    set c : ℝ := -((m : ℝ) * (a v + tailParamSum a v))
    have hpull : (∑' x : Fin n → ℕ, eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a u m) *
          eval (fun r ↦ (x r : ℝ)) (c • typeTwoMeixnerPoly a v m) * negMultinomialWeight a β x) =
        c * ∑' x : Fin n → ℕ, eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a u m) *
          eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a v m) * negMultinomialWeight a β x := by
      rw [← hs.tsum_mul_left]; refine tsum_congr fun x ↦ ?_
      simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C]; ring
    rw [hpull] at hsymm
    have htp_nn : 0 ≤ tailParamSum a v := by
      rw [tailParamSum_def]; exact sum_nonneg fun k _ ↦ (ha k).le
    have hc_ne : c ≠ 0 :=
      neg_ne_zero.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
        (add_pos_of_pos_of_nonneg (ha v) htp_nn)).ne'
    exact (mul_eq_zero.mp hsymm.symm).resolve_left hc_ne
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · exact horth_lt hij_lt
  · exact absurd rfl hij
  · rw [show (∑' x : Fin n → ℕ, eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a i m) *
          eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a j m) * negMultinomialWeight a β x) =
        ∑' x : Fin n → ℕ, eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a j m) *
          eval (fun r ↦ (x r : ℝ)) (typeTwoMeixnerPoly a i m) * negMultinomialWeight a β x
      from tsum_congr fun x ↦ by ring]
    exact horth_lt hji_lt

/-- Eigenrelation `\widetilde{\mathcal H}_{MT} \mathcal{P}_{Mm}^{(i)} = m(1 - |a|)
\mathcal{P}_{Mm}^{(i)}`. -/
theorem meixnerTotalDiffOp_typeTwoMeixnerPoly {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (i : Fin n)
    (m : ℕ) (hai : a i ≠ 0) :
    meixnerTotalDiffOp a β (typeTwoMeixnerPoly a i m) =
      ((m : ℝ) * (1 - ∑ j : Fin n, a j)) • typeTwoMeixnerPoly a i m := by
  have hkT := krawtchoukTotalDiffOp_typeTwoKrawtchoukPoly a 0 i m hai
  have hk0 := krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_of_le a (Nat.zero_le _) m hai
  rw [krawtchoukTotalDiffOp_apply, hk0] at hkT
  have hkBD : krawtchoukBirthDeathDiffOp a 0 (typeTwoKrawtchoukPoly a i m) =
      (m : ℝ) • typeTwoKrawtchoukPoly a i m := by
    have h1 := eq_sub_of_add_eq hkT
    rw [← sub_smul, show (Finset.univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = Finset.univ by
      ext j; simp] at h1
    convert h1 using 2; ring
  have hf := congrArg (embedBivPoly i)
    (krawtchoukTypeTwoBivPoly_forward_recursion (a i) (tailParamSum a i) m hai)
  rw [krawtchoukBivForwardOp_apply] at hf
  set E := typeTwoMeixnerPoly a i m
  have hfor0 : ∑ j : Fin n, C (a j) * (E - coordShiftPos j E) = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    set L := Finset.univ.filter fun j : Fin n ↦ j < i
    set S := Finset.univ.filter fun j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)
    set T := Finset.univ.filter fun j : Fin n ↦ i < j
    have hdisj : Disjoint L S := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by
      rw [Fin.lt_def] at h1; omega
    have hunion : L ∪ S = Finset.univ := by
      ext j; simp only [L, S, mem_union, mem_filter, mem_univ, true_and, Fin.lt_def]
      exact iff_true_intro (lt_or_ge (j : ℕ) (i : ℕ))
    have hSerase : S.erase i = T := by
      ext j; simp only [S, T, mem_erase, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
    simp only [map_sum, map_mul, map_sub, eval_C, eval_coordShiftPos]
    rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase S _ (by simp [S] : i ∈ S), hSerase]
    have hL : ∑ j ∈ L, a j * (eval x E - eval (x + Pi.single j 1) E) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hji : j < i := (mem_filter.mp hj).2
        have hinv : eval (x + Pi.single j 1) E = eval x E := by
          simp only [E, eval_typeTwoMeixnerPoly]
          refine congrArg (fun vec : Fin 2 → ℝ ↦
            eval vec (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m)) ?_
          ext idx; fin_cases idx
          · simp [hji.ne']
          · simp only [Pi.add_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            exact Finset.sum_congr rfl fun u hu ↦ by simp [(hji.trans (mem_filter.mp hu).2).ne']
        rw [hinv, sub_self, mul_zero]
    have hT : ∑ j ∈ T, a j * (eval x E - eval (x + Pi.single j 1) E) =
        tailParamSum a i * (eval x E - eval ![x i, eval x (tailCoordPoly i) + 1]
          (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m)) := by
      rw [tailParamSum_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := (mem_filter.mp hj).2
      have hsh : eval (x + Pi.single j 1) E =
          eval ![x i, eval x (tailCoordPoly i) + 1]
            (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m) := by
        simp only [E, eval_typeTwoMeixnerPoly]
        refine congrArg (fun vec : Fin 2 → ℝ ↦
          eval vec (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m)) ?_
        ext idx; fin_cases idx
        · simp [hij.ne']
        · simp [eval_tailCoordPoly, Finset.sum_add_distrib, Finset.sum_pi_single', hj]
      rw [hsh, tailParamSum_def]
    have hi1 : eval (x + Pi.single i 1) E =
        eval ![x i + 1, eval x (tailCoordPoly i)]
          (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m) := by
      simp only [E, eval_typeTwoMeixnerPoly]
      refine congrArg (fun vec : Fin 2 → ℝ ↦
        eval vec (krawtchoukTypeTwoBivPoly (a i) (tailParamSum a i) m)) ?_
      ext idx; fin_cases idx
      · simp
      · simp only [Pi.add_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          eval_tailCoordPoly]
        exact Finset.sum_congr rfl fun u hu ↦ by simp [(mem_filter.mp hu).2.ne']
    have hfev := congrArg (eval x) hf
    simp only [map_add, map_mul, eval_C, eval_embedBivPoly, eval_bivShift, add_zero] at hfev
    rw [eval_tailCoordPoly] at hT hi1 hfev
    rw [hL, hT, hi1, zero_add]; dsimp only [E]
    rw [eval_typeTwoMeixnerPoly, map_zero]; linear_combination -hfev
  have hbd : meixnerBirthDeathDiffOp a β E = (m : ℝ) • E := by
    have hdiff : meixnerBirthDeathDiffOp a β E - krawtchoukBirthDeathDiffOp a 0 E = 0 := by
      rw [meixnerBirthDeathDiffOp_apply, krawtchoukBirthDeathDiffOp_apply, map_zero, zero_sub]
      have hsub_sum :
          (∑ j : Fin n, (C β + totalCoordPoly n) * C (a j) * (E - coordShiftPos j E) +
            ∑ j : Fin n, X j * (E - coordShiftNeg j E)) -
          (∑ j : Fin n, -totalCoordPoly n * C (a j) * (E - coordShiftPos j E) +
            ∑ j : Fin n, X j * (E - coordShiftNeg j E)) =
          ∑ j : Fin n, ((C β + totalCoordPoly n) * C (a j) * (E - coordShiftPos j E) -
            -totalCoordPoly n * C (a j) * (E - coordShiftPos j E)) := by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      calc (∑ j : Fin n, (C β + totalCoordPoly n) * C (a j) * (E - coordShiftPos j E) +
              ∑ j : Fin n, X j * (E - coordShiftNeg j E)) -
            (∑ j : Fin n, -totalCoordPoly n * C (a j) * (E - coordShiftPos j E) +
              ∑ j : Fin n, X j * (E - coordShiftNeg j E))
          = (C β + (2 : ℝ) • totalCoordPoly n) *
              ∑ j : Fin n, C (a j) * (E - coordShiftPos j E) := by
              rw [hsub_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [smul_eq_C_mul, map_ofNat]; ring
        _ = 0 := by rw [hfor0, mul_zero]
    rw [sub_eq_zero.mp hdiff]; exact hkBD
  rw [meixnerTotalDiffOp_apply, hbd,
    meixnerMinorDiffOp_typeTwoMeixnerPoly_of_le a (Nat.zero_le _) m hai, ← add_smul,
    show (Finset.univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = Finset.univ by ext j; simp]
  congr 1; ring

end TypeOneAndTwoMeixner

/-! ### 2. General Multivariate Meixner Polynomials and Main Theorem (M) -/

section MainTheoremM

private noncomputable def meixnerStepFactor {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (j : Fin n) (hj : (j : ℕ) + 1 < n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (![MvPolynomial.X j, tailCoordPoly j - C (tailDegSum m (j : ℕ))] :
      Fin 2 → MvPolynomial (Fin n) ℝ)
    (krawtchoukTypeTwoBivPoly (a j) (tailParamSum a j) (m ⟨(j : ℕ) + 1, hj⟩))

private lemma eval_meixnerStepFactor {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (j : Fin n) (hj : (j : ℕ) + 1 < n) (x : Fin n → ℝ) :
    eval x (meixnerStepFactor a m j hj) =
      eval ![x j, eval x (tailCoordPoly j) - tailDegSum m (j : ℕ)]
        (krawtchoukTypeTwoBivPoly (a j) (tailParamSum a j) (m ⟨(j : ℕ) + 1, hj⟩)) := by
  rw [meixnerStepFactor, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have hcomp : (eval x).comp (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ := by
    ext r; simp
  rw [hcomp]; congr 1; ext k; fin_cases k <;> simp

/-- Hierarchical product `R_M^{(r)}(x; a)` of shifted type-two Meixner polynomials over
indices `r ≤ j` with `j + 1 < n`. -/
noncomputable def meixnerTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
    MvPolynomial.aeval ![X j.1, tailCoordPoly j.1 - C (tailDegSum m (j.1 : ℕ))]
      (krawtchoukTypeTwoBivPoly (a j.1) (tailParamSum a j.1)
        (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩))

theorem meixnerTypeTwoProd_def {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    meixnerTypeTwoProd a m r =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
        MvPolynomial.aeval ![X j.1, tailCoordPoly j.1 - C (tailDegSum m (j.1 : ℕ))]
          (krawtchoukTypeTwoBivPoly (a j.1) (tailParamSum a j.1)
            (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩)) := rfl

@[simp, grind =]
theorem eval_meixnerTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ)
    (x : Fin n → ℝ) :
    eval x (meixnerTypeTwoProd a m r) =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
        eval ![x j.1, eval x (tailCoordPoly j.1) - tailDegSum m (j.1 : ℕ)]
          (krawtchoukTypeTwoBivPoly (a j.1) (tailParamSum a j.1)
            (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩)) := by
  rw [meixnerTypeTwoProd_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ eval_meixnerStepFactor a m j.1 _ x

private lemma meixnerTypeTwoProd_of_ge {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) {r : ℕ}
    (hr : n ≤ r + 1) : meixnerTypeTwoProd a m r = 1 := by
  rw [meixnerTypeTwoProd]
  exact Finset.prod_eq_one fun j _ ↦ False.elim (by have := (mem_filter.mp j.2).2; omega)

private lemma meixnerTypeTwoProd_eq_mul_succ {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) {r : ℕ}
    (hr : r + 1 < n) :
    meixnerTypeTwoProd a m r =
      meixnerStepFactor a m ⟨r, by omega⟩ hr * meixnerTypeTwoProd a m (r + 1) := by
  let S₀ := univ.filter fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n
  let S₁ := univ.filter fun j : Fin n ↦ r + 1 ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n
  let j₀ : {j : Fin n // j ∈ S₀} := ⟨⟨r, by omega⟩, mem_filter.mpr ⟨mem_univ _, le_rfl, hr⟩⟩
  rw [meixnerTypeTwoProd, ← mul_prod_erase S₀.attach _ (mem_attach _ j₀)]
  congr 1
  refine prod_bij (fun j hj ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ _, by
      have hne : j.1 ≠ ⟨r, by omega⟩ := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
      have hne' : (j.1 : ℕ) ≠ r := Fin.val_ne_of_ne hne
      have hm := (mem_filter.mp j.2).2; omega⟩⟩)
    (fun _ _ ↦ mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {x // x ∈ S₁} ↦ z.1) h))
    (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ _, by have hm := (mem_filter.mp j.2).2; omega⟩⟩,
      Finset.mem_erase.mpr ⟨fun h ↦ by
        have hv := congrArg (fun z : {x // x ∈ S₀} ↦ (z.1 : ℕ)) h
        have hm := (mem_filter.mp j.2).2.1; dsimp [j₀] at hv; omega, mem_attach _ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma meixnerTypeTwoProd_recursions {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j : Fin n, a j ≠ 0)
    (m : Fin n → ℕ) (r : ℕ) (x : Fin n → ℝ) :
    (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        a k * eval (x + Pi.single k 1) (meixnerTypeTwoProd a m r) =
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), a k) *
        eval x (meixnerTypeTwoProd a m r)) ∧
    (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        x k * eval (x - Pi.single k 1) (meixnerTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), x k) -
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          eval x (meixnerTypeTwoProd a m r)) := by
  have hind : ∀ d : ℕ, ∀ r : ℕ, n - r = d →
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
          a k * eval (x + Pi.single k 1) (meixnerTypeTwoProd a m r) =
        (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), a k) *
          eval x (meixnerTypeTwoProd a m r)) ∧
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
          x k * eval (x - Pi.single k 1) (meixnerTypeTwoProd a m r) =
        ((∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), x k) -
          ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
            eval x (meixnerTypeTwoProd a m r)) := by
    intro d; induction d with
    | zero =>
      intro r hdr; rw [meixnerTypeTwoProd_of_ge a m (by omega)]
      have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
        ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      simp [hemp]
    | succ d ih =>
      intro r hdr
      by_cases hr1 : n ≤ r + 1
      · rw [meixnerTypeTwoProd_of_ge a m hr1]
        have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
          ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
        simp [hemp]
      · push Not at hr1
        obtain ⟨ih_for, ih_back⟩ := ih (r + 1) (by omega)
        set i₀ : Fin n := ⟨r, by omega⟩
        set P := krawtchoukTypeTwoBivPoly (a i₀) (tailParamSum a i₀) (m ⟨r + 1, hr1⟩)
        set Q := meixnerStepFactor a m i₀ hr1
        set R := meixnerTypeTwoProd a m (r + 1)
        have hQev : ∀ z : Fin n → ℝ,
            eval z Q = eval ![z i₀, eval z (tailCoordPoly i₀) - tailDegSum m r] P :=
          fun z ↦ eval_meixnerStepFactor a m i₀ hr1 z
        have hR_inv : ∀ c : ℝ, eval (x + Pi.single i₀ c) R = eval x R := fun c ↦ by
          simp only [R, eval_meixnerTypeTwoProd]; refine prod_congr rfl fun j _ ↦ ?_
          have hm := (mem_filter.mp j.2).2.1
          have hne : j.1 ≠ i₀ := fun h ↦ by rw [h] at hm; simp [i₀] at hm
          refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec
            (krawtchoukTypeTwoBivPoly (a j.1) (tailParamSum a j.1)
              (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩))) ?_
          ext idx; fin_cases idx
          · simp [hne]
          · simp only [eval_tailCoordPoly, Pi.add_apply]
            change ∑ u ∈ univ.filter fun u : Fin n ↦ j.1 < u,
              (x u + (Pi.single i₀ c : Fin n → ℝ) u) - tailDegSum m (j.1 : ℕ) =
              ∑ u ∈ univ.filter fun u : Fin n ↦ j.1 < u, x u - tailDegSum m (j.1 : ℕ)
            congr 1; refine sum_congr rfl fun u hu ↦ ?_
            have hgt : i₀ < u :=
              lt_of_le_of_lt (show i₀ ≤ j.1 by rw [Fin.le_def]; simp [i₀]; omega)
                (mem_filter.mp hu).2
            simp [hgt.ne']
        have hQ_gt : ∀ {k : Fin n} (hk : r + 1 ≤ (k : ℕ)) (c : ℝ),
            eval (x + Pi.single k c) Q =
              eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r + c] P := fun {k} hk c ↦ by
          have hik : i₀ < k := by rw [Fin.lt_def]; simp [i₀]; omega
          rw [hQev]; refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec P) ?_
          ext idx; fin_cases idx
          · simp [hik.ne']
          · simp [eval_tailCoordPoly, sum_add_distrib, sum_pi_single', hik]
            ring
        have hQ_self : ∀ c : ℝ, eval (x + Pi.single i₀ c) Q =
            eval ![x i₀ + c, eval x (tailCoordPoly i₀) - tailDegSum m r] P := fun c ↦ by
          rw [hQev]; refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec P) ?_
          ext idx; fin_cases idx
          · simp
          · simp only [eval_tailCoordPoly, Pi.add_apply]
            change ∑ u ∈ univ.filter fun u : Fin n ↦ i₀ < u,
              (x u + (Pi.single i₀ c : Fin n → ℝ) u) - tailDegSum m r =
              ∑ u ∈ univ.filter fun u : Fin n ↦ i₀ < u, x u - tailDegSum m r
            congr 1; refine sum_congr rfl fun u hu ↦ by simp [ne_of_gt (mem_filter.mp hu).2]
        set S_r := univ.filter fun k : Fin n ↦ r ≤ (k : ℕ)
        set S_hi := univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ)
        have her : S_r.erase i₀ = S_hi := by
          ext ⟨k, hk⟩; simp only [S_r, S_hi, i₀, Finset.mem_erase, mem_filter, mem_univ,
            true_and, ne_eq, Fin.mk.injEq]; omega
        have hbiv_f := congrArg (eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r])
          (krawtchoukTypeTwoBivPoly_forward_recursion
            (a i₀) (tailParamSum a i₀) (m ⟨r + 1, hr1⟩) (ha i₀))
        have hbiv_b := congrArg (eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r])
          (krawtchoukTypeTwoBivPoly_backward_recursion (a i₀) (tailParamSum a i₀) (m ⟨r + 1, hr1⟩))
        rw [krawtchoukBivForwardOp_apply] at hbiv_f; rw [bivBackwardOp_apply] at hbiv_b
        simp only [map_add, map_mul, eval_C, eval_X, eval_bivShift, Matrix.cons_val_zero,
          Matrix.cons_val_one, add_zero] at hbiv_f hbiv_b
        have htail_a : ∑ k ∈ S_hi, a k = tailParamSum a i₀ := by
          rw [tailParamSum_def]; congr 1
        have htail_x : ∑ k ∈ S_hi, x k = eval x (tailCoordPoly i₀) := by
          rw [eval_tailCoordPoly]; congr 1
        rw [meixnerTypeTwoProd_eq_mul_succ a m hr1]
        change (∑ k ∈ S_r, a k * eval (x + Pi.single k 1) (Q * R) =
            (∑ k ∈ S_r, a k) * eval x (Q * R)) ∧
          (∑ k ∈ S_r, x k * eval (x - Pi.single k 1) (Q * R) =
            ((∑ k ∈ S_r, x k) - ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
              eval x (Q * R))
        have hi₀_mem : i₀ ∈ S_r := mem_filter.mpr ⟨mem_univ i₀, le_rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← add_sum_erase S_r _ hi₀_mem, her, ← add_sum_erase S_r a hi₀_mem, her, htail_a]
          simp only [map_mul, hR_inv 1, hQ_self 1, hQev x]
          have hhi : ∑ k ∈ S_hi, a k * (eval (x + Pi.single k 1) Q * eval (x + Pi.single k 1) R) =
              eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P *
                (tailParamSum a i₀ * eval x R) := by
            have : ∀ k ∈ S_hi, a k * (eval (x + Pi.single k 1) Q * eval (x + Pi.single k 1) R) =
                eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P *
                  (a k * eval (x + Pi.single k 1) R) :=
              fun k hk ↦ by rw [hQ_gt (mem_filter.mp hk).2 1]; ring
            rw [sum_congr rfl this, ← Finset.mul_sum, ih_for, htail_a]
          dsimp only [P] at hhi ⊢; rw [hhi]; linear_combination eval x R * hbiv_f
        · rw [← add_sum_erase S_r _ hi₀_mem, her, ← add_sum_erase S_r x hi₀_mem, her, htail_x]
          have hsub_single : ∀ u : Fin n, x - Pi.single u 1 = x + Pi.single u (-1) :=
            fun u ↦ by ext v; by_cases hv : v = u <;> simp [hv]; ring
          simp only [map_mul, hsub_single, hR_inv (-1), hQ_self (-1), hQev x]
          have hhi :
              ∑ k ∈ S_hi, x k * (eval (x + Pi.single k (-1)) Q * eval (x + Pi.single k (-1)) R) =
              eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r + (-1)] P *
                ((eval x (tailCoordPoly i₀) - tailDegSum m r) * eval x R) := by
            have : ∀ k ∈ S_hi,
                x k * (eval (x + Pi.single k (-1)) Q * eval (x + Pi.single k (-1)) R) =
                eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r + (-1)] P *
                  (x k * eval (x - Pi.single k 1) R) := fun k hk ↦ by
              rw [hQ_gt (mem_filter.mp hk).2 (-1), ← hsub_single]; ring
            rw [sum_congr rfl this, ← Finset.mul_sum, ih_back, htail_x, tailDegSum_def]
          have hm_split : (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) =
              (m ⟨r + 1, hr1⟩ : ℝ) + tailDegSum m r := by
            set T_r := univ.filter fun k : Fin n ↦ r < (k : ℕ)
            have her_m : T_r.erase ⟨r + 1, hr1⟩ =
                univ.filter fun k : Fin n ↦ r + 1 < (k : ℕ) := by
              ext ⟨k, hk⟩; simp only [T_r, Finset.mem_erase, mem_filter, mem_univ,
                true_and, ne_eq, Fin.mk.injEq]; omega
            rw [← add_sum_erase T_r _
              (mem_filter.mpr ⟨mem_univ ⟨r + 1, hr1⟩, Nat.lt_succ_self r⟩),
              her_m, tailDegSum_def]
          simp only [map_add, map_sub, eval_X, eval_C, Matrix.cons_val_zero,
            Matrix.cons_val_one] at hbiv_b
          dsimp only [P] at hhi ⊢; rw [hhi, hm_split]; linear_combination eval x R * hbiv_b
  exact hind (n - r) r rfl

private lemma meixnerMinorDiffOp_meixnerTypeTwoProd_self {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ j : Fin n, a j ≠ 0) (m : Fin n → ℕ) (r : ℕ) :
    meixnerMinorDiffOp a r (meixnerTypeTwoProd a m r) =
      (-((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j)) •
        meixnerTypeTwoProd a m r := by
  have hind : ∀ d : ℕ, ∀ r : ℕ, n - r = d →
      meixnerMinorDiffOp a r (meixnerTypeTwoProd a m r) =
        (-((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
            ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j)) •
          meixnerTypeTwoProd a m r := by
    intro d; induction d with
    | zero =>
      intro r hdr; rw [meixnerTypeTwoProd_of_ge a m (by omega)]
      have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
        ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      simp [hemp, meixnerMinorDiffOp_apply]
    | succ d ih =>
      intro r hdr
      by_cases hr1 : n ≤ r + 1
      · rw [meixnerTypeTwoProd_of_ge a m hr1]
        have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
          ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
        simp [hemp, meixnerMinorDiffOp_apply]
      · push Not at hr1
        have hih := ih (r + 1) (by omega)
        set i₀ : Fin n := ⟨r, by omega⟩
        set P := krawtchoukTypeTwoBivPoly (a i₀) (tailParamSum a i₀) (m ⟨r + 1, hr1⟩)
        set Q := meixnerStepFactor a m i₀ hr1
        set R := meixnerTypeTwoProd a m (r + 1)
        set S_r := univ.filter fun k : Fin n ↦ r ≤ (k : ℕ)
        set S_hi := univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ)
        have hi₀_mem : i₀ ∈ S_r := mem_filter.mpr ⟨mem_univ i₀, le_rfl⟩
        have her : S_r.erase i₀ = S_hi := by
          ext ⟨k, hk⟩; simp only [S_r, S_hi, i₀, Finset.mem_erase, mem_filter, mem_univ,
            true_and, ne_eq, Fin.mk.injEq]; omega
        have hQev : ∀ z : Fin n → ℝ,
            eval z Q = eval ![z i₀, eval z (tailCoordPoly i₀) - tailDegSum m r] P :=
          fun z ↦ eval_meixnerStepFactor a m i₀ hr1 z
        rw [meixnerTypeTwoProd_eq_mul_succ a m hr1]; refine MvPolynomial.funext fun x ↦ ?_
        obtain ⟨hrec_f, hrec_b⟩ := meixnerTypeTwoProd_recursions a ha m (r + 1) x
        have hQ_exch_ik : ∀ k ∈ S_hi,
            eval (x - Pi.single i₀ 1 + Pi.single k 1) Q =
              eval ![x i₀ - 1, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P := fun k hk ↦ by
          have hk_ge := (mem_filter.mp hk).2
          have hik : i₀ < k := by rw [Fin.lt_def]; simp [i₀]; omega
          rw [hQev]; refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec P) ?_
          ext idx; fin_cases idx
          · simp [hik.ne']
          · simp [eval_tailCoordPoly, sum_sub_distrib, sum_add_distrib, sum_pi_single', hik, i₀]
            ring
        have hQ_exch_ji : ∀ j ∈ S_hi,
            eval (x - Pi.single j 1 + Pi.single i₀ 1) Q =
              eval ![x i₀ + 1, eval x (tailCoordPoly i₀) - tailDegSum m r - 1] P := fun j hj ↦ by
          have hj_ge := (mem_filter.mp hj).2
          have hij : i₀ < j := by rw [Fin.lt_def]; simp [i₀]; omega
          rw [hQev]; refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec P) ?_
          ext idx; fin_cases idx
          · simp [hij.ne']
          · simp [eval_tailCoordPoly, sum_sub_distrib, sum_add_distrib, sum_pi_single', hij, i₀]
            ring
        have hQ_exch_jk : ∀ j ∈ S_hi, ∀ k ∈ S_hi,
            eval (x - Pi.single j 1 + Pi.single k 1) Q = eval x Q := fun j hj k hk ↦ by
          have hj_ge := (mem_filter.mp hj).2; have hk_ge := (mem_filter.mp hk).2
          have hij : i₀ < j := by rw [Fin.lt_def]; simp [i₀]; omega
          have hik : i₀ < k := by rw [Fin.lt_def]; simp [i₀]; omega
          rw [hQev, hQev]; refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec P) ?_
          ext idx; fin_cases idx
          · simp [hij.ne', hik.ne']
          · simp [eval_tailCoordPoly, sum_sub_distrib, sum_add_distrib, sum_pi_single', hij, hik]
        have hR_ik : ∀ k ∈ S_hi,
            eval (x - Pi.single i₀ 1 + Pi.single k 1) R = eval (x + Pi.single k 1) R := fun k _ ↦ by
          simp only [R, eval_meixnerTypeTwoProd]; refine prod_congr rfl fun j _ ↦ ?_
          have hm := (mem_filter.mp j.2).2.1
          have hji0 : j.1 ≠ i₀ := fun h ↦ by
            have := congrArg Fin.val h; simp [i₀] at this; omega
          refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec _) ?_
          ext idx; fin_cases idx
          · simp [hji0]
          · simp only [eval_tailCoordPoly, Pi.add_apply, Pi.sub_apply]
            change ∑ w ∈ univ.filter fun w : Fin n ↦ j.1 < w,
              (x w - (Pi.single i₀ 1 : Fin n → ℝ) w + (Pi.single k 1 : Fin n → ℝ) w) -
                tailDegSum m (j.1 : ℕ) =
              ∑ w ∈ univ.filter fun w : Fin n ↦ j.1 < w,
                (x w + (Pi.single k 1 : Fin n → ℝ) w) - tailDegSum m (j.1 : ℕ)
            congr 1; refine sum_congr rfl fun w hw ↦ ?_
            have hwi0 : w ≠ i₀ := fun h ↦ by
              have := congrArg Fin.val h; have hw' := (mem_filter.mp hw).2; rw [Fin.lt_def] at hw'
              simp [i₀] at this; omega
            simp [hwi0]
        have hR_ji : ∀ j ∈ S_hi,
            eval (x - Pi.single j 1 + Pi.single i₀ 1) R = eval (x - Pi.single j 1) R := fun j _ ↦ by
          simp only [R, eval_meixnerTypeTwoProd]; refine prod_congr rfl fun u _ ↦ ?_
          have hm := (mem_filter.mp u.2).2.1
          have hui0 : u.1 ≠ i₀ := fun h ↦ by
            have := congrArg Fin.val h; simp [i₀] at this; omega
          refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec _) ?_
          ext idx; fin_cases idx
          · simp [Pi.single_eq_of_ne hui0]
          · simp only [eval_tailCoordPoly, Pi.add_apply, Pi.sub_apply]
            change ∑ w ∈ univ.filter fun w : Fin n ↦ u.1 < w,
              (x w - (Pi.single j 1 : Fin n → ℝ) w + (Pi.single i₀ 1 : Fin n → ℝ) w) -
                tailDegSum m (u.1 : ℕ) =
              ∑ w ∈ univ.filter fun w : Fin n ↦ u.1 < w,
                (x w - (Pi.single j 1 : Fin n → ℝ) w) - tailDegSum m (u.1 : ℕ)
            congr 1; refine sum_congr rfl fun w hw ↦ ?_
            have hwi0 : w ≠ i₀ := fun h ↦ by
              have := congrArg Fin.val h; have hw' := (mem_filter.mp hw).2; rw [Fin.lt_def] at hw'
              simp [i₀] at this; omega
            simp [hwi0]
        have hred := congrArg (eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r])
          (krawtchoukReducedBivDiffOp_krawtchoukTypeTwoBivPoly
            (a i₀) (tailParamSum a i₀) (m ⟨r + 1, hr1⟩) (ha i₀))
        rw [krawtchoukReducedBivDiffOp_apply] at hred
        simp only [map_add, map_mul, map_sub, eval_X, eval_C, eval_bivShift, Matrix.cons_val_zero,
          Matrix.cons_val_one, Algebra.smul_def, algebraMap_eq] at hred
        have htail_a : ∑ k ∈ S_hi, a k = tailParamSum a i₀ := by
          rw [tailParamSum_def]; congr 1
        have htail_x : ∑ k ∈ S_hi, x k = eval x (tailCoordPoly i₀) := by
          rw [eval_tailCoordPoly]; congr 1
        have hmain_op : eval x (meixnerMinorDiffOp a r (Q * R)) =
            eval x Q * eval x (meixnerMinorDiffOp a (r + 1) R) -
            (∑ k ∈ S_hi, x i₀ * a k * (eval x Q * eval x R -
              eval ![x i₀ - 1, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P *
                eval (x + Pi.single k 1) R)) -
            (∑ j ∈ S_hi, x j * a i₀ * (eval x Q * eval x R -
              eval ![x i₀ + 1, eval x (tailCoordPoly i₀) - tailDegSum m r - 1] P *
                eval (x - Pi.single j 1) R)) := by
          rw [meixnerMinorDiffOp_apply, map_neg, map_sum, ← add_sum_erase S_r _ hi₀_mem, her]
          have h1 : eval x (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ i₀),
                X i₀ * C (a k) * (Q * R - coordShiftExch i₀ k (Q * R))) =
              ∑ k ∈ S_hi, x i₀ * a k * (eval x Q * eval x R -
                eval ![x i₀ - 1, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P *
                  eval (x + Pi.single k 1) R) := by
            rw [show (univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ i₀) = S_hi by
              ext ⟨k, hk⟩; simp only [S_hi, i₀, mem_filter, mem_univ, true_and, ne_eq, Fin.mk.injEq]
              omega, map_sum]
            refine sum_congr rfl fun k hk ↦ ?_
            simp only [map_mul, map_sub, eval_X, eval_C, eval_coordShiftExch,
              hQ_exch_ik k hk, hR_ik k hk]
          have h2 : ∑ j ∈ S_hi, eval x (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ j),
                X j * C (a k) * (Q * R - coordShiftExch j k (Q * R))) =
              -eval x Q * eval x (meixnerMinorDiffOp a (r + 1) R) +
                ∑ j ∈ S_hi, x j * a i₀ * (eval x Q * eval x R -
                  eval ![x i₀ + 1, eval x (tailCoordPoly i₀) - tailDegSum m r - 1] P *
                    eval (x - Pi.single j 1) R) := by
            rw [meixnerMinorDiffOp_apply, map_neg, neg_mul_neg, map_sum, mul_sum,
              ← sum_add_distrib]
            refine sum_congr rfl fun j hj ↦ ?_
            have hfilt_j : (univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ j) =
                insert i₀ (univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ) ∧ k ≠ j) := by
              ext k; simp only [i₀, mem_insert, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]
              have hjr : r + 1 ≤ (j : ℕ) := (mem_filter.mp hj).2; omega
            have hnot_in : i₀ ∉ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ) ∧ k ≠ j) := by
              simp [i₀]
            rw [hfilt_j, sum_insert hnot_in, map_add, add_comm, map_sum, map_sum, Finset.mul_sum]
            congr 1
            · refine sum_congr rfl fun k hk ↦ ?_
              simp only [map_mul, map_sub, eval_X, eval_C, eval_coordShiftExch,
                hQ_exch_jk j hj k (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.1⟩)]
              ring
            · simp only [map_mul, map_sub, eval_X, eval_C, eval_coordShiftExch,
                hQ_exch_ji j hj, hR_ji j hj]
          linear_combination -h1 - h2
        rw [hmain_op, hih]
        have hs1 : (∑ k ∈ S_hi, x i₀ * a k * (eval x Q * eval x R -
              eval ![x i₀ - 1, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P *
                eval (x + Pi.single k 1) R)) =
            x i₀ * tailParamSum a i₀ *
                eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r] P * eval x R -
              x i₀ * eval ![x i₀ - 1, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P *
                (tailParamSum a i₀ * eval x R) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hQev x]
          have : ∑ k ∈ S_hi, x i₀ * a k *
                (eval ![x i₀ - 1, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P *
                  eval (x + Pi.single k 1) R) =
              x i₀ * eval ![x i₀ - 1, eval x (tailCoordPoly i₀) - tailDegSum m r + 1] P *
                ∑ k ∈ S_hi, a k * eval (x + Pi.single k 1) R := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
          rw [this, hrec_f, ← Finset.mul_sum, htail_a]; ring
        have hs2 : (∑ j ∈ S_hi, x j * a i₀ * (eval x Q * eval x R -
              eval ![x i₀ + 1, eval x (tailCoordPoly i₀) - tailDegSum m r - 1] P *
                eval (x - Pi.single j 1) R)) =
            eval x (tailCoordPoly i₀) * a i₀ *
                eval ![x i₀, eval x (tailCoordPoly i₀) - tailDegSum m r] P * eval x R -
              a i₀ * eval ![x i₀ + 1, eval x (tailCoordPoly i₀) - tailDegSum m r - 1] P *
                ((eval x (tailCoordPoly i₀) - tailDegSum m r) * eval x R) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hQev x]
          have : ∑ j ∈ S_hi, x j * a i₀ *
                (eval ![x i₀ + 1, eval x (tailCoordPoly i₀) - tailDegSum m r - 1] P *
                  eval (x - Pi.single j 1) R) =
              a i₀ * eval ![x i₀ + 1, eval x (tailCoordPoly i₀) - tailDegSum m r - 1] P *
                ∑ j ∈ S_hi, x j * eval (x - Pi.single j 1) R := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
          rw [this, hrec_b, htail_x, tailDegSum_def]; ring
        have hm_split : (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) =
            (m ⟨r + 1, hr1⟩ : ℝ) + tailDegSum m r := by
          set T_r := univ.filter fun k : Fin n ↦ r < (k : ℕ)
          have her_m : T_r.erase ⟨r + 1, hr1⟩ = univ.filter fun k : Fin n ↦ r + 1 < (k : ℕ) := by
            ext ⟨k, hk⟩; simp only [T_r, Finset.mem_erase, mem_filter, mem_univ,
              true_and, ne_eq, Fin.mk.injEq]; omega
          rw [← add_sum_erase T_r _ (mem_filter.mpr ⟨mem_univ ⟨r + 1, hr1⟩, Nat.lt_succ_self r⟩),
            her_m, tailDegSum_def]
        have ha_split : (∑ j ∈ S_r, a j) = a i₀ + tailParamSum a i₀ := by
          rw [← add_sum_erase S_r a hi₀_mem, her, htail_a]
        rw [hs1, hs2, hm_split, ha_split]
        simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, eval_meixnerStepFactor,
          htail_a, hQev x, ← tailDegSum_def]
        dsimp only [P] at hred ⊢
        linear_combination -eval x R * hred
  exact hind (n - r) r rfl

private lemma meixnerMinorDiffOp_meixnerTypeTwoProd_of_le_op {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ j : Fin n, a j ≠ 0) (m : Fin n → ℕ) {r s : ℕ} (hrs : r ≤ s) :
    meixnerMinorDiffOp a s (meixnerTypeTwoProd a m r) =
      (-((∑ k ∈ univ.filter (fun k : Fin n ↦ s < (k : ℕ)), (m k : ℝ)) *
          ∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)), a j)) •
        meixnerTypeTwoProd a m r := by
  have hfac : ∃ Q : MvPolynomial (Fin n) ℝ,
      meixnerTypeTwoProd a m r = Q * meixnerTypeTwoProd a m s ∧
        ∀ u v : Fin n, s ≤ (u : ℕ) → s ≤ (v : ℕ) → coordShiftExch u v Q = Q := by
    induction s, hrs using Nat.le_induction with
    | base => exact ⟨1, by simp, fun _ _ _ _ ↦ map_one _⟩
    | succ s hrs ih =>
      rcases ih with ⟨Q, hQ_eq, hQ_inv⟩
      by_cases hs : s + 1 < n
      · refine ⟨Q * meixnerStepFactor a m ⟨s, by omega⟩ hs, ?_, ?_⟩
        · rw [hQ_eq, meixnerTypeTwoProd_eq_mul_succ a m hs, mul_assoc]
        · intro u v hu hv
          rw [map_mul, hQ_inv u v (by omega) (by omega)]; congr 1
          refine MvPolynomial.funext fun z ↦ ?_
          rw [eval_coordShiftExch, eval_meixnerStepFactor, eval_meixnerStepFactor]
          refine congrArg (fun vec : Fin 2 → ℝ ↦ eval vec
            (krawtchoukTypeTwoBivPoly (a ⟨s, by omega⟩) (tailParamSum a ⟨s, by omega⟩)
              (m ⟨s + 1, hs⟩))) ?_
          ext idx; fin_cases idx
          · simp [show (⟨s, by omega⟩ : Fin n) ≠ u by simp [Fin.ext_iff]; omega,
              show (⟨s, by omega⟩ : Fin n) ≠ v by simp [Fin.ext_iff]; omega]
          · have hu_mem : u ∈ univ.filter fun w : Fin n ↦ (⟨s, by omega⟩ : Fin n) < w := by
              simp [Fin.lt_def]; omega
            have hv_mem : v ∈ univ.filter fun w : Fin n ↦ (⟨s, by omega⟩ : Fin n) < w := by
              simp [Fin.lt_def]; omega
            simp [eval_tailCoordPoly, sum_sub_distrib, sum_add_distrib, sum_pi_single',
              hu_mem, hv_mem]
      · refine ⟨Q, ?_, fun u v hu hv ↦ hQ_inv u v (by omega) (by omega)⟩
        rw [hQ_eq, meixnerTypeTwoProd_of_ge a m (by omega), meixnerTypeTwoProd_of_ge a m (by omega)]
  rcases hfac with ⟨Q, hQ_eq, hQ_inv⟩
  conv_lhs => rw [hQ_eq, meixnerMinorDiffOp_apply]
  have hop :
      -(∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)),
        ∑ k ∈ univ.filter (fun k : Fin n ↦ s ≤ (k : ℕ) ∧ k ≠ j),
          X j * C (a k) * (Q * meixnerTypeTwoProd a m s -
            coordShiftExch j k (Q * meixnerTypeTwoProd a m s))) =
      Q * meixnerMinorDiffOp a s (meixnerTypeTwoProd a m s) := by
    rw [meixnerMinorDiffOp_apply, mul_neg, Finset.mul_sum]; congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    rw [map_mul, hQ_inv j k (mem_filter.mp hj).2 (mem_filter.mp hk).2.1]; ring
  rw [hop, meixnerMinorDiffOp_meixnerTypeTwoProd_self a ha m s, mul_smul_comm, ← hQ_eq]

/-- **Main Theorem (M)**: the general multivariate Meixner eigenpolynomial
`\mathcal{P}_{M\bm m}(\bm x; \bm a, \beta)` combining the hierarchical type-two product with
the shifted radial single-variable Meixner polynomial `M_{m_0}`. -/
noncomputable def multivariateMeixnerPoly {n : ℕ} [NeZero n] (a : Fin n → ℝ) (β : ℝ)
    (m : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  meixnerTypeTwoProd a m 0 *
    Polynomial.aeval (totalCoordPoly n - C (higherDegSum m))
      (sasakiMeixnerPoly (∑ i : Fin n, a i) (β + higherDegSum m) (m 0))

theorem multivariateMeixnerPoly_def {n : ℕ} [NeZero n] (a : Fin n → ℝ) (β : ℝ)
    (m : Fin n → ℕ) :
    multivariateMeixnerPoly a β m =
      meixnerTypeTwoProd a m 0 *
        Polynomial.aeval (totalCoordPoly n - C (higherDegSum m))
          (sasakiMeixnerPoly (∑ i : Fin n, a i) (β + higherDegSum m) (m 0)) := rfl

private lemma eval_radial_factor_m {n : ℕ} (d : ℝ) (p : Polynomial ℝ) (x : Fin n → ℝ) :
    eval x (Polynomial.aeval (totalCoordPoly n - C d) p) = p.eval (∑ i : Fin n, x i - d) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (eval x).comp (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ :=
    RingHom.ext fun r ↦ eval_C r
  rw [hcomp]; simp [eval_totalCoordPoly]

private lemma algHom_radial_factor_m {n : ℕ}
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) (d : ℝ) (p : Polynomial ℝ)
    (hq : φ (totalCoordPoly n - C d) = q) :
    φ (Polynomial.aeval (totalCoordPoly n - C d) p) = Polynomial.aeval q p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [map_mul, map_pow, AlgHom.commutes, hq]

/-- **Main Theorem (M)**: explicit pointwise hypergeometric expansion of
`multivariateMeixnerPoly a β m` as a product of terminating bivariate Pochhammer sums and the
terminating `₂F₁(1 - |a|⁻¹)` radial Meixner sum. -/
theorem eval_multivariateMeixnerPoly {n : ℕ} [NeZero n] (a : Fin n → ℝ) (β : ℝ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) :
    eval x (multivariateMeixnerPoly a β m) =
      (∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 < n)).attach,
        ∑ k ∈ range (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩ + 1),
          (-1 : ℝ) ^ k * ((m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩).choose k : ℝ) *
            (tailParamSum a j.1 / a j.1) ^ k *
            (ascPochhammer ℝ k).eval (-x j.1) *
            (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩ - k)).eval
              (-(∑ r ∈ univ.filter (fun r : Fin n ↦ j.1 < r), x r - tailDegSum m (j.1 : ℕ)))) *
        Hypergeometric.terminatingGeneralized (m 0)
          ![-(m 0 : ℝ), -(∑ i : Fin n, x i - higherDegSum m)]
          ![β + higherDegSum m] (1 - (∑ i : Fin n, a i)⁻¹) := by
  rw [multivariateMeixnerPoly_def, map_mul, eval_meixnerTypeTwoProd, eval_radial_factor_m,
    eval_sasakiMeixnerPoly_eq_terminatingGeneralized]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp j.2).2.2⟩⟩)
    (fun _ _ ↦ mem_attach _ _) (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ j.1, Nat.zero_le _, (mem_filter.mp j.2).2⟩⟩,
      mem_attach _ _, rfl⟩) fun j _ ↦ ?_
  rw [eval_krawtchoukTypeTwoBivPoly, eval_tailCoordPoly]

/-- Total-degree upper bound for `meixnerTypeTwoProd a m r`. -/
theorem totalDegree_meixnerTypeTwoProd_le {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    (meixnerTypeTwoProd a m r).totalDegree ≤
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), m k := by
  rw [meixnerTypeTwoProd_def, ← krawtchoukTypeTwoProd_def]
  exact totalDegree_krawtchoukTypeTwoProd_le a m r

/-- Total-degree upper bound `(multivariateMeixnerPoly a β m).totalDegree ≤ ∑ i : Fin n, m i`. -/
theorem totalDegree_multivariateMeixnerPoly_le {n : ℕ} [NeZero n] (a : Fin n → ℝ) (β : ℝ)
    (m : Fin n → ℕ) :
    (multivariateMeixnerPoly a β m).totalDegree ≤ ∑ i : Fin n, m i := by
  have hsum_m : (∑ i : Fin n, m i) =
      (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), m k) + m 0 := by
    have her : (univ : Finset (Fin n)).erase 0 = univ.filter fun k : Fin n ↦ 0 < (k : ℕ) := by
      ext k; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq, Fin.ext_iff,
        Fin.val_zero]; omega
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Fin n)), her, Nat.add_comm]
  rw [multivariateMeixnerPoly_def, hsum_m]
  set p := sasakiMeixnerPoly (∑ i : Fin n, a i) (β + higherDegSum m) (m 0)
  have hlin : (totalCoordPoly n - C (higherDegSum m)).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalCoordPoly_def]
      exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X (R := ℝ) i).le
    · rw [← map_neg C, totalDegree_C]; exact Nat.zero_le 1
  have h2 : (Polynomial.aeval (totalCoordPoly n - C (higherDegSum m)) p).totalDegree ≤ m 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (totalDegree_finsetSum_le (d := p.natDegree) fun k hk ↦ ?_).trans
      (natDegree_sasakiMeixnerPoly_le _ _ (m 0))
    calc (C (p.coeff k) * (totalCoordPoly n - C (higherDegSum m)) ^ k).totalDegree
        ≤ 0 + k * (totalCoordPoly n - C (higherDegSum m)).totalDegree :=
          (totalDegree_mul _ _).trans (add_le_add (by simp) (totalDegree_pow _ k))
      _ ≤ p.natDegree := by nlinarith [Polynomial.le_natDegree_of_mem_supp k hk]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_meixnerTypeTwoProd_le a m 0) h2)

/-- Every general multivariate Meixner polynomial with `m ∈ simplexLattice n M` lies in
`MvPolynomial.restrictTotalDegree (Fin n) ℝ M`. -/
theorem multivariateMeixnerPoly_mem_restrictTotalDegree {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (β : ℝ) {m : Fin n → ℕ} {M : ℕ} (hm : m ∈ simplexLattice n M) :
    multivariateMeixnerPoly a β m ∈ restrictTotalDegree (Fin n) ℝ M :=
  (mem_restrictTotalDegree (Fin n) M _).mpr
    ((totalDegree_multivariateMeixnerPoly_le a β m).trans (mem_simplexLattice.mp hm))

private lemma meixnerMinorDiffOp_mul_radial {n : ℕ} (a : Fin n → ℝ) (r : ℕ)
    (R : MvPolynomial (Fin n) ℝ) (d : ℝ) (p : Polynomial ℝ) :
    meixnerMinorDiffOp a r (R * Polynomial.aeval (totalCoordPoly n - C d) p) =
      meixnerMinorDiffOp a r R * Polynomial.aeval (totalCoordPoly n - C d) p := by
  rw [meixnerMinorDiffOp_apply, meixnerMinorDiffOp_apply, neg_mul, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinv := algHom_radial_factor_m (coordShiftExch j k).toAlgHom
    (totalCoordPoly n - C d) d p (by simp [map_sub])
  dsimp only [AlgEquiv.coe_toAlgHom] at hinv
  rw [map_mul, hinv]; ring

/-- **Main Theorem (M)** under Pochhammer and parameter nonvanishing:
`multivariateMeixnerPoly` is an eigenpolynomial of `meixnerTotalDiffOp a β` with eigenvalue
`|m|(1 - |a|)`. -/
theorem meixnerTotalDiffOp_multivariateMeixnerPoly_of_ne_zero {n : ℕ} [NeZero n]
    (a : Fin n → ℝ) (β : ℝ) (m : Fin n → ℕ) (ha : ∀ j : Fin n, a j ≠ 0)
    (hasum : ∑ i : Fin n, a i ≠ 0)
    (hβ : (ascPochhammer ℝ (m 0)).eval (β + higherDegSum m) ≠ 0) :
    meixnerTotalDiffOp a β (multivariateMeixnerPoly a β m) =
      (((∑ i : Fin n, m i : ℕ) : ℝ) * (1 - ∑ i : Fin n, a i)) •
        multivariateMeixnerPoly a β m := by
  set R := meixnerTypeTwoProd a m 0; set d := higherDegSum m
  set p := sasakiMeixnerPoly (∑ i : Fin n, a i) (β + d) (m 0)
  set ψ := Polynomial.aeval (totalCoordPoly n - C d) p
  have hminor : meixnerMinorDiffOp a 0 (R * ψ) = (-(d * ∑ i : Fin n, a i)) • (R * ψ) := by
    rw [meixnerMinorDiffOp_mul_radial, meixnerMinorDiffOp_meixnerTypeTwoProd_self a ha m 0,
      smul_mul_assoc]
    have huniv : (univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = univ := by ext j; simp
    rw [show (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), (m k : ℝ)) = d from rfl, huniv]
  have hbd : meixnerBirthDeathDiffOp a β (R * ψ) =
      ((m 0 : ℝ) * (1 - ∑ i : Fin n, a i) + d) • (R * ψ) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [meixnerBirthDeathDiffOp_apply, map_add, map_sum, map_sum]
    set S := ∑ i : Fin n, x i; set A := ∑ i : Fin n, a i
    have hψ_x : eval x ψ = p.eval (S - d) := eval_radial_factor_m d p x
    have hψ_pos : ∀ j : Fin n, eval (x + Pi.single j 1) ψ = p.eval (S - d + 1) := fun j ↦ by
      rw [← eval_coordShiftPos]
      have halg := algHom_radial_factor_m (coordShiftPos j).toAlgHom
        (totalCoordPoly n - C (d - 1)) d p (by simp [map_sub]; ring)
      change eval x ((coordShiftPos j).toAlgHom (Polynomial.aeval (totalCoordPoly n - C d) p)) = _
      rw [halg, eval_radial_factor_m]; congr 1; ring
    have hψ_neg : ∀ j : Fin n, eval (x - Pi.single j 1) ψ = p.eval (S - d - 1) := fun j ↦ by
      rw [← eval_coordShiftNeg]
      have halg := algHom_radial_factor_m (coordShiftNeg j).toAlgHom
        (totalCoordPoly n - C (d + 1)) d p (by simp [map_add]; ring)
      change eval x ((coordShiftNeg j).toAlgHom (Polynomial.aeval (totalCoordPoly n - C d) p)) = _
      rw [halg, eval_radial_factor_m]; congr 1; ring
    obtain ⟨hfor0, hback0⟩ := meixnerTypeTwoProd_recursions a ha m 0 x
    have huniv0 : (univ.filter fun k : Fin n ↦ 0 ≤ (k : ℕ)) = univ := by ext k; simp
    have hd0 : (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), (m k : ℝ)) = d := rfl
    rw [huniv0] at hfor0; rw [huniv0, hd0] at hback0
    have hsum_birth : ∑ j : Fin n, (β + S) * a j *
          (eval x R * p.eval (S - d) - eval (x + Pi.single j 1) R * p.eval (S - d + 1)) =
        (β + S) * A * (p.eval (S - d) - p.eval (S - d + 1)) * eval x R := by
      have h1 : ∀ j : Fin n, (β + S) * a j *
            (eval x R * p.eval (S - d) - eval (x + Pi.single j 1) R * p.eval (S - d + 1)) =
          (β + S) * p.eval (S - d) * eval x R * a j -
            (β + S) * p.eval (S - d + 1) * (a j * eval (x + Pi.single j 1) R) :=
        fun j ↦ by ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfor0]
      dsimp only [A, R]; ring
    have hsum_death : ∑ j : Fin n, x j *
          (eval x R * p.eval (S - d) - eval (x - Pi.single j 1) R * p.eval (S - d - 1)) =
        (S * p.eval (S - d) - (S - d) * p.eval (S - d - 1)) * eval x R := by
      have h1 : ∀ j : Fin n, x j *
            (eval x R * p.eval (S - d) - eval (x - Pi.single j 1) R * p.eval (S - d - 1)) =
          p.eval (S - d) * eval x R * x j -
            p.eval (S - d - 1) * (x j * eval (x - Pi.single j 1) R) :=
        fun j ↦ by ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hback0]
      dsimp only [S, R]; ring
    have huni := congrArg (fun q : Polynomial ℝ ↦ q.eval (S - d))
      (sasakiMeixnerPoly_diffEq_param A (β + d) (m 0) hasum hβ)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp] at huni
    simp only [map_sub, map_add, map_mul, eval_C, eval_X, eval_totalCoordPoly,
      eval_coordShiftPos, eval_coordShiftNeg, hψ_x, hψ_pos, hψ_neg, Algebra.smul_def,
      algebraMap_eq]
    rw [show (∑ r : Fin n, x r) = S from rfl, hsum_birth, hsum_death]
    dsimp only [p, A, d] at huni ⊢; linear_combination eval x R * huni
  rw [multivariateMeixnerPoly_def, meixnerTotalDiffOp_apply, hbd, hminor, ← add_smul]
  congr 1
  have herase : (univ : Finset (Fin n)).erase 0 = univ.filter fun k : Fin n ↦ 0 < (k : ℕ) := by
    ext k; simp only [Finset.mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq,
      Fin.ext_iff, Fin.val_zero]; omega
  have hm_sum : ((∑ i : Fin n, m i : ℕ) : ℝ) = (m 0 : ℝ) + d := by
    dsimp only [d]; rw [Nat.cast_sum, ← Finset.add_sum_erase univ _ (mem_univ (0 : Fin n)),
      herase, higherDegSum_def]
  rw [hm_sum]; ring

/-- **Main Theorem (M)**: for positive parameters `a_i > 0` and `β > 0`,
`multivariateMeixnerPoly a β m` is an eigenpolynomial of `meixnerTotalDiffOp a β` with
eigenvalue `|m|(1 - |a|)`. -/
theorem meixnerTotalDiffOp_multivariateMeixnerPoly {n : ℕ} [NeZero n] {a : Fin n → ℝ} {β : ℝ}
    (ha : ∀ i, 0 < a i) (hβ : 0 < β) (m : Fin n → ℕ) :
    meixnerTotalDiffOp a β (multivariateMeixnerPoly a β m) =
      (((∑ i : Fin n, m i : ℕ) : ℝ) * (1 - ∑ i : Fin n, a i)) •
        multivariateMeixnerPoly a β m := by
  have hd_nn : 0 ≤ higherDegSum m := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg (m k)
  exact meixnerTotalDiffOp_multivariateMeixnerPoly_of_ne_zero a β m (fun j ↦ (ha j).ne')
    (Finset.sum_pos (fun i _ ↦ ha i) ⟨0, mem_univ 0⟩).ne'
    (ascPochhammer_pos (m 0) _ (by linarith)).ne'

/-- **Main Theorem (M) (sharp form of `\label{HtieqM}`)**: for every nested exchange operator
`meixnerMinorDiffOp a r` (`r = i - 1` for `i = 1, \ldots, n - 1`), `multivariateMeixnerPoly a β m`
has eigenvalue `-(\sum_{k > r} m_k)(\sum_{j \ge r} a_j)`. -/
theorem meixnerMinorDiffOp_multivariateMeixnerPoly {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (β : ℝ) (m : Fin n → ℕ) (r : ℕ) (ha : ∀ j : Fin n, a j ≠ 0) :
    meixnerMinorDiffOp a r (multivariateMeixnerPoly a β m) =
      (-((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j)) •
        multivariateMeixnerPoly a β m := by
  rw [multivariateMeixnerPoly_def, meixnerMinorDiffOp_mul_radial,
    meixnerMinorDiffOp_meixnerTypeTwoProd_of_le_op a ha m (Nat.zero_le r), smul_mul_assoc]

/-- Concrete counterexample showing that the literal eigenvalue formula
`-|m|(\sum_{j=i}^n a_j)` written in eq. `\label{HtieqM}` of `arXiv:2305.09170v3` fails for
`n = 2`, `a = ![1, 1]`, `β = 1`, `m = ![1, 0]` (`r = 0`, i.e. `i = 1`). -/
theorem meixnerMinorDiffOp_multivariateMeixnerPoly_paper_disproof :
    let a : Fin 2 → ℝ := ![1, 1]
    let m : Fin 2 → ℕ := ![1, 0]
    meixnerMinorDiffOp a 0 (multivariateMeixnerPoly a 1 m) ≠
      (-(((∑ i : Fin 2, m i : ℕ) : ℝ) *
          ∑ j ∈ univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1), a j)) •
        multivariateMeixnerPoly a 1 m := by
  intro a m heq
  have hd : higherDegSum m = 0 := by
    rw [higherDegSum_def, Finset.sum_filter, Fin.sum_univ_two]; simp [m]
  have hzero : meixnerMinorDiffOp a 0 (multivariateMeixnerPoly a 1 m) = 0 := by
    rw [meixnerMinorDiffOp_multivariateMeixnerPoly a 1 m 0 (fun j ↦ by fin_cases j <;> simp [a]),
      show (∑ k ∈ univ.filter (fun k : Fin 2 ↦ 0 < (k : ℕ)), (m k : ℝ)) = higherDegSum m from rfl,
      hd, zero_mul, neg_zero, zero_smul]
  have heval := congrArg (eval ![0, 0]) (hzero.symm.trans heq)
  rw [map_zero] at heval
  have hP0 : eval (![0, 0] : Fin 2 → ℝ) (multivariateMeixnerPoly a 1 m) = 1 := by
    rw [multivariateMeixnerPoly_def, map_mul, eval_radial_factor_m,
      meixnerTypeTwoProd_eq_mul_succ a m (by decide), map_mul,
      meixnerTypeTwoProd_of_ge a m (by decide), map_one, mul_one, eval_meixnerStepFactor,
      show m ⟨1, by decide⟩ = 0 from rfl, krawtchoukTypeTwoBivPoly_zero, map_one, one_mul]
    simp [hd]
  have hsum_m : ((∑ i : Fin 2, m i : ℕ) : ℝ) = 1 := by rw [Fin.sum_univ_two]; simp [m]
  have hsum_a : ∑ j ∈ univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1), a j = 2 := by
    rw [show (univ.filter fun j : Fin 2 ↦ 0 ≤ j.1) = univ by ext j; simp, Fin.sum_univ_two]
    simp [a]; norm_num
  simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, hP0, hsum_m, hsum_a] at heval
  norm_num at heval

private lemma tendsto_ascPochhammer_div_pow_m (c d : ℝ) (k : ℕ) :
    Tendsto (fun b : ℝ ↦ (ascPochhammer ℝ k).eval (c * b + d) / b ^ k) atTop (nhds (c ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ᶠ b : ℝ in atTop,
        ((ascPochhammer ℝ k).eval (c * b + d) / b ^ k) * (c + (d + (k : ℝ)) / b) =
          (ascPochhammer ℝ (k + 1)).eval (c * b + d) / b ^ (k + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, pow_succ]; field_simp [hb.ne']; ring
    refine Tendsto.congr' hstep ?_
    simpa [pow_succ, add_zero] using
      ih.mul (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))

/-- **Hahn-to-Meixner scaling limit**: under `a_j ↦ -b * a_j` and `N ↦ -β`
as `b → +∞`, `multivariateHahnPoly` (normalized by the angular Pochhammer factors) converges to
`(-1)^{∑_{k > 0} m_k} * multivariateMeixnerPoly a β m`. -/
theorem tendsto_eval_multivariateHahnPoly_div_ascPochhammer_eq_meixner {n : ℕ} [NeZero n]
    (a : Fin n → ℝ) (β : ℝ) (m : Fin n → ℕ) (x : Fin n → ℝ)
    (ha : ∀ j : Fin n, a j ≠ 0) (hasum : ∑ i : Fin n, a i ≠ 0) :
    Tendsto (fun b : ℝ ↦ eval x (multivariateHahnPoly (fun j ↦ -b * a j) b (-β) m) /
        ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 < n)).attach,
          (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩)).eval (-b * a j.1))
      atTop (nhds ((-1 : ℝ) ^ (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), m k) *
        eval x (multivariateMeixnerPoly a β m))) := by
  let S := (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 < n)).attach
  have hrew : ∀ b : ℝ,
      eval x (multivariateHahnPoly (fun j ↦ -b * a j) b (-β) m) /
        ∏ j ∈ S, (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩)).eval
          (-b * a j.1) =
      (∏ j ∈ S, eval ![x j.1, eval x (tailCoordPoly j.1) - tailDegSum m (j.1 : ℕ)]
          (hahnTypeTwoBivPoly (-b * a j.1) (-b * tailParamSum a j.1 + 2 * tailDegSum m (j.1 : ℕ))
            (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩)) /
        (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩)).eval (-b * a j.1)) *
      (hahnPoly (-b * ∑ i : Fin n, a i + 2 * higherDegSum m) b (-β - higherDegSum m) (m 0)).eval
        (∑ i : Fin n, x i - higherDegSum m) := fun b ↦ by
    have hnum_eq :
        (∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ 0 ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
          eval ![x j.1, eval x (tailCoordPoly j.1) - tailDegSum m (j.1 : ℕ)]
            (hahnTypeTwoBivPoly (-b * a j.1)
              (tailParamSum (fun r ↦ -b * a r) j.1 + 2 * tailDegSum m (j.1 : ℕ))
              (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩))) =
        ∏ j ∈ S, eval ![x j.1, eval x (tailCoordPoly j.1) - tailDegSum m (j.1 : ℕ)]
          (hahnTypeTwoBivPoly (-b * a j.1) (-b * tailParamSum a j.1 + 2 * tailDegSum m (j.1 : ℕ))
            (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩)) :=
      Finset.prod_bij (fun j _ ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp j.2).2.2⟩⟩)
        (fun _ _ ↦ mem_attach _ _) (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
        (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ j.1, Nat.zero_le _, (mem_filter.mp j.2).2⟩⟩,
          mem_attach _ _, rfl⟩) fun j _ ↦ by
        rw [show tailParamSum (fun r ↦ -b * a r) j.1 = -b * tailParamSum a j.1 by
          simp only [tailParamSum_def, ← Finset.mul_sum]]
    rw [multivariateHahnPoly_def, map_mul, eval_hahnTypeTwoProd, hnum_eq, eval_radial_factor_m,
      mul_div_right_comm, ← Finset.prod_div_distrib, ← Finset.mul_sum]
  change Tendsto (fun b : ℝ ↦ eval x (multivariateHahnPoly (fun j ↦ -b * a j) b (-β) m) /
    ∏ j ∈ S, (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩)).eval
      (-b * a j.1)) atTop _
  simp_rw [hrew]
  have hbiv_lim : ∀ (α γ d x₀ y₀ : ℝ) (deg : ℕ), α ≠ 0 →
      Tendsto (fun b : ℝ ↦ eval ![x₀, y₀] (hahnTypeTwoBivPoly (-b * α) (-b * γ + 2 * d) deg) /
          (ascPochhammer ℝ deg).eval (-b * α)) atTop
        (nhds ((-1 : ℝ) ^ deg * eval ![x₀, y₀] (krawtchoukTypeTwoBivPoly α γ deg))) := by
    intro α γ d x₀ y₀ deg hα
    have hbiv_rew : ∀ b : ℝ,
        eval ![x₀, y₀] (hahnTypeTwoBivPoly (-b * α) (-b * γ + 2 * d) deg) /
          (ascPochhammer ℝ deg).eval (-b * α) =
        (-1 : ℝ) ^ deg * ∑ k ∈ range (deg + 1), (-1 : ℝ) ^ k * (deg.choose k : ℝ) *
          (((ascPochhammer ℝ k).eval ((-γ) * b + (2 * d + ((deg - k : ℕ) : ℝ))) *
              (ascPochhammer ℝ (deg - k)).eval ((-α) * b + (k : ℝ))) /
            (ascPochhammer ℝ deg).eval ((-α) * b + 0)) *
          (ascPochhammer ℝ k).eval (-x₀) * (ascPochhammer ℝ (deg - k)).eval (-y₀) := fun b ↦ by
      rw [eval_hahnTypeTwoBivPoly, ← sum_range_reflect, sum_div, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ deg := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hch : (deg.choose (deg - k) : ℝ) = (deg.choose k : ℝ) := by
        exact_mod_cast Nat.choose_symm hkm
      have hneg : (-1 : ℝ) ^ deg * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (deg - k) := by
        have h1 : (-1 : ℝ) ^ deg = (-1 : ℝ) ^ (deg - k) * (-1 : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkm]
        calc (-1 : ℝ) ^ deg * (-1 : ℝ) ^ k =
              (-1 : ℝ) ^ (deg - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [h1]; ring
          _ = (-1 : ℝ) ^ (deg - k) := by rw [← mul_pow]; norm_num
      rw [show deg + 1 - 1 - k = deg - k by omega, Nat.sub_sub_self hkm, hch, ← hneg,
        show -b * γ + 2 * d + ((deg - k : ℕ) : ℝ) =
          (-γ) * b + (2 * d + ((deg - k : ℕ) : ℝ)) by ring,
        show -b * α + (deg : ℝ) - ((deg - k : ℕ) : ℝ) = (-α) * b + (k : ℝ) by
          rw [Nat.cast_sub hkm]; ring,
        show -b * α = (-α) * b + 0 by ring]; ring
    simp_rw [hbiv_rew, eval_krawtchoukTypeTwoBivPoly, mul_sum]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hkm : k ≤ deg := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hratio : Tendsto (fun b : ℝ ↦
        ((ascPochhammer ℝ k).eval ((-γ) * b + (2 * d + ((deg - k : ℕ) : ℝ))) *
            (ascPochhammer ℝ (deg - k)).eval ((-α) * b + (k : ℝ))) /
          (ascPochhammer ℝ deg).eval ((-α) * b + 0)) atTop (nhds ((γ / α) ^ k)) := by
      have hdiv : ∀ᶠ b : ℝ in atTop,
          (((ascPochhammer ℝ k).eval ((-γ) * b + (2 * d + ((deg - k : ℕ) : ℝ))) / b ^ k) *
              ((ascPochhammer ℝ (deg - k)).eval ((-α) * b + (k : ℝ)) / b ^ (deg - k))) /
            ((ascPochhammer ℝ deg).eval ((-α) * b + 0) / b ^ deg) =
          ((ascPochhammer ℝ k).eval ((-γ) * b + (2 * d + ((deg - k : ℕ) : ℝ))) *
              (ascPochhammer ℝ (deg - k)).eval ((-α) * b + (k : ℝ))) /
            (ascPochhammer ℝ deg).eval ((-α) * b + 0) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        rw [div_mul_div_comm, show b ^ k * b ^ (deg - k) = b ^ deg by
          rw [← pow_add, Nat.add_sub_of_le hkm], div_div_div_cancel_right₀ (pow_ne_zero deg hb.ne')]
      have hlim : ((-γ) ^ k * (-α) ^ (deg - k)) / (-α) ^ deg = (γ / α) ^ k := by
        rw [show (-α) ^ deg = (-α) ^ k * (-α) ^ (deg - k) by rw [← pow_add, Nat.add_sub_of_le hkm],
          mul_div_mul_right _ _ (pow_ne_zero (deg - k) (neg_ne_zero.mpr hα)),
          ← div_pow, neg_div_neg_eq]
      rw [← hlim]
      exact Tendsto.congr' hdiv (((tendsto_ascPochhammer_div_pow_m (-γ) _ k).mul
        (tendsto_ascPochhammer_div_pow_m (-α) _ (deg - k))).div
        (tendsto_ascPochhammer_div_pow_m (-α) 0 deg) (pow_ne_zero deg (neg_ne_zero.mpr hα)))
    let c₀ : ℝ := (-1 : ℝ) ^ deg * ((-1 : ℝ) ^ k * (deg.choose k : ℝ))
    let c₁ : ℝ := (ascPochhammer ℝ k).eval (-x₀) * (ascPochhammer ℝ (deg - k)).eval (-y₀)
    rw [show (-1 : ℝ) ^ deg * ((-1 : ℝ) ^ k * (deg.choose k : ℝ) * (γ / α) ^ k *
        (ascPochhammer ℝ k).eval (-x₀) * (ascPochhammer ℝ (deg - k)).eval (-y₀)) =
        c₀ * (γ / α) ^ k * c₁ by dsimp [c₀, c₁]; ring]
    refine (((tendsto_const_nhds (x := c₀)).mul hratio).mul
      (tendsto_const_nhds (x := c₁))).congr fun b ↦ ?_
    dsimp only [c₀, c₁]
    rw [show (-γ) * b + (2 * d + ((deg - k : ℕ) : ℝ)) = -(γ * b) + d * 2 + ((deg - k : ℕ) : ℝ) by
      ring, show (-α) * b + (k : ℝ) = -(b * α) + (k : ℝ) by ring,
      show (-α) * b + 0 = -(b * α) by ring]; ring
  have hprod_lim := tendsto_finsetProd S fun j _ ↦
    hbiv_lim (a j.1) (tailParamSum a j.1) (tailDegSum m (j.1 : ℕ)) (x j.1)
      (eval x (tailCoordPoly j.1) - tailDegSum m (j.1 : ℕ))
      (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩) (ha j.1)
  have hrad_lim : Tendsto (fun b : ℝ ↦
      (hahnPoly (-b * ∑ i : Fin n, a i + 2 * higherDegSum m) b (-β - higherDegSum m) (m 0)).eval
        (∑ i : Fin n, x i - higherDegSum m)) atTop
      (nhds ((sasakiMeixnerPoly (∑ i : Fin n, a i) (β + higherDegSum m) (m 0)).eval
        (∑ i : Fin n, x i - higherDegSum m))) := by
    set A := ∑ i : Fin n, a i; set d := higherDegSum m
    simp_rw [eval_hahnPoly, eval_sasakiMeixnerPoly]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hdiv : ∀ᶠ b : ℝ in atTop,
        ((ascPochhammer ℝ k).eval ((1 - A) * b + (2 * d + (m 0 : ℝ) - 1)) / b ^ k) /
          ((ascPochhammer ℝ k).eval ((-A) * b + 2 * d) / b ^ k) =
        (ascPochhammer ℝ k).eval ((1 - A) * b + (2 * d + (m 0 : ℝ) - 1)) /
          (ascPochhammer ℝ k).eval ((-A) * b + 2 * d) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      exact div_div_div_cancel_right₀ (pow_ne_zero k hb.ne') _ _
    have hlim := Tendsto.congr' hdiv ((tendsto_ascPochhammer_div_pow_m (1 - A) _ k).div
      (tendsto_ascPochhammer_div_pow_m (-A) (2 * d) k) (pow_ne_zero k (neg_ne_zero.mpr hasum)))
    rw [show (1 - A) ^ k / (-A) ^ k = (1 - A⁻¹) ^ k by
      rw [← div_pow, show (1 - A) / (-A) = 1 - A⁻¹ by field_simp [hasum]; ring]] at hlim
    refine ((tendsto_const_nhds (x := (ascPochhammer ℝ k).eval (-(m 0 : ℝ)) *
      (ascPochhammer ℝ k).eval (-(∑ i : Fin n, x i - d)) /
        ((ascPochhammer ℝ k).eval (β + d) * (k.factorial : ℝ)))).mul hlim).congr fun b ↦ ?_
    rw [show -(-β - d) = β + d by ring,
      show (m 0 : ℝ) + (-b * A + 2 * d) + b - 1 = (1 - A) * b + (2 * d + (m 0 : ℝ) - 1) by ring,
      show -b * A + 2 * d = (-A) * b + 2 * d by ring]
    ring
  have hlim_eq : (∏ c ∈ S, (-1 : ℝ) ^ m ⟨(c.1 : ℕ) + 1, (Finset.mem_filter.mp c.2).2⟩ *
      eval ![x c.1, eval x (tailCoordPoly c.1) - tailDegSum m (c.1 : ℕ)]
        (krawtchoukTypeTwoBivPoly (a c.1) (tailParamSum a c.1)
          (m ⟨(c.1 : ℕ) + 1, (Finset.mem_filter.mp c.2).2⟩))) *
      (sasakiMeixnerPoly (∑ i : Fin n, a i) (β + higherDegSum m) (m 0)).eval
        (∑ i : Fin n, x i - higherDegSum m) =
      (-1 : ℝ) ^ (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), m k) *
        eval x (multivariateMeixnerPoly a β m) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hdeg_eq : (∑ j ∈ S, m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩) =
        ∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), m k := by
      refine Finset.sum_bij (fun j _ ↦ ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩)
        (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, Nat.succ_pos _⟩)
        (fun j₁ _ j₂ _ h ↦ Subtype.ext (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))
        (fun k hk ↦ by
          have hkpos : 0 < (k : ℕ) := (mem_filter.mp hk).2
          exact ⟨⟨⟨(k : ℕ) - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩⟩,
            mem_attach _ _, Fin.ext (by dsimp; omega)⟩) (fun _ _ ↦ rfl)
    have hS0 :
        (Finset.univ.filter (fun j : Fin n ↦ 0 ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach = S := by
      dsimp [S]; congr 1
    rw [hdeg_eq, multivariateMeixnerPoly_def, map_mul, eval_meixnerTypeTwoProd, hS0,
      eval_radial_factor_m, mul_assoc]; rfl
  rw [← hlim_eq]
  exact hprod_lim.mul hrad_lim

/-- **Main Theorem (M)**: distinct general multivariate Meixner
polynomials `multivariateMeixnerPoly a β m` and `multivariateMeixnerPoly a β m'` (`m ≠ m'`) are
orthogonal under the negative multinomial distribution `negMultinomialWeight a β`. -/
theorem tsum_multivariateMeixnerPoly_mul_negMultinomialWeight_eq_zero {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} {β : ℝ} (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β)
    {m m' : Fin n → ℕ} (hmm : m ≠ m') :
    ∑' x : Fin n → ℕ,
      eval (fun r ↦ (x r : ℝ)) (multivariateMeixnerPoly a β m) *
        eval (fun r ↦ (x r : ℝ)) (multivariateMeixnerPoly a β m') *
        negMultinomialWeight a β x = 0 := by
  let ev : MvPolynomial (Fin n) ℝ → (Fin n → ℕ) → ℝ := fun f x ↦ eval (fun r ↦ (x r : ℝ)) f
  let w : (Fin n → ℕ) → ℝ := negMultinomialWeight a β
  let P : (Fin n → ℕ) → MvPolynomial (Fin n) ℝ := multivariateMeixnerPoly a β
  have horth : ∀ (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (c₁ c₂ : ℝ),
      (∀ p q, (∑' x, ev (T p) x * ev q x * w x) = ∑' x, ev p x * ev (T q) x * w x) →
      T (P m) = c₁ • P m → T (P m') = c₂ • P m' → c₁ ≠ c₂ →
      ∑' x, ev (P m) x * ev (P m') x * w x = 0 := by
    intro T c₁ c₂ hsymm hp hq hne
    have h := hsymm (P m) (P m'); rw [hp, hq] at h
    have hs : Summable fun x : Fin n → ℕ ↦ ev (P m) x * ev (P m') x * w x := by
      simpa [ev, w, map_mul] using summable_eval_mul_negMultinomialWeight ha hsum hβ (P m * P m')
    have hL : (∑' x, ev (c₁ • P m) x * ev (P m') x * w x) =
        c₁ * ∑' x, ev (P m) x * ev (P m') x * w x := by
      rw [← hs.tsum_mul_left]; exact tsum_congr fun x ↦ by
        simp only [ev, Algebra.smul_def, algebraMap_eq, map_mul, eval_C]; ring
    have hR : (∑' x, ev (P m) x * ev (c₂ • P m') x * w x) =
        c₂ * ∑' x, ev (P m) x * ev (P m') x * w x := by
      rw [← hs.tsum_mul_left]; exact tsum_congr fun x ↦ by
        simp only [ev, Algebra.smul_def, algebraMap_eq, map_mul, eval_C]; ring
    rw [hL, hR] at h
    exact (mul_eq_zero.mp (by linear_combination h : (c₁ - c₂) * _ = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  by_cases hsum_eq : (∑ i : Fin n, m i) ≠ (∑ i : Fin n, m' i)
  · have hne_sum : (((∑ i : Fin n, m i : ℕ) : ℝ)) ≠ (((∑ i : Fin n, m' i : ℕ) : ℝ)) := by
      exact_mod_cast hsum_eq
    exact horth (meixnerTotalDiffOp a β)
      (((∑ i : Fin n, m i : ℕ) : ℝ) * (1 - ∑ i : Fin n, a i))
      (((∑ i : Fin n, m' i : ℕ) : ℝ) * (1 - ∑ i : Fin n, a i))
      (tsum_eval_meixnerTotalDiffOp_mul_negMultinomialWeight_symm ha hsum hβ)
      (meixnerTotalDiffOp_multivariateMeixnerPoly ha hβ m)
      (meixnerTotalDiffOp_multivariateMeixnerPoly ha hβ m')
      (fun heq ↦ mul_ne_zero (sub_ne_zero.mpr hne_sum) (sub_pos.mpr hsum).ne'
        (by linear_combination heq))
  · push Not at hsum_eq
    have hex : ∃ r : Fin n,
        (∑ k ∈ univ.filter (fun k : Fin n ↦ (r : ℕ) < (k : ℕ)), m k) ≠
        (∑ k ∈ univ.filter (fun k : Fin n ↦ (r : ℕ) < (k : ℕ)), m' k) := by
      by_contra hall; push Not at hall
      refine hmm (funext fun i ↦ ?_)
      have hge : ∀ s : ℕ, s ≤ n →
          (∑ k ∈ univ.filter (fun k : Fin n ↦ s ≤ (k : ℕ)), m k) =
          (∑ k ∈ univ.filter (fun k : Fin n ↦ s ≤ (k : ℕ)), m' k) := by
        intro s _; cases s with
        | zero =>
          simpa [show (univ.filter fun k : Fin n ↦ 0 ≤ (k : ℕ)) = univ by ext k; simp] using hsum_eq
        | succ s =>
          have hs : s < n := by omega
          have hfilt : (univ.filter fun k : Fin n ↦ s + 1 ≤ (k : ℕ)) =
              univ.filter fun k : Fin n ↦ (⟨s, hs⟩ : Fin n).1 < (k : ℕ) := by
            ext k; simp only [mem_filter, mem_univ, true_and]; omega
          rw [hfilt]; exact hall ⟨s, hs⟩
      have h1 := hge (i : ℕ) i.2.le; have h2 := hge ((i : ℕ) + 1) i.2
      have her : (univ.filter fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ)).erase i =
          univ.filter fun k : Fin n ↦ (i : ℕ) + 1 ≤ (k : ℕ) := by
        ext k; simp only [Finset.mem_erase, mem_filter, mem_univ, true_and, ne_eq,
          Fin.ext_iff]; omega
      rw [← add_sum_erase (univ.filter fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ)) m
            (mem_filter.mpr ⟨mem_univ i, le_rfl⟩), her,
          ← add_sum_erase (univ.filter fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ)) m'
            (mem_filter.mpr ⟨mem_univ i, le_rfl⟩), her, h2] at h1
      omega
    obtain ⟨r, hr⟩ := hex
    have ha_ne : ∀ j : Fin n, a j ≠ 0 := fun j ↦ (ha j).ne'
    have hasum_pos : 0 < ∑ j ∈ univ.filter (fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ)), a j :=
      Finset.sum_pos (fun j _ ↦ ha j) ⟨r, by simp⟩
    refine horth (meixnerMinorDiffOp a r.1) _ _
      (tsum_eval_meixnerMinorDiffOp_mul_negMultinomialWeight_symm ha hsum hβ r.1)
      (meixnerMinorDiffOp_multivariateMeixnerPoly a β m r.1 ha_ne)
      (meixnerMinorDiffOp_multivariateMeixnerPoly a β m' r.1 ha_ne) ?_
    rw [ne_eq, neg_inj, mul_eq_mul_right_iff]; push Not
    refine ⟨?_, hasum_pos.ne'⟩
    have hne_r : ((∑ k ∈ univ.filter (fun k : Fin n ↦ (r : ℕ) < (k : ℕ)), m k : ℕ) : ℝ) ≠
        ((∑ k ∈ univ.filter (fun k : Fin n ↦ (r : ℕ) < (k : ℕ)), m' k : ℕ) : ℝ) := by
      exact_mod_cast hr
    simpa only [Nat.cast_sum] using hne_r

/-- Explicit evaluation of `multivariateMeixnerPoly a β m` at the shifted degree point
`x₀(r) = m_{r+1}` (`0` at `r = n - 1`). -/
theorem eval_multivariateMeixnerPoly_witness {n : ℕ} [NeZero n] (a : Fin n → ℝ) (β : ℝ)
    (m : Fin n → ℕ) :
    eval (fun r : Fin n ↦
        ((if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0 : ℕ) : ℝ))
      (multivariateMeixnerPoly a β m) =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 < n)).attach,
        (tailParamSum a j.1 / a j.1) ^ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩) *
          ((m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩).factorial : ℝ) := by
  set x₀ : Fin n → ℝ := fun r ↦ ((if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0 : ℕ) : ℝ)
  have hsum_x₀ : ∑ i : Fin n, x₀ i = higherDegSum m := by
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ k =>
      rw [Fin.sum_univ_castSucc]
      have hc : ∀ i : Fin k, x₀ i.castSucc = (m i.succ : ℝ) := fun i ↦ by
        simp [x₀, i.2, Fin.succ]
      simp_rw [hc, show x₀ (Fin.last k) = 0 by simp [x₀], add_zero]
      have her : (univ : Finset (Fin (k + 1))).erase 0 =
          univ.filter fun j : Fin (k + 1) ↦ 0 < (j : ℕ) := by
        ext j; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq,
          Fin.ext_iff, Fin.val_zero]; omega
      have h1 := Fin.sum_univ_succ fun j : Fin (k + 1) ↦ (m j : ℝ)
      have h2 := Finset.add_sum_erase univ (fun j : Fin (k + 1) ↦ (m j : ℝ)) (mem_univ 0)
      rw [her, ← higherDegSum_def] at h2; linarith
  have heq_k : eval x₀ (multivariateMeixnerPoly a β m) =
      eval x₀ (multivariateKrawtchoukPoly a 0 m) := by
    rw [multivariateMeixnerPoly_def, multivariateKrawtchoukPoly_def, map_mul, map_mul,
      meixnerTypeTwoProd_def, ← krawtchoukTypeTwoProd_def, eval_radial_factor_m,
      eval_radial_factor_m, hsum_x₀, sub_self, eval_zero_sasakiMeixnerPoly,
      eval_zero_sasakiKrawtchoukPoly]
  rw [heq_k]; exact eval_multivariateKrawtchoukPoly_witness a 0 m

/-- Nonvanishing of `multivariateMeixnerPoly a β m` at the witness lattice point
`x₀(r) = m_{r+1}` (`0` at `r = n - 1`) for `a_i > 0`. -/
theorem eval_multivariateMeixnerPoly_witness_ne_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (β : ℝ) (m : Fin n → ℕ) :
    eval (fun r : Fin n ↦
        ((if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0 : ℕ) : ℝ))
      (multivariateMeixnerPoly a β m) ≠ 0 := by
  rw [eval_multivariateMeixnerPoly_witness,
    ← eval_multivariateKrawtchoukPoly_witness a ((∑ i : Fin n, m i : ℕ) : ℝ) m]
  exact eval_multivariateKrawtchoukPoly_witness_ne_zero ha (mem_simplexLattice.mpr le_rfl)

/-- Every general multivariate Meixner eigenpolynomial `multivariateMeixnerPoly a β m` (`a_i > 0`)
is nonvanishing at a concrete lattice point `x ∈ ℕ^n`. -/
theorem exists_lattice_eval_multivariateMeixnerPoly_ne_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (β : ℝ) (m : Fin n → ℕ) :
    ∃ x : Fin n → ℕ, eval (fun r ↦ (x r : ℝ)) (multivariateMeixnerPoly a β m) ≠ 0 :=
  ⟨fun r ↦ if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0,
    eval_multivariateMeixnerPoly_witness_ne_zero ha β m⟩

/-- Strict positivity `(P_{Mm}, P_{Mm}) > 0` of the negative multinomial squared norm for
`a_i > 0`, `∑ i, a i < 1`, and `β > 0`. -/
theorem tsum_sq_multivariateMeixnerPoly_mul_negMultinomialWeight_pos {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} {β : ℝ} (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β)
    (m : Fin n → ℕ) :
    0 < ∑' x : Fin n → ℕ,
      (eval (fun r ↦ (x r : ℝ)) (multivariateMeixnerPoly a β m)) ^ 2 *
        negMultinomialWeight a β x := by
  let f : (Fin n → ℕ) → ℝ := fun x ↦
    (eval (fun r ↦ (x r : ℝ)) (multivariateMeixnerPoly a β m)) ^ 2 * negMultinomialWeight a β x
  let x₀ : Fin n → ℕ := fun r ↦ if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0
  have hs : Summable f :=
    (summable_eval_mul_negMultinomialWeight ha hsum hβ
      (multivariateMeixnerPoly a β m * multivariateMeixnerPoly a β m)).congr
      fun x ↦ by simp only [f, map_mul, sq]
  have hpos : 0 < f x₀ := mul_pos (sq_pos_of_ne_zero
    (eval_multivariateMeixnerPoly_witness_ne_zero ha β m)) (negMultinomialWeight_pos ha hsum hβ x₀)
  exact lt_of_lt_of_le hpos
    (hs.le_tsum x₀ fun x _ ↦ mul_nonneg (sq_nonneg _) (negMultinomialWeight_pos ha hsum hβ x).le)

private lemma tsum_finsetSum_apply {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' x : α, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∑' x : α, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [(hf a (mem_insert_self a s)).tsum_add
      (summable_sum fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Global linear independence over `ℝ` of the multivariate Meixner eigenpolynomial family
`multivariateMeixnerPoly a β` indexed by `m : Fin n → ℕ` for `a_i > 0`, `∑ i, a i < 1`, `β > 0`. -/
theorem linearIndependent_multivariateMeixnerPoly {n : ℕ} [NeZero n] {a : Fin n → ℝ} {β : ℝ}
    (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) :
    LinearIndependent ℝ (multivariateMeixnerPoly a β) := by
  rw [linearIndependent_iff']
  intro s g hg m₀ hm₀
  let ev : MvPolynomial (Fin n) ℝ → (Fin n → ℕ) → ℝ := fun p x ↦ eval (fun r ↦ (x r : ℝ)) p
  let w : (Fin n → ℕ) → ℝ := negMultinomialWeight a β
  let P : (Fin n → ℕ) → MvPolynomial (Fin n) ℝ := multivariateMeixnerPoly a β
  have h0 : ∑' x : Fin n → ℕ,
      ev (∑ m ∈ s, g m • P m) x * ev (P m₀) x * w x = 0 := by
    rw [hg]; simp [ev]
  have hpt : ∀ x : Fin n → ℕ,
      ev (∑ m ∈ s, g m • P m) x * ev (P m₀) x * w x =
        ∑ m ∈ s, g m * (ev (P m) x * ev (P m₀) x * w x) := fun x ↦ by
    simp only [ev, map_sum, Algebra.smul_def, algebraMap_eq, eval_mul, eval_C, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hs_pair : ∀ m : Fin n → ℕ, Summable fun x : Fin n → ℕ ↦ ev (P m) x * ev (P m₀) x * w x :=
    fun m ↦ (summable_eval_mul_negMultinomialWeight ha hsum hβ (P m * P m₀)).congr
      fun x ↦ by simp only [ev, w, map_mul]
  simp_rw [hpt] at h0
  rw [tsum_finsetSum_apply s _ (fun m _ ↦ (hs_pair m).mul_left (g m))] at h0
  have hpull : (∑ m ∈ s, ∑' x : Fin n → ℕ, g m * (ev (P m) x * ev (P m₀) x * w x)) =
      ∑ m ∈ s, g m * ∑' x : Fin n → ℕ, ev (P m) x * ev (P m₀) x * w x :=
    Finset.sum_congr rfl fun m _ ↦ (hs_pair m).tsum_mul_left (g m)
  rw [hpull, Finset.sum_eq_single m₀] at h0
  · have hpos : 0 < ∑' x : Fin n → ℕ, ev (P m₀) x * ev (P m₀) x * w x := by
      simpa only [ev, w, P, sq] using
        tsum_sq_multivariateMeixnerPoly_mul_negMultinomialWeight_pos ha hsum hβ m₀
    exact (mul_eq_zero.mp h0).resolve_right hpos.ne'
  · intro m _ hne
    rw [tsum_multivariateMeixnerPoly_mul_negMultinomialWeight_eq_zero ha hsum hβ hne, mul_zero]
  · intro hm₀_not; exact absurd hm₀ hm₀_not

/-- **Main Theorem (M) (`Theorem \ref{theo:mainM}`, bounded-degree completeness)**: for every
`M : ℕ`, the multivariate Meixner polynomials `multivariateMeixnerPoly a β m` with
`m ∈ simplexLattice n M` span `restrictTotalDegree (Fin n) ℝ M`. -/
theorem span_multivariateMeixnerPoly_eq_restrictTotalDegree {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {β : ℝ} (M : ℕ) (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) :
    Submodule.span ℝ (multivariateMeixnerPoly a β '' (simplexLattice n M : Set (Fin n → ℕ))) =
      restrictTotalDegree (Fin n) ℝ M := by
  have himg : multivariateMeixnerPoly a β '' (simplexLattice n M : Set (Fin n → ℕ)) =
      Set.range fun m : SimplexLattice n M ↦ multivariateMeixnerPoly a β m.1 := by
    ext p; simp
  rw [himg]
  have hle : Submodule.span ℝ
      (Set.range fun m : SimplexLattice n M ↦ multivariateMeixnerPoly a β m.1) ≤
      restrictTotalDegree (Fin n) ℝ M := Submodule.span_le.mpr fun _ ⟨m, hm⟩ ↦
    hm ▸ multivariateMeixnerPoly_mem_restrictTotalDegree a β m.2
  have hfg : (restrictTotalDegree (Fin n) ℝ M).FG :=
    ⟨(simplexLattice n M).image fun m : Fin n → ℕ ↦ ∏ i : Fin n, X i ^ m i, by
      rw [Finset.coe_image, restrictTotalDegree_eq_span_monomial]; congr 1; ext p; simp [eq_comm]⟩
  have hfd : FiniteDimensional ℝ (restrictTotalDegree (Fin n) ℝ M) := Module.Finite.iff_fg.mpr hfg
  have hli : LinearIndependent ℝ fun m : SimplexLattice n M ↦ multivariateMeixnerPoly a β m.1 :=
    (linearIndependent_multivariateMeixnerPoly ha hsum hβ).comp Subtype.val Subtype.val_injective
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hli, finrank_restrictTotalDegree_eq_card_simplexLattice])

/-- **Main Theorem (M) (`Theorem \ref{theo:mainM}`, global polynomial completeness)**: for
`a_i > 0`, `∑ i, a i < 1`, and `β > 0`, `{multivariateMeixnerPoly a β m | m : Fin n → ℕ}` spans
the entire polynomial ring `MvPolynomial (Fin n) ℝ`. -/
theorem span_multivariateMeixnerPoly_eq_top {n : ℕ} [NeZero n] {a : Fin n → ℝ} {β : ℝ}
    (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) :
    Submodule.span ℝ (Set.range (multivariateMeixnerPoly a β)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro p
  have hp_mem : p ∈ restrictTotalDegree (Fin n) ℝ p.totalDegree :=
    (mem_restrictTotalDegree (Fin n) p.totalDegree p).mpr le_rfl
  rw [← span_multivariateMeixnerPoly_eq_restrictTotalDegree p.totalDegree ha hsum hβ] at hp_mem
  exact Submodule.span_mono (Set.image_subset_range _ _) hp_mem

end MainTheoremM

end Papers.arxiv_2305_09170
