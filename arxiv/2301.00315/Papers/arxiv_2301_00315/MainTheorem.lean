module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Parametric
   "Non-nested" Discriminants for Multiplicities of Univariate Polynomials", arXiv:2301.00315
   (v3), https://arxiv.org/abs/2301.00315, DOI: https://doi.org/10.1007/s11425-023-2143-3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2301_00315.Discriminant

/-!
# Main Classification Theorem and Vanishing / Non-vanishing Lemmas (Sections 3, 4.2, 4.3)

This module formalizes Remark 4.3 and Sections 4.2, 4.3, and 3 of Hong and Yang
(`arXiv:2301.00315v3`):

* **Remark 4.3 (`remark4_3_exact_division_polynomial`)**: Exact polynomiality of
  $D(\boldsymbol{\gamma})$ in formal root indeterminates via division by
  $V(\alpha_1, \dots, \alpha_n)$ in $K[\alpha_1, \dots, \alpha_n]$ and root specialization.
* **Leibniz derivative evaluation (`eqs:derivatives`)**: For
  $F = a_n \prod_{j=1}^m (x - r_j)^{\mu_j}$ with $a_n \ne 0$, distinct roots $r_j$, and
  $1 \le i \le \mu_j$, $(F^{(i)} x^k)^{(\ell)}(r_j)$ vanishes for $\ell < \mu_j - i$ and equals
  $F^{(\mu_j)}(r_j) \cdot r_j^k \ne 0$ for $\ell = \mu_j - i$.
* **Lemma 4.5 (`lem:D_mu_not_zero`)**: If $\mathrm{mult}(F) = \boldsymbol{\mu}$, then
  $D(\overline{\boldsymbol{\mu}}) \ne 0$.
* **Lemma 4.6 (`lem:D_lambda_all_zeros`)**: If $\mathrm{mult}(F) = \boldsymbol{\mu}$ and
  $\overline{\boldsymbol{\mu}} \prec_{\mathrm{lex}} \boldsymbol{\lambda}$, then
  $D(\boldsymbol{\lambda}) = 0$.
* **Theorem 3.5 (`thm:main_result`) & Section 4.3**: Lexicographic-maximum characterization
  $\mathrm{mult}(F) = \overline{\boldsymbol{\delta}}$ for
  $\boldsymbol{\delta} = \max_{\prec_{\mathrm{lex}}} \{\boldsymbol{\gamma} \in \mathcal{M}(n) :
  D(\boldsymbol{\gamma}) \ne 0\}$, in equivalence, `if-else-if` cascade, and canonical
  `sortedPotentialMultiplicityVectors` forms (together with Remark 3.7 last-entry
  `getLast_eq_singleton_of_sorted`, $\mathbb{C}[x]$ specialization, and Example 3.6 on
  `examplePoly2_2`).
-/

@[expose] public section

namespace Papers.arxiv_2301_00315

open Polynomial

/-! ### Leibniz Derivative Evaluation at Roots of Multiplicity $\mu_j$ (Eq. `eqs:derivatives`) -/

section LeibnizRootEval

private lemma iterate_derivative_add_eval {R : Type*} [CommRing R] (k : ℕ) (p q : R[X]) :
    (Polynomial.derivative^[k] (p + q)) =
      (Polynomial.derivative^[k] p) + (Polynomial.derivative^[k] q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma iterate_derivative_C_mul_eval {R : Type*} [CommRing R] (k : ℕ) (c : R) (p : R[X]) :
    (Polynomial.derivative^[k] (C c * p)) =
      C c * (Polynomial.derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
      Function.iterate_succ_apply']

private lemma eval_iterate_derivative_X_sub_C_pow_lt {R : Type*} [CommRing R] (c : R) :
    ∀ (d k : ℕ), d < k → (Polynomial.derivative^[d] ((X - C c) ^ k)).eval c = 0
  | 0, k, hk => by
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    simp [hk0]
  | d + 1, 0, hk => by omega
  | d + 1, k + 1, hk => by
    rw [Function.iterate_succ_apply, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
      Nat.add_sub_cancel, iterate_derivative_C_mul_eval,
      Polynomial.eval_mul, Polynomial.eval_C,
      eval_iterate_derivative_X_sub_C_pow_lt c d k (Nat.lt_of_succ_lt_succ hk), mul_zero]

private lemma leibniz_eval_mul_eq_zero {R : Type*} [CommRing R] (c : R) (Q : R[X]) :
    ∀ (ℓ : ℕ) (P : R[X]),
      (∀ d ≤ ℓ, (Polynomial.derivative^[d] P).eval c = 0) →
      (Polynomial.derivative^[ℓ] (P * Q)).eval c = 0
  | 0, P, hP => by
    have h0 := hP 0 le_rfl
    rw [Function.iterate_zero_apply] at h0
    simp [h0]
  | ℓ + 1, P, hP => by
    rw [Function.iterate_succ_apply, Polynomial.derivative_mul, iterate_derivative_add_eval,
      Polynomial.eval_add]
    have h1 : (Polynomial.derivative^[ℓ] (Polynomial.derivative P * Q)).eval c = 0 := by
      refine leibniz_eval_mul_eq_zero c Q ℓ (Polynomial.derivative P) fun d hd => ?_
      rw [← Function.iterate_succ_apply]
      exact hP (d + 1) (Nat.succ_le_succ hd)
    have h2 : (Polynomial.derivative^[ℓ] (P * Polynomial.derivative Q)).eval c = 0 :=
      leibniz_eval_mul_eq_zero c (Polynomial.derivative Q) ℓ P
        fun d hd => hP d (Nat.le_succ_of_le hd)
    rw [h1, h2, add_zero]

private lemma eval_iterate_derivative_X_sub_C_pow_mul_self {R : Type*} [CommRing R] (c : R) :
    ∀ (m : ℕ) (Q : R[X]),
      (Polynomial.derivative^[m] ((X - C c) ^ m * Q)).eval c =
        (m.factorial : R) * Q.eval c
  | 0, Q => by simp
  | m + 1, Q => by
    rw [Function.iterate_succ_apply, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one, Nat.add_sub_cancel,
      mul_assoc, iterate_derivative_add_eval, iterate_derivative_C_mul_eval,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_iterate_derivative_X_sub_C_pow_mul_self c m Q]
    have hzero :
        (Polynomial.derivative^[m] ((X - C c) ^ (m + 1) * Polynomial.derivative Q)).eval c = 0 :=
      leibniz_eval_mul_eq_zero c (Polynomial.derivative Q) m ((X - C c) ^ (m + 1))
        fun d hd => eval_iterate_derivative_X_sub_C_pow_lt c d (m + 1) (Nat.lt_succ_of_le hd)
    rw [hzero, add_zero, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

private lemma leibniz_eval_mul_at_vanishing_order {R : Type*} [CommRing R] (c : R) :
    ∀ (ℓ : ℕ) (P Q : R[X]),
      (∀ d < ℓ, (Polynomial.derivative^[d] P).eval c = 0) →
      (Polynomial.derivative^[ℓ] (P * Q)).eval c =
        (Polynomial.derivative^[ℓ] P).eval c * Q.eval c
  | 0, P, Q, _ => by simp
  | ℓ + 1, P, Q, hP => by
    rw [Function.iterate_succ_apply, Polynomial.derivative_mul, iterate_derivative_add_eval,
      Polynomial.eval_add]
    have h1 :
        (Polynomial.derivative^[ℓ] (Polynomial.derivative P * Q)).eval c =
          (Polynomial.derivative^[ℓ] (Polynomial.derivative P)).eval c * Q.eval c := by
      refine leibniz_eval_mul_at_vanishing_order c ℓ (Polynomial.derivative P) Q fun d hd => ?_
      rw [← Function.iterate_succ_apply]
      exact hP (d + 1) (Nat.succ_lt_succ hd)
    have h2 : (Polynomial.derivative^[ℓ] (P * Polynomial.derivative Q)).eval c = 0 :=
      leibniz_eval_mul_eq_zero c (Polynomial.derivative Q) ℓ P
        fun d hd => hP d (Nat.lt_succ_of_le hd)
    rw [h1, h2, add_zero, ← Function.iterate_succ_apply]

/-- Equation (`eqs:derivatives`, `SCM-2023-0009.tex`, line 1290):
For $F = a_n \prod_{u=1}^m (X - r_u)^{\mu_u}$ over a characteristic-zero field $K$ with $a_n \ne 0$
and pairwise distinct roots $r_1, \dots, r_m$, at each root $r_j$ of multiplicity $\mu_j$:
1. $F^{(\mu_j)}(r_j) \ne 0$;
2. For all $d < \mu_j$, $F^{(d)}(r_j) = 0$;
3. For $1 \le i \le \mu_j$ and $\ell < \mu_j - i$, $(F^{(i)} X^k)^{(\ell)}(r_j) = 0$;
4. For $1 \le i \le \mu_j$ and $\ell = \mu_j - i$,
   $(F^{(i)} X^k)^{(\mu_j - i)}(r_j) = F^{(\mu_j)}(r_j) \cdot r_j^k$. -/
theorem root_derivative_eval_formulas {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {a_n : K} (han : a_n ≠ 0) {r : Fin m → K} (hr : Function.Injective r)
    (μ : Fin m → ℕ) {F : K[X]} (hF : F = C a_n * ∏ u : Fin m, (X - C (r u)) ^ (μ u))
    (j : Fin m) :
    (Polynomial.derivative^[μ j] F).eval (r j) ≠ 0 ∧
    (∀ d < μ j, (Polynomial.derivative^[d] F).eval (r j) = 0) ∧
    (∀ (i k ℓ : ℕ), ℓ < μ j - i →
      (Polynomial.derivative^[ℓ] ((Polynomial.derivative^[i] F) * X ^ k)).eval (r j) = 0) ∧
    (∀ (i k : ℕ), i ≤ μ j →
      (Polynomial.derivative^[μ j - i] ((Polynomial.derivative^[i] F) * X ^ k)).eval (r j) =
        (Polynomial.derivative^[μ j] F).eval (r j) * (r j) ^ k) := by
  let Q : K[X] := C a_n * ∏ u ∈ Finset.univ.erase j, (X - C (r u)) ^ (μ u)
  have hF_fac : F = (X - C (r j)) ^ (μ j) * Q := by
    rw [hF, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    dsimp only [Q]
    ring
  have hQ_ne : Q.eval (r j) ≠ 0 := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    refine mul_ne_zero han (Finset.prod_ne_zero_iff.mpr fun u hu => ?_)
    have huj : u ≠ j := (Finset.mem_erase.mp hu).1
    exact pow_ne_zero _ (sub_ne_zero.mpr (hr.ne huj.symm))
  have h_mu_ne : (Polynomial.derivative^[μ j] F).eval (r j) ≠ 0 := by
    rw [hF_fac, eval_iterate_derivative_X_sub_C_pow_mul_self]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (μ j))) hQ_ne
  have h_lt_zero : ∀ d < μ j, (Polynomial.derivative^[d] F).eval (r j) = 0 := by
    intro d hd
    rw [hF_fac]
    exact leibniz_eval_mul_eq_zero (r j) Q d ((X - C (r j)) ^ (μ j))
      fun t ht => eval_iterate_derivative_X_sub_C_pow_lt (r j) t (μ j) (lt_of_le_of_lt ht hd)
  refine ⟨h_mu_ne, h_lt_zero, ?_, ?_⟩
  · intro i k ℓ hℓ
    refine leibniz_eval_mul_eq_zero (r j) (X ^ k) ℓ (Polynomial.derivative^[i] F) fun d hd => ?_
    rw [← Function.iterate_add_apply]
    exact h_lt_zero (d + i) (by omega)
  · intro i k hi
    have h1 := leibniz_eval_mul_at_vanishing_order (r j) (μ j - i) (Polynomial.derivative^[i] F)
      (X ^ k) fun d hd => by
        rw [← Function.iterate_add_apply]
        exact h_lt_zero (d + i) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, Polynomial.eval_pow,
      Polynomial.eval_X] at h1
    exact h1

end LeibnizRootEval

/-! ### Column-Depth Reindexing of the Confluent Evaluation Matrix (Section 4.2) -/

section ColumnDepthReindex

/-- Reverse-diagonal column-depth equivalence (`SCM-2023-0009.tex`, Section 4.2, steps 4–5):
For $\boldsymbol{\mu} = (\mu_1, \dots, \mu_m) \in \mathcal{M}(n)$ and its conjugate
$\boldsymbol{\gamma} = \overline{\boldsymbol{\mu}} = (\gamma_1, \dots, \gamma_s)$, the columns
$\langle j, \ell \rangle$ ($0 \le j < m$, $0 \le \ell < \mu_j$) are bijectively indexed by
reverse depth $v = \mu_j - 1 - \ell \in \{0, \dots, s - 1\}$ and
$j \in \{0, \dots, \gamma_{v+1}-1\}$. -/
def columnDepthEquiv {n : ℕ} {μ : List ℕ} (hμ : IsMultiplicityVector n μ) :
    (Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1]) ≃
      (Σ j : Fin μ.length, Fin μ[j.1]) where
  toFun p :=
    have hconj := isMultiplicityVector_conjugateVec hμ
    have hj_lt_m : p.2.1 < μ.length := by
      have h1 : (conjugateVec μ)[p.1.1] ≤ (conjugateVec μ).headI :=
        hconj.getElem_le_headI p.1.1 p.1.2
      rw [headI_conjugateVec hμ] at h1
      exact lt_of_lt_of_le p.2.2 h1
    have hle : p.1.1 + 1 ≤ μ[p.2.1] :=
      (le_getElem_iff_lt_conjugateVec hμ p.1.2 hj_lt_m).mpr p.2.2
    ⟨⟨p.2.1, hj_lt_m⟩, ⟨μ[p.2.1] - 1 - p.1.1, by
      change μ[p.2.1] - 1 - p.1.1 < μ[p.2.1]
      have h_pos : 0 < μ[p.2.1] := hμ.pos (List.getElem_mem hj_lt_m)
      omega⟩⟩
  invFun q :=
    have hv_lt_s : μ[q.1.1] - 1 - q.2.1 < (conjugateVec μ).length := by
      rw [length_conjugateVec]
      have h1 : μ[q.1.1] ≤ μ.headI := hμ.getElem_le_headI q.1.1 q.1.2
      have h2 : 0 < μ[q.1.1] := hμ.pos (List.getElem_mem q.1.2)
      omega
    have hj_lt_γ : q.1.1 < (conjugateVec μ)[μ[q.1.1] - 1 - q.2.1] := by
      rw [← le_getElem_iff_lt_conjugateVec hμ hv_lt_s q.1.2]
      have h2 : q.2.1 < μ[q.1.1] := q.2.2
      omega
    ⟨⟨μ[q.1.1] - 1 - q.2.1, hv_lt_s⟩, ⟨q.1.1, hj_lt_γ⟩⟩
  left_inv p := by
    have hconj := isMultiplicityVector_conjugateVec hμ
    have hj_lt_m : p.2.1 < μ.length := by
      have h1 : (conjugateVec μ)[p.1.1] ≤ (conjugateVec μ).headI :=
        hconj.getElem_le_headI p.1.1 p.1.2
      rw [headI_conjugateVec hμ] at h1
      exact lt_of_lt_of_le p.2.2 h1
    have hle : p.1.1 + 1 ≤ μ[p.2.1] :=
      (le_getElem_iff_lt_conjugateVec hμ p.1.2 hj_lt_m).mpr p.2.2
    have hfst : μ[p.2.1] - 1 - (μ[p.2.1] - 1 - p.1.1) = p.1.1 := by
      have h_pos : 0 < μ[p.2.1] := hμ.pos (List.getElem_mem hj_lt_m)
      omega
    refine Sigma.ext (Fin.ext hfst) ?_
    refine (Fin.heq_ext_iff (by simp [hfst])).mpr ?_
    rfl
  right_inv q := by
    have h2 : q.2.1 < μ[q.1.1] := q.2.2
    have h_pos : 0 < μ[q.1.1] := hμ.pos (List.getElem_mem q.1.2)
    refine Sigma.ext rfl ?_
    refine (Fin.heq_ext_iff rfl).mpr ?_
    change μ[q.1.1] - 1 - (μ[q.1.1] - 1 - q.2.1) = q.2.1
    omega

/-- Reindexed confluent evaluation matrix for candidate partition
$\boldsymbol{\lambda} \in \mathcal{M}(n)$ and root-multiplicity partition
$\boldsymbol{\mu} \in \mathcal{M}(n)$, with rows grouped by $(u, d)$
($u < \lambda.\mathrm{length}$, $d < \lambda_u$) and columns grouped by reverse depth
$(v, j)$ ($v < \overline{\mu}.\mathrm{length}$, $j < \overline{\mu}_v$). -/
noncomputable def reindexedConfluentMatrix {K : Type*} [CommRing K] {n : ℕ}
    (F : K[X]) {μ : List ℕ} (hμ : IsMultiplicityVector n μ)
    (r : Fin μ.length → K) {lam : List ℕ} (hlam : IsMultiplicityVector n lam) :
    Matrix (Σ u : Fin lam.length, Fin lam[u.1])
      (Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1]) K :=
  let hμ_sum : (∑ j : Fin μ.length, μ[j.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hμ.sum_eq]
  let hlam_sum : (∑ u : Fin lam.length, lam[u.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hlam.sum_eq]
  let G := (derivativeBlockPolys F lam ∘ finCongr hlam_sum.symm) ∘ finCongr hμ_sum
  (derivConfluentEvalBlock G r).submatrix
    (finCongr hμ_sum.symm ∘ finCongr hlam_sum ∘ blockFinEquiv (fun u : Fin lam.length => lam[u.1]))
    (blockFinEquiv (fun j : Fin μ.length => μ[j.1]) ∘ columnDepthEquiv hμ)

/-- Determinant relation between `reindexedConfluentMatrix` and `derivConfluentEvalBlock`:
when `reindexedConfluentMatrix` is squared via an index equivalence `eIdx`, its determinant agrees
with `derivConfluentEvalBlock` up to a unit sign $\pm 1$ (`reindexedConfluentMatrix` differs only by
a column permutation). -/
theorem det_reindexedConfluentMatrix_eq_unit_mul {K : Type*} [CommRing K] {n : ℕ}
    (F : K[X]) {μ : List ℕ} (hμ : IsMultiplicityVector n μ)
    (r : Fin μ.length → K) {lam : List ℕ} (hlam : IsMultiplicityVector n lam)
    (eIdx : (Σ u : Fin lam.length, Fin lam[u.1]) ≃
      (Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1])) :
    ∃ ε : Kˣ,
      ((reindexedConfluentMatrix F hμ r hlam).submatrix id eIdx).det =
        (ε : K) *
          (derivConfluentEvalBlock
            ((derivativeBlockPolys F lam ∘
              finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hlam.sum_eq] :
                n = ∑ u : Fin lam.length, lam[u.1])) ∘
              finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hμ.sum_eq] :
                ∑ j : Fin μ.length, μ[j.1] = n))
            r).det := by
  have hμ_sum : (∑ j : Fin μ.length, μ[j.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hμ.sum_eq]
  have hlam_sum : (∑ u : Fin lam.length, lam[u.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hlam.sum_eq]
  let G := (derivativeBlockPolys F lam ∘ finCongr hlam_sum.symm) ∘ finCongr hμ_sum
  let eRow : (Σ u : Fin lam.length, Fin lam[u.1]) ≃ Fin (∑ j : Fin μ.length, μ[j.1]) :=
    (blockFinEquiv (fun u : Fin lam.length => lam[u.1])).trans
      ((finCongr hlam_sum).trans (finCongr hμ_sum.symm))
  let eCol : (Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1]) ≃
      Fin (∑ j : Fin μ.length, μ[j.1]) :=
    (columnDepthEquiv hμ).trans (blockFinEquiv (fun j : Fin μ.length => μ[j.1]))
  let σ : Equiv.Perm (Fin (∑ j : Fin μ.length, μ[j.1])) := (eRow.symm.trans eIdx).trans eCol
  refine ⟨Units.map (Int.castRingHom K) (Equiv.Perm.sign σ), ?_⟩
  have hmat :
      ((reindexedConfluentMatrix F hμ r hlam).submatrix id eIdx).reindex eRow eRow =
        (derivConfluentEvalBlock G r).submatrix id σ := by
    ext a b
    simp [reindexedConfluentMatrix, G, eRow, eCol, σ]
  rw [← Matrix.det_reindex_self eRow ((reindexedConfluentMatrix F hμ r hlam).submatrix id eIdx),
    hmat, Matrix.det_permute']
  rfl

/-- Block-triangular structure of `reindexedConfluentMatrix` (`SCM-2023-0009.tex`, Section 4.2):
for $F = a_n \prod_{j=1}^m (X - r_j)^{\mu_j}$ with $a_n \ne 0$ and distinct roots $r_j$:
1. Every entry in block-row $u$ and block-column $v$ with $u < v$ is $0$;
2. Every diagonal block-entry ($u = v$) is $F^{(\mu_j)}(r_j) \cdot r_j^{\lambda_u - 1 - d}$. -/
theorem reindexedConfluentMatrix_entry_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {a_n : K} (han : a_n ≠ 0) {μ : List ℕ} (hμ : IsMultiplicityVector n μ)
    {r : Fin μ.length → K} (hr : Function.Injective r) {F : K[X]}
    (hF : F = C a_n * ∏ j : Fin μ.length, (X - C (r j)) ^ μ[j.1])
    {lam : List ℕ} (hlam : IsMultiplicityVector n lam)
    (p : Σ u : Fin lam.length, Fin lam[u.1])
    (q : Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1]) :
    (p.1.1 < q.1.1 → reindexedConfluentMatrix F hμ r hlam p q = 0) ∧
    (p.1.1 = q.1.1 →
      have hj_lt : q.2.1 < μ.length := by
        have hconj := isMultiplicityVector_conjugateVec hμ
        have h1 : (conjugateVec μ)[q.1.1] ≤ (conjugateVec μ).headI :=
          hconj.getElem_le_headI q.1.1 q.1.2
        rw [headI_conjugateVec hμ] at h1
        exact lt_of_lt_of_le q.2.2 h1
      reindexedConfluentMatrix F hμ r hlam p q =
        (Polynomial.derivative^[μ[q.2.1]] F).eval (r ⟨q.2.1, hj_lt⟩) *
          (r ⟨q.2.1, hj_lt⟩) ^ (p.2.rev : ℕ)) := by
  have hμ_sum : (∑ j : Fin μ.length, μ[j.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hμ.sum_eq]
  have hlam_sum : (∑ u : Fin lam.length, lam[u.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hlam.sum_eq]
  have hentry :
      reindexedConfluentMatrix F hμ r hlam p q =
        (Polynomial.derivative^[(columnDepthEquiv hμ q).2.1]
          ((Polynomial.derivative^[p.1.1 + 1] F) * X ^ (p.2.rev : ℕ))).eval
          (r (columnDepthEquiv hμ q).1) := by
    dsimp only [reindexedConfluentMatrix, Function.comp_apply]
    change derivConfluentEvalBlock _ r _ (blockFinEquiv (fun j : Fin μ.length => μ[j.1])
      (columnDepthEquiv hμ q)) = _
    rw [derivConfluentEvalBlock_apply_blockFinEquiv]
    simp only [Function.comp_apply, derivativeBlockPolys_apply]
    have hrow_eq :
        ((blockFinEquiv fun j : Fin lam.length => lam[j.1]).symm
          (finCongr hlam_sum.symm
            (finCongr hμ_sum (finCongr hμ_sum.symm (finCongr hlam_sum
              (blockFinEquiv (fun u : Fin lam.length => lam[u.1]) p)))))) = p := by
      have h1 :
          finCongr hμ_sum (finCongr hμ_sum.symm (finCongr hlam_sum
            (blockFinEquiv (fun u : Fin lam.length => lam[u.1]) p))) =
            finCongr hlam_sum (blockFinEquiv (fun u : Fin lam.length => lam[u.1]) p) := by
        ext; rfl
      have h2 :
          finCongr hlam_sum.symm (finCongr hlam_sum
            (blockFinEquiv (fun u : Fin lam.length => lam[u.1]) p)) =
            blockFinEquiv (fun u : Fin lam.length => lam[u.1]) p := by
        ext; rfl
      rw [h1, h2, Equiv.symm_apply_apply]
    rw [hrow_eq]
  have hconj := isMultiplicityVector_conjugateVec hμ
  have hj_lt : q.2.1 < μ.length := by
    have h1 : (conjugateVec μ)[q.1.1] ≤ (conjugateVec μ).headI :=
      hconj.getElem_le_headI q.1.1 q.1.2
    rw [headI_conjugateVec hμ] at h1
    exact lt_of_lt_of_le q.2.2 h1
  have hcol_q1 : (columnDepthEquiv hμ q).1 = ⟨q.2.1, hj_lt⟩ := Fin.ext rfl
  have hcol_snd : (columnDepthEquiv hμ q).2.1 = μ[q.2.1] - 1 - q.1.1 := by
    simp [columnDepthEquiv]
  have hμ_eq : μ[(columnDepthEquiv hμ q).1.1] = μ[q.2.1] :=
    congrArg (fun j : Fin μ.length => μ[j.1]) hcol_q1
  have hv_le : q.1.1 + 1 ≤ μ[q.2.1] :=
    (le_getElem_iff_lt_conjugateVec hμ q.1.2 hj_lt).mpr q.2.2
  have hform := root_derivative_eval_formulas han hr (fun j : Fin μ.length => μ[j.1]) hF
    (columnDepthEquiv hμ q).1
  refine ⟨fun hlt => ?_, fun huv => ?_⟩
  · rw [hentry]
    refine hform.2.2.1 (p.1.1 + 1) (p.2.rev : ℕ) _ ?_
    change (columnDepthEquiv hμ q).2.1 < μ[(columnDepthEquiv hμ q).1.1] - (p.1.1 + 1)
    rw [hμ_eq, hcol_snd]
    omega
  · rw [hentry]
    have hℓ_eq : (columnDepthEquiv hμ q).2.1 = μ[(columnDepthEquiv hμ q).1.1] - (p.1.1 + 1) := by
      rw [hμ_eq, hcol_snd]
      omega
    have hderiv_le : p.1.1 + 1 ≤ μ[(columnDepthEquiv hμ q).1.1] := by
      rw [hμ_eq]
      omega
    have hmain := hform.2.2.2 (p.1.1 + 1) (p.2.rev : ℕ) hderiv_le
    rw [hℓ_eq]
    refine hmain.trans ?_
    simp only [hcol_q1]

end ColumnDepthReindex

/-! ### Lemmas 4.5 ($D(\overline{\boldsymbol{\mu}}) \ne 0$) and 4.6 ($D(\boldsymbol{\lambda}) = 0$)
-/

section MainLemmas

/-- Lemma 4.5 (`lem:D_mu_not_zero`, `SCM-2023-0009.tex`, Section 4.2):
If $F = a_n \prod_{j=1}^m (X - r_j)^{\mu_j}$ with $a_n \ne 0$, distinct roots $r_1, \dots, r_m$,
and $\boldsymbol{\mu} = (\mu_1, \dots, \mu_m) \in \mathcal{M}(n)$ ($n > 0$), then
$D(\overline{\boldsymbol{\mu}}) \ne 0$. -/
theorem multiplicityDiscriminant_conjugateVec_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) {a_n : K} (han : a_n ≠ 0) {μ : List ℕ} (hμ : IsMultiplicityVector n μ)
    {r : Fin μ.length → K} (hr : Function.Injective r) {F : K[X]}
    (hF : F = C a_n * ∏ j : Fin μ.length, (X - C (r j)) ^ μ[j.1]) :
    multiplicityDiscriminant F (conjugateVec μ) ≠ 0 := by
  have hγ : IsMultiplicityVector n (conjugateVec μ) := isMultiplicityVector_conjugateVec hμ
  have hμ_sum : (∑ j : Fin μ.length, μ[j.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hμ.sum_eq]
  rw [multiplicityDiscriminant_eq_div_confluent hn han hr (fun j : Fin μ.length => μ[j.1])
    hμ_sum hF hγ]
  obtain ⟨ε, hdet_rel⟩ := det_reindexedConfluentMatrix_eq_unit_mul F hμ r hγ (Equiv.refl _)
  let M := reindexedConfluentMatrix F hμ r hγ
  let blkIdx : (Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1]) →
      OrderDual (Fin (conjugateVec μ).length) := fun p => OrderDual.toDual p.1
  have htri : M.BlockTriangular blkIdx := by
    intro p q hpq
    have hpq' : p.1.1 < q.1.1 := hpq
    exact (reindexedConfluentMatrix_entry_eq han hμ hr hF hγ p q).1 hpq'
  have hM_det : M.det =
      ∏ u ∈ Finset.image blkIdx Finset.univ, (M.toSquareBlock blkIdx u).det :=
    htri.det
  have hM_ne : M.det ≠ 0 := by
    rw [hM_det, Finset.prod_ne_zero_iff]
    intro u _
    let u0 : Fin (conjugateVec μ).length := OrderDual.ofDual u
    have hconj_le : ∀ j : Fin (conjugateVec μ)[u0.1], j.1 < μ.length := fun j => by
      have h1 := hγ.getElem_le_headI u0.1 u0.2
      rw [headI_conjugateVec hμ] at h1
      exact lt_of_lt_of_le j.2 h1
    let blk : Matrix (Fin (conjugateVec μ)[u0.1]) (Fin (conjugateVec μ)[u0.1]) K :=
      Matrix.of fun d j : Fin (conjugateVec μ)[u0.1] =>
        (Polynomial.derivative^[μ[j.1]'(hconj_le j)] F).eval (r ⟨j.1, hconj_le j⟩) *
          (r ⟨j.1, hconj_le j⟩) ^ (d.rev : ℕ)
    have hblk_eq :
        (M.toSquareBlock blkIdx u).det = blk.det := by
      let e : {p : Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1] //
          blkIdx p = u} ≃ Fin (conjugateVec μ)[u0.1] :=
        { toFun := fun p =>
            have hv : p.1.1 = u0 := OrderDual.toDual.injective p.2
            have hlt : p.1.2.1 < (conjugateVec μ)[u0.1] :=
              Nat.lt_of_lt_of_eq p.1.2.2 (congrArg (fun x : Fin _ => (conjugateVec μ)[x.1]) hv)
            ⟨p.1.2.1, hlt⟩
          invFun := fun d => ⟨⟨u0, d⟩, rfl⟩
          left_inv := by
            rintro ⟨⟨v, d⟩, hv⟩
            have hv' : v = u0 := OrderDual.toDual.injective hv
            subst hv'
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
          right_inv := fun d => Fin.ext rfl }
      rw [← Matrix.det_reindex_self e (M.toSquareBlock blkIdx u)]
      congr 1
      ext d j
      simp only [Matrix.reindex_apply, Matrix.toSquareBlock, Matrix.toSquareBlockProp, e]
      exact (reindexedConfluentMatrix_entry_eq han hμ hr hF hγ ⟨u0, d⟩ ⟨u0, j⟩).2 rfl
    rw [hblk_eq]
    have hblk_det :
        blk.det =
          (∏ j : Fin (conjugateVec μ)[u0.1],
            (Polynomial.derivative^[μ[j.1]'(hconj_le j)] F).eval (r ⟨j.1, hconj_le j⟩)) *
            descVandermondeDet (fun j : Fin (conjugateVec μ)[u0.1] => r ⟨j.1, hconj_le j⟩) := by
      rw [descVandermondeDet_def]
      exact Matrix.det_mul_row
        (fun j : Fin (conjugateVec μ)[u0.1] =>
          (Polynomial.derivative^[μ[j.1]'(hconj_le j)] F).eval (r ⟨j.1, hconj_le j⟩))
        (descVandermondeMatrix _)
    rw [hblk_det]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) ?_
    · exact (root_derivative_eval_formulas han hr (fun t : Fin μ.length => μ[t.1]) hF
        ⟨j.1, hconj_le j⟩).1
    · rw [descVandermondeDet_ne_zero_iff]
      intro j₁ j₂ hreq
      have hfin := hr hreq
      exact Fin.ext (Fin.mk.inj hfin)
  have hconfluent_ne :
      (derivConfluentEvalBlock
        ((derivativeBlockPolys F (conjugateVec μ) ∘
          finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq] :
            n = ∑ j : Fin (conjugateVec μ).length, (conjugateVec μ)[j.1])) ∘
          finCongr hμ_sum)
        r).det ≠ 0 := by
    intro hzero
    have hM0 : M.det = 0 := by
      have hre : ((reindexedConfluentMatrix F hμ r hγ).submatrix id (Equiv.refl _)).det =
          M.det := rfl
      rw [← hre, hdet_rel, hzero, mul_zero]
    exact hM_ne hM0
  have hnum_ne :
      (∏ j : Fin μ.length, (-1 : K) ^ (μ[j.1] * (μ[j.1] - 1) / 2)) *
        (∏ j : Fin μ.length, ∏ ℓ : Fin μ[j.1], (ℓ.1.factorial : K))⁻¹ *
        a_n ^ (((conjugateVec μ).headI : ℤ) - 2) *
        (derivConfluentEvalBlock
          ((derivativeBlockPolys F (conjugateVec μ) ∘
            finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq] :
              n = ∑ j : Fin (conjugateVec μ).length, (conjugateVec μ)[j.1])) ∘
            finCongr hμ_sum)
          r).det ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (zpow_ne_zero _ han)) hconfluent_ne
    · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      exact Finset.prod_ne_zero_iff.mpr fun ℓ _ =>
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ.1)
  have hden_ne :
      (∏ i : Fin μ.length, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ (μ[i.1] * μ[j.1])) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact pow_ne_zero _ (sub_ne_zero.mpr (hr.ne (ne_of_lt (Finset.mem_Ioi.mp hj))))
  exact div_ne_zero hnum_ne hden_ne

private lemma sum_filter_fin_lt_eq_sum_take :
    ∀ (L : List ℕ) (m : ℕ), m ≤ L.length →
      (∑ u ∈ Finset.univ.filter (fun u : Fin L.length => u.1 < m), L[u.1]) = (L.take m).sum
  | [], m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp
  | a :: L, 0, _ => by simp
  | a :: L, m + 1, hm => by
    have hmL : m ≤ L.length := by simpa using hm
    have hsplit :
        (∑ u ∈ Finset.univ.filter (fun u : Fin (a :: L).length => u.1 < m + 1),
            (a :: L)[u.1]) =
          a + ∑ u ∈ Finset.univ.filter (fun u : Fin L.length => u.1 < m), L[u.1] := by
      rw [Finset.sum_filter]
      change (∑ u : Fin (L.length + 1), if u.1 < m + 1 then (a :: L)[u.1] else 0) = _
      rw [Fin.sum_univ_succ]
      have hsucc : (Finset.univ.filter (fun u : Fin L.length => u.1 < m)).sum (fun u => L[u.1]) =
          ∑ u : Fin L.length, if u.1 < m then L[u.1] else 0 := Finset.sum_filter _ _
      rw [hsucc]
      simp [Fin.val_succ]
    rw [hsplit, sum_filter_fin_lt_eq_sum_take L m hmL]
    simp

/-- Lemma 4.6 (`lem:D_lambda_all_zeros`, `SCM-2023-0009.tex`, Section 4.2):
If $F = a_n \prod_{j=1}^m (X - r_j)^{\mu_j}$ with $a_n \ne 0$, distinct roots $r_1, \dots, r_m$,
$\boldsymbol{\mu} = (\mu_1, \dots, \mu_m) \in \mathcal{M}(n)$ ($n > 0$), and
$\boldsymbol{\lambda} \in \mathcal{M}(n)$ satisfies
$\overline{\boldsymbol{\mu}} \prec_{\mathrm{lex}} \boldsymbol{\lambda}$, then
$D(\boldsymbol{\lambda}) = 0$. -/
theorem multiplicityDiscriminant_eq_zero_of_lexLT {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) {a_n : K} (han : a_n ≠ 0) {μ : List ℕ} (hμ : IsMultiplicityVector n μ)
    {r : Fin μ.length → K} (hr : Function.Injective r) {F : K[X]}
    (hF : F = C a_n * ∏ j : Fin μ.length, (X - C (r j)) ^ μ[j.1])
    {lam : List ℕ} (hlam : IsMultiplicityVector n lam)
    (hlex : LexLT (conjugateVec μ) lam) :
    multiplicityDiscriminant F lam = 0 := by
  have hγ : IsMultiplicityVector n (conjugateVec μ) := isMultiplicityVector_conjugateVec hμ
  have hμ_sum : (∑ j : Fin μ.length, μ[j.1]) = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hμ.sum_eq]
  rw [multiplicityDiscriminant_eq_div_confluent hn han hr (fun j : Fin μ.length => μ[j.1])
    hμ_sum hF hlam]
  obtain ⟨ℓ₀, hℓ₀γ, hℓ₀lam, _, _, _, hsum_lt⟩ := exists_sum_take_lt_of_lexLT hγ hlam hlex
  let M := reindexedConfluentMatrix F hμ r hlam
  let e : (Σ u : Fin lam.length, Fin lam[u.1]) ≃
      (Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1]) :=
    (blockFinEquiv (fun u : Fin lam.length => lam[u.1])).trans
      ((finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hlam.sum_eq] :
        ∑ u : Fin lam.length, lam[u.1] = n)).trans
        ((finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq] :
          ∑ v : Fin (conjugateVec μ).length, (conjugateVec μ)[v.1] = n)).symm.trans
          (blockFinEquiv (fun v : Fin (conjugateVec μ).length => (conjugateVec μ)[v.1])).symm))
  obtain ⟨ε, hdet_rel⟩ := det_reindexedConfluentMatrix_eq_unit_mul F hμ r hlam e
  let Msq : Matrix (Σ u : Fin lam.length, Fin lam[u.1])
      (Σ u : Fin lam.length, Fin lam[u.1]) K :=
    M.submatrix id e
  have hMsq_det : Msq.det = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hzero : ∏ p : Σ u : Fin lam.length, Fin lam[u.1], Msq (σ p) p = 0
    · rw [hzero, smul_zero]
    · exfalso
      let R_top : Finset (Σ u : Fin lam.length, Fin lam[u.1]) :=
        Finset.univ.filter (fun p => p.1.1 ≤ ℓ₀)
      let C_left : Finset (Σ v : Fin (conjugateVec μ).length, Fin (conjugateVec μ)[v.1]) :=
        Finset.univ.filter (fun q => q.1.1 ≤ ℓ₀)
      have himg : R_top.image σ.symm ⊆ C_left.image e.symm := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        have hp_le : p.1.1 ≤ ℓ₀ := (Finset.mem_filter.mp hp).2
        have hnz : M p (e (σ.symm p)) ≠ 0 := by
          intro h0
          apply hzero
          have h0' : Msq (σ (σ.symm p)) (σ.symm p) = 0 := by simpa [Msq] using h0
          exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm p)) h0'
        have hnot_lt : ¬ p.1.1 < (e (σ.symm p)).1.1 := fun hlt =>
          hnz ((reindexedConfluentMatrix_entry_eq han hμ hr hF hlam p (e (σ.symm p))).1 hlt)
        have hq_mem : e (σ.symm p) ∈ C_left :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact Finset.mem_image.mpr ⟨e (σ.symm p), hq_mem, Equiv.symm_apply_apply e (σ.symm p)⟩
      have hcard_le : R_top.card ≤ C_left.card := by
        calc
          R_top.card = (R_top.image σ.symm).card :=
            (Finset.card_image_of_injective _ σ.symm.injective).symm
          _ ≤ (C_left.image e.symm).card := Finset.card_le_card himg
          _ = C_left.card := Finset.card_image_of_injective _ e.symm.injective
      have hR_card : R_top.card = (lam.take (ℓ₀ + 1)).sum := by
        have hbij :
            R_top.card =
              ∑ u ∈ Finset.univ.filter (fun u : Fin lam.length => u.1 < ℓ₀ + 1), lam[u.1] := by
          rw [Finset.card_filter, Finset.sum_filter, Fintype.sum_sigma]
          rw [Finset.sum_congr rfl fun u _ => by
            change (∑ y : Fin lam[u.1], if u.1 ≤ ℓ₀ then 1 else 0) =
              if u.1 < ℓ₀ + 1 then lam[u.1] else 0
            by_cases hu : u.1 ≤ ℓ₀
            · have hu' : u.1 < ℓ₀ + 1 := by omega
              simp [hu, hu']
            · have hu' : ¬ u.1 < ℓ₀ + 1 := by omega
              simp [hu, hu']]
        rw [hbij]
        exact sum_filter_fin_lt_eq_sum_take lam (ℓ₀ + 1) (Nat.succ_le_of_lt hℓ₀lam)
      have hC_card : C_left.card = ((conjugateVec μ).take (ℓ₀ + 1)).sum := by
        have hbij :
            C_left.card =
              ∑ v ∈ Finset.univ.filter (fun v : Fin (conjugateVec μ).length => v.1 < ℓ₀ + 1),
                (conjugateVec μ)[v.1] := by
          rw [Finset.card_filter, Finset.sum_filter, Fintype.sum_sigma]
          rw [Finset.sum_congr rfl fun v _ => by
            change (∑ y : Fin (conjugateVec μ)[v.1], if v.1 ≤ ℓ₀ then 1 else 0) =
              if v.1 < ℓ₀ + 1 then (conjugateVec μ)[v.1] else 0
            by_cases hv : v.1 ≤ ℓ₀
            · have hv' : v.1 < ℓ₀ + 1 := by omega
              simp [hv, hv']
            · have hv' : ¬ v.1 < ℓ₀ + 1 := by omega
              simp [hv, hv']]
        rw [hbij]
        exact sum_filter_fin_lt_eq_sum_take (conjugateVec μ) (ℓ₀ + 1) (Nat.succ_le_of_lt hℓ₀γ)
      omega
  have hconfluent_zero :
      (derivConfluentEvalBlock
        ((derivativeBlockPolys F lam ∘
          finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hlam.sum_eq] :
            n = ∑ u : Fin lam.length, lam[u.1])) ∘
          finCongr hμ_sum)
        r).det = 0 := by
    have h1 :
        (ε : K) * (derivConfluentEvalBlock
          ((derivativeBlockPolys F lam ∘
            finCongr (by rw [← List.sum_ofFn, List.ofFn_getElem, hlam.sum_eq] :
              n = ∑ u : Fin lam.length, lam[u.1])) ∘
            finCongr hμ_sum)
          r).det = 0 := by
      rw [← hdet_rel]
      exact hMsq_det
    exact ε.mul_right_eq_zero.mp h1
  simp [hconfluent_zero]

/-- Bridge from splitting polynomials (`F.Splits`) to distinct-root multiplicity factorization
with `μ = multiplicityVector F`. -/
theorem exists_distinct_roots_factorization_of_splits {K : Type*} [Field K] [DecidableEq K]
    {F : K[X]} (hF_split : F.Splits) (hF_ne : F ≠ 0) :
    ∃ r : Fin (multiplicityVector F).length → K,
      Function.Injective r ∧
      F = C F.leadingCoeff *
        ∏ j : Fin (multiplicityVector F).length, (X - C (r j)) ^ (multiplicityVector F)[j.1] := by
  obtain ⟨r, hr, _, hfac⟩ := exists_roots_of_multiplicityVector_eq hF_split hF_ne rfl
  exact ⟨r, hr, hfac⟩

/-- Corollary of Lemma 4.5 for splitting polynomials: if $F \in K[X]$ splits over $K$ with
$\deg F = n > 0$ and leading coefficient $a_n \ne 0$, then
$D(\overline{\mathrm{mult}(F)}) \ne 0$. -/
theorem multiplicityDiscriminant_conjugateVec_multiplicityVector_ne_zero {K : Type*} [Field K]
    [CharZero K] [DecidableEq K] {n : ℕ} (hn : 0 < n) {F : K[X]} (hF_split : F.Splits)
    (hF_deg : F.natDegree = n) (hF_lc : F.leadingCoeff ≠ 0) :
    multiplicityDiscriminant F (conjugateVec (multiplicityVector F)) ≠ 0 := by
  have hF_ne : F ≠ 0 := leadingCoeff_ne_zero.mp hF_lc
  have hμ : IsMultiplicityVector n (multiplicityVector F) := by
    rw [← hF_deg]
    exact isMultiplicityVector_multiplicityVector hF_split
  obtain ⟨r, hr, hfac⟩ := exists_distinct_roots_factorization_of_splits hF_split hF_ne
  exact multiplicityDiscriminant_conjugateVec_ne_zero hn hF_lc hμ hr hfac

/-- Corollary of Lemma 4.6 for splitting polynomials: if $F \in K[X]$ splits over $K$ with
$\deg F = n > 0$, leading coefficient $a_n \ne 0$, and $\boldsymbol{\lambda} \in \mathcal{M}(n)$
satisfies $\overline{\mathrm{mult}(F)} \prec_{\mathrm{lex}} \boldsymbol{\lambda}$, then
$D(\boldsymbol{\lambda}) = 0$. -/
theorem multiplicityDiscriminant_eq_zero_of_lexLT_multiplicityVector {K : Type*} [Field K]
    [CharZero K] [DecidableEq K] {n : ℕ} (hn : 0 < n) {F : K[X]} (hF_split : F.Splits)
    (hF_deg : F.natDegree = n) (hF_lc : F.leadingCoeff ≠ 0)
    {lam : List ℕ} (hlam : IsMultiplicityVector n lam)
    (hlex : LexLT (conjugateVec (multiplicityVector F)) lam) :
    multiplicityDiscriminant F lam = 0 := by
  have hF_ne : F ≠ 0 := leadingCoeff_ne_zero.mp hF_lc
  have hμ : IsMultiplicityVector n (multiplicityVector F) := by
    rw [← hF_deg]
    exact isMultiplicityVector_multiplicityVector hF_split
  obtain ⟨r, hr, hfac⟩ := exists_distinct_roots_factorization_of_splits hF_split hF_ne
  exact multiplicityDiscriminant_eq_zero_of_lexLT hn hF_lc hμ hr hfac hlam hlex

end MainLemmas

/-! ### Theorem 3.5 (`thm:main_result`), Section 4.3, and Example 3.6 -/

section MainTheoremSection

/-- Section 4.3 (`Proof of Theorem thm:main_result`, `SCM-2023-0009.tex`, lines 1798–1830):
Let $F \in K[X]$ split over $K$ with $\deg F = n > 0$ and leading coefficient $a_n \ne 0$.
If $\boldsymbol{\delta} \in \mathcal{M}(n)$ is the lexicographic maximum among all
$\boldsymbol{\gamma} \in \mathcal{M}(n)$ with $D(\boldsymbol{\gamma}) \ne 0$ (i.e.,
$D(\boldsymbol{\delta}) \ne 0$ and $D(\boldsymbol{\gamma}) = 0$ whenever
$\boldsymbol{\delta} \prec_{\mathrm{lex}} \boldsymbol{\gamma}$), then
$\mathrm{mult}(F) = \overline{\boldsymbol{\delta}}$. -/
theorem multiplicityVector_eq_conjugateVec_of_lexMax {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {n : ℕ} (hn : 0 < n) {F : K[X]} (hF_split : F.Splits)
    (hF_deg : F.natDegree = n) (hF_lc : F.leadingCoeff ≠ 0)
    {δ : List ℕ} (hδ : IsMultiplicityVector n δ)
    (hδ_ne : multiplicityDiscriminant F δ ≠ 0)
    (hδ_max : ∀ γ : List ℕ, IsMultiplicityVector n γ → LexLT δ γ →
      multiplicityDiscriminant F γ = 0) :
    multiplicityVector F = conjugateVec δ := by
  have hμ : IsMultiplicityVector n (multiplicityVector F) := by
    rw [← hF_deg]
    exact isMultiplicityVector_multiplicityVector hF_split
  have hconj_μ : IsMultiplicityVector n (conjugateVec (multiplicityVector F)) :=
    isMultiplicityVector_conjugateVec hμ
  rcases lexLT_trichotomous δ (conjugateVec (multiplicityVector F)) with hlt | heq | hgt
  · exfalso
    exact multiplicityDiscriminant_conjugateVec_multiplicityVector_ne_zero hn hF_split hF_deg hF_lc
      (hδ_max _ hconj_μ hlt)
  · rw [heq, conjugateVec_conjugateVec hμ]
  · exfalso
    exact hδ_ne
      (multiplicityDiscriminant_eq_zero_of_lexLT_multiplicityVector hn hF_split hF_deg hF_lc hδ hgt)

/-- Theorem 3.5 (`thm:main_result`, Equivalence Form, `SCM-2023-0009.tex`, Eq. 2):
Let $F \in K[X]$ split over $K$ with $\deg F = n > 0$ and $a_n \ne 0$. Let
$L = [\boldsymbol{\mu}_0, \boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_p]$ enumerate
$\mathcal{M}(n)$ in lexicographically decreasing order of conjugates
($i < j \implies \overline{\boldsymbol{\mu}_j} \prec_{\mathrm{lex}} \overline{\boldsymbol{\mu}_i}$).
Then for every $i \in \{0, \dots, p\}$,
$$\mathrm{mult}(F) = \boldsymbol{\mu}_i \iff
D(\overline{\boldsymbol{\mu}_0}) = \cdots = D(\overline{\boldsymbol{\mu}_{i-1}}) = 0
\;\wedge\; D(\overline{\boldsymbol{\mu}_i}) \ne 0.$$ -/
theorem multiplicityVector_eq_iff_discriminants {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n : ℕ} (hn : 0 < n) {F : K[X]} (hF_split : F.Splits) (hF_deg : F.natDegree = n)
    (hF_lc : F.leadingCoeff ≠ 0) (L : List (List ℕ))
    (hL_mem : ∀ μ, μ ∈ L ↔ μ ∈ potentialMultiplicityVectors n)
    (hL_sorted : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → LexLT (conjugateVec L[j]) (conjugateVec L[i]))
    (i : Fin L.length) :
    multiplicityVector F = L[i.1] ↔
      (∀ j : Fin L.length, j < i → multiplicityDiscriminant F (conjugateVec L[j.1]) = 0) ∧
      multiplicityDiscriminant F (conjugateVec L[i.1]) ≠ 0 := by
  have hμ : IsMultiplicityVector n (multiplicityVector F) := by
    rw [← hF_deg]
    exact isMultiplicityVector_multiplicityVector hF_split
  have hμ_mem : multiplicityVector F ∈ L :=
    (hL_mem _).mpr (mem_potentialMultiplicityVectors_iff.mpr hμ)
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hμ_mem
  have hLi : IsMultiplicityVector n L[i.1] :=
    mem_potentialMultiplicityVectors_iff.mp ((hL_mem _).mp (List.getElem_mem i.2))
  constructor
  · intro heq
    have hik : i.1 = k := by
      have hnodup : L.Nodup := by
        refine List.nodup_iff_injective_getElem.mpr fun a b hab => ?_
        by_contra hne
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact lexLT_irrefl (conjugateVec L[a.1]) (by
            have h := hL_sorted a.1 b.1 a.2 b.2 hlt
            simp [hab] at h)
        · exact hne rfl
        · exact lexLT_irrefl (conjugateVec L[b.1]) (by
            have h := hL_sorted b.1 a.1 b.2 a.2 hgt
            simp [hab] at h)
      exact (List.Nodup.getElem_inj_iff hnodup).mp (heq.symm.trans hk_eq.symm)
    refine ⟨fun j hji => ?_, ?_⟩
    · have hLj : IsMultiplicityVector n L[j.1] :=
        mem_potentialMultiplicityVectors_iff.mp ((hL_mem _).mp (List.getElem_mem j.2))
      have hconj_Lj : IsMultiplicityVector n (conjugateVec L[j.1]) :=
        isMultiplicityVector_conjugateVec hLj
      have hlex : LexLT (conjugateVec (multiplicityVector F)) (conjugateVec L[j.1]) := by
        rw [← hk_eq]
        exact hL_sorted j.1 k j.2 hk_lt (by omega)
      exact multiplicityDiscriminant_eq_zero_of_lexLT_multiplicityVector hn hF_split hF_deg hF_lc
        hconj_Lj hlex
    · rw [← heq]
      exact multiplicityDiscriminant_conjugateVec_multiplicityVector_ne_zero hn hF_split
        hF_deg hF_lc
  · rintro ⟨hprev, hne⟩
    have hconj_Li : IsMultiplicityVector n (conjugateVec L[i.1]) :=
      isMultiplicityVector_conjugateVec hLi
    have hmax : ∀ γ : List ℕ, IsMultiplicityVector n γ → LexLT (conjugateVec L[i.1]) γ →
        multiplicityDiscriminant F γ = 0 := by
      intro γ hγ hlex
      have hconj_γ_mem : conjugateVec γ ∈ L :=
        (hL_mem _).mpr (mem_potentialMultiplicityVectors_iff.mpr
          (isMultiplicityVector_conjugateVec hγ))
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hconj_γ_mem
      have hconj_Lj_eq : conjugateVec L[j] = γ := by
        rw [hj_eq, conjugateVec_conjugateVec hγ]
      have hji : j < i.1 := by
        by_contra hnot
        rcases eq_or_lt_of_le (Nat.not_lt.mp hnot) with hij_eq | hij
        · have hij' : L[i.1] = L[j] := by simp only [hij_eq]
          have hconj_eq : conjugateVec L[i.1] = γ := by rw [hij', hconj_Lj_eq]
          rw [hconj_eq] at hlex
          exact lexLT_irrefl γ hlex
        · have hrev := hL_sorted i.1 j i.2 hj_lt hij
          rw [hconj_Lj_eq] at hrev
          exact lexLT_asymm hlex hrev
      rw [← hconj_Lj_eq]
      exact hprev ⟨j, hj_lt⟩ hji
    have hres :=
      multiplicityVector_eq_conjugateVec_of_lexMax hn hF_split hF_deg hF_lc hconj_Li hne hmax
    rw [hres, conjugateVec_conjugateVec hLi]

/-- Decision-cascade evaluation (`if-else-if` chain in Theorem 3.5, `SCM-2023-0009.tex`, Eq. 1):
returns the first partition $\boldsymbol{\mu}_i$ in `L` for which
$D(\overline{\boldsymbol{\mu}_i}) \ne 0$. -/
noncomputable def classifyMultiplicityByDiscriminants {K : Type*} [Field K]
    (F : K[X]) : List (List ℕ) → Option (List ℕ)
  | [] => none
  | μ :: L =>
    by
      classical
      exact if multiplicityDiscriminant F (conjugateVec μ) ≠ 0 then some μ
        else classifyMultiplicityByDiscriminants F L

private lemma classifyMultiplicityByDiscriminants_eq_some_iff {K : Type*} [Field K]
    (F : K[X]) :
    ∀ (L : List (List ℕ)) (μ : List ℕ),
      classifyMultiplicityByDiscriminants F L = some μ ↔
        ∃ i : Fin L.length, L[i.1] = μ ∧
          (∀ j : Fin L.length, j < i → multiplicityDiscriminant F (conjugateVec L[j.1]) = 0) ∧
          multiplicityDiscriminant F (conjugateVec L[i.1]) ≠ 0
  | [], μ => by simp [classifyMultiplicityByDiscriminants]
  | a :: L, μ => by
    classical
    simp only [classifyMultiplicityByDiscriminants]
    split_ifs with ha
    · constructor
      · intro h
        have ha_eq : a = μ := Option.some.inj h
        exact ⟨⟨0, Nat.zero_lt_succ _⟩, ha_eq, fun j hj => by
          have : j.1 < 0 := hj
          omega, ha⟩
      · rintro ⟨⟨_ | i, hi⟩, hget, hprev, _⟩
        · have hget' : a = μ := hget
          rw [hget']
        · exfalso
          exact ha (hprev ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ i))
    · push Not at ha
      rw [classifyMultiplicityByDiscriminants_eq_some_iff F L μ]
      constructor
      · rintro ⟨i, hget, hprev, hne⟩
        refine ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, hget, ?_, hne⟩
        rintro ⟨_ | j, hj⟩ hlt
        · exact ha
        · exact hprev ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hlt)
      · rintro ⟨⟨_ | i, hi⟩, hget, hprev, hne⟩
        · exfalso
          exact hne ha
        · refine ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, hget, ?_, hne⟩
          intro j hji
          exact hprev ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hji)

/-- Theorem 3.5 (`thm:main_result`, `if-else-if` Cascade Form, `SCM-2023-0009.tex`, Eq. 1):
Under the hypotheses of Theorem 3.5, the `if-else-if` cascade
`classifyMultiplicityByDiscriminants F L` returns `some (multiplicityVector F)`. -/
theorem classifyMultiplicityByDiscriminants_eq_some {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {n : ℕ} (hn : 0 < n) {F : K[X]} (hF_split : F.Splits)
    (hF_deg : F.natDegree = n) (hF_lc : F.leadingCoeff ≠ 0) (L : List (List ℕ))
    (hL_mem : ∀ μ, μ ∈ L ↔ μ ∈ potentialMultiplicityVectors n)
    (hL_sorted : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → LexLT (conjugateVec L[j]) (conjugateVec L[i])) :
    classifyMultiplicityByDiscriminants F L = some (multiplicityVector F) := by
  have hμ : IsMultiplicityVector n (multiplicityVector F) := by
    rw [← hF_deg]
    exact isMultiplicityVector_multiplicityVector hF_split
  have hμ_mem : multiplicityVector F ∈ L :=
    (hL_mem _).mpr (mem_potentialMultiplicityVectors_iff.mpr hμ)
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hμ_mem
  rw [classifyMultiplicityByDiscriminants_eq_some_iff]
  refine ⟨⟨k, hk_lt⟩, hk_eq, ?_⟩
  exact (multiplicityVector_eq_iff_discriminants hn hF_split hF_deg hF_lc L hL_mem hL_sorted
    ⟨k, hk_lt⟩).mp hk_eq.symm

/-- Complex-polynomial specialization of Theorem 3.5 (`SCM-2023-0009.tex`, Section 2 & Theorem 3.5):
every nonzero $F \in \mathbb{C}[X]$ splits over $\mathbb{C}$, so
`classifyMultiplicityByDiscriminants F L = some (multiplicityVector F)` holds directly from
$F.\mathrm{natDegree} = n > 0$. -/
theorem classifyMultiplicityByDiscriminants_complex {n : ℕ} (hn : 0 < n)
    {F : ℂ[X]} (hF_deg : F.natDegree = n) (L : List (List ℕ))
    (hL_mem : ∀ μ, μ ∈ L ↔ μ ∈ potentialMultiplicityVectors n)
    (hL_sorted : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → LexLT (conjugateVec L[j]) (conjugateVec L[i])) :
    classifyMultiplicityByDiscriminants F L = some (multiplicityVector F) := by
  classical
  have hF_lc : F.leadingCoeff ≠ 0 := by
    intro h0
    have hF0 : F = 0 := leadingCoeff_eq_zero.mp h0
    rw [hF0, Polynomial.natDegree_zero] at hF_deg
    omega
  exact classifyMultiplicityByDiscriminants_eq_some hn (IsAlgClosed.splits F) hF_deg hF_lc L
    hL_mem hL_sorted

/-- The 7 partitions of $n = 5$ ordered in lexicographically decreasing order of their
conjugates (`SCM-2023-0009.tex`, Example 3.6). -/
def sortedPartitionsFive : List (List ℕ) :=
  [[1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1], [3, 1, 1], [3, 2], [4, 1], [5]]

/-- `sortedPartitionsFive` enumerates `potentialMultiplicityVectors 5` in strictly decreasing
lexicographic order of conjugates. -/
theorem sortedPartitionsFive_spec :
    (∀ μ, μ ∈ sortedPartitionsFive ↔ μ ∈ potentialMultiplicityVectors 5) ∧
    (∀ (i j : ℕ) (hi : i < sortedPartitionsFive.length) (hj : j < sortedPartitionsFive.length),
      i < j → LexLT (conjugateVec sortedPartitionsFive[j])
        (conjugateVec sortedPartitionsFive[i])) := by
  refine ⟨fun μ => ?_, ?_⟩
  · rw [potentialMultiplicityVectors_five]
    simp only [sortedPartitionsFive, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  · have hpair : ∀ a b : Fin sortedPartitionsFive.length, a < b →
        LexLT (conjugateVec sortedPartitionsFive[b.1])
          (conjugateVec sortedPartitionsFive[a.1]) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | decide
    intro i j hi hj hij
    exact hpair ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- Example 3.6 (`SCM-2023-0009.tex`, lines 569–592): for a degree-$5$ splitting polynomial
$F \in K[X]$ (`F.natDegree = 5`, `F.leadingCoeff ≠ 0`),
$$\mathrm{mult}(F) = (2, 2, 1) \iff D(5) = 0 \;\wedge\; D(4, 1) = 0 \;\wedge\; D(3, 2) \ne 0,$$
and the full $7$-way decision cascade `classifyMultiplicityByDiscriminants F sortedPartitionsFive`
recovers `some (multiplicityVector F)`. -/
theorem example3_6_degree_five {K : Type*} [Field K] [CharZero K] [DecidableEq K] {F : K[X]}
    (hF_split : F.Splits) (hF_deg : F.natDegree = 5) (hF_lc : F.leadingCoeff ≠ 0) :
    classifyMultiplicityByDiscriminants F sortedPartitionsFive = some (multiplicityVector F) ∧
    (multiplicityVector F = [2, 2, 1] ↔
      multiplicityDiscriminant F [5] = 0 ∧
      multiplicityDiscriminant F [4, 1] = 0 ∧
      multiplicityDiscriminant F [3, 2] ≠ 0) := by
  obtain ⟨hmem, hsort⟩ := sortedPartitionsFive_spec
  refine ⟨classifyMultiplicityByDiscriminants_eq_some (by decide) hF_split hF_deg hF_lc
    sortedPartitionsFive hmem hsort, ?_⟩
  have hiff := multiplicityVector_eq_iff_discriminants (by decide : 0 < 5) hF_split hF_deg hF_lc
    sortedPartitionsFive hmem hsort ⟨2, by decide⟩
  simp only [sortedPartitionsFive, List.getElem_cons_succ, List.getElem_cons_zero,
    conjugateVec_five_221] at hiff
  rw [hiff]
  constructor
  · rintro ⟨hprev, hne⟩
    refine ⟨?_, ?_, hne⟩
    · simpa [sortedPartitionsFive, conjugateVec_five_11111] using
        hprev ⟨0, by decide⟩ (by decide)
    · simpa [sortedPartitionsFive, conjugateVec_five_2111] using
        hprev ⟨1, by decide⟩ (by decide)
  · rintro ⟨h5, h41, h32⟩
    refine ⟨fun j hj => ?_, h32⟩
    have hj_val : j.1 < 2 := hj
    rcases j with ⟨_ | _ | j, hj_len⟩
    · simpa [sortedPartitionsFive, conjugateVec_five_11111] using h5
    · simpa [sortedPartitionsFive, conjugateVec_five_2111] using h41
    · exfalso
      exact (Nat.not_lt_of_ge (by omega : 2 ≤ j + 2)) hj_val

/-- Example 3.6 instantiated on `examplePoly2_2 = X^5 - 5X^4 + 7X^3 + X^2 - 8X + 4` from
Example 2.2: `classifyMultiplicityByDiscriminants examplePoly2_2 sortedPartitionsFive` returns
`some [2, 2, 1]`, and the discriminants satisfy $D(5) = D(4, 1) = 0$ and $D(3, 2) \ne 0$. -/
theorem example3_6_examplePoly2_2 :
    classifyMultiplicityByDiscriminants examplePoly2_2 sortedPartitionsFive = some [2, 2, 1] ∧
      multiplicityDiscriminant examplePoly2_2 [5] = 0 ∧
      multiplicityDiscriminant examplePoly2_2 [4, 1] = 0 ∧
      multiplicityDiscriminant examplePoly2_2 [3, 2] ≠ 0 := by
  have hlc : examplePoly2_2.leadingCoeff ≠ 0 := by
    intro h0
    have hzero : examplePoly2_2 = 0 := leadingCoeff_eq_zero.mp h0
    have hdeg := natDegree_examplePoly2_2
    rw [hzero, Polynomial.natDegree_zero] at hdeg
    omega
  have hex :=
    example3_6_degree_five (IsAlgClosed.splits examplePoly2_2) natDegree_examplePoly2_2 hlc
  rw [multiplicityVector_examplePoly2_2] at hex
  exact ⟨hex.1, hex.2.mp rfl⟩

/-- Canonical enumeration of $\mathcal{M}(n)$ in strictly decreasing lexicographic order of
conjugates, witnessing the sorted list hypothesis in Theorem 3.5 for arbitrary degree $n$. -/
noncomputable def sortedPotentialMultiplicityVectors (n : ℕ) : List (List ℕ) :=
  (potentialMultiplicityVectors n).toList.mergeSort
    (fun a b => decide (conjugateVec b ≤ conjugateVec a))

theorem mem_sortedPotentialMultiplicityVectors_iff {n : ℕ} {μ : List ℕ} :
    μ ∈ sortedPotentialMultiplicityVectors n ↔ μ ∈ potentialMultiplicityVectors n := by
  rw [sortedPotentialMultiplicityVectors, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

/-- `sortedPotentialMultiplicityVectors n` has no duplicate partitions. -/
theorem sortedPotentialMultiplicityVectors_nodup (n : ℕ) :
    (sortedPotentialMultiplicityVectors n).Nodup := by
  rw [sortedPotentialMultiplicityVectors, (List.mergeSort_perm _ _).nodup_iff]
  exact Finset.nodup_toList _

/-- `sortedPotentialMultiplicityVectors n` is strictly decreasing in the lexicographic order of
conjugate partitions. -/
theorem sortedPotentialMultiplicityVectors_sorted (n : ℕ) :
    ∀ (i j : ℕ) (hi : i < (sortedPotentialMultiplicityVectors n).length)
      (hj : j < (sortedPotentialMultiplicityVectors n).length),
      i < j →
        LexLT (conjugateVec (sortedPotentialMultiplicityVectors n)[j])
          (conjugateVec (sortedPotentialMultiplicityVectors n)[i]) := by
  let r : List ℕ → List ℕ → Bool := fun a b => decide (conjugateVec b ≤ conjugateVec a)
  have htrans : ∀ a b c : List ℕ, r a b = true → r b c = true → r a c = true := by
    intro a b c hab hbc
    simp only [r, decide_eq_true_eq] at hab hbc ⊢
    exact le_trans hbc hab
  have htotal : ∀ a b : List ℕ, (r a b || r b a) = true := by
    intro a b
    simp only [r, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpw :
      (sortedPotentialMultiplicityVectors n).Pairwise
        (fun a b => conjugateVec b ≤ conjugateVec a) := by
    have h := List.pairwise_mergeSort htrans htotal (potentialMultiplicityVectors n).toList
    exact h.imp (fun {a b} hab => by simpa [r] using hab)
  have hnodup := sortedPotentialMultiplicityVectors_nodup n
  intro i j hi hj hij
  have hle : conjugateVec (sortedPotentialMultiplicityVectors n)[j] ≤
      conjugateVec (sortedPotentialMultiplicityVectors n)[i] :=
    (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
  have hne : (sortedPotentialMultiplicityVectors n)[j] ≠
      (sortedPotentialMultiplicityVectors n)[i] :=
    (List.Nodup.getElem_inj_iff hnodup).ne.mpr (Nat.ne_of_gt hij)
  have hi_mem : IsMultiplicityVector n (sortedPotentialMultiplicityVectors n)[i] :=
    mem_potentialMultiplicityVectors_iff.mp
      (mem_sortedPotentialMultiplicityVectors_iff.mp (List.getElem_mem hi))
  have hj_mem : IsMultiplicityVector n (sortedPotentialMultiplicityVectors n)[j] :=
    mem_potentialMultiplicityVectors_iff.mp
      (mem_sortedPotentialMultiplicityVectors_iff.mp (List.getElem_mem hj))
  have hconj_ne : conjugateVec (sortedPotentialMultiplicityVectors n)[j] ≠
      conjugateVec (sortedPotentialMultiplicityVectors n)[i] := by
    intro heq
    apply hne
    have h1 := congrArg conjugateVec heq
    rwa [conjugateVec_conjugateVec hj_mem, conjugateVec_conjugateVec hi_mem] at h1
  rw [lexLT_iff_lt]
  exact lt_of_le_of_ne hle hconj_ne

/-- Existence of a sorted enumeration of $\mathcal{M}(n)$ in Theorem 3.5 for every $n$. -/
theorem exists_sorted_potentialMultiplicityVectors (n : ℕ) :
    ∃ L : List (List ℕ),
      (∀ μ, μ ∈ L ↔ μ ∈ potentialMultiplicityVectors n) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j → LexLT (conjugateVec L[j]) (conjugateVec L[i])) :=
  ⟨sortedPotentialMultiplicityVectors n,
    fun _ => mem_sortedPotentialMultiplicityVectors_iff,
    sortedPotentialMultiplicityVectors_sorted n⟩

private lemma replicate_one_lexLT_of_ne {n : ℕ} {γ : List ℕ} (hγ : IsMultiplicityVector n γ)
    (hne : γ ≠ List.replicate n 1) :
    LexLT (List.replicate n 1) γ := by
  rcases lexLT_trichotomous (List.replicate n 1) γ with hlt | heq | hgt
  · exact hlt
  · exact absurd heq.symm hne
  · exfalso
    obtain ⟨ℓ, hℓγ, hℓrep, heq, hlt⟩ :=
      exists_sum_take_lt_of_lexLT hγ (isMultiplicityVector_replicate_one n) hgt
    have hℓ_lt_n : ℓ < n := by simpa using hℓrep
    have hge1 : 1 ≤ γ[ℓ]'hℓγ := hγ.getElem_pos ℓ hℓγ
    have hval : (List.replicate n 1)[ℓ]'hℓrep = 1 := by simp
    omega

/-- Remark 3.7 connection to Theorem 3.5: in any sorted enumeration $L$ of $\mathcal{M}(n)$
($n > 0$), the final entry is $[n]$, whose conjugate is $(1, \dots, 1)$ where
$D(1, \dots, 1) \ne 0$. -/
theorem getLast_eq_singleton_of_sorted {n : ℕ} (hn : 0 < n) (L : List (List ℕ))
    (hL_mem : ∀ μ, μ ∈ L ↔ μ ∈ potentialMultiplicityVectors n)
    (hL_sorted : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → LexLT (conjugateVec L[j]) (conjugateVec L[i]))
    (hL_ne : L ≠ []) :
    L.getLast hL_ne = [n] ∧ conjugateVec (L.getLast hL_ne) = List.replicate n 1 := by
  have hsn_mem : [n] ∈ L := (hL_mem _).mpr (singleton_mem_potentialMultiplicityVectors hn)
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hsn_mem
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  have hlast_lt : L.length - 1 < L.length := Nat.sub_lt hlen_pos Nat.one_pos
  have hk_last : k = L.length - 1 := by
    by_contra hne
    have hlt_last : k < L.length - 1 := by omega
    have hlex := hL_sorted k (L.length - 1) hk_lt hlast_lt hlt_last
    rw [hk_eq, conjugateVec_singleton hn] at hlex
    have hlast_is : IsMultiplicityVector n L[L.length - 1] :=
      mem_potentialMultiplicityVectors_iff.mp ((hL_mem _).mp (List.getElem_mem hlast_lt))
    have hconj_is := isMultiplicityVector_conjugateVec hlast_is
    have hne_rep : conjugateVec L[L.length - 1] ≠ List.replicate n 1 := by
      intro heq
      exact lexLT_irrefl (List.replicate n 1) (heq ▸ hlex)
    exact lexLT_asymm hlex (replicate_one_lexLT_of_ne hconj_is hne_rep)
  have heq : L.getLast hL_ne = [n] := by
    rw [List.getLast_eq_getElem hL_ne]
    subst hk_last
    exact hk_eq
  exact ⟨heq, by rw [heq, conjugateVec_singleton hn]⟩

/-- Canonical cascade form of Theorem 3.5 (`thm:main_result`) using
`sortedPotentialMultiplicityVectors n`, requiring no external list parameter. -/
theorem classifyMultiplicityByDiscriminants_sorted {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {n : ℕ} (hn : 0 < n) {F : K[X]} (hF_split : F.Splits)
    (hF_deg : F.natDegree = n) (hF_lc : F.leadingCoeff ≠ 0) :
    classifyMultiplicityByDiscriminants F (sortedPotentialMultiplicityVectors n) =
      some (multiplicityVector F) :=
  classifyMultiplicityByDiscriminants_eq_some hn hF_split hF_deg hF_lc
    (sortedPotentialMultiplicityVectors n)
    (fun _ => mem_sortedPotentialMultiplicityVectors_iff)
    (sortedPotentialMultiplicityVectors_sorted n)

/-- Canonical complex specialization of Theorem 3.5 (`thm:main_result`) on $\mathbb{C}[X]$ using
`sortedPotentialMultiplicityVectors n`. -/
theorem classifyMultiplicityByDiscriminants_complex_sorted {n : ℕ} (hn : 0 < n)
    {F : ℂ[X]} (hF_deg : F.natDegree = n) :
    classifyMultiplicityByDiscriminants F (sortedPotentialMultiplicityVectors n) =
      some (multiplicityVector F) :=
  classifyMultiplicityByDiscriminants_complex hn hF_deg
    (sortedPotentialMultiplicityVectors n)
    (fun _ => mem_sortedPotentialMultiplicityVectors_iff)
    (sortedPotentialMultiplicityVectors_sorted n)

/-- Remark 4.3 (`SCM-2023-0009.tex`, lines 778–791): treating the generic roots
$\alpha_1, \dots, \alpha_n$ as formal indeterminates `MvPolynomial.X` over $K$ with nonzero
leading coefficient $a_n \in K$, the numerator determinant of Equation `(eqs:discr_in_roots)` is
divisible in $K[\alpha_1, \dots, \alpha_n]$ by the Vandermonde determinant
$V(\alpha_1, \dots, \alpha_n)$, and evaluating the exact polynomial quotient at any (possibly
coalescent) $n$-tuple $\beta : \mathrm{Fin}\ n \to K$ yields $D(\boldsymbol{\gamma})$ for
$F_\beta = a_n \prod_{j=1}^n (X - \beta_j)$. -/
theorem remark4_3_exact_division_polynomial {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {a_n : K} (han : a_n ≠ 0) {γ : List ℕ} (hγ : IsMultiplicityVector n γ) :
    let S := MvPolynomial (Fin n) K
    let α : Fin n → S := MvPolynomial.X
    let F_gen : S[X] := C (MvPolynomial.C a_n) * ∏ j : Fin n, (X - C (α j))
    let hγ_sum : ∑ j : Fin γ.length, γ[j.1] = n := by
      rw [← List.sum_ofFn, List.ofFn_getElem, hγ.sum_eq]
    let numPoly : S :=
      MvPolynomial.C (a_n ^ ((γ.headI : ℤ) - 2)) *
        (Matrix.of fun i j : Fin n =>
          ((derivativeBlockPolys F_gen γ ∘ finCongr hγ_sum.symm) i).eval (α j)).det
    let quotPoly : S := MvPolynomial.C a_n⁻¹ * multiplicityDiscriminantDet F_gen γ
    quotPoly * descVandermondeDet α = numPoly ∧
      descVandermondeDet α ∣ numPoly ∧
      ∀ (β : Fin n → K),
        MvPolynomial.eval β quotPoly =
          multiplicityDiscriminant (C a_n * ∏ j : Fin n, (X - C (β j))) γ := by
  intro S α F_gen hγ_sum numPoly quotPoly
  have hF_gen_eq : F_gen = C (MvPolynomial.C a_n) * ∏ j : Fin n, (X - C (α j)) := rfl
  have hF_gen' : F_gen = C (MvPolynomial.C a_n) * ∏ j : Fin n, (X - C (α j)) ^ (1 : ℕ) := by
    simp [F_gen]
  have hF_deg : F_gen.natDegree = n := by
    rw [hF_gen', natDegree_C_mul_prod_X_sub_C_pow (MvPolynomial.C_ne_zero.mpr han)]
    simp
  have hF_lc : F_gen.leadingCoeff = MvPolynomial.C a_n := by
    rw [hF_gen', leadingCoeff_C_mul_prod_X_sub_C_pow]
  have haug := detPoly_augmentedPolys_mul_descVandermondeDet hn (MvPolynomial.C_ne_zero.mpr han)
    α hF_gen_eq
    (fun i => natDegree_derivativeBlockPolys_le hn hF_deg hγ (finCongr hγ_sum.symm i))
  change detPoly (augmentedPolys F_gen (derivativeBlockPolys F_gen γ ∘ finCongr hγ_sum.symm)) *
    descVandermondeDet α =
    (MvPolynomial.C a_n) ^ (n - 1) *
      (Matrix.of fun i j : Fin n =>
        ((derivativeBlockPolys F_gen γ ∘ finCongr hγ_sum.symm) i).eval (α j)).det at haug
  rw [detPoly_augmentedPolys_discriminantPolys_eq hn hF_deg hγ, hF_lc] at haug
  have hhead_pos : 1 ≤ γ.headI := hγ.headI_pos hn
  have hhead_le : γ.headI ≤ n := hγ.headI_le
  have hquot_mul : quotPoly * descVandermondeDet α = numPoly := by
    have hu : (MvPolynomial.C a_n : S) ^ (n - γ.headI + 1) ≠ 0 :=
      pow_ne_zero _ (MvPolynomial.C_ne_zero.mpr han)
    apply mul_left_cancel₀ hu
    have h_an_unit : (MvPolynomial.C a_n : S) * MvPolynomial.C a_n⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ han, map_one]
    have hlhs :
        (MvPolynomial.C a_n : S) ^ (n - γ.headI + 1) * (quotPoly * descVandermondeDet α) =
          (MvPolynomial.C a_n) ^ (n - γ.headI) * multiplicityDiscriminantDet F_gen γ *
            descVandermondeDet α := by
      dsimp only [quotPoly]
      calc
        (MvPolynomial.C a_n) ^ (n - γ.headI + 1) *
            (MvPolynomial.C a_n⁻¹ * multiplicityDiscriminantDet F_gen γ * descVandermondeDet α)
            = (MvPolynomial.C a_n) ^ (n - γ.headI) * ((MvPolynomial.C a_n) * MvPolynomial.C a_n⁻¹) *
                multiplicityDiscriminantDet F_gen γ * descVandermondeDet α := by
              rw [pow_succ]; ring
        _ = (MvPolynomial.C a_n) ^ (n - γ.headI) * multiplicityDiscriminantDet F_gen γ *
              descVandermondeDet α := by rw [h_an_unit, mul_one]
    have hrhs :
        (MvPolynomial.C a_n : S) ^ (n - γ.headI + 1) * numPoly =
          (MvPolynomial.C a_n) ^ (n - 1) *
            (Matrix.of fun i j : Fin n =>
              ((derivativeBlockPolys F_gen γ ∘ finCongr hγ_sum.symm) i).eval (α j)).det := by
      dsimp only [numPoly]
      rw [← mul_assoc]
      congr 1
      rw [← map_pow, ← map_pow, ← map_mul]
      congr 1
      rw [← zpow_natCast a_n (n - γ.headI + 1), ← zpow_natCast a_n (n - 1), ← zpow_add₀ han]
      congr 1
      omega
    rw [hlhs, hrhs, haug]
  refine ⟨hquot_mul, ⟨quotPoly, by rw [mul_comm, hquot_mul]⟩, fun β => ?_⟩
  let φ : S →+* K := MvPolynomial.eval β
  have hmap_F : F_gen.map φ = C a_n * ∏ j : Fin n, (X - C (β j)) := by
    dsimp only [F_gen, φ, α]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    have hc : (MvPolynomial.eval β) (MvPolynomial.C a_n) = a_n := MvPolynomial.eval_C a_n
    have hx : ∀ j : Fin n, (MvPolynomial.eval β) (MvPolynomial.X j) = β j := MvPolynomial.eval_X
    simp [hc, hx]
  have hmap_der : ∀ (k : ℕ) (P : S[X]),
      (Polynomial.derivative^[k] P).map φ = Polynomial.derivative^[k] (P.map φ) := by
    intro k
    induction k with
    | zero => intro P; rfl
    | succ k ih =>
      intro P
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← Polynomial.derivative_map, ih]
  have hmap_det :
      φ (multiplicityDiscriminantDet F_gen γ) =
        multiplicityDiscriminantDet (C a_n * ∏ j : Fin n, (X - C (β j))) γ := by
    rw [multiplicityDiscriminantDet_def, multiplicityDiscriminantDet_def, detPoly_def, detPoly_def,
      RingHom.map_det]
    congr 1
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coefMatrix_apply,
      multiplicityDiscriminantPolys_apply, discriminantPolySigma_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs
    · rw [← Polynomial.coeff_map, hmap_der, hmap_F]
    · simp
  have hFβ_lc : (C a_n * ∏ j : Fin n, (X - C (β j))).leadingCoeff = a_n := by
    have h1 : (C a_n * ∏ j : Fin n, (X - C (β j))) =
        C a_n * ∏ j : Fin n, (X - C (β j)) ^ (1 : ℕ) := by simp
    rw [h1, leadingCoeff_C_mul_prod_X_sub_C_pow]
  dsimp only [quotPoly]
  change φ (MvPolynomial.C a_n⁻¹ * multiplicityDiscriminantDet F_gen γ) = _
  rw [map_mul, show φ (MvPolynomial.C a_n⁻¹) = a_n⁻¹ from MvPolynomial.eval_C _,
    hmap_det, multiplicityDiscriminant_def, hFβ_lc]

end MainTheoremSection

end Papers.arxiv_2301_00315
