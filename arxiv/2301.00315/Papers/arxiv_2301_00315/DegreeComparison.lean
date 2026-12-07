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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2301_00315.HY21Discriminant

/-!
# Maximum Degree Comparison, HY22 Exact Polynomiality, and Table 1 (Section 5.2)

This module formalizes Subsection 5.2 (`Lemma 5.1`, `Table 1`, and `Figure 1`) of Hong and Yang,
*Parametric "Non-nested" Discriminants for Multiplicities of Univariate Polynomials*
(`arXiv:2301.00315v3`, `SCM-2023-0009.tex`), building on the generic polynomial, general HY21
discriminant, `Remark 5.2`, and principal subresultant bounds in
`Papers.«arxiv-2301.00315».HY21Discriminant`:

## Main declarations

- `Papers.«arxiv-2301.00315».maxDegYHZ`, `Papers.«arxiv-2301.00315».maxDegHY21`,
  `Papers.«arxiv-2301.00315».maxDegHY22`: the maximum-degree formulas of Lemma 5.1.
- `Papers.«arxiv-2301.00315».lemma5_1_yhz`, `Papers.«arxiv-2301.00315».lemma5_1_yhz_ge_hy21`,
  `Papers.«arxiv-2301.00315».maxDegYHZ_pair_even`,
  `Papers.«arxiv-2301.00315».maxDegYHZ_pair_odd`,
  `Papers.«arxiv-2301.00315».lemma5_1_strict_for_four_le`: YHZ degree lower bound
  $2n + 3^{\mu_2} - 4\mu_2$ (`Lemma 5.1(1)`), universal bound $2n - 1 \le d_{\mathrm{YHZ}}$, and
  strict exponential separation for $n \ge 4$.
- `Papers.«arxiv-2301.00315».lemma5_1_hy22_totalDegree_le`,
  `Papers.«arxiv-2301.00315».leadingCoeff_dvd_multiplicityDiscriminantDet`,
  `Papers.«arxiv-2301.00315».lemma5_1_hy21_totalDegree_eq`,
  `Papers.«arxiv-2301.00315».lemma5_1_hy22_exact_poly`: exact HY21 attainment $2n - 1$ on
  $\mathrm{psc}_0(F, F')$ (`Lemma 5.1(2)`), leading-coefficient divisibility, and unique exact
  HY22 discriminant polynomial $D(\boldsymbol{\gamma}) \in \mathbb{Z}[X_0, \dots, X_n]$ of total
  degree at most $n + \gamma_1 - 2 \le 2n - 2$, attaining $2n - 2$ at $[n]$ (`Lemma 5.1(3)`).
- `Papers.«arxiv-2301.00315».table1_degree_comparison`: exact maximal degree values and universal
  maximality over $\mathcal{M}(n)$ for $n = 3, \dots, 9$ (`Table 1` and `Figure 1`).

## Source correspondence

Source file: `SCM-2023-0009.tex`

- Lemma 5.1 (`lem:compare`, lines 2095–2191): `maxDegYHZ`, `maxDegHY21`, `maxDegHY22`,
  `lemma5_1_yhz`, `lemma5_1_yhz_ge_hy21`, `lemma5_1_strict_for_four_le`,
  `lemma5_1_hy22_totalDegree_le`, `leadingCoeff_dvd_multiplicityDiscriminantDet`,
  `lemma5_1_hy21_totalDegree_eq`, `lemma5_1_hy22_exact_poly`.
- Table 1 and Figure 1 (lines 2204–2230, `graph.eps.png`): `table1_degree_comparison`.
-/

public section

namespace Papers.arxiv_2301_00315

open Polynomial

/-! ### Auxiliary Polynomial Coefficient & Multivariate Total-Degree Helpers -/

section Helpers

private lemma coeff_sum_monomial {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (c : ι → R) (k : ℕ) :
    (∑ i ∈ s, monomial (f i) (c i)).coeff k = ∑ i ∈ s, if f i = k then c i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, coeff_monomial,
      Finsupp.single_apply, ih]

private lemma coeff_iterate_derivative_eq {R : Type*} [CommRing R] :
    ∀ (k d : ℕ) (F : R[X]),
      (Polynomial.derivative^[k] F).coeff d = (Nat.descFactorial (d + k) k : R) * F.coeff (d + k)
  | 0, d, _ => by simp
  | k + 1, d, F => by
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative,
      coeff_iterate_derivative_eq k (d + 1) F]
    have hnat : Nat.descFactorial (d + 1 + k) k * (d + 1) =
        Nat.descFactorial (d + (k + 1)) (k + 1) := by
      have h1 : d + 1 + k = d + (k + 1) := by omega
      have h2 : d + (k + 1) - k = d + 1 := by omega
      rw [h1, Nat.descFactorial_succ, h2, mul_comm]
    have hcast :
        (Nat.descFactorial (d + 1 + k) k : R) * ((d : R) + 1) =
          (Nat.descFactorial (d + (k + 1)) (k + 1) : R) := by
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := R)) hnat
    have h1 : d + 1 + k = d + (k + 1) := by omega
    calc
      (Nat.descFactorial (d + 1 + k) k : R) * F.coeff (d + 1 + k) * ((d : R) + 1)
          = ((Nat.descFactorial (d + 1 + k) k : R) * ((d : R) + 1)) * F.coeff (d + 1 + k) := by
            ring
      _ = (Nat.descFactorial (d + (k + 1)) (k + 1) : R) * F.coeff (d + (k + 1)) := by
            rw [hcast, h1]

private lemma dvd_det_of_col_zero_dvd {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) R) (d : R) (hd : ∀ i : Fin m, d ∣ M i ⟨0, hm⟩) :
    d ∣ M.det := by
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => ?_
  let j0 : Fin m := ⟨0, hm⟩
  have h0 : (∏ i : Fin m, M (σ i) i) =
      M (σ j0) j0 * ∏ i ∈ Finset.univ.erase j0, M (σ i) i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
  rw [h0]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hd (σ j0)) _) _

private lemma totalDegree_det_le_of_entry_le_one {σ R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ R))
    (hM : ∀ i j : Fin m, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ m := by
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun perm _ => ?_
  rw [← zsmul_eq_mul]
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc
    ∑ i : Fin m, (M (perm i) i).totalDegree ≤ ∑ _i : Fin m, 1 :=
      Finset.sum_le_sum fun i _ => hM (perm i) i
    _ = m := by simp

private lemma totalDegree_X_mul_eq {σ R : Type*} [CommRing R] (i : σ)
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    (MvPolynomial.X i * p).totalDegree = p.totalDegree + 1 := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_X_mul, Finset.sup_map]
  have hfn : ((fun s : σ →₀ ℕ => s.sum fun _ e => e) ∘
        ⇑(addLeftEmbedding (Finsupp.single i 1))) =
      ((fun x : ℕ => x + 1) ∘ fun s => s.sum fun _ e => e) := by
    ext s
    rw [Function.comp_apply, Function.comp_apply, addLeftEmbedding_apply,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm]
  rw [hfn, ← Finset.apply_sup_eq_sup_comp_of_nonempty
    (fun _ _ h => Nat.add_le_add_right h 1) hne]

private lemma totalDegree_eval₂Hom_le {σ τ R : Type*} [CommRing R] (f : σ → MvPolynomial τ R)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (MvPolynomial.eval₂Hom MvPolynomial.C f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc
    ∑ i ∈ m.support, (f i ^ m i).totalDegree
      ≤ ∑ i ∈ m.support, m i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ => (Nat.mul_le_mul_left (m i) (hf i)).trans (mul_one _).le
    _ = (m.sum fun _ e => e) := rfl
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

end Helpers

/-! ### Subsection 5.2: Maximum Degrees (Lemma 5.1, Table 1, Figure 1) -/

section DegreeComparison

/-- The closed-form maximum degree $d_{\mathrm{YHZ}}(\boldsymbol{\mu})$ stated in
Lemma 5.1(1) (`SCM-2023-0009.tex`, line 2106, following Hong–Yang 2020, Assumption 2) for
$\boldsymbol{\mu} = (\mu_1, \dots, \mu_m) \in \mathcal{M}(n)$, where
$m_j = \#\{\mu_k : \mu_k \ge j\}$. -/
@[expose] def maxDegYHZ (μ : List ℕ) : ℚ :=
  if μ.length ≤ 1 then
    2 * (μ.sum : ℚ) - 1
  else
    let μ₁ := μ[0]!
    let μ₂ := μ[1]!
    let m : ℕ → ℕ := fun j => μ.countP (fun x => j ≤ x)
    let prodPart : ℚ := ∏ j ∈ Finset.Icc 1 μ₂, (2 * (m j : ℚ) - 1)
    let factor : ℚ :=
      if μ₁ = μ₂ then 1
      else if μ₁ = μ₂ + 1 then 1 + 2 / (2 * (m μ₂ : ℚ) - 1)
      else 2 * ((μ₁ : ℚ) - (μ₂ : ℚ)) - 1
    prodPart * factor

theorem maxDegYHZ_def (μ : List ℕ) :
    maxDegYHZ μ =
      if μ.length ≤ 1 then
        2 * (μ.sum : ℚ) - 1
      else
        let μ₁ := μ[0]!
        let μ₂ := μ[1]!
        let m : ℕ → ℕ := fun j => μ.countP (fun x => j ≤ x)
        let prodPart : ℚ := ∏ j ∈ Finset.Icc 1 μ₂, (2 * (m j : ℚ) - 1)
        let factor : ℚ :=
          if μ₁ = μ₂ then 1
          else if μ₁ = μ₂ + 1 then 1 + 2 / (2 * (m μ₂ : ℚ) - 1)
          else 2 * ((μ₁ : ℚ) - (μ₂ : ℚ)) - 1
        prodPart * factor := rfl

/-- The maximum degree $d_{\mathrm{HY21}}(n) = 2n - 1$ of the polynomials appearing in HY21's
condition (`SCM-2023-0009.tex`, Lemma 5.1(2)). -/
@[expose] def maxDegHY21 (n : ℕ) : ℕ :=
  2 * n - 1

theorem maxDegHY21_def (n : ℕ) : maxDegHY21 n = 2 * n - 1 := rfl

/-- The maximum degree $d_{\mathrm{HY22}}(n) = 2n - 2$ of the polynomials appearing in HY22's
condition (`SCM-2023-0009.tex`, Lemma 5.1(3)). -/
@[expose] def maxDegHY22 (n : ℕ) : ℕ :=
  2 * n - 2

theorem maxDegHY22_def (n : ℕ) : maxDegHY22 n = 2 * n - 2 := rfl

private theorem prod_two_mul_sub_one_ge (x : ℕ → ℕ) :
    ∀ k : ℕ, 1 ≤ k → (∀ j ∈ Finset.Icc 1 k, 2 ≤ x j) →
      (3 : ℚ) ^ k + 2 * (∑ j ∈ Finset.Icc 1 k, (x j : ℚ)) - 4 * (k : ℚ) ≤
        ∏ j ∈ Finset.Icc 1 k, (2 * (x j : ℚ) - 1)
  | 0, hk, _ => by omega
  | 1, _, hx => by
    have hx1 : (2 : ℚ) ≤ x 1 := by exact_mod_cast hx 1 (by simp)
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, pow_one,
      Nat.cast_one]
    linarith
  | k + 2, _, hx => by
    have hk1 : 1 ≤ k + 1 := by omega
    have hprev := prod_two_mul_sub_one_ge x (k + 1) hk1
      (fun j hj => hx j (Finset.Icc_subset_Icc_right (by omega) hj))
    have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
    have hxk2 : (2 : ℚ) ≤ x (k + 2) := by exact_mod_cast hx (k + 2) (by simp)
    have hsum_ge : (2 : ℚ) * ((k + 1 : ℕ) : ℚ) ≤ ∑ j ∈ Finset.Icc 1 (k + 1), (x j : ℚ) := by
      have h1 : ∑ _j ∈ Finset.Icc 1 (k + 1), (2 : ℚ) ≤ ∑ j ∈ Finset.Icc 1 (k + 1), (x j : ℚ) :=
        Finset.sum_le_sum fun j hj => by
          exact_mod_cast hx j (Finset.Icc_subset_Icc_right (by omega) hj)
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
      have hcard : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hcard, mul_comm] at h1
      exact h1
    have hpow_ge : (3 : ℚ) ≤ (3 : ℚ) ^ (k + 1) := by
      have : (3 : ℕ) ≤ 3 ^ (k + 1) :=
        le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
      exact_mod_cast this
    have hP_ge : (3 : ℚ) ≤ ∏ j ∈ Finset.Icc 1 (k + 1), (2 * (x j : ℚ) - 1) := by
      linarith
    rw [hsplit, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem]
    set P := ∏ j ∈ Finset.Icc 1 (k + 1), (2 * (x j : ℚ) - 1)
    set S := ∑ j ∈ Finset.Icc 1 (k + 1), (x j : ℚ)
    have hmul :
        (2 * (x (k + 2) : ℚ) - 1) * P = 3 * P + 2 * ((x (k + 2) : ℚ) - 2) * P := by ring
    have hterm1 : 3 * ((3 : ℚ) ^ (k + 1) + 2 * S - 4 * ((k + 1 : ℕ) : ℚ)) ≤ 3 * P := by
      linarith
    have hterm2 : 2 * ((x (k + 2) : ℚ) - 2) * 3 ≤ 2 * ((x (k + 2) : ℚ) - 2) * P := by
      nlinarith
    have hpow_succ : (3 : ℚ) ^ (k + 2) = 3 * (3 : ℚ) ^ (k + 1) := by ring
    push_cast at hsum_ge hterm1 hpow_succ ⊢
    linarith

private theorem sum_eq_sum_countP_add_sub {n : ℕ} {μ : List ℕ} (hμ : IsMultiplicityVector n μ)
    (hm : 1 < μ.length) :
    n = (∑ j ∈ Finset.Icc 1 μ[1], μ.countP (fun x => j ≤ x)) + (μ[0] - μ[1]) := by
  have hconj := isMultiplicityVector_conjugateVec hμ
  have hlen_conj : (conjugateVec μ).length = μ[0] := by
    rw [length_conjugateVec]
    cases μ with
    | nil => simp at hm
    | cons a t => rfl
  have hμ1_ge_μ2 : μ[1] ≤ μ[0] := hμ.getElem_le_getElem (by omega) hm
  have hsum_conj : ∑ i : Fin (conjugateVec μ).length, (conjugateVec μ)[i.1] = n := by
    rw [← List.sum_ofFn, List.ofFn_getElem, hconj.sum_eq]
  have hsum_range : ∑ j ∈ Finset.range μ[0], μ.countP (fun x => j + 1 ≤ x) = n := by
    rw [← hsum_conj]
    have h1 :
        (∑ i : Fin (conjugateVec μ).length, (conjugateVec μ)[i.1]) =
          ∑ i : Fin μ[0], μ.countP (fun x => i.1 + 1 ≤ x) := by
      refine Fintype.sum_equiv (finCongr hlen_conj) _ _ fun i => ?_
      have hi_lt : i.1 < (conjugateVec μ).length := i.2
      exact getElem_conjugateVec μ i.1 hi_lt
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => μ.countP (fun x => j + 1 ≤ x))]
  have hsplit : Finset.range μ[0] = Finset.range μ[1] ∪ Finset.Ico μ[1] μ[0] := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hμ1_ge_μ2).symm
  have hdisj : Disjoint (Finset.range μ[1]) (Finset.Ico μ[1] μ[0]) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 μ[1] μ[0]
  rw [hsplit, Finset.sum_union hdisj] at hsum_range
  have hpart1 :
      ∑ j ∈ Finset.range μ[1], μ.countP (fun x => j + 1 ≤ x) =
        ∑ j ∈ Finset.Icc 1 μ[1], μ.countP (fun x => j ≤ x) := by
    rw [Finset.range_eq_Ico]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
      omega
    · intro a _ b _ h
      omega
    · intro b hb
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hb ⊢
      exact ⟨b - 1, by omega, by omega⟩
    · intro j _
      rfl
  have hpart2 :
      ∑ j ∈ Finset.Ico μ[1] μ[0], μ.countP (fun x => j + 1 ≤ x) = μ[0] - μ[1] := by
    have hconst : ∀ j ∈ Finset.Ico μ[1] μ[0], μ.countP (fun x => j + 1 ≤ x) = 1 := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hlt_len : j < (conjugateVec μ).length := by omega
      rw [← getElem_conjugateVec μ j hlt_len]
      have hge1 : 0 < (conjugateVec μ)[j] := by
        rw [← le_getElem_iff_lt_conjugateVec hμ hlt_len (by omega)]
        omega
      have hlt2 : ¬ (1 < (conjugateVec μ)[j]) := by
        rw [← le_getElem_iff_lt_conjugateVec hμ hlt_len hm]
        omega
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

/-- Lemma 5.1(1) (`lem:compare`, `SCM-2023-0009.tex`, Section 5.2):
For $\boldsymbol{\mu} = (\mu_1, \dots, \mu_m) \in \mathcal{M}(n)$:
* When $m = 1$, $d_{\mathrm{YHZ}}(\boldsymbol{\mu}) = 2n - 1$.
* When $m > 1$, $d_{\mathrm{YHZ}}(\boldsymbol{\mu}) \ge 2n + 3^{\mu_2} - 4\mu_2$. -/
theorem lemma5_1_yhz {n : ℕ} {μ : List ℕ} (hμ : IsMultiplicityVector n μ) :
    (μ.length = 1 → maxDegYHZ μ = 2 * (n : ℚ) - 1) ∧
    (∀ hm : 1 < μ.length, 2 * (n : ℚ) + (3 : ℚ) ^ μ[1] - 4 * (μ[1] : ℚ) ≤ maxDegYHZ μ) := by
  refine ⟨fun hm1 => ?_, fun hm => ?_⟩
  · simp [maxDegYHZ, hm1, hμ.sum_eq]
  · have hlen_not_le : ¬ μ.length ≤ 1 := by omega
    rcases μ with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hm
    · simp at hm
    · have hμ0 : (a :: b :: t)[0]! = (a :: b :: t)[0] := rfl
      have hμ1 : (a :: b :: t)[1]! = (a :: b :: t)[1] := rfl
      let μ' : List ℕ := a :: b :: t
      have hμ2_pos : 1 ≤ μ'[1] := hμ.pos (List.getElem_mem hm)
      have hμ1_ge_μ2 : μ'[1] ≤ μ'[0] := hμ.getElem_le_getElem (by omega) hm
      let m : ℕ → ℕ := fun j => μ'.countP (fun x => j ≤ x)
      have hm_ge2 : ∀ j ∈ Finset.Icc 1 μ'[1], 2 ≤ m j := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        have hlen_conj : (conjugateVec μ').length = μ'[0] := by
          rw [length_conjugateVec]
          rfl
        have hlt_len : j - 1 < (conjugateVec μ').length := by omega
        have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj.1
        have hmj : m j = (conjugateVec μ')[j - 1] := by
          have hg := (getElem_conjugateVec μ' (j - 1) hlt_len).symm
          simpa only [m, hj_eq] using hg
        have h_lt1 : 1 < (conjugateVec μ')[j - 1] := by
          rw [← le_getElem_iff_lt_conjugateVec hμ hlt_len hm]
          exact Nat.le_trans (Nat.le_of_eq hj_eq) hj.2
        omega
      have hprod_lb := prod_two_mul_sub_one_ge m μ'[1] hμ2_pos hm_ge2
      have hn_decomp :
          (n : ℚ) = (∑ j ∈ Finset.Icc 1 μ'[1], (m j : ℚ)) + ((μ'[0] : ℚ) - (μ'[1] : ℚ)) := by
        have hnat := sum_eq_sum_countP_add_sub hμ hm
        have hnat' : (n : ℚ) =
            ((∑ j ∈ Finset.Icc 1 μ'[1], m j : ℕ) : ℚ) + ((μ'[0] - μ'[1] : ℕ) : ℚ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sum] at hnat'
        rw [Nat.cast_sub hμ1_ge_μ2] at hnat'
        exact hnat'
      set P : ℚ := ∏ j ∈ Finset.Icc 1 μ'[1], (2 * (m j : ℚ) - 1)
      set S : ℚ := ∑ j ∈ Finset.Icc 1 μ'[1], (m j : ℚ)
      have hS_ge : (2 : ℚ) * (μ'[1] : ℚ) ≤ S := by
        have h1 : ∑ _j ∈ Finset.Icc 1 μ'[1], (2 : ℚ) ≤ S :=
          Finset.sum_le_sum fun j hj => by exact_mod_cast hm_ge2 j hj
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
        have hcard : μ'[1] + 1 - 1 = μ'[1] := by omega
        rw [hcard, mul_comm] at h1
        exact h1
      have hpow_ge : (3 : ℚ) ≤ (3 : ℚ) ^ μ'[1] := by
        have : (3 : ℕ) ≤ 3 ^ μ'[1] :=
          le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hμ2_pos)
        exact_mod_cast this
      have hP_ge3 : (3 : ℚ) ≤ P := by linarith
      simp only [maxDegYHZ, hlen_not_le, ↓reduceIte, hμ0, hμ1]
      change 2 * (n : ℚ) + (3 : ℚ) ^ μ'[1] - 4 * (μ'[1] : ℚ) ≤
        P * (if μ'[0] = μ'[1] then (1 : ℚ)
          else if μ'[0] = μ'[1] + 1 then 1 + 2 / (2 * (m μ'[1] : ℚ) - 1)
          else 2 * ((μ'[0] : ℚ) - (μ'[1] : ℚ)) - 1)
      split_ifs with heq1 heq2
      · have h01 : (μ'[0] : ℚ) = (μ'[1] : ℚ) := by exact_mod_cast heq1
        rw [hn_decomp, h01]
        norm_num
        linarith
      · have h01 : (μ'[0] : ℚ) = (μ'[1] : ℚ) + 1 := by exact_mod_cast heq2
        have hm_last : (2 : ℚ) ≤ m μ'[1] := by
          exact_mod_cast hm_ge2 μ'[1] (Finset.right_mem_Icc.mpr hμ2_pos)
        have hden_pos : (0 : ℚ) < 2 * (m μ'[1] : ℚ) - 1 := by norm_num; linarith
        have hP_ge_den : 2 * (m μ'[1] : ℚ) - 1 ≤ P := by
          have hmem : μ'[1] ∈ Finset.Icc 1 μ'[1] := Finset.right_mem_Icc.mpr hμ2_pos
          dsimp only [P]
          rw [← Finset.mul_prod_erase _ _ hmem]
          have hrest :
              (1 : ℚ) ≤ ∏ j ∈ (Finset.Icc 1 μ'[1]).erase μ'[1], (2 * (m j : ℚ) - 1) := by
            have hsub : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 μ'[1] →
                (1 : ℚ) ≤ ∏ j ∈ s, (2 * (m j : ℚ) - 1) := by
              intro s
              induction s using Finset.induction_on with
              | empty => intro _; simp
              | @insert a s ha ih =>
                intro hs
                rw [Finset.prod_insert ha]
                have ha_ge : (2 : ℚ) ≤ m a := by
                  exact_mod_cast hm_ge2 a (hs (Finset.mem_insert_self a s))
                have hfac : (1 : ℚ) ≤ 2 * (m a : ℚ) - 1 := by linarith
                have hs' := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
                nlinarith
            exact hsub _ (Finset.erase_subset _ _)
          exact le_mul_of_one_le_right (le_of_lt hden_pos) hrest
        have hfrac : (1 : ℚ) ≤ P / (2 * (m μ'[1] : ℚ) - 1) :=
          (one_le_div hden_pos).mpr hP_ge_den
        have hmul_eq : P * (1 + 2 / (2 * (m μ'[1] : ℚ) - 1)) =
            P + 2 * (P / (2 * (m μ'[1] : ℚ) - 1)) := by ring
        rw [hn_decomp, h01]
        norm_num at hmul_eq ⊢
        rw [hmul_eq]
        linarith
      · have hd_ge2 : (2 : ℚ) ≤ (μ'[0] : ℚ) - (μ'[1] : ℚ) := by
          have : 2 ≤ μ'[0] - μ'[1] := by omega
          have : ((2 : ℕ) : ℚ) ≤ ((μ'[0] - μ'[1] : ℕ) : ℚ) := by exact_mod_cast this
          rw [Nat.cast_sub hμ1_ge_μ2] at this
          simpa using this
        set d : ℚ := (μ'[0] : ℚ) - (μ'[1] : ℚ)
        have hmul_eq : P * (2 * d - 1) = P + (2 * d - 2) * P := by ring
        have hterm : (2 * d - 2) * 3 ≤ (2 * d - 2) * P := by nlinarith
        rw [hn_decomp]
        norm_num at hmul_eq ⊢
        rw [hmul_eq]
        linarith

private lemma three_pow_sub_four_mul_ge :
    ∀ k : ℕ, 1 ≤ k → (-1 : ℚ) ≤ (3 : ℚ) ^ k - 4 * (k : ℚ)
  | 0, hk => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
    have hk1 : 1 ≤ k + 1 := by omega
    have ih := three_pow_sub_four_mul_ge (k + 1) hk1
    have hk_ge : (1 : ℚ) ≤ (k + 1 : ℕ) := by exact_mod_cast hk1
    have hpow : (3 : ℚ) ^ (k + 2) = 3 * (3 : ℚ) ^ (k + 1) := by ring
    push_cast at ih hk_ge ⊢; rw [hpow]; linarith

private lemma three_pow_sub_four_mul_ge_one :
    ∀ k : ℕ, 2 ≤ k → (1 : ℚ) ≤ (3 : ℚ) ^ k - 4 * (k : ℚ)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by norm_num
  | k + 3, _ => by
    have hk2 : 2 ≤ k + 2 := by omega
    have ih := three_pow_sub_four_mul_ge_one (k + 2) hk2
    have hk_ge : (2 : ℚ) ≤ (k + 2 : ℕ) := by exact_mod_cast hk2
    have hpow : (3 : ℚ) ^ (k + 3) = 3 * (3 : ℚ) ^ (k + 2) := by ring
    push_cast at ih hk_ge ⊢; rw [hpow]; linarith

/-- Universal comparison between YHZ and HY21: for every $n \ge 1$ and $\boldsymbol{\mu} \in
\mathcal{M}(n)$, $d_{\mathrm{HY21}}(n) \le d_{\mathrm{YHZ}}(\boldsymbol{\mu})$, with strict
inequality whenever $m > 1$ and $\mu_2 \ge 2$. -/
theorem lemma5_1_yhz_ge_hy21 {n : ℕ} (hn : 1 ≤ n) {μ : List ℕ} (hμ : IsMultiplicityVector n μ) :
    (maxDegHY21 n : ℚ) ≤ maxDegYHZ μ ∧
      (∀ hm : 1 < μ.length, 2 ≤ μ[1] → (maxDegHY21 n : ℚ) < maxDegYHZ μ) := by
  have hhy : (maxDegHY21 n : ℚ) = 2 * (n : ℚ) - 1 := by
    rw [maxDegHY21_def, Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨hm1, hm_gt⟩ := lemma5_1_yhz hμ
  refine ⟨?_, fun hm hμ2 => ?_⟩
  · have hlen := hμ.length_pos hn
    rcases Nat.eq_or_lt_of_le hlen with h1 | hm
    · rw [hm1 h1.symm, hhy]
    · have h1 := hm_gt hm
      have h2 := three_pow_sub_four_mul_ge μ[1] (hμ.pos (List.getElem_mem hm))
      norm_num at h1 h2 hhy ⊢; linarith
  · have h1 := hm_gt hm
    have h2 := three_pow_sub_four_mul_ge_one μ[1] hμ2
    norm_num at h1 h2 hhy ⊢; linarith

/-- Exact YHZ degree formula on balanced even partitions $(k, k) \in \mathcal{M}(2k)$ ($k \ge 1$):
$d_{\mathrm{YHZ}}(k, k) = 3^k$. -/
theorem maxDegYHZ_pair_even {k : ℕ} (hk : 1 ≤ k) :
    IsMultiplicityVector (2 * k) [k, k] ∧ maxDegYHZ [k, k] = (3 : ℚ) ^ k := by
  refine ⟨⟨by simp, fun x hx => ?_, by simp; omega⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hk
  · rw [maxDegYHZ_def]
    have hnot : ¬ ([k, k] : List ℕ).length ≤ 1 := by simp
    have h0 : ([k, k] : List ℕ)[0]! = k := rfl
    have h1 : ([k, k] : List ℕ)[1]! = k := rfl
    rw [ite_eq_right hnot, h0, h1]; dsimp only; rw [ite_eq_left rfl, mul_one]
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        (2 * (([k, k].countP (fun x => j ≤ x) : ℕ) : ℚ) - 1) = 3 := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have hcnt : [k, k].countP (fun x => j ≤ x) = 2 := by simp [hj.2]
      rw [hcnt]; norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc]
    rw [show k + 1 - 1 = k by omega]

/-- Exact YHZ degree formula on balanced odd partitions $(k + 1, k) \in \mathcal{M}(2k + 1)$
($k \ge 1$): $d_{\mathrm{YHZ}}(k + 1, k) = 5 \cdot 3^{k - 1}$. -/
theorem maxDegYHZ_pair_odd {k : ℕ} (hk : 1 ≤ k) :
    IsMultiplicityVector (2 * k + 1) [k + 1, k] ∧
      maxDegYHZ [k + 1, k] = 5 * (3 : ℚ) ^ (k - 1) := by
  refine ⟨⟨by simp, fun x hx => ?_, by simp; omega⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · rw [maxDegYHZ_def]
    have hnot : ¬ ([k + 1, k] : List ℕ).length ≤ 1 := by simp
    have h0 : ([k + 1, k] : List ℕ)[0]! = k + 1 := rfl
    have h1 : ([k + 1, k] : List ℕ)[1]! = k := rfl
    rw [ite_eq_right hnot, h0, h1]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left rfl]
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        (2 * (([k + 1, k].countP (fun x => j ≤ x) : ℕ) : ℚ) - 1) = 3 := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have hcnt : [k + 1, k].countP (fun x => j ≤ x) = 2 := by
        simp [hj.2, le_trans hj.2 (Nat.le_succ k)]
      rw [hcnt]; norm_num
    have hmk : [k + 1, k].countP (fun x => k ≤ x) = 2 := by simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc, hmk]
    have hcard : k + 1 - 1 = k := by omega
    rw [hcard]
    rcases k with _ | k
    · omega
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring

/-- Strict exponential separation for all $n \ge 4$: taking $\boldsymbol{\mu} = (k, k)$ for
$n = 2k$ or $(k + 1, k)$ for $n = 2k + 1$, we have
$d_{\mathrm{HY22}}(n) < d_{\mathrm{HY21}}(n) < d_{\mathrm{YHZ}}(\boldsymbol{\mu})$. -/
theorem lemma5_1_strict_for_four_le (n : ℕ) (hn : 4 ≤ n) :
    let μ := [n / 2 + n % 2, n / 2]
    IsMultiplicityVector n μ ∧
      (maxDegHY22 n : ℚ) < (maxDegHY21 n : ℚ) ∧
      (maxDegHY21 n : ℚ) < maxDegYHZ μ := by
  intro μ
  have hk : 2 ≤ n / 2 := by omega
  have hmod : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have hhy : (maxDegHY22 n : ℚ) < (maxDegHY21 n : ℚ) := by
    have : maxDegHY22 n < maxDegHY21 n := by simp [maxDegHY22, maxDegHY21]; omega
    exact_mod_cast this
  rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
  · have hμ_eq : μ = [n / 2, n / 2] := by simp [μ, hm0]
    have h2n : n = 2 * (n / 2) := by omega
    obtain ⟨hvis, _⟩ := maxDegYHZ_pair_even (k := n / 2) (by omega)
    rw [← h2n, ← hμ_eq] at hvis
    refine ⟨hvis, hhy, (lemma5_1_yhz_ge_hy21 (by omega) hvis).2 (by simp [μ]) ?_⟩
    simpa [μ] using hk
  · have hμ_eq : μ = [n / 2 + 1, n / 2] := by simp [μ, hm1]
    have h2n : n = 2 * (n / 2) + 1 := by omega
    obtain ⟨hvis, _⟩ := maxDegYHZ_pair_odd (k := n / 2) (by omega)
    rw [← h2n, ← hμ_eq] at hvis
    refine ⟨hvis, hhy, (lemma5_1_yhz_ge_hy21 (by omega) hvis).2 (by simp [μ]) ?_⟩
    simpa [μ] using hk

/-! ### Exact HY22 Polynomiality, Leading-Coefficient Division, and Degree `2 * n - 2` -/

/-- Generic degree upper bound for the determinant polynomial
`multiplicityDiscriminantDet F γ` in Lemma 5.1(3) (`SCM-2023-0009.tex`, Section 5.2):
$\deg \mathrm{dp}(P_{\boldsymbol{\gamma}}) \le n + \gamma_1 - 1 \le 2n - 1$. -/
theorem lemma5_1_hy22_totalDegree_le (n : ℕ) (hn : 1 ≤ n) {γ : List ℕ}
    (hγ : IsMultiplicityVector n γ) :
    (multiplicityDiscriminantDet (genericPoly n) γ).totalDegree ≤ n + γ.headI - 1 ∧
      (multiplicityDiscriminantDet (genericPoly n) γ).totalDegree ≤ 2 * n - 1 := by
  have hhead_pos := hγ.headI_pos hn
  have hhead_le := hγ.headI_le
  have hentry_deg : ∀ r c : Fin (∑ i, blockRowCounts γ i),
      (coefMatrix (multiplicityDiscriminantPolys (genericPoly n) γ) r c).totalDegree ≤ 1 := by
    intro r c
    obtain ⟨⟨i, k⟩, rfl⟩ := (blockFinEquiv (blockRowCounts γ)).surjective r
    rw [coefMatrix_apply, multiplicityDiscriminantPolys_blockFinEquiv,
      discriminantPolySigma_apply, Polynomial.coeff_mul_X_pow']
    split_ifs
    · rw [coeff_iterate_derivative_eq, ← nsmul_eq_mul]
      exact le_trans (MvPolynomial.totalDegree_smul_le _ _) totalDegree_genericPoly_coeff_le
    · simp
  have hdet_deg := totalDegree_det_le_of_entry_le_one _ hentry_deg
  have hsum := sum_blockRowCounts_eq_of_isMultiplicityVector hγ
  rw [multiplicityDiscriminantDet_def, detPoly_def]
  exact ⟨by omega, by omega⟩

/-- Leading-coefficient divisibility for HY22 (`SCM-2023-0009.tex`, Definition 3.2 & Lemma 5.1(3)):
$X_n$ divides `multiplicityDiscriminantDet (genericPoly n) γ` in $\mathbb{Z}[X_0, \dots, X_n]$
for every $n \ge 1$ and $\boldsymbol{\gamma} \in \mathcal{M}(n)$. -/
theorem leadingCoeff_dvd_multiplicityDiscriminantDet (n : ℕ) (hn : 1 ≤ n) {γ : List ℕ}
    (hγ : IsMultiplicityVector n γ) :
    MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ ∣ multiplicityDiscriminantDet (genericPoly n) γ := by
  have hhead_pos : 1 ≤ γ.headI := hγ.headI_pos hn
  have hsum : (∑ i, blockRowCounts γ i) = n + γ.headI - 1 :=
    sum_blockRowCounts_eq_of_isMultiplicityVector hγ
  have hdim_pos : 0 < ∑ i, blockRowCounts γ i := by omega
  rw [multiplicityDiscriminantDet_def, detPoly_def]
  refine dvd_det_of_col_zero_dvd hdim_pos _ _ fun r => ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := (blockFinEquiv (blockRowCounts γ)).surjective r
  rw [coefMatrix_apply, multiplicityDiscriminantPolys_blockFinEquiv,
    discriminantPolySigma_apply]
  dsimp only
  rw [Polynomial.coeff_mul_X_pow']
  have hcol_rev : ((⟨0, hdim_pos⟩ : Fin (∑ u, blockRowCounts γ u)).rev : ℕ) =
      (∑ u, blockRowCounts γ u) - 1 := by
    simp [Fin.val_rev]
  rw [hcol_rev, hsum]
  split_ifs with hle
  · rw [coeff_iterate_derivative_eq]
    rcases i with ⟨_ | j, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin (γ.length + 1)) = 0 := rfl
      have hblk0 : blockRowCounts γ ⟨0, hi⟩ = γ.headI - 1 := by rw [hi0, blockRowCounts_zero]
      have hk : (k.rev : ℕ) < γ.headI - 1 := hblk0 ▸ k.rev.2
      exact dvd_mul_of_dvd_right (genericPoly_coeff_of_ge (by omega)) _
    · have hj : j < γ.length := Nat.lt_of_succ_lt_succ hi
      have heq : (⟨j + 1, hi⟩ : Fin (γ.length + 1)) = (⟨j, hj⟩ : Fin γ.length).succ := rfl
      have hblkj : blockRowCounts γ ⟨j + 1, hi⟩ = γ[j] := by rw [heq, blockRowCounts_succ]
      have hk : (k.rev : ℕ) < γ[j] := hblkj ▸ k.rev.2
      have hγj : γ[j] ≤ γ.headI := hγ.getElem_le_headI j hj
      have hi1 : ((⟨j + 1, hi⟩ : Fin (γ.length + 1)) : ℕ) = j + 1 := rfl
      rw [hi1]
      exact dvd_mul_of_dvd_right (genericPoly_coeff_of_ge (by omega)) _
  · exact dvd_zero _

private theorem multiplicityDiscriminantDet_singleton_spec_eq (n : ℕ) (hn : 1 ≤ n) :
    let spec : Fin (n + 1) → MvPolynomial (Fin 2) ℤ := fun i =>
      if i.1 = n then MvPolynomial.X 1
      else if i.1 = 0 then MvPolynomial.X 0
      else 0
    let φ : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Fin 2) ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C spec
    ∃ s : ℤˣ,
      φ (multiplicityDiscriminantDet (genericPoly n) [n]) =
        MvPolynomial.C ((s : ℤ) * (n : ℤ) ^ n) *
          (MvPolynomial.X 0) ^ (n - 1) * (MvPolynomial.X 1) ^ n := by
  intro spec φ
  set Y0 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set Y1 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let F0 : (MvPolynomial (Fin 2) ℤ)[X] := (genericPoly n).map φ
  have hF0_coeff : ∀ k : ℕ, F0.coeff k =
      if k = n then Y1 else if k = 0 then Y0 else 0 := by
    intro k
    dsimp only [F0]
    rw [Polynomial.coeff_map, genericPoly_coeff]
    have h0n : (0 : ℕ) ≠ n := by omega
    split_ifs with hlt hkn hk0
    · simp [φ, spec, hkn, Y1]
    · simp [φ, spec, hk0, h0n, Y0]
    · simp [φ, spec, hkn, hk0]
    · exfalso; omega
    · exfalso; omega
    · simp
  have hmap_det :
      φ (multiplicityDiscriminantDet (genericPoly n) [n]) = multiplicityDiscriminantDet F0 [n] := by
    rw [multiplicityDiscriminantDet_def, multiplicityDiscriminantDet_def, detPoly_def, detPoly_def,
      RingHom.map_det]
    congr 1
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coefMatrix_apply,
      multiplicityDiscriminantPolys_apply, discriminantPolySigma_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs
    · rw [coeff_iterate_derivative_eq, coeff_iterate_derivative_eq, map_mul, map_natCast,
        Polynomial.coeff_map]
    · simp
  have hdim : (∑ i : Fin ([n].length + 1), blockRowCounts [n] i) = (n - 1) + n := by
    simp [Fin.sum_univ_succ, blockRowCounts_zero, blockRowCounts_succ]
  let M : Matrix (Fin ((n - 1) + n)) (Fin ((n - 1) + n)) (MvPolynomial (Fin 2) ℤ) :=
    (coefMatrix (multiplicityDiscriminantPolys F0 [n])).reindex (finCongr hdim) (finCongr hdim)
  have hM_det : multiplicityDiscriminantDet F0 [n] = M.det := by
    rw [multiplicityDiscriminantDet_def, detPoly_def, Matrix.det_reindex_self]
  have hM_top : ∀ (i : Fin (n - 1)) (c : Fin ((n - 1) + n)),
      M (Fin.castAdd n i) c =
        if c.1 = i.1 then Y1 else if c.1 = n + i.1 then Y0 else 0 := by
    intro i c
    have hi_lt := i.2; have hc_lt := c.2
    change coefMatrix (multiplicityDiscriminantPolys F0 [n])
      ((finCongr hdim).symm (Fin.castAdd n i)) ((finCongr hdim).symm c) = _
    have hblk0 : blockRowCounts [n] 0 = n - 1 := rfl
    let idx0 : Fin (blockRowCounts [n] 0) := ⟨i.1, hblk0.symm ▸ hi_lt⟩
    have hblk : (finCongr hdim).symm (Fin.castAdd n i) =
        blockFinEquiv (blockRowCounts [n]) ⟨0, idx0⟩ := by
      ext; rw [val_blockFinEquiv]; simp [Fin.val_castAdd, idx0]
    rw [coefMatrix_apply, hblk, multiplicityDiscriminantPolys_blockFinEquiv,
      discriminantPolySigma_apply]
    have hval0 : ((0 : Fin ([n].length + 1)) : ℕ) = 0 := rfl
    have hc_val : ((finCongr hdim).symm c : ℕ) = c.1 := rfl
    have hcrev : (((finCongr hdim).symm c).rev : ℕ) = (n - 1 + n - 1) - c.1 := by
      rw [Fin.val_rev, hc_val, hdim]; omega
    have hirev : (idx0.rev : ℕ) = (n - 2) - i.1 := by
      rw [Fin.val_rev]
      change blockRowCounts [n] 0 - (i.1 + 1) = (n - 2) - i.1
      rw [hblk0]
      omega
    rw [hval0, Function.iterate_zero_apply, hcrev, hirev, Polynomial.coeff_mul_X_pow']
    by_cases hle : n - 2 - i.1 ≤ (n - 1 + n - 1) - c.1
    · rw [ite_eq_left hle, hF0_coeff]
      by_cases hc1 : c.1 = i.1
      · rw [ite_eq_left hc1, ite_eq_left (show (n - 1 + n - 1) - c.1 - (n - 2 - i.1) = n by omega)]
      · by_cases hc2 : c.1 = n + i.1
        · rw [ite_eq_right hc1, ite_eq_left hc2,
            ite_eq_right (show (n - 1 + n - 1) - c.1 - (n - 2 - i.1) ≠ n by omega),
            ite_eq_left (show (n - 1 + n - 1) - c.1 - (n - 2 - i.1) = 0 by omega)]
        · rw [ite_eq_right hc1, ite_eq_right hc2,
            ite_eq_right (show (n - 1 + n - 1) - c.1 - (n - 2 - i.1) ≠ n by omega),
            ite_eq_right (show (n - 1 + n - 1) - c.1 - (n - 2 - i.1) ≠ 0 by omega)]
    · rw [ite_eq_right hle, ite_eq_right (by omega : c.1 ≠ i.1),
        ite_eq_right (by omega : c.1 ≠ n + i.1)]
  have hM_bot : ∀ (k : Fin n) (c : Fin ((n - 1) + n)),
      M (Fin.natAdd (n - 1) k) c = if c.1 = k.1 then (n : ℤ) * Y1 else 0 := by
    intro k c
    have hk_lt := k.2; have hc_lt := c.2
    change coefMatrix (multiplicityDiscriminantPolys F0 [n])
      ((finCongr hdim).symm (Fin.natAdd (n - 1) k)) ((finCongr hdim).symm c) = _
    have hblk1 : blockRowCounts [n] 1 = n := rfl
    let idx1 : Fin (blockRowCounts [n] 1) := ⟨k.1, hblk1.symm ▸ hk_lt⟩
    have hblk : (finCongr hdim).symm (Fin.natAdd (n - 1) k) =
        blockFinEquiv (blockRowCounts [n]) ⟨1, idx1⟩ := by
      ext; rw [val_blockFinEquiv]
      have hset : Finset.Iio (1 : Fin ([n].length + 1)) = {0} := by
        ext x; simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]
        change x.1 < 1 ↔ x.1 = 0; omega
      have hval : ((finCongr hdim).symm (Fin.natAdd (n - 1) k) : ℕ) =
          (Fin.natAdd (n - 1) k : ℕ) := rfl
      rw [hset, Finset.sum_singleton, blockRowCounts_zero, hval, Fin.val_natAdd]
      change _ = _ + k.1
      dsimp [List.headI]
    rw [coefMatrix_apply, hblk, multiplicityDiscriminantPolys_blockFinEquiv,
      discriminantPolySigma_apply]
    have hval1 : ((1 : Fin ([n].length + 1)) : ℕ) = 1 := rfl
    have hc_val : ((finCongr hdim).symm c : ℕ) = c.1 := rfl
    have hcrev : (((finCongr hdim).symm c).rev : ℕ) = (n - 1 + n - 1) - c.1 := by
      rw [Fin.val_rev, hc_val, hdim]; omega
    have hkrev : (idx1.rev : ℕ) = (n - 1) - k.1 := by
      rw [Fin.val_rev]
      change blockRowCounts [n] 1 - (k.1 + 1) = (n - 1) - k.1
      rw [hblk1]; omega
    rw [hval1, Function.iterate_one, hcrev, hkrev, Polynomial.coeff_mul_X_pow']
    by_cases hle : n - 1 - k.1 ≤ (n - 1 + n - 1) - c.1
    · rw [ite_eq_left hle, Polynomial.coeff_derivative, hF0_coeff]
      by_cases hck : c.1 = k.1
      · have hidx_eq : (n - 1 + n - 1) - c.1 - (n - 1 - k.1) + 1 = n := by omega
        have hidx_eq' : (n - 1 + n - 1) - c.1 - (n - 1 - k.1) = n - 1 := by omega
        rw [ite_eq_left hck, ite_eq_left hidx_eq, hidx_eq', Nat.cast_sub hn]
        push_cast; ring
      · rw [ite_eq_right hck,
          ite_eq_right (show (n - 1 + n - 1) - c.1 - (n - 1 - k.1) + 1 ≠ n by omega),
          ite_eq_right (show (n - 1 + n - 1) - c.1 - (n - 1 - k.1) + 1 ≠ 0 by omega), zero_mul]
    · rw [ite_eq_right hle, ite_eq_right (by omega : c.1 ≠ k.1)]
  let fPerm : Fin ((n - 1) + n) → Fin ((n - 1) + n) :=
    Fin.addCases (fun i : Fin (n - 1) => ⟨n + i.1, by omega⟩) (fun k : Fin n => ⟨k.1, by omega⟩)
  let gPerm : Fin ((n - 1) + n) → Fin ((n - 1) + n) := fun c =>
    if hc : c.1 < n then Fin.natAdd (n - 1) ⟨c.1, hc⟩
    else Fin.castAdd n ⟨c.1 - n, by omega⟩
  let σ₀ : Equiv.Perm (Fin ((n - 1) + n)) :=
    { toFun := fPerm
      invFun := gPerm
      left_inv := fun r => by
        refine Fin.addCases (fun i => ?_) (fun k => ?_) r
        · have hnot : ¬ (n + i.1 < n) := by omega
          simp only [fPerm, gPerm, Fin.addCases_left, dite_eq_right hnot]
          ext; simp [Fin.val_castAdd]
        · have hlt : k.1 < n := k.2
          simp only [fPerm, gPerm, Fin.addCases_right, dite_eq_left hlt, Fin.eta]
      right_inv := fun c => by
        dsimp only [gPerm]
        split_ifs with hc
        · simp only [fPerm, Fin.addCases_right, Fin.eta]
        · simp only [fPerm, Fin.addCases_left]
          ext; dsimp; omega }
  have hunique : ∀ σ : Equiv.Perm (Fin ((n - 1) + n)), σ ≠ σ₀ →
      (∏ r : Fin ((n - 1) + n), M r (σ r)) = 0 := by
    intro σ hne
    by_contra hprod
    have hent : ∀ r : Fin ((n - 1) + n), M r (σ r) ≠ 0 := fun r h0 =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ r) h0)
    have hbot_eq : ∀ k : Fin n, σ (Fin.natAdd (n - 1) k) = σ₀ (Fin.natAdd (n - 1) k) := by
      intro k
      have hk_nz := hent (Fin.natAdd (n - 1) k); rw [hM_bot] at hk_nz
      have hck : (σ (Fin.natAdd (n - 1) k)).1 = k.1 := by
        by_contra hne_k; simp [hne_k] at hk_nz
      ext; simp only [hck, σ₀, fPerm, Equiv.coe_fn_mk, Fin.addCases_right]
    have htop_eq : ∀ i : Fin (n - 1), σ (Fin.castAdd n i) = σ₀ (Fin.castAdd n i) := by
      intro i
      have hi_nz := hent (Fin.castAdd n i); rw [hM_top] at hi_nz
      have hne_i : (σ (Fin.castAdd n i)).1 ≠ i.1 := by
        intro heq_i
        have hk_lt : i.1 < n := by omega
        have hσ_eq : σ (Fin.castAdd n i) = σ (Fin.natAdd (n - 1) ⟨i.1, hk_lt⟩) := by
          rw [hbot_eq ⟨i.1, hk_lt⟩]; ext
          simp only [σ₀, Equiv.coe_fn_mk, fPerm, Fin.addCases_right]; exact heq_i
        have hval := congrArg Fin.val (σ.injective hσ_eq)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
      have hci : (σ (Fin.castAdd n i)).1 = n + i.1 := by
        by_contra hne_ni; simp [hne_i, hne_ni] at hi_nz
      ext; simp only [hci, σ₀, fPerm, Equiv.coe_fn_mk, Fin.addCases_left]
    apply hne; ext r
    refine Fin.addCases (fun i => congrArg Fin.val (htop_eq i))
      (fun k => congrArg Fin.val (hbot_eq k)) r
  rw [hmap_det, hM_det, ← Matrix.det_transpose, Matrix.det_apply']
  have hsum_single :
      (∑ σ : Equiv.Perm (Fin ((n - 1) + n)),
          ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 2) ℤ) * ∏ r, M.transpose (σ r) r) =
        ((Equiv.Perm.sign σ₀ : ℤ) : MvPolynomial (Fin 2) ℤ) * ∏ r, M.transpose (σ₀ r) r := by
    refine Finset.sum_eq_single σ₀ (fun σ _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have hprod_eq : (∏ r : Fin ((n - 1) + n), M.transpose (σ r) r) =
        ∏ r : Fin ((n - 1) + n), M r (σ r) := rfl
    rw [hprod_eq, hunique σ hne, mul_zero]
  rw [hsum_single]
  have hprod0 : (∏ r : Fin ((n - 1) + n), M.transpose (σ₀ r) r) =
      Y0 ^ (n - 1) * (MvPolynomial.C ((n : ℤ) ^ n) * Y1 ^ n) := by
    rw [Fin.prod_univ_add]
    have h1 : (∏ i : Fin (n - 1), M.transpose (σ₀ (Fin.castAdd n i)) (Fin.castAdd n i)) =
        Y0 ^ (n - 1) := by
      have hterm : ∀ i : Fin (n - 1),
          M.transpose (σ₀ (Fin.castAdd n i)) (Fin.castAdd n i) = Y0 := by
        intro i
        change M (Fin.castAdd n i) (σ₀ (Fin.castAdd n i)) = Y0
        rw [hM_top]
        have hval : (σ₀ (Fin.castAdd n i)).1 = n + i.1 := by
          simp [σ₀, fPerm, Equiv.coe_fn_mk]
        have hne_top : n + i.1 ≠ i.1 := by omega
        rw [hval, ite_eq_right hne_top, ite_eq_left rfl]
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h2 :
        (∏ k : Fin n, M.transpose (σ₀ (Fin.natAdd (n - 1) k)) (Fin.natAdd (n - 1) k)) =
          MvPolynomial.C ((n : ℤ) ^ n) * Y1 ^ n := by
      have hterm : ∀ k : Fin n,
          M.transpose (σ₀ (Fin.natAdd (n - 1) k)) (Fin.natAdd (n - 1) k) =
            MvPolynomial.C (n : ℤ) * Y1 := by
        intro k
        change M (Fin.natAdd (n - 1) k) (σ₀ (Fin.natAdd (n - 1) k)) =
          MvPolynomial.C (n : ℤ) * Y1
        rw [hM_bot]
        have hval : (σ₀ (Fin.natAdd (n - 1) k)).1 = k.1 := by
          simp [σ₀, fPerm, Equiv.coe_fn_mk]
        simp [hval]
      rw [Finset.prod_congr rfl fun k _ => hterm k, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_pow, ← map_pow MvPolynomial.C]
    rw [h1, h2]
  rw [hprod0]
  refine ⟨Equiv.Perm.sign σ₀, ?_⟩
  rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 2) ℤ) (Equiv.Perm.sign σ₀ : ℤ)]
  calc
    MvPolynomial.C (Equiv.Perm.sign σ₀ : ℤ) *
        (Y0 ^ (n - 1) * (MvPolynomial.C ((n : ℤ) ^ n) * Y1 ^ n))
        = (MvPolynomial.C (Equiv.Perm.sign σ₀ : ℤ) * MvPolynomial.C ((n : ℤ) ^ n)) *
            Y0 ^ (n - 1) * Y1 ^ n := by ring
    _ = MvPolynomial.C ((Equiv.Perm.sign σ₀ : ℤ) * (n : ℤ) ^ n) * Y0 ^ (n - 1) * Y1 ^ n := by
          rw [map_mul]

/-- Lemma 5.1(2) exact attainment (`SCM-2023-0009.tex`, Section 5.2): for every $n \ge 1$, the
$0$-th principal subdiscriminant `Polynomial.psc (genericPoly n) (genericPoly n).derivative n
(n - 1) 0` (and `multiplicityDiscriminantDet (genericPoly n) [n]`) has exact total degree
$2n - 1 = \mathrm{maxDegHY21}(n)$. -/
theorem lemma5_1_hy21_totalDegree_eq (n : ℕ) (hn : 1 ≤ n) :
    (multiplicityDiscriminantDet (genericPoly n) [n]).totalDegree = maxDegHY21 n ∧
      (Polynomial.psc (genericPoly n) (genericPoly n).derivative n (n - 1) 0).totalDegree =
        maxDegHY21 n := by
  have hle := (lemma5_1_hy22_totalDegree_le n hn (isMultiplicityVector_singleton hn)).2
  obtain ⟨s, hs⟩ := multiplicityDiscriminantDet_singleton_spec_eq n hn
  let spec : Fin (n + 1) → MvPolynomial (Fin 2) ℤ := fun i =>
    if i.1 = n then MvPolynomial.X 1 else if i.1 = 0 then MvPolynomial.X 0 else 0
  let φ : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C spec
  have hspec_deg : ∀ i : Fin (n + 1), (spec i).totalDegree ≤ 1 := by
    intro i; dsimp only [spec]; split_ifs <;> simp
  have hphi_le : (φ (multiplicityDiscriminantDet (genericPoly n) [n])).totalDegree ≤
      (multiplicityDiscriminantDet (genericPoly n) [n]).totalDegree :=
    totalDegree_eval₂Hom_le spec hspec_deg (multiplicityDiscriminantDet (genericPoly n) [n])
  have hmono :
      MvPolynomial.C ((s : ℤ) * (n : ℤ) ^ n) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (n - 1) * (MvPolynomial.X 1) ^ n =
        MvPolynomial.monomial (Finsupp.single 0 (n - 1) + Finsupp.single 1 n)
          ((s : ℤ) * (n : ℤ) ^ n) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
  have hcoeff_ne : ((s : ℤ) * (n : ℤ) ^ n) ≠ 0 :=
    mul_ne_zero (Units.ne_zero s) (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))
  have hdeg_rhs :
      (φ (multiplicityDiscriminantDet (genericPoly n) [n])).totalDegree = 2 * n - 1 := by
    rw [hs, hmono, MvPolynomial.totalDegree_monomial _ hcoeff_ne,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    omega
  have heq : (multiplicityDiscriminantDet (genericPoly n) [n]).totalDegree = maxDegHY21 n := by
    rw [maxDegHY21_def]; omega
  rw [psc_eq_multiplicityDiscriminantDet hn natDegree_genericPoly_le]
  exact ⟨heq, heq⟩

/-- Lemma 5.1(3) (`SCM-2023-0009.tex`, Section 5.2): for every $n \ge 1$ and
$\boldsymbol{\gamma} \in \mathcal{M}(n)$, the exact multiplicity discriminant polynomial
$D(\boldsymbol{\gamma}) = \mathrm{dp}(P_{\boldsymbol{\gamma}}) / X_n
\in \mathbb{Z}[X_0, \dots, X_n]$
exists uniquely, satisfies $\deg D(\boldsymbol{\gamma}) \le n + \gamma_1 - 2 \le 2n - 2$,
specializes to `multiplicityDiscriminant` over every field with $f(n) \ne 0$, and attains
exact total degree $2n - 2 = \mathrm{maxDegHY22}(n)$ at $\boldsymbol{\gamma} = [n]$. -/
theorem lemma5_1_hy22_exact_poly (n : ℕ) (hn : 1 ≤ n) {γ : List ℕ}
    (hγ : IsMultiplicityVector n γ) :
    ∃! Dγ : MvPolynomial (Fin (n + 1)) ℤ,
      multiplicityDiscriminantDet (genericPoly n) γ =
        MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ * Dγ ∧
      Dγ.totalDegree ≤ n + γ.headI - 2 ∧
      Dγ.totalDegree ≤ maxDegHY22 n ∧
      (∀ (K : Type*) [Field K] (f : Fin (n + 1) → K), f ⟨n, Nat.lt_succ_self n⟩ ≠ 0 →
        MvPolynomial.eval₂ (Int.castRingHom K) f Dγ =
          multiplicityDiscriminant (∑ i : Fin (n + 1), monomial i.1 (f i)) γ) ∧
      (γ = [n] → Dγ ≠ 0 ∧ Dγ.totalDegree = maxDegHY22 n) := by
  obtain ⟨Dγ, hDγ⟩ := leadingCoeff_dvd_multiplicityDiscriminantDet n hn hγ
  have hhead_pos : 1 ≤ γ.headI := hγ.headI_pos hn
  have hhead_le : γ.headI ≤ n := hγ.headI_le
  have hdet_le := (lemma5_1_hy22_totalDegree_le n hn hγ).1
  have hDγ_deg1 : Dγ.totalDegree ≤ n + γ.headI - 2 := by
    by_cases h0 : Dγ = 0
    · rw [h0]; simp
    · have hmul := totalDegree_X_mul_eq ⟨n, Nat.lt_succ_self n⟩ h0
      rw [← hDγ] at hmul
      omega
  have hDγ_deg2 : Dγ.totalDegree ≤ maxDegHY22 n := by rw [maxDegHY22_def]; omega
  refine ⟨Dγ, ⟨hDγ, hDγ_deg1, hDγ_deg2, ?_, ?_⟩, ?_⟩
  · intro K _ f hf_ne
    let ψ : MvPolynomial (Fin (n + 1)) ℤ →+* K :=
      MvPolynomial.eval₂Hom (Int.castRingHom K) f
    have hmap_F : (genericPoly n).map ψ = ∑ i : Fin (n + 1), monomial i.1 (f i) := by
      rw [genericPoly_def, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_monomial, MvPolynomial.eval₂Hom_X']
    have hmap_det : ψ (multiplicityDiscriminantDet (genericPoly n) γ) =
        multiplicityDiscriminantDet (∑ i : Fin (n + 1), monomial i.1 (f i)) γ := by
      rw [← hmap_F, multiplicityDiscriminantDet_def, multiplicityDiscriminantDet_def, detPoly_def,
        detPoly_def, RingHom.map_det]
      congr 1
      ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coefMatrix_apply,
        multiplicityDiscriminantPolys_apply, discriminantPolySigma_apply,
        Polynomial.coeff_mul_X_pow']
      split_ifs
      · rw [coeff_iterate_derivative_eq, coeff_iterate_derivative_eq, map_mul, map_natCast,
          Polynomial.coeff_map]
      · simp
    have hcoeff_top :
        (∑ i : Fin (n + 1), monomial i.1 (f i) : K[X]).coeff n =
          f ⟨n, Nat.lt_succ_self n⟩ := by
      rw [coeff_sum_monomial, Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
      · simp
      · intro b _ hb
        have hb' : b.1 ≠ n := fun h => hb (Fin.ext h)
        simp [hb']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hF_deg : (∑ i : Fin (n + 1), monomial i.1 (f i) : K[X]).natDegree = n :=
      le_antisymm (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
          (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.2))
        (Polynomial.le_natDegree_of_ne_zero (hcoeff_top.symm ▸ hf_ne))
    have hF_lc : (∑ i : Fin (n + 1), monomial i.1 (f i) : K[X]).leadingCoeff =
        f ⟨n, Nat.lt_succ_self n⟩ := by
      rw [Polynomial.leadingCoeff, hF_deg, hcoeff_top]
    have hF_ne : (∑ i : Fin (n + 1), monomial i.1 (f i) : K[X]) ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mp (hF_lc ▸ hf_ne)
    have hev : f ⟨n, Nat.lt_succ_self n⟩ * MvPolynomial.eval₂ (Int.castRingHom K) f Dγ =
        f ⟨n, Nat.lt_succ_self n⟩ *
          multiplicityDiscriminant (∑ i : Fin (n + 1), monomial i.1 (f i)) γ := by
      calc
        f ⟨n, Nat.lt_succ_self n⟩ * MvPolynomial.eval₂ (Int.castRingHom K) f Dγ
            = ψ (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ * Dγ) := by
              rw [map_mul, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_X']
        _ = ψ (multiplicityDiscriminantDet (genericPoly n) γ) := by rw [← hDγ]
        _ = multiplicityDiscriminantDet (∑ i : Fin (n + 1), monomial i.1 (f i)) γ := hmap_det
        _ = f ⟨n, Nat.lt_succ_self n⟩ *
              multiplicityDiscriminant (∑ i : Fin (n + 1), monomial i.1 (f i)) γ := by
              rw [← hF_lc, leadingCoeff_mul_multiplicityDiscriminant hF_ne]
    exact mul_left_cancel₀ hf_ne hev
  · rintro rfl
    have heq := (lemma5_1_hy21_totalDegree_eq n hn).1
    have hdet_ne : multiplicityDiscriminantDet (genericPoly n) [n] ≠ 0 := by
      intro h0
      rw [h0, MvPolynomial.totalDegree_zero, maxDegHY21_def] at heq
      omega
    have hD_ne : Dγ ≠ 0 := fun h0 => hdet_ne (by rw [hDγ, h0, mul_zero])
    have hmul := totalDegree_X_mul_eq ⟨n, Nat.lt_succ_self n⟩ hD_ne
    rw [← hDγ, heq, maxDegHY21_def] at hmul
    rw [maxDegHY22_def]
    exact ⟨hD_ne, by omega⟩
  · intro D' ⟨hD', _, _, _, _⟩
    have hXn_ne : (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ : MvPolynomial (Fin (n + 1)) ℤ) ≠ 0 :=
      MvPolynomial.X_ne_zero _
    exact mul_left_cancel₀ hXn_ne (hD'.symm.trans hDγ)

private def boundedPartitionsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _, 0 => []
  | fuel + 1, sum + 1, maxPart + 1 =>
    let withoutMax := boundedPartitionsAux fuel (sum + 1) maxPart
    if maxPart + 1 ≤ sum + 1 then
      let withMax :=
        (boundedPartitionsAux fuel (sum - maxPart) (maxPart + 1)).map
          (fun t => (maxPart + 1) :: t)
      withMax ++ withoutMax
    else
      withoutMax

private theorem mem_boundedPartitionsAux :
    ∀ (fuel sum maxPart : ℕ) {μ : List ℕ},
      sum + maxPart + 1 ≤ fuel →
      IsMultiplicityVector sum μ →
      (∀ x ∈ μ, x ≤ maxPart) →
      μ ∈ boundedPartitionsAux fuel sum maxPart
  | 0, _, _, _, hfuel, _, _ => by omega
  | _ + 1, 0, _, μ, _, hμ, _ => by
    cases μ with
    | nil => simp [boundedPartitionsAux]
    | cons a t =>
      have ha : 0 < a := hμ.pos List.mem_cons_self
      have hsum : (a :: t).sum = 0 := hμ.sum_eq
      simp only [List.sum_cons] at hsum
      omega
  | _ + 1, sum + 1, 0, μ, _, hμ, hle => by
    have hne : μ ≠ [] := hμ.ne_nil (by omega)
    cases μ with
    | nil => exact absurd rfl hne
    | cons a t =>
      have ha_pos : 0 < a := hμ.pos List.mem_cons_self
      have ha_le : a ≤ 0 := hle a List.mem_cons_self
      omega
  | fuel + 1, sum + 1, maxPart + 1, μ, hfuel, hμ, hle => by
    have hne : μ ≠ [] := hμ.ne_nil (by omega)
    cases μ with
    | nil => exact absurd rfl hne
    | cons a t =>
      have ha_le : a ≤ maxPart + 1 := hle a List.mem_cons_self
      by_cases ha_eq : a = maxPart + 1
      · subst ha_eq
        have hsum_cons : (maxPart + 1) + t.sum = sum + 1 := by
          simpa [List.sum_cons] using hμ.sum_eq
        have ha_sum : maxPart + 1 ≤ sum + 1 := by omega
        have ht_pw : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hμ.pairwise).2
        have ht_pos : ∀ x ∈ t, 0 < x := fun x hx => hμ.pos (List.mem_cons_of_mem _ hx)
        have ht_sum : t.sum = sum - maxPart := by omega
        have ht_is : IsMultiplicityVector (sum - maxPart) t := ⟨ht_pw, ht_pos, ht_sum⟩
        have ht_le : ∀ x ∈ t, x ≤ maxPart + 1 := fun x hx => hle x (List.mem_cons_of_mem _ hx)
        have hfuel' : (sum - maxPart) + (maxPart + 1) + 1 ≤ fuel := by omega
        have ih :=
          mem_boundedPartitionsAux fuel (sum - maxPart) (maxPart + 1) hfuel' ht_is ht_le
        dsimp only [boundedPartitionsAux]
        rw [ite_eq_left ha_sum]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ih, rfl⟩)
      · have hle_sub : ∀ x ∈ a :: t, x ≤ maxPart := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · omega
          · have hax : a ≥ x := (List.pairwise_cons.mp hμ.pairwise).1 x hxt
            omega
        have hfuel' : (sum + 1) + maxPart + 1 ≤ fuel := by omega
        have ih := mem_boundedPartitionsAux fuel (sum + 1) maxPart hfuel' hμ hle_sub
        dsimp only [boundedPartitionsAux]
        by_cases ha_sum : maxPart + 1 ≤ sum + 1
        · rw [ite_eq_left ha_sum]
          exact List.mem_append_right _ ih
        · rw [ite_eq_right ha_sum]
          exact ih

private def maxDegYHZNatLe (μ : List ℕ) (d : ℕ) : Bool :=
  if μ.length ≤ 1 then
    decide (2 * μ.sum ≤ d + 1)
  else
    let μ₁ := μ[0]!
    let μ₂ := μ[1]!
    let m : ℕ → ℕ := fun j => μ.countP (fun x => j ≤ x)
    let prodPart : ℕ := ((List.range μ₂).map (fun j => 2 * m (j + 1) - 1)).prod
    if μ₁ = μ₂ then
      decide (prodPart ≤ d)
    else if μ₁ = μ₂ + 1 then
      decide (prodPart * (2 * m μ₂ + 1) ≤ d * (2 * m μ₂ - 1))
    else
      decide (prodPart * (2 * (μ₁ - μ₂) - 1) ≤ d)

private theorem prod_Icc_one_eq_list_prod (m : ℕ → ℕ) :
    ∀ k : ℕ, (∀ j ∈ Finset.Icc 1 k, 1 ≤ m j) →
      ∏ j ∈ Finset.Icc 1 k, (2 * (m j : ℚ) - 1) =
        ((((List.range k).map (fun j => 2 * m (j + 1) - 1)).prod : ℕ) : ℚ)
  | 0, _ => by simp
  | k + 1, hm => by
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have ih := prod_Icc_one_eq_list_prod m k
      (fun j hj => hm j (Finset.Icc_subset_Icc_right (Nat.le_succ k) hj))
    have hpos_m : 1 ≤ 2 * m (k + 1) := by
      have hmk : 1 ≤ m (k + 1) := hm (k + 1) (by simp)
      omega
    have hcast_fac : ((2 * m (k + 1) - 1 : ℕ) : ℚ) = 2 * (m (k + 1) : ℚ) - 1 := by
      rw [Nat.cast_sub hpos_m, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hsplit, Finset.prod_insert hnotmem, ih, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, Nat.cast_mul, hcast_fac,
      mul_comm]

private theorem maxDegYHZ_le_of_maxDegYHZNatLe {n d : ℕ} {μ : List ℕ}
    (hμ : IsMultiplicityVector n μ) (hle : maxDegYHZNatLe μ d = true) :
    maxDegYHZ μ ≤ (d : ℚ) := by
  by_cases hlen : μ.length ≤ 1
  · rw [maxDegYHZ, ite_eq_left hlen]
    simp only [maxDegYHZNatLe, ite_eq_left hlen, decide_eq_true_eq] at hle
    have hq : (2 : ℚ) * (μ.sum : ℚ) ≤ (d : ℚ) + 1 := by exact_mod_cast hle
    linarith
  · rcases μ with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hlen
    · simp at hlen
    · let μ' : List ℕ := a :: b :: t
      have hm : 1 < μ'.length := by simp [μ']
      have hμ2_pos : 1 ≤ μ'[1] := hμ.pos (List.getElem_mem hm)
      have hμ1_ge_μ2 : μ'[1] ≤ μ'[0] := hμ.getElem_le_getElem (by omega) hm
      let m : ℕ → ℕ := fun j => μ'.countP (fun x => j ≤ x)
      have hm_ge2 : ∀ j ∈ Finset.Icc 1 μ'[1], 2 ≤ m j := by
        intro j hj
        have hj2 : j ≤ b := (Finset.mem_Icc.mp hj).2
        have hj1 : j ≤ a := le_trans hj2 hμ1_ge_μ2
        dsimp only [m, μ']
        rw [List.countP_cons, List.countP_cons]
        simp [hj1, hj2]
      have hprod_eq :
          ∏ j ∈ Finset.Icc 1 μ'[1], (2 * (m j : ℚ) - 1) =
            ((((List.range μ'[1]).map (fun j => 2 * m (j + 1) - 1)).prod : ℕ) : ℚ) :=
        prod_Icc_one_eq_list_prod m μ'[1] fun j hj => le_trans (by decide) (hm_ge2 j hj)
      set P_nat : ℕ := ((List.range μ'[1]).map (fun j => 2 * m (j + 1) - 1)).prod
      have hμ0 : μ'[0]! = μ'[0] := rfl
      have hμ1 : μ'[1]! = μ'[1] := rfl
      simp only [maxDegYHZNatLe, hlen, ↓reduceIte] at hle
      change (if μ'[0] = μ'[1] then decide (P_nat ≤ d)
        else if μ'[0] = μ'[1] + 1 then decide (P_nat * (2 * m μ'[1] + 1) ≤ d * (2 * m μ'[1] - 1))
        else decide (P_nat * (2 * (μ'[0] - μ'[1]) - 1) ≤ d)) = true at hle
      rw [maxDegYHZ, ite_eq_right hlen, hμ0, hμ1]
      change (∏ j ∈ Finset.Icc 1 μ'[1], (2 * (m j : ℚ) - 1)) *
          (if μ'[0] = μ'[1] then (1 : ℚ)
            else if μ'[0] = μ'[1] + 1 then (1 : ℚ) + 2 / (2 * (m μ'[1] : ℚ) - 1)
            else 2 * ((μ'[0] : ℚ) - (μ'[1] : ℚ)) - 1) ≤ (d : ℚ)
      rw [hprod_eq]
      split_ifs at hle with heq1 heq2
      · rw [ite_eq_left heq1, mul_one]
        rw [decide_eq_true_eq] at hle
        exact_mod_cast hle
      · rw [ite_eq_right heq1, ite_eq_left heq2]
        rw [decide_eq_true_eq] at hle
        have hm_last : 2 ≤ m μ'[1] := hm_ge2 μ'[1] (Finset.right_mem_Icc.mpr hμ2_pos)
        have hpos_m : 1 ≤ 2 * m μ'[1] := by omega
        have hden_pos : (0 : ℚ) < (2 : ℚ) * (m μ'[1] : ℚ) - 1 := by
          have : (2 : ℚ) ≤ (m μ'[1] : ℚ) := by exact_mod_cast hm_last
          linarith
        have hq : (P_nat : ℚ) * (2 * (m μ'[1] : ℚ) + 1) ≤
            (d : ℚ) * (2 * (m μ'[1] : ℚ) - 1) := by
          have hq' : ((P_nat * (2 * m μ'[1] + 1) : ℕ) : ℚ) ≤
              ((d * (2 * m μ'[1] - 1) : ℕ) : ℚ) := by
            exact_mod_cast hle
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one, Nat.cast_sub hpos_m, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hq'
          exact hq'
        have hrewrite :
            (P_nat : ℚ) * (1 + (2 : ℚ) / (2 * (m μ'[1] : ℚ) - 1)) =
              (P_nat : ℚ) * (2 * (m μ'[1] : ℚ) + 1) / (2 * (m μ'[1] : ℚ) - 1) := by
          norm_num
          have hne : (2 : ℚ) * (m μ'[1] : ℚ) - 1 ≠ 0 := hden_pos.ne'
          field_simp
          ring
        norm_num at hrewrite hq ⊢
        rw [hrewrite, div_le_iff₀ hden_pos]
        exact hq
      · rw [ite_eq_right heq1, ite_eq_right heq2]
        rw [decide_eq_true_eq] at hle
        have hdiff_ge2 : 2 ≤ μ'[0] - μ'[1] := by omega
        have hpos_diff : 1 ≤ 2 * (μ'[0] - μ'[1]) := by omega
        have hq : (P_nat : ℚ) * (2 * ((μ'[0] : ℚ) - (μ'[1] : ℚ)) - 1) ≤ (d : ℚ) := by
          have hq' : ((P_nat * (2 * (μ'[0] - μ'[1]) - 1) : ℕ) : ℚ) ≤ (d : ℚ) := by
            exact_mod_cast hle
          rw [Nat.cast_mul, Nat.cast_sub hpos_diff, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_sub hμ1_ge_μ2, Nat.cast_one] at hq'
          exact hq'
        norm_num at hq ⊢
        exact hq

private theorem maxDegYHZ_le_of_all {n d : ℕ}
    (hall : (boundedPartitionsAux (2 * n + 1) n n).all (fun μ => maxDegYHZNatLe μ d) = true) :
    ∀ μ, IsMultiplicityVector n μ → maxDegYHZ μ ≤ (d : ℚ) := by
  intro μ hμ
  exact maxDegYHZ_le_of_maxDegYHZNatLe hμ
    (List.all_eq_true.mp hall μ
      (mem_boundedPartitionsAux (2 * n + 1) n n (by omega) hμ
        (fun x hx => hμ.sum_eq ▸ List.le_sum_of_mem hx)))

/-- Table 1 and Figure 1 (`SCM-2023-0009.tex`, Section 5.2, `graph.eps.png`):
exact maximal polynomial degrees $(d_{\mathrm{YHZ}}, d_{\mathrm{HY21}}, d_{\mathrm{HY22}})$ for
$n = 3, 4, 5, 6, 7, 8, 9$, including both the extremal values and maximality over all
$\boldsymbol{\mu} \in \mathcal{M}(n)$. -/
theorem table1_degree_comparison :
    ((maxDegYHZ [2, 1], maxDegHY21 3, maxDegHY22 3) = (5, 5, 4) ∧
      IsMultiplicityVector 3 [2, 1] ∧
      ∀ μ, IsMultiplicityVector 3 μ → maxDegYHZ μ ≤ 5) ∧
    ((maxDegYHZ [2, 2], maxDegHY21 4, maxDegHY22 4) = (9, 7, 6) ∧
      IsMultiplicityVector 4 [2, 2] ∧
      ∀ μ, IsMultiplicityVector 4 μ → maxDegYHZ μ ≤ 9) ∧
    ((maxDegYHZ [3, 2], maxDegHY21 5, maxDegHY22 5) = (15, 9, 8) ∧
      IsMultiplicityVector 5 [3, 2] ∧
      ∀ μ, IsMultiplicityVector 5 μ → maxDegYHZ μ ≤ 15) ∧
    ((maxDegYHZ [3, 3], maxDegHY21 6, maxDegHY22 6) = (27, 11, 10) ∧
      IsMultiplicityVector 6 [3, 3] ∧
      ∀ μ, IsMultiplicityVector 6 μ → maxDegYHZ μ ≤ 27) ∧
    ((maxDegYHZ [4, 3], maxDegHY21 7, maxDegHY22 7) = (45, 13, 12) ∧
      IsMultiplicityVector 7 [4, 3] ∧
      ∀ μ, IsMultiplicityVector 7 μ → maxDegYHZ μ ≤ 45) ∧
    ((maxDegYHZ [4, 4], maxDegHY21 8, maxDegHY22 8) = (81, 15, 14) ∧
      IsMultiplicityVector 8 [4, 4] ∧
      ∀ μ, IsMultiplicityVector 8 μ → maxDegYHZ μ ≤ 81) ∧
    ((maxDegYHZ [5, 4], maxDegHY21 9, maxDegHY22 9) = (135, 17, 16) ∧
      IsMultiplicityVector 9 [5, 4] ∧
      ∀ μ, IsMultiplicityVector 9 μ → maxDegYHZ μ ≤ 135) := by
  refine ⟨⟨?_, (maxDegYHZ_pair_odd (k := 1) (by decide)).1, maxDegYHZ_le_of_all (by decide)⟩,
    ⟨?_, (maxDegYHZ_pair_even (k := 2) (by decide)).1, maxDegYHZ_le_of_all (by decide)⟩,
    ⟨?_, (maxDegYHZ_pair_odd (k := 2) (by decide)).1, maxDegYHZ_le_of_all (by decide)⟩,
    ⟨?_, (maxDegYHZ_pair_even (k := 3) (by decide)).1, maxDegYHZ_le_of_all (by decide)⟩,
    ⟨?_, (maxDegYHZ_pair_odd (k := 3) (by decide)).1, maxDegYHZ_le_of_all (by decide)⟩,
    ⟨?_, (maxDegYHZ_pair_even (k := 4) (by decide)).1, maxDegYHZ_le_of_all (by decide)⟩,
    ⟨?_, (maxDegYHZ_pair_odd (k := 4) (by decide)).1, maxDegYHZ_le_of_all (by decide)⟩⟩ <;>
    norm_num [maxDegYHZ, maxDegHY21, maxDegHY22, Finset.prod_Icc_succ_top]

end DegreeComparison

end Papers.arxiv_2301_00315
