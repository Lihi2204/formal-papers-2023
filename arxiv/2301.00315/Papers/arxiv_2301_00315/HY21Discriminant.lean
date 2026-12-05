module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Parametric
   "Non-nested" Discriminants for Multiplicities of Univariate Polynomials", arXiv:2301.00315
   (v1), https://arxiv.org/abs/2301.00315, DOI: https://doi.org/10.1007/s11425-023-2143-3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Data.List.Permutation
public import Papers.arxiv_2301_00315.Comparison

/-!
# General HY21 Multiplicity Discriminant, Remark 5.2, and Principal Subresultants (Section 5.2)

This module formalizes the generic degree-$n$ polynomial, the general HY21 multiplicity
discriminant, leading-coefficient divisibility (`Remark 5.2`), and the principal subresultant
degree bounds from Subsection 5.2 of Hong and Yang, *Parametric "Non-nested" Discriminants for
Multiplicities of Univariate Polynomials* (`arXiv:2301.00315v1`, `SCM-2023-0009.tex`).

## Main declarations

- `Papers.«arxiv-2301.00315».genericPoly`: generic degree-$n$ polynomial
  $\sum_{i=0}^n X_i x^i \in (\mathbb{Z}[X_0, \dots, X_n])[x]$.
- `Papers.«arxiv-2301.00315».hy21ExpSeq`, `Papers.«arxiv-2301.00315».hy21PermSet`,
  `Papers.«arxiv-2301.00315».hy21MultiplicityPolys`,
  `Papers.«arxiv-2301.00315».hy21MultiplicityDisc`: the general HY21 multiplicity discriminant
  $\sum_{\sigma \in S_p} \mathrm{dp}[\dots]$ and its agreement `hy21MultiplicityDisc_five_2_2_1`
  with `hy21PolyQ4` at $n = 5, \boldsymbol{\mu} = (2, 2, 1)$.
- `Papers.«arxiv-2301.00315».remark5_2_hy21_Q4_dvd_leadingCoeff` and
  `Papers.«arxiv-2301.00315».remark5_2_hy21_dvd_leadingCoeff`: divisibility by $X_n$ and degree
  reduction to at most $2n - \mu_m - 1 \le 2n - 2$.
- `Papers.«arxiv-2301.00315».psc_eq_multiplicityDiscriminantDet` and
  `Papers.«arxiv-2301.00315».subresultant_psc_totalDegree_le`: identification of $\mathrm{psc}_0$
  with $\mathrm{dp}(P_{[n]})$ and upper bounds $\deg \mathrm{psc}_j(F, F') \le 2n - 2j - 1$.

## Source correspondence

Source file: `SCM-2023-0009.tex`

- Lemma 5.1(2) (`lem:compare`, lines 2095–2164): `hy21ExpSeq`, `hy21PermSet`,
  `hy21MultiplicityPolys`, `hy21MultiplicityDisc`, `hy21MultiplicityDisc_five_2_2_1`,
  `psc_eq_multiplicityDiscriminantDet`, `subresultant_psc_totalDegree_le`.
- Remark 5.2 (lines 2193–2197): `remark5_2_hy21_Q4_dvd_leadingCoeff`,
  `remark5_2_hy21_dvd_leadingCoeff`.
-/

public section

namespace Papers.arxiv_2301_00315

open Polynomial

/-! ### Generic Degree-$n$ Polynomial and Multivariate Degree Helpers -/

section GenericPolyAPI

private lemma coeff_sum_monomial {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (c : ι → R) (k : ℕ) :
    (∑ i ∈ s, monomial (f i) (c i)).coeff k = ∑ i ∈ s, if f i = k then c i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, coeff_monomial,
      Finsupp.single_apply, ih]

/-- Generic degree-$n$ polynomial
$F = \sum_{i=0}^n X_i x^i \in (\mathbb{Z}[X_0, \dots, X_n])[x]$. -/
@[expose] noncomputable def genericPoly (n : ℕ) : (MvPolynomial (Fin (n + 1)) ℤ)[X] :=
  ∑ i : Fin (n + 1), monomial i.1 (MvPolynomial.X i)

theorem genericPoly_def (n : ℕ) :
    genericPoly n = ∑ i : Fin (n + 1), monomial i.1 (MvPolynomial.X i) := rfl

/-- Coefficient formula for `genericPoly n`: the $k$-th coefficient is $X_k$ for $k \le n$ and
$0$ for $k > n$. -/
theorem genericPoly_coeff {n : ℕ} (k : ℕ) :
    (genericPoly n).coeff k = if h : k < n + 1 then MvPolynomial.X ⟨k, h⟩ else 0 := by
  dsimp only [genericPoly]
  rw [coeff_sum_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb; have hb' : b.1 ≠ k := fun h => hb (Fin.ext h); simp [hb']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hb : b.1 ≠ k := by omega
    simp [hb]

/-- Every coefficient of `genericPoly n` at index $k \ge n$ is divisible by $X_n$. -/
theorem genericPoly_coeff_of_ge {n k : ℕ} (hk : n ≤ k) :
    MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ ∣ (genericPoly n).coeff k := by
  rw [genericPoly_coeff]
  split_ifs with hlt
  · have hkn : k = n := by omega
    subst hkn
    exact dvd_refl _
  · exact dvd_zero _

/-- Degree upper bound `(genericPoly n).natDegree ≤ n`. -/
theorem natDegree_genericPoly_le {n : ℕ} : (genericPoly n).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.2)

/-- Each coefficient of `genericPoly n` has multivariate total degree at most $1$. -/
theorem totalDegree_genericPoly_coeff_le {n k : ℕ} :
    ((genericPoly n).coeff k).totalDegree ≤ 1 := by
  rw [genericPoly_coeff]
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp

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

end GenericPolyAPI

/-! ### Remark 5.2 and General HY21 Multiplicity Discriminant -/

section HY21Analysis

/-- The expanded exponent sequence $p = (\mu_1^{\times \mu_1}, \dots, \mu_m^{\times \mu_m})$
appearing in the proof of Lemma 5.1(2) (`SCM-2023-0009.tex`, line 2159). -/
@[expose] def hy21ExpSeq (μ : List ℕ) : List ℕ :=
  μ.flatMap (fun x => List.replicate x x)

theorem hy21ExpSeq_def (μ : List ℕ) :
    hy21ExpSeq μ = μ.flatMap (fun x => List.replicate x x) := rfl

theorem length_hy21ExpSeq (μ : List ℕ) :
    (hy21ExpSeq μ).length = μ.sum := by
  induction μ with
  | nil => rfl
  | cons a μ ih =>
    rw [hy21ExpSeq_def, List.flatMap_cons, List.length_append, List.length_replicate,
      ← hy21ExpSeq_def, ih, List.sum_cons]

theorem mem_hy21ExpSeq_iff {μ : List ℕ} {x : ℕ} :
    x ∈ hy21ExpSeq μ ↔ x ∈ μ ∧ 0 < x := by
  simp only [hy21ExpSeq, List.mem_flatMap, List.mem_replicate]
  constructor
  · rintro ⟨y, hy, hne, rfl⟩
    exact ⟨hy, Nat.pos_of_ne_zero hne⟩
  · rintro ⟨hx, hpos⟩
    exact ⟨x, hx, hpos.ne', rfl⟩

/-- The finite set $S_p$ of distinct permutations of $p = \mathrm{hy21ExpSeq}(\boldsymbol{\mu})$. -/
@[expose] def hy21PermSet (μ : List ℕ) : Finset (List ℕ) :=
  (hy21ExpSeq μ).permutations.toFinset

theorem hy21PermSet_def (μ : List ℕ) :
    hy21PermSet μ = (hy21ExpSeq μ).permutations.toFinset := rfl

theorem mem_hy21PermSet_iff {μ σ : List ℕ} :
    σ ∈ hy21PermSet μ ↔ σ.Perm (hy21ExpSeq μ) := by
  simp [hy21PermSet, List.mem_permutations]

private lemma getLastD_cons_ne_nil {α : Type*} (a : α) :
    ∀ {l : List α}, l ≠ [] → ∀ d : α, (a :: l).getLastD d = l.getLastD d
  | [], h, _ => absurd rfl h
  | [_], _, _ => rfl
  | b :: c :: t, _, d => by
    change (b :: c :: t).getLastD a = (b :: c :: t).getLastD d
    exact (getLastD_cons_ne_nil b (List.cons_ne_nil c t) a).trans
      (getLastD_cons_ne_nil b (List.cons_ne_nil c t) d).symm

private theorem getLastD_le_of_mem_of_pairwise :
    ∀ {μ : List ℕ} {x : ℕ}, μ.Pairwise (· ≥ ·) → x ∈ μ → μ.getLastD 0 ≤ x
  | [], _, _, hx => by simp at hx
  | [a], x, _, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    simp
  | a :: b :: t, x, hpw, hx => by
    rw [getLastD_cons_ne_nil a (List.cons_ne_nil b t) 0]
    have hpw_tail : (b :: t).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpw).2
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hb : (b :: t).getLastD 0 ≤ b :=
        getLastD_le_of_mem_of_pairwise hpw_tail List.mem_cons_self
      have hab : x ≥ b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      omega
    · exact getLastD_le_of_mem_of_pairwise hpw_tail hmem

private theorem getLastD_mem_of_ne_nil :
    ∀ {μ : List ℕ}, μ ≠ [] → μ.getLastD 0 ∈ μ
  | [], hne => absurd rfl hne
  | [a], _ => by simp
  | a :: b :: t, _ => by
    rw [getLastD_cons_ne_nil a (List.cons_ne_nil b t) 0]
    exact List.mem_cons_of_mem a (getLastD_mem_of_ne_nil (List.cons_ne_nil b t))

/-- For $n > 0$ and $\boldsymbol{\mu} \in \mathcal{M}(n)$, the trailing entry $\mu_m$
satisfies $1 \le \mu_m \le n$. -/
theorem getLastD_pos_and_le_of_isMultiplicityVector {n : ℕ} (hn : 0 < n) {μ : List ℕ}
    (hμ : IsMultiplicityVector n μ) :
    1 ≤ μ.getLastD 0 ∧ μ.getLastD 0 ≤ n := by
  have hmem := getLastD_mem_of_ne_nil (hμ.ne_nil hn)
  have hpos : 0 < μ.getLastD 0 := hμ.pos hmem
  have hle : μ.getLastD 0 ≤ μ.sum := List.le_sum_of_mem hmem
  rw [hμ.sum_eq] at hle
  exact ⟨hpos, hle⟩

/-- Every permutation $\sigma \in S_p$ of `hy21ExpSeq μ` has length $n$ and entries bounded below
by $\mu_m$. -/
theorem hy21_perm_spec {n : ℕ} {μ σ : List ℕ}
    (hμ : IsMultiplicityVector n μ) (hσ : σ ∈ hy21PermSet μ) :
    σ.length = n ∧ ∀ k : Fin n, μ.getLastD 0 ≤ σ.getD k.1 0 := by
  have hp : σ.Perm (hy21ExpSeq μ) := mem_hy21PermSet_iff.mp hσ
  have hlen : σ.length = n := by
    rw [hp.length_eq, length_hy21ExpSeq, hμ.sum_eq]
  refine ⟨hlen, fun k => ?_⟩
  have hk : k.1 < σ.length := by omega
  have hget : σ.getD k.1 0 = σ[k.1]'hk := List.getD_eq_getElem _ _ hk
  rw [hget]
  have hmem : σ[k.1]'hk ∈ hy21ExpSeq μ := hp.mem_iff.mp (List.getElem_mem hk)
  exact getLastD_le_of_mem_of_pairwise hμ.pairwise (mem_hy21ExpSeq_iff.mp hmem).1

/-- For a permutation $\sigma \in S_p$, the $(2n - \mu_m)$-element polynomial vector
$[x^{n - \mu_m - 1} F, \dots, x^0 F, x^{n-1} F^{(\sigma_1)}/\sigma_1!, \dots,
x^0 F^{(\sigma_n)}/\sigma_n!]^T$
appearing in HY21's multiplicity discriminant (`SCM-2023-0009.tex`, line 2147). -/
noncomputable def hy21MultiplicityPolys {R : Type*} [CommRing R] (F : R[X]) (n : ℕ)
    (μ σ : List ℕ) : Fin ((n - μ.getLastD 0) + n) → R[X] :=
  Fin.append
    (fun i : Fin (n - μ.getLastD 0) => F * X ^ (i.rev : ℕ))
    (fun k : Fin n => Polynomial.hasseDeriv (σ.getD k.1 0) F * X ^ (k.rev : ℕ))

/-- General HY21 multiplicity discriminant (`SCM-2023-0009.tex`, line 2147):
$\sum_{\sigma \in S_p} \mathrm{dp}[\dots]$. -/
noncomputable def hy21MultiplicityDisc {R : Type*} [CommRing R] (F : R[X]) (n : ℕ)
    (μ : List ℕ) : R :=
  ∑ σ ∈ hy21PermSet μ, detPoly (hy21MultiplicityPolys F n μ σ)

private def hy21Q4PermList (pos : Fin 5) : List ℕ :=
  List.ofFn (fun k : Fin 5 => if k.1 = 4 - pos.1 then 1 else 2)

private lemma hy21PermSet_five_221_eq :
    hy21PermSet [2, 2, 1] = Finset.univ.image hy21Q4PermList := by
  ext σ
  simp only [mem_hy21PermSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
  have hexp : hy21ExpSeq [2, 2, 1] = [2, 2, 2, 2, 1] := rfl
  rw [hexp]
  constructor
  · intro hp
    have hlen : σ.length = 5 := hp.length_eq
    have h1 : σ.count 1 = 1 := hp.count_eq 1
    have hmem : 1 ∈ σ := hp.mem_iff.mpr (by decide)
    obtain ⟨i, hi, hσi⟩ := List.getElem_of_mem hmem
    let pos : Fin 5 := ⟨4 - i, by omega⟩
    refine ⟨pos, List.ext_getElem (by simp [hy21Q4PermList, hlen]) fun j hj1 hj2 => ?_⟩
    simp only [hy21Q4PermList, List.getElem_ofFn]
    have hi_eq : 4 - pos.1 = i := by simp only [pos]; omega
    by_cases hji : j = i
    · subst hji; simp [hi_eq, hσi]
    · have hcard :
          ((Finset.univ : Finset (Fin σ.length)).filter
            (fun u => decide (σ[u.1] = 1))).card = 1 := by
        have hcp := countP_eq_card_filter_fin σ (fun x => decide (x = 1))
        have hfun : (fun x : ℕ => decide (x = 1)) = (fun x : ℕ => x == 1) := by
          funext x; by_cases hx : x = 1 <;> simp [hx]
        have hcnt : σ.countP (fun x => decide (x = 1)) = 1 := by
          rw [hfun]
          simpa [List.count] using h1
        rw [hcnt] at hcp
        exact hcp.symm
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have hai : (⟨i, hi⟩ : Fin σ.length) = a := by
        have : (⟨i, hi⟩ : Fin σ.length) ∈
            (Finset.univ : Finset (Fin σ.length)).filter (fun u => decide (σ[u.1] = 1)) := by
          simp [hσi]
        rw [ha, Finset.mem_singleton] at this
        exact this
      have hne1 : σ[j] ≠ 1 := by
        intro hj1'
        have haj : (⟨j, hj2⟩ : Fin σ.length) ∈
            (Finset.univ : Finset (Fin σ.length)).filter (fun u => decide (σ[u.1] = 1)) := by
          simp [hj1']
        rw [ha, Finset.mem_singleton, ← hai] at haj
        exact hji (Fin.mk.inj haj)
      have hmem_j : σ[j] ∈ [2, 2, 2, 2, 1] := hp.mem_iff.mp (List.getElem_mem hj2)
      have hj2' : σ[j] = 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_j
        omega
      have hj_ne : j ≠ 4 - pos.1 := by omega
      simp [hj_ne, hj2']
  · rintro ⟨pos, rfl⟩
    fin_cases pos <;> decide

/-- Connection between the general HY21 formula and Section 5.1's `hy21PolyQ4`:
for any degree-$\le 5$ polynomial $F$, `hy21MultiplicityDisc F 5 [2, 2, 1] = hy21PolyQ4 F`. -/
theorem hy21MultiplicityDisc_five_2_2_1 {R : Type*} [CommRing R] {F : R[X]}
    (hF : F.natDegree ≤ 5) :
    hy21MultiplicityDisc F 5 [2, 2, 1] = hy21PolyQ4 F := by
  have hinj : Function.Injective hy21Q4PermList := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
  rw [hy21MultiplicityDisc, hy21PermSet_five_221_eq, Finset.sum_image (fun a _ b _ h => hinj h),
    hy21PolyQ4_def]
  refine Finset.sum_congr rfl fun pos _ => ?_
  have hdim9 : (5 - ([2, 2, 1] : List ℕ).getLastD 0 + 5) = 9 := rfl
  rw [detPoly_def, ← Matrix.det_reindex_self (finCongr hdim9)]
  congr 1
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, coefMatrix_apply]
  have hj_val : ((finCongr hdim9).symm j : ℕ) = j.1 := rfl
  have hj_rev : (((finCongr hdim9).symm j).rev : ℕ) = 8 - j.1 := by
    rw [Fin.val_rev, hj_val, hdim9]
    omega
  rw [hj_rev]
  by_cases hi4 : i.1 < 4
  · have h4 : 5 - ([2, 2, 1] : List ℕ).getLastD 0 = 4 := rfl
    let idx0 : Fin (5 - ([2, 2, 1] : List ℕ).getLastD 0) := ⟨i.1, h4.symm ▸ hi4⟩
    have hcast_i : (finCongr hdim9).symm i = Fin.castAdd 5 idx0 := by
      ext; rfl
    rw [hcast_i, hy21MultiplicityPolys, Fin.append_left, Polynomial.coeff_mul_X_pow']
    have hirev : (idx0.rev : ℕ) = 3 - i.1 := by
      rw [Fin.val_rev]
      change (5 - ([2, 2, 1] : List ℕ).getLastD 0) - (i.1 + 1) = 3 - i.1
      rw [h4]; omega
    rw [hirev, hy21MatrixQ4Term_apply, ite_eq_left hi4]
    by_cases hj_lo : j.1 < i.1
    · rw [ite_eq_left (by omega), ite_eq_left hj_lo]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · by_cases hj_hi : j.1 ≤ i.1 + 5
      · rw [ite_eq_left (by omega), ite_eq_right hj_lo, ite_eq_left hj_hi]
        congr 1; omega
      · rw [ite_eq_right (by omega), ite_eq_right hj_lo, ite_eq_right hj_hi]
  · let idx1 : Fin 5 := ⟨i.1 - 4, by omega⟩
    have hcast_i : (finCongr hdim9).symm i =
        Fin.natAdd (5 - ([2, 2, 1] : List ℕ).getLastD 0) idx1 := by
      ext; simp [idx1]; omega
    rw [hcast_i, hy21MultiplicityPolys, Fin.append_right, Polynomial.coeff_mul_X_pow']
    have hkrev : (idx1.rev : ℕ) = 4 - (i.1 - 4) := by
      rw [Fin.val_rev]; change 5 - ((i.1 - 4) + 1) = 4 - (i.1 - 4); omega
    have hgetD : (hy21Q4PermList pos).getD (i.1 - 4) 0 =
        if i.1 - 4 = 4 - pos.1 then 1 else 2 := by
      have hlen : (hy21Q4PermList pos).length = 5 := by simp [hy21Q4PermList]
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [hy21Q4PermList, List.getElem_ofFn]
    rw [hkrev, hgetD, hy21MatrixQ4Term_apply, ite_eq_right hi4]
    dsimp only
    by_cases hpos : i.1 - 4 = 4 - pos.1
    · rw [ite_eq_left hpos, ite_eq_left hpos, Polynomial.hasseDeriv_one']
      by_cases hj_lo : j.1 < i.1 - 4
      · have hlt : F.natDegree < 8 - j.1 - (4 - (i.1 - 4)) + 1 := by omega
        rw [ite_eq_left (by omega), ite_eq_left hj_lo, Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
      · by_cases hj_hi : j.1 ≤ i.1 - 4 + 4
        · rw [ite_eq_left (by omega), ite_eq_right hj_lo, ite_eq_left hj_hi]
          have hidx : 8 - j.1 - (4 - (i.1 - 4)) + 1 = 5 - (j.1 - (i.1 - 4)) := by omega
          have hnat : 8 - j.1 - (4 - (i.1 - 4)) = 4 - (j.1 - (i.1 - 4)) := by omega
          have h4 : j.1 - (i.1 - 4) ≤ 4 := by omega
          have hki : i.1 - 4 ≤ j.1 := by omega
          rw [Polynomial.coeff_derivative, hidx, hnat, Nat.cast_sub h4, Nat.cast_sub hki]
          push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_right hj_lo, ite_eq_right hj_hi]
    · rw [ite_eq_right hpos, ite_eq_right hpos]
      by_cases hj_lo : j.1 < i.1 - 4 + 1
      · have hlt : F.natDegree < 8 - j.1 - (4 - (i.1 - 4)) + 2 := by omega
        rw [ite_eq_left (by omega), ite_eq_left hj_lo]
        simp [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      · by_cases hj_hi : j.1 ≤ i.1 - 4 + 4
        · rw [ite_eq_left (by omega), ite_eq_right hj_lo, ite_eq_left hj_hi]
          have hidx : 8 - j.1 - (4 - (i.1 - 4)) + 2 = 5 - (j.1 - (i.1 - 4 + 1)) := by omega
          simp [Polynomial.hasseDeriv_coeff, hidx]
        · rw [ite_eq_right (by omega), ite_eq_right hj_lo, ite_eq_right hj_hi]

/-- Remark 5.2 (explicit quintic verification, `SCM-2023-0009.tex`, Section 5.2):
for the generic quintic $F = \sum_{i=0}^5 X_i x^i \in (\mathbb{Z}[X_0, \dots, X_5])[x]$,
$X_5$ divides HY21's $Q_4$. -/
theorem remark5_2_hy21_Q4_dvd_leadingCoeff :
    MvPolynomial.X (5 : Fin 6) ∣ hy21PolyQ4 (genericPoly 5) := by
  rw [hy21PolyQ4_def]
  refine Finset.dvd_sum fun pos _ => ?_
  have hcoeff5 : (genericPoly 5).coeff 5 = MvPolynomial.X (5 : Fin 6) := by
    rw [genericPoly_coeff]
    simp
  refine dvd_det_of_col_zero_dvd (by decide) (hy21MatrixQ4Term (genericPoly 5) pos) _ fun i => ?_
  fin_cases i <;> fin_cases pos <;> simp [hy21MatrixQ4Term_apply, hcoeff5]

/-- Remark 5.2 and Lemma 5.1(2) for HY21 multiplicity discriminants (general $n \ge 1$):
for the generic degree-$n$ polynomial
$F = \sum_{i=0}^n X_i x^i \in (\mathbb{Z}[X_0, \dots, X_n])[x]$
and any $\boldsymbol{\mu} \in \mathcal{M}(n)$, $X_n$ divides `hy21MultiplicityDisc F n μ`,
`hy21MultiplicityDisc F n μ` has total degree at most $2n - \mu_m \le 2n - 1$, and after dividing
out $X_n$ the quotient has total degree at most $2n - \mu_m - 1 \le 2n - 2$. -/
theorem remark5_2_hy21_dvd_leadingCoeff (n : ℕ) (hn : 1 ≤ n) {μ : List ℕ}
    (hμ : IsMultiplicityVector n μ) :
    let F := genericPoly n
    let Xn : MvPolynomial (Fin (n + 1)) ℤ := MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩
    Xn ∣ hy21MultiplicityDisc F n μ ∧
      (hy21MultiplicityDisc F n μ).totalDegree ≤ 2 * n - μ.getLastD 0 ∧
      (hy21MultiplicityDisc F n μ).totalDegree ≤ 2 * n - 1 ∧
      ∃ Q : MvPolynomial (Fin (n + 1)) ℤ,
        hy21MultiplicityDisc F n μ = Xn * Q ∧
          Q.totalDegree ≤ 2 * n - μ.getLastD 0 - 1 ∧ Q.totalDegree ≤ 2 * n - 2 := by
  intro F Xn
  dsimp only [F, Xn]
  obtain ⟨hlast_pos, hlast_le⟩ := getLastD_pos_and_le_of_isMultiplicityVector hn hμ
  have hN_pos : 0 < (n - μ.getLastD 0) + n := by omega
  have hdvd : ∀ σ ∈ hy21PermSet μ,
      MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ ∣
        detPoly (hy21MultiplicityPolys (genericPoly n) n μ σ) := by
    intro σ hσ
    obtain ⟨_, hσ_ge⟩ := hy21_perm_spec hμ hσ
    refine dvd_det_of_col_zero_dvd hN_pos _ _ fun r => ?_
    rw [coefMatrix_apply]
    have hrev : ((⟨0, hN_pos⟩ : Fin ((n - μ.getLastD 0) + n)).rev : ℕ) =
        (n - μ.getLastD 0) + n - 1 := by
      simp [Fin.val_rev]
    rw [hrev]
    refine Fin.addCases (fun i => ?_) (fun k => ?_) r
    · rw [hy21MultiplicityPolys, Fin.append_left, Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · have hik : (i.rev : ℕ) < n - μ.getLastD 0 := i.rev.2
        exact genericPoly_coeff_of_ge (by omega)
      · exact dvd_zero _
    · rw [hy21MultiplicityPolys, Fin.append_right, Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · rw [Polynomial.hasseDeriv_coeff]
        have hk_rev : (k.rev : ℕ) < n := k.rev.2
        have hsk := hσ_ge k
        exact dvd_mul_of_dvd_right (genericPoly_coeff_of_ge (by omega)) _
      · exact dvd_zero _
  have hdvd_sum : MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ ∣
      hy21MultiplicityDisc (genericPoly n) n μ :=
    Finset.dvd_sum hdvd
  have hdeg_term : ∀ σ ∈ hy21PermSet μ,
      (detPoly (hy21MultiplicityPolys (genericPoly n) n μ σ)).totalDegree ≤
        (n - μ.getLastD 0) + n := by
    intro σ _
    refine totalDegree_det_le_of_entry_le_one _ fun r c => ?_
    rw [coefMatrix_apply]
    refine Fin.addCases (fun i => ?_) (fun k => ?_) r
    · rw [hy21MultiplicityPolys, Fin.append_left, Polynomial.coeff_mul_X_pow']
      split_ifs
      · exact totalDegree_genericPoly_coeff_le
      · simp
    · rw [hy21MultiplicityPolys, Fin.append_right, Polynomial.coeff_mul_X_pow']
      split_ifs
      · rw [Polynomial.hasseDeriv_coeff, ← nsmul_eq_mul]
        exact le_trans (MvPolynomial.totalDegree_smul_le _ _) totalDegree_genericPoly_coeff_le
      · simp
  have hdeg_sum : (hy21MultiplicityDisc (genericPoly n) n μ).totalDegree ≤ 2 * n - μ.getLastD 0 :=
    le_trans (MvPolynomial.totalDegree_finsetSum_le hdeg_term) (by omega)
  obtain ⟨Q, hQ⟩ := hdvd_sum
  have hQ_deg : Q.totalDegree ≤ 2 * n - μ.getLastD 0 - 1 := by
    by_cases hQ0 : Q = 0
    · rw [hQ0]; simp
    · have hmul_deg := totalDegree_X_mul_eq ⟨n, Nat.lt_succ_self n⟩ hQ0
      rw [← hQ] at hmul_deg
      omega
  exact ⟨⟨Q, hQ⟩, hdeg_sum, by omega, Q, hQ, hQ_deg, by omega⟩

/-- General identification between the $0$-th principal subresultant coefficient of $F$ and $F'$
and the determinant polynomial of `multiplicityDiscriminantPolys F [n]` for all $n \ge 1$ and
$\deg F \le n$. -/
theorem psc_eq_multiplicityDiscriminantDet {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {F : R[X]} (hF : F.natDegree ≤ n) :
    Polynomial.psc F F.derivative n (n - 1) 0 = multiplicityDiscriminantDet F [n] := by
  have hdim : (∑ i : Fin ([n].length + 1), blockRowCounts [n] i) = (n - 1) + n := by
    simp [Fin.sum_univ_succ, blockRowCounts_zero, blockRowCounts_succ]
  have hsub : (n - 0) + (n - 1 - 0) = (n - 1) + n := by omega
  let eSub : Fin ((n - 0) + (n - 1 - 0)) ≃ Fin ((n - 1) + n) :=
    Fin.revPerm.trans (finCongr hsub)
  rw [Polynomial.psc_def, multiplicityDiscriminantDet_def, detPoly_def,
    ← Matrix.det_reindex_self eSub (Polynomial.subresultantMatrix F F.derivative n (n - 1) 0),
    ← Matrix.det_reindex_self (finCongr hdim) (coefMatrix (multiplicityDiscriminantPolys F [n])),
    ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply, coefMatrix_apply]
  have hi_val : ((finCongr hdim).symm i : ℕ) = i.1 := rfl
  have hj_val : ((finCongr hdim).symm j : ℕ) = j.1 := rfl
  have hj_rev : (((finCongr hdim).symm j).rev : ℕ) = (n - 1 + n - 1) - j.1 := by
    rw [Fin.val_rev, hj_val, hdim]; omega
  have heSub_val : ∀ x : Fin ((n - 1) + n), (eSub.symm x : ℕ) = (n - 1 + n - 1) - x.1 := by
    intro x
    change (((finCongr hsub).symm x).rev : ℕ) = _
    rw [Fin.val_rev]
    have hx : ((finCongr hsub).symm x : ℕ) = x.1 := rfl
    rw [hx]; omega
  rw [hj_rev]
  by_cases hi : i.1 < n - 1
  · have hblk0 : blockRowCounts [n] 0 = n - 1 := rfl
    let idx0 : Fin (blockRowCounts [n] 0) := ⟨i.1, hblk0.symm ▸ hi⟩
    have hi_blk : (finCongr hdim).symm i = blockFinEquiv (blockRowCounts [n]) ⟨0, idx0⟩ := by
      ext; rw [val_blockFinEquiv]; simp [idx0]
    rw [hi_blk, multiplicityDiscriminantPolys_blockFinEquiv, discriminantPolySigma_apply]
    have hirev : (idx0.rev : ℕ) = (n - 2) - i.1 := by
      rw [Fin.val_rev]
      change blockRowCounts [n] 0 - (i.1 + 1) = (n - 2) - i.1
      rw [hblk0]; omega
    have hi_nat : eSub.symm i = Fin.natAdd (n - 0) ⟨(n - 2) - i.1, by omega⟩ := by
      ext; rw [heSub_val, Fin.val_natAdd]; dsimp; omega
    rw [hi_nat, Polynomial.subresultantMatrix_natAdd, hirev, heSub_val]
    have hval0 : ((0 : Fin ([n].length + 1)) : ℕ) = 0 := rfl
    rw [hval0, Function.iterate_zero_apply, Polynomial.coeff_mul_X_pow']
    simp only [Nat.add_zero]
    by_cases hlow : (n - 2) - i.1 ≤ (n - 1 + n - 1) - j.1
    · rw [ite_eq_left hlow]
      by_cases hupp : (n - 1 + n - 1) - j.1 ≤ (n - 2) - i.1 + n
      · rw [ite_eq_left ⟨hlow, hupp⟩]
      · rw [ite_eq_right (fun h => hupp h.2)]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rw [ite_eq_right hlow, ite_eq_right (fun h => hlow h.1)]
  · have hk_lt : i.1 - (n - 1) < n := by omega
    have hblk1 : blockRowCounts [n] 1 = n := rfl
    let idx1 : Fin (blockRowCounts [n] 1) := ⟨i.1 - (n - 1), hblk1.symm ▸ hk_lt⟩
    have hi_blk : (finCongr hdim).symm i = blockFinEquiv (blockRowCounts [n]) ⟨1, idx1⟩ := by
      ext; rw [val_blockFinEquiv]
      have hset : Finset.Iio (1 : Fin ([n].length + 1)) = {0} := by
        ext x
        simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]
        change x.1 < 1 ↔ x.1 = 0
        omega
      rw [hset, Finset.sum_singleton, blockRowCounts_zero, hi_val]
      change _ = _ + (i.1 - (n - 1))
      dsimp [List.headI]
      omega
    rw [hi_blk, multiplicityDiscriminantPolys_blockFinEquiv, discriminantPolySigma_apply]
    have hkrev : (idx1.rev : ℕ) = (n - 1) - (i.1 - (n - 1)) := by
      rw [Fin.val_rev]
      change blockRowCounts [n] 1 - (i.1 - (n - 1) + 1) = (n - 1) - (i.1 - (n - 1))
      rw [hblk1]; omega
    have hi_cast : eSub.symm i =
        Fin.castAdd (n - 1 - 0) ⟨(n - 1) - (i.1 - (n - 1)), by omega⟩ := by
      ext; rw [heSub_val, Fin.val_castAdd]; dsimp; omega
    rw [hi_cast, Polynomial.subresultantMatrix_castAdd, hkrev, heSub_val]
    have hval1 : ((1 : Fin ([n].length + 1)) : ℕ) = 1 := rfl
    rw [hval1, Function.iterate_one, Polynomial.coeff_mul_X_pow']
    simp only [Nat.add_zero]
    by_cases hlow : (n - 1) - (i.1 - (n - 1)) ≤ (n - 1 + n - 1) - j.1
    · rw [ite_eq_left hlow]
      by_cases hupp : (n - 1 + n - 1) - j.1 ≤ (n - 1) - (i.1 - (n - 1)) + (n - 1)
      · rw [ite_eq_left ⟨hlow, hupp⟩]
      · rw [ite_eq_right (fun h => hupp h.2)]
        have hd_le : F.derivative.natDegree ≤ n - 1 :=
          (Polynomial.natDegree_derivative_le F).trans (by omega)
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rw [ite_eq_right hlow, ite_eq_right (fun h => hlow h.1)]

/-- Total-degree upper bound for HY21's $j$-th principal subresultant coefficients ($0 \le j < n$):
every $\mathrm{psc}_j(F, F')$ on the generic degree-$n$ polynomial has total degree at most
$2n - 2j - 1 \le 2n - 1$. -/
theorem subresultant_psc_totalDegree_le (n j : ℕ) (hn : 1 ≤ n) (hj : j < n) :
    (Polynomial.psc (genericPoly n) (genericPoly n).derivative n (n - 1) j).totalDegree ≤
      2 * n - 2 * j - 1 ∧
    (Polynomial.psc (genericPoly n) (genericPoly n).derivative n (n - 1) j).totalDegree ≤
      2 * n - 1 := by
  rw [Polynomial.psc_def]
  have hdeg :
      (Polynomial.subresultantMatrix
          (genericPoly n) (genericPoly n).derivative n (n - 1) j).det.totalDegree ≤
        (n - j) + (n - 1 - j) := by
    refine totalDegree_det_le_of_entry_le_one _ fun r c => ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) c
    · rw [Polynomial.subresultantMatrix_castAdd]
      split_ifs
      · rw [Polynomial.coeff_derivative, mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul]
        exact le_trans (MvPolynomial.totalDegree_smul_le _ _) totalDegree_genericPoly_coeff_le
      · simp
    · rw [Polynomial.subresultantMatrix_natAdd]
      split_ifs
      · exact totalDegree_genericPoly_coeff_le
      · simp
  exact ⟨by omega, by omega⟩

end HY21Analysis

end Papers.arxiv_2301_00315
