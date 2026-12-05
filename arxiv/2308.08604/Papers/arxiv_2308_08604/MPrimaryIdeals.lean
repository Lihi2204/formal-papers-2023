module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prativa Biswas, Mousumi Mandal, "A study of
   $v$-number for some monomial ideals", arXiv:2308.08604 (v1),
   https://arxiv.org/abs/2308.08604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2308_08604.Basic

/-!
# $v$-Number of $\mathfrak{m}$-Primary Monomial Ideals

Explicit matrix characterization and sharp bounds for the $v$-number of $\mathfrak{m}$-primary
monomial ideals from Section 4 (lines 855–979) of Biswas and Mandal (`arXiv:2308.08604v1`):

- the matrix family `mPrimaryMatrixSet I` ($\mathcal{M}$) of minimal-generator exponent matrices
  whose diagonal entries strictly dominate their off-diagonal column entries and whose shifted
  diagonal exponent does not lie in $E(I)$;
- the colon-to-$\mathfrak{m}$ correspondence `mem_mPrimaryMatrixSet_iff_colon_eq_idealOfVars`;
- Theorem 4.1 (`vNumber_eq_sInf_trace_sub_card` and `mPrimaryMatrixSet_trace_sub_card`):
  $v(I) = \min\{\mathrm{tr}(A) - t \mid A \in \mathcal{M}\}$;
- Corollary 4.2 (`vNumber_bivariate_mPrimary`, Ficarra–Sgroi Theorem 3.7): explicit bivariate
  formula $v(I) = \min_{0 \le i \le n-1}(a_i + b_{i+1} - 2)$;
- Proposition 4.3 (`vNumber_le_sum_purePowers_sub_card`): $v(I) \le \sum_{i=1}^t a_i - t$ whenever
  $x_i^{a_i} \in I$ with $a_i > 0$;
- Corollary 4.4 (`eq_purePowerIdeal_iff_vNumber_eq`): equality holds iff
  $I = \langle x_1^{a_1}, \dots, x_t^{a_t} \rangle$;
- Proposition 4.5 (`exists_vNumber_le_vNumber_pow`): $v(I^{s+1}) \ge v(I)$ for $s \gg 0$.

## Source correspondence

- `main.tex` lines 855–857: `mPrimaryMatrixSet`,
  `mem_mPrimaryMatrixSet_iff_colon_eq_idealOfVars`.
- `main.tex` Theorem 4.1 (`\label{4.1}`, lines 858–871):
  `vNumber_eq_sInf_trace_sub_card`, `mPrimaryMatrixSet_trace_sub_card`.
- `main.tex` Corollary 4.2 (`\label{two}`, lines 900–902):
  `minimalMonomialExponents_bivariate`, `isMPrimaryMonomialIdeal_bivariate`,
  `vNumber_bivariate_mPrimary`.
- `main.tex` Proposition 4.3 (`\label{f}`, lines 949–962):
  `vNumber_le_sum_purePowers_sub_card`.
- `main.tex` Corollary 4.4 (`\label{equal}`, lines 964–970):
  `eq_purePowerIdeal_iff_vNumber_eq`.
- `main.tex` Proposition 4.5 (lines 972–979):
  `exists_vNumber_le_vNumber_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2308_08604

/-! ### 1. Matrix family $\mathcal{M}$ and Theorem 4.1 -/

section MatrixCharacterization

/-- The family $\mathcal{M}$ (`\label{M}`, lines 855–857) of $V \times V$ matrices over `ℕ`
whose rows are exponent vectors of minimal monomial generators of `I`, whose diagonal entries
strictly exceed all off-diagonal entries in the same column (`A l i < A i i` for `l ≠ i`), and
whose shifted diagonal exponent `i ↦ A i i - 1` does not belong to `E(I)`. -/
def mPrimaryMatrixSet {V K : Type*} [CommSemiring K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) : Set (Matrix V V ℕ) :=
  {A : Matrix V V ℕ |
    (∀ i : V, Finsupp.equivFunOnFinite.symm (A i) ∈ MvPolynomial.minimalMonomialExponents I) ∧
    (∀ i l : V, l ≠ i → A l i < A i i) ∧
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1) (1 : K) ∉ I}

/-- Definitional formula for `mPrimaryMatrixSet`. -/
lemma mPrimaryMatrixSet_def {V K : Type*} [CommSemiring K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) :
    mPrimaryMatrixSet I =
      {A : Matrix V V ℕ |
        (∀ i : V,
          Finsupp.equivFunOnFinite.symm (A i) ∈ MvPolynomial.minimalMonomialExponents I) ∧
        (∀ i l : V, l ≠ i → A l i < A i i) ∧
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1) (1 : K) ∉ I} :=
  rfl

/-- Membership characterization for `mPrimaryMatrixSet`. -/
lemma mem_mPrimaryMatrixSet_iff {V K : Type*} [CommSemiring K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} {A : Matrix V V ℕ} :
    A ∈ mPrimaryMatrixSet I ↔
      (∀ i : V, Finsupp.equivFunOnFinite.symm (A i) ∈ MvPolynomial.minimalMonomialExponents I) ∧
      (∀ i l : V, l ≠ i → A l i < A i i) ∧
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1) (1 : K) ∉ I :=
  Iff.rfl

private lemma equivFunOnFinite_symm_apply {V : Type*} [Finite V] (f : V → ℕ) (i : V) :
    (Finsupp.equivFunOnFinite.symm f) i = f i := by
  simp

private lemma expDeg_equivFunOnFinite_symm {V : Type*} [Fintype V] (f : V → ℕ) :
    expDeg (Finsupp.equivFunOnFinite.symm f) = ∑ i : V, f i := by
  rw [expDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma sum_tsub_one_eq_sum_sub_card {V : Type*} [Fintype V] (f : V → ℕ)
    (hf : ∀ i : V, 1 ≤ f i) :
    (∑ i : V, (f i - 1)) = (∑ i : V, f i) - Fintype.card V := by
  have hsum : (∑ i : V, (f i - 1)) + Fintype.card V = ∑ i : V, f i := by
    have hcard : Fintype.card V = ∑ _i : V, 1 := by simp
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hf i)
  omega

/-- Every matrix `A ∈ mPrimaryMatrixSet I` over a field has positive diagonal entries `1 ≤ A i i`.
-/
theorem one_le_diag_of_mem_mPrimaryMatrixSet {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} {A : Matrix V V ℕ} (hA : A ∈ mPrimaryMatrixSet I) (i : V) :
    1 ≤ A i i := by
  obtain ⟨hrows, hcol_dom, hnotI⟩ := mem_mPrimaryMatrixSet_iff.mp hA
  by_contra! hzero
  have hAi0 : A i i = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hzero)
  let b : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : V ↦ A j j - 1
  have hle : Finsupp.equivFunOnFinite.symm (A i) ≤ b := by
    intro j
    simp only [b, equivFunOnFinite_symm_apply]
    by_cases hji : j = i
    · subst hji
      simp [hAi0]
    · have hlt : A i j < A j j := hcol_dom j i (Ne.symm hji)
      omega
  exact hnotI (MvPolynomial.monomial_one_mem_of_le hle (hrows i).prop)

/-- For every `A ∈ mPrimaryMatrixSet I`, the shifted diagonal exponent
`b := Finsupp.equivFunOnFinite.symm fun i ↦ A i i - 1` has colon `(I : X^b) = idealOfVars V K` and
degree `(∑ i : V, A i i) - Fintype.card V`. -/
theorem colon_eq_idealOfVars_of_mem_mPrimaryMatrixSet {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} {A : Matrix V V ℕ} (hA : A ∈ mPrimaryMatrixSet I) :
    let b : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1
    I.colon ({MvPolynomial.monomial b (1 : K)} : Set (MvPolynomial V K)) =
        MvPolynomial.idealOfVars V K ∧
      expDeg b = (∑ i : V, A i i) - Fintype.card V := by
  dsimp only
  obtain ⟨hrows, hcol_dom, hnotI⟩ := mem_mPrimaryMatrixSet_iff.mp hA
  set b : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1
  have hpos : ∀ i : V, 1 ≤ A i i := one_le_diag_of_mem_mPrimaryMatrixSet hA
  refine ⟨?_, ?_⟩
  · have hle_col : MvPolynomial.idealOfVars V K ≤
        I.colon ({MvPolynomial.monomial b (1 : K)} : Set (MvPolynomial V K)) := by
      rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
      have hrow_le : Finsupp.equivFunOnFinite.symm (A i) ≤ Finsupp.single i 1 + b := by
        intro j
        simp only [b, Finsupp.add_apply, equivFunOnFinite_symm_apply]
        by_cases hji : j = i
        · subst hji
          have h1 := hpos j
          simp only [Finsupp.single_eq_same]
          omega
        · have hlt : A i j < A j j := hcol_dom j i (Ne.symm hji)
          simp only [Finsupp.single_eq_of_ne hji]
          omega
      exact MvPolynomial.monomial_one_mem_of_le hrow_le (hrows i).prop
    have hne_top : I.colon ({MvPolynomial.monomial b (1 : K)} : Set (MvPolynomial V K)) ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial V K) ∈
          I.colon ({MvPolynomial.monomial b (1 : K)} : Set (MvPolynomial V K)) :=
        htop ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
      exact hnotI h1
    exact ((isMaximal_idealOfVars V K).eq_of_le hne_top hle_col).symm
  · rw [expDeg_equivFunOnFinite_symm]
    exact sum_tsub_one_eq_sum_sub_card (fun i : V ↦ A i i) hpos

/-- Key equivalence for $\mathcal{M}$: for a monomial ideal `I` over `[Field K] [Fintype V]`,
an exponent `b : V →₀ ℕ` satisfies `(I : X^b) = idealOfVars V K` if and only if there exists
`A ∈ mPrimaryMatrixSet I` with `A i i = b i + 1` for all `i : V`. -/
theorem mem_mPrimaryMatrixSet_iff_colon_eq_idealOfVars {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (b : V →₀ ℕ) :
    I.colon ({MvPolynomial.monomial b (1 : K)} : Set (MvPolynomial V K)) =
        MvPolynomial.idealOfVars V K ↔
      ∃ A ∈ mPrimaryMatrixSet I, ∀ i : V, A i i = b i + 1 := by
  have _ := hI.isHomogeneous
  constructor
  · intro hcol
    have hb_notI : MvPolynomial.monomial b (1 : K) ∉ I := by
      intro hbI
      apply (isMaximal_idealOfVars V K).ne_top
      rw [← hcol, eq_top_iff]
      intro r _
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact I.mul_mem_left r hbI
    have hex_row : ∀ i : V, ∃ g ∈ MvPolynomial.minimalMonomialExponents I,
        g ≤ b + Finsupp.single i 1 := by
      intro i
      have hXi : (MvPolynomial.X i : MvPolynomial V K) ∈
          I.colon ({MvPolynomial.monomial b (1 : K)} : Set (MvPolynomial V K)) := by
        rw [hcol, MvPolynomial.idealOfVars]
        exact Ideal.subset_span (Set.mem_range_self i)
      rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, add_comm] at hXi
      exact MvPolynomial.exists_minimalMonomialExponents_le
        (MvPolynomial.mem_monomialUpperSet_iff.mpr hXi)
    choose g hg_min hg_le using hex_row
    have hg_diag : ∀ i : V, g i i = b i + 1 := by
      intro i
      have hle_i : g i i ≤ b i + 1 := by
        simpa using hg_le i i
      have hnot_le : ¬ g i i ≤ b i := by
        intro hgi_le
        have hg_le_b : g i ≤ b := by
          intro j
          by_cases hji : j = i
          · subst hji; exact hgi_le
          · have hlj := hg_le i j
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero] at hlj
            exact hlj
        exact hb_notI (MvPolynomial.monomial_one_mem_of_le hg_le_b (hg_min i).prop)
      omega
    let A : Matrix V V ℕ := fun i j ↦ g i j
    refine ⟨A, ?_, hg_diag⟩
    rw [mem_mPrimaryMatrixSet_iff]
    refine ⟨fun i ↦ ?_, fun i l hli ↦ ?_, ?_⟩
    · have hrow_eq : Finsupp.equivFunOnFinite.symm (A i) = g i := by
        ext j
        simp [A]
      rw [hrow_eq]
      exact hg_min i
    · have hli_le : g l i ≤ b i := by
        have h := hg_le l i
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hli.symm, add_zero] at h
        exact h
      change g l i < g i i
      rw [hg_diag i]
      omega
    · have hb_eq : (Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1) = b := by
        ext i
        simp [A, hg_diag i]
      rw [hb_eq]
      exact hb_notI
  · rintro ⟨A, hA, hdiag⟩
    have hb_eq : (Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1) = b := by
      ext i
      simp [hdiag i]
    have hcol := (colon_eq_idealOfVars_of_mem_mPrimaryMatrixSet hA).1
    rwa [hb_eq] at hcol

/-- For every $\mathfrak{m}$-primary monomial ideal `I`, the matrix set `mPrimaryMatrixSet I` is
nonempty. -/
theorem mPrimaryMatrixSet_nonempty {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) :
    (mPrimaryMatrixSet I).Nonempty := by
  have hm_ass : MvPolynomial.idealOfVars V K ∈ I.associatedPrimes := by
    rw [hI.associatedPrimes_eq]
    exact Set.mem_singleton _
  obtain ⟨_, b, hb⟩ := hI.1.exists_monomial_colon_eq_of_mem_associatedPrimes hm_ass
  obtain ⟨A, hA, _⟩ := (mem_mPrimaryMatrixSet_iff_colon_eq_idealOfVars hI.1 b).mp hb
  exact ⟨A, hA⟩

/-- Matrix-trace characterization of the $v$-number of an $\mathfrak{m}$-primary monomial ideal:
`v(I) = min {∑ i, A i i - |V| | A ∈ mPrimaryMatrixSet I}`. -/
theorem vNumber_eq_sInf_trace_sub_card {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) :
    vNumber I =
      sInf {k : ℕ | ∃ A ∈ mPrimaryMatrixSet I, (∑ i : V, A i i) - Fintype.card V = k} := by
  rw [vNumber_eq_sInf_monomial hI.1]
  congr 1
  ext k
  simp only [hI.associatedPrimes_eq, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, rfl, hcol⟩
    obtain ⟨A, hA, hdiag⟩ := (mem_mPrimaryMatrixSet_iff_colon_eq_idealOfVars hI.1 b).mp hcol
    refine ⟨A, hA, ?_⟩
    have hsum : (∑ i : V, A i i) = expDeg b + Fintype.card V := by
      have hcard : Fintype.card V = ∑ _i : V, 1 := by simp
      rw [expDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), hcard, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hdiag i
    omega
  · rintro ⟨A, hA, rfl⟩
    let b : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1
    obtain ⟨hcol, hdeg⟩ := colon_eq_idealOfVars_of_mem_mPrimaryMatrixSet hA
    exact ⟨b, hdeg, hcol⟩

/-- Rewrite relating `Matrix.trace A - Fintype.card V` and `(∑ i, A i i) - Fintype.card V` on
`mPrimaryMatrixSet I`. -/
lemma mPrimaryMatrixSet_trace_sub_card {V K : Type*} [CommSemiring K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) :
    {k : ℕ | ∃ A ∈ mPrimaryMatrixSet I, Matrix.trace A - Fintype.card V = k} =
      {k : ℕ | ∃ A ∈ mPrimaryMatrixSet I, (∑ i : V, A i i) - Fintype.card V = k} := by
  ext k
  simp [Matrix.trace]

/-- Matrix-trace characterization of `v(I)` stated directly with `Matrix.trace A`. -/
theorem vNumber_eq_sInf_matrixTrace_sub_card {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) :
    vNumber I =
      sInf {k : ℕ | ∃ A ∈ mPrimaryMatrixSet I, Matrix.trace A - Fintype.card V = k} := by
  rw [mPrimaryMatrixSet_trace_sub_card, vNumber_eq_sInf_trace_sub_card hI]

end MatrixCharacterization

/-! ### 2. Bivariate $\mathfrak{m}$-primary monomial ideals: Corollary 4.2 -/

section BivariateMPrimary

private noncomputable def bivariateGenExp {n : ℕ} (a b : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (a i) + Finsupp.single 1 (b i)

private lemma bivariateGenExp_apply_zero {n : ℕ} (a b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    bivariateGenExp a b i 0 = a i := by
  simp [bivariateGenExp]

private lemma bivariateGenExp_apply_one {n : ℕ} (a b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    bivariateGenExp a b i 1 = b i := by
  simp [bivariateGenExp]

private lemma monomial_bivariateGenExp_eq {K : Type*} [CommSemiring K] {n : ℕ}
    (a b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    MvPolynomial.monomial (bivariateGenExp a b i) (1 : K) =
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ a i *
        MvPolynomial.X (1 : Fin 2) ^ b i := by
  rw [bivariateGenExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

private lemma span_bivariate_eq_span_monomial {K : Type*} [CommSemiring K] {n : ℕ}
    (a b : Fin (n + 1) → ℕ) :
    Ideal.span (Set.range fun i : Fin (n + 1) ↦
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ a i *
          MvPolynomial.X (1 : Fin 2) ^ b i) =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        Set.range (bivariateGenExp a b)) := by
  congr 1
  ext p
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  exact exists_congr fun i ↦ by rw [monomial_bivariateGenExp_eq]

private lemma bivariateGenExp_le_iff_eq {n : ℕ} {a b : Fin (n + 1) → ℕ}
    (ha_anti : StrictAnti a) (hb_mono : StrictMono b) {i j : Fin (n + 1)} :
    bivariateGenExp a b i ≤ bivariateGenExp a b j ↔ i = j := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have ha_le : a i ≤ a j := by
    simpa [bivariateGenExp_apply_zero] using hle 0
  have hb_le : b i ≤ b j := by
    simpa [bivariateGenExp_apply_one] using hle 1
  have hji : j ≤ i := ha_anti.le_iff_ge.mp ha_le
  have hij : i ≤ j := hb_mono.le_iff_le.mp hb_le
  exact le_antisymm hij hji

/-- The generators `X 0 ^ a i * X 1 ^ b i` of a bivariate monomial ideal with `StrictAnti a` and
`StrictMono b` form the unique minimal monomial generating set. -/
theorem minimalMonomialExponents_bivariate {K : Type*} [Field K] {n : ℕ}
    {a b : Fin (n + 1) → ℕ} (ha_anti : StrictAnti a) (hb_mono : StrictMono b) :
    MvPolynomial.minimalMonomialExponents
        (Ideal.span (Set.range fun i : Fin (n + 1) ↦
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ a i *
            MvPolynomial.X (1 : Fin 2) ^ b i)) =
      Set.range fun i : Fin (n + 1) ↦ Finsupp.single 0 (a i) + Finsupp.single 1 (b i) := by
  rw [span_bivariate_eq_span_monomial]
  have hmon : MvPolynomial.IsMonomialIdeal
      (Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        Set.range (bivariateGenExp a b))) :=
    MvPolynomial.isMonomialIdeal_span_monomial_image _
  refine (hmon.eq_minimalMonomialExponents_iff.mpr ⟨?_, rfl⟩).symm
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
  exact hne (congrArg (bivariateGenExp a b) ((bivariateGenExp_le_iff_eq ha_anti hb_mono).mp hle))

/-- A bivariate monomial ideal generated by `X 0 ^ a i * X 1 ^ b i` (`0 ≤ i ≤ n`, `1 ≤ n`) with
`StrictAnti a`, `a ⟨n, _⟩ = 0`, `StrictMono b`, and `b 0 = 0` is $\mathfrak{m}$-primary. -/
theorem isMPrimaryMonomialIdeal_bivariate {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin (n + 1) → ℕ} (ha_anti : StrictAnti a) (ha_last : a ⟨n, Nat.lt_succ_self n⟩ = 0)
    (hb_mono : StrictMono b) (hb_zero : b 0 = 0) :
    IsMPrimaryMonomialIdeal
      (Ideal.span (Set.range fun i : Fin (n + 1) ↦
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ a i *
          MvPolynomial.X (1 : Fin 2) ^ b i)) := by
  rw [span_bivariate_eq_span_monomial, isMPrimaryMonomialIdeal_iff_purePowers]
  have hmon : MvPolynomial.IsMonomialIdeal
      (Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        Set.range (bivariateGenExp a b))) :=
    MvPolynomial.isMonomialIdeal_span_monomial_image _
  have h0_lt_last : (0 : Fin (n + 1)) < ⟨n, Nat.lt_succ_self n⟩ := by
    rw [Fin.lt_def]
    simp only [Fin.val_zero]
    omega
  have ha0_pos : 0 < a 0 := by
    have h := ha_anti h0_lt_last
    omega
  have hbn_pos : 0 < b ⟨n, Nat.lt_succ_self n⟩ := by
    have h := hb_mono h0_lt_last
    omega
  refine ⟨hmon, ?_, fun v ↦ ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin 2) K) ∈
        Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
          Set.range (bivariateGenExp a b)) := htop ▸ Submodule.mem_top
    have h1_eq : (1 : MvPolynomial (Fin 2) K) = MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) (1 : K) :=
      rfl
    have h0_supp : (0 : Fin 2 →₀ ℕ) ∈
        (MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) (1 : K)).support := by simp
    rw [h1_eq, MvPolynomial.mem_ideal_span_monomial_image] at h1
    obtain ⟨_, ⟨i, rfl⟩, hle⟩ := h1 0 h0_supp
    rcases eq_or_ne i 0 with rfl | hi0
    · have h0 := hle 0
      simp only [bivariateGenExp_apply_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
      omega
    · have hi_pos : (0 : Fin (n + 1)) < i := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
      have hbi_pos : 0 < b i := by
        have h := hb_mono hi_pos
        omega
      have h1' := hle 1
      simp only [bivariateGenExp_apply_one, Finsupp.coe_zero, Pi.zero_apply] at h1'
      omega
  · fin_cases v
    · refine ⟨a 0, ha0_pos, ?_⟩
      have h0_eq : MvPolynomial.monomial (bivariateGenExp a b 0) (1 : K) =
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ a 0 := by
        rw [monomial_bivariateGenExp_eq, hb_zero, pow_zero, mul_one]
      have hmem0 : MvPolynomial.monomial (bivariateGenExp a b 0) (1 : K) ∈
          Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
            Set.range (bivariateGenExp a b)) :=
        Ideal.subset_span (Set.mem_image_of_mem _ (Set.mem_range_self 0))
      rwa [h0_eq] at hmem0
    · refine ⟨b ⟨n, Nat.lt_succ_self n⟩, hbn_pos, ?_⟩
      have hn_eq : MvPolynomial.monomial (bivariateGenExp a b ⟨n, Nat.lt_succ_self n⟩) (1 : K) =
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ b ⟨n, Nat.lt_succ_self n⟩ := by
        rw [monomial_bivariateGenExp_eq, ha_last, pow_zero, one_mul]
      have hmem1 : MvPolynomial.monomial (bivariateGenExp a b ⟨n, Nat.lt_succ_self n⟩) (1 : K) ∈
          Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
            Set.range (bivariateGenExp a b)) :=
        Ideal.subset_span (Set.mem_image_of_mem _ (Set.mem_range_self _))
      rwa [hn_eq] at hmem1

/-- Explicit formula for the $v$-number of a bivariate $\mathfrak{m}$-primary monomial ideal
`I = ⟨x^{a_0}, x^{a_1} y^{b_1}, ..., y^{b_n}⟩` with `a_0 > a_1 > ... > a_n = 0` and
`0 = b_0 < b_1 < ... < b_n`: `v(I) = min_{0 ≤ i ≤ n - 1} (a_i + b_{i+1} - 2)`. -/
theorem vNumber_bivariate_mPrimary {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin (n + 1) → ℕ} (ha_anti : StrictAnti a) (ha_last : a ⟨n, Nat.lt_succ_self n⟩ = 0)
    (hb_mono : StrictMono b) (hb_zero : b 0 = 0) :
    vNumber
        (Ideal.span (Set.range fun i : Fin (n + 1) ↦
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ a i *
            MvPolynomial.X (1 : Fin 2) ^ b i)) =
      sInf {k : ℕ | ∃ i : Fin n, a i.castSucc + b i.succ - 2 = k} := by
  classical
  let I : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span (Set.range fun i : Fin (n + 1) ↦
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ a i *
        MvPolynomial.X (1 : Fin 2) ^ b i)
  have hIm : IsMPrimaryMonomialIdeal I :=
    isMPrimaryMonomialIdeal_bivariate hn ha_anti ha_last hb_mono hb_zero
  have hmin_eq : MvPolynomial.minimalMonomialExponents I = Set.range (bivariateGenExp a b) :=
    minimalMonomialExponents_bivariate ha_anti hb_mono
  have hI_span : I =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        Set.range (bivariateGenExp a b)) :=
    span_bivariate_eq_span_monomial a b
  rw [vNumber_eq_sInf_trace_sub_card hIm]
  congr 1
  ext k
  simp only [Fintype.card_fin, Fin.sum_univ_two, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hrows, hcol_dom, hnotI⟩ := mem_mPrimaryMatrixSet_iff.mp hA
    obtain ⟨i, hi⟩ := hmin_eq ▸ hrows 0
    obtain ⟨j, hj⟩ := hmin_eq ▸ hrows 1
    have hA00 : A 0 0 = a i := by
      have h := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hi
      simpa [bivariateGenExp_apply_zero] using h.symm
    have hA01 : A 0 1 = b i := by
      have h := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hi
      simpa [bivariateGenExp_apply_one] using h.symm
    have hA10 : A 1 0 = a j := by
      have h := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hj
      simpa [bivariateGenExp_apply_zero] using h.symm
    have hA11 : A 1 1 = b j := by
      have h := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hj
      simpa [bivariateGenExp_apply_one] using h.symm
    have hij : i < j := by
      have hlt : a j < a i := by
        rw [← hA10, ← hA00]
        exact hcol_dom 0 1 (by decide)
      exact ha_anti.lt_iff_gt.mp hlt
    have hno_between : ∀ r : Fin (n + 1), ¬ (i < r ∧ r < j) := by
      rintro r ⟨hir, hrj⟩
      apply hnotI
      rw [hI_span, MvPolynomial.mem_ideal_span_monomial_image]
      intro m hm
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      subst hm
      refine ⟨bivariateGenExp a b r, Set.mem_range_self r, fun v ↦ ?_⟩
      have har : a r < a i := ha_anti hir
      have hbr : b r < b j := hb_mono hrj
      fin_cases v
      · change (bivariateGenExp a b r) 0 ≤
          (Finsupp.equivFunOnFinite.symm fun u : Fin 2 ↦ A u u - 1) 0
        rw [bivariateGenExp_apply_zero, equivFunOnFinite_symm_apply, hA00]
        omega
      · change (bivariateGenExp a b r) 1 ≤
          (Finsupp.equivFunOnFinite.symm fun u : Fin 2 ↦ A u u - 1) 1
        rw [bivariateGenExp_apply_one, equivFunOnFinite_symm_apply, hA11]
        omega
    have hj_eq : j.val = i.val + 1 := by
      by_contra hne
      have hlt2 : i.val + 1 < j.val := by
        have : i.val < j.val := hij
        omega
      let r : Fin (n + 1) := ⟨i.val + 1, lt_trans hlt2 j.isLt⟩
      exact hno_between r ⟨Nat.lt_succ_self i.val, hlt2⟩
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    have hi_cast : (⟨i.val, by omega⟩ : Fin n).castSucc = i := Fin.ext rfl
    have hj_succ : (⟨i.val, by omega⟩ : Fin n).succ = j := Fin.ext hj_eq.symm
    rw [hi_cast, hj_succ, hA00, hA11]
  · rintro ⟨i, rfl⟩
    let A : Matrix (Fin 2) (Fin 2) ℕ := !![a i.castSucc, b i.castSucc; a i.succ, b i.succ]
    have hA_mem : A ∈ mPrimaryMatrixSet I := by
      rw [mem_mPrimaryMatrixSet_iff]
      refine ⟨fun v ↦ ?_, fun v l hlv ↦ ?_, ?_⟩
      · fin_cases v
        · change Finsupp.equivFunOnFinite.symm (A 0) ∈ MvPolynomial.minimalMonomialExponents I
          have hrow0 : Finsupp.equivFunOnFinite.symm (A 0) = bivariateGenExp a b i.castSucc := by
            ext u
            fin_cases u <;> simp [A, bivariateGenExp]
          rw [hrow0, hmin_eq]
          exact Set.mem_range_self _
        · change Finsupp.equivFunOnFinite.symm (A 1) ∈ MvPolynomial.minimalMonomialExponents I
          have hrow1 : Finsupp.equivFunOnFinite.symm (A 1) = bivariateGenExp a b i.succ := by
            ext u
            fin_cases u <;> simp [A, bivariateGenExp]
          rw [hrow1, hmin_eq]
          exact Set.mem_range_self _
      · fin_cases v <;> fin_cases l
        · exact absurd rfl hlv
        · simpa [A] using ha_anti (Fin.castSucc_lt_succ (i := i))
        · simpa [A] using hb_mono (Fin.castSucc_lt_succ (i := i))
        · exact absurd rfl hlv
      · rw [hI_span, MvPolynomial.mem_ideal_span_monomial_image]
        push Not
        refine ⟨Finsupp.equivFunOnFinite.symm fun v : Fin 2 ↦ A v v - 1, ?_, ?_⟩
        · rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
          exact Finset.mem_singleton_self _
        · rintro _ ⟨r, rfl⟩ hle
          have h0 : a r ≤ a i.castSucc - 1 := by
            simpa [A, bivariateGenExp_apply_zero] using hle 0
          have h1 : b r ≤ b i.succ - 1 := by
            simpa [A, bivariateGenExp_apply_one] using hle 1
          have ha_pos : 1 ≤ a i.castSucc :=
            Nat.one_le_iff_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _)
              (ha_anti (Fin.castSucc_lt_succ (i := i)))))
          have hb_pos : 1 ≤ b i.succ :=
            Nat.one_le_iff_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _)
              (hb_mono (Fin.castSucc_lt_succ (i := i)))))
          have hir : i.castSucc < r := ha_anti.lt_iff_gt.mp (by omega)
          have hrj : r < i.succ := hb_mono.lt_iff_lt.mp (by omega)
          have hval1 : i.val < r.val := hir
          have hval2 : r.val < i.val + 1 := hrj
          omega
    exact ⟨A, hA_mem, by simp [A]⟩

end BivariateMPrimary

/-! ### 3. Pure-power upper bound, characterization, and asymptotic lower bound -/

section PurePowerBoundsAndPowers

/-- If `X v ^ a v ∈ I` and `A ∈ mPrimaryMatrixSet I`, then `A v v ≤ a v`. -/
theorem diag_le_purePower_of_mem_mPrimaryMatrixSet {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} {a : V → ℕ}
    (ha_mem : ∀ v : V, (MvPolynomial.X v : MvPolynomial V K) ^ a v ∈ I)
    {A : Matrix V V ℕ} (hA : A ∈ mPrimaryMatrixSet I) (v : V) :
    A v v ≤ a v := by
  obtain ⟨_, _, hnotI⟩ := mem_mPrimaryMatrixSet_iff.mp hA
  have hpos : 1 ≤ A v v := one_le_diag_of_mem_mPrimaryMatrixSet hA v
  by_contra! hgt
  have hle : Finsupp.single v (a v) ≤ Finsupp.equivFunOnFinite.symm fun i : V ↦ A i i - 1 := by
    rw [Finsupp.single_le_iff]
    simp only [equivFunOnFinite_symm_apply]
    omega
  have hpow_mon : MvPolynomial.monomial (Finsupp.single v (a v)) (1 : K) ∈ I := by
    rw [← MvPolynomial.X_pow_eq_monomial]
    exact ha_mem v
  exact hnotI (MvPolynomial.monomial_one_mem_of_le hle hpow_mon)

/-- Pure-power upper bound: if `I` is an $\mathfrak{m}$-primary monomial ideal and
`X v ^ a v ∈ I` with `0 < a v` for every `v : V`, then `v(I) ≤ ∑ v, a v - |V|`. -/
theorem vNumber_le_sum_purePowers_sub_card {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) {a : V → ℕ}
    (ha_pos : ∀ v : V, 0 < a v)
    (ha_mem : ∀ v : V, (MvPolynomial.X v : MvPolynomial V K) ^ a v ∈ I) :
    vNumber I ≤ (∑ v : V, a v) - Fintype.card V := by
  have _ := ha_pos
  obtain ⟨A, hA⟩ := mPrimaryMatrixSet_nonempty hI
  rw [vNumber_eq_sInf_trace_sub_card hI]
  have hle_sInf : sInf {k : ℕ | ∃ B ∈ mPrimaryMatrixSet I, (∑ i : V, B i i) - Fintype.card V = k} ≤
      (∑ i : V, A i i) - Fintype.card V :=
    Nat.sInf_le ⟨A, hA, rfl⟩
  have hsum_le : ∑ i : V, A i i ≤ ∑ v : V, a v :=
    Finset.sum_le_sum fun v _ ↦ diag_le_purePower_of_mem_mPrimaryMatrixSet ha_mem hA v
  exact hle_sInf.trans (Nat.sub_le_sub_right hsum_le _)

/-- Pure-power equality characterization: for an $\mathfrak{m}$-primary monomial ideal `I` with
minimal pure-power generators `Finsupp.single v (a v) ∈ minimalMonomialExponents I` (`0 < a v`),
`I = purePowerIdeal K (Finsupp.equivFunOnFinite.symm a)` iff `v(I) = ∑ v, a v - |V|`. -/
theorem eq_purePowerIdeal_iff_vNumber_eq {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) {a : V → ℕ}
    (ha_pos : ∀ v : V, 0 < a v)
    (ha_min : ∀ v : V, Finsupp.single v (a v) ∈ MvPolynomial.minimalMonomialExponents I) :
    I = MvPolynomial.purePowerIdeal K (Finsupp.equivFunOnFinite.symm a) ↔
      vNumber I = (∑ v : V, a v) - Fintype.card V := by
  let a₀ : V →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  have ha₀_apply : ∀ v : V, a₀ v = a v := fun v ↦ by simp [a₀]
  have ha₀_supp : a₀.support = Finset.univ := by
    ext v
    simp only [Finsupp.mem_support_iff, ha₀_apply, Finset.mem_univ, iff_true]
    exact Nat.ne_of_gt (ha_pos v)
  have ha_mem : ∀ v : V, (MvPolynomial.X v : MvPolynomial V K) ^ a v ∈ I := fun v ↦ by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact (ha_min v).prop
  constructor
  · rintro rfl
    apply le_antisymm (vNumber_le_sum_purePowers_sub_card hI ha_pos ha_mem)
    rw [vNumber_eq_sInf_trace_sub_card hI]
    refine le_csInf ?_ ?_
    · obtain ⟨A, hA⟩ := mPrimaryMatrixSet_nonempty hI
      exact ⟨(∑ i : V, A i i) - Fintype.card V, A, hA, rfl⟩
    · rintro k ⟨A, hA, rfl⟩
      have hdiag_eq : ∀ i : V, A i i = a i := by
        intro i
        have hrow_min : Finsupp.equivFunOnFinite.symm (A i) ∈
            MvPolynomial.minimalMonomialExponents (MvPolynomial.purePowerIdeal K a₀) :=
          (mem_mPrimaryMatrixSet_iff.mp hA).1 i
        have hspan_pure : MvPolynomial.purePowerIdeal K a₀ =
            Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
              ((fun w : V ↦ Finsupp.single w (a w)) '' Set.univ)) := by
          rw [MvPolynomial.purePowerIdeal_def, ha₀_supp, Finset.coe_univ, Set.image_image]
          congr 1
          ext p
          simp [MvPolynomial.X_pow_eq_monomial, ha₀_apply]
        have hsub := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
          hspan_pure hrow_min
        obtain ⟨w, _, hw⟩ := hsub
        have hw_apply : ∀ j : V, A i j = (Finsupp.single w (a w)) j := fun j ↦ by
          have h := congrArg (fun f : V →₀ ℕ ↦ f j) hw
          simpa using h.symm
        by_cases hwi : w = i
        · subst hwi
          simpa using hw_apply w
        · exfalso
          have hAi0 : A i i = 0 := by
            rw [hw_apply i, Finsupp.single_eq_of_ne (Ne.symm hwi)]
          have h1 := one_le_diag_of_mem_mPrimaryMatrixSet hA i
          omega
      have hsum_eq : ∑ i : V, A i i = ∑ v : V, a v :=
        Finset.sum_congr rfl fun i _ ↦ hdiag_eq i
      rw [hsum_eq]
  · intro hv_eq
    have hpure_le : MvPolynomial.purePowerIdeal K a₀ ≤ I := by
      rw [MvPolynomial.purePowerIdeal_def, Ideal.span_le]
      rintro _ ⟨v, _, rfl⟩
      dsimp only
      rw [ha₀_apply]
      exact ha_mem v
    refine le_antisymm ?_ hpure_le
    rw [hI.1.eq_span_minimalMonomialExponents, Ideal.span_le]
    rintro _ ⟨β, hβ_min, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.monomial_one_mem_purePowerIdeal_iff]
    by_contra! hlt_all
    let γ : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v : V ↦ a v - 1
    have hβ_le_γ : β ≤ γ := fun v ↦ by
      have hv : β v < a v := by
        simpa [ha₀_apply] using hlt_all v (ha₀_supp ▸ Finset.mem_univ v)
      simp only [γ, equivFunOnFinite_symm_apply]
      omega
    have hγ_mem : MvPolynomial.monomial γ (1 : K) ∈ I :=
      MvPolynomial.monomial_one_mem_of_le hβ_le_γ hβ_min.prop
    obtain ⟨P, hP_ass, c, hc_deg, hc_col⟩ :=
      exists_monomial_colon_eq_of_vNumber hI.1 hI.ne_top
    have hP_eq : P = MvPolynomial.idealOfVars V K := by
      rw [hI.associatedPrimes_eq] at hP_ass
      exact Set.mem_singleton_iff.mp hP_ass
    rw [hP_eq] at hc_col
    obtain ⟨A, hA, hdiag⟩ := (mem_mPrimaryMatrixSet_iff_colon_eq_idealOfVars hI.1 c).mp hc_col
    have hc_le_γ : ∀ v ∈ (Finset.univ : Finset V), c v ≤ γ v := fun v _ ↦ by
      have hle_a := diag_le_purePower_of_mem_mPrimaryMatrixSet ha_mem hA v
      rw [hdiag v] at hle_a
      simp only [γ, equivFunOnFinite_symm_apply]
      omega
    have hsum_c : ∑ v ∈ (Finset.univ : Finset V), c v = ∑ v ∈ (Finset.univ : Finset V), γ v := by
      have h1 : (∑ v : V, c v) = (∑ v : V, a v) - Fintype.card V := by
        rw [expDeg_def, Finsupp.sum_fintype c (fun _ n ↦ n) (fun _ ↦ rfl)] at hc_deg
        exact hc_deg.trans hv_eq
      have h2 : (∑ v : V, γ v) = (∑ v : V, a v) - Fintype.card V := by
        have heq : (∑ v : V, γ v) = ∑ v : V, (a v - 1) :=
          Finset.sum_congr rfl fun v _ ↦ by simp [γ]
        rw [heq]
        exact sum_tsub_one_eq_sum_sub_card a fun v ↦ ha_pos v
      exact h1.trans h2.symm
    have hc_eq_γ : c = γ := by
      ext v
      exact (Finset.sum_eq_sum_iff_of_le hc_le_γ).mp hsum_c v (Finset.mem_univ v)
    have hc_notI : MvPolynomial.monomial c (1 : K) ∉ I := by
      intro hcI
      apply (isMaximal_idealOfVars V K).ne_top
      rw [← hc_col, eq_top_iff]
      intro r _
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact I.mul_mem_left r hcI
    exact hc_notI (hc_eq_γ ▸ hγ_mem)

/-- Asymptotic power lower bound: for every $\mathfrak{m}$-primary monomial ideal `I`,
`v(I) ≤ v(I^{s+1})` for all sufficiently large `s`. -/
theorem exists_vNumber_le_vNumber_pow {V K : Type*} [Field K] [Finite V] [Nonempty V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, vNumber I ≤ vNumber (I ^ (s + 1)) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hImon, hItop, hpure⟩ := isMPrimaryMonomialIdeal_iff_purePowers.mp hI
  choose a ha_pos ha_mem using hpure
  have hv_upper : vNumber I ≤ (∑ v : V, a v) - Fintype.card V :=
    vNumber_le_sum_purePowers_sub_card hI ha_pos ha_mem
  have hα_pos : 1 ≤ minGenDegree I := by
    obtain ⟨α, hdeg, hαI⟩ := exists_monomial_mem_of_minGenDegree hImon hI.ne_bot
    by_contra! hlt
    have hdeg0 : expDeg α = 0 := by omega
    have hα0 : α = 0 := expDeg_eq_zero_iff.mp hdeg0
    subst hα0
    rw [MvPolynomial.monomial_zero'] at hαI
    exact hItop (Ideal.eq_top_of_isUnit_mem I hαI isUnit_one)
  refine ⟨(∑ v : V, a v) - Fintype.card V, fun s hs ↦ ?_⟩
  have hIpow : IsMPrimaryMonomialIdeal (I ^ (s + 1)) := hI.pow (by omega)
  have hlow := minGenDegree_sub_one_le_vNumber hIpow.1 hIpow.ne_bot hIpow.ne_top
  rw [minGenDegree_pow hImon hI.ne_bot (s + 1)] at hlow
  have hmul : s + 1 ≤ (s + 1) * minGenDegree I := by
    simpa using Nat.mul_le_mul_left (s + 1) hα_pos
  omega

end PurePowerBoundsAndPowers

end Papers.arxiv_2308_08604
