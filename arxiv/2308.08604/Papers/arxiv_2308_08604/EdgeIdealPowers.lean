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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2308_08604.Combinatorial
public import Papers.arxiv_2308_08604.IdealPowers

/-!
# $v$-Number of Powers of Edge Ideals and Trivariate Counterexample

Formalization of Remark 4.14 and the edge-ideal power results from Section 4.2 (lines 1001–1004
and 1072–1099) of Biswas and Mandal (`arXiv:2308.08604v1`):

- **Remark 4.14** (`trivariateCounterexampleIdeal`, `vNumber_trivariateCounterexampleIdeal_sq_ne`):
  trivariate $\mathfrak{m}$-primary counterexample with `v(I) = 14`, `α(I) = 6`, and `v(I^2) = 17`.
- **Proposition 4.15** (`\label{f1}`, `vNumber_edgeIdeal_pow_le`): linear upper bound
  `v(I(G)^{n+1}) ≤ 2n + v(I(G))` for any simple graph `G`.
- **Corollary 4.16** (`\label{for}`, `vNumber_edgeIdeal_pow_eq_of_vNumber_eq_one`): exact formula
  `v(I(G)^{n+1}) = 2n + 1` whenever `v(I(G)) = 1`.
- **Example 4.8** (`\label{cycle5}`, `vNumber_cycleGraph_five_edgeIdeal_pow`): exact evaluation
  `v(I(C_5)) = 2` and `v(I(C_5)^{n+1}) = 2n + 1` for all `n ≥ 1`.
- **Example 4.18** (`vNumber_pathGraph_five_edgeIdeal_pow`): path graph `P_5` satisfies
  `v(I(P_5)) = 1` and `v(I(P_5)^{n+1}) = 2n + 1` for all `n ≥ 1`.

## Source correspondence

- `main.tex` Remark 4.14 (lines 1072–1074):
  `trivariateCounterexampleIdeal`, `trivariateCounterexampleIdeal_def`,
  `vNumber_trivariateCounterexampleIdeal_sq_ne`.
- `main.tex` Proposition 4.15 (`\label{f1}`, lines 1079–1084):
  `vNumber_edgeIdeal_pow_le`.
- `main.tex` Corollary 4.16 (`\label{for}`, lines 1087–1092):
  `vNumber_edgeIdeal_pow_eq_of_vNumber_eq_one`.
- `main.tex` Example 4.8 (`\label{cycle5}`, lines 1001–1004):
  `vNumber_cycleGraph_five_edgeIdeal_pow`.
- `main.tex` Example 4.18 (lines 1097–1099):
  `vNumber_pathGraph_five_edgeIdeal_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2308_08604

/-! ### 1. Trivariate counterexample (Remark 4.14) -/

section TrivariateCounterexample

/-- Trivariate $\mathfrak{m}$-primary monomial ideal
`⟨x^{10}, y^{11}, z^{12}, x y^4 z, x y^2 z^3, x^3 y z^5⟩` in `K[x, y, z]`. -/
noncomputable def trivariateCounterexampleIdeal (K : Type*) [CommSemiring K] :
    Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span
    ({(MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 10,
      MvPolynomial.X 1 ^ 11,
      MvPolynomial.X 2 ^ 12,
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2,
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 3,
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 5} :
      Set (MvPolynomial (Fin 3) K))

/-- Definitional formula for `trivariateCounterexampleIdeal`. -/
lemma trivariateCounterexampleIdeal_def (K : Type*) [CommSemiring K] :
    trivariateCounterexampleIdeal K =
      Ideal.span
        ({(MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 10,
          MvPolynomial.X 1 ^ 11,
          MvPolynomial.X 2 ^ 12,
          MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2,
          MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 3,
          MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 5} :
          Set (MvPolynomial (Fin 3) K)) :=
  rfl

private noncomputable def triExp (x y z : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 x + Finsupp.single 1 y + Finsupp.single 2 z

@[simp] private lemma triExp_zero (x y z : ℕ) : triExp x y z 0 = x := by simp [triExp]
@[simp] private lemma triExp_one (x y z : ℕ) : triExp x y z 1 = y := by simp [triExp]
@[simp] private lemma triExp_two (x y z : ℕ) : triExp x y z 2 = z := by simp [triExp]

private lemma expDeg_triExp (x y z : ℕ) : expDeg (triExp x y z) = x + y + z := by
  simp [triExp]

private lemma monomial_triExp_eq (K : Type*) [CommSemiring K] (x y z : ℕ) :
    MvPolynomial.monomial (triExp x y z) (1 : K) =
      (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ x *
        MvPolynomial.X 1 ^ y * MvPolynomial.X 2 ^ z := by
  rw [triExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, one_mul]

private noncomputable def triGenFinset : Finset (Fin 3 →₀ ℕ) :=
  {triExp 10 0 0, triExp 0 11 0, triExp 0 0 12,
   triExp 1 4 1, triExp 1 2 3, triExp 3 1 5}

private lemma trivariateCounterexampleIdeal_eq_span_triGen (K : Type*) [CommSemiring K] :
    trivariateCounterexampleIdeal K =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        (triGenFinset : Set (Fin 3 →₀ ℕ))) := by
  rw [trivariateCounterexampleIdeal_def]
  congr 1
  ext p
  simp only [triGenFinset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨triExp 10 0 0, Or.inl rfl, by simp [monomial_triExp_eq]⟩
    · exact ⟨triExp 0 11 0, Or.inr (Or.inl rfl), by simp [monomial_triExp_eq]⟩
    · exact ⟨triExp 0 0 12, Or.inr (Or.inr (Or.inl rfl)), by simp [monomial_triExp_eq]⟩
    · exact ⟨triExp 1 4 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [monomial_triExp_eq]⟩
    · exact ⟨triExp 1 2 3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        by simp [monomial_triExp_eq]⟩
    · exact ⟨triExp 3 1 5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        by simp [monomial_triExp_eq]⟩
  · rintro ⟨_, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (by simp [monomial_triExp_eq])
    · exact Or.inr (Or.inl (by simp [monomial_triExp_eq]))
    · exact Or.inr (Or.inr (Or.inl (by simp [monomial_triExp_eq])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [monomial_triExp_eq]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [monomial_triExp_eq])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [monomial_triExp_eq])))))

private def memTriUpper (x y z : ℕ) : Prop :=
  (10 ≤ x) ∨ (11 ≤ y) ∨ (12 ≤ z) ∨
  (1 ≤ x ∧ 4 ≤ y ∧ 1 ≤ z) ∨ (1 ≤ x ∧ 2 ≤ y ∧ 3 ≤ z) ∨ (3 ≤ x ∧ 1 ≤ y ∧ 5 ≤ z)

private lemma monomial_mem_trivariate_iff {K : Type*} [Field K] (m : Fin 3 →₀ ℕ) :
    MvPolynomial.monomial m (1 : K) ∈ trivariateCounterexampleIdeal K ↔
      memTriUpper (m 0) (m 1) (m 2) := by
  classical
  rw [trivariateCounterexampleIdeal_eq_span_triGen, MvPolynomial.mem_ideal_span_monomial_image]
  simp only [triGenFinset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, memTriUpper]
  constructor
  · intro h
    obtain ⟨α, hα, hle⟩ := h m (by simp)
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa using hle 0)
    · exact Or.inr (Or.inl (by simpa using hle 1))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hle 2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using hle 0, by simpa using hle 1,
        by simpa using hle 2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using hle 0, by simpa using hle 1,
        by simpa using hle 2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa using hle 0, by simpa using hle 1,
        by simpa using hle 2⟩))))
  · intro h m' hm'
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm'
    subst hm'
    rcases h with h0 | h1 | h2 | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨triExp 10 0 0, Or.inl rfl, fun v ↦ by fin_cases v <;> simp [h0]⟩
    · exact ⟨triExp 0 11 0, Or.inr (Or.inl rfl), fun v ↦ by fin_cases v <;> simp [h1]⟩
    · exact ⟨triExp 0 0 12, Or.inr (Or.inr (Or.inl rfl)), fun v ↦ by fin_cases v <;> simp [h2]⟩
    · exact ⟨triExp 1 4 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        fun v ↦ by fin_cases v <;> simp [h0, h1, h2]⟩
    · exact ⟨triExp 1 2 3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        fun v ↦ by fin_cases v <;> simp [h0, h1, h2]⟩
    · exact ⟨triExp 3 1 5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        fun v ↦ by fin_cases v <;> simp [h0, h1, h2]⟩

private def memTriSqSmall (x y z : ℕ) : Prop :=
  (11 ≤ x ∧ 4 ≤ y ∧ 1 ≤ z) ∨ (11 ≤ x ∧ 2 ≤ y ∧ 3 ≤ z) ∨
  (1 ≤ x ∧ 15 ≤ y ∧ 1 ≤ z) ∨ (1 ≤ x ∧ 13 ≤ y ∧ 3 ≤ z) ∨
  (2 ≤ x ∧ 8 ≤ y ∧ 2 ≤ z) ∨ (2 ≤ x ∧ 6 ≤ y ∧ 4 ≤ z) ∨
  (4 ≤ x ∧ 5 ≤ y ∧ 6 ≤ z) ∨ (2 ≤ x ∧ 4 ≤ y ∧ 6 ≤ z) ∨ (4 ≤ x ∧ 3 ≤ y ∧ 8 ≤ z)

private lemma memTriSqSmall_of_mem_sq_of_sum_le {K : Type*} [Field K] {m : Fin 3 →₀ ℕ}
    (hm : MvPolynomial.monomial m (1 : K) ∈ (trivariateCounterexampleIdeal K) ^ 2)
    (hsum : m 0 + m 1 + m 2 ≤ 17) :
    memTriSqSmall (m 0) (m 1) (m 2) := by
  have hI_mon : MvPolynomial.IsMonomialIdeal (trivariateCounterexampleIdeal K) := by
    rw [trivariateCounterexampleIdeal_eq_span_triGen]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  rw [← MvPolynomial.mem_monomialUpperSet_iff] at hm
  obtain ⟨f, hf_mem, hle⟩ := (hI_mon.mem_monomialUpperSet_pow_iff (t := 2)).mp hm
  have hf0 := (monomial_mem_trivariate_iff (f 0)).mp (hf_mem 0)
  have hf1 := (monomial_mem_trivariate_iff (f 1)).mp (hf_mem 1)
  have hle0 : f 0 0 + f 1 0 ≤ m 0 := by simpa [Fin.sum_univ_two] using hle 0
  have hle1 : f 0 1 + f 1 1 ≤ m 1 := by simpa [Fin.sum_univ_two] using hle 1
  have hle2 : f 0 2 + f 1 2 ≤ m 2 := by simpa [Fin.sum_univ_two] using hle 2
  unfold memTriUpper at hf0 hf1
  unfold memTriSqSmall
  rcases hf0 with h0 | h0 | h0 | ⟨hx0, hy0, hz0⟩ | ⟨hx0, hy0, hz0⟩ | ⟨hx0, hy0, hz0⟩ <;>
    rcases hf1 with h1 | h1 | h1 | ⟨hx1, hy1, hz1⟩ | ⟨hx1, hy1, hz1⟩ | ⟨hx1, hy1, hz1⟩ <;>
    omega

/-- For the trivariate $\mathfrak{m}$-primary monomial ideal
`I = ⟨x^{10}, y^{11}, z^{12}, x y^4 z, x y^2 z^3, x^3 y z^5⟩`, we have `v(I) = 14`, `α(I) = 6`,
and `v(I^2) = 17 ≠ v(I) + α(I)`. -/
theorem vNumber_trivariateCounterexampleIdeal_sq_ne (K : Type*) [Field K] :
    let I := trivariateCounterexampleIdeal K
    IsMPrimaryMonomialIdeal I ∧
      vNumber I = 14 ∧
      minGenDegree I = 6 ∧
      vNumber (I ^ 2) = 17 ∧
      vNumber (I ^ 2) ≠ vNumber I + minGenDegree I := by
  dsimp only
  set I := trivariateCounterexampleIdeal K
  have hI_mon : MvPolynomial.IsMonomialIdeal I := by
    dsimp only [I]
    rw [trivariateCounterexampleIdeal_eq_span_triGen]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hI_mprim : IsMPrimaryMonomialIdeal I := by
    rw [isMPrimaryMonomialIdeal_iff_purePowers]
    refine ⟨hI_mon, ?_, fun v ↦ ?_⟩
    · intro htop
      have h1 : MvPolynomial.monomial (0 : Fin 3 →₀ ℕ) (1 : K) ∈ I :=
        htop ▸ Submodule.mem_top
      rw [monomial_mem_trivariate_iff] at h1
      unfold memTriUpper at h1
      simp at h1
    · fin_cases v
      · refine ⟨10, by omega, ?_⟩
        dsimp only [I]; rw [trivariateCounterexampleIdeal_def]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · refine ⟨11, by omega, ?_⟩
        dsimp only [I]; rw [trivariateCounterexampleIdeal_def]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · refine ⟨12, by omega, ?_⟩
        dsimp only [I]; rw [trivariateCounterexampleIdeal_def]
        exact Ideal.subset_span (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hmin_deg : minGenDegree I = 6 := by
    apply le_antisymm
    · have hmem : MvPolynomial.monomial (triExp 1 4 1) (1 : K) ∈ I := by
        rw [monomial_mem_trivariate_iff]; unfold memTriUpper; simp [triExp]
      exact (minGenDegree_le_of_monomial_mem hI_mon hmem).trans_eq (by simp [expDeg_triExp])
    · obtain ⟨β, hβ_deg, hβ_mem⟩ := exists_monomial_mem_of_minGenDegree hI_mon hI_mprim.ne_bot
      rw [← hβ_deg]
      rw [monomial_mem_trivariate_iff] at hβ_mem
      have hsum : expDeg β = β 0 + β 1 + β 2 := by
        simp [expDeg_def, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc]
      unfold memTriUpper at hβ_mem
      omega
  have hv1 : vNumber I = 14 := by
    apply le_antisymm
    · have hm_ass : MvPolynomial.idealOfVars (Fin 3) K ∈ I.associatedPrimes := by
        rw [hI_mprim.associatedPrimes_eq]; exact Set.mem_singleton _
      have hcol : I.colon ({MvPolynomial.monomial (triExp 2 1 11) (1 : K)} : Set _) =
          MvPolynomial.idealOfVars (Fin 3) K := by
        refine ((isMaximal_idealOfVars (Fin 3) K).eq_of_le ?_ ?_).symm
        · intro htop
          have h1 : MvPolynomial.monomial (triExp 2 1 11) (1 : K) ∈ I := by
            have h : (1 : MvPolynomial (Fin 3) K) ∈
                I.colon ({MvPolynomial.monomial (triExp 2 1 11) (1 : K)} : Set _) :=
              htop ▸ Submodule.mem_top
            rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h
            exact h
          rw [monomial_mem_trivariate_iff] at h1
          unfold memTriUpper at h1
          simp at h1
        · rw [MvPolynomial.idealOfVars, Ideal.span_le]
          rintro _ ⟨v, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul, monomial_mem_trivariate_iff]
          unfold memTriUpper
          fin_cases v <;> simp
      rw [vNumber_eq_sInf_monomial hI_mon]
      have hmem : expDeg (triExp 2 1 11) ∈ {k : ℕ | ∃ Q ∈ I.associatedPrimes,
          ∃ γ : Fin 3 →₀ ℕ, expDeg γ = k ∧
            I.colon ({MvPolynomial.monomial γ (1 : K)} : Set _) = Q} :=
        ⟨MvPolynomial.idealOfVars (Fin 3) K, hm_ass, triExp 2 1 11, rfl, hcol⟩
      exact (Nat.sInf_le hmem).trans_eq (by simp [expDeg_triExp])
    · obtain ⟨P, hP_ass, b, hb_deg, hb_col⟩ :=
        exists_monomial_colon_eq_of_vNumber hI_mon hI_mprim.ne_top
      have hP_eq : P = MvPolynomial.idealOfVars (Fin 3) K := by
        rw [hI_mprim.associatedPrimes_eq] at hP_ass
        exact Set.mem_singleton_iff.mp hP_ass
      rw [hP_eq] at hb_col
      have hb_not : ¬ memTriUpper (b 0) (b 1) (b 2) := by
        rw [← monomial_mem_trivariate_iff (K := K)]
        intro hbI
        apply (isMaximal_idealOfVars (Fin 3) K).ne_top
        rw [← hb_col, eq_top_iff]
        intro r _
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        exact I.mul_mem_left r hbI
      have hb_step : ∀ v : Fin 3, memTriUpper ((Finsupp.single v 1 + b : Fin 3 →₀ ℕ) 0)
          ((Finsupp.single v 1 + b : Fin 3 →₀ ℕ) 1)
          ((Finsupp.single v 1 + b : Fin 3 →₀ ℕ) 2) := by
        intro v
        rw [← monomial_mem_trivariate_iff (K := K)]
        have hv_col : (MvPolynomial.X v : MvPolynomial (Fin 3) K) ∈
            I.colon ({MvPolynomial.monomial b (1 : K)} : Set _) := by
          rw [hb_col, MvPolynomial.idealOfVars]
          exact Ideal.subset_span (Set.mem_range_self v)
        rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul] at hv_col
        exact hv_col
      have hs0 := hb_step 0
      have hs1 := hb_step 1
      have hs2 := hb_step 2
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        zero_add] at hs0 hs1 hs2
      have hsum : expDeg b = b 0 + b 1 + b 2 := by
        simp [expDeg_def, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc]
      unfold memTriUpper at hb_not hs0 hs1 hs2
      omega
  have hv2 : vNumber (I ^ 2) = 17 := by
    have hI2_mprim : IsMPrimaryMonomialIdeal (I ^ 2) := hI_mprim.pow (by omega)
    apply le_antisymm
    · have hm_ass : MvPolynomial.idealOfVars (Fin 3) K ∈ (I ^ 2).associatedPrimes := by
        rw [hI2_mprim.associatedPrimes_eq]; exact Set.mem_singleton _
      have hcol : (I ^ 2).colon ({MvPolynomial.monomial (triExp 1 14 2) (1 : K)} : Set _) =
          MvPolynomial.idealOfVars (Fin 3) K := by
        refine ((isMaximal_idealOfVars (Fin 3) K).eq_of_le ?_ ?_).symm
        · intro htop
          have h1 : MvPolynomial.monomial (triExp 1 14 2) (1 : K) ∈ I ^ 2 := by
            have h : (1 : MvPolynomial (Fin 3) K) ∈
                (I ^ 2).colon ({MvPolynomial.monomial (triExp 1 14 2) (1 : K)} : Set _) :=
              htop ▸ Submodule.mem_top
            rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h
            exact h
          have hsm := memTriSqSmall_of_mem_sq_of_sum_le h1 (by simp)
          unfold memTriSqSmall at hsm
          simp at hsm
        · rw [MvPolynomial.idealOfVars, Ideal.span_le]
          rintro _ ⟨v, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul, sq]
          fin_cases v
          · change MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1 + triExp 1 14 2)
              (1 : K) ∈ I * I
            have heq : MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1 + triExp 1 14 2)
                (1 : K) =
                MvPolynomial.monomial (triExp 1 4 1) 1 * MvPolynomial.monomial (triExp 1 4 1) 1 *
                  MvPolynomial.monomial (triExp 0 6 0) 1 := by
              rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
                one_mul, one_mul]
              refine congrArg (fun α ↦ MvPolynomial.monomial α (1 : K)) ?_
              ext i; fin_cases i <;> simp [triExp]
            rw [heq, mul_assoc]
            refine Ideal.mul_mem_mul ?_ (Ideal.mul_mem_right _ I ?_)
            · rw [monomial_mem_trivariate_iff]; unfold memTriUpper; simp [triExp]
            · rw [monomial_mem_trivariate_iff]; unfold memTriUpper; simp [triExp]
          · change MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 1 + triExp 1 14 2)
              (1 : K) ∈ I * I
            have heq : MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 1 + triExp 1 14 2)
                (1 : K) =
                MvPolynomial.monomial (triExp 0 11 0) 1 * MvPolynomial.monomial (triExp 1 4 1) 1 *
                  MvPolynomial.monomial (triExp 0 0 1) 1 := by
              rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
                one_mul, one_mul]
              refine congrArg (fun α ↦ MvPolynomial.monomial α (1 : K)) ?_
              ext i; fin_cases i <;> simp [triExp]
            rw [heq, mul_assoc]
            refine Ideal.mul_mem_mul ?_ (Ideal.mul_mem_right _ I ?_)
            · rw [monomial_mem_trivariate_iff]; unfold memTriUpper; simp [triExp]
            · rw [monomial_mem_trivariate_iff]; unfold memTriUpper; simp [triExp]
          · change MvPolynomial.monomial (Finsupp.single (2 : Fin 3) 1 + triExp 1 14 2)
              (1 : K) ∈ I * I
            have heq : MvPolynomial.monomial (Finsupp.single (2 : Fin 3) 1 + triExp 1 14 2)
                (1 : K) =
                MvPolynomial.monomial (triExp 0 11 0) 1 * MvPolynomial.monomial (triExp 1 2 3) 1 *
                  MvPolynomial.monomial (triExp 0 1 0) 1 := by
              rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
                one_mul, one_mul]
              refine congrArg (fun α ↦ MvPolynomial.monomial α (1 : K)) ?_
              ext i; fin_cases i <;> simp [triExp]
            rw [heq, mul_assoc]
            refine Ideal.mul_mem_mul ?_ (Ideal.mul_mem_right _ I ?_)
            · rw [monomial_mem_trivariate_iff]; unfold memTriUpper; simp [triExp]
            · rw [monomial_mem_trivariate_iff]; unfold memTriUpper; simp [triExp]
      rw [vNumber_eq_sInf_monomial hI2_mprim.1]
      have hmem : expDeg (triExp 1 14 2) ∈ {k : ℕ | ∃ Q ∈ (I ^ 2).associatedPrimes,
          ∃ γ : Fin 3 →₀ ℕ, expDeg γ = k ∧
            (I ^ 2).colon ({MvPolynomial.monomial γ (1 : K)} : Set _) = Q} :=
        ⟨MvPolynomial.idealOfVars (Fin 3) K, hm_ass, triExp 1 14 2, rfl, hcol⟩
      exact (Nat.sInf_le hmem).trans_eq (by simp [expDeg_triExp])
    · obtain ⟨P, hP_ass, b, hb_deg, hb_col⟩ :=
        exists_monomial_colon_eq_of_vNumber hI2_mprim.1 hI2_mprim.ne_top
      have hP_eq : P = MvPolynomial.idealOfVars (Fin 3) K := by
        rw [hI2_mprim.associatedPrimes_eq] at hP_ass
        exact Set.mem_singleton_iff.mp hP_ass
      rw [hP_eq] at hb_col
      have hsum : expDeg b = b 0 + b 1 + b 2 := by
        simp [expDeg_def, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc]
      by_contra! hlt
      have hb_le16 : b 0 + b 1 + b 2 ≤ 16 := by omega
      have hb_not : ¬ memTriSqSmall (b 0) (b 1) (b 2) := by
        unfold memTriSqSmall
        intro hsm
        apply (isMaximal_idealOfVars (Fin 3) K).ne_top
        rw [← hb_col, eq_top_iff]
        intro r _
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        refine (I ^ 2).mul_mem_left r ?_
        have hpair : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : ℕ},
            memTriUpper x₁ y₁ z₁ → memTriUpper x₂ y₂ z₂ →
            x₁ + x₂ ≤ b 0 → y₁ + y₂ ≤ b 1 → z₁ + z₂ ≤ b 2 →
            MvPolynomial.monomial b (1 : K) ∈ I ^ 2 := by
          intro x₁ y₁ z₁ x₂ y₂ z₂ h1 h2 hx hy hz
          have hp : MvPolynomial.monomial (triExp x₁ y₁ z₁ + triExp x₂ y₂ z₂) (1 : K) ∈
              I ^ 2 := by
            rw [← one_mul (1 : K), MvPolynomial.monomial_mul_monomial.symm, sq]
            exact Ideal.mul_mem_mul
              ((monomial_mem_trivariate_iff (triExp x₁ y₁ z₁)).mpr (by simpa [triExp] using h1))
              ((monomial_mem_trivariate_iff (triExp x₂ y₂ z₂)).mpr (by simpa [triExp] using h2))
          exact MvPolynomial.monomial_one_mem_of_le
            (fun i ↦ by fin_cases i <;> simp [triExp, hx, hy, hz]) hp
        rcases hsm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · exact hpair (x₁ := 10) (y₁ := 0) (z₁ := 0) (x₂ := 1) (y₂ := 4) (z₂ := 1)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
        · exact hpair (x₁ := 10) (y₁ := 0) (z₁ := 0) (x₂ := 1) (y₂ := 2) (z₂ := 3)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
        · exact hpair (x₁ := 0) (y₁ := 11) (z₁ := 0) (x₂ := 1) (y₂ := 4) (z₂ := 1)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
        · exact hpair (x₁ := 0) (y₁ := 11) (z₁ := 0) (x₂ := 1) (y₂ := 2) (z₂ := 3)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
        · exact hpair (x₁ := 1) (y₁ := 4) (z₁ := 1) (x₂ := 1) (y₂ := 4) (z₂ := 1)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
        · exact hpair (x₁ := 1) (y₁ := 4) (z₁ := 1) (x₂ := 1) (y₂ := 2) (z₂ := 3)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
        · exact hpair (x₁ := 1) (y₁ := 4) (z₁ := 1) (x₂ := 3) (y₂ := 1) (z₂ := 5)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
        · exact hpair (x₁ := 1) (y₁ := 2) (z₁ := 3) (x₂ := 1) (y₂ := 2) (z₂ := 3)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
        · exact hpair (x₁ := 1) (y₁ := 2) (z₁ := 3) (x₂ := 3) (y₂ := 1) (z₂ := 5)
            (by unfold memTriUpper; omega) (by unfold memTriUpper; omega) h0 h1 h2
      have hb_step : ∀ v : Fin 3, memTriSqSmall ((Finsupp.single v 1 + b : Fin 3 →₀ ℕ) 0)
          ((Finsupp.single v 1 + b : Fin 3 →₀ ℕ) 1)
          ((Finsupp.single v 1 + b : Fin 3 →₀ ℕ) 2) := by
        intro v
        have hv_col : (MvPolynomial.X v : MvPolynomial (Fin 3) K) ∈
            (I ^ 2).colon ({MvPolynomial.monomial b (1 : K)} : Set _) := by
          rw [hb_col, MvPolynomial.idealOfVars]
          exact Ideal.subset_span (Set.mem_range_self v)
        rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul] at hv_col
        refine memTriSqSmall_of_mem_sq_of_sum_le hv_col ?_
        fin_cases v <;> simp <;> omega
      have hs0 := hb_step 0
      have hs1 := hb_step 1
      have hs2 := hb_step 2
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        zero_add] at hs0 hs1 hs2
      unfold memTriSqSmall at hb_not hs0 hs1 hs2
      omega
  refine ⟨hI_mprim, hv1, hmin_deg, hv2, by omega⟩

end TrivariateCounterexample

/-! ### 2. Powers of edge ideals: Proposition 4.15, Corollary 4.16, Examples 4.8 and 4.17 -/

section EdgeIdealPowers

private lemma isMonomialIdeal_edgeIdeal {V : Type*} (K : Type*) [CommSemiring K]
    (G : SimpleGraph V) : MvPolynomial.IsMonomialIdeal (G.edgeIdeal K) := by
  rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal K G.indepLowerSet

private lemma minGenDegree_edgeIdeal_eq_two {V K : Type*} [Field K]
    {G : SimpleGraph V} (hG : G ≠ ⊥) :
    minGenDegree (G.edgeIdeal K) = 2 := by
  classical
  have hI_mon : MvPolynomial.IsMonomialIdeal (G.edgeIdeal K) := isMonomialIdeal_edgeIdeal K G
  have hex_adj : ∃ u w : V, G.Adj u w := by
    by_contra! hno
    apply hG
    ext u w
    exact ⟨fun h ↦ False.elim (hno u w h), fun h ↦ False.elim h⟩
  obtain ⟨u, w, hadj⟩ := hex_adj
  apply le_antisymm
  · have hmem : MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single w 1) (1 : K) ∈
        G.edgeIdeal K := by
      have heq : MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single w 1) (1 : K) =
          MvPolynomial.X u * MvPolynomial.X w := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [heq]
      exact SimpleGraph.mul_X_mem_edgeIdeal_of_adj K hadj
    exact (minGenDegree_le_of_monomial_mem hI_mon hmem).trans_eq (by simp)
  · obtain ⟨β, hβ_deg, hβ_mem⟩ := exists_monomial_mem_of_minGenDegree hI_mon
      (by rwa [ne_eq, SimpleGraph.edgeIdeal_eq_bot_iff])
    rw [← hβ_deg]
    have hnot_indep := (SimpleGraph.mem_edgeIdeal_iff.mp hβ_mem) β
      (by rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial]; simp [one_ne_zero])
    rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot_indep
    push Not at hnot_indep
    obtain ⟨p, hp, q, hq, hpq, _⟩ := hnot_indep
    have hp1 : 1 ≤ β p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    have hq1 : 1 ≤ β q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
    have hle : Finsupp.single p 1 + Finsupp.single q 1 ≤ β := fun v ↦ by
      by_cases hvp : v = p
      · subst hvp; simp [Finsupp.single_eq_of_ne hpq, hp1]
      · by_cases hvq : v = q
        · subst hvq; simp [Finsupp.single_eq_of_ne (Ne.symm hpq), hq1]
        · simp [Finsupp.single_eq_of_ne hvp, Finsupp.single_eq_of_ne hvq]
    exact (show expDeg (Finsupp.single p 1 + Finsupp.single q 1) = 2 by simp) ▸
      expDeg_le_expDeg_of_le hle

/-- Over `[Field K] [Finite V]`, the zero ideal `⊥` in `MvPolynomial V K` is prime and has
`v(⊥) = 0`. -/
theorem vNumber_bot (V K : Type*) [Field K] [Finite V] :
    vNumber (⊥ : Ideal (MvPolynomial V K)) = 0 := by
  have hcol : (⊥ : Ideal (MvPolynomial V K)).colon ({1} : Set (MvPolynomial V K)) = ⊥ := by
    ext r
    simp [Submodule.mem_colon_singleton]
  have hprime : (⊥ : Ideal (MvPolynomial V K)).IsPrime := by
    rw [← MvPolynomial.coordVarIdeal_empty (R := K) (ι := V)]
    exact MvPolynomial.isPrime_coordVarIdeal K ∅
  have hass : (⊥ : Ideal (MvPolynomial V K)) ∈
      (⊥ : Ideal (MvPolynomial V K)).associatedPrimes := by
    rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    exact ⟨hprime, 1, hcol.symm⟩
  have hhom : (1 : MvPolynomial V K) ∈ MvPolynomial.homogeneousSubmodule V K 0 := by
    have h0 := monomial_one_mem_homogeneousSubmodule (0 : V →₀ ℕ) (K := K)
    rwa [expDeg_zero, MvPolynomial.monomial_zero'] at h0
  apply Nat.eq_zero_of_le_zero
  rw [vNumber_def]
  exact Nat.sInf_le ⟨⊥, hass, 1, hhom, hcol⟩

/-- Linear upper bound on powers of edge ideals: for any simple graph `G` on a finite vertex set
`V` and every `n ≥ 1`, `v(I(G)^{n+1}) ≤ 2n + v(I(G))`. -/
theorem vNumber_edgeIdeal_pow_le {V K : Type*} [Field K] [Finite V]
    (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) :
    vNumber ((G.edgeIdeal K) ^ (n + 1)) ≤ 2 * n + vNumber (G.edgeIdeal K) := by
  classical
  by_cases hG : G = ⊥
  · subst hG
    have hbot : (⊥ : SimpleGraph V).edgeIdeal K = ⊥ :=
      (SimpleGraph.edgeIdeal_eq_bot_iff (G := ⊥) (R := K)).mpr rfl
    have hpow : (⊥ : Ideal (MvPolynomial V K)) ^ (n + 1) = ⊥ :=
      zero_pow (Nat.ne_of_gt (Nat.add_pos_left hn 1))
    rw [hbot, hpow, vNumber_bot]
    exact Nat.zero_le _
  set I := G.edgeIdeal K
  have hI_mon : MvPolynomial.IsMonomialIdeal I := isMonomialIdeal_edgeIdeal K G
  obtain ⟨A, ⟨hA_indep, hN_min⟩, hA_card⟩ := exists_optimal_indepSet_of_graphVNumber G
  rw [← vNumber_simpleGraph_edgeIdeal_eq_graphVNumber (K := K) G] at hA_card
  have hex_adj : ∃ u₀ w₀ : V, G.Adj u₀ w₀ := by
    by_contra! hno
    apply hG
    ext u w
    exact ⟨fun h ↦ False.elim (hno u w h), fun h ↦ False.elim h⟩
  obtain ⟨u₀, w₀, hadj₀⟩ := hex_adj
  have hu_ex : ∃ u ∈ openNeighborSet G A, True := by
    rcases hN_min.isVertexCover hadj₀ with hu₀ | hw₀
    · exact ⟨u₀, hu₀, trivial⟩
    · exact ⟨w₀, hw₀, trivial⟩
  obtain ⟨u, ⟨w, hwA, hadj_uw⟩, _⟩ := hu_ex
  let N : Set V := openNeighborSet G A
  let P : Ideal (MvPolynomial V K) := MvPolynomial.coordVarIdeal K N
  let A_fin : Finset V := (Set.toFinite A).toFinset
  let N_fin : Finset V := (Set.toFinite N).toFinset
  have hA_coe : (A_fin : Set V) = A := Set.Finite.coe_toFinset _
  have hN_coe : (N_fin : Set V) = N := Set.Finite.coe_toFinset _
  have hdisj : ∀ x ∈ N, x ∉ A := by
    rintro x ⟨a, haA, hadj⟩ hxA
    exact hA_indep hxA haA (G.ne_of_adj hadj) hadj
  have hw_notN : w ∉ N := fun hwN ↦ hdisj w hwN hwA
  let e : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single w 1
  let a_exp : V →₀ ℕ := ∑ v ∈ A_fin, Finsupp.single v 1
  let γ : V →₀ ℕ := n • e + a_exp
  have hcol : (I ^ (n + 1)).colon ({MvPolynomial.monomial γ (1 : K)} : Set _) = P := by
    apply le_antisymm
    · have hcol_mon : MvPolynomial.IsMonomialIdeal
          ((I ^ (n + 1)).colon ({MvPolynomial.monomial γ (1 : K)} : Set _)) :=
        (hI_mon.pow (n + 1)).isMonomialIdeal_colon_singleton_monomial γ
      intro p hp
      rw [MvPolynomial.as_sum p]
      refine P.sum_mem fun m hm ↦ ?_
      have hm_col : MvPolynomial.monomial m (1 : K) ∈
          (I ^ (n + 1)).colon ({MvPolynomial.monomial γ (1 : K)} : Set _) :=
        hcol_mon.mem_iff.mp hp m hm
      rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
        one_mul, ← MvPolynomial.mem_monomialUpperSet_iff] at hm_col
      obtain ⟨f, hf_mem, hsum_le⟩ :=
        (hI_mon.mem_monomialUpperSet_pow_iff (t := n + 1)).mp hm_col
      have hex_mN : ∃ x ∈ N, 1 ≤ m x := by
        by_contra! hall_zero
        have hmN : ∀ x ∈ N_fin, m x = 0 := fun x hx ↦
          Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (hall_zero x (hN_coe ▸ Finset.mem_coe.mpr hx)))
        have haN : ∀ x ∈ N_fin, a_exp x = 0 := by
          intro x hx
          have hx_notA : x ∉ A_fin := fun hxA ↦
            hdisj x (hN_coe ▸ Finset.mem_coe.mpr hx) (hA_coe ▸ Finset.mem_coe.mpr hxA)
          have hsum : a_exp x = ∑ v ∈ A_fin, (Finsupp.single v (1 : ℕ)) x :=
            map_sum (Finsupp.lapply x : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ A_fin
          rw [hsum]
          exact Finset.sum_eq_zero fun v hv ↦
            Finsupp.single_eq_of_ne fun hxv : x = v ↦ hx_notA (hxv ▸ hv)
        have heN : (∑ x ∈ N_fin, e x) = 1 := by
          have huN_fin : u ∈ N_fin := (Set.Finite.mem_toFinset _).mpr ⟨w, hwA, hadj_uw⟩
          have hw_notN_fin : w ∉ N_fin := fun hw ↦ hw_notN (hN_coe ▸ Finset.mem_coe.mpr hw)
          simp only [e, Finsupp.add_apply, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single u (fun _ _ hxu ↦ Finsupp.single_eq_of_ne hxu)
              (fun h ↦ absurd huN_fin h), Finsupp.single_eq_same,
            Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne
              fun hxw : x = w ↦ hw_notN_fin (hxw ▸ hx), add_zero]
        have hW_rhs : (∑ x ∈ N_fin, (m + γ) x) = n := by
          simp only [γ, Finsupp.add_apply, Finsupp.nsmul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_eq_zero hmN, Finset.sum_eq_zero haN, heN]
          ring
        have hW_each : ∀ j : Fin (n + 1), 1 ≤ ∑ x ∈ N_fin, f j x := by
          intro j
          have hnot_indep := (SimpleGraph.mem_edgeIdeal_iff.mp (hf_mem j)) (f j) (by simp)
          rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot_indep
          push Not at hnot_indep
          obtain ⟨p', hp', q', hq', _, hadj_pq⟩ := hnot_indep
          rcases hN_min.isVertexCover hadj_pq with hpN | hqN
          · exact (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp')).trans
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                ((Set.Finite.mem_toFinset _).mpr hpN))
          · exact (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq')).trans
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                ((Set.Finite.mem_toFinset _).mpr hqN))
        have hW_lhs : n + 1 ≤ ∑ x ∈ N_fin, (∑ j : Fin (n + 1), f j) x := by
          have h1 : ∀ x ∈ N_fin, (∑ j : Fin (n + 1), f j) x = ∑ j : Fin (n + 1), f j x :=
            fun x _ ↦ map_sum (Finsupp.lapply x : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          calc n + 1 = ∑ _j : Fin (n + 1), 1 := by simp
            _ ≤ ∑ j : Fin (n + 1), ∑ x ∈ N_fin, f j x :=
              Finset.sum_le_sum fun j _ ↦ hW_each j
        have hW_le : ∑ x ∈ N_fin, (∑ j : Fin (n + 1), f j) x ≤ ∑ x ∈ N_fin, (m + γ) x :=
          Finset.sum_le_sum fun x _ ↦ hsum_le x
        omega
      obtain ⟨x, hxN, hx1⟩ := hex_mN
      have hm_P : MvPolynomial.monomial m (1 : K) ∈ P := by
        refine MvPolynomial.monomial_one_mem_of_le (Finsupp.single_le_iff.mpr hx1) ?_
        dsimp only [P]
        rw [← MvPolynomial.X, MvPolynomial.coordVarIdeal_def]
        exact Ideal.subset_span ⟨x, hxN, rfl⟩
      have heq : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m (1 : K) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [heq]
      exact P.mul_mem_left _ hm_P
    · dsimp only [P]
      rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨x, ⟨a, haA, hadj_xa⟩, rfl⟩
      have ha_fin : a ∈ A_fin := (Set.Finite.mem_toFinset _).mpr haA
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
      have ha_le : Finsupp.single a 1 ≤ a_exp := by
        rw [Finsupp.single_le_iff]
        have hsum : a_exp a = ∑ v ∈ A_fin, (Finsupp.single v (1 : ℕ)) a :=
          map_sum (Finsupp.lapply a : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ A_fin
        rw [hsum, Finset.sum_eq_single a (fun _ _ hva ↦ Finsupp.single_eq_of_ne hva.symm)
          (fun h ↦ absurd ha_fin h), Finsupp.single_eq_same]
      obtain ⟨a_rem, ha_eq⟩ := exists_add_of_le ha_le
      have hmul : MvPolynomial.monomial (Finsupp.single x 1 + γ) (1 : K) =
          (MvPolynomial.X x * MvPolynomial.X a) *
            (MvPolynomial.X u * MvPolynomial.X w) ^ n *
            MvPolynomial.monomial a_rem 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.monomial_pow, one_pow,
          MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.monomial_mul_monomial, one_mul]
        congr 1; simp only [γ, e, ha_eq]; abel_nf
      rw [hmul, pow_succ']
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul
        (SimpleGraph.mul_X_mem_edgeIdeal_of_adj K hadj_xa)
        (Ideal.pow_mem_pow (SimpleGraph.mul_X_mem_edgeIdeal_of_adj K hadj_uw) n))
  have hP_ass : P ∈ (I ^ (n + 1)).associatedPrimes := by
    rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    exact ⟨MvPolynomial.isPrime_coordVarIdeal K N, MvPolynomial.monomial γ 1, hcol.symm⟩
  rw [vNumber_eq_sInf_monomial (hI_mon.pow (n + 1))]
  have hmem : expDeg γ ∈ {k : ℕ | ∃ Q ∈ (I ^ (n + 1)).associatedPrimes,
      ∃ α : V →₀ ℕ, expDeg α = k ∧
        (I ^ (n + 1)).colon ({MvPolynomial.monomial α (1 : K)} : Set _) = Q} :=
    ⟨P, hP_ass, γ, rfl, hcol⟩
  refine (Nat.sInf_le hmem).trans_eq ?_
  have he_deg : expDeg e = 2 := by simp [e]
  have ha_deg : expDeg a_exp = vNumber I := by
    rw [expDeg_finset_sum_single_one, ← Set.ncard_coe_finset, hA_coe, hA_card]
  simp only [γ, expDeg_add, expDeg_nsmul, he_deg, ha_deg]
  ring

/-- Exact linear growth for powers of edge ideals with `v(I(G)) = 1`: for any simple graph `G` on
a finite vertex set `V` with `v(I(G)) = 1`, `v(I(G)^{n+1}) = 2n + 1` for all `n ≥ 1`. -/
theorem vNumber_edgeIdeal_pow_eq_of_vNumber_eq_one {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hv : vNumber (G.edgeIdeal K) = 1) {n : ℕ} (hn : 1 ≤ n) :
    vNumber ((G.edgeIdeal K) ^ (n + 1)) = 2 * n + 1 := by
  have hG : G ≠ ⊥ := by
    rintro rfl
    have hbot : (⊥ : SimpleGraph V).edgeIdeal K = ⊥ :=
      (SimpleGraph.edgeIdeal_eq_bot_iff (G := ⊥) (R := K)).mpr rfl
    rw [hbot, vNumber_bot] at hv
    exact Nat.zero_ne_one hv
  have hup := vNumber_edgeIdeal_pow_le (K := K) G hn
  rw [hv] at hup
  have hI_mon : MvPolynomial.IsMonomialIdeal (G.edgeIdeal K) := isMonomialIdeal_edgeIdeal K G
  have hI0 : G.edgeIdeal K ≠ ⊥ := by rwa [ne_eq, SimpleGraph.edgeIdeal_eq_bot_iff]
  have hlow := minGenDegree_sub_one_le_vNumber (hI_mon.pow (n + 1))
    (pow_ne_zero (n + 1) hI0) (by
      intro htop
      exact (G.edgeIdeal_ne_top K) (top_le_iff.mp (htop ▸ Ideal.pow_le_self (by omega))))
  rw [minGenDegree_pow hI_mon hI0 (n + 1), minGenDegree_edgeIdeal_eq_two hG] at hlow
  omega

private def cycleGraph5Aug : SimpleGraph (Fin 5) where
  Adj u v := (SimpleGraph.cycleGraph 5).Adj u v ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (SimpleGraph.cycleGraph 5).loopless.irrefl u h
    · exact absurd h (by decide)
    · exact absurd h (by decide)⟩

private instance : DecidableRel cycleGraph5Aug.Adj := fun u v ↦
  inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 5).Adj u v ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)))

private lemma cycleGraph5_mem_graphVSet :
    ({0, 2} : Set (Fin 5)) ∈ graphVSet (SimpleGraph.cycleGraph 5) ∧
      Set.ncard ({0, 2} : Set (Fin 5)) = 2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv huv hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact absurd hadj (by decide)
    · exact absurd hadj (by decide)
    · exact huv rfl
  · have hN_eq : openNeighborSet (SimpleGraph.cycleGraph 5) {0, 2} = {1, 3, 4} := by
      ext x
      simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        exists_eq_or_imp, exists_eq_left]
      fin_cases x <;> decide
    rw [hN_eq, SimpleGraph.isMinimalVertexCover_iff]
    refine ⟨fun u v hadj ↦ ?_, fun D hD hDsub x hx ↦ ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
    · rcases hx with rfl | rfl | rfl
      · by_contra h1; rcases hD (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1) with h0 | h1'
        · exact absurd (hDsub h0) (by simp)
        · exact h1 h1'
      · by_contra h3; rcases hD (by decide : (SimpleGraph.cycleGraph 5).Adj 2 3) with h2 | h3'
        · exact absurd (hDsub h2) (by simp)
        · exact h3 h3'
      · by_contra h4; rcases hD (by decide : (SimpleGraph.cycleGraph 5).Adj 4 0) with h4' | h0
        · exact h4 h4'
        · exact absurd (hDsub h0) (by simp)
  · have h : ({0, 2} : Set (Fin 5)) = ({0, 2} : Finset (Fin 5)) := by ext x; simp
    rw [h, Set.ncard_coe_finset]; decide

private lemma cycleGraph5Aug_mem_graphVSet :
    ({2} : Set (Fin 5)) ∈ graphVSet cycleGraph5Aug ∧ Set.ncard ({2} : Set (Fin 5)) = 1 := by
  refine ⟨⟨by simp, ?_⟩, by simp⟩
  have hN_eq : openNeighborSet cycleGraph5Aug {2} = {1, 3, 4} := by
    ext x
    simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_left]
    fin_cases x <;> decide
  rw [hN_eq, SimpleGraph.isMinimalVertexCover_iff]
  refine ⟨fun u v hadj ↦ ?_, fun D hD hDsub x hx ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · rcases hx with rfl | rfl | rfl
    · by_contra h1; rcases hD (Or.inl (by decide) : cycleGraph5Aug.Adj 0 1) with h0 | h1'
      · exact absurd (hDsub h0) (by simp)
      · exact h1 h1'
    · by_contra h3; rcases hD (Or.inl (by decide) : cycleGraph5Aug.Adj 2 3) with h2 | h3'
      · exact absurd (hDsub h2) (by simp)
      · exact h3 h3'
    · by_contra h4; rcases hD (Or.inl (by decide) : cycleGraph5Aug.Adj 4 0) with h4' | h0
      · exact h4 h4'
      · exact absurd (hDsub h0) (by simp)

/-- Exact $v$-numbers for powers of the edge ideal of `C_5`: `v(I(C_5)) = 2`,
`v(I(C_5)^{n+1} : (x_0 x_1)^n) = 1`, and `v(I(C_5)^{n+1}) = 2n + 1` for all `n ≥ 1`. -/
theorem vNumber_cycleGraph_five_edgeIdeal_pow (K : Type*) [Field K] :
    let I : Ideal (MvPolynomial (Fin 5) K) := (SimpleGraph.cycleGraph 5).edgeIdeal K
    vNumber I = 2 ∧
      (∀ n ≥ 1,
        vNumber ((I ^ (n + 1)).colon
          ({((MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K) *
            MvPolynomial.X 1) ^ n} : Set (MvPolynomial (Fin 5) K))) = 1) ∧
      (∀ n ≥ 1, vNumber (I ^ (n + 1)) = 2 * n + 1) := by
  classical
  dsimp only
  set I : Ideal (MvPolynomial (Fin 5) K) := (SimpleGraph.cycleGraph 5).edgeIdeal K
  have hG_ne : SimpleGraph.cycleGraph 5 ≠ ⊥ := by
    intro hbot
    have h : (SimpleGraph.cycleGraph 5).Adj 0 1 := by decide
    rw [hbot] at h
    exact h
  have hI_mon : MvPolynomial.IsMonomialIdeal I :=
    isMonomialIdeal_edgeIdeal K (SimpleGraph.cycleGraph 5)
  have hI0 : I ≠ ⊥ := by rwa [ne_eq, SimpleGraph.edgeIdeal_eq_bot_iff]
  have hv_I : vNumber I = 2 := by
    rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, graphVNumber_def]
    obtain ⟨hmem, hcard⟩ := cycleGraph5_mem_graphVSet
    refine le_antisymm (Nat.sInf_le ⟨{0, 2}, hmem, hcard⟩) (le_csInf ⟨2, {0, 2}, hmem, hcard⟩ ?_)
    rintro k ⟨A, ⟨_, hN_min⟩, rfl⟩
    by_contra! hlt
    have hle1 : Set.ncard A ≤ 1 := by omega
    rw [Set.ncard_le_one_iff_eq] at hle1
    rcases hle1 with rfl | ⟨v, rfl⟩
    · have hcov := hN_min.isVertexCover (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1)
      simp [openNeighborSet_def] at hcov
    · fin_cases v
      · have h := hN_min.isVertexCover (by decide : (SimpleGraph.cycleGraph 5).Adj 2 3)
        simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          exists_eq_left] at h
        revert h; decide
      · have h := hN_min.isVertexCover (by decide : (SimpleGraph.cycleGraph 5).Adj 3 4)
        simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          exists_eq_left] at h
        revert h; decide
      · have h := hN_min.isVertexCover (by decide : (SimpleGraph.cycleGraph 5).Adj 4 0)
        simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          exists_eq_left] at h
        revert h; decide
      · have h := hN_min.isVertexCover (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1)
        simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          exists_eq_left] at h
        revert h; decide
      · have h := hN_min.isVertexCover (by decide : (SimpleGraph.cycleGraph 5).Adj 1 2)
        simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          exists_eq_left] at h
        revert h; decide
  let e01 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have he_pow : ∀ n : ℕ, ((MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K) *
      MvPolynomial.X 1) ^ n = MvPolynomial.monomial (n • e01) 1 := fun n ↦ by
    have he : (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K) * MvPolynomial.X 1 =
        MvPolynomial.monomial e01 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [he, MvPolynomial.monomial_pow, one_pow]
  have hcol_eq : ∀ n ≥ 1,
      (I ^ (n + 1)).colon
        ({((MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K) *
          MvPolynomial.X 1) ^ n} : Set (MvPolynomial (Fin 5) K)) =
        cycleGraph5Aug.edgeIdeal K := by
    intro n hn
    rw [he_pow n]
    apply le_antisymm
    · have hcol_mon : MvPolynomial.IsMonomialIdeal
          ((I ^ (n + 1)).colon ({MvPolynomial.monomial (n • e01) (1 : K)} : Set _)) :=
        (hI_mon.pow (n + 1)).isMonomialIdeal_colon_singleton_monomial _
      intro p hp
      rw [MvPolynomial.as_sum p]
      refine (cycleGraph5Aug.edgeIdeal K).sum_mem fun m hm ↦ ?_
      have hm_col : MvPolynomial.monomial m (1 : K) ∈
          (I ^ (n + 1)).colon ({MvPolynomial.monomial (n • e01) (1 : K)} : Set _) :=
        hcol_mon.mem_iff.mp hp m hm
      rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
        one_mul, ← MvPolynomial.mem_monomialUpperSet_iff] at hm_col
      obtain ⟨f, hf_mem, hsum_le⟩ :=
        (hI_mon.mem_monomialUpperSet_pow_iff (t := n + 1)).mp hm_col
      have hm_in : MvPolynomial.monomial m (1 : K) ∈ cycleGraph5Aug.edgeIdeal K := by
        rw [SimpleGraph.mem_edgeIdeal_iff]
        intro d hd
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hd
        subst d
        intro hindep
        have hex_edge : ∀ j : Fin (n + 1),
            ∃ u v : Fin 5, (SimpleGraph.cycleGraph 5).Adj u v ∧ 1 ≤ f j u ∧ 1 ≤ f j v := by
          intro j
          have hnot := (SimpleGraph.mem_edgeIdeal_iff.mp (hf_mem j)) (f j) (by simp)
          rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot
          push Not at hnot
          obtain ⟨u, hu, v, hv, _, hadj⟩ := hnot
          exact ⟨u, v, hadj, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu),
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)⟩
        choose u v hadj_uv hu1 hv1 using hex_edge
        have hnot_adj' : ∀ a b : Fin 5, cycleGraph5Aug.Adj a b → m a = 0 ∨ m b = 0 := by
          intro a b hadj'; by_contra! hboth
          exact hindep (Finsupp.mem_support_iff.mpr hboth.1)
            (Finsupp.mem_support_iff.mpr hboth.2) hadj'.ne hadj'
        have h01 := hnot_adj' 0 1 (Or.inl (by decide))
        have h12 := hnot_adj' 1 2 (Or.inl (by decide))
        have h23 := hnot_adj' 2 3 (Or.inl (by decide))
        have h34 := hnot_adj' 3 4 (Or.inl (by decide))
        have h40 := hnot_adj' 4 0 (Or.inl (by decide))
        have h24 := hnot_adj' 2 4 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hcoord : ∀ (j : Fin (n + 1)) (i : Fin 5), f j i ≤ (m + n • e01) i := fun j i ↦
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
            (by simpa using hsum_le i)
        have hzero_of :
            ∀ (j : Fin (n + 1)) (i : Fin 5), i ≠ 0 → i ≠ 1 → m i = 0 → f j i = 0 := by
          intro j i hi0 hi1 hmi
          have hle := hcoord j i
          simp only [e01, Finsupp.add_apply, Finsupp.nsmul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne hi0, Finsupp.single_eq_of_ne hi1,
            hmi, add_zero, mul_zero] at hle
          omega
        have hedge_dichot : ∀ j : Fin (n + 1),
            (f j 3 = 0 ∧ f j 4 = 0 → 1 ≤ f j 1) ∧
            (f j 2 = 0 ∧ f j 4 = 0 → 1 ≤ f j 0 ∧ 1 ≤ f j 1) ∧
            (f j 2 = 0 ∧ f j 3 = 0 → 1 ≤ f j 0) := by
          intro j
          have hadj := hadj_uv j; have h1 := hu1 j; have h2 := hv1 j
          generalize u j = uj, v j = vj at hadj h1 h2
          have hmk0 : (⟨0, by decide⟩ : Fin 5) = 0 := rfl
          have hmk1 : (⟨1, by decide⟩ : Fin 5) = 1 := rfl
          have hmk2 : (⟨2, by decide⟩ : Fin 5) = 2 := rfl
          have hmk3 : (⟨3, by decide⟩ : Fin 5) = 3 := rfl
          have hmk4 : (⟨4, by decide⟩ : Fin 5) = 4 := rfl
          fin_cases uj <;> fin_cases vj <;>
            simp only [hmk0, hmk1, hmk2, hmk3, hmk4] at hadj h1 h2 <;>
            first | exact absurd hadj (by decide) | omega
        have hcontr1 : (∀ j : Fin (n + 1), 1 ≤ f j 1) → m 1 = 0 → False := by
          intro hall1 hm1
          have hle1 := hsum_le 1
          have h1 : (∑ j : Fin (n + 1), f j) 1 = ∑ j : Fin (n + 1), f j 1 :=
            map_sum (Finsupp.lapply 1 : (Fin 5 →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
          have hsum1 : n + 1 ≤ ∑ j : Fin (n + 1), f j 1 :=
            (by simp : n + 1 = ∑ _j : Fin (n + 1), 1).trans_le
              (Finset.sum_le_sum fun j _ ↦ hall1 j)
          rw [h1] at hle1
          simp only [e01, Finsupp.add_apply, Finsupp.nsmul_apply, smul_eq_mul,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 0),
            hm1, zero_add, mul_one] at hle1
          omega
        have hcontr0 : (∀ j : Fin (n + 1), 1 ≤ f j 0) → m 0 = 0 → False := by
          intro hall0 hm0
          have hle0 := hsum_le 0
          have h0 : (∑ j : Fin (n + 1), f j) 0 = ∑ j : Fin (n + 1), f j 0 :=
            map_sum (Finsupp.lapply 0 : (Fin 5 →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
          have hsum0 : n + 1 ≤ ∑ j : Fin (n + 1), f j 0 :=
            (by simp : n + 1 = ∑ _j : Fin (n + 1), 1).trans_le
              (Finset.sum_le_sum fun j _ ↦ hall0 j)
          rw [h0] at hle0
          simp only [e01, Finsupp.add_apply, Finsupp.nsmul_apply, smul_eq_mul,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 1),
            hm0, zero_add, add_zero, mul_one] at hle0
          omega
        by_cases hm2 : m 2 = 0
        · by_cases hm4 : m 4 = 0
          · have hall01 : ∀ j : Fin (n + 1), 1 ≤ f j 0 ∧ 1 ≤ f j 1 := fun j ↦
              (hedge_dichot j).2.1 ⟨hzero_of j 2 (by decide) (by decide) hm2,
                hzero_of j 4 (by decide) (by decide) hm4⟩
            rcases h01 with hm0 | hm1
            · exact hcontr0 (fun j ↦ (hall01 j).1) hm0
            · exact hcontr1 (fun j ↦ (hall01 j).2) hm1
          · have hm0 : m 0 = 0 := Or.resolve_left h40 hm4
            have hm3 : m 3 = 0 := Or.resolve_right h34 hm4
            exact hcontr0 (fun j ↦ (hedge_dichot j).2.2
              ⟨hzero_of j 2 (by decide) (by decide) hm2,
               hzero_of j 3 (by decide) (by decide) hm3⟩) hm0
        · have hm1 : m 1 = 0 := Or.resolve_right h12 hm2
          have hm3 : m 3 = 0 := Or.resolve_left h23 hm2
          have hm4 : m 4 = 0 := Or.resolve_left h24 hm2
          exact hcontr1 (fun j ↦ (hedge_dichot j).1
            ⟨hzero_of j 3 (by decide) (by decide) hm3,
             hzero_of j 4 (by decide) (by decide) hm4⟩) hm1
      have heq : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m (1 : K) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [heq]
      exact (cycleGraph5Aug.edgeIdeal K).mul_mem_left _ hm_in
    · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
      rintro _ ⟨u, v, hadj', rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, ← he_pow n]
      have h24 : ∀ k : ℕ, (MvPolynomial.X (2 : Fin 5) * MvPolynomial.X 4 :
          MvPolynomial (Fin 5) K) * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ (k + 1) ∈
          I ^ (k + 1 + 1) := by
        intro k
        have hmul : (MvPolynomial.X (2 : Fin 5) * MvPolynomial.X 4 : MvPolynomial (Fin 5) K) *
            (MvPolynomial.X 0 * MvPolynomial.X 1) ^ (k + 1) =
            ((MvPolynomial.X 4 * MvPolynomial.X 0) * (MvPolynomial.X 1 * MvPolynomial.X 2)) *
              (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k := by rw [pow_succ']; ring
        rw [hmul, show k + 1 + 1 = 2 + k from by omega, pow_add, sq]
        have h40' : (MvPolynomial.X (4 : Fin 5) : MvPolynomial (Fin 5) K) * MvPolynomial.X 0 ∈ I :=
          SimpleGraph.mul_X_mem_edgeIdeal_of_adj K (by decide : (SimpleGraph.cycleGraph 5).Adj 4 0)
        have h12' : (MvPolynomial.X (1 : Fin 5) : MvPolynomial (Fin 5) K) * MvPolynomial.X 2 ∈ I :=
          SimpleGraph.mul_X_mem_edgeIdeal_of_adj K (by decide : (SimpleGraph.cycleGraph 5).Adj 1 2)
        have h01' : (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K) * MvPolynomial.X 1 ∈ I :=
          SimpleGraph.mul_X_mem_edgeIdeal_of_adj K (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1)
        exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h40' h12') (Ideal.pow_mem_pow h01' k)
      rcases hadj' with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h01' : (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K) * MvPolynomial.X 1 ∈ I :=
          SimpleGraph.mul_X_mem_edgeIdeal_of_adj K (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1)
        rw [pow_succ']
        exact Ideal.mul_mem_mul (SimpleGraph.mul_X_mem_edgeIdeal_of_adj K hadj)
          (Ideal.pow_mem_pow h01' n)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact h24 k
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [mul_comm (MvPolynomial.X 4)]
        exact h24 k
  have hv_col : ∀ n ≥ 1,
      vNumber ((I ^ (n + 1)).colon
        ({((MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K) *
          MvPolynomial.X 1) ^ n} : Set (MvPolynomial (Fin 5) K))) = 1 := by
    intro n hn
    rw [hcol_eq n hn, vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, graphVNumber_def]
    obtain ⟨hmem, hcard⟩ := cycleGraph5Aug_mem_graphVSet
    refine le_antisymm (Nat.sInf_le ⟨{2}, hmem, hcard⟩) (le_csInf ⟨1, {2}, hmem, hcard⟩ ?_)
    rintro k ⟨A, ⟨_, hN_min⟩, rfl⟩
    by_contra! hlt
    have hA0 : A = ∅ := (Set.ncard_eq_zero (s := A)).mp (by omega)
    subst hA0
    have hcov := hN_min.isVertexCover (Or.inl (by decide) : cycleGraph5Aug.Adj 0 1)
    simp [openNeighborSet_def] at hcov
  refine ⟨hv_I, hv_col, fun n hn ↦ ?_⟩
  have hnot_mem : ((MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K) *
      MvPolynomial.X 1) ^ n ∉ I ^ (n + 1) := by
    rw [he_pow n]
    intro hmem
    have hle := minGenDegree_le_of_monomial_mem (hI_mon.pow (n + 1)) hmem
    rw [minGenDegree_pow hI_mon hI0 (n + 1), minGenDegree_edgeIdeal_eq_two hG_ne] at hle
    simp [e01] at hle; omega
  have hup := vNumber_le_vNumber_colon_add_deg (hI_mon.pow (n + 1)) (by rwa [← he_pow n])
  rw [← he_pow n, hv_col n hn] at hup
  simp [e01] at hup
  have hlow := minGenDegree_sub_one_le_vNumber (hI_mon.pow (n + 1))
    (pow_ne_zero (n + 1) hI0) (by
      intro htop
      exact ((SimpleGraph.cycleGraph 5).edgeIdeal_ne_top K)
        (top_le_iff.mp (htop ▸ Ideal.pow_le_self (by omega))))
  rw [minGenDegree_pow hI_mon hI0 (n + 1), minGenDegree_edgeIdeal_eq_two hG_ne] at hlow
  omega

private lemma pathGraph5_mem_graphVSet :
    ({2} : Set (Fin 5)) ∈ graphVSet (SimpleGraph.pathGraph 5) ∧
      Set.ncard ({2} : Set (Fin 5)) = 1 := by
  refine ⟨⟨by simp, ?_⟩, by simp⟩
  have hN_eq : openNeighborSet (SimpleGraph.pathGraph 5) {2} = {1, 3} := by
    ext x
    simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_left]
    fin_cases x <;> decide
  rw [hN_eq, SimpleGraph.isMinimalVertexCover_iff]
  refine ⟨fun u v hadj ↦ ?_, fun D hD hDsub x hx ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · rcases hx with rfl | rfl
    · by_contra h1; rcases hD (by decide : (SimpleGraph.pathGraph 5).Adj 0 1) with h0 | h1'
      · exact absurd (hDsub h0) (by simp)
      · exact h1 h1'
    · by_contra h3; rcases hD (by decide : (SimpleGraph.pathGraph 5).Adj 3 4) with h3' | h4
      · exact h3 h3'
      · exact absurd (hDsub h4) (by simp)

/-- Exact $v$-numbers for powers of the edge ideal of `P_5`: `v(I(P_5)) = 1` and
`v(I(P_5)^{n+1}) = 2n + 1` for all `n ≥ 1`. -/
theorem vNumber_pathGraph_five_edgeIdeal_pow (K : Type*) [Field K] :
    let G := SimpleGraph.pathGraph 5
    vNumber (G.edgeIdeal K) = 1 ∧
      ∀ n ≥ 1, vNumber ((G.edgeIdeal K) ^ (n + 1)) = 2 * n + 1 := by
  dsimp only
  have hv_1 : vNumber ((SimpleGraph.pathGraph 5).edgeIdeal K) = 1 := by
    rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, graphVNumber_def]
    obtain ⟨hmem, hcard⟩ := pathGraph5_mem_graphVSet
    refine le_antisymm (Nat.sInf_le ⟨{2}, hmem, hcard⟩) (le_csInf ⟨1, {2}, hmem, hcard⟩ ?_)
    rintro k ⟨A, ⟨_, hN_min⟩, rfl⟩
    by_contra! hlt
    have hA0 : A = ∅ := (Set.ncard_eq_zero (s := A)).mp (by omega)
    subst hA0
    have hcov := hN_min.isVertexCover (by decide : (SimpleGraph.pathGraph 5).Adj 0 1)
    simp [openNeighborSet_def] at hcov
  exact ⟨hv_1, fun n hn ↦ vNumber_edgeIdeal_pow_eq_of_vNumber_eq_one hv_1 hn⟩

end EdgeIdealPowers

end Papers.arxiv_2308_08604
