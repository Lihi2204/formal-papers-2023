module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14141.BalancedBipartiteSearch
public import Papers.arxiv_2310_14141.HadamardDesignWitness

/-!
# Specializations, Source Discrepancies, and Design Witnesses for Bipartite Search

Formalizes the `d = 0` and Case 1 (`m = d = 1`) specializations, the complete-bipartite
combinatorial bound `m ≤ λ_2`, the universal `Θ(√(v / m))` runtime bounds, rigorous refutations of
the printed Section 3.2 formulas (`sn-article.tex:345–508`), and concrete symmetric-design
witnesses (`Fin 4` `2-(4, 3, 2)`, Fano `2-(7, 3, 1)`, Hadamard `2-(15, 7, 3)`, and Sylvester
`2-(31, 15, 7)`) of Lugão and Portugal (arXiv:2310.14141v1) under standard Lean axioms.

## Main declarations

- **Specializations & runtime scaling**: `bipartiteLeading_d_zero`, `bipartiteLeading_case1`,
  `card_le_designPairCount_of_complete_bipartite`, `bipartiteTime_ge_universal`,
  `bipartiteTime_le_of_eight_mul_le`.
- **Printed formulas & discrepancies**: `printedCase1SumOne`, `printedCase1SumTwo`,
  `printedCase2SumOne`, `printedCase2SumTwo`, `printedBipartiteGamma`, `printedBipartiteSuccProb`,
  `secularSumOne_inl_inr_lt_printedCase1`, `printedCase2SumOne_lt_secularSumOne_inl_inr`,
  `secularSumTwo_inl_inr_lt_printedCase1`, `printedCase2SumTwo_lt_secularSumTwo_inl_inr`,
  `printedBipartiteGamma_sub_bipartiteGamma_eq`, `bipartiteGamma_vs_printed_cases`,
  `one_lt_printedBipartiteSuccProb_one`, `one_lt_printedBipartiteSuccProb`,
  `printedBipartiteSuccProb_four_one_eq`, `searchSuccessProb_lt_printedBipartiteSuccProb_one`.
- **Concrete witnesses & obstructions**: `exists_balancedBipartiteRegular_singleton`,
  `balancedBipartiteRegular_finFour_witnesses`, `hadamardFifteen_bipartite_search_witness`,
  `sylvesterThree_complete_bipartite_witness`, `fano_no_two_two_complete_bipartite`.

## Source correspondence

Corresponds to Section 3.2 (`sn-article.tex:337–509`) of
`sn-article.tex`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_14141

open scoped Finset Matrix ComplexConjugate

private lemma sym_design_facts {V : Type*} [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    2 ≤ k ∧ 3 ≤ v ∧ 0 < (k : ℝ) ∧ 0 < (v : ℝ) ∧
      0 ≤ (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ) ∧
      0 < Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) ∧
      0 < (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ) ∧
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) < (k : ℝ) := by
  obtain ⟨hk2, hv3⟩ := symmetric_two_le_blockSize ht htv hB hsym
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hlt := (symmetric_pairCount_pos_and_lt ht htv hB hsym).2
  have hsq := symmetric_sq_sub_eq ht htv hB hsym
  have hdiff : 0 < (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ) := by
    rw [hr]; exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
  exact ⟨hk2, hv3, Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr (by omega), hdiff.le,
    Real.sqrt_pos.mpr hdiff, by linarith [hsq.2.1], hsq.2.2⟩

section SpecializationsAndBounds

/-- Non-adjacent (`d = 0`) specialization: `p_succ = k / (k + 1)` and
`t_opt = π √(k + 1) / (2 √(m k)) √v`. -/
theorem bipartiteLeading_d_zero {v k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    bipartiteLeadingProb k 0 = (k : ℝ) / ((k : ℝ) + 1) ∧
      bipartiteLeadingTime v k m 0 =
        Real.pi * Real.sqrt ((k : ℝ) + 1) / (2 * Real.sqrt ((m : ℝ) * (k : ℝ))) *
          Real.sqrt (v : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨by rw [bipartiteLeadingProb_def]; simp; field_simp [hk_ne], ?_⟩
  rw [bipartiteLeadingTime_def]; simp only [Nat.cast_zero, mul_zero, add_zero]
  rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_mul (Nat.cast_nonneg m)]
  have hsk := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  have hsm := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  calc Real.pi * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) /
        (2 * (k : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt (v : ℝ)
      = Real.pi * Real.sqrt ((k : ℝ) + 1) / (2 * (Real.sqrt (m : ℝ) * Real.sqrt (k : ℝ))) *
          Real.sqrt (v : ℝ) * (Real.sqrt (k : ℝ) ^ 2 / (k : ℝ)) := by field_simp [hsk, hsm, hk_ne]
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg k), div_self hk_ne, mul_one]

/-- Repaired Case 1 (`m = 1, d = 1`) specialization: `bipartiteGamma`, `p_succ < 1`,
and `t_opt`. -/
theorem bipartiteLeading_case1 (v k r lam2 : ℕ) (hk : 2 ≤ k) :
    bipartiteGamma v k r lam2 1 1 =
        (((v : ℝ) - 2) * (k : ℝ) + (v : ℝ)) / ((v : ℝ) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ))) ∧
      bipartiteLeadingProb k 1 = ((k : ℝ) + 1) ^ 2 / ((k : ℝ) * ((k : ℝ) + 3)) ∧
      bipartiteLeadingProb k 1 < 1 ∧
      bipartiteLeadingTime v k 1 1 = Real.pi *
        Real.sqrt ((k : ℝ) * ((k : ℝ) + 3)) / (2 * ((k : ℝ) + 1)) * Real.sqrt (v : ℝ) := by
  have hk_ge : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hden : 0 < (k : ℝ) * ((k : ℝ) + 3) := by positivity
  refine ⟨by rw [bipartiteGamma_def]; simp only [Nat.cast_one, one_mul]; ring,
    by rw [bipartiteLeadingProb_def]; simp only [Nat.cast_one]; ring, ?_, by
      rw [bipartiteLeadingTime_def]; simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      rw [show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring]⟩
  rw [bipartiteLeadingProb_def]; simp only [Nat.cast_one]
  rw [show (k : ℝ) + 2 * 1 + 1 = (k : ℝ) + 3 by ring, div_lt_one hden]; nlinarith

/-- **Combinatorial upper bound for complete bipartite marked sets (`d = m`)**: `m ≤ λ_2`. -/
theorem card_le_designPairCount_of_complete_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m m) (hm2 : 2 ≤ m) :
    m ≤ designPairCount t v k l := by
  obtain ⟨hWV, hWB, _, hdegB⟩ := (isBalancedBipartiteRegular_iff B W_V W_B m m).mp hreg
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hne⟩ := Finset.one_lt_card.mp (by rw [hWB]; omega : 1 < #W_B)
  have hsub : ∀ β ∈ W_B, W_V ⊆ β.1 := fun β hβ p hp ↦ by
    have hfilt : W_V.filter (· ∈ β.1) = W_V := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset _ _) (by rw [hdegB β hβ, hWV])
    exact (Finset.mem_filter.mp (by rwa [hfilt])).2
  have hSymBIBD := Finset.isSymmetricBIBD_iff.mpr ⟨isBIBD_designPairCount hB ht htv, hsym⟩
  have hkv := symmetric_blockSize_lt_card_ground ht htv hB hsym
  calc m = #W_V := hWV.symm
    _ ≤ #(β₁.1 ∩ β₂.1) := Finset.card_le_card (Finset.subset_inter (hsub β₁ hβ₁) (hsub β₂ hβ₂))
    _ = designPairCount t v k l :=
        hSymBIBD.card_inter_eq hkv β₁.2 β₂.2 (Subtype.coe_ne_coe.mpr hne)

/-- **Universal runtime lower bound `π / (2 ε) ≥ (π / 2) √(v / m)`** for any `(m, d)`-regular
marked set with `1 ≤ m < v`, refuting `O(√v / m)` scaling (`sn-article.tex:508`) as `m` grows. -/
theorem bipartiteTime_ge_universal {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : m < v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    (Real.pi / 2) * Real.sqrt ((v : ℝ) / (m : ℝ)) ≤
      Real.pi / (2 * bipartiteEps v k r lam2 m d) := by
  intro r lam2
  obtain ⟨_, _, _, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨_, heps_pos, _, hle_one⟩ := bipartiteEps_eq_secularEps ht htv hB hsym hreg hm hmv
  rw [bipartiteWeights_zero] at hle_one
  have heps_le := Real.le_sqrt_of_sq_le ((div_le_one (div_pos hm_pos hv_pos)).mp hle_one)
  have hinv_le := (inv_le_inv₀ (Real.sqrt_pos.mpr (div_pos hm_pos hv_pos)) heps_pos).mpr heps_le
  have hvm : Real.sqrt ((v : ℝ) / (m : ℝ)) = (Real.sqrt ((m : ℝ) / (v : ℝ)))⁻¹ := by
    rw [Real.sqrt_div hv_pos.le, Real.sqrt_div hm_pos.le, inv_div]
  rw [hvm]
  calc (Real.pi / 2) * (Real.sqrt ((m : ℝ) / (v : ℝ)))⁻¹
      ≤ (Real.pi / 2) * (bipartiteEps v k r lam2 m d)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = Real.pi / (2 * bipartiteEps v k r lam2 m d) := by ring

/-- **Matching runtime upper bound `π / (2 ε) ≤ π √(v / m)`** for `1 ≤ m` and `8 * m ≤ v`
(showing `t_{\mathrm{opt}} = Θ(√(v / m))`, in particular for `d = m`). -/
theorem bipartiteTime_le_of_eight_mul_le {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    Real.pi / (2 * bipartiteEps v k r lam2 m d) ≤ Real.pi * Real.sqrt ((v : ℝ) / (m : ℝ)) := by
  intro r lam2
  obtain ⟨_, _, _, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨_, heps_pos, _, _⟩ := bipartiteEps_eq_secularEps ht htv hB hsym hreg hm (by omega)
  have hlow := (abs_bipartiteEpsSq_div_mu0_sub_le ht htv hB hsym hreg hm hmv).1
  have hq_pos : (0 : ℝ) < (m : ℝ) / (v : ℝ) := div_pos hm_pos hv_pos
  have heps_sq : (1 / 4 : ℝ) * ((m : ℝ) / (v : ℝ)) ≤ bipartiteEps v k r lam2 m d ^ 2 := by
    have h := (le_div_iff₀ hq_pos).mp hlow; linarith
  have heps_lo : (1 / 2) * Real.sqrt ((m : ℝ) / (v : ℝ)) ≤ bipartiteEps v k r lam2 m d := by
    nlinarith [Real.sq_sqrt hq_pos.le, Real.sqrt_nonneg ((m : ℝ) / (v : ℝ)), heps_pos.le]
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) / (v : ℝ)) := Real.sqrt_pos.mpr hq_pos
  have hvm : Real.sqrt ((v : ℝ) / (m : ℝ)) = (Real.sqrt ((m : ℝ) / (v : ℝ)))⁻¹ := by
    rw [Real.sqrt_div hv_pos.le, Real.sqrt_div hm_pos.le, inv_div]
  rw [hvm, div_le_iff₀ (by positivity)]
  calc Real.pi = Real.pi * (Real.sqrt ((m : ℝ) / (v : ℝ)))⁻¹ *
          (2 * ((1 / 2) * Real.sqrt ((m : ℝ) / (v : ℝ)))) := by field_simp [hsqrt_pos.ne']
    _ ≤ Real.pi * (Real.sqrt ((m : ℝ) / (v : ℝ)))⁻¹ *
          (2 * bipartiteEps v k r lam2 m d) := by gcongr

end SpecializationsAndBounds

/-! ### 4. Source Discrepancy Comparison Lemmas and Concrete Witnesses -/

section SourceDiscrepancies

/-- Printed Case 1 first resolvent sum (`sn-article.tex:345`). -/
noncomputable def printedCase1SumOne (v k r lam2 : ℕ) : ℝ :=
  ((-(k : ℝ) + (v : ℝ)) * (k : ℝ)) / ((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) *
    ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ))) - 1 / (4 * (v : ℝ) * (k : ℝ))

/-- Definitional unfolding of `printedCase1SumOne`. -/
theorem printedCase1SumOne_def (v k r lam2 : ℕ) : printedCase1SumOne v k r lam2 =
    ((-(k : ℝ) + (v : ℝ)) * (k : ℝ)) / ((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) *
      ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ))) - 1 / (4 * (v : ℝ) * (k : ℝ)) := by rfl

/-- Printed Case 1 second resolvent sum (`sn-article.tex:346`). -/
noncomputable def printedCase1SumTwo (v k r lam2 : ℕ) : ℝ :=
  ((-(k : ℝ) + (v : ℝ)) * ((k : ℝ) ^ 2 + (r : ℝ) - (lam2 : ℝ))) /
      ((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ)) ^ 2) -
    1 / (8 * (v : ℝ) * (k : ℝ) ^ 2)

/-- Definitional unfolding of `printedCase1SumTwo`. -/
theorem printedCase1SumTwo_def (v k r lam2 : ℕ) : printedCase1SumTwo v k r lam2 =
    ((-(k : ℝ) + (v : ℝ)) * ((k : ℝ) ^ 2 + (r : ℝ) - (lam2 : ℝ))) /
        ((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ)) ^ 2) -
      1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) := by rfl

/-- Printed Case 2 first resolvent sum (`sn-article.tex:378`). -/
noncomputable def printedCase2SumOne (v k r lam2 : ℕ) : ℝ :=
  -(k : ℝ) ^ 2 / ((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) *
      ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ))) - 1 / (4 * (v : ℝ) * (k : ℝ))

/-- Definitional unfolding of `printedCase2SumOne`. -/
theorem printedCase2SumOne_def (v k r lam2 : ℕ) : printedCase2SumOne v k r lam2 =
    -(k : ℝ) ^ 2 / ((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) *
        ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ))) - 1 / (4 * (v : ℝ) * (k : ℝ)) := by rfl

/-- Printed Case 2 second resolvent sum (`sn-article.tex:379`). -/
noncomputable def printedCase2SumTwo (v k r lam2 : ℕ) : ℝ :=
  (-(k : ℝ) * ((k : ℝ) ^ 2 + (r : ℝ) - (lam2 : ℝ))) /
      ((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ)) ^ 2) -
    1 / (8 * (v : ℝ) * (k : ℝ) ^ 2)

/-- Definitional unfolding of `printedCase2SumTwo`. -/
theorem printedCase2SumTwo_def (v k r lam2 : ℕ) : printedCase2SumTwo v k r lam2 =
    (-(k : ℝ) * ((k : ℝ) ^ 2 + (r : ℝ) - (lam2 : ℝ))) /
        ((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ)) ^ 2) -
      1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) := by rfl

/-- Printed `(m, d)` coupling `γ` (`sn-article.tex:488`, Case 1 `358` at `(1, 1)`, Case 2
`383`). -/
noncomputable def printedBipartiteGamma (v k lam2 m d : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) * (m : ℝ) - (d : ℝ) * (v : ℝ) +
      ((m : ℝ) - (v : ℝ)) * Real.sqrt ((k : ℝ) - (lam2 : ℝ))) /
    ((v : ℝ) * Real.sqrt ((k : ℝ) - (lam2 : ℝ)) * ((k : ℝ) - (lam2 : ℝ) - (k : ℝ) ^ 2))

/-- Definitional unfolding of `printedBipartiteGamma`. -/
theorem printedBipartiteGamma_def (v k lam2 m d : ℕ) : printedBipartiteGamma v k lam2 m d =
    (k : ℝ) * ((k : ℝ) * (m : ℝ) - (d : ℝ) * (v : ℝ) +
        ((m : ℝ) - (v : ℝ)) * Real.sqrt ((k : ℝ) - (lam2 : ℝ))) /
      ((v : ℝ) * Real.sqrt ((k : ℝ) - (lam2 : ℝ)) *
        ((k : ℝ) - (lam2 : ℝ) - (k : ℝ) ^ 2)) := by rfl

/-- Printed `(m, d)` leading success probability (`sn-article.tex:499–501`, Case 1 at `d = 1`). -/
noncomputable def printedBipartiteSuccProb (k d : ℝ) : ℝ :=
  4 * Real.sqrt k * (k + 1) * (d + Real.sqrt k) ^ 3 /
    ((k + 1) * (d + 2 * Real.sqrt k) + 2 * d * Real.sqrt k) ^ 2

/-- Definitional unfolding of `printedBipartiteSuccProb`. -/
theorem printedBipartiteSuccProb_def (k d : ℝ) : printedBipartiteSuccProb k d =
    4 * Real.sqrt k * (k + 1) * (d + Real.sqrt k) ^ 3 /
      ((k + 1) * (d + 2 * Real.sqrt k) + 2 * d * Real.sqrt k) ^ 2 := by rfl

/-- For every symmetric `t`-design and `p ∈ β`, true Case 1 `S^{(1)} < printedCase1SumOne`. -/
theorem secularSumOne_inl_inr_lt_printedCase1 {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {p : V} {β : B} (hp : p ∈ β) :
    secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) <
      printedCase1SumOne v k (designReplication t v k l) (designPairCount t v k l) := by
  rw [secularSumOne_inl_inr_of_mem ht htv hB hsym hp, printedCase1SumOne_def]
  obtain ⟨_, _, _, hv_pos, _, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  have hkv : (k : ℝ) < v := Nat.cast_lt.mpr (symmetric_blockSize_lt_card_ground ht htv hB hsym)
  set s := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  set D := (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ)
  have h1 : ((v : ℝ) - k) / (v * D) = (((v : ℝ) - k) * s) / (v * s * D) := by
    field_simp [hs_pos.ne']
  rw [show (-(k : ℝ) + v) = v - k by ring]
  have h2 : (((v : ℝ) - k) * s) / (v * s * D) < (((v : ℝ) - k) * k) / (v * s * D) := by gcongr
  linarith

/-- For every symmetric `t`-design and `p ∉ β`, `printedCase2SumOne < S^{(1)}`. -/
theorem printedCase2SumOne_lt_secularSumOne_inl_inr {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {p : V} {β : B} (hp : p ∉ β) :
    printedCase2SumOne v k (designReplication t v k l) (designPairCount t v k l) <
      secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) := by
  rw [secularSumOne_inl_inr_of_notMem ht htv hB hsym hp, printedCase2SumOne_def]
  obtain ⟨_, _, hk_pos, hv_pos, _, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  set s := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  set D := (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ)
  have h1 : -(k : ℝ) / (v * D) = (-(k : ℝ) * s) / (v * s * D) := by field_simp [hs_pos.ne']
  have h2 : -(k : ℝ) ^ 2 / (v * s * D) < (-(k : ℝ) * s) / (v * s * D) := by gcongr; nlinarith
  linarith

/-- For every symmetric `t`-design and `p ∈ β`, true Case 1 `S^{(2)} < printedCase1SumTwo`. -/
theorem secularSumTwo_inl_inr_lt_printedCase1 {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {p : V} {β : B} (hp : p ∈ β) :
    secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) <
      printedCase1SumTwo v k (designReplication t v k l) (designPairCount t v k l) := by
  rw [secularSumTwo_inl_inr_of_mem ht htv hB hsym hp, printedCase1SumTwo_def]
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  have hkv : (k : ℝ) < v := Nat.cast_lt.mpr (symmetric_blockSize_lt_card_ground ht htv hB hsym)
  set s := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  set D := (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ)
  have hs_sq := Real.sq_sqrt hdiff
  have hks : 2 * (k : ℝ) * s < (k : ℝ) ^ 2 + (designReplication t v k l : ℝ) -
      (designPairCount t v k l : ℝ) := by linarith [sq_pos_of_pos (by linarith : 0 < (k : ℝ) - s)]
  have h1 : 2 * (k : ℝ) * ((v : ℝ) - k) / (v * D ^ 2) =
      (((v : ℝ) - k) * (2 * (k : ℝ) * s)) / (v * s * D ^ 2) := by field_simp [hs_pos.ne']
  rw [show (-(k : ℝ) + v) = v - k by ring]
  have h2 : (((v : ℝ) - k) * (2 * (k : ℝ) * s)) / (v * s * D ^ 2) <
      (((v : ℝ) - k) * ((k : ℝ) ^ 2 + (designReplication t v k l : ℝ) -
        (designPairCount t v k l : ℝ))) / (v * s * D ^ 2) := by gcongr
  linarith

/-- For every symmetric `t`-design and `p ∉ β`, `printedCase2SumTwo < S^{(2)}`. -/
theorem printedCase2SumTwo_lt_secularSumTwo_inl_inr {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {p : V} {β : B} (hp : p ∉ β) :
    printedCase2SumTwo v k (designReplication t v k l) (designPairCount t v k l) <
      secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) := by
  rw [secularSumTwo_inl_inr_of_notMem ht htv hB hsym hp, printedCase2SumTwo_def]
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  set s := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  set D := (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ)
  have hs_sq := Real.sq_sqrt hdiff
  have hks : 2 * (k : ℝ) * s < (k : ℝ) ^ 2 + (designReplication t v k l : ℝ) -
      (designPairCount t v k l : ℝ) := by linarith [sq_pos_of_pos (by linarith : 0 < (k : ℝ) - s)]
  have h1 : -2 * (k : ℝ) ^ 2 / (v * D ^ 2) =
      (-(k : ℝ) * (2 * (k : ℝ) * s)) / (v * s * D ^ 2) := by
    field_simp [hs_pos.ne']
  have h2 : (-(k : ℝ) * ((k : ℝ) ^ 2 + (designReplication t v k l : ℝ) -
        (designPairCount t v k l : ℝ))) / (v * s * D ^ 2) <
      (-(k : ℝ) * (2 * (k : ℝ) * s)) / (v * s * D ^ 2) := by
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    exact mul_lt_mul_of_neg_left hks (neg_lt_zero.mpr hk_pos)
  linarith

/-- Exact discrepancy between printed `γ` (`sn-article.tex:488`) and `bipartiteGamma`. -/
theorem printedBipartiteGamma_sub_bipartiteGamma_eq {V : Type*} [Fintype V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (m d : ℕ) :
    let lam2 := designPairCount t v k l; let r := designReplication t v k l
    printedBipartiteGamma v k lam2 m d - bipartiteGamma v k r lam2 m d =
      ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ)) * ((k : ℝ) / Real.sqrt ((k : ℝ) - (lam2 : ℝ)) - 1) /
        ((v : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + (lam2 : ℝ))) := by
  intro lam2 r
  obtain ⟨_, _, _, hv_pos, hdiff, hs_pos, hden, _⟩ := sym_design_facts ht htv hB hsym
  have hrR : (r : ℝ) = k := by exact_mod_cast symmetric_replication_eq_blockSize ht htv hB hsym
  rw [hrR] at hdiff hs_pos hden
  set s := Real.sqrt ((k : ℝ) - (lam2 : ℝ)); have hs_ne : s ≠ 0 := hs_pos.ne'
  rw [printedBipartiteGamma_def, bipartiteGamma_def, hrR,
    show (k : ℝ) - (lam2 : ℝ) - (k : ℝ) ^ 2 = -((k : ℝ) ^ 2 - (k : ℝ) + (lam2 : ℝ)) by ring]
  change (k : ℝ) * ((k : ℝ) * (m : ℝ) - (d : ℝ) * (v : ℝ) + ((m : ℝ) - (v : ℝ)) * s) /
      ((v : ℝ) * s * -((k : ℝ) ^ 2 - (k : ℝ) + (lam2 : ℝ))) -
      (((v : ℝ) - 2 * (m : ℝ)) * (k : ℝ) + (d : ℝ) * (v : ℝ)) /
        ((v : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + (lam2 : ℝ))) =
    ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ)) * ((k : ℝ) / s - 1) /
      ((v : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + (lam2 : ℝ)))
  field_simp [hv_pos.ne', hs_ne, hden.ne']; ring

/-- Strict Case 1 (`m = 1, d = 1`) and Case 2 (`m = 1, d = 0`) comparisons against printed `γ`. -/
theorem bipartiteGamma_vs_printed_cases {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    let lam2 := designPairCount t v k l; let r := designReplication t v k l
    bipartiteGamma v k r lam2 1 1 < printedBipartiteGamma v k lam2 1 1 ∧
      printedBipartiteGamma v k lam2 1 0 < bipartiteGamma v k r lam2 1 0 := by
  intro lam2 r
  obtain ⟨_, _, hk_pos, hv_pos, _, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  have hrR : (r : ℝ) = k := by exact_mod_cast symmetric_replication_eq_blockSize ht htv hB hsym
  rw [hrR] at hs_pos hden hlt
  have hkv : (k : ℝ) < v := Nat.cast_lt.mpr (symmetric_blockSize_lt_card_ground ht htv hB hsym)
  have hrat : 0 < (k : ℝ) / Real.sqrt ((k : ℝ) - (lam2 : ℝ)) - 1 := by
    rw [sub_pos, lt_div_iff₀ hs_pos, one_mul]; exact hlt
  have hd1 := printedBipartiteGamma_sub_bipartiteGamma_eq ht htv hB hsym 1 1
  have hd0 := printedBipartiteGamma_sub_bipartiteGamma_eq ht htv hB hsym 1 0
  dsimp only at hd1 hd0; simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] at hd1 hd0
  constructor
  · have hpos : 0 < printedBipartiteGamma v k lam2 1 1 - bipartiteGamma v k r lam2 1 1 := by
      rw [hd1]; exact div_pos (mul_pos (sub_pos.mpr hkv) hrat) (mul_pos hv_pos hden)
    linarith
  · have hneg : printedBipartiteGamma v k lam2 1 0 - bipartiteGamma v k r lam2 1 0 < 0 := by
      rw [hd0, zero_sub]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk_pos) hrat)
        (mul_pos hv_pos hden)
    linarith

/-- Universal refutation of printed Case 1 / `(m, 1)` `p_succ` (`sn-article.tex:370, 499–501`):
`1 < printedBipartiteSuccProb k 1` for all `k ≥ 2`, whereas `searchSuccessProb ≤ 1`. -/
theorem one_lt_printedBipartiteSuccProb_one {k : ℝ} (hk : 2 ≤ k) :
    1 < printedBipartiteSuccProb k 1 := by
  rw [printedBipartiteSuccProb_def]; set x := Real.sqrt k
  have hx_sq : x ^ 2 = k := Real.sq_sqrt (by linarith)
  have hx_gt : 1 < x := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  rw [one_lt_div (by positivity)]
  have hid : 4 * x * (k + 1) * (1 + x) ^ 3 - ((k + 1) * (1 + 2 * x) + 2 * 1 * x) ^ 2 =
      x ^ 4 * (x - 1) + x ^ 2 * (7 * x ^ 3 - 6) + (4 * x * (x ^ 2 - 1) - 1) := by
    rw [← hx_sq]; ring
  have hx3 : 2 ≤ x ^ 3 := by nlinarith
  nlinarith [mul_pos (by positivity : 0 < x ^ 4) (by linarith : 0 < x - 1),
    mul_pos (sq_pos_of_pos (by linarith : 0 < x)) (by linarith : 0 < 7 * x ^ 3 - 6)]

/-- Universal refutation of printed `(m, d)` leading success probability
(`sn-article.tex:499–501`): `1 < printedBipartiteSuccProb k d` for all real `k ≥ 2` and `d ≥ 1`,
contradicting `searchSuccessProb ≤ 1`. -/
theorem one_lt_printedBipartiteSuccProb {k d : ℝ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    1 < printedBipartiteSuccProb k d := by
  rw [printedBipartiteSuccProb_def]; set x := Real.sqrt k; set u := d - 1
  have hx_sq : x ^ 2 = k := Real.sq_sqrt (by linarith)
  have hx_gt : 1 < x := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hu_nn : 0 ≤ u := sub_nonneg.mpr hd
  have hd_eq : d = 1 + u := by dsimp only [u]; ring
  rw [one_lt_div (by positivity), hd_eq]
  have hid : 4 * x * (k + 1) * (1 + u + x) ^ 3 -
      ((k + 1) * (1 + u + 2 * x) + 2 * (1 + u) * x) ^ 2 =
      (x ^ 4 * (x - 1) + x ^ 2 * (7 * x ^ 3 - 6) + (4 * x * (x ^ 2 - 1) - 1)) +
      2 * (x + 1) ^ 2 * (x ^ 2 * (4 * x - 1) + (2 * x - 1)) * u +
      (x + 1) * (x ^ 2 * (11 * x - 3) + (9 * x - 1)) * u ^ 2 +
      4 * x * (x ^ 2 + 1) * u ^ 3 := by
    rw [← hx_sq]; ring
  have hx3 : 2 ≤ x ^ 3 := by nlinarith
  have h0 : 0 < x ^ 4 * (x - 1) + x ^ 2 * (7 * x ^ 3 - 6) + (4 * x * (x ^ 2 - 1) - 1) := by
    nlinarith [mul_pos (by positivity : 0 < x ^ 4) (by linarith : 0 < x - 1),
      mul_pos (sq_pos_of_pos (by linarith : 0 < x)) (by linarith : 0 < 7 * x ^ 3 - 6)]
  have h1 : 0 ≤ 2 * (x + 1) ^ 2 * (x ^ 2 * (4 * x - 1) + (2 * x - 1)) * u :=
    mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by linarith))) hu_nn
  have h2 : 0 ≤ (x + 1) * (x ^ 2 * (11 * x - 3) + (9 * x - 1)) * u ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by linarith))) (sq_nonneg u)
  have h3 : 0 ≤ 4 * x * (x ^ 2 + 1) * u ^ 3 := by positivity
  linarith

/-- Concrete numeric counterexample at `k = 4, d = 1`: `1080 / 841 > 1`. -/
theorem printedBipartiteSuccProb_four_one_eq :
    printedBipartiteSuccProb 4 1 = 1080 / 841 ∧ 1 < printedBipartiteSuccProb 4 1 := by
  have heq : printedBipartiteSuccProb 4 1 = 1080 / 841 := by
    rw [printedBipartiteSuccProb_def, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨heq, heq ▸ by norm_num⟩

/-- Every `searchSuccessProb` lies strictly below `printedBipartiteSuccProb k 1`. -/
theorem searchSuccessProb_lt_printedBipartiteSuccProb_one {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (γ : ℝ) (W : Finset (V ⊕ B)) (τ : ℝ) :
    searchSuccessProb (designLeviGraph V B) γ W τ < printedBipartiteSuccProb (k : ℝ) 1 :=
  (searchSuccessProb_le_one (designLeviGraph V B) γ W τ).trans_lt
    (one_lt_printedBipartiteSuccProb_one
      (Nat.cast_le.mpr (symmetric_two_le_blockSize ht htv hB hsym).1))

/-- Existence of `(1, 1)`- and `(1, 0)`-bipartite-regular marked pairs in every symmetric
`t`-design (`2 ≤ t ≤ v`, `#B = v`). -/
theorem exists_balancedBipartiteRegular_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (∃ (W_V : Finset V) (W_B : Finset B), IsBalancedBipartiteRegular B W_V W_B 1 1) ∧
      (∃ (W_V : Finset V) (W_B : Finset B), IsBalancedBipartiteRegular B W_V W_B 1 0) := by
  obtain ⟨β, hβ⟩ := hB.nonempty htv
  have hk2 := (symmetric_two_le_blockSize ht htv hB hsym).1
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hB.card_block hβ]; omega : 0 < #β)
  have hnot : ¬ (Finset.univ ⊆ β) := fun hsub ↦ by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, hB.card_ground, hB.card_block hβ] at hc
    have := symmetric_blockSize_lt_card_ground ht htv hB hsym; omega
  obtain ⟨q, _, hq⟩ := Finset.not_subset.mp hnot
  refine ⟨⟨{p}, {⟨β, hβ⟩}, (isBalancedBipartiteRegular_iff _ _ _ _ _).mpr
      ⟨rfl, rfl, fun p' hp' ↦ ?_, fun β' hβ' ↦ ?_⟩⟩,
    ⟨{q}, {⟨β, hβ⟩}, (isBalancedBipartiteRegular_iff _ _ _ _ _).mpr
      ⟨rfl, rfl, fun q' hq' ↦ ?_, fun β' hβ' ↦ ?_⟩⟩⟩
  · rw [Finset.mem_singleton.mp hp', Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd hp h), Finset.card_singleton]
  · rw [Finset.mem_singleton.mp hβ', Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd hp h), Finset.card_singleton]
  · rw [Finset.mem_singleton.mp hq', Finset.filter_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hq), Finset.card_empty]
  · rw [Finset.mem_singleton.mp hβ', Finset.filter_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hq), Finset.card_empty]

/-- Concrete symmetric `2-(4, 3, 2)` witness on `Fin 4` exhibiting `(1, 1)`, `(1, 0)`, and
complete bipartite `(2, 2)` (`d = m = λ_2 = 2`) balanced regular marked sets. -/
theorem balancedBipartiteRegular_finFour_witnesses :
    let B : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 3
    let β₁ : B := ⟨{0, 1, 2}, by decide⟩; let β₂ : B := ⟨{0, 1, 3}, by decide⟩
    B.IsSymmetricBIBD 4 3 2 ∧ IsBalancedBipartiteRegular B {0} {β₁} 1 1 ∧
      IsBalancedBipartiteRegular B {3} {β₁} 1 0 ∧
      IsBalancedBipartiteRegular B {0, 1} {β₁, β₂} 2 2 := by
  intro B β₁ β₂
  refine ⟨Finset.isSymmetricBIBD_powersetCard_three_fin_four, ?_, ?_, ?_⟩
  · refine (isBalancedBipartiteRegular_iff _ _ _ _ _).mpr
      ⟨rfl, rfl, fun p hp ↦ ?_, fun β hβ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hp]; decide
    · rw [Finset.mem_singleton.mp hβ]; decide
  · refine (isBalancedBipartiteRegular_iff _ _ _ _ _).mpr
      ⟨rfl, rfl, fun p hp ↦ ?_, fun β hβ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hp]; decide
    · rw [Finset.mem_singleton.mp hβ]; decide
  · refine (isBalancedBipartiteRegular_iff _ _ _ _ _).mpr
      ⟨by decide, by decide, fun p hp ↦ ?_, fun β hβ ↦ ?_⟩
    · fin_cases p <;> simp at hp <;> decide
    · rcases Finset.mem_insert.mp hβ with rfl | hβ'
      · decide
      · rw [Finset.mem_singleton.mp hβ']; decide

/-- Concrete Hadamard `2-(15, 7, 3)` (`v = 15 ≥ 8 * 1`) search witness exhibiting `(1, 1)` and
`(1, 0)` balanced regular marked pairs and jointly instantiating the optimal-time, leading-time,
universal runtime lower, and `8 m ≤ v` runtime upper bounds. -/
theorem hadamardFifteen_bipartite_search_witness :
    let B := hadamardFifteenDesign
    let r := designReplication 2 15 7 3; let lam2 := designPairCount 2 15 7 3
    (∃ (W_V : Finset (Fin 15)) (W_B : Finset B),
      IsBalancedBipartiteRegular B W_V W_B 1 1 ∧
      let γ := bipartiteGamma 15 7 r lam2 1 1; let eps := bipartiteEps 15 7 r lam2 1 1
      |searchSuccessProb (designLeviGraph (Fin 15) B) γ (bipartiteMarkedSet B W_V W_B)
          (Real.pi / (2 * eps)) - bipartiteLeadingProb 7 1| ≤ 408 * Real.sqrt (1 / 15) ∧
      |searchSuccessProb (designLeviGraph (Fin 15) B) γ (bipartiteMarkedSet B W_V W_B)
          (bipartiteLeadingTime 15 7 1 1) - bipartiteLeadingProb 7 1| ≤
        2840 * Real.sqrt (1 / 15) ∧
      (Real.pi / 2) * Real.sqrt (15 / 1) ≤ Real.pi / (2 * eps) ∧
      Real.pi / (2 * eps) ≤ Real.pi * Real.sqrt (15 / 1)) ∧
    (∃ (W_V : Finset (Fin 15)) (W_B : Finset B),
      IsBalancedBipartiteRegular B W_V W_B 1 0 ∧
      let γ := bipartiteGamma 15 7 r lam2 1 0; let eps := bipartiteEps 15 7 r lam2 1 0
      |searchSuccessProb (designLeviGraph (Fin 15) B) γ (bipartiteMarkedSet B W_V W_B)
          (Real.pi / (2 * eps)) - bipartiteLeadingProb 7 0| ≤ 408 * Real.sqrt (1 / 15) ∧
      |searchSuccessProb (designLeviGraph (Fin 15) B) γ (bipartiteMarkedSet B W_V W_B)
          (bipartiteLeadingTime 15 7 1 0) - bipartiteLeadingProb 7 0| ≤
        2840 * Real.sqrt (1 / 15) ∧
      (Real.pi / 2) * Real.sqrt (15 / 1) ≤ Real.pi / (2 * eps) ∧
      Real.pi / (2 * eps) ≤ Real.pi * Real.sqrt (15 / 1)) := by
  intro B r lam2
  obtain ⟨⟨W_V₁, W_B₁, h₁⟩, ⟨W_V₀, W_B₀, h₀⟩⟩ := exists_balancedBipartiteRegular_singleton
    le_rfl (by decide) isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign
  have hc : (((1 : ℕ) : ℝ) / ((15 : ℕ) : ℝ)) = 1 / 15 := by norm_num
  have hc' : (((15 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 15 / 1 := by norm_num
  refine ⟨⟨W_V₁, W_B₁, h₁, ?_⟩, ⟨W_V₀, W_B₀, h₀, ?_⟩⟩
  · have hopt := abs_searchSuccessProb_bipartite_at_tOpt_sub_le le_rfl (by decide)
      isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign h₁ le_rfl (by decide)
    have hlead := abs_searchSuccessProb_bipartite_at_tLead_sub_le le_rfl (by decide)
      isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign h₁ le_rfl (by decide)
    have hlo := bipartiteTime_ge_universal le_rfl (by decide)
      isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign h₁ le_rfl (by decide)
    have hhi := bipartiteTime_le_of_eight_mul_le le_rfl (by decide)
      isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign h₁ le_rfl (by decide)
    dsimp only at hopt hlead hlo hhi; rw [hc] at hopt hlead; rw [hc'] at hlo hhi
    exact ⟨hopt, hlead, hlo, hhi⟩
  · have hopt := abs_searchSuccessProb_bipartite_at_tOpt_sub_le le_rfl (by decide)
      isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign h₀ le_rfl (by decide)
    have hlead := abs_searchSuccessProb_bipartite_at_tLead_sub_le le_rfl (by decide)
      isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign h₀ le_rfl (by decide)
    have hlo := bipartiteTime_ge_universal le_rfl (by decide)
      isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign h₀ le_rfl (by decide)
    have hhi := bipartiteTime_le_of_eight_mul_le le_rfl (by decide)
      isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign h₀ le_rfl (by decide)
    dsimp only at hopt hlead hlo hhi; rw [hc] at hopt hlead; rw [hc'] at hlo hhi
    exact ⟨hopt, hlead, hlo, hhi⟩

/-- Concrete Sylvester `2-(31, 15, 7)` (`v = 31 ≥ 8 * 2`) complete-bipartite `(2, 2)` witness
constructed via `IsBIBD.card_filter_pair_eq`, jointly instantiating the leading-time success-prob
bound, `m ≤ λ_2`, universal runtime lower bound, and `8 m ≤ v` runtime upper bound. -/
theorem sylvesterThree_complete_bipartite_witness :
    let B : Finset (Finset (Fin 31)) := sylvesterSymmetricDesign 3
    let r := designReplication 2 31 15 7; let lam2 := designPairCount 2 31 15 7
    ∃ β₁ β₂ : B, β₁ ≠ β₂ ∧
      IsBalancedBipartiteRegular B {(0 : Fin 31), 1} {β₁, β₂} 2 2 ∧
      let γ := bipartiteGamma 31 15 r lam2 2 2; let eps := bipartiteEps 31 15 r lam2 2 2
      |searchSuccessProb (designLeviGraph (Fin 31) B) γ
          (bipartiteMarkedSet B {(0 : Fin 31), 1} {β₁, β₂})
          (bipartiteLeadingTime 31 15 2 2) - bipartiteLeadingProb 15 2| ≤
        2840 * Real.sqrt (2 / 31) ∧
      2 ≤ lam2 ∧
      (Real.pi / 2) * Real.sqrt (31 / 2) ≤ Real.pi / (2 * eps) ∧
      Real.pi / (2 * eps) ≤ Real.pi * Real.sqrt (31 / 2) := by
  intro B r lam2
  have hSym : B.IsSymmetricBIBD 31 15 7 :=
    isSymmetricBIBD_sylvesterSymmetricDesign (n := 3) (by decide)
  have hT : B.IsTDesign 2 31 15 7 := isTDesign_sylvesterSymmetricDesign (n := 3) (by decide)
  have hcardB : #B = 31 := card_sylvesterSymmetricDesign (n := 3) (by decide)
  have hpair := hSym.isBIBD.card_filter_pair_eq (by decide : (0 : Fin 31) ≠ 1)
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by rw [hpair]; decide)
  obtain ⟨hb₁B, h01, h11⟩ := Finset.mem_filter.mp hb₁
  obtain ⟨hb₂B, h02, h12⟩ := Finset.mem_filter.mp hb₂
  let β₁ : B := ⟨b₁, hb₁B⟩; let β₂ : B := ⟨b₂, hb₂B⟩
  have hβ_ne : β₁ ≠ β₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hcardV : #({(0 : Fin 31), 1} : Finset (Fin 31)) = 2 := Finset.card_pair (by decide)
  have hcardWB : #({β₁, β₂} : Finset B) = 2 := Finset.card_pair hβ_ne
  have hreg : IsBalancedBipartiteRegular B {(0 : Fin 31), 1} {β₁, β₂} 2 2 := by
    refine (isBalancedBipartiteRegular_iff _ _ _ _ _).mpr
      ⟨hcardV, hcardWB, fun p hp ↦ ?_, fun β hβ ↦ ?_⟩
    · rw [Finset.filter_true_of_mem fun β hβ ↦ ?_, hcardWB]
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · rcases Finset.mem_insert.mp hβ with rfl | hβ2
        · exact h01
        · rw [Finset.mem_singleton.mp hβ2]; exact h02
      · rw [Finset.mem_singleton.mp hp1]
        rcases Finset.mem_insert.mp hβ with rfl | hβ2
        · exact h11
        · rw [Finset.mem_singleton.mp hβ2]; exact h12
    · rw [Finset.filter_true_of_mem fun p hp ↦ ?_, hcardV]
      rcases Finset.mem_insert.mp hβ with rfl | hβ2
      · rcases Finset.mem_insert.mp hp with rfl | hp1
        · exact h01
        · rw [Finset.mem_singleton.mp hp1]; exact h11
      · rw [Finset.mem_singleton.mp hβ2]
        rcases Finset.mem_insert.mp hp with rfl | hp1
        · exact h02
        · rw [Finset.mem_singleton.mp hp1]; exact h12
  have hlead := abs_searchSuccessProb_bipartite_at_tLead_sub_le le_rfl (by decide)
    hT hcardB hreg (by decide) (by decide)
  have hcb := card_le_designPairCount_of_complete_bipartite le_rfl (by decide)
    hT hcardB hreg le_rfl
  have hlo := bipartiteTime_ge_universal le_rfl (by decide) hT hcardB hreg (by decide) (by decide)
  have hhi := bipartiteTime_le_of_eight_mul_le le_rfl (by decide)
    hT hcardB hreg (by decide) (by decide)
  dsimp only at hlead hlo hhi
  rw [show (((2 : ℕ) : ℝ) / ((31 : ℕ) : ℝ)) = 2 / 31 by norm_num] at hlead
  rw [show (((31 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 31 / 2 by norm_num] at hlo hhi
  exact ⟨β₁, β₂, hβ_ne, hreg, hlead, hcb, hlo, hhi⟩

/-- Concrete obstruction on the Fano `2-(7, 3, 1)` design: no `(2, 2)`-regular complete
bipartite marked set exists even though `m = 2 < 3 = k`, refuting the assumption `k > m` at
`sn-article.tex:508` because `λ_2 = 1 < 2`. -/
theorem fano_no_two_two_complete_bipartite :
    ¬ ∃ (W_V : Finset (Fin 7)) (W_B : Finset fanoSymmetricDesign),
      IsBalancedBipartiteRegular fanoSymmetricDesign W_V W_B 2 2 := by
  rintro ⟨W_V, W_B, hreg⟩
  have h := card_le_designPairCount_of_complete_bipartite le_rfl (by decide)
    isTDesign_fanoSymmetricDesign card_fanoSymmetricDesign hreg le_rfl
  rw [designPairCount_two] at h; omega

end SourceDiscrepancies

end Papers.arxiv_2310_14141

end
