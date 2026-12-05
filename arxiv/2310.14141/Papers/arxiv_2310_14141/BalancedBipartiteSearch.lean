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

public import Papers.arxiv_2310_14141.BipartiteMarkedSetup

/-!
# Continuous-Time Quantum Search on Balanced `(m, d)`-Regular Bipartite Marked Sets

Formalizes the optimal coupling `bipartiteGamma`, secular eigenvalue perturbation `bipartiteEps`,
leading-order probability `bipartiteLeadingProb` and runtime `bipartiteLeadingTime`, and full-graph
non-asymptotic optimal-time and leading-time success-probability bounds for balanced
`(m, d)`-regular bipartite marked sets (`sn-article.tex:337–509`) of Lugão and Portugal
(arXiv:2310.14141v1) under standard Lean axioms.

## Main declarations

- `bipartiteGamma`, `bipartiteSumTwo`, `bipartiteEps`, `bipartiteLeadingProb`,
  `bipartiteLeadingEps`, `bipartiteLeadingTime`.
- `bipartiteGamma_pos`, `bipartite_secular_optimality`, `bipartite_sum_inv_sq_gap_eq`,
  `bipartite_secular_sumTwo_eq`, `bipartiteGamma_sq_le_bipartiteSumTwo`,
  `bipartiteEps_eq_secularEps`.
- `bipartiteLeadingProb_le_one_iff`, `bipartiteLeadingProb_le_two`,
  `bipartiteLeadingProb_ge_two_thirds`, `bipartiteLeadingTime_eq_pi_div`.
- `abs_bipartiteGamma_mul_pred_sub_le`, `bipartiteGamma_mul_pred_bounds`, `bipartite_minGap_ge`,
  `abs_bipartiteEpsSq_div_mu0_sub_le`, `bipartiteLeadingProb_le_one_add`, `abs_bipartiteEps_sub_le`,
  `abs_bipartiteTime_sub_le`, `abs_searchSuccessProb_bipartite_at_tOpt_sub_le`,
  `abs_searchSuccessProb_bipartite_at_tLead_sub_le`.

## Source correspondence

Corresponds to Section 3.2 (`sn-article.tex:337–509`) of
`sn-article.tex`. Setup lemmas live in
`Papers.arxiv_2310_14141.BipartiteMarkedSetup`; source discrepancies and concrete witnesses live
in `Papers.arxiv_2310_14141.BipartiteDiscrepancies` and `README.md#formalization-notes`.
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

private lemma sum_bipartiteWeights_design_eq_one {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (m d : ℕ) :
    ∑ i : Fin 4, bipartiteWeights v (designReplication t v k l)
        (designPairCount t v k l) k m d i = 1 :=
  sum_bipartiteWeights_eq_one (by have := (symmetric_two_le_blockSize ht htv hB hsym).2; omega)
    ((symmetric_replication_eq_blockSize ht htv hB hsym).symm ▸
      (symmetric_pairCount_pos_and_lt ht htv hB hsym).2)

/-! ### 3. Repaired Optimal Parameters & Non-Asymptotic Search Complexity -/

section BipartiteSearchComplexity

/-- Repaired optimal coupling `γ = ((v - 2m) k + d v) / (v (k^2 - r + λ_2))`. -/
noncomputable def bipartiteGamma (v k r lam2 m d : ℕ) : ℝ :=
  (((v : ℝ) - 2 * (m : ℝ)) * (k : ℝ) + (d : ℝ) * (v : ℝ)) /
    ((v : ℝ) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ)))

/-- Definitional unfolding of `bipartiteGamma`. -/
theorem bipartiteGamma_def (v k r lam2 m d : ℕ) : bipartiteGamma v k r lam2 m d =
    (((v : ℝ) - 2 * (m : ℝ)) * (k : ℝ) + (d : ℝ) * (v : ℝ)) /
      ((v : ℝ) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ))) := by rfl

/-- Exact second-order resolvent sum `∑ j, μ_{j+1} / (φ_0 - φ_{j+1})^2`. -/
noncomputable def bipartiteSumTwo (v k r lam2 m d : ℕ) : ℝ :=
  (((v : ℝ) - (m : ℝ)) * ((k : ℝ) ^ 2 + (r : ℝ) - (lam2 : ℝ)) +
      2 * (k : ℝ) * ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ))) /
    ((v : ℝ) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ)) ^ 2)

/-- Definitional unfolding of `bipartiteSumTwo`. -/
theorem bipartiteSumTwo_def (v k r lam2 m d : ℕ) : bipartiteSumTwo v k r lam2 m d =
    (((v : ℝ) - (m : ℝ)) * ((k : ℝ) ^ 2 + (r : ℝ) - (lam2 : ℝ)) +
        2 * (k : ℝ) * ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ))) /
      ((v : ℝ) * ((k : ℝ) ^ 2 - (r : ℝ) + (lam2 : ℝ)) ^ 2) := by rfl

/-- Exact secular eigenvalue perturbation `ε = γ √((m / v) / bipartiteSumTwo)`. -/
noncomputable def bipartiteEps (v k r lam2 m d : ℕ) : ℝ :=
  bipartiteGamma v k r lam2 m d *
    Real.sqrt (((m : ℝ) / (v : ℝ)) / bipartiteSumTwo v k r lam2 m d)

/-- Definitional unfolding of `bipartiteEps`. -/
theorem bipartiteEps_def (v k r lam2 m d : ℕ) : bipartiteEps v k r lam2 m d =
    bipartiteGamma v k r lam2 m d *
      Real.sqrt (((m : ℝ) / (v : ℝ)) / bipartiteSumTwo v k r lam2 m d) := by rfl

/-- Repaired leading-order success probability `(k + d)^2 / (k (k + 2d + 1))`. -/
noncomputable def bipartiteLeadingProb (k d : ℕ) : ℝ :=
  ((k : ℝ) + (d : ℝ)) ^ 2 / ((k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) + 1))

/-- Definitional unfolding of `bipartiteLeadingProb`. -/
theorem bipartiteLeadingProb_def (k d : ℕ) : bipartiteLeadingProb k d =
    ((k : ℝ) + (d : ℝ)) ^ 2 / ((k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) + 1)) := by rfl

/-- Repaired leading-order spectral gap `(k + d) √m / √(k (k + 2d + 1) v)`. -/
noncomputable def bipartiteLeadingEps (v k m d : ℕ) : ℝ :=
  ((k : ℝ) + (d : ℝ)) * Real.sqrt (m : ℝ) /
    Real.sqrt ((k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) + 1) * (v : ℝ))

/-- Definitional unfolding of `bipartiteLeadingEps`. -/
theorem bipartiteLeadingEps_def (v k m d : ℕ) : bipartiteLeadingEps v k m d =
    ((k : ℝ) + (d : ℝ)) * Real.sqrt (m : ℝ) /
      Real.sqrt ((k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) + 1) * (v : ℝ)) := by rfl

/-- Repaired leading-order optimal search time `π √(k (k + 2d + 1)) / (2 (k + d) √m) * √v`. -/
noncomputable def bipartiteLeadingTime (v k m d : ℕ) : ℝ :=
  Real.pi * Real.sqrt ((k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) + 1)) /
      (2 * ((k : ℝ) + (d : ℝ)) * Real.sqrt (m : ℝ)) * Real.sqrt (v : ℝ)

/-- Definitional unfolding of `bipartiteLeadingTime`. -/
theorem bipartiteLeadingTime_def (v k m d : ℕ) : bipartiteLeadingTime v k m d =
    Real.pi * Real.sqrt ((k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) + 1)) /
        (2 * ((k : ℝ) + (d : ℝ)) * Real.sqrt (m : ℝ)) * Real.sqrt (v : ℝ) := by rfl

/-- Positivity of `bipartiteGamma` whenever `1 ≤ m < v`. -/
theorem bipartiteGamma_pos {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : m < v) :
    0 < bipartiteGamma v k (designReplication t v k l) (designPairCount t v k l) m d := by
  obtain ⟨_, _, _, hv_pos, _, _, hden, _⟩ := sym_design_facts ht htv hB hsym
  rw [bipartiteGamma_def]
  exact div_pos (bipartite_gamma_numer_pos ht htv hB hsym hreg hm hmv) (mul_pos hv_pos hden)

/-- **Secular optimality equation** `∑ j : Fin 3, μ_{j+1} / (γ (φ_0 - φ_{j+1})) = 1`. -/
theorem bipartite_secular_optimality {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : m < v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let γ := bipartiteGamma v k r lam2 m d; let μ := bipartiteWeights v r lam2 k m d
    let φ := designEigenvalue t v k l
    ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1 := by
  intro r lam2 γ μ φ
  obtain ⟨_, _, _, hv_pos, hdiff, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  have hγ_pos := bipartiteGamma_pos ht htv hB hsym hreg hm hmv
  rw [Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [μ, φ, r, lam2, bipartiteWeights_one, bipartiteWeights_two, bipartiteWeights_three,
    designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two, designEigenvalue_three,
    sub_neg_eq_add, zero_div, add_zero]
  set s := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  have h1 : (k : ℝ) - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h2 : (k : ℝ) + s ≠ 0 := by linarith [hs_pos]
  have hd : (k : ℝ) ^ 2 - s ^ 2 = (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
      (designPairCount t v k l : ℝ) := by rw [Real.sq_sqrt hdiff]; ring
  have hsum : (((v : ℝ) - (m : ℝ)) * s + ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ))) /
        (2 * (v : ℝ) * s) / ((k : ℝ) - s) +
      (((v : ℝ) - (m : ℝ)) * s - ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ))) /
        (2 * (v : ℝ) * s) / ((k : ℝ) + s) = γ := by
    dsimp only [γ, r, lam2]; rw [bipartiteGamma_def]; rw [← hd] at hden ⊢
    field_simp [hv_pos.ne', hs_pos.ne', h1, h2, hden.ne']; ring
  calc _ = ((((v : ℝ) - (m : ℝ)) * s + ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ))) /
          (2 * (v : ℝ) * s) / ((k : ℝ) - s) +
        (((v : ℝ) - (m : ℝ)) * s - ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ))) /
          (2 * (v : ℝ) * s) / ((k : ℝ) + s)) / γ := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    _ = γ / γ := by rw [hsum]
    _ = 1 := div_self hγ_pos.ne'

/-- Closed-form evaluation `∑ j : Fin 3, μ_{j+1} / (φ_0 - φ_{j+1})^2 = bipartiteSumTwo`. -/
theorem bipartite_sum_inv_sq_gap_eq {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (m d : ℕ) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let μ := bipartiteWeights v r lam2 k m d; let φ := designEigenvalue t v k l
    ∑ j : Fin 3, μ j.succ / (φ 0 - φ j.succ) ^ 2 = bipartiteSumTwo v k r lam2 m d := by
  intro r lam2 μ φ
  obtain ⟨_, _, _, hv_pos, hdiff, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  rw [Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [μ, φ, r, lam2, bipartiteSumTwo_def, bipartiteWeights_one, bipartiteWeights_two,
    bipartiteWeights_three, designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
    designEigenvalue_three, sub_neg_eq_add, zero_div, add_zero]
  set s := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  have h1 : (k : ℝ) - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h2 : (k : ℝ) + s ≠ 0 := by linarith [hs_pos]
  have hd : (k : ℝ) ^ 2 - s ^ 2 = (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
      (designPairCount t v k l : ℝ) := by rw [Real.sq_sqrt hdiff]; ring
  have hn : (k : ℝ) ^ 2 + s ^ 2 = (k : ℝ) ^ 2 + (designReplication t v k l : ℝ) -
      (designPairCount t v k l : ℝ) := by rw [Real.sq_sqrt hdiff]; ring
  rw [← hd] at hden ⊢; rw [← hn]
  field_simp [hv_pos.ne', hs_pos.ne', h1, h2, hden.ne']; ring

/-- Scaled second-order secular sum
`∑ j, μ_{j+1} / (γ (φ_0 - φ_{j+1}))^2 = bipartiteSumTwo / γ^2`. -/
theorem bipartite_secular_sumTwo_eq {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (γ : ℝ) (m d : ℕ) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let μ := bipartiteWeights v r lam2 k m d; let φ := designEigenvalue t v k l
    ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2 =
      bipartiteSumTwo v k r lam2 m d / γ ^ 2 := by
  intro r lam2 μ φ
  rw [← bipartite_sum_inv_sq_gap_eq ht htv hB hsym m d, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, div_div, mul_comm (γ ^ 2)]

/-- Cauchy–Schwarz inequality `γ^2 ≤ bipartiteSumTwo` and `0 < bipartiteSumTwo` for
`1 ≤ m < v`. -/
theorem bipartiteGamma_sq_le_bipartiteSumTwo {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : m < v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    bipartiteGamma v k r lam2 m d ^ 2 ≤ bipartiteSumTwo v k r lam2 m d ∧
      0 < bipartiteSumTwo v k r lam2 m d := by
  intro r lam2; set γ := bipartiteGamma v k r lam2 m d
  set μ := bipartiteWeights v r lam2 k m d; set φ := designEigenvalue t v k l
  have hγ_pos := bipartiteGamma_pos ht htv hB hsym hreg hm hmv
  have hμ_nn := bipartiteWeights_nonneg ht htv hB hsym hreg hm
  have hcs : (∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ))) ^ 2 ≤
      (∑ j : Fin 3, μ j.succ) * (∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2) := by
    have hid : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) =
        ∑ j : Fin 3, Real.sqrt (μ j.succ) * (Real.sqrt (μ j.succ) / (γ * (φ 0 - φ j.succ))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_div_assoc, Real.mul_self_sqrt (hμ_nn j.succ)]
    rw [hid]; refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · exact Real.sq_sqrt (hμ_nn j.succ)
    · rw [div_pow, Real.sq_sqrt (hμ_nn j.succ)]
  rw [bipartite_secular_optimality ht htv hB hsym hreg hm hmv, one_pow,
    bipartite_secular_sumTwo_eq ht htv hB hsym γ m d] at hcs
  have hsum_ex : ∑ j : Fin 3, μ j.succ ≤ 1 := by
    have h4 := sum_bipartiteWeights_design_eq_one ht htv hB hsym m d
    rw [Fin.sum_univ_succ] at h4; linarith [hμ_nn 0]
  have hsum_nn : 0 ≤ bipartiteSumTwo v k r lam2 m d / γ ^ 2 := by
    rw [← bipartite_secular_sumTwo_eq ht htv hB hsym γ m d]
    exact Finset.sum_nonneg fun j _ ↦ div_nonneg (hμ_nn j.succ) (sq_nonneg _)
  have h1 : 1 ≤ bipartiteSumTwo v k r lam2 m d / γ ^ 2 := by nlinarith only [hcs, hsum_ex, hsum_nn]
  have hle : γ ^ 2 ≤ bipartiteSumTwo v k r lam2 m d := (one_le_div (sq_pos_of_pos hγ_pos)).mp h1
  exact ⟨hle, (sq_pos_of_pos hγ_pos).trans_le hle⟩

/-- Identification of `bipartiteEps` with the secular formula, `0 < eps`, `eps^2 / μ_0`,
and `eps^2 / μ_0 ≤ 1`. -/
theorem bipartiteEps_eq_secularEps {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : m < v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let γ := bipartiteGamma v k r lam2 m d; let μ := bipartiteWeights v r lam2 k m d
    let φ := designEigenvalue t v k l; let eps := bipartiteEps v k r lam2 m d
    Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2) = eps ∧
      0 < eps ∧ eps ^ 2 / μ 0 = γ ^ 2 / bipartiteSumTwo v k r lam2 m d ∧ eps ^ 2 / μ 0 ≤ 1 := by
  intro r lam2 γ μ φ eps
  have hγ_pos := bipartiteGamma_pos ht htv hB hsym hreg hm hmv
  obtain ⟨hsq_le, hS₂_pos⟩ := bipartiteGamma_sq_le_bipartiteSumTwo ht htv hB hsym hreg hm hmv
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have heq : Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2) = eps := by
    rw [bipartite_secular_sumTwo_eq ht htv hB hsym γ m d]
    dsimp only [eps, γ, μ, r, lam2]
    rw [bipartiteEps_def, bipartiteWeights_zero, ← Real.sqrt_sq (Real.sqrt_nonneg _),
      ← Real.sqrt_sq (mul_nonneg hγ_pos.le (Real.sqrt_nonneg _))]
    congr 1; rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hγ_pos.ne', hS₂_pos.ne']
  have heps_pos : 0 < eps := by dsimp only [eps]; rw [bipartiteEps_def]; positivity
  have hratio : eps ^ 2 / μ 0 = γ ^ 2 / bipartiteSumTwo v k r lam2 m d := by
    dsimp only [eps, γ, μ, r, lam2]
    rw [bipartiteEps_def, mul_pow, Real.sq_sqrt (by positivity), bipartiteWeights_zero]
    field_simp [hv_pos.ne', hm_pos.ne', hS₂_pos.ne']
  exact ⟨heq, heps_pos, hratio, hratio ▸ (div_le_one hS₂_pos).mpr hsq_le⟩

/-- Exact characterization `bipartiteLeadingProb k d ≤ 1 ↔ d^2 ≤ k` for `1 ≤ k`. -/
theorem bipartiteLeadingProb_le_one_iff {k d : ℕ} (hk : 1 ≤ k) :
    bipartiteLeadingProb k d ≤ 1 ↔ d ^ 2 ≤ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [bipartiteLeadingProb_def,
    div_le_one (by positivity : 0 < (k : ℝ) * ((k : ℝ) + 2 * d + 1))]
  exact (⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
    ((k : ℝ) + (d : ℝ)) ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) + 1) ↔
      (d : ℝ) ^ 2 ≤ (k : ℝ)).trans (by exact_mod_cast Iff.rfl)

/-- Unconditional upper bound `bipartiteLeadingProb k d ≤ 2` whenever `1 ≤ k` and `d ≤ k`. -/
theorem bipartiteLeadingProb_le_two {k d : ℕ} (hk : 1 ≤ k) (hdk : d ≤ k) :
    bipartiteLeadingProb k d ≤ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd_le : (d : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hdk
  rw [bipartiteLeadingProb_def, div_le_iff₀ (by positivity)]; nlinarith

/-- Sharp lower bound `2 / 3 ≤ bipartiteLeadingProb k d` whenever `2 ≤ k`. -/
theorem bipartiteLeadingProb_ge_two_thirds {k d : ℕ} (hk : 2 ≤ k) :
    2 / 3 ≤ bipartiteLeadingProb k d := by
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  rw [bipartiteLeadingProb_def, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (d : ℝ), hk_ge]

/-- Equivalence `bipartiteLeadingTime v k m d = π / (2 * bipartiteLeadingEps v k m d)`. -/
theorem bipartiteLeadingTime_eq_pi_div {v k m d : ℕ} (hv : 1 ≤ v) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    bipartiteLeadingTime v k m d = Real.pi / (2 * bipartiteLeadingEps v k m d) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hkd_pos : 0 < (k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) + 1) := by positivity
  rw [bipartiteLeadingTime_def, bipartiteLeadingEps_def, Real.sqrt_mul hkd_pos.le (v : ℝ)]
  field_simp [(Real.sqrt_pos.mpr hkd_pos).ne', (Real.sqrt_pos.mpr hv_pos).ne',
    (Real.sqrt_pos.mpr hm_pos).ne', (by positivity : (k : ℝ) + (d : ℝ) ≠ 0)]

private lemma bipartiteGamma_mul_pred_eq {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (m d : ℕ) :
    bipartiteGamma v k (designReplication t v k l) (designPairCount t v k l) m d * ((k : ℝ) - 1) =
      (((v : ℝ) - 1) / (v : ℝ)) * (((k : ℝ) + (d : ℝ)) / (k : ℝ) - 2 * ((m : ℝ) / (v : ℝ))) := by
  obtain ⟨hk2, hv3, hk_pos, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.cast_le.mpr hk2]
  have hv1 : (v : ℝ) - 1 ≠ 0 := by linarith [show (3 : ℝ) ≤ v from Nat.cast_le.mpr hv3]
  rw [bipartiteGamma_def, symmetric_denom_eq ht htv hB hsym]
  field_simp [hk_pos.ne', hk1, hv_pos.ne', hv1]; ring

private lemma bipartiteSumTwo_mul_pred_sq_eq {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (m d : ℕ) :
    bipartiteSumTwo v k (designReplication t v k l) (designPairCount t v k l) m d *
        ((k : ℝ) - 1) ^ 2 =
      (((v : ℝ) - 1) / (v : ℝ)) * (((k : ℝ) + 2 * (d : ℝ) + 1) / (k : ℝ) -
        ((m : ℝ) / (v : ℝ)) * ((3 * (k : ℝ) + 1) / (k : ℝ)) -
        (2 / (v : ℝ)) * (((k : ℝ) + (d : ℝ)) / (k : ℝ)) + 4 * ((m : ℝ) / (v : ℝ)) / (v : ℝ)) := by
  obtain ⟨hk2, hv3, hk_pos, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.cast_le.mpr hk2]
  have hv1 : (v : ℝ) - 1 ≠ 0 := by linarith [show (3 : ℝ) ≤ v from Nat.cast_le.mpr hv3]
  rw [bipartiteSumTwo_def, symmetric_denom_eq ht htv hB hsym, symmetric_numer_eq ht htv hB hsym]
  field_simp [hk_pos.ne', hk1, hv_pos.ne', hv1]; ring

/-- Uniform non-asymptotic bound `|γ (k - 1) - (k + d) / k| ≤ 4 (m / v)` for `1 ≤ m`. -/
theorem abs_bipartiteGamma_mul_pred_sub_le {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) :
    let γ := bipartiteGamma v k (designReplication t v k l) (designPairCount t v k l) m d
    |γ * ((k : ℝ) - 1) - ((k : ℝ) + (d : ℝ)) / (k : ℝ)| ≤ 4 * ((m : ℝ) / (v : ℝ)) := by
  intro γ
  obtain ⟨_, hv3, hk_pos, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hdk : (d : ℝ) ≤ k := Nat.cast_le.mpr (bipartiteRegular_le hB hreg hm).2.1
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hv_ge : (3 : ℝ) ≤ v := Nat.cast_le.mpr hv3
  set q : ℝ := (m : ℝ) / (v : ℝ); set Lγ : ℝ := ((k : ℝ) + (d : ℝ)) / (k : ℝ)
  have hLγ_le : Lγ ≤ 2 := by dsimp only [Lγ]; rw [div_le_iff₀ hk_pos]; linarith
  have hinv_le : (v : ℝ)⁻¹ ≤ q := by
    dsimp only [q]; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hm_ge hv_pos.le
  have hdiff : γ * ((k : ℝ) - 1) - Lγ = -(Lγ / (v : ℝ) + ((v : ℝ) - 1) / (v : ℝ) * (2 * q)) := by
    dsimp only [γ, q, Lγ]; rw [bipartiteGamma_mul_pred_eq ht htv hB hsym m d]
    field_simp [hv_pos.ne']; ring
  have h1v : ((v : ℝ) - 1) / (v : ℝ) ≤ 1 := (div_le_one hv_pos).mpr (by linarith)
  have hvm : 0 ≤ ((v : ℝ) - 1) / (v : ℝ) := div_nonneg (by linarith) hv_pos.le
  have hLγ_nn : 0 ≤ Lγ := by dsimp only [Lγ]; positivity
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  have hLγv : Lγ / (v : ℝ) ≤ 2 * q := (div_eq_mul_inv Lγ _).trans_le
    (mul_le_mul hLγ_le hinv_le (inv_nonneg.mpr hv_pos.le) zero_le_two)
  have h2q : ((v : ℝ) - 1) / (v : ℝ) * (2 * q) ≤ 2 * q :=
    (mul_le_mul_of_nonneg_right h1v (by positivity)).trans_eq (one_mul _)
  linarith

/-- Uniform lower and upper bounds `1 / 2 ≤ γ (k - 1) ≤ 2` when `1 ≤ m` and `8 * m ≤ v`. -/
theorem bipartiteGamma_mul_pred_bounds {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let γ := bipartiteGamma v k (designReplication t v k l) (designPairCount t v k l) m d
    1 / 2 ≤ γ * ((k : ℝ) - 1) ∧ γ * ((k : ℝ) - 1) ≤ 2 := by
  intro γ
  obtain ⟨_, hv3, hk_pos, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hdk : (d : ℝ) ≤ k := Nat.cast_le.mpr (bipartiteRegular_le hB hreg hm).2.1
  have h8m : 8 * (m : ℝ) ≤ v := by exact_mod_cast hmv
  have hq_le : (m : ℝ) / (v : ℝ) ≤ 1 / 8 := (div_le_iff₀ hv_pos).mpr (by linarith)
  have hLγ_ge : 1 ≤ ((k : ℝ) + (d : ℝ)) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hLγ_le : ((k : ℝ) + (d : ℝ)) / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith
  refine ⟨by linarith [(abs_le.mp (abs_bipartiteGamma_mul_pred_sub_le ht htv hB hsym hreg hm)).1],
    ?_⟩
  dsimp only [γ]; rw [bipartiteGamma_mul_pred_eq ht htv hB hsym m d]
  have hv_ge : (3 : ℝ) ≤ v := Nat.cast_le.mpr hv3
  have h1v : ((v : ℝ) - 1) / (v : ℝ) ≤ 1 := (div_le_one hv_pos).mpr (by linarith)
  nlinarith [div_nonneg (by linarith : (0 : ℝ) ≤ (v : ℝ) - 1) hv_pos.le,
    (by positivity : 0 ≤ (m : ℝ) / (v : ℝ))]

/-- Uniform spectral-gap lower bound `1 / 4 ≤ γ (k - √(r - λ_2))` and `1 / 4 ≤ γ (φ_0 - φ_j)`. -/
theorem bipartite_minGap_ge {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let γ := bipartiteGamma v k r lam2 m d
    1 / 4 ≤ γ * ((k : ℝ) - Real.sqrt ((r : ℝ) - (lam2 : ℝ))) ∧
      ∀ j : Fin 3, 1 / 4 ≤ γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ) := by
  intro r lam2 γ
  obtain ⟨hk2, _, _, _, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hrR : (r : ℝ) = k := by exact_mod_cast symmetric_replication_eq_blockSize ht htv hB hsym
  have hlam : (1 : ℝ) ≤ lam2 :=
    Nat.one_le_cast.mpr (symmetric_pairCount_pos_and_lt ht htv hB hsym).1
  have hk_ge2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2
  have hsqrt_le : Real.sqrt ((r : ℝ) - (lam2 : ℝ)) ≤ ((k : ℝ) + 1) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hγ_pos := bipartiteGamma_pos ht htv hB hsym hreg hm (by omega)
  have hpred_ge := (bipartiteGamma_mul_pred_bounds ht htv hB hsym hreg hm hmv).1
  refine ⟨by nlinarith, fun j ↦ ?_⟩
  have hanti : designEigenvalue t v k l j.succ ≤ designEigenvalue t v k l 1 :=
    (strictAnti_designEigenvalue ht htv hB hsym).antitone (Fin.succ_pos j)
  rw [designEigenvalue_zero]; rw [designEigenvalue_one] at hanti; nlinarith

private lemma bipartiteSumTwo_mul_pred_sq_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let H := bipartiteSumTwo v k (designReplication t v k l) (designPairCount t v k l) m d *
      ((k : ℝ) - 1) ^ 2
    let LS₂ := ((k : ℝ) + 2 * (d : ℝ) + 1) / (k : ℝ)
    1 / 4 ≤ H ∧ H ≤ LS₂ ∧ |H - LS₂| ≤ 11 * ((m : ℝ) / (v : ℝ)) := by
  intro H LS₂
  obtain ⟨hk2, _, hk_pos, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hd_le : (d : ℝ) ≤ k := Nat.cast_le.mpr (bipartiteRegular_le hB hreg hm).2.1
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hv_ge : (8 : ℝ) ≤ v := by exact_mod_cast (by omega : 8 ≤ v)
  have hk_ge2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2
  set q : ℝ := (m : ℝ) / (v : ℝ)
  have hinv_le : (v : ℝ)⁻¹ ≤ q := by
    dsimp only [q]; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hm_ge hv_pos.le
  have hγ_le_S₂ := (bipartiteGamma_sq_le_bipartiteSumTwo ht htv hB hsym hreg hm (by omega)).1
  have hG_ge := (bipartiteGamma_mul_pred_bounds ht htv hB hsym hreg hm hmv).1
  have hH_ge : 1 / 4 ≤ H := by
    have h1 : (bipartiteGamma v k (designReplication t v k l) (designPairCount t v k l) m d *
        ((k : ℝ) - 1)) ^ 2 ≤ H := by
      dsimp only [H]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hγ_le_S₂ (sq_nonneg _)
    nlinarith
  have hLS₂_le : LS₂ ≤ 7 / 2 := by dsimp only [LS₂]; rw [div_le_iff₀ hk_pos]; linarith
  have hLγ_le : ((k : ℝ) + (d : ℝ)) / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith
  have h3k_le : (3 * (k : ℝ) + 1) / (k : ℝ) ≤ 7 / 2 := by rw [div_le_iff₀ hk_pos]; linarith
  have h3k_ge : 3 ≤ (3 * (k : ℝ) + 1) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
  have hLS₂_sub_H : LS₂ - H = LS₂ / (v : ℝ) + (((v : ℝ) - 1) / (v : ℝ)) *
      (q * ((3 * (k : ℝ) + 1) / (k : ℝ)) + (2 / (v : ℝ)) * (((k : ℝ) + (d : ℝ)) / (k : ℝ)) -
        4 * q / (v : ℝ)) := by
    dsimp only [H, LS₂, q]; rw [bipartiteSumTwo_mul_pred_sq_eq ht htv hB hsym m d]
    field_simp [hv_pos.ne']; ring
  have h1v : ((v : ℝ) - 1) / (v : ℝ) ≤ 1 := (div_le_one hv_pos).mpr (by linarith)
  have hvm : 0 ≤ ((v : ℝ) - 1) / (v : ℝ) := div_nonneg (by linarith) hv_pos.le
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have h4qv : 4 * q / (v : ℝ) ≤ q := by rw [div_le_iff₀ hv_pos]; nlinarith
  have hinner : 0 ≤ q * ((3 * (k : ℝ) + 1) / (k : ℝ)) +
      (2 / (v : ℝ)) * (((k : ℝ) + (d : ℝ)) / (k : ℝ)) - 4 * q / (v : ℝ) := by
    have h2v : 0 ≤ (2 / (v : ℝ)) * (((k : ℝ) + (d : ℝ)) / (k : ℝ)) := by positivity
    nlinarith
  have hdiff_nn : 0 ≤ LS₂ - H := by
    rw [hLS₂_sub_H]
    nlinarith [mul_nonneg hvm hinner, (by dsimp only [LS₂]; positivity : 0 ≤ LS₂ / (v : ℝ))]
  have herr_le : LS₂ - H ≤ 11 * q := by
    rw [hLS₂_sub_H]
    have h1 : LS₂ / (v : ℝ) ≤ (7 / 2) * q := (div_eq_mul_inv LS₂ _).trans_le
      (mul_le_mul hLS₂_le hinv_le (inv_nonneg.mpr hv_pos.le) (by norm_num))
    have h3 : (2 / (v : ℝ)) * (((k : ℝ) + (d : ℝ)) / (k : ℝ)) ≤ 4 * q := by
      calc (2 / (v : ℝ)) * (((k : ℝ) + (d : ℝ)) / (k : ℝ)) =
            2 * (((k : ℝ) + (d : ℝ)) / (k : ℝ)) * (v : ℝ)⁻¹ := by ring
        _ ≤ 2 * 2 * q := mul_le_mul (by linarith) hinv_le (inv_nonneg.mpr hv_pos.le) (by norm_num)
        _ = 4 * q := by ring
    nlinarith [(by positivity : 0 ≤ 4 * q / (v : ℝ))]
  exact ⟨hH_ge, by linarith, by rw [abs_sub_comm, abs_of_nonneg hdiff_nn]; exact herr_le⟩

private lemma bipartite_ratio_approx {q G H Lγ LS₂ u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hLγ : Lγ = 1 + u) (hLS₂ : LS₂ ≤ 3 / 2 + 2 * u) (hG_x : (7 / 8) * (3 / 4 + u) ≤ G)
    (hG_hi : G ≤ 2) (hLγ_hi : Lγ ≤ 2) (hH_lo : 1 / 4 ≤ H) (hH_hi : H ≤ LS₂)
    (hLp_le2 : Lγ ^ 2 / LS₂ ≤ 2) (hG_err : |G - Lγ| ≤ 4 * q) (hH_err : |H - LS₂| ≤ 11 * q) :
    1 / 4 ≤ G ^ 2 / H ∧ |G ^ 2 / H - Lγ ^ 2 / LS₂| ≤ 152 * q := by
  have hH_pos : 0 < H := by linarith
  have hLS₂_pos : 0 < LS₂ := by linarith
  have hGH : 1 / 4 ≤ G ^ 2 / H := by
    rw [le_div_iff₀ hH_pos]
    have hsq : (3 / 8 : ℝ) * (3 / 2 + 2 * u) ≤ (3 / 4 + u) ^ 2 := by nlinarith [sq_nonneg u]
    have hG2 : (49 / 64 : ℝ) * (3 / 4 + u) ^ 2 ≤ G ^ 2 := by
      rw [show (49 / 64 : ℝ) * (3 / 4 + u) ^ 2 = ((7 / 8 : ℝ) * (3 / 4 + u)) ^ 2 by ring]
      nlinarith
    nlinarith
  have hid : G ^ 2 / H - Lγ ^ 2 / LS₂ = (G ^ 2 - Lγ ^ 2) / H + (Lγ ^ 2 / LS₂) * (LS₂ - H) / H := by
    field_simp [hH_pos.ne', hLS₂_pos.ne']; ring
  have hG2_err : |G ^ 2 - Lγ ^ 2| ≤ 16 * q := by
    have hsum_nn : 0 ≤ G + Lγ := by linarith
    have hsum_le : G + Lγ ≤ 4 := by linarith
    rw [show G ^ 2 - Lγ ^ 2 = (G - Lγ) * (G + Lγ) by ring, abs_mul, abs_of_nonneg hsum_nn]
    exact (mul_le_mul hG_err hsum_le hsum_nn (by positivity)).trans_eq (by ring)
  refine ⟨hGH, ?_⟩; rw [hid]
  calc |(G ^ 2 - Lγ ^ 2) / H + (Lγ ^ 2 / LS₂) * (LS₂ - H) / H|
      ≤ |(G ^ 2 - Lγ ^ 2) / H| + |(Lγ ^ 2 / LS₂) * (LS₂ - H) / H| := abs_add_le _ _
    _ = |G ^ 2 - Lγ ^ 2| / H + (Lγ ^ 2 / LS₂) * |H - LS₂| / H := by
        rw [abs_div, abs_div, abs_of_pos hH_pos, abs_mul,
          abs_of_nonneg (div_nonneg (sq_nonneg _) hLS₂_pos.le), abs_sub_comm LS₂ H]
    _ ≤ (16 * q) / (1 / 4) + 2 * (11 * q) / (1 / 4) := by gcongr
    _ = 152 * q := by ring

/-- Uniform lower bound `1 / 4 ≤ ε^2 / μ_0` and approximation
`|ε^2 / μ_0 - bipartiteLeadingProb k d| ≤ 152 (m / v)` for `1 ≤ m` and `8 * m ≤ v`. -/
theorem abs_bipartiteEpsSq_div_mu0_sub_le {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let eps := bipartiteEps v k r lam2 m d
    1 / 4 ≤ eps ^ 2 / ((m : ℝ) / (v : ℝ)) ∧
      |eps ^ 2 / ((m : ℝ) / (v : ℝ)) - bipartiteLeadingProb k d| ≤ 152 * ((m : ℝ) / (v : ℝ)) := by
  intro r lam2 eps
  obtain ⟨hk2, _, hk_pos, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hdk := (bipartiteRegular_le hB hreg hm).2.1
  have hk_ge2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨_, _, hratio, _⟩ := bipartiteEps_eq_secularEps ht htv hB hsym hreg hm (by omega)
  have heps_GH : eps ^ 2 / ((m : ℝ) / (v : ℝ)) =
      (bipartiteGamma v k r lam2 m d * ((k : ℝ) - 1)) ^ 2 /
        (bipartiteSumTwo v k r lam2 m d * ((k : ℝ) - 1) ^ 2) := by
    dsimp only [eps, r, lam2]
    rw [← bipartiteWeights_zero v (designReplication t v k l) (designPairCount t v k l) k m d,
      hratio]
    field_simp [hk1_ne]
  have ⟨_, hG_hi⟩ := bipartiteGamma_mul_pred_bounds ht htv hB hsym hreg hm hmv
  have ⟨hH_lo, hH_hi, hH_err⟩ := bipartiteSumTwo_mul_pred_sq_bounds ht htv hB hsym hreg hm hmv
  have hG_err := abs_bipartiteGamma_mul_pred_sub_le ht htv hB hsym hreg hm
  have hLγ_le : ((k : ℝ) + (d : ℝ)) / (k : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hk_pos]; linarith [show (d : ℝ) ≤ k from Nat.cast_le.mpr hdk]
  have hLγ_eq : ((k : ℝ) + (d : ℝ)) / (k : ℝ) = 1 + (d : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne']
  have hLS₂_ub : ((k : ℝ) + 2 * (d : ℝ) + 1) / (k : ℝ) ≤ 3 / 2 + 2 * ((d : ℝ) / (k : ℝ)) := by
    rw [show ((k : ℝ) + 2 * (d : ℝ) + 1) / (k : ℝ) = 1 + 2 * ((d : ℝ) / (k : ℝ)) + 1 / (k : ℝ) by
      field_simp [hk_pos.ne']]
    linarith [div_le_div_of_nonneg_left zero_le_one zero_lt_two hk_ge2]
  have hG_x : (7 / 8 : ℝ) * (3 / 4 + (d : ℝ) / (k : ℝ)) ≤
      bipartiteGamma v k r lam2 m d * ((k : ℝ) - 1) := by
    rw [bipartiteGamma_mul_pred_eq ht htv hB hsym m d]
    have h1v : 7 / 8 ≤ ((v : ℝ) - 1) / (v : ℝ) := by
      rw [le_div_iff₀ hv_pos]; linarith [show (8 : ℝ) ≤ v from by exact_mod_cast (by omega : 8 ≤ v)]
    have hq_le : (m : ℝ) / (v : ℝ) ≤ 1 / 8 :=
      (div_le_iff₀ hv_pos).mpr (by linarith [show 8 * (m : ℝ) ≤ v from by exact_mod_cast hmv])
    exact mul_le_mul h1v (by linarith) (by positivity) (by positivity)
  have hLp_eq : bipartiteLeadingProb k d =
      (((k : ℝ) + (d : ℝ)) / (k : ℝ)) ^ 2 / (((k : ℝ) + 2 * (d : ℝ) + 1) / (k : ℝ)) := by
    rw [bipartiteLeadingProb_def]; field_simp [hk_pos.ne']
  rw [heps_GH, hLp_eq]
  exact bipartite_ratio_approx (by positivity) (by positivity) hLγ_eq hLS₂_ub hG_x hG_hi hLγ_le
    hH_lo hH_hi (hLp_eq ▸ bipartiteLeadingProb_le_two (by omega) hdk) hG_err hH_err

/-- Uniform bound `bipartiteLeadingProb k d ≤ 1 + 152 (m / v)` when `8 * m ≤ v`. -/
theorem bipartiteLeadingProb_le_one_add {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    bipartiteLeadingProb k d ≤ 1 + 152 * ((m : ℝ) / (v : ℝ)) := by
  have h1 := (bipartiteEps_eq_secularEps ht htv hB hsym hreg hm (by omega)).2.2.2
  rw [bipartiteWeights_zero] at h1
  linarith [(abs_le.mp (abs_bipartiteEpsSq_div_mu0_sub_le ht htv hB hsym hreg hm hmv).2).1]

/-- Uniform approximation `|bipartiteEps - bipartiteLeadingEps| ≤ 152 * (m / v) * √(m / v)`. -/
theorem abs_bipartiteEps_sub_le {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    |bipartiteEps v k r lam2 m d - bipartiteLeadingEps v k m d| ≤
      152 * ((m : ℝ) / (v : ℝ)) * Real.sqrt ((m : ℝ) / (v : ℝ)) := by
  intro r lam2
  obtain ⟨hk2, _, _, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set q : ℝ := (m : ℝ) / (v : ℝ)
  set eps := bipartiteEps v k r lam2 m d; set Leps := bipartiteLeadingEps v k m d
  obtain ⟨_, heps_pos, _, _⟩ := bipartiteEps_eq_secularEps ht htv hB hsym hreg hm (by omega)
  obtain ⟨hlow, herr⟩ := abs_bipartiteEpsSq_div_mu0_sub_le ht htv hB hsym hreg hm hmv
  have hLp_lo : 1 / 4 ≤ bipartiteLeadingProb k d :=
    (by norm_num : (1 / 4 : ℝ) ≤ 2 / 3).trans (bipartiteLeadingProb_ge_two_thirds hk2)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have heps_eq : eps = Real.sqrt q * Real.sqrt (eps ^ 2 / q) := by
    rw [← Real.sqrt_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne', Real.sqrt_sq heps_pos.le]
  have hLeps_eq : Leps = Real.sqrt q * Real.sqrt (bipartiteLeadingProb k d) := by
    dsimp only [Leps, q]; rw [bipartiteLeadingEps_def, bipartiteLeadingProb_def]
    rw [Real.sqrt_div hm_pos.le, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]; ring
  have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq_a : 1 / 2 ≤ Real.sqrt (eps ^ 2 / q) := hsq4 ▸ Real.sqrt_le_sqrt hlow
  have hsq_b : 1 / 2 ≤ Real.sqrt (bipartiteLeadingProb k d) := hsq4 ▸ Real.sqrt_le_sqrt hLp_lo
  have hden_pos : 0 < Real.sqrt (eps ^ 2 / q) + Real.sqrt (bipartiteLeadingProb k d) := by
    linarith
  have hsqrt_diff : |Real.sqrt (eps ^ 2 / q) - Real.sqrt (bipartiteLeadingProb k d)| ≤ 152 * q := by
    have hmul : (Real.sqrt (eps ^ 2 / q) - Real.sqrt (bipartiteLeadingProb k d)) *
        (Real.sqrt (eps ^ 2 / q) + Real.sqrt (bipartiteLeadingProb k d)) =
        eps ^ 2 / q - bipartiteLeadingProb k d := by
      have ha := Real.mul_self_sqrt (by positivity : 0 ≤ eps ^ 2 / q)
      have hb := Real.mul_self_sqrt (by positivity : 0 ≤ bipartiteLeadingProb k d)
      nlinarith
    rw [eq_div_of_mul_eq hden_pos.ne' hmul, abs_div, abs_of_pos hden_pos]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans herr
  rw [heps_eq, hLeps_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg q)]
  exact (mul_le_mul_of_nonneg_left hsqrt_diff (Real.sqrt_nonneg q)).trans_eq (by ring)

/-- Uniform non-asymptotic optimal-time approximation
`|π / (2 ε) - bipartiteLeadingTime v k m d| ≤ 1216 * √(m / v)` for `1 ≤ m` and `8 * m ≤ v`. -/
theorem abs_bipartiteTime_sub_le {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    |Real.pi / (2 * bipartiteEps v k r lam2 m d) - bipartiteLeadingTime v k m d| ≤
      1216 * Real.sqrt ((m : ℝ) / (v : ℝ)) := by
  intro r lam2
  obtain ⟨hk2, _, hk_pos, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set q : ℝ := (m : ℝ) / (v : ℝ); have hq_pos : 0 < q := by dsimp only [q]; positivity
  set eps := bipartiteEps v k r lam2 m d; set Leps := bipartiteLeadingEps v k m d
  have hLeps_pos : 0 < Leps := by dsimp only [Leps]; rw [bipartiteLeadingEps_def]; positivity
  obtain ⟨_, heps_pos, _, _⟩ := bipartiteEps_eq_secularEps ht htv hB hsym hreg hm (by omega)
  obtain ⟨hlow, _⟩ := abs_bipartiteEpsSq_div_mu0_sub_le ht htv hB hsym hreg hm hmv
  have hLp_lo : 1 / 4 ≤ bipartiteLeadingProb k d :=
    (by norm_num : (1 / 4 : ℝ) ≤ 2 / 3).trans (bipartiteLeadingProb_ge_two_thirds hk2)
  have heps_lo : (1 / 2) * Real.sqrt q ≤ eps := by
    have h := (le_div_iff₀ hq_pos).mp hlow; nlinarith [Real.sq_sqrt hq_pos.le, Real.sqrt_nonneg q]
  have hLeps_lo : (1 / 2) * Real.sqrt q ≤ Leps := by
    have hLeps_sq : Leps ^ 2 = q * bipartiteLeadingProb k d := by
      dsimp only [Leps, q]; rw [bipartiteLeadingEps_def, bipartiteLeadingProb_def, div_pow,
        mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt (by positivity)]
      field_simp [hv_pos.ne', hk_pos.ne', (by positivity : (k : ℝ) + 2 * (d : ℝ) + 1 ≠ 0)]
    nlinarith [Real.sq_sqrt hq_pos.le, Real.sqrt_nonneg q]
  have hprod_lo : (1 / 4) * q ≤ eps * Leps :=
    (by nlinarith [Real.sq_sqrt hq_pos.le] : (1 / 4 : ℝ) * q =
      ((1 / 2) * Real.sqrt q) * ((1 / 2) * Real.sqrt q)).trans_le
        (mul_le_mul heps_lo hLeps_lo (by positivity) heps_pos.le)
  rw [bipartiteLeadingTime_eq_pi_div (by omega) (by omega) hm]
  have hid : Real.pi / (2 * eps) - Real.pi / (2 * Leps) =
      (Real.pi / 2) * (Leps - eps) / (eps * Leps) := by
    have he : eps ≠ 0 := heps_pos.ne'; have hl : Leps ≠ 0 := hLeps_pos.ne'
    rw [div_sub_div _ _ (mul_ne_zero two_ne_zero he) (mul_ne_zero two_ne_zero hl),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero he) (mul_ne_zero two_ne_zero hl))
        (mul_ne_zero he hl)]; ring
  have herr := abs_bipartiteEps_sub_le ht htv hB hsym hreg hm hmv
  rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
    abs_of_pos (mul_pos heps_pos hLeps_pos), abs_sub_comm Leps eps]
  calc (Real.pi / 2) * |eps - Leps| / (eps * Leps)
      ≤ (4 / 2) * (152 * q * Real.sqrt q) / ((1 / 4) * q) := by gcongr; exact Real.pi_le_four
    _ = 1216 * Real.sqrt q := by field_simp [hq_pos.ne']; ring

/-- **Full-graph optimal-time success probability bound** at `t_opt = π / (2 ε)`:
`|searchSuccessProb G γ W (π / (2 ε)) - (k + d)^2 / (k (k + 2d + 1))| ≤ 408 √(m / v)`. -/
theorem abs_searchSuccessProb_bipartite_at_tOpt_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let γ := bipartiteGamma v k r lam2 m d; let eps := bipartiteEps v k r lam2 m d
    |searchSuccessProb (designLeviGraph V B) γ (bipartiteMarkedSet B W_V W_B)
        (Real.pi / (2 * eps)) - bipartiteLeadingProb k d| ≤
      408 * Real.sqrt ((m : ℝ) / (v : ℝ)) := by
  intro r lam2 γ eps
  obtain ⟨_, _, _, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hq_pos : (0 : ℝ) < (m : ℝ) / (v : ℝ) := div_pos (Nat.cast_pos.mpr hm) hv_pos
  have hq_le1 : (m : ℝ) / (v : ℝ) ≤ 1 :=
    (div_le_one hv_pos).mpr (by exact_mod_cast (by omega : m ≤ v))
  have hq_le_sqrt : (m : ℝ) / (v : ℝ) ≤ Real.sqrt ((m : ℝ) / (v : ℝ)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hcore := abs_searchSuccessProb_at_tOpt_sub_le (nonempty_bipartiteMarkedSet hreg hm)
    (isSpectralDecomp4_design ht htv hB hsym) (designSpectralProj_zero_eq hB hsym)
    (isSpectrallyRowBalanced_bipartiteMarkedSet ht htv hB hsym hreg hm) γ (1 / 4) (by norm_num)
    (bipartite_minGap_ge ht htv hB hsym hreg hm hmv).2 (by rw [bipartiteWeights_zero]; exact hq_pos)
    (sum_bipartiteWeights_design_eq_one ht htv hB hsym m d)
    (bipartite_secular_optimality ht htv hB hsym hreg hm (by omega))
  dsimp only at hcore
  obtain ⟨heps_eq, _, _, hle_one⟩ := bipartiteEps_eq_secularEps ht htv hB hsym hreg hm (by omega)
  rw [heps_eq, bipartiteWeights_zero] at hcore; rw [bipartiteWeights_zero] at hle_one
  have heps_le_sqrt : eps ≤ Real.sqrt ((m : ℝ) / (v : ℝ)) :=
    Real.le_sqrt_of_sq_le ((div_le_one hq_pos).mp hle_one)
  have herr_prob := (abs_bipartiteEpsSq_div_mu0_sub_le ht htv hB hsym hreg hm hmv).2
  have htri := abs_sub_le
    (searchSuccessProb (designLeviGraph V B) γ (bipartiteMarkedSet B W_V W_B)
      (Real.pi / (2 * eps)))
    (eps ^ 2 / ((m : ℝ) / (v : ℝ))) (bipartiteLeadingProb k d)
  linarith

/-- **Full-graph leading-time success probability bound** at `t_lead = bipartiteLeadingTime`:
`|searchSuccessProb G γ W t_lead - (k + d)^2 / (k (k + 2d + 1))| ≤ 2840 √(m / v)`. -/
theorem abs_searchSuccessProb_bipartite_at_tLead_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hreg : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : 8 * m ≤ v) :
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let γ := bipartiteGamma v k r lam2 m d
    |searchSuccessProb (designLeviGraph V B) γ (bipartiteMarkedSet B W_V W_B)
        (bipartiteLeadingTime v k m d) - bipartiteLeadingProb k d| ≤
      2840 * Real.sqrt ((m : ℝ) / (v : ℝ)) := by
  intro r lam2 γ
  obtain ⟨_, _, _, hv_pos, _, _, _, _⟩ := sym_design_facts ht htv hB hsym
  have hq_pos : (0 : ℝ) < (m : ℝ) / (v : ℝ) := div_pos (Nat.cast_pos.mpr hm) hv_pos
  have hq_le1 : (m : ℝ) / (v : ℝ) ≤ 1 :=
    (div_le_one hv_pos).mpr (by exact_mod_cast (by omega : m ≤ v))
  have hq_le_sqrt : (m : ℝ) / (v : ℝ) ≤ Real.sqrt ((m : ℝ) / (v : ℝ)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  set eps := bipartiteEps v k r lam2 m d
  have hlip := abs_searchSuccessProb_sub_le (nonempty_bipartiteMarkedSet hreg hm)
    (isSpectralDecomp4_design ht htv hB hsym) (designSpectralProj_zero_eq hB hsym)
    (isSpectrallyRowBalanced_bipartiteMarkedSet ht htv hB hsym hreg hm)
    (sum_bipartiteWeights_design_eq_one ht htv hB hsym m d) γ
    (bipartiteLeadingTime v k m d) (Real.pi / (2 * eps))
  rw [bipartiteWeights_zero] at hlip
  have htime := abs_bipartiteTime_sub_le ht htv hB hsym hreg hm hmv
  dsimp only at htime; rw [abs_sub_comm] at htime
  have h1 : |searchSuccessProb (designLeviGraph V B) γ (bipartiteMarkedSet B W_V W_B)
      (bipartiteLeadingTime v k m d) - searchSuccessProb (designLeviGraph V B) γ
      (bipartiteMarkedSet B W_V W_B) (Real.pi / (2 * eps))| ≤ 2432 * ((m : ℝ) / (v : ℝ)) := by
    calc _ ≤ 2 * Real.sqrt ((m : ℝ) / (v : ℝ)) *
            |bipartiteLeadingTime v k m d - Real.pi / (2 * eps)| := hlip
      _ ≤ 2 * Real.sqrt ((m : ℝ) / (v : ℝ)) * (1216 * Real.sqrt ((m : ℝ) / (v : ℝ))) := by gcongr
      _ = 2432 * (Real.sqrt ((m : ℝ) / (v : ℝ)) * Real.sqrt ((m : ℝ) / (v : ℝ))) := by ring
      _ = 2432 * ((m : ℝ) / (v : ℝ)) := by rw [Real.mul_self_sqrt hq_pos.le]
  have h2 := abs_searchSuccessProb_bipartite_at_tOpt_sub_le ht htv hB hsym hreg hm hmv
  dsimp only at h2
  have htri := abs_sub_le
    (searchSuccessProb (designLeviGraph V B) γ (bipartiteMarkedSet B W_V W_B)
      (bipartiteLeadingTime v k m d))
    (searchSuccessProb (designLeviGraph V B) γ (bipartiteMarkedSet B W_V W_B)
      (Real.pi / (2 * eps))) (bipartiteLeadingProb k d)
  nlinarith

end BipartiteSearchComplexity

end Papers.arxiv_2310_14141

end
