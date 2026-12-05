module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06886.CantorMeasure

/-!
# Recursive Jump-Level Cantor Measure Estimates and Lemma 5.13 Disproof

This module formalizes Lemma 5.12 for the recursive jump-level measure
bound on $\mu(J_{n_k - 1}(\mathbf{d}))$, establishes coordinate and prefix measure-to-length ratio
estimates, and disproves the literal statement of Lemma 5.13 at the
exact exponent $s = s_M(B)$ from Section 5.2.4 of Brown-Sarre, González Robert, and Hussain
(`arXiv:2306.06886v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06886.cantorGamma`,
  `Papers.arxiv_2306_06886.cantorMeasureReal_fundamentalInterval_pred_jump_lt`: Lemma 5.12
  recursive bound for $\mu(J_{n_k - 1}(\mathbf{d}))$.
* `Papers.arxiv_2306_06886.exists_pred_jump_cantorMeasure_gt_mul_diam_rpow`,
  `Papers.arxiv_2306_06886.not_cantorMeasure_fundamentalInterval_le_diam_rpow_self`: unbounded
  blowup of $\mu(J_{n_k - 1}(\mathbf{d})) / |J_{n_k - 1}(\mathbf{d})|^s$ and disproof of literal
  Lemma 5.13 at exponent $s$.
* `Papers.arxiv_2306_06886.prod_ratio_pred_jump_le`: $s'$-exponent product ratio bound on normal
  and jump coordinates up to $n_k - 1$ for $s' \in (0, s)$.

## Source correspondence

* Section 5.2.4 (`\label{PROPO:LWEtB:01}`, lines 1579–1624): `cantorGamma`,
  `cantorMeasureReal_fundamentalInterval_pred_jump_lt`.

## Formalization Notes

* Lemma 5.13 (`\label{LE:TEO04:LB:BOLAS}`, lines 1625–1631 of `arXiv:2306.06886v1`) claims a
  uniform constant $C > 0$ such that $\mu(J_n(\mathbf{d})) \le C |J_n(\mathbf{d})|^s$ for all
  $n \ge 1$ and $\mathbf{d} \in D_n$ at $s = s_M(B) \in (1/2, 1)$. Along $n = n_k - 1$, jump
  digits satisfy $d_{n_j}(d_{n_j} - 1) \asymp \alpha_0^{2 n_j}$ and
  $d_{n_j + 1}(d_{n_j + 1} - 1) \asymp \alpha_1^{2 n_j}$, producing an extra factor
  $\asymp (\alpha_0 \alpha_1)^{(2s - 1) n_j}$ per prior jump that grows super-exponentially in $k$
  (`not_cantorMeasure_fundamentalInterval_le_diam_rpow_self`).
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Auxiliary Index-Splitting and Product Utilities -/

/-- Auxiliary factor $\gamma_k = \bigl((1 - 2 / \alpha_0^{n_k})(1 - 2 / \alpha_1^{n_k})\bigr)^{-1}$
appearing in Lemma 5.12. -/
noncomputable def cantorGamma (α₀ α₁ : ℝ) (nSeq : ℕ → ℕ) (k : ℕ) : ℝ :=
  ((1 - 2 / α₀ ^ (nSeq k)) * (1 - 2 / α₁ ^ (nSeq k)))⁻¹

theorem cantorGamma_def (α₀ α₁ : ℝ) (nSeq : ℕ → ℕ) (k : ℕ) :
    cantorGamma α₀ α₁ nSeq k = ((1 - 2 / α₀ ^ (nSeq k)) * (1 - 2 / α₁ ^ (nSeq k)))⁻¹ := by rfl

/-- Positivity of $\gamma_k$ for $k \ge 1$ under an admissible jump sequence. -/
theorem cantorGamma_pos {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ} (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq)
    {k : ℕ} (hk : 1 ≤ k) : 0 < cantorGamma α₀ α₁ nSeq k := by
  obtain ⟨h40, h41⟩ := four_le_pow_admissibleJumpSeq hn hk
  have h1 : 2 / α₀ ^ (nSeq k) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have h2 : 2 / α₁ ^ (nSeq k) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  rw [cantorGamma_def]; exact inv_pos.2 (mul_pos (by linarith) (by linarith))

/-- Positions strictly between $n_k + 1$ and $n_{k+1}$ are normal coordinate indices. -/
theorem normal_between_jumps {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {k m : ℕ} (hk : 1 ≤ k)
    (hlo : nSeq k + 1 < m) (hhi : m < nSeq (k + 1)) :
    (∀ j ≥ 1, m ≠ nSeq j) ∧ (∀ j ≥ 1, m ≠ nSeq j + 1) := by
  have hord : ∀ j ≥ 1, nSeq j + 1 < m ∨ m < nSeq j := fun j hj ↦ by
    rcases le_or_gt j k with hjk | hkj
    · rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact Or.inl hlo
      · have := admissibleJumpSeq_add_three_le_of_lt hn hj hlt; omega
    · rcases eq_or_lt_of_le (show k + 1 ≤ j by omega) with rfl | hlt
      · exact Or.inr hhi
      · have := admissibleJumpSeq_add_three_le_of_lt hn (by omega : 1 ≤ k + 1) hlt; omega
  exact ⟨fun j hj ↦ by have := hord j hj; omega, fun j hj ↦ by have := hord j hj; omega⟩

/-- Positions strictly below $n_1$ are normal coordinate indices. -/
theorem normal_before_first_jump {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {m : ℕ} (hhi : m < nSeq 1) :
    (∀ j ≥ 1, m ≠ nSeq j) ∧ (∀ j ≥ 1, m ≠ nSeq j + 1) := by
  have hlt : ∀ j ≥ 1, m < nSeq j := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | h
    · exact hhi
    · have := admissibleJumpSeq_add_three_le_of_lt hn le_rfl h; omega
  exact ⟨fun j hj ↦ by have := hlt j hj; omega, fun j hj ↦ by have := hlt j hj; omega⟩

/-- Reindexing a product over `Fin n` to a product over `Finset.Icc 1 n`. -/
theorem prod_fin_eq_prod_Icc {n : ℕ} (f : ℕ → ℝ) :
    (∏ j : Fin n, f (j.1 + 1)) = ∏ m ∈ Finset.Icc 1 n, f m := by
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ f (j + 1)) n]
  exact Finset.prod_nbij (· + 1)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by dsimp; omega⟩)
    fun _ _ ↦ rfl

private lemma prod_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∏ m ∈ Finset.Icc a c, f m) =
      (∏ m ∈ Finset.Icc a b, f m) * (∏ m ∈ Finset.Icc (b + 1) c, f m) := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.prod_union (Finset.disjoint_left.2 fun m h1 h2 ↦ by
    rw [Finset.mem_Icc] at h1 h2; omega)]

private lemma prod_Icc_split_jump {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    (∏ m ∈ Finset.Icc 1 (nSeq (k + 1) - 1), f m) =
      (∏ m ∈ Finset.Icc 1 (nSeq k - 1), f m) * f (nSeq k) * f (nSeq k + 1) *
        (∏ m ∈ Finset.Icc (nSeq k + 2) (nSeq (k + 1) - 1), f m) := by
  have h3k := three_mul_le_admissibleJumpSeq hn hk
  have hstep := admissibleJumpSeq_add_three_le_of_lt hn hk (by omega : k < k + 1)
  rw [prod_Icc_split (b := nSeq k + 1) (by omega) (by omega),
    prod_Icc_split (b := nSeq k) (by omega) (by omega),
    prod_Icc_split (b := nSeq k - 1) (by omega) (by omega),
    show nSeq k - 1 + 1 = nSeq k by omega, Finset.Icc_self, Finset.Icc_self,
    Finset.prod_singleton, Finset.prod_singleton]

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (S : Finset ι) {f : ι → ℝ} (r : ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) : (∏ i ∈ S, f i ^ r) = (∏ i ∈ S, f i) ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Real power of cylinder length $|I_n(\mathbf{d})|^r$ written as a coordinate product. -/
theorem lurothCylinderLength_rpow_eq {n : ℕ} {d : Fin n → ℕ} (hd2 : ∀ j, 2 ≤ d j) (r : ℝ) :
    (lurothCylinderLength d) ^ r = ∏ j : Fin n, (1 / ((d j : ℝ) * ((d j : ℝ) - 1))) ^ r := by
  rw [lurothCylinderLength_def, ← prod_rpow_eq_rpow_prod]
  intro j _; have h2 : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd2 j
  exact (one_div_pos.2 (by nlinarith)).le

/-- Power monotonicity $1 / u^n \le (1 / v^n)^r$ deduced from $1 / u \le (1 / v)^r$. -/
theorem one_div_pow_le_rpow_of_le {u v r : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hle : 1 / u ≤ (1 / v) ^ r) (n : ℕ) : 1 / u ^ n ≤ (1 / v ^ n) ^ r := by
  rw [← one_div_pow, show (1 / v ^ n) ^ r = ((1 / v) ^ r) ^ n by
    rw [← one_div_pow v n, ← Real.rpow_natCast (1 / v) n, ← Real.rpow_mul (by positivity),
      mul_comm (n : ℝ) r, Real.rpow_mul (by positivity), Real.rpow_natCast]]
  exact pow_le_pow_left₀ (by positivity) hle n

/-! ### 2. Lemma 5.12 -/

private lemma cantorMeasureReal_pred_jump_lt_aux {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ a ∈ Finset.Icc 2 M, 1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s)) = 1)
    (hid2 : 1 / (α₀ * α₁) ≤ (1 / (α₀ * α₁ ^ 2)) ^ s)
    {k : ℕ} (hk : 2 ≤ k) {d : Fin (nSeq k - 1) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (nSeq k - 1)) :
    let L := nSeq k - nSeq (k - 1) - 2
    let dPrev : Fin (nSeq (k - 1) - 1) → ℕ :=
      fun j ↦ d ⟨j.1, lt_of_lt_of_le j.2 (by
        have := admissibleJumpSeq_add_three_le_of_lt hn (by omega : 1 ≤ k - 1)
          (by omega : k - 1 < k); omega)⟩
    let w : Fin L → ℕ :=
      fun j ↦ d ⟨nSeq (k - 1) + 1 + j.1, by
        have := admissibleJumpSeq_add_three_le_of_lt hn (by omega : 1 ≤ k - 1)
          (by omega : k - 1 < k); omega⟩
    (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) <
      cantorGamma α₀ α₁ nSeq (k - 1) *
        (1 / (α₀ ^ L * α₁ ^ (nSeq (k - 1)))) ^ s *
        (lurothCylinderLength w / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (nSeq (k - 1)))) ^ s *
        (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq dPrev) := by
  have hα₀ : 0 < α₀ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hα₁ : 0 < α₁ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).2.1
  have hk1 : 1 ≤ k - 1 := by omega
  have hstep := admissibleJumpSeq_add_three_le_of_lt hn hk1 (by omega : k - 1 < k)
  have h3k1 := three_mul_le_admissibleJumpSeq hn hk1
  have h3k := three_mul_le_admissibleJumpSeq hn (by omega : 1 ≤ k)
  let L : ℕ := nSeq k - nSeq (k - 1) - 2
  let dPrev : Fin (nSeq (k - 1) - 1) → ℕ := fun j ↦ d ⟨j.1, by omega⟩
  let w : Fin L → ℕ := fun j ↦ d ⟨nSeq (k - 1) + 1 + j.1, by omega⟩
  have hdPrev : dPrev ∈ cantorPrefixSet α₀ α₁ M nSeq (nSeq (k - 1) - 1) :=
    mem_cantorPrefixSet_iff.2 fun j ↦ mem_cantorPrefixSet_iff.1 hd ⟨j.1, by omega⟩
  have hw2 : ∀ j : Fin L, 2 ≤ w j := fun j ↦
    two_le_of_mem_cantorPrefixSet hn hd ⟨nSeq (k - 1) + 1 + j.1, by omega⟩
  have hw_pos : 0 < lurothCylinderLength w := lurothCylinderLength_pos hw2
  let aExt : ℕ → ℕ := fun m ↦ if hm : 1 ≤ m ∧ m ≤ nSeq k - 1 then d ⟨m - 1, by omega⟩ else 2
  let μ := cantorMeasure α₀ α₁ s M nSeq
  have hmeas_d : μ.real (fundamentalInterval α₀ α₁ M nSeq d) =
      μ.real (fundamentalInterval α₀ α₁ M nSeq dPrev) *
        (1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1))).card : ℝ)) *
        (1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1) + 1)).card : ℝ)) *
        ((lurothCylinderLength w / α₀ ^ L) ^ s) := by
    dsimp only [μ]
    rw [cantorMeasureReal_fundamentalInterval hn hM hsum (by omega) hd,
      cantorMeasureReal_fundamentalInterval hn hM hsum (by omega) hdPrev]
    have hLhs : (∏ j : Fin (nSeq k - 1), cantorCoordWeightReal α₀ α₁ s M nSeq (j.1 + 1) (d j)) =
        ∏ m ∈ Finset.Icc 1 (nSeq k - 1), cantorCoordWeightReal α₀ α₁ s M nSeq m (aExt m) := by
      rw [← prod_fin_eq_prod_Icc]; exact Finset.prod_congr rfl fun j _ ↦ by simp [aExt, j.2]
    have hP : (∏ m ∈ Finset.Icc 1 (nSeq (k - 1) - 1),
          cantorCoordWeightReal α₀ α₁ s M nSeq m (aExt m)) =
        ∏ j : Fin (nSeq (k - 1) - 1),
          cantorCoordWeightReal α₀ α₁ s M nSeq (j.1 + 1) (dPrev j) := by
      rw [← prod_fin_eq_prod_Icc]
      exact Finset.prod_congr rfl fun j _ ↦ by
        simp [aExt, show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ nSeq k - 1 by omega, dPrev]
    have hJ1 : cantorCoordWeightReal α₀ α₁ s M nSeq (nSeq (k - 1)) (aExt (nSeq (k - 1))) =
        1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1))).card : ℝ) :=
      cantorCoordWeightReal_jump_first s hk1 (by
        simpa [aExt, show 1 ≤ nSeq (k - 1) ∧ nSeq (k - 1) ≤ nSeq k - 1 by omega,
          show nSeq (k - 1) - 1 + 1 = nSeq (k - 1) by omega] using
            mem_cantorPrefixSet_iff.1 hd ⟨nSeq (k - 1) - 1, by omega⟩)
    have hJ2 : cantorCoordWeightReal α₀ α₁ s M nSeq (nSeq (k - 1) + 1) (aExt (nSeq (k - 1) + 1)) =
        1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1) + 1)).card : ℝ) :=
      cantorCoordWeightReal_jump_second s hk1 (by
        simpa [aExt, show 1 ≤ nSeq (k - 1) + 1 ∧ nSeq (k - 1) + 1 ≤ nSeq k - 1 by omega] using
          mem_cantorPrefixSet_iff.1 hd ⟨nSeq (k - 1), by omega⟩)
    have hW : (∏ m ∈ Finset.Icc (nSeq (k - 1) + 2) (nSeq k - 1),
          cantorCoordWeightReal α₀ α₁ s M nSeq m (aExt m)) =
        (lurothCylinderLength w / α₀ ^ L) ^ s := by
      rw [Real.div_rpow hw_pos.le (pow_pos hα₀ _).le, lurothCylinderLength_rpow_eq hw2,
        ← Real.rpow_natCast α₀, ← Real.rpow_mul hα₀.le, mul_comm (L : ℝ),
        Real.rpow_mul hα₀.le, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow,
        show ((α₀ ^ s)⁻¹) ^ L = ∏ _j : Fin L, (α₀ ^ s)⁻¹ by simp, ← Finset.prod_mul_distrib]
      symm
      refine Finset.prod_nbij (fun j : Fin L ↦ nSeq (k - 1) + 2 + j.1)
        (fun j _ ↦ Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by dsimp at h; omega))
        (fun m hm ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hm
          exact ⟨⟨m - (nSeq (k - 1) + 2), by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
            by dsimp; omega⟩)
        fun j _ ↦ ?_
      have hnorm := normal_between_jumps hn hk1 (m := nSeq (k - 1) + 2 + j.1) (by omega)
        (by rw [show k - 1 + 1 = k by omega]; omega)
      have hmem : w j ∈ Finset.Icc 2 M := by
        have h1 := mem_cantorPrefixSet_iff.1 hd ⟨nSeq (k - 1) + 1 + j.1, by omega⟩
        rwa [show nSeq (k - 1) + 1 + j.1 + 1 = nSeq (k - 1) + 2 + j.1 by omega,
          cantorDigitFinset_normal M hnorm.1 hnorm.2] at h1
      have ha_eq : aExt (nSeq (k - 1) + 2 + j.1) = w j := by
        simp only [aExt, dite_eq_left (show 1 ≤ nSeq (k - 1) + 2 + j.1 ∧
          nSeq (k - 1) + 2 + j.1 ≤ nSeq k - 1 by omega), w]
        congr 1; exact Fin.ext (by dsimp; omega)
      have h2 : (2 : ℝ) ≤ (w j : ℝ) := by exact_mod_cast hw2 j
      rw [ha_eq, cantorCoordWeightReal_normal s hnorm.1 hnorm.2 hmem,
        Real.mul_rpow (by nlinarith) hα₀.le, Real.div_rpow zero_le_one (by nlinarith),
        Real.one_rpow, one_div, one_div, mul_inv]
    have hsplit := prod_Icc_split_jump hn hk1
      (fun m ↦ cantorCoordWeightReal α₀ α₁ s M nSeq m (aExt m))
    rw [show k - 1 + 1 = k by omega] at hsplit
    rw [hLhs, hsplit, hP, hJ1, hJ2, hW]
  obtain ⟨h40, h41⟩ := four_le_pow_admissibleJumpSeq hn hk1
  have hcards_lt : 1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1))).card : ℝ) *
      (1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1) + 1)).card : ℝ)) <
      cantorGamma α₀ α₁ nSeq (k - 1) * (1 / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (nSeq (k - 1)))) := by
    have hc0 : 1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1))).card : ℝ) <
        1 / (α₀ ^ (nSeq (k - 1)) * (1 - 2 / α₀ ^ (nSeq (k - 1)))) := by
      rw [cantorDigitFinset_jump_first M hn hk1]; exact inv_card_jumpIcc_lt_inv_mul_one_sub h40
    have hc1 : 1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1) + 1)).card : ℝ) <
        1 / (α₁ ^ (nSeq (k - 1)) * (1 - 2 / α₁ ^ (nSeq (k - 1)))) := by
      rw [cantorDigitFinset_jump_second M hn hk1]; exact inv_card_jumpIcc_lt_inv_mul_one_sub h41
    refine (mul_lt_mul'' hc0 hc1
      (by have := four_le_card_cantorDigitFinset hn hM (nSeq (k - 1)); positivity)
      (by have := four_le_card_cantorDigitFinset hn hM (nSeq (k - 1) + 1); positivity)).trans_eq ?_
    rw [cantorGamma_def]
    have : 2 / α₀ ^ (nSeq (k - 1)) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    have : 2 / α₁ ^ (nSeq (k - 1)) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    have : 1 - 2 / α₀ ^ (nSeq (k - 1)) ≠ 0 := by linarith
    have : 1 - 2 / α₁ ^ (nSeq (k - 1)) ≠ 0 := by linarith
    field_simp
  have hpow_le : 1 / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (nSeq (k - 1))) ≤
      (1 / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (2 * nSeq (k - 1)))) ^ s := by
    simpa [mul_pow, ← pow_mul] using
      one_div_pow_le_rpow_of_le (by positivity) (by positivity) hid2 (nSeq (k - 1))
  have hprev_pos := cantorMeasureReal_fundamentalInterval_pos hn hM hsum (by omega) hdPrev
  have hW_pos : 0 < (lurothCylinderLength w / α₀ ^ L) ^ s :=
    Real.rpow_pos_of_pos (div_pos hw_pos (pow_pos hα₀ _)) s
  have hcomb : (1 / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (2 * nSeq (k - 1)))) ^ s *
      (lurothCylinderLength w / α₀ ^ L) ^ s =
      (1 / (α₀ ^ L * α₁ ^ (nSeq (k - 1)))) ^ s *
      (lurothCylinderLength w / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (nSeq (k - 1)))) ^ s := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; rw [two_mul, pow_add]; field_simp
  change μ.real (fundamentalInterval α₀ α₁ M nSeq d) < _
  rw [hmeas_d]
  have hstep1 := mul_lt_mul_of_pos_right hcards_lt (mul_pos hW_pos hprev_pos)
  have hstep2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le (cantorGamma_pos hn hk1).le) (mul_pos hW_pos hprev_pos).le
  have hlt := hstep1.trans_le hstep2
  calc
    μ.real (fundamentalInterval α₀ α₁ M nSeq dPrev) *
        (1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1))).card : ℝ)) *
        (1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq (k - 1) + 1)).card : ℝ)) *
        (lurothCylinderLength w / α₀ ^ L) ^ s
      < _ := by convert hlt using 1; ring
    _ = _ := by
        rw [show cantorGamma α₀ α₁ nSeq (k - 1) *
            (1 / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (2 * nSeq (k - 1)))) ^ s *
            ((lurothCylinderLength w / α₀ ^ L) ^ s *
              μ.real (fundamentalInterval α₀ α₁ M nSeq dPrev)) =
          cantorGamma α₀ α₁ nSeq (k - 1) *
            ((1 / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (2 * nSeq (k - 1)))) ^ s *
              (lurothCylinderLength w / α₀ ^ L) ^ s) *
            μ.real (fundamentalInterval α₀ α₁ M nSeq dPrev) by ring, hcomb]; ring

/-- Lemma 5.12: recursive upper bound relating
$\mu(J_{n_k - 1}(\mathbf{d}))$ to $\mu(J_{n_{k-1} - 1}(d_1, \dots, d_{n_{k-1} - 1}))$ and the
normal block $\mathbf{W}_k$ of length $L_k = n_k - n_{k-1} - 2$. -/
theorem cantorMeasureReal_fundamentalInterval_pred_jump_lt {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hcase : 0 < s / t 1 - (2 * s - 1) / t 0) {M : ℕ} (hM : 5 ≤ M)
    (hpress : finitePressure t B M s = 1) {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq ((balanceBase t B s) ^ (1 / t 0))
      ((B / balanceBase t B s) ^ (1 / t 1)) nSeq)
    {k : ℕ} (hk : 2 ≤ k) {d : Fin (nSeq k - 1) → ℕ}
    (hd : d ∈ cantorPrefixSet ((balanceBase t B s) ^ (1 / t 0))
      ((B / balanceBase t B s) ^ (1 / t 1)) M nSeq (nSeq k - 1)) :
    let α₀ := (balanceBase t B s) ^ (1 / t 0)
    let α₁ := (B / balanceBase t B s) ^ (1 / t 1)
    let L := nSeq k - nSeq (k - 1) - 2
    let dPrev : Fin (nSeq (k - 1) - 1) → ℕ :=
      fun j ↦ d ⟨j.1, lt_of_lt_of_le j.2 (by
        have := admissibleJumpSeq_add_three_le_of_lt hn (by omega : 1 ≤ k - 1)
          (by omega : k - 1 < k); omega)⟩
    let w : Fin L → ℕ :=
      fun j ↦ d ⟨nSeq (k - 1) + 1 + j.1, by
        have := admissibleJumpSeq_add_three_le_of_lt hn (by omega : 1 ≤ k - 1)
          (by omega : k - 1 < k); omega⟩
    (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) <
      cantorGamma α₀ α₁ nSeq (k - 1) *
        (1 / (α₀ ^ L * α₁ ^ (nSeq (k - 1)))) ^ s *
        (lurothCylinderLength w / (α₀ ^ (nSeq (k - 1)) * α₁ ^ (nSeq (k - 1)))) ^ s *
        (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq dPrev) :=
  cantorMeasureReal_pred_jump_lt_aux hn hM
    ((sum_normalWeight_eq_finitePressure ht hB hs M).trans hpress)
    (cantorBase_bounds_and_identities ht hB hs hcase).2.2.2 hk hd

/-! ### 3. Coordinate Weight Ratios and Disproof of Literal Lemma 5.13 -/

private lemma coord_ratio_normal_eq {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {m a : ℕ}
    (h1 : ∀ k ≥ 1, m ≠ nSeq k) (h2 : ∀ k ≥ 1, m ≠ nSeq k + 1) (ha : a ∈ Finset.Icc 2 M) :
    cantorCoordWeightReal α₀ α₁ s M nSeq m a / (1 / ((a : ℝ) * ((a : ℝ) - 1))) ^ s =
      α₀ ^ (-s) := by
  have hα₀ : 0 < α₀ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ha).1
  have hp : (0 : ℝ) < (a : ℝ) * ((a : ℝ) - 1) := by nlinarith
  rw [cantorCoordWeightReal_normal s h1 h2 ha, Real.mul_rpow hp.le hα₀.le,
    Real.div_rpow zero_le_one hp.le, Real.one_rpow, Real.rpow_neg hα₀.le, ← one_div]
  have : ((a : ℝ) * ((a : ℝ) - 1)) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp s).ne'
  have : α₀ ^ s ≠ 0 := (Real.rpow_pos_of_pos hα₀ s).ne'
  field_simp

/-- At any normal position $m$ and exponent $s' \le s$, the weight-to-length ratio
$w_m(a) / (a(a - 1))^{-s'}$ is at most $\alpha_0^{-s}$. -/
theorem coord_ratio_normal_le {α₀ α₁ s s' : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hs' : s' ≤ s) {m a : ℕ}
    (h1 : ∀ k ≥ 1, m ≠ nSeq k) (h2 : ∀ k ≥ 1, m ≠ nSeq k + 1) (ha : a ∈ Finset.Icc 2 M) :
    cantorCoordWeightReal α₀ α₁ s M nSeq m a / (1 / ((a : ℝ) * ((a : ℝ) - 1))) ^ s' ≤
      α₀ ^ (-s) := by
  have hα₀ : 0 < α₀ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ha).1
  have hp : (0 : ℝ) < (a : ℝ) * ((a : ℝ) - 1) := by nlinarith
  have hle : ((a : ℝ) * ((a : ℝ) - 1)) ^ s' ≤ ((a : ℝ) * ((a : ℝ) - 1)) ^ s :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith) hs'
  rw [cantorCoordWeightReal_normal s h1 h2 ha, Real.mul_rpow hp.le hα₀.le,
    Real.div_rpow zero_le_one hp.le, Real.one_rpow, Real.rpow_neg hα₀.le, ← one_div]
  calc (1 / (((a : ℝ) * ((a : ℝ) - 1)) ^ s * α₀ ^ s)) /
        (1 / ((a : ℝ) * ((a : ℝ) - 1)) ^ s')
      = (((a : ℝ) * ((a : ℝ) - 1)) ^ s' / ((a : ℝ) * ((a : ℝ) - 1)) ^ s) * (1 / α₀ ^ s) := by
        rw [div_div_eq_mul_div, div_one, one_div, mul_inv]; ring
    _ ≤ 1 * (1 / α₀ ^ s) := mul_le_mul_of_nonneg_right
        ((div_le_one (Real.rpow_pos_of_pos hp s)).2 hle) (by positivity)
    _ = 1 / α₀ ^ s := one_mul _

private lemma coord_ratio_jump_ge {x s : ℝ} (hx : 4 ≤ x) (hs : s ∈ Set.Ioo (1 / 2) 1) {a : ℕ}
    (ha : a ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) :
    (1 / 4 : ℝ) * x ^ (2 * s - 1) ≤
      (1 / ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ)) / (1 / ((a : ℝ) * ((a : ℝ) - 1))) ^ s := by
  have hx0 : 0 < x := by linarith
  have hcard : (0 : ℝ) < ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
  have hprod := (jumpIcc_digit_prod_bounds hx ha).1
  have hp : (0 : ℝ) < (a : ℝ) * ((a : ℝ) - 1) := lt_of_lt_of_le (by positivity) hprod
  rw [Real.div_rpow zero_le_one hp.le, Real.one_rpow, div_div_eq_mul_div, div_one]
  have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs.2.le
  have hnum : (1 / 2 : ℝ) * x ^ (2 * s) ≤ ((a : ℝ) * ((a : ℝ) - 1)) ^ s := by
    have heq : (1 / 2 : ℝ) ^ s * x ^ (2 * s) = ((1 / 2 : ℝ) * x ^ 2) ^ s := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg x), ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx0.le]
      ring_nf
    exact (mul_le_mul_of_nonneg_right hhalf (Real.rpow_pos_of_pos hx0 _).le).trans
      (heq ▸ Real.rpow_le_rpow (by positivity) hprod (by linarith [hs.1]))
  calc (1 / 4 : ℝ) * x ^ (2 * s - 1) = ((1 / 2 : ℝ) * x ^ (2 * s)) / (2 * x) := by
        rw [Real.rpow_sub hx0, Real.rpow_one]; field_simp; ring
    _ ≤ ((a : ℝ) * ((a : ℝ) - 1)) ^ s / ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ) :=
        div_le_div₀ (by positivity) hnum hcard (card_jumpIcc_lt_two_mul hx).le
    _ = 1 / ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ) * ((a : ℝ) * ((a : ℝ) - 1)) ^ s := by
        rw [one_div_mul_eq_div]

private lemma coord_ratio_jump_le {x s' : ℝ} (hx : 4 ≤ x) (hs' : s' ∈ Set.Ioo 0 1) {a : ℕ}
    (ha : a ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) :
    (1 / ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ)) / (1 / ((a : ℝ) * ((a : ℝ) - 1))) ^ s' ≤
      8 * x := by
  have hprod := jumpIcc_digit_prod_bounds hx ha
  have hp : (0 : ℝ) < (a : ℝ) * ((a : ℝ) - 1) := lt_of_lt_of_le (by positivity) hprod.1
  rw [Real.div_rpow zero_le_one hp.le, Real.one_rpow, div_div_eq_mul_div, div_one]
  have hnum : ((a : ℝ) * ((a : ℝ) - 1)) ^ s' ≤ 4 * x ^ 2 :=
    (Real.rpow_le_rpow hp.le hprod.2.le hs'.1.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (by nlinarith) hs'.2.le).trans_eq (Real.rpow_one _))
  exact (mul_le_mul (inv_card_jumpIcc_lt_two_div hx).le hnum (by positivity)
    (by positivity)).trans_eq (by field_simp; ring)

private noncomputable def jumpCaseFun (nSeq : ℕ → ℕ) (f1 f2 : ℕ → ℝ) (c : ℝ) (m : ℕ) : ℝ :=
  @ite _ (∃ j ≥ 1, m = nSeq j) (Classical.propDecidable _) (f1 m)
    (@ite _ (∃ j ≥ 1, m = nSeq j + 1) (Classical.propDecidable _) (f2 (m - 1)) c)

private lemma jumpCaseFun_first {nSeq : ℕ → ℕ} {f1 f2 : ℕ → ℝ} {c : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    jumpCaseFun nSeq f1 f2 c (nSeq k) = f1 (nSeq k) := by
  rw [jumpCaseFun, ite_eq_left ⟨k, hk, rfl⟩]

private lemma jumpCaseFun_second {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ} (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq)
    {f1 f2 : ℕ → ℝ} {c : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    jumpCaseFun nSeq f1 f2 c (nSeq k + 1) = f2 (nSeq k) := by
  have hne : ¬ ∃ j ≥ 1, nSeq k + 1 = nSeq j := fun ⟨j, hj, h⟩ ↦ by
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · have := admissibleJumpSeq_add_three_le_of_lt hn hk hlt; omega
    · omega
    · have := admissibleJumpSeq_add_three_le_of_lt hn hj hgt; omega
  rw [jumpCaseFun, ite_eq_right hne, ite_eq_left ⟨k, hk, rfl⟩, Nat.add_sub_cancel]

private lemma jumpCaseFun_normal {nSeq : ℕ → ℕ} {f1 f2 : ℕ → ℝ} {c : ℝ} {m : ℕ}
    (h1 : ∀ j ≥ 1, m ≠ nSeq j) (h2 : ∀ j ≥ 1, m ≠ nSeq j + 1) :
    jumpCaseFun nSeq f1 f2 c m = c := by
  rw [jumpCaseFun, ite_eq_right (fun ⟨j, hj, h⟩ ↦ h1 j hj h),
    ite_eq_right (fun ⟨j, hj, h⟩ ↦ h2 j hj h)]

private lemma prod_Icc_jumpCaseFun {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (f1 f2 : ℕ → ℝ) (c : ℝ) :
    ∀ k ≥ 1, (∏ m ∈ Finset.Icc 1 (nSeq k - 1), jumpCaseFun nSeq f1 f2 c m) =
      c ^ (nSeq k - (2 * k - 1)) * ∏ r ∈ Finset.Icc 1 (k - 1), (f1 (nSeq r) * f2 (nSeq r)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h3 := three_mul_le_admissibleJumpSeq hn le_rfl
    have hcongr : (∏ m ∈ Finset.Icc 1 (nSeq 1 - 1), jumpCaseFun nSeq f1 f2 c m) =
        ∏ _m ∈ Finset.Icc 1 (nSeq 1 - 1), c := Finset.prod_congr rfl fun m hm ↦ by
      have h := normal_before_first_jump hn (m := m) (by have := (Finset.mem_Icc.1 hm).2; omega)
      exact jumpCaseFun_normal h.1 h.2
    rw [hcongr, Finset.prod_const, Nat.card_Icc, show nSeq 1 - 1 + 1 - 1 = nSeq 1 - 1 by omega,
      show 2 * 1 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl, Finset.Icc_eq_empty (by omega),
      Finset.prod_empty, mul_one]
  | succ k hk ih =>
    have h3k := three_mul_le_admissibleJumpSeq hn hk
    have hstep := admissibleJumpSeq_add_three_le_of_lt hn hk (by omega : k < k + 1)
    have hblk : (∏ m ∈ Finset.Icc (nSeq k + 2) (nSeq (k + 1) - 1), jumpCaseFun nSeq f1 f2 c m) =
        c ^ (nSeq (k + 1) - nSeq k - 2) := by
      rw [Finset.prod_congr rfl fun m hm ↦ by
          have hmb := Finset.mem_Icc.1 hm
          have h := normal_between_jumps hn hk (m := m) (by omega) (by omega)
          exact jumpCaseFun_normal h.1 h.2,
        Finset.prod_const, Nat.card_Icc,
        show nSeq (k + 1) - 1 + 1 - (nSeq k + 2) = nSeq (k + 1) - nSeq k - 2 by omega]
    rw [prod_Icc_split_jump hn hk, ih, hblk, jumpCaseFun_first hk, jumpCaseFun_second hn hk,
      show Finset.Icc 1 (k + 1 - 1) = Finset.Icc 1 ((k - 1) + 1) by congr 1; omega,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1), show k - 1 + 1 = k by omega,
      show nSeq (k + 1) - (2 * (k + 1) - 1) =
        (nSeq k - (2 * k - 1)) + (nSeq (k + 1) - nSeq k - 2) by omega, pow_add]
    ring

private lemma prod_ratio_pred_jump_ge {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hs : s ∈ Set.Ioo (1 / 2) 1) (a : ℕ → ℕ)
    {k : ℕ} (hk : 1 ≤ k)
    (ha : ∀ m ∈ Finset.Icc 1 (nSeq k - 1), a m ∈ cantorDigitFinset α₀ α₁ M nSeq m) :
    α₀ ^ (-s * ((nSeq k - (2 * k - 1) : ℕ) : ℝ)) *
        (∏ r ∈ Finset.Icc 1 (k - 1), ((α₀ * α₁) ^ ((2 * s - 1) * (nSeq r : ℝ)) / 16)) ≤
      ∏ m ∈ Finset.Icc 1 (nSeq k - 1),
        cantorCoordWeightReal α₀ α₁ s M nSeq m (a m) /
          (1 / ((a m : ℝ) * ((a m : ℝ) - 1))) ^ s := by
  have hα₀ : 0 < α₀ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hα₁ : 0 < α₁ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).2.1
  let f1 : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) * (α₀ ^ m) ^ (2 * s - 1)
  let f2 : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) * (α₁ ^ m) ^ (2 * s - 1)
  have hle : (∏ m ∈ Finset.Icc 1 (nSeq k - 1), jumpCaseFun nSeq f1 f2 (α₀ ^ (-s)) m) ≤
      ∏ m ∈ Finset.Icc 1 (nSeq k - 1), cantorCoordWeightReal α₀ α₁ s M nSeq m (a m) /
        (1 / ((a m : ℝ) * ((a m : ℝ) - 1))) ^ s := by
    refine Finset.prod_le_prod₀
      (fun m _ ↦ by dsimp only [jumpCaseFun, f1, f2]; split_ifs <;> positivity)
      fun m hm ↦ ?_
    by_cases h1 : ∃ j ≥ 1, m = nSeq j
    · obtain ⟨j, hj, rfl⟩ := h1
      rw [jumpCaseFun_first hj, cantorCoordWeightReal_jump_first s hj (ha _ hm),
        cantorDigitFinset_jump_first M hn hj]
      exact coord_ratio_jump_ge (four_le_pow_admissibleJumpSeq hn hj).1 hs
        ((cantorDigitFinset_jump_first M hn hj) ▸ ha _ hm)
    · by_cases h2 : ∃ j ≥ 1, m = nSeq j + 1
      · obtain ⟨j, hj, rfl⟩ := h2
        rw [jumpCaseFun_second hn hj, cantorCoordWeightReal_jump_second s hj (ha _ hm),
          cantorDigitFinset_jump_second M hn hj]
        exact coord_ratio_jump_ge (four_le_pow_admissibleJumpSeq hn hj).2 hs
          ((cantorDigitFinset_jump_second M hn hj) ▸ ha _ hm)
      · have hm1 : ∀ j ≥ 1, m ≠ nSeq j := fun j hj h ↦ h1 ⟨j, hj, h⟩
        have hm2 : ∀ j ≥ 1, m ≠ nSeq j + 1 := fun j hj h ↦ h2 ⟨j, hj, h⟩
        rw [jumpCaseFun_normal hm1 hm2,
          coord_ratio_normal_eq hn hm1 hm2 ((cantorDigitFinset_normal M hm1 hm2) ▸ ha m hm)]
  refine le_trans ?_ ((prod_Icc_jumpCaseFun hn f1 f2 (α₀ ^ (-s)) k hk) ▸ hle)
  rw [← Real.rpow_natCast (α₀ ^ (-s)), ← Real.rpow_mul hα₀.le]
  refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun r _ ↦ ?_))
  dsimp only [f1, f2]
  rw [← Real.rpow_natCast α₀, ← Real.rpow_natCast α₁, ← Real.rpow_mul hα₀.le,
    ← Real.rpow_mul hα₁.le, mul_comm (nSeq r : ℝ) (2 * s - 1), Real.mul_rpow hα₀.le hα₁.le]
  ring

private lemma sq_le_sum_admissibleJumpSeq {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (m : ℕ) :
    m * m ≤ ∑ j ∈ Finset.Icc 1 m, nSeq j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have := three_mul_le_admissibleJumpSeq hn (by omega : 1 ≤ m + 1); nlinarith

/-- Unbounded blowup of $\mu(J_{n_k - 1}(\mathbf{d})) / |J_{n_k - 1}(\mathbf{d})|^s$ along any
symbolic sequence $\omega \in D$: for every $C > 0$ and $k_0 \in \mathbb{N}$, there exists
$k \ge \max(1, k_0)$ whose length-$(n_k - 1)$ prefix $\mathbf{d} \in D_{n_k - 1}$ satisfies
$C |J_{n_k - 1}(\mathbf{d})|^s < \mu(J_{n_k - 1}(\mathbf{d}))$. -/
theorem exists_pred_jump_cantorMeasure_gt_mul_diam_rpow {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {ω : ℕ → LurothDigit} (hω : ω ∈ cantorSymSet α₀ α₁ M nSeq) (C : ℝ) (k₀ : ℕ) :
    ∃ k ≥ max 1 k₀,
      let d : Fin (nSeq k - 1) → ℕ := fun j ↦ (ω j.1).1
      d ∈ cantorPrefixSet α₀ α₁ M nSeq (nSeq k - 1) ∧
        C * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s <
          (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) := by
  have hα₀1 : 1 < α₀ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hα₁1 : 1 < α₁ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).2.1
  have hα₀ : 0 < α₀ := zero_lt_one.trans hα₀1
  have hα₁ : 0 < α₁ := zero_lt_one.trans hα₁1
  have hs0 : 0 < s := by linarith [hs.1]
  have hω0 := mem_cantorSymSet_iff_zero_idx.1 hω
  have hbase1 : 1 < (α₀ * α₁) ^ (2 * s - 1) :=
    Real.one_lt_rpow (by nlinarith) (by linarith [hs.1])
  obtain ⟨m₁, hm₁⟩ := (tendsto_pow_atTop_atTop_of_one_lt hbase1).eventually
    (Filter.eventually_ge_atTop (32 : ℝ)) |>.exists
  obtain ⟨m₂, hm₂⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (Filter.eventually_gt_atTop C) |>.exists
  let m : ℕ := max (max m₁ m₂) k₀
  let k : ℕ := m + 1
  have hk : 1 ≤ k := Nat.succ_pos m
  have hk_ge : max 1 k₀ ≤ k :=
    max_le hk (by dsimp [k, m]; exact (le_max_right (max m₁ m₂) k₀).trans (Nat.le_succ m))
  have h3k := three_mul_le_admissibleJumpSeq hn hk
  let d : Fin (nSeq k - 1) → ℕ := fun j ↦ (ω j.1).1
  have hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (nSeq k - 1) :=
    mem_cantorPrefixSet_iff.2 fun j ↦ hω0 j.1
  have hd2 := two_le_of_mem_cantorPrefixSet hn hd
  have hL_pos := lurothCylinderLength_pos hd2
  have hJb := diam_fundamentalInterval_pred_jump_bounds hn hM hk hd2
  have hJ_pos : 0 < Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) :=
    lt_trans (by positivity) hJb.1
  have hratio_ge : α₀ ^ (-s * ((nSeq k - (2 * k - 1) : ℕ) : ℝ)) *
      (∏ r ∈ Finset.Icc 1 (k - 1), ((α₀ * α₁) ^ ((2 * s - 1) * (nSeq r : ℝ)) / 16)) ≤
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
        (lurothCylinderLength d) ^ s := by
    rw [cantorMeasureReal_fundamentalInterval hn hM hsum (by omega) hd,
      lurothCylinderLength_rpow_eq hd2, ← Finset.prod_div_distrib]
    have heq : (∏ r ∈ Finset.Icc 1 (nSeq k - 1),
          cantorCoordWeightReal α₀ α₁ s M nSeq r (ω (r - 1)).1 /
            (1 / (((ω (r - 1)).1 : ℝ) * (((ω (r - 1)).1 : ℝ) - 1))) ^ s) =
        ∏ j : Fin (nSeq k - 1), cantorCoordWeightReal α₀ α₁ s M nSeq (j.1 + 1) (d j) /
          (1 / ((d j : ℝ) * ((d j : ℝ) - 1))) ^ s := by
      rw [← prod_fin_eq_prod_Icc]; exact Finset.prod_congr rfl fun j _ ↦ by simp [d]
    rw [← heq]
    exact prod_ratio_pred_jump_ge hn hs (fun r ↦ (ω (r - 1)).1) hk fun r hr ↦ by
      have := (Finset.mem_Icc.1 hr).1
      simpa only [show r - 1 + 1 = r by omega] using hω0 (r - 1)
  have hJ_div : α₀ ^ (s * (nSeq k : ℝ)) ≤
      (lurothCylinderLength d) ^ s / (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hJ_pos s)]
    have hle : Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) * α₀ ^ (nSeq k) ≤
        lurothCylinderLength d := by
      have := mul_lt_mul_of_pos_left hJb.2 (pow_pos hα₀ (nSeq k))
      rw [one_div, mul_inv_cancel_left₀ (pow_pos hα₀ _).ne'] at this; linarith
    calc α₀ ^ (s * (nSeq k : ℝ)) * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s
        = (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) * α₀ ^ (nSeq k)) ^ s := by
          rw [Real.mul_rpow hJ_pos.le (pow_pos hα₀ _).le, ← Real.rpow_natCast α₀,
            ← Real.rpow_mul hα₀.le, mul_comm s, mul_comm]
      _ ≤ (lurothCylinderLength d) ^ s := Real.rpow_le_rpow (by positivity) hle hs0.le
  have hquot_ge : α₀ ^ (s * ((2 * k - 1 : ℕ) : ℝ)) *
      (∏ r ∈ Finset.Icc 1 m, ((α₀ * α₁) ^ ((2 * s - 1) * (nSeq r : ℝ)) / 16)) ≤
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
        (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s := by
    have hmul := mul_le_mul hratio_ge hJ_div (by positivity) (by positivity)
    have hLs : (lurothCylinderLength d) ^ s ≠ 0 := (Real.rpow_pos_of_pos hL_pos s).ne'
    rw [show (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
        (lurothCylinderLength d) ^ s *
        ((lurothCylinderLength d) ^ s / (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s) =
        (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
          (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s by field_simp] at hmul
    refine le_trans ?_ hmul
    have hcomb : α₀ ^ (-s * ((nSeq k - (2 * k - 1) : ℕ) : ℝ)) * α₀ ^ (s * (nSeq k : ℝ)) =
        α₀ ^ (s * ((2 * k - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hα₀, Nat.cast_sub (by omega : 2 * k - 1 ≤ nSeq k)]; congr 1; ring
    rw [show k - 1 = m by omega, ← hcomb]; ring_nf; exact le_rfl
  have hprod_ge : (2 : ℝ) ^ m ≤
      ∏ r ∈ Finset.Icc 1 m, ((α₀ * α₁) ^ ((2 * s - 1) * (nSeq r : ℝ)) / 16) := by
    have hev : (∏ r ∈ Finset.Icc 1 m, ((α₀ * α₁) ^ ((2 * s - 1) * (nSeq r : ℝ)) / 16)) =
        ((α₀ * α₁) ^ (2 * s - 1)) ^ (∑ r ∈ Finset.Icc 1 m, nSeq r) / 16 ^ m := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, show m + 1 - 1 = m by omega]
      congr 1; rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun r _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [hev]
    have hpow : (32 : ℝ) ≤ ((α₀ * α₁) ^ (2 * s - 1)) ^ m :=
      hm₁.trans (pow_le_pow_right₀ hbase1.le ((le_max_left m₁ m₂).trans (le_max_left _ k₀)))
    calc (2 : ℝ) ^ m = (32 : ℝ) ^ m / 16 ^ m := by rw [← div_pow]; norm_num
      _ ≤ (((α₀ * α₁) ^ (2 * s - 1)) ^ m) ^ m / 16 ^ m :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hpow m) (by positivity)
      _ ≤ ((α₀ * α₁) ^ (2 * s - 1)) ^ (∑ r ∈ Finset.Icc 1 m, nSeq r) / 16 ^ m := by
          rw [← pow_mul]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_right₀ hbase1.le (sq_le_sum_admissibleJumpSeq hn m)) (by positivity)
  have hC_lt : C < (2 : ℝ) ^ m :=
    hm₂.trans_le (pow_le_pow_right₀ (by norm_num) ((le_max_right m₁ m₂).trans (le_max_left _ k₀)))
  have h2m_le : (2 : ℝ) ^ m ≤ α₀ ^ (s * ((2 * k - 1 : ℕ) : ℝ)) *
      (∏ r ∈ Finset.Icc 1 m, ((α₀ * α₁) ^ ((2 * s - 1) * (nSeq r : ℝ)) / 16)) := by
    simpa only [one_mul] using mul_le_mul (Real.one_le_rpow hα₀1.le (by positivity))
      hprod_ge (by positivity) (by positivity)
  have hq_gt : C < (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
      (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s := by linarith
  exact ⟨k, hk_ge, hd, (lt_div_iff₀ (Real.rpow_pos_of_pos hJ_pos s)).1 hq_gt⟩

/-- Disproof of literal Lemma 5.13: no constant $C > 0$ satisfies
$\mu(J_n(\mathbf{d})) \le C |J_n(\mathbf{d})|^s$ uniformly over $n \ge 1$ and $\mathbf{d} \in D_n$
at the exact exponent $s \in (1 / 2, 1)$. -/
theorem not_cantorMeasure_fundamentalInterval_le_diam_rpow_self {α₀ α₁ s : ℝ} {M : ℕ}
    {nSeq : ℕ → ℕ} (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    ¬ ∃ C > 0, ∀ n ≥ 1, ∀ d ∈ cantorPrefixSet α₀ α₁ M nSeq n,
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
        C * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨ω, hω⟩ := cantorSymSet_nonempty hn hM
  obtain ⟨k, hk, hd, hgt⟩ := exists_pred_jump_cantorMeasure_gt_mul_diam_rpow hn hM hs hsum hω C 1
  have h3k := three_mul_le_admissibleJumpSeq hn (le_trans (le_max_left 1 1) hk)
  exact hgt.not_ge (hbound (nSeq k - 1) (by omega) _ hd)

/-- Product upper bound for the weight-to-length ratio $\prod_{m=1}^{n_k - 1}
w_m(a_m) / (a_m(a_m - 1))^{-s'}$ for every $s' \in (0, s)$. -/
theorem prod_ratio_pred_jump_le {α₀ α₁ s s' : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hs' : s' ∈ Set.Ioo 0 s) (a : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (ha : ∀ m ∈ Finset.Icc 1 (nSeq k - 1), a m ∈ cantorDigitFinset α₀ α₁ M nSeq m) :
    (∏ m ∈ Finset.Icc 1 (nSeq k - 1),
        cantorCoordWeightReal α₀ α₁ s M nSeq m (a m) /
          (1 / ((a m : ℝ) * ((a m : ℝ) - 1))) ^ s') ≤
      α₀ ^ (-s * ((nSeq k - (2 * k - 1) : ℕ) : ℝ)) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (64 * (α₀ * α₁) ^ (nSeq r))) := by
  have hα₀ : 0 < α₀ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hs'01 : s' ∈ Set.Ioo 0 1 := ⟨hs'.1, hs'.2.trans hs.2⟩
  let f1 : ℕ → ℝ := fun m ↦ 8 * α₀ ^ m
  let f2 : ℕ → ℝ := fun m ↦ 8 * α₁ ^ m
  have hle : (∏ m ∈ Finset.Icc 1 (nSeq k - 1), cantorCoordWeightReal α₀ α₁ s M nSeq m (a m) /
        (1 / ((a m : ℝ) * ((a m : ℝ) - 1))) ^ s') ≤
      ∏ m ∈ Finset.Icc 1 (nSeq k - 1), jumpCaseFun nSeq f1 f2 (α₀ ^ (-s)) m := by
    refine Finset.prod_le_prod₀ (fun m hm ↦ ?_) fun m hm ↦ ?_
    · have ha2 : (2 : ℝ) ≤ (a m : ℝ) := by
        exact_mod_cast two_le_of_mem_cantorDigitFinset hn (ha m hm)
      exact div_nonneg (cantorCoordWeightReal_pos s hn hM (ha m hm)).le
        (Real.rpow_pos_of_pos (one_div_pos.2 (by nlinarith)) s').le
    · by_cases h1 : ∃ j ≥ 1, m = nSeq j
      · obtain ⟨j, hj, rfl⟩ := h1
        rw [jumpCaseFun_first hj, cantorCoordWeightReal_jump_first s hj (ha _ hm),
          cantorDigitFinset_jump_first M hn hj]
        exact coord_ratio_jump_le (four_le_pow_admissibleJumpSeq hn hj).1 hs'01
          ((cantorDigitFinset_jump_first M hn hj) ▸ ha _ hm)
      · by_cases h2 : ∃ j ≥ 1, m = nSeq j + 1
        · obtain ⟨j, hj, rfl⟩ := h2
          rw [jumpCaseFun_second hn hj, cantorCoordWeightReal_jump_second s hj (ha _ hm),
            cantorDigitFinset_jump_second M hn hj]
          exact coord_ratio_jump_le (four_le_pow_admissibleJumpSeq hn hj).2 hs'01
            ((cantorDigitFinset_jump_second M hn hj) ▸ ha _ hm)
        · have hm1 : ∀ j ≥ 1, m ≠ nSeq j := fun j hj h ↦ h1 ⟨j, hj, h⟩
          have hm2 : ∀ j ≥ 1, m ≠ nSeq j + 1 := fun j hj h ↦ h2 ⟨j, hj, h⟩
          rw [jumpCaseFun_normal hm1 hm2]
          exact coord_ratio_normal_le hn hs'.2.le hm1 hm2
            ((cantorDigitFinset_normal M hm1 hm2) ▸ ha m hm)
  refine hle.trans_eq ((prod_Icc_jumpCaseFun hn f1 f2 (α₀ ^ (-s)) k hk).trans ?_)
  rw [← Real.rpow_natCast (α₀ ^ (-s)), ← Real.rpow_mul hα₀.le]
  exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by dsimp only [f1, f2]; rw [mul_pow]; ring)

end Papers.arxiv_2306_06886
end
