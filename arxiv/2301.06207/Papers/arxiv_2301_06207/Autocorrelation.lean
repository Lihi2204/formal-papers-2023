module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Walter, "The Binary Linearization
   Complexity of Pseudo-Boolean Functions", arXiv:2301.06207 (v3),
   https://arxiv.org/abs/2301.06207v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06207.BasicResults
public import Papers.arxiv_2301_06207.BernasconiModel
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Generalized Bernasconi Value Indicators, Quadratic Linearization Complexity, and IP Models

This module formalizes Sections 3.3–3.4 of Matthias Walter,
*The Binary Linearization Complexity of Pseudo-Boolean Functions* (`arXiv:2301.06207v3`),
verified under standard Lean axioms:

1. **Value indicators $L_{i,d}$, $g_{i,d,\ell}$, and Theorem 10**:
   - Lag value sets $L_{i,d}$ (`lagValueSet`) matching the spin lag-sum image
     (`coe_lagValueSet_eq_spinSet`), with $|L_{i,d}| \le R - d + 1$ (`card_lagValueSet_le`) and
     total count $\sum_{(i,d) \in \mathcal{ID}} |L_{i,d}| \le (N - R + 1) R^2$
     (`sum_card_lagValueSet_le`).
   - Indicator functions $g_{i,d,\ell}$ (`lagIndicatorFn`), value-indicator expansion
     `bernasconiFn_eq_sum_lagIndicatorFn`, partial-sum-set containment
     `bernasconiFn_range_subset_partialSumSet`, $\mathrm{lc}_{\mathcal{B}}(f^{\text{bern}}_{N,R})
     \le (N - R + 1) R^2$ (`thm_bernasconi_lc`), and the $R = N$ Bernasconi specialization
     `thm_bernasconi_lc_self`.
2. **Value-indicator IP formulations (VING IP (10), VIQ IP (11)) and Corollary 11**:
   - No-good IP `OnlyIndicatorsIPFeasible` with $\mathcal{O}((N - R + 1) R^2)$ variables and
     exponentially many constraints (`onlyIndicatorsIPNumVars_le`,
     `exp_le_onlyIndicatorsIPNumConstraints`).
   - Quadratic-size IP `IndicatorIPFeasible`, exactness (`eq_lagIndicatorFn_of_indicatorIPFeasible`,
     `indicatorIPObj_eq_bernasconiFn_of_indicatorIPFeasible`), $\mathcal{O}((N - R + 1) R^2)$ size
     bounds (`thm_indicators_ip`, `thm_indicators_ip_isBigO`), and LP objective nonnegativity
     (`indicatorIPObj_nonneg`).
3. **Boundary counterexample and unconditional non-vacuity witness**:
   - Boundary counterexamples `not_thm_indicators_ip_bound_N_sub_R` and
     `not_onlyIndicatorsIPNumVars_bound_N_sub_R` showing that dropping `+ 1` from
     `(N - R + 1) * R ^ 2` fails at $R = N$ for every constant $C$ and $N \ge 3$.
   - Unconditional non-vacuity witness `nonvacuity_indicator_ip` on the $(N, R) = (5, 3)$
     instance.
-/

public section

namespace Papers.arxiv_2301_06207

open scoped BigOperators
open PaperLib.Optimization.PseudoBoolean

/-! ### Section 3.3: Value Indicator Sets $L_{i,d}$, Functions $g_{i,d,\ell}$, and Theorem 10 -/

section ValueIndicatorsAndTheorem10

/-- The finite set $L_{i,d} = \{\sum_{j=i+1}^{i+R-d} s_j s_{j+d} : s \in \{-1, 1\}^N\}
\subseteq \mathbb{Z}$ of distinct values attained by the $(i, d)$ autocorrelation sum. -/
def lagValueSet (N R i d : ℕ) : Finset ℤ :=
  Finset.univ.image (bernasconiLagInt N R i d)

lemma bernasconiLagInt_mem_lagValueSet (N R i d : ℕ) (x : Fin N → Bool) :
    bernasconiLagInt N R i d x ∈ lagValueSet N R i d :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Image of `lagValueSet N R i d` under coercion to $\mathbb{R}$ equals the set of spin lag sums
$\{\sum_{j=i+1}^{i+R-d} s_j s_{j+d} : s \in \{-1, 1\}^N\}$. -/
theorem coe_lagValueSet_eq_spinSet (N R i d : ℕ) :
    ((Int.cast : ℤ → ℝ) '' (lagValueSet N R i d : Set ℤ)) =
      {ℓ : ℝ | ∃ s : Fin N → ℝ, IsSpinVector N s ∧ bernasconiSpinLagSum N R i d s = ℓ} := by
  ext ℓ
  simp only [Set.mem_image, Finset.mem_coe, lagValueSet, Finset.mem_image, Finset.mem_univ,
    true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, ⟨x, rfl⟩, rfl⟩
    exact ⟨fun k ↦ boolToSpin (x k), isSpinVector_boolToSpin N x, by simp⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨x, rfl⟩ := exists_boolToSpin_of_isSpinVector hs
    exact ⟨bernasconiLagInt N R i d x, ⟨x, rfl⟩, by simp⟩

/-- Every value $\ell \in L_{i,d}$ lies in $\{-(R-d), -(R-d)+2, \dots, (R-d)-2, R-d\}$
whenever $R \le N$, $i \le N - R$, and $d \le R$. -/
theorem lagValueSet_subset {N R i d : ℕ} (hR : R ≤ N) (hi : i ≤ N - R) (_hd : d ≤ R) :
    lagValueSet N R i d ⊆
      (Finset.range (R - d + 1)).image (fun m : ℕ ↦ -((R - d : ℕ) : ℤ) + 2 * (m : ℤ)) := by
  intro ℓ hℓ
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hℓ
  let P (j : ℕ) : Bool :=
    if h : j + d < N then x ⟨j, by omega⟩ == x ⟨j + d, h⟩ else false
  let A : Finset ℕ := (Finset.Ico i (i + (R - d))).filter (fun j ↦ P j = true)
  rw [Finset.mem_image]
  refine ⟨A.card, Finset.mem_range.mpr ?_, ?_⟩
  · have hle : A.card ≤ (Finset.Ico i (i + (R - d))).card := Finset.card_filter_le _ _
    rw [Nat.card_Ico] at hle; omega
  · rw [bernasconiLagInt_def]
    have hterm : ∀ j ∈ Finset.Ico i (i + (R - d)),
        bernasconiPairIntAt N j d x = 2 * (if P j = true then (1 : ℤ) else 0) - 1 := by
      intro j hj
      have hjN : j + d < N := add_lt_of_mem_Ico hR hi hj
      rw [bernasconiPairIntAt_of_lt hjN]
      simp only [P, hjN, ↓reduceDIte]
      cases (x ⟨j, by omega⟩ == x ⟨j + d, hjN⟩) <;> rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    have hsum1 : (∑ _j ∈ A, (1 : ℤ)) = (A.card : ℤ) := by simp
    have hsum2 : (∑ _j ∈ Finset.Ico i (i + (R - d)), (1 : ℤ)) = ((R - d : ℕ) : ℤ) := by
      simp [Nat.card_Ico]
    rw [hsum1, hsum2]; ring

/-- Upper bound $|L_{i,d}| \le R - d + 1$ on the number of distinct $(i, d)$ correlation
values. -/
theorem card_lagValueSet_le {N R i d : ℕ} (hR : R ≤ N) (hi : i ≤ N - R) (hd : d ≤ R) :
    (lagValueSet N R i d).card ≤ R - d + 1 := by
  calc
    (lagValueSet N R i d).card ≤
        ((Finset.range (R - d + 1)).image
          (fun m : ℕ ↦ -((R - d : ℕ) : ℤ) + 2 * (m : ℤ))).card :=
      Finset.card_le_card (lagValueSet_subset hR hi hd)
    _ ≤ (Finset.range (R - d + 1)).card := Finset.card_image_le
    _ = R - d + 1 := Finset.card_range _

/-- Unconditional bound on the total number of value indicators
$\sum_{(i, d) \in \mathcal{ID}} |L_{i,d}| \le (N - R + 1) R^2$. -/
theorem sum_card_lagValueSet_le (N R : ℕ) :
    (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card) ≤ (N - R + 1) * R ^ 2 := by
  by_cases hvalid : 1 ≤ R ∧ R ≤ N
  · rcases hvalid with ⟨hR1, hRN⟩
    have hle : ∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card ≤
        ∑ _p ∈ domainID N R, R := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [mem_domainID_iff] at hp
      exact (card_lagValueSet_le hRN (by omega) (by omega)).trans (by omega)
    have hcard : (domainID N R).card ≤ (N - R + 1) * R := by
      rw [domainID_def, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
      rw [show N + 1 - R - 0 = N - R + 1 by omega]
      exact Nat.mul_le_mul_left _ (Nat.sub_le R 1)
    calc
      (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card)
          ≤ ∑ _p ∈ domainID N R, R := hle
      _ = (domainID N R).card * R := by simp
      _ ≤ ((N - R + 1) * R) * R := Nat.mul_le_mul_right R hcard
      _ = (N - R + 1) * R ^ 2 := by rw [mul_assoc, sq]
  · have hemp : domainID N R = ∅ := by
      ext ⟨i, d⟩
      simp only [mem_domainID_iff, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _

/-- The value-indicator Boolean function $g_{i,d,\ell} : \{0, 1\}^N \to \{0, 1\}$. -/
def lagIndicatorFn (N R i d : ℕ) (ℓ : ℤ) (x : Fin N → Bool) : ℝ :=
  if bernasconiLagInt N R i d x = ℓ then 1 else 0

lemma lagIndicatorFn_mem_booleanFamily (N R i d : ℕ) (ℓ : ℤ) :
    lagIndicatorFn N R i d ℓ ∈ booleanFamily (Fin N) := by
  intro x; unfold lagIndicatorFn; split_ifs <;> simp

lemma lagIndicatorFn_eq_one_iff (N R i d : ℕ) (ℓ : ℤ) (x : Fin N → Bool) :
    lagIndicatorFn N R i d ℓ x = 1 ↔ bernasconiLagSum N R i d x = (ℓ : ℝ) := by
  unfold lagIndicatorFn
  rw [← coe_bernasconiLagInt, Int.cast_inj]
  split_ifs with h <;> simp [h]

/-- For each $(i, d)$ and binary vector $x \in \{0, 1\}^N$, exactly one indicator
$g_{i,d,\ell}(x)$ over $\ell \in L_{i,d}$ equals $1$. -/
lemma sum_lagIndicatorFn (N R i d : ℕ) (x : Fin N → Bool) :
    ∑ ℓ ∈ lagValueSet N R i d, lagIndicatorFn N R i d ℓ x = 1 := by
  rw [Finset.sum_eq_single (bernasconiLagInt N R i d x)]
  · simp [lagIndicatorFn]
  · intro ℓ _ hne; simp [lagIndicatorFn, hne.symm]
  · intro hnot; exact False.elim (hnot (bernasconiLagInt_mem_lagValueSet N R i d x))

lemma sum_mul_lagIndicatorFn (N R i d : ℕ) (x : Fin N → Bool) :
    ∑ ℓ ∈ lagValueSet N R i d, (ℓ : ℝ) * lagIndicatorFn N R i d ℓ x =
      bernasconiLagSum N R i d x := by
  rw [Finset.sum_eq_single (bernasconiLagInt N R i d x)]
  · simp [lagIndicatorFn]
  · intro ℓ _ hne; simp [lagIndicatorFn, hne.symm]
  · intro hnot; exact False.elim (hnot (bernasconiLagInt_mem_lagValueSet N R i d x))

lemma sum_sq_mul_lagIndicatorFn (N R i d : ℕ) (x : Fin N → Bool) :
    ∑ ℓ ∈ lagValueSet N R i d, (ℓ : ℝ) ^ 2 * lagIndicatorFn N R i d ℓ x =
      (bernasconiLagSum N R i d x) ^ 2 := by
  rw [Finset.sum_eq_single (bernasconiLagInt N R i d x)]
  · simp [lagIndicatorFn]
  · intro ℓ _ hne; simp [lagIndicatorFn, hne.symm]
  · intro hnot; exact False.elim (hnot (bernasconiLagInt_mem_lagValueSet N R i d x))

/-- Value-indicator decomposition of $f^{\text{bern}}_{N,R}$:
$$f^{\text{bern}}_{N,R}(x) =
  \sum_{(i, d) \in \mathcal{ID}} \sum_{\ell \in L_{i,d}} \ell^2 g_{i,d,\ell}(x).$$ -/
theorem bernasconiFn_eq_sum_lagIndicatorFn (N R : ℕ) (x : Fin N → Bool) :
    bernasconiFn N R x =
      ∑ p ∈ domainID N R,
        ∑ ℓ ∈ lagValueSet N R p.1 p.2, (ℓ : ℝ) ^ 2 * lagIndicatorFn N R p.1 p.2 ℓ x := by
  rw [bernasconiFn_def, domainID_def, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p _ ↦ (sum_sq_mul_lagIndicatorFn N R p.1 p.2 x).symm

/-- The values of $f^{\text{bern}}_{N,R} - 0$ lie in the partial sum set $\mathrm{pss}(w)$ of a
vector $w$ of dimension $\sum_{(i,d) \in \mathcal{ID}} |L_{i,d}|$ with entries $\ell^2$. -/
theorem bernasconiFn_range_subset_partialSumSet (N R : ℕ) :
    ∃ w : Fin (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card) → ℝ,
      Set.range (bernasconiFn N R - affineFn (0 : Fin N → ℝ) 0) ⊆ partialSumSet w := by
  classical
  let S : Finset (Σ _p : ℕ × ℕ, ℤ) :=
    (domainID N R).sigma fun p ↦ lagValueSet N R p.1 p.2
  have hcard : S.card = ∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card :=
    Finset.card_sigma _ _
  let e : Fin (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card) ≃ S :=
    (Fin.castOrderIso hcard.symm).toEquiv.trans S.equivFin.symm
  let w : Fin (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card) → ℝ :=
    fun r ↦ ((e r).1.2 : ℝ) ^ 2
  refine ⟨w, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨Finset.univ.filter (fun r ↦ lagIndicatorFn N R (e r).1.1.1 (e r).1.1.2 (e r).1.2 x = 1),
    ?_⟩
  rw [Pi.sub_apply, affineFn_zero, sub_zero, bernasconiFn_eq_sum_lagIndicatorFn]
  have hsig :
      (∑ p ∈ domainID N R,
          ∑ ℓ ∈ lagValueSet N R p.1 p.2, (ℓ : ℝ) ^ 2 * lagIndicatorFn N R p.1 p.2 ℓ x) =
        ∑ q ∈ S, (q.2 : ℝ) ^ 2 * lagIndicatorFn N R q.1.1 q.1.2 q.2 x :=
    (Finset.sum_sigma (domainID N R) (fun p ↦ lagValueSet N R p.1 p.2)
      (fun q ↦ (q.2 : ℝ) ^ 2 * lagIndicatorFn N R q.1.1 q.1.2 q.2 x)).symm
  have hequiv :
      (∑ q ∈ S.attach, (q.1.2 : ℝ) ^ 2 * lagIndicatorFn N R q.1.1.1 q.1.1.2 q.1.2 x) =
        ∑ r : Fin (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card),
          w r * lagIndicatorFn N R (e r).1.1.1 (e r).1.1.2 (e r).1.2 x :=
    (Fintype.sum_equiv e (fun r ↦ w r * lagIndicatorFn N R (e r).1.1.1 (e r).1.1.2 (e r).1.2 x)
      (fun q : S ↦ (q.1.2 : ℝ) ^ 2 * lagIndicatorFn N R q.1.1.1 q.1.1.2 q.1.2 x)
      (fun _ ↦ rfl)).symm
  rw [hsig, ← Finset.sum_attach S, hequiv, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases lagIndicatorFn_mem_booleanFamily N R (e r).1.1.1 (e r).1.1.2 (e r).1.2 x with h0 | h1
  · simp [h0]
  · simp [h1]

/-- $f^{\text{bern}}_{N,R}$ admits a linearization over $\mathcal{B}$ of size
$\sum_{(i, d) \in \mathcal{ID}} |L_{i,d}|$. -/
theorem hasLinearizationOfSize_booleanFamily_bernasconiFn (N R : ℕ) :
    HasLinearizationOfSize (booleanFamily (Fin N)) (bernasconiFn N R)
      (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card) := by
  obtain ⟨w, hw⟩ := bernasconiFn_range_subset_partialSumSet N R
  exact (hasLinearizationOfSize_booleanFamily_iff_exists_affineShift
    (bernasconiFn N R) _).mpr ⟨0, 0, w, hw⟩

/-- Natural-number linearization complexity bound
$\mathrm{lc}_{\mathcal{B}}(f^{\text{bern}}_{N,R}) \le (N - R + 1) R^2$. -/
theorem linComplexityNat_bernasconiFn_le (N R : ℕ) :
    linComplexityNat (booleanFamily (Fin N)) (bernasconiFn N R) ≤ (N - R + 1) * R ^ 2 :=
  (linComplexityNat_le_of_hasLinearizationOfSize
    (hasLinearizationOfSize_booleanFamily_bernasconiFn N R)).trans (sum_card_lagValueSet_le N R)

/-- **Theorem 10**:
For all $N, R \in \mathbb{N}$ (and in particular for $N \ge 3$ and $1 \le R \le N$), we have
$\mathrm{lc}_{\mathcal{B}}(f^{\text{bern}}_{N,R}) \le (N - R + 1) R^2$. -/
theorem thm_bernasconi_lc (N R : ℕ) :
    linComplexity (booleanFamily (Fin N)) (bernasconiFn N R) ≤
      (((N - R + 1) * R ^ 2 : ℕ) : ℕ∞) := by
  rw [← coe_linComplexityNat_eq_of_monomialFamily_subset monomialFamily_subset_booleanFamily]
  exact Nat.cast_le.mpr (linComplexityNat_bernasconiFn_le N R)

/-- Specialization of **Theorem 10** to the classical Bernasconi
model $R = N$: $\mathrm{lc}_{\mathcal{B}}(f^{\text{bern}}_{N,N}) \le N^2$. -/
theorem thm_bernasconi_lc_self (N : ℕ) :
    linComplexity (booleanFamily (Fin N)) (bernasconiFn N N) ≤ ((N ^ 2 : ℕ) : ℕ∞) := by
  simpa using thm_bernasconi_lc N N

end ValueIndicatorsAndTheorem10

/-! ### Section 3.4: Value-Indicator IP Formulations and Corollary 11 -/

section IndicatorIPModels

/-- Objective function (10a) / (11a) of the value-indicator IP formulations:
$\sum_{(i, d) \in \mathcal{ID}} \sum_{\ell \in L_{i,d}} \ell^2 z_{i,d,\ell}$. -/
def indicatorIPObj (N R : ℕ) (z : ℕ → ℕ → ℤ → ℝ) : ℝ :=
  ∑ p ∈ domainID N R, ∑ ℓ ∈ lagValueSet N R p.1 p.2, (ℓ : ℝ) ^ 2 * z p.1 p.2 ℓ

/-- Feasibility predicate for the no-good value-indicator IP formulation (10) (VING). -/
def OnlyIndicatorsIPFeasible (N R : ℕ) (x : Fin N → Bool) (z : ℕ → ℕ → ℤ → ℝ) : Prop :=
  (∀ p ∈ domainID N R, ∀ ℓ ∈ lagValueSet N R p.1 p.2,
    SatisfiesNoGood (lagIndicatorFn N R p.1 p.2 ℓ) (fun j ↦ (x j).toReal) (z p.1 p.2 ℓ)) ∧
  (∀ p ∈ domainID N R, ∀ ℓ ∈ lagValueSet N R p.1 p.2, z p.1 p.2 ℓ = 0 ∨ z p.1 p.2 ℓ = 1)

/-- Exactness of the no-good constraints in formulation (10) (VING):
$(x, z)$ is feasible for (10) iff
$z_{i,d,\ell} = g_{i,d,\ell}(x)$ for all $(i, d) \in \mathcal{ID}$ and $\ell \in L_{i,d}$. -/
theorem onlyIndicatorsIPFeasible_iff (N R : ℕ) (x : Fin N → Bool) (z : ℕ → ℕ → ℤ → ℝ) :
    OnlyIndicatorsIPFeasible N R x z ↔
      ∀ p ∈ domainID N R, ∀ ℓ ∈ lagValueSet N R p.1 p.2,
        z p.1 p.2 ℓ = lagIndicatorFn N R p.1 p.2 ℓ x := by
  unfold OnlyIndicatorsIPFeasible
  constructor
  · rintro ⟨hng, hbin⟩ p hp ℓ hℓ
    have h01 := hbin p hp ℓ hℓ
    have hz0 : 0 ≤ z p.1 p.2 ℓ := by rcases h01 with h | h <;> linarith
    have hz1 : z p.1 p.2 ℓ ≤ 1 := by rcases h01 with h | h <;> linarith
    exact (satisfiesNoGood_toReal_iff (lagIndicatorFn_mem_booleanFamily N R p.1 p.2 ℓ)
      x hz0 hz1).mp (hng p hp ℓ hℓ)
  · intro heq
    refine ⟨fun p hp ℓ hℓ ↦ ?_, fun p hp ℓ hℓ ↦ ?_⟩
    · rw [heq p hp ℓ hℓ]
      have h01 := lagIndicatorFn_mem_booleanFamily N R p.1 p.2 ℓ x
      have hz0 : 0 ≤ lagIndicatorFn N R p.1 p.2 ℓ x := by rcases h01 with h | h <;> linarith
      have hz1 : lagIndicatorFn N R p.1 p.2 ℓ x ≤ 1 := by rcases h01 with h | h <;> linarith
      exact (satisfiesNoGood_toReal_iff (lagIndicatorFn_mem_booleanFamily N R p.1 p.2 ℓ)
        x hz0 hz1).mpr rfl
    · rw [heq p hp ℓ hℓ]
      exact lagIndicatorFn_mem_booleanFamily N R p.1 p.2 ℓ x

theorem indicatorIPObj_eq_of_onlyIndicatorsIPFeasible {N R : ℕ} {x : Fin N → Bool}
    {z : ℕ → ℕ → ℤ → ℝ} (h : OnlyIndicatorsIPFeasible N R x z) :
    indicatorIPObj N R z = bernasconiFn N R x := by
  have heq := (onlyIndicatorsIPFeasible_iff N R x z).mp h
  unfold indicatorIPObj
  rw [bernasconiFn_eq_sum_lagIndicatorFn]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [heq p hp ℓ hℓ]

theorem onlyIndicatorsIPObj_image_eq_range_bernasconiFn (N R : ℕ) :
    {v : ℝ | ∃ (x : Fin N → Bool) (z : ℕ → ℕ → ℤ → ℝ),
      OnlyIndicatorsIPFeasible N R x z ∧ indicatorIPObj N R z = v} =
      Set.range (bernasconiFn N R) := by
  ext v
  simp only [Set.mem_ofPred, Set.mem_range]
  constructor
  · rintro ⟨x, z, hz, rfl⟩
    exact ⟨x, (indicatorIPObj_eq_of_onlyIndicatorsIPFeasible hz).symm⟩
  · rintro ⟨x, rfl⟩
    have hfeas :
        OnlyIndicatorsIPFeasible N R x (fun i d ℓ ↦ lagIndicatorFn N R i d ℓ x) :=
      (onlyIndicatorsIPFeasible_iff N R x _).mpr fun _ _ _ _ ↦ rfl
    exact ⟨x, fun i d ℓ ↦ lagIndicatorFn N R i d ℓ x, hfeas,
      indicatorIPObj_eq_of_onlyIndicatorsIPFeasible hfeas⟩

/-- Exact equivalence of objective value sets between the VING IP (10) and the spin
problem (7). -/
theorem onlyIndicatorsIPObj_image_eq_spinObj (N R : ℕ) :
    {v : ℝ | ∃ (x : Fin N → Bool) (z : ℕ → ℕ → ℤ → ℝ),
      OnlyIndicatorsIPFeasible N R x z ∧ indicatorIPObj N R z = v} =
      {v : ℝ | ∃ s : Fin N → ℝ, IsSpinVector N s ∧ bernasconiSpinObj N R s = v} := by
  rw [onlyIndicatorsIPObj_image_eq_range_bernasconiFn,
    bernasconiSpinObj_image_eq_range_bernasconiFn]

/-- Total number of variables $N + \sum_{(i,d) \in \mathcal{ID}} |L_{i,d}|$ in
the VING IP (10). -/
def onlyIndicatorsIPNumVars (N R : ℕ) : ℕ :=
  N + ∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card

/-- Total number of no-good linear inequalities
$2^N \sum_{(i,d) \in \mathcal{ID}} |L_{i,d}|$ in the VING IP (10). -/
def onlyIndicatorsIPNumConstraints (N R : ℕ) : ℕ :=
  (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card) * 2 ^ N

private lemma le_sub_add_one_mul_sq {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R ≤ N) :
    N ≤ (N - R + 1) * R ^ 2 := by
  have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR1
  have h1 : N - R ≤ (N - R) * R ^ 2 := Nat.le_mul_of_pos_right (N - R) hR2
  have h2 : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left R hR1
  have h3 : N = (N - R) + R := by omega
  calc
    N = (N - R) + R := h3
    _ ≤ (N - R) * R ^ 2 + R ^ 2 := add_le_add h1 h2
    _ = (N - R + 1) * R ^ 2 := by ring

theorem onlyIndicatorsIPNumVars_le {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R ≤ N) :
    onlyIndicatorsIPNumVars N R ≤ 2 * (N - R + 1) * R ^ 2 := by
  unfold onlyIndicatorsIPNumVars
  have h1 : N ≤ (N - R + 1) * R ^ 2 := le_sub_add_one_mul_sq hR1 hRN
  have h2 := sum_card_lagValueSet_le N R
  linarith

theorem onlyIndicatorsIPNumVars_le_of_lt {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R < N) :
    onlyIndicatorsIPNumVars N R ≤ 4 * (N - R) * R ^ 2 := by
  have h1 := onlyIndicatorsIPNumVars_le hR1 hRN.le
  have h2 : N - R + 1 ≤ 2 * (N - R) := by omega
  calc
    onlyIndicatorsIPNumVars N R ≤ 2 * (N - R + 1) * R ^ 2 := h1
    _ ≤ 2 * (2 * (N - R)) * R ^ 2 := by gcongr
    _ = 4 * (N - R) * R ^ 2 := by ring

private lemma one_le_sum_of_mem_of_nonempty {α β : Type*}
    (s : Finset α) (g : α → Finset β) {a : α} (ha : a ∈ s) {b : β} (hb : b ∈ g a) :
    1 ≤ ∑ p ∈ s, (g p).card := by
  have hpos : 1 ≤ (g a).card := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨b, hb⟩)
  exact hpos.trans (Finset.single_le_sum (f := fun p ↦ (g p).card) (fun _ _ ↦ Nat.zero_le _) ha)

theorem exp_le_onlyIndicatorsIPNumConstraints {N R : ℕ} (_hN : 2 ≤ N)
    (hR2 : 2 ≤ R) (hRN : R ≤ N) :
    2 ^ N ≤ onlyIndicatorsIPNumConstraints N R := by
  unfold onlyIndicatorsIPNumConstraints
  have hmem : (0, 1) ∈ domainID N R := mem_domainID_iff.mpr ⟨by omega, le_rfl, by omega⟩
  have hsum : 1 ≤ ∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card :=
    one_le_sum_of_mem_of_nonempty (domainID N R) (fun p ↦ lagValueSet N R p.1 p.2) hmem
      (bernasconiLagInt_mem_lagValueSet N R 0 1 (fun _ ↦ false))
  calc
    2 ^ N = 1 * 2 ^ N := (one_mul _).symm
    _ ≤ (∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card) * 2 ^ N :=
      Nat.mul_le_mul_right (2 ^ N) hsum

/-- Pairwise product-indicator linear inequalities (11b)–(11e) enforcing
$y_{i,j} = 1 \iff x_i = x_j$. -/
def SatisfiesQuadIndicator (xi xj yij : ℝ) : Prop :=
  1 - yij ≤ xi + xj ∧
    yij - 1 ≤ xi - xj ∧
    yij - 1 ≤ -xi + xj ∧
    xi + xj ≤ yij + 1

/-- For $x_i, x_j \in \{0, 1\}$ and $y_{i,j} \in \{0, 1\}$, constraints (11b)–(11e) hold iff
$y_{i,j} = 1 \iff x_i = x_j$. -/
theorem satisfiesQuadIndicator_toReal_iff_eq_ite (bi bj : Bool) {yij : ℝ}
    (hy : yij = 0 ∨ yij = 1) :
    SatisfiesQuadIndicator bi.toReal bj.toReal yij ↔ yij = if bi = bj then 1 else 0 := by
  rcases hy with rfl | rfl <;> cases bi <;> cases bj <;>
    unfold SatisfiesQuadIndicator <;> norm_num

/-- For $x_i, x_j \in \{0, 1\}$ and $y_{i,j} \in \{0, 1\}$, constraints (11b)–(11e) hold iff
$2 y_{i,j} - 1 = (2 x_i - 1)(2 x_j - 1)$. -/
theorem satisfiesQuadIndicator_toReal_iff (bi bj : Bool) {yij : ℝ}
    (hy : yij = 0 ∨ yij = 1) :
    SatisfiesQuadIndicator bi.toReal bj.toReal yij ↔
      2 * yij - 1 = boolToSpin bi * boolToSpin bj := by
  rcases hy with rfl | rfl <;> cases bi <;> cases bj <;>
    unfold SatisfiesQuadIndicator <;> simp only [boolToSpin_false, boolToSpin_true] <;> norm_num

/-- The finite set of ordered index pairs $(i, j)$ with $i < j < i + R$ used in the hybrid
VIQ formulation (11). -/
def viqPairs (N R : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.1 < p.1.1 + R

lemma mem_viqPairs_iff {N R : ℕ} {p : Fin N × Fin N} :
    p ∈ viqPairs N R ↔ p.1.1 < p.2.1 ∧ p.2.1 < p.1.1 + R := by
  simp [viqPairs]

theorem card_viqPairs_le (N R : ℕ) : (viqPairs N R).card ≤ N * (R - 1) := by
  let T : Finset (ℕ × ℕ) := Finset.Ico 0 N ×ˢ Finset.Ico 0 (R - 1)
  let f : Fin N × Fin N → ℕ × ℕ := fun p ↦ (p.1.1, p.2.1 - p.1.1 - 1)
  have hmap : ∀ p ∈ viqPairs N R, f p ∈ T := by
    intro p hp
    rw [mem_viqPairs_iff] at hp
    simp only [T, f, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, p.1.2⟩, ⟨Nat.zero_le _, by omega⟩⟩
  have hinj : Set.InjOn f (viqPairs N R : Set (Fin N × Fin N)) := by
    intro p hp q hq hEq
    rw [Finset.mem_coe, mem_viqPairs_iff] at hp hq
    have hfst : p.1.1 = q.1.1 := congr_arg Prod.fst hEq
    have hsnd : p.2.1 - p.1.1 - 1 = q.2.1 - q.1.1 - 1 := congr_arg Prod.snd hEq
    exact Prod.ext (Fin.ext hfst) (Fin.ext (by omega))
  calc
    (viqPairs N R).card ≤ T.card := Finset.card_le_card_of_injOn f hmap hinj
    _ = N * (R - 1) := by simp [T]

/-- Feasibility predicate for the quadratic-size value-indicator IP formulation (11) (VIQ). -/
def IndicatorIPFeasible (N R : ℕ) (x : Fin N → Bool)
    (y : Fin N → Fin N → ℝ) (z : ℕ → ℕ → ℤ → ℝ) : Prop :=
  (∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + R →
    SatisfiesQuadIndicator (x i).toReal (x j).toReal (y i j)) ∧
  (∀ p ∈ domainID N R, ∑ ℓ ∈ lagValueSet N R p.1 p.2, z p.1 p.2 ℓ = 1) ∧
  (∀ p ∈ domainID N R,
    (∑ j ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
      (if h : j + p.2 < N then 2 * y ⟨j, by omega⟩ ⟨j + p.2, h⟩ - 1 else 0)) =
      ∑ ℓ ∈ lagValueSet N R p.1 p.2, (ℓ : ℝ) * z p.1 p.2 ℓ) ∧
  (∀ i j : Fin N, i.1 < j.1 → j.1 < i.1 + R → y i j = 0 ∨ y i j = 1) ∧
  (∀ p ∈ domainID N R, ∀ ℓ ∈ lagValueSet N R p.1 p.2, z p.1 p.2 ℓ = 0 ∨ z p.1 p.2 ℓ = 1)

private lemma eq_ite_of_sum_eq_one_of_sum_mul_eq {S : Finset ℤ} {f : ℤ → ℝ} {ℓ₀ : ℤ}
    (hbin : ∀ ℓ ∈ S, f ℓ = 0 ∨ f ℓ = 1)
    (hsum1 : ∑ ℓ ∈ S, f ℓ = 1)
    (hsum_mul : ∑ ℓ ∈ S, (ℓ : ℝ) * f ℓ = (ℓ₀ : ℝ)) :
    ∀ ℓ ∈ S, f ℓ = if ℓ₀ = ℓ then 1 else 0 := by
  classical
  have hnn : ∀ ℓ ∈ S, 0 ≤ f ℓ := fun ℓ hℓ ↦ by rcases hbin ℓ hℓ with h | h <;> linarith
  obtain ⟨ℓ₁, hℓ₁, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ ℓ ∈ S, f ℓ ≠ 0)
  have hf1 : f ℓ₁ = 1 := by
    rcases hbin ℓ₁ hℓ₁ with h | h
    · exact False.elim (hne0 h)
    · exact h
  have hall : ∀ ℓ ∈ S, f ℓ = if ℓ = ℓ₁ then 1 else 0 := by
    intro ℓ hℓ
    by_cases hEq : ℓ = ℓ₁
    · subst hEq; simp [hf1]
    · simp only [hEq, ↓reduceIte]
      have hsub : ({ℓ₁, ℓ} : Finset ℤ) ⊆ S := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact hℓ₁
        · rw [Finset.mem_singleton.mp hm']; exact hℓ
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ ↦ hnn m hm)
      rw [Finset.sum_pair (Ne.symm hEq), hf1, hsum1] at hle
      have h0 := hnn ℓ hℓ
      linarith
  have hℓ₁_eq : ℓ₁ = ℓ₀ := by
    have hcalc : ∑ ℓ ∈ S, (ℓ : ℝ) * f ℓ = (ℓ₁ : ℝ) := by
      rw [Finset.sum_eq_single ℓ₁]
      · rw [hf1, mul_one]
      · intro ℓ hℓ hne; rw [hall ℓ hℓ]; simp [hne]
      · intro hnot; exact False.elim (hnot hℓ₁)
    rw [hcalc] at hsum_mul
    exact Int.cast_injective hsum_mul
  subst hℓ₁_eq
  intro ℓ hℓ
  rw [hall ℓ hℓ]
  rcases eq_or_ne ℓ ℓ₁ with rfl | hne
  · simp
  · simp [hne, Ne.symm hne]

/-- First part of **Corollary 11**:
for any feasible solution $(x, y, z)$ of the VIQ IP (11),
$z_{i,d,\ell} = g_{i,d,\ell}(x)$ for all $(i, d) \in \mathcal{ID}$ and $\ell \in L_{i,d}$. -/
theorem eq_lagIndicatorFn_of_indicatorIPFeasible {N R : ℕ} {x : Fin N → Bool}
    {y : Fin N → Fin N → ℝ} {z : ℕ → ℕ → ℤ → ℝ}
    (h : IndicatorIPFeasible N R x y z)
    {p : ℕ × ℕ} (hp : p ∈ domainID N R) {ℓ : ℤ} (hℓ : ℓ ∈ lagValueSet N R p.1 p.2) :
    z p.1 p.2 ℓ = lagIndicatorFn N R p.1 p.2 ℓ x := by
  rcases h with ⟨hquad, hconv, hind, hybin, hzbin⟩
  have hp_mem := mem_domainID_iff.mp hp
  have hsum_y :
      (∑ j ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
        (if h : j + p.2 < N then 2 * y ⟨j, by omega⟩ ⟨j + p.2, h⟩ - 1 else 0)) =
        (bernasconiLagInt N R p.1 p.2 x : ℝ) := by
    rw [coe_bernasconiLagInt, bernasconiLagSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j + p.2 < N := add_lt_of_mem_domainID hp hj
    simp only [hjN, ↓reduceDIte]
    rw [bernasconiPairAt_of_lt hjN]
    have hlt1 : (⟨j, by omega⟩ : Fin N).1 < (⟨j + p.2, hjN⟩ : Fin N).1 := by
      dsimp; omega
    have hlt2 : (⟨j + p.2, hjN⟩ : Fin N).1 < (⟨j, by omega⟩ : Fin N).1 + R := by
      dsimp; omega
    have hq := (satisfiesQuadIndicator_toReal_iff
      (x ⟨j, by omega⟩) (x ⟨j + p.2, hjN⟩)
      (hybin ⟨j, by omega⟩ ⟨j + p.2, hjN⟩ hlt1 hlt2)).mp
      (hquad ⟨j, by omega⟩ ⟨j + p.2, hjN⟩ hlt1 hlt2)
    rw [hq, ← pairCorrFn_eq_boolToSpin_mul]
  have hsum_z : ∑ m ∈ lagValueSet N R p.1 p.2, (m : ℝ) * z p.1 p.2 m =
      (bernasconiLagInt N R p.1 p.2 x : ℝ) := by
    rw [← hind p hp, hsum_y]
  exact eq_ite_of_sum_eq_one_of_sum_mul_eq (hzbin p hp) (hconv p hp) hsum_z ℓ hℓ

/-- Second part of **Corollary 11**:
for any feasible solution $(x, y, z)$ of the VIQ IP (11), the IP objective (11a)
equals $f^{\text{bern}}_{N,R}(x)$. -/
theorem indicatorIPObj_eq_bernasconiFn_of_indicatorIPFeasible {N R : ℕ} {x : Fin N → Bool}
    {y : Fin N → Fin N → ℝ} {z : ℕ → ℕ → ℤ → ℝ}
    (h : IndicatorIPFeasible N R x y z) :
    indicatorIPObj N R z = bernasconiFn N R x := by
  unfold indicatorIPObj
  rw [bernasconiFn_eq_sum_lagIndicatorFn]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [eq_lagIndicatorFn_of_indicatorIPFeasible h hp hℓ]

/-- Canonical pairwise agreement indicator $y_{i,j}(x) = \mathbf{1}[x_i = x_j]$ witnessing
feasibility of the VIQ IP (11). -/
def canonicalPairIndicator {N : ℕ} (x : Fin N → Bool) (i j : Fin N) : ℝ :=
  if x i = x j then 1 else 0

theorem indicatorIPFeasible_canonical (N R : ℕ) (x : Fin N → Bool) :
    IndicatorIPFeasible N R x (canonicalPairIndicator x)
      (fun i d ℓ ↦ lagIndicatorFn N R i d ℓ x) := by
  have hybin : ∀ i j : Fin N, canonicalPairIndicator x i j = 0 ∨
      canonicalPairIndicator x i j = 1 := by
    intro i j; unfold canonicalPairIndicator; split_ifs <;> simp
  refine ⟨fun i j _ _ ↦ ?_, fun p _ ↦ sum_lagIndicatorFn N R p.1 p.2 x,
    fun p hp ↦ ?_, fun i j _ _ ↦ hybin i j,
    fun p _ ℓ _ ↦ lagIndicatorFn_mem_booleanFamily N R p.1 p.2 ℓ x⟩
  · rw [satisfiesQuadIndicator_toReal_iff_eq_ite (x i) (x j) (hybin i j)]; rfl
  · rw [sum_mul_lagIndicatorFn, bernasconiLagSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j + p.2 < N := add_lt_of_mem_domainID hp hj
    simp only [hjN, ↓reduceDIte]
    rw [bernasconiPairAt_of_lt hjN, pairCorrFn_eq_ite]
    unfold canonicalPairIndicator
    by_cases h : x ⟨j, by omega⟩ = x ⟨j + p.2, hjN⟩
    · simp [h]; norm_num
    · simp [h]

theorem indicatorIPObj_image_eq_range_bernasconiFn (N R : ℕ) :
    {v : ℝ | ∃ (x : Fin N → Bool) (y : Fin N → Fin N → ℝ) (z : ℕ → ℕ → ℤ → ℝ),
      IndicatorIPFeasible N R x y z ∧ indicatorIPObj N R z = v} =
      Set.range (bernasconiFn N R) := by
  ext v
  simp only [Set.mem_ofPred, Set.mem_range]
  constructor
  · rintro ⟨x, y, z, hfeas, rfl⟩
    exact ⟨x, (indicatorIPObj_eq_bernasconiFn_of_indicatorIPFeasible hfeas).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, canonicalPairIndicator x, fun i d ℓ ↦ lagIndicatorFn N R i d ℓ x,
      indicatorIPFeasible_canonical N R x,
      indicatorIPObj_eq_bernasconiFn_of_indicatorIPFeasible
        (indicatorIPFeasible_canonical N R x)⟩

theorem indicatorIPObj_image_eq_spinObj (N R : ℕ) :
    {v : ℝ | ∃ (x : Fin N → Bool) (y : Fin N → Fin N → ℝ) (z : ℕ → ℕ → ℤ → ℝ),
      IndicatorIPFeasible N R x y z ∧ indicatorIPObj N R z = v} =
      {v : ℝ | ∃ s : Fin N → ℝ, IsSpinVector N s ∧ bernasconiSpinObj N R s = v} := by
  rw [indicatorIPObj_image_eq_range_bernasconiFn,
    bernasconiSpinObj_image_eq_range_bernasconiFn]

/-- Total number of variables
$N + |\{(i,j) : i < j < i + R\}| + \sum_{(i,d) \in \mathcal{ID}} |L_{i,d}|$ in
the VIQ IP (11). -/
def indicatorIPNumVars (N R : ℕ) : ℕ :=
  N + (viqPairs N R).card + ∑ p ∈ domainID N R, (lagValueSet N R p.1 p.2).card

/-- Total number of linear constraints $4 |\{(i,j) : i < j < i + R\}| + 2 |\mathcal{ID}|$ in
the VIQ IP (11). -/
def indicatorIPNumConstraints (N R : ℕ) : ℕ :=
  4 * (viqPairs N R).card + 2 * (domainID N R).card

private lemma mul_sub_one_le_sub_add_one_mul_sq {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R ≤ N) :
    N * (R - 1) ≤ (N - R + 1) * R ^ 2 := by
  have h1 : R - 1 ≤ R ^ 2 := by
    have hR : R - 1 ≤ R := Nat.sub_le R 1
    have hR' : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left R hR1
    exact hR.trans hR'
  have h2 : (N - R) * (R - 1) ≤ (N - R) * R ^ 2 := Nat.mul_le_mul_left (N - R) h1
  have h3 : R * (R - 1) ≤ R ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left R (Nat.sub_le R 1)
  have hN : N = (N - R) + R := by omega
  calc
    N * (R - 1) = ((N - R) + R) * (R - 1) := by conv_lhs => rw [hN]
    _ = (N - R) * (R - 1) + R * (R - 1) := add_mul _ _ _
    _ ≤ (N - R) * R ^ 2 + R ^ 2 := add_le_add h2 h3
    _ = (N - R + 1) * R ^ 2 := by ring

theorem indicatorIPNumVars_le {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R ≤ N) :
    indicatorIPNumVars N R ≤ 3 * (N - R + 1) * R ^ 2 := by
  unfold indicatorIPNumVars
  have h1 := le_sub_add_one_mul_sq hR1 hRN
  have h2 := (card_viqPairs_le N R).trans (mul_sub_one_le_sub_add_one_mul_sq hR1 hRN)
  have h3 := sum_card_lagValueSet_le N R
  linarith

theorem indicatorIPNumVars_le_of_lt {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R < N) :
    indicatorIPNumVars N R ≤ 6 * (N - R) * R ^ 2 := by
  have h1 := indicatorIPNumVars_le hR1 hRN.le
  have h2 : N - R + 1 ≤ 2 * (N - R) := by omega
  calc
    indicatorIPNumVars N R ≤ 3 * (N - R + 1) * R ^ 2 := h1
    _ ≤ 3 * (2 * (N - R)) * R ^ 2 := by gcongr
    _ = 6 * (N - R) * R ^ 2 := by ring

theorem indicatorIPNumConstraints_le {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R ≤ N) :
    indicatorIPNumConstraints N R ≤ 6 * (N - R + 1) * R ^ 2 := by
  unfold indicatorIPNumConstraints
  have h1 := (card_viqPairs_le N R).trans (mul_sub_one_le_sub_add_one_mul_sq hR1 hRN)
  have hdom : (domainID N R).card ≤ (N - R + 1) * R ^ 2 := by
    rw [domainID_def, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
    rw [show N + 1 - R - 0 = N - R + 1 by omega]
    have hR' : R - 1 ≤ R ^ 2 :=
      (Nat.sub_le R 1).trans (by rw [sq]; exact Nat.le_mul_of_pos_left R hR1)
    exact Nat.mul_le_mul_left _ hR'
  linarith

theorem indicatorIPNumConstraints_le_of_lt {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R < N) :
    indicatorIPNumConstraints N R ≤ 12 * (N - R) * R ^ 2 := by
  have h1 := indicatorIPNumConstraints_le hR1 hRN.le
  have h2 : N - R + 1 ≤ 2 * (N - R) := by omega
  calc
    indicatorIPNumConstraints N R ≤ 6 * (N - R + 1) * R ^ 2 := h1
    _ ≤ 6 * (2 * (N - R)) * R ^ 2 := by gcongr
    _ = 12 * (N - R) * R ^ 2 := by ring

/-- The number of ordered index pairs $(i, j)$ with $0 \le i < j < N$ is
$N (N - 1) / 2$. -/
theorem card_lt_pairs_eq (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card = N * (N - 1) / 2 := by
  classical
  let S := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  let T := Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1
  let D := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2
  have hST : T.card = S.card := by
    have hmap : T = S.map (Equiv.prodComm (Fin N) (Fin N)).toEmbedding := by
      ext ⟨a, b⟩; simp [S, T]
    rw [hmap, Finset.card_map]
  have hD : D.card = N := by
    have hmap : D = Finset.univ.map
        ⟨fun i : Fin N ↦ (i, i), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
      ext ⟨a, b⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨a, Prod.ext rfl h⟩,
        fun ⟨_, hx⟩ ↦ (congr_arg Prod.fst hx).symm.trans (congr_arg Prod.snd hx)⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdisjST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hS hT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    exact lt_asymm hS hT
  have hdisjSTD : Disjoint (S ∪ T) D := by
    rw [Finset.disjoint_left]
    intro p hST' hD'
    simp only [S, T, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at hST' hD'
    rcases hST' with h1 | h2 <;> omega
  have hunion : (S ∪ T) ∪ D = Finset.univ := by
    ext ⟨a, b⟩
    simp only [S, T, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hsum : S.card + T.card + D.card = N * N := by
    rw [← Finset.card_union_of_disjoint hdisjST, ← Finset.card_union_of_disjoint hdisjSTD,
      hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hST, hD] at hsum
  have h2 : 2 * S.card = N * (N - 1) := by
    cases N with
    | zero => simp only [mul_zero, add_zero] at hsum; omega
    | succ m => simp only [Nat.add_sub_cancel]; nlinarith
  exact (Nat.mul_div_cancel_left S.card (by decide)).symm.trans (congr_arg (· / 2) h2)

lemma viqPairs_self_eq (N : ℕ) :
    viqPairs N N = Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 := by
  ext p
  simp only [viqPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_lt_of_le p.2.2 (Nat.le_add_left N p.1.1)⟩⟩

lemma card_viqPairs_self (N : ℕ) :
    (viqPairs N N).card = N * (N - 1) / 2 := by
  rw [viqPairs_self_eq, card_lt_pairs_eq]

lemma card_domainID_self (N : ℕ) :
    (domainID N N).card = N - 1 := by
  cases N with
  | zero => rw [domainID_def]; simp
  | succ m =>
    rw [domainID_def, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
    simp

theorem indicatorIPNumVars_self_le (N : ℕ) :
    indicatorIPNumVars N N ≤ 2 * N ^ 2 := by
  unfold indicatorIPNumVars
  rw [card_viqPairs_self]
  have h1 : N + N * (N - 1) / 2 ≤ N ^ 2 := by
    have hdiv : N * (N - 1) / 2 ≤ N * (N - 1) := Nat.div_le_self _ 2
    have hmul : N + N * (N - 1) ≤ N ^ 2 := by
      cases N with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, sq]; linarith
    omega
  have h2 : (∑ p ∈ domainID N N, (lagValueSet N N p.1 p.2).card) ≤ N ^ 2 := by
    simpa using sum_card_lagValueSet_le N N
  omega

theorem indicatorIPNumConstraints_self_le (N : ℕ) :
    indicatorIPNumConstraints N N ≤ 2 * N ^ 2 := by
  unfold indicatorIPNumConstraints
  rw [card_viqPairs_self, card_domainID_self]
  have hdiv : 2 * (N * (N - 1) / 2) ≤ N * (N - 1) := Nat.mul_div_le (N * (N - 1)) 2
  have h4 : 4 * (N * (N - 1) / 2) ≤ 2 * (N * (N - 1)) := by omega
  have hquad : 2 * (N * (N - 1)) + 2 * (N - 1) ≤ 2 * N ^ 2 := by
    cases N with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, sq]; nlinarith
  omega

/-- **Corollary 11**:
For all $1 \le R \le N$ (and in particular for $N \ge 3$), the integer program
(11) (VIQ) correctly models the spin problem (7) and has at most
$3 (N - R + 1) R^2$ variables and $6 (N - R + 1) R^2$ constraints. -/
theorem thm_indicators_ip (N R : ℕ) (hR1 : 1 ≤ R) (hRN : R ≤ N) :
    (∀ (x : Fin N → Bool) (y : Fin N → Fin N → ℝ) (z : ℕ → ℕ → ℤ → ℝ),
      IndicatorIPFeasible N R x y z → indicatorIPObj N R z = bernasconiFn N R x) ∧
    (∀ x : Fin N → Bool, ∃ (y : Fin N → Fin N → ℝ) (z : ℕ → ℕ → ℤ → ℝ),
      IndicatorIPFeasible N R x y z ∧ indicatorIPObj N R z = bernasconiFn N R x) ∧
    ({v : ℝ | ∃ (x : Fin N → Bool) (y : Fin N → Fin N → ℝ) (z : ℕ → ℕ → ℤ → ℝ),
        IndicatorIPFeasible N R x y z ∧ indicatorIPObj N R z = v} =
      {v : ℝ | ∃ s : Fin N → ℝ, IsSpinVector N s ∧ bernasconiSpinObj N R s = v}) ∧
    indicatorIPNumVars N R ≤ 3 * (N - R + 1) * R ^ 2 ∧
    indicatorIPNumConstraints N R ≤ 6 * (N - R + 1) * R ^ 2 :=
  ⟨fun _ _ _ h ↦ indicatorIPObj_eq_bernasconiFn_of_indicatorIPFeasible h,
    fun x ↦ ⟨canonicalPairIndicator x, fun i d ℓ ↦ lagIndicatorFn N R i d ℓ x,
      indicatorIPFeasible_canonical N R x,
      indicatorIPObj_eq_bernasconiFn_of_indicatorIPFeasible
        (indicatorIPFeasible_canonical N R x)⟩,
    indicatorIPObj_image_eq_spinObj N R,
    indicatorIPNumVars_le hR1 hRN,
    indicatorIPNumConstraints_le hR1 hRN⟩

/-- Asymptotic $\mathcal{O}((N - R(N) + 1) R(N)^2)$ formulation-size statement for Corollary 11. -/
theorem thm_indicators_ip_isBigO (R : ℕ → ℕ)
    (hR : ∀ᶠ N in Filter.atTop, 1 ≤ R N ∧ R N ≤ N) :
    ((fun N : ℕ ↦ (indicatorIPNumVars N (R N) : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ ((N - R N + 1 : ℕ) : ℝ) * (R N : ℝ) ^ 2) ∧
    ((fun N : ℕ ↦ (indicatorIPNumConstraints N (R N) : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ ((N - R N + 1 : ℕ) : ℝ) * (R N : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound (3 : ℝ) ?_, Asymptotics.IsBigO.of_bound (6 : ℝ) ?_⟩
  · filter_upwards [hR] with N ⟨hR1, hRN⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))]
    have hle := indicatorIPNumVars_le hR1 hRN
    exact_mod_cast (by simpa [mul_assoc] using hle :
      indicatorIPNumVars N (R N) ≤ 3 * ((N - R N + 1) * (R N) ^ 2))
  · filter_upwards [hR] with N ⟨hR1, hRN⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))]
    have hle := indicatorIPNumConstraints_le hR1 hRN
    exact_mod_cast (by simpa [mul_assoc] using hle :
      indicatorIPNumConstraints N (R N) ≤ 6 * ((N - R N + 1) * (R N) ^ 2))

/-- Asymptotic $\mathcal{O}((N - R(N)) R(N)^2)$ formulation-size statement when $1 \le R(N) < N$
eventually. -/
theorem thm_indicators_ip_isBigO_of_lt (R : ℕ → ℕ)
    (hR : ∀ᶠ N in Filter.atTop, 1 ≤ R N ∧ R N < N) :
    ((fun N : ℕ ↦ (indicatorIPNumVars N (R N) : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ ((N - R N : ℕ) : ℝ) * (R N : ℝ) ^ 2) ∧
    ((fun N : ℕ ↦ (indicatorIPNumConstraints N (R N) : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ ((N - R N : ℕ) : ℝ) * (R N : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound (6 : ℝ) ?_, Asymptotics.IsBigO.of_bound (12 : ℝ) ?_⟩
  · filter_upwards [hR] with N ⟨hR1, hRN⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))]
    have hle := indicatorIPNumVars_le_of_lt hR1 hRN
    exact_mod_cast (by simpa [mul_assoc] using hle :
      indicatorIPNumVars N (R N) ≤ 6 * ((N - R N) * (R N) ^ 2))
  · filter_upwards [hR] with N ⟨hR1, hRN⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))]
    have hle := indicatorIPNumConstraints_le_of_lt hR1 hRN
    exact_mod_cast (by simpa [mul_assoc] using hle :
      indicatorIPNumConstraints N (R N) ≤ 12 * ((N - R N) * (R N) ^ 2))

/-- Asymptotic $\mathcal{O}(N^2)$ formulation-size statement at $R(N) = N$. -/
theorem thm_indicators_ip_self_isBigO :
    ((fun N : ℕ ↦ (indicatorIPNumVars N N : ℝ)) =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ 2) ∧
    ((fun N : ℕ ↦ (indicatorIPNumConstraints N N : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound (2 : ℝ) (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩),
    Asymptotics.IsBigO.of_bound (2 : ℝ) (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)⟩
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    exact_mod_cast indicatorIPNumVars_self_le N
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    exact_mod_cast indicatorIPNumConstraints_self_le N

/-- Nonnegativity of the objective of the VIQ IP (11) on any point $z \ge 0$ of the LP
relaxation. -/
theorem indicatorIPObj_nonneg {N R : ℕ} {z : ℕ → ℕ → ℤ → ℝ}
    (hz : ∀ p ∈ domainID N R, ∀ ℓ ∈ lagValueSet N R p.1 p.2, 0 ≤ z p.1 p.2 ℓ) :
    0 ≤ indicatorIPObj N R z := by
  unfold indicatorIPObj
  refine Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun ℓ hℓ ↦ ?_
  exact mul_nonneg (sq_nonneg _) (hz p hp ℓ hℓ)

end IndicatorIPModels

/-! ### Boundary Counterexample and Unconditional Non-Vacuity Witness -/

section BoundaryAndNonvacuity

theorem onlyIndicatorsIPNumVars_self_ge (N : ℕ) :
    N ≤ onlyIndicatorsIPNumVars N N := by
  unfold onlyIndicatorsIPNumVars; omega

theorem indicatorIPNumVars_self_ge (N : ℕ) :
    N ≤ indicatorIPNumVars N N := by
  unfold indicatorIPNumVars; omega

theorem indicatorIPNumConstraints_self_ge (N : ℕ) :
    2 * (N - 1) ≤ indicatorIPNumConstraints N N := by
  unfold indicatorIPNumConstraints
  rw [card_domainID_self]
  omega

/-- Concrete boundary witness for the literal `(N - R) * R ^ 2` bound in Corollary 11:
at $R = N \ge 3$, $(N - R) R^2 = 0$ whereas `onlyIndicatorsIPNumVars N N ≥ N > 0`,
`indicatorIPNumVars N N ≥ N > 0`, and `indicatorIPNumConstraints N N ≥ 2 * (N - 1) > 0`. -/
theorem boundary_counterexample_indicators_ip_self (C N : ℕ) (hN : 3 ≤ N) :
    let R := N
    (N - R) * R ^ 2 = 0 ∧
      C * ((N - R) * R ^ 2) < indicatorIPNumVars N R ∧
      C * ((N - R) * R ^ 2) < indicatorIPNumConstraints N R := by
  intro R
  have hzero : (N - R) * R ^ 2 = 0 := by simp [R]
  have hv : 0 < indicatorIPNumVars N R :=
    lt_of_lt_of_le (by omega : 0 < N) (indicatorIPNumVars_self_ge N)
  have hc : 0 < indicatorIPNumConstraints N R :=
    lt_of_lt_of_le (by omega : 0 < 2 * (N - 1)) (indicatorIPNumConstraints_self_ge N)
  refine ⟨hzero, ?_, ?_⟩ <;> simp [hzero, hv, hc]

/-- Negation of the literal `(N - R) * R ^ 2` variable bound for the VING IP (10)
(`Binary-Linearizations.tex:436`) when $R = N \ge 3$ is included. -/
theorem not_onlyIndicatorsIPNumVars_bound_N_sub_R :
    ¬ ∃ C : ℕ, ∀ N R : ℕ, 3 ≤ N → 1 ≤ R → R ≤ N →
      onlyIndicatorsIPNumVars N R ≤ C * ((N - R) * R ^ 2) := by
  rintro ⟨C, hC⟩
  have h := hC 3 3 le_rfl (by decide) le_rfl
  have hv := onlyIndicatorsIPNumVars_self_ge 3
  simp at h
  omega

/-- Negation of the literal `(N - R) * R ^ 2` bound in Corollary 11
when $R = N \ge 3$ is included (boundary omission of `+ 1`). -/
theorem not_thm_indicators_ip_bound_N_sub_R :
    ¬ ∃ C : ℕ, ∀ N R : ℕ, 3 ≤ N → 1 ≤ R → R ≤ N →
      indicatorIPNumVars N R ≤ C * ((N - R) * R ^ 2) ∧
        indicatorIPNumConstraints N R ≤ C * ((N - R) * R ^ 2) := by
  rintro ⟨C, hC⟩
  have h := hC 3 3 le_rfl (by decide) le_rfl
  have hce := boundary_counterexample_indicators_ip_self C 3 le_rfl
  omega

/-- Negation of the literal $\mathcal{O}((N - R) R^2)$ statement at $R(N) = N$. -/
theorem not_isBigO_indicators_ip_self_N_sub_R :
    ¬ ((fun N : ℕ ↦ (indicatorIPNumVars N N : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ ((N - N : ℕ) : ℝ) * (N : ℝ) ^ 2) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨c, hc⟩
  rw [Filter.eventually_atTop] at hc
  rcases hc with ⟨N₀, hN₀⟩
  let N := max N₀ 1
  have hbound := hN₀ N (le_max_left N₀ 1)
  have hzero : ((N - N : ℕ) : ℝ) * (N : ℝ) ^ 2 = 0 := by simp
  rw [hzero, norm_zero, mul_zero, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hpos : (0 : ℝ) < (indicatorIPNumVars N N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < N) (indicatorIPNumVars_self_ge N)
  linarith

/-- Unconditional non-vacuity witness on the $(N, R) = (5, 3)$ instance: concrete binary vector
$x = (1, 1, 0, 0, 1)$, spin vector $s = (+1, +1, -1, -1, +1)$, quadratic indicators $y$, and value
indicators $z$ satisfying `IsSpinVector`, `OnlyIndicatorsIPFeasible`, and `IndicatorIPFeasible`
with positive objective $3 > 0$. -/
theorem nonvacuity_indicator_ip :
    let x : Fin 5 → Bool := ![true, true, false, false, true]
    let s : Fin 5 → ℝ := fun i ↦ boolToSpin (x i)
    let y : Fin 5 → Fin 5 → ℝ := canonicalPairIndicator x
    let z : ℕ → ℕ → ℤ → ℝ := fun i d ℓ ↦ lagIndicatorFn 5 3 i d ℓ x
    IsSpinVector 5 s ∧
      OnlyIndicatorsIPFeasible 5 3 x z ∧
      IndicatorIPFeasible 5 3 x y z ∧
      bernasconiSpinObj 5 3 s = indicatorIPObj 5 3 z ∧
      bernasconiFn 5 3 x = indicatorIPObj 5 3 z ∧
      0 < indicatorIPObj 5 3 z := by
  intro x s y z
  have hspin : IsSpinVector 5 s := isSpinVector_boolToSpin 5 x
  have hving : OnlyIndicatorsIPFeasible 5 3 x z :=
    (onlyIndicatorsIPFeasible_iff 5 3 x z).mpr fun _ _ _ _ ↦ rfl
  have hviq : IndicatorIPFeasible 5 3 x y z := indicatorIPFeasible_canonical 5 3 x
  have hobj_fn : bernasconiFn 5 3 x = indicatorIPObj 5 3 z :=
    (indicatorIPObj_eq_bernasconiFn_of_indicatorIPFeasible hviq).symm
  have hobj_spin : bernasconiSpinObj 5 3 s = indicatorIPObj 5 3 z :=
    (bernasconiSpinObj_boolToSpin 5 3 x).trans hobj_fn
  have hval_int : bernasconiFnInt 5 3 x = 3 := by decide
  have hpos : 0 < indicatorIPObj 5 3 z := by
    rw [← hobj_fn, ← coe_bernasconiFnInt, hval_int]
    norm_num
  exact ⟨hspin, hving, hviq, hobj_spin, hobj_fn, hpos⟩

end BoundaryAndNonvacuity

end Papers.arxiv_2301_06207
