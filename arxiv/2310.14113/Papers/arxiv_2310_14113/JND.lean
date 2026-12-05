module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Vitercik, Manolis Zampetakis, David
   Zhang, "Sorting from Crowdsourced Comparisons using Expert Verifications", arXiv:2310.14113,
   https://arxiv.org/abs/2310.14113. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2310_14113.Appendix
public import Papers.arxiv_2310_14113.Counterexamples

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Just-Noticeable-Difference (JND) Model Analysis (Section 3.2)

Formalization of the discrete JND crowdsourced comparison model (Section 3.2, `main.tex:399-423`
and Appendix B, `main.tex:515-528`), establishing:

1. Exact finite product probability space `JNDSample n δ r` where each $\delta$-close pair
   receives $r$ independent unbiased noisy comparisons (`jndGraph`), proving that the number of
   ambiguous simple edges (`jndAmbiguousCount`) is distributed exactly as
   $\mathrm{Binom}(|\mathrm{deltaClosePairs}(n, \delta)|, 2^{1 - r})$
   (`jnd_ambiguousCount_law`, matching `ProbabilityTheory.binomial`).
2. **Theorem 3.7** (`expected-verifications-discrete`, `main.tex:406-414`) for the repaired
   guarded algorithm (`StepPolicy.guarded`): when $2\delta < n$ and $r \ge 1$, both the expected
   exact verification count and expected log-heap sum are at most $4 n \delta 2^{-r}$.
3. **Corollary 3.8** (`main.tex:416-423`) for `StepPolicy.guarded`: all three regimes
   ($r \ge \log_2 \delta \implies O(n)$, $r \ge \log_2 n \implies O(\delta)$, and
   $r \ge \log_2 n + \log_2 \delta \implies O(1)$).
4. **Disproof of Theorem 3.7 and Corollary 3.8(3) for literal `CandidateSort`**
   (`StepPolicy.literal`): summing `literalCandidateSort_singleEdge_explosion` over disjoint
   single-edge JND events proves $\mathbb{E}[\mathrm{verifications}] = \Omega(\delta^3 2^{-r})$
   and $\mathbb{E}[\sum_t \log c_t] = \Omega(\delta^2 \log \delta \cdot 2^{-r})$, refuting
   both the $O(n \delta 2^{-r})$ bound and the $O(1)$ regime at $r \approx \log_2(n\delta)$.

## Main definitions

* `Papers.arxiv_2310_14113.JNDSample`: finite sample space of $r$ independent binary comparisons
  for every $\delta$-close pair on `Fin n`.
* `Papers.arxiv_2310_14113.jndGraph`: tournament graph induced by a JND sample.
* `Papers.arxiv_2310_14113.jndAmbiguousCount`: number of $\delta$-close simple edges.
* `Papers.arxiv_2310_14113.jndExpectation`: exact uniform expectation over `JNDSample n δ r`.
* `Papers.arxiv_2310_14113.jndProb`: edge-unanimity probability $p = 2^{1 - r} \in [0, 1]$.

## Main results

* `Papers.arxiv_2310_14113.jnd_ambiguousCount_law`: exact binomial distribution of
  `jndAmbiguousCount` with respect to `ProbabilityTheory.binomial`.
* `Papers.arxiv_2310_14113.guardedCandidateSort_expected_verifications_jnd`: Theorem 3.7 for
  `StepPolicy.guarded`.
* `Papers.arxiv_2310_14113.cor_jnd_regimes`: Corollary 3.8 (all three regimes) for
  `StepPolicy.guarded`.
* `Papers.arxiv_2310_14113.literalCandidateSort_expected_verifications_jnd_lower_bound` and
  `Papers.arxiv_2310_14113.literalCandidateSort_expected_verifications_jnd_counterexample`:
  quantitative lower bound and formal disproof of Theorem 3.7 and Corollary 3.8(3) for
  `StepPolicy.literal`.
-/

public section

namespace Papers.arxiv_2310_14113

section JNDModel

/-- Sample space of the discrete JND model (`main.tex:400-403`): for each $\delta$-close unordered
pair `e ∈ deltaClosePairs n δ`, `r` independent fair binary comparisons `Fin r → Bool` (`true`
for the correct direction `e.2 → e.1`, `false` for the reversed direction `e.1 → e.2`). -/
abbrev JNDSample (n δ r : ℕ) : Type :=
  (e : {p : Fin n × Fin n // p ∈ deltaClosePairs n δ}) → (Fin r → Bool)

/-- Whether all `r` noisy comparisons for a pair unanimously report `true` (`j → i`). -/
def isAllTrue {r : ℕ} (v : Fin r → Bool) : Bool :=
  decide (∀ k : Fin r, v k = true)

/-- Whether all `r` noisy comparisons for a pair unanimously report `false` (`i → j`). -/
def isAllFalse {r : ℕ} (v : Fin r → Bool) : Bool :=
  decide (∀ k : Fin r, v k = false)

/-- Whether the `r` noisy comparisons for a pair are unanimous (producing a simple edge rather
than a two-cycle, `main.tex:402-403`). -/
def isUnanimous {r : ℕ} (v : Fin r → Bool) : Bool :=
  isAllTrue v || isAllFalse v

/-- Characterization of `isAllTrue`. -/
theorem isAllTrue_eq_true {r : ℕ} (v : Fin r → Bool) :
    isAllTrue v = true ↔ ∀ k : Fin r, v k = true := by
  simp [isAllTrue]

/-- Characterization of `isAllFalse`. -/
theorem isAllFalse_eq_true {r : ℕ} (v : Fin r → Bool) :
    isAllFalse v = true ↔ ∀ k : Fin r, v k = false := by
  simp [isAllFalse]

/-- Characterization of `isUnanimous`. -/
theorem isUnanimous_eq_true {r : ℕ} (v : Fin r → Bool) :
    isUnanimous v = true ↔ (∀ k : Fin r, v k = true) ∨ (∀ k : Fin r, v k = false) := by
  simp [isUnanimous, isAllTrue, isAllFalse]

/-- Tournament graph induced by a JND sample `ω` (`main.tex:400-403`): non-close pairs have a
simple edge from the larger element to the smaller; each $\delta$-close pair `(i, j)` with `i < j`
has edge `j → i` iff at least one comparison is `true`, and edge `i → j` iff at least one
comparison is `false`. -/
def jndGraph (n δ r : ℕ) (ω : JNDSample n δ r) : Digraph (Fin n) where
  Adj i j :=
    if hji : (j, i) ∈ deltaClosePairs n δ then ∃ k : Fin r, ω ⟨(j, i), hji⟩ k = true
    else if hij : (i, j) ∈ deltaClosePairs n δ then ∃ k : Fin r, ω ⟨(i, j), hij⟩ k = false
    else j < i

/-- Computable decidability of adjacency in `jndGraph`. -/
instance instDecidableRelJndGraph (n δ r : ℕ) (ω : JNDSample n δ r) :
    DecidableRel (jndGraph n δ r ω).Adj := fun i j ↦
  inferInstanceAs (Decidable
    (if hji : (j, i) ∈ deltaClosePairs n δ then ∃ k : Fin r, ω ⟨(j, i), hji⟩ k = true
     else if hij : (i, j) ∈ deltaClosePairs n δ then ∃ k : Fin r, ω ⟨(i, j), hij⟩ k = false
     else j < i))

/-- Adjacency characterization for `jndGraph`. -/
theorem jndGraph_adj (n δ r : ℕ) (ω : JNDSample n δ r) (i j : Fin n) :
    (jndGraph n δ r ω).Adj i j ↔
      if hji : (j, i) ∈ deltaClosePairs n δ then ∃ k : Fin r, ω ⟨(j, i), hji⟩ k = true
      else if hij : (i, j) ∈ deltaClosePairs n δ then ∃ k : Fin r, ω ⟨(i, j), hij⟩ k = false
      else j < i :=
  Iff.rfl

/-- Number of $\delta$-close pairs whose `r` noisy comparisons are unanimous (equivalently, the
number of ambiguous simple edges in `jndGraph n δ r ω`). -/
def jndAmbiguousCount (n δ r : ℕ) (ω : JNDSample n δ r) : ℕ :=
  (Finset.univ.filter fun e : {p : Fin n × Fin n // p ∈ deltaClosePairs n δ} ↦
    isUnanimous (ω e) = true).card

/-- Exact expectation of `f` under the uniform distribution on `JNDSample n δ r`. -/
noncomputable def jndExpectation (n δ r : ℕ) (f : JNDSample n δ r → ℝ) : ℝ :=
  (∑ ω : JNDSample n δ r, f ω) / (Fintype.card (JNDSample n δ r) : ℝ)

/-- Edge-unanimity probability $p = 2^{1 - r} \in [0, 1]$ for `r ≥ 1` (`main.tex:411`). -/
noncomputable def jndProb (r : ℕ) (hr : 1 ≤ r) : Set.Icc (0 : ℝ) 1 :=
  ⟨(2 : ℝ) ^ (1 - (r : ℤ)), by
    constructor
    · positivity
    · have hle : (1 - (r : ℤ)) ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by norm_num) hle⟩

/-- Explicit value of `jndProb r hr`. -/
theorem jndProb_val (r : ℕ) (hr : 1 ≤ r) : (jndProb r hr : ℝ) = (2 : ℝ) ^ (1 - (r : ℤ)) := by
  rfl

private lemma two_zpow_one_sub (r : ℕ) : (2 : ℝ) ^ (1 - (r : ℤ)) = 2 / (2 : ℝ) ^ r := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]

private lemma two_zpow_one_sub_eq_two_mul (r : ℕ) :
    (2 : ℝ) ^ (1 - (r : ℤ)) = 2 * (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg, div_eq_mul_inv]

/-- Cardinality of `JNDSample n δ r`. -/
theorem card_jndSample (n δ r : ℕ) :
    Fintype.card (JNDSample n δ r) = (2 ^ r) ^ (deltaClosePairs n δ).card := by
  rw [Fintype.card_fun]
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Monotonicity of `jndExpectation`. -/
theorem jndExpectation_mono {n δ r : ℕ} {f g : JNDSample n δ r → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : jndExpectation n δ r f ≤ jndExpectation n δ r g := by
  dsimp only [jndExpectation]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ h ω) (Nat.cast_nonneg _)

/-- Every JND graph (for `r ≥ 1`) is obtained from `canonicalNuAmbiguousGraph n δ` by switching
exactly `jndAmbiguousCount n δ r ω` two-cycles to simple edges. -/
theorem jndGraph_obtainedBySwitching {n δ r : ℕ} (hr : 1 ≤ r) (ω : JNDSample n δ r) :
    ObtainedBySwitching (canonicalNuAmbiguousGraph n δ) (jndGraph n δ r ω)
      (jndAmbiguousCount n δ r ω) := by
  classical
  have hH := isNuAmbiguous_canonicalNuAmbiguousGraph n δ
  let k0 : Fin r := ⟨0, by omega⟩
  refine ⟨hH.tournament, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x h
      rw [jndGraph_adj] at h
      have hnot : (x, x) ∉ deltaClosePairs n δ := by simp [mem_deltaClosePairs]
      simp only [hnot, ↓reduceDIte] at h
      exact lt_irrefl x h
    · intro x y hxy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · by_cases hmem : (x, y) ∈ deltaClosePairs n δ
        · have hnot : (y, x) ∉ deltaClosePairs n δ := by
            rw [mem_deltaClosePairs]; intro hc; exact lt_asymm hlt hc.1
          cases hval : ω ⟨(x, y), hmem⟩ k0 with
          | false =>
            left
            rw [jndGraph_adj]
            simp only [hnot, ↓reduceDIte, hmem]
            exact ⟨k0, hval⟩
          | true =>
            right
            rw [jndGraph_adj]
            simp only [hmem, ↓reduceDIte]
            exact ⟨k0, hval⟩
        · right
          rw [jndGraph_adj]
          have hnot : (y, x) ∉ deltaClosePairs n δ := by
            rw [mem_deltaClosePairs]; intro hc; exact lt_asymm hlt hc.1
          simp only [hmem, hnot, ↓reduceDIte]
          exact hlt
      · by_cases hmem : (y, x) ∈ deltaClosePairs n δ
        · have hnot : (x, y) ∉ deltaClosePairs n δ := by
            rw [mem_deltaClosePairs]; intro hc; exact lt_asymm hgt hc.1
          cases hval : ω ⟨(y, x), hmem⟩ k0 with
          | true =>
            left
            rw [jndGraph_adj]
            simp only [hmem, ↓reduceDIte]
            exact ⟨k0, hval⟩
          | false =>
            right
            rw [jndGraph_adj]
            simp only [hnot, ↓reduceDIte, hmem]
            exact ⟨k0, hval⟩
        · left
          rw [jndGraph_adj]
          have hnot : (x, y) ∉ deltaClosePairs n δ := by
            rw [mem_deltaClosePairs]; intro hc; exact lt_asymm hgt hc.1
          simp only [hmem, hnot, ↓reduceDIte]
          exact hgt
  · intro x y h
    rw [jndGraph_adj] at h
    rw [canonicalNuAmbiguousGraph_adj]
    split_ifs at h with hji hij
    · rw [mem_deltaClosePairs] at hji
      exact ⟨ne_of_gt hji.1, Or.inl hji.1⟩
    · rw [mem_deltaClosePairs] at hij
      refine ⟨ne_of_lt hij.1, Or.inr ?_⟩
      rw [Nat.dist_eq_sub_of_le (le_of_lt hij.1)]
      exact hij.2
    · exact ⟨ne_of_gt h, Or.inl h⟩
  · -- Bijection between switched simple edges and unanimous δ-close pairs
    let S := Finset.univ.filter fun e : {p : Fin n × Fin n // p ∈ deltaClosePairs n δ} ↦
      isUnanimous (ω e) = true
    let φ : {p : Fin n × Fin n // p ∈ deltaClosePairs n δ} → Fin n × Fin n :=
      fun e ↦ if isAllTrue (ω e) = true then (e.1.2, e.1.1) else e.1
    have hInj : Set.InjOn φ (S : Set _) := by
      intro e₁ _ e₂ _ hEq
      have h1 := mem_deltaClosePairs.1 e₁.2
      have h2 := mem_deltaClosePairs.1 e₂.2
      dsimp only [φ] at hEq
      split_ifs at hEq with ht1 ht2 ht2
      · apply Subtype.ext; exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
      · exfalso
        have ha := (Prod.mk.inj hEq).1
        have hb := (Prod.mk.inj hEq).2
        have : e₁.1.2 < e₁.1.1 := by rw [ha, hb]; exact h2.1
        exact lt_asymm h1.1 this
      · exfalso
        have ha := (Prod.mk.inj hEq).1
        have hb := (Prod.mk.inj hEq).2
        have : e₂.1.2 < e₂.1.1 := by rw [← ha, ← hb]; exact h1.1
        exact lt_asymm h2.1 this
      · apply Subtype.ext; exact hEq
    have hImg : φ '' (S : Set _) = {p : Fin n × Fin n |
        IsTwoCycle (canonicalNuAmbiguousGraph n δ) p.1 p.2 ∧
          IsSimpleEdge (jndGraph n δ r ω) p.1 p.2} := by
      ext ⟨a, b⟩
      simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq,
        canonicalNuAmbiguousGraph_isTwoCycle_iff, isSimpleEdge_iff, jndGraph_adj]
      constructor
      · rintro ⟨e, heS, hφ⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isUnanimous_eq_true] at heS
        have he := mem_deltaClosePairs.1 e.2
        have hne : e.1.1 ≠ e.1.2 := ne_of_lt he.1
        have hnotRev : (e.1.2, e.1.1) ∉ deltaClosePairs n δ := by
          rw [mem_deltaClosePairs]; intro hc; exact lt_asymm he.1 hc.1
        dsimp only [φ] at hφ
        split_ifs at hφ with ht
        · rcases Prod.mk.inj hφ with ⟨rfl, rfl⟩
          have hallT := (isAllTrue_eq_true (ω e)).1 ht
          refine ⟨⟨hne.symm, ?_⟩, ?_, ?_⟩
          · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt he.1)]; exact he.2
          · simp only [e.2, ↓reduceDIte]; exact ⟨k0, hallT k0⟩
          · simp only [hnotRev, ↓reduceDIte, e.2, not_exists]
            intro k hk; rw [hallT k] at hk; exact Bool.noConfusion hk
        · rcases Prod.mk.inj hφ with ⟨rfl, rfl⟩
          have hallF : ∀ k, ω e k = false := by
            rcases heS with hallT | hallF
            · exact absurd ((isAllTrue_eq_true (ω e)).2 hallT) ht
            · exact hallF
          refine ⟨⟨hne, ?_⟩, ?_, ?_⟩
          · rw [Nat.dist_eq_sub_of_le (le_of_lt he.1)]; exact he.2
          · simp only [hnotRev, ↓reduceDIte, e.2]; exact ⟨k0, hallF k0⟩
          · simp only [e.2, ↓reduceDIte, not_exists]
            intro k hk; rw [hallF k] at hk; exact Bool.noConfusion hk
      · rintro ⟨⟨hne, hdist⟩, h1, h2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hab : (a, b) ∈ deltaClosePairs n δ := by
            rw [mem_deltaClosePairs]
            exact ⟨hlt, by rwa [Nat.dist_eq_sub_of_le (le_of_lt hlt)] at hdist⟩
          have hba : (b, a) ∉ deltaClosePairs n δ := by
            rw [mem_deltaClosePairs]; intro hc; exact lt_asymm hlt hc.1
          simp only [hba, ↓reduceDIte, hab] at h1
          simp only [hab, ↓reduceDIte, not_exists] at h2
          have hallF : ∀ k, ω ⟨(a, b), hab⟩ k = false := by
            intro k
            cases hv : ω ⟨(a, b), hab⟩ k with
            | false => rfl
            | true => exact absurd hv (h2 k)
          refine ⟨⟨(a, b), hab⟩, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isUnanimous_eq_true]
            exact Or.inr hallF
          · dsimp only [φ]
            have hnotT : ¬(isAllTrue (ω ⟨(a, b), hab⟩) = true) := by
              rw [isAllTrue_eq_true]; intro ht; have := ht k0; rw [hallF k0] at this
              exact Bool.noConfusion this
            simp [hnotT]
        · have hba : (b, a) ∈ deltaClosePairs n δ := by
            rw [mem_deltaClosePairs]
            exact ⟨hgt, by rwa [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hgt)] at hdist⟩
          have hab : (a, b) ∉ deltaClosePairs n δ := by
            rw [mem_deltaClosePairs]; intro hc; exact lt_asymm hgt hc.1
          simp only [hba, ↓reduceDIte] at h1
          simp only [hab, ↓reduceDIte, hba, not_exists] at h2
          have hallT : ∀ k, ω ⟨(b, a), hba⟩ k = true := by
            intro k
            cases hv : ω ⟨(b, a), hba⟩ k with
            | true => rfl
            | false => exact absurd hv (h2 k)
          refine ⟨⟨(b, a), hba⟩, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isUnanimous_eq_true]
            exact Or.inl hallT
          · dsimp only [φ]
            have hT : isAllTrue (ω ⟨(b, a), hba⟩) = true := (isAllTrue_eq_true _).2 hallT
            simp only [hT, ↓reduceIte]
    rw [← hImg, ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hInj]
    rfl

/-- Every JND graph (for `r ≥ 1`) has `jndAmbiguousCount n δ r ω` ambiguous simple edges under
`canonicalVal n`. -/
theorem jndGraph_hasKAmbiguousSimpleEdges {n δ r : ℕ} (hr : 1 ≤ r) (ω : JNDSample n δ r) :
    HasKAmbiguousSimpleEdges (jndGraph n δ r ω) (canonicalVal n) δ δ
      (jndAmbiguousCount n δ r ω) :=
  (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).2
    ⟨canonicalNuAmbiguousGraph n δ, isNuAmbiguous_canonicalNuAmbiguousGraph n δ,
      jndGraph_obtainedBySwitching hr ω⟩

private lemma card_filter_isUnanimous {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter fun v : Fin r → Bool ↦ isUnanimous v = true).card = 2 := by
  let vT : Fin r → Bool := fun _ ↦ true
  let vF : Fin r → Bool := fun _ ↦ false
  have hne : vT ≠ vF := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    exact Bool.noConfusion this
  have hEq : (Finset.univ.filter fun v : Fin r → Bool ↦ isUnanimous v = true) = {vT, vF} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnanimous_eq_true,
      Finset.mem_insert, Finset.mem_singleton, funext_iff, vT, vF]
  rw [hEq, Finset.card_pair hne]

private lemma card_filter_not_isUnanimous {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter fun v : Fin r → Bool ↦ ¬(isUnanimous v = true)).card = 2 ^ r - 2 := by
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r → Bool))) (p := fun v ↦ isUnanimous v = true)
  rw [card_filter_isUnanimous hr, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hcompl
  omega

private lemma card_jndSample_exact_support {n δ r : ℕ} (hr : 1 ≤ r)
    (S : Finset {p : Fin n × Fin n // p ∈ deltaClosePairs n δ}) :
    (Finset.univ.filter fun ω : JNDSample n δ r ↦
      (Finset.univ.filter fun e ↦ isUnanimous (ω e) = true) = S).card =
      2 ^ S.card * (2 ^ r - 2) ^ ((deltaClosePairs n δ).card - S.card) := by
  let E := {p : Fin n × Fin n // p ∈ deltaClosePairs n δ}
  let T : E → Finset (Fin r → Bool) := fun e ↦
    if e ∈ S then Finset.univ.filter fun v ↦ isUnanimous v = true
    else Finset.univ.filter fun v ↦ ¬(isUnanimous v = true)
  have hEq : (Finset.univ.filter fun ω : JNDSample n δ r ↦
      (Finset.univ.filter fun e ↦ isUnanimous (ω e) = true) = S) = Fintype.piFinset T := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    constructor
    · intro h e
      have he := h e
      dsimp only [T]
      split_ifs with heS
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact he.2 heS
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hu; exact heS (he.1 hu)
    · intro h e
      have he := h e
      dsimp only [T] at he
      split_ifs at he with heS
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨fun _ ↦ heS, fun _ ↦ he⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨fun hu ↦ absurd hu he, fun hS ↦ absurd hS heS⟩
  rw [hEq, Fintype.card_piFinset]
  have hprod : (∏ e : E, (T e).card) =
      (∏ _e ∈ S, 2) * (∏ _e ∈ Sᶜ, (2 ^ r - 2)) := by
    rw [← Finset.prod_mul_prod_compl S (fun e ↦ (T e).card)]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      dsimp only [T]
      simp only [he, ↓reduceIte, card_filter_isUnanimous hr]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have hnot : e ∉ S := Finset.mem_compl.1 he
      dsimp only [T]
      simp only [hnot, ↓reduceIte, card_filter_not_isUnanimous hr]
  rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_coe]

/-- Exact binomial law of `jndAmbiguousCount` (`main.tex:411,518`): for `r ≥ 1`, the uniform
expectation of any function of `jndAmbiguousCount n δ r ω` equals the expectation under Mathlib's
`ProbabilityTheory.binomial (deltaClosePairs n δ).card (jndProb r hr)`. -/
theorem jnd_ambiguousCount_law {n δ r : ℕ} (hr : 1 ≤ r) (g : ℕ → ℝ) :
    jndExpectation n δ r (fun ω ↦ g (jndAmbiguousCount n δ r ω)) =
      ∫ k, g k ∂(ProbabilityTheory.binomial (deltaClosePairs n δ).card (jndProb r hr)) := by
  let E := {p : Fin n × Fin n // p ∈ deltaClosePairs n δ}
  set M := (deltaClosePairs n δ).card
  rw [ProbabilityTheory.integral_binomial]
  dsimp only [jndExpectation]
  have hfib : (∑ ω : JNDSample n δ r, g (jndAmbiguousCount n δ r ω)) =
      ∑ k ∈ Finset.Iic M,
        ((Finset.univ.filter fun ω : JNDSample n δ r ↦ jndAmbiguousCount n δ r ω = k).card : ℝ) *
          g k := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (JNDSample n δ r)))
      (t := Finset.Iic M)
      (g := jndAmbiguousCount n δ r)
      (f := fun ω ↦ g (jndAmbiguousCount n δ r ω))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcongr : (∑ ω ∈ Finset.univ.filter (fun ω ↦ jndAmbiguousCount n δ r ω = k),
          g (jndAmbiguousCount n δ r ω)) =
          ∑ _ω ∈ Finset.univ.filter (fun ω ↦ jndAmbiguousCount n δ r ω = k), g k := by
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [(Finset.mem_filter.1 hω).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    · intro ω _
      rw [Finset.mem_Iic]
      calc jndAmbiguousCount n δ r ω
          ≤ (Finset.univ : Finset E).card := Finset.card_filter_le _ _
        _ = M := by simp [E, M]
  have hcard_k : ∀ k ∈ Finset.Iic M,
      (Finset.univ.filter fun ω : JNDSample n δ r ↦ jndAmbiguousCount n δ r ω = k).card =
        M.choose k * 2 ^ k * (2 ^ r - 2) ^ (M - k) := by
    intro k hk
    have hfibS :
        (Finset.univ.filter fun ω : JNDSample n δ r ↦ jndAmbiguousCount n δ r ω = k).card =
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset E),
          (Finset.univ.filter fun ω : JNDSample n δ r ↦
            (Finset.univ.filter fun e ↦ isUnanimous (ω e) = true) = S).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (t := Finset.powersetCard k (Finset.univ : Finset E))
        (g := fun ω : JNDSample n δ r ↦ Finset.univ.filter fun e ↦ isUnanimous (ω e) = true)]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
        constructor
        · rintro ⟨_, hEq⟩; exact hEq
        · intro hEq; exact ⟨by rw [jndAmbiguousCount, hEq, hScard], hEq⟩
      · intro ω hω
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.1 hω).2⟩
    rw [hfibS]
    have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset E),
        (Finset.univ.filter fun ω : JNDSample n δ r ↦
          (Finset.univ.filter fun e ↦ isUnanimous (ω e) = true) = S).card =
        2 ^ k * (2 ^ r - 2) ^ (M - k) := by
      intro S hS
      rw [card_jndSample_exact_support hr S, (Finset.mem_powersetCard.1 hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    ring
  rw [hfib, Finset.sum_div, card_jndSample]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hcard_k k hk, smul_eq_mul, jndProb_val, two_zpow_one_sub]
  have hkM : k ≤ M := Finset.mem_Iic.1 hk
  have h2rPos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2le : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hsubCast : ((2 ^ r - 2 : ℕ) : ℝ) / (2 : ℝ) ^ r = 1 - 2 / (2 : ℝ) ^ r := by
    rw [Nat.cast_sub h2le]
    push_cast
    field_simp [ne_of_gt h2rPos]
  have hpowSplit : ((2 : ℝ) ^ r) ^ (deltaClosePairs n δ).card =
      ((2 : ℝ) ^ r) ^ k * ((2 : ℝ) ^ r) ^ (M - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkM]
  push_cast
  rw [hpowSplit, ← hsubCast, div_pow, div_pow]
  field_simp [ne_of_gt h2rPos]

end JNDModel

section Theorem37AndCorollary38

private lemma integral_natCast_binomial (M : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    ∫ k, (k : ℝ) ∂(ProbabilityTheory.binomial M p) = (M : ℝ) * (p : ℝ) := by
  rw [ProbabilityTheory.integral_binomial]
  simp only [smul_eq_mul]
  have hIic : ∀ m : ℕ, Finset.Iic m = Finset.range (m + 1) := fun m ↦ by ext k; simp
  cases M with
  | zero => simp
  | succ m =>
    rw [hIic (m + 1), Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hstep : ∀ k ∈ Finset.range (m + 1),
        (((m + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m + 1 - (k + 1))) *
          ((k + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (p : ℝ) *
          ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * (m.choose k : ℝ)) := by
      intro k _
      have hchNat : (m + 1).choose (k + 1) * (k + 1) = (m + 1) * m.choose k := by
        rw [mul_comm, Nat.add_one_mul_choose_eq, mul_comm]
      have hch : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by exact_mod_cast hchNat
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc ((m + 1).choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (m - k) *
            ((k + 1 : ℕ) : ℝ)
          = (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            ((p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (m - k)) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) *
            ((p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (m - k)) := by rw [hch]
        _ = ((m + 1 : ℕ) : ℝ) * (p : ℝ) *
            ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * (m.choose k : ℝ)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hpow := add_pow (p : ℝ) (1 - (p : ℝ)) m
    rw [add_sub_cancel, one_pow] at hpow
    rw [← hpow, mul_one]

/-- **Theorem 3.7** (`expected-verifications-discrete`, `main.tex:406-414`) for the repaired
guarded algorithm (`StepPolicy.guarded`): if $2\delta < n$ and $r \ge 1$, then under the JND model
1. $\mathbb{E}[\mathrm{verifications}] \le 4 n \delta 2^{-r}$;
2. $\mathbb{E}[\sum_t \log c_t] \le n \log(1 + 2 M \cdot 2^{1-r} / n)$, where
   $M = |\mathrm{deltaClosePairs}(n, \delta)| = n\delta - (\delta^2 + \delta)/2$;
3. $\mathbb{E}[\sum_t \log c_t] \le 4 n \delta 2^{-r}$. -/
theorem guardedCandidateSort_expected_verifications_jnd {n δ r : ℕ}
    (hδ : 2 * δ < n) (hr : 1 ≤ r) :
    jndExpectation n δ r
        (fun ω ↦ ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
          .guarded).verifications : ℝ)) ≤
      4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) ∧
    jndExpectation n δ r
        (fun ω ↦ logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
          .guarded)) ≤
      (n : ℝ) * Real.log (1 + 2 * ((deltaClosePairs n δ).card : ℝ) *
        (2 : ℝ) ^ (1 - (r : ℤ)) / (n : ℝ)) ∧
    jndExpectation n δ r
        (fun ω ↦ logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
          .guarded)) ≤
      4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
  set M := (deltaClosePairs n δ).card
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hMle : (M : ℝ) ≤ (n : ℝ) * (δ : ℝ) := by
    exact_mod_cast card_deltaClosePairs_le (by omega : δ ≤ n)
  have hpVal : (jndProb r hr : ℝ) = 2 * (2 : ℝ) ^ (-(r : ℤ)) := by
    rw [jndProb_val, two_zpow_one_sub_eq_two_mul]
  have h2Mp : 2 * (M : ℝ) * (jndProb r hr : ℝ) ≤
      4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
    rw [hpVal]
    have hpowPos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by positivity
    nlinarith
  have hver :
      jndExpectation n δ r
        (fun ω ↦ ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
          .guarded).verifications : ℝ)) ≤
      4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
    have hpt : ∀ ω : JNDSample n δ r,
        ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
          .guarded).verifications : ℝ) ≤
        2 * (jndAmbiguousCount n δ r ω : ℝ) := by
      intro ω
      have hT36 := (guardedCandidateSort_verifications_le (canonicalVal_injective n)
        (canonicalCmp_spec n) (by omega : δ + δ < n)
        (jndGraph_hasKAmbiguousSimpleEdges hr ω)).1
      exact_mod_cast hT36
    calc jndExpectation n δ r
            (fun ω ↦ ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
              .guarded).verifications : ℝ))
        ≤ jndExpectation n δ r (fun ω ↦ 2 * (jndAmbiguousCount n δ r ω : ℝ)) :=
          jndExpectation_mono hpt
      _ = ∫ k, (2 * (k : ℝ)) ∂(ProbabilityTheory.binomial M (jndProb r hr)) :=
          jnd_ambiguousCount_law hr (fun k ↦ 2 * (k : ℝ))
      _ = 2 * ∫ k, (k : ℝ) ∂(ProbabilityTheory.binomial M (jndProb r hr)) :=
          MeasureTheory.integral_const_mul 2 _
      _ = 2 * ((M : ℝ) * (jndProb r hr : ℝ)) := by
          rw [integral_natCast_binomial]
      _ ≤ 4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by linarith
  have hlog1 :
      jndExpectation n δ r
        (fun ω ↦ logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
          .guarded)) ≤
      (n : ℝ) * Real.log (1 + 2 * (M : ℝ) * (2 : ℝ) ^ (1 - (r : ℤ)) / (n : ℝ)) := by
    have hpt : ∀ ω : JNDSample n δ r,
        logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ .guarded) ≤
        (n : ℝ) * Real.log (((jndAmbiguousCount n δ r ω : ℝ) + (n : ℝ) / 2) / ((n : ℝ) / 2)) := by
      intro ω
      have hT36 := (guardedCandidateSort_verifications_le (canonicalVal_injective n)
        (canonicalCmp_spec n) (by omega : δ + δ < n)
        (jndGraph_hasKAmbiguousSimpleEdges hr ω)).2.1
      have harg : 1 + 2 * (jndAmbiguousCount n δ r ω : ℝ) / (n : ℝ) =
          ((jndAmbiguousCount n δ r ω : ℝ) + (n : ℝ) / 2) / ((n : ℝ) / 2) := by
        field_simp [ne_of_gt hnPos]
        ring
      rwa [← harg]
    have hJ := log_binomial_expectation_jensen M (jndProb r hr) (a := (n : ℝ) / 2) (by positivity)
    have hargJ : ((M : ℝ) * (jndProb r hr : ℝ) + (n : ℝ) / 2) / ((n : ℝ) / 2) =
        1 + 2 * (M : ℝ) * (2 : ℝ) ^ (1 - (r : ℤ)) / (n : ℝ) := by
      rw [jndProb_val]
      field_simp [ne_of_gt hnPos]
      ring
    calc jndExpectation n δ r
            (fun ω ↦ logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
              .guarded))
        ≤ jndExpectation n δ r (fun ω ↦ (n : ℝ) *
            Real.log (((jndAmbiguousCount n δ r ω : ℝ) + (n : ℝ) / 2) / ((n : ℝ) / 2))) :=
          jndExpectation_mono hpt
      _ = ∫ k, ((n : ℝ) * Real.log (((k : ℝ) + (n : ℝ) / 2) / ((n : ℝ) / 2)))
            ∂(ProbabilityTheory.binomial M (jndProb r hr)) :=
          jnd_ambiguousCount_law hr (fun k ↦ (n : ℝ) * Real.log (((k : ℝ) + (n : ℝ) / 2) /
            ((n : ℝ) / 2)))
      _ = (n : ℝ) * ∫ k, Real.log (((k : ℝ) + (n : ℝ) / 2) / ((n : ℝ) / 2))
            ∂(ProbabilityTheory.binomial M (jndProb r hr)) :=
          MeasureTheory.integral_const_mul (n : ℝ) _
      _ ≤ (n : ℝ) * Real.log (((M : ℝ) * (jndProb r hr : ℝ) + (n : ℝ) / 2) / ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hJ (le_of_lt hnPos)
      _ = (n : ℝ) * Real.log (1 + 2 * (M : ℝ) * (2 : ℝ) ^ (1 - (r : ℤ)) / (n : ℝ)) := by
          rw [hargJ]
  have hlog2 :
      (n : ℝ) * Real.log (1 + 2 * (M : ℝ) * (2 : ℝ) ^ (1 - (r : ℤ)) / (n : ℝ)) ≤
      4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
    have hposArg : 0 < 1 + 2 * (M : ℝ) * (2 : ℝ) ^ (1 - (r : ℤ)) / (n : ℝ) := by positivity
    have hle := Real.log_le_sub_one_of_pos hposArg
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hnPos)
    have hsimp : (n : ℝ) * (1 + 2 * (M : ℝ) * (2 : ℝ) ^ (1 - (r : ℤ)) / (n : ℝ) - 1) =
        2 * (M : ℝ) * (jndProb r hr : ℝ) := by
      rw [jndProb_val]
      field_simp [ne_of_gt hnPos]
      ring
    linarith
  exact ⟨hver, hlog1, le_trans hlog1 hlog2⟩

private lemma mul_two_zpow_neg_le_one {x : ℝ} {r : ℕ} (hx : 0 < x)
    (hr : Real.logb 2 x ≤ (r : ℝ)) : x * (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 := by
  have hxle : x ≤ (2 : ℝ) ^ (r : ℝ) := by
    have h1 : (2 : ℝ) ^ Real.logb 2 x = x := Real.rpow_logb (by norm_num) (by norm_num) hx
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
  have hpow : (2 : ℝ) ^ (r : ℝ) = (2 : ℝ) ^ r := Real.rpow_natCast 2 r
  rw [hpow] at hxle
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)).2 hxle

/-- **Corollary 3.8** (`main.tex:416-423`) for `StepPolicy.guarded`: instantiating Theorem 3.7
across the three regimes of `r`:
1. if `1 ≤ δ` and `log₂ δ ≤ r`, expected verifications and expected log-heap sum are `≤ 4 * n`;
2. if `log₂ n ≤ r`, expected verifications and expected log-heap sum are `≤ 4 * δ`;
3. if `1 ≤ δ` and `log₂ n + log₂ δ ≤ r`, expected verifications and expected log-heap sum are
   `≤ 4`. -/
theorem cor_jnd_regimes {n δ r : ℕ} (hδ : 2 * δ < n) (hr : 1 ≤ r) :
    (1 ≤ δ → Real.logb 2 (δ : ℝ) ≤ (r : ℝ) →
      jndExpectation n δ r (fun ω ↦ ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
        .guarded).verifications : ℝ)) ≤ 4 * (n : ℝ) ∧
      jndExpectation n δ r (fun ω ↦ logHeapSum (candidateSortState (jndGraph n δ r ω)
        (canonicalCmp n) δ δ .guarded)) ≤ 4 * (n : ℝ)) ∧
    (Real.logb 2 (n : ℝ) ≤ (r : ℝ) →
      jndExpectation n δ r (fun ω ↦ ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
        .guarded).verifications : ℝ)) ≤ 4 * (δ : ℝ) ∧
      jndExpectation n δ r (fun ω ↦ logHeapSum (candidateSortState (jndGraph n δ r ω)
        (canonicalCmp n) δ δ .guarded)) ≤ 4 * (δ : ℝ)) ∧
    (1 ≤ δ → Real.logb 2 (n : ℝ) + Real.logb 2 (δ : ℝ) ≤ (r : ℝ) →
      jndExpectation n δ r (fun ω ↦ ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
        .guarded).verifications : ℝ)) ≤ 4 ∧
      jndExpectation n δ r (fun ω ↦ logHeapSum (candidateSortState (jndGraph n δ r ω)
        (canonicalCmp n) δ δ .guarded)) ≤ 4) := by
  have hT37 := guardedCandidateSort_expected_verifications_jnd hδ hr
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hδ1 hlog
    have hδPos : (0 : ℝ) < δ := Nat.cast_pos.2 (by omega)
    have hle := mul_two_zpow_neg_le_one hδPos hlog
    have hbound : 4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) ≤ 4 * (n : ℝ) := by
      have : 4 * (n : ℝ) * ((δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) ≤ 4 * (n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
    exact ⟨le_trans hT37.1 hbound, le_trans hT37.2.2 hbound⟩
  · intro hlog
    have hle := mul_two_zpow_neg_le_one hnPos hlog
    have hbound : 4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) ≤ 4 * (δ : ℝ) := by
      have : 4 * (δ : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) ≤ 4 * (δ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
    exact ⟨le_trans hT37.1 hbound, le_trans hT37.2.2 hbound⟩
  · intro hδ1 hlog
    have hδPos : (0 : ℝ) < δ := Nat.cast_pos.2 (by omega)
    have hlogProd : Real.logb 2 ((n : ℝ) * (δ : ℝ)) ≤ (r : ℝ) := by
      rwa [Real.logb_mul (ne_of_gt hnPos) (ne_of_gt hδPos)]
    have hle := mul_two_zpow_neg_le_one (mul_pos hnPos hδPos) hlogProd
    have hbound : 4 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) ≤ 4 := by
      have : 4 * (((n : ℝ) * (δ : ℝ)) * (2 : ℝ) ^ (-(r : ℤ))) ≤ 4 * 1 :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    exact ⟨le_trans hT37.1 hbound, le_trans hT37.2.2 hbound⟩

end Theorem37AndCorollary38

section LiteralJNDCounterexample

private lemma jndGraph_eq_singleEdgeGraph {n δ r : ℕ} (hr : 1 ≤ r)
    {u v : Fin n} (hvu : (v, u) ∈ deltaClosePairs n δ) (ω : JNDSample n δ r)
    (hT : isAllTrue (ω ⟨(v, u), hvu⟩) = true)
    (hOther : ∀ e : {p : Fin n × Fin n // p ∈ deltaClosePairs n δ},
      e ≠ ⟨(v, u), hvu⟩ → ¬(isUnanimous (ω e) = true)) :
    jndGraph n δ r ω = singleEdgeGraph n δ u v := by
  let k0 : Fin r := ⟨0, by omega⟩
  ext i j
  rw [jndGraph_adj, singleEdgeGraph_adj, canonicalNuAmbiguousGraph_adj]
  have hvu_lt : v < u := (mem_deltaClosePairs.1 hvu).1
  have hvu_ne : u ≠ v := ne_of_gt hvu_lt
  have hallT := (isAllTrue_eq_true _).1 hT
  split_ifs with hji hij
  · have hji_mem := mem_deltaClosePairs.1 hji
    have hne : i ≠ j := ne_of_gt hji_mem.1
    by_cases hEq : (j, i) = (v, u)
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hnePair : (j, i) ≠ (i, j) := fun h ↦ hne (Prod.mk.inj h).1.symm
      exact iff_of_true ⟨k0, hallT k0⟩ ⟨⟨hne, Or.inl hji_mem.1⟩, hnePair⟩
    · have hneE : (⟨(j, i), hji⟩ : {p // p ∈ deltaClosePairs n δ}) ≠ ⟨(v, u), hvu⟩ :=
        fun h ↦ hEq (congrArg Subtype.val h)
      have hnotU := hOther ⟨(j, i), hji⟩ hneE
      rw [isUnanimous_eq_true, not_or, not_forall, not_forall] at hnotU
      have hnePair : (j, i) ≠ (u, v) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact lt_asymm hji_mem.1 hvu_lt
      rcases hnotU.2 with ⟨k, hk⟩
      exact iff_of_true ⟨k, by cases hv : ω ⟨(j, i), hji⟩ k <;> simp_all⟩
        ⟨⟨hne, Or.inl hji_mem.1⟩, hnePair⟩
  · have hij_mem := mem_deltaClosePairs.1 hij
    have hne : i ≠ j := ne_of_lt hij_mem.1
    have hdist : Nat.dist i.val j.val ≤ δ := by
      rw [Nat.dist_eq_sub_of_le (le_of_lt hij_mem.1)]; exact hij_mem.2
    by_cases hEq : (i, j) = (v, u)
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      refine iff_of_false ?_ (fun h ↦ h.2 rfl)
      rintro ⟨k, hk⟩
      rw [hallT k] at hk
      exact Bool.noConfusion hk
    · have hneE : (⟨(i, j), hij⟩ : {p // p ∈ deltaClosePairs n δ}) ≠ ⟨(v, u), hvu⟩ :=
        fun h ↦ hEq (congrArg Subtype.val h)
      have hnotU := hOther ⟨(i, j), hij⟩ hneE
      rw [isUnanimous_eq_true, not_or, not_forall, not_forall] at hnotU
      have hnePair : (j, i) ≠ (u, v) := fun h ↦ hEq (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      rcases hnotU.1 with ⟨k, hk⟩
      exact iff_of_true ⟨k, by cases hv : ω ⟨(i, j), hij⟩ k <;> simp_all⟩
        ⟨⟨hne, Or.inr hdist⟩, hnePair⟩
  · constructor
    · intro hlt
      have hne : i ≠ j := ne_of_gt hlt
      have hnePair : (j, i) ≠ (u, v) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact lt_asymm hlt hvu_lt
      exact ⟨⟨hne, Or.inl hlt⟩, hnePair⟩
    · rintro ⟨⟨hne, hlt | hdist⟩, _⟩
      · exact hlt
      · exfalso
        rcases lt_or_gt_of_ne hne with h1 | h2
        · apply hij
          rw [mem_deltaClosePairs]
          exact ⟨h1, by rwa [Nat.dist_eq_sub_of_le (le_of_lt h1)] at hdist⟩
        · apply hji
          rw [mem_deltaClosePairs]
          exact ⟨h2, by rwa [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt h2)] at hdist⟩

private lemma candidateSortState_congr_graph {n : ℕ} {G₁ G₂ : Digraph (Fin n)}
    (d₁ : DecidableRel G₁.Adj) (d₂ : DecidableRel G₂.Adj) (hG : G₁ = G₂)
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) :
    @candidateSortState n G₁ d₁ cmp νPlus νMinus policy =
      @candidateSortState n G₂ d₂ cmp νPlus νMinus policy := by
  subst hG
  rw [Subsingleton.elim d₁ d₂]

private lemma card_singleAllTrue_event {n δ r : ℕ} (hr : 1 ≤ r)
    (e₀ : {p : Fin n × Fin n // p ∈ deltaClosePairs n δ}) :
    (Finset.univ.filter fun ω : JNDSample n δ r ↦
      isAllTrue (ω e₀) = true ∧ ∀ e, e ≠ e₀ → ¬(isUnanimous (ω e) = true)).card =
      (2 ^ r - 2) ^ ((deltaClosePairs n δ).card - 1) := by
  let E := {p : Fin n × Fin n // p ∈ deltaClosePairs n δ}
  let T : E → Finset (Fin r → Bool) := fun e ↦
    if e = e₀ then {fun _ ↦ true}
    else Finset.univ.filter fun v ↦ ¬(isUnanimous v = true)
  have hEq : (Finset.univ.filter fun ω : JNDSample n δ r ↦
      isAllTrue (ω e₀) = true ∧ ∀ e, e ≠ e₀ → ¬(isUnanimous (ω e) = true)) =
      Fintype.piFinset T := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hT, hO⟩ e
      dsimp only [T]
      split_ifs with he
      · subst he
        rw [Finset.mem_singleton, funext_iff]
        exact (isAllTrue_eq_true _).1 hT
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hO e he
    · intro h
      refine ⟨?_, ?_⟩
      · have h0 := h e₀
        dsimp only [T] at h0
        simp only [↓reduceIte, Finset.mem_singleton, funext_iff] at h0
        exact (isAllTrue_eq_true _).2 h0
      · intro e he
        have he' := h e
        dsimp only [T] at he'
        simp only [he, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        exact he'
  rw [hEq, Fintype.card_piFinset]
  rw [← Finset.prod_mul_prod_compl ({e₀} : Finset E) (fun e ↦ (T e).card)]
  have h1 : ∏ e ∈ ({e₀} : Finset E), (T e).card = 1 := by
    simp [T]
  have h2 : ∏ e ∈ ({e₀} : Finset E)ᶜ, (T e).card =
      (2 ^ r - 2) ^ ((deltaClosePairs n δ).card - 1) := by
    have hconst : ∀ e ∈ ({e₀} : Finset E)ᶜ, (T e).card = 2 ^ r - 2 := by
      intro e he
      have hne : e ≠ e₀ := by simpa using he
      dsimp only [T]
      simp only [hne, ↓reduceIte, card_filter_not_isUnanimous hr]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_coe]
  rw [h1, one_mul, h2]

private lemma event_prob_ge_half {M r : ℕ} (hr : 1 ≤ r)
    (hMr : 4 * M ≤ 2 ^ r) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) ≤
      (((2 ^ r - 2) ^ (M - 1) : ℕ) : ℝ) / (((2 ^ r) ^ M : ℕ) : ℝ) := by
  have h2rPos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2le : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  cases M with
  | zero =>
    simp only [Nat.zero_sub, pow_zero, Nat.cast_one, div_one]
    have h2 : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith
  | succ m =>
    have hsubCast : ((2 ^ r - 2 : ℕ) : ℝ) / (2 : ℝ) ^ r = 1 - 2 / (2 : ℝ) ^ r := by
      rw [Nat.cast_sub h2le]
      push_cast
      field_simp [ne_of_gt h2rPos]
    have hsplit : (((2 ^ r - 2) ^ (m + 1 - 1) : ℕ) : ℝ) / (((2 ^ r) ^ (m + 1) : ℕ) : ℝ) =
        (1 - 2 / (2 : ℝ) ^ r) ^ m * (2 : ℝ) ^ (-(r : ℤ)) := by
      simp only [Nat.add_sub_cancel]
      rw [← hsubCast, div_pow, zpow_neg, zpow_natCast]
      push_cast
      rw [pow_succ]
      field_simp [ne_of_gt h2rPos]
    rw [hsplit]
    have hbern : 1 - (m : ℝ) * (2 / (2 : ℝ) ^ r) ≤ (1 - 2 / (2 : ℝ) ^ r) ^ m := by
      have h := one_add_mul_le_pow (a := -(2 / (2 : ℝ) ^ r)) (by
        have hle1 : (2 : ℝ) / (2 : ℝ) ^ r ≤ 1 :=
          (div_le_one h2rPos).2 (by exact_mod_cast h2le)
        linarith) m
      have hl : 1 + (m : ℝ) * -(2 / (2 : ℝ) ^ r) = 1 - (m : ℝ) * (2 / (2 : ℝ) ^ r) := by ring
      have hr' : 1 + -(2 / (2 : ℝ) ^ r) = 1 - 2 / (2 : ℝ) ^ r := by ring
      rwa [hl, hr'] at h
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (m : ℝ) * (2 / (2 : ℝ) ^ r) := by
      have hmR : 4 * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ r := by exact_mod_cast hMr
      have hdiv : (m : ℝ) * (2 / (2 : ℝ) ^ r) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ h2rPos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    exact mul_le_mul_of_nonneg_right (le_trans hhalf hbern) (by positivity)

private lemma sum_range_succ_mul_two (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    nlinarith

private lemma sum_weighted_explosion (m : ℕ) :
    m ^ 3 ≤ 6 * ∑ k ∈ Finset.range m, (k + 1) * (m + 3 - k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hmono : ∑ k ∈ Finset.range m, (k + 1) * (m + 3 - k) +
        ∑ k ∈ Finset.range m, (k + 1) =
        ∑ k ∈ Finset.range m, (k + 1) * (m + 1 + 3 - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.1 hk
      have hsub : m + 1 + 3 - k = (m + 3 - k) + 1 := by omega
      rw [hsub]
      ring
    have htri := sum_range_succ_mul_two m
    have hlast : (m + 1) * (m + 1 + 3 - m) = 4 * (m + 1) := by
      have : m + 1 + 3 - m = 4 := by omega
      rw [this]; ring
    nlinarith

/-- **Quantitative JND lower bound for literal `CandidateSort`** (`StepPolicy.literal`):
for any $\delta \ge 3$, $n = 2\delta + 1$, and $r \ge 1$ with $4 n \delta \le 2^r$:
1. $\mathbb{E}[\mathrm{verifications}] \ge \frac{(\delta - 2)^3}{12} \cdot 2^{-r}$;
2. $\mathbb{E}[\mathrm{minHeapInsertVerifs}] \ge \frac{(\delta - 2)^3}{12} \cdot 2^{-r}$;
3. if $\delta \ge 4$, letting $a = \lfloor \delta / 2 \rfloor$,
   $\mathbb{E}[\sum_t \log c_t] \ge \frac{a (a - 1)}{4} \log(a) \cdot 2^{-r}$. -/
theorem literalCandidateSort_expected_verifications_jnd_lower_bound {δ r : ℕ}
    (hδ : 3 ≤ δ) (hr : 1 ≤ r) (h4 : 4 * (2 * δ + 1) * δ ≤ 2 ^ r) :
    let n := 2 * δ + 1
    (((δ - 2 : ℕ) : ℝ) ^ 3 / 12) * (2 : ℝ) ^ (-(r : ℤ)) ≤
      jndExpectation n δ r (fun ω ↦
        ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ .literal).verifications : ℝ)) ∧
    (((δ - 2 : ℕ) : ℝ) ^ 3 / 12) * (2 : ℝ) ^ (-(r : ℤ)) ≤
      jndExpectation n δ r (fun ω ↦
        ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
          .literal).minHeapInsertVerifs : ℝ)) ∧
    (4 ≤ δ →
      (((δ / 2 * (δ / 2 - 1) : ℕ) : ℝ) / 4) * Real.log ((δ / 2 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(r : ℤ)) ≤
        jndExpectation n δ r (fun ω ↦
          logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ .literal))) := by
  intro n
  let E := {p : Fin n × Fin n // p ∈ deltaClosePairs n δ}
  set M := (deltaClosePairs n δ).card
  have hMle : M ≤ n * δ := card_deltaClosePairs_le (by omega : δ ≤ n)
  have h4M : 4 * M ≤ 2 ^ r := by
    calc 4 * M ≤ 4 * (n * δ) := by omega
      _ = 4 * (2 * δ + 1) * δ := by dsimp only [n]; ring
      _ ≤ 2 ^ r := h4
  have hprob := event_prob_ge_half hr h4M
  let Ev : E → Finset (JNDSample n δ r) := fun e₀ ↦
    Finset.univ.filter fun ω ↦
      isAllTrue (ω e₀) = true ∧ ∀ e, e ≠ e₀ → ¬(isUnanimous (ω e) = true)
  have hDisj : Set.PairwiseDisjoint (Set.univ : Set E) Ev := by
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω h1 h2
    have hT := (Finset.mem_filter.1 h1).2.1
    have hnotU := (Finset.mem_filter.1 h2).2.2 e₁ hne
    apply hnotU
    rw [isUnanimous_eq_true]
    exact Or.inl ((isAllTrue_eq_true _).1 hT)
  -- Master subset-sum reduction for any nonnegative functional `f` bounded below on `Ev e` by `b e`
  have hSumReduce : ∀ (B : Finset E) (f : JNDSample n δ r → ℝ) (b : E → ℝ),
      (∀ ω, 0 ≤ f ω) → (∀ e ∈ B, 0 ≤ b e) → (∀ e ∈ B, ∀ ω ∈ Ev e, b e ≤ f ω) →
      (∑ e ∈ B, b e) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) ≤ jndExpectation n δ r f := by
    intro B f b hf0 hb0 hfb
    dsimp only [jndExpectation]
    have hbi : (B.biUnion Ev) ⊆ Finset.univ := Finset.subset_univ _
    have hle1 : (∑ ω ∈ B.biUnion Ev, f ω) ≤ ∑ ω : JNDSample n δ r, f ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hbi (fun ω _ _ ↦ hf0 ω)
    have hle2 : ∑ e ∈ B, ((Ev e).card : ℝ) * b e ≤ ∑ ω ∈ B.biUnion Ev, f ω := by
      rw [Finset.sum_biUnion (fun e₁ _ e₂ _ hne ↦ hDisj (Set.mem_univ _) (Set.mem_univ _) hne)]
      refine Finset.sum_le_sum fun e he ↦ ?_
      calc ((Ev e).card : ℝ) * b e
          = ∑ _ω ∈ Ev e, b e := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ Ev e, f ω := Finset.sum_le_sum fun ω hω ↦ hfb e he ω hω
    have hcardEv : ∀ e : E, ((Ev e).card : ℝ) = (((2 ^ r - 2) ^ (M - 1) : ℕ) : ℝ) := by
      intro e; exact_mod_cast card_singleAllTrue_event hr e
    have hsumDiv : (∑ e ∈ B, b e) * ((((2 ^ r - 2) ^ (M - 1) : ℕ) : ℝ) /
        (((2 ^ r) ^ M : ℕ) : ℝ)) ≤
        (∑ ω : JNDSample n δ r, f ω) / (Fintype.card (JNDSample n δ r) : ℝ) := by
      rw [card_jndSample]
      calc (∑ e ∈ B, b e) * ((((2 ^ r - 2) ^ (M - 1) : ℕ) : ℝ) / (((2 ^ r) ^ M : ℕ) : ℝ))
          = (∑ e ∈ B, ((Ev e).card : ℝ) * b e) / (((2 ^ r) ^ M : ℕ) : ℝ) := by
            simp_rw [hcardEv, ← Finset.mul_sum]; ring
        _ ≤ (∑ ω ∈ B.biUnion Ev, f ω) / (((2 ^ r) ^ M : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hle2 (Nat.cast_nonneg _)
        _ ≤ (∑ ω : JNDSample n δ r, f ω) / (((2 ^ r) ^ M : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hle1 (Nat.cast_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_left hprob (Finset.sum_nonneg hb0)) hsumDiv
  -- Bijection between {(k, j) | k < m, j < k + 1} and bad-pair subsets B(m)
  have hBadBij : ∀ (m : ℕ) (hm : m ≤ δ - 2),
      let Bm : Finset E := Finset.univ.filter fun e : E ↦
        1 ≤ e.1.1.val ∧ e.1.1.val ≤ m ∧ δ + 1 ≤ e.1.2.val ∧ e.1.2.val ≤ e.1.1.val + δ
      ∀ (w : ℕ → ℕ),
        ∑ e ∈ Bm, w e.1.1.val = ∑ k ∈ Finset.range m, (k + 1) * w (k + 1) := by
    intro m hm Bm w
    let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range m).sigma fun k ↦ Finset.range (k + 1)
    have hEq : ∑ p ∈ S, w (p.1 + 1) = ∑ e ∈ Bm, w e.1.1.val := by
      refine Finset.sum_bij
        (fun p hp ↦ ⟨(⟨p.1 + 1, by
            simp only [S, Finset.mem_sigma, Finset.mem_range] at hp; omega⟩,
          ⟨δ + 1 + p.2, by
            simp only [S, Finset.mem_sigma, Finset.mem_range] at hp; omega⟩), by
          simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
          rw [mem_deltaClosePairs]
          exact ⟨by rw [Fin.lt_def]; dsimp only; omega, by dsimp only; omega⟩⟩)
        ?hi ?hinj ?hsurj ?hval
      · intro p hp
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Bm, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hv1 : p₁.1 + 1 = p₂.1 + 1 := congrArg (fun e : E ↦ e.1.1.val) hEq
        have hv2 : δ + 1 + p₁.2 = δ + 1 + p₂.2 := congrArg (fun e : E ↦ e.1.2.val) hEq
        exact Sigma.ext (by omega) (heq_of_eq (by omega))
      · intro e he
        simp only [Bm, Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine ⟨⟨e.1.1.val - 1, e.1.2.val - (δ + 1)⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_sigma, Finset.mem_range]
          omega
        · apply Subtype.ext
          apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
      · intro p _
        rfl
    rw [← hEq, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  let B : Finset E := Finset.univ.filter fun e : E ↦
    1 ≤ e.1.1.val ∧ e.1.1.val ≤ δ - 2 ∧ δ + 1 ≤ e.1.2.val ∧ e.1.2.val ≤ e.1.1.val + δ
  have hBsumNat : (δ - 2) ^ 3 ≤ 6 * ∑ e ∈ B, (δ + 2 - e.1.1.val) := by
    have h1 := hBadBij (δ - 2) le_rfl (fun v ↦ δ + 2 - v)
    rw [h1]
    have h2 := sum_weighted_explosion (δ - 2)
    have hcongr : ∑ k ∈ Finset.range (δ - 2), (k + 1) * (δ - 2 + 3 - k) =
        ∑ k ∈ Finset.range (δ - 2), (k + 1) * (δ + 2 - (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.1 hk
      congr 1; omega
    rwa [hcongr] at h2
  have hBsumR : ((δ - 2 : ℕ) : ℝ) ^ 3 / 6 ≤ ∑ e ∈ B, ((δ + 2 - e.1.1.val : ℕ) : ℝ) := by
    have hR : ((δ - 2 : ℕ) : ℝ) ^ 3 ≤ 6 * ∑ e ∈ B, ((δ + 2 - e.1.1.val : ℕ) : ℝ) := by
      exact_mod_cast hBsumNat
    linarith
  have hExplOnEv : ∀ e ∈ B, ∀ ω ∈ Ev e,
      let st := candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ .literal
      δ + 2 - e.1.1.val ≤ st.verifications ∧
      δ + 2 - e.1.1.val ≤ st.minHeapInsertVerifs ∧
      Real.log ((δ + 2 - e.1.1.val : ℕ) : ℝ) ≤ logHeapSum st := by
    intro e he ω hω
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hmem := Finset.mem_filter.1 hω
    have hEqG : jndGraph n δ r ω = singleEdgeGraph n δ e.1.2 e.1.1 :=
      jndGraph_eq_singleEdgeGraph hr e.2 ω hmem.2.1 hmem.2.2
    have hEqSt := candidateSortState_congr_graph (instDecidableRelJndGraph n δ r ω)
      (instDecidableRelSwitchListGraph n δ [(e.1.2, e.1.1)]) hEqG
      (canonicalCmp n) δ δ .literal
    have hexp := literalCandidateSort_singleEdge_explosion hδ he.1 he.2.1 he.2.2.1 he.2.2.2
    dsimp only
    rw [hEqSt]
    exact ⟨hexp.1, hexp.2.1, hexp.2.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := hSumReduce B
      (fun ω ↦ ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
        .literal).verifications : ℝ))
      (fun e ↦ ((δ + 2 - e.1.1.val : ℕ) : ℝ))
      (fun _ ↦ Nat.cast_nonneg _)
      (fun _ _ ↦ Nat.cast_nonneg _)
      (fun e he ω hω ↦ by exact_mod_cast (hExplOnEv e he ω hω).1)
    have hmul := mul_le_mul_of_nonneg_right hBsumR
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))
    linarith
  · have h := hSumReduce B
      (fun ω ↦ ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
        .literal).minHeapInsertVerifs : ℝ))
      (fun e ↦ ((δ + 2 - e.1.1.val : ℕ) : ℝ))
      (fun _ ↦ Nat.cast_nonneg _)
      (fun _ _ ↦ Nat.cast_nonneg _)
      (fun e he ω hω ↦ by exact_mod_cast (hExplOnEv e he ω hω).2.1)
    have hmul := mul_le_mul_of_nonneg_right hBsumR
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))
    linarith
  · intro hδ4
    let a : ℕ := δ / 2
    have ha2 : 2 ≤ a := by omega
    have haSub : a - 1 ≤ δ - 2 := by omega
    let B' : Finset E := Finset.univ.filter fun e : E ↦
      1 ≤ e.1.1.val ∧ e.1.1.val ≤ a - 1 ∧ δ + 1 ≤ e.1.2.val ∧ e.1.2.val ≤ e.1.1.val + δ
    have hB'sub : B' ⊆ B := by
      intro e he
      simp only [B', B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      omega
    have hB'card : 2 * B'.card = a * (a - 1) := by
      have h1 := hBadBij (a - 1) haSub (fun _ ↦ 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      have h2 := sum_range_succ_mul_two (a - 1)
      rw [h1, h2]
      have : a - 1 + 1 = a := by omega
      rw [this, mul_comm]
    have hlogNonneg : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
    have h := hSumReduce B'
      (fun ω ↦ logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ .literal))
      (fun _ ↦ Real.log (a : ℝ))
      (fun ω ↦ by
        rw [candidateSortState_eq]
        exact candidateSortSteps_logHeapSum_nonneg _ _ _ _ _ _)
      (fun _ _ ↦ hlogNonneg)
      (fun e he ω hω ↦ by
        have hbase := (hExplOnEv e (hB'sub he) ω hω).2.2
        simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hale : (a : ℝ) ≤ ((δ + 2 - e.1.1.val : ℕ) : ℝ) := by
          exact_mod_cast (show a ≤ δ + 2 - e.1.1.val by omega)
        have haPos : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
        exact le_trans (Real.log_le_log haPos hale) hbase)
    have hsumB' : ∑ _e ∈ B', Real.log (a : ℝ) =
        (((a * (a - 1) : ℕ) : ℝ) / 2) * Real.log (a : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcR : (B'.card : ℝ) = ((a * (a - 1) : ℕ) : ℝ) / 2 := by
        have hR : 2 * (B'.card : ℝ) = ((a * (a - 1) : ℕ) : ℝ) := by exact_mod_cast hB'card
        linarith
      rw [hcR]
    rw [hsumB'] at h
    have heq : (((a * (a - 1) : ℕ) : ℝ) / 2) * Real.log (a : ℝ) *
        ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) =
        (((a * (a - 1) : ℕ) : ℝ) / 4) * Real.log (a : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by ring
    linarith

/-- **Disproof of Theorem 3.7 (`expected-verifications-discrete`, `main.tex:406-414`) and
Corollary 3.8(3) (`main.tex:421`) for literal `CandidateSort` (`StepPolicy.literal`)**:
for every constant $C \in \mathbb{R}$, there exist $n, \delta, r \in \mathbb{N}$ with
$2\delta < n$, $1 \le \delta$, $1 \le r$, and $r \ge \log_2 n + \log_2 \delta$ such that under
the JND model, literal `CandidateSort` exceeds BOTH $C \cdot n \delta 2^{-r}$ AND $C$ in expected
exact verifications, expected universal heap-insertion comparisons, and expected log-heap cost
$\mathbb{E}[\sum_t \log c_t]$. -/
theorem literalCandidateSort_expected_verifications_jnd_counterexample (C : ℝ) :
    ∃ n δ r : ℕ, 2 * δ < n ∧ 1 ≤ δ ∧ 1 ≤ r ∧
      Real.logb 2 (n : ℝ) + Real.logb 2 (δ : ℝ) ≤ (r : ℝ) ∧
      C * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) <
        jndExpectation n δ r (fun ω ↦
          ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
            .literal).verifications : ℝ)) ∧
      C < jndExpectation n δ r (fun ω ↦
          ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
            .literal).verifications : ℝ)) ∧
      C * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) <
        jndExpectation n δ r (fun ω ↦
          ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
            .literal).minHeapInsertVerifs : ℝ)) ∧
      C < jndExpectation n δ r (fun ω ↦
          ((candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ
            .literal).minHeapInsertVerifs : ℝ)) ∧
      C * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) <
        jndExpectation n δ r (fun ω ↦
          logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ .literal)) ∧
      C < jndExpectation n δ r (fun ω ↦
          logHeapSum (candidateSortState (jndGraph n δ r ω) (canonicalCmp n) δ δ .literal)) := by
  let K : ℝ := max C 0 + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [le_max_right C 0]
  have hCK : C < K := by dsimp only [K]; linarith [le_max_left C 0]
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (1024 * K))
  let q : ℕ := max 8 m
  have hq8 : 8 ≤ q := le_max_left 8 m
  have hqm : m ≤ q := le_max_right 8 m
  let δ : ℕ := 2 * q
  let n : ℕ := 2 * δ + 1
  let r : ℕ := Nat.clog 2 (4 * n * δ)
  have hδ4 : 4 ≤ δ := by omega
  have h4nδ_gt1 : 1 < 4 * n * δ := by dsimp only [n, δ]; nlinarith
  have hr1 : 1 ≤ r := Nat.clog_pos (by norm_num) h4nδ_gt1
  have h4le : 4 * n * δ ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) (4 * n * δ)
  have hlt8 : 2 ^ r < 8 * n * δ := by
    have hpred : 2 ^ (r - 1) < 4 * n * δ := by
      by_contra hge
      have hle := Nat.clog_le_of_le_pow (Nat.le_of_not_lt hge)
      omega
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      ring
    nlinarith
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hδPos : (0 : ℝ) < δ := Nat.cast_pos.2 (by omega)
  have hlogSum : Real.logb 2 (n : ℝ) + Real.logb 2 (δ : ℝ) ≤ (r : ℝ) := by
    rw [← Real.logb_mul (ne_of_gt hnPos) (ne_of_gt hδPos)]
    have hle : (n : ℝ) * (δ : ℝ) ≤ (2 : ℝ) ^ r := by
      have hnat : n * δ ≤ 2 ^ r := by nlinarith
      exact_mod_cast hnat
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hnPos hδPos) hle
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hmono
  have hLB := literalCandidateSort_expected_verifications_jnd_lower_bound
    (by omega : 3 ≤ δ) hr1 h4le
  have hqExp : Real.exp (1024 * K) < (q : ℝ) := lt_of_lt_of_le hm (Nat.cast_le.2 hqm)
  have hqLin : 1024 * K < (q : ℝ) := by
    have := Real.add_one_le_exp (1024 * K)
    linarith
  have hqLog : 1024 * K < Real.log (q : ℝ) := by
    rw [← Real.log_exp (1024 * K)]
    exact Real.log_lt_log (Real.exp_pos _) hqExp
  have hnd_le : (n : ℝ) * (δ : ℝ) ≤ 9 * (q : ℝ) ^ 2 := by
    have hnat : n * δ ≤ 9 * q ^ 2 := by
      have : n * δ = (4 * q + 1) * (2 * q) := by dsimp only [n, δ]; ring
      rw [this]
      nlinarith
    exact_mod_cast hnat
  have h2rPos : (0 : ℝ) < (2 : ℝ) ^ (-(r : ℤ)) := by positivity
  have h8nd_gt1 : 1 < 8 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      one_lt_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
    have hR : ((2 ^ r : ℕ) : ℝ) < ((8 * n * δ : ℕ) : ℝ) := Nat.cast_lt.2 hlt8
    push_cast at hR
    linarith
  have hBridge : ∀ E : ℝ, 8 * K * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) < E →
      C * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) < E ∧ C < E := by
    intro E hE
    have hnd2Pos : 0 < (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by positivity
    constructor
    · have h1 : C * ((n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) <
          (8 * K) * ((n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) :=
        mul_lt_mul_of_pos_right (by linarith) hnd2Pos
      linarith
    · have h1 : K * 1 < K * (8 * (n : ℝ) * (δ : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) :=
        mul_lt_mul_of_pos_left h8nd_gt1 (by linarith)
      linarith
  have hPolyStrict : 8 * K * (n : ℝ) * (δ : ℝ) < ((δ - 2 : ℕ) : ℝ) ^ 3 / 12 := by
    have hqR : (8 : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 hq8
    have hδsub : (q : ℝ) ≤ ((δ - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show q ≤ δ - 2 by omega)
    have hcube : (q : ℝ) ^ 3 ≤ ((δ - 2 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hδsub 3
    have hq2Pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have h1 : 8 * K * (9 * (q : ℝ) ^ 2) < (q : ℝ) ^ 3 / 12 := by nlinarith
    have h2 : 8 * K * ((n : ℝ) * (δ : ℝ)) ≤ 8 * K * (9 * (q : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hnd_le (by positivity)
    linarith
  have hLogStrict : 8 * K * (n : ℝ) * (δ : ℝ) <
      (((δ / 2 * (δ / 2 - 1) : ℕ) : ℝ) / 4) * Real.log ((δ / 2 : ℕ) : ℝ) := by
    have hdivEq : δ / 2 = q := by omega
    rw [hdivEq]
    have hq2 : (q : ℝ) ^ 2 / 2 ≤ ((q * (q - 1) : ℕ) : ℝ) := by
      have hnat : q ^ 2 ≤ 2 * (q * (q - 1)) := by
        have h1 : q - 1 + 1 = q := by omega
        nlinarith
      have hR : (q : ℝ) ^ 2 ≤ 2 * ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlogPos : 0 < Real.log (q : ℝ) := by linarith
    have h1 : (q : ℝ) ^ 2 / 8 * (1024 * K) <
        (((q * (q - 1) : ℕ) : ℝ) / 4) * Real.log (q : ℝ) := by
      have ha : (q : ℝ) ^ 2 / 8 * (1024 * K) < (q : ℝ) ^ 2 / 8 * Real.log (q : ℝ) :=
        mul_lt_mul_of_pos_left hqLog (by positivity)
      have hb : (q : ℝ) ^ 2 / 8 * Real.log (q : ℝ) ≤
          (((q * (q - 1) : ℕ) : ℝ) / 4) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogPos)
      linarith
    have h2 : 8 * K * ((n : ℝ) * (δ : ℝ)) ≤ 8 * K * (9 * (q : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hnd_le (by positivity)
    have hq2Pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    nlinarith
  have hV := hBridge _ (lt_of_lt_of_le (by
    have := mul_lt_mul_of_pos_right hPolyStrict h2rPos; linarith) hLB.1)
  have hM := hBridge _ (lt_of_lt_of_le (by
    have := mul_lt_mul_of_pos_right hPolyStrict h2rPos; linarith) hLB.2.1)
  have hL := hBridge _ (lt_of_lt_of_le (by
    have := mul_lt_mul_of_pos_right hLogStrict h2rPos; linarith) (hLB.2.2 hδ4))
  exact ⟨n, δ, r, by omega, by omega, hr1, hlogSum, hV.1, hV.2, hM.1, hM.2, hL.1, hL.2⟩

end LiteralJNDCounterexample

end Papers.arxiv_2310_14113
