module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Shan, Dancheng Lu, "Regularity of
   powers of path ideals of line graphs", arXiv:2305.00670, https://arxiv.org/abs/2305.00670,
   DOI: https://doi.org/10.1080/00927872.2024.2367170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2305_00670.Defs

/-!
# Weak Compositions and Powers of Path Ideals of Line Graphs

For the line graph `SimpleGraph.pathGraph n` on `n` vertices and its `t`-path ideal
`(SimpleGraph.pathGraph n).pathIdeal R t` in `MvPolynomial (Fin n) R`, this module develops the
combinatorics of weak compositions (`Finset.CountingToolbox.weakCompositions`) and the monomial
structure of powers of line-graph path ideals from Jiawen Shan and Dancheng Lu, *Regularity of
powers of path ideals of line graphs* (`arXiv:2305.00670`):

1. **Stars and bars formula (`Finset.CountingToolbox.weakCompositions`)**:
   boundary evaluations (`s = 0` and `k = 1`) and exact binomial cardinality formulas
   `(s + k - 1).choose (k - 1)` and `(s + k - 1).choose s` for `1 ≤ k`.
2. **Segment-power exponents and monomial products (`pathSegmentPowExp`)**:
   coordinate evaluation, additivity, standard basis evaluation, degree formula `(∑ i, a i) * t`,
   connection to monomial products `∏ i, SimpleGraph.pathSegmentMonomial R ht i ^ a i`, and
   unconditional injectivity for `1 ≤ t ≤ n`.
3. **Minimal monomial generators of `((SimpleGraph.pathGraph n).pathIdeal R t) ^ s`**:
   uniqueness of segment-power factorizations over any nontrivial commutative semiring, ideal-span
   and Dickson minimal-basis characterizations via
   `Finset.CountingToolbox.weakCompositions (n - t + 1) s`, generation in single degree `s * t`,
   and the minimal generator count `(s + n - t).choose s`.
4. **Prefix-variable degree formula when `n ≤ 2 * t`**:
   for every vertex `v : Fin n` with `v.1 < n - t`, `SimpleGraph.pathSegmentExp ht i v` is `1` if
   `i.1 ≤ v.1` and `0` otherwise, so `pathSegmentPowExp ht a v = ∑ i with i.1 ≤ v.1, a i`.

## Main declarations

- `linePathIdeal_eq_span`: 1-to-1 recall of `SimpleGraph.pathIdeal_pathGraph_eq_span`.
- `weakCompositions_zero_right`, `weakCompositions_one_left`, `card_weakCompositions`,
  `card_weakCompositions_eq_choose`: boundary evaluations and stars-and-bars binomial cardinality
  formulas for `Finset.CountingToolbox.weakCompositions`.
- `pathSegmentPowExp_apply`, `pathSegmentPowExp_zero`, `pathSegmentPowExp_add`,
  `pathSegmentPowExp_single`, `pathSegmentPowExp_degree`, `prod_pathSegmentMonomial_pow`,
  `pathSegmentPowExp_injective`, `prod_pathSegmentMonomial_pow_eq_iff`: segment-power exponents,
  monomial products, and injectivity / unique factorization.
- `pathIdeal_pathGraph_pow_eq_span`, `pathIdeal_pathGraph_pow_eq_span_prod`,
  `minimalMonomialExponents_pathIdeal_pathGraph_pow`,
  `minimalMonomialFinset_pathIdeal_pathGraph_pow`,
  `minimalMonomialGenerators_pathIdeal_pathGraph_pow`,
  `isGeneratedInSingleDegree_pathIdeal_pathGraph_pow`,
  `card_minimalMonomialFinset_pathIdeal_pathGraph_pow`,
  `card_minimalMonomialFinset_pathIdeal_pathGraph_pow_add`: minimal monomial generating set and
  cardinality of powers of `(SimpleGraph.pathGraph n).pathIdeal R t`.
- `pathSegmentExp_apply_of_lt_sub`, `pathSegmentPowExp_apply_of_lt_sub`: prefix-variable degree
  formulas in the regime `t ≤ n` and `n ≤ 2 * t`.
- `card_minimalMonomialFinset_pathIdeal_pathGraph_four_three_sq`: concrete intended-domain check on
  `((SimpleGraph.pathGraph 4).pathIdeal ℚ 3) ^ 2`.

## Source correspondence

Source file: `main.tex` (`arXiv:2305.00670`, Section 2, lines
153–205):

- Equation `\label{C}` (lines 154–156): `weakCompositions_zero_right`,
  `weakCompositions_one_left`, `card_weakCompositions`, `card_weakCompositions_eq_choose`.
- Lemma `\label{3.1}` (lines 160–168): `pathSegmentPowExp_apply`, `pathSegmentPowExp_zero`,
  `pathSegmentPowExp_add`, `pathSegmentPowExp_single`, `pathSegmentPowExp_degree`,
  `prod_pathSegmentMonomial_pow`, `pathSegmentPowExp_injective`,
  `prod_pathSegmentMonomial_pow_eq_iff`, `pathIdeal_pathGraph_pow_eq_span`,
  `pathIdeal_pathGraph_pow_eq_span_prod`, `minimalMonomialExponents_pathIdeal_pathGraph_pow`,
  `minimalMonomialFinset_pathIdeal_pathGraph_pow`,
  `minimalMonomialGenerators_pathIdeal_pathGraph_pow`,
  `isGeneratedInSingleDegree_pathIdeal_pathGraph_pow`,
  `card_minimalMonomialFinset_pathIdeal_pathGraph_pow`,
  `card_minimalMonomialFinset_pathIdeal_pathGraph_pow_add`.
- Fact `(\diamond)` inside the proof of Theorem `\label{main1.1}` (lines 203–204):
  `pathSegmentExp_apply_of_lt_sub`, `pathSegmentPowExp_apply_of_lt_sub`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

/-! ### 1. Base Ideal Recall and Stars-and-Bars Formula -/

/-- 1-to-1 recall of `SimpleGraph.pathIdeal_pathGraph_eq_span`: for `1 ≤ t ≤ n`,
`(SimpleGraph.pathGraph n).pathIdeal R t` is spanned by the contiguous `t`-segment monomials
`SimpleGraph.pathSegmentMonomial R ht`. -/
theorem linePathIdeal_eq_span (R : Type*) [CommSemiring R] {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) :
    (SimpleGraph.pathGraph n).pathIdeal R t =
      Ideal.span (Set.range (SimpleGraph.pathSegmentMonomial R ht)) :=
  SimpleGraph.pathIdeal_pathGraph_eq_span R ht1 ht

/-- The unique weak composition of `0` into `k` parts is the zero tuple `0 : Fin k → ℕ`. -/
theorem weakCompositions_zero_right (k : ℕ) :
    Finset.CountingToolbox.weakCompositions k 0 = {0} := by
  ext a
  rw [Finset.CountingToolbox.mem_weakCompositions, Finset.mem_singleton, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), ?_⟩
  rintro rfl _ _
  rfl

/-- For `k = 1`, `Finset.CountingToolbox.weakCompositions 1 s` consists solely of the constant
tuple `fun _ ↦ s`. -/
theorem weakCompositions_one_left (s : ℕ) :
    Finset.CountingToolbox.weakCompositions 1 s = {fun _ : Fin 1 ↦ s} := by
  ext a
  rw [Finset.CountingToolbox.mem_weakCompositions, Fin.sum_univ_one, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h], fun h ↦ by rw [h]⟩

/-- Stars-and-bars cardinality formula: for `1 ≤ k` and any `s : ℕ`, the number of weak
compositions of `s` into `k` nonnegative parts is `(s + k - 1).choose (k - 1)`. -/
theorem card_weakCompositions {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (Finset.CountingToolbox.weakCompositions k s).card = (s + k - 1).choose (k - 1) :=
  Finset.CountingToolbox.card_stars_and_bars (by omega : 0 < k) s

/-- Symmetric stars-and-bars cardinality formula: for `1 ≤ k` and any `s : ℕ`, the number of weak
compositions of `s` into `k` nonnegative parts is `(s + k - 1).choose s`. -/
theorem card_weakCompositions_eq_choose {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (Finset.CountingToolbox.weakCompositions k s).card = (s + k - 1).choose s := by
  rw [card_weakCompositions hk s]
  have hsub : s + k - 1 - (k - 1) = s := by omega
  rw [← Nat.choose_symm (by omega : k - 1 ≤ s + k - 1), hsub]

/-! ### 2. Segment-Power Exponents and Powers of `I_t(L_n)` -/

/-- Coordinate evaluation of `pathSegmentPowExp` at vertex `v : Fin n`. -/
@[simp, grind =]
lemma pathSegmentPowExp_apply {n t : ℕ} (ht : t ≤ n) (a : Fin (n - t + 1) → ℕ) (v : Fin n) :
    pathSegmentPowExp ht a v =
      ∑ i : Fin (n - t + 1), if i.1 ≤ v.1 ∧ v.1 < i.1 + t then a i else 0 := by
  have hsum : (∑ i : Fin (n - t + 1), a i • SimpleGraph.pathSegmentExp ht i) v =
      ∑ i : Fin (n - t + 1), (a i • SimpleGraph.pathSegmentExp ht i) v :=
    map_sum (Finsupp.lapply v : (Fin n →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
  rw [pathSegmentPowExp_def, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, SimpleGraph.pathSegmentExp_apply]
  split_ifs <;> simp

/-- `pathSegmentPowExp` sends the zero tuple `0` to `0`. -/
@[simp]
lemma pathSegmentPowExp_zero {n t : ℕ} (ht : t ≤ n) :
    pathSegmentPowExp ht 0 = 0 := by
  ext v
  simp

/-- `pathSegmentPowExp` preserves pointwise addition of exponent tuples. -/
theorem pathSegmentPowExp_add {n t : ℕ} (ht : t ≤ n) (a b : Fin (n - t + 1) → ℕ) :
    pathSegmentPowExp ht (a + b) = pathSegmentPowExp ht a + pathSegmentPowExp ht b := by
  ext v
  simp only [pathSegmentPowExp_apply, Pi.add_apply, Finsupp.coe_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- `pathSegmentPowExp` sends the `i`-th standard basis vector `Pi.single i c` to
`c • SimpleGraph.pathSegmentExp ht i`. -/
theorem pathSegmentPowExp_single {n t : ℕ} (ht : t ≤ n) (i : Fin (n - t + 1)) (c : ℕ) :
    pathSegmentPowExp ht (Pi.single i c) = c • SimpleGraph.pathSegmentExp ht i := by
  rw [pathSegmentPowExp_def, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, zero_smul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- The total degree of `pathSegmentPowExp ht a` equals `(∑ i, a i) * t`. -/
@[simp, grind =]
theorem pathSegmentPowExp_degree {n t : ℕ} (ht : t ≤ n) (a : Fin (n - t + 1) → ℕ) :
    (pathSegmentPowExp ht a).degree = (∑ i : Fin (n - t + 1), a i) * t := by
  rw [pathSegmentPowExp_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_nsmul, SimpleGraph.pathSegmentExp_degree, smul_eq_mul]

private lemma monomial_one_pow {σ R : Type*} [CommSemiring R] (α : σ →₀ ℕ) (m : ℕ) :
    (MvPolynomial.monomial α (1 : R)) ^ m = MvPolynomial.monomial (m • α) (1 : R) := by
  induction m with
  | zero => rw [pow_zero, zero_smul, MvPolynomial.one_def]
  | succ m ih =>
    rw [pow_succ, ih, MvPolynomial.monomial_mul_monomial, mul_one, succ_nsmul, add_comm]

private lemma prod_monomial_one {ι σ R : Type*} [CommSemiring R] (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : R)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (1 : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      MvPolynomial.monomial_mul_monomial, mul_one]

/-- The product `∏ i, SimpleGraph.pathSegmentMonomial R ht i ^ a i` equals the monic monomial with
exponent `pathSegmentPowExp ht a`. -/
theorem prod_pathSegmentMonomial_pow (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (a : Fin (n - t + 1) → ℕ) :
    (∏ i : Fin (n - t + 1), SimpleGraph.pathSegmentMonomial R ht i ^ a i) =
      MvPolynomial.monomial (pathSegmentPowExp ht a) (1 : R) := by
  rw [pathSegmentPowExp_def, ← prod_monomial_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [SimpleGraph.pathSegmentMonomial_eq_monomial, monomial_one_pow]

/-- For `1 ≤ t ≤ n`, the segment-power exponent map `pathSegmentPowExp ht` is injective on all of
`Fin (n - t + 1) → ℕ` (even without assuming equal coordinate sums). -/
theorem pathSegmentPowExp_injective {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) :
    Function.Injective (pathSegmentPowExp ht) := by
  intro a b hab
  have hcoord : ∀ (m : ℕ) (hm : m < n - t + 1), a ⟨m, hm⟩ = b ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let v : Fin n := ⟨m, by omega⟩
      have hv := congrArg (fun f : Fin n →₀ ℕ ↦ f v) hab
      simp only [pathSegmentPowExp_apply, v] at hv
      let idx : Fin (n - t + 1) := ⟨m, hm⟩
      have hsplit_a :
          (∑ j : Fin (n - t + 1), if j.1 ≤ m ∧ m < j.1 + t then a j else 0) =
            (∑ j ∈ Finset.univ.erase idx, if j.1 ≤ m ∧ m < j.1 + t then a j else 0) + a idx := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ idx)]
        congr 1
        have hself : idx.1 ≤ m ∧ m < idx.1 + t := ⟨le_rfl, by dsimp [idx]; omega⟩
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hself)
      have hsplit_b :
          (∑ j : Fin (n - t + 1), if j.1 ≤ m ∧ m < j.1 + t then b j else 0) =
            (∑ j ∈ Finset.univ.erase idx, if j.1 ≤ m ∧ m < j.1 + t then b j else 0) + b idx := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ idx)]
        congr 1
        have hself : idx.1 ≤ m ∧ m < idx.1 + t := ⟨le_rfl, by dsimp [idx]; omega⟩
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hself)
      have herase_eq :
          (∑ j ∈ Finset.univ.erase idx, if j.1 ≤ m ∧ m < j.1 + t then a j else 0) =
            ∑ j ∈ Finset.univ.erase idx, if j.1 ≤ m ∧ m < j.1 + t then b j else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjne : j ≠ idx := (Finset.mem_erase.mp hj).1
        split_ifs with hjm
        · have hjlt : j.1 < m := lt_of_le_of_ne hjm.1 fun heq ↦ hjne (Fin.ext heq)
          exact ih j.1 hjlt j.2
        · rfl
      rw [hsplit_a, hsplit_b, herase_eq] at hv
      exact Nat.add_left_cancel hv
  exact funext fun i ↦ hcoord i.1 i.2

/-- Over any nontrivial commutative semiring `R` and `1 ≤ t ≤ n`, two segment-monomial power
products `∏ i, u_i ^ (a i)` and `∏ i, u_i ^ (b i)` are equal in `MvPolynomial (Fin n) R` if and
only if `a = b`. -/
theorem prod_pathSegmentMonomial_pow_eq_iff (R : Type*) [CommSemiring R] [Nontrivial R] {n t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) {a b : Fin (n - t + 1) → ℕ} :
    (∏ i : Fin (n - t + 1), SimpleGraph.pathSegmentMonomial R ht i ^ a i) =
        (∏ i : Fin (n - t + 1), SimpleGraph.pathSegmentMonomial R ht i ^ b i) ↔
      a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [prod_pathSegmentMonomial_pow, prod_pathSegmentMonomial_pow] at heq
  have hc := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff (pathSegmentPowExp ht a)) heq
  simp only [MvPolynomial.coeff_monomial] at hc
  have hexp : pathSegmentPowExp ht b = pathSegmentPowExp ht a := by
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)] at hc
    exact one_ne_zero hc
  exact pathSegmentPowExp_injective ht1 ht hexp.symm

/-- For `1 ≤ t ≤ n` and any `s : ℕ`, the `s`-th power of `(SimpleGraph.pathGraph n).pathIdeal R t`
is spanned by the monic monomials with exponents
`pathSegmentPowExp ht '' Finset.CountingToolbox.weakCompositions (n - t + 1) s`. -/
theorem pathIdeal_pathGraph_pow_eq_span (R : Type*) [CommSemiring R] {n t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ n) (s : ℕ) :
    ((SimpleGraph.pathGraph n).pathIdeal R t) ^ s =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        (pathSegmentPowExp ht ''
          (Finset.CountingToolbox.weakCompositions (n - t + 1) s :
            Set (Fin (n - t + 1) → ℕ)))) := by
  have h1 : (SimpleGraph.pathGraph n).pathIdeal R t =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        Set.range (SimpleGraph.pathSegmentExp ht)) := by
    rw [SimpleGraph.pathIdeal_pathGraph_eq_span R ht1 ht, ← Set.range_comp]
    congr 1
    ext p
    simp [SimpleGraph.pathSegmentMonomial_eq_monomial]
  induction s with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, weakCompositions_zero_right, Finset.coe_singleton,
      Set.image_singleton, pathSegmentPowExp_zero, Set.image_singleton, ← MvPolynomial.one_def,
      Ideal.span_singleton_one]
  | succ s ih =>
    rw [pow_succ, ih, h1, MvPolynomial.span_monomial_image_mul_span_monomial_image]
    congr 2
    ext γ
    simp only [Set.mem_image2, Set.mem_image, Finset.mem_coe,
      Finset.CountingToolbox.mem_weakCompositions, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      classical
      refine ⟨a + Pi.single k 1, ?_, ?_⟩
      · simp [Pi.add_apply, Finset.sum_add_distrib]
      · rw [pathSegmentPowExp_add, pathSegmentPowExp_single, one_smul]
    · rintro ⟨b, hb, rfl⟩
      have hne : ∃ k : Fin (n - t + 1), 1 ≤ b k := by
        by_contra! hall
        have h0 : ∀ k : Fin (n - t + 1), b k = 0 := fun k ↦ Nat.lt_one_iff.mp (hall k)
        have hsum : ∑ k : Fin (n - t + 1), b k = 0 := Finset.sum_eq_zero fun k _ ↦ h0 k
        omega
      obtain ⟨k, hk⟩ := hne
      classical
      let a : Fin (n - t + 1) → ℕ := b - Pi.single k 1
      have hab : a + Pi.single k 1 = b := by
        ext j
        by_cases hj : j = k
        · subst hj
          simp only [a, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [a, hj]
      have hasum : ∑ j : Fin (n - t + 1), a j = s := by
        have hsum_b : ∑ j : Fin (n - t + 1), (a j + (Pi.single k 1 : Fin (n - t + 1) → ℕ) j) =
            s + 1 := by
          simpa [← Pi.add_apply, hab] using hb
        rw [Finset.sum_add_distrib, Finset.sum_pi_single'] at hsum_b
        simp only [Finset.mem_univ, ↓reduceIte] at hsum_b
        omega
      refine ⟨pathSegmentPowExp ht a, ⟨a, hasum, rfl⟩,
        SimpleGraph.pathSegmentExp ht k, ⟨k, rfl⟩, ?_⟩
      rw [← hab, pathSegmentPowExp_add, pathSegmentPowExp_single, one_smul]

/-- For `1 ≤ t ≤ n` and any `s : ℕ`, `((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` is spanned
by the products `∏ i, SimpleGraph.pathSegmentMonomial R ht i ^ a i` over
`a ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s`. -/
theorem pathIdeal_pathGraph_pow_eq_span_prod (R : Type*) [CommSemiring R] {n t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ n) (s : ℕ) :
    ((SimpleGraph.pathGraph n).pathIdeal R t) ^ s =
      Ideal.span ((fun a : Fin (n - t + 1) → ℕ ↦
        ∏ i : Fin (n - t + 1), SimpleGraph.pathSegmentMonomial R ht i ^ a i) ''
          (Finset.CountingToolbox.weakCompositions (n - t + 1) s :
            Set (Fin (n - t + 1) → ℕ))) := by
  rw [pathIdeal_pathGraph_pow_eq_span R ht1 ht s, Set.image_image]
  congr 1
  exact congrArg (· '' _) (funext fun a ↦ (prod_pathSegmentMonomial_pow R ht a).symm)

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, the minimal monomial exponents of
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` are
`pathSegmentPowExp ht '' Finset.CountingToolbox.weakCompositions (n - t + 1) s`. -/
theorem minimalMonomialExponents_pathIdeal_pathGraph_pow (R : Type*) [CommSemiring R] [Nontrivial R]
    {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (s : ℕ) :
    MvPolynomial.minimalMonomialExponents (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) =
      pathSegmentPowExp ht ''
        (Finset.CountingToolbox.weakCompositions (n - t + 1) s :
          Set (Fin (n - t + 1) → ℕ)) := by
  refine MvPolynomial.minimalMonomialExponents_eq_of_span_same_degree
    (d := s * t) (pathIdeal_pathGraph_pow_eq_span R ht1 ht s) ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [Finset.mem_coe, Finset.CountingToolbox.mem_weakCompositions] at ha
  rw [pathSegmentPowExp_degree, ha]

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, the `Finset` of minimal monomial exponents of
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` is
`(Finset.CountingToolbox.weakCompositions (n - t + 1) s).image (pathSegmentPowExp ht)`. -/
theorem minimalMonomialFinset_pathIdeal_pathGraph_pow (R : Type*) [CommSemiring R] [Nontrivial R]
    {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (s : ℕ) :
    MvPolynomial.minimalMonomialFinset (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) =
      (Finset.CountingToolbox.weakCompositions (n - t + 1) s).image (pathSegmentPowExp ht) := by
  rw [← Finset.coe_inj, MvPolynomial.coe_minimalMonomialFinset, Finset.coe_image,
    minimalMonomialExponents_pathIdeal_pathGraph_pow R ht1 ht s]

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, `((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` is a
monomial ideal generated in single degree `s * t`. -/
theorem isGeneratedInSingleDegree_pathIdeal_pathGraph_pow (R : Type*) [CommSemiring R]
    [Nontrivial R] {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (s : ℕ) :
    MvPolynomial.IsGeneratedInSingleDegree
        (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) (s * t) := by
  refine ⟨(SimpleGraph.isMonomialIdeal_pathIdeal R (SimpleGraph.pathGraph n) t).pow s,
    fun α hα ↦ ?_⟩
  rw [minimalMonomialExponents_pathIdeal_pathGraph_pow R ht1 ht s] at hα
  obtain ⟨a, ha, rfl⟩ := hα
  rw [Finset.mem_coe, Finset.CountingToolbox.mem_weakCompositions] at ha
  rw [pathSegmentPowExp_degree, ha]

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, the minimal monomial generating set of
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` has cardinality `(s + n - t).choose s`. -/
theorem card_minimalMonomialFinset_pathIdeal_pathGraph_pow (R : Type*) [CommSemiring R]
    [Nontrivial R] {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (s : ℕ) :
    (MvPolynomial.minimalMonomialFinset (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s)).card =
      (s + n - t).choose s := by
  rw [minimalMonomialFinset_pathIdeal_pathGraph_pow R ht1 ht s,
    Finset.card_image_of_injective _ (pathSegmentPowExp_injective ht1 ht),
    card_weakCompositions_eq_choose (by omega : 1 ≤ n - t + 1) s]
  congr 1
  omega

/-- Equivalent parenthesized form `(s + (n - t)).choose s` for the minimal generator count of
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s`. -/
theorem card_minimalMonomialFinset_pathIdeal_pathGraph_pow_add (R : Type*) [CommSemiring R]
    [Nontrivial R] {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (s : ℕ) :
    (MvPolynomial.minimalMonomialFinset (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s)).card =
      (s + (n - t)).choose s := by
  rw [card_minimalMonomialFinset_pathIdeal_pathGraph_pow R ht1 ht s]
  congr 1
  omega

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, the minimal monomial generators of
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` are the segment-power products
`∏ i, SimpleGraph.pathSegmentMonomial R ht i ^ a i` indexed by weak compositions
`a ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s`, and there are `(s + n - t).choose s`
such minimal generators. -/
theorem minimalMonomialGenerators_pathIdeal_pathGraph_pow (R : Type*) [CommSemiring R]
    [Nontrivial R] [DecidableEq R] {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (s : ℕ) :
    ((MvPolynomial.minimalMonomialFinset (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s)).image
        (fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) =
      (Finset.CountingToolbox.weakCompositions (n - t + 1) s).image
        (fun a : Fin (n - t + 1) → ℕ ↦
          ∏ i : Fin (n - t + 1), SimpleGraph.pathSegmentMonomial R ht i ^ a i)) ∧
      ((MvPolynomial.minimalMonomialFinset (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s)).image
        (fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R))).card =
        (s + n - t).choose s := by
  have hinj : Function.Injective (fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) := by
    intro α β h
    have hc := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff α) h
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc
    by_contra hne
    rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq.symm)] at hc
    exact one_ne_zero hc
  refine ⟨?_, ?_⟩
  · rw [minimalMonomialFinset_pathIdeal_pathGraph_pow R ht1 ht s, Finset.image_image]
    refine Finset.image_congr fun a _ ↦ ?_
    exact (prod_pathSegmentMonomial_pow R ht a).symm
  · rw [Finset.card_image_of_injective _ hinj,
      card_minimalMonomialFinset_pathIdeal_pathGraph_pow R ht1 ht s]

/-! ### 3. Prefix-Variable Degrees in the Regime `t ≤ n ≤ 2 * t` -/

/-- When `t ≤ n` and `n ≤ 2 * t`, for every vertex `v : Fin n` with `v.1 < n - t` and every segment
index `i : Fin (n - t + 1)`, `SimpleGraph.pathSegmentExp ht i v` equals `1` if `i.1 ≤ v.1` and `0`
otherwise. -/
theorem pathSegmentExp_apply_of_lt_sub {n t : ℕ} (ht : t ≤ n) (hn : n ≤ 2 * t)
    (i : Fin (n - t + 1)) {v : Fin n} (hv : v.1 < n - t) :
    SimpleGraph.pathSegmentExp ht i v = if i.1 ≤ v.1 then 1 else 0 := by
  rw [SimpleGraph.pathSegmentExp_apply]
  have hlt : v.1 < i.1 + t := by omega
  simp [hlt]

/-- When `t ≤ n` and `n ≤ 2 * t`, for every vertex `v : Fin n` with `v.1 < n - t` and every tuple
`a : Fin (n - t + 1) → ℕ`, the degree of `X v` in `pathSegmentPowExp ht a` equals the prefix sum
`∑ i : Fin (n - t + 1) with i.1 ≤ v.1, a i`. -/
theorem pathSegmentPowExp_apply_of_lt_sub {n t : ℕ} (ht : t ≤ n) (hn : n ≤ 2 * t)
    (a : Fin (n - t + 1) → ℕ) {v : Fin n} (hv : v.1 < n - t) :
    pathSegmentPowExp ht a v = ∑ i : Fin (n - t + 1) with i.1 ≤ v.1, a i := by
  rw [pathSegmentPowExp_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : v.1 < i.1 + t := by omega
  simp [hlt]

/-! ### 4. Concrete Witness on `SimpleGraph.pathGraph 4` over `ℚ` -/

/-- Concrete intended-domain check: for `n = 4`, `t = 3`, `s = 2` over `ℚ`
(`2 ≤ t ≤ n ≤ 2 * t`), `((SimpleGraph.pathGraph 4).pathIdeal ℚ 3) ^ 2` is generated in single
degree `6` by `(2 + 4 - 3).choose 2 = 3` minimal monomial generators. -/
theorem card_minimalMonomialFinset_pathIdeal_pathGraph_four_three_sq :
    MvPolynomial.IsGeneratedInSingleDegree
        (((SimpleGraph.pathGraph 4).pathIdeal ℚ 3) ^ 2) 6 ∧
      (MvPolynomial.minimalMonomialFinset
        (((SimpleGraph.pathGraph 4).pathIdeal ℚ 3) ^ 2)).card = 3 := by
  refine ⟨isGeneratedInSingleDegree_pathIdeal_pathGraph_pow ℚ (by decide) (by decide) 2, ?_⟩
  rw [card_minimalMonomialFinset_pathIdeal_pathGraph_pow ℚ (by decide) (by decide) 2]
  decide

end Papers.arxiv_2305_00670

end
