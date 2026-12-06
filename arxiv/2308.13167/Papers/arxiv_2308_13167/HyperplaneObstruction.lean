module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Almost No Finite Subset of
   Integers Contains a $q^{th}$ Power Modulo Almost Every Prime", arXiv:2308.13167,
   https://arxiv.org/abs/2308.13167, DOI: https://doi.org/10.7169/facm/2122. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13167.Counting
public import Papers.arxiv_2308_13167.LocalGlobalOdd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Hyperplane-Covering Obstructions, Threshold Constructions, and Counterexamples

Small-cardinality hyperplane-covering obstructions (`k ≤ q`), explicit `(q + 1)`-element non-power
modular `q`-th power sets and infinitude above the `q + 1` threshold (`k ≥ q + 1`), and genuine
integer-set counterexamples illustrating the two statement repairs in Proposition 2.2(2) of
Bhawesh Mishra, *"Almost No Finite Subset of Integers Contains a $q^{th}$ Power Modulo Almost Every
Prime"* (`arXiv:2308.13167v1`), formalized under standard Lean axioms.

## Main declarations

- `containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le`,
  `forall_prime_containsQthPowerMod_iff_exists_isPerfectPow_of_card_le`,
  `containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le_prime`,
  `forall_prime_containsQthPowerMod_iff_exists_isPerfectPow_of_card_le_prime`:
  a finite subset `B ⊆ ℤ` of cardinality at most `q` contains a `q`-th power modulo almost every
  (equivalently, every) prime if and only if `B` contains a perfect `q`-th power.
- `Papers.arxiv_2308_13167.qthPowerAlmostAllSubsets_eq_of_le`,
  `Papers.arxiv_2308_13167.hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero_of_le`,
  `Papers.arxiv_2308_13167.hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero_of_le`:
  exact description and immediate subset-density zero consequences for `𝒮_{q, k}` when `k ≤ q`.
- `Papers.arxiv_2308_13167.remarkExampleSet`,
  `Papers.arxiv_2308_13167.card_remarkExampleSet`,
  `Papers.arxiv_2308_13167.forall_not_isPerfectPow_remarkExampleSet`,
  `Papers.arxiv_2308_13167.containsQthPowerModAlmostAllPrimes_remarkExampleSet`,
  `Papers.arxiv_2308_13167.containsQthPowerModAlmostAllPrimes_remarkExampleSet_of_prime`:
  the explicit `(q + 1)`-element family `{p₁} ∪ {p₁^j p₂ : 0 ≤ j < q}` containing no perfect
  `q`-th power yet containing a `q`-th power modulo almost every prime.
- `Papers.arxiv_2308_13167.infinite_qthPowerAlmostAllSubsets_noPerfectPow`,
  `Papers.arxiv_2308_13167.infinite_qthPowerAlmostAllSubsets_two_noPerfectPow`,
  `Papers.arxiv_2308_13167.infinite_qthPowerAlmostAllSubsets_noPerfectPow_of_prime`,
  `Papers.arxiv_2308_13167.infinite_qthPowerAlmostAllSubsets_of_prime`,
  `Papers.arxiv_2308_13167.mem_qthPowerAlmostAllSubsets_two_three_six`,
  `Papers.arxiv_2308_13167.mem_qthPowerAlmostAllSubsets_two_three_six_twelve`:
  infinitude of `k`-element power-free modular `q`-th power sets for all `k ≥ q + 1`, together with
  concrete witnesses `{2, 3, 6}` (`q = 2, k = 3`) and `{2, 3, 6, 12}` (`q = 3, k = 4`).
- `Papers.arxiv_2308_13167.erratum_prop2_2_two_four`,
  `Papers.arxiv_2308_13167.erratum_prop2_2_integer_ratio`,
  `Papers.arxiv_2308_13167.erratum_prop2_2_weighted_integer_ratio`:
  counterexamples for the unweighted and integer-ratio readings of Proposition 2.2(2).

## Source correspondence (`arXiv:2308.13167v1`, `Mishra_Density.tex`)

- Section 1.2 (line 134): `qthPowerAlmostAllSubsets_eq_of_le`,
  `hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero_of_le`, and
  `hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero_of_le`.
- Section 1.2 (line 136) and Section 2.1.1, Remark 1 (lines 189–191):
  `remarkExampleSet`, `card_remarkExampleSet`,
  `forall_not_isPerfectPow_remarkExampleSet`,
  `containsQthPowerModAlmostAllPrimes_remarkExampleSet`,
  `containsQthPowerModAlmostAllPrimes_remarkExampleSet_of_prime`,
  `infinite_qthPowerAlmostAllSubsets_noPerfectPow`,
  `infinite_qthPowerAlmostAllSubsets_two_noPerfectPow`,
  `infinite_qthPowerAlmostAllSubsets_noPerfectPow_of_prime`, and
  `infinite_qthPowerAlmostAllSubsets_of_prime`.
- Section 2.1.1, Corollary 2.3 (lines 185–187):
  `containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le`,
  `forall_prime_containsQthPowerMod_iff_exists_isPerfectPow_of_card_le`,
  `containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le_prime`, and
  `forall_prime_containsQthPowerMod_iff_exists_isPerfectPow_of_card_le_prime`.

## Formalization Notes

- Section 2.1.1, Proposition 2.2(2) (line 178): the printed condition introduces a weight tuple
  `(c_j)_{j=1}^ℓ ∈ ℤ^ℓ` but omits the exponents `c_j` in `∏_{j ∈ A} b_j = g^q ∏_{j ∈ B} b_j` and
  states `g ∈ ℤ \ {0}` rather than `g ∈ ℚˣ`. Here `erratum_prop2_2_two_four` shows that `B = {2, 4}`
  for `q = 3` satisfies the unweighted `c ≡ 1` relation (`2 · 4 = 2^3 · 1`) while failing to
  contain a cube modulo almost every prime, and `erratum_prop2_2_integer_ratio` (together with
  `erratum_prop2_2_weighted_integer_ratio`) shows that `B = {686, 6655, 21970, 98260}` for `q = 3`
  contains no perfect cube and contains a cube modulo almost every prime while admitting no integer
  ratio `g ∈ ℤ \ {0}` even when weights `c_j` are included. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_13167

/-! ### 1. Hyperplane-covering obstruction for `k ≤ q` -/

private theorem natCard_ker_dot_eq_pow_pred {q r : ℕ} [Fact q.Prime] {ν : Fin r → ZMod q}
    (hν : ν ≠ 0) (W : Submodule (ZMod q) (Fin r → ZMod q))
    (hW : ∀ x : Fin r → ZMod q, x ∈ W ↔ ∑ i : Fin r, ν i * x i = 0) :
    Nat.card W = q ^ (r - 1) := by
  classical
  let φ : (Fin r → ZMod q) →ₗ[ZMod q] ZMod q :=
    { toFun := fun x ↦ ∑ i : Fin r, ν i * x i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hker : W = LinearMap.ker φ := by
    ext x
    rw [hW, LinearMap.mem_ker]
    rfl
  have hsurj : Function.Surjective φ := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, ν i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hν (funext hall)
    intro c
    let v : Fin r → ZMod q := Pi.single i₀ (c * (ν i₀)⁻¹)
    refine ⟨v, ?_⟩
    change (∑ i : Fin r, ν i * v i) = c
    simp [v, Pi.single_apply, mul_assoc, mul_comm (ν i₀) _, inv_mul_cancel₀ hi₀]
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Module.finrank_self, mul_one] at hrank
  have hfin_ker : Module.finrank (ZMod q) W = r - 1 := by
    rw [hker]
    omega
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q), ZMod.card, hfin_ker]

/-- For an odd prime `q` and a finite subset `B` of `ℤ` with `B.card ≤ q`, `B` contains a `q`-th
power modulo almost every prime if and only if `B` contains a perfect `q`-th power. -/
theorem containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hcard : B.card ≤ q) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔ ∃ b ∈ B, IsPerfectPow q b := by
  classical
  refine ⟨fun hmod ↦ ?_, containsQthPowerModAlmostAllPrimes_of_exists_isPerfectPow⟩
  by_contra hno
  push Not at hno
  have : Fact q.Prime := ⟨hq⟩
  have hcov :=
    isHyperplaneCovering_iff.mp
      ((containsQthPowerModAlmostAllPrimes_iff_isHyperplaneCovering hq_odd hno).mp hmod)
  rcases hcov with ⟨hlin, hhyp⟩
  set r := (radQPrimeFactors q B).card
  have hB_ne : B.Nonempty := by
    obtain ⟨b, _⟩ := isLinearCovering_iff.mp hlin (0 : Fin r → ZMod q)
    exact ⟨b.1, b.2⟩
  have hr_pos : 0 < r := by
    obtain ⟨b₀, hb₀⟩ := hB_ne
    have hrad_ne1 : radQ q b₀.natAbs ≠ 1 :=
      mt (radQ_natAbs_eq_one_iff_isPerfectPow hq_odd).mp (hno b₀ hb₀)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hrad_ne1
    exact Finset.card_pos.mpr ⟨p, mem_radQPrimeFactors_iff.mpr ⟨b₀, hb₀,
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd, radQ_ne_zero q b₀.natAbs⟩⟩⟩
  have hsub_card : ∀ b : B, Nat.card (associatedHyperplanes q B b) = q ^ (r - 1) := fun b ↦ by
    rcases hhyp b with ⟨ν, hν0, hν_iff⟩
    exact natCard_ker_dot_eq_pow_pred hν0 (associatedHyperplanes q B b) hν_iff
  let compl0 : B → Finset (Fin r → ZMod q) := fun b ↦
    (associatedHyperplanes q B b : Set (Fin r → ZMod q)).toFinset \ {0}
  have hUnion_eq : (⋃ b : B, (associatedHyperplanes q B b : Set (Fin r → ZMod q))) =
      insert 0 (↑(Finset.univ.biUnion compl0) : Set (Fin r → ZMod q)) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_insert_iff, Finset.mem_biUnion,
      Finset.mem_univ, Finset.mem_sdiff, Set.mem_toFinset, Finset.mem_singleton, true_and, compl0]
    constructor
    · rintro ⟨b, hb⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨b, hb, hx0⟩
    · rintro (rfl | ⟨b, hb, _⟩)
      · obtain ⟨b₀, hb₀⟩ := hB_ne
        exact ⟨⟨b₀, hb₀⟩, Submodule.zero_mem _⟩
      · exact ⟨b, hb⟩
  have hcard_compl0 : ∀ b : B, (compl0 b).card = q ^ (r - 1) - 1 := fun b ↦ by
    have h0mem : (0 : Fin r → ZMod q) ∈
        (associatedHyperplanes q B b : Set (Fin r → ZMod q)).toFinset :=
      Set.mem_toFinset.mpr (Submodule.zero_mem _)
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0mem),
      Finset.card_singleton, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (hsub_card b)
  have hbiUnion_le : (Finset.univ.biUnion compl0).card ≤ B.card * (q ^ (r - 1) - 1) := by
    calc (Finset.univ.biUnion compl0).card
        ≤ ∑ b : B, (compl0 b).card := Finset.card_biUnion_le
      _ = ∑ _b : B, (q ^ (r - 1) - 1) := Finset.sum_congr rfl fun b _ ↦ hcard_compl0 b
      _ = B.card * (q ^ (r - 1) - 1) := by simp
  have hncard_le : (⋃ b : B, (associatedHyperplanes q B b : Set (Fin r → ZMod q))).ncard ≤
      1 + B.card * (q ^ (r - 1) - 1) := by
    rw [hUnion_eq]
    exact (Set.ncard_insert_le _ _).trans (by
      rw [Set.ncard_coe_finset, add_comm]
      exact Nat.add_le_add_left hbiUnion_le 1)
  have h1lt : 1 + B.card * (q ^ (r - 1) - 1) < q ^ r := by
    have hmul_le : B.card * (q ^ (r - 1) - 1) ≤ q * (q ^ (r - 1) - 1) :=
      Nat.mul_le_mul_right _ hcard
    have hr_eq : q ^ r = q * q ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hsub_mul : q * (q ^ (r - 1) - 1) = q ^ r - q := by
      rw [Nat.mul_sub_left_distrib, mul_one, hr_eq]
    have hqr_ge : q ≤ q ^ r := by
      conv_lhs => rw [← pow_one q]
      exact Nat.pow_le_pow_right hq.pos hr_pos
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have hlin' := hlin
  rw [isLinearCovering_def] at hlin'
  have hUniv : (⋃ b : B, (associatedHyperplanes q B b : Set (Fin r → ZMod q))).ncard = q ^ r := by
    rw [hlin', Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_fin]
  omega

/-- For an odd prime `q` and a finite subset `B` of `ℤ` with `B.card ≤ q`, `B` contains a `q`-th
power modulo every prime if and only if `B` contains a perfect `q`-th power. -/
theorem forall_prime_containsQthPowerMod_iff_exists_isPerfectPow_of_card_le {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hcard : B.card ≤ q) :
    (∀ p : ℕ, p.Prime → ContainsQthPowerMod q p (B : Set ℤ)) ↔ ∃ b ∈ B, IsPerfectPow q b := by
  rw [← containsQthPowerModAlmostAllPrimes_iff_forall_prime hq B]
  exact containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le hq hq_odd hcard

/-- For any prime `q` and any finite subset `B` of `ℤ` with `B.card ≤ q`, `B` contains a `q`-th
power modulo almost every prime if and only if `B` contains a perfect `q`-th power. -/
theorem containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le_prime {q : ℕ}
    (hq : q.Prime) {B : Finset ℤ} (hcard : B.card ≤ q) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔ ∃ b ∈ B, IsPerfectPow q b := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · refine ⟨fun hmod ↦ ?_, containsQthPowerModAlmostAllPrimes_of_exists_isPerfectPow⟩
    by_contra hno
    push Not at hno
    have hne0 : ∀ b ∈ B, b ≠ 0 := fun b hb ↦
      ne_zero_of_not_isPerfectPow (by norm_num) (hno b hb)
    obtain ⟨S, hSB, ⟨m, hm⟩, hsq⟩ := (containsQthPowerModAlmostAllPrimes_two_iff hne0).mp hmod
    have hScard_le : S.card ≤ 2 := (Finset.card_le_card hSB).trans hcard
    have hScard1 : S.card = 1 := by omega
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hScard1
    rw [Finset.prod_singleton] at hsq
    exact hno b (hSB (Finset.mem_singleton_self b)) (isPerfectPow_two_iff_isSquare.mpr hsq)
  · exact containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le hq hq_odd hcard

/-- For any prime `q` and any finite subset `B` of `ℤ` with `B.card ≤ q`, `B` contains a `q`-th
power modulo every prime if and only if `B` contains a perfect `q`-th power. -/
theorem forall_prime_containsQthPowerMod_iff_exists_isPerfectPow_of_card_le_prime {q : ℕ}
    (hq : q.Prime) {B : Finset ℤ} (hcard : B.card ≤ q) :
    (∀ p : ℕ, p.Prime → ContainsQthPowerMod q p (B : Set ℤ)) ↔ ∃ b ∈ B, IsPerfectPow q b := by
  rw [← containsQthPowerModAlmostAllPrimes_iff_forall_prime hq B]
  exact containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le_prime hq hcard

/-- For any prime `q` and any `k ≤ q`, a `k`-element subset of `ℤ` belongs to
`qthPowerAlmostAllSubsets q k` if and only if it contains at least one perfect `q`-th power. -/
theorem qthPowerAlmostAllSubsets_eq_of_le {q : ℕ} (hq : q.Prime) {k : ℕ} (hk : k ≤ q) :
    qthPowerAlmostAllSubsets q k = {B : Finset ℤ | B.card = k ∧ ∃ b ∈ B, IsPerfectPow q b} := by
  ext B
  simp only [mem_qthPowerAlmostAllSubsets_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hBk ↦ ?_
  exact containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le_prime hq (hBk ▸ hk)

/-- For any prime `q` and `k ≤ q`, `qthPowerAlmostAllSubsets q k` has additive subset density
zero directly from the perfect-power characterization. -/
theorem hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero_of_le {q : ℕ} (hq : q.Prime)
    {k : ℕ} (hk : k ≤ q) :
    HasAdditiveSubsetDensity k (qthPowerAlmostAllSubsets q k) 0 := by
  rw [qthPowerAlmostAllSubsets_eq_of_le hq hk]
  exact hasAdditiveSubsetDensity_exists_isPerfectPow_zero hq k

/-- For any prime `q` and `k ≤ q`, `qthPowerAlmostAllSubsets q k` has multiplicative subset
density zero directly from the perfect-power characterization. -/
theorem hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero_of_le {q : ℕ} (hq : q.Prime)
    {k : ℕ} (hk : k ≤ q) :
    HasMultiplicativeSubsetDensity k (qthPowerAlmostAllSubsets q k) 0 := by
  rw [qthPowerAlmostAllSubsets_eq_of_le hq hk]
  exact hasMultiplicativeSubsetDensity_exists_isPerfectPow_zero hq k

/-! ### 2. Explicit `(q + 1)`-element non-power modular `q`-th power sets and infinitude -/

/-- The `(q + 1)`-element integer set `{p₁} ∪ {p₁^j * p₂ : 0 ≤ j < q}` built from two primes
`p₁` and `p₂`. -/
def remarkExampleSet (q p₁ p₂ : ℕ) : Finset ℤ :=
  insert (p₁ : ℤ) ((Finset.range q).image fun j ↦ (p₁ : ℤ) ^ j * (p₂ : ℤ))

theorem remarkExampleSet_def (q p₁ p₂ : ℕ) :
    remarkExampleSet q p₁ p₂ =
      insert (p₁ : ℤ) ((Finset.range q).image fun j ↦ (p₁ : ℤ) ^ j * (p₂ : ℤ)) := by rfl

@[simp, grind =] theorem mem_remarkExampleSet_iff {q p₁ p₂ : ℕ} {b : ℤ} :
    b ∈ remarkExampleSet q p₁ p₂ ↔
      b = (p₁ : ℤ) ∨ ∃ j < q, (p₁ : ℤ) ^ j * (p₂ : ℤ) = b := by
  rw [remarkExampleSet_def, Finset.mem_insert, Finset.mem_image]
  simp only [Finset.mem_range]

private theorem p1_notMem_remarkImage {q p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) :
    (p₁ : ℤ) ∉ (Finset.range q).image fun j ↦ (p₁ : ℤ) ^ j * (p₂ : ℤ) := by
  rw [Finset.mem_image]
  rintro ⟨j, _, hj⟩
  have hdvd : p₂ ∣ p₁ := Int.ofNat_dvd.mp ⟨(p₁ : ℤ) ^ j, by linarith⟩
  exact hne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hdvd).symm

/-- For distinct primes `p₁ ≠ p₂`, `remarkExampleSet q p₁ p₂` has cardinality `q + 1`. -/
theorem card_remarkExampleSet {q p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    (remarkExampleSet q p₁ p₂).card = q + 1 := by
  rw [remarkExampleSet_def, Finset.card_insert_of_notMem (p1_notMem_remarkImage hp₁ hp₂ hne),
    Finset.card_image_of_injective, Finset.card_range]
  intro j₁ j₂ hj
  dsimp only at hj
  have hj_nat : p₁ ^ j₁ * p₂ = p₁ ^ j₂ * p₂ := by exact_mod_cast hj
  exact Nat.pow_right_injective hp₁.two_le (Nat.mul_right_cancel hp₂.pos hj_nat)

/-- For any prime `q` and distinct primes `p₁ ≠ p₂`, no element of `remarkExampleSet q p₁ p₂` is a
perfect `q`-th power. -/
theorem forall_not_isPerfectPow_remarkExampleSet {q p₁ p₂ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    ∀ b ∈ remarkExampleSet q p₁ p₂, ¬ IsPerfectPow q b := by
  intro b hb hpow
  rw [isPerfectPow_iff] at hpow
  rcases hpow with ⟨z, rfl⟩
  rw [mem_remarkExampleSet_iff] at hb
  rcases hb with hb | ⟨j, _, hj⟩
  · have hnat : z.natAbs ^ q = p₁ := by
      have h1 := congrArg Int.natAbs hb
      simpa [Int.natAbs_pow] using h1
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p₁) hnat
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp₁.factorization_self] at hfac
    exact hq.ne_one (Nat.dvd_one.mp ⟨_, hfac.symm⟩)
  · have hnat : z.natAbs ^ q = p₁ ^ j * p₂ := by
      have h1 := congrArg Int.natAbs hj.symm
      simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p₂) hnat
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) hp₂.ne_zero, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd
        (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h).symm),
      mul_zero, zero_add, hp₂.factorization_self] at hfac
    exact hq.ne_one (Nat.dvd_one.mp ⟨_, hfac.symm⟩)

private theorem radQPrimeFactors_remarkExampleSet {q p₁ p₂ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) :
    radQPrimeFactors q (remarkExampleSet q p₁ p₂) = {p₁, p₂} := by
  ext p
  rw [mem_radQPrimeFactors_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨b, hb, hp_rad⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hp_rad
    have hp_div : p ∣ b.natAbs := (Nat.mem_primeFactors.mp hp_rad).2.1.trans (radQ_dvd q b.natAbs)
    rw [mem_remarkExampleSet_iff] at hb
    rcases hb with rfl | ⟨j, _, rfl⟩
    · simp only [Int.natAbs_natCast] at hp_div
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp_prime hp₁).mp hp_div)
    · simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hp_div
      rcases hp_prime.dvd_mul.mp hp_div with hpj | hp2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp_prime hp₁).mp (hp_prime.dvd_of_dvd_pow hpj))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp_prime hp₂).mp hp2)
  · rintro (rfl | rfl)
    · refine ⟨(p : ℤ), mem_remarkExampleSet_iff.mpr (Or.inl rfl), ?_⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, Int.natAbs_natCast,
        factorization_radQ, hp₁.factorization_self, Nat.mod_eq_of_lt hq.one_lt]
      exact one_ne_zero
    · refine ⟨(p : ℤ), mem_remarkExampleSet_iff.mpr (Or.inr ⟨0, hq.pos, by simp⟩), ?_⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, Int.natAbs_natCast,
        factorization_radQ, hp₂.factorization_self, Nat.mod_eq_of_lt hq.one_lt]
      exact one_ne_zero

/-- For an odd prime `q` and distinct primes `p₁ ≠ p₂`, `remarkExampleSet q p₁ p₂` contains a
`q`-th power modulo almost every prime via its associated `𝔽_q^2` hyperplane covering. -/
theorem containsQthPowerModAlmostAllPrimes_remarkExampleSet {q p₁ p₂ : ℕ} (hq : q.Prime)
    (hq_odd : Odd q) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    ContainsQthPowerModAlmostAllPrimes q (remarkExampleSet q p₁ p₂ : Set ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hnoPow := forall_not_isPerfectPow_remarkExampleSet hq hp₁ hp₂ hne
  rw [containsQthPowerModAlmostAllPrimes_iff_isHyperplaneCovering hq_odd hnoPow,
    isHyperplaneCovering_associatedHyperplanes_iff_isLinearCovering hq_odd hnoPow,
    isLinearCovering_iff]
  have hrad_set := radQPrimeFactors_remarkExampleSet hq hp₁ hp₂
  have hp1_mem : p₁ ∈ (radQPrimeFactors q (remarkExampleSet q p₁ p₂) : Set ℕ) := by
    rw [hrad_set]; exact Finset.mem_insert_self _ _
  have hp2_mem : p₂ ∈ (radQPrimeFactors q (remarkExampleSet q p₁ p₂) : Set ℕ) := by
    rw [hrad_set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [← Finset.range_orderEmbOfFin (radQPrimeFactors q (remarkExampleSet q p₁ p₂)) rfl]
    at hp1_mem hp2_mem
  rcases hp1_mem with ⟨i₁, hi₁⟩
  rcases hp2_mem with ⟨i₂, hi₂⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (hi₁.symm.trans (h ▸ hi₂))
  intro x
  by_cases hx1 : x i₁ = 0
  · refine ⟨⟨(p₁ : ℤ), mem_remarkExampleSet_iff.mpr (Or.inl rfl)⟩, ?_⟩
    rw [mem_associatedHyperplanes_iff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = i₁
    · subst hi; rw [hx1, mul_zero]
    · have hp_ne : (radQPrimeFactors q (remarkExampleSet q p₁ p₂)).orderEmbOfFin rfl i ≠ p₁ :=
        fun heq ↦ hi
          ((radQPrimeFactors q (remarkExampleSet q p₁ p₂)).orderEmbOfFin rfl |>.injective
            (heq.trans hi₁.symm))
      have hfac0 : hyperplaneExp q (remarkExampleSet q p₁ p₂) i (p₁ : ℤ) = 0 := by
        rw [hyperplaneExp_eq_factorization_mod, Int.natAbs_natCast,
          Nat.factorization_eq_zero_of_not_dvd fun h ↦
            hp_ne ((Nat.prime_dvd_prime_iff_eq
              (prime_of_mem_radQPrimeFactors (Finset.orderEmbOfFin_mem _ _ _)) hp₁).mp h),
          Nat.zero_mod]
      rw [hfac0, Nat.cast_zero, zero_mul]
  · let j_zmod : ZMod q := -(x i₂ * (x i₁)⁻¹)
    let j : ℕ := j_zmod.val
    have hj_mem : (p₁ : ℤ) ^ j * (p₂ : ℤ) ∈ remarkExampleSet q p₁ p₂ :=
      mem_remarkExampleSet_iff.mpr (Or.inr ⟨j, ZMod.val_lt j_zmod, rfl⟩)
    refine ⟨⟨(p₁ : ℤ) ^ j * (p₂ : ℤ), hj_mem⟩, ?_⟩
    rw [mem_associatedHyperplanes_iff]
    have hcoeff : ∀ i : Fin (radQPrimeFactors q (remarkExampleSet q p₁ p₂)).card,
        (hyperplaneExp q (remarkExampleSet q p₁ p₂) i ((p₁ : ℤ) ^ j * (p₂ : ℤ)) : ZMod q) =
          if i = i₁ then (j : ZMod q) else if i = i₂ then 1 else 0 := fun i ↦ by
      rw [hyperplaneExp_eq_factorization_mod, ZMod.natCast_mod]
      have hnat : ((p₁ : ℤ) ^ j * (p₂ : ℤ)).natAbs = p₁ ^ j * p₂ := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
      rw [hnat, Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) hp₂.ne_zero, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      split_ifs with h1 h2
      · subst h1
        rw [hi₁, hp₁.factorization_self, mul_one,
          Nat.factorization_eq_zero_of_not_dvd
            (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)),
          add_zero]
      · subst h2
        rw [hi₂,
          Nat.factorization_eq_zero_of_not_dvd
            (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h).symm),
          mul_zero, zero_add, hp₂.factorization_self, Nat.cast_one]
      · have hp_mem := prime_of_mem_radQPrimeFactors (Finset.orderEmbOfFin_mem
          (radQPrimeFactors q (remarkExampleSet q p₁ p₂)) rfl i)
        have hp_ne1 : (radQPrimeFactors q (remarkExampleSet q p₁ p₂)).orderEmbOfFin rfl i ≠ p₁ :=
          fun heq ↦ h1
            ((radQPrimeFactors q (remarkExampleSet q p₁ p₂)).orderEmbOfFin rfl |>.injective
              (heq.trans hi₁.symm))
        have hp_ne2 : (radQPrimeFactors q (remarkExampleSet q p₁ p₂)).orderEmbOfFin rfl i ≠ p₂ :=
          fun heq ↦ h2
            ((radQPrimeFactors q (remarkExampleSet q p₁ p₂)).orderEmbOfFin rfl |>.injective
              (heq.trans hi₂.symm))
        rw [Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hp_ne1 ((Nat.prime_dvd_prime_iff_eq hp_mem hp₁).mp h)),
          Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_mem hp₂).mp h)),
          mul_zero, add_zero, Nat.cast_zero]
    have hsum : (∑ i : Fin (radQPrimeFactors q (remarkExampleSet q p₁ p₂)).card,
        (hyperplaneExp q (remarkExampleSet q p₁ p₂) i
          ((p₁ : ℤ) ^ j * (p₂ : ℤ)) : ZMod q) * x i) =
        (j : ZMod q) * x i₁ + x i₂ := by
      calc (∑ i, (hyperplaneExp q (remarkExampleSet q p₁ p₂) i
            ((p₁ : ℤ) ^ j * (p₂ : ℤ)) : ZMod q) * x i)
          = ∑ i, ((if i = i₁ then (j : ZMod q) else if i = i₂ then 1 else 0) * x i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]
        _ = ∑ i, ((if i = i₁ then (j : ZMod q) * x i₁ else 0) +
              (if i = i₂ then x i₂ else 0)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs with h1 h2 h3
              · subst h1; exact absurd h2 hi_ne
              · subst h1; simp
              · subst h3; simp
              · simp
        _ = (j : ZMod q) * x i₁ + x i₂ := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
              simp
    rw [hsum]
    have hj_z : (j : ZMod q) = -(x i₂ * (x i₁)⁻¹) := ZMod.natCast_zmod_val j_zmod
    rw [hj_z, neg_mul, mul_assoc, inv_mul_cancel₀ hx1, mul_one, neg_add_cancel]

/-- For any prime `q` (including `q = 2`) and distinct primes `p₁ ≠ p₂`,
`remarkExampleSet q p₁ p₂` contains a `q`-th power modulo almost every prime. -/
theorem containsQthPowerModAlmostAllPrimes_remarkExampleSet_of_prime {q p₁ p₂ : ℕ} (hq : q.Prime)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    ContainsQthPowerModAlmostAllPrimes q (remarkExampleSet q p₁ p₂ : Set ℤ) := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · have hnoPow := forall_not_isPerfectPow_remarkExampleSet Nat.prime_two hp₁ hp₂ hne
    have hne0 : ∀ b ∈ remarkExampleSet 2 p₁ p₂, b ≠ 0 := fun b hb ↦
      ne_zero_of_not_isPerfectPow (by norm_num) (hnoPow b hb)
    rw [containsQthPowerModAlmostAllPrimes_two_iff hne0]
    refine ⟨remarkExampleSet 2 p₁ p₂, Finset.Subset.refl _, ?_, ?_⟩
    · rw [card_remarkExampleSet hp₁ hp₂ hne]
      exact ⟨1, rfl⟩
    · have hinj : Function.Injective (fun j : ℕ ↦ (p₁ : ℤ) ^ j * (p₂ : ℤ)) := fun j₁ j₂ hj ↦ by
        dsimp only at hj
        have hj_nat : p₁ ^ j₁ * p₂ = p₁ ^ j₂ * p₂ := by exact_mod_cast hj
        exact Nat.pow_right_injective hp₁.two_le (Nat.mul_right_cancel hp₂.pos hj_nat)
      rw [remarkExampleSet_def, Finset.prod_insert (p1_notMem_remarkImage hp₁ hp₂ hne),
        Finset.prod_image (fun a _ b _ h ↦ hinj h), Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_zero]
      exact ⟨(p₁ : ℤ) * (p₂ : ℤ), by ring⟩
  · exact containsQthPowerModAlmostAllPrimes_remarkExampleSet hq hq_odd hp₁ hp₂ hne

private theorem infinite_qthPowerAlmostAllSubsets_noPerfectPow_of_remark {q k : ℕ} (hq : q.Prime)
    (hk : q + 1 ≤ k)
    (hrem : ∀ {p₁ p₂ : ℕ}, p₁.Prime → p₂.Prime → p₁ ≠ p₂ →
      ContainsQthPowerModAlmostAllPrimes q (remarkExampleSet q p₁ p₂ : Set ℤ)) :
    Set.Infinite
      {B : Finset ℤ | B ∈ qthPowerAlmostAllSubsets q k ∧ ∀ b ∈ B, ¬ IsPerfectPow q b} := by
  classical
  intro hfin
  rcases hfin.bddAbove with ⟨M, hM⟩
  let maxM : ℕ := M.sup fun z : ℤ ↦ z.natAbs
  obtain ⟨p₁, hp₁_gt, hp₁_prime⟩ := Nat.exists_infinite_primes (maxM + 2)
  obtain ⟨p₂, hp₂_gt, hp₂_prime⟩ := Nat.exists_infinite_primes (p₁ + 1)
  have hne : p₁ ≠ p₂ := by omega
  let B₀ : Finset ℤ := remarkExampleSet q p₁ p₂
  have hB₀_card : B₀.card = q + 1 := card_remarkExampleSet hp₁_prime hp₂_prime hne
  have hB₀_noPow : ∀ b ∈ B₀, ¬ IsPerfectPow q b :=
    forall_not_isPerfectPow_remarkExampleSet hq hp₁_prime hp₂_prime hne
  have hB₀_mod : ContainsQthPowerModAlmostAllPrimes q (B₀ : Set ℤ) :=
    hrem hp₁_prime hp₂_prime hne
  let baseBound : ℕ := p₁ ^ q * p₂ + 1
  have hextra : ∀ m : ℕ, ∃ E : Finset ℤ,
      E.card = m ∧ Disjoint B₀ E ∧ ∀ b ∈ E, ¬ IsPerfectPow q b := by
    intro m
    induction m with
    | zero => exact ⟨∅, rfl, Finset.disjoint_empty_right _, fun _ h ↦ by simp at h⟩
    | succ m ih =>
      rcases ih with ⟨E, hEcard, hEdisj, hEnoPow⟩
      let bound : ℕ := max baseBound (E.sup fun z : ℤ ↦ z.natAbs) + 1
      obtain ⟨r, hr_gt, hr_prime⟩ := Nat.exists_infinite_primes bound
      have hr_not_B₀ : (r : ℤ) ∉ B₀ := by
        intro hrB
        rw [mem_remarkExampleSet_iff] at hrB
        rcases hrB with h1 | ⟨j, hj_lt, h2⟩
        · have hr_eq : r = p₁ := by exact_mod_cast h1
          have hle1 : p₁ ≤ p₁ ^ q := Nat.le_self_pow hq.ne_zero p₁
          have hle2 : p₁ ^ q * 1 ≤ p₁ ^ q * p₂ := Nat.mul_le_mul_left _ hp₂_prime.pos
          dsimp only [baseBound, bound] at hr_gt
          omega
        · have hnat : r = p₁ ^ j * p₂ := by exact_mod_cast h2.symm
          have hle : p₁ ^ j * p₂ ≤ p₁ ^ q * p₂ :=
            Nat.mul_le_mul_right p₂ (Nat.pow_le_pow_right hp₁_prime.pos hj_lt.le)
          dsimp only [baseBound, bound] at hr_gt
          omega
      have hr_not_E : (r : ℤ) ∉ E := fun hrE ↦ by
        have hle := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hrE
        simp only [Int.natAbs_natCast] at hle
        dsimp only [bound] at hr_gt
        omega
      have hr_noPow : ¬ IsPerfectPow q (r : ℤ) := by
        rw [isPerfectPow_iff]
        rintro ⟨z, hz⟩
        have hnat : z.natAbs ^ q = r := by
          have := congrArg Int.natAbs hz
          simpa [Int.natAbs_pow] using this
        have hfac := congrArg (fun n : ℕ ↦ n.factorization r) hnat
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hr_prime.factorization_self] at hfac
        exact hq.ne_one (Nat.dvd_one.mp ⟨_, hfac.symm⟩)
      refine ⟨insert (r : ℤ) E, (Finset.card_insert_of_notMem hr_not_E).trans (by omega),
        Finset.disjoint_insert_right.mpr ⟨hr_not_B₀, hEdisj⟩, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbE
      · exact hr_noPow
      · exact hEnoPow b hbE
  obtain ⟨E, hEcard, hEdisj, hEnoPow⟩ := hextra (k - (q + 1))
  have hmem : B₀ ∪ E ∈
      {B : Finset ℤ | B ∈ qthPowerAlmostAllSubsets q k ∧ ∀ b ∈ B, ¬ IsPerfectPow q b} := by
    refine ⟨mem_qthPowerAlmostAllSubsets_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hEdisj, hB₀_card, hEcard]
      omega
    · exact hB₀_mod.mono (by simp)
    · intro b hb
      rcases Finset.mem_union.mp hb with hb0 | hbE
      · exact hB₀_noPow b hb0
      · exact hEnoPow b hbE
  have hp1_mem : (p₁ : ℤ) ∈ B₀ ∪ E :=
    Finset.mem_union_left E (mem_remarkExampleSet_iff.mpr (Or.inl rfl))
  have hp1_le := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) (hM hmem hp1_mem)
  simp only [Int.natAbs_natCast] at hp1_le
  omega

/-- For an odd prime `q` and every `k ≥ q + 1`, there exist infinitely many `k`-element subsets of
`ℤ` containing no perfect `q`-th power yet containing a `q`-th power modulo almost every prime. -/
theorem infinite_qthPowerAlmostAllSubsets_noPerfectPow {q k : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hk : q + 1 ≤ k) :
    Set.Infinite
      {B : Finset ℤ | B ∈ qthPowerAlmostAllSubsets q k ∧ ∀ b ∈ B, ¬ IsPerfectPow q b} :=
  infinite_qthPowerAlmostAllSubsets_noPerfectPow_of_remark hq hk
    (containsQthPowerModAlmostAllPrimes_remarkExampleSet hq hq_odd)

/-- For every `k ≥ 3`, there exist infinitely many `k`-element subsets of `ℤ` containing no
perfect square yet containing a square modulo almost every prime. -/
theorem infinite_qthPowerAlmostAllSubsets_two_noPerfectPow {k : ℕ} (hk : 3 ≤ k) :
    Set.Infinite
      {B : Finset ℤ | B ∈ qthPowerAlmostAllSubsets 2 k ∧ ∀ b ∈ B, ¬ IsPerfectPow 2 b} :=
  infinite_qthPowerAlmostAllSubsets_noPerfectPow_of_remark Nat.prime_two hk
    (containsQthPowerModAlmostAllPrimes_remarkExampleSet_of_prime Nat.prime_two)

/-- For any prime `q` and every `k ≥ q + 1`, there exist infinitely many `k`-element subsets of
`ℤ` containing no perfect `q`-th power yet containing a `q`-th power modulo almost every prime. -/
theorem infinite_qthPowerAlmostAllSubsets_noPerfectPow_of_prime {q k : ℕ} (hq : q.Prime)
    (hk : q + 1 ≤ k) :
    Set.Infinite
      {B : Finset ℤ | B ∈ qthPowerAlmostAllSubsets q k ∧ ∀ b ∈ B, ¬ IsPerfectPow q b} := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · exact infinite_qthPowerAlmostAllSubsets_two_noPerfectPow hk
  · exact infinite_qthPowerAlmostAllSubsets_noPerfectPow hq hq_odd hk

/-- For any prime `q` and every `k ≥ q + 1`, the family `qthPowerAlmostAllSubsets q k` is
infinite. -/
theorem infinite_qthPowerAlmostAllSubsets_of_prime {q k : ℕ} (hq : q.Prime) (hk : q + 1 ≤ k) :
    Set.Infinite (qthPowerAlmostAllSubsets q k) :=
  (infinite_qthPowerAlmostAllSubsets_noPerfectPow_of_prime hq hk).mono fun _ h ↦
    (Set.mem_ofPred_eq.mp h).1

/-- Concrete threshold witness for `q = 2, k = 3`: `{2, 3, 6}` has cardinality `3`, contains no
perfect square, and contains a square modulo almost every prime. -/
theorem mem_qthPowerAlmostAllSubsets_two_three_six :
    ({2, 3, 6} : Finset ℤ) ∈ qthPowerAlmostAllSubsets 2 3 ∧
      ∀ b ∈ ({2, 3, 6} : Finset ℤ), ¬ IsPerfectPow 2 b := by
  have hEq : remarkExampleSet 2 2 3 = {2, 3, 6} := by
    ext x
    simp only [mem_remarkExampleSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inl rfl
      · interval_cases j <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, by omega, by norm_num⟩
      · exact Or.inr ⟨1, by omega, by norm_num⟩
  rw [← hEq]
  exact ⟨mem_qthPowerAlmostAllSubsets_iff.mpr
      ⟨card_remarkExampleSet Nat.prime_two Nat.prime_three (by omega),
        containsQthPowerModAlmostAllPrimes_remarkExampleSet_of_prime
          Nat.prime_two Nat.prime_two Nat.prime_three (by omega)⟩,
    forall_not_isPerfectPow_remarkExampleSet
      Nat.prime_two Nat.prime_two Nat.prime_three (by omega)⟩

/-- Concrete threshold witness for `q = 3, k = 4`: `{2, 3, 6, 12}` has cardinality `4`, contains
no perfect cube, and contains a cube modulo almost every prime. -/
theorem mem_qthPowerAlmostAllSubsets_two_three_six_twelve :
    ({2, 3, 6, 12} : Finset ℤ) ∈ qthPowerAlmostAllSubsets 3 4 ∧
      ∀ b ∈ ({2, 3, 6, 12} : Finset ℤ), ¬ IsPerfectPow 3 b := by
  have hEq : remarkExampleSet 3 2 3 = {2, 3, 6, 12} := by
    ext x
    simp only [mem_remarkExampleSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inl rfl
      · interval_cases j <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, by omega, by norm_num⟩
      · exact Or.inr ⟨1, by omega, by norm_num⟩
      · exact Or.inr ⟨2, by omega, by norm_num⟩
  rw [← hEq]
  exact ⟨mem_qthPowerAlmostAllSubsets_iff.mpr
      ⟨card_remarkExampleSet Nat.prime_two Nat.prime_three (by omega),
        containsQthPowerModAlmostAllPrimes_remarkExampleSet
          Nat.prime_three ⟨1, rfl⟩ Nat.prime_two Nat.prime_three (by omega)⟩,
    forall_not_isPerfectPow_remarkExampleSet
      Nat.prime_three Nat.prime_two Nat.prime_three (by omega)⟩

/-! ### 3. Counterexamples to unweighted and integer-ratio readings -/

/-- For `q = 3`, the set `{2, 4}` contains no perfect cube and satisfies the unweighted product
relation `2 · 4 = 2^3 · 1` on disjoint subsets `{2, 4}` and `∅` of incongruent cardinalities
modulo `3`, yet fails to contain a cube modulo almost every prime. -/
theorem erratum_prop2_2_two_four :
    (∀ b ∈ ({2, 4} : Finset ℤ), ¬ IsPerfectPow 3 b) ∧
      (∃ A₁ ⊆ ({2, 4} : Finset ℤ), ∃ A₂ ⊆ ({2, 4} : Finset ℤ),
        Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD 3]) ∧
        ∃ g : ℤ, g ≠ 0 ∧ (∏ a ∈ A₁, a) = g ^ 3 * (∏ b ∈ A₂, b)) ∧
      ¬ ContainsQthPowerModAlmostAllPrimes 3 (({2, 4} : Finset ℤ) : Set ℤ) := by
  have hnoPow : ∀ b ∈ ({2, 4} : Finset ℤ), ¬ IsPerfectPow 3 b := by
    intro b hb hpow
    rw [isPerfectPow_iff] at hpow
    rcases hpow with ⟨z, hz⟩
    have hfac2 : b.natAbs.factorization 2 % 3 = 0 := by
      rw [← hz, Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.mul_mod_right]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · simp [Nat.Prime.factorization_self Nat.prime_two] at hfac2
    · have h4 : (4 : ℤ).natAbs = 2 ^ 2 := by norm_num
      rw [h4, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two] at hfac2
      norm_num at hfac2
  refine ⟨hnoPow, ⟨{2, 4}, Finset.Subset.refl _, ∅, Finset.empty_subset _,
    Finset.disjoint_empty_right _, ?_, 2, by norm_num, ?_⟩, ?_⟩
  · rw [Finset.card_pair (by norm_num), Finset.card_empty, Nat.ModEq]
    norm_num
  · rw [Finset.prod_pair (by norm_num), Finset.prod_empty]
    norm_num
  · have hcard : ({2, 4} : Finset ℤ).card ≤ 3 := by
      rw [Finset.card_pair (by norm_num)]
      omega
    rw [containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le
      Nat.prime_three ⟨1, rfl⟩ hcard]
    rintro ⟨b, hb, hpow⟩
    exact hnoPow b hb hpow

private theorem factorization_686 :
    (686 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 7 3 := by
  have h686 : (686 : ℕ) = 2 * 7 ^ 3 := by norm_num
  rw [h686, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 7)]

private theorem factorization_6655 :
    (6655 : ℕ).factorization = Finsupp.single 5 1 + Finsupp.single 11 3 := by
  have h6655 : (6655 : ℕ) = 5 * 11 ^ 3 := by norm_num
  rw [h6655, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization (by norm_num : Nat.Prime 5),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 11)]

private theorem factorization_21970 :
    (21970 : ℕ).factorization =
      Finsupp.single 2 1 + Finsupp.single 5 1 + Finsupp.single 13 3 := by
  have h21970 : (21970 : ℕ) = 2 * 5 * 13 ^ 3 := by norm_num
  rw [h21970, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization (by norm_num : Nat.Prime 5),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 13)]

private theorem factorization_98260 :
    (98260 : ℕ).factorization =
      Finsupp.single 2 2 + Finsupp.single 5 1 + Finsupp.single 17 3 := by
  have h98260 : (98260 : ℕ) = 2 ^ 2 * 5 * 17 ^ 3 := by norm_num
  rw [h98260, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization (by norm_num : Nat.Prime 5),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 17)]

private theorem forall_not_isPerfectPow_erratumRatioSet :
    ∀ b ∈ ({686, 6655, 21970, 98260} : Finset ℤ), ¬ IsPerfectPow 3 b := by
  intro b hb hpow
  rw [isPerfectPow_iff] at hpow
  rcases hpow with ⟨z, hz⟩
  have hfac2 : b.natAbs.factorization 2 % 3 = 0 := by
    rw [← hz, Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.mul_mod_right]
  have hfac5 : b.natAbs.factorization 5 % 3 = 0 := by
    rw [← hz, Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.mul_mod_right]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · simp [factorization_686] at hfac2
  · simp [factorization_6655] at hfac5
  · simp [factorization_21970] at hfac2
  · simp [factorization_98260] at hfac2

private theorem containsQthPowerModAlmostAllPrimes_erratumRatioSet :
    ContainsQthPowerModAlmostAllPrimes 3 (({686, 6655, 21970, 98260} : Finset ℤ) : Set ℤ) := by
  set B : Finset ℤ := {686, 6655, 21970, 98260}
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hnoPow := forall_not_isPerfectPow_erratumRatioSet
  rw [containsQthPowerModAlmostAllPrimes_iff_isHyperplaneCovering hodd3 hnoPow,
    isHyperplaneCovering_associatedHyperplanes_iff_isLinearCovering hodd3 hnoPow,
    isLinearCovering_iff]
  have h2_mem : 2 ∈ radQPrimeFactors 3 B := by
    rw [mem_radQPrimeFactors_iff]
    refine ⟨686, by simp [B], ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [factorization_radQ, factorization_686]
  have h5_mem : 5 ∈ radQPrimeFactors 3 B := by
    rw [mem_radQPrimeFactors_iff]
    refine ⟨6655, by simp [B], ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [factorization_radQ, factorization_6655]
  have hrad_sub : radQPrimeFactors 3 B ⊆ {2, 5} := by
    intro p hp
    rw [mem_radQPrimeFactors_iff] at hp
    rcases hp with ⟨b, hb, hp_rad⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_radQ] at hp_rad
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb ⊢
    rcases hb with rfl | rfl | rfl | rfl
    · rw [show (686 : ℤ).natAbs = 686 by rfl, factorization_686, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.single_apply] at hp_rad
      by_cases h2 : 2 = p
      · exact Or.inl h2.symm
      · simp [h2] at hp_rad; split_ifs at hp_rad <;> simp at hp_rad
    · rw [show (6655 : ℤ).natAbs = 6655 by rfl, factorization_6655, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.single_apply] at hp_rad
      by_cases h5 : 5 = p
      · exact Or.inr h5.symm
      · simp [h5] at hp_rad; split_ifs at hp_rad <;> simp at hp_rad
    · rw [show (21970 : ℤ).natAbs = 21970 by rfl, factorization_21970, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
        Finsupp.single_apply] at hp_rad
      by_cases h2 : 2 = p
      · exact Or.inl h2.symm
      · by_cases h5 : 5 = p
        · exact Or.inr h5.symm
        · simp [h2, h5] at hp_rad; split_ifs at hp_rad <;> simp at hp_rad
    · rw [show (98260 : ℤ).natAbs = 98260 by rfl, factorization_98260, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
        Finsupp.single_apply] at hp_rad
      by_cases h2 : 2 = p
      · exact Or.inl h2.symm
      · by_cases h5 : 5 = p
        · exact Or.inr h5.symm
        · simp [h2, h5] at hp_rad; split_ifs at hp_rad <;> simp at hp_rad
  have hrad_eq : radQPrimeFactors 3 B = {2, 5} :=
    Finset.Subset.antisymm hrad_sub
      (Finset.insert_subset_iff.mpr ⟨h2_mem, Finset.singleton_subset_iff.mpr h5_mem⟩)
  have h2_idx : 2 ∈ (radQPrimeFactors 3 B : Set ℕ) := h2_mem
  have h5_idx : 5 ∈ (radQPrimeFactors 3 B : Set ℕ) := h5_mem
  rw [← Finset.range_orderEmbOfFin (radQPrimeFactors 3 B) rfl] at h2_idx h5_idx
  rcases h2_idx with ⟨i₂, hi₂⟩
  rcases h5_idx with ⟨i₅, hi₅⟩
  have hi_ne : i₂ ≠ i₅ := fun h ↦ by
    have : (2 : ℕ) = 5 := hi₂.symm.trans (h ▸ hi₅)
    omega
  have hsum_two : ∀ f : Fin (radQPrimeFactors 3 B).card → ZMod 3,
      (∑ i, f i) = f i₂ + f i₅ := fun f ↦ by
    have hpair : (Finset.univ : Finset (Fin (radQPrimeFactors 3 B).card)) = {i₂, i₅} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hsub : (radQPrimeFactors 3 B).orderEmbOfFin rfl i ∈ ({2, 5} : Finset ℕ) :=
        hrad_eq ▸ Finset.orderEmbOfFin_mem (radQPrimeFactors 3 B) rfl i
      rw [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with h | h
      · exact Or.inl ((Finset.orderEmbOfFin _ rfl).injective (h.trans hi₂.symm))
      · exact Or.inr ((Finset.orderEmbOfFin _ rfl).injective (h.trans hi₅.symm))
    rw [hpair, Finset.sum_pair hi_ne]
  have hc686_2 : (hyperplaneExp 3 B i₂ 686 : ZMod 3) = 1 := by
    rw [hyperplaneExp_eq_factorization_mod, hi₂]; simp [factorization_686]
  have hc686_5 : (hyperplaneExp 3 B i₅ 686 : ZMod 3) = 0 := by
    rw [hyperplaneExp_eq_factorization_mod, hi₅]; simp [factorization_686]
  have hc6655_2 : (hyperplaneExp 3 B i₂ 6655 : ZMod 3) = 0 := by
    rw [hyperplaneExp_eq_factorization_mod, hi₂]; simp [factorization_6655]
  have hc6655_5 : (hyperplaneExp 3 B i₅ 6655 : ZMod 3) = 1 := by
    rw [hyperplaneExp_eq_factorization_mod, hi₅]; simp [factorization_6655]
  have hc21970_2 : (hyperplaneExp 3 B i₂ 21970 : ZMod 3) = 1 := by
    rw [hyperplaneExp_eq_factorization_mod, hi₂]; simp [factorization_21970]
  have hc21970_5 : (hyperplaneExp 3 B i₅ 21970 : ZMod 3) = 1 := by
    rw [hyperplaneExp_eq_factorization_mod, hi₅]; simp [factorization_21970]
  have hc98260_2 : (hyperplaneExp 3 B i₂ 98260 : ZMod 3) = 2 := by
    rw [hyperplaneExp_eq_factorization_mod, hi₂]; simp [factorization_98260]
  have hc98260_5 : (hyperplaneExp 3 B i₅ 98260 : ZMod 3) = 1 := by
    rw [hyperplaneExp_eq_factorization_mod, hi₅]; simp [factorization_98260]
  intro x
  by_cases hx2 : x i₂ = 0
  · refine ⟨⟨686, by simp⟩, mem_associatedHyperplanes_iff.mpr ?_⟩
    rw [hsum_two, hc686_2, hc686_5, hx2]
    ring
  · let t : ZMod 3 := -(x i₅ * (x i₂)⁻¹)
    have ht_eq : (t.val : ZMod 3) * x i₂ + x i₅ = 0 := by
      rw [ZMod.natCast_zmod_val]
      dsimp only [t]
      rw [neg_mul, mul_assoc, inv_mul_cancel₀ hx2, mul_one, neg_add_cancel]
    have ht_lt : t.val < 3 := ZMod.val_lt t
    interval_cases t.val
    · refine ⟨⟨6655, by simp⟩, mem_associatedHyperplanes_iff.mpr ?_⟩
      rw [hsum_two, hc6655_2, hc6655_5]
      simpa using ht_eq
    · refine ⟨⟨21970, by simp⟩, mem_associatedHyperplanes_iff.mpr ?_⟩
      rw [hsum_two, hc21970_2, hc21970_5]
      simpa using ht_eq
    · refine ⟨⟨98260, by simp⟩, mem_associatedHyperplanes_iff.mpr ?_⟩
      rw [hsum_two, hc98260_2, hc98260_5]
      simpa using ht_eq

/-- For `q = 3`, the set `{686, 6655, 21970, 98260} = {2·7³, 5·11³, 2·5·13³, 2²·5·17³}` contains
no perfect cube and contains a cube modulo almost every prime, yet admits no subsets
`A₁, A₂ ⊆ B` with `|A₁| ≢ |A₂| (mod 3)` and `∏_{a ∈ A₁} a = g^3 ∏_{b ∈ A₂} b` for a nonzero
integer `g : ℤ`. -/
theorem erratum_prop2_2_integer_ratio :
    let B : Finset ℤ := {686, 6655, 21970, 98260}
    (∀ b ∈ B, ¬ IsPerfectPow 3 b) ∧
      ContainsQthPowerModAlmostAllPrimes 3 (B : Set ℤ) ∧
      ¬ (∃ A₁ ⊆ B, ∃ A₂ ⊆ B, ¬ (A₁.card ≡ A₂.card [MOD 3]) ∧
        ∃ g : ℤ, g ≠ 0 ∧ (∏ a ∈ A₁, a) = g ^ 3 * (∏ b ∈ A₂, b)) := by
  classical
  intro B
  refine ⟨forall_not_isPerfectPow_erratumRatioSet,
    containsQthPowerModAlmostAllPrimes_erratumRatioSet, ?_⟩
  rintro ⟨A₁, hA₁B, A₂, hA₂B, hmodA, g, _, hrat⟩
  have hA₂_sub_A₁ : A₂ ⊆ A₁ := by
    intro b hbA₂
    have hbB : b ∈ B := hA₂B hbA₂
    have hcube_dvd : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → (∀ c ∈ B, c ≠ b → ¬ (p : ℤ) ∣ c) →
        b ∈ A₁ := fun p hp hpb hother ↦ by
      have hp_dvd_prod2 : (p : ℤ) ∣ ∏ x ∈ A₂, x :=
        dvd_trans hpb (Finset.dvd_prod_of_mem _ hbA₂)
      have hp_dvd_prod1 : (p : ℤ) ∣ ∏ x ∈ A₁, x := by
        rw [hrat]; exact dvd_mul_of_dvd_right hp_dvd_prod2 _
      obtain ⟨a, haA₁, hpa⟩ :=
        (Nat.prime_iff_prime_int.mp hp).exists_mem_finset_dvd hp_dvd_prod1
      by_cases hab : a = b
      · exact hab ▸ haA₁
      · exact absurd hpa (hother a (hA₁B haA₁) hab)
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hbB
    rcases hbB with rfl | rfl | rfl | rfl
    · refine hcube_dvd 7 (by norm_num) (by norm_num) fun c hc hne hdiv ↦ ?_
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> (try exact hne rfl) <;> norm_num at hdiv
    · refine hcube_dvd 11 (by norm_num) (by norm_num) fun c hc hne hdiv ↦ ?_
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> (try exact hne rfl) <;> norm_num at hdiv
    · refine hcube_dvd 13 (by norm_num) (by norm_num) fun c hc hne hdiv ↦ ?_
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> (try exact hne rfl) <;> norm_num at hdiv
    · refine hcube_dvd 17 (by norm_num) (by norm_num) fun c hc hne hdiv ↦ ?_
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> (try exact hne rfl) <;> norm_num at hdiv
  let S : Finset ℤ := A₁ \ A₂
  have hS_sub : S ⊆ B := Finset.sdiff_subset.trans hA₁B
  have hS_mod : S.card % 3 ≠ 0 := by
    intro h0
    have hle : A₂.card ≤ A₁.card := Finset.card_le_card hA₂_sub_A₁
    have hScard : S.card = A₁.card - A₂.card := Finset.card_sdiff_of_subset hA₂_sub_A₁
    apply hmodA
    rw [Nat.ModEq]
    omega
  have hprod2_ne : (∏ b ∈ A₂, b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb ↦ by
    have hbB := hA₂B hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hbB
    rcases hbB with rfl | rfl | rfl | rfl <;> norm_num
  have hS_cube : (∏ a ∈ S, a) = g ^ 3 := by
    apply mul_right_cancel₀ hprod2_ne
    rw [Finset.prod_sdiff hA₂_sub_A₁, hrat]
  have hS_nat : (∏ a ∈ S, a).natAbs = g.natAbs ^ 3 := by
    rw [hS_cube, Int.natAbs_pow]
  have h2_mod : (∏ a ∈ S, a).natAbs.factorization 2 % 3 = 0 := by
    rw [hS_nat, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_mod_right]
  have h5_mod : (∏ a ∈ S, a).natAbs.factorization 5 % 3 = 0 := by
    rw [hS_nat, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_mod_right]
  have hS_filter : B.filter (· ∈ S) = S := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
  have hsum_B : ∀ w : ℤ → ℕ,
      (∑ a ∈ S, w a) =
        (if (686 : ℤ) ∈ S then w 686 else 0) +
          (if (6655 : ℤ) ∈ S then w 6655 else 0) +
          (if (21970 : ℤ) ∈ S then w 21970 else 0) +
          (if (98260 : ℤ) ∈ S then w 98260 else 0) := fun w ↦ by
    conv_lhs => rw [← hS_filter, Finset.sum_filter]
    dsimp only [B]
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_singleton]
    omega
  have hSne0 : ∀ a ∈ S, a.natAbs ≠ 0 := fun a ha ↦ by
    have haB := hS_sub ha
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at haB
    rcases haB with rfl | rfl | rfl | rfl <;> norm_num
  have hprod_fac : ∀ p : ℕ,
      (∏ a ∈ S, a).natAbs.factorization p = ∑ a ∈ S, a.natAbs.factorization p := fun p ↦ by
    rw [Int.natAbs_prod, Nat.factorization_prod_apply hSne0]
  have hcard_eq : S.card =
      (if (686 : ℤ) ∈ S then 1 else 0) + (if (6655 : ℤ) ∈ S then 1 else 0) +
        (if (21970 : ℤ) ∈ S then 1 else 0) + (if (98260 : ℤ) ∈ S then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, hsum_B]
  have hfac2_eq : (∏ a ∈ S, a).natAbs.factorization 2 =
      (if (686 : ℤ) ∈ S then 1 else 0) + (if (21970 : ℤ) ∈ S then 1 else 0) +
        2 * (if (98260 : ℤ) ∈ S then 1 else 0) := by
    rw [hprod_fac 2, hsum_B]
    have f1 : (686 : ℤ).natAbs.factorization 2 = 1 := by simp [factorization_686]
    have f2 : (6655 : ℤ).natAbs.factorization 2 = 0 := by simp [factorization_6655]
    have f3 : (21970 : ℤ).natAbs.factorization 2 = 1 := by simp [factorization_21970]
    have f4 : (98260 : ℤ).natAbs.factorization 2 = 2 := by simp [factorization_98260]
    rw [f1, f2, f3, f4]
    split_ifs <;> omega
  have hfac5_eq : (∏ a ∈ S, a).natAbs.factorization 5 =
      (if (6655 : ℤ) ∈ S then 1 else 0) + (if (21970 : ℤ) ∈ S then 1 else 0) +
        (if (98260 : ℤ) ∈ S then 1 else 0) := by
    rw [hprod_fac 5, hsum_B]
    have f1 : (686 : ℤ).natAbs.factorization 5 = 0 := by simp [factorization_686]
    have f2 : (6655 : ℤ).natAbs.factorization 5 = 1 := by simp [factorization_6655]
    have f3 : (21970 : ℤ).natAbs.factorization 5 = 1 := by simp [factorization_21970]
    have f4 : (98260 : ℤ).natAbs.factorization 5 = 1 := by simp [factorization_98260]
    rw [f1, f2, f3, f4]
    split_ifs <;> omega
  rw [hcard_eq] at hS_mod
  rw [hfac2_eq] at h2_mod
  rw [hfac5_eq] at h5_mod
  split_ifs at hS_mod h2_mod h5_mod <;> omega

/-- Even with exponent weights `c : ℤ → ℤ` restored, `{686, 6655, 21970, 98260}` shows that
requiring `g ∈ ℤ \ {0}` (rather than `g ∈ ℚˣ`) makes Proposition 2.2(2) false for `q = 3`. -/
theorem erratum_prop2_2_weighted_integer_ratio :
    let B : Finset ℤ := {686, 6655, 21970, 98260}
    (∀ b ∈ B, ¬ IsPerfectPow 3 b) ∧
      ContainsQthPowerModAlmostAllPrimes 3 (B : Set ℤ) ∧
      ¬ (∀ c : ℤ → ℤ, ∃ A₁ ⊆ B, ∃ A₂ ⊆ B, ¬ (A₁.card ≡ A₂.card [MOD 3]) ∧
        ∃ g : ℤ, g ≠ 0 ∧
          (∏ a ∈ A₁, (a : ℚ) ^ (c a)) = (g : ℚ) ^ 3 * (∏ b ∈ A₂, (b : ℚ) ^ (c b))) := by
  intro B
  rcases erratum_prop2_2_integer_ratio with ⟨hno, hmod, hnot⟩
  refine ⟨hno, hmod, fun hall ↦ hnot ?_⟩
  obtain ⟨A₁, hA₁, A₂, hA₂, hcard, g, hg, hrat⟩ := hall (fun _ ↦ 1)
  refine ⟨A₁, hA₁, A₂, hA₂, hcard, g, hg, ?_⟩
  exact Int.cast_injective (α := ℚ)
    (by simpa only [zpow_one, Int.cast_mul, Int.cast_pow, Int.cast_prod] using hrat)

end Papers.arxiv_2308_13167
