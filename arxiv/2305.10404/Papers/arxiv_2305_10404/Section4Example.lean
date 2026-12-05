module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2305_10404.GrayMap
public import TauCeti.Algebra.OreExtension.Degree

import Mathlib.Tactic.FinCases

/-!
# Section 4 Example: Skew Cyclic Code over $\mathbb{F}_9\mathcal{R}$ and Gray Image

Formalization of Section 4 Example 1 of Om Prakash, Shikha Patel, and Habibul Islam,
*"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes"*
(`arXiv:2305.10404v1`), together with general dimension and weight-2 bounds, under standard
Lean axioms:

1. **Skew polynomial multiplication and dimension**: coefficientwise product formulas
   (`coeff_mul_right_eq_sum_deg_le`, `coeff_mul_eq_sum_range`), dimension
   `finrank_skewCyclicCodeOfGenPoly` for right divisors of $x^n - 1$, weight-2 lower bound
   `two_le_hammingNorm_of_mem_skewCyclicCodeOfGenPoly`, and its Gray-image lift.
2. **Concrete field $\mathbb{F}_9 = \mathbb{F}_3[w]/\langle w^2 + 2w + 2\rangle$**: modeled via
   `QuadraticAlgebra (ZMod 3) 1 1` with Frobenius `frobF9` ($a \mapsto a^3$) and primitive
   element `F9.w` of order $8$.
3. **Section 4 Example 1**: factorizations $x^{18} - 1 = q_f f$ and
   $x^{36} - 1 = q_1 g_1 = q_2 g_2$ in $\mathbb{F}_9[x;\Theta]$, code `codeEx1`, Gray matrix
   `benchmarkMatrix F9` ($M M^T = 2 I_2$), dimension $84$, and exact minimum distance $2$.

## Main declarations

* `Papers.arxiv_2305_10404.coeff_mul_right_eq_sum_deg_le`,
  `Papers.arxiv_2305_10404.coeff_mul_eq_sum_range`,
  `Papers.arxiv_2305_10404.finrank_skewCyclicCodeOfGenPoly`,
  `Papers.arxiv_2305_10404.two_le_hammingNorm_of_mem_skewCyclicCodeOfGenPoly`,
  `Papers.arxiv_2305_10404.two_le_hammingNorm_mixedGrayCode_benchmarkMatrix`.
* `Papers.arxiv_2305_10404.F9`, `Papers.arxiv_2305_10404.F9.w`,
  `Papers.arxiv_2305_10404.frobF9`, `Papers.arxiv_2305_10404.card_F9`,
  `Papers.arxiv_2305_10404.F9.w_order`.
* `Papers.arxiv_2305_10404.fEx1`, `Papers.arxiv_2305_10404.g1Ex1`,
  `Papers.arxiv_2305_10404.g2Ex1`, `Papers.arxiv_2305_10404.qfEx1`,
  `Papers.arxiv_2305_10404.q1Ex1`, `Papers.arxiv_2305_10404.q2Ex1`,
  `Papers.arxiv_2305_10404.codeEx1`, `Papers.arxiv_2305_10404.finrank_mixedGrayCode_codeEx1`,
  `Papers.arxiv_2305_10404.hammingMinDist_mixedGrayCode_codeEx1`,
  `Papers.arxiv_2305_10404.not_hasCodeParameters_mixedGrayCode_codeEx1_four`.

## Source correspondence & formalization notes

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  Section 4, Example 1 (lines 334–360) and Gray-map matrix (`\label{eq3}`).
* Note: In `arXiv:2305.10404v1`, Section 4, Example 1 (lines 334–360) claims $\varphi(\mathcal{C})$
  is $[90, 84, 4]_9$. In fact $x^6 - 1 = (x^3 + w^5 x^2 + x + 2) f(x)$ in
  $\mathbb{F}_9[x;\Theta]$, so $(x^6 - 1, 0) \in \mathcal{C}$ maps to `yEx1` of weight $2$,
  yielding `[90, 84, 2]_9` (`hammingMinDist_mixedGrayCode_codeEx1`,
  `not_hasCodeParameters_mixedGrayCode_codeEx1_four`).
-/

@[expose] public section

open Matrix TauCeti TauCeti.OreExtension

namespace Papers.arxiv_2305_10404

/-! ### 1. Coefficientwise multiplication, dimension, and weight-2 lower bounds -/

section SkewPolyCoeffAndDim

section SemiringCoeff

variable {S : Type*} [Semiring S]

/-- Right multiplication of a skew polynomial by a monomial `monomial j b` shifts left
coefficients by `j` and twists the scalar by `Θ^[k - j]`. -/
theorem coeff_mul_monomial_skew (Θ : S →+* S) (p : SkewPoly S Θ) (j k : ℕ) (b : S) :
    (p * monomial j b).coeff k = if j ≤ k then p.coeff (k - j) * Θ^[k - j] b else 0 := by
  conv_lhs => rw [← sum_monomial_eq p]
  rw [Finset.sum_mul, finsetSum_coeff]
  simp_rw [monomial_mul_monomial, coeff_monomial]
  split_ifs with hjk
  · refine (Finset.sum_eq_single (k - j) (fun i _ hi ↦ by simp [show i + j ≠ k by omega])
      fun hm ↦ by simp [show p.coeff (k - j) = 0 by
        simpa only [coeff_def] using Finsupp.notMem_support_iff.mp hm]).trans ?_
    simp [Nat.sub_add_cancel hjk]
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [show i + j ≠ k by omega]

/-- Any skew polynomial of natural degree at most `D` equals the sum of its monomials over
`Finset.range (D + 1)`. -/
theorem eq_sum_range_of_natDegree_le {Θ : S →+* S} {q : SkewPoly S Θ} {D : ℕ}
    (hq : q.natDegree ≤ D) :
    q = ∑ j ∈ Finset.range (D + 1), monomial j (q.coeff j) := by
  apply OreExtension.ext; intro k; rw [finsetSum_coeff]; simp_rw [coeff_monomial]
  by_cases hk : k ≤ D
  · exact ((Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)).trans (by simp)).symm
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [show j ≠ k by omega]]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))

/-- Coefficient of a skew polynomial product `p * q` when `q.natDegree ≤ D`, expressed as a sum
over `Finset.range (D + 1)`. -/
theorem coeff_mul_right_eq_sum_deg_le (Θ : S →+* S) (p : SkewPoly S Θ) {q : SkewPoly S Θ}
    {D : ℕ} (hq : q.natDegree ≤ D) (k : ℕ) :
    (p * q).coeff k =
      ∑ j ∈ Finset.range (D + 1),
        if j ≤ k then p.coeff (k - j) * Θ^[k - j] (q.coeff j) else 0 := by
  conv_lhs => rw [eq_sum_range_of_natDegree_le hq, Finset.mul_sum, finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ ↦ coeff_mul_monomial_skew Θ p j k (q.coeff j)

/-- Coefficient `k` of a skew polynomial product `p * q` as a finite sum indexed by the left
factor degree `i ∈ Finset.range (k + 1)`. -/
theorem coeff_mul_eq_sum_range (Θ : S →+* S) (p q : SkewPoly S Θ) (k : ℕ) :
    (p * q).coeff k =
      ∑ i ∈ Finset.range (k + 1), p.coeff i * Θ^[i] (q.coeff (k - i)) := by
  rw [coeff_mul_right_eq_sum_deg_le Θ p (D := max q.natDegree k) (le_max_left _ _) k]
  have hsub : Finset.range (k + 1) ⊆ Finset.range (max q.natDegree k + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
    simp [show ¬ j ≤ k from fun h ↦ hj (Finset.mem_range.mpr (by omega))])]
  have hsimp :
      (∑ j ∈ Finset.range (k + 1),
          if j ≤ k then p.coeff (k - j) * Θ^[k - j] (q.coeff j) else 0) =
        ∑ j ∈ Finset.range (k + 1), p.coeff (k - j) * Θ^[k - j] (q.coeff j) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  rw [hsimp, ← Finset.sum_range_reflect (fun i ↦ p.coeff i * Θ^[i] (q.coeff (k - i))) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k + 1 - 1 - j = k - j by omega, Nat.sub_sub_self hjk]

/-- Constant coefficient of a skew polynomial product. -/
@[simp]
theorem coeff_mul_zero_skew (Θ : S →+* S) (p q : SkewPoly S Θ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [coeff_mul_eq_sum_range]

end SemiringCoeff

section RingXSubOne

variable {S : Type*} [Ring S] [Nontrivial S]

omit [Nontrivial S] in
private lemma coeff_X_pow_sub_one_skew (Θ : S →+* S) {n : ℕ} [NeZero n] (k : ℕ) :
    (X ^ n - 1 : SkewPoly S Θ).coeff k = if k = n then 1 else if k = 0 then -1 else 0 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, ← C_one, coeff_C]
  by_cases hkn : k = n
  · subst k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      sub_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · by_cases hk0 : k = 0
    · subst k
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_sub,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkn),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), sub_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]

private lemma X_pow_sub_one_ne_zero (Θ : S →+* S) (n : ℕ) [NeZero n] :
    (X ^ n - 1 : SkewPoly S Θ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : SkewPoly S Θ ↦ p.coeff n) h0
  rw [coeff_X_pow_sub_one_skew, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_zero] at hc
  exact one_ne_zero hc

private lemma natDegree_X_pow_sub_one_skew (Θ : S →+* S) (n : ℕ) [NeZero n] :
    (X ^ n - 1 : SkewPoly S Θ).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine natDegree_le_iff.mpr fun k hk ↦ ?_
    rw [coeff_X_pow_sub_one_skew]
    simp [show k ≠ n by omega, show k ≠ 0 by omega]
  · rw [coeff_X_pow_sub_one_skew, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact one_ne_zero

end RingXSubOne

section FieldCodeLemmas

variable {F : Type*} [Field F]

/-- Over a field `F`, if `g` is a right divisor of `X ^ n - 1` (`n ≠ 0`) in `SkewPoly F Θ`, then
the skew cyclic code `skewCyclicCodeOfGenPoly Θ n g` has `F`-dimension `n - g.natDegree`. -/
theorem finrank_skewCyclicCodeOfGenPoly (Θ : F →+* F) {n : ℕ} [NeZero n]
    {g : SkewPoly F Θ} (hg : ∃ h : SkewPoly F Θ, h * g = X ^ n - 1) :
    Module.finrank F (skewCyclicCodeOfGenPoly Θ n g) = n - g.natDegree := by
  have hXn_ne : (X ^ n - 1 : SkewPoly F Θ) ≠ 0 := X_pow_sub_one_ne_zero Θ n
  have hXn_deg : (X ^ n - 1 : SkewPoly F Θ).natDegree = n := natDegree_X_pow_sub_one_skew Θ n
  obtain ⟨h, hh⟩ := hg
  have hh0 : h ≠ 0 := fun h0 ↦ hXn_ne (by simpa [h0] using hh.symm)
  have hg0 : g ≠ 0 := fun h0 ↦ hXn_ne (by simpa [h0] using hh.symm)
  have hΘ : Function.Injective (Θ.toNatAlgHom : F → F) := Θ.injective
  have hsum_deg : h.natDegree + g.natDegree = n := by
    rw [← natDegree_mul (δ := 0) hΘ hh0 hg0, hh, hXn_deg]
  have : IsDomain (SkewPoly F Θ) := TauCeti.OreExtension.isDomain hΘ
  let k : ℕ := n - g.natDegree
  have hdeg_mul : ∀ c : Fin k → F, (wordToSkewPoly Θ c * g).natDegree < n := fun c ↦ by
    by_cases hc0 : wordToSkewPoly Θ c = 0
    · rw [hc0, zero_mul, natDegree_zero]; exact NeZero.pos n
    · have hk_pos : 0 < k := by
        by_contra hnot; exact hc0 (Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega))
      have hc_deg := natDegree_wordToSkewPoly_lt Θ hk_pos c
      rw [natDegree_mul hΘ hc0 hg0]; omega
  let φ : (Fin k → F) →ₗ[F] skewCyclicCodeOfGenPoly Θ n g :=
    { toFun := fun c ↦ ⟨skewPolyToWord Θ n (wordToSkewPoly Θ c * g),
        (mem_skewCyclicCodeOfGenPoly_iff_exists_mul Θ ⟨h, hh⟩ _).mpr
          ⟨wordToSkewPoly Θ c, wordToSkewPoly_skewPolyToWord_of_natDegree_lt Θ (hdeg_mul c)⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_mul_assoc]) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun c₁ c₂ h_eq ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have hval := congrArg (fun x : skewCyclicCodeOfGenPoly Θ n g ↦ wordToSkewPoly Θ x.1) h_eq
      change wordToSkewPoly Θ (skewPolyToWord Θ n (wordToSkewPoly Θ c₁ * g)) =
        wordToSkewPoly Θ (skewPolyToWord Θ n (wordToSkewPoly Θ c₂ * g)) at hval
      rw [wordToSkewPoly_skewPolyToWord_of_natDegree_lt Θ (hdeg_mul c₁),
        wordToSkewPoly_skewPolyToWord_of_natDegree_lt Θ (hdeg_mul c₂)] at hval
      exact wordToSkewPoly_injective Θ (mul_right_cancel₀ hg0 hval)
    · obtain ⟨q, hq⟩ := (mem_skewCyclicCodeOfGenPoly_iff_exists_mul Θ ⟨h, hh⟩ v).mp hv
      have hq_rec : wordToSkewPoly Θ (skewPolyToWord Θ k q) = q := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have hv_deg := natDegree_wordToSkewPoly_lt Θ (NeZero.pos n) v
          rw [hq, natDegree_mul hΘ hq0 hg0] at hv_deg
          exact wordToSkewPoly_skewPolyToWord_of_natDegree_lt Θ (by omega)
      refine ⟨skewPolyToWord Θ k q, Subtype.ext ?_⟩
      change skewPolyToWord Θ n (wordToSkewPoly Θ (skewPolyToWord Θ k q) * g) = v
      rw [hq_rec, ← hq, skewPolyToWord_wordToSkewPoly]
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq, Module.finrank_fin_fun]

/-- Over a field `F`, any nonzero codeword in a skew cyclic code generated by a right divisor `g`
of `X ^ n - 1` (`n ≠ 0`) with `1 ≤ g.natDegree` has Hamming weight at least `2`. -/
theorem two_le_hammingNorm_of_mem_skewCyclicCodeOfGenPoly [DecidableEq F]
    {Θ : F →+* F} {n : ℕ} [NeZero n] {g : SkewPoly F Θ}
    (hg : ∃ h : SkewPoly F Θ, h * g = X ^ n - 1) (hgdeg : 1 ≤ g.natDegree)
    {c : Fin n → F} (hc : c ∈ skewCyclicCodeOfGenPoly Θ n g) (hc0 : c ≠ 0) :
    2 ≤ hammingNorm c := by
  obtain ⟨h, hh⟩ := hg
  have hXn_ne : (X ^ n - 1 : SkewPoly F Θ) ≠ 0 := X_pow_sub_one_ne_zero Θ n
  have hg0 : g ≠ 0 := fun h0 ↦ hXn_ne (by simpa [h0] using hh.symm)
  have hgc0 : g.coeff 0 ≠ 0 := by
    intro hc0'
    have hz := congrArg (fun p : SkewPoly F Θ ↦ p.coeff 0) hh
    rw [coeff_mul_zero_skew, hc0', mul_zero, coeff_X_pow_sub_one_skew,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0.symm (NeZero.ne n)),
      ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)] at hz
    exact one_ne_zero (neg_eq_zero.mp hz.symm)
  by_contra hlt
  have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show hammingNorm c = 1 by omega)
  have hjmem : j ∈ ({i : Fin n | c i ≠ 0} : Finset (Fin n)) := by
    rw [hj]; exact Finset.mem_singleton_self j
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hjmem).2
  have hci_zero : ∀ i : Fin n, i ≠ j → c i = 0 := fun i hij ↦ by
    by_contra hne
    have himem : i ∈ ({k : Fin n | c k ≠ 0} : Finset (Fin n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hj] at himem; exact hij (Finset.mem_singleton.mp himem)
  have hc_mono : wordToSkewPoly Θ c = monomial (j : ℕ) (c j) := by
    apply OreExtension.ext; intro m; rw [coeff_wordToSkewPoly_eq_ite, coeff_monomial]
    split_ifs with hmn hmj hmj2
    · exact congrArg c (Fin.ext hmj.symm)
    · exact hci_zero ⟨m, hmn⟩ (fun hij ↦ hmj (congrArg Fin.val hij).symm)
    · exact absurd hmj2 (fun hjm ↦ hmn (hjm ▸ j.2))
    · rfl
  obtain ⟨q, hq⟩ := (mem_skewCyclicCodeOfGenPoly_iff_exists_mul Θ ⟨h, hh⟩ c).mp hc
  rw [hc_mono] at hq
  have hq0 : q ≠ 0 := fun hq0' ↦ hcj (by
    have hc := congrArg (fun p : SkewPoly F Θ ↦ p.coeff (j : ℕ)) hq
    rw [hq0', zero_mul, coeff_zero, coeff_monomial,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
    exact hc)
  have hex : ∃ m : ℕ, q.coeff m ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hq0 (OreExtension.ext fun m ↦ by simp [hnone m])
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : q.coeff k₀ ≠ 0 := Nat.find_spec hex
  have hk₀_min : ∀ i < k₀, q.coeff i = 0 := fun i hi ↦ by
    by_contra hne; exact Nat.find_min hex hi hne
  have hcoeff_k₀ : (q * g).coeff k₀ = q.coeff k₀ * Θ^[k₀] (g.coeff 0) := by
    rw [coeff_mul_eq_sum_range, Finset.sum_eq_single k₀]
    · simp
    · intro i hi _
      have hilt : i < k₀ := by have := Finset.mem_range.mp hi; omega
      simp [hk₀_min i hilt]
    · exact fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k₀)) hm
  have hθg0 : Θ^[k₀] (g.coeff 0) ≠ 0 := fun hz ↦
    hgc0 ((Θ.injective.iterate k₀).eq_iff.mp (hz.trans (iterate_map_zero Θ k₀).symm))
  have hqg_k₀ : (q * g).coeff k₀ ≠ 0 := hcoeff_k₀ ▸ mul_ne_zero hk₀_ne hθg0
  rw [← hq, coeff_monomial] at hqg_k₀
  have hjk₀ : (j : ℕ) = k₀ := by by_contra hne; simp [hne] at hqg_k₀
  have hk₀_le : k₀ ≤ q.natDegree := le_natDegree_of_ne_zero hk₀_ne
  have hdeg_eq : (q * g).natDegree = q.natDegree + g.natDegree :=
    natDegree_mul (δ := 0) Θ.injective hq0 hg0
  rw [← hq, natDegree_monomial (j : ℕ) hcj] at hdeg_eq
  omega

end FieldCodeLemmas

section MixedBenchmarkWeight

/-- A separable mixed code `mixedCodeProd C' D` is `Θ`-skew cyclic if and only if `C'` is
`Θ`-skew cyclic and `D` is `(IdempRing.liftEnd Θ)`-skew cyclic. -/
theorem isMixedSkewCyclicCode_mixedCodeProd_iff {R : Type*} [CommRing R] {Θ : R →+* R}
    {α β : ℕ} {C' : LinearCode R (Fin α)} {D : LinearCode (IdempRing R) (Fin β)} :
    IsMixedSkewCyclicCode Θ (mixedCodeProd C' D) ↔
      IsSkewCyclicCode Θ C' ∧ IsSkewCyclicCode (IdempRing.liftEnd Θ) D :=
  ⟨fun h ↦ ⟨fun x hx ↦ (h (x, 0) ⟨hx, D.zero_mem⟩).1,
    fun y hy ↦ (h (0, y) ⟨C'.zero_mem, hy⟩).2⟩, fun ⟨hC', hD⟩ l hl ↦ ⟨hC' l.1 hl.1, hD l.2 hl.2⟩⟩

private lemma one_le_hammingNorm_ringGrayMap_benchmarkMatrix {F : Type*} [Field F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {r : IdempRing F}
    (hr : r.fst ≠ 0 ∨ r.idempSnd ≠ 0) :
    1 ≤ hammingNorm (ringGrayMap (benchmarkMatrix F) r) := by
  by_contra hlt
  have h0 : ringGrayMap (benchmarkMatrix F) r = 0 := hammingNorm_eq_zero.mp (by omega)
  have he0 := congrFun h0 0; have he1 := congrFun h0 1
  simp only [ringGrayMap_apply, vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, benchmarkMatrix_apply, Pi.zero_apply] at he0 he1
  norm_num at he0 he1
  have hfst : r.fst = 0 :=
    (mul_eq_zero.mp (by linear_combination he0 + he1 : (2 : F) * r.fst = 0)).resolve_left h2
  have hsnd : r.idempSnd = 0 := by rw [hfst, zero_add] at he0; exact he0
  rcases hr with h | h <;> contradiction

/-- Over a field `F` with `(2 : F) ≠ 0`, if `C'`, `C₁`, and `C₂` each have minimum nonzero Hamming
weight at least `2`, then every nonzero codeword in
`mixedGrayCode (benchmarkMatrix F) (mixedCodeProd C' (ringCodeFromComps C₁ C₂))` has Hamming
weight at least `2`. -/
theorem two_le_hammingNorm_mixedGrayCode_benchmarkMatrix {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {α β : ℕ} {C' : LinearCode F (Fin α)}
    {C₁ C₂ : LinearCode F (Fin β)}
    (hC' : ∀ x ∈ C', x ≠ 0 → 2 ≤ hammingNorm x)
    (hC₁ : ∀ y₁ ∈ C₁, y₁ ≠ 0 → 2 ≤ hammingNorm y₁)
    (hC₂ : ∀ y₂ ∈ C₂, y₂ ≠ 0 → 2 ≤ hammingNorm y₂)
    {y : Fin (α + 2 * β) → F}
    (hy : y ∈ mixedGrayCode (benchmarkMatrix F)
      (mixedCodeProd C' (ringCodeFromComps C₁ C₂)))
    (hy0 : y ≠ 0) : 2 ≤ hammingNorm y := by
  rw [mem_mixedGrayCode_iff] at hy; obtain ⟨l, hl, rfl⟩ := hy
  have hl0 : l ≠ 0 := fun h ↦ hy0 (by simp [h])
  rw [mem_mixedCodeProd_iff, mem_ringCodeFromComps_iff] at hl
  have hnorm : hammingNorm (mixedGrayMap (benchmarkMatrix F) l) =
      hammingNorm l.1 + ∑ j : Fin β, hammingNorm (ringGrayMap (benchmarkMatrix F) (l.2 j)) := by
    rw [← mixedLeeWeight_eq_hammingNorm_mixedGrayMap, mixedLeeWeight_def, ringWordLeeWeight_def]
    simp only [ringLeeWeight_def]
  have hle₁ : hammingNorm (fun j ↦ (l.2 j).fst) ≤
      ∑ j : Fin β, hammingNorm (ringGrayMap (benchmarkMatrix F) (l.2 j)) := by
    rw [hammingNorm, Finset.card_filter]; refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj
    · exact one_le_hammingNorm_ringGrayMap_benchmarkMatrix h2 (Or.inl hj)
    · exact Nat.zero_le _
  have hle₂ : hammingNorm (fun j ↦ (l.2 j).idempSnd) ≤
      ∑ j : Fin β, hammingNorm (ringGrayMap (benchmarkMatrix F) (l.2 j)) := by
    rw [hammingNorm, Finset.card_filter]; refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj
    · exact one_le_hammingNorm_ringGrayMap_benchmarkMatrix h2 (Or.inr hj)
    · exact Nat.zero_le _
  by_cases hx0 : l.1 ≠ 0
  · have := hC' l.1 hl.1 hx0; omega
  · by_cases hy10 : (fun j ↦ (l.2 j).fst) ≠ 0
    · have := hC₁ _ hl.2.1 hy10; omega
    · by_cases hy20 : (fun j ↦ (l.2 j).idempSnd) ≠ 0
      · have := hC₂ _ hl.2.2 hy20; omega
      · push Not at hx0 hy10 hy20
        exfalso; apply hl0; apply Prod.ext hx0; ext j : 1; apply IdempRing.ext_idemp
        · exact congrFun hy10 j
        · simpa using congrFun hy20 j

end MixedBenchmarkWeight

end SkewPolyCoeffAndDim

/-! ### 2. Concrete finite field $\mathbb{F}_9 = \mathbb{F}_3[w]/\langle w^2 + 2w + 2\rangle$ -/

section FieldF9

/-- The finite field $\mathbb{F}_9 = \mathbb{F}_3[w]/\langle w^2 - w - 1\rangle =
\mathbb{F}_3[w]/\langle w^2 + 2w + 2\rangle$. -/
abbrev F9 : Type := QuadraticAlgebra (ZMod 3) 1 1

/-- Irreducibility witness for $X^2 - X - 1$ over $\mathbb{F}_3$. -/
scoped instance instFactF9Irr : Fact (∀ r : ZMod 3, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

/-- Finite type instance on $\mathbb{F}_9$ transported from $\mathbb{F}_3 \times \mathbb{F}_3$. -/
scoped instance instFintypeF9 : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3) (QuadraticAlgebra.equivProd 1 1).symm

/-- The canonical generator $w \in \mathbb{F}_9$ satisfying $w^2 + 2w + 2 = 0$. -/
def F9.w : F9 := QuadraticAlgebra.omega

/-- The Frobenius automorphism $\Theta : \mathbb{F}_9 \simeq+* \mathbb{F}_9$, $a \mapsto a^3$,
realized as conjugation in `QuadraticAlgebra (ZMod 3) 1 1`. -/
def frobF9 : F9 ≃+* F9 := QuadraticAlgebra.starAlgEquiv.toRingEquiv

/-- The field $\mathbb{F}_9$ has $9$ elements. -/
theorem card_F9 : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (1 : ZMod 3) 1),
    Fintype.card_prod, ZMod.card]

/-- The Frobenius automorphism `frobF9` acts by $z \mapsto z^3$. -/
theorem frobF9_apply (z : F9) : frobF9 z = z ^ 3 := by
  have h : ∀ x : F9, frobF9 x = x ^ 3 := by decide
  exact h z

/-- The Frobenius automorphism `frobF9` has order dividing $2$. -/
theorem frobF9_sq : (frobF9.toRingHom : F9 →+* F9)^[2] = RingHom.id F9 := by
  ext z : 1; exact star_involutive z

/-- Explicit closed form for the $m$-th iterate of `frobF9`. -/
theorem frobF9_iterate (m : ℕ) (a : F9) :
    frobF9.toRingHom^[m] a = if m % 2 = 0 then a else frobF9 a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, one_ne_zero, ↓reduceIte]; exact star_involutive a

/-- The generator `F9.w` satisfies $w^2 + 2w + 2 = 0$ in $\mathbb{F}_9$. -/
theorem F9.w_minPoly : F9.w ^ 2 + 2 * F9.w + 2 = 0 := by decide

/-- The generator `F9.w` satisfies $w^8 = 1$ in $\mathbb{F}_9$. -/
theorem F9.w_pow_eight : F9.w ^ 8 = 1 := by decide

/-- The generator `F9.w` is a primitive $8$-th root of unity in $\mathbb{F}_9^\times$. -/
theorem F9.w_order : orderOf F9.w = 8 := by
  rw [orderOf_eq_iff (Nat.zero_lt_succ 7)]
  refine ⟨F9.w_pow_eight, fun m hm8 hm0 ↦ ?_⟩
  have hdec : ∀ k : Fin 8, k.1 ≠ 0 → F9.w ^ k.1 ≠ 1 := by decide
  exact hdec ⟨m, hm8⟩ hm0.ne'

/-- In $\mathbb{F}_9$ (characteristic $3$), $2 \ne 0$. -/
theorem two_ne_zero_F9 : (2 : F9) ≠ 0 := by decide

end FieldF9

/-! ### 3. Section 4 Example 1: $\mathbb{F}_9\mathcal{R}$-skew cyclic code of length $(18, 36)$ -/

section Example1

/-- Generator polynomial $f(x) = x^3 + w^3 x^2 + x + 1 \in \mathbb{F}_9[x;\Theta]$
(Section 4, Example 1, line 349). -/
noncomputable def fEx1 : SkewPoly F9 frobF9.toRingHom :=
  X ^ 3 + C (F9.w ^ 3) * X ^ 2 + X + 1

/-- First component generator $g_1(x) = x + w^2 \in \mathbb{F}_9[x;\Theta]$
(Section 4, Example 1, line 349). -/
noncomputable def g1Ex1 : SkewPoly F9 frobF9.toRingHom := X + C (F9.w ^ 2)

/-- Second component generator $g_2(x) = w^2 x^2 + x + 1 \in \mathbb{F}_9[x;\Theta]$
(Section 4, Example 1, line 350). -/
noncomputable def g2Ex1 : SkewPoly F9 frobF9.toRingHom := C (F9.w ^ 2) * X ^ 2 + X + 1

/-- Left quotient $q_f(x)$ of $x^{18} - 1$ by $f(x)$ (Section 4, Example 1, lines 337–338). -/
noncomputable def qfEx1 : SkewPoly F9 frobF9.toRingHom :=
  X ^ 15 + C (F9.w ^ 5) * X ^ 14 + X ^ 13 + C 2 * X ^ 12 +
    X ^ 9 + C (F9.w ^ 5) * X ^ 8 + X ^ 7 + C 2 * X ^ 6 +
    X ^ 3 + C (F9.w ^ 5) * X ^ 2 + X + C 2

/-- Left quotient $q_1(x)$ of $x^{36} - 1$ by $g_1(x)$ (Section 4, Example 1, lines 339–343). -/
noncomputable def q1Ex1 : SkewPoly F9 frobF9.toRingHom :=
  X ^ 35 + C (F9.w ^ 2) * X ^ 34 + X ^ 33 + C (F9.w ^ 2) * X ^ 32 +
    X ^ 31 + C (F9.w ^ 2) * X ^ 30 + X ^ 29 + C (F9.w ^ 2) * X ^ 28 +
    X ^ 27 + C (F9.w ^ 2) * X ^ 26 + X ^ 25 + C (F9.w ^ 2) * X ^ 24 +
    X ^ 23 + C (F9.w ^ 2) * X ^ 22 + X ^ 21 + C (F9.w ^ 2) * X ^ 20 +
    X ^ 19 + C (F9.w ^ 2) * X ^ 18 + X ^ 17 + C (F9.w ^ 2) * X ^ 16 +
    X ^ 15 + C (F9.w ^ 2) * X ^ 14 + X ^ 13 + C (F9.w ^ 2) * X ^ 12 +
    X ^ 11 + C (F9.w ^ 2) * X ^ 10 + X ^ 9 + C (F9.w ^ 2) * X ^ 8 +
    X ^ 7 + C (F9.w ^ 2) * X ^ 6 + X ^ 5 + C (F9.w ^ 2) * X ^ 4 +
    X ^ 3 + C (F9.w ^ 2) * X ^ 2 + X + C (F9.w ^ 2)

/-- Left quotient $q_2(x)$ of $x^{36} - 1$ by $g_2(x)$ (Section 4, Example 1, lines 344–347). -/
noncomputable def q2Ex1 : SkewPoly F9 frobF9.toRingHom :=
  C (F9.w ^ 6) * X ^ 34 + C 2 * X ^ 33 + C (F9.w ^ 5) * X ^ 32 + C 2 * X ^ 31 + X ^ 30 +
    C (F9.w ^ 2) * X ^ 28 + X ^ 27 + C F9.w * X ^ 26 + X ^ 25 + C 2 * X ^ 24 +
    C (F9.w ^ 6) * X ^ 22 + C 2 * X ^ 21 + C (F9.w ^ 5) * X ^ 20 + C 2 * X ^ 19 + X ^ 18 +
    C (F9.w ^ 2) * X ^ 16 + X ^ 15 + C F9.w * X ^ 14 + X ^ 13 + C 2 * X ^ 12 +
    C (F9.w ^ 6) * X ^ 10 + C 2 * X ^ 9 + C (F9.w ^ 5) * X ^ 8 + C 2 * X ^ 7 + X ^ 6 +
    C (F9.w ^ 2) * X ^ 4 + X ^ 3 + C F9.w * X ^ 2 + X + C 2

private def fEx1Coeff (k : ℕ) : F9 :=
  if k < 4 then match k with | 3 => 1 | 2 => F9.w ^ 3 | 1 => 1 | 0 => 1 | _ => 0 else 0

private def g1Ex1Coeff (k : ℕ) : F9 :=
  if k < 2 then match k with | 1 => 1 | 0 => F9.w ^ 2 | _ => 0 else 0

private def g2Ex1Coeff (k : ℕ) : F9 :=
  if k < 3 then match k with | 2 => F9.w ^ 2 | 1 => 1 | 0 => 1 | _ => 0 else 0

private def qfEx1Coeff (k : ℕ) : F9 :=
  if k < 16 then match k % 6 with
    | 3 => 1 | 2 => F9.w ^ 5 | 1 => 1 | 0 => 2 | _ => 0
  else 0

private def q1Ex1Coeff (k : ℕ) : F9 :=
  if k < 36 then (if k % 2 = 1 then 1 else F9.w ^ 2) else 0

private def q2Ex1Coeff (k : ℕ) : F9 :=
  if k < 35 then match k % 12 with
    | 10 => F9.w ^ 6 | 9 => 2 | 8 => F9.w ^ 5 | 7 => 2 | 6 => 1
    | 4 => F9.w ^ 2 | 3 => 1 | 2 => F9.w | 1 => 1 | 0 => 2 | _ => 0
  else 0

private lemma skewPoly_data_from_sum {p : SkewPoly F9 frobF9.toRingHom} {D : ℕ} {c : ℕ → F9}
    (hp : p = ∑ k ∈ Finset.range (D + 1), monomial k (c k))
    (hc : ∀ k, D + 1 ≤ k → c k = 0) :
    (∀ k, p.coeff k = c k) ∧ p.natDegree ≤ D := by
  have hcoeff : ∀ k, p.coeff k = c k := fun k ↦ by
    rw [hp, finsetSum_coeff]; simp_rw [coeff_monomial]
    by_cases hk : k < D + 1
    · exact (Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)).trans (by simp)
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi; simp [show i ≠ k by omega]]
      exact (hc k (by omega)).symm
  exact ⟨hcoeff, natDegree_le_iff.mpr fun k hk ↦ (hcoeff k).trans (hc k (by omega))⟩

private lemma fEx1_eq_sum : fEx1 = ∑ k ∈ Finset.range 4, monomial k (fEx1Coeff k) := by
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    fEx1, fEx1Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]; simp only [X_pow_eq_monomial]
  simp only [X_eq_monomial, ← C_one, ← monomial_zero_left]

private lemma g1Ex1_eq_sum : g1Ex1 = ∑ k ∈ Finset.range 2, monomial k (g1Ex1Coeff k) := by
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    g1Ex1, g1Ex1Coeff, Nat.reduceLT, ↓reduceIte]
  simp only [X_eq_monomial, ← monomial_zero_left]

private lemma g2Ex1_eq_sum : g2Ex1 = ∑ k ∈ Finset.range 3, monomial k (g2Ex1Coeff k) := by
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    g2Ex1, g2Ex1Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]
  simp only [X_eq_monomial, ← C_one, ← monomial_zero_left]

private lemma qfEx1_eq_sum : qfEx1 = ∑ k ∈ Finset.range 16, monomial k (qfEx1Coeff k) := by
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    qfEx1, qfEx1Coeff, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]; simp only [X_pow_eq_monomial]
  simp only [X_eq_monomial, ← monomial_zero_left, map_zero, add_zero]

private lemma q1Ex1_eq_sum : q1Ex1 = ∑ k ∈ Finset.range 36, monomial k (q1Ex1Coeff k) := by
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    q1Ex1, q1Ex1Coeff, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod, Nat.zero_ne_one, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]; simp only [X_pow_eq_monomial]
  simp only [X_eq_monomial, ← monomial_zero_left]

private lemma q2Ex1_eq_sum : q2Ex1 = ∑ k ∈ Finset.range 35, monomial k (q2Ex1Coeff k) := by
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    q2Ex1, q2Ex1Coeff, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]; simp only [X_pow_eq_monomial]
  simp only [X_eq_monomial, ← monomial_zero_left, map_zero, add_zero]

private lemma skewPoly_mul_eq_X_pow_sub_one_f9
    {p q : SkewPoly F9 frobF9.toRingHom} {M Dp Dq : ℕ} [NeZero M] {pc qc : ℕ → F9}
    (hp_sum : p = ∑ k ∈ Finset.range (Dp + 1), monomial k (pc k))
    (hp_zero : ∀ k, Dp + 1 ≤ k → pc k = 0)
    (hq_sum : q = ∑ k ∈ Finset.range (Dq + 1), monomial k (qc k))
    (hq_zero : ∀ k, Dq + 1 ≤ k → qc k = 0)
    (hdeg_sum : Dp + Dq < M + 1)
    (hcheck : ∀ k : Fin (M + 1),
      (∑ j ∈ Finset.range (Dq + 1),
          if j ≤ (k : ℕ) then
            pc ((k : ℕ) - j) * (if ((k : ℕ) - j) % 2 = 0 then qc j else frobF9 (qc j))
          else 0) =
        if (k : ℕ) = M then 1 else if (k : ℕ) = 0 then -1 else 0) :
    p * q = X ^ M - 1 := by
  obtain ⟨hp_c, hp_deg⟩ := skewPoly_data_from_sum hp_sum hp_zero
  obtain ⟨hq_c, hq_deg⟩ := skewPoly_data_from_sum hq_sum hq_zero
  apply OreExtension.ext; intro k
  by_cases hk : k < M + 1
  · rw [coeff_mul_right_eq_sum_deg_le frobF9.toRingHom p hq_deg k, coeff_X_pow_sub_one_skew]
    simp_rw [hp_c, hq_c, frobF9_iterate]; exact hcheck ⟨k, hk⟩
  · have hdeg : (p * q).natDegree < k := (natDegree_mul_le p q).trans_lt (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hdeg, coeff_X_pow_sub_one_skew,
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Explicit factorization $x^{18} - 1 = q_f(x) f(x)$ in $\mathbb{F}_9[x;\Theta]$
(Section 4, Example 1, lines 337–338). -/
theorem qfEx1_mul_fEx1 : qfEx1 * fEx1 = X ^ 18 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one_f9 (M := 18) (Dp := 15) (Dq := 3)
    qfEx1_eq_sum (fun m hm ↦ by simp [qfEx1Coeff, show ¬ m < 16 by omega])
    fEx1_eq_sum (fun m hm ↦ by simp [fEx1Coeff, show ¬ m < 4 by omega]) (by decide) (by decide)

/-- Explicit factorization $x^{36} - 1 = q_1(x) g_1(x)$ in $\mathbb{F}_9[x;\Theta]$
(Section 4, Example 1, lines 339–343). -/
theorem q1Ex1_mul_g1Ex1 : q1Ex1 * g1Ex1 = X ^ 36 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one_f9 (M := 36) (Dp := 35) (Dq := 1)
    q1Ex1_eq_sum (fun m hm ↦ by simp [q1Ex1Coeff, show ¬ m < 36 by omega])
    g1Ex1_eq_sum (fun m hm ↦ by simp [g1Ex1Coeff, show ¬ m < 2 by omega]) (by decide) (by decide)

/-- Explicit factorization $x^{36} - 1 = q_2(x) g_2(x)$ in $\mathbb{F}_9[x;\Theta]$
(Section 4, Example 1, lines 344–347). -/
theorem q2Ex1_mul_g2Ex1 : q2Ex1 * g2Ex1 = X ^ 36 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one_f9 (M := 36) (Dp := 34) (Dq := 2)
    q2Ex1_eq_sum (fun m hm ↦ by simp [q2Ex1Coeff, show ¬ m < 35 by omega])
    g2Ex1_eq_sum (fun m hm ↦ by simp [g2Ex1Coeff, show ¬ m < 3 by omega]) (by decide) (by decide)

/-- Natural degree of `fEx1` is `3`. -/
theorem natDegree_fEx1 : fEx1.natDegree = 3 := by
  obtain ⟨hc, hle⟩ := skewPoly_data_from_sum fEx1_eq_sum
    (fun m hm ↦ by simp [fEx1Coeff, show ¬ m < 4 by omega])
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc 3]; decide))

/-- Natural degree of `g1Ex1` is `1`. -/
theorem natDegree_g1Ex1 : g1Ex1.natDegree = 1 := by
  obtain ⟨hc, hle⟩ := skewPoly_data_from_sum g1Ex1_eq_sum
    (fun m hm ↦ by simp [g1Ex1Coeff, show ¬ m < 2 by omega])
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc 1]; decide))

/-- Natural degree of `g2Ex1` is `2`. -/
theorem natDegree_g2Ex1 : g2Ex1.natDegree = 2 := by
  obtain ⟨hc, hle⟩ := skewPoly_data_from_sum g2Ex1_eq_sum
    (fun m hm ↦ by simp [g2Ex1Coeff, show ¬ m < 3 by omega])
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc 2]; decide))

/-- First-block skew cyclic code $\mathcal{C}' = \langle f(x) \rangle$ of length $18$ over
$\mathbb{F}_9$. -/
noncomputable def codeEx1Alpha : LinearCode F9 (Fin 18) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 18 fEx1

/-- First component skew cyclic code $\mathcal{C}_1 = \langle g_1(x) \rangle$ of length $36$ over
$\mathbb{F}_9$. -/
noncomputable def codeEx1Beta1 : LinearCode F9 (Fin 36) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 36 g1Ex1

/-- Second component skew cyclic code $\mathcal{C}_2 = \langle g_2(x) \rangle$ of length $36$ over
$\mathbb{F}_9$. -/
noncomputable def codeEx1Beta2 : LinearCode F9 (Fin 36) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 36 g2Ex1

/-- Skew cyclic code $\mathscr{C} = \xi_1 \mathcal{C}_1 \oplus \xi_2 \mathcal{C}_2$ of length $36$
over $\mathcal{R} = \mathbb{F}_9[u]/\langle u^2 - u\rangle$. -/
noncomputable def codeEx1Beta : LinearCode (IdempRing F9) (Fin 36) :=
  ringCodeFromComps codeEx1Beta1 codeEx1Beta2

/-- The $\mathbb{F}_9\mathcal{R}$-skew cyclic code $\mathcal{C} = \mathcal{C}' \otimes
\mathscr{C}$ of length $(18, 36)$ in Section 4 Example 1. -/
noncomputable def codeEx1 : MixedLinearCode F9 18 36 :=
  mixedCodeProd codeEx1Alpha codeEx1Beta

/-- `codeEx1` is an $\mathbb{F}_9\mathcal{R}$-skew cyclic code of length $(18, 36)$. -/
theorem isMixedSkewCyclicCode_codeEx1 :
    IsMixedSkewCyclicCode frobF9.toRingHom codeEx1 := by
  rw [codeEx1, isMixedSkewCyclicCode_mixedCodeProd_iff, codeEx1Beta,
    isSkewCyclicCode_ringCodeFromComps_iff]
  exact ⟨isSkewCyclicCode_skewCyclicCodeOfGenPoly frobF9.toRingHom fEx1,
    isSkewCyclicCode_skewCyclicCodeOfGenPoly frobF9.toRingHom g1Ex1,
    isSkewCyclicCode_skewCyclicCodeOfGenPoly frobF9.toRingHom g2Ex1⟩

/-- `codeEx1` is separable. -/
theorem isSeparableMixedCode_codeEx1 : IsSeparableMixedCode codeEx1 :=
  isSeparableMixedCode_mixedCodeProd codeEx1Alpha codeEx1Beta

/-- Dimension of $\mathcal{C}'$ is $18 - 3 = 15$. -/
theorem finrank_codeEx1Alpha : Module.finrank F9 codeEx1Alpha = 15 := by
  rw [codeEx1Alpha, finrank_skewCyclicCodeOfGenPoly frobF9.toRingHom ⟨qfEx1, qfEx1_mul_fEx1⟩,
    natDegree_fEx1]

/-- Dimension of $\mathcal{C}_1$ is $36 - 1 = 35$. -/
theorem finrank_codeEx1Beta1 : Module.finrank F9 codeEx1Beta1 = 35 := by
  rw [codeEx1Beta1, finrank_skewCyclicCodeOfGenPoly frobF9.toRingHom ⟨q1Ex1, q1Ex1_mul_g1Ex1⟩,
    natDegree_g1Ex1]

/-- Dimension of $\mathcal{C}_2$ is $36 - 2 = 34$. -/
theorem finrank_codeEx1Beta2 : Module.finrank F9 codeEx1Beta2 = 34 := by
  rw [codeEx1Beta2, finrank_skewCyclicCodeOfGenPoly frobF9.toRingHom ⟨q2Ex1, q2Ex1_mul_g2Ex1⟩,
    natDegree_g2Ex1]

/-- The matrix $M = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ over $\mathbb{F}_9$ satisfies
$M M^T = 2 I_2$ (`\label{eq3}`, lines 351–359). -/
theorem benchmarkMatrix_mul_transpose_F9 :
    benchmarkMatrix F9 * (benchmarkMatrix F9)ᵀ = (2 : F9) • (1 : Matrix (Fin 2) (Fin 2) F9) :=
  benchmarkMatrix_mul_transpose

/-- The Gray-image code $\varphi_M(\mathcal{C})$ of length $90$ over $\mathbb{F}_9$ has dimension
$84 = 15 + 35 + 34$ (Section 4, Example 1, line 359). -/
theorem finrank_mixedGrayCode_codeEx1 :
    Module.finrank F9 (mixedGrayCode (benchmarkMatrix F9) codeEx1) = 84 := by
  have hdet : IsUnit (benchmarkMatrix F9).det :=
    isUnit_det_benchmarkMatrix two_ne_zero_F9.isUnit
  rw [finrank_mixedGrayCode_of_isSeparable hdet isSeparableMixedCode_codeEx1, codeEx1,
    mixedProjAlpha_mixedCodeProd, mixedProjBeta_mixedCodeProd, codeEx1Beta,
    ringCodeComp1_ringCodeFromComps, ringCodeComp2_ringCodeFromComps,
    finrank_codeEx1Alpha, finrank_codeEx1Beta1, finrank_codeEx1Beta2]

/-- The Gray-image code $\varphi_M(\mathcal{C})$ has $9^{84}$ codewords. -/
theorem natCard_mixedGrayCode_codeEx1 :
    Nat.card (mixedGrayCode (benchmarkMatrix F9) codeEx1) = 9 ^ 84 := by
  rw [Module.natCard_eq_pow_finrank (K := F9), finrank_mixedGrayCode_codeEx1,
    Nat.card_eq_fintype_card, card_F9]

/-- Explicit cofactor $x^3 + w^5 x^2 + x + 2$ witnessing that $f(x)$ right-divides $x^6 - 1$. -/
noncomputable def qWeightTwoEx1 : SkewPoly F9 frobF9.toRingHom :=
  X ^ 3 + C (F9.w ^ 5) * X ^ 2 + X + C 2

private def qWeightTwoEx1Coeff (k : ℕ) : F9 :=
  if k < 4 then match k with | 3 => 1 | 2 => F9.w ^ 5 | 1 => 1 | 0 => 2 | _ => 0 else 0

private lemma qWeightTwoEx1_eq_sum :
    qWeightTwoEx1 = ∑ k ∈ Finset.range 4, monomial k (qWeightTwoEx1Coeff k) := by
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    qWeightTwoEx1, qWeightTwoEx1Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]; simp only [X_pow_eq_monomial]
  simp only [X_eq_monomial, ← monomial_zero_left]

/-- Identity $(x^3 + w^5 x^2 + x + 2) f(x) = x^6 - 1$ in $\mathbb{F}_9[x;\Theta]$. -/
theorem qWeightTwoEx1_mul_fEx1 : qWeightTwoEx1 * fEx1 = X ^ 6 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one_f9 (M := 6) (Dp := 3) (Dq := 3)
    qWeightTwoEx1_eq_sum (fun m hm ↦ by simp [qWeightTwoEx1Coeff, show ¬ m < 4 by omega])
    fEx1_eq_sum (fun m hm ↦ by simp [fEx1Coeff, show ¬ m < 4 by omega]) (by decide) (by decide)

/-- The weight-2 codeword in `codeEx1Alpha` corresponding to $x^6 - 1$. -/
noncomputable def wEx1 : Fin 18 → F9 := skewPolyToWord frobF9.toRingHom 18 (X ^ 6 - 1)

/-- `wEx1` belongs to `codeEx1Alpha`. -/
theorem wEx1_mem_codeEx1Alpha : wEx1 ∈ codeEx1Alpha := by
  rw [codeEx1Alpha, mem_skewCyclicCodeOfGenPoly_iff_exists_mul frobF9.toRingHom
    ⟨qfEx1, qfEx1_mul_fEx1⟩]
  refine ⟨qWeightTwoEx1, ?_⟩
  rw [wEx1, wordToSkewPoly_skewPolyToWord_of_natDegree_lt, qWeightTwoEx1_mul_fEx1]
  rw [natDegree_X_pow_sub_one_skew]; decide

private lemma wEx1_apply (i : Fin 18) :
    wEx1 i = if (i : ℕ) = 6 then 1 else if (i : ℕ) = 0 then -1 else 0 := by
  have hw : wordToSkewPoly frobF9.toRingHom wEx1 = X ^ 6 - 1 := by
    rw [wEx1, wordToSkewPoly_skewPolyToWord_of_natDegree_lt]
    rw [natDegree_X_pow_sub_one_skew]; decide
  rw [← coeff_wordToSkewPoly frobF9.toRingHom wEx1 i, hw, coeff_X_pow_sub_one_skew]

/-- `wEx1` has Hamming weight `2` (nonzero solely at coordinates `0` and `6`). -/
theorem hammingNorm_wEx1 : hammingNorm wEx1 = 2 := by
  have hfilter :
      ({i : Fin 18 | wEx1 i ≠ 0} : Finset (Fin 18)) = {⟨0, by decide⟩, ⟨6, by decide⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, wEx1_apply]
    fin_cases i <;> decide
  rw [hammingNorm, hfilter, Finset.card_pair (by decide)]

/-- The weight-2 Gray-image codeword $\varphi_M(w_{\mathrm{Ex1}}, 0) \in \varphi_M(\mathcal{C})$.
-/
noncomputable def yEx1 : Fin (18 + 2 * 36) → F9 :=
  mixedGrayMap (benchmarkMatrix F9) (wEx1, 0)

/-- `yEx1` belongs to `mixedGrayCode (benchmarkMatrix F9) codeEx1`. -/
theorem yEx1_mem_mixedGrayCode_codeEx1 :
    yEx1 ∈ mixedGrayCode (benchmarkMatrix F9) codeEx1 :=
  mem_mixedGrayCode_iff.mpr ⟨(wEx1, 0), ⟨wEx1_mem_codeEx1Alpha, codeEx1Beta.zero_mem⟩, rfl⟩

/-- `yEx1` has Hamming weight `2`. -/
theorem hammingNorm_yEx1 : hammingNorm yEx1 = 2 := by
  rw [yEx1, ← mixedLeeWeight_eq_hammingNorm_mixedGrayMap, mixedLeeWeight_def,
    ringWordLeeWeight_def]
  have hzero :
      (∑ j : Fin 36, ringLeeWeight (benchmarkMatrix F9) ((0 : Fin 36 → IdempRing F9) j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Pi.zero_apply, ringLeeWeight_def, ringGrayMap_zero, hammingNorm_zero]
  rw [hzero, add_zero, hammingNorm_wEx1]

/-- Every nonzero codeword in `mixedGrayCode (benchmarkMatrix F9) codeEx1` has Hamming weight
at least `2`. -/
theorem two_le_hammingNorm_mixedGrayCode_codeEx1 {y : Fin (18 + 2 * 36) → F9}
    (hy : y ∈ mixedGrayCode (benchmarkMatrix F9) codeEx1) (hy0 : y ≠ 0) :
    2 ≤ hammingNorm y := by
  refine two_le_hammingNorm_mixedGrayCode_benchmarkMatrix two_ne_zero_F9 ?_ ?_ ?_ hy hy0
  · intro x hx hx0
    exact two_le_hammingNorm_of_mem_skewCyclicCodeOfGenPoly ⟨qfEx1, qfEx1_mul_fEx1⟩
      (by rw [natDegree_fEx1]; decide) hx hx0
  · intro y₁ hy₁ hy10
    exact two_le_hammingNorm_of_mem_skewCyclicCodeOfGenPoly ⟨q1Ex1, q1Ex1_mul_g1Ex1⟩
      (by rw [natDegree_g1Ex1]) hy₁ hy10
  · intro y₂ hy₂ hy20
    exact two_le_hammingNorm_of_mem_skewCyclicCodeOfGenPoly ⟨q2Ex1, q2Ex1_mul_g2Ex1⟩
      (by rw [natDegree_g2Ex1]; decide) hy₂ hy20

/-- The Gray image `mixedGrayCode (benchmarkMatrix F9) codeEx1` has exact minimum Hamming distance
`2` (not `4` as claimed in Section 4, Example 1 of `arXiv:2305.10404v1`). -/
theorem hammingMinDist_mixedGrayCode_codeEx1 :
    (mixedGrayCode (benchmarkMatrix F9) codeEx1 :
      Set (Fin (18 + 2 * 36) → F9)).hammingMinDist = 2 := by
  have hy0 : yEx1 ≠ 0 := hammingNorm_pos_iff.mp (by rw [hammingNorm_yEx1]; decide)
  have hle : (mixedGrayCode (benchmarkMatrix F9) codeEx1 :
      Set (Fin (18 + 2 * 36) → F9)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm (mixedGrayCode (benchmarkMatrix F9) codeEx1).zero_mem
      yEx1_mem_mixedGrayCode_codeEx1 hy0).trans_eq hammingNorm_yEx1
  have hneAdd : (mixedGrayCode (benchmarkMatrix F9) codeEx1).toAddSubgroup ≠ ⊥ := by
    intro hbot; apply hy0
    have hmem : yEx1 ∈ (mixedGrayCode (benchmarkMatrix F9) codeEx1).toAddSubgroup :=
      yEx1_mem_mixedGrayCode_codeEx1
    rw [hbot] at hmem; exact hmem
  have hge : 2 ≤ (mixedGrayCode (benchmarkMatrix F9) codeEx1 :
      Set (Fin (18 + 2 * 36) → F9)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm hneAdd).mpr
      fun y hy hy0' ↦ two_le_hammingNorm_mixedGrayCode_codeEx1 hy hy0'
  omega

/-- Exact linear-code parameters `[90, 84, 2]_9` of `mixedGrayCode (benchmarkMatrix F9) codeEx1`.
-/
theorem hasCodeParameters_mixedGrayCode_codeEx1 :
    HasCodeParameters (mixedGrayCode (benchmarkMatrix F9) codeEx1) 84 2 :=
  ⟨finrank_mixedGrayCode_codeEx1, hammingMinDist_mixedGrayCode_codeEx1⟩

/-- Refutation of the $[90, 84, 4]_9$ parameter claim in Section 4, Example 1 of
`arXiv:2305.10404v1`. -/
theorem not_hasCodeParameters_mixedGrayCode_codeEx1_four :
    ¬ HasCodeParameters (mixedGrayCode (benchmarkMatrix F9) codeEx1) 84 4 := by
  intro h; have hd := h.2; rw [hammingMinDist_mixedGrayCode_codeEx1] at hd; omega

end Example1

end Papers.arxiv_2305_10404
