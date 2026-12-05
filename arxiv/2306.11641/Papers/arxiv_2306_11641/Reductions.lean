module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cathy Yuanchen Li, Emily Wenger, Zeyuan
   Allen-Zhu, Francois Charton, Kristin Lauter, "SALSA VERDE: a machine learning attack on
   Learning With Errors with sparse small secrets", arXiv:2306.11641,
   https://arxiv.org/abs/2306.11641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11641.Defs
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.UniformOn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Dimension Reduction, Hamming Reduction, and Combinatorial Cost Analysis

Formalization of SALSA VERDE's dimension reduction and Hamming-weight bit-flip reduction
(Appendix A.5, `main.tex:755–780`) and combinatorial kick-out probability and geometric expected
attack cost for larger dimensions (Appendix A.6, `main.tex:782–788`).

## Main definitions

* `Papers.arxiv_2306_11641.dimReduceVec`: coordinate restriction removing a guessed zero set `Z`.
* `Papers.arxiv_2306_11641.flipSecret`, `Papers.arxiv_2306_11641.flipSampleVec`,
  `Papers.arxiv_2306_11641.flipTarget`, `Papers.arxiv_2306_11641.flipSample`: the bit-flip
  Hamming reduction `s'_i = 1 - s_i`, `a'_i = -a_i` for `i ∈ S`, `b' = b - ∑_{i ∈ S} a_i`
  (`main.tex:776–778`).

## Main results

* `Papers.arxiv_2306_11641.dimReduce_dotProduct`,
  `Papers.arxiv_2306_11641.dimReduce_hammingNorm`: kicking out true zero entries preserves the
  inner product, LWE error, and Hamming weight while reducing dimension to `n - #Z`
  (`main.tex:769`).
* `Papers.arxiv_2306_11641.hammingReduce_dotProduct`,
  `Papers.arxiv_2306_11641.flipSample_satisfies`,
  `Papers.arxiv_2306_11641.hammingNorm_flipSecret_lt_iff`,
  `Papers.arxiv_2306_11641.hammingNorm_flipSecret_eq_iff`: exact displayed bit-flip identity,
  LWE error preservation, and Hamming-weight decrease iff strictly more than half of `S` are `1`
  (`main.tex:777–779`).
* `Papers.arxiv_2306_11641.prob_all_zero_withReplacement`,
  `Papers.arxiv_2306_11641.prob_all_zero_withoutReplacement`,
  `Papers.arxiv_2306_11641.choose_div_choose_le_pow`,
  `Papers.arxiv_2306_11641.choose_div_choose_lt_pow`: exact with-replacement `((n - h) / n)^k`
  and without-replacement hypergeometric `C(n - h, k) / C(n, k)` kick-out probabilities and their
  comparison (`main.tex:787`).
* `Papers.arxiv_2306_11641.expected_trials_geometric`,
  `Papers.arxiv_2306_11641.expected_cost_geometric`: geometric expected attack cost `C / p`
  (`main.tex:787`).
-/

public section

namespace Papers.arxiv_2306_11641

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Dimension reduction (Appendix A.5, `main.tex:769`) -/

/-- Restrict a vector `v : Fin n → R` to the coordinates outside a guessed-zero set `Z`
(`main.tex:769`). -/
@[expose]
def dimReduceVec {R : Type*} {n : ℕ} (Z : Finset (Fin n)) (v : Fin n → R) :
    {i : Fin n // i ∉ Z} → R :=
  fun i ↦ v i.1

/-- Removing coordinates in `Z` reduces the ambient dimension from `n` to `n - Z.card`. -/
theorem card_dimReduceIndex {n : ℕ} (Z : Finset (Fin n)) :
    Fintype.card {i : Fin n // i ∉ Z} = n - Z.card := by
  have hcompl : Fintype.card {i : Fin n // i ∉ Z} = Zᶜ.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin]

/-- If every coordinate in `Z` satisfies `s i = 0`, restricting `a` and `s` to `Zᶜ` preserves the
inner product `a · s` identically (`main.tex:769`). -/
theorem dimReduce_dotProduct {R : Type*} [CommRing R] {n : ℕ} (Z : Finset (Fin n))
    (a : Fin n → R) {s : Fin n → R} (hZ : ∀ i ∈ Z, s i = 0) :
    dimReduceVec Z a ⬝ᵥ dimReduceVec Z s = a ⬝ᵥ s := by
  simp only [dotProduct, dimReduceVec]
  have hsub :
      ∑ i : {i : Fin n // i ∉ Z}, a i.1 * s i.1 = ∑ i ∈ Zᶜ, a i * s i := by
    symm
    exact Finset.sum_subtype (s := Zᶜ) (fun i ↦ by simp) (fun i ↦ a i * s i)
  rw [hsub]
  refine Finset.sum_subset (Finset.subset_univ Zᶜ) ?_
  intro i _ hi
  have hiZ : i ∈ Z := by
    simp only [Finset.mem_compl, not_not] at hi
    exact hi
  simp [hZ i hiZ]

/-- If `sample` satisfies LWE with secret `s` and error `e`, and `s` vanishes on `Z`, then the
dimension-reduced sample `(dimReduceVec Z a, b)` satisfies LWE with `(dimReduceVec Z s, e)`
(`main.tex:769`). -/
theorem dimReduce_preserves_lwe {n q : ℕ} (Z : Finset (Fin n))
    {sample : LweSample n q} {s : Fin n → ℤ} {e : ℤ}
    (hsat : sample.Satisfies s e) (hZ : ∀ i ∈ Z, s i = 0) :
    sample.b =
      dimReduceVec Z sample.a ⬝ᵥ (fun i ↦ ((dimReduceVec Z s i : ℤ) : ZMod q)) + (e : ZMod q) := by
  rw [LweSample.satisfies_iff] at hsat
  have hZmod : ∀ i ∈ Z, intVecToZMod q s i = 0 := by
    intro i hi
    simp [hZ i hi]
  have hdot := dimReduce_dotProduct Z sample.a hZmod
  have hcast :
      dimReduceVec Z (intVecToZMod q s) = fun i ↦ ((dimReduceVec Z s i : ℤ) : ZMod q) := by
    funext i
    simp [dimReduceVec]
  rw [hcast] at hdot
  rw [hsat, hdot]

/-- Kicking out true zero coordinates in `Z` preserves `hammingNorm s`. -/
theorem dimReduce_hammingNorm {n : ℕ} (Z : Finset (Fin n))
    {s : Fin n → ℤ} (hZ : ∀ i ∈ Z, s i = 0) :
    hammingNorm (dimReduceVec Z s) = hammingNorm s := by
  simp only [hammingNorm, dimReduceVec]
  refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ h
    exact Subtype.ext h
  · intro j hj
    have hjne : s j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hjZ : j ∉ Z := fun hmem ↦ hjne (hZ j hmem)
    exact ⟨⟨j, hjZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩, rfl⟩

/-! ### Hamming reduction / bit-flip identity (Appendix A.5, `main.tex:775–780`) -/

/-- Flip secret bits in `S`: `s'_i = 1 - s_i` for `i ∈ S` and `s'_i = s_i` otherwise
(`main.tex:777`). -/
@[expose]
def flipSecret {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ if i ∈ S then 1 - s i else s i

/-- Negate sample coordinates in `S`: `a'_i = -a_i` for `i ∈ S` and `a'_i = a_i` otherwise
(`main.tex:777`). -/
@[expose]
def flipSampleVec {R : Type*} [Neg R] {n : ℕ} (S : Finset (Fin n)) (a : Fin n → R) :
    Fin n → R :=
  fun i ↦ if i ∈ S then -a i else a i

/-- Adjust target `b` to `b' = b - ∑_{i ∈ S} a_i` (`main.tex:778`). -/
@[expose]
def flipTarget {R : Type*} [AddCommGroup R] {n : ℕ} (S : Finset (Fin n))
    (a : Fin n → R) (b : R) : R :=
  b - ∑ i ∈ S, a i

/-- Apply the Hamming-reduction transformation `(a, b) ↦ (a', b - ∑_{i ∈ S} a_i)` to an LWE
sample (`main.tex:777–779`). -/
def flipSample {n q : ℕ} (S : Finset (Fin n)) (sample : LweSample n q) : LweSample n q where
  a := flipSampleVec S sample.a
  b := flipTarget S sample.a sample.b

/-- Flipping bits in `S` is an involution on secrets, so recovering `flipSecret S s` immediately
recovers `s`. -/
theorem flipSecret_involutive {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℤ) :
    flipSecret S (flipSecret S s) = s := by
  funext i
  by_cases hi : i ∈ S <;> simp [flipSecret, hi]

/-- Flipping bits in `S` maps binary secrets to binary secrets (`main.tex:777`). -/
theorem isBinarySecret_flipSecret {n : ℕ} (S : Finset (Fin n)) {s : Fin n → ℤ}
    (hs : IsBinarySecret s) : IsBinarySecret (flipSecret S s) := by
  rw [isBinarySecret_iff] at hs ⊢
  intro i
  by_cases hi : i ∈ S
  · rcases hs i with h0 | h1
    · right; simp [flipSecret, hi, h0]
    · left; simp [flipSecret, hi, h1]
  · simp [flipSecret, hi, hs i]

/-- Displayed Hamming-reduction inner-product identity:
`a' · s' = ∑_{i ∉ S} a_i s_i + ∑_{i ∈ S} (-a_i)(1 - s_i) = a · s - ∑_{i ∈ S} a_i`
(`main.tex:778`). -/
theorem hammingReduce_dotProduct {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n))
    (a s : Fin n → R) :
    flipSampleVec S a ⬝ᵥ (fun i ↦ if i ∈ S then 1 - s i else s i) =
      a ⬝ᵥ s - ∑ i ∈ S, a i := by
  simp only [dotProduct, flipSampleVec]
  have hterm : ∀ i : Fin n,
      (if i ∈ S then -a i else a i) * (if i ∈ S then 1 - s i else s i) =
        a i * s i - if i ∈ S then a i else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; ring
    · simp only [hi, ↓reduceIte, sub_zero]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact LWE preservation under Hamming reduction: if `(a, b)` satisfies LWE with secret `s` and
error `e`, then `flipSample S (a, b)` satisfies LWE with `flipSecret S s` and the exact same error
`e` (`main.tex:778–779`). -/
theorem flipSample_satisfies {n q : ℕ} (S : Finset (Fin n))
    {sample : LweSample n q} {s : Fin n → ℤ} {e : ℤ}
    (hsat : sample.Satisfies s e) :
    (flipSample S sample).Satisfies (flipSecret S s) e := by
  rw [LweSample.satisfies_iff] at hsat ⊢
  have hcast :
      intVecToZMod q (flipSecret S s) =
        fun i ↦ if i ∈ S then 1 - intVecToZMod q s i else intVecToZMod q s i := by
    funext i
    by_cases hi : i ∈ S <;> simp [flipSecret, hi]
  change flipTarget S sample.a sample.b =
    flipSampleVec S sample.a ⬝ᵥ intVecToZMod q (flipSecret S s) + (e : ZMod q)
  rw [hcast, hammingReduce_dotProduct, flipTarget, hsat]
  ring

/-- Exact Hamming-weight identity for `flipSecret S s` on a binary secret `s`:
`h(s') + k₁ = h(s) + (#S - k₁)`, where `k₁ = #{i ∈ S | s i = 1}` (`main.tex:779`). -/
theorem hammingNorm_flipSecret_add {n : ℕ} (S : Finset (Fin n)) {s : Fin n → ℤ}
    (hs : IsBinarySecret s) :
    hammingNorm (flipSecret S s) + (S.filter fun i ↦ s i = 1).card =
      hammingNorm s + (S.card - (S.filter fun i ↦ s i = 1).card) := by
  have hs' := isBinarySecret_iff.mp hs
  have hsplit_s :
      hammingNorm s =
        (S.filter fun i ↦ s i = 1).card + (Sᶜ.filter fun i ↦ s i = 1).card := by
    have h1 : ∀ i : Fin n, s i ≠ 0 ↔ s i = 1 := by
      intro i
      rcases hs' i with hi0 | hi1
      · simp [hi0]
      · simp [hi1]
    simp only [hammingNorm, h1]
    have hdisj : Disjoint (S.filter fun i ↦ s i = 1) (Sᶜ.filter fun i ↦ s i = 1) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hsplit_flip :
      hammingNorm (flipSecret S s) =
        (S.filter fun i ↦ s i = 0).card + (Sᶜ.filter fun i ↦ s i = 1).card := by
    have h1 : ∀ i : Fin n, flipSecret S s i ≠ 0 ↔
        (i ∈ S ∧ s i = 0) ∨ (i ∉ S ∧ s i = 1) := by
      intro i
      by_cases hi : i ∈ S
      · rcases hs' i with hi0 | hi1
        · simp [flipSecret, hi, hi0]
        · simp [flipSecret, hi, hi1]
      · rcases hs' i with hi0 | hi1
        · simp [flipSecret, hi, hi0]
        · simp [flipSecret, hi, hi1]
    simp only [hammingNorm, h1]
    have hdisj : Disjoint (S.filter fun i ↦ s i = 0) (Sᶜ.filter fun i ↦ s i = 1) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp
  have hS_part :
      (S.filter fun i ↦ s i = 0).card + (S.filter fun i ↦ s i = 1).card = S.card := by
    have hdisj : Disjoint (S.filter fun i ↦ s i = 0) (S.filter fun i ↦ s i = 1) := by
      rw [Finset.disjoint_left]
      intro i h0 h1
      simp only [Finset.mem_filter] at h0 h1
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases hs' i with h0 | h1
      · exact Or.inl ⟨hi, h0⟩
      · exact Or.inr ⟨hi, h1⟩
  omega

/-- Integer-valued Hamming-weight change under `flipSecret S s`:
`h(s') = h(s) + #S - 2 * k₁` (`main.tex:779`). -/
theorem hammingNorm_flipSecret_int {n : ℕ} (S : Finset (Fin n)) {s : Fin n → ℤ}
    (hs : IsBinarySecret s) :
    (hammingNorm (flipSecret S s) : ℤ) =
      (hammingNorm s : ℤ) + (S.card : ℤ) - 2 * ((S.filter fun i ↦ s i = 1).card : ℤ) := by
  have hle : (S.filter fun i ↦ s i = 1).card ≤ S.card := Finset.card_filter_le _ _
  have hadd := hammingNorm_flipSecret_add S hs
  omega

/-- Flipping `S` strictly reduces the Hamming weight if and only if strictly more than half of the
indices in `S` have `s i = 1` (`main.tex:779`). -/
theorem hammingNorm_flipSecret_lt_iff {n : ℕ} (S : Finset (Fin n)) {s : Fin n → ℤ}
    (hs : IsBinarySecret s) :
    hammingNorm (flipSecret S s) < hammingNorm s ↔
      S.card < 2 * (S.filter fun i ↦ s i = 1).card := by
  have hle : (S.filter fun i ↦ s i = 1).card ≤ S.card := Finset.card_filter_le _ _
  have hadd := hammingNorm_flipSecret_add S hs
  omega

/-- Flipping `S` leaves the Hamming weight unchanged if and only if exactly half of the indices in
`S` have `s i = 1` (`main.tex:779`). -/
theorem hammingNorm_flipSecret_eq_iff {n : ℕ} (S : Finset (Fin n)) {s : Fin n → ℤ}
    (hs : IsBinarySecret s) :
    hammingNorm (flipSecret S s) = hammingNorm s ↔
      2 * (S.filter fun i ↦ s i = 1).card = S.card := by
  have hle : (S.filter fun i ↦ s i = 1).card ≤ S.card := Finset.card_filter_le _ _
  have hadd := hammingNorm_flipSecret_add S hs
  omega

/-! ### Combinatorial kick-out probabilities and geometric cost (App. A.6, `main.tex:786–788`) -/

/-- Exact with-replacement kick-out probability: choosing `k` coordinates independently and
uniformly from `Fin n`, the probability that all `k` chosen entries of `s` are zero is
`((n - h) / n) ^ k` (`main.tex:787`). -/
theorem prob_all_zero_withReplacement {n : ℕ} (k : ℕ) (s : Fin n → ℤ) :
    (uniformOn (Set.univ : Set (Fin k → Fin n))).real {f | ∀ j : Fin k, s (f j) = 0} =
      (((n - hammingNorm s : ℕ) : ℝ) / (n : ℝ)) ^ k := by
  let Z : Finset (Fin n) := Finset.univ.filter fun i ↦ s i = 0
  let good : Finset (Fin k → Fin n) := Finset.univ.filter fun f ↦ ∀ j : Fin k, s (f j) = 0
  have hset : ({f : Fin k → Fin n | ∀ j : Fin k, s (f j) = 0} : Set (Fin k → Fin n)) =
      (good : Set (Fin k → Fin n)) := by
    ext f; simp [good]
  rw [hset, Finset.uniformOn_univ_real_finset]
  have hZcard : Z.card = n - hammingNorm s := by
    have hdisj : Disjoint Z (Finset.univ.filter fun i : Fin n ↦ s i ≠ 0) := by
      rw [Finset.disjoint_left]
      intro i h0 hne
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hne
      exact hne h0
    have hunion : Z ∪ (Finset.univ.filter fun i : Fin n ↦ s i ≠ 0) = Finset.univ := by
      ext i
      by_cases hi : s i = 0 <;> simp [Z, hi]
    have hsum : Z.card + hammingNorm s = n := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at hc
      simpa [hammingNorm] using hc.symm
    omega
  let e : {f : Fin k → Fin n // f ∈ good} ≃ (Fin k → Z) :=
    { toFun := fun f j ↦ ⟨f.1 j, by
        have hf := f.2
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hf j⟩
      invFun := fun g ↦ ⟨fun j ↦ (g j).1, by
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        have hg := (g j).2
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        exact hg⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hgood_card : good.card = Z.card ^ k := by
    have h1 : good.card = Fintype.card {f : Fin k → Fin n // f ∈ good} :=
      (Fintype.card_of_subtype good (fun _ ↦ Iff.rfl)).symm
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [hgood_card, hZcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_pow]

/-- Exact without-replacement kick-out probability via `TauCeti`'s hypergeometric sampling theorem:
choosing a uniform `k`-element subset `Z ⊆ Fin n`, the probability that all `k` entries in `Z` are
zero is `C(n - h, k) / C(n, k)` (`main.tex:786–787`). -/
theorem prob_all_zero_withoutReplacement {n k : ℕ} (s : Fin n → ℤ) :
    (uniformOn ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n)))).real
        {Z | ∀ i ∈ Z, s i = 0} =
      (((n - hammingNorm s).choose k : ℝ) / (n.choose k : ℝ)) := by
  let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ s i ≠ 0
  have hsupp_card : supp.card = hammingNorm s := rfl
  have hpre :
      ({Z : Finset (Fin n) | ∀ i ∈ Z, s i = 0} : Set (Finset (Fin n))) =
        (fun Z : Finset (Fin n) ↦ (Z ∩ supp).card) ⁻¹' {0} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, supp, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_not]
  rw [hpre]
  have hmap := Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin n)) supp k
  have hmeas : Measurable (fun Z : Finset (Fin n) ↦ (Z ∩ supp).card) := measurable_of_finite _
  have hreal :
      (uniformOn ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n)))).real
          ((fun Z : Finset (Fin n) ↦ (Z ∩ supp).card) ⁻¹' {0}) =
        ((uniformOn ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n)))).map
          (fun Z : Finset (Fin n) ↦ (Z ∩ supp).card)).real {0} := by
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hmeas (measurableSet_singleton 0)]
  rw [hreal, hmap, Finset.card_univ, Fintype.card_fin, Finset.univ_inter, hsupp_card]
  have hK : hammingNorm s ≤ n := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := s)
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hK 0]
  simp [Nat.zero_le k]

private lemma choose_mul_succ_real (m j : ℕ) :
    ((m.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) =
      (m.choose j : ℝ) * ((m - j : ℕ) : ℝ) := by
  exact_mod_cast Nat.choose_succ_right_eq m j

/-- Sampling `k` distinct zero entries without replacement has probability at most the
with-replacement probability `((n - h) / n) ^ k` (`main.tex:787`). -/
theorem choose_div_choose_le_pow {n h k : ℕ} (hn : 0 < n) (hh : h ≤ n) (hk : k ≤ n) :
    ((n - h).choose k : ℝ) / (n.choose k : ℝ) ≤
      (((n - h : ℕ) : ℝ) / (n : ℝ)) ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_le hk
    have ih' := ih (Nat.le_of_lt hj_lt)
    have hpos_j1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hpos_nj : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj_lt)
    have hpos_c : (0 : ℝ) < (n.choose j : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt hj_lt))
    have hpos_c1 : (0 : ℝ) < (n.choose (j + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hrec :
        ((n - h).choose (j + 1) : ℝ) / (n.choose (j + 1) : ℝ) =
          (((n - h).choose j : ℝ) / (n.choose j : ℝ)) *
            ((((n - h) - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) := by
      have h1 := choose_mul_succ_real (n - h) j
      have h2 := choose_mul_succ_real n j
      have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := hpos_j1.ne'
      have hne2 : ((n - j : ℕ) : ℝ) ≠ 0 := hpos_nj.ne'
      have hne3 : (n.choose j : ℝ) ≠ 0 := hpos_c.ne'
      have hne4 : (n.choose (j + 1) : ℝ) ≠ 0 := hpos_c1.ne'
      field_simp
      nlinarith
    rw [hrec, pow_succ]
    have hstep : (((n - h) - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) ≤
        ((n - h : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hpos_nj (Nat.cast_pos.mpr hn)]
      by_cases hle : j ≤ n - h
      · have hcast1 : (((n - h) - j : ℕ) : ℝ) = ((n - h : ℕ) : ℝ) - (j : ℝ) :=
          Nat.cast_sub hle
        have hcast2 : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hj_lt.le
        have hcast3 : ((n - h : ℕ) : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub hh
        rw [hcast1, hcast2, hcast3]
        have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      · have h0 : (n - h) - j = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle)
        rw [h0]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    exact mul_le_mul ih' hstep (by positivity) (by positivity)

/-- Whenever `k ≥ 2`, `h > 0`, and `k ≤ n - h`, the without-replacement probability
`C(n - h, k) / C(n, k)` is strictly smaller than the with-replacement formula `((n - h) / n)^k`
(`main.tex:787`). -/
theorem choose_div_choose_lt_pow {n h k : ℕ} (hh : 0 < h) (hk2 : 2 ≤ k) (hkn : k ≤ n - h) :
    ((n - h).choose k : ℝ) / (n.choose k : ℝ) <
      (((n - h : ℕ) : ℝ) / (n : ℝ)) ^ k := by
  have hhle : h ≤ n := by omega
  have hkle : k ≤ n := by omega
  have hn : 0 < n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hm_lt : m < n := by omega
  have hprev := choose_div_choose_le_pow hn hhle hm_lt.le
  have hpos_m1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hpos_nm : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm_lt)
  have hpos_c : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_lt.le)
  have hpos_c1 : (0 : ℝ) < (n.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkle)
  have hrec :
      ((n - h).choose (m + 1) : ℝ) / (n.choose (m + 1) : ℝ) =
        (((n - h).choose m : ℝ) / (n.choose m : ℝ)) *
          ((((n - h) - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) := by
    have h1 := choose_mul_succ_real (n - h) m
    have h2 := choose_mul_succ_real n m
    have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := hpos_m1.ne'
    have hne2 : ((n - m : ℕ) : ℝ) ≠ 0 := hpos_nm.ne'
    have hne3 : (n.choose m : ℝ) ≠ 0 := hpos_c.ne'
    have hne4 : (n.choose (m + 1) : ℝ) ≠ 0 := hpos_c1.ne'
    field_simp
    nlinarith
  rw [hrec, pow_succ]
  have hstep_lt :
      (((n - h) - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) < ((n - h : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_lt_div_iff₀ hpos_nm (Nat.cast_pos.mpr hn)]
    have hcast1 : (((n - h) - m : ℕ) : ℝ) = ((n - h : ℕ) : ℝ) - (m : ℝ) :=
      Nat.cast_sub (by omega)
    have hcast2 : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_lt.le
    have hcast3 : ((n - h : ℕ) : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub hhle
    rw [hcast1, hcast2, hcast3]
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hpow_pos : (0 : ℝ) < (((n - h : ℕ) : ℝ) / (n : ℝ)) ^ m := by
    have hnh : 0 < n - h := by omega
    positivity
  have hfrac_nn : 0 ≤ (((n - h) - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) := by positivity
  calc (((n - h).choose m : ℝ) / (n.choose m : ℝ)) *
          ((((n - h) - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ))
      ≤ ((((n - h : ℕ) : ℝ) / (n : ℝ)) ^ m) *
          ((((n - h) - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hprev hfrac_nn
    _ < ((((n - h : ℕ) : ℝ) / (n : ℝ)) ^ m) * (((n - h : ℕ) : ℝ) / (n : ℝ)) :=
        mul_lt_mul_of_pos_left hstep_lt hpow_pos

/-- Expected number of independent trials until first success (with `geometricMeasure p` counting
failures before the first success) is `1 / p` (`main.tex:787`). -/
theorem expected_trials_geometric (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂geometricMeasure p = 1 / (p : ℝ) := by
  have hint_id : Integrable (fun k : ℕ ↦ (k : ℝ)) (geometricMeasure p) :=
    TauCeti.Probability.integrable_cast_geometricMeasure
  have hint_one : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (geometricMeasure p) :=
    integrable_const (1 : ℝ)
  have hsplit :
      ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂geometricMeasure p =
        (∫ k : ℕ, (k : ℝ) ∂geometricMeasure p) + ∫ _ : ℕ, (1 : ℝ) ∂geometricMeasure p := by
    have hfn : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + 1 := by
      funext k; push_cast; rfl
    rw [hfn, integral_add hint_id hint_one]
  rw [hsplit]
  have hmean : ∫ k : ℕ, (k : ℝ) ∂geometricMeasure p = (1 - (p : ℝ)) / (p : ℝ) := by
    have hmap := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)
    have hmap' := integral_map (μ := geometricMeasure p)
      (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).aemeasurable
      (aestronglyMeasurable_id (μ := (geometricMeasure p).map (Nat.cast : ℕ → ℝ)))
    simpa using hmap'.symm.trans hmap
  have hconst : ∫ _ : ℕ, (1 : ℝ) ∂geometricMeasure p = 1 := by
    simp
  rw [hmean, hconst]
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  field_simp
  ring

/-- Expected attack cost under independent repeated trials with per-trial cost `C` and success
probability `p > 0` is `C / p` (`main.tex:787`). -/
theorem expected_cost_geometric (p : unitInterval) (hp : 0 < (p : ℝ)) (C : ℝ) :
    ∫ k : ℕ, C * ((k + 1 : ℕ) : ℝ) ∂geometricMeasure p = C / (p : ℝ) := by
  rw [integral_const_mul, expected_trials_geometric p hp]
  ring

end Papers.arxiv_2306_11641
